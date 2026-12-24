import OMAReductions.R_mo_395834_R1

/-!
# A positive-capacity wrapping for every blank

This proves the feasibility branch of Nandakumar R's vessel question in the
registered model of @volcase. It does not assert existence of a maximizer.

The construction hides the excess sheet around a convex trapezoidal net using
finite planar fold words, folds its two side tabs into a tetrahedral shell, and
transports the entire tracked motion through a positive similarity. The general
idea of hiding excess paper around a convex polygon appears in Demaine, Demaine
and Mitchell, *Folding flat silhouettes and wrapping polyhedral packages*,
Section 2.1 (https://erikdemaine.org/papers/CGTA2000/paper.pdf).
-/

-- A3TriangleCuts
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
def face (a b c:Plane):Set Plane:=convexHull ℝ {a,b,c}
theorem edge_split (a b p:Plane)(hp:p∈segment ℝ a b):
 segment ℝ a b=segment ℝ a p∪segment ℝ p b:=by
 rw [segment_eq_image_lineMap] at hp
 obtain ⟨t,ht,rfl⟩:=hp
 let F:ℝ→ᵃ[ℝ]Plane:=AffineMap.lineMap a b
 have eq:segment ℝ (0:ℝ) 1=segment ℝ (0:ℝ) t∪segment ℝ t 1:=by
   rw [segment_eq_Icc zero_le_one,segment_eq_Icc ht.1,segment_eq_Icc ht.2,Icc_union_Icc_eq_Icc ht.1 ht.2]
 have g:=congrArg (fun S:Set ℝ=>F '' S) eq
 simpa only [image_union,image_segment,F,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using g
theorem panel_split (a b c p:Plane)(hp:p∈segment ℝ a b):
 face a b c=face a p c∪face p b c:=by
 simp only [face,←convexJoin_segment_singleton (𝕜:=ℝ)]
 rw [edge_split a b p hp,convexJoin_union_left]
theorem face_perm (a b c:Plane):
 face a b c=face a c b ∧ face a b c=face b a c ∧ face a b c=face b c a:=by
 dsimp only [face];constructor
 · congr 1;ext x;simp [or_left_comm,or_comm,or_assoc]
 constructor <;> (congr 1;ext x;simp [or_left_comm,or_comm,or_assoc])
theorem two_cuts (a b c u v:Plane)(hu:u∈segment ℝ a b)(hv:v∈segment ℝ a c):
 face a b c=(face a v u∪face v c u)∪face u b c:=by
 calc
  face a b c=face a u c∪face u b c:=panel_split _ _ _ _ hu
  _=face a c u∪face u b c:=by rw [(face_perm a u c).1]
  _=_:=by rw [panel_split a c u v hv]
theorem face_subset {S:Set Plane}(cv:Convex ℝ S){a b c:Plane}(ha:a∈S)(hb:b∈S)(hc:c∈S):
 face a b c⊆S:=convexHull_min (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha (And.intro hb hc)) cv
end A3Fold.Tetra

-- A3RefineTriangles
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
/-- Actual finite triangular refinement, not a local chart selection. -/
inductive Cover (q:Set Plane→Prop):Set Plane→Prop where
 | tri (a b c:Plane)(ok:q (face a b c)):Cover q (face a b c)
 | union {S T:Set Plane}:Cover q S → Cover q T → Cover q (S∪T)
theorem Cover.mono {q r:Set Plane→Prop}{S:Set Plane}(v:Cover q S)(h:∀C,q C → r C):Cover r S:=by
 induction v with
 | tri a b c ok=>exact .tri _ _ _ (h _ ok)
 | union _ _ ih jk=>exact .union ih jk
theorem edge_cross (F:Plane→ᵃ[ℝ]ℝ){a b:Plane}(ha:F a≤0)(hb:0≤F b):
 ∃p∈segment ℝ a b,F p=0:=by
 have h:(0:ℝ)∈segment ℝ (F a) (F b):=by rw [segment_eq_Icc (ha.trans hb)];exact ⟨ha,hb⟩
 rw [←image_segment ℝ F] at h;exact h
theorem cut_one (C D:Set Plane)(cC:Convex ℝ C)(cD:Convex ℝ D)
 (cross:∀a∈C,∀b∈D,∃p∈segment ℝ a b,p∈C∩D){a b c:Plane}(ha:a∈C)(hb:b∈D)(hc:c∈D):
 Cover (fun v=>v⊆C ∨ v⊆D) (face a b c):=by
 obtain ⟨u,hab,uC,uD⟩:=cross _ ha _ hb
 obtain ⟨v,hac,vC,vD⟩:=cross _ ha _ hc
 rw [two_cuts _ _ _ _ _ hab hac]
 exact .union (.union (.tri _ _ _ (.inl (face_subset cC ha vC uC)))
   (.tri _ _ _ (.inr (face_subset cD vD hc uD)))) (.tri _ _ _ (.inr (face_subset cD uD hb hc)))
theorem cut_triangle (C D:Set Plane)(cC:Convex ℝ C)(cD:Convex ℝ D)(both:∀x,x∈C ∨ x∈D)
 (cross:∀a∈C,∀b∈D,∃p∈segment ℝ a b,p∈C∩D)(a b c:Plane):
 Cover (fun v=>v⊆C ∨ v⊆D) (face a b c):=by
 have rev:∀a∈D,∀b∈C,∃p∈segment ℝ a b,p∈D∩C:=by
   intro i hi j hj;obtain ⟨k,seg,kC,kD⟩:=cross j hj i hi
   exact ⟨k,segment_symm ℝ i j ▸ seg,kD,kC⟩
 have flip(x y z:Plane)(h:x∈D)(g:y∈C)(k:z∈C):Cover (fun v=>v⊆C ∨ v⊆D) (face x y z):=
   (cut_one D C cD cC rev h g k).mono (fun _ q=>q.symm)
 rcases both a with ha|ha <;> rcases both b with hb|hb <;> rcases both c with hc|hc
 · exact .tri _ _ _ (.inl (face_subset cC ha hb hc))
 · rw [(face_perm a b c).2.2,(face_perm b c a).2.1];exact flip c b a hc hb ha
 · rw [(face_perm a b c).2.1];exact flip b a c hb ha hc
 · exact cut_one C D cC cD cross ha hb hc
 · exact flip a b c ha hb hc
 · rw [(face_perm a b c).2.1];exact cut_one C D cC cD cross hb ha hc
 · rw [(face_perm a b c).2.2,(face_perm b c a).2.1];exact cut_one C D cC cD cross hc hb ha
 · exact .tri _ _ _ (.inr (face_subset cD ha hb hc))
end A3Fold.Tetra

-- A3RefinementCore
-- Begin A3FiniteRefinement.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
theorem triple (a b c:Plane):triangle ![a,b,c]=face a b c:=by
 unfold triangle face;congr 1;ext x;constructor
 · rintro ⟨i,rfl⟩;fin_cases i <;> simp
 · rintro (rfl|rfl|h)
   · exact ⟨0,rfl⟩
   · exact ⟨1,rfl⟩
   · exact ⟨2,(Set.mem_singleton_iff.mp h).symm⟩
theorem finite_cover {q:Set Plane→Prop}{S:Set Plane}(v:Cover q S):
 ∃F:Finset (Fin 3→Plane),S=⋃v∈F,triangle v ∧ ∀v∈F,q (triangle v):=by
 classical
 induction v with
 | tri a b c ok=>
   refine ⟨{![a,b,c]},by simp [triple],?_⟩
   intro w h;rw [Finset.mem_singleton.mp h,triple];exact ok
 | @union A B a b ia ib=>
   obtain ⟨F,AF,f⟩:=ia;obtain ⟨G,BG,g⟩:=ib
   refine ⟨F∪G,?_,?_⟩
   · rw [AF,BG];ext x;simp only [mem_union,mem_iUnion,exists_prop,Finset.mem_union]
     constructor
     · rintro (⟨w,hw,hx⟩|⟨w,hw,hx⟩)
       · exact ⟨w,Or.inl hw,hx⟩
       · exact ⟨w,Or.inr hw,hx⟩
     · rintro ⟨w,hw,hx⟩;rcases hw with left|right
       · exact Or.inl ⟨w,left,hx⟩
       · exact Or.inr ⟨w,right,hx⟩
   · intro w hw;rcases Finset.mem_union.mp hw with hh|hh;exact f _ hh;exact g _ hh
/-- Each new crease can be imposed after the previous ones, independently on
each existing triangular chart. -/
theorem Cover.bind {p q:Set Plane→Prop}{S:Set Plane}(v:Cover p S)
 (next:∀a b c:Plane,p (face a b c) → Cover q (face a b c)):Cover q S:=by
 induction v with
 | tri a b c ok=>exact next _ _ _ ok
 | union _ _ ih jk=>exact .union ih jk
theorem Cover.within {q:Set Plane→Prop}{S T:Set Plane}(v:Cover q S)(h:S⊆T):
 Cover (fun v=>q v ∧ v⊆T) S:=by
 induction v with
 | tri a b c ok=>exact .tri _ _ _ ⟨ok,h⟩
 | union _ _ ih jk=>
   exact .union (ih (subset_union_left.trans h)) (jk (subset_union_right.trans h))
end A3Fold.Tetra

-- Begin A3CreaseRefinement.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
theorem affine_cut (F:Plane→ᵃ[ℝ]ℝ)(a b c:Plane):
 Cover (fun v=>v⊆{x|F x≤0} ∨ v⊆{x|0≤F x}) (face a b c):=by
 apply cut_triangle _ _ ((convex_Iic (0:ℝ)).affine_preimage F) ((convex_Ici (0:ℝ)).affine_preimage F)
 · intro x;exact le_total (F x) 0
 · intro i hi j hj;obtain ⟨p,hp,e⟩:=edge_cross F hi hj
   exact ⟨p,hp,e.le,e.ge⟩
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def RigidOn (f:Plane→X)(S:Set Plane):Prop:=∃E:Plane→ᵃⁱ[ℝ]X,∀x∈S,f x=E x
theorem crease_post (f:Plane→X)(g:X→Y)(S:Set Plane)(old:Cover (RigidOn f) S)
 (split:∀(E:Plane→ᵃⁱ[ℝ]X)(a b c:Plane),(∀x∈face a b c,f x=E x)→
   ∃(F:Plane→ᵃ[ℝ]ℝ)(A B:Plane→ᵃⁱ[ℝ]Y),
    (∀x∈face a b c,F x≤0 → g (f x)=A x) ∧ (∀x∈face a b c,0≤F x → g (f x)=B x)):
 Cover (RigidOn (g∘f)) S:=by
 apply old.bind;intro a b c ok;obtain ⟨E,h⟩:=ok
 obtain ⟨F,A,B,lo,hi⟩:=split E a b c h
 apply ((affine_cut F a b c).within (Subset.rfl)).mono
 intro w wh;rcases wh with ⟨q,inc⟩
 rcases q with below|above
 · exact ⟨A,fun x hx=>lo x (inc hx) (below hx)⟩
 · exact ⟨B,fun x hx=>hi x (inc hx) (above hx)⟩
end A3Fold.Tetra

-- Begin A3MirrorCreases.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Any finite succession of planar mirrors has an honest finite crease pattern,
including all layers of a nonconvex raw blank and both sides of each equality. -/
theorem mirror_post (f:Plane→X)(g:X→Y)(S:Set Plane)(old:Cover (RigidOn f) S)
 (L:X→ᵃ[ℝ]ℝ)(A B:X→ᵃⁱ[ℝ]Y)(low:∀x,L x≤0 → g x=A x)(high:∀x,0≤L x → g x=B x):
 Cover (RigidOn (g∘f)) S:=by
 apply crease_post f g S old;intro E a b c e
 refine ⟨L.comp E.toAffineMap,A.comp E,B.comp E,?_,?_⟩
 · intro x hx h;rw [e x hx];exact low _ h
 · intro x hx h;rw [e x hx];exact high _ h
theorem registered_pattern (P:Blank)(f:Plane→Space)(whole:∀ t:Fin 3→Plane,
 Cover (RigidOn f) (triangle t)):HasCreasePattern P (fun p=>f p.val):=by
 classical
 obtain ⟨n,v,raw⟩:=P.polygonal
 choose F cov ok using fun i:Fin n=>finite_cover (whole (v i))
 let Q:Finset (Fin 3→Plane):=Finset.univ.biUnion F
 let e:=Fintype.equivFin Q
 let w:=fun j:Fin (Fintype.card Q)=>(e.symm j).val
 refine ⟨_,w,?_,?_⟩
 · ext x;rw [raw];constructor
   · intro hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx;rw [cov i] at hi
     obtain ⟨s,hs⟩:=mem_iUnion.mp hi;obtain ⟨sv,sx⟩:=mem_iUnion.mp hs
     let j:Q:=⟨s,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,sv⟩⟩
     apply mem_iUnion.mpr;exact ⟨e j,by simpa only [w,e.symm_apply_apply,j] using sx⟩
   · intro hx;obtain ⟨j,hj⟩:=mem_iUnion.mp hx
     obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (e.symm j).property
     apply mem_iUnion.mpr;refine ⟨i,?_⟩;rw [cov i];exact mem_iUnion.mpr ⟨w j,mem_iUnion.mpr ⟨hi,hj⟩⟩
 · intro j;obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (e.symm j).property
   obtain ⟨E,eq⟩:=ok i (w j) hi;exact ⟨E,fun x hx=>eq x.val hx⟩
end A3Fold.Tetra

-- A3MirrorTransform
open scoped RealInnerProductSpace
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set
noncomputable def mirrorEquiv (n:Plane)(b:ℝ):Plane≃ᵃⁱ[ℝ]Plane:=
 (Submodule.reflection (ℝ ∙ n)ᗮ).toAffineIsometryEquiv.trans
 (AffineIsometryEquiv.constVAdd ℝ Plane ((2*b/‖n‖^2) • n))
theorem mirror_value (n x:Plane)(b:ℝ):mirrorEquiv n b x=x-(2*(⟪n,x⟫-b)/‖n‖^2) • n:=by
 change (2*b/‖n‖^2) • n+(ℝ ∙ n)ᗮ.reflection x=_
 rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,two_smul]
 module
noncomputable def foldAt (n:Plane)(b:ℝ)(x:Plane):Plane:=x-(2*max 0 (⟪n,x⟫-b)/‖n‖^2) • n
theorem fold_chart {f:Plane→Plane}{S:Set Plane}(old:Cover (RigidOn f) S)(n:Plane)(b:ℝ):
 Cover (RigidOn (foldAt n b∘f)) S:=by
 let w:Plane→ᵃ[ℝ]ℝ:=(innerSL ℝ n).toLinearMap.toAffineMap-AffineMap.const ℝ Plane b
 apply mirror_post f (foldAt n b) S old w (AffineIsometry.id) (mirrorEquiv n b).toAffineIsometry
 · intro x hx;change ⟪n,x⟫-b≤0 at hx
   simp [foldAt,max_eq_left hx]
 · intro x hx;change 0≤⟪n,x⟫-b at hx
   change foldAt n b x=mirrorEquiv n b x
   rw [mirror_value,foldAt,max_eq_right hx]
end A3Fold.Tetra

-- A3FoldArithmetic
-- Begin A3IntervalCapture.
namespace A3Fold.Tetra
noncomputable def wedge (a t:ℝ):ℝ:=abs (a-abs (t-a))
theorem wedge_step {a t:ℝ}(pa:0 ≤ a)(pt:0 ≤ t):
 wedge a t ≤ max a (t-2*a):=by
 unfold wedge
 by_cases h:t ≤ a
 · rw [abs_of_nonpos (sub_nonpos.mpr h)]
   have q:0 ≤ a-(-(t-a)):=by linarith
   rw [abs_of_nonneg q];exact (by linarith : a- -(t-a) ≤ a) |>.trans (le_max_left _ _)
 · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
   by_cases hh:t ≤ 2*a
   · rw [abs_of_nonneg (by linarith : 0 ≤ a-(t-a))]
     exact (by linarith : a-(t-a) ≤ a) |>.trans (le_max_left _ _)
   · rw [abs_of_nonpos (by linarith : a-(t-a) ≤ 0)]
     exact (by linarith : -(a-(t-a)) ≤ t-2*a) |>.trans (le_max_right _ _)
theorem wedge_iter {a T:ℝ}(pa:0 ≤ a)(r:ℕ→ℝ)(rp:∀ k,0 ≤ r k)(at0:r 0 ≤ T)
 (step:∀ k,r (k+1)=wedge a (r k))(N:ℕ):
 r N ≤ max a (T-(N:ℝ)*(2*a)):=by
 induction N with
 | zero=> simpa using at0.trans (le_max_right a T)
 | succ j ih=>
   rw [step];apply (wedge_step pa (rp _)).trans
   apply max_le (le_max_left _ _)
   rcases le_total a (T-(j:ℝ)*(2*a)) with q|q
   · rw [max_eq_right q] at ih
     apply le_trans _ (le_max_right _ _)
     push_cast;linarith
   · rw [max_eq_left q] at ih
     exact (by linarith : r j-2*a ≤ a).trans (le_max_left _ _)

noncomputable def lower (p x:ℝ):ℝ:=p+|x-p|
noncomputable def upper (p x:ℝ):ℝ:=p-|x-p|
theorem lower_identity {p x:ℝ}(h:p≤x):lower p x=x:=by rw [lower,abs_of_nonneg (sub_nonneg.mpr h)];ring
theorem upper_identity {p x:ℝ}(h:x≤p):upper p x=x:=by rw [upper,abs_of_nonpos (sub_nonpos.mpr h)];ring
theorem two_folds (a x:ℝ):lower 0 (upper a x)=wedge a x:=by simp [lower,upper,wedge]
theorem interval_capture (a T:ℝ)(pa:0<a):
 ∃N:ℕ,∀x:ℝ,|x|≤T→
  ((fun y=>lower 0 (upper a y))^[N]) (lower 0 x)∈Set.Icc (0:ℝ) a:=by
 obtain ⟨N,hN⟩:=exists_nat_gt (T/(2*a))
 refine ⟨N,?_⟩;intro x hx
 let r:=fun k:ℕ=>((fun y=>lower 0 (upper a y))^[k]) (lower 0 x)
 have step(k:ℕ):r (k+1)=wedge a (r k):=by simp only [r,Function.iterate_succ_apply',two_folds]
 have rpos(k:ℕ):0≤r k:=by
   cases k with
   | zero=>change 0≤0+|x-0|;positivity
   | succ k=>rw [step];exact abs_nonneg _
 have bound:=wedge_iter pa.le r rpos (show r 0≤T by simpa [r,lower] using hx) step N
 have large:T<(N:ℝ)*(2*a):=(div_lt_iff₀ (by linarith:0<2*a)).mp hN
 exact ⟨rpos N,bound.trans (max_le le_rfl (by linarith))⟩
end A3Fold.Tetra

-- Begin A3TrapezoidFold.
namespace A3Fold.Tetra
def strip (x y:ℝ):Prop:= -25≤x ∧ x≤25 ∧ 0≤y ∧ y≤20
def trap (x y:ℝ):Prop:=0≤y ∧ y≤20 ∧ 9*y≤20*(x+25) ∧ 9*y≤20*(25-x)
noncomputable def spill (x y:ℝ):ℝ:=max 0 (9*y-20*(x+25))
noncomputable def cutLeft (x y:ℝ):ℝ×ℝ:=(x+40*spill x y/481,y-18*spill x y/481)
/-- The reflected left corner stays in the fan and never even reaches
the right wall. This is actual finite clipping of the material, not discard. -/
theorem corner_reflected {x y:ℝ}(h:strip x y)(away:0≤9*y-20*(x+25)):
 trap (cutLeft x y).1 (cutLeft x y).2:=by
 rcases h with ⟨lx,ux,ly,uy⟩
 simp only [cutLeft,spill,max_eq_right away,trap]
 constructor;· linarith
 constructor;· linarith
 constructor <;> linarith
theorem corner_fixed {x y:ℝ}(h:9*y≤20*(x+25)):cutLeft x y=(x,y):=by
 simp [cutLeft,spill,max_eq_left (sub_nonpos.mpr h)]
theorem trap_mirror {x y:ℝ}:trap (-x) y↔trap x y:=by
 unfold trap;constructor <;> rintro ⟨a,b,c,d⟩ <;> refine ⟨a,b,?_,?_⟩ <;> linarith
theorem trap_inside {x y:ℝ}(h:trap x y):strip x y:=by
 obtain ⟨a,b,c,d⟩:=h;exact ⟨by linarith,by linarith,a,b⟩
theorem corner_phase {x y:ℝ}(h:strip x y):
 strip (cutLeft x y).1 (cutLeft x y).2 ∧
 9*(cutLeft x y).2≤20*((cutLeft x y).1+25):=by
 by_cases g:9*y≤20*(x+25)
 · rw [corner_fixed g];exact ⟨h,g⟩
 · have k:=corner_reflected h (sub_nonneg.mpr (le_of_not_ge g));exact ⟨trap_inside k,k.2.2.1⟩
noncomputable def fanFold (x y:ℝ):ℝ×ℝ:=
 let q:=cutLeft x y
 let p:=cutLeft (-q.1) q.2
 (-p.1,p.2)
theorem into_fan {x y:ℝ}(h:strip x y):trap (fanFold x y).1 (fanFold x y).2:=by
 obtain ⟨h1,left⟩:=corner_phase h
 let q:=cutLeft x y;change strip q.1 q.2 at h1;change 9*q.2≤20*(q.1+25) at left
 rcases h1 with ⟨lb,ub,lo,hi⟩
 have inv:strip (-q.1) q.2:=⟨by linarith,by linarith,lo,hi⟩
 change trap (-(cutLeft (-q.1) q.2).1) (cutLeft (-q.1) q.2).2
 by_cases g:9*q.2≤20*(-q.1+25)
 · rw [corner_fixed g];simp only [neg_neg];exact ⟨lo,hi,left,by linarith⟩
 · exact trap_mirror.mpr (corner_reflected inv (sub_nonneg.mpr (le_of_not_ge g)))
theorem keeps_fan {x y:ℝ}(h:trap x y):fanFold x y=(x,y):=by
 unfold fanFold;rw [corner_fixed h.2.2.1]
 have g:9*y≤20*(-x+25):=by linarith [h.2.2.2]
 change (-(cutLeft (-x) y).1,(cutLeft (-x) y).2)=(x,y)
 rw [corner_fixed g];simp
end A3Fold.Tetra

-- A3SubmissionGeometryBase
namespace A3Fold
open Set Topology OMA.S_mo_395834
open scoped RealInnerProductSpace
abbrev Plane:=EuclideanSpace ℝ (Fin 2)
abbrev Space:=EuclideanSpace ℝ (Fin 3)
theorem norm_sq_3(x:Space):‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2:=by
 simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,add_assoc]
theorem inner_3(x y:Space):⟪x,y⟫=x 0*y 0+x 1*y 1+x 2*y 2:=by
 simp [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply,add_assoc,mul_comm]
theorem ambient_intrinsic {S:Set Plane}(room:(interior S).Nonempty):intrinsicInterior ℝ S=interior S:=by
 apply subset_antisymm _ interior_subset_intrinsicInterior
 have top:affineSpan ℝ S=⊤:=affineSpan_eq_top_of_nonempty_interior (room.mono (interior_mono (subset_convexHull ℝ S)))
 have op:IsOpen ((affineSpan ℝ S):Set Plane):=by rw [top];exact isOpen_univ
 rintro p hp;obtain ⟨z,hz,rfl⟩:=mem_intrinsicInterior.mp hp
 have om:IsOpenMap (fun x:affineSpan ℝ S=>x.val):=op.isOpenMap_subtype_val
 exact (om.preimage_interior_eq_interior_preimage continuous_subtype_val S).symm.subset hz
noncomputable def flatLin:Plane →ₗᵢ[ℝ] Space where
 toFun:=flat
 map_add' x y:=by ext i;fin_cases i <;> simp [flat]
 map_smul' t x:=by ext i;fin_cases i <;> simp [flat]
 norm_map' x:=by
   change ‖flat x‖=‖x‖
   apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   simp [EuclideanSpace.real_norm_sq_eq,flat,Fin.sum_univ_succ]
end A3Fold

-- A3AxisMirrors
namespace A3Fold.Tetra
open scoped RealInnerProductSpace
def dx (s:ℝ):Plane:=!₂[s,0]
def dy (s:ℝ):Plane:=!₂[0,s]
theorem inner2 (x y:Plane):⟪x,y⟫=x 0*y 0+x 1*y 1:=by
 simp [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply,mul_comm]
theorem norm2 (x:Plane):‖x‖^2=(x 0)^2+(x 1)^2:=by
 simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
theorem abs_folds (p x:ℝ):x+2*max 0 (p-x)=lower p x ∧ x-2*max 0 (x-p)=upper p x:=by
 rcases le_total x p with h|h
 · rw [lower,upper,abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
   constructor <;> ring
 · rw [lower,upper,abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
   constructor <;> ring
theorem upper_x (p:ℝ)(q:Plane):foldAt (dx 1) p q= !₂[upper p (q 0),q 1]:=by
 ext i;fin_cases i <;> simp [foldAt,inner2,norm2,dx,←(abs_folds p (q 0)).2]
theorem lower_x (p:ℝ)(q:Plane):foldAt (dx (-1)) (-p) q= !₂[lower p (q 0),q 1]:=by
 have e:-(q 0)- -p=p-q 0:=by ring
 ext i;fin_cases i <;> simp [foldAt,inner2,norm2,dx,e,←(abs_folds p (q 0)).1]
theorem upper_y (p:ℝ)(q:Plane):foldAt (dy 1) p q= !₂[q 0,upper p (q 1)]:=by
 ext i;fin_cases i <;> simp [foldAt,inner2,norm2,dy,←(abs_folds p (q 1)).2]
theorem lower_y (p:ℝ)(q:Plane):foldAt (dy (-1)) (-p) q= !₂[q 0,lower p (q 1)]:=by
 have e:-(q 1)- -p=p-q 1:=by ring
 ext i;fin_cases i <;> simp [foldAt,inner2,norm2,dy,e,←(abs_folds p (q 1)).1]
end A3Fold.Tetra

-- A3ComposeAmbient
namespace A3Fold.Cup
section
namespace FlatEar
open Set Topology
variable {P X Y:Type*} [TopologicalSpace P] [CompactSpace P] [MetricSpace X] [MetricSpace Y]
/-- A continuous ambient motion need not be globally uniformly continuous.
On a tube around the moving paper packet its input error has one modulus
valid for every time and every material point. -/
theorem tube_control (A:C(unitInterval×X,Y))(k:C(P,X)){ε:ℝ}(ep:0<ε):
 ∃ δ:ℝ,0<δ ∧ ∀ t:unitInterval,∀ p:P,∀ y:X,dist y (k p)<δ→dist (A (t,y)) (A (t,k p))<ε:=by
 let S: Set (unitInterval×X):=univ ×ˢ range k
 have sc:IsCompact S:=isCompact_univ.prod (isCompact_range k.continuous)
 have uc:=sc.uniformContinuousAt_of_continuousAt A (fun x _=>A.continuous.continuousAt)
   (Metric.dist_mem_uniformity ep)
 obtain ⟨δ,dp,bd⟩:=Metric.mem_uniformity_dist.mp uc
 refine ⟨δ,dp,?_⟩;intro t p y h
 have hm:(t,k p)∈S:=⟨mem_univ _,mem_range_self p⟩
 have hd:dist (t,k p) (t,y)<δ:=by simpa [Prod.dist_eq,dist_comm (k p) y] using h
 exact (dist_comm _ _).trans_lt (bd hd hm)
end FlatEar
end

section
namespace FlatEar
open Set
abbrev Clock := Set.Icc (0:ℝ) 1
def early (t:Clock):Clock:=⟨min 1 (2*t.val),le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩
def late (t:Clock):Clock:=⟨max 0 (2*t.val-1),le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩
theorem early_cont : Continuous early := by unfold early;fun_prop
theorem late_cont : Continuous late := by unfold late;fun_prop
variable {P X:Type*} [TopologicalSpace P] [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
def splice (F G:C(Clock×P,X)):C(Clock×P,X):=
 ⟨fun z=>F (early z.1,z.2)+G (late z.1,z.2)-G (0,z.2),
  ((F.continuous.comp ((early_cont.comp continuous_fst).prodMk continuous_snd)).add
   (G.continuous.comp ((late_cont.comp continuous_fst).prodMk continuous_snd))).sub
   (G.continuous.comp (continuous_const.prodMk continuous_snd))⟩
theorem splice_piece (F G:C(Clock×P,X))(seam:∀ p, F (1,p)=G (0,p))(t:Clock) :
 (∀ p,splice F G (t,p)=F (early t,p)) ∨ (∀ p,splice F G (t,p)=G (late t,p)) := by
 by_cases h:2*t.val≤1
 · left;have z:late t=0:=by apply Subtype.ext;exact max_eq_left (by linarith)
   intro p;change _+G (late t,p)-G (0,p)=_;rw [z];abel
 · right;have z:early t=1:=by apply Subtype.ext;exact min_eq_left (le_of_not_ge h)
   intro p;change F (early t,p)+_-_= _;rw [z,seam];abel
theorem splice_preserves (F G:C(Clock×P,X))(seam:∀ p,F (1,p)=G (0,p))
 (φ:(P→X)→Prop)(a:∀ t,φ (fun p=>F (t,p)))(b:∀ t,φ (fun p=>G (t,p)))(t:Clock):
 φ (fun p=>splice F G (t,p)):=by
 rcases splice_piece F G seam t with a'|b'
 · simpa only [a'] using a (early t)
 · simpa only [b'] using b (late t)
end FlatEar
end

section
namespace FlatEar
open Set
variable {P X:Type*} [TopologicalSpace P] [NormedAddCommGroup X]
theorem splice_left (F G:C(Clock×P,X))(t:Clock)(h:2*t.val≤1)(p:P):
 splice F G (t,p)=F (early t,p):=by
 have z:late t=0:=by apply Subtype.ext;exact max_eq_left (by linarith)
 change _+G (late t,p)-G (0,p)=_;rw [z];abel
theorem splice_right (F G:C(Clock×P,X))(seam:∀ p,F (1,p)=G (0,p))(t:Clock)(h:1≤2*t.val)(p:P):
 splice F G (t,p)=G (late t,p):=by
 have z:early t=1:=by apply Subtype.ext;exact min_eq_left h
 change F (early t,p)+_-_= _;rw [z,seam];abel
theorem splice_start (F G:C(Clock×P,X))(p:P):splice F G (0,p)=F (0,p):=by
 have eq:early 0=0:=by apply Subtype.ext;norm_num [early]
 rw [splice_left _ _ _ (by norm_num),eq]
theorem splice_end (F G:C(Clock×P,X))(seam:∀ p,F (1,p)=G (0,p))(p:P):splice F G (1,p)=G (1,p):=by
 rw [splice_right _ _ seam _ (by norm_num)]
 have eq:late 1=1:=by apply Subtype.ext;norm_num [late]
 rw [eq]
theorem splice_near (F G E J:C(Clock×P,X))(seam:∀ p,F (1,p)=G (0,p))(matchE:∀ p,E (1,p)=J (0,p))
 {ε:ℝ}(nearF:∀ z,dist (E z) (F z)<ε)(nearG:∀ z,dist (J z) (G z)<ε)(z:Clock×P):
 dist (splice E J z) (splice F G z)<ε:=by
 obtain ⟨t,p⟩:=z
 by_cases h:2*t.val≤1
 · rw [splice_left _ _ _ h,splice_left _ _ _ h];exact nearF _
 · rw [splice_right _ _ matchE _ (le_of_not_ge h),splice_right _ _ seam _ (le_of_not_ge h)];exact nearG _
end FlatEar
end

end A3Fold.Cup

-- A3TrackStack
namespace A3Fold.Cup
section
namespace FlatEar
open Set
variable {P X:Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup X]
/-- Ambient approximation along a chosen nominal layer, without requiring
a globally bounded Lipschitz constant for any actual isotopy. -/
def Tracks (s:C(P,X))(R:C(Clock×P,X)):Prop:=
 ∀ ε:ℝ,0<ε→∃ G:C(Clock×X,X),(∀ z:X,G (0,z)=z) ∧ (∀ t:Clock,Function.Injective (fun y:X=>G (t,y))) ∧
   ∀ t:Clock,∀ p:P,dist (G (t,s p)) (R (t,p))<ε
def last (R:C(Clock×P,X)):C(P,X):=R.comp ((ContinuousMap.const _ (1:Clock)).prodMk (.id _))
def after (B A:C(Clock×X,X)):C(Clock×X,X):=B.comp (ContinuousMap.fst.prodMk ((last A).comp ContinuousMap.snd))
theorem stopped_join (A B:C(Clock×X,X))(b0:∀ z:X,B (0,z)=z)(x:X):A (1,x)=after B A (0,x):=(b0 _).symm
/-- Composing small perturbations in reverse tolerance order is sufficient.
This realizes an arbitrarily long finite ear removal with genuine
time-coherent embedded layers, even at already stacked paper. -/
theorem join_tracks (s:C(P,X))(R Q:C(Clock×P,X))(seam:∀ p:P,R (1,p)=Q (0,p))
 (one:Tracks s R)(two:Tracks (last R) Q):Tracks s (splice R Q):=by
 intro ε ep
 obtain ⟨B,b0,bi,bnear⟩:=two (ε/2) (half_pos ep)
 obtain ⟨δ,dp,ctrl⟩:=tube_control B (last R) (half_pos ep)
 obtain ⟨A,a0,ai,anear⟩:=one (min ε δ) (lt_min ep dp)
 let H:=splice A (after B A)
 have seamH:=stopped_join A B b0
 refine ⟨H,fun x=>(splice_start _ _ x).trans (a0 x),?_,?_⟩
 · apply splice_preserves _ _ seamH Function.Injective ai
   exact fun t=>(bi t).comp (ai 1)
 · intro t p;by_cases hr:2*t.val≤1
   · change dist (splice A _ (t,s p)) (splice R _ (t,p))<ε
     rw [splice_left _ _ _ hr,splice_left _ _ _ hr]
     exact (anear _ p).trans_le (min_le_left _ _)
   · change dist (splice A _ (t,s p)) (splice R _ (t,p))<ε
     rw [splice_right _ _ seamH _ (le_of_not_ge hr),splice_right _ _ seam _ (le_of_not_ge hr)]
     have small:=ctrl (late t) p (A (1,s p)) ((anear 1 p).trans_le (min_le_right _ _))
     change dist (after B A (late t,s p)) (B (late t,last R p))<ε/2 at small
     exact (dist_triangle (after B A (late t,s p)) (B (late t,last R p)) (Q (late t,p))).trans_lt (by linarith [bnear (late t) p])
end FlatEar
end

section
namespace FlatEar
open Set Topology
variable {P S X Y:Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace S] [CompactSpace S]
 [NormedAddCommGroup X] [NormedAddCommGroup Y]
def changeFloor (e:C(P,S))(F:C(Clock×S,X)):C(Clock×P,X):=F.comp (ContinuousMap.fst.prodMk (e.comp ContinuousMap.snd))
theorem track_floor {s:C(S,X)} {F:C(Clock×S,X)} (e:C(P,S))(h:Tracks s F):Tracks (s.comp e) (changeFloor e F):=by
 intro ε ep;obtain ⟨G,st,inj,near⟩:=h ε ep;exact ⟨G,st,inj,fun t p=>near t (e p)⟩
theorem track_coords (U:X≃ₜY)(s:C(P,X))(F:C(Clock×P,X))(h:Tracks s F):
 Tracks ((⟨U,U.continuous⟩ : C(X,Y)).comp s) ((⟨U,U.continuous⟩ : C(X,Y)).comp F):=by
 intro ε ep
 let W:C(Clock×X,Y):=(⟨U,U.continuous⟩ : C(X,Y)).comp ContinuousMap.snd
 obtain ⟨δ,dp,bd⟩:=tube_control W F ep
 obtain ⟨G,st,inj,near⟩:=h δ dp
 let A:C(Clock×Y,Y):=(⟨U,U.continuous⟩ : C(X,Y)).comp (G.comp (ContinuousMap.fst.prodMk ((⟨U.symm,U.symm.continuous⟩ : C(Y,X)).comp ContinuousMap.snd)))
 refine ⟨A,?_,?_,?_⟩
 · intro y;change U (G (0,U.symm y))=y;rw [st,U.apply_symm_apply]
 · intro t;exact U.injective.comp ((inj t).comp U.symm.injective)
 · intro t p;change dist (U (G (t,U.symm (U (s p))))) (U (F (t,p)))<ε
   rw [U.symm_apply_apply];exact bd 0 (t,p) _ (near t p)
theorem tracked_layers {s:C(P,X)} (si:Function.Injective s) {F:C(Clock×P,X)} (h:Tracks s F):
 ∀ ε:ℝ,0<ε→∃ G:C(Clock×P,X),(∀ p,G (0,p)=s p) ∧ (∀ t,Function.Injective (fun p:P=>G (t,p))) ∧
  ∀ z,dist (G z) (F z)<ε:=by
 intro ε ep;obtain ⟨B,st,inj,near⟩:=h ε ep
 refine ⟨B.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd)),fun p=>st _,fun t=>(inj t).comp si,fun z=>near z.1 z.2⟩
end FlatEar
end

end A3Fold.Cup

-- A3CreaseLengths
namespace A3Fold
section
namespace VesselVariation
open Set Filter Topology
/-- In a finite closed time cover one may transmit a property forward between any two times
in the same piece, even though no finite partition into intervals avoiding creases need exist. -/
theorem last_visit {ι:Type*} [Finite ι] (B:ι→Set unitInterval) (closed:∀ i,IsClosed (B i))
    (cover:∀ x,∃ i,x∈B i) {a b:unitInterval} (ab:a≤b) (P:unitInterval→Prop) (pa:P a)
    (jump:∀ i x y, a≤x → x≤y → y≤b → x∈B i → y∈B i → P x → P y) : P b := by
 classical
 let D:=fun i=>Icc a b ∩ B i
 have md(i):IsCompact (D i):=isCompact_Icc.inter_right (closed i)
 let L:=fun i=>if h:(D i).Nonempty then ((md i).exists_isGreatest h).choose else a
 have leg(i)(h:(D i).Nonempty):IsGreatest (D i) (L i):=by
   simpa [L,h] using ((md i).exists_isGreatest h).choose_spec
 let S: Set unitInterval := insert a (range L) ∩ {t | a≤t ∧ t≤b ∧ P t}
 have sf:S.Finite:=((Set.finite_range L).insert a).inter_of_left _
 have sa:a∈S:=⟨mem_insert a _,le_rfl,ab,pa⟩
 obtain ⟨m,hm⟩:=sf.isCompact.exists_isGreatest ⟨a,sa⟩
 obtain ⟨_,am,mb,pm⟩:=hm.1
 rcases mb.eq_or_lt with rfl|mb
 · exact pm
 · exfalso
   let U:Set unitInterval:={y | ∀ i, y∈B i → m∈B i}
   have hu : U∈𝓝 m := by
     change ∀ᶠ y in 𝓝 m, ∀ i, y∈B i → m∈B i
     rw [Filter.eventually_all]
     intro i;by_cases h:m∈B i
     · exact Filter.Eventually.of_forall (fun _ _=>h)
     · filter_upwards [(closed i).isOpen_compl.mem_nhds h] with z hz
       exact fun q=>(hz q).elim
   have hmcl:m∈closure (Ioc m b):=by rw [closure_Ioc mb.ne]; exact ⟨le_rfl,mb.le⟩
   obtain ⟨y,hy,my,yb⟩:=(mem_closure_iff_nhds.mp hmcl) U hu
   obtain ⟨i,hi⟩:=cover y
   have yd:y∈D i:=⟨⟨am.trans my.le,yb⟩,hi⟩
   have lg:=leg i ⟨y,yd⟩
   have ml:m<L i:=my.trans_le (lg.2 yd)
   have pl:=jump i m (L i) am ml.le lg.1.1.2 (hy i hi) lg.1.2 pm
   exact ml.not_ge (hm.2 ⟨Or.inr (mem_range_self i),lg.1.1.1,lg.1.1.2,pl⟩)
end VesselVariation
end

section
namespace VesselVariation
open Set
open scoped ENNReal
theorem curve_comparison {X Y ι:Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [Finite ι]
    (B:ι→Set unitInterval) (closed:∀ i,IsClosed (B i)) (cover:∀ x,∃ i,x∈B i)
    (f:unitInterval→X) (g:unitInterval→Y)
    (short:∀ i,∀ x ∈ B i,∀ y ∈ B i,edist (f x) (f y)≤edist (g x) (g y)) :
    eVariationOn f univ ≤ eVariationOn g univ := by
 have one {a b:unitInterval} (ab:a≤b) : edist (f a) (f b) ≤ eVariationOn g (Icc a b) := by
   apply last_visit B closed cover ab (fun x=>edist (f a) (f x) ≤ eVariationOn g (Icc a x)) (by simp)
   intro i x y ax xy _ hx hy h
   calc
    _ ≤ edist (f a) (f x) + edist (f x) (f y) := edist_triangle _ _ _
    _ ≤ eVariationOn g (Icc a x) + eVariationOn g (Icc x y) :=
      add_le_add h ((short i x hx y hy).trans (eVariationOn.edist_le g (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy)))
    _ = _ := by simpa using eVariationOn.Icc_add_Icc g ax xy (mem_univ x)
 refine iSup_le fun ⟨n,⟨u,hu,_⟩⟩=>?_
 calc
   ∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i)) ≤
       ∑ i ∈ Finset.range n, eVariationOn g (Icc (u i) (u (i+1))) := by
      apply Finset.sum_le_sum;intro i _
      rw [edist_comm];exact one (hu (Nat.le_succ i))
   _ = _ := eVariationOn.sum' g hu
   _ ≤ _ := eVariationOn.mono g (subset_univ _)
end VesselVariation
end
open Set Filter Topology OMA.S_mo_395834
theorem crease_lengths {P:Blank}{f:P.region→Space}(charts:HasCreasePattern P f):PreservesMaterialLengths P f:=by
 obtain ⟨n,v,region,fits⟩:=charts
 intro γ
 let B:=fun i:Fin n=>(fun t:Time=>(γ t).val) ⁻¹' triangle (v i)
 have cl(i):IsClosed (B i):=((Set.finite_range (v i)).isClosed_convexHull ℝ).preimage (continuous_subtype_val.comp γ.continuous)
 have cv(t):∃ i,t∈B i:=by have h: (γ t).val∈⋃ i,triangle (v i):=region.subset (γ t).property;obtain ⟨i,hi⟩:=mem_iUnion.mp h;exact ⟨i,hi⟩
 have iso(i)(x:Time)(hx:x∈B i)(y:Time)(hy:y∈B i):edist (f (γ x)) (f (γ y))=edist (γ x).val (γ y).val:=by
   obtain ⟨A,eq⟩:=fits i;rw [eq _ hx,eq _ hy,A.isometry.edist_eq]
 exact le_antisymm (VesselVariation.curve_comparison B cl cv _ _ (fun i x hx y hy=>(iso i x hx y hy).le))
   (VesselVariation.curve_comparison B cl cv _ _ (fun i x hx y hy=>(iso i x hx y hy).ge))
end A3Fold

-- A3MaterialTransferCore
-- Begin A3FeasibleMotion.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834 A3Fold.Cup.FlatEar
/-- Each intermediate placement has a finite rigid cover. This is stronger
than the registration requires, and allows final arclength verification to
be done once, independently of all motion concatenations. -/
def FeasiblePath (P:Blank)(s e:C(P.region,Space)):Prop:=
 ∃F:C(Time×P.region,Space),(∀p,F (0,p)=s p) ∧ (∀p,F (1,p)=e p) ∧
 (∀t,HasCreasePattern P (fun p=>F (t,p))) ∧ Tracks s F
theorem FeasiblePath.join {P:Blank}{s m e:C(P.region,Space)}(sm:FeasiblePath P s m)(me:FeasiblePath P m e):
 FeasiblePath P s e:=by
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 obtain ⟨A,st,en,pa,ta⟩:=sm;obtain ⟨B,ss,ee,pb,tb⟩:=me
 have k:∀p,A (1,p)=B (0,p):=fun p=>(en p).trans (ss p).symm
 have t:last A=m:=ContinuousMap.ext (fun p=>en p)
 refine ⟨splice A B,fun p=>(splice_start A B p).trans (st p),fun p=>(splice_end A B k p).trans (ee p),?_,?_⟩
 · exact splice_preserves A B k (HasCreasePattern P) pa pb
 · exact join_tracks s A B k ta (t ▸ tb)
noncomputable def flatStart(P:Blank):C(P.region,Space):=⟨fun p=>flat p.val,flatLin.continuous.comp continuous_subtype_val⟩
theorem assemble_feasible {P:Blank}(V:Vessel)(e:C(P.region,Space))(path:FeasiblePath P (flatStart P) e)
 (shell:range e=V.shell):Nonempty (Wrapping P):=by
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 obtain ⟨F,z,one,pat,track⟩:=path
 have sI:Function.Injective (flatStart P):=flatLin.injective.comp Subtype.val_injective
 refine ⟨{vessel:=V,motion:=F,startsFlat:=z,inextensible:=?_,noncrossing:=?_,finalCreases:=pat 1,coversExactly:=?_}⟩
 · exact fun t=>crease_lengths (pat t)
 · exact tracked_layers sI track
 · simpa only [one] using shell
end A3Fold.Tetra

-- Begin A3SimilarityBlank.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
theorem image_triangle (e:Plane≃ᵃ[ℝ]Plane)(v:Fin 3→Plane):
 e '' triangle v=triangle (e∘v):=by
 change e.toAffineMap '' convexHull ℝ (range v)=_
 rw [e.toAffineMap.image_convexHull,←range_comp];rfl
noncomputable def imageBlank (e:Plane≃ᵃ[ℝ]Plane)(P:Blank):Blank where
 region:=e '' P.region
 polygonal:=by
   obtain ⟨n,v,raw⟩:=P.polygonal;refine ⟨n,fun i=>e∘v i,?_⟩
   rw [raw,image_iUnion];simp only [image_triangle]
 hasInterior:=by
   let h:=e.toContinuousAffineEquiv.toHomeomorph
   change (interior (h '' P.region)).Nonempty;rw [←h.image_interior];exact P.hasInterior.image h
 disk:=by
   let h:=e.toContinuousAffineEquiv.toHomeomorph
   exact ⟨(h.image P.region).symm.trans P.disk.some⟩
theorem circle_scaled_in (P:Blank)(S:Set Plane)(bound:Bornology.IsBounded S):
 ∃(c:Plane)(r:ℝ),0<r ∧ ∀x∈S,c+r • x∈P.region:=by
 obtain ⟨c,hc⟩:=P.hasInterior
 obtain ⟨ε,ep,inc⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
 obtain ⟨B,hB⟩:=Metric.isBounded_iff_subset_closedBall (0:Plane) |>.mp bound
 let d:=|B|+1
 have dp:0<d:=by dsimp [d];positivity
 let r:=ε/d
 have rp:0<r:=div_pos ep dp
 refine ⟨c,r,rp,?_⟩;intro x hx
 have le:‖x‖≤B:=by simpa using hB hx
 have lt:‖x‖<d:=by dsimp [d];linarith [le_abs_self B]
 apply inc;rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
 exact (mul_lt_mul_of_pos_left lt rp).trans_eq (div_mul_cancel₀ _ dp.ne')
end A3Fold.Tetra

-- Begin A3ScaleShift.
namespace A3Fold.Tetra
open OMA.S_mo_395834
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
noncomputable def scaleShift (r:ℝ)(nz:r≠0)(p:X):X≃ᵃ[ℝ]X:=
 (AffineEquiv.homothetyUnitsMulHom (0:X) (Units.mk0 r nz)).trans (AffineEquiv.constVAdd ℝ X p)
theorem scaleShift_apply (r:ℝ)(nz:r≠0)(p x:X):scaleShift r nz p x=r • x+p:=by
 change p+(AffineEquiv.homothetyUnitsMulHom (0:X) (Units.mk0 r nz)) x=_
 have h:(AffineEquiv.homothetyUnitsMulHom (0:X) (Units.mk0 r nz):X→X)=AffineMap.homothety 0 r:=rfl
 rw [congrFun h x];simp [AffineMap.homothety_apply,add_comm]
theorem scale_flat (r:ℝ)(nz:r≠0)(p x:Plane):
 scaleShift r nz (flat p) (flat x)=flat (scaleShift r nz p x):=by
 rw [scaleShift_apply,scaleShift_apply];change r • flatLin x+flatLin p=flatLin (r • x+p);rw [map_add,map_smul]
theorem scale_z (r:ℝ)(nz:r≠0)(p:Plane)(x:Space):
 scaleShift r nz (flat p) x 2=r*x 2:=by
 rw [scaleShift_apply];change r*x 2+0=_;ring
end A3Fold.Tetra

-- A3MirrorLiftCore
-- Begin A3ShearLift.
namespace A3Fold.Cup
section
namespace FlatEar
variable {X:Type*} [AddCommGroup X] [Module ℝ X]
/-- Two triangular shears implement any local planar fold with parallel
displacement across a single moving straight crease. -/
def send (axis:X) (lift:X→ℝ) (p:X×ℝ) : X×ℝ :=
 (p.1+(p.2+lift p.1)•axis,p.2+lift p.1)
def unsend (axis:X) (lift:X→ℝ) (q:X×ℝ) : X×ℝ :=
 let u:=q.1-q.2•axis
 (u,q.2-lift u)
theorem left_send (axis:X) (lift:X→ℝ) :
 Function.LeftInverse (unsend axis lift) (send axis lift) := by
 rintro ⟨x,z⟩;simp [send,unsend]
theorem right_send (axis:X) (lift:X→ℝ) :
 Function.RightInverse (unsend axis lift) (send axis lift) := by
 rintro ⟨x,z⟩;simp [send,unsend]
theorem flat_send (u n:X) (d η:ℝ) (ep:η≠0) (lift:X→ℝ) (val:lift u=η*d) :
 send ((-η⁻¹)•n) lift (u,0)=(u-d•n,η*d) := by
 simp only [send,zero_add,val,smul_smul]
 have h : η*d*(-η⁻¹) = -d := by field_simp
 rw [h,neg_smul,sub_eq_add_neg]
variable {T:Type*}[TopologicalSpace T] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
theorem moving_shear (k:T→X) (hk:Continuous k) (v:T×X→ℝ) (hv:Continuous v) :
 Continuous (fun z:T×(X×ℝ)=>send (k z.1) (fun u=>v (z.1,u)) z.2) := by
 unfold send;fun_prop
/-- Composing with the inverse first shear enforces the genuine start
on spatial points too, even with multiple nonzero-height material layers. -/
theorem normalize_shear (k:T→X) (v:T→X→ℝ) (o:T) (p:X×ℝ) :
 send (k o) (v o) (unsend (k o) (v o) p)=p := right_send _ _ p
end FlatEar
end
section
namespace FlatEar
open Set Topology
variable {P X:Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem extend_shift (e:C(P,X))(ei:Function.Injective e)(d:C(unitInterval×P,ℝ)):
 ∃ g:C(unitInterval×X,ℝ),∀ t p,g (t,e p)=d (t,p):=by
 let W:C(unitInterval×P,unitInterval×X):=ContinuousMap.fst.prodMk (e.comp ContinuousMap.snd)
 have wi:Function.Injective W:=by
   rintro ⟨t,p⟩ ⟨u,q⟩ he;change (t,e p)=(u,e q) at he
   exact Prod.ext (congrArg (fun z:unitInterval×X=>z.1) he) (ei (congrArg (fun z:unitInterval×X=>z.2) he))
 obtain ⟨g,fixed⟩:=d.exists_extension' (W.continuous.isClosedEmbedding wi)
 exact ⟨g,fun t p=>congrFun fixed (t,p)⟩
theorem tiny_shift (d:C(unitInterval×P,ℝ)){ε:ℝ}(ep:0<ε):
 ∃ η:ℝ,0<η ∧ ∀ t p,|η*d (t,p)|<ε:=by
 obtain ⟨b,ub⟩:=(isCompact_range d.continuous.abs).bddAbove
 let q:=|b|+1
 have qp:0<q:=by dsimp [q];positivity
 let η:=ε/q;have pos:0<η:=div_pos ep qp
 have eq:η*q=ε:=div_mul_cancel₀ _ qp.ne'
 refine ⟨η,pos,?_⟩;intro t p
 have lt:|d (t,p)|<q:=lt_of_le_of_lt (ub (mem_range_self (t,p))) (by dsimp [q];linarith [le_abs_self b])
 rw [abs_mul,abs_of_pos pos];exact (mul_lt_mul_of_pos_left lt pos).trans_eq eq
end FlatEar
end

end A3Fold.Cup

-- Begin A3StackedMirror.
namespace A3Fold.Cup.FlatEar
open Set Topology
variable {P X:Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- A moving straight mirror always has its scalar displacement defined on
ambient planar space. This version therefore allows an already multiply
covered starting packet directly, without choosing inverse material labels. -/
theorem parallel_packet (s:C(P,X))(F:C(Clock×P,X))(d:C(Clock×X,ℝ))(n:C(Clock,X))
 (shift:∀ t p,F (t,p)=s p-d (t,s p) • n t)(start:∀p,d (0,s p)=0):
 Tracks (s.prodMk (ContinuousMap.const _ (0:ℝ))) (F.prodMk (ContinuousMap.const _ (0:ℝ))):=by
 intro ε ep
 let D:C(Clock×P,ℝ):=d.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))
 obtain ⟨η,ηp,small⟩:=tiny_shift D ep
 let k:=fun t:Clock=>(-η⁻¹) • n t
 let v:=fun t:Clock=>fun u:X=>η*d (t,u)
 let H:=fun z:Clock×(X×ℝ)=>send (k z.1) (v z.1) (unsend (k 0) (v 0) z.2)
 have cv:Continuous (fun z:Clock×X=>v z.1 z.2):=continuous_const.mul d.continuous
 have ck:Continuous k:=by dsimp [k];fun_prop
 have cu:Continuous (unsend (k 0) (v 0)):=by unfold unsend;dsimp [v];fun_prop
 have ch:Continuous H:=(moving_shear k ck (fun z:Clock×X=>v z.1 z.2) cv).comp (continuous_fst.prodMk (cu.comp continuous_snd))
 refine ⟨⟨H,ch⟩,fun y=>right_send (k 0) (v 0) y,?_,?_⟩
 · intro t;exact (left_send (k t) (v t)).injective.comp (right_send (k 0) (v 0)).injective
 · intro t p
   have base:unsend (k 0) (v 0) (s p,0)=(s p,0):=by simp [unsend,v,start]
   have value:H (t,(s p,0))=(F (t,p),η*d (t,s p)):=by
     dsimp only [H];rw [base,shift];exact flat_send _ _ _ _ ηp.ne' _ rfl
   change dist (H (t,(s p,0))) (F (t,p),0)<ε;rw [value]
   simpa [Prod.dist_eq,Real.dist_eq,D] using And.intro ep (small t p)
end A3Fold.Cup.FlatEar

-- A3FlatWordMotionCore
-- Begin A3MirrorStage.
namespace A3Fold.Tetra
open OMA.S_mo_395834 A3Fold.Cup.FlatEar
noncomputable def deck:Plane×ℝ≃ₜSpace where
 toFun x:=!₂[x.1 0,x.1 1,x.2]
 invFun x:=(!₂[x 0,x 1],x 2)
 left_inv:=by rintro ⟨p,h⟩;apply Prod.ext
              · ext i;fin_cases i <;> rfl
              · rfl
 right_inv:=by intro p;ext i;fin_cases i <;> rfl
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop

noncomputable def flatPacket {P:Blank}(s:C(P.region,Plane)):C(P.region,Space):=
 (⟨deck,deck.continuous⟩:C(Plane×ℝ,Space)).comp (s.prodMk (ContinuousMap.const _ (0:ℝ)))
theorem mirror_stage {P:Blank}(s e:C(P.region,Plane))(F:C(Time×P.region,Plane))(d:C(Time×Plane,ℝ))(n:C(Time,Plane))
 (shift:∀ t p,F (t,p)=s p-d (t,s p) • n t)(start:∀p,d (0,s p)=0)(fin:∀p,F (1,p)=e p)
 (pat:∀t,HasCreasePattern P (fun p=>flat (F (t,p)))):
 FeasiblePath P (flatPacket s) (flatPacket e):=by
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 let G:C(Time×P.region,Space):=(⟨deck,deck.continuous⟩:C(Plane×ℝ,Space)).comp
  (F.prodMk (ContinuousMap.const _ (0:ℝ)))
 refine ⟨G,?_,?_,pat,?_⟩
 · intro p;change flat (F (0,p))=flat (s p);rw [shift,start,zero_smul,sub_zero]
 · intro p;change flat (F (1,p))=flat (e p);rw [fin]
 · exact track_coords deck _ _ (parallel_packet s F d n shift start)
end A3Fold.Tetra

-- Begin A3MirrorMotion.
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set
open scoped RealInnerProductSpace
def allCharts (f:Plane→Plane):Prop:=∀v:Fin 3→Plane,Cover (RigidOn f) (triangle v)
noncomputable def paper {P:Blank}(f:C(Plane,Plane)):C(P.region,Plane):=
 f.comp ⟨Subtype.val,continuous_subtype_val⟩
theorem paper_charts {P:Blank}{g:Plane→Plane}(cv:allCharts g):
 HasCreasePattern P (fun p=>flat (g p.val)):=by
 apply registered_pattern P (fun x=>flat (g x));intro v
 apply (cv v).mono;intro S ok;obtain ⟨E,h⟩:=ok
 exact ⟨flatLin.toAffineIsometry.comp E,fun y hy=>congrArg flat (h y hy)⟩
noncomputable def cutMap (n:Plane)(b:ℝ):C(Plane,Plane):=⟨foldAt n b,by unfold foldAt;fun_prop⟩
theorem cut_motion {P:Blank}(f:C(Plane,Plane))(cv:allCharts f)(n:Plane)(b:ℝ):
 FeasiblePath P (flatPacket (paper f)) (flatPacket (paper ((cutMap n b).comp f))) ∧ allCharts ((cutMap n b).comp f):=by
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 let val:C(P.region,ℝ):=⟨fun p=>⟪n,f p.val⟫,(innerSL ℝ n).continuous.comp (f.continuous.comp continuous_subtype_val)⟩
 obtain ⟨U,ub⟩:=(isCompact_range val.continuous).bddAbove
 let off:Time→ℝ:=fun t=>(1-t.val)*U+t.val*b
 have co:Continuous off:=by dsimp [off];fun_prop
 let F:C(Time×P.region,Plane):=⟨fun z=>foldAt n (off z.1) (f z.2.val),by unfold foldAt;fun_prop⟩
 let d:C(Time×Plane,ℝ):=⟨fun z=>2*max 0 (⟪n,z.2⟫-off z.1)/‖n‖^2,by fun_prop⟩
 constructor
 · apply mirror_stage (paper f) (paper ((cutMap n b).comp f)) F d (ContinuousMap.const _ n)
   · intro t p;rfl
   · intro p
     have le:val p≤U:=ub (mem_range_self p)
     change ⟪n,f p.val⟫≤U at le
     change 2*max 0 (⟪n,f p.val⟫-((1-(0:ℝ))*U+0*b))/‖n‖^2=0
     simp [max_eq_left (sub_nonpos.mpr le)]
   · intro p;change foldAt n ((1-(1:ℝ))*U+1*b) (f p.val)=foldAt n b (f p.val);simp
   · intro t;apply paper_charts (g:=foldAt n (off t)∘f)
     intro v;exact fold_chart (cv v) n (off t)
 · intro v;exact fold_chart (cv v) n b
end A3Fold.Tetra

-- Begin A3MirrorWord.
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set
theorem triple_perm (v:Fin 3→Plane):triangle v=face (v 0) (v 1) (v 2):=by
 have eq:![v 0,v 1,v 2]=v:=by ext i;fin_cases i <;> rfl
 rw [←triple,eq]
theorem charts_id:allCharts (id:Plane→Plane):=by
 intro v;rw [triple_perm]
 exact .tri _ _ _ ⟨AffineIsometry.id,fun _ _=>rfl⟩
theorem constant_path {P:Blank}(s:C(P.region,Space))(h:HasCreasePattern P s):FeasiblePath P s s:=by
 let F:C(Time×P.region,Space):=s.comp ContinuousMap.snd
 refine ⟨F,fun _=>rfl,fun _=>rfl,fun _=>h,?_⟩
 intro ε ep;exact ⟨ContinuousMap.snd,fun _=>rfl,fun _=>Function.injective_id,fun _ _=>by simpa [F] using ep⟩
abbrev MirrorWord:=List (Plane×ℝ)
noncomputable def play:MirrorWord→C(Plane,Plane)→C(Plane,Plane)
 | [],f=>f
 | w::ws,f=>play ws ((cutMap w.1 w.2).comp f)
theorem play_motion {P:Blank}(ws:MirrorWord)(f:C(Plane,Plane))(cv:allCharts f):
 FeasiblePath P (flatPacket (paper f)) (flatPacket (paper (play ws f))) ∧ allCharts (play ws f):=by
 induction ws generalizing f with
 | nil=>exact ⟨constant_path _ (paper_charts cv),cv⟩
 | cons w ws ih=>
   obtain ⟨one,c⟩:=cut_motion (P:=P) f cv w.1 w.2
   obtain ⟨rest,t⟩:=ih ((cutMap w.1 w.2).comp f) c
   exact ⟨one.join rest,t⟩
theorem flat_word {P:Blank}(ws:MirrorWord):FeasiblePath P (flatStart P)
 (flatPacket (paper (play ws (ContinuousMap.id Plane)))):=by
 let f:=ContinuousMap.id Plane
 have input:flatPacket (paper (P:=P) f)=flatStart P:=ContinuousMap.ext (fun p=>rfl)
 rw [←input];exact (play_motion (P:=P) ws f charts_id).1
end A3Fold.Tetra

-- A3FanDomain
-- Begin A3FanCapture.
namespace A3Fold.Tetra
open Set
noncomputable def packetCoord (a:ℝ)(N:ℕ)(x:ℝ):ℝ:=
 ((fun y=>lower 0 (upper a y))^[N]) (lower 0 x)
theorem packet_fixed (a x:ℝ)(N:ℕ)(h:x∈Icc 0 a):packetCoord a N x=x:=by
 have step:lower 0 (upper a x)=x:=by rw [upper_identity h.2,lower_identity h.1]
 unfold packetCoord;rw [lower_identity h.1]
 induction N with
 | zero=>rfl
 | succ k ih=>rw [Function.iterate_succ_apply',ih,step]
/-- A uniformly bounded sheet is folded, not cut, onto a rectangle first;
only the trapezoid itself must have been present to obtain exact coverage. -/
theorem whole_fan_capture (T:ℝ):∃N M:ℕ,∀x y:ℝ,|x+25|≤T→|y|≤T→
 let X:=packetCoord 50 N (x+25)-25
 let Y:=packetCoord 20 M y
 trap (fanFold X Y).1 (fanFold X Y).2 ∧
 (trap x y→fanFold X Y=(x,y)):=by
 obtain ⟨N,hn⟩:=interval_capture 50 T (by norm_num)
 obtain ⟨M,hm⟩:=interval_capture 20 T (by norm_num)
 refine ⟨N,M,?_⟩;intro x y hx hy
 have X:packetCoord 50 N (x+25)∈Icc 0 50:=hn _ hx
 have Y:packetCoord 20 M y∈Icc 0 20:=hm _ hy
 constructor
 · apply into_fan;exact ⟨by linarith [X.1],by linarith [X.2],Y.1,Y.2⟩
 · intro h;obtain ⟨a,b,c,d⟩:=trap_inside h
   have x0:x+25∈Icc (0:ℝ) 50:=⟨by linarith,by linarith⟩
   rw [packet_fixed _ _ _ x0,packet_fixed _ _ _ (show y∈Icc 0 20 from ⟨c,d⟩),add_sub_cancel_right]
   exact keeps_fan h
end A3Fold.Tetra

-- Begin A3FanParameters.
namespace A3Fold.Tetra
def bary2 (u v:ℝ):Prop:=0≤u ∧ 0≤v ∧ u+v≤1
theorem right_panel {x y:ℝ}(p:trap x y)(h:(4/5)*y≤x):
 bary2 (y/20) ((x-(4/5)*y)/25) ∧ x=16*(y/20)+25*((x-(4/5)*y)/25) ∧ y=20*(y/20):=by
 rcases p with ⟨a,b,c,d⟩;refine ⟨⟨by linarith,by linarith,by linarith⟩,by ring,by ring⟩
theorem center_panel {x y:ℝ}(p:trap x y)(l:-(4/5)*y≤x)(r:x≤(4/5)*y):
 bary2 ((y/20+x/16)/2) ((y/20-x/16)/2) ∧
 x=16*((y/20+x/16)/2)-16*((y/20-x/16)/2) ∧ y=20*((y/20+x/16)/2)+20*((y/20-x/16)/2):=by
 rcases p with ⟨a,b,c,d⟩;refine ⟨⟨by linarith,by linarith,by linarith⟩,by ring,by ring⟩
theorem right_back {u v:ℝ}(pos:bary2 u v):
 trap (16*u+25*v) (20*u) ∧ (4/5)*(20*u)≤16*u+25*v:=by
 obtain ⟨p,q,r⟩:=pos;refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith⟩
theorem center_back {u v:ℝ}(pos:bary2 u v):
 trap (16*u-16*v) (20*u+20*v) ∧ -(4/5)*(20*u+20*v)≤16*u-16*v ∧ 16*u-16*v≤(4/5)*(20*u+20*v):=by
 obtain ⟨p,q,r⟩:=pos;refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩
end A3Fold.Tetra

-- A3NumericalWordCore
-- Begin A3WordEval.
namespace A3Fold.Tetra
open OMA.S_mo_395834
noncomputable def execWord (w:MirrorWord)(x:Plane):Plane:=w.foldl (fun u b=>foldAt b.1 b.2 u) x
theorem play_eval (w:MirrorWord)(f:C(Plane,Plane))(x:Plane):play w f x=execWord w (f x):=by
 induction w generalizing f with
 | nil=>rfl
 | cons b w ih=>exact ih ((cutMap b.1 b.2).comp f)
theorem exec_append (a b:MirrorWord)(x:Plane):execWord (a++b) x=execWord b (execWord a x):=by simp [execWord,List.foldl_append]
def repeatWord (a:MirrorWord):ℕ→MirrorWord
 | 0=>[]
 | n+1=>repeatWord a n++a
theorem exec_repeat (w:MirrorWord)(n:ℕ)(x:Plane):execWord (repeatWord w n) x=((execWord w)^[n]) x:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [repeatWord,exec_append,ih,Function.iterate_succ_apply']
def xStrip (n:ℕ):MirrorWord:=[(dx (-1),25)]++repeatWord [(dx 1,25),(dx (-1),25)] n
def yStrip (n:ℕ):MirrorWord:=[(dy (-1),0)]++repeatWord [(dy 1,20),(dy (-1),0)] n
theorem x_low (q:Plane):foldAt (dx (-1)) 25 q= !₂[lower (-25) (q 0),q 1]:=by
 simpa only [neg_neg] using lower_x (-25:ℝ) q
theorem y_low (q:Plane):foldAt (dy (-1)) 0 q= !₂[q 0,lower 0 (q 1)]:=by
 simpa only [neg_zero] using lower_y (0:ℝ) q
theorem x_step (q:Plane):execWord [(dx 1,25),(dx (-1),25)] q= !₂[lower (-25) (upper 25 (q 0)),q 1]:=by
 change foldAt (dx (-1)) 25 (foldAt (dx 1) 25 q)=_
 rw [upper_x,x_low];rfl
theorem y_step (q:Plane):execWord [(dy 1,20),(dy (-1),0)] q= !₂[q 0,lower 0 (upper 20 (q 1))]:=by
 change foldAt (dy (-1)) 0 (foldAt (dy 1) 20 q)=_
 rw [upper_y,y_low];rfl
theorem lower_shift (p x d:ℝ):lower p x+d=lower (p+d) (x+d):=by
 unfold lower;rw [show x+d-(p+d)=x-p by ring];ring
theorem upper_shift (p x d:ℝ):upper p x+d=upper (p+d) (x+d):=by
 unfold upper;rw [show x+d-(p+d)=x-p by ring];ring
end A3Fold.Tetra

-- Begin A3PacketWord.
namespace A3Fold.Tetra
open OMA.S_mo_395834
theorem packet_succ (a:ℝ)(n:ℕ)(x:ℝ):packetCoord a (n+1) x=lower 0 (upper a (packetCoord a n x)):=by
  simp only [packetCoord,Function.iterate_succ_apply']
theorem shift_normal (x:ℝ):lower (-25) (upper 25 x)+25=lower 0 (upper 50 (x+25)):=by
  rw [lower_shift,upper_shift];norm_num
theorem x_zero (q:Plane):execWord (xStrip 0) q= !₂[packetCoord 50 0 (q 0+25)-25,q 1]:=by
  change foldAt (dx (-1)) 25 q=_
  rw [x_low];have e:=lower_shift (-25) (q 0) 25
  norm_num at e;ext i;fin_cases i
  · change lower (-25) (q 0)=lower 0 (q 0+25)-25;linarith
  · rfl
theorem y_zero (q:Plane):execWord (yStrip 0) q= !₂[q 0,packetCoord 20 0 (q 1)]:=by
  change foldAt (dy (-1)) 0 q=_
  change foldAt (dy (-1)) 0 q= !₂[q 0,lower 0 (q 1)]
  exact y_low q
theorem x_rec (n:ℕ)(q:Plane):execWord (xStrip (n+1)) q=execWord [(dx 1,25),(dx (-1),25)] (execWord (xStrip n) q):=by
  rw [←exec_append];simp only [xStrip,repeatWord,List.append_assoc]
theorem y_rec (n:ℕ)(q:Plane):execWord (yStrip (n+1)) q=execWord [(dy 1,20),(dy (-1),0)] (execWord (yStrip n) q):=by
  rw [←exec_append];simp only [yStrip,repeatWord,List.append_assoc]
theorem x_eval (n:ℕ)(q:Plane):execWord (xStrip n) q= !₂[packetCoord 50 n (q 0+25)-25,q 1]:=by
  induction n with
  | zero=>exact x_zero q
  | succ n ih=>
    rw [x_rec,x_step,ih,packet_succ]
    ext i;fin_cases i
    · change lower (-25) (upper 25 (packetCoord 50 n (q 0+25)-25))=_
      have e:=shift_normal (packetCoord 50 n (q 0+25)-25)
      rw [sub_add_cancel] at e
      change _=lower 0 (upper 50 (packetCoord 50 n (q 0+25)))-25;linarith
    · rfl
theorem y_eval (n:ℕ)(q:Plane):execWord (yStrip n) q= !₂[q 0,packetCoord 20 n (q 1)]:=by
  induction n with
  | zero=>exact y_zero q
  | succ n ih=>rw [y_rec,y_step,ih,packet_succ];rfl
theorem both_strips (n m:ℕ)(q:Plane):
 execWord (xStrip n++yStrip m) q= !₂[packetCoord 50 n (q 0+25)-25,packetCoord 20 m (q 1)]:=by
  rw [exec_append,x_eval,y_eval];rfl
end A3Fold.Tetra

-- Begin A3SlopedWord.
namespace A3Fold.Tetra
open OMA.S_mo_395834
def slopeL:Plane:=!₂[-20,9]
def slopeR:Plane:=!₂[20,9]
theorem left_sloped (q:Plane):foldAt slopeL 500 q= !₂[(cutLeft (q 0) (q 1)).1,(cutLeft (q 0) (q 1)).2]:=by
  have sc:(-20:ℝ)*q 0+9*q 1-500=9*q 1-20*(q 0+25):=by ring
  ext i;fin_cases i <;> simp [foldAt,slopeL,inner2,norm2,cutLeft,spill,sc] <;> ring
theorem right_sloped (q:Plane):foldAt slopeR 500 q= !₂[-(cutLeft (-(q 0)) (q 1)).1,(cutLeft (-(q 0)) (q 1)).2]:=by
  have sc:(20:ℝ)*q 0+9*q 1-500=9*q 1-20*(-q 0+25):=by ring
  ext i;fin_cases i <;> simp [foldAt,slopeR,inner2,norm2,cutLeft,spill,sc] <;> ring
def cornerWord:MirrorWord:=[(slopeL,500),(slopeR,500)]
theorem corner_eval (q:Plane):
 execWord cornerWord q= !₂[(fanFold (q 0) (q 1)).1,(fanFold (q 0) (q 1)).2]:=by
  change foldAt slopeR 500 (foldAt slopeL 500 q)=_
  rw [left_sloped,right_sloped];rfl
def captureWord(n m:ℕ):MirrorWord:=(xStrip n++yStrip m)++cornerWord
theorem capture_eval (n m:ℕ)(q:Plane):
 let w:=fanFold (packetCoord 50 n (q 0+25)-25) (packetCoord 20 m (q 1))
 execWord (captureWord n m) q= !₂[w.1,w.2]:=by
  dsimp only; rw [captureWord,exec_append,both_strips,corner_eval];rfl
end A3Fold.Tetra

-- A3ProtectedNet
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set Metric
def net:Set Plane:={q|trap (q 0) (q 1)}
theorem net_bounded:Bornology.IsBounded net:=by
  apply (Metric.isBounded_closedBall (x:=(0:Plane)) (r:=33)).subset
  intro q h;obtain ⟨lx,ux,ly,uy⟩:=trap_inside h
  rw [mem_closedBall,dist_zero_right]
  have xn:0≤(25+q 0)*(25-q 0):=mul_nonneg (by linarith) (by linarith)
  have yn:0≤(20+q 1)*(20-q 1):=mul_nonneg (by linarith) (by linarith)
  nlinarith [norm2 q,sq_nonneg (‖q‖-33)]
theorem raw_bound (P:Blank):∃T:ℝ,∀p:P.region,|p.val 0+25|≤T ∧ |p.val 1|≤T:=by
  letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
  let a:C(P.region,ℝ):=⟨fun p=>|p.val 0+25|,by fun_prop⟩
  let b:C(P.region,ℝ):=⟨fun p=>|p.val 1|,by fun_prop⟩
  obtain ⟨A,HA⟩:=(isCompact_range a.continuous).bddAbove
  obtain ⟨B,HB⟩:=(isCompact_range b.continuous).bddAbove
  exact ⟨max A B,fun p=>⟨(HA (mem_range_self p)).trans (le_max_left _ _),
    (HB (mem_range_self p)).trans (le_max_right _ _)⟩⟩
theorem true_flat_capture (P:Blank)(contains:net⊆P.region):
 ∃w:MirrorWord,let f:=play w (ContinuousMap.id Plane)
 (∀x∈P.region,0≤f x 1) ∧ range (fun p:P.region=>(f p.val 0,f p.val 1))={q:ℝ×ℝ|trap q.1 q.2}:=by
  obtain ⟨T,bd⟩:=raw_bound P
  obtain ⟨n,m,cap⟩:=whole_fan_capture T
  let w:=captureWord n m
  let f:=play w (ContinuousMap.id Plane)
  have eq(x:Plane):f x= !₂[(fanFold (packetCoord 50 n (x 0+25)-25) (packetCoord 20 m (x 1))).1,
                            (fanFold (packetCoord 50 n (x 0+25)-25) (packetCoord 20 m (x 1))).2]:=by
    change play w (ContinuousMap.id Plane) x=_
    rw [play_eval];exact capture_eval n m x
  have inside(p:P.region):trap (f p.val 0) (f p.val 1):=by
    rw [eq];exact (cap _ _ (bd p).1 (bd p).2).1
  refine ⟨w,fun x hx=>(inside ⟨x,hx⟩).1,?_⟩
  change range (fun p:P.region=>(f p.val 0,f p.val 1))=_
  ext z;constructor
  · rintro ⟨p,rfl⟩;exact inside p
  · intro hz
    let x:Plane:=!₂[z.1,z.2]
    have hx:x∈net:=hz
    let p:P.region:=⟨x,contains hx⟩
    refine ⟨p,?_⟩
    have e:fanFold (packetCoord 50 n (x 0+25)-25) (packetCoord 20 m (x 1))=(x 0,x 1):=
      (cap _ _ (bd p).1 (bd p).2).2 hx
    change (f x 0,f x 1)=z
    rw [eq,e];exact Prod.eta _
end A3Fold.Tetra

-- A3RelativePanelCore
-- Begin A3RelativeCreases.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
theorem registered_relative_pattern (P:Blank)(f:Plane→Space)(whole:∀ t:Fin 3→Plane,
 triangle t⊆P.region → Cover (RigidOn f) (triangle t)):HasCreasePattern P (fun p=>f p.val):=by
 classical
 obtain ⟨n,v,raw⟩:=P.polygonal
 choose F cov ok using fun i:Fin n=>finite_cover (whole (v i) (fun x hx=>raw.symm.subset (mem_iUnion.mpr ⟨i,hx⟩)))
 let Q:Finset (Fin 3→Plane):=Finset.univ.biUnion F
 let e:=Fintype.equivFin Q
 let w:=fun j:Fin (Fintype.card Q)=>(e.symm j).val
 refine ⟨_,w,?_,?_⟩
 · ext x;rw [raw];constructor
   · intro hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx;rw [cov i] at hi
     obtain ⟨s,hs⟩:=mem_iUnion.mp hi;obtain ⟨sv,sx⟩:=mem_iUnion.mp hs
     let j:Q:=⟨s,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,sv⟩⟩
     apply mem_iUnion.mpr;exact ⟨e j,by simpa only [w,e.symm_apply_apply,j] using sx⟩
   · intro hx;obtain ⟨j,hj⟩:=mem_iUnion.mp hx
     obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (e.symm j).property
     apply mem_iUnion.mpr;refine ⟨i,?_⟩;rw [cov i];exact mem_iUnion.mpr ⟨w j,mem_iUnion.mpr ⟨hi,hj⟩⟩
 · intro j;obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (e.symm j).property
   obtain ⟨E,eq⟩:=ok i (w j) hi;exact ⟨E,fun x hx=>eq x.val hx⟩

variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem relative_cut (S:Set Plane)(f:Plane→X)(g:X→Y)(old:Cover (RigidOn f) S)
 (split:∀(E:Plane→ᵃⁱ[ℝ]X)(a b c:Plane),face a b c⊆S→(∀x∈face a b c,f x=E x)→
   ∃(F:Plane→ᵃ[ℝ]ℝ)(A B:Plane→ᵃⁱ[ℝ]Y),
    (∀x∈face a b c,F x≤0 → g (f x)=A x) ∧ (∀x∈face a b c,0≤F x → g (f x)=B x)):
 Cover (RigidOn (g∘f)) S:=by
 apply (old.within Subset.rfl).bind;intro a b c ok;obtain ⟨⟨E,h⟩,inside⟩:=ok
 obtain ⟨F,A,B,lo,hi⟩:=split E a b c inside h
 apply ((affine_cut F a b c).within (Subset.rfl)).mono;intro w wh;rcases wh with ⟨q,inc⟩
 rcases q with below|above
 · exact ⟨A,fun x hx=>lo x (inc hx) (below hx)⟩
 · exact ⟨B,fun x hx=>hi x (inc hx) (above hx)⟩
end A3Fold.Tetra

-- Begin A3ThreePiece.
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Restricting to an original raw triangle matters: the right wing and left
wing need not remain disjoint on the extension of a panel below the fan.
Only the actual captured material has nonnegative height. -/
theorem three_piece (S:Set Plane)(f:Plane→X)(g:X→Y)(old:Cover (RigidOn f) S)
 (L M:X→ᵃ[ℝ]ℝ)(A B C:X→ᵃⁱ[ℝ]Y)
 (right:∀x∈S,0≤L (f x) → g (f x)=A (f x))
 (left:∀x∈S,L (f x)≤0→0≤M (f x) → g (f x)=B (f x))
 (middle:∀x∈S,L (f x)≤0→M (f x)≤0 → g (f x)=C (f x)):
 Cover (RigidOn (g∘f)) S:=by
 apply (old.within Subset.rfl).bind
 intro a b c ok;obtain ⟨⟨E,eq⟩,inS⟩:=ok
 let T:=face a b c
 have cuts:Cover (fun v=>(v⊆{x|L (E x)≤0} ∨ v⊆{x|0≤L (E x)}) ∧ v⊆T) T:=
   (affine_cut (L.comp E.toAffineMap) _ _ _).within Subset.rfl
 apply cuts.bind;intro a' b' c' ctx
 rcases ctx with ⟨q,inc⟩;rcases q with lower|upper
 · apply ((affine_cut (M.comp E.toAffineMap) a' b' c').within Subset.rfl).mono
   intro w h;rcases h with ⟨sign,into⟩
   rcases sign with neg|pos
   · refine ⟨C.comp E,?_⟩;intro x hx
     have hx':=into hx;have e:=eq x (inc hx')
     have lm:L (f x)≤0:=e.symm ▸ lower hx'
     have mm:M (f x)≤0:=e.symm ▸ neg hx
     exact (middle x (inS (inc hx')) lm mm).trans (congrArg C e)
   · refine ⟨B.comp E,?_⟩;intro x hx
     have hx':=into hx;have e:=eq x (inc hx')
     have lm:L (f x)≤0:=e.symm ▸ lower hx'
     have mm:0≤M (f x):=e.symm ▸ pos hx
     exact (left x (inS (inc hx')) lm mm).trans (congrArg B e)
 · refine .tri _ _ _ ⟨A.comp E,?_⟩
   intro x hx;have e:=eq x (inc hx)
   have lm:0≤L (f x):=e.symm ▸ upper hx
   exact (right x (inS (inc hx)) lm).trans (congrArg A e)
end A3Fold.Tetra

-- A3RankHinge
namespace A3Fold.Tetra
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
noncomputable def hinge (L:X →L[ℝ] ℝ)(b a x:X):X:=x+(max 0 (L x)) • (a-b)
theorem hinge_fixed (L:X →L[ℝ] ℝ)(b a x:X)(h:L x≤0):hinge L b a x=x:=by
 simp [hinge,max_eq_left h]
theorem hinge_start (L:X →L[ℝ] ℝ)(b x:X):hinge L b b x=x:=by simp [hinge]
theorem hinge_level (L:X →L[ℝ] ℝ){b:X}(hb:L b=1)(a x:X):
 L (hinge L b a x) = if L x≤0 then L x else L x*L a:=by
 by_cases h:L x≤0
 · simp [hinge_fixed L b a x h,h]
 · rw [hinge,map_add,map_smul,map_sub,hb,max_eq_right (le_of_not_ge h),if_neg h]
   simp only [smul_eq_mul];ring
/-- Each intermediate hinge is a globally one-to-one ambient map. It may
collapse the bookkeeping halfspace at the limiting position only. -/
theorem hinge_injective (L:X →L[ℝ] ℝ){b a:X}(hb:L b=1)(ha:0<L a):Function.Injective (hinge L b a):=by
 intro x y he
 have eq:=congrArg L he
 rw [hinge_level L hb,hinge_level L hb] at eq
 have same:L x=L y:=by
   split_ifs at eq with h k k
   · exact eq
   · linarith [mul_pos (lt_of_not_ge k) ha]
   · linarith [mul_pos (lt_of_not_ge h) ha]
   · exact mul_right_cancel₀ ha.ne' eq
 simpa only [hinge,same,add_left_inj] using he
theorem hinge_tip (L:X →L[ℝ] ℝ){b:X}(hb:L b=1)(a:X):hinge L b a b=a:=by
 simp [hinge,hb]
end A3Fold.Tetra

-- A3HingePath
namespace A3Fold.Tetra
open scoped RealInnerProductSpace
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
def chord (u v:X)(t:ℝ):X:=(1-t) • u+t • v
noncomputable def arc (u v:X)(t:ℝ):X:=(‖u‖ / ‖chord u v t‖) • chord u v t
theorem chord_pos (L:X →L[ℝ] ℝ){u v:X}(hp:0<L u)(hq:0≤L v){t:ℝ}(t0:0≤t)(t1:t<1):
 0<L (chord u v t):=by
 simp only [chord,map_add,map_smul,smul_eq_mul]
 exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr t1) hp) (mul_nonneg t0 hq)
theorem chord_nz (L:X →L[ℝ] ℝ){u v:X}(hp:0<L u)(hq:0≤L v)(v0:v≠0)(t:unitInterval):
 chord u v t≠0:=by
 rcases lt_or_eq_of_le t.property.2 with ht|ht
 · intro h;have hh:=chord_pos L hp hq t.property.1 ht;rw [h,map_zero] at hh;exact lt_irrefl _ hh
 · simpa [chord,ht] using v0
theorem arc_norm {u v:X}{t:ℝ}(hn:chord u v t≠0):‖arc u v t‖=‖u‖:=by
 rw [arc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
 exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)
theorem arc_ends {u v:X}(hp:u≠0)(hv:‖u‖=‖v‖):arc u v 0=u ∧ arc u v 1=v:=by
 constructor
 · simp [arc,chord,norm_ne_zero_iff.mpr hp]
 · have h:‖v‖≠0:=hv ▸ norm_ne_zero_iff.mpr hp
   simp [arc,chord,hv,h]
theorem arc_orthogonal {u v h:X}(hu:⟪h,u⟫=0)(hv:⟪h,v⟫=0)(t:ℝ):⟪h,arc u v t⟫=0:=by
 simp only [arc,chord,inner_add_right,real_inner_smul_right,hu,hv];ring
theorem arc_level (L:X →L[ℝ] ℝ){u v:X}(hp:0<L u)(hq:0≤L v){t:ℝ}(t0:0≤t)(t1:t<1):
 0<L (arc u v t):=by
 have hc:=chord_pos L hp hq t0 t1
 have nz:chord u v t≠0:=fun e=>by simpa [e] using hc
 have uz:u≠0:=fun e=>by simpa [e] using hp
 simpa only [arc,map_smul,smul_eq_mul] using mul_pos (div_pos (norm_pos_iff.mpr uz) (norm_pos_iff.mpr nz)) hc
theorem arc_cont (L:X →L[ℝ] ℝ){u v:X}(hp:0<L u)(hq:0≤L v)(hn:v≠0):
 Continuous (fun t:unitInterval=>arc u v t):=by
 have cc:Continuous (fun t:unitInterval=>chord u v t):=by unfold chord;fun_prop
 exact (continuous_const.div cc.norm (fun t=>norm_ne_zero_iff.mpr (chord_nz L hp hq hn t))).smul cc
end A3Fold.Tetra

-- A3RotatingTip
namespace A3Fold.Tetra
open scoped RealInnerProductSpace
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
/-- A hinge tip runs on the circle about the axis, not on the chord.
The supplied selector need not annihilate the destination tip. -/
theorem rotating_tip (L:X →L[ℝ] ℝ)(h b c:X)(k:ℝ)
 (axis:L h=0)(initial:L b=1)(last:0≤L c)(len:‖b‖=‖c‖)
 (bh:⟪h,b⟫=k*‖h‖^2)(ch:⟪h,c⟫=k*‖h‖^2):
 ∃a:C(unitInterval,X),a 0=b ∧ a 1=c ∧ (∀t,‖a t‖=‖b‖) ∧
 (∀t,⟪h,a t⟫=⟪h,b⟫) ∧ ∀t:unitInterval,t<1→0<L (a t):=by
 let z:=k • h;let u:=b-z;let v:=c-z
 have zl:L z=0:=by simp [z,axis]
 have ul:0<L u:=by simp [u,initial,zl]
 have vl:0≤L v:=by simpa [v,zl] using last
 have uh:⟪h,u⟫=0:=by rw [show u=b-k • h from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,bh,sub_self]
 have vh:⟪h,v⟫=0:=by rw [show v=c-k • h from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ch,sub_self]
 have uz:⟪z,u⟫=0:=by simp [z,real_inner_smul_left,uh]
 have vz:⟪z,v⟫=0:=by simp [z,real_inner_smul_left,vh]
 have bu:z+u=b:=by dsimp [u];abel
 have cv:z+v=c:=by dsimp [v];abel
 have bS:=norm_add_sq_real z u;have cS:=norm_add_sq_real z v
 rw [bu,uz] at bS;rw [cv,vz,←len] at cS
 have uv:‖u‖=‖v‖:=(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
 have u0:u≠0:=fun e=>by simpa [e] using ul
 have v0:v≠0:=fun e=>norm_ne_zero_iff.mpr u0 (uv.trans (by simp [e]))
 let a:C(unitInterval,X):=⟨fun t=>z+arc u v t,continuous_const.add (arc_cont L ul vl v0)⟩
 obtain ⟨e0,e1⟩:=arc_ends u0 uv
 refine ⟨a,?_,?_,?_,?_,?_⟩
 · change z+arc u v 0=b;rw [e0,bu]
 · change z+arc u v 1=c;rw [e1,cv]
 · intro t;change ‖z+arc u v t‖=‖b‖;apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   have e:⟪z,arc u v t⟫=0:=by simp [z,real_inner_smul_left,arc_orthogonal uh vh]
   rw [norm_add_sq_real,e,arc_norm (chord_nz L ul vl v0 t)];linarith
 · intro t;change ⟪h,z+arc u v t⟫=_
   rw [inner_add_right,arc_orthogonal uh vh,add_zero,←bu,inner_add_right,uh,add_zero]
 · intro t ht;change 0<L (z+arc u v t);rw [map_add,zl,zero_add];exact arc_level L ul vl t.property.1 ht
end A3Fold.Tetra

-- A3TetraData
namespace A3Fold.Tetra
open scoped RealInnerProductSpace
@[simp] theorem tuple_third (a b c:ℝ):(![a,b,c]:Fin 3→ℝ) 2=c:=rfl
def rightAxis:Space:=!₂[16,20,0]
def leftAxis:Space:=!₂[-16,20,0]
def rightTip:Space:=!₂[25,0,0]
def leftTip:Space:=!₂[-25,0,0]
def joined:Space:=!₂[0,20,15]
noncomputable def L:Space →L[ℝ] ℝ:=innerSL ℝ (!₂[(1:ℝ)/25,-(4:ℝ)/125,(2:ℝ)/25]:Space)
noncomputable def M:Space →L[ℝ] ℝ:=innerSL ℝ (!₂[-(1:ℝ)/25,-(4:ℝ)/125,(16:ℝ)/375]:Space)
theorem L_coord (x:Space):L x=(x 0-(4/5)*x 1+2*x 2)/25:=by
 change ⟪_,x⟫=_
 rw [inner_3];change 1/25*x 0+ (-4)/125*x 1+2/25*x 2=_;ring
theorem M_coord (x:Space):M x=(-x 0-(4/5)*x 1+(16/15)*x 2)/25:=by
 change ⟪_,x⟫=_
 rw [inner_3];change (-1)/25*x 0+ (-4)/125*x 1+16/375*x 2=_;ring
theorem selectors:
 L rightAxis=0 ∧ L rightTip=1 ∧ L leftAxis= -32/25 ∧ L leftTip= -1 ∧ L joined=14/25 ∧
 M leftAxis=0 ∧ M leftTip=1 ∧ M rightAxis= -32/25 ∧ M joined=0:=by
 norm_num [L_coord,M_coord,rightAxis,rightTip,leftAxis,leftTip,joined]
theorem hinge_grams:
 ⟪rightAxis,rightTip⟫=400 ∧ ⟪rightAxis,joined⟫=400 ∧ ⟪leftAxis,leftTip⟫=400 ∧
 ⟪leftAxis,joined⟫=400 ∧ ‖rightAxis‖^2=656 ∧ ‖leftAxis‖^2=656 ∧
 ‖rightTip‖^2=625 ∧ ‖leftTip‖^2=625 ∧ ‖joined‖^2=625:=by
 norm_num [inner_3,norm_sq_3,rightAxis,rightTip,leftAxis,leftTip,joined]
end A3Fold.Tetra

-- A3GramPanel
namespace A3Fold.Tetra
open scoped RealInnerProductSpace
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
theorem gram_norm {u v:X}{h k:Y}(hu:‖u‖=‖h‖)(hv:‖v‖=‖k‖)(hd:⟪u,v⟫=⟪h,k⟫)(a b:ℝ):
 ‖a • u+b • v‖=‖a • h+b • k‖:=by
 apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
 simp only [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,hu,hv,hd]
/-- An isometry of a planar panel built solely from its two edge vectors'
Gram data. No claim about an extension reflecting either halfspace. -/
noncomputable def panelGram (u v:X)(h k:Y)(A B:X→ₗ[ℝ]ℝ)
 (coordinates:∀x,A x • u+B x • v=x)(hu:‖u‖=‖h‖)(hv:‖v‖=‖k‖)(hd:⟪u,v⟫=⟪h,k⟫):X→ₗᵢ[ℝ]Y where
 toFun x:=A x • h+B x • k
 map_add' x y:=by simp only [map_add,add_smul];abel
 map_smul' t x:=by simp only [map_smul,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]
 norm_map' x:=(gram_norm hu hv hd _ _).symm.trans (congrArg norm (coordinates x))
end A3Fold.Tetra

-- A3TetraMetricCore
-- Begin A3BothOrbits.
namespace A3Fold.Tetra
open scoped RealInnerProductSpace
def Orbit (L:Space →L[ℝ] ℝ)(h b c:Space):Prop:=
 ∃a:C(unitInterval,Space),a 0=b ∧ a 1=c ∧ (∀t,‖a t‖=‖b‖) ∧
 (∀t,⟪h,a t⟫=⟪h,b⟫) ∧ ∀t:unitInterval,t<1→0<L (a t)
theorem both_orbits:Orbit L rightAxis rightTip joined ∧ Orbit M leftAxis leftTip joined:=by
 obtain ⟨lU,lP,lV,lN,lW,mV,mN,mU,mW⟩:=selectors
 obtain ⟨uP,uW,vN,vW,u2,v2,p2,n2,w2⟩:=hinge_grams
 constructor
 · apply rotating_tip L rightAxis rightTip joined (25/41) lU lP (by rw [lW];norm_num)
   · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (p2.trans w2.symm)
   · rw [uP,u2];norm_num
   · rw [uW,u2];norm_num
 · apply rotating_tip M leftAxis leftTip joined (25/41) mV mN mW.ge
   · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (n2.trans w2.symm)
   · rw [vN,v2];norm_num
   · rw [vW,v2];norm_num
end A3Fold.Tetra

-- Begin A3TwoFrames.
namespace A3Fold.Tetra
open OMA.S_mo_395834
open scoped RealInnerProductSpace
def axis2 (east:Bool):Plane:=if east then !₂[16,20] else !₂[-16,20]
def tip2 (east:Bool):Plane:=if east then !₂[25,0] else !₂[-25,0]
noncomputable def axisWeight:Plane→ₗ[ℝ]ℝ:=(1/20:ℝ) • PiLp.projₗ 2 (fun _:Fin 2=>ℝ) 1
noncomputable def tipWeight (east:Bool):Plane→ₗ[ℝ]ℝ:=
 (1/25:ℝ) • ((if east then (1:ℝ) else -1) • PiLp.projₗ 2 (fun _:Fin 2=>ℝ) 0-
 (4/5:ℝ) • PiLp.projₗ 2 (fun _:Fin 2=>ℝ) 1)
theorem frame_rec (x:Plane)(east:Bool):
 axisWeight x • axis2 east +tipWeight east x • tip2 east=x:=by
 ext i;fin_cases i <;> cases east <;> simp [axisWeight,tipWeight,axis2,tip2] <;> ring
theorem frame_dot (u v:Plane):⟪flat u,flat v⟫=⟪u,v⟫:=flatLin.inner_map_map _ _
noncomputable def leafChart (east:Bool)(b:Space)
 (hb:‖b‖=‖flat (tip2 east)‖)(dot:⟪flat (axis2 east),b⟫=⟪axis2 east,tip2 east⟫):Plane→ₗᵢ[ℝ]Space:=
 panelGram _ _ (flat (axis2 east)) b axisWeight (tipWeight east) (fun x=>frame_rec x east)
  (flatLin.norm_map _).symm (hb.trans (flatLin.norm_map _)).symm dot.symm
theorem right_input (x:Plane):flat x=axisWeight x • rightAxis+tipWeight true x • rightTip:=by
 calc
  flat x=flat (axisWeight x • axis2 true+tipWeight true x • tip2 true):=congrArg flat (frame_rec x true).symm
  _=axisWeight x • flatLin (axis2 true)+tipWeight true x • flatLin (tip2 true):=by
   change flatLin _=_;rw [map_add,map_smul,map_smul]
  _=_:=rfl
theorem left_input (x:Plane):flat x=axisWeight x • leftAxis+tipWeight false x • leftTip:=by
 calc
  flat x=flat (axisWeight x • axis2 false+tipWeight false x • tip2 false):=congrArg flat (frame_rec x false).symm
  _=axisWeight x • flatLin (axis2 false)+tipWeight false x • flatLin (tip2 false):=by
   change flatLin _=_;rw [map_add,map_smul,map_smul]
  _=_:=rfl
end A3Fold.Tetra

-- A3StoppedAmbient
namespace A3Fold.Cup.FlatEar
open Metric Set
variable {P X:Type*} [MetricSpace P] [CompactSpace P] [NormedAddCommGroup X]
/-- The ambient hinge may finally collapse its bookkeeping halfspace:
stopping a hair early tracks the exact limiting motion on ANY compact
material packet, including a previous folded packet with overlapping layers. -/
theorem stop_ambient (A:C(Clock×X,X))(s:C(P,X))(start:∀x,A (0,x)=x)
 (inj:∀t:Clock,t<1→Function.Injective (fun x:X=>A (t,x))):
 Tracks s (A.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))):=by
 let F:=A.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))
 intro ε ep
 obtain ⟨η,ηp,cont⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous F.continuous) ε ep
 let d:=min (η/2) (1/2)
 have dp:0<d:=lt_min (by positivity) (by norm_num)
 have d1:d≤1/2:=min_le_right _ _
 have dh:d<η:=(min_le_left _ _).trans_lt (by linarith)
 let u:Clock:=⟨1-d,by constructor <;> linarith⟩
 let cut:C(Clock×X,Clock×X):=⟨fun z=>(z.1*u,z.2),by fun_prop⟩
 refine ⟨A.comp cut,?_,?_,?_⟩
 · intro x;change A ((0:Clock)*u,x)=x;simpa using start x
 · intro t;change Function.Injective (fun x:X=>A (t*u,x));apply inj;change (t:ℝ)*(1-d)<1
   have h:=mul_le_mul_of_nonneg_right t.property.2 (by linarith:0≤1-d);linarith
 · intro t p;change dist (F (t*u,p)) (F (t,p))<ε;apply cont
   rw [Prod.dist_eq,dist_self,max_lt_iff];refine ⟨?_,ηp⟩
   change |(t:ℝ)*(1-d)-t|<η
   rw [abs_of_nonpos (by nlinarith only [mul_nonneg t.property.1 dp.le])]
   nlinarith only [mul_le_mul_of_nonneg_right t.property.2 dp.le,dh]
end A3Fold.Cup.FlatEar

-- A3RealHinges
namespace A3Fold.Tetra
open OMA.S_mo_395834 A3Fold.Cup.FlatEar
open scoped RealInnerProductSpace
noncomputable def rightArc:C(unitInterval,Space):=Classical.choose both_orbits.1
noncomputable def leftArc:C(unitInterval,Space):=Classical.choose both_orbits.2
theorem right_law:rightArc 0=rightTip ∧ rightArc 1=joined ∧ (∀t,‖rightArc t‖=‖rightTip‖) ∧
 (∀t,⟪rightAxis,rightArc t⟫=⟪rightAxis,rightTip⟫) ∧ ∀t:unitInterval,t<1→0<L (rightArc t):=Classical.choose_spec both_orbits.1
theorem left_law:leftArc 0=leftTip ∧ leftArc 1=joined ∧ (∀t,‖leftArc t‖=‖leftTip‖) ∧
 (∀t,⟪leftAxis,leftArc t⟫=⟪leftAxis,leftTip⟫) ∧ ∀t:unitInterval,t<1→0<M (leftArc t):=Classical.choose_spec both_orbits.2
theorem cont_hinge_tip (K:Space →L[ℝ] ℝ)(b:Space)(a:C(Time,Space)):
 Continuous (fun z:Time×Space=>hinge K b (a z.1) z.2):=by
   have h:Continuous (fun z:Time×Space=>K z.2):=K.continuous.comp continuous_snd
   have k:Continuous (fun z:Time×Space=>a z.1):=a.continuous.comp continuous_fst
   exact continuous_snd.add ((continuous_const.max h).smul (k.sub continuous_const))
noncomputable def rightMove:C(Time×Space,Space):=⟨fun z=>hinge L rightTip (rightArc z.1) z.2,cont_hinge_tip L rightTip rightArc⟩
noncomputable def leftMove:C(Time×Space,Space):=⟨fun z=>hinge M leftTip (leftArc z.1) z.2,cont_hinge_tip M leftTip leftArc⟩
theorem rStart(x:Space):rightMove (0,x)=x:=by change hinge L rightTip (rightArc 0) x=x;rw [right_law.1,hinge_start]
theorem lStart(x:Space):leftMove (0,x)=x:=by change hinge M leftTip (leftArc 0) x=x;rw [left_law.1,hinge_start]
theorem rSlice (t:Time)(ht:t<1):Function.Injective (fun x:Space=>rightMove (t,x)):=by
 change Function.Injective (hinge L rightTip (rightArc t))
 exact hinge_injective (b:=rightTip) (a:=rightArc t) L selectors.2.1 (right_law.2.2.2.2 t ht)
theorem lSlice (t:Time)(ht:t<1):Function.Injective (fun x:Space=>leftMove (t,x)):=by
 change Function.Injective (hinge M leftTip (leftArc t))
 obtain ⟨_,_,_,_,_,_,mN,_,_⟩:=selectors
 exact hinge_injective (b:=leftTip) (a:=leftArc t) M mN (left_law.2.2.2.2 t ht)
theorem both_tracks {P:Type*} [MetricSpace P] [CompactSpace P](s:C(P,Space)):
 Tracks s (rightMove.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))) ∧
 Tracks s (leftMove.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))):=by
 exact ⟨stop_ambient (P:=P) (X:=Space) rightMove s rStart rSlice,
   stop_ambient (P:=P) (X:=Space) leftMove s lStart lSlice⟩
noncomputable def rChart(t:Time):Plane→ᵃⁱ[ℝ]Space:=(leafChart true (rightArc t)
 (right_law.2.2.1 t) ((right_law.2.2.2.1 t).trans (frame_dot (axis2 true) (tip2 true)))).toAffineIsometry
noncomputable def lChart(t:Time):Plane→ᵃⁱ[ℝ]Space:=(leafChart false (leftArc t)
 (left_law.2.2.1 t) ((left_law.2.2.2.1 t).trans (frame_dot (axis2 false) (tip2 false)))).toAffineIsometry
end A3Fold.Tetra

-- A3MovingCharts
namespace A3Fold.Tetra
open OMA.S_mo_395834
theorem level_right(q:Plane):L (flat q)=tipWeight true q:=by
 obtain ⟨hu,hp,_⟩:=selectors;rw [right_input,map_add,map_smul,map_smul,hu,hp];simp
theorem level_left(q:Plane):M (flat q)=tipWeight false q:=by
 obtain ⟨_,_,_,_,_,hv,hn,_⟩:=selectors;rw [left_input,map_add,map_smul,map_smul,hv,hn];simp
theorem right_fixed (t:Time)(q:Plane)(z:tipWeight true q≤0):rightMove (t,flat q)=flat q:=
 hinge_fixed _ _ _ _ ((level_right q).trans_le z)
theorem left_fixed (t:Time)(q:Plane)(z:tipWeight false q≤0):leftMove (t,flat q)=flat q:=
 hinge_fixed _ _ _ _ ((level_left q).trans_le z)
theorem right_moves(t:Time)(q:Plane)(pos:0≤tipWeight true q):rightMove (t,flat q)=rChart t q:=by
 change flat q+max 0 (L (flat q)) • (rightArc t-rightTip)=axisWeight q • rightAxis+tipWeight true q • rightArc t
 rw [level_right,max_eq_right pos,right_input,smul_sub];abel
theorem left_moves(t:Time)(q:Plane)(pos:0≤tipWeight false q):leftMove (t,flat q)=lChart t q:=by
 change flat q+max 0 (M (flat q)) • (leftArc t-leftTip)=axisWeight q • leftAxis+tipWeight false q • leftArc t
 rw [level_left,max_eq_right pos,left_input,smul_sub];abel
theorem held_right (t:Time)(q:Plane)(above:0≤q 1)(pos:0≤tipWeight true q):
 leftMove (t,rightMove (1,flat q))=rChart 1 q:=by
 rw [right_moves _ _ pos]
 apply hinge_fixed
 obtain ⟨_,_,_,_,_,_,_,mu,mw⟩:=selectors
 change M (axisWeight q • rightAxis+tipWeight true q • rightArc 1)≤0
 rw [right_law.2.1,map_add,map_smul,map_smul,mu,mw]
 have au:0≤axisWeight q:=by change 0≤(1/20:ℝ)*q 1;positivity
 simp only [smul_eq_mul,mul_zero,add_zero];linarith
theorem held_middle (t:Time)(q:Plane)(r:tipWeight true q≤0)(l:tipWeight false q≤0):
 leftMove (t,rightMove (1,flat q))=flat q:=by rw [right_fixed _ _ r,left_fixed _ _ l]
theorem moving_left (t:Time)(q:Plane)(r:tipWeight true q≤0)(l:0≤tipWeight false q):
 leftMove (t,rightMove (1,flat q))=lChart t q:=by rw [right_fixed _ _ r,left_moves _ _ l]
end A3Fold.Tetra

-- A3ChartedHingePair
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set A3Fold.Cup.FlatEar
theorem moving_patterns {P:Blank}(f:C(Plane,Plane))(cv:allCharts f)(high:∀x∈P.region,0≤f x 1)(t:Time):
 HasCreasePattern P (fun p=>rightMove (t,flat (f p.val))) ∧
 HasCreasePattern P (fun p=>leftMove (t,rightMove (1,flat (f p.val)))):=by
 constructor
 · apply registered_relative_pattern P (fun x=>rightMove (t,flat (f x)));intro v raw
   apply three_piece (triangle v) f (fun q=>rightMove (t,flat q)) (cv v)
     (tipWeight true).toAffineMap (tipWeight false).toAffineMap (rChart t) flatLin.toAffineIsometry flatLin.toAffineIsometry
   · intro x _ h;exact right_moves _ _ h
   · intro x _ h _;exact right_fixed _ _ h
   · intro x _ h _;exact right_fixed _ _ h
 · apply registered_relative_pattern P (fun x=>leftMove (t,rightMove (1,flat (f x))));intro v raw
   apply three_piece (triangle v) f (fun q=>leftMove (t,rightMove (1,flat q))) (cv v)
     (tipWeight true).toAffineMap (tipWeight false).toAffineMap (rChart 1) (lChart t) flatLin.toAffineIsometry
   · intro x hx h;exact held_right _ _ (high x (raw hx)) h
   · intro x _ h l;exact moving_left _ _ h l
   · intro x _ h l;exact held_middle _ _ h l
noncomputable def takeStep {P:Blank}(A:C(Time×Space,Space))(s:C(P.region,Space)):C(Time×P.region,Space):=
 A.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))
theorem spatial_pair {P:Blank}(f:C(Plane,Plane))(cv:allCharts f)(high:∀x∈P.region,0≤f x 1):
 let s:=flatPacket (paper (P:=P) f)
 FeasiblePath P s (last (takeStep leftMove (last (takeStep rightMove s)))):=by
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 let s:=flatPacket (paper (P:=P) f)
 let A:=takeStep rightMove s
 let B:=takeStep leftMove (last A)
 have one:FeasiblePath P s (last A):=⟨A,fun p=>rStart _,fun p=>rfl,fun t=>(moving_patterns f cv high t).1,(both_tracks s).1⟩
 have two:FeasiblePath P (last A) (last B):=⟨B,fun p=>lStart _,fun p=>rfl,fun t=>(moving_patterns f cv high t).2,(both_tracks (last A)).2⟩
 exact one.join two
end A3Fold.Tetra

-- A3FoldingFacesCore
-- Begin A3TetraFaces.
namespace A3Fold.Tetra
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem hinge_ray (f:X→L[ℝ]ℝ)(h b c:X)(fh:f h=0)(fb:f b=1)(u v:ℝ)(pv:0≤v):
 hinge f b c (u • h+v • b)=u • h+v • c:=by
 have eq:f (u • h+v • b)=v:=by simp [fh,fb]
 rw [hinge,eq,max_eq_right pv,smul_sub];abel
noncomputable def finish (x:Space):Space:=hinge M leftTip joined (hinge L rightTip joined x)
/-- All three side triangles are mapped pointwise onto the precise barycentric
triangles of the intended tetrahedron; earlier paper layers need not be visible. -/
theorem finish_faces (u v:ℝ)(pu:0≤u)(pv:0≤v):
 finish (u • rightAxis+v • rightTip)=u • rightAxis+v • joined ∧
 finish (u • rightAxis+v • leftAxis)=u • rightAxis+v • leftAxis ∧
 finish (u • leftAxis+v • leftTip)=u • leftAxis+v • joined:=by
 obtain ⟨lU,lP,lV,lN,lW,mV,mN,mU,mW⟩:=selectors
 have lback:L (u • leftAxis+v • leftTip)≤0:=by
   simp only [map_add,map_smul,smul_eq_mul,lV,lN];linarith
 have lmid:L (u • rightAxis+v • leftAxis)≤0:=by
   simp only [map_add,map_smul,smul_eq_mul,lU,lV];linarith
 have mmid:M (u • rightAxis+v • leftAxis)≤0:=by
   simp only [map_add,map_smul,smul_eq_mul,mU,mV];linarith
 have mback:M (u • rightAxis+v • joined)≤0:=by
   simp only [map_add,map_smul,smul_eq_mul,mU,mW];linarith
 constructor
 · rw [finish,hinge_ray _ _ _ _ lU lP _ _ pv,hinge_fixed _ _ _ _ mback]
 constructor
 · rw [finish,hinge_fixed _ _ _ _ lmid,hinge_fixed _ _ _ _ mmid]
 · rw [finish,hinge_fixed _ _ _ _ lback,hinge_ray _ _ _ _ mV mN _ _ pv]
end A3Fold.Tetra

-- Begin A3QuarterTurn.
namespace A3Fold.Tetra
noncomputable def ca (t:ℝ):ℝ:=(1-t^2)/(1+t^2)
noncomputable def sa (t:ℝ):ℝ:=2*t/(1+t^2)
theorem rational_circle (t:ℝ):ca t^2+sa t^2=1:=by
 have d:1+t^2≠0:=by positivity
 unfold ca sa;field_simp;ring
noncomputable def spin (t:ℝ)(x:Space):Space:=
 !₂[x 0,ca t*x 1-sa t*x 2,sa t*x 1+ca t*x 2]
noncomputable def spinIso(t:ℝ):Space→ₗᵢ[ℝ]Space where
 toFun:=spin t
 map_add' x y:=by ext i;fin_cases i <;> simp [spin] <;> ring
 map_smul' r x:=by ext i;fin_cases i <;> simp [spin] <;> ring
 norm_map' x:=by
   apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   rw [norm_sq_3,norm_sq_3]
   change (x 0)^2+(ca t*x 1-sa t*x 2)^2+(sa t*x 1+ca t*x 2)^2=_
   linear_combination ((x 1)^2+(x 2)^2)*rational_circle t
noncomputable def axisLift (t:ℝ):Space:=!₂[0,0,-20*t]
noncomputable def align (t:ℝ):Space→ᵃⁱ[ℝ]Space:=
 (AffineIsometryEquiv.constVAdd ℝ Space (axisLift t)).toAffineIsometry.comp (spinIso t).toAffineIsometry
theorem align_start (x:Space):align 0 x=x:=by
 change axisLift 0+spin 0 x=x
 ext i;fin_cases i <;> simp [axisLift,spin,ca,sa]
theorem align_end (x:Space):align 1 x= !₂[x 0,-x 2,x 1-20]:=by
 change axisLift 1+spin 1 x=_
 ext i;fin_cases i <;> norm_num [axisLift,spin,ca,sa] <;> ring
theorem align_cont:Continuous (fun z:unitInterval×Space=>align z.1.val z.2):=by
 change Continuous (fun z:unitInterval×Space=>axisLift z.1.val+spin z.1.val z.2)
 unfold axisLift spin ca sa
 fun_prop (disch:=intro x;positivity)
end A3Fold.Tetra

-- A3AlignMotion
namespace A3Fold.Tetra
open OMA.S_mo_395834 A3Fold.Cup.FlatEar
theorem rigid_post {P:Blank}(s:C(P.region,Space))(p:HasCreasePattern P s)(E:Space→ᵃⁱ[ℝ]Space):
 HasCreasePattern P (fun z=>E (s z)):=by
 obtain ⟨n,v,raw,charts⟩:=p
 refine ⟨n,v,raw,?_⟩;intro i;obtain ⟨B,h⟩:=charts i
 exact ⟨E.comp B,fun q hq=>congrArg E (h q hq)⟩
theorem align_path {P:Blank}(s:C(P.region,Space))(p:HasCreasePattern P s):
 FeasiblePath P s ((⟨align 1,(align 1).continuous⟩:C(Space,Space)).comp s):=by
 let A:C(Time×Space,Space):=⟨fun z=>align z.1.val z.2,align_cont⟩
 let F:=A.comp (ContinuousMap.fst.prodMk (s.comp ContinuousMap.snd))
 refine ⟨F,fun x=>align_start _,fun _=>rfl,fun t=>rigid_post s p (align t.val),?_⟩
 intro ε ep;refine ⟨A,fun _=>align_start _,fun t=>(align t.val).injective,?_⟩
 intro t q;change dist (align t.val (s q)) (align t.val (s q))<ε;simpa using ep
end A3Fold.Tetra

-- A3FanCorrespondence
namespace A3Fold.Tetra
open Set
/-- Barycentric correspondence, with no arbitrary owner chosen for a hinge
point. The ultimate actual fold is single-valued, so these may overlap. -/
inductive Corresponds:(ℝ×ℝ)→(Fin 4→ℝ)→Prop where
 | right (u v:ℝ)(h:bary2 u v):Corresponds (16*u+25*v,20*u) ![1-u-v,u,0,v]
 | middle (u v:ℝ)(h:bary2 u v):Corresponds (16*u-16*v,20*u+20*v) ![1-u-v,u,v,0]
 | left (u v:ℝ)(h:bary2 u v):Corresponds (-16*u-25*v,20*u) ![1-u-v,0,u,v]
theorem every_fan_point {x y:ℝ}(h:trap x y):∃w,Corresponds (x,y) w:=by
 by_cases r:(4/5)*y≤x
 · obtain ⟨b,hx,hy⟩:=right_panel h r
   exact ⟨_,(congrArg₂ Prod.mk hx hy).symm ▸ Corresponds.right _ _ b⟩
 by_cases l:(4/5)*y≤ -x
 · obtain ⟨b,hx,hy⟩:=right_panel (trap_mirror.mpr h) l
   have q:x= -16*(y/20)-25*((-x-(4/5)*y)/25):=by linarith
   exact ⟨_,(congrArg₂ Prod.mk q hy).symm ▸ Corresponds.left _ _ b⟩
 · obtain ⟨b,hx,hy⟩:=center_panel h (by linarith) (le_of_not_ge r)
   exact ⟨_,(congrArg₂ Prod.mk hx hy).symm ▸ Corresponds.middle _ _ b⟩
theorem every_side_weight (w:Fin 4→ℝ)(pos:∀i,0≤w i)(total:∑i,w i=1)
 (rim:∃i:Fin 3,w i.succ=0):∃q:ℝ×ℝ,trap q.1 q.2 ∧ Corresponds q w:=by
 simp [Fin.sum_univ_succ] at total
 obtain ⟨i,hi⟩:=rim;fin_cases i
 · change w 1=0 at hi
   have b:bary2 (w 2) (w 3):=⟨pos _,pos _,by linarith [pos 0]⟩
   have t:=right_back b
   have m:trap (-16*w 2-25*w 3) (20*w 2):=by convert trap_mirror.mpr t.1 using 1 <;> ring
   have e:![1-w 2-w 3,0,w 2,w 3]=w:=by ext j;fin_cases j <;> first | rfl | exact hi.symm | (change 1-w 2-w 3=w 0;linarith)
   exact ⟨_,m,e ▸ Corresponds.left _ _ b⟩
 · change w 2=0 at hi
   have b:bary2 (w 1) (w 3):=⟨pos _,pos _,by linarith [pos 0]⟩
   have e:![1-w 1-w 3,w 1,0,w 3]=w:=by ext j;fin_cases j <;> first | rfl | exact hi.symm | (change 1-w 1-w 3=w 0;linarith)
   exact ⟨_,(right_back b).1,e ▸ Corresponds.right _ _ b⟩
 · change w 3=0 at hi
   have b:bary2 (w 1) (w 2):=⟨pos _,pos _,by linarith [pos 0]⟩
   have e:![1-w 1-w 2,w 1,w 2,0]=w:=by ext j;fin_cases j <;> first | rfl | exact hi.symm | (change 1-w 1-w 2=w 0;linarith)
   exact ⟨_,(center_back b).1,e ▸ Corresponds.middle _ _ b⟩
end A3Fold.Tetra

-- A3TetraHullCore
-- Begin A3TetraBary.
namespace A3Fold.Tetra
open Set
variable {I X:Type*} [Fintype I] [AddCommGroup X] [Module ℝ X]
theorem finite_barycentric (v:I→X):
 convexHull ℝ (range v)={x|∃w:I→ℝ,(∀i,0≤w i) ∧ (∑i,w i)=1 ∧ ∑i,w i • v i=x}:=by
 classical
 let L:(I→ℝ)→ₗ[ℝ]X:=∑i,(LinearMap.proj (R:=ℝ) i).smulRight (v i)
 have e(i:I):L (Pi.single i (1:ℝ))=v i:=by simp [L,LinearMap.sum_apply,Pi.single_apply,Finset.sum_ite_eq']
 have a:L '' stdSimplex ℝ I=convexHull ℝ (range v):=by
   rw [←convexHull_rangle_single_eq_stdSimplex,LinearMap.image_convexHull,←range_comp]
   change convexHull ℝ (range (fun i=>L (Pi.single i 1)))=_;simp only [e]
 rw [←a];ext x;constructor
 · rintro ⟨w,⟨hw,sw⟩,rfl⟩;exact ⟨w,hw,sw,by simp [L,LinearMap.sum_apply]⟩
 · rintro ⟨w,hw,sw,rfl⟩;exact ⟨w,⟨hw,sw⟩,by simp [L,LinearMap.sum_apply]⟩
theorem affine_bary_hull (v:I→X)(f:I→X→ᵃ[ℝ]ℝ)(nonneg:∀i j,0≤f i (v j))
 (total:∀x,(∑i,f i x)=1)(recover:∀x,∑i,f i x • v i=x):
 convexHull ℝ (range v)={x|∀i,0≤f i x}:=by
 apply subset_antisymm
 · intro x hx i
   have h:range v⊆(f i) ⁻¹' Ici 0:=by rintro _ ⟨j,rfl⟩;exact nonneg i j
   exact convexHull_min h ((convex_Ici (0:ℝ)).affine_preimage (f i)) hx
 · intro x pos;rw [finite_barycentric];exact ⟨fun i=>f i x,pos,total x,recover x⟩
end A3Fold.Tetra

-- Begin A3TetraInterior.
namespace A3Fold.Tetra
open Set Topology Metric
variable {X I:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
/-- A nonconstant defining facet inequality cannot be tight at an ambient
interior point. Move infinitesimally opposite a point where it is strict. -/
theorem strict_at_interior {S:Set X}(f:X→ᵃ[ℝ]ℝ)(nonneg:∀x∈S,0≤f x)
 {x:X}(hi:x∈interior S)(u:X)(pu:0<f u):0<f x:=by
 by_contra hn
 have zero:f x=0:=le_antisymm (le_of_not_gt hn) (nonneg x (interior_subset hi))
 let g:ℝ→X:=fun t=>AffineMap.lineMap x u t
 have cg:Continuous g:=by change Continuous (fun t:ℝ=>AffineMap.lineMap x u t);simp_rw [AffineMap.lineMap_apply_module];fun_prop
 have at0:g 0=x:=AffineMap.lineMap_apply_zero _ _
 have nh:g ⁻¹' S∈𝓝 (0:ℝ):=cg.continuousAt.preimage_mem_nhds (by rw [at0];exact mem_interior_iff_mem_nhds.mp hi)
 obtain ⟨r,rp,bd⟩:=Metric.mem_nhds_iff.mp nh
 have inside:(-(r/2):ℝ)∈ball (0:ℝ) r:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (by positivity)];linarith
 have pos:=nonneg _ (bd inside)
 change 0≤f (AffineMap.lineMap x u (-(r/2))) at pos
 rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,zero] at pos
 simp only [smul_eq_mul,mul_zero,zero_add] at pos
 linarith [mul_pos (half_pos rp) pu]
theorem strict_region (f:I→X→ᵃ[ℝ]ℝ)(cont:∀i,Continuous (f i))(positive:∀i,∃u,0<f i u):
 interior {x|∀i,0≤f i x}={x|∀i,0<f i x}:=by
 ext x;constructor
 · intro h i;obtain ⟨u,hu⟩:=positive i
   exact strict_at_interior (S:={y:X|∀j,0≤f j y}) (f i) (fun y hy=>hy i) h u hu
 · intro h
   have openS:IsOpen (⋂i,{y:X|0<f i y}):=isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (cont i))
   have sub:(⋂i,{y:X|0<f i y})⊆{y:X|∀i,0≤f i y}:=by
     intro y hy i;have lt:0<f i y:=mem_iInter.mp hy i;exact lt.le
   apply interior_mono sub
   rw [openS.interior_eq];exact mem_iInter.mpr h
end A3Fold.Tetra

-- Begin A3ExplicitTetraHull.
namespace A3Fold.Tetra
open OMA.S_mo_395834 (Space)
@[simp] theorem hull_tuple_three (a b c:ℝ):(![a,b,c]:Fin 3→ℝ) 2=c:=rfl
open Set
def tverts:Fin 4→Space:=![!₂[0,0,-20],!₂[16,0,0],!₂[-16,0,0],!₂[0,-15,0]]
noncomputable def weights4 (x:Space):Fin 4→ℝ:=
 ![-x 2/20,(1+x 2/20+x 1/15+x 0/16)/2,(1+x 2/20+x 1/15-x 0/16)/2,-x 1/15]
@[simp] theorem tuple4_two {Y:Type*}(a b c d:Y):(![a,b,c,d]:Fin 4→Y) 2=c:=rfl
@[simp] theorem tuple4_last {Y:Type*}(a b c d:Y):(![a,b,c,d]:Fin 4→Y) 3=d:=rfl
theorem weights_total (x:Space):∑i,weights4 x i=1:=by
 simp [Fin.sum_univ_succ,weights4];ring
theorem bary4 (w:Fin 4→ℝ):∑i,w i • tverts i=
 (!₂[16*(w 1-w 2),-15*w 3,-20*w 0]:Space):=by
 ext i;fin_cases i <;> simp [Fin.sum_univ_succ,tverts] <;> ring
theorem recovers (x:Space):∑i,weights4 x i • tverts i=x:=by
 rw [bary4];ext i;fin_cases i <;> simp [weights4] <;> ring
theorem uniqueness (w:Fin 4→ℝ)(total:∑i,w i=1):
 weights4 (∑i,w i • tverts i)=w:=by
 rw [bary4];simp [Fin.sum_univ_succ] at total
 ext i;fin_cases i <;> simp [weights4] <;> linarith
theorem tetra_hull:
 convexHull ℝ (range tverts)={x|∀i,0≤weights4 x i}:=by
 rw [finite_barycentric];ext x;constructor
 · rintro ⟨w,ok,tot,rfl⟩
   change ∀i,0≤weights4 (∑j,w j • tverts j) i
   rw [uniqueness w tot];exact ok
 · intro h;exact ⟨_,h,weights_total x,recovers x⟩
end A3Fold.Tetra

-- A3LaunchCoordinates
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set
noncomputable def launch(q:ℝ×ℝ):Space:=align 1 (finish (flat (!₂[q.1,q.2])))
theorem correspond_image {q:ℝ×ℝ}{w:Fin 4→ℝ}(h:Corresponds q w):
 launch q=∑i,w i • tverts i:=by
 cases h with
 | right u v b=>
   have e:flat (!₂[16*u+25*v,20*u])=u • rightAxis+v • rightTip:=by
     ext i;fin_cases i <;> simp [flat,rightAxis,rightTip] <;> ring
   change align 1 (finish (flat (!₂[16*u+25*v,20*u])))=_
   rw [e,(finish_faces u v b.1 b.2.1).1,align_end,bary4]
   ext i;fin_cases i <;> simp [rightAxis,joined] <;> ring
 | middle u v b=>
   have e:flat (!₂[16*u-16*v,20*u+20*v])=u • rightAxis+v • leftAxis:=by
     ext i;fin_cases i <;> simp [flat,rightAxis,leftAxis] <;> ring
   change align 1 (finish (flat (!₂[16*u-16*v,20*u+20*v])))=_
   rw [e,(finish_faces u v b.1 b.2.1).2.1,align_end,bary4]
   ext i;fin_cases i <;> simp [rightAxis,leftAxis] <;> ring
 | left u v b=>
   have e:flat (!₂[-16*u-25*v,20*u])=u • leftAxis+v • leftTip:=by
     ext i;fin_cases i <;> simp [flat,leftAxis,leftTip] <;> ring
   change align 1 (finish (flat (!₂[-16*u-25*v,20*u])))=_
   rw [e,(finish_faces u v b.1 b.2.1).2.2,align_end,bary4]
   ext i;fin_cases i <;> simp [leftAxis,joined] <;> ring
theorem correspond_weight {q:ℝ×ℝ}{w:Fin 4→ℝ}(h:Corresponds q w):
 (∀i,0≤w i) ∧ (∑i,w i)=1 ∧ ∃i:Fin 3,w i.succ=0:=by
 cases h with
 | right u v b=>
   exact ⟨fun i=>by fin_cases i <;> first | exact b.1 | exact b.2.1 | exact le_rfl | (change 0≤1-u-v;linarith [b.2.2]),by simp [Fin.sum_univ_succ] <;> ring,1,rfl⟩
 | middle u v b=>
   exact ⟨fun i=>by fin_cases i <;> first | exact b.1 | exact b.2.1 | exact le_rfl | (change 0≤1-u-v;linarith [b.2.2]),by simp [Fin.sum_univ_succ] <;> ring,2,rfl⟩
 | left u v b=>
   exact ⟨fun i=>by fin_cases i <;> first | exact b.1 | exact b.2.1 | exact le_rfl | (change 0≤1-u-v;linarith [b.2.2]),by simp [Fin.sum_univ_succ] <;> ring,0,rfl⟩
end A3Fold.Tetra

-- A3TetraBaryForms
namespace A3Fold.Tetra
open Set Topology
open OMA.S_mo_395834 (Space)
noncomputable def axisA(i:Fin 3):Space→ᵃ[ℝ]ℝ:=(PiLp.projₗ 2 (fun _:Fin 3=>ℝ) i).toAffineMap
noncomputable def baryA:Fin 4→Space→ᵃ[ℝ]ℝ:=
 let c:=AffineMap.const ℝ Space (1:ℝ)
 let x:=(1/16:ℝ) • axisA 0
 let y:=(1/15:ℝ) • axisA 1
 let z:=(1/20:ℝ) • axisA 2
 ![-z,(1/2:ℝ) • (c+z+y+x),(1/2:ℝ) • (c+z+y-x),-y]
theorem baryA_eval (i:Fin 4)(x:Space):baryA i x=weights4 x i:=by
 fin_cases i <;> simp [baryA,axisA,weights4] <;> ring
theorem weights_cont (i:Fin 4):Continuous (fun x:Space=>weights4 x i):=by
 fin_cases i <;> simp [weights4] <;> fun_prop
theorem positive_vertex (i:Fin 4):weights4 (tverts i) i=1:=by
 fin_cases i <;> norm_num [weights4,tverts]
theorem tetra_interior:interior (convexHull ℝ (range tverts))={x|∀i,0<weights4 x i}:=by
 rw [tetra_hull]
 simpa only [baryA_eval] using strict_region baryA
  (fun i=>by change Continuous (fun x:Space=>baryA i x);simpa only [baryA_eval] using weights_cont i)
  (fun i=>⟨tverts i,by rw [baryA_eval,positive_vertex];norm_num⟩)
end A3Fold.Tetra

-- A3RegisteredTetra
namespace A3Fold.Tetra
open Set Topology OMA.S_mo_395834
noncomputable def vertices:Finset Space:=Finset.univ.image tverts
theorem true_solid:solid vertices=convexHull ℝ (range tverts):=by simp [solid,vertices]
def lidDomain:Set Plane:={p|∀i:Fin 3,0≤weights4 (flat p) i.succ}
theorem base_weight (p:Plane):weights4 (flat p) 0=0:=by change -((0:ℝ))/20=0;norm_num
theorem lid_preimage:flat ⁻¹' solid vertices=lidDomain:=by
 rw [true_solid,tetra_hull];ext p;constructor
 · intro h i;exact h i.succ
 · intro h i;refine Fin.cases ?_ (fun j=>h j) i
   rw [base_weight]
theorem strict_lid:interior lidDomain={p|∀i:Fin 3,0<weights4 (flat p) i.succ}:=by
 let w:=fun i:Fin 3=>(baryA i.succ).comp flatLin.toAffineIsometry.toAffineMap
 have ev(i:Fin 3)(p:Plane):w i p=weights4 (flat p) i.succ:=baryA_eval _ _
 have co(i:Fin 3):Continuous (w i):=by
   change Continuous (fun p:Plane=>baryA i.succ (flat p))
   simp only [baryA_eval]
   fin_cases i <;> simp [weights4,flat] <;> fun_prop
 let p:Plane:=!₂[0,-5]
 have hi(i:Fin 3):0<weights4 (flat p) i.succ:=by fin_cases i <;> norm_num [weights4,p,flat]
 simpa only [ev,lidDomain] using strict_region w co (fun i=>⟨p,(ev i p).symm ▸ hi i⟩)
theorem lid_room:(interior lidDomain).Nonempty:=by
 rw [strict_lid];refine ⟨!₂[0,-5],?_⟩;intro i;fin_cases i <;> norm_num [weights4,flat]
noncomputable def tetraVessel:Vessel where
 vertices:=vertices
 hasInterior:=by
   rw [true_solid,tetra_interior];refine ⟨!₂[0,-3,-5],?_⟩;intro i;fin_cases i <;> norm_num [weights4]
 belowLid:=by
   intro x hx;rw [true_solid,tetra_hull] at hx
   have h:=hx (0:Fin 4);change 0≤ -x 2/20 at h;linarith
 lidHasArea:=by rw [lid_preimage];exact lid_room
end A3Fold.Tetra

-- A3TetraShell
namespace A3Fold.Tetra
open Set Topology OMA.S_mo_395834
theorem lies_flat (x:Space)(hz:x 2=0):flat (!₂[x 0,x 1])=x:=by
 ext i;fin_cases i
 · rfl
 · rfl
 · exact hz.symm
theorem lid_exact:tetraVessel.lid=flatLin '' lidDomain:=by
 ext x;constructor
 · rintro ⟨sol,hz⟩
   have e:=lies_flat x hz
   refine ⟨!₂[x 0,x 1],?_,e⟩;rw [←lid_preimage];change flat (!₂[x 0,x 1])∈solid vertices
   rw [e];exact sol
 · rintro ⟨p,hp,rfl⟩;rw [←lid_preimage] at hp;exact ⟨hp,rfl⟩
theorem lid_interior_exact:intrinsicInterior ℝ tetraVessel.lid=
 {x|x 2=0 ∧ ∀i:Fin 3,0<weights4 x i.succ}:=by
 rw [lid_exact];change intrinsicInterior ℝ (flatLin.toAffineIsometry '' lidDomain)=_
 rw [AffineIsometry.intrinsicInterior_image,ambient_intrinsic lid_room,strict_lid]
 ext x;constructor
 · rintro ⟨p,hp,rfl⟩;exact ⟨rfl,hp⟩
 · rintro ⟨hz,hp⟩;have e:=lies_flat x hz;refine ⟨!₂[x 0,x 1],?_,e⟩
   intro i;rw [e];exact hp i
/-- Removing the OPEN triangular lid leaves precisely the three whole
side triangles, including every point of the rim. -/
theorem shell_coords:tetraVessel.shell={x| (∀i,0≤weights4 x i) ∧ ∃i:Fin 3,weights4 x i.succ=0}:=by
 have closed:IsClosed (solid vertices):=vertices.finite_toSet.isCompact_convexHull ℝ |>.isClosed
 rw [Vessel.shell,lid_interior_exact]
 change frontier (solid vertices) \ _=_
 rw [closed.frontier_eq,true_solid,tetra_interior,tetra_hull]
 ext x;change (((∀i,0≤weights4 x i) ∧ ¬∀i,0<weights4 x i) ∧ ¬(x 2=0 ∧ ∀i:Fin 3,0<weights4 x i.succ)) ↔ _
 constructor
 · rintro ⟨⟨ok,bound⟩,notlid⟩;refine ⟨ok,?_⟩;by_contra miss
   push_neg at miss
   have pos(j:Fin 3):0<weights4 x j.succ:=lt_of_le_of_ne (ok _) (miss j).symm
   have o:weights4 x 0=0:=by
     by_contra nz
     have pp:0<weights4 x 0:=lt_of_le_of_ne (ok 0) (fun h=>nz h.symm)
     apply bound;intro i;exact Fin.cases pp pos i
   change -x 2/20=0 at o
   exact notlid ⟨by linarith,pos⟩
 · rintro ⟨ok,j,hj⟩
   exact ⟨⟨ok,fun h=>(h j.succ).ne' hj⟩,fun h=>(h.2 j).ne' hj⟩
end A3Fold.Tetra

-- A3LaunchShell
namespace A3Fold.Tetra
open Set OMA.S_mo_395834
/-- Exact range before any remaining material parametrization: all three
actual spatial side faces and the full rim, and not the open lid. -/
theorem launch_shell:launch '' {q:ℝ×ℝ|trap q.1 q.2}=tetraVessel.shell:=by
 rw [shell_coords];ext x;constructor
 · rintro ⟨⟨a,b⟩,hp,rfl⟩
   obtain ⟨w,hw⟩:=every_fan_point hp;obtain ⟨ok,tot,side⟩:=correspond_weight hw
   have e:weights4 (launch (a,b))=w:=by rw [correspond_image hw,uniqueness w tot]
   change (∀i,0≤weights4 (launch (a,b)) i) ∧ ∃i:Fin 3,weights4 (launch (a,b)) i.succ=0
   rw [e];exact ⟨ok,side⟩
 · rintro ⟨pos,side⟩
   obtain ⟨q,hq,pair⟩:=every_side_weight (weights4 x) pos (weights_total _) side
   exact ⟨q,hq,(correspond_image pair).trans (recovers x)⟩
theorem reach_shell {P:Blank}(s:P.region→ℝ×ℝ)(cs:range s={q:ℝ×ℝ|trap q.1 q.2}):
 range (launch∘s)=tetraVessel.shell:=by rw [range_comp,cs,launch_shell]
end A3Fold.Tetra

-- A3RawTransportCore
-- Begin A3SimilarityPattern.
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set
theorem transform_pattern {P Q:Blank}(i:Plane≃ᵃ[ℝ]Plane)(J:Space→Space)(f:Q.region→Space)(g:P.region→Space)
 (mask:P.region=i '' Q.region)(draw:∀q:Q.region,∀p:P.region,p.val=i q.val → g p=J (f q))
 (charts:∀A:Plane→ᵃⁱ[ℝ]Space,∃B:Plane→ᵃⁱ[ℝ]Space,∀q:Plane,B (i q)=J (A q))
 (pat:HasCreasePattern Q f):HasCreasePattern P g:=by
 obtain ⟨n,v,raw,ps⟩:=pat
 refine ⟨n,fun j=>i∘v j,?_,?_⟩
 · rw [mask,raw,image_iUnion];simp only [image_triangle]
 · intro j;obtain ⟨A,hA⟩:=ps j;obtain ⟨B,hB⟩:=charts A;refine ⟨B,?_⟩
   intro p hp;rw [←image_triangle] at hp;obtain ⟨y,hy,eq⟩:=hp
   let q:Q.region:=⟨y,raw.symm.subset (mem_iUnion.mpr ⟨j,hy⟩)⟩
   exact (draw q p eq.symm).trans ((congrArg J (hA q hy)).trans ((hB y).symm.trans (congrArg B eq)))
/-- A common positive scale for the material and ambient spaces cancels
from every individual chart. Translations are independent. -/
theorem similar_charts (i:Plane→Plane)(J:Space→Space)(u:Plane)(z:Space)(r:ℝ)
 (src:∀p,i p=r • p+u)(dst:∀x,J x=r • x+z)(A:Plane→ᵃⁱ[ℝ]Space):
 ∃B:Plane→ᵃⁱ[ℝ]Space,∀p:Plane,B (i p)=J (A p):=by
 let w:=r • A 0+z-A.linearIsometry u
 let B:Plane→ᵃⁱ[ℝ]Space:=(AffineIsometryEquiv.constVAdd ℝ Space w).toAffineIsometry.comp A.linearIsometry.toAffineIsometry
 refine ⟨B,?_⟩;intro p
 have a:A p=A.linearIsometry p+A 0:=by simpa using A.map_vadd (0:Plane) p
 change w+A.linearIsometry (i p)=_
 rw [src,dst,a,map_add,map_smul,smul_add];dsimp [w];abel
end A3Fold.Tetra

-- Begin A3LiftFeasible.
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set A3Fold.Cup.FlatEar
theorem lift_feasible {P Q:Blank}(i:Plane≃ᵃ[ℝ]Plane)(J:Space≃ₜSpace)(A:C(P.region,Q.region))
 (raw:∀p:P.region,i (A p).val=p.val)(mask:P.region=i '' Q.region)
 (charts:∀B:Plane→ᵃⁱ[ℝ]Space,∃G:Plane→ᵃⁱ[ℝ]Space,∀q:Plane,G (i q)=J (B q))
 (s e:C(Q.region,Space))(h:FeasiblePath Q s e):
 FeasiblePath P ((⟨J,J.continuous⟩:C(Space,Space)).comp (s.comp A))
 ((⟨J,J.continuous⟩:C(Space,Space)).comp (e.comp A)):=by
 letI:CompactSpace P.region:=P.disk.some.symm.compactSpace
 letI:CompactSpace Q.region:=Q.disk.some.symm.compactSpace
 obtain ⟨F,z,one,pat,track⟩:=h
 let H:C(Space,Space):=⟨J,J.continuous⟩
 refine ⟨H.comp (changeFloor A F),fun p=>congrArg J (z (A p)),fun p=>congrArg J (one (A p)),?_,?_⟩
 · intro t
   apply transform_pattern i J (fun q=>F (t,q)) _ mask _ charts (pat t)
   intro q p hp
   have eq:A p=q:=Subtype.ext (i.injective ((raw p).trans hp))
   change J (F (t,A p))=J (F (t,q));rw [eq]
 · exact track_coords J _ _ (track_floor A track)
end A3Fold.Tetra

-- A3SimilarityVessel
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set Topology
noncomputable def imageV (F:Space≃ᵃ[ℝ]Space)(B:Finset Space):Finset Space:=B.map F.toEquiv.toEmbedding
theorem image_solid (F:Space≃ᵃ[ℝ]Space)(V:Vessel):solid (imageV F V.vertices)=F '' solid V.vertices:=by
 change convexHull ℝ _=F.toAffineMap '' convexHull ℝ _
 rw [F.toAffineMap.image_convexHull];simp [imageV]
theorem image_lid_base (e:Plane≃ᵃ[ℝ]Plane)(F:Space≃ᵃ[ℝ]Space)(V:Vessel)
 (flatEq:∀x,F (flat x)=flat (e x)):
 flat ⁻¹' solid (imageV F V.vertices)=e '' (flat ⁻¹' solid V.vertices):=by
 rw [image_solid];ext p;constructor
 · rintro ⟨z,hz,he⟩;refine ⟨e.symm p,?_,e.apply_symm_apply p⟩
   have h:F (flat (e.symm p))=F z:=by rw [flatEq,e.apply_symm_apply,he]
   change flat (e.symm p)∈solid V.vertices
   rw [F.injective h];exact hz
 · rintro ⟨q,hq,rfl⟩;exact ⟨flat q,hq,flatEq q⟩
noncomputable def imageVessel (e:Plane≃ᵃ[ℝ]Plane)(F:Space≃ᵃ[ℝ]Space)(V:Vessel)
 (flatEq:∀x,F (flat x)=flat (e x))(below:∀x:Space,x 2≤0→F x 2≤0):Vessel where
 vertices:=imageV F V.vertices
 hasInterior:=by
   rw [image_solid];let h:=F.toContinuousAffineEquiv.toHomeomorph
   change (interior (h '' solid V.vertices)).Nonempty;rw [←h.image_interior];exact V.hasInterior.image h
 belowLid:=by intro p hp;rw [image_solid] at hp;obtain ⟨x,hx,rfl⟩:=hp;exact below x (V.belowLid x hx)
 lidHasArea:=by
   rw [image_lid_base e F V flatEq];let h:=e.toContinuousAffineEquiv.toHomeomorph
   change (interior (h '' (flat ⁻¹' solid V.vertices))).Nonempty
   rw [←h.image_interior];exact V.lidHasArea.image h
theorem image_shell (e:Plane≃ᵃ[ℝ]Plane)(F:Space≃ᵃ[ℝ]Space)(V:Vessel)
 (flatEq:∀x,F (flat x)=flat (e x))(below:∀x:Space,x 2≤0→F x 2≤0)(plane:∀x:Space,F x 2=0↔x 2=0):
 (imageVessel e F V flatEq below).shell=F '' V.shell:=by
 let W:=imageVessel e F V flatEq below
 have sol:solid W.vertices=F '' solid V.vertices:=image_solid _ _
 have lid:W.lid=F '' V.lid:=by
   ext x;rw [Vessel.lid,sol];constructor
   · rintro ⟨⟨u,hu,rfl⟩,z⟩;exact ⟨u,⟨hu,(plane u).mp z⟩,rfl⟩
   · rintro ⟨u,⟨hu,z⟩,rfl⟩;exact ⟨mem_image_of_mem _ hu,(plane u).mpr z⟩
 change frontier (solid W.vertices) \ intrinsicInterior ℝ W.lid=_
 rw [sol,lid,F.intrinsicInterior_image]
 have fr:frontier (F '' solid V.vertices)=F '' frontier (solid V.vertices):=F.toContinuousAffineEquiv.toHomeomorph.image_frontier _ |>.symm
 rw [fr];exact (Set.image_diff F.injective ..).symm
end A3Fold.Tetra

-- A3ReferenceSuffices
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set
/-- It is enough to work in one reference net, no matter how small
an interior ball the registered nonconvex material actually contains. -/
theorem reference_suffices (S:Set Plane)(bound:Bornology.IsBounded S)
 (reference:∀Q:Blank,S⊆Q.region→∃(V:Vessel)(e:C(Q.region,Space)),FeasiblePath Q (flatStart Q) e ∧ range e=V.shell)
 (P:Blank):Nonempty (Wrapping P):=by
 obtain ⟨c,r,rp,inside⟩:=circle_scaled_in P S bound
 let i:=scaleShift r rp.ne' c;let J:=scaleShift r rp.ne' (flat c)
 let Q:=imageBlank i.symm P
 have mask:P.region=i '' Q.region:=by
   change P.region=i '' (i.symm '' P.region);rw [←Set.image_comp];simp
 let A:C(P.region,Q.region):=⟨fun p=>⟨i.symm p.val,mem_image_of_mem i.symm p.property⟩,by
   apply Continuous.subtype_mk;exact i.symm.toContinuousAffineEquiv.continuous.comp continuous_subtype_val⟩
 have coord(p:P.region):i (A p).val=p.val:=i.apply_symm_apply _
 have sur:Function.Surjective A:=by
   rintro ⟨x,p,mp,eq⟩;exact ⟨⟨p,mp⟩,Subtype.ext eq⟩
 have net:S⊆Q.region:=by
   intro x hx;refine ⟨i x,?_,i.symm_apply_apply _⟩
   rw [show i x=r • x+c from scaleShift_apply ..,add_comm];exact inside x hx
 obtain ⟨V,e,path,shell⟩:=reference Q net
 let H:=J.toContinuousAffineEquiv.toHomeomorph
 have pattern:=similar_charts i J c (flat c) r (scaleShift_apply r rp.ne' c) (scaleShift_apply r rp.ne' (flat c))
 have transformed:=lift_feasible i H A coord mask pattern (flatStart Q) e path
 let E:C(P.region,Space):=(⟨H,H.continuous⟩:C(Space,Space)).comp (e.comp A)
 have same:((⟨H,H.continuous⟩:C(Space,Space)).comp ((flatStart Q).comp A))=flatStart P:=by
   apply ContinuousMap.ext;intro p;change J (flat (A p).val)=flat p.val;rw [scale_flat,coord]
 rw [same] at transformed
 have fl:=scale_flat r rp.ne' c
 have low(x:Space)(hx:x 2≤0):J x 2≤0:=by change scaleShift r rp.ne' (flat c) x 2≤0;rw [scale_z];exact mul_nonpos_of_nonneg_of_nonpos rp.le hx
 have pl(x:Space):J x 2=0↔x 2=0:=by change scaleShift r rp.ne' (flat c) x 2=0↔_;rw [scale_z,mul_eq_zero];simp [rp.ne']
 apply assemble_feasible (imageVessel i J V fl low) E transformed
 rw [image_shell i J V fl low pl,←shell];ext x;constructor
 · rintro ⟨p,rfl⟩;exact ⟨e (A p),mem_range_self _,rfl⟩
 · rintro ⟨_,⟨q,rfl⟩,rfl⟩;obtain ⟨p,rfl⟩:=sur q;exact ⟨p,rfl⟩
end A3Fold.Tetra

-- A3UniversalTetra
namespace A3Fold.Tetra
open OMA.S_mo_395834 Set A3Fold.Cup.FlatEar
theorem last_pattern {P:Blank}{s e:C(P.region,Space)}(p:FeasiblePath P s e):HasCreasePattern P e:=by
  obtain ⟨F,z,one,pat,tr⟩:=p
  simpa only [one] using pat 1
theorem tetra_reference (P:Blank)(contains:net⊆P.region):
 ∃(V:Vessel)(e:C(P.region,Space)),FeasiblePath P (flatStart P) e ∧ range e=V.shell:=by
  obtain ⟨w,high,all⟩:=true_flat_capture P contains
  let f:=play w (ContinuousMap.id Plane)
  let s:=flatPacket (paper (P:=P) f)
  let r:=takeStep rightMove s
  let b:=takeStep leftMove (last r)
  let e: C(P.region,Space):=(⟨align 1,(align 1).continuous⟩:C(Space,Space)).comp (last b)
  have fpat:allCharts f:=(play_motion (P:=P) w _ charts_id).2
  have initialFold:FeasiblePath P (flatStart P) s:=flat_word w
  have pair:FeasiblePath P s (last b):=spatial_pair f fpat high
  have out:FeasiblePath P (last b) e:=align_path _ (last_pattern pair)
  refine ⟨tetraVessel,e,(initialFold.join pair).join out,?_⟩
  let coords:=fun p:P.region=>(f p.val 0,f p.val 1)
  have hit:=reach_shell (P:=P) coords all
  have eq:(e:P.region→Space)=launch∘coords:=by
    funext p
    have cp:(!₂[f p.val 0,f p.val 1]:Plane)=f p.val:=by ext i;fin_cases i <;> rfl
    change align 1 (hinge M leftTip (leftArc 1) (hinge L rightTip (rightArc 1) (flat (f p.val))))=
           align 1 (finish (flat (!₂[f p.val 0,f p.val 1])))
    rw [left_law.2.1,right_law.2.1,cp];rfl
  rw [eq];exact hit
/-- Actual positive-capacity feasibility for every registered polygonal blank.
There is no assertion of global maximization or bounded crease complexity. -/
theorem whole_H1 (P:Blank):Nonempty (Wrapping P):=reference_suffices net net_bounded tetra_reference P
end A3Fold.Tetra

theorem OMA.solution : OMA.R_mo_395834_R1.H1 := A3Fold.Tetra.whole_H1
