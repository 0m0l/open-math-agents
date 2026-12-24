import OMAReductions.R_mo_395834_R1_H3_R1
/-!
# Planar packet for an arbitrary polygonal disk
For Nandakumar R's paper folding question, registered by Vol Case.
The dissection, moving supporting-line folds, coherent layer separation,
and the inductive compression into a prescribed neighborhood are proved here.
The fold-and-roll principle is due to E. Demaine, S. Devadoss, J. Mitchell,
and J. O'Rourke, Continuous Foldability of Polygonal Paper (CCCG 2004).
-/
namespace Astra3.PaperGeometry
open OMA.S_mo_395834
section
namespace FlatEar.Support
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def excess (n:E) (b:ℝ) (x:E) : ℝ := max (⟪n,x⟫_ℝ-b) 0
noncomputable def fold (n:E) (b:ℝ) (x:E) : E := x-(2*excess n b x)•n
theorem fixed {n x:E}{b:ℝ}(stays:⟪n,x⟫_ℝ ≤ b):fold n b x=x:=by
 simp [fold,excess,max_eq_right (sub_nonpos.mpr stays)]
theorem coordinate {n:E}(unit:‖n‖=1)(x:E)(a:ℝ):
 ‖x-a•n‖^2=‖x‖^2-2*a*⟪n,x⟫_ℝ+a^2:=by
 rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x n,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
 ring
theorem drop {n:E}(unit:‖n‖=1)(x c:E)(b:ℝ)(outside:b < ⟪n,x⟫_ℝ):
 ‖x-c‖^2-‖fold n b x-c‖^2=4*(⟪n,x⟫_ℝ-b)*(b-⟪n,c⟫_ℝ):=by
 have form : fold n b x-c = (x-c)-(2*(⟪n,x⟫_ℝ-b))•n:=by
   rw [fold,excess,max_eq_left (sub_nonneg.mpr outside.le)];abel
 rw [form,coordinate unit,inner_sub_right];ring
theorem protected_distance {n:E}(unit:‖n‖=1)(x c:E)(b:ℝ)(side:⟪n,c⟫_ℝ ≤ b):
 dist (fold n b x) c ≤ dist x c:=by
 by_cases front:⟪n,x⟫_ℝ ≤ b
 · rw [fixed front]
 · have out:=lt_of_not_ge front
   have e:=drop unit x c b out
   have p:=mul_nonneg (sub_nonneg.mpr out.le) (sub_nonneg.mpr side)
   rw [dist_eq_norm,dist_eq_norm]
   nlinarith [norm_nonneg (x-c),norm_nonneg (fold n b x-c)]
theorem strict_drop {n:E}(unit:‖n‖=1)(x c:E)(b:ℝ)(side:⟪n,c⟫_ℝ < b)(outside:b<⟪n,x⟫_ℝ):
 ‖fold n b x-c‖^2<‖x-c‖^2:=by
 have e:=drop unit x c b outside
 have p:=mul_pos (sub_pos.mpr outside) (sub_pos.mpr side);linarith
end FlatEar.Support
end

section
namespace FlatEar.Sweep
/-- Uniform orbit entrance from an energy gap outside a forward-invariant safe band. -/
theorem enter {E:ℕ→ℝ}{safe:ℕ→Prop}{dip:ℝ}(p:0<dip)
 (floor:∀ k,0 ≤ E k)(forward:∀ k,safe k→safe (k+1))
 (cost:∀ k,¬safe k→E (k+1) ≤ E k-dip)
 (N:ℕ)(budget:E 0 < (N:ℝ)*dip) : safe N:=by
 by_contra hn
 have prior:∀ k,k ≤ N→¬safe k:=by
  intro k hk good
  have prop:∀ j,safe (k+j):=by intro j;induction j with
                                  | zero=> simpa using good
                                  | succ j ih=> exact forward _ ih
  exact hn (by simpa [Nat.add_sub_of_le hk] using prop (N-k))
 have bound:∀ k,k ≤ N→E k ≤ E 0-(k:ℝ)*dip:=by
  intro k;induction k with
  | zero=>simp
  | succ k ih=>
    intro h;have old:=ih (Nat.le_of_succ_le h)
    have drop:=cost k (prior k (Nat.le_of_succ_le h))
    push_cast;linarith
 linarith [bound N (le_refl _),floor N]
end FlatEar.Sweep
end

section
namespace FlatEar.Sweep
open Set
/-- Uniform number of fold sweeps to enter an invariant open finishing region. -/
theorem uniform_entry {X:Type*} [TopologicalSpace X] {K W:Set X} (ck:IsCompact K)
 (op:IsOpen W) (G:X→X) (gc:Continuous G) (inK:MapsTo G K K)(inW:MapsTo G W W)
 (energy:X→ℝ)(ce:Continuous energy)(nonneg:∀ x ∈ K,0 ≤ energy x)
 (drop:∀ x∈K,x∉W→energy (G x)<energy x):
 ∃ N:ℕ,∀ x∈K, G^[N] x∈W:=by
 classical
 by_cases hk:K.Nonempty
 · obtain ⟨b,hb,highest⟩:=ck.exists_isMaxOn hk ce.continuousOn
   let D:= K \ W
   by_cases hd:D.Nonempty
   · have cd:IsCompact D:=ck.inter_right op.isClosed_compl
     obtain ⟨c,hc,small⟩:=cd.exists_isMinOn hd (ce.sub (ce.comp gc)).continuousOn
     have pos:0<energy c-energy (G c):=sub_pos.mpr (drop c hc.1 hc.2)
     obtain ⟨N,hN⟩:=exists_nat_gt (energy b/(energy c-energy (G c)))
     refine ⟨N,?_⟩;intro x hx
     have allK(j:ℕ):G^[j] x∈K:=inK.iterate j hx
     apply enter (safe:=fun k=>G^[k] x∈W) (N:=N) (E:=fun k=>energy (G^[k] x)) (dip:=energy c-energy (G c)) pos
       (fun k=>nonneg _ (allK k))
     · intro j good;rw [Function.iterate_succ_apply'];exact inW good
     · intro j miss;have low:energy c-energy (G c)≤ energy (G^[j] x)-energy (G (G^[j] x)):=
          (isMinOn_iff.mp small) _ ⟨allK j,miss⟩
       rw [Function.iterate_succ_apply'];linarith
     · simp only [Function.iterate_zero, id_eq]
       exact (isMaxOn_iff.mp highest _ hx).trans_lt ((div_lt_iff₀ pos).mp hN)
   · refine ⟨0,fun x hx=>?_⟩
     by_contra miss;exact hd ⟨x,hx,miss⟩
 · exact ⟨0,fun x hx=>(hk ⟨x,hx⟩).elim⟩
end FlatEar.Sweep
end

section
namespace FlatEar.Support
open scoped InnerProductSpace
open Set
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Wall (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  normal : E
  unit : ‖normal‖ = 1
  offset : ℝ
def contains (w:Wall E) (x:E) : Prop := ⟪w.normal,x⟫_ℝ ≤ w.offset
def strictSide (w:Wall E) (x:E) : Prop := ⟪w.normal,x⟫_ℝ < w.offset
noncomputable def sweep : List (Wall E) → E → E
| [],x => x
| w::ws,x => sweep ws (fold w.normal w.offset x)
theorem sweep_dist (ws:List (Wall E)) (x c:E)(hc:∀ w∈ws, contains w c):
 dist (sweep ws x) c ≤ dist x c:=by
 induction ws generalizing x with
 | nil => exact le_rfl
 | cons w ws ih =>
   exact (ih _ (fun u hu=>hc u (List.mem_cons_of_mem _ hu))).trans
     (protected_distance w.unit x c w.offset (hc w List.mem_cons_self))
theorem sweep_lt (ws:List (Wall E)) (x c:E)(hc:∀ w∈ws,strictSide w c)
 (miss:∃ w∈ws,¬ contains w x):dist (sweep ws x) c < dist x c:=by
 induction ws generalizing x with
 | nil => simpa using miss
 | cons w ws ih =>
   have rest:∀ u∈ws,strictSide u c:=fun u hu=>hc u (List.mem_cons_of_mem _ hu)
   by_cases good: contains w x
   · obtain ⟨u,hu,fail⟩:=miss
     have mem:u∈ws:=by
       rcases List.mem_cons.mp hu with head|tail
       · subst u;exact (fail good).elim
       · exact tail
     simpa only [sweep,fixed good] using ih x rest ⟨u,mem,fail⟩
   · have h:=strict_drop w.unit x c w.offset (hc w List.mem_cons_self) (lt_of_not_ge good)
     have step:dist (fold w.normal w.offset x) c < dist x c:=by
       rw [dist_eq_norm,dist_eq_norm]
       nlinarith [norm_nonneg (x-c),norm_nonneg (fold w.normal w.offset x-c)]
     exact (sweep_dist ws _ c (fun u hu=>(rest u hu).le)).trans_lt step
theorem sweep_cont (ws:List (Wall E)):Continuous (sweep ws):=by
 induction ws with
 | nil => exact continuous_id
 | cons w ws ih =>
   apply ih.comp
   unfold fold excess
   fun_prop
/-- Uniform entry in any open forward-invariant neighborhood of the protected polygon,
on a compact invariant workspace. No uniformity in the number of walls is assumed. -/
theorem enter_polygon_tube (ws:List (Wall E))(o:E)(ho:∀ w∈ws,strictSide w o)
 {K U:Set E}(kc:IsCompact K)(uo:IsOpen U)(ku:MapsTo (sweep ws) K K)
 (uu:MapsTo (sweep ws) U U)(near:∀ x∈K,(∀ w∈ws,contains w x)→x∈U):
 ∃ N:ℕ,∀x∈K,(sweep ws)^[N] x∈U:=by
 classical
 apply FlatEar.Sweep.uniform_entry kc uo _ (sweep_cont ws) ku uu (fun x=>dist x o)
       (continuous_id.dist continuous_const) (fun _ _=>dist_nonneg)
 intro x hx bad
 apply sweep_lt ws x o ho
 by_contra! h
 exact bad (near x hx h)
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem wall_lands (w:Wall E)(x:E):contains w (fold w.normal w.offset x):=by
 by_cases h:contains w x
 · rwa [fixed h]
 · unfold contains at *
   have u:⟪w.normal,w.normal⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,w.unit];norm_num
   rw [fold,excess,max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))),inner_sub_right,
     real_inner_smul_right,u,mul_one];linarith
theorem sweep_fixed (ws:List (Wall E))(x:E)(h:∀w∈ws,contains w x):sweep ws x=x:=by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
   simp only [sweep,fixed (h w List.mem_cons_self)]
   exact ih (fun u hu=>h _ (List.mem_cons_of_mem _ hu))
/-- Within a ball protected by all walls, with at most one wall active,
one sweep lands exactly. Repetitions and arbitrary wall order are allowed. -/
theorem one_active (ws:List (Wall E))(w:Wall E)(c:E){r:ℝ}
 (cw:contains w c)(safe:∀u∈ws,u≠w→∀y,dist y c<r→contains u y)
 (x:E)(near:dist x c<r):∀u∈ws,contains u (sweep ws x):=by
 classical
 induction ws generalizing x with
 | nil => simp
 | cons v vs ih =>
   by_cases same:v=w
   · subst v
     have ynear:dist (fold w.normal w.offset x) c<r:=
       (protected_distance w.unit x c w.offset cw).trans_lt near
     have ok:∀u∈w::vs,contains u (fold w.normal w.offset x):=by
       intro u hu;by_cases eq:u=w
       · subst u;exact wall_lands w x
       · exact safe u hu eq _ ynear
     simp only [sweep,sweep_fixed vs _ (fun u hu=>ok _ (List.mem_cons_of_mem _ hu))]
     exact ok
   · have good:=safe v List.mem_cons_self same x near
     simp only [sweep,fixed good]
     intro u hu
     rcases List.mem_cons.mp hu with head|tail
     · subst u
       have cv:∀y∈vs,contains y c:=by
         intro y hy;by_cases eq:y=w
         · subst y;exact cw
         · exact safe _ (List.mem_cons_of_mem _ hy) eq _ (by rw [dist_self];exact (dist_nonneg.trans_lt near))
       exact safe v List.mem_cons_self same _ ((sweep_dist vs _ c cv).trans_lt near)
     · exact ih (fun u hu=>safe u (List.mem_cons_of_mem _ hu)) x near u tail
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def core (ws:List (Wall E)):Set E:={x|∀ w∈ws,contains w x}
def patch (ws:List (Wall E)) (N:ℕ):Set E:={x | ∃ c∈core ws, ∃ r:ℝ, dist x c<r ∧
  ∀ y,dist y c<r→(sweep ws)^[N] y∈core ws}
theorem patch_open (ws:List (Wall E))(N:ℕ):IsOpen (patch ws N):=by
 rw [Metric.isOpen_iff]
 rintro x ⟨c,hc,r,hx,land⟩
 refine ⟨r-dist x c,sub_pos.mpr hx,?_⟩
 intro y hy;exact ⟨c,hc,r,(dist_triangle y x c).trans_lt (by linarith [Metric.mem_ball.mp hy]),land⟩
theorem patch_forward (ws:List (Wall E))(N:ℕ):MapsTo (sweep ws) (patch ws N) (patch ws N):=by
 rintro x ⟨c,hc,r,hx,land⟩
 exact ⟨c,hc,r,(sweep_dist _ _ _ hc).trans_lt hx,land⟩
theorem core_fixed (ws:List (Wall E)) (N:ℕ){x:E}(hx:x∈core ws):(sweep ws)^[N] x=x:=
 (Function.IsFixedPt.iterate (sweep_fixed _ _ hx) N)
theorem patch_mono (ws:List (Wall E)):Monotone (patch ws):=by
 intro j k jk x
 rintro ⟨c,hc,r,hx,h⟩
 obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le jk
 refine ⟨c,hc,r,hx,?_⟩;intro y hy
 rw [Nat.add_comm,Function.iterate_add_apply,core_fixed _ _ (h _ hy)];exact h _ hy
theorem core_closed (ws:List (Wall E)):IsClosed (core ws):=by
 have eq:core ws=⋂ w∈ws,{x:E | ⟪w.normal,x⟫_ℝ≤w.offset}:=by ext;simp [core,contains]
 rw [eq];exact isClosed_iInter (fun w=>isClosed_iInter (fun _=>isClosed_le (continuous_const.inner continuous_id) continuous_const))
/-- Global generation of an exact finite folding retraction. The local
input needs a uniform count only on each protected ball, not across vertices. -/
theorem capture (ws:List (Wall E))(o:E)(ho:∀w∈ws,strictSide w o)
 {K:Set E}(kc:IsCompact K)(ku:MapsTo (sweep ws) K K)
 (localExit:∀ x∈K,x∈core ws→∃ n:ℕ,x∈patch ws n):
 ∃ n:ℕ,∀ x∈K,(sweep ws)^[n] x∈core ws:=by
 obtain ⟨N,hN⟩:∃N,K ∩ core ws ⊆ patch ws N:=
   (kc.inter_right (core_closed ws)).elim_directed_cover _ (patch_open ws)
   (fun x hx=>mem_iUnion.mpr (localExit x hx.1 hx.2)) (fun i j=>⟨max i j,
     patch_mono ws (le_max_left _ _),patch_mono ws (le_max_right _ _)⟩)
 obtain ⟨m,hm⟩:=enter_polygon_tube ws o ho kc (patch_open ws N) ku (patch_forward ws N)
   (fun x hx h=>hN ⟨hx,h⟩)
 refine ⟨N+m,?_⟩;intro x hx
 obtain ⟨_,_,_,near,land⟩:=hm x hx
 rw [Function.iterate_add_apply];exact land _ near
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem strict_region_open (ws:List (Wall E))(v:Wall E):
 IsOpen {x:E | ∀ w∈ws,w≠v→strictSide w x}:=by
 induction ws with
 | nil => simp
 | cons w ws ih =>
   by_cases eq:w=v
   · subst w;simpa using ih
   · have hr:IsOpen {x:E|strictSide w x}:=
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
     convert hr.inter ih using 1
     ext x;simp [eq]
theorem one_patch {ws:List (Wall E)} {c:E} (hc:c∈core ws) (v:Wall E)
 (cv:contains v c)(only:∀w∈ws,w≠v→strictSide w c):c∈patch ws 1:=by
 obtain ⟨r,rp,fit⟩:=Metric.isOpen_iff.mp (strict_region_open ws v) c only
 refine ⟨c,hc,r,by simpa using rp,?_⟩
 intro y hy
 simpa [core] using one_active ws v c cv (fun w hw ne z hz=>(fit hz w hw ne).le) y hy
theorem homogeneous {n:E}(x:E){a:ℝ}(ha:0≤a):fold n 0 (a•x)=a•fold n 0 x:=by
 unfold fold excess
 simp only [real_inner_smul_right,sub_zero,smul_sub,smul_smul]
 have e:max (a*⟪n,x⟫_ℝ) 0=a*max (⟪n,x⟫_ℝ) 0:=by
   rw [mul_max_of_nonneg _ _ ha,mul_zero]
 rw [e];congr 2;ring
theorem rim_norm (w:Wall E)(x:E)(center:w.offset=0):
 ‖fold w.normal w.offset x‖=‖x‖:=by
 by_cases stays:contains w x
 · rw [fixed stays]
 · have h:=drop w.unit x (0:E) w.offset (lt_of_not_ge stays)
   simp [center] at h ⊢
   nlinarith [norm_nonneg (fold w.normal 0 x),norm_nonneg x]
theorem sweep_norm (ws:List (Wall E))(zero:∀w∈ws,w.offset=0)(x:E):
 ‖sweep ws x‖=‖x‖:=by
 induction ws generalizing x with
 | nil => rfl
 | cons w ws ih =>
   change ‖sweep ws _‖=_
   rw [ih (fun u hu=>zero _ (List.mem_cons_of_mem _ hu)),rim_norm w x (zero _ List.mem_cons_self)]
theorem sweep_homog (ws:List (Wall E))(zero:∀w∈ws,w.offset=0)(x:E){a:ℝ}(ha:0≤a):
 sweep ws (a•x)=a•sweep ws x:=by
 induction ws generalizing x with
 | nil => rfl
 | cons w ws ih =>
   simp only [sweep,zero _ List.mem_cons_self,homogeneous _ ha,
     ih (fun u hu=>zero _ (List.mem_cons_of_mem _ hu)) _]
theorem iter_homog (k:ℕ)(ws:List (Wall E))(zero:∀w∈ws,w.offset=0)(x:E){a:ℝ}(ha:0≤a):
 (sweep ws)^[k] (a•x)=a•(sweep ws)^[k] x:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,sweep_homog _ zero _ ha]
/-- Exact, angular-coordinate-free, dimension-independent cone landing. The
one-active-wall hypothesis applies only to protected unit directions, not to
the initial point; for a genuine planar wedge the two boundary lines only meet at zero. -/
theorem cone_capture [ProperSpace E] (ws:List (Wall E))(o:E)(ho:∀w∈ws,strictSide w o)
 (zero:∀w∈ws,w.offset=0)
 (rank:∀c:E,‖c‖=1→c∈core ws→∃v:Wall E,contains v c ∧ ∀w∈ws,w≠v→strictSide w c):
 ∃ N:ℕ,∀x:E,(sweep ws)^[N] x∈core ws:=by
 let K:=Metric.sphere (0:E) 1
 have mem(c:E):c∈K ↔ ‖c‖=1:=by simp [K,Metric.mem_sphere]
 obtain ⟨N,hn⟩:=capture ws o ho (isCompact_sphere (0:E) 1)
    (fun c hc=>(mem _).mpr ((sweep_norm _ zero _).trans ((mem c).mp hc)))
    (fun c hc cc=> by
       obtain ⟨v,cv,only⟩:=rank c ((mem c).mp hc) cc
       exact ⟨1,one_patch cc v cv only⟩)
 refine ⟨N,?_⟩;intro x
 by_cases empty:x=0
 · subst x
   have good:(0:E)∈core ws:=fun w hw=>by simp [contains,zero w hw]
   rw [core_fixed _ _ good];exact good
 · let a:=‖x‖⁻¹
   have pos:0<a:=inv_pos.mpr (norm_pos_iff.mpr empty)
   have result:=hn (a•x) ((mem _).mpr (norm_smul_inv_norm empty))
   rw [iter_homog _ _ zero _ pos.le] at result
   intro w hw;have h:=result w hw
   unfold contains at *
   rw [real_inner_smul_right,zero w hw] at h
   rw [zero w hw];exact nonpos_of_mul_nonpos_right h pos
end FlatEar.Support
end

section
namespace FlatEar.Support
open scoped InnerProductSpace
abbrev P2:=EuclideanSpace ℝ (Fin 2)
theorem dot2 (x y:P2):⟪x,y⟫_ℝ=x 0*y 0+x 1*y 1:=by
 simp [PiLp.inner_apply,Fin.sum_univ_two,real_inner_eq_re_inner,mul_comm]
theorem unit_coords (x:P2)(h:‖x‖=1):(x 0)^2+(x 1)^2=1:=by
 have u:=real_inner_self_eq_norm_sq x
 rw [dot2,h] at u;nlinarith
theorem orth_unique {x u v:P2}(xn:‖x‖=1)(un:‖u‖=1)(vn:‖v‖=1)
 (ux:⟪u,x⟫_ℝ=0)(vx:⟪v,x⟫_ℝ=0):u=v ∨ u=-v:=by
 have xx:=unit_coords x xn
 have uu:=unit_coords u un
 have vv:=unit_coords v vn
 rw [dot2] at ux vx
 let d:=u 0*v 1-u 1*v 0
 have x0:x 0*d=0:=by dsimp [d];linear_combination (v 1)*ux-(u 1)*vx
 have x1:x 1*d=0:=by dsimp [d];linear_combination -(v 0)*ux+(u 0)*vx
 have dz:d=0:=by linear_combination (x 0)*x0+(x 1)*x1-d*xx
 have cs:(u 0*v 0+u 1*v 1)^2=1:=by
   dsimp [d] at dz
   calc
    _=((u 0)^2+(u 1)^2)*((v 0)^2+(v 1)^2)-(u 0*v 1-u 1*v 0)^2:=by ring
    _=1:=by rw [uu,vv,dz];norm_num
 have alt:⟪u,v⟫_ℝ=1 ∨ ⟪u,v⟫_ℝ= -1:=by
   rw [dot2];rcases le_total 0 (u 0*v 0+u 1*v 1) with hi|lo
   · left;nlinarith
   · right;nlinarith
 rcases alt with same|opp
 · left;apply sub_eq_zero.mp;apply norm_eq_zero.mp
   have e:=norm_sub_sq_real u v;rw [un,vn,same] at e;nlinarith
 · right;apply eq_neg_of_add_eq_zero_left;apply norm_eq_zero.mp
   have e:=norm_add_sq_real u v;rw [un,vn,opp] at e;nlinarith
theorem same_wall {u v:Wall P2}(h:u.normal=v.normal)(b:u.offset=v.offset):u=v:=by
 cases u;cases v;congr
theorem plane_cone_capture (ws:List (Wall P2))(o:P2)(ho:∀w∈ws,strictSide w o)
 (zero:∀w∈ws,w.offset=0):∃N:ℕ,∀x:P2,(sweep ws)^[N] x∈core ws:=by
 classical
 cases ws with
 | nil => exact ⟨0,fun _ w hw=>(List.not_mem_nil hw).elim⟩
 | cons z zs =>
   apply cone_capture _ o ho zero
   intro c cn cc
   by_cases active:∃v∈z::zs,¬strictSide v c
   · obtain ⟨v,hv,edge⟩:=active
     have veq:⟪v.normal,c⟫_ℝ=0:=by
       have hc:=cc v hv
       unfold contains strictSide at *;rw [zero v hv] at hc edge;exact le_antisymm hc (le_of_not_gt edge)
     refine ⟨v,cc _ hv,?_⟩;intro w hw ne
     by_contra miss
     have weq:⟪w.normal,c⟫_ℝ=0:=by
       have hc:=cc w hw
       unfold contains strictSide at *;rw [zero w hw] at hc miss;exact le_antisymm hc (le_of_not_gt miss)
     rcases orth_unique cn w.unit v.unit weq veq with sign|sign
     · exact ne (same_wall sign ((zero _ hw).trans (zero _ hv).symm))
     · have wa:=ho w hw;have va:=ho v hv
       unfold strictSide at wa va;rw [zero w hw,sign,inner_neg_left] at wa;rw [zero v hv] at va
       linarith
   · exact ⟨z,cc _ List.mem_cons_self,fun w hw _=>Classical.byContradiction (fun h=>active ⟨w,hw,h⟩)⟩
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support
open scoped InnerProductSpace
abbrev Form:=P2×ℝ
noncomputable def ev (a:Form)(x:P2):ℝ:=⟪a.1,x⟫_ℝ+a.2
@[simp] theorem ev_zero (x:P2):ev 0 x=0:=by simp [ev]
@[simp] theorem ev_one (x:P2):ev (0,1) x=1:=by simp [ev]
theorem ev_sub (a b:Form)(x:P2):ev (a-b) x=ev a x-ev b x:=by simp [ev,inner_sub_left];ring
theorem ev_smul (v:ℝ)(a:Form)(x:P2):ev (v•a) x=v*ev a x:=by simp [ev,real_inner_smul_left];ring
noncomputable def L (F:Finset (Form×ℝ)):Finset Form:=by
 classical
 exact insert 0 ((F.filter (fun z=>0<z.2)).image (fun z=>z.2⁻¹•z.1))
noncomputable def U (F:Finset (Form×ℝ)):Finset Form:=by
 classical
 exact insert (0,1) ((F.filter (fun z=>z.2<0)).image (fun z=>z.2⁻¹•z.1))
noncomputable def cut (F:Finset (Form×ℝ)):Finset Form:=by
 classical
 exact ((F.filter (fun z=>z.2=0)).image Prod.fst)∪(((L F).product (U F)).image (fun p=>p.1-p.2))
def locus (A:Finset Form):Set P2:={x|∀a∈A,ev a x≤0}
theorem at_lower (F:Finset (Form×ℝ))(x:P2)(t:ℝ):
 (∀l∈L F,ev l x≤t) ↔ 0≤t ∧ ∀a c,(a,c)∈F → 0<c → ev a x≤c*t:=by
 classical
 simp only [L,Finset.forall_mem_insert,ev_zero,Finset.forall_mem_image,Finset.mem_filter,ev_smul]
 constructor
 · rintro ⟨tp,bd⟩;refine ⟨tp,?_⟩;intro a c ac cp
   have h:=@bd (a,c) ⟨ac,cp⟩;change c⁻¹*ev a x≤t at h
   calc ev a x=c*(c⁻¹*ev a x):=by field_simp [cp.ne']
        _≤c*t:=mul_le_mul_of_nonneg_left h cp.le
 · rintro ⟨tp,bd⟩;refine ⟨tp,?_⟩;rintro ⟨a,c⟩ ac
   change c⁻¹*ev a x≤t;rw [←div_eq_inv_mul];exact (div_le_iff₀ ac.2).2 (by simpa only [mul_comm t c] using bd a c ac.1 ac.2)
theorem at_upper (F:Finset (Form×ℝ))(x:P2)(t:ℝ):
 (∀u∈U F,t≤ev u x) ↔ t≤1 ∧ ∀a c,(a,c)∈F → c<0 → ev a x≤c*t:=by
 classical
 simp only [U,Finset.forall_mem_insert,ev_one,Finset.forall_mem_image,Finset.mem_filter,ev_smul]
 constructor
 · rintro ⟨tp,bd⟩;refine ⟨tp,?_⟩;intro a c ac cn
   have h:=@bd (a,c) ⟨ac,cn⟩;change t≤c⁻¹*ev a x at h
   calc ev a x=c*(c⁻¹*ev a x):=by field_simp [cn.ne]
        _≤c*t:=mul_le_mul_of_nonpos_left h cn.le
 · rintro ⟨tp,bd⟩;refine ⟨tp,?_⟩;rintro ⟨a,c⟩ ac
   change t≤c⁻¹*ev a x;rw [←div_eq_inv_mul];exact (le_div_iff_of_neg ac.2).2 (by simpa only [mul_comm t c] using bd a c ac.1 ac.2)
theorem cut_iff (F:Finset (Form×ℝ))(x:P2):x∈locus (cut F) ↔ ∃t∈Icc (0:ℝ) 1,∀z∈F,ev z.1 x≤z.2*t:=by
 classical
 have low:(L F).Nonempty:=⟨0,by simp [L]⟩
 simp only [locus,mem_setOf_eq,cut,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_filter,Finset.mem_product,ev_sub,sub_nonpos]
 constructor
 · rintro ⟨zero,comp⟩
   let t:ℝ:=(L F).sup' low (fun a=>ev a x)
   have lo:∀l∈L F,ev l x≤t:=fun l z=>Finset.le_sup' (fun a=>ev a x) z
   have hi:∀u∈U F,t≤ev u x:=fun u z=>Finset.sup'_le low _ (fun l hl=>@comp (l,u) (Finset.mem_product.mpr ⟨hl,z⟩))
   obtain ⟨tp,pos⟩:=(at_lower F x t).mp lo;obtain ⟨tu,neg⟩:=(at_upper F x t).mp hi
   refine ⟨t,⟨tp,tu⟩,?_⟩;intro ⟨a,c⟩ ac;rcases lt_trichotomy c 0 with cn|cz|cp
   · exact neg _ _ ac cn
   · subst c;simpa using @zero (a,0) ⟨ac,rfl⟩
   · exact pos _ _ ac cp
 · rintro ⟨t,⟨tp,tu⟩,fit⟩
   have lo:∀l∈L F,ev l x≤t:=(at_lower F x t).mpr ⟨tp,fun a c ac _=>fit (a,c) ac⟩
   have hi:∀u∈U F,t≤ev u x:=(at_upper F x t).mpr ⟨tu,fun a c ac _=>fit (a,c) ac⟩
   refine ⟨?_,fun {lu} p=>(lo lu.1 (Finset.mem_product.mp p).1).trans (hi lu.2 (Finset.mem_product.mp p).2)⟩
   rintro ⟨a,c⟩ ⟨ac,cz⟩;change c=0 at cz;subst c;simpa using fit (a,0) ac
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support Metric
open scoped InnerProductSpace
noncomputable def perspective (A:Finset Form)(p:P2):Finset (Form×ℝ):=by
 classical
 exact A.image (fun w:Form=> ((w.1,-⟪w.1,p⟫_ℝ),-ev w p))
theorem perspective_iff (A:Finset Form)(p x:P2)(t:ℝ):
 (∀z∈perspective A p,ev z.1 x≤z.2*t) ↔ ∀w∈A,⟪w.1,x-p⟫_ℝ≤ -ev w p*t:=by
 classical
 constructor
 · intro h w hw;have b:=h (((w.1,-⟪w.1,p⟫_ℝ),-ev w p)) (Finset.mem_image_of_mem _ hw)
   rw [inner_sub_right];change ⟪w.1,x⟫_ℝ + -⟪w.1,p⟫_ℝ≤ -ev w p*t at b;exact b
 · intro h z hz;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
   have b:=h w hw;rw [inner_sub_right] at b;exact b
theorem recession_zero (A:Finset Form)(b:P2)(hb:b∈locus A)(cp:IsCompact (locus A))
 (d:P2)(neg:∀w∈A,⟪w.1,d⟫_ℝ≤0):d=0:=by
 by_contra ng
 have dp:0<‖d‖:=norm_pos_iff.mpr ng
 obtain ⟨R,rp,cover⟩:=cp.isBounded.subset_closedBall_lt 0 b
 let k:ℝ:=(R+1)/‖d‖
 have kp:0<k:=div_pos (by linarith) dp
 have inside:b+k•d∈locus A:=by
   intro w h;have old:=hb w h
   change ⟪w.1,b+k•d⟫_ℝ+w.2≤0
   rw [inner_add_right,real_inner_smul_right]
   change ⟪w.1,b⟫_ℝ+w.2≤0 at old
   linarith [mul_nonpos_of_nonneg_of_nonpos kp.le (neg _ h)]
 have size:=cover inside
 change dist (b+k•d) b≤R at size
 rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg kp.le,show k*‖d‖=R+1 from div_mul_cancel₀ _ dp.ne'] at size
 linarith
theorem grow_hull (A:Finset Form)(p:P2)(ne:(locus A).Nonempty)(cp:IsCompact (locus A)):
 locus (cut (perspective A p))=convexJoin ℝ {p} (locus A):=by
 ext x;rw [cut_iff,mem_convexJoin]
 constructor
 · rintro ⟨t,⟨tl,tu⟩,ht⟩;have q:=(perspective_iff A p x t).mp ht
   rcases eq_or_lt_of_le tl with tz|tp
   · obtain ⟨b,hb⟩:=ne;have eq:x-p=0:=recession_zero A b hb cp (x-p) (fun w hw=>by simpa only [←tz,mul_zero] using q w hw)
     rw [sub_eq_zero.mp eq];exact ⟨p,rfl,b,hb,left_mem_segment ℝ p b⟩
   · let y:=p+t⁻¹•(x-p)
     have hy:y∈locus A:=by
       intro w hw;change ⟪w.1,p+t⁻¹•(x-p)⟫_ℝ+w.2≤0
       rw [inner_add_right,real_inner_smul_right]
       have up:=q w hw
       have b:t⁻¹*⟪w.1,x-p⟫_ℝ≤ -ev w p:=by rw [←div_eq_inv_mul];exact (div_le_iff₀ tp).2 up
       unfold ev at b;linarith
     refine ⟨p,rfl,y,hy,?_⟩;rw [segment_eq_image'];refine ⟨t,⟨tl,tu⟩,?_⟩
     change p+t•((p+t⁻¹•(x-p))-p)=x
     rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ tp.ne',one_smul];abel
 · rintro ⟨_,rfl,y,hy,seg⟩
   rw [segment_eq_image'] at seg;obtain ⟨t,ht,rfl⟩:=seg
   refine ⟨t,ht,(perspective_iff _ _ _ _).mpr ?_⟩;intro w hw
   have h:=hy w hw
   change ⟪w.1,y⟫_ℝ+w.2≤0 at h
   rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_right]
   unfold ev;nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 h]
end FlatEar.PolyDescription
end

section
namespace FlatEar.Kite
/-- Triangle with base [−1,1] at y=0 and opposite vertex (c,h).
The three half-plane inequalities do not require divisions. -/
def cap (c h x y:ℝ):Prop:=0≤y ∧ |h*x-c*y|≤h-y
def diamond (a x y:ℝ):Prop:=a*|x|+|y|≤a
theorem small {c h a x y:ℝ}(hp:0<h)(ap:0<a)(fit:a*(1+|c|)≤h)
 (py:0≤y)(inside:diamond a x y):cap c h x y:=by
 have qi:a*|x|+y≤a:=by simpa [diamond,abs_of_nonneg py] using inside
 have est:|h*x-c*y|≤h*|x|+|c| *y:=by
   simpa [abs_mul,abs_of_nonneg hp.le,abs_of_nonneg py] using abs_sub (h*x) (c*y)
 refine ⟨py,est.trans ?_⟩
 apply le_of_mul_le_mul_left _ ap
 have qh:=mul_le_mul_of_nonneg_left qi hp.le
 have fy:=mul_le_mul_of_nonneg_right fit py
 nlinarith
theorem common_kite (c d h k:ℝ)(hp:0<h)(kp:0<k):
 ∃a:ℝ,0<a ∧ a*(1+|c|)≤h ∧ a*(1+|d|)≤k:=by
 have hc:0<1+|c|:=by positivity
 have hd:0<1+|d|:=by positivity
 refine ⟨min (h/(1+|c|)) (k/(1+|d|)),lt_min (div_pos hp hc) (div_pos kp hd),
        (le_div_iff₀ hc).mp (min_le_left _ _),(le_div_iff₀ hd).mp (min_le_right _ _)⟩
noncomputable def slide (a t y:ℝ):ℝ:=y-2*max (y-(1-t)*a) 0
theorem travel {a t y:ℝ}(ap:0≤a)(hu:t≤1)(py:0≤y):|slide a t y|≤y:=by
 have off:0≤(1-t)*a:=mul_nonneg (sub_nonneg.mpr hu) ap
 by_cases front:y≤(1-t)*a
 · simp [slide,max_eq_right (sub_nonpos.mpr front),abs_of_nonneg py]
 · rw [slide,max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge front))),abs_le];constructor <;> linarith
theorem fold_across {h k c d a x y:ℝ}(hp:0<h)(kp:0<k)(ap:0<a)
 (hf:a*(1+|c|)≤h)(kf:a*(1+|d|)≤k)(inside:diamond a x y)(py:0≤y):
 slide a 0 y=y ∧ slide a 1 y= -y ∧
 ∀t:ℝ,t≤1→cap c h x (slide a t y) ∨ cap d k x (-slide a t y):=by
 have bound:y≤a:=by
   have b:a*|x|+y≤a:=by simpa [diamond,abs_of_nonneg py] using inside
   linarith [mul_nonneg ap.le (abs_nonneg x)]
 refine ⟨by simp [slide,max_eq_right (sub_nonpos.mpr bound)],by simp [slide,max_eq_left py];ring,?_⟩
 intro t tu
 have trav:=travel ap.le tu py
 have ik:diamond a x (slide a t y):=by
   unfold diamond at *;linarith [abs_of_nonneg py]
 rcases le_total 0 (slide a t y) with same|other
 · left;exact small hp ap hf same ik
 · right;apply small kp ap kf (neg_nonneg.mpr other)
   simpa [diamond,abs_neg] using ik
end FlatEar.Kite
end

section
namespace FlatEar.Support
open scoped InnerProductSpace
noncomputable def axis (a b:ℝ):P2:=!₂[a,b]
@[simp] theorem axis₀ (a b:ℝ):axis a b 0=a:=rfl
@[simp] theorem axis₁ (a b:ℝ):axis a b 1=b:=rfl
theorem axis_ne₀ {a b:ℝ}(h:a≠0):axis a b≠0:=by
 intro he;exact h (congrArg (fun z:P2=>z 0) he)
theorem axis_ne₁ {a b:ℝ}(h:b≠0):axis a b≠0:=by
 intro he;exact h (congrArg (fun z:P2=>z 1) he)
noncomputable def normalizedWall (n:P2)(b:ℝ)(nonzero:n≠0):Wall P2:=
 ⟨‖n‖⁻¹•n,norm_smul_inv_norm nonzero,‖n‖⁻¹*b⟩
theorem feasible_norm (n:P2)(b:ℝ)(nonzero:n≠0)(x:P2):
 contains (normalizedWall n b nonzero) x ↔ ⟪n,x⟫_ℝ≤b:=by
 unfold contains normalizedWall;simp only [real_inner_smul_left]
 exact mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr nonzero))
theorem interior_norm (n:P2)(b:ℝ)(nonzero:n≠0)(x:P2):
 strictSide (normalizedWall n b nonzero) x ↔ ⟪n,x⟫_ℝ<b:=by
 unfold strictSide normalizedWall;simp only [real_inner_smul_left]
 exact mul_lt_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr nonzero))
noncomputable def capWalls (c h:ℝ)(hp:0<h):List (Wall P2):=
 [normalizedWall (axis 0 (-1)) 0 (axis_ne₁ (by norm_num)),
  normalizedWall (axis h (1-c)) h (axis_ne₀ hp.ne'),
  normalizedWall (axis (-h) (1+c)) h (axis_ne₀ (neg_ne_zero.mpr hp.ne'))]
theorem capWalls_iff (c h:ℝ)(hp:0<h)(x:P2):
 x∈core (capWalls c h hp) ↔ Kite.cap c h (x 0) (x 1):=by
 simp only [core,Set.mem_setOf_eq,capWalls,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,feasible_norm,dot2,axis₀,axis₁,Kite.cap,abs_le]
 constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
theorem cap_center (c h:ℝ)(hp:0<h):
 ∀w∈capWalls c h hp,strictSide w (axis (c/3) (h/3)):=by
 simp only [capWalls,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    interior_norm,dot2,axis₀,axis₁]
 refine ⟨?_,?_,?_⟩ <;> linarith
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834
open scoped InnerProductSpace
noncomputable def singletonForms (p:P2):Finset Form:=by
 classical
 exact {(axis 1 0,-p 0),(axis (-1) 0,p 0),(axis 0 1,-p 1),(axis 0 (-1),p 1)}
theorem locus_single (p:P2):locus (singletonForms p)={p}:=by
 ext x
 simp only [locus,mem_setOf_eq,singletonForms,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,ev,dot2,axis₀,axis₁,
   zero_mul,one_mul,neg_one_mul,zero_add,add_zero,Set.mem_singleton_iff]
 constructor
 · rintro ⟨a,b,c,d⟩;ext i;fin_cases i
   · change x 0=p 0;linarith
   · change x 1=p 1;linarith
 · rintro rfl;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
theorem finite_hull_H (V:Finset P2):∃A:Finset Form,locus A=convexHull ℝ (V:Set P2):=by
 classical
 induction V using Finset.induction_on with
 | empty=>
   refine ⟨{(0,1)},?_⟩;ext x;simp [locus]
 | @insert p V hp ih=>
   by_cases ne:V.Nonempty
   · obtain ⟨A,hA⟩:=ih
     have cn:(locus A).Nonempty:=hA ▸ (show (V:Set P2).Nonempty from ne).convexHull
     have cp:IsCompact (locus A):=hA ▸ V.finite_toSet.isCompact_convexHull ℝ
     refine ⟨cut (perspective A p),?_⟩
     rw [grow_hull A p cn cp,hA,Finset.coe_insert,convexHull_insert (show (V:Set P2).Nonempty from ne)]
   · have ee:V=∅:=Finset.not_nonempty_iff_eq_empty.mp ne;subst V
     exact ⟨singletonForms p,by simp [locus_single]⟩
end FlatEar.PolyDescription
end

section
namespace MeshLimit
open Set
open scoped InnerProductSpace
/-- A dependent triangle is genuinely contained in a single affine line,
including the singleton case, and the scalar-product coordinate is
injective on it. This exposes no accidental full-dimensional panel. -/
theorem dependent_line (u:Fin 3→Plane) (dep:¬AffineIndependent ℝ u) :
    ∃f:Plane→ℝ,Continuous f ∧ Set.InjOn f (triangle u) := by
  have col:= (collinear_iff_not_affineIndependent (k:=ℝ)).mpr dep
  obtain ⟨p,v,hv⟩:=(collinear_iff_exists_forall_eq_smul_vadd _).mp col
  let S:Set Plane:={x|∃t:ℝ,x=t•v+p}
  have conv:Convex ℝ S:=by
    rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩ s t _ _ eq
    refine ⟨s*a+t*b,?_⟩
    calc
      _ = (s*a+t*b)•v+(s+t)•p:=by simp [add_smul,smul_add,smul_smul];abel
      _ = _ := by rw [eq,one_smul]
  have sub:triangle u⊆S:=convexHull_min hv conv
  refine ⟨fun x=>⟪v,x⟫_ℝ,continuous_const.inner continuous_id,?_⟩
  intro x hx y hy eq
  obtain ⟨a,rfl⟩:=sub hx;obtain ⟨b,rfl⟩:=sub hy
  by_cases z:v=0
  · simp [z]
  · have z':0<‖v‖^2:=sq_pos_of_pos (norm_pos_iff.mpr z)
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at eq
    have vals:a=b:=(mul_right_cancel₀ z'.ne' (add_right_cancel eq))
    rw [vals]
end MeshLimit
end

section
namespace PaperLimit.Volume
open Set
/-- Removing any point from a product of two connected nontrivial intervals
still leaves a connected set, including when the point is at a corner. -/
theorem punctured_product {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S:Set X) (T:Set Y) (a c:X) (b d:Y) (sc:IsPreconnected S) (tc:IsPreconnected T)
    (cs:c∈S) (dt:d∈T) (cd:c≠a) (dd:d≠b) :
    IsPreconnected ((S×ˢT) \ {(a,b)}) := by
  apply isPreconnected_of_forall (c,d)
  rintro ⟨x,y⟩ ⟨⟨xs,yt⟩,off⟩
  by_cases hx:x=a
  · have hy:y≠b:=by intro he;exact off (Prod.ext hx he)
    let H:=S×ˢ({y}:Set Y);let V:=({c}:Set X)×ˢT
    refine ⟨H∪V,?_,Or.inr ⟨rfl,dt⟩,Or.inl ⟨xs,rfl⟩,?_⟩
    · rintro ⟨u,v⟩ (⟨us,vy⟩|⟨uc,vt⟩)
      · have ve:v=y:=vy;subst v
        exact ⟨⟨us,yt⟩,fun h=>hy (congrArg Prod.snd h)⟩
      · have ue:u=c:=uc;subst u
        exact ⟨⟨cs,vt⟩,fun h=>cd (congrArg Prod.fst h)⟩
    · exact (sc.prod isPreconnected_singleton).union (c,y) ⟨cs,rfl⟩ ⟨rfl,yt⟩
        (isPreconnected_singleton.prod tc)
  · let H:=S×ˢ({d}:Set Y);let V:=({x}:Set X)×ˢT
    refine ⟨H∪V,?_,Or.inl ⟨cs,rfl⟩,Or.inr ⟨rfl,yt⟩,?_⟩
    · rintro ⟨u,v⟩ (⟨us,vd⟩|⟨ux,vt⟩)
      · have ve:v=d:=vd;subst v
        exact ⟨⟨us,dt⟩,fun h=>dd (congrArg Prod.snd h)⟩
      · have ue:u=x:=ux;subst u
        exact ⟨⟨xs,vt⟩,fun h=>hx (congrArg Prod.fst h)⟩
    · exact (sc.prod isPreconnected_singleton).union (x,d) ⟨xs,rfl⟩ ⟨rfl,dt⟩
        (isPreconnected_singleton.prod tc)
end PaperLimit.Volume
end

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
end FlatEar
end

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

section
namespace FlatEar
open Set
variable {P X:Type*} [TopologicalSpace P] [NormedAddCommGroup X]
def back (R:C(Clock×P,X)):C(Clock×P,X):=
 R.comp ((((⟨unitInterval.symm,unitInterval.symmHomeomorph.continuous⟩ : C(Clock,Clock)).comp ContinuousMap.fst).prodMk ContinuousMap.snd))
end FlatEar
end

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

section
namespace ChartSpace
noncomputable def mat (a b:Space):Plane→ₗ[ℝ]Space where
 toFun p:=p 0 • a+p 1 • b
 map_add' x y:=by ext i;simp [PiLp.add_apply,PiLp.smul_apply,add_mul];ring
 map_smul' c x:=by ext i;simp [PiLp.add_apply,PiLp.smul_apply];ring
def gram (a b:Space):Prop:=
 a 0^2+a 1^2+a 2^2=1 ∧ b 0^2+b 1^2+b 2^2=1 ∧ a 0*b 0+a 1*b 1+a 2*b 2=0
noncomputable def ortho (a b:Space)(h:gram a b):Plane→ₗᵢ[ℝ]Space where
 toLinearMap:=mat a b
 norm_map' p:=by
   obtain ⟨aa,bb,ab⟩:=h
   have e:‖mat a b p‖^2=‖p‖^2:=by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,mat,PiLp.add_apply,PiLp.smul_apply]
    linear_combination (p 0)^2*aa+(p 1)^2*bb+2*(p 0)*(p 1)*ab
   nlinarith [norm_nonneg (mat a b p),norm_nonneg p]
noncomputable def chart (a b c:Space)(h:gram a b):Plane→ᵃⁱ[ℝ]Space:=
 (AffineIsometryEquiv.constVAdd ℝ Space c).toAffineIsometry.comp (ortho a b h).toAffineIsometry
theorem chart_apply (a b c:Space)(h:gram a b)(x:Plane)(i:Fin 3):
 chart a b c h x i=c i+(x 0*a i+x 1*b i):=rfl
end ChartSpace
end

section
namespace ChartCompact
noncomputable def paperIso : Plane →ᵃⁱ[ℝ] Space :=
 ChartSpace.chart !₂[1,0,0] !₂[0,1,0] 0 (by
  change (1:ℝ)^2+0^2+0^2=1 ∧ 0^2+1^2+0^2=(1:ℝ) ∧ (1:ℝ)*0+0*1+0*0=0
  norm_num)
theorem paper_apply (p:Plane) : paperIso p=flat p:=by
 ext i
 change ChartSpace.chart _ _ _ _ p i = _
 rw [ChartSpace.chart_apply]
 fin_cases i <;> simp [flat]
end ChartCompact
end

section
namespace ChartZoom.Roll
open Set Topology ChartCompact
abbrev PlaneMotion (P:Blank):=C(Time×P.region,P.region)
noncomputable def paper {P:Blank}:C(P.region,Space):=⟨fun p=>paperIso p.val,paperIso.continuous.comp continuous_subtype_val⟩
def rollLengths {P:Blank}(r:PlaneMotion P):Prop:=∀ t (γ:C(Time,P.region)),
 eVariationOn (fun u=>(r (t,γ u)).val) univ=eVariationOn (fun u=>(γ u).val) univ
theorem paper_lengths {P:Blank}(r:PlaneMotion P)(len:rollLengths r)(t:Time):
 PreservesMaterialLengths P (fun p=>paper (r (t,p))):=by
 intro γ
 have ed(u v:Time):edist (paper (r (t,γ u))) (paper (r (t,γ v)))=edist (r (t,γ u)).val (r (t,γ v)).val:=
   paperIso.isometry.edist_eq _ _
 simpa only [eVariationOn,ed] using len t γ
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar
noncomputable def pre {P:Blank}(r:PlaneMotion P):C(unitInterval×P.region,Space):=(paper (P:=P)).comp r
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar
noncomputable def deck:Plane×ℝ≃ₜSpace where
 toFun x:=!₂[x.1 0,x.1 1,x.2]
 invFun x:=(!₂[x 0,x 1],x 2)
 left_inv:=by rintro ⟨p,h⟩;apply Prod.ext
              · ext i;fin_cases i <;> rfl
              · rfl
 right_inv:=by intro p;ext i;fin_cases i <;> rfl
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop
theorem real_layers {P:Blank}(r:PlaneMotion P)(tall:FlatEar.Tracks
 ((⟨Subtype.val,continuous_subtype_val⟩:C(P.region,Plane)).prodMk (ContinuousMap.const _ (0:ℝ)))
 (((⟨Subtype.val,continuous_subtype_val⟩:C(P.region,Plane)).comp r).prodMk (ContinuousMap.const _ (0:ℝ)))):
 AllowsLayerContact P (pre r):=by
 obtain ⟨home⟩:=P.disk;letI:CompactSpace P.region:=home.symm.compactSpace
 have tw:=track_coords deck _ _ tall
 have single:Function.Injective (fun p:P.region=>deck (p.val,0)):=by
   intro x y he;exact Subtype.ext (congrArg Prod.fst (deck.injective he))
 intro ε ep;obtain ⟨B,st,inj,near⟩:=tracked_layers single tw ε ep
 refine ⟨B,st,inj,?_⟩
 intro z;change dist (B z) (ChartCompact.paperIso (r z).val)<ε
 rw [ChartCompact.paper_apply];exact near z
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology
/-- Uniformly small planar embedding of an open neighborhood of every raw
edge into the paper interior. On a closed packet it fixes the raw coordinates.
No extension of the *three-dimensional* terminal surface is an input. -/
def PushInside (P:Blank)(C:Set Plane):Prop:=
 ∀η:ℝ,0<η→∃U:Set Plane,IsOpen U ∧ P.region⊆U ∧ ∃φ:C(U,P.region),
 Function.Injective φ ∧ (∀y:U,(φ y).val∈interior P.region) ∧
 (∀y:U,y.val∈C→(φ y).val=y.val) ∧ ∀p:P.region,∀hp:p.val∈U,dist (φ ⟨p.val,hp⟩).val p.val<η
end ChartZoom.Roll
end

section
namespace PaperLimit.Volume
open Set Filter Topology
def PuncturedBasis (X:Type*) [TopologicalSpace X]:Prop:=
 ∀ x:X,∀U∈𝓝 x,∃V:Set X,V∈𝓝 x ∧ V⊆U ∧ IsPreconnected (V \ {x})
theorem box_basis {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y] [Nontrivial X] [Nontrivial Y] [T1Space X] [T1Space Y]
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y] : PuncturedBasis (X×Y) := by
  rintro ⟨a,b⟩ U hu
  obtain ⟨A,ha,B,hb,ab⟩:=mem_nhds_prod_iff.mp hu
  obtain ⟨S,⟨so,as,cs⟩,sA⟩:=(LocallyConnectedSpace.open_connected_basis a).mem_iff.mp ha
  obtain ⟨T,⟨to_,bt,ct⟩,tB⟩:=(LocallyConnectedSpace.open_connected_basis b).mem_iff.mp hb
  have ea:∀ᶠ c in 𝓝[≠] a,c∈S:=mem_nhdsWithin_of_mem_nhds (so.mem_nhds as)
  have eb:∀ᶠ d in 𝓝[≠] b,d∈T:=mem_nhdsWithin_of_mem_nhds (to_.mem_nhds bt)
  obtain ⟨c,cs',cn⟩:=(ea.and self_mem_nhdsWithin).exists
  obtain ⟨d,dt,dn⟩:=(eb.and self_mem_nhdsWithin).exists
  refine ⟨S×ˢT,(so.prod to_).mem_nhds ⟨as,bt⟩,(prod_mono sA tB).trans ab,?_⟩
  exact punctured_product S T a c b d cs.isPreconnected ct.isPreconnected cs' dt cn dn
theorem homeo_basis {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h:X≃ₜY) (basis:PuncturedBasis Y) : PuncturedBasis X := by
  intro x U hu
  have hood:h.symm ⁻¹' U∈𝓝 (h x):=h.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hu)
  obtain ⟨V,hv,sub,conn⟩:=basis (h x) _ hood
  refine ⟨h ⁻¹' V,h.continuous.continuousAt.preimage_mem_nhds hv,fun y hy=>?_,?_⟩
  · have := sub hy;simpa using this
  · have eq:h ⁻¹' V \ {x} = h ⁻¹' (V \ {h x}):=by ext y;simp
    rw [eq];exact h.isPreconnected_preimage.mpr conn
theorem time_local : LocallyConnectedSpace OMA.S_mo_395834.Time := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hu
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp hu
  let B:=Metric.ball x r
  have eq:(fun z:OMA.S_mo_395834.Time=>(z:ℝ)) '' B=Metric.ball (x:ℝ) r ∩ Icc 0 1 := by
    ext z;constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨hy,y.property⟩
    · rintro ⟨yb,yy⟩;exact ⟨⟨z,yy⟩,yb,rfl⟩
  have pre:IsPreconnected B:=by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [eq];exact ((convex_ball (x:ℝ) r).inter (convex_Icc 0 1)).isPreconnected
  exact ⟨B,sub,Metric.isOpen_ball,Metric.mem_ball_self rp,⟨⟨x,Metric.mem_ball_self rp⟩,pre⟩⟩
theorem actual_raw_basis (P:OMA.S_mo_395834.Blank) : PuncturedBasis P.region := by
  obtain ⟨h⟩:=P.disk
  letI : LocallyConnectedSpace OMA.S_mo_395834.Time := time_local
  exact homeo_basis h box_basis
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set
/-- Elementary dimension obstruction, without importing invariance of
domain: every puncture of a rectangle is connected. A real-valued
injection would instead separate it at any strictly intermediate value. -/
theorem no_line_rectangle {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S:Set X) (T:Set Y) (sc:IsPreconnected S) (tc:IsPreconnected T)
    (sn:S.Nontrivial) (tn:T.Nontrivial) (f:X×Y→ℝ) (cf:ContinuousOn f (S×ˢT)) :
    ¬Set.InjOn f (S×ˢT) := by
  intro inj
  let D:=S×ˢT
  have full:IsPreconnected (f '' D):=(sc.prod tc).image f cf
  have no (p q:X×Y) (hp:p∈D) (hq:q∈D) (lt:f p<f q) : False := by
    let m:ℝ:=(f p+f q)/2
    have low:f p < m:=by dsimp [m];linarith
    have big:m<f q:=by dsimp [m];linarith
    have inc := full.ordConnected.out (mem_image_of_mem f hp) (mem_image_of_mem f hq)
    obtain ⟨z,zD,eq⟩:=inc (show m∈Icc (f p) (f q) from ⟨low.le,big.le⟩)
    obtain ⟨a,as_,an⟩:=sn.exists_ne z.1;obtain ⟨b,bt,bn⟩:=tn.exists_ne z.2
    have pc := (punctured_product S T z.1 a z.2 b sc tc as_ bt an bn).image f (cf.mono sdiff_subset)
    have pD:p∈D \ {z}:=⟨hp,fun zz=>(low.ne (by simpa only [show p=z from zz] using eq))⟩
    have qD:q∈D \ {z}:=⟨hq,fun zz=>(big.ne' (by simpa only [show q=z from zz] using eq))⟩
    obtain ⟨z',zd,ze⟩:=pc.ordConnected.out (mem_image_of_mem f pD) (mem_image_of_mem f qD)
      (show m∈Icc (f p) (f q) from ⟨low.le,big.le⟩)
    exact zd.2 (inj zd.1 zD (ze.trans eq.symm))
  obtain ⟨a,as_,b,bs,ab⟩:=sn
  obtain ⟨d,dt⟩:=tn.nonempty
  have p:(a,d)∈D:=⟨as_,dt⟩
  have q:(b,d)∈D:=⟨bs,dt⟩
  have ne:f (a,d)≠f (b,d):=fun h=>ab (congrArg Prod.fst (inj p q h))
  rcases ne.lt_or_gt with h|h
  · exact no _ _ p q h
  · exact no _ _ q p h
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set Filter Topology
/-- Not even a small nonempty relatively open piece of the true registered
blank can live in one affine line. This proof uses only a closed-square
chart and connected punctured products, not invariance of domain. -/
theorem no_raw_open_line (P:OMA.S_mo_395834.Blank) (U:Set P.region)
    (uo:IsOpen U) (un:U.Nonempty) (f:P.region→ℝ) (cf:ContinuousOn f U) : ¬Set.InjOn f U := by
  intro inj;obtain ⟨h⟩:=P.disk;obtain ⟨p,hp⟩:=un
  letI : LocallyConnectedSpace OMA.S_mo_395834.Time := time_local
  let z:=h p
  let V:=h.symm ⁻¹' U
  have zh : V∈𝓝 (z.1,z.2):=(uo.preimage h.symm.continuous).mem_nhds (by simpa [V,z] using hp)
  obtain ⟨A,hA,B,hB,ab⟩:=mem_nhds_prod_iff.mp zh
  obtain ⟨S,⟨so,as_,cs⟩,sA⟩:=(LocallyConnectedSpace.open_connected_basis z.1).mem_iff.mp hA
  obtain ⟨T,⟨to_,bt,ct⟩,tB⟩:=(LocallyConnectedSpace.open_connected_basis z.2).mem_iff.mp hB
  have ea:∀ᶠ c in 𝓝[≠] z.1,c∈S:=mem_nhdsWithin_of_mem_nhds (so.mem_nhds as_)
  have eb:∀ᶠ d in 𝓝[≠] z.2,d∈T:=mem_nhdsWithin_of_mem_nhds (to_.mem_nhds bt)
  obtain ⟨c,cs',cn⟩:=(ea.and self_mem_nhdsWithin).exists
  obtain ⟨d,dt,dn⟩:=(eb.and self_mem_nhdsWithin).exists
  have fits:S×ˢT⊆V:=(prod_mono sA tB).trans ab
  apply no_line_rectangle S T cs.isPreconnected ct.isPreconnected ⟨c,cs',z.1,as_,cn⟩
      ⟨d,dt,z.2,bt,dn⟩ (f ∘ h.symm) (cf.comp h.symm.continuous.continuousOn fits)
  intro x hx y hy eq;exact h.symm.injective (inj (fits hx) (fits hy) eq)
/-- Finitely many compact degenerate triangles may be discarded, not just
ignored up to null sets. Their union cannot contain any relatively open
portion of the actual sheet, and the remaining good pieces are closed. -/
theorem discard_line_pieces (P:OMA.S_mo_395834.Blank) {I:Type*} [Fintype I]
    (good:Set P.region) (gc:IsClosed good) (bad:I→Set P.region)
    (bc:∀i,IsClosed (bad i))
    (thin:∀i,∃f:P.region→ℝ,ContinuousOn f (bad i) ∧ Set.InjOn f (bad i))
    (cover:∀x:P.region,x∈good ∨ ∃i,x∈bad i) : good=univ := by
  obtain ⟨h⟩:=P.disk
  letI : CompactSpace P.region := h.symm.compactSpace
  have dense(i):Dense (bad i)ᶜ:=by
    rw [←interior_eq_empty_iff_dense_compl]
    by_contra he
    obtain ⟨f,cf,inj⟩:=thin i
    exact no_raw_open_line P _ isOpen_interior (nonempty_iff_ne_empty.mpr he) f
      (cf.mono interior_subset) (inj.mono interior_subset)
  have dn:=dense_iInter_of_isOpen (fun i=>(bc i).isOpen_compl) dense
  have incl:(⋂i,(bad i)ᶜ)⊆good:=by
    intro x hx;rcases cover x with yy|⟨i,hi⟩
    · exact yy
    · exact False.elim (mem_iInter.mp hx i hi)
  exact Set.eq_univ_of_forall (fun x=>gc.closure_eq.subset ((dn.mono incl) x))
end PaperLimit.Volume
end

section
namespace MeshLimit
open Set PaperLimit.Volume
/-- Every blank as actually registered admits an exact finite cover by
nondegenerate planar triangles: even if its supplied union contains line
segments or points, removing every one of them does not remove a point. -/
theorem regular_panels (P:Blank) : ∃(N:ℕ)(v:Fin N→Fin 3→Plane),
    P.region=⋃i,triangle (v i) ∧ ∀i,AffineIndependent ℝ (v i) := by
  classical
  obtain ⟨n,u,cov⟩:=P.polygonal
  let H:={i:Fin n // AffineIndependent ℝ (u i)}
  let D:={i:Fin n // ¬AffineIndependent ℝ (u i)}
  let cells:=fun i:Fin n => (Subtype.val:P.region→Plane) ⁻¹' triangle (u i)
  have closed (i):IsClosed (cells i):=
    ((finite_range (u i)).isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  let G:=⋃i:H,cells i.val
  have gg:G=univ:=by
    apply discard_line_pieces P G (isClosed_iUnion_of_finite (fun i:H=>closed i.val))
      (fun i:D=>cells i.val) (fun i=>closed i.val)
    · intro i
      obtain ⟨f,fc,inj⟩:=dependent_line (u i.val) i.property
      exact ⟨f ∘ Subtype.val,(fc.comp continuous_subtype_val).continuousOn,
        fun x hx y hy eq=>Subtype.ext (inj hx hy eq)⟩
    · intro x
      obtain ⟨i,hi⟩:=mem_iUnion.mp (cov.subset x.property)
      by_cases good:AffineIndependent ℝ (u i)
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i,good⟩,hi⟩)
      · exact Or.inr ⟨⟨i,good⟩,hi⟩
  let e:=Fintype.equivFin H
  use Fintype.card H, fun j=>u (e.symm j).val
  constructor
  · ext x;constructor
    · intro hx;have h:(⟨x,hx⟩:P.region)∈G:=gg.symm.subset (mem_univ _)
      obtain ⟨i,hi⟩:=mem_iUnion.mp h
      change x∈triangle (u i.val) at hi
      exact mem_iUnion.mpr ⟨e i,by simpa using hi⟩
    · intro hx;obtain ⟨j,hj⟩:=mem_iUnion.mp hx;exact cov.symm.subset (mem_iUnion.mpr ⟨_,hj⟩)
  · intro i;exact (e.symm i).property
end MeshLimit
end

section
namespace PaperLimit.Volume
open Set
/-- Derive actual finite critical columns from equations of the raw
edge lines. Coincident or parallel lines do not add crossings. On every
connected complementary strip ALL pairwise weak orders are constant. -/
theorem critical_columns {I:Type*} [Fintype I](a b:I→ℝ):
   ∃ C:Finset ℝ, C.card≤(Fintype.card I)^2 ∧
   ∀W:Set ℝ,IsPreconnected W→Disjoint W (C:Set ℝ)→∀x∈W,∀y∈W,∀i j,
    (a i*x+b i ≤ a j*x+b j ↔ a i*y+b i ≤ a j*y+b j):=by
   classical
   let D:Finset (I×I):=Finset.univ.filter (fun p=>a p.1≠a p.2)
   let cut:=fun p:I×I=>(b p.2-b p.1)/(a p.1-a p.2)
   let C:=D.image cut
   have bd:C.card≤(Fintype.card I)^2:=by
     calc C.card ≤ D.card:=Finset.card_image_le
          _ ≤ Fintype.card (I×I):=Finset.card_le_univ D
          _ = _:=by simp [pow_two]
   refine ⟨C,bd,?_⟩
   intro W conn away
   have step(x)(hx:x∈W)(y)(hy:y∈W)(i j:I)(atx:a i*x+b i ≤ a j*x+b j):a i*y+b i ≤ a j*y+b j:=by
     by_contra! h
     have lines(k:I):ContinuousOn (fun z:ℝ=>a k*z+b k) W:=by fun_prop
     obtain ⟨z,zw,eq⟩:=conn.intermediate_value₂ hx hy (lines i) (lines j) atx h.le
     have ne:a i≠a j:=by
       intro aa;rw [aa] at eq h;linarith only [eq,h]
     have zz:z=cut (i,j):=by apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr;nlinarith only [eq]
     have inc:cut (i,j)∈C:=Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩
     exact Set.disjoint_left.mp away zw (zz.symm ▸ inc)
   exact fun x hx y hy i j=>⟨step x hx y hy i j,step y hy x hx i j⟩
end PaperLimit.Volume
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834 Astra3.PaperGeometry.MeshLimit
open scoped InnerProductSpace
noncomputable def riseLine (a:Form)(x:ℝ):ℝ:=(-(a.1 0)/a.1 1)*x+(-(a.2)/a.1 1)
theorem rise_id (a:Form)(x:ℝ)(nz:a.1 1≠0):a.1 1*riseLine a x= -(a.1 0*x+a.2):=by
 unfold riseLine;field_simp [nz];ring
theorem wall_sweep (a:Form)(x y:ℝ):
 ev a (axis x y)≤0 ↔
 (a.1 1=0 → a.1 0*x+a.2≤0) ∧ (a.1 1<0 → riseLine a x≤y) ∧ (0<a.1 1 → y≤riseLine a x):=by
 rw [ev,dot2,axis₀,axis₁]
 rcases lt_trichotomy (a.1 1) 0 with neg|zero|pos
 · have eq:=rise_id a x neg.ne
   simp only [neg.ne,neg,not_lt_of_ge neg.le,false_implies,true_implies,true_and,and_true]
   constructor
   · intro k;by_contra! h;have r:=mul_lt_mul_of_neg_left h neg;linarith
   · intro k;have r:=mul_le_mul_of_nonpos_left k neg.le;linarith
 · simp [zero]
 · have eq:=rise_id a x pos.ne'
   simp only [pos.ne',pos,not_lt_of_ge pos.le,false_implies,true_implies,true_and,and_true]
   constructor
   · intro k;by_contra! h;have r:=mul_lt_mul_of_pos_left h pos;linarith
   · intro k;have r:=mul_le_mul_of_nonneg_left k pos.le;linarith
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support
/-- Gives active bound labels even if the H-presentation chosen by the
algorithm had no given nonvertical edge incidence information. -/
theorem positive_upper_lower (F:Finset Form)(cp:IsCompact (locus F))(ne:(locus F).Nonempty):
 (∃f∈F,0<f.1 1) ∧ (∃f∈F,f.1 1<0):=by
 have cont:Continuous (fun x:P2=>x 1):=by fun_prop
 obtain ⟨u,uh,up⟩:=cp.exists_isMaxOn ne cont.continuousOn
 obtain ⟨l,lh,lo⟩:=cp.exists_isMinOn ne cont.continuousOn
 constructor
 · by_contra! h
   have q:axis (u 0) (u 1+1)∈locus F:=by
     intro f hf;have old:=uh f hf;rw [ev,dot2] at old;rw [ev,dot2,axis₀,axis₁]
     nlinarith only [old,h f hf]
   have b:=up q;change u 1+1≤u 1 at b;linarith
 · by_contra! h
   have q:axis (l 0) (l 1-1)∈locus F:=by
     intro f hf;have old:=lh f hf;rw [ev,dot2] at old;rw [ev,dot2,axis₀,axis₁]
     nlinarith only [old,h f hf]
   have b:=lo q;change l 1≤l 1-1 at b;linarith
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set PaperLimit.Volume
theorem sweep_events (A:Finset Form):∃C:Finset ℝ,∀W:Set ℝ,IsPreconnected W → Disjoint W (C:Set ℝ) →
 ∀x∈W,∀y∈W,(∀f∈A,∀g∈A,(riseLine f x≤riseLine g x ↔ riseLine f y≤riseLine g y)) ∧
 (∀f∈A,(f.1 0*x+f.2≤0 ↔ f.1 0*y+f.2≤0)):=by
 classical
 let I:=Option ((↥A)×Bool)
 let m:I→ℝ:=fun s=>match s with
    | none=>0
    | some (f,true)=> -(f.val.1 0)/f.val.1 1
    | some (f,false)=>f.val.1 0
 let c:I→ℝ:=fun s=>match s with
    | none=>0
    | some (f,true)=> -(f.val.2)/f.val.1 1
    | some (f,false)=>f.val.2
 obtain ⟨C,_,props⟩:=critical_columns m c
 refine ⟨C,?_⟩;intro W co dis x hx y hy;have same:=props W co dis x hx y hy
 constructor
 · intro f hf g hg;exact same (some (⟨f,hf⟩,true)) (some (⟨g,hg⟩,true))
 · intro f hf;simpa [m,c] using same (some (⟨f,hf⟩,false)) none
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support
/-- Select the actual two affine sections of a compact raw convex cell,
simultaneously on an entire strip. Inactive cells are discarded. -/
theorem select_slice (F:Finset Form)(cp:IsCompact (locus F))(ne:(locus F).Nonempty)
 (W:Set ℝ)(w:ℝ)(ww:w∈W)
 (ord:∀x∈W,∀f∈F,∀g∈F,(riseLine f w≤riseLine g w ↔ riseLine f x≤riseLine g x))
 (sign:∀x∈W,∀f∈F,(f.1 0*w+f.2≤0 ↔ f.1 0*x+f.2≤0)):
 (∀x∈W,∀y,axis x y∉locus F) ∨ ∃l∈F,∃u∈F,
 (∀x∈W,riseLine l x≤riseLine u x) ∧ ∀x∈W,∀y,axis x y∈locus F ↔ y∈Icc (riseLine l x) (riseLine u x):=by
 classical
 obtain ⟨⟨U,hu,up⟩,⟨L,hl,lp⟩⟩:=positive_upper_lower F cp ne
 let lows:=F.filter (fun f=>f.1 1<0)
 let ups:=F.filter (fun f=>0<f.1 1)
 obtain ⟨l,lf,large⟩:=Finset.exists_max_image lows (fun f=>riseLine f w) ⟨L,Finset.mem_filter.mpr ⟨hl,lp⟩⟩
 obtain ⟨u,uf,small⟩:=Finset.exists_min_image ups (fun f=>riseLine f w) ⟨U,Finset.mem_filter.mpr ⟨hu,up⟩⟩
 have LL:=Finset.mem_filter.mp lf;have UU:=Finset.mem_filter.mp uf
 by_cases active:∃x∈W,∃y,axis x y∈locus F
 · obtain ⟨X,xw,Y,hit⟩:=active
   have ltY:=((wall_sweep l X Y).mp (hit l LL.1)).2.1 LL.2
   have Ylt:=((wall_sweep u X Y).mp (hit u UU.1)).2.2 UU.2
   refine Or.inr ⟨l,LL.1,u,UU.1,fun x xw'=> (ord x xw' l LL.1 u UU.1).mp
       ((ord X xw l LL.1 u UU.1).mpr (ltY.trans Ylt)),?_⟩
   intro x hx y;constructor
   · intro k;exact ⟨((wall_sweep l x y).mp (k l LL.1)).2.1 LL.2,((wall_sweep u x y).mp (k u UU.1)).2.2 UU.2⟩
   · intro hy f hf;apply (wall_sweep f x y).mpr
     exact ⟨fun z=>(sign x hx f hf).mp ((sign X xw f hf).mpr (((wall_sweep f X Y).mp (hit f hf)).1 z)),
       fun z=>((ord x hx f hf l LL.1).mp (large f (Finset.mem_filter.mpr ⟨hf,z⟩))).trans hy.1,
       fun z=>hy.2.trans ((ord x hx u UU.1 f hf).mp (small f (Finset.mem_filter.mpr ⟨hf,z⟩)))⟩
 · exact Or.inl (fun x hx y hit=>active ⟨x,hx,y,hit⟩)
end FlatEar.PolyDescription
end

section
namespace FlatEar.Clamp
noncomputable def rise (eta M d z : ℝ) : ℝ :=
 z + eta * min d (M * max z 0)
noncomputable def lower (eta M d y : ℝ) : ℝ :=
 y - eta * min d (M * max y 0 / (1 + eta*M))
theorem base (eta M : ℝ) {d:ℝ} (hd:0 ≤ d) : rise eta M d 0=0:=by
 simp [rise,hd]
theorem grow {eta M d z:ℝ} (he:0 ≤ eta) (hm:0 ≤ M) (hd:0 ≤ d) :
 z ≤ rise eta M d z:=by
 unfold rise;exact le_add_of_nonneg_right (mul_nonneg he (le_min hd (mul_nonneg hm (le_max_right _ _))))
theorem uncapped {eta M d z : ℝ} (h:d ≤ M*max z 0) : rise eta M d z=z+eta*d:=by
 rw [rise,min_eq_left h]
theorem left {eta M d : ℝ}(he:0 ≤ eta)(hm:0 ≤ M)(hd:0 ≤ d) :
 Function.LeftInverse (lower eta M d) (rise eta M d):=by
 intro z
 have den:0<1+eta*M:=by positivity
 by_cases hz:z≤0
 · simp [rise,lower,max_eq_right hz,hd]
 have hz':0≤z:=le_of_lt (lt_of_not_ge hz)
 have pos:=hz'.trans (grow (z:=z) he hm hd)
 unfold lower;rw [max_eq_left pos];unfold rise;rw [max_eq_left hz']
 by_cases h:M*z ≤ d
 · rw [min_eq_right h]
   have eq:M*(z+eta*(M*z))/(1+eta*M)=M*z:=by field_simp [den.ne'] <;> ring
   rw [eq,min_eq_right h];ring
 · have up:d ≤ M*z:=le_of_lt (lt_of_not_ge h)
   rw [min_eq_left up]
   have b:d ≤ M*(z+eta*d)/(1+eta*M):=by apply (le_div_iff₀ den).mpr;nlinarith [up]
   rw [min_eq_left b];ring
end FlatEar.Clamp
end

section
namespace FlatEar.Clamp
variable {X:Type*} [AddCommGroup X] [Module ℝ X]
noncomputable def push (n:X)(eta M:ℝ)(d:X→ℝ)(p:X×ℝ) : X×ℝ :=
 let y:=rise eta M (d p.1) p.2
 (p.1+y•n,y)
noncomputable def unpush (n:X)(eta M:ℝ)(d:X→ℝ)(q:X×ℝ) : X×ℝ :=
 let x:=q.1-q.2•n
 (x,lower eta M (d x) q.2)
theorem left_push (n:X){eta M:ℝ}(he:0 ≤ eta)(hm:0 ≤ M)(d:X→ℝ)(hd:∀ x,0 ≤ d x):
 Function.LeftInverse (unpush n eta M d) (push n eta M d):=by
 rintro ⟨x,z⟩;simp only [unpush,push,add_sub_cancel_right]
 rw [left he hm (hd x) z]
theorem plane_fixed (n:X)(eta M:ℝ)(d:X→ℝ)(hd:∀ x,0 ≤ d x)(x:X):
 push n eta M d (x,0)=(x,0):=by simp [push,base eta M (hd x)]
end FlatEar.Clamp
end

section
namespace FlatEar.Clamp
variable {T X:Type*} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem rise_cont {Z:Type*} [TopologicalSpace Z] (eta M:ℝ)(d z:Z→ℝ)(hd:Continuous d)(hz:Continuous z):
 Continuous (fun p=>rise eta M (d p) (z p)):=by
 unfold rise;fun_prop
theorem push_cont (n:T→X)(hn:Continuous n)(eta M:ℝ)(d:T×X→ℝ)(hd:Continuous d):
 Continuous (fun p:T×(X×ℝ)=>push (n p.1) eta M (fun x=>d (p.1,x)) p.2):=by
 have dy:Continuous (fun p:T×(X×ℝ)=>rise eta M (d (p.1,p.2.1)) p.2.2):=
   rise_cont _ _ _ _ (hd.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd
 unfold push
 exact (continuous_snd.fst.add (dy.smul (hn.comp continuous_fst))).prodMk dy
end FlatEar.Clamp
end

section
namespace FlatEar.Shadow
open Set
variable {T E:Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
structure Blade (T E:Type*) [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  normal : T → E
  debt : T×E → ℝ
  nc : Continuous normal
  dc : Continuous debt
  nonneg : ∀p,0≤debt p
noncomputable def idealStep (w:Blade T E)(t:T)(x:E):E:=x-w.debt (t,x)•w.normal t
noncomputable def step (w:Blade T E)(q:ℝ)(t:T)(s:E×ℝ):E×ℝ:=
 let H:=q*s.2+w.debt (t,s.1)
 (s.1-H•w.normal t,H)
noncomputable def shadow : List (Blade T E)→ℝ→T→E×ℝ→E×ℝ
| [],_,_,s=>s
| w::ws,q,t,s=>shadow ws q t (step w q t s)
noncomputable def ideal : List (Blade T E)→T→E→E
| [],_,x=>x
| w::ws,t,x=>ideal ws t (idealStep w t x)
theorem joint {X:Type*} [TopologicalSpace X](ws:List (Blade T E))
 (q:X→ℝ)(t:X→T)(s:X→E×ℝ)(cq:Continuous q)(ct:Continuous t)(cs:Continuous s):
 Continuous (fun x=>shadow ws (q x) (t x) (s x)):=by
 induction ws generalizing s with
 | nil=>exact cs
 | cons w ws ih=>
   apply ih
   have h:Continuous (fun x=>q x*(s x).2+w.debt (t x,(s x).1)):=
     (cq.mul cs.snd).add (w.dc.comp (ct.prodMk cs.fst))
   exact (cs.fst.sub (h.smul (w.nc.comp ct))).prodMk h
theorem zero_limit (ws:List (Blade T E))(t:T)(s:E×ℝ):(shadow ws 0 t s).1=ideal ws t s.1:=by
 induction ws generalizing s with
 | nil=>rfl
 | cons w ws ih=>simp only [shadow,ih,step,zero_mul,zero_add,ideal,idealStep]
/-- Uniform non-singular limit at q=0 for the true horizontal coordinates
and the physical height q*h. This covers all material points and all times. -/
theorem uniform_shadow {X:Type*}[MetricSpace X][CompactSpace X]
 (ws:List (Blade T E))(t:X→T)(s:X→E×ℝ)(ct:Continuous t)(cs:Continuous s){ε:ℝ}(ep:0<ε):
 ∃δ:ℝ,0<δ ∧ ∀q:ℝ,|q|<δ→∀x:X,
 dist ((shadow ws q (t x) (s x)).1,q*(shadow ws q (t x) (s x)).2) (ideal ws (t x) (s x).1,(0:ℝ))<ε:=by
 let A:=fun p:ℝ×X=>shadow ws p.1 (t p.2) (s p.2)
 have ac:Continuous A:=joint ws _ _ _ continuous_fst (ct.comp continuous_snd) (cs.comp continuous_snd)
 let H:=fun p:ℝ×X=>((A p).1,p.1*(A p).2)
 have hc:Continuous H:=ac.fst.prodMk (continuous_fst.mul ac.snd)
 let S:Set (ℝ×X):=({0}:Set ℝ) ×ˢ univ
 have sc:IsCompact S:=isCompact_singleton.prod isCompact_univ
 obtain ⟨δ,dp,bd⟩:=Metric.mem_uniformity_dist.mp (sc.uniformContinuousAt_of_continuousAt H
        (fun _ _=>hc.continuousAt) (Metric.dist_mem_uniformity ep))
 refine ⟨δ,dp,?_⟩;intro q h x
 have ds:dist ((0:ℝ),x) (q,x)<δ:=by simpa [Prod.dist_eq,Real.dist_eq] using h
 have res:=bd ds (show ((0:ℝ),x)∈S from ⟨rfl,mem_univ _⟩)
 change dist (H (0,x)) (H (q,x)) < ε at res
 rw [dist_comm] at res
 simpa only [H,A,zero_limit,zero_mul] using res
end FlatEar.Shadow
end

section
namespace FlatEar.Shadow
open Set
variable {T E:Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def scale (e:ℝ)(s:E×ℝ):E×ℝ:=(s.1,e*s.2)
noncomputable def advance (w:Blade T E)(eta M:ℝ)(t:T)(s:E×ℝ):E×ℝ:=
 Clamp.push ((-eta⁻¹)•w.normal t) eta M (fun x=>w.debt (t,x)) s
theorem advance_cont (w:Blade T E)(eta M:ℝ):
 Continuous (fun p:T×(E×ℝ)=>advance w eta M p.1 p.2):=
 Clamp.push_cont _ (continuous_const.smul w.nc) _ _ _ w.dc
theorem advance_inj (w:Blade T E){eta M:ℝ}(ep:0≤eta)(mp:0≤M)(t:T):
 Function.Injective (advance w eta M t):=(Clamp.left_push _ ep mp _ (fun x=>w.nonneg (t,x))).injective
theorem advance_base (w:Blade T E)(eta M:ℝ)(t:T)(x:E):
 advance w eta M t (x,0)=(x,0):=Clamp.plane_fixed _ _ _ _ (fun x=>w.nonneg (t,x)) _
theorem advance_idle (w:Blade T E)(eta M:ℝ)(t:T)(n:w.normal t=0)(d:∀x,w.debt (t,x)=0)
 (mp:0≤M)(s:E×ℝ):advance w eta M t s=s:=by
 obtain ⟨x,z⟩:=s
 simp [advance,Clamp.push,Clamp.rise,n,d,min_eq_left (mul_nonneg mp (le_max_right z 0))]
theorem advance_match (w:Blade T E){eta M q:ℝ}(ep:0<eta)(t:T)(s:E×ℝ)
 (uncap:w.debt (t,s.1)≤M*max ((q*eta)*s.2) 0):
 advance w eta M t (scale (q*eta) s)=scale eta (step w q t s):=by
 simp only [advance,scale,step,Clamp.push,Clamp.uncapped uncap,smul_smul]
 apply Prod.ext
 · change s.1+(((q*eta)*s.2+eta*w.debt (t,s.1))*(-eta⁻¹))•w.normal t=
      s.1-(q*s.2+w.debt (t,s.1))•w.normal t
   have e:((q*eta)*s.2+eta*w.debt (t,s.1))*(-eta⁻¹)= -(q*s.2+w.debt (t,s.1)):=by
     field_simp [ep.ne'] <;> ring
   rw [e,neg_smul,sub_eq_add_neg]
 · change (q*eta)*s.2+eta*w.debt (t,s.1)=eta*(q*s.2+w.debt (t,s.1));ring
/-- Lipschitz bound relative to the stationary hinge. If the starting
gauge dominates distance to a chosen hinge point, each stage does too. -/
theorem step_bound (w:Blade T E)(t:T)(s:E×ℝ)(a:E){e q C L:ℝ}(ee:0≤e)
 (qp:0≤q)(qu:q≤1)(cp:0≤C)(lp:0≤L)(ht:0≤ s.2)(dist0:dist s.1 a≤C*e)(h0:s.2≤C*e)
 (unit:‖w.normal t‖≤1)(near:w.debt (t,s.1)≤L*dist s.1 a):
 let y:=step w q t s
 0≤y.2 ∧ dist y.1 a ≤ ((L+2)*C)*e ∧ y.2 ≤ ((L+2)*C)*e:=by
 let H:=q*s.2+w.debt (t,s.1)
 have hp:0≤H:=add_nonneg (mul_nonneg qp ht) (w.nonneg _)
 have hb:H≤(1+L)*(C*e):=by
   have b1:=mul_le_mul_of_nonneg_right qu ht
   have b2:=near.trans (mul_le_mul_of_nonneg_left dist0 lp)
   dsimp [H];nlinarith
 have jump:dist (s.1-H•w.normal t) s.1≤H:=by
   rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
   simpa using mul_le_mul_of_nonneg_left unit hp
 have total:dist (s.1-H•w.normal t) a≤H+C*e:=(dist_triangle _ s.1 a).trans (add_le_add jump dist0)
 change 0≤H ∧ dist (s.1-H•w.normal t) a≤((L+2)*C)*e ∧ H≤((L+2)*C)*e
 exact ⟨hp,by nlinarith,by nlinarith [mul_nonneg cp ee]⟩
end FlatEar.Shadow
end

section
namespace FlatEar.Shadow
open Set
variable {T E X:Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Exact ambient realization of the entire normalized shadow on the moving
material; the whole complementary zero plane stays fixed. All cutoff constants
are uniform in the simultaneous material/time parameter x. -/
theorem realize (ws:List (Blade T E)){q:ℝ}(qp:0<q)(qu:q≤1)
 (t:X→T)(a:X→E)(e:X→ℝ)(ee:∀x,0≤e x){L:ℝ}(lp:0≤L)
 (walls:∀w∈ws,(∀ x,‖w.normal (t x)‖≤1) ∧ ∀ x y,w.debt (t x,y)≤L*dist y (a x))
 (s:X→E×ℝ)(C b:ℝ)(cp:0≤C)(bp:0<b)
 (st:∀x,dist (s x).1 (a x)≤C*e x ∧ b*e x≤(s x).2 ∧ (s x).2≤C*e x):
 ∃F:T×(E×ℝ)→E×ℝ,Continuous F ∧ (∀t,Function.Injective (fun y=>F (t,y))) ∧
   (∀t x,F (t,(x,0))=(x,0)) ∧
   (∀h,(∀w∈ws,w.normal h=0 ∧ ∀x,w.debt (h,x)=0)→∀s,F (h,s)=s) ∧ ∀x,
   F (t x,scale (q^(ws.length+1)) (s x))=scale q (shadow ws q (t x) (s x)):=by
 induction ws generalizing s C b with
 | nil => exact ⟨Prod.snd,continuous_snd,fun _=>Function.injective_id,fun _ _=>rfl,fun _ _ _=>rfl,
                  fun x=>by simp [shadow]⟩
 | cons w ws ih =>
   let eta:=q^(ws.length+1)
   have ep:0<eta:=pow_pos qp _
   let M:=L*C/((q*eta)*b)
   have den:0<(q*eta)*b:=mul_pos (mul_pos qp ep) bp
   have mp:0≤M:=div_nonneg (mul_nonneg lp cp) den.le
   obtain ⟨unit,lip⟩:=walls w List.mem_cons_self
   have ub(x:X):w.debt (t x,(s x).1)≤M*max ((q*eta)*(s x).2) 0:=by
     have l:= (lip x (s x).1).trans (mul_le_mul_of_nonneg_left (st x).1 lp)
     have h:((q*eta)*(b*e x))≤ max ((q*eta)*(s x).2) 0:=
        (mul_le_mul_of_nonneg_left (st x).2.1 (mul_pos qp ep).le).trans (le_max_left _ _)
     have rate:M*((q*eta)*(b*e x))=L*(C*e x):=by dsimp [M];field_simp [den.ne'] <;> ring
     exact (l.trans_eq rate.symm).trans (mul_le_mul_of_nonneg_left h mp)
   let s':=fun x=>step w q (t x) (s x)
   have hst(x:X):dist (s' x).1 (a x)≤((L+2)*C)*e x ∧ (q*b)*e x≤(s' x).2 ∧ (s' x).2≤((L+2)*C)*e x:=by
     have hb:=step_bound w (t x) (s x) (a x) (ee x) qp.le qu cp lp
       ((mul_nonneg bp.le (ee x)).trans (st x).2.1) (st x).1 (st x).2.2 (unit x) (lip x _)
     refine ⟨hb.2.1,?_,hb.2.2⟩;change (q*b)*e x≤q*(s x).2+w.debt _
     rw [mul_assoc];exact (mul_le_mul_of_nonneg_left (st x).2.1 qp.le).trans (le_add_of_nonneg_right (w.nonneg _))
   obtain ⟨F,fc,fi,fb,idle,fm⟩:=ih (fun u hu=>walls _ (List.mem_cons_of_mem _ hu)) s' ((L+2)*C) (q*b)
      (mul_nonneg (by linarith) cp) (mul_pos qp bp) hst
   refine ⟨fun z=>F (z.1,advance w eta M z.1 z.2),fc.comp (continuous_fst.prodMk (advance_cont w eta M)),
      fun h=>(fi h).comp (advance_inj w ep.le mp h),fun h x=>?_ ,?_,?_⟩
   · change F (h,advance w eta M h (x,0))=(x,0)
     rw [advance_base,fb]
   · intro h all y
     obtain ⟨n,d⟩:=all w List.mem_cons_self
     change F (h,advance w eta M h y)=y
     rw [advance_idle _ _ _ _ n d mp,idle h (fun u hu=>all u (List.mem_cons_of_mem _ hu))]
   · intro x
     have scale_eq:q^((w::ws).length+1)=q*eta:=by simp [eta,pow_succ',List.length_cons]
     change F (t x,advance w eta M (t x) (scale (q^((w::ws).length+1)) (s x)))=_
     rw [scale_eq,advance_match w ep _ _ (ub x)]
     exact fm x
end FlatEar.Shadow
end

section
namespace FlatEar.Shadow
variable {T E X:Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
 [MetricSpace X] [CompactSpace X]
/-- The clamped maps themselves, not just numerical shadow coordinates,
track the entire word uniformly while fixing the complementary plane. -/
theorem physical_word (ws:List (Blade T E))(t:X→T)(ct:Continuous t)
 (x a:X→E)(xcont:Continuous x)(e:X→ℝ)(econt:Continuous e)(ee:∀p,0≤e p)
 (C:ℝ)(cp:1≤C)(hgeom:∀p,dist (x p) (a p)≤C*e p)
 {L:ℝ}(lp:0≤L)(walls:∀w∈ws,(∀p,‖w.normal (t p)‖≤1) ∧ ∀p y,w.debt (t p,y)≤L*dist y (a p))
 {ε cap:ℝ}(ep:0<ε)(small:0<cap):
 ∃q:ℝ,0<q ∧ q≤1 ∧ q<cap ∧ ∃F:T×(E×ℝ)→E×ℝ,Continuous F ∧
 (∀t,Function.Injective (fun y=>F (t,y))) ∧ (∀t z,F (t,(z,0))=(z,0)) ∧
 (∀h,(∀w∈ws,w.normal h=0 ∧ ∀z,w.debt (h,z)=0)→∀s,F (h,s)=s) ∧
 ∀p,dist (F (t p,(x p,q^(ws.length+1)*e p))) (ideal ws (t p) (x p),(0:ℝ))<ε:=by
 let s:=fun p:X=>(x p,e p)
 have sc:Continuous s:=xcont.prodMk econt
 obtain ⟨δ,dp,bd⟩:=uniform_shadow ws t s ct sc ep
 let q:=min (min cap δ) 1/2
 have qp:0<q:=half_pos (lt_min (lt_min small dp) zero_lt_one)
 have hq:q< min (min cap δ) 1:=half_lt_self (lt_min (lt_min small dp) zero_lt_one)
 have qd:q<δ:=hq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
 have qc:q<cap:=hq.trans_le ((min_le_left _ _).trans (min_le_left _ _))
 have qu:q≤1:=(hq.trans_le (min_le_right _ _)).le
 have st(p:X):dist (s p).1 (a p)≤C*e p ∧ 1*e p≤(s p).2 ∧ (s p).2≤C*e p:=
   ⟨hgeom p,by simp [s],by simpa [s] using mul_le_mul_of_nonneg_right cp (ee p)⟩
 obtain ⟨F,fc,fi,fb,idle,fm⟩:=realize ws qp qu t a e ee lp walls s C 1 (zero_le_one.trans cp) zero_lt_one st
 refine ⟨q,qp,qu,qc,F,fc,fi,fb,idle,?_⟩;intro p
 change dist (F (t p,scale (q^(ws.length+1)) (s p))) _<ε
 rw [fm p]
 exact bd q ((abs_of_nonneg qp.le).trans_lt qd) p
end FlatEar.Shadow
end

section
namespace FlatEar.Shadow
variable {E P:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
def flatSource (s:C(P,E)):C(P,E×ℝ):=s.prodMk (.const _ 0)
noncomputable def riseLayer (hold:C(E,ℝ))(d:ℝ):C(Clock×(E×ℝ),E×ℝ):=
 ⟨fun z=>(z.2.1,z.2.2+z.1.val*d*hold z.2.1),by fun_prop⟩
theorem rise_zero (hold:C(E,ℝ))(d:ℝ)(z:E×ℝ):riseLayer hold d (0,z)=z:=by
 obtain ⟨x,h⟩:=z;simp [riseLayer]
theorem rise_flat (hold:C(E,ℝ))(d:ℝ)(x:E):riseLayer hold d (1,(x,0))=(x,d*hold x):=by simp [riseLayer]
theorem rise_inj (hold:C(E,ℝ))(d:ℝ)(t:Clock):Function.Injective (fun y=>riseLayer hold d (t,y)):=by
 rintro ⟨x,h⟩ ⟨x',h'⟩ eq
 have ex:x=x':=congrArg Prod.fst eq
 subst x';have eh:=congrArg Prod.snd eq
 change h+_=h'+_ at eh;exact Prod.ext rfl (add_right_cancel eh)
theorem rise_near (hold:C(E,ℝ)){d cap:ℝ}(dp:0≤d)(small:d<cap)(t:Clock)(x:E)
 (ep:0≤hold x)(eu:hold x≤1):dist (riseLayer hold d (t,(x,0))) (x,0)<cap:=by
 change dist (x,(0:ℝ)+t.val*d*hold x) (x,0)<_
 rw [zero_add,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg _),
   abs_of_nonneg (mul_nonneg (mul_nonneg t.property.1 dp) ep)]
 exact (calc
   _ ≤ t.val*d*1:=mul_le_mul_of_nonneg_left eu (mul_nonneg t.property.1 dp)
   _ ≤ d:=by simpa using mul_le_mul_of_nonneg_right t.property.2 dp).trans_lt small
end FlatEar.Shadow
end

section
namespace FlatEar.Route
open Set FlatEar.Shadow
variable {E:Type*} [NormedAddCommGroup E]
def floor (P:Set E):C(P,E):=⟨Subtype.val,continuous_subtype_val⟩
def lift {X:Type*}[TopologicalSpace X](f:C(X,E)):C(X,E×ℝ):=f.prodMk (.const _ 0)
structure Plan (P K:Set E) where
 path:C(Clock×P,E)
 start:∀p,path (0,p)=p.val
 inside:∀t p,path (t,p)∈P
 finish:∀p,path (1,p)∈K
 lengths:∀t:Clock,∀γ:C(Clock,P),eVariationOn (fun u=>path (t,γ u)) univ=eVariationOn (fun u=>(γ u).val) univ
 layers:Tracks (lift (floor P)) (lift path)
theorem lift_splice {P:Type*}[TopologicalSpace P](A B:C(Clock×P,E)):
 lift (splice A B)=splice (lift A) (lift B):=by
 ext z <;> simp [lift,splice]
/-- The extra stationary prefix contained in a positive-height construction
changes neither the endpoint, confinement nor inextensibility. -/
noncomputable def withPrefix {P K:Set E}(k:C(Clock×P,E))
 (k0:∀p,k (0,p)=p.val)(fin:∀p,k (1,p)∈K)(inside:∀t p,k (t,p)∈P)
 (len:∀t:Clock,∀γ:C(Clock,P),eVariationOn (fun u=>k (t,γ u)) univ=eVariationOn (fun u=>(γ u).val) univ)
 (layers:Tracks (lift (floor P)) (splice ((lift (floor P)).comp ContinuousMap.snd) (lift k))):Plan P K:=by
 let idle:=(floor P).comp (ContinuousMap.snd:C(Clock×P,P))
 have seam(p:P):idle (1,p)=k (0,p):=(k0 p).symm
 refine ⟨splice idle k,fun p=>(splice_start _ _ _),?_,?_,?_,?_⟩
 · apply splice_preserves _ _ seam (fun f=>∀p,f p∈P) (fun _ p=>p.2) inside
 · intro p;rw [splice_end _ _ seam];exact fin p
 · apply splice_preserves _ _ seam (fun f=>∀γ:C(Clock,P),eVariationOn (fun u=>f (γ u)) univ=eVariationOn (fun u=>(γ u).val) univ) (fun _ _=>rfl) len
 · rw [lift_splice];exact layers
noncomputable def join {P Q K:Set E} [CompactSpace ↥P] [CompactSpace ↥Q]
 (a:Plan P Q)(b:Plan Q K)(subset:Q⊆P):Plan P K:=by
 let endpoint:C(P,Q):=⟨fun p=>⟨a.path (1,p),a.finish p⟩,(a.path.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
 let next:=changeFloor endpoint b.path
 have seam(p:P):a.path (1,p)=next (0,p):=(b.start (endpoint p)).symm
 refine ⟨splice a.path next,fun p=>(splice_start _ _ _).trans (a.start p),?_,?_,?_,?_⟩
 · apply splice_preserves _ _ seam (fun f=>∀p,f p∈P) a.inside
   exact fun t p=>subset (b.inside t (endpoint p))
 · intro p;rw [splice_end _ _ seam];exact b.finish (endpoint p)
 · apply splice_preserves _ _ seam (fun f=>∀γ:C(Clock,P),eVariationOn (fun u=>f (γ u)) univ=eVariationOn (fun u=>(γ u).val) univ) a.lengths
   intro t γ;exact (b.lengths t (endpoint.comp γ)).trans (a.lengths 1 γ)
 · rw [lift_splice]
   have b':Tracks (last (lift a.path)) (lift next):=track_floor endpoint b.layers
   apply join_tracks _ _ _ _ a.layers b'
   intro p;exact congrArg (fun z:E=>(z,(0:ℝ))) (seam p)
end FlatEar.Route
end

section
namespace FlatEar.Route
open Set
open scoped ENNReal
variable {E D:Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]
theorem scale_variation (F:E→D)(K:ℝ≥0∞)(eq:∀x y,edist (F x) (F y)=K*edist x y)(g:Clock→E):
 eVariationOn (fun t=>F (g t)) univ=K*eVariationOn g univ:=by
 simp only [eVariationOn,eq,ENNReal.mul_iSup,Finset.mul_sum]
/-- Transport through a planar similarity. The vertical charts require
only a product homeomorphism; continuity, not an isometry of that ambient
product norm, preserves the uniform noninterpenetration witnesses. -/
noncomputable def transport {P A:Set E} [CompactSpace ↥P]
 (F:E≃ₜD)(K:ℝ≥0∞)(eq:∀x y,edist (F x) (F y)=K*edist x y)(r:Plan P A):
 Plan (F '' P) (F '' A):=by
 letI:CompactSpace ↥(F '' P):=isCompact_iff_compactSpace.mp ((isCompact_iff_compactSpace.mpr (inferInstance:CompactSpace P)).image F.continuous)
 have invP(p:↥(F '' P)):F.symm p.val∈P:=by obtain ⟨x,hx,e⟩:=p.2;simpa [←e] using hx
 let back:C(↥(F '' P),P):=⟨fun p=>⟨F.symm p.val,invP p⟩,
    (F.symm.continuous.comp continuous_subtype_val).subtype_mk invP⟩
 let Z:C(Clock×↥(F '' P),D):= (⟨F,F.continuous⟩:C(E,D)).comp (changeFloor back r.path)
 refine ⟨Z,?_,?_,?_,?_,?_⟩
 · intro p;change F (r.path (0,back p))=p.val;rw [r.start];exact F.apply_symm_apply _
 · intro t p;exact ⟨r.path (t,back p),r.inside _ _,rfl⟩
 · intro p;exact ⟨r.path (1,back p),r.finish _,rfl⟩
 · intro t γ
   have h:=r.lengths t (back.comp γ)
   have u(v:Clock):F ((back (γ v)).val)=(γ v).val:=F.apply_symm_apply _
   change eVariationOn (fun v=>F (r.path (t,back (γ v)))) univ=_
   rw [scale_variation F K eq]
   change eVariationOn (fun v=>r.path (t,back (γ v))) univ=eVariationOn (fun v=>(back (γ v)).val) univ at h
   rw [h,←scale_variation F K eq];simp only [u]
 · let U:=F.prodCongr (Homeomorph.refl ℝ)
   have h:=track_coords U _ _ (track_floor back r.layers)
   have src: ((⟨U,U.continuous⟩:C(E×ℝ,D×ℝ)).comp ((lift (floor P)).comp back))=lift (floor (F '' P)):=by
     ext p
     · exact F.apply_symm_apply _
     · rfl
   rw [src] at h;exact h
end FlatEar.Route
end

section
namespace FlatEar.Support
open Set FlatEar.Route
open scoped ENNReal
noncomputable def chart:=Complex.orthonormalBasisOneI.repr.symm
noncomputable def affineC (m u:ℂ)(hu:u≠0):ℂ≃ₜℂ where
 toFun z:=m+u*z
 invFun z:=(z-m)/u
 left_inv:=by intro z;field_simp [hu] <;> ring
 right_inv:=by intro z;field_simp [hu] <;> ring
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop
theorem affine_dist (m u:ℂ)(h:u≠0)(x y:ℂ):
 dist (affineC m u h x) (affineC m u h y)=‖u‖*dist x y:=by
 rw [dist_eq_norm,dist_eq_norm]
 change ‖(m+u*x)-(m+u*y)‖=_
 rw [show (m+u*x)-(m+u*y)=u*(x-y) by ring,norm_mul]
noncomputable def frame (m u:ℂ)(hu:u≠0):P2≃ₜP2:=
 (chart.toHomeomorph.trans (affineC m u hu)).trans chart.toHomeomorph.symm
theorem frame_dist (m u:ℂ)(hu:u≠0)(x y:P2):
 dist (frame m u hu x) (frame m u hu y)=‖u‖*dist x y:=by
 change dist (chart.symm (affineC m u hu (chart x))) (chart.symm (affineC m u hu (chart y)))=_
 rw [chart.symm.isometry.dist_eq,affine_dist,chart.isometry.dist_eq]
theorem frame_edist (m u:ℂ)(hu:u≠0)(x y:P2):
 edist (frame m u hu x) (frame m u hu y)=ENNReal.ofReal ‖u‖*edist x y:=by
 rw [edist_dist,edist_dist,frame_dist,ENNReal.ofReal_mul (norm_nonneg _)]
theorem chart_axis (a b:ℝ):chart (axis a b)=(a:ℂ)+(b:ℂ)*Complex.I:=rfl
end FlatEar.Support
end

section
namespace FlatEar.Support
/-- Ordinary signed-side test, from the coordinates of the three given
vertices only (positive precisely on the left of the oriented edge AB). -/
noncomputable def side (A B C:P2):ℝ:=((chart C-chart A)/(chart B-chart A)).im
noncomputable def eMid (A B:P2):ℂ:=(chart A+chart B)/2
noncomputable def eArm (A B:P2):ℂ:=(chart B-chart A)/2
theorem arm_ne {A B:P2}(h:A≠B):eArm A B≠0:=
 div_ne_zero (sub_ne_zero.mpr (fun z=>h (chart.injective z.symm))) (by norm_num)
noncomputable def edgeF (A B:P2)(ne:A≠B):P2≃ₜP2:=frame (eMid A B) (eArm A B) (arm_ne ne)
theorem axis_eta (x:P2):axis (x 0) (x 1)=x:=by ext i;fin_cases i <;>rfl
theorem chart_im (x:P2):(chart x).im=x 1:=by
 conv_lhs=>rw [←axis_eta x,chart_axis]
 simp
theorem edge_coords {A B:P2}(ne:A≠B)(C:P2):
 chart ((edgeF A B ne).symm C)=2*((chart C-chart A)/(chart B-chart A))-1:=by
 change chart (chart.symm ((affineC (eMid A B) (eArm A B) (arm_ne ne)).symm (chart C)))=_
 rw [LinearIsometryEquiv.apply_symm_apply]
 change (chart C-eMid A B)/eArm A B=_
 have hn:chart B-chart A≠0:=sub_ne_zero.mpr (fun z=>ne (chart.injective z.symm))
 dsimp [eMid,eArm];field_simp [hn] <;> ring
theorem edge_side {A B:P2}(ne:A≠B)(C:P2):((edgeF A B ne).symm C) 1=2*side A B C:=by
 rw [←chart_im,edge_coords];simp [side,Complex.mul_im]
theorem edge_left {A B:P2}(ne:A≠B):edgeF A B ne (axis (-1) 0)=A:=by
 apply (edgeF A B ne).symm.injective
 rw [Homeomorph.symm_apply_apply]
 apply chart.injective
 rw [chart_axis,edge_coords]
 simp
theorem edge_right {A B:P2}(ne:A≠B):edgeF A B ne (axis 1 0)=B:=by
 apply (edgeF A B ne).symm.injective
 rw [Homeomorph.symm_apply_apply]
 apply chart.injective
 rw [chart_axis,edge_coords,div_self (sub_ne_zero.mpr (fun z=>ne (chart.injective z.symm)))]
 norm_num
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834 Astra3.PaperGeometry.MeshLimit
open scoped Topology
/-- Each cell chosen from an actual unprocessed disk is full-dimensional,
so no isolated zero-width band can survive as an overlap component. -/
theorem native_cells (P:Blank):∃(N:ℕ)(F:Fin N→Finset Form),
 P.region=⋃i,locus (F i) ∧ ∀i,IsCompact (locus (F i)) ∧ (locus (F i)).Nonempty ∧
 locus (F i)⊆closure (interior (locus (F i))):=by
 classical
 obtain ⟨N,v,cov,ai⟩:=regular_panels P
 let V:=fun i:Fin N=>Finset.univ.image (v i)
 have eq:∀i,(V i:Set P2)=range (v i):=by intro i;simp [V]
 choose F fe using fun i=>finite_hull_H (V i)
 have same(i):locus (F i)=triangle (v i):=by rw [fe,eq];rfl
 refine ⟨N,F,by simpa only [same] using cov,?_⟩
 intro i;rw [same]
 have inn:(interior (triangle (v i))).Nonempty:=
   interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
     ((ai i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [finrank_euclideanSpace_fin];decide))
 have cv:Convex ℝ (triangle (v i)):=convex_convexHull ..
 rw [cv.closure_interior_eq_closure_of_nonempty_interior inn]
 exact ⟨(finite_range _).isCompact_convexHull ℝ,(range_nonempty _).convexHull,subset_closure⟩
theorem active_section_bulk {T:Set P2}{W:Set ℝ}(ow:IsOpen W)
 (reg:T⊆closure (interior T))(hit:∃x∈W,∃y,axis x y∈T):
 ∃x∈W,∃s t:ℝ,s<t ∧ axis x s∈T ∧ axis x t∈T:=by
 obtain ⟨u,uw,v,uv⟩:=hit
 let S: Set P2:=(fun p:P2=>p 0) ⁻¹' W
 have op:IsOpen S:=ow.preimage (by fun_prop)
 have mem:axis u v∈S:=uw
 obtain ⟨q,qw,inside⟩:=mem_closure_iff.mp (reg uv) S op mem
 let g:=fun t:ℝ=>axis (q 0) t
 have cg:Continuous g:=by unfold g axis;fun_prop
 have gi:g (q 1)∈interior T:=by simpa only [g,axis_eta] using inside
 have near:=((isOpen_interior.preimage cg).mem_nhds gi)
 obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp near
 have test:q 1+r/2∈Metric.ball (q 1) r:=by rw [Metric.mem_ball,Real.dist_eq];simp [abs_of_pos (show 0<r/2 by linarith)];linarith
 exact ⟨q 0,qw,q 1,q 1+r/2,by linarith,interior_subset gi,interior_subset (sub test)⟩
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834
/-- A complete vertical sweep of the authentic raw region by finitely
many *positive* affine intervals, not a choice of abstract hulls. -/
theorem raw_sweep (P:Blank):∃(A:Finset Form)(C:Finset ℝ),∀W:Set ℝ,IsOpen W → IsPreconnected W → Disjoint W (C:Set ℝ) →
 ∀w∈W, (∀x∈W,∀f∈A,∀g∈A,(riseLine f w≤riseLine g w ↔ riseLine f x≤riseLine g x)) ∧
 ∃(M:ℕ)(l u:Fin M→Form),
 (∀i,l i∈A ∧ u i∈A ∧ ∀x∈W,riseLine (l i) x<riseLine (u i) x) ∧
 ∀x∈W,∀y,axis x y∈P.region ↔ ∃i,y∈Icc (riseLine (l i) x) (riseLine (u i) x):=by
 classical
 obtain ⟨N,F,cov,props⟩:=native_cells P
 let A:=Finset.univ.biUnion F
 have sub(i)(f)(hf:f∈F i):f∈A:=Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf⟩
 obtain ⟨C,events⟩:=sweep_events A
 refine ⟨A,C,?_⟩;intro W ow co dis w ww
 have ord:=fun x hx=>(events W co dis w ww x hx).1
 have sign:=fun x hx=>(events W co dis w ww x hx).2
 let Act:={i:Fin N // ∃x∈W,∃y,axis x y∈locus (F i)}
 have row(i:Act):∃l∈F i.val,∃u∈F i.val,
   (∀x∈W,riseLine l x<riseLine u x) ∧ ∀x∈W,∀y,axis x y∈locus (F i.val) ↔ y∈Icc (riseLine l x) (riseLine u x):=by
   obtain ⟨cp,ne,reg⟩:=props i.val
   obtain ⟨s,sw,a,b,ab,sa,sb⟩:=active_section_bulk ow reg i.property
   obtain ⟨l,lf,u,uf,le,eq⟩:=(select_slice (F i.val) cp ne W w ww
     (fun x hx f hf g hg=>ord x hx f (sub _ _ hf) g (sub _ _ hg))
     (fun x hx f hf=>sign x hx f (sub _ _ hf))).resolve_left (fun no=>no s sw a sa)
   have ls:=((eq s sw a).mp sa).1;have bs:=((eq s sw b).mp sb).2
   refine ⟨l,lf,u,uf,?_,eq⟩;intro x hx
   exact lt_of_not_ge (fun rev=>((ls.trans_lt (ab.trans_le bs)).not_ge
      ((ord s sw u (sub _ _ uf) l (sub _ _ lf)).mp ((ord x hx u (sub _ _ uf) l (sub _ _ lf)).mpr rev))))
 choose l lf u uf strict eq using row
 let E:=Fintype.equivFin Act
 refine ⟨ord,_,fun j=>l (E.symm j),fun j=>u (E.symm j),fun j=>⟨sub _ _ (lf _),sub _ _ (uf _),strict _⟩,?_⟩
 intro x hx y;rw [cov,mem_iUnion];constructor
 · rintro ⟨i,hi⟩
   let j:Act:=⟨i,x,hx,y,hi⟩
   exact ⟨E j,by simpa using (eq j x hx y).mp hi⟩
 · rintro ⟨j,h⟩;exact ⟨(E.symm j).val,(eq _ x hx y).mpr h⟩
end FlatEar.PolyDescription
end

section
namespace PaperLimit.Volume
open Set SimpleGraph Relation
/-- A fixed overlap component of intervals has two fixed extremal graphs
on an event-free slab. Therefore its whole material band lies exactly
between those two graphs, not just between an unspecified envelope. -/
theorem stable_band {I X:Type*} [Fintype I] [Nonempty I]
   (W:Set X)(w:X)(ww:w∈W)(lo hi:I→X→ℝ)
   (filled:∀i,∀x∈W,lo i x≤hi i x)
   (lowOrder:∀i j,lo i w≤lo j w→∀x∈W,lo i x≤lo j x)
   (highOrder:∀i j,hi i w≤hi j w→∀x∈W,hi i x≤hi j x)
   (cross:∀i j,lo i w≤hi j w→∀x∈W,lo i x≤hi j x)
   (G:SimpleGraph I)(g:G.Preconnected)
   (touch:∀i j,G.Adj i j→(Icc (lo i w) (hi i w) ∩ Icc (lo j w) (hi j w)).Nonempty):
   ∃ i j:I,∀x∈W,(⋃k,Icc (lo k x) (hi k x))=Icc (lo i x) (hi j x):=by
   classical
   obtain ⟨i,_,mi⟩:=Finset.exists_min_image Finset.univ (fun i=>lo i w) Finset.univ_nonempty
   obtain ⟨j,_,mx⟩:=Finset.exists_max_image Finset.univ (fun j=>hi j w) Finset.univ_nonempty
   refine ⟨i,j,?_⟩;intro x xw
   let F:=fun k:I=>Icc (lo k x) (hi k x)
   have li(k):lo i x≤lo k x:=lowOrder _ _ (mi k (Finset.mem_univ _)) _ xw
   have hj(k):hi k x≤hi j x:=highOrder _ _ (mx k (Finset.mem_univ _)) _ xw
   have adj:∀i j,G.Adj i j→(F i∩F j).Nonempty:=by
     intro u v e;obtain ⟨z,h1,h2⟩:=touch u v e
     refine ⟨max (lo u x) (lo v x),⟨le_max_left _ _,max_le (filled _ _ xw) (cross _ _ (h2.1.trans h1.2) _ xw)⟩,
       ⟨le_max_right _ _,max_le (cross _ _ (h1.1.trans h2.2) _ xw) (filled _ _ xw)⟩⟩
   have conn:IsPreconnected (⋃k,F k):=IsPreconnected.iUnion_of_reflTransGen (fun _=>isPreconnected_Icc)
      (fun a b=>ReflTransGen.mono (show G.Adj ≤ fun i j=>(F i∩F j).Nonempty from fun _ _ h=>adj _ _ h) a b ((G.reachable_iff_reflTransGen a b).mp (g a b)))
   apply Subset.antisymm
   · intro z hz;obtain ⟨k,hk⟩:=mem_iUnion.mp hz;exact ⟨(li k).trans hk.1,hk.2.trans (hj k)⟩
   · exact conn.ordConnected.out (mem_iUnion.mpr ⟨i,⟨le_rfl,filled _ _ xw⟩⟩)
       (mem_iUnion.mpr ⟨j,⟨filled _ _ xw,le_rfl⟩⟩)
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set SimpleGraph
variable {I X:Type*} [Fintype I]
def bandOverlap (lo hi:I→X→ℝ)(w:X):SimpleGraph I where
 Adj i j:=i≠j ∧ (Icc (lo i w) (hi i w)∩Icc (lo j w) (hi j w)).Nonempty
 symm:=⟨by rintro i j ⟨ij,v,t,s⟩;exact ⟨ij.symm,v,s,t⟩⟩
 loopless:=⟨fun i h=>h.1 rfl⟩
theorem merged_sections (W:Set X)(w:X)(ww:w∈W)(lo hi:I→X→ℝ)
 (ok:∀i,∀x∈W,lo i x≤hi i x)
 (low:∀i j,lo i w≤lo j w→∀x∈W,lo i x≤lo j x)
 (high:∀i j,hi i w≤hi j w→∀x∈W,hi i x≤hi j x)
 (cross:∀i j,∀x∈W,(lo i w≤hi j w ↔ lo i x≤hi j x)):
 let G:=bandOverlap lo hi w
 ∃l u:G.ConnectedComponent→I,
 (∀K,l K∈K ∧ u K∈K ∧ ∀x∈W,(⋃i:K,Icc (lo i.val x) (hi i.val x))=Icc (lo (l K) x) (hi (u K) x)) ∧
 (∀K T,K≠T→∀x∈W,Disjoint (Icc (lo (l K) x) (hi (u K) x)) (Icc (lo (l T) x) (hi (u T) x))):=by
 classical
 let G:=bandOverlap lo hi w
 have merged (K:G.ConnectedComponent):∃i j:K,∀x∈W,
   (⋃k:K,Icc (lo k.val x) (hi k.val x))=Icc (lo i.val x) (hi j.val x):=by
   letI:Nonempty K:=K.connected_toSimpleGraph.nonempty
   letI:Fintype K:=Fintype.ofFinite _
   exact stable_band W w ww (fun k:K=>lo k.val) (fun k:K=>hi k.val) (fun k=>ok _)
     (fun i j=>low _ _) (fun i j=>high _ _) (fun i j h x hx=>(cross _ _ x hx).mp h)
     K.toSimpleGraph K.connected_toSimpleGraph.preconnected (fun i j h=>(show i.val≠j.val ∧ _ from h).2)
 choose l u eq using merged
 refine ⟨fun K=>(l K).val,fun K=>(u K).val,fun K=>⟨(l K).property,(u K).property,eq K⟩,?_⟩
 intro K T KT x hx;rw [←eq K x hx,←eq T x hx,Set.disjoint_left]
 intro q one two
 obtain ⟨i,ii⟩:=mem_iUnion.mp one;obtain ⟨j,jj⟩:=mem_iUnion.mp two
 have ne:i.val≠j.val:=by
   intro same;apply KT;exact i.property.symm.trans ((congrArg G.connectedComponentMk same).trans j.property)
 have a:= (cross i.val j.val x hx).mpr (ii.1.trans jj.2)
 have b:= (cross j.val i.val x hx).mpr (jj.1.trans ii.2)
 have e:G.Adj i.val j.val:=⟨ne,max (lo i.val w) (lo j.val w),
   ⟨le_max_left _ _,max_le (ok _ w ww) b⟩,⟨le_max_right _ _,max_le a (ok _ w ww)⟩⟩
 exact KT (i.property.symm.trans ((SimpleGraph.ConnectedComponent.sound e.reachable).trans j.property))
end PaperLimit.Volume
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834
theorem finite_isolated_frontier {X I:Type*} [TopologicalSpace X] [Finite I]
 (S:I→Set X)(cl:∀i,IsClosed (S i))(apart:∀i j,i≠j→Disjoint (S i) (S j))(i:I):
 frontier (S i)⊆frontier (⋃j,S j):=by
 classical
 intro q h;refine ⟨closure_mono (subset_iUnion S i) h.1,?_⟩
 intro inside;apply h.2
 let T:=⋃j:{j:I // j≠i},S j.val
 have closed:IsClosed T:=isClosed_iUnion_of_finite (fun j=>cl _)
 have qi:q∈S i:=(cl i).closure_eq ▸ h.1
 have notin:q∉T:=by
   intro z;obtain ⟨j,hj⟩:=mem_iUnion.mp z
   exact disjoint_left.mp (apart i j.val j.property.symm) qi hj
 apply interior_mono (s:=(interior (⋃j,S j)) ∩ Tᶜ) (t:=S i) ?_ ?_
 · rintro p ⟨pU,pT⟩;obtain ⟨j,hj⟩:=mem_iUnion.mp (interior_subset pU)
   by_cases ji:j=i
   · simpa [ji] using hj
   · exact False.elim (pT (mem_iUnion.mpr ⟨⟨j,ji⟩,hj⟩))
 · rw [(isOpen_interior.inter closed.isOpen_compl).interior_eq]
   exact ⟨inside,notin⟩
/-- Each endpoint of a maximal fibre component is an actual boundary
point of the original sheet, not merely a vertex in its input triangulation. -/
theorem native_boundary {I:Type*} [Finite I] (P:Blank)(x:ℝ)(l u:I→ℝ)
 (le:∀i,l i≤u i)(apart:∀i j,i≠j→Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
 (sec:∀y,axis x y∈P.region ↔ ∃i,y∈Icc (l i) (u i))(i:I):
 axis x (l i)∈frontier P.region ∧ axis x (u i)∈frontier P.region:=by
 let g:=fun y=>axis x y
 have cg:Continuous g:=by unfold g axis;fun_prop
 have eq:g ⁻¹' P.region=⋃j,Icc (l j) (u j):=by ext y;exact (sec y).trans mem_iUnion.symm
 have transport:frontier (Icc (l i) (u i))⊆g ⁻¹' frontier P.region:=by
   apply Subset.trans (finite_isolated_frontier (fun j=>Icc (l j) (u j)) (fun _=>isClosed_Icc) apart i)
   rw [←eq];exact cg.frontier_preimage_subset _
 rw [frontier_Icc (le i)] at transport
 exact ⟨transport (by simp),transport (by simp)⟩
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834 PaperLimit.Volume
/-- Native event-free bands of a registered material disk. All strip-edge
corners, even on limiting critical columns, are TRUE material boundary.
Internal edges in the supplied raw triangle cover are discarded. -/
theorem native_bands (P:Blank):∃C:Finset ℝ,∀W:Set ℝ,IsOpen W → IsPreconnected W → Disjoint W (C:Set ℝ) →
 ∀w∈W,∃(N:ℕ)(L U:Fin N→Form),
 (∀i,∀x∈W,riseLine (L i) x<riseLine (U i) x) ∧
 (∀i j,i≠j→∀x∈W,Disjoint (Icc (riseLine (L i) x) (riseLine (U i) x)) (Icc (riseLine (L j) x) (riseLine (U j) x))) ∧
 (∀x∈W,∀y,axis x y∈P.region ↔ ∃i,y∈Icc (riseLine (L i) x) (riseLine (U i) x)) ∧
 (∀i,∀x∈closure W,axis x (riseLine (L i) x)∈frontier P.region ∧ axis x (riseLine (U i) x)∈frontier P.region):=by
 classical
 obtain ⟨A,C,parts⟩:=raw_sweep P
 refine ⟨C,?_⟩;intro W ow co dis w ww
 obtain ⟨ord,M,l,u,rows,sec⟩:=parts W ow co dis w ww
 let lo:=fun i:Fin M=>riseLine (l i)
 let hi:=fun i:Fin M=>riseLine (u i)
 let G:=bandOverlap lo hi w
 obtain ⟨a,b,eq,apart⟩:=merged_sections W w ww lo hi (fun i x hx=>((rows i).2.2 x hx).le)
   (fun i j h x hx=>(ord x hx _ (rows i).1 _ (rows j).1).mp h)
   (fun i j h x hx=>(ord x hx _ (rows i).2.1 _ (rows j).2.1).mp h)
   (fun i j x hx=>ord x hx _ (rows i).1 _ (rows j).2.1)
 have cover(x)(hx:x∈W)(y):axis x y∈P.region ↔ ∃K:G.ConnectedComponent,y∈Icc (lo (a K) x) (hi (b K) x):=by
   rw [sec x hx y];constructor
   · rintro ⟨i,ii⟩;let K:=G.connectedComponentMk i
     exact ⟨K,(eq K).2.2 x hx ▸ mem_iUnion.mpr ⟨(⟨i,rfl⟩:K),ii⟩⟩
   · rintro ⟨K,k⟩;rw [←(eq K).2.2 x hx] at k;obtain ⟨i,ii⟩:=mem_iUnion.mp k;exact ⟨i.val,ii⟩
 have thick (K:G.ConnectedComponent)(x)(hx:x∈W):lo (a K) x<hi (b K) x:=by
   let i:K:=⟨a K,(eq K).1⟩
   have old:=((rows (a K)).2.2 x hx)
   have inside:hi (a K) x∈Icc (lo (a K) x) (hi (b K) x):=by
     rw [←(eq K).2.2 x hx];exact mem_iUnion.mpr ⟨i,old.le,le_rfl⟩
   exact old.trans_le inside.2
 have edge(K:G.ConnectedComponent)(x)(hx:x∈W):axis x (lo (a K) x)∈frontier P.region ∧ axis x (hi (b K) x)∈frontier P.region:=
   native_boundary P x _ _ (fun j=>(thick j x hx).le) (fun i j ij=>apart i j ij x hx) (cover x hx) K
 have close (f:Form)(e:∀x∈W,axis x (riseLine f x)∈frontier P.region):
   ∀x∈closure W,axis x (riseLine f x)∈frontier P.region:=by
   apply closure_minimal (t:=(fun x=>axis x (riseLine f x)) ⁻¹' frontier P.region) e
   apply isClosed_frontier.preimage;unfold riseLine axis;fun_prop
 letI:Fintype G.ConnectedComponent:=Fintype.ofFinite _
 let E:=Fintype.equivFin G.ConnectedComponent
 refine ⟨_,fun j=>l (a (E.symm j)),fun j=>u (b (E.symm j)),fun j=>thick _,?_,?_,?_⟩
 · intro i j ij;exact apart _ _ (fun s=>ij (E.symm.injective s))
 · intro x hx y;rw [cover x hx];constructor
   · rintro ⟨K,k⟩;exact ⟨E K,by simpa using k⟩
   · rintro ⟨j,h⟩;exact ⟨E.symm j,h⟩
 · intro j x hx
   exact ⟨close _ (fun z hz=>(edge _ z hz).1) x hx,close _ (fun z hz=>(edge _ z hz).2) x hx⟩
end FlatEar.PolyDescription
end

section
namespace FlatEar.Hinge
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The actual lift is continuous on the whole ambient plane, even when
the neighboring polygon wraps around an endpoint of the shared edge. -/
theorem whole_height (T S:Set E)(tc:IsClosed T)(sc:IsClosed S)(h:C(E,ℝ))
 (edge:∀x∈T,x∈S→h x=0):∃H:C(E,ℝ),(∀x∈T,H x=h x) ∧ ∀x∈S,H x=0:=by
 classical
 let f:=fun x:E=>if x∈T then h x else 0
 have ht:∀x∈T,f x=h x:=by intro x hx;simp [f,hx]
 have hs:∀x∈S,f x=0:=by
   intro x hx;by_cases e:x∈T
   · exact (ht x e).trans (edge x e hx)
   · simp [f,e]
 have fc:ContinuousOn f (T∪S):=(h.continuous.continuousOn.congr ht).union_of_isClosed
   (continuousOn_const.congr hs) tc sc
 let F:C(↥(T∪S),ℝ):=⟨fun x=>f x.1,continuousOn_iff_continuous_restrict.mp fc⟩
 obtain ⟨H,eq⟩:=ContinuousMap.exists_restrict_eq (tc.union sc) F
 have fe(x:E)(hx:x∈T∪S):H x=f x:=congrArg (fun j:C(↥(T∪S),ℝ)=>j ⟨x,hx⟩) eq
 exact ⟨H,fun x hx=>(fe x (Or.inl hx)).trans (ht x hx),fun x hx=>(fe x (Or.inr hx)).trans (hs x hx)⟩
def fan (A B V:E):Set E:={x | ∃ l r h:ℝ,0≤l ∧ 0≤r ∧ 0≤h ∧ l+r+h=1 ∧ x=l•A+r•B+h•V}
/-- A barycentric height provides the uniform hinge gauge; the selected
anchor always lies on the finite edge, not merely on its supporting line. -/
theorem finite_anchor (A B V:E)(height:E→ℝ)
 (linear:∀l r h:ℝ,l+r+h=1→height (l•A+r•B+h•V)=h) (x:E)(hx:x∈fan A B V):
 let h:=height x
 let a:=x-h•(V-A)
 a∈segment ℝ A B ∧ 0≤h ∧ h≤1 ∧ dist x a=‖V-A‖*h:=by
 obtain ⟨l,r,h,lp,rp,hp,total,rfl⟩:=hx
 dsimp only;rw [linear _ _ _ total]
 have atedge:l•A+r•B+h•V-h•(V-A)=(l+h)•A+r•B:=by module
 refine ⟨?_,hp,by linarith,?_⟩
 · rw [atedge];exact ⟨l+h,r,add_nonneg lp hp,rp,by linarith,rfl⟩
 · rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,mul_comm]
end FlatEar.Hinge
end

section
namespace FlatEar.Hinge
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A triangle is the literal cone over its opposite edge, including both
end slices. Thus arbitrary consecutive subdivisions of one vertical side
give an exact material cover without inserting an interior vertex. -/
theorem fan_from_interval (a b d x:E) : x∈fan a b d ↔
    ∃t∈Icc (0:ℝ) 1, ∃y∈segment ℝ a b,x=(1-t) • y+t • d := by
  constructor
  · rintro ⟨l,r,h,lp,rp,hp,total,eq⟩
    have hu:h≤1:=by linarith
    refine ⟨h,⟨hp,hu⟩,?_⟩
    by_cases one:h=1
    · have l0:l=0:=by linarith
      have r0:r=0:=by linarith
      exact ⟨a,left_mem_segment ..,by simpa [one,l0,r0] using eq⟩
    have den:0<1-h:=by linarith [lt_of_le_of_ne hu one]
    let y: E:=(l/(1-h)) • a+(r/(1-h)) • b
    have ys:y∈segment ℝ a b:=⟨_,_,div_nonneg lp den.le,div_nonneg rp den.le,
      by field_simp [den.ne'];linarith,rfl⟩
    refine ⟨y,ys,?_⟩
    rw [eq];dsimp [y];rw [smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ l den.ne',mul_div_cancel₀ r den.ne']
  · rintro ⟨t,tb,_,⟨l,r,lp,rp,total,rfl⟩,rfl⟩
    refine ⟨(1-t)*l,(1-t)*r,t,mul_nonneg (sub_nonneg.mpr tb.2) lp,
      mul_nonneg (sub_nonneg.mpr tb.2) rp,tb.1,by nlinarith [congrArg (fun q:ℝ=>t*q) total],?_⟩
    rw [smul_add,smul_smul,smul_smul]
end FlatEar.Hinge
end

section
namespace PaperLimit.Volume
/-- The real part of any square root of the two-endpoint cross-product
vanishes on exactly the physical chord, even if the sheet is nonconvex.
Coordinates normalize the chord endpoints to (-1,0) and (1,0). -/
def cutProduct (z : ℂ) : ℂ := ⟨z.re^2+z.im^2-1,-2*z.im⟩
theorem root_cut {x w : ℂ} (rt : w^2=cutProduct x) :
 w.re=0 ↔ x.im=0 ∧ -1≤x.re ∧ x.re≤1 := by
 have re := congrArg Complex.re rt
 have im := congrArg Complex.im rt
 simp only [pow_two,Complex.mul_re,Complex.mul_im,cutProduct] at re im
 constructor
 · intro h
   have y : x.im=0 := by rw [h] at im;linarith
   refine ⟨y,?_,?_⟩ <;> rw [h,y] at re <;> nlinarith [sq_nonneg w.im]
 · rintro ⟨y,l,h⟩
   have k : w.re*w.im=0 := by rw [y] at im;nlinarith
   rcases mul_eq_zero.mp k with r|i
   · exact r
   · rw [i,y] at re
     nlinarith [mul_nonneg (show 0≤1-x.re by linarith) (show 0≤1+x.re by linarith),
       sq_nonneg w.re]
/-- Away from the cut a continuously chosen root cannot flip its real
sign. In particular any connected dual subcomplex avoiding the internal
edge is on just one side of the separating cut. -/
theorem root_one_side {X:Type*} [TopologicalSpace X] {S : Set X} (conn:IsPreconnected S)
 (z w : X→ℂ) (wc : ContinuousOn w S) (rt:∀p∈S,(w p)^2=cutProduct (z p))
 (away:∀p∈S,¬((z p).im=0 ∧ -1≤(z p).re ∧ (z p).re≤1)) :
 (∀p∈S,(w p).re<0) ∨ ∀p∈S,0<(w p).re := by
 by_cases neg : ∃p∈S,(w p).re<0
 · obtain ⟨a,as,an⟩:=neg
   left;intro b bs;by_contra! h
   obtain ⟨p,ps,eq⟩:=conn.intermediate_value as bs (Complex.continuous_re.comp_continuousOn wc) ⟨an.le,h⟩
   exact away p ps ((root_cut (rt p ps)).mp eq)
 · right;intro p ps
   exact lt_of_le_of_ne (le_of_not_gt (fun h=>neg ⟨p,ps,h⟩)) (fun e=>away p ps ((root_cut (rt p ps)).mp e.symm))
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
/-- Nothing singular lies at the crossing or at a reflex corner of the
raw sheet: the only two excluded points are the chosen chord endpoints. -/
theorem cutProduct_zero (z:ℂ):cutProduct z=0 ↔ z=1 ∨ z= -1 := by
 constructor
 · intro h
   have y:=congrArg Complex.im h
   have x:=congrArg Complex.re h
   change -2*z.im=0 at y
   have yy : z.im=0:=by linarith
   change z.re^2+z.im^2-1=0 at x
   have fac : (z.re-1)*(z.re+1)=0 := by rw [yy] at x;nlinarith
   rcases mul_eq_zero.mp fac with e|e
   · left;apply Complex.ext <;> simp [yy] <;> linarith
   · right;apply Complex.ext <;> simp [yy] <;> linarith
 · rintro (rfl|rfl) <;> apply Complex.ext <;> norm_num [cutProduct]
noncomputable def normChord (a b z:ℂ):ℂ:=(2*z-a-b)/(b-a)
theorem normChord_ends {a b z:ℂ}(ne:a≠b):
 cutProduct (normChord a b z)=0 ↔ z=a ∨ z=b:=by
 rw [cutProduct_zero];unfold normChord
 have d:b-a≠0:=sub_ne_zero.mpr ne.symm
 constructor
 · rintro (one|minus)
   · right;field_simp [d] at one;linear_combination one/2
   · left;field_simp [d] at minus;linear_combination minus/2
 · rintro (rfl|rfl)
   · right;field_simp [d];ring
   · left;field_simp [d];ring
end PaperLimit.Volume
end

section
namespace MeshLimit
open Set
/-- Each independent source triangle supplies three actual bounded linear
normals and affine offsets, with no unspecified planar separation theorem. -/
theorem tri_hrep (u:Fin 3→Plane) (ind:AffineIndependent ℝ u) :
    ∃ (n:Fin 3→Plane→L[ℝ]ℝ) (b:Fin 3→ℝ),∀x,x∈triangle u ↔ ∀i,b i ≤ n i x := by
  let B:AffineBasis (Fin 3) ℝ Plane:=⟨u,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [finrank_euclideanSpace_fin];decide)⟩
  let f:=fun i:Fin 3=>B.coord i
  let n:=fun i=>(f i).linear.toContinuousLinearMap
  use n, fun i=> -f i 0
  intro x
  have eq:triangle u={x | ∀ i, 0 ≤ f i x}:=B.convexHull_eq_nonneg_coord
  rw [eq];change (∀i,0 ≤ f i x) ↔ _
  have re(i):f i x=n i x+f i 0:=by
    exact congrFun (f i).decomp x
  constructor
  · intro h i;linarith [re i,h i]
  · intro h i;linarith [re i,h i]
end MeshLimit
end

section
namespace PaperLimit.Volume
open Set Filter Topology
/-- Any finite union of finite intersections of closed affine halfspaces
has an exact conical germ at x. This includes degenerate triangles; no
uniform positive angle, simple boundary, or Jordan theorem is used. -/
theorem tangent_fan {E I J:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] (n:I→E→L[ℝ]ℝ) (b:I→ℝ) (rows:J→Finset I) (x:E) :
    ∀ᶠ y in 𝓝 x,
      (∃j,∀i∈rows j,b i≤n i y) ↔
      (∃j,(∀i∈rows j,b i≤n i x) ∧ ∀i∈rows j,b i=n i x → 0 ≤ n i (y-x)) := by
  have stable (i:I) : ∀ᶠ y in 𝓝 x,
      (b i<n i x → b i<n i y) ∧ (n i x<b i → n i y<b i) := by
    by_cases h:b i<n i x
    · filter_upwards [((isOpen_lt continuous_const (n i).continuous).mem_nhds h)] with y hy
      exact ⟨fun _=>hy,fun z=>False.elim (h.asymm z)⟩
    · by_cases k:n i x<b i
      · filter_upwards [((isOpen_lt (n i).continuous continuous_const).mem_nhds k)] with y hy
        exact ⟨fun z=>False.elim (h z),fun _=>hy⟩
      · exact Eventually.of_forall (fun _=>⟨fun z=>False.elim (h z),fun z=>False.elim (k z)⟩)
  filter_upwards [eventually_all.mpr stable] with y st
  constructor
  · rintro ⟨j,h⟩;refine ⟨j,?_,?_⟩
    · intro i im;exact le_of_not_gt (fun z=>(h _ im).not_gt ((st i).2 z))
    · intro i im eq;rw [map_sub];linarith [h i im]
  · rintro ⟨j,hx,h⟩;refine ⟨j,?_⟩
    intro i im
    rcases (hx i im).lt_or_eq with lo|eq
    · exact ((st i).1 lo).le
    · have h':=h i im eq;rw [map_sub] at h';linarith
end PaperLimit.Volume
end

section
namespace MeshLimit
open Set Filter Topology PaperLimit.Volume
/-- The actual registered blank, not an assumed boundary mesh, is exactly a
closed positively homogeneous cone in a neighborhood of each material point. -/
theorem raw_cone (P:Blank) (x:Plane) : ∃ K:Set Plane, IsClosed K ∧
    (∀v:Plane,∀s:ℝ,0< s→(s•v∈K ↔ v∈K)) ∧ ∀ᶠ y in 𝓝 x,(y∈P.region ↔ y-x∈K) := by
  classical
  obtain ⟨N,u,cov,ai⟩:=regular_panels P
  choose n b rep using fun j=>tri_hrep (u j) (ai j)
  let active:=fun j:Fin N =>∀i:Fin 3,b j i ≤ n j i x
  let row:=fun j:Fin N => {v:Plane|∀i:Fin 3,b j i=n j i x → 0 ≤ n j i v}
  let K:=⋃j:Fin N,if active j then row j else ∅
  refine ⟨K,isClosed_iUnion_of_finite (fun j=>?_),?_,?_⟩
  · split_ifs
    · have eq:row j=⋂i:Fin 3,⋂ (_:b j i=n j i x),{v:Plane|0 ≤ n j i v}:=by ext v;simp [row]
      rw [eq];exact isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_le continuous_const (n j i).continuous
    · exact isClosed_empty
  · intro v s sp
    have sc(j:Fin N):s•v∈row j ↔ v∈row j:=by
      change (∀i, _ → 0 ≤ n j i (s•v)) ↔ _
      simp [row,map_smul,smul_eq_mul,sp,sp.le]
    simp only [K,mem_iUnion];apply exists_congr;intro j;split_ifs
    · exact sc j
    · rfl
  · have one(j:Fin N):∀ᶠ y in 𝓝 x,
        (∀i:Fin 3,b j i ≤ n j i y) ↔ active j ∧ y-x∈row j:=by
      simpa [active,row] using tangent_fan (n j) (b j) (fun _:Unit=>Finset.univ) x
    filter_upwards [eventually_all.mpr one] with y st
    rw [cov];simp only [K,mem_iUnion];apply exists_congr;intro j
    rw [rep,st];by_cases a:active j <;> simp [a]
end MeshLimit
end

section
namespace PaperLimit.Volume
open Set Topology
/-- If every sector is represented arbitrarily near a material point and a
punctured local chart maps continuously to its link, the actual polygonal
disk condition rules out any disconnected brush of sectors. -/
theorem connected_link {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (basis:PuncturedBasis X) (x:X) (U:Set X) (hood:U∈𝓝 x)
    (link:Set Y) (dir:X→Y) (cont:ContinuousOn dir (U \ {x}))
    (into:MapsTo dir (U \ {x}) link)
    (all:∀u∈link,∀V∈𝓝 x,∃p∈V,p≠x ∧ dir p=u) : IsPreconnected link := by
  obtain ⟨V,hV,sub,conn⟩:=basis x U hood
  have sm:V \ {x}⊆U \ {x}:=sdiff_subset_sdiff_left sub
  have e:dir '' (V \ {x})=link:=by
    apply Subset.antisymm
    · exact (into.mono_left sm).image_subset
    · intro u hu;obtain ⟨p,pv,px,pu⟩:=all u hu V hV
      exact ⟨p,⟨pv,px⟩,pu⟩
  exact e ▸ conn.image dir (cont.mono sm)
/-- An ordinary real angular chart on the complement of a missing direction
turns the compact connected finite fan into one closed interval of angles,
including a possible reflex wedge. -/
theorem chart_interval {Y:Type*} [TopologicalSpace Y] (link:Set Y) (ang:Y→ℝ)
    (conn:IsPreconnected link) (cp:IsCompact link) (ne:link.Nonempty)
    (cont:ContinuousOn ang link) :
    ∃a b:ℝ, a≤b ∧ ang '' link=Icc a b := by
  have cc:=cp.image_of_continuousOn cont
  have c:=conn.image ang cont
  obtain ⟨a,ma,mn⟩:=cc.exists_isLeast (ne.image _)
  obtain ⟨b,mb,mx⟩:=cc.exists_isGreatest (ne.image _)
  exact ⟨a,b,mn mb,Subset.antisymm (fun u hu=>⟨mn hu,mx hu⟩) (c.ordConnected.out ma mb)⟩
end PaperLimit.Volume
end

section
namespace MeshLimit
open Set Filter Topology Metric PaperLimit.Volume
/-- The spherical cross-section of an honest conical germ on the registered
sheet is connected, even at a corner or seam shared by many input triangles.
The sphere is used in the ordinary raw plane; no intrinsic metric claim. -/
theorem raw_link (P:Blank) (x:P.region) (K:Set Plane)
    (sc:∀v:Plane,∀s:ℝ,0< s→(s•v∈K ↔ v∈K))
    (germ:∀ᶠ y in 𝓝 x.val,(y∈P.region ↔ y-x.val∈K)) :
    IsPreconnected {u:Plane|u∈K ∧ ‖u‖=1}:=by
  obtain ⟨r,rp,exactK⟩:=Metric.mem_nhds_iff.mp germ
  let U:=Metric.ball x r
  let d:=fun y:P.region=>y.val-x.val
  let dir:=fun y:P.region=>‖d y‖⁻¹•d y
  have cd:Continuous d:=continuous_subtype_val.sub continuous_const
  have nz(y:P.region)(hy:y≠x):d y≠0:=sub_ne_zero.mpr (fun z=>hy (Subtype.ext z))
  apply connected_link (actual_raw_basis P) x U (Metric.ball_mem_nhds x rp) _ dir
  · intro y hy
    exact ((cd.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (nz y hy.2))).smul cd.continuousAt).continuousWithinAt
  · rintro y ⟨hr,ne⟩
    have mem:d y∈K:=(exactK (show y.val∈Metric.ball x.val r from hr)).mp y.2
    have hn:=norm_pos_iff.mpr (nz y ne)
    exact ⟨(sc (d y) _ (inv_pos.mpr hn)).mpr mem,by simp [dir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']⟩
  · intro u hu V hv
    obtain ⟨δ,dp,bd⟩:=Metric.mem_nhds_iff.mp hv
    let t:=min r δ/2
    have tp:0<t:=by dsimp [t];positivity
    have tr:t<r:=by dsimp [t];linarith [min_le_left r δ,lt_min rp dp]
    have td:t<δ:=by dsimp [t];linarith [min_le_right r δ,lt_min rp dp]
    let y:=x.val+t•u
    have sy:y-x.val=t•u:=by simp [y]
    have disty:dist y x.val=t:=by rw [dist_eq_norm,sy,norm_smul,Real.norm_eq_abs,abs_of_pos tp,hu.2,mul_one]
    have yp:y∈P.region:=(exactK (show dist y _<r by rwa [disty])).mpr (sy ▸ (sc u t tp).mpr hu.1)
    let p:P.region:=⟨y,yp⟩
    have distp:dist p x=t:=disty
    refine ⟨p,bd (show dist p x<δ by rwa [distp]),?_,?_⟩
    · intro eq;rw [eq,dist_self] at distp;linarith
    · change ‖y-x.val‖⁻¹•(y-x.val)=u
      rw [←dist_eq_norm,disty,sy,smul_smul,inv_mul_cancel₀ tp.ne',one_smul]
end MeshLimit
end

section
namespace MeshLimit
open Set Filter Topology Metric PaperLimit.Volume
/-- A raw sheet never reduces locally to a single direction. If there
were at most one unit ray, the scalar radius would continuously separate
an open set in the registered topological disk. -/
theorem raw_link_nontrivial (P:Blank) (x:P.region) (K:Set Plane)
    (sc:∀v:Plane,∀s:ℝ,0< s→(s•v∈K ↔ v∈K))
    (germ:∀ᶠ y in 𝓝 x.val,(y∈P.region ↔ y-x.val∈K)) :
    ({u:Plane|u∈K ∧ ‖u‖=1}:Set Plane).Nontrivial:=by
  by_contra fail
  have one:=Set.not_nontrivial_iff.mp fail
  obtain ⟨r,rp,exactK⟩:=Metric.mem_nhds_iff.mp germ
  let U:=Metric.ball x r
  let d:=fun y:P.region=>y.val-x.val
  let rad:=fun y:P.region=>‖d y‖
  have cd:Continuous rad:=(continuous_subtype_val.sub continuous_const).norm
  apply no_raw_open_line P U Metric.isOpen_ball ⟨x,Metric.mem_ball_self rp⟩ rad cd.continuousOn
  intro y yb z zb eq
  have normalized(w:P.region)(wb:w∈U)(pos:0<rad w):
      ‖d w‖⁻¹•d w∈{u:Plane|u∈K ∧ ‖u‖=1}:=by
    exact ⟨(sc (d w) _ (inv_pos.mpr pos)).mpr ((exactK (show w.val∈Metric.ball x.val r from wb)).mp w.property),
      by simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),show ‖d w‖≠0 from pos.ne']⟩
  have same:d y=d z:=by
    by_cases zero:rad y=0
    · have a:d y=0:=norm_eq_zero.mp zero
      have b:d z=0:=norm_eq_zero.mp (eq.symm.trans zero)
      exact a.trans b.symm
    · have yp:0<rad y:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
      have zp:0<rad z:=eq ▸ yp
      have h:=one (normalized y yb yp) (normalized z zb zp)
      change (rad y)⁻¹•d y=(rad z)⁻¹•d z at h
      rw [←eq] at h
      simpa [smul_smul,zero] using congrArg (fun v:Plane=>rad y•v) h
  apply Subtype.ext;exact sub_left_inj.mp same
end MeshLimit
end

section
namespace PaperLimit.Volume
open Set
/-- In a circle chart with its missing point at (-1,0), a compact
nonsingleton connected arc is defined by ONE chord support, even for
a reflex angle. No angle branches or polygon edge orientations. -/
theorem chord (a b X Y:ℝ)(ab:a≤b)(circle:X^2+Y^2=1) :
   (1-a*b)*X+(a+b)*Y ≥ 1+a*b ↔ X≠-1 ∧ Y/(1+X)∈Icc a b:=by
  by_cases miss:X=-1
  · subst X;have yy:Y=0:=by nlinarith [sq_nonneg Y]
    simp [yy];linarith
  · have sign:0<1+X:=by
      by_contra! h
      apply miss
      nlinarith [sq_nonneg Y,sq_nonneg (X+1)]
    let t:=Y/(1+X)
    have yt:t*(1+X)=Y:=div_mul_cancel₀ _ sign.ne'
    have rule:(1+X)*((1-a*b)*X+(a+b)*Y-(1+a*b))=
          -((Y-a*(1+X))*(Y-b*(1+X))):=by
      nlinarith only [circle,congrArg (fun z:ℝ=>a*b*z) circle]
    have eq:((1-a*b)*X+(a+b)*Y-(1+a*b))=(1+X)*(t-a)*(b-t):=by
      apply mul_left_cancel₀ sign.ne';rw [rule]
      linear_combination (Y + (1+X)*t-(a+b)*(1+X))*yt
    rw [and_iff_right miss]
    change _ ↔ a ≤ t ∧ t ≤ b
    conv_lhs => change (1+a*b) ≤ (1-a*b)*X+(a+b)*Y;rw [←sub_nonneg,eq,mul_assoc,mul_nonneg_iff_of_pos_left sign]
    exact ⟨fun h=>by rcases mul_nonneg_iff.mp h with hh|hh <;> constructor <;> linarith [hh.1,hh.2],
      fun h=>mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)⟩
theorem chord_nondegenerate (a b:ℝ)(ab:a<b) :
    (1+a*b)^2<(1-a*b)^2+(a+b)^2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr ab)]
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set
/-- Explicit inverse to the real angular chart on the unit circle minus -1. -/
theorem stereo_pair (X Y:ℝ)(circle:X^2+Y^2=1)(away:X≠-1):
   let t:=Y/(1+X)
   X=(1-t^2)/(1+t^2) ∧ Y=2*t/(1+t^2):=by
   dsimp only
   have n:1+X≠0:=by intro h;apply away;linarith
   have nn:1+(Y/(1+X))^2≠0:=by positivity
   constructor
   · apply (eq_div_iff nn).mpr;field_simp
     linear_combination (1+X)*circle
   · apply (eq_div_iff nn).mpr;field_simp
     linear_combination Y*circle
noncomputable def stereo (z:ℂ):ℝ:=z.im/(1+z.re)
theorem unit_xy (z:ℂ)(h:‖z‖=1):z.re^2+z.im^2=1:=by
  have v:=Complex.normSq_eq_norm_sq z
  rw [h] at v;simpa [Complex.normSq_apply,pow_two] using v
theorem away_left (z:ℂ)(h:‖z‖=1)(miss:z≠-1):z.re≠-1:=by
  intro hr;have p:=unit_xy z h
  have hi:z.im=0:=by rw [hr] at p;nlinarith [sq_nonneg z.im]
  apply miss;apply Complex.ext <;> simp [hr,hi]
theorem stereo_unique {z w:ℂ}(z1:‖z‖=1)(w1:‖w‖=1)(zn:z≠-1)(wn:w≠-1)
   (eq:stereo z=stereo w):z=w:=by
  obtain ⟨zr,zi⟩:=stereo_pair _ _ (unit_xy z z1) (away_left _ z1 zn)
  obtain ⟨wr,wi⟩:=stereo_pair _ _ (unit_xy w w1) (away_left _ w1 wn)
  change z.im/(1+z.re)=w.im/(1+w.re) at eq
  apply Complex.ext
  · exact zr.trans ((congrArg (fun t:ℝ=>(1-t^2)/(1+t^2)) eq).trans wr.symm)
  · exact zi.trans ((congrArg (fun t:ℝ=>2*t/(1+t^2)) eq).trans wi.symm)
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set
/-- Every compact connected nonsingleton unit-circle set avoiding -1
is cut out on the circle by a single closed chord, with strict inward gain. -/
theorem circle_support (S:Set ℂ)(comp:IsCompact S)(conn:IsPreconnected S)
    (wide:S.Nontrivial)(unit:∀z∈S,‖z‖=1)(miss:(-1:ℂ)∉S) :
    ∃ (L:ℂ→L[ℝ]ℝ) (u:ℂ) (c:ℝ),‖u‖=1 ∧ |c| < L u ∧
       ∀ z:ℂ,‖z‖=1 → (z∈S ↔ c ≤ L z) := by
   have away(z)(zs:z∈S):z≠-1:=fun h=>miss (h ▸ zs)
   have cont:ContinuousOn stereo S:=Complex.continuous_im.continuousOn.div
     (continuous_const.add Complex.continuous_re).continuousOn
     (fun z hz h=>away_left z (unit _ hz) (away _ hz) (by linarith))
   obtain ⟨a,b,ab,img⟩:=chart_interval S stereo conn comp wide.nonempty cont
   have strict:a<b:=by
     apply ab.lt_of_ne
     intro eq;obtain ⟨z,sz,w,sw,nw⟩:=wide
     have tz:=img.subset (mem_image_of_mem stereo sz)
     have tw:=img.subset (mem_image_of_mem stereo sw)
     exact nw (stereo_unique (unit _ sz) (unit _ sw) (away _ sz) (away _ sw)
       (by have :=tz.1;have :=tz.2;have :=tw.1;have :=tw.2;linarith))
   let L:ℂ→L[ℝ]ℝ := (1-a*b)•Complex.reCLM+(a+b)•Complex.imCLM
   let v:ℂ:=⟨1-a*b,a+b⟩
   have sq:‖v‖^2=(1-a*b)^2+(a+b)^2:=by
     rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];change (1-a*b)*(1-a*b)+(a+b)*(a+b)=_;ring
   have gain:|1+a*b|<‖v‖:=by
     have s:=chord_nondegenerate _ _ strict
     exact (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rwa [sq_abs,sq])
   have vp:0<‖v‖:=(abs_nonneg _).trans_lt gain
   have lv:L v=‖v‖^2:=by simp [L,v,sq,pow_two]
   refine ⟨L,‖v‖⁻¹•v,1+a*b,by simp [norm_smul,vp.ne'],?_,?_⟩
   · rw [map_smul,smul_eq_mul,lv,pow_two,←mul_assoc,inv_mul_cancel₀ vp.ne',one_mul];exact gain
   · intro z hz
     change z∈S ↔ (1-a*b)*z.re+(a+b)*z.im ≥ 1+a*b
     rw [chord a b z.re z.im ab (unit_xy z hz)]
     constructor
     · intro zs;exact ⟨away_left z hz (away _ zs),img.subset (mem_image_of_mem stereo zs)⟩
     · rintro ⟨xr,t⟩;obtain ⟨w,ws,eq⟩:=img.symm.subset t
       have zn:z≠-1:=fun h=>xr (by simp [h])
       exact stereo_unique (unit _ ws) hz (away _ ws) zn eq ▸ ws
end PaperLimit.Volume
end

section
namespace MeshLimit
open Set Metric Filter Topology
/-- The angular support test on the circle is equivalent to a homogeneous
norm inequality on all vectors, INCLUDING the original vertex. -/
theorem recover_cone (K:Set Plane)(zero:(0:Plane)∈K)
  (sc:∀v:Plane,∀s:ℝ,0< s→(s•v∈K ↔ v∈K))
  (L:Plane→L[ℝ]ℝ)(c:ℝ)
  (on:∀u:Plane,‖u‖=1→(u∈K ↔ c ≤ L u)):
  ∀v:Plane,v∈K ↔ c*‖v‖ ≤ L v:=by
  intro v;by_cases eq:v=0
  · simpa [eq] using zero
  · have vp:=norm_pos_iff.mpr eq
    let u:=‖v‖⁻¹•v
    have unit:‖u‖=1:=by simp [u,norm_smul,vp.ne']
    have mult:(L u)*‖v‖=L v:=by simp [u,smul_eq_mul,←mul_assoc,mul_comm,mul_left_comm,vp.ne']
    have rep:=sc v _ (inv_pos.mpr vp)
    change u∈K ↔ v∈K at rep
    rw [←rep,on _ unit,←mult,mul_le_mul_iff_of_pos_right vp]
theorem missing_if_boundary (P:Blank) (x:P.region)(notin:x.val∉interior P.region)
    (K:Set Plane)(sc:∀v:Plane,∀s:ℝ,0< s→(s•v∈K ↔ v∈K))
    (germ:∀ᶠ y in 𝓝 x.val,(y∈P.region ↔ y-x.val∈K)) : ∃w:Plane,‖w‖=1 ∧ w∉K :=by
  by_contra! h
  have zero:(0:Plane)∈K:=by simpa using germ.self_of_nhds.mp x.property
  have all(v:Plane):v∈K:=by
    by_cases z:v=0
    · simpa [z] using zero
    · have vp:=norm_pos_iff.mpr z
      exact (sc v _ (inv_pos.mpr vp)).mp (h _ (by simp [norm_smul,vp.ne']))
  apply notin;rw [mem_interior_iff_mem_nhds]
  filter_upwards [germ] with y eq;exact eq.mpr (all _)
end MeshLimit
end

section
namespace MeshLimit
open Set Metric
/-- Rotate coordinates so that any chosen omitted direction has coordinate
-1 on the ordinary complex unit circle. -/
theorem missing_frame (w:Plane)(hw:‖w‖=1) :
   ∃ F:Plane≃ₗᵢ[ℝ]ℂ,F w=-1:=by
  let G:=Complex.orthonormalBasisOneI.repr.symm
  have hn:‖G w‖=1:=(G.norm_map w).trans hw
  let e:Circle:=⟨G w,mem_sphere_zero_iff_norm.mpr hn⟩
  let R:=_root_.rotation (-(e⁻¹))
  refine ⟨G.trans R,?_⟩
  change (-(e⁻¹):Circle)*(e:ℂ)=(-1:ℂ)
  simp
end MeshLimit
end

section
namespace MeshLimit
open Set Filter Topology Metric PaperLimit.Volume
/-- Obtain a quantitative, inward-oriented conical germ DIRECTLY from the
registered polygonal-disk hypotheses. The functional may orient a reflex
sector; no boundary parametrization or manifold-with-corners axiom. -/
theorem actual_support (P:Blank)(x:P.region)(boundary:x.val∉interior P.region) :
  ∃ (L:Plane→L[ℝ]ℝ) (u:Plane) (c:ℝ),‖u‖=1 ∧ |c| < L u ∧
    ∀ᶠ y in 𝓝 x.val,(y∈P.region ↔ c*‖y-x.val‖ ≤ L (y-x.val)) :=by
  obtain ⟨K,closed,sc,germ⟩:=raw_cone P x.val
  let S: Set Plane:={z:Plane|z∈K ∧ ‖z‖=1}
  obtain ⟨w,un,miss⟩:=missing_if_boundary P x boundary K sc germ
  obtain ⟨F,fw⟩:=missing_frame w un
  have sm:IsCompact S:=by
    have eq:S=sphere (0:Plane) 1 ∩ K:=by ext v;simp [S,mem_sphere_zero_iff_norm,and_comm]
    rw [eq];exact (isCompact_sphere _ _).inter_right closed
  have cm:∀z∈F '' S,‖z‖=1:=by rintro z ⟨v,hv,rfl⟩;simpa using hv.2
  have om:-1∉F '' S:=by
    rintro ⟨v,hv,eq⟩;exact miss ((F.injective (eq.trans fw.symm)) ▸ hv.1)
  obtain ⟨M,v,c,uv,gain,support⟩:=circle_support (F '' S) (sm.image F.continuous)
    ((raw_link P x K sc germ).image F F.continuous.continuousOn)
    ((raw_link_nontrivial P x K sc germ).image F.injective) cm om
  let L:=M.comp F.toContinuousLinearEquiv.toContinuousLinearMap
  have on(u:Plane)(hu:‖u‖=1):u∈K ↔ c ≤ L u:=by
    have hh:u∈K ↔ F u∈F '' S:=by
      constructor
      · intro h;exact mem_image_of_mem _ (show u∈S from ⟨h,hu⟩)
      · rintro ⟨q,hq,eq⟩;exact F.injective eq ▸ hq.1
    exact hh.trans (support (F u) (by simpa using hu))
  have zero:(0:Plane)∈K:=by simpa using germ.self_of_nhds.mp x.property
  refine ⟨L,F.symm v,c,by simpa using uv,by simpa [L] using gain,?_⟩
  filter_upwards [germ] with y eq;exact eq.trans (recover_cone K zero sc L c on _)
end MeshLimit
end

section
namespace PaperLimit.Volume
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A positive translation toward the chord normal sends even a reflex
closed wedge strictly into itself. The strict normal gain exceeds the
Lipschitz variation of its possibly signed radial term. -/
theorem chord_push (L:E→L[ℝ]ℝ) (u v:E) (c h:ℝ) (unit:‖u‖=1)
    (margin:|c| < L u) (hp:0<h) (old:c*‖v‖ ≤ L v) :
    c*‖v+h•u‖ < L (v+h•u) := by
  have delta:|‖v+h•u‖-‖v‖| ≤ h:=by
    have := abs_norm_sub_norm_le (v+h•u) v
    simpa [norm_smul,unit,Real.norm_eq_abs,abs_of_pos hp] using this
  have c1:=le_abs_self (c*(‖v+h•u‖-‖v‖))
  rw [abs_mul] at c1
  have c2:=mul_le_mul_of_nonneg_left delta (abs_nonneg c)
  rw [map_add,map_smul,smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_right margin hp]
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set Metric
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def tent (x:E) (r:ℝ)(y:E):ℝ:=max (r-dist y x) 0
theorem tent_lip(x:E)(r:ℝ):LipschitzWith 1 (tent x r):=by
  apply LipschitzWith.max_const
  apply LipschitzWith.mk_one
  intro y z;rw [Real.dist_eq]
  have h:=dist_dist_dist_le_left y z x
  rw [show r-dist y x-(r-dist z x)=dist z x-dist y x by ring,abs_sub_comm]
  simpa only [Real.dist_eq] using h
noncomputable def shift (x:E)(r s:ℝ)(u:E)(y:E):E:=y+(s*tent x r y)•u
theorem shift_injective (x:E)(r s:ℝ)(u:E)(sp:0 ≤ s)(small:s*‖u‖<1) :
    Function.Injective (shift x r s u) := by
  intro y z eq;by_contra ne
  have v: y-z=(s*(tent x r z-tent x r y))•u:=by
    change y+_•u=z+_•u at eq
    rw [mul_sub,sub_smul,sub_eq_sub_iff_add_eq_add];simp only [add_comm] at eq ⊢;exact eq
  have once:‖y-z‖=s*|tent x r z-tent x r y| * ‖u‖:=by
    conv_lhs=>rw [v]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg sp]
  have b:|tent x r z-tent x r y| ≤ ‖y-z‖:=by
    simpa [Real.dist_eq,dist_eq_norm,abs_sub_comm,norm_sub_rev] using (tent_lip x r).dist_le_mul z y
  have pp:0<‖y-z‖:=norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  nlinarith [mul_le_mul_of_nonneg_right b (mul_nonneg sp (norm_nonneg u)),
    mul_lt_mul_of_pos_right small pp]
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set Metric
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def tentMap(x:E)(r s:ℝ)(u:E):C(E,E):=⟨shift x r s u,continuous_id.add
       ((continuous_const.mul (tent_lip x r).continuous).smul continuous_const)⟩
theorem tent_fixed(x u y:E)(r s:ℝ)(h:y∉ball x r):tentMap x r s u y=y:=by
  have bound:r ≤ dist y x:=le_of_not_gt h
  change shift x r s u y=y
  simp [shift,tent,max_eq_right (sub_nonpos.mpr bound)]
theorem tent_distance(x u y:E)(r s:ℝ)(sp:0 ≤ s)(unit:‖u‖=1):
    dist (tentMap x r s u y) y=s*tent x r y:=by
  rw [dist_eq_norm];change ‖y+_•u-y‖=_
  rw [add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_nonneg]
  exact mul_nonneg sp (le_max_right _ _)
theorem tent_bound(x y:E)(r:ℝ)(rp:0≤r):tent x r y≤r:=
  max_le (sub_le_self _ dist_nonneg) rp
end PaperLimit.Volume
end

section
namespace ChartZoom.Roll
open Set Topology
/-- Each bump either captures a raw boundary point into the actual
interior or leaves that point exactly as it was. This removes any need
to agree on a single global set of oriented walls between patches. -/
def LocalCapture (P:Blank) (C U:Set Plane):Prop:=
 ∀ε:ℝ,0<ε→ ∃ T:C(Plane,Plane),Function.Injective T ∧ (∀x∈C,T x=x) ∧
   (∀x∈P.region,T x=x ∨ T x∈interior P.region) ∧
   (∀x∈P.region∩U,T x∈interior P.region) ∧ ∀x,dist (T x) x≤ε
theorem compose_captures {P:Blank} (C:Set Plane) {I:Type*} (U:I→Set Plane)
   (one:∀i,LocalCapture P C (U i)) (ε:ℝ) (ep:0<ε) (J:Finset I) :
   ∃ T:C(Plane,Plane),Function.Injective T ∧ (∀x∈C,T x=x) ∧
     (∀x∈P.region,T x=x ∨ T x∈interior P.region) ∧
     (∀i∈J,∀x∈P.region∩U i,T x∈interior P.region) ∧
     ∀x,dist (T x) x≤(J.card:ℝ)*ε := by
   classical
   induction J using Finset.induction_on with
   | empty =>
     exact ⟨ContinuousMap.id Plane,Function.injective_id,fun _ _=>rfl,fun _ _=>Or.inl rfl,
       by simp,by simp⟩
   | @insert j J notin ih =>
     obtain ⟨f,fi,fc,fa,ff,fd⟩:=ih
     obtain ⟨g,gi,gc,ga,gg,gd⟩:=one j ε ep
     have preserve(y)(hy:y∈interior P.region):g y∈interior P.region:=by
       rcases ga y (interior_subset hy) with eq|hit
       · simpa only [eq] using hy
       · exact hit
     refine ⟨g.comp f,gi.comp fi,fun x xc=>by simp [fc x xc,gc x xc],?_,?_,?_⟩
     · intro x xp;rcases fa x xp with eq|hit
       · simpa only [ContinuousMap.comp_apply,eq] using ga x xp
       · exact Or.inr (preserve _ hit)
     · intro i im x xp;rcases Finset.mem_insert.mp im with rfl|old
       · rcases fa x xp.1 with eq|hit
         · simpa only [ContinuousMap.comp_apply,eq] using gg x xp
         · exact preserve _ hit
       · exact preserve _ (ff _ old x xp)
     · intro x;rw [Finset.card_insert_of_notMem notin,Nat.cast_succ];change dist (g (f x)) x≤_
       nlinarith [dist_triangle (g (f x)) (f x) x,gd (f x),fd x]
theorem inset_from_local {P:Blank} (C:Set Plane)
    (localData:∀x∈P.region,∃U:Set Plane,IsOpen U ∧ x∈U ∧ LocalCapture P C U) :
    PushInside P C:=by
  classical
  obtain ⟨disk⟩:=P.disk
  have cp:IsCompact P.region:=isCompact_iff_compactSpace.mpr disk.symm.compactSpace
  choose U op own single using fun x:P.region=>localData x.val x.2
  obtain ⟨I,all⟩:=cp.elim_finite_subcover U op (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,own ⟨x,hx⟩⟩)
  intro η ηp
  let ε:=η/((I.card:ℝ)+1)
  have ep:0<ε:=by dsimp [ε];positivity
  have small:(I.card:ℝ)*ε<η:=by
    have m:0<(I.card:ℝ)+1:=by positivity
    dsimp [ε];rw [←mul_div_assoc];apply (div_lt_iff₀ m).mpr;nlinarith
  obtain ⟨T,inj,fix,_,hit,near⟩:=compose_captures C U single ε ep I
  let V:=T ⁻¹' interior P.region
  have sub:P.region⊆V:=by
    intro x xp;obtain ⟨i,ii⟩:=mem_iUnion.mp (all xp)
    obtain ⟨im,um⟩:=mem_iUnion.mp ii;exact hit i im x ⟨xp,um⟩
  let φ:C(V,P.region):=⟨fun x=>⟨T x.val,interior_subset x.2⟩,
    (T.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨V,isOpen_interior.preimage T.continuous,sub,φ,fun x y eq=>Subtype.ext (inj (congrArg Subtype.val eq)),
    fun x => x.2,fun x xc=>fix _ xc,fun p _=>(near p.val).trans_lt small⟩
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Metric Topology PaperLimit.Volume
/-- Each true chordal germ produces a compactly supported planar bump,
including a reflex corner; it fixes exactly every uncaptured raw point. -/
theorem capture_chord (P:Blank)(C:Set Plane)(x u:Plane)(r c:ℝ)(L:Plane→L[ℝ]ℝ)
   (rp:0<r) (unit:‖u‖=1) (gain:|c| < L u)
   (guard:Disjoint (ball x r) C)
   (chart:∀y∈ball x (2*r), y∈P.region ↔ c*‖y-x‖ ≤ L (y-x)) :
   LocalCapture P C (ball x r):=by
   intro ε ep
   let s:=min (1/2:ℝ) (ε/(r+1))
   have sp:0< s:=by dsimp [s];positivity
   have sl:s≤1/2:=min_le_left _ _
   have sml:s*(r+1)≤ε:=(le_div_iff₀ (by linarith:0<r+1)).mp (min_le_right _ _)
   let T:=tentMap x r s u
   have bnd(y):s*tent x r y ≤ s*r:=mul_le_mul_of_nonneg_left (tent_bound x y r rp.le) sp.le
   have hit(y)(yp:y∈P.region)(yb:y∈ball x r):T y∈interior P.region:=by
     have yr:dist y x<r:=yb
     have span:dist (T y) y<r:=by
       change dist (tentMap x r s u y) y<r
       rw [tent_distance x u y r s sp.le unit]
       exact (bnd y).trans_lt ((mul_lt_mul_of_pos_right (show s<1 by linarith only [sl]) rp).trans_eq (one_mul r))
     have tz:T y∈ball x (2*r):=by change dist (T y) x<2*r;linarith [dist_triangle (T y) y x]
     have hlt:c*‖T y-x‖<L (T y-x):=by
       have h:0< s*tent x r y:=mul_pos sp ((sub_pos.mpr yr).trans_le (le_max_left _ _))
       have eq:T y-x=(y-x)+(s*tent x r y)•u:=by change y+_•u-x=_;abel
       rw [eq];exact chord_push L u (y-x) c _ unit gain h ((chart y (yr.trans (by linarith))).mp yp)
     let W:=ball x (2*r) ∩ {v:Plane|c*‖v-x‖<L (v-x)}
     have op:IsOpen W:=isOpen_ball.inter (isOpen_lt
       (continuous_const.mul (continuous_id.sub continuous_const).norm) (L.continuous.comp (continuous_id.sub continuous_const)))
     exact interior_maximal (fun y hy=>(chart _ hy.1).mpr hy.2.le) op ⟨tz,hlt⟩
   refine ⟨T,shift_injective x r s u sp.le (by rw [unit,mul_one];linarith),?_,?_,?_,?_⟩
   · intro q qc;exact tent_fixed x u q r s (fun h=>Set.disjoint_left.mp guard h qc)
   · intro q qp;by_cases h:q∈ball x r
     · exact Or.inr (hit q qp h)
     · exact Or.inl (tent_fixed x u q r s h)
   · intro q qp;exact hit q qp.1 qp.2
   · intro q;change dist (tentMap x r s u q) q≤ε
     rw [tent_distance x u q r s sp.le unit];exact (bnd q).trans ((mul_le_mul_of_nonneg_left (by linarith:r≤r+1) sp.le).trans sml)
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Filter Topology Metric PaperLimit.Volume
/-- Every actual polygonal disk admits arbitrarily small inward planar
embeddings fixing any prescribed closed packet strictly inside. Finite
triangle cover plus the abstract closed-square homeomorphism are sufficient. -/
theorem inset_from_raw (P:Blank) (C:Set Plane) (cc:IsClosed C) (ci:C⊆interior P.region) :
    PushInside P C:=by
  apply inset_from_local
  intro x xp
  by_cases bulk:x∈interior P.region
  · refine ⟨interior P.region,isOpen_interior,bulk,?_⟩
    intro ε ep;exact ⟨ContinuousMap.id Plane,Function.injective_id,fun _ _=>rfl,fun _ _=>Or.inl rfl,
      fun _ h=>h.2,fun _=>by simpa using ep.le⟩
  · obtain ⟨L,u,c,unit,gain,germ⟩:=MeshLimit.actual_support P ⟨x,xp⟩ bulk
    have away:x∈Cᶜ:=fun h=>bulk (ci h)
    obtain ⟨δ,dp,bd⟩:=Metric.mem_nhds_iff.mp (germ.and (cc.isOpen_compl.mem_nhds away))
    let r:=δ/3
    have rp:0<r:=by dsimp [r];positivity
    have lo:r<δ:=by dsimp [r];linarith
    have hi:2*r<δ:=by dsimp [r];linarith
    refine ⟨ball x r,isOpen_ball,mem_ball_self rp,capture_chord P C x u r c L rp unit gain ?_ ?_⟩
    · exact Set.disjoint_left.mpr (fun _ y yc=>(bd (y.trans lo)).2 yc)
    · exact fun _ y=>(bd (y.trans hi)).1
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology
/-- Any compact trace in the interior of the actual raw polygon has
one continuous complex square-root branch of a nonzero coordinate
field throughout that trace. The branch extends continuously over
the whole raw blank without requiring values at its boundary poles. -/
theorem interior_root_on_packet (P:Blank) (C:Set Plane) (cc:IsClosed C) (sub:C⊆interior P.region)
 (f:C(interior P.region,ℂ)) (nz:∀x,f x≠0) :
 ∃W:C(P.region,ℂ),∀x:P.region,∀hx:x.val∈C,(W x)^2=f ⟨x.val,sub hx⟩ := by
 obtain ⟨U,_,up,φ,_,inside,fix,_⟩:=inset_from_raw P C cc sub 1 zero_lt_one
 let inc:C(P.region,U):=⟨fun p=>⟨p.val,up p.2⟩,continuous_subtype_val.subtype_mk _⟩
 let φ':C(U,interior P.region):=⟨fun u=>⟨(φ u).val,inside u⟩,
   (continuous_subtype_val.comp φ.continuous).subtype_mk _⟩
 let G:=f.comp (φ'.comp inc)
 obtain ⟨disk⟩:=P.disk
 letI : LocallyPathConnectedSpace Time := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
 letI : ContractibleSpace Time := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
 let H:=G.comp ⟨disk.symm,disk.symm.continuous⟩
 let b:Time×Time:=(0,0)
 obtain ⟨w,ws⟩:=IsAlgClosed.exists_pow_nat_eq (H b) (show 0<(2:ℕ) by decide)
 obtain ⟨W,⟨_,eq⟩,_⟩:=(isCoveringMapOn_npow 2 (show (2:ℂ)≠0 by norm_num)).existsUnique_continuousMap_lifts H ws
   (fun y=>nz (φ' (inc (disk.symm y))))
 refine ⟨W.comp ⟨disk,disk.continuous⟩,?_⟩
 intro x hx
 have ex:=congrFun eq (disk x)
 change (W (disk x))^2=f ⟨x.val,sub hx⟩
 rw [show (W (disk x))^2=G x by simpa [H] using ex]
 change f (φ' (inc x))=f ⟨x.val,sub hx⟩
 exact congrArg f (Subtype.ext (fix (inc x) hx))
end ChartZoom.Roll
end

section
namespace PaperLimit.Volume
open Set
/-- Crossing a short chord at its interior reverses the side label.
No choice of the sign of the continuous square root is needed. -/
theorem crossing_changes_sign {X : Type*} [TopologicalSpace X] {D:Set X} (conn:IsPreconnected D)
 (z w:X→ℂ) (wc:ContinuousOn w D) (rt:∀x∈D,(w x)^2=cutProduct (z x))
 (small:∀x∈D,(z x).re^2+(z x).im^2<1)
 {a b:X} (ad:a∈D) (bd:b∈D) (up:0<(z a).im) (down:(z b).im<0) :
 (w a).re*(w b).re<0 := by
 have eq1(x)(hx:x∈D):(w x).re*(w x).im= -(z x).im := by
   have e:=congrArg Complex.im (rt x hx)
   simp only [pow_two,Complex.mul_im,cutProduct] at e;nlinarith
 have no(x)(hx:x∈D):(w x).im≠0 := by
   intro zz
   have e:=congrArg Complex.re (rt x hx)
   simp only [pow_two,Complex.mul_re,cutProduct,zz] at e
   nlinarith [small _ hx,sq_nonneg (w x).re]
 have si : 0<(w a).im*(w b).im := by
   rcases lt_or_gt_of_ne (no a ad) with ha|ha
   · apply mul_pos_of_neg_of_neg ha;by_contra! h
     obtain ⟨j,jd,e⟩:=conn.intermediate_value ad bd (Complex.continuous_im.comp_continuousOn wc) ⟨ha.le,h⟩
     exact no j jd e
   · apply mul_pos ha;by_contra! h
     obtain ⟨j,jd,e⟩:=conn.intermediate_value bd ad (Complex.continuous_im.comp_continuousOn wc) ⟨h,ha.le⟩
     exact no j jd e
 have final : (w a).re*(w b).re*((w a).im*(w b).im)=(z a).im*(z b).im := by
   calc _ = ((w a).re*(w a).im)*((w b).re*(w b).im) := by ring
        _ = _ := by rw [eq1 _ ad,eq1 _ bd];ring
 have neg : (w a).re*(w b).re*((w a).im*(w b).im)<0 := final.trans_lt (mul_neg_of_pos_of_neg up down)
 by_contra! h
 exact neg.not_ge (mul_nonneg h si.le)
end PaperLimit.Volume
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume
/-- A real geometric separating potential for a boundary-to-boundary
raw chord. It is constant in sign along EVERY connected disjoint trace
and flips across a short transversal of that same chord. No Jordan curve
theorem, certified band, or assumed Euler characteristic count. -/
theorem chord_labels (P:Blank)(C:Set Plane)(cc:IsClosed C)(ci:C⊆interior P.region)
 (z:C(Plane,ℂ))(pole:∀p∈interior P.region,cutProduct (z p)≠0) :
 ∃side:P.region→Prop,
 (∀T:Set P.region,IsPreconnected T→(∀p∈T,p.val∈C)→
   (∀p∈T,¬((z p.val).im=0 ∧ -1≤(z p.val).re ∧ (z p.val).re≤1))→
   ∀a∈T,∀b∈T,side a↔side b) ∧
 (∀D:Set P.region,IsPreconnected D→(∀p∈D,p.val∈C)→
    (∀p∈D,(z p.val).re^2+(z p.val).im^2<1)→
    ∀a∈D,∀b∈D,0<(z a.val).im→(z b.val).im<0→¬(side a↔side b)) := by
 let f:C(interior P.region,ℂ):=⟨fun p=>cutProduct (z p.val),by
   unfold cutProduct
   simp only [Complex.mk_eq_add_mul_I]
   fun_prop⟩
 obtain ⟨W,rt⟩:=interior_root_on_packet P C cc ci f (fun p=>pole _ p.2)
 let Z:=fun p:P.region=>z p.val
 have hit(p:P.region)(pc:p.val∈C):(W p)^2=cutProduct (Z p):=rt p pc
 refine ⟨fun p=>0<(W p).re,?_,?_⟩
 · intro T conn tc avoid a at' b bt
   rcases root_one_side conn Z W W.continuous.continuousOn (fun p hp=>hit _ (tc p hp)) avoid with neg|pos
   · exact ⟨fun h=>False.elim ((neg a at').not_gt h),fun h=>False.elim ((neg b bt).not_gt h)⟩
   · exact ⟨fun _=>pos b bt,fun _=>pos a at'⟩
 · intro D conn dc small a ad b bd ap bn iff'
   have minus:=crossing_changes_sign conn Z W W.continuous.continuousOn
        (fun p hp=>hit _ (dc p hp)) small ad bd ap bn
   change (0<(W a).re ↔ 0<(W b).re) at iff'
   rcases mul_neg_iff.mp minus with ⟨up,down⟩|⟨down,up⟩
   · exact down.not_gt (iff'.mp up)
   · exact down.not_gt (iff'.mpr up)
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume
def rawComplex(x:Plane):ℂ:=⟨x 0,x 1⟩
theorem rawComplex_inj:Function.Injective rawComplex:=by
 intro x y e
 have f:=congrArg Complex.re e
 have g:=congrArg Complex.im e
 ext i;fin_cases i
 · exact f
 · exact g
noncomputable def rawChord (a b:Plane):C(Plane,ℂ):=
 ⟨fun x=>normChord (rawComplex a) (rawComplex b) (rawComplex x),by
   unfold normChord rawComplex
   simp only [Complex.mk_eq_add_mul_I];fun_prop⟩
/-- Verify the needed analytic nonvanishing condition directly from
the two original raw endpoints being outside the material interior.
No hidden embedding, degree labeling or disk homeomorphism supplied. -/
theorem raw_chord_poles (P:Blank){a b:Plane}(ne:a≠b)(aa:a∉interior P.region)
 (bb:b∉interior P.region):∀x∈interior P.region,cutProduct (rawChord a b x)≠0:=by
 intro x xi eq
 obtain h|h:rawComplex x=rawComplex a ∨ rawComplex x=rawComplex b:=
   (normChord_ends (fun e=>ne (rawComplex_inj e))).mp eq
 · exact aa (rawComplex_inj h ▸ xi)
 · exact bb (rawComplex_inj h ▸ xi)
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set PaperLimit.Volume
theorem rawComplex_interp (a b : Plane) (t : ℝ) :
    rawComplex ((1-t) • a+t • b)=(1-(t:ℂ))*rawComplex a+(t:ℂ)*rawComplex b := by
  apply Complex.ext <;> simp [rawComplex,Complex.mul_re,Complex.mul_im] <;> ring
/-- The excluded interval in complex coordinates is the actual closed
raw material segment, not a separately supplied planar separation. -/
theorem rawChord_mem {a b : Plane} (ne : a ≠ b) (x : Plane) :
    ( (rawChord a b x).im=0 ∧ -1 ≤ (rawChord a b x).re ∧
        (rawChord a b x).re ≤ 1) ↔ x ∈ segment ℝ a b := by
  let z:=rawChord a b x
  have ab : rawComplex b-rawComplex a ≠ 0 :=
    sub_ne_zero.mpr (fun e => ne (rawComplex_inj e.symm))
  have base : z*(rawComplex b-rawComplex a)=2*rawComplex x-rawComplex a-rawComplex b := by
    change ((2*rawComplex x-rawComplex a-rawComplex b)/(rawComplex b-rawComplex a))*_=_
    exact div_mul_cancel₀ _ ab
  change (z.im=0 ∧ -1 ≤ z.re ∧ z.re ≤ 1) ↔ _
  rw [segment_eq_image]
  constructor
  · rintro ⟨zi,lo,hi⟩
    refine ⟨(z.re+1)/2,⟨by linarith,by linarith⟩,?_⟩
    apply rawComplex_inj
    rw [rawComplex_interp]
    have eq : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [zi])
    push_cast
    rw [eq]
    linear_combination base/2
  · rintro ⟨t,ht,eq⟩
    have Q := congrArg rawComplex eq
    rw [rawComplex_interp] at Q
    have h : (z-(2*(t:ℂ)-1))*(rawComplex b-rawComplex a)=0 := by
      linear_combination base - 2*Q
    have zt := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ab)
    rw [zt];simp;constructor <;> linarith [ht.1,ht.2]
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set PaperLimit.Volume
/-- Clipped two-segment route through a shared side midpoint. Both halves
are computed from raw coordinates, including the endpoint tails. -/
noncomputable def baryRoute (x m y : Plane) (t : ℝ) : Plane :=
  m + max 0 (min 1 (-t)) • (x-m) + max 0 (min 1 t) • (y-m)
theorem baryRoute_cont (x m y : Plane) : Continuous (baryRoute x m y) := by
  unfold baryRoute
  exact ((continuous_const.add
    ((continuous_const.max (continuous_const.min continuous_neg)).smul continuous_const)).add
      ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const))
theorem baryRoute_left (x m y : Plane) {t : ℝ} (h : t ≤ 0) :
    baryRoute x m y t=(1-min 1 (-t)) • m + (min 1 (-t)) • x := by
  have p : 0 ≤ min 1 (-t) := le_min (by norm_num) (by linarith)
  have q : min 1 t ≤ 0 := (min_le_right _ _).trans h
  simp only [baryRoute,max_eq_right p,max_eq_left q,zero_smul,add_zero]
  module
theorem baryRoute_right (x m y : Plane) {t : ℝ} (h : 0 ≤ t) :
    baryRoute x m y t=(1-min 1 t) • m + (min 1 t) • y := by
  have p : 0 ≤ min 1 t := le_min (by norm_num) h
  have q : min 1 (-t) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp only [baryRoute,max_eq_right p,max_eq_left q,zero_smul,add_zero]
  module
theorem baryRoute_spokes (x m y : Plane) (t : ℝ) :
    baryRoute x m y t ∈ segment ℝ m x ∪ segment ℝ m y := by
  rcases le_total t 0 with l|r
  · left;rw [baryRoute_left x m y l,segment_eq_image]
    exact ⟨_,⟨le_min (by norm_num) (by linarith),min_le_left _ _⟩,rfl⟩
  · right;rw [baryRoute_right x m y r,segment_eq_image]
    exact ⟨_,⟨le_min (by norm_num) r,min_le_left _ _⟩,rfl⟩
theorem rawChord_interp (a b m x : Plane) (t : ℝ) :
    rawChord a b ((1-t) • m+t • x) =
      (1-(t:ℂ))*rawChord a b m+(t:ℂ)*rawChord a b x := by
  change normChord _ _ (rawComplex _)=(1-(t:ℂ))*normChord _ _ _+(t:ℂ)*normChord _ _ _
  rw [rawComplex_interp];unfold normChord;ring
end ChartZoom.Roll
end

section
namespace PaperLimit.Volume
open SimpleGraph
/-- Potentials supplied by the actual disk phase for each band prove that
every band is a bridge. No geometric Jordan or graph realization theorem. -/
theorem graph_bridge_labels {I X:Type*}(G:SimpleGraph I)(label:∀i j,G.Adj i j→
    ∃p:I→X,p i≠p j ∧ ∀k l,G.Adj k l → s(k,l) ≠ s(i,j)→p k=p l):G.IsAcyclic:=by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro i j ij
  obtain ⟨p,ne,same⟩:=label i j ij
  rw [isBridge_iff]
  rintro ⟨w⟩
  apply ne
  have const' {a b} (w:(G.deleteEdges {s(i,j)}).Walk a b):p a=p b:=by
    induction w with
    | nil => rfl
    | cons h t ih =>
      have hh:=deleteEdges_adj.mp h
      exact (same _ _ hh.1 (by simpa using hh.2)).trans ih
  exact const' w
end PaperLimit.Volume
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume SimpleGraph
/-- Ordinary finite drawing data for each internal chord. The two
short approaches and all unrelated adjacency arcs avoid the chord. -/
def CutJoined (P:Blank) (C:Set Plane) (z:Plane→ℂ) (a b:P.region):Prop:=
 ∃T:Set P.region,IsPreconnected T ∧ (∀p∈T,p.val∈C) ∧
 (∀p∈T,¬((z p.val).im=0 ∧ -1≤(z p.val).re ∧ (z p.val).re≤1)) ∧ a∈T ∧ b∈T
def CutCrossed (P:Blank) (C:Set Plane) (z:Plane→ℂ) (a b:P.region):Prop:=
 ∃u v:P.region,CutJoined P C z a u ∧ CutJoined P C z v b ∧
 ∃D:Set P.region,IsPreconnected D ∧ (∀p∈D,p.val∈C) ∧
 (∀p∈D,(z p.val).re^2+(z p.val).im^2<1) ∧ u∈D ∧ v∈D ∧ 0<(z u.val).im ∧ (z v.val).im<0
/-- A raw interior dual drawing with one ordinary transverse segment
per separating edge is automatically acyclic: no Euler count, supplied
tree, material homotopy, or certified vertical bands are inputs. -/
theorem geometric_chords_acyclic {I:Type*} (P:Blank)(G:SimpleGraph I)(x:I→P.region)
 (chords:∀i j,G.Adj i j→∃(K:Set Plane)(z:C(Plane,ℂ)),
  IsClosed K ∧ K⊆interior P.region ∧ (∀p∈interior P.region,cutProduct (z p)≠0) ∧
  CutCrossed P K z (x i) (x j) ∧
  ∀k l,G.Adj k l→s(k,l)≠s(i,j)→CutJoined P K z (x k) (x l)) : G.IsAcyclic:=by
 apply graph_bridge_labels (X:=Prop) G
 intro i j ij
 obtain ⟨C,z,cc,ci,pole,cross,avoid⟩:=chords i j ij
 obtain ⟨side,flat,flip⟩:=chord_labels P C cc ci z pole
 have go(a b:P.region)(joined:CutJoined P C z a b):side a↔side b:=by
   obtain ⟨T,co,tc,miss,at',bt⟩:=joined
   exact flat T co tc miss a at' b bt
 obtain ⟨u,v,lu,rv,D,dc,sub,small,ud,vd,up,down⟩:=cross
 refine ⟨fun i=>side (x i),?_,?_⟩
 · intro equal
   exact flip D dc sub small u ud v vd up down ((go _ _ lu).symm.trans (equal.to_iff.trans (go _ _ rv).symm))
 · intro k l e ne;exact propext (go _ _ (avoid _ _ e ne))
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume
/-- A compact dual arc missing the actual raw segment gives the
previous cut labels, with no supplied topological certificate. -/
theorem joined_curve {P : Blank} {K : Set Plane} {a b : Plane} (ne : a ≠ b)
    (g : C(ℝ,P.region)) {l r : ℝ} (lr : l ≤ r)
    (kept : ∀ t ∈ Icc l r, (g t).val ∈ K)
    (miss : ∀ t ∈ Icc l r, (g t).val ∉ segment ℝ a b) :
    CutJoined P K (rawChord a b) (g l) (g r) := by
  refine ⟨g '' Icc l r,isPreconnected_Icc.image _ g.continuous.continuousOn,?_,?_,?_,?_⟩
  · rintro p ⟨t,tm,rfl⟩;exact kept _ tm
  · rintro p ⟨t,tm,rfl⟩;exact fun h => miss _ tm ((rawChord_mem ne _).mp h)
  · exact mem_image_of_mem _ (left_mem_Icc.mpr lr)
  · exact mem_image_of_mem _ (right_mem_Icc.mpr lr)
/-- A single transverse crossing at the interior of a raw chord
automatically provides both short sides and the intervening local ball. -/
theorem crossed_curve {P : Blank} {K : Set Plane} {a b : Plane} (ne : a ≠ b)
    (g : C(ℝ,P.region)) (kept : ∀ t ∈ Icc (-1:ℝ) 1, (g t).val ∈ K)
    (atCross : (rawChord a b (g 0).val).re^2+(rawChord a b (g 0).val).im^2<1)
    (left : ∀ t ∈ Ico (-1:ℝ) 0, 0 < (rawChord a b (g t).val).im)
    (right : ∀ t ∈ Ioc (0:ℝ) 1, (rawChord a b (g t).val).im < 0) :
    CutCrossed P K (rawChord a b) (g (-1)) (g 1) := by
  let f := fun t : ℝ => rawChord a b (g t).val
  have ct : Continuous f := (rawChord a b).continuous.comp (continuous_subtype_val.comp g.continuous)
  have op : IsOpen {t : ℝ | (f t).re^2+(f t).im^2<1} :=
    isOpen_lt (((Complex.continuous_re.comp ct).pow 2).add ((Complex.continuous_im.comp ct).pow 2)) continuous_const
  obtain ⟨e,ep,inBall⟩:=Metric.isOpen_iff.mp op 0 atCross
  let h:=min (e/2) (1/2:ℝ)
  have hp : 0 < h := lt_min (by linarith) (by norm_num)
  have he : h < e := (min_le_left _ _).trans_lt (by linarith)
  have ho : h < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨g (-h),g h,joined_curve ne g (by linarith) ?_ ?_,
    joined_curve ne g ho.le ?_ ?_,g '' Icc (-h) h,
    isPreconnected_Icc.image _ g.continuous.continuousOn,?_,?_,?_,?_,?_,?_⟩
  · intro t ht;exact kept t ⟨ht.1,by linarith [ht.2]⟩
  · intro t ht joined
    have := (rawChord_mem ne _).mpr joined
    linarith [(left t ⟨ht.1,by linarith [ht.2]⟩),this.1]
  · intro t ht;exact kept t ⟨by linarith [ht.1],ht.2⟩
  · intro t ht joined
    have := (rawChord_mem ne _).mpr joined
    linarith [(right t ⟨by linarith [ht.1],ht.2⟩),this.1]
  · rintro _ ⟨t,ht,rfl⟩;exact kept t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · rintro _ ⟨t,ht,rfl⟩
    apply inBall
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  · exact mem_image_of_mem _ (left_mem_Icc.mpr (by linarith))
  · exact mem_image_of_mem _ (right_mem_Icc.mpr (by linarith))
  · exact left _ ⟨by linarith,by linarith⟩
  · exact right _ ⟨hp,ho.le⟩
end ChartZoom.Roll
end

section
namespace PaperLimit.Volume
open Set SimpleGraph
/-- Finite closed pieces meeting a preconnected set have connected contact
graph, with an edge only at an actual common point of the set. -/
theorem contact_graph_preconnected {I X:Type*} [Fintype I] [TopologicalSpace X]
    (G:SimpleGraph I)(F:I→Set X)(C:Set X)(con:IsPreconnected C)
    (closed:∀i,IsClosed (F i))(cover:C⊆⋃i,F i)(meets:∀i,(C∩F i).Nonempty)
    (edge:∀i j,i≠j→∀x∈C,x∈F i→x∈F j→G.Adj i j):G.Preconnected:=by
  classical
  intro i j
  by_contra no
  let A:Set I:={k:I|G.Reachable i k}
  let B:Set I:=Aᶜ
  let U:=⋃k:A,F k.val
  let V:=⋃k:B,F k.val
  have cov:C⊆U∪V:=by
    intro x xc;obtain ⟨k,hk⟩:=mem_iUnion.mp (cover xc)
    by_cases inA:k∈A
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,inA⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,inA⟩,hk⟩)
  obtain ⟨x,xc,xi⟩:=meets i;obtain ⟨y,yc,yj⟩:=meets j
  obtain ⟨p,pc,ua,vb⟩:=isPreconnected_closed_iff.mp con U V
    (isClosed_iUnion_of_finite (fun k:A=>closed k.val))
    (isClosed_iUnion_of_finite (fun k:B=>closed k.val)) cov
    ⟨x,xc,mem_iUnion.mpr ⟨⟨i,Reachable.refl _⟩,xi⟩⟩
    ⟨y,yc,mem_iUnion.mpr ⟨⟨j,no⟩,yj⟩⟩
  obtain ⟨a,pa⟩:=mem_iUnion.mp ua;obtain ⟨b,pb⟩:=mem_iUnion.mp vb
  have ap:G.Reachable i a.val:=a.property
  have ne:a.val≠b.val:=fun h=>b.property (h ▸ ap)
  exact b.property (ap.trans (edge _ _ ne p pc pa pb).reachable)
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set Filter Topology SimpleGraph
/-- Connected stars are automatic on the registered raw topological disk.
The graph need only join cells sharing two distinct material witnesses;
mere vertex contact is correctly NOT made an edge. -/
theorem punctured_stars {I X:Type*}[Fintype I][TopologicalSpace X]
   (basis:PuncturedBasis X)(G:SimpleGraph I)(F:I→Set X)(closed:∀i,IsClosed (F i))
   (cover:∀x:X,∃i,x∈F i)
   (touch:∀x:X,∀i,x∈F i→∀V∈𝓝 x,∃y∈V,y≠x ∧ y∈F i)
   (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j):
   ∀x:X,(G.induce {i:I|x∈F i}).Preconnected:=by
  classical
  intro x
  let J:Set I:={i:I|x∈F i}
  have near(i):∀ᶠ y in 𝓝 x,y∈F i→x∈F i:=by
    by_cases h:x∈F i
    · exact Eventually.of_forall (fun _ _=>h)
    · filter_upwards [(closed i).isOpen_compl.mem_nhds h] with z zz a;exact False.elim (zz a)
  obtain ⟨V,hv,hsub,conn⟩:=basis x _ (eventually_all.mpr near)
  apply contact_graph_preconnected _ (fun j:J=>F j.val) (V \ {x}) conn (fun j=>closed j.val)
  · intro y yy;obtain ⟨i,hi⟩:=cover y
    exact mem_iUnion.mpr ⟨⟨i,hsub yy.1 i hi⟩,hi⟩
  · intro j;obtain ⟨y,vy,ne,fy⟩:=touch x j.val j.property V hv
    exact ⟨y,⟨vy,ne⟩,fy⟩
  · intro i j ne y yh yi yj
    exact edge i.val j.val (fun q=>ne (Subtype.ext q)) ⟨y,⟨yi,yj⟩,x,⟨i.property,j.property⟩,yh.2⟩
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set SimpleGraph
/-- Each material-point fiber is path-convex in the ordinary weak dual
graph. This abstract running-intersection property suffices to tell exactly
where a leaf triangle can touch other triangles, even at vertices. -/
def Running {I X:Type*}(G:SimpleGraph I)(F:I→Set X):Prop:=
 ∀{i j:I}(p:G.Walk i j),p.IsPath→∀x∈F i,x∈F j→∀k∈p.support,x∈F k
theorem running_induce {I X:Type*}(G:SimpleGraph I)(F:I→Set X)
   (run:Running G F)(S:Set I):Running (G.induce S) (fun i=>F i.val):=by
   intro i j p hp x xi xj k km
   let e:=Embedding.induce (G:=G) S
   apply run (p.map e.toHom) (hp.map e.injective) x xi xj k.val
   rw [Walk.support_map];exact List.mem_map.mpr ⟨k,km,rfl⟩
theorem only_parent_contact {I X:Type*}(G:SimpleGraph I)(F:I→Set X)(con:G.Connected)
    (run:Running G F)(leaf parent:I)(uniq:∀j,G.Adj leaf j→j=parent):
   ∀j≠leaf,F leaf ∩ F j⊆F parent:=by
   intro j ne x hx
   obtain ⟨path,hp⟩:=con.exists_isPath leaf j
   cases path with
   | nil => exact False.elim (ne rfl)
   | @cons _ k _ edge tail =>
     have eq:=uniq k edge
     exact eq ▸ run (.cons edge tail) hp x hx.1 hx.2 k (by simp)
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set SimpleGraph
/-- In a tree the usual connected-stars condition on point incidences
already gives the path-convex running-intersection property; it need not
be supplied as a stronger independent topological assumption. -/
theorem running_of_stars {I X:Type*}(G:SimpleGraph I)(F:I→Set X)(tr:G.IsTree)
    (stars:∀x:X,(G.induce {i:I|x∈F i}).Preconnected):Running G F:=by
  intro i j w wp x xi xj k km
  let S:= {i:I|x∈F i}
  let e:=Embedding.induce (G:=G) S
  obtain ⟨v,vp⟩:=(stars x).exists_isPath (⟨i,xi⟩:S) (⟨j,xj⟩:S)
  let t:=v.map e.toHom
  have cmp:t=w:=(tr.existsUnique_path i j).unique (vp.map e.injective) wp
  have m:k∈t.support:=cmp.symm ▸ km
  change k∈(v.map e.toHom).support at m
  rw [Walk.support_map] at m
  obtain ⟨q,_,eq⟩:=List.mem_map.mp m
  exact eq ▸ q.property
end PaperLimit.Volume
end

section
namespace PaperLimit.Volume
open Set SimpleGraph
/-- In a connected finite polygonal-disk cover, local punctured
connectedness forces its genuine edge dual to be connected. A planar chord drawing may now supply acyclicity directly, with no numerical Euler hypothesis. -/
theorem drawn_dual {I X:Type*} [Fintype I] [Nonempty I] [TopologicalSpace X]
    [T1Space X][PreconnectedSpace X] (basis:PuncturedBasis X)(G:SimpleGraph I)(F:I→Set X)
    (closed:∀i,IsClosed (F i))(cover:∀x:X,∃i,x∈F i)
    (regions:∀i,(F i).Nontrivial ∧ IsPreconnected (F i))
    (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j)
    (acy:G.IsAcyclic):G.IsTree ∧ Running G F:=by
  classical
  have stars:=punctured_stars basis G F closed cover (fun x i xi V hv=>by
    obtain ⟨y,⟨vy,yi⟩,ne⟩:=preperfect_iff_nhds.mp
       ((regions i).2.preperfect_of_nontrivial (regions i).1) x xi V hv
    exact ⟨y,vy,ne,yi⟩) edge
  let R:=SimpleGraph.fromRel G.Reachable
  have pre:R.Preconnected:=by
    apply contact_graph_preconnected R F univ isPreconnected_univ closed
      (fun x _=>mem_iUnion.mpr (cover x)) (fun i=>by simpa using (regions i).1.nonempty)
    intro i j ne x _ xi xj
    let s:Set I:={k:I|x∈F k}
    have path:=(stars x) (⟨i,xi⟩:s) (⟨j,xj⟩:s)
    exact ⟨ne,Or.inl (path.map (Embedding.induce (G:=G) s).toHom)⟩
  have con:G.Connected:=by
    refine ⟨?_⟩
    intro i j;obtain ⟨p⟩:=pre i j
    induction p with
    | nil => exact Reachable.refl _
    | cons h t ih =>
      have first:=(SimpleGraph.fromRel_adj G.Reachable _ _).mp h
      exact (first.2.elim id Reachable.symm).trans ih
  have tree:G.IsTree:=⟨con,acy⟩
  exact ⟨tree,running_of_stars G F tree stars⟩
end PaperLimit.Volume
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
/-- The three exact support inequalities describe the whole material triangle,
not merely its vertices or a smaller chart. -/
theorem cap_fan (c h:ℝ)(hp:0<h)(x:P2):
 Kite.cap c h (x 0) (x 1) ↔ x∈fan (axis (-1) 0) (axis 1 0) (axis c h):=by
 constructor
 · rintro ⟨py,abs⟩
   obtain ⟨lo,hi⟩:=abs_le.mp abs
   let v:=x 1/h
   have hmul:h*v=x 1:=by dsimp [v];field_simp
   have vp:0≤v:=div_nonneg py hp.le
   let l:=(1-v-x 0+c*v)/2
   let r:=(1-v+x 0-c*v)/2
   have lp:0≤l:=by apply nonneg_of_mul_nonneg_right (a:=h) _ hp;dsimp [l];nlinarith [hmul,congrArg (fun t:ℝ=>c*t) hmul]
   have rp:0≤r:=by apply nonneg_of_mul_nonneg_right (a:=h) _ hp;dsimp [r];nlinarith [hmul,congrArg (fun t:ℝ=>c*t) hmul]
   refine ⟨l,r,v,lp,rp,vp,by dsimp [l,r];ring,?_⟩
   ext i;fin_cases i
   · change x 0=l*(-1)+r*1+v*c;dsimp [l,r];ring
   · change x 1=l*0+r*0+v*h;linarith
 · rintro ⟨l,r,v,lp,rp,vp,total,eq⟩
   have x0:=congrArg (fun z:P2=>z 0) eq
   have x1:=congrArg (fun z:P2=>z 1) eq
   change x 0=l*(-1)+r*1+v*c at x0
   change x 1=l*0+r*0+v*h at x1
   refine ⟨by nlinarith [mul_nonneg vp hp.le],?_⟩
   rw [x0,x1,abs_le]
   have hsum:=congrArg (fun t:ℝ=>h*t) total
   constructor <;> nlinarith [mul_nonneg hp.le lp,mul_nonneg hp.le rp]
theorem cap_anchor (c h:ℝ)(hp:0<h)(x:P2)(inside:Kite.cap c h (x 0) (x 1)):
 let e:=x 1/h
 let a:=x-e•(axis c h-axis (-1) 0)
 a∈segment ℝ (axis (-1) 0) (axis 1 0) ∧ 0≤e ∧ e≤1 ∧ dist x a=‖axis c h-axis (-1) 0‖*e:=by
 apply finite_anchor (height:=fun z:P2=>z 1/h) _ _ _ _ _ ((cap_fan c h hp x).mp inside)
 intro l r e _
 change (l*0+r*0+e*h)/h=e;field_simp <;> ring
end FlatEar.Support
end

section
namespace FlatEar.Shadow
open Set
variable {E P Q:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace P] [CompactSpace P] [MetricSpace Q] [CompactSpace Q]
/-- A fold word supported on a moving ear, glued to a stationary neighboring
sheet. One non-moving prefix permits the positive lift to start at zero;
every approximating ambient family starts at the identity on the whole space. -/
theorem patch_tracks (ws:List (Blade Clock E))(s:C(P,E))(u:C(Q,E))(a:Q→E)(hold:C(E,ℝ))
 (ep:∀y,0≤hold (u y))(paper:∀p,0≤hold (s p) ∧ hold (s p)≤1)
 (C:ℝ)(cp:1≤C)(geom:∀y,dist (u y) (a y)≤C*hold (u y))
 {L:ℝ}(lp:0≤L)(walls:∀w∈ws,(∀t,‖w.normal t‖≤1) ∧ ∀t y z,w.debt (t,z)≤L*dist z (a y))
 (idle:∀w∈ws,w.normal 0=0 ∧ ∀x,w.debt (0,x)=0)
 (R:C(Clock×P,E×ℝ))(start:∀p,R (0,p)=(s p,0))
 (part:∀p,(∃y,u y=s p ∧ ∀t,R (t,p)=(ideal ws t (u y),0)) ∨
            hold (s p)=0 ∧ ∀t,R (t,p)=(s p,0)):
 Tracks (flatSource s) (splice ((flatSource s).comp ContinuousMap.snd) R):=by
 intro ε εp
 obtain ⟨q,qp,qu,qsmall,F,fc,fi,fb,stat,near⟩:=physical_word ws (Prod.fst:Clock×Q→Clock)
   continuous_fst (fun x=>u x.2) (fun x=>a x.2) (u.continuous.comp continuous_snd)
   (fun x=>hold (u x.2)) (hold.continuous.comp (u.continuous.comp continuous_snd)) (fun x=>ep _)
   C cp (fun x=>geom _) lp (fun w hw=>⟨fun x=>(walls w hw).1 _,fun x z=>(walls w hw).2 x.1 x.2 z⟩) εp εp
 let d:=q^(ws.length+1)
 have dp:0≤d:=pow_nonneg qp.le _
 have small:d<ε:=by
   change q^(ws.length+1)<ε
   rw [pow_succ];exact (mul_le_of_le_one_left qp.le (pow_le_one₀ qp.le qu)).trans_lt qsmall
 let J:=riseLayer hold d
 let B:C(Clock×(E×ℝ),E×ℝ):=⟨F,fc⟩
 have b0(z:E×ℝ):B (0,z)=z:=stat 0 idle z
 let H:=splice J (after B J)
 have join:=stopped_join J B b0
 have sj(p:P):((flatSource s).comp ContinuousMap.snd) (1,p)=R (0,p):=(start p).symm
 refine ⟨H,fun z=>(splice_start _ _ _).trans (rise_zero _ _ z),?_,?_⟩
 · apply splice_preserves _ _ join Function.Injective (rise_inj _ _)
   exact fun t=>(fi t).comp (rise_inj _ _ 1)
 · intro t p
   by_cases h:2*t.val≤1
   · change dist (splice J _ (t,flatSource s p)) (splice _ R (t,p))<ε
     rw [splice_left _ _ _ h,splice_left _ _ _ h]
     exact rise_near hold dp small _ (s p) (paper p).1 (paper p).2
   · change dist (splice J _ (t,flatSource s p)) (splice _ R (t,p))<ε
     rw [splice_right _ _ join _ (le_of_not_ge h),splice_right _ _ sj _ (le_of_not_ge h)]
     change dist (F (late t,riseLayer hold d (1,(s p,0)))) (R (late t,p))<ε
     rw [rise_flat]
     rcases part p with ⟨y,ey,ry⟩|⟨flat,rest⟩
     · rw [ry,←ey];exact near (late t,y)
     · rw [flat,mul_zero,fb,rest,dist_self];exact εp
end FlatEar.Shadow
end

section
namespace FlatEar.Support
open scoped InnerProductSpace
variable {T E:Type*} [TopologicalSpace T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Real moving support folds as blades. A continuous scalar gate can be
turned on while its support line is outside the entire moving material. -/
noncomputable def wallBlade (n:E)(b gate:C(T,ℝ))(pos:∀t,0≤gate t):Shadow.Blade T E where
 normal:=fun t=>gate t•n
 debt:=fun p=>gate p.1*(2*excess n (b p.1) p.2)
 nc:=gate.continuous.smul continuous_const
 dc:=by unfold excess;fun_prop
 nonneg:=fun p=>mul_nonneg (pos _) (mul_nonneg (by norm_num) (le_max_right _ _))
theorem blade_actual (n:E)(b gate:C(T,ℝ))(pos)(t:T)(x:E)(on:gate t=1):
 Shadow.idealStep (wallBlade n b gate pos) t x=fold n (b t) x:=by simp [Shadow.idealStep,wallBlade,fold,on]
theorem blade_idle (n:E)(b gate:C(T,ℝ))(pos)(t:T)(z:gate t=0):
 (wallBlade n b gate pos).normal t=0 ∧ ∀x,(wallBlade n b gate pos).debt (t,x)=0:=by simp [wallBlade,z]
theorem blade_fixed (n:E)(b gate:C(T,ℝ))(pos)(t:T)(x:E)(inside:⟪n,x⟫_ℝ≤b t):
 Shadow.idealStep (wallBlade n b gate pos) t x=x:=by
 simp [Shadow.idealStep,wallBlade,excess,max_eq_right (sub_nonpos.mpr inside)]
theorem blade_Lipschitz_anchor (n:E)(unit:‖n‖=1)(b gate:C(T,ℝ))(pos)(t:T)(le1:gate t≤1)
 (a y:E)(ha:⟪n,a⟫_ℝ≤b t):
 (wallBlade n b gate pos).debt (t,y)≤2*dist y a:=by
 have dot:=real_inner_le_norm n (y-a);rw [inner_sub_right,unit,one_mul,←dist_eq_norm] at dot
 have ex:excess n (b t) y≤dist y a:=max_le (by linarith) dist_nonneg
 change gate t*(2*excess n (b t) y)≤_
 exact (mul_le_of_le_one_left (mul_nonneg (by norm_num) (le_max_right _ _)) le1).trans (mul_le_mul_of_nonneg_left ex (by norm_num))
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def central (w:Wall E):Wall E:=⟨w.normal,w.unit,0⟩
noncomputable def incident (c:E):List (Wall E)→List (Wall E)
| [] => []
| w::ws => if ⟪w.normal,c⟫_ℝ=w.offset then central w::incident c ws else incident c ws
theorem incident_iff (c:E)(ws:List (Wall E))(v:Wall E):
 v∈incident c ws ↔ ∃ w∈ws,⟪w.normal,c⟫_ℝ=w.offset ∧ v=central w:=by
 induction ws with
 | nil => simp [incident]
 | cons w ws ih =>
   by_cases e:⟪w.normal,c⟫_ℝ=w.offset <;> simp [incident,e,ih]
   all_goals aesop
theorem translated_fold (w:Wall E)(x c:E)(inc:⟪w.normal,c⟫_ℝ=w.offset):
 fold w.normal w.offset x-c=fold w.normal 0 (x-c):=by
 simp only [fold,excess,inner_sub_right,inc,sub_zero];abel
theorem side_translated (w:Wall E)(x c:E)(inc:⟪w.normal,c⟫_ℝ=w.offset):
 contains (central w) (x-c) ↔ contains w x:=by simp [contains,central,inner_sub_right,inc]
theorem inner_region_open (ws:List (Wall E))(c:E):
 IsOpen {x:E | ∀ w∈ws,⟪w.normal,c⟫_ℝ≠w.offset→strictSide w x}:=by
 induction ws with
 | nil=>simp
 | cons w ws ih=>
   by_cases eq:⟪w.normal,c⟫_ℝ=w.offset
   · simpa [eq] using ih
   · have hr:IsOpen {x:E|strictSide w x}:=isOpen_lt (continuous_const.inner continuous_id) continuous_const
     convert hr.inter ih using 1
     ext x;simp [eq]
theorem local_conjugate (c:E)(ws:List (Wall E))(cc:c∈core ws){r:ℝ}
 (protect:∀z:E,dist z c<r→∀ w∈ws,⟪w.normal,c⟫_ℝ≠w.offset→strictSide w z)
 (x:E)(near:dist x c<r):
 sweep ws x-c=sweep (incident c ws) (x-c):=by
 induction ws generalizing x with
 | nil=>rfl
 | cons w ws ih=>
   have sc:c∈core ws:=fun u hu=>cc u (List.mem_cons_of_mem _ hu)
   have sp:=fun z hz u (hu:u∈ws)=>protect z hz u (List.mem_cons_of_mem _ hu)
   by_cases inc:⟪w.normal,c⟫_ℝ=w.offset
   · simp only [sweep,incident,if_pos inc,central]
     rw [ih sc sp _ ((protected_distance w.unit x c w.offset (cc _ List.mem_cons_self)).trans_lt near),translated_fold w x c inc]
   · have ge:contains w x:=(protect _ near _ List.mem_cons_self inc).le
     simp only [sweep,incident,if_neg inc,fixed ge]
     exact ih sc sp _ near
theorem iter_local (N:ℕ)(c:E)(ws:List (Wall E))(cc:c∈core ws){r:ℝ}
 (protect:∀z:E,dist z c<r→∀ w∈ws,⟪w.normal,c⟫_ℝ≠w.offset→strictSide w z)
 (x:E)(near:dist x c<r):
 (sweep ws)^[N] x-c=(sweep (incident c ws))^[N] (x-c):=by
 induction N generalizing x with
 | zero=>rfl
 | succ k ih=>
   rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih _ ((sweep_dist _ _ _ cc).trans_lt near),
      local_conjugate _ _ cc protect _ near]
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
open scoped InnerProductSpace
/-- Fixed supporting lines alone suffice for exact finite retraction of any
bounded input set into any full-dimensional convex planar polygon. No
rationality, angle restrictions or irredundancy of the walls are needed. -/
theorem polygon_retract (ws:List (Wall P2))(o:P2)(ho:∀w∈ws,strictSide w o)(R:ℝ):
 ∃N:ℕ,∀x:P2,dist x o≤R→(sweep ws)^[N] x∈core ws:=by
 apply capture ws o ho (isCompact_closedBall o R)
 · intro x hx;exact (sweep_dist _ _ o (fun w hw=>(ho w hw).le)).trans hx
 · intro c _ cc
   have live:∀w∈ws,⟪w.normal,c⟫_ℝ≠w.offset→strictSide w c:=
     fun w hw ne=>lt_of_le_of_ne (cc w hw) ne
   obtain ⟨r,rp,fit⟩:=Metric.isOpen_iff.mp (inner_region_open ws c) c live
   have strict:∀v∈incident c ws,strictSide v (o-c):=by
     intro v hv;obtain ⟨w,hw,inc,rfl⟩:=(incident_iff c ws v).mp hv
     change ⟪w.normal,o-c⟫_ℝ<0
     rw [inner_sub_right,inc];exact sub_neg.mpr (ho w hw)
   have zero:∀v∈incident c ws,v.offset=0:=by
     intro v hv;obtain ⟨w,_,_,rfl⟩:=(incident_iff c ws v).mp hv;rfl
   obtain ⟨N,hn⟩:=plane_cone_capture (incident c ws) (o-c) strict zero
   refine ⟨N,c,cc,r,by simpa using rp,?_⟩
   intro y hy
   have keep(n:ℕ):dist ((sweep ws)^[n] y) c<r:=by
     induction n with
     | zero=>exact hy
     | succ k ih=>rw [Function.iterate_succ_apply'];exact (sweep_dist _ _ _ cc).trans_lt ih
   have land:=hn (y-c)
   rw [←iter_local N c ws cc (fun z hz=>fit hz) y hy] at land
   intro w hw;by_cases inc:⟪w.normal,c⟫_ℝ=w.offset
   · exact (side_translated _ _ _ inc).mp (land (central w) ((incident_iff _ _ _).mpr ⟨w,hw,inc,rfl⟩))
   · exact (fit (keep N) w hw inc).le
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
open scoped InnerProductSpace ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def shift (s:ℝ)(w:Wall E):Wall E:=⟨w.normal,w.unit,w.offset+s⟩
theorem shift_zero (w:Wall E):shift 0 w=w:=by cases w;simp [shift]
noncomputable def move (ws:List (Wall E))(N:ℕ)(p:ℝ×E):E:=(sweep (ws.map (shift p.1)))^[N] p.2
theorem one_cont (ws:List (Wall E)):Continuous (fun p:ℝ×E=>sweep (ws.map (shift p.1)) p.2):=by
 induction ws with
 | nil=>exact continuous_snd
 | cons w ws ih=>
   have a:Continuous (fun p:ℝ×E=>(p.1,fold w.normal (w.offset+p.1) p.2)):=by
     unfold fold excess;fun_prop
   exact ih.comp a
theorem move_cont (ws:List (Wall E))(N:ℕ):Continuous (move ws N):=by
 induction N with
 | zero=>exact continuous_snd
 | succ k ih=>
   change Continuous (fun p:ℝ×E=>(sweep (ws.map (shift p.1)))^[k+1] p.2)
   simp only [Function.iterate_succ_apply']
   exact (one_cont ws).comp (continuous_fst.prodMk ih)
theorem aligned {ws:List (Wall E)} {c:E}(cc:c∈core ws){s:ℝ}(hs:0≤ s):c∈core (ws.map (shift s)):=by
 intro w hw;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
 change ⟪v.normal,c⟫_ℝ≤v.offset+s;exact (cc v hv).trans (le_add_of_nonneg_right hs)
theorem initial_ball (ws:List (Wall E))(o:E)(oc:o∈core ws)(R:ℝ)(x:E)(near:dist x o≤R)(N:ℕ):
 move ws N (R,x)=x:=by
 apply core_fixed
 intro w hw;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
 have dot:=real_inner_le_norm v.normal (x-o)
 rw [inner_sub_right,v.unit,one_mul,←dist_eq_norm] at dot
 have so:=oc v hv;change ⟪v.normal,o⟫_ℝ≤v.offset at so
 change ⟪v.normal,x⟫_ℝ≤v.offset+R;linarith
end FlatEar.Support
end

section
namespace VesselSplit
open Set
variable {E F W:Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace W]
/-- For intermediate times a finite choice of whole-space isometries suffices.
Their statement here does not require the equalizer regions to be convex. -/
def Selected (f:E→F)(S:Set E):Prop:=
 ∃ T:Finset (E→F),(∀ g∈T,Isometry g) ∧ (∀ x∈S,∃ g∈T,f x=g x)
theorem Selected.of_iso {f:E→F} (h:Isometry f)(S:Set E):Selected f S:=by
 classical
 exact ⟨{f},by simpa using h,fun x _=>⟨f,by simp,rfl⟩⟩
theorem Selected.comp {S:Set E}{U:Set F}{f:E→F}{g:F→W}(h:Selected g U)(k:Selected f S)
 (map:MapsTo f S U):Selected (g ∘ f) S:=by
 classical
 obtain ⟨A,ha,ca⟩:=h;obtain ⟨B,hb,cb⟩:=k
 let comp:=fun z:(F→W)×(E→F)=>z.1 ∘ z.2
 refine ⟨(A.product B).image comp,?_,?_⟩
 · intro h mem;obtain ⟨⟨a,b⟩,hm,rfl⟩:=Finset.mem_image.mp mem
   obtain ⟨am,bm⟩:=Finset.mem_product.mp hm;exact (ha a am).comp (hb b bm)
 · intro x hx;obtain ⟨b,bm,be⟩:=cb x hx;obtain ⟨a,am,ae⟩:=ca (f x) (map hx)
   exact ⟨_,Finset.mem_image_of_mem comp (Finset.mk_mem_product am bm),by change g (f x)=a (b x);rw [ae,be]⟩
end VesselSplit
end

section
namespace FlatEar.Support
open Set VesselSplit
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def mirror (w:Wall E)(x:E):E:=x-(2*(⟪w.normal,x⟫_ℝ-w.offset))•w.normal
theorem mirror_iso (w:Wall E):Isometry (mirror w):=by
 apply Isometry.of_dist_eq;intro x y
 have form:mirror w x-mirror w y=(x-y)-(2*⟪w.normal,x-y⟫_ℝ)•w.normal:=by
   rw [mirror,mirror,inner_sub_right];module
 rw [dist_eq_norm,dist_eq_norm,form]
 have h:=coordinate w.unit (x-y) (2*⟪w.normal,x-y⟫_ℝ)
 nlinarith [norm_nonneg ((x-y)-(2*⟪w.normal,x-y⟫_ℝ)•w.normal),norm_nonneg (x-y)]
theorem two_choices (w:Wall E):Selected (fold w.normal w.offset) univ:=by
 classical
 refine ⟨{id,mirror w},?_,?_⟩
 · intro f hf;rcases Finset.mem_insert.mp hf with rfl|mf
   · exact isometry_id
   · rw [Finset.mem_singleton.mp mf];exact mirror_iso w
 · intro x _;by_cases hx:contains w x
   · exact ⟨id,by simp,fixed hx⟩
   · exact ⟨mirror w,by simp,by simp only [fold,excess,mirror,max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hx)))]⟩
theorem sweep_choices (ws:List (Wall E)):Selected (sweep ws) univ:=by
 induction ws with
 | nil=>exact Selected.of_iso isometry_id _
 | cons w ws ih=>exact ih.comp (two_choices w) (fun _ _=>mem_univ _)
theorem iter_choices (ws:List (Wall E))(N:ℕ):Selected ((sweep ws)^[N]) univ:=by
 induction N with
 | zero=>exact Selected.of_iso isometry_id _
 | succ k ih=>simpa only [Function.iterate_succ'] using (sweep_choices ws).comp ih (fun _ _=>mem_univ _)
/-- An ear can be activated or immobilized pointwise; continuity is
used for length preservation, not needed to guess its finite rigid charts. -/
theorem subset_choices {f g:E→E}{P:Set E}(sel:Selected f univ)(either:∀x∈P,g x=f x ∨ g x=x):
 Selected g P:=by
 classical
 obtain ⟨F,iso,cover⟩:=sel
 refine ⟨insert id F,?_,?_⟩
 · intro f hf;rcases Finset.mem_insert.mp hf with rfl|mem;exact isometry_id;exact iso _ mem
 · intro x hx;rcases either x hx with eq|none
   · obtain ⟨u,hu,fit⟩:=cover x (mem_univ _)
     exact ⟨u,Finset.mem_insert_of_mem hu,eq.trans fit⟩
   · exact ⟨id,Finset.mem_insert_self _ _,none⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set VesselSplit
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem iter_near (ws:List (Wall E))(N:ℕ)(x c:E)(hc:c∈core ws):
 dist ((sweep ws)^[N] x) c≤dist x c:=by
 induction N with
 | zero=>rfl
 | succ k ih=>rw [Function.iterate_succ_apply'];exact (sweep_dist _ _ _ hc).trans ih
noncomputable def trapped (A B:List (Wall E))(N M:ℕ)(R:ℝ)(p:ℝ×E):E:=
 (sweep A)^[M] (move B N ((1-p.1)*R,p.2))
theorem trapped_cont (A B:List (Wall E))(N M:ℕ)(R:ℝ):Continuous (trapped A B N M R):=
 ((sweep_cont A).iterate M).comp ((move_cont B N).comp
   (((continuous_const.sub continuous_fst).mul continuous_const).prodMk continuous_snd))
theorem trapped_rigid (A B:List (Wall E))(N M:ℕ)(R t:ℝ):Selected (fun x=>trapped A B N M R (t,x)) univ:=
 (iter_choices A M).comp (iter_choices (B.map (shift ((1-t)*R))) N) (fun _ _=>mem_univ _)
/-- Compress inside the *original* convex ear even for an obtuse triangle.
An enclosing fixed reflecting retraction protects the entire bounded trajectory;
it does not alter the initial ear, the target, or the common hinge. -/
theorem confined_capture (A B:List (Wall P2))(a b:P2)
 (ha:∀w∈A,strictSide w a)(hb:∀w∈B,strictSide w b)(inside:core B⊆core A)
 (R:ℝ)(rp:0≤R):
 ∃N M:ℕ,
 (∀x∈core A,dist x b≤R→trapped A B N M R (0,x)=x) ∧
 (∀x,dist x b≤R→trapped A B N M R (1,x)∈core B) ∧
 (∀t∈Icc (0:ℝ) 1,∀x,dist x b≤R→trapped A B N M R (t,x)∈core A) ∧
 (∀t∈Icc (0:ℝ) 1,∀x∈core B,trapped A B N M R (t,x)=x):=by
 obtain ⟨N,boundB⟩:=polygon_retract B b hb R
 obtain ⟨M,boundA⟩:=polygon_retract A a ha (R+dist b a)
 have cb:b∈core B:=fun w hw=>(hb w hw).le
 refine ⟨N,M,?_,?_,?_,?_⟩
 · intro x xA rad
   change (sweep A)^[M] (move B N ((1-(0:ℝ))*R,x))=x
   rw [sub_zero,one_mul,initial_ball _ _ cb _ _ rad _,core_fixed _ _ xA]
 · intro x rad
   have B0:shift (E:=P2) 0=id:=funext shift_zero
   have fin:move B N ((1-(1:ℝ))*R,x)=(sweep B)^[N] x:=by simp [move,B0]
   change (sweep A)^[M] _ ∈_
   rw [fin,core_fixed _ _ (inside (boundB x rad))];exact boundB x rad
 · intro t ht x rad
   apply boundA
   have off:0≤(1-t)*R:=mul_nonneg (sub_nonneg.mpr ht.2) rp
   have close:=iter_near (B.map (shift ((1-t)*R))) N x b (aligned cb off)
   exact (dist_triangle _ b a).trans (add_le_add (close.trans rad) le_rfl)
 · intro t ht x xb
   have off:0≤(1-t)*R:=mul_nonneg (sub_nonneg.mpr ht.2) rp
   change (sweep A)^[M] ((sweep (B.map (shift ((1-t)*R))))^[N] x)=_
   rw [core_fixed _ _ (aligned xb off),core_fixed _ _ (inside xb)]
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Shadow
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def bank (ws:List (Wall E))(off gate:C(Clock,ℝ))(gp:∀t,0≤gate t):List (Blade Clock E):=
 ws.map (fun w=>wallBlade w.normal ((ContinuousMap.const _ w.offset)+off) gate gp)
def copies {α:Type*} (w:List α):ℕ→List α
| 0=>[]
| n+1=>w++copies w n
theorem ideal_append (A B:List (Blade Clock E))(t:Clock)(x:E):
 ideal (A++B) t x=ideal B t (ideal A t x):=by
 induction A generalizing x with
 | nil=>rfl
 | cons a A ih=>exact ih _
theorem ideal_copies (A:List (Blade Clock E))(n:ℕ)(t:Clock)(x:E):
 ideal (copies A n) t x=(ideal A t)^[n] x:=by
 induction n generalizing x with
 | zero=>rfl
 | succ k ih=>rw [copies,ideal_append,ih,Function.iterate_succ_apply]
theorem bank_on (ws:List (Wall E))(off gate:C(Clock,ℝ))(gp)(t:Clock)(on:gate t=1):
 ideal (bank ws off gate gp) t=sweep (ws.map (shift (off t))):=by
 funext x;induction ws generalizing x with
 | nil=>rfl
 | cons w ws ih=>
   change ideal (bank ws off gate gp) t (idealStep _ t x)=sweep (ws.map (shift (off t))) (fold w.normal (w.offset+off t) x)
   rw [blade_actual _ _ _ _ _ _ on];exact ih _
theorem bank_protect (ws:List (Wall E))(off gate:C(Clock,ℝ))(gp)(t:Clock)(x:E)
 (inside:x∈core (ws.map (shift (off t)))):ideal (bank ws off gate gp) t x=x:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>
   change ideal (bank ws off gate gp) t (idealStep _ t x)=x
   have side:⟪w.normal,x⟫_ℝ≤w.offset+off t:=inside _ List.mem_cons_self
   rw [blade_fixed _ _ _ _ _ _ side]
   exact ih (fun u hu=>inside u (List.mem_cons_of_mem _ hu))
theorem iter_fixed_by_bank (ws:List (Wall E))(off gate:C(Clock,ℝ))(gp)(t:Clock)(x:E)
 (inside:x∈core (ws.map (shift (off t))))(N:ℕ):
 ideal (copies (bank ws off gate gp) N) t x=x:=by
 rw [ideal_copies];exact Function.IsFixedPt.iterate (bank_protect _ _ _ _ _ _ inside) N
theorem bank_disarmed (ws:List (Wall E))(off gate:C(Clock,ℝ))(gp)(t:Clock)(g0:gate t=0)
 (w:Blade Clock E)(cw:w∈bank ws off gate gp):
 w.normal t=0 ∧ ∀x,w.debt (t,x)=0:=by
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp cw;exact blade_idle _ _ _ _ _ g0
theorem mem_copies {α:Type*}(w:List α)(k:ℕ)(x:α)(h:x∈copies w k):x∈w:=by
 induction k with
 | zero=>simp [copies] at h
 | succ k ih=>exact (List.mem_append.mp h).elim id ih
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Shadow
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def gate:C(Clock,ℝ):=⟨fun t=>(early t).val,continuous_subtype_val.comp early_cont⟩
noncomputable def slack (R:ℝ):C(Clock,ℝ):=
 ⟨fun t=>(1-(late t).val)*R,(continuous_const.sub (continuous_subtype_val.comp late_cont)).mul continuous_const⟩
theorem gate_nonneg (t:Clock):0≤gate t:=(early t).property.1
theorem gate_le (t:Clock):gate t≤1:=(early t).property.2
theorem schedule_cases (t:Clock)(R:ℝ):gate t=1 ∨ slack R t=R:=by
 rcases le_total (2*t.val) 1 with before|after
 · right;have z:late t=0:=by apply Subtype.ext;exact max_eq_left (by linarith)
   simp [slack,z]
 · left;exact min_eq_left after
theorem gate0:gate 0=0:=by norm_num [gate,early]
noncomputable def program (A B:List (Wall E))(N M:ℕ)(R:ℝ):List (Blade Clock E):=
 copies (bank B (slack R) gate gate_nonneg) N ++ copies (bank A 0 gate gate_nonneg) M
theorem shifted_ball (ws:List (Wall E))(o:E)(oc:o∈core ws)(R:ℝ)(x:E)(near:dist x o≤R):
 x∈core (ws.map (shift R)):=by
 intro w hw;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
 have dot:=real_inner_le_norm v.normal (x-o)
 rw [inner_sub_right,v.unit,one_mul,←dist_eq_norm] at dot
 have so:=oc v hv;change ⟪v.normal,o⟫_ℝ≤v.offset at so
 change ⟪v.normal,x⟫_ℝ≤v.offset+R;linarith
theorem program_correct (A B:List (Wall E))(N M:ℕ)(R:ℝ)(t:Clock)(b x:E)
 (hb:b∈core B)(hx:x∈core A)(rad:dist x b≤R):
 ideal (program A B N M R) t x=(sweep A)^[M] (move B N (slack R t,x)):=by
 have sid:shift (E:=E) 0=id:=funext shift_zero
 have map0:A.map (shift 0)=A:=by simp [sid]
 rw [program,ideal_append]
 rcases schedule_cases t R with on|off
 · rw [ideal_copies,ideal_copies,bank_on _ _ _ _ _ on,bank_on _ _ _ _ _ on]
   simpa [move,map0]
 · have sx:x∈core (B.map (shift (slack R t))):=by rw [off];exact shifted_ball _ _ hb _ _ rad
   have ax:x∈core (A.map (shift ((0:C(Clock,ℝ)) t))):=by change x∈core (A.map (shift 0));rwa [map0]
   rw [iter_fixed_by_bank _ _ _ _ _ x sx,iter_fixed_by_bank _ _ _ _ _ x ax,off,
       initial_ball B b hb R x rad N,core_fixed A M hx]
theorem bank_bound {X:Type*}(ws:List (Wall E))(off:C(Clock,ℝ))(pos:∀t,0≤off t)
 (a:X→E)(inside:∀x,a x∈core ws)(w:Blade Clock E)(cw:w∈bank ws off gate gate_nonneg):
 (∀t,‖w.normal t‖≤1) ∧ ∀t x y,w.debt (t,y)≤2*dist y (a x):=by
 obtain ⟨u,hu,rfl⟩:=List.mem_map.mp cw
 constructor
 · intro t;change ‖gate t•u.normal‖≤_
   rw [norm_smul,u.unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (gate_nonneg _)];exact gate_le _
 · intro t x y
   apply blade_Lipschitz_anchor _ u.unit _ _ _ _ (gate_le _) _ _
   exact (inside x u hu).trans (le_add_of_nonneg_right (pos t))
theorem program_bounds {X:Type*}(A B:List (Wall E))(N M:ℕ)(R:ℝ)(rp:0≤R)(a:X→E)
 (ac:∀x,a x∈core A)(bc:∀x,a x∈core B)(w:Blade Clock E)(cw:w∈program A B N M R):
 (∀t,‖w.normal t‖≤1) ∧ ∀t x y,w.debt (t,y)≤2*dist y (a x):=by
 rcases List.mem_append.mp cw with b|a'
 · exact bank_bound B _ (fun t=>mul_nonneg (sub_nonneg.mpr (late t).property.2) rp) a bc _ (mem_copies _ _ _ b)
 · exact bank_bound A 0 (fun _=>le_rfl) a ac _ (mem_copies _ _ _ a')
theorem program_idle (A B:List (Wall E))(N M:ℕ)(R:ℝ)(w:Blade Clock E)(cw:w∈program A B N M R):
 w.normal 0=0 ∧ ∀x,w.debt (0,x)=0:=by
 rcases List.mem_append.mp cw with b|a
 · exact bank_disarmed _ _ _ _ _ gate0 _ (mem_copies _ _ _ b)
 · exact bank_disarmed _ _ _ _ _ gate0 _ (mem_copies _ _ _ a)
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Shadow
open scoped InnerProductSpace
theorem vertical_unit:‖axis 0 1‖=1:=by
 have h:=real_inner_self_eq_norm_sq (axis 0 1)
 rw [dot2] at h;simp at h
 nlinarith [norm_nonneg (axis 0 1)]
noncomputable def axisWall (off:ℝ):Wall P2:=⟨axis 0 1,vertical_unit,off⟩
theorem vertical_image (r:ℝ)(x:P2):
 fold (axis 0 1) r x=axis (x 0) (x 1-2*max (x 1-r) 0):=by
 have co:⟪axis 0 1,x⟫_ℝ=x 1:=by simp [dot2]
 ext i;fin_cases i
 · change x 0-((2*max (⟪axis 0 1,x⟫_ℝ-r) 0)*0)=x 0;ring
 · change x 1-((2*max (⟪axis 0 1,x⟫_ℝ-r) 0)*1)=x 1-2*max (x 1-r) 0
   rw [co,mul_one]
noncomputable def reflectPacket (a:ℝ)(t:Clock)(x:P2):P2:=fold (axis 0 1) (slack a t) x
noncomputable def flipProgram (a:ℝ):List (Blade Clock P2):=[wallBlade (axis 0 1) (slack a) gate gate_nonneg]
theorem flip_program (a:ℝ)(t:Clock)(x:P2)(above:0≤x 1)(bound:x 1≤a):
 ideal (flipProgram a) t x=reflectPacket a t x:=by
 change idealStep (wallBlade (axis 0 1) (slack a) gate gate_nonneg) t x=_
 rcases schedule_cases t a with on|off
 · exact blade_actual _ _ _ _ _ _ on
 · have side:⟪axis 0 1,x⟫_ℝ≤ slack a t:=by simpa [dot2,off] using bound
   rw [blade_fixed _ _ _ _ _ _ side,reflectPacket,fixed side]
theorem flip_coordinates (a:ℝ)(t:Clock)(x:P2):
 reflectPacket a t x=axis (x 0) (Kite.slide a (late t).val (x 1)):=vertical_image _ _
theorem upper_spec {a:ℝ}(ap:0<a){x:P2}(h:x∈core (capWalls 0 a ap)):
 0≤x 1 ∧ x 1≤a ∧ Kite.diamond a (x 0) (x 1):=by
 obtain ⟨py,ineq⟩:=(capWalls_iff _ _ _ _).mp h
 have iq:a*|x 0|≤a-x 1:=by simpa [abs_mul,abs_of_nonneg ap.le] using ineq
 have bound:x 1≤a:=by linarith [mul_nonneg ap.le (abs_nonneg (x 0))]
 exact ⟨py,bound,by unfold Kite.diamond;rw [abs_of_nonneg py];linarith⟩
theorem flip_stays {a:ℝ}(ap:0<a)(x:P2)(hx:x∈core (capWalls 0 a ap))(t:Clock):
 reflectPacket a t x∈core (capWalls 0 a ap) ∨
 (axis (reflectPacket a t x 0) (-(reflectPacket a t x 1)))∈core (capWalls 0 a ap):=by
 obtain ⟨py,bound,dia⟩:=upper_spec ap hx
 have hit:=Kite.fold_across (c:=0) (d:=0) (x:=x 0) ap ap ap (by simp) (by simp) dia py
 rw [flip_coordinates]
 simpa only [capWalls_iff,axis₀,axis₁] using hit.2.2 (late t).val (late t).property.2
theorem flip_end {a:ℝ}(ap:0<a)(x:P2)(hx:x∈core (capWalls 0 a ap)):
 reflectPacket a 0 x=x ∧ reflectPacket a 1 x=axis (x 0) (-x 1):=by
 obtain ⟨py,bound,dia⟩:=upper_spec ap hx
 have hit:=Kite.fold_across (c:=0) (d:=0) (x:=x 0) ap ap ap (by simp) (by simp) dia py
 rw [flip_coordinates,flip_coordinates]
 have l0:(late 0).val=0:=by norm_num [late]
 have l1:(late 1).val=1:=by norm_num [late]
 rw [l0,l1,hit.1,hit.2.1];exact ⟨by ext i;fin_cases i <;>rfl,rfl⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
abbrev Tri(c h:ℝ)(hp:0<h):Set P2:=core (capWalls c h hp)
theorem bound_fan {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (A B V x:E)(hx:x∈fan A B V):‖x‖≤‖A‖+‖B‖+‖V‖:=by
 obtain ⟨l,r,v,lp,rp,vp,total,rfl⟩:=hx
 have scale(j:ℝ)(jp:0≤j)(ju:j≤1)(z:E):‖j•z‖≤‖z‖:=by
   rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg jp];exact mul_le_of_le_one_left (norm_nonneg _) ju
 exact (norm_add_le _ _).trans (add_le_add
   ((norm_add_le _ _).trans (add_le_add (scale _ lp (by linarith) _) (scale _ rp (by linarith) _))) (scale _ vp (by linarith) _))
theorem tri_compact (c h:ℝ)(hp:0<h):IsCompact (Tri c h hp):=by
 apply (isCompact_closedBall (0:P2) (‖axis (-1) 0‖+‖axis 1 0‖+‖axis c h‖)).of_isClosed_subset (core_closed _)
 intro x hx;rw [Metric.mem_closedBall,dist_zero_right]
 exact bound_fan _ _ _ _ ((cap_fan c h hp x).mp ((capWalls_iff c h hp x).mp hx))
theorem hinge_into {a:ℝ}(ap:0<a){x:P2}(e:x∈segment ℝ (axis (-1) 0) (axis 1 0)):x∈Tri 0 a ap:=by
 obtain ⟨l,r,lp,rp,sum,eq⟩:=e
 apply (capWalls_iff _ _ _ _).mpr
 have h0:=congrArg (fun z:P2=>z 0) eq;have h1:=congrArg (fun z:P2=>z 1) eq
 change l*(-1)+r*1=x 0 at h0;change l*0+r*0=x 1 at h1
 have y:x 1=0:=by linarith
 have xb:|x 0|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
 simp only [Kite.cap,y,le_refl,true_and,mul_zero,sub_zero,abs_mul,abs_of_nonneg ap.le]
 exact mul_le_of_le_one_right ap.le xb
theorem baseline {c h a:ℝ}(hp:0<h)(ap:0<a){x:P2}(hx:x∈Tri c h hp)(y:x 1=0):
 x∈Tri 0 a ap:=by
 have info:=cap_anchor c h hp x ((capWalls_iff _ _ _ _).mp hx)
 have seg:=info.1
 simp only [y,zero_div,zero_smul,sub_zero] at seg;exact hinge_into ap seg
theorem pair_nesting {c d h k a:ℝ}(hp:0<h)(kp:0<k)(ap:0<a)
 (hf:a*(1+|c|)≤h)(kf:a*(1+|d|)≤k):
 Tri 0 a ap⊆Tri c h hp ∧ ∀x∈Tri 0 a ap,
     Kite.cap d k (axis (x 0) (-x 1) 0) (-(axis (x 0) (-x 1) 1)):=by
 constructor
 · intro x hx;obtain ⟨py,_,dia⟩:=upper_spec ap hx
   exact (capWalls_iff _ _ _ _).mpr (Kite.small hp ap hf py dia)
 · intro x hx;obtain ⟨py,_,dia⟩:=upper_spec ap hx
   simpa only [axis₀,axis₁,neg_neg] using Kite.small kp ap kf py dia
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
/-- Affine transport of actual barycentric triangles, including all boundary
points. These are geometric identities, not extra assumptions on a dissection. -/
theorem frame_bary (m u:ℂ)(hu:u≠0)(A B C:P2)(a b d:ℝ)(total:a+b+d=1):
 frame m u hu (a•A+b•B+d•C)=a•frame m u hu A+b•frame m u hu B+d•frame m u hu C:=by
 apply chart.injective
 have formula(x:P2):chart (frame m u hu x)=m+u*chart x:=by
   change chart (chart.symm ((affineC m u hu) (chart x)))=_
   rw [LinearIsometryEquiv.apply_symm_apply];rfl
 simp only [map_add,map_smul,formula,Complex.real_smul]
 have total':(a:ℂ)+b+d=1:=by exact_mod_cast total
 linear_combination -m*total'
theorem frame_fan (m u:ℂ)(hu:u≠0)(A B C:P2):
 frame m u hu '' fan A B C=fan (frame m u hu A) (frame m u hu B) (frame m u hu C):=by
 ext x;constructor
 · rintro ⟨y,⟨a,b,d,ha,hb,hd,hs,rfl⟩,rfl⟩
   exact ⟨a,b,d,ha,hb,hd,hs,frame_bary m u hu A B C a b d hs⟩
 · rintro ⟨a,b,d,ha,hb,hd,hs,rfl⟩
   exact ⟨_,⟨a,b,d,ha,hb,hd,hs,rfl⟩,frame_bary m u hu A B C a b d hs⟩
theorem down_fan (d k:ℝ)(kp:0<k)(x:P2):
 Kite.cap d k (x 0) (-x 1) ↔ x∈fan (axis (-1) 0) (axis 1 0) (axis d (-k)):=by
 let y:=axis (x 0) (-x 1)
 have cap:=cap_fan d k kp y
 change Kite.cap d k (y 0) (y 1) ↔ _
 rw [cap]
 constructor
 · rintro ⟨a,b,f,ha,hb,hf,hs,eq⟩
   refine ⟨a,b,f,ha,hb,hf,hs,?_⟩
   have e0:=congrArg (fun z:P2=>z 0) eq;have e1:=congrArg (fun z:P2=>z 1) eq
   ext i;fin_cases i
   · exact e0
   · change -(x 1)=a*0+b*0+f*k at e1
     change x 1=a*0+b*0+f*(-k);linarith
 · rintro ⟨a,b,f,ha,hb,hf,hs,eq⟩
   refine ⟨a,b,f,ha,hb,hf,hs,?_⟩
   have e0:=congrArg (fun z:P2=>z 0) eq;have e1:=congrArg (fun z:P2=>z 1) eq
   ext i;fin_cases i
   · exact e0
   · change x 1=a*0+b*0+f*(-k) at e1
     change -(x 1)=a*0+b*0+f*k;linarith
theorem hinge_height (x:P2)(inEdge:x∈segment ℝ (axis (-1) 0) (axis 1 0)):x 1=0:=by
 obtain ⟨a,b,ha,hb,hs,eq⟩:=inEdge
 have e:=congrArg (fun z:P2=>z 1) eq
 change a*0+b*0=x 1 at e;linarith
theorem frame_segment (m u:ℂ)(hu:u≠0)(A B:P2):
 frame m u hu '' segment ℝ A B=segment ℝ (frame m u hu A) (frame m u hu B):=by
 ext x;constructor
 · rintro ⟨y,⟨a,b,ha,hb,hs,rfl⟩,rfl⟩
   refine ⟨a,b,ha,hb,hs,?_⟩
   simpa using (frame_bary m u hu A B A a b 0 (by linarith)).symm
 · rintro ⟨a,b,ha,hb,hs,rfl⟩
   refine ⟨_,⟨a,b,ha,hb,hs,rfl⟩,?_⟩
   simpa using frame_bary m u hu A B A a b 0 (by linarith)
end FlatEar.Support
end

section
namespace FlatEar.Patch
open Set VesselSplit
variable {E:Type*} [NormedAddCommGroup E]
noncomputable def piece (U:Set E)(F:C(Clock×E,E))(t:Clock)(x:E):E:=by
 classical exact if x∈U then F (t,x) else x
theorem piece_left {U:Set E}(F:C(Clock×E,E))(t:Clock)(x:E)(h:x∈U):
 piece U F t x=F (t,x):=by classical simp [piece,h]
theorem piece_else {U:Set E}(F:C(Clock×E,E))(t:Clock)(x:E)(h:x∉U):
 piece U F t x=x:=by classical simp [piece,h]
/-- Material-side gluing for a closed ear and the remaining polygon. -/
theorem piece_cont (U S:Set E)(uc:IsClosed U)(sc:IsClosed S)(F:C(Clock×E,E))
 (fix:∀t x,x∈U→x∈S→F (t,x)=x):
 Continuous (fun z:Clock×↥(U∪S)=>piece U F z.1 z.2.1):=by
 let right:=fun p:Clock×↥(U∪S)=>p.2.1
 have rc:Continuous right:=continuous_subtype_val.comp continuous_snd
 let L:=right ⁻¹' U
 let R:=right ⁻¹' S
 have lu:IsClosed L:=uc.preimage rc
 have ru:IsClosed R:=sc.preimage rc
 have l:ContinuousOn (fun z:Clock×↥(U∪S)=>piece U F z.1 z.2.1) L:=
   (F.continuous.comp (continuous_fst.prodMk rc)).continuousOn.congr (fun z hz=>piece_left F _ _ hz)
 have r:ContinuousOn (fun z:Clock×↥(U∪S)=>piece U F z.1 z.2.1) R:=by
   apply rc.continuousOn.congr
   intro z hz;by_cases hx:z.2.1∈U
   · exact (piece_left F _ _ hx).trans (fix _ _ hx hz)
   · exact piece_else F _ _ hx
 have cov:L∪R=univ:=eq_univ_of_forall (fun z=>z.2.2)
 have h:=l.union_of_isClosed r lu ru;rwa [cov,continuousOn_univ] at h
theorem selected_curve {P:Type*} [TopologicalSpace P](f s:C(P,E))(A:Finset (E→E))
 (iso:∀u∈A,Isometry u)(cover:∀p,∃u∈A,f p=u (s p))(γ:C(unitInterval,P)):
 eVariationOn (fun v=>f (γ v)) univ=eVariationOn (fun v=>s (γ v)) univ:=by
 classical
 let B:=fun i:A=>{t:unitInterval| f (γ t)=i.1 (s (γ t))}
 have cl(i:A):IsClosed (B i):=isClosed_eq (f.continuous.comp γ.continuous)
      ((iso i.1 i.2).continuous.comp (s.continuous.comp γ.continuous))
 have cv(t:unitInterval):∃i,t∈B i:=by obtain ⟨u,hu,fit⟩:=cover (γ t);exact ⟨⟨u,hu⟩,fit⟩
 have rigid(i:A)(v:unitInterval)(hv:v∈B i)(w:unitInterval)(hw:w∈B i):
   edist (f (γ v)) (f (γ w))=edist (s (γ v)) (s (γ w)):=by
   change f (γ v)=i.1 _ at hv;change f (γ w)=i.1 _ at hw
   rw [hv,hw,(iso i.1 i.2).edist_eq]
 exact le_antisymm (VesselVariation.curve_comparison B cl cv _ _ (fun i x hx y hy=>(rigid i x hx y hy).le))
   (VesselVariation.curve_comparison B cl cv _ _ (fun i x hx y hy=>(rigid i x hx y hy).ge))
end FlatEar.Patch
end

section
namespace FlatEar.Support
open Set FlatEar.Shadow FlatEar.Patch VesselSplit
open scoped InnerProductSpace
/-- Simultaneous compression of one convex ear to its hinge packet in an
arbitrary closed polygonal surround. Exact lengths, whole-time ambient
layer separation, confinement and the endpoint refer to the SAME motion. -/
theorem adapted_compression (A B:List (Wall P2))(a b:P2)
 (ha:∀w∈A,strictSide w a)(hb:∀w∈B,strictSide w b)(inside:core B⊆core A)
 (S:Set P2)(sc:IsClosed S)(seam:core A∩S⊆core B)
 [CompactSpace (core A)] [CompactSpace ↥(core A∪S)]
 (h:C(P2,ℝ))(onA:∀x∈core A,0≤h x ∧ h x≤1)(onS:∀x∈S,h x=0)
 (anchor:↥(core A)→P2)(anc:∀x,anchor x∈core B)(C:ℝ)(cp:1≤C)
 (gauge:∀x:↥(core A),dist x.val (anchor x)≤C*h x.val)
 (R:ℝ)(rp:0≤R)(rad:∀x∈core A,dist x b≤R):
 let s:C(↥(core A∪S),P2):=⟨Subtype.val,continuous_subtype_val⟩
 ∃k:C(Clock×↥(core A∪S),P2),(∀x,k (0,x)=s x) ∧ (∀x,k (1,x)∈core B∪S) ∧
 (∀t x,k (t,x)∈core A∪S) ∧ (∀t x,s x∈S→k (t,x)=s x) ∧
 (∀t:Clock,∀γ:C(Clock,↥(core A∪S)),eVariationOn (fun u=>k (t,γ u)) univ=eVariationOn (fun u=>s (γ u)) univ) ∧
 Tracks (flatSource s) (splice ((flatSource s).comp ContinuousMap.snd) (k.prodMk (.const _ 0))):=by
 dsimp only
 obtain ⟨N,M,at0,at1,stays,fixedB⟩:=confined_capture A B a b ha hb inside R rp
 let F:C(Clock×P2,P2):=⟨fun z=>trapped A B N M R ((late z.1).val,z.2),
     (trapped_cont A B N M R).comp ((continuous_subtype_val.comp (late_cont.comp continuous_fst)).prodMk continuous_snd)⟩
 have fix(t:Clock)(x:P2)(ax:x∈core A)(sx:x∈S):F (t,x)=x:=fixedB _ (late t).property x (seam ⟨ax,sx⟩)
 let k:C(Clock×↥(core A∪S),P2):=⟨fun z=>piece (core A) F z.1 z.2.1,piece_cont _ _ (core_closed A) sc F fix⟩
 have kA(t:Clock)(x:↥(core A∪S))(ax:x.val∈core A):k (t,x)=F (t,x.val):=piece_left F _ _ ax
 have kS(t:Clock)(x:↥(core A∪S))(sx:x.val∈S):k (t,x)=x.val:=by
   by_cases ax:x.val∈core A
   · exact (kA t x ax).trans (fix t _ ax sx)
   · exact piece_else F _ _ ax
 have l0:(late 0).val=0:=by norm_num [late]
 have l1:(late 1).val=1:=by norm_num [late]
 have start(x:↥(core A∪S)):k (0,x)=x.val:=by
   rcases x.2 with ax|sx
   · rw [kA _ _ ax];change trapped A B N M R ((late 0).val,x.val)=_
     rw [l0];exact at0 _ ax (rad _ ax)
   · exact kS _ _ sx
 refine ⟨k,start,?_,?_,kS,?_,?_⟩
 · intro x;rcases x.2 with ax|sx
   · left;rw [kA _ _ ax];change trapped A B N M R ((late 1).val,x.val)∈_
     rw [l1];exact at1 _ (rad _ ax)
   · right;rwa [kS _ _ sx]
 · intro t x;rcases x.2 with ax|sx
   · left;rw [kA _ _ ax];exact stays _ (late t).property _ (rad _ ax)
   · right;rwa [kS _ _ sx]
 · intro t γ
   let K:C(↥(core A∪S),P2):=k.comp ((ContinuousMap.const _ t).prodMk (.id _))
   let s:C(↥(core A∪S),P2):=⟨Subtype.val,continuous_subtype_val⟩
   have sel:=subset_choices (P:=core A∪S) (g:=piece (core A) F t) (trapped_rigid A B N M R (late t).val)
   obtain ⟨choices,iso,cover⟩:=sel (fun x _=>by
     by_cases ax:x∈core A
     · exact Or.inl (piece_left F _ _ ax)
     · exact Or.inr (piece_else F _ _ ax))
   exact selected_curve K s choices iso (fun p=>cover p.val p.2) γ
 · let s:C(↥(core A∪S),P2):=⟨Subtype.val,continuous_subtype_val⟩
   let u:C(↥(core A),P2):=⟨Subtype.val,continuous_subtype_val⟩
   let W:=program A B N M R
   apply patch_tracks W s u anchor h (fun y=>(onA _ y.2).1) _ C cp gauge (L:=2) (by norm_num)
     (program_bounds A B N M R rp anchor (fun x=>inside (anc x)) anc) (program_idle A B N M R)
   · intro p;exact Prod.ext (start p) rfl
   · intro p;rcases p.2 with ax|sx
     · left;refine ⟨⟨p.val,ax⟩,rfl,?_⟩;intro t
       exact congrArg (fun z:P2=>(z,(0:ℝ))) ((kA t p ax).trans
          ((program_correct A B N M R t b p.val (fun w hw=>(hb _ hw).le) ax (rad _ ax)).symm))
     · right;exact ⟨onS _ sx,fun t=>Prod.ext (kS t p sx) rfl⟩
   · intro p;rcases p.2 with ax|sx
     · exact onA _ ax
     · change 0≤h p.val ∧ h p.val≤1;rw [onS _ sx];norm_num
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Shadow FlatEar.Patch VesselSplit
theorem crossing {a:ℝ}(ap:0<a)(S:Set P2)(sc:IsClosed S)
 (edge:∀x∈core (capWalls 0 a ap),x∈S→x 1=0)
 (fit:∀x∈core (capWalls 0 a ap),axis (x 0) (-x 1)∈S)
 [CompactSpace ↥(core (capWalls 0 a ap))] [CompactSpace ↥(core (capWalls 0 a ap)∪S)]:
 let U:=core (capWalls 0 a ap)
 let s:C(↥(U∪S),P2):=⟨Subtype.val,continuous_subtype_val⟩
 ∃k:C(Clock×↥(U∪S),P2),(∀x,k (0,x)=s x) ∧ (∀x,k (1,x)∈S) ∧
 (∀t x,k (t,x)∈U∪S) ∧ (∀t x,s x∈S→k (t,x)=s x) ∧
 (∀t:Clock,∀γ:C(Clock,↥(U∪S)),eVariationOn (fun u=>k (t,γ u)) univ=eVariationOn (fun u=>s (γ u)) univ) ∧
 Tracks (flatSource s) (splice ((flatSource s).comp ContinuousMap.snd) (k.prodMk (.const _ 0))):=by
 let U:=core (capWalls 0 a ap)
 have uc:IsClosed U:=core_closed _
 let elev:C(P2,ℝ):=⟨fun x=>x 1/a,by fun_prop⟩
 obtain ⟨h,hU,hS⟩:=FlatEar.Hinge.whole_height U S uc sc elev (fun x hx hs=>by change x 1/a=0;rw [edge x hx hs,zero_div])
 let F:C(Clock×P2,P2):=⟨fun z=>reflectPacket a z.1 z.2,by
   unfold reflectPacket fold excess;fun_prop⟩
 have fix(t:Clock)(x:P2)(ax:x∈U)(sx:x∈S):F (t,x)=x:=by
   apply fixed
   have e:=edge x ax sx
   simpa [dot2,e,slack] using (mul_nonneg (sub_nonneg.mpr (late t).property.2) ap.le)
 let k:C(Clock×↥(U∪S),P2):=⟨fun z=>piece U F z.1 z.2.1,piece_cont _ _ uc sc F fix⟩
 have kA(t:Clock)(x:↥(U∪S))(ax:x.val∈U):k (t,x)=F (t,x.val):=piece_left F _ _ ax
 have kS(t:Clock)(x:↥(U∪S))(sx:x.val∈S):k (t,x)=x.val:=by
   by_cases ax:x.val∈U
   · exact (kA t x ax).trans (fix t _ ax sx)
   · exact piece_else F _ _ ax
 have start(x:↥(U∪S)):k (0,x)=x.val:=by
   rcases x.2 with ax|sx
   · exact (kA _ _ ax).trans (flip_end ap _ ax).1
   · exact kS _ _ sx
 let s:C(↥(U∪S),P2):=⟨Subtype.val,continuous_subtype_val⟩
 refine ⟨k,start,?_,?_,kS,?_,?_⟩
 · intro x;rcases x.2 with ax|sx
   · rw [kA _ _ ax];change reflectPacket a 1 x.val∈S
     rw [(flip_end ap _ ax).2];exact fit _ ax
   · rwa [kS _ _ sx]
 · intro t x;rcases x.2 with ax|sx
   · rw [kA _ _ ax];rcases flip_stays ap x.val ax t with front|back
     · exact Or.inl front
     · right;change reflectPacket a t x.val∈S
       have h:=fit _ back
       simpa only [axis₀,axis₁,neg_neg,show ∀z:P2,axis (z 0) (z 1)=z by intro z;ext i;fin_cases i <;>rfl] using h
   · right;rwa [kS _ _ sx]
 · intro t γ
   let K:C(↥(U∪S),P2):=k.comp ((ContinuousMap.const _ t).prodMk (.id _))
   have ss:=subset_choices (P:=U∪S) (g:=piece U F t) (two_choices (axisWall (slack a t)))
   obtain ⟨choices,iso,cover⟩:=ss (fun x _=>by
     by_cases ax:x∈U
     · exact Or.inl (piece_left F _ _ ax)
     · exact Or.inr (piece_else F _ _ ax))
   exact selected_curve K s choices iso (fun p=>cover p.val p.2) γ
 · let u:C(U,P2):=⟨Subtype.val,continuous_subtype_val⟩
   let anc:=fun y:U=>axis (y.val 0) 0
   have sized(x:P2)(hx:x∈U):0≤h x ∧ h x≤1:=by
     obtain ⟨py,bound,_⟩:=upper_spec ap hx
     rw [hU _ hx];exact ⟨div_nonneg py ap.le,(div_le_one ap).mpr bound⟩
   have geo(y:U):dist y.val (anc y)≤ max 1 a*h y.val:=by
     rw [hU _ y.2]
     have vec:y.val-anc y=y.val 1•axis 0 1:=by ext i;fin_cases i <;> simp [anc,axis]
     rw [dist_eq_norm,vec,norm_smul,vertical_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (upper_spec ap y.2).1]
     change y.val 1≤ max 1 a*(y.val 1/a)
     calc
       _=a*(y.val 1/a):=by field_simp
       _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (upper_spec ap y.2).1 ap.le)
   apply patch_tracks (flipProgram a) s u anc h (fun y=>(sized _ y.2).1) _ _ (le_max_left 1 a) geo
      (L:=2) (by norm_num)
   · intro w hw;have eq:=List.mem_singleton.mp hw;subst w;constructor
     · intro t;change ‖gate t•axis 0 1‖≤_
       rw [norm_smul,vertical_unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (gate_nonneg _)];exact gate_le _
     · intro t y z;apply blade_Lipschitz_anchor _ vertical_unit _ _ _ _ (gate_le _) _ _
       simpa [anc,dot2,slack] using mul_nonneg (sub_nonneg.mpr (late t).property.2) ap.le
   · intro w hw;have eq:=List.mem_singleton.mp hw;subst w;exact blade_idle _ _ _ _ _ gate0
   · intro p;exact Prod.ext (start p) rfl
   · intro p;rcases p.2 with ax|sx
     · left;refine ⟨⟨p.val,ax⟩,rfl,?_⟩;intro t
       exact congrArg (fun z:P2=>(z,(0:ℝ))) ((kA t p ax).trans
           (flip_program a t p.val (upper_spec ap ax).1 (upper_spec ap ax).2.1).symm)
     · right;exact ⟨hS _ sx,fun t=>Prod.ext (kS t p sx) rfl⟩
   · intro p;rcases p.2 with ax|sx
     · exact sized _ ax
     · change 0≤h p.val ∧ h p.val≤1;rw [hS _ sx];norm_num
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge FlatEar.Route
/-- Delete any triangular ear across its finite shared edge, in coordinates
where the edge is [−1,1]×{0}. Both far vertices may lie past either endpoint,
and the rest of the closed polygon may run around them. The returned route
has true whole-time injective ambient approximants and exact material lengths. -/
theorem delete_ear (c h d k:ℝ)(hp:0<h)(kp:0<k)(S:Set P2)(cs:IsCompact S)
 (edge:∀x∈Tri c h hp,x∈S→x 1=0)
 (adjacent:∀x:P2,Kite.cap d k (x 0) (-x 1)→x∈S):
 Nonempty (Plan (Tri c h hp ∪ S) S):=by
 obtain ⟨a,ap,hfit,kfit⟩:=Kite.common_kite c d h k hp kp
 let T:=Tri c h hp
 let Q:=Tri 0 a ap
 have tc:IsCompact T:=tri_compact _ _ _
 have qc:IsCompact Q:=tri_compact _ _ _
 letI:CompactSpace ↥T:=isCompact_iff_compactSpace.mp tc
 letI:CompactSpace ↥Q:=isCompact_iff_compactSpace.mp qc
 letI:CompactSpace ↥(T∪S):=isCompact_iff_compactSpace.mp (tc.union cs)
 letI:CompactSpace ↥(Q∪S):=isCompact_iff_compactSpace.mp (qc.union cs)
 obtain ⟨qsub,reflects⟩:=pair_nesting hp kp ap hfit kfit
 let elev:C(P2,ℝ):=⟨fun x=>x 1/h,by fun_prop⟩
 obtain ⟨H,ht,hs⟩:=whole_height T S tc.isClosed cs.isClosed elev (fun x hx sx=>by change x 1/h=0;rw [edge x hx sx,zero_div])
 let anc:=fun y:↥T=>y.val-(y.val 1/h)•(axis c h-axis (-1) 0)
 let D:=‖axis c h-axis (-1) 0‖
 have info(y:↥T):anc y∈Q ∧ 0≤H y.val ∧ H y.val≤1 ∧ dist y.val (anc y)=D*H y.val:=by
   rw [ht _ y.2]
   obtain ⟨anch,p0,p1,hd⟩:=cap_anchor c h hp y.val ((capWalls_iff _ _ _ _).mp y.2)
   exact ⟨hinge_into ap anch,p0,p1,hd⟩
 obtain ⟨R,radPos,rad⟩:=tc.isBounded.subset_closedBall_lt 0 (axis 0 (a/3))
 have cc0:axis (0/3) (a/3)=axis 0 (a/3):=by simp
 have middle:∀w∈capWalls 0 a ap,strictSide w (axis 0 (a/3)):=by simpa using cap_center 0 a ap
 obtain ⟨f,f0,f1,fstay,_,fl,ft⟩:=adapted_compression (capWalls c h hp) (capWalls 0 a ap)
   (axis (c/3) (h/3)) (axis 0 (a/3)) (cap_center c h hp) middle qsub S cs.isClosed
   (fun x hx=>baseline hp ap hx.1 (edge _ hx.1 hx.2)) H (fun x hx=>⟨(info ⟨x,hx⟩).2.1,(info ⟨x,hx⟩).2.2.1⟩)
   hs anc (fun y=>(info y).1) (max 1 D) (le_max_left _ _)
   (fun y=>((info y).2.2.2).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (info y).2.1))
   R radPos.le (fun x hx=>rad hx)
 let down:Plan (T∪S) (Q∪S):=withPrefix f f0 f1 fstay fl ft
 obtain ⟨g,g0,g1,gstay,_,gl,gt⟩:=crossing ap S cs.isClosed (fun x hx sx=>edge x (qsub hx) sx)
    (fun x hx=>adjacent _ (reflects x hx))
 let across:Plan (Q∪S) S:=withPrefix g g0 g1 gstay gl gt
 exact ⟨join down across (union_subset_union_left S qsub)⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge FlatEar.Route
theorem upper_triangle (A B C:P2)(ne:A≠B)(pos:0< side A B C):
 let z:=(edgeF A B ne).symm C
 let h:0<z 1:=by dsimp only;rw [edge_side];linarith
 edgeF A B ne '' Tri (z 0) (z 1) h=fan A B C:=by
 intro z h
 have tri:Tri (z 0) (z 1) h=fan (axis (-1) 0) (axis 1 0) z:=by
   ext x;rw [capWalls_iff,cap_fan _ _ h,axis_eta]
 rw [tri,show edgeF A B ne=frame _ _ _ from rfl,frame_fan]
 change fan (edgeF A B ne _) (edgeF A B ne _) (edgeF A B ne _) =_
 rw [edge_left,edge_right,Homeomorph.apply_symm_apply]
theorem lower_triangle (A B D:P2)(ne:A≠B)(neg:side A B D<0):
 let z:=(edgeF A B ne).symm D
 edgeF A B ne '' {x:P2|Kite.cap (z 0) (-z 1) (x 0) (-x 1)}=fan A B D:=by
 intro z
 have kp:0 < -(z 1):=by dsimp [z];rw [edge_side];linarith
 have eq:{x:P2|Kite.cap (z 0) (-z 1) (x 0) (-x 1)}=fan (axis (-1) 0) (axis 1 0) z:=by
   ext x;change Kite.cap _ _ _ _ ↔ _
   rw [down_fan _ _ kp,neg_neg,axis_eta]
 rw [eq,show edgeF A B ne=frame _ _ _ from rfl,frame_fan]
 change fan (edgeF A B ne _) (edgeF A B ne _) (edgeF A B ne _) =_
 rw [edge_left,edge_right,Homeomorph.apply_symm_apply]
/-- Geometric ear deletion with no coordinate data from the caller: four
vertices, their side tests and the usual incidence of a triangulated disk. -/
theorem remove_vertex_ear (A B C D:P2)(ne:A≠B)(pos:0< side A B C)(neg:side A B D<0)
 (S:Set P2)(cs:IsCompact S)(contact:fan A B C ∩ S⊆segment ℝ A B)(neighbor:fan A B D⊆S):
 Nonempty (Plan (fan A B C ∪ S) S):=by
 let F:=edgeF A B ne
 let V:=F.symm C;let W:=F.symm D
 let X:=F ⁻¹' S
 have xp:IsCompact X:=F.isCompact_preimage.mpr cs
 have ph:0<V 1:=by dsimp [V,F];rw [edge_side];linarith
 have kh:0 < -(W 1):=by dsimp [W,F];rw [edge_side];linarith
 have top:F '' Tri (V 0) (V 1) ph=fan A B C:=upper_triangle A B C ne pos
 have bot:F '' {x:P2|Kite.cap (W 0) (-W 1) (x 0) (-x 1)}=fan A B D:=lower_triangle A B D ne neg
 have seg:F '' segment ℝ (axis (-1) 0) (axis 1 0)=segment ℝ A B:=by
   rw [show F=frame _ _ _ from rfl,frame_segment];change segment ℝ (edgeF A B ne _) (edgeF A B ne _)=_
   rw [edge_left,edge_right]
 have edge(x:P2)(hx:x∈Tri (V 0) (V 1) ph)(hs:x∈X):x 1=0:=by
   have p: F x∈segment ℝ A B:=contact ⟨top ▸ mem_image_of_mem F hx,hs⟩
   rw [←seg] at p
   obtain ⟨j,hj,h⟩:=p;exact hinge_height x (F.injective h ▸ hj)
 have adj(x:P2)(hx:Kite.cap (W 0) (-W 1) (x 0) (-x 1)):x∈X:=
   neighbor (bot ▸ mem_image_of_mem F hx)
 obtain ⟨t⟩:=delete_ear _ _ _ _ ph kh X xp edge adj
 letI:CompactSpace ↥(Tri (V 0) (V 1) ph∪X):=isCompact_iff_compactSpace.mp ((tri_compact ..).union xp)
 let lifted:=transport F _ (frame_edist (eMid A B) (eArm A B) (arm_ne ne)) t
 have rx:F '' X=S:=F.surjective.image_preimage S
 rw [←top,←rx,←image_union]
 exact ⟨lifted⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Route
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def inward (c:E)(q:ℝ)(w:Wall E):Wall E:=
 ⟨w.normal,w.unit,(1-q)*⟪w.normal,c⟫_ℝ+q*w.offset⟩
noncomputable def mix (c x:E)(q:ℝ):E:=c+q•(x-c)
theorem inside_mix (c x:E)(q:ℝ)(w:Wall E):
 ⟪w.normal,mix c x q⟫_ℝ=(1-q)*⟪w.normal,c⟫_ℝ+q*⟪w.normal,x⟫_ℝ:=by
 rw [mix,inner_add_right,real_inner_smul_right,inner_sub_right];ring
theorem tiny_cell (A:List (Wall E))(o c:E)(ho:∀w∈A,strictSide w o)(cc:c∈core A)
 (tc:IsCompact (core A)){ε:ℝ}(ep:0<ε):
 ∃(B:List (Wall E))(b:E),(∀w∈B,strictSide w b) ∧ core B⊆core A ∧ core B⊆Metric.ball c ε:=by
 obtain ⟨R,rp,rad⟩:=tc.isBounded.subset_closedBall_lt 0 c
 let q:=min 1 (ε/R)/2
 have mpos:0< min 1 (ε/R):=lt_min zero_lt_one (div_pos ep rp)
 have qp:0<q:=half_pos mpos
 have qmax:q< min 1 (ε/R):=half_lt_self mpos
 have qu:q≤1:=(qmax.trans_le (min_le_left _ _)).le
 have qR:q*R<ε:=(lt_div_iff₀ rp).mp (qmax.trans_le (min_le_right _ _))
 refine ⟨A.map (inward c q),mix c o q,?_,?_,?_⟩
 · intro w hw;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
   change ⟪v.normal,mix c o q⟫_ℝ<(1-q)*⟪v.normal,c⟫_ℝ+q*v.offset
   rw [inside_mix];exact add_lt_add_right (mul_lt_mul_of_pos_left (ho v hv) qp) _
 · intro x hx w hw
   have h:=hx (inward c q w) (List.mem_map_of_mem hw)
   have b:=cc w hw
   change ⟪w.normal,c⟫_ℝ≤w.offset at b
   change ⟪w.normal,x⟫_ℝ≤(1-q)*⟪w.normal,c⟫_ℝ+q*w.offset at h
   change ⟪w.normal,x⟫_ℝ≤w.offset
   nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr qu)]
 · intro x hx
   let y:=mix c x q⁻¹
   have ay:y∈core A:=by
     intro w hw
     have h:=hx (inward c q w) (List.mem_map_of_mem hw)
     change ⟪w.normal,x⟫_ℝ≤(1-q)*⟪w.normal,c⟫_ℝ+q*w.offset at h
     change ⟪w.normal,mix c x q⁻¹⟫_ℝ≤w.offset
     rw [inside_mix];apply le_of_mul_le_mul_left _ qp
     have eq:q*((1-q⁻¹)*⟪w.normal,c⟫_ℝ+q⁻¹*⟪w.normal,x⟫_ℝ)=(q-1)*⟪w.normal,c⟫_ℝ+⟪w.normal,x⟫_ℝ:=by field_simp [qp.ne'] <;>ring
     rw [eq];linarith
   have link:dist x c=q*dist y c:=by
     rw [dist_eq_norm,dist_eq_norm]
     change ‖x-c‖=q*‖(c+q⁻¹•(x-c))-c‖
     rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr qp.le),←mul_assoc,mul_inv_cancel₀ qp.ne',one_mul]
   rw [Metric.mem_ball,link];exact (mul_le_mul_of_nonneg_left (rad ay) qp.le).trans_lt qR
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Route
/-- Finish in an arbitrarily small packet around a prescribed point of the
last cell (possibly on its edge), without requiring the center to be a vertex
or the point to be strict interior of that cell. -/
theorem finish_cell (A:List (Wall P2))(o c:P2)(ho:∀w∈A,strictSide w o)
 (cc:c∈core A)(tc:IsCompact (core A)){ε:ℝ}(ep:0<ε):
 Nonempty (Plan (core A) (Metric.ball c ε)):=by
 obtain ⟨B,b,hb,inside,small⟩:=tiny_cell A o c ho cc tc ep
 obtain ⟨R,rp,rad⟩:=tc.isBounded.subset_closedBall_lt 0 b
 letI:CompactSpace ↥(core A):=isCompact_iff_compactSpace.mp tc
 letI:CompactSpace ↥(core A∪(∅:Set P2)):=isCompact_iff_compactSpace.mp (tc.union isCompact_empty)
 let h:C(P2,ℝ):=ContinuousMap.const _ 1
 have fit(x:core A):dist x.val b≤ max 1 R*h x.val:=by
   change dist x.val b≤ max 1 R*1;rw [mul_one];exact ((rad x.2):dist x.val b≤R).trans (le_max_right _ _)
 obtain ⟨f,f0,f1,fstay,_,fl,ft⟩:=adapted_compression A B o b ho hb inside ∅ isClosed_empty
    (by simp) h (fun _ _=>⟨by exact zero_le_one,le_rfl⟩) (by simp) (fun _=>b) (fun _ w hw=>(hb w hw).le)
    (max 1 R) (le_max_left _ _) fit R rp.le (fun _ h=>rad h)
 have fin(x:↥(core A∪(∅:Set P2))):f (1,x)∈Metric.ball c ε:=small (by simpa using f1 x)
 have result:Nonempty (Plan (core A∪∅) (Metric.ball c ε)):=⟨withPrefix f f0 fin fstay fl ft⟩
 simpa using result
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge FlatEar.Route
theorem triangle_compact (A B C:P2)(ne:A≠B)(pos:0< side A B C):IsCompact (fan A B C):=by
 rw [←upper_triangle A B C ne pos]
 exact (tri_compact ..).image (edgeF A B ne).continuous
theorem land_vertex_triangle (A B C c:P2)(ne:A≠B)(pos:0< side A B C)
 (inside:c∈fan A B C){ε:ℝ}(ep:0<ε): Nonempty (Plan (fan A B C) (Metric.ball c ε)):=by
 let F:=edgeF A B ne
 let V:=F.symm C
 have ph:0<V 1:=by dsimp [V,F];rw [edge_side];linarith
 let T:=Tri (V 0) (V 1) ph
 have top:F '' T=fan A B C:=upper_triangle A B C ne pos
 obtain ⟨x,hx,xeq⟩:=top.symm ▸ inside
 have up:0<‖eArm A B‖:=norm_pos_iff.mpr (arm_ne ne)
 let r:= ε/‖eArm A B‖
 obtain ⟨s⟩:=finish_cell (capWalls (V 0) (V 1) ph) _ x (cap_center _ _ _) hx (tri_compact ..) (div_pos ep up)
 letI:CompactSpace ↥T:=isCompact_iff_compactSpace.mp (tri_compact ..)
 let lifted:=transport F _ (frame_edist (eMid A B) (eArm A B) (arm_ne ne)) s
 have near:F '' Metric.ball x r⊆Metric.ball c ε:=by
   rintro _ ⟨y,hy,rfl⟩
   change dist (F y) c<ε;rw [←xeq,show dist (F y) (F x)=_ from frame_dist _ _ _ _ _]
   change dist y x<ε/‖eArm A B‖ at hy
   simpa [mul_comm] using (lt_div_iff₀ up).mp hy
 rw [←top]
 exact ⟨{lifted with finish:=fun p=>near (lifted.finish p)}⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge FlatEar.Route
/-- Coordinates of just three vertices, rather than a system of supporting
lines, normalized charts, deformations, or quantitative angle bounds. -/
structure Face where
 A:P2
 B:P2
 C:P2
 ne:A≠B
 ccw:0< side A B C
def Face.fill (f:Face):Set P2:=fan f.A f.B f.C
def pieces (T:List Face):Set P2:=⋃f∈T,f.fill
theorem pieces_cons (f:Face)(T:List Face):pieces (f::T)=f.fill∪pieces T:=by simp [pieces]
theorem pieces_compact (T:List Face):IsCompact (pieces T):=by
 induction T with
 | nil=>simp [pieces]
 | cons f T ih=>rw [pieces_cons];exact (triangle_compact _ _ _ f.ne f.ccw).union ih
/-- An ordinary peeling order of nondegenerate faces. Each outside face
has exactly its base in common with the remaining disk, and an incident
triangle lies across that base. No movement or layer conditions occur here. -/
inductive Peels (c:P2):List Face→Prop
| last (f:Face)(loc:c∈f.fill):Peels c [f]
| ear (f:Face)(T:List Face)(D:P2)(below:side f.A f.B D<0)
      (contact:f.fill ∩ pieces T⊆segment ℝ f.A f.B)
      (opposite:fan f.A f.B D⊆pieces T)(tail:Peels c T):Peels c (f::T)
theorem land_peeling {c:P2}{faces:List Face}(cert:Peels c faces){r:ℝ}(rp:0<r):
 Nonempty (Plan (pieces faces) (Metric.ball c r)):=by
 induction cert with
 | last f loc=>
   have all:pieces [f]=f.fill:=by simp [pieces]
   rw [all];exact land_vertex_triangle _ _ _ c f.ne f.ccw loc rp
 | ear f T D below contact opposite tail ih=>
   rw [pieces_cons]
   obtain ⟨step⟩:=remove_vertex_ear _ _ _ D f.ne f.ccw below (pieces T) (pieces_compact T) contact opposite
   obtain ⟨rest⟩:=ih
   letI:CompactSpace ↥(pieces T):=isCompact_iff_compactSpace.mp (pieces_compact _)
   letI:CompactSpace ↥(f.fill∪pieces T):=isCompact_iff_compactSpace.mp ((triangle_compact _ _ _ f.ne f.ccw).union (pieces_compact _))
   exact ⟨join step rest subset_union_right⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
open scoped InnerProductSpace
theorem all_sides_open (A:List (Wall P2)):IsOpen {x:P2|∀w∈A,strictSide w x}:=by
 induction A with
 | nil=>simp
 | cons w tail ih=>
   have parts:{x:P2|∀u∈w::tail,strictSide u x}={x:P2|strictSide w x}∩{x:P2|∀u∈tail,strictSide u x}:=by
     ext x;exact List.forall_mem_cons
   rw [parts];exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
theorem face_bulk (f:Face):(interior f.fill).Nonempty:=by
 let Z:=(edgeF f.A f.B f.ne).symm f.C
 have ph:0<Z 1:=by dsimp [Z];rw [edge_side];exact mul_pos (by norm_num) f.ccw
 let A:=capWalls (Z 0) (Z 1) ph
 let o:=axis (Z 0/3) (Z 1/3)
 have ho:o∈interior (core A):=mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset ((all_sides_open A).mem_nhds (cap_center _ _ _)) (fun _ hx w hw=>(hx w hw).le)
 rw [Face.fill,←upper_triangle f.A f.B f.C f.ne f.ccw]
 exact ⟨_,(edgeF f.A f.B f.ne).isOpenMap.image_interior_subset _ (mem_image_of_mem _ ho)⟩
theorem vary_center {cent:P2}{faces:List Face}(g:Peels cent faces):
 ∃f:Face,f.fill⊆pieces faces ∧ ∀x∈f.fill,Peels x faces:=by
 induction g with
 | last f loc=>refine ⟨f,?_,fun x hx=>Peels.last f hx⟩;simp [pieces]
 | ear f T D below contact opposite tail ih=>
   obtain ⟨r,sub,reroot⟩:=ih
   exact ⟨r,by rw [pieces_cons];exact sub.trans subset_union_right,
      fun x hx=>Peels.ear f T D below contact opposite (reroot x hx)⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume SimpleGraph
/-- Each tree adjacency is the ordinary interface between two triangles.
There are no motions, prescribed root, or prescribed removal order. -/
def EdgeFaces {I:Type*}(G:SimpleGraph I)(F:I→Set P2):Prop:=
 ∀{i j:I}, G.Adj i j → ∃(f:Face)(d:P2),
 F i=f.fill ∧ side f.A f.B d<0 ∧ f.fill ∩ F j⊆segment ℝ f.A f.B ∧ fan f.A f.B d⊆F j
universe u
theorem tree_peels_aux (n:ℕ) : ∀(I:Type u)[Fintype I],Fintype.card I=n→
    ∀(G:SimpleGraph I)(F:I→Set P2),G.IsTree→ Running G F→
    (∀i,∃f:Face,F i=f.fill)→EdgeFaces G F→
    ∃ (L:List Face)(z:P2),Peels z L ∧ pieces L=⋃i,F i:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I inst card G F tree run one edges
    classical
    cases subsingleton_or_nontrivial I with
    | inl sub =>
      letI:=sub
      letI : Nonempty I:=tree.connected.nonempty
      let i:I:=Classical.choice tree.connected.nonempty
      obtain ⟨f,eq⟩:=one i
      obtain ⟨x,xx⟩:=face_bulk f
      refine ⟨[f],x,Peels.last f (interior_subset xx),?_⟩
      have un:(⋃j,F j)=F i:=by ext x;simp [Subsingleton.elim _ i]
      simp [un,eq,pieces]
    | inr non =>
      letI:=non
      obtain ⟨k,dk⟩:=tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨p,edge,uniq⟩:=degree_eq_one_iff_existsUnique_adj.mp dk
      let S: Set I:={k}ᶜ
      have smaller:Fintype.card S<n:=by
        rw [←card];exact Fintype.card_lt_of_injective_not_surjective Subtype.val
          Subtype.val_injective (fun onto=>by obtain ⟨t,eq⟩:=onto k;exact t.property (by simpa using eq))
      have tree':(G.induce S).IsTree:=⟨tree.connected.induce_compl_singleton_of_degree_eq_one dk,tree.isAcyclic.induce S⟩
      obtain ⟨T,z,peel,all⟩:=ih _ smaller S rfl (G.induce S) (fun i=>F i.val)
          tree' (running_induce G F run S) (fun i=>one i.val) (fun adj=>edges adj)
      obtain ⟨f,D,fk,below,both,adjoin⟩:=edges edge
      have contact:f.fill∩pieces T⊆segment ℝ f.A f.B:=by
        rintro x ⟨xf,xt⟩
        obtain ⟨j,hj⟩:=mem_iUnion.mp (all.subset xt)
        exact both ⟨xf,only_parent_contact G F tree.connected run k p uniq j.val j.property ⟨fk.symm ▸ xf,hj⟩⟩
      have inside:F p⊆pieces T:=fun x hx=>all.symm.subset (mem_iUnion.mpr ⟨⟨p,edge.ne.symm⟩,hx⟩)
      refine ⟨f::T,z,Peels.ear f T D below contact (adjoin.trans inside) peel,?_⟩
      rw [pieces_cons,all,←fk];ext x;constructor
      · rintro (hk|ht)
        · exact mem_iUnion.mpr ⟨k,hk⟩
        · obtain ⟨j,hj⟩:=mem_iUnion.mp ht;exact mem_iUnion.mpr ⟨j.val,hj⟩
      · intro xx;obtain ⟨j,hj⟩:=mem_iUnion.mp xx
        by_cases eq:j=k
        · exact Or.inl (eq ▸ hj)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩)
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
/-- Each face specified by the ordinary three coordinates is nontrivial,
compact and connected. The incidence argument does not postulate these. -/
theorem fill_convex (f:Face):Convex ℝ f.fill:=by
  rintro x ⟨l,r,h,lp,rp,hp,total,rfl⟩ y ⟨L,R,H,Lp,Rp,Hp,T,rfl⟩ a b ap bp eq
  refine ⟨a*l+b*L,a*r+b*R,a*h+b*H,by positivity,by positivity,by positivity,?_,?_⟩
  · linear_combination a*total+b*T+eq
  · module
theorem fill_wide (f:Face):f.fill.Nontrivial:=by
  refine ⟨f.A,⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩,
       f.B,⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩,f.ne⟩
end FlatEar.Support
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.Hinge PaperLimit.Volume
/-- The arithmetic midpoint of an ordinary side is an interior point
of the union of the two opposite nondegenerate triangles. The small
diamond is constructed, not part of a supplied topological certificate. -/
theorem fitted_hinge_inside {A B C D : Plane} (ne : A≠B)
    (pos : 0 < side A B C) (neg : side A B D<0) :
    edgeF A B ne (axis 0 0) ∈ interior (fan A B C ∪ fan A B D) := by
  let F:=edgeF A B ne
  let V:=F.symm C;let W:=F.symm D
  have hp : 0<V 1 := by dsimp [V,F];rw [edge_side];linarith
  have kp : 0 < -(W 1) := by dsimp [W,F];rw [edge_side];linarith
  obtain ⟨k,pk,hk,lk⟩:=FlatEar.Kite.common_kite (V 0) (W 0) (V 1) (-W 1) hp kp
  let U:Set Plane:={x|k*|x 0|+|x 1|<k}
  have op : IsOpen U := by apply isOpen_lt <;> fun_prop
  have org : axis 0 0 ∈ U := by simpa [U] using pk
  have incl : F '' U ⊆ fan A B C ∪ fan A B D := by
    rintro _ ⟨x,hx,rfl⟩
    have dia:FlatEar.Kite.diamond k (x 0) (x 1):=le_of_lt (by exact hx)
    rcases le_total 0 (x 1) with plus|minus
    · left;rw [←upper_triangle A B C ne pos]
      exact mem_image_of_mem F ((capWalls_iff ..).mpr (FlatEar.Kite.small hp pk hk plus dia))
    · right;rw [←lower_triangle A B D ne neg]
      apply mem_image_of_mem F
      exact FlatEar.Kite.small kp pk lk (neg_nonneg.mpr minus) (by simpa [FlatEar.Kite.diamond] using dia)
  exact interior_mono incl ((F.isOpenMap _ op).mem_nhds (mem_image_of_mem F org) |> mem_interior_iff_mem_nhds.mpr)
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.Hinge PaperLimit.Volume
theorem chart_raw_eq (p : Plane) : rawComplex p=chart p := by
   rw [←axis_eta p,chart_axis];apply Complex.ext <;> simp [rawComplex]
theorem chord_side {a b : Plane} (ne : a≠b) (p : Plane) :
    (rawChord a b p).im=2*side a b p := by
  change ((2*rawComplex p-rawComplex a-rawComplex b)/(rawComplex b-rawComplex a)).im=_
  rw [chart_raw_eq,chart_raw_eq,chart_raw_eq]
  have den : chart b-chart a≠0:=sub_ne_zero.mpr (fun e=>ne (chart.injective e.symm))
  have eq:(2*chart p-chart a-chart b)/(chart b-chart a)=2*((chart p-chart a)/(chart b-chart a))-1:=by
    field_simp [den];ring
  rw [eq];simp [side,Complex.mul_im]
theorem hinge_at_zero {a b : Plane} (ne : a≠b) :
    rawChord a b (edgeF a b ne (axis 0 0))=0 := by
  let m:=edgeF a b ne (axis 0 0)
  have old:=edge_coords ne m
  have idm:(edgeF a b ne).symm m=axis 0 0:=(edgeF a b ne).symm_apply_apply _
  rw [idm,chart_axis] at old
  change (2*rawComplex m-rawComplex a-rawComplex b)/(rawComplex b-rawComplex a)=0
  rw [chart_raw_eq,chart_raw_eq,chart_raw_eq]
  have den : chart b-chart a≠0:=sub_ne_zero.mpr (fun e=>ne (chart.injective e.symm))
  have z : 2*((chart m-chart a)/(chart b-chart a))-1=0:=by simpa using old.symm
  field_simp [den] at z ⊢
  linear_combination z
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support PaperLimit.Volume
theorem side_axis (x a y b z c:ℝ) :
    side (axis x a) (axis y b) (axis z c)=
    ((c-a)*(y-x)-(z-x)*(b-a))/((y-x)^2+(b-a)^2) := by
  unfold side;rw [Complex.div_im,←sub_div,Complex.normSq_apply]
  simp [chart_axis,Complex.sub_im,Complex.sub_re];ring
end ChartZoom.Roll
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
theorem vertical_segment {x a b:ℝ} (ab:a≤b) (p:P2) :
    p∈segment ℝ (axis x a) (axis x b) ↔ p 0=x ∧ p 1∈Icc a b := by
  constructor
  · rintro ⟨l,r,lp,rp,total,eq⟩
    have X:=congrArg (fun z:P2=>z 0) eq
    have Y:=congrArg (fun z:P2=>z 1) eq
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis₀,axis₁] at X Y
    exact ⟨by nlinarith [congrArg (fun q:ℝ=>q*x) total],⟨by nlinarith [mul_nonneg rp (sub_nonneg.mpr ab),congrArg (fun q:ℝ=>q*a) total],by nlinarith [mul_nonneg lp (sub_nonneg.mpr ab),congrArg (fun q:ℝ=>q*b) total]⟩⟩
  · rintro ⟨X,lo,hi⟩
    rcases eq_or_lt_of_le ab with same|strict
    · subst b;have Y:p 1=a:=le_antisymm hi lo
      have eq:p=axis x a:=by ext i;fin_cases i;exact X;exact Y
      rw [eq];exact left_mem_segment ..
    let t:ℝ:=(p 1-a)/(b-a)
    have den:=sub_pos.mpr strict
    have eq:t*(b-a)=p 1-a:=div_mul_cancel₀ _ den.ne'
    have low:0≤t:=div_nonneg (sub_nonneg.mpr lo) den.le
    have top:t≤1:=(div_le_one₀ den).mpr (by linarith)
    refine ⟨1-t,t,sub_nonneg.mpr top,low,by ring,?_⟩
    ext i;fin_cases i
    · change (1-t)*x+t*x=p 0;rw [X];ring
    · change (1-t)*a+t*b=p 1;linarith
/-- Each triangle's full vertical section, including the two extreme
columns. The right edge of the complete polygon can genuinely be a tip. -/
theorem vertical_fan {x y a b d:ℝ} (ab:a≤b) (p:P2) :
    p∈fan (axis x a) (axis x b) (axis y d) ↔
    ∃t∈Icc (0:ℝ) 1,p 0=(1-t)*x+t*y ∧ ∃z∈Icc a b,p 1=(1-t)*z+t*d:=by
  rw [fan_from_interval];constructor
  · rintro ⟨t,tb,v,vs,eq⟩
    obtain ⟨X,Y⟩:=(vertical_segment ab v).mp vs
    refine ⟨t,tb,?_,v 1,Y,?_⟩
    · rw [eq];change (1-t)*(v 0)+t*y=_;rw [X]
    · rw [eq];rfl
  · rintro ⟨t,th,X,z,zs,Y⟩
    refine ⟨t,th,axis x z,(vertical_segment ab _).mpr ⟨rfl,zs⟩,?_⟩
    ext i;fin_cases i
    · exact X
    · exact Y
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
theorem fan_cycle (A B C:P2) : fan A B C=fan C A B := by
  ext p;constructor
  · rintro ⟨l,r,h,lp,rp,hp,T,eq⟩
    exact ⟨h,l,r,hp,lp,rp,by linarith,by rw [eq];abel⟩
  · rintro ⟨h,l,r,hp,lp,rp,T,eq⟩
    exact ⟨l,r,h,lp,rp,hp,by linarith,by rw [eq];abel⟩
end FlatEar.Support
end

section
namespace PaperLimit.Volume
open Set
/-- Each vertical fiber of a genuine trapezoid splits exactly at the
lower-left-to-upper-right diagonal. No strict slope or general position,
and zero widths at either end are harmless. -/
theorem trapezoid_split (a b c d t y:ℝ)(ab:a≤b)(cd:c≤d)(t0:0≤t)(t1:t≤1):
  y∈Icc ((1-t)*a+t*c) ((1-t)*b+t*d) ↔
  (∃z∈Icc a b,y=(1-t)*z+t*d) ∨ (∃z∈Icc c d,y=(1-t)*a+t*z):=by
  constructor
  · intro hy
    by_cases diag:(1-t)*a+t*d≤y
    · left;by_cases full:t=1
      · subst t;refine ⟨a,⟨le_rfl,ab⟩,?_⟩;simp at hy diag ⊢;exact diag.antisymm hy.2 |>.symm
      · have den:0<1-t:=by linarith [lt_of_le_of_ne t1 full]
        refine ⟨(y-t*d)/(1-t),⟨(le_div_iff₀ den).mpr (by nlinarith only [diag]),
          (div_le_iff₀ den).mpr (by nlinarith only [hy.2])⟩,?_⟩
        field_simp [den.ne'] <;> ring
    · right
      have tp:0<t:=by
        by_contra! h
        have eq:t=0:=by linarith
        subst t
        apply diag
        simpa using hy.1
      refine ⟨(y-(1-t)*a)/t,⟨(le_div_iff₀ tp).mpr (by nlinarith only [hy.1]),
         (div_le_iff₀ tp).mpr (by nlinarith only [le_of_not_ge diag])⟩,?_⟩
      field_simp [tp.ne'] <;> ring
  · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨add_le_add (mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr t1)) (mul_le_mul_of_nonneg_left cd t0),
      add_le_add (mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr t1)) le_rfl⟩
    · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.1 t0),
      add_le_add (mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr t1)) (mul_le_mul_of_nonneg_left hz.2 t0)⟩
end PaperLimit.Volume
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
theorem fan_flip (A B C:P2):fan B A C=fan A B C:=by
  ext x;constructor
  · rintro ⟨l,r,h,lp,rp,hp,total,eq⟩;exact ⟨r,l,h,rp,lp,hp,by linarith,by rw [eq];abel⟩
  · rintro ⟨l,r,h,lp,rp,hp,total,eq⟩;exact ⟨r,l,h,rp,lp,hp,by linarith,by rw [eq];abel⟩
theorem side_flip (A B C:P2)(ne:A≠B):side B A C= -side A B C:=by
  have n:chart B-chart A≠0:=sub_ne_zero.mpr (fun z=>ne (chart.injective z.symm))
  have n':chart A-chart B≠0:=sub_ne_zero.mpr (fun z=>ne (chart.injective z))
  have e:(chart C-chart B)/(chart A-chart B)=1-(chart C-chart A)/(chart B-chart A):=by
    field_simp [n,n'];ring
  simp [side,e]
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume
/-- Actual sheet territory in a vertical slab, given solely by its two
end intervals and linear interpolation, not by any chosen triangulation. -/
def stripWindow (x y a b c d:ℝ):Set P2:=
 {p|∃t∈Icc (0:ℝ) 1,p 0=(1-t)*x+t*y ∧
 p 1∈Icc ((1-t)*a+t*c) ((1-t)*b+t*d)}
theorem strip_window_tiles {x y a b c d:ℝ} (ab:a≤b)(cd:c≤d) :
  stripWindow x y a b c d=
    fan (axis x a) (axis y d) (axis x b) ∪ fan (axis y c) (axis y d) (axis x a) := by
  have up : fan (axis x a) (axis x b) (axis y d)=fan (axis x a) (axis y d) (axis x b):=
    (fan_cycle ..).trans (fan_flip ..)
  rw [←up];ext p;constructor
  · rintro ⟨t,tb,X,Y⟩
    rcases (trapezoid_split a b c d t (p 1) ab cd tb.1 tb.2).mp Y with l|r
    · exact Or.inl ((vertical_fan ab p).mpr ⟨t,tb,X,l⟩)
    · right;apply (vertical_fan cd p).mpr
      obtain ⟨z,zs,Z⟩:=r
      refine ⟨1-t,⟨by linarith [tb.2],by linarith [tb.1]⟩,by linarith, z,zs,?_⟩
      linarith
  · rintro (l|r)
    · obtain ⟨t,tb,X,Y⟩:=(vertical_fan ab _).mp l
      exact ⟨t,tb,X,(trapezoid_split a b c d t (p 1) ab cd tb.1 tb.2).mpr (Or.inl Y)⟩
    · obtain ⟨s,sb,X,z,zs,Y⟩:=(vertical_fan cd _).mp r
      let t:=1-s
      have tb:t∈Icc (0:ℝ) 1:=⟨by dsimp [t];linarith [sb.2],by dsimp [t];linarith [sb.1]⟩
      refine ⟨t,tb,by dsimp [t];linarith,(trapezoid_split a b c d t _ ab cd tb.1 tb.2).mpr (Or.inr ⟨z,zs,?_⟩)⟩
      dsimp [t];linarith
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support FlatEar.Hinge OMA.S_mo_395834
theorem rise_mix(f:Form)(a b t:ℝ):
 riseLine f ((1-t)*a+t*b)=(1-t)*riseLine f a+t*riseLine f b:=by unfold riseLine;ring
theorem affine_window {a b:ℝ}(ab:a<b)(f g:Form)(p:P2):
 p∈stripWindow a b (riseLine f a) (riseLine g a) (riseLine f b) (riseLine g b) ↔
 p 0∈Icc a b ∧ p 1∈Icc (riseLine f (p 0)) (riseLine g (p 0)):=by
 constructor
 · rintro ⟨t,tb,X,Y⟩;rw [X,rise_mix,rise_mix]
   refine ⟨⟨?_,?_⟩,Y⟩
   · nlinarith only [mul_nonneg tb.1 (sub_nonneg.mpr ab.le)]
   · nlinarith only [mul_nonneg (sub_nonneg.mpr tb.2) (sub_nonneg.mpr ab.le)]
 · rintro ⟨X,Y⟩;let t:ℝ:=(p 0-a)/(b-a)
   have pos:=sub_pos.mpr ab
   have tt:t∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr X.1) pos.le,(div_le_one₀ pos).mpr (by linarith [X.2])⟩
   have rhs:t*(b-a)=p 0-a:=div_mul_cancel₀ _ pos.ne'
   have eq:p 0=(1-t)*a+t*b:=by linarith only [rhs]
   exact ⟨t,tt,eq,by simpa only [eq,rise_mix] using Y⟩
/-- Cover up to critical columns even if one end interval has collapsed
to a point. Every point on the edge/corner is a limit of authentic raw
points, not just of vertices of a larger artificial polygon. -/
theorem closed_band {U:Set P2}(cl:IsClosed U){a b:ℝ}(ab:a<b)(f g:Form)
 (done:∀x∈Ioo a b,∀y,y∈Icc (riseLine f x) (riseLine g x) → axis x y∈U)
 (order:∀x∈Ioo a b,riseLine f x≤riseLine g x):
 stripWindow a b (riseLine f a) (riseLine g a) (riseLine f b) (riseLine g b)⊆U:=by
 intro p hp;obtain ⟨xp,yp⟩:=(affine_window ab f g p).mp hp
 obtain ⟨s,t,sp,tp,tot,mix⟩:=(segment_eq_Icc (yp.1.trans yp.2)).symm.subset yp
 let h:=fun z=>axis z (s*riseLine f z+t*riseLine g z)
 have co:Continuous h:=by unfold h axis riseLine;fun_prop
 have sub:Ioo a b⊆h ⁻¹' U:=by
   intro z zw;apply done z zw;show _ ∈Icc _ _
   have ord:=order z zw
   exact ⟨by nlinarith only [mul_nonneg tp (sub_nonneg.mpr ord),congrArg (fun q:ℝ=>q*riseLine f z) tot],
          by nlinarith only [mul_nonneg sp (sub_nonneg.mpr ord),congrArg (fun q:ℝ=>q*riseLine g z) tot]⟩
 have full:=closure_minimal sub (cl.preimage co)
 rw [closure_Ioo ab.ne] at full
 have eq:h (p 0)=p:=by
   ext i;fin_cases i
   · rfl
   · exact mix
 exact eq ▸ full xp
end FlatEar.PolyDescription
end

section
namespace PaperLimit.Volume
open Set
/-- Vertical atoms are taken from ONE common endpoint table for each
global column. Thus two intervals from opposite sides may share an atom,
but can never have properly overlapping distinct atoms. -/
def AdjCut (S:Finset ℝ)(a b:ℝ):Prop:=a∈S ∧ b∈S ∧ a<b ∧ ∀t∈S,t∉Ioo a b
theorem adjacent_through (S:Finset ℝ){a b z:ℝ}(aS:a∈S)(bS:b∈S)(ab:a<b)(zI:z∈Icc a b):
 ∃u v:ℝ,AdjCut S u v ∧ a≤u ∧ v≤b ∧ z∈Icc u v:=by
 classical
 by_cases low:z=a
 · subst z
   let T:=S.filter (fun t=>a<t)
   have ne:T.Nonempty:=⟨b,Finset.mem_filter.mpr ⟨bS,ab⟩⟩
   let v:=T.min' ne
   have vs:=Finset.mem_filter.mp (Finset.min'_mem T ne)
   refine ⟨a,v,⟨aS,vs.1,vs.2,?_⟩,le_rfl,Finset.min'_le _ b (Finset.mem_filter.mpr ⟨bS,ab⟩),le_rfl,vs.2.le⟩
   intro t ts tw;exact tw.2.not_ge (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ts,tw.1⟩))
 · have az:a<z:=lt_of_le_of_ne zI.1 (Ne.symm low)
   let T:=S.filter (fun t=>t<z)
   have ne:T.Nonempty:=⟨a,Finset.mem_filter.mpr ⟨aS,az⟩⟩
   let u:=T.max' ne
   have us:=Finset.mem_filter.mp (Finset.max'_mem T ne)
   let R:=S.filter (fun t=>z≤t)
   have nz:R.Nonempty:=⟨b,Finset.mem_filter.mpr ⟨bS,zI.2⟩⟩
   let v:=R.min' nz
   have vs:=Finset.mem_filter.mp (Finset.min'_mem R nz)
   refine ⟨u,v,⟨us.1,vs.1,us.2.trans_le vs.2,?_⟩,
     Finset.le_max' _ a (Finset.mem_filter.mpr ⟨aS,az⟩),Finset.min'_le _ b (Finset.mem_filter.mpr ⟨bS,zI.2⟩),us.2.le,vs.2⟩
   intro t ts tw;by_cases tz:t<z
   · exact tw.1.not_ge (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ts,tz⟩))
   · exact tw.2.not_ge (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ts,le_of_not_gt tz⟩))
theorem atom_order {S:Finset ℝ}{a b c d:ℝ}(p:AdjCut S a b)(q:AdjCut S c d):
 (a=c ∧ b=d) ∨ b≤c ∨ d≤a:=by
 by_cases bc:b≤c
 · exact Or.inr (Or.inl bc)
 by_cases da:d≤a
 · exact Or.inr (Or.inr da)
 have ac:a=c:=by
   rcases lt_trichotomy a c with h|h|h
   · exact False.elim (p.2.2.2 c q.1 ⟨h,lt_of_not_ge bc⟩)
   · exact h
   · exact False.elim (q.2.2.2 a p.1 ⟨h,lt_of_not_ge da⟩)
 refine Or.inl ⟨ac,?_⟩
 rcases lt_trichotomy b d with h|h|h
 · exact False.elim (q.2.2.2 b p.2.1 ⟨ac ▸ p.2.2.1,h⟩)
 · exact h
 · exact False.elim (p.2.2.2 d q.2.1 ⟨ac.symm ▸ q.2.2.1,h⟩)
end PaperLimit.Volume
end

section
namespace MeshLimit
open Set PaperLimit.Volume
/-- Recover all boundary columns, including tangencies and degenerate
end-sections: a finite closed mesh contained in the raw blank that covers
all ordinary slabs already covers the entire registered material disk. -/
theorem all_slabs_cover {I:Type*} [Fintype I](P:Blank)(x y:C(P.region,ℝ))
  (xy:∀p q:P.region,x p=x q→y p=y q→p=q)(C:Finset ℝ)(F:I→Set Plane)
  (closed:∀i,IsClosed (F i))(within:∀i,F i ⊆ P.region)
  (slabs:∀p:P.region,x p∉C→∃i,p.val∈F i): (⋃i,F i)=P.region:=by
 classical
 let S:=⋃i,F i
 let good:=(Subtype.val:P.region→Plane) ⁻¹' S
 have covered:=discard_line_pieces P good ((isClosed_iUnion_of_finite closed).preimage continuous_subtype_val)
   (fun c:C=>{p|x p=c.val}) (fun _=>isClosed_eq x.continuous continuous_const)
   (fun c=>⟨y,y.continuous.continuousOn,fun p a q b h=>xy p q (a.trans b.symm) h⟩)
   (fun p=>by
       by_cases ex:x p∈C
       · exact Or.inr ⟨⟨x p,ex⟩,rfl⟩
       · exact Or.inl (mem_iUnion.mpr (slabs p ex)))
 apply Subset.antisymm (iUnion_subset within)
 intro p hp
 have:(⟨p,hp⟩:P.region)∈good:=covered.symm ▸ mem_univ _
 exact this
end MeshLimit
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support OMA.S_mo_395834 Astra3.PaperGeometry.MeshLimit PaperLimit.Volume
abbrev SliceID (C:Finset ℝ):={p:(↥C)×(↥C) // AdjCut C p.1.val p.2.val}
def ix {C:Finset ℝ}(j:SliceID C):ℝ:=j.val.1.val
def jx {C:Finset ℝ}(j:SliceID C):ℝ:=j.val.2.val
def land (P:Blank)(x y:ℝ)(f g:Form):Prop:=
 (∀s∈Ioo x y,riseLine f s<riseLine g s) ∧
 (∀s∈Icc x y,axis s (riseLine f s)∈frontier P.region ∧ axis s (riseLine g s)∈frontier P.region) ∧
 stripWindow x y (riseLine f x) (riseLine g x) (riseLine f y) (riseLine g y)⊆P.region
/-- One finite decomposition of the raw blank; cells are affine
trapezoids, can collapse at a tip and have genuine boundary corners.
The original material at every event column is included. -/
theorem finite_windows (P:Blank):∃(C:Finset ℝ)(n:SliceID C→ℕ)(L U:(j:SliceID C)→Fin (n j)→Form),
 (∀j i,land P (ix j) (jx j) (L j i) (U j i)) ∧
 (∀j i k,i≠k→∀x∈Ioo (ix j) (jx j),
 Disjoint (Icc (riseLine (L j i) x) (riseLine (U j i) x)) (Icc (riseLine (L j k) x) (riseLine (U j k) x))) ∧
 (⋃v:((j:SliceID C)×Fin (n j)),stripWindow (ix v.1) (jx v.1)
 (riseLine (L v.1 v.2) (ix v.1)) (riseLine (U v.1 v.2) (ix v.1))
 (riseLine (L v.1 v.2) (jx v.1)) (riseLine (U v.1 v.2) (jx v.1)))=P.region:=by
 classical
 obtain ⟨O,slabs⟩:=native_bands P
 obtain ⟨disk⟩:=P.disk
 have cp:IsCompact P.region:=isCompact_iff_compactSpace.mpr disk.symm.compactSpace
 have ne:=P.hasInterior.mono (interior_subset (s:=P.region))
 have cc:Continuous (fun p:P2=>p 0):=by fun_prop
 obtain ⟨p,hp,mn⟩:=cp.exists_isMinOn ne cc.continuousOn
 obtain ⟨q,hq,mx⟩:=cp.exists_isMaxOn ne cc.continuousOn
 let a:=p 0-1;let b:=q 0+1
 let C:=insert a (insert b O)
 have left:a∈C:=Finset.mem_insert_self ..
 have right:b∈C:=Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
 have sub:O⊆C:=fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
 have lt:a<b:=by have hh:=mn hq;change p 0≤q 0 at hh;dsimp [a,b];linarith
 have field(j:SliceID C):=slabs (Ioo (ix j) (jx j)) isOpen_Ioo isPreconnected_Ioo
   (Set.disjoint_left.mpr (fun x xx xo=>j.property.2.2.2 x (sub xo) xx))
   ((ix j+jx j)/2) (show (ix j+jx j)/2∈Ioo (ix j) (jx j) by
     have jj:ix j<jx j:=j.property.2.2.1;constructor <;> linarith)
 choose n L U strict separate sec edges using field
 refine ⟨C,n,L,U,?_,separate,?_⟩
 · intro j i;have lt':ix j<jx j:=j.property.2.2.1
   refine ⟨strict j i,?_,closed_band cp.isClosed lt' _ _ (fun x hx y hy=>(sec j x hx y).mpr ⟨i,hy⟩)
       (fun x hx=>(strict j i x hx).le)⟩
   simpa only [closure_Ioo lt'.ne] using edges j i
 · let xs:C(P.region,ℝ):=⟨fun z=>z.val 0,by fun_prop⟩
   let ys:C(P.region,ℝ):=⟨fun z=>z.val 1,by fun_prop⟩
   apply all_slabs_cover P xs ys (fun u v h k=>Subtype.ext (by ext d;fin_cases d;exact h;exact k)) C
   · intro v
     have lt':ix v.1<jx v.1:=v.1.property.2.2.1
     have eq:∀z:P2,z∈stripWindow (ix v.1) (jx v.1) _ _ _ _ ↔ _:=fun z=>affine_window lt' (L v.1 v.2) (U v.1 v.2) z
     have setEq:stripWindow (ix v.1) (jx v.1) (riseLine (L v.1 v.2) (ix v.1)) (riseLine (U v.1 v.2) (ix v.1)) (riseLine (L v.1 v.2) (jx v.1)) (riseLine (U v.1 v.2) (jx v.1)) =
       ((fun z:P2=>z 0) ⁻¹' Icc (ix v.1) (jx v.1)) ∩
       {z:P2|riseLine (L v.1 v.2) (z 0)≤z 1} ∩ {z:P2|z 1≤riseLine (U v.1 v.2) (z 0)}:=by
       ext z;rw [eq];exact and_assoc.symm
     rw [setEq];unfold riseLine
     exact ((isClosed_Icc.preimage cc).inter (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))
   · intro v;exact closed_band cp.isClosed v.1.property.2.2.1 _ _ (fun x hx y hy=>(sec _ x hx y).mpr ⟨v.2,hy⟩)
       (fun x hx=>(strict _ _ x hx).le)
   · intro z away
     change z.val 0∉C at away
     have low:=mn z.property;have high:=mx z.property
     change p 0≤z.val 0 at low;change z.val 0≤q 0 at high
     have zz:z.val 0∈Icc a b:=⟨by dsimp [a];linarith,by dsimp [b];linarith⟩
     obtain ⟨x,y,c,_,_,between⟩:=adjacent_through C left right lt zz
     let j:SliceID C:=⟨(⟨x,c.1⟩,⟨y,c.2.1⟩),c⟩
     have openX:z.val 0∈Ioo (ix j) (jx j):=
       ⟨lt_of_le_of_ne between.1 (fun s=>away (s ▸ j.val.1.property)),lt_of_le_of_ne between.2 (fun s=>away (s.symm ▸ j.val.2.property))⟩
     have material:axis (z.val 0) (z.val 1)∈P.region:=by rw [axis_eta];exact z.property
     obtain ⟨i,yi⟩:=(sec j _ openX _).mp material
     exact ⟨⟨j,i⟩,(affine_window c.2.2.1 _ _ _).mpr ⟨between,yi⟩⟩
end FlatEar.PolyDescription
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume
/-- The subtriangles with vertical side equal to a global column atom. -/
def markedFans (x y a b d:ℝ)(S:Finset ℝ):Set P2:=
 {p|∃u v:ℝ,AdjCut S u v ∧ a≤u ∧ v≤b ∧ p∈fan (axis x u) (axis x v) (axis y d)}
theorem mark_positive_side {x y a b d:ℝ}{S:Finset ℝ}(aS:a∈S)(bS:b∈S)(lt:a<b):
 markedFans x y a b d S=fan (axis x a) (axis x b) (axis y d):=by
 ext p;rw [vertical_fan lt.le];constructor
 · rintro ⟨u,v,cut,au,vb,hit⟩
   obtain ⟨t,tb,X,z,zij,Y⟩:=(vertical_fan cut.2.2.1.le p).mp hit
   exact ⟨t,tb,X,z,⟨au.trans zij.1,zij.2.trans vb⟩,Y⟩
 · rintro ⟨t,tb,X,z,zz,Y⟩
   obtain ⟨u,v,cut,au,vb,zuv⟩:=adjacent_through S aS bS lt zz
   exact ⟨u,v,cut,au,vb,(vertical_fan cut.2.2.1.le p).mpr ⟨t,tb,X,z,zuv,Y⟩⟩
theorem mark_collapsed_side {x y a c d e:ℝ}{S:Finset ℝ}(cS:c∈S)(dS:d∈S)(cd:c<d)(ee:e∈Icc c d):
 fan (axis x a) (axis x a) (axis y e) ⊆ markedFans y x c d a S:=by
 rw [mark_positive_side cS dS cd];intro p hp
 obtain ⟨t,tb,X,z,zz,Y⟩:=(vertical_fan le_rfl p).mp hp
 have za:z=a:=le_antisymm zz.2 zz.1;subst z
 apply (vertical_fan cd.le p).mpr
 exact ⟨1-t,⟨by linarith [tb.2],by linarith [tb.1]⟩,by linarith,e,ee,by linarith⟩
theorem mark_zero {x y a d:ℝ}{S:Finset ℝ}:markedFans x y a a d S=∅:=by
 apply eq_empty_iff_forall_notMem.mpr
 rintro p ⟨u,v,cut,au,va,_⟩;exact cut.2.2.1.not_ge (va.trans au)
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume
/-- Uniform fan triangulation with actual column atom cuts on both
sides, including strongly unequal fans and one-point end columns. -/
theorem marked_window {x y a b c d:ℝ}{S T:Finset ℝ}(aS:a∈S)(bS:b∈S)(cT:c∈T)(dT:d∈T)
 (ab:a≤b)(cd:c≤d)(some:a<b ∨ c<d):
 stripWindow x y a b c d = markedFans x y a b d S ∪ markedFans y x c d a T:=by
 have flip:fan (axis x a) (axis x b) (axis y d)=fan (axis x a) (axis y d) (axis x b):=
    (fan_cycle ..).trans (fan_flip ..)
 rw [strip_window_tiles ab cd,←flip]
 rcases lt_or_eq_of_le ab with ab'|same
 · rw [mark_positive_side aS bS ab']
   rcases lt_or_eq_of_le cd with cd'|eq
   · rw [mark_positive_side cT dT cd']
   · subst d;rw [mark_zero,union_empty]
     apply union_eq_left.mpr
     rw [←mark_positive_side aS bS ab'];exact mark_collapsed_side aS bS ab' ⟨le_rfl,ab⟩
 · subst b
   have cd':c<d:=some.resolve_left (lt_irrefl _)
   rw [mark_zero,empty_union,mark_positive_side cT dT cd']
   apply union_eq_right.mpr
   rw [←mark_positive_side cT dT cd'];exact mark_collapsed_side cT dT cd' ⟨cd,le_rfl⟩
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set PaperLimit.Volume
theorem forbid_open_atom {a b z:ℝ}{S:Finset ℝ}(cut:AdjCut S a b)(inS:z∈S)
 {l r:ℝ}(lp:0<l)(rp:0<r)(total:l+r=1)(sum:z=l*a+r*b):False:=by
 apply cut.2.2.2 z inS
 exact ⟨by nlinarith only [sum,mul_pos rp (sub_pos.mpr cut.2.2.1),congrArg (fun q:ℝ=>q*a) total],
   by nlinarith only [sum,mul_pos lp (sub_pos.mpr cut.2.2.1),congrArg (fun q:ℝ=>q*b) total]⟩
def globalVertex (C:Finset ℝ)(S:ℝ→Finset ℝ)(p:P2):Prop:=p 0∈C ∧ p 1∈S (p 0)
def uncutSide (C:Finset ℝ)(S:ℝ→Finset ℝ)(p q:P2):Prop:=
 AdjCut C (p 0) (q 0) ∨ AdjCut C (q 0) (p 0) ∨
 p 0=q 0 ∧ (AdjCut (S (p 0)) (p 1) (q 1) ∨ AdjCut (S (p 0)) (q 1) (p 1))
/-- One global weighted predicate certifies every side: a sloping edge
has no critical column in its open interior; an upright edge spans
exactly one atom of the global column endpoint table. -/
theorem no_t_junction {C:Finset ℝ}{S:ℝ→Finset ℝ}{a b v:P2}
 (gv:globalVertex C S v)(side:uncutSide C S a b):v∉openSegment ℝ a b:=by
 rintro ⟨l,r,lp,rp,total,eq⟩
 have coord(i:Fin 2):v i=l*(a i)+r*(b i):=congrArg (fun p:P2=>p i) eq.symm
 have sw(i:Fin 2):v i=r*(b i)+l*(a i):=by rw [coord];ring
 rcases side with cut|cut|⟨same,cut⟩
 · exact forbid_open_atom cut gv.1 lp rp total (coord _)
 · exact forbid_open_atom cut gv.1 rp lp (by linarith) (sw _)
 · have X:v 0=a 0:=by
     have h:=coord 0;rw [←same] at h;nlinarith only [h,congrArg (fun q:ℝ=>q*(a 0)) total]
   have inS:v 1∈S (a 0):= X ▸ gv.2
   rcases cut with cut|cut
   · exact forbid_open_atom cut inS lp rp total (coord _)
   · exact forbid_open_atom cut inS rp lp (by linarith) (sw _)
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support FlatEar.Hinge OMA.S_mo_395834 PaperLimit.Volume
variable {C:Finset ℝ}{n:SliceID C→ℕ}
abbrev WindowNode (C:Finset ℝ)(n:SliceID C→ℕ):= (j:SliceID C)×Fin (n j)
noncomputable def capTable (L U:(j:SliceID C)→Fin (n j)→Form)(x:ℝ):Finset ℝ:=by
 classical
 exact Finset.univ.biUnion (fun v:WindowNode C n=>
   if x=ix v.1 ∨ x=jx v.1 then {riseLine (L v.1 v.2) x,riseLine (U v.1 v.2) x} else ∅)
theorem cap_mem (L U:(j:SliceID C)→Fin (n j)→Form)(j:SliceID C)(i:Fin (n j)){x:ℝ}
 (hit:x=ix j ∨ x=jx j):riseLine (L j i) x∈capTable L U x ∧ riseLine (U j i) x∈capTable L U x:=by
 classical
 constructor <;> apply Finset.mem_biUnion.mpr <;> exact ⟨⟨j,i⟩,Finset.mem_univ _,by simp [hit]⟩
theorem caps_true (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i)){x y:ℝ}(member:y∈capTable L U x):
 axis x y∈frontier P.region:=by
 classical
 obtain ⟨v,_,hit⟩:=Finset.mem_biUnion.mp member
 split at hit
 · rename_i h
   have inside:x∈Icc (ix v.1) (jx v.1):=by
     rcases h with z|z
     · rw [z];exact left_mem_Icc.mpr v.1.property.2.2.1.le
     · rw [z];exact right_mem_Icc.mpr v.1.property.2.2.1.le
   have e:=(real v.1 v.2).2.1 x inside
   simp only [Finset.mem_insert,Finset.mem_singleton] at hit
   exact hit.elim (fun z=>z.symm ▸ e.1) (fun z=>z.symm ▸ e.2)
 · exact False.elim (Finset.notMem_empty _ hit)
theorem land_end_width {P:Blank}{a b:ℝ}(ab:a<b){f g:Form}(h:land P a b f g):
 riseLine f a≤riseLine g a ∧ riseLine f b≤riseLine g b ∧
 (riseLine f a<riseLine g a ∨ riseLine f b<riseLine g b):=by
 have order:Ioo a b ⊆ {x|riseLine f x≤riseLine g x}:=fun x hx=>(h.1 x hx).le
 have full:=closure_minimal order (show IsClosed {x|riseLine f x≤riseLine g x} by unfold riseLine;exact isClosed_le (by fun_prop) (by fun_prop))
 rw [closure_Ioo ab.ne] at full
 have left:=full (left_mem_Icc.mpr ab.le);have right:=full (right_mem_Icc.mpr ab.le)
 refine ⟨left,right,?_⟩
 have mid:=(h.1 ((1-(1/2:ℝ))*a+(1/2:ℝ)*b) ⟨by linarith,by linarith⟩)
 rw [rise_mix,rise_mix] at mid
 by_contra! no;linarith [no.1,no.2]
end FlatEar.PolyDescription
end

section
namespace FlatEar.Support
open Set Astra3.PaperGeometry.ChartZoom.Roll
theorem coord_den {x y:P2}(ne:x≠y):0<(y 0-x 0)^2+(y 1-x 1)^2:=by
  by_contra! h
  have u:y 0=x 0:=by nlinarith [sq_nonneg (y 1-x 1),sq_nonneg (y 0-x 0)]
  have v:y 1=x 1:=by nlinarith [sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1)]
  apply ne;ext i;fin_cases i <;> first |exact u.symm|exact v.symm
theorem side_formula (x y z:P2):side x y z=
 ((z 1-x 1)*(y 0-x 0)-(z 0-x 0)*(y 1-x 1))/((y 0-x 0)^2+(y 1-x 1)^2):=by
  simpa only [axis_eta] using side_axis (x 0) (x 1) (y 0) (y 1) (z 0) (z 1)
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume
structure Upright where
 x:ℝ
 y:ℝ
 a:ℝ
 b:ℝ
 d:ℝ
 diff:x≠y
 proper:a<b
def Upright.body(H:Upright):Set P2:=fan (axis H.x H.a) (axis H.x H.b) (axis H.y H.d)
def Upright.vertices(H:Upright):Set P2:={axis H.x H.a,axis H.x H.b,axis H.y H.d}
theorem upright_face (H:Upright):∃F:Face,F.fill=H.body ∧ {F.A,F.B,F.C}=H.vertices:=by
 let A:=axis H.x H.a;let B:=axis H.x H.b;let D:=axis H.y H.d
 have ne:A≠B:=fun h=>H.proper.ne (congrArg (fun p:P2=>p 1) h)
 have det:side A B D ≠ 0:=by
   rw [side_formula];apply div_ne_zero _ (coord_den ne).ne'
   change (H.d-H.a)*(H.x-H.x)-(H.y-H.x)*(H.b-H.a)≠0
   simpa only [sub_self,mul_zero,zero_sub,neg_ne_zero] using mul_ne_zero (sub_ne_zero.mpr H.diff.symm) (sub_ne_zero.mpr H.proper.ne')
 rcases lt_or_gt_of_ne det with s|s
 · let F:Face:=⟨B,A,D,ne.symm,by rw [side_flip A B D ne];linarith⟩
   exact ⟨F,fan_flip ..,by ext p;change p∈({B,A,D}:Set P2) ↔ p∈({A,B,D}:Set P2);simp only [mem_insert_iff,mem_singleton_iff];tauto⟩
 · exact ⟨⟨A,B,D,ne,s⟩,rfl,rfl⟩
theorem upright_sides {C:Finset ℝ}{Table:ℝ→Finset ℝ}(H:Upright)
 (cols:AdjCut C H.x H.y ∨ AdjCut C H.y H.x)(base:AdjCut (Table H.x) H.a H.b):
 ∀p∈H.vertices,∀q∈H.vertices,p≠q→uncutSide C Table p q:=by
 intro p hp q hq pq
 change p∈({axis H.x H.a,axis H.x H.b,axis H.y H.d}:Set P2) at hp
 change q∈({axis H.x H.a,axis H.x H.b,axis H.y H.d}:Set P2) at hq
 simp only [mem_insert_iff,mem_singleton_iff] at hp hq
 rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> unfold uncutSide <;>
   simp only [axis₀,axis₁] <;> first |exact False.elim (pq rfl)|tauto
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support FlatEar.Hinge OMA.S_mo_395834 PaperLimit.Volume
variable {C:Finset ℝ}{n:SliceID C→ℕ}
def bx (j:SliceID C)(s:Bool):ℝ:=if s then jx j else ix j
def ax (j:SliceID C)(s:Bool):ℝ:=if s then ix j else jx j
noncomputable def tip (L U:(j:SliceID C)→Fin (n j)→Form)(w:WindowNode C n)(s:Bool):ℝ:=
 if s then riseLine (L w.1 w.2) (ix w.1) else riseLine (U w.1 w.2) (jx w.1)
abbrev Tags (L U:(j:SliceID C)→Fin (n j)→Form):=
 (w:WindowNode C n) × (s:Bool) × ((↥(capTable L U (bx w.1 s)))×(↥(capTable L U (bx w.1 s))))
def Admiss (L U:(j:SliceID C)→Fin (n j)→Form)(T:Tags L U):Prop:=
 AdjCut (capTable L U (bx T.1.1 T.2.1)) T.2.2.1.val T.2.2.2.val ∧
 riseLine (L T.1.1 T.1.2) (bx T.1.1 T.2.1)≤T.2.2.1.val ∧ T.2.2.2.val≤riseLine (U T.1.1 T.1.2) (bx T.1.1 T.2.1)
abbrev Label (L U:(j:SliceID C)→Fin (n j)→Form):={T:Tags L U // Admiss L U T}
theorem base_cols(j:SliceID C)(s:Bool):
 AdjCut C (bx j s) (ax j s) ∨ AdjCut C (ax j s) (bx j s):=by
 cases s
 · exact Or.inl j.property
 · exact Or.inr j.property
noncomputable def tile (L U:(j:SliceID C)→Fin (n j)→Form)(e:Label L U):Upright:=
 let T:=e.val
 ⟨bx T.1.1 T.2.1,ax T.1.1 T.2.1,T.2.2.1.val,T.2.2.2.val,tip L U T.1 T.2.1,
 (base_cols T.1.1 T.2.1).elim (fun k=>k.2.2.1.ne) (fun k=>k.2.2.1.ne.symm),e.property.1.2.2.1⟩
theorem label_corners (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i))(e:Label L U):
 ∀p∈(tile L U e).vertices,globalVertex C (capTable L U) p ∧ p∉interior P.region:=by
 let T:=e.val;let w:=T.1;let s:=T.2.1
 have cX:bx w.1 s∈C:=by cases s <;> first |exact w.1.val.1.property|exact w.1.val.2.property
 have cY:ax w.1 s∈C:=by cases s <;> first |exact w.1.val.1.property|exact w.1.val.2.property
 have cap:tip L U w s∈capTable L U (ax w.1 s):=by
   cases s
   · exact (cap_mem L U w.1 w.2 (Or.inr rfl)).2
   · exact (cap_mem L U w.1 w.2 (Or.inl rfl)).1
 have entry(x y:ℝ)(xc:x∈C)(yy:y∈capTable L U x):
     globalVertex C (capTable L U) (axis x y) ∧ axis x y∉interior P.region:=
   ⟨⟨xc,yy⟩,(caps_true P L U real yy).2⟩
 intro p hp;rcases hp with h|h|h
 · subst p;exact entry _ _ cX T.2.2.1.property
 · subst p;exact entry _ _ cX T.2.2.2.property
 · change p=axis (ax w.1 s) (tip L U w s) at h;subst p;exact entry _ _ cY cap
end FlatEar.PolyDescription
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support FlatEar.Hinge OMA.S_mo_395834 PaperLimit.Volume
variable {C:Finset ℝ}{n:SliceID C→ℕ}
def WBody (L U:(j:SliceID C)→Fin (n j)→Form)(w:WindowNode C n):Set P2:=
 stripWindow (ix w.1) (jx w.1) (riseLine (L w.1 w.2) (ix w.1)) (riseLine (U w.1 w.2) (ix w.1))
 (riseLine (L w.1 w.2) (jx w.1)) (riseLine (U w.1 w.2) (jx w.1))
def bank (L U:(j:SliceID C)→Fin (n j)→Form)(w:WindowNode C n)(s:Bool):Set P2:=
 markedFans (bx w.1 s) (ax w.1 s) (riseLine (L w.1 w.2) (bx w.1 s)) (riseLine (U w.1 w.2) (bx w.1 s))
 (tip L U w s) (capTable L U (bx w.1 s))
theorem subdivision (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i))(w:WindowNode C n):
 WBody L U w=bank L U w false ∪ bank L U w true:=by
 obtain ⟨le,ge,pos⟩:=land_end_width w.1.property.2.2.1 (real w.1 w.2)
 have left:=cap_mem L U w.1 w.2 (Or.inl rfl)
 have right:=cap_mem L U w.1 w.2 (Or.inr rfl)
 exact marked_window left.1 left.2 right.1 right.2 le ge pos
theorem label_in_bank (L U:(j:SliceID C)→Fin (n j)→Form)(e:Label L U):
 (tile L U e).body⊆bank L U e.val.1 e.val.2.1:=by
 intro p hp;exact ⟨_,_,e.property.1,e.property.2.1,e.property.2.2,hp⟩
theorem bank_to_labels (L U:(j:SliceID C)→Fin (n j)→Form)(w:WindowNode C n)(s:Bool){p:P2}(hit:p∈bank L U w s):
 ∃e:Label L U,p∈(tile L U e).body:=by
 obtain ⟨u,v,cut,lo,hi,z⟩:=hit
 let e:Label L U:=⟨⟨w,s,⟨u,cut.1⟩,⟨v,cut.2.1⟩⟩,cut,lo,hi⟩
 exact ⟨e,z⟩
theorem label_cover (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i))(whole:(⋃w,WBody L U w)=P.region):
 (⋃e:Label L U,(tile L U e).body)=P.region:=by
 ext p;rw [←whole,mem_iUnion,mem_iUnion];constructor
 · rintro ⟨e,hit⟩;refine ⟨e.val.1,?_⟩;rw [subdivision P L U real]
   have b:=label_in_bank L U e hit
   cases hs:e.val.2.1 with
   | false=>exact Or.inl (hs ▸ b)
   | true=>exact Or.inr (hs ▸ b)
 · rintro ⟨w,hit⟩;rw [subdivision P L U real] at hit
   exact hit.elim (bank_to_labels L U w false) (bank_to_labels L U w true)
end FlatEar.PolyDescription
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume
theorem line_room {S:Set P2}{p:P2}(inside:p∈interior S)(g:ℝ→P2)(c:Continuous g)(s:ℝ)(orig:g s=p):
 ∃a b:ℝ,a < s ∧ s < b ∧ g a∈S ∧ g b∈S:=by
 have near:S∈nhds (g s):=orig ▸ mem_interior_iff_mem_nhds.mp inside
 obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (c.continuousAt.preimage_mem_nhds near)
 refine ⟨s-r/2,s+r/2,by linarith,by linarith,sub ?_,sub ?_⟩
 · rw [Metric.mem_ball,Real.dist_eq,show s-r/2-s= -(r/2) by ring,abs_neg,abs_of_pos (half_pos rp)];linarith
 · rw [Metric.mem_ball,Real.dist_eq,show s+r/2-s=r/2 by ring,abs_of_pos (half_pos rp)];linarith
theorem mix_in_span {x y t:ℝ}(tb:t∈Icc (0:ℝ) 1):
 (1-t)*x+t*y∈Icc (min x y) (max x y):=by
 cases le_total x y with
 | inl h=>
   rw [min_eq_left h,max_eq_right h]
   exact ⟨by nlinarith only [mul_nonneg tb.1 (sub_nonneg.mpr h)],by nlinarith only [mul_nonneg (sub_nonneg.mpr tb.2) (sub_nonneg.mpr h)]⟩
 | inr h=>
   rw [min_eq_right h,max_eq_left h]
   exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr tb.2) (sub_nonneg.mpr h)],by nlinarith only [mul_nonneg tb.1 (sub_nonneg.mpr h)]⟩
theorem unique_mix {x y s t:ℝ}(xy:x≠y)(eq:(1-s)*x+s*y=(1-t)*x+t*y):s=t:=by
 have zero:(s-t)*(y-x)=0:=by linear_combination eq
 exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr xy.symm))
theorem fan_inside_fibre {x y a b d:ℝ}(xy:x≠y)(ab:a≤b){p:P2}
 (inside:p∈interior (fan (axis x a) (axis x b) (axis y d))):
 p 0∈Ioo (min x y) (max x y) ∧ ∃t∈Ioo (0:ℝ) 1,p 0=(1-t)*x+t*y ∧
 p 1∈Ioo ((1-t)*a+t*d) ((1-t)*b+t*d):=by
 let S:=fan (axis x a) (axis x b) (axis y d)
 have bounds(q:P2)(h:q∈S):q 0∈Icc (min x y) (max x y):=by
   obtain ⟨s,sb,X,_,_,_⟩:=(vertical_fan ab q).mp h
   rw [X];exact mix_in_span sb
 obtain ⟨l,r,lp,pr,hitl,hitr⟩:=line_room inside (fun s=>axis s (p 1)) (by unfold axis;fun_prop) (p 0) (axis_eta p)
 have xz:p 0∈Ioo (min x y) (max x y):=⟨((bounds _ hitl).1.trans_lt lp),(pr.trans_le (bounds _ hitr).2)⟩
 obtain ⟨t,tb,X,_,_,_⟩:=(vertical_fan ab p).mp (interior_subset inside)
 have tp:0<t:=lt_of_le_of_ne tb.1 (fun z=>by
   have e:p 0=x:=by simpa only [←z,sub_zero,one_mul,zero_mul,add_zero] using X
   rcases le_total x y with h|h
   · exact (min_eq_left h ▸ xz.1).ne e.symm
   · exact (max_eq_left h ▸ xz.2).ne e)
 have ts:t<1:=lt_of_le_of_ne tb.2 (fun z=>by
   have e:p 0=y:=by simpa only [z,sub_self,zero_mul,one_mul,zero_add] using X
   rcases le_total x y with h|h
   · exact (max_eq_right h ▸ xz.2).ne e
   · exact (min_eq_right h ▸ xz.1).ne e.symm)
 obtain ⟨v,w,vp,pw,hv,hw⟩:=line_room inside (fun s=>axis (p 0) s) (by unfold axis;fun_prop) (p 1) (axis_eta p)
 have fiber(z:ℝ)(h:axis (p 0) z∈S):z∈Icc ((1-t)*a+t*d) ((1-t)*b+t*d):=by
   obtain ⟨s,_,sx,k,kb,sz⟩:=(vertical_fan ab _).mp h
   change p 0=(1-s)*x+s*y at sx
   have same:=unique_mix xy (sx.symm.trans X);subst s
   change z=(1-t)*k+t*d at sz
   rw [sz];exact ⟨add_le_add (mul_le_mul_of_nonneg_left kb.1 (sub_nonneg.mpr tb.2)) le_rfl,add_le_add (mul_le_mul_of_nonneg_left kb.2 (sub_nonneg.mpr tb.2)) le_rfl⟩
 exact ⟨xz,t,⟨tp,ts⟩,X,(fiber _ hv).1.trans_lt vp,pw.trans_le (fiber _ hw).2⟩
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support FlatEar.Hinge OMA.S_mo_395834 PaperLimit.Volume
variable {C:Finset ℝ}{n:SliceID C→ℕ}
theorem base_span (j:SliceID C)(s:Bool):
 min (bx j s) (ax j s)=ix j ∧ max (bx j s) (ax j s)=jx j:=by
 have h:ix j≤jx j:=j.property.2.2.1.le
 cases s <;> simp [bx,ax,min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h]
theorem label_located (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i))(e:Label L U){p:P2}(hit:p∈interior (tile L U e).body):
 let w:=e.val.1
 p 0∈Ioo (ix w.1) (jx w.1) ∧ p 1∈Icc (riseLine (L w.1 w.2) (p 0)) (riseLine (U w.1 w.2) (p 0)):=by
 let w:=e.val.1;let H:=tile L U e
 have cut:=fan_inside_fibre H.diff H.proper.le hit
 have loc:p 0∈Ioo (ix w.1) (jx w.1):=by
   have h:=cut.1;change p 0∈Ioo (min (bx w.1 e.val.2.1) (ax w.1 e.val.2.1)) (max (bx w.1 e.val.2.1) (ax w.1 e.val.2.1)) at h
   rwa [(base_span ..).1,(base_span ..).2] at h
 have within:p∈WBody L U w:=by
   rw [subdivision P L U real]
   have b:=label_in_bank L U e (interior_subset hit)
   cases hs:e.val.2.1 with
   | false=>exact Or.inl (hs ▸ b)
   | true=>exact Or.inr (hs ▸ b)
 exact ⟨loc,((affine_window w.1.property.2.2.1 _ _ p).mp within).2⟩
theorem label_same_window (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i))
 (apart:∀j i k,i≠k→∀x∈Ioo (ix j) (jx j),Disjoint (Icc (riseLine (L j i) x) (riseLine (U j i) x)) (Icc (riseLine (L j k) x) (riseLine (U j k) x)))
 (e f:Label L U){p:P2}(a:p∈interior (tile L U e).body)(b:p∈interior (tile L U f).body):e.val.1=f.val.1:=by
 have left:=label_located P L U real e a
 have right:=label_located P L U real f b
 generalize he:e.val.1=j at *;generalize hf:f.val.1=k at *
 obtain ⟨j,i⟩:=j;obtain ⟨k,h⟩:=k
 have same:j=k:=by
   rcases atom_order j.property k.property with pair|before|after
   · apply Subtype.ext;apply Prod.ext <;> apply Subtype.ext
     · exact pair.1
     · exact pair.2
   · exact False.elim ((left.1.2.trans_le before).not_ge right.1.1.le)
   · exact False.elim ((right.1.2.trans_le after).not_ge left.1.1.le)
 subst k
 have ih:i=h:=by
   by_contra neq
   exact disjoint_left.mp (apart _ i h neq (p 0) left.1) left.2 right.2
 subst h;rfl
end FlatEar.PolyDescription
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge PaperLimit.Volume
/-- Sibling fan triangles with different base atoms have disjoint
interiors, even if collinear cuts coincide on distinct event columns. -/
theorem sibling_fans {x y a b c d z:ℝ}{S:Finset ℝ}(xy:x≠y)
 (A:AdjCut S a b)(B:AdjCut S c d)(neq:¬(a=c ∧ b=d)):
 Disjoint (interior (fan (axis x a) (axis x b) (axis y z)))
 (interior (fan (axis x c) (axis x d) (axis y z))):=by
 apply disjoint_left.mpr;intro p one two
 obtain ⟨_,t,tr,X,py⟩:=fan_inside_fibre xy A.2.2.1.le one
 obtain ⟨_,s,_,Y,qy⟩:=fan_inside_fibre xy B.2.2.1.le two
 have e:=unique_mix xy (Y.symm.trans X);subst s
 rcases (atom_order A B).resolve_left neq with apart|apart
 · have k:=mul_le_mul_of_nonneg_left apart (sub_nonneg.mpr tr.2.le);linarith only [k,py.2,qy.1]
 · have k:=mul_le_mul_of_nonneg_left apart (sub_nonneg.mpr tr.2.le);linarith only [k,py.1,qy.2]
/-- Opposed fans live strictly on opposite sides of the actual
strip diagonal joining the lower-left and upper-right corners. -/
theorem opposed_fans {x y a d u v s z:ℝ}(xy:x≠y)(au:a≤u)(de:z≤d)(uv:u≤v)(sz:s≤z):
 Disjoint (interior (fan (axis x u) (axis x v) (axis y d)))
 (interior (fan (axis y s) (axis y z) (axis x a))):=by
 apply disjoint_left.mpr;intro p one two
 obtain ⟨_,t,tr,X,py⟩:=fan_inside_fibre xy uv one
 obtain ⟨_,r,rr,Y,qy⟩:=fan_inside_fibre xy.symm sz two
 have mix:(1-(1-r))*x+(1-r)*y=(1-t)*x+t*y:=by linarith only [X,Y]
 have same:=unique_mix xy mix
 have k:=mul_le_mul_of_nonneg_left au (sub_nonneg.mpr tr.2.le)
 have l:=mul_le_mul_of_nonneg_left de (sub_nonneg.mpr rr.2.le)
 nlinarith only [k,l,py.1,qy.2,congrArg (fun j:ℝ=>j*a) same,congrArg (fun j:ℝ=>j*d) same]
end FlatEar.Support
end

section
namespace FlatEar.PolyDescription
open Set FlatEar.Support FlatEar.Hinge OMA.S_mo_395834 PaperLimit.Volume
variable {C:Finset ℝ}{n:SliceID C→ℕ}
theorem same_bank_collision (L U:(j:SliceID C)→Fin (n j)→Form)(e f:Label L U)
 (w:e.val.1=f.val.1){p:P2}(a:p∈interior (tile L U e).body)(b:p∈interior (tile L U f).body):e=f:=by
 obtain ⟨⟨j,s,u,v⟩,hp⟩:=e;obtain ⟨⟨k,t,h,z⟩,hq⟩:=f
 change j=k at w;subst k
 change AdjCut _ u.val v.val ∧ _ ∧ _ at hp
 change AdjCut _ h.val z.val ∧ _ ∧ _ at hq
 by_cases st:s=t
 · subst t
   have same:u.val=h.val ∧ v.val=z.val:=by
     by_contra ne
     exact disjoint_left.mp (sibling_fans (tile L U ⟨⟨j,s,u,v⟩,hp⟩).diff hp.1 hq.1 ne) a b
   have uu:=Subtype.ext same.1;have vv:=Subtype.ext same.2;subst h;subst z;rfl
 · cases s <;> cases t
   · exact False.elim (st rfl)
   · exact False.elim (disjoint_left.mp (opposed_fans j.1.property.2.2.1.ne hp.2.1 hq.2.2 hp.1.2.2.1.le hq.1.2.2.1.le) a b)
   · exact False.elim (disjoint_left.mp (opposed_fans j.1.property.2.2.1.ne hq.2.1 hp.2.2 hq.1.2.2.1.le hp.1.2.2.1.le) b a)
   · exact False.elim (st rfl)
theorem label_apart (P:Blank)(L U:(j:SliceID C)→Fin (n j)→Form)
 (real:∀j i,land P (ix j) (jx j) (L j i) (U j i))
 (apart:∀j i k,i≠k→∀x∈Ioo (ix j) (jx j),Disjoint (Icc (riseLine (L j i) x) (riseLine (U j i) x)) (Icc (riseLine (L j k) x) (riseLine (U j k) x)))
 (e f:Label L U)(ef:e≠f):Disjoint (interior (tile L U e).body) (interior (tile L U f).body):=by
 apply disjoint_left.mpr;intro p a b
 exact ef (same_bank_collision L U _ _ (label_same_window P L U real apart _ _ a b) a b)
end FlatEar.PolyDescription
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support PaperLimit.Volume
/-- A raw center-to-midpoint spoke has no crossing of any chord
outside the tile's interior, except possibly at the chosen midpoint. -/
theorem one_spoke {F : Set Plane} (cv : Convex ℝ F) {m x : Plane}
    (mf : m∈F) (xf : x∈interior F) :
    segment ℝ m x ⊆ insert m (interior F) := by
  rw [segment_eq_image]
  rintro _ ⟨t,ht,rfl⟩
  rcases eq_or_lt_of_le ht.1 with zero|pos
  · subst t;simp
  · right
    have here:=cv.add_smul_sub_mem_interior mf xf (show t∈Ioc (0:ℝ) 1 from ⟨pos,ht.2⟩)
    convert here using 1 <;> module
theorem spoke_in_polygon {F U:Set Plane} (cv : Convex ℝ F) (sub : F⊆U)
    {m x : Plane} (mf : m∈F) (mu : m∈interior U) (xf : x∈interior F) :
    segment ℝ m x ⊆ interior U := by
  exact (one_spoke cv mf xf).trans (insert_subset mu (interior_mono sub))
theorem spoke_misses {F C : Set Plane} (cv : Convex ℝ F) {m x : Plane}
    (mf : m∈F) (xf : x∈interior F) (apart : Disjoint (interior F) C) (miss : m∉C) :
    Disjoint (segment ℝ m x) C := by
  apply Set.disjoint_left.mpr
  intro p ps pc
  rcases one_spoke cv mf xf ps with e|bulk
  · exact miss (e ▸ pc)
  · exact Set.disjoint_left.mp apart bulk pc
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support PaperLimit.Volume
theorem tile_dense_in {F : Set Plane} (cv : Convex ℝ F) (bulk : (interior F).Nonempty) :
    F⊆closure (interior F) := by
  rw [cv.closure_interior_eq_closure_of_nonempty_interior bulk];exact subset_closure
theorem exclude_full {F S : Set Plane} (dense : F⊆closure (interior F))
    (apart : Disjoint (interior F) (interior S)) : Disjoint F (interior S) := by
  have sub : interior F⊆(interior S)ᶜ := fun _ h=>Set.disjoint_left.mp apart h
  have full : F⊆(interior S)ᶜ := dense.trans (closure_minimal sub isOpen_interior.isClosed_compl)
  exact Set.disjoint_left.mpr full
/-- No third tile can have even a VERTEX on the open seam of an already
incident pair. Thus one need not ask a triangulator for a separate list
of all dual-edge/side crossings. -/
theorem no_third_tile {ι : Type*} (F : ι→Set Plane)
    (dense : ∀ i,F i⊆closure (interior (F i)))
    (apart : ∀ i j,i≠j→Disjoint (interior (F i)) (interior (F j)))
    {i j k:ι} {m:Plane} (mi:m∈interior (F i∪F j)) (mk:m∈F k) : k=i ∨ k=j := by
  by_contra outside
  push_neg at outside
  obtain ⟨ki,kj⟩:=outside
  have di:= (exclude_full (dense i) (apart i k (Ne.symm ki))).symm
  have dj:= (exclude_full (dense j) (apart j k (Ne.symm kj))).symm
  have both : Disjoint (interior (F k)) (interior (F i∪F j)) :=
    (disjoint_union_right.mpr ⟨di,dj⟩).mono_right interior_subset
  exact Set.disjoint_left.mp (exclude_full (dense k) both) mk mi
theorem distinct_midpoint {ι:Type*} (F:ι→Set Plane)
    (dense : ∀ i,F i⊆closure (interior (F i)))
    (apart : ∀ i j,i≠j→Disjoint (interior (F i)) (interior (F j)))
    {i j k l:ι}{m:Plane} {C:Set Plane} (ij:i≠j) (other : s(k,l)≠s(i,j))
    (mi:m∈interior (F k∪F l)) (cut:C⊆F i∩F j) : m∉C := by
  intro mc;obtain ⟨a,b⟩:=cut mc
  have ia:=no_third_tile F dense apart mi a
  have jb:=no_third_tile F dense apart mi b
  apply other;rw [Sym2.eq_iff]
  rcases ia with ik|il <;> rcases jb with jk|jl <;> grind
end ChartZoom.Roll
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge Astra3.PaperGeometry.ChartZoom.Roll
/-- Strict on interiors, weak on their closures: genuine contact lies
on a single separating line even if the two mesh triangles' edge
coordinates were not supplied in a common order. -/
theorem contact_separator {S T:Set P2}(cs:Convex ℝ S)(ct:Convex ℝ T)
 (sb:(interior S).Nonempty)(tb:(interior T).Nonempty)(ap:Disjoint (interior S) (interior T)):
 ∃(L:StrongDual ℝ P2)(u:ℝ),
 (∀x∈S,L x≤u) ∧ (∀x∈T,u≤L x) ∧ (∃x∈S,L x<u) ∧ (∃x∈T,u<L x):=by
 obtain ⟨L,u,ls,rt⟩:=geometric_hahn_banach_open_open cs.interior isOpen_interior ct.interior isOpen_interior ap
 obtain ⟨p,pi⟩:=sb;obtain ⟨q,qi⟩:=tb
 refine ⟨L,u,?_,?_,⟨p,interior_subset pi,ls p pi⟩,⟨q,interior_subset qi,rt q qi⟩⟩
 · apply Subset.trans (tile_dense_in cs ⟨p,pi⟩) (c:=L ⁻¹' Iic u)
   exact closure_minimal (fun x hx=>(ls x hx).le) (isClosed_Iic.preimage L.continuous)
 · apply Subset.trans (tile_dense_in ct ⟨q,qi⟩) (c:=L ⁻¹' Ici u)
   exact closure_minimal (fun x hx=>(rt x hx).le) (isClosed_Ici.preimage L.continuous)
theorem cut_fan (A B C:P2)(L:StrongDual ℝ P2)(u:ℝ)(a:L A≤u)(b:L B≤u)(c:L C<u):
 fan A B C ∩ {p|u≤L p}⊆segment ℝ A B:=by
 rintro p ⟨⟨l,r,h,lp,rp,hp,total,eq⟩,lev⟩
 have app:=congrArg (fun q:P2=>L q) eq
 simp only [map_add,map_smul,smul_eq_mul] at app
 change u≤L p at lev
 have hh:h=0:=by
   by_contra nel
   have too:=mul_pos (lt_of_le_of_ne hp (Ne.symm nel)) (sub_pos.mpr c)
   nlinarith only [app,lev,too,mul_nonneg lp (sub_nonneg.mpr a),mul_nonneg rp (sub_nonneg.mpr b),
     congrArg (fun q:ℝ=>q*u) total]
 refine ⟨l,r,lp,rp,by linarith,?_⟩;simpa only [hh,zero_smul,add_zero] using eq.symm
theorem some_strict_vertex (A B C:P2)(L:StrongDual ℝ P2)(u:ℝ)(h:∃p∈fan A B C,L p<u):
 L A<u ∨ L B<u ∨ L C<u:=by
 obtain ⟨p,⟨l,r,t,lp,rp,tp,total,eq⟩,pp⟩:=h
 have app:=congrArg (fun q:P2=>L q) eq
 simp only [map_add,map_smul,smul_eq_mul] at app
 by_contra! h
 obtain ⟨a,b,c⟩:=h
 nlinarith only [app,pp,mul_nonneg lp (sub_nonneg.mpr a),mul_nonneg rp (sub_nonneg.mpr b),
   mul_nonneg tp (sub_nonneg.mpr c),congrArg (fun q:ℝ=>q*u) total]
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
def verts (A B C:P2):Set P2:={A,B,C}
theorem inFanVertices(A B C:P2):verts A B C ⊆ fan A B C:=by
 intro p hp;rcases hp with h|h|h
 · subst p;exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
 · subst p;exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
 · change p=C at h;subst p;exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
/-- Choose and orient a supporting edge from ordinary three-vertex
data: a nontrivial contact must contain TWO equal-level corner vertices. -/
theorem segment_strict_endpoint {A B:P2}(L:StrongDual ℝ P2)(u:ℝ)(a:L A<u)(b:L B≤u){p:P2}
 (inS:p∈segment ℝ A B)(lev:u≤L p):p=B:=by
 obtain ⟨l,r,lp,rp,total,eq⟩:=inS
 have app:=congrArg (fun q:P2=>L q) eq
 simp only [map_add,map_smul,smul_eq_mul] at app
 have zero:l=0:=by
   by_contra nel
   have too:=mul_pos (lt_of_le_of_ne lp (Ne.symm nel)) (sub_pos.mpr a)
   nlinarith only [app,lev,too,mul_nonneg rp (sub_nonneg.mpr b),congrArg (fun q:ℝ=>q*u) total]
 simpa [zero,show r=1 by linarith] using eq.symm
theorem exposure (A B C:P2)(L:StrongDual ℝ P2)(u:ℝ)(weak:∀p∈fan A B C,L p≤u)
 (strict:∃p∈fan A B C,L p<u)(T:Set P2)(meet:(fan A B C∩T).Nontrivial)(other:∀p∈T,u≤L p):
 ∃a b c:P2,verts a b c=verts A B C ∧ fan a b c=fan A B C ∧ a≠b ∧
 L a=u ∧ L b=u ∧ L c<u ∧ fan A B C∩T⊆segment ℝ a b:=by
 have phase(a b c:P2)(verts':verts a b c=verts A B C)(same:fan a b c=fan A B C)(sc:L c<u):
     ∃x y z:P2,verts x y z=verts A B C ∧ fan x y z=fan A B C ∧ x≠y ∧
       L x=u ∧ L y=u ∧ L z<u ∧ fan A B C∩T⊆segment ℝ x y:=by
   have wa:=weak a (same.subset (inFanVertices a b c (by simp [verts])))
   have wb:=weak b (same.subset (inFanVertices a b c (by simp [verts])))
   have part (p:P2)(hp:p∈fan A B C∩T):p∈segment ℝ a b:=
     cut_fan a b c L u wa wb sc ⟨same.symm.subset hp.1,other p hp.2⟩
   obtain ⟨p,hp,q,hq,pq⟩:=meet
   have ne:a≠b:=by
     intro eq;subst b;have h:=part _ hp;have k:=part _ hq;simp only [segment_same,mem_singleton_iff] at h k;exact pq (h.trans k.symm)
   refine ⟨a,b,c,verts',same,ne,le_antisymm wa ?_,le_antisymm wb ?_,sc,fun p hp=>part p hp⟩
   · by_contra! h
     exact pq ((segment_strict_endpoint L u h wb (part _ hp) (other _ hp.2)).trans (segment_strict_endpoint L u h wb (part _ hq) (other _ hq.2)).symm)
   · by_contra! h
     apply pq
     have flip:segment ℝ a b=segment ℝ b a:=segment_symm ..
     exact (segment_strict_endpoint L u h wa (flip.subset (part _ hp)) (other _ hp.2)).trans
       (segment_strict_endpoint L u h wa (flip.subset (part _ hq)) (other _ hq.2)).symm
 rcases some_strict_vertex A B C L u strict with s|s|s
 · exact phase B C A (by ext p;simp only [verts,mem_insert_iff,mem_singleton_iff];tauto) (fan_cycle B C A) s
 · exact phase C A B (by ext p;simp only [verts,mem_insert_iff,mem_singleton_iff];tauto) (fan_cycle A B C).symm s
 · exact phase A B C rfl rfl s
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set
theorem end_line {A B X Y:P2}(hX:X∈segment ℝ A B) (hY:Y∈segment ℝ A B) (ne:X≠Y):
 ∃a b:ℝ,AffineMap.lineMap X Y a=A ∧ AffineMap.lineMap X Y b=B:=by
 have span (p:P2) (h:p∈segment ℝ A B):p∈line[ℝ,A,B]:=by
   rw [segment_eq_image_lineMap] at h;obtain ⟨t,_,rfl⟩:=h;exact AffineMap.lineMap_mem_affineSpan_pair ..
 let K:Set P2:={X,Y,A,B}
 have col:Collinear ℝ K:=collinear_insert_insert_of_mem_affineSpan_pair (span _ hX) (span _ hY)
 have inL(p:P2) (h:p∈K):p∈line[ℝ,X,Y]:=col.mem_affineSpan_of_mem_of_ne (by simp [K]) (by simp [K]) h ne
 obtain ⟨a,ae⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (inL A (by simp [K]))
 obtain ⟨b,be⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (inL B (by simp [K]))
 exact ⟨a,b,ae,be⟩
theorem scalar_no_partial {a b c d:ℝ}(p₀:0∈segment ℝ a b) (p₁:1∈segment ℝ a b)
 (q₀:0∈segment ℝ c d) (q₁:1∈segment ℝ c d)
 (ad:a∉openSegment ℝ c d) (bd:b∉openSegment ℝ c d) (ca:c∉openSegment ℝ a b) (da:d∉openSegment ℝ a b):
 (a=c ∧ b=d) ∨ (a=d ∧ b=c):=by
 rw [segment_eq_Icc'] at p₀ p₁ q₀ q₁
 have ab:a≠b:=by intro h;subst b;simp_all only [min_self,max_self,mem_Icc];linarith
 have cd:c≠d:=by intro h;subst d;simp_all only [min_self,max_self,mem_Icc];linarith
 rw [openSegment_eq_Ioo' cd] at ad bd;rw [openSegment_eq_Ioo' ab] at ca da
 have pp:=p₀.1;have qq:=q₀.1;have rr:=p₁.2;have ss:=q₁.2
 rcases le_total a b with h|h <;> rcases le_total c d with k|k <;>
   simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,min_eq_left k,max_eq_right k,min_eq_right k,max_eq_left k,mem_Ioo] at * <;> grind
/-- Uniform non-T data for the physical mesh force a nontrivial contact
of sides to be an identical FULL pair of vertices; partial seams cannot
be sent falsely as ears, including across multi-tip raw columns. -/
theorem equal_uncut {C:Finset ℝ}{S:ℝ→Finset ℝ}{A B D E:P2}
 (vA:globalVertex C S A) (vB:globalVertex C S B) (vD:globalVertex C S D) (vE:globalVertex C S E)
 (ab:uncutSide C S A B) (de:uncutSide C S D E)
 (meet:(segment ℝ A B ∩ segment ℝ D E).Nontrivial):
 (A=D ∧ B=E) ∨ (A=E ∧ B=D):=by
 obtain ⟨X,xh,Y,yh,ne⟩:=meet
 let f:=AffineMap.lineMap (k:=ℝ) X Y
 have inj:Function.Injective f:=fun _ _ h=>(AffineMap.lineMap_eq_lineMap_iff.mp h).resolve_left ne
 obtain ⟨a,b,aa,bb⟩:=end_line xh.1 yh.1 ne
 obtain ⟨d,e,dd,ee⟩:=end_line xh.2 yh.2 ne
 change f a=A at aa;change f b=B at bb;change f d=D at dd;change f e=E at ee
 have closed(z a b:ℝ):f z∈segment ℝ (f a) (f b) ↔ z∈segment ℝ a b:=by rw [←image_segment];exact inj.mem_set_image
 have inside(z a b:ℝ):f z∈openSegment ℝ (f a) (f b) ↔ z∈openSegment ℝ a b:=by rw [←image_openSegment];exact inj.mem_set_image
 have zero:f 0=X:=AffineMap.lineMap_apply_zero ..
 have one:f 1=Y:=AffineMap.lineMap_apply_one ..
 have vals:=scalar_no_partial (a:=a) (b:=b) (c:=d) (d:=e)
   ((closed 0 a b).mp (by rw [zero,aa,bb];exact xh.1)) ((closed 1 a b).mp (by rw [one,aa,bb];exact yh.1))
   ((closed 0 d e).mp (by rw [zero,dd,ee];exact xh.2)) ((closed 1 d e).mp (by rw [one,dd,ee];exact yh.2))
   (fun h=>no_t_junction vA de (aa ▸ dd ▸ ee ▸ (inside a d e).mpr h))
   (fun h=>no_t_junction vB de (bb ▸ dd ▸ ee ▸ (inside b d e).mpr h))
   (fun h=>no_t_junction vD ab (dd ▸ aa ▸ bb ▸ (inside d a b).mpr h))
   (fun h=>no_t_junction vE ab (ee ▸ aa ▸ bb ▸ (inside e a b).mpr h))
 rcases vals with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
end FlatEar.Support
end

section
namespace FlatEar.Support
open Set FlatEar.Hinge
theorem dual_coords (L:StrongDual ℝ P2) (p:P2):L p=(p 0)*L (axis 1 0)+(p 1)*L (axis 0 1):=by
 have e:(p 0) • axis 1 0+(p 1) • axis 0 1=p:=by
   ext i;fin_cases i <;> simp [axis]
 have z:=congrArg (fun q:P2=>L q) e
 simpa only [map_add,map_smul,smul_eq_mul] using z.symm
theorem opposing_determinants {x y m n s t u v:ℝ}
 (orth:x*m+y*n=0) (ne:x≠0 ∨ y≠0) (low:s*m+t*n<0) (high:0<u*m+v*n):
 (x*t-y*s)*(x*v-y*u)<0:=by
 have lt: (s*m+t*n)*(u*m+v*n)<0:=mul_neg_of_neg_of_pos low high
 rcases ne with nx|ny
 · have key:(n*n)*((x*t-y*s)*(x*v-y*u))=(x*x)*((s*m+t*n)*(u*m+v*n)):=by
     have A:n*(x*t-y*s)=x*(s*m+t*n):=by linear_combination -s*orth
     have B:n*(x*v-y*u)=x*(u*m+v*n):=by linear_combination -u*orth
     calc _=(n*(x*t-y*s))*(n*(x*v-y*u)):=by ring
          _=_:=by rw [A,B];ring
   have h:=key.trans_lt (mul_neg_of_pos_of_neg (mul_self_pos.mpr nx) lt)
   exact lt_of_not_ge (fun z=>(not_lt_of_ge (mul_nonneg (mul_self_nonneg n) z)) h)
 · have key:(m*m)*((x*t-y*s)*(x*v-y*u))=(y*y)*((s*m+t*n)*(u*m+v*n)):=by
     have A:m*(x*t-y*s)= -y*(s*m+t*n):=by linear_combination t*orth
     have B:m*(x*v-y*u)= -y*(u*m+v*n):=by linear_combination v*orth
     calc _=(m*(x*t-y*s))*(m*(x*v-y*u)):=by ring
          _=_:=by rw [A,B];ring
   have h:=key.trans_lt (mul_neg_of_pos_of_neg (mul_self_pos.mpr ny) lt)
   exact lt_of_not_ge (fun z=>(not_lt_of_ge (mul_nonneg (mul_self_nonneg m) z)) h)
/-- A separator putting the two opposite vertices strictly on opposite
sides of a common material edge proves the signed sides have opposite sign. -/
theorem separator_sides {A B C D:P2}(ne:A≠B) (L:StrongDual ℝ P2)
 (on:L B=L A) (low:L C<L A) (high:L A<L D):side A B C * side A B D<0:=by
 let m:=L (axis 1 0);let n:=L (axis 0 1)
 have e(p:P2):L p=(p 0)*m+(p 1)*n:=dual_coords L p
 rw [e B,e A] at on
 rw [e C,e A] at low
 rw [e A,e D] at high
 have notBoth:B 0-A 0≠0 ∨ B 1-A 1≠0:=by
   by_contra! h;apply ne;ext i;fin_cases i
   · exact (sub_eq_zero.mp h.1).symm
   · exact (sub_eq_zero.mp h.2).symm
 have k:=opposing_determinants (x:=B 0-A 0) (y:=B 1-A 1) (m:=m) (n:=n)
   (s:=C 0-A 0) (t:=C 1-A 1) (u:=D 0-A 0) (v:=D 1-A 1)
   (by linarith only [on]) notBoth (by linarith only [low]) (by linarith only [high])
 rw [side_formula,side_formula,div_mul_div_comm]
 apply div_neg_of_neg_of_pos _ (mul_pos (coord_den ne) (coord_den ne))
 nlinarith only [k]
end FlatEar.Support
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.Hinge PaperLimit.Volume
theorem fan_chord_plus {a b c:Plane} (ne : a≠b) (pos : 0 < side a b c) :
    ∀ x∈fan a b c,0 ≤ (rawChord a b x).im := by
  intro x hx;rw [←upper_triangle a b c ne pos] at hx
  obtain ⟨y,hy,rfl⟩:=hx
  rw [chord_side ne,←edge_side ne,Homeomorph.symm_apply_apply]
  exact ((capWalls_iff ..).mp hy).1
theorem fan_chord_minus {a b d:Plane} (ne : a≠b) (neg : side a b d < 0) :
    ∀ x∈fan a b d,(rawChord a b x).im ≤ 0 := by
  intro x hx;rw [←lower_triangle a b d ne neg] at hx
  obtain ⟨y,hy,rfl⟩:=hx
  rw [chord_side ne,←edge_side ne,Homeomorph.symm_apply_apply]
  exact neg_nonneg.mp hy.1
/-- Each tile center lies on the strict correct side, deduced from
the two incident physical triangles rather than assumed in the mesh. -/
theorem inside_chord {S : Set Plane} {a b x d : Plane} {sign : ℝ}
    (xi : x∈interior S) (half : ∀y∈S,0 ≤ sign*(rawChord a b y).im)
    (other : sign*(rawChord a b d).im < 0) :
    0 < sign*(rawChord a b x).im := by
  let p:=fun t:ℝ=>(1-t) • x+t • d
  have ct:Continuous p:=by dsimp [p];fun_prop
  have orig:p 0=x:=by simp [p]
  have at0:S∈nhds (p 0):=orig ▸ mem_interior_iff_mem_nhds.mp xi
  have nb:=ct.continuousAt.preimage_mem_nhds at0
  obtain ⟨e,ep,inBall⟩:=Metric.mem_nhds_iff.mp nb
  let t:=min (e/2) (1/2:ℝ)
  have tp:0<t:=lt_min (half_pos ep) (by norm_num)
  have te:t<e:=(min_le_left _ _).trans_lt (by linarith)
  have ins:p t∈S:=inBall (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos tp] using te)
  have s:=half _ ins
  change 0 ≤ sign*(rawChord a b ((1-t) • x+t • d)).im at s
  rw [rawChord_interp] at s
  simp only [Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.sub_im,Complex.one_im,Complex.ofReal_im,sub_zero,mul_zero,zero_mul,add_zero] at s
  apply lt_of_le_of_ne (half _ (interior_subset xi));intro eq
  have n:=mul_neg_of_pos_of_neg tp other
  nlinarith [congrArg (fun q:ℝ=>t*q) eq]
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.Hinge PaperLimit.Volume
theorem midpoint_in_fan {a b:Plane} (ne:a≠b) (c:Plane) :
    edgeF a b ne (axis 0 0)∈fan a b c := by
  have h:=hinge_at_zero ne
  have line:= (rawChord_mem ne _).mp (by rw [h];norm_num)
  obtain ⟨l,r,lp,rp,add,eq⟩:=line
  exact ⟨l,r,0,lp,rp,le_rfl,by linarith,by simpa using eq.symm⟩
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.Hinge PaperLimit.Volume SimpleGraph
/-- Only coordinates, incidence and boundary status of the joined side.
There is no dual tree, list of crossings or extra space of face labels. -/
structure PlainSide (U S T : Set Plane) where
  a : Plane
  b : Plane
  c : Plane
  d : Plane
  ne : a≠b
  left : 0 < side a b c
  right : side a b d < 0
  s : S=fan a b c
  t : T=fan a b d
  only : S∩T⊆segment ℝ a b
  ba : a∉interior U
  bb : b∉interior U
theorem axis_in_fan (a b c:Plane) : segment ℝ a b⊆fan a b c := by
  rintro p ⟨l,r,lp,rp,add,eq⟩
  exact ⟨l,r,0,lp,rp,le_rfl,by linarith,by simpa using eq.symm⟩
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.Hinge PaperLimit.Volume
/-- Global endpoint combinatorics imply the authentic signed two-face
hinge record: no geometric edge is supplied by fiat, not even its direction. -/
theorem ordinary_seam {P:Blank}{C:Finset ℝ}{Table:ℝ→Finset ℝ}
 (F G:Face)(apart:Disjoint (interior F.fill) (interior G.fill))(meet:(F.fill∩G.fill).Nontrivial)
 (fv:∀p∈verts F.A F.B F.C,globalVertex C Table p ∧ p∉interior P.region)
 (gv:∀p∈verts G.A G.B G.C,globalVertex C Table p)
 (fe:∀p∈verts F.A F.B F.C,∀q∈verts F.A F.B F.C,p≠q→uncutSide C Table p q)
 (ge:∀p∈verts G.A G.B G.C,∀q∈verts G.A G.B G.C,p≠q→uncutSide C Table p q):
 Nonempty (PlainSide P.region F.fill G.fill):=by
 obtain ⟨L,u,weak,above,strict,high⟩:=contact_separator (fill_convex F) (fill_convex G) (face_bulk F) (face_bulk G) apart
 obtain ⟨a,b,c,fs,ff,ab,al,bl,cl,edgeF⟩:=exposure F.A F.B F.C L u weak strict G.fill meet above
 have rev:(G.fill∩F.fill).Nontrivial:=by rwa [inter_comm]
 obtain ⟨d,e,k,gs,gg,de,dl,el,kl,edgeG⟩:=exposure G.A G.B G.C (-L) (-u)
   (fun p hp=>neg_le_neg (above p hp)) (by obtain ⟨p,hp,s⟩:=high;exact ⟨p,hp,neg_lt_neg s⟩)
   F.fill rev (fun p hp=>neg_le_neg (weak p hp))
 have av:a∈verts F.A F.B F.C:=fs.subset (by simp [verts])
 have bv:b∈verts F.A F.B F.C:=fs.subset (by simp [verts])
 have dv:d∈verts G.A G.B G.C:=gs.subset (by simp [verts])
 have ev:e∈verts G.A G.B G.C:=gs.subset (by simp [verts])
 have both:(segment ℝ a b∩segment ℝ d e).Nontrivial:=meet.mono (fun p h=>⟨edgeF h,edgeG ⟨h.2,h.1⟩⟩)
 have equal:=equal_uncut (fv a av).1 (fv b bv).1 (gv d dv) (gv e ev) (fe _ av _ bv ab) (ge _ dv _ ev de) both
 have same:fan a b k=G.fill:=by
   rcases equal with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact gg
   · exact (fan_flip ..).trans gg
 have side:=separator_sides ab L (bl.trans al.symm) (cl.trans_eq al.symm)
        (al.trans_lt (lt_of_neg_lt_neg (show -(L k)< -u from kl)))
 rcases mul_neg_iff.mp side with ⟨left,right⟩|⟨left,right⟩
 · exact ⟨⟨a,b,c,k,ab,left,right,ff.symm,same.symm,edgeF,(fv _ av).2,(fv _ bv).2⟩⟩
 · exact ⟨⟨b,a,c,k,ab.symm,by rw [side_flip a b c ab];linarith,by rw [side_flip a b k ab];linarith,
       ff.symm.trans (fan_flip ..).symm,same.symm.trans (fan_flip ..).symm,
       edgeF.trans (segment_symm ..).subset,(fv _ bv).2,(fv _ av).2⟩⟩
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume FlatEar.Support FlatEar.Hinge SimpleGraph
theorem drawn_peeling {P:Blank}{I:Type*} [Fintype I] [Nonempty I]
    (G:SimpleGraph I)(F:I→Set Plane)(one:∀i,∃f:Face,F i=f.fill)(cov:⋃i,F i=P.region)
    (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j)
    (hinges:EdgeFaces G F)(x:I→P.region)
    (draw:∀i j,G.Adj i j→∃(a b:Plane)(K:Set Plane), a≠b ∧
      a∉interior P.region ∧ b∉interior P.region ∧ IsClosed K ∧ K⊆interior P.region ∧
      CutCrossed P K (rawChord a b) (x i) (x j) ∧
      ∀k l,G.Adj k l→s(k,l)≠s(i,j)→CutJoined P K (rawChord a b) (x k) (x l))
    : ∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region :=by
  classical
  obtain ⟨disk⟩:=P.disk
  letI : ConnectedSpace P.region:=disk.connectedSpace_iff.mpr inferInstance
  let Q:=fun i=> (Subtype.val:P.region→Plane) ⁻¹' F i
  have inside(i):F i⊆P.region:=fun x hx=>cov.subset (mem_iUnion.mpr ⟨i,hx⟩)
  have im(i):Subtype.val '' Q i=F i:=by
    ext x;constructor
    · rintro ⟨p,hp,rfl⟩;exact hp
    · exact fun h=>⟨⟨x,inside _ h⟩,h,rfl⟩
  have closed(i):IsClosed (Q i):=by
    obtain ⟨a,eq⟩:=one i
    have cc:IsClosed a.fill:=(triangle_compact a.A a.B a.C a.ne a.ccw).isClosed
    exact (eq.symm ▸ cc).preimage continuous_subtype_val
  have reg(i):(Q i).Nontrivial ∧ IsPreconnected (Q i):=by
    obtain ⟨a,eq⟩:=one i
    constructor
    · obtain ⟨x,hx,y,hy,ne⟩:=fill_wide a
      rw [←eq] at hx hy;exact ⟨⟨x,inside _ hx⟩,hx,⟨y,inside _ hy⟩,hy,fun h=>ne (congrArg Subtype.val h)⟩
    · apply IsInducing.subtypeVal.isPreconnected_image.mp;rw [im,eq];exact (fill_convex a).isPreconnected
  have acy:G.IsAcyclic:=by
    apply geometric_chords_acyclic P G x
    intro i j ij
    obtain ⟨a,b,K,ne,ao,bo,cc,ci,cross,away⟩:=draw i j ij
    exact ⟨K,rawChord a b,cc,ci,raw_chord_poles P ne ao bo,cross,away⟩
  obtain ⟨tree,run⟩:=drawn_dual (actual_raw_basis P) G Q closed
    (fun x=>by obtain ⟨i,hi⟩:=mem_iUnion.mp (cov.symm.subset x.property);exact ⟨i,hi⟩) reg (fun i j ne common=>by
       obtain ⟨p,pm,q,qm,nq⟩:=common
       exact edge i j ne ⟨p.val,pm,q.val,qm,fun eq=>nq (Subtype.ext eq)⟩) acy
  have gf:Running G F:=by
    intro i j w wp x xi xj k km
    exact run w wp ⟨x,inside i xi⟩ xi xj k km
  obtain ⟨L,z,peel,all⟩:=tree_peels_aux (Fintype.card I) I rfl G F tree gf one hinges
  exact ⟨L,z,peel,all.trans cov⟩
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume FlatEar.Support FlatEar.Hinge SimpleGraph
theorem arc_peeling {P:Blank}{I:Type*} [Fintype I] [Nonempty I]
    (G:SimpleGraph I)(F:I→Set Plane)(one:∀i,∃f:Face,F i=f.fill)(cov:⋃i,F i=P.region)
    (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j)
    (hinges:EdgeFaces G F)(x:I→P.region)
    (g:∀ i j,G.Adj i j→C(ℝ,P.region))
    (start:∀i j e,g i j e (-1)=x i)(stop:∀i j e,g i j e 1=x j)
    (inside:∀i j e,∀ t∈Icc (-1:ℝ) 1,(g i j e t).val∈interior P.region)
    (cut:∀ i j (e:G.Adj i j),∃ a b:Plane,a≠b ∧
      a∉interior P.region ∧ b∉interior P.region ∧
      (rawChord a b (g i j e 0).val).re^2+(rawChord a b (g i j e 0).val).im^2<1 ∧
      (∀t∈Ico (-1:ℝ) 0,0 < (rawChord a b (g i j e t).val).im) ∧
      (∀t∈Ioc (0:ℝ) 1,(rawChord a b (g i j e t).val).im < 0) ∧
      ∀k l (h:G.Adj k l),s(k,l)≠s(i,j)→∀t∈Icc (-1:ℝ) 1,
        (g k l h t).val ∉ segment ℝ a b)
    : ∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region :=by
  classical
  let E:Type _ := {p:I×I // G.Adj p.1 p.2}
  let trace:=fun e:E=>(fun t=>(g e.val.1 e.val.2 e.property t).val) '' Icc (-1:ℝ) 1
  let K:Set Plane:=⋃e:E,trace e
  have cmp(e:E):IsCompact (trace e):=isCompact_Icc.image
    (continuous_subtype_val.comp (g e.val.1 e.val.2 e.property).continuous)
  have closed:IsClosed K:=(isCompact_iUnion cmp).isClosed
  have sub:K⊆interior P.region:=by
    intro p hp
    obtain ⟨e,t,tm,rfl⟩:=mem_iUnion.mp hp
    exact inside _ _ e.property _ tm
  have kept(i j:I)(h:G.Adj i j)(t:ℝ)(ht:t∈Icc (-1:ℝ) 1):(g i j h t).val∈K:=
    mem_iUnion_of_mem (⟨(i,j),h⟩:E) (by exact ⟨t,ht,rfl⟩)
  apply drawn_peeling G F one cov edge hinges x _
  intro i j ij
  obtain ⟨a,b,ab,ao,bo,at0,left,right,away⟩:=cut i j ij
  refine ⟨a,b,K,ab,ao,bo,closed,sub,?_,?_⟩
  · simpa only [start,stop] using crossed_curve ab (g i j ij) (kept _ _ ij) at0 left right
  · intro k l e other
    simpa only [start,stop] using joined_curve ab (g k l e) (show (-1:ℝ)≤1 by norm_num)
      (kept _ _ e) (away _ _ e other)
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume FlatEar.Support FlatEar.Hinge SimpleGraph
theorem coordinate_peeling {P:Blank}{I:Type*} [Fintype I] [Nonempty I]
    (G:SimpleGraph I)(F:I→Set Plane)(one:∀i,∃f:Face,F i=f.fill)(cov:⋃i,F i=P.region)
    (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j)
    (hinges:EdgeFaces G F)(x:I→P.region)
    (m:∀i j,G.Adj i j→Plane)
    (inside:∀i j e,segment ℝ (m i j e) (x i).val ∪ segment ℝ (m i j e) (x j).val
      ⊆ interior P.region)
    (cut:∀ i j (e:G.Adj i j),∃ a b:Plane,a≠b ∧
      a∉interior P.region ∧ b∉interior P.region ∧ rawChord a b (m i j e)=0 ∧
      0 < (rawChord a b (x i).val).im ∧ (rawChord a b (x j).val).im < 0 ∧
      ∀k l (h:G.Adj k l),s(k,l)≠s(i,j)→Disjoint
        (segment ℝ (m k l h) (x k).val ∪ segment ℝ (m k l h) (x l).val) (segment ℝ a b))
    : ∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region :=by
  let g(i j:I)(e:G.Adj i j):C(ℝ,P.region):=
    ⟨fun t=>⟨baryRoute (x i).val (m i j e) (x j).val t,
     interior_subset (inside _ _ e (baryRoute_spokes _ _ _ _))⟩,
     (baryRoute_cont _ _ _).subtype_mk _⟩
  apply arc_peeling G F one cov edge hinges x g _ _ _ _
  · intro i j e;apply Subtype.ext;change baryRoute _ _ _ (-1)=_;simp [baryRoute]
  · intro i j e;apply Subtype.ext;change baryRoute _ _ _ 1=_;simp [baryRoute]
  · intro i j e t _;exact inside _ _ e (baryRoute_spokes _ _ _ _)
  · intro i j e
    obtain ⟨a,b,ab,ao,bo,mid,pos,neg,avoid⟩:=cut i j e
    refine ⟨a,b,ab,ao,bo,?_,?_,?_,?_⟩
    · change (rawChord a b (baryRoute _ _ _ 0)).re^2+_ < 1
      simp [g,baryRoute,mid]
    · intro t ht
      change 0<(rawChord a b (baryRoute _ _ _ t)).im
      rw [baryRoute_left _ _ _ ht.2.le,rawChord_interp,mid]
      simp only [mul_zero,zero_add,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero]
      exact mul_pos (lt_min zero_lt_one (neg_pos.mpr ht.2)) pos
    · intro t ht
      change (rawChord a b (baryRoute _ _ _ t)).im<0
      rw [baryRoute_right _ _ _ ht.1.le,rawChord_interp,mid]
      simp only [mul_zero,zero_add,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero]
      exact mul_neg_of_pos_of_neg (lt_min zero_lt_one ht.1) neg
    · intro k l h other t _
      exact disjoint_left.mp (avoid _ _ h other) (baryRoute_spokes _ _ _ _)
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume FlatEar.Support FlatEar.Hinge SimpleGraph
theorem mesh_peeling {P:Blank}{I:Type*} [Fintype I] [Nonempty I]
    (G:SimpleGraph I)(F:I→Set Plane)(one:∀i,∃f:Face,F i=f.fill)(cov:⋃i,F i=P.region)
    (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j)
    (hinges:EdgeFaces G F)(x:I→P.region)(xin:∀i,(x i).val∈interior (F i))
    (m:∀i j,G.Adj i j→Plane)
    (meets:∀i j e,m i j e∈F i∩F j ∧ m i j e∈interior P.region)
    (cut:∀ i j (e:G.Adj i j),∃ a b:Plane,a≠b ∧
      a∉interior P.region ∧ b∉interior P.region ∧ rawChord a b (m i j e)=0 ∧
      0 < (rawChord a b (x i).val).im ∧ (rawChord a b (x j).val).im < 0 ∧
      (∀k,Disjoint (interior (F k)) (segment ℝ a b)) ∧
      ∀k l (h:G.Adj k l),s(k,l)≠s(i,j)→m k l h∉segment ℝ a b)
    : ∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region :=by
  have cv(i:I):Convex ℝ (F i):=by obtain ⟨q,h⟩:=one i;rw [h];exact fill_convex q
  have sub(i:I):F i⊆P.region:=by rw [←cov];exact subset_iUnion F i
  apply coordinate_peeling G F one cov edge hinges x m _ _
  · intro i j e;obtain ⟨⟨li,ri⟩,mi⟩:=meets i j e
    exact union_subset (spoke_in_polygon (cv i) (sub i) li mi (xin i))
      (spoke_in_polygon (cv j) (sub j) ri mi (xin j))
  · intro i j e
    obtain ⟨a,b,ab,ao,bo,mid,l,r,bulk,all⟩:=cut i j e
    refine ⟨a,b,ab,ao,bo,mid,l,r,?_⟩
    intro k s h ne
    obtain ⟨⟨lk,rk⟩,_⟩:=meets k s h
    exact disjoint_union_left.mpr ⟨spoke_misses (cv k) lk (xin k) (bulk k) (all _ _ h ne),
      spoke_misses (cv s) rk (xin s) (bulk s) (all _ _ h ne)⟩
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set Topology PaperLimit.Volume FlatEar.Support FlatEar.Hinge SimpleGraph
theorem plain_peeling {P:Blank}{I:Type*} [Fintype I] [Nonempty I]
    (G:SimpleGraph I)(F:I→Set Plane)(one:∀i,∃f:Face,F i=f.fill)(cov:⋃i,F i=P.region)
    (apart:∀i j,i≠j→Disjoint (interior (F i)) (interior (F j)))
    (edge:∀i j,i≠j→(F i∩F j).Nontrivial→G.Adj i j)
    (sides:∀i j,G.Adj i j→PlainSide P.region (F i) (F j))
    : ∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region :=by
  classical
  have bulk(i:I):(interior (F i)).Nonempty:=by obtain ⟨q,h⟩:=one i;rw [h];exact face_bulk q
  have dn(i:I):F i⊆closure (interior (F i)):=by
    obtain ⟨q,h⟩:=one i;rw [h];exact tile_dense_in (fill_convex q) (face_bulk q)
  have su(i:I):F i⊆P.region:=by rw [←cov];exact subset_iUnion F i
  let x(i:I):P.region:=⟨(bulk i).choose,su i (interior_subset (bulk i).choose_spec)⟩
  have xi(i:I):(x i).val∈interior (F i):=(bulk i).choose_spec
  let m(i j:I)(h:G.Adj i j):Plane:=let q:=sides i j h;edgeF q.a q.b q.ne (axis 0 0)
  have locality(i j:I)(h:G.Adj i j):m i j h∈interior (F i∪F j):=by
    let q:=sides i j h
    exact interior_mono (union_subset_union q.s.symm.subset q.t.symm.subset) (fitted_hinge_inside q.ne q.left q.right)
  have meets(i j:I)(h:G.Adj i j):m i j h∈F i∩F j:=by
    let q:=sides i j h
    exact ⟨q.s.symm.subset (midpoint_in_fan q.ne q.c),q.t.symm.subset (midpoint_in_fan q.ne q.d)⟩
  have hinges:EdgeFaces G F:=by
    intro i j h;let q:=sides i j h
    exact ⟨⟨q.a,q.b,q.c,q.ne,q.left⟩,q.d,q.s,q.right,by simpa only [←q.s,Face.fill] using q.only, q.t.symm.subset⟩
  apply mesh_peeling G F one cov edge hinges x xi m _ _
  · intro i j h
    exact ⟨meets _ _ h,interior_mono (union_subset (su _) (su _)) (locality _ _ h)⟩
  · intro i j h
    let q:=sides i j h
    have li:0 < (rawChord q.a q.b (x i).val).im:=by
      have hh:=inside_chord (sign:=1) (q.s ▸ xi i)
        (fun y hy=>by simpa using fan_chord_plus q.ne q.left y hy)
        (d:=q.d) (by rw [one_mul,chord_side q.ne];linarith [q.right])
      simpa using hh
    have ri:(rawChord q.a q.b (x j).val).im<0:=by
      have hh:=inside_chord (sign:=-1) (q.t ▸ xi j)
        (fun y hy=>by simpa using fan_chord_minus q.ne q.right y hy)
        (d:=q.c) (by rw [chord_side q.ne];linarith [q.left])
      simpa using hh
    have seg:segment ℝ q.a q.b⊆F i∩F j:=by
      exact subset_inter ((axis_in_fan ..).trans q.s.symm.subset) ((axis_in_fan ..).trans q.t.symm.subset)
    refine ⟨q.a,q.b,q.ne,q.ba,q.bb,hinge_at_zero q.ne,li,ri,?_,?_⟩
    · intro k;by_cases eq:k=i
      · subst k
        exact (exclude_full (dn j) (apart j i h.ne.symm)).symm.mono_right (seg.trans inter_subset_right)
      · exact (exclude_full (dn i) (apart i k (Ne.symm eq))).symm.mono_right (seg.trans inter_subset_left)
    · intro k l e other
      exact distinct_midpoint F dn apart h.ne other (locality k l e) seg
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support PaperLimit.Volume
/-- The non-collinearity, actual boundary corners and contact test
were certified separately for the mesh. No graph oracle is required. -/
theorem finite_peel_bridge {P:Blank}{C:Finset ℝ}{Table:ℝ→Finset ℝ}{I:Type*} [Fintype I](B:I→Upright)
 (all:(⋃i,(B i).body)=P.region)
 (dis:∀i j,i≠j→Disjoint (interior (B i).body) (interior (B j).body))
 (corn:∀i,∀p∈(B i).vertices,globalVertex C Table p ∧ p∉interior P.region)
 (cols:∀i,AdjCut C (B i).x (B i).y ∨ AdjCut C (B i).y (B i).x)
 (atom:∀i,AdjCut (Table (B i).x) (B i).a (B i).b):
 ∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region:=by
 classical
 obtain ⟨p,hp⟩:=P.hasInterior
 obtain ⟨i,_⟩:=mem_iUnion.mp (all.symm.subset (interior_subset hp))
 letI:Nonempty I:=⟨i⟩
 choose F ff vv using fun i=>upright_face (B i)
 let G:SimpleGraph I:={
   Adj:=fun i j=>i≠j ∧ ((B i).body∩(B j).body).Nontrivial
   symm:=⟨by rintro i j ⟨ne,k⟩;exact ⟨ne.symm,inter_comm (B i).body (B j).body ▸ k⟩⟩
   loopless:=⟨fun _ h=>h.1 rfl⟩}
 have vertices(i:I):∀p∈verts (F i).A (F i).B (F i).C,globalVertex C Table p ∧ p∉interior P.region:=by
   intro p hp;exact corn i p ((vv i).subset hp)
 have sides(i:I):∀p∈verts (F i).A (F i).B (F i).C,∀q∈verts (F i).A (F i).B (F i).C,p≠q→uncutSide C Table p q:=by
   intro p hp q hq;exact upright_sides (B i) (cols i) (atom i) _ ((vv i).subset hp) _ ((vv i).subset hq)
 apply plain_peeling G (fun i=>(B i).body) (fun i=>⟨F i,(ff i).symm⟩) all dis (fun i j ne h=>⟨ne,h⟩)
 intro i j k
 have ne:i≠j:=k.1
 have hit:((B i).body∩(B j).body).Nontrivial:=k.2
 have actual:=ordinary_seam (P:=P) (F i) (F j) (by simpa only [ff] using dis i j ne)
   (by simpa only [ff] using hit) (vertices i) (fun p hp=>(vertices j p hp).1) (sides i) (sides j)
 rw [←ff i,←ff j];exact actual.some
end ChartZoom.Roll
end

section
namespace ChartZoom.Roll
open Set FlatEar.Support FlatEar.PolyDescription PaperLimit.Volume
/-- The entire raw compact polygon-disk axiom package of the upstream
statement, without a boundary cycle, a dual tree, a one-layer placement,
a convexity assumption, or a triangulation oracle, now yields a legal
sequence of ordinary ear removals with genuine ambient-plane hinges. -/
theorem actual_raw_peeling (P:Blank):∃(L:List Face)(z:Plane),Peels z L ∧ pieces L=P.region:=by
 classical
 obtain ⟨C,n,L,U,real,apart,cover⟩:=finite_windows P
 letI:Fintype (Label L U):=Fintype.ofFinite _
 exact finite_peel_bridge (tile L U) (label_cover P L U real cover)
   (label_apart P L U real apart) (label_corners P L U real)
   (fun i=>base_cols i.val.1.1 i.val.2.1) (fun i=>i.property.1)
end ChartZoom.Roll
end

open Set FlatEar.Support FlatEar.Route ChartZoom.Roll
theorem planar_packet : OMA.R_mo_395834_R1_H3_R1.H1 := by
 intro P
 obtain ⟨L,_,peel,all⟩:=actual_raw_peeling P
 obtain ⟨root,sub,reloc⟩:=vary_center peel
 have fit:interior root.fill⊆P.region:=interior_subset.trans (sub.trans all.subset)
 refine ⟨interior root.fill,isOpen_interior,face_bulk root,isOpen_interior.subset_interior_iff.mpr fit,?_⟩
 intro c ci r rp
 have poss : Nonempty (Plan P.region (Metric.ball c.val r)) := by
   simpa only [all] using land_peeling (reloc _ (interior_subset ci)) rp
 obtain ⟨s⟩:=poss
 let m:PlaneMotion P:=⟨fun z=>⟨s.path z,s.inside z.1 z.2⟩,s.path.continuous.subtype_mk (fun z=>s.inside z.1 z.2)⟩
 have len:rollLengths m:=fun t γ=>s.lengths t γ
 exact ⟨m,pre m,fun p=>Subtype.ext (s.start p),fun z=>ChartCompact.paper_apply _,len,
   paper_lengths m len,real_layers m s.layers,fun p=>s.finish p⟩
end Astra3.PaperGeometry
theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1.H1 := Astra3.PaperGeometry.planar_packet
