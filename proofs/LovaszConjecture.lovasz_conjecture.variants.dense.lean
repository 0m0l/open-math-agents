import FormalConjectures.Wikipedia.LovaszConjecture
open SimpleGraph Finset LovaszConjecture
namespace LovaszDense
abbrev Sg:=SimpleGraph
abbrev Fs:=Finset
abbrev Ft:=Fintype
abbrev Dr {a:Type*} (r:a->a->Prop):=DecidableRel r
abbrev De (a:Type*):=DecidableEq a
abbrev uF {a:Type*} [Ft a] (p:a->Prop) [DecidablePred p]:=univ.filter p
abbrev uB {a b:Type*} [Ft a] [De b] (f:a->Fs b):=univ.biUnion f
abbrev Fc (a:Type*) [Ft a]:=Fintype.card a
abbrev _root_.SimpleGraph.nb {V:Type*} (G:Sg V) (v:V) [Ft (G.neighborSet v)]:=G.neighborFinset v
abbrev _root_.List.tf {a:Type*} [De a] (l:List a):=l.toFinset
@[simp] lemma uF_def {a:Type*}[Ft a](p:a->Prop)[DecidablePred p]:uF p=univ.filter p:=rfl
@[simp] lemma uB_def {a b:Type*}[Ft a][De b](f:a->Fs b):uB f=univ.biUnion f:=rfl
@[simp] lemma Fc_def (a:Type*)[Ft a]:Fc a=Fintype.card a:=rfl
lemma qa {V:Type*}[Ft V](G:Sg V)[Dr G.Adj](v:V):#(G.nb v)=G.degree v:=G.card_neighborFinset_eq_degree v
lemma qb {V:Type*}[Ft V](G:Sg V)[Dr G.Adj](v w:V):w∈G.nb v<->G.Adj v w:=G.mem_neighborFinset v w
lemma qh {a:Type*}[De a]:([]:List a).tf=∅:=List.toFinset_nil
lemma qk (n:ℕ):Fc (Fin n)=n:=Fintype.card_fin n
lemma ql (a b:Type*)[Ft a][Ft b]:Fc (a × b)=Fc a*Fc b:=Fintype.card_prod a b
lemma qm:Fc Bool=2:=Fintype.card_bool
noncomputable abbrev qr {a:Type*}[Ft a]{n:ℕ}(h:Fc a=n):a ≃ Fin n:=Fintype.equivFinOfCardEq h
abbrev qu:=@Finset.sum_le_sum_of_subset_of_nonneg
abbrev qv:=@biUnion_subset_biUnion_of_subset_left
abbrev qw:=@List.take_succ_eq_append_getElem
abbrev qx:=@Finset.disjoint_of_subset_right
abbrev qy:=@Finset.disjoint_of_subset_left
abbrev qz:=@List.getLast?_append_of_ne_nil
abbrev q3:=@List.getLast?_eq_some_getLast
abbrev q4:=@List.exists_mem_of_length_pos
abbrev q5:=@List.dropLast_append_getLast
abbrev q7:=@Finset.sum_le_sum_of_subset
abbrev q8:=@List.head?_append_of_ne_nil
abbrev q9:=@List.exists_cons_of_ne_nil
abbrev qB:=@mul_le_mul_of_nonneg_right
abbrev qC:=@div_le_div_of_nonneg_right
abbrev qD:=@eq_empty_iff_forall_notMem
abbrev qE:=@List.getElem_append_right
abbrev qF:=@union_inter_distrib_right
abbrev qG:=@mul_le_mul_of_nonneg_left
abbrev qH:=@div_le_div_of_nonneg_left
abbrev qI:=@not_nonempty_iff_eq_empty
abbrev qJ:=@disjoint_sdiff_self_right
abbrev qL:=@List.getElem_append_left
abbrev qN:=@disjoint_sdiff_self_left
abbrev qO:=@inter_union_distrib_left
abbrev qQ:=@Nat.le_mul_of_pos_right
abbrev qS:=@Nat.strong_induction_on
abbrev qU:=@card_image_of_injective
abbrev qV:=@inter_subset_inter_left
abbrev qW:=@List.getLast?_cons_cons
abbrev qX:=@List.getLast?_singleton
abbrev qY:=@Finset.sum_add_distrib
abbrev qZ:=@Finset.sum_sub_distrib
abbrev za:=@Finset.sum_union_inter
abbrev zb:=@Nat.le_mul_of_pos_left
abbrev zc:=@List.getElem_cons_succ
abbrev zd:=@le_of_mul_le_mul_right
abbrev ze:=@card_union_of_disjoint
abbrev zf:=@Finset.disjoint_right
abbrev zg:=@List.mem_append_right
abbrev zh:=@le_of_mul_le_mul_left
abbrev zi:=@card_insert_of_notMem
abbrev zj:=@sdiff_union_of_subset
abbrev zk:=@Subtype.val_injective
abbrev zl:=@exists_subset_card_eq
abbrev zm:=@Nat.le_div_iff_mul_le
abbrev zn:=@subset_biUnion_of_mem
abbrev zo:=@Finset.disjoint_left
abbrev zp:=@Finset.add_sum_erase
abbrev zq:=@Nat.sub_one_lt_floor
abbrev zr:=@Nat.add_le_add_right
abbrev zs:=@Nat.mul_le_mul_right
abbrev zt:=@List.nodup_singleton
abbrev zu:=@List.mem_append_left
abbrev zv:=@List.mem_cons_of_mem
abbrev zw:=@card_sdiff_of_subset
abbrev zx:=@Nat.ceil_lt_add_one
abbrev zy:=@Nat.add_le_add_left
abbrev zz:=@Nat.mul_le_mul_left
abbrev z1:=@Function.comp_apply
abbrev z2:=@Disjoint.mono_right
abbrev z3:=@disjoint_empty_left
abbrev z4:=@Finset.sum_biUnion
abbrev z5:=@Nat.pos_of_ne_zero
abbrev z6:=@Real.mul_self_sqrt
abbrev z7:=@List.length_append
abbrev zA:=@List.mem_cons_self
abbrev zB:=@List.mem_singleton
abbrev zC:=@List.getElem_idxOf
abbrev zD:=@Bool.false_eq_true
abbrev zE:=@Bool.true_eq_false
abbrev zF:=@Function.Injective
abbrev zG:=@card_erase_add_one
abbrev zH:=@mem_singleton_self
abbrev zI:=@inter_subset_right
abbrev zJ:=@subset_union_right
abbrev zK:=@erase_eq_of_notMem
abbrev zL:=@image_subset_image
abbrev zM:=@div_mul_eq_mul_div
abbrev zN:=@IsVertexTransitive
abbrev zO:=@List.getElem_of_eq
abbrev zP:=@Equiv.Perm.coe_mul
abbrev zQ:=@Equiv.Perm.inv_def
abbrev zR:=@Finset.sum_le_sum
abbrev zS:=@Finset.sum_nonneg
abbrev zT:=@Finset.sum_subset
abbrev zU:=@Finset.sum_filter
abbrev zV:=@Nat.mul_mod_right
lemma zW {x:ℝ}:0 < x->0 < Real.sqrt x:=Real.sqrt_pos.mpr
abbrev zX:=@Real.sqrt_le_sqrt
abbrev zY:=@List.nodup_append
abbrev zZ:=@List.append_assoc
abbrev ja:=@Option.some.injEq
abbrev jb:=@card_erase_of_mem
abbrev jc:=@inter_subset_left
abbrev jd:=@subset_union_left
abbrev je:=@mem_insert_of_mem
abbrev jf:=@pow_le_pow_right₀
abbrev jg:=@List.getElem_take
abbrev jh:=@not_false_eq_true
abbrev ji:=@decide_eq_true_eq
abbrev jj:=@Finset.sum_congr
abbrev jk:=@Finset.sum_const
abbrev jl:=@Finset.sum_union
abbrev jm:=@Finset.sum_image
abbrev jn:=@Finset.sum_boole
lemma jo {a:Type*}[Semiring a][PartialOrder a][IsStrictOrderedRing a]{n:ℕ}:0 < n->(0:a) < n:=Nat.cast_pos.mpr
abbrev jp:=@Nat.mod_eq_of_lt
abbrev jq:=@Nat.succ_ne_zero
abbrev jr:=@Real.sqrt_nonneg
abbrev js:=@List.length_cons
abbrev ju:=@mem_of_mem_erase
abbrev jv:=@List.not_mem_nil
abbrev jw:=@List.getElem_mem
abbrev jx:=@SimpleGraph.edgeDensity_comm
abbrev jy:=@Finset.sum_comm
abbrev jz:=@Finset.card_bij
abbrev j3:=@Nat.cast_nonneg
lemma j4 {a:Type*}[AddMonoidWithOne a][PartialOrder a][AddLeftMono a][ZeroLEOneClass a][CharZero a]{m n:ℕ}:m<=n->(m:a)<=n:=Nat.cast_le.mpr
lemma j5 {a:Type*}[Semiring a][PartialOrder a][IsStrictOrderedRing a]{n:ℕ}:(0:a) < n->0 < n:=Nat.cast_pos.mp
abbrev j6:=@Nat.zero_lt_one
abbrev j7:=@List.length_nil
abbrev j8:=@List.nodup_cons
abbrev j9:=@List.mem_append
abbrev jA:=@List.mem_filter
abbrev jB:=@List.head?_cons
lemma jD {a b:Type*}{s:Fs a}{t:Fs b}{p:a × b}:p.1∈s/\p.2∈t->p∈s ×ˢ t:=mem_product.mpr
abbrev jE:=@card_biUnion_le
abbrev jF:=@mem_insert_self
abbrev jG:=@mem_union_right
abbrev jH:=@insert_empty_eq
abbrev jI:=@ne_of_mem_erase
abbrev jJ:=@div_le_div_iff₀
abbrev jK:=@Nat.le_add_left
abbrev jL:=@Nat.not_lt_zero
abbrev jM:=@Nat.le_self_pow
abbrev jN:=@Finset.mul_sum
abbrev jO:=@Finset.sum_mul
abbrev jP:=@Nat.add_le_add
abbrev jQ:=@Nat.mul_div_le
abbrev jR:=@Bool.not_false
abbrev jU:=@card_singleton
abbrev jV:=@card_insert_le
abbrev jW:=@mem_union_left
abbrev jX:=@lt_of_lt_of_le
abbrev jY:=@List.nodup_nil
abbrev jZ:=@card_filter_le
abbrev ka:=@Option.mem_def
abbrev kb:=@Nat.cast_zero
abbrev kc:=@List.mem_cons
abbrev kd:=@Bool.not_true
abbrev ke:=@Disjoint.mono
abbrev kk:=@card_image_le
abbrev kl:=@card_union_le
abbrev km:=@mem_singleton
abbrev kn:=@filter_subset
abbrev ko:=@List.finRange
abbrev kp:=@sq_pos_of_pos
abbrev kq:=@Nat.lt_irrefl
abbrev kr:=@Nat.cast_pos
abbrev ks:=@Nat.cast_sub
abbrev kt:=@Nat.floor_le
abbrev ku:=@Real.sqrt_sq
abbrev kv:=@Real.sq_sqrt
abbrev kw:=@List.mem_map
abbrev k6:=@union_subset
abbrev k7:=@empty_subset
abbrev k8:=@card_le_card
abbrev k9:=@card_biUnion
abbrev kA:=@sdiff_subset
abbrev kB:=@erase_subset
abbrev kC:=@notMem_empty
abbrev kD:=@min_le_right
abbrev kE:=@le_max_right
abbrev kF:=@nsmul_eq_mul
abbrev kG:=@div_le_iff₀'
abbrev kH:=@card_product
abbrev kI:=@Nat.cast_mul
abbrev kJ:=@Nat.cast_add
abbrev kK:=@Nat.cast_one
abbrev kL:=@Nat.succ_pos
abbrev kM:=@card_eq_zero
abbrev kN:=@Bool.not_not
abbrev kO:=@Nat.cast_id
abbrev kP:=@Nat.le_ceil
abbrev kQ:=@Nat.le_succ
abbrev kR:=@Fin.ext_iff
abbrev kS:=@Subtype.ext
abbrev kT:=@Prod.mk.inj
abbrev kV:=@card_le_two
abbrev kW:=@subset_univ
abbrev kX:=@min_le_left
abbrev kY:=@le_max_left
abbrev kZ:=@pow_le_one₀
abbrev pa:=@mem_biUnion
abbrev pb:=@smul_eq_mul
abbrev pc:=@div_le_iff₀
abbrev pd:=@le_div_iff₀
abbrev pe:=@Subtype.val
abbrev pf:=@union_empty
abbrev pg:=@Nat.mod_lt
abbrev ph:=@card_empty
abbrev pi:=@union_comm
abbrev pj:=@pow_nonneg
abbrev pk:=@mem_filter
abbrev pl:=@mem_insert
abbrev pm:=@Finset.Subset.rfl
abbrev pn:=@Equiv.Perm
abbrev po:=@div_nonneg
abbrev pp:=@Nat.sub_le
abbrev pq:=@mem_sdiff
abbrev pr:=@mem_inter
abbrev ps:=@mem_union
abbrev pt:=@mem_image
abbrev pu:=@mem_erase
abbrev pv:=@sq_nonneg
abbrev pw:=@card_pair
abbrev px:=@Prod.ext
abbrev py:=@card_pos
abbrev pz:=@mem_univ
abbrev p4:=@congrArg
abbrev p5:=@true_and
abbrev p6:=@and_true
abbrev p7:=@or_false
abbrev p8:=@iff_true
abbrev p9:=@add_zero
abbrev pC:=@add_comm
abbrev pD:=@mul_comm
abbrev pE:=@and_comm
abbrev pF:=@adj_comm
abbrev pG:=@Fin.ext
abbrev pH:=@mul_pos
abbrev pI:=@eq_comm
abbrev pJ:=@Iff.rfl
abbrev pK:=@Or.inl
abbrev pL:=@Or.inr
abbrev pM:=@le_min
abbrev pN:=@lt_min
abbrev pO:=@not_or
abbrev pP:=@le_rfl
abbrev Z:=ℝ
lemma pQ {m n:ℕ}(h:m<=n):(m:Z)<=(n:Z):=Nat.cast_le.mpr h
lemma pR {n:ℕ}(h:0 < n):(0:Z) < (n:Z):=Nat.cast_pos.mpr h
section
variable {a:Type*}[De a]
lemma qc {x:a}{l:List a}:x∈l->x∈l.tf:=List.mem_toFinset.mpr
lemma qd {x:a}{l:List a}:x∈l.tf->x∈l:=List.mem_toFinset.mp
lemma qe {x:a}{l:List a}:x∈l.tf<->x∈l:=List.mem_toFinset
lemma qf {s t:List a}:(s++t).tf=s.tf∪t.tf:=List.toFinset_append
lemma qg {x:a}{l:List a}:(x::l).tf=insert x l.tf:=List.toFinset_cons
lemma qi (l:List a):#l.tf<=l.length:=List.toFinset_card_le l
lemma qj {l:List a}(h:l.Nodup):#l.tf=l.length:=List.toFinset_card_of_nodup h
lemma qK {s t:Fs a}:Disjoint s t->∀ ⦃x⦄,x∈t->x∉s:=Finset.disjoint_right.mp
lemma qM {s t u:Fs a}:Disjoint s t/\Disjoint s u->Disjoint s (t∪u):=disjoint_union_right.mpr
lemma qP {s t:Fs a}:Disjoint s t->∀ ⦃x⦄,x∈s->x∉t:=Finset.disjoint_left.mp
lemma qT {s t u:Fs a}:Disjoint s u/\Disjoint t u->Disjoint (s∪t) u:=disjoint_union_left.mpr
lemma kf {s t:Fs a}{x:a}:x∈s/\x∉t->x∈s\t:=mem_sdiff.mpr
lemma kg {s t:Fs a}{x:a}:x∈s/\x∈t->x∈s∩t:=mem_inter.mpr
lemma kj {s:Fs a}{x y:a}:x≠y/\x∈s->x∈s.erase y:=mem_erase.mpr
lemma kx {s t:Fs a}{x:a}:x∈s\t->x∈s/\x∉t:=mem_sdiff.mp
lemma ky {s t:Fs a}{x:a}:x∈s∩t->x∈s/\x∈t:=mem_inter.mp
lemma k3 {s t:Fs a}{x:a}:x∈s∪t->x∈s\/x∈t:=mem_union.mp
lemma k4 {s:Fs a}{x y:a}:x∈s.erase y->x≠y/\x∈s:=mem_erase.mp
end
section
variable {a:Type*}[Ft a]
lemma qo:0< Fc a->Nonempty a:=Fintype.card_pos_iff.mp
lemma qp:Nonempty a->0< Fc a:=Fintype.card_pos_iff.mpr
lemma qq:0< Fc a<->Nonempty a:=Fintype.card_pos_iff
lemma qs:#(univ:Fs a)=Fc a:=Finset.card_univ
lemma qt (s:Fs a):#s<=Fc a:=Finset.card_le_univ s
end
section
variable {a b:Type*}[De b]
lemma jC {s:Fs a}{t:a->Fs b}{y:b}:(∃ x∈s,y∈t x)->y∈s.biUnion t:=mem_biUnion.mpr
lemma jT {s:Fs a}{t:a->Fs b}{y:b}:y∈s.biUnion t->∃ x∈s,y∈t x:=mem_biUnion.mp
lemma ki {s:Fs a}{f:a->b}{y:b}:(∃ x∈s,f x=y)->y∈s.image f:=mem_image.mpr
lemma kz {s:Fs a}{f:a->b}{y:b}:y∈s.image f->∃ x∈s,f x=y:=mem_image.mp
end
section
variable {a:Type*}
lemma qn (s:Fs a):Fc s=#s:=Fintype.card_coe s
lemma q6 {s:Fs a}:¬s.Nonempty->s=∅:=not_nonempty_iff_eq_empty.mp
lemma z8 {x:a}{l:List a}:(x::l).Nodup->x∉l/\l.Nodup:=List.nodup_cons.mp
lemma z9 {x:a}{s t:List a}:x∈s++t->x∈s\/x∈t:=List.mem_append.mp
lemma jt {x y:a}:x∈({y}:Fs a)->x=y:=mem_singleton.mp
lemma jS {s:Fs a}{p:a->Prop}[DecidablePred p]{x:a}:x∈s/\p x->x∈s.filter p:=mem_filter.mpr
lemma kh {s:Fs a}{p:a->Prop}[DecidablePred p]{x:a}:x∈s.filter p->x∈s/\p x:=mem_filter.mp
lemma k5 {s:Fs a}:s.Nonempty->0 < #s:=card_pos.mpr
lemma kU {s:Fs a}:0 < #s->s.Nonempty:=card_pos.mp
end
section
variable {V:Type*} [Ft V] [De V]
def ya (G:Sg V)[Dr G.Adj]: Fs (pn V):=uF fun σ=>∀ x y:V,G.Adj (σ x) (σ y)<->G.Adj x y
lemma yb {G:Sg V}[Dr G.Adj]{a:pn V}: a∈ya G<->∀ x y:V,G.Adj (a x) (a y)<->G.Adj x y:=by
 simp[ya]
lemma yc (G:Sg V)[Dr G.Adj]: (1:pn V)∈ya G:=by
 simp[yb]
lemma yd (G:Sg V)[Dr G.Adj]: (ya G).Nonempty:=⟨1,yc G⟩
lemma ye {G:Sg V}[Dr G.Adj]{e d:pn V}(a:e∈ya G)(b:d∈ya G): e*d∈ya G:=by
 rw[yb] at a b ⊢;intro x y;simp only[zP,z1];exact (a (d x) (d y)).trans (b x y)
lemma yf {G:Sg V}[Dr G.Adj]{b:pn V}(a:b∈ya G): b⁻¹∈ya G:=by
 rw[yb] at a ⊢;intro x y;have h:=a (b⁻¹ x) (b⁻¹ y);simpa using h.symm
lemma yg {G:Sg V}[Dr G.Adj](a:zN G)(u v:V): ∃ σ∈ya G,σ u=v:=by
 obtain ⟨d,b⟩:=a u v;refine ⟨d.toEquiv,?_,b⟩;rw[yb];intro x y;exact d.map_rel_iff
lemma yh {G:Sg V}[Dr G.Adj]{a:pn V}(b:a∈ya G)(v:V): G.nb (a v)=(G.nb v).image a:=by
 ext w;simp only[qb,pt];constructor;{intro d;refine ⟨a⁻¹ w,?_,a.apply_symm_apply w⟩;rw[<- (yb.mp b) v (a⁻¹ w)];simpa using d};{rintro ⟨u,e,rfl⟩;exact (yb.mp b v u).mpr e}
lemma yi {G:Sg V}[Dr G.Adj]{a:pn V}(b:a∈ya G)(v:V): G.degree (a v)=G.degree v:=by
 rw[<- qa,<- qa,yh b,qU _ a.injective]
lemma yj {G:Sg V}[Dr G.Adj](a:zN G)(u v:V): G.degree u=G.degree v:=by
 obtain ⟨d,b,rfl⟩:=yg a u v;exact (yi b u).symm
lemma yl {G:Sg V}[Dr G.Adj](a:zN G)(v:V): G.degree v=G.minDegree:=by
 have:Nonempty V:=⟨v⟩;obtain ⟨u,b⟩:=G.exists_minimal_degree_vertex;rw[yj a v u,b]
lemma ym {G:Sg V}[Dr G.Adj](a:zN G): ∑ v:V,G.degree v=Fc V*G.minDegree:=by
 have h:∀ v∈(univ:Fs V),G.degree v=G.minDegree:=fun v _=> yl a v;rw[jj rfl h,jk,qs,pb]
lemma yn {G:Sg V}[Dr G.Adj]{a:pn V}(b:a∈ya G)(v:V)(S:Fs V): #(G.nb (a v)∩S.image a)=#(G.nb v∩S):=by
 rw[yh b,<- Finset.image_inter _ _ a.injective,qU _ a.injective]
def yo {α β:Type*}[De α][De β](A:Fs α)(B:Fs β)(R:α->β->Prop)(M:Fs (α × β)): Prop:=(∀ p∈M,p.1∈A/\p.2∈B/\R p.1 p.2)/\Set.InjOn Prod.fst (M:Set (α × β))/\Set.InjOn Prod.snd (M:Set (α × β))
theorem yp {g f:Type*}[De g][De f](A:Fs g)(B:Fs f)(R:g->f->Prop)[∀ a b,Decidable (R a b)](t:ℕ)(e:∀ S⊆A,∀ T⊆B,(∀ a∈A,∀ b∈B,R a b->a∈S\/b∈T)->t<=#S+#T): ∃ M:Fs (g × f),yo A B R M/\#M=t:=by
 have hz:t<=#A:=(by have h:=e A pm ∅ (k7 B) (fun a ha _ _ _=>pK ha);simpa using h);set d:=#A-t;let N:{a // a∈A}->Fs (Sum f (Fin d)):=fun a=> (B.filter (R a.1)).image Sum.inl∪(univ:Fs (Fin d)).image Sum.inr;have O:∀ s:Fs {a // a∈A},#s<=#(s.biUnion N):=(by intro s;by_cases hs:s.Nonempty;{let E:Fs g:=s.image pe;have r:E⊆A:=(by intro a ha;rcases kz ha with ⟨x,_,rfl⟩;exact x.2);have h0:#E=#s:=qU _ zk;let L:Fs f:=B.filter fun b=>∃ a∈E,R a b;have F:L⊆B:=kn _ _;have hu:t<=#(A\E)+#L:=(by refine e (A\E) kA L F ?_;intro a ha b hb hr;by_cases h3:a∈E;{exact pL (jS ⟨hb,a,h3,hr⟩)};{exact pK (kf ⟨ha,h3⟩)});have P:Disjoint (L.image Sum.inl) ((univ:Fs (Fin d)).image Sum.inr):=(by rw[zo];intro x hl hm;rcases kz hl with ⟨_,_,rfl⟩;rcases kz hm with ⟨_,_,h⟩;exact Sum.inl_ne_inr h.symm);have h4:L.image Sum.inl∪(univ:Fs (Fin d)).image Sum.inr⊆s.biUnion N:=(by intro x z;rcases k3 z with z|z;{rcases kz z with ⟨b,hb,rfl⟩;rcases kh hb with ⟨hq,a,h8,hr⟩;rcases kz h8 with ⟨a',h9,rfl⟩;exact jC ⟨a',h9,jW _ (ki ⟨b,jS ⟨hq,hr⟩,rfl⟩)⟩};{obtain ⟨a0,hj⟩:=hs;exact jC ⟨a0,hj,jG _ z⟩});have m:#(L.image Sum.inl∪(univ:Fs (Fin d)).image Sum.inr)=#L+d:=(by rw[ze P,qU _ Sum.inl_injective,qU _ Sum.inr_injective,qs,qk]);have G:#(A\E)=#A-#E:=zw r;have he:#E<=#A:=k8 r;have hf:#s<=#L+d:=(by omega);exact hf.trans (m▸k8 h4)};{rw[q6 hs];simp});obtain ⟨C,v,J⟩:=(Finset.all_card_le_biUnion_card_iff_exists_injective N).mp O;let n:Fs {a // a∈A}:=uF fun a=>(C a).isLeft;let j:Fs {a // a∈A}:=uF fun a=>¬(C a).isLeft;have hg:#n+#j=#A:=(by rw[Finset.card_filter_add_card_filter_not,qs,qn]);have Q:#j<=d:=by
  by_cases hd:d=0;{have H:j=∅:=(by rw[qD];intro a ha;have h:=(kh ha).2;cases hφa:C a with | inl _=>simp[hφa] at h | inr k=>exact absurd k.isLt (by omega));simp[H]}
  {
   have U:#j<=#(univ:Fs (Fin d)):=card_le_card_of_injOn
     (fun a:{a // a∈A}=>match C a with
      | Sum.inr k=>k
      | Sum.inl _=>⟨0,z5 hd⟩)
     (fun _ _=>pz _)
     (by
      intro a1 hn a2 ho l;have h1:=(kh hn).2;have h2:=(kh ho).2
      cases hφ1:C a1 with
      | inl _=>simp[hφ1] at h1
      | inr k1=>
       cases hφ2:C a2 with
       | inl _=>simp[hφ2] at h2
       | inr k2=>
        dsimp only at l;rw[hφ1,hφ2] at l
        exact v (hφ1.trans (p4 Sum.inr l) |>.trans hφ2.symm))
   simpa using U
  }
 have o:t<=#n:=(by omega);obtain ⟨M0,K,D⟩:=zl o;have i:∀ x∈M0,∃ b∈B,C x=Sum.inl b/\R x.1 b:=by
  intro x z;have I:=(kh (K z)).2;have h6:=J x
  cases hφx:C x with
  | inr k=>simp[hφx] at I
  | inl b=>
   simp only[N,hφx,ps,pt,pk] at h6;rcases h6 with ⟨b',⟨hc,hr⟩,l⟩|⟨k,_,l⟩
   {
    cases Sum.inl.inj l
    exact ⟨b,hc,rfl,hr⟩
   }
   {exact (Sum.inl_ne_inr l.symm).elim}
 let u:{x // x∈M0}->g × f:=fun x=> (x.1.1,(i x.1 x.2).choose);have q:zF u:=(by intro x y l;have h1:x.1.1=y.1.1:=p4 Prod.fst l;exact kS (kS h1));let M:Fs (g × f):=univ.image u;refine ⟨M,⟨?_,?_,?_⟩,?_⟩;{intro p hp;rcases kz hp with ⟨x,_,rfl⟩;have w:=(i x.1 x.2).choose_spec;exact ⟨x.1.2,w.1,w.2.2⟩};{intro p1 V p2 W l;rcases kz V with ⟨X,_,rfl⟩;rcases kz W with ⟨Y,_,rfl⟩;have z:X=Y:=kS (kS l);rw[z]};{intro p1 V p2 W l;rcases kz V with ⟨X,_,rfl⟩;rcases kz W with ⟨Y,_,rfl⟩;have h1:=(i X.1 X.2).choose_spec.2.1;have h2:=(i Y.1 Y.2).choose_spec.2.1;have z:X.1=Y.1:=v (h1.trans (p4 Sum.inl l) |>.trans h2.symm);have hi:X=Y:=kS z;rw[hi]};{rw[qU _ q,qs,qn,D]}
theorem yq (G H:Sg V)[Dr G.Adj][Dr H.Adj](a:zN G)(e:0< G.minDegree)(j:H<=G){g:Z}(i:(1-g)*(∑ v:V,(G.degree v:Z))<=∑ v:V,(H.degree v:Z))(f:V->Z)(b:∀ v,0<=f v)(d:∀ u v,H.Adj u v->1<=f u+f v): (1-g)*(Fc V:Z)/2<=∑ v:V,f v:=by
 have:Nonempty V:=(by by_contra h;rw[not_nonempty_iff] at h;have T:G.minDegree=0:=(by simp[SimpleGraph.minDegree]);omega);let A:=ya G;have s:(0:Z)< (#A:Z):=jo (yd G).card_pos;let n:V->Z:=fun v=>(∑ k∈A,f (k v))/(#A:Z);have o:∀ u v:V,n u=n v:=(by intro u v;obtain ⟨M,I,J⟩:=yg a u v;dsimp only[n];congr 1;refine Finset.sum_bij (fun k _=>k*M⁻¹) ?_ ?_ ?_ ?_;{intro k z;exact ye z (yf I)};{intro Q _ R _ L;exact mul_right_cancel L};{intro k z;refine ⟨k*M,ye z I,by simp⟩};{intro k _;simp[zP,<- J]});obtain ⟨N⟩:=‹Nonempty V›;set c:=n N;have p:∀ v:V,n v=c:=fun v=>o v N;have t:∑ v:V,n v=∑ v:V,f v:=by
  calc
   ∑ v:V,n v=(∑ v:V,∑ k∈A,f (k v))/(#A:Z):=by simp only[n,<- Finset.sum_div]
   _=(∑ k∈A,∑ v:V,f (k v))/(#A:Z):=by rw[jy]
   _=(∑ S∈A,∑ v:V,f v)/(#A:Z):=by
    congr 1
    refine jj rfl fun k _=>?_
    exact Equiv.sum_comp k f
   _=∑ v:V,f v:=by rw[jk,kF,mul_div_cancel_left₀ _ s.ne']
 have B:∑ v:V,f v=(Fc V:Z)*c:=(by rw[<- t];simp[p]);have l:∀ k∈A,∑ u:V,∑ v∈G.nb u,(f (k u)+f (k v))=∑ u:V,∑ v∈G.nb u,(f u+f v):=by
  intro k z
  calc
   ∑ u:V,∑ v∈G.nb u,(f (k u)+f (k v)) =∑ u:V,∑ w∈G.nb (k u),(f (k u)+f w):=by
     refine jj rfl fun u _=>?_
     rw[yh z u,jm (fun x _ y _ h=>k.injective h)]
   _=∑ u:V,∑ w∈G.nb u,(f u+f w):=Equiv.sum_comp k (fun x=>∑ w∈G.nb x,(f x+f w))
 have m : ∑ u:V,∑ v∈G.nb u,(n u+n v)=∑ u:V,∑ v∈G.nb u,(f u+f v):=by
  calc
   ∑ u:V,∑ v∈G.nb u,(n u+n v) =∑ u:V,∑ v∈G.nb u,(∑ k∈A,(f (k u)+f (k v)))/(#A:Z):=by
     refine jj rfl fun u _=>jj rfl fun v _=>?_
     simp only[n,<- add_div,qY]
   _=(∑ u:V,∑ v∈G.nb u,∑ k∈A,(f (k u)+f (k v)))/(#A:Z):=by simp only[<- Finset.sum_div]
   _=(∑ k∈A,∑ u:V,∑ v∈G.nb u,(f (k u)+f (k v)))/(#A:Z):=by
     congr 1
     trans (∑ u:V,∑ k∈A,∑ v∈G.nb u,(f (k u)+f (k v)))
     {exact jj rfl fun u _=>jy}
     {exact jy}
   _=∑ u:V,∑ v∈G.nb u,(f u+f v):=by rw[jj rfl l,jk,kF,mul_div_cancel_left₀ _ s.ne']
 have C:∑ u:V,∑ v∈G.nb u,(n u+n v)=2*c*(∑ u:V,(G.degree u:Z)):=(by have O:∀ u:V,∑ v∈G.nb u,(n u+n v)=(G.degree u:Z)*(2*c):=(by intro u;simp only[p,jk,kF,qa];ring);simp_rw [O,<- jO,pD]);have D:∑ u:V,(H.degree u:Z)<=∑ u:V,∑ v∈G.nb u,(f u+f v):=by
  refine zR fun u _=>?_;have E:H.nb u⊆G.nb u:=(by intro v K;rw[qb] at K ⊢;exact j K)
  calc
   (H.degree u:Z)=∑ W∈H.nb u,(1:Z):=by simp[qa]
   _<=∑ v∈H.nb u,(f u+f v):=zR fun v K=>d u v ((qb H u v).mp K)
   _<=∑ v∈G.nb u,(f u+f v):=qu E (fun v _ _=>add_nonneg (b u) (b v))
 have q:(0:Z) < ∑ u:V,(G.degree u:Z):=(by have r:0 < ∑ u:V,G.degree u:=(by rw[ym a];exact Nat.mul_pos Fintype.card_pos e);exact_mod_cast r);have P:1-g<=2*c:=by
  have F:(1-g)*(∑ u:V,(G.degree u:Z))<=(2*c)*(∑ u:V,(G.degree u:Z)):=by
   calc
    (1-g)*(∑ u:V,(G.degree u:Z))<=∑ u:V,(H.degree u:Z):=i
    _<=∑ u:V,∑ v∈G.nb u,(f u+f v):=D
    _=2*c*(∑ u:V,(G.degree u:Z)):=m.symm.trans C
  exact zd F q
 rw[B];have U:(0:Z)<=Fc V:=j3 _;nlinarith
theorem yr (G H:Sg V)[Dr G.Adj][Dr H.Adj](b:zN G)(e:0< G.minDegree)(n:H<=G){l:Z}(g:(1-l)*(∑ v:V,(G.degree v:Z))<=∑ v:V,(H.degree v:Z)){k m:ℕ}(p:0< m)(C:Fin k->Fs V)(a:Pairwise fun i j=>Disjoint (C i) (C j))(d:∀ i,#(C i)=m)(R:Sg (Fin k))[Dr R.Adj](o:∀ u v,H.Adj u v->∃ i j,u∈C i/\v∈C j/\R.Adj i j)(t:ℕ)(q:(t:Z)<=(1-l)*(Fc V:Z)/(m:Z)): ∃ M:Fs (Fin k × Fin k),yo univ univ R.Adj M/\#M=t:=by
 refine yp univ univ R.Adj t ?_;intro S _ T _ z;let f:V->Z:=fun v=>
  if h:∃ i,v∈C i then ((if h.choose∈S then (1:Z) else 0)+(if h.choose∈T then (1:Z) else 0))/2
  else 0
 have r:∀ i,∀ v∈C i,f v=((if i∈S then (1:Z) else 0)+(if i∈T then (1:Z) else 0))/2:=(by intro i v A;have B:∃ j,v∈C j:=⟨i,A⟩;have Y:B.choose=i:=(by by_contra D;exact (qP (a D)) B.choose_spec A);simp only[f,dif_pos B,Y]);have E:∀ v,0<=f v:=(by intro v;dsimp only[f];split_ifs <;> norm_num);have s:∀ u v,H.Adj u v->1<=f u+f v:=(by intro u v X;obtain ⟨i,j,U,W,y⟩:=o u v X;rw[r i u U,r j v W];have O:=z i (pz i) j (pz j) y;have P:=z j (pz j) i (pz i) y.symm;rcases O with J|K <;> rcases P with L|N;{simp only[J,L,↓reduceIte];split_ifs <;> linarith};{simp only[J,N,↓reduceIte];split_ifs <;> linarith};{simp only[K,L,↓reduceIte];split_ifs <;> linarith};{simp only[K,N,↓reduceIte];split_ifs <;> linarith});have w:∑ v:V,f v=(m:Z)*((#S:Z)+(#T:Z))/2:=by
  have F:∀ v:V,v∉(uB C)->f v=0:=(by intro v A;have D:¬∃ i,v∈C i:=(by rintro ⟨i,hi⟩;exact A (jC ⟨i,pz i,hi⟩));simp[f,D])
  calc
   ∑ v:V,f v=∑ v∈uB C,f v:=by
    symm
    refine zT (kW _) fun v _ A=>F v A
   _=∑ i:Fin k,∑ v∈C i,f v:=by rw[z4 (fun i _ j _ hij=>a hij)]
   _=∑ i:Fin k,(m:Z)*(((if i∈S then (1:Z) else 0)+(if i∈T then (1:Z) else 0))/2):=by
    refine jj rfl fun i _=>?_
    rw[jj rfl (fun v A=>r i v A),jk,d i,kF]
   _=(m:Z)*(∑ i:Fin k,((if i∈S then (1:Z) else 0)+(if i∈T then (1:Z) else 0)))/2:=by rw[<- jN,<- Finset.sum_div,mul_div_assoc]
   _=(m:Z)*((#S:Z)+(#T:Z))/2:=by
    rw[qY]
    simp
 have Q:=yq G H b e n g f E s;rw[w] at Q;have x:=pR p;have I:(t:Z)<=(#S:Z)+(#T:Z):=(by have O:(1-l)*(Fc V:Z)<=(m:Z)*((#S:Z)+(#T:Z)):=(by linarith);have P:=(kG x).mpr O;exact q.trans P);exact_mod_cast I
theorem ys (G H:Sg V)[Dr G.Adj][Dr H.Adj](d:zN G)(l:0< G.minDegree)(p:H<=G){o:Z}(n:(1-o)*(∑ v:V,(G.degree v:Z))<=∑ v:V,(H.degree v:Z)){k m:ℕ}(r:0< m)(C:Fin k->Fs V)(b:Pairwise fun i j=>Disjoint (C i) (C j))(e:∀ i,#(C i)=m)(a:Fin k->Bool)(R:Sg (Fin k))[Dr R.Adj](g:∀ i j,R.Adj i j->a i≠a j)(q:∀ u v,H.Adj u v->∃ i j,u∈C i/\v∈C j/\R.Adj i j)(t:ℕ)(s:(t:Z)<=(1-o)*(Fc V:Z)/(2*(m:Z))): ∃ M:Fs (Fin k × Fin k),yo (uF fun i=>a i=false) (uF fun i=>a i=true) R.Adj M/\#M=t:=by
 let U:Fs (Fin k):=uF fun i=>a i=false;let W:Fs (Fin k):=uF fun i=>a i=true;refine yp U W R.Adj t ?_;intro S h5 T h6 D;let f:V->Z:=fun v=>
  if h:∃ i,v∈C i then if h.choose∈S∪T then 1 else 0
  else 0
 have w:∀ i,∀ v∈C i,f v=if i∈S∪T then 1 else 0:=(by intro i v E;have F:∃ j,v∈C j:=⟨i,E⟩;have Q:F.choose=i:=(by by_contra x;exact (qP (b x)) F.choose_spec E);simp only[f,dif_pos F,Q]);have I:∀ v,0<=f v:=(by intro v;dsimp only[f];split_ifs <;> norm_num);have A:∀ u v,H.Adj u v->1<=f u+f v:=by
  intro u v h7;obtain ⟨i,j,h3,h4,z⟩:=q u v h7;rw[w i u h3,w j v h4];have x:=g i j z
  cases hi:a i <;> cases Q:a j
  {exact (x (hi.trans Q.symm)).elim};{have Y:=D i (jS ⟨pz _,hi⟩) j (jS ⟨pz _,Q⟩) z;rcases Y with O|h8;{have J:i∈S∪T:=jW _ O;simp only[J,↓reduceIte];split_ifs <;> linarith};{have K:j∈S∪T:=jG _ h8;simp only[K,↓reduceIte];split_ifs <;> linarith}};{have Y:=D j (jS ⟨pz _,Q⟩) i (jS ⟨pz _,hi⟩) z.symm;rcases Y with h9|P;{have K:j∈S∪T:=jW _ h9;simp only[K,↓reduceIte];split_ifs <;> linarith};{have J:i∈S∪T:=jG _ P;simp only[J,↓reduceIte];split_ifs <;> linarith}};{exact (x (hi.trans Q.symm)).elim}
 have y:Disjoint S T:=(by rw[zo];intro i O P;have J:=(kh (h5 O)).2;have K:=(kh (h6 P)).2;exact Bool.false_ne_true (J.symm.trans K));have B:∑ v:V,f v=(m:Z)*((#S:Z)+(#T:Z)):=by
  have L:∀ v:V,v∉(uB C)->f v=0:=(by intro v E;have x:¬∃ i,v∈C i:=(by rintro ⟨i,hi⟩;exact E (jC ⟨i,pz i,hi⟩));simp[f,x])
  calc
   ∑ v:V,f v=∑ v∈uB C,f v:=by
    symm
    refine zT (kW _) fun v _ E=>L v E
   _=∑ i:Fin k,∑ v∈C i,f v:=by rw[z4 (fun i _ j _ hij=>b hij)]
   _=∑ i:Fin k,(m:Z)*(if i∈S∪T then (1:Z) else 0):=by
    refine jj rfl fun i _=>?_
    rw[jj rfl (fun v E=>w i v E),jk,e i,kF]
   _=(m:Z)*(#(S∪T): Z):=by
    rw[<- jN,jn]
    congr 2
    congr 1
    ext i
    simp
   _=(m:Z)*((#S:Z)+(#T:Z)):=by rw[ze y,kJ]
 have h0:=yq G H d l p n f I A;rw[B] at h0;have X:=pR r;have N:(t:Z)<=(#S:Z)+(#T:Z):=(by have J:(1-o)*(Fc V:Z)<=2*(m:Z)*((#S:Z)+(#T:Z)):=(by linarith);have K:(1-o)*(Fc V:Z)/(2*(m:Z))<=(#S:Z)+(#T:Z):=(kG (by positivity)).mpr J;exact s.trans K);exact_mod_cast N
end
section DigraphBFS
variable {α:Type*}
def yt (D:α->α->Prop): List α->Prop | []=>True | [_]=>True | u::v::rest=>D u v/\yt D (v::rest)
lemma yu {D:α->α->Prop}{L:List α}{u v:α}(f:yt D L)(d:L.getLast?=some u)(e:D u v): yt D (L++[v]):=by
 induction L with
 | nil=>simp at d
 | cons a rest ih=> cases rest with | nil=> simp only[qX,ja] at d;subst d;exact ⟨e,trivial⟩ | cons b tail=> simp only[List.cons_append];refine ⟨f.1,ih f.2 ?_⟩;simpa using d
variable [Ft α] [De α]
def yv (D:α->α->Prop)(h:ℕ): Prop:=∀ S:Fs α,#S<=h->∀ x y:α,x∉S->y∉S->Relation.ReflTransGen (fun u v=>u∉S/\v∉S/\D u v) x y
def yw (D:α->α->Prop)[Dr D](x:α): ℕ->Fs α | 0=> {x} | k+1=>yw D x k∪uF fun v=>∃ u∈yw D x k,D u v
lemma yx {D:α->α->Prop}[Dr D]{x v:α}: v∈yw D x 0<->v=x:=by
 simp[yw]
lemma yy (D:α->α->Prop)[Dr D](x:α)(k:ℕ): yw D x k⊆yw D x (k+1):=jd
lemma yz (D:α->α->Prop)[Dr D](x:α)(k:ℕ): x∈yw D x k:=by
 induction k with | zero=>exact yx.mpr rfl | succ k ih=>exact yy D x k ih
lemma y3 {D:α->α->Prop}[Dr D]{x v:α}{k:ℕ}(b:v∈yw D x k): ∃ L:List α,L.head?=some x/\L.getLast?=some v/\L.length<=k+1/\yt D L:=by
 induction k generalizing v with
 | zero=> rw[yx] at b;subst b;exact ⟨[v],rfl,rfl,pP,trivial⟩
 | succ k ih=> simp only[yw,ps,pk,pz,p5] at b;rcases b with b|⟨u,i,h⟩;{obtain ⟨L,d,e,f,g⟩:=ih b;exact ⟨L,d,e,f.trans (kQ _),g⟩};{obtain ⟨L,d,e,f,g⟩:=ih i;refine ⟨L++[v],?_,?_,?_,yu g e h⟩;{cases L with | nil=>simp at d | cons a rest=>simpa using d};{simp};{simp only[z7,List.length_singleton];omega}}
lemma y4 {D:α->α->Prop}{L:List α}{x y:α}(d:L.head?=some x)(e:L.getLast?=some y)(f:yt D L): ∃ L':List α,L'.head?=some x/\L'.getLast?=some y/\L'.Nodup/\L'.length<=L.length/\yt D L':=by
 induction hlen:L.length using qS generalizing L with
 | _ n ih=>
  by_cases A:L.Nodup;{exact ⟨L,d,e,A,hlen.le,f⟩}
  {
   have K:∃ i j:ℕ,i< j/\j< L.length/\L[i]?=L[j]?:=(by rw[List.nodup_iff_injective_get] at A;have s:∃ i j:Fin L.length,L.get i=L.get j/\i≠j:=(by by_contra o;apply A;intro i j r;by_contra B;exact o ⟨i,j,r,B⟩);obtain ⟨i,j,r,B⟩:=s;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne B) with J|J;{exact ⟨i.1,j.1,J,j.2,by simpa using p4 some r⟩};{exact ⟨j.1,i.1,J,i.2,by simpa using p4 some r.symm⟩});obtain ⟨i,j,r,U,G⟩:=K;have V:i< L.length:=r.trans U;let m:=L.take i;let u:=L.drop j;let L':=m++u;have v:u≠[]:=(by intro h;have:=p4 List.length h;simp[u] at this;omega);have t:L'.length< L.length:=(by simp only[L',m,u,z7,List.length_take,List.length_drop];omega);have w:L'.head?=some x:=by
    cases i with
    | zero=> simp only[L',m,List.take_zero,List.nil_append,u];rw[List.head?_drop,<- G,<- List.head?_eq_getElem?];exact d
    | succ i'=> cases L with | nil=>simp at V | cons a rest=>simpa[L',m] using d
   have z:L'.getLast?=some y:=(by rw[qz _ v];rw[List.getLast?_drop,if_neg (by omega),e]);have p:∀ M:List α,yt D M<->∀ k (I:k+1< M.length),D (M[k]) (M[k+1]):=by
    intro M
    induction M with
    | nil=>simp[yt]
    | cons a rest ihM=>
     cases rest with
     | nil=>simp[yt]
     | cons b tail=> simp only[yt,ihM];constructor;{rintro ⟨T,H⟩ k I;cases k with | zero=>exact T | succ k'=>exact H k' (by simpa using I)};{intro o;refine ⟨o 0 (by simp),fun k I=>o (k+1) (by simpa using I)⟩}
   have l:∀ k (I:k+1< L.length),D (L[k]) (L[k+1]):=(p L).mp f;have N:yt D L':=by
    rw[p];intro k I;have g:m.length=i:=(by simp[m];omega);by_cases W:k+1< i
    {
     have C:L'[k]=L[k]:=by
      simp only[L',qL (by omega:k< m.length),m,
       jg]
     have E:L'[k+1]=L[k+1]:=by
      simp only[L',qL (by omega:k+1< m.length),m,
       jg]
     rw[C,E];exact l k (by omega)
    }
    {
     by_cases O:k+1=i
     {
      have C:L'[k]=L[k]:=by
       simp only[L',qL (by omega:k< m.length),m,
        jg]
      have E:L'[k+1]=L[j]:=by
       simp only[L',qE (by omega:m.length<=k+1),u,
        List.getElem_drop,g]
       have:j+(k+1-i)=j:=(by omega);simp[this]
      have P:L[j]=L[k+1]'(by omega):=(by have Q:L[i]?=some (L[k+1]'(by omega)):=(by simp[<- O]);have R:L[j]?=some (L[j]):=List.getElem?_eq_getElem U;rw[Q,R] at G;exact (Option.some.inj G).symm);rw[C,E,P];exact l k (by omega)
     }
     {
      have q:j+(k-i)+1< L.length:=(by simp only[L',m,u,z7,List.length_take,List.length_drop] at I;omega);have F:j+(k-i)< L.length:=(by omega);have C:L'[k]=L[j+(k-i)]:=by
       simp only[L',qE (by omega:m.length<=k),u,
        List.getElem_drop,g]
      have E:L'[k+1]=L[j+(k-i)+1]:=by
       simp only[L',qE (by omega:m.length<=k+1),u,
        List.getElem_drop,g]
       have:j+(k+1-i)=j+(k-i)+1:=(by omega);simp[this]
      rw[C,E];exact l (j+(k-i)) q
     }
    }
   obtain ⟨S,C,E,X,Y,h5⟩:=ih L'.length (hlen▸t) w z N rfl;exact ⟨S,C,E,X,Y.trans (hlen▸t.le),h5⟩
  }
theorem y5 {D:α->α->Prop}[Dr D]{h:ℕ}(e:yv D h){x y:α}(f:x≠y): ∃ L:List α,L.head?=some x/\L.getLast?=some y/\L.Nodup/\L.length<=Fc α / (h+1)+2/\yt D L:=by
 have r:∀ k:ℕ,y∉yw D x (k+1)->#(yw D x k)+(h+1)<=#(yw D x (k+1)):=by
  intro k W;let g:=yw D x (k+1)\yw D x k;have n:#(yw D x (k+1))=#(yw D x k)+#g:=(by have i:=yy D x k;rw[<- ze qJ,union_sdiff_of_subset i]);rw[n];suffices X:h< #g by omega
  by_contra I;push Not at I;have o:x∉g:=fun hx=>(kx hx).2 (yz D x k);have p:y∉g:=fun R=>W (kx R).1;have q:=e g I x y o p;have s:∀ z,Relation.ReflTransGen (fun u v=>u∉g/\v∉g/\D u v) x z->z∈yw D x k:=by
   intro z N
   induction N with
   | refl=>exact yz D x k
   | tail _ hstep' ihz=> rcases hstep' with ⟨_,Q,M⟩;have l:_∈yw D x (k+1):=jG _ (jS ⟨pz _,_,ihz,M⟩);by_contra m;exact Q (kf ⟨l,m⟩)
  exact W (yy D x k (s y q))
 set d:=Fc α / (h+1);have t:y∈yw D x (d+1):=by
  by_contra m;have w:∀ j ≤ d+1,1+j*(h+1) ≤ #(yw D x j):=by
   intro j hj
   induction j with
   | zero=>simp[yw]
   | succ j' ihj=> have A:y∉yw D x (j'+1):=(by intro O;have i:yw D x (j'+1)⊆yw D x (d+1):=(by have B:∀ a b,a<=b->yw D x a⊆yw D x b:=(by intro a b P;induction P with | refl=>exact pm | step _ ihs=>exact ihs.trans (yy D x _));exact B (j'+1) (d+1) hj);exact m (i O));have S:=ihj (by omega);have T:=r j' A;have:1+(j'+1)*(h+1)=1+j'*(h+1)+(h+1):=(by ring);omega
  have U:=w (d+1) pP;have H:#(yw D x (d+1))<=Fc α - 1:=(by have i:yw D x (d+1)⊆univ.erase y:=(by intro z N;refine kj ⟨?_,pz z⟩;rintro rfl;exact m N);have:=k8 i;rw[jb (pz y),qs] at this;exact this);have V:Fc α < (d+1)*(h+1):=(by have Y:=Nat.lt_div_mul_add (a:=Fc α) (kL h);have J:(d+1)*(h+1)=d*(h+1)+(h+1):=(by ring);have C:d=Fc α / h.succ:=rfl;have E:h+1=h.succ:=rfl;rw[J,C,E];omega);omega
 obtain ⟨L,F,G,K,hp⟩:=y3 t;obtain ⟨L',S,T,h3,h4,h5⟩:=y4 F G hp;exact ⟨L',S,T,h3,h4.trans K,h5⟩
end DigraphBFS
section
variable {V:Type*} [Ft V] [De V]
noncomputable def y6 (L k:ℕ): Z:=if k< L then (2:Z)^(-(k:ℤ))-(2:Z)^(-(L:ℤ)) else 0
lemma y7 (L k:ℕ): 0<=y6 L k:=by
 unfold y6;split_ifs with h;{have a:(-(L:ℤ))<=-(k:ℤ):=(by omega);have b:(2:Z)^(-(L:ℤ))<=(2:Z)^(-(k:ℤ)):=zpow_le_zpow_right₀ (by norm_num) a;linarith};{exact pP}
lemma y8 (L:ℕ): y6 L 0<=1:=by
 unfold y6;split_ifs;{have a:(0:Z)< (2:Z)^(-(L:ℤ)):=(by positivity);simp only[kb,neg_zero,zpow_zero];linarith};{norm_num}
lemma y9 {L k:ℕ}(a:k< L): (2:Z)^(-(L:ℤ))<=y6 L k:=by
 unfold y6;rw[if_pos a];have b:(-(L:ℤ))+1<=-(k:ℤ):=(by omega);have d:(2:Z)^(-(L:ℤ)+1)<=(2:Z)^(-(k:ℤ)):=zpow_le_zpow_right₀ (by norm_num) b;rw[zpow_add₀ (by norm_num:(2:Z)≠0),zpow_one] at d;linarith
lemma yA (L k:ℕ): y6 L k/2<=y6 L k-y6 L (k+1):=by
 unfold y6;by_cases e:k< L;{rw[if_pos e];have f:(2:Z)^(-(k:ℤ))=2*(2:Z)^(-((k+1:ℕ): ℤ)):=(by have d:(-(k:ℤ))=-((k+1:ℕ): ℤ)+1:=(by omega);rw[d,zpow_add₀ (by norm_num:(2:Z)≠0),zpow_one,pD]);by_cases a:k+1< L;{rw[if_pos a];have b:(0:Z)< (2:Z)^(-(L:ℤ)):=(by positivity);linarith};{rw[if_neg a];have g:k+1=L:=(by omega);subst g;have b:(0:Z)< (2:Z)^(-((k+1:ℕ): ℤ)):=(by positivity);linarith}};{rw[if_neg e,if_neg (by omega)];norm_num}
theorem yB {Ω ℐ:Type*}[De Ω][De ℐ](e:Fs Ω)(b:Fs ℐ)(a:Ω->ℐ->Prop)[∀ ω i,Decidable (a ω i)](d:Fs Ω->Ω->Prop)[∀ S ω,Decidable (d S ω)](g:∀ S ω,d S ω->ω∉S)(q L:ℕ){c:Z}(o:0< c)(r:c<=1){M:Z}(m:0< M)(s:(#e:Z)<=M)(l:∀ S:Fs Ω,S⊆e->#S< q->∀ i∈b,#(S.filter fun ω=>a ω i)< L->c*M<=(#(e.filter fun ω=>d S ω/\a ω i): Z))(p:(#b:Z)*(1-c/2)^q< (2:Z)^(-(L:ℤ))): ∃ seq:List Ω,seq.Nodup/\seq.length<=q/\(∀ ω∈seq,ω∈e)/\(∀ k (n:k< seq.length),d (seq.take k).tf (seq[k]))/\(∀ i∈b,L<=#(seq.tf.filter fun ω=>a ω i)):=by
 let w:Fs Ω->Z:=fun S=> ∑ i∈b,y6 L #(S.filter fun ω=>a ω i);have h0:∀ t ≤ q,∃ seq:List Ω,seq.Nodup/\seq.length ≤ t/\(∀ ω∈seq,ω∈e)/\(∀ k (n:k< seq.length),d (seq.take k).tf (seq[k]))/\w seq.tf<=(#b:Z)*(1-c/2)^t:=by
  intro t ht
  induction t with
  | zero=>
   refine ⟨[],jY,pP,by simp,by simp,?_⟩;simp only[qh,filter_empty,ph,pow_zero,mul_one,w]
   calc
    ∑ i∈b,y6 L 0<=∑ _i∈b,(1:Z):=zR fun _ _=>y8 L
    _=(#b:Z):=by simp
  | succ t iht=>
   obtain ⟨seq,U,V,I,E,hU⟩:=iht (by omega);set S:=seq.tf;have he:#S=seq.length:=qj U;have h2:S⊆e:=(by intro ω hj;exact I ω (qd hj));by_cases h5:w S=0;{refine ⟨seq,U,V.trans (kQ _),I,E,?_⟩;rw[h5];have h6:0<=1-c/2:=(by linarith);positivity}
   {
    have W:0< w S:=lt_of_le_of_ne (zS fun _ _=>y7 _ _) (Ne.symm h5);let v:=e.filter (d S);have C : c*M*w S<=∑ ω∈v,∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i):=by
     have h3 : ∑ ω∈v,∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i)=∑ i∈b,(#(e.filter fun ω=>d S ω/\a ω i): Z)*y6 L #(S.filter fun u=>a u i):=by
      calc
       ∑ ω∈v,∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i) =∑ ω∈v,∑ i∈b,if a ω i then y6 L #(S.filter fun u=>a u i) else 0:=by
        refine jj rfl fun ω _=>?_
        rw[zU]
       _=∑ i∈b,∑ ω∈v,if a ω i then y6 L #(S.filter fun u=>a u i) else 0:=jy
       _=∑ i∈b,(#(e.filter fun ω=>d S ω/\a ω i): Z)*y6 L #(S.filter fun u=>a u i):=by
        refine jj rfl fun i _=>?_
        rw[<- zU,jk,kF]
        congr 2
        congr 1
        ext ω
        simp[v,and_assoc]
     rw[h3];dsimp only[w];rw[jN];refine zR fun i hi=>?_;by_cases n:#(S.filter fun u=>a u i)< L;{exact qB (l S h2 (by omega) i hi n) (y7 _ _)};{have hf:y6 L #(S.filter fun u=>a u i)=0:=(by unfold y6;rw[if_neg n]);rw[hf,mul_zero,mul_zero]}
    have A:v.Nonempty:=(by by_contra h7;rw[q6 h7,Finset.sum_empty] at C;have hl:0< c*M*w S:=pH (pH o m) W;linarith);have D:(#v:Z)<=M:=(j4 (jZ _ _)).trans s;have X:(0:Z)< (#v:Z):=jo A.card_pos;have hg:∃ ω∈v,c*w S<=∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i):=by
     by_contra Y;push Not at Y;have h4:∑ ω∈v,∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i)< (#v:Z)*(c*w S):=by
      calc
       ∑ ω∈v,∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i) < ∑ hp∈v,(c*w S):=Finset.sum_lt_sum_of_nonempty A Y
       _=(#v:Z)*(c*w S):=by rw[jk,kF]
     have hm:(#v:Z)*(c*w S)<=c*M*w S:=(by have h1:(#v:Z)*c<=M*c:=qB D o.le;nlinarith);linarith
    obtain ⟨ω,B,hb⟩:=hg;have P:=(kh B).1;have F:d S ω:=(kh B).2;have G:ω∉S:=g S ω F;have J:ω∉seq:=fun h=>G (qc h);let z:=seq++[ω];have h8:z.Nodup:=(by rw[zY];refine ⟨U,zt ω,fun x hx y hy=>?_⟩;rw[List.mem_singleton.mp hy];rintro rfl;exact J hx);have H:z.tf=insert ω S:=(by ext x;simp[z,S]);have Q:w (insert ω S)<=(1-c/2)*w S:=(by have hh:w S-w (insert ω S)>=(1/2)*∑ i∈b.filter (fun i=>a ω i),y6 L #(S.filter fun u=>a u i):=(by dsimp only[w];rw[<- qZ,jN];rw[zU];refine zR fun i _=>?_;by_cases O:a ω i;{rw[if_pos O];have K:(insert ω S).filter (fun u=>a u i)=insert ω (S.filter fun u=>a u i):=(by ext x;simp only[pk,pl];constructor;{rintro ⟨rfl|hx,hc⟩;{exact pK rfl};{exact pL ⟨hx,hc⟩}};{rintro (rfl|⟨hx,hc⟩);{exact ⟨pK rfl,O⟩};{exact ⟨pL hx,hc⟩}});have h9:ω∉S.filter (fun u=>a u i):=fun h=> G (kh h).1;rw[K,zi h9];have hd:=yA L #(S.filter fun u=>a u i);linarith};{rw[if_neg O];have K:(insert ω S).filter (fun u=>a u i)=S.filter (fun u=>a u i):=(by ext x;simp only[pk,pl];constructor;{rintro ⟨rfl|hx,hc⟩;{exact (O hc).elim};{exact ⟨hx,hc⟩}};{rintro ⟨hx,hc⟩;exact ⟨pL hx,hc⟩});rw[K,sub_self]});linarith);refine ⟨z,h8,?_,?_,?_,?_⟩;{simp[z];omega};{intro x hx;simp only[z,j9,zB] at hx;rcases hx with hx|rfl;{exact I x hx};{exact P}};{intro k n;simp only[z,z7,List.length_singleton] at n;by_cases R:k< seq.length;{have N:z.take k=seq.take k:=(by rw[List.take_append_of_le_length R.le]);have T:z[k]=seq[k]:=(by exact qL R);rw[N,T];exact E k R};{have ha:k=seq.length:=(by omega);subst ha;have N:z.take seq.length=seq:=(by simp[z]);have T:z[seq.length]=ω:=(by simp[z]);rw[N,T];exact F}}
    {
     rw[H];have h6:0<=1-c/2:=(by linarith)
     calc
      w (insert ω S)<=(1-c/2)*w S:=Q
      _<=(1-c/2)*((#b:Z)*(1-c/2)^t):=qG hU h6
      _=(#b:Z)*(1-c/2)^(t+1):=by ring
    }
   }
 obtain ⟨seq,U,V,I,E,hU⟩:=h0 q pP;refine ⟨seq,U,V,I,E,?_⟩;intro i hi;by_contra h4;push Not at h4;have h1:(2:Z)^(-(L:ℤ))<=w seq.tf:=by
  calc
   (2:Z)^(-(L:ℤ))<=y6 L #(seq.tf.filter fun ω=>a ω i):=y9 h4
   _<=∑ j∈b,y6 L #(seq.tf.filter fun ω=>a ω j):=Finset.single_le_sum
     (f:=fun j=>y6 L #(seq.tf.filter fun ω=>a ω j))
     (fun j _=>y7 _ _) hi
 linarith
def yC (G:Sg V)[Dr G.Adj](l:Z): Prop:=∀ A B:Fs V,A.Nonempty->B.Nonempty->Disjoint A B->A∪B=univ->(∀ a∈A,(#(G.nb a∩B): Z)<=l)->(∀ b∈B,(#(G.nb b∩A): Z)<=l)->False
def yD (G:Sg V)[Dr G.Adj](l:Z): Prop:=∀ A U B:Fs V,A.Nonempty->B.Nonempty->Disjoint A U->Disjoint A B->Disjoint U B->A∪U∪B=univ->(#U:Z)<=l->(∀ a∈A,(#(G.nb a∩B): Z)<=l)->(∀ b∈B,(#(G.nb b∩A): Z)<=l)->False
lemma yD.mono {G:Sg V}[Dr G.Adj]{l₁ l₂:Z}(h:yD G l₂)(hle:l₁<=l₂): yD G l₁:=fun A U B hA hB hAU hAB hUB hcov hU hABd hBAd=> h A U B hA hB hAU hAB hUB hcov (hU.trans hle) (fun a ha=>(hABd a ha).trans hle) (fun b hb=>(hBAd b hb).trans hle)
lemma yC.mono {G:Sg V}[Dr G.Adj]{l₁ l₂:Z}(h:yC G l₂)(hle:l₁<=l₂): yC G l₁:=fun A B hA hB hAB hcov hABd hBAd=> h A B hA hB hAB hcov (fun a ha=>(hABd a ha).trans hle) (fun b hb=>(hBAd b hb).trans hle)
lemma yD.isRobust {G:Sg V}[Dr G.Adj]{l:Z}(h:yD G l)(hl:0<=l): yC G l:=fun A B hA hB hAB hcov hABd hBAd=> h A ∅ B hA hB (disjoint_empty_right A) hAB (z3 B) (by simpa using hcov) (by simpa using hl) hABd hBAd
lemma yD.lt_degree {G:Sg V}[Dr G.Adj]{l:Z}(h:yD G l)(e:0<=l)(d:l+1< (Fc V:Z))(v:V): l< (G.degree v:Z):=by
 by_contra q;push Not at q;let A:Fs V:={v};let U:Fs V:=G.nb v;let B:Fs V:=univ\(A∪U);have m:Disjoint A U:=(by rw[Finset.disjoint_singleton_left,qb];exact G.loopless.irrefl v);have r:Disjoint A B:=(by rw[zo];intro x j k;exact (kx k).2 (jW _ j));have i:Disjoint U B:=(by rw[zo];intro x t k;exact (kx k).2 (jG _ t));have n:A∪U∪B=univ:=union_sdiff_of_subset (kW _);have g:(#U:Z)<=l:=(by rwa[qa]);have o:B.Nonempty:=(by rw[<- py];have u:#(A∪U)=1+#U:=(by rw[ze m,jU]);have D:#B=Fc V-#(A∪U):=(by rw[zw (kW _),qs]);have w:(#(A∪U): Z)< (Fc V:Z):=(by rw[u,kJ,kK];linarith);have E:#(A∪U)< Fc V:=Nat.cast_lt.mp w;omega);refine h A U B (singleton_nonempty v) o m r i n g ?_ ?_;{intro a y;rw[jt y];have f:G.nb v∩B=∅:=disjoint_iff_inter_eq_empty.mp i;rw[f,ph,kb];exact e};{intro b z;have f:G.nb b∩A=∅:=(by rw[qD];intro x C;rcases ky C with ⟨p,j⟩;rw[jt j] at p;have s:b∈U:=(qb G v b).mpr ((qb G b v).mp p).symm;exact qP i s z);rw[f,ph,kb];exact e}
lemma yC.lt_degree {G:Sg V}[Dr G.Adj]{l:Z}(h:yC G l)(d:1< Fc V)(v:V): l< (G.degree v:Z):=by
 by_contra k;push Not at k;let A:Fs V:={v};let B:Fs V:=univ.erase v;have g:B.Nonempty:=(by rw[<- py,jb (pz v),qs];omega);have m:Disjoint A B:=(by simp[A,B]);have i:A∪B=univ:=(by ext x;simp only[A,B,ps,km,pu,pz,p6,p8];tauto);by_cases n:(1:Z)<=l;{refine h A B (singleton_nonempty v) g m i ?_ ?_;{intro a r;rw[jt r];have e:G.nb v∩B⊆G.nb v:=jc;exact (j4 (k8 e)).trans (by simpa[qa])};{intro b _;have e:G.nb b∩A⊆A:=zI;exact (j4 (k8 e)).trans (by simpa[A])}};{push Not at n;have j:G.degree v=0:=(by have q:(G.degree v:Z)< (1:ℕ):=(by simpa using k.trans_lt n);have t:G.degree v< 1:=Nat.cast_lt.mp q;omega);have o:0<=l:=(by have y:(0:Z)<=G.degree v:=j3 _;linarith);refine h A B (singleton_nonempty v) g m i ?_ ?_;{intro a r;rw[jt r];have f:G.nb v=∅:=(by rw[<- kM,qa,j]);simp[f,o]};{intro b _;have f:G.nb b∩A=∅:=(by rw[qD];intro x w;rcases ky w with ⟨p,s⟩;rw[jt s] at p;have:b∈G.nb v:=(qb G v b).mpr ((qb G b v).mp p).symm;have u:0< G.degree v:=(by rw[<- qa];exact k5 ⟨b,this⟩);omega);simp[f,o]}}
def yE (G:Sg V)[Dr G.Adj](l:Z)(u v:V): Prop:=∀ A B:Fs V,Disjoint A B->A∪B=univ->(∀ a∈A,(#(G.nb a∩B): Z)<=l)->(∀ b∈B,(#(G.nb b∩A): Z)<=l)->(u∈A<->v∈A)
lemma yF (G:Sg V)[Dr G.Adj](l:Z)(u:V): yE G l u u:=fun _ _ _ _ _ _=>pJ
lemma yG {G:Sg V}[Dr G.Adj]{l:Z}{u v:V}(h:yE G l u v): yE G l v u:=fun A B hAB hcov h1 h2=>(h A B hAB hcov h1 h2).symm
lemma yH {G:Sg V}[Dr G.Adj]{l:Z}{u v w:V}(h1:yE G l u v)(h2:yE G l v w): yE G l u w:=fun A B hAB hcov ha hb=>(h1 A B hAB hcov ha hb).trans (h2 A B hAB hcov ha hb)
lemma yI {G:Sg V}[Dr G.Adj]{l₁ l₂:Z}(hle:l₁<=l₂){u v:V}(h:yE G l₂ u v): yE G l₁ u v:=fun A B hAB hcov ha hb=> h A B hAB hcov (fun a h'=>(ha a h').trans hle) (fun b h'=>(hb b h').trans hle)
lemma yJ {G:Sg V}[Dr G.Adj]{l:Z}{d:pn V}(e:d∈ya G)(u v:V): yE G l (d u) (d v)<->yE G l u v:=by
 have j:∀ (f:pn V),f∈ya G->∀ x y,yE G l x y->yE G l (f x) (f y):=(by intro f F x y H A B I s S T;let i:pn V:=f⁻¹;let k:=A.image i;let q:=B.image i;have n:Disjoint k q:=(by rw[zo];intro z J K;rcases kz J with ⟨a,t,rfl⟩;rcases kz K with ⟨b,L,p⟩;have C:a=b:=i.injective p.symm;exact qP I t (C▸L));have o:k∪q=univ:=(by ext z;simp only[k,q,i,ps,pt,pz,p8];have Q:f z∈A∪B:=(by rw[s];exact pz _);rcases k3 Q with h|h;{exact pK ⟨f z,h,f.symm_apply_apply z⟩};{exact pL ⟨f z,h,f.symm_apply_apply z⟩});have g:i∈ya G:=yf F;have D:∀ a∈k,(#(G.nb a∩q): Z)<=l:=(by intro a t;rcases kz t with ⟨O,M,rfl⟩;rw[yn g O B];exact S O M);have E:∀ b∈q,(#(G.nb b∩k): Z)<=l:=(by intro b L;rcases kz L with ⟨P,N,rfl⟩;rw[yn g P A];exact T P N);have r:=H k q n o D E;have m:∀ w:V,w∈k<->f w∈A:=(by intro w;simp only[k,i,pt];constructor;{rintro ⟨a,t,p⟩;have:f w=a:=(by rw[<- p];exact f.apply_symm_apply a);rwa[this]};{intro h;exact ⟨f w,h,f.symm_apply_apply w⟩});rwa[m x,m y] at r);constructor;{intro h;have R:=j d⁻¹ (yf e) (d u) (d v) h;simpa using R};{exact j d e u v}
lemma yK {G:Sg V}[Dr G.Adj]{l:Z}{u v:V}(a:2*l< (#(G.nb u∩G.nb v): Z)): yE G l u v:=by
 intro A B p d I J;by_contra j;have k:(u∈A/\v∈B)\/(v∈A/\u∈B):=(by have F:u∈A\/u∈B:=k3 (d.symm▸pz u);have H:v∈A\/v∈B:=k3 (d.symm▸pz v);rcases F with e|f <;> rcases H with g|i;{exact (j ⟨fun _=>g,fun _=>e⟩).elim};{exact pK ⟨e,i⟩};{exact pL ⟨g,f⟩};{have m:=qK p f;have n:=qK p i;exact (j ⟨fun h=>(m h).elim,fun h=>(n h).elim⟩).elim});have b:∀ x y,x∈A->y∈B->(#(G.nb x∩G.nb y): Z)<=2*l:=(by intro x y r s;have o:G.nb x∩G.nb y⊆(G.nb x∩B)∪(G.nb y∩A):=(by intro w K;rcases ky K with ⟨t,z⟩;rcases k3 (d.symm▸pz w) with C|D;{exact jG _ (kg ⟨z,C⟩)};{exact jW _ (kg ⟨t,D⟩)});have q:#(G.nb x∩G.nb y)<=#(G.nb x∩B)+#(G.nb y∩A):=(k8 o).trans (kl _ _);have E:(#(G.nb x∩G.nb y): Z)<=(#(G.nb x∩B): Z)+(#(G.nb y∩A): Z):=(by exact_mod_cast q);linarith [I x r,J y s]);rcases k with ⟨e,i⟩|⟨g,f⟩;{linarith [b u v e i]};{rw[inter_comm] at a;linarith [b v u g f]}
noncomputable def yL (G:Sg V)[Dr G.Adj](l:Z)(u:V): Fs V:=by
 classical
 exact uF (yE G l u)
lemma yM {G:Sg V}[Dr G.Adj]{l:Z}{u v:V}: v∈yL G l u<->yE G l u v:=by
 classical
 simp[yL]
lemma yN (G:Sg V)[Dr G.Adj](l:Z)(u:V): u∈yL G l u:=yM.mpr (yF G l u)
lemma yO {G:Sg V}[Dr G.Adj]{l:Z}{u v:V}(a:v∈yL G l u): yL G l v=yL G l u:=by
 ext w;simp only[yM];exact ⟨fun h=>yH (yM.mp a) h,fun h=>yH (yG (yM.mp a)) h⟩
lemma yP (G:Sg V)[Dr G.Adj](l:Z)(u v:V): yL G l u=yL G l v\/Disjoint (yL G l u) (yL G l v):=by
 by_cases h:v∈yL G l u;{exact pK (yO h).symm};{right;rw[zo];intro w a b;exact h (yM.mpr (yH (yM.mp a) (yG (yM.mp b))))}
lemma yQ {G:Sg V}[Dr G.Adj]{l:Z}{u v:V}(a:l< (#(G.nb v∩yL G l u): Z)): v∈yL G l u:=by
 by_contra d;rw[yM] at d;unfold yE at d;push Not at d;obtain ⟨A,B,h,b,q,r,n⟩:=d;have f:(u∈A/\v∈B)\/(v∈A/\u∈B):=(by rcases n with ⟨i,o⟩|⟨p,j⟩;{exact pK ⟨i,(k3 (b.symm▸pz v)).resolve_left o⟩};{exact pL ⟨j,(k3 (b.symm▸pz u)).resolve_left p⟩});rcases f with ⟨i,s⟩|⟨j,t⟩;{have e:yL G l u⊆A:=fun w hw=>((yM.mp hw) A B h b q r).mp i;have g:#(G.nb v∩yL G l u)<=#(G.nb v∩A):=k8 (qV e);have k:(#(G.nb v∩yL G l u): Z)<=(#(G.nb v∩A): Z):=(by exact_mod_cast g);linarith [r v s]};{have e:yL G l u⊆B:=(by intro w hw;have m:w∉A:=fun x=> qK h t (((yM.mp hw) A B h b q r).mpr x);exact (k3 (b.symm▸pz w)).resolve_left m);have g:#(G.nb v∩yL G l u)<=#(G.nb v∩B):=k8 (qV e);have k:(#(G.nb v∩yL G l u): Z)<=(#(G.nb v∩B): Z):=(by exact_mod_cast g);linarith [q v j]}
lemma yR {G:Sg V}[Dr G.Adj](l:Z){a:pn V}(b:a∈ya G)(u:V): (yL G l u).image a=yL G l (a u):=by
 ext w;simp only[pt,yM];constructor;{rintro ⟨x,d,rfl⟩;exact (yJ b u x).mpr d};{intro e;refine ⟨a⁻¹ w,?_,a.apply_symm_apply w⟩;have h:=(yJ b u (a⁻¹ w)).mp (by simpa using e);exact h}
lemma yS {G:Sg V}[Dr G.Adj](l:Z)(u:V): yC G l<->yL G l u=univ:=by
 constructor;{intro n;ext v;simp only[yM,pz,p8];intro A B h d q r;by_contra e;have k:A.Nonempty:=(by by_contra i;rw[q6 i] at e;simp at e);have m:B.Nonempty:=(by by_contra j;have g:A=univ:=(by rw[q6 j,pf] at d;exact d);rw[g] at e;simp at e);exact n A B k m h d q r};{intro f A B q r h d s t;obtain ⟨a,w⟩:=q;obtain ⟨b,x⟩:=r;have o:yE G l a b:=yH (yG (yM.mp (f.symm▸pz a))) (yM.mp (f.symm▸pz b));have p:=(o A B h d s t).mp w;exact qP h p x}
lemma yT (G:Sg V)[Dr G.Adj]: ∑ x:V,∑ y:V,#(G.nb x∩G.nb y)=∑ z:V,(G.degree z)^2:=by
 have d:∀ x y:V,#(G.nb x∩G.nb y)=∑ z:V,if G.Adj z x/\G.Adj z y then 1 else 0:=(by intro x y;rw[jn,kO];congr 1;ext z;simp[qb,pF]);simp_rw [d]
 calc
  ∑ x:V,∑ y:V,∑ z:V,(if G.Adj z x/\G.Adj z y then 1 else 0) =∑ z:V,∑ x:V,∑ y:V,(if G.Adj z x/\G.Adj z y then 1 else 0):=by
   trans (∑ x:V,∑ z:V,∑ y:V,(if G.Adj z x/\G.Adj z y then 1 else 0))
   {exact jj rfl fun x _=>jy}
   {exact jy}
  _=∑ z:V,(G.degree z)^2:=by
   refine jj rfl fun z _=>?_
   have b:∑ x:V,∑ y:V,(if G.Adj z x/\G.Adj z y then 1 else 0)=(∑ x:V,if G.Adj z x then 1 else 0)*(∑ y:V,if G.Adj z y then 1 else 0):=by
    rw[jO]
    refine jj rfl fun x _=>?_
    rw[jN]
    refine jj rfl fun y _=>?_
    split_ifs <;> simp_all
   have a:(∑ x:V,if G.Adj z x then 1 else 0)=G.degree z:=by
    rw[jn,kO,<- qa]
    congr 1;ext w;simp[qb]
   rw[b,sq,a]
lemma yU {G:Sg V}[Dr G.Adj](b:zN G){a:Z}(e:0< a)(f:10/a^2<=(Fc V:Z))(d:a*(Fc V:Z)<=(G.minDegree:Z))(u:V): a^2*(Fc V:Z)/2<=(#(yL G (a^2*(Fc V:Z)/5) u): Z):=by
 set n:Z:=(Fc V:Z);have i:0< n:=jX (by positivity) f;set l:Z:=a^2*n/5;set k:Z:=a^2*n/2;have B:2*l< k:=(by dsimp only[l,k];have:0< a^2*n:=(by positivity);linarith);let g:V->Fs V:=fun x=> uF fun y=>k<=(#(G.nb x∩G.nb y): Z);have j:∀ x:V,#(g x)=#(g u):=(by intro x;obtain ⟨r,t,A⟩:=yg b u x;have D:g x=(g u).image r:=(by ext y;simp only[g,pk,pz,p5,pt];constructor;{intro H;refine ⟨r⁻¹ y,?_,r.apply_symm_apply y⟩;have C:#(G.nb u∩G.nb (r⁻¹ y))=#(G.nb x∩G.nb y):=(by rw[<- A,<- yn t u (G.nb (r⁻¹ y)),<- yh t,show r (r⁻¹ y)=y from r.apply_symm_apply y]);rwa[C]};{rintro ⟨w,Q,rfl⟩;have C:#(G.nb x∩G.nb (r w))=#(G.nb u∩G.nb w):=(by rw[<- A,yh t w,yn t u (G.nb w)]);rwa[C]});rw[D,qU _ r.injective]);have h:=yT G;have o:(∑ x:V,∑ y:V,(#(G.nb x∩G.nb y): Z))=n*(G.minDegree:Z)^2:=(by have p:∀ z:V,G.degree z=G.minDegree:=yl b;have I:∑ z:V,(G.degree z)^2=Fc V*(G.minDegree)^2:=(by simp[p]);rw[I] at h;have J:((∑ x:V,∑ y:V,#(G.nb x∩G.nb y): ℕ): Z)=((Fc V*G.minDegree^2:ℕ): Z):=(by exact_mod_cast h);push_cast at J;exact J);have m:(∑ x:V,∑ y:V,(#(G.nb x∩G.nb y): Z))<=n*((#(g u): Z)*n+n*k):=by
  have E:∀ x:V,(∑ y:V,(#(G.nb x∩G.nb y): Z))<=(#(g x): Z)*n+n*k:=by
   intro x;have s:∑ y:V,(#(G.nb x∩G.nb y): Z)=(∑ y∈g x,(#(G.nb x∩G.nb y): Z))+(∑ y∈univ\g x,(#(G.nb x∩G.nb y): Z)):=(by rw[<- jl qJ,union_sdiff_of_subset (kW _)]);rw[s];have N:∑ y∈g x,(#(G.nb x∩G.nb y): Z)<=(#(g x): Z)*n:=by
    calc
     ∑ y∈g x,(#(G.nb x∩G.nb y): Z) <=∑ O∈g x,n:=zR fun y _=>j4 (qt _)
     _=(#(g x): Z)*n:=by rw[jk,kF]
   have I:∑ y∈univ\g x,(#(G.nb x∩G.nb y): Z)<=n*k:=by
    calc
     ∑ y∈univ\g x,(#(G.nb x∩G.nb y): Z) <=∑ O∈univ\g x,k:=by
       refine zR fun y H=>?_
       have v:y∉g x:=(kx H).2
       simp only[g,pk,pz,p5,not_le] at v
       exact v.le
     _=(#(univ\g x): Z)*k:=by rw[jk,kF]
     _<=n*k:=by
       have K:(#(univ\g x): Z)<=n:=j4 (qt _)
       have L:0<=k:=by positivity
       exact qB K L
   linarith
  calc
   ∑ x:V,∑ y:V,(#(G.nb x∩G.nb y): Z) <=∑ x:V,((#(g x): Z)*n+n*k):=zR fun x _=>E x
   _=∑ R:V,((#(g u): Z)*n+n*k):=by
      refine jj rfl fun x _=>?_
      rw[j x]
   _=n*((#(g u): Z)*n+n*k):=by rw[jk,qs,kF]
 have q:a^2*n/2<=(#(g u): Z):=by
  have M:a^2*n^2<=(G.minDegree:Z)^2:=(by have P:0<=a*n:=(by positivity);nlinarith);have N:n*(a^2*n^2)<=n*((#(g u): Z)*n+n*k):=by
   calc
    n*(a^2*n^2)<=n*(G.minDegree:Z)^2:=qG M i.le
    _<=n*((#(g u): Z)*n+n*k):=o▸m
  have I:a^2*n^2<=(#(g u): Z)*n+n*k:=zh N i;have J:n*(a^2*n/2)<=n*(#(g u): Z):=(by dsimp only[k] at I;nlinarith);exact zh J i
 have F:g u⊆yL G l u:=(by intro y H;simp only[g,pk,pz,p5] at H;rw[yM];exact yK (B.trans_le H));exact q.trans (j4 (k8 F))
def yV (G:Sg V)[Dr G.Adj](W:Fs V): Prop:=W.Nonempty/\∀ σ∈ya G,W.image σ=W\/Disjoint (W.image σ) W
lemma yW (G:Sg V)[Dr G.Adj][Nonempty V]: yV G univ:=by
 refine ⟨univ_nonempty,fun σ _=>pK ?_⟩;ext x;simp only[pt,pz,p5,p8];exact ⟨σ⁻¹ x,σ.apply_symm_apply x⟩
lemma yV.induce_isVertexTransitive {G:Sg V}[Dr G.Adj](d:zN G){W:Fs V}(e:yV G W): zN (G.induce (W:Set V)):=by
 intro ⟨u,p⟩ ⟨v,q⟩;obtain ⟨h,l,i⟩:=yg d u v;have g:W.image h=W:=(by rcases e.2 h l with o|j;{exact o};{exfalso;have m:v∈W.image h:=ki ⟨u,p,i⟩;exact qP j m q});have k:∀ x:V,x∈W->h x∈W:=fun x hx=>g▸ki ⟨x,hx,rfl⟩;have f:∀ x:V,x∈W->h⁻¹ x∈W:=(by intro x hx;have n:x∈W.image h:=g.symm▸hx;rcases kz n with ⟨y,r,rfl⟩;simpa using r)
 refine ⟨{
  toFun:=fun x=>⟨h x.1,k x.1 x.2⟩
  invFun:=fun x=>⟨h⁻¹ x.1,f x.1 x.2⟩
  left_inv:=fun x=>kS (h.symm_apply_apply x.1)
  right_inv:=fun x=>kS (h.apply_symm_apply x.1)
  map_rel_iff':=fun {a b}=>yb.mp l a.1 b.1
 },kS i⟩
lemma yV.translates_partition {G:Sg V} [Dr G.Adj]
  (b:zN G) {W:Fs V} (d:yV G W):
  let parts:=(ya G).image fun (a:pn V)=>W.image a
  (∀ P∈parts,#P=#W)/\
  (∀ P∈parts,∀ Q∈parts,P=Q\/Disjoint P Q)/\
  parts.biUnion id=univ/\
  #parts*#W=Fc V/\
  (∀ P∈parts,∀ a∈ya G,P.image a∈parts):=by
 intro parts;have e:∀ P∈parts,#P=#W:=(by intro P l;rcases kz l with ⟨a,_,rfl⟩;exact qU _ a.injective);have f:∀ P∈parts,∀ Q∈parts,P=Q\/Disjoint P Q:=(by intro P l Q u;rcases kz l with ⟨a,g,rfl⟩;rcases kz u with ⟨i,m,rfl⟩;rcases d.2 (i⁻¹*a) (ye (yf m) g) with n|F;{left;ext x;have k:x∈W.image a<->i⁻¹ x∈W.image (i⁻¹*a):=(by simp only[pt,zP,z1];constructor;{rintro ⟨w,r,rfl⟩;exact ⟨w,r,rfl⟩};{rintro ⟨w,r,h⟩;exact ⟨w,r,i⁻¹.injective h⟩});rw[k,n];simp only[pt];constructor;{intro h;exact ⟨i⁻¹ x,h,i.apply_symm_apply x⟩};{rintro ⟨w,r,rfl⟩;simpa using r}};{right;rw[zo];intro x v y;rcases kz v with ⟨A,B,rfl⟩;rcases kz y with ⟨H,C,n⟩;have k:i⁻¹ (a A)∈W.image (i⁻¹*a):=ki ⟨A,B,rfl⟩;have E:i⁻¹ (a A)∈W:=(by rw[<- n];simpa using C);exact qP F k E});have j:parts.biUnion id=univ:=(by ext x;simp only[pa,id_eq,pz,p8];obtain ⟨D,t⟩:=d.1;obtain ⟨a,g,q⟩:=yg b D x;exact ⟨W.image a,ki ⟨a,g,rfl⟩,ki ⟨D,t,q⟩⟩);have o:#parts*#W=Fc V:=(by have s:(parts:Set (Fs V)).PairwiseDisjoint id:=(by intro P l Q u z;exact (f P l Q u).resolve_left z);have k:=k9 s;rw[j,qs] at k;simp only[id_eq] at k;rw[k,jj rfl e,jk,pb]);have p:∀ P∈parts,∀ a∈ya G,P.image a∈parts:=(by intro P l a g;rcases kz l with ⟨i,m,rfl⟩;rw[Finset.image_image];refine ki ⟨a*i,ye g m,?_⟩;rfl);exact ⟨e,f,j,o,p⟩
lemma yX {G:Sg V}[Dr G.Adj](e:zN G){W:Fs V}(i:yV G W){d:Z}(k:0< d)(j:10/d^2<=(#W:Z))(f:d*(#W:Z)<=((G.induce (W:Set V)).minDegree:Z))(g:¬ yC (G.induce (W:Set V)) (d^4*(#W:Z)/40)): ∃ W':Fs V,W'⊆W/\yV G W'/\2*#W'<=#W/\(#W:Z)<=(2/d^2)*(#W':Z)/\(4*d/3)*(#W':Z)<=((G.induce (W':Set V)).minDegree:Z):=by
 let n:=G.induce (W:Set V);have q:zN n:=i.induce_isVertexTransitive e;have o:Fc (W:Set V)=#W:=qn W;have ha:d<=1:=(by have h1:(n.minDegree:Z)<=(#W:Z):=(by have:Nonempty (W:Set V):=⟨⟨i.1.choose,i.1.choose_spec⟩⟩;have hz:=n.minDegree_le_degree ⟨i.1.choose,i.1.choose_spec⟩;have hb:n.degree ⟨i.1.choose,i.1.choose_spec⟩<=Fc (W:Set V):=(by rw[<- qa];exact qt _);rw[o] at hb;exact_mod_cast hz.trans hb);have B:(0:Z)< (#W:Z):=jX (by positivity) j;nlinarith);set l:Z:=d^4*(#W:Z)/40;set H:Z:=d^2*(#W:Z)/5;have hg:l<=H:=(by dsimp only[l,H];have B:(0:Z)<=(#W:Z):=j3 _;have hp:d^2<=1:=(by nlinarith);have hS:d^4<=d^2:=(by nlinarith [pv d]);nlinarith);obtain ⟨u0,hH⟩:=i.1;let u:{x // x∈W}:=⟨u0,hH⟩;let L:Fs {x // x∈W}:=yL n l u;let W':Fs V:=L.image pe;have p:W'⊆W:=fun x hx=>by
  rcases kz hx with ⟨y,_,rfl⟩;exact y.2
 have w:#W'=#L:=qU _ zk;have A:yV n L:=(by refine ⟨⟨u,yN n l u⟩,fun X hτ=>?_⟩;rw[yR l hτ u];exact (yP n l (X u) u));have t:yV G W':=by
  refine ⟨⟨u0,ki ⟨u,yN n l u,rfl⟩⟩,fun σ hσ=>?_⟩;rcases i.2 σ hσ with U|h9
  {
   have hc:∀ x:V,x∈W->σ x∈W:=fun x hx=>U▸ki ⟨x,hx,rfl⟩;have F:∀ x:V,x∈W->σ⁻¹ x∈W:=(by intro x hx;rcases kz (U.symm▸hx) with ⟨y,Y,rfl⟩;simpa using Y)
   let X:pn {x // x∈W}:={
    toFun:=fun x=>⟨σ x.1,hc x.1 x.2⟩
    invFun:=fun x=>⟨σ⁻¹ x.1,F x.1 x.2⟩
    left_inv:=fun x=>kS (σ.symm_apply_apply x.1)
    right_inv:=fun x=>kS (σ.apply_symm_apply x.1)
   }
   have hτ:X∈ya n:=(by rw[yb];intro a b;exact yb.mp hσ a.1 b.1);have I:W'.image σ=(L.image X).image pe:=(by ext x;simp only[W',pt,X];constructor;{rintro ⟨_,⟨y,Y,rfl⟩,rfl⟩;exact ⟨⟨σ y.1,hc y.1 y.2⟩,⟨y,Y,rfl⟩,rfl⟩};{rintro ⟨_,⟨y,Y,rfl⟩,rfl⟩;exact ⟨y.1,⟨y,Y,rfl⟩,rfl⟩});rw[I];rcases A.2 X hτ with T|hd;{exact pK (p4 (fun S=>S.image pe) T)};{right;rw[zo];intro x hI hJ;rcases kz hI with ⟨y1,hL,rfl⟩;rcases kz hJ with ⟨y2,hM,T⟩;have Y:y1=y2:=kS T.symm;exact qP hd hL (Y▸hM)}
  }
  {right;exact ke (zL p) p h9}
 obtain ⟨hw,h8,hk,hl,_⟩:=A.translates_partition q;set m:=(ya n).image fun (X:pn (W:Set V))=>L.image X;set r:=#m;have s:r*#L=#W:=(by rw[<- o];exact hl);have h0:2<=r:=(by by_contra hV;have hA:r=1:=(by have hB:0< r:=(by rw[py];exact ⟨L.image (1:pn (W:Set V)),ki ⟨1,yc n,rfl⟩⟩);omega);have h2:#L=#W:=(by rw[<- s,hA,one_mul]);have h3:L=univ:=eq_univ_of_card L (h2.trans o.symm);exact g ((yS l u).mpr h3));have C:yL n H u⊆L:=(by intro v hv;rw[yM] at hv ⊢;exact yI hg hv);have hh:d^2*(#W:Z)/2<=(#L:Z):=(by have h:=yU q k (o.symm▸j) (o.symm▸f) u;rw[o] at h;exact h.trans (j4 (k8 C)));have J:(r:Z)<=2/d^2:=(by have B:(0:Z)< (#W:Z):=jX (by positivity) j;have hC:(0:Z)< (#L:Z):=jX (by positivity) hh;have E:(r:Z)*(#L:Z)=(#W:Z):=(by exact_mod_cast s);rw[pd (kp k)];nlinarith);have K:2*#W'<=#W:=(by rw[w,<- s];exact zs #L h0);have hq:(#W:Z)<=(2/d^2)*(#W':Z):=(by rw[w];have E:(r:Z)*(#L:Z)=(#W:Z):=(by exact_mod_cast s);rw[<- E];exact qB J (j3 _));have D:zN (G.induce (W':Set V)):=t.induce_isVertexTransitive e;have M:(4*d/3)*(#W':Z)<=((G.induce (W':Set V)).minDegree:Z):=by
  let u':{x // x∈W'}:=⟨u0,ki ⟨u,yN n l u,rfl⟩⟩;rw[<- yl D u'];have N:(G.induce (W':Set V)).degree u'=#(n.nb u∩L):=(by rw[<- qa];refine jz (fun x _=>⟨x.1,p x.2⟩) ?_ ?_ ?_;{intro x hx;rw[qb] at hx;refine kg ⟨(qb n u _).mpr hx,?_⟩;rcases kz x.2 with ⟨y,Y,hN⟩;have:(⟨x.1,p x.2⟩:{z // z∈W})=y:=kS hN.symm;rwa[this]};{intro x1 _ x2 _ T;exact kS (p4 (fun y:(W:Set V)=>y.1) T)};{intro y Y;rcases ky Y with ⟨hm,hO⟩;have hr:y.1∈W':=ki ⟨y,hO,rfl⟩;refine ⟨⟨y.1,hr⟩,(qb _ u' _).mpr ((qb n u y).mp hm),kS rfl⟩});rw[N];have O:L∈m:=(by refine ki ⟨(1:pn (W:Set V)),yc n,?_⟩;simp);have h4:∀ P∈m.erase L,(#(n.nb u∩P): Z)<=l:=(by intro P hP;have R:P∈m:=ju hP;have he:P≠L:=jI hP;rcases kz R with ⟨X,hτ,rfl⟩;rw[yR l hτ u] at he ⊢;by_contra hs;push Not at hs;have hE:u∈yL n l (X u):=yQ hs;exact he (yO hE).symm);have h5:n.degree u=#(n.nb u∩L)+∑ P∈m.erase L,#(n.nb u∩P):=(by have hF:(m:Set (Fs (W:Set V))).PairwiseDisjoint (fun P=>n.nb u∩P):=(by intro P hP Q hQ hK;exact ke zI zI ((h8 P hP Q hQ).resolve_left hK));have h6:m.biUnion (fun P=>n.nb u∩P)=n.nb u:=(by ext x;simp only[pa,pr];constructor;{rintro ⟨_,_,hx,_⟩;exact hx};{intro hx;have ht:x∈m.biUnion id:=(by rw[hk];exact pz x);rcases jT ht with ⟨P,hP,hR⟩;exact ⟨P,hP,hx,hR⟩});rw[<- qa,zp m (fun P=>#(n.nb u∩P)) O,<- k9 hF,h6]);have hn:(∑ P∈m.erase L,(#(n.nb u∩P): Z))<=((r-1:ℕ): Z)*l:=by
   calc
    ∑ P∈m.erase L,(#(n.nb u∩P): Z) <=∑ _P∈m.erase L,l:=zR h4
    _=(#(m.erase L): Z)*l:=by rw[jk,kF]
    _=((r-1:ℕ): Z)*l:=by rw[jb O]
  have hi:d*(#W:Z)<=(n.degree u:Z):=(by rw[yl q u];exact f);have hu:(n.degree u:Z)=(#(n.nb u∩L): Z)+∑ P∈m.erase L,(#(n.nb u∩P): Z):=(by exact_mod_cast h5);have h7:((r-1:ℕ): Z)<=2/d^2:=(by have:((r-1:ℕ): Z)<=(r:Z):=j4 (pp r 1);exact this.trans J);have B:(0:Z)< (#W:Z):=jX (by positivity) j;have hf:((r-1:ℕ): Z)*l<=d^2*(#W:Z)/20:=by
   have hj:0<=l:=(by positivity)
   calc
    ((r-1:ℕ): Z)*l<=(2/d^2)*(d^4*(#W:Z)/40):=qB h7 hj
    _=d^2*(#W:Z)/20:=by field_simp;ring
  have hX:(2*d/3)*(#W:Z)<=(#(n.nb u∩L): Z):=(by have hp:d^2<=d:=(by nlinarith);nlinarith);have hT:2*(#W':Z)<=(#W:Z):=(by exact_mod_cast K);nlinarith
 exact ⟨W',p,t,K,hq,M⟩
theorem yY {a:Z}(f:0< a): ∃ (R b:ℕ) (d:Z),0< d/\d< a/2/\0< R/\∀ {V:Type*} [Ft V] [De V] (G:Sg V) [Dr G.Adj],b<=Fc V->zN G->a*(Fc V:Z)<=(G.minDegree:Z)->∃ W:Fs V,yV G W/\Fc V< R*#W/\a*(#W:Z)<=((G.induce (W:Set V)).minDegree:Z)/\yC (G.induce (W:Set V)) (d*(Fc V:Z)):=by
 by_cases S:1<=a;{refine ⟨2,2,a/4,by linarith,by linarith,by omega,?_⟩;intro V _ _ G _ w _ J;exfalso;have:Nonempty V:=qo (by omega);obtain ⟨v⟩:=‹Nonempty V›;have o:G.minDegree<=G.degree v:=G.minDegree_le_degree v;have z:G.degree v< Fc V:=G.degree_lt_card_verts v;have h3:(G.minDegree:Z)< (Fc V:Z):=(by exact_mod_cast lt_of_le_of_lt o z);have h4:(Fc V:Z)<=a*(Fc V:Z):=(by have hn:(0:Z)<=(Fc V:Z):=j3 _;nlinarith);linarith};push Not at S;obtain ⟨Q,hQ⟩:∃ Q:ℕ,1< (4/3:Z)^Q*a:=by have o:1< (4/3:Z):=(by norm_num);obtain ⟨Q,hQ⟩:=pow_unbounded_of_one_lt (1/a) o;refine ⟨Q,?_⟩;rw[div_lt_iff₀ f] at hQ;linarith
 let F:Z:=2/a^2;have p:(1:Z)<=F:=(by dsimp only[F];rw[pd (kp f)];nlinarith);let R:ℕ:=Nat.ceil (F^Q)+1;have l:0< R:=kL _;have K:F^Q< (R:Z):=(by have o:F^Q<=(Nat.ceil (F^Q): Z):=kP _;have z:(R:Z)=(Nat.ceil (F^Q): Z)+1:=(by simp[R]);linarith);let d:Z:=a^4/(40*(R:Z));have t:0< d:=(by positivity);have A:d< a/2:=(by have hg:(1:Z)<=(R:Z):=Nat.one_le_cast.mpr l;have hd:a^3< 1:=(by nlinarith [pv a]);have o:a^4< a:=(by nlinarith);dsimp only[d];rw[div_lt_iff₀ (by positivity)];nlinarith);let b:ℕ:=Nat.ceil ((R:Z)*(10/a^2))+1;refine ⟨R,b,d,t,A,l,?_⟩;intro V _ _ G _ w m J;have T:0< b:=kL _;have E:Nonempty V:=qo (by omega);have q:(0:Z)< (R:Z):=jo l;have h8:(R:Z)*(10/a^2)<=(Fc V:Z):=(by have o:(R:Z)*(10/a^2)<=(Nat.ceil ((R:Z)*(10/a^2)): Z):=kP _;have z:(Nat.ceil ((R:Z)*(10/a^2)): Z)<=(b:Z):=(by have:Nat.ceil ((R:Z)*(10/a^2))<=b:=kQ _;exact_mod_cast this);have h3:(b:Z)<=(Fc V:Z):=(by exact_mod_cast w);linarith);have L:∀ i ≤ Q,(∃ W:Fs V,yV G W/\Fc V< R*#W/\a*(#W:Z)<=((G.induce (W:Set V)).minDegree:Z)/\yC (G.induce (W:Set V)) (d*(Fc V:Z)))\/(∃ W:Fs V,yV G W/\(Fc V:Z)<=F^i*(#W:Z)/\((4/3:Z)^i*a)*(#W:Z)<=((G.induce (W:Set V)).minDegree:Z)):=by
  intro i hi
  induction i with
  | zero=>
   have:Nonempty V:=E;right;refine ⟨univ,yW G,by simp,?_⟩;simp only[pow_zero,one_mul,qs];have M:(G.induce ((univ:Fs V): Set V)).minDegree=G.minDegree:=by
    let e:G.induce ((univ:Fs V): Set V) ≃g G:={
     toFun:=pe
     invFun:=fun x=>⟨x,pz x⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_rel_iff':=pJ
    }
    obtain ⟨v0⟩:=E;have ha:zN (G.induce ((univ:Fs V): Set V)):=(yW G).induce_isVertexTransitive m;rw[<- yl ha ⟨v0,pz v0⟩,<- yl m v0];exact (e.degree_eq ⟨v0,pz v0⟩).symm
   rw[M];exact J
  | succ i ih=>
   rcases ih (by omega) with n|⟨W,h,D,y⟩;{exact pK n}
   {
    set j:Z:=(4/3:Z)^i*a;have r:0< j:=(by positivity);have H:a<=j:=(by have he:(1:Z)<=(4/3:Z)^i:=one_le_pow₀ (by norm_num);dsimp only[j];nlinarith);have P:F^i<=(R:Z):=(by have o:F^i<=F^Q:=jf p (by omega);linarith);have k:Fc V< R*#W:=(by have u:(0:Z)< (#W:Z):=jo h.1.card_pos;have o:(Fc V:Z)< (R:Z)*(#W:Z):=(by have h9:F^i< (R:Z):=lt_of_le_of_lt (jf p (by omega)) K;nlinarith);exact_mod_cast o);have hb:10/j^2<=(#W:Z):=(by have o:(R:Z)*(10/a^2)<=(R:Z)*(#W:Z):=(by have z:(Fc V:Z)<=(R:Z)*(#W:Z):=(by exact_mod_cast k.le);linarith);have z:=zh o q;have h3:10/j^2<=10/a^2:=(by apply qH (by norm_num) (kp f);nlinarith);exact h3.trans z);by_cases I:yC (G.induce (W:Set V)) (j^4*(#W:Z)/40)
    {
     left;refine ⟨W,h,k,?_,?_⟩;{have u:(0:Z)<=(#W:Z):=j3 _;nlinarith}
     {
      refine I.mono ?_;have U:a^4<=j^4:=(by have o:a^2<=j^2:=(by nlinarith);nlinarith [pv a,pv j]);have X:(Fc V:Z)/(R:Z)<=(#W:Z):=(by rw[pc q];have:(Fc V:Z)<=(R:Z)*(#W:Z):=(by exact_mod_cast k.le);linarith);dsimp only[d];have hh:(0:Z)< 40:=(by norm_num)
      calc
       a^4/(40*(R:Z))*(Fc V:Z) =a^4*((Fc V:Z)/(R:Z))/40:=by ring
       _<=j^4*(#W:Z)/40:=by
         apply qC _ (by norm_num)
         exact mul_le_mul U X (by positivity) (by positivity)
     }
    }
    {
     right;obtain ⟨W',_,s,_,h6,C⟩:=yX m h r hb y I;refine ⟨W',s,?_,?_⟩
     {
      have Y:2/j^2<=F:=(by dsimp only[F];apply qH (by norm_num) (kp f);nlinarith);have N:(0:Z)<=(#W':Z):=j3 _
      calc
       (Fc V:Z)<=F^i*(#W:Z):=D
       _<=F^i*((2/j^2)*(#W':Z)):=qG h6 (by positivity)
       _<=F^i*(F*(#W':Z)):=by
        apply qG _ (by positivity)
        exact qB Y N
       _=F^(i+1)*(#W':Z):=by rw[pow_succ];ring
     }
     {have M:(4/3:Z)^(i+1)*a=4*j/3:=(by dsimp only[j];rw[pow_succ];ring);rw[M];exact C}
    }
   }
 rcases L Q pP with n|⟨W,h,_,y⟩;{exact n};{exfalso;obtain ⟨w0,O⟩:=h.1;have o:(G.induce (W:Set V)).minDegree<=(G.induce (W:Set V)).degree ⟨w0,O⟩:=SimpleGraph.minDegree_le_degree _ _;have z:(G.induce (W:Set V)).degree ⟨w0,O⟩ < Fc (W:Set V):=(G.induce (W:Set V)).degree_lt_card_verts ⟨w0,O⟩;have B:Fc (W:Set V)=#W:=qn W;rw[B] at z;have h3:((G.induce (W:Set V)).minDegree:Z)< (#W:Z):=(by exact_mod_cast lt_of_le_of_lt o z);have u:(0:Z)< (#W:Z):=jo h.1.card_pos;nlinarith}
set_option maxHeartbeats 800000 in
theorem yZ {G:Sg V} [Dr G.Adj]
  (e:zN G) {f d:Z} (l:0< f) (m:0< d) (o:d< 2*f/3)
  (g:f*(Fc V:Z)<=(G.minDegree:Z))
  (k:yC G (d*(Fc V:Z))):
  let K:ℕ:=Nat.ceil (2/f)
  let lam:Z:=min (f/(2:Z)^(3+K)) (d/(2:Z)^(2+K))
  yD G (lam*(Fc V:Z)):=by
 intro K lam;set n:Z:=(Fc V:Z);have a6:2/f<=(K:Z):=kP _;have hk:0< lam:=(by dsimp only[lam];exact pN (by positivity) (by positivity));have hp:lam<=f/(2:Z)^(3+K):=kX _ _;have hq:lam<=d/(2:Z)^(2+K):=kD _ _;intro A0 U0 B0 hG ao ap aq ar au hH hW hX;have R:0< n:=jo (qp ⟨hG.choose⟩);let C:ℕ->Fs V->Fs V->Fs V->Prop:=fun i A U B=>
  A.Nonempty/\B.Nonempty/\Disjoint A U/\Disjoint A B/\Disjoint U B/\
  A∪U∪B=univ/\
  (#U:Z)<=(2:Z)^i*lam*n/\
  (∀ a∈A,(#(G.nb a∩B): Z)<=(2:Z)^i*lam*n)/\
  (∀ b∈B,(#(G.nb b∩A): Z)<=(2:Z)^i*lam*n)/\
  (#A:Z)<=n-(i:Z)*f*n/2
 have h0:C 0 A0 U0 B0:=(by refine ⟨hG,ao,ap,aq,ar,au,?_,?_,?_,?_⟩;{simpa using hH};{simpa using hW};{simpa using hX};{simp only[kb,zero_mul,zero_div,sub_zero];exact j4 (qt A0)});have O:∃ i ≤ K,∃ A U B:Fs V,C i A U B/\∀ p∈ya G,(∃ a∈A,p a∈A)->∀ b∈B,p b∉A:=by
  have a7:∀ i ≤ K,(∃ j ≤ i,∃ A U B:Fs V,C j A U B/\∀ p∈ya G,(∃ a∈A,p a∈A)->∀ b∈B,p b∉A)\/(∃ A U B:Fs V,C i A U B):=by
   intro i hi
   induction i with
   | zero=>exact pL ⟨A0,U0,B0,h0⟩
   | succ i ih=>
    rcases ih (by omega) with ⟨j,hj,hf⟩|⟨A,U,B,he⟩;{exact pK ⟨j,by omega,hf⟩}
    {
     by_cases h7:∀ p∈ya G,(∃ a∈A,p a∈A)->∀ b∈B,p b∉A;{exact pK ⟨i,by omega,A,U,B,he,h7⟩}
     {
      right;push Not at h7;obtain ⟨p,hn,⟨a,be,ak⟩,b,hbB,hσbA⟩:=h7;rcases he with ⟨_,_,ho,h4,hZ,F,aU,h5,h6,hR⟩;have aG:(2:Z)^(i+2)*lam<=f/2:=(by have aH:i+2<=3+K:=(by omega);have P:(2:Z)^(i+2)<=(2:Z)^(3+K):=jf (by norm_num) aH;have h8:(0:Z)< (2:Z)^(3+K):=(by positivity);have h1:(2:Z)^(3+K)*lam<=f:=(by rwa[le_div_iff₀' h8] at hp);have h2:(2:Z)^(i+2)*2<=(2:Z)^(3+K):=(by have:(2:Z)^(i+2)*2=(2:Z)^(i+3):=(by ring);rw[this];exact jf (by norm_num) (by omega));nlinarith);have az:f*n<=(G.degree (p b): Z):=(by rw[yl e (p b)];exact g);have aA:(#(G.nb (p b)\A): Z)<=(2:Z)^(i+1)*lam*n:=(by have q:G.nb (p b)\A⊆(G.nb (p b)∩B)∪U:=(by intro x N;rcases kx N with ⟨av,aV⟩;have I:x∈A∪U∪B:=(by rw[F];exact pz x);simp only[ps] at I;rcases I with (H|hK)|X;{exact (aV H).elim};{exact jG _ hK};{exact jW _ (kg ⟨av,X⟩)});have t:#(G.nb (p b)\A)<=#(G.nb (p b)∩B)+#U:=(k8 q).trans (kl _ _);have D:(#(G.nb (p b)\A): Z)<=(#(G.nb (p b)∩B): Z)+(#U:Z):=(by exact_mod_cast t);have h1:=h5 (p b) hσbA;rw[pow_succ];linarith);have a3:(#(G.nb (p b)\B.image p): Z)<=(2:Z)^(i+1)*lam*n:=(by have h9:#(G.nb (p b)\B.image p)=#(G.nb b\B):=(by rw[yh hn b,<- Finset.image_sdiff _ _ p.injective,qU _ p.injective]);rw[h9];have q:G.nb b\B⊆(G.nb b∩A)∪U:=(by intro x N;rcases kx N with ⟨av,aW⟩;have I:x∈A∪U∪B:=(by rw[F];exact pz x);simp only[ps] at I;rcases I with (H|hK)|X;{exact jW _ (kg ⟨av,H⟩)};{exact jG _ hK};{exact (aW X).elim});have t:#(G.nb b\B)<=#(G.nb b∩A)+#U:=(k8 q).trans (kl _ _);have D:(#(G.nb b\B): Z)<=(#(G.nb b∩A): Z)+(#U:Z):=(by exact_mod_cast t);have h1:=h6 b hbB;rw[pow_succ];linarith);have hN:f*n/2<=(#(A∩B.image p): Z):=(by have q:G.nb (p b)⊆(A∩B.image p)∪(G.nb (p b)\A)∪(G.nb (p b)\B.image p):=(by intro x N;by_cases H:x∈A;{by_cases X:x∈B.image p;{exact jW _ (jW _ (kg ⟨H,X⟩))};{exact jG _ (kf ⟨N,X⟩)}};{exact jW _ (jG _ (kf ⟨N,H⟩))});have t:G.degree (p b)<=#(A∩B.image p)+#(G.nb (p b)\A)+#(G.nb (p b)\B.image p):=(by rw[<- qa];exact (k8 q).trans ((kl _ _).trans (zr (kl _ _) _)));have D:(G.degree (p b): Z)<=(#(A∩B.image p): Z)+(#(G.nb (p b)\A): Z)+(#(G.nb (p b)\B.image p): Z):=(by exact_mod_cast t);have P:(2:Z)^(i+2)=2*(2:Z)^(i+1):=(by rw[pow_succ];ring);nlinarith);let J:Fs V:=A∩A.image p;let U':Fs V:=U∪U.image p;let B':Fs V:=(B∪B.image p)\U';have a9:J.Nonempty:=⟨p a,kg ⟨ak,ki ⟨a,be,rfl⟩⟩⟩;have ht:Disjoint J U':=(by rw[zo];intro x hI L;rcases ky hI with ⟨H,M⟩;rcases k3 L with hK|aw;{exact qP ho H hK};{rcases kz M with ⟨y1,hL,rfl⟩;rcases kz aw with ⟨y2,hM,h9⟩;have hy:y1=y2:=p.injective h9.symm;exact qP ho hL (hy▸hM)});have aa:Disjoint J B':=(by rw[zo];intro x hI aP;rcases ky hI with ⟨H,M⟩;rcases k3 (kx aP).1 with X|ax;{exact qP h4 H X};{rcases kz M with ⟨y1,hL,rfl⟩;rcases kz ax with ⟨y2,hM,h9⟩;have hy:y1=y2:=p.injective h9.symm;exact qP h4 hL (hy▸hM)});have ab:Disjoint U' B':=qJ;have hv:J∪U'∪B'=univ:=(by ext x;simp only[ps,pz,p8];by_cases L:x∈U';{exact pK (pL L)};{have ac:x∈A\/x∈B:=(by have r:x∈A∪U∪B:=(by rw[F];exact pz x);simp only[ps] at r;rcases r with (h|h)|h;{exact pK h};{exact (L (jW _ h)).elim};{exact pL h});have ad:x∈A.image p\/x∈B.image p:=(by have r:p⁻¹ x∈A∪U∪B:=(by rw[F];exact pz _);simp only[ps] at r;rcases r with (h|h)|h;{exact pK (ki ⟨p⁻¹ x,h,p.apply_symm_apply x⟩)};{exact (L (jG _ (ki ⟨p⁻¹ x,h,p.apply_symm_apply x⟩))).elim};{exact pL (ki ⟨p⁻¹ x,h,p.apply_symm_apply x⟩)});rcases ac with h1|h1;{rcases ad with h2|h2;{exact pK (pK (kg ⟨h1,h2⟩))};{exact pL (kf ⟨jG _ h2,L⟩)}};{exact pL (kf ⟨jW _ h1,L⟩)}});have hw:(#U':Z)<=(2:Z)^(i+1)*lam*n:=(by have t:#U'<=#U+#(U.image p):=kl _ _;rw[qU _ p.injective] at t;have D:(#U':Z)<=(#U:Z)+(#U:Z):=(by exact_mod_cast t);rw[pow_succ];linarith);have hO:∀ x∈J,(#(G.nb x∩B'): Z)<=(2:Z)^(i+1)*lam*n:=(by intro x N;rcases ky N with ⟨H,M⟩;have q:G.nb x∩B'⊆(G.nb x∩B)∪(G.nb x∩B.image p):=(by intro y hy;rcases ky hy with ⟨a1,aZ⟩;rcases k3 (kx aZ).1 with ay|hg;{exact jW _ (kg ⟨a1,ay⟩)};{exact jG _ (kg ⟨a1,hg⟩)});have t:#(G.nb x∩B')<=#(G.nb x∩B)+#(G.nb x∩B.image p):=(k8 q).trans (kl _ _);rcases kz M with ⟨x0,b0,rfl⟩;rw[yn hn x0 B] at t;have D:(#(G.nb (p x0)∩B'): Z)<=(#(G.nb (p x0)∩B): Z)+(#(G.nb x0∩B): Z):=(by exact_mod_cast t);rw[pow_succ];linarith [h5 (p x0) H,h5 x0 b0]);have hP:∀ y∈B',(#(G.nb y∩J): Z)<=(2:Z)^(i+1)*lam*n:=by
       intro y hy;rcases k3 (kx hy).1 with ay|hg;{have q:G.nb y∩J⊆G.nb y∩A:=qV jc;have D:(#(G.nb y∩J): Z)<=(#(G.nb y∩A): Z):=j4 (k8 q);have P:(2:Z)^i*lam*n<=(2:Z)^(i+1)*lam*n:=(by rw[pow_succ];nlinarith [pj (by norm_num:(0:Z)<=2) i]);linarith [h6 y ay]}
       {
        have q:G.nb y∩J⊆G.nb y∩A.image p:=qV zI;rcases kz hg with ⟨y0,b1,rfl⟩;have t:#(G.nb (p y0)∩J)<=#(G.nb y0∩A):=by
         calc
          #(G.nb (p y0)∩J)<=#(G.nb (p y0)∩A.image p):=k8 q
          _=#(G.nb y0∩A):=yn hn y0 A
        have D:(#(G.nb (p y0)∩J): Z)<=(#(G.nb y0∩A): Z):=(by exact_mod_cast t);have P:(2:Z)^i*lam*n<=(2:Z)^(i+1)*lam*n:=(by rw[pow_succ];nlinarith [pj (by norm_num:(0:Z)<=2) i]);linarith [h6 y0 b1]
       }
      have hA:(#J:Z)<=n-((i+1:ℕ): Z)*f*n/2:=(by have ae:Disjoint J (A∩B.image p):=(by rw[zo];intro x ac ad;rcases kz (ky ac).2 with ⟨y1,hL,rfl⟩;rcases kz (ky ad).2 with ⟨y2,hM,h9⟩;have hy:y1=y2:=p.injective h9.symm;exact qP h4 hL (hy▸hM));have q:J∪(A∩B.image p)⊆A:=k6 jc jc;have t:#J+#(A∩B.image p)<=#A:=(by rw[<- ze ae];exact k8 q);have D:(#J:Z)+(#(A∩B.image p): Z)<=(#A:Z):=(by exact_mod_cast t);push_cast;linarith);have af:B'.Nonempty:=(by by_contra hQ;have ag:B'=∅:=q6 hQ;have aI:J∪U'=univ:=(by rwa[ag,pf] at hv);have hB:#J+#U'=Fc V:=(by rw[<- ze ht,aI,qs]);have ah:(#J:Z)+(#U':Z)=n:=(by have h0:((#J+#U':ℕ): Z)=(Fc V:Z):=(by exact_mod_cast hB);push_cast at h0;exact h0);have b7:(2:Z)^(i+1)*lam< f/2:=(by have P:(2:Z)^(i+2)=2*(2:Z)^(i+1):=(by rw[pow_succ];ring);have bq:(0:Z)< (2:Z)^(i+1)*lam:=(by positivity);nlinarith);have ba:(1:Z)<=((i+1:ℕ): Z):=(by exact_mod_cast kL i);have bb:(#J:Z)<=n-f*n/2:=(by nlinarith);nlinarith);exact ⟨J,U',B',a9,af,ht,aa,ab,hv,hw,hO,hP,hA⟩
     }
    }
  rcases a7 K pP with ⟨j,hj,hf⟩|⟨A,U,B,he⟩;{exact ⟨j,hj,hf⟩};{exfalso;have bc:(0:Z)< (#A:Z):=jo he.1.card_pos;have hR:=he.2.2.2.2.2.2.2.2.2;have br:2<=(K:Z)*f:=(pc l).mp a6;nlinarith}
 obtain ⟨i,aH,A,U,B,he,al⟩:=O;rcases he with ⟨a5,b2,ho,h4,hZ,F,aU,h5,h6,_⟩;have W:(2:Z)^i*lam<=d/4:=(by have P:(2:Z)^i*4<=(2:Z)^(2+K):=(by have h1:(2:Z)^i*4=(2:Z)^(2+i):=(by rw[pC,pow_add];norm_num);rw[h1];exact jf (by norm_num) (by omega));have h8:(0:Z)< (2:Z)^(2+K):=(by positivity);have h1:(2:Z)^(2+K)*lam<=d:=(le_div_iff₀' h8).mp hq;have h2:(2:Z)^i*4*lam<=(2:Z)^(2+K)*lam:=qB P hk.le;linarith);have hh:(#U:Z)<=d*n/4:=by
  calc (#U:Z)<=(2:Z)^i*lam*n:=aU
   _<=(d/4)*n:=qB W R.le
   _=d*n/4:=by ring
 have Y:∀ a∈A,(#(G.nb a∩B): Z)<=d*n/4:=fun a ha=>by
  calc (#(G.nb a∩B): Z)<=(2:Z)^i*lam*n:=h5 a ha
   _<=(d/4)*n:=qB W R.le
   _=d*n/4:=by ring
 have hC:∀ b∈B,(#(G.nb b∩A): Z)<=d*n/4:=fun b hb=>by
  calc (#(G.nb b∩A): Z)<=(2:Z)^i*lam*n:=h6 b hb
   _<=(d/4)*n:=qB W R.le
   _=d*n/4:=by ring
 have hD:∀ u∈U,(G.minDegree:Z)-3*d*n/4<=(#(G.nb u∩A): Z)\/(G.minDegree:Z)-3*d*n/4<=(#(G.nb u∩B): Z):=by
  intro u hu;by_contra Q;push Not at Q;rcases Q with ⟨bl,bm⟩;have hS:G.degree u=#(G.nb u∩A)+#(G.nb u∩U)+#(G.nb u∩B):=by
   have hT:G.nb u=(G.nb u∩A)∪(G.nb u∩U)∪(G.nb u∩B):=(by ext x;simp only[ps,pr];constructor;{intro N;have r:x∈A∪U∪B:=(by rw[F];exact pz x);simp only[ps] at r;rcases r with (h|h)|h;{exact pK (pK ⟨N,h⟩)};{exact pK (pL ⟨N,h⟩)};{exact pL ⟨N,h⟩}};{rintro ((⟨N,_⟩|⟨N,_⟩)|⟨N,_⟩) <;> exact N});have hU:Disjoint ((G.nb u∩A)∪(G.nb u∩U)) (G.nb u∩B):=ke (k6 (inter_subset_right.trans jd) (inter_subset_right.trans zJ)) zI (qT ⟨h4,hZ⟩);have hV:Disjoint (G.nb u∩A) (G.nb u∩U):=ke zI zI ho
   calc
    G.degree u=#(G.nb u):=((qa G) u).symm
    _=#((G.nb u∩A)∪(G.nb u∩U)∪(G.nb u∩B)):=p4 Finset.card hT
    _=#((G.nb u∩A)∪(G.nb u∩U))+#(G.nb u∩B):=ze hU
    _=#(G.nb u∩A)+#(G.nb u∩U)+#(G.nb u∩B):=by rw[ze hV]
  have aJ:(G.minDegree:Z)=(#(G.nb u∩A): Z)+(#(G.nb u∩U): Z)+(#(G.nb u∩B): Z):=(by rw[<- yl e u];exact_mod_cast hS);have bd:(#(G.nb u∩U): Z)<=d*n/4:=(j4 (k8 zI)).trans hh;have aK:d*n/2< (#(G.nb u∩A): Z):=(by linarith);have aL:d*n/2< (#(G.nb u∩B): Z):=(by linarith);obtain ⟨a0,bf⟩:=a5;obtain ⟨p,hn,aO⟩:=yg e u a0;have a4:∀ S:Fs V,d*n/2< (#(G.nb u∩S): Z)->∃ x∈G.nb u∩S,p x∈A:=fun S hNuS=>by
   by_contra hE;push Not at hE;have q:(G.nb u∩S).image p⊆(G.nb a0∩B)∪U:=fun x N=>by
    rcases kz N with ⟨z,hz,rfl⟩;have hF:p z∈G.nb a0:=(by rw[<- aO,yh hn u];exact ki ⟨z,(ky hz).1,rfl⟩);have r:p z∈A∪U∪B:=F.symm▸pz _;simp only[ps] at r;rcases r with (h|h)|h;{exact (hE z hz h).elim};{exact jG _ h};{exact jW _ (kg ⟨hF,h⟩)}
   have t:#(G.nb u∩S)<=#(G.nb a0∩B)+#U:=(by rw[<- qU _ p.injective];exact (k8 q).trans (kl _ _));have D:(#(G.nb u∩S): Z)<=(#(G.nb a0∩B): Z)+(#U:Z):=(by exact_mod_cast t);linarith only[hNuS,hh,D,Y a0 bf]
  obtain ⟨a',bg,am⟩:=a4 A aK;obtain ⟨b',bh,an⟩:=a4 B aL;exact al p hn ⟨a',(ky bg).2,am⟩ b' (ky bh).2 an
 let UA:Fs V:=U.filter fun u=> (G.minDegree:Z)-3*d*n/4<=(#(G.nb u∩A): Z);let UB:Fs V:=U\UA;let V1:Fs V:=A∪UA;let V2:Fs V:=B∪UB;have E:UA⊆U:=kn _ _;have v:UB⊆U:=kA;have ai:V1.Nonempty:=a5.mono jd;have aj:V2.Nonempty:=b2.mono jd;have w:Disjoint V1 V2:=(by refine qT ⟨qM ⟨h4,?_⟩,qM ⟨?_,qJ⟩⟩;{exact qx v ho};{exact qy E hZ});have hd:V1∪V2=univ:=(by have aN:UA∪UB=U:=union_sdiff_of_subset E;ext x;simp only[V1,V2,ps,pz,p8];have r:x∈A∪U∪B:=(by rw[F];exact pz x);simp only[ps] at r;rcases r with (h|h)|h;{exact pK (pK h)};{rcases k3 (aN.symm▸h) with h1|h2;{exact pK (pL h1)};{exact pL (pL h2)}};{exact pL (pK h)});have h3:∀ (S T US UT VT:Fs V),Disjoint S T->Disjoint S UT->Disjoint US VT->UT⊆U->VT=T∪UT->(∀ s∈S,(#(G.nb s∩T): Z)<=d*n/4)->(∀ u∈US,(G.minDegree:Z)-3*d*n/4<=(#(G.nb u∩S): Z))->∀ x∈S∪US,(#(G.nb x∩VT): Z)<=d*n:=by
  intro S T US UT VT bj aQ bk aR hJ aS aT x N;rcases k3 N with bn|b3
  {
   have q:G.nb x∩VT⊆(G.nb x∩T)∪U:=fun y hy=>by
    rcases ky hy with ⟨a1,b4⟩;rcases k3 (hJ▸b4) with bo|b5;{exact jW _ (kg ⟨a1,bo⟩)};{exact jG _ (aR b5)}
   have D:(#(G.nb x∩VT): Z)<=(#(G.nb x∩T): Z)+(#U:Z):=(by exact_mod_cast (k8 q).trans (kl _ _));linarith [aS x bn]
  }
  {have hm:Disjoint (G.nb x∩S) (G.nb x∩VT):=ke zI zI (hJ▸qM ⟨bj,aQ⟩);have hB:#(G.nb x∩S)+#(G.nb x∩VT)<=G.degree x:=(by rw[<- ze hm,<- qa];exact k8 (k6 jc jc));have ah:(#(G.nb x∩S): Z)+(#(G.nb x∩VT): Z)<=(G.minDegree:Z):=(by rw[<- yl e x];exact_mod_cast hB);linarith [aT x b3]}
 exact k V1 V2 ai aj w hd (h3 A B UA UB V2 h4 (qx v ho) (qy zJ w) v rfl Y fun x N=>(kh N).2) (h3 B A UB UA V1 h4.symm (qx E hZ.symm) (qy zJ w.symm) E rfl hC fun y hy=>(hD y (v hy)).resolve_left fun bp=>(kx hy).2 (jS ⟨v hy,bp⟩))
theorem xa {e:Z}(b:0< e): ∃ (R a:ℕ) (d:Z),0< d/\0< R/\∀ {V:Type*} [Ft V] [De V] (G:Sg V) [Dr G.Adj],a<=Fc V->zN G->e*(Fc V:Z)<=(G.minDegree:Z)->∃ W:Fs V,yV G W/\Fc V< R*#W/\yD (G.induce (W:Set V)) (d*(Fc V:Z)):=by
 obtain ⟨R,a,z,q,y,n,l⟩:=yY b;let K:ℕ:=Nat.ceil (2/e);let m:Z:=min (e/(2:Z)^(3+K)) (z/(2:Z)^(2+K));let d:Z:=m/(R:Z);have j:0< m:=pN (by positivity) (by positivity);have o:=pR n;refine ⟨R,a,d,by positivity,n,?_⟩;intro V _ _ G _ v i x;obtain ⟨W,g,h,t,u⟩:=l G v i x;have k:zN (G.induce (W:Set V)):=g.induce_isVertexTransitive i;have f:Fc (W:Set V)=#W:=qn W;have r:=pQ (qt W);have p:yC (G.induce (W:Set V)) (z*(Fc (W:Set V): Z)):=(by refine u.mono ?_;rw[f];exact qG r q.le);have s:=yZ k b q (by linarith) (f.symm▸t) p;refine ⟨W,g,h,s.mono ?_⟩;rw[f];have w:(Fc V:Z)/(R:Z)<=(#W:Z):=(by rw[pc o];have:(Fc V:Z)<=(R:Z)*(#W:Z):=(by exact_mod_cast h.le);linarith);dsimp only[d]
 calc
  m/(R:Z)*(Fc V:Z)=m*((Fc V:Z)/(R:Z)):=by ring
  _<=m*(#W:Z):=qG w j.le
def xb (H:Sg V): Sg (V × Bool) where
 Adj p q:=H.Adj p.1 q.1
 symm:=⟨fun _ _ h=>h.symm⟩
 loopless:=⟨fun p h=>H.loopless.irrefl p.1 h⟩
instance instDecidableRelTwoBlowUp (H:Sg V) [Dr H.Adj]:
  Dr (xb H).Adj:=
 fun p q=>inferInstanceAs (Decidable (H.Adj p.1 q.1))
lemma xc {H:Sg V}[Dr H.Adj]{l:Z}(f:0<=l)(e:l+1< (Fc V:Z))(d:yD H l): yD (xb H) (l/2):=by
 intro A U B S T h5 h6 h7 E h4 F W;have q:∀ b:Bool,(uF fun v:V=>(v,b)∈A)=∅\/(uF fun v:V=>(v,b)∈B)=∅:=by
  intro b;by_contra r;push Not at r;rcases r with ⟨u,y⟩;let L:Fs V:=uF fun v=>(v,b)∈A;let z:Fs V:=uF fun v=>(v,b)∈U;let M:Fs V:=uF fun v=>(v,b)∈B;have G:Disjoint L z:=(by rw[zo];intro v Y h2;exact qP h5 (kh Y).2 (kh h2).2);have I:Disjoint L M:=(by rw[zo];intro v Y h2;exact qP h6 (kh Y).2 (kh h2).2);have J:Disjoint z M:=(by rw[zo];intro v Y h2;exact qP h7 (kh Y).2 (kh h2).2);have K:L∪z∪M=univ:=(by ext v;simp only[L,z,M,ps,pk,pz,p5,p8];have n:(v,b)∈A∪U∪B:=(by rw[E];exact pz _);simp only[ps] at n;tauto);have N:(#z:Z)<=l:=(by have s:#z<=#U:=(by have i:z.image (fun v=>(v,b))⊆U:=(by intro p hp;rcases kz hp with ⟨v,hv,rfl⟩;exact (kh hv).2);have j:zF (fun v:V=>(v,b)):=fun _ _ h=>p4 Prod.fst h;rw[<- qU z j];exact k8 i);have O:(#z:Z)<=(#U:Z):=(by exact_mod_cast s);linarith);have g:∀ (X:Fs (V × Bool)) (a:V),(#(H.nb a∩uF fun v=>(v,b)∈X): Z)<=(#((xb H).nb (a,b)∩X): Z):=fun X a=>by
   have i:(H.nb a∩uF fun v=>(v,b)∈X).image (fun v=>(v,b))⊆(xb H).nb (a,b)∩X:=fun p hp=>by
    rcases kz hp with ⟨v,hv,rfl⟩;rcases ky hv with ⟨hva,hvX⟩;exact kg ⟨(qb _ _ _).mpr ((qb H a v).mp hva),(kh hvX).2⟩
   have s:#(H.nb a∩uF fun v=>(v,b)∈X)<=#((xb H).nb (a,b)∩X):=(by have j:zF (fun v:V=>(v,b)):=fun _ _ h=>p4 Prod.fst h;rw[<- qU _ j];exact k8 i);exact_mod_cast s
  exact d L z M u y G I J K N (fun a ha=>by linarith [g B a,F (a,b) (kh ha).2]) (fun x hx=>by linarith [g A x,W (x,b) (kh hx).2])
 obtain ⟨⟨o,C⟩,ha0⟩:=S;obtain ⟨⟨b0,D⟩,hb0⟩:=T;have P:(uF fun v:V=>(v,C)∈B)=∅:=(by rcases q C with k|m;{exfalso;have:o∈uF fun v:V=>(v,C)∈A:=jS ⟨pz _,ha0⟩;rw[k] at this;exact kC _ this};{exact m});have t:(uF fun v:V=>(v,D)∈A)=∅:=(by rcases q D with k|m;{exact k};{exfalso;have:b0∈uF fun v:V=>(v,D)∈B:=jS ⟨pz _,hb0⟩;rw[m] at this;exact kC _ this});have i:(H.nb o).image (fun w=>(w,D))⊆((xb H).nb (o,C)∩B)∪U:=(by intro p hp;rcases kz hp with ⟨w,hw,rfl⟩;have Q:=(qb (xb H) (o,C) (w,D)).mpr ((qb H o w).mp hw);have n:(w,D)∈A∪U∪B:=(by rw[E];exact pz _);simp only[ps] at n;rcases n with (h9|hb)|hc;{exfalso;have:w∈uF fun v:V=>(v,D)∈A:=jS ⟨pz _,h9⟩;rw[t] at this;exact kC _ this};{exact jG _ hb};{exact jW _ (kg ⟨Q,hc⟩)});have j:zF (fun w:V=>(w,D)):=fun _ _ h=>p4 Prod.fst h;have s:H.degree o<=#((xb H).nb (o,C)∩B)+#U:=(by rw[<- qa,<- qU _ j];exact (k8 i).trans (kl _ _));have O:(H.degree o:Z)<=(#((xb H).nb (o,C)∩B): Z)+(#U:Z):=(by exact_mod_cast s);have R:l< (H.degree o:Z):=d.lt_degree f e o;linarith [F (o,C) ha0]
lemma xd {R:Sg V}[Dr R.Adj]{l:Z}(r:0< l)(p e m d:Fs V)(j:Disjoint m d)(n:Disjoint m p)(o:Disjoint m e)(t:Disjoint d p)(u:Disjoint d e)(q:(#p:Z)<=Real.sqrt l*(Fc V:Z))(i:∀ w∈d,∀ x,R.Adj w x->x∈d\/x∈p\/x∈e)(f:(∑ w∈d,(#(R.nb w∩e): Z))<=l*(Fc V:Z)^2)(g:2*Real.sqrt l*(Fc V:Z)< (#m:Z))(y:2*Real.sqrt l*(Fc V:Z)< (#d:Z)): ¬ yD R (2*Real.sqrt l*(Fc V:Z)):=by
 intro hd;set k:Z:=(Fc V:Z);set s:Z:=Real.sqrt l;have hs:0< s:=zW r;have h7:s^2=l:=kv r.le;have ht:0< k:=(by have:(0:Z)< (#m:Z):=lt_of_le_of_lt (by positivity) g;exact jX this (j4 (qt m)));let C:Fs V:=e.filter fun v=>2*s*k<=(#(R.nb v∩d): Z);let D:Fs V:=d.filter fun w=>2*s*k<=(#(R.nb w∩e): Z);have I:(∑ v∈e,(#(R.nb v∩d): Z))=∑ w∈d,(#(R.nb w∩e): Z):=(by have hf:∑ v∈e,#(R.nb v∩d)=∑ w∈d,#(R.nb w∩e):=(by have h1:∀ v:V,#(R.nb v∩d)=∑ w∈d,if R.Adj v w then 1 else 0:=(by intro v;rw[jn,kO];congr 1;ext w;simp[qb,pE]);have h2:∀ w:V,#(R.nb w∩e)=∑ v∈e,if R.Adj v w then 1 else 0:=(by intro w;rw[jn,kO];congr 1;ext v;simp[qb,pF,pE]);simp_rw [h1,h2];exact jy);exact_mod_cast hf);have z:∀ (S T:Fs V),(∑ v∈S,(#(R.nb v∩T): Z))<=l*k^2->(#(S.filter fun v=>2*s*k<=(#(R.nb v∩T): Z)): Z)<=s*k/2:=fun S T hsum=>by
  have h1:(#(S.filter fun v=>2*s*k<=(#(R.nb v∩T): Z)): Z)*(2*s*k)<=∑ v∈S,(#(R.nb v∩T): Z):=by
   calc
    (#(S.filter fun v=>2*s*k<=(#(R.nb v∩T): Z)): Z)*(2*s*k) =∑ _v∈S.filter fun v=>2*s*k<=(#(R.nb v∩T): Z),(2*s*k):=by rw[jk,kF]
    _<=∑ v∈S.filter fun v=>2*s*k<=(#(R.nb v∩T): Z),(#(R.nb v∩T): Z):=zR fun v hv=>(kh hv).2
    _<=∑ v∈S,(#(R.nb v∩T): Z):=qu (kn _ _) (fun _ _ _=>j3 _)
  exact zd ((h1.trans hsum).trans_eq (by rw[<- h7];ring)) (by positivity)
 have Y:(#C:Z)<=s*k/2:=z e d (I▸f);have h0:(#D:Z)<=s*k/2:=z d e f;let U:Fs V:=p∪C∪D;let A:Fs V:=d\U;let B:Fs V:=univ\(A∪U);have M:(#U:Z)<=2*s*k:=(by have h8:#U<=#p+#C+#D:=(kl _ _).trans (zr (kl _ _) _);have hg:(#U:Z)<=(#p:Z)+(#C:Z)+(#D:Z):=(by exact_mod_cast h8);linarith);have hh:A.Nonempty:=by
  rw[<- py];have G:d⊆A∪U:=fun x hx=>by
   by_cases J:x∈U;{exact jG _ J};{exact jW _ (kf ⟨hx,J⟩)}
  have h8:#d<=#A+#U:=(k8 G).trans (kl _ _);have hg:(#d:Z)<=(#A:Z)+(#U:Z):=(by exact_mod_cast h8);have h9:(0:Z)< (#A:Z):=(by linarith);exact_mod_cast h9
 have hi:B.Nonempty:=(by have K:m⊆B:=(by intro x L;refine kf ⟨pz x,?_⟩;simp only[ps,A,U,pq];rintro (⟨Q,_⟩|((W|hm)|hn));{exact qP j L Q};{exact qP n L W};{exact qP o L (kn _ _ hm)};{exact qP j L (kn _ _ hn)});have hb:m.Nonempty:=(by rw[<- py];have:(0:Z)< (#m:Z):=lt_of_le_of_lt (by positivity) g;exact_mod_cast this);exact hb.mono K);have hw:Disjoint A U:=qN;have hy:Disjoint A B:=(by rw[zo];intro x hB X;exact (kx X).2 (jW _ hB));have hz:Disjoint U B:=(by rw[zo];intro x J X;exact (kx X).2 (jG _ J));have hj:A∪U∪B=univ:=union_sdiff_of_subset (kW _);refine hd A U B hh hi hw hy hz hj M ?_ ?_;{intro a h4;have h5:=(kx h4).1;have h3:a∉U:=(kx h4).2;have N:a∉D:=fun h=>h3 (jG _ h);have G:R.nb a∩B⊆R.nb a∩e:=(by intro x hx;rcases ky hx with ⟨ho,X⟩;have E:x∉A∪U:=(kx X).2;have hA:=i a h5 x ((qb R a x).mp ho);rcases hA with Q|W|hp;{exfalso;by_cases J:x∈U;{exact E (jG _ J)};{exact E (jW _ (kf ⟨Q,J⟩))}};{exfalso;exact E (jG _ (jW _ (jW _ W)))};{exact kg ⟨ho,hp⟩});have hc:(#(R.nb a∩e): Z)< 2*s*k:=(by by_contra O;push Not at O;exact N (jS ⟨h5,O⟩));exact (j4 (k8 G)).trans hc.le};{intro b hC;have H:b∉A∪U:=(kx hC).2;have F:b∉U:=fun h=>H (jG _ h);by_cases h6:b∈e;{have P:b∉C:=fun h=>F (jW _ (jG _ h));have G:R.nb b∩A⊆R.nb b∩d:=qV kA;have hc:(#(R.nb b∩d): Z)< 2*s*k:=(by by_contra O;push Not at O;exact P (jS ⟨h6,O⟩));exact (j4 (k8 G)).trans hc.le};{have hk:R.nb b∩A=∅:=(by rw[qD];intro a ha;rcases ky ha with ⟨hD,h4⟩;have hl:=((qb R b a).mp hD).symm;rcases i a (kx h4).1 b hl with hq|hr|he;{exact H (jW _ (kf ⟨hq,F⟩))};{exact F (jW _ (jW _ hr))};{exact h6 he});rw[hk,ph,kb];positivity}}
def xe (G:Sg V)[Dr G.Adj](S:Fs V): ℕ:=∑ v∈S,#(G.nb v∩S)
def xf (G:Sg V)[Dr G.Adj](A B:Fs V): ℕ:=∑ a∈A,#(G.nb a∩B)
lemma xg (G:Sg V)[Dr G.Adj](A B:Fs V): xf G A B=xf G B A:=by
 unfold xf;have d:∀ a:V,#(G.nb a∩B)=∑ b∈B,if G.Adj a b then 1 else 0:=(by intro a;rw[jn,kO];congr 1;ext b;simp[qb,pE]);have e:∀ b:V,#(G.nb b∩A)=∑ a∈A,if G.Adj a b then 1 else 0:=(by intro b;rw[jn,kO];congr 1;ext a;simp[qb,pF,pE]);simp_rw [d,e];exact jy
lemma xh (G:Sg V)[Dr G.Adj]{A B:Fs V}(d:Disjoint A B)(b:A∪B=univ): ∑ a∈A,G.degree a=xe G A+xf G A B:=by
 unfold xe xf;rw[<- qY];refine jj rfl fun a _=>?_;have e:Disjoint (G.nb a∩A) (G.nb a∩B):=ke zI zI d;rw[<- ze e,<- qO,b,inter_univ,qa]
lemma xi (G:Sg V)[Dr G.Adj]{A B:Fs V}(e:Disjoint A B)(d:A∪B=univ): ∑ v:V,G.degree v=xe G A+xe G B+2*xf G A B:=by
 have f:∑ v:V,G.degree v=(∑ a∈A,G.degree a)+(∑ b∈B,G.degree b):=(by rw[<- jl e,d]);rw[f,xh G e d,xh G e.symm (pi A B▸d),xg G B A];ring
def xj (G:Sg V)[Dr G.Adj](ε:Z): Prop:=∃ A B:Fs V,Disjoint A B/\A∪B=univ/\((xe G A+xe G B:ℕ): Z)< 2*ε*(Fc V:Z)^2
def xl (G:Sg V)(A B:Fs V): Sg V where
 Adj u v:=G.Adj u v/\((u∈A/\v∈B)\/(u∈B/\v∈A))
 symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm.imp And.symm And.symm⟩⟩
 loopless:=⟨fun v h=>G.loopless.irrefl v h.1⟩
instance instDecidableRelBipartiteSubgraph (G:Sg V) [Dr G.Adj]
  (A B:Fs V): Dr (xl G A B).Adj:=
 fun u v=>inferInstanceAs (Decidable (G.Adj u v/\((u∈A/\v∈B)\/(u∈B/\v∈A))))
set_option maxHeartbeats 800000 in
theorem xm {G:Sg V}[Dr G.Adj](d:zN G){c:Z}(j:0< c)(i:c< 1/17)(g:1< Fc V)(e:yD G (c*(Fc V:Z)))(f:xj G (c^4)): ∃ A B:Fs V,Disjoint A B/\A∪B=univ/\#A=#B/\(∀ u∈A,(#(G.nb u∩A): Z)<=6*c^2*(Fc V:Z))/\(∀ v∈B,(#(G.nb v∩B): Z)<=6*c^2*(Fc V:Z))/\(∀ σ∈ya G,A.image σ=A\/A.image σ=B)/\zN (xl G A B)/\yD (xl G A B) (c/2*(Fc V:Z)):=by
 set n:Z:=(Fc V:Z);have bB:0< n:=jo (by omega);have b5:c*n< (G.minDegree:Z):=(by have:Nonempty V:=qo (by omega);obtain ⟨v0⟩:=‹Nonempty V›;rw[<- yl d v0];exact (e.isRobust (by positivity)).lt_degree g v0);obtain ⟨A,_,hI⟩:=Finset.exists_max_image (univ:Fs (Fs V)) (fun S=>xf G S (univ\S)) univ_nonempty;let B:Fs V:=univ\A;have r:Disjoint A B:=qJ;have k:A∪B=univ:=union_sdiff_of_subset (kW _);have b6:((xe G A+xe G B:ℕ): Z)< 2*c^4*n^2:=(by obtain ⟨A0,B0,a4,a5,cf⟩:=f;have af:B0=univ\A0:=(by ext x;simp only[pq,pz,p5];constructor;{intro bn bo;exact qP a4 bo bn};{intro aP;exact (k3 (a5.symm▸pz x)).resolve_left aP});have b7:xf G A0 B0<=xf G A B:=(by rw[af];exact hI A0 (pz A0));have bH:=xi G r k;have bI:=xi G a4 a5;have hj:xe G A+xe G B<=xe G A0+xe G B0:=(by omega);have hg:((xe G A+xe G B:ℕ): Z)<=((xe G A0+xe G B0:ℕ): Z):=(by exact_mod_cast hj);linarith);have h7:∀ (S T:Fs V),Disjoint S T->S∪T=univ->(∀ S',xf G S' (univ\S')<=xf G S T)->∀ v∈S,#(G.nb v∩S)<=#(G.nb v∩T):=by
  intro S T ho q al v a6;let S1:=S.erase v;let T1:=univ\S1;have aF:T=univ\S:=(by ext x;simp only[pq,pz,p5];exact ⟨fun hT hS=>qP ho hS hT,fun c8=>(k3 (q.symm▸pz x)).resolve_left c8⟩);have ag:T1=insert v T:=(by ext x;simp only[T1,S1,aF,pq,pz,p5,pu,pl,not_and];by_cases b8:x=v;{subst b8;simp[a6]};{simp[b8]});have ah:=qP ho a6;have I:xf G S T=#(G.nb v∩T)+∑ a∈S1,#(G.nb a∩T):=(by unfold xf;rw[<- zp _ _ a6]);have J:xf G S1 T1=#(G.nb v∩S)+∑ a∈S1,#(G.nb a∩T):=by
   unfold xf;rw[ag];have aG:∀ a∈S1,#(G.nb a∩insert v T)=#(G.nb a∩T)+if G.Adj a v then 1 else 0:=fun a _=>by
    by_cases H:G.Adj a v
    {
     rw[if_pos H];have b9:=(qb G a v).mpr H;have hC:G.nb a∩insert v T=insert v (G.nb a∩T):=by
      ext x;simp only[pr,pl];exact ⟨by rintro ⟨hx,rfl|hxT⟩ <;> [exact pK rfl;exact pL ⟨hx,hxT⟩],
       by rintro (rfl|⟨hx,hxT⟩) <;> [exact ⟨b9,pK rfl⟩;exact ⟨hx,pL hxT⟩]⟩
     rw[hC,zi (fun h=>ah (ky h).2)]
    }
    {
     rw[if_neg H,p9];congr 1;ext x;simp only[pr,pl]
     exact ⟨by rintro ⟨hx,rfl|hxT⟩ <;> [exact (H ((qb G a x).mp hx)).elim;exact ⟨hx,hxT⟩],
      fun ⟨hx,hxT⟩=>⟨hx,pL hxT⟩⟩
    }
   rw[jj rfl aG,qY,pC];congr 1;rw[jn,kO];congr 1;ext a;simp only[pk,S1,pu,pr,qb];exact ⟨fun ⟨⟨_,haS⟩,H⟩=>⟨H.symm,haS⟩,fun ⟨H,haS⟩=>⟨⟨H.ne',haS⟩,H.symm⟩⟩
  have ca:xf G S1 T1<=xf G S T:=al S1;omega
 have aH:∀ v∈A,#(G.nb v∩A)<=#(G.nb v∩B):=h7 A B r k fun S'=>hI S' (pz S');have aI:∀ v∈B,#(G.nb v∩B)<=#(G.nb v∩A):=h7 B A r.symm (pi A B▸k) fun S'=>by rw[xg G B A];exact hI S' (pz S')
 have hD:(#A:Z)+(#B:Z)=n:=(by have I:#A+#B=Fc V:=(by rw[<- ze r,k,qs]);rw[<- kJ];dsimp only[n];exact_mod_cast I);have hh:∀ S:Fs V,∑ s∈S,G.degree s=#S*G.minDegree:=fun S=>by
  rw[jj rfl (fun s _=>yl d s),jk,pb]
 have N:∀ S T:Fs V,Disjoint S T->S∪T=univ->(#S:Z)+(#T:Z)=n->((xe G S+xe G T:ℕ): Z)< 2*c^4*n^2->n/3<=(#S:Z):=(by intro S T ho q bF bO;by_contra ba;push Not at ba;have I:=xh G ho q;have J:=xh G ho.symm (pi S T▸q);rw[hh S] at I;rw[xg G T S,hh T] at J;have bJ:(#T:Z)*(G.minDegree:Z)<=(#S:Z)*(G.minDegree:Z)+((xe G S+xe G T:ℕ): Z):=(by exact_mod_cast (by omega:#T*G.minDegree<=#S*G.minDegree+(xe G S+xe G T)));have ck:2*c^4< c/3:=(by have:c^3< 1/6:=(by nlinarith [pv c]);nlinarith);nlinarith);have hU:n/3<=(#A:Z):=N A B r k hD b6;have hV:n/3<=(#B:Z):=N B A r.symm (pi A B▸k) (by linarith) (by rwa[pC (xe G B)]);let A':Fs V:=A.filter fun v=>c^2*n<=(#(G.nb v∩A): Z);let B':Fs V:=B.filter fun v=>c^2*n<=(#(G.nb v∩B): Z);have au:(#A':Z)+(#B':Z)< 2*c^2*n:=by
  have h8:∀ S:Fs V,(#(S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z)): Z)*(c^2*n)<=(xe G S:Z):=fun S=>by
   unfold xe;rw[Nat.cast_sum]
   calc
    (#(S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z)): Z)*(c^2*n) =∑ _v∈S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z),(c^2*n):=by rw[jk,kF]
    _<=∑ v∈S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z),(#(G.nb v∩S): Z):=zR fun v hv=>(kh hv).2
    _<=∑ v∈S,(#(G.nb v∩S): Z):=qu (kn _ _) (fun _ _ _=>j3 _)
  have bD:=h8 A;have hB'sum:=h8 B;have cb:(xe G A:Z)+(xe G B:Z)< 2*c^4*n^2:=(by exact_mod_cast b6);exact lt_of_mul_lt_mul_right (by nlinarith:((#A':Z)+(#B':Z))*(c^2*n)< (2*c^2*n)*(c^2*n)) (by positivity)
 have h9:∀ S:Fs V,n/3<=(#S:Z)->(#(S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z)): Z)< 2*c^2*n->(S\S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z)).Nonempty:=fun S hS3 hS'=>by
  rw[<- py,zw (kn _ _)];have cl:2*c^2< 1/3:=(by nlinarith);have ba:#(S.filter fun v=>c^2*n<=(#(G.nb v∩S): Z))< #S:=(Nat.cast_lt (α:=Z)).mp (by nlinarith);omega
 have hp:(B\B').Nonempty:=h9 B hV (by linarith [j3 (α:=Z) (#A')]);have o:∀ σ∈ya G,(5*c^2*n< (#(A∩A.image σ): Z)\/5*c^2*n< (#(B∩B.image σ): Z))->(5*c^2*n< (#(A∩B.image σ): Z)\/5*c^2*n< (#(B∩A.image σ): Z))->False:=by
  intro σ m aQ aR;let At:Fs V:=A\A';let Bt:Fs V:=B\B';let X:Fs V:=(At∩At.image σ)∪(Bt∩Bt.image σ);let Y:Fs V:=(At∩Bt.image σ)∪(Bt∩At.image σ);let U:Fs V:=univ\(X∪Y);have p:∀ (P P' Q Q' W:Fs V),(P\P')∩(Q\Q').image σ⊆W->5*c^2*n< (#(P∩Q.image σ): Z)->(#P':Z)+(#Q':Z)< 4*c^2*n->W.Nonempty:=by
   intro P P' Q Q' W aS co bP;have K:P∩Q.image σ⊆((P\P')∩(Q\Q').image σ)∪P'∪Q'.image σ:=fun x hx=>by
    rcases ky hx with ⟨bT,aX⟩;by_cases av:x∈P';{exact jW _ (jG _ av)};{rcases kz aX with ⟨y,bU,rfl⟩;by_cases aw:y∈Q';{exact jG _ (ki ⟨y,aw,rfl⟩)};{exact jW _ (jW _ (kg ⟨kf ⟨bT,av⟩,ki ⟨y,kf ⟨bU,aw⟩,rfl⟩⟩))}}
   have hj:#(P∩Q.image σ)<=#W+#P'+#Q':=(by have I:=(k8 K).trans ((kl _ _).trans (zr (kl _ _) _));rw[qU _ σ.injective] at I;have J:=k8 aS;omega);have hg:(#(P∩Q.image σ): Z)<=(#W:Z)+(#P':Z)+(#Q':Z):=(by exact_mod_cast hj);exact kU (j5 (by linarith:(0:Z)< (#W:Z)))
  have hX:X.Nonempty:=(by rcases aQ with h|h;{exact p A A' A A' X jd h (by linarith [j3 (α:=Z) (#B')])};{exact p B B' B B' X zJ h (by linarith [j3 (α:=Z) (#A')])});have hY:Y.Nonempty:=(by rcases aR with h|h;{exact p A A' B B' Y jd h (by linarith)};{exact p B B' A A' Y zJ h (by linarith)});have hE:Disjoint At Bt:=ke kA kA r;have aJ:Disjoint X Y:=(by rw[zo];intro x hA am;have ha:Disjoint (At.image σ) (Bt.image σ):=(by rw[zo];intro z bQ bR;rcases kz bQ with ⟨y1,hJ,rfl⟩;rcases kz bR with ⟨y2,hK,hC⟩;exact qP hE hJ ((σ.injective hC.symm)▸hK));simp only[X,Y,ps,pr] at hA am;rcases hA with ⟨I,J⟩|⟨I,J⟩ <;> rcases am with ⟨h3,h4⟩|⟨h3,h4⟩;{exact qP ha J h4};{exact qP hE I h3};{exact qP hE h3 I};{exact qP ha h4 J});have aK:Disjoint X U:=(by rw[zo];intro x hA a7;exact (kx a7).2 (jW _ hA));have aL:Disjoint U Y:=(by rw[zo];intro x a7 am;exact (kx a7).2 (jG _ am));have hm:X∪U∪Y=univ:=(by ext x;simp only[U,ps,pq,pz,p5,p8];tauto);have hM:(#U:Z)<=c*n:=(by have K:U⊆A'∪B'∪A'.image σ∪B'.image σ:=(by intro x a7;have O:x∉X∪Y:=(kx a7).2;by_cases ax:x∈A';{exact jW _ (jW _ (jW _ ax))};by_cases ay:x∈B';{exact jW _ (jW _ (jG _ ay))};by_cases hN:x∈A'.image σ;{exact jW _ (jG _ hN)};by_cases hO:x∈B'.image σ;{exact jG _ hO};exfalso;have hF:x∈At\/x∈Bt:=(by rcases k3 (k.symm▸pz x) with h|h;{exact pK (kf ⟨h,ax⟩)};{exact pL (kf ⟨h,ay⟩)});have hG:x∈At.image σ\/x∈Bt.image σ:=(by rcases k3 (k.symm▸pz (σ⁻¹ x)) with h|h;{left;refine ki ⟨σ⁻¹ x,kf ⟨h,fun h'=>hN ?_⟩,σ.apply_symm_apply x⟩;exact ki ⟨σ⁻¹ x,h',σ.apply_symm_apply x⟩};{right;refine ki ⟨σ⁻¹ x,kf ⟨h,fun h'=>hO ?_⟩,σ.apply_symm_apply x⟩;exact ki ⟨σ⁻¹ x,h',σ.apply_symm_apply x⟩});rcases hF with I|I <;> rcases hG with J|J;{exact O (jW _ (jW _ (kg ⟨I,J⟩)))};{exact O (jG _ (jW _ (kg ⟨I,J⟩)))};{exact O (jG _ (jG _ (kg ⟨I,J⟩)))};{exact O (jW _ (jG _ (kg ⟨I,J⟩)))});have hj:#U<=#A'+#B'+#(A'.image σ)+#(B'.image σ):=(k8 K).trans ((kl _ _).trans (zr ((kl _ _).trans (zr (kl _ _) _)) _));rw[qU _ σ.injective,qU _ σ.injective] at hj;have hg:(#U:Z)<=2*((#A':Z)+(#B':Z)):=(by have:#U<=2*(#A'+#B'):=(by omega);exact_mod_cast this);have cm:4*c^2<=c:=(by nlinarith);nlinarith);have hb:∀ v∈At,(#(G.nb v∩A): Z)< c^2*n:=(by intro v hv;have I:=(kx hv).1;have J:v∉A':=(kx hv).2;by_contra hq;push Not at hq;exact J (jS ⟨I,hq⟩));have hc:∀ v∈Bt,(#(G.nb v∩B): Z)< c^2*n:=(by intro v hv;have I:v∈B:=(kx hv).1;have J:v∉B':=(kx hv).2;by_contra hq;push Not at hq;exact J (jS ⟨I,hq⟩));have hd:∀ v∈At.image σ,(#(G.nb v∩A.image σ): Z)< c^2*n:=(by intro v hv;rcases kz hv with ⟨w,hw,rfl⟩;rw[yn m w A];exact hb w hw);have he:∀ v∈Bt.image σ,(#(G.nb v∩B.image σ): Z)< c^2*n:=(by intro v hv;rcases kz hv with ⟨w,hw,rfl⟩;rw[yn m w B];exact hc w hw);have cc:2*c^2*n<=c*n:=(by nlinarith);have F:∀ (x:V) (T S1 S2:Fs V),G.nb x∩T⊆(G.nb x∩S1)∪(G.nb x∩S2)->(#(G.nb x∩S1): Z)< c^2*n->(#(G.nb x∩S2): Z)< c^2*n->(#(G.nb x∩T): Z)<=c*n:=fun x T S1 S2 K I J=>by
   have hg:(#(G.nb x∩T): Z)<=(#(G.nb x∩S1): Z)+(#(G.nb x∩S2): Z):=(by exact_mod_cast (k8 K).trans (kl _ _));linarith
  refine e X U Y hX hY aK aJ aL hm hM ?_ ?_;{intro x hx;rcases k3 hx with hF|hG;{rcases ky hF with ⟨bt,ao⟩;refine F x Y A (A.image σ) ?_ (hb x bt) (hd x ao);intro y hy;rcases ky hy with ⟨ab,aY⟩;rcases k3 aY with hJ|hK;{exact jW _ (kg ⟨ab,kA (ky hJ).1⟩)};{exact jG _ (kg ⟨ab,zL kA (ky hK).2⟩)}};{rcases ky hG with ⟨bu,ap⟩;refine F x Y B (B.image σ) ?_ (hc x bu) (he x ap);intro y hy;rcases ky hy with ⟨ab,aY⟩;rcases k3 aY with hJ|hK;{exact jG _ (kg ⟨ab,zL kA (ky hJ).2⟩)};{exact jW _ (kg ⟨ab,kA (ky hK).1⟩)}}};{intro y hy;rcases k3 hy with hJ|hK;{rcases ky hJ with ⟨bv,aq⟩;refine F y X A (B.image σ) ?_ (hb y bv) (he y aq);intro x hx;rcases ky hx with ⟨ac,hA⟩;rcases k3 hA with hF|hG;{exact jW _ (kg ⟨ac,kA (ky hF).1⟩)};{exact jG _ (kg ⟨ac,zL kA (ky hG).2⟩)}};{rcases ky hK with ⟨bw,ar⟩;refine F y X B (A.image σ) ?_ (hc y bw) (hd y ar);intro x hx;rcases ky hx with ⟨ac,hA⟩;rcases k3 hA with hF|hG;{exact jG _ (kg ⟨ac,zL kA (ky hF).2⟩)};{exact jW _ (kg ⟨ac,kA (ky hG).1⟩)}}}
 have R:∀ (S T:Fs V),S∪T=univ->(T\T.filter fun v=>c^2*n<=(#(G.nb v∩T): Z)).Nonempty->(∀ v∈S,#(G.nb v∩S)<=#(G.nb v∩T))->(∀ σ∈ya G,5*c^2*n< (#(S∩S.image σ): Z)->5*c^2*n< (#(S∩T.image σ): Z)->False)->∀ v∈S,(#(G.nb v∩S): Z)<=6*c^2*n:=by
  intro S T q a8 aU bp v a6;by_contra aM;push Not at aM;obtain ⟨w,hw⟩:=a8;have bb:(#(G.nb w∩T): Z)< c^2*n:=(by by_contra hq;push Not at hq;exact (kx hw).2 (jS ⟨(kx hw).1,hq⟩));obtain ⟨σ,m,bk⟩:=yg d v w;have hr:∀ Q:Fs V,6*c^2*n< (#(G.nb v∩Q): Z)->5*c^2*n< (#(S∩Q.image σ): Z):=fun Q hQ=>by
   have K:(G.nb v∩Q).image σ⊆(S∩Q.image σ)∪(G.nb w∩T):=fun x hx=>by
    rcases kz hx with ⟨u,hu,rfl⟩;have bK:σ u∈G.nb w:=(by rw[<- bk,yh m v];exact ki ⟨u,(ky hu).1,rfl⟩);rcases k3 (q.symm▸pz (σ u)) with hS' | bX;{exact jW _ (kg ⟨hS',ki ⟨u,(ky hu).2,rfl⟩⟩)};{exact jG _ (kg ⟨bK,bX⟩)}
   have hj:#(G.nb v∩Q)<=#(S∩Q.image σ)+#(G.nb w∩T):=(by rw[<- qU _ σ.injective];exact (k8 K).trans (kl _ _));have hg:(#(G.nb v∩Q): Z)<=(#(S∩Q.image σ): Z)+(#(G.nb w∩T): Z):=(by exact_mod_cast hj);linarith
  have hZ:6*c^2*n< (#(G.nb v∩T): Z):=jX aM (j4 (aU v a6));exact bp σ m (hr S aM) (hr T hZ)
 have l:∀ v∈A,(#(G.nb v∩A): Z)<=6*c^2*n:=R A B k hp aH fun σ m I J=>o σ m (pK I) (pK J);have hs:(A\A').Nonempty:=h9 A hU (by linarith [j3 (α:=Z) (#B')]);have t:∀ v∈B,(#(G.nb v∩B): Z)<=6*c^2*n:=R B A (pi A B▸k) hs aI fun σ m I J=>o σ m (pL I) (pL J);have L:∀ (C C' D D':Fs V),Disjoint C C'->C∪C'=univ->Disjoint D D'->D∪D'=univ->(∀ u∈C,(#(G.nb u∩C): Z)<=6*c^2*n)->(∀ u∈D,(#(G.nb u∩D): Z)<=6*c^2*n)->∀ σ∈ya G,(C∩D.image σ).Nonempty->5*c^2*n< (#(C'∩D'.image σ): Z):=(by intro C C' D D' ch aV ci aW a9 aa σ m bS;obtain ⟨v,hv⟩:=bS;rcases ky hv with ⟨bY,aZ⟩;rcases kz aZ with ⟨w,bZ,rfl⟩;have I:(#(G.nb (σ w)∩D.image σ): Z)<=6*c^2*n:=(by rw[yn m w D];exact aa w bZ);have J:(#(G.nb (σ w)∩C): Z)<=6*c^2*n:=a9 (σ w) bY;have K:G.nb (σ w)⊆(G.nb (σ w)∩C)∪(G.nb (σ w)∩D.image σ)∪(C'∩D'.image σ):=(by intro x hx;by_cases bc:x∈C;{exact jW _ (jW _ (kg ⟨hx,bc⟩))};{have bd:x∈C':=(k3 (aV.symm▸pz x)).resolve_left bc;by_cases be:x∈D.image σ;{exact jW _ (jG _ (kg ⟨hx,be⟩))};{have bf:x∈D'.image σ:=(by have bg:σ⁻¹ x∈D\/σ⁻¹ x∈D':=k3 (aW.symm▸pz _);rcases bg with h|h;{exact (be (ki ⟨σ⁻¹ x,h,σ.apply_symm_apply x⟩)).elim};{exact ki ⟨σ⁻¹ x,h,σ.apply_symm_apply x⟩});exact jG _ (kg ⟨bd,bf⟩)}});have hj:G.degree (σ w)<=#(G.nb (σ w)∩C)+#(G.nb (σ w)∩D.image σ)+#(C'∩D'.image σ):=(by rw[<- qa];exact (k8 K).trans ((kl _ _).trans (zr (kl _ _) _)));have hg:(G.minDegree:Z)<=(#(G.nb (σ w)∩C): Z)+(#(G.nb (σ w)∩D.image σ): Z)+(#(C'∩D'.image σ): Z):=(by rw[<- yl d (σ w)];exact_mod_cast hj);have cn:17*c^2< c:=(by nlinarith);nlinarith);have E:∀ σ∈ya G,A.image σ=A\/A.image σ=B:=by
  intro σ m;have hf:¬ ((A∩A.image σ).Nonempty/\(A∩B.image σ).Nonempty):=(by rintro ⟨I,J⟩;have aN:5*c^2*n< (#(B∩B.image σ): Z):=L A B A B r k r k l l σ m I;have bL:5*c^2*n< (#(B∩A.image σ): Z):=L A B B A r k r.symm (pi A B▸k) l t σ m J;exact o σ m (pL aN) (pL bL));have h6:¬ ((B∩A.image σ).Nonempty/\(B∩B.image σ).Nonempty):=(by rintro ⟨I,J⟩;have bh:5*c^2*n< (#(A∩B.image σ): Z):=L B A A B r.symm (pi A B▸k) r k t l σ m I;have bi:5*c^2*n< (#(A∩A.image σ): Z):=L B A B A r.symm (pi A B▸k) r.symm (pi A B▸k) t t σ m J;exact o σ m (pK bi) (pK bh));have a1:A.Nonempty:=(by rw[<- py];have:(0:Z)< (#A:Z):=(by linarith);exact_mod_cast this);have az:B.Nonempty:=(by rw[<- py];have:(0:Z)< (#B:Z):=(by linarith);exact_mod_cast this);have hi:∀ S T:Fs V,S∪T=univ->S∩B.image σ=∅->T∩A.image σ=∅->A.image σ=S:=fun S T q hSB hTA=>by
   ext x;constructor;{intro hx;rcases k3 (q.symm▸pz x) with a2|hxT;{exact a2};{exfalso;have:x∈T∩A.image σ:=kg ⟨hxT,hx⟩;rw[hTA] at this;exact kC _ this}};{intro a2;rcases k3 (k.symm▸pz (σ⁻¹ x)) with c0|c1;{exact ki ⟨σ⁻¹ x,c0,σ.apply_symm_apply x⟩};{exfalso;have:x∈S∩B.image σ:=kg ⟨a2,ki ⟨σ⁻¹ x,c1,σ.apply_symm_apply x⟩⟩;rw[hSB] at this;exact kC _ this}}
  obtain ⟨a0,ak⟩:=a1;rcases k3 (k.symm▸pz (σ a0)) with b1|b2;{left;have I:(A∩A.image σ).Nonempty:=⟨σ a0,kg ⟨b1,ki ⟨a0,ak,rfl⟩⟩⟩;have ai:(B∩B.image σ).Nonempty:=kU (j5 (lt_of_le_of_lt (by positivity) (L A B A B r k r k l l σ m I)));exact hi A B k (q6 fun J=>hf ⟨I,J⟩) (q6 fun J=>h6 ⟨J,ai⟩)};{right;have I:(B∩A.image σ).Nonempty:=⟨σ a0,kg ⟨b2,ki ⟨a0,ak,rfl⟩⟩⟩;have aj:(A∩B.image σ).Nonempty:=kU (j5 (lt_of_le_of_lt (by positivity) (L B A A B r.symm (pi A B▸k) r k t l σ m I)));exact hi B A (pi A B▸k) (q6 fun J=>h6 ⟨I,J⟩) (q6 fun J=>hf ⟨J,aj⟩)}
 have hn:#A=#B:=(by have a1:A.Nonempty:=(by rw[<- py];have:(0:Z)< (#A:Z):=(by linarith);exact_mod_cast this);have az:B.Nonempty:=(by rw[<- py];have:(0:Z)< (#B:Z):=(by linarith);exact_mod_cast this);obtain ⟨a0,ak⟩:=a1;obtain ⟨b0,bN⟩:=az;obtain ⟨σ,m,bl⟩:=yg d a0 b0;rcases E σ m with hW|h5;{exfalso;have bM:b0∈A:=hW▸ki ⟨a0,ak,bl⟩;exact qP r bM bN};{rw[<- h5,qU _ σ.injective]});have aO:∀ σ∈ya G,(A.image σ=A/\B.image σ=B)\/(A.image σ=B/\B.image σ=A):=(by intro σ m;have hR:∀ S T:Fs V,Disjoint S T->S∪T=univ->A.image σ=S->B.image σ=T:=(by intro S T ho q bq;ext x;constructor;{intro hx;rcases kz hx with ⟨b,c2,rfl⟩;rcases k3 (q.symm▸pz (σ b)) with hS|hT;{exfalso;rw[<- bq] at hS;rcases kz hS with ⟨a,c4,hC⟩;exact qP r c4 ((σ.injective hC)▸c2)};{exact hT}};{intro hxT;rcases k3 (k.symm▸pz (σ⁻¹ x)) with c5|c6;{exfalso;have a2:x∈S:=bq▸ki ⟨σ⁻¹ x,c5,σ.apply_symm_apply x⟩;exact qP ho a2 hxT};{exact ki ⟨σ⁻¹ x,c6,σ.apply_symm_apply x⟩}});rcases E σ m with hW|h5;{exact pK ⟨hW,hR A B r k hW⟩};{exact pL ⟨h5,hR B A r.symm (pi A B▸k) h5⟩});have ht:zN (xl G A B):=by
  intro u v;obtain ⟨σ,m,bm⟩:=yg d u v
  refine ⟨{
   toEquiv:=σ
   map_rel_iff':=fun {x y}=>?_
  },bm⟩
  change (G.Adj (σ x) (σ y)/\((σ x∈A/\σ y∈B)\/(σ x∈B/\σ y∈A)))<->(G.Adj x y/\((x∈A/\y∈B)\/(x∈B/\y∈A)));have H:=yb.mp m x y;have M:∀ (S T:Fs V),S.image σ=T->∀ z,σ z∈T<->z∈S:=fun S T ho z=>by
   rw[<- ho];exact ⟨fun h=>by rcases kz h with ⟨w,hw,hC⟩;exact (σ.injective hC)▸hw,
    fun h=>ki ⟨z,h,rfl⟩⟩
  rcases aO σ m with ⟨hW,aN⟩|⟨h5,b3⟩;{simp only[H,M A A hW,M B B aN]};{simp only[H,M B A b3,M A B h5,or_comm]}
 have hH:yD (xl G A B) (c/2*n):=by
  intro X U Y hX hY aK aJ aL hm hM br bs;have cd:6*c^2*n<=c/2*n:=(by nlinarith);have hz:∀ z (S:Fs V),(#((xl G A B).nb z∩S): Z)<=c/2*n->(#(G.nb z∩S): Z)<=c*n:=fun z S hS=>by
   have a3:∀ (P:Fs V),(∀ w∈G.nb z\P,(xl G A B).Adj z w)->(#(G.nb z∩P): Z)<=6*c^2*n->(#(G.nb z∩S): Z)<=c*n:=fun P hP hPs=>by
    have K:G.nb z∩S⊆((xl G A B).nb z∩S)∪(G.nb z∩P):=fun w hw=>by
     rcases ky hw with ⟨bx,c7⟩;by_cases bj:w∈P;{exact jG _ (kg ⟨bx,bj⟩)};{exact jW _ (kg ⟨(qb _ _ _).mpr (hP w (kf ⟨bx,bj⟩)),c7⟩)}
    have hg:(#(G.nb z∩S): Z)<=(#((xl G A B).nb z∩S): Z)+(#(G.nb z∩P): Z):=(by exact_mod_cast (k8 K).trans (kl _ _));linarith
   rcases k3 (k.symm▸pz z) with bz|bA;{exact a3 A (fun w hw=>⟨(qb G z w).mp (kx hw).1,pK ⟨bz,(k3 (k.symm▸pz w)).resolve_left (kx hw).2⟩⟩) (l z bz)};{exact a3 B (fun w hw=>⟨(qb G z w).mp (kx hw).1,pL ⟨bA,(k3 (k.symm▸pz w)).resolve_right (kx hw).2⟩⟩) (t z bA)}
  exact e X U Y hX hY aK aJ aL hm (by linarith) (fun x hx=>hz x Y (br x hx)) (fun y hy=>hz y X (bs y hy))
 exact ⟨A,B,r,k,hn,l,t,E,ht,hH⟩
lemma xn (G:Sg V)[Dr G.Adj](A B:Fs V): #(G.interedges A B)=xf G A B:=by
 unfold xf;rw[SimpleGraph.interedges,Rel.interedges_eq_biUnion,k9];{refine jj rfl fun a _=>?_;rw[card_map];congr 1;ext b;simp[qb,pE]};{intro h _ i _ f;dsimp only[Function.onFun];rw[zo];intro p d e;simp only[mem_map,Function.Embedding.coeFn_mk] at d e;rcases d with ⟨j,_,rfl⟩;rcases e with ⟨k,_,g⟩;exact f (p4 Prod.fst g).symm}
lemma xo (G:Sg V)[Dr G.Adj](A B:Fs V): (G.edgeDensity A B:Z)=(xf G A B:Z)/((#A:Z)*(#B:Z)):=by
 rw[SimpleGraph.edgeDensity,Rel.edgeDensity];push_cast;rw[show #(Rel.interedges G.Adj A B)=xf G A B from xn G A B]
lemma edgeDensity_nonneg' (G:Sg V)[Dr G.Adj](A B:Fs V): (0:Z)<=(G.edgeDensity A B:Z):=by
 rw[xo];positivity
lemma edgeDensity_le_one' (G:Sg V)[Dr G.Adj](A B:Fs V): (G.edgeDensity A B:Z)<=1:=by
 rw[xo];by_cases e:(#A:Z)*(#B:Z)=0;{rw[e,div_zero];norm_num}
 {
  have b:0< (#A:Z)*(#B:Z):=lt_of_le_of_ne (by positivity) (Ne.symm e);rw[div_le_one b];have d:xf G A B<=#A*#B:=by
   unfold xf
   calc
    ∑ a∈A,#(G.nb a∩B)<=∑ f∈A,#B:=zR fun _ _=>k8 zI
    _=#A*#B:=by rw[jk,pb]
  exact_mod_cast d
 }
lemma xr {G:Sg V}[Dr G.Adj]{i:Z}{A B X Y:Fs V}(a:G.IsUniform i A B)(j:i< (G.edgeDensity A B:Z))(b:X⊆A)(d:Y⊆B)(e:(#A:Z)*i<=(#X:Z))(f:(#B:Z)*i<=(#Y:Z))(g:X.Nonempty)(h:Y.Nonempty): ∃ x∈X,∃ y∈Y,G.Adj x y:=by
 have m:=a b d e f;rw[abs_lt] at m;have p:(0:Z)< (G.edgeDensity X Y:Z):=(by linarith);rw[xo] at p;have l:(0:Z)< (#X:Z)*(#Y:Z):=pH (jo g.card_pos) (jo h.card_pos);have n:(0:Z)< (xf G X Y:Z):=(by by_contra q;push Not at q;have t:(xf G X Y:Z)/((#X:Z)*(#Y:Z))<=0:=div_nonpos_of_nonpos_of_nonneg q l.le;linarith);have k:0< xf G X Y:=j5 n;unfold xf at k;obtain ⟨x,u,o⟩:=Finset.exists_ne_zero_of_sum_ne_zero k.ne';obtain ⟨y,v⟩:=kU (z5 o);rcases ky v with ⟨r,s⟩;exact ⟨x,u,y,s,(qb G x y).mp r⟩
lemma xt {G:Sg V}[Dr G.Adj]{d:Z}{A B Y:Fs V}(b:G.IsUniform d A B)(f:A.Nonempty)(e:Y⊆B)(g:(#B:Z)*d<=(#Y:Z))(h:Y.Nonempty): (#(A.filter fun a=>(#(G.nb a∩Y): Z)<=((G.edgeDensity A B:Z)-d)*(#Y:Z)): Z)< (#A:Z)*d:=by
 set X:=A.filter fun a=>(#(G.nb a∩Y): Z)<=((G.edgeDensity A B:Z)-d)*(#Y:Z);by_contra j;push Not at j;have i:=b.pos;have k:(0:Z)< (#X:Z):=jX (pH (jo f.card_pos) i) j;have l:(0:Z)< (#Y:Z):=jo h.card_pos;have m:=b (kn _ _) e j g;rw[abs_lt] at m;have n:(G.edgeDensity X Y:Z)<=(G.edgeDensity A B:Z)-d:=by
  rw[xo,pc (pH k l)];unfold xf;rw[Nat.cast_sum]
  calc
   ∑ a∈X,(#(G.nb a∩Y): Z) <=∑ o∈X,(((G.edgeDensity A B:Z)-d)*(#Y:Z)):=zR fun a ha=>(kh ha).2
   _=((G.edgeDensity A B:Z)-d)*((#X:Z)*(#Y:Z)):=by rw[jk,kF];ring
 linarith
lemma xu {G:Sg V}[Dr G.Adj]{d:Z}{A B Y:Fs V}(b:G.IsUniform d A B)(f:A.Nonempty)(e:Y⊆B)(g:(#B:Z)*d<=(#Y:Z))(h:Y.Nonempty): (#(A.filter fun a=>((G.edgeDensity A B:Z)+d)*(#Y:Z)<=(#(G.nb a∩Y): Z)): Z)< (#A:Z)*d:=by
 set X:=A.filter fun a=>((G.edgeDensity A B:Z)+d)*(#Y:Z)<=(#(G.nb a∩Y): Z);by_contra j;push Not at j;have i:=b.pos;have k:(0:Z)< (#X:Z):=jX (pH (jo f.card_pos) i) j;have l:(0:Z)< (#Y:Z):=jo h.card_pos;have m:=b (kn _ _) e j g;rw[abs_lt] at m;have n:(G.edgeDensity A B:Z)+d<=(G.edgeDensity X Y:Z):=by
  rw[xo G X Y,pd (pH k l)];unfold xf;rw[Nat.cast_sum]
  calc
   ((G.edgeDensity A B:Z)+d)*((#X:Z)*(#Y:Z)) =∑ o∈X,(((G.edgeDensity A B:Z)+d)*(#Y:Z)):=by rw[jk,kF];ring
   _<=∑ a∈X,(#(G.nb a∩Y): Z):=zR fun a ha=>(kh ha).2
 linarith
omit [Ft V] [De V] in
lemma xv {G:Sg V}[Dr G.Adj]{a g:Z}{A B h i:Fs V}(b:G.IsUniform a A B)(f:0< g)(m:g<=1)(j:a<=g)(d:h⊆A)(e:i⊆B)(k:g*(#A:Z)<=(#h:Z))(l:g*(#B:Z)<=(#i:Z)): G.IsUniform (2*a/g) h i/\|(G.edgeDensity h i:Z)-(G.edgeDensity A B:Z)| < a:=by
 have u:0< a:=b.pos;have o:(#A:Z)*a<=(#h:Z):=(by nlinarith);have p:(#B:Z)*a<=(#i:Z):=(by nlinarith);have q:=b d e o p;refine ⟨?_,q⟩;intro X z Y C v w;have r:(#A:Z)*a<=(#X:Z):=(by have x:(#A:Z)*(2*a)<=(#h:Z)*(2*a/g):=(by rw[mul_div_assoc',pd f];nlinarith);linarith);have s:(#B:Z)*a<=(#Y:Z):=(by have x:(#B:Z)*(2*a)<=(#i:Z)*(2*a/g):=(by rw[mul_div_assoc',pd f];nlinarith);linarith);have y:=b (z.trans d) (C.trans e) r s;have t:|(G.edgeDensity X Y:Z)-(G.edgeDensity h i:Z)| < 2*a:=(by have:=abs_sub_le (G.edgeDensity X Y:Z) (G.edgeDensity A B:Z) (G.edgeDensity h i:Z);rw[abs_sub_comm (G.edgeDensity A B:Z)] at this;linarith);have n:2*a<=2*a/g:=(by rw[pd f];nlinarith);exact t.trans_le n
def xw (G:Sg V)[Dr G.Adj](ε d:Z)(A B:Fs V): Prop:=G.IsUniform ε A B/\(∀ a∈A,d*(#B:Z)<=(#(G.nb a∩B): Z))/\(∀ b∈B,d*(#A:Z)<=(#(G.nb b∩A): Z))
lemma xw.symm {G:Sg V}[Dr G.Adj]{ε d:Z}{A B:Fs V}(h:xw G ε d A B): xw G ε d B A:=⟨h.1.symm,h.2.2,h.2.1⟩
lemma xw.mono {G:Sg V}[Dr G.Adj]{ε ε' d d':Z}{A B:Fs V}(h:xw G ε d A B)(hε:ε<=ε')(hd:d'<=d): xw G ε' d' A B:=⟨h.1.mono hε,fun a ha=>(qB hd (j3 _)).trans (h.2.1 a ha),fun b hb=>(qB hd (j3 _)).trans (h.2.2 b hb)⟩
lemma xw.le_edgeDensity {G:Sg V}[Dr G.Adj]{b d:Z}{A B:Fs V}(h:xw G b d A B)(e:A.Nonempty)(f:B.Nonempty): d<=(G.edgeDensity A B:Z):=by
 rw[xo,pd (pH (jo e.card_pos) (jo f.card_pos))];unfold xf;rw[Nat.cast_sum]
 calc
  d*((#A:Z)*(#B:Z))=∑ g∈A,(d*(#B:Z)):=by rw[jk,kF];ring
  _<=∑ a∈A,(#(G.nb a∩B): Z):=zR h.2.1
lemma xx {G:Sg V}[Dr G.Adj]{j d e:Z}(p:0< j)(r:0< d)(s:d<=1)(n:0< e)(o:e< 1/2)(l:2*j<=e){A B:Fs V}{m:ℕ}(g:#A=m)(i:#B=m)(k:xw G j d A B)(t:(m:Z)*(1-d/4)^(Nat.floor (e*(m:Z))) < (2:Z)^(-(Nat.ceil (e*d*(m:Z)/16): ℤ)))(f:16/(e*d)<=(m:Z)): ∃ A' B':Fs V,A'⊆A/\B'⊆B/\#A'=Nat.floor (e*(m:Z))/\#B'=Nat.floor (e*(m:Z))/\(∀ a∈A,e*d*(m:Z)/16<=(#(G.nb a∩B'): Z))/\(∀ b∈B,e*d*(m:Z)/16<=(#(G.nb b∩A'): Z))/\(∀ A1 B1:Fs V,A'⊆A1->A1⊆A->B'⊆B1->B1⊆B->xw G (4*j/e) (e*d/16) A1 B1):=by
 have T:(0:Z)< (m:Z):=jX (by positivity) f;set q:=Nat.floor (e*(m:Z));set L:=Nat.ceil (e*d*(m:Z)/16);have hh:q<=m:=(by have h1:(q:Z)<=e*(m:Z):=kt (by positivity);have U:(q:Z)<=(m:Z):=(by nlinarith);exact_mod_cast U);have hw:(L:Z)<=d*(m:Z)/2:=(by have h1:(L:Z)< e*d*(m:Z)/16+1:=zx (by positivity);have U:(1:Z)<=e*d*(m:Z)/16:=(by have:16<=(m:Z)*(e*d):=(pc (by positivity)).mp f;linarith);nlinarith);have u:∀ (X Y:Fs V),#X=m->#Y=m->(∀ y∈Y,d*(#X:Z)<=(#(G.nb y∩X): Z))->∃ X':Fs V,X'⊆X/\#X'=q/\∀ y∈Y,e*d*(m:Z)/16<=(#(G.nb y∩X'): Z):=by
  intro X Y w h9 hf;obtain ⟨hD,hE,hp,hq,_,hr⟩:=yB X Y (fun x y=>G.Adj x y) (fun S x=>x∉S) (fun _ _ h=>h) q L (c:=d/2) (by linarith) (by linarith) (M:=(m:Z)) T (by rw[w])
   (by
    intro S hF _ y hg hG;have W:S.filter (fun x=>G.Adj x y)=G.nb y∩S:=(by ext x;simp[qb,pF,pE]);have hy:(#(G.nb y∩S): Z)< (L:Z):=(by rw[<- W];exact_mod_cast hG);have hz:Disjoint (G.nb y∩S) (X.filter fun x=>x∉S/\G.Adj x y):=(by rw[zo];intro x h1 U;exact (kh U).2.1 (ky h1).2);have hd:G.nb y∩X⊆(G.nb y∩S)∪(X.filter fun x=>x∉S/\G.Adj x y):=(by intro x hx;rcases ky hx with ⟨hu,hJ⟩;by_cases hi:x∈S;{exact jW _ (kg ⟨hu,hi⟩)};{exact jG _ (jS ⟨hJ,hi,((qb G y x).mp hu).symm⟩)});have K:#(G.nb y∩X)<=#(G.nb y∩S)+#(X.filter fun x=>x∉S/\G.Adj x y):=(k8 hd).trans (kl _ _);have hb:(#(G.nb y∩X): Z)<=(#(G.nb y∩S): Z)+(#(X.filter fun x=>x∉S/\G.Adj x y): Z):=(by exact_mod_cast K);have hj:=hf y hg;rw[w] at hj
    linarith)
   (by
    rw[h9];have h1:1-(d/2)/2=1-d/4:=(by ring);rw[h1]
    exact t)
  let X0:=hD.tf;have H:X0⊆X:=fun x hx=>hq x (qd hx);have hk:#X0<=q:=(by rw[qj hE];exact hp);have N:q-#X0<=#(X\X0):=(by rw[zw H,w];omega);obtain ⟨hs,v,F⟩:=zl N;let X':=X0∪hs;have D:Disjoint X0 hs:=qx v qJ;refine ⟨X',k6 H (v.trans kA),?_,?_⟩;{rw[ze D,F];omega};{intro y hg;have h0:=hr y hg;have E:X0.filter (fun x=>G.Adj x y)⊆G.nb y∩X':=(by intro x hx;rcases kh hx with ⟨hK,hv⟩;exact kg ⟨(qb G y x).mpr hv.symm,jW _ hK⟩);have K:L<=#(G.nb y∩X'):=h0.trans (k8 E);have hb:(L:Z)<=(#(G.nb y∩X'): Z):=(by exact_mod_cast K);exact (kP _).trans hb}
 obtain ⟨A',h7,z,I⟩:=u A B g i k.2.2;obtain ⟨B',h8,C,J⟩:=u B A i g k.2.1;refine ⟨A',B',h7,h8,z,C,J,I,?_⟩;intro A1 B1 O P Q R;have hl:(e/2)*(m:Z)<=(q:Z):=(by have h1:e*(m:Z)-1< (q:Z):=zq _;have U:(2:Z)<=e*(m:Z):=(by have h3:16<=(m:Z)*(e*d):=(pc (by positivity)).mp f;nlinarith);linarith);have h4:(e/2)*(#A:Z)<=(#A1:Z):=(by rw[g];have K:(q:Z)<=(#A1:Z):=(by rw[<- z];exact j4 (k8 O));linarith);have h5:(e/2)*(#B:Z)<=(#B1:Z):=(by rw[i];have K:(q:Z)<=(#B1:Z):=(by rw[<- C];exact j4 (k8 Q));linarith);have h6:j<=e/2:=(by linarith)
 have hn:=(xv k.1 (by positivity:0< e/2) (by linarith) h6
  P R h4 h5).1
 have ho:2*j/(e/2)=4*j/e:=(by ring);rw[ho] at hn;refine ⟨hn,?_,?_⟩;{intro a hH;have h1:=J a (P hH);have U:#(G.nb a∩B')<=#(G.nb a∩B1):=k8 (qV Q);have hA:(#(G.nb a∩B'): Z)<=(#(G.nb a∩B1): Z):=(by exact_mod_cast U);have hB:(#B1:Z)<=(m:Z):=(by rw[<- i];exact j4 (k8 R));nlinarith};{intro b hI;have h1:=I b (R hI);have U:#(G.nb b∩A')<=#(G.nb b∩A1):=k8 (qV O);have hA:(#(G.nb b∩A'): Z)<=(#(G.nb b∩A1): Z):=(by exact_mod_cast U);have hC:(#A1:Z)<=(m:Z):=(by rw[<- g];exact j4 (k8 P));nlinarith}
lemma xy {G:Sg V} [Dr G.Adj]
  {g d:Z} (k:0< g) (l:8*g< d) (o:d<=1)
  {h m:ℕ} (n:4/g<=(m:Z))
  (A B:Fin h->Fs V)
  (e:∀ i,#(A i)=m) (f:∀ i,#(B i)=m)
  (j:∀ i,G.IsUniform g (A i) (B i)/\d<=(G.edgeDensity (A i) (B i): Z)):
  let t:=Nat.ceil (g*(m:Z))
  ∃ A' B':Fin h->Fs V,
   (∀ i,A' i⊆A i/\B' i⊆B i/\#(A' i)=m-t/\#(B' i)=m-t)/\
   (∀ i,xw G (4*g) (d/2) (A' i) (B' i))/\
   (∀ X Y X' Y':Fs V,X'⊆X->Y'⊆Y->#X=m->#Y=m->#X'=m-t->#Y'=m-t->G.IsUniform g X Y->G.IsUniform (4*g) X' Y'/\(G.edgeDensity X Y:Z)-g<=(G.edgeDensity X' Y':Z)):=by
 intro t;have r:(0:Z)< (m:Z):=jX (by positivity) n;have C:g<=1/2:=(by linarith);have hi:(t:Z)<=(m:Z)/2:=(by have h1:(t:Z)< g*(m:Z)+1:=zx (by positivity);have h2:(4:Z)<=g*(m:Z):=(by have:=(pc k).mp n;linarith);have h3:g*(m:Z)<=(m:Z)/4:=(by have:g< 1/4:=(by linarith);nlinarith);linarith);have O:t<=m:=(by have:(t:Z)<=(m:Z):=(by linarith);exact_mod_cast this);have K:(1/2:Z)*(m:Z)<=((m-t:ℕ): Z):=(by rw[ks O];linarith);have q:∀ X Y X' Y':Fs V,X'⊆X->Y'⊆Y->#X=m->#Y=m->#X'=m-t->#Y'=m-t->G.IsUniform g X Y->G.IsUniform (4*g) X' Y'/\(G.edgeDensity X Y:Z)-g<=(G.edgeDensity X' Y':Z):=(by intro X Y X' Y' hl hn ho R hg N hc;have h5:=xv hc (by norm_num:(0:Z)< 1/2) (by norm_num) C hl hn (by rw[ho,hg];exact K) (by rw[R,N];exact K);have h4:2*g/(1/2:Z)=4*g:=(by ring);rw[h4] at h5;refine ⟨h5.1,?_⟩;have:=(abs_lt.mp h5.2).1;linarith);have p:∀ i:Fin h,∃ A' B':Fs V,A'⊆A i/\B'⊆B i/\#A'=m-t/\#B'=m-t/\xw G (4*g) (d/2) A' B':=by
  intro i;have S:(A i).Nonempty:=(by rw[<- py,e i];exact j5 r);have T:(B i).Nonempty:=(by rw[<- py,f i];exact j5 r);let D:=(A i).filter fun a=> (#(G.nb a∩B i): Z)<=((G.edgeDensity (A i) (B i): Z)-g)*(#(B i): Z);let E:=(B i).filter fun b=> (#(G.nb b∩A i): Z)<=((G.edgeDensity (B i) (A i): Z)-g)*(#(A i): Z);have w:(#D:Z)< (#(A i): Z)*g:=xt (j i).1 S pm (by nlinarith [f i]) T;have y:(#E:Z)< (#(B i): Z)*g:=xt (j i).1.symm T pm (by nlinarith [e i]) S;have U:#D<=t:=(by rw[e i] at w;have h1:(#D:Z)<=(t:Z):=w.le.trans (by rw[pD];exact kP _);exact_mod_cast h1);have W:#E<=t:=(by rw[f i] at y;have h1:(#E:Z)<=(t:Z):=y.le.trans (by rw[pD];exact kP _);exact_mod_cast h1);have h6:m-t<=#(A i\D):=(by have F:D⊆A i:=kn _ _;rw[zw F,e i];omega);have h7:m-t<=#(B i\E):=(by have F:E⊆B i:=kn _ _;rw[zw F,f i];omega);obtain ⟨A',L,u⟩:=zl h6;obtain ⟨B',M,v⟩:=zl h7;have H:A'⊆A i:=L.trans kA;have I:B'⊆B i:=M.trans kA;refine ⟨A',B',H,I,u,v,(q (A i) (B i) A' B' H I (e i) (f i) u v (j i).1).1,?_⟩;have s:∀ (X Y X' Y':Fs V),X'⊆X->Y'⊆Y->#Y=m->#Y'=m-t->d<=(G.edgeDensity X Y:Z)->∀ x∈X',((G.edgeDensity X Y:Z)-g)*(#Y:Z)< (#(G.nb x∩Y): Z)->d/2*(#Y':Z)<=(#(G.nb x∩Y'): Z):=by
   intro X Y X' Y' _ hh R N hp x _ P;have F:G.nb x∩Y⊆(G.nb x∩Y')∪(Y\Y'):=fun z hz=>by
    rcases ky hz with ⟨hq,hr⟩;by_cases h0:z∈Y';{exact jW _ (kg ⟨hq,h0⟩)};{exact jG _ (kf ⟨hr,h0⟩)}
   have J:#(G.nb x∩Y)<=#(G.nb x∩Y')+t:=(by have h1:=(k8 F).trans (kl _ _);rw[zw hh,R,N] at h1;omega);have he:(#(G.nb x∩Y): Z)<=(#(G.nb x∩Y'): Z)+(t:Z):=(by exact_mod_cast J);have h8:(t:Z)< g*(m:Z)+1:=zx (by positivity);have h9:(1:Z)<=g*(m:Z):=(by have:=(pc k).mp n;linarith);rw[R] at P;rw[N];have Q:((m-t:ℕ): Z)<=(m:Z):=j4 (pp m t);have hj:d*(m:Z)-g*(m:Z)<=((G.edgeDensity X Y:Z)-g)*(m:Z):=(by have:=qB (by linarith:d-g<=(G.edgeDensity X Y:Z)-g) r.le;linarith);have hk:8*(g*(m:Z))<=d*(m:Z):=(by have:=qB l.le r.le;linarith);have hf:d/2*((m-t:ℕ): Z)<=(d*(m:Z))/2:=(by have:=qG Q (by linarith:0<=d/2);linarith);linarith
  exact ⟨fun a ha=>s (A i) (B i) A' B' H I (f i) v (j i).2 a ha (by by_contra J;push Not at J;exact (kx (L ha)).2 (jS ⟨H ha,J⟩)),
   fun b hb=>s (B i) (A i) B' A' I H (e i) u (by rw[jx];exact (j i).2) b hb
    (by by_contra J;push Not at J;exact (kx (M hb)).2 (jS ⟨I hb,J⟩))⟩
 exact ⟨fun i=>(p i).choose,fun i=>(p i).choose_spec.choose,fun i=>⟨(p i).choose_spec.choose_spec.1,(p i).choose_spec.choose_spec.2.1,(p i).choose_spec.choose_spec.2.2.1,(p i).choose_spec.choose_spec.2.2.2.1⟩,fun i=>(p i).choose_spec.choose_spec.2.2.2.2,q⟩
lemma xz {b:Type*}[De b](S:Fs b){m:ℕ}(d:0< m): ∃ (a:Fs (Fs b)),(∀ B∈a,B⊆S/\#B=m)/\(a:Set (Fs b)).PairwiseDisjoint id/\#a=#S/m/\#(S\a.biUnion id)< m:=by
 induction hn:#S using qS generalizing S with
 | _ n ih=> by_cases i:#S< m;{refine ⟨∅,by simp,by simp,?_,?_⟩;{rw[<- hn,Nat.div_eq_of_lt i];simp};{simpa using i}};{push Not at i;obtain ⟨B,h,e⟩:=zl i;have f:#(S\B)< n:=(by rw[zw h,e,<- hn];omega);obtain ⟨a,k,s,o,p⟩:=ih #(S\B) f (S\B) rfl;have g:B∉a:=(by intro q;have j:=(k B q).1;obtain ⟨x,t⟩:=kU (e.symm▸d);exact (kx (j t)).2 t);refine ⟨insert B a,?_,?_,?_,?_⟩;{intro C l;rcases mem_insert.mp l with rfl|l;{exact ⟨h,e⟩};{exact ⟨(k C l).1.trans kA,(k C l).2⟩}};{rw[coe_insert];refine Set.pairwiseDisjoint_insert.mpr ⟨s,fun C l _=>?_⟩;exact qx (k C l).1 qJ};{rw[zi g,o,zw h,e,<- hn,Nat.div_eq_sub_div d i]};{have r:S\(insert B a).biUnion id=(S\B)\a.biUnion id:=(by ext x;simp only[pq,biUnion_insert,id_eq,ps,pO];tauto);rw[r];exact p}}
set_option maxHeartbeats 3200000 in
theorem x3 {b:Z}(f:0< b)(r:b< 1)(l:ℕ): ∃ (N q:ℕ),l<=N/\0< q/\∀ {V:Type*} [Ft V] [De V] (G:Sg V) [Dr G.Adj] (e:V->Bool) {d1 d2:Z},q<=Fc V->0<=d1->d1<=d2->d2<=1->∃ (k m:ℕ) (C:Fin k->Fs V) (g o:Sg V) (_:Dr g.Adj) (_:Dr o.Adj),l<=k/\k<=N/\0< m/\(∀ i,#(C i)=m)/\Pairwise (fun i j=>Disjoint (C i) (C j))/\(∀ i,∀ u∈C i,∀ v∈C i,e u=e v)/\(#(univ\uB C): Z)<=b*(Fc V:Z)/\o<=g/\g<=G/\(∀ v∉(univ\uB C),(G.degree v:Z)-(d1+b)*(Fc V:Z)<=(g.degree v:Z)/\(G.degree v:Z)-(d2+b)*(Fc V:Z)<=(o.degree v:Z))/\(∀ u v,g.Adj u v->∃ i j,i≠j/\u∈C i/\v∈C j/\G.IsUniform b (C i) (C j)/\d1<=(G.edgeDensity (C i) (C j): Z))/\(∀ u v,o.Adj u v->∃ i j,i≠j/\u∈C i/\v∈C j/\G.IsUniform b (C i) (C j)/\d2<=(G.edgeDensity (C i) (C j): Z))/\(∀ i j,i≠j->(∀ u∈C i,∀ v∈C j,g.Adj u v<->G.Adj u v)\/(∀ u∈C i,∀ v∈C j,¬ g.Adj u v))/\(∀ i j,i≠j->(∀ u∈C i,∀ v∈C j,o.Adj u v<->G.Adj u v)\/(∀ u∈C i,∀ v∈C j,¬ o.Adj u v)):=by
 let s:ℕ:=max 17 (Nat.ceil (16/b)+1);have bf:17<=s:=kY _ _;have dg:(0:Z)< (s:Z):=(by positivity);have bI:16/b<=(s:Z):=(by have h1:16/b<=(Nat.ceil (16/b): Z):=kP _;have h2:(Nat.ceil (16/b): Z)<=(s:Z):=(by exact_mod_cast (kQ _).trans (kE 17 _));linarith);let F:Z:=b^2/4096;have hD:0< F:=(by positivity);have al:F<=b/64:=(by dsimp only[F];nlinarith);have ay:Real.sqrt F<=b/64:=(by have h1:F=(b/64)^2:=(by dsimp only[F];ring);rw[h1,ku (by linarith)]);let hl:Z:=min (F/(16*(s:Z))) (F^2/64);have ag:0< hl:=pN (by positivity) (by positivity);let l0:ℕ:=max (Nat.ceil (64/F^2)+1) (max (2*l+1) (Nat.ceil (32/b)+1));let M0:ℕ:=SzemerediRegularity.bound hl l0;let N:ℕ:=2*s*M0;have bJ:l0<=M0:=(by have h1:=SzemerediRegularity.le_initialBound hl l0;have h2:=SzemerediRegularity.initialBound_le_bound hl l0;exact h1.trans h2);have ci:l<=N:=(by have h1:l<=l0:=(by omega);have h2:l0<=M0:=bJ;have h3:M0<=2*s*M0:=zb M0 (by omega);exact h1.trans (h2.trans h3));let q:ℕ:=max l0 (Nat.ceil ((N:Z)*(64/F))+1);refine ⟨N,q,ci,by omega,?_⟩;intro V _ _ G _ e d1 d2 aQ dT dU dV
 classical
 set n:Z:=(Fc V:Z);have bK:l0<=Fc V:=(kY _ _).trans aQ;obtain ⟨P,ch,aO,c6,c7⟩:=szemeredi_regularity G ag bK;set X:=#P.parts;have hM:0< X:=(by omega);have hH:X<=M0:=c6;set y:=Fc V/X;set K:=y/s;have bL:16*s<=y:=(by have h1:(N:Z)*(64/F)<=n:=(by have ha:(N:Z)*(64/F)<=(Nat.ceil ((N:Z)*(64/F)): Z):=kP _;have hb:(Nat.ceil ((N:Z)*(64/F)): Z)<=(q:Z):=(by exact_mod_cast (kQ _).trans (kE _ _));have hc:(q:Z)<=n:=(by dsimp only[n];exact_mod_cast aQ);linarith);have h2:(16*s*X:Z)<=n:=(by have dX:(16*s*X:Z)<=(N:Z)*8:=(by have dY:(X:Z)<=(M0:Z):=(by exact_mod_cast hH);have dn:(N:Z)=2*(s:Z)*(M0:Z):=(by dsimp only[N];push_cast;ring);nlinarith);have h8:(8:Z)<=64/F:=(by rw[pd hD];nlinarith);have dp:(0:Z)<=(N:Z):=j3 _;nlinarith);have dq:16*s*X<=Fc V:=(by dsimp only[n] at h2;exact_mod_cast h2);exact (zm hM).mpr dq);have S:0< K:=Nat.div_pos (by omega) (by omega);have hS:P.parts.biUnion id=univ:=(by ext v;simp only[pa,id_eq,pz,p8];have hv:v∈P.parts.sup id:=P.sup_parts.symm▸pz v;simpa using Finset.mem_sup.mp hv);have am:∑ A∈P.parts,#A=Fc V:=(by have h1:=k9 P.disjoint;simp only[id_eq] at h1;rw[<- h1,hS,qs]);have hm:∀ A∈P.parts,y<=#A/\#A<=y+1:=by
  intro A hA;constructor
  {
   by_contra bM;push Not at bM;have cL:∑ B∈P.parts,#B< X*y:=by
    rw[<- zp P.parts Finset.card hA];have dr:∑ B∈P.parts.erase A,#B<=(X-1)*y:=by
     calc
      ∑ B∈P.parts.erase A,#B<=∑ _B∈P.parts.erase A,y:=zR fun B hB=>by
        have:=ch (ju hB) hA;omega
      _=(X-1)*y:=by rw[jk,pb,jb hA]
    have cj:X*y=y+(X-1)*y:=(by rw[Nat.sub_mul,one_mul];have:y<=X*y:=zb y hM;omega);omega
   have cj:X*y<=Fc V:=jQ (Fc V) X;omega
  }
  {
   by_contra ds;push Not at ds;have cM:X*(y+1)<=∑ B∈P.parts,#B:=by
    calc
     X*(y+1)=∑ _B∈P.parts,(y+1):=by rw[jk,pb]
     _<=∑ B∈P.parts,#B:=zR fun B hB=>by
        have:=ch hA hB;omega
   have dP:Fc V< X*(y+1):=(by have dQ:Fc V< y*X+X:=Nat.lt_div_mul_add (a:=Fc V) hM;have cN:X*(y+1)=y*X+X:=(by ring);omega);omega
  }
 let t:Fs V->Fs (Fs V):=fun A=>
  (xz (A.filter fun v=>e v=false) S).choose∪
  (xz (A.filter fun v=>e v=true) S).choose
 have Q:∀ A∈P.parts,(∀ W∈t A,W⊆A/\#W=K/\∀ u∈W,∀ v∈W,e u=e v)/\((t A:Set (Fs V)).PairwiseDisjoint id)/\#(A\(t A).biUnion id)< 2*K/\#(t A)<=2*s:=by
  intro A hA;set Af:=A.filter fun v=>e v=false;set At:=A.filter fun v=>e v=true;have ht:=(xz Af S).choose_spec;have hy:=(xz At S).choose_spec;set Bf:=(xz Af S).choose;set Bt:=(xz At S).choose;have hT:Disjoint Af At:=(by rw[zo];intro v h1 h2;exact Bool.false_ne_true ((kh h1).2.symm.trans (kh h2).2));have an:Af∪At=A:=by
   ext v;simp only[Af,At,ps,pk]
   cases e v <;> simp
  have hn:∀ W∈t A,W⊆A/\#W=K/\∀ u∈W,∀ v∈W,e u=e v:=(by intro W hW;rcases k3 hW with dI|dJ;{obtain ⟨hJ,ar⟩:=ht.1 W dI;refine ⟨hJ.trans (kn _ _),ar,fun u hu v hv=>?_⟩;rw[(kh (hJ hu)).2,(kh (hJ hv)).2]};{obtain ⟨hJ,ar⟩:=hy.1 W dJ;refine ⟨hJ.trans (kn _ _),ar,fun u hu v hv=>?_⟩;rw[(kh (hJ hu)).2,(kh (hJ hv)).2]});have cO:(t A:Set (Fs V)).PairwiseDisjoint id:=(by intro W1 hR W2 ae hk;rcases k3 hR with h1|h1 <;> rcases k3 ae with h2|h2;{exact ht.2.1 h1 h2 hk};{exact ke (ht.1 W1 h1).1 (hy.1 W2 h2).1 hT};{exact ke (hy.1 W1 h1).1 (ht.1 W2 h2).1 hT.symm};{exact hy.2.1 h1 h2 hk});have cP:#(A\(t A).biUnion id)< 2*K:=by
   have aV:A\(t A).biUnion id⊆(Af\Bf.biUnion id)∪(At\Bt.biUnion id):=by
    intro v hv;rcases kx hv with ⟨cB,ao⟩;rcases k3 (an.symm▸cB) with dK|dL
    {
     exact jW _ (kf ⟨dK,fun h=>ao (by
      rcases jT h with ⟨W,hW,bC⟩
      exact jC ⟨W,jW _ hW,bC⟩)⟩)
    }
    {
     exact jG _ (kf ⟨dL,fun h=>ao (by
      rcases jT h with ⟨W,hW,bC⟩
      exact jC ⟨W,jG _ hW,bC⟩)⟩)
    }
   have aW:=(k8 aV).trans (kl _ _);have h1:=ht.2.2.2;have h2:=hy.2.2.2;omega
  have hz:#(t A)<=2*s:=(by have h1:#(t A)*K<=#A:=(by have ck:#(t A)*K=#((t A).biUnion id):=(by rw[k9 cO];simp only[id_eq];rw[jj rfl (fun W hW=>(hn W hW).2.1),jk,pb]);rw[ck];exact k8 (biUnion_subset.mpr fun W hW=>(hn W hW).1));have h2:#A<=y+1:=(hm A hA).2;have h5:y+1<=2*s*K:=(by have ah:y=s*K+y % s:=(Nat.div_add_mod y s).symm;have az:y % s< s:=pg y (by omega);have c9:s<=s*K:=qQ s S;have ca:2*s*K=s*K+s*K:=(by ring);omega);have h6:#(t A)*K<=2*s*K:=h1.trans (h2.trans h5);exact Nat.le_of_mul_le_mul_right h6 S);exact ⟨hn,cO,cP,hz⟩
 let J:Fs (Fs V):=P.parts.biUnion t;have M:∀ W∈J,(∃ A∈P.parts,W∈t A/\W⊆A)/\#W=K/\(∀ u∈W,∀ v∈W,e u=e v):=(by intro W hW;rcases jT hW with ⟨A,bD,aG⟩;have cl:=(Q A bD).1 W aG;exact ⟨⟨A,bD,aG,cl.1⟩,cl.2.1,cl.2.2⟩);have a5:(J:Set (Fs V)).PairwiseDisjoint id:=(by intro W1 hR W2 ae hk;obtain ⟨⟨A1,ac,au,av⟩,_,_⟩:=M W1 hR;obtain ⟨⟨A2,aE,aP,aw⟩,_,_⟩:=M W2 ae;by_cases cb:A1=A2;{subst cb;exact (Q A1 ac).2.1 au aP hk};{exact ke av aw (P.disjoint ac aE cb)});have hU:(P.parts:Set (Fs V)).PairwiseDisjoint t:=(by intro A1 db A2 dc hk;dsimp only[Function.onFun];rw[zo];intro W hR ae;have h1:=(Q A1 db).1 W hR;have h2:=(Q A2 dc).1 W ae;obtain ⟨x,hx⟩:=kU (h1.2.1.symm▸S);exact qP (P.disjoint db dc hk) (h1.1 hx) (h2.1 hx));let U:Fs V->Fs V:=fun W=>
  if h:∃ A∈P.parts,W∈t A then h.choose else ∅
 have he:∀ W∈J,U W∈P.parts/\W∈t (U W)/\W⊆U W:=(by intro W hW;have cR:∃ A∈P.parts,W∈t A:=(by rcases jT hW with ⟨A,hA,aG⟩;exact ⟨A,hA,aG⟩);have hA:U W∈P.parts/\W∈t (U W):=(by simp only[U,dif_pos cR];exact cR.choose_spec);exact ⟨hA.1,hA.2,((Q _ hA.1).1 W hA.2).1⟩);have cc:∀ W∈J,∀ A∈P.parts,W∈t A->U W=A:=(by intro W hW A hA aG;obtain ⟨dC,dD,_⟩:=he W hW;by_contra hk;exact qP (hU dC hA hk) dD aG);set k1:=#J;have bN:k1<=2*s*X:=by
  calc
   k1=∑ A∈P.parts,#(t A):=k9 hU
   _<=∑ _A∈P.parts,(2*s):=zR fun A hA=>(Q A hA).2.2.2
   _=X*(2*s):=by rw[jk,pb]
   _=2*s*X:=by ring
 have aX:k1<=N:=bN.trans (zz (2*s) hH);have bg:#(univ\J.biUnion id)<=2*X*K:=by
  have hn:univ\J.biUnion id⊆P.parts.biUnion (fun A=>A\(t A).biUnion id):=(by intro v hv;have ao:v∉J.biUnion id:=(kx hv).2;have dt:v∈P.parts.biUnion id:=(by rw[hS];exact pz v);rcases jT dt with ⟨A,bD,cB⟩;refine jC ⟨A,bD,kf ⟨cB,fun h=>ao ?_⟩⟩;rcases jT h with ⟨W,aG,bC⟩;exact jC ⟨W,jC ⟨A,bD,aG⟩,bC⟩)
  calc
   #(univ\J.biUnion id) <=#(P.parts.biUnion fun A=>A\(t A).biUnion id):=k8 hn
   _<=∑ A∈P.parts,#(A\(t A).biUnion id):=jE
   _<=∑ _A∈P.parts,(2*K):=zR fun A hA=>(Q A hA).2.2.1.le
   _=X*(2*K):=by rw[jk,pb]
   _=2*X*K:=by ring
 have cm:(X*K:Z)*(s:Z)<=n:=(by have h1:X*(s*K)<=Fc V:=(by have du:s*K<=y:=jQ y s;have cj:X*y<=Fc V:=jQ (Fc V) X;exact (zz X du).trans cj);have e2:(X:Z)*((s:Z)*(K:Z))<=n:=(by dsimp only[n];exact_mod_cast h1);linarith);have aJ:(#(univ\J.biUnion id): Z)<=b/8*n:=(by have h1:(#(univ\J.biUnion id): Z)<=2*(X:Z)*(K:Z):=(by exact_mod_cast bg);have h2:2*(X:Z)*(K:Z)*(s:Z)<=2*n:=(by linarith);have h3:(16/b)*(2*(X:Z)*(K:Z))<=2*n:=(by have cS:(0:Z)<=2*(X:Z)*(K:Z):=(by positivity);have:=qB bI cS;linarith);have h4:2*(X:Z)*(K:Z)<=b/8*n:=(by have e3:(16:Z)*(2*(X:Z)*(K:Z))<=2*b*n:=(by rw[zM,pc f] at h3;linarith);linarith);linarith);have a6:k1*K+#(univ\J.biUnion id)=Fc V:=(by have ck:#(J.biUnion id)=k1*K:=(by rw[k9 a5];simp only[id_eq];rw[jj rfl (fun W hW=>(M W hW).2.1),jk,pb]);rw[<- ck,zw (kW _),qs];have:=qt (J.biUnion id);omega);have bO:(s:Z)/2*(X:Z)<=(k1:Z):=(by have h1:(1-b/8)*n<=(k1:Z)*(K:Z):=(by have bh:(k1:Z)*(K:Z)+(#(univ\J.biUnion id): Z)=n:=(by dsimp only[n];exact_mod_cast a6);linarith);have h2:(K:Z)*(s:Z)*(X:Z)<=n:=(by linarith);have ai:(0:Z)< (K:Z):=jo S;have cH:(0:Z)< (X:Z):=jo hM;have h3:(1-b/8)*(K:Z)*(s:Z)*(X:Z)<=(k1:Z)*(K:Z):=(by have:0<=1-b/8:=(by linarith);nlinarith);have h4:(1-b/8)*(s:Z)*(X:Z)<=(k1:Z):=(by have dv:((1-b/8)*(s:Z)*(X:Z))*(K:Z)<=(k1:Z)*(K:Z):=(by linarith);exact zd dv ai);nlinarith);have aY:∀ W1∈J,∀ W2∈J,U W1≠U W2->G.IsUniform hl (U W1) (U W2)->G.IsUniform (F/4) W1 W2:=by
  intro W1 hR W2 ae _ cA;obtain ⟨ac,_,av⟩:=he W1 hR;obtain ⟨aE,_,aw⟩:=he W2 ae;have cT:∀ A∈P.parts,(1/(2*(s:Z)))*(#A:Z)<=(K:Z):=(by intro A hA;have cn:#A<=y+1:=(hm A hA).2;have h5:y+1<=2*s*K:=(by have ah:y=s*K+y % s:=(Nat.div_add_mod y s).symm;have az:y % s< s:=pg y (by omega);have c9:s<=s*K:=qQ s S;have ca:2*s*K=s*K+s*K:=(by ring);omega);have cd:(#A:Z)<=2*(s:Z)*(K:Z):=(by exact_mod_cast cn.trans h5);rw[one_div_mul_eq_div,pc (by positivity)];linarith);have aA:hl<=1/(2*(s:Z)):=by
   have h1:hl<=F/(16*(s:Z)):=kX _ _;have h2:F<=8:=(by linarith)
   calc
    hl<=F/(16*(s:Z)):=h1
    _<=8/(16*(s:Z)):=qC h2 (by positivity)
    _=1/(2*(s:Z)):=by ring
  have bP:=(xv cA (by positivity:(0:Z)< 1/(2*(s:Z)))
   (by
    rw[div_le_one (by positivity)];have cU:(17:Z)<=(s:Z):=(by exact_mod_cast bf)
    linarith) aA
   av aw ((M W1 hR).2.1.symm▸cT _ ac)
   ((M W2 ae).2.1.symm▸cT _ aE)).1
  refine bP.mono ?_;have h1:2*hl/(1/(2*(s:Z)))=4*(s:Z)*hl:=(by field_simp;ring);rw[h1];have h2:hl<=F/(16*(s:Z)):=kX _ _;have h3:16*(s:Z)*hl<=F:=(le_div_iff₀' (by positivity)).mp h2;linarith
 let h0:Fs (Fs V × Fs V):=J.offDiag.filter fun p=>¬ G.IsUniform (F/4) p.1 p.2;have be:(#h0:Z)<=F^2/2*(k1:Z)^2:=by
  have hn:h0⊆(P.parts.biUnion fun A=>(t A) ×ˢ (t A))∪((P.nonUniforms G hl).biUnion fun AB=>(t AB.1) ×ˢ (t AB.2)):=(by intro ⟨W1,W2⟩ hp;rcases kh hp with ⟨dd,hK⟩;rcases mem_offDiag.mp dd with ⟨hR,ae,_⟩;obtain ⟨ac,au,_⟩:=he W1 hR;obtain ⟨aE,aP,_⟩:=he W2 ae;by_cases bi:U W1=U W2;{refine jW _ (jC ⟨U W1,ac,jD ⟨au,?_⟩⟩);rwa[bi]};{refine jG _ (jC ⟨(U W1,U W2),?_,jD ⟨au,aP⟩⟩);rw[Finpartition.mk_mem_nonUniforms];refine ⟨ac,aE,bi,fun hu=>hK (aY W1 hR W2 ae bi hu)⟩});have cV:#h0<=#(P.parts.biUnion fun A=>(t A) ×ˢ (t A))+#((P.nonUniforms G hl).biUnion fun AB=>(t AB.1) ×ˢ (t AB.2)):=(k8 hn).trans (kl _ _);have bQ:#(P.parts.biUnion fun A=>(t A) ×ˢ (t A))<=X*(2*s)^2:=by
   calc
    #(P.parts.biUnion fun A=>(t A) ×ˢ (t A)) <=∑ A∈P.parts,#((t A) ×ˢ (t A)):=jE
    _<=∑ _A∈P.parts,(2*s)^2:=by
      refine zR fun A hA=>?_
      rw[kH,sq]
      exact Nat.mul_le_mul (Q A hA).2.2.2 (Q A hA).2.2.2
    _=X*(2*s)^2:=by rw[jk,pb]
  have bR:#((P.nonUniforms G hl).biUnion fun AB=>(t AB.1) ×ˢ (t AB.2))<=#(P.nonUniforms G hl)*(2*s)^2:=by
   calc
    #((P.nonUniforms G hl).biUnion fun AB=>(t AB.1) ×ˢ (t AB.2)) <=∑ AB∈P.nonUniforms G hl,#((t AB.1) ×ˢ (t AB.2)):=jE
    _<=∑ e8∈P.nonUniforms G hl,(2*s)^2:=by
      refine zR fun AB hAB=>?_
      rcases AB with ⟨A1,A2⟩
      rw[Finpartition.mk_mem_nonUniforms] at hAB
      rw[kH,sq]
      exact Nat.mul_le_mul (Q A1 hAB.1).2.2.2 (Q A2 hAB.2.1).2.2.2
    _=#(P.nonUniforms G hl)*(2*s)^2:=by rw[jk,pb]
  have cI:(#(P.nonUniforms G hl): Z)<=(X:Z)^2*hl:=(by have hu:=c7;rw[Finpartition.IsUniform] at hu;have aW:((X*(X-1): ℕ): Z)<=(X:Z)^2:=(by rw[kI,sq];exact qG (j4 (pp X 1)) (j3 _));exact hu.trans (qB aW ag.le));have dw:(#h0:Z)<=((X:Z)+(X:Z)^2*hl)*(2*(s:Z))^2:=(by have h1:(#h0:Z)<=(X:Z)*(2*(s:Z))^2+(#(P.nonUniforms G hl): Z)*(2*(s:Z))^2:=(by exact_mod_cast cV.trans (jP bQ bR));nlinarith [pv (2*(s:Z))]);have bj:64/F^2<=(X:Z):=(by have h1:64/F^2<=(Nat.ceil (64/F^2): Z):=kP _;have h2:(Nat.ceil (64/F^2): Z)<=(l0:Z):=(by exact_mod_cast (kQ _).trans (kY _ _));have h3:(l0:Z)<=(X:Z):=(by exact_mod_cast aO);linarith);have cJ:hl<=F^2/64:=kD _ _;have cW:(X:Z)<=(X:Z)^2*(F^2/64):=(by have h1:64<=(X:Z)*F^2:=(pc (kp hD)).mp bj;have bS:(0:Z)<=(X:Z):=j3 _;nlinarith);have dR:(s:Z)^2*(X:Z)^2<=4*(k1:Z)^2:=(by have cS:(0:Z)<=(s:Z)/2*(X:Z):=(by positivity);nlinarith);nlinarith
 let hq:Fs V->ℕ:=fun W=> #(J.filter fun Y=>Y≠W/\¬ G.IsUniform (F/4) W Y);let R:Fs (Fs V):=J.filter fun W=>(hq W:Z)< F*(k1:Z);let D:Fs (Fs V):=J.filter fun W=>F*(k1:Z)<=(hq W:Z);have ap:∑ W∈J,hq W=#h0:=by
  have h1:h0=J.biUnion fun W=> (J.filter fun Y=>Y≠W/\¬ G.IsUniform (F/4) W Y).image (fun Y=>(W,Y)):=by
   ext ⟨W,Y⟩;simp only[h0,pk,mem_offDiag,pa,pt];constructor;{rintro ⟨⟨hW,hZ,hk⟩,hK⟩;exact ⟨W,hW,Y,⟨hZ,hk.symm,hK⟩,rfl⟩}
   {
    rintro ⟨W0,dF,W1,⟨hR,hk,hK⟩,bh⟩
    cases bh
    exact ⟨⟨dF,hR,hk.symm⟩,hK⟩
   }
  rw[h1,k9];{refine jj rfl fun W _=>?_;rw[qU _ (fun _ _ h=>p4 Prod.snd h)]};{intro W1 _ W2 _ hk;dsimp only[Function.onFun];rw[zo];intro p dG dH;rcases kz dG with ⟨_,_,rfl⟩;rcases kz dH with ⟨_,_,bh⟩;exact hk (p4 Prod.fst bh).symm}
 have hI:(#D:Z)<=F/2*(k1:Z):=by
  have cX:(0:Z)< (k1:Z):=(by have:(0:Z)< (s:Z)/2*(X:Z):=(by positivity);linarith);have h1:(#D:Z)*(F*(k1:Z))<=(#h0:Z):=by
   calc
    (#D:Z)*(F*(k1:Z))=∑ _W∈D,(F*(k1:Z)):=by rw[jk,kF]
    _<=∑ W∈D,(hq W:Z):=zR fun W hW=>(kh hW).2
    _<=∑ W∈J,(hq W:Z):=qu (kn _ _) (fun _ _ _=>j3 _)
    _=(#h0:Z):=by exact_mod_cast ap
  have h2:(#D:Z)*(F*(k1:Z))<=(F/2*(k1:Z))*(F*(k1:Z)):=(by nlinarith);exact zd h2 (by positivity)
 set k:=#R;have aq:k+#D=k1:=(by have h1:=Finset.card_filter_add_card_filter_not (s:=J) (p:=fun W=>(hq W:Z)< F*(k1:Z));have h2:J.filter (fun W=>¬ ((hq W:Z)< F*(k1:Z)))=D:=(by ext W;simp[D]);rw[h2] at h1;exact h1);have aB:(k1:Z)/2<=(k:Z):=(by have dx:(k:Z)+(#D:Z)=(k1:Z):=(by exact_mod_cast aq);have dk:(0:Z)<=(k1:Z):=j3 _;nlinarith);have aZ:l<=k:=(by have h1:(2*l:Z)<=(X:Z):=(by have:2*l<=l0:=(by omega);exact_mod_cast this.trans aO);have h2:(X:Z)<=(k:Z):=(by have cY:(4:Z)<=(s:Z):=(by exact_mod_cast (by omega:4<=s));have bS:(0:Z)<=(X:Z):=j3 _;nlinarith);have h3:(l:Z)<=(k:Z):=(by linarith);exact_mod_cast h3);have bk:k<=N:=(Nat.le_add_right k #D).trans (aq.symm▸aX);set h7:=Nat.ceil (Real.sqrt F*(K:Z));have bl:32/F<=(K:Z):=by
  have h1:(N:Z)*(64/F)<=n:=(by have ha:(N:Z)*(64/F)<=(Nat.ceil ((N:Z)*(64/F)): Z):=kP _;have hb:(Nat.ceil ((N:Z)*(64/F)): Z)<=(q:Z):=(by exact_mod_cast (kQ _).trans (kE _ _));have hc:(q:Z)<=n:=(by dsimp only[n];exact_mod_cast aQ);linarith);have h2:n<=(X:Z)*(2*(s:Z)*(K:Z)):=by
   have aW:Fc V<=X*(y+1):=by
    calc
     Fc V=∑ A∈P.parts,#A:=am.symm
     _<=∑ _A∈P.parts,(y+1):=zR fun A hA=>(hm A hA).2
     _=X*(y+1):=by rw[jk,pb]
   have h5:y+1<=2*s*K:=(by have ah:y=s*K+y % s:=(Nat.div_add_mod y s).symm;have az:y % s< s:=pg y (by omega);have c9:s<=s*K:=qQ s S;have ca:2*s*K=s*K+s*K:=(by ring);omega);dsimp only[n];exact_mod_cast aW.trans (zz X h5)
  have dl:(X:Z)*(2*(s:Z))<=(N:Z):=(by have:X*(2*s)<=2*s*M0:=(by rw[pD X (2*s)];exact zz (2*s) hH);exact_mod_cast this);have cZ:(0:Z)< (N:Z):=(by positivity);have h3:(N:Z)*(64/F)<=(N:Z)*(K:Z):=(by have dm:(0:Z)<=(K:Z):=j3 _;nlinarith);have h4:64/F<=(K:Z):=zh h3 cZ;have e4:32/F<=64/F:=qC (by norm_num) hD.le;linarith
 have aC:(h7:Z)<=(b/32)*(K:Z):=(by have h1:(h7:Z)< Real.sqrt F*(K:Z)+1:=zx (by positivity);have a7:0< Real.sqrt F:=zW hD;have h2:(1:Z)<=Real.sqrt F*(K:Z):=(by have h3:32<=F*(K:Z):=(by have:=(pc hD).mp bl;linarith);have d0:Real.sqrt F<=1:=(by linarith);have h4:F=Real.sqrt F*Real.sqrt F:=(z6 hD.le).symm;nlinarith);nlinarith);have hE:h7< K:=(by have ai:(0:Z)< (K:Z):=jo S;have:(h7:Z)< (K:Z):=(by nlinarith);exact_mod_cast this);set m:=K-h7;have bT:0< m:=(by omega);have hX:(1/2:Z)*(K:Z)<=(m:Z):=(by rw[ks hE.le];nlinarith);let hN:Fs V->Fs (Fs V):=fun W=> R.filter fun Y=>Y≠W/\G.IsUniform (F/4) W Y/\(G.edgeDensity W Y:Z)< d1+b/8;let hO:Fs V->Fs (Fs V):=fun W=> R.filter fun Y=>Y≠W/\G.IsUniform (F/4) W Y/\(G.edgeDensity W Y:Z)< d2+b/8;let hf:Fs V->V->ℕ:=fun W v=>
  #((hN W).filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z))+
  #((hO W).filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z))
 let T:Fs V->Fs V:=fun W=> W.filter fun v=>(Real.sqrt F/2)*(k:Z)<=(hf W v:Z);have af:∀ W∈R,#(T W)<=h7:=by
  intro W hW;have bU:W∈J:=(kh hW).1;have aS:#W=K:=(M W bU).2.1;have d3:W.Nonempty:=kU (aS.symm▸S);have b0:(∑ v∈W,(hf W v:Z))<=(F/2)*(k:Z)*(K:Z):=by
   have bm:∀ (L:Fs (Fs V)),L⊆R->(∀ Y∈L,G.IsUniform (F/4) W Y)->(∑ v∈W,(#(L.filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)): Z))<=(F/4)*(k:Z)*(K:Z):=by
    intro L bA c8;have co:∑ v∈W,#(L.filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z))=
      ∑ Y∈L,#(W.filter fun v=>
      ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)):=by
     have h1:∀ v∈W,#(L.filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z))=∑ Y∈L,if ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z) then 1 else 0:=fun v _=>by
      rw[jn,kO]
     have h2:∀ Y∈L,#(W.filter fun v=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z))=∑ v∈W,if ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z) then 1 else 0:=fun Y _=>by
      rw[jn,kO]
     rw[jj rfl h1,jy,<- jj rfl h2]
    have bV:(∑ v∈W,(#(L.filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)): Z))=
      ∑ Y∈L,(#(W.filter fun v=>
      ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)): Z):=by
     exact_mod_cast co
    rw[bV]
    calc
     ∑ Y∈L,(#(W.filter fun v=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)): Z) <=∑ e9∈L,((K:Z)*(F/4)):=by
        refine zR fun Y hZ=>?_
        have bW:Y∈J:=(kh (bA hZ)).1
        have a8:#Y=K:=(M Y bW).2.1
        have cp:Y.Nonempty:=kU (a8.symm▸S)
        have bM:=xu (c8 Y hZ) d3 pm
         (by rw[a8];nlinarith [j3 (α:=Z) K]) cp
        rw[aS,a8] at bM
        exact bM.le
     _=(#L:Z)*((K:Z)*(F/4)):=by rw[jk,kF]
     _<=(k:Z)*((K:Z)*(F/4)):=qB (j4 (k8 bA)) (by positivity)
     _=(F/4)*(k:Z)*(K:Z):=by ring
   have h1:=bm (hN W) (kn _ _) (fun Y hZ=>(kh hZ).2.2.1);have h2:=bm (hO W) (kn _ _) (fun Y hZ=>(kh hZ).2.2.1);have bh:∑ v∈W,(hf W v:Z)=(∑ v∈W,(#((hN W).filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)): Z))+(∑ v∈W,(#((hO W).filter fun Y=> ((G.edgeDensity W Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)): Z)):=(by simp only[hf,kJ,qY]);linarith
  have bX:(0:Z)< (k:Z):=(by have:(0:Z)< (s:Z)/2*(X:Z):=(by positivity);linarith);have a7:0< Real.sqrt F:=zW hD;have bn:(#(T W): Z)*((Real.sqrt F/2)*(k:Z))<=(Real.sqrt F*(K:Z))*((Real.sqrt F/2)*(k:Z)):=by
   calc
    (#(T W): Z)*((Real.sqrt F/2)*(k:Z)) =∑ _v∈T W,((Real.sqrt F/2)*(k:Z)):=by rw[jk,kF]
    _<=∑ v∈T W,(hf W v:Z):=zR fun v hv=>(kh hv).2
    _<=∑ v∈W,(hf W v:Z):=qu (kn _ _) (fun _ _ _=>j3 _)
    _<=(F/2)*(k:Z)*(K:Z):=b0
    _=(Real.sqrt F*(K:Z))*((Real.sqrt F/2)*(k:Z)):=by
       have d0:Real.sqrt F*Real.sqrt F=F:=z6 hD.le
       conv_lhs=>rw[<- d0]
       ring
  have cd:(#(T W): Z)<=Real.sqrt F*(K:Z):=zd bn (pH (half_pos a7) bX);have b1:(#(T W): Z)<=(h7:Z):=cd.trans (kP _);exact Nat.cast_le.mp b1
 let cq:Fin k ≃ {W // W∈R}:=(qr (qn R)).symm;let z:Fin k->Fs V:=fun i=>(cq i).1;have O:∀ i,z i∈R:=fun i=>(cq i).2;have hg:zF z:=fun i j hij=> cq.injective (kS hij);have aK:∀ i:Fin k,∃ Ci:Fs V,Ci⊆z i\T (z i)/\#Ci=m:=(by intro i;have aW:m<=#(z i\T (z i)):=(by have hn:T (z i)⊆z i:=kn _ _;rw[zw hn,(M _ (kh (O i)).1).2.1];have:=af (z i) (O i);omega);exact zl aW);let C:Fin k->Fs V:=fun i=>(aK i).choose;have hG:∀ i,C i⊆z i\T (z i):=fun i=>(aK i).choose_spec.1;have hh:∀ i,C i⊆z i:=fun i=>(hG i).trans kA;have hr:∀ i,#(C i)=m:=fun i=>(aK i).choose_spec.2;have hC:Pairwise fun i j=>Disjoint (C i) (C j):=(by intro i j hij;exact ke (hh i) (hh j) (a5 (kh (O i)).1 (kh (O j)).1 (fun h=>hij (hg h))));have b2:∀ i,∀ u∈C i,∀ v∈C i,e u=e v:=fun i u hu v hv=> (M _ (kh (O i)).1).2.2 u (hh i hu) v (hh i hv);have aj:∀ i j,G.IsUniform (F/4) (z i) (z j)->G.IsUniform b (C i) (C j)/\(G.edgeDensity (z i) (z j): Z)-F/4< (G.edgeDensity (C i) (C j): Z):=(by intro i j hu;have cr:=(M _ (kh (O i)).1).2.1;have cs:=(M _ (kh (O j)).1).2.1;have bP:=xv hu (by norm_num:(0:Z)< 1/2) (by norm_num) (by linarith) (hh i) (hh j) (by rw[cr,hr i];exact hX) (by rw[cs,hr j];exact hX);refine ⟨bP.1.mono ?_,?_⟩;{have:2*(F/4)/(1/2:Z)=F:=(by ring);rw[this];linarith};{linarith [(abs_lt.mp bP.2).1]});let V0:Fs V:=univ\uB C;have hP:#(uB C)=k*m:=(by rw[k9 (fun i _ j _ hij=>hC hij),jj rfl (fun i _=>hr i),jk,qs,qk,pb]);have ak:(k:Z)*(m:Z)<=n:=(by dsimp only[n];exact_mod_cast hP▸qt (uB C));have b4:(#V0:Z)<=(3*b/8)*n:=by
  have bY:#V0=Fc V-k*m:=(by rw[zw (kW _),qs,hP]);have bZ:k*m<=Fc V:=hP▸qt _;have d4:(#V0:Z)=n-(k:Z)*(m:Z):=(by rw[bY,ks bZ,kI]);have h1:(k1:Z)*(K:Z)<=n:=(by have:k1*K<=Fc V:=(by omega);dsimp only[n];exact_mod_cast this);have h2:(#(univ\J.biUnion id): Z)=n-(k1:Z)*(K:Z):=(by have:(k1:Z)*(K:Z)+(#(univ\J.biUnion id): Z)=n:=(by dsimp only[n];exact_mod_cast a6);linarith);have h3:(k1:Z)-(k:Z)=(#D:Z):=(by have:(k:Z)+(#D:Z)=(k1:Z):=(by exact_mod_cast aq);linarith);have h4:(K:Z)-(m:Z)=(h7:Z):=(by have:(m:Z)=(K:Z)-(h7:Z):=ks hE.le;linarith);have bo:n-(k:Z)*(m:Z)=(n-(k1:Z)*(K:Z))+(#D:Z)*(K:Z)+(k:Z)*(h7:Z):=(by rw[<- h3,<- h4];ring);rw[d4,bo];have c0:n-(k1:Z)*(K:Z)<=b/8*n:=h2▸aJ;have c1:(#D:Z)*(K:Z)<=F/2*n:=by
   calc
    (#D:Z)*(K:Z)<=(F/2*(k1:Z))*(K:Z):=qB hI (j3 _)
    _=(F/2)*((k1:Z)*(K:Z)):=by ring
    _<=(F/2)*n:=qG h1 (po hD.le (by norm_num))
  have c2:(k:Z)*(h7:Z)<=b/32*n:=by
   have b5:(k:Z)<=(k1:Z):=(by exact_mod_cast (by omega:k<=k1));have bp:0<=b/32:=po f.le (by norm_num)
   calc
    (k:Z)*(h7:Z)<=(k:Z)*(b/32*(K:Z)):=qG aC (j3 _)
    _=(b/32)*((k:Z)*(K:Z)):=by ring
    _<=(b/32)*((k1:Z)*(K:Z)):=qG (qB b5 (j3 _)) bp
    _<=(b/32)*n:=qG h1 bp
  have d5:F/2*n<=b/128*n:=qB (by linarith) (j3 _);have d6:0<=b*n:=mul_nonneg f.le (j3 _);have ha:b/8*n=(b*n)/8:=(by ring);have hb:b/32*n=(b*n)/32:=(by ring);have hc:b/128*n=(b*n)/128:=(by ring);have hd:3*b/8*n=3*(b*n)/8:=(by ring);linarith
 let hQ:Z->Fin k->Fin k->Prop:=fun d i j=>
  i≠j/\G.IsUniform (F/4) (z i) (z j)/\
  d+b/8<=(G.edgeDensity (z i) (z j): Z)
 let hF:Z->Sg V:=fun d=> {
  Adj:=fun u v=>G.Adj u v/\∃ i j,u∈C i/\v∈C j/\hQ d i j
  symm:=⟨fun u v ⟨hadj,i,j,hui,hvj,hk,hu,hd⟩=> ⟨hadj.symm,j,i,hvj,hui,hk.symm,hu.symm,by rwa[jx]⟩⟩
  loopless:=⟨fun v h=>G.loopless.irrefl v h.1⟩
 }
 let g:=hF d1;let o:=hF d2;have aL:o<=g:=(by intro u v ⟨hadj,i,j,hui,hvj,hk,hu,hd⟩;exact ⟨hadj,i,j,hui,hvj,hk,hu,by linarith⟩);have b6:g<=G:=fun _ _ h=>h.1;have a9:∀ (d:Z) (aR:d=d1\/d=d2),∀ v∉V0,(G.degree v:Z)-(d+b)*n<=((hF d).degree v:Z):=by
  intro d aR v bB;have ct:v∈uB C:=(by by_contra bq;exact bB (kf ⟨pz v,bq⟩));rcases jT ct with ⟨i,_,cC⟩;have d8:v∈z i:=hh i cC;have b7:v∉T (z i):=(kx (hG i cC)).2;have b8:(hf (z i) v:Z)< (Real.sqrt F/2)*(k:Z):=(by by_contra br;push Not at br;exact b7 (jS ⟨d8,br⟩));let aa:=G.nb v\(hF d).nb v;have b9:G.degree v=(hF d).degree v+#aa:=(by have hn:(hF d).nb v⊆G.nb v:=fun w hw=> (qb G v w).mpr ((qb (hF d) v w).mp hw).1;rw[<- qa,<- qa,zw hn];have:=k8 hn;omega);let I:Fs (Fin k):=uF fun j=> j≠i/\¬ G.IsUniform (F/4) (z i) (z j);let E:Fs (Fin k):=uF fun j=>
   j≠i/\G.IsUniform (F/4) (z i) (z j)/\
   (G.edgeDensity (z i) (z j): Z)< d+b/8/\
   ((G.edgeDensity (z i) (z j): Z)+F/4)*(K:Z)<=(#(G.nb v∩z j): Z)
  let H:Fs (Fin k):=uF fun j=>
   j≠i/\G.IsUniform (F/4) (z i) (z j)/\
   (G.edgeDensity (z i) (z j): Z)< d+b/8/\
   (#(G.nb v∩z j): Z) < ((G.edgeDensity (z i) (z j): Z)+F/4)*(K:Z)
  have ba:aa⊆V0∪C i∪(I.biUnion C)∪(E.biUnion C)∪(H.biUnion fun j=>G.nb v∩C j):=(by intro w hw;rcases kx hw with ⟨de,bd⟩;by_cases ce:w∈V0;{exact jW _ (jW _ (jW _ (jW _ ce)))};{have cu:w∈uB C:=(by by_contra bq;exact ce (kf ⟨pz w,bq⟩));rcases jT cu with ⟨j,_,bE⟩;by_cases ab:j=i;{subst ab;exact jW _ (jW _ (jW _ (jG _ bE)))};{by_cases hu:G.IsUniform (F/4) (z i) (z j);{have hY:(G.edgeDensity (z i) (z j): Z)< d+b/8:=(by by_contra br;push Not at br;apply bd;rw[qb];exact ⟨(qb G v w).mp de,i,j,cC,bE,Ne.symm ab,hu,br⟩);by_cases bs:((G.edgeDensity (z i) (z j): Z)+F/4)*(K:Z)<=(#(G.nb v∩z j): Z);{exact jW _ (jG _ (jC ⟨j,jS ⟨pz j,ab,hu,hY,bs⟩,bE⟩))};{push Not at bs;exact jG _ (jC ⟨j,jS ⟨pz j,ab,hu,hY,bs⟩,kg ⟨de,bE⟩⟩)}};{exact jW _ (jW _ (jG _ (jC ⟨j,jS ⟨pz j,ab,hu⟩,bE⟩)))}}});have bt:#aa<=#V0+m+#I*m+#E*m+∑ j∈H,#(G.nb v∩C j):=by
   have h1:#aa<=#V0+#(C i)+#(I.biUnion C)+#(E.biUnion C)+#(H.biUnion fun j=>G.nb v∩C j):=(by refine (k8 ba).trans ?_;have a1:=kl (V0∪C i∪I.biUnion C∪E.biUnion C) (H.biUnion fun j=>G.nb v∩C j);have a2:=kl (V0∪C i∪I.biUnion C) (E.biUnion C);have a3:=kl (V0∪C i) (I.biUnion C);have a4:=kl V0 (C i);omega);have h2:#(I.biUnion C)<=#I*m:=by
    calc
     #(I.biUnion C)<=∑ j∈I,#(C j):=jE
     _=#I*m:=by rw[jj rfl (fun j _=>hr j),jk,pb]
   have h3:#(E.biUnion C)<=#E*m:=by
    calc
     #(E.biUnion C)<=∑ j∈E,#(C j):=jE
     _=#E*m:=by rw[jj rfl (fun j _=>hr j),jk,pb]
   have h4:#(H.biUnion fun j=>G.nb v∩C j)<=∑ j∈H,#(G.nb v∩C j):=jE;rw[hr i] at h1;omega
  have bu:(m:Z)<=b/16*n:=(by have c3:16/b<=(k:Z):=(by have h1:32/b<=(X:Z):=(by have ha:32/b<=(Nat.ceil (32/b): Z):=kP _;have hb:(Nat.ceil (32/b): Z)<=(l0:Z):=(by exact_mod_cast (kQ _).trans ((kE _ _).trans (kE _ _)));have hc:(l0:Z)<=(X:Z):=(by exact_mod_cast aO);linarith);have h2:(X:Z)<=(k:Z):=(by have cY:(4:Z)<=(s:Z):=(by exact_mod_cast (by omega:4<=s));have dy:2*(X:Z)<=(s:Z)/2*(X:Z):=qB (by linarith) (j3 _);linarith);have c4:16/b<=32/b:=qC (by norm_num) f.le;linarith);have h1:(16/b)*(m:Z)<=n:=(qB c3 (j3 _)).trans ak;rw[zM,pc f] at h1;linarith);have aM:(#I:Z)*(m:Z)<=b/16*n:=by
   have hz:#I<=hq (z i):=(by have hn:I.image z⊆J.filter fun Y=>Y≠z i/\¬ G.IsUniform (F/4) (z i) Y:=(by intro Y hZ;rcases kz hZ with ⟨j,hj,rfl⟩;rcases kh hj with ⟨_,ab,hK⟩;exact jS ⟨(kh (O j)).1,fun h=>ab (hg h),hK⟩);rw[<- qU I hg];exact k8 hn);have bv:(hq (z i): Z)< F*(k1:Z):=(kh (O i)).2;have bb:(m:Z)<=(K:Z):=j4 (pp K h7);have aN:(k1:Z)*(K:Z)<=n:=(by have:k1*K<=Fc V:=(by omega);dsimp only[n];exact_mod_cast this);have h1:(#I:Z)<=F*(k1:Z):=(j4 hz).trans bv.le
   calc
    (#I:Z)*(m:Z)<=(F*(k1:Z))*(K:Z):=mul_le_mul h1 bb (j3 _) (mul_nonneg hD.le (j3 _))
    _=F*((k1:Z)*(K:Z)):=by ring
    _<=F*n:=qG aN hD.le
    _<=b/16*n:=qB (by linarith) (j3 _)
  have bw:(#E:Z)*(m:Z)<=b/16*n:=by
   have hz:#E<=hf (z i) v:=by
    have aD:∀ (L:Fs (Fs V)),(∀ j∈E,z j∈L)->#E<=#(L.filter fun Y=> ((G.edgeDensity (z i) Y:Z)+F/4)*(K:Z)<=(#(G.nb v∩Y): Z)):=by
     intro L hL;rw[<- qU E hg];exact k8 fun Y hZ=>by
      rcases kz hZ with ⟨j,hj,rfl⟩;exact jS ⟨hL j hj,(kh hj).2.2.2.2⟩
    rcases aR with rfl|rfl
    {
     exact (aD (hN (z i)) fun j hj=>by
      rcases kh hj with ⟨_,ab,hu,hY,_⟩
      exact jS ⟨O j,fun h=>ab (hg h),hu,hY⟩).trans (Nat.le_add_right _ _)
    }
    {
     exact (aD (hO (z i)) fun j hj=>by
      rcases kh hj with ⟨_,ab,hu,hY,_⟩
      exact jS ⟨O j,fun h=>ab (hg h),hu,hY⟩).trans (jK _ _)
    }
   have h1:(#E:Z)<=(Real.sqrt F/2)*(k:Z):=(j4 hz).trans b8.le
   calc
    (#E:Z)*(m:Z)<=((Real.sqrt F/2)*(k:Z))*(m:Z):=qB h1 (j3 _)
    _=(Real.sqrt F/2)*((k:Z)*(m:Z)):=by ring
    _<=(Real.sqrt F/2)*n:=qG ak (po (jr _) (by norm_num))
    _<=b/16*n:=qB (by linarith) (j3 _)
  have bc:(∑ j∈H,(#(G.nb v∩C j): Z))<=(d+b/8+F/4)*n:=by
   have cv:∀ j∈H,(#(G.nb v∩C j): Z)<=(d+b/8+F/4)*(K:Z):=(by intro j hj;rcases kh hj with ⟨_,_,_,hY,df⟩;have hn:#(G.nb v∩C j)<=#(G.nb v∩z j):=k8 (qV (hh j));have bx:(#(G.nb v∩C j): Z)<=(#(G.nb v∩z j): Z):=(by exact_mod_cast hn);have h2:((G.edgeDensity (z i) (z j): Z)+F/4)*(K:Z)<=(d+b/8+F/4)*(K:Z):=qB (by linarith) (j3 _);linarith);have d9:(#H:Z)*(K:Z)<=n:=(by have h1:#H<=k:=(qt _).trans (by simp);have h2:k<=k1:=(by omega);have h3:k1*K<=Fc V:=(by omega);dsimp only[n];exact_mod_cast (zs K (h1.trans h2)).trans h3);have cw:0<=d+b/8+F/4:=(by rcases aR with rfl|rfl <;> linarith)
   calc
    ∑ j∈H,(#(G.nb v∩C j): Z) <=∑ _j∈H,((d+b/8+F/4)*(K:Z)):=zR cv
    _=(d+b/8+F/4)*((#H:Z)*(K:Z)):=by rw[jk,kF];ring
    _<=(d+b/8+F/4)*n:=qG d9 cw
  have dz:(#aa:Z)<=(d+b)*n:=(by have h1:(#aa:Z)<=(#V0:Z)+(m:Z)+(#I:Z)*(m:Z)+(#E:Z)*(m:Z)+∑ j∈H,(#(G.nb v∩C j): Z):=(by exact_mod_cast bt);have cx:F/4*n<=b/256*n:=qB (by linarith) (j3 _);have cy:0<=b*n:=mul_nonneg f.le (j3 _);have c5:(d+b/8+F/4)*n=d*n+b/8*n+F/4*n:=(by ring);have bz:(d+b)*n=d*n+b*n:=(by ring);linarith);have bx:(G.degree v:Z)=((hF d).degree v:Z)+(#aa:Z):=(by exact_mod_cast b9);linarith
 refine ⟨k,m,C,g,o,inferInstance,inferInstance,aZ,bk,bT,hr,hC,b2,?_,aL,b6,?_,?_,?_,?_,?_⟩;{have dA:0<=n:=j3 _;linarith};{intro v hv;exact ⟨a9 d1 (pK rfl) v hv,a9 d2 (pL rfl) v hv⟩};{intro u v ⟨_,i,j,hui,hvj,hk,hu,hd⟩;obtain ⟨cz,dE⟩:=aj i j hu;exact ⟨i,j,hk,hui,hvj,cz,by linarith⟩};{intro u v ⟨_,i,j,hui,hvj,hk,hu,hd⟩;obtain ⟨cz,dE⟩:=aj i j hu;exact ⟨i,j,hk,hui,hvj,cz,by linarith⟩};{intro i j hij;by_cases cf:hQ d1 i j;{left;intro u hu v hv;exact ⟨fun h=>h.1,fun hadj=>⟨hadj,i,j,hu,hv,cf⟩⟩};{right;intro u hu v hv hadj;rcases hadj with ⟨_,i',j',bF,bG,cD⟩;have hi:i'=i:=(by by_contra hk;exact qP (hC hk) bF hu);have hj:j'=j:=(by by_contra hk;exact qP (hC hk) bG hv);subst hi;subst hj;exact cf cD}};{intro i j hij;by_cases cg:hQ d2 i j;{left;intro u hu v hv;exact ⟨fun h=>h.1,fun hadj=>⟨hadj,i,j,hu,hv,cg⟩⟩};{right;intro u hu v hv hadj;rcases hadj with ⟨_,i',j',bF,bG,cD⟩;have hi:i'=i:=(by by_contra hk;exact qP (hC hk) bF hu);have hj:j'=j:=(by by_contra hk;exact qP (hC hk) bG hv);subst hi;subst hj;exact cg cD}}
end
section ListPaths
variable {V:Type*}
def x4 (G:Sg V)(L:List V): Prop:=L.Nodup/\yt G.Adj L
lemma x5 {D:V->V->Prop}(L:List V): yt D L<->∀ k (d:k+1< L.length),D L[k] L[k+1]:=by
 induction L with
 | nil=>simp[yt]
 | cons a rest ih=>
  cases rest with
  | nil=>simp[yt]
  | cons b tail=> simp only[yt,ih];constructor;{rintro ⟨g,f⟩ k d;cases k with | zero=>exact g | succ k'=>exact f k' (by simpa using d)};{intro e;exact ⟨e 0 (by simp),fun k d=>e (k+1) (by simpa using d)⟩}
lemma x6 {D:V->V->Prop}{g h:List V}{u v:V}(i:yt D g)(j:yt D h)(d:g.getLast?=some u)(e:h.head?=some v)(f:D u v): yt D (g++h):=by
 induction g with
 | nil=>simp at d
 | cons a rest ih=>
  cases rest with
  | nil=> simp only[qX,ja] at d;subst d;cases h with | nil=>simp at e | cons b tail=> simp only[jB,ja] at e;subst e;exact ⟨f,j⟩
  | cons b tail=> simp only[List.cons_append];exact ⟨i.1,ih i.2 (by simpa using d)⟩
lemma x7 {D:V->V->Prop}{L:List V}(d:yt D L): yt D L.tail:=by
 cases L with
 | nil=>trivial
 | cons a rest=> cases rest with | nil=>trivial | cons b tail=>exact d.2
lemma x8 {D:V->V->Prop}{L:List V}(d:yt D L): yt D L.dropLast:=by
 induction L with
 | nil=>trivial
 | cons a rest ih=>
  cases rest with
  | nil=>trivial
  | cons b tail=> cases tail with | nil=>trivial | cons c tail2=> exact ⟨d.1,ih d.2⟩
end ListPaths
section
variable {V:Type*} [Ft V] [De V]
lemma x9 (k:ℕ)(a:10<=k): k^3< 2^k:=by
 induction k,a using Nat.le_induction with | base=>norm_num | succ n hn ih=> have e:(n+1)^3<=2*n^3:=(by have b:3*n^2+3*n+1<=n^3:=(by have d:10<=n:=hn;have:3*n^2+3*n+1<=4*n^2:=(by nlinarith);have:4*n^2<=n^3:=(by nlinarith);omega);have:(n+1)^3=n^3+(3*n^2+3*n+1):=(by ring);omega);have f:2^(n+1)=2*2^n:=(by rw[pow_succ,pD]);omega
lemma xA {b a:Z}(d:0< b)(e:0< a)(f:a< 1): ∃ m0:ℕ,0< m0/\∀ m:ℕ,m0<=m->(m:Z)^2*(1-a)^(Nat.floor (b*(m:Z))) < (2:Z)^(-(Nat.ceil (b*a*(m:Z)/4): ℤ)):=by
 let c:=b*a/4;have F:0< c:=(by positivity);let m0:ℕ:=max (Nat.ceil (40/c)+1) (max (Nat.ceil (4/b)+1) (Nat.ceil (1/c^3)+1));refine ⟨m0,by omega,?_⟩;intro m O;have h:40/c<=(m:Z):=(by have r:40/c<=(Nat.ceil (40/c): Z):=kP _;have o:(Nat.ceil (40/c): Z)<=(m:Z):=(by exact_mod_cast (by omega:Nat.ceil (40/c)<=m));linarith);have s:4/b<=(m:Z):=(by have r:4/b<=(Nat.ceil (4/b): Z):=kP _;have o:(Nat.ceil (4/b): Z)<=(m:Z):=(by exact_mod_cast (by omega:Nat.ceil (4/b)<=m));linarith);have t:1/c^3<=(m:Z):=(by have r:1/c^3<=(Nat.ceil (1/c^3): Z):=kP _;have o:(Nat.ceil (1/c^3): Z)<=(m:Z):=(by exact_mod_cast (by omega:Nat.ceil (1/c^3)<=m));linarith);set q:=Nat.floor (b*(m:Z));set L:=Nat.ceil (c*(m:Z));have i:10<=L:=(by have r:(10:Z)<=c*(m:Z):=(by have:=(pc F).mp h;linarith);have o:(10:Z)<=(L:Z):=r.trans (kP _);exact_mod_cast o);have p:(2*L:Z)<=a*(q:Z):=(by have G:b*(m:Z)-1< (q:Z):=zq _;have u:(L:Z)< c*(m:Z)+1:=zx (by positivity);have N:4<=b*(m:Z):=(by have:=(pc d).mp s;linarith);have H:40<=c*(m:Z):=(by have:=(pc F).mp h;linarith);dsimp only[c] at u H;nlinarith);have r:(1-a)^q<=Real.exp (-a*(q:Z)):=by
  have v:1-a<=Real.exp (-a):=(by have:=Real.add_one_le_exp (-a);linarith);have M:0<=1-a:=(by linarith)
  calc
   (1-a)^q<=(Real.exp (-a))^q:=pow_le_pow_left₀ M v q
   _=Real.exp ((q:Z)*(-a)):=(Real.exp_nat_mul (-a) q).symm
   _=Real.exp (-a*(q:Z)):=by ring_nf
 have o:Real.exp (-a*(q:Z))<=(2:Z)^(-(2*L:ℤ)):=by
  have j:Real.exp (-a*(q:Z))<=Real.exp (-(2*L:Z)):=Real.exp_le_exp.mpr (by linarith);have z:(2:Z)<=Real.exp 1:=(by linarith [Real.exp_one_gt_d9]);have A:(2:Z)^(2*L)<=Real.exp (2*L:Z):=by
   calc
    (2:Z)^(2*L)<=(Real.exp 1)^(2*L):=pow_le_pow_left₀ (by norm_num) z _
    _=Real.exp (((2*L:ℕ): Z)*1):=(Real.exp_nat_mul 1 (2*L)).symm
    _=Real.exp (2*L:Z):=by push_cast;ring_nf
  have B:Real.exp (-(2*L:Z))<=((2:Z)^(2*L))⁻¹:=(by rw[Real.exp_neg];exact inv_anti₀ (by positivity) A);have w:((2:Z)^(2*L))⁻¹=(2:Z)^(-(2*L:ℤ)):=(by rw[zpow_neg,show (2*(L:ℤ))=((2*L:ℕ): ℤ) by push_cast;rfl,zpow_natCast]);exact j.trans (B.trans w.le)
 have l:(m:Z)^2< (2:Z)^L:=(by have I:(L:Z)^3< (2:Z)^L:=(by exact_mod_cast x9 L i);have x:(m:Z)^2<=(L:Z)^3:=(by have C:c*(m:Z)<=(L:Z):=kP _;have D:(c*(m:Z))^3<=(L:Z)^3:=pow_le_pow_left₀ (by positivity) C 3;have r:1<=c^3*(m:Z):=(by have:=(pc (pow_pos F 3)).mp t;linarith);have o:(m:Z)^2<=(c*(m:Z))^3:=(by have g:(0:Z)<=(m:Z)^2:=pv _;have:(c*(m:Z))^3=(c^3*(m:Z))*(m:Z)^2:=(by ring);nlinarith);exact o.trans D);linarith);have n:(-(2*L:ℤ))=-(L:ℤ)+-(L:ℤ):=(by omega);have E:(m:Z)^2*(2:Z)^(-(2*L:ℤ))< (2:Z)^(-(L:ℤ)):=by
  rw[n,zpow_add₀ (by norm_num:(2:Z)≠0)];have K:(0:Z)< (2:Z)^(-(L:ℤ)):=(by positivity);have k:(2:Z)^L*(2:Z)^(-(L:ℤ))=1:=(by rw[<- zpow_natCast,<- zpow_add₀ (by norm_num:(2:Z)≠0)];simp)
  calc
   (m:Z)^2*((2:Z)^(-(L:ℤ))*(2:Z)^(-(L:ℤ))) < (2:Z)^L*((2:Z)^(-(L:ℤ))*(2:Z)^(-(L:ℤ))):=mul_lt_mul_of_pos_right l (by positivity)
   _=((2:Z)^L*(2:Z)^(-(L:ℤ)))*(2:Z)^(-(L:ℤ)):=by ring
   _=(2:Z)^(-(L:ℤ)):=by rw[k,one_mul]
 have J:(1-a)^q<=(2:Z)^(-(2*L:ℤ)):=r.trans o;have g:(0:Z)<=(m:Z)^2:=pv _;have y:L=Nat.ceil (b*a*(m:Z)/4):=(by dsimp only[L,c];congr 1;ring);rw[<- y];exact (qG J g).trans_lt E
end
section DFSPath
variable {V:Type*} [De V]
def xB (G:Sg V)(X Y:Fs V)(L:List V): Prop:=x4 G L/\(∀ v∈L,v∈X∪Y)/\(∀ k (hk:k+1< L.length),(L[k]∈X/\L[k+1]∈Y)\/(L[k]∈Y/\L[k+1]∈X))
theorem xC (G:Sg V)[Dr G.Adj]{X Y:Fs V}(f:Disjoint X Y){r:ℕ}(j:0< r)(g:r<=#Y)(i:#Y<=#X)(e:∀ S⊆X,∀ T⊆Y,r<=#S->r<=#T->∃ x∈S,∃ y∈T,G.Adj x y): ∃ L:List V,xB G X Y L/\#Y-2*r<=#(L.tf∩Y)/\(∀ v∈L,v∈X∪Y):=by
 let q:V->V->Prop:=fun u v=>G.Adj u v/\((u∈X/\v∈Y)\/(u∈Y/\v∈X));have hg:∀ M:ℕ,∀ (l:List V) (D U:Fs V),2*#U+l.length=M->l.Nodup->yt q l->(∀ v∈l,v∈X∪Y)->D⊆X∪Y->U⊆X∪Y->Disjoint l.tf D->Disjoint l.tf U->Disjoint D U->l.tf∪D∪U=X∪Y->(∀ d∈D,∀ u∈U,¬ q d u)->#(D∩X)<=r->#(D∩Y)<=r->∃ L:List V,xB G X Y L/\#Y-2*r<=#(L.tf∩Y):=by
  intro M
  induction M using qS with
  | _ M ih=>
   intro l D U hM h6 B o A m h7 Q J w p hs ht;by_cases K:#(D∩X)=r\/#(D∩Y)=r
   {
    have a2:xB G X Y l:=(by refine ⟨⟨h6,?_⟩,o,?_⟩;{rw[x5] at B ⊢;intro k hk;exact (B k hk).1};{rw[x5] at B;intro k hk;exact (B k hk).2});refine ⟨l,a2,?_⟩;have hW:#(l.tf∩Y)+#(D∩Y)+#(U∩Y)=#Y:=(by have hh:Disjoint (l.tf∩Y) (D∩Y):=ke jc jc h7;have hi:Disjoint ((l.tf∩Y)∪(D∩Y)) (U∩Y):=qT ⟨ke jc jc Q,ke jc jc J⟩;rw[<- ze hh,<- ze hi,<- qF,<- qF,w,inter_eq_right.mpr zJ]);have hX:#(l.tf∩X)+#(D∩X)+#(U∩X)=#X:=(by have hh:Disjoint (l.tf∩X) (D∩X):=ke jc jc h7;have hi:Disjoint ((l.tf∩X)∪(D∩X)) (U∩X):=qT ⟨ke jc jc Q,ke jc jc J⟩;rw[<- ze hh,<- ze hi,<- qF,<- qF,w,inter_eq_right.mpr jd]);rcases K with hz|hA;{have hY:#(U∩Y)< r:=(by by_contra R;push Not at R;obtain ⟨x,hx,y,hy,E⟩:=e (D∩X) zI (U∩Y) zI (hz▸pP) R;exact p x (ky hx).1 y (ky hy).1 ⟨E,pK ⟨(ky hx).2,(ky hy).2⟩⟩);omega}
    {
     have hZ:#(U∩X)< r:=(by by_contra R;push Not at R;obtain ⟨x,hx,y,hy,E⟩:=e (U∩X) zI (D∩Y) zI R (hA▸pP);exact p y (ky hy).1 x (ky hx).1 ⟨E.symm,pL ⟨(ky hy).2,(ky hx).2⟩⟩);have O:∀ L:List V,L.Nodup->yt q L->(∀ v∈L,v∈X∪Y)->#(L.tf∩X)<=#(L.tf∩Y)+1:=by
      intro L
      induction hlen:L.length using qS generalizing L with
      | _ n ihL=>
       cases L with
       | nil=>simp
       | cons a rest=>
        intro N h8 hw
        cases rest with
        | nil=> have hj:#({a}∩X)<=1:=(k8 jc).trans (by simp);simpa using hj.trans (jK 1 _)
        | cons b tail=>
        have P:tail.Nodup:=(z8 (z8 N).2).2;have hB:a≠b:=fun h=> (z8 N).1 (h▸zA ..);have s:a∉tail:=fun h=> (z8 N).1 (zv b h);have t:=(z8 (z8 N).2).1;have F:yt q tail:=(by cases tail with | nil=>trivial | cons c tail2=>exact h8.2.2);have H:∀ v∈tail,v∈X∪Y:=fun v hv=> hw v (zv a (zv b hv));have a0:=ihL tail.length (by simp[<- hlen]) tail rfl P F H;have hl:=h8.1.2;have hD:(a::b::tail).tf=insert a (insert b tail.tf):=(by simp);rw[hD];rcases hl with ⟨hS,hT⟩|⟨hU,hV⟩;{have hE:=qP f hS;have hF:=qK f hT;have h1:insert a (insert b tail.tf)∩X=insert a (tail.tf∩X):=(by ext v;simp only[pr,pl];constructor;{rintro ⟨rfl|rfl|hv,hvX⟩;{exact pK rfl};{exact (hF hvX).elim};{exact pL ⟨hv,hvX⟩}};{rintro (rfl|⟨hv,hvX⟩);{exact ⟨pK rfl,hS⟩};{exact ⟨pL (pL hv),hvX⟩}});have h2:insert a (insert b tail.tf)∩Y=insert b (tail.tf∩Y):=(by ext v;simp only[pr,pl];constructor;{rintro ⟨rfl|rfl|hv,hvY⟩;{exact (hE hvY).elim};{exact pK rfl};{exact pL ⟨hv,hvY⟩}};{rintro (rfl|⟨hv,hvY⟩);{exact ⟨pL (pK rfl),hT⟩};{exact ⟨pL (pL hv),hvY⟩}});rw[h1,h2,zi (fun h=>s (qd (ky h).1)),zi (fun h=>t (qd (ky h).1))];omega};{have hG:=qK f hU;have hH:=qP f hV;have h1:insert a (insert b tail.tf)∩X=insert b (tail.tf∩X):=(by ext v;simp only[pr,pl];constructor;{rintro ⟨rfl|rfl|hv,hvX⟩;{exact (hG hvX).elim};{exact pK rfl};{exact pL ⟨hv,hvX⟩}};{rintro (rfl|⟨hv,hvX⟩);{exact ⟨pL (pK rfl),hV⟩};{exact ⟨pL (pL hv),hvX⟩}});have h2:insert a (insert b tail.tf)∩Y=insert a (tail.tf∩Y):=(by ext v;simp only[pr,pl];constructor;{rintro ⟨rfl|rfl|hv,hvY⟩;{exact pK rfl};{exact (hH hvY).elim};{exact pL ⟨hv,hvY⟩}};{rintro (rfl|⟨hv,hvY⟩);{exact ⟨pK rfl,hU⟩};{exact ⟨pL (pL hv),hvY⟩}});rw[h1,h2,zi (fun h=>t (qd (ky h).1)),zi (fun h=>s (qd (ky h).1))];omega}
     have a7:=O l h6 B o;omega
    }
   }
   {
    push Not at K;have a1:#(D∩X)< r:=lt_of_le_of_ne hs K.1;have hc:#(D∩Y)< r:=lt_of_le_of_ne ht K.2
    cases l with
    | nil=> have hI:U.Nonempty:=(by by_contra hm;have a5:U=∅:=q6 hm;have hJ:D=X∪Y:=(by simpa[a5] using w);have:D∩Y=Y:=(by rw[hJ];exact inter_eq_right.mpr zJ);rw[this] at hc;omega);obtain ⟨u,z⟩:=hI;let U':=U.erase u;have W:#U'=#U-1:=jb z;have hn:0< #U:=k5 ⟨u,z⟩;refine ih (2*#U'+1) (by omega) [u] D U' rfl (zt u) trivial (fun v hv=>by rw[List.mem_singleton.mp hv];exact m z) A (kB u U |>.trans m) ?_ ?_ ?_ ?_ ?_ hs ht;{rw[qg,qh,jH,disjoint_singleton_left];exact qK J z};{simp[U']};{exact qx (kB u U) J};{ext v;simp only[qg,qh,jH,ps,km,U',pu];have h0:v∈D\/v∈U<->v∈X∪Y:=(by rw[<- w];simp);constructor;{rintro ((rfl|hvD)|⟨_,hvU⟩);{exact k3 (m z)};{exact k3 (A hvD)};{exact k3 (m hvU)}};{intro hQ;rcases h0.mpr (mem_union.mpr hQ) with hvD|hvU;{exact pK (pL hvD)};{by_cases h3:v=u;{exact pK (pK h3)};{exact pL ⟨h3,hvU⟩}}}};{intro d hd v hv;exact p d hd v (ju hv)}
    | cons head rest=> by_cases ho:∃ u∈U,q u head;{obtain ⟨u,z,hq⟩:=ho;let U':=U.erase u;have hn:0< #U:=k5 ⟨u,z⟩;have W:#U'=#U-1:=jb z;have h4:u∉head::rest:=fun h=> qP Q (qc h) z;have he:=qK J z;refine ih (2*#U'+(u::head::rest).length) (by simp only[js] at hM ⊢;omega) (u::head::rest) D U' rfl (List.nodup_cons.mpr ⟨h4,h6⟩) ⟨hq,B⟩ ?_ A (kB u U |>.trans m) ?_ ?_ ?_ ?_ ?_ hs ht;{intro v hv;rcases List.mem_cons.mp hv with rfl|hv';{exact m z};{exact o v hv'}};{rw[qg,disjoint_insert_left];exact ⟨he,h7⟩};{rw[qg,disjoint_insert_left];exact ⟨notMem_erase u U,qx (kB u U) Q⟩};{exact qx (kB u U) J};{ext v;have h0:v∈(head::rest).tf∪D∪U<->v∈X∪Y:=(by rw[w]);simp only[qg,ps,pl,U',pu,qe] at h0 ⊢;by_cases h3:v=u;{subst h3;simp[k3 (m z)]};{simp[h3,h0]}};{intro d hd v hv;exact p d hd v (ju hv)}};{push Not at ho;let D':=insert head D;have C:=(z8 h6).1;have hp:=qP h7 (qc (zA ..));have I:=qP Q (qc (zA ..));have hK:#(D'∩X)<=r:=(by have hj:#(D'∩X)<=#(D∩X)+1:=(by have h5:D'∩X⊆insert head (D∩X):=(by intro v hv;rcases ky hv with ⟨h9,hvX⟩;rcases mem_insert.mp h9 with rfl|hvD;{exact jF _ _};{exact je (kg ⟨hvD,hvX⟩)});exact (k8 h5).trans (jV _ _));omega);have hN:#(D'∩Y)<=r:=(by have hj:#(D'∩Y)<=#(D∩Y)+1:=(by have h5:D'∩Y⊆insert head (D∩Y):=(by intro v hv;rcases ky hv with ⟨h9,hvY⟩;rcases mem_insert.mp h9 with rfl|hvD;{exact jF _ _};{exact je (kg ⟨hvD,hvY⟩)});exact (k8 h5).trans (jV _ _));omega);refine ih (2*#U+rest.length) (by simp only[js] at hM;omega) rest D' U rfl (z8 h6).2 (x7 B) (fun v hv=>o v (zv head hv)) (insert_subset (o head (zA ..)) A) m ?_ ?_ ?_ ?_ ?_ hK hN;{simp only[D',disjoint_insert_right];exact ⟨fun h=>C (qd h),qy (fun v hv=>qc (zv head (qd hv))) h7⟩};{exact qy (fun v hv=>qc (zv head (qd hv))) Q};{simp only[D',disjoint_insert_left];exact ⟨I,J⟩};{ext v;have h0:v∈(head::rest).tf∪D∪U<->v∈X∪Y:=(by rw[w]);simp only[qg,D',ps,pl] at h0 ⊢;tauto};{intro d hd u hu;rcases mem_insert.mp hd with rfl|hdD;{intro E;exact ho u hu ⟨E.1.symm,E.2.symm.imp And.symm And.symm⟩};{exact p d hdD u hu}}}
   }
 obtain ⟨L,hL,hf⟩:=hg (2*#(X∪Y)+0) [] ∅ (X∪Y) rfl jY trivial (by simp) (k7 _) pm (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp);exact ⟨L,hL,hf,hL.2.1⟩
lemma xD {G:Sg V}{X Y:Fs V}(d:Disjoint X Y){L:List V}(f:xB G X Y L)(j:3<=#(L.tf∩Y)): ∃ (g:List V) (e i:V),g.head?=some e/\g.getLast?=some i/\e∈X/\i∈Y/\xB G X Y g/\g.tf⊆L.tf/\#(g.tf∩X)=#(g.tf∩Y)/\#(L.tf∩Y)-2<=#(g.tf∩Y):=by
 have U:∀ M:List V,xB G X Y M->(∃ x∈X,M.head?=some x)->(∃ y∈Y,M.getLast?=some y)->#(M.tf∩X)=#(M.tf∩Y):=by
  intro M
  induction hn:M.length using qS generalizing M with
  | _ n ih=>
   intro hM ⟨hx,h6,P⟩ ⟨hy,hw,Q⟩
   cases M with
   | nil=>simp at P
   | cons a rest=>
    simp only[jB,ja] at P;subst P
    cases rest with
    | nil=> simp only[qX,ja] at Q;subst Q;exact (qP d h6 hw).elim
    | cons b tail=>
     have hq:=hM.2.2 0 (by simp);simp only[List.getElem_cons_zero,zc] at hq;have hg:b∈Y:=(by rcases hq with ⟨_,h⟩|⟨h,_⟩;{exact h};{exact (qP d h6 h).elim});have hb:=qP d h6;have W:=qK d hg;have H:a∉tail:=fun h=> (z8 hM.1.1).1 (zv b h);have I:=(z8 (z8 hM.1.1).2).1
     cases tail with
     | nil=> have h1:({a,b}: Fs V)∩X={a}:=(by ext z;simp only[pr,pl,km];constructor;{rintro ⟨rfl|rfl,hzX⟩;{rfl};{exact (W hzX).elim}};{rintro rfl;exact ⟨pK rfl,h6⟩});have h2:({a,b}: Fs V)∩Y={b}:=(by ext z;simp only[pr,pl,km];constructor;{rintro ⟨rfl|rfl,hzY⟩;{exact (hb hzY).elim};{rfl}};{rintro rfl;exact ⟨pL rfl,hg⟩});simp[h1,h2]
     | cons c tail2=> have hr:=hM.2.2 1 (by simp);simp only[zc,List.getElem_cons_zero] at hr;have hA:c∈X:=(by rcases hr with ⟨h,_⟩|⟨_,h⟩;{exact (W h).elim};{exact h});have J:xB G X Y (c::tail2):=(by refine ⟨⟨(z8 (z8 hM.1.1).2).2,hM.1.2.2.2⟩,fun v hv=>hM.2.1 v (zv a (zv b hv)),fun k hk=>?_⟩;have p:=hM.2.2 (k+2) (by simp at hk ⊢;omega);simpa[Nat.add_assoc] using p);have h8:(c::tail2).getLast?=some hy:=(by simpa using Q);have hB:=ih (c::tail2).length (by simp[<- hn]) (c::tail2) rfl J ⟨c,hA,rfl⟩ ⟨hy,hw,h8⟩;have hs:(a::b::c::tail2).tf=insert a (insert b (c::tail2).tf):=(by simp);rw[hs];have h1:insert a (insert b (c::tail2).tf)∩X=insert a ((c::tail2).tf∩X):=(by ext z;simp only[pr,pl];constructor;{rintro ⟨rfl|rfl|hz,hzX⟩;{exact pK rfl};{exact (W hzX).elim};{exact pL ⟨hz,hzX⟩}};{rintro (rfl|⟨hz,hzX⟩);{exact ⟨pK rfl,h6⟩};{exact ⟨pL (pL hz),hzX⟩}});have h2:insert a (insert b (c::tail2).tf)∩Y=insert b ((c::tail2).tf∩Y):=(by ext z;simp only[pr,pl];constructor;{rintro ⟨rfl|rfl|hz,hzY⟩;{exact (hb hzY).elim};{exact pK rfl};{exact pL ⟨hz,hzY⟩}};{rintro (rfl|⟨hz,hzY⟩);{exact ⟨pL (pK rfl),hg⟩};{exact ⟨pL (pL hz),hzY⟩}});rw[h1,h2,zi (fun h=>H (qd (ky h).1)),zi (fun h=>I (qd (ky h).1)),hB]
 have K:3<=L.length:=(by have h1:#(L.tf∩Y)<=#L.tf:=k8 jc;have h2:#L.tf=L.length:=qj f.1.1;omega);have hh:L≠[]:=(by intro h;simp[h] at K);obtain ⟨h0,r0,rfl⟩:∃ a r,L=a::r:=q9 hh;let u:List V:=if h0∈X then h0::r0 else r0;have o:xB G X Y u:=(by dsimp only[u];split_ifs;{exact f};{refine ⟨⟨(z8 f.1.1).2,x7 f.1.2⟩,fun v hv=>f.2.1 v (zv h0 hv),fun k hk=>?_⟩;have p:=f.2.2 (k+1) (by simp at hk ⊢;omega);simpa[Nat.add_assoc] using p});have q:2<=u.length:=(by dsimp only[u];split_ifs <;> (simp at K ⊢;omega));have N:∃ e∈X,u.head?=some e:=by
  dsimp only[u];split_ifs with hx;{exact ⟨h0,hx,rfl⟩}
  {
   cases r0 with
   | nil=>simp at K
   | cons h1 r1=> have p:=f.2.2 0 (by simp);simp only[List.getElem_cons_zero,zc] at p;rcases p with ⟨h,_⟩|⟨_,h⟩;{exact (hx h).elim};{exact ⟨h1,h,rfl⟩}
  }
 have h3:u.tf⊆(h0::r0).tf:=(by dsimp only[u];split_ifs;{exact pm};{intro v hv;exact qc (zv h0 (qd hv))});have hi:#((h0::r0).tf∩Y)-1<=#(u.tf∩Y):=(by dsimp only[u];split_ifs;{omega};{have h4:(h0::r0).tf∩Y⊆insert h0 (r0.tf∩Y):=(by intro v hv;rcases ky hv with ⟨h7,ho⟩;simp only[qg,pl] at h7 ⊢;rcases h7 with rfl|hvr;{exact pK rfl};{exact pL (kg ⟨hvr,ho⟩)});have hC:=(k8 h4).trans (jV _ _);omega});have R:u≠[]:=(by intro h;simp[h] at q);let m:List V:=u.dropLast;let t:V:=u.getLast R;have l:u=m++[t]:=(q5 R).symm;let T:List V:=if t∈Y then u else m;have D:xB G X Y T:=(by dsimp only[T];split_ifs;{exact o};{have hj:u.dropLast=m:=(by rw[l,List.dropLast_concat]);rw[<- hj];refine ⟨⟨o.1.1.sublist (List.dropLast_sublist u),x8 o.1.2⟩,fun v hv=>o.2.1 v (List.dropLast_subset u hv),fun k hk=>?_⟩;have hD:k+1< u.length:=(by rw[List.length_dropLast] at hk;omega);have h1:u.dropLast[k]=u[k]:=List.getElem_dropLast (by omega);have h2:u.dropLast[k+1]=u[k+1]:=List.getElem_dropLast (by omega);rw[h1,h2];exact o.2.2 k hD});have h5:T.tf⊆u.tf:=(by dsimp only[T];split_ifs;{exact pm};{intro v hv;rw[l];exact qc (zu [t] (qd hv))});have hl:#(u.tf∩Y)-1<=#(T.tf∩Y):=(by dsimp only[T];split_ifs;{omega};{have h4:u.tf∩Y⊆insert t (m.tf∩Y):=(by intro v hv;rcases ky hv with ⟨h7,ho⟩;rw[l,qf,qg,qh,jH] at h7;rcases k3 h7 with hH|hI;{exact je (kg ⟨hH,ho⟩)};{rw[jt hI];exact jF _ _});have hC:=(k8 h4).trans (jV _ _);omega});obtain ⟨e,hd,w⟩:=N;have C:T.head?=some e:=(by dsimp only[T];split_ifs;{exact w};{have s:m≠[]:=(by intro h;rw[l,h] at q;simp at q);rw[l] at w;cases hinit_eq:m with | nil=>exact (s hinit_eq).elim | cons a rest=>rw[hinit_eq] at w;simpa using w});have O:∃ i∈Y,T.getLast?=some i:=(by dsimp only[T];split_ifs with S;{exact ⟨t,S,by rw[l];simp⟩};{have s:m≠[]:=(by intro h;rw[l,h] at q;simp at q);let A:=m.dropLast;let B:=m.getLast s;have hinit_eq:m=A++[B]:=(q5 s).symm;have ht:A.length+1< u.length:=(by rw[l,hinit_eq];simp);have p:=o.2.2 A.length ht;have E:u=A++[B,t]:=(by rw[l,hinit_eq,zZ];rfl);have hE:u[A.length]=B:=(by rw[zO E _];simp[qE]);have hF:u[A.length+1]=t:=(by rw[zO E _];simp[qE]);rw[hE,hF] at p;have h9:B∈Y:=(by rcases p with ⟨_,h⟩|⟨h,_⟩;{exact (S h).elim};{exact h});exact ⟨B,h9,by rw[hinit_eq];simp⟩});obtain ⟨i,he,F⟩:=O;have hu:=U T D ⟨e,hd,C⟩ ⟨i,he,F⟩;exact ⟨T,e,i,C,F,hd,he,D,h5.trans h3,hu,by omega⟩
end DFSPath
section
variable {V:Type*} [Ft V] [De V]
def xE (G:Sg V)(T:V × V × V × V)(x y:V): Prop:=
 let (u1,v1,u2,v2):=T
 u1≠u2/\v1≠v2/\
 G.Adj u1 v1/\G.Adj v1 u2/\G.Adj u2 v2/\
 G.Adj y u1/\G.Adj y u2/\G.Adj x v1/\G.Adj x v2
instance instDecidableAbsorbs4 (G:Sg V) [Dr G.Adj] (T:V × V × V × V) (x y:V):
  Decidable (xE G T x y):=by
 rcases T with ⟨a,b,d,e⟩;unfold xE
 infer_instance
def xF (T:V × V × V × V): Fs V:={T.1,T.2.1,T.2.2.1,T.2.2.2}
lemma xG {G:Sg V}[Dr G.Adj]{e d:Z}(k:0< e)(g:0< d)(l:d<=1)(i:e<=d^2/32){A B:Fs V}{m:ℕ}(n:Disjoint A B)(a:#A=m)(b:#B=m)(j:32/d^2<=(m:Z))(f:xw G e d A B)(x:V)(o:x∈A)(y:V)(q:y∈B): d^7/128*(m:Z)^4<=(#((A ×ˢ B ×ˢ A ×ˢ B).filter fun T=>xE G T x y): Z):=by
 have Y:(0:Z)< (m:Z):=jX (by positivity) j;have ht:A.Nonempty:=kU (a.symm▸j5 Y);have hw:B.Nonempty:=kU (b.symm▸j5 Y);have hz:d<=(G.edgeDensity A B:Z):=f.le_edgeDensity ht hw;set J:=G.nb x∩B;set H:=G.nb y∩A;have ha:d*(m:Z)<=(#J:Z):=(by rw[<- b];exact f.2.1 x o);have hc:d*(m:Z)<=(#H:Z):=(by rw[<- a];exact f.2.2 y q);have hj:J.Nonempty:=kU (j5 (jX (by positivity) ha));have hk:H.Nonempty:=kU (j5 (jX (by positivity) hc));let E:=B.filter fun v=>(#(G.nb v∩H): Z)<=((G.edgeDensity B A:Z)-e)*(#H:Z);let F:=A.filter fun u=>(#(G.nb u∩J): Z)<=((G.edgeDensity A B:Z)-e)*(#J:Z);have hH:(#E:Z)< (m:Z)*e:=(by have h:=xt f.1.symm hw zI (by rw[a];nlinarith [pv d]) hk;rwa[b] at h);have hI:(#F:Z)< (m:Z)*e:=(by have h:=xt f.1 ht zI (by rw[b];nlinarith [pv d]) hj;rwa[a] at h);let s:=J\E;have I:d/2*(m:Z)<=(#s:Z):=by
  have he:J⊆s∪E:=fun v hv=>by
   by_cases hb:v∈E;{exact jG _ hb};{exact jW _ (kf ⟨hv,hb⟩)}
  have C:#J<=#s+#E:=(k8 he).trans (kl _ _);have hf:(#J:Z)<=(#s:Z)+(#E:Z):=(by exact_mod_cast C);nlinarith [pv d]
 have hl:d/2<=d-e:=(by nlinarith [pv d]);have hV:(1:Z)<=d^2/4*(m:Z):=(by have:=(pc (kp g)).mp j;linarith);have hK:e*(m:Z)<=d^2/4*(m:Z):=(by nlinarith);let h0:=(A ×ˢ B ×ˢ A ×ˢ B).filter fun T=>xE G T x y;have hn:d^7/128*(m:Z)^4<=(#h0:Z):=by
  let t:V->Fs V:=fun r=>(G.nb r∩H)\F;let w:V->V->Fs V:=fun r u2=>(G.nb r∩H).erase u2;let z:V->V->Fs V:=fun r u2=>(G.nb u2∩J).erase r;let D:Fs (V × V × V × V):=s.biUnion fun r=> (t r).biUnion fun u2=> (w r u2).biUnion fun u1=> (z r u2).image fun v2=>(u1,r,u2,v2);have L:D⊆h0:=(by intro T hT;simp only[D,pa,pt] at hT;rcases hT with ⟨r,hr,u2,hs,u1,hS,v2,hU,rfl⟩;have h3:r∈J:=(kx hr).1;have P:=(ky h3).2;have hL:=(qb G x r).mp (ky h3).1;have h4:u2∈G.nb r∩H:=(kx hs).1;have hA:=(qb G r u2).mp (ky h4).1;have h5:u2∈H:=(ky h4).2;have Q:=(ky h5).2;have hM:=(qb G y u2).mp (ky h5).1;have ho:=jI hS;have h6:u1∈G.nb r∩H:=ju hS;have hB:=((qb G r u1).mp (ky h6).1).symm;have h7:u1∈H:=(ky h6).2;have hC:=(ky h7).2;have hN:=(qb G y u1).mp (ky h7).1;have hp:=jI hU;have h8:v2∈G.nb u2∩J:=ju hU;have hD:=(qb G u2 v2).mp (ky h8).1;have h9:v2∈J:=(ky h8).2;have hE:=(ky h9).2;have hO:=(qb G x v2).mp (ky h9).1;refine jS ⟨jD ⟨hC,jD ⟨P,jD ⟨Q,hE⟩⟩⟩,ho,hp.symm,hB,hA,hD,hN,hM,hL,hO⟩);have K:#D=∑ r∈s,∑ u2∈t r,#(w r u2)*#(z r u2):=(by dsimp only[D];rw[k9];{refine jj rfl fun r _=>?_;rw[k9];{refine jj rfl fun u2 _=>?_;rw[k9];{rw[jj rfl fun u1 _=> qU _ (fun _ _ h=>by injection h with _ h1;injection h1 with _ h2;injection h2)];rw[jk,pb]};{intro u1 _ hY _ hg;dsimp only[Function.onFun];rw[zo];intro T h1 h2;rcases kz h1 with ⟨_,_,rfl⟩;rcases kz h2 with ⟨_,_,hh⟩;exact hg (p4 Prod.fst hh).symm}};{intro u2 _ hZ _ hg;dsimp only[Function.onFun];rw[zo];intro T h1 h2;simp only[pa,pt] at h1 h2;rcases h1 with ⟨_,_,_,_,rfl⟩;rcases h2 with ⟨_,_,_,_,hh⟩;exact hg (p4 (fun p=>p.2.2.1) hh).symm}};{intro r _ a0 _ hg;dsimp only[Function.onFun];rw[zo];intro T h1 h2;simp only[pa,pt] at h1 h2;rcases h1 with ⟨_,_,_,_,_,_,rfl⟩;rcases h2 with ⟨_,_,_,_,_,_,hh⟩;exact hg (p4 (fun p=>p.2.1) hh).symm});have hq:∀ r∈s,(d^2/4*(m:Z))^3<=∑ u2∈t r,(#(w r u2): Z)*(#(z r u2): Z):=by
   intro r hr;have P:=(ky (kx hr).1).2;have M:r∉E:=(kx hr).2;have hP:d^2/2*(m:Z)<=(#(G.nb r∩H): Z):=(by have hW:((G.edgeDensity B A:Z)-e)*(#H:Z)< (#(G.nb r∩H): Z):=(by by_contra C;push Not at C;exact M (jS ⟨P,C⟩));have hQ:d<=(G.edgeDensity B A:Z):=(by rw[jx];exact hz);nlinarith);have R:d^2/4*(m:Z)<=(#(t r): Z):=by
    have he:G.nb r∩H⊆t r∪F:=fun u hu=>by
     by_cases hb:u∈F;{exact jG _ hb};{exact jW _ (kf ⟨hu,hb⟩)}
    have C:#(G.nb r∩H)<=#(t r)+#F:=(k8 he).trans (kl _ _);have hf:(#(G.nb r∩H): Z)<=(#(t r): Z)+(#F:Z):=(by exact_mod_cast C);linarith
   have hF:∀ u2∈t r,(d^2/4*(m:Z))*(d^2/4*(m:Z))<=(#(w r u2): Z)*(#(z r u2): Z):=(by intro u2 hs;have Q:=(ky (ky (kx hs).1).2).2;have N:u2∉F:=(kx hs).2;have hR:d^2/2*(m:Z)<=(#(G.nb u2∩J): Z):=(by have hW:((G.edgeDensity A B:Z)-e)*(#J:Z)< (#(G.nb u2∩J): Z):=(by by_contra C;push Not at C;exact N (jS ⟨Q,C⟩));nlinarith);have S:d^2/4*(m:Z)<=(#(w r u2): Z):=(by have C:#(G.nb r∩H)-1<=#(w r u2):=(by dsimp only[w];by_cases O:u2∈G.nb r∩H;{rw[jb O]};{rw[zK O];omega});have U:1<=#(G.nb r∩H):=(by have:(1:Z)<=(#(G.nb r∩H): Z):=(by linarith);exact_mod_cast this);have hf:(#(G.nb r∩H): Z)-1<=(#(w r u2): Z):=(by rw[<- kK,<- ks U];exact_mod_cast C);linarith);have W:d^2/4*(m:Z)<=(#(z r u2): Z):=(by have C:#(G.nb u2∩J)-1<=#(z r u2):=(by dsimp only[z];by_cases O:r∈G.nb u2∩J;{rw[jb O]};{rw[zK O];omega});have U:1<=#(G.nb u2∩J):=(by have:(1:Z)<=(#(G.nb u2∩J): Z):=(by linarith);exact_mod_cast this);have hf:(#(G.nb u2∩J): Z)-1<=(#(z r u2): Z):=(by rw[<- kK,<- ks U];exact_mod_cast C);linarith);exact mul_le_mul S W (by positivity) (j3 _))
   calc
    (d^2/4*(m:Z))^3 =(d^2/4*(m:Z))*((d^2/4*(m:Z))*(d^2/4*(m:Z))):=by ring
    _<=(#(t r): Z)*((d^2/4*(m:Z))*(d^2/4*(m:Z))):=qB R (by positivity)
    _=∑ a1∈t r,((d^2/4*(m:Z))*(d^2/4*(m:Z))):=by rw[jk,kF]
    _<=∑ u2∈t r,(#(w r u2): Z)*(#(z r u2): Z):=zR hF
  have X:d^7/128*(m:Z)^4<=(#D:Z):=by
   have hG:(#D:Z)=∑ r∈s,∑ u2∈t r,(#(w r u2): Z)*(#(z r u2): Z):=(by rw[K];push_cast;rfl);rw[hG]
   calc
    d^7/128*(m:Z)^4=(d/2*(m:Z))*(d^2/4*(m:Z))^3:=by ring
    _<=(#s:Z)*(d^2/4*(m:Z))^3:=qB I (by positivity)
    _=∑ a2∈s,(d^2/4*(m:Z))^3:=by rw[jk,kF]
    _<=∑ r∈s,∑ u2∈t r,(#(w r u2): Z)*(#(z r u2): Z):=zR hq
  exact X.trans (j4 (k8 L))
 exact hn
def xH (T:V × V × V × V): Option (V × V)->List V | none=>[T.1,T.2.1,T.2.2.1,T.2.2.2] | some (x,y)=>[T.1,y,T.2.2.1,T.2.1,x,T.2.2.2]
lemma xI (T:V × V × V × V)(o:Option (V × V)): (xH T o).head?=some T.1:=by
 cases o with | none=>rfl | some p=>rfl
lemma xJ (T:V × V × V × V)(o:Option (V × V)): (xH T o).getLast?=some T.2.2.2:=by
 cases o with | none=>rfl | some p=>rfl
lemma xK (T:V × V × V × V)(o:Option (V × V)): (xH T o).tf=match o with | none=>xF T | some (x,y)=>xF T∪{x,y}:=by
 cases o with
 | none=> ext z;simp[xH,xF]
 | some p=> rcases p with ⟨x,y⟩;ext z;simp[xH,xF];tauto
lemma xL {G:Sg V}{T:V × V × V × V}{A B:Fs V}(d:Disjoint A B)(a:T.1∈A/\T.2.1∈B/\T.2.2.1∈A/\T.2.2.2∈B)(b:T.1≠T.2.2.1/\T.2.1≠T.2.2.2/\G.Adj T.1 T.2.1/\G.Adj T.2.1 T.2.2.1/\G.Adj T.2.2.1 T.2.2.2)(o:Option (V × V))(e:∀ p,o=some p->p.1∈A/\p.2∈B/\p.1∉xF T/\p.2∉xF T/\xE G T p.1 p.2): x4 G (xH T o):=by
 rcases T with ⟨s,t,w,z⟩;rcases a with ⟨i,j,k,l⟩;rcases b with ⟨q,r,L,K,M⟩;have f:∀ u∈A,∀ v∈B,u≠v:=fun u hu v hv heq=> qP d hu (heq▸hv)
 cases o with
 | none=> refine ⟨?_,L,K,M,trivial⟩;simp only[xH,j8,kc,jv,p7,pO,jh,jY,p6];exact ⟨⟨f s i t j,q,f s i z l⟩,⟨(f w k t j).symm,r⟩,f w k z l⟩
 | some p=> rcases p with ⟨x,y⟩;obtain ⟨I,J,m,n,C⟩:=e (x,y) rfl;rcases C with ⟨_,_,_,_,_,D,E,F,H⟩;have g:x≠s/\x≠t/\x≠w/\x≠z:=(by simp only[xF,pl,km,pO] at m;exact m);have h:y≠s/\y≠t/\y≠w/\y≠z:=(by simp only[xF,pl,km,pO] at n;exact n);refine ⟨?_,D.symm,E,K.symm,F.symm,H,trivial⟩;simp only[xH,j8,kc,jv,p7,pO,jh,jY,p6];exact ⟨⟨h.1.symm,q,f s i t j,g.1.symm,f s i z l⟩,⟨h.2.2.1,h.2.1,(f x I y J).symm,h.2.2.2⟩,⟨f w k t j,g.2.2.1.symm,f w k z l⟩,⟨g.2.1.symm,r⟩,g.2.2.2⟩
def xM {q:ℕ}(segs:Fin q->List V)(Ts:Fin q->V × V × V × V)(assign:Fin q->Option (V × V)): List V:=(ko q).flatMap fun i=>segs i++xH (Ts i) (assign i)
lemma xN {q:ℕ}(b:Fin q->List V)(d:Fin q->V × V × V × V)(a:Fin q->Option (V × V)): (xM b d a).tf=(uB fun i:Fin q=>(b i).tf)∪(uB fun i:Fin q=>(xH (d i) (a i)).tf):=by
 ext v;simp only[xM,qe,List.mem_flatMap,List.mem_finRange,p5,j9,ps,pa,pz];constructor;{rintro ⟨i,h|h⟩;{exact pK ⟨i,h⟩};{exact pL ⟨i,h⟩}};{rintro (⟨i,h⟩|⟨i,h⟩);{exact ⟨i,pK h⟩};{exact ⟨i,pL h⟩}}
lemma xO {G:Sg V}{A B:Fs V}(w:Disjoint A B){q:ℕ}(v:0< q)(e:Fin q->List V)(m:Fin q->V × V × V × V)(d:Fin q->Option (V × V))(o:∀ i,x4 G (e i))(l:∀ i,e i≠[])(s:∀ i,∀ last∈(e i).getLast?,G.Adj last (m i).1)(t:∀ (i:ℕ) (C:i+1< q),∀ hd∈(e ⟨i+1,C⟩).head?,G.Adj (m ⟨i,by omega⟩).2.2.2 hd)(f:∀ i,(m i).1∈A/\(m i).2.1∈B/\(m i).2.2.1∈A/\(m i).2.2.2∈B/\(m i).1≠(m i).2.2.1/\(m i).2.1≠(m i).2.2.2/\G.Adj (m i).1 (m i).2.1/\G.Adj (m i).2.1 (m i).2.2.1/\G.Adj (m i).2.2.1 (m i).2.2.2)(u:Pairwise fun i j=>Disjoint (e i).tf (e j).tf)(z:Pairwise fun i j=>Disjoint (xF (m i)) (xF (m j)))(g:∀ i j,Disjoint (e i).tf (xF (m j)))(b:∀ i p,d i=some p->p.1∈A/\p.2∈B/\(∀ j,p.1∉(e j).tf/\p.2∉(e j).tf)/\(∀ j,p.1∉xF (m j)/\p.2∉xF (m j))/\xE G (m i) p.1 p.2)(r:∀ i j p1 p2,i≠j->d i=some p1->d j=some p2->p1.1≠p2.1/\p1.2≠p2.2): x4 G (xM e m d)/\(xM e m d).head?=(e ⟨0,v⟩).head?/\(xM e m d).getLast?=some (m ⟨q-1,by omega⟩).2.2.2:=by
 let D:Fin q->List V:=fun i=>e i++xH (m i) (d i);have F:∀ i,x4 G (D i):=by
  intro i;have hu:=xL w ⟨(f i).1,(f i).2.1,(f i).2.2.1,(f i).2.2.2.1⟩ ⟨(f i).2.2.2.2.1,(f i).2.2.2.2.2.1,(f i).2.2.2.2.2.2.1,(f i).2.2.2.2.2.2.2.1,(f i).2.2.2.2.2.2.2.2⟩
   (d i) (fun p hp=>by
    obtain ⟨h1,O,_,h4,h5⟩:=b i p hp
    exact ⟨h1,O,(h4 i).1,(h4 i).2,h5⟩)
  refine ⟨?_,?_⟩
  {
   rw[zY];refine ⟨(o i).1,hu.1,fun x hx y hy heq=>?_⟩;subst heq;have Q:=qc hx;have L:=qc hy;rw[xK] at L
   cases hopt:d i with
   | none=> rw[hopt] at L;exact qP (g i i) Q L
   | some p=> rw[hopt] at L;rcases k3 L with hJ|hB;{exact qP (g i i) Q hJ};{have H:=(b i p hopt).2.2.1 i;simp only[pl,km] at hB;rcases hB with rfl|rfl;{exact H.1 Q};{exact H.2 Q}}
  }
  {exact x6 (o i).2 hu.2 (q3 (l i)) (xI _ _) (s i _ (q3 (l i)))}
 have I:∀ i,(D i).head?=(e i).head?:=fun i=>by
  dsimp only[D];cases h:e i with | nil=>exact (l i h).elim | cons a rest=>rfl
 have E:∀ i,(D i).getLast?=some (m i).2.2.2:=fun i=>by
  dsimp only[D];have hD:xH (m i) (d i)≠[]:=by
   cases d i <;> simp[xH]
  rw[qz _ hD,xJ]
 have K:Pairwise fun i j=>Disjoint (D i).tf (D j).tf:=by
  intro i j hm;rw[zo];intro x W hr;have hg:∀ k,x∈(D k).tf->x∈(e k).tf\/x∈xF (m k)\/∃ p,d k=some p/\(x=p.1\/x=p.2):=by
   intro k hk;simp only[D,qf,ps] at hk;rcases hk with h1|O;{exact pK h1}
   {
    rw[xK] at O
    cases ho:d k with
    | none=>rw[ho] at O;exact pL (pK O)
    | some p=> rw[ho] at O;rcases k3 O with hT|hp;{exact pL (pK hT)};{simp only[pl,km] at hp;exact pL (pL ⟨p,rfl,hp⟩)}
   }
  rcases hg i W with h9|ha|⟨p1,hb,U⟩ <;>
   rcases hg j hr with hc|he|⟨p2,hf,ht⟩
  {exact qP (u hm) h9 hc};{exact qP (g i j) h9 he};{have H:=(b j p2 hf).2.2.1 i;rcases ht with rfl|rfl <;> [exact H.1 h9;exact H.2 h9]};{exact qP (g j i) hc ha};{exact qP (z hm) ha he};{have H:=(b j p2 hf).2.2.2.1 i;rcases ht with rfl|rfl <;> [exact H.1 ha;exact H.2 ha]};{have H:=(b i p1 hb).2.2.1 j;rcases U with rfl|rfl <;> [exact H.1 hc;exact H.2 hc]};{have H:=(b i p1 hb).2.2.2.1 j;rcases U with rfl|rfl <;> [exact H.1 he;exact H.2 he]};{have hd:=r i j p1 p2 hm hb hf;have h1:=b i p1 hb;have O:=b j p2 hf;rcases U with rfl|rfl <;> rcases ht with heq|heq;{exact hd.1 heq};{exact qP w h1.1 (heq▸O.2.1)};{exact qP w O.1 (heq.symm▸h1.2.1)};{exact hd.2 heq}}
 have X:∀ (k:ℕ) (hk:k ≤ q) (hs:0< k),let R:=((ko q).take k).flatMap D
   x4 G R/\
   R.head?=(e ⟨0,v⟩).head?/\
   R.getLast?=some (m ⟨k-1,by omega⟩).2.2.2/\
   R.tf=(uF fun i:Fin q=>i.1< k).biUnion fun i=>(D i).tf:=by
  intro k hk hs
  induction k with
  | zero=>omega
  | succ k ih=> by_cases hE:k=0;{subst hE;have h8:(ko q).take 1=[⟨0,v⟩]:=(by apply List.ext_getElem;{simp;omega};{intro n h1 O;simp only[List.length_singleton] at O;have hn:n=0:=(by omega);subst hn;simp[jg]});have hh:((ko q).take 1).flatMap D=D ⟨0,v⟩:=(by rw[h8];simp);dsimp only;rw[hh];refine ⟨F ⟨0,v⟩,I ⟨0,v⟩,E ⟨0,v⟩,?_⟩;ext x;simp only[pa,pk,pz,p5];constructor;{intro hx;exact ⟨⟨0,v⟩,j6,hx⟩};{rintro ⟨i,C,hx⟩;have hF:i=⟨0,v⟩:=pG (by simp;omega);rwa[hF] at hx}};{obtain ⟨h0,h6,J,S⟩:=ih (by omega) (by omega);have M:(ko q).take (k+1)=(ko q).take k++[⟨k,by omega⟩]:=(by rw[qw (by simp;omega)];simp);have N:((ko q).take (k+1)).flatMap D=((ko q).take k).flatMap D++D ⟨k,by omega⟩:=(by rw[M,List.flatMap_append,List.flatMap_singleton]);dsimp only;rw[N];have T:((ko q).take k).flatMap D≠[]:=(by intro h;rw[h] at J;simp at J);have Y:D ⟨k,by omega⟩≠[]:=(by intro h;have:=E ⟨k,by omega⟩;rw[h] at this;simp at this);let hd:=(e ⟨k,by omega⟩).head (l ⟨k,by omega⟩);have hv:(e ⟨k,by omega⟩).head?=some hd:=List.head?_eq_some_head (l ⟨k,by omega⟩);refine ⟨⟨?_,?_⟩,?_,?_,?_⟩;{rw[zY];refine ⟨h0.1,(F ⟨k,by omega⟩).1,fun x hx y hy heq=>?_⟩;subst heq;have U:x∈(((ko q).take k).flatMap D).tf:=qc hx;rw[S] at U;rcases jT U with ⟨j,hj,hr⟩;have hG:j≠⟨k,by omega⟩:=(by intro heq;have:=(kh hj).2;rw[heq] at this;simp at this);exact qP (K hG) hr (qc hy)};{have hw:G.Adj (m ⟨k-1,by omega⟩).2.2.2 hd:=(by have hl:(⟨k,by omega⟩:Fin q)=⟨(k-1)+1,by omega⟩:=pG (by simp;omega);have hz:(e ⟨(k-1)+1,by omega⟩).head?=some hd:=hl▸hv;exact t (k-1) (by omega) hd hz);exact x6 h0.2 (F ⟨k,by omega⟩).2 J ((I ⟨k,by omega⟩).trans hv) hw};{cases h:((ko q).take k).flatMap D with | nil=>exact (T h).elim | cons a rest=>simpa[h] using h6};{rw[qz _ Y];exact E ⟨k,by omega⟩};{rw[qf,S];ext x;simp only[ps,pa,pk,pz,p5];constructor;{rintro (⟨i,C,W⟩|hI);{exact ⟨i,by omega,W⟩};{exact ⟨⟨k,by omega⟩,by simp,hI⟩}};{rintro ⟨i,C,W⟩;by_cases hH:i.1< k;{exact pK ⟨i,hH,W⟩};{have hA:i=⟨k,by omega⟩:=pG (by simp;omega);exact pL (hA▸W)}}}}
 obtain ⟨h1,O,h3,_⟩:=X q pP v;have P:(ko q).take q=ko q:=(by rw[List.take_of_length_le];simp);rw[P] at h1 O h3;exact ⟨h1,O,h3⟩
set_option maxHeartbeats 2400000 in
theorem xP {d:Z}(g:0< d)(f:d<=1): ∃ (e:Z) (l:ℕ),0< e/\0< l/\∀ {V:Type*} [Ft V] [De V] (G:Sg V) [Dr G.Adj] {A B:Fs V} {m:ℕ},Disjoint A B->#A=m->#B=m->l<=m->xw G e d A B->∀ a∈A,∀ b∈B,∃ L:List V,L.head?=some a/\L.getLast?=some b/\x4 G L/\L.tf=A∪B:=by
 let c0:Z:=d^7/256;have cR:0< c0:=(by positivity);have g0:c0<=d/256:=(by have gS:d^6<=1:=kZ g.le f;dsimp only[c0];have:d^7=d*d^6:=(by ring);nlinarith);let hE:Z:=c0/32;have cz:0< hE:=(by positivity);have fm:hE<=d/8192:=(by dsimp only[hE];linarith);let θ:Z:=c0*hE/64;have cS:0 < θ:=(by positivity);have dx:θ < 1/2:=(by have:c0< 1:=(by linarith);have:hE< 1:=(by linarith);dsimp only[θ];nlinarith);have e8:θ<=hE/64:=(by have:c0<=1:=(by linarith);dsimp only[θ];nlinarith);let e:Z:=θ*d/128;have bD:0< e:=(by positivity);have e9:2*e<=θ:=(by dsimp only[e];nlinarith);have c3:e<=d^2/32:=(by have gN:θ<=d:=(by have:hE<=d:=(by linarith);linarith);dsimp only[e];nlinarith);obtain ⟨dV,_,cG⟩:=xA cS (by linarith:0< d/4) (by linarith);obtain ⟨dW,_,cH⟩:=xA cz (by positivity:0< c0/2) (by linarith:c0/2< 1);let l:ℕ:=max (max dV dW) (Nat.ceil (4096/(θ*d))+100);refine ⟨e,l,bD,by omega,?_⟩;intro V _ _ G _ A B m he U R gq b9 a ha b hb;have dy:4096/(θ*d)<=(m:Z):=(by have h1:4096/(θ*d)<=(Nat.ceil (4096/(θ*d)): Z):=kP _;have h2:(Nat.ceil (4096/(θ*d)): Z)<=(m:Z):=(by exact_mod_cast (by omega:Nat.ceil (4096/(θ*d))<=m));linarith);have fd:100<=m:=(by omega);have dz:(0:Z)< (m:Z):=(by exact_mod_cast (by omega:0< m));have el:4096<=θ*d*(m:Z):=(by have:=(pc (by positivity)).mp dy;linarith);have fe:32<=e*(m:Z):=(by dsimp only[e];linarith);have fn:A.Nonempty:=⟨a,ha⟩;have fo:B.Nonempty:=⟨b,hb⟩;have g5:d<=(G.edgeDensity A B:Z):=b9.le_edgeDensity fn fo;have hU:e< (G.edgeDensity A B:Z):=(by have:θ < 1:=(by linarith);dsimp only[e];nlinarith);have cT:∃ H F:Fs V,H⊆A.erase a/\F⊆B.erase b/\#H=#F/\(#H:Z)<=θ*(m:Z)/\(∀ u∈A,θ*d*(m:Z)/32<=(#(G.nb u∩F): Z))/\(∀ v∈B,θ*d*(m:Z)/32<=(#(G.nb v∩H): Z)):=by
  set qR:=Nat.floor (θ*(m:Z));set LR:=Nat.ceil (θ*d*(m:Z)/16);have fp:2<=qR:=(by have h1:θ*(m:Z)-1< (qR:Z):=zq _;have h2:(4096:Z)<=θ*(m:Z):=(by nlinarith);have h3:(2:Z)<=(qR:Z):=(by linarith);exact_mod_cast h3);have ff:qR<=m:=(by have h1:(qR:Z)<=θ*(m:Z):=kt (by positivity);have h2:(qR:Z)<=(m:Z):=(by nlinarith);exact_mod_cast h2);have g1:(LR:Z)<=d*(m:Z)/2:=(by have h1:(LR:Z) < θ*d*(m:Z)/16+1:=zx (by positivity);nlinarith);have bb:∀ (X Y:Fs V) (x0:V),x0∈X->#X=m->#Y=m->(∀ y∈Y,d*(#X:Z)<=(#(G.nb y∩X): Z))->∃ X':Fs V,X'⊆X.erase x0/\#X'=qR-1/\∀ y∈Y,θ*d*(m:Z)/32<=(#(G.nb y∩X'): Z):=by
   intro X Y x0 gr f2 gs gu;obtain ⟨gl,gm,fL,hM,_,cm⟩:=yB X Y (fun x y=>G.Adj x y) (fun S x=>x∉S) (fun _ _ h=>h) qR LR (c:=d/2) (by linarith) (by linarith) (M:=(m:Z)) dz (by rw[f2])
    (by
     intro S _ _ y b2 f3;have dB:S.filter (fun x=>G.Adj x y)=G.nb y∩S:=(by ext x;simp[qb,pF,pE]);have g6:(#(G.nb y∩S): Z)< (LR:Z):=(by rw[<- dB];exact_mod_cast f3);have em:G.nb y∩X⊆(G.nb y∩S)∪(X.filter fun x=>x∉S/\G.Adj x y):=(by intro x hx;rcases ky hx with ⟨fX,df⟩;by_cases fq:x∈S;{exact jW _ (kg ⟨fX,fq⟩)};{exact jG _ (jS ⟨df,fq,((qb G y x).mp fX).symm⟩)});have hV:#(G.nb y∩X)<=#(G.nb y∩S)+#(X.filter fun x=>x∉S/\G.Adj x y):=(k8 em).trans (kl _ _);have bF:(#(G.nb y∩X): Z)<=(#(G.nb y∩S): Z)+(#(X.filter fun x=>x∉S/\G.Adj x y): Z):=(by exact_mod_cast hV);have bG:=gu y b2;rw[f2] at bG
     linarith)
    (by
     rw[gs];have h1:1-(d/2)/2=1-d/4:=(by ring);rw[h1];have h:=cG m (by omega);have hW:θ*(d/4)*(m:Z)/4=θ*d*(m:Z)/16:=(by ring);rw[hW] at h;have gT:(1:Z)<=(m:Z):=(by exact_mod_cast (by omega:1<=m));have hV:(m:Z)*(1-d/4)^qR<=(m:Z)^2*(1-d/4)^qR:=qB (by nlinarith) (pj (by linarith) _)
     exact hV.trans_lt h)
   let X0:=gl.tf;have dC:X0⊆X:=fun x hx=>hM x (qd hx);have cU:#X0<=qR:=(by rw[qj gm];exact fL);let X1:=X0.erase x0;have bl:X1⊆X.erase x0:=erase_subset_erase x0 dC;have fr:#X1<=qR:=(card_erase_le).trans cU;have eo:∃ X':Fs V,X'⊆X.erase x0/\#X'=qR-1/\∀ y∈Y,LR-2<=#(G.nb y∩X'):=by
    by_cases fs:#X1=qR;{have ep:X1.Nonempty:=kU (by omega);obtain ⟨z,hz⟩:=ep;refine ⟨X1.erase z,(kB z X1).trans bl,by rw[jb hz,fs],?_⟩;intro y b2;have hc:=cm y b2;have ab:X0.filter (fun x=>G.Adj x y)⊆(G.nb y∩X1.erase z)∪{x0,z}:=(by intro x hx;rcases kh hx with ⟨dt,du⟩;by_cases h1:x=x0;{subst h1;exact jG _ (jF _ _)};{by_cases h2:x=z;{subst h2;exact jG _ (je (zH _))};{exact jW _ (kg ⟨(qb G y x).mpr du.symm,kj ⟨h2,kj ⟨h1,dt⟩⟩⟩)}});have hV:=(k8 ab).trans (kl _ _);have h2:#({x0,z}: Fs V)<=2:=(jV _ _).trans (by simp);dsimp only[X0] at hV;omega}
    {
     have g7:#X1<=qR-1:=(by omega);have cV:(qR-1)-#X1<=#((X.erase x0)\X1):=(by rw[zw bl,jb gr,f2];omega);obtain ⟨eI,bf,cf⟩:=zl cV;have bm:Disjoint X1 eI:=qx bf qJ
     refine ⟨X1∪eI,k6 bl (bf.trans kA),
      by rw[ze bm,cf];omega,?_⟩
     intro y b2;have hc:=cm y b2;have ab:X0.filter (fun x=>G.Adj x y)⊆(G.nb y∩(X1∪eI))∪{x0}:=(by intro x hx;rcases kh hx with ⟨dt,du⟩;by_cases h1:x=x0;{exact jG _ (mem_singleton.mpr h1)};{exact jW _ (kg ⟨(qb G y x).mpr du.symm,jW _ (kj ⟨h1,dt⟩)⟩)});have hV:=(k8 ab).trans (kl _ _);simp only[jU] at hV;dsimp only[X0] at hV;omega
    }
   obtain ⟨X',dX,dd,dY⟩:=eo;refine ⟨X',dX,dd,fun y b2=>?_⟩;have h1:=dY y b2;have g2:θ*d*(m:Z)/16<=(LR:Z):=kP _;have cW:2<=LR:=(by have:(2:Z)<=(LR:Z):=(by linarith);exact_mod_cast this);have cX:(LR:Z)-2<=(#(G.nb y∩X'): Z):=(by rw[<- Nat.cast_two,<- ks cW];exact_mod_cast h1);linarith
  obtain ⟨H,P,bO,eJ⟩:=bb A B a ha U R b9.2.2;obtain ⟨F,E,de,eK⟩:=bb B A b hb R U b9.2.1;refine ⟨H,F,P,E,bO.trans de.symm,?_,eK,eJ⟩;rw[bO];exact (j4 (pp qR 1)).trans (kt (by positivity))
 obtain ⟨H,F,P,E,bP,az,aD,a8⟩:=cT;have bc:(#F:Z)<=θ*(m:Z):=bP▸az;let W:Fs V:=(A.erase a)\H;let J:Fs V:=(B.erase b)\F;set qA:=Nat.floor (hE*(m:Z));set LA:=Nat.ceil (hE*(c0/2)*(m:Z)/4);let ac:Fs (V × V × V × V):=(W ×ˢ J ×ˢ W ×ˢ J).filter fun T=>
  T.1≠T.2.2.1/\T.2.1≠T.2.2.2/\
  G.Adj T.1 T.2.1/\G.Adj T.2.1 T.2.2.1/\G.Adj T.2.2.1 T.2.2.2
 have bn:(#ac:Z)<=(m:Z)^4:=(by have fu:#W<=m:=(by rw[<- U];exact k8 (sdiff_subset.trans (kB _ _)));have fv:#J<=m:=(by rw[<- R];exact k8 (sdiff_subset.trans (kB _ _)));have h0:#ac<=#(W ×ˢ J ×ˢ W ×ˢ J):=jZ _ _;have h1:#(W ×ˢ J ×ˢ W ×ˢ J)=#W*(#J*(#W*#J)):=(by simp[kH]);have h2:#ac<=m^4:=(by refine h0.trans (h1▸?_);have:m^4=m*(m*(m*m)):=(by ring);rw[this];exact Nat.mul_le_mul fu (Nat.mul_le_mul fv (Nat.mul_le_mul fu fv)));exact_mod_cast h2);have fw:1<=LA:=(by have fx:(0:Z)< hE*(c0/2)*(m:Z)/4:=(by positivity);exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr fx).ne');obtain ⟨I,bQ,aA,cI,ao,bg⟩:=yB ac (A ×ˢ B) (fun T p=>xE G T p.1 p.2) (fun S T=>T∉S/\Disjoint (xF T) (S.biUnion xF)) (fun _ _ h=>h.1) qA LA (c:=c0) cR (by linarith) (M:=(m:Z)^4) (by positivity) bn
  (by
   intro S _ e5 ⟨x,y⟩ eL _;rcases mem_product.mp eL with ⟨gF,gG⟩;have ea:=xG bD g f c3 he U R
    (by
     have:θ*d<=d^2:=(by have:θ<=d:=(by linarith);nlinarith);have:32/d^2<=4096/(θ*d):=(by rw[jJ (kp g) (by positivity)];nlinarith)
     linarith)
    b9 x gF y gG
   let hB:Fs V:=insert a (H∪(S.biUnion xF));let hD:Fs V:=insert b (F∪(S.biUnion xF));have fy:#(S.biUnion xF)<=4*#S:=by
    calc
     #(S.biUnion xF)<=∑ T∈S,#(xF T):=jE
     _<=∑ _T∈S,4:=zR fun T _=>by
         dsimp only[xF]
         exact (jV _ _).trans (zr ((jV _ _).trans (zr ((jV _ _).trans (by simp)) 1)) 1)
     _=#S*4:=by rw[jk,pb]
     _=4*#S:=by ring
   have aI:∀ (x0:V) (hl:Fs V),(#hl:Z)<=θ*(m:Z)->(#(insert x0 (hl∪S.biUnion xF)): Z)<=1+θ*(m:Z)+4*hE*(m:Z):=fun x0 hl hXr=>by
    have hV:#(insert x0 (hl∪S.biUnion xF))<=1+#hl+4*#S:=(by have:=jV x0 (hl∪S.biUnion xF);have:=kl hl (S.biUnion xF);omega);have g8:(#S:Z)<=hE*(m:Z):=(j4 e5.le).trans (kt (by positivity));have bF:(#(insert x0 (hl∪S.biUnion xF)): Z)<=1+(#hl:Z)+4*(#S:Z):=(by exact_mod_cast hV);linarith
   have eb:(#hB:Z)<=1+θ*(m:Z)+4*hE*(m:Z):=aI a H az;have ec:(#hD:Z)<=1+θ*(m:Z)+4*hE*(m:Z):=aI b F bc;let h7:=(A ×ˢ B ×ˢ A ×ˢ B).filter fun T=>xE G T x y;let K:=ac.filter fun T=>(T∉S/\Disjoint (xF T) (S.biUnion xF))/\xE G T x y;have bH:h7\K⊆((hB ×ˢ B ×ˢ A ×ˢ B)∪(A ×ˢ hD ×ˢ A ×ˢ B))∪((A ×ˢ B ×ˢ hB ×ˢ B)∪(A ×ˢ B ×ˢ A ×ˢ hD)):=(by intro T hT;rcases kx hT with ⟨fY,f5⟩;rcases kh fY with ⟨e7,bi⟩;rcases mem_product.mp e7 with ⟨cv,h1⟩;rcases mem_product.mp h1 with ⟨cw,h2⟩;rcases mem_product.mp h2 with ⟨cx,cy⟩;by_contra aJ;apply f5;simp only[ps,mem_product,pO] at aJ;have bo:T.1∉hB:=fun h=>aJ.1.1 ⟨h,cw,cx,cy⟩;have bp:T.2.1∉hD:=fun h=>aJ.1.2 ⟨cv,h,cx,cy⟩;have bq:T.2.2.1∉hB:=fun h=>aJ.2.1 ⟨cv,cw,h,cy⟩;have br:T.2.2.2∉hD:=fun h=>aJ.2.2 ⟨cv,cw,cx,h⟩;have c4:T∈ac:=(by refine jS ⟨jD ⟨?_,jD ⟨?_,jD ⟨?_,?_⟩⟩⟩,bi.1,bi.2.1,bi.2.2.1,bi.2.2.2.1,bi.2.2.2.2.1⟩;{exact kf ⟨kj ⟨fun h=>bo (h▸jF _ _),cv⟩,fun h=>bo (je (jW _ h))⟩};{exact kf ⟨kj ⟨fun h=>bp (h▸jF _ _),cw⟩,fun h=>bp (je (jW _ h))⟩};{exact kf ⟨kj ⟨fun h=>bq (h▸jF _ _),cx⟩,fun h=>bq (je (jW _ h))⟩};{exact kf ⟨kj ⟨fun h=>br (h▸jF _ _),cy⟩,fun h=>br (je (jW _ h))⟩});have bm:Disjoint (xF T) (S.biUnion xF):=(by rw[zo];intro z fR bY;simp only[xF,pl,km] at fR;rcases fR with rfl|rfl|rfl|rfl;{exact bo (je (jG _ bY))};{exact bp (je (jG _ bY))};{exact bq (je (jG _ bY))};{exact br (je (jG _ bY))});have er:T∉S:=fun gM=> qP bm (jF _ _) (jC ⟨T,gM,jF _ _⟩);exact jS ⟨c4,⟨er,bm⟩,bi⟩);have bs:(#(h7\K): Z)<=(2*(#hB:Z)+2*(#hD:Z))*(m:Z)^3:=(by have h1:#(h7\K)<=#(hB ×ˢ B ×ˢ A ×ˢ B)+#(A ×ˢ hD ×ˢ A ×ˢ B)+#(A ×ˢ B ×ˢ hB ×ˢ B)+#(A ×ˢ B ×ˢ A ×ˢ hD):=(by have a0:=k8 bH;have a1:=kl ((hB ×ˢ B ×ˢ A ×ˢ B)∪(A ×ˢ hD ×ˢ A ×ˢ B)) ((A ×ˢ B ×ˢ hB ×ˢ B)∪(A ×ˢ B ×ˢ A ×ˢ hD));have a2:=kl (hB ×ˢ B ×ˢ A ×ˢ B) (A ×ˢ hD ×ˢ A ×ˢ B);have a3:=kl (A ×ˢ B ×ˢ hB ×ˢ B) (A ×ˢ B ×ˢ A ×ˢ hD);omega);simp only[kH,U,R] at h1;have cX:(#(h7\K): Z)<=(#hB:Z)*((m:Z)*((m:Z)*(m:Z)))+(m:Z)*((#hD:Z)*((m:Z)*(m:Z)))+(m:Z)*((m:Z)*((#hB:Z)*(m:Z)))+(m:Z)*((m:Z)*((m:Z)*(#hD:Z))):=(by exact_mod_cast h1);linarith);have es:#h7<=#K+#(h7\K):=by
    have hM:h7⊆K∪(h7\K):=fun T hT=>by
     by_cases hg:T∈K;{exact jW _ hg};{exact jG _ (kf ⟨hT,hg⟩)}
    exact (k8 hM).trans (kl _ _)
   have g3:(#h7:Z)<=(#K:Z)+(#(h7\K): Z):=(by exact_mod_cast es);have dD:2*(#hB:Z)+2*(#hD:Z)<=c0*(m:Z):=by
    have g9:(4:Z)<=θ*(m:Z):=(by nlinarith);dsimp only[hE,θ] at*
    have fz:c0<=1:=(by linarith);nlinarith
   have et:(#(h7\K): Z)<=c0*(m:Z)^4:=by
    have ga:(0:Z)<=(m:Z)^3:=(by positivity)
    calc
     (#(h7\K): Z)<=(2*(#hB:Z)+2*(#hD:Z))*(m:Z)^3:=bs
     _<=(c0*(m:Z))*(m:Z)^3:=qB dD ga
     _=c0*(m:Z)^4:=by ring
   have gb:2*c0*(m:Z)^4<=(#h7:Z):=(by dsimp only[c0];linarith)
   linarith)
  (by
   rw[kH,U,R,kI,<- sq]
   exact cH m (by omega))
 set q:=I.length;have ci:0< q:=(by have cY:=bg (a,b) (jD ⟨ha,hb⟩);dsimp only at cY;have hV:#(I.tf.filter fun T=>xE G T a b)<=q:=(jZ _ _).trans (by rw[qj bQ]);omega);let Ts:Fin q->V × V × V × V:=fun i=>I[i.1];have bI:∀ i,Ts i∈ac:=fun i=>cI (Ts i) (jw _);have r:∀ i,(Ts i).1∈W/\(Ts i).2.1∈J/\(Ts i).2.2.1∈W/\(Ts i).2.2.2∈J:=(by intro i;have h:=(kh (bI i)).1;simp only[mem_product] at h;exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩);have h5:∀ i,(Ts i).1≠(Ts i).2.2.1/\(Ts i).2.1≠(Ts i).2.2.2/\G.Adj (Ts i).1 (Ts i).2.1/\G.Adj (Ts i).2.1 (Ts i).2.2.1/\G.Adj (Ts i).2.2.1 (Ts i).2.2.2:=fun i=>(kh (bI i)).2;have cj:Pairwise fun i j=>Disjoint (xF (Ts i)) (xF (Ts j)):=(by intro i j ba;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ba) with f3|f3;{have hc:=(ao j.1 j.2).2;have dE:Ts i∈(I.take j.1).tf:=(by rw[qe];have bJ:(I.take j.1)[i.1]'(by simp;omega)=Ts i:=(by simp[Ts,jg]);rw[<- bJ];exact jw _);exact (qx (zn xF dE) hc).symm};{have hc:=(ao i.1 i.2).2;have dF:Ts j∈(I.take i.1).tf:=(by rw[qe];have bJ:(I.take i.1)[j.1]'(by simp;omega)=Ts j:=(by simp[Ts,jg]);rw[<- bJ];exact jw _);exact qx (zn xF dF) hc});have a6:∀ (w x0:V) (X hl FX:Fs V),#(G.nb w∩X)<=#((G.nb w∩((X.erase x0)\hl))\FX)+(1+#hl+#FX):=(by intro w x0 X hl FX;have hM:G.nb w∩X⊆((G.nb w∩((X.erase x0)\hl))\FX)∪({x0}∪hl∪FX):=(by intro z hz;rcases ky hz with ⟨gH,gI⟩;by_cases h1:z=x0;{exact jG _ (jW _ (jW _ (mem_singleton.mpr h1)))};by_cases h2:z∈hl;{exact jG _ (jW _ (jG _ h2))};by_cases h3:z∈FX;{exact jG _ (jG _ h3)};exact jW _ (kf ⟨kg ⟨gH,kf ⟨kj ⟨h1,gI⟩,h2⟩⟩,h3⟩));have a0:=k8 hM;have a1:=kl ((G.nb w∩((X.erase x0)\hl))\FX) ({x0}∪hl∪FX);have a2:=kl ({x0}∪hl) FX;have a3:=kl {x0} hl;simp only[jU] at a3;omega);have aC:∀ (v u:V),v∈B->u∈A->∀ (FA FB:Fs V),(#FA:Z)<=d/2*(m:Z)->(#FB:Z)<=d/2*(m:Z)->∃ x∈W\FA,∃ y∈J\FB,G.Adj v x/\G.Adj x y/\G.Adj y u:=by
  intro v u gv gw FA FB gx gy;let X:=(G.nb v∩W)\FA;let Y:=(G.nb u∩J)\FB;have bd:∀ (w x0:V) (S bj FS:Fs V),#S=m->(#bj:Z)<=θ*(m:Z)->(#FS:Z)<=d/2*(m:Z)->d*(#S:Z)<=(#(G.nb w∩S): Z)->(#S:Z)*e<=(#((G.nb w∩((S.erase x0)\bj))\FS): Z):=fun w x0 S bj FS hSc hSr hFS bG=>by
   have bF:(#(G.nb w∩S): Z)<=(#((G.nb w∩((S.erase x0)\bj))\FS): Z)+(1+(#bj:Z)+(#FS:Z)):=(by exact_mod_cast a6 w x0 S bj FS);rw[hSc] at bG ⊢;have h1:(1:Z)<=d/8*(m:Z):=(by nlinarith);have h2:θ*(m:Z)<=d/8*(m:Z):=(by have:θ<=d/8:=(by linarith);nlinarith);have h3:(m:Z)*e<=d/8*(m:Z):=(by have:e<=d/8:=(by dsimp only[e];nlinarith);nlinarith);linarith
  have cZ:(#A:Z)*e<=(#X:Z):=bd v a A H FA U az gx (b9.2.2 v gv);have d0:(#B:Z)*e<=(#Y:Z):=bd u b B F FB R bc gy (b9.2.1 u gw);have d1:X.Nonempty:=kU (j5 (jX (by rw[U];positivity) cZ));have d2:Y.Nonempty:=kU (j5 (jX (by rw[R];positivity) d0));have dG:X⊆A:=sdiff_subset.trans (inter_subset_right.trans (sdiff_subset.trans (kB _ _)));have dH:Y⊆B:=sdiff_subset.trans (inter_subset_right.trans (sdiff_subset.trans (kB _ _)));obtain ⟨x,df,y,b2,eL⟩:=xr b9.1 hU dG dH cZ d0 d1 d2;refine ⟨x,kf ⟨(ky (kx df).1).2,(kx df).2⟩,y,kf ⟨(ky (kx b2).1).2,(kx b2).2⟩,(qb G v x).mp (ky (kx df).1).1,eL,((qb G u y).mp (ky (kx b2).1).1).symm⟩
 let C:Fs V:=uB fun i:Fin q=>xF (Ts i);have d3:(#C:Z)<=4*hE*(m:Z):=(by have h1:#C<=∑ _i:Fin q,4:=(by refine card_biUnion_le.trans (zR fun i _=>?_);dsimp only[xF];exact (jV _ _).trans (zr ((jV _ _).trans (zr ((jV _ _).trans (by simp)) 1)) 1));rw[jk,qs,qk,pb] at h1;have eu:(q:Z)<=hE*(m:Z):=(j4 aA).trans (kt (by positivity));have cX:(#C:Z)<=(q:Z)*4:=(by exact_mod_cast h1);linarith);have bt:∀ (k:ℕ) (hk:k ≤ q) (f4:0< k),∃ hn:Fin k->List V,(∀ i,x4 G (hn i))/\(∀ i,hn i≠[])/\(hn ⟨0,by omega⟩).head?=some a/\(∀ i,∀ cu∈(hn i).getLast?,G.Adj cu (Ts ⟨i.1,by omega⟩).1)/\(∀ (i:ℕ) (hi:i+1< k),∀ hd∈(hn ⟨i+1,hi⟩).head?,G.Adj (Ts ⟨i,by omega⟩).2.2.2 hd)/\(Pairwise fun i j=>Disjoint (hn i).tf (hn j).tf)/\(∀ i,Disjoint (hn i).tf C)/\(∀ i,(hn i).tf⊆insert a (W∪J))/\(∀ i,#((hn i).tf∩A)=#((hn i).tf∩B))/\(∀ i,#((hn i).tf∩A)<=2):=by
  intro k hk f4
  induction k with
  | zero=>omega
  | succ k ih=>
   by_cases gc:k=0
   {
    subst gc;have dI:∃ b0∈J\C,G.Adj a b0:=(by let S:=(G.nb a∩J)\C;have bF:(#(G.nb a∩B): Z)<=(#S:Z)+(1+(#F:Z)+(#C:Z)):=(by exact_mod_cast a6 a b B F C);have bG:=b9.2.1 a ha;rw[R] at bG;have ev:(0:Z)< (#S:Z):=(by nlinarith);obtain ⟨b0,eM⟩:=kU (j5 ev);exact ⟨b0,kf ⟨(ky (kx eM).1).2,(kx eM).2⟩,(qb G a b0).mp (ky (kx eM).1).1⟩);obtain ⟨b0,bR,fM⟩:=dI;have aK:b0∈J:=(kx bR).1;have aL:b0∈B:=(kB _ _) (kA aK);have ew:(Ts ⟨0,hk⟩).1∈A:=(kB _ _) (kA (r ⟨0,hk⟩).1);obtain ⟨x0,bS,y0,b3,eO,eP,eQ⟩:=aC b0 (Ts ⟨0,hk⟩).1 aL ew C (insert b0 C) (by nlinarith)
      (by
        have hV:#(insert b0 C)<=#C+1:=jV _ _;have bF:(#(insert b0 C): Z)<=(#C:Z)+1:=(by exact_mod_cast hV)
        nlinarith)
    have ad:x0∈W:=(kx bS).1;have aM:y0∈J:=(kx b3).1;have bu:x0∈A:=(kB _ _) (kA ad);have bv:y0∈B:=(kB _ _) (kA aM);have ed:a≠x0:=(k4 (kA ad)).1.symm;have d4:b0≠y0:=fun h=>(kx b3).2 (h▸jF _ _);have N:∀ u∈A,∀ v∈B,u≠v:=fun u hu v hv h=> qP he hu (h▸hv);let a9:List V:=[a,b0,x0,y0];have bK:a9.tf∩A={a,x0}:=by
     ext z;simp only[a9,qg,qh,pr,pl,kC,p7,km]
     exact ⟨by
            rintro ⟨rfl|rfl|rfl|rfl,hzA⟩;{exact pK rfl};{exact (N z hzA z aL rfl).elim};{exact pL rfl};{exact (N z hzA z bv rfl).elim},
          by rintro (rfl|rfl) <;> [exact ⟨pK rfl,ha⟩;exact ⟨pL (pL (pK rfl)),bu⟩]⟩
    refine ⟨fun _=>a9,?_,?_,rfl,?_,?_,?_,?_,?_,?_,fun _=>bK▸kV⟩;{intro _;refine ⟨?_,fM,eO,eP,trivial⟩;simp only[a9,j8,kc,jv,p7,pO,jY,jh,p6];exact ⟨⟨N a ha b0 aL,ed,N a ha y0 bv⟩,⟨(N x0 bu b0 aL).symm,d4⟩,N x0 bu y0 bv⟩};{intro _;simp[a9]};{intro i cu hF;have hi:i=⟨0,j6⟩:=pG (by omega);subst hi;simp only[a9,qW,qX,ka,ja] at hF;subst hF;exact eQ};{intro i hi;omega};{intro i j ba;exact (ba (pG (by omega))).elim};{intro _;rw[zo];intro z b5 hR;simp only[a9,qg,qh,pl,kC,p7] at b5;rcases b5 with h1|rfl|rfl|rfl;{rw[h1] at hR;rcases jT hR with ⟨j,_,hj⟩;simp only[xF,pl,km] at hj;rcases hj with h|h|h|h;{exact (k4 (kA (r j).1)).1 h.symm};{exact N a ha _ ((kB _ _) (kA (r j).2.1)) h};{exact (k4 (kA (r j).2.2.1)).1 h.symm};{exact N a ha _ ((kB _ _) (kA (r j).2.2.2)) h}};{exact (kx bR).2 hR};{exact (kx bS).2 hR};{exact (kx b3).2 (je hR)}};{intro _ z hz;simp only[a9,qg,qh,pl,kC,p7] at hz;rcases hz with rfl|rfl|rfl|rfl;{exact jF _ _};{exact je (jG _ aK)};{exact je (jW _ ad)};{exact je (jG _ aM)}}
    {
     intro _;have h2:a9.tf∩B={b0,y0}:=by
      ext z;simp only[a9,qg,qh,pr,pl,kC,p7,km]
      exact ⟨by
              rintro ⟨rfl|rfl|rfl|rfl,hzB⟩;{exact (N z ha z hzB rfl).elim};{exact pK rfl};{exact (N z bu z hzB rfl).elim};{exact pL rfl},
           by rintro (rfl|rfl) <;> [exact ⟨pL (pK rfl),aL⟩;exact ⟨pL (pL (pL rfl)),bv⟩]⟩
     rw[bK,h2,pw ed,pw d4]
    }
   }
   {
    obtain ⟨Q,eR,eS,dg,dh,di,eT,cJ,co,cp,cq⟩:=ih (by omega) (by omega);let h8:Fs V:=uB fun i:Fin k=>(Q i).tf;have ee:(#h8:Z)<=4*hE*(m:Z):=by
     have hV:#h8<=∑ i:Fin k,#(Q i).tf:=jE;have fA:∀ i:Fin k,#(Q i).tf<=4:=by
      intro i;have bw:#(Q i).tf=#((Q i).tf∩A)+#((Q i).tf∩B):=by
        have hd:Disjoint ((Q i).tf∩A) ((Q i).tf∩B):=ke zI zI he;rw[<- ze hd,<- qO];congr 1
        symm;rw[inter_eq_left];intro z hz;have h1:=co i hz;rcases mem_insert.mp h1 with rfl|h2;{exact jW _ ha};{rcases k3 h2 with f6|f7;{exact jW _ ((kB _ _) (kA f6))};{exact jG _ ((kB _ _) (kA f7))}}
      have:=cp i;have:=cq i;omega
     have h2:#h8<=k*4:=hV.trans ((zR fun i _=>fA i).trans (by simp));have gd:(k:Z)<=hE*(m:Z):=(j4 (by omega:k<=q)).trans ((j4 aA).trans (kt (by positivity)));have gZ:(#h8:Z)<=(k:Z)*4:=(by exact_mod_cast h2);linarith
    let aN:Fs V:=C∪h8;have ck:(#aN:Z)<=d/2*(m:Z):=(by have hV:#aN<=#C+#h8:=kl _ _;have bF:(#aN:Z)<=(#C:Z)+(#h8:Z):=(by exact_mod_cast hV);nlinarith);have c5:(Ts ⟨k-1,by omega⟩).2.2.2∈B:=(kB _ _) (kA (r ⟨k-1,by omega⟩).2.2.2);have c6:(Ts ⟨k,by omega⟩).1∈A:=(kB _ _) (kA (r ⟨k,by omega⟩).1);obtain ⟨xk,ap,yk,aq,cK,dZ,cL⟩:=aC (Ts ⟨k-1,by omega⟩).2.2.2 (Ts ⟨k,by omega⟩).1 c5 c6 aN aN ck ck;have aO:xk∈W:=(kx ap).1;have aP:yk∈J:=(kx aq).1;have aQ:xk∈A:=(kB _ _) (kA aO);have aR:yk∈B:=(kB _ _) (kA aP);have dK:xk≠yk:=fun h=>qP he aQ (h▸aR);let hN:List V:=[xk,yk];let O:Fin (k+1)->List V:=fun i=>
     if h:i.1< k then Q ⟨i.1,h⟩ else hN
    have bL:hN.tf∩A={xk}:=by
     ext z;simp only[hN,qg,qh,pr,pl,kC,p7,km]
     exact ⟨by rintro ⟨rfl|rfl,hzA⟩;rfl;exact (qP he hzA aR).elim,
          by rintro rfl;exact ⟨pK rfl,aQ⟩⟩
    refine ⟨O,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i=>by dsimp only[O];split_ifs with h;exact cq ⟨i.1,h⟩;rw[bL,jU];omega⟩;{intro i;dsimp only[O];split_ifs with h;{exact eR ⟨i.1,h⟩};{exact ⟨by simp[hN,dK],dZ,trivial⟩}};{intro i;dsimp only[O];split_ifs with h;{exact eS ⟨i.1,h⟩};{simp[hN]}};{have dL:0< k:=(by omega);simpa[O,dL] using dg};{intro i cu hF;dsimp only[O] at hF;split_ifs at hF with h;{exact dh ⟨i.1,h⟩ cu hF};{have fB:i.1=k:=(by omega);simp only[hN,qW,qX,ka,ja] at hF;subst hF;have d5:(⟨i.1,by omega⟩:Fin q)=⟨k,by omega⟩:=pG fB;rw[d5];exact cL}};{intro i hi hd ds;dsimp only[O] at ds;split_ifs at ds with h;{exact di i h hd ds};{have fB:i+1=k:=(by omega);simp only[hN,jB,ka,ja] at ds;subst ds;have d5:(⟨i,by omega⟩:Fin q)=⟨k-1,by omega⟩:=pG (show i=k-1 by omega);rw[d5];exact cK}};{intro i j ba;dsimp only[O];split_ifs with hi hj f1;{exact eT (fun h=>ba (pG (p4 (Fin.val (n:=k)) h)))};{rw[zf];intro z hz bC;simp only[hN,qg,qh,pl,kC,p7] at hz;have d6:z∈h8:=jC ⟨⟨i.1,hi⟩,pz _,bC⟩;rcases hz with rfl|rfl;{exact (kx ap).2 (jG _ d6)};{exact (kx aq).2 (jG _ d6)}};{rw[zo];intro z hz bC;simp only[hN,qg,qh,pl,kC,p7] at hz;have d6:z∈h8:=jC ⟨⟨j.1,f1⟩,pz _,bC⟩;rcases hz with rfl|rfl;{exact (kx ap).2 (jG _ d6)};{exact (kx aq).2 (jG _ d6)}};{exact (ba (pG (by omega))).elim}};{intro i;dsimp only[O];split_ifs with h;{exact cJ ⟨i.1,h⟩};{rw[zo];intro z b5 hR;simp only[hN,qg,qh,pl,kC,p7] at b5;rcases b5 with rfl|rfl;{exact (kx ap).2 (jW _ hR)};{exact (kx aq).2 (jW _ hR)}}};{intro i;dsimp only[O];split_ifs with h;{exact co ⟨i.1,h⟩};{intro z hz;simp only[hN,qg,qh,pl,kC,p7] at hz;rcases hz with rfl|rfl;{exact je (jW _ aO)};{exact je (jG _ aP)}}}
    {
     intro i;dsimp only[O];split_ifs with h;{exact cp ⟨i.1,h⟩}
     {
      have h2:hN.tf∩B={yk}:=by
        ext z;simp only[hN,qg,qh,pr,pl,kC,p7,km]
        exact ⟨by rintro ⟨rfl|rfl,hzB⟩;exact (qP he aQ hzB).elim;rfl,
             by rintro rfl;exact ⟨pL rfl,aR⟩⟩
      rw[bL,h2,jU,jU]
     }
    }
   }
 obtain ⟨hn,dj,dk,bT,bU,bV,bW,aE,bh,cM,cN⟩:=bt q pP ci;let o:Fs V:=(uB fun i:Fin q=>(hn i).tf)∪C;have cA:Disjoint (uB fun i:Fin q=>(hn i).tf) C:=Finset.disjoint_left.mpr fun _ b5 hR=>
   let ⟨i,_,b7⟩:=jT b5;qP (aE i) b7 hR
 have ae:∀ S:Fs V,#(o∩S)=(∑ i:Fin q,#((hn i).tf∩S))+∑ i:Fin q,#(xF (Ts i)∩S):=fun S=>by
  dsimp only[o,C];rw[qF,ze (ke jc jc cA),biUnion_inter,biUnion_inter,k9 (fun _ _ _ _ ba=>ke jc jc (bW ba)),k9 (fun _ _ _ _ ba=>ke jc jc (cj ba))]
 have aS:∀ i:Fin q,xF (Ts i)∩A={(Ts i).1,(Ts i).2.2.1}:=fun i=>by
  have bx:=r i;ext z;simp only[xF,pr,pl,km];constructor;{rintro ⟨rfl|rfl|rfl|rfl,hzA⟩;{exact pK rfl};{exact (qP he hzA ((kB _ _) (kA bx.2.1))).elim};{exact pL rfl};{exact (qP he hzA ((kB _ _) (kA bx.2.2.2))).elim}};{rintro (rfl|rfl);{exact ⟨pK rfl,(kB _ _) (kA bx.1)⟩};{exact ⟨pL (pL (pK rfl)),(kB _ _) (kA bx.2.2.1)⟩}}
 have c7:∀ i:Fin q,xF (Ts i)∩B={(Ts i).2.1,(Ts i).2.2.2}:=fun i=>by
  have bx:=r i;ext z;simp only[xF,pr,pl,km];constructor;{rintro ⟨rfl|rfl|rfl|rfl,hzB⟩;{exact (qP he ((kB _ _) (kA bx.1)) hzB).elim};{exact pK rfl};{exact (qP he ((kB _ _) (kA bx.2.2.1)) hzB).elim};{exact pL rfl}};{rintro (rfl|rfl);{exact ⟨pL (pK rfl),(kB _ _) (kA bx.2.1)⟩};{exact ⟨pL (pL (pL rfl)),(kB _ _) (kA bx.2.2.2)⟩}}
 have hJ:#(o∩A)=#(o∩B):=by
  rw[ae A,ae B];congr 1;{exact jj rfl fun i _=>cM i}
  {
   exact jj rfl fun i _=>by
    rw[aS i,c7 i,pw (h5 i).1,pw (h5 i).2.1]
  }
 have s:Disjoint o (H∪F∪{b}):=(by rw[zo];intro z b5 hR;have hO:∀ w∈W∪J,w∉H∪F∪{b}:=(by intro w hw b6;simp only[ps,km] at b6;rcases k3 hw with f8|f9;{rcases b6 with (h1|h2)|rfl;{exact (kx f8).2 h1};{exact qP he ((kB _ _) (kA f8)) ((kB _ _) (E h2))};{exact qP he ((kB _ _) (kA f8)) hb}};{rcases b6 with (h1|h2)|rfl;{exact qP he ((kB _ _) (P h1)) ((kB _ _) (kA f9))};{exact (kx f9).2 h2};{exact (k4 (kA f9)).1 rfl}});rcases k3 b5 with bY|fa;{rcases jT bY with ⟨i,_,b7⟩;rcases mem_insert.mp (bh i b7) with rfl|hzw;{simp only[ps,km] at hR;rcases hR with (h1|h2)|h3;{exact (k4 (P h1)).1 rfl};{exact qP he ha ((kB _ _) (E h2))};{exact qP he ha (h3▸hb)}};{exact hO z hzw hR}};{rcases jT fa with ⟨i,_,b7⟩;simp only[xF,pl,km] at b7;rcases b7 with rfl|rfl|rfl|rfl;{exact hO _ (jW _ (r i).1) hR};{exact hO _ (jG _ (r i).2.1) hR};{exact hO _ (jW _ (r i).2.2.1) hR};{exact hO _ (jG _ (r i).2.2.2) hR}});have aG:(#(o∩A): Z)<=4*hE*(m:Z):=(by have ea:#(o∩A)<=4*q:=(by rw[ae A];have s1:∑ i:Fin q,#((hn i).tf∩A)<=2*q:=(zR fun i _=>cN i).trans (by rw[jk,qs,qk,pb,pD]);have s2:∑ i:Fin q,#(xF (Ts i)∩A)<=2*q:=(zR fun i _=>by rw[aS i,pw (h5 i).1]).trans (by rw[jk,qs,qk,pb,pD]);omega);have eu:(q:Z)<=hE*(m:Z):=(j4 aA).trans (kt (by positivity));have gf:(#(o∩A): Z)<=4*(q:Z):=(by exact_mod_cast ea);linarith);let af:Fs V:=A\(o∪H);let hf:Fs V:=B\(o∪F∪{b});have bz:#af=m-(#(o∩A)+#H):=(by have hM:(o∩A)∪H⊆A:=k6 zI (P.trans (kB _ _));have hd:Disjoint (o∩A) H:=ke jc (subset_union_left.trans jd) s;have hW:af=A\((o∩A)∪H):=(by ext z;simp only[af,pq,ps,pr];tauto);rw[hW,zw hM,ze hd,U]);have ak:#hf=m-(#(o∩B)+#F+1):=(by have hM:(o∩B)∪F∪{b}⊆B:=k6 (k6 zI (E.trans (kB _ _))) (singleton_subset_iff.mpr hb);have f:Disjoint (o∩B) F:=ke jc (subset_union_right.trans jd) s;have gg:Disjoint ((o∩B)∪F) {b}:=(by rw[disjoint_singleton_right,ps];push Not;exact ⟨fun h=>qP s (ky h).1 (jG _ (zH _)),fun h=>(k4 (E h)).1 rfl⟩);have hW:hf=B\((o∩B)∪F∪{b}):=(by ext z;simp only[hf,pq,ps,pr];tauto);rw[hW,zw hM,ze gg,ze f,jU,R]);have av:#hf<=#af:=(by rw[bz,ak,hJ,bP];omega);set al:=Nat.ceil (e*(m:Z));have c8:0< al:=Nat.ceil_pos.mpr (by positivity);have ef:2*al+10<=#hf:=(by have h1:(al:Z)< e*(m:Z)+1:=zx (by positivity);have h2:(#(o∩B): Z)<=4*hE*(m:Z):=(by rw[<- hJ];exact aG);have d7:(#(o∩B): Z)+(#F:Z)+1+2*(al:Z)+10<=(m:Z):=(by nlinarith);have gh:#(o∩B)+#F+1+2*al+10<=m:=(by exact_mod_cast d7);rw[ak];omega);obtain ⟨P0,dl,fi,_⟩:=xC G (X:=af) (Y:=hf) (ke kA kA he) c8 (by omega) av
  (by
   intro S hS T hT hSr gz;have fC:(#A:Z)*e<=(#S:Z):=(by rw[U,pD];exact (kP _).trans (by exact_mod_cast hSr));have fD:(#B:Z)*e<=(#T:Z):=(by rw[R,pD];exact (kP _).trans (by exact_mod_cast gz));exact xr b9.1 hU (hS.trans kA) (hT.trans kA)
    fC fD (kU (by omega)) (kU (by omega)))
 obtain ⟨h6,x1,y2,aB,cO,eU,eV,hG,eW,dm,eX⟩:=xD (X:=af) (Y:=hf) (ke kA kA he) dl (by omega);let bM:=(Ts ⟨q-1,by omega⟩).2.2.2;have d8:bM∈B:=(kB _ _) (kA (r ⟨q-1,by omega⟩).2.2.2);have ex:x1∈A:=kA eU;have ey:y2∈B:=kA eV;have aT:∀ (X1 Y1:Fs V),X1⊆H->Y1⊆F->(#A:Z)*e<=(#X1:Z)->(#B:Z)*e<=(#Y1:Z)->∃ p∈X1,∃ q'∈Y1,G.Adj p q':=(by intro X1 Y1 gA gB ej ek;have d1:X1.Nonempty:=kU (j5 (jX (by rw[U];positivity) ej));have d2:Y1.Nonempty:=kU (j5 (jX (by rw[R];positivity) ek));exact xr b9.1 hU (gA.trans (P.trans (kB _ _))) (gB.trans (E.trans (kB _ _))) ej ek d1 d2);obtain ⟨p1,e0,q1,fO,eY⟩:=aT (G.nb bM∩H) (G.nb x1∩F) zI zI (by rw[U];have:=a8 bM d8;dsimp only[e];linarith) (by rw[R];have:=aD x1 ex;dsimp only[e];linarith);have aw:=(ky e0).2;have hP:=(ky fO).2;have cB:G.Adj bM p1:=(qb G bM p1).mp (ky e0).1;have dM:=((qb G x1 q1).mp (ky fO).1).symm;have am:∀ (S:Fs V) (u:V),#S<=#(S.erase u)+1:=fun S u=>by
  by_cases hm:u∈S;{rw[zG hm]};{rw[zK hm];omega}
 obtain ⟨p2,dn⟩:=kU (show 0< #((G.nb y2∩H).erase p1) by
  have cX:(#(G.nb y2∩H): Z)<=(#((G.nb y2∩H).erase p1): Z)+1:=(by exact_mod_cast am _ p1);have ez:(0:Z)< (#((G.nb y2∩H).erase p1): Z):=(by linarith [a8 y2 ey])
  exact_mod_cast ez)
 have aU:p2≠p1:=jI dn;have ax:=(ky (ju dn)).2;have dN:=(qb G y2 p2).mp (ky (ju dn)).1;have a7:p2∈A:=(kB _ _) (P ax);obtain ⟨p3,e1,q2,eZ,f0⟩:=aT (((G.nb b∩H).erase p1).erase p2) ((G.nb p2∩F).erase q1) ((kB _ _).trans ((kB _ _).trans zI)) ((kB _ _).trans zI)
  (by
   have cX:(#(G.nb b∩H): Z)<=(#(((G.nb b∩H).erase p1).erase p2): Z)+2:=(by have:=(am (G.nb b∩H) p1).trans (zr (am _ p2) 1);exact_mod_cast this)
   rw[U];have:=a8 b hb;dsimp only[e];linarith)
  (by
   have cX:(#(G.nb p2∩F): Z)<=(#((G.nb p2∩F).erase q1): Z)+1:=(by exact_mod_cast am _ q1)
   rw[R];have:=aD p2 a7;dsimp only[e];linarith)
 have aV:p3≠p2:=jI e1;have aW:=jI (ju e1);have ay:=(ky (ju (ju e1))).2;have eC:=((qb G b p3).mp (ky (ju (ju e1))).1).symm;have aX:=jI eZ;have hQ:=(ky (ju eZ)).2;have dO:=(qb G p2 q2).mp (ky (ju eZ)).1;have ag:p1∈A:=(kB _ _) (P aw);have ah:p3∈A:=(kB _ _) (P ay);have ai:q1∈B:=(kB _ _) (E hP);have aj:q2∈B:=(kB _ _) (E hQ);have N:∀ u∈A,∀ v∈B,u≠v:=fun u hu v hv h=> qP he hu (h▸hv);let D:List V:=[p1,q1]++h6++[p2,q2,p3,b];have hK:∀ z∈h6,z∉({p1,q1,p2,q2,p3,b}: Fs V):=(by intro z hz b6;have fE:=hG.2.1 z hz;simp only[pl,km] at b6;rcases k3 fE with aa|hZ;{rcases b6 with rfl|rfl|rfl|rfl|rfl|rfl;{exact (kx aa).2 (jG _ aw)};{exact qP he (kA aa) ai};{exact (kx aa).2 (jG _ ax)};{exact qP he (kA aa) aj};{exact (kx aa).2 (jG _ ay)};{exact qP he (kA aa) hb}};{rcases b6 with rfl|rfl|rfl|rfl|rfl|rfl;{exact qP he ag (kA hZ)};{exact (kx hZ).2 (jW _ (jG _ hP))};{exact qP he a7 (kA hZ)};{exact (kx hZ).2 (jW _ (jG _ hQ))};{exact qP he ah (kA hZ)};{exact (kx hZ).2 (jG _ (zH _))}});have aY:x4 G D:=by
  have fF:([p1,q1]: List V).Nodup:=(by simp[N p1 ag q1 ai]);have fG:([p2,q2,p3,b]: List V).Nodup:=(by simp only[j8,kc,jv,p7,pO,jY,jh,p6];exact ⟨⟨N p2 a7 q2 aj,aV.symm,N p2 a7 b hb⟩,⟨(N p3 ah q2 aj).symm,(k4 (E hQ)).1⟩,N p3 ah b hb⟩);have d9:D.Nodup:=by
   dsimp only[D];rw[zY,zY]
   refine ⟨⟨fF,hG.1.1,fun u hu v hv hW=>by
     subst hW;simp only[kc,jv,p7] at hu
     rcases hu with rfl|rfl <;> exact hK _ hv (by simp)⟩,
    fG,fun u hu v hv hW=>?_⟩
   subst hW;simp only[j9,kc,jv,p7] at hu hv;rcases hu with (h1|h1)|fZ;{rw[h1] at hv;rcases hv with h|h|h|h;{exact aU h.symm};{exact N p1 ag q2 aj h};{exact aW h.symm};{exact N p1 ag b hb h}};{rw[h1] at hv;rcases hv with h|h|h|h;{exact (N p2 a7 q1 ai) h.symm};{exact aX h.symm};{exact (N p3 ah q1 ai) h.symm};{exact (k4 (E hP)).1 h}};{rcases hv with h|h|h|h <;> exact hK _ fZ (by simp[h])}
  have eD:yt G.Adj ([p1,q1]++h6):=x6 ⟨eY,trivial⟩ hG.1.2 rfl aB dM;have dP:h6≠[]:=(by intro h;rw[h] at aB;simp at aB);have cC:yt G.Adj D:=x6 eD ⟨dO,f0.symm,eC,trivial⟩ (by rw[qz _ dP];exact cO) rfl dN;exact ⟨d9,cC⟩
 have hh:Disjoint o D.tf:=(by rw[zf];intro z gC bZ;have eE:z∈([p1,q1]: List V)\/z∈h6\/z∈([p2,q2,p3,b]: List V):=(by have:=qd gC;simp only[D,j9] at this;tauto);rcases eE with h1|h2|h3;{simp only[kc,jv,p7] at h1;rcases h1 with rfl|rfl;{exact qP s bZ (jW _ (jW _ aw))};{exact qP s bZ (jW _ (jG _ hP))}};{rcases k3 (hG.2.1 z h2) with aa|hZ;{exact (kx aa).2 (jW _ bZ)};{exact (kx hZ).2 (jW _ (jW _ bZ))}};{simp only[kc,jv,p7] at h3;rcases h3 with rfl|rfl|rfl|rfl;{exact qP s bZ (jW _ (jW _ ax))};{exact qP s bZ (jW _ (jG _ hQ))};{exact qP s bZ (jW _ (jW _ ay))};{exact qP s bZ (jG _ (zH _))}});have bN:#(D.tf∩A)=#(D.tf∩B):=by
  have bw:∀ (S T3:Fs V) (fW:T3⊆{p1,q1,p2,q2,p3,b}) (hEq:D.tf∩S=T3∪(h6.tf∩S)) (hc3:#T3=3),#(D.tf∩S)=3+#(h6.tf∩S):=(by intro S T3 fW hEq hc3;have hd:Disjoint T3 (h6.tf∩S):=(by rw[zo];intro z b5 hR;exact hK z (qd (ky hR).1) (fW b5));rw[hEq,ze hd,hc3]);have c9:D.tf∩A={p1,p2,p3}∪(h6.tf∩A):=by
   ext z;simp only[D,qf,qg,qh,pr,ps,pl,kC,p7,km]
   exact ⟨by
         rintro ⟨((rfl|rfl)|hPm)|(rfl|rfl|rfl|rfl),hzA⟩;{exact pK (pK rfl)};{exact (qP he hzA ai).elim};{exact pL ⟨hPm,hzA⟩};{exact pK (pL (pK rfl))};{exact (qP he hzA aj).elim};{exact pK (pL (pL rfl))};{exact (qP he hzA hb).elim},
       by
         rintro ((rfl|rfl|rfl)|⟨hPm,hzA⟩);{exact ⟨pK (pK (pK rfl)),ag⟩};{exact ⟨pL (pK rfl),a7⟩};{exact ⟨pL (pL (pL (pK rfl))),ah⟩}
         {exact ⟨pK (pL hPm),hzA⟩}⟩
  have ca:D.tf∩B={q1,q2,b}∪(h6.tf∩B):=by
   ext z;simp only[D,qf,qg,qh,pr,ps,pl,kC,p7,km]
   exact ⟨by
         rintro ⟨((rfl|rfl)|hPm)|(rfl|rfl|rfl|rfl),hzB⟩;{exact (qP he ag hzB).elim};{exact pK (pK rfl)};{exact pL ⟨hPm,hzB⟩};{exact (qP he a7 hzB).elim};{exact pK (pL (pK rfl))};{exact (qP he ah hzB).elim};{exact pK (pL (pL rfl))},
       by
         rintro ((rfl|rfl|rfl)|⟨hPm,hzB⟩);{exact ⟨pK (pK (pL rfl)),ai⟩};{exact ⟨pL (pL (pK rfl)),aj⟩};{exact ⟨pL (pL (pL (pL rfl))),hb⟩}
         {exact ⟨pK (pL hPm),hzB⟩}⟩
  have eF:h6.tf∩A=h6.tf∩af:=(by ext z;simp only[pr];exact ⟨fun ⟨hz,hzA⟩=>⟨hz,(k3 (hG.2.1 z (qd hz))).resolve_right fun fc=>qP he hzA (kA fc)⟩,fun ⟨hz,aa⟩=>⟨hz,kA aa⟩⟩);have eG:h6.tf∩B=h6.tf∩hf:=(by ext z;simp only[pr];exact ⟨fun ⟨hz,hzB⟩=>⟨hz,(k3 (hG.2.1 z (qd hz))).resolve_left fun fb=>qP he (kA fb) hzB⟩,fun ⟨hz,hZ⟩=>⟨hz,kA hZ⟩⟩)
  rw[bw A {p1,p2,p3} (by intro z hz;simp only[pl,km] at hz ⊢;tauto) c9
    (by rw[zi (by simp[aU.symm,aW.symm]),pw aV.symm]),
   bw B {q1,q2,b} (by intro z hz;simp only[pl,km] at hz ⊢;tauto) ca
    (by rw[zi (by simp[aX.symm,(k4 (E hP)).1]),
     pw (k4 (E hQ)).1]),
   eF,eG,dm]
 let hX:Fs V:=A\(o∪D.tf);let hq:Fs V:=B\(o∪D.tf);have cD:#hX=#hq:=(by have dQ:(o∩A)∪(D.tf∩A)⊆A:=k6 zI zI;have dR:(o∩B)∪(D.tf∩B)⊆B:=k6 zI zI;have c9:hX=A\((o∩A)∪(D.tf∩A)):=(by ext z;simp only[hX,pq,ps,pr];tauto);have ca:hq=B\((o∩B)∪(D.tf∩B)):=(by ext z;simp only[hq,pq,ps,pr];tauto);rw[c9,ca,zw dQ,zw dR,ze (ke jc jc hh),ze (ke jc jc hh),U,R,hJ,bN]);have dv:#hq<=LA:=by
  have hM:hq⊆F∪(hf\(h6.tf∩hf)):=by
   intro z hz;rcases kx hz with ⟨hzB,ch⟩;by_cases cl:z∈F;{exact jW _ cl};by_cases fH:z=b;{exfalso;apply ch;refine jG _ (qc ?_);simp[D,fH]}
   have hZ:z∈hf:=kf ⟨hzB,fun h=>by
    simp only[ps,km] at h;rcases h with (h1|h2)|h3;{exact ch (jW _ h1)};{exact cl h2}
    {exact fH h3}⟩
   refine jG _ (kf ⟨hZ,fun h=>ch (jG _ ?_)⟩);rw[qe];exact zu _ (zg _ (qd (ky h).1))
  have hV:#hq<=#F+#(hf\(h6.tf∩hf)):=(k8 hM).trans (kl _ _);have cV:#(hf\(h6.tf∩hf))<=2*al+2:=(by rw[zw zI];omega);have h1:(#hq:Z)<=(#F:Z)+2*(al:Z)+2:=(by have:#hq<=#F+(2*al+2):=hV.trans (zy cV _);exact_mod_cast this);have gi:(al:Z)< e*(m:Z)+1:=zx (by positivity);have g4:hE*(c0/2)*(m:Z)/4<=(LA:Z):=kP _;have dS:(#hq:Z)<=(LA:Z):=by
   dsimp only[θ,e] at*
   have h4:(4:Z)<=c0*hE/64*d*(m:Z):=(by linarith);nlinarith
  exact_mod_cast dS
 set t:=#hX;let eA:Fin t ≃ {x // x∈hX}:=(qr (qn hX)).symm;let eB:Fin t ≃ {y // y∈hq}:=(qr (by rw[qn,<- cD])).symm;have dT:∀ (k:ℕ) (hk:k ≤ t),∃ π:Fin k->Fin q,zF π/\∀ j:Fin k,xE G (Ts (π j)) (eA ⟨j.1,by omega⟩).1 (eB ⟨j.1,by omega⟩).1:=by
  intro k hk
  induction k with
  | zero=>exact ⟨fun j=>j.elim0,fun j=>j.elim0,fun j=>j.elim0⟩
  | succ k ih=>
   obtain ⟨fP,fQ,e2⟩:=ih (by omega);let hs:Fs (Fin q):=univ.image fP;have eg:#hs<=k:=(kk).trans (by simp);let xk:=(eA ⟨k,by omega⟩).1;let yk:=(eB ⟨k,by omega⟩).1;have aQ:xk∈A:=kA (eA ⟨k,by omega⟩).2;have aR:yk∈B:=kA (eB ⟨k,by omega⟩).2;let ht:Fs (Fin q):=uF fun i=>xE G (Ts i) xk yk;have fh:LA<=#ht:=by
    have cm:=bg (xk,yk) (jD ⟨aQ,aR⟩);dsimp only at cm;have gR:#(I.tf.filter fun T=>xE G T xk yk)=#ht:=by
     refine jz (fun T hT=>⟨I.idxOf T,by
        exact List.idxOf_lt_length_iff.mpr (qd (kh hT).1)⟩) ?_ ?_ ?_
     {intro T hT;simp only[ht,pk,pz,p5,Ts,zC];exact (kh hT).2};{intro T1 gD T2 gE hW;have h1:=qd (kh gD).1;have h2:=qd (kh gE).1;have fI:I.idxOf T1=I.idxOf T2:=p4 Fin.val hW;rw[<- zC (List.idxOf_lt_length_iff.mpr h1),<- zC (List.idxOf_lt_length_iff.mpr h2)];simp[fI]};{intro i hi;refine ⟨Ts i,jS ⟨qc (jw _),(kh hi).2⟩,?_⟩;apply pG;have bJ:I[I.idxOf (Ts i)]'(List.idxOf_lt_length_iff.mpr (jw _))=I[i.1]'i.2:=zC _;exact (List.Nodup.getElem_inj_iff bQ).mp bJ}
    omega
   have cb:0< #(ht\hs):=by
    have h1:#ht<=#(ht\hs)+#hs:=by
     have hM:ht⊆(ht\hs)∪hs:=fun i hi=>by
      by_cases hu:i∈hs;{exact jG _ hu};{exact jW _ (kf ⟨hi,hu⟩)}
     exact (k8 hM).trans (kl _ _)
    omega
   obtain ⟨cg,cr⟩:=kU cb;have dc:xE G (Ts cg) xk yk:=(kh (kx cr).1).2;have be:cg∉hs:=(kx cr).2;refine ⟨fun j=>if h:j.1< k then fP ⟨j.1,h⟩ else cg,?_,?_⟩;{intro j1 j2 hW;dsimp only at hW;split_ifs at hW with h1 h2 gL;{exact pG (p4 (Fin.val (n:=k)) (fQ hW))};{exact (be (ki ⟨⟨j1.1,h1⟩,pz _,hW⟩)).elim};{exact (be (ki ⟨⟨j2.1,gL⟩,pz _,hW.symm⟩)).elim};{exact pG (by omega)}};{intro j;dsimp only;split_ifs with h;{exact e2 ⟨j.1,h⟩};{have gj:j.1=k:=(by omega);have gk:(⟨j.1,by omega⟩:Fin t)=⟨k,by omega⟩:=pG gj;rw[gk];exact dc}}
 obtain ⟨π,dp,dq⟩:=dT t pP;let hH:Fin q->Option (V × V):=fun i=>
  if h:∃ j:Fin t,π j=i then some ((eA h.choose).1,(eB h.choose).1) else none
 have h9:∀ i p,hH i=some p<->∃ j:Fin t,π j=i/\p=((eA j).1,(eB j).1):=(by intro i p;dsimp only[hH];split_ifs with h;{simp only[ja];constructor;{intro hp;exact ⟨h.choose,h.choose_spec,hp.symm⟩};{rintro ⟨j,hj,rfl⟩;have:h.choose=j:=dp (h.choose_spec.trans hj.symm);rw[this]}};{simp only[false_iff];rintro ⟨j,hj,_⟩;exact h ⟨j,hj⟩});let hY:=xM hn Ts hH;obtain ⟨b4,bB,ar⟩:=xO he ci hn Ts hH dj dk bU bV (fun i=>⟨(kB _ _) (kA (r i).1),(kB _ _) (kA (r i).2.1),(kB _ _) (kA (r i).2.2.1),(kB _ _) (kA (r i).2.2.2),(h5 i).1,(h5 i).2.1,(h5 i).2.2.1,(h5 i).2.2.2.1,(h5 i).2.2.2.2⟩) bW cj (fun i j=>qx (zn (fun k=>xF (Ts k)) (pz j)) (aE i))
  (fun i p hp=>by
   obtain ⟨j,hj,rfl⟩:=(h9 i p).mp hp;have aZ:=(eA j).2;have b1:=(eB j).2;refine ⟨kA aZ,kA b1,fun k=>?_,fun k=>?_,hj▸dq j⟩;{exact ⟨fun h=>(kx aZ).2 (jW _ (jW _ (jC ⟨k,pz _,h⟩))),fun h=>(kx b1).2 (jW _ (jW _ (jC ⟨k,pz _,h⟩)))⟩}
   {exact ⟨fun h=>(kx aZ).2 (jW _ (jG _ (jC ⟨k,pz _,h⟩))),fun h=>(kx b1).2 (jW _ (jG _ (jC ⟨k,pz _,h⟩)))⟩})
  (fun i1 i2 p1 p2 hne e0 dn=>by
   obtain ⟨j1,go,rfl⟩:=(h9 i1 p1).mp e0;obtain ⟨j2,f1,rfl⟩:=(h9 i2 p2).mp dn;have eh:j1≠j2:=fun h=>hne (go.symm.trans (p4 π h |>.trans f1))
   exact ⟨fun h=>eh (eA.injective (kS h)),fun h=>eh (eB.injective (kS h))⟩)
 let cn:=hY++D;have an:hY.tf=o∪hX∪hq:=by
  dsimp only[hY];rw[xN];ext z;simp only[o,C,ps,pa,pz,p5];constructor
  {
   rintro (⟨i,hi⟩|⟨i,hi⟩);{exact pK (pK (pK ⟨i,hi⟩))}
   {
    rw[xK] at hi
    cases ho:hH i with
    | none=>rw[ho] at hi;exact pK (pK (pL ⟨i,hi⟩))
    | some p=> rw[ho] at hi;rcases k3 hi with hT|hp;{exact pK (pK (pL ⟨i,hT⟩))};{obtain ⟨j,_,rfl⟩:=(h9 i p).mp ho;simp only[pl,km] at hp;rcases hp with rfl|rfl;{exact pK (pL (eA j).2)};{exact pL (eB j).2}}
   }
  }
  {rintro (((⟨i,hi⟩|⟨i,hi⟩)|hzA)|hzB);{exact pK ⟨i,hi⟩};{refine pL ⟨i,?_⟩;rw[xK];cases hH i with | none=>exact hi | some p=>exact jW _ hi};{let j:=eA.symm ⟨z,hzA⟩;refine pL ⟨π j,?_⟩;rw[xK];have ho:hH (π j)=some ((eA j).1,(eB j).1):=(h9 (π j) _).mpr ⟨j,rfl,rfl⟩;rw[ho];have cc:(eA j).1=z:=p4 pe (eA.apply_symm_apply ⟨z,hzA⟩);exact jG _ (cc▸jF _ _)};{let j:=eB.symm ⟨z,hzB⟩;refine pL ⟨π j,?_⟩;rw[xK];have ho:hH (π j)=some ((eA j).1,(eB j).1):=(h9 (π j) _).mpr ⟨j,rfl,rfl⟩;rw[ho];have cc:(eB j).1=z:=p4 pe (eB.apply_symm_apply ⟨z,hzB⟩);exact jG _ (cc▸je (zH _))}}
 refine ⟨cn,?_,?_,?_,?_⟩;{have hne:hY≠[]:=(by intro h;have hF:hY.getLast?=some (Ts ⟨q-1,by omega⟩).2.2.2:=ar;rw[h] at hF;simp at hF);cases h:hY with | nil=>exact (hne h).elim | cons u rest=> have:hY.head?=some a:=bB.trans bT;simpa[cn,h] using this};{have cd:D≠[]:=(by simp[D]);rw[qz _ cd];have fJ:([p2,q2,p3,b]: List V)≠[]:=(by simp);dsimp only[D];rw[qz _ fJ];rfl};{refine ⟨?_,?_⟩;{rw[zY];refine ⟨b4.1,aY.1,fun x hx y hy hW=>?_⟩;subst hW;have fK:x∈o∪hX∪hq:=an▸qc hx;have eH:x∈D.tf:=qc hy;simp only[ps] at fK;rcases fK with (hC|gJ)|gK;{exact qP hh hC eH};{exact (kx gJ).2 (jG _ eH)};{exact (kx gK).2 (jG _ eH)}};{exact x6 b4.2 aY.2 ar rfl cB}};{rw[qf,an];ext z;simp only[ps,hX,hq,pq];constructor;{rintro (((hC|⟨hzA,_⟩)|⟨hzB,_⟩)|ce);{rcases k3 hC with bY|fa;{rcases jT bY with ⟨i,_,b7⟩;rcases mem_insert.mp (bh i b7) with rfl|hzw;{exact pK ha};{rcases k3 hzw with f6|f7;{exact pK ((kB _ _) (kA f6))};{exact pL ((kB _ _) (kA f7))}}};{rcases jT fa with ⟨i,_,b7⟩;simp only[xF,pl,km] at b7;rcases b7 with rfl|rfl|rfl|rfl;{exact pK ((kB _ _) (kA (r i).1))};{exact pL ((kB _ _) (kA (r i).2.1))};{exact pK ((kB _ _) (kA (r i).2.2.1))};{exact pL ((kB _ _) (kA (r i).2.2.2))}}};{exact pK hzA};{exact pL hzB};{have hz:=qd ce;simp only[D,j9,kc,jv,p7] at hz;rcases hz with ((rfl|rfl)|hPm)|(rfl|rfl|rfl|rfl);{exact pK ag};{exact pL ai};{rcases k3 (hG.2.1 z hPm) with fb|fc;{exact pK (kA fb)};{exact pL (kA fc)}};{exact pK a7};{exact pL aj};{exact pK ah};{exact pL hb}}};{rintro (hzA|hzB);{by_cases hC:z∈o;{exact pK (pK (pK hC))};{by_cases ce:z∈D.tf;{exact pL ce};{exact pK (pK (pL ⟨hzA,by simp[hC,ce]⟩))}}};{by_cases hC:z∈o;{exact pK (pK (pK hC))};{by_cases ce:z∈D.tf;{exact pL ce};{exact pK (pL ⟨hzB,by simp[hC,ce]⟩)}}}}}
def xQ (G:Sg V)(C:ℕ)(U:Fs V): Prop:=∀ (l:ℕ),1<=l->l<=C->∀ (x y:Fin l->V),zF x->zF y->(∀ i j,x i≠y j)->(∀ i,x i∉U/\y i∉U)->∃ P:Fin l->List V,(∀ i,x4 G (P i)/\(P i).head?=some (x i)/\(P i).getLast?=some (y i))/\Pairwise (fun i j=>Disjoint (P i).tf (P j).tf)/\(uB fun i=>(P i).tf)=univ
def xR (G:Sg V)(A B:Fs V)(C:ℕ)(U:Fs V): Prop:=∀ (l:ℕ),1<=l->l<=C->∀ (x y:Fin l->V),zF x->zF y->(∀ i j,x i≠y j)->(∀ i,x i∉U/\y i∉U)->#(uF fun i=>x i∈A)+#(uF fun i=>y i∈A)=#(uF fun i=>x i∈B)+#(uF fun i=>y i∈B)->∃ P:Fin l->List V,(∀ i,x4 G (P i)/\(P i).head?=some (x i)/\(P i).getLast?=some (y i))/\Pairwise (fun i j=>Disjoint (P i).tf (P j).tf)/\(uB fun i=>(P i).tf)=univ
lemma xS {G:Sg V}{L H:List V}{u v:V}(n:x4 G L)(m:x4 G H)(d:H.head?=some u)(e:H.getLast?=some v)(o:u≠v)(g:∃ pre suf:List V,L=pre++[u,v]++suf)(f:∀ z∈H,z∈L->z=u\/z=v): ∃ L':List V,x4 G L'/\L'.head?=L.head?/\L'.getLast?=L.getLast?/\L'.tf=L.tf∪H.tf/\(∀ a b:V,(a≠u\/b≠v)->(∃ p s:List V,L=p++[a,b]++s)->∃ p' s':List V,L'=p'++[a,b]++s'):=by
 obtain ⟨pre,suf,q⟩:=g;let L':List V:=pre++H++suf;have D:H≠[]:=(by intro h;rw[h] at d;simp at d);have r:pre.Nodup/\([u,v]: List V).Nodup/\suf.Nodup/\(∀ x∈pre,x∉([u,v]: List V))/\(∀ x∈pre,x∉suf)/\(∀ x∈([u,v]: List V),x∉suf):=(by have R:=n.1;rw[q,zY,zY] at R;refine ⟨R.1.1,R.1.2.1,R.2.1,fun x hx h2=>R.1.2.2 x hx x h2 rfl,fun x hx h2=>R.2.2 x (zu _ hx) x h2 rfl,fun x hx h2=>R.2.2 x (zg _ hx) x h2 rfl⟩);have hB:L'.Nodup:=(by dsimp only[L'];rw[zY,zY];refine ⟨⟨r.1,m.1,fun x hx y hy heq=>?_⟩,r.2.2.1,fun x hx y hy heq=>?_⟩;{subst heq;have hm:x∈L:=(by rw[q];exact zu _ (zu _ hx));rcases f x hy hm with rfl|rfl;{exact r.2.2.2.1 _ hx (by simp)};{exact r.2.2.2.1 _ hx (by simp)}};{subst heq;rcases z9 hx with hA|hJ;{exact r.2.2.2.2.1 x hA hy};{have hm:x∈L:=(by rw[q];exact zg _ hy);rcases f x hJ hm with rfl|rfl;{exact r.2.2.2.2.2 _ (by simp) hy};{exact r.2.2.2.2.2 _ (by simp) hy}}});have B:=n.2;rw[q] at B;have t:yt G.Adj (pre++[u]):=by
  rw[x5] at B ⊢;intro k hk;have hn:k+1< (pre++[u,v]++suf).length:=(by simp at hk ⊢;omega);have h1:(pre++[u])[k]=(pre++[u,v]++suf)[k]:=(by by_cases hp:k< pre.length;{simp[qL hp,qL (by simp;omega:k< (pre++[u,v]).length)]};{have X:k=pre.length:=(by simp at hk;omega);subst X;simp[qL (by simp:pre.length< (pre++[u,v]).length)]});have h2:(pre++[u])[k+1]=(pre++[u,v]++suf)[k+1]:=by
   by_cases hp:k+1< pre.length;{simp[qL hp,qL (by simp;omega:k+1< (pre++[u,v]).length)]}
   {
    have X:k+1=pre.length:=(by simp at hk;omega)
    rw[qE (by omega),qL (by simp;omega:k+1< (pre++[u,v]).length),
     qE (by omega)]
    simp[X]
   }
  rw[h1,h2];exact B k hn
 have w:yt G.Adj (v::suf):=by
  rw[x5] at B ⊢;intro k hk;have hn:pre.length+1+k+1< (pre++[u,v]++suf).length:=(by simp at hk ⊢;omega);have hq:=B (pre.length+1+k) hn;have h1:(pre++[u,v]++suf)[pre.length+1+k]=(v::suf)[k]:=by
   cases k with
   | zero=>
    rw[qL (by simp:pre.length+1+0< (pre++[u,v]).length),
     qE (by omega)]
    simp
   | succ k'=> rw[qE (by simp only[z7,js,j7];omega)];simp only[zc];congr 1;simp only[z7,js,j7];omega
  have h2:(pre++[u,v]++suf)[pre.length+1+k+1]=(v::suf)[k+1]:=(by rw[qE (by simp only[z7,js,j7];omega)];simp only[zc];congr 1;simp only[z7,js,j7];omega);rwa[h1,h2] at hq
 have E:yt G.Adj (pre++H):=(by cases hpre:pre with | nil=>simpa using m.2 | cons a rest=> have T:(a::rest)≠[]:=(by simp);let A:=(a::rest).dropLast;let I:=(a::rest).getLast T;have C:a::rest=A++[I]:=(q5 T).symm;have Y:G.Adj I u:=(by rw[hpre,C] at t;rw[x5] at t;have hC:A.length+1< (A++[I]++[u]).length:=(by simp);have hs:=t A.length hC;simpa[qL,qE] using hs);have W:yt G.Adj (a::rest):=(by rw[hpre] at t;have h4:=x8 t;rw[List.dropLast_append_of_ne_nil (by simp:([u]: List V)≠[])] at h4;simpa using h4);have hb:(a::rest).getLast?=some I:=(by rw[C];simp);exact x6 W m.2 hb d Y);have hr:yt G.Adj L':=(by dsimp only[L'];cases hsuf:suf with | nil=>simpa using E | cons b rest=> rw[hsuf] at w;have K:(pre++H).getLast?=some v:=(by rw[qz _ D];exact e);exact x6 E w.2 K rfl w.1);have hc:L'.head?=L.head?:=by
  dsimp only[L'];rw[q]
  cases pre with
  | nil=> simp only[List.nil_append];cases hH0:H with | nil=>exact (D hH0).elim | cons x xs=> rw[hH0] at d;simp only[jB,ja] at d;subst d;rfl
  | cons a rest=>rfl
 have hd:L'.getLast?=L.getLast?:=by
  dsimp only[L'];rw[q]
  cases hsuf:suf with
  | nil=> simp only[List.append_nil];rw[qz _ D,e,qz _ (by simp:([u,v]: List V)≠[])];rfl
  | cons b rest=>
   rw[qz _ (by simp:b::rest≠[]),
    qz _ (by simp:b::rest≠[])]
 have ht:L'.tf=L.tf∪H.tf:=(by have hE:u∈H:=List.mem_of_head? d;have hF:v∈H:=List.mem_of_getLast? e;dsimp only[L'];rw[q];ext z;simp only[qf,qg,qh,ps,pl,kC,p7];constructor;{rintro ((h1|h2)|h3);{exact pK (pK (pK h1))};{exact pL h2};{exact pK (pL h3)}};{rintro (((h1|(rfl|rfl))|h3)|h2);{exact pK (pK h1)};{exact pK (pL (qc hE))};{exact pK (pL (qc hF))};{exact pL h3};{exact pK (pL h2)}});refine ⟨L',⟨hB,hr⟩,hc,hd,ht,?_⟩;intro a b hI ⟨p,s,ha⟩;have he:p.length+1< L.length:=(by rw[ha];simp);have h5:L[p.length]'(by omega)=a:=by
  rw[zO ha _,qL (by simp only[z7,js,j7];omega),
   qE (by omega)]
  simp
 have h6:L[p.length+1]'he=b:=by
  rw[zO ha _,qL (by simp only[z7,js,j7];omega),
   qE (by omega)]
  simp
 have M:L.length=pre.length+2+suf.length:=(by rw[q];simp;omega);by_cases U:p.length+1< pre.length
 {
  refine ⟨pre.take p.length,pre.drop (p.length+2)++H++suf,?_⟩;have N:pre=pre.take p.length++[a,b]++pre.drop (p.length+2):=by
   have J:pre[p.length]'(by omega)=a:=by
    rw[<- h5,zO q _,qL (by simp only[z7,js,j7];omega),
     qL (by omega)]
   have hf:pre[p.length+1]'U=b:=by
    rw[<- h6,zO q _,qL (by simp only[z7,js,j7];omega),
     qL U]
   calc
    pre=pre.take (p.length+2)++pre.drop (p.length+2):=(List.take_append_drop _ _).symm
    _=(pre.take (p.length+1)++[pre[p.length+1]'U])++pre.drop (p.length+2):=by rw[qw U]
    _=(pre.take p.length++[pre[p.length]'(by omega)]++[b])++pre.drop (p.length+2):=by rw[qw (by omega),hf]
    _=pre.take p.length++[a,b]++pre.drop (p.length+2):=by rw[J];simp[zZ]
  dsimp only[L']
  conv_lhs=>rw[N]
  simp[zZ]
 }
 {
  by_cases hi:p.length+1=pre.length
  {
   have F:b=u:=by
    rw[<- h6,zO q _,qL (by simp only[z7,js,j7];omega),
     qE (by omega)]
    simp[hi]
   have J:pre[p.length]'(by omega)=a:=by
    rw[<- h5,zO q _,qL (by simp only[z7,js,j7];omega),
     qL (by omega)]
   have C:pre=pre.take p.length++[a]:=(by have:=qw (l:=pre) (i:=p.length) (by omega);rw[hi,List.take_length,J] at this;exact this);obtain ⟨h0,hz,O⟩:=q9 D;rw[O] at d;simp only[jB,ja] at d;subst d;refine ⟨pre.take p.length,hz++suf,?_⟩;dsimp only[L']
   conv_lhs=>rw[C,O]
   rw[F];simp[zZ]
  }
  {
   by_cases hj:p.length=pre.length
   {
    exfalso;have S:a=u:=by
     rw[<- h5,zO q _,qL (by simp only[z7,js,j7];omega),
      qE (by omega)]
     simp[hj]
    have F:b=v:=by
     rw[<- h6,zO q _,qL (by simp only[z7,js,j7];omega),
      qE (by omega)]
     simp[hj]
    rcases hI with h|h <;> [exact h S;exact h F]
   }
   {
    by_cases hl:p.length=pre.length+1
    {
     have S:a=v:=by
      rw[<- h5,zO q _,qL (by simp only[z7,js,j7];omega),
       qE (by omega)]
      simp[hl]
     have h7:suf≠[]:=(by intro h;rw[h] at M;simp at M;omega);obtain ⟨s0,h9,Q⟩:=q9 h7;have F:b=s0:=(by have hu:L=pre++[u,v]++(s0::h9):=(by rw[q,Q]);rw[<- h6,zO hu _,qE (by simp only[z7,js,j7];omega)];simp[hl]);let h8:=H.dropLast;let hv:=H.getLast D;have O:H=h8++[hv]:=(q5 D).symm;rw[O] at e;simp only[List.getLast?_concat,ja] at e;subst e;refine ⟨pre++h8,h9,?_⟩;dsimp only[L'];rw[O,Q,S,F];simp[zZ]
    }
    {
     set j:=p.length-(pre.length+2);have hw:j+1< suf.length:=(by omega);have hg:suf[j]'(by omega)=a:=(by rw[<- h5,zO q _,qE (by simp only[z7,js,j7];omega)];congr 1;simp only[j,z7,js,j7]);have hh:suf[j+1]'hw=b:=(by rw[<- h6,zO q _,qE (by simp only[z7,js,j7];omega)];congr 1;simp only[j,z7,js,j7];omega);have P:suf=suf.take j++[a,b]++suf.drop (j+2):=by
      calc
       suf=suf.take (j+2)++suf.drop (j+2):=(List.take_append_drop _ _).symm
       _=(suf.take (j+1)++[suf[j+1]'hw])++suf.drop (j+2):=by rw[qw hw]
       _=(suf.take j++[suf[j]'(by omega)]++[b])++suf.drop (j+2):=by rw[qw (by omega),hh]
       _=suf.take j++[a,b]++suf.drop (j+2):=by rw[hg];simp[zZ]
     refine ⟨pre++H++suf.take j,suf.drop (j+2),?_⟩;dsimp only[L']
     conv_lhs=>rw[P]
     simp[zZ]
    }
   }
  }
 }
lemma xT {G:Sg V}[Dr G.Adj]{h l:ℕ}(A B:Fin h->Fs V)(b:∀ i j,Disjoint (A i) (B j))(m:Pairwise fun i j=>Disjoint (A i) (A j))(n:Pairwise fun i j=>Disjoint (B i) (B j))(p:Fs V)(d:p∪(uB fun i=>A i∪B i)=univ)(e:Fin l->List V)(x y:Fin l->V)(f:∀ r,x4 G (e r)/\(e r).head?=some (x r)/\(e r).getLast?=some (y r))(g:Pairwise fun r1 r2=>Disjoint (e r1).tf (e r2).tf)(o:p⊆uB fun r=>(e r).tf)(a:∀ i:Fin h,∃ (r:Fin l) (u v:V),((u∈A i/\v∈B i)\/(u∈B i/\v∈A i))/\(∃ pre suf:List V,e r=pre++[u,v]++suf)/\∃ H:List V,x4 G H/\H.head?=some u/\H.getLast?=some v/\H.tf=((A i∪B i)\(uB fun s=>(e s).tf))∪{u,v}): ∃ P:Fin l->List V,(∀ r,x4 G (P r)/\(P r).head?=some (x r)/\(P r).getLast?=some (y r))/\Pairwise (fun r1 r2=>Disjoint (P r1).tf (P r2).tf)/\(uB fun r=>(P r).tf)=univ:=by
 let h4:Fs V:=uB fun r=>(e r).tf;have S:Pairwise fun i j=>Disjoint (A i∪B i) (A j∪B j):=(by intro i j hA;exact qT ⟨qM ⟨m hA,b i j⟩,qM ⟨(b j i).symm,n hA⟩⟩);have hs:∀ k ≤ h,∃ P:Fin l->List V,(∀ r,x4 G (P r)/\(P r).head?=some (x r)/\(P r).getLast?=some (y r))/\Pairwise (fun r1 r2=>Disjoint (P r1).tf (P r2).tf)/\(uB fun r=>(P r).tf)=h4∪(uF fun i:Fin h=>i.1< k).biUnion (fun i=>A i∪B i)/\
   (∀ i:Fin h,k<=i.1->let r:=(a i).choose
    let u:=(a i).choose_spec.choose;let v:=(a i).choose_spec.choose_spec.choose
    ∃ pre suf:List V,P r=pre++[u,v]++suf):=by
  intro k hk
  induction k with
  | zero=> refine ⟨e,f,g,?_,fun i _=>(a i).choose_spec.choose_spec.choose_spec.2.1⟩;simp[h4]
  | succ k ih=> obtain ⟨P,T,F,h6,L⟩:=ih (by omega);let C:Fin h:=⟨k,by omega⟩;let U:=(a C).choose;let u0:=(a C).choose_spec.choose;let v0:=(a C).choose_spec.choose_spec.choose;have q:(u0∈A C/\v0∈B C)\/(u0∈B C/\v0∈A C):=(a C).choose_spec.choose_spec.choose_spec.1;obtain ⟨H,hy,hl,hm,h7⟩ : ∃ H:List V,x4 G H/\H.head?=some u0/\H.getLast?=some v0/\H.tf=((A C∪B C)\h4)∪{u0,v0}:=(a C).choose_spec.choose_spec.choose_spec.2.2;have hf:u0≠v0:=(by rcases q with ⟨hM,hN⟩|⟨hO,hP⟩;{exact fun hb=>qP (b C C) hM (hb▸hN)};{exact fun hb=>qP (b C C) hP (hb.symm▸hO)});have D:∀ r:Fin l,∀ z∈H,z∈P r->z=u0\/z=v0:=(by intro r z Q hB;have ht:z∈((A C∪B C)\h4)∪{u0,v0}:=h7▸qc Q;rcases k3 ht with hc|hq;{exfalso;have J:z∈uB fun s=>(P s).tf:=jC ⟨r,pz r,qc hB⟩;rw[h6] at J;rcases k3 J with W|ho;{exact (kx hc).2 W};{rcases jT ho with ⟨j,hj,R⟩;have hD:j≠C:=(by intro h;have:=(kh hj).2;rw[h] at this;dsimp[C] at this;omega);exact qP (S hD) R (kx hc).1}};{simp only[pl,km] at hq;exact hq});have t:∃ pre suf:List V,P U=pre++[u0,v0]++suf:=L C pP;obtain ⟨hI,hn,X,Y,w,h0⟩:=xS (T U).1 hy hl hm hf t (D U);let P':Fin l->List V:=fun r=>if r=U then hI else P r;refine ⟨P',?_,?_,?_,?_⟩;{intro r;dsimp only[P'];split_ifs with h;{subst h;exact ⟨hn,X.trans (T U).2.1,Y.trans (T U).2.2⟩};{exact T r}};{intro r1 r2 E;dsimp only[P'];split_ifs with h1 h2 hS;{exact (E (h1.trans h2.symm)).elim};{subst h1;rw[w,disjoint_union_left];refine ⟨F E,?_⟩;rw[zo];intro z Q h8;rcases D r2 z (qd Q) (qd h8) with hd|he;{obtain ⟨pre,suf,I⟩:=t;have M:u0∈(P U).tf:=(by rw[I];simp);exact qP (F E) M (hd▸h8)};{obtain ⟨pre,suf,I⟩:=t;have N:v0∈(P U).tf:=(by rw[I];simp);exact qP (F E) N (he▸h8)}};{subst hS;rw[w,disjoint_union_right];refine ⟨F E,?_⟩;rw[zf];intro z Q h9;rcases D r1 z (qd Q) (qd h9) with hd|he;{obtain ⟨pre,suf,I⟩:=t;have M:u0∈(P U).tf:=(by rw[I];simp);exact qP (F E) (hd▸h9) M};{obtain ⟨pre,suf,I⟩:=t;have N:v0∈(P U).tf:=(by rw[I];simp);exact qP (F E) (he▸h9) N}};{exact F E}};{have hg:(uB fun r=>(P' r).tf)=(uB fun r=>(P r).tf)∪H.tf:=(by ext z;simp only[P',pa,pz,p5,ps];constructor;{rintro ⟨r,hr⟩;split_ifs at hr with h;{subst h;rw[w] at hr;rcases k3 hr with h1|h2;{exact pK ⟨U,h1⟩};{exact pL h2}};{exact pK ⟨r,hr⟩}};{rintro (⟨r,hr⟩|Q);{refine ⟨r,?_⟩;split_ifs with h;{subst h;rw[w];exact jW _ hr};{exact hr}};{refine ⟨U,?_⟩;simp[w,Q]}});rw[hg,h6,h7];ext z;simp only[ps,pa,pk,pz,p5,pq,pl,km];constructor;{rintro ((h1|⟨j,hj,R⟩)|(⟨ha,_⟩|(rfl|rfl)));{exact pK h1};{exact pL ⟨j,by omega,R⟩};{exact pL ⟨C,by dsimp[C];omega,ha⟩};{exact pL ⟨C,by dsimp[C];omega,by rcases q with ⟨h,_⟩|⟨h,_⟩;exact pK h;exact pL h⟩};{exact pL ⟨C,by dsimp[C];omega,by rcases q with ⟨_,h⟩|⟨_,h⟩;exact pL h;exact pK h⟩}};{rintro (h1|⟨j,hj,R⟩);{exact pK (pK h1)};{by_cases hE:j.1< k;{exact pK (pL ⟨j,hE,R⟩)};{have hx:j=C:=pG (by dsimp[C];omega);rw[hx] at R;by_cases W:z∈h4;{exact pK (pK W)};{exact pL (pK ⟨R,W⟩)}}}}};{intro i hi;dsimp only[P'];set ri:=(a i).choose;set ui:=(a i).choose_spec.choose;set vi:=(a i).choose_spec.choose_spec.choose;have O:=L i (by omega);split_ifs with hT;{have K:∃ pre suf:List V,P U=pre++[ui,vi]++suf:=(by rwa[<- hT]);have hu:i≠C:=(by intro h;rw[h] at hi;dsimp[C] at hi;omega);have hh:ui≠u0\/vi≠v0:=(by left;intro hb;have hG:ui∈A i∪B i:=(by rcases (a i).choose_spec.choose_spec.choose_spec.1 with ⟨h,_⟩|⟨h,_⟩;{exact jW _ h};{exact jG _ h});have hH:u0∈A C∪B C:=(by rcases q with ⟨h,_⟩|⟨h,_⟩;{exact jW _ h};{exact jG _ h});exact qP (S hu) hG (hb▸hH));exact h0 ui vi hh K};{exact O}}
 obtain ⟨P,hJ,hK,hz,_⟩:=hs h pP;refine ⟨P,hJ,hK,?_⟩;rw[hz];ext z;simp only[ps,pa,pk,pz,p5,p8];rcases k3 (d.symm▸pz z) with W|ha;{exact pK (o W)};{rcases jT ha with ⟨i,_,hR⟩;exact pL ⟨i,i.2,k3 hR⟩}
def xU {h:ℕ}(R1:Sg (Fin h × Bool))(p q:Fin h × Bool): Prop:=p.1≠q.1/\R1.Adj (p.1,!p.2) q
instance instDecidableRelShiftedDigraph {h:ℕ} (R1:Sg (Fin h × Bool))
  [Dr R1.Adj]: Dr (xU R1):=
 fun p q=>show Decidable (p.1≠q.1/\R1.Adj (p.1,!p.2) q) from inferInstance
set_option maxHeartbeats 800000 in
lemma xV {G:Sg V}[Dr G.Adj]{h m:ℕ}(d:Fin h × Bool->Fs V)(e:∀ c,#(d c)=m)(l:Pairwise fun c1 c2=>Disjoint (d c1) (d c2)){J:Sg (Fin h × Bool)}[Dr J.Adj]{k d1:Z}(M:0< k)(O:0< d1)(N:16*k<=d1)(A:∀ c1 c2,J.Adj c1 c2->G.IsUniform k (d c1) (d c2)/\d1<=(G.edgeDensity (d c1) (d c2): Z))(o:∀ i:Fin h,G.IsUniform k (d (i,false)) (d (i,true))/\d1<=(G.edgeDensity (d (i,false)) (d (i,true)): Z))(Q:List (Fin h × Bool))(D:Q≠[])(B:yt (xU J) Q)(K:(4*Q.length+10:Z)<=k*(m:Z))(f:Fs V)(E:∀ c,(#(f∩d c): Z)<=(m:Z)/2)(g a:V)(H:∀ c0,Q.head?=some c0->g∈d c0)(I:∀ cl,Q.getLast?=some cl->a∈d (cl.1,!cl.2))(t:g∉f)(u:a∉f)(C:g≠a)(n j:Fs V)(v:∀ c0,Q.head?=some c0->n⊆(G.nb g∩d (c0.1,!c0.2))\f/\2*k*(m:Z)<=(#n:Z))(w:∀ cl,Q.getLast?=some cl->j⊆(G.nb a∩d cl)\f/\2*k*(m:Z)<=(#j:Z)): ∃ L:List V,x4 G L/\L.head?=some g/\L.getLast?=some a/\L.length=4*Q.length/\Disjoint L.tf f/\(∀ i:Fin h,#(L.tf∩d (i,false))=#(L.tf∩d (i,true)))/\(∀ c:Fin h × Bool,#(L.tf∩d c)<=2*(Q.count c+Q.count (c.1,!c.2)))/\(L.tf⊆Q.tf.biUnion fun c=>d c∪d (c.1,!c.2)):=by
 have aX:(0:Z)< (m:Z):=(by have:(10:Z)<=k*(m:Z):=(by linarith [j3 (α:=Z) Q.length]);have:0< k*(m:Z):=(by linarith);exact pos_of_mul_pos_right this M.le);have hj:∀ c:Fin h × Bool,G.IsUniform k (d c) (d (c.1,!c.2))/\d1<=(G.edgeDensity (d c) (d (c.1,!c.2)): Z):=by
  rintro ⟨i,b⟩
  cases b
  {exact o i};{exact ⟨(o i).1.symm,by rw[jx];exact (o i).2⟩}
 have ao:∀ (c:Fin h × Bool) (p s:V) (Np Ns F:Fs V),p∈d c->s∈d (c.1,!c.2)->Np⊆G.nb p∩d (c.1,!c.2)->Ns⊆G.nb s∩d c->2*k*(m:Z)<=(#Np:Z)->2*k*(m:Z)<=(#Ns:Z)->(#F:Z)<=(4*Q.length+10:Z)->∃ q∈Np\F,∃ r∈Ns\F,G.Adj q r:=by
  intro c p s Np Ns F _ _ bA bB bC bD bO;have b3:(#(d (c.1,!c.2)): Z)*k<=(#(Np\F): Z):=by
   rw[e];have hL:Np⊆(Np\F)∪F:=fun z hz=>by
    by_cases h:z∈F <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   have hp:#Np<=#(Np\F)+#F:=(k8 hL).trans (kl _ _);have aH:(#Np:Z)<=(#(Np\F): Z)+(#F:Z):=(by exact_mod_cast hp);linarith
  have b4:(#(d c): Z)*k<=(#(Ns\F): Z):=by
   rw[e];have hL:Ns⊆(Ns\F)∪F:=fun z hz=>by
    by_cases h:z∈F <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   have hp:#Ns<=#(Ns\F)+#F:=(k8 hL).trans (kl _ _);have aH:(#Ns:Z)<=(#(Ns\F): Z)+(#F:Z):=(by exact_mod_cast hp);linarith
  have bl:=hj c;have bm:(Ns\F).Nonempty:=kU (j5 (jX (by rw[e];positivity) b4));have bn:(Np\F).Nonempty:=kU (j5 (jX (by rw[e];positivity) b3));obtain ⟨r,hr,q,hq,bx⟩:=xr bl.1 (by linarith:k< (G.edgeDensity (d c) (d (c.1,!c.2)): Z)) (sdiff_subset.trans (bB.trans zI)) (sdiff_subset.trans (bA.trans zI)) b4 b3 bm bn;exact ⟨q,hq,r,hr,bx.symm⟩
 have a9:∀ (c0:Fin h × Bool) (u0 q0 r0 s0:V),u0∈d c0->r0∈d c0->q0∈d (c0.1,!c0.2)->s0∈d (c0.1,!c0.2)->r0≠u0->q0≠s0->G.Adj u0 q0->G.Adj q0 r0->G.Adj r0 s0->let L:=[u0,q0,r0,s0]
   x4 G L/\
   (∀ i:Fin h,#(L.tf∩d (i,false))=#(L.tf∩d (i,true)))/\
   (∀ c:Fin h × Bool,#(L.tf∩d c)<=if c=c0\/c=(c0.1,!c0.2) then 2 else 0):=by
  intro c0 u0 q0 r0 s0 aU hR hQ hS bg bh bE bF bG;have aw:Disjoint (d c0) (d (c0.1,!c0.2)):=l (by intro h;have:=p4 Prod.snd h;cases c0.2 <;> simp at this);have T:∀ x∈d c0,∀ y∈d (c0.1,!c0.2),x≠y:=fun x hx y hy h=> qP aw hx (h▸hy);have ae:([u0,q0,r0,s0]: List V).tf∩d c0={u0,r0}:=by
   ext z;simp only[qg,qh,pr,pl,kC,p7,km]
   exact ⟨by
         rintro ⟨rfl|rfl|rfl|rfl,hz⟩;{exact pK rfl};{exact (T z hz z hQ rfl).elim};{exact pL rfl};{exact (T z hz z hS rfl).elim},
       by rintro (rfl|rfl) <;> [exact ⟨pK rfl,aU⟩;exact ⟨pL (pL (pK rfl)),hR⟩]⟩
  have af:([u0,q0,r0,s0]: List V).tf∩d (c0.1,!c0.2)={q0,s0}:=by
   ext z;simp only[qg,qh,pr,pl,kC,p7,km]
   exact ⟨by
         rintro ⟨rfl|rfl|rfl|rfl,hz⟩;{exact (T z aU z hz rfl).elim};{exact pK rfl};{exact (T z hR z hz rfl).elim};{exact pL rfl},
       by rintro (rfl|rfl) <;> [exact ⟨pL (pK rfl),hQ⟩;exact ⟨pL (pL (pL rfl)),hS⟩]⟩
  have hW:∀ c:Fin h × Bool,c≠c0->c≠(c0.1,!c0.2)->([u0,q0,r0,s0]: List V).tf∩d c=∅:=(by intro c h1 h2;rw[qD];intro z hz;rcases ky hz with ⟨aV,av⟩;simp only[qg,qh,pl,kC,p7] at aV;rcases aV with rfl|rfl|rfl|rfl;{exact qP (l h1.symm) aU av};{exact qP (l h2.symm) hQ av};{exact qP (l h1.symm) hR av};{exact qP (l h2.symm) hS av});refine ⟨⟨?_,bE,bF,bG,trivial⟩,?_,?_⟩;{simp only[j8,kc,jv,p7,pO,jY,jh,p6];exact ⟨⟨T u0 aU q0 hQ,bg.symm,T u0 aU s0 hS⟩,⟨(T r0 hR q0 hQ).symm,bh⟩,T r0 hR s0 hS⟩}
  {
   intro i;by_cases hi:i=c0.1
   {
    subst hi
    cases hb:c0.2
    {have ba:c0=(c0.1,false):=px rfl hb;have aI:(c0.1,!c0.2)=(c0.1,true):=(by simp[hb]);rw[<- ba,<- aI,ae,af,pw bg.symm,pw bh]};{have ba:c0=(c0.1,true):=px rfl hb;have aI:(c0.1,!c0.2)=(c0.1,false):=(by simp[hb]);rw[<- aI,<- ba,af,ae,pw bh,pw bg.symm]}
   }
   {rw[hW (i,false) (fun h=>hi (p4 Prod.fst h)) (fun h=>hi (p4 Prod.fst h)),hW (i,true) (fun h=>hi (p4 Prod.fst h)) (fun h=>hi (p4 Prod.fst h))]}
  }
  {intro c;split_ifs with hc;{rcases hc with rfl|rfl <;> [rw[ae];rw[af]] <;> exact kV};{push Not at hc;rw[hW c hc.1 hc.2];simp}}
 have bp:∀ (Q':List (Fin h × Bool)) (hQ'_ne:Q'≠[]) (hQ'_dir:yt (xU J) Q') (P:Fs V) (hE:#P+4*Q'.length<=4*Q.length) (u0:V) (au:∀ c0,Q'.head?=some c0->u0∈d c0) (hu0_not:u0∉f∪P) (hv_notE:a∉P) (hu0_ne_v:u0≠a) (hv_in':∀ cl,Q'.getLast?=some cl->a∈d (cl.1,!cl.2)) (Nu0:Fs V) (hNu0:∀ c0,Q'.head?=some c0->Nu0⊆(G.nb u0∩d (c0.1,!c0.2))\f/\2*k*(m:Z)<=(#Nu0:Z)) (hNv':∀ cl,Q'.getLast?=some cl->j⊆(G.nb a∩d cl)\f/\2*k*(m:Z)<=(#j:Z)),∃ L:List V,x4 G L/\L.head?=some u0/\L.getLast?=some a/\L.length=4*Q'.length/\Disjoint L.tf (f∪P)/\(∀ i:Fin h,#(L.tf∩d (i,false))=#(L.tf∩d (i,true)))/\(∀ c:Fin h × Bool,#(L.tf∩d c)<=2*(Q'.count c+Q'.count (c.1,!c.2)))/\(L.tf⊆Q'.tf.biUnion fun c=>d c∪d (c.1,!c.2)):=by
  intro Q'
  induction Q' with
  | nil=>intro h;exact (h rfl).elim
  | cons c0 rest ih=>
   intro _ b9 P hE u0 au hu0_not hv_notE hu0_ne_v hv_in' Nu0 hNu0 hNv';have hu:u0∈d c0:=au c0 rfl;obtain ⟨W,aq⟩:=hNu0 c0 rfl
   cases rest with
   | nil=>
    have hX:a∈d (c0.1,!c0.2):=hv_in' c0 rfl;obtain ⟨hH,bd⟩:=hNv' c0 rfl;let F:Fs V:=insert u0 (insert a P);have aJ:(#F:Z)<=(4*Q.length+10:Z):=(by have h1:#F<=#P+2:=(jV _ _).trans (zr (jV _ _) 1);have h2:#F<=4*Q.length+10:=(by simp at hE;omega);exact_mod_cast h2);obtain ⟨q0,hQ,r0,hR,an⟩:=ao c0 u0 a Nu0 j F hu hX (W.trans kA) (hH.trans kA) aq bd aJ;have hm:=(kx hQ).1;have hY:=(kx hR).1;have hT:q0∉F:=(kx hQ).2;have hU:r0∉F:=(kx hR).2;have hs:q0∈d (c0.1,!c0.2):=(ky (kA (W hm))).2;have hG:r0∈d c0:=(ky (kA (hH hY))).2;have ag:G.Adj u0 q0:=(qb G u0 q0).mp (ky (kA (W hm))).1;have bq:G.Adj r0 a:=((qb G a r0).mp (ky (kA (hH hY))).1).symm;have ax:q0≠a:=fun h=>hT (h▸je (jF _ _));have hw:r0≠u0:=fun h=>hU (h▸jF _ _);let L:=[u0,q0,r0,a];obtain ⟨be,b0,b1⟩:=a9 c0 u0 q0 r0 a hu hG hs hX hw ax ag an bq;refine ⟨L,be,rfl,rfl,by simp[L],?_,b0,?_,?_⟩;{rw[zo];intro z aV hI;simp only[L,qg,qh,pl,kC,p7] at aV;rcases aV with rfl|rfl|rfl|rfl;{exact hu0_not hI};{rcases k3 hI with h1|h2;{exact (kx (W hm)).2 h1};{exact hT (je (je h2))}};{rcases k3 hI with h1|h2;{exact (kx (hH hY)).2 h1};{exact hU (je (je h2))}};{rcases k3 hI with h1|h2;{exact u h1};{exact hv_notE h2}}}
    {
     intro c;dsimp only[L];have h1:=b1 c;split_ifs at h1 with hc
     {
      have:1<=[c0].count c+[c0].count (c.1,!c.2):=by rcases hc with rfl|rfl <;> simp
      omega
     }
     {omega}
    }
    {intro z hz;simp only[L,qg,qh,pl,kC,p7,pa,ps,km] at hz ⊢;rcases hz with rfl|rfl|rfl|rfl;{exact ⟨c0,rfl,pK hu⟩};{exact ⟨c0,rfl,pL hs⟩};{exact ⟨c0,rfl,pK hG⟩};{exact ⟨c0,rfl,pL hX⟩}}
   | cons c1 tail=>
    have aK:xU J c0 c1:=b9.1;have hM:=A (c0.1,!c0.2) c1 aK.2;have X:=hj c0;have hN:=hj c1;let he:=d c0\f;let U:=d c1\f;let hl:=d (c1.1,!c1.2)\f;have R:∀ c,(m:Z)/2<=(#(d c\f): Z):=fun c=>by
     have h1:#(d c\f)=#(d c)-#(f∩d c):=(by rw[<- zw (zI (s₁:=f) (s₂:=d c))];congr 1;ext z;simp only[pq,pr];tauto);have hp:#(f∩d c)<=m:=(by rw[<- e c];exact k8 zI);rw[h1,e c,ks hp];linarith [E c]
    have hJ:∀ c,(d c\f).Nonempty:=fun c=> kU (j5 (jX (by positivity) (R c)));have hZ:∀ c,(d c).Nonempty:=fun c=> kU (e c▸j5 aX);let h0:=d (c0.1,!c0.2) |>.filter fun s=> (#(G.nb s∩he): Z)<=((G.edgeDensity (d (c0.1,!c0.2)) (d c0): Z)-k)*(#he:Z);let hg:=d (c0.1,!c0.2) |>.filter fun s=> (#(G.nb s∩U): Z)<=((G.edgeDensity (d (c0.1,!c0.2)) (d c1): Z)-k)*(#U:Z);have b5:(#h0:Z)< (m:Z)*k:=by
     have h:=xt X.1.symm (hZ _) kA
      (by
        rw[e];have br:=R c0;have b6:k<=1/2:=(by have:=X.2;linarith [edgeDensity_le_one' G (d c0) (d (c0.1,!c0.2))])
        nlinarith)
      (hJ c0)
     rwa[e] at h
    have b7:(#hg:Z)< (m:Z)*k:=by
     have h:=xt hM.1 (hZ _) kA
      (by
        rw[e];have br:=R c1;have b6:k<=1/2:=(by have:=X.2;linarith [edgeDensity_le_one' G (d c0) (d (c0.1,!c0.2))])
        nlinarith)
      (hJ c1)
     rwa[e] at h
    let hn:=(d (c0.1,!c0.2)\(f∪P∪{u0,a}))\(h0∪hg);have ah:hn.Nonempty:=by
     rw[<- py];have hL:d (c0.1,!c0.2)\f⊆hn∪P∪{u0,a}∪h0∪hg:=by
      intro z hz;rcases kx hz with ⟨bI,b2⟩;by_cases h1:z∈P;{exact jW _ (jW _ (jW _ (jG _ h1)))};by_cases h2:z∈({u0,a}: Fs V);{exact jW _ (jW _ (jG _ h2))};by_cases h3:z∈h0;{exact jW _ (jG _ h3)};by_cases h4:z∈hg;{exact jG _ h4}
      exact jW _ (jW _ (jW _ (jW _
        (kf ⟨kf ⟨bI,by simp only[ps,pO];exact ⟨⟨b2,h1⟩,h2⟩⟩,
         by simp only[ps,pO];exact ⟨h3,h4⟩⟩))))
     have hp:#(d (c0.1,!c0.2)\f)<=#hn+#P+2+#h0+#hg:=(by have a0:=k8 hL;have a1:=kl (hn∪P∪{u0,a}∪h0) hg;have a2:=kl (hn∪P∪{u0,a}) h0;have a3:=kl (hn∪P) {u0,a};have a4:=kl hn P;have a5:#({u0,a}: Fs V)<=2:=(jV _ _).trans (by simp);omega);have aH:(#(d (c0.1,!c0.2)\f): Z)<=(#hn:Z)+(#P:Z)+2+(#h0:Z)+(#hg:Z):=(by exact_mod_cast hp);have aZ:(#P:Z)<=(4*Q.length:Z):=(by exact_mod_cast (by omega:#P<=4*Q.length));have bL:k<=1/16:=(by have:=X.2;linarith [edgeDensity_le_one' G (d c0) (d (c0.1,!c0.2))]);have aL:(0:Z)< (#hn:Z):=(by nlinarith [R (c0.1,!c0.2)]);exact_mod_cast aL
    obtain ⟨s0,hS⟩:=ah;have ht:s0∈d (c0.1,!c0.2):=(kx (kx hS).1).1;have hO:s0∉f∪P∪{u0,a}:=(kx (kx hS).1).2;have ai:s0∉h0:=fun h=>(kx hS).2 (jW _ h);have aj:s0∉hg:=fun h=>(kx hS).2 (jG _ h);have ay:2*k*(m:Z)<=(#(G.nb s0∩he): Z):=(by have bs:((G.edgeDensity (d (c0.1,!c0.2)) (d c0): Z)-k)*(#he:Z) < (#(G.nb s0∩he): Z):=(by by_contra hp;push Not at hp;exact ai (jS ⟨ht,hp⟩));have hd:d1<=(G.edgeDensity (d (c0.1,!c0.2)) (d c0): Z):=(by rw[jx];exact X.2);have hf:=R c0;nlinarith);have bj:(d1/4)*(m:Z)<=(#(G.nb s0∩U): Z):=(by have bs:((G.edgeDensity (d (c0.1,!c0.2)) (d c1): Z)-k)*(#U:Z) < (#(G.nb s0∩U): Z):=(by by_contra hp;push Not at hp;exact aj (jS ⟨ht,hp⟩));have hd:=hM.2;have hf:=R c1;nlinarith);let F0:Fs V:=insert u0 (insert s0 (insert a P));have az:(#F0:Z)<=(4*Q.length+10:Z):=(by have h1:#F0<=#P+3:=(jV _ _).trans (zr ((jV _ _).trans (zr (jV _ _) 1)) 1);have h2:#F0<=4*Q.length+10:=(by omega);exact_mod_cast h2);obtain ⟨q0,hQ,r0,hR,an⟩:=ao c0 u0 s0 Nu0 (G.nb s0∩he) F0 hu ht (W.trans kA) (qV kA) aq ay az;have hm:=(kx hQ).1;have hA:q0∉F0:=(kx hQ).2;have ak:r0∈G.nb s0∩he:=(kx hR).1;have hB:r0∉F0:=(kx hR).2;have hs:q0∈d (c0.1,!c0.2):=(ky (kA (W hm))).2;have hG:=(kx (ky ak).2).1;have ag:G.Adj u0 q0:=(qb G u0 q0).mp (ky (kA (W hm))).1;have bb:=((qb G s0 r0).mp (ky ak).1).symm;let h9:=d c1 |>.filter fun p=> (#(G.nb p∩hl): Z)<=((G.edgeDensity (d c1) (d (c1.1,!c1.2)): Z)-k)*(#hl:Z);have b8:(#h9:Z)< (m:Z)*k:=by
     have h:=xt hN.1 (hZ _) kA
      (by
        rw[e];have br:=R (c1.1,!c1.2);have b6:k<=1/2:=(by have:=X.2;linarith [edgeDensity_le_one' G (d c0) (d (c0.1,!c0.2))])
        nlinarith)
      (hJ (c1.1,!c1.2))
     rwa[e] at h
    let S:Fs V:=insert u0 (insert q0 (insert r0 (insert s0 P)));let ha:=((G.nb s0∩U)\(S∪{a}))\h9;have aa:ha.Nonempty:=(by rw[<- py];have hL:G.nb s0∩U⊆ha∪S∪{a}∪h9:=(by intro z hz;by_cases h1:z∈S;{exact jW _ (jW _ (jG _ h1))};by_cases h2:z∈({a}: Fs V);{exact jW _ (jG _ h2)};by_cases h3:z∈h9;{exact jG _ h3};exact jW _ (jW _ (jW _ (kf ⟨kf ⟨hz,by simp only[ps,pO];exact ⟨h1,h2⟩⟩,h3⟩))));have bt:#S<=#P+4:=(jV _ _).trans (zr ((jV _ _).trans (zr ((jV _ _).trans (zr (jV _ _) 1)) 1)) 1);have hp:#(G.nb s0∩U)<=#ha+#S+1+#h9:=(by have a0:=k8 hL;have a1:=kl (ha∪S∪{a}) h9;have a2:=kl (ha∪S) {a};have a3:=kl ha S;simp only[jU] at a2;omega);have aH:(#(G.nb s0∩U): Z)<=(#ha:Z)+(#P:Z)+5+(#h9:Z):=(by have:#(G.nb s0∩U)<=#ha+#P+5+#h9:=(by omega);exact_mod_cast this);have aZ:(#P:Z)<=(4*Q.length:Z):=(by exact_mod_cast (by omega:#P<=4*Q.length));have aL:(0:Z)< (#ha:Z):=(by nlinarith);exact_mod_cast aL);obtain ⟨p1,bf⟩:=aa;have a6:p1∈G.nb s0∩U:=(kx (kx bf).1).1;have hP:p1∉S∪{a}:=(kx (kx bf).1).2;have ab:p1∉h9:=(kx bf).2;have bc:=(qb G s0 p1).mp (ky a6).1;have ap:=(kx (ky a6).2).1;have a7:=(kx (ky a6).2).2;have aM:2*k*(m:Z)<=(#(G.nb p1∩hl): Z):=(by have bs:((G.edgeDensity (d c1) (d (c1.1,!c1.2)): Z)-k)*(#hl:Z) < (#(G.nb p1∩hl): Z):=(by by_contra hp;push Not at hp;exact ab (jS ⟨ap,hp⟩));have hd:=hN.2;have hf:=R (c1.1,!c1.2);nlinarith);have aN:#S+4*(c1::tail).length<=4*Q.length:=(by have h1:#S<=#P+4:=(jV _ _).trans (zr ((jV _ _).trans (zr ((jV _ _).trans (zr (jV _ _) 1)) 1)) 1);simp only[js] at hE ⊢;omega);obtain ⟨a8,ar,hK,aA,aQ,hV,aR,aS,aT⟩:=ih (by simp) b9.2 S aN p1 (fun c h=>by simp only[jB,ja] at h;subst h;exact ap)
      (fun h=>by
        rcases k3 h with h1|h2;{exact a7 h1}
        {exact hP (jW _ h2)})
      (fun h=>by
        simp only[S,pl] at h;rcases h with h1|h2|h3|h4|h5;{exact hu0_ne_v h1.symm};{exact hA (h2.symm▸je (je (jF _ _)))};{exact hB (h3.symm▸je (je (jF _ _)))};{exact hO (jG _ (h4.symm▸je (zH _)))}
        {exact hv_notE h5})
      (fun h=>hP (jG _ (mem_singleton.mpr h)))
      (fun cl hcl=>hv_in' cl (by simpa using hcl))
      (G.nb p1∩hl)
      (fun c h=>by
        simp only[jB,ja] at h;subst h;refine ⟨?_,aM⟩;intro z hz;rcases ky hz with ⟨bJ,bv⟩
        exact kf ⟨kg ⟨bJ,(kx bv).1⟩,(kx bv).2⟩)
      (fun cl hcl=>hNv' cl (by simpa using hcl))
    let hh:=[u0,q0,r0,s0];have al:q0≠s0:=fun h=>hA (h▸je (jF _ _));have hw:r0≠u0:=fun h=>hB (h▸jF _ _);obtain ⟨ad,aB,aC⟩:=a9 c0 u0 q0 r0 s0 hu hG hs ht hw al ag an bb;have Y:Disjoint hh.tf a8.tf:=(by rw[zo];intro z aW bH;have bu:z∈S:=(by simp only[hh,qg,qh,pl,kC,p7] at aW;simp only[S,pl];rcases aW with rfl|rfl|rfl|rfl <;> tauto);exact qP hV bH (jG _ bu));have ac:Disjoint (hh++a8).tf (f∪P):=(by rw[qf,disjoint_union_left];refine ⟨?_,z2 (k6 jd (fun z hz=> jG _ (je (je (je (je hz)))))) hV⟩;rw[zo];intro z aW hI;simp only[hh,qg,qh,pl,kC,p7] at aW;rcases aW with rfl|rfl|rfl|rfl;{exact hu0_not hI};{rcases k3 hI with h1|h2;{exact (kx (W hm)).2 h1};{exact hA (je (je (je h2)))}};{rcases k3 hI with h1|h2;{exact (kx (ky ak).2).2 h1};{exact hB (je (je (je h2)))}};{exact hO (jW _ hI)});refine ⟨hh++a8,⟨?_,?_⟩,rfl,?_,?_,ac,?_,?_,?_⟩;{rw[zY];exact ⟨ad.1,ar.1,fun x hx y hy heq=> qP Y (qc hx) (heq▸qc hy)⟩};{exact x6 ad.2 ar.2 rfl hK bc};{have bw:a8≠[]:=(by intro h;rw[h] at hK;simp at hK);rw[qz _ bw];exact aA};{simp only[hh,z7,js,j7] at aQ ⊢;omega};{intro i;rw[qf,qF,qF,ze (ke jc jc Y),ze (ke jc jc Y),aB i,aR i]};{intro c;rw[qf,qF,ze (ke jc jc Y)];have h1:=aC c;have h2:=aS c;have am:(c0::c1::tail).count c+(c0::c1::tail).count (c.1,!c.2)=(if c0=c then 1 else 0)+(if c0=(c.1,!c.2) then 1 else 0)+((c1::tail).count c+(c1::tail).count (c.1,!c.2)):=(by simp only[List.count_cons,beq_iff_eq];omega);have aO:(c=c0\/c=(c0.1,!c0.2))<->(c0=c\/c0=(c.1,!c.2)):=(by constructor;{rintro (rfl|rfl);{exact pK rfl};{right;cases c0;simp}};{rintro (rfl|h);{exact pK rfl};{right;rw[h];cases c;simp}});rw[am];dsimp only[hh];by_cases hc:c=c0\/c=(c0.1,!c0.2);{rw[if_pos hc] at h1;rcases aO.mp hc with h|h <;> (rw[if_pos h];omega)};{rw[if_neg hc] at h1;omega}};{rw[qf];refine k6 ?_ (aT.trans (qv _ (by intro c hc;exact qc (zv c0 (qd hc)))));intro z hz;simp only[hh,qg,qh,pl,kC,p7] at hz;refine jC ⟨c0,by simp,?_⟩;rcases hz with rfl|rfl|rfl|rfl <;> simp[hu,hs,hG,ht]}
 obtain ⟨L,h1,h2,h3,h4,h5,h6,h7,h8⟩:=bp Q D B ∅ (by simp) g H (by simpa using t) (by simp) C I n v w;exact ⟨L,h1,h2,h3,h4,by simpa using h5,h6,h7,h8⟩
lemma xW {e:Type*}[Ft e][De e]{D:e->e->Prop}[Dr D]{d:ℕ}(g:yv D d)(f:Fs e)(x y:e)(i:#(f \ {x,y})<=d/2): ∃ Q:List e,Q.Nodup/\Q≠[]/\Q.head?=some x/\Q.getLast?=some y/\yt D Q/\Q.length<=Fc e/(d-d/2+1)+2/\(∀ z∈Q,z∈f->z=x\/z=y):=by
 by_cases N:x=y;{subst N;refine ⟨[x],zt x,by simp,rfl,rfl,trivial,by simp,?_⟩;intro z T _;exact pK (List.mem_singleton.mp T)}
 {
  let r:=f \ {x,y};let j:={z:e // z∉r};let E:j->j->Prop:=fun u v=>D u.1 v.1;have G:x∉r:=fun h=>(kx h).2 (jF _ _);have H:y∉r:=fun h=>(kx h).2 (je (zH _));have m:yv E (d-d/2):=by
   intro S hS u v hu hv;let l:Fs e:=r∪S.image pe;have I:#l<=d:=(by have O:#l<=#r+#(S.image pe):=kl _ _;have h6:#r<=d/2:=i;rw[qU _ zk] at O;omega);have s:u.1∉l:=(by intro h;rcases k3 h with O|h2;{exact u.2 O};{rcases kz h2 with ⟨w,hw,M⟩;exact hu ((kS M)▸hw)});have t:v.1∉l:=(by intro h;rcases k3 h with O|h2;{exact v.2 O};{rcases kz h2 with ⟨w,hw,M⟩;exact hv ((kS M)▸hw)});have A:=g l I u.1 v.1 s t;have J:∀ z:e,Relation.ReflTransGen (fun a b=>a∉l/\b∉l/\D a b) u.1 z->∀ (T:z∉r),Relation.ReflTransGen (fun a b:j=>a∉S/\b∉S/\E a b) u ⟨z,T⟩:=by
    intro z Y
    induction Y with
    | refl=>intro _;exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih=> intro hc;rcases hstep with ⟨p,C,U⟩;have q:b∉r:=fun h=>p (jW _ h);have V:(⟨b,q⟩:j)∉S:=fun h=> p (jG _ (ki ⟨⟨b,q⟩,h,rfl⟩));have W:(⟨c,hc⟩:j)∉S:=fun h=> C (jG _ (ki ⟨⟨c,hc⟩,h,rfl⟩));exact Relation.ReflTransGen.tail (ih q) ⟨V,W,U⟩
   exact J v.1 A v.2
  obtain ⟨P,o,L,X,R,F⟩:=y5 m (x:=⟨x,G⟩) (y:=⟨y,H⟩) (fun h=>N (p4 pe h));let Q:=P.map pe;have n:Fc j<=Fc e:=(by have:Fc j=#(uF fun z:e=>z∉r):=Fintype.card_subtype _;rw[this];exact qt _);refine ⟨Q,X.map zk,?_,?_,?_,?_,?_,?_⟩;{intro h;rw[List.map_eq_nil_iff] at h;rw[h] at o;simp at o};{dsimp only[Q];rw[List.head?_map,o];rfl};{dsimp only[Q];rw[List.getLast?_map,L];rfl};{rw[x5] at F ⊢;intro k hk;simp only[Q,List.length_map] at hk;simp only[Q,List.getElem_map];exact F k hk};{simp only[Q,List.length_map];exact R.trans (zr (Nat.div_le_div_right n) 2)};{intro z T B;rcases List.mem_map.mp T with ⟨w,_,rfl⟩;by_contra K;push Not at K;exact w.2 (kf ⟨B,by simp[K.1,K.2]⟩)}
 }
lemma xX {b:Type*}[Ft b][De b]{D:b->b->Prop}[Dr D]{h:ℕ}(a:¬ yv D h): ∃ S0 S1 S2:Fs b,#S0<=h/\S1.Nonempty/\S2.Nonempty/\Disjoint S0 S1/\Disjoint S0 S2/\Disjoint S1 S2/\S0∪S1∪S2=univ/\(∀ u∈S1,∀ v∈S2,¬ D u v):=by
 unfold yv at a;push Not at a;obtain ⟨S0,s,x,y,j,k,e⟩:=a
 classical
 let S1:Fs b:=uF fun z=> Relation.ReflTransGen (fun u v=>u∉S0/\v∉S0/\D u v) x z;let S2:Fs b:=(univ\S0)\S1;have l:x∈S1:=jS ⟨pz x,Relation.ReflTransGen.refl⟩;have d:Disjoint S0 S1:=(by rw[zo];intro z f o;have A:=(kh o).2;cases A with | refl=>exact j f | tail _ hstep=>exact hstep.2.1 f);have m:y∈S2:=kf ⟨kf ⟨pz y,k⟩,fun h=>e (kh h).2⟩;refine ⟨S0,S1,S2,s,⟨x,l⟩,⟨y,m⟩,d,?_,qJ,?_,?_⟩;{rw[zo];intro z t w;exact (kx (kx w).1).2 t};{ext z;simp only[S2,ps,pq,pz,p5,p8];tauto};{intro u p v q r;have g:=qK d p;have i:=(kx (kx q).1).2;have n:v∈S1:=jS ⟨pz v,Relation.ReflTransGen.tail (kh p).2 ⟨g,i,r⟩⟩;exact (kx q).2 n}
lemma xY {d:Type*}[Ft d][De d]{e:Sg d}[Dr e.Adj]{w:d->d->Z}(b:∀ p q,w p q<=1)(a:∀ p q,¬ e.Adj p q->w p q=0){u:d}{T:Fs d}(f:e.nb u⊆T): ∑ q,w u q<=(#T:Z):=by
 calc
  ∑ q,w u q=∑ q∈e.nb u,w u q:=by
   symm;refine zT (kW _) fun q _ hq=>a u q (by simpa using hq)
  _<=(#(e.nb u): Z):=(zR fun q _=>b u q).trans (by simp)
  _<=(#T:Z):=j4 (k8 f)
lemma xZ {m:Type*}[Ft m][De m]{i:Sg m}[Dr i.Adj]{w:m->m->Z}{j b d a k L:Z}(n:0< b)(o:0<=d)(l:d<=b*j^2/16000)(e:0<=a)(x:a<=k)(h:0< k)(r:0<=L)(z:L<=b*j^2*k/4000)(g:∀ p q,0<=w p q)(s:∀ p q,i.Adj p q->b<=w p q)(f:∀ p,∑ q,w p q<=(1+d)*a){X Y W:Fs m}(A:Disjoint Y W)(t:(#X:Z)<=k)(y:(#X:Z)*((1-d)*a-L)<=∑ u∈X,∑ v∈W,w u v): (∑ u∈X,(#(i.nb u∩Y): Z))<=j^2*k^2/1600:=by
 have C:b*(∑ u∈X,(#(i.nb u∩Y): Z))<=∑ u∈X,∑ v∈Y,w u v:=by
  rw[jN];refine zR fun u _=>?_
  calc
   b*(#(i.nb u∩Y): Z)=∑ G∈i.nb u∩Y,b:=by rw[jk,kF,pD]
   _<=∑ v∈i.nb u∩Y,w u v:=zR fun v hv=>s u v ((qb i u v).mp (ky hv).1)
   _<=∑ v∈Y,w u v:=qu zI (fun _ _ _=>g _ _)
 have F:(∑ u∈X,∑ v∈Y,w u v)+(∑ u∈X,∑ v∈W,w u v)<=(#X:Z)*((1+d)*a):=by
  rw[<- qY]
  calc
   ∑ u∈X,((∑ v∈Y,w u v)+∑ v∈W,w u v) =∑ u∈X,∑ v∈Y∪W,w u v:=jj rfl fun u _=>(jl A).symm
   _<=∑ u∈X,∑ v:m,w u v:=zR fun u _=>qu (kW _) (fun _ _ _=>g _ _)
   _<=∑ H∈X,((1+d)*a):=zR fun u _=>f u
   _=(#X:Z)*((1+d)*a):=by rw[jk,kF]
 have D:∑ u∈X,∑ v∈Y,w u v<=(#X:Z)*(2*d*a+L):=(by linarith);have E:(#X:Z)*(2*d*a+L)<=b*(j^2*k^2/1600):=by
  have B:2*d*a+L<=b*j^2*k/1600:=(by have:0<=b*j^2/16000:=(by positivity);nlinarith)
  calc
   (#X:Z)*(2*d*a+L)<=k*(b*j^2*k/1600):=mul_le_mul t B (by nlinarith only[o,e,r]) h.le
   _=b*(j^2*k^2/1600):=by ring
 exact zh (C.trans (D.trans E)) n
set_option maxHeartbeats 800000 in
theorem wa {h:ℕ}(y d:Sg (Fin h × Bool))[Dr y.Adj][Dr d.Adj](l:d<=y)(w:(Fin h × Bool)->(Fin h × Bool)->Z){g A B n:Z}(e:0< g)(C:g<=1)(D:0< A)(G:A<=1)(K:0<=B)(o:B<=A*g^2/16000)(j:g*(2*(h:Z))/2<=n)(F:n<=2*(h:Z))(E:∀ p q,0<=w p q)(r:∀ p q,w p q<=1)(H:∀ p q,w p q=w q p)(m:∀ p q,¬ y.Adj p q->w p q=0)(L:∀ p q,d.Adj p q->A<=w p q)(t:∀ p,(1-B)*n<=(∑ q,w p q)/\(∑ q,w p q)<=(1+B)*n)(z:yD d (g*(2*(h:Z))/10))(J:∀ W I:Fs (Fin h × Bool),Disjoint W I->W∪I=univ->(∀ u∈I,∀ v∈I,¬ d.Adj u v)->g/3*(2*(h:Z))^2< ((xe d W:ℕ): Z)/2): yv (xU y) (Nat.floor (A*g^2*(2*(h:Z))/8000)):=by
 by_contra aY;obtain ⟨S0,S1,S2,ak,al,aV,am,an,hl,ao,aE⟩:=xX aY;set k:Z:=2*(h:Z);have hy:Fc (Fin h × Bool)=2*h:=(by simp[pD]);have O:(Fc (Fin h × Bool): Z)=k:=(by rw[hy];push_cast;rfl);have X:0< k:=(by have:0< Fc (Fin h × Bool):=qp ⟨al.choose⟩;rw[hy] at this;have hR:(0:Z)< ((2*h:ℕ): Z):=jo this;push_cast at hR;linarith);have a5:0<=n:=(by nlinarith only[j,e,X]);have ho:B<=1/100:=(by have hc:g^2<=1:=(by nlinarith only[e,C]);nlinarith only[o,D,G,hc]);let M:Fin h × Bool->Fin h × Bool:=fun p=>(p.1,!p.2);have Q:∀ p,M (M p)=p:=fun ⟨i,b⟩=>by cases b <;> rfl
 have h4:zF M:=fun p q hpq=>by
  have:=p4 M hpq;rwa[Q,Q] at this
 have bc:(#S0:Z)<=A*g^2*k/8000:=(j4 ak).trans (kt (by positivity));let hA:=S1.filter fun p=>M p∈S0;let hB:=S2.filter fun p=>M p∈S0;let N:=S1.filter fun p=>M p∈S2;let R:=S2.filter fun p=>M p∈S1;let U:=S1.filter fun p=>M p∈S1;let V:=S2.filter fun p=>M p∈S2;let P:Fs (Fin h × Bool):=S0∪hA∪hB;have hH:(#P:Z)<=A*g^2*k/4000:=(by have br:#hA<=#S0:=(by rw[<- qU hA h4];exact k8 (fun q hq=>by rcases kz hq with ⟨p,hp,rfl⟩;exact (kh hp).2));have bs:#hB<=#S0:=(by rw[<- qU hB h4];exact k8 (fun q hq=>by rcases kz hq with ⟨p,hp,rfl⟩;exact (kh hp).2));have bh:#(hA∪hB)<=#S0:=(by rw[<- qU (hA∪hB) h4];refine k8 fun q hq=>?_;rcases kz hq with ⟨p,hp,rfl⟩;rcases k3 hp with h1|h2;{exact (kh h1).2};{exact (kh h2).2});have bt:#P<=#S0+#(hA∪hB):=(by have bi:P=S0∪(hA∪hB):=union_assoc S0 hA hB;rw[bi];exact kl _ _);have bp:(#P:Z)<=2*(#S0:Z):=(by have:#P<=2*#S0:=(by omega);exact_mod_cast this);linarith);have hm:(#P:Z)<=g*k/4000:=(by have h1:A*g^2<=g:=(by have hc:g^2<=g:=(by nlinarith only[e,C]);nlinarith only[D,G,e,hc]);nlinarith only[hH,h1,X]);have h6:#N=#R:=(by have aZ:N.image M=R:=(by ext q;simp only[N,R,pt,pk];constructor;{rintro ⟨p,⟨hS,b5⟩,rfl⟩;exact ⟨b5,by rwa[Q]⟩};{rintro ⟨b4,b6⟩;exact ⟨M q,⟨b6,by rwa[Q]⟩,Q q⟩});rw[<- aZ,qU _ h4]);have h7:∀ u v:Fin h × Bool,y.Adj u v->M u∈S1->v∈S2->False:=(by intro u v hG hS b7;have bj:u.1≠v.1:=(by intro h1;have aw:u=v\/v=M u:=(by rcases u with ⟨iu,bu⟩;rcases v with ⟨iv,bv⟩;dsimp at h1;subst h1;cases bu <;> cases bv <;> simp[M]);rcases aw with rfl|rfl;{exact y.loopless.irrefl u hG};{exact qP hl hS b7});exact aE (M u) hS v b7 ⟨bj,by simpa[M] using hG⟩);have hd:∀ u∈R,∀ v∈R,¬ y.Adj u v:=fun u hu v hv hG=> h7 u v hG (kh hu).2 (kh hv).1;have he:∀ u∈R,∀ v∈U,¬ y.Adj u v:=fun u hu v hv hG=> h7 v u hG.symm (kh hv).2 (kh hu).1;have hf:∀ u∈R,∀ v∈V,¬ y.Adj u v:=fun u hu v hv hG=> h7 u v hG (kh hu).2 (kh hv).1;have T:∀ u∈U,∀ v∈V,¬ y.Adj u v:=fun u hu v hv hG=> h7 u v hG (kh hu).2 (kh hv).1;have Y:∀ p:Fin h × Bool,p∈P\/p∈N\/p∈R\/p∈U\/p∈V:=(by intro p;have hp:p∈S0\/p∈S1\/p∈S2:=(by have:=ao.symm▸pz p;simp only[ps] at this;tauto);have b0:M p∈S0\/M p∈S1\/M p∈S2:=(by have:=ao.symm▸pz (M p);simp only[ps] at this;tauto);rcases hp with h0|h1|h2;{exact pK (jW _ (jW _ h0))};{rcases b0 with hK|hS|aW;{exact pK (jW _ (jG _ (jS ⟨h1,hK⟩)))};{exact pL (pL (pL (pK (jS ⟨h1,hS⟩))))};{exact pL (pK (jS ⟨h1,aW⟩))}};{rcases b0 with hK|hS|aW;{exact pK (jG _ (jS ⟨h2,hK⟩))};{exact pL (pL (pK (jS ⟨h2,hS⟩)))};{exact pL (pL (pL (pL (jS ⟨h2,aW⟩))))}});have hL:Disjoint U P:=(by rw[zo];intro p ap hT;simp only[P,hA,hB,ps,pk] at hT;rcases hT with (h0|⟨_,hK⟩)|⟨h2,_⟩;{exact qP am h0 (kh ap).1};{exact qP am hK (kh ap).2};{exact qP hl (kh ap).1 h2});have hM:Disjoint P V:=(by rw[zf];intro p aq hT;simp only[P,hA,hB,ps,pk] at hT;rcases hT with (h0|⟨h1,_⟩)|⟨_,hK⟩;{exact qP an h0 (kh aq).1};{exact qP hl h1 (kh aq).1};{exact qP an hK (kh aq).2});have aa:N.Nonempty:=by
  by_contra h9;rw[qI] at h9;have hr:R=∅:=card_eq_zero.mp (h6.symm.trans (card_eq_zero.mpr h9));have ab:U.Nonempty:=by
   by_contra a1;rw[qI] at a1;obtain ⟨p,hS⟩:=al;have hg:y.nb (M p)⊆P:=fun q hq=>by
    have h5:y.Adj (M p) q:=(qb y _ _).mp hq;rcases Y q with h|h|h|h|h;{exact h};{rw[h9] at h;exact (kC _ h).elim};{rw[hr] at h;exact (kC _ h).elim};{rw[a1] at h;exact (kC _ h).elim};{exact (h7 (M p) q h5 (by rwa[Q]) (kh h).1).elim}
   have h8:=xY r m hg;have ac:=(t (M p)).1;nlinarith only[h8,ac,hm,ho,j,e,X]
  have ad:V.Nonempty:=by
   by_contra a2;rw[qI] at a2;obtain ⟨q,b4⟩:=aV;have hg:y.nb q⊆P:=fun u hu=>by
    have h5:y.Adj q u:=(qb y _ _).mp hu;rcases Y u with h|h|h|h|h;{exact h};{rw[h9] at h;exact (kC _ h).elim};{rw[hr] at h;exact (kC _ h).elim};{exact (h7 u q h5.symm (kh h).2 b4).elim};{rw[a2] at h;exact (kC _ h).elim}
   have h8:=xY r m hg;have ac:=(t q).1;nlinarith only[h8,ac,hm,ho,j,e,X]
  have a6:Disjoint U V:=ke (kn _ _) (kn _ _) hl;have aQ:U∪P∪V=univ:=(by ext p;simp only[ps,pz,p8];rcases Y p with h|h|h|h|h;{exact pK (pL h)};{rw[h9] at h;exact (kC _ h).elim};{rw[hr] at h;exact (kC _ h).elim};{exact pK (pK h)};{exact pL h});refine z U P V ab ad hL a6 hM aQ (by nlinarith only[hm,e,X]) ?_ ?_;{intro a ha;have ae:d.nb a∩V=∅:=(by rw[qD];intro b hb;exact T a ha b (ky hb).2 (l ((qb d a b).mp (ky hb).1)));rw[ae,ph,kb];positivity};{intro b hb;have ae:d.nb b∩U=∅:=(by rw[qD];intro a ha;exact T a (ky ha).2 b hb (l ((qb d b a).mp (ky ha).1).symm));rw[ae,ph,kb];positivity}
 have af:R.Nonempty:=kU (h6▸aa.card_pos);have hN:(#R:Z)*((1-B)*n-(#P:Z))<=∑ u∈R,∑ v∈N,w u v:=by
  calc
   (#R:Z)*((1-B)*n-(#P:Z)) =∑ _u∈R,((1-B)*n-(#P:Z)):=by rw[jk,kF]
   _<=∑ u∈R,∑ v∈N,w u v:=by
     refine zR fun u hu=>?_
     have a3:=(t u).1
     have bd:∑ v:Fin h × Bool,w u v<=(∑ v∈N,w u v)+(∑ v∈P,w u v):=by
      have hO:uF (fun v=>y.Adj u v)⊆N∪P:=by
       intro v hv
       have h5:y.Adj u v:=(kh hv).2
       rcases Y v with h|h|h|h|h
       {exact jG _ h}
       {exact jW _ h}
       {exact (hd u hu v h h5).elim}
       {exact (he u hu v h h5).elim}
       {exact (hf u hu v h h5).elim}
      have h1:∑ v:Fin h × Bool,w u v=∑ v∈uF (fun v=>y.Adj u v),w u v:=by
       symm;refine zT (kW _) fun v _ hv=>m u v (by simpa using hv)
      rw[h1]
      exact (qu hO (fun _ _ _=>E _ _)).trans (by linarith [za (s₁:=N) (s₂:=P) (f:=fun v=>w u v),zS (s:=N∩P) (fun v _=>E u v)])
     have be:∑ v∈P,w u v<=(#P:Z):=(zR fun v _=>r u v).trans (by simp)
     linarith
 have hh:Disjoint N R:=ke (kn _ _) (kn _ _) hl;have hC:Disjoint N U:=(by rw[zo];intro p h1 h2;exact qP hl (kh h2).2 (kh h1).2);have hD:Disjoint N V:=ke (kn _ _) (kn _ _) hl;have hi:Disjoint U V:=ke (kn _ _) (kn _ _) hl;have hj:Disjoint R U:=ke (kn _ _) (kn _ _) hl.symm;have hk:Disjoint R V:=(by rw[zo];intro p h1 h2;exact qP hl (kh h1).2 (kh h2).2);let h3:=N∪U∪V;have hs:Disjoint h3 R:=qT ⟨qT ⟨hh,hj.symm⟩,hk.symm⟩;have hn:(∑ u∈N,(#(d.nb u∩h3): Z))<=g^2*k^2/1600:=(by refine xZ D K o a5 F X (j3 _) hH E L (fun p=>(t p).2) hs (O▸j4 (qt N)) ?_;have hW:∑ u∈N,∑ v∈R,w u v=∑ v∈R,∑ u∈N,w v u:=(by rw[jy];exact jj rfl fun v _=>jj rfl fun u _=>H u v);rw[hW,show (#N:Z)=(#R:Z) by exact_mod_cast h6];exact hN);have aX:g*k/3< (#R:Z):=by
  obtain ⟨u,hu⟩:=af;have hg:y.nb u⊆N∪P:=fun v hv=>by
   have h5:y.Adj u v:=(qb y _ _).mp hv;rcases Y v with h|h|h|h|h;{exact jG _ h};{exact jW _ h};{exact (hd u hu v h h5).elim};{exact (he u hu v h h5).elim};{exact (hf u hu v h h5).elim}
  have h8:∑ v,w u v<=(#N:Z)+(#P:Z):=(xY r m hg).trans (by exact_mod_cast kl N P);have ac:=(t u).1;have aR:(#N:Z)=(#R:Z):=(by exact_mod_cast h6);nlinarith only[h8,ac,aR,ho,hm,j,e,X]
 by_cases hI:g*k/4< (#U:Z)\/g*k/4< (#V:Z)
 {
  set ρ:Z:=g^2/1600;have b1:0 < ρ:=(by positivity);have hP:Real.sqrt ρ=g/40:=(by have:ρ=(g/40)^2:=(by dsimp only[ρ];ring);rw[this,ku (by linarith)]);have ht:2*Real.sqrt ρ*k=g*k/20:=(by rw[hP];ring);have hJ:(#P:Z)<=Real.sqrt ρ*k:=(by rw[hP];nlinarith only[hm,e,X]);have ag:Disjoint R P:=(by rw[zo];intro p au hT;simp only[P,hA,hB,ps,pk] at hT;rcases hT with (h0|⟨h1,_⟩)|⟨_,hK⟩;{exact qP an h0 (kh au).1};{exact qP hl h1 (kh au).1};{exact qP am hK (kh au).2});have hE:∀ (W2:Fs (Fin h × Bool)),W2⊆h3->Disjoint W2 R->Disjoint W2 P->Disjoint W2 N->(∀ w∈W2,∀ x,d.Adj w x->x∈W2\/x∈P\/x∈N)->g*k/4< (#W2:Z)->False:=by
   intro W2 b8 aF aG aH aI b9;have ah:(∑ x∈W2,(#(d.nb x∩N): Z))<=ρ*k^2:=by
    have hW:(∑ x∈W2,(#(d.nb x∩N): Z))=∑ u∈N,(#(d.nb u∩W2): Z):=(by have b2:∑ x∈W2,#(d.nb x∩N)=∑ u∈N,#(d.nb u∩W2):=(by exact xg d W2 N);exact_mod_cast b2);rw[hW]
    calc
     ∑ u∈N,(#(d.nb u∩W2): Z) <=∑ u∈N,(#(d.nb u∩h3): Z):=zR fun u _=>j4 (k8 (qV b8))
     _<=g^2*k^2/1600:=hn
     _=ρ*k^2:=by dsimp only[ρ];ring
   have hF:=xd b1 P N R W2 aF.symm ag hh.symm aG aH (O.symm▸hJ) aI (O.symm▸ah) (by rw[O,ht];linarith) (by rw[O,ht];linarith);rw[O,ht] at hF;exact hF (z.mono (by linarith))
  rcases hI with aJ|aK;{refine hE U (subset_union_right.trans jd) hj.symm hL hC.symm ?_ aJ;intro w hw x av;rcases Y x with h|h|h|h|h;{exact pL (pK h)};{exact pL (pL h)};{exact (he x h w hw (l av.symm)).elim};{exact pK h};{exact (T w hw x h (l av)).elim}};{refine hE V zJ hk.symm hM.symm hD.symm ?_ aK;intro w hw x av;rcases Y x with h|h|h|h|h;{exact pL (pK h)};{exact pL (pL h)};{exact (hf x h w hw (l av.symm)).elim};{exact (T x h w hw (l av.symm)).elim};{exact pK h}}
 }
 {
  push Not at hI;rcases hI with ⟨aL,aM⟩;let W:Fs (Fin h × Bool):=univ\R;have az:Disjoint W R:=qN;have aA:W∪R=univ:=zj (kW _);have hQ:∀ u∈R,∀ v∈R,¬ d.Adj u v:=fun u hu v hv h5=> hd u hu v hv (l h5);have b3:=J W R az aA hQ;have aB:W⊆P∪N∪U∪V:=(by intro p hp;have aS:p∉R:=(kx hp).2;rcases Y p with h|h|h|h|h;{exact jW _ (jW _ (jW _ h))};{exact jW _ (jW _ (jG _ h))};{exact (aS h).elim};{exact jW _ (jG _ h)};{exact jG _ h});have a7:((xe d W:ℕ): Z)<=3*(#P:Z)*k+(#U:Z)^2+(#V:Z)^2+2*(∑ u∈N,(#(d.nb u∩h3): Z)):=by
   have h8:xe d W<=(∑ u∈P,#(d.nb u∩W))+(∑ u∈N,#(d.nb u∩W))+(∑ u∈U,#(d.nb u∩W))+(∑ u∈V,#(d.nb u∩W)):=by
    unfold xe
    calc
     ∑ u∈W,#(d.nb u∩W) <=∑ u∈P∪N∪U∪V,#(d.nb u∩W):=q7 aB
     _<=(∑ u∈P∪N∪U,#(d.nb u∩W))+∑ u∈V,#(d.nb u∩W):=by have:=za (s₁:=P∪N∪U) (s₂:=V) (f:=fun u=>#(d.nb u∩W));omega
     _<=(∑ u∈P∪N,#(d.nb u∩W))+(∑ u∈U,#(d.nb u∩W))+∑ u∈V,#(d.nb u∩W):=by have:=za (s₁:=P∪N) (s₂:=U) (f:=fun u=>#(d.nb u∩W));omega
     _<=(∑ u∈P,#(d.nb u∩W))+(∑ u∈N,#(d.nb u∩W))+(∑ u∈U,#(d.nb u∩W))+∑ u∈V,#(d.nb u∩W):=by have:=za (s₁:=P) (s₂:=N) (f:=fun u=>#(d.nb u∩W));omega
   have bk:(∑ u∈P,(#(d.nb u∩W): Z))<=(#P:Z)*k:=by
    calc
     ∑ u∈P,(#(d.nb u∩W): Z) <=∑ _u∈P,k:=zR fun u _=>by
         rw[<- O];exact j4 (qt _)
     _=(#P:Z)*k:=by rw[jk,kF]
   have bl:(∑ u∈N,(#(d.nb u∩W): Z))<=(∑ u∈N,(#(d.nb u∩h3): Z))+(#P:Z)*k:=by
    have hX:∀ u∈N,#(d.nb u∩W)<=#(d.nb u∩h3)+#(d.nb u∩P):=(by intro u _;have hO:d.nb u∩W⊆(d.nb u∩h3)∪(d.nb u∩P):=(by intro x hx;rcases ky hx with ⟨hU,a0⟩;rcases Y x with h|h|h|h|h;{exact jG _ (kg ⟨hU,h⟩)};{exact jW _ (kg ⟨hU,jW _ (jW _ h)⟩)};{exact ((kx a0).2 h).elim};{exact jW _ (kg ⟨hU,jW _ (jG _ h)⟩)};{exact jW _ (kg ⟨hU,jG _ h⟩)});exact (k8 hO).trans (kl _ _));have ai:∑ u∈N,#(d.nb u∩P)<=#P*Fc (Fin h × Bool):=by
     rw[show ∑ u∈N,#(d.nb u∩P)=xf d N P from rfl,xg];unfold xf
     calc
      ∑ x∈P,#(d.nb x∩N)<=∑ _x∈P,Fc (Fin h × Bool):=zR fun _ _=>qt _
      _=#P*Fc (Fin h × Bool):=by rw[jk,pb]
    have a3:∑ u∈N,#(d.nb u∩W)<=(∑ u∈N,#(d.nb u∩h3))+#P*Fc (Fin h × Bool):=(zR hX).trans (by rw[qY];exact zy ai _);have aT:(∑ u∈N,(#(d.nb u∩W): Z))<=(∑ u∈N,(#(d.nb u∩h3): Z))+(#P:Z)*k:=(by rw[<- O];exact_mod_cast a3);exact aT
   have aN:∀ (S:Fs (Fin h × Bool)),(∀ u∈S,∀ x,d.Adj u x->x∈W->x∈S\/x∈N\/x∈P)->(∑ u∈S,(#(d.nb u∩W): Z))<=(#S:Z)^2+(∑ u∈N,(#(d.nb u∩S): Z))+(∑ x∈P,(#(d.nb x∩S): Z)):=by
    intro S bb;have hX:∀ u∈S,#(d.nb u∩W)<=#S+#(d.nb u∩N)+#(d.nb u∩P):=fun u hu=>by
     have hO:d.nb u∩W⊆S∪(d.nb u∩N)∪(d.nb u∩P):=fun x hx=>by
      rcases ky hx with ⟨hU,a0⟩;rcases bb u hu x ((qb d u x).mp hU) a0 with h|h|h;{exact jW _ (jW _ h)};{exact jW _ (jG _ (kg ⟨hU,h⟩))};{exact jG _ (kg ⟨hU,h⟩)}
     exact (k8 hO).trans ((kl _ _).trans (zr (kl _ _) _))
    have a3:∑ u∈S,#(d.nb u∩W)<=#S^2+(∑ u∈N,#(d.nb u∩S))+(∑ x∈P,#(d.nb x∩S)):=by
     calc
      ∑ u∈S,#(d.nb u∩W) <=∑ u∈S,(#S+#(d.nb u∩N)+#(d.nb u∩P)):=zR hX
      _=#S^2+xf d S N+xf d S P:=by simp only[qY,jk,pb,sq];rfl
      _=#S^2+xf d N S+xf d P S:=by rw[xg d S N,xg d S P]
    exact_mod_cast a3
   have bm:=aN U fun u hu x h5 a0=>by
    rcases Y x with h|h|h|h|h;{exact pL (pL h)};{exact pL (pK h)};{exact ((kx a0).2 h).elim};{exact pK h};{exact (T u hu x h (l h5)).elim}
   have bn:=aN V fun u hu x h5 a0=>by
    rcases Y x with h|h|h|h|h;{exact pL (pL h)};{exact pL (pK h)};{exact ((kx a0).2 h).elim};{exact (T x h u hu (l h5.symm)).elim};{exact pK h}
   have a8:(∑ u∈N,(#(d.nb u∩U): Z))+(∑ u∈N,(#(d.nb u∩V): Z))<=∑ u∈N,(#(d.nb u∩h3): Z):=(by rw[<- qY];refine zR fun u _=>?_;have h1:#(d.nb u∩U)+#(d.nb u∩V)<=#(d.nb u∩h3):=(by rw[<- ze (ke zI zI hi),<- qO];exact k8 (qV (k6 (subset_union_right.trans jd) zJ)));exact_mod_cast h1);have hY:(∑ x∈P,(#(d.nb x∩U): Z))+(∑ x∈P,(#(d.nb x∩V): Z))<=(#P:Z)*k:=by
    rw[<- qY]
    calc
     ∑ x∈P,((#(d.nb x∩U): Z)+(#(d.nb x∩V): Z)) <=∑ _x∈P,k:=by
        refine zR fun x _=>?_
        have h1:#(d.nb x∩U)+#(d.nb x∩V)<=Fc (Fin h × Bool):=by
         rw[<- ze (ke zI zI hi)]
         exact qt _
        rw[<- O];exact_mod_cast h1
     _=(#P:Z)*k:=by rw[jk,kF]
   have aU:((xe d W:ℕ): Z)<=(∑ u∈P,(#(d.nb u∩W): Z))+(∑ u∈N,(#(d.nb u∩W): Z))+(∑ u∈U,(#(d.nb u∩W): Z))+(∑ u∈V,(#(d.nb u∩W): Z)):=(by exact_mod_cast h8);linarith
  have hZ:3*(#P:Z)*k<=g*k^2/1000:=(by nlinarith only[hm,X,e]);have aC:(#U:Z)^2<=g*k^2/16:=(by have h0:(0:Z)<=(#U:Z):=j3 _;have hc:g^2<=g:=(by nlinarith only[e,C]);nlinarith only[aL,h0,hc,X]);have aD:(#V:Z)^2<=g*k^2/16:=(by have h0:(0:Z)<=(#V:Z):=j3 _;have hc:g^2<=g:=(by nlinarith only[e,C]);nlinarith only[aM,h0,hc,X]);have a9:2*(∑ u∈N,(#(d.nb u∩h3): Z))<=g*k^2/800:=(by have hc:g^2<=g:=(by nlinarith only[e,C]);nlinarith only[hn,hc,X]);linarith
 }
set_option maxHeartbeats 800000 in
theorem wb {h:ℕ}(t G:Sg (Fin h × Bool))[Dr t.Adj][Dr G.Adj](D:G<=t)(a:∀ p q,t.Adj p q->p.2≠q.2)(w:(Fin h × Bool)->(Fin h × Bool)->Z){g l o d:Z}(m:0< g)(H:g<=1)(x:0< l)(E:l<=1)(I:0<=o)(e:o<=l*g^2/16000)(n:g*(2*(h:Z))/2<=d)(B:d<=2*(h:Z))(y:∀ p q,0<=w p q)(A:∀ p q,w p q<=1)(F:∀ p q,w p q=w q p)(r:∀ p q,¬ t.Adj p q->w p q=0)(J:∀ p q,G.Adj p q->l<=w p q)(z:∀ p,(1-o)*d<=(∑ q,w p q)/\(∑ q,w p q)<=(1+o)*d)(C:yD G (g*(2*(h:Z))/10)): yv (fun i j:Fin h=>i≠j/\t.Adj (i,true) (j,false)) (Nat.floor (l*g^2*(2*(h:Z))/8000))/\yv (fun i j:Fin h=>i≠j/\t.Adj (i,false) (j,true)) (Nat.floor (l*g^2*(2*(h:Z))/8000)):=by
 have ht:∀ b:Bool,yv (fun i j:Fin h=>i≠j/\t.Adj (i,!b) (j,b)) (Nat.floor (l*g^2*(2*(h:Z))/8000)):=by
  intro b;by_contra hW;obtain ⟨Q,T1,O,a3,hE,hS,a4,hM,hm,h5,hI⟩:=xX hW;set k:Z:=2*(h:Z);have h6:Fc (Fin h × Bool)=2*h:=(by simp[pD]);have M:(Fc (Fin h × Bool): Z)=k:=(by rw[h6];push_cast;rfl);have V:0< k:=(by have:0< h:=(by obtain ⟨i⟩:=hE;exact z5 (by intro h0;subst h0;exact i.elim0));positivity);have hg:(#Q:Z)<=l*g^2*k/8000:=(j4 a3).trans (kt (by positivity));have hn:0<=d:=(by nlinarith only[n,m,V]);have ho:o<=1/100:=(by have he:g^2<=1:=(by nlinarith only[m,H]);nlinarith only[e,x,E,he]);have hh:(#Q:Z)<=g*k/8000:=(by have h1:l*g^2<=g:=(by have he:g^2<=g:=(by nlinarith only[m,H]);nlinarith only[x,E,m,he]);nlinarith only[hg,h1,V]);let P:Fs (Fin h)->Bool->Fs (Fin h × Bool):=fun S s=>S.image fun i=>(i,s);have N:∀ S s,#(P S s)=#S:=fun S s=> qU S (fun _ _ h=>p4 Prod.fst h);have X:∀ i∈T1,∀ j∈O,¬ t.Adj (i,!b) (j,b):=(by intro i hi j hj R;have h3:i≠j:=fun hc=>qP hm hi (hc▸hj);exact hI i hi j hj ⟨h3,R⟩);have hN:(#O:Z)*((1-o)*d-(#Q:Z))<=∑ j∈O,∑ i∈O,w (j,b) (i,!b):=by
   calc
    (#O:Z)*((1-o)*d-(#Q:Z)) =∑ _j∈O,((1-o)*d-(#Q:Z)):=by rw[jk,kF]
    _<=∑ j∈O,∑ i∈O,w (j,b) (i,!b):=by
     refine zR fun j hj=>?_
     have ae:=(z (j,b)).1
     have hw:uF (fun q=>t.Adj (j,b) q)⊆P O (!b)∪P Q (!b):=by
      intro ⟨i,s⟩ hq
      have R:t.Adj (j,b) (i,s):=(kh hq).2
      have hs:s=!b:=by have h3:=a _ _ R;cases b <;> cases s <;> simp at h3 ⊢
      subst hs
      have hi:i∈Q\/i∈T1\/i∈O:=by have:=h5.symm▸pz i;simp only[ps] at this;tauto
      rcases hi with h0|h1|h2
      {exact jG _ (ki ⟨i,h0,rfl⟩)}
      {exact (X i h1 j hj R.symm).elim}
      {exact jW _ (ki ⟨i,h2,rfl⟩)}
     have hx:∑ q:Fin h × Bool,w (j,b) q=∑ q∈uF (fun q=>t.Adj (j,b) q),w (j,b) q:=by
      symm;refine zT (kW _) fun q _ hq=>r _ _ (by simpa using hq)
     have h7:∑ q:Fin h × Bool,w (j,b) q<=(∑ q∈P O (!b),w (j,b) q)+∑ q∈P Q (!b),w (j,b) q:=by
      rw[hx]
      refine (qu hw (fun _ _ _=>y _ _)).trans ?_
      linarith [za (s₁:=P O (!b)) (s₂:=P Q (!b)) (f:=fun q=>w (j,b) q),zS (s:=P O (!b)∩P Q (!b)) (fun q _=>y (j,b) q)]
     have hX:∑ q∈P O (!b),w (j,b) q=∑ i∈O,w (j,b) (i,!b):=jm (fun _ _ _ _ h=>p4 Prod.fst h)
     have hY:∑ q∈P Q (!b),w (j,b) q<=(#Q:Z):=by
      calc
       ∑ q∈P Q (!b),w (j,b) q<=∑ _q∈P Q (!b),(1:Z):=zR fun q _=>A _ _
       _=(#Q:Z):=by simp[N]
     linarith
  have hy:(∑ u∈P O (!b),(#(G.nb u∩P T1 b): Z))<=g^2*k^2/1600:=by
   have hz:Disjoint (P T1 b) (P O b):=(by rw[zo];intro p h1 h2;rcases kz h1 with ⟨i1,hJ,rfl⟩;rcases kz h2 with ⟨i2,hi2,hc⟩;exact qP hm hJ ((kT hc).1.symm▸hi2));have hP:∑ u∈P O (!b),∑ v∈P O b,w u v=∑ j∈O,∑ i∈O,w (j,b) (i,!b):=by
    rw[jm (fun _ _ _ _ h=>p4 Prod.fst h)]
    trans (∑ i∈O,∑ j∈O,w (i,!b) (j,b));{exact jj rfl fun i _=>jm (fun _ _ _ _ h=>p4 Prod.fst h)};{rw[jy];exact jj rfl fun j _=>jj rfl fun i _=>F _ _}
   refine xZ (L:=(#Q:Z)) x I e hn B V (j3 _) (by linarith [hg,show (0:Z)<=l*g^2*k/8000 by positivity]) y J (fun p=>(z p).2) hz (M▸j4 (qt _)) ?_;rw[N,hP];exact hN
  have hl:∀ (T:Fs (Fin h)) (u:Fin h × Bool) (s:Bool),t.nb u⊆P T s∪P Q s->g*k/3< (#T:Z):=fun T u s hw=>by
   have h7:∑ q,w u q<=(#T:Z)+(#Q:Z):=(by refine (xY A r hw).trans ?_;have hA:=kl (P T s) (P Q s);rw[N,N] at hA;exact_mod_cast hA);have a8:=(z u).1;nlinarith only[h7,a8,ho,hh,n,m,V]
  have hZ:g*k/3< (#O:Z):=(by obtain ⟨j,hj⟩:=hS;refine hl O (j,b) (!b) fun ⟨i,s⟩ hq=>?_;have R:t.Adj (j,b) (i,s):=(qb t _ _).mp hq;have hs:s=!b:=(by have h3:=a _ _ R;cases b <;> cases s <;> simp at h3 ⊢);subst hs;have hi:i∈Q\/i∈T1\/i∈O:=(by have:=h5.symm▸pz i;simp only[ps] at this;tauto);rcases hi with h0|h1|h2;{exact jG _ (ki ⟨i,h0,rfl⟩)};{exact (X i h1 j hj R.symm).elim};{exact jW _ (ki ⟨i,h2,rfl⟩)});have a0:g*k/3< (#T1:Z):=(by obtain ⟨i,hi⟩:=hE;refine hl T1 (i,!b) b fun ⟨j,s⟩ hq=>?_;have R:t.Adj (i,!b) (j,s):=(qb t _ _).mp hq;have hs:s=b:=(by have h3:=a _ _ R;cases b <;> cases s <;> simp at h3 ⊢);subst hs;have hj:j∈Q\/j∈T1\/j∈O:=(by have:=h5.symm▸pz j;simp only[ps] at this;tauto);rcases hj with h0|h1|h2;{exact jG _ (ki ⟨j,h0,rfl⟩)};{exact jW _ (ki ⟨j,h1,rfl⟩)};{exact (X i hi j h2 R).elim});set ρ:Z:=g^2/1600;have a1:0 < ρ:=(by positivity);have h8:Real.sqrt ρ=g/40:=(by have:ρ=(g/40)^2:=(by dsimp only[ρ];ring);rw[this,ku (by linarith)]);have W:2*Real.sqrt ρ*k=g*k/20:=(by rw[h8];ring);let L1:=P Q b∪P Q (!b);let L2:=P T1 b;let W1:=P T1 (!b);let W2:=P O b∪P O (!b);have K:∀ S1 S2 s1 s2,(Disjoint S1 S2\/s1≠s2)->Disjoint (P S1 s1) (P S2 s2):=(by intro S1 S2 s1 s2 h;rw[zo];intro p h1 h2;rcases kz h1 with ⟨i1,hJ,rfl⟩;rcases kz h2 with ⟨i2,hi2,hc⟩;have hf:i2=i1:=p4 Prod.fst hc;have hs:s2=s1:=p4 Prod.snd hc;rcases h with hd|h3;{rw[<- hf] at hJ;exact qP hd hJ hi2};{exact h3 hs.symm});have U:b≠!b:=(by cases b <;> decide);have hp:(#L1:Z)<=Real.sqrt ρ*k:=(by have hA:#L1<=#Q+#Q:=(by have:=kl (P Q b) (P Q (!b));rwa[N,N] at this);have hL:(#L1:Z)<=2*(#Q:Z):=(by have:#L1<=2*#Q:=(by omega);exact_mod_cast this);rw[h8];nlinarith only[hL,hh,m,V]);have hG:∀ u∈W2,∀ v,G.Adj u v->v∈W2\/v∈L1\/v∈L2:=(by intro u hu v a5;rcases v with ⟨j,s⟩;have hj:j∈Q\/j∈T1\/j∈O:=(by have:=h5.symm▸pz j;simp only[ps] at this;tauto);rcases hj with h0|h1|h2;{refine pL (pK ?_);by_cases h9:s=b;{subst h9;exact jW _ (ki ⟨j,h0,rfl⟩)};{have ha:s=!b:=(by revert h9;cases b <;> cases s <;> decide);subst ha;exact jG _ (ki ⟨j,h0,rfl⟩)}};{by_cases h9:s=b;{subst h9;exact pL (pL (ki ⟨j,h1,rfl⟩))};{have ha:s=!b:=(by revert h9;cases b <;> cases s <;> decide);subst ha;exfalso;rcases k3 hu with ac|ad;{rcases kz ac with ⟨i,hi2,rfl⟩;exact X j h1 i hi2 (D a5.symm)};{rcases kz ad with ⟨i,_,rfl⟩;exact a (i,!b) (j,!b) (D a5) rfl}}};{refine pK ?_;by_cases h9:s=b;{subst h9;exact jW _ (ki ⟨j,h2,rfl⟩)};{have ha:s=!b:=(by revert h9;cases b <;> cases s <;> decide);subst ha;exact jG _ (ki ⟨j,h2,rfl⟩)}});have hb:(∑ u∈W2,(#(G.nb u∩L2): Z))<=ρ*k^2:=(by have hH:Disjoint (P O b) (P O (!b)):=K O O b (!b) (pL U);rw[jl hH];have hR:∑ u∈P O b,(#(G.nb u∩L2): Z)=0:=(by refine Finset.sum_eq_zero fun u hu=>?_;have a2:G.nb u∩L2=∅:=(by rw[qD];intro v hv;rcases kz hu with ⟨i,_,rfl⟩;rcases kz (ky hv).2 with ⟨j,_,rfl⟩;exact a (i,b) (j,b) (D ((qb G _ _).mp (ky hv).1)) rfl);simp[a2]);rw[hR,zero_add];have hc:g^2*k^2/1600=ρ*k^2:=(by dsimp only[ρ];ring);rw[<- hc];dsimp only[L2];exact hy);have hC:2*Real.sqrt ρ*k< (#W1:Z):=(by rw[W,N];linarith);have hD:2*Real.sqrt ρ*k< (#W2:Z):=(by rw[W];have hA:#O<=#W2:=(N O b).symm▸k8 jd;have hL:(#O:Z)<=(#W2:Z):=(by exact_mod_cast hA);linarith);have Y:=xd a1 L1 L2 W1 W2 (qM ⟨K T1 O (!b) b (pL U.symm),K T1 O (!b) (!b) (pK hm)⟩) (qM ⟨K T1 Q (!b) b (pL U.symm),K T1 Q (!b) (!b) (pK a4.symm)⟩) (K T1 T1 (!b) b (pL U.symm)) (qT ⟨qM ⟨K O Q b b (pK hM.symm),K O Q b (!b) (pL U)⟩,qM ⟨K O Q (!b) b (pL U.symm),K O Q (!b) (!b) (pK hM.symm)⟩⟩) (qT ⟨K O T1 b b (pK hm.symm),K O T1 (!b) b (pL U.symm)⟩) (M.symm▸hp) hG (M.symm▸hb) (M.symm▸hC) (M.symm▸hD);rw[M,W] at Y;exact Y (C.mono (by linarith))
 exact ⟨ht false,ht true⟩
lemma wc {m g:Type*}[Ft m][De m][Ft g][De g]{H:Sg m}[Dr H.Adj]{H':Sg g}[Dr H'.Adj](e:g->m)(f:zF e)(i:∀ x y,H'.Adj x y<->H.Adj (e x) (e y)){l d:Z}(j:yD H l)(k:(#(univ\univ.image e): Z)<=d): yD H' (l-d):=by
 intro A U B N O h0 h1 h2 P T Q R;let D:=univ\univ.image e;let L:=A.image e;let M:=B.image e;let s:=U.image e∪D;have t:L.Nonempty:=N.image e;have v:M.Nonempty:=O.image e;have n:∀ X Y:Fs g,Disjoint X Y->Disjoint (X.image e) (Y.image e):=(by intro X Y h3;rw[zo];intro z I J;rcases kz I with ⟨x,S,rfl⟩;rcases kz J with ⟨y,hy,G⟩;exact qP h3 S ((f G).symm▸hy));have p:∀ X:Fs g,Disjoint (X.image e) D:=(by intro X;rw[zo];intro z I J;rcases kz I with ⟨x,_,rfl⟩;exact (kx J).2 (ki ⟨x,pz x,rfl⟩));have w:Disjoint L s:=qM ⟨n A U h0,p A⟩;have C:Disjoint L M:=n A B h1;have E:Disjoint s M:=qT ⟨n U B h2,(p B).symm⟩;have F:L∪s∪M=univ:=(by ext z;simp only[L,M,s,D,ps,pt,pq,pz,p5,p8];by_cases hz:∃ x:g,e x=z;{rcases hz with ⟨x,rfl⟩;have S:=P.symm▸pz x;simp only[ps] at S;rcases S with (h|h)|h;{exact pK (pK ⟨x,h,rfl⟩)};{exact pK (pL (pK ⟨x,h,rfl⟩))};{exact pL ⟨x,h,rfl⟩}};{exact pK (pL (pL hz))});have q:(#s:Z)<=l:=by
  have V:#s<=#U+#D:=by
   calc
    #s<=#(U.image e)+#D:=kl _ _
    _=#U+#D:=by rw[qU _ f]
  have h7:(#s:Z)<=(#U:Z)+(#D:Z):=(by exact_mod_cast V);linarith
 have o:∀ (X:Fs g) (u:g),#(H.nb (e u)∩X.image e)=#(H'.nb u∩X):=(by intro X u;have G:(H'.nb u∩X).image e=H.nb (e u)∩X.image e:=(by ext z;simp only[pt,pr,qb];constructor;{rintro ⟨x,⟨r,K⟩,rfl⟩;exact ⟨(i u x).mp r,x,K,rfl⟩};{rintro ⟨r,x,K,rfl⟩;exact ⟨x,⟨(i u x).mpr r,K⟩,rfl⟩});rw[<- G,qU _ f]);have W:(0:Z)<=d:=(j3 _).trans k;refine j L s M t v w C E F q ?_ ?_;{intro a ha;rcases kz ha with ⟨x,h4,rfl⟩;rw[o B x];linarith [Q x h4]};{intro b hb;rcases kz hb with ⟨y,h5,rfl⟩;rw[o A y];linarith [R y h5]}
lemma wd {G b:Sg V}[Dr G.Adj][Dr b.Adj](p:b<=G){k m:ℕ}(w:0< m)(C:Fin k->Fs V)(a:∀ i,#(C i)=m)(e:Pairwise fun i j=>Disjoint (C i) (C j))(f:Sg (Fin k))[Dr f.Adj](g:∀ i j,∀ u∈C i,∀ v∈C j,b.Adj u v->f.Adj i j){d d2 q:Z}(s:0< d)(t:0<=d2)(r:d2+q<=d/2)(x:(#(univ\uB C): Z)<=q*(Fc V:Z))(l:∀ v∉(univ\uB C),(G.degree v:Z)-(d2+q)*(Fc V:Z)<=(b.degree v:Z))(o:yD G (d*(Fc V:Z))): yD f (d*(k:Z)/2):=by
 set n:Z:=(Fc V:Z);have I:(k:Z)*(m:Z)<=n:=(by have hq:#(uB C)=k*m:=(by rw[k9 (fun i _ j _ hij=>e hij),jj rfl (fun i _=>a i),jk,qs,qk,pb]);dsimp only[n];exact_mod_cast hq▸qt (uB C));intro AR U BR h5 h6 hh hk hl h7 N h8 h9;let V0:=univ\uB C;let AV:=AR.biUnion C;let BV:=BR.biUnion C;let UV:=U.biUnion C∪V0;have D:∀ S:Fs (Fin k),S.Nonempty->(S.biUnion C).Nonempty:=(by intro S ⟨i,hi⟩;obtain ⟨v,O⟩:=kU (a i▸w);exact ⟨v,jC ⟨i,hi,O⟩⟩);have y:∀ S T:Fs (Fin k),Disjoint S T->Disjoint (S.biUnion C) (T.biUnion C):=(by intro S T ht;rw[zo];intro v Y R;rcases jT Y with ⟨i,hi,H⟩;rcases jT R with ⟨j,hj,Q⟩;have hij:i≠j:=fun h=>qP ht hi (h▸hj);exact qP (e hij) H Q);have A:∀ S:Fs (Fin k),Disjoint (S.biUnion C) V0:=(by intro S;rw[zo];intro v Y R;rcases jT Y with ⟨i,_,H⟩;exact (kx R).2 (jC ⟨i,pz i,H⟩));have W:AV∪UV∪BV=univ:=(by ext v;simp only[AV,BV,UV,V0,ps,pa,pq,pz,p5,p8];by_cases O:∃ i,v∈C i;{rcases O with ⟨i,H⟩;have hi:=h7.symm▸pz i;simp only[ps] at hi;rcases hi with (h|h)|h;{exact pK (pK ⟨i,h,H⟩)};{exact pK (pL (pK ⟨i,h,H⟩))};{exact pL ⟨i,h,H⟩}};{exact pK (pL (pL O))});have J:(#UV:Z)<=d*n:=(by have hf:#(U.biUnion C)=#U*m:=(by rw[k9 (fun i _ j _ hij=>e hij),jj rfl (fun i _=>a i),jk,pb]);have X:#UV<=#U*m+#V0:=hf▸kl _ _;have hg:(#UV:Z)<=(#U:Z)*(m:Z)+(#V0:Z):=(by exact_mod_cast X);have Y:(#U:Z)*(m:Z)<=(d*(k:Z)/2)*(m:Z):=qB N (j3 _);have R:(d*(k:Z)/2)*(m:Z)<=d/2*n:=(by have:(d*(k:Z)/2)*(m:Z)=(d/2)*((k:Z)*(m:Z)):=(by ring);rw[this];exact qG I (by positivity));have hp:q<=d/2:=(by linarith);have h0:0<=n:=j3 _;nlinarith);have z:∀ (S T:Fs (Fin k)),(∀ i∈S,(#(f.nb i∩T): Z)<=d*(k:Z)/2)->∀ u∈S.biUnion C,(#(G.nb u∩T.biUnion C): Z)<=d*n:=by
  intro S T hn u hu;rcases jT hu with ⟨i,hw,ho⟩;have K:u∉V0:=fun h=>(kx h).2 (jC ⟨i,pz i,ho⟩);have L:b.nb u∩T.biUnion C⊆(f.nb i∩T).biUnion C:=(by intro v O;rcases ky O with ⟨ha,hb⟩;rcases jT hb with ⟨j,hx,Q⟩;exact jC ⟨j,kg ⟨(qb f i j).mpr (g i j u ho v Q ((qb b u v).mp ha)),hx⟩,Q⟩);have P:#(b.nb u∩T.biUnion C)<=#(f.nb i∩T)*m:=by
   calc
    #(b.nb u∩T.biUnion C) <=#((f.nb i∩T).biUnion C):=k8 L
    _<=∑ j∈f.nb i∩T,#(C j):=jE
    _=#(f.nb i∩T)*m:=by rw[jj rfl (fun j _=>a j),jk,pb]
  have F:G.nb u∩T.biUnion C⊆(b.nb u∩T.biUnion C)∪(G.nb u\b.nb u):=(by intro v O;rcases ky O with ⟨ha,hb⟩;by_cases R:v∈b.nb u;{exact jW _ (kg ⟨R,hb⟩)};{exact jG _ (kf ⟨ha,R⟩)});have B:b.nb u⊆G.nb u:=fun v O=> (qb G u v).mpr (p ((qb b u v).mp O));have E:#(G.nb u\b.nb u)=G.degree u-b.degree u:=(by rw[zw B,qa,qa]);have X:#(G.nb u∩T.biUnion C)<=#(f.nb i∩T)*m+(G.degree u-b.degree u):=(k8 F).trans ((kl _ _).trans (by rw[E];exact zr P _));have M:b.degree u<=G.degree u:=(by rw[<- qa,<- qa];exact k8 B);have hg:(#(G.nb u∩T.biUnion C): Z)<=(#(f.nb i∩T): Z)*(m:Z)+((G.degree u:Z)-(b.degree u:Z)):=(by have Y:(#(G.nb u∩T.biUnion C): Z)<=(#(f.nb i∩T): Z)*(m:Z)+((G.degree u-b.degree u:ℕ): Z):=(by exact_mod_cast X);rwa[ks M] at Y);have Y:(#(f.nb i∩T): Z)*(m:Z)<=d/2*n:=by
   calc
    (#(f.nb i∩T): Z)*(m:Z) <=(d*(k:Z)/2)*(m:Z):=qB (hn i hw) (j3 _)
    _=(d/2)*((k:Z)*(m:Z)):=by ring
    _<=(d/2)*n:=qG I (by positivity)
  have R:=l u K;have h0:0<=n:=j3 _;nlinarith
 exact o AV UV BV (D AR h5) (D BR h6) (qM ⟨y AR U hh,A AR⟩) (y AR BR hk) (qT ⟨y U BR hl,(A BR).symm⟩) W J (z AR BR h8) (z BR AR h9)
lemma we {G:Sg V}[Dr G.Adj]{h j s:ℕ}(g a:Fin h × Bool->Fs V)(p:Pairwise fun c1 c2=>Disjoint (g c1) (g c2))(k:∀ c,a c⊆g c){f C:Z}(E:0< f)(w:C<=f/4)(i:∀ c,(#(a c): Z)<=C*(j:Z))(u:∀ c,∀ v∈g c,f*(j:Z)<=(#(G.nb v∩g (c.1,!c.2)): Z))(x:Fs V)(y:x∪uB g=univ)(l:∀ c,Disjoint x (g c))(d:Fin s->V)(m:∀ r,d r∉x∪uB a){b:Z}(A:0< b)(o:(s:Z)*b<=f/4)(B:(s:Z)<=f/4*(j:Z)): ∃ (e:Fin s->Fin h × Bool) (D:Fin s->Fs V),(∀ r,d r∈g (e r))/\Pairwise (fun r1 r2=>Disjoint (D r1) (D r2))/\(∀ r,D r⊆(G.nb (d r)∩g ((e r).1,!(e r).2)) \ (x∪uB a∪univ.image d))/\(∀ r,#(D r)=Nat.floor (b*(j:Z))):=by
 have Q:∀ r:Fin s,∃ c:Fin h × Bool,d r∈g c:=(by intro r;have ha:=y.symm▸pz (d r);rcases k3 ha with h8|hq;{exact ((m r) (jW _ h8)).elim};{rcases jT hq with ⟨c,_,hc⟩;exact ⟨c,hc⟩});let e:Fin s->Fin h × Bool:=fun r=>(Q r).choose;have T:∀ r,d r∈g (e r):=fun r=>(Q r).choose_spec;set q:=Nat.floor (b*(j:Z));let L:=x∪uB a∪univ.image d;have Y:∀ (t:ℕ) (ht:t ≤ s),∃ D:Fin t->Fs V,Pairwise (fun r1 r2=>Disjoint (D r1) (D r2))/\
   (∀ r:Fin t,D r⊆(G.nb (d ⟨r.1,by omega⟩)∩
    g ((e ⟨r.1,by omega⟩).1,!(e ⟨r.1,by omega⟩).2))\L)/\
   (∀ r:Fin t,#(D r)=q):=by
  intro t ht
  induction t with
  | zero=>exact ⟨fun r=>r.elim0,fun r=>r.elim0,fun r=>r.elim0,fun r=>r.elim0⟩
  | succ t ih=>
   obtain ⟨P,h5,W,N⟩:=ih (by omega);let X:Fin s:=⟨t,ht⟩;let c0:=e X;let H:=(c0.1,!c0.2);let J:=uB P;let F:=((G.nb (d X)∩g H)\L)\J;have K:∀ c:Fin h × Bool,c≠H->Disjoint (g H) (a c):=(by intro c hc;exact z2 (k c) (p hc.symm));have S:G.nb (d X)∩g H⊆F∪a H∪univ.image d∪J:=(by intro z hz;rcases ky hz with ⟨hy,hi⟩;by_cases h1:z∈J;{exact jG _ h1};by_cases h2:z∈univ.image d;{exact jW _ (jG _ h2)};by_cases h3:z∈a H;{exact jW _ (jW _ (jG _ h3))};refine jW _ (jW _ (jW _ (kf ⟨kf ⟨hz,?_⟩,h1⟩)));simp only[L,ps,pa,pO];refine ⟨⟨fun h8=>qP (l H) h8 hi,?_⟩,h2⟩;rintro ⟨c,_,hg⟩;by_cases hc:c=H;{exact h3 (hc▸hg)};{exact qP (K c hc) hi hg});have h0:#J<=t*q:=by
    calc
     #J<=∑ r:Fin t,#(P r):=jE
     _=t*q:=by rw[jj rfl (fun r _=>N r),jk,
       qs,qk,pb]
   have U:#(G.nb (d X)∩g H)<=#F+#(a H)+s+t*q:=(by have a0:=k8 S;have a1:=kl (F∪a H∪univ.image d) J;have a2:=kl (F∪a H) (univ.image d);have a3:=kl F (a H);have a4:#(univ.image d)<=s:=(by exact (kk).trans (by simp));omega);have h4:q<=#F:=by
    have hu:(#(G.nb (d X)∩g H): Z)<=(#F:Z)+(#(a H): Z)+(s:Z)+(t:Z)*(q:Z):=(by exact_mod_cast U);have hv:=u c0 (d X) (T X);have hx:=i H;have hm:(q:Z)<=b*(j:Z):=kt (by positivity);have hn:(t:Z)+1<=(s:Z):=(by exact_mod_cast ht);have R:(0:Z)<=(j:Z):=j3 _;have h1:((t:Z)+1)*(q:Z)<=(s:Z)*(b*(j:Z)):=by
     have ho:(0:Z)<=(q:Z):=j3 _
     calc
      ((t:Z)+1)*(q:Z)<=(s:Z)*(q:Z):=qB hn ho
      _<=(s:Z)*(b*(j:Z)):=qG hm (j3 _)
    have h2:(s:Z)*(b*(j:Z))<=f/4*(j:Z):=(by have:(s:Z)*(b*(j:Z))=((s:Z)*b)*(j:Z):=(by ring);rw[this];exact qB o R);have h3:=qB w R;have hd:(q:Z)<=(#F:Z):=(by linarith);exact_mod_cast hd
   obtain ⟨hf,I,O⟩:=zl h4;let M:Fin (t+1)->Fs V:=fun r=>
    if hr:r.1< t then P ⟨r.1,hr⟩ else hf
   refine ⟨M,?_,?_,?_⟩;{intro r1 r2 hh;dsimp only[M];split_ifs with h1 h2 hs;{exact h5 (fun h=>hh (pG (p4 (Fin.val (n:=t)) h)))};{rw[zf];intro z h6 h7;exact (kx (I h6)).2 (jC ⟨⟨r1.1,h1⟩,pz _,h7⟩)};{rw[zo];intro z h6 h7;exact (kx (I h6)).2 (jC ⟨⟨r2.1,hs⟩,pz _,h7⟩)};{exact (hh (pG (by omega))).elim}};{intro r;dsimp only[M];split_ifs with hr;{exact W ⟨r.1,hr⟩};{have he:(⟨r.1,by omega⟩:Fin s)=X:=pG (show r.1=t by omega);rw[he];exact I.trans kA}};{intro r;dsimp only[M];split_ifs with hr;{exact N ⟨r.1,hr⟩};{exact O}}
 obtain ⟨D,h5,W,N⟩:=Y s pP;exact ⟨e,D,T,h5,W,N⟩
lemma wf {G:Sg V}[Dr G.Adj]{h d r:ℕ}(e:Fin h × Bool->Fs V)(k:∀ c,#(e c)=d)(o:Pairwise fun c1 c2=>Disjoint (e c1) (e c2))(a:Fs V)(z:Fin r->V){g b:Z}(u:0< g)(j:0< b)(p:0< h)(q:(r:Z)<=b*(2*(h:Z))*(d:Z))(n:2<=Real.sqrt b*(d:Z))(m:4*Real.sqrt b*(2*(h:Z))+2<=g/4*(2*(h:Z)))(l:∀ i:Fin r,g/2*(2*(h:Z)*(d:Z))<=(#(G.nb (z i)∩(uB e\a)): Z)): ∃ U_cl W_cl:Fin r->Fin h × Bool,(∀ i,(U_cl i).1≠(W_cl i).1)/\(∀ i,g/8*(d:Z)<=(#(G.nb (z i)∩(e (U_cl i)\a)): Z))/\(∀ i,g/8*(d:Z)<=(#(G.nb (z i)∩(e (W_cl i)\a)): Z))/\(∀ c:Fin h × Bool,#(uF fun i=>U_cl i=c)+#(uF fun i=>W_cl i=c)<=Nat.floor (Real.sqrt b*(d:Z))):=by
 set B:ℕ:=Nat.floor (Real.sqrt b*(d:Z));have O:Real.sqrt b*(d:Z)/2<=(B:Z):=(by have W:Real.sqrt b*(d:Z)-1< (B:Z):=zq _;linarith);have hg:(0:Z)< (B:Z):=(by have:0< Real.sqrt b*(d:Z)/2:=(by linarith);linarith);have h6:∀ (t:ℕ) (ht:t ≤ 2*r),∃ f:Fin t->Fin h × Bool,(∀ (i:ℕ) (hi:2*i+1< t),(f ⟨2*i,by omega⟩).1≠(f ⟨2*i+1,hi⟩).1)/\(∀ s:Fin t,g/8*(d:Z)<=(#(G.nb (z ⟨s.1/2,by omega⟩)∩(e (f s)\a)): Z))/\(∀ c:Fin h × Bool,#(uF fun s:Fin t=>f s=c)<=B):=by
  intro t ht
  induction t with
  | zero=>exact ⟨fun s=>s.elim0,fun _ hi=>(jL _ hi).elim,fun s=>s.elim0,fun _=>by simp⟩
  | succ t ih=>
   obtain ⟨y,he,h0,h3⟩:=ih (by omega);let J:Fin r:=⟨t/2,by omega⟩;let x:Fs (Fin h × Bool):=uF fun c=>B<=#(uF fun s:Fin t=>y s=c);let w:Fs (Fin h × Bool):=if hodd:t % 2=1 then
     let cU:=y ⟨t-1,by omega⟩;{(cU.1,false),(cU.1,true)}
    else ∅
   let awd:Fs (Fin h × Bool):=univ\(x∪w);have hh:(#x:Z)<=4*Real.sqrt b*(2*(h:Z)):=by
    have P:∑ c:Fin h × Bool,#(uF fun s:Fin t=>y s=c)=t:=(by rw[<- Finset.card_eq_sum_card_fiberwise (f:=y) (s:=univ) (t:=univ) (fun _ _=>pz _),qs,qk]);have W:#x*B<=t:=by
     calc
      #x*B=∑ _c∈x,B:=by rw[jk,pb]
      _<=∑ c∈x,#(uF fun s:Fin t=>y s=c):=zR fun c hc=>(kh hc).2
      _<=∑ c:Fin h × Bool,#(uF fun s:Fin t=>y s=c):=q7 (kW _)
      _=t:=P
    have hL:(#x:Z)*(B:Z)<=(2*r:Z):=(by have:#x*B<=2*r:=W.trans (by omega);exact_mod_cast this);have hx:(#x:Z)*(Real.sqrt b*(d:Z)/2)<=2*b*(2*(h:Z))*(d:Z):=(by have hy:(0:Z)<=(#x:Z):=j3 _;have ha:(#x:Z)*(Real.sqrt b*(d:Z)/2)<=(#x:Z)*(B:Z):=qG O hy;linarith);have hz:b=Real.sqrt b*Real.sqrt b:=(z6 j.le).symm;have Q:(0:Z)< (d:Z):=(by have hj:0< Real.sqrt b:=zW j;nlinarith);have hk:0< Real.sqrt b*(d:Z)/2:=(by positivity);have hA:(#x:Z)*(Real.sqrt b*(d:Z)/2)<=(4*Real.sqrt b*(2*(h:Z)))*(Real.sqrt b*(d:Z)/2):=by
     calc
      (#x:Z)*(Real.sqrt b*(d:Z)/2) <=2*b*(2*(h:Z))*(d:Z):=hx
      _=(4*Real.sqrt b*(2*(h:Z)))*(Real.sqrt b*(d:Z)/2):=by
        conv_lhs=>rw[hz]
        ring
    exact zd hA hk
   have h7:(#w:Z)<=2:=(by dsimp only[w];split_ifs;{exact_mod_cast (jV _ _).trans (by simp)};{simp});have U:g/4*(2*(h:Z)*(d:Z))<=∑ c∈awd,(#(G.nb (z J)∩(e c\a)): Z):=by
    have hl:G.nb (z J)∩(uB e\a)⊆(awd.biUnion fun c=>G.nb (z J)∩(e c\a))∪((x∪w).biUnion e):=(by intro v hv;rcases ky hv with ⟨hF,hG⟩;rcases kx hG with ⟨hu,h4⟩;rcases jT hu with ⟨c,_,hw⟩;by_cases hc:c∈x∪w;{exact jG _ (jC ⟨c,hc,hw⟩)};{exact jW _ (jC ⟨c,kf ⟨pz c,hc⟩,kg ⟨hF,kf ⟨hw,h4⟩⟩⟩)});have R:#(G.nb (z J)∩(uB e\a))<=(∑ c∈awd,#(G.nb (z J)∩(e c\a)))+(#x+#w)*d:=by
     have a0:=k8 hl;have a1:=kl (awd.biUnion fun c=>G.nb (z J)∩(e c\a)) ((x∪w).biUnion e);have a2:#(awd.biUnion fun c=>G.nb (z J)∩(e c\a))<=∑ c∈awd,#(G.nb (z J)∩(e c\a)):=jE;have a3:#((x∪w).biUnion e)<=(#x+#w)*d:=by
      calc
       #((x∪w).biUnion e)<=∑ c∈x∪w,#(e c):=jE
       _=#(x∪w)*d:=by rw[jj rfl (fun c _=>k c),jk,pb]
       _<=(#x+#w)*d:=zs d (kl _ _)
     omega
    have hI:(#(G.nb (z J)∩(uB e\a)): Z)<=(∑ c∈awd,(#(G.nb (z J)∩(e c\a)): Z))+((#x:Z)+(#w:Z))*(d:Z):=(by exact_mod_cast R);have X:(0:Z)<=(d:Z):=j3 _;have h8:((#x:Z)+(#w:Z))*(d:Z)<=g/4*(2*(h:Z)*(d:Z)):=by
     have:(#x:Z)+(#w:Z)<=g/4*(2*(h:Z)):=(by linarith)
     calc
      ((#x:Z)+(#w:Z))*(d:Z) <=(g/4*(2*(h:Z)))*(d:Z):=qB this X
      _=g/4*(2*(h:Z)*(d:Z)):=by ring
    linarith [l J]
   have M:∃ c∈awd,g/8*(d:Z)<=(#(G.nb (z J)∩(e c\a)): Z):=by
    by_contra S;push Not at S;have N:(#awd:Z)<=2*(h:Z):=(by have:#awd<=Fc (Fin h × Bool):=qt _;have hB:Fc (Fin h × Bool)=2*h:=(by simp[pD]);rw[hB] at this;exact_mod_cast this);have hm:∑ c∈awd,(#(G.nb (z J)∩(e c\a)): Z)<=(#awd:Z)*(g/8*(d:Z)):=by
     calc
      ∑ c∈awd,(#(G.nb (z J)∩(e c\a)): Z) <=∑ _c∈awd,(g/8*(d:Z)):=zR fun c hc=>(S c hc).le
      _=(#awd:Z)*(g/8*(d:Z)):=by rw[jk,kF]
    have Q:(0:Z)< (d:Z):=(by have hj:0< Real.sqrt b:=zW j;nlinarith);have W:(#awd:Z)*(g/8*(d:Z))<=2*(h:Z)*(g/8*(d:Z)):=qB N (by positivity);have h2:2*(h:Z)*(g/8*(d:Z))=g/8*(2*(h:Z)*(d:Z)):=(by ring);have hJ:0< g/8*(2*(h:Z)*(d:Z)):=(by positivity);linarith
   obtain ⟨D,E,K⟩:=M;have C:D∉x:=fun h=>(kx E).2 (jW _ h);have F:D∉w:=fun h=>(kx E).2 (jG _ h);let A:Fin (t+1)->Fin h × Bool:=fun s=>
    if hs:s.1< t then y ⟨s.1,hs⟩ else D
   refine ⟨A,?_,?_,?_⟩;{intro i hi;by_cases hb:2*i+1< t;{have L:2*i< t:=(by omega);simp only[A,dif_pos L,dif_pos hb];exact he i hb};{have hC:t=2*i+1:=(by omega);have hodd:t % 2=1:=(by omega);have L:2*i< t:=(by omega);simp only[A,dif_pos L,dif_neg (by omega:¬ 2*i+1< t)];intro H;apply F;simp only[w,dif_pos hodd];have I:(⟨t-1,by omega⟩:Fin t)=⟨2*i,L⟩:=pG (show t-1=2*i by omega);rw[I,H];rcases D with ⟨ci,cb⟩;cases cb <;> simp}}
   {
    intro s;dsimp only[A];split_ifs with hs;{exact h0 ⟨s.1,hs⟩}
    {
     have hn:(⟨s.1/2,by omega⟩:Fin r)=J:=pG (by
      have:s.1=t:=(by omega)
      simp[J,this])
     rw[hn];exact K
    }
   }
   {intro c;have T:#(uF fun s:Fin (t+1)=>A s=c)=#(uF fun s:Fin t=>y s=c)+if D=c then 1 else 0:=(by have ho:uF (fun s:Fin (t+1)=>A s=c)=(uF fun s:Fin t=>y s=c).image (Fin.castSucc)∪if D=c then {Fin.last t} else ∅:=(by ext s;simp only[ps,pk,pz,p5,pt];by_cases hs:s.1< t;{simp only[A,dif_pos hs];constructor;{intro h;left;exact ⟨⟨s.1,hs⟩,h,pG rfl⟩};{rintro (⟨s',hE,rfl⟩|hlast);{exact hE};{split_ifs at hlast with H;{exfalso;rw[km] at hlast;have:=p4 Fin.val hlast;simp at this;omega};{simp at hlast}}}};{have Y:s=Fin.last t:=pG (by simp;omega);subst Y;simp only[A,Fin.val_last,lt_self_iff_false,↓reduceDIte];constructor;{intro h;right;simp[h]};{rintro (⟨s',_,h⟩|hlast);{exfalso;have:=p4 Fin.val h;simp at this;omega};{split_ifs at hlast with H;{exact H};{simp at hlast}}}});rw[ho,ze];{rw[qU _ (Fin.castSucc_injective t)];split_ifs <;> simp};{rw[zo];intro s W h2;rcases kz W with ⟨s',_,rfl⟩;split_ifs at h2 with H;{rw[km] at h2;have:=p4 Fin.val h2;simp at this;omega};{simp at h2}});rw[T];split_ifs with H;{subst H;have hb:#(uF fun s:Fin t=>y s=D)< B:=(by by_contra hp;push Not at hp;exact C (jS ⟨pz _,hp⟩));omega};{rw[p9];exact h3 c}}
 obtain ⟨f,hD,h5,hr⟩:=h6 (2*r) pP;let U_cl:Fin r->Fin h × Bool:=fun i=>f ⟨2*i.1,by omega⟩;let W_cl:Fin r->Fin h × Bool:=fun i=>f ⟨2*i.1+1,by omega⟩;refine ⟨U_cl,W_cl,fun i=>hD i.1 (by omega),?_,?_,?_⟩;{intro i;have h:=h5 ⟨2*i.1,by omega⟩;have I:(⟨(2*i.1)/2,by omega⟩:Fin r)=i:=pG (show (2*i.1)/2=i.1 by omega);rwa[I] at h};{intro i;have h:=h5 ⟨2*i.1+1,by omega⟩;have I:(⟨(2*i.1+1)/2,by omega⟩:Fin r)=i:=pG (show (2*i.1+1)/2=i.1 by omega);rwa[I] at h}
 {
  intro c;have W:(uF fun i:Fin r=>U_cl i=c).image (fun i:Fin r=>(⟨2*i.1,by omega⟩:Fin (2*r)))∪(uF fun i:Fin r=>W_cl i=c).image (fun i:Fin r=>(⟨2*i.1+1,by omega⟩:Fin (2*r)))⊆uF fun s:Fin (2*r)=>f s=c:=(by intro s hs;rcases k3 hs with h|h <;> rcases kz h with ⟨i,hi,rfl⟩;{exact jS ⟨pz _,(kh hi).2⟩};{exact jS ⟨pz _,(kh hi).2⟩});have hd:Disjoint ((uF fun i:Fin r=>U_cl i=c).image (fun i:Fin r=>(⟨2*i.1,by omega⟩:Fin (2*r)))) ((uF fun i:Fin r=>W_cl i=c).image (fun i:Fin r=>(⟨2*i.1+1,by omega⟩:Fin (2*r)))):=(by rw[zo];intro s W h2;rcases kz W with ⟨i1,_,rfl⟩;rcases kz h2 with ⟨i2,_,H⟩;have:=p4 Fin.val H;simp at this;omega);have hq:=k8 W
  rw[ze hd,qU _ (fun _ _ h=>pG (by have:=p4 Fin.val h;simp at this;omega)),
   qU _ (fun _ _ h=>pG (by have:=p4 Fin.val h;simp at this;omega))] at hq
  exact hq.trans (hr c)
 }
lemma wg {G:Sg V}[Dr G.Adj]{f:ℕ}{X Y a b:Fs V}{z:V}{i d n:Z}(q:0< i)(r:0< d)(p:16*i<=d)(o:i< n/32)(k:#X=f)(j:#Y=f)(e:0< f)(g:G.IsUniform i X Y/\d<=(G.edgeDensity X Y:Z))(s:n/8*(f:Z)<=(#(G.nb z∩(X\a)): Z))(l:(#(b∩X): Z)<=n/16*(f:Z))(m:(#((a∪b)∩Y): Z)<=(f:Z)/2): ∃ u∈(G.nb z∩X)\(a∪b),3*i*(f:Z)<=(#(G.nb u∩(Y\(a∪b))): Z):=by
 let t:=Y\(a∪b);have E:(f:Z)/2<=(#t:Z):=(by have N:#t=#Y-#((a∪b)∩Y):=(by dsimp only[t];rw[<- zw (zI (s₁:=a∪b) (s₂:=Y))];congr 1;ext z;simp only[pq,pr];tauto);have A:#((a∪b)∩Y)<=f:=(by rw[<- j];exact k8 zI);rw[N,j,ks A];linarith);have H:X.Nonempty:=kU (k.symm▸e);have w:t.Nonempty:=kU ((kr (α:=Z)).mp (by have:(0:Z)< (f:Z):=jo e;linarith));have O:d<=1:=g.2.trans (edgeDensity_le_one' G X Y);let x:=X.filter fun u=> (#(G.nb u∩t): Z)<=((G.edgeDensity X Y:Z)-i)*(#t:Z);have I:(#x:Z)< (f:Z)*i:=by
  have h:=xt g.1 H kA
   (by
    rw[j];have:i<=1/2:=(by linarith)
    nlinarith)
   w
  rwa[k] at h
 let v:=((G.nb z∩X)\(a∪b))\x;have y:v.Nonempty:=by
  rw[<- py];have J:G.nb z∩(X\a)⊆v∪(b∩X)∪x:=by
   intro u L;rcases ky L with ⟨Q,M⟩;rcases kx M with ⟨C,D⟩;by_cases N:u∈x;{exact jG _ N};by_cases R:u∈b;{exact jW _ (jG _ (kg ⟨R,C⟩))}
   exact jW _ (jW _ (kf ⟨kf ⟨kg ⟨Q,C⟩,
    by simp[D,R]⟩,N⟩))
  have A:#(G.nb z∩(X\a))<=#v+#(b∩X)+#x:=(k8 J).trans ((kl _ _).trans (zr (kl _ _) _));have S:(#(G.nb z∩(X\a)): Z)<=(#v:Z)+(#(b∩X): Z)+(#x:Z):=(by exact_mod_cast A);have F:=pR e;have K:(0:Z)< (#v:Z):=(by nlinarith);exact_mod_cast K
 obtain ⟨u,L⟩:=y;refine ⟨u,(kx L).1,?_⟩;have C:=(ky (kx (kx L).1).1).2;have B:u∉x:=(kx L).2;have T:((G.edgeDensity X Y:Z)-i)*(#t:Z)< (#(G.nb u∩t): Z):=(by by_contra A;push Not at A;exact B (jS ⟨C,A⟩));have P:=g.2;nlinarith
lemma wh {G:Sg V}[Dr G.Adj]{g:ℕ}{X Y a:Fs V}{e d:Z}(n:0< e)(o:0< d)(m:16*e<=d)(i:#X=g)(j:#Y=g)(b:0< g)(f:G.IsUniform e X Y/\d<=(G.edgeDensity X Y:Z))(k:(#(a∩X): Z)<=(g:Z)/2)(l:(#(a∩Y): Z)<=(g:Z)/2): ∃ u∈X\a,∃ w∈Y\a,G.Adj u w/\4*e*(g:Z)<=(#(G.nb u∩(Y\a)): Z)/\4*e*(g:Z)<=(#(G.nb w∩(X\a)): Z):=by
 let p:=X\a;let q:=Y\a;have H:(g:Z)/2<=(#p:Z):=(by have M:#p=#X-#(a∩X):=(by dsimp only[p];rw[<- zw (zI (s₁:=a) (s₂:=X))];congr 1;ext z;simp only[pq,pr];tauto);have r:#(a∩X)<=g:=(by rw[<- i];exact k8 zI);rw[M,i,ks r];linarith);have I:(g:Z)/2<=(#q:Z):=(by have M:#q=#Y-#(a∩Y):=(by dsimp only[q];rw[<- zw (zI (s₁:=a) (s₂:=Y))];congr 1;ext z;simp only[pq,pr];tauto);have r:#(a∩Y)<=g:=(by rw[<- j];exact k8 zI);rw[M,j,ks r];linarith);have J:=pR b;have Q:d<=1:=f.2.trans (edgeDensity_le_one' G X Y);have N:X.Nonempty:=kU (i.symm▸b);have O:Y.Nonempty:=kU (j.symm▸b);have y:p.Nonempty:=kU ((kr (α:=Z)).mp (by linarith));have A:q.Nonempty:=kU ((kr (α:=Z)).mp (by linarith));let v:=X.filter fun u=> (#(G.nb u∩q): Z)<=((G.edgeDensity X Y:Z)-e)*(#q:Z);let x:=Y.filter fun w=> (#(G.nb w∩p): Z)<=((G.edgeDensity Y X:Z)-e)*(#p:Z);have K:(#v:Z)< (g:Z)*e:=by
  have h:=xt f.1 N kA
   (by
    rw[j];have:e<=1/2:=(by linarith)
    nlinarith)
   A
  rwa[i] at h
 have L:(#x:Z)< (g:Z)*e:=by
  have h:=xt f.1.symm O kA
   (by
    rw[i];have:e<=1/2:=(by linarith)
    nlinarith)
   y
  rwa[j] at h
 let s:=p\v;let t:=q\x;have B:(#X:Z)*e<=(#s:Z):=by
  rw[i];have r:#p<=#s+#v:=by
   have F:p⊆s∪v:=fun z hz=>by
    by_cases h:z∈v <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   exact (k8 F).trans (kl _ _)
  have P:(#p:Z)<=(#s:Z)+(#v:Z):=(by exact_mod_cast r);nlinarith
 have C:(#Y:Z)*e<=(#t:Z):=by
  rw[j];have r:#q<=#t+#x:=by
   have F:q⊆t∪x:=fun z hz=>by
    by_cases h:z∈x <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   exact (k8 F).trans (kl _ _)
  have P:(#q:Z)<=(#t:Z)+(#x:Z):=(by exact_mod_cast r);nlinarith
 have D:s.Nonempty:=kU ((kr (α:=Z)).mp (by
  have:(0:Z)< (#X:Z)*e:=(by rw[i];positivity)
  linarith))
 have E:t.Nonempty:=kU ((kr (α:=Z)).mp (by
  have:(0:Z)< (#Y:Z)*e:=(by rw[j];positivity)
  linarith))
 obtain ⟨u,S,w,T,U⟩:=xr f.1 (by linarith [f.2]) (sdiff_subset.trans kA) (sdiff_subset.trans kA) B C D E;refine ⟨u,(kx S).1,w,(kx T).1,U,?_,?_⟩;{have R:((G.edgeDensity X Y:Z)-e)*(#q:Z)< (#(G.nb u∩q): Z):=(by by_contra r;push Not at r;exact (kx S).2 (jS ⟨(kx (kx S).1).1,r⟩));have M:4*e*(g:Z)<=(d-e)*(#q:Z):=(by nlinarith);nlinarith};{have R:((G.edgeDensity Y X:Z)-e)*(#p:Z)< (#(G.nb w∩p): Z):=(by by_contra r;push Not at r;exact (kx T).2 (jS ⟨(kx (kx T).1).1,r⟩));have:d<=(G.edgeDensity Y X:Z):=(by rw[jx];exact f.2);have M:4*e*(g:Z)<=(d-e)*(#p:Z):=(by nlinarith);nlinarith}
lemma wi {G:Sg V}[Dr G.Adj]{b:ℕ}{X Y a:Fs V}{g d:Z}(n:0< g)(o:0< d)(m:16*g<=d)(e:8/d<=(b:Z))(i:#X=b)(j:#Y=b)(f:G.IsUniform g X Y/\d<=(G.edgeDensity X Y:Z))(k:(#(a∩X): Z)<=(b:Z)/4)(l:(#(a∩Y): Z)<=(b:Z)/4): ∃ p∈X\a,∃ q1∈Y\a,∃ q2∈Y\a,q1≠q2/\G.Adj p q1/\G.Adj p q2/\4*g*(b:Z)<=(#(G.nb q1∩(X\a)): Z)/\4*g*(b:Z)<=(#(G.nb q2∩(X\a)): Z):=by
 have E:(0:Z)< (b:Z):=jX (by positivity) e;have x:0< b:=j5 E;have T:d<=1:=f.2.trans (edgeDensity_le_one' G X Y);let r:=X\a;let u:=Y\a;have H:3*(b:Z)/4<=(#r:Z):=(by have U:#r=#X-#(a∩X):=(by dsimp only[r];rw[<- zw (zI (s₁:=a) (s₂:=X))];congr 1;ext z;simp only[pq,pr];tauto);have v:#(a∩X)<=b:=(by rw[<- i];exact k8 zI);rw[U,i,ks v];linarith);have I:3*(b:Z)/4<=(#u:Z):=(by have U:#u=#Y-#(a∩Y):=(by dsimp only[u];rw[<- zw (zI (s₁:=a) (s₂:=Y))];congr 1;ext z;simp only[pq,pr];tauto);have v:#(a∩Y)<=b:=(by rw[<- j];exact k8 zI);rw[U,j,ks v];linarith);have O:X.Nonempty:=kU (i.symm▸x);have P:Y.Nonempty:=kU (j.symm▸x);have y:r.Nonempty:=kU ((kr (α:=Z)).mp (by linarith));let w:=Y.filter fun q=> (#(G.nb q∩r): Z)<=((G.edgeDensity Y X:Z)-g)*(#r:Z);have M:(#w:Z)< (b:Z)*g:=by
  have h:=xt f.1.symm P kA
   (by
    rw[i];have:g<=1/2:=(by linarith)
    nlinarith)
   y
  rwa[j] at h
 let s:=u\w;have J:(b:Z)/2<=(#s:Z):=by
  have v:#u<=#s+#w:=by
   have F:u⊆s∪w:=fun z hz=>by
    by_cases h:z∈w <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   exact (k8 F).trans (kl _ _)
  have Q:(#u:Z)<=(#s:Z)+(#w:Z):=(by exact_mod_cast v);nlinarith
 have A:s.Nonempty:=kU ((kr (α:=Z)).mp (by linarith));let t:=X.filter fun p=> (#(G.nb p∩s): Z)<=((G.edgeDensity X Y:Z)-g)*(#s:Z);have N:(#t:Z)< (b:Z)*g:=by
  have h:=xt f.1 O (sdiff_subset.trans kA)
   (by
    rw[j];have:g<=1/2:=(by linarith)
    nlinarith)
   A
  rwa[i] at h
 have B:(r\t).Nonempty:=by
  rw[<- py];have v:#r<=#(r\t)+#t:=by
   have F:r⊆(r\t)∪t:=fun z hz=>by
    by_cases h:z∈t <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   exact (k8 F).trans (kl _ _)
  have Q:(#r:Z)<=(#(r\t): Z)+(#t:Z):=(by exact_mod_cast v);have R:(0:Z)< (#(r\t): Z):=(by nlinarith);exact_mod_cast R
 obtain ⟨p,hp⟩:=B;have W:((G.edgeDensity X Y:Z)-g)*(#s:Z)< (#(G.nb p∩s): Z):=(by by_contra v;push Not at v;exact (kx hp).2 (jS ⟨(kx (kx hp).1).1,v⟩));have C:1< #(G.nb p∩s):=(by have h5:8<=(b:Z)*d:=(pc o).mp e;have U:(2:Z)< (#(G.nb p∩s): Z):=(by have h0:=f.2;nlinarith);have h2:(1:Z)< (#(G.nb p∩s): Z):=(by linarith);exact_mod_cast h2);obtain ⟨q1,K,q2,L,S⟩:=Finset.one_lt_card.mp C;have D:∀ q∈s,4*g*(b:Z)<=(#(G.nb q∩r): Z):=(by intro q hq;have h6:((G.edgeDensity Y X:Z)-g)*(#r:Z)< (#(G.nb q∩r): Z):=(by by_contra v;push Not at v;exact (kx hq).2 (jS ⟨(kx (kx hq).1).1,v⟩));have:d<=(G.edgeDensity Y X:Z):=(by rw[jx];exact f.2);nlinarith);refine ⟨p,(kx hp).1,q1,(kx (ky K).2).1,q2,(kx (ky L).2).1,S,(qb G p q1).mp (ky K).1,(qb G p q2).mp (ky L).1,D q1 (ky K).2,D q2 (ky L).2⟩
lemma wj {h:ℕ}(g:Fin h × Bool->Fs V)(b e:Fs V)(Q:List (Fin h × Bool))(d i:Fin h × Bool)(a:Z)(m:Fin h->ℕ)(k:Q.Nodup)(f:∀ z∈Q,(a<=(#(b∩g z): Z)\/a<=(#(b∩g (z.1,!z.2)): Z))->z=d\/z=i)(j:∀ c:Fin h × Bool,#(e∩g c)<=2*(Q.count c+Q.count (c.1,!c.2)))(l:∀ c:Fin h × Bool,#(b∩g c)<=Nat.ceil a+4+4*m c.1): ∀ c:Fin h × Bool,#((b∪e)∩g c)<=Nat.ceil a+4+4*(m c.1+(if c.1=d.1 then 1 else 0)+(if c.1=i.1 then 1 else 0)):=by
 intro c;have y:#(e∩g c)<=4:=(by have x:Q.count c<=1:=List.nodup_iff_count_le_one.mp k c;have A:Q.count (c.1,!c.2)<=1:=List.nodup_iff_count_le_one.mp k (c.1,!c.2);have C:=j c;omega);have s:#((b∪e)∩g c)<=#(b∩g c)+#(e∩g c):=(by rw[qF];exact kl _ _);by_cases t:c.1=d.1\/c.1=i.1;{have n:=l c;rcases t with x|A;{rw[x] at n;simp only[x,↓reduceIte];split_ifs <;> omega};{rw[A] at n;simp only[A,↓reduceIte];split_ifs <;> omega}}
 {
  push Not at t;rcases t with ⟨p,q⟩;by_cases o:a<=(#(b∩g c): Z)\/a<=(#(b∩g (c.1,!c.2)): Z)
  {
   have u:c∉Q:=fun w=>by
    rcases f c w o with rfl|rfl <;> [exact p rfl;exact q rfl]
   have v:(c.1,!c.2)∉Q:=fun w=>by
    have r:a<=(#(b∩g (c.1,!c.2)): Z)\/a<=(#(b∩g ((c.1,!c.2).1,!(c.1,!c.2).2)): Z):=(by simp only[kN];exact o.symm);rcases f (c.1,!c.2) w r with h|h;{exact p (by rw[<- h])};{exact q (by rw[<- h])}
   have B:#(e∩g c)=0:=(by have D:Q.count c=0:=List.count_eq_zero.mpr u;have E:Q.count (c.1,!c.2)=0:=List.count_eq_zero.mpr v;have C:=j c;omega);have n:=l c;simp only[p,q,↓reduceIte];omega
  }
  {push Not at o;have F:#(b∩g c)<=Nat.ceil a:=(by have x:(#(b∩g c): Z)<=(Nat.ceil a:Z):=o.1.le.trans (kP a);exact_mod_cast x);omega}
 }
lemma wk {h:ℕ}(e:Fin h × Bool->Fs V)(g:Pairwise fun c1 c2=>Disjoint (e c1) (e c2))(a:Fs V){d:Z}(f:0< d){j:Z}(k:(#a:Z)<=j): (#(uF fun c:Fin h × Bool=> d<=(#(a∩e c): Z)\/d<=(#(a∩e (c.1,!c.2)): Z)): Z)<=2*j/d:=by
 let l:Fs (Fin h × Bool):=uF fun c=>d<=(#(a∩e c): Z);let n:=uF fun c:Fin h × Bool=> d<=(#(a∩e c): Z)\/d<=(#(a∩e (c.1,!c.2)): Z);have p:n⊆l∪l.image (fun c=>(c.1,!c.2)):=(by intro c u;rcases (kh u).2 with w|x;{exact jW _ (jS ⟨pz c,w⟩)};{refine jG _ (ki ⟨(c.1,!c.2),jS ⟨pz _,x⟩,?_⟩);rcases c with ⟨i,b⟩;cases b <;> rfl});have q:#n<=2*#l:=(by have w:=(k8 p).trans (kl _ _);have x:#(l.image (fun c:Fin h × Bool=>(c.1,!c.2)))<=#l:=kk;omega);have r:(#l:Z)*d<=(#a:Z):=by
  have s:(l:Set (Fin h × Bool)).PairwiseDisjoint (fun c=>a∩e c):=(by intro c1 _ c2 _ v;exact ke zI zI (g v));have o:∑ c∈l,#(a∩e c)<=#a:=(by rw[<- k9 s];exact k8 (biUnion_subset.mpr fun _ _=>jc));have m:(∑ c∈l,(#(a∩e c): Z))<=(#a:Z):=(by exact_mod_cast o)
  calc
   (#l:Z)*d=∑ y∈l,d:=by rw[jk,kF]
   _<=∑ c∈l,(#(a∩e c): Z):=zR fun c u=>(kh u).2
   _<=(#a:Z):=m
 have t:(#n:Z)<=2*(#l:Z):=(by exact_mod_cast q);rw[pd f];nlinarith
lemma wl {h r K:ℕ}(a b:Fin r->Fin h × Bool)(d:∀ c:Fin h × Bool,#(uF fun s:Fin r=>a s=c)+#(uF fun s:Fin r=>b s=c)<=K)(t:ℕ)(i:Fin h): #(uF fun s:Fin r=>s.1< t/\(a s).1=i)+#(uF fun s:Fin r=>s.1+1< t/\(b s).1=i)<=2*K:=by
 have g:(uF fun s:Fin r=>s.1< t/\(a s).1=i)⊆(uF fun s:Fin r=>a s=(i,false))∪(uF fun s:Fin r=>a s=(i,true)):=by
  intro s e;cases f:(a s).2
  {exact jW _ (jS ⟨pz _,px (kh e).2.2 f⟩)};{exact jG _ (jS ⟨pz _,px (kh e).2.2 f⟩)}
 have f:(uF fun s:Fin r=>s.1+1< t/\(b s).1=i)⊆(uF fun s:Fin r=>b s=(i,false))∪(uF fun s:Fin r=>b s=(i,true)):=by
  intro s e;cases hb':(b s).2
  {exact jW _ (jS ⟨pz _,px (kh e).2.2 hb'⟩)};{exact jG _ (jS ⟨pz _,px (kh e).2.2 hb'⟩)}
 have j:=(k8 g).trans (kl _ _);have k:=(k8 f).trans (kl _ _);have l:=d (i,false);have ht':=d (i,true);omega
lemma wm {r h:ℕ}(f:Fin r->Fin h × Bool)(i:Fin h)(t:ℕ): #(uF fun s:Fin r=>s.1< t+1/\(f s).1=i)=#(uF fun s:Fin r=>s.1< t/\(f s).1=i)+if htr:t< r then (if (f ⟨t,htr⟩).1=i then 1 else 0) else 0:=by
 by_cases htr:t< r
 {
  rw[dif_pos htr];by_cases b:(f ⟨t,htr⟩).1=i;{rw[if_pos b];have e:(uF fun s:Fin r=>s.1< t+1/\(f s).1=i)=insert ⟨t,htr⟩ (uF fun s:Fin r=>s.1< t/\(f s).1=i):=(by ext s;simp only[pk,pz,p5,pl,kR];constructor;{rintro ⟨d,a⟩;by_cases g:s.1=t;{exact pK g};{exact pL ⟨by omega,a⟩}};{rintro (j|⟨d,a⟩);{have g:s=⟨t,htr⟩:=pG j;rw[g];exact ⟨Nat.lt_succ_self t,p4 Fin.val b⟩};{exact ⟨by omega,a⟩}});rw[e,zi (by simp)]}
  {
   rw[if_neg b,p9];congr 1;ext s;simp only[pk,pz,p5]
   exact ⟨fun ⟨d,a⟩=>⟨by by_contra k;exact b ((pG (show s.1=t by omega): s=⟨t,htr⟩)▸a),a⟩,
    fun ⟨d,a⟩=>⟨by omega,a⟩⟩
  }
 }
 {rw[dif_neg htr,p9];congr 1;ext s;simp only[pk,pz,p5];exact ⟨fun ⟨_,a⟩=>⟨by omega,a⟩,fun ⟨d,a⟩=>⟨by omega,a⟩⟩}
lemma wn {r h:ℕ}(f:Fin r->Fin h × Bool)(i:Fin h)(t:ℕ): #(uF fun s:Fin r=>s.1+1< t+1/\(f s).1=i)=#(uF fun s:Fin r=>s.1+1< t/\(f s).1=i)+if htr:0< t/\t-1< r then (if (f ⟨t-1,htr.2⟩).1=i then 1 else 0) else 0:=by
 cases t with
 | zero=>simp
 | succ k=> have a:(uF fun s:Fin r=>s.1+1< k+1+1/\(f s).1=i)=(uF fun s:Fin r=>s.1< k+1/\(f s).1=i):=(by ext s;simp only[pk,pz,p5];omega);have b:(uF fun s:Fin r=>s.1+1< k+1/\(f s).1=i)=(uF fun s:Fin r=>s.1< k/\(f s).1=i):=(by ext s;simp only[pk,pz,p5];omega);rw[a,b,wm f i k];by_cases d:k< r <;> simp[d]
lemma wo {P Q:List V}{u w:V}(a:P.getLast?=some u)(b:Q.head?=some w): ∃ pre suf:List V,P++Q=pre++[u,w]++suf:=by
 have e:P≠[]:=(by intro h;rw[h] at a;simp at a);have g:P=P.dropLast++[u]:=(by have:=q5 e;rw[q3 e] at a;rw[<- Option.some.inj a];exact this.symm);have i:Q≠[]:=(by intro h;rw[h] at b;simp at b);obtain ⟨j,f,d⟩:=q9 i;rw[d,jB,ja] at b;rw[b] at d;exact ⟨P.dropLast,f,by rw[g,d];simp[zZ]⟩
lemma wp {G:Sg V}{o k:Fs V}{d l:List V}{t:ℕ}{p i:V}(q:t=0->d=[]/\i=p)(n:0< t->x4 G d/\d.head?=some p/\∃ lastP,d.getLast?=some lastP/\G.Adj lastP i)(g:k=d.tf\o)(j:x4 G l)(e:l.head?=some i)(m:Disjoint l.tf k)(f:Disjoint l.tf o): x4 G (d++l)/\(d++l).head?=some p/\(d++l).getLast?=l.getLast?/\(d++l).tf\o=k∪l.tf:=by
 have v:l≠[]:=(by intro h;rw[h] at e;simp at e);have s:Disjoint d.tf l.tf:=(by rw[zo];intro z J D;by_cases x:z∈o;{exact qP f D x};{exact qP m D (g.symm▸kf ⟨J,x⟩)});have E:(d++l).Nodup:=(by rw[zY];refine ⟨?_,j.1,fun a ha b hb heq=> qP s (qc ha) (heq▸qc hb)⟩;by_cases r:t=0;{rw[(q r).1];simp};{exact (n (z5 r)).1.1});have y:yt G.Adj (d++l):=(by by_cases r:t=0;{rw[(q r).1];simpa using j.2};{obtain ⟨B,_,lastP,w,C⟩:=n (z5 r);exact x6 B.2 j.2 w e C});have F:(d++l).head?=some p:=(by by_cases r:t=0;{obtain ⟨H,I⟩:=q r;rw[H,List.nil_append,e,I]};{obtain ⟨_,u,_,_,_⟩:=n (z5 r);have A:d≠[]:=(by intro h;rw[h] at u;simp at u);rw[q8 _ A,u]})
 exact ⟨⟨E,y⟩,F,qz _ v,
  by rw[qf,union_sdiff_distrib,<- g,sdiff_eq_self_of_disjoint f]⟩
lemma wq {G:Sg V} [Dr G.Adj]
  {h B C l:ℕ} (m:0< B) (Q:l<=C)
  (e a:Fin h × Bool->Fs V) (g:∀ c,#(e c)=B)
  (E:Pairwise fun c1 c2=>Disjoint (e c1) (e c2))
  (n:∀ c,a c⊆e c)
  (F:Fs V) (M:F∪uB e=univ)
  (o:∀ c,Disjoint F (e c))
  {ε_sr k O P f:Z} (A:0< k) (r:0< f)
  (N:P<=k/16) (t:∀ c,(#(a c): Z)<=P*(B:Z))
  (q:∀ i:Fin h,xw G ε_sr k (e (i,false)) (e (i,true)))
  (H:(2*C:Z)*f<=k/8)
  (L:(2*C:Z)<=(k/4)*(B:Z))
  (I:∀ z∈F,O/2*(2*(h:Z)*(B:Z))<=(#(G.nb z∩(uB e\(F∪uB a))): Z) - (2*C:Z)*f*(B:Z)-(2*C:Z))
  (x y:Fin l->V) (J:zF x) (K:zF y)
  (p:∀ i j,x i≠y j)
  (u:∀ i,x i∉F∪uB a/\y i∉F∪uB a):
  ∃ (d:Fin (2*l)->V) (w:Fin (2*l)->Fin h × Bool) (D:Fin (2*l)->Fs V),
   let Avoid:=(F∪uB a)∪univ.image d∪uB D
   (∀ i:Fin h,G.IsUniform ε_sr (e (i,false)) (e (i,true))/\k<=(G.edgeDensity (e (i,false)) (e (i,true)): Z))/\
   (∀ c:Fin h × Bool,G.IsUniform ε_sr (e c) (e (c.1,!c.2))/\k<=(G.edgeDensity (e c) (e (c.1,!c.2)): Z))/\
   (∀ i:Fin l,d ⟨2*i.1,by omega⟩=x i)/\
   (∀ i:Fin l,d ⟨2*i.1+1,by omega⟩=y i)/\
   zF d/\
   (∀ s,d s∉F∪uB a)/\
   (∀ s,d s∈e (w s))/\
   Pairwise (fun s1 s2=>Disjoint (D s1) (D s2))/\
   (∀ s,D s⊆(G.nb (d s)∩e ((w s).1,!(w s).2)) \ ((F∪uB a)∪univ.image d))/\
   (∀ s,#(D s)=Nat.floor (f*(B:Z)))/\
   (#(uB D): Z)<=(2*C:Z)*f*(B:Z)/\
   (#(univ.image d): Z)<=(2*C:Z)/\
   (∀ c:Fin h × Bool,#(Avoid∩e c)<=#(a c)+#(uB D)+#(univ.image d))/\
   (∀ z∈F,O/2*(2*(h:Z)*(B:Z))<=(#(G.nb z∩(uB e\Avoid)): Z)):=by
 let d:Fin (2*l)->V:=fun s=>
  if s.1 % 2=0 then x ⟨s.1/2,by omega⟩ else y ⟨s.1/2,by omega⟩
 have hk:(0:Z)< (B:Z):=jo m;have h9:∀ c:Fin h × Bool,∀ v∈e c,k*(B:Z)<=(#(G.nb v∩e (c.1,!c.2)): Z):=by
  rintro ⟨i,b⟩ v hv;cases b
  {simpa[g (i,true)] using (q i).2.1 v hv};{simpa[g (i,false)] using (q i).2.2 v hv}
 have U:∀ i:Fin h,G.IsUniform ε_sr (e (i,false)) (e (i,true))/\k<=(G.edgeDensity (e (i,false)) (e (i,true)): Z):=fun i=> ⟨(q i).1,(q i).le_edgeDensity (kU (g _▸m)) (kU (g _▸m))⟩;have X:∀ c:Fin h × Bool,G.IsUniform ε_sr (e c) (e (c.1,!c.2))/\k<=(G.edgeDensity (e c) (e (c.1,!c.2)): Z):=by
  rintro ⟨i,b⟩;cases b
  {exact U i};{exact ⟨(U i).1.symm,by rw[jx];exact (U i).2⟩}
 have ha:∀ i:Fin l,d ⟨2*i.1,by omega⟩=x i:=fun i=>by
  simp only[d,zV,↓reduceIte];congr 1;exact pG (show (2*i.1)/2=i.1 by omega)
 have hb:∀ i:Fin l,d ⟨2*i.1+1,by omega⟩=y i:=fun i=>by
  simp only[d,show (2*i.1+1) % 2=1 by omega,one_ne_zero,↓reduceIte];congr 1;exact pG (show (2*i.1+1)/2=i.1 by omega)
 have h5:zF d:=(by intro s1 s2 h6;dsimp only[d] at h6;split_ifs at h6 with h1 h2;{have hm:s1.1/2=s2.1/2:=p4 Fin.val (J h6);exact pG (by omega)};{exact (p _ _ h6).elim};{exact (p _ _ h6.symm).elim};{have hm:s1.1/2=s2.1/2:=p4 Fin.val (K h6);exact pG (by omega)});have Y:∀ s,d s∉F∪uB a:=fun s=>by
  dsimp only[d];split_ifs <;> [exact (u _).1;exact (u _).2]
 have W:((2*l:ℕ): Z)<=(2*C:Z):=(by push_cast;exact_mod_cast (by omega:2*l<=2*C));obtain ⟨w,D,hi,hj,hc,h3⟩:=we e a E n A (by linarith) t h9 F M o d Y r ((qB W r.le).trans (H.trans (by linarith))) (W.trans L);let h4:Fs V:=F∪uB a;let R:Fs V:=univ.image d;let S:Fs V:=uB D;let Avoid:Fs V:=h4∪R∪S;have h0:(#S:Z)<=(2*C:Z)*f*(B:Z):=(by have h1:#S<=2*l*Nat.floor (f*(B:Z)):=card_biUnion_le.trans_eq (by rw[jj rfl (fun s _=>h3 s),jk,qs,qk,pb]);have hh:(#S:Z)<=(2*l:Z)*(Nat.floor (f*(B:Z)): Z):=(by exact_mod_cast h1);have h7:(2*l:Z)<=(2*C:Z):=(by simpa using W);exact (hh.trans (qG (kt (by positivity)) (by positivity))).trans ((qB h7 (by positivity)).trans_eq (by ring)));have T:(#R:Z)<=(2*C:Z):=(by have hh:(#R:Z)<=(2*l:Z):=(by exact_mod_cast (card_image_le.trans (by simp:#univ<=2*l)));linarith only[hh,show (2*l:Z)<=(2*C:Z) by simpa using W]);refine ⟨d,w,D,U,X,ha,hb,h5,Y,hi,hj,hc,h3,h0,T,?_,?_⟩;{intro c;have h8:Avoid∩e c⊆a c∪S∪R:=(by intro v hv;rcases ky hv with ⟨hr,he⟩;simp only[Avoid,h4,ps,pa] at hr;rcases hr with ((hu|⟨c',_,hg⟩)|hp)|hd;{exact (qP (o c) hu he).elim};{have ho:c'=c:=(by by_contra hne;exact qP (E hne) (n c' hg) he);exact jW _ (jW _ (ho▸hg))};{exact jG _ hp};{exact jW _ (jG _ hd)});exact (k8 h8).trans ((kl _ _).trans (zr (kl _ _) _))}
 {
  intro z hz;have h8:G.nb z∩(uB e\h4)⊆(G.nb z∩(uB e\Avoid))∪S∪R:=by
   intro v hv;rcases ky hv with ⟨hw,hs⟩;rcases kx hs with ⟨he,hf⟩;by_cases h1:v∈R;{exact jG _ h1};by_cases h2:v∈S;{exact jW _ (jG _ h2)}
   exact jW _ (jW _ (kg ⟨hw,kf ⟨he,by
    simp only[Avoid,ps,pO];exact ⟨⟨hf,h1⟩,h2⟩⟩⟩))
  have hq:(#(G.nb z∩(uB e\h4)): Z)<=(#(G.nb z∩(uB e\Avoid)): Z)+(#S:Z)+(#R:Z):=(by exact_mod_cast (k8 h8).trans ((kl _ _).trans (zr (kl _ _) _)));linarith only[hq,I z hz,h0,T]
 }
lemma wr {G:Sg V} [Dr G.Adj]
  {h r l Lmax Mstep epStep epBase:ℕ} (X:1<=l)
  (t e:Fin h × Bool->Fs V) (I:Fs V)
  (v:∀ c,e c⊆t c) (m:∀ c,Disjoint I (t c))
  (x y:Fin l->V) (n:Fin (2*l)->V)
  (O:∀ i:Fin l,n ⟨2*i.1,by omega⟩=x i)
  (Q:∀ i:Fin l,n ⟨2*i.1+1,by omega⟩=y i)
  (p:zF n)
  (H:∀ s,n s∉I∪uB e)
  (g:Fin (2*l)->Fin h × Bool) (D:Fin (2*l)->Fs V)
  (J:Pairwise fun s1 s2=>Disjoint (D s1) (D s2))
  (f:∀ s,D s⊆(G.nb (n s)∩t ((g s).1,!(g s).2)) \ ((I∪uB e)∪univ.image n))
  (d:Z) (K:Fs V->ℕ->Prop)
  (S:List V) (j:Fs V) (T:Fin h->ℕ)
  (R:x4 G S/\S.head?=some (x ⟨0,by omega⟩)/\S.getLast?=some (y ⟨0,by omega⟩))
  (w:j=S.tf\I)
  (u:j⊆uB t)
  (A:#j<=Mstep*Lmax*(r+h+1))
  (q:Disjoint j (((I∪uB e)∪univ.image n∪uB D) \ (uF (fun s:Fin (2*l)=>s.1< 2) |>.biUnion fun s=>insert (n s) (D s))))
  (B:∀ c,#(j∩t c)<=Nat.ceil d+4+4*T c.1)
  (L:∀ i:Fin h,T i<=2*Nat.floor d+epStep*1+epBase)
  (U:K j 1)
  (W:∀ (k:ℕ) (M:1 ≤ k) (N:k< l) (a:Fs V) (C:Fin h->ℕ),a⊆uB t->#a<=Mstep*Lmax*(r+h+k)->(∀ c,#(a∩t c)<=Nat.ceil d+4+4*C c.1)->(∀ i:Fin h,C i<=2*Nat.floor d+epStep*k+epBase)->K a k->let sk:Fin l:=⟨k,N⟩
   let idxX:Fin (2*l):=⟨2*k,by omega⟩
   let idxY:Fin (2*l):=⟨2*k+1,by omega⟩
   let Avoid:=(I∪uB e)∪univ.image n∪uB D
   x sk∉a->y sk∉a->
   D idxX⊆(G.nb (x sk)∩t ((g idxX).1,!(g idxX).2)) \
    (a∪(Avoid\(D idxX∪D idxY∪{x sk,y sk}))∪∅)->
   D idxY⊆(G.nb (y sk)∩t ((g idxY).1,!(g idxY).2)) \
    (a∪(Avoid\(D idxX∪D idxY∪{x sk,y sk}))∪∅)->
   ∃ (E:List V) (F:Fin h->ℕ),
    x4 G E/\E.head?=some (x sk)/\E.getLast?=some (y sk)/\
    E.length<=Mstep*Lmax/\
    Disjoint E.tf (a∪(Avoid\(D idxX∪D idxY∪{x sk,y sk}))∪∅)/\
    E.tf⊆uB t/\
    (∀ c,#((a∪E.tf)∩t c)<=Nat.ceil d+4+4*F c.1)/\
    (∀ i:Fin h,F i<=2*Nat.floor d+epStep*(k+1)+epBase)/\
    K (a∪E.tf) (k+1)):
  ∃ (P:Fin l->List V) (o:Fs V),
   P ⟨0,by omega⟩=S/\
   (∀ s,x4 G (P s)/\(P s).head?=some (x s)/\(P s).getLast?=some (y s))/\
   Pairwise (fun s1 s2=>Disjoint (P s1).tf (P s2).tf)/\
   (∀ i:Fin h,∀ b:Bool,(uB fun s=>(P s).tf)∩t (i,b)=o∩t (i,b))/\
   (∀ c:Fin h × Bool,Disjoint (uB fun s=>(P s).tf) (e c))/\
   K o l:=by
 let Avoid:=(I∪uB e)∪univ.image n∪uB D;let hg:ℕ->Fs V:=fun k=> Avoid\(uF (fun s:Fin (2*l)=>s.1< 2*k) |>.biUnion fun s=>insert (n s) (D s));have hv:∀ (k:ℕ) (M:1 ≤ k) (N:k ≤ l),∃ (Pk:Fin k->List V) (a:Fs V) (C:Fin h->ℕ),Pk ⟨0,by omega⟩=S/\
    (∀ s:Fin k,x4 G (Pk s)/\(Pk s).head?=some (x ⟨s.1,by omega⟩)/\
     (Pk s).getLast?=some (y ⟨s.1,by omega⟩))/\
    Pairwise (fun s1 s2:Fin k=>Disjoint (Pk s1).tf (Pk s2).tf)/\
    a=(uB fun s:Fin k=>(Pk s).tf)\I/\
    a⊆uB t/\
    #a<=Mstep*Lmax*(r+h+k)/\
    Disjoint a (hg k)/\
    (∀ c,#(a∩t c)<=Nat.ceil d+4+4*C c.1)/\
    (∀ i:Fin h,C i<=2*Nat.floor d+epStep*k+epBase)/\
    K a k:=by
  intro k M N
  induction k,M using Nat.le_induction with
  | base=>
   refine ⟨fun _=>S,j,T,rfl,
    fun s=>by have hs:(⟨s.1,by omega⟩:Fin l)=⟨0,by omega⟩:=pG (show s.1=0 by omega);rw[hs];exact R,
    fun s1 s2 hne=>(hne (pG (by omega))).elim,
    by rw[w];congr 1;ext z;simp only[pa,pz,p5];exact ⟨fun h=>⟨⟨0,by omega⟩,h⟩,fun ⟨_,h⟩=>h⟩,
    u,A,q,B,L,U⟩
  | succ k M ih=>
   obtain ⟨Pk,a,C,hW,hy,hB,h3,h9,hC,Y,hE,hu,hM⟩:=ih (by omega);let sk:Fin l:=⟨k,N⟩;let idxX:Fin (2*l):=⟨2*k,by omega⟩;let idxY:Fin (2*l):=⟨2*k+1,by omega⟩;have hn:n idxX=x sk:=O sk;have ho:n idxY=y sk:=Q sk;have h4:∀ z,(z=x sk\/z=y sk\/z∈D idxX\/z∈D idxY)->z∈hg k:=(by intro z hz;refine kf ⟨?_,?_⟩;{rcases hz with rfl|rfl|hD|hD;{exact jW _ (jG _ (ki ⟨idxX,pz _,hn⟩))};{exact jW _ (jG _ (ki ⟨idxY,pz _,ho⟩))};{exact jG _ (jC ⟨idxX,pz _,hD⟩)};{exact jG _ (jC ⟨idxY,pz _,hD⟩)}};{intro hS;rcases jT hS with ⟨s,hs,hT⟩;have a9:s.1< 2*k:=(kh hs).2;rcases mem_insert.mp hT with rfl|hzDs;{rcases hz with h1|h1|hD|hD;{have:=p4 Fin.val (p (h1.trans hn.symm));dsimp only[idxX] at this;omega};{have:=p4 Fin.val (p (h1.trans ho.symm));dsimp only[idxY] at this;omega};{exact (kx (f idxX hD)).2 (jG _ (ki ⟨s,pz _,rfl⟩))};{exact (kx (f idxY hD)).2 (jG _ (ki ⟨s,pz _,rfl⟩))}};{rcases hz with rfl|rfl|hD|hD;{exact (kx (f s hzDs)).2 (jG _ (ki ⟨idxX,pz _,hn⟩))};{exact (kx (f s hzDs)).2 (jG _ (ki ⟨idxY,pz _,ho⟩))};{exact qP (J (by intro h;have:=p4 Fin.val h;dsimp only[idxX] at this;omega)) hzDs hD};{exact qP (J (by intro h;have:=p4 Fin.val h;dsimp only[idxY] at this;omega)) hzDs hD}}});have hp:x sk∉a:=fun h=>qP Y h (h4 _ (pK rfl));have hq:y sk∉a:=fun h=>qP Y h (h4 _ (pL (pK rfl)));have hr:D idxX⊆(G.nb (x sk)∩t ((g idxX).1,!(g idxX).2)) \ (a∪(Avoid\(D idxX∪D idxY∪{x sk,y sk}))∪∅):=(by intro z hz;have h1:=f idxX hz;rw[hn] at h1;refine kf ⟨(kx h1).1,?_⟩;simp only[pf,ps,pq,pO];exact ⟨fun hU=>qP Y hU (h4 z (pL (pL (pK hz)))),fun ⟨_,hN⟩=>hN.1.1 hz⟩);have ht:D idxY⊆(G.nb (y sk)∩t ((g idxY).1,!(g idxY).2)) \ (a∪(Avoid\(D idxX∪D idxY∪{x sk,y sk}))∪∅):=(by intro z hz;have h1:=f idxY hz;rw[ho] at h1;refine kf ⟨(kx h1).1,?_⟩;simp only[pf,ps,pq,pO];exact ⟨fun hU=>qP Y hU (h4 z (pL (pL (pL hz)))),fun ⟨_,hN⟩=>hN.1.2 hz⟩);obtain ⟨E,F,hF,hi,hj,hX,h7,ha,hG,hk,hO⟩:=W k M N a C h9 hC hE hu hM hp hq hr ht;have h5:Disjoint E.tf a:=z2 (subset_union_left.trans jd) h7;have h0:Disjoint E.tf I:=(by rw[zo];intro z hz hd;rcases jT (ha hz) with ⟨c,_,a4⟩;exact qP (m c) hd a4);let hc:Fin (k+1)->List V:=fun s=>if hs:s.1< k then Pk ⟨s.1,hs⟩ else E
   refine ⟨hc,a∪E.tf,F,by simp[hc,show 0< k by omega,hW],?_,?_,?_,
    k6 h9 ha,
    by
      have h1:=(kl a E.tf).trans (zy (qi E) _);have aa:Mstep*Lmax*(r+h+(k+1))=Mstep*Lmax*(r+h+k)+Mstep*Lmax:=(by ring);omega,
    ?_,hG,hk,hO⟩
   {intro s;dsimp only[hc];split_ifs with hs;{exact hy ⟨s.1,hs⟩};{have a0:(⟨s.1,by omega⟩:Fin l)=sk:=pG (by dsimp only[sk];omega);rw[a0];exact ⟨hF,hi,hj⟩}};{intro s1 s2 hne;dsimp only[hc];split_ifs with h1 h2 h2;{exact hB (show (⟨s1.1,h1⟩:Fin k)≠⟨s2.1,h2⟩ from fun h=>hne (pG (by simpa using p4 Fin.val h)))};{rw[zo];intro z hI hJ;by_cases hd:z∈I;{exact qP h0 hJ hd};{exact qP h5 hJ (h3.symm▸kf ⟨jC ⟨⟨s1.1,h1⟩,pz _,hI⟩,hd⟩)}};{rw[zo];intro z hI hJ;by_cases hd:z∈I;{exact qP h0 hI hd};{exact qP h5 hI (h3.symm▸kf ⟨jC ⟨⟨s2.1,h2⟩,pz _,hJ⟩,hd⟩)}};{exact (hne (pG (by omega))).elim}};{ext z;simp only[ps,h3,pq,pa,pz,p5];constructor;{rintro (⟨⟨s,hs⟩,hf⟩|hY);{exact ⟨⟨⟨s.1,by omega⟩,by simp[hc,s.2,hs]⟩,hf⟩};{exact ⟨⟨⟨k,by omega⟩,by simp[hc,hY]⟩,fun hV=>qP h0 hY hV⟩}};{rintro ⟨⟨s,hs⟩,hf⟩;dsimp only[hc] at hs;split_ifs at hs with a7;{exact pK ⟨⟨⟨s.1,a7⟩,hs⟩,hf⟩};{exact pL hs}}};{refine qT ⟨z2 (sdiff_subset_sdiff pm (qv _ fun s hs=> jS ⟨pz _,by have:=(kh hs).2;omega⟩)) Y,?_⟩;rw[zo];intro z a2 a3;rcases kx a3 with ⟨hA,hh⟩;refine qP h7 a2 (jW _ (jG _ (kf ⟨hA,?_⟩)));intro hm;simp only[ps,pl,km] at hm;rcases hm with (a5|a6)|rfl|rfl;{exact hh (jC ⟨idxX,jS ⟨pz _,by dsimp only[idxX];omega⟩,je a5⟩)};{exact hh (jC ⟨idxY,jS ⟨pz _,by dsimp only[idxY];omega⟩,je a6⟩)};{exact hh (jC ⟨idxX,jS ⟨pz _,by dsimp only[idxX];omega⟩,hn▸jF _ _⟩)};{exact hh (jC ⟨idxY,jS ⟨pz _,by dsimp only[idxY];omega⟩,ho▸jF _ _⟩)}}
 obtain ⟨P,o,_,hH,hP,hQ,h6,_,_,hl,_,_,hR⟩:=hv l X pP;refine ⟨P,o,hH,fun s=>by simpa using hP s,hQ,?_,?_,hR⟩;{intro i b;rw[h6];ext z;simp only[pr,pq];exact ⟨fun ⟨h1,h2⟩=>⟨⟨h1,fun hV=>qP (m (i,b)) hV h2⟩,h2⟩,fun ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩⟩};{intro c;rw[zo];intro z hz hK;have hw:z∉I:=fun hV=>qP (m c) hV (v c hK);have a1:z∈o:=h6.symm▸kf ⟨hz,hw⟩;refine qP hl a1 (kf ⟨jW _ (jW _ (jG _ (jC ⟨c,pz c,hK⟩))),?_⟩);intro hS;rcases jT hS with ⟨s,_,hT⟩;rcases mem_insert.mp hT with rfl|hzD;{exact H s (jG _ (jC ⟨c,pz c,hK⟩))};{exact (kx (f s hzD)).2 (jW _ (jG _ (jC ⟨c,pz c,hK⟩)))}}
lemma ws {a:Type*}[De a](s:Fs a)(x:a): #s<=#(s.erase x)+1:=by
 by_cases h:x∈s;{rw[zG h]};{rw[zK h];omega}
lemma wt {a:Type*}[De a](x:a)(s t:Fs a): #(insert x s∩t)<=#(s∩t)+1:=by
 have b:insert x s∩t⊆(s∩t)∪{x}:=fun v hv=>by
  rcases ky hv with ⟨d,e⟩;rcases mem_insert.mp d with rfl|h1';{exact jG _ (zH _)};{exact jW _ (kg ⟨h1',e⟩)}
 exact (k8 b).trans ((kl _ _).trans (by rw[jU]))
lemma wu {ι:Type*} [Ft ι] {Cl:ι->Fs V} {V0 s:Fs V}
  (hV0:∀ c,Disjoint V0 (Cl c)) (hs:s⊆uB Cl): Disjoint s V0:=
 Finset.disjoint_left.mpr fun _ hv hvV=>
  let ⟨c,_,hvc⟩:=jT (hs hv);qP (hV0 c) hvV hvc
lemma wv {U Q C:Fs V}(a:Disjoint Q U): #((U∪Q)∩C)=#(U∩C)+#(Q∩C):=by
 rw[qF];exact ze (ke jc jc a.symm)
lemma ww (U A E C:Fs V): #((U∪A∪E)∩C)<=#(U∩C)+#(A∩C)+#E:=by
 have a:(U∪A∪E)∩C⊆(U∩C)∪(A∩C)∪E:=fun z hz=>by
  rcases ky hz with ⟨b,d⟩;simp only[ps] at b;rcases b with (e|f)|g;{exact jW _ (jW _ (kg ⟨e,d⟩))};{exact jW _ (jG _ (kg ⟨f,d⟩))};{exact jG _ g}
 exact (k8 a).trans ((kl _ _).trans (zr (kl _ _) _))
lemma wx {h K:ℕ}{a:Z}(e:Fin h × Bool->Fs V)(d:0<=a)(k:4*(K:Z)+5<=a)(b:Fs V)(j:Fin h->ℕ)(f:∀ c,#(b∩e c)<=Nat.ceil a+4+4*j c.1)(g:∀ i,j i<=2*Nat.floor a+K)(c:Fin h × Bool): (#(b∩e c): Z)<=10*a:=by
 have n:#(b∩e c)<=Nat.ceil a+4+4*(2*Nat.floor a+K):=(f c).trans (zy (zz 4 (g c.1)) _);have l:(#(b∩e c): Z)<=(Nat.ceil a:Z)+4+4*(2*(Nat.floor a:Z)+(K:Z)):=(by exact_mod_cast n);have m:=zx d;have hfl:=kt d;linarith
lemma wy {f g a d h i Q:Fs V}{l b m:V}(e:Disjoint Q (f∪(a\(h∪i∪{b,m}))∪g))(j:∀ v∈h,v∈a->v∈d∪{l})(k:∀ v∈i,v∉a)(n:b∈a->b∈d∪{l})(o:m∉a): Disjoint Q (a\(d∪{l})):=by
 rw[zo];intro v s t;rcases kx t with ⟨p,q⟩;refine qP e s (jW _ (jG _ (kf ⟨p,?_⟩)));intro r;simp only[ps,pl,km] at r;rcases r with (u|w)|rfl|rfl;{exact q (j v u p)};{exact k v w p};{exact q (n p)};{exact o p}
lemma wz {l:ℕ}(t:1<=l){b j a:Fs V}{f:Fin (2*l)->V}{D:Fin (2*l)->Fs V}{o n e:V}{d:Fs V}(q:f ⟨0,by omega⟩=o)(m:f ⟨1,by omega⟩=n)(g:Disjoint b (a\(D ⟨0,by omega⟩∪{o})))(i:Disjoint j (b∪(a\(d∪D ⟨1,by omega⟩∪{e,n}))∪∅))(r:∀ z∈d,z∉a)(u:e∉a): Disjoint (b∪j) (a \ (uF (fun s:Fin (2*l)=>s.1< 2) |>.biUnion fun s=>insert (f s) (D s))):=by
 rw[zo];intro z y A;rcases kx A with ⟨x,w⟩;have v:∀ (k:ℕ) (E:k< 2) (p:V),f ⟨k,by omega⟩=p->z∉D ⟨k,by omega⟩∪{p}:=(by intro k E p G h;refine w (jC ⟨⟨k,by omega⟩,jS ⟨pz _,E⟩,?_⟩);rcases k3 h with H|B;{exact je H};{rw[jt B,<- G];exact jF _ _});rcases k3 y with I|J;{exact qP g I (kf ⟨x,v 0 (by omega) o q⟩)};{refine qP i J (jW _ (jG _ (kf ⟨x,?_⟩)));intro F;simp only[ps,pl,km] at F;rcases F with (K|L)|C|C;{exact r z K x};{exact v 1 (by omega) n m (jW _ L)};{exact u (C▸x)};{exact v 1 (by omega) n m (jG _ (mem_singleton.mpr C))}}
set_option maxHeartbeats 1200000 in
lemma w3 {G:Sg V}[Dr G.Adj]{h o C A l:ℕ}(hf:0< h)(p:0< o)(hp:1<=l)(hx:l<=C)(d m:Fin h × Bool->Fs V)(e:∀ c,#(d c)=o)(B:Pairwise fun c1 c2=>Disjoint (d c1) (d c2))(J:∀ c,m c⊆d c)(F:Fs V)(hq:F∪uB d=univ)(q:∀ c,Disjoint F (d c))(R1:Sg (Fin h × Bool))[Dr R1.Adj]{ε_sr M β f θ O:Z}(n:0 < ε_sr)(N:0< M)(X:16*ε_sr<=M)(hr:0 < β)(hC:β<=1)(h6:ε_sr < β / 32)(R:0< f)(hD:0 < θ)(h7:0< O)(hl:θ<=min (M/16) (1/32))(I:∀ c,(#(m c): Z)<=θ*(o:Z))(hm:∀ i:Fin h,xw G ε_sr M (d (i,false)) (d (i,true)))(h8:∀ c1 c2,R1.Adj c1 c2->G.IsUniform ε_sr (d c1) (d c2)/\M<=(G.edgeDensity (d c1) (d c2): Z))(hn:yv (xU R1) A)(ho:(#F:Z)<=f*(2*(h:Z))*(o:Z))(Y:(4*((2*h/(A-A/2+1)+2:ℕ): Z)+10)<=ε_sr*(o:Z))(S:16*((2*h/(A-A/2+1)+2:ℕ): Z)*Real.sqrt f*(2*(h:Z))<=((A/2:ℕ): Z))(h5:((#F+h+C+1:ℕ): Z)<=2*f*(2*(h:Z))*(o:Z))(h9:(16*C+40:Z)<=Real.sqrt f*(o:Z))(T:4*Real.sqrt f*(2*(h:Z))+2<=β / 4*(2*(h:Z)))(g:12*Real.sqrt f<=min (β / 16) (1/16))(W:(2*C:Z)*O<=min (M/8) (1/8))(E:3*ε_sr*(o:Z)<=(Nat.floor (O*(o:Z)): Z))(hc:(2*C:Z)<=min (M/4) (1/32)*(o:Z))(hg:∀ z∈F,β / 2*(2*(h:Z)*(o:Z))<=(#(G.nb z∩(uB d\(F∪uB m))): Z) - (2*C:Z)*O*(o:Z)-(2*C:Z))(x y:Fin l->V)(hh:zF x)(hk:zF y)(H:∀ i j,x i≠y j)(hd:∀ i,x i∉F∪uB m/\y i∉F∪uB m): ∃ P:Fin l->List V,(∀ i,x4 G (P i)/\(P i).head?=some (x i)/\(P i).getLast?=some (y i))/\Pairwise (fun i j=>Disjoint (P i).tf (P j).tf)/\F⊆uB (fun i=>(P i).tf)/\(∀ i:Fin h,#(uB (fun r=>(P r).tf)∩d (i,false))=#(uB (fun r=>(P r).tf)∩d (i,true)))/\(∀ c:Fin h × Bool,Disjoint (uB fun r=>(P r).tf) (m c))/\(∀ j:Fin h,∃ u∈d (j,false),∃ w∈d (j,true),∃ pre suf:List V,P ⟨0,by omega⟩=pre++[u,w]++suf):=by
 have hI:(0:Z)< (o:Z):=jo p;set Lmax:ℕ:=2*h/(A-A/2+1)+2;set r:ℕ:=#F;set hH:Z:=Real.sqrt f*(o:Z);have ax:0< hH:=(by positivity);obtain ⟨cP,aC,D,ci,ao,bx,bz,cy,cz,bA,cQ,aU,aD,cA,bQ,bc,bd⟩:=wq p hx d m e B J F hq q N h7 (hl.trans (kX _ _)) I hm (W.trans (kX _ _)) (hc.trans (qB (kX _ _) hI.le)) hg x y hh hk H hd;let e4:Fs V:=F∪uB m;let bo:Fs V:=univ.image cP;let cH:Fs V:=uB D;let hG:Fs V:=e4∪bo∪cH;let cf:Fin r ≃ {v // v∈F}:=(qr (qn F)).symm;let b7:Fin r->V:=fun i=>(cf i).1;have aJ:∀ i,b7 i∈F:=fun i=>(cf i).2;have cm:zF b7:=fun i j hij=>cf.injective (kS hij);obtain ⟨af,ag,en,dg,dh,aE⟩:=wf d e B hG b7 hr R hf ho (by linarith) T (fun i=>bd (b7 i) (aJ i));have ap:∀ c:Fin h × Bool,(#(hG∩d c): Z)<=(3/16)*(o:Z):=fun c=>by
  have bF:(#(hG∩d c): Z)<=(#(m c): Z)+(#cH:Z)+(#bo:Z):=(by exact_mod_cast bc c);have h1:(#(m c): Z)<=(1/32)*(o:Z):=(I c).trans (qB (hl.trans (kD _ _)) hI.le);have h2:(#cH:Z)<=(1/8)*(o:Z):=cA.trans (qB (W.trans (kD _ _)) hI.le);have h3:(#bo:Z)<=(1/32)*(o:Z):=bQ.trans (hc.trans (qB (kD _ _) hI.le));linarith
 have aa:∀ (hE:Fs V) (ep:Fin h->ℕ),(∀ c:Fin h × Bool,#(hE∩d c)<=Nat.ceil hH+4+4*ep c.1)->(∀ i:Fin h,ep i<=2*Nat.floor hH+2*C+5)->∀ c:Fin h × Bool,(#(hE∩d c): Z)<=10*Real.sqrt f*(o:Z):=fun hE ep hup hep c=>by
  have h1:=wx (K:=2*C+5) d ax.le (by push_cast;dsimp only[hH];linarith only[h9,j3 (α:=Z) C]) hE ep hup (fun i=>by have:=hep i;omega) c;dsimp only[hH] at h1;linarith
 have aX:∀ (hE hK:Fs V) (ep:Fin h->ℕ) (a9:ℕ) (hN a6:Fin h × Bool) (aR aS:V) (Nu Nv:Fs V),hE⊆uB d->a9<=r+h+C+1->#hE<=4*Lmax*a9->(∀ c,#(hE∩d c)<=Nat.ceil hH+4+4*ep c.1)->(∀ i,ep i<=2*Nat.floor hH+2*C+5)->(#(hK): Z)<=2->aR∈d hN->aS∈d (a6.1,!a6.2)->aR≠aS->aR∉hE∪hK->aS∉hE∪hK->Nu⊆(G.nb aR∩d (hN.1,!hN.2))\(hE∪(hG\(Nu∪Nv∪{aR,aS}))∪hK)->Nv⊆(G.nb aS∩d a6)\(hE∪(hG\(Nu∪Nv∪{aR,aS}))∪hK)->2*ε_sr*(o:Z)<=(#Nu:Z)->2*ε_sr*(o:Z)<=(#Nv:Z)->∃ L:List V,x4 G L/\L.head?=some aR/\L.getLast?=some aS/\L.length<=4*Lmax/\Disjoint L.tf (hE∪(hG\(Nu∪Nv∪{aR,aS}))∪hK)/\L.tf⊆uB d/\(∀ i:Fin h,#(L.tf∩d (i,false))=#(L.tf∩d (i,true)))/\(∀ c:Fin h × Bool,#((hE∪L.tf)∩d c)<=Nat.ceil hH+4+4*(ep c.1+(if c.1=hN.1 then 1 else 0)+(if c.1=a6.1 then 1 else 0))):=(by intro hE hK ep a9 hN a6 aR aS Nu Nv ar e2 bT b1 hep eM hu_c hv_c huv hu_not hv_not hNu_sub hNv_sub hNu_c hNv_c;let bf:=uF fun c:Fin h × Bool=> hH<=(#(hE∩d c): Z)\/hH<=(#(hE∩d (c.1,!c.2)): Z);have co:#(bf \ {hN,a6})<=A/2:=(by have h1:(#bf:Z)<=2*(4*(Lmax:Z)*(2*f*(2*(h:Z))*(o:Z)))/hH:=(by refine wk d B hE ax ?_;have ha:(#hE:Z)<=4*(Lmax:Z)*(a9:Z):=(by exact_mod_cast bT);have hb:(a9:Z)<=2*f*(2*(h:Z))*(o:Z):=(j4 e2).trans h5;exact ha.trans (qG hb (by positivity)));have eD:=(z6 R.le).symm;have dJ:2*(4*(Lmax:Z)*(2*f*(2*(h:Z))*(o:Z)))/hH=16*(Lmax:Z)*Real.sqrt f*(2*(h:Z)):=(by dsimp only[hH];have eA:=(zW R).ne';field_simp;rw[kv R.le];ring);rw[dJ] at h1;have h2:(#(bf \ {hN,a6}): Z)<=(#bf:Z):=j4 (k8 kA);have h3:(#(bf \ {hN,a6}): Z)<=((A/2:ℕ): Z):=h2.trans (h1.trans S);exact_mod_cast h3);obtain ⟨Q,dT,dU,bR,bS,di,dj,cB⟩:=xW hn bf hN a6 co;have bG:Fc (Fin h × Bool)=2*h:=(by simp[pD]);rw[bG] at dj;let hW:=hE∪(hG\(Nu∪Nv∪{aR,aS}))∪hK;have bp:∀ c:Fin h × Bool,(#(hW∩d c): Z)<=(o:Z)/2:=(by intro c;have cI:#(hW∩d c)<=#(hE∩d c)+#(hG∩d c)+#hK:=(k8 (inter_subset_inter_right (union_subset_union_left (union_subset_union_right kA)))).trans (ww hE hG hK (d c));have bF:(#(hW∩d c): Z)<=(#(hE∩d c): Z)+(#(hG∩d c): Z)+(#hK:Z):=(by exact_mod_cast cI);have eE:=aa hE ep b1 hep c;have eF:10*Real.sqrt f*(o:Z)<=(1/16)*(o:Z):=qB (by linarith [g.trans (kD _ _),jr f]) hI.le;have eG:=ap c;have eH:(2:Z)<=(1/16)*(o:Z):=(by have h1:(40:Z)<=Real.sqrt f*(o:Z):=(by linarith [j3 (α:=Z) C]);have h2:Real.sqrt f<=1/16:=(by linarith [g.trans (kD _ _),jr f]);nlinarith);linarith);have cJ:aR∉hW:=(by intro h;simp only[hW,ps,pq] at h;rcases h with (h1|⟨_,h2⟩)|h3;{exact hu_not (jW _ h1)};{exact h2 (pL (jF _ _))};{exact hu_not (jG _ h3)});have cK:aS∉hW:=(by intro h;simp only[hW,ps,pq] at h;rcases h with (h1|⟨_,h2⟩)|h3;{exact hv_not (jW _ h1)};{exact h2 (pL (je (zH _)))};{exact hv_not (jG _ h3)});have bX:(4*Q.length+10:Z)<=ε_sr*(o:Z):=(by have:(4*Q.length+10:Z)<=(4*Lmax+10:Z):=(by exact_mod_cast (by omega:4*Q.length+10<=4*Lmax+10));dsimp only[Lmax] at this;linarith);obtain ⟨L,dV,cR,cS,eo,cT,dk,dl,dm⟩:=xV d e B n N X h8 ci Q dU di bX hW bp aR aS (fun c0 hc0=>by rw[bR] at hc0;cases Option.some.inj hc0;exact hu_c) (fun cl hcl=>by rw[bS] at hcl;cases Option.some.inj hcl;exact hv_c) cJ cK huv Nu Nv (fun c0 hc0=>by rw[bR] at hc0;cases Option.some.inj hc0;exact ⟨hNu_sub,hNu_c⟩) (fun cl hcl=>by rw[bS] at hcl;cases Option.some.inj hcl;exact ⟨hNv_sub,hNv_c⟩);refine ⟨L,dV,cR,cS,by omega,cT,?_,dk,?_⟩;{refine dm.trans ?_;intro z hz;rcases jT hz with ⟨c,_,ex⟩;rcases k3 ex with h|h;{exact jC ⟨c,pz c,h⟩};{exact jC ⟨(c.1,!c.2),pz _,h⟩}};{exact wj d hE L.tf Q hN a6 hH ep dT (fun z hz hforb=>cB z hz (jS ⟨pz z,hforb⟩)) dl b1});let x0:=x ⟨0,by omega⟩;let y0:=y ⟨0,by omega⟩;let a4:=aC ⟨0,by omega⟩;let hZ:=aC ⟨1,by omega⟩;let aY:=D ⟨0,by omega⟩;let bH:=D ⟨1,by omega⟩;have aT:cP ⟨0,by omega⟩=x0:=bx ⟨0,by omega⟩;have aj:cP ⟨1,by omega⟩=y0:=bz ⟨0,by omega⟩;have d7:x0∈d a4:=aT▸bA ⟨0,by omega⟩;have d8:y0∈d hZ:=aj▸bA ⟨1,by omega⟩;have bY:3*ε_sr*(o:Z)<=(#aY:Z):=(by rw[aD];exact E);have dK:3*ε_sr*(o:Z)<=(#bH:Z):=(by rw[aD];exact E);have cq:∀ t ≤ r+h,∃ (hJ:List V) (hE:Fs V) (ep:Fin h->ℕ) (hF:V) (hM:Fin h × Bool) (Nw:Fs V),(t=0->hJ=[]/\hE=∅/\hF=x0/\hM=a4/\Nw=aY)/\(0< t->x4 G hJ/\hJ.head?=some x0/\∃ d4,hJ.getLast?=some d4/\G.Adj d4 hF)/\hE=hJ.tf\F/\hE⊆uB d/\#hE<=4*Lmax*t/\Disjoint hE (hG\(aY∪{x0}))/\(∀ c,#(hE∩d c)<=Nat.ceil hH+4+4*ep c.1)/\(∀ i:Fin h,ep i<=(if 0< t/\a4.1=i then 1 else 0)+#(uF fun s:Fin r=>s.1< t/\(af s).1=i)+#(uF fun s:Fin r=>s.1+1< t/\(ag s).1=i)+(if r< t/\i.1< t-r then 1 else 0)+(if r+1< t/\i.1+1< t-r then 1 else 0))/\(∀ i:Fin h,#(hE∩d (i,false))=#(hE∩d (i,true)))/\(∀ s:Fin r,s.1< t->b7 s∈hJ)/\(∀ v∈hJ,v∈F->∃ s:Fin r,s.1< t/\b7 s=v)/\(∀ j:Fin h,r+j.1+1< t->∃ u∈d (j,false),∃ w∈d (j,true),∃ pre suf:List V,hJ=pre++[u,w]++suf)/\(∀ j:Fin h,t=r+j.1+1->∃ u∈d (j,false),hJ.getLast?=some u/\hF∈d (j,true))/\
    hF∈d hM/\
    hF∉hE/\
    (0< t->hF∉hG)/\
    (t=0->hM.1=a4.1)/\
    (∀ s:Fin r,t=s.1+1->hM=ag s)/\
    (∀ j:Fin h,t=r+j.1+1->hM=(j,true))/\
    Nw⊆(G.nb hF∩d (hM.1,!hM.2))\(hE∪(if t=0 then hG\(aY∪{x0}) else hG))/\
    3*ε_sr*(o:Z)<=(#Nw:Z):=by
  intro t ht
  induction t with
  | zero=>
   refine ⟨[],∅,fun _=>0,x0,a4,aY,fun _=>⟨rfl,rfl,rfl,rfl,rfl⟩,
    fun h0=>(kq 0 h0).elim,by simp,k7 _,by simp,z3 _,
    fun _=>by simp,fun _=>by simp,fun _=>by simp,
    fun _ h=>(jL _ h).elim,fun _ h=>by simp at h,fun _ h=>by omega,fun _ h=>by omega,
    d7,kC _,fun h0=>(kq 0 h0).elim,fun _=>rfl,
    fun _ h=>by omega,fun _ h=>by omega,?_,bY⟩
   simp only[↓reduceIte,empty_union];intro v hv;have h1:=aU ⟨0,by omega⟩ hv;rw[aT] at h1;refine kf ⟨(kx h1).1,fun hA=>?_⟩;exact (kx hA).2 (jW _ hv)
  | succ t ih=>
   obtain ⟨hJ,hE,ep,hF,hM,Nw,h0,cV,aO,ar,bT,aF,b1,aG,c9,aV,cC,au,av,ca,aH,aI,dn,dp,dq,ah,dW⟩:=ih (by omega);have aZ:∀ i:Fin h,ep i<=2*Nat.floor hH+2*C+5:=fun i=>by
    have h1:=wl af ag aE t i;have:=aG i;dsimp only[hH] at h1 ⊢;split_ifs at this <;> omega
   have ae:∀ c,(#(hE∩d c): Z)<=10*Real.sqrt f*(o:Z):=aa hE ep b1 aZ;have dD:∀ c,(#(hE∩d c): Z)<=β / 16*(o:Z):=fun c=> (ae c).trans (qB (by linarith [g.trans (kX _ _),jr f]) hI.le);have hO:∀ c,(#((hG∪(insert hF hE))∩d c): Z)<=(o:Z)/2:=fun c=>by
    have cI:#((hG∪insert hF hE)∩d c)<=#(hG∩d c)+#(hE∩d c)+1:=(by rw[qF];exact (kl _ _).trans (zy (wt hF hE (d c)) _));have bF:(#((hG∪insert hF hE)∩d c): Z)<=(#(hG∩d c): Z)+(#(hE∩d c): Z)+1:=(by exact_mod_cast cI);have h1:=ap c;have h2:(#(hE∩d c): Z)<=(1/16)*(o:Z):=(ae c).trans (qB (by linarith [g.trans (kD _ _),jr f]) hI.le);have h3:(1:Z)<=(1/16)*(o:Z):=(by have:(40:Z)<=Real.sqrt f*(o:Z):=(by linarith [j3 (α:=Z) C]);have:Real.sqrt f<=1/16:=(by linarith [g.trans (kD _ _),jr f]);nlinarith);linarith
   have bI:∀ (hV:Fin h × Bool),(∀ (ay:t< r),hV.1=(af ⟨t,ay⟩).1)->(∀ (ay:r ≤ t),hV.1=⟨t-r,by omega⟩)->∀ i:Fin h,ep i+(if i=hM.1 then 1 else 0)+(if i=hV.1 then 1 else 0)<=(if 0< t+1/\a4.1=i then 1 else 0)+#(uF fun s:Fin r=>s.1< t+1/\(af s).1=i)+#(uF fun s:Fin r=>s.1+1< t+1/\(ag s).1=i)+(if r< t+1/\i.1< t+1-r then 1 else 0)+(if r+1< t+1/\i.1+1< t+1-r then 1 else 0):=(by intro hV dw dx i;have es:=aG i;rw[wm af i t,wn ag i t];have ek : (if 0< t/\a4.1=i then 1 else 0)+(if r+1< t/\i.1+1< t-r then 1 else 0)+(if i=hM.1 then 1 else 0)<=(if 0< t+1/\a4.1=i then 1 else 0)+(if ay:0< t/\t-1< r then (if (ag ⟨t-1,ay.2⟩).1=i then 1 else 0) else 0)+(if r+1< t+1/\i.1+1< t+1-r then 1 else 0):=(by by_cases b8:t=0;{subst b8;rw[dn rfl];by_cases hi:i=a4.1 <;> simp[hi,pI]};{by_cases ay:t<=r;{have bZ:0< t/\t-1< r:=⟨z5 b8,by omega⟩;rw[dif_pos bZ,dp ⟨t-1,bZ.2⟩ (by simp;omega)];by_cases hi:i=(ag ⟨t-1,bZ.2⟩).1 <;> simp[hi,pI] <;> split_ifs <;> omega};{have hj:t-r-1< h:=(by omega);rw[dif_neg (by omega),dq ⟨t-r-1,hj⟩ (by simp;omega)];by_cases hi:i=⟨t-r-1,hj⟩;{rw[hi];simp only[↓reduceIte];split_ifs <;> omega};{simp only[hi,↓reduceIte];split_ifs <;> omega}}});have el : (if r< t/\i.1< t-r then 1 else 0)+(if i=hV.1 then 1 else 0)<=(if ay:t< r then (if (af ⟨t,ay⟩).1=i then 1 else 0) else 0)+(if r< t+1/\i.1< t+1-r then 1 else 0):=(by by_cases ay:t< r;{rw[dif_pos ay,dw ay];by_cases hi:i=(af ⟨t,ay⟩).1 <;> simp[hi,pI] <;> split_ifs <;> omega};{rw[dif_neg ay,dx (by omega)];by_cases hi:i=⟨t-r,by omega⟩;{rw[hi];simp only[↓reduceIte];split_ifs <;> omega};{simp only[hi,↓reduceIte];split_ifs <;> omega}});omega);have bJ:∀ (Qt:List V),x4 G Qt->Qt.head?=some hF->Disjoint Qt.tf hE->Disjoint Qt.tf F->x4 G (hJ++Qt)/\(hJ++Qt).head?=some x0/\(hJ++Qt).getLast?=Qt.getLast?/\(hJ++Qt).tf\F=hE∪Qt.tf:=fun Qt h1 h2 h3 h4=>wp (fun b8=>⟨(h0 b8).1,(h0 b8).2.2.1⟩) cV aO h1 h2 h3 h4;have bg:∀ (hK:Fs V) (hV:Fin h × Bool) (u0:V) (a3 az:Fs V),#hK<=2->u0∈d (hV.1,!hV.2)->hF≠u0->hF∉hE∪hK->u0∉hE∪hK->u0∉hG->a3⊆Nw->(∀ v∈a3,v∉hK)->az⊆G.nb u0∩(d hV\(hG∪insert hF hE))->(∀ v∈az,v∉hK)->2*ε_sr*(o:Z)<=(#a3:Z)->2*ε_sr*(o:Z)<=(#az:Z)->∃ Qt:List V,x4 G (hJ++Qt)/\(hJ++Qt).head?=some x0/\(hJ++Qt).getLast?=some u0/\(hJ++Qt).tf\F=hE∪Qt.tf/\Qt.head?=some hF/\Qt.length<=4*Lmax/\Disjoint Qt.tf hK/\Disjoint Qt.tf F/\Disjoint Qt.tf hE/\Qt.tf⊆uB d/\#(hE∪Qt.tf)<=4*Lmax*(t+1)/\Disjoint (hE∪Qt.tf) (hG\(aY∪{x0}))/\(∀ c,#((hE∪Qt.tf)∩d c)<=Nat.ceil hH+4+4*(ep c.1+(if c.1=hM.1 then 1 else 0)+(if c.1=hV.1 then 1 else 0)))/\(∀ i,#((hE∪Qt.tf)∩d (i,false))=#((hE∪Qt.tf)∩d (i,true)))/\(∀ v∈hJ++Qt,v∈F->∃ s:Fin r,s.1< t/\b7 s=v):=by
    intro hK hV u0 a3 az ec aB ed dy dz a7 bm dA bn dB ee ef;have dL:a3⊆(G.nb hF∩d (hM.1,!hM.2)) \ (hE∪(hG\(a3∪az∪{hF,u0}))∪hK):=fun v hv=>by
     have h1:=ah (bm hv);refine kf ⟨(kx h1).1,?_⟩;simp only[ps,pq,pO];exact ⟨⟨fun hU=>(kx h1).2 (jW _ hU),fun hA=>hA.2.1.1 hv⟩,dA v hv⟩
    have dM:az⊆(G.nb u0∩d hV) \ (hE∪(hG\(a3∪az∪{hF,u0}))∪hK):=fun v hv=>by
     rcases ky (bn hv) with ⟨cc,cd⟩;rcases kx cd with ⟨ce,ad⟩;refine kf ⟨kg ⟨cc,ce⟩,?_⟩;simp only[ps,pq,pO];exact ⟨⟨fun hU=>ad (jG _ (je hU)),fun hA=>ad (jW _ hA.1)⟩,dB v hv⟩
    obtain ⟨Qt,dr,ak,cD,b2,aP,hS,cX,al⟩:=aX hE hK ep t hM hV hF u0 a3 az ar (by omega) bT b1 aZ (by exact_mod_cast ec) ca aB ed dy dz dL dM ee ef;have aK:Disjoint Qt.tf (hG\(aY∪{x0})):=wy aP
       (fun v hv hvAv=>by
        have dN:=bm hv;by_cases b8:t=0;{rw[(h0 b8).2.2.2.2] at dN;exact jW _ dN}
        {have:=ah dN;simp only[b8,↓reduceIte] at this;exact ((kx this).2 (jG _ hvAv)).elim})
       (fun v hv hvAv=>(kx (ky (bn hv)).2).2 (jW _ hvAv))
       (fun hvAv=>by
        by_cases b8:t=0;{rw[(h0 b8).2.2.1];exact jG _ (zH _)}
        {exact (aI (by omega) hvAv).elim})
       a7
    have a1:Disjoint Qt.tf F:=wu q hS;have ab:Disjoint Qt.tf hE:=z2 (subset_union_left.trans jd) aP;obtain ⟨am,hT,hY,a8⟩:=bJ Qt dr ak ab a1
    refine ⟨Qt,am,hT,hY.trans cD,a8,ak,b2,z2 zJ aP,a1,ab,hS,?_,qT ⟨aF,aK⟩,al,
     fun i=>by rw[wv ab,wv ab,c9 i,cX i],
     fun v hv hvV0=>by
       rcases z9 hv with hP|hQ;{exact cC v hP hvV0}
       {exact (qP a1 (qc hQ) hvV0).elim}⟩
    have h1:#(hE∪Qt.tf)<=#hE+#(Qt.tf):=kl _ _;have h2:#(Qt.tf)<=Qt.length:=qi Qt;have h3:4*Lmax*(t+1)=4*Lmax*t+4*Lmax:=(by ring);omega
   by_cases ay:t< r
   {
    let s0:Fin r:=⟨t,ay⟩;let z0:=b7 s0;let cU:=af s0;let cW:=ag s0;have da:(#((insert hF hE)∩d cU): Z)<=β / 16*(o:Z):=(by have e5:(#(insert hF hE∩d cU): Z)<=(#(hE∩d cU): Z)+1:=(by exact_mod_cast wt hF hE (d cU));have eI:=ae cU;have h2:(1:Z)<=2*Real.sqrt f*(o:Z):=(by linarith [j3 (α:=Z) C]);have h3:12*Real.sqrt f*(o:Z)<=β / 16*(o:Z):=qB (g.trans (kX _ _)) hI.le;linarith);obtain ⟨u0,be,cg⟩:=wg n N X h6 (e cU) (e (cU.1,!cU.2)) p (ao cU) (dg s0) da (hO _);have dO:G.Adj z0 u0:=(qb G z0 u0).mp (ky (kx be).1).1;have db:u0∈d cU:=(ky (kx be).1).2;have a7:u0∉hG:=fun h=>(kx be).2 (jW _ h);have aL:u0∉hE:=fun h=>(kx be).2 (jG _ (je h));have aM:hF≠u0:=fun h=>(kx be).2 (jG _ (h▸jF _ _));let az:=G.nb u0∩(d (cU.1,!cU.2)\(hG∪insert hF hE));obtain ⟨Qt,am,hT,hY,a8,_,_,_,a1,_,hS,ai,b3,al,bB,hX⟩:=bg ∅ (cU.1,!cU.2) u0 Nw az (by simp) (by simpa using db) aM (by simpa using aH) (by simpa using aL) a7 pm (fun _ _=>kC _) pm (fun _ _=>kC _) (by linarith [pH n hI]) (by linarith [pH n hI]);let hL:=hE∪Qt.tf;have c3:z0∉hJ++Qt:=fun eg=>by
     obtain ⟨s',cb,b4⟩:=hX z0 eg (aJ s0);have:s'=s0:=cm b4;subst this;dsimp[s0] at cb;omega
    let a5:=hJ++Qt++[z0];let cr:Fin h->ℕ:=fun i=>ep i+(if i=hM.1 then 1 else 0)+(if i=(cU.1,!cU.2).1 then 1 else 0);have bL:=bI (cU.1,!cU.2) (fun _=>rfl) (fun eO=>by omega);have bM:∀ i:Fin h,cr i<=2*Nat.floor hH+2*C+5:=fun i=>by
     have h1:=wl af ag aE (t+1) i;have h2:cr i<=_:=bL i;have eJ:(if 0< t+1/\a4.1=i then 1 else 0)<=1:=(by split_ifs <;> omega);have eK:(if r< t+1/\i.1< t+1-r then 1 else 0)<=1:=(by split_ifs <;> omega);have eL:(if r+1< t+1/\i.1+1< t+1-r then 1 else 0)<=1:=(by split_ifs <;> omega);dsimp only[hH] at h1 ⊢;omega
    have an:∀ c,(#(hL∩d c): Z)<=10*Real.sqrt f*(o:Z):=aa hL cr al bM;have b9:∀ c,(#(hL∩d c): Z)<=β / 16*(o:Z):=fun c=> (an c).trans (qB (by linarith [g.trans (kX _ _),jr f]) hI.le);have aA:∀ c,(#((hG∪hL)∩d c): Z)<=(o:Z)/2:=fun c=>by
     rw[qF];have bF:(#(hG∩d c∪hL∩d c): Z)<=(#(hG∩d c): Z)+(#(hL∩d c): Z):=(by exact_mod_cast kl _ _);have h1:=ap c;have h2:(#(hL∩d c): Z)<=(1/16)*(o:Z):=(an c).trans (qB (by linarith [g.trans (kD _ _),jr f]) hI.le);linarith
    obtain ⟨w0,bC,bu⟩:=wg n N X h6 (e cW) (e (cW.1,!cW.2)) p (ao cW) (dh s0) (b9 cW) (aA _);have dP:G.Adj z0 w0:=(qb G z0 w0).mp (ky (kx bC).1).1;have dc:w0∈d cW:=(ky (kx bC).1).2;have aN:w0∉hG:=fun h=>(kx bC).2 (jW _ h);have c4:w0∉hL:=fun h=>(kx bC).2 (jG _ h);let c5:=G.nb w0∩(d (cW.1,!cW.2)\(hG∪hL));have c6:x4 G a5:=
     ⟨by
        dsimp only[a5];rw[zY]
        exact ⟨am.1,zt z0,fun a ha b hb heq=>by
         simp only[zB] at hb;subst hb;exact c3 (heq▸ha)⟩,
      x6 am.2 (by simp[yt]) hY rfl dO.symm⟩
    have bq:a5.head?=some x0:=(by dsimp only[a5];have et:hJ++Qt≠[]:=(by intro h;rw[h] at hT;simp at hT);rw[q8 _ et,hT]);have br:hL=a5.tf\F:=(by dsimp only[a5,hL];rw[qf,union_sdiff_distrib,a8,qg,qh,jH,sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr (aJ s0)),pf])
    refine ⟨a5,hL,cr,w0,cW,c5,fun h=>by omega,
     fun _=>⟨c6,bq,z0,by simp[a5],dP⟩,
     br,k6 ar hS,ai,b3,al,bL,bB,
     ?_,?_,fun _ hj=>by omega,fun _ hj=>by omega,dc,c4,fun _=>aN,
     fun h=>by omega,fun s hs=>by have:s=s0:=pG (show s.1=t by omega);subst this;rfl,
     fun _ hj=>by omega,?_,bu⟩
    {intro s hs;dsimp only[a5];by_cases eu:s.1< t;{exact zu _ (zu _ (aV s eu))};{have e6:s=s0:=pG (show s.1=t by omega);subst e6;exact zg _ (List.mem_singleton_self _)}};{intro v hv hvV0;dsimp only[a5] at hv;rcases z9 hv with ey|hz;{obtain ⟨s',cb,b4⟩:=hX v ey hvV0;exact ⟨s',by omega,b4⟩};{rw[zB] at hz;subst hz;exact ⟨s0,by dsimp[s0];omega,rfl⟩}};{simp only[jq,↓reduceIte];intro v hv;rcases ky hv with ⟨cc,cd⟩;rcases kx cd with ⟨ce,ad⟩;exact kf ⟨kg ⟨cc,ce⟩,by rw[pi];exact ad⟩}
   }
   {
    let j0:Fin h:=⟨t-r,by omega⟩;obtain ⟨u0,be,w0,bC,dX,e9,ea⟩:=wh n N X (e (j0,false)) (e (j0,true)) p (ci j0) (hO (j0,false)) (hO (j0,true));have aB:u0∈d (j0,false):=(kx be).1;have bt:w0∈d (j0,true):=(kx bC).1;have a7:u0∉hG:=fun h=>(kx be).2 (jW _ h);have aL:u0∉hE:=fun h=>(kx be).2 (jG _ (je h));have aM:hF≠u0:=fun h=>(kx be).2 (jG _ (h▸jF _ _));have aN:w0∉hG:=fun h=>(kx bC).2 (jW _ h);have cs:w0∉hE:=fun h=>(kx bC).2 (jG _ (je h));have ct:hF≠w0:=fun h=>(kx bC).2 (jG _ (h▸jF _ _));have c7:u0≠w0:=fun h=>qP (B (by simp)) aB (h▸bt);let az:=(G.nb u0∩(d (j0,true)\(hG∪insert hF hE))).erase w0;let dQ:=Nw.erase w0;have eB:(1:Z)<=ε_sr*(o:Z):=(by linarith [Y,j3 (α:=Z) Lmax]);have cg:2*ε_sr*(o:Z)<=(#az:Z):=(by have e5:(#(G.nb u0∩(d (j0,true)\(hG∪insert hF hE))): Z)<=(#az:Z)+1:=(by exact_mod_cast ws _ w0);linarith);have dd:2*ε_sr*(o:Z)<=(#dQ:Z):=(by have e5:(#Nw:Z)<=(#dQ:Z)+1:=(by exact_mod_cast ws Nw w0);linarith);obtain ⟨Qt,am,hT,hY,a8,ak,b2,bU,_,_,hS,ai,b3,al,bB,hX⟩:=bg {w0} (j0,true) u0 dQ az (by simp) (by simpa using aB) aM (by simp only[ps,km,pO];exact ⟨aH,ct⟩) (by simp only[ps,km,pO];exact ⟨aL,c7⟩) a7 (kB _ _) (fun v hv h=>jI hv (jt h)) (kB _ _) (fun v hv h=>jI hv (jt h)) dd cg;have cu:w0∉Qt.tf:=fun h=>qP bU h (zH _);let hL:=hE∪Qt.tf;let cr:Fin h->ℕ:=fun i=>ep i+(if i=hM.1 then 1 else 0)+(if i=(j0,true).1 then 1 else 0);let c5:=G.nb w0∩(d (j0,false)\(hG∪hL));have bu:3*ε_sr*(o:Z)<=(#c5:Z):=by
     have e7:G.nb w0∩(d (j0,false)\(hG∪insert hF hE))⊆c5∪Qt.tf:=by
       intro v hv;rcases ky hv with ⟨cc,cd⟩;rcases kx cd with ⟨ce,ad⟩;by_cases hQ:v∈Qt.tf;{exact jG _ hQ}
       {
        exact jW _ (kg ⟨cc,kf ⟨ce,by
         simp only[hL,ps,pO]
         exact ⟨fun hA=>ad (jW _ hA),fun hU=>ad (jG _ (je hU)),hQ⟩⟩⟩)
       }
     have cI:#(G.nb w0∩(d (j0,false)\(hG∪insert hF hE)))<=#c5+#(Qt.tf):=(k8 e7).trans (kl _ _);have de:#(Qt.tf)<=4*Lmax:=(qi Qt).trans b2;have bF:(#(G.nb w0∩(d (j0,false)\(hG∪insert hF hE))): Z)<=(#c5:Z)+(4*Lmax:Z):=(by exact_mod_cast (cI.trans (zy de _)));linarith
    refine ⟨hJ++Qt,hL,cr,w0,(j0,true),c5,fun h=>by omega,
     fun _=>⟨am,hT,u0,hY,dX⟩,
     a8.symm,k6 ar hS,ai,b3,
     al,bI (j0,true) (fun eP=>by omega) (fun _=>rfl),bB,
     fun s _=>zu _ (aV s (by omega)),
     fun v hv hvV0=>by obtain ⟨s',cb,b4⟩:=hX v hv hvV0;exact ⟨s',by omega,b4⟩,
     ?_,fun j hj=>by have cL:j=j0:=pG (show j.1=t-r by omega);subst cL;exact ⟨u0,aB,hY,bt⟩,
     bt,by simp only[hL,ps,pO];exact ⟨cs,cu⟩,
     fun _=>aN,fun h=>by omega,fun s hs=>by omega,
     fun j hj=>by have cL:j=j0:=pG (show j.1=t-r by omega);subst cL;rfl,?_,bu⟩
    {intro j hj;by_cases cM:r+j.1+1< t;{obtain ⟨u,hu,w,hw,pre,suf,cY⟩:=au j cM;exact ⟨u,hu,w,hw,pre,suf++Qt,by rw[cY];simp[zZ]⟩};{obtain ⟨u,hu,bD,bE⟩:=av j (by omega);obtain ⟨pre,suf,dZ⟩:=wo bD ak;exact ⟨u,hu,hF,bE,pre,suf,dZ⟩}};{simp only[jq,↓reduceIte];intro v hv;rcases ky hv with ⟨cc,cd⟩;rcases kx cd with ⟨ce,ad⟩;exact kf ⟨kg ⟨cc,ce⟩,by rw[pi];exact ad⟩}
   }
 obtain ⟨hJ,hE,ep,hF,hM,Nw,_,cV,aO,ar,bT,aF,b1,aG,c9,aV,_,au,av,ca,aH,aI,_,_,_,ah,dW⟩:=cq (r+h) pP;have bN:0< r+h:=(by omega);have bO:∀ i:Fin h,ep i<=2*Nat.floor hH+2*C+5:=fun i=>by
  have h1:=wl af ag aE (r+h) i;have:=aG i;dsimp only[hH] at h1 ⊢;split_ifs at this <;> omega
 have cv:y0∉hE:=fun h=>
  qP aF h (kf ⟨jW _ (jG _ (ki ⟨⟨1,by omega⟩,pz _,aj⟩)),
   by
    simp only[ps,km,pO];refine ⟨fun ez=>?_,(H ⟨0,by omega⟩ ⟨0,by omega⟩).symm⟩;have h1:=aU ⟨0,by omega⟩ ez
    exact (kx h1).2 (jG _ (ki ⟨⟨1,by omega⟩,pz _,aj⟩))⟩)
 have cw:hF≠y0:=fun h=> aI bN (h▸jW _ (jG _ (ki ⟨⟨1,by omega⟩,pz _,aj⟩)));have bv:Nw⊆(G.nb hF∩d (hM.1,!hM.2)) \ (hE∪(hG\(Nw∪bH∪{hF,y0}))∪∅):=(by intro v hv;have h1:=ah hv;simp only[show r+h≠0 by omega,↓reduceIte] at h1;refine kf ⟨(kx h1).1,?_⟩;simp only[ps,pq,kC,p7,pO];exact ⟨fun hU=>(kx h1).2 (jW _ hU),fun hA=>(kx h1).2 (jG _ hA.1)⟩);have ba:bH⊆(G.nb y0∩d (hZ.1,!hZ.2)) \ (hE∪(hG\(Nw∪bH∪{hF,y0}))∪∅):=by
  intro v hv;have h1:=aU ⟨1,by omega⟩ hv;rw[aj] at h1;refine kf ⟨(kx h1).1,?_⟩;simp only[ps,pq,kC,p7,pO]
  refine ⟨fun hU=>qP aF hU (kf ⟨jG _ (jC ⟨⟨1,by omega⟩,pz _,hv⟩),?_⟩),
   fun hA=>hA.2.1.2 hv⟩
  simp only[ps,km,pO]
  refine ⟨fun eh=>qP (cQ (by simp:(⟨0,by omega⟩:Fin (2*l))≠⟨1,by omega⟩)) eh hv,
   fun ei=>(kx h1).2 (jG _ (ei▸ki ⟨⟨0,by omega⟩,pz _,aT⟩))⟩
 have c8:y0∈d ((hZ.1,!hZ.2).1,!(hZ.1,!hZ.2).2):=(by simpa using d8);obtain ⟨b5,ds,bi,cE,eb,bj,b6,cZ,dt⟩:=aX hE ∅ ep (r+h) hM (hZ.1,!hZ.2) hF y0 Nw bH ar (by omega) bT b1 bO (by simp) ca c8 cw (by simpa using aH) (by simpa using cv) bv ba (by linarith [pH n hI]) (by linarith [pH n hI]);have bP:=wu q b6;have aq:Disjoint b5.tf hE:=z2 (subset_union_left.trans jd) bj;let P0:List V:=hJ++b5;let bw:=hE∪b5.tf;have a2:=wp (t:=r+h) (fun h=>by omega) cV aO ds bi aq bP;have df:x4 G P0/\P0.head?=some x0/\P0.getLast?=some y0:=⟨a2.1,a2.2.1,a2.2.2.1.trans cE⟩;have cx:P0.tf\F=bw:=a2.2.2.2;have cN:∀ j:Fin h,∃ u∈d (j,false),∃ w∈d (j,true),∃ pre suf:List V,P0=pre++[u,w]++suf:=(by intro j;by_cases cM:r+j.1+1< r+h;{obtain ⟨u,hu,w,hw,pre,suf,cY⟩:=au j cM;exact ⟨u,hu,w,hw,pre,suf++b5,by dsimp only[P0];rw[cY];simp[zZ]⟩};{obtain ⟨u,hu,bD,bE⟩:=av j (by omega);obtain ⟨pre,suf,dZ⟩:=wo bD bi;exact ⟨u,hu,hF,bE,pre,suf,dZ⟩});let dS:Fin h->ℕ:=fun i=>ep i+(if i=hM.1 then 1 else 0)+(if i=(hZ.1,!hZ.2).1 then 1 else 0);have cO:∀ i:Fin h,dS i<=2*Nat.floor hH+2*1+3:=fun i=>by
  have h1:=wl af ag aE (r+h) i;have:=aG i;dsimp only[dS,hH] at h1 ⊢;split_ifs at this ⊢ <;> omega
 have bb:Disjoint bw (hG \ (uF (fun s:Fin (2*l)=>s.1< 2) |>.biUnion fun s=>insert (cP s) (D s))):=wz hp aT aj aF bj (fun v hv hvAv=>by have h1:=ah hv;simp only[show r+h≠0 by omega,↓reduceIte] at h1;exact (kx h1).2 (jG _ hvAv)) (aI bN);obtain ⟨P,ew,ck,e0,e1,bk,d0,bV⟩:=wr (r:=r) (Lmax:=Lmax) (Mstep:=4) (epStep:=2) (epBase:=3) hp d m F J q x y cP bx bz cy cz aC D cQ aU hH (fun U _=>∀ i:Fin h,#(U∩d (i,false))=#(U∩d (i,true))) P0 bw dS df cx.symm (k6 ar b6)
   (by
     dsimp only[bw];have h1:=(kl hE b5.tf).trans (zy (qi b5) _);have h3:4*Lmax*(r+h+1)=4*Lmax*(r+h)+4*Lmax:=(by ring)
     omega)
   bb dt cO
   (fun i=>by rw[wv aq,wv aq,c9 i,cZ i])
   (fun k hk1 hkl UsedK epK hUK_sub hUK_sz hUK_ep hepK_le hBalK hx_notU hy_notU hDx_sub hDy_sub=>by
    let sk:Fin l:=⟨k,hkl⟩;let ch:Fin (2*l):=⟨2*k,by omega⟩;let bh:Fin (2*l):=⟨2*k+1,by omega⟩;obtain ⟨Lk,du,cF,cG,d1,bl,d2,d3,dv⟩:=aX UsedK ∅ epK (r+h+k) (aC ch) ((aC bh).1,!(aC bh).2) (x sk) (y sk) (D ch) (D bh) hUK_sub (by omega) hUK_sz hUK_ep (fun i=>by have:=hepK_le i;omega) (by simp) (bx sk▸bA ch) (by simpa using (bz sk▸bA bh)) (H sk sk) (by simpa using hx_notU) (by simpa using hy_notU) hDx_sub hDy_sub (by rw[aD];linarith [E,pH n hI]) (by rw[aD];linarith [E,pH n hI]);have b0:Disjoint Lk.tf UsedK:=z2 (subset_union_left.trans jd) bl
    exact ⟨Lk,fun i=>epK i+(if i=(aC ch).1 then 1 else 0)+(if i=((aC bh).1,!(aC bh).2).1 then 1 else 0),du,cF,cG,d1,bl,d2,dv,
     fun i=>by dsimp only;have:=hepK_le i;split_ifs <;> omega,
     fun i=>by rw[wv b0,wv b0,hBalK i,d3 i]⟩)
 refine ⟨P,e0,e1,?_,fun i=>by rw[bk i false,bk i true,bV i],d0,
  fun j=>ck.symm▸cN j⟩
 intro z hz;let s0:Fin r:=cf.symm ⟨z,hz⟩;refine jC ⟨⟨0,by omega⟩,pz _,qc ?_⟩;rw[ck];exact zu _ ((by simp[b7,s0]: b7 s0=z)▸aV s0 (by omega))
lemma w4 {k m:ℕ}(a:Fin k->Fs V)(b:∀ i,#(a i)=m)(d:Pairwise fun i j=>Disjoint (a i) (a j)){f:Z}(e:(#(univ\uB a): Z)<=f*(Fc V:Z)): (1-f)*(Fc V:Z)<=(k:Z)*(m:Z):=by
 have l:#(uB a)=k*m:=(by rw[k9 (fun i _ j _ hij=>d hij),jj rfl (fun i _=>b i),jk,qs,qk,pb]);have h:k*m+#(univ\uB a)=Fc V:=(by rw[<- l,zw (kW _),qs];have:=qt (uB a);omega);have g:(k:Z)*(m:Z)+(#(univ\uB a): Z)=(Fc V:Z):=(by exact_mod_cast h);linarith
lemma w5 {G j:Sg V}[Dr G.Adj][Dr j.Adj](d:zN G){g d1 b:Z}(h:0< g)(l:0<=d1)(m:0<=b)(i:g*(Fc V:Z)<=(G.minDegree:Z))(a:Fs V)(k:(#a:Z)<=b*(Fc V:Z))(e:∀ v∉a,(G.degree v:Z)-(d1+b)*(Fc V:Z)<=(j.degree v:Z)): (1-(d1+2*b)/g)*(∑ v:V,(G.degree v:Z))<=∑ v:V,(j.degree v:Z):=by
 set n:Z:=(Fc V:Z);have q:0<=n:=j3 _;have w:∑ v:V,(G.degree v:Z)=n*(G.minDegree:Z):=by
  rw[jj rfl (fun v _=>by rw[yl d v]),
   jk,qs,kF]
 have p:g*n^2<=∑ v:V,(G.degree v:Z):=(by rw[w,sq];nlinarith only[i,q]);have z:∑ v∈univ\a,((G.degree v:Z)-(d1+b)*n)<=∑ v:V,(j.degree v:Z):=(zR fun v hv=>e v (kx hv).2).trans (qu (kW _) (fun _ _ _=>j3 _));have A:∑ v∈univ\a,(G.degree v:Z)=(∑ v:V,(G.degree v:Z)) - ∑ v∈a,(G.degree v:Z):=(by have u:=jl (qN:Disjoint (univ\a) a) (f:=fun v:V=>(G.degree v:Z));rw[zj (kW _)] at u;linarith);have r:∑ v∈a,(G.degree v:Z)<=(#a:Z)*n:=by
  calc
   ∑ v∈a,(G.degree v:Z)<=∑ D∈a,n:=zR fun v _=>by
    dsimp only[n];exact_mod_cast (G.degree_lt_card_verts v).le
   _=(#a:Z)*n:=by rw[jk,kF]
 have o:(#(univ\a): Z)<=n:=(by dsimp only[n];exact_mod_cast qt _);have s:∑ v∈univ\a,((G.degree v:Z)-(d1+b)*n)=(∑ v∈univ\a,(G.degree v:Z))-(#(univ\a): Z)*((d1+b)*n):=(by rw[qZ,jk,kF]);have x:(#a:Z)*n+(#(univ\a): Z)*((d1+b)*n)<=(d1+2*b)*n^2:=(by have B:(#a:Z)*n<=b*n^2:=(by rw[sq];nlinarith only[k,q]);have C:(#(univ\a): Z)*((d1+b)*n)<=n*((d1+b)*n):=qB o (by positivity);linarith only[B,C,show n*((d1+b)*n)=(d1+b)*n^2 by ring]);have t:(d1+2*b)*n^2<=((d1+2*b)/g)*(∑ v:V,(G.degree v:Z)):=(by rw[zM,pd h];have y:=qG p (by positivity:0<=d1+2*b);linarith only[y,show (d1+2*b)*(g*n^2)=(d1+2*b)*n^2*g by ring]);linarith
lemma w6 {G m:Sg V} [Dr G.Adj] [Dr m.Adj]
  (F:zN G) (o:m<=G)
  {k h g:ℕ} (H:0< h) (J:0< g)
  (e:Fin k->Fs V) (K:Pairwise fun i j=>Disjoint (e i) (e j))
  (f:Sg (Fin k)) [Dr f.Adj]
  (l:∀ i j,f.Adj i j->∀ u∈e i,∀ v∈e j,m.Adj u v<->G.Adj u v)
  (C:∀ u v,m.Adj u v->∃ i j,u∈e i/\v∈e j/\f.Adj i j)
  (d:Fin h × Bool->Fs V) (r:Fin h × Bool->Fin k)
  (b:∀ c,#(d c)=g) (a:∀ c,d c⊆e (r c))
  (N:Pairwise fun c1 c2=>Disjoint (d c1) (d c2))
  (T:Sg (Fin h × Bool)) [Dr T.Adj]
  (y:∀ p q,T.Adj p q<->f.Adj (r p) (r q))
  {L d1 O x z:Z} (Q:0< L) (R:L<=1) (s:0< x) (t:0< z)
  (I:z<=1) (D:d1<=L*x/16) (M:O<=x/100) (A:x<=L*z)
  (S:L*(Fc V:Z)<=(G.minDegree:Z))
  (P:∀ v∉(univ\uB e),(G.degree v:Z)-(d1+O)*(Fc V:Z)<=(m.degree v:Z))
  (B:2*(h:Z)*(g:Z)<=(Fc V:Z))
  (E:(#(univ\uB d): Z)<=x/2*(Fc V:Z)):
  let w:(Fin h × Bool)->(Fin h × Bool)->Z:=fun p q=>
   if T.Adj p q then (G.edgeDensity (d p) (d q): Z) else 0
  let deg0:Z:=min ((G.minDegree:Z)/(g:Z)) (2*(h:Z))
  L*(2*(h:Z))/2<=deg0/\
  (∀ p:Fin h × Bool,(1-z)*deg0<=∑ q,w p q/\∑ q,w p q<=(1+z)*deg0):=by
 intro w deg0;set n:Z:=(Fc V:Z);set Y:Fs V:=univ\uB d;have U:=pR J;have h4:0<=n:=j3 _;have X:L*(2*(h:Z))/2<=deg0:=by
  refine pM ?_ (by nlinarith only[R,H]);rw[pd U]
  calc
   L*(2*(h:Z))/2*(g:Z)=L/2*(2*(h:Z)*(g:Z)):=by ring
   _<=L*n:=by nlinarith only[Q,B,h4]
   _<=(G.minDegree:Z):=S
 refine ⟨X,fun p=>?_⟩;have W:(g:Z)^2*∑ q,w p q=∑ u∈d p,(#(m.nb u∩uB d): Z):=(by have ha:∀ q:Fin h × Bool,(g:Z)^2*w p q=(xf m (d p) (d q): Z):=(by intro q;dsimp only[w];split_ifs with hp;{rw[xo,b p,b q,sq,mul_div_cancel₀ _ (mul_ne_zero U.ne' U.ne')];congr 1;unfold xf;refine jj rfl fun u hu=>?_;congr 1;ext v;simp only[pr,qb];exact ⟨fun ⟨h1,h2⟩=>⟨(l _ _ ((y p q).mp hp) u (a p hu) v (a q h2)).mpr h1,h2⟩,fun ⟨h1,h2⟩=>⟨o h1,h2⟩⟩};{rw[mul_zero];symm;rw[Nat.cast_eq_zero];unfold xf;refine Finset.sum_eq_zero fun u hu=>?_;rw[kM,qD];intro v hv;rcases ky hv with ⟨hs,ht⟩;obtain ⟨i,j,hq,hr,hn⟩:=C u v ((qb m u v).mp hs);have hi:i=r p:=(by by_contra h;exact qP (K h) hq (a p hu));have hj:j=r q:=(by by_contra h;exact qP (K h) hr (a q ht));exact hp ((y p q).mpr (hi▸hj▸hn))});rw[jN,jj rfl (fun q _=>ha q)];have hc:∑ q:Fin h × Bool,xf m (d p) (d q)=∑ u∈d p,#(m.nb u∩uB d):=(by unfold xf;rw[jy];refine jj rfl fun u _=>?_;rw[inter_biUnion,k9 (fun q1 _ q2 _ hne=> ke zI zI (N hne))]);exact_mod_cast hc);have hd:∑ q,w p q<=(G.minDegree:Z)/(g:Z):=by
  have h7:∑ u∈d p,(#(m.nb u∩uB d): Z)<=(g:Z)*(G.minDegree:Z):=by
   calc
    ∑ u∈d p,(#(m.nb u∩uB d): Z) <=∑ _u∈d p,(G.minDegree:Z):=zR fun u _=>by
      have h1:#(m.nb u∩uB d)<=G.degree u:=by
       rw[<- qa]
       exact k8 (inter_subset_left.trans fun v hv=> (qb G u v).mpr (o ((qb m u v).mp hv)))
      rw[yl F u] at h1;exact_mod_cast h1
    _=(g:Z)*(G.minDegree:Z):=by rw[jk,b p,kF]
  rw[<- W] at h7;have he:(g:Z)*((g:Z)*∑ q,w p q)<=(g:Z)*(G.minDegree:Z):=(by linarith only[h7,show (g:Z)^2*∑ q,w p q=(g:Z)*((g:Z)*∑ q,w p q) by ring]);rw[pd U];linarith only[zh he U]
 have hf:∑ q,w p q<=2*(h:Z):=by
  calc
   ∑ q:Fin h × Bool,w p q<=∑ _q:Fin h × Bool,(1:Z):=zR fun q _=>by
    dsimp only[w];split_ifs <;> [exact edgeDensity_le_one' G _ _;norm_num]
   _=2*(h:Z):=by rw[jk,qs];simp[pD]
 refine ⟨?_,(pM hd hf).trans (by
  have h0:0<=deg0:=by linarith only[X,pH Q (kr (α:=Z) |>.mpr H)]
  nlinarith only[h0,t])⟩
 have h3:(g:Z)*((G.minDegree:Z)-(d1+O)*n-(#Y:Z))<=∑ u∈d p,(#(m.nb u∩uB d): Z):=by
  calc
   (g:Z)*((G.minDegree:Z)-(d1+O)*n-(#Y:Z)) =∑ _u∈d p,((G.minDegree:Z)-(d1+O)*n-(#Y:Z)):=by rw[jk,b p,kF]
   _<=∑ u∈d p,(#(m.nb u∩uB d): Z):=by
     refine zR fun u hu=>?_
     have h5:u∉univ\uB e:=fun hV=> (kx hV).2 (jC ⟨r p,pz _,a p hu⟩)
     have h9:=P u h5;rw[yl F u] at h9
     have hg:m.nb u⊆(m.nb u∩uB d)∪Y:=fun v hv=>by
      by_cases hh:v∈uB d
      {exact jW _ (kg ⟨hv,hh⟩)}
      {exact jG _ (kf ⟨pz v,hh⟩)}
     have h7:m.degree u<=#(m.nb u∩uB d)+#Y:=by rw[<- qa];exact (k8 hg).trans (kl _ _)
     have hk:(m.degree u:Z)<=(#(m.nb u∩uB d): Z)+(#Y:Z):=by exact_mod_cast h7
     linarith
 rw[<- W] at h3;have hl:(G.minDegree:Z)-(d1+O)*n-(#Y:Z)<=(g:Z)*∑ q,w p q:=zh (by linarith only[h3,show (g:Z)^2*∑ q,w p q=(g:Z)*((g:Z)*∑ q,w p q) by ring]) U;have hb:(d1+O)*n+(#Y:Z)<=z*(G.minDegree:Z):=(by have h8:d1<=x/16:=D.trans (by nlinarith only[R,s]);have h6:d1+O<=x/2:=(by linarith);have h1:(d1+O)*n+(#Y:Z)<=x*n:=(by nlinarith only[h6,E,h4]);have h2:x*n<=z*(L*n):=(by nlinarith only[A,h4]);nlinarith only[h1,h2,S,t]);have hm:(1-z)*((G.minDegree:Z)/(g:Z))<=∑ q,w p q:=(by rw[<- mul_div_assoc,pc U];linarith);exact (qG (kX _ _) (by linarith)).trans hm
lemma w7 {G:Sg V}[Dr G.Adj]{h f o:ℕ}(r:0< f)(q:Fin h × Bool->Fs V)(g:∀ c,#(q c)=f){ε_sr a d:Z}(t:0 < ε_sr)(n:0< a)(e:a<=1)(k:0< d)(j:d< 1/2)(u:2*ε_sr<=d)(w:∀ i:Fin h,xw G ε_sr a (q (i,false)) (q (i,true)))(x:∀ m ≥ o,(m:Z)^2*(1-a/4)^Nat.floor (d*(m:Z)) < (2:Z)^(-(Nat.ceil (d*(a/4)*(m:Z)/4): ℤ)))(s:o<=f)(v:16/(d*a)<=(f:Z))(l:2*(h:Z)*(f:Z)<=(Fc V:Z)): ∃ ClStar:Fin h × Bool->Fs V,(∀ c,ClStar c⊆q c)/\(∀ c,#(ClStar c)=Nat.floor (d*(f:Z)))/\(∀ c,(#(ClStar c): Z)<=d*(f:Z))/\(∀ i:Fin h,∀ A1 B1:Fs V,ClStar (i,false)⊆A1->A1⊆q (i,false)->ClStar (i,true)⊆B1->B1⊆q (i,true)->xw G (4*ε_sr/d) (d*a/16) A1 B1)/\(#((univ\uB q)∪uB ClStar): Z)<=(#(univ\uB q): Z)+d*(Fc V:Z):=by
 have z:∀ i:Fin h,∃ D E:Fs V,D⊆q (i,false)/\E⊆q (i,true)/\#D=Nat.floor (d*(f:Z))/\#E=Nat.floor (d*(f:Z))/\(∀ A1 B1:Fs V,D⊆A1->A1⊆q (i,false)->E⊆B1->B1⊆q (i,true)->xw G (4*ε_sr/d) (d*a/16) A1 B1):=(by intro i;have B:(f:Z)*(1-a/4)^Nat.floor (d*(f:Z)) < (2:Z)^(-(Nat.ceil (d*a*(f:Z)/16): ℤ)):=(by have J:=x f s;rw[show d*(a/4)*(f:Z)/4=d*a*(f:Z)/16 by ring] at J;have K:(1:Z)<=(f:Z):=(by exact_mod_cast r);exact (qB (by nlinarith only[K]) (pj (by linarith) _)).trans_lt J);obtain ⟨D,E,M,N,F,H,_,_,I⟩:=xx t n e k j u (g (i,false)) (g (i,true)) (w i) B v;exact ⟨D,E,M,N,F,H,I⟩);let ClStar:Fin h × Bool->Fs V:=fun p=>
  if p.2 then (z p.1).choose_spec.choose else (z p.1).choose
 have y:∀ c,#(ClStar c)=Nat.floor (d*(f:Z)):=(by rintro ⟨i,b⟩;cases b <;> [exact (z i).choose_spec.choose_spec.2.2.1;exact (z i).choose_spec.choose_spec.2.2.2.1])
 refine ⟨ClStar,
  by rintro ⟨i,b⟩;cases b <;> [exact (z i).choose_spec.choose_spec.1;exact (z i).choose_spec.choose_spec.2.1],
  y,
  fun c=>(y c).symm▸kt (by positivity),
  fun i=>(z i).choose_spec.choose_spec.2.2.2.2,?_⟩
 set A:=univ\uB q;have L:#(A∪uB ClStar)<=#A+2*h*Nat.floor (d*(f:Z)):=by
  calc
   #(A∪uB ClStar)<=#A+#(uB ClStar):=kl _ _
   _<=#A+∑ c:Fin h × Bool,#(ClStar c):=zy jE _
   _=#A+2*h*Nat.floor (d*(f:Z)):=by
    rw[jj rfl (fun c _=>y c),jk,qs]
    simp only[ql,qk,qm,pb];ring
 have C:(#(A∪uB ClStar): Z)<=(#A:Z)+2*(h:Z)*(Nat.floor (d*(f:Z)): Z):=(by exact_mod_cast L);have J:2*(h:Z)*(Nat.floor (d*(f:Z)): Z)<=d*(Fc V:Z):=((qG (kt (by positivity)) (by positivity)).trans_eq (by ring)).trans (qG l k.le);linarith
lemma w8 {G:Sg V}[Dr G.Adj](i:zN G){h j C:ℕ}(f:0< j)(l b:Fin h × Bool->Fs V){o d:Z}(m:0< o)(p:o*(Fc V:Z)<=(G.minDegree:Z))(a:2*(h:Z)*(j:Z)<=(Fc V:Z))(e:16/o<=2*(h:Z))(n:(#((univ\uB l)∪uB b): Z)<=o/8*(Fc V:Z))(g:(2*(C:Z))*d<=1/8)(k:(2*(C:Z))<=(1/32)*(j:Z)): ∀ z∈univ\uB l,o/2*(2*(h:Z)*(j:Z))<=(#(G.nb z∩(uB l \ ((univ\uB l)∪uB b))): Z) - (2*(C:Z))*d*(j:Z)-(2*(C:Z)):=by
 set U:=(univ\uB l)∪uB b;have q:=pR f;intro z _;have u:G.nb z⊆(G.nb z∩(uB l\U))∪U:=fun v hv=>by
  by_cases x:v∈U;{exact jG _ x};{refine jW _ (kg ⟨hv,kf ⟨?_,x⟩⟩);by_contra s;exact x (jW _ (kf ⟨pz v,s⟩))}
 have y:G.degree z<=#(G.nb z∩(uB l\U))+#U:=(by rw[<- qa];exact (k8 u).trans (kl _ _));have w:(G.minDegree:Z)<=(#(G.nb z∩(uB l\U)): Z)+(#U:Z):=(by rw[<- yl i z];exact_mod_cast y);have t:(j:Z)<=o/16*(Fc V:Z):=(by have A:=(qB e q.le).trans a;rw[zM,pc m] at A;linarith);have r:=qB g q.le;nlinarith only[p,w,n,t,r,k,a,m,q]
lemma w9 {G:Sg V}[Dr G.Adj]{h T l q:ℕ}(U:1<=l)(e d:Fin h × Bool->Fs V)(o:∀ c,#(e c)=T)(f:Pairwise fun c1 c2=>Disjoint (e c1) (e c2))(g:∀ c,d c⊆e c){ε_sr O R r k:Z}(E:0< R)(S:k=R*O/16)(J:4*ε_sr<=R*r)(n:∀ c,#(d c)=Nat.floor (R*(T:Z)))(t:q<=Nat.floor (R*(T:Z)))(C:∀ i:Fin h,∀ A1 B1:Fs V,d (i,false)⊆A1->A1⊆e (i,false)->d (i,true)⊆B1->B1⊆e (i,true)->xw G (4*ε_sr/R) (R*O/16) A1 B1)(Q:∀ {A B:Fs V} {m:ℕ},Disjoint A B->#A=m->#B=m->q<=m->xw G r k A B->∀ a∈A,∀ b∈B,∃ H:List V,H.head?=some a/\H.getLast?=some b/\x4 G H/\H.tf=A∪B)(D:Fin l->List V)(x y:Fin l->V)(K:∀ s,x4 G (D s)/\(D s).head?=some (x s)/\(D s).getLast?=some (y s))(L:Pairwise fun r1 r2=>Disjoint (D r1).tf (D r2).tf)(M:(univ\uB e)⊆uB fun s=>(D s).tf)(F:∀ i:Fin h,#(uB (fun s=>(D s).tf)∩e (i,false))=#(uB (fun s=>(D s).tf)∩e (i,true)))(p:∀ c:Fin h × Bool,Disjoint (uB fun s=>(D s).tf) (d c))(N:Bool)(I:∀ i:Fin h,∃ u∈e (i,N),∃ w∈e (i,!N),∃ pre suf:List V,D ⟨0,by omega⟩=pre++[u,w]++suf): ∃ P:Fin l->List V,(∀ s,x4 G (P s)/\(P s).head?=some (x s)/\(P s).getLast?=some (y s))/\Pairwise (fun r1 r2=>Disjoint (P r1).tf (P r2).tf)/\(uB fun s=>(P s).tf)=univ:=by
 refine xT (fun i=>e (i,false)) (fun i=>e (i,true)) (fun i j=>f (by simp)) (fun i j hij=>f (by simp[hij])) (fun i j hij=>f (by simp[hij])) (univ\uB e)
  (by
   have hm:(uB fun i:Fin h=>e (i,false)∪e (i,true))=uB e:=(by ext v;simp only[pa,pz,p5,ps];exact ⟨fun ⟨i,h⟩=>h.elim (fun h=>⟨(i,false),h⟩) (fun h=>⟨(i,true),h⟩),fun ⟨⟨i,b⟩,h⟩=>by cases b <;> [exact ⟨i,pK h⟩;exact ⟨i,pL h⟩]⟩)
   rw[hm];exact zj (kW _))
  D x y K L M ?_
 intro i;obtain ⟨u,hu,w,hw,pre,suf,h3⟩:=I i;let W:=uB fun s=>(D s).tf;have hb:u∈W:=jC ⟨⟨0,by omega⟩,pz _,qc (by rw[h3];simp)⟩;have hc:w∈W:=jC ⟨⟨0,by omega⟩,pz _,qc (by rw[h3];simp)⟩;let a0:V:=if N then w else u;let b1:V:=if N then u else w;have hi:a0∈e (i,false):=(by cases N <;> [simpa[a0] using hu;simpa[a0] using hw]);have hj:b1∈e (i,true):=(by cases N <;> [simpa[b1] using hw;simpa[b1] using hu]);have hg:a0∈W:=(by cases N <;> [simpa[a0] using hb;simpa[a0] using hc]);have hh:b1∈W:=(by cases N <;> [simpa[b1] using hc;simpa[b1] using hb]);let A1:=(e (i,false)\W)∪{a0};let B1:=(e (i,true)\W)∪{b1};have h5:d (i,false)⊆A1:=fun z hz=> jW _ (kf ⟨g _ hz,fun h=>qP (p _) h hz⟩);have hf:d (i,true)⊆B1:=fun z hz=> jW _ (kf ⟨g _ hz,fun h=>qP (p _) h hz⟩);have X:A1⊆e (i,false):=k6 kA (singleton_subset_iff.mpr hi);have Y:B1⊆e (i,true):=k6 kA (singleton_subset_iff.mpr hj);have h9:#A1=T-#(W∩e (i,false))+1:=(by have hs:e (i,false)\W=e (i,false)\(W∩e (i,false)):=(by ext z;simp only[pq,pr];tauto);rw[ze (by simp[hg]),jU,hs,zw zI,o]);have ha:#B1=T-#(W∩e (i,true))+1:=(by have hs:e (i,true)\W=e (i,true)\(W∩e (i,true)):=(by ext z;simp only[pq,pr];tauto);rw[ze (by simp[hh]),jU,hs,zw zI,o]);have h0:#A1=#B1:=(by rw[h9,ha,F i]);have h8:q<=#A1:=t.trans ((n (i,false)).symm▸k8 h5);have h6:xw G r k A1 B1:=(C i A1 B1 h5 X hf Y).mono ((kG E).mpr J) S.le
 cases N
 {
  simp only[jR,zD,↓reduceIte] at hu hw a0 b1 hi hj;obtain ⟨H,h1,h2,h7,h4⟩:=Q (ke X Y (f (by simp)))
   rfl h0.symm h8 h6 u (jG _ (zH _))
   w (jG _ (zH _))
  refine ⟨⟨0,by omega⟩,u,w,pK ⟨hu,hw⟩,⟨pre,suf,h3⟩,H,h7,h1,h2,?_⟩;rw[h4];ext z;simp only[A1,B1,a0,b1,ps,pq,pl,km];tauto
 }
 {
  simp only[kd,↓reduceIte] at hu hw a0 b1 hi hj;obtain ⟨H,h1,h2,h7,h4⟩:=Q (ke Y X (f (by simp)))
   rfl h0 (h0▸h8) h6.symm u (jG _ (zH _))
   w (jG _ (zH _))
  refine ⟨⟨0,by omega⟩,u,w,pL ⟨hu,hw⟩,⟨pre,suf,h3⟩,H,h7,h1,h2,?_⟩;rw[h4];ext z;simp only[A1,B1,a0,b1,ps,pq,pl,km];tauto
 }
lemma wA {a b:Z}{n:ℕ}(h:Nat.ceil (a/b)<=n): a/b<=(n:Z):=(kP _).trans (by exact_mod_cast h)
lemma wB {a b:Z}{n:ℕ}(hb:0< b)(h:Nat.ceil (a/b)<=n): a<=b*(n:Z):=(kG hb).mp (wA h)
lemma wC {c a b k m h:ℕ}{j:Z}(g:2*c*a*b+4*c*a<=h)(e:0< k)(d:k<=a)(i:j<=1/2)(f:(1-j)*(h:Z)<=(k:Z)*(m:Z)): c*b+2*c<=m:=by
 have o:((2*c*a*b+4*c*a:ℕ): Z)<=(h:Z):=(by exact_mod_cast g);have l:=pR (jX e d);have n:(k:Z)<=(a:Z):=(by exact_mod_cast d);have p:(h:Z)/2<=(a:Z)*(m:Z):=
  ((show (h:Z)/2=(1/2)*(h:Z) by ring).trans_le
   (qB (by linarith) (j3 _))).trans
   (f.trans (qB n (j3 _)))
 have q:(a:Z)*((c*b+2*c:ℕ): Z)<=(a:Z)*(m:Z):=(by push_cast at o ⊢;linarith);exact_mod_cast zh q l
lemma wD {G s x:Sg V}[Dr G.Adj][Dr s.Adj][Dr x.Adj]{k m:ℕ}(t:0< m)(a:Fin k->Fs V)(p:∀ i,#(a i)=m)(q:Pairwise fun i j=>Disjoint (a i) (a j)){y d1 d2 C:Z}(B:0< C)(r:0<=d2)(z:d2+y<=C/2)(l:(#(univ\uB a): Z)<=y*(Fc V:Z))(e:x<=s)(n:s<=G)(w:∀ v∉univ\uB a,(G.degree v:Z)-(d2+y)*(Fc V:Z)<=(x.degree v:Z))(f:∀ u v,s.Adj u v->∃ i j,i≠j/\u∈a i/\v∈a j/\G.IsUniform y (a i) (a j)/\d1<=(G.edgeDensity (a i) (a j): Z))(g:∀ u v,x.Adj u v->∃ i j,i≠j/\u∈a i/\v∈a j/\G.IsUniform y (a i) (a j)/\d2<=(G.edgeDensity (a i) (a j): Z))(o:∀ i j,i≠j->(∀ u∈a i,∀ v∈a j,s.Adj u v<->G.Adj u v)\/∀ u∈a i,∀ v∈a j,¬ s.Adj u v)(A:yD G (C*(Fc V:Z))): ∃ (d b:Sg (Fin k)) (_:Dr b.Adj),b<=d/\(∀ i j,d.Adj i j<->i≠j/\∃ u∈a i,∃ v∈a j,s.Adj u v)/\(∀ u v,s.Adj u v->∃ i j,u∈a i/\v∈a j/\d.Adj i j)/\(∀ i j,∀ u∈a i,∀ v∈a j,x.Adj u v->b.Adj i j)/\(∀ i j,d.Adj i j->(∀ u∈a i,∀ v∈a j,s.Adj u v<->G.Adj u v)/\G.IsUniform y (a i) (a j)/\d1<=(G.edgeDensity (a i) (a j): Z))/\(∀ i j,b.Adj i j->G.IsUniform y (a i) (a j)/\d2<=(G.edgeDensity (a i) (a j): Z))/\yD b (C*(k:Z)/2):=by
 classical
 let P:Sg (Fin k):={
  Adj:=fun i j=>i≠j/\∃ u∈a i,∃ v∈a j,s.Adj u v
  symm:=⟨fun _ _ ⟨hne,u,hu,v,hv,hadj⟩=>⟨hne.symm,v,hv,u,hu,hadj.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩}
 let M:Sg (Fin k):={
  Adj:=fun i j=>i≠j/\∃ u∈a i,∃ v∈a j,x.Adj u v
  symm:=⟨fun _ _ ⟨hne,u,hu,v,hv,hadj⟩=>⟨hne.symm,v,hv,u,hu,hadj.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩}
 have D:∀ {i L:Fin k} {u:V},u∈a i->u∈a L->i=L:=fun h1 h2=>by
  by_contra h;exact qP (q h) h1 h2
 have E:∀ i j,∀ u∈a i,∀ v∈a j,x.Adj u v->M.Adj i j:=(by intro i j u hu v hv K;obtain ⟨L,O,hne,F,H,_,_⟩:=g u v K;exact ⟨D hu F▸D hv H▸hne,u,hu,v,hv,K⟩)
 refine ⟨P,M,inferInstance,fun _ _ ⟨hne,u,hu,v,hv,h⟩=>⟨hne,u,hu,v,hv,e h⟩,fun _ _=>pJ,fun u v K=>let ⟨i,j,hne,hui,hvj,_,_⟩:=f u v K;⟨i,j,hui,hvj,hne,u,hui,v,hvj,K⟩,
  E,?_,?_,
  wd (e.trans n) t a p q M E
   B r z l w A⟩
 {intro i j ⟨hne,u,hu,v,hv,hadj⟩;obtain ⟨L,O,_,F,H,I,J⟩:=f u v hadj;exact ⟨(o i j hne).resolve_right (fun N=>N u hu v hv hadj),D hu F▸D hv H▸I,D hu F▸D hv H▸J⟩};{intro i j ⟨_,u,hu,v,hv,hadj⟩;obtain ⟨L,O,_,F,H,I,J⟩:=g u v hadj;exact ⟨D hu F▸D hv H▸I,D hu F▸D hv H▸J⟩}
lemma wE {k m mult:ℕ} (e:Fin k->Fs V) (g:∀ i,#(e i)=m)
  (p:Pairwise fun i j=>Disjoint (e i) (e j))
  (q:0< mult) (l:0< k) (n:0< m)
  {b o:Z} (d:0< b) (a:b<=1/4) (f:o<=b/4)
  (r:24*(mult:Z)/b<=(k:Z)):
  let h:=Nat.floor ((1-b/4)*(k:Z)/(mult:Z))
  mult*h<=k/\(1-b/3)*(k:Z)<=(mult:Z)*(h:Z)/\
  0< h/\(h:Z)<=(1-o)*(Fc V:Z)/((mult:Z)*(m:Z)):=by
 intro h;have s:=pR q;have t:=pR n;have w:(0:Z)<=(k:Z):=j3 k;have B:(h:Z)<=(1-b/4)*(k:Z)/(mult:Z):=kt (po (by nlinarith only[a,w]) s.le);have u:(mult:Z)*(h:Z)<=(1-b/4)*(k:Z):=(by have:=(le_div_iff₀' s).mp B;linarith);have x:mult*h<=k:=(by exact_mod_cast (show (mult:Z)*(h:Z)<=(k:Z) by nlinarith only[u,d,w]));have v:(1-b/3)*(k:Z)<=(mult:Z)*(h:Z):=(by have D:(1-b/4)*(k:Z)/(mult:Z)-1< (h:Z):=zq _;have C:(1-b/4)*(k:Z)-(mult:Z)< (mult:Z)*(h:Z):=(by have:=mul_lt_mul_of_pos_left D s;rw[mul_sub,mul_div_cancel₀ _ s.ne',mul_one] at this;exact this);have E:(mult:Z)<=b/12*(k:Z):=(by have:=(pc d).mp r;linarith);linarith);have z:0< h:=(by have F:(1:Z)<=(k:Z):=(by exact_mod_cast l);have:(0:Z)< (mult:Z)*(h:Z):=(by nlinarith only[v,a,F]);exact_mod_cast pos_of_mul_pos_right this s.le);have A:(k:Z)*(m:Z)<=(Fc V:Z):=(by have G:#(uB e)=k*m:=(by rw[k9 (fun i _ j _ hij=>p hij),jj rfl (fun i _=>g i),jk,qs,qk,pb]);exact_mod_cast G▸qt (uB e));refine ⟨x,v,z,?_⟩;rw[pd (pH s t)];have H:(h:Z)*((mult:Z)*(m:Z))=((mult:Z)*(h:Z))*(m:Z):=(by ring);have E:((mult:Z)*(h:Z))*(m:Z)<=(1-o)*((k:Z)*(m:Z)):=(by have y:(mult:Z)*(h:Z)<=(1-o)*(k:Z):=(by nlinarith only[u,f,w]);have:=qB y t.le;linarith only[this,show (1-o)*(k:Z)*(m:Z)=(1-o)*((k:Z)*(m:Z)) by ring]);have I:(1-o)*((k:Z)*(m:Z))<=(1-o)*(Fc V:Z):=qG A (by linarith);linarith
lemma wF {h n mult_h:ℕ} {a L_ub ε_sr f K_F:Z}
  (m:0< h) (i:mult_h<=2)
  (b:0< a) (d:L_ub=4/a+2)
  (l:0< f) (j:0< K_F)
  (e:32/a<=2*(h:Z))
  (g:Real.sqrt f<=a/(8*K_F*L_ub))
  (k:4*(Nat.ceil L_ub:Z)+10<=ε_sr*(n:Z)):
  let h_sc:=Nat.floor (a*(2*(h:Z)))
  let Lmax:=mult_h*h/(h_sc-h_sc/2+1)+2
  4*(Lmax:Z)+10<=ε_sr*(n:Z)/\
  K_F*(Lmax:Z)*Real.sqrt f*(2*(h:Z))<=((h_sc/2:ℕ): Z):=by
 intro h_sc Lmax;have r:0< L_ub:=(by rw[d];positivity);have x:(32:Z)<=a*(2*(h:Z)):=(by have:=(pc b).mp e;linarith);have p:a/2*(2*(h:Z))<=(h_sc:Z):=(by have y:a*(2*(h:Z))-1< (h_sc:Z):=zq _;linarith);have q:a/8*(2*(h:Z))<=((h_sc/2:ℕ): Z):=(by have u:(h_sc:Z)<=2*((h_sc/2:ℕ): Z)+1:=(by exact_mod_cast (by omega:h_sc<=2*(h_sc/2)+1));linarith);have o:(Lmax:Z)<=L_ub:=by
  have s:a/4*(2*(h:Z))<=((h_sc-h_sc/2+1:ℕ): Z):=(by have u:(h_sc:Z)<=2*((h_sc-h_sc/2+1:ℕ): Z):=(by exact_mod_cast (by omega:h_sc<=2*(h_sc-h_sc/2+1)));linarith);have t:((mult_h*h/(h_sc-h_sc/2+1): ℕ): Z)<=4/a:=by
   have v:((mult_h*h/(h_sc-h_sc/2+1): ℕ): Z)*((h_sc-h_sc/2+1:ℕ): Z)<=2*(h:Z):=(by exact_mod_cast (Nat.div_mul_le_self (mult_h*h) _).trans (zs h i));have w:=(qG s (j3 _)).trans v;have z:((mult_h*h/(h_sc-h_sc/2+1): ℕ): Z)*(a/4)<=1:=
    zd (by linarith only[w,show ((mult_h*h/(h_sc-h_sc/2+1): ℕ): Z)*(a/4*(2*(h:Z)))=
     ((mult_h*h/(h_sc-h_sc/2+1): ℕ): Z)*(a/4)*(2*(h:Z)) by ring]) (by positivity:(0:Z)< 2*(h:Z))
   rw[pd b];linarith
  dsimp only[Lmax];push_cast;rw[d];linarith
 refine ⟨by linarith only[k,o.trans (kP _)],?_⟩;have y:K_F*(Lmax:Z)*Real.sqrt f<=a/8:=(by have A:=mul_le_mul o g (jr _) r.le;have z:L_ub*(a/(8*K_F*L_ub))=a/(8*K_F):=(by field_simp);have B:=qG (A.trans_eq z) j.le;have C:K_F*(a/(8*K_F))=a/8:=(by field_simp);linarith only[B,C,show K_F*((Lmax:Z)*Real.sqrt f)=K_F*(Lmax:Z)*Real.sqrt f by ring]);exact (qB y (by positivity)).trans q
lemma wG {ε_sr a:Z}{e:ℕ}(b:0< a)(g:0< e)(f:3*ε_sr<=a/2)(d:Nat.ceil (2/a)<=e): 3*ε_sr*(e:Z)<=(Nat.floor (a*(e:Z)): Z):=by
 have j:=wB b d;have i:=zq (a*(e:Z));have h:=pR g;nlinarith only[j,i,f,h]
lemma wH {b:Z}{d e:ℕ}(f:0< b)(g:0< d)(a:Nat.ceil (2*(d:Z)/b)<=e): d<=Nat.floor (b*(e:Z)):=by
 have j:=wB f a;have i:=zq (b*(e:Z));have h:(1:Z)<=(d:Z):=(by exact_mod_cast g);exact_mod_cast (show (d:Z)<=(Nat.floor (b*(e:Z)): Z) by linarith)
lemma wI {C:ℕ}{b d a:Z}(f:0< d)(g:0< a)(e:b<=min (d/(16*(C:Z)+8)) (a/(16*(C:Z)+8))): (2*(C:Z))*b<=min (d/8) (a/8):=by
 have h:(0:Z)<=(C:Z):=j3 C;refine pM ?_ ?_;{exact (qG (e.trans (kX _ _)) (by positivity)).trans (by rw[mul_div_assoc',jJ (by positivity) (by norm_num)];nlinarith only[f,h])};{exact (qG (e.trans (kD _ _)) (by positivity)).trans (by rw[mul_div_assoc',jJ (by positivity) (by norm_num)];nlinarith only[g,h])}
lemma wJ {V:Type*}[Ft V][De V]{h d:ℕ}(e:Fin h × Bool->Fs V)(a:∀ c,#(e c)=d)(b:Pairwise fun c1 c2=>Disjoint (e c1) (e c2)): 2*(h:Z)*(d:Z)<=(Fc V:Z)/\(#(univ\uB e): Z)+2*(h:Z)*(d:Z)=(Fc V:Z):=by
 have f:#(uB e)=2*h*d:=(by rw[k9 (fun c1 _ c2 _ hne=>b hne),jj rfl (fun c _=>a c),jk,qs];simp only[ql,qk,qm,pb];ring);have g:2*h*d<=Fc V:=f▸qt _;have i:#(univ\uB e)+2*h*d=Fc V:=(by rw[<- f,zw (kW _),qs];omega);exact ⟨by exact_mod_cast g,by exact_mod_cast i⟩
set_option maxHeartbeats 2400000 in
theorem wK {e o:Z}(d:0< e)(f:e<=1)(r:0< o)(g:o<=1)(C:ℕ): ∃ n0:ℕ,∀ {V:Type*} [Ft V] [De V] (G:Sg V) [Dr G.Adj],n0<=Fc V->zN G->e*(Fc V:Z)<=(G.minDegree:Z)->yD G (e*(Fc V:Z))->¬ xj G e->∃ U:Fs V,(#U:Z)< o*(Fc V:Z)/\xQ G C U:=by
 let d2:Z:=e/8;have bm:0< d2:=(by positivity);let az:Z:=d2/2;have b8:0< az:=(by positivity);let bn:Z:=az*e^2/16000;have ai:0< bn:=(by positivity);let h9:Z:=az*e^2/8000;have aL:0< h9:=(by positivity);let L_ub:Z:=4/h9+2;have cK:0< L_ub:=(by positivity)
 let s:Z:=min (e*bn) (min (o/4) (min (e/20)
  (min ((h9/(128*L_ub))^2) ((e/192)^2))))
 have L:0< s:=(by positivity);have aA:s<=e*bn:=kX _ _;have R:s<=o/4:=(kD _ _).trans (kX _ _);have hz:s<=e/20:=(kD _ _).trans ((kD _ _).trans (kX _ _));have aB:s<=(h9/(128*L_ub))^2:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _)));have aC:s<=(e/192)^2:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kD _ _)));have am:Real.sqrt s<=h9/(128*L_ub):=by
  calc
   Real.sqrt s<=Real.sqrt ((h9/(128*L_ub))^2):=zX aB
   _=h9/(128*L_ub):=ku (by positivity)
 have an:Real.sqrt s<=e/192:=by
  calc
   Real.sqrt s<=Real.sqrt ((e/192)^2):=zX aC
   _=e/192:=ku (by positivity)
 let d1:Z:=min (e*s/16) (d2/2);have a1:0< d1:=(by positivity);have hS:d1<=d2:=(kD _ _).trans (by linarith);have hA:d1<=e*s/16:=kX _ _;let Q:Z:=d1/4;have hk:0< Q:=(by positivity);have a2:Q<=1:=(by dsimp only[Q,d2] at*;linarith);let θ:Z:=min (Q/16) (min (o/4) (min (e/16) (1/32)));have hg:0 < θ:=(by positivity);have hG:θ < 1/2:=(kD _ _).trans_lt ((kD _ _).trans_lt ((kD _ _).trans_lt (by norm_num)));let hB:Z:=min (Q/(16*(C:Z)+8)) (1/(16*(C:Z)+8));have hO:0< hB:=(by positivity);let a3:Z:=θ*Q/16;have ag:0< a3:=(by positivity);have ah:a3<=1:=(by have cO:θ<=1:=hG.le.trans (by norm_num);dsimp only[a3];nlinarith only[cO,a2,hg,hk]);obtain ⟨b4,c9,ca,av,d4⟩:=xP ag ah;obtain ⟨cb,aw,d5⟩:=xA hg (by positivity:0< Q/4) (by linarith:Q/4< 1)
 let A:Z:=min (1/2) (min (d1/2000) (min (θ*b4/100)
  (min (hB/200) (min (s/100) (min (e/1000) (θ / 100))))))
 have K:0< A:=(by positivity);have bo:A< 1:=(kX _ _).trans_lt (by norm_num);have ao:A<=d1/2000:=(kD _ _).trans (kX _ _);have bp:A<=θ*b4/100:=(kD _ _).trans ((kD _ _).trans (kX _ _));have bq:A<=hB/200:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _)));have aD:A<=s/100:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _))));have hl:A<=e/1000:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _)))));have bY:A<=θ / 100:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kD _ _)))));let N':ℕ:=max (Nat.ceil (24/s)+16) (max (Nat.ceil (64/h9)+32) (Nat.ceil (32/e)+8));obtain ⟨hs,cc,dF,cd,d6⟩:=x3 K bo N';let ε_sr:Z:=24*A;let J:ℕ:=max (max cb (Nat.ceil (16/(θ*Q))+2))
  (max (max (Nat.ceil (2*(c9:Z) / θ)+4) (Nat.ceil ((4*(Nat.ceil L_ub:Z)+10) / ε_sr)+4)) (max (max (Nat.ceil ((16*(C:Z)+40)/Real.sqrt s)+4) (Nat.ceil ((2*(C:Z))/min (Q/4) (1/32))+4)) (max (Nat.ceil (2/hB)+4) (max (Nat.ceil (((C:Z)+2)/s)+4) (Nat.ceil (16/A)+16)))))
 let n0:ℕ:=max cc (8*hs*J+16*hs+16);refine ⟨n0,?_⟩;intro V _ _ G _ aW a0 b7 cJ bT
 classical
 set n:Z:=(Fc V:Z);have hf:0< n:=(by have:0< Fc V:=jX (by omega) aW;dsimp only[n];exact_mod_cast this);have aM:0< G.minDegree:=(by have:(0:Z)< (G.minDegree:Z):=jX (pH d hf) b7;exact_mod_cast this);obtain ⟨k,m,P,G1,G2,dg,dh,aS,cI,ax,h0,hM,_,hN,hE,hi,hU,bO,bP,bh,cM⟩:=d6 G (fun _=>false) (d1:=d1) (d2:=d2) ((kY _ _).trans aW) a1.le hS (by dsimp only[d2];linarith);let V0:=univ\uB P;have ap:0< k:=(by have:16<=N':=le_trans (by omega) (kY _ _);omega);have aX:(1-A)*n<=(k:Z)*(m:Z):=w4 P h0 hM hN;have bX:4*J+8<=m:=
  wC ((by
         have:2*4*hs*J+4*4*hs=8*hs*J+16*hs:=(by ring)
         omega:2*4*hs*J+4*4*hs<=n0).trans aW)
   ap cI (kX _ _) aX
 obtain ⟨ht,hL,_,aT,_,a9,aa,he,ab,ac⟩:=wD ax P h0 hM d bm.le (by dsimp only[d2];linarith) hN hE hi (fun v hv=>(hU v hv).2) bO bP bh cJ;set δ:Z:=(d1+2*A)/e;have bZ:δ<=s/4:=(by dsimp only[δ];rw[pc d];have cP:2*A<=e*s/16:=(by linarith);linarith only[hA,cP,pH d L]);have aq:(1 - δ)*(∑ v:V,(G.degree v:Z))<=∑ v:V,(G1.degree v:Z):=w5 a0 d a1.le K.le b7 V0 hN (fun v hv=>(hU v hv).1);have ⟨hh_le_k',hh_lb',hh_pos',hh_ht'⟩:=wE (mult:=1) P h0 hM (by omega) ap ax L (R.trans (by linarith)) bZ (by simpa using wA (a:=24) (b:=s) ((by omega:Nat.ceil (24/s)<=N').trans aS));set h:ℕ:=Nat.floor ((1-s/4)*(k:Z));have br:h<=k:=(by simpa[h] using hh_le_k');have aN:(1-s/3)*(k:Z)<=(h:Z):=(by simpa[h] using hh_lb');have hT:0< h:=(by simpa[h] using hh_pos');have co:(h:Z)<=(1 - δ)*n/(m:Z):=(by simpa[h,n] using hh_ht');obtain ⟨M,ay,bQ⟩:=yr G G1 a0 aM hi aq ax P hM h0 ht a9 h co;let ar:Fin h ≃ {p // p∈M}:=(qr (by rw[qn,bQ])).symm;let h5:Fin h->Fin k:=fun i=>(ar i).1.1;let h7:Fin h->Fin k:=fun i=>(ar i).1.2;have aE:∀ i:Fin h,ht.Adj (h5 i) (h7 i):=fun i=> (ay.1 _ (ar i).2).2.2;have hH:zF h5:=fun i j hij=> ar.injective (kS (ay.2.1 (ar i).2 (ar j).2 hij));have hJ:zF h7:=fun i j hij=> ar.injective (kS (ay.2.2 (ar i).2 (ar j).2 hij));set m1:ℕ:=m/2;have de:2*J+4<=m1:=(by omega);have bs:0< m1:=(by omega);have hm:∀ j:Fin k,∃ H0 H1:Fs V,H0⊆P j/\H1⊆P j/\Disjoint H0 H1/\#H0=m1/\#H1=m1:=(by intro j;have h1:m1<=#(P j):=(by rw[h0 j];omega);obtain ⟨H0,b5,cn⟩:=zl h1;have h2:m1<=#(P j\H0):=(by rw[zw b5,h0 j,cn];omega);obtain ⟨H1,b6,d7⟩:=zl h2;exact ⟨H0,H1,b5,b6.trans kA,qx b6 qJ,cn,d7⟩);let H0:Fin k->Fs V:=fun j=>(hm j).choose;let H1:Fin k->Fs V:=fun j=>(hm j).choose_spec.choose;have B:∀ j:Fin k,H0 j⊆P j/\H1 j⊆P j/\Disjoint (H0 j) (H1 j)/\#(H0 j)=m1/\#(H1 j)=m1:=fun j=>(hm j).choose_spec.choose_spec;let A0:Fin h->Fs V:=fun i=>H0 (h5 i);let B0:Fin h->Fs V:=fun i=>H1 (h7 i);have a5:(1/3:Z)*(m:Z)<=(m1:Z):=(by have:m<=3*m1:=(by omega);have hR:(m:Z)<=3*(m1:Z):=(by exact_mod_cast this);linarith);have hn:∀ {i j:Fin k} {X Y:Fs V},X⊆P i->Y⊆P j->#X=m1->#Y=m1->G.IsUniform A (P i) (P j)->G.IsUniform (6*A) X Y/\(G.edgeDensity (P i) (P j): Z)-A<=(G.edgeDensity X Y:Z):=(by intro i j X Y hX hY dG dH hF;have bt:=xv hF (by norm_num:(0:Z)< 1/3) (by norm_num) (by linarith [hl]: A<=1/3) hX hY (by rw[h0 i,dG];exact a5) (by rw[h0 j,dH];exact a5);have h6:2*A/(1/3:Z)=6*A:=(by ring);rw[h6] at bt;exact ⟨bt.1,by linarith [(abs_lt.mp bt.2).1]⟩);have aF:4/(6*A)<=(m1:Z):=(by have h1:16/A<=(J:Z):=(by have ha:16/A<=(Nat.ceil (16/A): Z):=kP _;have hb:Nat.ceil (16/A)<=J:=(by omega:Nat.ceil (16/A)<=Nat.ceil (16/A)+16).trans ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _)))));have dZ:(Nat.ceil (16/A): Z)<=(J:Z):=(by exact_mod_cast hb);linarith);have h2:(J:Z)<=(m1:Z):=(by exact_mod_cast (by omega:J<=m1));have h3:4/(6*A)<=16/A:=(by rw[jJ (by positivity) K];linarith);linarith);obtain ⟨d8,d9,N,aI,ad⟩:=xy (by positivity:(0:Z)< 6*A) (by linarith [ao,a1]: 8*(6*A)< d1-A) (by dsimp only[d2] at hS;linarith [hS,f,K]) aF A0 B0 (fun i=>(B (h5 i)).2.2.2.1) (fun i=>(B (h7 i)).2.2.2.2)
  (fun i=>by
   obtain ⟨_,hF,aU⟩:=he _ _ (aE i);have bt:=hn (B (h5 i)).1 (B (h7 i)).2.1 (B (h5 i)).2.2.2.1 (B (h7 i)).2.2.2.2 hF
   exact ⟨bt.1,by linarith⟩)
 set a6:ℕ:=Nat.ceil (6*A*(m1:Z));set m':ℕ:=m1-a6;have t:J<=m':=(by have aO:(a6:Z)< 6*A*(m1:Z)+1:=zx (by positivity);have cQ:6*A<=1/4:=(by linarith [hl]);have cL:(0:Z)< (m1:Z):=jo bs;have dp:(a6:Z)<=(m1:Z)/2:=(by have cp:(4:Z)<=(m1:Z):=(by exact_mod_cast (by omega:4<=m1));nlinarith only[aO,cQ,cp]);have cq:2*a6<=m1:=(by have:(2*a6:Z)<=(m1:Z):=(by linarith);exact_mod_cast this);omega);have hh:0< m':=(by have:0< J:=jX aw ((kY _ _).trans (kY _ _));omega);have bb:(0:Z)< (m':Z):=jo hh;let E:Fin h × Bool->Fs V:=fun p=>if p.2 then d9 p.1 else d8 p.1;let h8:Fin h × Bool->Fin k × Bool:=fun p=>if p.2 then (h7 p.1,true) else (h5 p.1,false);have aj:zF h8:=by
  rintro ⟨i1,b1⟩ ⟨i2,b2⟩ au
  cases b1 <;> cases b2 <;> simp only[h8,↓reduceIte,zD,zE,Prod.mk.injEq] at au
  {exact px (hH au.1) rfl};{exact au.2.elim};{exact au.2.elim};{exact px (hJ au.1) rfl}
 have D:∀ c,#(E c)=m':=by
  rintro ⟨i,b⟩;cases b
  {exact (N i).2.2.1};{exact (N i).2.2.2}
 have ho:∀ c:Fin h × Bool,E c⊆if c.2 then H1 (h8 c).1 else H0 (h8 c).1:=by
  rintro ⟨i,b⟩;cases b
  {exact (N i).1};{exact (N i).2.1}
 have F:∀ c:Fin h × Bool,E c⊆P (h8 c).1:=by
  rintro ⟨i,b⟩;cases b
  {exact (N i).1.trans (B (h5 i)).1};{exact (N i).2.1.trans (B (h7 i)).2.1}
 have hw:Pairwise fun c1 c2:Fin h × Bool=>Disjoint (E c1) (E c2):=by
  rintro ⟨i1,b1⟩ ⟨i2,b2⟩ ch;by_cases hD:(h8 (i1,b1)).1=(h8 (i2,b2)).1
  {
   cases b1 <;> cases b2
   {exfalso;exact ch (px (hH hD) rfl)};{simp only[h8,↓reduceIte,zD] at hD;exact ke (N i1).1 (N i2).2.1 (by dsimp only[A0,B0];rw[<- hD];exact (B (h5 i1)).2.2.1)};{simp only[h8,↓reduceIte,zD] at hD;exact ke (N i1).2.1 (N i2).1 (by dsimp only[A0,B0];rw[<- hD];exact (B (h7 i1)).2.2.1.symm)};{exfalso;exact ch (px (hJ hD) rfl)}
  }
  {exact ke (F _) (F _) (hM hD)}
 let R1:Sg (Fin h × Bool):={
  Adj:=fun p q=>ht.Adj (h8 p).1 (h8 q).1
  symm:=⟨fun _ _ h=>h.symm⟩
  loopless:=⟨fun p h=>ht.loopless.irrefl _ h⟩
 }
 let R2:Sg (Fin h × Bool):={
  Adj:=fun p q=>hL.Adj (h8 p).1 (h8 q).1
  symm:=⟨fun _ _ h=>h.symm⟩
  loopless:=⟨fun p h=>hL.loopless.irrefl _ h⟩
 }
 have cl:R2<=R1:=fun _ _ h=>aT h;have bu:∀ i:Fin h,xw G ε_sr Q (E (i,false)) (E (i,true)):=fun i=>by
  have cR:=aI i;have dq:4*(6*A)=ε_sr:=(by dsimp only[ε_sr];ring);rw[dq] at cR;exact cR.mono pP (by dsimp only[Q];linarith)
 have h4:∀ p:Fin h × Bool,(if p.2 then H1 (h8 p).1 else H0 (h8 p).1)⊆P (h8 p).1/\#(if p.2 then H1 (h8 p).1 else H0 (h8 p).1)=m1:=fun p=>by
  cases p.2 <;> [exact ⟨(B _).1,(B _).2.2.2.1⟩;exact ⟨(B _).2.1,(B _).2.2.2.2⟩]
 have bv:∀ p q,R1.Adj p q->G.IsUniform ε_sr (E p) (E q)/\Q<=(G.edgeDensity (E p) (E q): Z):=fun p q hpq=>by
  obtain ⟨_,hF,aU⟩:=he _ _ hpq;have aZ:=hn (h4 p).1 (h4 q).1 (h4 p).2 (h4 q).2 hF;have b0:=ad _ _ (E p) (E q) (ho p) (ho q) (h4 p).2 (h4 q).2 (D p) (D q) aZ.1;rw[show 4*(6*A)=ε_sr by dsimp only[ε_sr];ring] at b0;exact ⟨b0.1,by dsimp only[Q];linarith⟩
 have bc:∀ p q,R2.Adj p q->az<=(G.edgeDensity (E p) (E q): Z):=fun p q hpq=>by
  obtain ⟨hF,aU⟩:=ab _ _ hpq;have aZ:=hn (h4 p).1 (h4 q).1 (h4 p).2 (h4 q).2 hF;have b0:=ad _ _ (E p) (E q) (ho p) (ho q) (h4 p).2 (h4 q).2 (D p) (D q) aZ.1;dsimp only[az];linarith only[aU,aZ.2,b0.2,ao,hS,K]
 have bd:yD R2 (e*(2*(h:Z))/10):=(by have dr:yD (xb hL) (e*(k:Z)/4):=(by have bw:e*(k:Z)/2+1< (Fc (Fin k): Z):=(by rw[qk];have ds:(4:Z)<=(k:Z):=(by exact_mod_cast (by have:16<=N':=le_trans (by omega) (kY _ _);omega:4<=k));nlinarith only[d,f,ds]);have h:=xc (by positivity) bw ac;have au:e*(k:Z)/2/2=e*(k:Z)/4:=(by ring);rwa[au] at h);have cr:(#(univ\univ.image h8): Z)<=s*(k:Z):=(by have hc:#(univ\univ.image h8)=2*k-2*h:=(by rw[zw (kW _),qs,qU _ aj,qs];simp[pD]);rw[hc,ks (by omega:2*h<=2*k)];push_cast;have h1:2*(k:Z)-2*(h:Z)<=2/3*s*(k:Z):=(by linarith [aN]);have h2:0<=s*(k:Z):=(by positivity);linarith);have cS:=wc (H:=xb hL) (H':=R2) h8 aj (fun _ _=>pJ) dr cr;refine cS.mono ?_;have bx:(h:Z)<=(k:Z):=(by exact_mod_cast br);have h1:s*(k:Z)<=e/20*(k:Z):=qB hz (j3 _);nlinarith only[d,bx,h1]);let O:Fs V:=univ\uB E;have ⟨h2hm'_le_n,hV0'_R⟩:=wJ E D hw;have T:(#O:Z)<=s/2*n:=by
  have b3:∀ x:ℕ,J<=x->(1:Z)<=A*(x:Z):=fun x hx=>by
   have h1:=wA (a:=16) (b:=A) (((by omega:_<=_+16).trans
    ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _)))))).trans hx)
   have:=(pc K).mp h1;linarith
  have cT:(1-A)*(m:Z)<=2*(m1:Z):=(by have bz:(m:Z)<=2*(m1:Z)+1:=(by exact_mod_cast (by omega:m<=2*m1+1));have cU:=b3 m (by omega);linarith);have c3:(1-7*A)*(m1:Z)<=(m':Z):=(by have aO:(a6:Z)< 6*A*(m1:Z)+1:=zx (by positivity);have cs:(m':Z)=(m1:Z)-(a6:Z):=ks (by omega);have ct:=b3 m1 (by omega);linarith);have cu:(1-s/2)*n<=2*(h:Z)*(m':Z):=by
   have h1:(1-7*A)*(1-A)*(m:Z)<=2*(m':Z):=by
    have:0<=1-7*A:=(by linarith [hl])
    calc
     (1-7*A)*(1-A)*(m:Z)=(1-7*A)*((1-A)*(m:Z)):=by ring
     _<=(1-7*A)*(2*(m1:Z)):=qG cT this
     _=2*((1-7*A)*(m1:Z)):=by ring
     _<=2*(m':Z):=by linarith
   have h2:(1-s/3)*(1-7*A)*(1-A)*((k:Z)*(m:Z))<=2*(h:Z)*(m':Z):=by
    have du:0<=(1-7*A)*(1-A):=(by have:0<=1-7*A:=(by linarith [hl]);have:0<=1-A:=(by linarith);positivity);have dv:0<=1-s/3:=(by linarith [R])
    calc
     (1-s/3)*(1-7*A)*(1-A)*((k:Z)*(m:Z)) =((1-s/3)*(k:Z))*((1-7*A)*(1-A)*(m:Z)):=by ring
     _<=(h:Z)*(2*(m':Z)):=mul_le_mul aN h1 (by positivity) (j3 _)
     _=2*(h:Z)*(m':Z):=by ring
   have h3:(1-s/2)<=(1-s/3)*(1-7*A)*(1-A)*(1-A):=(by have dw:0<=1-A:=(by linarith [hl,f]);have dx:0<=1-s/3:=(by linarith [R,g]);have ha:1-8*A<=(1-7*A)*(1-A):=(by nlinarith only[pv A]);have hb:1-9*A<=(1-7*A)*(1-A)*(1-A):=(by have dy:=qB ha dw;nlinarith only[dy,pv A]);have hc:=qG hb dx;have hd:1-s/2<=(1-s/3)*(1-9*A):=(by nlinarith only[aD,K,L]);linarith only[hc,hd,show (1-s/3)*((1-7*A)*(1-A)*(1-A))=(1-s/3)*(1-7*A)*(1-A)*(1-A) by ring]);have cv:0<=(1-s/3)*(1-7*A)*(1-A):=(by have:0<=1-s/3:=(by linarith [R]);have:0<=1-7*A:=(by linarith [hl]);have:0<=1-A:=(by linarith);positivity)
   exact (((qB h3 hf.le).trans_eq (by ring)).trans
    ((qG aX cv).trans h2))
  linarith
 have aP:n<=2*(2*(h:Z)*(m':Z)):=(by have:s<=1/4:=R.trans (by linarith);nlinarith only[T,hV0'_R,hf,this]);let w:(Fin h × Bool)->(Fin h × Bool)->Z:=fun p q=>
  if R1.Adj p q then (G.edgeDensity (E p) (E q): Z) else 0
 let dV:Z:=min ((G.minDegree:Z)/(m':Z)) (2*(h:Z));have ⟨hdeg0_lb,hw_deg⟩:=w6 a0 hi hT hh P hM ht (fun i j hij=>(he i j hij).1) a9 E (fun p=>(h8 p).1) D F hw R1 (fun _ _=>pJ) d f L ai (by dsimp only[bn,az,d2];have cV:e^2<=1:=kZ d.le f;nlinarith only[cV,d,f]) hA aD aA b7 (fun v hv=>(hU v hv).1) h2hm'_le_n T;have bA:∀ W I:Fs (Fin h × Bool),Disjoint W I->W∪I=univ->(∀ u∈I,∀ v∈I,¬ R2.Adj u v)->e/3*(2*(h:Z))^2< ((xe R2 W:ℕ): Z)/2:=by
  intro W I dI bU bj;let AV:Fs V:=W.biUnion E∪O;let BV:Fs V:=I.biUnion E;have hP:Disjoint AV BV:=(by refine qT ⟨?_,?_⟩;{rw[zo];intro v h1 h2;rcases jT h1 with ⟨p,hp,dK⟩;rcases jT h2 with ⟨q,hq,aK⟩;exact qP (hw (by intro h;subst h;exact qP dI hp hq)) dK aK};{rw[zo];intro v h1 h2;rcases jT h2 with ⟨q,_,aK⟩;exact (kx h1).2 (jC ⟨q,pz q,aK⟩)});have aQ:AV∪BV=univ:=(by ext v;simp only[AV,BV,O,ps,pa,pq,pz,p5,p8];by_cases hv:∃ c,v∈E c;{rcases hv with ⟨c,db⟩;rcases k3 (bU.symm▸pz c) with hW|hI;{exact pK (pK ⟨c,hW,db⟩)};{exact pL ⟨c,hI,db⟩}};{exact pK (pL hv)});have aG:2*e*n^2<=((xe G AV+xe G BV:ℕ): Z):=(by by_contra cW;push Not at cW;exact bT ⟨AV,BV,hP,aQ,cW⟩);have dA:∑ u∈W.biUnion E,#(G2.nb u∩W.biUnion E)<=xe R2 W*m' ^ 2:=by
   rw[z4 (fun p _ q _ ch=>hw ch)];unfold xe;rw[jO];refine zR fun p hp=>?_
   calc
    ∑ u∈E p,#(G2.nb u∩W.biUnion E) <=∑ u∈E p,#(R2.nb p∩W)*m':=by
      refine zR fun u hu=>?_
      have bB:G2.nb u∩W.biUnion E⊆(R2.nb p∩W).biUnion E:=by
       intro v hv;rcases ky hv with ⟨bW,dL⟩
       rcases jT dL with ⟨q,dM,aK⟩
       exact jC ⟨q,kg ⟨(qb R2 p q).mpr (aa _ _ u (F p hu) v (F q aK) ((qb G2 u v).mp bW)),dM⟩,aK⟩
      calc
       #(G2.nb u∩W.biUnion E)<=#((R2.nb p∩W).biUnion E):=k8 bB
       _<=∑ q∈R2.nb p∩W,#(E q):=jE
       _=#(R2.nb p∩W)*m':=by rw[jj rfl (fun q _=>D q),jk,pb]
    _=#(R2.nb p∩W)*m' ^ 2:=by rw[jk,D p,pb,sq];ring
  have cw:∑ u∈I.biUnion E,#(G2.nb u∩I.biUnion E)=0:=(by refine Finset.sum_eq_zero fun u hu=>?_;rcases jT hu with ⟨p,dN,ck⟩;rw[kM,qD];intro v hv;rcases ky hv with ⟨bW,dO⟩;rcases jT dO with ⟨q,dP,aK⟩;exact bj p dN q dP (aa _ _ u (F p ck) v (F q aK) ((qb G2 u v).mp bW)));have bC:((xe G AV+xe G BV:ℕ): Z)<=((xe R2 W:ℕ): Z)*(m':Z)^2+(d2+A)*n^2+2*(#O:Z)*n:=by
   have hK:∀ (u:V) (S:Fs V),#(G.nb u∩S)<=#(G2.nb u∩S)+(G.degree u-G2.degree u):=by
    intro u S;have bB:G.nb u∩S⊆(G2.nb u∩S)∪(G.nb u\G2.nb u):=fun v hv=>by
     rcases ky hv with ⟨bW,dQ⟩;by_cases h2:v∈G2.nb u;{exact jW _ (kg ⟨h2,dQ⟩)};{exact jG _ (kf ⟨bW,h2⟩)}
    have cX:G2.nb u⊆G.nb u:=fun v hv=> (qb G u v).mpr (hi (hE ((qb G2 u v).mp hv)));have hd:#(G.nb u\G2.nb u)=G.degree u-G2.degree u:=(by rw[zw cX,qa,qa]);exact (k8 bB).trans ((kl _ _).trans (by rw[hd]))
   have cx:xe G AV<=(∑ u∈W.biUnion E,#(G2.nb u∩W.biUnion E))+(∑ u∈W.biUnion E,(G.degree u-G2.degree u))+(∑ u∈W.biUnion E,#(G.nb u∩O))+(∑ u∈O,G.degree u):=(by unfold xe;have c5:Disjoint (W.biUnion E) O:=disjoint_sdiff_self_right.mono_left (qv E (kW W));rw[jl c5];have h1:∑ u∈W.biUnion E,#(G.nb u∩AV)<=(∑ u∈W.biUnion E,#(G2.nb u∩W.biUnion E))+(∑ u∈W.biUnion E,(G.degree u-G2.degree u))+(∑ u∈W.biUnion E,#(G.nb u∩O)):=(by rw[<- qY,<- qY];refine zR fun u _=>?_;have cy:#(G.nb u∩AV)<=#(G.nb u∩W.biUnion E)+#(G.nb u∩O):=(by rw[qO];exact kl _ _);exact cy.trans (zr (hK u (W.biUnion E)) _));have h2:∑ u∈O,#(G.nb u∩AV)<=∑ u∈O,G.degree u:=zR fun u _=>(k8 jc).trans ((qa G) u).le;omega);have cz:xe G BV<=∑ u∈I.biUnion E,(G.degree u-G2.degree u):=by
    unfold xe
    calc
     ∑ u∈I.biUnion E,#(G.nb u∩I.biUnion E) <=∑ u∈I.biUnion E,(#(G2.nb u∩I.biUnion E)+(G.degree u-G2.degree u)):=zR fun u _=>hK u (I.biUnion E)
     _=∑ u∈I.biUnion E,(G.degree u-G2.degree u):=by rw[qY,cw,zero_add]
   have a7:(∑ u∈W.biUnion E,((G.degree u-G2.degree u:ℕ): Z))+(∑ u∈I.biUnion E,((G.degree u-G2.degree u:ℕ): Z))<=(d2+A)*n^2:=by
    have bD:Disjoint (W.biUnion E) (I.biUnion E):=Disjoint.mono_left jd hP;rw[<- jl bD]
    calc
     ∑ u∈W.biUnion E∪I.biUnion E,((G.degree u-G2.degree u:ℕ): Z) <=∑ _u∈W.biUnion E∪I.biUnion E,((d2+A)*n):=by
       refine zR fun u hu=>?_
       have bE:u∉V0:=by
        rcases k3 hu with h1|h1 <;> rcases jT h1 with ⟨p,_,ck⟩
        {exact fun hV=>(kx hV).2 (jC ⟨(h8 p).1,pz _,F p ck⟩)}
        {exact fun hV=>(kx hV).2 (jC ⟨(h8 p).1,pz _,F p ck⟩)}
       have cA:G2.degree u<=G.degree u:=by
        rw[<- qa,<- qa]
        exact k8 fun v hv=>(qb G u v).mpr (hi (hE ((qb G2 u v).mp hv)))
       rw[ks cA];linarith [(hU u bE).2]
     _=(#(W.biUnion E∪I.biUnion E): Z)*((d2+A)*n):=by rw[jk,kF]
     _<=n*((d2+A)*n):=qB (by dsimp only[n];exact_mod_cast qt _) (by positivity)
     _=(d2+A)*n^2:=by ring
   have dB:∑ u∈W.biUnion E,#(G.nb u∩O)<=#O*Fc V:=by
    rw[show ∑ u∈W.biUnion E,#(G.nb u∩O)=xf G (W.biUnion E) O from rfl,xg];unfold xf
    calc
     ∑ v∈O,#(G.nb v∩W.biUnion E)<=∑ _v∈O,Fc V:=zR fun _ _=>qt _
     _=#O*Fc V:=by rw[jk,pb]
   have dC:∑ u∈O,G.degree u<=#O*Fc V:=by
    calc
     ∑ u∈O,G.degree u<=∑ _u∈O,Fc V:=zR fun u _=>(G.degree_lt_card_verts u).le
     _=#O*Fc V:=by rw[jk,pb]
   have be:xe G AV+xe G BV<=xe R2 W*m' ^ 2+(∑ u∈W.biUnion E,(G.degree u-G2.degree u))+(∑ u∈I.biUnion E,(G.degree u-G2.degree u))+2*(#O*Fc V):=(by omega);have cB:((xe G AV+xe G BV:ℕ): Z)<=((xe R2 W:ℕ): Z)*(m':Z)^2+(∑ u∈W.biUnion E,((G.degree u-G2.degree u:ℕ): Z))+(∑ u∈I.biUnion E,((G.degree u-G2.degree u:ℕ): Z))+2*((#O:Z)*n):=(by dsimp only[n];exact_mod_cast be);linarith
  have cY:2*(#O:Z)*n<=s*n^2:=(by rw[sq];nlinarith only[T,hf]);have bF:e*n^2<=((xe R2 W:ℕ): Z)*(m':Z)^2:=(by have bG:d2+A+s<=e:=(by dsimp only[d2];linarith);have bH:0<=n^2:=pv n;nlinarith only[aG,bC,cY,bG,bH]);have cC:(m':Z)^2*(2*(h:Z))^2<=n^2:=(by have h1:(m':Z)*(2*(h:Z))<=n:=(by linarith);have h2:0<=(m':Z)*(2*(h:Z)):=(by positivity);have h3:((m':Z)*(2*(h:Z)))^2<=n^2:=(by nlinarith only[h1,h2,hf]);linarith only[h3,show ((m':Z)*(2*(h:Z)))^2=(m':Z)^2*(2*(h:Z))^2 by ring]);have cZ:e*((2*(h:Z))^2*n^2)<=((xe R2 W:ℕ): Z)*n^2:=(by have h1:e*n^2*(2*(h:Z))^2<=((xe R2 W:ℕ): Z)*((m':Z)^2*(2*(h:Z))^2):=(by have d0:0<=(2*(h:Z))^2:=(by positivity);nlinarith only[bF,d0]);have h2:((xe R2 W:ℕ): Z)*((m':Z)^2*(2*(h:Z))^2)<=((xe R2 W:ℕ): Z)*n^2:=qG cC (j3 _);linarith);have bf:0< n^2:=kp hf;have d3:e*(2*(h:Z))^2<=((xe R2 W:ℕ): Z):=(by have cD:(e*(2*(h:Z))^2)*n^2<=((xe R2 W:ℕ): Z)*n^2:=(by linarith);exact zd cD bf);have bI:0< (2*(h:Z))^2:=(by positivity);nlinarith only[d3,d,bI]
 have cE:=wa R1 R2 cl w d f b8 (by dsimp only[az,d2];linarith) ai.le (by dsimp only[bn];rfl) hdeg0_lb (kD _ _) (fun p q=>by dsimp only[w];split_ifs <;> [exact edgeDensity_nonneg' G _ _;norm_num]) (fun p q=>by dsimp only[w];split_ifs <;> [exact edgeDensity_le_one' G _ _;norm_num])
  (fun p q=>by
   dsimp only[w];by_cases h:R1.Adj p q;{simp[h,h.symm,jx]}
   {have h':¬ R1.Adj q p:=fun dS=>h dS.symm;simp[h,h']})
  (fun p q h=>by simp[w,h])
  (fun p q h=>by simp only[w,cl h,↓reduceIte];exact bc p q h)
  hw_deg bd bA
 set cm:ℕ:=Nat.floor (h9*(2*(h:Z)));have c6:yv (xU R1) cm:=(by have au:az*e^2*(2*(h:Z))/8000=h9*(2*(h:Z)):=(by dsimp only[h9];ring);simpa only[cm,<- au] using cE);have c7:16/(θ*Q)<=(m':Z):=wA (((by omega:_<=_+2).trans ((kE _ _).trans (kY _ _))).trans t);obtain ⟨hZ,ae,af,aJ,aV,al⟩:=w7 hh E D (by positivity:0 < ε_sr) hk a2 hg hG (by dsimp only[ε_sr];linarith) bu d5 (((kY _ _).trans (kY _ _)).trans t) c7 h2hm'_le_n;let U:Fs V:=O∪uB hZ;have bJ:(#U:Z)< o*n:=(by have cF:θ<=o/4:=(kD _ _).trans (kX _ _);nlinarith only[al,T,R,cF,hf,r]);refine ⟨U,bJ,?_⟩;intro l da dJ x y ci cj bk bV;have ak:(k:Z)/2<=(h:Z):=(by have cG:s<=1/4:=R.trans (by linarith);nlinarith only[aN,cG,ap]);have aR:32/h9<=2*(h:Z):=(by have h1:=wA (a:=64) (b:=h9) (((by omega:_<=_+32).trans ((kY _ _).trans (kE _ _))).trans aS);linarith only[h1,ak,show 64/h9=2*(32/h9) by ring]);have a8:16/e<=2*(h:Z):=(by have h1:=wA (a:=32) (b:=e) (((by omega:_<=_+8).trans ((kE _ _).trans (kE _ _))).trans aS);linarith only[h1,ak,show 32/e=2*(16/e) by ring]);have ⟨hLmax_ε,hForb_bound⟩:=wF (mult_h:=2) (K_F:=16) (L_ub:=L_ub) (ε_sr:=ε_sr) hT pP aL rfl L (by norm_num) aR (by simpa[show 8*(16:Z)*L_ub=128*L_ub by ring] using am) (wB (by positivity:0 < ε_sr) (((by omega:_<=_+4).trans ((kE _ _).trans ((kY _ _).trans (kE _ _)))).trans t));have bK:(16*C+40:Z)<=Real.sqrt s*(m':Z):=wB (zW L) (((by omega:_<=_+4).trans ((kY _ _).trans ((kY _ _).trans ((kE _ _).trans (kE _ _))))).trans t);have bL:(2*C:Z)<=min (Q/4) (1/32)*(m':Z):=wB (pN (by positivity) (by norm_num)) (((by omega:_<=_+4).trans ((kE _ _).trans ((kY _ _).trans ((kE _ _).trans (kE _ _))))).trans t);have bM:3*ε_sr*(m':Z)<=(Nat.floor (hB*(m':Z)): Z):=wG hO hh (by dsimp only[ε_sr];linarith) (((by omega:_<=_+4).trans ((kY _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _))))).trans t);have bN:(#O:Z)<=s*(2*(h:Z))*(m':Z):=(by nlinarith only[T,aP,L]);have bg:((#O+h+C+1:ℕ): Z)<=2*s*(2*(h:Z))*(m':Z):=(by have h1:=wB (a:=(C:Z)+2) L (((by omega:Nat.ceil (((C:Z)+2)/s)<=Nat.ceil (((C:Z)+2)/s)+4).trans ((kY _ _).trans ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _)))))).trans t);have dD:(1:Z)<=(h:Z):=(by exact_mod_cast hT);have dE:(0:Z)<=(C:Z):=j3 C;have h2:(h:Z)+(C:Z)+1<=s*(2*(h:Z))*(m':Z):=(by nlinarith only[dD,dE,h1]);push_cast;linarith);have aH:(2*(C:Z))*hB<=min (Q/8) (1/8):=wI hk (by norm_num:(0:Z)< 1) pP;have c8:∀ z∈O,e/2*(2*(h:Z)*(m':Z))<=(#(G.nb z∩(uB E\U)): Z) - (2*(C:Z))*hB*(m':Z)-(2*(C:Z)):=w8 a0 hh E hZ d b7 h2hm'_le_n a8
   (by
     have cH:θ<=e/16:=(kD _ _).trans ((kD _ _).trans (kX _ _))
     nlinarith only[al,T,hz,cH,hf])
   (aH.trans (kD _ _))
   (bL.trans (qB (kD _ _) bb.le))
 obtain ⟨P0,ce,cf,cg,bR,bi,bS⟩:=w3 hT hh da dJ E hZ D hw ae O (zj (kW _)) (fun c=>by rw[zo];intro v h1 h2;exact (kx h1).2 (jC ⟨c,pz c,h2⟩)) R1 (by positivity:0 < ε_sr) hk (by dsimp only[ε_sr,Q];linarith) d f (by dsimp only[ε_sr];linarith) L hg hO (pM (kX _ _) ((kD _ _).trans ((kD _ _).trans (kD _ _)))) aJ bu bv c6 bN hLmax_ε hForb_bound bg bK
   (by
    have h1:4*Real.sqrt s<=e/8:=(by linarith);have h2:2<=e/8*(2*(h:Z)):=(by have:=(pc d).mp a8;linarith)
    nlinarith only[h1,h2,show (0:Z)<=2*(h:Z) by positivity])
   (pM (by linarith) (by linarith)) aH bM bL c8
   x y ci cj bk bV
 exact w9 da E hZ D hw ae hg rfl (by dsimp only[ε_sr];linarith) af (wH hg av (((by omega:_<=_+4).trans ((kY _ _).trans ((kY _ _).trans (kE _ _)))).trans t)) aV (d4 G) P0 x y ce cf cg bR bi false bS
lemma wL {h:ℕ}(e:Sg (Fin h × Bool))(b:Bool)(L:List (Fin h))(d:yt (fun i j:Fin h=>i≠j/\e.Adj (i,!b) (j,b)) L): yt (xU e) (L.map fun i=>(i,b)):=by
 induction L with
 | nil=>trivial
 | cons a rest ih=> cases rest with | nil=>trivial | cons c tail=> exact ⟨⟨d.1.1,d.1.2⟩,ih d.2⟩
lemma wM {G:Sg V}[Dr G.Adj]{h B p Lmax:ℕ}(C:0< B)(g:Fin h × Bool->Fs V)(x:∀ c,#(g c)=B)(t:Pairwise fun c1 c2=>Disjoint (g c1) (g c2))(U:Sg (Fin h × Bool))[Dr U.Adj]{ε_sr u q d:Z}(J:0 < ε_sr)(O:0< u)(W:16*ε_sr<=u)(D:0< q)(l:d=Real.sqrt q*(B:Z))(K:∀ i:Fin h,G.IsUniform ε_sr (g (i,false)) (g (i,true))/\u<=(G.edgeDensity (g (i,false)) (g (i,true)): Z))(E:∀ c1 c2,U.Adj c1 c2->G.IsUniform ε_sr (g c1) (g c2)/\u<=(G.edgeDensity (g c1) (g c2): Z))(b:Bool)(F:yv (fun i j:Fin h=>i≠j/\U.Adj (i,!b) (j,b)) p)(y:h/(p-p/2+1)+2<=Lmax)(A:(4*(Lmax:Z)+10)<=ε_sr*(B:Z))(m:36*(Lmax:Z)*Real.sqrt q*(2*(h:Z))<=((p/2:ℕ): Z))(k a e:Fs V)(ep:Fin h->ℕ)(X:(#a:Z)<=18*(Lmax:Z)*q*(2*(h:Z))*(B:Z))(Y:∀ c,#(a∩g c)<=Nat.ceil d+4+4*ep c.1)(r:∀ c,(#((a∪k∪e)∩g c): Z)<=(B:Z)/2)(M N:Fin h)(n o:V)(P R:Fs V)(h0:n∈g (M,b))(h4:o∈g (N,!b))(h6:n≠o)(v:n∉a∪e)(w:o∉a∪e)(H:P⊆(G.nb n∩g (M,!b))\(a∪(k\(P∪R∪{n,o}))∪e))(I:R⊆(G.nb o∩g (N,b))\(a∪(k\(P∪R∪{n,o}))∪e))(S:2*ε_sr*(B:Z)<=(#P:Z))(T:2*ε_sr*(B:Z)<=(#R:Z)): ∃ L:List V,x4 G L/\L.head?=some n/\L.getLast?=some o/\L.length<=4*Lmax/\Disjoint L.tf (a∪(k\(P∪R∪{n,o}))∪e)/\L.tf⊆uB g/\(∀ i:Fin h,#(L.tf∩g (i,false))=#(L.tf∩g (i,true)))/\(∀ c:Fin h × Bool,#(L.tf∩g c)<=2)/\(∀ c:Fin h × Bool,#((a∪L.tf)∩g c)<=Nat.ceil d+4+4*(ep c.1+(if c.1=M then 1 else 0)+(if c.1=N then 1 else 0))):=by
 have hK:(0:Z)< (B:Z):=jo C;have ha:0< d:=(by rw[l];positivity);let h8:Fs (Fin h):=uF fun i=> d<=(#(a∩g (i,false)): Z)\/d<=(#(a∩g (i,true)): Z);have hm:#(h8 \ {M,N})<=p/2:=(by let h9:=uF fun c:Fin h × Bool=> d<=(#(a∩g c): Z)\/d<=(#(a∩g (c.1,!c.2)): Z);have hL:=wk g t a ha X;have hF:2*(18*(Lmax:Z)*q*(2*(h:Z))*(B:Z))/d=36*(Lmax:Z)*Real.sqrt q*(2*(h:Z)):=(by rw[l];have hY:=(zW D).ne';field_simp;rw[kv D.le];ring);rw[hF] at hL;have hp:h8.image (fun i=>(i,false))⊆h9:=(by intro c hc;rcases kz hc with ⟨i,hi,rfl⟩;exact jS ⟨pz _,(kh hi).2⟩);have hM:#h8<=#h9:=(by rw[<- qU h8 (f:=fun i=>(i,false)) (fun _ _ h=>(kT h).1)];exact k8 hp);have hN:(#(h8 \ {M,N}): Z)<=(#h9:Z):=(by exact_mod_cast (k8 kA).trans hM);exact_mod_cast hN.trans (hL.trans m));obtain ⟨Qi,hA,hB,hn,ho,ht,hg,hk⟩:=xW F h8 M N hm;rw[qk] at hg;let Q:List (Fin h × Bool):=Qi.map fun i=>(i,b);have hG:Q≠[]:=(by simp[Q,hB]);have hh:Q.Nodup:=hA.map (fun _ _ h=>(kT h).1);have he:Q.head?=some (M,b):=(by simp[Q,List.head?_map,hn]);have hf:Q.getLast?=some (N,b):=(by simp[Q,List.getLast?_map,ho]);have hy:yt (xU U) Q:=wL U b Qi ht;have hH:Q.length<=Lmax:=(by simpa[Q] using hg.trans y);let h7:=a∪(k\(P∪R∪{n,o}))∪e;have hd:∀ c,(#(h7∩g c): Z)<=(B:Z)/2:=fun c=>by
  have hp:h7∩g c⊆(a∪k∪e)∩g c:=(by intro z hz;rcases ky hz with ⟨h1,hC⟩;simp only[h7,ps,pq] at h1;refine kg ⟨?_,hC⟩;rcases h1 with (h|⟨h,_⟩)|h <;> simp[h]);exact (j4 (k8 hp)).trans (r c)
 have hq:n∉h7:=(by intro h;simp only[h7,ps,pq] at h;rcases h with (h1|⟨_,h2⟩)|h3;{exact v (jW _ h1)};{exact h2 (pL (jF _ _))};{exact v (jG _ h3)});have hr:o∉h7:=(by intro h;simp only[h7,ps,pq] at h;rcases h with (h1|⟨_,h2⟩)|h3;{exact w (jW _ h1)};{exact h2 (pL (je (zH _)))};{exact w (jG _ h3)});have hj:(4*Q.length+10:Z)<=ε_sr*(B:Z):=(by have h1:(4*Q.length+10:Z)<=(4*(Lmax:Z)+10):=(by exact_mod_cast (by omega:4*Q.length+10<=4*Lmax+10));linarith);obtain ⟨L,hI,hu,hv,hR,hw,hD,hl,hE⟩:=xV g x t J O W E K Q hG hy hj h7 hd n o (fun c0 hc0=>by rw[he] at hc0;cases Option.some.inj hc0;exact h0) (fun cl hcl=>by rw[hf] at hcl;cases Option.some.inj hcl;exact h4) hq hr h6 P R (fun c0 hc0=>by rw[he] at hc0;cases Option.some.inj hc0;exact ⟨H,S⟩) (fun cl hcl=>by rw[hf] at hcl;cases Option.some.inj hcl;exact ⟨I,T⟩);have hs:∀ c:Fin h × Bool,#(L.tf∩g c)<=2:=by
  intro ⟨i,s⟩;have hW:#(L.tf∩g (i,s))<=2*(Q.count (i,s)+Q.count (i,!s)):=hl (i,s);by_cases hO:s=b
  {
   subst hO;have h1:Q.count (i,s)<=1:=List.nodup_iff_count_le_one.mp hh (i,s)
   have h2:Q.count (i,!s)=0:=List.count_eq_zero.mpr (by
    simp only[Q,kw,not_exists,not_and];intro j _ hJ
    have hb:=(kT hJ).2;cases s <;> cases hb)
   omega
  }
  {
   have h1:Q.count (i,s)=0:=List.count_eq_zero.mpr (by
    simp only[Q,kw,not_exists,not_and];intro j _ hJ
    exact hO (kT hJ).2.symm)
   have h2:Q.count (i,!s)<=1:=List.nodup_iff_count_le_one.mp hh (i,!s);omega
  }
 refine ⟨L,hI,hu,hv,by omega,hw,?_,hD,hs,?_⟩;{refine hE.trans fun z hz=>?_;rcases jT hz with ⟨c,_,hV⟩;rcases k3 hV with h|h;{exact jC ⟨c,pz c,h⟩};{exact jC ⟨(c.1,!c.2),pz _,h⟩}}
 {
  exact wj g a L.tf Q (M,b) (N,b) d ep hh
   (fun z hz hforb=>by
    rcases List.mem_map.mp hz with ⟨i,hi,rfl⟩;have hS:i∈h8:=by
     refine jS ⟨pz i,?_⟩
     cases b
     {simpa only[jR] using hforb};{exact Or.symm (by simpa only[kd] using hforb)}
    rcases hk i hi hS with rfl|rfl <;> [exact pK rfl;exact pL rfl])
   hl Y
 }
set_option maxHeartbeats 800000 in
lemma wN {G:Sg V}[Dr G.Adj]{h F U Lmax:ℕ}(u:0< h)(B:0< F)(l:Fin h × Bool->Fs V)(r:∀ c,#(l c)=F)(C:Pairwise fun c1 c2=>Disjoint (l c1) (l c2))(R1:Sg (Fin h × Bool))[Dr R1.Adj]{ε_sr H O v:Z}(s:0 < ε_sr)(I:0< H)(W:16*ε_sr<=H)(h6:8/H<=(F:Z))(P:0< O)(t:v=Real.sqrt O*(F:Z))(w:∀ i:Fin h,G.IsUniform ε_sr (l (i,false)) (l (i,true))/\H<=(G.edgeDensity (l (i,false)) (l (i,true)): Z))(E:∀ c1 c2,R1.Adj c1 c2->G.IsUniform ε_sr (l c1) (l c2)/\H<=(G.edgeDensity (l c1) (l c2): Z))(Q:∀ b:Bool,yv (fun i j:Fin h=>i≠j/\R1.Adj (i,!b) (j,b)) U)(D:h/(U-U/2+1)+2<=Lmax)(n:(4*(Lmax:Z)+10)<=ε_sr*(F:Z))(o:36*(Lmax:Z)*Real.sqrt O*(2*(h:Z))<=((U/2:ℕ): Z))(f a g:Fs V)(ep:Fin h->ℕ)(Y:(#a:Z)+4*(Lmax:Z)+1<=18*(Lmax:Z)*O*(2*(h:Z))*(F:Z))(h0:∀ c,#(a∩l c)<=Nat.ceil v+4+4*ep c.1)(A:∀ c,(#((a∪f∪g)∩l c): Z)+4*(Lmax:Z)+4<=(F:Z)/4)(d e:Fin h × Bool)(q m:V)(X R:Fs V)(h7:q∈l d)(h8:m∈l e)(he:q≠m)(J:q∉a∪g)(K:m∉a∪g)(M:X⊆(G.nb q∩l (d.1,!d.2)) \ (a∪(f\(X∪R∪{q,m}))∪g))(N:R⊆(G.nb m∩l (e.1,!e.2)) \ (a∪(f\(X∪R∪{q,m}))∪g))(h4:(5/2)*ε_sr*(F:Z)<=(#X:Z))(h5:(5/2)*ε_sr*(F:Z)<=(#R:Z)): ∃ L:List V,x4 G L/\L.head?=some q/\L.getLast?=some m/\L.length<=8*Lmax+1/\Disjoint L.tf (a∪(f\(X∪R∪{q,m}))∪g)/\L.tf⊆uB l/\(∀ c:Fin h × Bool,#(L.tf∩l c)<=5)/\(∀ i:Fin h,i≠⟨0,u⟩->#(L.tf∩l (i,false))=#(L.tf∩l (i,true)))/\((#(L.tf∩l (⟨0,u⟩,false)): ℤ)-(#(L.tf∩l (⟨0,u⟩,true)): ℤ)=if d.2=e.2 then (if d.2 then -1 else 1) else 0)/\(∀ c:Fin h × Bool,#((a∪L.tf)∩l c)<=Nat.ceil v+4+4*(ep c.1+(if c.1=d.1 then 1 else 0)+(if c.1=e.1 then 1 else 0)+(if d.2=e.2/\c.1=⟨0,u⟩ then 2 else 0))):=by
 have hm:(0:Z)< (F:Z):=jo B;have ab:∀ c,(#((a∪f∪g)∩l c): Z)<=(F:Z)/2:=fun c=>by
  have hq:=A c;have hL0:(0:Z)<=4*(Lmax:Z)+4:=(by positivity);linarith
 by_cases hC:d.2=e.2
 {
  let b:=d.2;let i0:Fin h:=⟨0,u⟩;have ac:m∈l (e.1,b):=(px rfl hC.symm:e=(e.1,b))▸h8;have hu:R⊆(G.nb m∩l (e.1,!b)) \ (a∪(f\(X∪R∪{q,m}))∪g):=(show (e.1,!e.2)=(e.1,!b) by rw[<- hC])▸N;let ho:Fs V:=a∪f∪g∪{q,m};have hn:∀ (S T:Fs V) (k:ℕ),S⊆a∪f∪g∪T->#T<=k->(k:Z)<=4*(Lmax:Z)+4->∀ c,(#(S∩l c): Z)<=(F:Z)/4:=fun S T k hS hTk hk c=>by
   have ht:S∩l c⊆((a∪f∪g)∩l c)∪T:=fun z hz=>by
     rcases ky hz with ⟨bA,hr⟩;rcases k3 (hS bA) with h1|h2;{exact jW _ (kg ⟨h1,hr⟩)};{exact jG _ h2}
   have hT:(#(S∩l c): Z)<=(#((a∪f∪g)∩l c): Z)+(k:Z):=(by exact_mod_cast (k8 ht).trans ((kl _ _).trans (zy hTk _)));linarith only[hT,A c,hk]
  have a4:∀ c,(#(ho∩l c): Z)<=(F:Z)/4:=hn ho {q,m} 2 pm kV (by push_cast;linarith [j3 (α:=Z) Lmax]);have b6:G.IsUniform ε_sr (l (i0,b)) (l (i0,!b))/\H<=(G.edgeDensity (l (i0,b)) (l (i0,!b)): Z):=by
   cases hb:b
   {exact w i0};{exact ⟨(w i0).1.symm,by rw[jx];exact (w i0).2⟩}
  obtain ⟨p,hp,q1,bk,q2,bl,bm,b3,b4,aH,aI⟩:=wi s I W h6 (r (i0,b)) (r (i0,!b)) b6 (a4 (i0,b)) (a4 (i0,!b));have aP:p∈l (i0,b):=(kx hp).1;have hI:p∉ho:=(kx hp).2;have bf:q1∈l (i0,!b):=(kx bk).1;have hG:q1∉ho:=(kx bk).2;have bg:q2∈l (i0,!b):=(kx bl).1;have hH:q2∉ho:=(kx bl).2;have an:p≠q1:=G.ne_of_adj b3;have ao:p≠q2:=G.ne_of_adj b4;have ap:q≠q1:=fun h=>hG (jG _ (h▸jF _ _));have aq:q2≠m:=fun h=>hH (jG _ (h▸je (zH _)));let aC:Fs V:=G.nb q1∩(l (i0,b)\ho);let hh:Fs V:=g∪{p,q2,m};have ah:#({p,q2,m}: Fs V)<=3:=(jV _ _).trans (zr kV 1);have b7:∀ c,(#((a∪f∪hh)∩l c): Z)<=(F:Z)/2:=fun c=>
   (hn (a∪f∪hh) {p,q2,m} 3 (by intro z hz;simp only[hh,ps] at hz ⊢;tauto) ah
     (by push_cast;linarith [j3 (α:=Z) Lmax]) c).trans (by linarith)
  have hO:∀ S:Fs V,(5/2)*ε_sr*(F:Z)<=(#S:Z)->2*ε_sr*(F:Z)<=(#(S \ {p,q2,m}): Z):=fun S hS=>by
   have ht:S⊆(S \ {p,q2,m})∪{p,q2,m}:=fun z hz=>by
     by_cases h:z∈({p,q2,m}: Fs V) <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   have hT:(#S:Z)<=(#(S \ {p,q2,m}): Z)+3:=(by exact_mod_cast (k8 ht).trans ((kl _ _).trans (zy ah _)));linarith only[hT,hS,n,j3 (α:=Z) Lmax]
  have aQ:=hO X h4;have ar:aC \ {p,q2,m}⊆(G.nb q1∩l (i0,b)) \ (a∪(f\((X \ {p,q2,m})∪(aC \ {p,q2,m})∪{q,q1}))∪hh):=(by intro z hz;rcases kx hz with ⟨bB,hQ⟩;rcases ky bB with ⟨ag,aN⟩;rcases kx aN with ⟨hr,hs⟩;refine kf ⟨kg ⟨ag,hr⟩,?_⟩;simp only[hh,ho,ps,pq,pO] at hs ⊢;exact ⟨⟨hs.1.1.1,fun ⟨hzA,_⟩=>hs.1.1.2 hzA⟩,hs.1.2,hQ⟩);have aR:=hO aC (by linarith);have ad:X \ {p,q2,m}⊆(G.nb q∩l (d.1,!b)) \ (a∪(f\((X \ {p,q2,m})∪(aC \ {p,q2,m})∪{q,q1}))∪hh):=(by intro z hz;rcases kx hz with ⟨b5,hQ⟩;rcases kx (M b5) with ⟨ag,hD⟩;refine kf ⟨ag,?_⟩;simp only[hh,ps,pq,pO] at hD ⊢;exact ⟨⟨hD.1.1,fun ⟨_,h⟩=>h.1.1 ⟨b5,hQ⟩⟩,hD.2,hQ⟩);have aD:q∉a∪hh:=(by intro h;simp only[hh,ps,pl,km] at h;rcases h with h1|h2|rfl|rfl|rfl;{exact J (jW _ h1)};{exact J (jG _ h2)};{exact hI (jG _ (jF _ _))};{exact hH (jG _ (jF _ _))};{exact he rfl});have au:q1∉a∪hh:=(by intro h;simp only[hh,ps,pl,km] at h;rcases h with h1|h2|rfl|rfl|rfl;{exact hG (jW _ (jW _ (jW _ h1)))};{exact hG (jW _ (jG _ h2))};{exact an rfl};{exact bm rfl};{exact hG (jG _ (je (zH _)))});have ae:(#a:Z)<=18*(Lmax:Z)*O*(2*(h:Z))*(F:Z):=(by have hL0:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith);obtain ⟨L1,aj,hJ,az,bn,hv,aJ,a9,hK,aY⟩:=wM B l r C R1 s I W P t w E b (Q b) D n o f a hh ep ae h0 b7 d.1 i0 q q1 (X \ {p,q2,m}) (aC \ {p,q2,m}) h7 bf ap aD au ad ar aQ aR;let hf:Fs V:=a∪insert p L1.tf;let b8:Fin h->ℕ:=fun i=>ep i+(if i=d.1 then 1 else 0)+(if i=i0 then 1 else 0);have aS:∀ c:Fin h × Bool,#(hf∩l c)<=Nat.ceil v+4+4*b8 c.1:=(by intro c;by_cases hc:c=(i0,b);{subst hc;have h1:#(hf∩l (i0,b))<=#(a∩l (i0,b))+#(L1.tf∩l (i0,b))+1:=(by have ht:hf∩l (i0,b)⊆(a∩l (i0,b))∪(L1.tf∩l (i0,b))∪{p}:=(by intro z hz;rcases ky hz with ⟨a0,hr⟩;rcases k3 a0 with h1|h2;{exact jW _ (jW _ (kg ⟨h1,hr⟩))};{rcases mem_insert.mp h2 with rfl|h3;{exact jG _ (zH _)};{exact jW _ (jG _ (kg ⟨h3,hr⟩))}});exact (k8 ht).trans ((kl _ _).trans (by rw[jU];exact zr (kl _ _) 1)));have h2:#(a∩l (i0,b))<=Nat.ceil v+4+4*ep i0:=h0 (i0,b);have h3:=hK (i0,b);change #(hf∩l (i0,b))<=Nat.ceil v+4+4*(ep i0+(if i0=d.1 then 1 else 0)+(if i0=i0 then 1 else 0));simp only[↓reduceIte];omega};{have aT:p∉l c:=fun bu=>qP (C hc) bu aP;have av:hf∩l c=(a∪L1.tf)∩l c:=(by ext z;simp only[hf,pr,ps,pl];constructor;{rintro ⟨h1|rfl|h2,hr⟩;{exact ⟨pK h1,hr⟩};{exact (aT hr).elim};{exact ⟨pL h2,hr⟩}};{rintro ⟨h1|h2,hr⟩;{exact ⟨pK h1,hr⟩};{exact ⟨pL (pL h2),hr⟩}});rw[av];exact aY c});have b9:(#hf:Z)<=18*(Lmax:Z)*O*(2*(h:Z))*(F:Z):=(by have h1:#hf<=#a+(4*Lmax+1):=(by have ha:#hf<=#a+#(insert p L1.tf):=kl _ _;have hb:#(insert p L1.tf)<=L1.length+1:=(jV _ _).trans (zr (qi L1) 1);omega);have bw:(#hf:Z)<=(#a:Z)+4*(Lmax:Z)+1:=(by exact_mod_cast h1);linarith);have ba:∀ c,(#((hf∪f∪g)∩l c): Z)<=(F:Z)/2:=fun c=>
   (hn (hf∪f∪g) (insert p L1.tf) (4*Lmax+1) (by intro z hz;simp only[hf,ps] at hz ⊢;tauto)
     ((jV _ _).trans (by have:=qi L1;omega))
     (by push_cast;linarith) c).trans (by linarith)
  let a5:Fs V:=(G.nb q2∩(l (i0,b)\ho))\insert p L1.tf;let a2:Fs V:=R\(insert p L1.tf∪{q2});have aU:2*ε_sr*(F:Z)<=(#a5:Z):=by
   have ht:G.nb q2∩(l (i0,b)\ho)⊆a5∪insert p L1.tf:=fun z hz=>by
     by_cases h:z∈insert p L1.tf <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]
   have bb:#(G.nb q2∩(l (i0,b)\ho))<=#a5+(4*Lmax+1):=(k8 ht).trans ((kl _ _).trans (zy ((jV _ _).trans (by have:=qi L1;omega)) _));have hT:(#(G.nb q2∩(l (i0,b)\ho)): Z)<=(#a5:Z)+4*(Lmax:Z)+1:=(by exact_mod_cast bb);linarith
  have aV:2*ε_sr*(F:Z)<=(#a2:Z):=(by have ht:R⊆a2∪((L1.tf∩l (e.1,!b))∪{p,q2}):=(by intro z hz;by_cases h1:z∈a2;{exact jW _ h1};{refine jG _ ?_;have hr:z∈l (e.1,!b):=(ky (kx (hu hz)).1).2;have b2:z∈insert p L1.tf∪{q2}:=(by by_contra bh;exact h1 (kf ⟨hz,bh⟩));simp only[ps,pl,km] at b2 ⊢;rcases b2 with (rfl|hL)|rfl;{exact pL (pK rfl)};{exact pK (kg ⟨hL,hr⟩)};{exact pL (pL rfl)}});have bb:#R<=#a2+4:=(by have h1:=(k8 ht).trans ((kl _ _).trans (zy ((kl _ _).trans (jP (hK (e.1,!b)) kV)) _));omega);have hT:(#R:Z)<=(#a2:Z)+4:=(by exact_mod_cast bb);have hL0:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith);have aw:a5⊆(G.nb q2∩l (i0,!!b)) \ (hf∪(f\(a5∪a2∪{q2,m}))∪g):=(by intro z hz;rcases kx hz with ⟨a0,b0⟩;rcases ky a0 with ⟨ag,aN⟩;rcases kx aN with ⟨hr,hR⟩;refine kf ⟨kg ⟨ag,by simpa using hr⟩,?_⟩;simp only[hf,ho,ps,pq,pO] at hR ⊢;exact ⟨⟨⟨hR.1.1.1,b0⟩,fun ⟨hzA,_⟩=>hR.1.1.2 hzA⟩,hR.1.2⟩);have ax:a2⊆(G.nb m∩l (e.1,!b)) \ (hf∪(f\(a5∪a2∪{q2,m}))∪g):=(by intro z hz;rcases kx hz with ⟨bp,am⟩;rcases kx (hu bp) with ⟨ag,hD⟩;refine kf ⟨ag,?_⟩;simp only[hf,ps,pq,pO] at hD am ⊢;exact ⟨⟨⟨hD.1.1,am.1⟩,fun ⟨_,h⟩=>h.1.2 hz⟩,hD.2⟩);have ay:q2∉hf∪g:=(by intro h;simp only[hf,ps,pl] at h;rcases h with (h1|rfl|hL1)|hE;{exact hH (jW _ (jW _ (jW _ h1)))};{exact ao rfl};{exact qP hv hL1 (jG _ (jG _ (je (jF _ _))))};{exact hH (jW _ (jG _ hE))});have aE:m∉hf∪g:=(by intro h;simp only[hf,ps,pl] at h;rcases h with (h1|rfl|hL1)|hE;{exact K (jW _ h1)};{exact hI (jG _ (je (zH _)))};{exact qP hv hL1 (jG _ (jG _ (je (je (zH _)))))};{exact K (jG _ hE)});obtain ⟨L2,ak,hM,aA,bo,hN,aL,aa,aB,aZ⟩:=wM B l r C R1 s I W P t w E (!b) (Q (!b)) D n o f hf g b8 b9 aS ba i0 e.1 q2 m a5 a2 bg (by simpa using ac) aq ay aE aw ax aU aV;let L:List V:=L1++[p]++L2;have aW:L1≠[]:=(by intro h;rw[h] at hJ;simp at hJ);have aX:L2≠[]:=(by intro h;rw[h] at hM;simp at hM);have a6:p∉L1:=fun h=>qP hv (qc h) (jG _ (jG _ (jF _ _)));have a7:p∉L2:=fun h=>qP hN (qc h) (jW _ (jW _ (jG _ (jF _ _))));have hP:Disjoint L1.tf L2.tf:=(by rw[zo];intro z a0 be;exact qP hN be (jW _ (jW _ (jG _ (je a0)))));have a8:x4 G (L1++[p]):=
   ⟨List.nodup_append.mpr ⟨aj.1,zt p,fun x hx y hy av=>by
     rw[List.mem_singleton.mp hy] at av;subst av;exact a6 hx⟩,
    yu aj.2 az b3.symm⟩
  have af:x4 G L:=by
   have bc:∀ x∈L1++[p],x∉L2:=fun x hx h2=>by
     rcases z9 hx with h1|h1;{exact qP hP (qc h1) (qc h2)};{rw[List.mem_singleton.mp h1] at h2;exact a7 h2}
   have aF:(L1++[p]).getLast?=some p:=(by simp);refine ⟨List.nodup_append.mpr ⟨a8.1,ak.1,fun x hx y hy av=>bc x hx (av▸hy)⟩,x6 a8.2 ak.2 aF hM b4⟩
  have hV:L.head?=some q:=(by dsimp only[L];rw[zZ,q8 _ aW];exact hJ);have hW:L.getLast?=some m:=(by dsimp only[L];rw[qz _ aX];exact aA);have hl:L.tf=L1.tf∪{p}∪L2.tf:=(by ext z;simp only[L,qe,j9,zB,ps,km]);have hX:Disjoint L.tf (a∪(f\(X∪R∪{q,m}))∪g):=(by rw[hl,zo];intro z hz hY;rcases k3 hz with bC|be;{rcases k3 bC with a0|bD;{refine qP hv a0 ?_;simp only[hh,ps,pq] at hY ⊢;rcases hY with (hU|⟨hA,hZ⟩)|hE;{exact pK (pK hU)};{refine pK (pL ⟨hA,?_⟩);intro h3;simp only[ps,pq,pl,km] at h3 hZ;rcases h3 with ((⟨bE,_⟩|⟨br,_⟩)|rfl|rfl);{exact hZ (pK (pK bE))};{exact (kx (ky br).2).2 (jW _ (jW _ (jG _ hA)))};{exact hZ (pL (pK rfl))};{exact hG (jW _ (jW _ (jG _ hA)))}};{exact pL (pK hE)}};{rw[jt bD] at hY;simp only[ho,ps,pq] at hI hY;rcases hY with (hU|⟨hA,_⟩)|hE;{exact hI (pK (pK (pK hU)))};{exact hI (pK (pK (pL hA)))};{exact hI (pK (pL hE))}}};{refine qP hN be ?_;simp only[hf,ps,pq] at hY ⊢;rcases hY with (hU|⟨hA,hZ⟩)|hE;{exact pK (pK (pK hU))};{refine pK (pL ⟨hA,?_⟩);intro h3;simp only[ps,pq,pl,km] at h3 hZ;rcases h3 with ((bs|bt)|rfl|rfl);{exact (kx (ky (kx bs).1).2).2 (jW _ (jW _ (jG _ hA)))};{exact hZ (pK (pL (kx bt).1))};{exact hH (jW _ (jW _ (jG _ hA)))};{exact hZ (pL (pL rfl))}};{exact pL hE}});have a3:L.tf⊆uB l:=(by rw[hl];exact k6 (k6 aJ (singleton_subset_iff.mpr (jC ⟨(i0,b),pz _,aP⟩))) aL);have hg:∀ c:Fin h × Bool,#(L.tf∩l c)=#(L1.tf∩l c)+(if c=(i0,b) then 1 else 0)+#(L2.tf∩l c):=(by intro c;rw[hl,qF,qF];have bx:Disjoint (L1.tf∩l c) ({p}∩l c):=ke jc jc (by simp[a6]);have bz:Disjoint ((L1.tf∩l c)∪({p}∩l c)) (L2.tf∩l c):=qT ⟨ke jc jc hP,ke jc jc (by simp[a7])⟩;rw[ze bz,ze bx];congr 2;by_cases aG:c=(i0,b);{subst aG;rw[if_pos rfl,inter_eq_left.mpr (singleton_subset_iff.mpr aP),jU]};{rw[if_neg aG,disjoint_iff_inter_eq_empty.mp (by rw[Finset.disjoint_singleton_left];intro h;exact qP (C aG) h aP),ph]});refine ⟨L,af,hV,hW,by dsimp only[L];simp;omega,hX,a3,?_,?_,?_,?_⟩;{intro c;rw[hg c];have h1:=hK c;have h2:=aB c;split_ifs <;> omega};{intro i hi;rw[hg (i,false),hg (i,true),a9 i,aa i];have bi:(i,false)≠(i0,b):=fun h=>hi (kT h).1;have bj:(i,true)≠(i0,b):=fun h=>hi (kT h).1;simp only[bi,bj,↓reduceIte]}
  {
   rw[if_pos hC,hg (i0,false),hg (i0,true),a9 i0,aa i0];change ((#(L1.tf∩l (i0,true))+(if (i0,false)=(i0,b) then 1 else 0)+#(L2.tf∩l (i0,true)): ℕ): ℤ) -
     ((#(L1.tf∩l (i0,true))+(if (i0,true)=(i0,b) then 1 else 0)+
     #(L2.tf∩l (i0,true)): ℕ): ℤ)=if b then -1 else 1
   cases hb:b <;> simp[hb]
  }
  {intro c;have ht:(a∪L.tf)∩l c⊆(hf∪L2.tf)∩l c:=(by intro z hz;rcases ky hz with ⟨a0,hr⟩;refine kg ⟨?_,hr⟩;rw[hl] at a0;simp only[hf,ps,pl,km] at a0 ⊢;tauto);have h1:=(k8 ht).trans (aZ c);dsimp only[b8] at h1;simp only[hC,p5];split_ifs at h1 ⊢ <;> omega}
 }
 {
  have ai:e.2=!d.2:=by
   cases h1:d.2 <;> cases h2:e.2 <;> simp[h1,h2] at hC ⊢
  have ac:m∈l (e.1,!d.2):=(px rfl ai:e=(e.1,!d.2))▸h8;have hu:R⊆(G.nb m∩l (e.1,d.2)) \ (a∪(f\(X∪R∪{q,m}))∪g):=(show (e.1,!e.2)=(e.1,d.2) by rw[ai,kN])▸N;have ae:(#a:Z)<=18*(Lmax:Z)*O*(2*(h:Z))*(F:Z):=(by have hL0:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith);obtain ⟨L,af,hV,hW,bv,hX,a3,al,aM,bd⟩:=wM B l r C R1 s I W P t w E d.2 (Q d.2) D n o f a g ep ae h0 ab d.1 e.1 q m X R h7 ac he J K M hu (by linarith) (by linarith)
  refine ⟨L,af,hV,hW,by omega,hX,a3,
   fun c=>(aM c).trans (by omega),fun i _=>al i,?_,?_⟩
  {rw[if_neg hC,al ⟨0,u⟩,sub_self]};{intro c;simp only[hC,false_and,↓reduceIte,p9];exact bd c}
 }
set_option maxHeartbeats 2400000 in
lemma wO {G:Sg V}[Dr G.Adj](A B:Fs V)(hf:Disjoint A B)(hg:A∪B=univ)(a2:#A=#B)(hG:∀ u v,G.Adj u v->(u∈A/\v∈B)\/(u∈B/\v∈A)){h E C X l:ℕ}(J:0< h)(n:0< E)(hY:1<=l)(a3:l<=C)(d o:Fin h × Bool->Fs V)(e:∀ c,#(d c)=E)(q:Pairwise fun c1 c2=>Disjoint (d c1) (d c2))(p:∀ i:Fin h,d (i,false)⊆A/\d (i,true)⊆B)(hh:∀ c,o c⊆d c)(L:Fs V)(hR:L∪uB d=univ)(I:∀ c,Disjoint L (d c))(R1:Sg (Fin h × Bool))[Dr R1.Adj]{ε_sr Y β H θ ho:Z}(m:0 < ε_sr)(M:0< Y)(hk:16*ε_sr<=Y)(hr:8/Y<=(E:Z))(hZ:0 < β)(a0:β<=1)(hE:ε_sr < β / 32)(hl:0< H)(hH:0< ho)(hS:θ<=min (Y/16) (1/32))(he:∀ c,(#(o c): Z)<=θ*(E:Z))(hW:∀ i:Fin h,xw G ε_sr Y (d (i,false)) (d (i,true)))(N:∀ c1 c2,R1.Adj c1 c2->G.IsUniform ε_sr (d c1) (d c2)/\Y<=(G.edgeDensity (d c1) (d c2): Z))(hx:∀ b:Bool,yv (fun i j:Fin h=>i≠j/\R1.Adj (i,!b) (j,b)) X)(hX:(#L:Z)<=H*(2*(h:Z))*(E:Z))(g:(4*((h/(X-X/2+1)+2:ℕ): Z)+10)<=ε_sr*(E:Z))(F:36*((h/(X-X/2+1)+2:ℕ): Z)*Real.sqrt H*(2*(h:Z))<=((X/2:ℕ): Z))(hF:((#L+h+C+2:ℕ): Z)<=2*H*(2*(h:Z))*(E:Z))(hn:(32*C+80:Z)<=Real.sqrt H*(E:Z))(hy:4*Real.sqrt H*(2*(h:Z))+2<=β / 4*(2*(h:Z)))(R:12*Real.sqrt H<=min (β / 16) (1/32))(hB:(2*C:Z)*ho<=min (Y/8) (1/16))(O:3*ε_sr*(E:Z)<=(Nat.floor (ho*(E:Z)): Z))(hI:(2*C:Z)<=min (Y/4) (1/32)*(E:Z))(hM:∀ z∈L,β / 2*(2*(h:Z)*(E:Z))<=(#(G.nb z∩(uB d\(L∪uB o))): Z) - (2*C:Z)*ho*(E:Z)-(2*C:Z))(x y:Fin l->V)(hN:zF x)(hO:zF y)(W:∀ i j,x i≠y j)(hJ:∀ i,x i∉L∪uB o/\y i∉L∪uB o)(a1:#(uF fun i=>x i∈A)+#(uF fun i=>y i∈A)=#(uF fun i=>x i∈B)+#(uF fun i=>y i∈B)): ∃ P:Fin l->List V,(∀ i,x4 G (P i)/\(P i).head?=some (x i)/\(P i).getLast?=some (y i))/\Pairwise (fun i j=>Disjoint (P i).tf (P j).tf)/\L⊆uB (fun i=>(P i).tf)/\(∀ i:Fin h,#(uB (fun r=>(P r).tf)∩d (i,false))=#(uB (fun r=>(P r).tf)∩d (i,true)))/\(∀ c:Fin h × Bool,Disjoint (uB fun r=>(P r).tf) (o c))/\(∀ j:Fin h,∃ u∈d (j,true),∃ w∈d (j,false),∃ pre suf:List V,P ⟨0,by omega⟩=pre++[u,w]++suf):=by
 have aa:(0:Z)< (E:Z):=jo n;set Lmax:ℕ:=h/(X-X/2+1)+2;set r:ℕ:=#L;set ae:Z:=Real.sqrt H*(E:Z);have ce:0< ae:=(by positivity);obtain ⟨cW,ao,D,bA,aM,bB,bC,di,dj,bO,dN,bD,bc,dk,cA,bX,bY⟩:=wq n a3 d o e q hh L hR I M hH (hS.trans (kX _ _)) he hW (hB.trans (kX _ _)) (hI.trans (qB (kX _ _) aa.le)) hM x y hN hO W hJ;let fo:Fs V:=L∪uB o;let cf:Fs V:=univ.image cW;let dy:Fs V:=uB D;let a8:Fs V:=fo∪cf∪dy;have c3:#(L∩A)=#(L∩B):=by
  have bq:∀ (b:Bool) (S T:Fs V),Disjoint S T->(∀ i:Fin h,d (i,b)⊆S/\d (i,!b)⊆T)->#S=#(L∩S)+h*E:=fun b S T hST hCl_ST=>by
   have cg:(L∩S)∪uB (fun i:Fin h=>d (i,b))=S:=(by ext v;simp only[ps,pr,pa,pz,p5];refine ⟨by rintro (⟨_,hv⟩|⟨i,fk⟩);exact hv;exact (hCl_ST i).1 fk,fun fB=>?_⟩;rcases k3 (hR.symm▸pz v) with gc|eb;{exact pK ⟨gc,fB⟩};{rcases jT eb with ⟨⟨i,c⟩,_,fA⟩;by_cases fp:c=b;{exact pL ⟨i,fp▸fA⟩};{have fM:c=!b:=(by revert fp;cases c <;> cases b <;> decide);exact (qP hST fB ((hCl_ST i).2 (fM▸fA))).elim}});have hd:Disjoint (L∩S) (uB fun i:Fin h=>d (i,b)):=(by rw[zo];intro v h1 h2;rcases jT h2 with ⟨i,_,fk⟩;exact qP (I (i,b)) (ky h1).1 fk)
   conv_lhs=>rw[<- cg]
   rw[ze hd,k9 (fun i _ j _ hij=>q (fun h=>hij (kT h).1)),jj rfl (fun i _=>e (i,b)),jk,qs,qk,pb]
  have go:=bq false A B hf p;have gp:=bq true B A hf.symm (fun i=>⟨(p i).2,(p i).1⟩);omega
 have dz:r=2*#(L∩A):=(by have hu:(L∩A)∪(L∩B)=L:=(by ext v;simp only[ps,pr];exact ⟨fun h=>h.elim And.left And.left,fun hv=> (k3 (hg.symm▸pz v)).elim (fun h=>pK ⟨hv,h⟩) (fun h=>pL ⟨hv,h⟩)⟩);have hd:Disjoint (L∩A) (L∩B):=ke zI zI hf;have:=ze hd;rw[hu,c3] at this;dsimp only[r];omega);set rh:=#(L∩A);let br:Fin rh ≃ {v // v∈L∩A}:=(qr (qn _)).symm;let bs:Fin rh ≃ {v // v∈L∩B}:=(qr (by rw[qn,<- c3])).symm;let ax:Fin r->V:=fun s=>
  if s.1 % 2=0 then (br ⟨s.1/2,by omega⟩).1 else (bs ⟨s.1/2,by omega⟩).1
 have aZ:∀ s,ax s∈L:=fun s=>by
  dsimp only[ax];split_ifs;{exact (ky (br _).2).1};{exact (ky (bs _).2).1}
 have bG:∀ s:Fin r,(s.1 % 2=0->ax s∈A)/\(s.1 % 2≠0->ax s∈B):=fun s=>by
  constructor <;> intro hs <;> simp only[ax,hs,↓reduceIte];{exact (ky (br _).2).2};{exact (ky (bs _).2).2}
 have dd:zF ax:=(by intro s1 s2 aH;dsimp only[ax] at aH;split_ifs at aH with h1 h2;{have fr:s1.1/2=s2.1/2:=p4 Fin.val (br.injective (kS aH));exact pG (by omega)};{exact (qP hf (ky (br _).2).2 (aH▸(ky (bs _).2).2)).elim};{exact (qP hf (aH▸(ky (br _).2).2) (ky (bs _).2).2).elim};{have fr:s1.1/2=s2.1/2:=p4 Fin.val (bs.injective (kS aH));exact pG (by omega)});have cL:∀ v∈L,∃ s:Fin r,ax s=v:=(by intro v hv;rcases k3 (hg.symm▸pz v) with eS|eR;{let bz:=br.symm ⟨v,kg ⟨hv,eS⟩⟩;refine ⟨⟨2*bz.1,by omega⟩,?_⟩;simp only[ax,zV,↓reduceIte];have aH:(⟨2*bz.1/2,by omega⟩:Fin rh)=bz:=pG (show 2*bz.1/2=bz.1 by omega);rw[aH];exact p4 pe (br.apply_symm_apply _)};{let bz:=bs.symm ⟨v,kg ⟨hv,eR⟩⟩;refine ⟨⟨2*bz.1+1,by omega⟩,?_⟩;simp only[ax,show (2*bz.1+1) % 2=1 by omega,one_ne_zero,↓reduceIte];have aH:(⟨(2*bz.1+1)/2,by omega⟩:Fin rh)=bz:=pG (show (2*bz.1+1)/2=bz.1 by omega);rw[aH];exact p4 pe (bs.apply_symm_apply _)});obtain ⟨an,ai,ew,d4,d5,bP⟩:=wf d e q a8 ax hZ hl J hX (by linarith only[hn,j3 (α:=Z) C]) hy (fun s=>bY (ax s) (aZ s));have aV:∀ (s:Fin r) (c:Fin h × Bool),β / 8*(E:Z)<=(#(G.nb (ax s)∩(d c\a8)): Z)->c.2=decide (s.1 % 2=0):=by
  rintro s ⟨ci,cb⟩ eI;have dA:(G.nb (ax s)∩(d (ci,cb)\a8)).Nonempty:=kU ((kr (α:=Z)).mp (jX (by positivity) eI));obtain ⟨v,hv⟩:=dA;have eL:G.Adj (ax s) v:=(qb G _ _).mp (ky hv).1;have eb:=(kx (ky hv).2).1;by_cases ec:s.1 % 2=0
  {
   have eQ:=(bG s).1 ec;have eR:v∈B:=(hG _ _ eL).elim And.right (fun h=>(qP hf eQ h.1).elim);simp only[ec,decide_true]
   cases cb
   {exfalso;exact qP hf ((p ci).1 eb) eR};{rfl}
  }
  {
   have fN:=(bG s).2 ec;have eS:v∈A:=(hG _ _ eL).elim (fun h=>(qP hf h.1 fN).elim) And.right;simp only[ec,decide_false]
   cases cb
   {rfl};{exfalso;exact qP hf eS ((p ci).2 eb)}
  }
 have b8:∀ s:Fin r,(an s).2=decide (s.1 % 2=0):=fun s=>aV s (an s) (d4 s);have bH:∀ s:Fin r,(ai s).2=decide (s.1 % 2=0):=fun s=>aV s (ai s) (d5 s);have cM:∀ c:Fin h × Bool,(#(a8∩d c): Z)<=(1/8)*(E:Z):=fun c=>by
  have bI:(#(a8∩d c): Z)<=(#(o c): Z)+(#dy:Z)+(#cf:Z):=(by exact_mod_cast bX c);have h1:(#(o c): Z)<=(1/32)*(E:Z):=(he c).trans (qB (hS.trans (kD _ _)) aa.le);have h2:(#dy:Z)<=(1/16)*(E:Z):=dk.trans (qB (hB.trans (kD _ _)) aa.le);have h3:(#cf:Z)<=(1/32)*(E:Z):=cA.trans (hI.trans (qB (kD _ _) aa.le));linarith
 have b9:∀ (a5:Fs V) (ep:Fin h->ℕ),(∀ c:Fin h × Bool,#(a5∩d c)<=Nat.ceil ae+4+4*ep c.1)->(∀ i:Fin h,ep i<=2*Nat.floor ae+4*C+12)->∀ c:Fin h × Bool,(#(a5∩d c): Z)<=10*Real.sqrt H*(E:Z):=fun a5 ep hup hep c=>by
  have h1:=wx (K:=4*C+12) d ce.le (by push_cast;dsimp only[ae];linarith only[hn,j3 (α:=Z) C]) a5 ep hup (fun i=>by have:=hep i;omega) c;dsimp only[ae] at h1;linarith
 have au:∀ (a5 bp:Fs V) (ep:Fin h->ℕ),(∀ c,#(a5∩d c)<=Nat.ceil ae+4+4*ep c.1)->(∀ i,ep i<=2*Nat.floor ae+4*C+12)->(#bp:Z)<=2->∀ c,(#((a5∪a8∪bp)∩d c): Z)+4*(Lmax:Z)+4<=(E:Z)/4:=(by intro a5 bp ep hup hep ga c;have bI:(#((a5∪a8∪bp)∩d c): Z)<=(#(a5∩d c): Z)+(#(a8∩d c): Z)+(#bp:Z):=(by exact_mod_cast ww a5 a8 bp (d c));have fO:=b9 a5 ep hup hep c;have fP:10*Real.sqrt H*(E:Z)<=(1/32)*(E:Z):=qB (by linarith only[R.trans (kD _ _),jr H]) aa.le;have hL:4*(Lmax:Z)+6<=(1/32)*(E:Z):=(by have eU:ε_sr<=1/32:=(by linarith);have h1:=qB eU aa.le;dsimp only[Lmax] at g ⊢;linarith);linarith only[bI,fO,fP,cM c,ga,hL]);have ay:∀ (a5:Fs V) (am:ℕ),am<=r+h+C+1->#a5<=9*Lmax*am->(#a5:Z)+4*(Lmax:Z)+1<=18*(Lmax:Z)*H*(2*(h:Z))*(E:Z):=(by intro a5 am gb dO;have eV:1<=Lmax:=Nat.le_trans (by decide:1<=2) (jK 2 _);have h1:#a5+4*Lmax+1<=9*Lmax*(am+1):=(by have cu:9*Lmax*(am+1)=9*Lmax*am+9*Lmax:=(by ring);rw[cu];omega);have ch:(#a5:Z)+4*(Lmax:Z)+1<=9*(Lmax:Z)*((am+1:ℕ): Z):=(by exact_mod_cast h1);have h2:((am+1:ℕ): Z)<=2*H*(2*(h:Z))*(E:Z):=(j4 (by omega:am+1<=r+h+C+2)).trans hF;have h3:9*(Lmax:Z)*((am+1:ℕ): Z)<=9*(Lmax:Z)*(2*H*(2*(h:Z))*(E:Z)):=qG h2 (by positivity);linarith only[ch,h3,show 9*(Lmax:Z)*(2*H*(2*(h:Z))*(E:Z))=18*(Lmax:Z)*H*(2*(h:Z))*(E:Z) by ring]);let i0:Fin h:=⟨0,J⟩;let x0:=x ⟨0,by omega⟩;let y0:=y ⟨0,by omega⟩;let ag:=ao ⟨0,by omega⟩;let aL:=ao ⟨1,by omega⟩;let bJ:=D ⟨0,by omega⟩;let cv:=D ⟨1,by omega⟩;have ba:cW ⟨0,by omega⟩=x0:=bB ⟨0,by omega⟩;have aR:cW ⟨1,by omega⟩=y0:=bC ⟨0,by omega⟩;have ed:x0∈d ag:=ba▸bO ⟨0,by omega⟩;have ee:y0∈d aL:=aR▸bO ⟨1,by omega⟩;have cN:3*ε_sr*(E:Z)<=(#bJ:Z):=(by rw[bc];exact O);have cO:3*ε_sr*(E:Z)<=(#cv:Z):=(by rw[bc];exact O);have de:∀ t ≤ r+h,∃ (ah:List V) (a5:Fs V) (ep:Fin h->ℕ) (a7:V) (ar:Fin h × Bool) (Nw:Fs V),(t=0->ah=[]/\a5=∅/\a7=x0/\ar=ag/\Nw=bJ)/\(0< t->x4 G ah/\ah.head?=some x0/\∃ e9,ah.getLast?=some e9/\G.Adj e9 a7)/\a5=ah.tf\L/\a5⊆uB d/\#a5<=9*Lmax*t/\Disjoint a5 (a8\(bJ∪{x0}))/\(∀ c,#(a5∩d c)<=Nat.ceil ae+4+4*ep c.1)/\(∀ i:Fin h,ep i<=(if 0< t/\ag.1=i then 1 else 0)+(if 0< t/\i=i0 then 2 else 0)+#(uF fun s:Fin r=>s.1< t/\(an s).1=i)+#(uF fun s:Fin r=>s.1+1< t/\(ai s).1=i)+(if r< t/\i.1< t-r then 1 else 0)+(if r+1< t/\i.1+1< t-r then 1 else 0))/\(∀ i:Fin h,i≠i0->#(a5∩d (i,false))=#(a5∩d (i,true)))/\((#(a5∩d (i0,false)): ℤ)-(#(a5∩d (i0,true)): ℤ)=if 0< t/\ag.2=true then -1 else 0)/\(∀ s:Fin r,s.1< t->ax s∈ah)/\(∀ v∈ah,v∈L->∃ s:Fin r,s.1< t/\ax s=v)/\(∀ j:Fin h,r+j.1+1< t->∃ u∈d (j,true),∃ w∈d (j,false),∃ pre suf:List V,ah=pre++[u,w]++suf)/\
     (∀ j:Fin h,t=r+j.1+1->∃ u∈d (j,true),ah.getLast?=some u/\a7∈d (j,false))/\
     a7∈d ar/\
     a7∉a5/\
     (0< t->a7∉a8)/\
     (t=0->ar=ag)/\
     (∀ s:Fin r,t=s.1+1->ar=ai s)/\
     (∀ j:Fin h,t=r+j.1+1->ar=(j,false))/\
     Nw⊆(G.nb a7∩d (ar.1,!ar.2)) \ (a5∪(if t=0 then a8\(bJ∪{x0}) else a8))/\
     (5/2)*ε_sr*(E:Z)<=(#Nw:Z):=by
  intro t ht
  induction t with
  | zero=>
   refine ⟨[],∅,fun _=>0,x0,ag,bJ,fun _=>⟨rfl,rfl,rfl,rfl,rfl⟩,
     fun h0=>(kq 0 h0).elim,by simp,k7 _,by simp,z3 _,
     fun _=>by simp,fun _=>by simp,fun _ _=>by simp,by simp,
     fun _ h=>(jL _ h).elim,fun _ h=>by simp at h,fun _ h=>by omega,fun _ h=>by omega,
     ed,kC _,fun h0=>(kq 0 h0).elim,fun _=>rfl,
     fun _ h=>by omega,fun _ h=>by omega,?_,by linarith⟩
   simp only[↓reduceIte,empty_union];intro v hv;have h1:=bD ⟨0,by omega⟩ hv;rw[ba] at h1;exact kf ⟨(kx h1).1,fun hA=>(kx hA).2 (jW _ hv)⟩
  | succ t ih=>
   obtain ⟨ah,a5,ep,a7,ar,Nw,h0,fx,bn,fa,dO,ey,c7,d6,fb,ez,eA,c8,cX,cY,dP,cB,dQ,bE,d7,d8,cC,dR⟩:=ih (by omega);have aS:∀ i:Fin h,ep i<=2*Nat.floor ae+4*C+12:=fun i=>by
     have h1:=wl an ai bP t i;have eW:=d6 i;dsimp only[ae] at h1 ⊢;have eX:(if 0< t/\ag.1=i then 1 else 0)<=1:=(by split_ifs <;> omega);have eY:(if 0< t/\i=i0 then 2 else 0)<=2:=(by split_ifs <;> omega);have eZ:(if r< t/\i.1< t-r then 1 else 0)<=1:=(by split_ifs <;> omega);have fs:(if r+1< t/\i.1+1< t-r then 1 else 0)<=1:=(by split_ifs <;> omega);omega
   have bt:∀ c,(#(a5∩d c): Z)<=10*Real.sqrt H*(E:Z):=b9 a5 ep c7 aS;have eM:∀ c,(#(a5∩d c): Z)<=β / 16*(E:Z):=fun c=> (bt c).trans (qB (by linarith only[R.trans (kX _ _),jr H]) aa.le);have ap:∀ c,(#((a8∪insert a7 a5)∩d c): Z)<=(E:Z)/2:=fun c=>by
     have hq:=au a5 {a7} ep c7 aS (by rw[jU];norm_num) c;have dC:(a8∪insert a7 a5)∩d c⊆(a5∪a8∪{a7})∩d c:=(by intro v hv;rcases ky hv with ⟨h1,hC⟩;refine kg ⟨?_,hC⟩;rcases k3 h1 with hA|gd;{exact jW _ (jG _ hA)};{rcases mem_insert.mp gd with rfl|hU;{exact jG _ (zH _)};{exact jW _ (jW _ hU)}});have bI:(#((a8∪insert a7 a5)∩d c): Z)<=(#((a5∪a8∪{a7})∩d c): Z):=j4 (k8 dC);have cj:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith
   have bu:0< t->ar.2=if t<=r then decide (t % 2=1) else false:=(by intro aU;by_cases az:t<=r;{rw[if_pos az];have h1:=d7 ⟨t-1,by omega⟩ (show t=(t-1)+1 by omega);rw[h1,bH ⟨t-1,by omega⟩];by_cases hp:t % 2=1 <;> simp[hp,show (t-1) % 2=0<->t % 2=1 by omega]};{rw[if_neg az];have h1:=d8 ⟨t-r-1,by omega⟩ (show t=r+(t-r-1)+1 by omega);rw[h1]});have ef:∃ (a9 a6:V) (av aj:Fin h × Bool) (af aq:Fs V) (dl:List V),(t< r->∃ s:Fin r,s.1=t/\av=an s/\aj=ai s/\dl=[ax s]/\G.Adj a9 (ax s)/\G.Adj (ax s) a6)/\(r<=t->∃ j:Fin h,r+j.1=t/\av=(j,true)/\aj=(j,false)/\dl=[]/\G.Adj a9 a6)/\a9∈d av/\a6∈d aj/\a9≠a6/\a9∉a5/\a6∉a5/\a9∉a8/\a6∉a8/\a9≠a7/\a6≠a7/\af⊆(G.nb a9∩d (av.1,!av.2))\(a5∪a8∪{a7,a6})/\aq⊆(G.nb a6∩d (aj.1,!aj.2))\(a5∪a8∪{a7,a9})/\3*ε_sr*(E:Z)<=(#af:Z)/\3*ε_sr*(E:Z)<=(#aq:Z)/\(t=0->av.2=true)/\(0< t->av.2=!ar.2):=by
     by_cases az:t< r
     {
      let s:Fin r:=⟨t,az⟩;have bK:∀ c,(#((insert a7 a5)∩d c): Z)<=β / 16*(E:Z):=fun c=>by
       have ch:(#((insert a7 a5)∩d c): Z)<=(#(a5∩d c): Z)+1:=(by exact_mod_cast wt a7 a5 (d c));have ha:12*Real.sqrt H<=β / 16:=R.trans (kX _ _);have hb:(1:Z)<=Real.sqrt H*(E:Z):=(by linarith only[hn,j3 (α:=Z) C]);nlinarith only[ch,bt c,ha,hb,aa,jr H]
      obtain ⟨a9,aC,cq⟩:=wg m M hk hE (e (an s)) (e ((an s).1,!(an s).2)) n (aM (an s)) (d4 s) (bK _) (ap _);obtain ⟨a6,aD,cr⟩:=wg m M hk hE (e (ai s)) (e ((ai s).1,!(ai s).2)) n (aM (ai s)) (d5 s) (bK _) (ap _);have aT:a9∈d (an s):=(ky (kx aC).1).2;have bb:a6∈d (ai s):=(ky (kx aD).1).2;have eg:G.Adj a9 (ax s):=((qb G _ _).mp (ky (kx aC).1).1).symm;have eh:G.Adj (ax s) a6:=(qb G _ _).mp (ky (kx aD).1).1;have aO:a9≠a6:=fun h=>qP (q (fun aH=>ew s (p4 Prod.fst aH))) aT (h▸bb);have aW:a9∉a8:=fun h=>(kx aC).2 (jW _ h);have bj:a6∉a8:=fun h=>(kx aD).2 (jW _ h);have aP:a9∉a5:=fun h=>(kx aC).2 (jG _ (je h));have bk:a6∉a5:=fun h=>(kx aD).2 (jG _ (je h));have aG:a9≠a7:=fun h=>(kx aC).2 (jG _ (h▸jF _ _));have bl:a6≠a7:=fun h=>(kx aD).2 (jG _ (h▸jF _ _));have cP:a6∉d ((an s).1,!(an s).2):=fun h=>by
       have h1:(ai s).2=((an s).1,!(an s).2).2:=(by by_contra dA;exact qP (q (fun aH=>dA (p4 Prod.snd aH))) bb h);rw[bH s,b8 s] at h1;simp at h1
      have cQ:a9∉d ((ai s).1,!(ai s).2):=fun h=>by
       have h1:(an s).2=((ai s).1,!(ai s).2).2:=(by by_contra dA;exact qP (q (fun aH=>dA (p4 Prod.snd aH))) aT h);rw[bH s,b8 s] at h1;simp at h1
      let af:=G.nb a9∩(d ((an s).1,!(an s).2)\(a8∪insert a7 a5));let aq:=G.nb a6∩(d ((ai s).1,!(ai s).2)\(a8∪insert a7 a5));have bv:∀ (u v:V) (c:Fin h × Bool),v∉d c->G.nb u∩(d c\(a8∪insert a7 a5))⊆(G.nb u∩d c)\(a5∪a8∪{a7,v}):=fun u v c hv z hz=>by
       rcases ky hz with ⟨bU,e7⟩;rcases kx e7 with ⟨eJ,ad⟩;refine kf ⟨kg ⟨bU,eJ⟩,?_⟩;simp only[ps,pl,km,pO] at ad ⊢;exact ⟨⟨ad.2.2,ad.1⟩,ad.2.1,fun h=>hv (h▸eJ)⟩
      refine ⟨a9,a6,an s,ai s,af,aq,[ax s],fun _=>⟨s,rfl,rfl,rfl,rfl,eg,eh⟩,fun h=>(not_lt.mpr h az).elim,aT,bb,aO,aP,bk,aW,bj,aG,bl,bv a9 a6 _ cP,bv a6 a9 _ cQ,cq,cr,?_,?_⟩;{intro aA;rw[b8 s];simp[s,aA]};{intro aU;rw[b8 s,bu aU,if_pos (by omega)];by_cases hp:t % 2=0 <;> simp[s,hp,show t % 2=1<->t % 2≠0 by omega]}
     }
     {
      let j:Fin h:=⟨t-r,by omega⟩;have cR:=aM (j,true);obtain ⟨a9,aC,a6,aD,cD,cq,cr⟩:=wh m M hk (e (j,true)) (e (j,false)) n cR (ap (j,true)) (ap (j,false));have aT:a9∈d (j,true):=(kx aC).1;have bb:a6∈d (j,false):=(kx aD).1;have aO:a9≠a6:=G.ne_of_adj cD;have aW:a9∉a8:=fun h=>(kx aC).2 (jW _ h);have bj:a6∉a8:=fun h=>(kx aD).2 (jW _ h);have aP:a9∉a5:=fun h=>(kx aC).2 (jG _ (je h));have bk:a6∉a5:=fun h=>(kx aD).2 (jG _ (je h));have aG:a9≠a7:=fun h=>(kx aC).2 (jG _ (h▸jF _ _));have bl:a6≠a7:=fun h=>(kx aD).2 (jG _ (h▸jF _ _));let af:=(G.nb a9∩(d (j,false)\(a8∪insert a7 a5))).erase a6;let aq:=(G.nb a6∩(d (j,true)\(a8∪insert a7 a5))).erase a9;have ei:3*ε_sr*(E:Z)<=(#af:Z):=(by have ch:(#(G.nb a9∩(d (j,false)\(a8∪insert a7 a5))): Z)<=(#af:Z)+1:=(by exact_mod_cast ws _ a6);linarith only[ch,cq,g,j3 (α:=Z) Lmax]);have ej:3*ε_sr*(E:Z)<=(#aq:Z):=(by have ch:(#(G.nb a6∩(d (j,true)\(a8∪insert a7 a5))): Z)<=(#aq:Z)+1:=(by exact_mod_cast ws _ a9);linarith only[ch,cr,g,j3 (α:=Z) Lmax]);have cw:∀ (u v:V) (c:Fin h × Bool),(G.nb u∩(d c\(a8∪insert a7 a5))).erase v⊆(G.nb u∩d c)\(a5∪a8∪{a7,v}):=fun u v c z hz=>by
       rcases k4 hz with ⟨db,gf⟩;rcases ky gf with ⟨bU,e7⟩;rcases kx e7 with ⟨eJ,ad⟩;refine kf ⟨kg ⟨bU,eJ⟩,?_⟩;simp only[ps,pl,km,pO] at ad ⊢;exact ⟨⟨ad.2.2,ad.1⟩,ad.2.1,db⟩
      refine ⟨a9,a6,(j,true),(j,false),af,aq,[],fun h=>(az h).elim,fun _=>⟨j,by dsimp only[j];omega,rfl,rfl,rfl,cD⟩,
       aT,bb,aO,aP,bk,aW,bj,aG,bl,
       cw a9 a6 (j,false),cw a6 a9 (j,true),ei,ej,
       fun _=>rfl,?_⟩
      {intro aU;rw[bu aU];by_cases eN:t=r;{rw[if_pos eN.le,eN,dz];simp};{rw[if_neg (by omega)];rfl}}
     }
   obtain ⟨a9,a6,av,aj,af,aq,dl,bd,be,aT,bQ,aO,aP,cs,aW,bf,aG,b5,cE,bg,dS,cZ,dT,cF⟩:=ef;have c4:Nw \ {a6}⊆(G.nb a7∩d (ar.1,!ar.2)) \ (a5∪(a8\((Nw \ {a6})∪af∪{a7,a9}))∪{a6}):=(by intro z hz;rcases kx hz with ⟨eP,db⟩;rcases kx (cC eP) with ⟨bU,ad⟩;refine kf ⟨bU,?_⟩;simp only[ps,pq,km,pO] at ad ⊢;refine ⟨⟨ad.1,fun ⟨_,hNotA⟩=>hNotA.1.1 ⟨eP,mem_singleton.not.mp db⟩⟩,mem_singleton.not.mp db⟩);have c5:af⊆(G.nb a9∩d (av.1,!av.2)) \ (a5∪(a8\((Nw \ {a6})∪af∪{a7,a9}))∪{a6}):=(by intro z hz;rcases kx (cE hz) with ⟨bU,ad⟩;refine kf ⟨bU,?_⟩;simp only[ps,pq,pl,km,pO] at ad ⊢;exact ⟨⟨ad.1.1,fun ⟨eQ,_⟩=>ad.1.2 eQ⟩,ad.2.2⟩);have f0:∃ Q:List V,x4 G Q/\Q.head?=some a7/\Q.getLast?=some a9/\Q.length<=8*Lmax+1/\Disjoint Q.tf (a5∪(a8\((Nw \ {a6})∪af∪{a7,a9}))∪{a6})/\Q.tf⊆uB d/\(∀ c:Fin h × Bool,#(Q.tf∩d c)<=5)/\(∀ i:Fin h,i≠i0->#(Q.tf∩d (i,false))=#(Q.tf∩d (i,true)))/\((#(Q.tf∩d (i0,false)): ℤ)-(#(Q.tf∩d (i0,true)): ℤ)=if t=0/\ag.2=true then -1 else 0)/\(∀ c:Fin h × Bool,#((a5∪Q.tf)∩d c)<=Nat.ceil ae+4+4*(ep c.1+(if c.1=ar.1 then 1 else 0)+(if c.1=av.1 then 1 else 0)+(if t=0/\c.1=i0 then 2 else 0))):=by
     by_cases aA:t=0;{have cS:a6∉Nw:=(by rw[(h0 aA).2.2.2.2];exact fun h=>bf (jG _ (jC ⟨⟨0,by omega⟩,pz _,h⟩)));have ek:Nw \ {a6}=Nw:=(by rw[sdiff_singleton_eq_erase,zK cS]);obtain ⟨Q,h1,h2,h3,h4,h5,h6,fc,h7,h8,h9⟩:=wN J n d e q R1 m M hk hr hl rfl bA N hx pP g F a8 a5 {a6} ep (ay a5 t (by omega) dO) c7 (au a5 {a6} ep c7 aS (by rw[jU];norm_num)) ar av a7 a9 (Nw \ {a6}) af dP aT aG.symm (by simp[cB,b5.symm]) (by simp[aP,aO]) c4 c5 (by rw[ek];exact dR) (by linarith);refine ⟨Q,h1,h2,h3,h4,h5,h6,fc,h7,?_,?_⟩;{rw[h8,bE aA,dT aA];cases hbx:ag.2 <;> simp[aA,hbx]};{intro c;have hc:=h9 c;rw[bE aA,dT aA] at hc;rw[bE aA];simp only[aA,p5] at hc ⊢;dsimp only[ae,i0] at hc ⊢;have ha:(if ag.2=true/\c.1=⟨0,J⟩ then 2 else 0)<=(if c.1=⟨0,J⟩ then 2 else 0):=(by split_ifs <;> omega);omega}}
     {
      have aU:=z5 aA;have el:2*ε_sr*(E:Z)<=(#(Nw \ {a6}): Z):=(by have h1:#Nw<=#(Nw \ {a6})+1:=(by have:=kl (Nw \ {a6}) {a6};rw[jU] at this;exact (k8 fun z hz=>by by_cases h:z=a6 <;> [simp[h];exact jW _ (kf ⟨hz,by simp[h]⟩)]).trans this);have ch:(#Nw:Z)<=(#(Nw \ {a6}): Z)+1:=(by exact_mod_cast h1);have cj:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith);have em:2*ε_sr*(E:Z)<=(#af:Z):=(by linarith);have f1:a9∈d (av.1,!ar.2):=(by rw[<- cF aU];exact aT);have df:af⊆(G.nb a9∩d (av.1,ar.2)) \ (a5∪(a8\((Nw \ {a6})∪af∪{a7,a9}))∪{a6}):=(by have aH:(av.1,!av.2)=(av.1,ar.2):=(by rw[cF aU,kN]);exact aH▸c5);have f2:(#a5:Z)<=18*(Lmax:Z)*H*(2*(h:Z))*(E:Z):=(by have h1:=ay a5 t (by omega) dO;have cj:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith);have en:∀ c,(#((a5∪a8∪{a6})∩d c): Z)<=(E:Z)/2:=fun c=>by
       have hq:=au a5 {a6} ep c7 aS (by rw[jU];norm_num) c;have cj:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith
      obtain ⟨Q,h1,h2,h3,h4,h5,h6,h7,fd,h9⟩:=wM n d e q R1 m M hk hl rfl bA N ar.2 (hx ar.2) pP g F a8 a5 {a6} ep f2 c7 en ar.1 av.1 a7 a9 (Nw \ {a6}) af dP f1 aG.symm (by simp[cB,b5.symm]) (by simp[aP,aO]) c4 df el em;refine ⟨Q,h1,h2,h3,by omega,h5,h6,fun c=>(fd c).trans (by omega),fun i _=>h7 i,?_,?_⟩;{simp[aA,h7 i0]};{intro c;simp only[aA,false_and,↓reduceIte,p9];exact h9 c}
     }
   obtain ⟨Q,fe,bh,dU,fI,bR,d9,dV,eB,dW,ff⟩:=f0;have f3:Q≠[]:=(by intro h;rw[h] at bh;simp at bh);have bL:Disjoint Q.tf a5:=z2 (subset_union_left.trans jd) bR;have ck:a6∉Q:=fun h=> qP bR (qc h) (jG _ (zH _));have aE:=wu I d9;let ab:List V:=ah++Q++dl;let ak:Fs V:=a5∪Q.tf;let f4:Fin h->ℕ:=fun i=>ep i+(if i=ar.1 then 1 else 0)+(if i=av.1 then 1 else 0)+(if t=0/\i=i0 then 2 else 0);have aX:=wp (fun aA=>⟨(h0 aA).1,(h0 aA).2.2.1⟩) fx bn fe bh bL aE;have aI:x4 G (ah++Q)/\(ah++Q).head?=some x0/\(ah++Q).getLast?=some a9:=⟨aX.1,aX.2.1,aX.2.2.1.trans dU⟩;have aB:x4 G ab/\ab.head?=some x0/\(∃ dc,ab.getLast?=some dc/\G.Adj dc a6)/\ak=ab.tf\L:=by
     by_cases az:t< r
     {
      obtain ⟨s,g3,_,_,ac,eC,eD⟩:=bd az;have cT:ax s∉ah++Q:=(by intro hm;rcases z9 hm with hP|hQ;{obtain ⟨s',g4,fg⟩:=c8 (ax s) hP (aZ s);have:=p4 Fin.val (dd fg);omega};{exact qP aE (qc hQ) (aZ s)})
      refine ⟨⟨by
        rw[show ab=(ah++Q)++[ax s] by simp[ab,ac]]
        exact List.nodup_append.mpr ⟨aI.1.1,zt _,fun a ha b hb aH=>by
          rw[List.mem_singleton.mp hb] at aH;exact cT (aH▸ha)⟩,
        by
          rw[show ab=(ah++Q)++[ax s] by simp[ab,ac]]
          exact yu aI.1.2 aI.2.2 eC⟩,
       by
         rw[show ab=(ah++Q)++[ax s] by simp[ab,ac],
         q8 _ (by simp[f3])];exact aI.2.1,
       ⟨ax s,by simp[ab,ac],eD⟩,
       by
         ext z;simp only[ak,ab,ac,qf,qg,qh,jH,ps,pq,km,bn];constructor;{rintro (⟨h1,h2⟩|hQ);{exact ⟨pK (pK h1),h2⟩};{exact ⟨pK (pL hQ),fun hV=>qP aE hQ hV⟩}}
         {rintro ⟨(hP|hQ)|rfl,hnotV⟩;{exact pK ⟨hP,hnotV⟩};{exact pL hQ};{exact (hnotV (aZ s)).elim}}⟩
     }
     {
      obtain ⟨j,_,_,_,ac,dX⟩:=be (not_lt.mp az)
      refine ⟨by simpa[ab,ac] using aI.1,
       by simpa[ab,ac] using aI.2.1,
       ⟨a9,by simpa[ab,ac] using aI.2.2,dX⟩,
       by
         ext z;simp only[ak,ab,ac,List.append_nil,qf,ps,pq,bn];constructor;{rintro (⟨h1,h2⟩|hQ);{exact ⟨pK h1,h2⟩};{exact ⟨pL hQ,fun hV=>qP aE hQ hV⟩}}
         {rintro ⟨hP|hQ,hnotV⟩;{exact pK ⟨hP,hnotV⟩};{exact pL hQ}}⟩
     }
   have f5:#ak<=9*Lmax*(t+1):=(by have h1:#ak<=#a5+Q.length:=(kl _ _).trans (zy (qi Q) _);have eV:1<=Lmax:=Nat.le_trans (by decide:1<=2) (jK 2 _);have cu:9*Lmax*(t+1)=9*Lmax*t+9*Lmax:=(by ring);rw[cu];omega);have dD:Disjoint ak (a8\(bJ∪{x0})):=
     qT ⟨ey,wy bR
      (fun z hz hA=>by
       have eo:=(kx hz).1;by_cases aA:t=0;{exact jW _ ((h0 aA).2.2.2.2▸eo)}
       {exact ((kx (cC eo)).2 (jG _ (by simp[aA,hA]))).elim})
      (fun z hz hA=>(kx (cE hz)).2 (jW _ (jG _ hA)))
      (fun hA=>by
       by_cases aA:t=0;{exact jG _ ((h0 aA).2.2.1▸zH _)}
       {exact (dQ (z5 aA) hA).elim})
      aW⟩
   have b0:∀ c:Fin h × Bool,#(ak∩d c)=#(a5∩d c)+#(Q.tf∩d c):=fun c=> wv bL;have er:∀ i:Fin h,i≠i0->#(ak∩d (i,false))=#(ak∩d (i,true)):=fun i hi=>by
     rw[b0,b0,fb i hi,eB i hi]
   have dE:(#(ak∩d (i0,false)): ℤ)-(#(ak∩d (i0,true)): ℤ)=if 0< t+1/\ag.2=true then -1 else 0:=(by rw[b0 (i0,false),b0 (i0,true)];push_cast;have h1:=ez;have h2:=dW;by_cases aA:t=0;{subst aA;rw[if_neg (fun h=>kq 0 h.1)] at h1;by_cases hbx:ag.2=true;{rw[if_pos ⟨rfl,hbx⟩] at h2;rw[if_pos ⟨j6,hbx⟩];omega};{rw[if_neg (fun h=>hbx h.2)] at h2;rw[if_neg (fun h=>hbx h.2)];omega}};{have aU:=z5 aA;simp only[aA,false_and,↓reduceIte,aU,p5,kL] at h1 h2 ⊢;linarith});have dF:∀ i:Fin h,f4 i<=(if 0< t+1/\ag.1=i then 1 else 0)+(if 0< t+1/\i=i0 then 2 else 0)+#(uF fun s:Fin r=>s.1< t+1/\(an s).1=i)+#(uF fun s:Fin r=>s.1+1< t+1/\(ai s).1=i)+(if r< t+1/\i.1< t+1-r then 1 else 0)+(if r+1< t+1/\i.1+1< t+1-r then 1 else 0):=by
     intro i;have es:=wm an i t;have et:=wn ai i t;have dG:=d6 i;have ft:(if i=av.1 then 1 else 0)<=(if az:t< r then (if (an ⟨t,az⟩).1=i then 1 else 0) else 0)+((if r< t+1/\i.1< t+1-r then 1 else 0)-(if r< t/\i.1< t-r then 1 else 0)):=by
      by_cases az:t< r;{obtain ⟨s,hs,hu,_,_,_,_⟩:=bd az;have f6:s=⟨t,az⟩:=pG hs;rw[dif_pos az,hu,f6];by_cases h1:i=(an ⟨t,az⟩).1 <;> simp[h1,pI]}
      {
       obtain ⟨j,hj,hu,_,_,_⟩:=be (not_lt.mp az);rw[dif_neg az,hu];by_cases h1:i=j
       {
        subst h1;simp[show r< t+1 by omega,show i.1< t+1-r by omega,
          show ¬ (r< t/\i.1< t-r) by omega]
       }
       {simp[h1]}
      }
     have fu:(if i=ar.1 then 1 else 0)<=((if 0< t+1/\ag.1=i then 1 else 0)-(if 0< t/\ag.1=i then 1 else 0))+(if az:0< t/\t-1< r then (if (ai ⟨t-1,az.2⟩).1=i then 1 else 0) else 0)+((if r+1< t+1/\i.1+1< t+1-r then 1 else 0) - (if r+1< t/\i.1+1< t-r then 1 else 0)):=by
      by_cases aA:t=0;{subst aA;rw[bE rfl];by_cases h1:i=ag.1 <;> simp[h1,pI]}
      {
       by_cases az:t-1< r;{have f7:0< t/\t-1< r:=⟨z5 aA,az⟩;rw[dif_pos f7,d7 ⟨t-1,az⟩ (show t=(t-1)+1 by omega)];have fE:(if i=(ai ⟨t-1,az⟩).1 then 1 else 0)=(if (ai ⟨t-1,az⟩).1=i then 1 else 0):=(by by_cases h1:i=(ai ⟨t-1,az⟩).1 <;> simp[h1,pI]);omega}
       {
        rw[dif_neg (by omega),d8 ⟨t-r-1,by omega⟩ (show t=r+(t-r-1)+1 by omega)];by_cases h1:i=⟨t-r-1,by omega⟩
        {
          have hi:i.1=t-r-1:=p4 Fin.val h1
          rw[if_pos h1,if_pos (show r+1< t+1/\i.1+1< t+1-r by omega),
           if_neg (show ¬ (r+1< t/\i.1+1< t-r) by omega)];omega
        }
        {rw[if_neg h1];omega}
       }
      }
     dsimp only[f4];rw[es,et];have fT:(if 0< t/\ag.1=i then 1 else 0)<=(if 0< t+1/\ag.1=i then 1 else 0):=(by split_ifs <;> omega);have fU:(if r< t/\i.1< t-r then 1 else 0)<=(if r< t+1/\i.1< t+1-r then 1 else 0):=(by split_ifs <;> omega);have fV:(if r+1< t/\i.1+1< t-r then 1 else 0)<=(if r+1< t+1/\i.1+1< t+1-r then 1 else 0):=(by split_ifs <;> omega);have fW:(if 0< t/\i=i0 then 2 else 0)+(if t=0/\i=i0 then 2 else 0)=(if 0< t+1/\i=i0 then 2 else 0):=(by split_ifs <;> omega);omega
   let aQ:Fs V:=aq\Q.tf;have cx:(5/2)*ε_sr*(E:Z)<=(#aQ:Z):=(by have dC:aq⊆aQ∪(Q.tf∩d (aj.1,!aj.2)):=(by intro z hz;by_cases h1:z∈Q.tf;{exact jG _ (kg ⟨h1,(ky (kx (bg hz)).1).2⟩)};{exact jW _ (kf ⟨hz,h1⟩)});have fX:#aq<=#aQ+5:=(k8 dC).trans ((kl _ _).trans (zy (dV _) _));have bI:(#aq:Z)<=(#aQ:Z)+5:=(by exact_mod_cast fX);have cj:(0:Z)<=(Lmax:Z):=j3 Lmax;linarith);have bV:aQ⊆(G.nb a6∩d (aj.1,!aj.2)) \ (ak∪(if t+1=0 then a8\(bJ∪{x0}) else a8)):=(by simp only[Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte];intro z hz;rcases kx hz with ⟨gg,eK⟩;rcases kx (bg gg) with ⟨bU,ad⟩;refine kf ⟨bU,?_⟩;simp only[ak,ps,pO] at ad ⊢;exact ⟨⟨ad.1.1,eK⟩,ad.1.2⟩)
   refine ⟨ab,ak,f4,a6,aj,aQ,fun h=>(jq t h).elim,fun _=>⟨aB.1,aB.2.1,aB.2.2.1⟩,aB.2.2.2,k6 fa d9,f5,dD,ff,dF,er,dE,
     ?_,?_,?_,?_,bQ,by simp[ak,cs,ck],fun _=>bf,
     fun h=>(jq t h).elim,
     fun s hs=>by obtain ⟨s',f6,_,dY,_,_,_⟩:=bd (by omega);exact (pG (by omega): s=s')▸dY,
     fun j hj=>by obtain ⟨j',g6,_,dY,_,_⟩:=be (by omega);exact (pG (by omega): j=j')▸dY,
     bV,cx⟩
   {intro s hs;by_cases fY:s.1< t;{exact zu _ (zu _ (eA s fY))};{obtain ⟨s',f6,_,_,ac,_,_⟩:=bd (by omega);have dH:s=s':=pG (by omega);subst dH;rw[show ab=ah++Q++[ax s] by simp[ab,ac]];simp}};{intro v hv eO;rcases z9 hv with gh|e8;{rcases z9 gh with hP|hQ;{obtain ⟨s,hs,dH⟩:=c8 v hP eO;exact ⟨s,by omega,dH⟩};{exact (qP aE (qc hQ) eO).elim}};{by_cases az:t< r;{obtain ⟨s,hs,_,_,ac,_,_⟩:=bd az;rw[ac,zB] at e8;exact ⟨s,by omega,e8.symm⟩};{obtain ⟨_,_,_,_,ac,_⟩:=be (not_lt.mp az);simp[ac] at e8}}};{intro j hj;by_cases dG:r+j.1+1< t;{obtain ⟨u,hu,w,hw,pre,suf,dZ⟩:=cX j dG;exact ⟨u,hu,w,hw,pre,suf++Q++dl,by dsimp only[ab];rw[dZ];simp[zZ]⟩};{obtain ⟨u,hu,ct,fh⟩:=cY j (by omega);obtain ⟨pre,suf,e0⟩:=wo ct bh;exact ⟨u,hu,a7,fh,pre,suf++dl,by dsimp only[ab];rw[e0];simp[zZ]⟩}};{intro j hj;obtain ⟨j',g6,g8,dY,ac,_⟩:=be (by omega);have fv:j=j':=pG (by omega);subst fv;exact ⟨a9,g8▸aT,by simpa[ab,ac] using aI.2.2,dY▸bQ⟩}
 obtain ⟨ah,a5,ep,bo,aw,bF,_,dm,c0,d0,dn,aY,c9,bw,d1,cG,e1,ea,bS,bT,dp,cH,bx,_,_,hw_clJ_end,hNwend_sub,hNwend_c⟩:=de (r+h) pP;have cl:aw=(⟨h-1,by omega⟩,false):=hw_clJ_end ⟨h-1,by omega⟩ (show r+h=r+(h-1)+1 by omega);have bM:∀ i:Fin h,ep i<=2*Nat.floor ae+4*C+12:=fun i=>by
  have h1:=wl an ai bP (r+h) i;have eW:=bw i;dsimp only[ae] at h1 ⊢;have eX:(if 0< r+h/\ag.1=i then 1 else 0)<=1:=(by split_ifs <;> omega);have eY:(if 0< r+h/\i=i0 then 2 else 0)<=2:=(by split_ifs <;> omega);have eZ:(if r< r+h/\i.1< r+h-r then 1 else 0)<=1:=(by split_ifs <;> omega);have fs:(if r+1< r+h/\i.1+1< r+h-r then 1 else 0)<=1:=(by split_ifs <;> omega);omega
 have dg:y0∉a5:=fun h=>qP aY h (kf ⟨
  jW _ (jG _ (ki ⟨⟨1,by omega⟩,pz _,aR⟩)),by
  simp only[ps,km,pO]
  exact ⟨fun hD=>by
   have:=(kx (bD ⟨0,by omega⟩ hD)).2;exact this (jG _ (ki ⟨⟨1,by omega⟩,pz _,aR⟩)),
   (W ⟨0,by omega⟩ ⟨0,by omega⟩).symm⟩⟩)
 have cm:bo≠y0:=fun h=>bx (by omega) (jW _ (jG _ (h▸ki ⟨⟨1,by omega⟩,pz _,aR⟩)));have cn:bF⊆(G.nb bo∩d (aw.1,!aw.2)) \ (a5∪(a8\(bF∪cv∪{bo,y0}))∪∅):=(by intro z hz;rcases kx (hNwend_sub hz) with ⟨bU,ad⟩;simp only[show r+h≠0 by omega,↓reduceIte,ps,pO] at ad;refine kf ⟨bU,?_⟩;simp only[pf,ps,pq,pO];exact ⟨ad.1,fun ⟨hA,_⟩=>ad.2 hA⟩);have cU:cv⊆(G.nb y0∩d (aL.1,!aL.2)) \ (a5∪(a8\(bF∪cv∪{bo,y0}))∪∅):=by
  intro z hz;have h1:=bD ⟨1,by omega⟩ hz;rw[aR] at h1;refine kf ⟨(kx h1).1,?_⟩;simp only[pf,ps,pq,pO]
  refine ⟨fun gj=>qP aY gj (kf ⟨
   jG _ (jC ⟨⟨1,by omega⟩,pz _,hz⟩),by
   simp only[ps,km,pO]
   exact ⟨fun gk=>qP (dN (fun h=>Nat.zero_ne_one (p4 Fin.val h): (⟨0,by omega⟩:Fin (2*l))≠⟨1,by omega⟩)) gk hz,
     fun e0=>(kx h1).2 (jG _ (e0▸ki ⟨⟨0,by omega⟩,pz _,ba⟩))⟩⟩),
   fun ⟨_,hNot⟩=>hNot.1.2 hz⟩
 obtain ⟨bi,eE,b2,dq,fy,ca,cI,_,e2,dr,eF⟩:=wN J n d e q R1 m M hk hr hl rfl bA N hx pP g F a8 a5 ∅ ep (ay a5 (r+h) (by omega) dn) c9 (au a5 ∅ ep c9 bM (by simp)) aw aL bo y0 bF cv dp ee cm (by simp[cH]) (by simp[dg]) cn cU hNwend_c (by linarith);let P0:List V:=ah++bi;let b6:Fs V:=a5∪bi.tf;have fF:bi≠[]:=(by intro h;rw[h] at b2;simp at b2);have aJ:Disjoint bi.tf a5:=z2 (subset_union_left.trans jd) ca;have co:=wu I cI;have aK:=wp (t:=r+h) (fun h=>by omega) dm c0 eE b2 aJ co;have eu:x4 G P0/\P0.head?=some x0/\P0.getLast?=some y0:=⟨aK.1,aK.2.1,aK.2.2.1.trans dq⟩;have dI:∀ j:Fin h,∃ u∈d (j,true),∃ w∈d (j,false),∃ pre suf:List V,P0=pre++[u,w]++suf:=(by intro j;by_cases hj:j.1+1< h;{obtain ⟨u,hu,w,hw,pre,suf,dZ⟩:=bS j (by omega);exact ⟨u,hu,w,hw,pre,suf++bi,by dsimp only[P0];rw[dZ];simp[zZ]⟩};{obtain ⟨u,hu,ct,fh⟩:=bT j (by omega);obtain ⟨pre,suf,e0⟩:=wo ct b2;exact ⟨u,hu,bo,fh,pre,suf,e0⟩});have b1:∀ s:Fin (2*l),(ao s).2=false<->cW s∈A:=by
  intro s;have hs:cW s∈d ((ao s).1,(ao s).2):=bO s
  cases hb:(ao s).2
  {rw[hb] at hs;simp[(p (ao s).1).1 hs]};{rw[hb] at hs;exact ⟨fun h=>Bool.noConfusion h,fun hA=>(qP hf hA ((p (ao s).1).2 hs)).elim⟩}
 let aF:Fin l->ℤ:=fun s=>(if x s∈A then 1 else 0)+(if y s∈A then 1 else 0)-1;have cV:b6=P0.tf\L:=aK.2.2.2.symm;have cp:(#(b6∩d (i0,false)): ℤ)-(#(b6∩d (i0,true)): ℤ)=aF ⟨0,by omega⟩:=by
  have bN:∀ c,#(b6∩d c)=#(a5∩d c)+#(bi.tf∩d c):=fun c=>by
   rw[qF];exact ze (ke jc jc aJ.symm)
  rw[bN (i0,false),bN (i0,true)];push_cast;have h1:=cG;simp only[show 0< r+h by omega,p5] at h1;have h2:=dr;rw[cl] at h2;have dJ:ag.2=false<->x0∈A:=ba▸b1 ⟨0,by omega⟩;have dK:aL.2=false<->y0∈A:=aR▸b1 ⟨1,by omega⟩;dsimp only[aF,i0] at h1 h2 ⊢;change _=(if x0∈A then 1 else 0)+(if y0∈A then 1 else 0)-1
  cases hbx:ag.2 <;> cases hby:aL.2 <;>
   simp only[hbx,hby,zD,zE,↓reduceIte,false_iff,true_iff] at dJ dK h1 h2 ⊢ <;>
   simp only[dJ,dK,↓reduceIte] <;> omega
 have bW:Disjoint b6 (a8 \ (uF (fun s:Fin (2*l)=>s.1< 2) |>.biUnion fun s=>insert (cW s) (D s))):=wz hY ba aR aY ca (fun z eo hA=>(kx (hNwend_sub eo)).2 (jG _ (by rw[if_neg (by omega)];exact hA))) (bx (by omega));let f9:Fin h->ℕ:=fun i=>ep i+(if i=aw.1 then 1 else 0)+(if i=aL.1 then 1 else 0)+(if aw.2=aL.2/\i=i0 then 2 else 0);have dL:∀ i:Fin h,f9 i<=2*Nat.floor ae+4*1+8:=fun i=>by
  have h1:=wl an ai bP (r+h) i;have h2:=bw i;dsimp only[f9,ae] at h1 ⊢;have eX:(if 0< r+h/\ag.1=i then 1 else 0)<=1:=(by split_ifs <;> omega);have eY:(if 0< r+h/\i=i0 then 2 else 0)<=2:=(by split_ifs <;> omega);have eZ:(if r< r+h/\i.1< r+h-r then 1 else 0)<=1:=(by split_ifs <;> omega);have fs:(if r+1< r+h/\i.1+1< r+h-r then 1 else 0)<=1:=(by split_ifs <;> omega);have gr:(if i=aw.1 then 1 else 0)<=1:=(by split_ifs <;> omega);have gs:(if i=aL.1 then 1 else 0)<=1:=(by split_ifs <;> omega);have gu:(if aw.2=aL.2/\i=i0 then 2 else 0)<=2:=(by split_ifs <;> omega);omega
 let ev:Fs V->ℕ->Prop:=fun U k=>
  (∀ i:Fin h,i≠i0->#(U∩d (i,false))=#(U∩d (i,true)))/\
  ((#(U∩d (i0,false)): ℤ)-(#(U∩d (i0,true)): ℤ)=∑ s∈uF (fun s:Fin l=>s.1< k),aF s)
 obtain ⟨P,g9,da,fi,fj,cc,e3,⟨e4,ds⟩⟩:=wr (r:=r) (Lmax:=Lmax) (Mstep:=9) (epStep:=4) (epBase:=8) hY d o L hh I x y cW bB bC di dj ao D dN bD ae ev P0 b6 f9 eu cV (k6 d0 cI)
   (by
      dsimp only[b6];have h1:=(kl a5 bi.tf).trans (zy (qi bi) _);have eV:1<=Lmax:=Nat.le_trans (by decide:1<=2) (jK 2 _);have cu:9*Lmax*(r+h+1)=9*Lmax*(r+h)+9*Lmax:=(by ring)
      rw[cu];omega)
   bW eF dL
   ⟨fun i hi=>by rw[wv aJ,wv aJ,d1 i hi,e2 i hi],
    by
      have cy:(uF fun s:Fin l=>s.1< 1)={⟨0,by omega⟩}:=(by ext s;simp only[pk,pz,p5,km,kR];omega)
      rw[cy,Finset.sum_singleton];exact cp⟩
   (fun k hk1 hkl UsedK epK _ hUK_sz hUK_ep hepK_le ⟨hUK_bal,hUK_bal0⟩ hx_notU hy_notU hDx_sub hDy_sub=>by
     let sk:Fin l:=⟨k,hkl⟩;let b3:Fin (2*l):=⟨2*k,by omega⟩;let b4:Fin (2*l):=⟨2*k+1,by omega⟩;have dM:∀ i,epK i<=2*Nat.floor ae+4*C+12:=fun i=>by have:=hepK_le i;omega
     obtain ⟨Lk,eG,dt,du,fz,cd,e5,_,e6,dv,eH⟩:=wN J n d e q R1 m M hk hr hl rfl bA N hx pP g F a8 UsedK ∅ epK (ay UsedK (r+h+k) (by omega) hUK_sz) hUK_ep (au UsedK ∅ epK hUK_ep dM (by simp)) (ao b3) (ao b4) (x sk) (y sk) (D b3) (D b4) (bB sk▸bO b3) (bC sk▸bO b4) (W sk sk) (by simpa[sk] using hx_notU) (by simpa[sk] using hy_notU) hDx_sub hDy_sub (by rw[bc];linarith) (by rw[bc];linarith);have cz:Disjoint Lk.tf UsedK:=z2 (subset_union_left.trans jd) cd;have bN:∀ c,#((UsedK∪Lk.tf)∩d c)=#(UsedK∩d c)+#(Lk.tf∩d c):=fun c=> wv cz
     refine ⟨Lk,fun i=>epK i+(if i=(ao b3).1 then 1 else 0)+(if i=(ao b4).1 then 1 else 0)+(if (ao b3).2=(ao b4).2/\i=i0 then 2 else 0),eG,dt,du,
      by have eV:1<=Lmax:=Nat.le_trans (by decide:1<=2) (jK 2 _);omega,
      cd,e5,eH,
      fun i=>by
       dsimp only;have h2:=hepK_le i;have eX:(if i=(ao b3).1 then 1 else 0)<=1:=(by split_ifs <;> omega);have eY:(if i=(ao b4).1 then 1 else 0)<=1:=(by split_ifs <;> omega);have eZ:(if (ao b3).2=(ao b4).2/\i=i0 then 2 else 0)<=2:=(by split_ifs <;> omega);omega,
      ⟨fun i hi=>by rw[bN,bN,hUK_bal i hi,e6 i hi],by
       rw[bN (i0,false),bN (i0,true)];push_cast;have cy:(uF fun s:Fin l=>s.1< k+1)=insert sk (uF fun s:Fin l=>s.1< k):=(by ext s;simp only[pk,pz,p5,pl,kR,sk];omega);rw[cy,Finset.sum_insert (by simp[sk])];have dJ:(ao b3).2=false<->x sk∈A:=bB sk▸b1 b3;have dK:(ao b4).2=false<->y sk∈A:=bC sk▸b1 b4;have h2:=dv;have fw:((#(Lk.tf∩d (i0,false)): ℤ)-(#(Lk.tf∩d (i0,true)): ℤ))=aF sk:=by
        dsimp only[aF,i0] at h2 ⊢
        cases hbx:(ao b3).2 <;> cases hby:(ao b4).2 <;>
          simp only[hbx,hby,zD,zE,↓reduceIte,false_iff,true_iff] at dJ dK h2 ⊢ <;>
          simp only[dJ,dK,↓reduceIte] <;> omega
       linarith⟩⟩)
 have dh:∑ s∈uF (fun s:Fin l=>s.1< l),aF s=0:=by
  have cy:(uF fun s:Fin l=>s.1< l)=univ:=(by ext s;simp[s.2]);rw[cy];have cg:∀ f:Fin l->V,#(uF fun s:Fin l=>f s∈A)+#(uF fun s:Fin l=>f s∈B)=l:=fun f=>by
   have hu:(uF fun s:Fin l=>f s∈A)∪(uF fun s:Fin l=>f s∈B)=univ:=(by ext s;simp only[ps,pk,pz,p5,p8];exact k3 (hg.symm▸pz (f s)));have hd:Disjoint (uF fun s:Fin l=>f s∈A) (uF fun s:Fin l=>f s∈B):=(by rw[zo];intro s h1 h2;exact qP hf (kh h1).2 (kh h2).2);rw[<- ze hd,hu,qs,qk]
  have fZ:#(uF fun s:Fin l=>x s∈A)+#(uF fun s:Fin l=>y s∈A)=l:=(by have:=cg x;have:=cg y;omega);have aH:∑ s:Fin l,aF s=(#(uF fun s:Fin l=>x s∈A): ℤ)+(#(uF fun s:Fin l=>y s∈A): ℤ)-(l:ℤ):=(by dsimp only[aF];rw[qZ,qY,jn,jn,jk,qs,qk,kF,mul_one]);rw[aH];omega
 refine ⟨P,fi,fj,?_,?_,e3,da▸dI⟩;{intro v hv;obtain ⟨s,rfl⟩:=cL v hv;refine jC ⟨⟨0,by omega⟩,pz _,?_⟩;rw[da];exact qc (zu _ (e1 s (by omega)))};{intro i;rw[cc i false,cc i true];by_cases hi:i=i0;{subst hi;rw[dh] at ds;omega};{exact e4 i hi}}
set_option maxHeartbeats 2400000 in
theorem wP {g o:Z}(d:0< g)(e:g<=1)(r:0< o)(f:o<=1)(C:ℕ): ∃ n0:ℕ,∀ {V:Type*} [Ft V] [De V] (G:Sg V) [Dr G.Adj] (A B:Fs V),n0<=Fc V->zN G->Disjoint A B->A∪B=univ->#A=#B->(∀ u v,G.Adj u v->(u∈A/\v∈B)\/(u∈B/\v∈A))->g*(Fc V:Z)<=(G.minDegree:Z)->yD G (g*(Fc V:Z))->∃ U:Fs V,(#U:Z)< o*(Fc V:Z)/\xR G A B C U:=by
 let d2:Z:=g/8;have af:0< d2:=(by positivity);let ag:Z:=d2/2;have aL:0< ag:=(by positivity);let aW:Z:=ag*g^2/16000;have a1:0< aW:=(by positivity);let X:Z:=ag*g^2/8000;have ap:0< X:=(by positivity);let L_ub:Z:=4/X+2;have bU:0< L_ub:=(by positivity)
 let t:Z:=min (g*aW) (min (o/4) (min (g/20)
  (min ((X/(288*L_ub))^2) ((g/384)^2))))
 have F:0< t:=(by positivity);have ah:t<=g*aW:=kX _ _;have S:t<=o/4:=(kD _ _).trans (kX _ _);have hJ:t<=g/20:=(kD _ _).trans ((kD _ _).trans (kX _ _));have ai:t<=(X/(288*L_ub))^2:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _)));have aj:t<=(g/384)^2:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kD _ _)));have a4:Real.sqrt t<=X/(288*L_ub):=(zX ai).trans_eq (ku (by positivity));have h6:Real.sqrt t<=g/384:=(zX aj).trans_eq (ku (by positivity));let d1:Z:=min (g*t/16) (d2/2);have hg:0< d1:=(by positivity);have a5:d1<=d2:=(kD _ _).trans (by linarith);have hl:d1<=g*t/16:=kX _ _;let N:Z:=d1/2;have Q:0< N:=(by positivity);have hK:N<=1:=(by dsimp only[N,d2] at*;linarith);let θ:Z:=min (N/16) (min (o/4) (min (g/16) (1/32)));have hh:0 < θ:=(by positivity);have h7:θ < 1/2:=(kD _ _).trans_lt ((kD _ _).trans_lt ((kD _ _).trans_lt (by norm_num)));let h8:Z:=min (N/(16*(C:Z)+8)) (1/(32*(C:Z)+16));have hA:0< h8:=(by positivity);let hL:Z:=θ*N/16;have hZ:0< hL:=(by positivity);have a0:hL<=1:=(by have bW:θ<=1:=h7.le.trans (by norm_num);dsimp only[hL];nlinarith only[bW,hK,hh,Q]);obtain ⟨aJ,bv,bw,ab,c4⟩:=xP hZ a0;obtain ⟨bx,ac,c5⟩:=xA hh (by positivity:0< N/4) (by linarith:N/4< 1)
 let Y:Z:=min (1/2) (min (d1/2000) (min (θ*aJ/100)
  (min (h8/200) (min (t/100) (min (g/1000) (θ / 100))))))
 have O:0< Y:=(by positivity);have aX:Y< 1:=(kX _ _).trans_lt (by norm_num);have hm:Y<=d1/2000:=(kD _ _).trans (kX _ _);have aY:Y<=θ*aJ/100:=(kD _ _).trans ((kD _ _).trans (kX _ _));have aZ:Y<=h8/200:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _)));have ak:Y<=t/100:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _))));have hn:Y<=g/1000:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kX _ _)))));have bn:Y<=θ / 100:=(kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans ((kD _ _).trans (kD _ _)))));let N':ℕ:=max (Nat.ceil (48/t)+16) (max (Nat.ceil (64/X)+32) (Nat.ceil (32/g)+8));obtain ⟨hj,bz,cl,bA,c6⟩:=x3 O aX N';let ε_sr:Z:=4*Y;let h9:ℕ:=max (max bx (Nat.ceil (16/(θ*N))+2))
  (max (max (Nat.ceil (2*(bv:Z) / θ)+4) (Nat.ceil ((4*(Nat.ceil L_ub:Z)+10) / ε_sr)+4)) (max (max (Nat.ceil ((32*(C:Z)+80)/Real.sqrt t)+4) (Nat.ceil ((2*(C:Z))/min (N/4) (1/32))+4)) (max (Nat.ceil (2/h8)+4) (max (Nat.ceil (((C:Z)+3)/t)+4) (Nat.ceil (16/Y)+16)))))
 let n0:ℕ:=max bz (4*hj*h9+8*hj+16);refine ⟨n0,?_⟩;intro V _ _ G _ A B aD hI bg ao bE bh aK bT
 classical
 set n:Z:=(Fc V:Z);have ho:0< n:=(by have:0< Fc V:=jX (by omega) aD;dsimp only[n];exact_mod_cast this);have aq:0< G.minDegree:=(by have:(0:Z)< (G.minDegree:Z):=jX (pH d ho) aK;exact_mod_cast this);obtain ⟨k,m,R,G1,G2,cc,cd,hP,bS,hG,E,hy,b9,hz,ay,hk,ad,ba,bb,aT,bV⟩:=c6 G (fun v=>decide (v∈B)) (d1:=d1) (d2:=d2) ((kY _ _).trans aD) hg.le a5 (by dsimp only[d2];linarith);let V0:=univ\uB R;have a6:0< k:=(by have:16<=N':=le_trans (by omega) (kY _ _);omega);have aG:(1-Y)*n<=(k:Z)*(m:Z):=w4 R E hy hz;have bl:2*h9+4<=m:=
  wC ((by
      have:2*2*hj*h9+4*2*hj=4*hj*h9+8*hj:=(by ring)
      omega:2*2*hj*h9+4*2*hj<=n0).trans aD)
   a6 bS (kX _ _) aG
 have ar:∀ i:Fin k,(R i).Nonempty:=fun i=>kU (E i▸hG);let hi:Fin k->Bool:=fun i=>decide ((ar i).choose∈B);have I:∀ i:Fin k,(hi i=false->R i⊆A)/\(hi i=true->R i⊆B):=by
  intro i;have bX:∀ v∈R i,decide (v∈B)=hi i:=fun v hv=> b9 i v hv (ar i).choose (ar i).choose_spec
  exact ⟨fun hf v hv=>(k3 (ao.symm▸pz v)).resolve_right (by simpa using (bX v hv).trans hf),
   fun ht v hv=>by simpa using (bX v hv).trans ht⟩
 obtain ⟨h5,hS,_,az,ae,hT,_,P,hU,hV⟩:=wD hG R E hy d af.le (by dsimp only[d2];linarith) hz ay hk (fun v hv=>(ad v hv).2) ba bb aT bT;have al:∀ i j,h5.Adj i j->hi i≠hi j:=by
  intro i j aE hx;obtain ⟨_,u,hu,v,hv,c7⟩:=(ae i j).mp aE;rcases bh u v (hk c7) with ⟨cn,co⟩|⟨cp,cq⟩ <;> cases hs:hi i
  {exact qP bg ((I j).1 (hx.symm.trans hs) hv) co};{exact qP bg cn ((I i).2 hs hu)};{exact qP bg ((I i).1 hs hu) cp};{exact qP bg cq ((I j).2 (hx.symm.trans hs) hv)}
 let δ:Z:=(d1+2*Y)/g;have bo:δ<=t/4:=(by dsimp only[δ];rw[pc d];have bY:2*Y<=g*t/16:=(by linarith);linarith only[hl,bY,pH d F]);have a7:(1 - δ)*(∑ v:V,(G.degree v:Z))<=∑ v:V,(G1.degree v:Z):=w5 hI d hg.le O.le aK V0 hz (fun v hv=>(ad v hv).1);have ⟨h2h_le_k',h2h_lb',hh_pos',hh_ht'⟩:=wE (mult:=2) R E hy (by omega) a6 hG F (S.trans (by linarith)) bo (by simpa[show 24*(2:Z)=48 by norm_num] using wA (a:=48) (b:=t) ((by omega:Nat.ceil (48/t)<=N').trans hP));set h:ℕ:=Nat.floor ((1-t/4)*(k:Z)/2);have a2:2*h<=k:=(by simpa[h] using h2h_le_k');have a8:(1-t/3)*(k:Z)<=2*(h:Z):=(by simpa[h] using h2h_lb');have hE:0< h:=(by simpa[h] using hh_pos');have bI:(h:Z)<=(1 - δ)*n/(2*(m:Z)):=(by simpa[h,n] using hh_ht');obtain ⟨M,hp,bc⟩:=ys G G1 hI aq hk a7 hG R hy E hi h5 al hT h bI;let hM:Fin h ≃ {p // p∈M}:=(qr (by rw[qn,bc])).symm;let hd:Fin h->Fin k:=fun i=>(hM i).1.1;let he:Fin h->Fin k:=fun i=>(hM i).1.2;have hB:∀ i,h5.Adj (hd i) (he i):=fun i=>(hp.1 _ (hM i).2).2.2;have K:∀ i,hi (hd i)=false:=fun i=>(kh (hp.1 _ (hM i).2).1).2;have L:∀ i,hi (he i)=true:=fun i=>(kh (hp.1 _ (hM i).2).2.1).2;have a9:zF hd:=fun i j aE=>hM.injective (kS (hp.2.1 (hM i).2 (hM j).2 aE));have aa:zF he:=fun i j aE=>hM.injective (kS (hp.2.2 (hM i).2 (hM j).2 aE));have aH:4/Y<=(m:Z):=by
  have h1:=wA (a:=16) (b:=Y) (((by omega:_<=_+16).trans
   ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _)))))).trans (by omega:h9<=m))
  linarith only[h1,show 0< 4/Y by positivity,show 16/Y=4*(4/Y) by ring]
 obtain ⟨c8,c9,hq,bd,hW⟩:=xy O (by linarith) (a5.trans (by dsimp only[d2];linarith)) aH (fun i=>R (hd i)) (fun i=>R (he i)) (fun i=>E (hd i)) (fun i=>E (he i)) (fun i=>⟨(P _ _ (hB i)).2.1,(P _ _ (hB i)).2.2⟩);set hN:ℕ:=Nat.ceil (Y*(m:Z));set m':ℕ:=m-hN;have s:h9<=m':=(by have au:(hN:Z)< Y*(m:Z)+1:=zx (by positivity);have bZ:Y<=1/4:=(by linarith);have cf:(4:Z)<=(m:Z):=(by exact_mod_cast (by omega:4<=m));have bJ:(hN:Z)<=(m:Z)/2:=(by nlinarith only[au,bZ,cf]);have bK:2*hN<=m:=(by exact_mod_cast (show (2*hN:Z)<=(m:Z) by linarith));omega);have h0:0< m':=jX (jX ac ((kY _ _).trans (kY _ _))) s;have aM:(0:Z)< (m':Z):=jo h0;let Cl:Fin h × Bool->Fs V:=fun p=>if p.2 then c9 p.1 else c8 p.1;let T:Fin h × Bool->Fin k:=fun p=>if p.2 then he p.1 else hd p.1;have hw:zF T:=by
  rintro ⟨i1,b1⟩ ⟨i2,b2⟩ hx
  cases b1 <;> cases b2 <;> simp only[T,↓reduceIte,zD] at hx
  {exact px (a9 hx) rfl};{exfalso;have h1:=K i1;rw[hx,L i2] at h1;exact Bool.noConfusion h1};{exfalso;have h1:=L i1;rw[hx,K i2] at h1;exact Bool.noConfusion h1};{exact px (aa hx) rfl}
 have J:∀ c,#(Cl c)=m':=(by rintro ⟨i,b⟩;cases b <;> [exact (hq i).2.2.1;exact (hq i).2.2.2]);have D:∀ c,Cl c⊆R (T c):=(by rintro ⟨i,b⟩;cases b <;> [exact (hq i).1;exact (hq i).2.1]);have hF:Pairwise fun c1 c2=>Disjoint (Cl c1) (Cl c2):=fun c1 c2 hne=> ke (D c1) (D c2) (hy (fun h=>hne (hw h)));have aN:∀ i:Fin h,Cl (i,false)⊆A/\Cl (i,true)⊆B:=fun i=> ⟨(D (i,false)).trans ((I (hd i)).1 (K i)),(D (i,true)).trans ((I (he i)).2 (L i))⟩
 let R1:Sg (Fin h × Bool):={
  Adj:=fun p q=>h5.Adj (T p) (T q)
  symm:=⟨fun _ _ h=>h.symm⟩
  loopless:=⟨fun _ h=>h5.loopless.irrefl _ h⟩
 }
 let R2:Sg (Fin h × Bool):={
  Adj:=fun p q=>hS.Adj (T p) (T q)
  symm:=⟨fun _ _ h=>h.symm⟩
  loopless:=⟨fun _ h=>hS.loopless.irrefl _ h⟩
 }
 have bH:R2<=R1:=fun _ _ h=>az h;have aO:∀ p q,R1.Adj p q->p.2≠q.2:=(by intro p q bi hx;have bL:hi (T p)=p.2:=(by rcases p with ⟨i,b⟩;cases b <;> [exact K i;exact L i]);have bp:hi (T q)=q.2:=(by rcases q with ⟨i,b⟩;cases b <;> [exact K i;exact L i]);exact al (T p) (T q) bi (bL.trans (hx.trans bp.symm)));have b0:∀ p q,R1.Adj p q->G.IsUniform ε_sr (Cl p) (Cl q)/\N<=(G.edgeDensity (Cl p) (Cl q): Z):=(by intro p q bi;obtain ⟨_,aA,aB⟩:=P (T p) (T q) bi;have bq:=hW (R (T p)) (R (T q)) (Cl p) (Cl q) (D p) (D q) (E _) (E _) (J p) (J q) aA;exact ⟨bq.1,by dsimp only[N];linarith only[bq.2,aB,hm,hg]⟩);have aP:∀ p q,R2.Adj p q->ag<=(G.edgeDensity (Cl p) (Cl q): Z):=(by intro p q bi;obtain ⟨aA,aB⟩:=hU (T p) (T q) bi;have bq:=hW (R (T p)) (R (T q)) (Cl p) (Cl q) (D p) (D q) (E _) (E _) (J p) (J q) aA;dsimp only[ag];linarith only[bq.2,aB,hm,a5,af]);have aQ:yD R2 (g*(2*(h:Z))/10):=(by have bM:(#(univ\univ.image T): Z)<=t*(k:Z):=(by have hc:#(univ\univ.image T)=k-2*h:=(by rw[zw (kW _),qs,qU _ hw,qs];simp[pD]);rw[hc,ks a2];push_cast;have h1:(k:Z)-2*(h:Z)<=t/3*(k:Z):=(by linarith);have h2:0<=t*(k:Z):=(by positivity);linarith);refine (wc (H:=hS) (H':=R2) T hw (fun _ _=>pJ) hV bM).mono ?_;have hP:2*(h:Z)<=(k:Z):=(by exact_mod_cast a2);have h1:t*(k:Z)<=g/20*(k:Z):=qB hJ (j3 _);nlinarith only[d,hP,h1]);let aR:Fs V:=univ\uB Cl;have ⟨h2hm'_le_n,hV0'_R⟩:=wJ Cl J hF;have W:(#aR:Z)<=t/2*n:=by
  have bs:(1-2*Y)*(m:Z)<=(m':Z):=(by have au:(hN:Z)< Y*(m:Z)+1:=zx (by positivity);have h1:(1:Z)<=Y*(m:Z):=(by have:=(pc O).mp aH;linarith);have bN:(m':Z)=(m:Z)-(hN:Z):=ks (by omega);linarith);have h1:(1-t/3)*(1-2*Y)*((k:Z)*(m:Z))<=2*(h:Z)*(m':Z):=by
   have ch:0<=1-2*Y:=(by linarith)
   calc
    (1-t/3)*(1-2*Y)*((k:Z)*(m:Z)) =((1-t/3)*(k:Z))*((1-2*Y)*(m:Z)):=by ring
    _<=(2*(h:Z))*(m':Z):=mul_le_mul a8 bs (by positivity) (by positivity)
    _=2*(h:Z)*(m':Z):=by ring
  have h3:1-t/2<=(1-t/3)*(1-2*Y)*(1-Y):=(by have ci:0<=1-t/3:=(by linarith);have ha:1-3*Y<=(1-2*Y)*(1-Y):=(by nlinarith only[pv Y]);have hb:=qG ha ci;have hc:1-t/2<=(1-t/3)*(1-3*Y):=(by nlinarith only[ak,O,F]);linarith only[hb,hc,show (1-t/3)*((1-2*Y)*(1-Y))=(1-t/3)*(1-2*Y)*(1-Y) by ring]);have bO:0<=(1-t/3)*(1-2*Y):=(by have:0<=1-t/3:=(by linarith);have:0<=1-2*Y:=(by linarith);positivity);have h4:(1-t/2)*n<=2*(h:Z)*(m':Z):=((qB h3 ho.le).trans_eq (by ring)).trans ((qG aG bO).trans h1);linarith
 have av:n<=2*(2*(h:Z)*(m':Z)):=(by have aw:t<=1/4:=S.trans (by linarith);nlinarith only[W,hV0'_R,ho,aw]);let w:(Fin h × Bool)->(Fin h × Bool)->Z:=fun p q=>
  if R1.Adj p q then (G.edgeDensity (Cl p) (Cl q): Z) else 0
 let cs:Z:=min ((G.minDegree:Z)/(m':Z)) (2*(h:Z));have ⟨hdeg0_lb,hw_deg⟩:=w6 hI hk hE h0 R hy h5 (fun i j aE=>(P i j aE).1) hT Cl T J D hF R1 (fun _ _=>pJ) d e F a1 (by dsimp only[aW,ag,d2];have c3:g^2<=1:=kZ d.le e;nlinarith only[c3,d,e]) hl ak ah aK (fun v hv=>(ad v hv).1) h2hm'_le_n W;have hD:=wb R1 R2 bH aO w d e aL (by dsimp only[ag,d2];linarith) a1.le (by dsimp only[aW];rfl) hdeg0_lb (kD _ _) (fun p q=>by dsimp only[w];split_ifs <;> [exact edgeDensity_nonneg' G _ _;norm_num]) (fun p q=>by dsimp only[w];split_ifs <;> [exact edgeDensity_le_one' G _ _;norm_num])
  (fun p q=>by
   dsimp only[w];by_cases h:R1.Adj p q;{simp[h,h.symm,jx]}
   {have h':¬ R1.Adj q p:=fun cr=>h cr.symm;simp[h,h']})
  (fun p q h=>by simp[w,h])
  (fun p q h=>by simp only[w,bH h,↓reduceIte];exact aP p q h)
  hw_deg aQ
 set b3:ℕ:=Nat.floor (X*(2*(h:Z)));have bP:∀ b:Bool,yv (fun i j:Fin h=>i≠j/\R1.Adj (i,!b) (j,b)) b3:=by
  have hx:ag*g^2*(2*(h:Z))/8000=X*(2*(h:Z)):=(by dsimp only[X];ring);intro b;cases b
  {simpa only[b3,<- hx,jR] using hD.1};{simpa only[b3,<- hx,kd] using hD.2}
 have aI:16/(θ*N)<=(m':Z):=wA (((by omega:_<=_+2).trans ((kE _ _).trans (kY _ _))).trans s);obtain ⟨hH,hX,hY,an,aC,a3⟩:=w7 h0 Cl J (by positivity:0 < ε_sr) Q hK hh h7 (by dsimp only[ε_sr];linarith) bd c5 (((kY _ _).trans (kY _ _)).trans s) aI h2hm'_le_n;let U:Fs V:=aR∪uB hH;have b4:(#U:Z)< o*n:=(by have bQ:θ<=o/4:=(kD _ _).trans (kX _ _);nlinarith only[a3,W,S,bQ,ho,r]);refine ⟨U,b4,?_⟩;intro l ca cm x y bF bG aV bj bk;have hQ:(k:Z)/2<=2*(h:Z):=(by have aw:t<=1/4:=S.trans (by linarith);nlinarith only[a8,aw,a6]);have ax:32/X<=2*(h:Z):=(by have h1:=wA (a:=64) (b:=X) (((by omega:_<=_+32).trans ((kY _ _).trans (kE _ _))).trans hP);linarith only[h1,hQ,show 64/X=2*(32/X) by ring]);have hR:16/g<=2*(h:Z):=(by have h1:=wA (a:=32) (b:=g) (((by omega:_<=_+8).trans ((kE _ _).trans (kE _ _))).trans hP);linarith only[h1,hQ,show 32/g=2*(16/g) by ring]);have ⟨hLmax_ε,hForb_bound⟩:=wF (mult_h:=1) (K_F:=36) (L_ub:=L_ub) (ε_sr:=ε_sr) hE (by omega) ap rfl F (by norm_num) ax (by simpa[show 8*(36:Z)*L_ub=288*L_ub by ring] using a4) (wB (by positivity:0 < ε_sr) (((by omega:_<=_+4).trans ((kE _ _).trans ((kY _ _).trans (kE _ _)))).trans s));have b5:(32*(C:Z)+80:Z)<=Real.sqrt t*(m':Z):=wB (zW F) (((by omega:_<=_+4).trans ((kY _ _).trans ((kY _ _).trans ((kE _ _).trans (kE _ _))))).trans s);have b6:(2*(C:Z))<=min (N/4) (1/32)*(m':Z):=wB (pN (by positivity) (by norm_num)) (((by omega:_<=_+4).trans ((kE _ _).trans ((kY _ _).trans ((kE _ _).trans (kE _ _))))).trans s);have b7:3*ε_sr*(m':Z)<=(Nat.floor (h8*(m':Z)): Z):=wG hA h0 (by dsimp only[ε_sr];linarith) (((by omega:_<=_+4).trans ((kY _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _))))).trans s);have bt:8/N<=(m':Z):=(by rw[jJ Q (by positivity)];nlinarith only[h7,Q]: 8/N<=16/(θ*N)).trans aI;have b8:(#aR:Z)<=t*(2*(h:Z))*(m':Z):=(by nlinarith only[W,av,F]);have aS:((#aR+h+C+2:ℕ): Z)<=2*t*(2*(h:Z))*(m':Z):=(by have h1:=wB (a:=(C:Z)+3) F (((by omega:Nat.ceil (((C:Z)+3)/t)<=Nat.ceil (((C:Z)+3)/t)+4).trans ((kY _ _).trans ((kE _ _).trans ((kE _ _).trans ((kE _ _).trans (kE _ _)))))).trans s);have cj:(1:Z)<=(h:Z):=(by exact_mod_cast hE);have ck:(0:Z)<=(C:Z):=j3 C;have h2:(h:Z)+(C:Z)+2<=t*(2*(h:Z))*(m':Z):=(by nlinarith only[cj,ck,h1]);push_cast;linarith);have am:(2*(C:Z))*h8<=min (N/8) (1/16):=(by have h1:h8<=min (N/(16*(C:Z)+8)) ((1/2:Z)/(16*(C:Z)+8)):=(by dsimp only[h8];rw[show (1/2:Z)/(16*(C:Z)+8)=1/(32*(C:Z)+16) by rw[div_div];congr 1;ring]);have h2:=wI (a:=1/2) Q (by norm_num) h1;rwa[show (1/2:Z)/8=1/16 by norm_num] at h2);have bu:∀ z∈aR,g/2*(2*(h:Z)*(m':Z))<=(#(G.nb z∩(uB Cl\U)): Z) - (2*(C:Z))*h8*(m':Z)-(2*(C:Z)):=w8 hI h0 Cl hH d aK h2hm'_le_n hR
   (by
     have bR:θ<=g/16:=(kD _ _).trans ((kD _ _).trans (kX _ _))
     nlinarith only[a3,W,hJ,bR,ho])
   ((am.trans (kD _ _)).trans (by norm_num))
   (b6.trans (qB (kD _ _) aM.le))
 obtain ⟨P0,bB,bC,bD,be,aU,bf⟩:=wO A B bg ao bE bh hE h0 ca cm Cl hH J hF aN hX aR (zj (kW _)) (fun c=>by rw[zo];intro v h1 h2;exact (kx h1).2 (jC ⟨c,pz c,h2⟩)) R1 (by positivity:0 < ε_sr) Q (by dsimp only[ε_sr,N];linarith) bt d e (by dsimp only[ε_sr];linarith) F hA (pM (kX _ _) ((kD _ _).trans ((kD _ _).trans (kD _ _)))) an bd b0 bP b8 (by simpa only[one_mul] using hLmax_ε) (by simpa only[one_mul] using hForb_bound) aS b5
   (by
    have h1:4*Real.sqrt t<=g/8:=(by linarith);have h2:2<=g/8*(2*(h:Z)):=(by have:=(pc d).mp hR;linarith)
    nlinarith only[h1,h2,show (0:Z)<=2*(h:Z) by positivity])
   (pM (by linarith) (by linarith))
   am b7 b6 bu x y bF bG aV bj bk
 exact w9 ca Cl hH J hF hX hh rfl (by dsimp only[ε_sr];linarith) hY (wH hh ab (((by omega:_<=_+4).trans ((kY _ _).trans ((kY _ _).trans (kE _ _)))).trans s)) aC (c4 G) P0 x y bB bC bD be aU true bf
lemma wQ {G:Sg V}: ∀ (a:V) (d:List V),yt G.Adj (a::d)->∃ (b:V) (p:G.Walk a b),p.support=a::d:=by
 intro a d;induction d generalizing a with | nil=>intro _;exact ⟨a,Walk.nil,rfl⟩ | cons b tl ih=> intro h;obtain ⟨c,p,e⟩:=ih b h.2;exact ⟨c,Walk.cons h.1 p,by simp[e]⟩
lemma wR {G:Sg V}{L:List V}(f:x4 G L)(e:L≠[])(d:L.tf=univ): HasHamiltonianPath G:=by
 cases L with | nil=>exact (e rfl).elim | cons a rest=> obtain ⟨b,p,j⟩:=wQ a rest f.2;refine ⟨a,b,p,fun v=>?_⟩;rw[j];have h:v∈a::rest:=qd (d.symm▸pz v);have i:=List.nodup_iff_count_le_one.mp f.1 v;have g:=List.count_pos_iff.mpr h;omega
def wS (G:Sg V){q:ℕ}(s:ℕ)(P:Fin q->Fs V): Sg (Fin q):={
 Adj:=fun i j=>i≠j/\∃ M:Fs (V × V),yo (P i) (P j) G.Adj M/\#M=s/q
 symm:=⟨by
  rintro i j ⟨hne,M,⟨hMmem,hMfst,hMsnd⟩,hMcard⟩
  refine ⟨hne.symm,M.image Prod.swap,⟨fun p hp=>?_,fun p1 hp1 p2 hp2 heq=>?_,fun p1 hp1 p2 hp2 heq=>?_⟩,?_⟩
  {
   rcases kz hp with ⟨e,he,rfl⟩
   exact ⟨(hMmem e he).2.1,(hMmem e he).1,(hMmem e he).2.2.symm⟩
  }
  {
   rcases kz hp1 with ⟨e1,he1,rfl⟩;rcases kz hp2 with ⟨e2,he2,rfl⟩
   rw[hMsnd he1 he2 heq]
  }
  {
   rcases kz hp1 with ⟨e1,he1,rfl⟩;rcases kz hp2 with ⟨e2,he2,rfl⟩
   rw[hMfst he1 he2 heq]
  }
  {rw[qU _ Prod.swap_injective,hMcard]}⟩
 loopless:=⟨fun _ ⟨h,_⟩=>h rfl⟩
}
lemma wT {G:Sg V}[Dr G.Adj](m:G.Connected)(g:zN G){q s:ℕ}(o:2<=q)(n:q<=s)(P:Fin q->Fs V)(d:∀ i,#(P i)=s)(f:Pairwise fun i j=>Disjoint (P i) (P j))(l:uB P=univ)(k:∀ i:Fin q,∀ σ∈ya G,∃ j:Fin q,(P i).image σ=P j): (wS G s P).Connected/\zN (wS G s P):=by
 let F:=wS G s P
 classical
 have hy:0< s:=(by omega);have K:∀ i:Fin q,(P i).Nonempty:=fun i=>kU (d i▸hy);have h0:∀ v:V,∃ i:Fin q,v∈P i:=fun v=>by
  have:=jT (l.symm▸pz v);rcases this with ⟨i,_,hi⟩;exact ⟨i,hi⟩
 let J:V->Fin q:=fun v=>(h0 v).choose;have E:∀ v,v∈P (J v):=fun v=>(h0 v).choose_spec;have A:∀ i,∀ v∈P i,J v=i:=fun i v hv=>by
  by_contra ho;exact qP (f ho) (E v) hv
 let r:∀ σ∈ya G,Fin q->Fin q:=fun σ hσ i=>(k i σ hσ).choose;have t:∀ σ (hσ:σ∈ya G) (i:Fin q),(P i).image σ=P (r σ hσ i):=fun σ hσ i=>(k i σ hσ).choose_spec;have L:∀ σ (hσ:σ∈ya G),zF (r σ hσ):=(by intro σ hσ i j Y;by_contra ho;obtain ⟨u,W⟩:=K i;have h1:σ u∈P (r σ hσ j):=Y▸t σ hσ i▸ki ⟨u,W,rfl⟩;rw[<- t σ hσ j] at h1;rcases kz h1 with ⟨v,hv,af⟩;exact qP (f ho) W (σ.injective af▸hv));have N:∀ σ (hσ:σ∈ya G) (v:V),J (σ v)=r σ hσ (J v):=fun σ hσ v=> A _ _ (t σ hσ (J v)▸ki ⟨v,E v,rfl⟩);have h3:∀ σ (hσ:σ∈ya G) (i j:Fin q),F.Adj (r σ hσ i) (r σ hσ j)<->F.Adj i j:=by
  have hG:∀ τ (h8:τ∈ya G) (a b:Fin q),F.Adj a b->F.Adj (r τ h8 a) (r τ h8 b):=(by rintro τ h8 a b ⟨ho,M,⟨h9,hL,hN⟩,hF⟩;refine ⟨fun h=>ho (L τ h8 h),M.image (fun e=>(τ e.1,τ e.2)),⟨?_,?_,?_⟩,?_⟩;{intro p hp;rcases kz hp with ⟨e,he,rfl⟩;exact ⟨t τ h8 a▸ki ⟨e.1,(h9 e he).1,rfl⟩,t τ h8 b▸ki ⟨e.2,(h9 e he).2.1,rfl⟩,(yb.mp h8 e.1 e.2).mpr (h9 e he).2.2⟩};{intro p1 hk p2 hl Y;rcases kz hk with ⟨e1,hA,rfl⟩;rcases kz hl with ⟨e2,hO,rfl⟩;have:e1=e2:=hL hA hO (τ.injective Y);rw[this]};{intro p1 hk p2 hl Y;rcases kz hk with ⟨e1,hA,rfl⟩;rcases kz hl with ⟨e2,hO,rfl⟩;have:e1=e2:=hN hA hO (τ.injective Y);rw[this]};{rw[qU _ (fun e1 e2 h=>px (τ.injective (kT h).1) (τ.injective (kT h).2)),hF]});intro σ hσ i j;constructor
  {
   intro C;have ha:=yf hσ;have hb:∀ c:Fin q,r σ⁻¹ ha (r σ hσ c)=c:=fun c=>by
    obtain ⟨u,W⟩:=K c;have h1:σ⁻¹ (σ u)∈P (r σ⁻¹ ha (r σ hσ c)):=t σ⁻¹ ha _▸ki ⟨σ u,t σ hσ c▸ki ⟨u,W,rfl⟩,rfl⟩;change σ.symm (σ u)∈_ at h1;rw[σ.symm_apply_apply] at h1;exact (A _ u h1).symm.trans (A _ u W)
   rw[<- hb i,<- hb j];exact hG σ⁻¹ ha _ _ C
  }
  {exact hG σ hσ i j}
 have hd:zN F:=(by intro i j;obtain ⟨u,W⟩:=K i;obtain ⟨v,hv⟩:=K j;obtain ⟨σ,hσ,a3⟩:=yg g u v;let e:=Equiv.ofBijective (r σ hσ) ((Finite.injective_iff_bijective).mp (L σ hσ));refine ⟨{toEquiv:=e,map_rel_iff':=fun {a b}=>h3 σ hσ a b},?_⟩;change r σ hσ i=j;have h1:v∈P (r σ hσ i):=t σ hσ i▸ki ⟨u,W,a3⟩;exact (A _ v h1).symm.trans (A _ v hv));let D:Fin q->Fin q->Prop:=fun i j=>i≠j/\(∃ u∈P i,∃ v∈P j,G.Adj u v)/\¬ F.Adj i j;have O:∀ σ (hσ:σ∈ya G) (i j:Fin q),D (r σ hσ i) (r σ hσ j)<->D i j:=(by intro σ hσ i j;have hq:r σ hσ i≠r σ hσ j<->i≠j:=⟨fun h Y=>h (Y▸rfl),fun h Y=>h (L σ hσ Y)⟩;have h7:(∃ u∈P (r σ hσ i),∃ v∈P (r σ hσ j),G.Adj u v)<->(∃ u∈P i,∃ v∈P j,G.Adj u v):=(by rw[<- t σ hσ i,<- t σ hσ j];constructor;{rintro ⟨_,W,_,hv,C⟩;rcases kz W with ⟨u,ah,rfl⟩;rcases kz hv with ⟨v,hv',rfl⟩;exact ⟨u,ah,v,hv',(yb.mp hσ u v).mp C⟩};{rintro ⟨u,W,v,hv,C⟩;exact ⟨σ u,ki ⟨u,W,rfl⟩,σ v,ki ⟨v,hv,rfl⟩,(yb.mp hσ u v).mpr C⟩});simp only[D,hq,h7,h3 σ hσ i j]);let B:V->Fs V:=fun v=>G.nb v∩(uF fun j=>D (J v) j).biUnion P;have U:∀ u v:V,#(B u)=#(B v):=(by intro u v;obtain ⟨σ,hσ,rfl⟩:=yg g u v;have hP:B (σ u)=(B u).image σ:=(by ext w;simp only[B,pr,qb,pa,pk,pz,p5,pt];constructor;{rintro ⟨C,j,hj,ad⟩;refine ⟨σ⁻¹ w,⟨(yb.mp hσ u (σ⁻¹ w)).mp (by simpa using C),J (σ⁻¹ w),?_,E _⟩,σ.apply_symm_apply w⟩;have hQ:r σ hσ (J (σ⁻¹ w))=j:=(by rw[<- N σ hσ (σ⁻¹ w),zQ,σ.apply_symm_apply];exact A j w ad);rw[N σ hσ u,<- hQ] at hj;exact (O σ hσ _ _).mp hj};{rintro ⟨z,⟨C,j,hj,ae⟩,rfl⟩;refine ⟨(yb.mp hσ u z).mpr C,r σ hσ j,?_,t σ hσ j▸ki ⟨z,ae,rfl⟩⟩;rw[N σ hσ u];exact (O σ hσ _ _).mpr hj});rw[hP,qU _ σ.injective]);obtain ⟨v0,_⟩:=K ⟨0,by omega⟩;set Q:ℕ:=#(B v0);have I:∀ v:V,#(B v)=Q:=fun v=>U v v0;have hf:Q=0:=by
  by_contra hz;have h4:0< Q:=z5 hz;have hg:∀ i j:Fin q,D i j->xf G (P i) (P j)< Q*(s/q):=by
   intro i j hm;by_contra hR;push Not at hR;have h5:D j i:=⟨hm.1.symm,by rcases hm.2.1 with ⟨u,W,v,hv,C⟩;exact ⟨v,hv,u,W,C.symm⟩,fun h=>hm.2.2 h.symm⟩;have hM:=yp (P i) (P j) G.Adj (s/q) fun S hS T hT hcov=>by
    have hr:xf G (P i) (P j)<=Q*(#S+#T):=by
     have hA:xf G (P i) (P j)<=∑ u∈S,#(G.nb u∩P j)+∑ v∈T,#(G.nb v∩P i):=(by have hE:xf G (P i) (P j)=#((P i ×ˢ P j).filter fun p=>G.Adj p.1 p.2):=(by unfold xf;rw[card_filter,Finset.sum_product];refine jj rfl fun u _=>?_;have h6:G.nb u∩P j=(P j).filter fun v=>G.Adj u v:=(by ext v;simp[pr,qb,pk,pE]);rw[h6,card_filter]);have hs:(P i ×ˢ P j).filter (fun p=>G.Adj p.1 p.2)⊆((S ×ˢ P j).filter fun p=>G.Adj p.1 p.2)∪((P i ×ˢ T).filter fun p=>G.Adj p.1 p.2):=(by intro p hp;rcases kh hp with ⟨a4,C⟩;rcases mem_product.mp a4 with ⟨hk,hl⟩;rcases hcov p.1 hk p.2 hl C with h1|h2;{exact jW _ (jS ⟨jD ⟨h1,hl⟩,C⟩)};{exact jG _ (jS ⟨jD ⟨hk,h2⟩,C⟩)});have hB:#((S ×ˢ P j).filter fun p=>G.Adj p.1 p.2)=∑ u∈S,#(G.nb u∩P j):=(by rw[card_filter,Finset.sum_product];refine jj rfl fun u _=>?_;have h6:G.nb u∩P j=(P j).filter fun v=>G.Adj u v:=(by ext v;simp[pr,qb,pk,pE]);rw[h6,card_filter]);have hC:#((P i ×ˢ T).filter fun p=>G.Adj p.1 p.2)=∑ v∈T,#(G.nb v∩P i):=(by rw[card_filter,Finset.sum_product_right];refine jj rfl fun v _=>?_;have h6:G.nb v∩P i=(P i).filter fun u=>G.Adj u v:=(by ext u;simp[pr,qb,pk,pE,pF]);rw[h6,card_filter]);rw[hE];exact (k8 hs).trans ((kl _ _).trans (by rw[hB,hC])));have hc:∀ (a b:Fin q) (X:Fs V),X⊆P a->D a b->∑ u∈X,#(G.nb u∩P b)<=#X*Q:=fun a b X hX hth'=>by
      calc
       ∑ u∈X,#(G.nb u∩P b)<=∑ _u∈X,Q:=zR fun u W=>by
        rw[<- I u];refine k8 (qV fun w hw=>?_)
        exact jC ⟨b,jS ⟨pz b,A a u (hX W)▸hth'⟩,hw⟩
       _=#X*Q:=by rw[jk,pb]
     have a8:=hc i j S hS hm;have a9:=hc j i T hT h5;have ai:Q*(#S+#T)=#S*Q+#T*Q:=(by ring);omega
    exact Nat.le_of_mul_le_mul_left (hR.trans hr) h4
   exact hm.2.2 ⟨hm.1,hM⟩
  let i0:Fin q:=⟨0,by omega⟩;let H:=uF fun j:Fin q=>D i0 j;have hU:s*Q=∑ j∈H,xf G (P i0) (P j):=(by have h1:s*Q=∑ u∈P i0,#(B u):=(by rw[jj rfl (fun u _=>I u),jk,d i0,pb]);rw[h1];unfold xf;rw[jy];refine jj rfl fun u W=>?_;dsimp only[B];rw[A i0 u W,inter_biUnion,k9 (fun a _ b _ hab=>ke zI zI (f hab))]);have R:#H<=q-1:=(by have hs:H⊆univ.erase i0:=fun j hj=> kj ⟨(kh hj).2.1.symm,pz j⟩;exact (k8 hs).trans (by rw[jb (pz i0),qs,qk]));have hV:∑ j∈H,xf G (P i0) (P j)<=(q-1)*(Q*(s/q)):=by
   calc
    ∑ j∈H,xf G (P i0) (P j)<=∑ _j∈H,(Q*(s/q)):=zR fun j hj=>(hg i0 j (kh hj).2).le
    _=#H*(Q*(s/q)):=by rw[jk,pb]
    _<=(q-1)*(Q*(s/q)):=zs _ R
  have hW:1<=s/q:=Nat.div_pos n (by omega);have aa:=jQ s q;have ab:(q-1)*(s/q)+1<=s:=(by have a5:q*(s/q)=(q-1)*(s/q)+(s/q):=(by cases q with | zero=>omega | succ q'=>simp[Nat.succ_mul]);omega);have aj:(q-1)*(Q*(s/q))=((q-1)*(s/q))*Q:=(by ring);have hY:s*Q<=((q-1)*(s/q))*Q:=(by omega);have hZ:((q-1)*(s/q))*Q< s*Q:=Nat.mul_lt_mul_of_pos_right (by omega) h4;omega
 have ht:F.Connected:=by
  have:Nonempty (Fin q):=⟨⟨0,by omega⟩⟩;refine ⟨fun i j=>?_⟩;obtain ⟨u,W⟩:=K i;obtain ⟨v,hv⟩:=K j;obtain ⟨w⟩:=m u v;have hD:∀ {a b:V},G.Walk a b->F.Reachable (J a) (J b):=by
   intro a b p
   induction p with
   | nil=>exact Reachable.refl _
   | cons C rest ih=> rename_i x y z;by_cases a0:J x=J y;{exact a0▸ih};{have a1:F.Adj (J x) (J y):=(by by_contra hI;have hJ:D (J x) (J y):=⟨a0,⟨x,E x,y,E y,C⟩,hI⟩;have hK:y∈B x:=kg ⟨(qb G x y).mpr C,jC ⟨J y,jS ⟨pz _,hJ⟩,E y⟩⟩;have a2:0< #(B x):=k5 ⟨y,hK⟩;rw[I x,hf] at a2;omega);exact (Adj.reachable a1).trans ih}
  have:=hD w;rwa[A i u W,A j v hv] at this
 exact ⟨ht,hd⟩
lemma wU {q:ℕ}(g:2<=q)(F:Sg (Fin q))[Dr F.Adj](f:F.Connected): ∃ tour:List (Fin q × Fin q),0< tour.length/\(∀ e∈tour,F.Adj e.1 e.2)/\(∀ t (d:t< tour.length),(tour[(t+1) % tour.length]'(pg _ (by omega))).1=(tour[t]'d).2)/\(∀ i:Fin q,(tour.filter fun e=>decide (e.1=i)).length=F.degree i/\(tour.filter fun e=>decide (e.2=i)).length=F.degree i):=by
 let r:Fs (Fin q × Fin q):=uF fun e=>F.Adj e.1 e.2;have V:∃ a b:Fin q,F.Adj a b:=(by obtain ⟨w⟩:=f ⟨0,by omega⟩ ⟨1,by omega⟩;cases w with | cons hadj _=>exact ⟨_,_,hadj⟩);obtain ⟨a0,b0,O⟩:=V;have hs:∀ n:ℕ,∀ (tour:List (Fin q × Fin q)),tour.Nodup->0< tour.length->tour.tf⊆r->(∀ e∈tour.tf,(e.2,e.1)∈tour.tf)->(∀ t (d:t< tour.length),(tour[(t+1) % tour.length]'(pg _ (by omega))).1=(tour[t]'d).2)->#r-#tour.tf<=n->∃ T:List (Fin q × Fin q),T.Nodup/\0< T.length/\T.tf=r/\(∀ t (d:t< T.length),(T[(t+1) % T.length]'(pg _ (by omega))).1=(T[t]'d).2):=by
  intro n
  induction n with
  | zero=> intro tour hr U L _ B hE;have hu:#tour.tf=#r:=le_antisymm (k8 L) (by omega);exact ⟨tour,hr,U,eq_of_subset_of_card_le L hu.ge,B⟩
  | succ n ih=>
   intro tour hr U L Q B hE;by_cases h6:tour.tf=r;{exact ⟨tour,hr,U,h6,B⟩}
   {
    have hv:tour.tf ⊂ r:=Finset.ssubset_iff_subset_ne.mpr ⟨L,h6⟩;obtain ⟨D,hn,ho⟩:=exists_of_ssubset hv;let VS:Fs (Fin q):=tour.tf.image Prod.fst;have hh:VS.Nonempty:=(by have h1:tour.tf.Nonempty:=(by cases tour with | nil=>simp at U | cons x _=>exact ⟨x,by simp⟩);exact h1.image Prod.fst);have I:∃ u v:Fin q,u∈VS/\(u,v)∈r/\(u,v)∉tour.tf:=by
     by_cases R:D.1∈VS;{exact ⟨D.1,D.2,R,hn,ho⟩}
     {
      obtain ⟨w0,hW⟩:=hh;obtain ⟨w⟩:=f w0 D.1;have hz:∀ {x y:Fin q},F.Walk x y->x∈VS->y∉VS->∃ u v:Fin q,u∈VS/\(u,v)∈r/\(u,v)∉tour.tf:=by
       intro x y p hx hy
       induction p with
       | nil=>exact (hy hx).elim
       | cons hadj rest ihw=> rename_i a b c;by_cases M:b∈VS;{exact ihw M hy};{refine ⟨a,b,hx,jS ⟨pz _,hadj⟩,fun hP=>M ?_⟩;exact ki ⟨(b,a),Q (a,b) hP,rfl⟩}
      exact hz w hW R
     }
    obtain ⟨u,v,hN,K,A⟩:=I;have J:=(kh K).2;have E:(v,u)∉tour.tf:=fun h=>A (Q (v,u) h);have S:(u,v)≠(v,u):=fun h=>F.loopless.irrefl u ((kT h).1▸J);obtain ⟨a4,h9,hd⟩:=kz hN;obtain ⟨k,P,hC⟩:=List.mem_iff_getElem.mp (qd h9);have G:(tour[k]'P).1=u:=(by rw[hC];exact hd);let h7:=tour.take k;let W:=tour.drop k;let l:=h7++[(u,v),(v,u)]++W;have m:h7.length=k:=List.length_take_of_le P.le;have X:W.length=tour.length-k:=List.length_drop;have hU:l.length=tour.length+2:=(by simp only[l,z7,m,X,js,j7];omega);have z:h7++W=tour:=List.take_append_drop k tour;have hG:l.Nodup:=by
     have C:(h7++W).Nodup:=z.symm▸hr;rw[zY] at C;dsimp only[l];rw[zY,zY]
     refine ⟨⟨C.1,by simp[S],fun a R b M heq=>by
      subst heq;have hH:a∈tour.tf:=qc (z▸zu _ R);simp only[kc,jv,p7] at M
      rcases M with rfl|rfl <;> [exact A hH;exact E hH]⟩,
      C.2.1,fun a R b M heq=>by
       subst heq;rcases z9 R with hX|hO;{exact C.2.2 a hX a M rfl}
       {have hI:a∈tour.tf:=qc (z▸zg _ M);simp only[kc,jv,p7] at hO;rcases hO with rfl|rfl <;> [exact A hI;exact E hI]}⟩
    have N:l.tf=insert (u,v) (insert (v,u) tour.tf):=(by ext e;simp only[l,qe,pl];have h1:e∈h7++W<->e∈tour:=(by rw[z]);simp only[j9,kc,jv,p7] at h1 ⊢;tauto);have hA:l.tf⊆r:=(by rw[N];refine insert_subset K (insert_subset (jS ⟨pz _,J.symm⟩) L));have hi:∀ e∈l.tf,(e.2,e.1)∈l.tf:=(by intro e he;rw[N] at he ⊢;simp only[pl] at he ⊢;rcases he with rfl|rfl|h;{exact pL (pK rfl)};{exact pK rfl};{exact pL (pL (Q e h))});have o:∀ t (d:t< l.length),(∀ (_:t< k),(l[t]'d)=tour[t]'(by omega))/\(t=k->(l[t]'d)=(u,v))/\(t=k+1->(l[t]'d)=(v,u))/\(∀ (_:k+2 ≤ t),(l[t]'d)=tour[t-2]'(by omega)):=(by intro t d;refine ⟨fun h1=>?_,fun h2=>?_,fun h3=>?_,fun h4=>?_⟩;{dsimp only[l];rw[qL (by simp[m];omega),qL (by omega)];exact jg};{subst h2;dsimp only[l];rw[qL (by simp[m]),qE (by omega)];simp[m]};{subst h3;dsimp only[l];rw[qL (by simp[m]),qE (by omega)];simp[m]};{dsimp only[l];rw[qE (by simp[m];omega)];simp only[W,List.getElem_drop,z7,m,js,j7];congr 1;omega});have hB:∀ t (d:t< l.length),(l[(t+1) % l.length]'(pg _ (by omega))).1=(l[t]'d).2:=(by intro t d;by_cases h1:t+1< k;{have s:(t+1) % l.length=t+1:=jp (by omega);have Y:l[(t+1) % l.length]'(pg _ (by omega))=tour[t+1]'(by omega):=(by simp only[s];exact (o (t+1) (by omega)).1 h1);rw[Y,(o t d).1 (by omega)];have hc:=B t (by omega);have hm:(t+1) % tour.length=t+1:=jp (by omega);simpa only[hm] using hc};{by_cases h2:t+1=k;{have s:(t+1) % l.length=k:=(by rw[h2];exact jp (by omega));have Y:l[(t+1) % l.length]'(pg _ (by omega))=(u,v):=(by simp only[s];exact (o k (by omega)).2.1 rfl);rw[Y,(o t d).1 (by omega)];have hc:=B t (by omega);have hm:(t+1) % tour.length=k:=(by rw[h2];exact jp (by omega));simp only[hm] at hc;rw[G] at hc;exact hc};{by_cases h3:t=k;{have s:(t+1) % l.length=k+1:=(by rw[h3];exact jp (by omega));have Y:l[(t+1) % l.length]'(pg _ (by omega))=(v,u):=(by simp only[s];exact (o (k+1) (by omega)).2.2.1 rfl);rw[Y,(o t d).2.1 h3]};{by_cases h4:t=k+1;{have s:(t+1) % l.length=k+2:=(by rw[h4];exact jp (by omega));have Y:l[(t+1) % l.length]'(pg _ (by omega))=tour[k]'P:=(by simp only[s];simpa using (o (k+2) (by omega)).2.2.2 (le_refl _));rw[Y,(o t d).2.2.1 h4,G]};{by_cases h5:t+1< l.length;{have s:(t+1) % l.length=t+1:=jp h5;have Y:l[(t+1) % l.length]'(pg _ (by omega))=tour[t-1]'(by omega):=(by simp only[s];have:=(o (t+1) h5).2.2.2 (by omega);simpa[show t+1-2=t-1 by omega] using this);rw[Y,(o t d).2.2.2 (by omega)];have hc:=B (t-2) (by omega);have hm:(t-2+1) % tour.length=t-1:=(by rw[show t-2+1=t-1 by omega];exact jp (by omega));simpa only[hm] using hc};{have hk:t+1=l.length:=(by omega);have s:(t+1) % l.length=0:=(by rw[hk,Nat.mod_self]);by_cases hJ:k=0;{have Y:l[(t+1) % l.length]'(pg _ (by omega))=(u,v):=(by simp only[s];exact (o 0 (by omega)).2.1 hJ.symm);rw[Y,(o t d).2.2.2 (by omega)];have hc:=B (tour.length-1) (by omega);have hm:(tour.length-1+1) % tour.length=0:=(by rw[show tour.length-1+1=tour.length by omega,Nat.mod_self]);simp only[hm] at hc;have hK:(tour[0]'(by omega)).1=u:=(by have:=G;subst hJ;exact this);have hZ:t-2=tour.length-1:=(by omega);rw[show (tour[t-2]'(by omega))=tour[tour.length-1]'(by omega) by congr 1];rw[<- hc,hK]};{have Y:l[(t+1) % l.length]'(pg _ (by omega))=tour[0]'(by omega):=(by simp only[s];exact (o 0 (by omega)).1 (by omega));rw[Y,(o t d).2.2.2 (by omega)];have hc:=B (tour.length-1) (by omega);have hm:(tour.length-1+1) % tour.length=0:=(by rw[show tour.length-1+1=tour.length by omega,Nat.mod_self]);simp only[hm] at hc;rw[show (tour[t-2]'(by omega))=tour[tour.length-1]'(by omega) by congr 1;omega];exact hc}}}}}});have hS:#l.tf=#tour.tf+2:=(by rw[N,zi (by simp[S,A]),zi E]);exact ih l hG (by omega) hA hi hB (by omega)
   }
 have hL:(a0,b0)≠(b0,a0):=fun h=>F.loopless.irrefl a0 ((kT h).1▸O);obtain ⟨T,hD,hp,hf,hq⟩:=hs #r [(a0,b0),(b0,a0)] (by simp[hL]) (by simp)
  (by
    intro e he;simp only[qg,qh,jH,pl,km] at he
    rcases he with rfl|rfl <;> exact jS ⟨pz _,by first|exact O|exact O.symm⟩)
  (by
    intro e he;simp only[qg,qh,jH,pl,km] at he ⊢
    rcases he with rfl|rfl <;> simp)
  (by
    intro t d;simp only[js,j7] at d ⊢
    interval_cases t <;> rfl)
  (pp _ _)
 refine ⟨T,hp,fun e he=>(kh (show e∈r from hf▸qc he)).2,hq,fun i=>?_⟩;have H:∀ p:Fin q × Fin q->Bool,(T.filter p).length=#(r.filter fun e=>p e=true):=(by intro p;rw[<- qj (hD.filter p)];congr 1;ext e;simp only[qe,jA,pk];rw[<- hf,qe]);constructor;{rw[H];have h8:r.filter (fun e=>decide (e.1=i)=true)=(F.nb i).image (fun j=>(i,j)):=(by ext ⟨a,b⟩;simp only[r,pk,pz,p5,ji,pt,qb,Prod.mk.injEq];exact ⟨fun ⟨hab,R⟩=>⟨b,R▸hab,R.symm,rfl⟩,fun ⟨j,hij,R,M⟩=>⟨R▸M▸hij,R.symm⟩⟩);rw[h8,qU _ (fun _ _ h=>(kT h).2),qa]};{rw[H];have h8:r.filter (fun e=>decide (e.2=i)=true)=(F.nb i).image (fun j=>(j,i)):=(by ext ⟨a,b⟩;simp only[r,pk,pz,p5,ji,pt,qb,Prod.mk.injEq];exact ⟨fun ⟨hab,M⟩=>⟨a,(M▸hab).symm,rfl,M.symm⟩,fun ⟨j,hij,R,M⟩=>⟨R▸M▸hij.symm,M.symm⟩⟩);rw[h8,qU _ (fun _ _ h=>(kT h).1),qa]}
lemma wV {G:Sg V}[Dr G.Adj]{r q:ℕ}(W:Fin r->Fs V)(u:Pairwise fun i j=>Disjoint (W i) (W j))(o:uB W=univ)(P:Fin q->Fs V)(g:Fin q->Fin r)(z:∀ a,P a⊆W (g a))(U:Fin r->Fs V)(d:List (Fin q × Fin q))(l:0< d.length)(A:∀ t (m:t< d.length),(d[(t+1) % d.length]'(pg _ l)).1=(d[t]'m).2)(p:∀ t (m:t< d.length),∃ M:Fs (V × V),yo (P (d[t]'m).1) (P (d[t]'m).2) G.Adj M/\#(U (g (d[t]'m).1))+#(U (g (d[t]'m).2))+4*d.length+1<=#M)(w:∀ i:Fin r,∃ t:Fin d.length,g (d[t.1]'t.2).2=i)(s:∀ (i:Fin r) (n:Fs (Fin d.length)) (B:n=uF fun t:Fin d.length=>g (d[t.1]'t.2).2=i) (a b:Fin d.length->V),(∀ t:Fin d.length,b t∈P (d[t.1]'t.2).1/\b t∉U (g (d[t.1]'t.2).1)/\a t∈P (d[t.1]'t.2).2/\a t∉U (g (d[t.1]'t.2).2))->zF a->zF b->(∀ t1 t2,a t1≠b t2)->∃ Paths:n->List V,(∀ t:n,x4 G (Paths t)/\(Paths t).head?=some (a t.1)/\(Paths t).getLast?=some (b ⟨(t.1.1+1) % d.length,pg _ l⟩))/\Pairwise (fun t1 t2:n=>Disjoint (Paths t1).tf (Paths t2).tf)/\(uB fun t:n=>(Paths t).tf)=W i): HasHamiltonianPath G:=by
 set L:=d.length;have hG:∀ k (_hk:k ≤ L),∃ (b a:Fin k->V),(∀ t:Fin k,b t∈P (d[t.1]'(jX t.2 _hk)).1/\b t∉U (g (d[t.1]'(jX t.2 _hk)).1)/\a t∈P (d[t.1]'(jX t.2 _hk)).2/\a t∉U (g (d[t.1]'(jX t.2 _hk)).2)/\G.Adj (b t) (a t))/\zF b/\zF a/\(∀ t1 t2,a t1≠b t2):=by
  intro k hk
  induction k with
  | zero=>exact ⟨Fin.elim0,Fin.elim0,fun t=>t.elim0,fun t=>t.elim0,fun t=>t.elim0,fun t=>t.elim0⟩
  | succ k ih=>
   obtain ⟨bk,ak,hL,h4,h5,h6⟩:=ih (by omega);obtain ⟨M,⟨hb,ho,hp⟩,hMsz⟩:=p k (by omega);let F:Fs V:=univ.image bk∪univ.image ak
   have hN:#F<=2*k:=(kl _ _).trans (by
    have h1:#(univ.image bk)<=k:=card_image_le.trans (by simp);have h2:#(univ.image ak)<=k:=card_image_le.trans (by simp)
    omega)
   let U1:=U (g (d[k]'(by omega)).1);let U2:=U (g (d[k]'(by omega)).2);let hr:=M.filter fun e=>e.1∈U1∪F\/e.2∈U2∪F;have hm:#hr<=#U1+#U2+4*k:=by
    let B1:=M.filter fun e=>e.1∈U1;let B2:=M.filter fun e=>e.2∈U2;let B3:=M.filter fun e=>e.1∈F;let B4:=M.filter fun e=>e.2∈F;have hO:hr⊆B1∪B2∪(B3∪B4):=(by intro e he;rcases kh he with ⟨h3,h1|h2⟩;{rcases k3 h1 with hU|hM;{exact jW _ (jW _ (jS ⟨h3,hU⟩))};{exact jG _ (jW _ (jS ⟨h3,hM⟩))}};{rcases k3 h2 with hU|hM;{exact jW _ (jG _ (jS ⟨h3,hU⟩))};{exact jG _ (jG _ (jS ⟨h3,hM⟩))}});have O:∀ (f:V × V->V) (hf:Set.InjOn f M) (S:Fs V),#(M.filter fun e=>f e∈S)<=#S:=fun f hf S=>by
     rw[<- card_image_of_injOn (hf.mono fun _ hx=>(kh hx).1)];exact k8 fun v hv=>by rcases kz hv with ⟨e,he,rfl⟩;exact (kh he).2
    have a8:#B1<=#U1:=O Prod.fst ho U1;have hc2:#B2<=#U2:=O Prod.snd hp U2;have a9:#B3<=#F:=O Prod.fst ho F;have hc4:#B4<=#F:=O Prod.snd hp F;have aa:=(k8 hO).trans ((kl _ _).trans (jP (kl _ _) (kl _ _)));omega
   have hg:(M\hr).Nonempty:=(by rw[<- py,zw (kn _ _)];have hR:=hm;dsimp only[U1,U2,hr,L] at hR hk ⊢;omega);obtain ⟨⟨ub,ua⟩,hgood⟩:=hg;have h3:=(kx hgood).1;have K:¬ (ub∈U1∪F\/ua∈U2∪F):=fun h=>(kx hgood).2 (jS ⟨h3,h⟩);push Not at K;have hh:ub∉U1:=fun h=>K.1 (jW _ h);have I:ub∉F:=fun h=>K.1 (jG _ h);have hi:ua∉U2:=fun h=>K.2 (jW _ h);have J:ua∉F:=fun h=>K.2 (jG _ h);have hd:=(hb (ub,ua) h3).2.2;have hs:ua≠ub:=(G.ne_of_adj hd).symm;let hu:Fin (k+1)->V:=fun t=>if m:t.1< k then bk ⟨t.1,m⟩ else ub;let hw:Fin (k+1)->V:=fun t=>if m:t.1< k then ak ⟨t.1,m⟩ else ua;refine ⟨hu,hw,?_,?_,?_,?_⟩;{intro t;dsimp only[hu,hw];split_ifs with m;{exact hL ⟨t.1,m⟩};{have hS:t.1=k:=(by omega);simp only[hS];exact ⟨(hb _ h3).1,hh,(hb _ h3).2.1,hi,hd⟩}};{intro t1 t2 E;dsimp only[hu] at E;split_ifs at E with h1 h2 h2;{have:=p4 Fin.val (h4 E);exact pG this};{exact (I (jW _ (ki ⟨⟨t1.1,h1⟩,pz _,E⟩))).elim};{exact (I (jW _ (ki ⟨⟨t2.1,h2⟩,pz _,E.symm⟩))).elim};{exact pG (by omega)}};{intro t1 t2 E;dsimp only[hw] at E;split_ifs at E with h1 h2 h2;{have:=p4 Fin.val (h5 E);exact pG this};{exact (J (jG _ (ki ⟨⟨t1.1,h1⟩,pz _,E⟩))).elim};{exact (J (jG _ (ki ⟨⟨t2.1,h2⟩,pz _,E.symm⟩))).elim};{exact pG (by omega)}};{intro t1 t2 E;dsimp only[hw,hu] at E;split_ifs at E with h1 h2 h2;{exact h6 ⟨t1.1,h1⟩ ⟨t2.1,h2⟩ E};{exact I (jG _ (ki ⟨⟨t1.1,h1⟩,pz _,E⟩))};{exact J (jW _ (ki ⟨⟨t2.1,h2⟩,pz _,E.symm⟩))};{exact hs E}}
 obtain ⟨b,a,H,h4,h5,h6⟩:=hG L pP;have T:∀ i:Fin r,∃ Paths:(uF fun t:Fin L=>g (d[t.1]'t.2).2=i)->List V,(∀ t,x4 G (Paths t)/\(Paths t).head?=some (a t.1)/\(Paths t).getLast?=some (b ⟨(t.1.1+1) % L,pg _ l⟩))/\Pairwise (fun t1 t2=>Disjoint (Paths t1).tf (Paths t2).tf)/\(uB fun t=>(Paths t).tf)=W i:=fun i=> s i _ rfl a b (fun t=>⟨(H t).1,(H t).2.1,(H t).2.2.1,(H t).2.2.2.1⟩) h5 h4 h6;let C:Fin L->List V:=fun t=>
  let i:=g (d[t.1]'t.2).2
  (T i).choose ⟨t,jS ⟨pz t,rfl⟩⟩
 have D:∀ t:Fin L,x4 G (C t)/\(C t).head?=some (a t)/\(C t).getLast?=some (b ⟨(t.1+1) % L,pg _ l⟩):=fun t=> (T (g (d[t.1]'t.2).2)).choose_spec.1 ⟨t,jS ⟨pz t,rfl⟩⟩;have h0:∀ (t:Fin L) (i:Fin r) (m:t∈uF fun t:Fin L=>g (d[t.1]'t.2).2=i),C t=(T i).choose ⟨t,m⟩:=fun t i m=>by
  have hH:g (d[t.1]'t.2).2=i:=(kh m).2;dsimp only[C];subst hH;rfl
 have N:∀ t:Fin L,(C t).tf⊆W (g (d[t.1]'t.2).2):=fun t v hv=>by
  let i:=g (d[t.1]'t.2).2;rw[<- (T i).choose_spec.2.2];exact jC ⟨⟨t,jS ⟨pz t,rfl⟩⟩,pz _,hv⟩
 have hj:Pairwise fun t1 t2:Fin L=>Disjoint (C t1).tf (C t2).tf:=(by intro t1 t2 hY;by_cases hc:g (d[t1.1]'t1.2).2=g (d[t2.1]'t2.2).2;{let i:=g (d[t1.1]'t1.2).2;have hI:=(T i).choose_spec.2.1;rw[h0 t1 i (jS ⟨pz t1,rfl⟩),h0 t2 i (jS ⟨pz t2,hc.symm⟩)];exact hI (fun h=>hY (p4 pe h))};{exact ke (N t1) (N t2) (u hc)});have h8:(uB fun t:Fin L=>(C t).tf)=univ:=(by rw[<- o];ext v;simp only[pa,pz,p5];constructor;{rintro ⟨t,hB⟩;exact ⟨g (d[t.1]'t.2).2,N t hB⟩};{rintro ⟨i,hQ⟩;rw[<- (T i).choose_spec.2.2] at hQ;rcases jT hQ with ⟨⟨t,m⟩,_,hB⟩;have hH:g (d[t.1]'t.2).2=i:=(kh m).2;refine ⟨t,?_⟩;have E:C t=(T i).choose ⟨t,m⟩:=(by dsimp only[C];subst hH;rfl);rwa[E]});have hn:∀ k,1<=k->k<=L->∃ h7:List V,x4 G h7/\h7≠[]/\h7.getLast?=some (b ⟨k % L,pg _ l⟩)/\h7.tf=(uF fun t:Fin L=>t.1< k).biUnion fun t=>(C t).tf:=by
  intro k ac ad
  induction k with
  | zero=>omega
  | succ k ih=>
   by_cases hT:k=0
   {
    subst hT;let t0:Fin L:=⟨0,l⟩
    refine ⟨C t0,(D t0).1,by intro h;have:=(D t0).2.1;rw[h] at this;simp at this,
     by simpa[t0] using (D t0).2.2,?_⟩
    ext v;simp only[pa,pk,pz,p5];exact ⟨fun h=>⟨t0,by dsimp only[t0];omega,h⟩,fun ⟨t,m,hv⟩=>(pG (by dsimp only[t0];omega): t=t0)▸hv⟩
   }
   {
    obtain ⟨h7,R,X,Y,Q⟩:=ih (by omega) (by omega);let tk:Fin L:=⟨k,by omega⟩;have hJ:Disjoint h7.tf (C tk).tf:=(by rw[Q,zo];intro v hZ a0;rcases jT hZ with ⟨t,m,hB⟩;have hP:t.1< k:=(kh m).2;exact qP (hj (by intro h;have:=p4 Fin.val h;dsimp only[tk] at this;omega)) hB a0);have hK:(⟨k % L,pg _ l⟩:Fin L)=tk:=pG (jp (by omega));rw[hK] at Y;have hA:C tk≠[]:=(by intro h;have:=(D tk).2.1;rw[h] at this;simp at this);have hd:G.Adj (b tk) (a tk):=(H tk).2.2.2.2
    refine ⟨h7++C tk,⟨List.nodup_append.mpr ⟨R.1,(D tk).1.1,fun x hx y hy E=> qP hJ (qc hx) (qc (E▸hy))⟩,x6 R.2 (D tk).1.2 Y (D tk).2.1 hd⟩,
     by simp[X],
     by rw[qz _ hA];exact (D tk).2.2,
     ?_⟩
    rw[qf,Q];ext v;simp only[ps,pa,pk,pz,p5];constructor;{rintro (⟨t,m,hv⟩|hv);{exact ⟨t,by omega,hv⟩};{exact ⟨tk,by dsimp only[tk];omega,hv⟩}};{rintro ⟨t,m,hv⟩;by_cases hP:t.1< k;{exact pK ⟨t,hP,hv⟩};{exact pL ((pG (by dsimp only[tk];omega): t=tk)▸hv)}}
   }
 obtain ⟨h7,R,X,_,Q⟩:=hn L l pP;have ha:h7.tf=univ:=(by rw[Q,<- h8];congr 1;ext t;simp[t.2]);exact wR R X ha
lemma wW {G:Sg V}[Dr G.Adj]{g:Fs V}{d:pn V}(e:d∈ya G){L:List (g:Set V)}(f:x4 (G.induce (g:Set V)) L): x4 G (L.map fun x=>d x.1):=by
 refine ⟨f.1.map (fun x y h=>kS (d.injective h)),?_⟩;have i:=f.2;clear f
 induction L with
 | nil=>trivial
 | cons a rest ih=> cases rest with | nil=>trivial | cons b tl=> exact ⟨(yb.mp e a.1 b.1).mpr i.1,ih i.2⟩
lemma wX {f:Type*}{g h:Sg f}(d:g<=h){L:List f}(e:x4 g L): x4 h L:=by
 refine ⟨e.1,?_⟩;have i:=e.2;clear e
 induction L with
 | nil=>trivial
 | cons a rest ih=> cases rest with | nil=>trivial | cons b tl=>exact ⟨d i.1,ih i.2⟩
lemma wY {a:Type*}[De a](L:List (a × a))(p:a): #(uF fun t:Fin L.length=>(L[t.1]'t.2).2=p)=(L.filter fun e=>decide (e.2=p)).length:=by
 induction L with
 | nil=>simp
 | cons e tl ih=> rw[List.filter_cons];have b:#(uF fun t:Fin (e::tl).length=>((e::tl)[t.1]'t.2).2=p)=(if e.2=p then 1 else 0)+#(uF fun t:Fin tl.length=>(tl[t.1]'t.2).2=p):=(by let f:Fin tl.length->Fin (e::tl).length:=fun t=>⟨t.1+1,Nat.succ_lt_succ t.2⟩;have d:zF f:=fun _ _ h=>pG (by have:=p4 Fin.val h;dsimp only[f] at this;omega);have g:(uF fun t:Fin (e::tl).length=>((e::tl)[t.1]'t.2).2=p).erase ⟨0,by simp⟩=(uF fun t:Fin tl.length=>(tl[t.1]'t.2).2=p).image f:=(by ext t;simp only[pu,pk,pz,p5,pt];constructor;{rintro ⟨o,w⟩;have q:0< t.1:=z5 fun v=>o (pG v);have r:t.1< tl.length+1:=t.2;refine ⟨⟨t.1-1,by omega⟩,?_,pG (by dsimp only[f];omega)⟩;have j:(e::tl)[t.1]'t.2=tl[t.1-1]'(by omega):=(by rcases t with ⟨n,x⟩;cases n with|zero=>omega|succ k=>rfl);rwa[<- j]};{rintro ⟨s,u,rfl⟩;exact ⟨fun h=>by have:=p4 Fin.val h;dsimp only[f] at this;omega,by simpa[f] using u⟩});by_cases i:e.2=p;{rw[if_pos i];have m:(⟨0,by simp⟩:Fin (e::tl).length)∈uF fun t:Fin (e::tl).length=>((e::tl)[t.1]'t.2).2=p:=jS ⟨pz _,by simpa using i⟩;rw[<- zG m,g,qU _ d];omega};{rw[if_neg i,zero_add];have l:(⟨0,by simp⟩:Fin (e::tl).length)∉uF fun t:Fin (e::tl).length=>((e::tl)[t.1]'t.2).2=p:=(by simp[i]);rw[<- zK l,g,qU _ d]});rw[b,ih];by_cases i:e.2=p <;> simp[i,pC]
lemma wZ {q:ℕ}(F:Sg (Fin q))[Dr F.Adj](a:List (Fin q × Fin q))(b:∀ p,(a.filter fun e=>decide (e.1=p)).length=F.degree p): a.length<=q*q:=by
 have d:a.length=∑ p:Fin q,(a.filter fun e=>decide (e.1=p)).length:=by
  clear b
  induction a with
  | nil=>simp
  | cons e tl ih=>
   rw[js,ih];have f:∑ p:Fin q,((e::tl).filter fun x=>decide (x.1=p)).length=∑ p:Fin q,((if e.1=p then 1 else 0)+(tl.filter fun x=>decide (x.1=p)).length):=jj rfl fun p _=>by by_cases h:e.1=p <;> simp[h,pC]
   rw[f,qY,Finset.sum_ite_eq,if_pos (pz e.1)];omega
 rw[d,jj rfl (fun p _=>b p)]
 calc
  ∑ p:Fin q,F.degree p<=∑ g:Fin q,q:=zR fun p _=>(F.degree_lt_card_verts p).le.trans (by simp)
  _=q*q:=by rw[jk,qs,qk,pb]
lemma va {q:ℕ}(b:2<=q)(F:Sg (Fin q))[Dr F.Adj](a:F.Connected)(i:Fin q): 0< F.degree i:=by
 obtain ⟨w⟩:=a i ⟨(i.1+1) % q,pg _ (by omega)⟩;generalize hj:(⟨(i.1+1) % q,pg _ (by omega)⟩:Fin q)=j at w;have d:i≠j:=fun h=>by
  have e:=p4 Fin.val (h.trans hj.symm);change i.1=(i.1+1) % q at e;have f:i.1< q:=i.2;by_cases g:i.1+1< q;{rw[jp g] at e;omega};{rw[show i.1+1=q by omega,Nat.mod_self] at e;omega}
 cases w with | nil=>exact (d rfl).elim | cons hadj _=>exact (qa F) i▸k5 ⟨_,(qb F _ _).mpr hadj⟩
lemma vb {L a b:ℕ}(d:a< L)(e:b< L)(h:(a+1) % L=(b+1) % L): a=b:=by
 by_cases f:a+1< L <;> by_cases g:b+1< L;{rw[jp f,jp g] at h;omega};{rw[jp f,show b+1=L by omega,Nat.mod_self] at h;omega};{rw[show a+1=L by omega,Nat.mod_self,jp g] at h;omega};{omega}
lemma vc {G:Sg V}[Dr G.Adj]{a:Fs V}(e:a=univ)(P:Fin 1->List (a:Set V)){g:(a:Set V)}(f:x4 (G.induce (a:Set V)) (P ⟨0,by omega⟩))(d:(P ⟨0,by omega⟩).head?=some g)(b:(uB fun i=>(P i).tf)=univ): HasHamiltonianPath G:=by
 let m:=P ⟨0,by omega⟩;have k:x4 G (m.map fun x=>(1:pn V) x.1):=wW (yc G) f;refine wR k
  (by
   intro h;have n:m≠[]:=(by intro he;dsimp only[m] at he;rw[he] at d;simp at d)
   exact n (List.map_eq_nil_iff.mp h)) ?_
 ext v;simp only[qe,kw,Equiv.Perm.coe_one,id_eq,pz,p8];have j:v∈a:=e.symm▸pz v;have l:(⟨v,j⟩:(a:Set V))∈m.tf:=(by have:=b.symm▸pz (⟨v,j⟩:(a:Set V));rcases jT this with ⟨i,_,p⟩;have o:i=⟨0,by omega⟩:=pG (by omega);change (⟨v,j⟩:(a:Set V))∈(P ⟨0,by omega⟩).tf;exact o▸p);exact ⟨⟨v,j⟩,qd l,rfl⟩
lemma vd {G:Sg V}[Dr G.Adj]{p q:Fs V}{i:pn V}(r:i∈ya G)(j:p.image i=q)(f:∀ v∈q,i⁻¹ v∈p){L l:ℕ}(e:0< L){k:Fs (Fin L)}(d:Fin l ≃ {t // t∈k}){a b:Fin L->V}{y z:Fin l->(p:Set V)}(u:∀ s,(y s).1=i⁻¹ (a (d s).1))(w:∀ s,(z s).1=i⁻¹ (b ⟨((d s).1.1+1) % L,pg _ e⟩))(o:Fin l->List (p:Set V))(m:∀ s,x4 (G.induce (p:Set V)) (o s)/\(o s).head?=some (y s)/\(o s).getLast?=some (z s))(n:Pairwise fun s1 s2=>Disjoint (o s1).tf (o s2).tf)(g:(uB fun s=>(o s).tf)=univ): ∃ Paths:k->List V,(∀ t:k,x4 G (Paths t)/\(Paths t).head?=some (a t.1)/\(Paths t).getLast?=some (b ⟨(t.1.1+1) % L,pg _ e⟩))/\Pairwise (fun A B:k=>Disjoint (Paths A).tf (Paths B).tf)/\(uB fun t:k=>(Paths t).tf)=q:=by
 refine ⟨fun t=>(o (d.symm t)).map fun x=>i x.1,?_,?_,?_⟩;{intro t;have C:=m (d.symm t);refine ⟨wW r C.1,?_,?_⟩;{rw[List.head?_map,C.2.1];simp only[Option.map_some,u,d.apply_symm_apply,zQ,i.apply_symm_apply]};{rw[List.getLast?_map,C.2.2];simp only[Option.map_some,w,d.apply_symm_apply,zQ,i.apply_symm_apply]}};{intro A B F;rw[zo];intro v H I;rcases List.mem_map.mp (qd H) with ⟨O,J,rfl⟩;rcases List.mem_map.mp (qd I) with ⟨P,K,M⟩;have E:O=P:=kS (i.injective M.symm);exact qP (n (fun h=>F (d.symm.injective h))) (qc J) (qc (E▸K))};{ext v;simp only[pa,pz,p5,qe,kw];constructor;{rintro ⟨_,x,_,rfl⟩;exact j▸ki ⟨x.1,x.2,rfl⟩};{intro N;let x:(p:Set V):=⟨i⁻¹ v,f v N⟩;have D:=g.symm▸pz x;rcases jT D with ⟨s,_,Q⟩;exact ⟨d s,x,qd (by rwa[d.symm_apply_apply]),i.apply_symm_apply v⟩}}
lemma ve {V:Type*}[Ft V][De V]{r q L l:ℕ}(h:0< L){C:Fs V}{W:Fin r->Fs V}{P:Fin q->Fs V}{f:Fin q->Fin r}(m:∀ p,P p⊆W (f p)){D:Fs (C:Set V)}{n:Fin r->pn V}(k:∀ i,∀ v∈W i,(n i)⁻¹ v∈C){e:List (Fin q × Fin q)}(d:e.length=L)(j:∀ t (E:t< e.length),(e[(t+1) % e.length]'(pg _ (d.symm▸h))).1=(e[t]'E).2){i:Fin r}{u:Fs (Fin L)}(o:u=uF fun t:Fin L=>f (e[t.1]'(d.symm▸t.2)).2=i)(g:Fin l ≃ {t // t∈u}){a b:Fin L->V}(w:∀ t:Fin L,b t∈P (e[t.1]'(d.symm▸t.2)).1/\b t∉((D.image pe).image (n (f (e[t.1]'(d.symm▸t.2)).1)))/\a t∈P (e[t.1]'(d.symm▸t.2)).2/\a t∉((D.image pe).image (n (f (e[t.1]'(d.symm▸t.2)).2))))(x:zF a)(y:zF b)(z:∀ t1 t2,a t1≠b t2): ∃ (A B:Fin l->(C:Set V)),(∀ s,(A s).1=(n i)⁻¹ (a (g s).1))/\(∀ s,(B s).1=(n i)⁻¹ (b ⟨((g s).1.1+1) % L,pg _ h⟩))/\zF A/\zF B/\(∀ s1 s2,A s1≠B s2)/\(∀ s,A s∉D/\B s∉D):=by
 have G:∀ t:{t // t∈u},a t.1∈W i:=fun t=>by
  have F:f (e[t.1.1]'(d.symm▸t.1.2)).2=i:=(kh ((Finset.ext_iff.mp o t.1).mp t.2)).2;exact F▸m _ (w t.1).2.2.1
 have H:∀ t:{t // t∈u},b ⟨(t.1.1+1) % L,pg _ h⟩∈W i:=fun t=>by
  let I:Fin L:=⟨(t.1.1+1) % L,pg _ h⟩;have J:(e[I.1]'(d.symm▸I.2)).1=(e[t.1.1]'(d.symm▸t.1.2)).2:=(by have K:=j t.1.1 (d.symm▸t.1.2);subst d;exact K);have F:f (e[I.1]'(d.symm▸I.2)).1=i:=(by rw[J];exact (kh ((Finset.ext_iff.mp o t.1).mp t.2)).2);exact F▸m _ (w I).1
 let A:Fin l->(C:Set V):=fun s=>⟨(n i)⁻¹ (a (g s).1),k i _ (G (g s))⟩;let B:Fin l->(C:Set V):=fun s=> ⟨(n i)⁻¹ (b ⟨((g s).1.1+1) % L,pg _ h⟩),k i _ (H (g s))⟩;refine ⟨A,B,fun _=>rfl,fun _=>rfl,fun _ _ heq=>g.injective (kS (x ((n i)⁻¹.injective (p4 pe heq)))),fun s1 s2 heq=>g.injective (kS (pG (vb (g s1).1.2 (g s2).1.2 (p4 Fin.val (y ((n i)⁻¹.injective (p4 pe heq))))))),fun _ _ heq=>z _ _ ((n i)⁻¹.injective (p4 pe heq)),fun s=>?_⟩;have E:=(Finset.ext_iff.mp o (g s).1).mp (g s).2;constructor;{intro M;have F:f (e[(g s).1.1]'(d.symm▸(g s).1.2)).2=i:=(kh E).2;exact (w (g s).1).2.2.2 (F.symm▸ki ⟨(A s).1,ki ⟨A s,M,rfl⟩,(n i).apply_symm_apply _⟩)};{intro M;let I:Fin L:=⟨((g s).1.1+1) % L,pg _ h⟩;have F:f (e[I.1]'(d.symm▸I.2)).1=i:=(by have K:=j (g s).1.1 (d.symm▸(g s).1.2);subst d;rw[K];exact (kh E).2);exact (w I).2.1 (F.symm▸ki ⟨(B s).1,ki ⟨B s,M,rfl⟩,(n i).apply_symm_apply _⟩)}
set_option maxHeartbeats 1600000 in
theorem lovasz_dense_main : ∀ ε:Z,0 < ε->∃ n₀:ℕ,∀ {V:Type} [Ft V] [De V] (G:Sg V) [Dr G.Adj],n₀<=Fc V->G.Connected->zN G->ε*Fc V<=G.minDegree->HasHamiltonianPath G:=by
 intro ε cA;obtain ⟨R,N0,aW,ax,h8,cu⟩:=xa cA;let L:Z:=min aW (1/18);have E:0< L:=pN ax (by norm_num);have aZ:L<=aW:=kX _ _;have hg:L<=1/18:=kD _ _;have aE:L< 1/17:=lt_of_le_of_lt hg (by norm_num);have hE:L<=1:=hg.trans (by norm_num);have aF:0< L^4:=pow_pos E 4;have aG:L^4<=1:=kZ E.le hE;have aa:L^4<=L:=(by have h1:L^3<=1:=kZ E.le hE;have h2:L^4=L*L^3:=(by ring);nlinarith only[h1,h2,E]);let hF:Z:=1/(4*(R:Z));let hG:Z:=1/(16*(R:Z));have c5:=pR h8;have aH:0< hF:=(by positivity);have aI:hF<=1:=(by dsimp only[hF];rw[div_le_one (by positivity)];have aJ:(1:Z)<=(R:Z):=(by exact_mod_cast h8);linarith);have aK:0< hG:=(by positivity);have aL:hG<=1:=(by dsimp only[hG];rw[div_le_one (by positivity)];have aJ:(1:Z)<=(R:Z):=(by exact_mod_cast h8);linarith);obtain ⟨n1,ah⟩:=wK aF aG aH aI R;obtain ⟨n2,b8⟩:=wP (by positivity:0< L/2) (by linarith) aK aL (4*R);let ab:ℕ:=max (max n1 n2) (256*R^3+64);let n0:ℕ:=max N0 (R*ab+16);refine ⟨n0,?_⟩;intro V _ _ G _ bx bz hD cg
 classical
 obtain ⟨O,J,aX,a9⟩:=cu G ((kY _ _).trans bx) hD cg;obtain ⟨ai,aj,ay,h7,az⟩:=J.translates_partition hD;set hT:=(ya G).image fun (σ:pn V)=>O.image σ;set r:ℕ:=#hT;set m:ℕ:=#O;have a8:O∈hT:=ki ⟨1,yc G,by simp⟩;have bA:0< r:=k5 ⟨O,a8⟩;have hi:r< R:=(by have ck:0< m:=k5 J.1;have h1:r*m< R*m:=h7.symm▸aX;exact Nat.lt_of_mul_lt_mul_right h1);have h9:ab< m:=(by have h1:R*ab< R*m:=lt_of_le_of_lt ((by omega:R*ab<=n0).trans bx) aX;exact Nat.lt_of_mul_lt_mul_left h1);have b1:n1<=m:=((kY _ _).trans (kY _ _)).trans h9.le;have b2:n2<=m:=((kE _ _).trans (kY _ _)).trans h9.le;have bK:256*R^3+64<=m:=(kE _ _).trans h9.le;let G0:Sg (O:Set V):=G.induce (O:Set V);have k:Fc (O:Set V)=m:=qn O;have hU:zN G0:=J.induce_isVertexTransitive hD;have hH:yD G0 (L*(Fc (O:Set V): Z)):=(by refine a9.mono ?_;rw[k];have bf:(m:Z)<=(Fc V:Z):=j4 (qt O);exact (qG bf E.le).trans (qB aZ (j3 _)));have bg:L*(Fc (O:Set V): Z)<=(G0.minDegree:Z):=(by have hI:L*(Fc (O:Set V): Z)+1< (Fc (O:Set V): Z):=(by rw[k];have bL:(4:Z)<=(m:Z):=(by exact_mod_cast (by omega:4<=m));nlinarith only[hg,bL]);have:Nonempty (O:Set V):=⟨⟨J.1.choose,J.1.choose_spec⟩⟩;obtain ⟨v0,bX⟩:=G0.exists_minimal_degree_vertex;rw[bX];exact (hH.lt_degree (by positivity) hI v0).le);let hV:Fin r ≃ {S // S∈hT}:=(qr (qn hT)).symm;let W:Fin r->Fs V:=fun i=>(hV i).1;have hJ:∀ i,W i∈hT:=fun i=>(hV i).2;have bh:∀ i,#(W i)=m:=fun i=>ai (W i) (hJ i);have ac:Pairwise fun i j=>Disjoint (W i) (W j):=fun i j hne=> (aj (W i) (hJ i) (W j) (hJ j)).resolve_left (fun h=>hne (hV.injective (kS h)));have hQ:uB W=univ:=by
  rw[<- ay];ext v;simp only[pa,pz,p5,id_eq]
  exact ⟨fun ⟨i,hv⟩=>⟨W i,hJ i,hv⟩,fun ⟨S,hS,hv⟩=>⟨hV.symm ⟨S,hS⟩,by
   change v∈(hV (hV.symm ⟨S,hS⟩)).1;rwa[hV.apply_symm_apply]⟩⟩
 have aR:∀ i:Fin r,∀ τ∈ya G,∃ j:Fin r,(W i).image τ=W j:=fun i τ hτ=>
  ⟨hV.symm ⟨(W i).image τ,az (W i) (hJ i) τ hτ⟩,by
   change (W i).image τ=(hV (hV.symm _)).1;rw[hV.apply_symm_apply]⟩
 have ad:∀ i:Fin r,∃ σ∈ya G,O.image σ=W i:=fun i=>kz (hJ i);let σ:Fin r->pn V:=fun i=>(ad i).choose;have hk:∀ i,σ i∈ya G:=fun i=>(ad i).choose_spec.1;have C:∀ i,O.image (σ i)=W i:=fun i=>(ad i).choose_spec.2;have H:∀ (i:Fin r) (v:V),v∈W i->(σ i)⁻¹ v∈O:=fun i v hv=>by
  rw[<- C i] at hv;rcases kz hv with ⟨w,hw,rfl⟩;simpa using hw
 by_cases bJ:xj G0 (L^4)
 {
  obtain ⟨U,B0,T,I,aA,_,_,a1,aB,a2⟩:=xm hU E aE (by omega) hH bJ;let ae:Sg (O:Set V):=xl G0 U B0;have hW:ae<=G0:=fun _ _ h=>h.1;have ar:(L/2)*(Fc (O:Set V): Z)<=(ae.minDegree:Z):=(by have hI:L/2*(Fc (O:Set V): Z)+1< (Fc (O:Set V): Z):=(by rw[k];have bL:(4:Z)<=(m:Z):=(by exact_mod_cast (by omega:4<=m));nlinarith only[hg,bL]);have:Nonempty (O:Set V):=⟨⟨J.1.choose,J.1.choose_spec⟩⟩;obtain ⟨v0,bX⟩:=ae.exists_minimal_degree_vertex;rw[bX];exact (a2.lt_degree (by positivity) hI v0).le);obtain ⟨N,n,bw⟩:=b8 ae U B0 (k.symm▸b2) aB T I aA (fun _ _ h=>h.2) ar a2;have c6:2*#U=m:=(by have h1:#U+#B0=m:=(by rw[<- ze T,I,qs,k]);omega);have bM:#N< #U:=(by rw[k] at n;have h1:(#N:Z)< (m:Z)/16:=(by have aJ:(1:Z)<=(R:Z):=(by exact_mod_cast h8);have h2:hG<=1/16:=(by dsimp only[hG];rw[jJ (by positivity) (by norm_num)];linarith);have bN:(0:Z)<=(m:Z):=j3 m;nlinarith only[n,h2,bN]);have h2:(#U:Z)=(m:Z)/2:=(by have:(2*#U:Z)=(m:Z):=(by exact_mod_cast c6);linarith);have h3:(#N:Z)< (#U:Z):=(by linarith);exact_mod_cast h3);by_cases bO:r=1
  {
   have hK:O=univ:=eq_univ_of_card O (by have:1*m=Fc V:=bO▸h7;simpa using this);have c7:(U\N).Nonempty:=(by rw[<- py];have:#U<=#(U\N)+#N:=(k8 fun z hz=>by by_cases h:z∈N <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]).trans (kl _ _);omega);have c8:(B0\N).Nonempty:=(by rw[<- py];have:#B0<=#(B0\N)+#N:=(k8 fun z hz=>by by_cases h:z∈N <;> [exact jG _ h;exact jW _ (kf ⟨hz,h⟩)]).trans (kl _ _);omega);obtain ⟨a0,b9⟩:=c7;obtain ⟨b0,bH⟩:=c8;have hl:a0≠b0:=fun h=>qP T (kx b9).1 (h▸(kx bH).1);obtain ⟨P,a3,_,a4⟩:=bw 1 pP (by omega) (fun _=>a0) (fun _=>b0) (fun i j _=>pG (by omega)) (fun i j _=>pG (by omega)) (fun _ _=>hl) (fun _=>⟨(kx b9).2,(kx bH).2⟩)
    (by
     have bi:b0∉U:=fun h=>qP T h (kx bH).1;have bj:a0∉B0:=fun h=>qP T (kx b9).1 h;have h1:(uF fun _:Fin 1=>a0∈U)=univ:=(by simp[(kx b9).1]);have h2:(uF fun _:Fin 1=>b0∈U)=∅:=(by simp[bi]);have h3:(uF fun _:Fin 1=>a0∈B0)=∅:=(by simp[bj]);have h4:(uF fun _:Fin 1=>b0∈B0)=univ:=(by simp[(kx bH).1])
     rw[h1,h2,h3,h4];simp)
   exact vc hK P (wX hW (a3 ⟨0,by omega⟩).1) (a3 ⟨0,by omega⟩).2.1 a4
  }
  {
   have bk:2<=r:=(by omega);let Ai:Fin r->Fs V:=fun i=>(U.image pe).image (σ i);let Bi:Fin r->Fs V:=fun i=>(B0.image pe).image (σ i);let Ui:Fin r->Fs V:=fun i=>(N.image pe).image (σ i);have b3:∀ i,#(Ai i)=#U:=fun i=>by
    rw[qU _ (σ i).injective,qU _ zk]
   have b4:∀ i,#(Bi i)=#U:=fun i=>by
    rw[qU _ (σ i).injective,qU _ zk,<- aA]
   have Q:∀ i,#(Ui i)=#N:=fun i=>by
    rw[qU _ (σ i).injective,qU _ zk]
   have bl:∀ i,Ai i⊆W i:=fun i v hv=>by
    rcases kz hv with ⟨x,hx,rfl⟩;rcases kz hx with ⟨a,_,rfl⟩;exact C i▸ki ⟨a.1,a.2,rfl⟩
   have bm:∀ i,Bi i⊆W i:=fun i v hv=>by
    rcases kz hv with ⟨x,hx,rfl⟩;rcases kz hx with ⟨b,_,rfl⟩;exact C i▸ki ⟨b.1,b.2,rfl⟩
   have hY:∀ i,Disjoint (Ai i) (Bi i):=fun i=>by
    rw[zo];intro v h1 h2;rcases kz h1 with ⟨_,cD,rfl⟩;rcases kz cD with ⟨a,ha,rfl⟩;rcases kz h2 with ⟨_,cE,D⟩;rcases kz cE with ⟨b,hb,rfl⟩;exact qP T ha (kS ((σ i).injective D)▸hb)
   let P:Fin (2*r)->Fs V:=fun p=>
    if p.1 % 2=0 then Ai ⟨p.1/2,by omega⟩ else Bi ⟨p.1/2,by omega⟩
   let A:Fin (2*r)->Fin r:=fun p=>⟨p.1/2,by omega⟩;have bn:∀ p,#(P p)=#U:=fun p=>by dsimp only[P];split_ifs <;> [exact b3 _;exact b4 _]
   have hm:∀ p,P p⊆W (A p):=fun p=>by dsimp only[P,A];split_ifs <;> [exact bl _;exact bm _]
   have bR:Pairwise fun p1 p2=>Disjoint (P p1) (P p2):=(by intro p1 p2 hne;by_cases hc:A p1=A p2;{have D:(⟨p1.1/2,by omega⟩:Fin r)=⟨p2.1/2,by omega⟩:=hc;dsimp only[P];split_ifs with h1 h2;{exact (hne (pG (by have:=p4 Fin.val hc;dsimp only[A] at this;omega))).elim};{rw[<- D];exact hY ⟨p1.1/2,by omega⟩};{rw[<- D];exact (hY ⟨p1.1/2,by omega⟩).symm};{exact (hne (pG (by have:=p4 Fin.val hc;dsimp only[A] at this;omega))).elim}};{exact ke (hm p1) (hm p2) (ac hc)});have bB:uB P=univ:=by
    rw[<- hQ];ext v;simp only[pa,pz,p5];constructor;{rintro ⟨p,hv⟩;exact ⟨A p,hm p hv⟩}
    {
     rintro ⟨i,cB⟩;let x:(O:Set V):=⟨(σ i)⁻¹ v,H i v cB⟩;rcases k3 (I.symm▸pz x) with bE|bF;{refine ⟨⟨2*i.1,by omega⟩,?_⟩;simp only[P,zV,↓reduceIte,show (⟨2*i.1/2,by omega⟩:Fin r)=i from pG (show 2*i.1/2=i.1 by omega)];exact ki ⟨x.1,ki ⟨x,bE,rfl⟩,(σ i).apply_symm_apply v⟩}
     {
      refine ⟨⟨2*i.1+1,by omega⟩,?_⟩
      simp only[P,show (2*i.1+1) % 2=1 by omega,one_ne_zero,↓reduceIte,
       show (⟨(2*i.1+1)/2,by omega⟩:Fin r)=i from pG (show (2*i.1+1)/2=i.1 by omega)]
      exact ki ⟨x.1,ki ⟨x,bF,rfl⟩,(σ i).apply_symm_apply v⟩
     }
    }
   have bC:∀ p:Fin (2*r),∀ τ∈ya G,∃ p':Fin (2*r),(P p).image τ=P p':=by
    intro p τ hτ;let i:=A p;obtain ⟨j,hj⟩:=aR i τ hτ;let φ:pn V:=(σ j)⁻¹*τ*σ i;have bo:φ∈ya G:=ye (ye (yf (hk j)) hτ) (hk i);have aS:O.image φ=O:=(by ext v;simp only[φ,zP,z1,pt];constructor;{rintro ⟨w,hw,rfl⟩;have h1:τ (σ i w)∈W j:=hj▸ki ⟨σ i w,C i▸ki ⟨w,hw,rfl⟩,rfl⟩;exact H j _ h1};{intro hv;have h1:σ j v∈(W i).image τ:=hj.symm▸C j▸ki ⟨v,hv,rfl⟩;rcases kz h1 with ⟨u,hu,c2⟩;rw[<- C i] at hu;rcases kz hu with ⟨w,hw,rfl⟩;exact ⟨w,hw,by rw[c2,zQ,(σ j).symm_apply_apply]⟩});have au:∀ x:(O:Set V),φ x.1∈O:=fun x=> (Finset.ext_iff.mp aS (φ x.1)).mp (ki ⟨x.1,x.2,rfl⟩);have af:∀ x:(O:Set V),φ⁻¹ x.1∈O:=fun x=>by
     have hx:x.1∈O.image φ:=aS.symm▸x.2;rcases kz hx with ⟨y,hy,D⟩;rw[<- D];simpa using hy
    let hn:pn (O:Set V):={
     toFun:=fun x=>⟨φ x.1,au x⟩
     invFun:=fun x=>⟨φ⁻¹ x.1,af x⟩
     left_inv:=fun x=>kS (φ.symm_apply_apply x.1)
     right_inv:=fun x=>kS (φ.apply_symm_apply x.1)
    }
    have b5:hn∈ya G0:=yb.mpr fun x y=>yb.mp bo x.1 y.1;have hZ:∀ S:Fs (O:Set V),((S.image pe).image (σ i)).image τ=((S.image hn).image pe).image (σ j):=fun S=>by
     ext v;simp only[pt,hn,φ,zP,z1,Equiv.coe_fn_mk];constructor;{rintro ⟨_,⟨_,⟨x,c1,rfl⟩,rfl⟩,rfl⟩;exact ⟨_,⟨⟨_,au x⟩,⟨x,c1,rfl⟩,rfl⟩,(σ j).apply_symm_apply _⟩};{rintro ⟨_,⟨_,⟨x,c1,rfl⟩,rfl⟩,rfl⟩;exact ⟨_,⟨x.1,⟨x,c1,rfl⟩,rfl⟩,((σ j).apply_symm_apply _).symm⟩}
    have av:=a1 hn b5;have bp:B0.image hn=B0\/B0.image hn=U:=by
     have bq:∀ (X Y:Fs (O:Set V)),Disjoint X Y->X∪Y=univ->U.image hn=X->B0.image hn=Y:=fun X Y hXY hcov hAX=>by
      ext x;constructor
      {
       intro hx;rcases kz hx with ⟨b,cF,rfl⟩;exact (k3 (hcov.symm▸pz _)).resolve_left fun hX=>by
        rw[<- hAX] at hX;rcases kz hX with ⟨a,cG,D⟩;exact qP T cG (hn.injective D▸cF)
      }
      {intro cC;have bS:hn⁻¹ x∈B0:=(k3 (I.symm▸pz _)).resolve_left fun hA=> qP hXY (hAX▸ki ⟨hn⁻¹ x,hA,hn.apply_symm_apply x⟩) cC;exact ki ⟨hn⁻¹ x,bS,hn.apply_symm_apply x⟩}
     exact av.elim (fun h=>pK (bq U B0 T I h)) (fun h=>pL (bq B0 U T.symm (pi U B0▸I) h))
    dsimp only[P];split_ifs with hp
    {
     rw[hZ U];rcases av with cH|cj;{rw[cH];refine ⟨⟨2*j.1,by omega⟩,?_⟩;simp only[zV,↓reduceIte,show (⟨2*j.1/2,by omega⟩:Fin r)=j from pG (show 2*j.1/2=j.1 by omega)];rfl}
     {
      rw[cj];refine ⟨⟨2*j.1+1,by omega⟩,?_⟩
      simp only[show (2*j.1+1) % 2=1 by omega,one_ne_zero,↓reduceIte,
       show (⟨(2*j.1+1)/2,by omega⟩:Fin r)=j from pG (show (2*j.1+1)/2=j.1 by omega)];rfl
     }
    }
    {
     rw[hZ B0];rcases bp with cI|cJ
     {
      rw[cI];refine ⟨⟨2*j.1+1,by omega⟩,?_⟩
      simp only[show (2*j.1+1) % 2=1 by omega,one_ne_zero,↓reduceIte,
       show (⟨(2*j.1+1)/2,by omega⟩:Fin r)=j from pG (show (2*j.1+1)/2=j.1 by omega)];rfl
     }
     {rw[cJ];refine ⟨⟨2*j.1,by omega⟩,?_⟩;simp only[zV,↓reduceIte,show (⟨2*j.1/2,by omega⟩:Fin r)=j from pG (show 2*j.1/2=j.1 by omega)];rfl}
    }
   have co:2*r<=#U:=(by have:R<=R^3:=jM (by decide:3≠0) R;omega);obtain ⟨K,ba⟩:=wT bz hD (by omega:2<=2*r) co P bn bR bB bC;set F:=wS G #U P;obtain ⟨d,B,hd,o,q⟩:=wU (by omega:2<=2*r) F K;have bT:d.length<=4*R^2:=(by have ca:=wZ F d (fun p=>(q p).1);have cU:2*r*(2*r)<=4*R^2:=(by nlinarith only[hi]);omega);refine wV W ac hQ P A hm Ui d B o ?_ ?_ ?_;{intro t ht;obtain ⟨_,M,hM,bY⟩:=hd (d[t]'ht) (jw ht);refine ⟨M,hM,?_⟩;rw[bY,Q,Q];have br:(#N:Z)< (m:Z)/(16*(R:Z)):=(by rw[k] at n;dsimp only[hG] at n;linarith only[n,show 1/(16*(R:Z))*(m:Z)=(m:Z)/(16*(R:Z)) by ring]);have cp:16*R*#N< m:=(by have h1:16*(R:Z)*(#N:Z)< (m:Z):=(by have:=(lt_div_iff₀ (by positivity:(0:Z)< 16*(R:Z))).mp br;linarith);exact_mod_cast h1);have cq:2*#N+4*d.length+1<=#U/(2*r):=(by have aM:#U/(2*R)<=#U/(2*r):=Nat.div_le_div_left (by omega) (by omega);have bs:(2*#N+4*d.length+1)*(2*R)<=#U:=(by have cb:(2*#N+4*d.length+1)*(2*R)=4*R*#N+(4*d.length+1)*(2*R):=(by ring);have cr:4*R*#N*4=16*R*#N:=(by ring);have h2:(4*d.length+1)*(2*R)<=(16*R^2+1)*(2*R):=zs _ (by omega);have h3:(16*R^2+1)*(2*R)=32*R^3+2*R:=(by ring);have cs:R<=R^3:=jM (by decide:3≠0) R;omega);exact ((zm (by omega:0< 2*R)).mpr bs).trans aM);rw[show #N+#N=2*#N by omega];exact cq};{intro i;let p0:Fin (2*r):=⟨2*i.1,by omega⟩;have hL:0< F.degree p0:=va (by omega) F K p0;have hN:0< (d.filter fun e=>decide (e.2=p0)).length:=(by rw[(q p0).2];exact hL);obtain ⟨e,he⟩:=q4 hN;rw[jA,ji] at he;obtain ⟨t,ht,rfl⟩:=List.mem_iff_getElem.mp he.1;exact ⟨⟨t,ht⟩,by rw[he.2];exact pG (show 2*i.1/2=i.1 by omega)⟩}
   {
    intro i al aC a b aQ am an hl;let l:=#al;let pA:Fin (2*r):=⟨2*i.1,by omega⟩;let pB:Fin (2*r):=⟨2*i.1+1,by omega⟩;have h6:al=(uF fun t:Fin d.length=>(d[t.1]'t.2).2=pA)∪(uF fun t:Fin d.length=>(d[t.1]'t.2).2=pB):=(by rw[aC];ext t;simp only[pk,pz,p5,ps,A,pA,pB,kR];omega);have aN:Disjoint (uF fun t:Fin d.length=>(d[t.1]'t.2).2=pA) (uF fun t:Fin d.length=>(d[t.1]'t.2).2=pB):=(by rw[zo];intro t h1 h2;have:=(kh h1).2.symm.trans (kh h2).2;have:=p4 Fin.val this;dsimp only[pA,pB] at this;omega);have ag:∀ p:Fin (2*r),#(uF fun t:Fin d.length=>(d[t.1]'t.2).2=p)=F.degree p:=fun p=>(wY d p).trans (q p).2;have aw:F.degree pA=F.degree pB:=yj ba pA pB;have aO:l=2*F.degree pA:=(by dsimp only[l];rw[h6,ze aN,ag pA,ag pB,aw];ring);have bU:1<=l:=(by have:=va (by omega) F K pA;omega);have bV:l<=4*R:=(by have:F.degree pA<=2*r:=(F.degree_lt_card_verts pA).le.trans (by simp);omega);let g:Fin l ≃ {t // t∈al}:=(qr (qn al)).symm;obtain ⟨x0,y0,hr,hC,a5,a6,hf,hO⟩:=ve B hm H rfl o aC g aQ am an hl;have h0:∀ s:Fin l,(x0 s∈U<->(d[(g s).1.1]'(g s).1.2).2=pA)/\(y0 s∈U<->(d[(g s).1.1]'(g s).1.2).2=pA)/\(x0 s∈B0<->(d[(g s).1.1]'(g s).1.2).2=pB)/\(y0 s∈B0<->(d[(g s).1.1]'(g s).1.2).2=pB):=by
     intro s;have bt:=(Finset.ext_iff.mp h6 (g s).1).mp (g s).2;have h5:∀ (S:Fs (O:Set V)) (x:(O:Set V)),x∈S<->σ i x.1∈(S.image pe).image (σ i):=fun S x=>by
      constructor;{intro h;exact ki ⟨x.1,ki ⟨x,h,rfl⟩,rfl⟩};{intro h;rcases kz h with ⟨_,hx,D⟩;rcases kz hx with ⟨a0,b9,rfl⟩;exact (kS ((σ i).injective D)).symm▸b9}
     have aT:P pA=Ai i:=(by simp[P,pA,show 2*i.1/2=i.1 by omega]);have aU:P pB=Bi i:=(by simp[P,pB,show (2*i.1+1) % 2=1 by omega,show (2*i.1+1)/2=i.1 by omega]);have ho:pA≠pB:=fun h=>by have:=p4 Fin.val h;dsimp only[pA,pB] at this;omega
     have bu:σ i (x0 s).1=a (g s).1:=(by rw[hr s,zQ,(σ i).apply_symm_apply]);have bv:σ i (y0 s).1=b ⟨((g s).1.1+1) % d.length,pg _ B⟩:=(by rw[hC s,zQ,(σ i).apply_symm_apply]);rcases k3 bt with hA|hB
     {
      have D:(d[(g s).1.1]'(g s).1.2).2=pA:=(kh hA).2;have bE:x0 s∈U:=(h5 U (x0 s)).mpr (show σ i (x0 s).1∈Ai i from bu.symm▸aT▸D▸(aQ (g s).1).2.2.1)
      have cc:y0 s∈U:=(h5 U (y0 s)).mpr (show σ i (y0 s).1∈Ai i from bv.symm▸by
       have h1:=(aQ ⟨((g s).1.1+1) % d.length,pg _ B⟩).1
       rwa[o (g s).1.1 (g s).1.2,D,aT] at h1)
      exact ⟨by simp[bE,D],by simp[cc,D],
       by simp[qP T bE,D,ho],
       by simp[qP T cc,D,ho]⟩
     }
     {
      have D:(d[(g s).1.1]'(g s).1.2).2=pB:=(kh hB).2;have bF:x0 s∈B0:=(h5 B0 (x0 s)).mpr (show σ i (x0 s).1∈Bi i from bu.symm▸aU▸D▸(aQ (g s).1).2.2.1)
      have cd:y0 s∈B0:=(h5 B0 (y0 s)).mpr (show σ i (y0 s).1∈Bi i from bv.symm▸by
       have h1:=(aQ ⟨((g s).1.1+1) % d.length,pg _ B⟩).1
       rwa[o (g s).1.1 (g s).1.2,D,aU] at h1)
      exact ⟨by simp[qK T bF,D,ho.symm],
       by simp[qK T cd,D,ho.symm],
       by simp[bF,D],by simp[cd,D]⟩
     }
    have b6:#(uF fun s=>x0 s∈U)+#(uF fun s=>y0 s∈U)=#(uF fun s=>x0 s∈B0)+#(uF fun s=>y0 s∈B0):=by
     have bG:∀ p:Fin (2*r),(p=pA\/p=pB)->#(uF fun s:Fin l=>(d[(g s).1.1]'(g s).1.2).2=p)=F.degree p:=(by intro p hp;rw[<- ag p];refine jz (fun s _=>(g s).1) (fun s hs=>jS ⟨pz _,(kh hs).2⟩) (fun _ _ _ _ h=>g.injective (kS h)) (fun t ht=>?_);have ce:t∈al:=h6.symm▸(hp.elim (fun h=>jW _ (h▸ht)) (fun h=>jG _ (h▸ht)));refine ⟨g.symm ⟨t,ce⟩,jS ⟨pz _,?_⟩,p4 pe (g.apply_symm_apply _)⟩;have D:(g (g.symm ⟨t,ce⟩)).1=t:=p4 pe (g.apply_symm_apply _);simp only[D];exact (kh ht).2);have aV:∀ (f:Fin l->(O:Set V)) (S:Fs (O:Set V)) (p:Fin (2*r)),(p=pA\/p=pB)->(∀ s,f s∈S<->(d[(g s).1.1]'(g s).1.2).2=p)->#(uF fun s=>f s∈S)=F.degree p:=fun f S p hp hiff=>by
      rw[show (uF fun s=>f s∈S)=uF fun s=>(d[(g s).1.1]'(g s).1.2).2=p by
       ext s;simp only[pk,pz,p5];exact hiff s]
      exact bG p hp
     rw[aV x0 U pA (pK rfl) (fun s=>(h0 s).1),aV y0 U pA (pK rfl) (fun s=>(h0 s).2.1),aV x0 B0 pB (pL rfl) (fun s=>(h0 s).2.2.1),aV y0 B0 pB (pL rfl) (fun s=>(h0 s).2.2.2),aw]
    obtain ⟨P0,hR,ak,hP⟩:=bw l bU bV x0 y0 a5 a6 hf hO b6;exact vd (hk i) (C i) (H i) B g hr hC P0 (fun s=>⟨wX hW (hR s).1,(hR s).2⟩) ak hP
   }
  }
 }
 {
  have aP:yD G0 (L^4*(Fc (O:Set V): Z)):=hH.mono (qB aa (j3 _));have b7:L^4*(Fc (O:Set V): Z)<=(G0.minDegree:Z):=(qB aa (j3 _)).trans bg;obtain ⟨N,n,aY⟩:=ah G0 (k.symm▸b1) hU b7 aP bJ;by_cases bO:r=1;{have hK:O=univ:=eq_univ_of_card O (by have:1*m=Fc V:=bO▸h7;simpa using this);have bW:2<=#(univ\N):=(by rw[zw (kW _),qs,k];rw[k] at n;have aJ:(1:Z)<=(R:Z):=(by exact_mod_cast h8);have h1:hF<=1/4:=(by dsimp only[hF];rw[jJ (by positivity) (by norm_num)];linarith);have bN:(0:Z)<=(m:Z):=j3 m;have h2:(#N:Z)< (m:Z)/4:=(by nlinarith only[n,h1,bN]);have h3:4*#N< m:=(by exact_mod_cast (show 4*(#N:Z)< (m:Z) by linarith));omega);obtain ⟨x0,cy,y0,cz,bI⟩:=Finset.one_lt_card.mp (by omega:1< #(univ\N));obtain ⟨P,a3,_,a4⟩:=aY 1 pP (by omega) (fun _=>x0) (fun _=>y0) (fun i j _=>pG (by omega)) (fun i j _=>pG (by omega)) (fun _ _=>bI) (fun _=>⟨(kx cy).2,(kx cz).2⟩);exact vc hK P (a3 ⟨0,by omega⟩).1 (a3 ⟨0,by omega⟩).2.1 a4}
  {
   have bk:2<=r:=(by omega);let Ui:Fin r->Fs V:=fun i=>(N.image pe).image (σ i);have Q:∀ i,#(Ui i)=#N:=fun i=>by
    rw[qU _ (σ i).injective,qU _ zk]
   have ct:r<=m:=(by have:R<=R^3:=jM (by decide:3≠0) R;omega);obtain ⟨K,_⟩:=wT bz hD bk ct W bh ac hQ aR;set F:=wS G m W;obtain ⟨d,B,hd,o,q⟩:=wU bk F K;have bT:d.length<=R^2:=(by have ca:=wZ F d (fun p=>(q p).1);nlinarith only[ca,hi]);refine wV W ac hQ W id (fun _=>pm) Ui d B o ?_ ?_ ?_;{intro t ht;obtain ⟨_,M,hM,bY⟩:=hd (d[t]'ht) (jw ht);refine ⟨M,hM,?_⟩;rw[bY,Q,Q];have br:(#N:Z)< (m:Z)/(4*(R:Z)):=(by rw[k] at n;dsimp only[hF] at n;linarith only[n,show 1/(4*(R:Z))*(m:Z)=(m:Z)/(4*(R:Z)) by ring]);have cM:4*R*#N< m:=(by have h1:4*(R:Z)*(#N:Z)< (m:Z):=(by have:=(lt_div_iff₀ (by positivity:(0:Z)< 4*(R:Z))).mp br;linarith);exact_mod_cast h1);have aM:m/R<=m/r:=Nat.div_le_div_left hi.le bA;have bs:(2*#N+4*d.length+1)*R<=m:=(by have cb:(2*#N+4*d.length+1)*R=2*R*#N+(4*d.length+1)*R:=(by ring);have cN:2*R*#N*2=4*R*#N:=(by ring);have h2:(4*d.length+1)*R<=(4*R^2+1)*R:=zs _ (by omega);have h3:(4*R^2+1)*R=4*R^3+R:=(by ring);have cs:R<=R^3:=jM (by decide:3≠0) R;omega);rw[show #N+#N=2*#N by omega];exact ((zm h8).mpr bs).trans aM};{intro i;have hL:0< F.degree i:=va bk F K i;have hN:0< (d.filter fun e=>decide (e.2=i)).length:=(by rw[(q i).2];exact hL);obtain ⟨e,he⟩:=q4 hN;rw[jA,ji] at he;obtain ⟨t,ht,rfl⟩:=List.mem_iff_getElem.mp he.1;exact ⟨⟨t,ht⟩,he.2⟩};{intro i al aC a b aQ am an hl;let l:=#al;have aO:l=F.degree i:=(by dsimp only[l];rw[aC];exact (wY d i).trans (q i).2);have bU:1<=l:=aO▸va bk F K i;have bV:l<=R:=(by rw[aO];exact ((F.degree_lt_card_verts i).le.trans (by simp)).trans hi.le);let g:Fin l ≃ {t // t∈al}:=(qr (qn al)).symm;obtain ⟨x0,y0,hr,hC,a5,a6,hf,hO⟩:=ve B (fun _=>pm) H rfl o aC g aQ am an hl;obtain ⟨P0,hR,ak,hP⟩:=aY l bU bV x0 y0 a5 a6 hf hO;exact vd (hk i) (C i) (H i) B g hr hC P0 hR ak hP}
  }
 }
end
end LovaszDense
theorem OMA.solution : type_of% @LovaszConjecture.lovasz_conjecture.variants.dense := @LovaszDense.lovasz_dense_main
