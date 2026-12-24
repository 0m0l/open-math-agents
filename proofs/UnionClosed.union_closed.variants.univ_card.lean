import FormalConjectures.Wikipedia.UnionClosed
import Mathlib

/-! -/
namespace OMA.R_UnionClosed_union_closed_variants_univ_card_R1
open Finset UnionClosed
open scoped Classical
def H1:Prop:=∀ F:Finset (Finset (Fin 12)),IsUnionClosed F->∅∈F->univ∈F->
 (∃ S∈F,S.card=3)->(∀ S∈F,S.Nonempty->3≤ S.card)->
 ∃ w:Fin 12->ℕ,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
def H2:Prop:=∀ F:Finset (Finset (Fin 12)),IsUnionClosed F->∅∈F->univ∈F->
 (∃ S∈F,S.card=4)->(∀ S∈F,S.Nonempty->4≤ S.card)->
 ∃ w:Fin 12->ℕ,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
def H3:Prop:=∀ F:Finset (Finset (Fin 12)),IsUnionClosed F->∅∈F->univ∈F->
 (∃ S∈F,∃ T∈F,S≠T∧S.card=5∧T.card=5)->(∀ S∈F,S.Nonempty->5≤ S.card)->
 ∃ w:Fin 12->ℕ,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
lemma incidence (F:Finset (Finset (Fin 12))) (w:Fin 12->ℕ):
 (∑ S∈F,∑ i∈S,w i)=∑ i,w i*(F.filter (i∈·)).card:=by
 calc
  _=∑ S∈F,∑ i:Fin 12,if i∈S then w i else 0:=by simp
  _=∑ i:Fin 12,∑ S∈F,if i∈S then w i else 0:=sum_comm
  _=_:=by
   apply sum_congr rfl;intro i _;rw[←sum_filter];simp[Nat.mul_comm]
lemma witness (F:Finset (Finset (Fin 12))) (w:Fin 12->ℕ) (wp:0 < ∑ i,w i)
 (hw:F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)):
 ∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 by_contra! fail;have h:=sum_le_sum (s:=univ) (fun (i:Fin 12) _=>
  Nat.mul_le_mul_left (w i) (show 2*(F.filter (i∈·)).card+1≤ F.card from fail i))
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h;rw[incidence] at hw;have v0:(∑ i,w i*(2*(F.filter (i∈·)).card))=
  2*(∑ i,w i*(F.filter (i∈·)).card):=by rw[mul_sum];apply sum_congr rfl;intros;ring
 rw[v0,mul_comm (∑ i,w i) F.card] at h;omega
lemma small_member (F:Finset (Finset (Fin 12))) (closed:IsUnionClosed F)
 (a b:Fin 12) (pair:{a,b}∈F):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 let A:=F.filter (a∈·);let B:=F.filter (b∈·);let none:=F \ (A∪B)
 have v0 {X:Finset (Fin 12)} (hX:X∈none):X∈F∧a∉X∧b∉X:=by
  have h:=mem_sdiff.mp hX;simpa[A,B,h.1] using h
 have inj:none.card≤ (A∩B).card:=by
  apply card_le_card_of_injOn (fun X=>X∪{a,b})
  · intro X hX;obtain ⟨xf,_,_⟩:=v0 hX;have u:=closed _ xf _ pair;exact mem_inter.mpr ⟨mem_filter.mpr ⟨u,by simp⟩,mem_filter.mpr ⟨u,by simp⟩⟩
  · intro X hX Y hY eq
    have x:=v0 hX;have y:=v0 hY;ext i;by_cases ia:i=a
    · simp[ia,x.2.1,y.2.1]
    by_cases ib:i=b
    · simp[ib,x.2.2,y.2.2]
    simpa[ia,ib] using Finset.ext_iff.mp eq i
 have sub:A∪B⊆F:=union_subset (filter_subset _ _) (filter_subset _ _);have v1:=card_sdiff_add_card_eq_card sub;have overlap:=card_union_add_card_inter A B;change none.card+(A∪B).card=F.card at v1;by_cases h:F.card≤ 2*A.card
 · exact ⟨a,h⟩
 · exact ⟨b,by change F.card≤ 2*B.card;omega⟩
lemma large_members (F:Finset (Finset (Fin 12))) (empty:∅∈F) (full:univ∈F)
 (hl:∀ S∈F,S.Nonempty->6≤ S.card):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 let M:=(F.erase ∅).erase univ;have ef:(univ:Finset (Fin 12))≠∅:=univ_nonempty.ne_empty;have nu:univ∉M:=notMem_erase _ _;have ne:∅∉M:=fun h=>(notMem_erase ∅ F) (mem_of_mem_erase h)
 have v0:F=insert ∅ (insert univ M):=by
  dsimp[M];rw[insert_erase (mem_erase.mpr ⟨ef,full⟩),insert_erase empty]
 have sum:6*M.card≤ ∑ S∈M,S.card:=by
  have h:=sum_le_sum (s:=M) (f:=fun _=>6) (g:=Finset.card) (fun S hS=>
   hl S (mem_of_mem_erase (mem_of_mem_erase hS)) (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_of_mem_erase hS)).1))
  simpa[Nat.mul_comm] using h
 apply witness F (fun _=>1) (by simp);simp only[sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin,mul_one]
 have n0:(∅:Finset (Fin 12))∉insert univ M:=by simp[ef.symm,ne]
 rw[v0,card_insert_of_notMem n0,card_insert_of_notMem nu,sum_insert n0,sum_insert nu];simp only[card_empty,card_univ,Fintype.card_fin,zero_add];omega
lemma unique_five (F:Finset (Finset (Fin 12))) (closed:IsUnionClosed F)
 (empty:∅∈F) (full:univ∈F) (low:∀ X∈F,X.Nonempty->5≤ X.card)
 (S:Finset (Fin 12)) (sf:S∈F) (sc:S.card=5)
 (only:∀ X∈F,X.card=5->X=S):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 have se:S≠∅:=by intro h;simp[h] at sc
 have su:S≠univ:=by intro h;simp[h] at sc
 have ue:(univ:Finset (Fin 12))≠∅:=univ_nonempty.ne_empty;by_cases big:∃ Y∈F,Y≠univ∧7≤Y.card
 · obtain ⟨Y,yf,yu,yc⟩:=big
   have ye:Y≠∅:=by intro e;simp[e] at yc
   have ys:Y≠S:=by intro e;rw[e,sc] at yc;omega
   let P:=(((F.erase ∅).erase univ).erase S).erase Y;have sm:S∈(F.erase ∅).erase univ:=mem_erase.mpr ⟨su,mem_erase.mpr ⟨se,sf⟩⟩;have ym:Y∈((F.erase ∅).erase univ).erase S:=mem_erase.mpr ⟨ys,mem_erase.mpr ⟨yu,mem_erase.mpr ⟨ye,yf⟩⟩⟩
   have allp:6*P.card≤ ∑ X∈P,X.card:=by
    have bound (X) (h:X∈P):6≤ X.card:=by
     simp only[P,mem_erase] at h;have l:=low X h.2.2.2.2 (nonempty_iff_ne_empty.mpr h.2.2.2.1);have ne:=h.2.1
     by_contra! no;exact ne (only X h.2.2.2.2 (by omega))
    have:=sum_le_sum (s:=P) (f:=fun _=>6) (g:=Finset.card) bound;simpa[Nat.mul_comm] using this
   have pe:∅∉P:=by simp[P]
   have pu:univ∉P:=by simp[P]
   have ps:S∉P:=by simp[P]
   have py:Y∉P:=notMem_erase _ _
   have split:F=insert ∅ (insert univ (insert S (insert Y P))):=by
    dsimp[P];rw[insert_erase ym,insert_erase sm,insert_erase (mem_erase.mpr ⟨ue,full⟩),insert_erase empty]
   apply witness F (fun _=>1) (by simp);simp only[sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin,mul_one];rw[split];simp[pe,pu,ps,py,se.symm,su.symm,ue.symm,ye.symm,yu.symm,ys.symm,sc];omega
 · have all (X) (hX:X∈F) (ne:X.Nonempty):S⊆X:=by
    by_cases whole:X=univ
    · simp[whole]
    by_cases five:X.card=5
    · rw[only X hX five]
    have c:=low X hX ne
    have upper:X.card<7:=by by_contra! no;exact big ⟨X,hX,whole,no⟩
    have six:X.card=6:=by omega
    by_contra no;have sub:X ⊂ X∪S:=Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,fun eq=>by
      have h:S⊆X∪S:=subset_union_right;rw[←eq] at h;exact no h⟩
    have high:=card_lt_card sub;have v2:=card_union_le X S
    have v1:X∪S≠univ:=by intro eq;rw[eq] at v2;simp[six,sc] at v2
    exact big ⟨X∪S,closed _ hX _ sf,v1,by omega⟩
   obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr se
   have v0:F.erase ∅⊆F.filter (i∈·):=by
    intro X hX;exact mem_filter.mpr ⟨mem_of_mem_erase hX,all X (mem_of_mem_erase hX) (nonempty_iff_ne_empty.mpr (mem_erase.mp hX).1) hi⟩
   have h:=card_le_card v0;have p:0 < (F.erase ∅).card:=card_pos.mpr ⟨S,mem_erase.mpr ⟨se,sf⟩⟩;have eq:=card_erase_add_one empty;exact ⟨i,by omega⟩
lemma twelve (h₃:H1) (h₄:H2) (h₅:H3) (F:Finset (Finset (Fin 12)))
 (closed:IsUnionClosed F) (empty:∅∈F) (full:univ∈F):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 by_cases small:∃ S∈F,S.Nonempty∧S.card≤ 2
 · obtain ⟨S,hS,ne,le⟩:=small
   by_cases one:S.card=1
   · obtain ⟨a,rfl⟩:=card_eq_one.mp one;exact small_member F closed a a (by simpa using hS)
   · obtain ⟨a,b,_,rfl⟩:=card_eq_two.mp (show S.card=2 by have:=card_pos.mpr ne;omega);exact small_member F closed a b hS
 have v2 (S) (hS:S∈F) (ne:S.Nonempty):3≤ S.card:=by
   by_contra! no;exact small ⟨S,hS,ne,by omega⟩
 have v0 (k:ℕ) (bound:∀ S∈F,S.Nonempty->k≤ S.card)
    (no:¬ ∃ S∈F,S.card=k) (S) (hS:S∈F) (hne:S.Nonempty):k+1≤ S.card:=by
   have:=bound S hS hne;have diff:S.card≠k:=fun eq=>no ⟨S,hS,eq⟩;omega
 by_cases three:∃ S∈F,S.card=3
 · obtain ⟨w,p,b⟩:=h₃ F closed empty full three v2;exact witness F w p b
 have v3:=v0 3 v2 three;by_cases four:∃ S∈F,S.card=4
 · obtain ⟨w,p,b⟩:=h₄ F closed empty full four v3;exact witness F w p b
 have v1:=v0 4 v3 four;by_cases five:∃ S∈F,S.card=5
 · obtain ⟨S,sf,sc⟩:=five
   by_cases another:∃ T∈F,T.card=5∧T≠S
   · obtain ⟨T,tf,tc,ts⟩:=another;obtain ⟨w,p,b⟩:=h₅ F closed empty full ⟨S,sf,T,tf,ts.symm,sc,tc⟩ v1;exact witness F w p b
   · exact unique_five F closed empty full v1 S sf sc (fun X hX c=>by
      by_contra h;exact another ⟨X,hX,c,h⟩)
 exact large_members F empty full (v0 5 v1 five)
lemma support_mem {α:Type*} [DecidableEq α] {F:Finset (Finset α)} (h:IsUnionClosed F)
 (e:∅∈F) (B:Finset (Finset α)) (sub:B⊆F):B.biUnion id∈F:=by
 induction B using Finset.induction_on with
 | empty=>simpa using e
 | @insert X B _ ih=>
  rw[biUnion_insert];exact h _ (sub (mem_insert_self ..)) _ (ih (fun _ hB=>sub (mem_insert_of_mem hB)))
lemma clones {α:Type*} [Fintype α] [DecidableEq α] (T:Finset α) (n:T.Nonempty)
 (bound:Fintype.card α≤ 12):∃ f:Fin 12->α,(∀ i,f i∈T)∧∀ t∈T,∃ i,f i=t:=by
 obtain ⟨z,hz⟩:=n;let e:=Fintype.equivFin ↥T
 have size:Fintype.card ↥T≤ 12:=by simpa using (T.card_le_univ.trans bound)
 let f (i:Fin 12):α:=if hi:i.val < Fintype.card ↥T then (e.symm ⟨i.val,hi⟩).val else z;refine ⟨f,?_,?_⟩
 · intro i;dsimp[f];split_ifs;exact Subtype.property _;exact hz
 · intro t ht;let j:=e ⟨t,ht⟩;refine ⟨⟨j.val,j.isLt.trans_le size⟩,?_⟩;change (if hi:j.val < Fintype.card ↥T then (e.symm ⟨j.val,hi⟩).val else z)=t;rw[dif_pos j.isLt];exact congrArg Subtype.val (e.symm_apply_apply ⟨t,ht⟩)
theorem main:H1->H2->H3->type_of% @UnionClosed.union_closed.variants.univ_card:=by
 intro h₃ h₄ h₅ α de A fa neα nontrivial closed bound;by_cases zero:A=∅
 · subst A;obtain ⟨a⟩:=neα;exact ⟨a,by simp⟩
 have v3:∃ S∈A,S.Nonempty:=by
   by_contra! empty;apply nontrivial;apply (Finset.nonempty_iff_ne_empty.mpr zero).subset_singleton_iff.mp;intro S hS;exact mem_singleton.mpr (empty S hS)
 let F:=insert ∅ A
 have v1:IsUnionClosed F:=by
   intro X hx Y hy
   rcases mem_insert.mp hx with rfl|x<;>rcases mem_insert.mp hy with rfl|y
   · simp[F]
   · simpa[F] using (mem_insert_of_mem y:Y∈F)
   · simpa[F] using (mem_insert_of_mem x:X∈F)
   · exact mem_insert_of_mem (closed X x Y y)
 let T:=F.biUnion id;have en:∅∈F:=mem_insert_self ..;have top:T∈F:=support_mem v1 en F (by rfl);have sub (S:Finset α) (hS:S∈F):S⊆T:=fun i hi=>mem_biUnion.mpr ⟨S,hS,hi⟩;obtain ⟨S,sA,t,ht⟩:=v3;obtain ⟨f,inside,surj⟩:=clones T ⟨t,sub S (mem_insert_of_mem sA) ht⟩ bound;let v0 (S:Finset α):=univ.filter (fun i:Fin 12=>f i∈S);let B:=F.image v0
 have v2 (S:Finset α) (i:Fin 12):i∈v0 S↔f i∈S:=by simp[v0]
 have inj:Set.InjOn v0 (F:Set (Finset α)):=by
   intro X hx Y hy eq;ext i;by_cases ti:i∈T
   · obtain ⟨u,rfl⟩:=surj i ti;rw[←v2 X,←v2 Y,eq]
   · have nx:i∉X:=fun h=>ti (sub X hx h);have ny:i∉Y:=fun h=>ti (sub Y hy h);simp[nx,ny]
 have v4:IsUnionClosed B:=by
   intro U hu V hv;obtain ⟨X,hX,rfl⟩:=mem_image.mp hu;obtain ⟨Y,hY,rfl⟩:=mem_image.mp hv;refine mem_image.mpr ⟨X∪Y,v1 _ hX _ hY,?_⟩;ext i;simp[v0]
 have be:∅∈B:=mem_image.mpr ⟨∅,en,by simp[v0]⟩;have bt:univ∈B:=mem_image.mpr ⟨T,top,by ext i;simp[v0,inside]⟩;obtain ⟨i,hi⟩:=twelve h₃ h₄ h₅ B v4 be bt
 have v7:B.filter (i∈·)=(F.filter (f i∈·)).image v0:=by
   ext U;constructor
   · intro hU;obtain ⟨hU,u⟩:=mem_filter.mp hU;obtain ⟨X,hX,rfl⟩:=mem_image.mp hU;exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,(v2 _ _).mp u⟩,rfl⟩
   · intro hU;obtain ⟨X,hX,rfl⟩:=mem_image.mp hU;exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hX).1,(v2 _ _).mpr (mem_filter.mp hX).2⟩
 have v6:F.filter (f i∈·)=A.filter (f i∈·):=by ext X;simp[F];aesop
 have bc:B.card=F.card:=card_image_of_injOn inj
 have fi:Set.InjOn v0 (↑(F.filter (f i∈·)):Set (Finset α)):=
   inj.mono (fun _ hs=>(mem_filter.mp hs).1)
 have v5:(B.filter (i∈·)).card=(A.filter (f i∈·)).card:=by rw[v7,card_image_of_injOn fi,v6]
 rw[bc,v5] at hi;have hb:A.card≤ 2*(A.filter (f i∈·)).card:=(card_le_card (subset_insert ∅ A)).trans hi;refine ⟨f i,?_⟩
 have cast:(A.card:ℚ)≤ 2*((A.filter (f i∈·)).card:ℚ):=by exact_mod_cast hb
 linarith
end OMA.R_UnionClosed_union_closed_variants_univ_card_R1
namespace UC
open Finset
open List (not_mem_nil nodup_cons mem_append map_congr_left all_append nodup_nil mem_of_getElem? getD_eq_getElem?_getD getElem_mem mem_of_getElem contains_eq_mem getElem_map Perm Subperm)
open Bool (or_eq_false_iff eq_false_iff false_ne_true)
open Nat (shiftLeft shiftRight ble_eq beq_eq testBit_lor testBit_shiftRight testBit_shiftLeft testBit_two_pow bitwise_lt_two_pow eq_of_testBit_eq two_pow_pos zero_le shiftLeft_eq pow_le_pow_right lor_assoc testBit_succ beq ble land lor testBit_zero zero_testBit lor_comm shiftRight_eq_div_pow testBit_eq_false_of_lt pow_lt_pow_right mod_two_eq_zero_or_one mod_lt and_one_is_mod div_lt_of_lt_mul pow_one pow_add mul_le_mul_left testBit_land div_add_mod mul_le_mul_right)
open Option (getD_some isSome_iff_exists)
abbrev SS:=Finset (Finset (Fin 12))
abbrev SF:=Finset (Fin 12)
abbrev ff:=false
abbrev tt:=true
abbrev iUC {α:Type*} [DecidableEq α]:=@UnionClosed.IsUnionClosed α _
abbrev LN:=List Nat
abbrev LF:=List (Fin 12)
abbrev WF:=Fin 12->ℕ
lemma qF {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s∧p a:=Finset.mem_filter
lemma qC {α:Type*} {a b:α} {l:List α}:a∈b :: l↔a=b∨a∈l:=List.mem_cons
lemma qP {α:Type*} {s t:Finset α} {n:ℕ}:s∈t.powersetCard n↔s⊆t∧s.card=n:=Finset.mem_powersetCard
lemma qD {p:Prop} [Decidable p]:(decide p=true)=p:=decide_eq_true_eq
lemma qT {α:Type*} [DecidableEq α] {l:List α} (h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma qI {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
lemma qL {α:Type*} {s t:Finset α} (h:s⊆t):s.card≤ t.card:=Finset.card_le_card h
lemma qU {α:Type*} [DecidableEq α] {s t:Finset α}:s⊆s∪t:=Finset.subset_union_left
lemma qUr {α:Type*} [DecidableEq α] {s t:Finset α}:t⊆s∪t:=Finset.subset_union_right
lemma qN {α:Type*} {l:List α}:l.Nodup↔Function.Injective (fun i:Fin l.length=>l[i.val]):=List.nodup_iff_injective_getElem
lemma qE {α:Type*} {l:List α} {p:α->Bool}:l.all p=true↔∀ x∈l,p x=true:=List.all_eq_true
lemma qM {α:Type*} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset↔a∈l:=List.mem_toFinset
lemma qA (a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma qOr {a b:Bool}:((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma qFl:(false=true)=False:=Bool.false_eq_true
lemma qS {α:Type*} {s t:Finset α} (h1:s⊆t) (h2:t.card≤ s.card):s=t:=Finset.eq_of_subset_of_card_le h1 h2
lemma qK {α β:Type*} [DecidableEq β] (s:Finset α) {f:α->β} (h:Function.Injective f):(s.image f).card=s.card:=Finset.card_image_of_injective s h
lemma qO {α:Type*} {a:α} (b:α) {l:List α} (h:a∈l):a∈b :: l:=List.mem_cons_of_mem b h
lemma qG {α:Type*} {a:α} {l:List α}:a∈a :: l:=List.mem_cons_self
lemma qB {α:Type*} {p:α->Bool} {a:α} {l:List α}:a∈l.filter p↔a∈l∧p a=true:=List.mem_filter
lemma qR {m n:ℕ}:m∈List.range n↔m < n:=List.mem_range
lemma qMr {m n:ℕ}:m∈Finset.range n↔m < n:=Finset.mem_range
lemma qSd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t↔a∈s∧a∉t:=Finset.mem_sdiff
lemma qY (n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma qW (a n:ℕ):a ^ (n+1)=a ^ n*a:=Nat.pow_succ a n
lemma qZ (n:ℕ):1*n=n:=Nat.one_mul n
lemma q0:((0:ℕ):ℤ)=0:=Nat.cast_zero
lemma q1:((1:ℕ):ℤ)=1:=Nat.cast_one
lemma qBi {α:Type*} [BEq α] [LawfulBEq α] {a b:α}:((a==b)=true)↔a=b:=beq_iff_eq
lemma qBs {α:Type*} [BEq α] [LawfulBEq α] (a:α):(a==a)=true:=beq_self_eq_true a
lemma qJ {α:Type*} {R:α->α->Prop} {a:α} {l:List α}:(a :: l).Pairwise R↔(∀ a'∈l,R a a')∧l.Pairwise R:=List.pairwise_cons
lemma qV {α:Type*} {l1 l2:List α}:(l1++l2).Nodup↔l1.Nodup∧l2.Nodup∧∀ a∈l1,∀ b∈l2,a≠b:=List.nodup_append
lemma qNt:(!true)=false:=Bool.not_true
lemma qNf:(!false)=true:=Bool.not_false
lemma q2 {n:ℕ} [n.AtLeastTwo]:((no_index (OfNat.ofNat n):ℕ):ℤ)=OfNat.ofNat n:=Nat.cast_ofNat
abbrev qEm:=@Finset.eq_empty_iff_forall_notMem
abbrev qCf:=@Fintype.card_fin
abbrev qPl:=@Nat.pow_le_pow_right
abbrev qEf:=@Bool.eq_false_iff
abbrev qSl:=@Nat.shiftLeft_eq
abbrev qSr:=@Nat.shiftRight_eq_div_pow
abbrev qCu:=@Finset.card_union_of_disjoint
abbrev qCa:=@Finset.card_union_add_card_inter
abbrev qNe:=@Finset.nonempty_iff_ne_empty
abbrev qLt:=@lt_of_lt_of_le
abbrev qNm:=@List.not_mem_nil
abbrev qCm:=@List.contains_eq_mem
abbrev qC1:=@Finset.card_eq_one
abbrev qMg:=@List.mem_of_getElem
abbrev qMe:=@Finset.mem_of_mem_erase
abbrev qSu:=@Finset.sdiff_union_inter
abbrev qSg:=@Finset.sum_range_succ
abbrev qCp:=@Finset.card_powersetCard
abbrev qMs:=@Finset.mem_singleton_self
abbrev qUs:=@Finset.union_subset
abbrev qAm:=@Nat.and_two_pow_sub_one_eq_mod
abbrev qFs:=@Finset.filter_subset
abbrev q3:=@Finset.length_toList
abbrev q4:=@List.nodup_cons
abbrev q5:=@Nat.bitwise_lt_two_pow
abbrev q7:=@Finset.mem_powerset
abbrev q8:=@Nat.eq_of_testBit_eq
abbrev qa:=@Finset.card_eq_zero
abbrev qb:=@Finset.mem_singleton
abbrev qc:=@Option.isSome_iff_exists
abbrev qd:=@List.getElem_mem
abbrev qe:=@Finset.card_sdiff_of_subset
abbrev qf:=@Finset.singleton_subset_iff
abbrev qg:=@Nat.testBit_eq_false_of_lt
abbrev qh:=@Finset.sum_congr
abbrev qi:=@Finset.sdiff_eq_empty_iff_subset
abbrev qj:=@Finset.sum_fiberwise_of_maps_to
abbrev qk:=@Nat.testBit_two_pow
abbrev ql:=@List.getElem_map
abbrev qm:=@Nat.testBit_succ
abbrev qn:=@Nat.mod_two_eq_zero_or_one
abbrev qo:=@Finset.mem_insert
abbrev qp:=@Finset.mem_toList
abbrev qq:=@Finset.union_inter_distrib_right
abbrev qr:=@Finset.card_pos
abbrev qs:=@or_false
abbrev qt:=@Option.getD_some
abbrev qu:=@Finset.card_compl
abbrev qv:=@Finset.nodup_toList
abbrev qw:=@Finset.card_singleton
abbrev sl:=Nat.shiftLeft
abbrev sr:=Nat.shiftRight
def Z3L:LF->Nat->SF
 | [],_=>∅
 | a :: as,x=>if x % 2=1 then insert a (Z3L as (x/2)) else Z3L as (x/2)
def Z3k:∀ {r:Nat},(Fin r->Bool)->Nat
 | 0,_=>0
 | _+1,f=>(if f 0 then 1 else 0)+2*Z3k (fun i=>f i.succ)
noncomputable def Z3M (ms:LF) (A:SF):Nat:=
 Z3k (fun i:Fin ms.length=>decide (ms.get i∈A))
def Z5o:Nat->Nat->Nat
 | 0,_=>0
 | n+1,x=>(x % 2)+Z5o n (x/2)
def Z5f:LN->Nat->Nat
 | [],_=>0
 | w :: ws,x=>(if x % 2=1 then w else 0)+Z5f ws (x/2)
def or7 (a b:Nat):Nat:=a|||b
def Z5p (a b:Nat):Nat:=a|||b
def bT (m u:Nat):Bool:=
 beq (m >>> u &&& 1) 1
def Z5r (_ a b:Nat):Nat:=a &&& b
def Z4X (_ a b:Nat):Nat:=a ^^^ (a &&& b)
lemma bTe (m u:Nat):bT m u=m.testBit u:=by
 dsimp[bT];rw[Nat.testBit,Nat.land_comm 1]
 cases h:(m >>> u &&& 1) with
 | zero=>rfl
 | succ k=>
  have hk:k=0:=by have:=Nat.and_lt_two_pow (m >>> u) (by omega:1 < 2 ^ 1);omega
  subst hk;simp
lemma ZF:∀ (u G a:Nat),G.testBit u=false->
 (G+2 ^ u).testBit a=(decide (a=u)||G.testBit a)
 | 0,G,a,hG=>by
  have hm:G % 2=0:=by
   rw[testBit_zero] at hG;cases h:G % 2 with
   | zero=>rfl
   | succ _=>
    have:G % 2=1:=by have:=mod_lt G (by omega:0 < 2);omega
    simp[this] at hG
  cases a with
  | zero=>simp[testBit_zero];omega
  | succ a=>
   simp only[qm,Nat.pow_zero]
   have v0:(G+1)/2=G/2:=by omega
   rw[v0];simp
 | u+1,G,a,hG=>by
  rw[qm] at hG;have ih:=ZF u (G/2);cases a with
  | zero=>
   simp only[testBit_zero,qW,qY _ 2]
   have:(G+2*2 ^ u)% 2=G % 2:=by omega
   simp[this]
  | succ a=>
   simp only[qm,qW,qY _ 2]
   have v0:(G+2*2 ^ u)/2=G/2+2 ^ u:=by omega
   rw[v0,ih (a:=a) hG];simp
lemma Z3m {a b:Nat} (_ha:a < 256) (_hb:b < 256):or7 a b=a|||b:=rfl
lemma Z1I {a b:Nat} (_ha:a < 4096) (_hb:b < 4096):Z5p a b=a|||b:=rfl
lemma Q1:∀ {r:Nat} (f:Fin r->Bool),Z3k f < 2 ^ r
 | 0,_=>by simp[Z3k]
 | n+1,f=>by
  have ih:=Q1 (fun i:Fin n=>f i.succ);dsimp[Z3k]
  split_ifs<;>simp[qW]<;>omega
lemma ZZ:∀ {r:Nat} (f:Fin r->Bool) (j:Fin r),
 (Z3k f).testBit j.val=f j
 | 0,_,j=>Fin.elim0 j
 | _+1,f,j=>by
  refine Fin.cases ?_ ?_ j
  · dsimp[Z3k]
    cases f 0<;>simp[testBit_zero]
  · intro i
    dsimp[Z3k];have ih:=ZZ (fun t=>f t.succ) i;cases h0:f 0
    · simp only[qFl,↓reduceIte];rw[qm,show (0+2*Z3k fun i=>f i.succ)/2=
       Z3k (fun i=>f i.succ) by omega]
      exact ih
    · simp only[↓reduceIte];rw[qm,show (1+2*Z3k fun i=>f i.succ)/2=
       Z3k (fun i=>f i.succ) by omega]
      exact ih
lemma Zt:∀ {r:Nat} (x:Nat),x < 2 ^ r->
 Z3k (fun i:Fin r=>x.testBit i.val)=x
 | 0,x,hx=>by simp at hx;simp[Z3k,hx]
 | n+1,x,hx=>by
  have v2:x/2 < 2 ^ n:=by
   rw[qW,qY] at hx;exact div_lt_of_lt_mul hx
  have ih:=Zt (x/2) v2;have v1:(fun i:Fin n=>x.testBit (i.val+1))=
   (fun i:Fin n=>(x/2).testBit i.val):=by
   funext i;exact qm x i.val
  have v0:Z3k (fun i:Fin n=>x.testBit (i.val+1))=x/2:=by rw[v1,ih]
  have hd:Z3k (fun i:Fin (n+1)=>x.testBit i.val)=
   (if x.testBit 0 then 1 else 0)+
    2*Z3k (fun i:Fin n=>x.testBit (i.val+1)):=rfl
  rw[hd,v0,testBit_zero];cases qn x with
  | inl h=>simp[h];omega
  | inr h=>simp[h];omega
lemma Yg:∀ (ms:LF) (x:Nat),Z3L ms x⊆ms.toFinset
 | [],_=>by simp[Z3L]
 | a :: as,x=>by
  intro b hb;dsimp[Z3L] at hb;split_ifs at hb
  · rcases qo.mp hb with rfl|hb'
    · exact qM.mpr qG
    · exact qM.mpr (qO a (qM.mp (Yg as (x/2) hb')))
  · exact qM.mpr (qO a (qM.mp (Yg as (x/2) hb)))
lemma Y8:∀ (ms:LF) (x:Nat) (b:Fin 12),
 b∈Z3L ms x↔∃ i:Fin ms.length,x.testBit i.val=true∧ms.get i=b
 | [],_,b=>by simp[Z3L]
 | a :: as,x,b=>by
  dsimp[Z3L]
  have hbit0:x.testBit 0=true↔x % 2=1:=by
   rw[testBit_zero];cases qn x with
   | inl h=>simp[h]
   | inr h=>simp[h]
  constructor
  · intro hb
    split_ifs at hb with hx
    · rcases qo.mp hb with rfl|hb'
      · exact ⟨⟨0,by simp⟩,hbit0.mpr hx,rfl⟩
      · obtain ⟨i,hi,heq⟩:=(Y8 as (x/2) b).mp hb';exact ⟨i.succ,(qm x i.val).symm ▸ hi,heq⟩
    · obtain ⟨i,hi,heq⟩:=(Y8 as (x/2) b).mp hb;exact ⟨i.succ,(qm x i.val).symm ▸ hi,heq⟩
  · rintro ⟨i,hi,rfl⟩
    refine Fin.cases ?_ ?_ i hi
    · intro h0;have hx:x % 2=1:=hbit0.mp h0;simp[hx]
    · intro j hj
      have v1:(x/2).testBit j.val=true:=(qm x j.val)▸ hj;have v0:as.get j∈Z3L as (x/2):=
       (Y8 as (x/2) (as.get j)).mpr ⟨j,v1,rfl⟩
      split_ifs
      · exact mem_insert_of_mem v0
      · exact v0
lemma Y9 (ms:LF) (hn:ms.Nodup) (x:Nat) (i:Fin ms.length):
 ms.get i∈Z3L ms x↔x.testBit i.val=true:=by
 rw[Y8];constructor
 · rintro ⟨j,hj,heq⟩
   have v0:j=i:=hn.get_inj_iff.mp heq;rwa[← v0]
 · intro hi;exact ⟨i,hi,rfl⟩
lemma ZH (ms:LF) (hn:ms.Nodup) {A:SF}
 (hA:A⊆ms.toFinset):Z3L ms (Z3M ms A)=A:=by
 ext a;constructor
 · intro ha;obtain ⟨i,hi,rfl⟩:=(Y8 ms _ a).mp ha;dsimp[Z3M] at hi;rw[ZZ] at hi;exact of_decide_eq_true hi
 · intro ha;have v0:a∈ms:=qM.mp (hA ha);obtain ⟨i,rfl⟩:=List.mem_iff_get.mp v0;rw[Y9 ms hn];dsimp[Z3M];rw[ZZ];exact decide_eq_true ha
lemma VK (ms:LF) (A:SF):
 Z3M ms A < 2 ^ ms.length:=
 Q1 _
lemma ZI (ms:LF) (hn:ms.Nodup) {x:Nat} (hx:x < 2 ^ ms.length):
 Z3M ms (Z3L ms x)=x:=by
 have v0:(fun i:Fin ms.length=>decide (ms.get i∈Z3L ms x))=
  (fun i:Fin ms.length=>x.testBit i.val):=by
  funext i;cases hb:x.testBit i.val
  · rw[decide_eq_false (mt (Y9 ms hn x i).mp (by simp[hb]))]
  · rw[decide_eq_true ((Y9 ms hn x i).mpr hb)]
 simpa[Z3M,List.get_eq_getElem] using congrArg Z3k v0|>.trans (Zt x hx)
lemma Q2 (ms:LF) (hn:ms.Nodup) {x y:Nat}
 (hx:x < 2 ^ ms.length) (hy:y < 2 ^ ms.length):
 Z3L ms x=Z3L ms y->x=y:=by
 intro h;have:=congrArg (Z3M ms) h;rwa[ZI ms hn hx,ZI ms hn hy] at this
lemma Q3 (ms:LF) (x y:Nat):
 Z3L ms (x|||y)=Z3L ms x∪Z3L ms y:=by
 ext a;simp only[mem_union,Y8,Nat.testBit_or,qOr];constructor
 · rintro ⟨i,hi|hi,rfl⟩
   · left;exact ⟨i,hi,rfl⟩
   · right;exact ⟨i,hi,rfl⟩
 · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
   · exact ⟨i,Or.inl hi,rfl⟩
   · exact ⟨i,Or.inr hi,rfl⟩
lemma Xr (ms:LF):Z3L ms 0=∅:=by ext a;simp[Y8]
lemma Xs:∀ (ms:LF),ms.Nodup->∀ (x:Nat),
 (Z3L ms x).card=Z5o ms.length x
 | [],_,_=>by simp[Z3L,Z5o]
 | a :: as,hn,x=>by
  rw[q4] at hn;have ih:=Xs as hn.2 (x/2);have v0:a∉Z3L as (x/2):=fun h=>
   hn.1 (qM.mp (Yg as (x/2) h))
  dsimp[Z3L,Z5o]
  split_ifs with hx
  · rw[card_insert_of_notMem v0,ih,hx];omega
  · have h0:x % 2=0:=by omega
    rw[ih,h0,zero_add]
lemma Q4 (wf:WF):∀ (ms:LF),ms.Nodup->∀ (x:Nat),
 (∑ i∈Z3L ms x,wf i)=Z5f (ms.map wf) x:=by
 intro ms hn;induction ms with
 | nil=>intro x;simp[Z3L,Z5f]
 | cons a as ih=>
  intro x;rw[q4] at hn;have v0:a∉Z3L as (x/2):=fun h=>
   hn.1 (qM.mp (Yg as (x/2) h))
  dsimp[Z3L]
  split_ifs with hx
  · rw[sum_insert v0,ih hn.2 (x/2)];simp[Z5f,hx]
  · simp[Z5f,hx,ih hn.2 (x/2)]
def Q5 (fuel t:Nat):Nat:=
 match fuel with
 | 0=>0
 | fuel+1=>if beq t 0 then 0 else 1+Q5 fuel (sr t 1)
def Z3n (n:Nat):Nat:=
 if n≤ 1 then 1 else Q5 16 (n-1)
def Z1J:LN->Nat->Nat
 | [],_=>0
 | i :: is,g=>(if g % 2=1 then 2 ^ i else 0)|||Z1J is (g/2)
def Z3o:LN->Nat->Nat
 | _,0=>0
 | [],_=>0
 | p :: ps,g=>
  let rest:=Z3o ps (sr g 1)
  match land g 1 with
  | 0=>rest
  | _+1=>p+rest
lemma Z3o_eq_orig:∀ (ps:LN) (g:Nat),
 Z3o ps g=match ps with|[]=>0|p :: ps'=>(if g % 2==1 then p else 0)+Z3o ps' (g/2)
 | [],0=>rfl
 | [],g+1=>rfl
 | p :: ps,0=>by simp[Z3o]
 | p :: ps,g+1=>by
  change (let rest:=Z3o ps ((g+1)>>> 1)
   match (g+1)&&& 1 with|0=>rest|_ + 1=>p+rest)=_
  rw[qSr,pow_one,and_one_is_mod]
  cases h:(g+1)% 2 with
  | zero=>simp
  | succ k=>
   have hk:k=0:=by have:=mod_lt (g+1) (by omega:0 < 2);omega
   subst hk;simp
def bO:Nat->Nat->Nat->LN
 | 0,_,_=>[]
 | _+1,_,0=>[]
 | fuel+1,i,m+1=>if beq (land (m+1) 1) 1 then i :: bO fuel (i+1) (sr (m+1) 1) else bO fuel (i+1) (sr (m+1) 1)
def Z1K (n m:Nat):LN:=bO n 0 m
lemma Z8:∀ (is:LN) (x a:Nat),
 (Z1J is x).testBit a=true->a∈is
 | [],_,a,ha=>by simp[Z1J] at ha
 | i :: is,x,a,ha=>by
  dsimp[Z1J] at ha;rw[Nat.testBit_or,qOr] at ha;rcases ha with h1|h2
  · split_ifs at h1
    · rw[qk] at h1;exact (of_decide_eq_true h1)▸ qG
    · simp at h1
  · exact qO i (Z8 is (x/2) a h2)
lemma Z3:∀ (is:LN),is.Nodup->∀ (x:Nat),
 Z3o (is.map (fun i=>2 ^ i)) x=Z1J is x
 | [],_,x=>by rw[List.map_nil,Z3o_eq_orig];simp[Z1J]
 | i :: is,hnd,x=>by
  rw[q4] at hnd;have ih:=Z3 is hnd.2 (x/2);rw[List.map_cons,Z3o_eq_orig];dsimp[Z1J];rw[ih];by_cases hm:x % 2=1
  · simp only[hm,qBs,↓reduceIte]
    have v0:(Z1J is (x/2)).testBit i=false:=by
     cases htb:(Z1J is (x/2)).testBit i
     · rfl
     · exact False.elim (hnd.1 (Z8 is (x/2) i htb))
    rw[Nat.add_comm];apply q8;intro a;rw[ZF i _ a v0,Nat.testBit_or,qk];simp[eq_comm]
  · simp[hm,beq_false_of_ne hm]
lemma Q6 (f:Fin 12->Fin 12):∀ (ms:LF) (x:Nat),
 Z3L (ms.map f) x=(Z3L ms x).image f
 | [],_=>by simp[Z3L]
 | a :: as,x=>by
  rw[List.map_cons];dsimp[Z3L];split_ifs
  · rw[image_insert,Q6 f as (x/2)]
  · exact Q6 f as (x/2)
lemma Xu (ms:LF) {i:Nat} (hi:i < ms.length):
 Z3L ms (2 ^ i)={ms.get ⟨i,hi⟩}:=by
 ext a;rw[Y8,qb];constructor
 · rintro ⟨j,hj,rfl⟩
   rw[qk] at hj;have v1:i=j.val:=of_decide_eq_true hj;have v0:(⟨i,hi⟩:Fin ms.length)=j:=Fin.ext v1;rw[← v0]
 · intro ha;subst ha;refine ⟨⟨i,hi⟩,?_,rfl⟩;simp
lemma Zu (ms:LF):
 ∀ (idxs:LN),(∀ i∈idxs,i < ms.length)->∀ (g:Nat),
  Z3L (idxs.map (fun i=>ms.getD i 0)) g=Z3L ms (Z1J idxs g)
 | [],_,g=>by simp[Z3L,Z1J,Xr]
 | i :: is,hlt,g=>by
  have hi:i < ms.length:=hlt i qG;have v1:∀ j∈is,j < ms.length:=fun j hj=>hlt j (qO i hj);have ih:=Zu ms is v1 (g/2)
  have v0:ms.getD i 0=ms.get ⟨i,hi⟩:=by simp[getD_eq_getElem?_getD,hi]
  rw[List.map_cons];dsimp[Z3L,Z1J];rw[Q3,← ih]
  split_ifs with hg
  · rw[v0,Xu ms hi,insert_eq]
  · rw[Xr,empty_union]
lemma Z_ (ms ks:LF):∀ (g:Nat),g < 2 ^ ms.length->
 Z3L (ms++ks) g=Z3L ms g
 | g,hg=>by
  induction ms generalizing g with
  | nil=>simp at hg;subst hg;simp[Xr]
  | cons a as ih=>
   have v0:g/2 < 2 ^ as.length:=by
    dsimp at hg;rw[qW,qY] at hg;exact div_lt_of_lt_mul hg
   dsimp only[List.cons_append,Z3L];split_ifs
   · rw[ih (g/2) v0]
   · exact ih (g/2) v0
lemma Yh (ms ks:LF) (x:Nat):
 Z3L (ms++ks) x=Z3L ms x∪Z3L ks (x/2 ^ ms.length):=by
 induction ms generalizing x with
 | nil=>simp[Z3L]
 | cons a as ih=>
  dsimp only[List.cons_append,Z3L]
  have v0:x/2/2 ^ as.length=x/2 ^ (as.length+1):=by rw[Nat.div_div_eq_div_mul,qY,← qW]
  split_ifs
  · rw[ih (x/2),v0,insert_union,List.length_cons]
  · rw[ih (x/2),v0,List.length_cons]
lemma Xv (ks:LF):
 Z3L ks (2 ^ ks.length-1)=ks.toFinset:=by
 induction ks with
 | nil=>simp[Z3L]
 | cons a as ih=>
  have hp:1≤ 2 ^ as.length:=Nat.one_le_pow _ _ (by omega)
  have v1:(2 ^ (as.length+1)-1)% 2=1:=by
   rw[qW,qY];omega
  have v0:(2 ^ (as.length+1)-1)/2=2 ^ as.length-1:=by
   rw[qW,qY];omega
  dsimp[Z3L];rw[if_pos v1,v0,ih,List.toFinset_cons]
lemma Z9:∀ (i n m x:Nat),i < n->
 (x+m*2 ^ n).testBit i=x.testBit i
 | 0,n+1,m,x,_=>by
  simp only[testBit_zero];rw[qW,← Nat.mul_assoc,Nat.add_mul_mod_self_right]
 | i+1,n+1,m,x,hi=>by
  rw[qm,qm];rw[qW,← Nat.mul_assoc,Nat.add_mul_div_right _ _ (by omega)];exact Z9 i n m (x/2) (by omega)
lemma Zv (ms ks:LF) {x:Nat} (hx:x < 2 ^ ms.length):
 Z3L (ms++ks) (x+(2 ^ ks.length-1)*2 ^ ms.length)=
  Z3L ms x∪ks.toFinset:=by
 rw[Yh]
 have h1:Z3L ms (x+(2 ^ ks.length-1)*2 ^ ms.length)=Z3L ms x:=by
  ext b;simp only[Y8]
  constructor<;>rintro ⟨i,hi,rfl⟩<;>refine ⟨i,?_,rfl⟩
  · rw[Z9 _ _ _ _ i.isLt] at hi;exact hi
  · rw[Z9 _ _ _ _ i.isLt];exact hi
 have h2:(x+(2 ^ ks.length-1)*2 ^ ms.length)/2 ^ ms.length=2 ^ ks.length-1:=by rw[Nat.add_mul_div_right _ _ (two_pow_pos _),Nat.div_eq_of_lt hx,zero_add]
 rw[h1,h2,Xv]
lemma ZJ {ms ks:LF} (hn:(ms++ks).Nodup) {x:Nat}
 (hx:x < 2 ^ ms.length):
 (Z3L (ms++ks) (x+(2 ^ ks.length-1)*2 ^ ms.length)).card=
  ks.length+(Z3L ms x).card:=by
 rw[Zv ms ks hx]
 have hd:Disjoint (Z3L ms x) ks.toFinset:=by
  rw[disjoint_left];intro a ham hak;have h1:a∈ms:=qM.mp (Yg ms x ham);have h2:a∈ks:=qM.mp hak;rw[qV] at hn;exact hn.2.2 a h1 a h2 rfl
 rw[qCu hd,qT (qV.mp hn).2.1,
  add_comm]
structure bS where
 words:LN
 w9:Nat
 l9:Nat
 cWd:Nat
 bLf:Nat
def bS.init:LN->bS
 | []=>⟨[],0,0,0,0⟩
 | w :: ws=>⟨ws,sr w 60,1860,land w 0xfffffffffffffff,60⟩
def bS.rB1 (bs:bS):Nat × bS:=
 if ble 1 bs.bLf then
  (land bs.cWd 1,⟨bs.words,bs.w9,bs.l9,sr bs.cWd 1,bs.bLf-1⟩)
 else if ble 1 bs.l9 then
  let c:=land bs.w9 0xfffffffffffffff
  (land c 1,⟨bs.words,sr bs.w9 60,bs.l9-60,sr c 1,59⟩)
 else
  match bs.words with
  | w :: ws=>
   let c:=land w 0xfffffffffffffff
   (land c 1,⟨ws,sr w 60,1860,sr c 1,59⟩)
  | []=>(0,⟨[],0,0,0,0⟩)
def bS.rB:Nat->bS->Nat × bS
 | 0,bs=>(0,bs)
 | n+1,bs=>
  let k:=n+1
  if ble k bs.bLf then
   let p:=sl 1 k
   (land bs.cWd (p-1),⟨bs.words,bs.w9,bs.l9,sr bs.cWd k,bs.bLf-k⟩)
  else
   let (b,bs1):=bs.rB1;let (rest,bs2):=rB n bs1
   (b+2*rest,bs2)
def Z3p:Nat->Nat->LN
 | 0,_=>[]
 | r+1,c=>(land c 7):: Z3p r (sr c 3)
def Z3N:LF->Fin 12->Option Nat
 | [],_=>none
 | m :: ms,a=>if a=m then some 0 else (Z3N ms a).map (·+1)
lemma Xw:∀ (ms:LF) (a:Fin 12),
 Z3N ms a=none↔a∉ms
 | [],_=>by simp[Z3N]
 | m :: ms,a=>by
  dsimp[Z3N]
  split_ifs with h
  · subst h;simp
  · simp[Xw ms a,h]
lemma Q7:∀ (ms:LF),ms.Nodup->∀ (i:Nat) (hi:i < ms.length),
 Z3N ms ms[i]=some i
 | [],_,_,hi=>by simp at hi
 | m :: ms,hn,0,_=>by simp[Z3N]
 | m :: ms,hn,i+1,hi=>by
  rw[q4] at hn;dsimp[Z3N]
  have v0:i < ms.length:=by simpa using hi
  have v1:ms[i]≠m:=fun h=>hn.1 (h ▸ qd v0);rw[if_neg v1,Q7 ms hn.2 i v0];rfl
def Z4r (ms:LF) (p:LN) (a:Fin 12):Fin 12:=
 match Z3N ms a with
 | none=>a
 | some i=>ms.getD (p.getD i 0) 0
def Z3O (r:Nat) (p:LN):Bool:=
 p.length==r&&p.Nodup&&p.all (· < r)
lemma Xx (ms:LF) (p:LN) {a:Fin 12} (ha:a∉ms):
 Z4r ms p a=a:=by
 rw[Z4r,(Xw ms a).mpr ha]
lemma Q8 (ms:LF) (hn:ms.Nodup) (p:LN)
 (hpLen:p.length=ms.length) (hpLt:∀ j∈p,j < ms.length)
 {a:Fin 12} (ha:a∈ms):
 ∃ i:Fin ms.length,ms[i.val]=a∧
  ∃ hpi:p.getD i.val 0 < ms.length,Z4r ms p a=ms[p.getD i.val 0]'hpi:=by
 obtain ⟨i,rfl⟩:=List.mem_iff_get.mp ha
 have hi:i.val < p.length:=by rw[hpLen];exact i.isLt
 have v2:p.getD i.val 0∈p:=by
  rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,qt];exact qd hi
 have v0:p.getD i.val 0 < ms.length:=hpLt _ v2;refine ⟨i,rfl,v0,?_⟩;have v1:Z3N ms ms[i.val]=some i.val:=Q7 ms hn i.val i.isLt;simp only[Z4r,List.get_eq_getElem,v1];rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem v0,qt]
lemma Z1L (ms:LF) (hn:ms.Nodup) (p:LN)
 (hnp:p.Nodup) (hpLen:p.length=ms.length) (hpLt:∀ j∈p,j < ms.length):
 Function.Injective (Z4r ms p):=by
 intro a b hab
 by_cases ha:a∈ms<;>by_cases hb:b∈ms
 · obtain ⟨ia,haeq,hpia,hea⟩:=Q8 ms hn p hpLen hpLt ha
   obtain ⟨ib,hbeq,hpib,heb⟩:=Q8 ms hn p hpLen hpLt hb;rw[hea,heb] at hab;have v0:p.getD ia.val 0=p.getD ib.val 0:=
    Fin.val_eq_of_eq ((qN.mp hn) (a₁:=⟨p.getD ia.val 0,hpia⟩)
     (a₂:=⟨p.getD ib.val 0,hpib⟩) hab)
   have v2:ia.val < p.length:=by rw[hpLen];exact ia.isLt
   have v1:ib.val < p.length:=by rw[hpLen];exact ib.isLt
   rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem v2,qt,
    getD_eq_getElem?_getD,List.getElem?_eq_getElem v1,qt] at v0
   have v4:(⟨ia.val,v2⟩:Fin p.length)=⟨ib.val,v1⟩:=
    (qN.mp hnp) v0
   have v3:ia=ib:=Fin.ext (congrArg (Fin.val:Fin p.length->Nat) v4);subst v3;rw[← haeq,← hbeq]
 · obtain ⟨_,_,hpia,hea⟩:=Q8 ms hn p hpLen hpLt ha;rw[hea,Xx ms p hb] at hab;exact False.elim (hb (hab ▸ qd hpia))
 · obtain ⟨_,_,hpib,heb⟩:=Q8 ms hn p hpLen hpLt hb;rw[Xx ms p ha,heb] at hab;exact False.elim (ha (hab.symm ▸ qd hpib))
 · rw[Xx ms p ha,Xx ms p hb] at hab;exact hab
noncomputable def Z3P (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true):Equiv.Perm (Fin 12):=
 have h1:p.length=ms.length:=by
  simp only[Z3O,qA,qBi] at hv;exact hv.1.1
 have h2:p.Nodup:=by
  simp only[Z3O,qA,qD] at hv;exact hv.1.2
 have h3:∀ j∈p,j < ms.length:=by
  simp only[Z3O,qA,qE,qD] at hv;exact hv.2
 Equiv.ofBijective (Z4r ms p)
  ((Fintype.bijective_iff_injective_and_card (Z4r ms p)).mpr
   ⟨Z1L ms hn p h2 h1 h3,rfl⟩)
lemma Q9 (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true):
 ms.map (Z3P ms hn p hv)=p.map (fun j=>ms.getD j 0):=by
 have h1:p.length=ms.length:=by
  simp only[Z3O,qA,qBi] at hv;exact hv.1.1
 apply List.ext_getElem (by simp[h1]);intro k hk1 hk2
 have v1:k < ms.length:=by simpa using hk1
 have v2:k < p.length:=by simpa[h1] using hk1
 simp only[ql];have v0:Z3N ms ms[k]=some k:=Q7 ms hn k v1;change Z4r ms p ms[k]=ms.getD p[k] 0;simp[Z4r,v0,getD_eq_getElem?_getD,v2]
lemma ZK (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true) (x:Nat):
 (Z3L ms x).image (Z3P ms hn p hv)=Z3L ms (Z1J p x):=by
 have h3:∀ j∈p,j < ms.length:=by
  simp only[Z3O,qA,qE,qD] at hv;exact hv.2
 rw[← Q6,Q9 ms hn p hv,Zu ms p h3]
lemma Ya (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true) {a:Fin 12} (ha:a∉ms):
 Z3P ms hn p hv a=a:=
 Xx ms p ha
def Z3q (ws p:LN):Bool:=
 (List.range ws.length).all (fun i=>ws.getD i 0==ws.getD (p.getD i 0) 0)
lemma Yi (ms:LF) (hn:ms.Nodup) (wf:WF)
 (p:LN) (hv:Z3O ms.length p=true)
 (hw:Z3q (ms.map wf) p=true):
 ∀ a:Fin 12,wf (Z3P ms hn p hv a)=wf a:=by
 have h1:p.length=ms.length:=by
  simp only[Z3O,qA,qBi] at hv;exact hv.1.1
 have h3:∀ j∈p,j < ms.length:=by
  simp only[Z3O,qA,qE,qD] at hv;exact hv.2
 intro a;by_cases ha:a∈ms
 · obtain ⟨i,haeq,hpi,hea⟩:=Q8 ms hn p h1 h3 ha
   have v0:i.val < (ms.map wf).length:=by simp
   have v2:p.getD i.val 0 < (ms.map wf).length:=by simpa[getD_eq_getElem?_getD] using hpi
   simp only[Z3q,qE,qR,qBi] at hw;have v1:=hw i.val v0;rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem v0,qt,
    getD_eq_getElem?_getD,List.getElem?_eq_getElem v2,qt,
    ql,ql] at v1
   have v3:Z3P ms hn p hv a=ms[p.getD i.val 0]'hpi:=hea;rw[v3,← haeq,v1]
 · rw[Ya ms hn p hv ha]
def Z4Y:Nat->Nat
 | 1=>5|2=>6|3=>6|4=>5|5=>6|6=>7|7=>6|8=>7
 | 9=>6|10=>7|11=>6|12=>6|13=>5|14=>7|16=>5|17=>6
 | 18=>4|20=>6|22=>5|24=>7|25=>3|26=>6|27=>6|28=>5
 | 29=>6|30=>5|31=>6|32=>4|_=>0
def Z3Q:Nat->LN
 | 1=>[7,11,23]|2=>[7,57,58,60]|3=>[7,15,23,56]|4=>[7,25]
 | 5=>[7,57,58]|6=>[7,15,23,39,71]|7=>[15,23,27,39,43,51]
 | 8=>[15,23,39,71]|9=>[7,15,23,39]|10=>[7,15,23,104]
 | 11=>[7,15,56]|12=>[15,23,39]|13=>[7,27,29]|14=>[7,121,122,124]
 | 16=>[15,23,27]|17=>[7,56]|18=>[7,11]|20=>[7,57]
 | 22=>[7,27]|24=>[7,120]|25=>[7]|26=>[15,23,47]
 | 27=>[15,31,47]|28=>[15,23]|29=>[31,47]|30=>[15,31]
 | 31=>[15,51]|32=>[15]|_=>[]
def Z5g (F:SS):Prop:=
 ∃ a∈F,∃ b∈F,∃ c∈F,a≠b∧a≠c∧b≠c∧
  a.card=3∧b.card=3∧c.card=3∧(a∪b∪c).card≤ 5
def Z5h (F:SS):Prop:=
 ∃ a∈F,∃ b∈F,∃ c∈F,∃ d∈F,
  a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d∧
  a.card=3∧b.card=3∧c.card=3∧d.card=3∧(a∪b∪c∪d).card≤ 6
def Z5s (t:Nat) (F:SS):Prop:=
 Z4Y t≠0∧∃ ms:LF,ms.Nodup∧ms.length=Z4Y t∧
  ∀ g∈Z3Q t,Z3L ms g∈F
def Z3r (t:Nat) (F:SS):Prop:=
 if t=34 then Z5g F else if t=35 then Z5h F else Z5s t F
lemma Z1M (e:Equiv.Perm (Fin 12)) {F:SS}:
 Z5g (F.image (Finset.image e))->Z5g F:=by
 rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ha3,hb3,hc3,hu⟩;obtain ⟨a',ha',rfl⟩:=qI.mp ha;obtain ⟨b',hb',rfl⟩:=qI.mp hb;obtain ⟨c',hc',rfl⟩:=qI.mp hc;refine ⟨a',ha',b',hb',c',hc',fun h=>hab (by rw[h]),fun h=>hac (by rw[h]),
  fun h=>hbc (by rw[h]),?_,?_,?_,?_⟩
 · simpa[qK _ e.injective] using ha3
 · simpa[qK _ e.injective] using hb3
 · simpa[qK _ e.injective] using hc3
 · have v0:(a'.image e∪b'.image e∪c'.image e)=(a'∪b'∪c').image e:=by
    simp[image_union]
   rwa[v0,qK _ e.injective] at hu
lemma Z1N (e:Equiv.Perm (Fin 12)) {F:SS}:
 Z5h (F.image (Finset.image e))->Z5h F:=by
 rintro ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,ha3,hb3,hc3,hd3,hu⟩;obtain ⟨a',ha',rfl⟩:=qI.mp ha;obtain ⟨b',hb',rfl⟩:=qI.mp hb;obtain ⟨c',hc',rfl⟩:=qI.mp hc;obtain ⟨d',hd',rfl⟩:=qI.mp hd;refine ⟨a',ha',b',hb',c',hc',d',hd',fun h=>hab (by rw[h]),fun h=>hac (by rw[h]),
  fun h=>had (by rw[h]),fun h=>hbc (by rw[h]),fun h=>hbd (by rw[h]),
  fun h=>hcd (by rw[h]),?_,?_,?_,?_,?_⟩
 · simpa[qK _ e.injective] using ha3
 · simpa[qK _ e.injective] using hb3
 · simpa[qK _ e.injective] using hc3
 · simpa[qK _ e.injective] using hd3
 · have v0:(a'.image e∪b'.image e∪c'.image e∪d'.image e)=(a'∪b'∪c'∪d').image e:=by
    simp[image_union]
   rwa[v0,qK _ e.injective] at hu
lemma Z3s (e:Equiv.Perm (Fin 12)) {t:Nat} {F:SS}:
 Z5s t (F.image (Finset.image e))->Z5s t F:=by
 rintro ⟨hrt,ms,hn,hlen,hg⟩;refine ⟨hrt,ms.map e.symm,hn.map e.symm.injective,by simpa using hlen,?_⟩;intro g hgg;obtain ⟨X,hXF,hXeq⟩:=qI.mp (hg g hgg);rw[Q6,← hXeq]
 have v0:(X.image e).image e.symm=X:=by ext x;simp
 rwa[v0]
lemma Yj (e:Equiv.Perm (Fin 12)) {t:Nat} {F:SS}:
 Z3r t (F.image (Finset.image e))->Z3r t F:=by
 dsimp[Z3r];split_ifs
 · exact Z1M e
 · exact Z1N e
 · exact Z3s e
def Z3R (n t:Nat) (ws:LN):LN:=
 let v0:=Z4X n;let v1:=Z5r n;let v2:=Z5p
 match t,ws with
 | 1,[w0,w1,w2]=>
  Z1K n (v1 w0 w1)++Z1K n (v0 w0 w1)++
   Z1K n (v0 w1 w0)++Z1K n (v0 w2 (v2 w0 w1))
 | 2,[w0,w1,w2,w3]=>
  Z1K n (v1 w0 w1)++Z1K n (v1 w0 w2)++
   Z1K n (v1 w0 w3)++Z1K n (v0 w1 w0)
 | 3,[w0,w1,w2,w3]=>
  let d1:=v0 w1 w0;let d2:=v0 w2 w0
  Z1K n w0++Z1K n d1++Z1K n d2++Z1K n (v0 w3 (v2 d1 d2))
 | 4,[w0,w1]=>
  let p:=v1 w0 w1
  Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 5,[w0,w1,w2]=>
  let p1:=v1 w0 w1;let p2:=v1 w0 w2
  Z1K n p1++Z1K n p2++Z1K n (v0 w0 (v2 p1 p2))++Z1K n (v0 w1 p1)
 | 6,[w0,w1,w2,w3,w4]=>
  Z1K n w0++Z1K n (v0 w1 w0)++Z1K n (v0 w2 w0)++
   Z1K n (v0 w3 w0)++Z1K n (v0 w4 w0)
 | 7,w0 :: w1 :: _=>
  let p:=v1 w0 w1;let u:=v2 w0 w1
  Z1K n p++Z1K n (v0 u p)
 | 8,[w0,w1,w2,w3]=>
  let tl:=v1 w0 w1
  Z1K n tl++Z1K n (v0 w0 tl)++Z1K n (v0 w1 tl)++
   Z1K n (v0 w2 tl)++Z1K n (v0 w3 tl)
 | 9,[w0,w1,w2,w3]=>Z1K n w0++Z1K n (v0 w1 w0)++Z1K n (v0 w2 w0)++Z1K n (v0 w3 w0)
 | 10,[w0,w1,w2,w3]=>
  let d1:=v0 w1 w0;let d2:=v0 w2 w0
  Z1K n w0++Z1K n d1++Z1K n d2++Z1K n (v0 w3 d1)
 | 11,[w0,w1,w2]=>
  let d:=v0 w1 w0
  Z1K n w0++Z1K n d++Z1K n (v0 w2 d)
 | 12,[w0,w1,w2]=>
  let tl:=v1 w0 w1
  Z1K n tl++Z1K n (v0 w0 tl)++Z1K n (v0 w1 tl)++Z1K n (v0 w2 tl)
 | 13,[w0,w1,w2]=>
  let p:=v1 (v1 w0 w1) w2
  Z1K n p++Z1K n (v0 (v1 w0 w1) p)++Z1K n (v0 (v1 w0 w2) p)++
   Z1K n (v0 w1 (v1 w0 w1))
 | 14,[w0,w1,w2,w3]=>
  Z1K n (v1 w0 w1)++Z1K n (v1 w0 w2)++Z1K n (v1 w0 w3)++
   Z1K n (v0 w1 w0)
 | 16,[w0,w1,w2]=>
  let u:=v2 w0 w1;let c:=v1 (v1 w0 w1) w2
  Z1K n c++Z1K n (v0 u w2)++Z1K n (v0 u w1)++Z1K n (v0 u w0)
 | 17,[w0,w1]=>Z1K n w0++Z1K n w1
 | 18,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 20,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 22,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 24,[w0,w1]=>Z1K n w0++Z1K n w1
 | 25,[w0]=>Z1K n w0
 | 26,[w0,w1,w2]=>
  let p:=v1 w0 w1
  Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)++Z1K n (v0 w2 w0)
 | 27,[w0,w1,w2]=>Z1K n w0++Z1K n (v0 w1 w0)++Z1K n (v0 w2 w0)
 | 28,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 29,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 30,[w0,w1]=>Z1K n w0++Z1K n (v0 w1 w0)
 | 31,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 32,[w0]=>Z1K n w0
 | _,_=>[]
def Yk (n rj:Nat) (idxs ws gS:LN):Bool:=
 rj != 0&&idxs.length==rj&&idxs.Nodup&&idxs.all (· < n)&&
  gS.all (fun g=>ws.contains (Z1J idxs g))
def Z3t (r k:Nat) (gS Gs:LN) (idx:Nat):Option Nat:=
 if idx < gS.length then gS[idx]?
 else (Gs[idx-gS.length]?).map (fun a=>a+(2 ^ k-1)*2 ^ r)
def Z1O (r k:Nat) (gS Gs:LN):LN->Option (LN)
 | []=>some []
 | idx :: rest=>
  match Z3t r k gS Gs idx,Z1O r k gS Gs rest with
  | some w,some ws=>some (w :: ws)
  | _,_=>none
def VL (r k mS:Nat) (gS Gs:LN) (t:Nat) (wi:LN):Bool:=
 if t==0 then
  match wi with
  | [idx]=>
   if gS.length≤ idx then
    match Gs[idx-gS.length]? with
    | some a=>!(k==0&&a==0)&&k+Z5o r a < mS
    | none=>false
   else false
  | _=>false
 else
  match Z1O r k gS Gs wi with
  | none=>false
  | some ws=>
   let n:=r+k
   if t==34 then
    match ws with
    | [w0,w1,w2]=>
     w0 != w1&&w0 != w2&&w1 != w2&&
      Z5o n w0==3&&Z5o n w1==3&&Z5o n w2==3&&
      Z5o n (Z5p (Z5p w0 w1) w2)≤ 5
    | _=>false
   else if t==35 then
    match ws with
    | [w0,w1,w2,w3]=>
     w0 != w1&&w0 != w2&&w0 != w3&&w1 != w2&&w1 != w3&&w2 != w3&&
      Z5o n w0==3&&Z5o n w1==3&&Z5o n w2==3&&Z5o n w3==3&&
      Z5o n (Z5p (Z5p (Z5p w0 w1) w2) w3)≤ 6
    | _=>false
   else
    let v0:=Z3R n t ws
    Yk n (Z4Y t) v0 ws (Z3Q t)
lemma Yl {F:SS} {ms ks:LF}
 {gS Gs:LN}
 (hg_lt:∀ g∈gS,g < 2 ^ ms.length)
 (hgF:∀ g∈gS,Z3L ms g∈F)
 (hGs_lt:∀ a∈Gs,a < 2 ^ ms.length)
 (hGsF:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F)
 {idx w:Nat} (hlook:Z3t ms.length ks.length gS Gs idx=some w):
 w < 2 ^ (ms++ks).length∧Z3L (ms++ks) w∈F:=by
 dsimp[Z3t] at hlook;have v5:1≤ 2 ^ ks.length:=Nat.one_le_pow _ _ (by omega)
 have v0:2 ^ (ms++ks).length=2 ^ ms.length*2 ^ ks.length:=by simp[pow_add]
 split_ifs at hlook with hlt
 · have hg:w∈gS:=by
    have v4:=qd hlt;rw[List.getElem?_eq_getElem hlt,Option.some.injEq] at hlook;exact hlook ▸ v4
   have v1:=hg_lt w hg
   have v2:2 ^ ms.length≤ 2 ^ (ms++ks).length:=by
    rw[v0];exact Nat.le_mul_of_pos_right _ v5
   refine ⟨qLt v1 v2,?_⟩;rw[Z_ ms ks w v1];exact hgF w hg
 · cases hG:Gs[idx-gS.length]? with
   | none=>simp[hG] at hlook
   | some a=>
    simp only[hG,Option.map_some,Option.some.injEq] at hlook;have ha:a∈Gs:=mem_of_getElem? hG;have v3:=hGs_lt a ha;rw[← hlook];refine ⟨?_,?_⟩
    · rw[v0];have h1:a+(2 ^ ks.length-1)*2 ^ ms.length <
       2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length:=by omega
      have h2:2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length=
       2 ^ ms.length*2 ^ ks.length:=by
       calc 2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length
        = 1*2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length:=by rw[qZ]
        _=(1+(2 ^ ks.length-1))*2 ^ ms.length:=by rw[← Nat.add_mul]
        _=2 ^ ks.length*2 ^ ms.length:=by rw[show 1+(2 ^ ks.length-1)=2 ^ ks.length by omega]
        _=2 ^ ms.length*2 ^ ks.length:=qY _ _
      omega
    · rw[Zv ms ks v3];exact hGsF a ha
lemma Yb {F:SS} {ms ks:LF}
 {gS Gs:LN}
 (hg_lt:∀ g∈gS,g < 2 ^ ms.length)
 (hgF:∀ g∈gS,Z3L ms g∈F)
 (hGs_lt:∀ a∈Gs,a < 2 ^ ms.length)
 (hGsF:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F):
 ∀ {wi ws:LN},Z1O ms.length ks.length gS Gs wi=some ws->
  ∀ w∈ws,w < 2 ^ (ms++ks).length∧Z3L (ms++ks) w∈F
 | [],_,h=>by simp[Z1O] at h;subst h;intro w hw;simp at hw
 | idx :: rest,ws,h=>by
  dsimp[Z1O] at h;cases hl1:Z3t ms.length ks.length gS Gs idx with
  | none=>simp[hl1] at h
  | some w0=>
   cases hl2:Z1O ms.length ks.length gS Gs rest with
   | none=>simp[hl1,hl2] at h
   | some ws'=>
    simp only[hl1,hl2,Option.some.injEq] at h;subst h;intro w hw;rcases qC.mp hw with rfl|hw'
    · exact Yl hg_lt hgF hGs_lt hGsF hl1
    · exact Yb hg_lt hgF hGs_lt hGsF hl2 w hw'
lemma Zj {l:LF} (hn:l.Nodup):l.length≤ 12:=by have h1:=qT hn;have h2:l.toFinset.card≤ Fintype.card (Fin 12):=card_le_univ _;simpa using h1 ▸ h2
lemma Y0 {F:SS} {ms ks:LF}
 (hn:(ms++ks).Nodup) {gS Gs:LN} {mS t:Nat} {wi:LN}
 (hg_lt:∀ g∈gS,g < 2 ^ ms.length)
 (hgF:∀ g∈gS,Z3L ms g∈F)
 (hGs_lt:∀ a∈Gs,a < 2 ^ ms.length)
 (hGsF:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F)
 (hlow:∀ X∈F,X.Nonempty->mS≤ X.card)
 (jA:VL ms.length ks.length mS gS Gs t wi=true):
 t≠0∧Z3r t F:=by
 have v7:ms.Nodup:=(qV.mp hn).1
 have v1:2 ^ (ms++ks).length≤ 4096:=by
  have hle:=Zj hn;simpa using qPl (by omega:0 < 2) hle
 by_cases ht0:t=0
 · subst ht0;exfalso;simp only[VL,qBs,↓reduceIte] at jA
   rcases wi with _|⟨idx,_|_⟩<;>simp at jA
   have ⟨_,jA'⟩:=jA;cases hG:Gs[idx-gS.length]? with
   | none=>simp[hG] at jA'
   | some a=>
    simp only[hG,qA,qOr,Bool.not_eq_true',
     beq_eq_false_iff_ne,ne_eq,qD] at jA'
    have ha:a∈Gs:=mem_of_getElem? hG;have v9:a < 2 ^ ms.length:=hGs_lt a ha;have hXF:Z3L ms a∪ks.toFinset∈F:=hGsF a ha
    have v8:(Z3L ms a∪ks.toFinset).card=ks.length+Z5o ms.length a:=by
     have:=ZJ hn v9;rw[Zv ms ks v9] at this;simpa[Xs ms v7 a] using this
    have hne:(Z3L ms a∪ks.toFinset).Nonempty:=by
     by_cases hk0:ks.length=0
     · have ha0:a≠0:=by
        rcases jA'.1 with h|h;exact False.elim (h hk0);exact h
       rw[← qr,v8,hk0,zero_add];rw[← Xs ms v7 a,qr,qNe];intro he;apply ha0;exact Q2 ms v7 v9 (two_pow_pos _) (he.trans (Xr ms).symm)
     · rw[← qr,v8];omega
    have hge:=hlow _ hXF hne;omega
 · refine ⟨ht0,?_⟩
   have htb:(t==0)=false:=beq_false_of_ne ht0;simp only[VL,htb,qFl,↓reduceIte] at jA;cases hlook:Z1O ms.length ks.length gS Gs wi with
   | none=>simp[hlook] at jA
   | some ws=>
    simp only[hlook] at jA;have hws:=Yb hg_lt hgF hGs_lt hGsF hlook;have v0:(ms++ks).length=ms.length+ks.length:=List.length_append;by_cases ht34:t=34
    · subst ht34;simp only[qBs,↓reduceIte] at jA
      rcases ws with _|⟨w0,_|⟨w1,_|⟨w2,_|_⟩⟩⟩<;>try (simp at jA;done)
      simp only[qA,bne_iff_ne,ne_eq,qBi,qD] at jA;have ⟨h0l,h0F⟩:=hws w0 (by simp);have ⟨h1l,h1F⟩:=hws w1 (by simp);have ⟨h2l,h2F⟩:=hws w2 (by simp);have v4:w0 < 4096:=qLt h0l v1;have v3:w1 < 4096:=qLt h1l v1;have v5:w2 < 4096:=qLt h2l v1;have v2:w0|||w1 < 4096:=q5 (n:=12) v4 v3
      have v6:Z5p (Z5p w0 w1) w2=w0|||w1|||w2:=by rw[Z1I v4 v3,Z1I v2 v5]
      refine (if_pos rfl).mpr ?_;refine ⟨Z3L (ms++ks) w0,h0F,Z3L (ms++ks) w1,h1F,
       Z3L (ms++ks) w2,h2F,?_,?_,?_,?_,?_,?_,?_⟩
      · intro heq;exact jA.1.1.1.1.1.1 (Q2 _ hn h0l h1l heq)
      · intro heq;exact jA.1.1.1.1.1.2 (Q2 _ hn h0l h2l heq)
      · intro heq;exact jA.1.1.1.1.2 (Q2 _ hn h1l h2l heq)
      · rw[Xs _ hn w0,v0];exact jA.1.1.1.2
      · rw[Xs _ hn w1,v0];exact jA.1.1.2
      · rw[Xs _ hn w2,v0];exact jA.1.2
      · rw[← Q3,← Q3,Xs _ hn,v0,← v6];exact jA.2
    · by_cases ht35:t=35
      · subst ht35;simp only[show (35==34)=false by decide,qFl,↓reduceIte,
         qBs] at jA
        rcases ws with _|⟨w0,_|⟨w1,_|⟨w2,_|⟨w3,_|_⟩⟩⟩⟩<;>try (simp at jA;done)
        simp only[qA,bne_iff_ne,ne_eq,qBi,qD] at jA;have ⟨h0l,h0F⟩:=hws w0 (by simp);have ⟨h1l,h1F⟩:=hws w1 (by simp);have ⟨h2l,h2F⟩:=hws w2 (by simp);have ⟨h3l,h3F⟩:=hws w3 (by simp);have v4:w0 < 4096:=qLt h0l v1;have v3:w1 < 4096:=qLt h1l v1;have v5:w2 < 4096:=qLt h2l v1;have v13:w3 < 4096:=qLt h3l v1;have v2:w0|||w1 < 4096:=q5 (n:=12) v4 v3;have v10:w0|||w1|||w2 < 4096:=q5 (n:=12) v2 v5
        have v6:Z5p (Z5p (Z5p w0 w1) w2) w3=w0|||w1|||w2|||w3:=by rw[Z1I v4 v3,Z1I v2 v5,Z1I v10 v13]
        rw[Z3r,if_neg (by omega),if_pos rfl];refine ⟨Z3L (ms++ks) w0,h0F,Z3L (ms++ks) w1,h1F,
         Z3L (ms++ks) w2,h2F,Z3L (ms++ks) w3,h3F,
         ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro heq;exact jA.1.1.1.1.1.1.1.1.1.1 (Q2 _ hn h0l h1l heq)
        · intro heq;exact jA.1.1.1.1.1.1.1.1.1.2 (Q2 _ hn h0l h2l heq)
        · intro heq;exact jA.1.1.1.1.1.1.1.1.2 (Q2 _ hn h0l h3l heq)
        · intro heq;exact jA.1.1.1.1.1.1.1.2 (Q2 _ hn h1l h2l heq)
        · intro heq;exact jA.1.1.1.1.1.1.2 (Q2 _ hn h1l h3l heq)
        · intro heq;exact jA.1.1.1.1.1.2 (Q2 _ hn h2l h3l heq)
        · rw[Xs _ hn w0,v0];exact jA.1.1.1.1.2
        · rw[Xs _ hn w1,v0];exact jA.1.1.1.2
        · rw[Xs _ hn w2,v0];exact jA.1.1.2
        · rw[Xs _ hn w3,v0];exact jA.1.2
        · rw[← Q3,← Q3,← Q3,Xs _ hn,
           v0,← v6]
          exact jA.2
      · have v16:(t==34)=false:=beq_false_of_ne ht34;have v19:(t==35)=false:=beq_false_of_ne ht35;simp only[v16,v19,qFl,↓reduceIte,Yk,
         qA,bne_iff_ne,ne_eq,qBi,qE,
         qD,qCm] at jA
        rw[Z3r,if_neg ht34,if_neg ht35];set idxs:=Z3R (ms.length+ks.length) t ws;have hlt:∀ i∈idxs,i < (ms++ks).length:=fun i hi=>v0 ▸ jA.1.2 i hi;let ms':=idxs.map (fun i=>(ms++ks).getD i 0)
        have v20:ms'.Nodup:=by
         rw[qN];intro a b hab
         have ha:a.val < idxs.length:=by simpa[ms'] using a.isLt
         have hb:b.val < idxs.length:=by simpa[ms'] using b.isLt
         have hai:idxs[a.val]< (ms++ks).length:=hlt _ (qd ha);have hbi:idxs[b.val]< (ms++ks).length:=hlt _ (qd hb);simp only[ms',ql,getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hai,List.getElem?_eq_getElem hbi,qt] at hab
         have v18:idxs[a.val]=idxs[b.val]:=
          Fin.val_eq_of_eq ((qN.mp hn)
           (a₁:=⟨idxs[a.val],hai⟩) (a₂:=⟨idxs[b.val],hbi⟩) hab)
         have v17:=Fin.val_eq_of_eq ((qN.mp jA.1.1.2)
          (a₁:=⟨a.val,ha⟩) (a₂:=⟨b.val,hb⟩) v18)
         exact Fin.ext v17
        refine ⟨jA.1.1.1.1,ms',v20,by simp[ms',jA.1.1.1.2],?_⟩;intro g hg;have v12:Z1J idxs g∈ws:=jA.2 g hg;rw[Zu (ms++ks) idxs hlt g];exact (hws _ v12).2
def Z4Z (k wo:Nat) (ws:LN) (x:Nat):Nat:=
 2*(k*wo+Z5f ws x)
structure Z4_ where
 G:Nat
 Gs:LN
 cP:Nat
 cC:Nat
 rM:Nat
 rS:Nat
lemma Z5o_zero:∀ n,Z5o n 0=0
 | 0=>rfl
 | n+1=>by simp[Z5o,Z5o_zero n]
lemma Z5f_zero:∀ ws,Z5f ws 0=0
 | []=>rfl
 | _ :: ws=>by simp[Z5f,Z5f_zero ws]
lemma Z5f_le_sum:∀ (ws:LN) (x:Nat),Z5f ws x≤ ws.sum
 | [],_=>by simp[Z5f]
 | w :: ws,x=>by have:=Z5f_le_sum ws (x/2);simp[Z5f];split_ifs<;>omega
def zOo:Nat->Nat->Nat
 | 0,_=>0
 | _+1,0=>0
 | n+1,x+1=>land (x+1) 1+zOo n (sr (x+1) 1)
lemma z5o:∀ n x,zOo n x=Z5o n x
 | 0,0=>rfl
 | 0,x+1=>rfl
 | n+1,0=>by simp[zOo,Z5o_zero]
 | n+1,x+1=>by
  dsimp[zOo,Z5o];rw[z5o n ((x+1)>>> 1)];rw[and_one_is_mod,qSr,pow_one]
def zFf:LN->Nat->Nat
 | [],_=>0
 | _ :: _,0=>0
 | w :: ws,x+1=>
  let r:=zFf ws (sr (x+1) 1)
  if beq (land (x+1) 1) 1 then w+r else r
lemma z5f:∀ ws x,zFf ws x=Z5f ws x
 | [],0=>rfl
 | [],x+1=>rfl
 | w :: ws,0=>by simp[zFf,Z5f_zero]
 | w :: ws,x+1=>by
  dsimp only[zFf,Z5f];rw[z5f ws _]
  have h1:sr (x+1) 1=(x+1)/2:=by change (x+1)>>> 1=_;rw[qSr,pow_one]
  have h2:land (x+1) 1=(x+1)% 2:=and_one_is_mod (x+1);rw[h1];simp only[h2]
  cases h:(x+1)% 2 with
  | zero=>rw[show beq 0 1=false from rfl];simp
  | succ k=>
   have hk:k=0:=by have:=mod_lt (x+1) (by omega:0 < 2);omega
   subst hk;rw[show beq 1 1=true from rfl];simp
def zZf (k wo:Nat) (ws:LN) (x:Nat):Nat:=2*(k*wo+zFf ws x)
lemma z4e (k wo:Nat) (ws:LN) (x:Nat):zZf k wo ws x=Z4Z k wo ws x:=by simp[zZf,Z4Z,z5f]
def mkPv (k wo:Nat) (ws:LN):Nat->Nat
 | 0=>0
 | n+1=>lor (mkPv k wo ws n) (sl (zZf k wo ws n) (sl n 4))
lemma mkPv_eq_rec (k wo:Nat) (ws:LN):∀ n:Nat,
 mkPv k wo ws n=Nat.rec 0 (fun m acc=>lor acc (sl (Z4Z k wo ws m) (16*m))) n
 | 0=>rfl
 | n+1=>by
  dsimp[mkPv];rw[mkPv_eq_rec k wo ws n,z4e];congr 2;change n <<< 4=16*n;rw[qSl];omega
lemma mPt (f:Nat->Nat) (hf:∀ i,f i < 65536):
 ∀ (n:Nat),(Nat.rec 0 (fun m acc=>lor acc (sl (f m) (16*m))) n:Nat)< 2 ^ (16*n):=by
 intro n;induction n with
 | zero=>simp
 | succ n ih=>
  dsimp;apply q5
  · exact qLt ih (qPl (by omega) (by omega))
  · change (f n)<<< (16*n)< 2 ^ (16*(n+1));rw[qSl,Nat.mul_add,pow_add,Nat.mul_one,qY (2 ^ (16*n)) (2 ^ 16)];exact Nat.mul_lt_mul_of_pos_right (hf n) (two_pow_pos _)
lemma mPL (f:Nat->Nat) (hf:∀ i,f i < 65536):
 ∀ (n u:Nat),u < n->
 let tab:=Nat.rec 0 (fun m acc=>lor acc (sl (f m) (16*m))) n
 land (sr tab (sl u 4)) 0xffff=f u:=by
 intro n;induction n with
 | zero=>intro u hu;omega
 | succ n ih=>
  intro u hu;apply q8;intro i;dsimp;change (((Nat.rec 0 (fun m acc=>acc|||f m <<< (16*m)) n|||f n <<< (16*n))>>> (u <<< 4))&&& 0xffff).testBit i=(f u).testBit i;rw[testBit_land,testBit_shiftRight,testBit_lor,testBit_shiftLeft]
  have hshift:u <<< 4=16*u:=by rw[qSl];omega
  rw[hshift];by_cases hi:i < 16
  · have hmask:Nat.testBit 0xffff i=true:=by
     have:(0xffff:Nat)=2 ^ 16-1:=rfl
     rw[this,Nat.testBit_two_pow_sub_one];simp[hi]
    rw[hmask,Bool.and_true];rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hun|rfl
    · have hlt:¬ (16*n≤ 16*u+i):=by omega
      simp only[hlt,decide_false,Bool.false_and,Bool.or_false]
      have:=ih u hun;have tb:=congrArg (fun x=>Nat.testBit x i) this
      change ((Nat.rec 0 (fun m acc=>acc|||f m <<< (16*m)) n >>> (u <<< 4))&&& 0xffff).testBit i=(f u).testBit i at tb;simpa[testBit_land,testBit_shiftRight,hshift,hmask] using tb
    · have hprev:=mPt f hf u
      have hp1:(Nat.rec 0 (fun m acc=>acc|||f m <<< (16*m)) u:Nat).testBit (16*u+i)=false:=
       qg (qLt hprev (qPl (by omega) (by omega)))
      have hle:16*u≤ 16*u+i:=by omega
      simp[hp1,hle]
  · have h16:16≤ i:=by omega
    have hmask:Nat.testBit 0xffff i=false:=
     qg (qLt (by decide:0xffff < 2 ^ 16) (qPl (by omega) h16))
    have hfi:Nat.testBit (f u) i=false:=
     qg (qLt (hf u) ((by rfl:65536=2 ^ 16)▸ qPl (by omega) h16))
    simp[hmask,hfi]
def zO4 (r k wo:Nat) (ws:LN) (pV:Nat):Prop:=
 ∀ u < 2 ^ r,land (sr pV (sl u 4)) 0xffff=Z4Z k wo ws u
lemma mPo (r k wo:Nat) (ws:LN) (hlt:2*(k*wo+ws.sum)< 65536):
 zO4 r k wo ws (mkPv k wo ws (sl 1 r)):=by
 intro u hu;rw[mkPv_eq_rec];apply mPL (Z4Z k wo ws) (fun i=>by have:=Z5f_le_sum ws i;dsimp[Z4Z];omega)
 change u < 1 <<< r;rw[qSl,qZ];exact hu
def z5a (W pV:Nat) (s:Z4_) (u p:Nat):Z4_:=
 let pv:=land (sr pV (sl u 4)) 0xffff
 if beq (land s.rM p) 0 then ⟨lor s.G p,u :: s.Gs,s.cP+pv,s.cC+1,s.rM,s.rS⟩
 else ⟨lor s.G p,u :: s.Gs,s.cP+pv,s.cC+1,Nat.xor s.rM p,s.rS-(W-pv)⟩
def Z50 (W pV:Nat) (s:Z4_) (u:Nat):Z4_:=
 let p:=sl 1 u
 if beq (land s.G p) 0 then z5a W pV s u p else s
def Z4s (W pV:Nat) (x:Nat):LN->Z4_->Z4_
 | [],s=>s
 | y :: ys,s=>
  let u:=lor x y;let p:=sl 1 u
  if beq (land s.G p) 0 then Z4s W pV x ys (z5a W pV s u p)
  else Z4s W pV x ys s
lemma z4c (W pV x y:Nat) (ys:LN) (s:Z4_):
 Z4s W pV x (y :: ys) s=Z4s W pV x ys (Z50 W pV s (lor x y)):=by
 dsimp[Z4s,Z50];cases beq (land s.G (sl 1 (lor x y))) 0 <;> rfl
def Xy (W pV:Nat) (cg:LN) (s:Z4_) (x:Nat):Z4_:=
 let p:=sl 1 x
 if beq (land s.G p) 0 then
  let s0:=z5a W pV s x p;let s1:=Z4s W pV x cg s0
  Z4s W pV x s.Gs s1
 else s
def Z51 (W pV:Nat) (s:Z4_) (x:Nat):Z4_:=
 let p:=sl 1 x
 if beq (land s.rM p) 0 then s
 else
  let pv:=land (sr pV (sl x 4)) 0xffff
  ⟨s.G,s.Gs,s.cP,s.cC,Nat.xor s.rM p,s.rS-(W-pv)⟩
def Z4t (W pV:Nat):Z4_->LN->Z4_
 | s,[]=>s
 | s,x :: xs=>Z4t W pV (Z51 W pV s x) xs
def Z1P (gS cur:LN):LN:=
 let c1:=cur.foldl (fun acc z=>gS.foldl (fun acc2 g=>
  let u:=or7 z g;if acc2.contains u then acc2 else acc2++[u]) acc) cur
 c1.foldl (fun acc z=>c1.foldl (fun acc2 w=>
  let u:=or7 z w;if acc2.contains u then acc2 else acc2++[u]) acc) c1
def Z4u (gS:LN):LN:=
 let c0:=gS.foldl (fun acc g=>if acc.contains g then acc else acc++[g]) []
 Z1P gS (Z1P gS c0)
def Z4v (r:Nat) (gS cg:LN):Bool:=
 r≤ 7&&cg.all (· < 2 ^ r)&&gS.all (cg.contains ·)&&
  cg.all (fun a=>cg.all (fun b=>cg.contains (or7 a b)))
lemma VM {r:Nat} {gS cg:LN} (h:Z4v r gS cg=true):
 r≤ 7∧(∀ a∈cg,a < 2 ^ r)∧(∀ g∈gS,g∈cg)∧
  (∀ a∈cg,∀ b∈cg,(a|||b)∈cg):=by
 simp only[Z4v,qA,qD,qE,
  qCm] at h
 refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩;intro a ha b hb
 have v0:2 ^ r < 256:=by
  have:2 ^ r≤ 2 ^ 7:=qPl (by omega) h.1.1.1;omega
 have v1:a < 256:=lt_trans (h.1.1.2 a ha) v0;have v2:b < 256:=lt_trans (h.1.1.2 b hb) v0;simpa[Z3m v1 v2] using h.2 a ha b hb
structure Z4d (r k wo W:Nat) (ws:LN) (ms:LF)
 (H:SS) (es:LN) (rP:Nat->Bool)
 (s:Z4_):Prop where
 nd:s.Gs.Nodup
 lt:∀ a∈s.Gs,a < 2 ^ r
 bit:∀ a,s.G.testBit a=true↔a∈s.Gs
 memH:∀ a∈s.Gs,Z3L ms a∈H
 curP_eq:s.cP=(s.Gs.map (Z4Z k wo ws)).sum
 curCnt_eq:s.cC=s.Gs.length
 rem_lt:∀ a,s.rM.testBit a=true->a < 2 ^ r
 rem_spec:∀ a,s.rM.testBit a=true↔(rP a=true∧a∉s.Gs∧a∉es)
 rem_neg:∀ a,rP a=true->Z4Z k wo ws a < W
 remSum_eq:s.rS=
  ∑ a∈(Finset.range (2 ^ r)).filter (fun a=>s.rM.testBit a),(W-Z4Z k wo ws a)
lemma lp0 (M u:Nat):beq (M &&& (1 <<< u)) 0 = !(M.testBit u):=by
 rw[qSl,qZ]
 by_cases h:M.testBit u=true
 · have hne:(M &&& 2 ^ u)≠0:=fun hz=>by
    have ht:(M &&& 2 ^ u).testBit u=true:=by rw[Nat.testBit_and,h,qk];simp
    rw[hz] at ht;simp at ht
   cases hb:(M &&& 2 ^ u).beq 0 with
   | false=>simp[h]
   | true=>exact False.elim (hne (beq_eq.mp hb))
 · have hff:M.testBit u=false:=qEf.mpr h
   have heq:(M &&& 2 ^ u)=0:=q8 fun i=>by
    rw[Nat.testBit_and,qk,zero_testBit];by_cases hi:u=i
    · subst hi;simp[hff]
    · simp[hi]
   simp[hff,heq]
lemma lp1 (M u:Nat):beq (land M (sl 1 u)) 0=!(M.testBit u):=lp0 M u
lemma Z1Q {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 {s:Z4_} {u:Nat} (hi:Z4d r k wo W ws ms H es rP s)
 (hu_lt:u < 2 ^ r) (huH:Z3L ms u∈H)
 (hpv:land (sr pV (sl u 4)) 0xffff=Z4Z k wo ws u):
 let s':=Z50 W pV s u
 Z4d r k wo W ws ms H es rP s'∧(∀ a∈s.Gs,a∈s'.Gs)∧u∈s'.Gs:=by
 intro s';dsimp only[s',Z50,z5a];simp only[lp1];cases hGb:s.G.testBit u with
 | true=>simp only[qNt,qFl,↓reduceIte];exact ⟨hi,fun _ h=>h,(hi.bit u).mp hGb⟩
 | false=>
  simp only[qNf,↓reduceIte];have v7:u∉s.Gs:=fun h=>false_ne_true (hGb ▸ (hi.bit u).mpr h);rw[hpv]
  have v5:∀ a,(lor s.G (sl 1 u)).testBit a=true↔a∈u :: s.Gs:=by
   intro a;change (s.G|||1 <<< u).testBit a=true↔_
   rw[testBit_lor,qSl,qZ,qk,qOr,qD,hi.bit a,qC];by_cases ha:a=u
   · subst ha;simp
   · simp[ha,Ne.symm ha]
  by_cases hru:s.rM.testBit u=true
  · simp only[hru,qNt,qFl,↓reduceIte]
    have v0:∀ a,(Nat.xor s.rM (sl 1 u)).testBit a=true↔decide (a≠u)=true∧s.rM.testBit a=true:=by
     intro a;change (s.rM ^^^ 1 <<< u).testBit a=true↔_
     rw[Nat.testBit_xor,qSl,qZ,qk];by_cases ha:a=u
     · subst ha;simp[hru]
     · simp[ha,Ne.symm ha]
    have v3:∀ a,(Nat.xor s.rM (sl 1 u)).testBit a=true->a < 2 ^ r:=fun a ha=>
     hi.rem_lt a ((v0 a).mp ha).2
    have v1:∀ a,(Nat.xor s.rM (sl 1 u)).testBit a=true↔(rP a=true∧a∉u :: s.Gs∧a∉es):=by
     intro a;rw[v0 a,qD,hi.rem_spec a,qC,not_or];tauto
    have v2:s.rS-(W-Z4Z k wo ws u)=
     ∑ a∈(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 u)).testBit a),(W-Z4Z k wo ws a):=by
     let S:=(Finset.range (2 ^ r)).filter (fun a=>s.rM.testBit a);let S':=(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 u)).testBit a)
     have v8:S'=S.erase u:=by ext a;simp only[S',S,qF,mem_erase,qMr,v0,qD];tauto
     change _=∑ a∈S',(W-Z4Z k wo ws a);rw[v8,hi.remSum_eq];have v4:u∈S:=qF.mpr ⟨qMr.mpr hu_lt,hru⟩;have v6:=add_sum_erase S (fun a=>W-Z4Z k wo ws a) v4;dsimp only[S] at v6 ⊢;omega
    refine ⟨⟨q4.mpr ⟨v7,hi.nd⟩,?_,v5,?_,?_,?_,v3,v1,hi.rem_neg,v2⟩,
     fun _ ha=>qO u ha,qG⟩
    · intro a ha;rcases qC.mp ha with rfl|ha';exact hu_lt;exact hi.lt a ha'
    · intro a ha;rcases qC.mp ha with rfl|ha';exact huH;exact hi.memH a ha'
    · simp[hi.curP_eq,Nat.add_comm]
    · simp[hi.curCnt_eq]
  · have hrf:s.rM.testBit u=false:=qEf.mpr hru;simp only[hrf,qNf,↓reduceIte]
    have v1:∀ a,s.rM.testBit a=true↔(rP a=true∧a∉u :: s.Gs∧a∉es):=by
     intro a;rw[hi.rem_spec a,qC,not_or];constructor
     · intro h;refine ⟨h.1,⟨?_,h.2.1⟩,h.2.2⟩;rintro rfl;exact hru ((hi.rem_spec a).mpr h)
     · exact fun h=>⟨h.1,h.2.1.2,h.2.2⟩
    refine ⟨⟨q4.mpr ⟨v7,hi.nd⟩,?_,v5,?_,?_,?_,hi.rem_lt,v1,hi.rem_neg,hi.remSum_eq⟩,
     fun _ ha=>qO u ha,qG⟩
    · intro a ha;rcases qC.mp ha with rfl|ha';exact hu_lt;exact hi.lt a ha'
    · intro a ha;rcases qC.mp ha with rfl|ha';exact huH;exact hi.memH a ha'
    · simp[hi.curP_eq,Nat.add_comm]
    · simp[hi.curCnt_eq]
lemma VN {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 (hpv:zO4 r k wo ws pV) {x:Nat} (hx_lt:x < 2 ^ r):
 ∀ (ys:LN) (s:Z4_),
  (∀ y∈ys,y < 2 ^ r∧Z3L ms (x|||y)∈H)->
  Z4d r k wo W ws ms H es rP s->
  let res:=Z4s W pV x ys s
  Z4d r k wo W ws ms H es rP res∧
   (∀ a∈s.Gs,a∈res.Gs)∧(∀ y∈ys,(x|||y)∈res.Gs)
 | [],s,_,hi=>⟨hi,fun _ h=>h,fun _ h=>by simp at h⟩
 | y :: ys,s,hyH,hi=>by
  have hy:=hyH y qG;have v2:lor x y < 2 ^ r:=q5 hx_lt hy.1;have hstep:=Z1Q hi v2 hy.2 (hpv _ v2);have ih:=VN hpv hx_lt ys (Z50 W pV s (lor x y)) (fun z hz=>hyH z (qO y hz)) hstep.1
  rw[z4c];refine ⟨ih.1,fun a ha=>ih.2.1 a (hstep.2.1 a ha),fun z hz=>?_⟩;rcases qC.mp hz with rfl|hz'
  · exact ih.2.1 _ hstep.2.2
  · exact ih.2.2 z hz'
lemma Z4e (x:Nat):x|||x=x:=
 q8 fun i=>by simp
lemma Z4f (x y z:Nat):(x|||y)|||(x|||z)=x|||(y|||z):=
 q8 fun i=>by simp;cases x.testBit i<;>simp
lemma ZL {r k wo W pV:Nat} {ws cg:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 (hpv:zO4 r k wo ws pV) (hc:∀ A∈H,∀ B∈H,A∪B∈H)
 (hcg_lt:∀ g∈cg,g < 2 ^ r)
 (hcg_uc:∀ a∈cg,∀ b∈cg,(a|||b)∈cg)
 (hcg_op:∀ g∈cg,∀ A∈H,A∪Z3L ms g∈H)
 {s:Z4_} {x:Nat} (hi:Z4d r k wo W ws ms H es rP s)
 (hs_cg:∀ a∈s.Gs,∀ g∈cg,(a|||g)∈s.Gs)
 (hs_uc:∀ a∈s.Gs,∀ b∈s.Gs,(a|||b)∈s.Gs)
 (hx_lt:x < 2 ^ r) (hxH:Z3L ms x∈H):
 let s':=Xy W pV cg s x
 Z4d r k wo W ws ms H es rP s'∧
  (∀ a∈s'.Gs,∀ g∈cg,(a|||g)∈s'.Gs)∧
  (∀ a∈s'.Gs,∀ b∈s'.Gs,(a|||b)∈s'.Gs)∧
  (∀ a∈s.Gs,a∈s'.Gs)∧x∈s'.Gs:=by
 intro s';dsimp only[s',Xy];simp only[lp1];cases hxG:s.G.testBit x with
 | true=>simp only[qNt,qFl,↓reduceIte];exact ⟨hi,hs_cg,hs_uc,fun _ h=>h,(hi.bit x).mp hxG⟩
 | false=>
  simp only[qNf,↓reduceIte];have h0:=Z1Q hi hx_lt hxH (hpv x hx_lt);dsimp only[Z50] at h0;rw[lp1,hxG,qNf,if_pos rfl] at h0;set s0:=z5a W pV s x (sl 1 x);have v12:∀ g∈cg,g < 2 ^ r∧Z3L ms (x|||g)∈H:=fun g hg=>⟨hcg_lt g hg,by rw[Q3];exact hcg_op g hg _ hxH⟩;have h1:=VN hpv hx_lt cg s0 v12 h0.1;set s1:=Z4s W pV x cg s0;have hsH:∀ y∈s.Gs,y < 2 ^ r∧Z3L ms (x|||y)∈H:=fun y hy=>⟨hi.lt y hy,by rw[Q3];exact hc _ hxH _ (hi.memH y hy)⟩;have h2:=VN hpv hx_lt s.Gs s1 hsH h1.1;set s2:=Z4s W pV x s.Gs s1;have v5:∀ a∈s.Gs,a∈s2.Gs:=fun a ha=>h2.2.1 a (h1.2.1 a (h0.2.1 a ha));have v6:x∈s2.Gs:=h2.2.1 x (h1.2.1 x h0.2.2);have v2:∀ g∈cg,(x|||g)∈s2.Gs:=fun g hg=>h2.2.1 _ (h1.2.2 g hg);have v0:∀ y∈s.Gs,(x|||y)∈s2.Gs:=h2.2.2
  have v1:∀ a∈s2.Gs,a∈s.Gs∨a=x∨(∃ g∈cg,a=x|||g)∨(∃ y∈s.Gs,a=x|||y):=by
   intro a ha
   have hs0:∀ z∈s0.Gs,z=x∨z∈s.Gs:=by
    intro z hz;dsimp[s0,z5a] at hz;split_ifs at hz<;>exact qC.mp hz
   have v3:∀ {ys:LN} {st:Z4_} {u:Nat},
    (u∈(Z4s W pV x ys st).Gs->u∈st.Gs∨∃ y∈ys,u=lor x y):=by
    intro ys st u hu;induction ys generalizing st with
    | nil=>exact Or.inl hu
    | cons w ws' ihf=>
     rw[z4c] at hu;rcases ihf (st:=Z50 W pV st (lor x w)) hu with hst|⟨y,hy,rfl⟩
     · dsimp only[Z50,z5a] at hst;split_ifs at hst <;>
        first | exact Or.inl hst | (rcases qC.mp hst with rfl|hst';exact Or.inr ⟨w,qG,rfl⟩;exact Or.inl hst')
     · exact Or.inr ⟨y,qO w hy,rfl⟩
   rcases v3 ha with ha1|⟨y,hy,rfl⟩
   · rcases v3 ha1 with ha0|⟨g,hg,rfl⟩
     · rcases hs0 a ha0 with rfl|has;exact Or.inr (Or.inl rfl);exact Or.inl has
     · exact Or.inr (Or.inr (Or.inl ⟨g,hg,rfl⟩))
   · exact Or.inr (Or.inr (Or.inr ⟨y,hy,rfl⟩))
  have v7:∀ a∈s2.Gs,∀ g∈cg,(a|||g)∈s2.Gs:=by
   intro a ha g hg;rcases v1 a ha with has|rfl|⟨g1,hg1,rfl⟩|⟨y,hy,rfl⟩
   · exact v5 _ (hs_cg a has g hg)
   · exact v2 g hg
   · rw[lor_assoc];exact v2 _ (hcg_uc g1 hg1 g hg)
   · rw[lor_assoc];exact v0 _ (hs_cg y hy g hg)
  have v8:∀ a∈s2.Gs,∀ b∈s2.Gs,(a|||b)∈s2.Gs:=by
   intro a ha b hb;rcases v1 a ha with has|rfl|⟨g1,hg1,rfl⟩|⟨y1,hy1,rfl⟩
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · exact v5 _ (hs_uc a has b hbs)
     · rw[lor_comm];exact v0 a has
     · rw[← lor_assoc,lor_comm a x,lor_assoc];exact v0 _ (hs_cg a has g2 hg2)
     · rw[← lor_assoc,lor_comm a x,lor_assoc];exact v0 _ (hs_uc a has y2 hy2)
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · exact v0 b hbs
     · rw[Z4e];exact v6
     · rw[← lor_assoc,Z4e];exact v2 g2 hg2
     · rw[← lor_assoc,Z4e];exact v0 y2 hy2
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · rw[lor_assoc,lor_comm g1 b];exact v0 _ (hs_cg b hbs g1 hg1)
     · rw[lor_comm,← lor_assoc,Z4e];exact v2 g1 hg1
     · rw[Z4f];exact v2 _ (hcg_uc g1 hg1 g2 hg2)
     · rw[Z4f,lor_comm g1 y2];exact v0 _ (hs_cg y2 hy2 g1 hg1)
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · rw[lor_assoc];exact v0 _ (hs_uc y1 hy1 b hbs)
     · rw[lor_comm,← lor_assoc,Z4e];exact v0 y1 hy1
     · rw[Z4f];exact v0 _ (hs_cg y1 hy1 g2 hg2)
     · rw[Z4f];exact v0 _ (hs_uc y1 hy1 y2 hy2)
  exact ⟨h2.1,v7,v8,v5,v6⟩
lemma Z1R {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 {s:Z4_} (hi:Z4d r k wo W ws ms H es rP s)
 {x:Nat} (hx_lt:x < 2 ^ r)
 (hpv:land (sr pV (sl x 4)) 0xffff=Z4Z k wo ws x):
 Z4d r k wo W ws ms H (x :: es) rP (Z51 W pV s x):=by
 dsimp only[Z51];simp only[lp1];cases hrx:s.rM.testBit x with
 | false=>
  simp only[qNf,↓reduceIte];refine ⟨hi.nd,hi.lt,hi.bit,hi.memH,hi.curP_eq,hi.curCnt_eq,hi.rem_lt,?_,
   hi.rem_neg,hi.remSum_eq⟩
  intro a;rw[hi.rem_spec a,qC,not_or];constructor
  · intro h;refine ⟨h.1,h.2.1,?_,h.2.2⟩;rintro rfl;have:s.rM.testBit a=true:=(hi.rem_spec a).mpr h;simp[hrx] at this
  · exact fun h=>⟨h.1,h.2.1,h.2.2.2⟩
 | true=>
  simp only[qNt,qFl,↓reduceIte,hpv]
  have v0:∀ a,(Nat.xor s.rM (sl 1 x)).testBit a=true↔decide (a≠x)=true∧s.rM.testBit a=true:=by
   intro a;change (s.rM ^^^ 1 <<< x).testBit a=true↔_
   rw[Nat.testBit_xor,qSl,qZ,qk];by_cases ha:a=x
   · subst ha;simp[hrx]
   · simp[ha,Ne.symm ha]
  have v6:∀ a,(Nat.xor s.rM (sl 1 x)).testBit a=true->a < 2 ^ r:=fun a ha=>
   hi.rem_lt a ((v0 a).mp ha).2
  have v1:∀ a,(Nat.xor s.rM (sl 1 x)).testBit a=true↔(rP a=true∧a∉s.Gs∧a∉x :: es):=by
   intro a;rw[v0 a,qD,hi.rem_spec a,qC,not_or];tauto
  have v2:s.rS-(W-Z4Z k wo ws x)=
   ∑ a∈(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 x)).testBit a),(W-Z4Z k wo ws a):=by
   let S:=(Finset.range (2 ^ r)).filter (fun a=>s.rM.testBit a);let S':=(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 x)).testBit a)
   have v5:S'=S.erase x:=by ext a;simp only[S',S,qF,mem_erase,qMr,v0,qD];tauto
   have v4:x∈S:=qF.mpr ⟨qMr.mpr hx_lt,hrx⟩;change _=∑ a∈S',(W-Z4Z k wo ws a);rw[v5,hi.remSum_eq];have v3:=add_sum_erase S (fun a=>W-Z4Z k wo ws a) v4;dsimp only[S] at v3 ⊢;omega
  exact ⟨hi.nd,hi.lt,hi.bit,hi.memH,hi.curP_eq,hi.curCnt_eq,v6,v1,hi.rem_neg,v2⟩
lemma VO {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {rP:Nat->Bool} (hpv:zO4 r k wo ws pV):
 ∀ (xs es:LN) (s:Z4_),
  (∀ x∈xs,x < 2 ^ r)->
  Z4d r k wo W ws ms H es rP s->
  Z4d r k wo W ws ms H (xs++es) rP (Z4t W pV s xs)
 | [],_,s,_,hi=>hi
 | x :: xs,es,s,hlt,hi=>by
  have hx:=hlt x qG;have h1:=Z1R hi hx (hpv x hx);have h2:=VO hpv xs (x :: es) (Z51 W pV s x)
   (fun y hy=>hlt y (qO x hy)) h1
  change Z4d r k wo W ws ms H ((x :: xs)++es) rP (Z4t W pV (Z51 W pV s x) xs);refine ⟨h2.nd,h2.lt,h2.bit,h2.memH,h2.curP_eq,h2.curCnt_eq,h2.rem_lt,?_,h2.rem_neg,h2.remSum_eq⟩;intro a;rw[h2.rem_spec a];simp only[mem_append,qC];tauto
def Z3S (G rM:Nat):List (Nat × Nat)->Nat × LN × Nat
 | []=>(0,[],0)
 | (ax,defc):: xs=>
  let (g1,c1,c1s):=Z3S G rM xs;let g':=if beq (land G ax) 0 then g1 else g1+1
  if ble 1 defc&&!(beq (land rM ax) 0) then (g',defc :: c1,c1s+defc) else (g',c1,c1s)
def t3s (m1 m2 m3 a:Nat):Nat × Nat × Nat:=
 if ble m1 a then (a,m1,m2) else if ble m2 a then (m1,a,m2) else if ble m3 a then (m1,m2,a) else (m1,m2,m3)
def z3Lp (G rM:Nat):List (Nat × Nat)->Nat->Nat->Nat->Nat->Nat->Nat->Nat × Nat × Nat × Nat × Nat × Nat
 | [],g1,ln,sm,m1,m2,m3=>(g1,ln,sm,m1,m2,m3)
 | (ax,defc):: xs,g1,ln,sm,m1,m2,m3=>
  let g':=if beq (land G ax) 0 then g1 else g1+1
  if ble 1 defc&&!(beq (land rM ax) 0) then
   let tp:=t3s m1 m2 m3 defc
   z3Lp G rM xs g' (ln+1) (sm+defc) tp.1 tp.2.1 tp.2.2
  else z3Lp G rM xs g' ln sm m1 m2 m3
def t3v (v m1 m2 m3:Nat):Nat:=
 if beq v 0 then 0 else if beq v 1 then m1 else if beq v 2 then m1+m2 else m1+m2+m3
def Z3T (W uC tgtPos tgtNeg:Nat) (sings:List (Nat × Nat)) (st:Z4_):Bool:=
 let lhs:=tgtPos+st.cC*W;let rhs:=st.cP+tgtNeg
 if ble (lhs+st.rS) rhs then true
 else if beq uC 0 then false
 else
  let (g1,ln,c1Sum,m1,m2,m3):=z3Lp st.G st.rM sings 0 0 0 0 0 0;let v1:=(if beq uC 2 then 3 else 2)-g1
  if ble ln v1 then false
  else ble (lhs+(st.rS-c1Sum)+t3v v1 m1 m2 m3) rhs
lemma Y1 {α:Type*} {a:α} {l₂ as:List α} (hs:Subperm l₂ (a :: as)):
 Subperm l₂ as∨∃ l₂',Perm l₂ (a :: l₂')∧Subperm l₂' as:=by
 obtain ⟨l₃,hp,hsub⟩:=hs;cases hsub with
 | cons _ hsub'=>exact Or.inl ⟨l₃,hp,hsub'⟩
 | cons_cons _ hsub'=>exact Or.inr ⟨_,hp.symm,⟨_,Perm.refl _,hsub'⟩⟩
def t3I (m1 m2 m3:Nat) (seen:LN):Prop:=
 m3≤ m2∧m2≤ m1∧∀ (l:LN) (v:Nat),v≤ 3->l.Subperm seen->l.length≤ v->l.sum≤ t3v v m1 m2 m3
lemma t3S {m1 m2 m3 a:Nat} {seen:LN} (hinv:t3I m1 m2 m3 seen):
 let (n1,n2,n3):=t3s m1 m2 m3 a;t3I n1 n2 n3 (a :: seen):=by
 rcases hinv with ⟨h32,h21,hbd⟩
 have step_case:∀ n1 n2 n3:Nat,n3≤ n2->n2≤ n1->
  (∀ v≤ 3,t3v v m1 m2 m3≤ t3v v n1 n2 n3)->
  (∀ v≤ 2,a+t3v v m1 m2 m3≤ t3v (v+1) n1 n2 n3)->
  t3I n1 n2 n3 (a :: seen):=by
  intro n1 n2 n3 hn32 hn21 hno ha;refine ⟨hn32,hn21,fun l v hv hsub hlen=>?_⟩
  rcases Y1 hsub with h_in|⟨l',hp,hsub'⟩
  · exact le_trans (hbd l v hv h_in hlen) (hno v hv)
  · have hl'v:l'.length+1≤ v:=by have hlp:=hp.length_eq;rw[List.length_cons] at hlp;omega
    cases v with
    | zero=>omega
    | succ v'=>rw[hp.sum_eq,List.sum_cons];exact le_trans (Nat.add_le_add_left (hbd l' v' (by omega) hsub' (by omega)) a) (ha v' (by omega))
 dsimp[t3s];split_ifs with h1 h2 h3
 · have hm1:=ble_eq.mp h1;exact step_case a m1 m2 h21 hm1 (fun v _=>by rcases v with _|_|_|_|_ <;> first | omega | (simp[t3v];try omega)) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
 · have hm2:=ble_eq.mp h2;have:a < m1:=by by_contra h;exact h1 (ble_eq.mpr (by omega))
   exact step_case m1 a m2 hm2 (by omega) (fun v _=>by rcases v with _|_|_|_|_ <;> first | omega | (simp[t3v];try omega)) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
 · have hm3:=ble_eq.mp h3;have:a < m2:=by by_contra h;exact h2 (ble_eq.mpr (by omega))
   exact step_case m1 m2 a (by omega) h21 (fun v _=>by rcases v with _|_|_|_|_ <;> first | omega | (simp[t3v];try omega)) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
 · have:a < m3:=by by_contra h;exact h3 (ble_eq.mpr (by omega))
   exact step_case m1 m2 m3 h32 h21 (fun _ _=>le_rfl) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
lemma z3Ls (G rM:Nat):∀ xs g1 ln sm m1 m2 m3 seen,
 t3I m1 m2 m3 seen->
 let z:=Z3S G rM xs;let r:=z3Lp G rM xs g1 ln sm m1 m2 m3
 r.1=g1+z.1∧r.2.1=ln+z.2.1.length∧r.2.2.1=sm+z.2.2∧
 (∀ (l:LN) (v:Nat),v≤ 3->l.Subperm (z.2.1++seen)->l.length≤ v->l.sum≤ t3v v r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)
 | [],g1,ln,sm,m1,m2,m3,seen,hinv=>⟨rfl,rfl,rfl,fun l v hv hsub hlen=>hinv.2.2 l v hv (by simpa[Z3S] using hsub) hlen⟩
 | (ax,defc):: xs,g1,ln,sm,m1,m2,m3,seen,hinv=>by
  dsimp[Z3S,z3Lp];rcases hzs:Z3S G rM xs with ⟨g0,c0,s0⟩;cases hG:beq (land G ax) 0 with
  | true=>
   simp only[↓reduceIte];split_ifs with hact
   · have hinv':=t3S (a:=defc) hinv;have ih:=z3Ls G rM xs g1 (ln+1) (sm+defc) (t3s m1 m2 m3 defc).1 (t3s m1 m2 m3 defc).2.1 (t3s m1 m2 m3 defc).2.2 (defc :: seen) hinv'
     rcases ih with ⟨h_1,h_2,h_3,h_4⟩;simp only[hzs] at h_1 h_2 h_3 h_4 ⊢
     refine ⟨h_1,by simp[h_2];omega,by omega,fun l v hv hsub hlen=>?_⟩;exact h_4 l v hv (hsub.trans (List.perm_middle.symm.subperm)) hlen
   · rcases z3Ls G rM xs g1 ln sm m1 m2 m3 seen hinv with ⟨h_1,h_2,h_3,h_4⟩
     simp only[hzs] at h_1 h_2 h_3 h_4 ⊢;exact ⟨h_1,h_2,h_3,h_4⟩
  | false=>
   simp only[qFl,↓reduceIte];split_ifs with hact
   · have hinv':=t3S (a:=defc) hinv;have ih:=z3Ls G rM xs (g1+1) (ln+1) (sm+defc) (t3s m1 m2 m3 defc).1 (t3s m1 m2 m3 defc).2.1 (t3s m1 m2 m3 defc).2.2 (defc :: seen) hinv'
     rcases ih with ⟨h_1,h_2,h_3,h_4⟩;simp only[hzs] at h_1 h_2 h_3 h_4 ⊢
     refine ⟨by omega,by simp[h_2];omega,by omega,fun l v hv hsub hlen=>?_⟩;exact h_4 l v hv (hsub.trans (List.perm_middle.symm.subperm)) hlen
   · rcases z3Ls G rM xs (g1+1) ln sm m1 m2 m3 seen hinv with ⟨h_1,h_2,h_3,h_4⟩
     simp only[hzs] at h_1 h_2 h_3 h_4 ⊢;exact ⟨by omega,h_2,h_3,h_4⟩
def Z4h (k wo W mS:Nat) (ws:LN) (b:Nat):Nat × Nat:=
 let a:=sl 1 b;let p:=zZf k wo ws a;let d:=if ble mS (k+1)&&!(ble W p) then W-p else 0
 (sl 1 a,d)
def Z4i (k wo W mS:Nat) (ws:LN) (bs:LN):List (Nat × Nat):=
 bs.map (Z4h k wo W mS ws)
lemma Xz (k wo W mS:Nat) (ws:LN) {G rM:Nat}:
 ∀ (bs:LN),
  let res:=Z3S G rM (Z4i k wo W mS ws bs)
  res.1=(bs.filter (fun b=>G.testBit (2 ^ b))).length∧
  res.2.2=res.2.1.sum∧
  Perm res.2.1
   ((bs.filter (fun b=>
    mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W&&rM.testBit (2 ^ b))).map
    (fun b=>W-Z4Z k wo ws (2 ^ b)))
 | []=>by simp[Z4i,Z3S]
 | b :: bs=>by
  have ih:=Xz k wo W mS ws (G:=G) (rM:=rM) bs;have v1:Z4i k wo W mS ws (b :: bs)=Z4h k wo W mS ws b :: Z4i k wo W mS ws bs:=rfl;change let res:=Z3S G rM (Z4i k wo W mS ws (b :: bs));_;rw[v1];dsimp only[Z3S]
  have hsh:sl 1 b=2 ^ b:=by change 1 <<< b=2 ^ b;rw[qSl,qZ]
  have hblf (a b0:Nat):(ble a b0=false)↔b0 < a:=by rw[← Bool.not_eq_true,ble_eq];omega
  have hce:(ble mS (k+1)&&!(ble W (Z4Z k wo ws (2 ^ b))))=decide (mS≤ k+1∧Z4Z k wo ws (2 ^ b)< W):=by
   rw[Bool.eq_iff_iff];simp only[qA,Bool.not_eq_true',ble_eq,hblf,qD]
  have hdp:Z4h k wo W mS ws b=(sl 1 (2 ^ b),if mS≤ k+1∧Z4Z k wo ws (2 ^ b)< W then W-Z4Z k wo ws (2 ^ b) else 0):=by
   dsimp only[Z4h];rw[hsh];simp only[z4e,hce,qD]
  have v3:(Z4h k wo W mS ws b).1=sl 1 (2 ^ b):=by rw[hdp]
  rw[v3,lp1,lp1];by_cases hcond:mS≤ k+1∧Z4Z k wo ws (2 ^ b)< W
  · have hd:(Z4h k wo W mS ws b).2=W-Z4Z k wo ws (2 ^ b):=by rw[hdp,if_pos hcond]
    have hb1:ble 1 (W-Z4Z k wo ws (2 ^ b))=true:=ble_eq.mpr (by omega)
    have v0:(mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W)=true:=by simp[hcond]
    rw[hd,hb1]
    cases hGb:G.testBit (2 ^ b)<;>cases hRb:rM.testBit (2 ^ b)<;>
     simp only[v0,hGb,hRb,qNf,qNt,Bool.and_true,Bool.and_false,
      qFl,↓reduceIte,List.filter_cons,List.map_cons,List.length_cons,
      List.sum_cons,ih.1,ih.2.1,Nat.add_comm,true_and]
    · exact ih.2.2
    · exact Perm.cons _ ih.2.2
    · exact ih.2.2
    · exact Perm.cons _ ih.2.2
  · have v0:(mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W)=false:=
     Bool.and_eq_false_iff.mpr (by
      by_cases h1:mS≤ k+1
      · exact Or.inr (by simp[show ¬(Z4Z k wo ws (2 ^ b)< W) from fun h=>hcond ⟨h1,h⟩])
      · exact Or.inl (by simp[h1]))
    have hd:(Z4h k wo W mS ws b).2=0:=by rw[hdp,if_neg hcond]
    rw[hd];cases hGb:G.testBit (2 ^ b)<;>
     simp[v0,hGb,ih.1,ih.2.1,ih.2.2,Nat.add_comm,show ble 1 0=false from rfl]
lemma Ym:∀ (r a:Nat),a < 2 ^ r->(Z5o r a=0↔a=0)
 | 0,a,ha=>by simp at ha;simp[ha,Z5o]
 | r+1,a,ha=>by
  have v0:a/2 < 2 ^ r:=by rw[qW,qY] at ha;exact div_lt_of_lt_mul ha
  have ih:=Ym r (a/2) v0;dsimp[Z5o]
  cases hm:qn a<;>omega
lemma YL:∀ (r a:Nat),a < 2 ^ r->(Z5o r a=1↔∃ b < r,a=2 ^ b)
 | 0,a,ha=>by
  simp at ha;subst ha;simp[Z5o]
 | r+1,a,ha=>by
  have v1:a/2 < 2 ^ r:=by rw[qW,qY] at ha;exact div_lt_of_lt_mul ha
  have ih:=YL r (a/2) v1;have h0:=Ym r (a/2) v1;dsimp[Z5o];constructor
  · intro hp
    cases hm:qn a
    · have v4:Z5o r (a/2)=1:=by omega
      obtain ⟨b,hb,v0⟩:=ih.mp v4;refine ⟨b+1,by omega,?_⟩;rw[qW,qY];omega
    · have v3:Z5o r (a/2)=0:=by omega
      have haz:a/2=0:=h0.mp v3;refine ⟨0,by omega,?_⟩;omega
  · rintro ⟨b,hb,rfl⟩
    cases b with
    | zero=>simp only[Nat.pow_zero];have:Z5o r (1/2)=0:=h0.mpr rfl;omega
    | succ b=>
     rw[qW,qY]
     have v2:(2*2 ^ b)% 2=0:=by omega
     have v0:(2*2 ^ b)/2=2 ^ b:=by omega
     rw[v2,v0,zero_add];exact (YL r (2 ^ b) (pow_lt_pow_right (by omega) (by omega))).mpr
      ⟨b,by omega,rfl⟩
lemma Z1S:∀ {b1 b2:Nat},2 ^ b1=2 ^ b2->b1=b2:=by
 intro b1 b2 h;rcases Nat.lt_trichotomy b1 b2 with hlt|heq|hgt
 · have:2 ^ b1 < 2 ^ b2:=pow_lt_pow_right (by omega) hlt;omega
 · exact heq
 · have:2 ^ b2 < 2 ^ b1:=pow_lt_pow_right (by omega) hgt;omega
lemma Yd {α:Type*} [DecidableEq α] {f:α->Nat} {S T:Finset α}
 (hsub:S⊆T):∑ x∈S,f x≤ ∑ x∈T,f x:=by
 rw[← sum_sdiff hsub];omega
lemma YM {ms:LF} (hn:ms.Nodup) {r k wo W mS uC tP tgtNeg:Nat}
 (hr:ms.length=r) {wf:WF}
 {H:SS} (hHM:∀ A∈H,A⊆ms.toFinset)
 {es:LN} {rP:Nat->Bool} {st:Z4_}
 (hinv:Z4d r k wo W (ms.map wf) ms H es rP st)
 (hrem1:∀ a < 2 ^ r,Z5o r a=1->rP a=true->mS≤ k+1)
 (hexH:∀ y∈es,Z3L ms y∉H)
 (hcomp:∀ A∈H,Z4Z k wo (ms.map wf) (Z3M ms A)< W->
  rP (Z3M ms A)=true)
 (hcp:uC≠0->
  (H.filter (fun A=>A.card=1)).card≤ (if uC=2 then 3 else 2))
 (hok:Z3T W uC tP tgtNeg
  (Z4i k wo W mS (ms.map wf) (List.range r)) st=true):
 (tP:Int)-(tgtNeg:Int)≤
  ∑ A∈H,(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)):=by
 let ws:=ms.map wf;have v33:∀ {A:SF},A⊆ms.toFinset->
  (2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int))=
   ((Z4Z k wo ws (Z3M ms A):Int)-(W:Int)):=by
  intro A hA
  have hsm:∑ i∈A,wf i=Z5f ws (Z3M ms A):=by
   conv_lhs=>rw[← ZH ms hn hA]
   exact Q4 wf ms hn _
  simp[Z4Z,ws,hsm]
 have v36:(∑ A∈H,(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)))=
  ∑ A∈H,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int)):=
  qh rfl (fun A hA=>v33 (hHM A hA))
 rw[v36];let SG:SS:=st.Gs.toFinset.image (Z3L ms)
 have v15:SG⊆H:=by
  intro A hA;obtain ⟨a,ha,rfl⟩:=qI.mp hA;exact hinv.memH a (qM.mp ha)
 have v12:Set.InjOn (Z3L ms) (st.Gs.toFinset:Set Nat):=by
  intro a ha b hb heq;exact Q2 ms hn (hr ▸ hinv.lt a (qM.mp ha))
   (hr ▸ hinv.lt b (qM.mp hb)) heq
 have v24:SG.card=st.cC:=by
  dsimp[SG];rw[card_image_of_injOn v12,qT hinv.nd,hinv.curCnt_eq]
 have v31:∑ A∈SG,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int))=
  (st.cP:Int)-(st.cC*W:Int):=by
  rw[sum_sub_distrib,sum_const];simp only[v24]
  have hp:(∑ A∈SG,(Z4Z k wo ws (Z3M ms A):Int))=(st.cP:Int):=by
   dsimp[SG];rw[sum_image v12];have v7:∑ a∈st.Gs.toFinset,(Z4Z k wo ws (Z3M ms (Z3L ms a)):Int)=
    ∑ a∈st.Gs.toFinset,(Z4Z k wo ws a:Int):=by
    apply qh rfl;intro a ha;rw[ZI ms hn (hr ▸ hinv.lt a (qM.mp ha))]
   have hmc:∀ l:LN,(l.map (fun a=>(Z4Z k wo ws a:Int))).sum=((l.map (Z4Z k wo ws)).sum:Int):=fun l=>by induction l with | nil=>simp | cons a t ih=>simp[ih]
   have v40:∑ a∈st.Gs.toFinset,(Z4Z k wo ws a:Int)=(st.cP:Int):=by rw[List.sum_toFinset _ hinv.nd,hmc,← hinv.curP_eq]
   rw[v7,v40]
  rw[hp,nsmul_eq_mul]
 rw[← sum_sdiff v15,v31];let Hrem:=(H \ SG).filter (fun A=>st.rM.testBit (Z3M ms A));let Hpos:=(H \ SG)\ Hrem;have v0:Hrem⊆H \ SG:=qFs _ _
 have v14:0≤ ∑ A∈Hpos,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int)):=by
  apply sum_nonneg;intro A hA;obtain ⟨hAS,hAnR⟩:=qSd.mp hA;obtain ⟨hAH,hAnSG⟩:=qSd.mp hAS
  have hnb:st.rM.testBit (Z3M ms A)=false:=by
   cases hb:st.rM.testBit (Z3M ms A)
   · rfl
   · exact False.elim (hAnR (qF.mpr ⟨hAS,hb⟩))
  have v46:Z3M ms A∉st.Gs:=by
   intro hg;apply hAnSG;exact qI.mpr ⟨Z3M ms A,qM.mpr hg,
    ZH ms hn (hHM A hAH)⟩
  have v47:Z3M ms A∉es:=by
   intro hex;apply hexH _ hex;rwa[ZH ms hn (hHM A hAH)]
  have hge:W≤ Z4Z k wo ws (Z3M ms A):=by
   by_contra v9;push Not at v9;have hp:=hcomp A hAH v9;have v3:=(hinv.rem_spec (Z3M ms A)).mpr ⟨hp,v46,v47⟩;simp[hnb] at v3
  omega
 have v18:∀ A∈Hrem,Z4Z k wo ws (Z3M ms A)< W:=by
  intro A hA;have v3:=(qF.mp hA).2;exact hinv.rem_neg _ ((hinv.rem_spec _).mp v3).1
 have v19:∑ A∈Hrem,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int))=
  -((∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A)):Nat):Int):=by
  have v7:∑ A∈Hrem,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int))=
   ∑ A∈Hrem,-((W-Z4Z k wo ws (Z3M ms A):Nat):Int):=by
   apply qh rfl;intro A hA;have v9:=v18 A hA;omega
  rw[v7,sum_neg_distrib];congr 1;induction Hrem using Finset.induction with
  | empty=>simp
  | insert a S ha ih=>simp only[sum_insert ha,Nat.cast_add,ih]
 rw[← sum_sdiff v0,v19]
 refine le_trans ?_ (add_le_add (le_add_of_nonneg_left (by dsimp only[Hpos] at v14;convert v14)) le_rfl)
 have v4:∀ {T:SS},T⊆Hrem->
  Set.InjOn (Z3M ms) (T:Set (SF)):=by
  intro T hT A hA B hB heq;have hAM:=hHM A (qSd.mp (v0 (hT hA))).1;have hBM:=hHM B (qSd.mp (v0 (hT hB))).1
  calc A=Z3L ms (Z3M ms A):=(ZH ms hn hAM).symm
   _=Z3L ms (Z3M ms B):=by rw[heq]
   _=B:=ZH ms hn hBM
 let Srem:=(Finset.range (2 ^ r)).filter (fun a=>st.rM.testBit a);by_cases huc0:uC=0
 · subst huc0;dsimp[Z3T] at hok
   by_cases hfast:tP+st.cC*W+st.rS≤ st.cP+tgtNeg
   · have v35:Hrem.image (Z3M ms)⊆Srem:=fun x hx=>by obtain ⟨A,hA,rfl⟩:=qI.mp hx;exact qF.mpr ⟨qMr.mpr (hr ▸ VK ms A),(qF.mp hA).2⟩
     have hle:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤ st.rS:=by
      rw[hinv.remSum_eq]
      calc _=∑ a∈Hrem.image (Z3M ms),(W-Z4Z k wo ws a):=(sum_image (f:=fun a=>W-Z4Z k wo ws a) (v4 Subset.rfl)).symm
      _≤ _:=Yd v35
     omega
   rw[if_neg (by simp only[ble_eq];exact hfast)] at hok;simp at hok
 · dsimp[Z3T] at hok
   by_cases hfast:tP+st.cC*W+st.rS≤ st.cP+tgtNeg
   · have v35:Hrem.image (Z3M ms)⊆Srem:=by
      intro x hx;obtain ⟨A,hA,rfl⟩:=qI.mp hx;exact qF.mpr ⟨qMr.mpr (hr ▸ VK ms A),(qF.mp hA).2⟩
     have hle:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤ st.rS:=by
      rw[hinv.remSum_eq]
      calc ∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))
       = ∑ a∈Hrem.image (Z3M ms),(W-Z4Z k wo ws a):=(sum_image (f:=fun a=>W-Z4Z k wo ws a) (v4 Subset.rfl)).symm
       _≤ ∑ a∈Srem,(W-Z4Z k wo ws a):=Yd v35
     omega
   rw[if_neg (by simp only[ble_eq];exact hfast),if_neg (by simp only[beq_eq];exact huc0)] at hok;set rp:=z3Lp st.G st.rM (Z4i k wo W mS ws (List.range r)) 0 0 0 0 0 0;have hzsp:=z3Ls st.G st.rM (Z4i k wo W mS ws (List.range r)) 0 0 0 0 0 0 []
     ⟨le_rfl,le_rfl,fun l v _ hsub _=>by obtain rfl:=List.subperm_nil.mp hsub;simp⟩
   dsimp only at hzsp;change rp.1=_∧rp.2.1=_∧rp.2.2.1=_∧_ at hzsp
   have hc1_not:¬ ble rp.2.1 ((if beq uC 2 then 3 else 2)-rp.1)=true:=by
     intro hc1;rw[if_pos hc1] at hok;simp at hok
   rw[if_neg hc1_not,ble_eq] at hok;have hsings:=Xz k wo W mS ws (G:=st.G) (rM:=st.rM) (List.range r);set res:=Z3S st.G st.rM (Z4i k wo W mS ws (List.range r));let H1:=Hrem.filter (fun A=>A.card=1);let Hoth:=Hrem \ H1;let S1:=Srem.filter (fun a=>Z5o r a=1);have v11:S1⊆Srem:=qFs _ _;have v2:H1⊆Hrem:=qFs _ _
   have v8:res.2.2=∑ a∈S1,(W-Z4Z k wo ws a):=by
     rw[hsings.2.1,hsings.2.2.sum_eq];let fbs:=(List.range r).filter (fun b=>
      mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W&&st.rM.testBit (2 ^ b))
     have v30:fbs.Nodup:=List.nodup_range.filter _;have v23:Set.InjOn (fun b:Nat=>2 ^ b) (fbs.toFinset:Set Nat):=
      fun _ _ _ _ heq=>Z1S heq
     have v44:fbs.toFinset.image (fun b=>2 ^ b)=S1:=by
      ext a;simp only[qI,qM,fbs,qB,qR,
       qA,qD,S1,Srem,qF,qMr]
      constructor
      · rintro ⟨b,⟨hbr,⟨⟨_,_⟩,v3⟩⟩,rfl⟩
        refine ⟨⟨pow_lt_pow_right (by omega) hbr,v3⟩,?_⟩;exact (YL r (2 ^ b) (pow_lt_pow_right (by omega) hbr)).mpr
         ⟨b,hbr,rfl⟩
      · rintro ⟨⟨har,v3⟩,v5⟩
        obtain ⟨b,hbr,rfl⟩:=(YL r a har).mp v5;have hremP:=(hinv.rem_spec (2 ^ b)).mp v3;have v25:mS≤ k+1:=hrem1 (2 ^ b) har v5 hremP.1;have v9:Z4Z k wo ws (2 ^ b)< W:=hinv.rem_neg _ hremP.1;exact ⟨b,⟨hbr,⟨⟨v25,v9⟩,v3⟩⟩,rfl⟩
     rw[← v44,sum_image v23,← List.sum_toFinset _ v30]
   have hc1Sum_le:res.2.2≤ st.rS:=by
     rw[v8,hinv.remSum_eq];exact Yd v11
   have hoth_le:∑ A∈Hoth,(W-Z4Z k wo ws (Z3M ms A))≤ st.rS-res.2.2:=by
     have v34:Hoth.image (Z3M ms)⊆Srem \ S1:=by
      intro x hx;obtain ⟨A,hA,rfl⟩:=qI.mp hx;obtain ⟨hAR,hAn1⟩:=qSd.mp hA;have hmS:Z3M ms A∈Srem:=
       qF.mpr ⟨qMr.mpr (hr ▸ VK ms A),(qF.mp hAR).2⟩
      have v42:A.card≠1:=fun hc1=>hAn1 (qF.mpr ⟨hAR,hc1⟩)
      have v5:Z5o r (Z3M ms A)≠1:=by
       have hAM:=hHM A (qSd.mp (v0 hAR)).1;rw[← hr,← Xs ms hn (Z3M ms A),ZH ms hn hAM];exact v42
      exact qSd.mpr ⟨hmS,fun hs1=>v5 (qF.mp hs1).2⟩
     have v37:∑ a∈Srem \ S1,(W-Z4Z k wo ws a)=st.rS-res.2.2:=by
      have hs:=sum_sdiff v11 (f:=fun a=>W-Z4Z k wo ws a);rw[← hinv.remSum_eq,← v8] at hs;omega
     rw[← v37]
     calc ∑ A∈Hoth,(W-Z4Z k wo ws (Z3M ms A))
      = ∑ a∈Hoth.image (Z3M ms),(W-Z4Z k wo ws a):=
       (sum_image (f:=fun a=>W-Z4Z k wo ws a)
        (v4 (sdiff_subset (s:=Hrem) (t:=H1)))).symm
      _≤ ∑ a∈Srem \ S1,(W-Z4Z k wo ws a):=Yd v34
   have hg1_le:res.1≤ (SG.filter (fun A=>A.card=1)).card:=by
     rw[hsings.1];let Bs:=((List.range r).filter (fun b=>st.G.testBit (2 ^ b))).toFinset;have hBs:Bs.card=((List.range r).filter (fun b=>st.G.testBit (2 ^ b))).length:=
      qT (List.nodup_range.filter _)
     rw[← hBs];apply card_le_card_of_injOn (fun b=>Z3L ms (2 ^ b))
     · intro b hb;obtain ⟨hbr,hgb⟩:=qB.mp (qM.mp hb);rw[qR,← hr] at hbr;have hbG:2 ^ b∈st.Gs:=(hinv.bit _).mp hgb;refine qF.mpr ⟨qI.mpr ⟨2 ^ b,qM.mpr hbG,rfl⟩,?_⟩;dsimp only;rw[Xu ms hbr,qw]
     · intro b1 hb1 b2 hb2 heq;have h1:=qR.mp (qB.mp (qM.mp hb1)).1;have h2:=qR.mp (qB.mp (qM.mp hb2)).1;rw[← hr] at h1 h2;dsimp only at heq;rw[Xu ms h1,Xu ms h2,singleton_inj] at heq;exact Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hn) (a₁:=⟨b1,h1⟩) (a₂:=⟨b2,h2⟩) heq)
   have v32:Disjoint (SG.filter (fun A=>A.card=1)) H1:=by
     rw[disjoint_left];intro A hAS v16;exact (qSd.mp (v0 (v2 v16))).2 (qF.mp hAS).1
   have v28:(SG.filter (fun A=>A.card=1))∪H1⊆H.filter (fun A=>A.card=1):=by
     intro A hA;rcases mem_union.mp hA with h1|h2
     · exact qF.mpr ⟨v15 (qF.mp h1).1,(qF.mp h1).2⟩
     · exact qF.mpr ⟨(qSd.mp (v0 (v2 h2))).1,(qF.mp h2).2⟩
   let v6:=if uC=2 then 3 else 2;let v1:=v6-res.1
   have v21:H1.card≤ v1:=by
     have h1:=qL v28;rw[qCu v32] at h1;have hlim:=hcp huc0;dsimp[v1,v6];omega
   let l₂:=(H1.toList.map (Z3M ms)).map (fun a=>W-Z4Z k wo ws a)
   have v41:Subperm l₂ res.2.1:=by
     apply Subperm.trans _ hsings.2.2.symm.subperm;let fbs:=(List.range r).filter (fun b=>
      mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W&&st.rM.testBit (2 ^ b))
     have v39:(H1.toList.map (Z3M ms)).Nodup:=
      List.Nodup.map_on (fun x hx y hy=>
       v4 v2 (qp.mp hx) (qp.mp hy)) H1.nodup_toList
     have v27:Subperm (H1.toList.map (Z3M ms)) (fbs.map (fun b=>2 ^ b)):=by
      apply List.Nodup.subperm v39;intro a ha;obtain ⟨A,hA,rfl⟩:=List.mem_map.mp ha;have v16:=qp.mp hA;have hAR:=v2 v16;have hAc:A.card=1:=(qF.mp v16).2;have har:Z3M ms A < 2 ^ r:=hr ▸ VK ms A;have v3:st.rM.testBit (Z3M ms A)=true:=(qF.mp hAR).2
      have v5:Z5o r (Z3M ms A)=1:=by
       have hAM:=hHM A (qSd.mp (v0 hAR)).1;rw[← hr,← Xs ms hn (Z3M ms A),ZH ms hn hAM];exact hAc
      obtain ⟨b,hbr,hpow⟩:=(YL r _ har).mp v5;have hremP:=(hinv.rem_spec (Z3M ms A)).mp v3;have v25:=hrem1 _ har v5 hremP.1;have v9':Z4Z k wo ws (Z3M ms A)< W:=hinv.rem_neg _ hremP.1;rw[List.mem_map];refine ⟨b,qB.mpr ⟨qR.mpr hbr,?_⟩,hpow.symm⟩;rw[← hpow];simp[v25,v9',v3]
     obtain ⟨l',hp',hsub'⟩:=v27;have v22:=hsub'.map (fun a=>W-Z4Z k wo ws a);dsimp only[fbs] at v22;rw[List.map_map] at v22;exact ⟨l'.map (fun a=>W-Z4Z k wo ws a),hp'.map _,v22⟩
   have hl₂_len:l₂.length≤ v1:=by simpa[l₂,q3] using v21
   have hv1_le3:v1≤ 3:=by dsimp[v1,v6];split_ifs <;> omega
   have v26:l₂.sum≤ t3v v1 rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2:=hzsp.2.2.2 l₂ v1 hv1_le3 (by simpa using v41) hl₂_len
   have hl₂_sum:l₂.sum=∑ A∈H1,(W-Z4Z k wo ws (Z3M ms A)):=by
     dsimp[l₂];rw[List.map_map];simp
   have v10:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))=
      (∑ A∈Hoth,(W-Z4Z k wo ws (Z3M ms A)))+
      ∑ A∈H1,(W-Z4Z k wo ws (Z3M ms A)):=by
     rw[← sum_sdiff v2]
   have vr1:rp.1=res.1:=by simpa[res] using hzsp.1
   have vr22:rp.2.2.1=res.2.2:=by simpa[res] using hzsp.2.2.1
   have v29:(if beq uC 2 then 3 else 2)-rp.1=v1:=by
     rw[vr1];dsimp[v1,v6];cases uC<;>simp
   have hdef_le:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤
      (st.rS-rp.2.2.1)+t3v ((if beq uC 2 then 3 else 2)-rp.1) rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2:=by
     rw[v29,vr22,v10,← hl₂_sum];omega
   have hadd:tP+st.cC*W+((st.rS-rp.2.2.1)+t3v ((if beq uC 2 then 3 else 2)-rp.1) rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2)≤ st.cP+tgtNeg:=by simpa[Nat.add_assoc] using hok
   have htot:tP+st.cC*W+∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤ tP+st.cC*W+((st.rS-rp.2.2.1)+t3v ((if beq uC 2 then 3 else 2)-rp.1) rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2):=Nat.add_le_add_left hdef_le _
   have:=le_trans htot hadd;omega
structure Z4w where
 r:Nat
 wo:Nat
 W:Nat
 ws:LN
 gS:LN
 pS:LN
structure Cfg where
 ba:Z4w
 k:Nat
 tg:LN
 tB:Nat
 mS:Nat
 uC:Nat
 fE:Bool:=false
 fN:Bool:=false
abbrev Cfg.r (c:Cfg):=c.ba.r
abbrev Cfg.W (c:Cfg):=c.ba.W
abbrev Cfg.wo (c:Cfg):=c.ba.wo
abbrev Cfg.ws (c:Cfg):=c.ba.ws
abbrev Cfg.gS (c:Cfg):=c.ba.gS
abbrev Cfg.pS (c:Cfg):=c.ba.pS
def zJf:LN->Nat->Nat
 | [],_=>0 | _ :: _,0=>0
 | i :: is,g+1=>let r:=zJf is (sr (g+1) 1);if beq (land (g+1) 1) 1 then lor (sl 1 i) r else r
lemma zJ0:∀ is,Z1J is 0=0 | []=>rfl | _ :: is=>by simp[Z1J,zJ0 is]
lemma zJe:∀ is g,zJf is g=Z1J is g
 | [],0=>rfl | [],g+1=>rfl | i :: is,0=>by simp[zJf,zJ0]
 | i :: is,g+1=>by
  dsimp only[zJf,Z1J];rw[zJe is _]
  have h1:sr (g+1) 1=(g+1)/2:=by change (g+1)>>> 1=_;rw[qSr,pow_one]
  have hm:land (g+1) 1=(g+1)% 2:=and_one_is_mod (g+1);rw[h1];simp only[hm]
  cases h:(g+1)% 2 with
  | zero=>rw[show beq 0 1=false from rfl];simp
  | succ k=>
   have hk:k=0:=by have:=mod_lt (g+1) (by omega:0 < 2);omega
   subst hk;rw[show beq 1 1=true from rfl];simp[qSl]
def qBf (gS p:LN):Bool:=gS.all (fun g=>gS.contains (zJf p g))
def Qb (gS p:LN):Bool:=gS.all (fun g=>gS.contains (Z1J p g))
lemma qBe (gS p:LN):qBf gS p=Qb gS p:=List.all_congr rfl fun g=>by rw[zJe]
def zOf (r:Nat) (p:LN):Bool:=beq p.length r&&p.Nodup&&p.all (fun i=>ble (i+1) r)
lemma zOe (r:Nat) (p:LN):zOf r p=Z3O r p:=by
 dsimp[zOf,Z3O]
 have h1:beq p.length r=(p.length==r):=by rw[Bool.eq_iff_iff];simp[beq_eq]
 have hlt (a b:Nat):(a+1≤ b)=(a < b):=propext Nat.succ_le_iff
 have h2:p.all (fun i=>ble (i+1) r)=p.all (· < r):=List.all_congr rfl fun i=>by rw[Bool.eq_iff_iff];simp[ble_eq,hlt]
 rw[h1,h2]
def zqf (ws p:LN):Bool:=(List.range ws.length).all (fun i=>beq (ws.getD i 0) (ws.getD (p.getD i 0) 0))
lemma zqe (ws p:LN):zqf ws p=Z3q ws p:=List.all_congr rfl fun i=>by rw[Bool.eq_iff_iff];simp[beq_eq]
def Z3U (b:Z4w):Bool:=
 ble b.r 7&&beq b.ws.length b.r&&b.gS.all (fun g=>ble (g+1) (sl 1 b.r))&&
  b.pS.all (fun c=>let p:=Z3p b.r c;zOf b.r p&&zqf b.ws p&&qBf b.gS p)
abbrev PT:=List (Nat × Nat)
def mL (pp:LN):Nat->Nat
 | 0=>0
 | i+1=>lor (mL pp i) (sl (Z3o pp i) (sl i 3))
def mH (pp:LN):Nat->Nat
 | 0=>0
 | i+1=>lor (mH pp i) (sl (Z3o pp (sl i 4)) (sl i 3))
def mNP (r:Nat) (pS:LN):PT:=
 pS.map (fun c=>let pp:=(Z3p r c).map (fun i=>sl 1 i);(mL pp 16,mH pp 8))
def nO (r c lo hi:Nat):Bool:=
 let pp:=(Z3p r c).map (fun i=>sl 1 i);beq lo (mL pp 16)&&beq hi (mH pp 8)
def bOk (b:Z4w) (cg:LN):Bool:=
 Z3U b&&(cg==Z4u b.gS)&&Z4v b.r b.gS cg
def cO (cf:Cfg):Bool:=
 let b:=cf.ba;(cf.mS != 0||cf.tg.isEmpty)&&(2*(cf.k*b.wo+b.ws.sum)< 65536)
def lN (loTab hiTab g:Nat):Nat:=
 land (sr loTab (sl (land g 15) 3)) 0x7f+
  land (sr hiTab (sl (sr g 4) 3)) 0x7f
def VPF (lo hi M:Nat):LN->Bool
 | []=>true
 | x :: xs=>if beq (land (sr M (lN lo hi x)) 1) 1 then VPF lo hi M xs else false
def fOrb (G:Nat) (bx:LN) (ex:Nat) (es:LN) (rep:Nat):Nat->PT->PT
 | _,[]=>[]
 | m,(lo,hi)::rest=>
  if beq m 0 then []
  else
   let y:=lN lo hi rep
   if beq (land (sr m y) 1) 0 then fOrb G bx ex es rep m rest
   else if VPF lo hi G bx&&VPF lo hi ex es then (lo,hi)::fOrb G bx ex es rep (Nat.xor m (sl 1 y)) rest
   else fOrb G bx ex es rep m rest
def mF (x:Nat):LN->Bool
 | []=>false
 | y :: ys=>if beq x y then true else mF x ys
def nF:LN->Bool
 | []=>true
 | x :: xs=>if mF x xs then false else nF xs
def YkF (n rj:Nat) (idxs ws gS:LN):Bool:=
 !(beq rj 0)&&beq idxs.length rj&&nF idxs&&idxs.all (fun i=>ble (i+1) n)&&gS.all (fun g=>mF (zJf idxs g) ws)
def Z3tF (mask:Nat) (gS Gs:LN) (idx:Nat):Option Nat:=
 if ble (idx+1) gS.length then gS[idx]? else (Gs[idx-gS.length]?).map (fun a=>a+mask)
def Z1OF (mask:Nat) (gS Gs:LN):LN->Option (LN)
 | []=>some []
 | idx :: rest=>match Z3tF mask gS Gs idx,Z1OF mask gS Gs rest with | some w,some ws=>some (w :: ws) | _,_=>none
def VLF (r k mS mask:Nat) (gS Gs:LN) (t:Nat) (wi:LN):Bool:=
 if beq t 0 then
  match wi with
  | [idx]=>if ble gS.length idx then match Gs[idx-gS.length]? with
   | some a=>!(beq k 0&&beq a 0)&&ble (k+zOo r a+1) mS | none=>false else false
  | _=>false
 else match Z1OF mask gS Gs wi with
  | none=>false
  | some ws=>let n:=r+k
   if beq t 34 then match ws with
    | [w0,w1,w2]=>!(beq w0 w1)&&!(beq w0 w2)&&!(beq w1 w2)&&beq (zOo n w0) 3&&beq (zOo n w1) 3&&beq (zOo n w2) 3&&ble (zOo n (Z5p (Z5p w0 w1) w2)) 5
    | _=>false
   else if beq t 35 then match ws with
    | [w0,w1,w2,w3]=>!(beq w0 w1)&&!(beq w0 w2)&&!(beq w0 w3)&&!(beq w1 w2)&&!(beq w1 w3)&&!(beq w2 w3)&&beq (zOo n w0) 3&&beq (zOo n w1) 3&&beq (zOo n w2) 3&&beq (zOo n w3) 3&&ble (zOo n (Z5p (Z5p (Z5p w0 w1) w2) w3)) 6
    | _=>false
   else YkF n (Z4Y t) (Z3R n t ws) ws (Z3Q t)
def Z4x (M y:Nat):Nat:=lor M (sl 1 y)
def VQ (n:Nat):Nat->bS->LN × bS
 | 0,bs=>([],bs)
 | m+1,bs=>let (v,bs1):=bs.rB n;let (vs,bs2):=VQ n m bs1;(v :: vs,bs2)
def Z4y:Nat->Nat
 | 0=>1|34=>3|35=>4|1=>3|2=>4|3=>4|4=>2|5=>3|6=>5|7=>6|8=>4|9=>4|10=>4|11=>3|12=>3|13=>3|14=>4|16=>3|17=>2|18=>2|20=>2|22=>2|24=>2|25=>1|26=>3|27=>3|28=>2|29=>2|30=>2|31=>2|32=>1|_=>0
def VR (cf:Cfg) (cg:LN) (sings:List (Nat × Nat)) (pt:PT) (pV mask:Nat):
 Nat->bS->Z4_->LN->Nat->LN->Nat->Nat->Option bS
 | 0,_,_,_,_,_,_,_=>none
 | fuel+1,bs,st,bx,ex,es,tP,tN=>
  let b:=cf.ba
  if Z3T b.W cf.uC tP tN sings st then some bs
  else let (b0,bs1):=bs.rB1
   match b0 with
   | 0=>let (x,bs2):=bs1.rB b.r
    if beq (land (sr st.rM x) 1) 0 then none
    else match VR cf cg sings pt pV mask fuel bs2 (Xy b.W pV cg st x) (x :: bx) ex es tP tN with
     | none=>none
     | some bs4=>VR cf cg sings pt pV mask fuel bs4 (Z51 b.W pV st x) bx (Z4x ex x) (x :: es) tP tN
   | _=>let (b1,bs2):=if cf.tg.isEmpty then (0,bs1) else bs1.rB1
    match b1 with
    | 0=>let (rep,bs3):=bs2.rB b.r
     if beq (land (sr st.rM rep) 1) 0 then none
     else let pps:=fOrb st.G bx ex es rep (Nat.xor st.rM (sl 1 rep)) pt
      match VR cf cg sings pt pV mask fuel bs3 (Xy b.W pV cg st rep) (rep :: bx) ex es tP tN with
      | none=>none
      | some bs7=>let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
       VR cf cg sings pt pV mask fuel bs7 (Z4t b.W pV st xs) bx (xs.foldl Z4x ex) (xs++es) tP tN
    | _=>let (x,bs3):=bs2.rB b.r;let (tIdx,bs4):=bs3.rB cf.tB
     match cf.tg[tIdx]? with
     | some t=>if beq (land (sr st.rM x) 1) 0 then none
      else let st1:=Xy b.W pV cg st x;let wb:=Z3n (b.gS.length+st1.Gs.length);let (wi,bs5):=VQ wb (Z4y t) bs4
       if VLF b.r cf.k cf.mS mask b.gS st1.Gs t wi then
        VR cf cg sings pt pV mask fuel bs5 (Z51 b.W pV st x) bx (Z4x ex x) (x :: es) tP tN else none
     | none=>none
def Z4z (r k wo W mS:Nat) (fN:Bool) (ws:LN):Nat × Nat:=
 (List.range (2 ^ r)).foldl (fun (m,sm) a=>let p:=zZf k wo ws a
  if (!fN||a != 0)&&(if k==0&&a==0 then true else mS≤ k+zOo r a)&&p < W then (m+2 ^ a,sm+(W-p)) else (m,sm)) (0,0)
def Z3V (r k wo W mS:Nat) (ws:LN):List (Nat × Nat):=Z4i k wo W mS ws (List.range r)
def Z3W (cf:Cfg) (cg:LN) (pV:Nat):Z4_ × LN:=
 let b:=cf.ba;let (rm0,rs0):=Z4z b.r cf.k b.wo b.W cf.mS cf.fN b.ws;let v0:Z4_:=⟨0,[],0,0,rm0,rs0⟩
 if cf.mS==0 then (v0,[])
 else if cf.k==0||cf.fE then (Xy b.W pV cg v0 0,[0])
 else if cf.k==12-b.r then let top:=sl 1 b.r - 1;(Xy b.W pV cg v0 top,[top])
 else (v0,[])
def Z3X (cf:Cfg) (cg:LN) (pt:PT) (words:LN) (tP tN:Nat):Bool:=
 let b:=cf.ba
 cO cf&&
  let pV:=mkPv cf.k b.wo b.ws (sl 1 b.r);let mask:=sl (sl 1 cf.k - 1) b.r;let (st0,bxs0):=Z3W cf cg pV
  (VR cf cg (Z3V b.r cf.k b.wo b.W cf.mS b.ws) pt pV mask 64 (bS.init words) st0 bxs0 0 [] tP tN).isSome
inductive Skel
 | leaf (idx:Nat)
 | branch (x:Nat) (s1 s0:Skel)
 | orbit (rep:Nat) (s1 s0:Skel)
 | elim (x t:Nat) (wi:LN) (s0:Skel)
def hIn (lo hi:Nat):Skel->Bool
 | .leaf j=>ble lo j&&ble (j+1) hi
 | .branch _ s1 s0=>hIn lo hi s1||hIn lo hi s0
 | .orbit _ s1 s0=>hIn lo hi s1||hIn lo hi s0
 | .elim _ _ _ s0=>hIn lo hi s0
inductive ASk
 | empty
 | leaf (idx:Nat)
 | branch (x:Nat) (s1 s0:ASk)
 | orbit (rep:Nat) (s1 s0:ASk)
 | elim (x t:Nat) (wi:LN) (s0:ASk)
def mAS (lo hi:Nat):Skel->ASk
 | .leaf j=>if ble lo j&&ble (j+1) hi then .leaf j else .empty
 | .branch x s1 s0=>
  match mAS lo hi s1,mAS lo hi s0 with
  | .empty,.empty=>.empty
  | a1,a0=>.branch x a1 a0
 | .orbit rep s1 s0=>
  match mAS lo hi s1,mAS lo hi s0 with
  | .empty,.empty=>.empty
  | a1,a0=>.orbit rep a1 a0
 | .elim x t wi s0=>
  match mAS lo hi s0 with
  | .empty=>.empty
  | a0=>.elim x t wi a0
def ZTG (cf:Cfg) (cg:LN) (sings:List (Nat × Nat)) (pt:PT) (pV mask tP tN lo:Nat) (wss:List (LN)):
 ASk->Z4_->LN->Nat->LN->Bool
 | .empty,_,_,_,_=>true
 | .leaf j,st,bx,ex,es=>
  match wss[j-lo]? with | none=>false | some ws=>(VR cf cg sings pt pV mask 64 (bS.init ws) st bx ex es tP tN).isSome
 | .branch x a1 a0,st,bx,ex,es=>
  if beq (land (sr st.rM x) 1) 0 then false
  else ZTG cf cg sings pt pV mask tP tN lo wss a1 (Xy cf.W pV cg st x) (x :: bx) ex es&&
   ZTG cf cg sings pt pV mask tP tN lo wss a0 (Z51 cf.W pV st x) bx (Z4x ex x) (x :: es)
 | .orbit rep a1 a0,st,bx,ex,es=>
  if beq (land (sr st.rM rep) 1) 0 then false
  else let pps:=fOrb st.G bx ex es rep (Nat.xor st.rM (sl 1 rep)) pt
   ZTG cf cg sings pt pV mask tP tN lo wss a1 (Xy cf.W pV cg st rep) (rep :: bx) ex es&&
    match a0 with
    | .empty=>true
    | _=>let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
     ZTG cf cg sings pt pV mask tP tN lo wss a0 (Z4t cf.W pV st xs) bx (xs.foldl Z4x ex) (xs++es)
 | .elim x t wi a0,st,bx,ex,es=>
  if beq (land (sr st.rM x) 1) 0||!(cf.tg.contains t) then false
  else let st1:=Xy cf.W pV cg st x
   if VLF cf.r cf.k cf.mS mask cf.gS st1.Gs t wi then
    ZTG cf cg sings pt pV mask tP tN lo wss a0 (Z51 cf.W pV st x) bx (Z4x ex x) (x :: es) else false
def ZT (cf:Cfg) (cg:LN) (pt:PT) (sk:Skel) (lo:Nat) (wss:List (LN)) (tP tN:Nat):Bool:=
 let b:=cf.ba
 cO cf&&
  let pV:=mkPv cf.k b.wo b.ws (sl 1 b.r);let mask:=sl (sl 1 cf.k - 1) b.r;let (st0,bxs0):=Z3W cf cg pV;let sings:=Z3V b.r cf.k b.wo b.W cf.mS b.ws
  ZTG cf cg sings pt pV mask tP tN lo wss (mAS lo (lo+wss.length) sk) st0 bxs0 0 []
def Z1T:Skel->LN
 | .leaf i=>[i]
 | .branch _ s1 s0=>Z1T s1++Z1T s0
 | .orbit _ s1 s0=>Z1T s1++Z1T s0
 | .elim _ _ _ s0=>Z1T s0
def pF (F:SS) (M K:SF):
 SS:=
 (F.filter (fun X=>X \ M=K)).image (fun X=>X∩M)
lemma pFS (F:SS) (M K:SF):
 ∀ A∈pF F M K,A⊆M:=by
 intro A hA;obtain ⟨X,_,rfl⟩:=qI.mp hA;exact inter_subset_right
lemma projFiber_op {F:SS} (hc:∀ X∈F,∀ Y∈F,X∪Y∈F)
 {M V:SF} (hVF:V∈F) (hVM:V⊆M) (K:SF):
 ∀ A∈pF F M K,A∪V∈pF F M K:=by
 intro A hA;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;refine qI.mpr ⟨X∪V,qF.mpr ⟨hc X hXF V hVF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,qi.mpr hVM,union_empty]
 · rw[qq,inter_eq_left.mpr hVM]
lemma ZB {e:Equiv.Perm (Fin 12)} {M K:SF}
 (he_out:∀ a∉M,e a=a) (F:SS):
 pF (F.image (Finset.image e.symm)) M K=
  (pF F M K).image (Finset.image e.symm):=by
 have v0:∀ a∉M,e.symm a=a:=fun a ha=>
  (e.symm_apply_eq).mpr (he_out a ha).symm
 have v1:∀ a∈M,e.symm a∈M:=by
  intro a ha;by_contra hnot;have:=he_out (e.symm a) hnot;rw[e.apply_symm_apply] at this;exact hnot (this ▸ ha)
 have v2:∀ X:SF,(X.image e.symm)\ M=X \ M:=by
  intro X;ext a;simp only[qSd,qI];constructor
  · rintro ⟨⟨b,hb,rfl⟩,hna⟩
    have v5:b∉M:=fun hm=>hna (v1 b hm);rw[v0 b v5];exact ⟨hb,v5⟩
  · rintro ⟨haX,hna⟩;exact ⟨⟨a,haX,v0 a hna⟩,hna⟩
 have v3:∀ X:SF,(X.image e.symm)∩M=(X∩M).image e.symm:=by
  intro X;ext a;simp only[mem_inter,qI];constructor
  · rintro ⟨⟨b,hb,rfl⟩,haM⟩
    have v4:b∈M:=by by_contra hnb;rw[v0 b hnb] at haM;exact hnb haM
    exact ⟨b,⟨hb,v4⟩,rfl⟩
  · rintro ⟨b,⟨hbX,v4⟩,rfl⟩;exact ⟨⟨b,hbX,rfl⟩,v1 b v4⟩
 ext A;simp only[pF,qI,qF];constructor
 · rintro ⟨Y,⟨⟨X,hXF,rfl⟩,hYK⟩,rfl⟩
   rw[v2] at hYK;rw[v3];exact ⟨X∩M,⟨X,⟨hXF,hYK⟩,rfl⟩,rfl⟩
 · rintro ⟨B,⟨⟨X,⟨hXF,hXK⟩,rfl⟩,rfl⟩⟩
   exact ⟨X.image e.symm,⟨⟨X,hXF,rfl⟩,by rw[v2,hXK]⟩,v3 X⟩
structure Z3Z (cf:Cfg) (ms ks:LF) (wf:WF)
 (F H:SS):Prop where
 hnF:(ms++ks).Nodup
 hr:ms.length=cf.r
 hk:ks.length=cf.k
 hws:cf.ws=ms.map wf
 hF_uc:∀ X∈F,∀ Y∈F,X∪Y∈F
 hFl:cf.mS≠0->∀ X∈F,X.Nonempty->cf.mS≤ X.card
 hFp:∀ t∈cf.tg,t≠0->¬ Z3r t F
 hgf:cf.mS≠0->∀ g∈cf.gS,Z3L ms g∈F
 hHe:H=pF F ms.toFinset ks.toFinset
 hHo:∀ g∈cf.gS,∀ A∈H,A∪Z3L ms g∈H
 hH_allowed:cf.mS≠0->∀ A∈H,
  (cf.k=0∧A=∅)∨cf.mS≤ cf.k+A.card
 hcp:cf.uC≠0->
  (H.filter (fun A=>A.card=1)).card≤ (if cf.uC=2 then 3 else 2)
 hno0:cf.fN=true->∅∉H
lemma XC {cf:Cfg} {ms ks:LF} {wf:WF}
 {F H:SS} (hs:Z3Z cf ms ks wf F H)
 {p:LN} (hv:Z3O cf.r p=true)
 (hg:Qb cf.gS p=true):
 let v0:ms.Nodup:=(qV.mp hs.hnF).1;let e:=Z3P ms v0 p (hs.hr ▸ hv)
 Z3Z cf ms ks wf (F.image (Finset.image e.symm)) (H.image (Finset.image e.symm)):=by
 intro v0 e;have v3:∀ a∉ms.toFinset,e a=a:=fun a ha=>
  Ya ms v0 p (hs.hr ▸ hv) (fun hm=>ha (qM.mpr hm))
 refine ⟨hs.hnF,hs.hr,hs.hk,hs.hws,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro X' hX' Y' hY';obtain ⟨X,hXF,rfl⟩:=qI.mp hX';obtain ⟨Y,hYF,rfl⟩:=qI.mp hY';rw[← image_union];exact qI.mpr ⟨X∪Y,hs.hF_uc X hXF Y hYF,rfl⟩
 · intro hms X' hX' hne;obtain ⟨X,hXF,rfl⟩:=qI.mp hX';rw[qK _ e.symm.injective];exact hs.hFl hms X hXF (by simpa using hne)
 · intro t ht htn hp;exact hs.hFp t ht htn (Yj e.symm hp)
 · intro hms g hgg
   have v4:Z1J p g∈cf.gS:=by simpa[qCm] using (qE.mp hg) g hgg
   have v5:Z3L ms (Z1J p g)∈F:=hs.hgf hms _ v4;have v1:(Z3L ms g).image e=Z3L ms (Z1J p g):=
    ZK ms v0 p (hs.hr ▸ hv) g
   have v2:((Z3L ms g).image e).image e.symm=Z3L ms g:=by ext x;simp
   rw[← v2,v1];exact qI.mpr ⟨_,v5,rfl⟩
 · rw[hs.hHe,ZB v3]
 · intro g hgg A' hA';obtain ⟨A,hAH,rfl⟩:=qI.mp hA'
   have v4:Z1J p g∈cf.gS:=by simpa[qCm] using (qE.mp hg) g hgg
   have v1:(Z3L ms g).image e=Z3L ms (Z1J p g):=
    ZK ms v0 p (hs.hr ▸ hv) g
   have v2:((Z3L ms g).image e).image e.symm=Z3L ms g:=by ext x;simp
   have hU:A∪Z3L ms (Z1J p g)∈H:=hs.hHo _ v4 A hAH;rw[← v2,v1,← image_union];exact qI.mpr ⟨_,hU,rfl⟩
 · intro hms A' hA';obtain ⟨A,hAH,rfl⟩:=qI.mp hA';rw[qK _ e.symm.injective,image_eq_empty];exact hs.hH_allowed hms A hAH
 · intro huc;have v6:(H.image (Finset.image e.symm)).filter (fun A=>A.card=1)=
    (H.filter (fun A=>A.card=1)).image (Finset.image e.symm):=by
    ext A;simp only[qF,qI];constructor
    · rintro ⟨⟨B,hBH,rfl⟩,hc1⟩
      rw[qK _ e.symm.injective] at hc1;exact ⟨B,⟨hBH,hc1⟩,rfl⟩
    · rintro ⟨B,⟨hBH,hc1⟩,rfl⟩
      exact ⟨⟨B,hBH,rfl⟩,by rw[qK _ e.symm.injective];exact hc1⟩
   rw[v6,qK _ (image_injective e.symm.injective)];exact hs.hcp huc
 · intro hne h0;obtain ⟨A,hAH,hAe⟩:=qI.mp h0;exact hs.hno0 hne ((image_eq_empty.mp hAe)▸ hAH)
def Z3_ (r k wo W mS:Nat) (fN:Bool) (ws:LN) (a:Nat):Bool:=
 a < 2 ^ r&&(!fN||a != 0)&&
  (if k==0&&a==0 then true else mS≤ k+Z5o r a)&&Z4Z k wo ws a < W
lemma Ye (P:Nat->Bool) (f:Nat->Nat):
 ∀ (l:LN) (m sm:Nat),
  l.Nodup->(∀ a∈l,m.testBit a=false)->
  let res:=l.foldl (fun (m,sm) a=>
   if P a then (m+2 ^ a,sm+f a) else (m,sm)) (m,sm)
  (∀ x,res.1.testBit x=true↔m.testBit x=true∨(x∈l∧P x=true))∧
  res.2=sm+∑ x∈l.toFinset.filter (fun a=>P a=true),f x
 | [],_,_,_,_=>by simp
 | a :: as,m,sm,hnd,hfresh=>by
  rw[q4] at hnd;have v3:m.testBit a=false:=hfresh a qG;dsimp only[List.foldl_cons];by_cases hPa:P a=true
  · simp only[hPa,↓reduceIte]
    have v2:∀ y∈as,(m+2 ^ a).testBit y=false:=by
     intro y hy;rw[ZF a m y v3];have v5:y≠a:=fun h=>hnd.1 (h ▸ hy);simp[v5,hfresh y (qO a hy)]
    have ih:=Ye P f as (m+2 ^ a) (sm+f a) hnd.2 v2;refine ⟨fun x=>?_,?_⟩
    · rw[ih.1 x,ZF a m x v3]
      by_cases hxa:x=a
      · subst hxa;simp[hPa]
      · simp only[qOr,qD,qC,hxa,false_or]
    · have v0:(a :: as).toFinset.filter (fun x=>P x=true)=
       insert a (as.toFinset.filter (fun x=>P x=true)):=by
       ext y;simp only[qF,qM,qC,qo];constructor
       · rintro ⟨rfl|hy,hPy⟩;left;rfl;right;exact ⟨hy,hPy⟩
       · rintro (rfl|⟨hy,hPy⟩);exact ⟨Or.inl rfl,hPa⟩;exact ⟨Or.inr hy,hPy⟩
      have v4:a∉as.toFinset.filter (fun x=>P x=true):=fun h=>
       hnd.1 (qM.mp (qF.mp h).1)
      rw[ih.2,v0,sum_insert v4];omega
  · have v1:P a=false:=qEf.mpr hPa;simp only[v1,qFl,↓reduceIte];have ih:=Ye P f as m sm hnd.2
     (fun y hy=>hfresh y (qO a hy))
    refine ⟨fun x=>?_,?_⟩
    · rw[ih.1 x,qC];constructor
      · rintro (hm|⟨hx,hPx⟩);exact Or.inl hm;exact Or.inr ⟨Or.inr hx,hPx⟩
      · rintro (hm|⟨rfl|hx,hPx⟩)
        · exact Or.inl hm
        · exact False.elim (false_ne_true (v1 ▸ hPx))
        · exact Or.inr ⟨hx,hPx⟩
    · have v0:(a :: as).toFinset.filter (fun x=>P x=true)=
       as.toFinset.filter (fun x=>P x=true):=by
       ext y;simp only[qF,qM,qC];constructor
       · rintro ⟨rfl|hy,hPy⟩
         · exact False.elim (false_ne_true (v1 ▸ hPy))
         · exact ⟨hy,hPy⟩
       · rintro ⟨hy,hPy⟩;exact ⟨Or.inr hy,hPy⟩
      rw[ih.2,v0]
lemma VT (r k wo W mS:Nat) (fN:Bool) (ws:LN):
 let rm:=Z4z r k wo W mS fN ws
 (∀ a,rm.1.testBit a=true↔Z3_ r k wo W mS fN ws a=true)∧
 rm.2=∑ a∈(Finset.range (2 ^ r)).filter (fun a=>rm.1.testBit a),
  (W-Z4Z k wo ws a):=by
 let P:=fun a=>(!fN||a != 0)&&
  (if k==0&&a==0 then true else mS≤ k+Z5o r a)&&Z4Z k wo ws a < W
 have h:=Ye P (fun a=>W-Z4Z k wo ws a)
  (List.range (2 ^ r)) 0 0 List.nodup_range (fun _ _=>zero_testBit _)
 have v0:Z4z r k wo W mS fN ws=
  (List.range (2 ^ r)).foldl (fun (m,sm) a=>
   if P a then (m+2 ^ a,sm+(W-Z4Z k wo ws a)) else (m,sm)) (0,0):=by
  dsimp[Z4z];simp only[z4e,z5o,P]
 change let rm:=Z4z r k wo W mS fN ws;_;refine ⟨fun a=>?_,?_⟩
 · rw[v0,h.1 a];simp only[zero_testBit,qFl,false_or,qR,Z3_,P,
    qA,qD]
   tauto
 · rw[v0,h.2,zero_add]
   congr 1;ext a;simp only[qF,qM,qR,qMr];have h1:=h.1 a;simp only[zero_testBit,qFl,false_or,qR] at h1;rw[h1];tauto
lemma Z40:∀ r,Z5o r 0=0
 | 0=>rfl
 | r+1=>by simp[Z5o,Z40 r]
lemma Z3w {r k wo W mS:Nat} {fne:Bool} {ws:LN} {a:Nat}
 (h:Z3_ r k wo W mS fne ws a=true):a < 2 ^ r:=by
 simp only[Z3_,qA,qD] at h;exact h.1.1.1
lemma Z1U {r k wo W mS:Nat} {fne:Bool} {ws:LN} {a:Nat}
 (h:Z3_ r k wo W mS fne ws a=true):Z4Z k wo ws a < W:=by
 simp only[Z3_,qA,qD] at h;exact h.2
lemma VU {r k wo W mS:Nat} {fne:Bool} {ws:LN} {a:Nat}
 (hpop:Z5o r a=1) (h:Z3_ r k wo W mS fne ws a=true):mS≤ k+1:=by
 have v1:a≠0:=by intro h0;subst h0;simp[Z40] at hpop
 simp only[Z3_,qA,qD] at h;have h1:=h.1.2
 have v0:¬ ((k==0)=true∧(a==0)=true):=by simp[v1]
 rw[if_neg v0,qD] at h1;omega
lemma VV {cf:Cfg} {ms ks:LF} {wf:WF}
 {F H:SS} (hs:Z3Z cf ms ks wf F H)
 {A:SF} (hAH:A∈H)
 (hlt:Z4Z cf.k cf.wo (ms.map wf) (Z3M ms A)< cf.W):
 Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN cf.ws
  (Z3M ms A)=true:=by
 have v0:ms.Nodup:=(qV.mp hs.hnF).1;have v2:A⊆ms.toFinset:=pFS F ms.toFinset ks.toFinset A (hs.hHe ▸ hAH);have v3:Z3M ms A < 2 ^ cf.r:=hs.hr ▸ VK ms A;simp only[Z3_,qA,qD];refine ⟨⟨⟨v3,?_⟩,?_⟩,hs.hws ▸ hlt⟩
 · cases hne:cf.fN
   · simp
   · have v4:A≠∅:=fun hAe=>hs.hno0 hne (hAe ▸ hAH)
     have v1:Z3M ms A≠0:=fun hm=>v4 (by
      rw[← ZH ms v0 v2,hm,Xr])
     simp[v1]
 · by_cases hms:cf.mS=0
   · split_ifs
     · rfl
     · rw[qD,hms];exact zero_le _
   · have v5:=hs.hH_allowed hms A hAH
     have hcard:Z5o cf.r (Z3M ms A)=A.card:=by rw[← hs.hr,← Xs ms v0,ZH ms v0 v2]
     rcases v5 with ⟨hk0,hAe⟩|hle
     · have v1:Z3M ms A=0:=by
        rw[hAe];simpa[Xr] using ZI ms v0 (two_pow_pos _)
       simp[hk0,v1]
     · split_ifs
       · rfl
       · rw[qD];omega
lemma Y2 {cf:Cfg} {ms ks:LF} {wf:WF}
 {F H:SS} (hs:Z3Z cf ms ks wf F H):
 ∀ A∈H,∀ B∈H,A∪B∈H:=by
 intro A hA B hB;rw[hs.hHe] at hA hB ⊢;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨Y,hYf,rfl⟩:=qI.mp hB;obtain ⟨hXF,hXK⟩:=qF.mp hXf;obtain ⟨hYF,hYK⟩:=qF.mp hYf;refine qI.mpr ⟨X∪Y,qF.mpr ⟨hs.hF_uc X hXF Y hYF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,hYK,union_idempotent]
 · exact qq X Y ms.toFinset
structure Z4m (cf:Cfg) (ms:LF) (H:SS) (cg:LN) (st:Z4_) (bx:LN) (ex:Nat) (es:LN):Prop where
 core:Z4d cf.r cf.k cf.wo cf.W cf.ws ms H es
  (Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN cf.ws) st
 s_cg:∀ a∈st.Gs,∀ g∈cg,(a|||g)∈st.Gs
 s_uc:∀ a∈st.Gs,∀ b∈st.Gs,(a|||b)∈st.Gs
 bL:∀ y∈bx,y < 2 ^ cf.r
 bG:∀ (p Ms:LN),Z3O cf.r p=true->Qb cf.gS p=true->
  (∀ a∈Ms,∀ g∈cg,(a|||g)∈Ms)->(∀ a∈Ms,∀ b∈Ms,(a|||b)∈Ms)->
  (∀ y∈bx,Z1J p y∈Ms)->∀ a∈st.Gs,Z1J p a∈Ms
 eL:∀ y∈es,y < 2 ^ cf.r
 eB:∀ a,ex.testBit a=true↔a∈es
 eH:∀ y∈es,Z3L ms y∉H
lemma YN (M y a:Nat):(Z4x M y).testBit a=true↔M.testBit a=true∨a=y:=by
 dsimp[Z4x];change (M|||1 <<< y).testBit a=true↔_;rw[testBit_lor,qSl,qZ,qk];by_cases ha:a=y
 · subst ha;simp
 · simp[ha,Ne.symm ha]
lemma Qd (xs:LN) (ex a:Nat):(xs.foldl Z4x ex).testBit a=true↔ex.testBit a=true∨a∈xs:=by
 induction xs generalizing ex with | nil=>simp | cons x xs ih=>simp only[List.foldl_cons,qC];rw[ih (Z4x ex x),YN];tauto
lemma XA:∀ {r:Nat} {p:LN} {x:Nat},(∀ j∈p,j < r)->Z1J p x < 2 ^ r
 | _,[],_,_=>by dsimp[Z1J];exact two_pow_pos _
 | r,j :: js,x,hp=>by
  have hj:j < r:=hp j qG;have v0:=XA (r:=r) (p:=js) (x:=x/2) (fun w hw=>hp w (qO j hw));dsimp[Z1J];apply q5 _ v0;split_ifs
  · exact pow_lt_pow_right (by omega) hj
  · exact two_pow_pos _
lemma zJl:∀ (p:LN) (u v:Nat),Z1J p (u|||v)=Z1J p u|||Z1J p v
 | [],u,v=>by simp[Z1J]
 | i :: is,u,v=>by
  dsimp[Z1J]
  have hd:(u|||v)/2=u/2|||v/2:=q8 fun j=>by change ((u|||v)>>> 1).testBit j=(u >>> 1|||v >>> 1).testBit j;simp[testBit_shiftRight]
  have hm:(u|||v)% 2=1↔(u % 2=1∨v % 2=1):=by
   have tb:∀ a:Nat,a % 2=1↔a.testBit 0=true:=fun a=>by rw[testBit_zero];cases qn a with | inl h=>simp[h] | inr h=>simp[h]
   rw[tb,tb,tb,testBit_lor,qOr]
  rw[hd,zJl is];by_cases hu:u % 2=1 <;> by_cases hv:v % 2=1
  · have huv:(u|||v)% 2=1:=hm.mpr (Or.inl hu);simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor];cases (2 ^ i).testBit j <;> cases (Z1J is (u/2)).testBit j <;> cases (Z1J is (v/2)).testBit j <;> rfl
  · have huv:(u|||v)% 2=1:=hm.mpr (Or.inl hu);simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor,zero_testBit];cases (2 ^ i).testBit j <;> cases (Z1J is (u/2)).testBit j <;> cases (Z1J is (v/2)).testBit j <;> rfl
  · have huv:(u|||v)% 2=1:=hm.mpr (Or.inr hv);simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor,zero_testBit];cases (2 ^ i).testBit j <;> cases (Z1J is (u/2)).testBit j <;> cases (Z1J is (v/2)).testBit j <;> rfl
  · have huv:¬((u|||v)% 2=1):=fun h=>by rcases hm.mp h with h1|h1<;>contradiction
    simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor,zero_testBit];rfl
lemma Z3v {b:Z4w} (hv:Z3U b=true):b.r≤ 7:=by dsimp[Z3U] at hv;simp only[qA,ble_eq] at hv;exact hv.1.1.1
lemma Qe {b:Z4w} (hv:Z3U b=true):∀ g∈b.gS,g < 2 ^ b.r:=by dsimp[Z3U] at hv;simp only[qA,qE,ble_eq] at hv;intro g hg;have:=hv.1.2 g hg;rw[qSl,qZ] at this;omega
lemma XB {b:Z4w} (hv:Z3U b=true) {c:Nat} (hc:c∈b.pS):let p:=Z3p b.r c;Z3O b.r p=true∧Z3q b.ws p=true∧Qb b.gS p=true:=by dsimp[Z3U] at hv;simp only[qA,qE,zOe,zqe,qBe] at hv;have h:=hv.2 c hc;exact ⟨h.1.1,h.1.2,h.2⟩
lemma ZN {cf:Cfg} (ht:(cf.mS != 0||cf.tg.isEmpty)=true) (hms:cf.mS=0):cf.tg=[]:=by simp only[qOr,bne_iff_ne,ne_eq,List.isEmpty_iff] at ht;exact ht.resolve_left (fun h=>h hms)
lemma ZO {α β:Type*} (P:β->Prop) (f:List β->α->List β) (l₀:List α) (hf:∀ acc x,x∈l₀->(∀ y∈acc,P y)->∀ y∈f acc x,P y):
 ∀ (l:List α) (acc:List β),(∀ x∈l,x∈l₀)->(∀ y∈acc,P y)->∀ y∈l.foldl f acc,P y
 | [],_, _,h=>h
 | a :: as,acc,hl,h=>ZO P f l₀ hf as (f acc a) (fun x hx=>hl x (qO a hx)) (hf acc a (hl a qG) h)
lemma zJz {r:Nat} {gS cg:LN} {p:LN} (hg_lt:∀ g∈gS,g < 2 ^ r) (_hp:Z3O r p=true) (hqb:Qb gS p=true) (hcg:Z4v r gS cg=true):
 ∀ g∈Z4u gS,Z1J p g∈cg:=by
 have huc:=VM hcg;let P:=fun g=>g < 2 ^ r∧Z1J p g∈cg;have v3:2 ^ r < 256:=by have:2 ^ r≤ 2 ^ 7:=qPl (by omega) huc.1;omega
 have v2:∀ a b,P a->P b->P (or7 a b):=fun a b ha hb=>by rw[Z3m (lt_trans ha.1 v3) (lt_trans hb.1 v3)];refine ⟨q5 ha.1 hb.1,?_⟩;rw[zJl];exact huc.2.2.2 _ ha.2 _ hb.2
 have vbase:∀ g∈gS,P g:=fun g hg=>⟨hg_lt g hg,huc.2.2.1 _ (by simpa[qCm] using (qE.mp hqb) g hg)⟩
 have v0:∀ (acc:LN) u,P u->(∀ y∈acc,P y)->∀ y∈(if acc.contains u then acc else acc++[u]),P y:=fun acc u hu hacc y hy=>by
  split_ifs at hy
  · exact hacc y hy
  · rcases mem_append.mp hy with hy'|hy'
    · exact hacc y hy'
    · simp only[List.mem_singleton] at hy';exact hy' ▸ hu
 have v1:∀ (cur:LN),(∀ z∈cur,P z)->∀ y∈Z1P gS cur,P y:=fun cur hcur=>by
  let f1:=fun acc z=>gS.foldl (fun acc2 g=>let u:=or7 z g;if acc2.contains u then acc2 else acc2++[u]) acc;let c1:=cur.foldl f1 cur;have v4:∀ y∈c1,P y:=ZO P f1 cur (fun acc z hz hacc=>ZO P _ gS (fun acc2 g hg hacc2=>v0 acc2 (or7 z g) (v2 z g (hcur z hz) (vbase g hg)) hacc2) gS acc (fun _ h=>h) hacc) cur cur (fun _ h=>h) hcur;exact ZO P _ c1 (fun acc z hz hacc=>ZO P _ c1 (fun acc2 w hw hacc2=>v0 acc2 (or7 z w) (v2 z w (v4 z hz) (v4 w hw)) hacc2) c1 acc (fun _ h=>h) hacc) c1 c1 (fun _ h=>h) v4
 let c0:=gS.foldl (fun acc g=>if acc.contains g then acc else acc++[g]) []
 have v6:∀ y∈c0,P y:=ZO P _ gS (fun acc g hg hacc=>v0 acc g (vbase g hg) hacc) gS [] (fun _ h=>h) (fun _ h=>by simp at h)
 intro g hg;exact (v1 _ (v1 c0 v6) g hg).2
lemma Z3x {r:Nat} (hr:r≤ 7) {ms:LF} {H:SS} {gS:LN} (hg_lt:∀ g∈gS,g < 2 ^ r) (hg_op:∀ g∈gS,∀ A∈H,A∪Z3L ms g∈H):
 ∀ g∈Z4u gS,∀ A∈H,A∪Z3L ms g∈H:=by
 let P:=fun g=>g < 2 ^ r∧∀ A∈H,A∪Z3L ms g∈H;have v3:2 ^ r < 256:=by have:2 ^ r≤ 2 ^ 7:=qPl (by omega) hr;omega
 have v2:∀ a b,P a->P b->P (or7 a b):=fun a b ha hb=>by rw[Z3m (lt_trans ha.1 v3) (lt_trans hb.1 v3)];refine ⟨q5 ha.1 hb.1,fun A hA=>?_⟩;rw[Q3,← union_assoc];exact hb.2 _ (ha.2 A hA)
 have v0:∀ (acc:LN) u,P u->(∀ y∈acc,P y)->∀ y∈(if acc.contains u then acc else acc++[u]),P y:=fun acc u hu hacc y hy=>by
  split_ifs at hy
  · exact hacc y hy
  · rcases mem_append.mp hy with hy'|hy'
    · exact hacc y hy'
    · simp only[List.mem_singleton] at hy';exact hy' ▸ hu
 have v1:∀ (cur:LN),(∀ z∈cur,P z)->∀ y∈Z1P gS cur,P y:=fun cur hcur=>by
  let f1:=fun acc z=>gS.foldl (fun acc2 g=>let u:=or7 z g;if acc2.contains u then acc2 else acc2++[u]) acc;let c1:=cur.foldl f1 cur;have v4:∀ y∈c1,P y:=ZO P f1 cur (fun acc z hz hacc=>ZO P _ gS (fun acc2 g hg hacc2=>v0 acc2 (or7 z g) (v2 z g (hcur z hz) ⟨hg_lt g hg,hg_op g hg⟩) hacc2) gS acc (fun _ h=>h) hacc) cur cur (fun _ h=>h) hcur;exact ZO P _ c1 (fun acc z hz hacc=>ZO P _ c1 (fun acc2 w hw hacc2=>v0 acc2 (or7 z w) (v2 z w (v4 z hz) (v4 w hw)) hacc2) c1 acc (fun _ h=>h) hacc) c1 c1 (fun _ h=>h) v4
 let c0:=gS.foldl (fun acc g=>if acc.contains g then acc else acc++[g]) []
 have v6:∀ y∈c0,P y:=ZO P _ gS (fun acc g hg hacc=>v0 acc g ⟨hg_lt g hg,hg_op g hg⟩ hacc) gS [] (fun _ h=>h) (fun _ h=>by simp at h)
 intro g hg A hA;exact (v1 _ (v1 c0 v6) g hg).2 A hA
def Z3oO:LN->Nat->Nat | [],_=>0 | p :: ps,g=>(if g % 2==1 then p else 0)+Z3oO ps (g/2)
lemma Z3oO_z:∀ pp,Z3oO pp 0=0 | []=>rfl | _ :: pp=>by simp[Z3oO,Z3oO_z pp]
lemma Z3o_O:∀ ps g,Z3o ps g=Z3oO ps g
 | [],0=>rfl | [],g+1=>rfl | p :: ps,0=>by rw[Z3o_eq_orig,Z3oO_z];cases ps <;> rfl
 | p :: ps,g+1=>by rw[Z3o_eq_orig];dsimp[Z3oO];rw[Z3o_O ps ((g+1)/2)]
lemma zOp:∀ (k:Nat) (pp:LN) (a b:Nat),a < 2 ^ k->Z3oO pp (a+2 ^ k*b)=Z3oO pp a+Z3oO pp (2 ^ k*b)
 | 0,pp,a,b,ha=>by have:a=0:=(by omega);subst this;simp[Z3oO_z]
 | k+1,[],_,_,_=>rfl
 | k+1,p :: ps,a,b,ha=>by
  dsimp[Z3oO];have hm:(a+2 ^ (k+1)*b)% 2=a % 2:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  have hm0:(2 ^ (k+1)*b)% 2=0:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  have hd1:(a+2 ^ (k+1)*b)/2=a/2+2 ^ k*b:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  have hd2:(2 ^ (k+1)*b)/2=2 ^ k*b:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  rw[hm,hm0,hd1,hd2,zOp k ps (a/2) b (by omega)];simp;omega
lemma mT8_lt (f:Nat->Nat) (hf:∀ i,f i < 128):∀ (n:Nat),(Nat.rec 0 (fun m acc=>lor acc (sl (f m) (8*m))) n:Nat)< 2 ^ (8*n):=by
 intro n;induction n with | zero=>simp | succ n ih=>
  dsimp;apply q5;· exact qLt ih (qPl (by omega) (by omega))
  · change (f n)<<< (8*n)< 2 ^ (8*(n+1));rw[qSl,Nat.mul_add,pow_add,Nat.mul_one,qY (2 ^ (8*n)) (2 ^ 8)];exact Nat.mul_lt_mul_of_pos_right (lt_trans (hf n) (by decide:128 < 256)) (two_pow_pos _)
lemma mT8_lu (f:Nat->Nat) (hf:∀ i,f i < 128):∀ (n u:Nat),u < n->
 land (sr (Nat.rec 0 (fun m acc=>lor acc (sl (f m) (8*m))) n) (sl u 3)) 0x7f=f u:=by
 intro n;induction n with | zero=>intro u hu;omega | succ n ih=>
  intro u hu;apply q8;intro i;dsimp;change (((Nat.rec 0 (fun m acc=>acc|||f m <<< (8*m)) n|||f n <<< (8*n))>>> (u <<< 3))&&& 0x7f).testBit i=(f u).testBit i;rw[testBit_land,testBit_shiftRight,testBit_lor,testBit_shiftLeft]
  have hshift:u <<< 3=8*u:=by rw[qSl];omega
  rw[hshift];by_cases hi:i < 7
  · have hmask:Nat.testBit 0x7f i=true:=by have:(0x7f:Nat)=2 ^ 7-1:=rfl;rw[this,Nat.testBit_two_pow_sub_one];simp[hi]
    rw[hmask,Bool.and_true];rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hun|rfl
    · have hlt:¬ (8*n≤ 8*u+i):=by omega
      simp only[hlt,decide_false,Bool.false_and,Bool.or_false];have:=ih u hun;have tb:=congrArg (fun x=>Nat.testBit x i) this;change ((Nat.rec 0 (fun m acc=>acc|||f m <<< (8*m)) n >>> (u <<< 3))&&& 0x7f).testBit i=(f u).testBit i at tb;simpa[testBit_land,testBit_shiftRight,hshift,hmask] using tb
    · have hp1:(Nat.rec 0 (fun m acc=>acc|||f m <<< (8*m)) u:Nat).testBit (8*u+i)=false:=
       qg (qLt (mT8_lt f hf u) (qPl (by omega) (by omega)))
      have hle:8*u≤ 8*u+i:=by omega
      simp[hp1,hle]
  · have h7:7≤ i:=by omega
    have hmask:Nat.testBit 0x7f i=false:=qg (qLt (by decide:0x7f < 2 ^ 7) (qPl (by omega) h7));have hfi:Nat.testBit (f u) i=false:=qg (qLt (hf u) ((by rfl:128=2 ^ 7)▸ qPl (by omega) h7));simp[hmask,hfi]
lemma mLo_r (pp:LN):∀ i,mL pp i=Nat.rec 0 (fun m acc=>lor acc (sl (Z3o pp m) (8*m))) i
 | 0=>rfl
 | i+1=>by
  dsimp[mL];rw[mLo_r pp i];change _||| _ <<< (i <<< 3)=_||| _ <<< (8*i)
  have h:i <<< 3=8*i:=by rw[qSl];omega
  rw[h];rfl
lemma mHi_r (pp:LN):∀ i,mH pp i=Nat.rec 0 (fun m acc=>lor acc (sl (Z3o pp (16*m)) (8*m))) i
 | 0=>rfl
 | i+1=>by
  dsimp[mH];rw[mHi_r pp i];change _|||Z3o pp (i <<< 4) <<< (i <<< 3)=_|||Z3o pp (16*i) <<< (8*i)
  have h1:i <<< 4=16*i:=by rw[qSl];omega
  have h2:i <<< 3=8*i:=by rw[qSl];omega
  rw[h1,h2];rfl
lemma NOkS {r c lo hi:Nat} (hr:r≤ 7) (hp:Z3O r (Z3p r c)=true) (hn:nO r c lo hi=true):∀ x < 2 ^ r,lN lo hi x=Z1J (Z3p r c) x:=by
 simp only[nO,qA,beq_eq] at hn;let p:=Z3p r c;let pp:=p.map (fun i=>sl 1 i);have hp':Z3O r p=true:=hp;simp only[Z3O,qA,qD,qE] at hp'
 have hpp_eq:pp=p.map (fun i=>2 ^ i):=map_congr_left (fun i _=>by change 1 <<< i=2 ^ i;rw[qSl,qZ])
 have hbd:∀ g,Z3o pp g < 128:=fun g=>by rw[hpp_eq,Z3 p hp'.1.2 g];exact qLt (XA hp'.2) (qPl (by omega) hr)
 intro x hx;have hlo_lt:land x 15 < 16:=Nat.and_lt_two_pow x (by decide:15 < 2 ^ 4)
 have hhi_lt:sr x 4 < 8:=by have:=qLt hx (qPl (by omega) hr);change x >>> 4 < 8;rw[qSr];omega
 have hlo_ok:=mT8_lu (Z3o pp) hbd 16 (land x 15) hlo_lt;have hhi_ok:=mT8_lu (fun m=>Z3o pp (16*m)) (fun m=>hbd (16*m)) 8 (sr x 4) hhi_lt;rw[← mLo_r] at hlo_ok;rw[← mHi_r] at hhi_ok;rw[hn.1,hn.2];change lN (mL pp 16) (mH pp 8) x=Z1J p x;unfold lN;rw[hlo_ok,hhi_ok]
 have hdec:x=land x 15+16*(sr x 4):=by
  change x=(x &&& 15)+16*(x >>> 4);rw[qSr];have:x &&& 15=x % 16:=by have:(15:Nat)=2^4-1:=rfl;rw[this,qAm]
  omega
 have h16:(16:Nat)=2 ^ 4:=rfl
 have hsp:Z3o pp x=Z3o pp (land x 15)+Z3o pp (16*(sr x 4)):=by
  rw[Z3o_O,Z3o_O,Z3o_O];conv_lhs=>rw[hdec]
  simpa only [h16] using zOp 4 pp (land x 15) (sr x 4) hlo_lt
 rw[← hsp,hpp_eq,Z3 p hp'.1.2 x]
lemma fOrbS (G:Nat) (bx:LN) (ex:Nat) (es:LN) (rep:Nat):
 ∀ m ps pr,pr∈fOrb G bx ex es rep m ps->pr∈ps∧VPF pr.1 pr.2 G bx=tt∧VPF pr.1 pr.2 ex es=tt
 | _,[],_,h=>by simp[fOrb] at h
 | m,(lo,hi)::rest,pr,h=>by
  dsimp[fOrb] at h;split_ifs at h with h0 h1 h2
  · simp at h
  · have ⟨h3,h4,h5⟩:=fOrbS G bx ex es rep m rest pr h;exact ⟨qO _ h3,h4,h5⟩
  · simp only[qA] at h2;rcases qC.mp h with rfl|h'
    · exact ⟨qG,h2.1,h2.2⟩
    · have ⟨h3,h4,h5⟩:=fOrbS G bx ex es rep _ rest pr h';exact ⟨qO _ h3,h4,h5⟩
  · have ⟨h3,h4,h5⟩:=fOrbS G bx ex es rep m rest pr h;exact ⟨qO _ h3,h4,h5⟩
lemma mNPS {b:Z4w} (hvc:Z3U b=tt) {pr:Nat × Nat} (hp:pr∈mNP b.r b.pS):
 ∃ c∈b.pS,∀ x < 2 ^ b.r,lN pr.1 pr.2 x=Z1J (Z3p b.r c) x:=by
 obtain ⟨c,hc,heq⟩:=List.mem_map.mp hp
 have hno:nO b.r c pr.1 pr.2=tt:=by rw[← heq];exact (qA _ _).mpr ⟨beq_eq.mpr rfl,beq_eq.mpr rfl⟩
 exact ⟨c,hc,NOkS (Z3v hvc) (XB hvc hc).1 hno⟩
lemma mFe (x:Nat):∀ ys:LN,mF x ys=ys.contains x
 | []=>rfl
 | y :: ys=>by
  dsimp[mF];rw[mFe x ys,Bool.eq_iff_iff];simp only[qCm,qC]
  cases h:beq x y with
  | true=>simp[beq_eq.mp h]
  | false=>have hne:x≠y:=fun he=>false_ne_true (h ▸ beq_eq.mpr he);simp[hne]
lemma nFe:∀ xs:LN,nF xs=decide xs.Nodup
 | []=>rfl
 | x :: xs=>by
  dsimp[nF];rw[mFe,nFe xs,Bool.eq_iff_iff];simp only[qCm,q4]
  cases hx:xs.contains x with
  | false=>have hnx:x∉xs:=(by simpa[qCm] using hx);simp[hnx]
  | true=>have hix:x∈xs:=(by simpa[qCm] using hx);simp[hix]
lemma yKF (n rj:Nat) (idxs ws gS:LN):YkF n rj idxs ws gS=Yk n rj idxs ws gS:=by
 dsimp[YkF,Yk]
 have ha:idxs.all (fun i=>ble (i+1) n)=idxs.all (· < n):=List.all_congr rfl fun i=>by rw[Bool.eq_iff_iff];simp[ble_eq]
 have hb:gS.all (fun g=>mF (zJf idxs g) ws)=gS.all (fun g=>ws.contains (Z1J idxs g)):=List.all_congr rfl fun g=>by rw[mFe,zJe]
 have hc:(!(beq rj 0))=(rj != 0):=by cases rj <;> rfl
 have hd:beq idxs.length rj=(idxs.length == rj):=by rw[Bool.eq_iff_iff];simp[beq_eq]
 rw[ha,hb,hc,hd,nFe]
lemma z3F (r k:Nat) (gS Gs:LN) (idx:Nat):Z3tF ((1 <<< k - 1) <<< r) gS Gs idx=Z3t r k gS Gs idx:=by
 dsimp[Z3tF,Z3t];have hm:(1 <<< k - 1) <<< r=(2 ^ k - 1) * 2 ^ r:=by rw[qSl,qSl,qZ]
 by_cases h:idx < gS.length
 · simp[h,ble_eq.mpr h]
 · have hb:ble (idx+1) gS.length=false:=qEf.mpr (mt ble_eq.mp (by omega));simp[h,hb,hm]
lemma z1F (r k:Nat) (gS Gs:LN):∀ wi,Z1OF ((1 <<< k - 1) <<< r) gS Gs wi=Z1O r k gS Gs wi
 | []=>rfl | idx :: rest=>by dsimp[Z1OF,Z1O];rw[z3F,z1F r k gS Gs rest]
lemma vLF (r k mS:Nat) (gS Gs:LN) (t:Nat) (wi:LN):
 VLF r k mS ((1 <<< k - 1) <<< r) gS Gs t wi=VL r k mS gS Gs t wi:=by
 dsimp[VLF,VL]
 have beq_nat (x y:Nat):beq x y=(x == y):=by rw[Bool.eq_iff_iff];simp[beq_eq]
 have ble_nat (x y:Nat):ble x y=decide (x≤ y):=by rw[Bool.eq_iff_iff];simp[ble_eq]
 have bne_nat (x y:Nat):(!(x == y))=(x != y):=rfl
 by_cases ht0:t=0
 · subst ht0;simp only[↓reduceIte,qBs,beq_eq]
   cases wi with | nil=>rfl | cons idx rest=>cases rest with | cons _ _=>rfl | nil=>
    by_cases h1:gS.length≤ idx
    · simp only[h1,ble_eq.mpr h1,↓reduceIte];cases Gs[idx-gS.length]? with | none=>rfl | some a=>
       have hlt:decide (k+Z5o r a+1≤ mS)=decide (k+Z5o r a < mS):=by rw[decide_eq_decide];omega
       simp only[z5o,beq_nat,ble_nat,hlt]
    · have hb:ble gS.length idx=false:=qEf.mpr (mt ble_eq.mp h1);simp only[h1,hb,qFl,↓reduceIte]
 · have hb0:beq t 0=false:=qEf.mpr (mt beq_eq.mp ht0);have he0:(t==0)=false:=beq_false_of_ne ht0
   simp only[hb0,he0,qFl,↓reduceIte];rw[z1F];cases Z1O r k gS Gs wi with | none=>rfl | some ws=>
    by_cases h34:t=34;· subst h34;simp[beq_nat,ble_nat,z5o,bne_nat]
    · by_cases h35:t=35;· subst h35;simp[beq_nat,ble_nat,z5o,bne_nat]
      · have hb34:beq t 34=false:=qEf.mpr (mt beq_eq.mp h34);have hb35:beq t 35=false:=qEf.mpr (mt beq_eq.mp h35);simp[h34,h35,hb34,hb35,yKF]
lemma bt0 {M x:Nat} (h:beq (land (sr M x) 1) 0=false):M.testBit x=true:=by
 change beq (M >>> x &&& 1) 0=false at h
 have:=bTe M x;unfold bT at this;have hbt:(M >>> x &&& 1) < 2:=Nat.and_lt_two_pow (M >>> x) (by omega:1 < 2^1)
 cases hv:(M >>> x &&& 1) with
 | zero=>rw[hv] at h;simp at h
 | succ k=>
  have hk:k=0:=by omega
  subst hk;have h1:beq (M >>> x &&& 1) 1=true:=by rw[hv];rfl
  rw[← this];exact h1
lemma YQ {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {pV:Nat}
 (hs:Z3Z cf ms ks wf F H) (hvc:Z3U cf.ba=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true)
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (hcg_op:∀ g∈Z4u cf.gS,∀ A∈H,A∪Z3L ms g∈H)
 {st:Z4_} {bx:LN} {ex:Nat} {es:LN} (hi:Z4m cf ms H (Z4u cf.gS) st bx ex es)
 {x:Nat} (hx_lt:x < 2 ^ cf.r) (hxH:Z3L ms x∈H):
 Z4m cf ms H (Z4u cf.gS) (Xy cf.W pV (Z4u cf.gS) st x) (x :: bx) ex es:=by
 have hcks:=VM hcg;have hcl:=ZL hpv (Y2 hs) hcks.2.1 hcks.2.2.2 hcg_op hi.core hi.s_cg hi.s_uc hx_lt hxH;refine ⟨hcl.1,hcl.2.1,hcl.2.2.1,?_,?_,hi.eL,hi.eB,hi.eH⟩
 · intro y hy;rcases qC.mp hy with rfl|hy';exact hx_lt;exact hi.bL y hy'
 · intro p Ms hp hqb hMcg hMuc hbx a ha;dsimp[Xy] at ha;simp only[lp0] at ha;cases hxG:st.G.testBit x with
   | true=>simp only[hxG,qNt,qFl,↓reduceIte] at ha;exact hi.bG p Ms hp hqb hMcg hMuc (fun y hy=>hbx y (qO x hy)) a ha
   | false=>
    have hs0:∀ z∈(z5a cf.W pV st x (sl 1 x)).Gs,z=x∨z∈st.Gs:=fun z hz=>by
     dsimp[z5a] at hz;split_ifs at hz<;>exact qC.mp hz
    have v3:∀ {ys:LN} {st0:Z4_} {u:Nat},(u∈(Z4s cf.W pV x ys st0).Gs->u∈st0.Gs∨∃ y∈ys,u=lor x y):=by
     intro ys st0 u hu;induction ys generalizing st0 with | nil=>exact Or.inl hu | cons w ws' ihf=>
      rw[z4c] at hu;rcases ihf (st0:=Z50 cf.W pV st0 (lor x w)) hu with hst|⟨y,hy,rfl⟩
      · dsimp[Z50,z5a] at hst;split_ifs at hst <;>
         first | exact Or.inl hst | (rcases qC.mp hst with rfl|hst';exact Or.inr ⟨w,qG,rfl⟩;exact Or.inl hst')
      · exact Or.inr ⟨y,qO w hy,rfl⟩
    simp only[hxG,qNf,↓reduceIte] at ha
    rcases v3 ha with ha1|⟨y,hy,rfl⟩
    · rcases v3 ha1 with ha0|⟨g,hg,rfl⟩
      · rcases hs0 a ha0 with hax|has
        · rw[hax];exact hbx x qG
        · exact hi.bG p Ms hp hqb hMcg hMuc (fun y hy=>hbx y (qO x hy)) a has
      · change Z1J p (x ||| g)∈Ms;rw[zJl];exact hMcg _ (hbx x qG) _ (zJz (Qe hvc) hp hqb hcg g hg)
    · change Z1J p (x ||| y)∈Ms;rw[zJl];exact hMuc _ (hbx x qG) _ (hi.bG p Ms hp hqb hMcg hMuc (fun z hz=>hbx z (qO x hz)) y hy)
lemma Z41 {W pV:Nat} (s:Z4_) (x:Nat):(Z51 W pV s x).Gs=s.Gs:=by dsimp[Z51];split_ifs<;>rfl
lemma Z3y {W pV:Nat}:∀ (xs:LN) (s:Z4_),(Z4t W pV s xs).Gs=s.Gs | [],_=>rfl | x :: xs,s=>by dsimp[Z4t];rw[Z3y xs,Z41]
lemma YR {cf:Cfg} {ms:LF} {H:SS} {cg:LN} {pV:Nat} {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (hi:Z4m cf ms H cg st bx ex es) {x:Nat} (hx_lt:x < 2 ^ cf.r) (hxH:Z3L ms x∉H):
 Z4m cf ms H cg (Z51 cf.W pV st x) bx (Z4x ex x) (x :: es):=by
 have hr:=Z1R hi.core hx_lt (hpv x hx_lt);have v0:(Z51 cf.W pV st x).Gs=st.Gs:=Z41 st x;refine ⟨hr,v0 ▸ hi.s_cg,v0 ▸ hi.s_uc,hi.bL,v0 ▸ hi.bG,?_,?_,?_⟩
 · intro y hy;rcases qC.mp hy with rfl|hy';exact hx_lt;exact hi.eL y hy'
 · intro a;rw[YN,hi.eB a,qC,eq_comm (a:=a) (b:=x)];tauto
 · intro y hy;rcases qC.mp hy with rfl|hy';exact hxH;exact hi.eH y hy'
lemma Yo {cf:Cfg} {ms:LF} {H:SS} {cg:LN} {pV:Nat} {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (hi:Z4m cf ms H cg st bx ex es) {xs:LN} (hxs:∀ y∈xs,y < 2 ^ cf.r∧Z3L ms y∉H):
 Z4m cf ms H cg (Z4t cf.W pV st xs) bx (xs.foldl Z4x ex) (xs++es):=by
 have hr:=VO hpv xs es st (fun y hy=>(hxs y hy).1) hi.core;have v0:(Z4t cf.W pV st xs).Gs=st.Gs:=Z3y xs st;refine ⟨hr,v0 ▸ hi.s_cg,v0 ▸ hi.s_uc,hi.bL,v0 ▸ hi.bG,?_,?_,?_⟩
 · intro y hy;rcases mem_append.mp hy with hy1|hy2;exact (hxs y hy1).1;exact hi.eL y hy2
 · intro a;rw[Qd,hi.eB a,mem_append];tauto
 · intro y hy;rcases mem_append.mp hy with hy1|hy2;exact (hxs y hy1).2;exact hi.eH y hy2
lemma Z5 {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} (hs:Z3Z cf ms ks wf F H)
 (hvc:Z3U cf.ba=true) (ht:(cf.mS != 0||cf.tg.isEmpty)=true) {Gs:LN} (hG_lt:∀ a∈Gs,a < 2 ^ cf.r)
 (hG_H:∀ a∈Gs,Z3L ms a∈H) {t:Nat} (ht_mem:t∈cf.tg) {wi:LN} (jA:VL cf.r cf.k cf.mS cf.gS Gs t wi=true):False:=by
 by_cases hms:cf.mS=0
 · rw[ZN ht hms] at ht_mem;simp at ht_mem
 · have v0:=Qe hvc
   have v1:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F:=fun a ha=>qI.mp (hs.hHe ▸ hG_H a ha)|> fun ⟨X,hXf,hXeq⟩=>by
    obtain ⟨hXF,hXK⟩:=qF.mp hXf;have v2:X∩ms.toFinset∪X \ ms.toFinset=X:=by rw[union_comm,qSu]
    rwa[← hXeq,← hXK,v2]
   have hbw:=Y0 hs.hnF (fun g hg=>hs.hr ▸ v0 g hg) (hs.hgf hms) (fun a ha=>hs.hr ▸ hG_lt a ha) v1 (hs.hFl hms) (hs.hr ▸ hs.hk ▸ jA);exact hs.hFp t ht_mem hbw.1 hbw.2
lemma XD {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {cg:LN} {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 {tP tN:Nat} (hs:Z3Z cf ms ks wf F H) (hi:Z4m cf ms H cg st bx ex es)
 (hok:Z3T cf.W cf.uC tP tN (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) st=true):
 (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int)):=by
 have v1:ms.Nodup:=(qV.mp hs.hnF).1;have v2:∀ A∈H,Z4Z cf.k cf.wo (ms.map wf) (Z3M ms A)< cf.W->Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN (ms.map wf) (Z3M ms A)=true:=fun A hAH hlt=>hs.hws ▸ VV hs hAH hlt;exact YM v1 hs.hr (fun A hA=>pFS F ms.toFinset ks.toFinset A (hs.hHe ▸ hA)) (hs.hws ▸ hi.core) (fun _ _ hpop hr=>VU hpop hr) hi.eH v2 hs.hcp (by simpa[Z3V,hs.hws] using hok)
lemma Qf {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {pV:Nat} (hs:Z3Z cf ms ks wf F H)
 (hvc:Z3U cf.ba=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true) (hpv:zO4 cf.r cf.k cf.wo cf.ws pV)
 (hbot:cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈H) (htop:cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈H):
 let init:=Z3W cf (Z4u cf.gS) pV;Z4m cf ms H (Z4u cf.gS) init.1 init.2 0 []:=by
 let b:=cf.ba;let cg:=Z4u b.gS;have v2:=Z3x (Z3v hvc) (Qe hvc) hs.hHo;have hrm:=VT b.r cf.k b.wo b.W cf.mS cf.fN b.ws;let v0:Z4_:=⟨0,[],0,0,(Z4z b.r cf.k b.wo b.W cf.mS cf.fN b.ws).1,(Z4z b.r cf.k b.wo b.W cf.mS cf.fN b.ws).2⟩
 have v3:Z4d b.r cf.k b.wo b.W b.ws ms H [] (Z3_ b.r cf.k b.wo b.W cf.mS cf.fN b.ws) v0:=
  ⟨nodup_nil,fun _ h=>by simp[v0] at h,fun _=>by simp[v0],fun _ h=>by simp[v0] at h,rfl,rfl,fun a ha=>Z3w ((hrm.1 a).mp ha),fun a=>by dsimp only[v0];rw[hrm.1 a];simp,fun _ ha=>Z1U ha,hrm.2⟩
 have v1:Z4m cf ms H cg v0 [] 0 []:=⟨v3,fun _ h=>by simp[v0] at h,fun _ h=>by simp[v0] at h,fun _ h=>by simp at h,fun _ _ _ _ _ _ _ _ ha=>by simp[v0] at ha,fun _ h=>by simp at h,fun _=>by simp,fun _ h=>by simp at h⟩
 dsimp only[Z3W];change Z4m cf ms H cg (if cf.mS==0 then (v0,[]) else if cf.k==0||cf.fE then (Xy b.W pV cg v0 0,[0]) else if cf.k==12-b.r then let top:=sl 1 b.r - 1;(Xy b.W pV cg v0 top,[top]) else (v0,[])).1 _ 0 []
 split_ifs with hm0 hke hkt
 · exact v1
 · exact YQ hs hvc hcg hpv v2 v1 (two_pow_pos _) (by rw[Xr];exact hbot (by simpa using hm0) (by simpa[qOr,qBi] using hke))
 · have hk:cf.k=12-b.r:=by simpa using hkt
   have htop_lt:sl 1 b.r - 1 < 2 ^ b.r:=by change 1 <<< b.r - 1 < _;rw[qSl,qZ];exact Nat.sub_lt (two_pow_pos _) (by omega)
   have htop_eq:sl 1 b.r - 1 = 2 ^ b.r - 1:=by change 1 <<< b.r - 1 = _;rw[qSl,qZ]
   exact YQ hs hvc hcg hpv v2 v1 htop_lt (by have hr':ms.length=b.r:=hs.hr;rw[htop_eq,← hr',Xv];exact htop (by simpa using hm0) hk)
 · exact v1
lemma VPFS (lo hi M:Nat) (elems:LN):VPF lo hi M elems=true↔∀ x∈elems,M.testBit (lN lo hi x)=true:=by
 induction elems with | nil=>simp[VPF] | cons x xs ih=>
  unfold VPF;show (if bT M (lN lo hi x) then VPF lo hi M xs else false)=true↔_;rw[bTe M (lN lo hi x)]
  cases hm:M.testBit (lN lo hi x) <;> simp[hm,ih]
lemma Zc {e:Equiv.Perm (Fin 12)} (wf:WF) (hwf:∀ a:Fin 12,wf (e a)=wf a) (H:SS) (k wo W:Nat):
 (∑ A∈H.image (Finset.image e.symm),(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)))=∑ A∈H,(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)):=by
 rw[sum_image (fun A _ B _ heq=>image_injective e.symm.injective heq)];apply qh rfl;intro A _
 have v0:∑ i∈A.image e.symm,wf i=∑ i∈A,wf i:=by rw[sum_image (fun a _ b _ heq=>e.symm.injective heq)];apply qh rfl;intro a _;have h:=hwf (e.symm a);rw[e.apply_symm_apply] at h;exact h.symm
 rw[v0]
lemma XE {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {pV:Nat}
 (hs:Z3Z cf ms ks wf F H) (hvc:Z3U cf.ba=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true)
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 (hi:Z4m cf ms H (Z4u cf.gS) st bx ex es) {rep:Nat} (hrL:rep < 2 ^ cf.r)
 {c lo hiN:Nat} (hc:c∈cf.pS) (hnib:∀ x < 2 ^ cf.r,lN lo hiN x=Z1J (Z3p cf.r c) x)
 (hfG:VPF lo hiN st.G bx=true) (hfE:VPF lo hiN ex es=true) (hpM:Z3L ms (Z1J (Z3p cf.r c) rep)∈H):
 let v0:ms.Nodup:=(qV.mp hs.hnF).1;let p:=Z3p cf.r c;let hvp:=(XB hvc hc).1;let e:=Z3P ms v0 p (hs.hr ▸ hvp);let F':=F.image (Finset.image e.symm);let H':=H.image (Finset.image e.symm)
 Z3Z cf ms ks wf F' H'∧Z4m cf ms H' (Z4u cf.gS) (Xy cf.W pV (Z4u cf.gS) st rep) (rep :: bx) ex es∧∀ a:Fin 12,wf (e a)=wf a:=by
 intro v0 p hvp e F' H';have ⟨_,hwp,hgp⟩:=XB hvc hc;have hs':=XC hs hvp hgp
 have hbxG:∀ y∈bx,Z1J p y∈st.Gs:=fun y hy=>by have hb:=((VPFS lo hiN st.G bx).mp hfG) y hy;rw[hnib y (hi.bL y hy)] at hb;exact (hi.core.bit _).mp hb
 have hGf:∀ a∈st.Gs,Z1J p a∈st.Gs:=hi.bG p st.Gs hvp hgp hi.s_cg hi.s_uc hbxG
 have hEf:∀ y∈es,Z1J p y∈es:=fun y hy=>by have hb:=((VPFS lo hiN ex es).mp hfE) y hy;rw[hnib y (hi.eL y hy)] at hb;exact (hi.eB _).mp hb
 have v8:Z3L ms rep∈H':=by
  have v2:(Z3L ms rep).image e=Z3L ms (Z1J p rep):=ZK ms v0 p (hs.hr ▸ hvp) rep;have v1:((Z3L ms rep).image e).image e.symm=Z3L ms rep:=by ext z;simp
  rw[← v1,v2];exact qI.mpr ⟨_,hpM,rfl⟩
 have v12:∀ a∈st.Gs,Z3L ms a∈H':=fun a ha=>by
  have v10:Z3L ms (Z1J p a)∈H:=hi.core.memH _ (hGf a ha);have v2:(Z3L ms a).image e=Z3L ms (Z1J p a):=ZK ms v0 p (hs.hr ▸ hvp) a;have v1:((Z3L ms a).image e).image e.symm=Z3L ms a:=by ext z;simp
  rw[← v1,v2];exact qI.mpr ⟨_,v10,rfl⟩
 have v9:∀ y∈es,Z3L ms y∉H':=fun y hy hyH'=>by
  have hnH:Z3L ms (Z1J p y)∉H:=hi.eH _ (hEf y hy);obtain ⟨B,hBH,hBeq⟩:=qI.mp hyH';have v1:(B.image e.symm).image e=B:=by ext z;simp
  have v2:(Z3L ms y).image e=Z3L ms (Z1J p y):=ZK ms v0 p (hs.hr ▸ hvp) y;rw[← v2,← hBeq,v1] at hnH;exact hnH hBH
 have v7:Z4d cf.r cf.k cf.wo cf.W cf.ws ms H' es (Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN cf.ws) st:=
  ⟨hi.core.nd,hi.core.lt,hi.core.bit,v12,hi.core.curP_eq,hi.core.curCnt_eq,hi.core.rem_lt,hi.core.rem_spec,hi.core.rem_neg,hi.core.remSum_eq⟩
 exact ⟨hs',YQ hs' hvc hcg hpv (Z3x (Z3v hvc) (Qe hvc) hs'.hHo) ⟨v7,hi.s_cg,hi.s_uc,hi.bL,hi.bG,hi.eL,hi.eB,v9⟩ hrL v8,Yi ms v0 wf p (hs.hr ▸ hvp) (hs.hws ▸ hwp)⟩
lemma Yf {cf:Cfg} {ms:LF} {H:SS} (hvc:Z3U cf.ba=true)
 {rep:Nat} (hrL:rep < 2 ^ cf.r) (hnR:Z3L ms rep∉H) {pps:PT} (hsub:∀ pr∈pps,pr∈mNP cf.r cf.pS)
 (hnone:¬ ∃ pr∈pps,Z3L ms (lN pr.1 pr.2 rep)∈H):
 ∀ y∈(rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)),y < 2 ^ cf.r∧Z3L ms y∉H:=by
 intro y hy;rcases qC.mp hy with rfl|hy'
 · exact ⟨hrL,hnR⟩
 · obtain ⟨pr,hpr,rfl⟩:=List.mem_map.mp hy';obtain ⟨c,hc,hnib⟩:=mNPS hvc (hsub pr hpr);have hvp:=(XB hvc hc).1;simp only[Z3O,qA,qD,qE] at hvp;rw[hnib rep hrL];exact ⟨XA hvp.2,fun hm=>hnone ⟨pr,hpr,by rw[hnib rep hrL];exact hm⟩⟩
theorem Y3 (cf:Cfg) (hvc:Z3U cf.ba=true)
 (ht:(cf.mS != 0||cf.tg.isEmpty)=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true)
 (pV:Nat) (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (tP tN:Nat):
 ∀ (fuel:Nat) (bs:bS) (ms ks:LF) (wf:WF) (F H:SS) (st:Z4_) (bx:LN) (ex:Nat) (es:LN) (bsO:bS),
  Z3Z cf ms ks wf F H->Z4m cf ms H (Z4u cf.gS) st bx ex es->
  VR cf (Z4u cf.gS) (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) (mNP cf.r cf.pS) pV ((1 <<< cf.k - 1) <<< cf.r) fuel bs st bx ex es tP tN=some bsO->
  (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int)):=by
 intro fuel;induction fuel with
 | zero=>intro _ _ _ _ _ _ _ _ _ _ _ _ _ jB;simp[VR] at jB
 | succ fuel ih=>
  intro bs ms ks wf F H st bx ex es bsO hs hi jB;have v3:=Z3x (Z3v hvc) (Qe hvc) hs.hHo;dsimp only[VR] at jB
  cases hle:Z3T cf.W cf.uC tP tN (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) st with
  | true=>exact XD hs hi hle
  | false=>
   simp only[hle,qFl,↓reduceIte] at jB;cases hb0:bs.rB1.1 with
   | zero=>
    simp only[hb0] at jB;set r2:=bs.rB1.2.rB cf.r;set x:=r2.1
    cases hnx:beq (land (sr st.rM x) 1) 0 with
    | true=>simp only[hnx,↓reduceIte] at jB;simp at jB
    | false=>
     simp only[hnx,qFl,↓reduceIte] at jB;have v1:x < 2 ^ cf.r:=hi.core.rem_lt x (bt0 hnx)
     cases hbr1:VR cf (Z4u cf.gS) (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) (mNP cf.r cf.pS) pV ((1 <<< cf.k - 1) <<< cf.r) fuel r2.2 (Xy cf.W pV (Z4u cf.gS) st x) (x :: bx) ex es tP tN with
     | none=>simp only[hbr1] at jB;simp at jB
     | some bs4=>
      simp only[hbr1] at jB;by_cases v4:Z3L ms x∈H
      · exact ih r2.2 ms ks wf F H _ (x :: bx) ex es bs4 hs (YQ hs hvc hcg hpv v3 hi v1 v4) hbr1
      · exact ih bs4 ms ks wf F H _ bx (Z4x ex x) (x :: es) bsO hs (YR hpv hi v1 v4) jB
   | succ _=>
    simp only[hb0] at jB;set r1:=if cf.tg.isEmpty then (0,bs.rB1.2) else bs.rB1.2.rB1;cases hb1:r1.1 with
    | zero=>
     simp only[hb1] at jB;set r2:=r1.2.rB cf.r;set v0:=r2.1
     cases hnr:beq (land (sr st.rM v0) 1) 0 with
     | true=>simp only[hnr,↓reduceIte] at jB;simp at jB
     | false=>
      simp only[hnr,qFl,↓reduceIte] at jB;have v2:v0 < 2 ^ cf.r:=hi.core.rem_lt v0 (bt0 hnr)
      set pps:=fOrb st.G bx ex es v0 (Nat.xor st.rM (sl 1 v0)) (mNP cf.r cf.pS)
      cases hbr1:VR cf (Z4u cf.gS) (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) (mNP cf.r cf.pS) pV ((1 <<< cf.k - 1) <<< cf.r) fuel r2.2 (Xy cf.W pV (Z4u cf.gS) st v0) (v0 :: bx) ex es tP tN with
      | none=>simp only[hbr1] at jB;simp at jB
      | some bs7=>
       simp only[hbr1] at jB;by_cases hrepH:Z3L ms v0∈H
       · exact ih r2.2 ms ks wf F H _ (v0 :: bx) ex es bs7 hs (YQ hs hvc hcg hpv v3 hi v2 hrepH) hbr1
       · by_cases hex:∃ pr∈pps,Z3L ms (lN pr.1 pr.2 v0)∈H
         · obtain ⟨pr,hpr,hpM⟩:=hex;have ⟨hpm,hfg,hfex⟩:=fOrbS st.G bx ex es v0 _ _ pr hpr;obtain ⟨c,hc,hnib⟩:=mNPS hvc hpm;have hstep:=XE hs hvc hcg hpv hi v2 hc hnib hfg hfex (by rwa[← hnib v0 v2]);have v6:=ih r2.2 ms ks wf _ _ _ (v0 :: bx) ex es bs7 hstep.1 hstep.2.1 hbr1;rwa[Zc wf hstep.2.2 H cf.k cf.wo cf.W] at v6
         · exact ih bs7 ms ks wf F H _ bx _ _ bsO hs (Yo hpv hi (Yf hvc v2 hrepH (fun pr hpr=>(fOrbS st.G bx ex es v0 _ _ pr hpr).1) hex)) jB
    | succ _=>
     simp only[hb1] at jB;set r2:=r1.2.rB cf.r;set x:=r2.1;set r3:=r2.2.rB cf.tB;cases htag:cf.tg[r3.1]? with
     | none=>simp only[htag] at jB;simp at jB
     | some t=>
      simp only[htag] at jB;cases hnx:beq (land (sr st.rM x) 1) 0 with
      | true=>simp only[hnx,↓reduceIte] at jB;simp at jB
      | false=>
       simp only[hnx,qFl,↓reduceIte] at jB
       cases jA:VLF cf.r cf.k cf.mS ((1 <<< cf.k - 1) <<< cf.r) cf.gS (Xy cf.W pV (Z4u cf.gS) st x).Gs t (VQ (Z3n (cf.gS.length+(Xy cf.W pV (Z4u cf.gS) st x).Gs.length)) (Z4y t) r3.2).1 with
       | false=>simp only[jA,qFl,↓reduceIte] at jB;simp at jB
       | true=>
        simp only[jA,↓reduceIte] at jB;have v1:x < 2 ^ cf.r:=hi.core.rem_lt x (bt0 hnx)
        have jA':VL cf.r cf.k cf.mS cf.gS (Xy cf.W pV (Z4u cf.gS) st x).Gs t (VQ (Z3n (cf.gS.length+(Xy cf.W pV (Z4u cf.gS) st x).Gs.length)) (Z4y t) r3.2).1=true:=by rw[← vLF];exact jA
        have v4:Z3L ms x∉H:=fun hx_in=>Z5 hs hvc ht (YQ hs hvc hcg hpv v3 hi v1 hx_in).core.lt (YQ hs hvc hcg hpv v3 hi v1 hx_in).core.memH (mem_of_getElem? htag) jA';exact ih _ ms ks wf F H _ bx (Z4x ex x) (x :: es) bsO hs (YR hpv hi v1 v4) jB
theorem YS (cf:Cfg) (cg:LN) (pt:PT) (hbase:bOk cf.ba cg=true) (hpt:pt=mNP cf.r cf.pS) (words:LN) (tP tN:Nat)
 (hcheck:Z3X cf cg pt words tP tN=true) (ms ks:LF) (wf:WF) (F H:SS) (hs:Z3Z cf ms ks wf F H)
 (hbot:cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈H) (htop:cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈H):
 (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int)):=by
 dsimp[bOk] at hbase;simp only[qA,qBi] at hbase;have hvc:=hbase.1.1;have hcg_eq:cg=Z4u cf.gS:=hbase.1.2;have hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true:=hcg_eq ▸ hbase.2;dsimp[Z3X,cO] at hcheck;simp only[qA,qD] at hcheck;have hpv:=mPo cf.r cf.k cf.wo cf.ws hcheck.1.2;obtain ⟨bsO,hsome⟩:=qc.mp (hcg_eq ▸ hcheck.2);exact Y3 cf hvc hcheck.1.1 hcg (mkPv cf.k cf.wo cf.ws (sl 1 cf.r)) hpv tP tN 64 (bS.init words) ms ks wf F H _ _ 0 [] bsO hs (Qf hs hvc hcg hpv hbot htop) (hpt ▸ hsome)
structure ZC where
 cf:Cfg
 pt:PT
 pv:Nat
 tp:Nat
 tn:Nat
abbrev ZC.cg (c:ZC):LN:=Z4u c.cf.gS
abbrev ZC.msk (c:ZC):Nat:=(1 <<< c.cf.k - 1) <<< c.cf.r
abbrev ZC.xy (c:ZC) (st:Z4_) (x:Nat):=Xy c.cf.W c.pv c.cg st x
abbrev ZC.e (c:ZC) (st:Z4_) (x:Nat):=Z51 c.cf.W c.pv st x
abbrev ZC.et (c:ZC) (st:Z4_) (xs:LN):=Z4t c.cf.W c.pv st xs
lemma z1ne:∀ sk:Skel,∃ j,j∈Z1T sk
 | .leaf i=>⟨i,by simp[Z1T]⟩
 | .branch _ s1 _=>by obtain ⟨i,hi⟩:=z1ne s1;exact ⟨i,by simp[Z1T,hi]⟩
 | .orbit _ s1 _=>by obtain ⟨i,hi⟩:=z1ne s1;exact ⟨i,by simp[Z1T,hi]⟩
 | .elim _ _ _ s0=>z1ne s0
def zP (c:ZC) (lo hi:Nat):Skel->Z4_->LN->Nat->LN->Prop
 | .leaf j,st,bx,ex,es=>lo≤ j->j < hi->
  ∃ ws,(VR c.cf c.cg (Z3V c.cf.r c.cf.k c.cf.wo c.cf.W c.cf.mS c.cf.ws) c.pt c.pv c.msk 64 (bS.init ws) st bx ex es c.tp c.tn).isSome=tt
 | .branch x s1 s0,st,bx,ex,es=>
  hIn lo hi (.branch x s1 s0)=tt->beq (land (sr st.rM x) 1) 0=ff∧
  zP c lo hi s1 (c.xy st x) (x :: bx) ex es∧zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es)
 | .orbit rep s1 s0,st,bx,ex,es=>
  hIn lo hi (.orbit rep s1 s0)=tt->beq (land (sr st.rM rep) 1) 0=ff∧
  let pps:=fOrb st.G bx ex es rep (Nat.xor st.rM (sl 1 rep)) c.pt
  zP c lo hi s1 (c.xy st rep) (rep :: bx) ex es∧
  let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
  zP c lo hi s0 (c.et st xs) bx (xs.foldl Z4x ex) (xs++es)
 | .elim x t wi s0,st,bx,ex,es=>
  hIn lo hi (.elim x t wi s0)=tt->(beq (land (sr st.rM x) 1) 0||!(c.cf.tg.contains t))=ff∧
  VLF c.cf.r c.cf.k c.cf.mS c.msk c.cf.gS (c.xy st x).Gs t wi=tt∧
  zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es)
lemma hIS (lo mid hi:Nat):∀ sk,lo≤ mid->mid≤ hi->hIn lo hi sk=tt->hIn lo mid sk=tt∨hIn mid hi sk=tt
 | .leaf _,_,_,hj=>by simp only[hIn,qA,ble_eq] at *;omega
 | .branch _ s1 s0,h1,h2,hj=>by simp only[hIn,qOr] at *;rcases hj with a|b;rcases hIS lo mid hi s1 h1 h2 a with c|d;exact .inl (.inl c);exact .inr (.inl d);rcases hIS lo mid hi s0 h1 h2 b with c|d;exact .inl (.inr c);exact .inr (.inr d)
 | .orbit _ s1 s0,h1,h2,hj=>by simp only[hIn,qOr] at *;rcases hj with a|b;rcases hIS lo mid hi s1 h1 h2 a with c|d;exact .inl (.inl c);exact .inr (.inl d);rcases hIS lo mid hi s0 h1 h2 b with c|d;exact .inl (.inr c);exact .inr (.inr d)
 | .elim _ _ _ s0,h1,h2,hj=>hIS lo mid hi s0 h1 h2 hj
lemma hIM (lo hi:Nat):∀ sk j,j∈Z1T sk->lo≤ j->j < hi->hIn lo hi sk=tt
 | .leaf i,j,hj,h1,_=>by simp only[Z1T,List.mem_singleton] at hj;subst hj;simp[hIn,ble_eq,h1];omega
 | .branch _ s1 s0,j,hj,h1,h2=>by simp only[Z1T,mem_append] at hj;simp only[hIn,qOr];rcases hj with h|h;exact .inl (hIM lo hi s1 j h h1 h2);exact .inr (hIM lo hi s0 j h h1 h2)
 | .orbit _ s1 s0,j,hj,h1,h2=>by simp only[Z1T,mem_append] at hj;simp only[hIn,qOr];rcases hj with h|h;exact .inl (hIM lo hi s1 j h h1 h2);exact .inr (hIM lo hi s0 j h h1 h2)
 | .elim _ _ _ s0,j,hj,h1,h2=>hIM lo hi s0 j hj h1 h2
lemma zPV (c:ZC) (lo hi:Nat):∀ sk st bx ex es,hIn lo hi sk=ff->zP c lo hi sk st bx ex es
 | .leaf j,_,_,_,_,hf=>fun hj1 _=>by have ht:hIn lo hi (.leaf j)=tt:=(by simp[hIn,ble_eq,hj1];omega);rw[hf] at ht;cases ht
 | .branch _ _ _,_,_,_,_,hf=>fun ht=>by rw[hf] at ht;cases ht
 | .orbit _ _ _,_,_,_,_,hf=>fun ht=>by rw[hf] at ht;cases ht
 | .elim _ _ _ _,_,_,_,_,hf=>fun ht=>by rw[hf] at ht;cases ht
lemma mAe (lo hi:Nat):∀ sk,(mAS lo hi sk=.empty)↔(hIn lo hi sk=ff)
 | .leaf j=>by dsimp[mAS,hIn];split_ifs with h <;> simp[h]
 | .branch _ s1 s0=>by
  dsimp[mAS,hIn];have ih1:=mAe lo hi s1;have ih0:=mAe lo hi s0
  cases h1:mAS lo hi s1 <;> cases h0:mAS lo hi s0 <;> simp_all
 | .orbit _ s1 s0=>by
  dsimp[mAS,hIn];have ih1:=mAe lo hi s1;have ih0:=mAe lo hi s0
  cases h1:mAS lo hi s1 <;> cases h0:mAS lo hi s0 <;> simp_all
 | .elim _ _ _ s0=>by
  dsimp[mAS,hIn];have ih0:=mAe lo hi s0
  cases h0:mAS lo hi s0 <;> simp_all
lemma zGP (c:ZC) (lo hi:Nat) (wss:List (LN)):
 ∀ sk st bx ex es,ZTG c.cf c.cg (Z3V c.cf.r c.cf.k c.cf.wo c.cf.W c.cf.mS c.cf.ws) c.pt c.pv c.msk c.tp c.tn lo wss (mAS lo hi sk) st bx ex es=tt->
  zP c lo hi sk st bx ex es
 | .leaf j,st,bx,ex,es,h=>fun hj1 hj2=>by
  dsimp[mAS] at h;rw[if_pos (by simp[ble_eq,hj1];omega)] at h;dsimp[ZTG] at h
  cases hw:wss[j-lo]? with | none=>rw[hw] at h;simp at h | some ws=>rw[hw] at h;exact ⟨ws,h⟩
 | .branch x s1 s0,st,bx,ex,es,h=>fun hin=>by
  have h1:=zGP c lo hi wss s1 (c.xy st x) (x :: bx) ex es;have h0:=zGP c lo hi wss s0 (c.e st x) bx (Z4x ex x) (x :: es);dsimp only[mAS] at h
  cases hm1:mAS lo hi s1 <;> cases hm0:mAS lo hi s0 <;> rw[hm1,hm0] at h <;> dsimp only at h
  · have hf1:hIn lo hi s1=ff:=(mAe lo hi s1).mp hm1;have hf0:hIn lo hi s0=ff:=(mAe lo hi s0).mp hm0;simp[hIn,hf1,hf0] at hin
  all_goals
    dsimp only[ZTG] at h;cases hnx:beq (land (sr st.rM x) 1) 0 with
    | true=>simp only[hnx,↓reduceIte] at h;cases h
    | false=>
     simp only[hnx,qFl,↓reduceIte,qA] at h
     refine ⟨rfl,h1 (by rw[hm1];first | exact h.1 | rfl),h0 (by rw[hm0];first | exact h.2 | rfl)⟩
 | .orbit rep s1 s0,st,bx,ex,es,h=>fun hin=>by
  have h1:=zGP c lo hi wss s1 (c.xy st rep) (rep :: bx) ex es;dsimp only[mAS] at h
  cases hm1:mAS lo hi s1 <;> cases hm0:mAS lo hi s0 <;> rw[hm1,hm0] at h <;> dsimp only at h
  · have hf1:hIn lo hi s1=ff:=(mAe lo hi s1).mp hm1;have hf0:hIn lo hi s0=ff:=(mAe lo hi s0).mp hm0;simp[hIn,hf1,hf0] at hin
  all_goals
    dsimp only[ZTG] at h;cases jA:beq (land (sr st.rM rep) 1) 0 with
    | true=>simp only[jA,↓reduceIte] at h;cases h
    | false=>
     simp only[jA,qFl,↓reduceIte,qA] at h
     refine ⟨rfl,h1 (by rw[hm1];first | exact h.1 | rfl),?_⟩
     exact zGP c lo hi wss s0 _ _ _ _ (by rw[hm0];first | exact h.2 | rfl)
 | .elim x t wi s0,st,bx,ex,es,h=>fun hin=>by
  dsimp only[mAS] at h;cases hm0:mAS lo hi s0 <;> rw[hm0] at h <;> dsimp only at h
  · have hf0:hIn lo hi s0=ff:=(mAe lo hi s0).mp hm0;simp[hIn,hf0] at hin
  all_goals
    dsimp only[ZTG] at h;cases jA:(beq (land (sr st.rM x) 1) 0||!(c.cf.tg.contains t)) with
    | true=>simp only[jA,↓reduceIte] at h;cases h
    | false=>
     simp only[jA,qFl,↓reduceIte] at h
     cases hvl:VLF c.cf.r c.cf.k c.cf.mS c.msk c.cf.gS (c.xy st x).Gs t wi with
     | false=>simp only[hvl,qFl,↓reduceIte] at h
     | true=>simp only[hvl,↓reduceIte] at h;exact ⟨rfl,rfl,zGP c lo hi wss s0 _ _ _ _ (by rw[hm0];exact h)⟩
lemma zb1 {c lo hi x s1 s0 st bx ex es} (h:zP c lo hi (.branch x s1 s0) st bx ex es):
 zP c lo hi s1 (c.xy st x) (x :: bx) ex es:=by
 by_cases hs:hIn lo hi s1=tt
 · exact (h (by simp[hIn,hs])).2.1
 · exact zPV c lo hi s1 _ _ _ _ (qEf.mpr hs)
lemma zb0 {c lo hi x s1 s0 st bx ex es} (h:zP c lo hi (.branch x s1 s0) st bx ex es):
 zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es):=by
 by_cases hs:hIn lo hi s0=tt
 · exact (h (by simp[hIn,hs])).2.2
 · exact zPV c lo hi s0 _ _ _ _ (qEf.mpr hs)
lemma zo1 {c lo hi rep s1 s0 st bx ex es} (h:zP c lo hi (.orbit rep s1 s0) st bx ex es):
 zP c lo hi s1 (c.xy st rep) (rep :: bx) ex es:=by
 by_cases hs:hIn lo hi s1=tt
 · exact (h (by simp[hIn,hs])).2.1
 · exact zPV c lo hi s1 _ _ _ _ (qEf.mpr hs)
lemma zo0 {c lo hi rep s1 s0 st bx ex es} (h:zP c lo hi (.orbit rep s1 s0) st bx ex es):
 let xs:=rep :: (fOrb st.G bx ex es rep (Nat.xor st.rM (sl 1 rep)) c.pt).map (fun pr=>lN pr.1 pr.2 rep)
 zP c lo hi s0 (c.et st xs) bx (xs.foldl Z4x ex) (xs++es):=by
 by_cases hs:hIn lo hi s0=tt
 · exact (h (by simp[hIn,hs])).2.2
 · exact zPV c lo hi s0 _ _ _ _ (qEf.mpr hs)
lemma ze0 {c lo hi x t wi s0 st bx ex es} (h:zP c lo hi (.elim x t wi s0) st bx ex es):
 zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es):=by
 by_cases hs:hIn lo hi s0=tt
 · exact (h hs).2.2
 · exact zPV c lo hi s0 _ _ _ _ (qEf.mpr hs)
lemma zPM (c:ZC) (lo mid hi:Nat) (hlm:lo≤ mid) (hmh:mid≤ hi):
 ∀ sk {st bx ex es},zP c lo mid sk st bx ex es->zP c mid hi sk st bx ex es->zP c lo hi sk st bx ex es
 | .leaf j,_,_,_,_,h1,h2=>fun hj1 hj2=>by
  by_cases hm:j < mid
  · exact h1 hj1 hm
  · exact h2 (by omega) hj2
 | .branch x s1 s0,st,_,_,_,h1,h2=>fun hin=>by
  have hnx:beq (land (sr st.rM x) 1) 0=ff:=by rcases hIS lo mid hi (.branch x s1 s0) hlm hmh hin with a|b;exact (h1 a).1;exact (h2 b).1
  exact ⟨hnx,zPM c lo mid hi hlm hmh s1 (zb1 h1) (zb1 h2),zPM c lo mid hi hlm hmh s0 (zb0 h1) (zb0 h2)⟩
 | .orbit rep s1 s0,st,bx,ex,es,h1,h2=>fun hin=>by
  have hb:beq (land (sr st.rM rep) 1) 0=ff:=by rcases hIS lo mid hi (.orbit rep s1 s0) hlm hmh hin with a|b;exact (h1 a).1;exact (h2 b).1
  exact ⟨hb,zPM c lo mid hi hlm hmh s1 (zo1 h1) (zo1 h2),zPM c lo mid hi hlm hmh s0 (zo0 h1) (zo0 h2)⟩
 | .elim x t wi s0,st,bx,ex,es,h1,h2=>fun hin=>by
  have ⟨hb,hv⟩:(beq (land (sr st.rM x) 1) 0||!(c.cf.tg.contains t))=ff∧VLF c.cf.r c.cf.k c.cf.mS c.msk c.cf.gS (c.xy st x).Gs t wi=tt:=by
   rcases hIS lo mid hi (.elim x t wi s0) hlm hmh hin with a|b
   · obtain ⟨hb,hv,_⟩:=h1 a;exact ⟨hb,hv⟩
   · obtain ⟨hb,hv,_⟩:=h2 b;exact ⟨hb,hv⟩
  exact ⟨hb,hv,zPM c lo mid hi hlm hmh s0 (ze0 h1) (ze0 h2)⟩
theorem zOk (c:ZC) (hvc:Z3U c.cf.ba=true) (hpt:c.pt=mNP c.cf.r c.cf.pS)
 (ht:(c.cf.mS != 0||c.cf.tg.isEmpty)=true) (hcg:Z4v c.cf.r c.cf.gS c.cg=true)
 (hpv:zO4 c.cf.r c.cf.k c.cf.wo c.cf.ws c.pv) (m:Nat):
 ∀ (sk:Skel) (ms ks:LF) (wf:WF) (F H:SS) (st:Z4_) (bx:LN) (ex:Nat) (es:LN),
  (Z1T sk).all (fun j=>ble (j+1) m)=tt->Z3Z c.cf ms ks wf F H->Z4m c.cf ms H c.cg st bx ex es->
  zP c 0 m sk st bx ex es->
  (c.tp:Int)-(c.tn:Int)≤ ∑ A∈H,(2*((c.cf.k*c.cf.wo+∑ i∈A,wf i:Nat):Int)-(c.cf.W:Int)):=by
 intro sk;induction sk with
 | leaf j=>
  intro ms ks wf F H st bx ex es hbd hs hi jB;dsimp only[Z1T] at hbd;have ⟨ws,hws⟩:=jB (zero_le _) (ble_eq.mp (by simpa using hbd));obtain ⟨bsO,hsome⟩:=qc.mp hws;exact Y3 c.cf hvc ht hcg c.pv hpv c.tp c.tn 64 (bS.init ws) ms ks wf F H st bx ex es bsO hs hi (hpt ▸ hsome)
 | branch x s1 s0 ih1 ih0=>
  intro ms ks wf F H st bx ex es hbd hs hi jB
  have hin:hIn 0 m (.branch x s1 s0)=tt:=by obtain ⟨j,hj⟩:=z1ne (.branch x s1 s0);exact hIM 0 m _ j hj (zero_le _) (ble_eq.mp (qE.mp hbd j hj))
  dsimp only[Z1T] at hbd;simp only[all_append,qA] at hbd;obtain ⟨hnx,hp1,hp0⟩:=jB hin;have v2:x < 2 ^ c.cf.r:=hi.core.rem_lt x (bt0 hnx);have v1:=Z3x (Z3v hvc) (Qe hvc) hs.hHo
  by_cases v7:Z3L ms x∈H
  · exact ih1 ms ks wf F H _ (x :: bx) ex es hbd.1 hs (YQ hs hvc hcg hpv v1 hi v2 v7) hp1
  · exact ih0 ms ks wf F H _ bx (Z4x ex x) (x :: es) hbd.2 hs (YR hpv hi v2 v7) hp0
 | orbit rep s1 s0 ih1 ih0=>
  intro ms ks wf F H st bx ex es hbd hs hi jB
  have hin:hIn 0 m (.orbit rep s1 s0)=tt:=by obtain ⟨j,hj⟩:=z1ne (.orbit rep s1 s0);exact hIM 0 m _ j hj (zero_le _) (ble_eq.mp (qE.mp hbd j hj))
  dsimp only[Z1T] at hbd;simp only[all_append,qA] at hbd;obtain ⟨jA,hp1,hp0⟩:=jB hin
  have v3:rep < 2 ^ c.cf.r:=hi.core.rem_lt rep (bt0 jA)
  set pps:=fOrb st.G bx ex es rep (Nat.xor st.rM (sl 1 rep)) c.pt
  by_cases hrepH:Z3L ms rep∈H
  · exact ih1 ms ks wf F H _ (rep :: bx) ex es hbd.1 hs (YQ hs hvc hcg hpv (Z3x (Z3v hvc) (Qe hvc) hs.hHo) hi v3 hrepH) hp1
  · by_cases hex:∃ pr∈pps,Z3L ms (lN pr.1 pr.2 rep)∈H
    · obtain ⟨pr,hpr,hpM⟩:=hex;have ⟨hpm,hfg,hfex⟩:=fOrbS st.G bx ex es rep _ _ pr hpr;obtain ⟨c0,hc,hnib⟩:=mNPS hvc (hpt ▸ hpm);have hstep:=XE hs hvc hcg hpv hi v3 hc hnib hfg hfex (by rwa[← hnib rep v3]);have v9:=ih1 ms ks wf _ _ _ (rep :: bx) ex es hbd.1 hstep.1 hstep.2.1 hp1;rwa[Zc wf hstep.2.2 H c.cf.k c.cf.wo c.cf.W] at v9
    · exact ih0 ms ks wf F H _ bx _ _ hbd.2 hs (Yo hpv hi (Yf hvc v3 hrepH (fun pr hpr=>hpt ▸ (fOrbS st.G bx ex es rep _ _ pr hpr).1) hex)) hp0
 | elim x t wi s0 ih0=>
  intro ms ks wf F H st bx ex es hbd hs hi jB
  have hin:hIn 0 m (.elim x t wi s0)=tt:=by obtain ⟨j,hj⟩:=z1ne (.elim x t wi s0);exact hIM 0 m _ j hj (zero_le _) (ble_eq.mp (qE.mp hbd j hj))
  obtain ⟨jA,hvl,hp0⟩:=jB hin
  have hnx:st.rM.testBit x=true:=by simp only[or_eq_false_iff] at jA;exact bt0 jA.1
  have htc:t∈c.cf.tg:=by simp only[or_eq_false_iff,Bool.not_eq_false',qCm,qD] at jA;exact jA.2
  have v2:x < 2 ^ c.cf.r:=hi.core.rem_lt x hnx;have v1:=Z3x (Z3v hvc) (Qe hvc) hs.hHo
  have hvl':VL c.cf.r c.cf.k c.cf.mS c.cf.gS (c.xy st x).Gs t wi=true:=by rw[← vLF];exact hvl
  have v7:Z3L ms x∉H:=fun hx_in=>Z5 hs hvc ht (YQ hs hvc hcg hpv v1 hi v2 hx_in).core.lt (YQ hs hvc hcg hpv v1 hi v2 hx_in).core.memH htc hvl';exact ih0 ms ks wf F H _ bx (Z4x ex x) (x :: es) hbd hs (YR hpv hi v2 v7) hp0
def FBO (cf:Cfg) (tP tN:Nat):Prop:=
 ∀ (ms ks:LF) (wf:WF) (F H:SS),Z3Z cf ms ks wf F H->
  (cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈H)->(cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈H)->
  (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int))
abbrev VW:=FBO
abbrev mPV (cf:Cfg):=mkPv cf.k cf.wo cf.ws (1 <<< cf.r)
abbrev mC0 (cf:Cfg) (pt:PT) (p n:Nat):ZC:=⟨cf,pt,mPV cf,p,n⟩
def LC (cf:Cfg) (cg:LN) (pt:PT) (sk:Skel) (p n lo hi:Nat):Prop:=
 cO cf=tt∧cg=Z4u cf.gS∧zP (mC0 cf pt p n) lo hi sk (Z3W cf (Z4u cf.gS) (mPV cf)).1 (Z3W cf (Z4u cf.gS) (mPV cf)).2 0 []
lemma Tc {b:Z4w} {cf:Cfg} {cg:LN} {pt:PT} {sk:Skel} {lo p n:Nat}
 (hb:bOk b cg=tt) (wss:List (LN)) (h:ZT cf cg pt sk lo wss p n=tt:=by decide+kernel) (hcb:cf.ba=b:=by rfl):LC cf cg pt sk p n lo (lo+wss.length):=by
 dsimp[bOk] at hb;simp only[qA,qBi] at hb;have hcg:cg=Z4u cf.gS:=by dsimp only[Cfg.gS] at *;exact hcb ▸ hb.1.2
 dsimp[ZT] at h;simp only[qA] at h;refine ⟨h.1,hcg,?_⟩;have hz:=h.2;rw[hcg] at hz;exact zGP (mC0 cf pt p n) lo (lo+wss.length) wss sk _ _ 0 [] hz
lemma Tm {cf:Cfg} {cg:LN} {pt:PT} {sk:Skel} {lo mid hi p n:Nat}
 (h1:LC cf cg pt sk p n lo mid) (h2:LC cf cg pt sk p n mid hi) (hlm:lo≤ mid:=by decide) (hmh:mid≤ hi:=by decide):LC cf cg pt sk p n lo hi:=
 ⟨h1.1,h1.2.1,zPM (mC0 cf pt p n) lo mid hi hlm hmh sk h1.2.2 h2.2.2⟩
theorem Tz {cf:Cfg} {cg:LN} {pt:PT} {sk:Skel} {m p n:Nat}
 (hb:bOk cf.ba cg=tt) (h:LC cf cg pt sk p n 0 m) (hbd:(Z1T sk).all (fun j=>ble (j+1) m)=tt:=by decide) (hpt:pt=mNP cf.r cf.pS:=by rfl):FBO cf p n:=by
 dsimp[bOk] at hb;simp only[qA,qBi] at hb;have hvc:=hb.1.1;have hcg_eq:cg=Z4u cf.gS:=hb.1.2;have hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true:=hcg_eq ▸ hb.2;obtain ⟨hcfg,_,hz⟩:=h;dsimp[cO] at hcfg;simp only[qA,qD] at hcfg;have hpv:=mPo cf.r cf.k cf.wo cf.ws hcfg.2;intro ms ks wf F H hs hbot htop;exact zOk (mC0 cf pt p n) hvc hpt hcfg.1 hcg hpv m sk ms ks wf F H _ _ 0 [] hbd hs (Qf hs hvc hcg hpv hbot htop) hz
abbrev C (b:Z4w) (k:Nat) (tg:LN) (f:Nat):Cfg:=
 ⟨b,k,tg,if tg.length≤ 2 then 1 else if tg.length≤ 4 then 2 else 3,
  if beq f 0 then 4 else if beq f 17 then 0 else 3,
  if beq f 0||beq f 17 then 0 else (f-1)% 4,
  if beq f 0||beq f 17 then false else beq (((f-1)/4)% 2) 1,
  if beq f 0||beq f 17 then false else beq ((f-1)/8) 1⟩
def cK (b:Z4w) (cg:LN) (pt:PT) (tg:LN) (xs:List (Nat × LN × Nat)):Bool:=
 xs.all (fun x=>Z3X (C b (x.1 % 32) tg (x.1 / 32)) cg pt x.2.1 (x.2.2 % 65536) (x.2.2 / 65536))
lemma gK {b:Z4w} {cg:LN} {pt:PT} {tg:LN} {xs} {kf:Nat} {ws:LN} {pn:Nat}
 (hb:bOk b cg=tt) (hall:cK b cg pt tg xs=tt) (i:Nat) (hi:xs[i]?=some (kf,ws,pn)) (hpt:pt=mNP b.r b.pS:=by rfl):
 FBO (C b (kf % 32) tg (kf / 32)) (pn % 65536) (pn / 65536):=
 YS (C b (kf % 32) tg (kf / 32)) cg pt hb hpt ws (pn % 65536) (pn / 65536) (qE.mp hall _ (mem_of_getElem? hi))
def cQ (xs:List (Z4w × LN × PT × LN)):Bool:=
 xs.all (fun x=>Z3X (C x.1 0 [] 17) x.2.1 x.2.2.1 x.2.2.2 0 0)
lemma gQ {xs} {b cg pt ws} (hb:bOk b cg=tt) (hall:cQ xs=tt) (i:Nat) (hi:xs[i]?=some (b,cg,pt,ws):=by rfl) (hpt:pt=mNP b.r b.pS:=by rfl):FBO (C b 0 [] 17) 0 0:=
 YS (C b 0 [] 17) cg pt hb hpt ws 0 0 (qE.mp hall _ (mem_of_getElem? hi))
def cB (xs:List (Z4w × LN)):Bool:=xs.all (fun x=>bOk x.1 x.2)
lemma gB {xs:List (Z4w × LN)} (hall:cB xs=tt) {b:Z4w} {cg:LN}
 (i:Nat) (hi:xs[i]?=some (b,cg):=by rfl):bOk b cg=tt:=qE.mp hall _ (mem_of_getElem? hi)
abbrev mP (b:Z4w):=mNP b.r b.pS
abbrev I:=Skel.branch
abbrev J:=Skel.leaf
abbrev N:=Skel.orbit
abbrev O:=Skel.elim
abbrev KOk b cg pt tg xs:=bOk b cg=tt∧cK b cg pt tg xs=tt
abbrev Ob s g:=bOk s g=tt
abbrev uN (k:ℕ) (F:SS):=¬ Z5s k F
end UC
namespace UCC
open UC
def pX (sh:Nat) (a b:LN):LN:=a.flatMap (fun x=>b.map (fun y=>x+(y <<< sh)))
def s3:=[0xa,0x11,0x42,0x50,0x81,0x88]
def s4:=[0x688,0x681,0x642,0x650,0x611,0x60a,0x40b,0x419,0x458,0x443,0x4c1,0x4c8,0x2d0,0x2c2,0x283,0x298,0x21a,0x213,0x53,0x5a,0x99,0x8b,0xca,0xd1]
def pS8:=pX 9 s3 (s4.map (·+0x6db))
def pS9:=pX 9 s3 (s3.map (·+0xdb))
def pSc:=pX 12 s4 [0x2c,0x25]
def pS1:=[0x4688,0x4681,0x44c1,0x44c8,0x28c8,0x28c1,0x2701,0x2708,0x3881,0x3888,0x3508,0x3501]
def B0:Z4w:=⟨4,0,4,[1,1,1,1],[7,11,13],[0x688,0x650,0x458,0x4c8,0x2d0,0x298]⟩
def G0:=[7,11,13,15]
def P0:=mP B0
def B1:Z4w:=⟨5,0,12,[3,3,2,2,2],[7,11,19],pS1⟩
def G1:=[7,11,19,15,23,27,31]
def P1:=mP B1
def B2:Z4w:=⟨5,0,14,[4,3,3,2,2],[7,11,21],[0x4688,0x3850]⟩
def G2:=[7,11,21,15,23,31]
def P2:=mP B2
def B3:Z4w:=⟨5,0,9,[2,2,2,2,1],[7,11,28],[0x4688,0x4681,0x44c1,0x44c8]⟩
def G3:=[7,11,28,15,31]
def P3:=mP B3
def B5:Z4w:=⟨6,0,6,[1,1,1,1,1,1],[7,11,52,56],[0x2c688,0x2c681,0x2c4c1,0x2c4c8,0x254c8,0x254c1,0x25681,0x25688,0x84e5,0x84ec,0x86ac,0x86a5,0x16a5,0x16ac,0x14ec,0x14e5]⟩
def G5:=[7,11,52,56,15,55,63,59,60]
def P5:=mP B5
def B6:Z4w:=⟨6,0,6,[1,1,1,1,1,1],[7,25,42,52],[0x2c688,0x294e0,0x2a318,0x2b850,0x204e9,0x22159,0x23a11,0x25681,0xd4c4,0xaa1c,0xb154,0x86ac,0x1086b,0x1414b,0x11a23,0x15303,0x1d842,0x1ca0a,0x19162,0x1832a,0x3315,0x44cd,0x16a5,0x285d]⟩
def G6:=[7,25,42,52,31,47,55,59,61,62,63]
def P6:=mP B6
lemma b0:cB [(B0,G0),(B1,G1),(B2,G2),(B3,G3),(B5,G5),(B6,G6)]=tt:=by decide+kernel
lemma o0:Ob B0 G0:=gB b0 0
lemma o1:Ob B1 G1:=gB b0 1
lemma o2:Ob B2 G2:=gB b0 2
lemma o3:Ob B3 G3:=gB b0 3
lemma o5:Ob B5 G5:=gB b0 4
lemma o6:Ob B6 G6:=gB b0 5
lemma kQ:cQ [(B0,G0,P0,[0x204125]),(B1,G1,P1,[0x64b0030202c02e34544f08c41293448110c9]),(B2,G2,P2,[0x33009354264030280c3138004529180240220a4210082408c08488082c0260c60c6024c2210805]),(B3,G3,P3,[0x181a0a60030a0019080926402321088090091080b00d4091008b0898884a50a642c418c9063644184d0109803]),(B5,G5,P5,[0x60007c01c800128c8292430629003588c0050610464a1004a2f00600404801b804841a111901295110904060c8430814209091861211c2201021088a4989c01c809309441091403421b109e0202480b3100413104249425248098615083]),(B6,G6,P6,[0x1900943871a1a0188ac482920404254694c451700c1333022911284283])]=tt:=by decide+kernel
theorem Z42:FBO (C B0 0 [] 17) 0 0:=gQ o0 kQ 0
theorem Z43:FBO (C B1 0 [] 17) 0 0:=gQ o1 kQ 1
theorem Z44:FBO (C B2 0 [] 17) 0 0:=gQ o2 kQ 2
theorem Z45:FBO (C B3 0 [] 17) 0 0:=gQ o3 kQ 3
theorem Z46:FBO (C B5 0 [] 17) 0 0:=gQ o5 kQ 4
theorem Z47:FBO (C B6 0 [] 17) 0 0:=gQ o6 kQ 5
def B7:Z4w:=⟨6,1,32,[5,5,4,4,4,4],[15,23,27,39,43,51],[0x2c688,0x2c681,0x2c4c1,0x2c4c8,0x2a8c8,0x2a8c1,0x2a701,0x2a708,0x2b881,0x2b888,0x2b508,0x2b501,0x22ac1,0x22ac8,0x22748,0x22741,0x23a88,0x23a81,0x23541,0x23548,0x254c8,0x254c1,0x25681,0x25688,0x14ac8,0x14ac1,0x14741,0x14748,0x13948,0x13941,0x13b01,0x13b08,0x158c1,0x158c8,0x15708,0x15701,0x1d501,0x1d508,0x1d888,0x1d881,0x1c548,0x1c541,0x1ca81,0x1ca88,0x1a941,0x1a948,0x1ab08,0x1ab01]⟩
def G7:=[15,23,27,39,43,51,31,47,63,55,59]
def P7:=mP B7
def B8:Z4w:=⟨7,2,58,[8,8,8,6,6,6,6],[15,23,39,71],pS8⟩
def G8:=[15,23,39,71,31,47,79,55,87,103,63,95,111,119,127]
def P8:=mP B8
def B9:Z4w:=⟨6,2,66,[10,10,10,8,8,8],[15,23,39],pS9⟩
def G9:=[15,23,39,31,47,55,63]
def P9:=mP B9
def Ba:Z4w:=⟨5,2,56,[9,9,8,8,8],[15,23,27],pS1⟩
def Ga:=[15,23,27,31]
def Pa:=mP Ba
def Bb:Z4w:=⟨6,2,46,[6,6,6,6,6,4],[15,23,47],pX 9 s3 [0x163]⟩
def Gb:=[15,23,47,31,63]
def Pb:=mP Bb
def Bc:Z4w:=⟨6,1,18,[2,2,2,2,2,2],[15,31,47],pSc⟩
def Gc:=[15,31,47,63]
def Pc:=mP Bc
def Bd:Z4w:=⟨5,1,20,[3,3,3,2,2],[15,23],pX 9 s3 [0x23,0x1c]⟩
def Gd:=[15,23,31]
def Pd:=mP Bd
def Be:Z4w:=⟨6,1,24,[3,3,3,3,3,3],[31,47],pSc⟩
def Ge:=[31,47,63]
def Pe:=mP Be
def Bf:Z4w:=⟨5,1,22,[3,3,3,3,3],[15,31],s4.map (·+0x4000)⟩
def Gf:=[15,31]
def Pf:=mP Bf
def Bg:Z4w:=⟨6,1,24,[3,3,3,3,3,3],[15,51],[0x2c688,0x2c681,0x2c4c1,0x2c4c8,0x254c8,0x254c1,0x25681,0x25688,0x13948,0x13941,0x13b01,0x13b08,0x1a941,0x1a948,0x1ab08,0x1ab01]⟩
def Gg:=[15,51,63]
def Pg:=mP Bg
def Bh:Z4w:=⟨4,2,36,[5,5,5,5],[15],s4⟩
def Gh:=[15]
def Ph:=mP Bh
lemma b1:cB [(B7,G7),(B8,G8),(B9,G9),(Ba,Ga),(Bb,Gb),(Bc,Gc),(Bd,Gd),(Be,Ge),(Bf,Gf),(Bg,Gg),(Bh,Gh)]=tt:=by decide+kernel
lemma o7:Ob B7 G7:=gB b1 0
lemma o8:Ob B8 G8:=gB b1 1
lemma o9:Ob B9 G9:=gB b1 2
lemma oa:Ob Ba Ga:=gB b1 3
lemma ob:Ob Bb Gb:=gB b1 4
lemma oc:Ob Bc Gc:=gB b1 5
lemma od:Ob Bd Gd:=gB b1 6
lemma oe:Ob Be Ge:=gB b1 7
lemma of:Ob Bf Gf:=gB b1 8
lemma og:Ob Bg Gg:=gB b1 9
lemma oh:Ob Bh Gh:=gB b1 10
lemma k0:KOk B7 G7 P7 [0] [(0,[],0),(1,[0x7155351d],0),(2,[0x1c4d68544c43148690930a4229292c831881865886a539444b089248c285244c5870a0c45a16115],0),(3,[0x389886056105914121112925040a86130a48490a293a0242a121151466088202588209423210429904a1124c494640412115],0),(4,[0x63111000ac200204a1412115],0),(5,[0x3188a888005],0),(6,[0x2803111],0)]:=⟨o7,by decide+kernel⟩
lemma k1:KOk B8 G8 P8 [7] [(0,[0x12d78ec6d2e5],100),(1,[0x29a3870685458a68b168d255265b2d85c235e01a9a6858195a28de0d00eb0529353264950e0e320e9246a354bc08d4cf025740726253803b4072492a8db070954e234592cc90d4970154e2503b803a489a7132c51907701938070d07702c07781949544aa70651a9826c30764614313231307384c1932612c1364610d133207610d641c5149ba0d01c701c94a8341ce118a4710c34a868c8b01ce01cb18454341da01ca81cc81c99501da128c834a859901c1ca435a068b115611aa546ba01c701da08d70e407583868264aa383550e132b070688768381c61472483b80d2c038d34072286b4320aa64d1c258d258a2d,0x7807395cb6170ba5d3a10e34f0512954b8934b14d382c21c71c1250ee05868a],0),(4,[0x1c26530884001a452080204628524894d20960b250a09008168e06462701244205],0),(5,[0x3841a61109044a0005],58)]:=⟨o8,by decide+kernel⟩
def J7:=C B8 2 [7] 0
def S0:=(N 9 (N 18 (N 33 (I 66 (J 0) (N 72 (J 1) (J 2))) (J 3)) (N 3 (J 4) (J 5))) (J 6))
abbrev t0:=LC J7 G8 P8 S0 0 15
lemma c0:t0 0 7:=Tc o8 [[0xe12a8e562a1388a4182a0d40290a820c448a4530455048915e272614208e294a9560030d054841870b018e0283182280d200c0d04a099c0a090588545183900c89214015c0689848b205122d0115108a0c515006509068a848115211122081a801818c241c2180ca00d4806820650a00a28c00c0630289014a2186218231],[0x3014a006440660180606c02206c03006c0601814a0c806c014062214a01406c03006440614605806065006c006220ac01414c060061406c03018063014a0481450063006220630c0c050a006a0304414e00606a0061860881406820618a006a05006a04406304806a00648186016830a418c1806381500c280d41411029800c0d40a00d411088298140900c0c280c29040d40140d10c0700c0c6014280c61040dc0c00c60300c280c600c31800c0ca00c280c140c31400c0ca00d400c0d806110d00c29880614a00630480630a0440606308214a050168341a80522910c00d06148a4470184198063400cc09029c028,0x606141482061406826006140ae0220e14140a0a0a22060cc0060630220a0a0a3082980a0c440e605014140c0c0cc006061c1a14820c448a5098140aa00606a0141482442c1aa0063022300a061c8c06980a0cc4060660820614c006140644a02a06c05],[0x40318032830240c1864033028541118032830444a418191110326160e019802819a32019814060c019801861201911801940a088a019418222c329060a8830912c063006180518440a41851108818c01a21806229066018950303300522032844030a0330241c4c2c031180a6022481494410a453a01815614482388a60ac2500c500c0ca0605104c00c61a045600c61c0312214d854180c310280ca0148814a0600ca05014300c50c131148358452a00c0c60a0c031a886061486280303224a4886a29a858308503284c4198140e229065030941858052295088222806442288060630500606302860328a60a9031a0,0xa1aac03221c41852290650280644442806065006280c44300a0c1448060a44b2670e20611d123018a229806214291418e8032803180314030c304c46244a02906506030c422050a24030a180c0315033018440303301c0c030a03441449452500d3114c403281c41818c11019401818c180634829500650603091220328300c45231d0a814cc4e250600cc03114c451030322220603280c032c0330281],[0x300c60900c0c60180c0c60512120602829204428601414b01415200cc060300c700cd00c600d20180c2860c0900c60440d2051800c0c600c50603060180c61c031600c441460900c0cc00c3091200d209028440c603181500c0cc0c0184520301431c0440cc00d209090140cc16120500c141830905181800c600cc00c51900d80c00c6051300c0cc00c900c6181510cc514e00a615820c0c954ce02c419a2600d800c8d90600a8b4288a14600d1898030c03140360112450030a1103600360300a30480a48601803184a06481c0303186003481403031803144811700a14032458180314030c03600a05452914110a1,0x24b0c50c1814629228b07098387411a2860e1c046a370019c3c015189105140a453100c613106180a30948c45380150618d80a4c3c018a050188818c342914a8c032c46152140c30e118180a46a345152e1280614063006c018688344440a38036014030a11034460182470a1da02830301414300c1da014140c500c5031c00c0cc031440c3051840cc061300c500c31180c1470280c14c428514531a1c0180c0cc00c0cc41861240d3149440da1c090180c1490503160440c18300c500c91880c280c600c30c06019600c0c28519028296014700c180c500c300c3091282c44b0a8706044b070602828141414c00c60,0xa54a8a140a032c47050a089c0607060181ac152a50670a34611a51a14aa34620c60b1c052862a4c1a231],[0xc9b0b151aa50a0c1870a3740aa31041561429148ad1429c7811a14a50a0c1870e2237091a31c0a518d0b00c0a54b0180ae00ad00aa20a924a8c41214e25918a88552428628a181828143161a49c46208aac9689c6414261229146050e245922af00c0a5449a8445189022a10c186082828c028290a40306293a035a0282828a10470286018190414182831610c940cd0a85868980c380c0c901814e242a8a851a54a84310a28a9428660060a346412a85549c0606481a701628554917005060521920a9429a7002a82c1],[0x70033028030328051c0583180303180520982824060324281a0328182614302a25285140c58920cb0a4940ce00c18d00c0c1850145868a00c0c505018180c60140c68145890140c6838584218c2140cd00c98146890588616864a50860690908605051a051612a083850305a29041871513018d018b0194028c030298ac046a6532302830302940286018a10c90c04a860a0a066006180c23430c3003241a218601920198018a140b116aa4c153406019210c900ca01416ca4583152b10c0c60148214a00c903830c0900ca0180c300c90a80c600c300c50a09854860a0a0c452151ae114306486185006302a7231245,0x8b029a070602831490e1a14349014601450181468c8a2a8701864052c21961505018500c30c31a18311a282948280a28072a1a180d0a600a18340a281c0a30250a18640a3028600c0a48280a18060630060a180618602c505922dd0a646241822914e1264d3a0302970861a45ac114e00a58300c0a060a0c480606280c50060a0c60324e0c062c0c0303380306340d06850303062805850518050605032405280c0303063085280399160e180c03030630152690c168641602a4b2590c268b4319218a916c00c34c8432c19230198019814018c031203419c03104290c0c900c0c508282c0140c90580c50901814d452,0xa51890509a4d3c0291834b14615259348616453290eb01890349a43030d218a94ce00a682c1468638452c0315320a10eb01418140c149054d03051a18e1a01860e01346140e24de0268c4828280a0c584524142a21c382],[0xe106d05420d309542ac116e274269c052a945a6916c81a5805a2d90c0168b580d3402cc01d4189a09026a8458e191885b405942c0d05940c2405b42c2418142a181824380c23240e1830a42418290585948c05858d0c240594858d24180e300d0d242430303024181605b21a2805a41428039522d928b700d05bc1a160948b1a30071c1c701a28071c1a28682428d46a37426121806140a90c52e8742c2521415818140c958c82841a65]]
theorem Z29:FBO J7 0 15:=Tz o8 c0
def J8:=C B8 3 [7] 0
def S1:=(N 9 (J 0) (J 1))
abbrev t1:=LC J8 G8 P8 S1 0 0
lemma c1:t1 0 2:=Tc o8 [[0x520080181880101120103060122010802010a24281149401100c40a6250403198e8020c69080124a2140148a54081118018805100c210048021a81490041862008110050222252290818d101050224140c0a045841062212810c44318420520840312882148a40a20a0200880634060c004a180404030409014304015809008088041100481500480702008d00c080880600840100410100808805121b0940404200144201408420826204a080711081186a0520861582283102804200b52063082116905841042401080a0401029149528010a2020020544041848100e20c080480c0600840310481200a4a2010a49,0x10108044002044152408602242c2041141088014d14e2146918b0c1480a045048a11000d02a091418520032a34108a08c4a49b20283028114134830c0a1142200d331150d409054a155284297002a0c152010a44281860a1201a4018830018601b028018c2808240201820822142b152aa421c28dd00410102046c424523c091c40418200814280488b00404209004a850a34101142082091c00a48280a1814201008b00604c00810880ac0089050a4681820514900540b80a1061484020468443100841310a8458010304011802030a04106801605802440c4520c318602482818089481284082a0508060814820c60,0x34861358ac9308a4534160b2408d2c106a3553808d5481011a6400a4052855085217001ae1029042e248a454284284c2719034843848a690890b0a84090b41608245218c918548a700311b8018c90c905481012871204699016c10150480a40b12a12986a158214850a18a09050a17001aa5468c0438408521140c1c2d00a1814aa4220a810aa50842e00d06050c210450016004412c6414209269a4d2a9348106504d21161900208a0824b2044d64861a4c2104504c002060101040],[0x6b854261168b54aa934c830600b681420d329368ac106a341a6992c941a81208854a6916e8640281a11000950860448044002602a4c205]]
theorem Z2a:FBO J8 0 0:=Tz o8 c1
lemma k2:KOk B9 G9 P9 [8] [(0,[],0),(1,[0xe152cb8aaa5b44201f],0),(2,[0x1c2858686a597016b286cdcc40cd84a712c94e0319341368308ca918d34233050d0621148ca11a8b89b9487ac1670ba2ddaa30acc7085d9c1433cbd8615d061451828c30e00db354507a215441b32558a5a32703129612032831528a418c614186726f48acc4cd052406701b21450ea2c385c306191264a546855861a0e219844e01b068312d1543014a8854925],0),(3,[0x70650d0d61c01a1a8b0aa285249544c6824a8e02949298949a16118a26262a309149454c4c6154685864444985128a4a4b43430ac220241584a497006e029a181270500d49518945a0938281492c49890530b2240ac28a98910b421ad30914a4a4c52494c28928a86c041a0c253418460694e0510a444906145090a3024d4c2c0328541884a3018a0522a1241828a4231c0a0c5086c81920a6818c4e26e520d04558453031121423141151457048152116860a0c3042a8e26e520f13728877935213090521],0),(4,[0x380000c200843467010228584241514160005200614c0150035051443082c008108c00a002a0221208480101080820a001091c01400411420a0a804108231800884204101101884a8854925],0),(5,[0x1ac242824a010424240492105],0),(6,[0x12908005],0)]:=⟨o9,by decide+kernel⟩
lemma k3:KOk Ba Ga Pa [12] [(0,[],0),(1,[0x1c35],0),(2,[0x6230ca54e1476591f2143d295],0),(3,[0xcc529532654d1621461a84a3251a852a70d960b0a65054ac9176590f6582f6581d091],0),(4,[0x3312a031526428095288908a40c028d44680a80644128890053210424915091],0),(5,[0xc4a9101885],0),(6,[0xa011],0),(7,[0x0],0)]:=⟨oa,by decide+kernel⟩
lemma k4:KOk Bb Gb Pb [12,16] [(0,[0x1d3cbca861bb430dbd6a98f6d4c7af9a8209f],0),(1,[0x31e54f574bd0ccba9b7563dbaa9e54f372b4bae99b9571ae9aba571f2cc7f9653eba66e57852db9f2edcf8e9b16dcf576e7a7fb7279671ac7ab2c5ac41264bf3a4be91699c18c6b6e834f5570e166b1f2d8c6b6998c6b6e834f54a9349264dd4d1151d4f04992fce94fc4a932c89c99799c18c276e812f3568d1664392c773631adaa963b9d3a55d8c2766a9ced6e635b841aba6a73b5b125a7b984ee1026e58d166882825e7207269e49326e282cbea6838990404ecd20809da4a09b966a0b4f6a0b2f6858e40d5d050d3d640e4e3c92655c9264dc505a7e4b09a71827692826e5b04998f04994fac79b94cb1b0201f,0x70654d64b135334e2b2594e967c4b1a5cc6b7083574dd1f2cabb099c2ac9a5641a7aaaaf0a5d0a9326b18b0613b8309b96e43],0),(4,[0xc30504042010454940421504492c04940530a0086090808404080830850d290d409240014c2218080aa0a02a808002525408114850102a2181020218422023004a020c06121021020104180484114082490082066040530050a909051425406001828250908060a09824202010970044012804404041020104308905],0),(5,[0x61828229286a0210b0004005],0),(6,[0x305085404200005],46)]:=⟨ob,by decide+kernel⟩
def Qx:=C Bb 2 [12,16] 0
def S2:=(N 33 (J 0) (J 1))
abbrev t2:=LC Qx Gb Pb S2 0 3
lemma c2:t2 0 2:=Tc ob [[0x5330e49896e4985632c54a52b854a561258e1529354725a8e162a52b153828928c4b1951424cb4e4b1861418a30e4bab501b2983464c52b864c5a0a68e193135471598e1a3262d193818928c2b1990c14cb4e2b18a0c28a30e2bab501b4945a18742a52e1c3862e4c5c294658a94b835470da8d19317072d0536a8e1b314aa70b14aa70515724a6624a306d262c9c3462c9c0c55c919a8b3944b928c1b29351d87351d4721a92d2ca147ace4bc091a92f0deb38ae850a2ce4ba2ce2b18532c38ac6418861c18825a849961c96320c428d88254e0c40acc0c49b69c36534d430f4d428e430c83c5fdb11fed84ff6c170d,0x928b1921eb3a8e0c40cdeb389d87018628c38cc959c813b024c24e48ce2d406e41230c32d424ead406e269c849cd65c5dde931d9c819dd6593d05142c92e8c9505166a547459c4e60c12d350a391061d16d492c7061c3692492d8d230a2d04b18936e512c6516731d061249747459c97459c371062461a6a54796211722444a126a4c7059c96a2cc394d26cd428ecd418e49246cc518713a2d161868b1359cc64894945b1a461672096326f498e4e412d459c831d5a713d1868d989acea3a310939ace8b8a4b47c053c2c7051c2a58a9c1424d1c2a704891418e193464e062c7030a20b412ca54e152c70519347072d0,0x629515ba70e270a9954aa58e111ca3b0da9311d470a58d62954e11518a68b251d87251d1722a70b151170b15288251f058a9c2c52a9c115d6761c87ace8b62095319a2c44b3928b1921eb3b0e0c414deb391d83018328b398f030924bc3a2ce1b8831869a961e58845c8b350c3b3506392491b51461c8e4ac68616344d6731a260328c346d44d6761d18849cd6745c52593d049c98b864d04b170c9a3dd24f43170d192c70d1338689595a31495ba68e270c9958b268e111ca3a8da9309cc70c58da3164e11518664b251d47251d1723270d190970d19288249e868c9c3462c9c095d6751c87ace8b62093319a2c44b3,0x8c9c8661d0d18b8b62c64d18a97264a953468a98b262d162c64d18a94ad895e190cc3c8651e4324e2726a63726c54e08dc9b1534e9c3a12b259d87259d4746a52712c2a726a5864c6ccc9a9992a35850a9c2c52d16184d6851c94749c4db9f0d164e4d4b0a98d99935332546b0c193868c5a2c309ad0c3928e9389b73d1fdb91c954a2c98a0c472562a70b15297045a3262e175a08e4987264e26a636a494d4749cd4745fb1d1f064c6e4a2a2d0c39a8e939a8e8bf6393d0a94552a3928e4aa495524a3e0c944d5178754924f434e430f4e428e8c364e2580ca94b854b08a970a963dd28f82970b153470b1338589595,0x994b864e2d1c3254d2a5c3272784cd13264ae14a3744cb15383162e15353c26589932570c51b6266],[0xcae2a8a5c5753a998d19314aa52b26230b498a7ee94b458d9314ac56264a8da124c959313d4725a8974a3ad2619fba4ac9726352d189ea394d26c52d18a670d19312861c94b7a8e33298a4c478a4c27f748d8acaa8992a4c414ea92d2d170d494d270c391eeb346c558a30cdab38adab389e830a551529312629c0e4a5a2d2cad2a88b0e53b2cd4b453153c2c52828e534948e59ca66249311e07246c5455aa314dcb392dcb391d828955060c4d8829d925a5a2a4c1672998cb0e47c2cd1b155a0963a03280c824ba361424b398eea306d2248310a383106331461c67426c418e6c412d4516723c50495d1670b92e00d,0x44d6731d18819cd6715d0c2ce2ba061ec398e0d414dec391f02492cae2caa895c5a5c59550623529532554e149470d14a564c55294c94a0c5a9d2d17464c52b470c988c70c92b168e132564c461468c98a34695c3128c9a317095a3270c4a0c24e8623da9cac972636a52991b852e193c236a5424c6e1a3262e18b862a9e11b9263462b133864728e335104189653aea47d7513da9c6c56571744ae298992b464c4b49867ee92b2595c5a595c531332418719d5669592a88dc98d33864d189ea38cca666428e59c66a229309fdd2362b2a568192b459460d9418514288b5253192620566208252e6b389e6b385d16862,0xe0ca9a5b8b934b2bc23716963582696d4d2cad2c696d2c6b0c05a9b938b2b8b1a5b8b1ac2a6959534b69656369d2c782864d4c6d29953931ac2358c5a5a52b90c63b7529a4cc8da9d9631ecb14f65897832636654e4c6b0c98db84b1e0c5959b10c392ce639b105349a08b9353931ac2646e4ec318e86895c5d8651ec318f1d46653931b53931b4324a8da26b428e2930cca6d8ec68a36a635854c6d3a58e846e4d4c6d0820963448a6b3a8e6b398e8c40cca7046c56236861a314a8dee963458a646d14b8b2a8a9d2c65237270c451aa398d89311d462e2e1a20a314d164a398e2930acc4ad089]]
theorem Js:FBO Qx 0 3:=Tz ob c2
def Qy:=C Bb 3 [12,16] 0
def S3:=(N 1 (J 0) (J 1))
abbrev t3:=LC Qy Gb Pb S3 0 0
lemma c3:t3 0 2:=Tc ob [[0x4f4310c822252851124444856569520c442a91112a895c5283090aa828489284530a0c28155061168283141418a02ac180ad05140970304544a181292e0c08b4241228311121430514258060a488b050488921448889142581222c1424442848a12c088560284a460a0a222444a1222514090aa091128914301830a3028314243085e8621f4308fa182613830500d144b022c140960c14244486c889608911289251381144e0a112c060a8912448895182444a9442b006c889503241260c0628914124544892244498a12226492154036444981921150512180c90918245030c44a123014fcb10fe5847f2c13f9605c0,0x180c614126822a0a0c50606065048534126814e060318504944c1218c05308c242890a0c1848a18c0311245182860a04a824a25093014c83181418a121844b04914c05120d8da9509228906a4b01892283685049604a806e0a0318504914c09500d8428328242830c1862850c060c508452a210a18c05128460614141a30930299031418914225022605228550a0c0550441b1b9260a45220d29148836806d02960318148a60883610c29141b805063088506183140c5141442518124c42143180a450940c482834622609320618512304],[0x4a28ad015618140aa1811434a510c608a4608960898229123006a8c0314444590930a928a9262814929492e0506096860305232860150d189260a450698902b130a80860a183050c142444c2c4c2b0a11322824a2a2c11289848c0526242492d090c1848a08ac1222608a448c04ac0930495091130296048a70304582424d0150da0928ac1150614125222a860c245089854929506244492a88585306216448610b0b2284889a5509321162614618614054c0a904a1a8301492b0258186029284a6183091822614a524c2891128a621615428859121842c2c8c1222714c14c825898518a186015502a42286fdb90c840,0x1c3169635860c142822e0492545a02ac097006d09112c114492184a824a8488a46029144b022c140912c08b0509121806c2b04945c182860c0524ac300ad0302a860250d492431812914225812604a448a01a6280c311096414c2a0c18302]]
theorem Jt:FBO Qy 0 0:=Tz ob c3
lemma k5:KOk Bc Gc Pc [16,26] [(0,[0xca6dbd5cd130dd8986dc4c35e2619f230bd9185dc8c2de4615f],1179648),(1,[0x386f19c374f271633885365cb223f16c708c6ebcb375e3e8d8657e9b2d72ce1b8eed78f546b9aa4dacdd6cf0a65b55386e5b49baf2cdd7366eb6b59385d99c2daf84c375e99baeccdd6d66eb5b71a8cb1e365ee59cb69d51ee78c66b54dadb29c2f1ce171e70b57954d3c4ecf1373c4bcf11f],0),(2,[0xab51e358ae9a4bdad25ece8f35b479abc318cd834a9a2562c56267864afc69d63f1e9cf671a4d6347ea79eb4dce1667ce82b36d8f92a69ae2c6589b41cc59155a1c95926329147b19c2ccc6a3cac6a3c9e81ad2b2dd86158d348f929569f1a5472d2a38e93af469157323116348aada4555ce55ccf01ad46525136722694f1cd137b2cc2b1a271f25a8461a546cd06568d2a3369519748ab9a0ccb1a4556d22aae351a6722a58686b8322391b3221d5b221d5723913b239137304542af051066c13e38e351b8658274e83af469f1971a8d93f8445a47d3d23e5e73465636224e91f1f85375a59bad1cdd6366eb17510d,0x4c9a4a8d69599955d1a8b351a32a4ab8a6166c68d4e1326b85295b192c64595933a34a54c25b71d1af1ecb98b386c3a5b59d2daaf4a64b46b97a35c7d16a34e2e14b154b2b4b2e4a5b65d1af1ecb98b386c3a5b55d1ae9ecb94b386a39d2cdd51a666b52f54b959bac9e94c362ba26a6a3b60d5470d385264ab8b8a5a6a3a5ab332aa6195c34a7c65d23f1e9f15748fa7a7c4dce654cd23e5e73465636224ff081b15375c59bae1cdd6966eb47c160d741ac635e072c688dc196326e0d19529a6953852658ad1c54b14aa326950d34e12b1b846e0caca971664aabcf4d21b668d15b468aba434ed21a6e62c1ac6c5c92,0x4dd1c9c51dd1351db070d1664aae2d25acb2a9b834725a7256724e68accac6d22dc4d3269168d1dc9e11b4a3702dd15992a6970a91b234ccc6b4acb4cc96b48ea4b78d25ba692dcb469b3a34d5d1a69f82358d1d135d11ac0eb8356385295496e5a34f1ce1b8692d6b469b39c358d25ab68d357386a9a48eb496d4accb1b0d29f4e94f974a7c7a3d59d96ec68f55765ba9a3d53d96e9709c74476a0eb0e31322dc1559527150e16b1c1a2cd469c0b696827474d23b8e351b26bf37359fb38da9b1a7456d23a9ea270bc3385c39c2d2e2517159588d9325270d26526589c59652ab8e0ab92962a8cba3193475a32d4599,0x18a3b1955974744d63628e96d4718d6595],0),(3,[0x3042518945848a2a2b82812e025914093085510dc0a2928b12a322930b0b0aa260a4a4649602510942158531405624964434543529f4694f934a7c5a53e1d1eac68f55347aa5a3d51e020c2451515c01a6216051298214419286090cb06109860605220aa894b0c8a4c48ca5b70d1af0e70d834b6b1a5b54d2da968d72746b8ba35c3d06450514b6c5a35e1ce1b0696d4b46ba39c350d2da568d72738691a5b46d1ae2e70d130905],0),(4,[0x300041800116020c0510d4119158100664525145604015412041149601041c02261008104a40442c0510905],0),(5,[0x208005],0),(6,[0x208005],18)]:=⟨oc,by decide+kernel⟩
lemma k6:KOk Bd Gd Pd [16,26,27] [(0,[],1310720),(1,[0x1925cf4e540b6d02d740b3d90bb642dd90af],0),(2,[0xc34e5c06e9c0c438b3992d8cc9266a4d1b530a46352a99a954ae252ab1992d1d0a6670a42b4268d99245c699246ed482ec4c92c6649473249599243e4a5],0),(3,[0xc06c4358c94b1f99c7e569701a354ee4ea4ab14498a350daa686d4b436a3a1cccd0e65687327810d1250c60a70435a5a1cd1d0d656873274358da1cc5cc9626264a1ad8d0e68e64b4343599a1acad0e62e64b1343987992c2d085],0),(4,[0x1821014a9bc8e0010c94b0850313009124c2140d085],0),(5,[0x3001085],0),(6,[0xa840],0),(7,[0x840],20)]:=⟨od,by decide+kernel⟩
lemma k7:KOk Be Ge Pe [27] [(0,[],0),(1,[0x64e2968ee299231f44e689aa9334d4a59664ac762a47a129cd0a0d6648675261baaa9532d4a98e64a8f42935a1499d0987684c37324178e9920dcb781921acc90b6648377132553a131cd0b0b664837653246399223cc90ae6481f954d],0),(2,[0xf99285c355566821bb4d0f58e64a9354839aa719ca2418d0dcb687a4f516352da8a087ac74374b992a4d538ce7140c687a4f4371b944713a1b87c54c9186648873242599203e250f0ae8784f253188cc6d26988c4e5ae4863e05a84c6342513d024598549c6a51a1e99c82398d0f4ae87a4f62f13e06943753b1ca8d0f4cec5e6343d2ba1e93c82309e11625418391b0f24d3025c0b104513d072343c6b9a9cdcd46e63465616064755c1ca8d92936a6c6b32531a9c96d4d85e64a275390f94b9aa5e41260a6ecb32561b242ad03528d4dd1e64a8753a2da9d0edcf066419c56a741f893242999212cc902e6480f1945,0xc18a3aaba26a3a5b2a9b8a60d744c46a532518c0aad2cbc327134e04354ba1ca3d0d4ae8724f4351ba930cd0e45ea542b325138a86e4e0595938b2872674392ba1c93e12ab11a1e370428d1d35951d43565a1c31cc9586c548743535a1c19cc94c686a5b4382b99294d24b637831721d0f0ae8784f60c2a6131198da4c9586c5c8754735a1e19cc98c686c5b43c2b99294d2665674666550e58ea54c343647992a1d0e4cea54634392ba9514d0d85e64a274360],0),(3,[0x6084a3128b09145457060848a6280cd02525c04b2281824c21544363e538f92d1625d74c6eba5353b23a4c2988564c31a9d92d4ec8ea2c09602519c05250944604a10ad0a10ac0c5015198925910d150d43651a1b24d0d91686c8743931a1c94d0e49687247808380650e10e8704743813a1c05c36160311216051305304288325304475d43a9d91d9304ea760f150d24a310a62586452624a624650d5868728732541a1a98d0d4a686a4b43913a1c85d0e41e83824505143545a1ca1cc950686a4b4392399290d0d4568722732511a1a86d0e42e64a130905],0),(4,[0x600001060404900a3128a928a2b0b0c40380509401541182a61012c82515803050a410aa21b8114a464360148cc2100d070423062206304a10a8ae3100e04484c091880a2a2230246211480321b030806825322929249145614c4030509401541218301025305091045c062012908541114510c0c0825152020842e015902b40549441080a3084030905],0),(5,[0x300041008aa21a322b012600aa0904520822222010510905],0),(6,[0x5],0)]:=⟨oe,by decide+kernel⟩
lemma k8:KOk Bf Gf Pf [28,29] [(0,[],1310720),(1,[0x8ebcd66ed9b766bd99f],0),(2,[0x15a9d697168e6979a3e657993e63798b8d],0),(3,[0x1057c75e9d797168e7979e3e7579d3e7379cb8d8e5c6baf1bae9c58f147c9c1d74dd72d92cd92ae2978a3cce687991e62798585],0),(4,[0x822c98a04580aa52b446951b44ac9c225324ce7879d1e7279c585],0),(5,[0x4004044485],0),(6,[0x40005],0),(7,[0x140],20)]:=⟨of,by decide+kernel⟩
lemma k9:KOk Bg Gg Pg [30] [(0,[],1572864),(1,[0x38a6d3244ba6732433a65b5545968b1d947b24f6076c0de017c01f],0),(2,[0x31ae05476a8dcc43663371c0e29bd83c743062539928ec946e62e833b1a4aa199682cd324619224d6399218d62dac572419a8e028b29aa42b6928ca68c335459b9ac98b64c4f2415a49b30cd9464c7326359319cd496462b617d2e48932543be5724299291d61ba6332413ac1f4c36480f15],0),(3,[0x63151244944a12459110924d091121308aa48cb094a8be877c8ef89df0bac0f4c160ac250950457d264a837ca64a43586648235836b05c9016480711],0),(4,[0x31880c8060a0aa208d4164807000022886620184450c60a1249046a0700c22a4a40a12511951200a0ac230302281090421411420a8661080a420830209009456820f60311],0),(5,[0x18c4002a884002a00210054505214111],0),(6,[0x140004111],24)]:=⟨og,by decide+kernel⟩
lemma k10:KOk Bh Gh Ph [30,31] [(0,[],2097152),(1,[0x4768dd17a1f],0),(2,[0x239c6b8cf16e2bc4f],0),(3,[0xa5536965d3948dcb944dc7942c5],0),(4,[0x20893a0c5],0),(5,[0x11245],0),(6,[0xa0],0),(7,[0x0],0),(8,[],32)]:=⟨oh,by decide+kernel⟩
def Bi:Z4w:=⟨5,2,110,[24,24,18,18,12],[7,11,23],[0x4688,0x4681]⟩
def Gi:=[7,11,23,15,31]
def Pi:=mP Bi
def Bj:Z4w:=⟨6,2,114,[24,24,24,10,10,10],[7,57,58,60],pS9⟩
def Gj:=[7,57,58,60,63,59,61,62]
def Pj:=mP Bj
def Bk:Z4w:=⟨6,1,48,[6,6,6,9,9,6],[7,15,23,56],[0x2c688,0x2c681,0x2c642,0x2c650,0x2c611,0x2c60a,0x2b881,0x2b888,0x2b80a,0x2b811,0x2b850,0x2b842]⟩
def Gk:=[7,15,23,56,63,31]
def Pk:=mP Bk
def Bm:Z4w:=⟨5,1,46,[11,7,7,7,7],[7,25],[0x4688,0x4650,0x14e0,0x1518,0x22e0,0x2318,0x3888,0x3850]⟩
def Gm:=[7,25,31]
def Pm:=mP Bm
def Bn:Z4w:=⟨6,1,34,[6,6,4,4,4,4],[7,57,58],[0x2c688,0x2c681,0x2b881,0x2b888,0x23a88,0x23a81,0x25681,0x25688,0x1d888,0x1d881,0x1ca81,0x1ca88]⟩
def Gn:=[7,57,58,63,59]
def Pn:=mP Bn
def Bo:Z4w:=⟨7,1,36,[5,5,5,4,4,4,4],[7,15,23,39,71],pS8⟩
def Go:=[7,15,23,39,71,31,47,79,55,87,103,63,95,111,119,127]
def Po:=mP Bo
lemma b2:cB [(Bi,Gi),(Bj,Gj),(Bk,Gk),(Bm,Gm),(Bn,Gn),(Bo,Go)]=tt:=by decide+kernel
lemma oi:Ob Bi Gi:=gB b2 0
lemma oj:Ob Bj Gj:=gB b2 1
lemma ok:Ob Bk Gk:=gB b2 2
lemma om:Ob Bm Gm:=gB b2 3
lemma on:Ob Bn Gn:=gB b2 4
lemma oo:Ob Bo Go:=gB b2 5
lemma k11:KOk Bi Gi Pi [34,35] [(32,[0x310734106b410673105b31057],120),(33,[0x38c288b4833c415e209f9037c8178100f],0),(66,[0x38630a104208294428c8a08812e0351220448a50928948c3034542019891449888660c810312c0ae1850331052091d2009d200585],0),(291,[0x38630a12a08412308458a3218154108a562a0960228408622108c102189041282901304a41102083242a231005],0),(163,[0x50810460164610218e048a562a0948104a0a404c121a41102083242a230160],6291456),(36,[0x630a12a09604908a8154a8404604454a5502a562a0948800604a04a04a102046220086304081180242a209418520009828948220420448231005],0),(37,[0x61295c288a8210204452b000231244260220431005],0),(38,[0x1295630a22a1010041805],0),(39,[0x318511504204088008a260409005],110),(165,[0xa18a181284080a405c102102048a54ac541290209420260220410230160],60),(166,[0x2204088501440b811409152958a810c20808c08810160],116)]:=⟨oi,by decide+kernel⟩
lemma k12:KOk Bj Gj Pj [34,35] [(32,[0xa53940b33940a7a939407339406b65],60),(33,[0x39437854b2d2e2c50561d0b0e045c0d353261987369d47369d0f15948ec396a527430b369cc6d380a6c3008e93ae033d7015e3006f1802f8c00f25],0),(66,[0x868670d34a88322c9702b8b93138448a906a20d9260a5a3828511222862a5a512230530865218e1a4634a2141b93141433815c8e1106a5483435118290c18a144418a18a9694488c14c2c0d2828392821a31a43726122a0d81951c3486b4b868d30aa4351700ab8a0e286c561c424515411571c961c38c245c08a8b80c14d06129702a1a94306448a5320c0da4c0c43065050c54860c6031829a0362b115801aa38c951130501ac38c819128281a0220c534145188a06a8288a5314c0a8671538ac3815b144521a50a514c705086310c60c28299019c5a5420e815b0e2894149488514280d901941428a223031854925,0x1c0341487050b0b486d2b00d2168e3262a9a552c02460c70d3883453870d036484b4c018e1a48437050b286f00d30ca52cb920a30c148694b2e00dc0821a18a4a704245a4e031430e0c223150a587050c18441ac18a9803182982134],0),(291,[0x324432820423004822910128a088040580a60100b042690452538015482c180a68020453091184420108c022c0ac022808c10825841022904538305482058016029a0e01640420862a80a906c55290230081080463008c161c0205830080462804948809843010229048ac380408430823012e2603602084100a183027008c040809402d008104c408258040945404c0a58d284054188154104250a020463402c4e0102506021884300b818200808a02e0114223002c805285010230091483010c06080941418420ac0114888008118841050a0204601209120c060512a055c41185082404040b002090100821854925,0x1bc0168587006d0610da18082420a04060202600205802687050c142804380da910829020c21050041842004228600969c90969c01b629548c18e1a43504021650408802c04],0),(163,[0x25a7050a00dc969c01a2ad282010b290c91189942440484b2e010230349494e00d29a0604021180458c022804b09494d0295223060a01213091413010120b243527148108c9305252081080460270083010108c153801600420243601060a681488098412d2886020420258434506711060a602084310410118c80a90404a11528405402010211a0c08c410208b0a0c0411508411404a02043040104282010211a0208c40a0810404601280808410e0a110e11222819004303012808101500821800a5010804084040810128219010218940c8a220305104815d16013831202020408240501026004530100821854925,0x6b0d061a180824300154c0100b004d086d4b4d069a18036a437],5701632),(36,[0x1bc00000500ca00060a16101830328010121380404d00561014b800508080824243000008a00864886511811427000c0200426929018005480005340014c2302046011828088412c208a7000015380014d0700810830084600563008a0121308014821013010414202700820231481280008202a0104208a00000b0180580202618045080080a0a22000400b20002280140230108413088854925],0),(37,[0xe00015968584000a0c34301048481480108a1201a4000a022804b080a00a804c201010400280c14300042c84925],0),(38,[0x1c19414050b0b280a0018686020909480c0ca8b80240349480a012c25202804c280820a0286440854925],114),(165,[0x19697050b0e2e00965a5c182830d2e0a18082425260162c910419424104e0c0d252534046005402584a6808a0130914a410210121220a7008a929058026804c204130104141440431b1a9041010805c1420a53001640431854925],112)]:=⟨oj,by decide+kernel⟩
lemma k13:KOk Bk Gk Pk [2,34,35] [(32,[0xea09dba826e5aa381ab853096e14d5785353e1413b49809ba4c04be95c84c9b721325dc84c8f],12),(33,[0x1850d28e8da12a5a5b8c6e1e31b47ae0c9eb83178c6b1c29acafc032704818b8240c3e10b0c78a08de2822e1b1a92e38d4b89b6370f1cda3d8361ed8d63b6351f1c133c704af1c11bd8045f6010f25],0),(66,[0x45111415a59801598981b830140d3035546190e88322948aec4002b3089114345306966005660618d28e00cca182980379c9190e88a5080e24321d114c030546a229356118a14e0a145828508c8c2a3030abb4e311e114282a630dace321d114192a34a42934e011d446d96700a68b0aed3802b30923a61a60698600c1aeb38c8744691300d259c615a40c9114a45551c615a4545036061f498643a2a0525226cf2830ad20c48c12424930a603ca0c87445283c79418569233ca0c8744305144889c60216e30107108910ad0191580c91165a70056603436822d35030ad251a7010f20a4a69880127f620623c2a88925,0x603a01082c0603887002d0d0c9a9603980ec14b82816e0a1a1958d21c0082684e66301c73828634e0ea92d353535c143432b36a4049c4c2d29ab0a160306508ad08ac81832865581a958942c28460c6032845168ca18ace022e4428696968ea5392d448b02204125b828224dc94d2d61818501832a5864d48e4d2d4d2d19161c623c22d2da180b70501930760443a822a03065dc8188f0a4d48033293450a222980a144580614445060cc028a602830a0c1540a0cd0c11221832855670056611142832c303450a0c283050ceb0e00acc6a09188f098224],0),(291,[0x301d028601090c6c4c490c28ac0912a8086143500c185330614c01480c4298290400d182a02830921900c14292288d402850c312144492a0a0806108aa140421a1a43083660c9b52310c845369181886421b009460a9928863460a1829046150a520302a62014286188080854148ad0a2a2182b1a845632021251480861128c604a29222443110c14fae7862190c029148086650a218f3078641a0219441150422082018d1a900261288960508a251542318229491140142822879219068052048308495010c8254480874c3000b104110450c082410882288162258009840920a20318905],0),(163,[0xa04060c1480622182830a58f24308d040142904c44820182101424a04980c20c3000710125060c148114a1880504159548302243030228283032040f59800384214822349635eb30c83400a620183234845204430510868a7acc320d00c18288486444928c4181b4c90c83400a62094d9a48621c005325224089b50e0c4380308494620988884510d0c825a1830c001c404a0480b024044110664e24320c80240108024129024988a024051100c4841110248104c210012018291203088802088242220b183800384088a002809023a896001608144084900825048080c50f20308d0400441c38700130482404a82985,0xa115801b423200a61530310e0108c15421b02846508abda90026120a2a43422a8454250b98800162016350604140120a03105040283460a1480c14a0188035014c0141a533080c182834098a081849488a824443120c4428860],1966080),(36,[0x180ea1218100010c690c4808515a18120510c2868c01080148a406210686cc181a530060a850125000309234600146244492a02118328460a15421a1a43083664c40423101086c0251828863460a01426468528c0c150085414a02140422a2b4228861128a608860a404300510cc40432896120806301012c694c2604b0a84404948a29188054c942922018424320210d0888088220318905],0),(37,[0x7308da18043000008521810a1a40a40200d0100824c68089250143421b0836000148201490c68a40434243020088062120101098888905],0),(38,[0x5090c080022486145604286800d29841b00024c4928c21210d0da184010148694c0404343004188490888905],48),(165,[0x508a8686c0188034a4360404925404230650908aa10d18421b0060a2082014a0218043005456860088062120a2084208054080204104b1a431a3084348624849454810128050218624082985],30)]:=⟨ok,by decide+kernel⟩
lemma k14:KOk Bm Gm Pm [3,34,35] [(32,[0x643cd90eb6436d90bb],393216),(33,[0x1c99c826fb0971b082c784059c2029e101370809784047a9],0),(66,[0x1b81992c548d62a42c128b2512c54e41ea68918e064ad02a984ba616182a40cc10dc4e28760f43080938404389],0),(291,[0x8c8d62a42094a9c0821285448c4a84131a06e01441491a14045089],0),(163,[0x3032946b1a1494964532311b032570918d032de43420c941305390389],786432),(36,[0x2338190128d6202952660504129030000524109520a4018e01192a131a02c229214045089],0),(37,[0x232029014804316214045089],0),(38,[0x46405240045089],0),(39,[0xb032100a400086245089],36),(165,[0xc0ca9c14a921884c64c045089],12),(166,[0x6064822844b1088a9],24)]:=⟨om,by decide+kernel⟩
lemma k15:KOk Bn Gn Pn [1,2,3,4,34] [(32,[0xb65824bc2848f9608b72c115e14227ba043b63085e6aa4207cc084d71b03d34079680f1d81d9a03ab4074ec0dcd01b5a0367],4),(33,[0x703565a571657152193c619a596c5c50204ba0405740806f08106e102078a9ad8eba4c36f916678c2acf1853b4f87336c0d66d819e87198de3317b561ec3c393e1c5f0e1f86a7c34be1a3f0ccf8657c327],0),(66,[0x958002890a2b24c0041fd158083fa27319410052d1430c1501cb84564a51c44b00a5a280c4ea2728c03127ce20028e9001038119802890a2b25450c305705588014b45024d8466051f28ac943147912c02968b832a300a3a4024de466049bc89ca304818018481198040d122b25450c303447100147481866015a08a039348cc093711592a400712244e5001449d1592a286182b2280c0c324002070a27312240cc0185122521a38900a3a490041748cc082e91394153101e48052d1553ca00c9c48551b10d2030c902a2a442afc8c359f14736a6419a0a0a69d012d3a023995006691c0ad23813a090f0c4f8617c307,0xc0312889ca00a4d22b24c0041ed1592601920c0c0312c89ca00a4d22b24c0041ed159260192144830524150860a89609300c0312889ca00a4ca2b250107b4564a192144830a241908a0c4908542483060a89834126018093551394d0c008361159280c4d22b250c90a24185120c84512241908542483060a881834284049b289ca12290a206281a242a4291120c2911224182b0500c92144490a250490a2428892860024b34560412489cc22c988014b4548031248cc072cd15928083aa2730020f889cc22601895546014748880625d1980c4ba272961818ba0c02968a90041e51980a4d22b250107b4564a0313e8ac,0x3a48513024f39202665214484922389009994311305018c3e6a004cca42c30e028e93214495c5c4152d1592b8e871043d4564a19c41539159280838a2b250d83003a6a2b074d44e61c4a3882a7a2b24e251c4041c115920ce2029248ac95c4041cd15928618e231c4606018904560a7e89cc00a49a2b241830c01c95456030e889cc6015d16008341159280c4922b250d600834d159286c0e205a2c8ac9430168c22b250d82860a0051a48ac0a3491398020d5456483061818093591580e4a227301860104ca27318030c028bb44e60618c140558745824c03060189044e53430014934564b63430010754564a192300,0x1c0d595c5c4338b886710c3055c595c460ab88c150c2b2144c64609143224508aa8c02b4144831610ce218a141850a0c141860ac029c460a0d83e9809598282a142158305587012b308a2b0a2a242c182ab3009598494450324483120c1488524842922288512428430642142b1302294183052294182b00c15121428ae049a0892428892144c183024d0bb9002566184630aa8c026650a41460147490a20c282b0e480a],131072),(291,[0x22b3720044c250d16014202e005901840ac051211428204c010c0230111517404928a020e10802c01114402a028550081210c086016819424b28083840908430e00540c10a02340288121248218418040980404a00a8424813044711983050a028160140a8040411c60281aae40083840c12808043300ca1828043018102a0a9e50044c104d0602080d085608408c04b008418b110124a288101020a1411c4406490862020a02818a68100921020c1c34800898221a10041812c024818104056300c100b008c012808090811028402480c08a020c086102820110046012209001420c50e1c020e104020412410c45125,0x3806102a201415c5454414c454448b10c1014c58454c181561618b1002160a2187460a00ae34260c0a86c0eac70042c145680815d02b6030815808],0),(163,[0x21860c150a248b160358b8b10c9060c150a24829d019214850860c842a24288305441828a7048a1b114a03588a5018624b10c30528485214418512428981242291121489828148920c40e5690582942949250c2a8a924a5060a98b886182860a182924a54461450926202e85482c1602090a898a2a4c85125853185121445120945494c60908b42c250938b89425182ae250938e871284a305430ae015c02b41845700ad090a2512428892144a092224a18124845182b6288506b1442830c4419258a445182b62911460a86284b20a617048c12094a0cc12055214890b422a19146142949258082420e9a82c1d350388,0x928ac4252515c08b8056858586428d0c12114c450a4525148a92523050a85109454288525051445148b82144c09342c3811526260a0c25322450a89882a5a0b05c060c6015c140c60a02ac3424288c150a2421513042151060ac142860510a244a143018908ae2e219c74388628e218a0c710c5060a281860ac019c5c430c14530181508560308b0a260309288a0c182860a48292424910a421829244c03054218291450c148b80542898126814490a2248983024d030c251242890a250894304851020d04160a90a1286903240ac885284a1b048892216160902b424a50a1286182a2b809700ad01591122488531716,0x2492a4],262144),(36,[0xe01854402880001c41401880a1100a62c2600229808c2034046110084248400e20824800a24a0300ad015616131801584402e8080ae2028020828c04108a0a028401804605454604051003402d800221420282881580820054604a00b2016008855121],0),(37,[0x2a20002803110c2018442892b088008a0200841055121],0),(38,[0x2a20140029880104a0a218514158440288415121],34),(165,[0x5455858440461454510924a101700ad01561c0c22020845100b422b0b010487030a884058082124404531],40)]:=⟨on,by decide+kernel⟩
lemma k16:KOk Bo Go Po [1,4,5] [(32,[0x595270567b49cc09e6730275b94622dc3184b68ca07265038b281c38825ac650353281a5940d1ca06665032b2819384a023612808b84a021e209671940b4ca0596502c728159940aaca054e12804d84a012e1280479409cca04d650267094016c250057094013c45003b11400dc45002f],118),(33,[0x78073845aa516e25322d468d6c3452c8b3500a8f5116708a8b313900aa6d382a3d26c21c4d8659c12cd6704a754db0473b608d665439b0685350d06691e8313d0617a0c1cca66198cca3d0527a0a2f414390cc63d04a7a092f4123e8233d0457a089c35001b0d4005c35000f],0),(36,[0x70801854265208841aa134814098245020214a04820d8014a071241002284204c205c01101416082400200142a1086082600140020006300412194a04620161880490c1084c3000031a018c22149225],0),(37,[0x384c221249044a000d409045205],36)]:=⟨oo,by decide+kernel⟩
def KT:=C Bo 2 [1,4,5] 2
def S4:=(O 1 4 [0,21] (O 2 4 [0,21] (O 4 4 [0,21] (N 9 (O 10 5 [0,6,15] (O 12 5 [0,6,15] (N 18 (J 0) (N 17 (N 42 (J 1) (J 2)) (J 3))))) (J 4)))))
abbrev t4:=LC KT Go Po S4 0 4
lemma c4:t4 0 5:=Tc oo [[0x4505050280303300558418c2620cc0a0710630d428185613280a269940507840c0c820c0a0ae00ac40a300a820ae006e00606820c0a60328b0503184720d31180c19800cc1040d80540d8060c191042dc030605850168260500c4c4a601c0cc006061a0698062a068a065806600a06c8a0508b701506a601980c20c550ca060300a83182c0318642040141e101940c3001a81815340a168920507883006a04490283c203502870035030034218702a018c01a810200a0f08e00c6180600d40a00c0d4108c070a00c600d049120507840630c006500aa00660d0285a848141e21a242e40249b9009168569c114da70447,0xc03180c1201921a300585b01515300c160c02b20282b001818701a3019301aa301a01980c1218120c030181b00e2405a2dc00ec2b0418720c954c982c41b0019802a71800cd19030a450385230121801982401b0240c0c28818c38018c2503240e122c180c21548a088508b45a14610a580606066038831874140c2623938d228186205a0ca061a80a0a300a06308806a8062a0638928b6627188a2060650500c6858a8063088949c45b106131a8860660500ca8980c0a583868c85088b08b41ac20d310ce054580ce0060a309503301c53280a27042d061cb00306184186a2da858308503284c41940e26158c0283c,0x6588e58032a41818c1c2c12a8d548338563a14aaa41963809554833851a0cd1c2a354a60d1c4d03858d062a970870e0c032524b42c1c28d5498387011a8dc070f005472600ca932c40361430c2620c6111298854994c3006a1815c0b00683600344381868522c4b071a0601414c1a00c140dc00cc1840c0cc1440c61300c0c6118ba648838163021ac91008e0028c0e2624b83403018198018198830c24a6383412018c019802833238058281831231039a160e06818302922c1603ac02ac018e0312250c0181828283019201ac2a018198180301b80c181202b20c2601aa2198152c0c250c029602829801932a0e],[0x9a8905038d0321a4848060652544c1c30580b065043135245150d4c061c54211a5c2c0a08414552aa81642940e2194014c51a90380c0a60b01a0ca098380a420630b86418380c2c140b00c0ca00d400c0ca0600c0d20c190a00c0d400c0cc1200d488530d06938c80b06301a4318028aac014840c95041c84601d042c690485402c842c846904543834c0610c682d0485482c1cc05940c060181818c018c104349994600ca006066030c806603098066030584206a0060690603842301a060ca8300c0c0606a406388a300c0c0606a4062c06384a0606508242380c5006a0069006820c600a348b4c1626015200d68c0,0xc0cc09460c0b00ca0d1401c602c60a02d286930c01c70601cc869407084c0601818c0a014141485c0141540c018700c0cc060b00c0d400d40c0941415400cd12060601414854121400c0d40702c6941200c0c1470b0c0600cc0580d4060c01860a0c1500d2140d1881c18681940541834187019492019400c60b061300d20d0180d500d4114180c940c0cc0854015841415600d300cd00d840c0ca00c141419400ca1500c0d400c140c15215130c01cb034c00c70181815c16106309016c8050d03060550034c450354214303050330030518211848215803487003280348030550304190a9320d218e126861a4aaa06,0xb2c1c345854450b250b492c341c5821181a1c305806213489010e13c6047002c701c8419c01818c01885486818a07018c14819608525c01414841814c0153014c0d01950154419481414c1601414c1241815c00cc06084600c6018701815a02c8414600d500cd00c70c06019281c68a02c681da0c07071a068842ca0141484c00c0c60c0180],[0x58184d16c81a7014325929a4721869c01c2c300c509a6083342c20833005a598230860e4818720638a30833061421884c3018091872068128518819030a20c8185086212861c81a04b14620648c2883246142188438718520638c28832461421887018261828c2c1c50a8430313283044d1cc0260c349c18060b642854298184830410b18060b4586a2d824286501a721438950865849433422d821c8d70030310a803141085831420833205a941c38342d04686019907181214685297432582d0a154b8018701815c1a0156015898415241818c0154018194015803418341980701520c435602a8d50b20e02a09420d,0x5ba116e00e1345a1d844d16d01c58501a4b07309324d169a640c2405b401850c384310a0641821d4118389858],[0x584289a4d50e030c8055843039403b4188c16118c320c0714140c0282940e140c032924d348558428294341403320c30c2d20a068706920c069306914a10c2cc0b060d060a02d201818c09520a0c014146191452aa8050618428c2a255e00a5030c8060618524282a402a4141a28a14c120a0141870d0b161060e346034163460300e9830c2301c0ea23462c294a898500e34501654340e623094a81c98c00ec0508660503068c0605038300ec00e90604a903050c870703050c030600a0a60160ac00a900a500a0a50300c50343030c0300a300c580a0a300ad00a0a90502a86051870028c1a0c140e028c1601a82c9,0x241426934f0071a58aa92c860b532181c1920a9ab0c08c822d0e16d845b4530ca560e38342c240d22d348631708b07301322d0c4c9a6430031534160965c261b0b14b3c07190b0e0505820d7085294192bc00d608d52e1060505037003580351034a060618050348156194271a00c60180d61a160140d840d45c00c181520ba648835922021ca91008e00182a19520c14b1a060a9419c2601814140c70a1a006060c38580a60e0134aa387126ca18780389b18c01c6938c81a18285458188d1432262a0e1a162c2c15126c828],[0x3023509054a0ce10606309050955426190b0b842b2532c807181549b154a994aa35b0c96c20c6586268348186c21552a97006a0ca0609546a842b416096438e2550e2698546289a6538c81c640309b20610aa886051c7809a659006500e3830300c0a0a06a29954028c30c35a130d07190b15035a00ca019141815610e3060900eb0905030c850300c0c30900a0a300a900a905006a49968481919482807230e684c321c643418281862280e180d281a68182c1349b20a468a930c8d0611a0e5038e0304830180d18282c0660482818050548482805480605286068060e1a0660051805600d05051805062c035058a2d,0x1c221c0d0873030682a130835c269c2d0e0311a7014aa5c4b1581c1a78380d32021906062906034d0303048314830501a700d358a041d207047012068c0a5a0c49a43942a1d0861c6c26190b0b01a30495838241828ac0a1510e30909060a4c81a601a1a48301a1c4c2c186434504c1824280315214a50cb034856005502c641420d32c95c20c65b0b454a4d80649020d50]]
theorem Z2Q:FBO KT 0 4:=Tz oo c4
def KU:=C Bo 3 [1,4,5] 9
def S5:=(N 1 (J 0) (J 1))
abbrev t5:=LC KU Go Po S5 0 6
lemma c5:t5 0 2:=Tc oo [[0x4910289262093202151248c18610933048503161242818a4a84c11230209128a0b05c22030850c2818a0608608415044244620a22816218509090310541110889440c284818a010821884189098188850a4440411230a1c8248608146a2491810a0180a10820c18b00c18a40c1894a0189218a08c2818863024482818800c801088100c4828881890109048288818841090809840a84404200424102813840860803400648142260041013288802091408c202c701432021010881409c204a101a28118c88048a02c7411320a11884108090281840a04314391010080994080588c084048247108229b98104ee6040b,0x6120a134935534160d8682c916e841b800d0180a9a00c3486600b552690c901ca02349a2d64aa4d2190081418121000d06e04640600652501020203021b200d00192950e85015218b1c4904425162945c2910c8444e422743109251e042860c224a0624142a1e050e20c220c2842482454291d044a8720c2a],[0x8629271b0c8506001b4134c0060c4a4d20c294180a8cc435024154a342a95c00c0a90085228d48e145060a1224053005320531302c052a0530250c300a0628050c08220524302194229c0d08a08100c453104131148c6002a31b006228018948a0a10032444140c4845228310ac44c6190288400c88900c50d02122928a620634829a8066018b083200c4a418188061208220e0a243105031a214900c4e2510480290a882218945008580c24480402914d40a561008062292a2038984a2020062298880c006a080488048e0068028806880208820c81083486a21862800c0d00c14028906a13019a2414810c22149225,0x709954b45a0a84c2c1169368ac152e00b49a6992a0482212ad054261069a58a4d649345341a4b0553802942c12350b89229349b4160863258b2141608345228c91854aa4315229c016c8480a6932942a860a410ba1800d06a09082c0468a28418410b900cb1c49a45b0419412293430d3007180a08a44200520]]
theorem Z2R:FBO KU 0 6:=Tz oo c5
def X5:=C Bo 3 [1,4,5] 5
def S6:=(N 9 (N 18 (N 40 (J 0) (J 1)) (J 2)) (J 3))
abbrev t6:=LC X5 Go Po S6 0 33
lemma c6:t6 0 4:=Tc oo [[0x50644240c04145804140c52340241011c04510162020160020170020448041458540248104c342c1c062414020c541044032850102d11c080e1128042884c418145439915130d0b11090b1404070810280430180838a00430066204440a2020460a0a208c2c621420c8049804208804205820602a0460300c1030a820144c20141c0204204830207100205ac50101c20098010c0806008206189a00840c0600850a01050a0a0101c20e2008a85400521188c5984812040b02420a808a2090560c21845a88068a126500e10542808169920407080208803884405048441448a0521004120d0241041102008a45a01884,0x1814400890403030d009a009840c09242029182860814040b347020384241e50102cc1c080e1119158525a070290a38a02099840101c13158525a050048450103148084044301051800490503011c00840c54854d071c051900484503010918808c088083188b1a040b407020384026402150234021c0214410120600c2038101c21a0e050a00b22881810c010831289a380a0e260130180108010c311a010a012880b8010e22020600821002310223100e023810208a0806023001083201082601080c2221818107322616221203061a1c40081698e040708382890308020382102c1c],[0x258e04070438902059838101c2041a01100e043208260d240826610040704c5644c1402046803021461020c1449084c0808a20e20080e11100c5004b148081030705180203070e1a181500820501031c081803010516008105030b021115131880811800890b04111900551284078e04070458d0205a038101c2012a011a010e0a810a2081221206020a2881051c028181120806012a0818380816a14040708042058046802403802082a4030288008208a2a08481858800480684080380410c80420980482c080280410203088101870a8861881600c2848101c216082200900a00aa01b2021a02130088120430885,0xa40209a4e0816050ae029562c508548504384d20080e10d17084601014583844602452240e1c81082384812204d1c29638101c1020112270d1d0a050101c23030a7009250408d082086201880c24b8343022062084061310a8a421623180080a8c6c0627160158898c34424140c044a5],[0x20080e0811203011a0181128140c301180a90206548204214211a0429041810a150a1700610aa1c802c0a09058e264030d304c90c549a68245b0d06418400826a18040704984b2c9020c5870041348500407048e0b4089a041069802a9c42ac341908234c0034082ac0d10160102c082200209809600810224008432030102822080842a0081200e00a024070220208e022401a934908a29c462c35138c1600c045049a301120710a0618088014c801030a50418b27126863880102d830080e104d8c348e015468231312934c81346020500818205062824506081438850c4001480c050a5468209304d14c54350241,0x9a4549c104d06040704a14520d20a950ac4e280826a302038250a10318930936c229068a6824586916832922c8506c2714041330802038240a4019028081681404070802c802a802380204180298a4b045a0d60833074300529942e17060681c50104cc20080e0916c81a42a401b8141202918c0a0906100209a040101c12892040704080c380218a8a4a8428528a4ac283829010524023401052082309a30c1411808d081892b058e00408a004088208c23880203824c1c40101c2219],[0x49c104d060407049951b4160a900826a402058170a8d16c81a56400826b20040b028d42b000d0ac35422dc0a09050e0209a460101c130280407049345ac954c0042060342a4c2c4a431002b02824022001a15000c101989400664c29804c0c88a86a948221]]
theorem XR:FBO X5 0 33:=Tz oo c6
abbrev Bp:=B7
abbrev Gp:=G7
abbrev Pp:=P7
def Bt:Z4w:=⟨7,2,75,[11,11,11,8,8,8,8],[15,23,39,71],pS8⟩
def Gt:=[15,23,39,71,31,47,79,55,87,103,63,95,111,119,127]
def Pt:=mP Bt
def Bu:Z4w:=⟨6,2,66,[10,10,10,8,8,8],[7,15,23,39],pS9⟩
def Gu:=[7,15,23,39,31,47,55,63]
def Pu:=mP Bu
def Bv:Z4w:=⟨7,1,34,[5,5,5,5,3,3,3],[7,15,23,104],pX 9 s3 [0xba3,0xd63]⟩
def Gv:=[7,15,23,104,111,31,127]
def Pv:=mP Bv
def Bw:Z4w:=⟨6,2,62,[8,8,8,14,6,6],[7,15,56],[0x2c688,0x2c681,0x2c642,0x2c650,0x2c611,0x2c60a,0x2560a,0x25611,0x25650,0x25642,0x25681,0x25688]⟩
def Gw:=[7,15,56,63]
def Pw:=mP Bw
abbrev Bx:=B9
abbrev Gx:=G9
abbrev Px:=P9
lemma b3:cB [(Bt,Gt),(Bu,Gu),(Bv,Gv),(Bw,Gw)]=tt:=by decide+kernel
abbrev op:=o7
lemma ot:Ob Bt Gt:=gB b3 0
lemma ou:Ob Bu Gu:=gB b3 1
lemma ov:Ob Bv Gv:=gB b3 2
lemma ow:Ob Bw Gw:=gB b3 3
abbrev ox:=o9
lemma k17:KOk Bp Gp Pp [6,34,35] [(32,[0x83992f1d524e6a3d3527331ea3994f49cc978ea50678d2833a762e283993b4d41cca7a0e64ed07325e3aa3993b51cc978ee2c8a49dc762d2d9a50653d493a7694192f4a0c8fb8a90647f22d0647ce292778d493b8eb521b35a90b9e8e44a0ce5a50663e6250663f12d4866d48331f516a3b56a4999b524cc7e85a8ee5b14771d6a3b56c5a19b5a4cc7d862d0d9ad476ad6a3b36b524d47f05250b9a5075ad07329e941d3b41cc97a0e647d656a41ecb5a0ecda8e663ea5493bc6b521d35a90e3ad486cd6a434ec5a5974a0cb9a5065ad2832ce94195b4a0ca7a5064ed28325e94191f5535],40),(33,[0x3ae2b2aa6a1b46c68e0aa1955543606595a5a50d3729c39b94d1cdca64e2c42c6a262caca3347069659ad2c9cd6954e4a423663569d93ab4ea9d5a74ce8c32361a9465d6746c369ca46f2d4a1f2030c8b50e1c9c964e868c42a746213361b1434e5b2706256351b1910625a38312c5b94758e0c4aa6932729a3d394c9c18862e4e52c7a729538310a5e0a31099d18846ead4a1e53a2e31125a833169382ad434756a193bbd4c3d5a858ead42a777a9479acc99d1874ae8c3a3767250f2515],0),(66,[0x1418886143899c58c21a4d161c2898b248133c608cc14c113c78e404f1be80e480e4302e510308782640b20604d40431a8b1a4e544488612245112e60d20604d464596c668e3107cd050e300f08960aa13091843c9c4491813509248112c608cc149109268d1448a963046621142962c8963026a2874f1c802e0754a640c03c294b645081843515ce61230479bac1230266095248318da40c1843497c090e3107dd470e300f0b952f94308690966e9e50c09c8a1f3c7200b81d52710300f0a92d78a1c620f9a0d1c601e16109a38c41f95a038c03c2a4904b542b9230879387123026a278d02c608cc4a700c45a16115,0x990cae219454434871886362632124a4a4851292144368c48851468d8e1a14288860a1830a2424a88932224318128670954a30c24b18911218c0c2670c03c2e152730b2a14300f0a12418a0a642292860dc0c5214f019c0606e0a2562a94a670309264a315332a4a39e14aa9a50c38160af2c690308691c60e24608ca6138b20604d418c0992aa69780c444a906222963623120ce05362a0c620c8ce052a22189488a0658c2190a24244a0628884a3115244510942485121244460a64142848a14241830c5128b2a2e3081630465090cc18064890a0660c04890ca9538b18135120c24c4311212830921283051a2c386,0x5110c1ac5c7455431ae886c01b02a9ad2863565912b4b218605590c2aa18332d0a898840443c2c6438c86],262144),(35,[0x3388005510531610505c002881b48600c164416061338600e020908894a292a294c85131004a12c4642259001251544250b0a88288a210338841941843028812824c851001844470081445013804b1a035048124025109091584202088a1810c08a380612c0dac68c018288621033ac2658c0182297584cf1803085310404b10d623211484901a4022523eb1e3006082028c81b48c180304906149e2653180308228617173c600c222a48431a647ce1803051810a606d638600c440412115],0),(36,[0x63111000ac200204a1412115],0),(37,[0x3188a888005],0),(38,[0xa98828880],32)]:=⟨op,by decide+kernel⟩
lemma k18:KOk Bt Gt Pt [1,4,5,6,7,34] [(32,[0xb4b97c1cae5b4d97c1d262928ec6a5218d94862e029843ca429b290a5c0530479484b65212b80a604f16ba752e9b4f86a445308da6792e9f0b4f1725d3e1698c2a0e34e53a059d2835a3a927b27398958e6214da97c34a541c5aca740b3a506b474a0d64e7298d95070eb29d01ce941ab1d2835539ca536941a9ccd2f151ce4cab40b9950b1672ad01e6542c39ce2831a3a0c64e339446d062c7418a9c47284da0c4d789314e1cc5353314d2cc5333314cacc5317314c3cc52d3314b2cc52b3314aacc5297314a3ca425b098a0ae131413ca423b018a06e03140bcca209170c4022d1840456308089c631040461f],240),(33,[0xac09e4b180dc86b017d8c4a1b0a83552690ee0a2ca58ac5b0e0549378380e351c838a4cc2c34645168b0a60e2a1a16322c2c968d46c2c52c0e25653c049d235a8b96070ab29e014e912d25cb0383594f006748568ae9ec0768de06f141a8cc53616295d71272ddc21e575c29cb7704795d70672ddc09e46d80deee2d19d9a4a2b259a03f879a85c1b89d0a34b458a39574127c3d360e5a2c31caba053e1e9a872d160ae5a2c13c80521d9574037ab0d46655d00beac3515e60aa17cc1541e4540e2a3724989c92616814526e49293924a2d018a2dc924a724925d16436253285833185433085232184c32084a3108463,0x783943ac2e116a67122d46f01a7128dd0c37828a4d92c2a238d06238b0b0e034d11c641c586254b15e0989870e038cc703156189a3824ab130d07130d1c1456294689470e0a8ac611c4c34645264b128990e0e18988e29290e30b41c2630b4341c1630b41c2a2924b2309a18b0a930a52918b24b07191295149313168e0b0aa4cb45529964a951ad85c3617092c611721ac21e4b1825c86b04792c605721],0),(36,[0xe130a84ca41108003430114269028101304088a00048506e0000040000a6001b2940904610b00a1208104106000a82c104802440a040800114110a1080018c40160020124211294081020c40222c200004121a204820018d008408c2318018c22149225],0),(37,[0x1c26550984822120a0492250010b841a450804409045205],75)]:=⟨ot,by decide+kernel⟩
def Z05:=C Bt 2 [1,4,5,6,7,34] 2
def S7:=(N 9 (N 18 (N 33 (N 72 (I 20 (J 0) (I 52 (J 1) (I 28 (J 2) (J 3)))) (I 66 (J 4) (I 80 (J 5) (I 65 (J 6) (J 7))))) (N 40 (I 80 (J 8) (J 9)) (J 10))) (N 17 (N 33 (J 11) (N 35 (J 12) (J 13))) (N 50 (J 14) (J 15)))) (J 16))
abbrev t7:=LC Z05 Gt Pt S7 0 11
lemma c7_0:t7 0 3:=Tc ot [[0x683500a41aa030a9068a580501a831229e01806a006c43818280370180c304245a0d0660148303180c035a2534402381c44270018c2082a101b801b201ac104300d11aaf2e303c83b33c5450568350063018c006067aacc8d0ac866104a00c901518a014a403700c31089],[0x606500644300606601406300614820630c4060630a806063014e06006ee664f1188cc0191380602aa088600c60904431080dacd02650d20ea00d080c88600c60180cc0140c90280c280d1989b201188cc06300c210c1101819101a11401910e0f950e206dcd0c083425c4821ae2e2408de9a18016d0b89007080606600c06481430065044140a06144418a006508422140606c04414065044a01406c0068418443088],[0x606a006880618840658065414e006827014840c0688c0061414a006a0880a18845006a022c0a01806c822884406441414c00606c0a02284481806141448a0061448820606a0c806c006a00a060a06184884a04406848860]]
lemma c7_1:t7 3 4:=Tc ot [[0x1102c61b430303846835ea468832160ae1ae201c2311a8510c3185838198018a098198094880d80540d81140c19803488a131400d81e5aca22b03852d3a2c40dfa32210684c870435e643811aa342002e1b440143303841141a8140c11089c18060186141102b00186182a030628028881860c030618160306018c028881862801828618320194060882a801819d26383c2341e0300303600c182442030a03280324032818033803510328241103420a11031860031118626003420318031122030a28032b4a74884703c00648c40644a0220684301406063044e022140a440606c01814440618a006c0181448846088,0x8881b00501b1051c143005180185110185300c06018c0538018c019101860198052812018601852801a8143101a811018c12018638281202818618088181888520c0d0d7171e1188cc01980638150c0340ce106141c06c014142c54828ac15130a1241e2b044142311bc544c28460b14c6451660030e30250d4c1841980aa0c0d8140c0c06015066006849c9095a1603e0b23c202303c17046160e7321c488c4628a00ca018296274689801230e02b1a242311a81846160e06220a41a1391e20f8482b84ccf8808c0e0ca915e1212882415c56c884846070680c46893a1228db9d1a242321b0456cc0d090d20ed50911,0x818a09818c094190418c109c8c10802431c266804046072214708c2c1c0cc04c0c4a06063006601ac291776328943451e0b9e408c160c29fe454aa8584730e6a3c91181c1a02b4a24b0486380c4b0908c0e44eda8d10882c23ba424c38460b86d0c8708c0e0c88a0d10ec2c51c4526842f0b08ee940c0e1190e1ae261c231198300a41262516030d460e06220a2803304c060a0341221503030a062245033cb8e206d109108389b2c10e45c7023d5c3002ec64900708060660445806220c44440614600a060660140644c8a006c0502250d1f6511188cc3014280c3801a80c1101a81c0511018528180601819401b001,0xd1181c8852082828c033102ad792284607220c0a30220ab5e48a1181e08302b80181818c050281828c2087260283110185019101a08a81819101b80501852092818a8187018681a301a28501940301818c0281818c26021805b2916ca37572468a382060a30830e41baae57ca1e28e0b47d32c4623301a1a06eec9a02468a382602c22300a061c4c148330184c050a031538b0e206e2c3841be4c5c10e258702370808805cea8c00e100c29180c88142819800d80280c440d8061c08828c1900c0d80880c44e00c0d80600c0d8028c0b0a1946ea048b14705802d28a98928a904c0c0a01845801d8838398904c0a0182,0xc300c14140a0a14e00c0cb5e48d1181c8832d7923456070a0a0ad2564]]
lemma c7_2:t7 4 7:=Tc ot [[0x7361708303280605300306300541450326184182a80882a8140881ac068882a8072871334460b4406a0060a224a2a1a0a828c8a2c1c6006446050a1c4cd1582c303130520c29b0852818620c20ca02914d00a6218142c25029288322301845a502950a83294411845251400cc05161584422063044a02230504450280a0630068806286098834122063070036803143050035803064150280350302844033028641c4188a08c2c34019c019a0c3808a611044514061054110c028600c5160146140884506600682edd5cf1588cc01b801a8aa08ac0c0a281420b11044522d848b409031],[0x148a60912520c0d05048888182929240c0c2904193b699a2321b022261841818c01a086a0c29a87962c40e458b0837962c10f358b0239d32002e2509007089495031856053298a1c830e74a173c56436030850322033003284c60911801940e229064460b6164f1590cc229502860309854028a1801940531060500c884511900ce00c0de3eb9e231198142803036d534788c86605110c00c0c600d106104900d040d10d031],[0x32c4034c74033816343189c344607060a8830986a0c2540c600da0b18c4e1a23039168035822062c3030186313868ac0e144461100c6190445414a1502946832803300318220328440a641c4192120505112c019c019a1438018522180185120291359a044460722060660d006e048884406c430188b4185bac0b9e2b21b018418192221806214c110449015c015902928]]
lemma c7_3:t7 7 8:=Tc ot [[0x3051c662292806063006604428c8188b4a05311440ca00c4414880d300c7088a0180ca0d060c0a0300c600cc0b00c30880cc00c30a0500c0ca00c30600c0d2b29962341a8030c3003512403183014640c2803300324540c18282205140530444a4aa15a0b02906603891221822110a24300a680c45a8814c0290a92d168140c488520ca06188502218301428281860988a41940c244c0a031a886060c060c44060ce0061a0686060cc4062a8a0c600a44a80650980660580650381406506822445060180630306006e0066018063848140a44064860065018c806b02818052822463125044500ca02889c01430c11161,0xb127cd501838b08fc4658c2311a8667944462c15f731c388c46a185502438b08e896bab1223219803140a4611454030033018680330780c428720c292850388303182803300c6901819401911c0186140c019a0191140a019201860c0a1801818c3c262310a50148a4885250a0710a180a50604830c40a452a00c500ca07160308a7c08910194120198062290618e854060622112411240a0a180505183406181158ea6588c0e1414609014d00c0c2844600cc030440c28c030540c0ca0440cc0a061100c0c6028a00c60300cb150a00cc02891900ca110700c0c6044300d90a00cc028300c29a00c60a1105125d0928,0xb5b1c24f1611c1852a55128462350060af64588a058479d53471184fcb511c46070a4806282868c248121c582b28da17491188d40323112001a28c0295018182888185120291031a30aa04871211f048c1c460b440c06060aa164072c48a3ba458711a0f440b1c460b440cfa9308444817d513081182c33ac5a20d1211c1b685624462314a4180b0505065729a4742449856d09e488c46a02805ba458811a0d230819204643228a38a9c55834498648eac4682c49cee22388c279aa68e2305860a6b49e53c3415cee22408c2619cb271520b08f7bec12232198052222065699a4f42445f529a488c4628a0a9240c8e60,0x52c03072222060e22060d03032c030a431802a28c22d6014e803032806340322060a0530681c4522950500644d6c6c9305847064cf338884c4847f2d4081181c196230285323099a2321b0187c22b40a0181920192088185030288910182819402a3229c01910a2260b083b9e4410d85070236962404ea68d00b7941c01e0028a018192028301a57d42341624c2]]
lemma c7_4:t7 8 9:=Tc ot [[0xd58a29c0221a14c2c823641820c0d80390606604ac82641818c01b016229c808063006c006069060c80a8a42a7028298018180c14d132e00530601143183001a3106063006186206388a06300690280660180614c02218830541a40531091]]
lemma c7_5:t7 9 10:=Tc ot [[0x860b061908d60300a4685300530604c2c03050560030e0a033046030a030a602603300360540a056003343cb0e20712c3841e91260878c4f0a3b11e0f1e01782a3003842a5c2c06163aca22b118c03110a0330030a6d3c6888c4660900c0d8045acd11e2b118c0503606b344788c462829500d80d018181980141490140c70a918da78cf1588c52140d06ff0b0f1188cc05120a24060501920185300185301801b1301a018605182401850601b69db4446239014c03014c060a21860063094060660c006903814069006143038069022e0063006480a140630c0c414066090069428180614060c06066028142248b088,0xa0a0c0648063018064828b01428060a06301806a20a0a300c1418e00660c20618c42818940606602206223094480660280c48b0a8060c0c060a6006380606b9f4cd1188cc0198060182863801818c0198382c12018c18320185120282819828b4382c0a0198018c0a260198018602922a218c06850508850282b2028702a60c160288a18523088286ac0298019e5ca1036d41c20ef7910437d41c08ec6ce00bc162401c2051305180c0605018c2a0288818e0c028882818e030185180c089201850192018881829a0529018441814300d44518044c4a9432a9a2311981811600d1807116050caa688c4628285429302,0x18a308508851801850c018a2601818c02850c0a01980601853823018a0605712017085922020df54b0435511c08e058c00b9522001e00186181a028e053081a4818602980530a48a062881bc2001a9052601853401863803050285028896018e0186060a018331018c051802830e380181850a0528b2051a08b802980196260e018a0c060183250181888302828e0198018185028a1882ac6d424e1614c630856244623140c8a3030c80630920630c214309814308c1430d0060630a422f00660a27151c20f07d10438151c08de5c9013b9d3c02f15c9007800622c41828942822e04814c894c4c2981ad00668583822,0x1896249a0e053403981885265d334462330181418a4181830d00a6058382218920ad0060a600618a2143838220a0618e01860a9b44b1188c605029801a928a4b4380a0502818c061a0]]
lemma c7_6:t7 10 11:=Tc ot [[0x40a0a600a033474230c50658830c2a4611a2c70288db038061870ac54aa90670940a0318600c03583470a0cc922588303182943030a252486152a518c414221864545230a89868a97c11a308d30d04691234c308e1630aa26252928a4b418a1844302989845149295131240da1448db070a3450c089a20c30e10662e02351b808d180658e031700a061c3c015300c0c3018830311033803380c3805140352640a462298806142230c2830c0a11184c45018c0886150522019c252290c0ac411440c6c02a95883283140c4c01888c0538015300628c014aa623c01a205018a01b008819881850e019c01b005220c34291,0x14a3170a94191a60e050440d60b106062206702818b006a84a942346060181a901a481a601862c05230186252001a186321529554a35c23106143058e060033854a308d46e40326450c1628dc0709]]
lemma c8_0:t7 11 12:=Tc ot [[0x18294181412029053bcc1a2303850628060628502c0a0668062850050d0d0a0a061c056028060d3406602c1c05481654050b07031c2945434d0b07015053bcc1a230383030330030a2828500330480a6830032863444888c0f041415400c29803161066090c1300c0348300a1846053405a0d2106901860901450a80650c03006066090065490380690a0180618069018c014c80a140ab6478d1181c181b401a40518018606282405140181a81a018601a41506060c030282b7ba83c4607061814c0983483031c54030335b263046070a540adeea0e1181c19a242150415200c1580d028280cc00d40a0602980311549,0xe2a3811cea8e016101855052030a9900aa0c4ca6688c0e0d349a6a85b3046078226d8460aa71a28c0a13642c3542d982303851c4e30455b08c516c215542d982303831c45018d330c868a8197cd0182303830306600a032c0325030d0a4c030a3406030a1c023ac162074283841ae90a087ba83811eb64c20ac0e100c540c4dc0061418141490cea9101181c2a8271148c5072a6330460706c54364a19290ca0348b5603140e2a02d34e02806062a25150d1c2c3448438e280e03033406980324069916240e033003241a05031c22d64540c509a47031822828d0a0702894182854182834691458089de60d1181e0ac2,0x43282c92c8b430328191a2b89c2c46078226a85af306902c51d91ba388c0f05804d54500c1a68583834c849a71648c70065143062c255388c48134e2315c4e222303c13006065b23c588c0f04354c6c2048b1878d11102303c10660151c2c3413540628229a2861a4ab20284d34b00a4ef30688c0f044d60b08c28063006481c49a1869983491e4cd1c48c3b647871181e0b0073005051403031305031903128306830e030a8526141a05160203181406283292a851c5a190638260ab285592140c0a18b09c050c5168a147118902a851c4620a0833005300c032403160326051a03240e131d1e2076aa3841b898a087,0x92c15845a2d92ac433422d9de60f1181e08d218610c0c2cc6d28488c0f0439a1f287644863606942c8a45983a6050f205863a1f6471181e0a30b07142a10c0c4ca082]]
lemma c8_1:t7 12 13:=Tc ot [[0x8140603032c5d2304623500cb1748c1188c628061805030328181402830314142c8d22c46070a60501850140c0cca960c1181c283140628019801a80605293214018601862801851a0285028181b8028501a8128181a8018186180d028c051624050d032401818e322a26019a01a816020181a401a814060192962298241402b092a95d00606180c189092900a8a508a4805503445342c02a802819824162a90658b0453221850d25050328032401818a818681940e020532052a01852601851a018198030516019401a824051801a90605329900606864a06383406680c588a060690060690600606900614a0500ac0,0x140c680c588a600c98500a508da3891181c2aa0d26051a0e0d261602bc018282850281962c0282850281a88282850281a481818501ac3201861a3850438ce1408da38500780060614180ae0143406300c06180c0ad006063068065830601806c8c406060a5006501806580618d006c8a40a0a0606186006a830581468060a18e006c8940c160c600c50180c600c18140c60500a0c0c6050b2348b1181c2851406018194053202860185160285028181b41281940186051a28031828058d28058314031]]
lemma c8_2:t7 13 14:=Tc ot [[0x8a1708a3046050524140e05030506192282941202940c0287028c060301cc05828c06018a90c300ca014c00ca09068b01806480618600a06605006542c452e10c30648618302a72312b15485294283062c1c2a5c84c8c700538463414a14e1c4528c6105060c70056805580562050a54050c52050c61050c5126552b118a060861c064ceae588c0e1418c0314415a01431c018143160c0318814183161301414c0183129601431847019c01431243428182818c07014183140c96086345621499d5f6901188c62414299180aa018608a3442981621819202819407018b0195018d01920306990d2b9501581c2943800d,0x3ca1d81218e41834039189858184d16c81a5429970d00c30453802870a030296028181829a01831c0183148282c28a0301920602ca0a0281828302968a0340c9014680c18c2165014140c683818c0648a180c4c0a340a490b0a582854180c30060a1c060c700606300c5206303280e08701c2811b078c00f00282870c01831a02960c0603019282cc0c0293070a030281818b0d1402c60a060282d2868353028c02870a0603028ca63881ccb96086ba22811c088a00e102860181860b0c0d120294060187148b0a030193018d019518429402928c8c148601930b0701950a0603018d180a94ca6700c0c0505a2940281,0xb45b601d844d16d058501a5e3091056435c72001c4281a0608770160e612649a2d34c8285323120a14ce86858134624062818230c1c214a946240d50708350a07430a4c2821ed85023930a00e09148b46052c1168c180a453202d14d0284313]]
lemma c8_3:t7 14 15:=Tc ot [[0x60301a341c309830c262601ad0a898140ea2346294301aad94cd1188e40509872a2614040b4c5023504ce1840e32510834ce1810e325100b02268b2a1a07314a186a03aa289885038aa2a63005300526142185240c141a053018140e0530241803a60e1285140c164471035911c10e754b0239532401c20524050c0514321c059c0c0985051405050c180c0530060c0c0505060c1405050c300505300618029405180606050c218530860c0530050c180296028d3812014301520a015801415ab69162b11c82818050528600a0605051805686406064805280605186a3802860d014c0a07014c0a18030146180b00d41,0xc0526051605118507050c320505183802842018e1038063820e018e0438063802c0852650b0238d12001c20502940e05140c3805028605140c03292a06920c06870c120a035a02829f3b440e020e083f1980860428a13028c0b028a114292028a028c030a03101c3011c070c00e0828a120d028a11203811c278c00e102828a0292029a01818192028c09428192018a0c01430a029914532851a49a14c151140c0a18b085050c050c28054c0546050c682848060a2854056418618e21418a03124611450a885187809a691838c8060506180c5242a4140294061a3228a14c120a0141870a03014d014b0159161066054,0xaa30a071102698780505a30683028ccc8031a05d46023209c74d30118218630d3b71c08e00e3d4c040f466841e8cd043d19a0160461e3ce047b71801c209a5526b007301a4ca30287190141430901450a887071a280d280a4c1c540a280c0a340a2c46645849a4d6014a8b048703028584289a2814a924b1c06130c805285843052c140534189a0]]
lemma c8_4:t7 15 16:=Tc ot [[0x816680c510c584c0a2a1c0c481a4b22918903486314730932c5208e167005a1899348b48167003152990c4ce02c460534160b154a30e12cc858542612c96462402ac2154554967006282c106a5461c2950c708529429c20ca518e0e0d0b046a9419c385a01814700d440c31c029840c28316014300d2830281814140c0c7120c50638c3287405060601850301b801862c01a28338342c028186308281862885868501860302a40286164880835511c10e44470239522001e00181941402a191a18a906588c055030451520c28e1181814140c140a0a58c80303481c2845052805018183018e129601a8060182983804d,0x14a69e016ee5061188d422914f0685829460d320a930870a652312069628a4b158519571063408a0c482a68b2811905426934f05cce103b99c107733810c085260a9149a453212950964c36170ddc5023bb8a00e09308a284d2182d1c16d845b45a2c8584526114b0875165345a40e107481c10fb03811f607007048d1c706]]
lemma c8_5:t7 16 17:=Tc ot [[0x2cd02d91491a9c4d3202c68c1610e26b0584206a7162d85821b8342c0c1762881aec50239002b80b311a280b380b291a284831291a0b31291a4860281c0b1a291a60291a291a6048541c3018301618300e2830431a30284c280b1c1a3007184807302c0b603046184848302607282848184830641a4818b0a106c02c70686ae3041e02e88e207681810c09434181424128c303024261a058c5c6083c01662583171420d80e174461035d11810c10c1a5071036941c10c22826060c02d206180616061c06860c14018a90a52a970029c3a10c380ae0d00ab00a94920c1ab0056006300660055025592b16885482841a65,0x9c21c9a74380c43869e0c0528d387005a2d52e2742991c1cb038349a78288718b80d32035202d16a60e581c1a45a382d34c83048163131480868a41805ac069c0c0c090c0c090604c2c1c38348b680d25a2c18c82903841cde602380b0303090b090601616169016349060a02cc498500b5823342c2830302409b202c69a0c4870b4d389a40a107481408c09422d928b7005b834269c0a0a1a090a34e14aa5d08245b218960d0284306a711038b030494e3c020551026b03008514d0d040b22cb07161c02da12880d99808e40823534b0400b284848300b701868545c242414141822a682d202d20c1842c7058389930,0x510887436170e060686418242c1a0a84c20d1ab842a552a8552b41608b5c26]]
theorem Z32:FBO Z05 0 11:=Tz ot (Tm (Tm (Tm (Tm (Tm (Tm (Tm c7_0 c7_1) c7_2) c7_3) c7_4) c7_5) c7_6) (Tm (Tm (Tm (Tm (Tm c8_0 c8_1) c8_2) c8_3) c8_4) c8_5))
def Z06:=C Bt 3 [1,4,5,6,7,34] 9
def S8:=(N 9 (N 18 (J 0) (J 1)) (J 2))
abbrev t8:=LC Z06 Gt Pt S8 0 20
lemma c9:t8 0 3:=Tc ot [[0x6228842040480610a989c40862610810984a00843114121202004040a2088149018420201180c0108062610418d40204440224641c41010625408612014944150100c6425041310430c40202600220100404700220045002104c104850240202205048140260504834182002104404040210640845204a08021a88602042006020440068830a0031011300144640a4420461a80430ac084805261080204024030022060188204020c4a80821014120e2042104308854042e05100a102608c4081912006083040c15001830c160ac1048ac10820b06a0098142000900a204c128a62004044034482c1289068120430885,0x100b10082292304208602010414925a00581c031080410840a62010c01080a262290a840c6c1421530148842072704031800214804828181008889490100210032c0224460e340206020c02440210040154014014021c486421011004011400991182110c40a031040480c410c082630c810408022802d004988c10100c020224026801012014010502342028100330680401106408408101020a24a042108024018d20a48020c31004108021d0a804482818040888b0a0020c1004022464015410444a40880801008632009608120108220110080200902a01100e01021a008100900a2424008147104189004011408,0x182a6010118029c0d0a44212385528438441a20990104010600910910448e80224708102123801091e0081048e201460086010103011200a30100a40100ac080080810630008801320100863100810625040100920a06280100a8242a010c00810838342c302824020100a8080200823000b2012600aa218202010088008c0a28221421514840168410892080200b800823001320],[0xb4120a142e861217001a0c05400521a10405808d06508801015048214411a05902004b1c4c1011a4300992a934d04705a2059022686324d3000521418014810140010a541c060841010c524286242c215418006d04520030e35118948348030c0a5040aa315310d409048a10e10808428504287202340c23010e106080a0880801808b092408c402c42850202862080a010a2085c80c0a0818088008820890c89850a142a41423011a0858050a04210214b1c220810104010c0152488e26122c011422400842a2414030844110420c3304504143011612202900a1808a281284410b9004d1380a020802588c5058209,0x1a58ac9a0d2582c126aa70052851446e248a214160863245229a0d258204a142914624282c1068a4519230a9148628453818018c90c9054810101480b60a82405205495094a15],[0x1c2a130aa64182814265608b5834162a970200d325409044341509841aa93482413a1088054834301b418684405041280081149040894a84c205]]
theorem Z33:FBO Z06 0 20:=Tz ot c9
def X6:=C Bt 3 [1,4,5,6,7,34] 5
def S9:=(N 9 (N 18 (N 40 (I 66 (J 0) (J 1)) (J 2)) (J 3)) (J 4))
abbrev t9:=LC X6 Gt Pt S9 0 20
lemma c10:t9 0 5:=Tc ot [[0x21482145236118408b2058015048404888415200428158421182058c5067db3c8f982d42430463b03a001231853a31a1a3305810a50840b294543415008114418020ac084810430c28551408499408438050140d120b0600c36010041101416071063080a0029002b002c81088982881184e3414581412101044148429068b408181412009004518],[0x80a30092818b01868403080281a28193100a908700aa01163200a2009200a6009a04180c020098108a080898812400a50600822200920e28088c010091011880a3010b0290018110a50091230b1001a29286828808808288230b118290828898a754d1fe60b0202428a4a1a0a208c2c14020420c802042098060420308802300420580240608862582a0210309402442a20140c0260023046622014a80220066220140246a82a4c022006622014024602a82a1c60042030481004a02060300806a0046030042018021422022008026202201868083048024402620240180208142802200214624c4602482004083880,0x18623402041001700251021c0302144c0208603026150e02601002041801620134206014205102017002601c440602042334026246030c100446200c047020411c20214168140210140c0460021030640218104c2010181444436002104c34052c064424040c141c580303100510021664154c46022c02260244021024020e030206023402100c18021004021c0204144841024805611046261664342c244c061c0e024814100c06104402100160517058044a04142452020c02610134014302204101201c0220510201620401700201110c6002040c2448040c1401243458012004244a5448020823014a0131410a5,0x210a05100e010a060110240202100c0c0510453403020c6803020c6103020c49080a0c46023cc2056ac0e0841192ae997e3038208300a50c2467ec0e80091914600984092409a0103008400c88eb0919d303a0020446456149681c012124040c520c0a4292040098061f6d53bc607406553c8d990da5902776071008088c04c56152496814012124140c0470021103240c010426341c146001023031010210341c011401706401212c1c060c14241004620302227062022402100c026402150218100402303403021c2030144120600524020c341c0220040220140102645103026],[0xc4434011c0814102c5202040c4c2c341c1460080c34381c2c01600168540a240c0414447022600c041444645804245804142c040c0208440454044c620460700414022c1024021044046420544a100a030c100c0203021004025403023403021c02150214410205240c04644c140244510211110a0244114403015402102402100c02102c02110a10180402083402201c02040c1502180a3814400558021060040405240a0c152c400840340220401c0810641810384c0a4140605814081810111444080c381c682c5443010c7011030e08061608100201882220100a00902a00883201a01a018213008830120430885,0xa52390b1c00818c054942c51a10c50854850c043851ae108c02870b0c068901438315844602451a912870e408411c2508d042048823470a8d0408589402102440821a3a171850cbd82c2071a32013000a700985040892820a04684422988062030c2a492d0c004888ce018821018144c42a2958cf1b67f4c0e103904189c404424054206360102980188862012630c0c1890501031112940850c10451502100211023804080c3420241c02086402104c34b223ecc0e802010e020b0098ac89828040818d004483828c2041868382892109810111444030],[0xa8141104140460215005412100700501044d5005219038118104714cea93d305d74ae5f8c0f00181411200d490608a49c68b45189208b0936300aa271088206c00c0a1808a09343028e230112045a676cbe988dcb7566e5309d33b65f4c174ced97d303c00a49b200d45142cd74b27f8c0e0828544c34d00c15410438d043258d72f6623a676cfe982e58d72f66070808a0c604504700a42082aa209411834cc4a4d30414710626820c04480a0103040a150e0d2c1c050c504d2290be9979311d33b69f4c272c6b9fb305c2fa65e4c0f00052104a80430052808140468043804295106a08a024c1341b4114c54350241,0x241280306050c04602a52a10f30a197b058401257087009520c8d041404088aa842810a41031634260e54060104285428554a17030b4061c28550e40201506048682c7125944f2c78981c40705a184d829034b2b9e4d4c4604041838c9469345aa934d060a83616574cba988dd6d73ee6136574cba981c12452686324d2cae9975311c2fb69e4c270beda79305b2ba65d4c0f0018710aa2d86400822825582a676cbe982e99db2fa607800681052a1a23470b27e8c170beb9b9303843eeaa6e0c473caeabc309c2fae7e4c16fbaa9b8303c0404b1aa5ecc0e104c0500b00468b0a8181411200421219018099068d0b0,0x196098401808700840c0200843200842a00810e00a82406008226292c1348358285d0c014815041016001680161325323010e1e081e58dc581c2062818210143105408502428c602650a11a08508c204850a4958507052026802414361046023608305a186916b2430d320698c82a09006850c6050480a4302822c06022830822480823002822082822401208280c8c58d0180c08100898087008380408300da8a4820332020c05040a0461084604230254010204600362a1aa10818a804b00492068c065808e008a4041408a004081858820a0408c204605098081858e0860a0406180890060c0a1808d058860c044a,0x11a850491460e304096164a14520520c906189054a15a2b1e0c20a18900850a17401285081868ac71261148503630c215206922c3552690c068a683411838ca42062420a6022c20c043011410a1808a28240a4208d229],[0x2d906da54bb9a0d75911ea6238e2753d984c120520956820d0ac35426116837020012810608c0e0a486020806388054aa5924d16861a40b122d520cc4b255269800aa09080068150341a031c4a581801a000a622a1b00140d915130d071490208c038e098600880020890020a08b0020c0a08a026d0050449014048540254265]]
theorem XS:FBO X6 0 20:=Tz ot c10
lemma k19:KOk Bu Gu Pu [1,4,5,6,34] [(32,[0x428b8d00e9a01cb4038e806cd00d5a01a714013628025c50047a0173402d68059c5002d8a005714009e4800ec9001b92002f],78),(33,[0xe1530a09ce14135b2e2aa96b5961b3951c0193803170061d1c98e00a9c014b8028f004ce0095c0127b321063f66420c6ecc8418bd990830f],0),(66,[0x3811bd2a08d06695083a6508642c0616b4c2510a10c84060b0e24c5106931421909ce06131053083694808d04e2cb0c260c300c183212a4d8430b4d1684e0634d0b8a70468202c98e180c1991a0c60a8d3884c2c50e8a9a52cd066094b151ab1a1c50c6a2c0a24a08d06c4554d2c245182a368e193158155055235442a11a697118d22a8308c4514e351a2ca0a8e1ad161c4218d340530e00d0d4a31864b1485457810b09018648a9916318b54605852ab11b0580c18e4c60303680cc244871421a82ab030306198034c0d2951a0c2ac3086a0e2c38149b0e05170b4c094e98123a4d28233a504564b8044f0085e0107,0x1c2858686a597016d2e069c5614d2d5e9186b3c28e2c4483412165a515a1610d69a152c38965a702cb4e4d04da0c230650199352d2572851954e0c700a9906],131072),(355,[0x3832b0a09082b286b4e00542050294161618084d65020709a9819352d352d30a86160a0528ad380c14d061190914c42a0c2838a822e00d29606288c301529802bc03549094c8602831890a284a4a14c461418181894a8854925],0),(227,[0x152cb82122e02919421500da19308c60a05340c54b0d2c880c241894f0295288c288560c0a0c90c0c28a14925],3735552),(36,[0xe0c2420036858780482a282041a8300506c02941000b05001c2202840982831012544422981141851782288c020c60051384805401101100c4442410925],0),(37,[0x3584850494008412905],0),(38,[0x3090a09286802905],66),(165,[0x5a01ac3422284241456006a09086e04510c380268308c050200686805208418c102804a08282082242821080b00404854010c08a14925],112)]:=⟨ou,by decide+kernel⟩
lemma k20:KOk Bv Gv Pv [1,4,5,8,9,34] [(32,[0xca0b66ca0b57a52a06366540c6aca818d3f028e05cb40ca387c5e0c6f05a792a3813cd470275b97838b556206a9ecd703937038b70387216563703537034b70347703337032b703274082091b408209174082090f2164e3702d3702cb702c7702b3702ab702a74082089b408208974082088f502735026b5026715005b15005715004f5323b532375322f],4),(33,[0x53b18b53b187c06a40996c59534c76a408e6d4811accbc0c5598685e8de064ace053359c0a57254ac952bc1c0e48134d660265a8a3467629352bc0c5828691ee40d0be1ac5608d6a008ce696a00a66a28149e52c5604de071c691ef40d0be1b0d3071191961158134de90263aca346b64ace059359c0b178586934d28d34c351a4de02c387a40b26e40161f1388c40162f0b224b0269b4c346b64ace055359c0a96c40d31d671a33d1718ee0f18ec8d4ec38d4ec2cd4ec2ad4ec29d430668760627606176060f0658760527605176050e8f463802538024b80247902339022b90227921081fa21081ba210817a21080f,0x8a058bc2cd6350ff7342f46c946686858615861136c309c902399a709e90259b9004a754b858613d0342f46ac1c61390053369c0a4f2986a64668685858615813709c902399a64b0259bd004a754b858410342f46e1454053371c0a4f29b0924691f140d0be1bc12494b1190d3071145930711914b161048164de802c3e25528d4aa6562989530b071058164da802c5e160902a9b8e346ba4ec1aa3e38269e38265db1a33b149a4d70ca4d24d59c0966b3812ad4b252a9962af40d43dc71a17a36c1524d34b0e052794b858410342f46c352ab192c0aa6e38d1ae92b30d51dc90269b9204cb59868cec553b1c353b193,0x787145ba1a1c1c16e08e76e08d6652af0136c2c38381a90239b52046b32f0135c269269a49ae1d70593d7058bc2d84a49a693493653c161c0d40164d4502c3e275c12cf5c12ad4b61252a9962b252ac57823229c2c1c2c3818702c9a],0),(36,[0x2400934029c4914808a6121400d069004100241360104029100864840245360c9c00804e0040a640104023024010a060924410c0418906924134005020014924082012100da2b148ac1649240ac560836010289102244810122481121889e064a2701132000040041891020c0903006834011344058044c040d029200044836804000c3003051a000a31008628802800320920420118010c0d01050142010401410e005801060041160204190158011c011440411400944800342012080049821000020a0610040c28182008a4a248112001800291006853004100240010a0209300056085420008a052802a44821285,0x34380c301c240204020c17092492c1c0229258385149012452c11289452492291700938512d061582002041852012896830a000140491491542c92050c0a02010a01024b27009340002001892000a0149140292c50a917030ad10af0055c24045508544302818248218140c506900a70b80830080a300938049708560041814080410703841249048a6898a4181201410400906040824a8421424050e162e24309380140da206d01408040268020520d896082180402600c340214625251640250543240a40259062e00000503],0),(37,[0x34381c2604040c1201020c0102488307008a40c1c29248182251214e00a48280404092c53010202012d1440924550901248b818522a848a25a060e0501258a018040204550883058a0d0688100a700809220458010400906825c22009629002492a108509062443028092100960880250043240a2040204510228000500810034028a40100904e0480202101268b1349a0028160102208902022020448000624005220400d00a202001024810050086030041050024800292000982020004c0000161285],34)]:=⟨ov,by decide+kernel⟩
def Wn:=C Bv 2 [1,4,5,8,9,34] 2
def S10:=(O 1 4 [0,11] (O 2 4 [0,11] (O 4 4 [0,11] (O 8 4 [3,9] (O 32 4 [3,11] (O 64 4 [3,11] (N 33 (O 9 5 [3,7,15] (O 34 5 [0,7,15] (O 36 5 [0,7,15] (O 65 5 [3,11,19] (N 66 (J 0) (N 67 (J 1) (N 82 (J 2) (I 70 (J 3) (I 80 (J 4) (N 18 (J 5) (N 3 (J 6) (J 7)))))))))))) (N 35 (N 69 (J 8) (N 81 (J 9) (I 80 (J 10) (I 67 (J 11) (J 12))))) (N 49 (N 3 (I 84 (J 13) (I 80 (J 14) (J 15))) (N 82 (J 16) (N 10 (J 17) (N 98 (J 18) (J 19))))) (N 41 (J 20) (J 21)))))))))))
abbrev t10:=LC Wn Gv Pv S10 0 0
lemma c11:t10 0 12:=Tc ov [[0x192c5e00ce00a9542a60a1c060d10ab258a301562b24a02ac93826c8a806680c0a28183c70d50d020346360c81a30698660951469530810c1e140cd1d061900c6150c1300cc0b0607060309140229a0400896450626062060d50c91c34636083281925419413265e8329830089660c0223942818191228088e51801819d06098152285532700c60646014a06450a1a61980318056018052a052818063441881835432470d18d8390480d90689860180ca8b1900aa646082690289c90342b],[0xe11240453240690684a3406a8068a069806380630c80c30a173c760f0a06300c583060d30cc1a028501a81430042b184080114cf1c044b223006900694065406e8068c06246806304c50304a90062c6834302464a8302464380630c43080112c914044728069064248c5434982050111c92c091434c33006922860111c90b24228c0a2a0e090a240a250a1508a60301942c0d0c940303248e2435432850d30cc090c0e0b0324028c29190a140447243406c406300c06942854c830a4642850111c925130d090315160818044b222a0a0c286806a898c858140a900c2c60111c9033102a30293018d2515183c042b1820,0x2a6206e00614140c6414060c600ce0600a06906814260ce0603c9010ac62406018503029a61a61d00330500652321c18306987400c29501430640cc1c0294865c8a0c8a0148901a61d0143005340c065430141a0c0a031406051e406a86e38d30cc01a40c32028301960c1a0c183463600c1430e85030a80c604cc010ac6180c0],[0x48a0d30cc01a601a53001a40c230c9525320188181c051c60225c1004472806a028684070d50cc018c912404533c70112c88189101c35434480d18d8018a300188a401a432019301a43101b0248188a501b0232415081228042b182490c43470114cd1c044b22242218223006c02290989428c450300606904c0690944cc4189018542060220690c45420c82220c4c8201818c00692c020a298924490d30cf1c3463a0182206900a069032945492065820c80a90c4904070d50d01c3463600c20607092329806c806584070114d01c044b22409010cc5180330310803180181a8029831249506018810200433148c38,0x52a0908b20d0c8882b001902035433c70d30cc0c02b10c0181960c320c028ca482a50296028c01b030321508018808b20c851a281801901c34c330320614063860112c8888182b11505082609089a0a88828d1835433c80d30cc180c018c01aa019a3a0182a61601b208019808852314082a2e5d025a8d82a3001ba018805018d18354344a0d30cc018818322814050c1a1408160d029a08aa0d1835433c80d30cc310282b00a828181ba182a0832280c1a01889a01aa312401880c0c901c35434ca0d18d8260188962a0188aa3008ba0832300c1a25031424310c9124354348a0d30cc0c261825122c3463608c0a069,0x48984864c30d50da71a6198281816501815186048262c30c044b2260a030320ac0704c34320a904080d30cc01890e1c34636092320a26064c062c580a3c70112c88509b08a88a409a488a50c1289a40b3108a40a951c140c2501881434c3302050d30cc310b088aa84c81da8c7183463602c2a90222cc42a9222262a9426902a5470503094062650064ac0305034300630c4544c06222206c0064a0692062c4c1406c0c4324c2214220690c0920a240614582024220a900ac45420903006202214e8a06030143860112c8a4018508320908b10282818e1835434490d30cc3001b201b101a4b008a401b025080818088,0x4d2188a04848b],[0x26d07034e354360e49130035c71aa1b8e34c3305022063064981150303d004331486324281b290654834862419834043314903005050374100a031c101e400856300c40d069c0c85406c4e806684090d50d02434c3300638201860489010cc51020045379c088e49],[0x32204ce49610234b0819240a95090269011341a4808a524dc064861648251915061c34286008a7040111c924c406894705854d018519189242022260c682838c85ce010cc52a05028645018187050681848d01981281840b18050d05419218019214b4814c8e1414404818a9c02158c11120a064c0c1248060a64035a61a61b8e3463],[0x6018c1a018c03240c01b081b8019a16018325018c08181c122c042b180630b0924c3090300c306820580c408010ac631018c0c0182880281ac0c1301828805018c24828c0501a40c0816028c018c8b25140c052403018818122c042b18069050301868c00660e01406b006600ac00660c4609230c0069030c094380630b05406c420180a44a010cc5302482b00301a401b003253a01a418122834c3303c7010cc50c2c01a50c03241505250832018c240c92a50c030c0281ba301a01a402850816112c346360380630c82054c010ac6288188321c112034c33006407010cc50c02b8018831018c28a61e90229b4e0447,0x65020324ce2065430b00630c230060ae00630e00c3060d18d80301b81305018c3803248198081601b8140c051a028c3802850c01819],[0xa189812429801815218120b0158120b9e02158c0560064a0560064c28064864100a06603405496048062c482a6808563181281521918130e38d30cc05300b1c34c330e84c144a143814c06820921430680c0c3091c3896470a0a2030580a200c44b010ac6080c0325050c1a06160503032d9523191c2a4050c0324312532028c050326380c380aa50530850e08b10816140c03030c2470f2991c28c081a0b0a960503032e9933591c2b002b01905033a083003311434042b180ac0c40c14980a30640c14c8b0500c202a683870d30cc03277cf2591c2830c1a02a4240c0e080c1028042b180a209030c80ac0143098a2,0x1814458868281814c0281814e014c1281830146414c1d1134712c2e4419c8183015c41844c1913b0912d46c0c8c4706814e0152818146418a029440996c2e45801580c0453014c01581d1c9c41991813be996c2e458069806520a014281584a018158015d014],[0x1818032c03241e81a619806304c18064864341113251615584806342c641062780830882c1319082c3008310830248888160830088ab116243008930b2508b02c24030330242524b11a0318312c240e088803242524ba03180824ac2532030808a60d38120601844459180d180704c452019c18044196045812018d0f38d18d8030c1808ba033008982608b803088330130330240324b01a180e033a261632081e902198a4c08b92a92246e01648267251aa92054902343080c0b1a03192a120d068c1a61981348881a03252444058185591d018d131892290202ac4380cc86834903213254c2c1c64342658086629a2,0x2358381661a6198236491a59c0a94691281118343251a6160a946911618113270088c382c088c3009a6181c060c926d806234c0c192c9224691327019258c9600c30c026c81318112616151311487411341106726c09a584de04c2c26e115282378248c38309a192a0c9b0920ce04693488c19219205560d12019c9ebd046c350b026f2530a91bc94693640a8c1a241924d506486601560482634062c2a4830180338099c61a6198740660111160253406104a498324381a0324],[0x2906f0033878819418a0ca1c018f48114c922971808a6e30112c88189028e2004533470112c88886019430043314489010cd120042b1212500c69c6a86c10683601a406a86c106a03890114cb18044724993170308c8818354360c86261110503480546166003262858a14a154861114063403644c2c2868086629069214386a86c1489010cd224042b1220069e5008a671202239241889230043340a0109c520c40249914b4431c71aa1b8e34c330],[0xd14090d143543603260142434982c50d50d80b18042714343480114cb18044724922c50d50d80e24043314349232386010ac4a181831408030e030b080d24043314202c5010ccd1c042b121812140c700c20289450280c340650523460111c90c83080509260301850d102804533060111c924b001b01a2513090301a18b14354340a0d30cc0c18354360a406702440d50cf2834c33006302c06503480d30cc018b30940a0d0314102804533060111c9030181a9019c0a1435433890d30cc018a0d0c133004533460111c901891c0b300a180447240c3060d50d80b18354360702440d50cf2834c3300c30702c86900a,0x3301325031a30088e480d0dd00d80590c1894b098400c41904061500c41304049310cd0d38109c508848b1281b101a181950193018c2901b004990c140d1804472460903424503406900c0620120c94206086983c80109c50e01b0190ca1819501b024019804980c3104b0240318240d180c25081810240427147a40896c30111ca01b0308e2034c33006920c8622c0c20c4a4cc454200c203092a4060cc0209206860652065464066020940c60903c80114cd18044724066068865420900694347a40856f48109c603050d1c042b120c502c50d50d80904831c180a2503050c1c042b1224702094c23460d50d80a1a0,0x1408aa21889a0892940b302401819451aa1b0e34c330c030862a22642a26a8688612062230942c0612c83090a81268c8594088e480d2048a00cb00ca80dd00c49500c60980d20540d20a00cb120a80dd00c4950609980a15050c1a6198431812522a62344812261503540334432c0903602616092c34544a03182a2629482803092518321209624a2a641011600318183252101009031a28088e4930440c0d8121204024450d809580980dd040b041900d8150440cd0413068a04981204041902520e00c68e1aa19e4869866025806150484130c1215068252131290c69d048a1290c70e1a6198031a34060],[0x2970a0cc5c2a9618830ac5180620184ac80c03141941b030930c94060aa0ca150d068700d9130a030f48114dc8022591418809098ab2219434044b44a0111ca26122c0433824085625065012c8120c120cc224321418124c32120cc0c0249806c014921206c2065070c01286128648055a61a61b8e3463],[0x1980198a4c50d3810cd86021589540a1802a250ab4e34c3300c06280a32954c14a0c95063286180541942c0433489010ac4a400c60d07068183060140c8920219892248086678e02138a3ce0453718089645]]
lemma c12:t10 12 21:=Tc ov [[0x861c160198819c0a061840d2414a024c8198870e02138a740318700503342458084e3071d12818a00c95c8680d880c700ca1840dd0c099802138c702860086689202138a031828054828062c1c74030609031834284903182506281e50084e30d0184079202199a38084e2818a00cd03089202138a48031806090c4a18092829494805600318612a2903580318320372701a03701a300866240c601815200c601524144068c02199e40084e280c4129900c61c0240c61800c6841880c6015844070c0219a248084e29300c600d81c8141814812021989031862601a604a052450086681002138a5434e0453618089645,0x28254c18b905562cc155401b8a0c952ae4480370140c49542c018aa0ca5064a9803483166018a24b80c851205180b12991309160219c12042b128918060670710670287029144a062864091828066006604c186049182806036048054c18a955283194c3002a0d8125904ca010cd42c042b12d4032809342814141c38084e286050180c5128a0502819200c2520199018a120a1a0215a048084e3024601818a129240d20140c1424186829500ca02414193185200650684ae40638500ce00ce0681206e09230507a8084e306901a31b0703d2043369c084e2860182830d1880ca024d060c02138a032c1c40084e31841,0xcda7021589783001848b01b2018a84b001a4181a80215b50042718120698c0129028e2897804b800c9512cc09702401a40a0630bc18051255986986600dc184d094e4810ada802138c2ca3463606818c006c0b0142806e0c01806289006c0e028940628121406909294c828c0149832b0031541b0ad38d30cc01b8b8060c506607a00866f4010ac4a0d202865a80c28c20c28c0e80ce4506228c0900c50c0c4c26006c090320cc09092700650c0907206986600d2184185019816060e12961241921c580e16098250c0694980692283090e0609070326444a0d30cc018d2a02a728d30cc18aa0a1c00c50a50628e298,0x95628313256c0a24a0cc0552862c94ab800cc031600c51854ab158b800cc1854a9330156401b00a3201ac0a301818261870219acc042b12e14a060192b3095c2c803144954240aa0d2050f481],[0x518091949053205294818060518163008a6a28111c9028c048cb90302a40c29028c048ca4948c19028c29028c030c0d1804533050111c93004a40b190c02828f2404532c50111c9300c2902b0240314303229260f1c34c34490d18e808160f2404333470109c50c1834c3a01220900a9228524090d50ce1c34c3302430580c90189892240a50c420183220500ac03860d30e802912035433c60d30cc250a081602b102a50828240824880d1c042b40a0109c60a080e082402a4828803028d1c042b40a0109c630150294310a1404472450c00a3870d30ce1c3463a0a01258a050920c5022c0300a0a589034],[0x48a030c8d031a030e1c0427140cc0540cc0980c2894c00c2868500cc02450e010ad33404271814c00c125052320ac028682a12c05058f010ad53804271812c00c0c500a900a50240c520ac4344480109c515253202a40904b1150d05161a51a61c523463],[0x1514828e1834c3300a340a44a0114cc14044724900a6020383430942050543860d30cc028d0f2404532c50111c924b20330049a0d0332030c1434c3300c302a68c8900cc024980c3024580cc0303880112cc18044728c0141290300a0c302c2ac824900c980c6848a0112ce180447280c300a500a249024500a3c80109c5028d02a502950e0289140f1834c330940a540a920a520a343ca010ad130042718a2120c0a54523460d30cc030c02a4030c240294028c3a02b00c1a02b00c18044b3060111ca0a140c2602a40c0496240c029424950e0a140c14912c042b44b0109c6241404a495250294828f1c34c330c8a4,0x1a0510186214181428088e48a869853024185458c1a619874062a0629061c061a48085671402138c091806580618123410184a0610184912060c581606154a064906342806181258491a2c0a0609185849291828050905180628492a2050089660c02239406120c341a306986601848d0a040b01860a1a0225a048088e5040a060152018501468c1a6198051428102a142918225808a658a02239211141a4c60700a18300856253014c85060c1a619805187205061a05181a4008a6920111c9028c09032c02880c15030a0b190c028a2c02912c04532840111c91402b00819260e2404532440111c902892c1488140b,0x2b102a5082496030c0aac031a2483250d20044b2c60111ca03048c0282890e24042b3480109c60a091630904022392701506581e50085679402138c061c0c0662104a061049067012341020088e4960d031842419c081402259830088e504819c1896124198414a014602819c868b30114d24022392051049051412062805182862051206582a10124a7406120c151c1a2058089671202239410110510146211701405282870140530a34c3300a20302434580c243040a0109c6112c044b3c90111ca080282963082940c03310c14044724e8900a301222e00a28502054303480114d450223921418720514122905287,0x18606818d1c818a818a4187018c40112d460223940612352042b728084e3018e02464c28d30cc1482848c0a0e0483102c042b3ca0109c604830c02b80c0a0a8e1230042718280c0c300ab00c0a30b018683060111ca3102880c060d1c04472838940a2030c4383890112cd200447283c9010ace2004271892518088e5060c8920111c9390d0],[0x4e0814142414311418702239210124a501510122a107411546034121c2240089680e022394412042b1293284d240453518089645262060d50c91c346360aa4808880a1128042b12e41311181a30088e507120229acc0447242490c298229424c822922654202028142220244cb010ac49622460295128a28112cb1804472830e81250a8543460111ca3030140c1a04940aaa0b14044b3c90111ca04b01a2404940c15248488a4320514050a30081028042b1298209092344480d30cc1604983216249504b0140e03030a31033088b20330032403320324091408030830a508093114830824881a152490215c92042718,0x80c14602259148880ab0a404ca30112c8a55c022f410194916152a4888302495149a26044644d204d21804524406520c30111c908b00b09240a883a08092a08091a14265c050b8c044b718088e5185c0202450902a],[0x49c044a161c8184041281840a418416188184960a1605458184180184844a01840192984404455885840444d801841852019801980412418418188a419841924d0198185601921247018c0416124b0184160a4b0412125d018c18120b0f40112da6022394061016150634c04472420920c20520ce8580c68384ca0112cf18044728a20c60283460111c9032c142c2428880824b230180c0f1c0447280cc0a220982022c22a262c0c6828c898587186986f38d18e82090219bd00427],[0x2230a22a30594088e48c190486058a30d18d80904848889320b0aa4088c092489182424ac0330ac09140a950914892c049404a88884a51404948a8b2404940b0aa484942403032432080488a403140324083a08890c09241408090c030809049a03180c0903240816089408048b0aba1a030332161851a61b8e3463a00c60a0303860111c909048308260908048483250328880924030826088e1834c33860d18e80809248e030c1403242526101c34c34890d18e80c24a080225b4a044728],[0x59469867921a31d00928481849095006507406501c065034603d20453594088e4922c024c2c09022582292c02c24c012e01212c012c212c090249258206020e0e412b00c2220242a2012200ca22220300ca20c126820241292120ce8202668120c6986986f40d18e803302430a88f1c3463a0380cc090a08200896d28111ca1524c48444845804845444845844580d04580584580482444a0545944454580a1844580d04980d02425304024c04860a180401844c04024b0404458544cd02418c28d30dc71a31d050111128511010091006741060061c30698670c1a31d010511c066050090651410044b718088e5129,0x4d0247025d024a14445246926903870581368848c192b30d18d80d261c90c302212122264892861510928324804992584025c920648618286151134808849a030d320604425c912a21292122290e4a8161609580958280972542884a48494148b393204040e121601840604120a0242459d024d02418c9300c12120c500c30680c920c509026a858155109487409490906061c06341a7008240814080b393804180a0c9502064894860281348b014048d2a0c90c5946986d38d18e80c1c0ab8148e1a0484b8140c30848c28848c14030483141e71a61c523463a012a00c689230a01268a2120c38900ca09050e830125,0x616044a4584460c9302cd0b0d0b0e05230e0686490151815701558291348ac080819258544d502620502a68e4a870702810134814192a1c9122064b2540c09ac912a2e4910928585110101832449409b8424c9a22c12501264900972448c09b2441c160582424a025842],[0x16019218188181414b0a1802159c30084e3015901530e30d18d80824028602883002a602b224b1a61c123463a006b07058710330c04271460c206e00c12200a0a060cc069c68c6c00c0d60198815800d89240cc040b00d801815050d30dc81a31d0097005611e4068c6c0158014418840b061800c61801920d38d18d802828181b084828801b0019601b003250188182822a0215b4c0427180660c2b09250c0d30d0203463a006609060943869c68c6c00c0c147921a619c4068c7400d241580400d200d804129d060c00d20400d600d289121a61a24068c741900d20e00648a0d50d020346360cc3d2045369c088e49,0x180898032408081e71a61bce3463a0c48660503d0354360e87186a86e30d30cc03300888b01632030825218c1c16019901924193018c05855618040c1881981050d30dc81a31d0063070640630601062480630066074644a1344982c083004b104a48816049808a404b02504b018030808ba04b0031e91a61b0c3463a02060a0386020a0c80c602098348660181164741c1158064c603cc3463600cc09098925838c82022200c9286987040d18e81e90219aca042714856038646011054c11604806056048180660054864700570600548492c2a68085689202138c054a4864054c101060061e40084e3040141530159,0x54b0584916702a489808a48b301808b92a9c0600c12c0549109724b088324048e51a31b009614918060672582c393241980c181c90c9060c0549010091060097244952a90c6a06986c38d18e803240c182c]]
lemma c13:t10 21 22:=Tc ov [[0x5480302a250a9005141970028c028a03028a0830aa3010ac4a24551428c2e006057803300e0aba3203300a0c030802b8a1831c1c87019a9394c4e14158818158415d02418307015801580406990b38114d2502259144bc055e2896c04b90d38112c8a55c014242818c28a70032c030a3121570857002b0a14650af00570240c0a38b850ad8097030a25900c90c00a9006706005746460483d204536180896455095463822b0219b4e042b12897204a65e02aa8090670580628054d1c044b22994802b205512d8094aaa025900c90500ae009140606281e48084e3018a0141849901850a01521858286a86d38d18d820d,0x80659031068c6c065c032c8101031034c359c68c7404181aa3d6cc72041c92034bd234c372068c740e4810cdc9021589582c313202469308280866d38109c52c12189691010cd42c0427149062452d38d30da71a31d0615c90215894aa25b07a86986d40d18e81651a31b050600930583d03463a0c2acc346360e03070b204d12e0b02693709ea1a61b503463a012b072068c74058244dc07a86a86b30d18d8258c126c86050481a44a80a98321d071c9c09048a0d18e83a0e26c0219c540427148a0910580948204869867901a31d009742248085699602138c481c625c90229b92044b22a842a6190146512e406180,0x3c34380c0c1c2e1e29a5c26532f0681a78a65e0e2b8480ca55e02ab849a65709013700ca65e0202a934830360d50ed8d18d83c4584dd0d026f0701a6c3809a6970b8793c04d26d8724d2f50d50d871a31b049ae134935a71aa1b4e346360e0638229e382259171245897096384d3c9709a712418840e12690385e90229b4e0447249013713258114dc70223925a71aa1b0c346360e149a4de02020349a4809b804441c9e0c0269a5c24440e1c4f060384e321c90229b0e044724f0601366c0229bd004472492625e91aa1b0c346360eb8219eb8215894c0cb]]
theorem Z0i:FBO Wn 0 0:=Tz ov (Tm (Tm c11 c12) c13)
def Wo:=C Bv 3 [1,4,5,8,9,34] 11
def S11:=(N 33 (N 66 (J 0) (N 67 (J 1) (N 82 (J 2) (I 65 (J 3) (J 4))))) (N 35 (J 5) (N 49 (J 6) (J 7))))
abbrev t11:=LC Wo Gv Pv S11 0 0
lemma c14:t11 0 8:=Tc ov [[0x64b14184a24a00dc0910c4812880a85522600ca09060d10ab258a30913850a44a2a1a04848c01860503028a1201a2182480d20244860140c29500cc05140c0900c700d40c110483045],[0x621212480606e00614120c0c900a0644180c900c440a0648601212441290060c0a0648a006440690482060a048344844e0446044a02806600c06a006440a062806483006063006903028a048300a0614182206500690484830061206142206a0280c601824],[0x2044c04490c0242024c0302024c01212718080e088824612044244844610444c140141580c14044901540c130141581049014600c0d8045040c6151400d800c44604504d1804980c045040c90288849400cc0600c45904814c0441460140c29184581400cc09920205c0c040708066022c0223006609006c00660820c06c02206440c0682380606c03006a02206c06018060660900644c006c03006146018060660308228],[0x11a8d126060c4e24c04b1245890c0c302264f0245030111822431203110c09a1818c090694822a044603006832411500330180a5401910312110c1a0601851125049],[0x430c2818089126044690c22a06014a41150223018035c51a41c50342380a0a044a2581801a0d30c006a064831150300a41980d318440c88240c88600d840c61c00d240cb044601860440cc0900c45280c0cc1c090280c88a060d00c6045c00c900c28192044c090700ca0612091880c880c88c0a00c600dc04520500ca00c880c8860280c45200cc0900c7044601860d00cc06051800c50440d800d206180c0300c0d80600d2014500c914488504520606088c145905044c045800c602931804460540c24180c280c1580500cd071906090314044880c6024180c9044500c3090e1a41aa506847000d80500c60291849,0x4cc4249121c018d0192090c01840187089209060189061442424601920904589120c90480c48c0700ce00cb048680c90c890480cc0300c900cc0482222c098181222901222c00c4860c00c60a21486050624316105622824110522380519054c06062206280524300611306405280c22243105243028241160052805240530306060114806062206062260050548062470050522054805600524050c580622700511600c0548602405641805056018245103448c048c300484b0088491aa91212c0648913448d22529648606116244b008848c031211214158060900dc044600606224814d023712608d220c0c226493,0x11a8dc260b0468958097016236c11a2425c0608d1246f05861110928701118324494380c09a44c1148104da502038244980c04992c92226c83132312809325204a4141218081412089208b808920c1124d1244a25809b204de0123064862351b60c02424608db0122212483060224489302c600826f28101c126024c0894491480922580304a4088c049203192242488181861204dc0120c480cc0c0600ce044300cc0229498092222110909306009604809302430341130064c1a640c2408830899329269a430318120c11344],[0x60c0328330186158b500c3120600c500c605181300d81c00d205180c150250c50289028c00cc06006603028b00cc0e030a80ab15804a18158662b0094302ae28d20e281a11c003031803281214060c140a1462031461124a06182805182805490a24018c0932018c1404818a09240302b0018930260189302a018a121c348354a0d08e00a2188ac562e0036158a500c55628c0318186003140c1141980a0904a180cc0198015a006e0282406a006c0602222308aa810602811111818033009031c03036018125003300603036003300a0330410040b79c080e1181140c0cc00d800d20500c0d800c604830c181201545,0xc030330031403143158ac120556294700348140330614abc05121852860502862e01558bc120c18051853006e090280606],[0x30c280a31255c2e0186011481a32060604448a12224121238129812581230c0282422c86012c00c309a00817340101c2292c018a019c189841818c049801818c1812180c030198124c0704580d018c0b01819804944c13044c19048a04548184818c0198120501818c04851248d20de61a11c02812121109340c0614501112540a4938030c03060902828c090a0296028a31090a30828289380a140889260288890a029424028a0c09320903030c14090a0521444492180141580a06014514580a0605148158050a0a141a41a64868470018198050192018304814158050a060499180b1401448158014a0142989500d,0xb048c08a40814080c14088804a814088c0488a8192a061404d122250a034e013580c0c300c240d22580c964d006301148101130601009090606341c6011502a43140c24030c3030a88c282490209c0e04070490281811181160100909066006181150041c4a4aac1c088c0c38309a0c0a0a0484a88a0303380a140483030c140a28089403280a240c1404a804a4030a300a2816032826092a0606044a9120c0c0cc0648613430d218198050498a06907140d08e018140808940c0a8c090908a40c0904889c71a41bd034238022581224600c0c22246830243022c868120ca0a060980c60a03812608180817348101c20,0x113249ac9201064b50342340648113489934441c14461c0444d64a82818134899384604440c99222e0e050c2a22064891070701151340909281a7430880c0b0c08881408089924d2034b244a814080c140888848c08992246044c9a03026d01a64082894140c0c2894088814048],[0xa85069069921a11c00942a1550d03041aa97012e01230e0549809302a44953c1604460c04521c06060c0a9602254b0486011186030062a48181e91a41b4e3423800c220cc060949130604813449804b004a4030d218441980c1148104da502038255260a922548909116011116009300913488d24529049806501009067048181830181106305062460324033038030c2408b018089828052241814441580152015c0156015218060152180c0146180c1400d060622e0600614c4060c800a220a226006c0229422066006c09006906022c0060c060aa006a06038c0a060180660a006c090280622a060c806b066092a5,0x4e008010244b08d254e025c02460504926980938493404d12a0a024e03044b8300a049c38140c114896009601249340254029ab46a07040d08d0228284824811270940a095014307124d6026f05830501358283009b158d20dc81a11c01378302404a80d225814029121260a0c4896830a25c090181294125424512940a4a02b90250a98057804a18150a986005701805146142b81468d40dc71a11a04303090282b802890a3102b0b209028a3002b01a44350350b0d08d024512921144b80258514e0055c2501815300ae01814615c215900a2490280ac022a8460c140904aa060150a22c8180942b80146050a1850a,0x1a1c0606570b84809a4dc070e00860601050136804182e1c026d0307dc104fdc102c0a4005a09ac6a07ee684681349a7808313893034e25c24d40934c28312c1c2d8187010183030194ca60c1806181206530c03060a032815c91a41b0e342380c4981a712c1899034e2582830b85c0a09026a849a4d30e01830148a5c260302970e00c18387138914cd83503614684681301814c8180a70050d228618950f013542409aa1804da05014a8625822512e070b844381c204e18240826e38101c12e1c22a95740c38048a0a1c384493493449c2e12]]
theorem Z0j:FBO Wo 0 0:=Tz ov c14
def Yr:=C Bv 3 [1,4,5,8,9,34] 7
def S12:=(N 33 (N 66 (J 0) (N 67 (J 1) (J 2))) (N 49 (J 3) (J 4)))
abbrev t12:=LC Yr Gv Pv S12 0 19
lemma c15:t12 0 5:=Tc ov [[0x1564b14c02a502825c06050910a4830688603480503181403240a6208a0c0c61900c2815500c18d00c50309110c1],[0xa14444864620a44284428e006340a48282206484428300a5048302824240c440a0a280614c806c048061860122412900c140c0a0a24280cc860180c302448a0],[0x14a8183242920c0882a8028c181120ca014880c60300c904450d0496946906e30d08e0052154089069803512c06906a06491036003240318126309ac01860c1890aa060068350300a41980d2440ca0180c60c90ae048220aa00a4860060660303844832805222403180c030a0334224a093040c0c8845204428440c6045204429800c440d21880c0d8098440c8858c1a4198386847000cc0b0458060180d2014880c6029046044c00d40900d40c1300d80610550440d800c6104d00c0d80440d400cc0300c6045400c88c190440cc01488300c29180c0cc090448904700cc0880c45800c284430c180600cc061045149,0x2888188a40191120c02a4123808922c028c089a0c08a61a0605030281a41218018c01a41228b120ca01488180c88600d840c0cc02860188815c00c6124c0b00c60440cc0906045286045c00c9019208920a060d00c886044c0300c440cc12070140ca00c612091880ca0148888600c280c180c45200cc0300c44c090c0700c60d180c0148824a00c600dc00cc1200c0cc06180500c0d80600d2028500c91440c884450600c60c145900c44c00d8061c13049c290349349b21804d0c30648505600341b0018c03028a092480cc00c445029140c06900a28c48918031860060305340c03142422680c0331214c00da060,0x13431811a4d0c3026e10658051130180349b8560180de0060660e034860570181103300a488194018c01b802851a018619245c0c00d06226014911a4188b8018c19320608d26a806305805113003488d20c6044c0290c14b0036401980194018c01a41938018181490144430149045800c440d81201580d09180e00c91816014a015800d203090c01580c0700c18140d800d209061800c60140d203091c089060c4848c0482206c03006062206c048600606c048e006603894e01364192140d2214b0481824226882830612],[0x140ca050492846bd03483698684700181848180d600c48a0984944188c486014c1900d240c480ca015200c0d80940c0cc0706048c0300c0c600ca0d38d20d861a11c012302c031218283409030348031228060564340c501130504c03031203180328034803185014624c180281a0d89066014836032418c0a0a30093198506128360031228449181b0032801b0028c0e20040b3880101c201a301928193302a01b01a08a61816300e01940c0c300a088194050184860a0194050184b22920c480ca0480ca18019500c58c1a819838684680180d4031418014c0980c154015800ca0500d40604990140d8048b140950d,0x302414193441818c019801920a90c0c60e00c903090c0221892380c685830a2148906700618060c0a4282b0828c381402888c2403028c142430300c2881a186018a015840c612060a18061448d0650e00aa206220650c02268064a58066018063894890303180370030618050361050370280326032503117028480328183406030318050328034834600330601c0370481828601403180330036003480c60481803281451033018602c0318604c1244a430301404830d3290c0cc064862a51a258024441829c090300a50068360031806032803091805601403340c126809a4dc00c50648606300a700c01a0d800c60,0x244d0cb0268670134309bc0a0a1841924a069e03050648958134309a18a0690c64e0137809aa018c90c64e0481343],[0x226014860611110a43052c0146044c00dc00c148a58089801a18290a06e0480a41b800d607246906a28d08e0018c30088198253c04d9026e0137018029801a0d29c06014d0030570480318034811035805034830030330506248b801b81830b101888188983001912c348369c6847000d280cc00d81200d80c0300dc00d2120c0440d218031400d40c070c1400d8120500c4540c1900d60cc1254a25280a8942ac0250a9805582404a15e01286056404a1560c0e0902806300a2860c29870052805121462056114124805640528144860604c1142a45860a915a51a41b8c34238022e061419804a198015a014b062a8d,0xa4d12f0137030242c24300485225c0249148b80e48d20d451a11c0094a0302a60250ae01542b20152051804506866243088524d0a3022068a41b200d61c6906a28d08e001818c08a40a0938550f013542c382c140c0a09245e0b050148a141244a45e022a80a492259024914cb604922a81149a4d149244a45148964302408aa1206550c02a9349a2924896809b804912bd0348369868470160a12081a0122840d012448a2805230514189c28c18702812140948b21c12060a015183014128570028c0a142430a250aa65069069121a11c01544a151285543400d609806115806700518110349b61c0180d60060ae030,0x1a452251293452f58104deb0205817800a2912b84504a290c0a854c3802ae10696091349a1819c0690ce070867038452186015c0e1068370094182a1570854a02a3049228a44a29329340ae134935c2e114895c2492294180614055c24850e122837008a652689780302a5045068949a1506e0416350351468468130348611134308b1219c0604429120c0ae00a300a302206937122906b8452140d7246a06a28d08d021444140d9018300c44e144b0d40da71a11a041a5049c2894c]]
theorem X9:FBO Yr 0 19:=Tz ov c15
lemma k21:KOk Bw Gw Pw [4,5,10,34] [(32,[0xcd5034d40cb5031d40b3502ad40a741267d4499b51265d4498f501cd406b5019d0495f51256d4495751253d083b420dd082f],2228224),(33,[0x70cdc1085d1b081c24c6cac34c0e9d30396070961e2b0a0b182ad303a7080e581c25878ac262099b5994255e571c98f4de093e08be087e053e04be047c033c02bc02754887d6221b58885d6220f],0),(66,[0x380ec0c34c099d302564ac392538a4b8a5233245494a455843432a86c5558caa981339504ac946121980350191854a068c252a9a9a9b813460cc94d9831a80266523050c182b00aa03188025660650d02a60686d03060a1451a802566235655742c182a61e80326d3092b89c7261ed8153b6052e9492745e883e843c823e013e00be007],0),(355,[0xc151890c1829841287040923804b230a0c0668c02a612603252a8c18c3a3258452a94310834702b00c1956830601b14a06a04a0b1a03039008582c08d41806601954a06a04b8040695259316218c03505850950604980cc1305684a58a98205541806245095060328302430542c5c119830c02a1a570128a241a1289525250d00a12c14180a86602a1682515c108c24906092810b051cc154a312866961247008302160b815683086a0c180659485031288d0530500cc1630c03031261a054c0e28c305060290501030983404054848206130682206130682206022620602160a29210910a30550c0518068625518945,0xc39283a184a7161811364042c15c91306b30923410520b40107101095461306a3092341c010420e8c50941c482528252331148cc008420928cc9152525c04b14a700ab086aa88a6044e5410b05100a0a1832ae080ab1b230a0628300da314a06a01a86025290d2ba323024c060cc41a864c5418126033012191a60aa6904d21808504d3904a190a09b801521286c309238181c802274808384d0609a49826e018326188260d2712468240104b09260b249826a0a68c8439330544a83084c0668c960498606032114acc83a82a305090ed14180c8d258986424c0612603050aa028c142591812184860a1540518c04860,0x710c0c38e4c1d2924682c2e48983598491a0db02276c0858284a0a0c0c2c2524ac20a9898395248d0424120e824],0),(36,[0x958486061000314800150dc002010801a82330600d0d6129c92043010c01a4036010c92941202a4080a8ac041156130c24300841d0120a20400102a008040980208d00a02544029015809a088601800042043001049158081051083414200a324024cc0440600201a088004980030425100a410a50003108d1828110144304684305108042028c13084a004301080200203002068090049840200a0080a805100430088945],0),(37,[0xc38a430000d80010436020884109050440006808022004808945],0),(38,[0x21800069000821a00242504148022002000098945],62),(165,[0x61c5c02a1a40660141ac240404e48286900d14202724141486286c041201a9308360648a218044009158945],52)]:=⟨ow,by decide+kernel⟩
def Ys:=C Bw 3 [4,5,10,34] 7
def S13:=(N 1 (J 0) (J 1))
abbrev t13:=LC Ys Gw Pw S13 0 10
lemma c16:t13 0 2:=Tc ow [[0xb2aa49656554914309aaaaa48a18189a48c149229182a80c14c29ab2aab2aa49655491430aaaa48a18189a48a4a460a182987006e4e4928dc98dc924c185029c9c924c28148c8dc98dc9251b929b1b9249830a053939249850291980964e0c9c0493534960a0c252c2321682450c186140c30a03185029291828530c2d048a1830c2830a0328148c143050c14c30b006a2e80c889143061806a050c30a030a186141850182850c886180c182a130298909430c8d019112286185030c280c30c280c154180c182a22a86888a2502450c18614180ca0c060a84531212829619181241a3683068d90c11ae2386044e1810b,0x167253567253491829c94dc94d2452332724950292918c2b3929ab3929a48c14e4a6e4a6922919931b924a8148c61c09ab2aa9a],[0xb929b1b92498302540a5850a04aa1251536353635846b0a19392c281492c6e4c6e4928dc94d8dc924c325864b02540a5850a04aa12517062986140971714c30a04aa34122860a18614314c30a062812a4614122845c530c2812e2e2986140954682450c18614254c30a1409525048a117030a052c2814a225a0528861230c28142461850454096812a21940a5814a2509340a6814a24430c30a061850444a8861494a250938054372725822c19392c1160a1934327268304580914b0a05231850a03060a0d246280c182a444aa86888b044a08982229109182862830186283060305305052812c84985a7260dd092341,0x4d4d2925c5a0524ac29a9a524b1b40a4958702aaa98304ac2aa60c12b0e024523184a4630e0150d6140a4a4630a05252330148c854060c150a80c1829861600d25182b0a12825182a305425181249460aa8c4a2e2a6e4a69492e2d0c9a0524ac3938a9b929a524a9b1b432681492b0e0c5555530b2aaaa50c1292b0aaaa985528609495870122918c252318700a86e4e492c9c924c2814d0291993924b263724930a05252330148c8430542182a1600d1584a0545425181252455462514862e2b0c56143272585029258dc98dc9251]]
theorem Xa:FBO Ys 0 10:=Tz ow c16
lemma k22:KOk Bx Gx Px [4,8,9,34] [(32,[0x653ced94f374d5438d0c9b4325d0c5b4315cb5909be0ca7f1b29f8ea64dd2a506f8d072f8e8397a76426d072ee6d28397e341cbe3a506e9d4c9b764dcd94f6b764d5d94f4f764cdcb550d35432d50b3542ad50975423d0c5b430ed94840e1f],54),(33,[0xe05b4a5b8ae352cbc0c8411b321045c3634b63535c34b8b15363934b5330dd39cc374d6ca5ab392133b4e29ab8d18a9b4e9e1d0e4837920be481ec2d2b393c13537870a57171c5b1a317055c75ccca61d667369c49b1ad3138b15389c68b193b0dd1ec3667b0d95b0c6f0a9e95e8e0b3f0f8e7b1f4ae67d2b95a2e4c5c3e97a382cdc3fd2ec7059b47e94ccf60f2bfa5c5c3694c3b624ed88bb614ed84bb606c9688411f],0),(355,[0xe0cac282420aca1ad3801508140a5058424a58464280d2d308650c2a919828422945848a621506145c5411700694b0150d0d45d192c523129802bc03549094c8602831890a284a4a14c461418181894a8854925],0),(227,[0xc2525380c614c28a149250d61a0c2c2828c49110c5450494951c052a31124a6114c4a4d0b08c4525848b0aa26292a2629312428c49109149456448152488564189298c2981551a1614a0d184c2417014d0c09292a3128a2ac2a2444846145045159061422e00da08a1a8a621506129848a5308a68308c69848b4184606b09829c028a0c606380a44c034c148c50614426122428885224830a28443121460494a0d184d283460b05a18282498c140a495a6a5112e0a18988a0c4829855050c1292c830534aa124c2294928c902a630a6094c12e01514a0c4885a10d4a0d1a0d28346134a0d182d28346074121],983040),(36,[0x380000c200843467010228584241514160005200614c0150035051443082c008108c00a002a0221208480101080820a001091c01400411420a0a804108231800884204101101884a8854925],0),(37,[0x1ac242824a010424240492105],0),(38,[0x3090a0928680412905],66),(165,[0x5a01ac3422284241456006a09086e04510c380268308c050200686805208418c102804a08282082242821080b00404854010c08a14925],98)]:=⟨ox,by decide+kernel⟩
def WA:=C Bx 2 [4,8,9,34] 2
def S14:=(N 9 (N 18 (J 0) (J 1)) (J 2))
abbrev t14:=LC WA Gx Px S14 0 6
lemma c17:t14 0 3:=Tc ox [[0xc4c41a43fc46488e05c416071050644b110a0c75428490f07ecd3a8f02e71087f26a240e2834ae1a421f0b0489038a182a268612da112814868909c40711d07d644b70f5161947c3d4490d854726a2a2fa8a070386901bf16a52bd310488e87ecd322ffb34c87f26a1c0e886328142b46b9c40741c84510348a11140689114700d23660c87c2c121c0e89144d019d40919476ce1c490d448191214cf21a3fc5a64af8e50e23601a660d1da38d528488ca369163b46c1e40941c46d22c568dd50d1d8b650243a0e448b162346fa4588a3bc8941c8733068c95c6a941c46c034489538758e150d19477d22c490d4603185,0x7038665b0a86726a321fa8a09038a14e267948dd9a9221f5620705c4890b0796c5ea28241632160f2917dc92443f5140e074502e50c87faa8240e2a640b94321feaa09038a5431158290d12838d0a03066da93347851871194a1a6a0895e5871c16337249147d450381c3065418d16fa072347d7987119481210388db2440e0b293252c5470d7ec81c0e1830cb352451eac40e43c01a838cb0e443f0b30e0b29956ce18382e05c60e070d561c8e1d1661d07e81c895f5e61c4742ea038895b878c1c170b03070386992951cba80e2256e1e30705c2c0c1c0e1a62c5470d5f48d1d2b79130643dc3ca120b1831c448941,0xa306490e04658a8e1aab10388d822b080d65881c868b061eb32c756207119429a890d11882983d56992bdc94388d80a142b724912bd450388d814b18598721faa72257da18711b0b02b0060dda2ccb1ea281c46526060c8b414298030afd9a74af93512236031160f562b58f937a52bbb94488cc14183050a15803380dfb30c99f2691c46511068da24388ca520a1d0780342c1c3a670b070e95f68a1c46c240c601b8205cd1d638993c94cfb451223290d0b268ee1bcb1424868a164d194779628390e46cb11338da28388d84ef1c3ac733a68c99c8d96244652428a165ed1eb51ecd4120715982cca3ea2c3a2f66a0,0xa1f6698703a2992b262261c87da18703a2d38c388ecb3910faa8c382ca65720c99a89c70386b3c8584c251a61c87b920a87e6061c0e8a564c31054aeca30e23312864692cc44ce2a28e1318336f31133d38a388ca76241c47949488de1041c1653c99c703862132546c946a48a3cd881c86a0336a083487e90c911c0b88340f0030cb01b3249147c450390d4528c334301860a28e02b8910a142b868c41ac380d6728aa3d1881c86c14148c2980c0d0d4b80c450d8a62a4532b018a0671ea1c46c0c6ef5150fab50382c62215f935299e9a82446c053a8142ac6d9c40721a2503380cc45322a22928a390d14a2d8b154,0x490c108814390711bd641c16526ac25652a397018a06a50dc0330b1398d2944a501816cf38e4351771c71194b14bb430e23c34c382ca55c71c86a2c52b28c381c3220d90202cac962cf31147ab8a390d44ac960352b35454ae8b40e23608a666081c46c23400da3818e464e28b3911b9a8c382f0f30e070ce033281549c71194c8603580d49a3d882a36d518709980d0d034a30e2393ce446e2e30e133132564296292828a2328818890721a81132eb40e0b18524a411538a4e384c651861c2785187058cc44c390ead3911ba30c384d440d24e388ca181992546b14acd5150fa2d0381d1062863406391518721e1e82,0x4d4324c6f40c92190880534896149ccab88a46],[0x43f1729a3db54658f0a38e2330b151c34e0618c05060c3030a6818330186052c181980a6546a2aaa0a68c7114e06348aa8d29186529a06646531c0c6218328f38e071432ed5192ba28e388cc0ae02b20ac452c0a3150518a42bb382933cbd864aecc48e23a0c2c060c7195a0c95d9051c46c0c0cd03320cb062a0c31c1a1894d0c4618e0c621961c18a462062696180c71f8b0c95f1c91c46628626e530f582ce8bc5871c0e8aca2994c6da932578518711d01833975120715f8b4ed1c091c4257b6a4711986128506796722c7d51871194194065818e064c99c425709c48711d0319a2ccc3f2ee4a2f68a0703a2e00d,0x6032834d354558f0b40e23a050a0c1850c604d2d69603180c98b08424b5a62c40e0785022828e23613161c80f40c92190b543250609c720e439a88388d84c39c09ad50c941a09c59a2ca388d85364d30e0784c13700c8430b4661e32447898c9038496716898703c218d342c061670d0660b191a306032c38a3d0381e134e8a9a8e180c1966a8cb1cd471c46606641948618e0c2c0cc3c6488f13192078033454a561c0c3180d38c080661ec32c7c9c1499d5891c474130ce192c830e43dc8c388d856531c3990660546ac1a71a3f6619a3fd98658f9348e233168a8703c229c8e1a3019434066031b6a8cb1e1471c47,0x61a7a5ce23a1533731099f4b9c4652c253416584a4a7114f03141a4116b4d4f0b352358cc508a06488ca504c509206488d84266408348881d06641051c474161c092d6170d26aef599a3a310388d84c14e07169c061a20b4b8928e388e81ac177b10d1c9471c4653527a9a3c41a84ae6b40e2331a0a5861c9c929c0539383b48ad2bb354488e830d4714b860a0d2315587148c30199065431c200cc51b51729639a8e388cc61ec42c787b1099cd471c4651c14],[0x3802909082a0828290e0a16169804389a69602004c3134828080110b4e0a1a162934a0c1c68a4d1c60a909656535a5a0c2c155871586832e02d65a515a1610d]]
theorem Z0v:FBO WA 0 6:=Tz ox c17
def By:Z4w:=⟨5,2,66,[12,12,12,8,8],[7,27,29],[0x4688,0x4650,0x3888,0x3850]⟩
def Gy:=[7,27,29,31]
def Py:=mP By
def Bz:Z4w:=⟨7,1,32,[5,5,5,3,3,3,3],[7,121,122,124],pS8⟩
def Gz:=[7,121,122,124,127,123,125,126]
def Pz:=mP Bz
def BA:Z4w:=⟨6,1,24,[3,3,3,3,3,3],[7,56],pS9++pS9.map (fun c=>(c >>> 9)+((c &&& 0x1ff) <<< 9))⟩
def GA:=[7,56,63]
def PA:=mP BA
def BB:Z4w:=⟨4,1,24,[4,4,4,4],[7,11],[0x688,0x681,0x4c1,0x4c8]⟩
def GB:=[7,11,15]
def PB:=mP BB
def BC:Z4w:=⟨6,2,42,[6,6,6,4,4,4],[7,57],[0x2c688,0x2c650,0x2b888,0x2b850,0x23a50,0x23a88,0x25650,0x25688,0x1d888,0x1d850,0x1ca50,0x1ca88]⟩
def GC:=[7,57,63]
def PC:=mP BC
def BD:Z4w:=⟨5,2,54,[10,10,8,6,6],[7,27],[0x4688,0x4681,0x3881,0x3888]⟩
def GD:=[7,27,31]
def PD:=mP BD
def BE:Z4w:=⟨7,1,22,[3,3,3,2,2,2,2],[7,120],pS8⟩
def GE:=[7,120,127]
def PE:=mP BE
def BF:Z4w:=⟨3,1,18,[3,3,3],[7],s3⟩
def GF:=[7]
def PF:=mP BF
lemma b4:cB [(By,Gy),(Bz,Gz),(BA,GA),(BB,GB),(BC,GC),(BD,GD),(BE,GE),(BF,GF)]=tt:=by decide+kernel
lemma oy:Ob By Gy:=gB b4 0
lemma oz:Ob Bz Gz:=gB b4 1
lemma oA:Ob BA GA:=gB b4 2
lemma oB:Ob BB GB:=gB b4 3
lemma oC:Ob BC GC:=gB b4 4
lemma oD:Ob BD GD:=gB b4 5
lemma oE:Ob BE GE:=gB b4 6
lemma oF:Ob BF GF:=gB b4 7
lemma k23:KOk By Gy Py [4,5,11] [(32,[0xe56981ccc0d66067],6),(33,[0x32d2370c0a7812f823e033c057c09d1a9b],0),(66,[0x65a4cc06a592295059ca829d48d85063c9047a9823d2c11e8f001c4cc0e2560712743804f005f007],0),(323,[0x60d084e0846a51121102028121a21b429],0),(195,[0x2512930c286c5131246c450d24431490c950318346a4c2981081c44c0e21607107],131072),(36,[0x306e010923012000944088202880532405210100d20a2020a40a2088802a04a1],0),(37,[0x30084a9012c9804a1],0),(38,[0x12a9c0212021],0),(39,[0xc0212021],66),(165,[0x4601094a129208084c524213021],46),(166,[0x30230084a55210993021],90)]:=⟨oy,by decide+kernel⟩
lemma k24:KOk Bz Gz Pz [1,4,5,11,12,13,34] [(32,[0x728159ed272813cce50275b94e54de39ca9ba73940ae672815aecba5520bb86a41768c043bb9808776b010eecf610466f30466eb0466e770f4716e2f1410cfc60219f4c0433e580867c7e0e0b4a0a057339196d76541409e67226badca6381e8cc703b1a0c0d1b4181a2e938343cc70371a0c0c9b418192e938323d06062da0c0c5749c189ec81876c8186e2d503935038b50387503535034b50347503335032b50327502d3502cb502c7502b3502ab502a7502735026b50267],18),(33,[0x3b9048e3d0b0a262091c7c0a36ef0e082471e8617049048e3d0b062009a6c964b4613104963e051b7787041238f416702a9ace0547a4b45254515128dbba3e0a26468628d296e62251f82c14602c9a8c0587c4f07034781880269b2565c5a5b9005337200a4f29496558eb3812cd670255a958b0d62a8c0a5b51814aea35e8bc9a4d7a40a66f4814ae4bc129935118ec969eb6578959c0aa6b38152d67c593d14d350d19953163ab11a87772b48e492e6180a96b30152d5602a5a9d43ec70609ace609acd609accfea0c37ea0c2fea0c1e61903139030b90307902939028b90287902539024b90247902339022b90227,0xa0a053339276572554e120b8aab7ad106ea5c4c2c311157651a29d6384a8a531c25452585980a6729c4c254586180a66a26acae6f4c53cde983792cd67873496b4d6654acc62614a495d678b34973556a548e2a4cd639184e184459aa709544c927d28b166a2faaad4ba59e45f4b3c4be96785751814763562f988917f31112ea30296fcc441b955ca3c99bd6892b7ad124f651e2ceeb4455dd688a7d0cd67873a3110d7462219ec2e150910f50908f50904f50902f950c1b950c1706e15058de1e845a2d4167787a1708d546bde1e8525054da4a0a9746d1494364a1bc10d496d786c41238f424a1ac51e51f818a349,0xf09ec562f061888c7c3110af862213e8bc0a30151e9385c0b30152d6602a3d4781c80299b4e052bd39106fb7a60be4ad189918597a60be520c4495f188837eb5305f2537a64ae0c3493cc614a494c3d689537ad1296d49a51f8382292ca3d464a34e1a86112a7149651e9316a64cdeb3c95bd67927d0bacf1c76169c0966c30129d53ae08e7ae08d66572ed3c8bed3c4bed3c2bc2851d8d47388954ce25e4c9279b9106ea5a2c9585ad53aa6dbe9accb854ae164d4c99c58883b8b1106eb1c8c2a2c4a49892946180966c356aad4ac3811ad8702339c4e3551e45eaa3c4bd54785741414763538d2544cda5c5c8917a2,0xf072934ab2a14772a146e2d16d85c2394ce24732a15372a152e8de046e845b89624f30fc1a19b4f2c6e1e051814ae4dbb530af76a613e8ba1559638ec360d38164d8602c3e266d4c93c988837931105ea5b28],0),(323,[0x41b400d60c0949a59320a5309958a6514834528522aa55230a5429a41b6114914190860d2e10a408358aa514b8452853483428605320a10606420618829054984cb6190228c0328210348184c3040c61491430a28a6a2c906d841a0c29903083540520d90228303280321030c481a4520d30c11103418c05345501430220682a4b245229428a700c302415285305083682c1068c742157083182954b800c503180a9221830b0c0588c4c05229a14883680c03680c300330140330584a490a0a182403140c30500a0558283028051830240c22142885061306018c9418a062c311090431a006281418c006a090a149225,0xa2110835c20d708354aa932835c385900a835426934b00503],131072),(195,[0x53018545250520a106b01858d08290549841a0c29308a640820d8014a1484a48a44843161212869349848b04a9149a41b45428a7003241528534852841b4160996c20ca120610650b09058209860019410b8052420262508a4530c1180c11524c06088d0e28a0c6031047061800ca044612084602985411450e003182141b8551648c742e10652a97008301623140940c58602a54a30e1c2aa54b9029d0c4602458060a2c1a01922a01a885182801b08524819828300628310198320198300624018c282601983025301820050c221423128b0d452514c65325a00614c0a090c0444241214922504d61304d60b04d607,0x6d05426106b84428106a941ac30152c00dc4837001ac1400d800660a483649801b200cc194a84ca6520aa54ae134834d2c506b854aa94291740801ae1c206b1452a506a041a294283428],983040),(36,[0x1a000570a04822110b840042812083402820100a130800002481c38021108260102201100a90020a002600804805264802400013000594a84ca201009228000214d200100970800402412a104a14115261002280041868b04c9309841210690082a282682054960e80c02401c2c904b04521009508270812a1c000600208905481287132029020804a141200299000a0c0204820518806854a00e154ac40300012208c0081091418120a1040004088482c0a09042820140063611181218082a049225],0),(37,[0x680015c20041108102401c2004904a25024112884002012250012a041205a0900080508000086021204402920c850a61],32)]:=⟨oz,by decide+kernel⟩
def WP:=C Bz 2 [1,4,5,11,12,13,34] 2
def S15:=(O 1 4 [0,9] (O 2 4 [0,9] (O 4 4 [0,9] (N 8 (O 9 11 [13,4,0] (O 10 11 [13,4,0] (O 12 11 [13,4,0] (N 16 (J 0) (N 48 (J 1) (J 2)))))) (N 24 (J 3) (J 4))))))
abbrev t15:=LC WP Gz Pz S15 0 0
lemma c18_0:t15 0 1:=Tc oz [[0x185c2e870b85d0b8742c2c34153a160c9c2e0e0d0a4d8625638594a970ba1d0b878342c30ab1a2c898c4c29492989492e0a29492e0d0c8c4c2e0e0d0b052b0e0a1b61c142e0d70b25534994a956360a548a0286d2280a1706e062722c152c954e2743c129c4e86c34153290c8298ca64b45c161a1a616241d01c0a1b50b0285c1aa994ca4320ad6cf90758a0286da380a1706e038700a0f094cb0124d32c048b429e8b1433ae824787af40cf458619d740a3c3d790602a594c054b2580a9647]]
lemma c18_1:t15 1 2:=Tc oz [[0xa1b48a0285c1b061618d74cc8535d33212d74cc847a0d84d349b09a742932069a4d84d349900ca8d84cb51c8d0b0c81e381436914050b83712a9c4c86264031b54b8877d93e05df64f80f229a553890c42a5b4621d4280a1b58c0285c1aba24cc1c9849236d12611e834954e26534954e2642938954e26403293201884a9a4862e68b246fa24c43e052431b3499833cb1e48dc38a88750c8d090c05095b4621d2200a1b58c0285c1ab9a4ca1b071508e610c060a4442487ce1648f06d2893a542e22e950b887c00a8ce2a60e748e89388d2622e540c887508573250da4058638d93a14e260d84724bd205137a40a1705,0x93606994e269219241a21d43130aa2928a4aa382928b8343130b8342c2a2928a524a4b828b83430b8342c14164098873870286d0240a1706b24d2a9a4e24d2a9a4e243293490c4234e2693490c68b1e21d430b834142054c8874480286d42c0a1706c84969351c8d0e0b0c96a3c1a16106c2d0b0e04090286d0240a0f0ad44182b21661228df54d89364f1e21d12e51218eb15c29d62b84b22ca54aa9c29970a6992e14d26590509949b049648e892c51e01a6538934e2641b409983b2c9146fa86c49bea1b1168552a429522424b20f984c49a83e60d1472a46449e0484ea1730701a2451d2b1b1272224445a152280,0x4a4caa534996c32934e268b6154994d2a9c4d1642c2c152a554c965385a4ca7134526c97424b61a4e26534550d0a2d254aa9c2b9878a39030d4780caa532d868b51b09968b21c1a161a160a592e168b5192e8496c34550d0a2a970a9a04c51c818587050db0e0a1706b26c0d360a9d094e2692c934aa65389a486701a4d329b0d24d361a486216858703278342c0d38994d25]]
lemma c18_2:t15 2 3:=Tc oz [[0xf0531898529252925c12925c1a18985c1a161494591318985292551312925c14945292551c1a12591898525c185c1a160610b29483b289510ed30286d0240a1706e278192c90c4880286d6300a1706e2693490c8123241e354f8178d53e03d0b169e18e414349e0b0e1545252686168586858705164b51a4d262646152743234382c2a06170d0b0e0c8c2c8c270d0d0b0b0e030c2d0b0e09892c8c2d0d0b0b0e030503070286c2b25b0d14a49707068706858546934592e261706858540c270e050d9c38142e0d11c089644519841a2221410240a1b4cc0283c2b214387407c16290249c52048744ace045359c089645,0x68582a712a2934342c2c381926018b168b258ba0a992e0d052ca496462614954704a49706829563c0d1b070f0682c5a3a0c9e0d062ca70682a70a524b8383414b51494529259189854945292551c1514945292551c1a0a9d052e82c74381a360e1305141436c38285c1b61a4aa6c0d329c4d24c0d361a49a592a994e26926018eb28c83b0a1902ec286407a16c2c0d3c0c9a4e278253c1a1a161c1a16069d0b0e064e870526c313859151c12930d0b034b26938994e85868581a7819349c4ca4c03153606994e2693299498e034aa4d329b0d24c152c934ca71349e034ca6c349300c4264e259260c9c498063cb1910,0x9a6552d85c361d0b034d258ad154a94ca6552d85c351a4d170b8342c2c54141436828285c1b85c2b859389a4b16c3415360c9d0a4d8625632952b456385d0b0c2b878342c18b4531292525c125c1a125c1a160a55181436a30285c1ac592b164b61a4ca59389a2b16a32562c96c385c1a1457201436e40285c1b072a48d426152e24d38970e8582a6a2934342c2c38192c552e2742c2c0d38970cc7070687068582a70a8b22a2928aa29343130b229342c2a34342c3819260c552e24d38970f068582a69342c38193a0c552e26c2c0d38970f]]
lemma c18_3:t15 3 4:=Tc oz [[0x42c382048b88b4850f2a21e0389853eacd09645b0c968b4449d58988bab1310fd5a214fcc4c25f9898476061c1436c38285c1ba194e258a2dc062e020481436812050b8359329c4e24312240a1b50b0285c1aca054c1b4897126d225c45a172c3c61edc9853db93097b72611e82c9e0a4d243252c9c4e243153ca983a0ca431734998380d2650d8182048c983ad02a30e8278e050da450142e0dc4b271218c90cc0fb0d28709c4461b091910eca66c0bb299b01e45e00c060a4442480ad0b9f1272a86445c691510f811a04ca1c68131872a45c29c889508e497a40a26f48142e0b772a48eac4419d58882bab1104ea1,0x82c0b180a1b3070285c1b01a3425c681308e50daa5c25b4a15036daa5c07c2115324050b8854a0144d320050b8983611e058b8177d52a03e0ac36106b03880286ce200a0f0ac24aa1902f2265c07916150d90ba902611df48b81b7912a03c9309b532612ee50a84728e071e9833db9104e2959c0926b38122d0b2592d8652c9c4d1742c2c0d3c0c9a4e278253c06934ca6c3494292d46939185a1c1616922e24d73c888744e9a9853d35309645b0d264ae52224dca4445b948887ba910a7752212eea4423b04964b61d0a29958b45c2c94cb61a2a414663130a524a524b82524b8343130b8342c2934592f068585130b,0xa1b0d054f04a64ba1d054ca43152a90c8292e2742a9e094c9742a9948629552a5548641602c6632992d251707058685633194c96928b82c3438158b241d45050db0e0a17069a59389a4ca4d2a964e2693290cb0b26c2c90cc0b49b20f061e11e6f540bcdea80f12ac552a554ac70162a558e003497433192e870187050d9c48141e157d52e11de50a8177d52e03c4ae40144dc80283c26a2624a4b824b82c382c342524a5249c38382c2c3403262524b8383438342c166050d834c497058682cc0a1b61c141e1525e0d0c974215262206d334980f2498e0d0d0b070e0d0b00cfb0d096d20540bb279301e45a1c4e8433,0x68b258ab1e0d054c970682970a928a62524a524b824a6383414ad1d058d838525050da8c0a1706e8742e1c4a9662532253832382c382c34153a1709a712a594e0b0d0548635488176a9101e44e152e8582a5c3834342c163a170aa78342c14ae1c161a0b10664aa562a568f03168b13230a8b828b8341a360e15181436a30283c2b862214ea92c239266a3c19cd4782b128b6c2c952e85c36152a8c0a1b518142e0d629a5c2a9b064b15c2a9648629552a55486112c5a2c962d251705838543c98476181436e40285c1aa554ac54ab10668b15c2710050d9e48141e158502a14fcd3c239274e4c19e9c982b12e049713,0x70aa59349c4ca54ae1c2ac6524b834342c14a828286d05050b8354b8934e25c3c1a1a160c9989494e094e0b0e0b0d054a971269c4b86c193c161a0a90c]]
lemma c18_4:t15 4 5:=Tc oz [[0x780b5c3a1709a712a592e8585526538a9562a932c94caa5d0d85c32a14372a142e0d62b8552b1b0709a69345a8e47054742c2c9329c4d34562d15a345a8b24e351a4d154ad1d058d85c30a142e0d62aa4d36134b868b49a8f068585930a142f0a141e19a1709a712a5c8e0b0d054e85c269c4a95c382c341521957ae41eaf5c43c988817931101e4570a96c152e1a160b170aa742c14ae1c161a0b10664aa54ab168f0317230b8342c1c2828286d2605078565385d0a8c0a1b518142e0d8848cc6c329b08644424aca320f040124de70245f208817ec5301e8569c08a6c30111c93ae0867ae085625]]
theorem Z0K:FBO WP 0 0:=Tz oz (Tm (Tm (Tm (Tm c18_0 c18_1) c18_2) c18_3) c18_4)
lemma k25:KOk BA GA PA [5,11,34] [(32,[0x2174c085cb02171c085b30216ac085a713066c4c19713063c085730215ac0856713056c4c15713053c4c13b1304dc4c12f],1572864),(33,[0x821bca61c247b9085e9a6422796e458b348d50200d681006771c94a91a288065e2c451043754aa6100a7a98aa18401acc200cee102089e81042f8ca422d9cacb051045b9872049b28822d9c388065a06031f4463880359c4019dc288115d02086f2b4862089e5a41006771288069944032f15494410be3144125ca2086eaa51049b28822d9cc869c345b4e094d265468795191e542339508ac95c5c5661449785115cd4e5880a7a99892849773115cd4e64518055a08029ec6540737301ad9722f1ac0386b00d1c205265f63e5428b950a1d6016384094cbea7ca84972a123c204665f4be5422b95089fb10df62170d,0xee2e2b8d4d162540737301ad96c52501675331040166e6055d2d3092ee621baaca891f2a227969c9c346aca5a5b934c24db98876b270d1ac5894843754a9880c7c8a8e31014f53254494035b100cee1654518065a08031f41cc8b300ab388053d871610308b681843b98b2a204574],0),(66,[0x598b32a6464da5323388618ca9ae2b2aaca9ae2b21965c535956535c430cc028d4658aa54c71a2c62a948e1a8cb154a98e34580d1962ad12a638b070d4658ab44a98e2c06c0b2aae26b41ad09ab2aae2196555c5356555c4360a119c2a95a2c1ac95264670aa568b01954ab119c2a9560360554d71550c1b0501919c2cd132c4a398a94670b344cb0196589919c2cb1303608da2c62a94a646d160306c0316535c564306c18065014c32a34c194b1b63534b1a30506ca8d30652c6d8d4d2c68c141ac060a18298306033050c52124d45870916c3844b61c0199497d8702560cbea3812a865f49c0952395084e5420b05,0xd08ab086b29cacaa969cd8b49cb2a6aa96b48c2d6539555935353969a9714d2d655535a96971189a5a72cb4a7362d2aa9a5acb4b62d230506d2c6b49caa9928b6c68a9a58d692da9187164b725c68698c70d68992934e5a56554b7064b4e84d692dc03285c4a2da5a9395930d6c4b694d6a6c4616d29ce8a92da5a91829a4d684d715998aae2726b8135c55700c4dc959c18060aa10d6169654d555971359316869d0cba1355565c4334b2a6aaacb8e869654d5559710d8195a5653555c7164d0cad2b3a2326c655710cb29aaae2d2b29aaae21b00c6955654d5971c98b434aab2e88c9ab2e219a5956535c716855696,0x2111c9555359565c71535946588d32546496121d1634642824249b0a011d45670916b3844b518019c2004e522a6a6b215716569615250926e622998acaaccca9acaa49132234e124dc80096a2c38487490223b0e00cd2400564b4b53525b0a96a610ca5b139a518a30093410043c4e4d4c6d48c18d38093897a4243aca111c97152d132c68956234c454b2a8860c44a0447851a32130a011d422614043a048229c861c245a48112da80066a2802729244a4350122da800a692814090e8a812092660a008ea2a2048b510225c1400cd86004e5268c006668c00564a5380e1810ae25028121d6500a6b2804b618213a28c,0x1d65552d594d90d3848b69c029a4ca890f2a223ca80672a015929ad8b2a6e2aab2c289270a22998b2b4a6acb8aad8cabd2122d26234e124da70096a36e243db888f2a019b980564a72cb62d2ca3165a6626e4a6b48c724243b9],0),(67,[0x18434358514a4c52495149514943460ca1a10d6130c31126118888aa252322b00ab0868c146051861153145291519315149b7120edc4432195004e5400b051515610d19c0c21a2a2ac2628a522a62924a5f60cbea197d230fa261f42c3e8380],0),(36,[0x1843434358465843686006a0908aa090908ab0b08809050032018434030a294981829851440a88a0848a8898c84925],0),(37,[0x34012804121412109412905],0),(38,[0x210905],24)]:=⟨oA,by decide+kernel⟩
lemma k26:KOk BB GB PB [4,5,14,17,34] [(32,[],1048576),(33,[0x1a4ce112b8449e111b8445e910f],0),(66,[0xc1b3273a896d581c70b4e805d007],0),(67,[0x60d044520b0ca51983424ad0c3],0),(36,[0x88214c808b445],0),(37,[0x88a0],0),(38,[0x88a0],0),(39,[0x88a0],0),(40,[0x0],24)]:=⟨oB,by decide+kernel⟩
lemma k27:KOk BC GC PC [4,12,17,18] [(32,[0x6417cfa7a5e6e6b6d58c5776d42e34034d00cb60c7402cd00ab60a7639b40e5d038f401cd006b6067635b40d5d034f633b40cdd032f],2359296),(33,[0xd552411ab9208979caa3931c822cee4112f35386a48226e5a271bc72411677104995bf8553f252f31ab69b0415abf744ecb4b40a253d6164144a7aa91c6d5c4c24bce24c269de8227693092f35041573654d3533913b2db736aedcda7f735cfdcd67e0aaaa4722765a5a261bc723916771c89dbd054ddc4b1a6984c7ca91c69bd4c24bce24c259e471ab6a38d574dc4a9e82ae66aaa348e46acb4b34e46ae328e471d524c269d26125e6a261bc73415736555130d9b94a9a61b371a261356e38d7371c69bc8e34bce6082ab704154fc9b169a2c3a2a3a093a08ba087a263a053a04ba047a033a02ba027831ba317a30f,0xb2dc524ecb7659e3c8559dc2ad6356d31c824cb9f3a2cfc15268c593354655e5891f9459526986a9a52a4c68d539b1f3151ae7353d61adc33374eac7fc32b7ceaa7e4c9f08f1c12559dc6cb27790a97d4c68cb236b1ab699341266ace739b572c4b3f39a7658e44e34ecb78385962698ca69335672271a765a34c5470b2c55238d5b4d4e6c7ca5892891f5472261ab69934cb8459ee112f349b03093b72089b969a92089dc9044bea7c2bc7ce8b3b85872071ab69ad896781c69d962de0e51044ecb4c5208b3a90453d5266a08b3b5044bcd16d1044bea450578e0722cee2e1997a7563f17213c6caaa061356c309672,0x1c8774f05939e9e073d2b2738a9594d6234b26bedd8fa6247d363588229f895534c54c41957a6453f1452553f9891f8c9a564234f9089bb296b299296739acfc0e534c8d2a98d3],0),(67,[0x1c060209184228843484359780c2188104b28a0d41181a8a4a08846108c8432946048240329462280130894522250d41244b0122582122a28c41148a1b42c230310c221141aa6152880c19142250c88912e0242840618e2843516c5a4306184b26220d24031230406126914199460a0c63006c0821b038e0d03061218185063018918c018906c062806d161848430624405123048c602580c50d042c406125112490ce0185202541c20a06125031818580d0340688192612286a225e108360a125895129a203],0),(36,[0x1c0602004a1a00942496868425870000d04c380402610900128b424b42121b021209082002006000201308004920042292080844485010424040a15129],0),(37,[0x894004b084a090804129],0),(38,[0x984004804121],42)]:=⟨oC,by decide+kernel⟩
def Va:=C BC 2 [4,12,17,18] 2
def S16:=(O 1 4 [0,5] (O 2 4 [0,5] (O 4 4 [0,5] (O 8 17 [0,5] (O 16 17 [0,5] (O 32 17 [0,5] (N 10 (N 20 (J 0) (N 17 (J 1) (J 2))) (J 3))))))))
abbrev t16:=LC Va GC PC S16 0 0
lemma c19:t16 0 4:=Tc oC [[0x2e114111b1553258c56384cc446d46222e1b254b18ac70c953458c5629701554111baa0887a4a5a9b1a5a9b11924954b62088bb10443d14d4658e492a664b84111b7a088b86dce358e882237759d1731d28cb1c54651f4a3267259d177a088792c29165191730624b332708c618758d122e30eb1ed664cc959a652eee3a3766990f89c4932512652d1644584914b19a3124c974194b4544951b142b22ce345d1696752f092a3619161a746f0d3a2f220a332795194bd2ce8de54643e20c7a48878afa8a8dc260e87a49b4ec9c14462e10cfacc8d86c14564e0a2b17261d87b2cca5d96651f0558658eac3267561927a1,0x16353258a5c3852d4a431a9b181c6a5b0e34cc652d4d8d2d8d48c61c6a5c0e34cd858c9c296a6c4568b153262a94b8410545cc68b153264c5c296a6c4551034cd8492652e0722361b92c70c952c58a9c0654c962c5],[0x238d63ca8c8da449d2ccb19882ca93c9a745e4d3a1f0ac6471a2964c561c6848e3268c9a38618852c658c591c68aa48a5d52446c338d191c62d093270e2d0a58c928a878a711565194bb28c8ddd6743e238e033438fb508da46a88c5d9c845ead3a1f0a4932c7351d33924c93d0a5a1c58c9529687160952d0e2c450349c338b149c54b04aea2a1e32958194599279a8a878a7161c12db0e938adb908de9a743e2388c728cc5c92549e8b3a2f459d0f85523296d0346f2a2a2e1b09c3a1f136c3a2fb61d0f85859527314b45871a2c380ce3ac321e31c0ccb0c878a6a4ac5b52561f4d4a67751927a0e495637a8ca5e0,0x647163454c54b238b1a1262a94b238b1a251c9ab8714b93138a9b1484b154a593838d162d8d4bf6349d838b193464b1a38527152c64d0e3254d163812714aa64b1a2a52c96347099c693b0924ca58ca94b238b1a0d46992b152c98aa54e0e345861038d4b61c693c0e346c358a5a2968c9a2c701953262a5a2c550546d262c94b458a9a3258a5a2c7019038d4b60f519276a08878aa9c9e1539232968c95297099848dc50445c37254d1a2970c952c68c5629701554111baa0887a49a8cb1c92549cc686174116325659d2715c6a163d2cc9398ab0ca5d58646ecd3a1f12c30e0c0668b0c32a3237132a3317],[0x6c3629224e63032c592a707191c52d163152c953458c952968b1c064a98e31527193138a9a2c410446c364a98a968b14b254d162a52d16380cc953152d16267223618546953234a98caa52d0e2c2c552a654a5a1c580ce2a52b175950f1951c52b0e2a52b01a958da8a878c1583a99a3ea64cf6552761a9a5b164e1c54b8c54b62c3262a551c68b1ee6b192a9a5b1c953152d160954d2d8d12649d80ab1a2a52e192a58d18ac52e02a0822c725192731529687163154a5a1c5824e2958a8e2958242a958a42b0b2a4e61881ac783262b0e3438c5a0532a57163622b0410358ead4267359927a106218bea646fa990f49,0xe231653557164d192a6869c552964d0cb92c58e0e38a68d8625a1a5c696865d1c3834f071c9a2c70651993168d0d3c1c6c52d0cb8a68d86c98b46869e0e352c52d0cb8b268c5a387071b152c7069a94b268a5a2c7065192c4879214cb9362a52e0d3c19726c68c952a52e0d233464e1c1c6a7069d192970654de0cb93a3258a962a52e0d22b1491b0dc8549cc6869d0cae269356557454d0d32aa52d0cae24967434d2d0cae270d26acaae8a9a1a664aa94b432b8920cd2cae2aba196a34b8928a48878c69657159d0d34995c4934b2b8a8c349c332b8b4b2d2712544110f182996934b2d26918e2d2cacb49a4550e34,0x3168d0d34b432f071c9a387069d1c196c70711993168d0d34b26865b1c1c698d1b0cab8b268a9a1a7254a5a196c707155c593462c9a3864d1a3832e4a9a2a68e0d352c54e0],[0x37134b8b153a32787069a9c918c49547844a5b893724d1a6591962b0e34349c989a5b1a5b8a962b1531a64ac561c34d871a3253726a68b0e1a6122e4b8c593434e2a970d39393a1a61228c392d945a726b28b4e4d593870cb62d2e2c5a4653ab0fceaa3e0c8549e85c52b8a9a992c7852d4d88c35714b89c54e4b171c3852d4d88c854ba2a696a46310561c54c94e31527193138a953464b0e3152c953458c54b254d16380c7acec3b10451da92a2e4ab2ab8b268d0d316471c9a32388c4dc9c9182a31c353255870e31587193438c59340ca310c3c94645d14e4d5a54b8b88c2d1829a9330f549947c1251927a10d61,0x1cf02d65a5b1692da565a5a9b16918d34acb4b52e3c196a5a6c6a5c4632d2d8b4f065a5b1a969182837126d26565c9a8e3458694d4de14b832b2e4e8b1638348cc98b46869a94b432d8c951c7164d193470d1c196a68d1c1a6a58a9c1c4664222e1b4ad3a2a7852d2b4f0a919f6ec3fdba2ff6e87a29296b86969a5c4e2c68a9e1c1a7834d2e8a918725ac9c34e270d34ae2c68a92de1c1a787069a5a91908b53637162a58a9386971a325c58d1531b8a962a5c1c7069c9a918731a5b1b8a95c52b4e471634549696f0e14bc3852b4e8a91889]]
theorem Z15:FBO Va 0 0:=Tz oC c19
lemma k28:KOk BD GD PD [4,14,17,20,34] [(32,[0x16b204aea6127a1047684117b54073406b4067],1048576),(33,[0x351b1f381eb81e7816331d3a04ba04731b3a02ba027319b3197],0),(66,[0xe3295c0681d3a1cba1c735c381b3a1aba1a735a38013358b3587],0),(67,[0xe062b8318a84a5686288aa29448c518055b094c2b0218193a18ba187a103],0),(36,[0xae04316206185b201164002310a111809100050962a520ad11402084a54081460453072ce022c812212460471430022c880c204a02a1],0),(37,[0x30218802054a001021],0),(38,[0x31c080a021],0),(39,[0xc080a021],54)]:=⟨oD,by decide+kernel⟩
lemma k29:KOk BE GE PE [4,17,20,34] [(32,[0xcaab6b32d5a9b502e9a05cb40b8ec3c340b66816ad02d3b0e8d00c9a018b4030e815cd02b5a056761b1a0153402968051d0099a012b4024e2946c528b8a50f409e6813ad0273b0b8d0069a00cb4018e802cd0055a00a7149362925c5247a0073400d68019c522d8a4571489e290ec521b8a42f],1310720),(33,[0xc32b06e560bb9c0f70ec753a572f4716c696a39473a972a90617520c1e1965d17059643861030b9840c1e18e9d2da753189974b95d3c0994960da0905dce07e86307299b04c8ce04cd86854583681c1740e07b86e369b2c5434643461c705ce381ee17169657169644d19150d0c81c1740e07b80e6cb19150c64ce3288185ca2060f0c70701ca4b06d0482e71c0fd08c8c7070d01ce87028b06d0382e81c0fb0a34aa2da2c9d162e8b0f4383a2a9d152e8a8f4343a299d14ae8a4f432336899b42cda0f44d3a265d131e858744b3a255d129e85466c9336459b21e88e7446ba233d098cd8a66c4b36239b0ccd8566c27,0x7787630b8361030b8342b6972e86c369d4f0703a74365958372b05e5607b85e2f11a8d5d207f0715e2357381fc08d26bc5e28d26ac5c3630c36a4183c2a3565b4dc470691a189b69b8a34313548307865c49a82c1b7481fc165862695370dcc30db1060f0a729349bc04d26f00d47068706b82cba58646a37811a4dd046f0680d6],0),(67,[0xd14c82148b610c9030862848104c300a4a0196142920c90802285185408b000d309160882450a22b0c011608605260440d14d154285c0c24286214528506d05821840158014e106529c384601b018a30810ac05491050c6048284281a088b0062410aa0841815218140300d04c11830d05626932a8185424083000ca085204522b4184608a618230cc03180c524c088628a0cc0a071063022c042c29868583818a08a6a2c9d0855c2a5708c54b801540940c602a451c3850660b00a0ca0c01828609080945086605030482c4185340302ac0a063024282526212090aa142e4054c32182a449225a209d102e880f4203,0x341a21b0835c2402140e06870342e1d0855c20d20d858283014106836414261d090600850381a17085685c20d0ad0b84d221c486624d3800d52b058066051305040301a582801a0d9206b0642418312a130856834938c834496a2a9329941a0d70995c22952b841aa5708a50241b083452c5d00c200c70e1053841a0d62860354a0cc52052b8460520d14a068b61068a6414261e0d00c0c7088742e106860354a14c5528c384520dc2d0b00c068a64142180d14a06c2],0),(36,[0x3401c20d04814001a0d70840240ae1048141a010081208840000804221068870342e1108344210090288442090280400841a81208240a05a0816400b4106800240b00a13083401c22900068a5426100428a542450030a148a001009708103452a10850824010a01000940904c20080410690600822930a0104128104d058205000818802840a8100048042a449225],0),(37,[0x481400120502a048221001088412050002a0400820902a84c2000061002280024001281208010412c140a849225],20)]:=⟨oE,by decide+kernel⟩
def Vp:=C BE 2 [4,17,20,34] 2
def S17:=(O 1 4 [0,5] (O 2 4 [0,5] (O 4 4 [0,5] (O 8 20 [5,1] (O 9 20 [0,5] (O 10 20 [0,5] (O 12 20 [0,5] (O 16 20 [5,1] (O 17 20 [0,5] (O 18 20 [0,5] (O 20 20 [0,5] (O 32 20 [5,1] (O 33 20 [0,5] (O 34 20 [0,5] (O 36 20 [0,5] (O 64 20 [5,1] (O 65 20 [0,5] (O 66 20 [0,5] (O 68 20 [0,5] (N 25 (N 42 (J 0) (J 1)) (J 2)))))))))))))))))))))
abbrev t17:=LC Vp GE PE S17 0 0
lemma c20:t17 0 3:=Tc oE [[0xc28030360500352605052301c05036003605003523449540301b02802b001b0a401a412a424831924252491898c033801a428131414a5019914380e01b00c28019907018324a9068a8187018e1881a43830118b0c3028240199241896242524a1a3128186818a81a403240e240b2407241301a4161828282401a91a22bc1a08d24c8c49414180d200c152055250cc0140cc1280c152124d00cc0c5240cd1900cc0b1280cd00cc5880d20c10c0c940c580c380d18c098140d28140d28d00c6060c019800d5885032c03063041a4161930aa2d1900c06e006c20a6834854e20d45068ac3035254a692686056003682c198,0x5050330256251418298071892b11330a921562b0432868580368583003613051305203431c49b490616062a830d418b218a00ca43815066038c8060332310d2303150603051a060305481a0348060530480530433006050362034830622c03304862152630684816253006030d052c610348302562611c1a640b24d061a8315419802a0cc071c0a0836c30d2145a4e04815624361505a0d20dc00c2dc00d400c980c380d201861e0060ca40c06c016c00c06a0a00c8660b0706162306016033062613060150360503050503016280d50705028285060286050300505037013520351031630035025050350606050302,0x3070150d260e184194019802ac1c05906d0164a2a1c1a600c06600a602cb0860331],[0x30c070c0c180303300b182811ac019804d60e04a2c2a1c380c34b0700d061c0b58380312870b0a830e06830281b202c180c1438340d240cc46818140d206815200c18c0c015204c0d20c1900cc1212470c00d212454c00d208c582cc0180c14714454c0684c38342c181814c00c0d900cc0714189901ce00c620a9006c8506242a411b21804dc4c84720d46831358032402b20a8e01a4180d26120159070541520c02d8c90c48c06e0068a0c460c2690c8904c06903806a01ca00ce016c0a006900a0c06380ac8620690c02c0690a04a0690e0c02a0690e04626622c1a92835006054845a982d4a901c83480d5821aa1,0x1c0305297002b005a2d52e405600e41833006b6019c05980140c1591805414381835a116e854b0c2d52e86314ba18ac0e00aa2c81a92a3742c070c03342981838c0c1605818c184c418c144c019a1448d600cb0c2a2268e6806063013709311b40c019603584194418c1402d620c601c4c46d1060b4b05ac0194019404dc01660b0c21c1a600c60a216b0600cc0160c60c0a060a03834b070066830583025301530061c30580d0b58342c02830298308583029828b403029806b0a82c03029806a8a83001a1940194181814038c0198058c08d0cc0268e301c061a43180e05ac019c03470140d9262e05160605030581,0x3007218140d0c0a1c9a4330030d23980140dd0e060686c07215a106e8428726970854e3a10ac83870b8473890c0a380ad0c2340c0a3870b8710182819c24c58558018e1c4c8168347269348374215a1c4851858600b53219618544184d0c16b1061345b80c419807069160cb00ac2a20c0ac0068b700d20d9230069a630301a48298a88e312a55285],[0x1e00d06b842a1570a35c25516e8742e10ae842ae106857402ae10ae00b42ba1061ac34551b61168d42a0dc0600a8368341608b41b20c0151aa542b4015c0060ac81346a1560062ac354261]]
theorem Z1k:FBO Vp 0 0:=Tz oE c20
lemma k30:KOk BF GF PF [4,5,17,18,22,24] [(32,[],1179648),(33,[0x87b87786f],0),(66,[0x89b89781388f80b807],0),(67,[0x440ce20565843],0),(36,[0x21258a3],0),(37,[0x125],0),(38,[0x0],0),(39,[0x0],0),(40,[0x0],0),(41,[],18)]:=⟨oF,by decide+kernel⟩
end UCC
namespace UP
open Finset UnionClosed UC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
def mkWf (ms:LF) (ws:LN) (wo:Nat) (a:Fin 12):Nat:=
 match Z3N ms a with
 | none=>wo
 | some i=>ws.getD i 0
lemma Z1y (ms:LF) (ws:LN) (wo:Nat) {a:Fin 12} (ha:a∉ms):
 mkWf ms ws wo a=wo:=by
 rw[mkWf,(Xw ms a).mpr ha]
lemma Z3d (ms:LF) (hn:ms.Nodup) (ws:LN) (hlen:ws.length=ms.length)
 (wo:Nat):ms.map (mkWf ms ws wo)=ws:=by
 apply List.ext_getElem (by simp[hlen]);intro i h1 h2
 have v0:i < ms.length:=by simpa using h1
 have v1:i < ws.length:=by simpa[hlen] using v0
 simp only[ql,mkWf,Q7 ms hn i v0];simp[List.getD_eq_getElem?_getD,v1]
lemma Zy (f:WF):
 ∀ (l:LF),l.Nodup->∑ a∈l.toFinset,f a=(l.map f).sum
 | [],_=>by simp
 | x :: xs,hnd=>by
  rw[q4] at hnd
  have hx:x∉xs.toFinset:=by simpa[qM] using hnd.1
  simp only[List.toFinset_cons,sum_insert hx,List.map_cons,List.sum_cons];rw[Zy f xs hnd.2]
lemma Z4n (ms:LF) (hn:ms.Nodup) (ws:LN) (hlen:ws.length=ms.length)
 (wo:Nat):(∑ a:Fin 12,mkWf ms ws wo a)=ws.sum+(12-ms.length)*wo:=by
 have v0:ms.toFinset.card=ms.length:=qT hn
 have v1:ms.toFinsetᶜ.card=12-ms.length:=by rw[qu,qCf,v0]
 have v4:Disjoint ms.toFinset ms.toFinsetᶜ:=disjoint_compl_right
 have v3:ms.toFinset∪ms.toFinsetᶜ=univ:=by
  ext x;simp
 rw[← v3,sum_union v4]
 have v5:∑ a∈ms.toFinset,mkWf ms ws wo a=ws.sum:=by rw[Zy (mkWf ms ws wo) ms hn,Z3d ms hn ws hlen wo]
 have v6:∑ a∈ms.toFinsetᶜ,mkWf ms ws wo a=(12-ms.length)*wo:=by
  have v2:∑ a∈ms.toFinsetᶜ,mkWf ms ws wo a=∑ _a∈ms.toFinsetᶜ,wo:=
   qh rfl (fun a ha=>Z1y ms ws wo (fun hm=>
    (mem_compl.mp ha) (qM.mpr hm)))
  rw[v2,sum_const,smul_eq_mul,v1]
 rw[v5,v6]
lemma VD (ms:LF) (wf:WF) (wo:Nat)
 (hwo:∀ a∉ms,wf a=wo) (X:SF):
 (∑ i∈X,wf i)=(X \ ms.toFinset).card*wo+∑ i∈X∩ms.toFinset,wf i:=by
 have v0:X=(X \ ms.toFinset)∪(X∩ms.toFinset):=(qSu X ms.toFinset).symm
 conv_lhs=>rw[v0]
 rw[sum_union (disjoint_sdiff_inter X ms.toFinset)];congr 1;have v1:∑ i∈X \ ms.toFinset,wf i=∑ _i∈X \ ms.toFinset,wo:=
  qh rfl (fun i hi=>hwo i (fun hm=>(qSd.mp hi).2 (qM.mpr hm)))
 rw[v1,sum_const,smul_eq_mul]
lemma ZR (F:SS) (ms:LF)
 (wf:WF) (wo W:Nat) (hwo:∀ a∉ms,wf a=wo):
 (∑ X∈F,(2*((∑ i∈X,wf i:Nat):Int)-(W:Int)))=
  ∑ K∈ms.toFinsetᶜ.powerset,∑ A∈pF F ms.toFinset K,
   (2*((K.card*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)):=by
 have v1:∀ X∈F,X \ ms.toFinset∈ms.toFinsetᶜ.powerset:=fun X _=>
  q7.mpr (fun i hi=>mem_compl.mpr (qSd.mp hi).2)
 rw[show (∑ X∈F,(2*((∑ i∈X,wf i:Nat):Int)-(W:Int)))=
  ∑ X∈F,(2*(((X \ ms.toFinset).card*wo+∑ i∈X∩ms.toFinset,wf i:Nat):Int)-
   (W:Int)) from qh rfl (fun X _=>by rw[VD ms wf wo hwo X])]
 rw[← qj v1];apply qh rfl;intro K _;have v0:Set.InjOn (fun X:SF=>X∩ms.toFinset)
  (F.filter (fun X=>X \ ms.toFinset=K):Set (SF)):=by
  intro X₁ hX₁ X₂ hX₂ heq;dsimp only at heq;have hK₁:X₁ \ ms.toFinset=K:=(qF.mp hX₁).2;have hK₂:X₂ \ ms.toFinset=K:=(qF.mp hX₂).2
  calc X₁=(X₁ \ ms.toFinset)∪(X₁∩ms.toFinset):=(qSu X₁ _).symm
   _=K∪(X₂∩ms.toFinset):=by rw[hK₁,heq]
   _=(X₂ \ ms.toFinset)∪(X₂∩ms.toFinset):=by rw[hK₂]
   _=X₂:=qSu X₂ _
 dsimp[pF];rw[sum_image v0];exact qh rfl (fun X hX=>by rw[(qF.mp hX).2])
lemma fIS (F:SS) (w:WF)
 (hsh:(0:Int)≤ ∑ X∈F,(2*((∑ i∈X,w i:Nat):Int)-((∑ i,w i:Nat):Int))):
 F.card*(∑ i,w i)≤ 2*(∑ X∈F,∑ i∈X,w i):=by
 have v0:(∑ X∈F,(2*((∑ i∈X,w i:Nat):Int)-((∑ i,w i:Nat):Int)))=
  2*((∑ X∈F,∑ i∈X,w i:Nat):Int)-((F.card*(∑ i,w i):Nat):Int):=by
  rw[sum_sub_distrib,← mul_sum];simp[sum_const,Nat.cast_sum,Nat.cast_mul]
 rw[v0] at hsh;omega
lemma mPF {F:SS} {M X:SF} (hXF:X∈F):
 X∩M∈pF F M (X \ M):=
 qI.mpr ⟨X,qF.mpr ⟨hXF,rfl⟩,rfl⟩
lemma Z4 {F:SS} (h0:∅∈F) (M:SF):
 ∅∈pF F M ∅:=by
 simpa using mPF h0 (M:=M)
lemma Z2 {F:SS} {M K:SF}
 (hK:K∈F) (hKM:K⊆Mᶜ):∅∈pF F M K:=by
 have v0:Disjoint K M:=disjoint_left.mpr (fun a haK haM=>(mem_compl.mp (hKM haK)) haM);have h1:K \ M=K:=sdiff_eq_left.mpr v0;have h2:K∩M=∅:=disjoint_iff_inter_eq_empty.mp v0;simpa[h1,h2] using mPF hK (M:=M)
lemma Z6 {F:SS} (huniv:univ∈F)
 (M:SF):M∈pF F M Mᶜ:=by
 have h1:(univ:SF)\ M=Mᶜ:=by ext x;simp
 have h2:(univ:SF)∩M=M:=univ_inter M;simpa[h1,h2] using mPF huniv (M:=M)
lemma XV {cf:Cfg} {tP tN:Nat}
 (hok:VW cf tP tN)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=cf.r)
 (hwl:cf.ws.length=cf.r)
 {F:SS} (huc:iUC F)
 (hlow:cf.mS≠0->∀ X∈F,X.Nonempty->cf.mS≤ X.card)
 (jC:∀ t∈cf.tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈cf.gS,Z3L ms g∈F)
 {K:SF} (hK:K⊆ms.toFinsetᶜ) (hk:K.card=cf.k)
 (hcp:cf.uC≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤
   (if cf.uC=2 then 3 else 2))
 (hbot:cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈pF F ms.toFinset K)
 (htop:cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈pF F ms.toFinset K)
 (hno0:cf.fN=true->∅∉pF F ms.toFinset K):
 (tP:Int)-(tN:Int)≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*cf.wo+∑ i∈A,mkWf ms cf.ws cf.wo i:Nat):Int)-
   (cf.W:Int)):=by
 let wf:=mkWf ms cf.ws cf.wo
 have v0:(ms++K.toList).Nodup:=by
  rw[qV];refine ⟨hn,K.nodup_toList,fun a ha b hb heq=>?_⟩;subst heq;exact (mem_compl.mp (hK (qp.mp hb))) (qM.mpr ha)
 have v1:K.toList.toFinset=K:=by ext x;simp
 have v2:Z3Z cf ms K.toList wf F (pF F ms.toFinset K):=by
  refine ⟨v0,hr,?_,?_,huc,hlow,jC,fun _=>hgF,?_,?_,?_,?_,?_⟩
  · rw[q3,hk]
  · exact (Z3d ms hn cf.ws (hr ▸ hwl) cf.wo).symm
  · simp
  · intro g hg A hA;exact projFiber_op huc (hgF g hg) (Yg ms g) K A hA
  · intro hms A hA
    obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;by_cases hXe:X=∅
    · subst hXe;left
      have v4:K=∅:=by simpa using hXK.symm
      exact ⟨by rw[← hk,v4,card_empty],by simp⟩
    · right
      have hcardX:X.card=K.card+(X∩ms.toFinset).card:=by
       have h1:=(qSu X ms.toFinset).symm;have h2:=disjoint_sdiff_inter X ms.toFinset
       calc X.card=((X \ ms.toFinset)∪(X∩ms.toFinset)).card:=congrArg card h1
        _=(X \ ms.toFinset).card+(X∩ms.toFinset).card:=qCu h2
        _=K.card+(X∩ms.toFinset).card:=by rw[hXK]
      have:=hlow hms X hXF (qNe.mpr hXe);omega
  · simpa[v1] using hcp
  · exact hno0
 have v3:=hok ms K.toList wf F (pF F ms.toFinset K)
  v2 hbot (by simpa[v1] using htop)
 simpa[hk] using v3
lemma ZD {F:SS} {M:SF}
 (hFM:∀ A∈F,A⊆M):pF F M ∅=F:=by
 ext A;simp only[pF,qI,qF];constructor
 · rintro ⟨X,⟨hXF,_⟩,rfl⟩
   rwa[inter_eq_left.mpr (hFM X hXF)]
 · intro hAF;refine ⟨A,⟨hAF,qi.mpr (hFM A hAF)⟩,inter_eq_left.mpr (hFM A hAF)⟩
lemma VE {cf:Cfg} (hok:VW cf 0 0)
 (hm0:cf.mS=0) (hk0:cf.k=0) (ht:cf.tg=[]) (huc0:cf.uC=0)
 (hfne:cf.fN=false) (hwo0:cf.wo=0)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=cf.r)
 (hwl:cf.ws.length=cf.r)
 {F:SS} (huc:iUC F)
 (hgF:∀ g∈cf.gS,Z3L ms g∈F)
 (K:SF):
 (0:Int)≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*cf.wo+∑ i∈A,mkWf ms cf.ws cf.wo i:Nat):Int)-
   (cf.W:Int)):=by
 let wf:=mkWf ms cf.ws cf.wo;let FK:=pF F ms.toFinset K;have v3:iUC FK:=fun A hA B hB=>by
  obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨Y,hYf,rfl⟩:=qI.mp hB;obtain ⟨hXF,hXK⟩:=qF.mp hXf;obtain ⟨hYF,hYK⟩:=qF.mp hYf;refine qI.mpr ⟨X∪Y,qF.mpr ⟨huc X hXF Y hYF,?_⟩,?_⟩
  · rw[union_sdiff_distrib,hXK,hYK,union_idempotent]
  · exact qq X Y ms.toFinset
 have v1:(ms++([]:LF)).Nodup:=by simpa using hn
 have v2:∀ A∈FK,A⊆ms.toFinset:=pFS F ms.toFinset K
 have v4:Z3Z cf ms [] wf FK FK:=by
  refine ⟨v1,hr,?_,?_,v3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp[hk0]
  · exact (Z3d ms hn cf.ws (hr ▸ hwl) cf.wo).symm
  · intro hms;exact False.elim (hms hm0)
  · intro t htm;rw[ht] at htm;simp at htm
  · intro hms;exact False.elim (hms hm0)
  · simp only[List.toFinset_nil];exact (ZD v2).symm
  · intro g hg A hA;exact projFiber_op huc (hgF g hg) (Yg ms g) K A hA
  · intro hms;exact False.elim (hms hm0)
  · intro hu;exact False.elim (hu huc0)
  · intro hf;rw[hfne] at hf;simp at hf
 have v0:=hok ms [] wf FK FK v4
  (fun hms=>False.elim (hms hm0)) (fun hms=>False.elim (hms hm0))
 dsimp only[FK,wf] at v0;simp only[CharP.cast_eq_zero,sub_zero,hwo0,mul_zero,zero_add] at v0 ⊢;exact v0
lemma ZS {F:SS} {M K A:SF}
 (hA:A∈pF F M K):A∪K∈F:=by
 obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf
 have v0:(X∩M)∪K=X:=by rw[← hXK,union_comm,qSu]
 rwa[v0]
lemma Zd {α:Type*} [DecidableEq α] {S:Finset α} (h3:3≤ S.card):
 ∃ x y z,x∈S∧y∈S∧z∈S∧x≠y∧x≠z∧y≠z:=by
 obtain ⟨T,hTS,hTc⟩:=exists_subset_card_eq h3;have hnd:=T.nodup_toList
 have v0:T.toList.length=3:=by rw[q3,hTc]
 rcases hL:T.toList with _|⟨x,_|⟨y,_|⟨z,_|_⟩⟩⟩<;>simp[hL] at v0
 rw[hL] at hnd;simp only[q4,qC,qNm,qs,not_or,
  not_false_eq_true,List.nodup_nil,and_true] at hnd
 refine ⟨x,y,z,hTS (qp.mp (hL ▸ qG)),
  hTS (qp.mp (hL ▸ by simp)),hTS (qp.mp (hL ▸ by simp)),
  hnd.1.1,hnd.1.2,hnd.2⟩
lemma Zq {α:Type*} [DecidableEq α] {S:Finset α} (h4:4≤ S.card):
 ∃ x y z w,x∈S∧y∈S∧z∈S∧w∈S∧
  x≠y∧x≠z∧x≠w∧y≠z∧y≠w∧z≠w:=by
 obtain ⟨T,hTS,hTc⟩:=exists_subset_card_eq h4;have hnd:=T.nodup_toList
 have v0:T.toList.length=4:=by rw[q3,hTc]
 rcases hL:T.toList with _|⟨x,_|⟨y,_|⟨z,_|⟨w,_|_⟩⟩⟩⟩<;>simp[hL] at v0
 rw[hL] at hnd;simp only[q4,qC,qNm,qs,not_or,
  not_false_eq_true,List.nodup_nil,and_true] at hnd
 refine ⟨x,y,z,w,hTS (qp.mp (hL ▸ qG)),
  hTS (qp.mp (hL ▸ by simp)),hTS (qp.mp (hL ▸ by simp)),
  hTS (qp.mp (hL ▸ by simp)),
  hnd.1.1,hnd.1.2.1,hnd.1.2.2,hnd.2.1.1,hnd.2.1.2,hnd.2.2⟩
lemma Xi {F:SS} (hq3:¬ Z5g F)
 {M K:SF} (hK:K⊆Mᶜ) (hk2:K.card=2):
 ((pF F M K).filter (fun A=>A.card=1)).card≤ 2:=by
 by_contra hgt;obtain ⟨A1,A2,A3,h1,h2,h3,h12,h13,h23⟩:=
  Zd (S:=(pF F M K).filter (fun A=>A.card=1)) (by omega)
 obtain ⟨h1p,h1c⟩:=qF.mp h1;obtain ⟨h2p,h2c⟩:=qF.mp h2;obtain ⟨h3p,h3c⟩:=qF.mp h3;obtain ⟨x1,rfl⟩:=qC1.mp h1c;obtain ⟨x2,rfl⟩:=qC1.mp h2c;obtain ⟨x3,rfl⟩:=qC1.mp h3c;have v7:x1≠x2:=fun h=>h12 (by rw[h]);have v2:x1≠x3:=fun h=>h13 (by rw[h]);have v3:x2≠x3:=fun h=>h23 (by rw[h]);have hm1:x1∈M:=(pFS F M K _ h1p) (qMs _);have hm2:x2∈M:=(pFS F M K _ h2p) (qMs _);have hm3:x3∈M:=(pFS F M K _ h3p) (qMs _);have v0:x1∉K:=fun h=>(mem_compl.mp (hK h)) hm1;have v1:x2∉K:=fun h=>(mem_compl.mp (hK h)) hm2;have v5:x3∉K:=fun h=>(mem_compl.mp (hK h)) hm3
 have hX1:insert x1 K∈F:=by simpa[singleton_union] using ZS h1p
 have hX2:insert x2 K∈F:=by simpa[singleton_union] using ZS h2p
 have hX3:insert x3 K∈F:=by simpa[singleton_union] using ZS h3p
 have hc1:(insert x1 K).card=3:=by rw[card_insert_of_notMem v0,hk2]
 have hc2:(insert x2 K).card=3:=by rw[card_insert_of_notMem v1,hk2]
 have hc3:(insert x3 K).card=3:=by rw[card_insert_of_notMem v5,hk2]
 have v8:insert x1 K≠insert x2 K:=fun heq=>v0 (by
  have:=mem_insert_self x1 K;rw[heq] at this;exact (qo.mp this).resolve_left v7)
 have v9:insert x1 K≠insert x3 K:=fun heq=>v0 (by
  have:=mem_insert_self x1 K;rw[heq] at this;exact (qo.mp this).resolve_left v2)
 have v4:insert x2 K≠insert x3 K:=fun heq=>v1 (by
  have:=mem_insert_self x2 K;rw[heq] at this;exact (qo.mp this).resolve_left v3)
 have hu:(insert x1 K∪insert x2 K∪insert x3 K).card≤ 5:=by
  have v6:insert x1 K∪insert x2 K∪insert x3 K⊆insert x1 (insert x2 (insert x3 K)):=by
   intro a ha;simp only[mem_union,qo] at ha ⊢;tauto
  have hc:=(qL v6).trans (card_insert_le _ _);have hc':=hc.trans (Nat.add_le_add_right (card_insert_le _ _) 1);have hc'':=hc'.trans (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1);omega
 exact hq3 ⟨_,hX1,_,hX2,_,hX3,v8,v9,v4,hc1,hc2,hc3,hu⟩
lemma YA {F:SS} (hf12:uN 12 F)
 {M K:SF} (hK:K⊆Mᶜ) (hk3:K.card=3):
 ((pF F M K).filter (fun A=>A.card=1)).card≤ 2:=by
 by_contra hgt;obtain ⟨A1,A2,A3,h1,h2,h3,h12,h13,h23⟩:=
  Zd (S:=(pF F M K).filter (fun A=>A.card=1)) (by omega)
 obtain ⟨h1p,h1c⟩:=qF.mp h1;obtain ⟨h2p,h2c⟩:=qF.mp h2;obtain ⟨h3p,h3c⟩:=qF.mp h3;obtain ⟨x1,rfl⟩:=qC1.mp h1c;obtain ⟨x2,rfl⟩:=qC1.mp h2c;obtain ⟨x3,rfl⟩:=qC1.mp h3c;have hm1:x1∈M:=(pFS F M K _ h1p) (qMs _);have hm2:x2∈M:=(pFS F M K _ h2p) (qMs _);have hm3:x3∈M:=(pFS F M K _ h3p) (qMs _);rcases hKL:K.toList with _|⟨k0,_|⟨k1,_|⟨k2,_|_⟩⟩⟩
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 swap
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 have v3:=K.nodup_toList;rw[hKL] at v3;have v2:∀ z∈[k0,k1,k2],z∈K:=fun z hz=>qp.mp (hKL ▸ hz);have v8:x1≠x2:=fun h=>h12 (by rw[h]);have v7:x1≠x3:=fun h=>h13 (by rw[h]);have v4:x2≠x3:=fun h=>h23 (by rw[h]);let ms':=[k0,k1,k2,x1,x2,x3]
 have v5:ms'.Nodup:=by
   rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,qV];refine ⟨v3,by simp[v8,v7,v4],fun a ha b hb v0=>?_⟩;subst v0;have v9:a∈K:=v2 a ha
   have hbM:a∈M:=by
    simp only[qC,qNm,qs] at hb
    rcases hb with rfl|rfl|rfl<;>assumption
   exact (mem_compl.mp (hK v9)) hbM
 have v6:({k0,k1,k2}:SF)=K:=by
   ext a;simp only[qo,qb];have:=qp (a:=a) (s:=K);rw[hKL] at this;simpa[qC] using this
 have v1:∀ n:Nat,n % 8=7->Z3L [k0,k1,k2] n=K:=by
   intro n hn7
   have h1:n % 2=1:=by omega
   have h2:(n/2)% 2=1:=by omega
   have h3:(n/2/2)% 2=1:=by omega
   simp only[Z3L,h1,h2,h3,↓reduceIte];simpa[Z3L] using v6
 apply hf12 ⟨by decide,ms',v5,by simp[ms',Z4Y],fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;rcases hg with rfl|rfl|rfl
 · have v0:Z3L ms' 15={x1}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,Yh,v1 15 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h1p
 · have v0:Z3L ms' 23={x2}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,Yh,v1 23 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h2p
 · have v0:Z3L ms' 39={x3}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,Yh,v1 39 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h3p
lemma Xj {F:SS} (hf8:uN 8 F)
 {M K:SF} (hK:K⊆Mᶜ) (hk3:K.card=3):
 ((pF F M K).filter (fun A=>A.card=1)).card≤ 3:=by
 by_contra hgt;obtain ⟨A1,A2,A3,A4,h1,h2,h3,h4,h12,h13,h14,h23,h24,h34⟩:=
  Zq (S:=(pF F M K).filter (fun A=>A.card=1)) (by omega)
 obtain ⟨h1p,h1c⟩:=qF.mp h1;obtain ⟨h2p,h2c⟩:=qF.mp h2;obtain ⟨h3p,h3c⟩:=qF.mp h3;obtain ⟨h4p,h4c⟩:=qF.mp h4;obtain ⟨x1,rfl⟩:=qC1.mp h1c;obtain ⟨x2,rfl⟩:=qC1.mp h2c;obtain ⟨x3,rfl⟩:=qC1.mp h3c;obtain ⟨x4,rfl⟩:=qC1.mp h4c;have hm1:x1∈M:=(pFS F M K _ h1p) (qMs _);have hm2:x2∈M:=(pFS F M K _ h2p) (qMs _);have hm3:x3∈M:=(pFS F M K _ h3p) (qMs _);have hm4:x4∈M:=(pFS F M K _ h4p) (qMs _);rcases hKL:K.toList with _|⟨k0,_|⟨k1,_|⟨k2,_|_⟩⟩⟩
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 swap
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 have v3:=K.nodup_toList;rw[hKL] at v3;have v2:∀ z∈[k0,k1,k2],z∈K:=fun z hz=>qp.mp (hKL ▸ hz);have v11:x1≠x2:=fun h=>h12 (by rw[h]);have v10:x1≠x3:=fun h=>h13 (by rw[h]);have v8:x1≠x4:=fun h=>h14 (by rw[h]);have v6:x2≠x3:=fun h=>h23 (by rw[h]);have v4:x2≠x4:=fun h=>h24 (by rw[h]);have v5:x3≠x4:=fun h=>h34 (by rw[h]);let ms':=[k0,k1,k2,x1,x2,x3,x4]
 have v7:ms'.Nodup:=by
   rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,qV];refine ⟨v3,by simp[v11,v10,v8,v6,v4,v5],fun a ha b hb v0=>?_⟩;subst v0;have haK:a∈K:=v2 a ha
   have hbM:a∈M:=by
    simp only[qC,qNm,qs] at hb
    rcases hb with rfl|rfl|rfl|rfl<;>assumption
   exact (mem_compl.mp (hK haK)) hbM
 have v9:({k0,k1,k2}:SF)=K:=by
   ext a;simp only[qo,qb];have:=qp (a:=a) (s:=K);rw[hKL] at this;simpa[qC] using this
 have v1:∀ n:Nat,n % 8=7->Z3L [k0,k1,k2] n=K:=by
   intro n hn7
   have h1:n % 2=1:=by omega
   have h2:(n/2)% 2=1:=by omega
   have h3:(n/2/2)% 2=1:=by omega
   simp only[Z3L,h1,h2,h3,↓reduceIte];simpa[Z3L] using v9
 apply hf8 ⟨by decide,ms',v7,by simp[ms',Z4Y],fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;rcases hg with rfl|rfl|rfl|rfl
 · have v0:Z3L ms' 15={x1}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 15 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h1p
 · have v0:Z3L ms' 23={x2}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 23 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h2p
 · have v0:Z3L ms' 39={x3}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 39 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h3p
 · have v0:Z3L ms' 71={x4}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 71 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h4p
end UP
namespace UP
open Finset UnionClosed UC UCC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
lemma YB {cf:Cfg} (hok:VW cf 0 0)
 (hm0:cf.mS=0) (hk0:cf.k=0) (ht:cf.tg=[]) (huc0:cf.uC=0)
 (hfne:cf.fN=false) (hwo0:cf.wo=0)
 (hwl:cf.ws.length=cf.r) (hW_pos:0 < cf.W)
 (hW_sum:cf.ws.sum=cf.W)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=cf.r)
 {F:SS} (huc:iUC F)
 (hgF:∀ g∈cf.gS,Z3L ms g∈F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let wf:=mkWf ms cf.ws 0
 have hsum:(∑ i:Fin 12,wf i)=cf.W:=by
  have:=Z4n ms hn cf.ws (hr ▸ hwl) 0;simpa[wf,hW_sum] using this
 refine ⟨wf,hW_pos.trans_eq hsum.symm,fIS F wf ?_⟩;have v0:∀ a∉ms,wf a=0:=fun a ha=>Z1y ms cf.ws 0 ha;rw[hsum,ZR F ms wf 0 cf.W v0];apply sum_nonneg;intro K _;have v1:=VE hok hm0 hk0 ht huc0 hfne hwo0 hn hr hwl huc hgF K;simpa[hwo0] using v1
lemma YC {cf:Cfg} (hok:VW cf 0 0)
 (hm0:cf.mS=0) (hk0:cf.k=0) (ht:cf.tg=[]) (huc0:cf.uC=0)
 (hfne:cf.fN=false) (hwo0:cf.wo=0)
 (hwl:cf.ws.length=cf.r) (hW_pos:0 < cf.W)
 (hW_sum:cf.ws.sum=cf.W)
 {F:SS} (huc:iUC F)
 {ms0:LF} (hn0:ms0.Nodup) (hr0:ms0.length=cf.r)
 {p:LN} (hpLen:p.length=cf.r) (hpNd:p.Nodup) (hpLt:∀ j∈p,j < cf.r)
 (hgF:∀ g∈cf.gS,Z3L ms0 (Z1J p g)∈F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let ms:=p.map (fun j=>ms0.getD j 0);have v0:∀ j∈p,j < ms0.length:=fun j hj=>hr0 ▸ hpLt j hj
 have hn:ms.Nodup:=by
  rw[qN];intro a b hab
  have ha:a.val < p.length:=by simpa[ms] using a.isLt
  have hb:b.val < p.length:=by simpa[ms] using b.isLt
  have v2:p[a.val]< ms0.length:=v0 _ (qd ha);have v1:p[b.val]< ms0.length:=v0 _ (qd hb);simp only[ms,ql,List.getD_eq_getElem?_getD,
   List.getElem?_eq_getElem v2,List.getElem?_eq_getElem v1,qt] at hab
  have v3:p[a.val]=p[b.val]:=
   Fin.val_eq_of_eq ((qN.mp hn0)
    (a₁:=⟨p[a.val],v2⟩) (a₂:=⟨p[b.val],v1⟩) hab)
  exact Fin.ext (congrArg (Fin.val:Fin p.length->Nat) ((qN.mp hpNd)
   (a₁:=⟨a.val,ha⟩) (a₂:=⟨b.val,hb⟩) v3))
 have hr:ms.length=cf.r:=by simp[ms,hpLen]
 refine YB hok hm0 hk0 ht huc0 hfne hwo0 hwl hW_pos hW_sum hn hr huc ?_;intro g hgg;rw[show ms=p.map (fun j=>ms0.getD j 0) from rfl,Zu ms0 p v0 g];exact hgF g hgg
def Z4o:List (LN):=
 let s:=[0,1,2,3]
 s.flatMap fun a=>(s.erase a).flatMap fun b=>
 ((s.erase a).erase b).flatMap fun c=>
 (((s.erase a).erase b).erase c).map fun d=>[a,b,c,d]
def Z4p:List (LN):=
 let s:=[0,1,2,3,4]
 s.flatMap fun a=>(s.erase a).flatMap fun b=>
 ((s.erase a).erase b).flatMap fun c=>
 (((s.erase a).erase b).erase c).flatMap fun d=>
 ((((s.erase a).erase b).erase c).erase d).map fun e=>[a,b,c,d,e]
def Xk (pS:List (LN)) (r:Nat) (gs ws:LN):Option (LN):=
 pS.find? (fun p=>p.length==r&&p.Nodup&&p.all (· < r)&&
  gs.all (fun g=>ws.contains (Z1J p g)))
def Z3e (m0 m1 m2:Nat):Nat × LN:=
 let ws:=[m0,m1,m2]
 match Xk Z4p 5 [7,11,19] ws with
 | some p=>(1,p)
 | none=>
  match Xk Z4p 5 [7,11,21] ws with
  | some p=>(2,p)
  | none=>
   match Xk Z4p 5 [7,11,28] ws with
   | some p=>(3,p)
   | none=>(0,[])
def Y5 (x:Nat):LN->Option (Nat × Nat)
 | []=>none
 | y :: ys=>if Z5o 6 (Z5r 6 x y)==2 then some (x,y) else Y5 x ys
def Xl:LN->Option (Nat × Nat)
 | []=>none
 | x :: xs=>
  match Y5 x xs with
  | some pr=>some pr
  | none=>Xl xs
def Z3F (m0 m1 m2 m3:Nat):Nat × LN:=
 let ws:=[m0,m1,m2,m3]
 match Xl ws with
 | some (x,y)=>
  let p:=Z1K 6 (Z5r 6 x y)++Z1K 6 (Z4X 6 x y)++
   Z1K 6 (Z4X 6 y x)++Z1K 6 (Z4X 6 63 (or7 x y))
  if p.length==6&&p.Nodup&&p.all (· < 6)&&
   [7,11,52,56].all (fun g=>ws.contains (Z1J p g)) then
   (0,p)
  else (2,[])
 | none=>
  let a0:=Z1K 6 (Z5r 6 m0 m1);let rx:=Z1K 6 (Z4X 6 m0 m1);let ry:=Z1K 6 (Z4X 6 m1 m0);let rz:=Z1K 6 (Z4X 6 63 (or7 m0 m1))
  match rx,ry with
  | [x0,x1],[y0,y1]=>
   let cands:=[a0++[x0,x1,y0,y1]++rz,a0++[x1,x0,y0,y1]++rz,
    a0++[x0,x1,y1,y0]++rz,a0++[x1,x0,y1,y0]++rz]
   match cands.find? (fun p=>p.length==6&&p.Nodup&&p.all (· < 6)&&
    [7,25,42,52].all (fun g=>ws.contains (Z1J p g))) with
   | some p=>(1,p)
   | none=>(2,[])
  | _,_=>(2,[])
lemma XW:
 let s3:=(List.range 16).filter (fun m=>Z5o 4 m==3)
 s3.all (fun m0=>
  let s1:=s3.filter (m0 < ·)
  s1.all (fun m1=>
   let s2:=s1.filter (m1 < ·)
   s2.all (fun m2=>
    (Xk Z4o 4 [7,11,13] [m0,m1,m2]).isSome)))=true:=by
 decide+kernel
lemma XX:
 let s3:=(List.range 32).filter (fun m=>Z5o 5 m==3)
 s3.all (fun m0=>
  let s1:=s3.filter (m0 < ·)
  s1.all (fun m1=>
   let s2:=s1.filter (m1 < ·)
   s2.all (fun m2=>
    !(Z5o 5 (or7 (or7 m0 m1) m2)==5)||
    let res:=Z3e m0 m1 m2;let gs:=if res.1==1 then [7,11,19] else if res.1==2 then [7,11,21] else [7,11,28]
    (res.1==1||res.1==2||res.1==3)&&
     res.2.length==5&&res.2.Nodup&&res.2.all (· < 5)&&
     gs.all (fun g=>[m0,m1,m2].contains (Z1J res.2 g)))))=true:=by
 decide+kernel
lemma XY:
 let s3:=(List.range 64).filter (fun m=>Z5o 6 m==3)
 s3.all (fun m0=>
  let s1:=s3.filter (m0 < ·)
  s1.all (fun m1=>
   let s2:=s1.filter (m1 < ·)
   s2.all (fun m2=>
    !(Z5o 6 (or7 (or7 m0 m1) m2)==6)||
    let s4:=s2.filter (m2 < ·)
    s4.all (fun m3=>
     !(Z5o 6 (or7 (or7 m0 m1) m3)==6&&
      Z5o 6 (or7 (or7 m0 m2) m3)==6&&Z5o 6 (or7 (or7 m1 m2) m3)==6)||
     let res:=Z3F m0 m1 m2 m3;let gs:=if res.1==0 then [7,11,52,56] else [7,25,42,52]
     (res.1==0||res.1==1)&&
      res.2.length==6&&res.2.Nodup&&res.2.all (· < 6)&&
      gs.all (fun g=>[m0,m1,m2,m3].contains (Z1J res.2 g))))))=true:=by
 decide+kernel
def Z5d (x:Nat):LN->LN
 | []=>[x]
 | y :: ys=>if x≤ y then x :: y :: ys else y :: Z5d x ys
def Z4U:LN->LN
 | []=>[]
 | x :: xs=>Z5d x (Z4U xs)
lemma Z3G (x z:Nat):∀ xs:LN,z∈Z5d x xs↔z=x∨z∈xs
 | []=>by simp[Z5d]
 | y :: ys=>by
  dsimp[Z5d];split_ifs
  · simp
  · simp only[qC,Z3G x z ys];tauto
lemma Z3f (z:Nat):∀ xs:LN,z∈Z4U xs↔z∈xs
 | []=>by simp[Z4U]
 | x :: xs=>by
  simp only[Z4U,Z3G,qC,Z3f z xs]
lemma VF (x:Nat):∀ xs:LN,(Z5d x xs).length=xs.length+1
 | []=>by simp[Z5d]
 | y :: ys=>by dsimp[Z5d];split_ifs<;>simp[VF x ys]
lemma XZ:∀ xs:LN,(Z4U xs).length=xs.length
 | []=>rfl
 | x :: xs=>by simp[Z4U,VF,XZ xs]
lemma Z1z (x:Nat):∀ {xs:LN},xs.Nodup->x∉xs->(Z5d x xs).Nodup
 | [],_,_=>List.nodup_singleton x
 | y :: ys,hnd,hnx=>by
  rw[q4] at hnd;simp only[qC,not_or] at hnx;dsimp[Z5d];split_ifs
  · exact q4.mpr ⟨by simp[hnx],q4.mpr hnd⟩
  · refine q4.mpr ⟨fun hmem=>?_,Z1z x hnd.2 hnx.2⟩
    rw[Z3G] at hmem;rcases hmem with rfl|hy
    · exact hnx.1 rfl
    · exact hnd.1 hy
lemma VG:∀ {xs:LN},xs.Nodup->(Z4U xs).Nodup
 | [],_=>List.nodup_nil
 | x :: xs,hnd=>by
  rw[q4] at hnd;exact Z1z x (VG hnd.2) (fun h=>hnd.1 ((Z3f x xs).mp h))
lemma Xm (x:Nat):∀ {xs:LN},xs.Pairwise (·≤ ·)->(Z5d x xs).Pairwise (·≤ ·)
 | [],_=>List.pairwise_singleton _ _
 | y :: ys,hp=>by
  rw[qJ] at hp;dsimp[Z5d]
  split_ifs with hxy
  · exact qJ.mpr ⟨fun z hz=>by
     rcases qC.mp hz with rfl|hzy
     · exact hxy
     · exact le_trans hxy (hp.1 z hzy),qJ.mpr hp⟩
  · refine qJ.mpr ⟨fun z hz=>?_,Xm x hp.2⟩
    rw[Z3G] at hz;rcases hz with rfl|hzy
    · omega
    · exact hp.1 z hzy
lemma YD:∀ xs:LN,(Z4U xs).Pairwise (·≤ ·)
 | []=>List.Pairwise.nil
 | x :: xs=>Xm x (YD xs)
lemma X_ {xs:LN} (hnd:xs.Nodup):(Z4U xs).Pairwise (· < ·):=by
 have hp:=YD xs;have hnd':=VG hnd;clear hnd
 generalize Z4U xs=l at hp hnd' ⊢;induction l with
 | nil=>exact List.Pairwise.nil
 | cons a as ih=>
  rw[qJ] at hp ⊢;rw[q4] at hnd';refine ⟨fun z hz=>?_,ih hp.2 hnd'.2⟩;have hle:=hp.1 z hz;have hne:a≠z:=fun h=>hnd'.1 (h ▸ hz);omega
lemma ZT {α:Type*} {l:List α} {p q:α->Bool}
 (hall:(l.filter p).all q=true) {x:α} (hx:x∈l) (hpx:p x=true):q x=true:=
 qE.mp hall x (qB.mpr ⟨hx,hpx⟩)
lemma Z3H {F:SS} (huc:iUC F) (hq3:Z5g F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ha3,hb3,hc3,hu⟩:=hq3;let U:=a∪b∪c;have haU:a⊆U:=qU.trans qU;have hbU:b⊆U:=qUr.trans qU;have hcU:c⊆U:=qUr;have hU3:3≤ U.card:=ha3 ▸ qL haU
 have hUne3:U.card≠3:=by
  intro heq;have h1:a=U:=qS haU (by omega);have h2:b=U:=qS hbU (by omega);exact hab (h1.trans h2.symm)
 let ms0:=U.toList;have v3:ms0.Nodup:=U.nodup_toList;have hlenU:ms0.length=U.card:=q3 _
 have v19:ms0.toFinset=U:=by ext x;simp[ms0]
 let ma:=Z3M ms0 a;let mb:=Z3M ms0 b;let mc:=Z3M ms0 c;have v8:Z3L ms0 ma=a:=ZH ms0 v3 (v19 ▸ haU);have v7:Z3L ms0 mb=b:=ZH ms0 v3 (v19 ▸ hbU);have v9:Z3L ms0 mc=c:=ZH ms0 v3 (v19 ▸ hcU);have v5:ma < 2 ^ U.card:=hlenU ▸ VK ms0 a;have v2:mb < 2 ^ U.card:=hlenU ▸ VK ms0 b;have v4:mc < 2 ^ U.card:=hlenU ▸ VK ms0 c;have v38:ma≠mb:=fun h=>hab (by rw[← v8,← v7,h]);have v41:ma≠mc:=fun h=>hac (by rw[← v8,← v9,h]);have v39:mb≠mc:=fun h=>hbc (by rw[← v7,← v9,h])
 have v40:[ma,mb,mc].Nodup:=by simp[v38,v41,v39]
 have v12:∀ m∈[ma,mb,mc],Z5o U.card m=3:=by
  intro m hm;rw[← hlenU,← Xs ms0 v3 m];rcases qC.mp hm with rfl|hm
  · rw[v8,ha3]
  rcases qC.mp hm with rfl|hm
  · rw[v7,hb3]
  rcases qC.mp hm with rfl|hm
  · rw[v9,hc3]
  simp at hm
 have v1:∀ m∈[ma,mb,mc],Z3L ms0 m∈F:=by
  intro m hm
  rcases qC.mp hm with rfl|hm;· rw[v8];exact ha
  rcases qC.mp hm with rfl|hm;· rw[v7];exact hb
  rcases qC.mp hm with rfl|hm;· rw[v9];exact hc
  simp at hm
 have v24:=XZ [ma,mb,mc]
 rcases hsL:Z4U [ma,mb,mc] with _|⟨m0,_|⟨m1,_|⟨m2,_|_⟩⟩⟩<;>
  simp[hsL] at v24
 have hst:=X_ v40;rw[hsL] at hst;simp only[qJ,qC,qNm,qs,
  List.Pairwise.nil,and_true] at hst
 have hm01:m0 < m1:=hst.1 m1 (Or.inl rfl);have v13:m1 < m2:=hst.2.1 m2 rfl;have hm_mem:∀ z∈[m0,m1,m2],z∈[ma,mb,mc]:=fun z hz=>
  (Z3f z [ma,mb,mc]).mp (hsL ▸ hz)
 have v6:∀ z∈[ma,mb,mc],z∈[m0,m1,m2]:=fun z hz=>
  hsL ▸ (Z3f z [ma,mb,mc]).mpr hz
 have v28:U.card=4∨U.card=5:=by change U.card≤ 5 at hu;omega
 rcases v28 with h4|h5
 · rw[h4] at v5 v2 v4
   have v0:∀ m∈[m0,m1,m2],m < 16:=fun m hm=>by
    rcases qC.mp (hm_mem m hm) with rfl|hm'
    · exact v5
    rcases qC.mp hm' with rfl|hm''
    · exact v2
    rcases qC.mp hm'' with rfl|hm'''
    · exact v4
    simp at hm'''
   have hp3:∀ m∈[m0,m1,m2],Z5o 4 m=3:=fun m hm=>h4 ▸ v12 m (hm_mem m hm);have hcl:=XW;dsimp only at hcl;have v17:m0∈(List.range 16).filter (fun m=>Z5o 4 m==3):=
    qB.mpr ⟨qR.mpr (v0 m0 (by simp)),by simp[hp3 m0 (by simp)]⟩
   have v16:m1∈((List.range 16).filter (fun m=>Z5o 4 m==3)).filter (m0 < ·):=
    qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m1 (by simp)),
     by simp[hp3 m1 (by simp)]⟩,by simp[hm01]⟩
   have v18:m2∈(((List.range 16).filter (fun m=>Z5o 4 m==3)).filter (m0 < ·)).filter (m1 < ·):=
    qB.mpr ⟨qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m2 (by simp)),
     by simp[hp3 m2 (by simp)]⟩,by simp[hm01.trans v13]⟩,by simp[v13]⟩
   have v42:=qE.mp (qE.mp (qE.mp hcl m0 v17) m1 v16) m2 v18;obtain ⟨p,hp_some⟩:=qc.mp v42;dsimp[Xk] at hp_some;have hpf:=List.find?_some hp_some;simp only[qA,qBi,qD,qE,
    qCm] at hpf
   obtain ⟨⟨⟨hlenp,hndp⟩,hltp⟩,hmemp⟩:=hpf;refine YC Z42 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    huc v3 (hlenU.trans h4) hlenp hndp (fun j hj=>hltp j hj) ?_
   intro g hg;change g∈[7,11,13] at hg;simp only[qC,qNm,qs] at hg;rcases hg with rfl|rfl|rfl
   · exact v1 _ (hm_mem _ hmemp.1)
   · exact v1 _ (hm_mem _ hmemp.2.1)
   · exact v1 _ (hm_mem _ hmemp.2.2.1)
 · rw[h5] at v5 v2 v4
   have v0:∀ m∈[m0,m1,m2],m < 32:=fun m hm=>by
    rcases qC.mp (hm_mem m hm) with rfl|hm'
    · exact v5
    rcases qC.mp hm' with rfl|hm''
    · exact v2
    rcases qC.mp hm'' with rfl|hm'''
    · exact v4
    simp at hm'''
   have hp3:∀ m∈[m0,m1,m2],Z5o 5 m=3:=fun m hm=>h5 ▸ v12 m (hm_mem m hm)
   have v29:Z3L ms0 (or7 (or7 m0 m1) m2)=U:=by
    have v21:=v0 m0 (by simp);have v20:=v0 m1 (by simp);have v26:=v0 m2 (by simp);have v22:m0|||m1 < 256:=lt_trans (q5 (n:=5) v21 v20) (by omega);rw[Z3m (lt_trans v21 (by omega)) (lt_trans v20 (by omega)),
     Z3m v22 (lt_trans v26 (by omega)),Q3,Q3]
    ext x;have ha':=v6 ma (by simp);have hb':=v6 mb (by simp);have hc':=v6 mc (by simp);have h0':=hm_mem m0 (by simp);have h1':=hm_mem m1 (by simp);have h2':=hm_mem m2 (by simp);simp only[qC,qNm,qs] at ha' hb' hc' h0' h1' h2';simp only[U,mem_union];constructor
    · intro hx
      rcases hx with (hx|hx)|hx
      · rcases h0' with rfl|rfl|rfl
        · left;left;rwa[v8] at hx
        · left;right;rwa[v7] at hx
        · right;rwa[v9] at hx
      · rcases h1' with rfl|rfl|rfl
        · left;left;rwa[v8] at hx
        · left;right;rwa[v7] at hx
        · right;rwa[v9] at hx
      · rcases h2' with rfl|rfl|rfl
        · left;left;rwa[v8] at hx
        · left;right;rwa[v7] at hx
        · right;rwa[v9] at hx
    · intro hx
      rcases hx with (hx|hx)|hx
      · rw[← v8] at hx
        rcases ha' with rfl|rfl|rfl;exact Or.inl (Or.inl hx);exact Or.inl (Or.inr hx);exact Or.inr hx
      · rw[← v7] at hx
        rcases hb' with rfl|rfl|rfl;exact Or.inl (Or.inl hx);exact Or.inl (Or.inr hx);exact Or.inr hx
      · rw[← v9] at hx
        rcases hc' with rfl|rfl|rfl;exact Or.inl (Or.inl hx);exact Or.inl (Or.inr hx);exact Or.inr hx
   have v10:ms0.length=5:=hlenU.trans h5
   have v27:Z5o 5 (or7 (or7 m0 m1) m2)=5:=by
    have hc:=Xs ms0 v3 (or7 (or7 m0 m1) m2);rw[v29,h5,v10] at hc;exact hc.symm
   have hcl:=XX;dsimp only at hcl;have v17:m0∈(List.range 32).filter (fun m=>Z5o 5 m==3):=
    qB.mpr ⟨qR.mpr (v0 m0 (by simp)),by simp[hp3 m0 (by simp)]⟩
   have v16:m1∈((List.range 32).filter (fun m=>Z5o 5 m==3)).filter (m0 < ·):=
    qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m1 (by simp)),
     by simp[hp3 m1 (by simp)]⟩,by simp[hm01]⟩
   have v18:m2∈(((List.range 32).filter (fun m=>Z5o 5 m==3)).filter (m0 < ·)).filter (m1 < ·):=
    qB.mpr ⟨qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m2 (by simp)),
     by simp[hp3 m2 (by simp)]⟩,by simp[hm01.trans v13]⟩,by simp[v13]⟩
   have v23:=qE.mp (qE.mp (qE.mp hcl m0 v17) m1 v16) m2 v18;simp only[v27,qBs,qNt,Bool.false_or,qA,
    qOr,qBi,qD,qE,qCm] at v23
   obtain ⟨⟨⟨⟨hcase,hlenp⟩,hndp⟩,hltp⟩,hmemp⟩:=v23;rcases hcase with (h1|h1)|h1
   · refine YC Z43 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      huc v3 v10 hlenp hndp (fun j hj=>hltp j hj) ?_
     intro g hg;have hg':g∈[7,11,19]:=hg;have hm:g∈(if (Z3e m0 m1 m2).1=1 then [7,11,19] else
      if (Z3e m0 m1 m2).1=2 then [7,11,21] else [7,11,28]):=by
      simpa[h1] using hg'
     exact v1 _ (hm_mem _ (hmemp g hm))
   · refine YC Z44 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      huc v3 v10 hlenp hndp (fun j hj=>hltp j hj) ?_
     intro g hg;have hg':g∈[7,11,21]:=hg;have hm:g∈(if (Z3e m0 m1 m2).1=1 then [7,11,19] else
      if (Z3e m0 m1 m2).1=2 then [7,11,21] else [7,11,28]):=by
      simpa[h1] using hg'
     exact v1 _ (hm_mem _ (hmemp g hm))
   · refine YC Z45 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      huc v3 v10 hlenp hndp (fun j hj=>hltp j hj) ?_
     intro g hg;have hg':g∈[7,11,28]:=hg;have hm:g∈(if (Z3e m0 m1 m2).1=1 then [7,11,19] else
      if (Z3e m0 m1 m2).1=2 then [7,11,21] else [7,11,28]):=by
      simpa[h1] using hg'
     exact v1 _ (hm_mem _ (hmemp g hm))
lemma Z3I {F:SS} (huc:iUC F) (hq3:¬ Z5g F)
 (hq4:Z5h F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,ha3,hb3,hc3,hd3,hu⟩:=hq4;let U:=a∪b∪c∪d;have haU:a⊆U:=qU.trans (qU.trans qU);have hbU:b⊆U:=qUr.trans (qU.trans qU);have hcU:c⊆U:=qUr.trans qU;have hdU:d⊆U:=qUr
 have v3:U.card=6:=by
  have h6:6≤ (a∪b∪c).card:=by
   by_contra! v1;exact hq3 ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ha3,hb3,hc3,by omega⟩
  have hle:(a∪b∪c).card≤ U.card:=qL qU;change U.card≤ 6 at hu;omega
 let ms0:=U.toList;have v2:ms0.Nodup:=U.nodup_toList;have hlenU:ms0.length=U.card:=q3 _
 have v11:ms0.toFinset=U:=by ext x;simp[ms0]
 let ma:=Z3M ms0 a;let mb:=Z3M ms0 b;let mc:=Z3M ms0 c;let md:=Z3M ms0 d;have hsa:Z3L ms0 ma=a:=ZH ms0 v2 (v11 ▸ haU);have hsb:Z3L ms0 mb=b:=ZH ms0 v2 (v11 ▸ hbU);have hsc:Z3L ms0 mc=c:=ZH ms0 v2 (v11 ▸ hcU);have hsd:Z3L ms0 md=d:=ZH ms0 v2 (v11 ▸ hdU)
 have v23:ma < 64:=by simpa[hlenU,v3] using VK ms0 a
 have v21:mb < 64:=by simpa[hlenU,v3] using VK ms0 b
 have v22:mc < 64:=by simpa[hlenU,v3] using VK ms0 c
 have v25:md < 64:=by simpa[hlenU,v3] using VK ms0 d
 have v32:[ma,mb,mc,md].Nodup:=by
  have h12:ma≠mb:=fun h=>hab (by rw[← hsa,← hsb,h]);have h13:ma≠mc:=fun h=>hac (by rw[← hsa,← hsc,h]);have h14:ma≠md:=fun h=>had (by rw[← hsa,← hsd,h]);have h23:mb≠mc:=fun h=>hbc (by rw[← hsb,← hsc,h]);have h24:mb≠md:=fun h=>hbd (by rw[← hsb,← hsd,h]);have h34:mc≠md:=fun h=>hcd (by rw[← hsc,← hsd,h]);simp[h12,h13,h14,h23,h24,h34]
 have v4:∀ m∈[ma,mb,mc,md],Z3L ms0 m∈F:=by
  intro m hm
  rcases qC.mp hm with rfl|hm;· rw[hsa];exact ha
  rcases qC.mp hm with rfl|hm;· rw[hsb];exact hb
  rcases qC.mp hm with rfl|hm;· rw[hsc];exact hc
  rcases qC.mp hm with rfl|hm;· rw[hsd];exact hd
  simp at hm
 have v5:∀ m∈[ma,mb,mc,md],(Z3L ms0 m).card=3:=by
  intro m hm
  rcases qC.mp hm with rfl|hm;· rw[hsa,ha3]
  rcases qC.mp hm with rfl|hm;· rw[hsb,hb3]
  rcases qC.mp hm with rfl|hm;· rw[hsc,hc3]
  rcases qC.mp hm with rfl|hm;· rw[hsd,hd3]
  simp at hm
 have v24:=XZ [ma,mb,mc,md]
 rcases hsL:Z4U [ma,mb,mc,md] with _|⟨m0,_|⟨m1,_|⟨m2,_|⟨m3,_|_⟩⟩⟩⟩<;>
  simp[hsL] at v24
 have hst:=X_ v32;rw[hsL] at hst;simp only[qJ,qC,qNm,qs,
  List.Pairwise.nil,and_true] at hst
 have hm01:m0 < m1:=hst.1 m1 (Or.inl rfl);have hm12:m1 < m2:=hst.2.1 m2 (Or.inl rfl);have v8:m2 < m3:=hst.2.2.1 m3 rfl;have hm_mem:∀ z∈[m0,m1,m2,m3],z∈[ma,mb,mc,md]:=fun z hz=>
  (Z3f z [ma,mb,mc,md]).mp (hsL ▸ hz)
 have v1:∀ m∈[m0,m1,m2,m3],m < 64:=fun m hm=>by
  rcases qC.mp (hm_mem m hm) with rfl|hm'
  · exact v23
  rcases qC.mp hm' with rfl|hm''
  · exact v21
  rcases qC.mp hm'' with rfl|hm'''
  · exact v22
  rcases qC.mp hm''' with rfl|hm''''
  · exact v25
  simp at hm''''
 have hp3:∀ m∈[m0,m1,m2,m3],Z5o 6 m=3:=fun m hm=>by
  rw[← v3,← hlenU,← Xs ms0 v2 m];exact v5 m (hm_mem m hm)
 have v0:∀ x∈[m0,m1,m2,m3],∀ y∈[m0,m1,m2,m3],∀ z∈[m0,m1,m2,m3],
  x < y->y < z->Z5o 6 (or7 (or7 x y) z)=6:=by
  intro x hx y hy z hz hxy hyz;have v7:=v1 x hx;have v6:=v1 y hy;have v10:=v1 z hz;have v29:x|||y < 256:=lt_trans (q5 (n:=6) v7 v6) (by omega);rw[Z3m (lt_trans v7 (by omega)) (lt_trans v6 (by omega)),
   Z3m v29 (lt_trans v10 (by omega)),← v3,← hlenU,
   ← Xs ms0 v2 _,Q3,Q3]
  have v7':x < 2 ^ ms0.length:=by rw[hlenU,v3];exact v7
  have v6':y < 2 ^ ms0.length:=by rw[hlenU,v3];exact v6
  have v10':z < 2 ^ ms0.length:=by rw[hlenU,v3];exact v10
  have v41:Z3L ms0 x≠Z3L ms0 y:=fun h=>by
   have:=Q2 ms0 v2 v7' v6' h;omega
  have v42:Z3L ms0 x≠Z3L ms0 z:=fun h=>by
   have:=Q2 ms0 v2 v7' v10' h;omega
  have v38:Z3L ms0 y≠Z3L ms0 z:=fun h=>by
   have:=Q2 ms0 v2 v6' v10' h;omega
  have hge6:6≤ (Z3L ms0 x∪Z3L ms0 y∪Z3L ms0 z).card:=by
   by_contra! hlt6;exact hq3 ⟨_,v4 x (hm_mem x hx),_,v4 y (hm_mem y hy),_,v4 z (hm_mem z hz),
    v41,v42,v38,v5 x (hm_mem x hx),v5 y (hm_mem y hy),v5 z (hm_mem z hz),
    by omega⟩
  have v28:Z3L ms0 x∪Z3L ms0 y∪Z3L ms0 z⊆U:=by
   rw[← v11];exact qUs (qUs (Yg _ _) (Yg _ _))
    (Yg _ _)
  have hle6:(Z3L ms0 x∪Z3L ms0 y∪Z3L ms0 z).card≤ U.card:=qL v28;omega
 have hcl:=XY;dsimp only at hcl;have v36:m0∈(List.range 64).filter (fun m=>Z5o 6 m==3):=
  qB.mpr ⟨qR.mpr (v1 m0 (by simp)),by simp[hp3 m0 (by simp)]⟩
 have v31:m1∈((List.range 64).filter (fun m=>Z5o 6 m==3)).filter (m0 < ·):=
  qB.mpr ⟨qB.mpr ⟨qR.mpr (v1 m1 (by simp)),
   by simp[hp3 m1 (by simp)]⟩,by simp[hm01]⟩
 have v40:m2∈(((List.range 64).filter (fun m=>Z5o 6 m==3)).filter (m0 < ·)).filter (m1 < ·):=
  qB.mpr ⟨qB.mpr ⟨qB.mpr ⟨qR.mpr (v1 m2 (by simp)),
   by simp[hp3 m2 (by simp)]⟩,by simp[hm01.trans hm12]⟩,by simp[hm12]⟩
 have v33:m3∈((((List.range 64).filter (fun m=>Z5o 6 m==3)).filter (m0 < ·)).filter (m1 < ·)).filter (m2 < ·):=
  qB.mpr ⟨qB.mpr ⟨qB.mpr
   ⟨qB.mpr ⟨qR.mpr (v1 m3 (by simp)),by simp[hp3 m3 (by simp)]⟩,
    by simp[hm01.trans (hm12.trans v8)]⟩,by simp[hm12.trans v8]⟩,by simp[v8]⟩
 have v9:=qE.mp (qE.mp (qE.mp hcl m0 v36) m1 v31) m2 v40;have v35:Z5o 6 (or7 (or7 m0 m1) m2)=6:=v0 m0 (by simp) m1 (by simp) m2 (by simp) hm01 hm12;have v39:Z5o 6 (or7 (or7 m0 m1) m3)=6:=
  v0 m0 (by simp) m1 (by simp) m3 (by simp) hm01 (hm12.trans v8)
 have v34:Z5o 6 (or7 (or7 m0 m2) m3)=6:=
  v0 m0 (by simp) m2 (by simp) m3 (by simp) (hm01.trans hm12) v8
 have v37:Z5o 6 (or7 (or7 m1 m2) m3)=6:=
  v0 m1 (by simp) m2 (by simp) m3 (by simp) hm12 v8
 simp only[v35,qBs,qNt,Bool.false_or] at v9;have v18:=qE.mp v9 m3 v33;simp only[v39,v34,v37,qBs,Bool.and_self,qNt,Bool.false_or,
  qA,qOr,qBi,qD,qE,
  qCm] at v18
 obtain ⟨⟨⟨⟨hcase,hlenp⟩,hndp⟩,hltp⟩,hmemp⟩:=v18;rcases hcase with h0|h1
 · refine YC Z46 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    huc v2 (hlenU.trans v3) hlenp hndp (fun j hj=>hltp j hj) ?_
   intro g hg;have hg':g∈[7,11,52,56]:=hg
   have hm:g∈(if (Z3F m0 m1 m2 m3).1=0 then [7,11,52,56] else [7,25,42,52]):=by simpa[h0] using hg'
   exact v4 _ (hm_mem _ (hmemp g hm))
 · refine YC Z47 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    huc v2 (hlenU.trans v3) hlenp hndp (fun j hj=>hltp j hj) ?_
   intro g hg;have hg':g∈[7,25,42,52]:=hg
   have hm:g∈(if (Z3F m0 m1 m2 m3).1=0 then [7,11,52,56] else [7,25,42,52]):=by simpa[h1] using hg'
   exact v4 _ (hm_mem _ (hmemp g hm))
end UP
namespace UP
open Finset UnionClosed UC UCC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
lemma Zz {r:ℕ} (M:SF) (hM:M.card=r)
 (f:SF->ℤ) (t:ℕ->ℤ)
 (hk:∀ K⊆Mᶜ,t K.card≤ f K)
 (hsum:(0:ℤ)≤ ∑ k∈range (12-r+1),((12-r).choose k:ℤ)*t k):
 (0:ℤ)≤ ∑ K∈Mᶜ.powerset,f K:=by
 have v0:Mᶜ.card=12-r:=by rw[qu,qCf,hM]
 have v2:∀ K∈Mᶜ.powerset,K.card∈range (12-r+1):=fun K hK=>
  qMr.mpr (Nat.lt_succ_of_le (v0 ▸ qL (q7.mp hK)))
 rw[← qj v2];refine hsum.trans (sum_le_sum fun k _=>?_)
 have v1:Mᶜ.powerset.filter (fun K=>K.card=k)=Mᶜ.powersetCard k:=by
  ext K;simp
 have hc:(Mᶜ.powerset.filter (fun K=>K.card=k)).card=(12-r).choose k:=by rw[v1,qCp,v0]
 calc ((12-r).choose k:ℤ)*t k
  = ∑ _K∈Mᶜ.powerset.filter (fun K=>K.card=k),t k:=by rw[sum_const,nsmul_eq_mul,hc]
  _≤ ∑ K∈Mᶜ.powerset.filter (fun K=>K.card=k),f K:=by
   apply sum_le_sum;intro K hK;have hKm:=qF.mp hK;rw[← hKm.2];exact hk K (q7.mp hKm.1)
lemma Z7 {r:ℕ} {ms:LF} (hn:ms.Nodup) (hr:ms.length=r)
 {ws:LN} (hlen:ws.length=r) {wo W:ℕ} (hW:ws.sum+(12-r)*wo=W)
 (hWpos:0 < W) {F:SS}
 (hnonneg:(0:ℤ)≤ ∑ K∈ms.toFinsetᶜ.powerset,∑ A∈pF F ms.toFinset K,
  (2*((K.card*wo+∑ i∈A,mkWf ms ws wo i:ℕ):ℤ)-(W:ℤ))):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let wf:=mkWf ms ws wo
 have hsum:(∑ i:Fin 12,wf i)=W:=by
  have:=Z4n ms hn ws (hr ▸ hlen) wo;simpa[wf,hr,hW] using this
 refine ⟨wf,hWpos.trans_eq hsum.symm,fIS F wf ?_⟩;have v0:∀ a∉ms,wf a=wo:=fun a ha=>Z1y ms ws wo ha;rw[hsum,ZR F ms wf wo W v0];exact hnonneg
structure Z5j (b:Z4w) (mS:ℕ) (tg:LN) (k:ℕ) (tgt:ℤ) where
 cf:Cfg
 p:ℕ
 n:ℕ
 hb:cf.ba=b
 hk:cf.k=k
 hm:cf.mS=mS
 ht:cf.tg=tg
 huc0:cf.uC=0
 hfe:cf.fE=false
 hfne:cf.fN=false
 htgt:(p:ℤ)-(n:ℤ)=tgt
 hok:VW cf p n
lemma Z4q {b:Z4w} {mS:ℕ} {tg:LN} {k:ℕ} {tgt:ℤ}
 (c:Z5j b mS tg k tgt) (_hms:mS≠0)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r) (hws:b.ws.length=b.r)
 {F:SS} (huc:iUC F) (h0:∅∈F) (h1:univ∈F)
 (hlow:∀ X∈F,X.Nonempty->mS≤ X.card)
 (jC:∀ t∈tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈b.gS,Z3L ms g∈F)
 {K:SF} (hK:K⊆ms.toFinsetᶜ) (hk:K.card=k):
 tgt≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 obtain ⟨cf,p,n,hb,hk',hm,ht,huc0,hfe,hfne,htgt,hok⟩:=c;rw[← hb] at hr hws hgF ⊢;rw[← hk'] at hk;rw[← hm] at hlow;rw[← ht] at jC;rw[← htgt];refine XV hok hn hr hws huc (fun _=>hlow) jC hgF hK hk
  (fun h=>False.elim (h huc0)) ?_ ?_ (fun h=>by simp[hfne] at h)
 · intro _ hko
   rcases hko with hk0|hfet
   · have v2:K=∅:=qa.mp (hk.trans hk0);subst v2;exact Z4 h0 _
   · simp[hfe] at hfet
 · intro _ hkt
   have v0:ms.toFinsetᶜ.card=12-cf.r:=by rw[qu,qCf,qT hn,hr]
   have v1:K=ms.toFinsetᶜ:=qS hK (by rw[hk,hkt,v0]);subst v1;exact Z6 h1 _
lemma Xn {b:Z4w} (tag:ℕ)
 {F:SS}
 (hno:¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i))
 (jE:Z4Y tag=b.r) (jD:Z3Q tag=b.gS)
 (hws:b.ws.length=b.r) (hWpos:0 < b.W) (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W)
 (tfn:ℕ->ℤ)
 (hfib:∀ (ms:LF) (K:SF),ms.Nodup->ms.length=b.r->
  (∀ g∈b.gS,Z3L ms g∈F)->K⊆ms.toFinsetᶜ->
  tfn K.card≤ ∑ A∈pF F ms.toFinset K,
   (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)))
 (hsum:(0:ℤ)≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*tfn k):
 uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE;have v0:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);apply hno;refine Z7 hn hr hws hWsum hWpos ?_;exact Zz ms.toFinset ((qT hn).trans hr) _ tfn
  (fun K hK=>hfib ms K hn hr v0 hK) hsum
lemma Z48 {b:Z4w} (tag mS:ℕ) (tg:LN) (r:ℕ)
 (tfn:ℕ->ℤ) (hc:∀ k≤ 12-r,Z5j b mS tg k (tfn k))
 (hsum:0≤ ∑ k∈range (12-r+1),((12-r).choose k:ℤ)*tfn k)
 {F:SS} (hno:¬ ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i))
 (huc:iUC F) (h0:∅∈F) (h1:univ∈F)
 (hlow:∀ X∈F,X.Nonempty->mS≤ X.card)
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=r) (hws:b.ws.length=r) (hWpos:0 < b.W)
 (hWsum:b.ws.sum+(12-r)*b.wo=b.W) (jE:Z4Y tag=r)
 (jD:Z3Q tag=b.gS) (hms:mS≠0):uN tag F:=by
 refine Xn tag hno (jE.trans hbr.symm)
  jD (hws.trans hbr.symm) hWpos (by rw[hbr];exact hWsum) tfn ?_ (by rw[hbr];exact hsum)
 intro ms K hn hr hgF hK;have v0:K.card≤ 12-r:=
  (by rw[qu,qCf,qT hn,hr,hbr]:
   ms.toFinsetᶜ.card=12-r)▸ qL hK
 exact Z4q (hc K.card v0) hms hn hr (hws.trans hbr.symm) huc h0 h1 hlow jC hgF hK rfl
lemma Z5L {b:Z4w} (tag:ℕ) (tg:LN)
 (tfn:ℕ->ℤ) (hget:∀ k≤ 12-b.r,Z5j b 4 tg k (tfn k))
 (hsum:0≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*tfn k)
 {F:SS} (hno:¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i))
 (huc:iUC F) (h0:∅∈F) (h1:univ∈F) (hlow:∀ X∈F,X.Nonempty->4≤ X.card) (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hws:b.ws.length=b.r:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W:=by rfl) (jE:Z4Y tag=b.r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl):
 uN tag F:=
 Z48 tag 4 tg b.r tfn hget hsum hno huc h0 h1 hlow jC rfl hws hWpos hWsum jE jD (by decide)
def ck2 {b:Z4w} {tg:LN} {k p n:ℕ} {cf:Cfg} (hok:VW cf p n)
 (hc:cf=⟨b,k,tg,cf.tB,4,0,false,false⟩):Z5j b 4 tg k ((p:ℤ)-(n:ℤ)):=
 ⟨cf,p,n,congrArg Cfg.ba hc,congrArg Cfg.k hc,congrArg Cfg.mS hc,congrArg Cfg.tg hc,
  congrArg Cfg.uC hc,congrArg Cfg.fE hc,congrArg Cfg.fN hc,rfl,hok⟩
def u2 {b cg pt tg xs ws} {kf pn:ℕ} (hk:KOk b cg pt tg xs) (i:ℕ)
 (hi:xs[i]?=some (kf,ws,pn):=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hc:C b (kf % 32) tg (kf / 32)=⟨b,kf % 32,tg,(C b (kf % 32) tg (kf / 32)).tB,4,0,false,false⟩:=by rfl):
 Z5j b 4 tg (kf % 32) (((pn % 65536:ℕ):ℤ)-((pn / 65536:ℕ):ℤ)):=ck2 (gK hk.1 hk.2 i hi hpt) hc
abbrev NG (F:SS):Prop:=¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
structure H2C (F:SS):Prop where
 hno:NG F
 cl:iUC F
 emp:∅∈F
 full:univ∈F
 low:∀ S∈F,S.Nonempty->4≤ S.card
lemma pm1 {P:ℕ->Prop} {a:ℕ} (ha:P a):∀ x∈[a],x≠0->P x:=fun x hx _=>by simp only[qC,qNm,qs] at hx;subst hx;exact ha
lemma pm2 {P:ℕ->Prop} {a b:ℕ} (ha:P a) (hb:P b):∀ x∈[a,b],x≠0->P x:=fun x hx _=>by simp only[qC,qNm,qs] at hx;rcases hx with rfl|rfl<;>[exact ha;exact hb]
lemma pm3 {P:ℕ->Prop} {a b c:ℕ} (ha:P a) (hb:P b) (hc:P c):∀ x∈[a,b,c],x≠0->P x:=fun x hx _=>by simp only[qC,qNm,qs] at hx;rcases hx with rfl|rfl|rfl<;>[exact ha;exact hb;exact hc]
def k2v (xs:List (Nat × LN × Nat)) (k:ℕ):ℤ:=
 match xs[k]? with | some (_,_,pn)=>(pn % 65536:ℕ)-((pn / 65536:ℕ):ℤ) | none=>0
def k2j {b cg pt tg xs} (hk:KOk b cg pt tg xs) (hpt:pt=mNP b.r b.pS)
 {i k:ℕ} (hkf:(match xs[i]? with | some (kf,_,_)=>kf==k | none=>ff)=tt) (hklt:k < 32):
 Z5j b 4 tg k (k2v xs i):=by
 cases hx:xs[i]? with
 | none=>simp[hx] at hkf
 | some x=>
  rcases x with ⟨kf,ws,pn⟩;simp only[hx,qBi] at hkf;rw[hkf] at hx
  have hm:k % 32=k:=Nat.mod_eq_of_lt hklt;have hd:k / 32=0:=Nat.div_eq_of_lt hklt
  have h:=gK hk.1 hk.2 i hx hpt;rw[hm,hd] at h
  simpa[k2v,hx] using ck2 h rfl
lemma Z5all {b cg pt tg xs} (tag:ℕ) (hk:KOk b cg pt tg xs) {F:SS} (c:H2C F)
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hws:b.ws.length=b.r:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W:=by rfl) (jE:Z4Y tag=b.r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hkf:(List.range (12-b.r+1)).all (fun k=>match xs[k]? with | some (kf,_,_)=>kf==k | none=>ff)=tt:=by decide)
 (hsum:0≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*k2v xs k:=by decide):uN tag F:=
 Z5L tag tg (k2v xs) (fun k hk'=>k2j hk hpt (qE.mp hkf k (qR.mpr (by omega))) (by omega)) hsum c.hno c.cl c.emp c.full c.low jC hws hWpos hWsum jE jD
lemma Z5o2 {b cg pt tg xs} (tag:ℕ) (hk:KOk b cg pt tg xs) {t2 t3:ℤ} (c2:Z5j b 4 tg 2 t2) (c3:Z5j b 4 tg 3 t3)
 {F:SS} (c:H2C F) (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hws:b.ws.length=b.r:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W:=by rfl) (jE:Z4Y tag=b.r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hkf:(List.range (12-b.r+1)).all (fun k=>if k=2∨k=3 then tt else match xs[if k < 2 then k else k-2]? with | some (kf,_,_)=>kf==k | none=>ff)=tt:=by decide)
 (hsum:0≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*(if k=2 then t2 else if k=3 then t3 else k2v xs (if k < 2 then k else k-2)):=by decide):uN tag F:=
 Z5L tag tg (fun k=>if k=2 then t2 else if k=3 then t3 else k2v xs (if k < 2 then k else k-2))
  (fun k hk'=>by
   by_cases h2:k=2;· subst h2;simpa using c2
   by_cases h3:k=3;· subst h3;simpa using c3
   have h1:=qE.mp hkf k (qR.mpr (by omega))
   simp only[h2,h3,or_self,↓reduceIte] at h1 ⊢
   exact k2j hk hpt h1 (by omega)) hsum c.hno c.cl c.emp c.full c.low jC hws hWpos hWsum jE jD
lemma h2_a {F:SS} (c:H2C F):uN 12 F∧uN 16 F∧uN 26 F∧uN 27 F:=by
 have nf7:=Z5all 7 k0 c (fun x hx hne=>by simp at hx;exact False.elim (hne hx))
 have nf8:=Z5o2 8 k1 (ck2 Z29 rfl) (ck2 Z2a rfl) c (pm1 nf7);have v2:=Z5all 12 k2 c (pm1 nf8);have v0:=Z5all 16 k3 c (pm1 v2);have v3:=Z5o2 26 k4 (ck2 Js rfl) (ck2 Jt rfl) c (pm2 v2 v0);have v1:=Z5all 27 k5 c (pm2 v0 v3);exact ⟨v2,v0,v3,v1⟩
lemma h2_b {F:SS} (c:H2C F) (v0:uN 16 F) (v3:uN 26 F) (v1:uN 27 F):uN 32 F:=by
 have v7:=Z5all 28 k6 c (pm3 v0 v3 v1);have v8:=Z5all 29 k7 c (pm1 v1);have v4:=Z5all 30 k8 c (pm2 v7 v8);have v9:=Z5all 31 k9 c (pm1 v4);exact Z5all 32 k10 c (pm2 v4 v9)
lemma h2_main:∀ F:SS,iUC F->∅∈F->univ∈F->(∃ S∈F,S.card=4)->(∀ S∈F,S.Nonempty->4≤ S.card)->
 ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 intro F closed empty full ⟨S,hSF,hSc⟩ low;by_contra hno;let c:H2C F:=⟨hno,closed,empty,full,low⟩;obtain ⟨_,v0,v3,v1⟩:=h2_a c;apply h2_b c v0 v3 v1;refine ⟨by decide,S.toList,S.nodup_toList,by rw[q3,hSc];rfl,fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;subst hg
 have v6:S.toList.length=4:=by rw[q3,hSc]
 have h15:15=2 ^ S.toList.length-1:=by rw[v6];decide
 rw[h15,Xv];simpa using hSF
end UP
namespace UP
open Finset UnionClosed UC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
lemma Q0 {ks:LF} (_hn:ks.Nodup) (_hk:ks.length=7)
 {F:SS} (huc:iUC F) (nq3:¬ Z5g F) (nq4:¬ Z5h F):
 let K3F:=(ks.toFinset.powersetCard 3).filter (fun K=>K∈F);let K5F:=(ks.toFinset.powersetCard 5).filter (fun K=>K∈F);let K6F:=(ks.toFinset.powersetCard 6).filter (fun K=>K∈F)
 230-96*(K3F.card:ℤ)+60*(K5F.card:ℤ)+116*(K6F.card:ℤ)≥0∧
 30-12*(K3F.card:ℤ)+12*(K5F.card:ℤ)+24*(K6F.card:ℤ)≥0∧
 72-2*(K3F.card:ℤ)+46*(K5F.card:ℤ)+90*(K6F.card:ℤ)≥0:=by
 intro K3F K5F K6F;have v0:∀ A∈K3F,A⊆ks.toFinset∧A∈F∧A.card=3:=fun A hA=>by
  obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hAs,hAc⟩:=qP.mp hAp;exact ⟨hAs,hAF,hAc⟩
 have h46:∀ {A B:SF},A∈K3F->B∈K3F->A≠B->
  4≤ (A∪B).card∧(A∪B).card≤ 6:=by
  intro A B hA hB hne;have hA':=v0 A hA;have hB':=v0 B hB;have v22:(A∪B).card≤ 6:=(card_union_le A B).trans (by omega)
  have v5:4≤ (A∪B).card:=by
   by_contra! hlt4;exact hne ((qS qU (by omega)).trans
    (qS qUr (by omega)).symm)
  exact ⟨v5,v22⟩
 set D4:=K3F.offDiag.filter (fun p=>(p.1∪p.2).card=4);set D56:=K3F.offDiag.filter (fun p=>5≤ (p.1∪p.2).card)
 have hD_part:D4.card+D56.card=K3F.card*K3F.card-K3F.card:=by
  have v11:D56=K3F.offDiag.filter (fun p=>¬ (p.1∪p.2).card=4):=by
   refine filter_congr fun p hp=>?_;obtain ⟨h1,h2,hne⟩:=mem_offDiag.mp hp;have h4:=(h46 h1 h2 hne).1;omega
  rw[v11,card_filter_add_card_filter_not,offDiag_card]
 have hD4_le:D4.card≤ K3F.card:=by
  have v24:Set.InjOn Prod.fst (D4:Set (SF× SF)):=by
   rintro ⟨A,B₁⟩ h1 ⟨A',B₂⟩ h2 heq;dsimp only at heq;subst heq;simp only[mem_coe,D4,qF,mem_offDiag] at h1 h2;obtain ⟨⟨hA,hB1,hAB1⟩,h1c⟩:=h1;obtain ⟨⟨_,hB2,hAB2⟩,h2c⟩:=h2;by_contra hne;have v23:B₁≠B₂:=fun h=>hne (by subst h;rfl);have hA':=v0 A hA;have hB1':=v0 B₁ hB1;have hB2':=v0 B₂ hB2
   have v17:(A∩B₂).card=2:=by have:=qCa A B₂;omega
   have hle_i:2≤ ((A∪B₁)∩B₂).card:=
    v17 ▸ qL (inter_subset_inter_right qU)
   have hu:=qCa (A∪B₁) B₂;exact nq3 ⟨A,hA'.2.1,B₁,hB1'.2.1,B₂,hB2'.2.1,hAB1,hAB2,v23,
    hA'.2.2,hB1'.2.2,hB2'.2.2,by omega⟩
  have v1:D4.image Prod.fst⊆K3F:=fun A hA=>by
   obtain ⟨p,hp,rfl⟩:=qI.mp hA;exact (mem_offDiag.mp (qF.mp hp).1).1
  calc D4.card=(D4.image Prod.fst).card:=(card_image_of_injOn v24).symm
   _≤ K3F.card:=qL v1
 have hD56_le:D56.card≤ 2*(K5F.card+K6F.card):=by
  have v25:∀ p∈D56,p.1∪p.2∈K5F∪K6F:=fun p hp=>by
   obtain ⟨hpo,h5⟩:=qF.mp hp;obtain ⟨h1,h2,hne⟩:=mem_offDiag.mp hpo;have h1':=v0 p.1 h1;have h2':=v0 p.2 h2;have h6:=(h46 h1 h2 hne).2;have huF:p.1∪p.2∈F:=huc _ h1'.2.1 _ h2'.2.1;have v7:p.1∪p.2⊆ks.toFinset:=qUs h1'.1 h2'.1;by_cases h5eq:(p.1∪p.2).card=5
   · exact mem_union_left _ (qF.mpr ⟨qP.mpr ⟨v7,h5eq⟩,huF⟩)
   · exact mem_union_right _ (qF.mpr ⟨qP.mpr ⟨v7,by omega⟩,huF⟩)
  have v6:D56.card=∑ U∈K5F∪K6F,(D56.filter (fun p=>p.1∪p.2=U)).card:=by
   rw[card_eq_sum_ones,← qj v25];refine qh rfl fun U _=>?_;rw[card_eq_sum_ones]
  have v8:∀ U∈K5F∪K6F,(D56.filter (fun p=>p.1∪p.2=U)).card≤ 2:=by
   intro U hU;set S:=D56.filter (fun p=>p.1∪p.2=U);by_cases hS:S.Nonempty
   · obtain ⟨⟨A,B⟩,hAB⟩:=hS;simp only[S,D56,qF,mem_offDiag] at hAB;obtain ⟨⟨⟨hA,hB,hABne⟩,_⟩,hUeq⟩:=hAB;have hA':=v0 A hA;have hB':=v0 B hB
     have v26:U.card=5∨U.card=6:=by
      rcases mem_union.mp hU with hU5|hU6
      · exact Or.inl (qP.mp (qF.mp hU5).1).2
      · exact Or.inr (qP.mp (qF.mp hU6).1).2
     have v1:S⊆({(A,B),(B,A)}:Finset (SF× SF)):=by
      rintro ⟨C,D⟩ hCD;simp only[S,D56,qF,mem_offDiag] at hCD;obtain ⟨⟨⟨hC,hD,hCDne⟩,_⟩,hUCD⟩:=hCD;have v2:∀ {X Y:SF},X∈K3F->Y∈K3F->X≠Y->
       X∪Y=U->X=A∨X=B:=fun {X Y} hX hY hXYne hXYU=>by
       have hX':=v0 X hX;have hY':=v0 Y hY
       by_contra! hnot;rcases v26 with hU5|hU6
       · have v4:A∪B∪X⊆U:=qUs hUeq.subset (qU.trans hXYU.subset);exact nq3 ⟨A,hA'.2.1,B,hB'.2.1,X,hX'.2.1,hABne,Ne.symm hnot.1,Ne.symm hnot.2,
          hA'.2.2,hB'.2.2,hX'.2.2,(qL v4).trans_eq hU5⟩
       · by_cases hYA:Y=A
         · have hXA:X∪A=U:=hYA ▸ hXYU
           have v13:X⊆B:=fun x hx=>by
            have hxU:x∈A∪B:=hUeq ▸ (hXA ▸ mem_union_left A hx);have v27:x∉A:=fun hxA=>by
             have v9:Disjoint X A:=by
              have:=qCa X A;rw[hXA,hU6,hX'.2.2,hA'.2.2] at this;exact disjoint_iff_inter_eq_empty.mpr (qa.mp (by omega))
             exact disjoint_left.mp v9 hx hxA
            exact (mem_union.mp hxU).resolve_left v27
           exact hnot.2 (qS v13 (by omega))
         · by_cases hYB:Y=B
           · have hXB:X∪B=U:=hYB ▸ hXYU
             have v14:X⊆A:=fun x hx=>by
              have hxU:x∈A∪B:=hUeq ▸ (hXB ▸ mem_union_left B hx);have v28:x∉B:=fun hxB=>by
               have v10:Disjoint X B:=by
                have:=qCa X B;rw[hXB,hU6,hX'.2.2,hB'.2.2] at this;exact disjoint_iff_inter_eq_empty.mpr (qa.mp (by omega))
               exact disjoint_left.mp v10 hx hxB
              exact (mem_union.mp hxU).resolve_right v28
             exact hnot.1 (qS v14 (by omega))
           · have v4:A∪B∪X∪Y⊆U:=qUs
              (qUs hUeq.subset (qU.trans hXYU.subset))
              (qUr.trans hXYU.subset)
             exact nq4 ⟨A,hA'.2.1,B,hB'.2.1,X,hX'.2.1,Y,hY'.2.1,
              hABne,Ne.symm hnot.1,Ne.symm hYA,Ne.symm hnot.2,Ne.symm hYB,hXYne,
              hA'.2.2,hB'.2.2,hX'.2.2,hY'.2.2,(qL v4).trans_eq hU6⟩
      have v15:=v2 hC hD hCDne hUCD;have v16:=v2 hD hC hCDne.symm (union_comm D C ▸ hUCD)
      rcases v15 with hCA|hCB<;>rcases v16 with hDA|hDB
      · exact False.elim (hCDne (hCA.trans hDA.symm))
      · subst hCA hDB;exact mem_insert_self _ _
      · subst hCB hDA;exact mem_insert_of_mem (qMs _)
      · exact False.elim (hCDne (hCB.trans hDB.symm))
     exact (qL v1).trans ((card_insert_le _ _).trans (by simp))
   · rw[not_nonempty_iff_eq_empty.mp hS];simp
  calc D56.card=∑ U∈K5F∪K6F,(D56.filter (fun p=>p.1∪p.2=U)).card:=v6
   _≤ ∑ _U∈K5F∪K6F,2:=sum_le_sum v8
   _=2*(K5F∪K6F).card:=by rw[sum_const,smul_eq_mul,mul_comm]
   _≤ 2*(K5F.card+K6F.card):=Nat.mul_le_mul_left 2 (card_union_le K5F K6F)
 have v3:K3F.card*(K3F.card-2)≤ 2*(K5F.card+K6F.card):=by
  by_cases hm2:K3F.card≤ 1
  · rw[Nat.sub_eq_zero_of_le (by omega),mul_zero];exact Nat.zero_le _
  · have h1:K3F.card*(K3F.card-2)+K3F.card=K3F.card*K3F.card-K3F.card:=by
     have ha:K3F.card-2+1=K3F.card-1:=by omega
     calc K3F.card*(K3F.card-2)+K3F.card
      = K3F.card*(K3F.card-2+1):=by rw[mul_add,mul_one]
      _=K3F.card*(K3F.card-1):=by rw[ha]
      _=K3F.card*K3F.card-K3F.card:=by rw[Nat.mul_sub,mul_one]
    omega
 generalize K3F.card=m at v3 ⊢
 rcases m with _|_|_|_|_|_|m<;>try omega
 have v5:4≤ m+6-2:=by omega
 have h4m:4*(m+6)≤ 2*(K5F.card+K6F.card):=
  (qY 4 (m+6)▸ Nat.mul_le_mul_left (m+6) v5).trans v3
 have h2m:2*(m+6)≤ K5F.card+K6F.card:=by omega
 omega
end UP
namespace UP
open Finset UnionClosed UC UCC UCC UCC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
structure Z5e (b:Z4w) (tg:LN) (k uc:ℕ) (fe fne:Bool) (tgt:ℤ) where
 cf:Cfg
 p:ℕ
 n:ℕ
 hb:cf.ba=b
 hk:cf.k=k
 hm:cf.mS=3
 ht:cf.tg=tg
 huc:cf.uC=uc
 hfe:cf.fE=fe
 hfne:cf.fN=fne
 htgt:(p:ℤ)-(n:ℤ)=tgt
 hok:VW cf p n
def ck1 {b:Z4w} {tg:LN} {k uc p n:ℕ} {fe fne:Bool} {cf:Cfg} (hok:VW cf p n)
 (hc:cf=⟨b,k,tg,cf.tB,3,uc,fe,fne⟩):Z5e b tg k uc fe fne ((p:ℤ)-(n:ℤ)):=
 ⟨cf,p,n,congrArg Cfg.ba hc,congrArg Cfg.k hc,congrArg Cfg.mS hc,congrArg Cfg.tg hc,
  congrArg Cfg.uC hc,congrArg Cfg.fE hc,congrArg Cfg.fN hc,rfl,hok⟩
def u1 {b cg pt tg xs ws} {kf pn k uc:ℕ} {fe fne:Bool} (hk:KOk b cg pt tg xs) (i:ℕ)
 (hi:xs[i]?=some (kf,ws,pn):=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hc:C b (kf % 32) tg (kf / 32)=⟨b,k,tg,(C b (kf % 32) tg (kf / 32)).tB,3,uc,fe,fne⟩:=by rfl):
 Z5e b tg k uc fe fne (((pn % 65536:ℕ):ℤ)-((pn / 65536:ℕ):ℤ)):=ck1 (gK hk.1 hk.2 i hi hpt) hc
structure Z5t (F:SS):Prop where
 hno:¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
 huc:iUC F
 h0:∅∈F
 h1:univ∈F
 hlow:∀ X∈F,X.Nonempty->3≤ X.card
 nq3:¬ Z5g F
 nq4:¬ Z5h F
lemma pn {F:SS}:∀ x∈([]:LN),x≠0->¬ Z3r x F:=by simp
lemma pq3 {F:SS} (nq3:¬ Z5g F):
 ∀ x∈[34],x≠0->¬ Z3r x F:=fun x hx _=>by
 simp only[qC,qNm,qs] at hx;subst hx;simpa[Z3r] using nq3
lemma Z5u {F:SS} (nq3:¬ Z5g F) (nq4:¬ Z5h F):
 ∀ x∈[34,35],x≠0->¬ Z3r x F:=fun x hx _=>by
 simp only[qC,qNm,qs] at hx
 rcases hx with rfl|rfl<;>simpa[Z3r]
lemma pc {F:SS} {a:ℕ} {t:LN}
 (ha:uN a F) (ht:∀ x∈t,x≠0->¬ Z3r x F)
 (h34:a≠34:=by decide) (h35:a≠35:=by decide):
 ∀ x∈a :: t,x≠0->¬ Z3r x F:=fun x hx h0=>by
 rcases qC.mp hx with rfl|hxt
 · simp[Z3r,h34,h35,ha]
 · exact ht x hxt h0
lemma Zf {F:SS} {M K:SF}
 (hnK:K∉F):∅∉pF F M K:=fun h0=>hnK (by simpa using ZS h0)
lemma Z49 {b:Z4w} {tg:LN} {k uc:ℕ} {fe fne:Bool} {tgt:ℤ}
 (c:Z5e b tg k uc fe fne tgt)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r) (hws:b.ws.length=b.r)
 {F:SS} (hucF:iUC F) (h0:∅∈F) (h1:univ∈F)
 (hlow:∀ X∈F,X.Nonempty->3≤ X.card) (jC:∀ t∈tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈b.gS,Z3L ms g∈F) {K:SF} (hK:K⊆ms.toFinsetᶜ) (hk:K.card=k)
 (hcp:uc≠0->((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2))
 (hfe_mem:fe=true->K∈F) (hfne_nmem:fne=true->K∉F):
 tgt≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 obtain ⟨cf,p,n,hb,hk',hm,ht,huc,hfe,hfne,htgt,hok⟩:=c;rw[← hb] at hr hws hgF ⊢;rw[← hk'] at hk;rw[← hm] at hlow;rw[← ht] at jC;rw[← huc] at hcp;rw[← hfe] at hfe_mem;rw[← hfne] at hfne_nmem;rw[← htgt];refine XV hok hn hr hws hucF (fun _=>hlow) jC hgF hK hk hcp ?_ ?_
  (fun h=>Zf (hfne_nmem h))
 · intro _ hko;rcases hko with hk0|hfet
   · have v2:K=∅:=qa.mp (hk.trans hk0);subst v2;exact Z4 h0 _
   · exact Z2 (hfe_mem hfet) hK
 · intro _ hkt
   have v0:ms.toFinsetᶜ.card=12-cf.r:=by rw[qu,qCf,qT hn,hr]
   have v1:K=ms.toFinsetᶜ:=qS hK (by rw[hk,hkt,v0]);subst v1;exact Z6 h1 _
lemma Y6 {r:ℕ} (M:SF) (hM:M.card=r) (f:SF->ℤ):
 (∑ K∈Mᶜ.powerset,f K)=∑ k∈range (12-r+1),∑ K∈Mᶜ.powersetCard k,f K:=by
 have v1:Mᶜ.card=12-r:=by rw[qu,qCf,hM]
 have v0:∀ K∈Mᶜ.powerset,K.card∈range (12-r+1):=fun K hK=>
  qMr.mpr (Nat.lt_succ_of_le (v1 ▸ qL (q7.mp hK)))
 rw[← qj v0];refine qh rfl fun k _=>?_;congr 1;ext K;simp
lemma Z4V {F:SS} {k uc:ℕ}
 (hs:(k=2∧¬ Z5g F)∨(k=3∧((uc=1∧uN 12 F)∨(uc=2∧uN 8 F)))∨uc=0):
 ∀ {M K:SF},K⊆Mᶜ->K.card=k->uc≠0->
  ((pF F M K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2):=by
 intro M K hKM hKc huc0;rcases hs with ⟨rfl,hq3⟩|⟨rfl,⟨rfl,hf12⟩|⟨rfl,hf8⟩⟩|rfl
 · exact (Xi hq3 hKM hKc).trans (by split_ifs<;>omega)
 · exact YA hf12 hKM hKc
 · exact Xj hf8 hKM hKc
 · exact False.elim (huc0 rfl)
lemma Z4a {r:ℕ} {b:Z4w} {tg:LN} {k uc:ℕ} {tgt:ℤ}
 (c:Z5e b tg k uc false false tgt) {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r)
 (hbr:b.r=r) (hws:b.ws.length=b.r) {F:SS} (ctx:Z5t F)
 (jC:∀ t∈tg,t≠0->¬ Z3r t F) (hgF:∀ g∈b.gS,Z3L ms g∈F)
 (hcp:∀ K⊆ms.toFinsetᶜ,K.card=k->uc≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2)):
 ((12-r).choose k:ℤ)*tgt≤ ∑ K∈ms.toFinsetᶜ.powersetCard k,∑ A∈pF F ms.toFinset K,
  (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 have hc:(ms.toFinsetᶜ.powersetCard k).card=(12-r).choose k:=by rw[qCp,qu,qCf,qT hn,hr,hbr]
 rw[← hc,← nsmul_eq_mul,← sum_const];refine sum_le_sum fun K hK=>?_;obtain ⟨hKM,hKc⟩:=qP.mp hK;exact Z49 c hn hr hws ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hKM hKc (hcp K hKM hKc) (by simp) (by simp)
lemma Z1A {r:ℕ} {b:Z4w} {tg:LN} {k uc:ℕ} {fne0:Bool} {t0 t1:ℤ}
 (c0:Z5e b tg k uc false fne0 t0) (c1:Z5e b tg k uc true false t1)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r) (hbr:b.r=r) (hws:b.ws.length=b.r)
 {F:SS} (ctx:Z5t F) (jC:∀ t∈tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈b.gS,Z3L ms g∈F)
 (hcp:∀ K⊆ms.toFinsetᶜ,K.card=k->uc≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2)):
 let KkF:=(ms.toFinsetᶜ.powersetCard k).filter (fun K=>K∈F)
 ((12-r).choose k-KkF.card:ℤ)*t0+(KkF.card:ℤ)*t1≤
  ∑ K∈ms.toFinsetᶜ.powersetCard k,∑ A∈pF F ms.toFinset K,
   (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 intro KkF
 have v0:(ms.toFinsetᶜ.powersetCard k).card=(12-r).choose k:=by rw[qCp,qu,qCf,qT hn,hr,hbr]
 have v1:KkF⊆ms.toFinsetᶜ.powersetCard k:=qFs _ _
 have v2:(ms.toFinsetᶜ.powersetCard k \ KkF).card=(12-r).choose k-KkF.card:=by rw[qe v1,v0]
 have hle_tot:KkF.card≤ (12-r).choose k:=v0 ▸ qL v1;rw[← sum_sdiff v1];refine add_le_add ?_ ?_
 · have v3:((12-r).choose k-KkF.card:ℤ)=((ms.toFinsetᶜ.powersetCard k \ KkF).card:ℤ):=by
    rw[v2];omega
   rw[v3,← nsmul_eq_mul,← sum_const];refine sum_le_sum fun K hK=>?_;obtain ⟨hKp,hKn⟩:=qSd.mp hK;obtain ⟨hKM,hKc⟩:=qP.mp hKp;exact Z49 c0 hn hr hws ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hKM hKc (hcp K hKM hKc) (by simp)
    (fun _ hKF=>hKn (qF.mpr ⟨hKp,hKF⟩))
 · rw[← nsmul_eq_mul,← sum_const];refine sum_le_sum fun K hK=>?_;obtain ⟨hKp,hKF⟩:=qF.mp hK;obtain ⟨hKM,hKc⟩:=qP.mp hKp;exact Z49 c1 hn hr hws ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hKM hKc (hcp K hKM hKc) (fun _=>hKF) (by simp)
lemma Z3g {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {fne3:Bool}
 {t0 t1 t2 t3_0 t3_1 t4 t5:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2)
 (c3_0:Z5e b tg 3 uc3 false fne3 t3_0) (c3_1:Z5e b tg 3 uc3 true false t3_1)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (hsum:∀ n1:ℕ,n1≤ 2->0≤ t0+5*t1+10*t2+(10-n1:ℤ)*t3_0+(n1:ℤ)*t3_1+5*t4+t5)
 {F:SS} (ctx:Z5t F)
 (hcap3:uc3=0∨(uc3=1∧uN 12 F)∨(uc3=2∧uN 8 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=7:=by rfl) (hws:b.ws.length=7:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+5*b.wo=b.W:=by rfl) (jE:Z4Y tag=7:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE|>.trans hbr.symm;have hM:ms.toFinset.card=7:=(qT hn).trans (hr.trans hbr)
 have v3:ms.toFinsetᶜ.card=5:=by rw[qu,qCf,hM]
 have v1:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);have v0:b.ws.length=b.r:=hws.trans hbr.symm;apply ctx.hno;refine Z7 hn (hr.trans hbr) hws hWsum hWpos ?_;rw[Y6 ms.toFinset hM];simp only[show 12-7+1=6 from rfl,qSg,sum_range_zero,zero_add];have v7:=Z4a c0 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v5:=Z4a c1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v4:=Z4a c2 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK);have v2:=Z1A c3_0 c3_1 hn hr hbr v0 ctx jC v1 (fun K hK=>by
  rcases hcap3 with rfl|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Z4V (Or.inr (Or.inr rfl)) hK
  · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h⟩⟩)) hK
  · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,h⟩⟩)) hK)
 have v9:=Z4a c4 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v8:=Z4a c5 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);dsimp only at v2
 have v6:((ms.toFinsetᶜ.powersetCard 3).filter (fun K=>K∈F)).card≤ 2:=by
  by_contra! hgt;obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩:=Zd hgt;obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hBp,hBF⟩:=qF.mp hB;obtain ⟨hCp,hCF⟩:=qF.mp hC;obtain ⟨hAM,hAc⟩:=qP.mp hAp;obtain ⟨hBM,hBc⟩:=qP.mp hBp;obtain ⟨hCM,hCc⟩:=qP.mp hCp;exact ctx.nq3 ⟨A,hAF,B,hBF,C,hCF,hAB,hAC,hBC,hAc,hBc,hCc,
   v3 ▸ qL (qUs (qUs hAM hBM) hCM)⟩
 have hcomb:=hsum _ v6;simp only[show (12-7:ℕ).choose 0=1 from rfl,show (12-7:ℕ).choose 1=5 from rfl,
  show (12-7:ℕ).choose 2=10 from rfl,show (12-7:ℕ).choose 3=10 from rfl,
  show (12-7:ℕ).choose 4=5 from rfl,show (12-7:ℕ).choose 5=1 from rfl,
  q2,q1] at v7 v5 v4 v2 v9 v8
 omega
lemma Z1 {M A B C:SF} (hM:M.card=6)
 (hAM:A⊆M) (hBM:B⊆M) (hCM:C⊆M) (hAc:A.card=3) (hBc:B.card=3) (hCc:C.card=3)
 (hAB:A≠B) (hAC:A≠C) (hBC:B≠C) (hnu:¬ (A∪B∪C).card≤ 5):
 (A∪B).card=5∨(A∪C).card=5∨(B∪C).card=5:=by
 by_contra! hno5;have v2:∀ X Y:SF,X≠Y->X.card=3->Y.card=3->(X∪Y).card≠5->
  (X∩Y).card=0∨(X∩Y).card=2:=fun X Y hne hX hY h5=>by
  have hcu:=qCa X Y
  have hlt3:(X∩Y).card < 3:=by
   by_contra! hge3;have v1:X∩Y=X:=qS inter_subset_left (by omega);exact hne (qS (v1 ▸ inter_subset_right) (by omega))
  omega
 have h12:=v2 A B hAB hAc hBc hno5.1;have h13:=v2 A C hAC hAc hCc hno5.2.1;have v6:=v2 B C hBC hBc hCc hno5.2.2;have v0:∀ X Y Z:SF,X⊆M->Y⊆M->Z⊆M->X.card=3->Y.card=3->Z.card=3->
  (Z∩X).card=0∨(Z∩X).card=2->(Z∩Y).card=0∨(Z∩Y).card=2->(X∩Y).card≠0:=by
  intro X Y Z hXM hYM hZM hXc hYc hZc hZX hZY hXY0;have v3:Disjoint X Y:=disjoint_iff_inter_eq_empty.mpr (qa.mp hXY0);have v5:X∪Y=M:=qS (qUs hXM hYM) (by rw[qCu v3,hXc,hYc];omega)
  have v8:Z=(Z∩X)∪(Z∩Y):=by rw[← inter_union_distrib_left,v5,inter_eq_left.mpr hZM]
  have v4:Disjoint (Z∩X) (Z∩Y):=
   disjoint_left.mpr fun a ha1 ha2=>disjoint_left.mp v3 (mem_inter.mp ha1).2 (mem_inter.mp ha2).2
  have hZc':Z.card=(Z∩X).card+(Z∩Y).card:=by conv_lhs=>rw[v8,qCu v4]
  omega
 have ha12:(A∩B).card=2:=h12.resolve_left (v0 A B C hAM hBM hCM hAc hBc hCc
  (by rw[inter_comm];exact h13) (by rw[inter_comm];exact v6))
 have v7:(A∩C).card=2:=h13.resolve_left (v0 A C B hAM hCM hBM hAc hCc hBc
  (by rw[inter_comm];exact h12) v6)
 have hAB4:(A∪B).card=4:=by have:=qCa A B;omega
 have hle_inter:2≤ ((A∪B)∩C).card:=v7 ▸ qL (inter_subset_inter_right qU);have hABC:=qCa (A∪B) C;omega
lemma Z1B {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ}
 {t0 t1 t2 t3_0 t3_1 t4 t5 d5 t6:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2)
 (c3_0:Z5e b tg 3 uc3 false true t3_0) (c3_1:Z5e b tg 3 uc3 true false t3_1)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (c5_l1:Z5e b tg 5 0 true false d5) (c6:Z5e b tg 6 0 false false t6)
 (hsum2:∀ n1:ℕ,n1≤ 2->
  0≤ t0+6*t1+15*t2+(20-n1:ℤ)*t3_0+(n1:ℤ)*t3_1+15*t4+6*t5+t6)
 (hsum3:0≤ t0+6*t1+15*t2+17*t3_0+3*t3_1+15*t4+5*t5+d5+t6)
 (hd5:t5≤ d5) {F:SS} (ctx:Z5t F)
 (hcap3:uc3=0∨(uc3=1∧uN 12 F)∨(uc3=2∧uN 8 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=6:=by rfl) (hws:b.ws.length=6:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+6*b.wo=b.W:=by rfl) (jE:Z4Y tag=6:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE|>.trans hbr.symm;have hM:ms.toFinset.card=6:=(qT hn).trans (hr.trans hbr)
 have v6:ms.toFinsetᶜ.card=6:=by rw[qu,qCf,hM]
 have v1:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);have v0:b.ws.length=b.r:=hws.trans hbr.symm;have v11:∀ K⊆ms.toFinsetᶜ,K.card=3->uc3≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc3=2 then 3 else 2):=
  fun K hK=>by
   rcases hcap3 with rfl|⟨rfl,h⟩|⟨rfl,h⟩
   · exact Z4V (Or.inr (Or.inr rfl)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h⟩⟩)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,h⟩⟩)) hK
 apply ctx.hno;refine Z7 hn (hr.trans hbr) hws hWsum hWpos ?_;rw[Y6 ms.toFinset hM];simp only[show 12-6+1=7 from rfl,qSg,sum_range_zero,zero_add];have hk0:=Z4a c0 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk1:=Z4a c1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk2:=Z4a c2 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK);have v5:=Z1A c3_0 c3_1 hn hr hbr v0 ctx jC v1 v11;have hk4:=Z4a c4 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v3:=Z4a c5 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v2:=Z1A c5 c5_l1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk6:=Z4a c6 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);dsimp only at v5 v2;simp only[show (12-6:ℕ).choose 0=1 from rfl,show (12-6:ℕ).choose 1=6 from rfl,
  show (12-6:ℕ).choose 2=15 from rfl,show (12-6:ℕ).choose 3=20 from rfl,
  show (12-6:ℕ).choose 4=15 from rfl,show (12-6:ℕ).choose 5=6 from rfl,
  show (12-6:ℕ).choose 6=1 from rfl,q2,q1] at hk0 hk1 hk2 v5 hk4 v3 v2 hk6
 set K3F:=(ms.toFinsetᶜ.powersetCard 3).filter (fun K=>K∈F)
 have hK3_le:K3F.card≤ 3:=by
  by_contra! hgt;obtain ⟨A,B,C,D,hA,hB,hC,hD,hAB,hAC,hAD,hBC,hBD,hCD⟩:=Zq hgt;obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hBp,hBF⟩:=qF.mp hB;obtain ⟨hCp,hCF⟩:=qF.mp hC;obtain ⟨hDp,hDF⟩:=qF.mp hD;obtain ⟨hAM,hAc⟩:=qP.mp hAp;obtain ⟨hBM,hBc⟩:=qP.mp hBp;obtain ⟨hCM,hCc⟩:=qP.mp hCp;obtain ⟨hDM,hDc⟩:=qP.mp hDp;exact ctx.nq4 ⟨A,hAF,B,hBF,C,hCF,D,hDF,hAB,hAC,hAD,hBC,hBD,hCD,hAc,hBc,hCc,hDc,
   v6 ▸ qL (qUs (qUs (qUs hAM hBM) hCM) hDM)⟩
 by_cases hle2:K3F.card≤ 2
 · have v8:=hsum2 K3F.card hle2;omega
 · have v7:K3F.card=3:=by omega
   obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩:=Zd (by omega:3≤ K3F.card);obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hBp,hBF⟩:=qF.mp hB;obtain ⟨hCp,hCF⟩:=qF.mp hC;obtain ⟨hAM,hAc⟩:=qP.mp hAp;obtain ⟨hBM,hBc⟩:=qP.mp hBp;obtain ⟨hCM,hCc⟩:=qP.mp hCp;have hnu:¬ (A∪B∪C).card≤ 5:=fun hu=>ctx.nq3 ⟨A,hAF,B,hBF,C,hCF,hAB,hAC,hBC,hAc,hBc,hCc,hu⟩
   have v10:∃ U∈ms.toFinsetᶜ.powersetCard 5,U∈F:=by
    rcases Z1 v6 hAM hBM hCM hAc hBc hCc hAB hAC hBC hnu with h|h|h
    · exact ⟨A∪B,qP.mpr ⟨qUs hAM hBM,h⟩,ctx.huc A hAF B hBF⟩
    · exact ⟨A∪C,qP.mpr ⟨qUs hAM hCM,h⟩,ctx.huc A hAF C hCF⟩
    · exact ⟨B∪C,qP.mpr ⟨qUs hBM hCM,h⟩,ctx.huc B hBF C hCF⟩
   obtain ⟨U,hUp,hUF⟩:=v10;set K5F:=(ms.toFinsetᶜ.powersetCard 5).filter (fun K=>K∈F);have v9:1≤ K5F.card:=qr.mpr ⟨U,qF.mpr ⟨hUp,hUF⟩⟩
   have h5_mul:d5-t5≤ (K5F.card:ℤ)*d5-(K5F.card:ℤ)*t5:=by
    simpa[mul_sub,one_mul] using
     mul_le_mul_of_nonneg_right (by exact_mod_cast v9:(1:ℤ)≤ K5F.card) (sub_nonneg.mpr hd5)
   have v4:(K3F.card:ℤ)=3:=by exact_mod_cast v7
   rw[v4] at v5;rw[sub_mul] at v2;have v8:=hsum3;omega
lemma Z4b {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ}
 {t0 t1 t2 t3_0 t3_1 t4 t5 d5 t6 d6 t7:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2)
 (c3_0:Z5e b tg 3 uc3 false true t3_0) (c3_1:Z5e b tg 3 uc3 true false t3_1)
 (c4:Z5e b tg 4 0 false false t4)
 (c5:Z5e b tg 5 0 false false t5) (c5_l1:Z5e b tg 5 0 true false d5)
 (c6:Z5e b tg 6 0 false false t6) (c6_l1:Z5e b tg 6 0 true false d6)
 (c7:Z5e b tg 7 0 false false t7)
 (hsum:∀ m p5 p6:ℤ,
  (230-96*m+60*p5+116*p6≥0∧30-12*m+12*p5+24*p6≥0∧
   72-2*m+46*p5+90*p6≥0)->
  0≤ t0+7*t1+21*t2+(35-m)*t3_0+m*t3_1+35*t4+
   (21-p5)*t5+p5*d5+(7-p6)*t6+p6*d6+t7)
 {F:SS} (ctx:Z5t F)
 (hcap3:uc3=0∨(uc3=1∧uN 12 F)∨(uc3=2∧uN 8 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=5:=by rfl) (hws:b.ws.length=5:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+7*b.wo=b.W:=by rfl) (jE:Z4Y tag=5:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE|>.trans hbr.symm;have hM:ms.toFinset.card=5:=(qT hn).trans (hr.trans hbr)
 have v9:ms.toFinsetᶜ.card=7:=by rw[qu,qCf,hM]
 have v1:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);have v0:b.ws.length=b.r:=hws.trans hbr.symm;have v10:∀ K⊆ms.toFinsetᶜ,K.card=3->uc3≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc3=2 then 3 else 2):=
  fun K hK=>by
   rcases hcap3 with rfl|⟨rfl,h⟩|⟨rfl,h⟩
   · exact Z4V (Or.inr (Or.inr rfl)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h⟩⟩)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,h⟩⟩)) hK
 apply ctx.hno;refine Z7 hn (hr.trans hbr) hws hWsum hWpos ?_;rw[Y6 ms.toFinset hM];simp only[show 12-5+1=8 from rfl,qSg,sum_range_zero,zero_add];have hk0:=Z4a c0 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk1:=Z4a c1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk2:=Z4a c2 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK);have v6:=Z1A c3_0 c3_1 hn hr hbr v0 ctx jC v1 v10;have hk4:=Z4a c4 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v8:=Z1A c5 c5_l1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v7:=Z1A c6 c6_l1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk7:=Z4a c7 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);dsimp only at v6 v8 v7;simp only[show (12-5:ℕ).choose 0=1 from rfl,show (12-5:ℕ).choose 1=7 from rfl,
  show (12-5:ℕ).choose 2=21 from rfl,show (12-5:ℕ).choose 3=35 from rfl,
  show (12-5:ℕ).choose 4=35 from rfl,show (12-5:ℕ).choose 5=21 from rfl,
  show (12-5:ℕ).choose 6=7 from rfl,show (12-5:ℕ).choose 7=1 from rfl,
  q2,q1] at hk0 hk1 hk2 v6 hk4 v8 v7 hk7
 set K3F:=(ms.toFinsetᶜ.powersetCard 3).filter (fun K=>K∈F);set K5F:=(ms.toFinsetᶜ.powersetCard 5).filter (fun K=>K∈F);set K6F:=(ms.toFinsetᶜ.powersetCard 6).filter (fun K=>K∈F);let ks:=ms.toFinsetᶜ.toList;have v5:ks.Nodup:=qv _
 have v4:ks.length=7:=by rw[q3,v9]
 have v3:ks.toFinset=ms.toFinsetᶜ:=by ext x;simp[ks]
 have v2:=Q0 v5 v4 ctx.huc ctx.nq3 ctx.nq4;dsimp only at v2;rw[v3] at v2;have hcomb:=hsum K3F.card K5F.card K6F.card v2;omega
lemma YE {b:Z4w} (tag:ℕ) {F:SS}
 (ctx:Z5t F) (jE:Z4Y tag=b.r)
 (jD:Z3Q tag=b.gS) (hws:b.ws.length=b.r) (hWpos:0 < b.W)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W) (tfn:ℕ->ℤ)
 (hfib:∀ (ms:LF) (K:SF),ms.Nodup->ms.length=b.r->
  (∀ g∈b.gS,Z3L ms g∈F)->K⊆ms.toFinsetᶜ->
  tfn K.card≤ ∑ A∈pF F ms.toFinset K,
   (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)))
 (hsum:(0:ℤ)≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*tfn k):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE;have v0:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);apply ctx.hno;refine Z7 hn hr hws hWsum hWpos ?_;exact Zz ms.toFinset ((qT hn).trans hr) _ tfn
  (fun K hK=>hfib ms K hn hr v0 hK) hsum
lemma Z4c {b:Z4w} (tag:ℕ) (tg:LN) (r:ℕ) {uc3:ℕ}
 (tfn:ℕ->ℤ)
 (hc:∀ k≤ 12-r,Z5e b tg k (if k=2 then 1 else if k=3 then uc3 else 0) false false (tfn k))
 (hsum:0≤ ∑ k∈range (12-r+1),((12-r).choose k:ℤ)*tfn k)
 {F:SS} (ctx:Z5t F) (hcap3:uc3=0∨(uc3=1∧uN 12 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F) (hbr:b.r=r:=by rfl) (hws:b.ws.length=r:=by rfl)
 (hWpos:0 < b.W:=by decide) (hWsum:b.ws.sum+(12-r)*b.wo=b.W:=by rfl)
 (jE:Z4Y tag=r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 refine YE tag ctx (jE.trans hbr.symm) jD (hws.trans hbr.symm)
  hWpos (by rw[hbr];exact hWsum) tfn ?_ (by rw[hbr];exact hsum)
 intro ms K hn hr hgF hK;have v0:K.card≤ 12-r:=(by rw[qu,qCf,qT hn,hr,hbr]:ms.toFinsetᶜ.card=12-r)▸ qL hK;refine Z49 (hc K.card v0) hn hr (hws.trans hbr.symm) ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hK rfl ?_ (by simp) (by simp);intro huc0;by_cases hk2:K.card=2
 · have h:=Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK hk2 huc0;simpa[hk2] using h
 · by_cases hk3:K.card=3
   · rcases hcap3 with rfl|⟨rfl,h12⟩
     · simp[hk3] at huc0
     · have h:=Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h12⟩⟩)) hK hk3 (by simp);simpa[hk3] using h
   · simp[hk2,hk3] at huc0
def k1j {b cg pt tg xs} (hk:KOk b cg pt tg xs) (hpt:pt=mNP b.r b.pS)
 {i k uc:ℕ} (hkf:(match xs[i]? with | some (kf,_,_)=>kf==k+32*(uc+1) | none=>ff)=tt) (hklt:k < 32) (huc:uc < 4):
 Z5e b tg k uc false false (k2v xs i):=by
 cases hx:xs[i]? with
 | none=>simp[hx] at hkf
 | some x=>
  rcases x with ⟨kf,ws,pn⟩;simp only[hx,qBi] at hkf;rw[hkf] at hx
  have hm:(k+32*(uc+1)) % 32=k:=by omega
  have hd:(k+32*(uc+1)) / 32=uc+1:=by omega
  have h:=gK hk.1 hk.2 i hx hpt;rw[hm,hd] at h
  have hc:C b k tg (uc+1)=⟨b,k,tg,(C b k tg (uc+1)).tB,3,uc,false,false⟩:=by
   dsimp[C]
   have h1:Nat.beq (uc+1) 0=false:=by rw[Bool.eq_false_iff];simp[Nat.beq_eq]
   have h2:Nat.beq (uc+1) 17=false:=by rw[Bool.eq_false_iff];simp[Nat.beq_eq];omega
   have h3:uc % 4=uc:=Nat.mod_eq_of_lt huc
   have h4:uc / 4=0:=Nat.div_eq_of_lt huc
   have h5:uc / 8=0:=Nat.div_eq_of_lt (by omega)
   simp[h1,h2,h3,h4,h5];rfl
  simpa[k2v,hx] using ck1 h hc
lemma Z1all {b cg pt tg xs} (tag:ℕ) (hk:KOk b cg pt tg xs) {uc3:ℕ}
 {F:SS} (ctx:Z5t F) (hcap3:uc3=0∨(uc3=1∧uN 12 F)) (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hws:b.ws.length=b.r:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W:=by rfl) (jE:Z4Y tag=b.r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hkf:(List.range (12-b.r+1)).all (fun k=>match xs[k]? with | some (kf,_,_)=>kf==k+32*((if k=2 then 1 else if k=3 then uc3 else 0)+1) | none=>ff)=tt:=by decide)
 (hsum:0≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*k2v xs k:=by decide):uN tag F:=
 Z4c tag tg b.r (k2v xs) (fun k hk'=>k1j hk hpt (qE.mp hkf k (qR.mpr (by omega))) (by omega) (by rcases hcap3 with rfl|⟨rfl,_⟩<;>split_ifs<;>omega)) hsum ctx hcap3 jC rfl hws hWpos hWsum jE jD
lemma Z1ov2 {b cg pt tg xs} (tag:ℕ) (hk:KOk b cg pt tg xs) {t2:ℤ} (c2:Z5e b tg 2 1 false false t2) {uc3:ℕ}
 {F:SS} (ctx:Z5t F) (hcap3:uc3=0∨(uc3=1∧uN 12 F)) (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hws:b.ws.length=b.r:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W:=by rfl) (jE:Z4Y tag=b.r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hkf:(List.range (12-b.r+1)).all (fun k=>if k=2 then tt else match xs[if k < 2 then k else k-1]? with | some (kf,_,_)=>kf==k+32*((if k=3 then uc3 else 0)+1) | none=>ff)=tt:=by decide)
 (hsum:0≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*(if k=2 then t2 else k2v xs (if k < 2 then k else k-1)):=by decide):uN tag F:=
 Z4c tag tg b.r (fun k=>if k=2 then t2 else k2v xs (if k < 2 then k else k-1))
  (fun k hk'=>by
   by_cases h2:k=2;· subst h2;simpa using c2
   have h1:=qE.mp hkf k (qR.mpr (by omega))
   simp only[h2,↓reduceIte] at h1 ⊢
   exact k1j hk hpt h1 (by omega) (by rcases hcap3 with rfl|⟨rfl,_⟩<;>split_ifs<;>omega)) hsum ctx hcap3 jC rfl hws hWpos hWsum jE jD
lemma h1_a {F:SS} (v1:Z5t F):uN 1 F∧uN 2 F∧uN 4 F∧uN 5 F:=by
 have v0:=Z4b 1 [34,35] (u1 k11 0) (u1 k11 1) (u1 k11 2) (u1 k11 3) (u1 k11 4) (u1 k11 5) (u1 k11 6) (u1 k11 9) (u1 k11 7) (u1 k11 10) (u1 k11 8) (fun m p5 p6 ⟨h1,_,_⟩=>by omega) v1 (Or.inl rfl) (Z5u v1.nq3 v1.nq4)
 have v4:=Z1B 2 [34,35] (u1 k12 0) (u1 k12 1) (u1 k12 2) (u1 k12 3) (u1 k12 4) (u1 k12 5) (u1 k12 6) (u1 k12 8) (u1 k12 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inl rfl) (Z5u v1.nq3 v1.nq4)
 have nf3:=Z1B 3 [2,34,35] (u1 k13 0) (u1 k13 1) (u1 k13 2) (u1 k13 3) (u1 k13 4) (u1 k13 5) (u1 k13 6) (u1 k13 8) (u1 k13 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inl rfl) (pc v4 (Z5u v1.nq3 v1.nq4))
 have v2:=Z4b 4 [3,34,35] (u1 k14 0) (u1 k14 1) (u1 k14 2) (u1 k14 3) (u1 k14 4) (u1 k14 5) (u1 k14 6) (u1 k14 9) (u1 k14 7) (u1 k14 10) (u1 k14 8) (fun m p5 p6 ⟨_,h2,_⟩=>by omega) v1 (Or.inl rfl) (pc nf3 (Z5u v1.nq3 v1.nq4))
 have v5:=Z1B 5 [1,2,3,4,34] (u1 k15 0) (u1 k15 1) (u1 k15 2) (u1 k15 3) (u1 k15 4) (u1 k15 5) (u1 k15 6) (u1 k15 8) (u1 k15 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inl rfl) (pc v0 (pc v4 (pc nf3 (pc v2 (pq3 v1.nq3)))))
 exact ⟨v0,v4,v2,v5⟩
lemma h1_b {F:SS} (v1:Z5t F) (v0:uN 1 F) (v2:uN 4 F) (v5:uN 5 F):uN 6 F∧uN 8 F∧uN 9 F∧uN 10 F:=by
 have nf6:=Z3g 6 [1,4,5] (u1 k16 0) (u1 k16 1) (ck1 Z2Q rfl) (ck1 Z2R rfl) (ck1 XR rfl) (u1 k16 2) (u1 k16 3) (fun _ _=>by omega) v1 (Or.inl rfl) (pc v0 (pc v2 (pc v5 pn)))
 have nf7:=Z1all 7 k17 v1 (Or.inl rfl) (pc nf6 (Z5u v1.nq3 v1.nq4))
 have v7:=Z3g 8 [1,4,5,6,7,34] (u1 k18 0) (u1 k18 1) (ck1 Z32 rfl) (ck1 Z33 rfl) (ck1 XS rfl) (u1 k18 2) (u1 k18 3) (fun _ _=>by omega) v1 (Or.inl rfl) (pc v0 (pc v2 (pc v5 (pc nf6 (pc nf7 (pq3 v1.nq3))))))
 have nf9:=Z1B 9 [1,4,5,6,34] (u1 k19 0) (u1 k19 1) (u1 k19 2) (u1 k19 3) (u1 k19 4) (u1 k19 5) (u1 k19 6) (u1 k19 8) (u1 k19 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v0 (pc v2 (pc v5 (pc nf6 (pq3 v1.nq3)))))
 have v16:=Z3g 10 [1,4,5,8,9,34] (u1 k20 0) (u1 k20 1) (ck1 Z0i rfl) (ck1 Z0j rfl) (ck1 X9 rfl) (u1 k20 2) (u1 k20 3) (fun _ _=>by omega) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v0 (pc v2 (pc v5 (pc v7 (pc nf9 (pq3 v1.nq3))))))
 exact ⟨nf6,v7,nf9,v16⟩
lemma h1_c {F:SS} (v1:Z5t F) (v0:uN 1 F) (v2:uN 4 F) (v5:uN 5 F) (v7:uN 8 F) (nf9:uN 9 F) (v16:uN 10 F):uN 12 F∧uN 14 F∧uN 17 F:=by
 have v8:=Z1B 11 [4,5,10,34] (u1 k21 0) (u1 k21 1) (u1 k21 2) (u1 k21 3) (ck1 Xa rfl) (u1 k21 4) (u1 k21 5) (u1 k21 7) (u1 k21 6) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v2 (pc v5 (pc v16 (pq3 v1.nq3))))
 have v3:=Z1B 12 [4,8,9,34] (u1 k22 0) (u1 k22 1) (ck1 Z0v rfl) (u1 k22 2) (u1 k22 3) (u1 k22 4) (u1 k22 5) (u1 k22 7) (u1 k22 6) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v2 (pc v7 (pc nf9 (pq3 v1.nq3))))
 have v17:=Z4b 13 [4,5,11] (u1 k23 0) (u1 k23 1) (u1 k23 2) (u1 k23 3) (u1 k23 4) (u1 k23 5) (u1 k23 6) (u1 k23 9) (u1 k23 7) (u1 k23 10) (u1 k23 8) (fun m p5 p6 ⟨_,_,h3⟩=>by omega) v1 (Or.inr (Or.inl ⟨rfl,v3⟩)) (pc v2 (pc v5 (pc v8 pn)))
 have v10:=Z3g 14 [1,4,5,11,12,13,34] (u1 k24 0) (u1 k24 1) (ck1 Z0K rfl) (u1 k24 2) (u1 k24 3) (u1 k24 4) (u1 k24 5) (fun _ _=>by omega) v1 (Or.inr (Or.inl ⟨rfl,v3⟩)) (pc v0 (pc v2 (pc v5 (pc v8 (pc v3 (pc v17 (pq3 v1.nq3)))))))
 have v6:=Z1all 17 k25 v1 (Or.inr ⟨rfl,v3⟩) (pc v5 (pc v8 (pq3 v1.nq3)));exact ⟨v3,v10,v6⟩
lemma h1_d {F:SS} (v1:Z5t F) (v2:uN 4 F) (v5:uN 5 F) (v3:uN 12 F) (v10:uN 14 F) (v6:uN 17 F):uN 25 F:=by
 have v9:=Z1all 18 k26 v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v5 (pc v10 (pc v6 (pq3 v1.nq3)))));have v12:=Z1ov2 20 k27 (ck1 Z15 rfl) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v3 (pc v6 (pc v9 pn))));have v15:=Z1all 22 k28 v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v10 (pc v6 (pc v12 (pq3 v1.nq3)))));have v18:=Z1ov2 24 k29 (ck1 Z1k rfl) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v6 (pc v12 (pq3 v1.nq3))));exact Z1all 25 k30 v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v5 (pc v6 (pc v9 (pc v15 (pc v18 pn))))))
lemma h1_main:∀ F:SS,iUC F->∅∈F->univ∈F->(∃ S∈F,S.card=3)->(∀ S∈F,S.Nonempty->3≤ S.card)->
 ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 intro F closed empty full ⟨S,hSF,hSc⟩ low;by_contra hno;have nq3:¬ Z5g F:=fun hq=>hno (Z3H closed hq);have nq4:¬ Z5h F:=fun hq=>hno (Z3I closed nq3 hq);let v1:Z5t F:=⟨hno,closed,empty,full,low,nq3,nq4⟩;obtain ⟨v0,v4,v2,v5⟩:=h1_a v1;obtain ⟨nf6,v7,nf9,v16⟩:=h1_b v1 v0 v2 v5;obtain ⟨v3,v10,v6⟩:=h1_c v1 v0 v2 v5 v7 nf9 v16;apply h1_d v1 v2 v5 v3 v10 v6;refine ⟨by decide,S.toList,S.nodup_toList,by rw[q3,hSc];rfl,fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;subst hg
 have v19:S.toList.length=3:=by rw[q3,hSc]
 have h7:7=2 ^ S.toList.length-1:=by rw[v19];decide
 rw[h7,Xv];simpa using hSF
end UP
namespace UH
open Finset UnionClosed UC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
open scoped Classical
abbrev SS:=UC.SS
abbrev SF:=UC.SF
def ly {α:Type*} (G:Finset (Finset α)) (r:ℕ):Finset (Finset α):=
 G.filter (fun A=>A.card=r)
lemma ZU {α:Type*} [DecidableEq α] (s:Finset α) (p:α->Prop)
 [DecidablePred p] [DecidablePred (fun x=>¬ p x)]:
 (s.filter p).card+(s.filter (fun x=>¬ p x)).card=s.card:=by
 have v1:s.filter p⊆s:=qFs p s
 have v0:s \ s.filter p=s.filter (fun x=>¬ p x):=by
  ext x;simp only[qSd,qF];tauto
 rw[← v0,add_comm];exact card_sdiff_add_card_eq_card v1
lemma mLy {α:Type*} {G:Finset (Finset α)} {r:ℕ} {A:Finset α}:
 A∈ly G r↔A∈G∧A.card=r:=by
 simp[ly]
lemma Zg {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (r:ℕ):
 ly G r⊆M.powersetCard r:=by
 intro A hA;obtain ⟨hAG,hAr⟩:=mLy.mp hA;exact qP.mpr ⟨q7.mp (hGM hAG),hAr⟩
lemma Z3h {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (r:ℕ):
 (ly G r).card≤ M.card.choose r:=
 (qL (Zg hGM r)).trans_eq (qCp r M)
lemma Z3J {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (f:ℕ->ℤ):
 (∑ A∈G,f A.card)=∑ r∈range (M.card+1),((ly G r).card:ℤ)*f r:=by
 have v1:∀ A∈G,A.card∈range (M.card+1):=by
  intro A hA;exact qMr.mpr (Nat.lt_succ_of_le (qL (q7.mp (hGM hA))))
 rw[← qj v1];apply qh rfl;intro r _;change (∑ A∈ly G r,f A.card)=((ly G r).card:ℤ)*f r;have v0:∑ A∈ly G r,f A.card=∑ _A∈ly G r,f r:=
  qh rfl (fun A hA=>by rw[(mLy.mp hA).2])
 rw[v0,sum_const,nsmul_eq_mul]
lemma YF {α:Type*} [DecidableEq α] {M e:Finset α}
 (heM:e⊆M) {r:ℕ} (her:e.card=r) (s:ℕ):
 ((M.powersetCard s).filter (fun T=>e⊆T)).card≤ (M.card-r).choose (s-r):=by
 have v0:((M \ e).powersetCard (s-r)).card=(M.card-r).choose (s-r):=by rw[qCp,qe heM,her]
 rw[← v0];apply card_le_card_of_injOn (fun T=>T \ e)
 · intro T hT;obtain ⟨hTm,heT⟩:=qF.mp hT;obtain ⟨hTM,hTs⟩:=qP.mp hTm;dsimp only;rw[mem_coe,qP];refine ⟨sdiff_subset_sdiff hTM Subset.rfl,?_⟩;rw[qe heT,hTs,her]
 · intro T₁ hT₁ T₂ hT₂ heq;dsimp only at heq;have heT₁:e⊆T₁:=(qF.mp hT₁).2;have heT₂:e⊆T₂:=(qF.mp hT₂).2
   calc T₁=(T₁ \ e)∪e:=(sdiff_union_of_subset heT₁).symm
    _=(T₂ \ e)∪e:=by rw[heq]
    _=T₂:=sdiff_union_of_subset heT₂
lemma ZE {α:Type*} [DecidableEq α] {M e:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (heM:e⊆M)
 {r:ℕ} (her:e.card=r) (s:ℕ) (heG:∀ A∈G,e⊆A):
 (ly G s).card≤ (M.card-r).choose (s-r):=by
 have v0:ly G s⊆(M.powersetCard s).filter (fun T=>e⊆T):=by
  intro A hA;exact qF.mpr ⟨Zg hGM s hA,heG A (mLy.mp hA).1⟩
 exact (qL v0).trans (YF heM her s)
lemma Zh {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (r s a b:ℕ)
 (ha:∀ Q∈M.powersetCard s \ ly G s,
  a≤ ((M.powersetCard r \ ly G r).filter (fun e=>e⊆Q)).card)
 (hb:∀ e∈M.powersetCard r \ ly G r,
  ((M.powersetCard s \ ly G s).filter (fun Q=>e⊆Q)).card≤ b):
 a*(M.card.choose s-(ly G s).card)≤ b*(M.card.choose r-(ly G r).card):=by
 let Cr:=M.powersetCard r \ ly G r;let Cs:=M.powersetCard s \ ly G s
 have v1:Cr.card=M.card.choose r-(ly G r).card:=by
  dsimp[Cr];rw[qe (Zg hGM r),qCp]
 have v0:Cs.card=M.card.choose s-(ly G s).card:=by
  dsimp[Cs];rw[qe (Zg hGM s),qCp]
 rw[← v1,← v0]
 have h1:a*Cs.card≤ ∑ Q∈Cs,(Cr.filter (fun e=>e⊆Q)).card:=by
  have:=sum_le_sum (s:=Cs) (fun Q hQ=>ha Q hQ);simpa[nsmul_eq_mul,qY] using this
 have h2:(∑ Q∈Cs,(Cr.filter (fun e=>e⊆Q)).card)=
  ∑ e∈Cr,(Cs.filter (fun Q=>e⊆Q)).card:=by
  simp only[card_filter];exact sum_comm
 have h3:(∑ e∈Cr,(Cs.filter (fun Q=>e⊆Q)).card)≤ b*Cr.card:=by
  have:=sum_le_sum (s:=Cr) (fun e he=>hb e he);simpa[nsmul_eq_mul,qY] using this
 exact h1.trans (h2.trans_le h3)
lemma ZV {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (r:ℕ) (hr:1≤ r):
 (r.choose (r-1)-1)*(M.card.choose r-(ly G r).card)≤
  (M.card-(r-1))*(M.card.choose (r-1)-(ly G (r-1)).card):=by
 apply Zh hGM (r-1) r (r.choose (r-1)-1) (M.card-(r-1))
 · intro Q hQ;obtain ⟨hQm,hQnot⟩:=qSd.mp hQ;obtain ⟨hQM,hQr⟩:=qP.mp hQm;have v6:Q∉G:=fun h=>hQnot (mLy.mpr ⟨h,hQr⟩);let P:=Q.powersetCard (r-1)
   have hPcard:P.card=r.choose (r-1):=by rw[qCp,hQr]
   have hI:(P.filter (fun e=>e∈ly G (r-1))).card≤ 1:=by
    refine card_le_one.mpr ?_;intro A hA B hB;by_contra hne;obtain ⟨hAP,hAL⟩:=qF.mp hA;obtain ⟨hBP,hBL⟩:=qF.mp hB;obtain ⟨hAQ,hAc⟩:=qP.mp hAP;obtain ⟨hBQ,hBc⟩:=qP.mp hBP;have v3:A ⊂ A∪B:=Finset.ssubset_iff_subset_ne.mpr ⟨qU,fun heq=>by
     have v5:B⊆A:=qUr.trans_eq heq.symm;exact hne (qS v5 (by omega)).symm⟩
    have hlt:=card_lt_card v3;have v1:=qL (qUs hAQ hBQ);have v4:A∪B=Q:=qS (qUs hAQ hBQ) (by omega);exact v6 (v4 ▸ hc A (mLy.mp hAL).1 B (mLy.mp hBL).1)
   have hpart:=ZU P (fun e=>e∈ly G (r-1));have v0:P.filter (fun e=>e∉ly G (r-1))⊆
    (M.powersetCard (r-1)\ ly G (r-1)).filter (fun e=>e⊆Q):=by
    intro e he;obtain ⟨heP,henot⟩:=qF.mp he;obtain ⟨heQ,hec⟩:=qP.mp heP;exact qF.mpr ⟨qSd.mpr ⟨qP.mpr ⟨heQ.trans hQM,hec⟩,henot⟩,heQ⟩
   have v1:=qL v0;omega
 · intro e he;obtain ⟨hem,_⟩:=qSd.mp he;obtain ⟨heM,her⟩:=qP.mp hem;have v0:(M.powersetCard r \ ly G r).filter (fun Q=>e⊆Q)⊆
    (M.powersetCard r).filter (fun Q=>e⊆Q):=
    filter_subset_filter _ sdiff_subset
   have v1:=(qL v0).trans (YF heM her r)
   have v2:r-(r-1)=1:=by omega
   simpa[v2,Nat.choose_one_right] using v1
lemma ZW {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G):
 3*(M.card.choose 4-(ly G 4).card)≤
  ((M.card-2).choose 2)*(M.card.choose 2-(ly G 2).card):=by
 apply Zh hGM 2 4 3 ((M.card-2).choose 2)
 · intro Q hQ;obtain ⟨hQm,hQnot⟩:=qSd.mp hQ;obtain ⟨hQM,hQr⟩:=qP.mp hQm;have v3:Q∉G:=fun h=>hQnot (mLy.mpr ⟨h,hQr⟩);let P:=Q.powersetCard 2
   have hPcard:P.card=6:=by rw[qCp,hQr];decide
   have hI:(P.filter (fun e=>e∈ly G 2)).card≤
    (P.filter (fun e=>e∉ly G 2)).card:=by
    apply card_le_card_of_injOn (fun A=>Q \ A)
    · intro A hA;obtain ⟨hAP,hAL⟩:=qF.mp hA;obtain ⟨hAQ,hAc⟩:=qP.mp hAP
      have v1:Q \ A∈P:=by
       rw[qP];refine ⟨sdiff_subset,?_⟩;rw[qe hAQ,hQr,hAc]
      refine mem_coe.mpr (qF.mpr ⟨v1,fun hcompL=>?_⟩);have v2:A∪(Q \ A)∈G:=hc A (mLy.mp hAL).1 (Q \ A) (mLy.mp hcompL).1;rw[union_sdiff_of_subset hAQ] at v2;exact v3 v2
    · intro A₁ hA₁ A₂ hA₂ heq;dsimp only at heq;have hAQ₁:A₁⊆Q:=(qP.mp (qF.mp hA₁).1).1;have hAQ₂:A₂⊆Q:=(qP.mp (qF.mp hA₂).1).1
      calc A₁=Q \ (Q \ A₁):=(Finset.sdiff_sdiff_eq_self hAQ₁).symm
       _=Q \ (Q \ A₂):=by rw[heq]
       _=A₂:=Finset.sdiff_sdiff_eq_self hAQ₂
   have hpart:=ZU P (fun e=>e∈ly G 2);have v0:P.filter (fun e=>e∉ly G 2)⊆
    (M.powersetCard 2 \ ly G 2).filter (fun e=>e⊆Q):=by
    intro e he;obtain ⟨heP,henot⟩:=qF.mp he;obtain ⟨heQ,hec⟩:=qP.mp heP;exact qF.mpr ⟨qSd.mpr ⟨qP.mpr ⟨heQ.trans hQM,hec⟩,henot⟩,heQ⟩
   have hle:=qL v0;omega
 · intro e he;obtain ⟨hem,_⟩:=qSd.mp he;obtain ⟨heM,her⟩:=qP.mp hem;have v0:(M.powersetCard 4 \ ly G 4).filter (fun Q=>e⊆Q)⊆
    (M.powersetCard 4).filter (fun Q=>e⊆Q):=
    filter_subset_filter _ sdiff_subset
   exact (qL v0).trans (YF heM her 4)
lemma ZA {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hc:iUC G) {B:Finset α}
 (hne:B.Nonempty) (hB:B⊆M.filter (fun x=>{x}∈G)):B∈G:=by
 induction B using Finset.induction_on with
 | empty=>exact (not_nonempty_empty hne).elim
 | @insert x s hx ih=>
  have v0:{x}∈G:=(qF.mp (hB (mem_insert_self x s))).2;by_cases hs:s.Nonempty
  · have v1:s∈G:=ih hs (fun y hy=>hB (mem_insert_of_mem hy));have hu:{x}∪s=insert x s:=singleton_union x s;exact hu ▸ hc {x} v0 s v1
  · rw[not_nonempty_iff_eq_empty.mp hs];exact v0
lemma Xo {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset):
 (M.filter (fun x=>{x}∈G)).card=(ly G 1).card:=by
 have v1:ly G 1=(M.filter (fun x=>{x}∈G)).image (fun x=>{x}):=by
  ext A;constructor
  · intro hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;obtain ⟨x,rfl⟩:=qC1.mp hAc;have v0:x∈M:=qf.mp (q7.mp (hGM hAG));exact qI.mpr ⟨x,qF.mpr ⟨v0,hAG⟩,rfl⟩
  · intro hA;obtain ⟨x,hx,rfl⟩:=qI.mp hA;exact mLy.mpr ⟨(qF.mp hx).2,qw x⟩
 rw[v1,qK _ singleton_injective]
lemma Xp {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (r:ℕ) (hr:1≤ r):
 ((ly G 1).card).choose r≤ (ly G r).card:=by
 let U1:=M.filter (fun x=>{x}∈G);rw[← Xo hGM,← qCp r U1];apply qL;intro B hB;obtain ⟨hBU,hBr⟩:=qP.mp hB;have v0:B.Nonempty:=qr.mp (by omega);exact mLy.mpr ⟨ZA hc v0 hBU,hBr⟩
lemma Zi {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (h1:1≤ (ly G 1).card):
 (ly G 2).card≤ (ly G 3).card+(M.card-1):=by
 obtain ⟨X,hX⟩:=qr.mp (by omega:0 < (ly G 1).card);obtain ⟨hXG,hXc⟩:=mLy.mp hX;obtain ⟨a,rfl⟩:=qC1.mp hXc;have v2:{a}⊆M:=q7.mp (hGM hXG);have hpart:=ZU (ly G 2) (fun B=>a∈B)
 have hwith:((ly G 2).filter (fun B=>a∈B)).card≤ M.card-1:=by
  have v0:(ly G 2).filter (fun B=>a∈B)⊆
   (M.powersetCard 2).filter (fun B=>{a}⊆B):=by
   intro B hB;obtain ⟨hBL,haB⟩:=qF.mp hB;exact qF.mpr ⟨Zg hGM 2 hBL,qf.mpr haB⟩
  have v1:=(qL v0).trans (YF v2 (qw a) 2);simpa[Nat.choose_one_right] using v1
 have hwithout:((ly G 2).filter (fun B=>a∉B)).card≤ (ly G 3).card:=by
  apply card_le_card_of_injOn (fun B=>{a}∪B)
  · intro B hB;obtain ⟨hBL,hnaB⟩:=qF.mp hB;obtain ⟨hBG,hBc⟩:=mLy.mp hBL;dsimp only;rw[mem_coe,mLy];refine ⟨hc {a} hXG B hBG,?_⟩;rw[singleton_union,card_insert_of_notMem hnaB,hBc]
  · intro B₁ hB₁ B₂ hB₂ heq;dsimp only at heq;have hn₁:a∉B₁:=(qF.mp hB₁).2;have hn₂:a∉B₂:=(qF.mp hB₂).2;rw[singleton_union,singleton_union] at heq
    calc B₁=(insert a B₁).erase a:=(erase_insert hn₁).symm
     _=(insert a B₂).erase a:=by rw[heq]
     _=B₂:=erase_insert hn₂
 omega
lemma ZX {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
 (hc:iUC G) (h2:4≤ (ly G 2).card):
 1≤ (ly G 4).card:=by
 obtain ⟨A,hA⟩:=qr.mp (by omega:0 < (ly G 2).card);obtain ⟨hAG,hAc⟩:=mLy.mp hA;let R:=(ly G 2).erase A
 have hRcard:3≤ R.card:=by
  have:=card_erase_add_one hA;dsimp[R];omega
 by_cases h4:∃ B∈R,(A∪B).card=4
 · obtain ⟨B,hBR,hABc⟩:=h4;have v7:B∈G:=(mLy.mp (qMe hBR)).1;exact qr.mpr ⟨A∪B,mLy.mpr ⟨hc A hAG B v7,hABc⟩⟩
 · simp only[not_exists,not_and] at h4
   have h3:∀ B∈R,(A∪B).card=3:=by
    intro B hBR;obtain ⟨v7,hBc⟩:=mLy.mp (qMe hBR);have v3:B≠A:=ne_of_mem_erase hBR;have v1:A ⊂ A∪B:=Finset.ssubset_iff_subset_ne.mpr ⟨qU,fun heq=>by
     have v9:B⊆A:=qUr.trans_eq heq.symm;exact v3 (qS v9 (by omega))⟩
    have v8:=card_lt_card v1;have hle:=card_union_le A B;have hneq:=h4 B hBR;omega
   obtain ⟨B₁,hB₁⟩:=qr.mp (by omega:0 < R.card);let T₁:=A∪B₁;have hT₁c:T₁.card=3:=h3 B₁ hB₁
   have v0:¬ ∀ B∈R,A∪B=T₁:=by
    intro hall
    have v2:R⊆(T₁.powersetCard 2).erase A:=by
     intro B hB;have hBT₁:B⊆T₁:=qUr.trans_eq (hall B hB);exact mem_erase.mpr ⟨ne_of_mem_erase hB,
      qP.mpr ⟨hBT₁,(mLy.mp (qMe hB)).2⟩⟩
    have hAT₁:A∈T₁.powersetCard 2:=qP.mpr ⟨qU,hAc⟩
    have hPcard:((T₁.powersetCard 2).erase A).card=2:=by
     rw[card_erase_of_mem hAT₁,qCp,hT₁c];decide
    have:=qL v2;omega
   simp only[not_forall] at v0;obtain ⟨B₂,hB₂,hneT⟩:=v0;let T₂:=A∪B₂;have hT₂c:T₂.card=3:=h3 B₂ hB₂;have hT₁G:T₁∈G:=hc A hAG B₁ (mLy.mp (qMe hB₁)).1;have hT₂G:T₂∈G:=hc A hAG B₂ (mLy.mp (qMe hB₂)).1;have v1:T₁ ⊂ T₁∪T₂:=Finset.ssubset_iff_subset_ne.mpr ⟨qU,fun heq=>by
    have v6:T₂⊆T₁:=qUr.trans_eq heq.symm;exact hneT (qS v6 (by rw[hT₁c,hT₂c]))⟩
   have v8:=card_lt_card v1
   have hinter:2≤ (T₁∩T₂).card:=by
    have v5:A⊆T₁∩T₂:=subset_inter qU qU;exact hAc ▸ qL v5
   have hsum:=qCa T₁ T₂
   have v4:(T₁∪T₂).card=4:=by omega
   exact qr.mpr ⟨T₁∪T₂,mLy.mpr ⟨hc T₁ hT₁G T₂ hT₂G,v4⟩⟩
lemma Z0 {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (h1:(ly G 1).card=4) (h2:7≤ (ly G 2).card):
 2≤ (ly G 4).card:=by
 let U1:=M.filter (fun x=>{x}∈G);have v3:U1.card=4:=(Xo hGM).trans h1;have v10:U1∈G:=ZA hc (qr.mp (by omega)) Subset.rfl;have v9:U1∈ly G 4:=mLy.mpr ⟨v10,v3⟩
 have v1:¬ ly G 2⊆U1.powersetCard 2:=by
  intro hsub;have hle:=qL hsub;rw[qCp,v3] at hle
  have:Nat.choose 4 2=6:=by decide
  omega
 obtain ⟨B,hBL,hBnP⟩:=not_subset.mp v1;obtain ⟨hBG,hBc⟩:=mLy.mp hBL;have v0:¬ B⊆U1:=fun hsub=>hBnP (qP.mpr ⟨hsub,hBc⟩)
 have v4:2≤ (U1 \ B).card:=by
  have hpart:=card_sdiff_add_card_inter U1 B;have hinter:(U1∩B).card≤ 2:=hBc ▸ qL inter_subset_right;omega
 obtain ⟨C,hCU1B,hCc⟩:=exists_subset_card_eq v4;have hCG:C∈G:=ZA hc (qr.mp (by omega)) (hCU1B.trans sdiff_subset);have v6:Disjoint B C:=disjoint_of_subset_right hCU1B disjoint_sdiff_self_right
 have v7:(B∪C).card=4:=by rw[qCu v6,hBc,hCc]
 have v8:B∪C∈ly G 4:=mLy.mpr ⟨hc B hBG C hCG,v7⟩;have hne:B∪C≠U1:=fun heq=>v0 (qU.trans_eq heq)
 have v5:({U1,B∪C}:Finset (Finset α))⊆ly G 4:=by
  intro X hX;rcases qo.mp hX with rfl|hX2
  · exact v9
  · rw[qb.mp hX2];exact v8
 have v2:({U1,B∪C}:Finset (Finset α)).card=2:=card_pair hne.symm;exact v2 ▸ qL v5
lemma VH {n1 n2:ℕ} (h1:n1≤ 5) (hs2:n1.choose 2≤ n2):
 n1≤ 1∨(n1=2∧1≤ n2)∨(n1=3∧3≤ n2)∨(n1=4∧6≤ n2)∨(n1=5∧10≤ n2):=by
 interval_cases n1<;>simp only[Nat.choose] at hs2<;>omega
lemma VI {n1 n2 n3 n4:ℕ} (h1:n1≤ 6)
 (hs2:n1.choose 2≤ n2) (hs3:n1.choose 3≤ n3) (hs4:n1.choose 4≤ n4):
 n1≤ 1∨(n1=2∧1≤ n2)∨(n1=3∧3≤ n2∧1≤ n3)∨
  (n1=4∧6≤ n2∧4≤ n3∧1≤ n4)∨
  (n1=5∧10≤ n2∧10≤ n3∧5≤ n4)∨
  (n1=6∧15≤ n2∧20≤ n3∧15≤ n4):=by
 interval_cases n1<;>simp only[Nat.choose] at hs2 hs3 hs4<;>omega
abbrev s2 (n0 n1 n2 n3 n4 n5 k:ℕ):ℤ:=
 (((((n0:ℤ)*(2*((k:ℤ)+2*0)-17)+(n1:ℤ)*(2*((k:ℤ)+2*1)-17))+(n2:ℤ)*(2*((k:ℤ)+2*2)-17))+
  (n3:ℤ)*(2*((k:ℤ)+2*3)-17))+(n4:ℤ)*(2*((k:ℤ)+2*4)-17))+(n5:ℤ)*(2*((k:ℤ)+2*5)-17)
lemma zIa (n0 n1 n2 n3 n4 n5 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn5:1≤ n5) (ub0:n0≤ 1) (v1:n1≤ 5) (ub2:n2≤ 10)
 (ub3:n3≤ 10) (ub4:n4≤ 5) (ub5:n5≤ 1) (hl23:2*(10-n3)≤ 3*(10-n2))
 (hl34:3*(5-n4)≤ 2*(10-n3)) (hl24:3*(5-n4)≤ 3*(10-n2))
 (he1:4≤ n2->1≤ n4) (h123:1≤ n1->n2≤ n3+4) (v3:n1.choose 2≤ n2)
 (hz0:k < 5->n0=0) (hz1:k < 4->n1=0) (hz2:k < 3->n2=0) (hz3:k < 2->n3=0) (hk4:k=4->n1≤ 1):
 (0:ℤ)≤ s2 n0 n1 n2 n3 n4 n5 k:=by
 dsimp only[s2]
 interval_cases k <;> (try have:=hz0 (by omega)) <;> (try have:=hz1 (by omega)) <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> (try have:=hk4 rfl) <;>
  (try (have hcc:=VH v1 v3;rcases hcc with h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)) <;> omega
abbrev s3 (n0 n1 n2 n3 n4 n5 n6 k:ℕ):ℤ:=
 ((((((n0:ℤ)*(2*((k:ℤ)+3*0)-24)+(n1:ℤ)*(2*((k:ℤ)+3*1)-24))+(n2:ℤ)*(2*((k:ℤ)+3*2)-24))+
  (n3:ℤ)*(2*((k:ℤ)+3*3)-24))+(n4:ℤ)*(2*((k:ℤ)+3*4)-24))+(n5:ℤ)*(2*((k:ℤ)+3*5)-24))+(n6:ℤ)*(2*((k:ℤ)+3*6)-24)
lemma j1 (n0 n1 n2 n3 n4 n5 n6 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn6:1≤ n6) (hn5:2≤ n5)
 (ub0:n0≤ 1) (ub1:n1≤ 6) (ub2:n2≤ 15) (ub3:n3≤ 20) (ub4:n4≤ 15)
 (hl23:2*(20-n3)≤ 4*(15-n2)) (hl34:3*(15-n4)≤ 3*(20-n3)) (hl24:3*(15-n4)≤ 6*(15-n2))
 (he1:4≤ n2->1≤ n4) (he2:n1=4->7≤ n2->2≤ n4)
 (hs2:n1.choose 2≤ n2) (hs3:n1.choose 3≤ n3) (hs4:n1.choose 4≤ n4)
 (hz0:k < 5->n0=0) (hz1:k < 4->n1=0) (hz2:k < 3->n2=0) (hz3:k < 2->n3=0):
 (0:ℤ)≤ s3 n0 n1 n2 n3 n4 n5 n6 k:=by
 dsimp only[s3];have hcc:=VI ub1 hs2 hs3 hs4
 rcases hcc with h|⟨rfl,h⟩|⟨rfl,h1,h2⟩|⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩ <;>
  (interval_cases k <;> (try have:=hz0 (by omega)) <;> (try have:=hz1 (by omega)) <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> omega)
lemma j2 (n0 n1 n2 n3 n4 n5 n6 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn6:1≤ n6) (hn5:1≤ n5)
 (b0:n0=0) (b1:n1≤ 1) (b2:n2≤ 5) (b3:n3≤ 10)
 (hz1:k < 4->n1=0) (hz2:k < 3->n2=0) (hz3:k < 2->n3=0):
 (0:ℤ)≤ s3 n0 n1 n2 n3 n4 n5 n6 k:=by
 dsimp only[s3];interval_cases k <;> (try have:=hz1 (by omega)) <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> omega
lemma j3 (n0 n1 n2 n3 n4 n5 n6 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn6:1≤ n6) (b0:n0=0) (b1:n1=0) (b2:n2≤ 1) (b3:n3≤ 4)
 (hz2:k < 3->n2=0) (hz3:k < 2->n3=0):
 (0:ℤ)≤ s3 n0 n1 n2 n3 n4 n5 n6 k:=by
 dsimp only[s3];interval_cases k <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> omega
lemma Z3i {M:SF} (hM:M.card=5)
 {G:SS} (hGM:G⊆M.powerset) (hc:iUC G)
 (hS:G.Nonempty->M∈G) (k:ℕ) (hk1:1≤ k) (hk6:k≤ 6)
 (hlow:∀ A∈G,5≤ k+A.card)
 (hk4:k=4->(ly G 1).card≤ 1):
 (0:ℤ)≤ ∑ A∈G,(2*((k:ℤ)+2*(A.card:ℤ))-17):=by
 by_cases hne:G.Nonempty
 · have v2:M∈G:=hS hne;have hn5:1≤ (ly G 5).card:=qr.mpr ⟨M,mLy.mpr ⟨v2,hM⟩⟩
   have ub0:(ly G 0).card≤ 1:=by have h:=Z3h hGM 0;simp only[hM,Nat.choose] at h;omega
   have v1:(ly G 1).card≤ 5:=by have h:=Z3h hGM 1;simp only[hM,Nat.choose] at h;omega
   have ub2:(ly G 2).card≤ 10:=by have h:=Z3h hGM 2;simp only[hM,Nat.choose] at h;omega
   have ub3:(ly G 3).card≤ 10:=by have h:=Z3h hGM 3;simp only[hM,Nat.choose] at h;omega
   have ub4:(ly G 4).card≤ 5:=by have h:=Z3h hGM 4;simp only[hM,Nat.choose] at h;omega
   have ub5:(ly G 5).card≤ 1:=by have h:=Z3h hGM 5;simp only[hM,Nat.choose] at h;omega
   have v0:∀ r < 5-k,(ly G r).card=0:=by
    intro r hr;rw[qa,qEm];intro A hA;obtain ⟨hAG,hAr⟩:=mLy.mp hA;have:=hlow A hAG;omega
   have hl23:2*(10-(ly G 3).card)≤ 3*(10-(ly G 2).card):=by
    have h:=ZV hGM hc 3 (by omega);simp only[hM,Nat.choose] at h;omega
   have hl34:3*(5-(ly G 4).card)≤ 2*(10-(ly G 3).card):=by
    have h:=ZV hGM hc 4 (by omega);simp only[hM,Nat.choose] at h;omega
   have hl24:3*(5-(ly G 4).card)≤ 3*(10-(ly G 2).card):=by
    have h:=ZW hGM hc;simp only[hM,Nat.choose] at h;omega
   have he1:4≤ (ly G 2).card->1≤ (ly G 4).card:=ZX hc
   have h123:1≤ (ly G 1).card->(ly G 2).card≤ (ly G 3).card+4:=by
    intro h1;simpa[hM] using Zi hGM hc h1
   have v3:=Xp hGM hc 2 (by omega);rw[Z3J hGM (fun r=>2*((k:ℤ)+2*(r:ℤ))-17),hM];simp only[qSg,sum_range_zero,zero_add];simpa only [s2,q0,q1,q2] using zIa (ly G 0).card (ly G 1).card (ly G 2).card (ly G 3).card (ly G 4).card (ly G 5).card k hk1 hk6 hn5 ub0 v1 ub2 ub3 ub4 ub5 hl23 hl34 hl24 he1 h123 v3 (fun hk=>v0 0 (by omega)) (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega)) hk4
 · rw[not_nonempty_iff_eq_empty.mp hne];simp
def cL (G:SS) (i:ℕ):ℕ:=(ly G i).card
lemma Z3j {M S T:SF} (hM:M.card=6)
 (hSU:S∪T=M) (hSc:S.card=5) (hTc:T.card=5) (hST:S≠T)
 {G:SS} (hGM:G⊆M.powerset) (hc:iUC G)
 (hopS:∀ A∈G,A∪S∈G) (hopT:∀ A∈G,A∪T∈G)
 (k:ℕ) (hk6:k≤ 6)
 (hk0:k=0->∅∈G∧S∈G∧T∈G∧M∈G)
 (hlow:∀ A∈G,(k=0∧A=∅)∨5≤ k+A.card):
 (0:ℤ)≤ ∑ A∈G,(2*((k:ℤ)+3*(A.card:ℤ))-24):=by
 have hSM:S⊆M:=hSU ▸ qU;have hTM:T⊆M:=hSU ▸ qUr;by_cases hkzero:k=0
 · subst hkzero;obtain ⟨heG,hSG,hTG,hMG⟩:=hk0 rfl
   have hn5:2≤ (ly G 5).card:=by
    have v9:({S,T}:SS)⊆ly G 5:=by
     intro X hX;rcases qo.mp hX with rfl|hX2
     · exact mLy.mpr ⟨hSG,hSc⟩
     · rw[qb.mp hX2];exact mLy.mpr ⟨hTG,hTc⟩
    exact (card_pair hST)▸ qL v9
   have hn6:1≤ (ly G 6).card:=qr.mpr ⟨M,mLy.mpr ⟨hMG,hM⟩⟩
   have ub0:(ly G 0).card≤ 1:=by simpa[hM] using Z3h hGM 0
   have z1:(ly G 1).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   have z2:(ly G 2).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   have z3:(ly G 3).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   have z4:(ly G 4).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   rw[Z3J hGM (fun r=>2*(((0:ℕ):ℤ)+3*(r:ℤ))-24),hM];simp only[qSg,sum_range_zero,zero_add];omega
 have hk1:1≤ k:=by omega
 by_cases hne:G.Nonempty
 · obtain ⟨A₀,hA₀⟩:=hne
   have hMG:M∈G:=by
    have h1:=hopT (A₀∪S) (hopS A₀ hA₀)
    have heq:(A₀∪S)∪T=M:=by rw[union_assoc,hSU,union_eq_right.mpr (q7.mp (hGM hA₀))]
    exact heq ▸ h1
   have hn6:1≤ (ly G 6).card:=qr.mpr ⟨M,mLy.mpr ⟨hMG,hM⟩⟩
   have v0:∀ r < 5-k,(ly G r).card=0:=by
    intro r hr;rw[qa,qEm];intro A hA;obtain ⟨hAG,hAr⟩:=mLy.mp hA;rcases hlow A hAG with ⟨hkz,_⟩|hge
    · exact (hkzero hkz).elim
    · omega
   have v8:(M \ S).card=1:=by rw[qe hSM,hM,hSc]
   have v7:(M \ T).card=1:=by rw[qe hTM,hM,hTc]
   obtain ⟨b,hb⟩:=qC1.mp v8;obtain ⟨a,ha⟩:=qC1.mp v7;have hbM:{b}⊆M:=hb ▸ sdiff_subset;have haM:{a}⊆M:=ha ▸ sdiff_subset
   have v2:a≠b:=by
    intro heq;apply hST
    calc S=M \ (M \ S):=(Finset.sdiff_sdiff_eq_self hSM).symm
     _=M \ (M \ T):=by rw[hb,ha,heq]
     _=T:=Finset.sdiff_sdiff_eq_self hTM
   have v6:S∉G->∀ A∈G,{b}⊆A:=by
    intro hSnG A hAG;rw[qf];by_contra hbnA
    have hAS:A⊆S:=by
     intro x hxA;have v3:x∈M:=q7.mp (hGM hAG) hxA;by_contra hxnS;have v17:x∈M \ S:=qSd.mpr ⟨v3,hxnS⟩;rw[hb,qb] at v17;exact hbnA (v17 ▸ hxA)
    have:A∪S=S:=union_eq_right.mpr hAS;exact hSnG (this ▸ hopS A hAG)
   have v5:T∉G->∀ A∈G,{a}⊆A:=by
    intro hTnG A hAG;rw[qf];by_contra hanA
    have hAT:A⊆T:=by
     intro x hxA;have v3:x∈M:=q7.mp (hGM hAG) hxA;by_contra hxnT;have v13:x∈M \ T:=qSd.mpr ⟨v3,hxnT⟩;rw[ha,qb] at v13;exact hanA (v13 ▸ hxA)
    have:A∪T=T:=union_eq_right.mpr hAT;exact hTnG (this ▸ hopT A hAG)
   rw[Z3J hGM (fun r=>2*((k:ℤ)+3*(r:ℤ))-24),hM];simp only[qSg,sum_range_zero,zero_add];let c0:=cL G 0;let c1:=cL G 1;let c2:=cL G 2;let c3:=cL G 3;let c4:=cL G 4;let c5:=cL G 5;let c6:=cL G 6;by_cases hSG:S∈G
   · by_cases hTG:T∈G
     ·
      have hn5:2≤ (ly G 5).card:=by
       have v9:({S,T}:SS)⊆ly G 5:=by
        intro X hX;rcases qo.mp hX with rfl|hX2
        · exact mLy.mpr ⟨hSG,hSc⟩
        · rw[qb.mp hX2];exact mLy.mpr ⟨hTG,hTc⟩
       exact (card_pair hST)▸ qL v9
      have ub0:(ly G 0).card≤ 1:=by have h:=Z3h hGM 0;simp only[hM,Nat.choose] at h;omega
      have ub1:(ly G 1).card≤ 6:=by have h:=Z3h hGM 1;simp only[hM,Nat.choose] at h;omega
      have ub2:(ly G 2).card≤ 15:=by have h:=Z3h hGM 2;simp only[hM,Nat.choose] at h;omega
      have ub3:(ly G 3).card≤ 20:=by have h:=Z3h hGM 3;simp only[hM,Nat.choose] at h;omega
      have ub4:(ly G 4).card≤ 15:=by have h:=Z3h hGM 4;simp only[hM,Nat.choose] at h;omega
      have hl23:2*(20-(ly G 3).card)≤ 4*(15-(ly G 2).card):=by
       have h:=ZV hGM hc 3 (by omega);simp only[hM,Nat.choose] at h;omega
      have hl34:3*(15-(ly G 4).card)≤ 3*(20-(ly G 3).card):=by
       have h:=ZV hGM hc 4 (by omega);simp only[hM,Nat.choose] at h;omega
      have hl24:3*(15-(ly G 4).card)≤ 6*(15-(ly G 2).card):=by
       have h:=ZW hGM hc;simp only[hM,Nat.choose] at h;omega
      have he1:4≤ (ly G 2).card->1≤ (ly G 4).card:=ZX hc;have he2:(ly G 1).card=4->7≤ (ly G 2).card->2≤ (ly G 4).card:=
       Z0 hGM hc
      have hs2:=Xp hGM hc 2 (by omega);have hs3:=Xp hGM hc 3 (by omega);have hs4:=Xp hGM hc 4 (by omega);simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j1 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 hn5 ub0 ub1 ub2 ub3 ub4 hl23 hl34 hl24 he1 he2 hs2 hs3 hs4 (fun hk=>v0 0 (by omega)) (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
     ·
      have v1:∀ A∈G,{a}⊆A:=v5 hTG;have hn5:1≤ (ly G 5).card:=qr.mpr ⟨S,mLy.mpr ⟨hSG,hSc⟩⟩
      have b0:(ly G 0).card=0:=by
       rw[qa,qEm];intro A hA;have:=v1 A (mLy.mp hA).1;have hcA:=(mLy.mp hA).2;have:=qL this;simp[hcA] at this
      have b1:(ly G 1).card≤ 1:=by simpa[hM] using ZE hGM haM (qw a) 1 v1
      have b2:(ly G 2).card≤ 5:=by simpa[hM] using ZE hGM haM (qw a) 2 v1
      have b3:(ly G 3).card≤ 10:=by
       have h:=ZE hGM haM (qw a) 3 v1;simp only[hM,Nat.choose] at h;omega
      simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j2 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 hn5 b0 b1 b2 b3 (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
   · by_cases hTG:T∈G
     ·
      have v1:∀ A∈G,{b}⊆A:=v6 hSG;have hn5:1≤ (ly G 5).card:=qr.mpr ⟨T,mLy.mpr ⟨hTG,hTc⟩⟩
      have b0:(ly G 0).card=0:=by
       rw[qa,qEm];intro A hA;have:=v1 A (mLy.mp hA).1;have hcA:=(mLy.mp hA).2;have:=qL this;simp[hcA] at this
      have b1:(ly G 1).card≤ 1:=by simpa[hM] using ZE hGM hbM (qw b) 1 v1
      have b2:(ly G 2).card≤ 5:=by simpa[hM] using ZE hGM hbM (qw b) 2 v1
      have b3:(ly G 3).card≤ 10:=by
       have h:=ZE hGM hbM (qw b) 3 v1;simp only[hM,Nat.choose] at h;omega
      simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j2 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 hn5 b0 b1 b2 b3 (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
     ·
      have v1:∀ A∈G,({a,b}:SF)⊆A:=by
       intro A hAG x hx;rcases qo.mp hx with rfl|hxb
       · exact qf.mp (v5 hTG A hAG)
       · rw[qb.mp hxb];exact qf.mp (v6 hSG A hAG)
      have v19:({a,b}:SF)⊆M:=by
       intro x hx;rcases qo.mp hx with rfl|hxb
       · exact qf.mp haM
       · rw[qb.mp hxb];exact qf.mp hbM
      have v4:({a,b}:SF).card=2:=card_pair v2
      have b0:(ly G 0).card=0:=by
       rw[qa,qEm];intro A hA;have hle:=qL (v1 A (mLy.mp hA).1);rw[v4,(mLy.mp hA).2] at hle;omega
      have b1:(ly G 1).card=0:=by
       rw[qa,qEm];intro A hA;have hle:=qL (v1 A (mLy.mp hA).1);rw[v4,(mLy.mp hA).2] at hle;omega
      have b2:(ly G 2).card≤ 1:=by simpa[hM] using ZE hGM v19 v4 2 v1
      have b3:(ly G 3).card≤ 4:=by simpa[hM] using ZE hGM v19 v4 3 v1
      simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j3 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 b0 b1 b2 b3 (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
 · rw[not_nonempty_iff_eq_empty.mp hne];simp
def pF (F:SS) (M K:SF):
 SS:=
 (F.filter (fun X=>X \ M=K)).image (fun X=>X∩M)
lemma pFS (F:SS) (M K:SF):
 pF F M K⊆M.powerset:=by
 intro A hA;obtain ⟨X,_,rfl⟩:=qI.mp hA;exact q7.mpr inter_subset_right
lemma YG {F:SS} (hc:iUC F)
 (M K:SF):iUC (pF F M K):=by
 intro A hA B hB;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨Y,hYf,rfl⟩:=qI.mp hB;obtain ⟨hXF,hXK⟩:=qF.mp hXf;obtain ⟨hYF,hYK⟩:=qF.mp hYf;refine qI.mpr ⟨X∪Y,qF.mpr ⟨hc X hXF Y hYF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,hYK,union_idempotent]
 · exact qq X Y M
lemma projFiber_op {F:SS} (hc:iUC F)
 {M V:SF} (hVF:V∈F) (hVM:V⊆M) (K:SF):
 ∀ A∈pF F M K,A∪V∈pF F M K:=by
 intro A hA;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;refine qI.mpr ⟨X∪V,qF.mpr ⟨hc X hXF V hVF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,qi.mpr hVM,union_empty]
 · rw[qq,inter_eq_left.mpr hVM]
lemma mPF {F:SS} {M X:SF}
 (hXF:X∈F):X∩M∈pF F M (X \ M):=
 qI.mpr ⟨X,qF.mpr ⟨hXF,rfl⟩,rfl⟩
lemma Z1H (M:SF) (a:ℕ):
 (∑ i:Fin 12,if i∈M then a else 1)=a*M.card+(12-M.card):=by
 have hpart:=ZU (univ:SF) (·∈M)
 have hm:(univ.filter (·∈M)).card=M.card:=by
  have:univ.filter (·∈M)=M:=by ext i;simp
  rw[this]
 have v0:(univ.filter (·∉M)).card=12-M.card:=by
  have hcard12:(univ:SF).card=12:=by simp
  omega
 calc (∑ i:Fin 12,if i∈M then a else 1)
  = (∑ i∈univ.filter (·∈M),a)+∑ i∈univ.filter (·∉M),1:=by rw[← sum_ite]
  _=(univ.filter (·∈M)).card*a+(univ.filter (·∉M)).card*1:=by simp[sum_const]
  _=a*M.card+(12-M.card):=by rw[hm,v0,qY,Nat.mul_one]
lemma Z3K (M X:SF) (a:ℕ):
 (∑ i∈X,if i∈M then a else 1)=(X \ M).card+a*(X∩M).card:=by
 have v0:X=(X \ M)∪(X∩M):=(qSu X M).symm;have v1:Disjoint (X \ M) (X∩M):=disjoint_sdiff_inter X M
 conv_lhs=>rw[v0]
 rw[sum_union v1]
 have v2:(∑ i∈X \ M,if i∈M then a else 1)=(X \ M).card:=by
  have:(∑ i∈X \ M,if i∈M then a else 1)=∑ _i∈X \ M,1:=
   qh rfl (fun i hi=>if_neg (qSd.mp hi).2)
  simp[this]
 have v3:(∑ i∈X∩M,if i∈M then a else 1)=a*(X∩M).card:=by
  have:(∑ i∈X∩M,if i∈M then a else 1)=∑ _i∈X∩M,a:=
   qh rfl (fun i hi=>if_pos (mem_inter.mp hi).2)
  simp[this,qY]
 rw[v2,v3]
lemma YH (F:SS) (M:SF) (a W:ℕ):
 (∑ X∈F,(2*(((X \ M).card+a*(X∩M).card:ℕ):ℤ)-(W:ℤ)))=
  ∑ K∈Mᶜ.powerset,∑ A∈pF F M K,
   (2*((K.card:ℤ)+(a:ℤ)*(A.card:ℤ))-(W:ℤ)):=by
 have v1:∀ X∈F,X \ M∈Mᶜ.powerset:=by
  intro X _;rw[q7];intro i hi;exact mem_compl.mpr (qSd.mp hi).2
 rw[← qj v1];apply qh rfl;intro K _;have v0:Set.InjOn (fun X:SF=>X∩M)
  (F.filter (fun X=>X \ M=K):Set (SF)):=by
  intro X₁ hX₁ X₂ hX₂ heq;dsimp only at heq;have hK₁:X₁ \ M=K:=(qF.mp hX₁).2;have hK₂:X₂ \ M=K:=(qF.mp hX₂).2
  calc X₁=(X₁ \ M)∪(X₁∩M):=(qSu X₁ M).symm
   _=K∪(X₂∩M):=by rw[hK₁,heq]
   _=(X₂ \ M)∪(X₂∩M):=by rw[hK₂]
   _=X₂:=qSu X₂ M
 dsimp[pF];rw[sum_image v0];apply qh rfl;intro X hX;have v2:X \ M=K:=(qF.mp hX).2;rw[v2]
abbrev fIS:=@UP.fIS
lemma ZY {α:Type*} [DecidableEq α] (K A₁ A₂:Finset α):
 (K∪A₁)∪(K∪A₂)=K∪(A₁∪A₂):=by
 ext x;simp only[mem_union];tauto
lemma cr29 {F:SS} (closed:iUC F) (empty:∅∈F)
 (low:∀ S∈F,S.Nonempty->5≤ S.card)
 {S T:SF} (hSF:S∈F) (hTF:T∈F) (hST:S≠T)
 (hSc:S.card=5) (hTc:T.card=5) (hUc:(S∪T).card=6):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let U:=S∪T;have v0:U.card=6:=hUc;let w:WF:=fun i=>if i∈U then 3 else 1
 have hW:(∑ i:Fin 12,w i)=24:=by
  have v5:=Z1H U 3;rw[v0] at v5;dsimp[w];omega
 refine ⟨w,by omega,fIS F w ?_⟩;have v3:(∑ X∈F,(2*((∑ i∈X,w i:ℕ):ℤ)-((∑ i,w i:ℕ):ℤ)))=
  ∑ X∈F,(2*(((X \ U).card+3*(X∩U).card:ℕ):ℤ)-((24:ℕ):ℤ)):=by
  rw[hW];exact qh rfl (fun X _=>by rw[Z3K U X 3])
 rw[v3,YH F U 3 24];apply sum_nonneg;intro K hK
 have v2:K.card≤ 6:=by
  have v7:K⊆Uᶜ:=q7.mp hK
  have v6:Uᶜ.card=6:=by rw[qu,qCf,hUc]
  exact v6 ▸ qL v7
 apply Z3j hUc rfl hSc hTc hST (pFS F U K)
  (YG closed U K)
  (projFiber_op closed hSF qU K)
  (projFiber_op closed hTF qUr K)
  K.card v2
 · intro hk0;have hKe:K=∅:=qa.mp hk0;subst hKe;have hUF:U∈F:=closed S hSF T hTF;refine ⟨?_,?_,?_,?_⟩
   · simpa using mPF empty (M:=U)
   · have hS1:S \ U=∅:=qi.mpr qU;have hS2:S∩U=S:=inter_eq_left.mpr qU;simpa[hS1,hS2] using mPF hSF (M:=U)
   · have hT1:T \ U=∅:=qi.mpr qUr;have v9:T∩U=T:=inter_eq_left.mpr qUr;simpa[hT1,v9] using mPF hTF (M:=U)
   · have v8:U \ U=∅:=sdiff_self;have hU2:U∩U=U:=inter_self U;simpa[v8,hU2] using mPF hUF (M:=U)
 · intro A hA
   obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;by_cases hXe:X=∅
   · subst hXe;left;simp[← hXK]
   · right
     have hcardX:X.card=K.card+(X∩U).card:=by
      have v1:=(qSu X U).symm;have v4:=disjoint_sdiff_inter X U
      calc X.card=((X \ U)∪(X∩U)).card:=congrArg card v1
       _=(X \ U).card+(X∩U).card:=qCu v4
       _=K.card+(X∩U).card:=by rw[hXK]
     have:=low X hXF (qNe.mpr hXe);omega
lemma cr33 {F:SS} (closed:iUC F) (empty:∅∈F)
 (full:univ∈F) (low:∀ S∈F,S.Nonempty->5≤ S.card)
 (hpair6:¬∃ S∈F,∃ T∈F,S≠T∧S.card=5∧T.card=5∧(S∪T).card=6)
 {S₀:SF} (hS₀F:S₀∈F) (hS₀c:S₀.card=5):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let S:=S₀;have hSF:S∈F:=hS₀F;have v0:S.card=5:=hS₀c;let w:WF:=fun i=>if i∈S then 2 else 1
 have hW:(∑ i:Fin 12,w i)=17:=by
  have v25:=Z1H S 2;rw[v0] at v25;dsimp[w];omega
 refine ⟨w,by omega,fIS F w ?_⟩;have v8:(∑ X∈F,(2*((∑ i∈X,w i:ℕ):ℤ)-((∑ i,w i:ℕ):ℤ)))=
  ∑ X∈F,(2*(((X \ S).card+2*(X∩S).card:ℕ):ℤ)-((17:ℕ):ℤ)):=by
  rw[hW];exact qh rfl (fun X _=>by rw[Z3K S X 2])
 rw[v8,YH F S 2 17]
 have v3:Sᶜ.card=7:=by rw[qu,qCf,v0]
 have heP:(∅:SF)∈Sᶜ.powerset:=empty_mem_powerset _;have v15:Sᶜ∈Sᶜ.powerset:=mem_powerset_self _
 have hne_etop:(∅:SF)≠Sᶜ:=by
  intro heq;have:=congrArg card heq;simp[v3] at this
 let v2:=(Sᶜ.powerset.erase ∅).erase Sᶜ
 have v6:Sᶜ.powerset=insert ∅ (insert Sᶜ v2):=by
  dsimp[v2];rw[insert_erase (mem_erase.mpr ⟨hne_etop.symm,v15⟩),insert_erase heP]
 have hn0:(∅:SF)∉insert Sᶜ v2:=by simp[v2,hne_etop]
 have v12:Sᶜ∉v2:=notMem_erase _ _;rw[v6,sum_insert hn0,sum_insert v12];have hbot:(-14:ℤ)≤ ∑ A∈pF F S ∅,
  (2*(((∅:SF).card:ℤ)+(2:ℤ)*(A.card:ℤ))-17):=by
  have heG:∅∈pF F S ∅:=by simpa using mPF empty (M:=S)
  have v9:S∈pF F S ∅:=by
   have h1:S \ S=∅:=sdiff_self;have h2:S∩S=S:=inter_self S;simpa[h1,h2] using mPF hSF (M:=S)
  have v29:pF F S ∅={∅,S}:=by
   ext A;constructor
   · intro hA
     obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;by_cases v5:X=∅
     · subst v5;simp
     · have hXS:X⊆S:=qi.mp hXK;have hge:=low X hXF (qNe.mpr v5);have hle:=qL hXS;have v24:X=S:=qS hXS (by omega)
       have hIS:X∩S=S:=by rw[v24,inter_self]
       simp[hIS]
   · intro hA
     rcases qo.mp hA with rfl|hA2
     · exact heG
     · rw[qb.mp hA2];exact v9
  have v16:(∅:SF)≠S:=by
   intro heq;have:=congrArg card heq;simp[v0] at this
  rw[v29,sum_pair v16];simp only[card_empty,v0];omega
 have htop:(14:ℤ)≤ ∑ A∈pF F S Sᶜ,
  (2*((Sᶜ.card:ℤ)+(2:ℤ)*(A.card:ℤ))-17):=by
  have v9:S∈pF F S Sᶜ:=by
   have h1:(univ:SF)\ S=Sᶜ:=by ext i;simp
   have h2:(univ:SF)∩S=S:=univ_inter S;simpa[h1,h2] using mPF full (M:=S)
  have hGM:=pFS F S Sᶜ;rw[Z3J hGM (fun r=>2*((Sᶜ.card:ℤ)+(2:ℤ)*(r:ℤ))-17),v3,v0]
  have ub0:(ly (pF F S Sᶜ) 0).card≤ 1:=by
   have h:=Z3h hGM 0;simp only[v0,Nat.choose] at h;omega
  have hn5:1≤ (ly (pF F S Sᶜ) 5).card:=
   qr.mpr ⟨S,mLy.mpr ⟨v9,v0⟩⟩
  simp only[qSg,sum_range_zero,zero_add];omega
 have hmid:(0:ℤ)≤ ∑ K∈v2,∑ A∈pF F S K,
  (2*((K.card:ℤ)+(2:ℤ)*(A.card:ℤ))-17):=by
  apply sum_nonneg;intro K hK;have hK1:K≠Sᶜ:=(mem_erase.mp hK).1;have hK2:K≠∅:=(mem_erase.mp (qMe hK)).1;have v7:K⊆Sᶜ:=q7.mp (qMe (qMe hK));have v10:1≤ K.card:=qr.mpr (qNe.mpr hK2)
  have hk_lt:K.card < 7:=by
   have v18:K ⊂ Sᶜ:=Finset.ssubset_iff_subset_ne.mpr ⟨v7,hK1⟩;exact v3 ▸ card_lt_card v18
  apply Z3i v0 (pFS F S K) (YG closed S K)
   (fun ⟨A,hA⟩=>by
    have:=projFiber_op closed hSF Subset.rfl K A hA;have hAS:A⊆S:=q7.mp (pFS F S K hA)
    rwa[union_eq_right.mpr hAS] at this)
   K.card v10 (by omega)
  · intro A hA;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf
    have v5:X≠∅:=by
     intro heq;subst heq;simp at hXK;exact hK2 hXK.symm
    have hcardX:X.card=K.card+(X∩S).card:=by
     have v1:=(qSu X S).symm;have v14:=disjoint_sdiff_inter X S
     calc X.card=((X \ S)∪(X∩S)).card:=congrArg card v1
      _=(X \ S).card+(X∩S).card:=qCu v14
      _=K.card+(X∩S).card:=by rw[hXK]
    have:=low X hXF (qNe.mpr v5);omega
  · intro hk4;refine card_le_one.mpr ?_;intro A₁ hA₁ A₂ hA₂;by_contra hneA;obtain ⟨hA₁p,hA₁c⟩:=mLy.mp hA₁;obtain ⟨hA₂p,hA₂c⟩:=mLy.mp hA₂;obtain ⟨X₁,hX₁f,hX₁i⟩:=qI.mp hA₁p;obtain ⟨X₂,hX₂f,hX₂i⟩:=qI.mp hA₂p;obtain ⟨hX₁F,hX₁K⟩:=qF.mp hX₁f;obtain ⟨hX₂F,hX₂K⟩:=qF.mp hX₂f
    have hX₁eq:X₁=K∪A₁:=by
     calc X₁=(X₁ \ S)∪(X₁∩S):=(qSu X₁ S).symm
      _=K∪A₁:=by rw[hX₁K,hX₁i]
    have hX₂eq:X₂=K∪A₂:=by
     calc X₂=(X₂ \ S)∪(X₂∩S):=(qSu X₂ S).symm
      _=K∪A₂:=by rw[hX₂K,hX₂i]
    have hA₁S:A₁⊆S:=hX₁i ▸ inter_subset_right;have hA₂S:A₂⊆S:=hX₂i ▸ inter_subset_right;have v4:Disjoint K A₁:=
     disjoint_of_subset_left v7 (disjoint_of_subset_right hA₁S disjoint_compl_left)
    have hd2:Disjoint K A₂:=
     disjoint_of_subset_left v7 (disjoint_of_subset_right hA₂S disjoint_compl_left)
    have hX₁c:X₁.card=5:=by rw[hX₁eq,qCu v4,hk4,hA₁c]
    have hX₂c:X₂.card=5:=by rw[hX₂eq,qCu hd2,hk4,hA₂c]
    have v27:X₁≠X₂:=fun heq=>hneA (by rw[← hX₁i,← hX₂i,heq])
    have v13:(A₁∪A₂).card=2:=by
     obtain ⟨x₁,rfl⟩:=qC1.mp hA₁c;obtain ⟨x₂,rfl⟩:=qC1.mp hA₂c;have v26:x₁≠x₂:=fun h=>hneA (by rw[h]);rw[singleton_union];exact card_pair v26
    have v28:Disjoint K (A₁∪A₂):=disjoint_union_right.mpr ⟨v4,hd2⟩
    have v11:X₁∪X₂=K∪(A₁∪A₂):=by
     rw[hX₁eq,hX₂eq];exact ZY K A₁ A₂
    have v17:(X₁∪X₂).card=6:=by rw[v11,qCu v28,hk4,v13]
    exact hpair6 ⟨X₁,hX₁F,X₂,hX₂F,v27,hX₁c,hX₂c,v17⟩
 simp only[q2];linarith
end UH
theorem UH.h3_main:OMA.R_UnionClosed_union_closed_variants_univ_card_R1.H3:=by
 intro F closed empty full ⟨S₀,hS₀F,T₀,hT₀F,_,hS₀c,_⟩ low;by_cases hpair6:∃ S∈F,∃ T∈F,S≠T∧S.card=5∧T.card=5∧(S∪T).card=6
 · obtain ⟨S,hSF,T,hTF,hST,hSc,hTc,hUc⟩:=hpair6;exact UH.cr29 closed empty low hSF hTF hST hSc hTc hUc
 · exact UH.cr33 closed empty full low hpair6 hS₀F hS₀c
theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.univ_card :=
  OMA.R_UnionClosed_union_closed_variants_univ_card_R1.main
    UP.h1_main UP.h2_main UH.h3_main
