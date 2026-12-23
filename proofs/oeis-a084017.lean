import OMAStatements.S_oeis_a084017
import Mathlib
open Nat renaming digits->G,dvd_of_mod_eq_zero->M,pos_of_ne_zero->ē,digits_zero->t,digits_def'->ñ,lt_irrefl->Č,eq_zero_or_pos->K,ofDigits->H,ofDigits_cons->Þ,min_le_right->ď,div_add_mod->p,mod_lt->l,cast_ofNat->u,cast_add->a,cast_mul->E,cast->Ŷ,Coprime->y,cast_sub->ÿ,le_succ->ŝ,cast_zero->õ,lt_or_ge->Å,gcd->C,gcd_eq_gcd_ab->ő,cast_one->Œ,zero_le->Ú,modEq_iff_dvd'->Ĭ,one_le_pow->S,mul_div_cancel'->Û,gcd_mul_left->ó,pow_sub_one_gcd_pow_sub_one->ă,mul_left_cancel->ĩ,mul_add->Ū,mul_one->ņ,mul_left_comm->Ŕ,mul_sub->ė,exists_eq_succ_of_ne_zero->Ģ,succ_eq_add_one->Ì,coprime_add_mul_right_right->Ą,coprime_one_right->Ğ,pow_mod->ū,sub_add_cancel->Ã,dvd_mul_right->d,ofDigits_append_replicate_zero->ë,ofDigits_append->ð,cast_id->Ŭ,digits_ofDigits->ą,mul_dvd_mul->Ħ,modEq_nine_digits_sum->Į,ModEq->z,mod_eq_zero_of_dvd->Ù,digits_lt_base'->Ō,sub_zero->ť,mod_self->Ŧ,add_zero->ŧ,mod_eq_of_lt->ś,mul_succ->Đ,ofDigits_digits->Ć,dvd_add->Ü,mul_div_cancel->Ŏ,cast_sum->à,cast_pow->Ī,mul_le_mul_left->À,mul_pos->ü,le_mul_of_pos_right->Ç,add_mul_mod_self_left->į,eq_zero_of_not_pos->Ł,dvd_gcd->ģ,Prime->ć,le_of_dvd->é,mul_assoc->ö,gcd_comm->v,gcd_self_add_left->ý,dvd_mul_left->w,mod_modEq->Ă,mod_mod->Ň,mul_dvd_mul_left->í,mod_mod_of_dvd->Ó,pow_succ'->î,dvd_sub->ň,mul_le_mul->k,mul_div_cancel_left->á,le_induction->j,max_eq_left->ċ,base_pow_length_digits_le->Ø,pow_le_pow_left->Ö,pow_lt_pow_iff_right->ê,not_even_iff_odd->ú,lt_two_pow_self->đ,pow_le_pow_right->i,mul_le_mul_right->Ê,sub_le->ŏ,le_mul_of_pos_left->ç,add_mul->Ĳ,divisors->ě,gcd_dvd_left->ô,gcd_dvd_right->h,digits_lt_base->Ė,mul_comm->Ũ,max->ł,lt_pow_self->Ń,le_of_lt->Ŗ,digits_length_le_iff->ĵ,pow_lt_pow_left->ō,ofDigits_singleton->Ĝ,max_eq_right->Ľ,min_le_left->Š,one_mul->ŉ,add_assoc->Ť,zero_add->ũ,succ_le_of_lt->ŗ,strong_induction_on->ľ,digitsAppend->Ġ,pow_dvd_pow->ń,eq_one_of_dvd_coprimes->ĭ,le_of_not_gt->Ŝ
open List renaming takeWhile_cons->Ŋ,cons_append->Ď,range->N,range_succ->Ċ,map_append->Ĥ,length_map->Ë,length_range->É,replicate->Q,replicate_succ->Ĩ,length_singleton->È,reverse_cons->ı,sum_cons->c,length_cons->m,mem_map->Ĉ,length_append->f,length_reverse -> r,length_replicate -> g,sum_append->Á,sum_replicate->â,reverse_append->Â,reverse_replicate->Ę,append_assoc->Ð,mem_append->ò,mem_replicate->ĉ,reverse_reverse->ù,mem_reverse->ĺ,range_add->ţ,range_zero->Ş,map_cons->Ĵ,map_nil->ŀ,sum_nil->ę,sum_reverse->Ñ,mem_singleton->Ô,reverse_singleton->Í,singleton_append->Ý,mem_cons->Ē,not_mem_nil->Ļ,eq_of_mem_replicate->Õ,sum_singleton->ì,cons_ne_nil->ļ,append_nil->ş,length_nil->ħ,length_pos_of_ne_nil->İ,length->Ů
open Or renaming inl->V,inr->B
open Finset renaming range->A,sum_range_succ->T,sum_range_reflect->ĳ,sum_congr->W,mem_range->b,mul_sum->Æ,sum_add_distrib->ä,mem_add->X,mem_singleton->q,add_subset_add_left->ī,add_mem_add->e,mem_singleton_self->Ä,card_le_card->ï,mem_image->ķ,card_image_of_injective->ğ,univ->Ò,eq_of_subset_of_card_le->å,card_univ->ĸ,eq_univ_of_card->Ŀ,card_le_univ->ŋ,range_zero->œ,sum_empty->Ś,card_singleton->þ,mem_univ->û,sum_subset->č,mem_insert->ā,subset_union_left->Ķ,mem_zero->Ű
open Function renaming update->ĥ,update_self->ø,update_of_ne->è,Injective->Ő,comp_def->Ų
open ZMod renaming natCast_self->ß,natCast_eq_natCast_iff->P,card->Ĺ,castHom->F,isUnit_iff_coprime->x,natCast_val->Ï,cast_id->æ,mul_inv_of_unit->Î,val_lt->ŭ,val->Ě,val_natCast->n,natCast_eq_zero_iff->s
open Int renaming ofNat_eq_coe->ř,negSucc->Ņ
open CharP renaming cast_eq_zero->Ĕ,cast_eq_zero_iff->R
open NeZero renaming ne->L,pos->ĕ
open Subsingleton renaming elim->ŕ
open Odd renaming mul->ŷ,pow->ġ
open Fin renaming last->ů,ext->Ÿ,sum_univ_succ->Ř
open Fintype renaming card_le_of_injective->š,card_coe->ų,card_prod->ű,card_fin->Ŵ,ofFinite->ŵ,card->Ź
open QuotientAddGroup renaming mk'->ã,mk'_surjective->ĝ,eq_zero_iff->Ţ
noncomputable abbrev D:=Finset
section
namespace OMA.bc
def H1:Prop:=
 ∀n:ℕ,n≠0->¬10∣n->OMA.S_oeis_a084017.qualifies n
def H2:Prop:=
 ∀n:ℕ,n≠0->10∣n->OMA.S_oeis_a084017.qualifies n
theorem main:H1->H2->type_of%@OMA.S_oeis_a084017.main:=by
 intro h1 h2 n hn
 by_cases an:10∣n
 ·exact h2 n hn an
 ·exact h1 n hn an
end OMA.bc
end
section
section
namespace OMA.aU
def H1:Prop:=
 ∀a b v m:ℕ,m.Coprime 30->1<=a/\b=0/\(11∣m\/101∣m)->
  ∃P z:ℕ,P≠0
    /\z=OMA.S_oeis_a084017.tz (2^a*5^b*3^v*m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*5^b*3^v*m
    /\2^a*5^b*3^v*m∣P*10^z
    /\2^a*5^b*3^v*m∣(G 10 P).sum
def H2:Prop:=
 (∀a b v m:ℕ,m.Coprime 30->1<=a/\b=0/\(11∣m\/101∣m)->
  ∃P z:ℕ,P≠0
    /\z=OMA.S_oeis_a084017.tz (2^a*5^b*3^v*m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*5^b*3^v*m
    /\2^a*5^b*3^v*m∣P*10^z
    /\2^a*5^b*3^v*m∣(G 10 P).sum)->
 ∀n a b v m:ℕ,n=2^a*5^b*3^v*m->m.Coprime 30->
  v=0\/(1<=a/\b=0/\(11∣m\/101∣m))->
  ∃P z:ℕ,P≠0
    /\(0<z->10∣n)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum
def H3:Prop:=
 ∀n a b v m:ℕ,n=2^a*5^b*3^v*m->m.Coprime 30->
  (a=0/\2<=v/\v<=4
      /\¬(8*b+44<=5^b*m*3^(v-2))/\(b≠0\/m≠1))
    \/(1<=a/\1<=b/\2<=v/\v<=4
      /\¬(36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)))
    \/(1<=a/\b=0/\2<=v/\v<=4
      /\¬(4*a+6<=2^a*3^(v-2)*m))
    \/(1<=a/\1<=b/\v=1
      /\¬(4*m+39+36*2^(a-2)+(a+b)
         <=2*(2^a*5^b*m)))
    \/(a=0/\1<=b/\v=1/\¬(4*m+8*b+41<=5^b*m))
    \/(a=0/\b=0/\v=1/\¬(8*((m-1)/9+1)+41<= m))
    \/(2<=a/\b=0/\v=1
      /\¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)))
    \/(a=1/\b=0/\v=1/\¬(8*((m-1)/9+1)+18<=2*m))->
  ∃P z:ℕ,P≠0
    /\z=OMA.S_oeis_a084017.tz n
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum
def H4:Prop:=
 ∀n:ℕ,(∀a b v m:ℕ,n=2^a*5^b*3^v*m->m.Coprime 30->
  v=0
    \/(1<=a/\b=0/\(11∣m\/101∣m))
    \/(a=0/\2<=v/\v<=4
      /\¬(8*b+44<=5^b*m*3^(v-2))/\(b≠0\/m≠1))
    \/(1<=a/\1<=b/\2<=v/\v<=4
      /\¬(36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)))
    \/(1<=a/\b=0/\2<=v/\v<=4
      /\¬(4*a+6<=2^a*3^(v-2)*m))
    \/(1<=a/\1<=b/\v=1
      /\¬(4*m+39+36*2^(a-2)+(a+b)
         <=2*(2^a*5^b*m)))
    \/(a=0/\1<=b/\v=1/\¬(4*m+8*b+41<=5^b*m))
    \/(a=0/\b=0/\v=1/\¬(8*((m-1)/9+1)+41<= m))
    \/(2<=a/\b=0/\v=1
      /\¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)))
    \/(a=1/\b=0/\v=1/\¬(8*((m-1)/9+1)+18<=2*m))->
  ∃P z:ℕ,P≠0
    /\(0<z->10∣n)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum)->
  n≠0->
  ∃P z:ℕ,P≠0
    /\(0<z->10∣n)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum
lemma cz {n:ℕ} (h:¬10∣n):
  OMA.S_oeis_a084017.tz n=0:=by
 have c2:n%10≠0:=fun e=>h (M e)
 show((G 10 n).takeWhile (· =0)).length=0
 cases hd:G 10 n with
 | nil=>rfl
 | cons d ds=>
  have d0:0<n:=ē (fun e=>by
    rw[e,t]at hd
    exact nomatch hd)
  have c0:n%10=d:=by
    have an:=ñ (b:=10) (by norm_num) d0
    rw[hd]at an
    exact(List.cons.inj an).1.symm
  rw[Ŋ]
  have cb:d≠0:=fun e=>c2 (c0.trans e)
  simp[cb]
lemma eR {n:ℕ} (h:0<OMA.S_oeis_a084017.tz n):10∣n:=by
 by_contra hn
 rw[cz hn]at h
 exact Č 0 h
lemma iw {n:ℕ}
  (h:∃P z:ℕ,P≠0
    /\z=OMA.S_oeis_a084017.tz n
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣n)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum:=by
 obtain⟨P,z,hP,hz,c0,hlen,an,hσ⟩:=h
 exact⟨P,z,hP,fun c2=>eR (hz▸c2),c0,hlen,an,hσ⟩
lemma ic {n:ℕ} (an:¬10∣n)
  (h:∃P z:ℕ,P≠0
    /\(0<z->10∣n)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum):
  OMA.S_oeis_a084017.qualifies n:=by
 obtain⟨P,z,hP,hz,c2,hlen,c0,hσ⟩:=h
 have cb:z=0:=by
  rcases K z with e | hp
  · exact e
  · exact absurd (hz hp) an
 subst cb
 refine⟨P,0,hP,(cz an).symm,c2, ?_, ?_,hσ⟩
 ·simpa using hlen
 ·simpa using c0
lemma jj {a b v m:ℕ}
  (h:v=0
    \/(1<=a/\b=0/\(11∣m\/101∣m))
    \/(a=0/\2<=v/\v<=4
      /\¬(8*b+44<=5^b*m*3^(v-2))/\(b≠0\/m≠1))
    \/(1<=a/\1<=b/\2<=v/\v<=4
      /\¬(36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)))
    \/(1<=a/\b=0/\2<=v/\v<=4
      /\¬(4*a+6<=2^a*3^(v-2)*m))
    \/(1<=a/\1<=b/\v=1
      /\¬(4*m+39+36*2^(a-2)+(a+b)
         <=2*(2^a*5^b*m)))
    \/(a=0/\1<=b/\v=1/\¬(4*m+8*b+41<=5^b*m))
    \/(a=0/\b=0/\v=1/\¬(8*((m-1)/9+1)+41<= m))
    \/(2<=a/\b=0/\v=1
      /\¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)))
    \/(a=1/\b=0/\v=1/\¬(8*((m-1)/9+1)+18<=2*m))):
  (v=0\/(1<=a/\b=0/\(11∣m\/101∣m)))
    \/((a=0/\2<=v/\v<=4
      /\¬(8*b+44<=5^b*m*3^(v-2))/\(b≠0\/m≠1))
    \/(1<=a/\1<=b/\2<=v/\v<=4
      /\¬(36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)))
    \/(1<=a/\b=0/\2<=v/\v<=4
      /\¬(4*a+6<=2^a*3^(v-2)*m))
    \/(1<=a/\1<=b/\v=1
      /\¬(4*m+39+36*2^(a-2)+(a+b)
         <=2*(2^a*5^b*m)))
    \/(a=0/\1<=b/\v=1/\¬(4*m+8*b+41<=5^b*m))
    \/(a=0/\b=0/\v=1/\¬(8*((m-1)/9+1)+41<= m))
    \/(2<=a/\b=0/\v=1
      /\¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)))
    \/(a=1/\b=0/\v=1/\¬(8*((m-1)/9+1)+18<=2*m))):=by
 rcases h with h | h | h | h | h | h | h | h | h | h
 ·exact V (V h)
 ·exact V (B h)
 ·exact B (V h)
 ·exact B (B (V h))
 ·exact B (B (B (V h)))
 ·exact B (B (B (B (V h))))
 ·exact B (B (B (B (B (V h)))))
 ·exact B (B (B (B (B (B
    (V h))))))
 ·exact B (B (B (B (B (B (B
    (V h)))))))
 ·exact B (B (B (B (B (B (B
    (B h)))))))
theorem main:H1->H2->H3->H4->OMA.bc.H1:=by
 intro h1 h2 h3 h4 n hn c2
 refine ic c2 ?_
 refine h4 n ?_ hn
 intro a b v m c0 an hc
 rcases(jj hc)with ho | hf
 ·exact h2 h1 n a b v m c0 an ho
 ·exact iw (h3 n a b v m c0 an hf)
end OMA.aU
end
section
namespace OMA.au
section A084013src
open scoped Pointwise
section DeadCount
section PalDiag
end PalDiag
theorem a3 {α:Type*} [Semiring α] (b:α) (l1 l2:List ℕ):
  H b (l1++l2)=
    H b l1+b^l1.length*H b l2:=by
 induction l1 with
 | nil=>
  show H b l2=
      H b []+b^(0:ℕ)*H b l2
  rw[show H b []=(0:α) from rfl,pow_zero,one_mul,
    zero_add]
 | cons d t ih=>
  rw[Ď]
  show(d:α)+b*H b (t++l2)=
    (d:α)+b*H b t
      +b^(t.length+1)*H b l2
  rw[ih,mul_add,←mul_assoc,←pow_succ',←add_assoc]
theorem aq {α:Type*} [Semiring α] (b:α) (d:ℕ):
  H b [d]=(d:α):=by simp[H]
theorem bU (m:ℕ) (g:ℕ->ℕ) (j:ℕ):
  H (10:ZMod m) ((N j).map g)=
    ∑i∈A j,(g i:ZMod m)*(10:ZMod m)^i:=by
 induction j with
 | zero=>simp[H]
 | succ n ih=>
  rw[Ċ,Ĥ,List.map_singleton,
    a3,aq,Ë,
    É,T,ih]
  ring
theorem cF (m:ℕ) (g:ℕ->ℕ) (j:ℕ):
  H (10:ZMod m) ((N j).map g).reverse=
    ∑i∈A j,(g i:ZMod m)*(10:ZMod m)^(j-1-i):=by
 have an:((N j).map g).reverse=
    (N j).map (fun i=>g (j-1-i)):=by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only[List.getElem_reverse,Ë,É,
    List.getElem_map,List.getElem_range]
 rw[an,bU m (fun i=>g (j-1-i)) j]
 have hr:∑i∈A j,
    (g (j-1-i):ZMod m)*(10:ZMod m)^i=
    ∑i∈A j,
      (g i:ZMod m)*(10:ZMod m)^(j-1-i):=by
  rw[←ĳ]
  refine W rfl (fun i hi=> ?_)
  rw[b]at hi
  rw[show j-1-(j-1-i)=i by omega]
 exact hr
theorem ofDigits_replicate_zero (s:ℕ):
  H 10 (Q s 0)=0:=by
 induction s with
 | zero=>simp
 | succ s ih=>simp[Ĩ,Þ,ih]
end DeadCount
end A084013src
section A084017src
open Classical Finset
theorem bB (t R:ℕ) (hR:R<=9*t):
  ∃d:ℕ->ℕ,(∀i,d i<=9)/\(∀i,t<= i->d i=0)
    /\(A t).sum d=R:=by
 induction t generalizing R with
 | zero=>
  interval_cases R
  exact⟨fun _=>0,fun i=>by simp,fun i _=>rfl,by simp⟩
 | succ t ih=>
  set d0:=min 9 R
  have an:R-d0<=9*t:=by
    by_cases h9:9<=R
    · have:d0=9:=min_eq_left h9
      omega
    · have:d0=R:=min_eq_right (by omega)
      omega
  rcases ih (R-d0) an with⟨e,c0,c2,cb⟩
  refine⟨ĥ e t d0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi:i=t
    · subst hi;simp[ø,d0]
    · rw[è hi];exact c0 i
  · intro i hi
    have ds:i≠t:=by omega
    rw[è ds]
    exact c2 i (by omega)
  · rw[T,ø]
    have:(A t).sum (ĥ e t d0)
        =(A t).sum e:=by
      apply W rfl
      intro i hi
      rw[è (by
        have:=Finset.mem_range.mp hi;omega)]
    rw[this,cb]
    have hle:d0<=R:=ď _ _
    omega
open scoped Pointwise
theorem gy (i:ℕ):
  (10:ZMod 81)^i=1+9*((i%9:ℕ):ZMod 81):=by
 conv_lhs=>rw[←p i 9,pow_add,pow_mul]
 have h9:(10:ZMod 81)^9=1:=by decide
 rw[h9,one_pow,one_mul]
 have an:i%9<9:=l _ (by norm_num)
 set r:=i%9 with hr
 interval_cases r<;>decide
theorem ep (i:ℕ):
  (9:ZMod 81)*((i%9:ℕ):ZMod 81)=9*(i:ZMod 81):=by
 have hcast:(i:ZMod 81)=9*((i/9:ℕ):ZMod 81)
    +((i%9:ℕ):ZMod 81):=by
  have h1:(i:ZMod 81)
      =((9*(i/9)+i%9:ℕ):ZMod 81):=by
    rw[p]
  rw[h1];push_cast;ring
 have an:((81:ℕ):ZMod 81)=0:=ß 81
 calc(9:ZMod 81)*((i%9:ℕ):ZMod 81)
    =9*((i:ZMod 81)-9*((i/9:ℕ):ZMod 81)):=by
      rw[hcast];ring
  _=9*(i:ZMod 81)-81*((i/9:ℕ):ZMod 81):=by ring
  _=9*(i:ZMod 81):=by
      have:(81:ZMod 81)=0:=by
        rw[←u];exact an
      rw[show(81:ZMod 81)=((81:ℕ):ZMod 81) from rfl,an]
      ring
theorem gm (l:List ℕ):
  ((H 10 l:ℕ):ZMod 81)
    =H (10:ZMod 81) l:=by
 induction l with
 | nil=>rfl
 | cons d ds ih=>
  rw[Þ,a,E,ih]
  rw[show d::ds=[d]++ds from rfl,a3,
    aq,È,pow_one,
    u]
theorem cU:∀(A:List ℕ),
  H (10:ZMod 81) (A++A.reverse)
    =((A.sum:ℕ):ZMod 81)
        *(2+9*(2*(A.length:ZMod 81)-1)):=by
 intro A;induction A with
 | nil=>simp[H]
 | cons a A' ih=>
  have h1:(a::A')++(a::A').reverse
      =a::((A'++A'.reverse)++[a]):=by
    simp[ı]
  rw[h1]
  rw[show a::((A'++A'.reverse)++[a])
      =[a]++((A'++A'.reverse)++[a]) from rfl]
  rw[a3,aq,È,
    pow_one,
    show(A'++A'.reverse)++[a]=A'++A'.reverse++[a]
      from rfl,
    a3,aq,ih]
  have hlen:((A'++A'.reverse).length:ℕ)=2*A'.length:=by
    simp;omega
  rw[hlen]
  have hpow:(10:ZMod 81)^(2*A'.length+1)
      =1+9*((2*A'.length+1:ℕ):ZMod 81):=by
    rw[gy]
    congr 1
    exact ep _
  have h2:(10:ZMod 81)^(2*A'.length+1)
      =10*10^(2*A'.length):=pow_succ' _ _
  have an:
      (10:ZMod 81)*(10^(2*A'.length)*(a:ZMod 81))
        =10^(2*A'.length+1)*(a:ZMod 81):=by
    rw[←mul_assoc,←h2]
  rw[mul_add,an,hpow,c,m]
  push_cast
  have c0:(81:ZMod 81)=0:=by decide
  linear_combination
    (((List.map Ŷ A').sum:ZMod 81)
      *(2*(A'.length:ZMod 81)-1))*c0
theorem dL (A:List ℕ) {v:ℕ} (hv:v<=4)
  (hσ:3^v∣2*A.sum):
  3^v∣H 10 (A++A.reverse):=by
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have hdiv:3^v∣81:=
  ⟨3^(4-v),by
    rw[←pow_add,show v+(4-v)=4 by omega];norm_num⟩
 have an:3^v∣A.sum:=
  Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.pow_left _ (by decide:y 3 2)) hσ
 by_cases hA:A=[]
 ·subst hA;simp[H]
 have hl:1<=2*A.length:=by
  have:A.length≠0:=by
    intro h;apply hA;exact List.length_eq_zero_iff.mp h
  omega
 have hU:((2+9*(2*A.length-1):ℕ):ZMod 81)
    =2+9*(2*(A.length:ZMod 81)-1):=by
  rw[a,E,ÿ hl,E]
  norm_num
 have c2:H 10 (A++A.reverse)
    ≡A.sum*(2+9*(2*A.length-1)) [MOD 81]:=by
  have h:=cU A
  rw[←gm]at h
  rw[←hU,←E]at h
  exact(P _ _ _).mp h
 have c0:H 10 (A++A.reverse)
    ≡A.sum*(2+9*(2*A.length-1)) [MOD 3^v]:=
  Nat.ModEq.of_dvd hdiv c2
 have cb:A.sum*(2+9*(2*A.length-1))≡0 [MOD 3^v]:=
  Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left an _)
 exact Nat.modEq_zero_iff_dvd.mp (c0.trans cb)
def I (m L i:ℕ):ZMod m:=
 (10:ZMod m)^i+(10:ZMod m)^(L-1-i)
def U (e:ℕ->ℕ) (i:ℕ):ℕ:=
 if i%2=0 then e (i/2)else 9-e (i/2)
theorem cT (e:ℕ->ℕ) (k:ℕ):
  U e (2*k)=e k:=by
 unfold U
 rw[show(2*k)%2=0 by omega,show(2*k)/2=k by omega]
 simp
theorem d3 (e:ℕ->ℕ) (k:ℕ):
  U e (2*k+1)=9-e k:=by
 unfold U
 rw[show(2*k+1)%2=1 by omega,
  show(2*k+1)/2=k by omega]
 simp
theorem c3 {α:Type*} [AddCommMonoid α] (f:ℕ->α) (K:ℕ):
  ∑i∈A (2*K),f i
    =∑k∈A K,(f (2*k)+f (2*k+1)):=by
 induction K with
 | zero=>simp
 | succ K ih=>
  have h1:∑i∈A (2*(K+1)),f i
      =∑i∈A (2*K),f i+f (2*K)
        +f (2*K+1):=by
    rw[show 2*(K+1)=2*K+1+1 from by ring,
      T,T]
  rw[h1,ih,T,add_assoc]
theorem aY (t R:ℕ) (hR:R<=9*t):
  ∃F:List ℕ,F.length=t/\(∀x∈F,x<=9)/\F.sum=R:=by
 obtain⟨d,c0,_,an⟩:=bB t R hR
 refine⟨(N t).map d,by simp, ?_, ?_⟩
 ·intro x hx
  rw[Ĉ]at hx
  obtain⟨i,_,rfl⟩:=hx
  exact c0 i
 ·have hsum:((N t).map d).sum
      =(A t).sum d:=by
    rw[Finset.sum_list_map_count]
    apply W (List.toFinset_range t)
    intro x hx
    rw[List.count_eq_one_of_mem List.nodup_range
         (List.mem_range.mpr (Finset.mem_range.mp hx)),one_smul]
  rw[hsum,an]
def aB (m L k:ℕ):ZMod m:=I m L (2*k)-I m L (2*k+1)
theorem e9 {m K L:ℕ} (e:ℕ->ℕ) (he:∀k,e k<=9):
  ∑i∈A (2*K),
      (U e i:ZMod m)*I m L i
  =∑k∈A K,
      ((9:ZMod m)*I m L (2*k+1)
      +(e k:ZMod m)*(I m L (2*k)
         -I m L (2*k+1))):=by
 rw[c3
  (fun i=>(U e i:ZMod m)*I m L i) K]
 refine W rfl fun k _=> ?_
 simp only[cT,d3]
 rw[ÿ (he k)]
 push_cast
 ring
theorem dY {m K g:ℕ} (e:ℕ->ℕ)
  (he:∀k,e k<=9) (C:List ℕ) (hC:C.length=g):
  H (10:ZMod m)
    ((N (2*K)).map (U e)++C
      ++((N (2*K)).map (U e)).reverse)
  =H (10:ZMod m) C*(10:ZMod m)^(2*K)
    +∑k∈A K,
        ((9:ZMod m)*I m (4*K+g) (2*k+1)
        +(e k:ZMod m)
         *(I m (4*K+g) (2*k)
          -I m (4*K+g) (2*k+1))):=by
 have hlen:((N (2*K)).map (U e)).length=2*K:=by
  rw[Ë,É]
 rw[a3,a3,hlen,
  f,hlen,hC]
 rw[bU,cF]
 rw[Æ]
 have an:∀i∈A (2*K),
    (10:ZMod m)^(2*K+g)
        *((U e i:ZMod m)*10^(2*K-1-i))
    =(U e i:ZMod m)
        *(10:ZMod m)^(4*K+g-1-i):=by
  intro i hi
  rw[b]at hi
  calc(10:ZMod m)^(2*K+g)
        *((U e i:ZMod m)*10^(2*K-1-i))
      =(U e i:ZMod m)
         *((10:ZMod m)^(2*K+g)*10^(2*K-1-i)):=by
        ring
    _=(U e i:ZMod m)
         *(10:ZMod m)^(2*K+g+(2*K-1-i)):=by
        rw[←pow_add]
    _=(U e i:ZMod m)
         *(10:ZMod m)^(4*K+g-1-i):=by
        rw[show 2*K+g+(2*K-1-i)
          =4*K+g-1-i by omega]
 have hsum:∑i∈A (2*K),
      (U e i:ZMod m)*(10:ZMod m)^i
    +∑i∈A (2*K),(10:ZMod m)^(2*K+g)
        *((U e i:ZMod m)*10^(2*K-1-i))
    =∑i∈A (2*K),
        (U e i:ZMod m)*I m (4*K+g) i:=by
  rw[←ä]
  refine W rfl fun i hi=> ?_
  rw[b]at hi
  rw[an i (Finset.mem_range.mpr hi)]
  unfold I
  rw[mul_add]
 rw[add_right_comm,hsum]
 rw[show(10:ZMod m)^(2*K)*H (10:ZMod m) C
    =H (10:ZMod m) C*(10:ZMod m)^(2*K)
    from mul_comm _ _,add_comm]
 rw[e9 e he]
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
set_option maxHeartbeats 800000 in
noncomputable def Y (w:ZMod m) (k:ℕ):D (ZMod m):=
 Finset.image (fun j:ℕ=>(j:ZMod m)*w) (A (k+1))
set_option maxHeartbeats 800000 in
theorem aT {w:ZMod m} {k:ℕ} {x:ZMod m}:
  x∈Y w k↔∃j≤k,(j:ZMod m)*w=x:=by
 simp[Y]
set_option maxHeartbeats 800000 in
theorem dn {w:ZMod m} {a b:ℕ} (h:a<=b):Y w a⊆Y w b:=by
 intro x hx
 simp[Y]at hx⊢
 obtain⟨j,hj,rfl⟩:=hx
 exact⟨j,le_trans hj h,rfl⟩
set_option maxHeartbeats 800000 in
theorem aR (w:ZMod m) (k:ℕ):(0:ZMod m)∈Y w k:=by
 simp[Y]
 exact⟨0,by simp⟩
set_option maxHeartbeats 800000 in
theorem iJ (w:ZMod m) (k:ℕ):
  Y w k+{w}⊆Y w (k+1):=by
 intro x hx
 rw[X]at hx
 obtain⟨y,hy,z,hz,hsum⟩:=hx
 rw[q]at hz
 subst hz
 rw[←hsum]
 rw[aT]at hy⊢
 obtain⟨j,hj,rfl⟩:=hy
 exact⟨j+1,by omega,by push_cast;ring⟩
set_option maxHeartbeats 800000 in
theorem c4 (S:D (ZMod m)) (x y:ZMod m):
  (S+{x})+{y}=S+{x+y}:=by
 ext e
 simp[X,add_assoc]
set_option maxHeartbeats 800000 in
theorem bJ (S:D (ZMod m)):
  S+({(0:ZMod m)})=S:=by
 ext e
 simp[X]
set_option maxHeartbeats 800000 in
theorem iN (w:ZMod m):Y w 0=({(0:ZMod m)}):=by
 simp[Y]
set_option maxHeartbeats 800000 in
theorem f2 (S:D (ZMod m)) (w:ZMod m) (k:ℕ):
  min (S.card+k) ((S+Y w m).card)<=(S+Y w k).card:=by
 induction k with
 | zero=>
  rw[iN,bJ]
  simp
 | succ k ih=>
  set T:=S+Y w k with c0
  have ds:T⊆S+Y w (k+1):=
    ī (dn (ŝ k))
  by_cases an:S+Y w (k+1)=T
  ·
    have hinv:T+{w}⊆T:=by
      have h1:T+{w}⊆S+Y w (k+1):=by
        intro x hx
        rw[X]at hx
        obtain⟨t,ht,z,hz,hsum⟩:=hx
        rw[q]at hz
        subst hz
        rw[←hsum]
        rw[c0,X]at ht
        obtain⟨a,ha,b,hb,e3⟩:=ht
        rw[←e3,add_assoc]
        exact e ha
         (iJ z k (e hb (Ä _)))
      exact an▸h1
    have hS:S⊆T:=by
      intro x hx
      have h:=e hx (aR w k)
      rw[c0]
      rwa[add_zero]at h
    have cb:∀j:ℕ,S+{((j:ℕ):ZMod m)*w}⊆T:=by
      intro j
      induction j with
      | zero=>
        simp only[õ,zero_mul]
        rw[bJ]
        exact hS
      | succ j ih=>
        have d0:(((j+1:ℕ):ZMod m)*w)=((j:ℕ):ZMod m)*w+w:=by
         push_cast;ring
        rw[d0]
        rw[←c4]
        exact(Finset.add_subset_add ih (Finset.Subset.refl _)).trans hinv
    have e4:S+Y w m⊆T:=by
      intro x hx
      rw[X]at hx
      obtain⟨a,ha,b,hb,hsum⟩:=hx
      rw[←hsum]
      rw[aT]at hb
      obtain⟨j,hj,rfl⟩:=hb
      exact cb j (e ha (Ä _))
    rw[an]
    exact le_trans (min_le_right _ _) (ï e4)
  ·
    have e5:T⊂S+Y w (k+1):=
      Finset.ssubset_iff_subset_ne.mpr ⟨ds,fun h=>an h.symm⟩
    have c2:T.card+1<=(S+Y w (k+1)).card:=Finset.card_lt_card e5
    rcases Å (S.card+k) ((S+Y w m).card)with hB | hB
    ·
      rw[min_eq_left (le_of_lt hB)]at ih
      calc min (S.card+(k+1)) (S+Y w m).card
         <=S.card+(k+1):=min_le_left _ _
        _=S.card+k+1:=rfl
        _<=T.card+1:=by omega
        _<=(S+Y w (k+1)).card:=c2
    ·
      rw[min_eq_right hB]at ih
      calc min (S.card+(k+1)) (S+Y w m).card
         <=(S+Y w m).card:=min_le_right _ _
        _<=T.card:=ih
        _<=T.card+1:=by omega
        _<=(S+Y w (k+1)).card:=c2
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem g8 (T:D (ZMod m)) (g:ZMod m):
  (T+{g}).card=T.card:=by
 have h:T+{g}=T.image (· +g):=by
  ext e
  constructor
  · intro h
    rw[X]at h
    obtain⟨y,hy,z,hz,hsum⟩:=h
    rw[q]at hz;subst hz
    rw[ķ]
    exact⟨y,hy,hsum⟩
  · intro h
    rw[ķ]at h
    obtain⟨y,hy,hsum⟩:=h
    rw[X]
    exact⟨y,hy,g,Ä g,hsum⟩
 rw[h]
 exact ğ T (add_left_injective g)
set_option maxHeartbeats 800000 in
theorem inv_add {T:D (ZMod m)} {x y:ZMod m}
  (hx:T+{x}=T) (hy:T+{y}=T):T+{x+y}=T:=by
 rw[←c4,hx,hy]
set_option maxHeartbeats 800000 in
theorem inv_neg {T:D (ZMod m)} {x:ZMod m}
  (hx:T+{x}=T):T+{-x}=T:=by
 have h:(T+{x})+{-x}=T:=by
  rw[c4]
  simp[bJ]
 rw[hx]at h
 exact h
set_option maxHeartbeats 800000 in
theorem cZ (T A:D (ZMod m)) (y:ZMod m):
  (T+A)+{y}=(T+{y})+A:=by
 ext e
 constructor<;>intro he
 ·rw[X]at he
  obtain⟨u,hu,v,hv,hsum⟩:=he
  rw[q]at hv;subst hv
  rw[X]at hu
  obtain⟨t,ht,a,ha,c0⟩:=hu
  have an:(t+v)+a=e:=by
    rw[add_right_comm,c0,hsum]
  exact Finset.mem_add.mpr
    ⟨t+v,Finset.mem_add.mpr ⟨t,ht,v,Ä v,rfl⟩,a,ha,an⟩
 ·rw[X]at he
  obtain⟨u,hu,a,ha,hsum⟩:=he
  rw[X]at hu
  obtain⟨t,ht,v,hv,c0⟩:=hu
  rw[q]at hv;subst hv
  have an:(t+a)+v=e:=by
    rw[←add_right_comm,c0,hsum]
  exact Finset.mem_add.mpr
    ⟨t+a,Finset.mem_add.mpr ⟨t,ht,a,ha,rfl⟩,v,Ä v,an⟩
set_option maxHeartbeats 800000 in
theorem dk {T:D (ZMod m)} {x:ZMod m}
  (hx:T+{x}=T):∀n:ℕ,T+{n•x}=T:=by
 intro n
 induction n with
 | zero=>simp[bJ]
 | succ n ih=>
  have hs:(n+1)•x=n•x+x:=by rw[succ_nsmul]
  rw[hs]
  exact inv_add ih hx
set_option maxHeartbeats 800000 in
theorem cn {T:D (ZMod m)} {x:ZMod m}
  (hx:T+{x}=T) (z:ℤ):T+{z•x}=T:=by
 cases z with
 | ofNat n=>
  have h:((n:ℤ)•x)=n•x:=by simp
  rw[ř,h]
  exact dk hx n
 | negSucc n=>
  have h1:(Ņ n•x)=-(((n+1:ℕ):ℤ)•x):=by
    have e:(Ņ n:ℤ)=-((n:ℤ)+1):=rfl
    rw[e,neg_zsmul]
    simp
  rw[h1]
  have h2:(((n+1:ℕ):ℤ)•x)=(n+1:ℕ)•x:=by simp
  rw[h2]
  exact inv_neg (dk hx (n+1))
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem gZ {a b:ℕ} (an:C (C a b) m=1):
  ∃x y:ℤ,(x:ZMod m)*(a:ZMod m)+(y:ZMod m)*(b:ZMod m)=1:=by
 have h1:=ő (C a b) m
 rw[an]at h1
 have h2:=ő a b
 refine⟨a.gcdA b*(C a b).gcdA m,a.gcdB b*(C a b).gcdA m, ?_⟩
 have eq:(a.gcdA b*(C a b).gcdA m:ℤ)*a
    +(a.gcdB b*(C a b).gcdA m:ℤ)*b
    =(C a b:ℤ)*(C a b).gcdA m:=by
  rw[h2];ring
 have key:(((C a b:ℤ)*(C a b).gcdA m:ℤ):ZMod m)=1:=by
  have c0:((C a b:ℤ)*(C a b).gcdA m:ℤ)
      =1-(m:ℤ)*(C a b).gcdB m:=by
    rw[Œ]at h1
    linarith
  rw[c0]
  push_cast
  simp[Ĕ (ZMod m) m]
 have conv:((a.gcdA b*(C a b).gcdA m:ℤ):ZMod m)*(a:ZMod m)
    +((a.gcdB b*(C a b).gcdA m:ℤ):ZMod m)*(b:ZMod m)
    =(((a.gcdA b*(C a b).gcdA m:ℤ)*a
        +(a.gcdB b*(C a b).gcdA m:ℤ)*b:ℤ):ZMod m):=by
  push_cast;ring
 rw[conv,eq]
 exact key
set_option maxHeartbeats 800000 in
theorem dr {T:D (ZMod m)} {w₁ w₂:ZMod m} {a b:ℕ}
  (an:T+{w₁}=T) (c0:T+{w₂}=T)
  (ha:w₁=(a:ZMod m)) (hb:w₂=(b:ZMod m))
  (c2:C (C a b) m=1):
  ∀g:ZMod m,T+{g}=T:=by
 obtain⟨x,y,ds⟩:=gZ c2
 have h1:T+{(1:ZMod m)}=T:=by
  rw[←ds]
  have cb:T+{((x:ℤ):ZMod m)*w₁}=T:=by
    rw[←zsmul_eq_mul]
    exact cn an x
  have d0:T+{((y:ℤ):ZMod m)*w₂}=T:=by
    rw[←zsmul_eq_mul]
    exact cn c0 y
  rw[←ha,←hb]
  exact inv_add cb d0
 intro g
 have hg:g=((g.val:ℤ)•(1:ZMod m)):=by
  rw[zsmul_eq_mul]
  simp
 rw[hg]
 exact cn h1 _
set_option maxHeartbeats 800000 in
theorem cA {T:D (ZMod m)} (hT:T.Nonempty)
  (h:∀g:ZMod m,T+{g}=T):T=Ò:=by
 apply Finset.eq_univ_iff_forall.mpr
 intro y
 obtain⟨t,ht⟩:=hT
 have an:t+(y-t)∈T+{y-t}:=
  e ht (Ä _)
 rw[h]at an
 have:t+(y-t)=y:=by simp
 rwa[this]at an
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem ix {w:ZMod m} {k:ℕ} (hk:m-1<=k):
  Y w k+{w}⊆Y w k:=by
 intro x hx
 rw[X]at hx
 obtain⟨y,hy,z,hz,hsum⟩:=hx
 rw[q]at hz;subst hz
 rw[←hsum]
 rw[aT]at hy⊢
 obtain⟨j,hj,rfl⟩:=hy
 rcases Å j k with c0 | c0
 ·exact⟨j+1,by omega,by push_cast;ring⟩
 ·have an:j=k:=by omega
  rw[an]
  have c2:m<=k+1:=by omega
  refine⟨k+1-m,by have:=L m;omega, ?_⟩
  have e:((k+1-m:ℕ):ZMod m)=((k+1:ℕ):ZMod m):=by
    rw[ÿ c2,Ĕ (ZMod m) m,sub_zero]
  rw[e]
  push_cast
  ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
set_option maxHeartbeats 800000 in
theorem bw {S T:D (ZMod m)} (h0:(0:ZMod m)∈T):
  S⊆S+T:=by
 intro x hx
 have h:=e hx h0
 rwa[add_zero]at h
set_option maxHeartbeats 800000 in
theorem bH {S:D (ZMod m)} {w:ZMod m} {k:ℕ}
  (h:(S+Y w k).card<S.card+k):
  (S+Y w k)+{w}=S+Y w k:=by
 have hg:=f2 S w k
 refine å ?_ ?_
 ·intro x hx
  rw[X]at hx
  obtain⟨t,ht,z,hz,hsum⟩:=hx
  rw[q]at hz
  rw[←hsum,hz]
  rw[X]at ht
  obtain⟨a',c2,b',an,e4⟩:=ht
  rw[←e4,add_assoc]
  rcases Å m (k+2)with hm | hm
  ·
    have c0:b'+w∈Y w k:=
      ix (k:=k) (by have:=L m;omega)
        (e an (Ä w))
    exact e c2 c0
  ·
    have e3:Y w k⊆Y w m:=dn (by omega)
    have d0:S+Y w k⊆S+Y w m:=ī e3
    have cb:(S+Y w m).card<=(S+Y w k).card:=by
      have ds:min (S.card+k) (S+Y w m).card=(S+Y w m).card:=by
        apply min_eq_right
        by_contra hc
        push_neg at hc
        rw[min_eq_left (le_of_lt hc)]at hg
        omega
      rw[ds]at hg
      exact hg
    have heq:S+Y w k=S+Y w m:=
      å d0 cb
    rw[aT]at an
    obtain⟨j,hj,rfl⟩:=an
    have c0:(↑j*w+w:ZMod m)∈Y w m:=
      aT.mpr ⟨j+1,by omega,by push_cast;ring⟩
    rw[heq]
    exact e c2 c0
 ·rw[g8]
set_option maxHeartbeats 800000 in
theorem gI {S:D (ZMod m)} {a b:ℕ} {w₁ w₂:ZMod m}
  (ha:w₁=(a:ZMod m)) (hb:w₂=(b:ZMod m))
  (eb:C (C a b) m=1) (en:(0:ZMod m)∈S):
  min (S.card+9) m<=(S+Y w₁ 9+Y w₂ 9).card:=by
 set an:=S+Y w₁ 9 with e4
 set c0:=an+Y w₂ 9 with d0
 have e3:S⊆an:=bw (aR w₁ 9)
 have ds:an⊆c0:=bw (aR w₂ 9)
 by_cases cb:S.card+9<=an.card
 ·calc min (S.card+9) m<=S.card+9:=min_le_left _ _
    _<=c0.card:=le_trans cb (ï ds)
 ·push_neg at cb
  have e6:(S+Y w₁ 9).card<S.card+9:=by rwa[e4]at cb
  have g2:an+{w₁}=an:=by
    rw[e4]
    exact bH e6
  by_cases c2:an.card+9<=c0.card
  · have hs:S.card<=an.card:=ï e3
    calc min (S.card+9) m<=S.card+9:=min_le_left _ _
      _<=an.card+9:=by omega
      _<=c0.card:=c2
  · push_neg at c2
    have e5:(an+Y w₂ 9).card<an.card+9:=by rwa[d0]at c2
    have g4:c0+{w₂}=c0:=by
      rw[d0]
      exact bH e5
    have ej:c0+{w₁}=c0:=by
      rw[d0,cZ,g2]
    have g1:c0.Nonempty:=⟨0,ds (e3 en)⟩
    have hu:c0=Ò:=
      cA g1 (dr ej g4 ha hb eb)
    rw[hu,ĸ,Ĺ]
    exact min_le_right _ _
set_option maxHeartbeats 800000 in
theorem eL (w:ℕ->ZMod m) (r:ℕ):
  (0:ZMod m)∈∑i∈A r,Y (w i) 9:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  rw[T]
  exact(zero_add (0:ZMod m))▸
    e ih (aR (w r) 9)
set_option maxHeartbeats 800000 in
theorem eI {S:D (ZMod m)} {w:ℕ->ZMod m} {a:ℕ->ℕ}
  (ha:∀i,w i=(a i:ZMod m))
  (c0:∀i,C (C (a (2*i)) (a (2*i+1))) m=1)
  (d0:(0:ZMod m)∈S) (r:ℕ):
  min (S.card+9*r) m<=
    (S+∑i∈A (2*r),Y (w i) 9).card:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  have cb:2*(r+1)=2*r+1+1:=by ring
  rw[cb,T,T]
  rw[←add_assoc,←add_assoc]
  have ds:(0:ZMod m)∈
      S+∑i∈A (2*r),Y (w i) 9:=
    (zero_add (0:ZMod m))▸
      e d0 (eL w (2*r))
  have an:=gI (ha (2*r)) (ha (2*r+1)) (c0 r) ds
  have c2:min (S.card+9*(r+1)) m
      <= min ((S+∑i∈A (2*r),Y (w i) 9).card+9) m:=by
    rw[show S.card+9*(r+1)=(S.card+9*r)+9 by ring]
    exact min_add_le_min' ih
  exact c2.trans an
 where
  min_add_le_min' {x y:ℕ} (h:min x m<=y):
      min (x+9) m<= min (y+9) m:=by
    rcases Å x m with hc | hc
    · rw[min_eq_left (le_of_lt hc)]at h
      exact le_min (by omega) (min_le_right _ _)
    · rw[min_eq_right hc]at h
      rw[min_eq_right (by omega:m<=y+9)]
      exact min_le_right _ _
set_option maxHeartbeats 800000 in
theorem bO {S:D (ZMod m)} {w:ℕ->ZMod m} {a:ℕ->ℕ}
  (ha:∀i,w i=(a i:ZMod m))
  (an:∀i,C (C (a (2*i)) (a (2*i+1))) m=1)
  (c0:(0:ZMod m)∈S) {r:ℕ} (hr:m<=S.card+9*r):
  S+∑i∈A (2*r),Y (w i) 9=Ò:=by
 have h:=eI ha an c0 r
 rw[min_eq_right hr]at h
 exact Ŀ _ (by
  rw[Ĺ]
  exact le_antisymm
    (le_trans (ŋ _) (le_of_eq (Ĺ m))) h)
end o
namespace o
end o
namespace o
set_option maxHeartbeats 800000 in
theorem eZ {m L k:ℕ} (hk:4*k+2<=L):
  I m L (2*k)-I m L (2*k+1)
    =(9:ZMod m)*(10:ZMod m)^(2*k)
        *((10:ZMod m)^(L-2-4*k)-1):=by
 unfold I
 have h1:L-1-2*k=(L-2-4*k)+(2*k+1):=by omega
 have h2:L-1-(2*k+1)=(L-2-4*k)+2*k:=by omega
 rw[h1,h2,pow_add,pow_add]
 ring
end o
namespace o
set_option maxHeartbeats 800000 in
theorem c9 {m le K g:ℕ} (de:List ℕ) (hle:de.length=le)
  (e:ℕ->ℕ) (he:∀k,e k<=9) (C:List ℕ) (hC:C.length=g):
  H (10:ZMod m)
    (de++(((N (2*K)).map (U e)++C)
        ++((N (2*K)).map (U e)).reverse)
      ++de.reverse)
  =(H (10:ZMod m) de
      +H (10:ZMod m) de.reverse*(10:ZMod m)^(le+(4*K+g)))
    +(10:ZMod m)^le
        *(H (10:ZMod m) C*(10:ZMod m)^(2*K)
         +∑k∈A K,
           ((9:ZMod m)*I m (4*K+g) (2*k+1)
           +(e k:ZMod m)
             *(I m (4*K+g) (2*k)-I m (4*K+g) (2*k+1)))):=by
 set G:=(N (2*K)).map (U e)with hG
 set X:=(G++C)++G.reverse with hX
 have c0:G.length=2*K:=by rw[hG,Ë,É]
 have c2:X.length=4*K+g:=by
  rw[hX,f,f,c0,
    r,c0,hC];ring
 have hlen:(de++X).length=le+(4*K+g):=by
  rw[f,hle,c2]
 rw[a3,a3,hlen]
 have an:=dY (m:=m) (K:=K) (g:=g) e he C hC
 rw[←hG]at an
 rw[hX,an,hle]
 ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
set_option maxHeartbeats 800000 in
theorem bP {w:ℕ->ZMod m} {r:ℕ} {x:ZMod m}
  (hx:x∈∑i∈A r,Y (w i) 9):
  ∃d:ℕ->ℕ,(∀i,d i<=9)
    /\x=∑i∈A r,(d i:ZMod m)*w i:=by
 induction r generalizing x with
 | zero=>
  rw[œ,Ś,Ű]at hx
  exact⟨fun _=>0,fun _=>Ú 9,by simpa using hx⟩
 | succ r ih=>
  rw[T]at hx
  rw[X]at hx
  obtain⟨y,hy,z,hz,hsum⟩:=hx
  obtain⟨d,hd,an⟩:=ih hy
  rw[aT]at hz
  obtain⟨j,hj,rfl⟩:=hz
  refine⟨ĥ d r j, ?_, ?_⟩
  · intro i
    by_cases hi:i=r
    · rw[hi,ø];exact hj
    · rw[è hi];exact hd i
  · rw[←hsum,an,T]
    rw[ø]
    rw[add_right_cancel_iff]
    refine W rfl fun i hi=> ?_
    rw[b]at hi
    rw[è (by omega:i≠r)]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
set_option maxHeartbeats 800000 in
theorem aP (t:ℕ):9*((10^t-1)/9)=10^t-1:=by
 have h9:9∣10^t-1:=by
  have hm:(10:ℕ)≡1 [MOD 9]:=by decide
  have h2:(10:ℕ)^t≡1^t [MOD 9]:=hm.pow t
  rw[one_pow]at h2
  exact(Ĭ (S t 10 (by norm_num))).mp h2.symm
 exact Û h9
set_option maxHeartbeats 800000 in
theorem bQ (a b:ℕ):
  C ((10^a-1)/9) ((10^b-1)/9)
    =(10^C a b-1)/9:=by
 have an:=aP a
 have c0:=aP b
 have c2:=aP (C a b)
 have h:=ó 9 ((10^a-1)/9) ((10^b-1)/9)
 rw[an,c0,ă]at h
 rw[←c2]at h
 exact(ĩ (by norm_num:0<9) h).symm
set_option maxHeartbeats 800000 in
theorem gN (t:ℕ):
  (10^(t+1)-1)/9=10*((10^t-1)/9)+1:=by
 have h9:=aP t
 have c0:=aP (t+1)
 have hA:9*((10^(t+1)-1)/9)=9*(10*((10^t-1)/9)+1):=by
  rw[c0]
  have an:10^(t+1)-1=9*(10*((10^t-1)/9)+1):=by
    rw[Ū,ņ]
    have e1:9*(10*((10^t-1)/9))=10*(10^t-1):=by
      rw[Ŕ,h9]
    rw[e1]
    have hp:1<=10^t:=S t 10 (by norm_num)
    rw[ė,ņ,pow_succ]
    omega
  exact an
 exact ĩ (by norm_num:0<9) hA
set_option maxHeartbeats 800000 in
theorem bD {t:ℕ} (ht:1<=t):
  y ((10^t-1)/9) 10:=by
 obtain⟨t,rfl⟩:=Ģ (by omega:t≠0)
 rw[Ì,gN]
 have h:(10:ℕ).Coprime (1+((10^t-1)/9)*10):=
  (Ą 10 1 _).mpr (Ğ 10)
 have e:10*((10^t-1)/9)+1=1+((10^t-1)/9)*10:=by ring
 rw[e]
 exact h.symm
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bK (j:ℕ):
  H 10 (Q j 9)=10^j-1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[Ĩ,Þ,ih,pow_succ]
  have h1:1<=10^j:=S _ _ (by norm_num)
  omega
set_option maxHeartbeats 800000 in
theorem gK (y:ℕ) (hy:1<=y):
  y^3-1=(y-1)*(y^2+y+1):=by
 have an:1<=y^3:=S _ _ hy
 zify [hy,an]
 ring
set_option maxHeartbeats 800000 in
theorem dv (k:ℕ):
  3^(k+2)∣10^(3^k)-1:=by
 induction k with
 | zero=>norm_num
 | succ k ih=>
  obtain⟨t,ht⟩:=ih
  have h1:1<=10^(3^k):=S _ _ (by norm_num)
  have h2:(10:ℕ)^(3^(k+1))=(10^(3^k))^3:=by
    rw[pow_succ,pow_mul]
  rw[h2,gK _ h1,ht]
  have an:(10^(3^k))%3=1:=by
    rw[ū];norm_num
  obtain⟨q,hq⟩:∃q,10^(3^k)=3*q+1:=
    ⟨(10^(3^k)-1)/3,by
      have:=p (10^(3^k)) 3
      omega⟩
  rw[hq]
  use t*(3*q*q+3*q+1)
  rw[pow_succ 3 (k+2)]
  ring
set_option maxHeartbeats 800000 in
theorem dJ {v j:ℕ} (hv:2<=v) (hj:3^(v-2)∣j):
  3^v∣10^j-1:=by
 obtain⟨t,rfl⟩:=hj
 rw[pow_mul]
 obtain⟨s,hs⟩:=dv (v-2)
 rw[Ã hv]at hs
 have cb:1<=10^(3^(v-2)):=S _ _ (by norm_num)
 have hx:(10:ℕ)^(3^(v-2))=1+3^v*s:=by omega
 rw[hx]
 have c2:(3^v*s:ℕ)≡0 [MOD 3^v]:=
  Nat.modEq_zero_iff_dvd.mpr (d _ _)
 have an:(1+3^v*s:ℕ)≡1 [MOD 3^v]:=by
  have h:=(Nat.ModEq.refl 1).add c2
  simpa using h
 have c0:(1+3^v*s:ℕ)^t≡1 [MOD 3^v]:=by
  induction t with
  | zero=>rfl
  | succ t iht=>
    rw[pow_succ]
    simpa using Nat.ModEq.mul iht an
 have hle:1<=(1+3^v*s)^t:=S _ _ (by omega)
 exact(Ĭ hle).mp c0.symm
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem dF (j T:ℕ):
  H 10 (Q j 9++Q T 0
      ++Q T 0++Q j 9)
    =(10^j-1)*(1+10^(j+2*T)):=by
 have h1:H 10 (Q j 9++Q T 0
    ++Q T 0)=10^j-1:=by
  rw[ë,ë,
    bK]
 have hlen:((Q j 9++Q T 0
    ++Q T 0):List ℕ).length=j+2*T:=by
  simp[f,g]
  omega
 rw[ð,h1,bK,hlen]
 rw[mul_add,mul_one,mul_comm (10^(j+2*T)) (10^j-1)]
set_option maxHeartbeats 800000 in
theorem ct (j T:ℕ):
  (Q j 9++Q T 0
      ++Q T 0++Q j 9).length=2*j+2*T
  /\(Q j 9++Q T 0
      ++Q T 0++Q j 9).sum=18*j:=by
 constructor
 ·simp[f,g]
  omega
 ·simp only[Á,â,nsmul_eq_mul,Ŭ]
  ring
set_option maxHeartbeats 800000 in
theorem dE (j T:ℕ):
  (Q j 9++Q T 0
      ++Q T 0++Q j 9).Palindrome:=by
 apply List.Palindrome.of_reverse_eq
 simp only[Â,Ę,Ð]
set_option maxHeartbeats 800000 in
theorem dB (j T:ℕ):
  ∀x∈(Q j 9++Q T 0
      ++Q T 0++Q j 9),x<10:=by
 intro x hx
 simp only[ò,ĉ]at hx
 omega
set_option maxHeartbeats 800000 in
theorem cv {v j T:ℕ} (hv:2<=v) (hj:3^(v-2)∣j):
  3^v∣H 10 (Q j 9++Q T 0
      ++Q T 0++Q j 9):=by
 rw[dF]
 exact dvd_mul_of_dvd_left (dJ hv hj) _
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem b7 {K:ℕ} (e:ℕ->ℕ) (C:List ℕ) (hC:C.Palindrome):
  ((N (2*K)).map (U e)++C
    ++((N (2*K)).map (U e)).reverse).Palindrome:=by
 apply List.Palindrome.of_reverse_eq
 rw[Â,Â,ù,
  hC.reverse_eq,Ð]
set_option maxHeartbeats 800000 in
theorem b6 {K:ℕ} (e:ℕ->ℕ) (he:∀k,e k<=9) (C:List ℕ)
  (hC:∀x∈C,x<10):
  ∀x∈(N (2*K)).map (U e)++C
    ++((N (2*K)).map (U e)).reverse,x<10:=by
 have an:∀i,U e i<10:=by
  intro i
  unfold U
  by_cases h:i%2=0
  · rw[if_pos h]
    have:=he (i/2)
    omega
  · rw[if_neg h]
    have:=he (i/2)
    omega
 intro x hx
 rcases List.mem_append.mp hx with hx | hx
 ·rcases List.mem_append.mp hx with hx | hx
  · rw[Ĉ]at hx
    obtain⟨i,_,rfl⟩:=hx
    exact an i
  · exact hC x hx
 ·rw[ĺ,Ĉ]at hx
  obtain⟨i,_,rfl⟩:=hx
  exact an i
set_option maxHeartbeats 800000 in
theorem gn (e:ℕ->ℕ) (he:∀k,e k<=9) (K:ℕ):
  ((N (2*K)).map (U e)).sum=9*K:=by
 induction K with
 | zero=>simp
 | succ k ih=>
  rw[show 2*(k+1)=2*k+2 from by ring,ţ,
    Ĥ,Á,ih]
  have an:(N 2).map (2*k+ ·)=[2*k,2*k+1]:=by
    rw[Ċ,Ċ,Ş]
    simp[Ĵ,ŀ]
  rw[an]
  simp only[Ĵ,ŀ,c,ę,
    add_zero]
  rw[cT,d3]
  have:=he k
  omega
set_option maxHeartbeats 800000 in
theorem b8 {K:ℕ} (e:ℕ->ℕ) (he:∀k,e k<=9) (C:List ℕ):
  ((N (2*K)).map (U e)++C
    ++((N (2*K)).map (U e)).reverse).sum
    =18*K+C.sum:=by
 rw[Á,Á,Ñ,
  gn e he]
 ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bk {q K g:ℕ} (e:ℕ->ℕ):
  ∑k∈A K,(e k:ZMod q)*aB q (4*K+g) k
    =(81:ZMod q)
        *∑k∈A K,(e k:ZMod q)
          *(((10^(2*k))
            *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod q):=by
 rw[Æ]
 refine W rfl fun k hk=> ?_
 rw[b]at hk
 set D:=4*K+g-2-4*k with hD
 have hf:=eZ (m:=q) (L:=4*K+g) (k:=k)
  (by omega:4*k+2<=4*K+g)
 have c2:aB q (4*K+g) k
    =(9:ZMod q)*(10:ZMod q)^(2*k)
        *((10:ZMod q)^D-1):=by
  unfold aB
  rw[hf]
 rw[c2]
 have h9:(9:ZMod q)*(((10^D-1)/9:ℕ):ZMod q)
    =(10:ZMod q)^D-1:=by
  conv_lhs=>rw[←u]
  rw[←E,aP,
    ÿ (S _ _ (by norm_num:(0:ℕ)<10))]
  push_cast
  ring
 have an:(81:ZMod q)
      *(((10^(2*k))*((10^D-1)/9):ℕ):ZMod q)
    =9*(10:ZMod q)^(2*k)
        *(9*(((10^D-1)/9:ℕ):ZMod q)):=by
  have c0:(81:ℕ)*((10^(2*k))*((10^D-1)/9))
      =9*(10^(2*k))*(9*((10^D-1)/9)):=by ring
  conv_lhs=>rw[←u,←E,c0]
  push_cast
  ring
 rw[show(81:ZMod q)*((e k:ZMod q)
      *(((10^(2*k))*((10^D-1)/9):ℕ):ZMod q))
    =(e k:ZMod q)*((81:ZMod q)
        *(((10^(2*k))*((10^D-1)/9):ℕ):ZMod q)) from by ring]
 rw[an,h9]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
set_option maxHeartbeats 800000 in
theorem ai {q:ℕ} (L:List ℕ):
  ((H 10 L:ℕ):ZMod q)=H (10:ZMod q) L:=by
 induction L with
 | nil=>simp[H]
 | cons d t ih=>simp[H,ih]
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem d8 {m K g:ℕ} (hK:1<=K):
  ∑k∈A K,I m (4*K+g) (2*k+1)
    =((10:ZMod m)+(10:ZMod m)^(2*K+g))
        *∑k∈A K,(10:ZMod m)^(2*k):=by
 have an:∑k∈A K,I m (4*K+g) (2*k+1)
    =∑k∈A K,(10:ZMod m)^(2*k+1)
      +∑k∈A K,
         (10:ZMod m)^(4*K+g-1-(2*k+1)):=by
  rw[←ä]
  apply W rfl
  intro k _
  rfl
 rw[an]
 have hA:∑k∈A K,(10:ZMod m)^(2*k+1)
    =(10:ZMod m)*∑k∈A K,(10:ZMod m)^(2*k):=by
  rw[Æ]
  apply W rfl
  intro k _
  rw[pow_succ]
  ring
 have hB:∑k∈A K,(10:ZMod m)^(4*K+g-1-(2*k+1))
    =(10:ZMod m)^(2*K+g)
        *∑k∈A K,(10:ZMod m)^(2*k):=by
  have c0:∑k∈A K,
      (10:ZMod m)^(4*K+g-1-(2*k+1))
      =∑j∈A K,(10:ZMod m)^(2*K+g+2*j):=by
    rw[←ĳ (fun j=>(10:ZMod m)^(2*K+g+2*j)) K]
    apply W rfl
    intro k hk
    rw[b]at hk
    congr 1
    omega
  rw[c0,Æ]
  apply W rfl
  intro j _
  rw[pow_add]
 rw[hA,hB]
 ring
end o
namespace o
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem a6 {q m':ℕ} (h:m'∣q):
  (F h (ZMod m')) (10:ZMod q)=10:=by
 have hh:=map_natCast (F h (ZMod m')) (10:ℕ)
 simpa using hh
set_option maxHeartbeats 800000 in
theorem aQ {q m':ℕ} (h:m'∣q):
  (F h (ZMod m')) (9:ZMod q)=9:=by
 have hh:=map_natCast (F h (ZMod m')) (9:ℕ)
 simpa using hh
set_option maxHeartbeats 800000 in
theorem a4 {q m':ℕ} (h:m'∣q) (L:List ℕ):
  (F h (ZMod m')) (H (10:ZMod q) L)
    =H (10:ZMod m') L:=by
 induction L with
 | nil=>simp[H]
 | cons d t ih=>
  rw[show H (10:ZMod q) (d::t)
      =(d:ZMod q)+10*H (10:ZMod q) t from rfl]
  rw[map_add,map_natCast,map_mul,ih,a6]
  rfl
set_option maxHeartbeats 800000 in
theorem aE {q m':ℕ} (h:m'∣q) (L i:ℕ):
  (F h (ZMod m')) (I q L i)=I m' L i:=by
 unfold I
 rw[map_add,map_pow,map_pow,a6]
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem aH (D MID:List ℕ) (hD:D≠[])
  (c0:∀x∈D,x<10) (e3:D.head hD≠0)
  (d0:MID.Palindrome) (hd:∀x∈MID,x<10)
  {L:List ℕ} (hL:L=D++MID++D.reverse) {P:ℕ}
  (hP:P=H 10 L):
  P≠0/\(G 10 P).Palindrome
    /\(G 10 P).length=2*D.length+MID.length
    /\(G 10 P).sum=2*D.sum+MID.sum:=by
 subst hP;subst hL
 have c2:D.reverse≠[]:=List.reverse_ne_nil_iff.mpr hD
 have ds:∀x∈D++MID++D.reverse,x<10:=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact c0 x hx
    · exact hd x hx
  · exact c0 x (List.mem_reverse.mp hx)
 have cb:D++MID++D.reverse≠[]:=by
  intro h
  exact c2 (List.append_eq_nil_iff.mp h).2
 have hgl? :(D++MID++D.reverse).getLast?
    =some (D.head hD):=by
  rw[List.getLast?_append,List.getLast?_reverse]
  have e5:D.head? =some (D.head hD):=List.head?_eq_some_head hD
  rw[e5]
  simp
 have hlast:∀h:D++MID++D.reverse≠[],
    (D++MID++D.reverse).getLast h≠0:=by
  intro h
  have heq:=(List.getLast_eq_iff_getLast?_eq_some h
    (a:=D.head hD)).mpr hgl?
  rw[heq];exact e3
 have an:G 10 (H 10 (D++MID++D.reverse))
    =D++MID++D.reverse:=
  ą 10 (by norm_num) _ ds hlast
 refine⟨?_, ?_, ?_, ?_⟩
 ·intro e4
  rw[e4]at an
  rw[t]at an
  exact cb an.symm
 ·rw[an]
  apply List.Palindrome.of_reverse_eq
  show(D++MID++D.reverse).reverse=D++MID++D.reverse
  rw[Â,Â,ù,
    d0.reverse_eq,Ð]
 ·rw[an]
  show(D++MID++D.reverse).length=_
  simp only[f,r]
  ring
 ·rw[an]
  show(D++MID++D.reverse).sum=_
  simp only[Á,Ñ]
  ring
set_option maxHeartbeats 800000 in
theorem ofDigits_replicate_zero (s:ℕ):
  H 10 (Q s 0)=0:=by
 induction s with
 | zero=>simp[H]
 | succ s ih=>
  rw[Ĩ,H,ih]
  ring
set_option maxHeartbeats 800000 in
theorem ar {a' b' k:ℕ} (h:max a' b'<=k):
  2^a'*5^b'∣10^k:=by
 have an:(10:ℕ)^k=2^k*5^k:=by
  rw[show(10:ℕ)=2*5 from by norm_num,mul_pow]
 rw[an]
 exact Ħ (pow_dvd_pow 2 (by omega))
  (pow_dvd_pow 5 (by omega))
set_option maxHeartbeats 800000 in
def a7 (a' b' q:ℕ):ℕ:=
 (3^(q-2)-(G 10 (9*2^a'*5^b')).sum/9%3^(q-2))
  %3^(q-2)
set_option maxHeartbeats 800000 in
def a2 (a' b' q:ℕ):ℕ:=
 ((G 10 (9*2^a'*5^b')).sum/9+a7 a' b' q)/3^(q-2)
set_option maxHeartbeats 800000 in
theorem ia {a' b' q s₁ t:ℕ} (hq:4<=q)
  (hA:a'=0\/b'=0) (hM:max a' b'<= s₁):
  ∃D:List ℕ,D.Palindrome/\(∀x∈D,x<10)/\D≠[]
    /\(∀h:D≠[],D.head h≠0)
    /\2^a'*5^b'∣H 10 D
    /\((H 10 D:ZMod 81)=0)
    /\(D.sum=2*3^q*(a2 a' b' q+t))
    /\(a7 a' b' q<3^(q-2)
        /\D.length=2*((G 10 (9*2^a'*5^b')).length
          +s₁+a7 a' b' q)+2*3^(q-2)*t):=by
 classical
 set V:=9*2^a'*5^b' with hV
 have hE:9∣V:=⟨2^a'*5^b',by rw[hV];ring⟩
 have e5:0<V:=by
  rw[hV]
  positivity
 have g6:9∣(G 10 V).sum:=by
  have c0:=Į V
  have:(G 10 V).sum%9=0:=by
    have h':=c0
    rw[z]at h'
    rw[h'.symm]
    exact Ù hE
  exact M this
 set an:=(G 10 V).sum/9 with hN
 have h6:9*an=(G 10 V).sum:=
  Û g6
 set p3:=3^(q-2)with hK
 have d0:0<p3:=pow_pos (by norm_num) _
 set c2:=(p3-an%p3)%p3 with e6
 have g1:c2<p3:=l _ d0
 set w':=c2+p3*t with ej
 set X:=G 10 V++Q s₁ 0
    ++Q w' 9 with hX
 have eb:∀x∈X,x<10:=by
  intro x hx
  rw[hX]at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact Ō (b:=8) hx
    · have:=List.mem_replicate.mp hx
      omega
  · have:=List.mem_replicate.mp hx
    omega
 have ht:X≠[]:=by
  rw[hX]
  intro h
  have h1:=(List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp h).1).1
  exact(Nat.digits_ne_nil_iff_ne_zero.mpr e5.ne') h1
 have h8:X.sum=9*(an+w'):=by
  rw[hX,Á,Á,â,
    â,←h6]
  ring
 have h7:(an+c2)%p3=0:=by
  have hS:an%p3<p3:=l _ d0
  by_cases hz:an%p3=0
  · have hB:c2=0:=by
      rw[e6,hz,ť,Ŧ]
    rw[hB,ŧ]
    exact hz
  · apply Ù
    refine⟨an/p3+1, ?_⟩
    have hR:p3*(an/p3)+an%p3=an:=p _ _
    have h1:p3-an%p3<p3:=by omega
    have h2:c2=p3-an%p3:=by
      rw[e6]
      exact ś h1
    rw[h2,Đ]
    omega
 obtain⟨c,hc⟩:=M h7
 have ds:X.sum=3^q*(c+t):=by
  rw[h8]
  rw[show an+w'=p3*c+p3*t from by
    rw[ej,←hc];ring]
  rw[show(3:ℕ)^q=9*3^(q-2) from by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(q-2)=q from by omega]]
  rw[←hK]
  ring
 set D:=X++X.reverse with hD
 have g7:D.Palindrome:=hD.symm▸List.Palindrome.append_reverse X
 have hn:∀x∈D,x<10:=by
  intro x hx
  rcases List.mem_append.mp (hD▸hx)with hx | hx
  · exact eb x hx
  · exact eb x (List.mem_reverse.mp hx)
 have ho:D≠[]:=by
  rw[hD]
  intro h
  have:=List.append_eq_nil_iff.mp h
  exact ht this.1
 have hr:V%10≠0:=by
  intro h0
  have cb:10∣V:=M h0
  rcases hA with rfl | rfl
  · rw[hV,pow_zero,mul_one]at cb
    have h2:2∣9*5^b':=dvd_trans (by norm_num:2∣10) cb
    have c0:(9*5^b')≡1 [MOD 2]:=by
      have h5:(5:ℕ)≡1 [MOD 2]:=by decide
      have:=Nat.ModEq.mul (by decide:(9:ℕ)≡1 [MOD 2])
        (Nat.ModEq.pow b' h5)
      simpa using this
    rw[z]at c0
    rw[Ù h2]at c0
    norm_num at c0
  · rw[hV,pow_zero,mul_one]at cb
    have h5:5∣9*2^a':=dvd_trans (by norm_num:5∣10) cb
    have hv:(5:ℕ).Coprime (2^a'):=
      (Nat.coprime_comm.mp (by decide:y 2 5)).pow_right _
    have h9:5∣9:=hv.dvd_of_dvd_mul_right h5
    norm_num at h9
 have g2:(G 10 V).head? =some (V%10):=by
  rw[ñ (by norm_num) e5]
  rfl
 have g4:X.head? =some (V%10):=by
  rw[hX,List.head?_append,List.head?_append,g2]
  simp
 have hC:∀h:D≠[],D.head h≠0:=by
  intro h
  have e3:D.head? =some (V%10):=by
    rw[hD,List.head?_append,g4]
    simp
  have e4:D.head? =some (D.head h):=List.head?_eq_some_head h
  rw[e3]at e4
  have hh:D.head h=V%10:=Option.some.inj e4.symm
  rw[hh]
  exact hr
 have h4:H 10 X
    =V+10^((G 10 V).length+s₁)*(10^w'-1):=by
  rw[hX,a3,a3,ofDigits_replicate_zero,
    bK,Ć]
  rw[f,g]
  ring
 have en:2^a'*5^b'∣H 10 X:=by
  rw[h4]
  apply Ü
  · rw[hV]
    exact⟨9,by ring⟩
  · apply dvd_mul_of_dvd_left
    apply ar
    omega
 have h3:H 10 D
    =H 10 X+10^X.length
        *H 10 X.reverse:=by
  rw[hD]
  rw[a3]
 have hF:X.length=(G 10 V).length+s₁+w':=by
  rw[hX,f,f,
    g,g]
 refine⟨D,g7,hn,ho,hC, ?_, ?_, ?_, ?_⟩
 ·rw[h3]
  apply Ü en
  apply dvd_mul_of_dvd_left
  apply ar
  omega
 ·have c0:=cU X
  have g5:((X.sum:ℕ):ZMod 81)=0:=by
    rw[ds]
    have hl:81∣3^q*(c+t):=
      dvd_mul_of_dvd_left (pow_dvd_pow 3 hq) _
    exact(R (ZMod 81) 81 _).mpr hl
  rw[hD,c0,g5,zero_mul]
 ·have hu:a2 a' b' q=c:=by
    show((G 10 (9*2^a'*5^b')).sum/9+a7 a' b' q)
        /3^(q-2)=c
    rw[←hV]
    show(an+c2)/p3=c
    conv_lhs=>rw[hc,mul_comm p3 c]
    exact Ŏ _ d0
  rw[hu,hD,Á,Ñ,ds]
  ring
 ·refine⟨?_, ?_⟩
  · show a7 a' b' q<3^(q-2)
    exact g1
  · show D.length=2*((G 10 V).length+s₁+c2)+2*p3*t
    rw[hD,f,r,hF,ej]
    ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bn {a' b' le:ℕ} {de MID:List ℕ} (hle:de.length=le)
  (he:2^a'*5^b'∣H 10 de) (an:max a' b'<=le):
  2^a'*5^b'∣H 10 (de++MID++de.reverse):=by
 rw[a3,a3]
 apply Ü
 ·apply Ü he
  apply dvd_mul_of_dvd_left
  rw[hle]
  exact ar an
 ·apply dvd_mul_of_dvd_left
  apply ar
  rw[f,hle]
  omega
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem cP (K:ℕ):
  (∑k∈A K,(100:ℕ)^k)≡K [MOD 9]:=by
 rw[←P,à]
 simp only[Ī]
 have an:((100:ℕ):ZMod 9)=1:=by decide
 rw[an]
 simp
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem gx {v ρ S M:ℕ} (hM:0<M)
  (cb:(4*3^v).Coprime M):
  ∃t:ℕ,t<M/\M∣4*3^v*(ρ+t)+18*S:=by
 haveI:NeZero M:=⟨hM.ne'⟩
 set u:ZMod M:=((4*3^v:ℕ):ZMod M)with hu
 have c2:IsUnit u:=by
  rw[hu,x]
  exact cb
 set t:ℕ:=(-(↑(4*3^v*ρ+18*S)*u⁻¹):ZMod M).val with ht
 have d0:u*(t:ZMod M)=-(↑(4*3^v*ρ+18*S):ZMod M):=by
  show u*((-(↑(4*3^v*ρ+18*S)*u⁻¹):ZMod M).val:ZMod M)=_
  rw[Ï,æ]
  calc u*(-(↑(4*3^v*ρ+18*S)*u⁻¹))
      =-(u*(↑(4*3^v*ρ+18*S)*u⁻¹)):=by rw[mul_neg]
    _=-(↑(4*3^v*ρ+18*S)*(u*u⁻¹)):=by ring
    _=-↑(4*3^v*ρ+18*S):=by
        rw[Î _ c2];ring
 refine⟨t, ?_, ?_⟩
 ·show t<M
  exact ŭ _
 ·have hcast:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)=0:=by
    have ds:u=(4:ZMod M)*(3:ZMod M)^v:=by
      rw[hu];push_cast;ring
    have an:u*(t:ZMod M)=-(u*↑ρ+18*↑S):=by
      rw[d0]
      congr 1
      rw[hu]
      push_cast
      ring
    have c0:u*((ρ:ZMod M)+(t:ZMod M))+18*(S:ZMod M)
        =0:=by
      linear_combination an
    have heq:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)
        =u*(↑ρ+↑t)+18*↑S:=by
      rw[ds]
      push_cast
      ring
    rw[heq,c0]
  exact(R (ZMod M) M _).mp hcast
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bI {v ρ S M w:ℕ} (hM:0<M)
  (e3:(4*3^v).Coprime M) (cb:M.Coprime (2^w)):
  ∃t:ℕ,t<M*2^w/\2^w∣(ρ+t)
      /\M∣4*3^v*(ρ+t)+18*S:=by
 obtain⟨t0,e6,c0⟩:=gx (v:=v) (ρ:=ρ) (S:=S) (M:=M)
  hM e3
 by_cases hw:0<w
 ·haveI:NeZero (2^w):=⟨by positivity⟩
  set Mu:ZMod (2^w):=(M:ZMod (2^w))with an
  have ds:IsUnit Mu:=by
    rw[an,x]
    exact cb
  set s:=(-(↑ρ+↑t0:ZMod (2^w))*Mu⁻¹).val with hs
  have e4:Mu*(s:ZMod (2^w))=-(↑ρ+↑t0):=by
    show Mu*((-(↑ρ+↑t0)*Mu⁻¹:ZMod (2^w)).val:ZMod (2^w))=_
    rw[Ï,æ]
    calc Mu*(-(↑ρ+↑t0)*Mu⁻¹)
        =-((↑ρ+↑t0)*(Mu*Mu⁻¹)):=by ring
      _=-(↑ρ+↑t0):=by rw[Î _ ds];ring
  set t:=t0+M*s with ht
  refine⟨t, ?_, ?_, ?_⟩
  · show t<M*2^w
    have g2:s<2^w:=ŭ _
    have e5:M*s<=M*(2^w-1):=
      À M (by omega)
    have g1:0<M*2^w:=ü hM (by positivity)
    have en:M<=M*2^w:=Ç M (by positivity)
    have e:(M-1)+M*(2^w-1)=M*2^w-1:=by
      rw[ė,ņ]
      omega
    calc t0+M*s<=(M-1)+M*(2^w-1):=by
          apply Nat.add_le_add _ e5
          omega
      _=M*2^w-1:=e
      _<M*2^w:=by omega
  · have eb:((ρ+t:ℕ):ZMod (2^w))=0:=by
      have e:((ρ+t:ℕ):ZMod (2^w))=↑ρ+(↑t0+Mu*↑s):=by
        rw[ht]
        push_cast
        rw[←an]
      rw[e,e4]
      ring
    exact(R (ZMod (2^w)) (2^w) _).mp eb
  · have d0:t%M=t0%M:=by
      rw[ht,į]
    have hcast:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)=0:=by
      have ej:(t:ZMod M)=(t0:ZMod M):=by
        rw[P]
        exact d0
      have c2:((4*3^v*(ρ+t0)+18*S:ℕ):ZMod M)=0:=
        (R (ZMod M) M _).mpr c0
      have e:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)
         =((4*3^v*(ρ+t0)+18*S:ℕ):ZMod M):=by
        push_cast
        rw[ej]
      rw[e]
      exact c2
    exact(R (ZMod M) M _).mp hcast
 ·have h0:w=0:=Ł hw
  subst h0
  refine⟨t0, ?_, ?_,c0⟩
  · rw[pow_zero,mul_one]
    exact e6
  · rw[pow_zero]
    exact one_dvd _
set_option maxHeartbeats 800000 in
theorem bf {a b v m z a' b' P:ℕ}
  (e5:2^a'*5^b'∣P) (eb:3^v*m∣P)
  (ha:a<=a'+z) (hb:b<=b'+z) (an:m.Coprime 30):
  2^a*5^b*3^v*m∣P*10^z:=by
 have en:m.Coprime 2:=by
  have h:y 2 m:=(Nat.prime_two.coprime_iff_not_dvd).mpr
    (by
      intro h2
      have c0:(2:ℕ)∣m.gcd 30:=ģ h2 (by norm_num)
      have hg:m.gcd 30=1:=an
      rw[hg]at c0
      norm_num at c0)
  exact h.symm
 have g1:m.Coprime 5:=by
  have h:y 5 m:=(Nat.prime_five.coprime_iff_not_dvd).mpr
    (by
      intro h5
      have c2:(5:ℕ)∣m.gcd 30:=ģ h5 (by norm_num)
      have hg:m.gcd 30=1:=an
      rw[hg]at c2
      norm_num at c2)
  exact h.symm
 have cb:(2^a*5^b).Coprime (3^v*m):=by
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · apply Nat.Coprime.mul_left
    · exact((by decide:y 2 3).pow_right v).pow_left a
    · exact((by decide:y 5 3).pow_right v).pow_left b
  · apply Nat.Coprime.mul_left
    · exact(en.symm.pow_left a)
    · exact(g1.symm.pow_left b)
 have e4:10^z=2^z*5^z:=by
  rw[show(10:ℕ)=2*5 from by norm_num,mul_pow]
 have e6:2^a∣2^a'*2^z:=by
  rw[←pow_add]
  exact pow_dvd_pow 2 ha
 have ej:5^b∣5^b'*5^z:=by
  rw[←pow_add]
  exact pow_dvd_pow 5 hb
 have ds:2^a*5^b∣(2^a'*5^b')*10^z:=by
  rw[e4]
  have e:2^a'*5^b'*(2^z*5^z)
      =(2^a'*2^z)*(5^b'*5^z):=by ring
  rw[e]
  exact Ħ e6 ej
 have d0:2^a*5^b∣P*10^z:=
  dvd_trans ds (Nat.mul_dvd_mul_right e5 (10^z))
 have e3:3^v*m∣P*10^z:=dvd_mul_of_dvd_left eb _
 have h:=cb.mul_dvd_of_dvd_of_dvd d0 e3
 have e:2^a*5^b*(3^v*m)=2^a*5^b*3^v*m:=
  by ring
 rwa[e]at h
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem aJ {a' b' q s₁ t:ℕ} (hS:2<=q) (hF:q<=4)
  (hu:a'=0\/b'=0) (hK:max a' b'<= s₁):
  ∃D:List ℕ,D.Palindrome/\(∀x∈D,x<10)/\D≠[]
    /\(∀h:D≠[],D.head h≠0)
    /\2^a'*5^b'∣H 10 D
    /\(3^q∣H 10 D)
    /\(D.sum=2*3^q*(a2 a' b' q+t))
    /\(a7 a' b' q<3^(q-2)
        /\D.length=2*((G 10 (9*2^a'*5^b')).length
          +s₁+a7 a' b' q)+2*3^(q-2)*t):=by
 classical
 set V:=9*2^a'*5^b' with hV
 have hB:9∣V:=⟨2^a'*5^b',by rw[hV];ring⟩
 have e5:0<V:=by
  rw[hV]
  positivity
 have g5:9∣(G 10 V).sum:=by
  have c2:=Į V
  have:(G 10 V).sum%9=0:=by
    have h':=c2
    rw[z]at h'
    rw[h'.symm]
    exact Ù hB
  exact M this
 set an:=(G 10 V).sum/9 with hM
 have h4:9*an=(G 10 V).sum:=
  Û g5
 set p3:=3^(q-2)with hE
 have d0:0<p3:=pow_pos (by norm_num) _
 set c0:=(p3-an%p3)%p3 with e6
 have g1:c0<p3:=l _ d0
 set w':=c0+p3*t with ej
 set X:=G 10 V++Q s₁ 0
    ++Q w' 9 with hX
 have eb:∀x∈X,x<10:=by
  intro x hx
  rw[hX]at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact Ō (b:=8) hx
    · have:=List.mem_replicate.mp hx
      omega
  · have:=List.mem_replicate.mp hx
    omega
 have ho:X≠[]:=by
  rw[hX]
  intro h
  have h1:=(List.append_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp h).1).1
  exact(Nat.digits_ne_nil_iff_ne_zero.mpr e5.ne') h1
 have h7:X.sum=9*(an+w'):=by
  rw[hX,Á,Á,â,
    â,←h4]
  ring
 have h6:(an+c0)%p3=0:=by
  have hR:an%p3<p3:=l _ d0
  by_cases hz:an%p3=0
  · have hv:c0=0:=by
      rw[e6,hz,ť,Ŧ]
    rw[hv,ŧ]
    exact hz
  · apply Ù
    refine⟨an/p3+1, ?_⟩
    have hN:p3*(an/p3)+an%p3=an:=p _ _
    have h1:p3-an%p3<p3:=by omega
    have h2:c0=p3-an%p3:=by
      rw[e6]
      exact ś h1
    rw[h2,Đ]
    omega
 obtain⟨c,hc⟩:=M h6
 have ds:X.sum=3^q*(c+t):=by
  rw[h7]
  rw[show an+w'=p3*c+p3*t from by
    rw[ej,←hc];ring]
  rw[show(3:ℕ)^q=9*3^(q-2) from by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(q-2)=q from by omega]]
  rw[←hE]
  ring
 set D:=X++X.reverse with hD
 have g6:D.Palindrome:=hD.symm▸List.Palindrome.append_reverse X
 have h8:∀x∈D,x<10:=by
  intro x hx
  rcases List.mem_append.mp (hD▸hx)with hx | hx
  · exact eb x hx
  · exact eb x (List.mem_reverse.mp hx)
 have hl:D≠[]:=by
  rw[hD]
  intro h
  have:=List.append_eq_nil_iff.mp h
  exact ho this.1
 have hn:V%10≠0:=by
  intro h0
  have cb:10∣V:=M h0
  rcases hu with rfl | rfl
  · rw[hV,pow_zero,mul_one]at cb
    have h2:2∣9*5^b':=dvd_trans (by norm_num:2∣10) cb
    have c2:(9*5^b')≡1 [MOD 2]:=by
      have h5:(5:ℕ)≡1 [MOD 2]:=by decide
      have:=Nat.ModEq.mul (by decide:(9:ℕ)≡1 [MOD 2])
        (Nat.ModEq.pow b' h5)
      simpa using this
    rw[z]at c2
    rw[Ù h2]at c2
    norm_num at c2
  · rw[hV,pow_zero,mul_one]at cb
    have h5:5∣9*2^a':=dvd_trans (by norm_num:5∣10) cb
    have ht:(5:ℕ).Coprime (2^a'):=
      (Nat.coprime_comm.mp (by decide:y 2 5)).pow_right _
    have h9:5∣9:=ht.dvd_of_dvd_mul_right h5
    norm_num at h9
 have g2:(G 10 V).head? =some (V%10):=by
  rw[ñ (by norm_num) e5]
  rfl
 have g4:X.head? =some (V%10):=by
  rw[hX,List.head?_append,List.head?_append,g2]
  simp
 have hA:∀h:D≠[],D.head h≠0:=by
  intro h
  have e3:D.head? =some (V%10):=by
    rw[hD,List.head?_append,g4]
    simp
  have e4:D.head? =some (D.head h):=List.head?_eq_some_head h
  rw[e3]at e4
  have hh:D.head h=V%10:=Option.some.inj e4.symm
  rw[hh]
  exact hn
 have h3:H 10 X
    =V+10^((G 10 V).length+s₁)*(10^w'-1):=by
  rw[hX,a3,a3,ofDigits_replicate_zero,
    bK,Ć]
  rw[f,g]
  ring
 have en:2^a'*5^b'∣H 10 X:=by
  rw[h3]
  apply Ü
  · rw[hV]
    exact⟨9,by ring⟩
  · apply dvd_mul_of_dvd_left
    apply ar
    omega
 have g7:H 10 D
    =H 10 X+10^X.length
        *H 10 X.reverse:=by
  rw[hD]
  rw[a3]
 have hC:X.length=(G 10 V).length+s₁+w':=by
  rw[hX,f,f,
    g,g]
 refine⟨D,g6,h8,hl,hA, ?_, ?_, ?_, ?_⟩
 ·rw[g7]
  apply Ü en
  apply dvd_mul_of_dvd_left
  apply ar
  omega
 ·rw[hD]
  apply dL X hF
  rw[ds]
  exact⟨2*(c+t),by ring⟩
 ·have hr:a2 a' b' q=c:=by
    show((G 10 (9*2^a'*5^b')).sum/9+a7 a' b' q)
        /3^(q-2)=c
    rw[←hV]
    show(an+c0)/p3=c
    conv_lhs=>rw[hc,mul_comm p3 c]
    exact Ŏ _ d0
  rw[hr,hD,Á,Ñ,ds]
  ring
 ·refine⟨?_, ?_⟩
  · show a7 a' b' q<3^(q-2)
    exact g1
  · show D.length=2*((G 10 V).length+s₁+c0)+2*p3*t
    rw[hD,f,r,hC,ej]
    ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bo {le K g:ℕ} (de:List ℕ) (C:List ℕ):
  ∃s₀:ℕ,
    (H (10:ZMod (3^0)) de
        +H (10:ZMod (3^0)) de.reverse
          *(10:ZMod (3^0))^(le+(4*K+g)))
      +(10:ZMod (3^0))^le
        *(H (10:ZMod (3^0)) C
          *(10:ZMod (3^0))^(2*K)
         +(9*∑k∈A K,I (3^0) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^0))))=0:=by
 refine⟨0, ?_⟩
 rw[pow_zero]
 exact ŕ _ _
set_option maxHeartbeats 800000 in
theorem bT {b k:ℕ}:∀(L:List ℕ),
  (∀d∈L,k∣d)->k∣H b L:=by
 intro L hL
 induction L with
 | nil=>exact dvd_zero _
 | cons d t ih=>
    rw[Þ]
    exact Ü (hL d (by simp))
      (dvd_mul_of_dvd_right (ih (fun x hx=>hL x (by simp[hx]))) b)
end o
namespace o
set_option maxHeartbeats 800000 in
def tz (x:ℕ):ℕ:=((G 10 x).takeWhile (· =0)).length
set_option maxHeartbeats 800000 in
theorem bW {n:ℕ} (h:¬10∣n):tz n=0:=by
 have c2:n%10≠0:=fun e=>h (M e)
 unfold tz
 cases hd:G 10 n with
 | nil=>rfl
 | cons d ds=>
  have d0:0<n:=ē (fun e=>by
    rw[e,t]at hd
    exact nomatch hd)
  have c0:n%10=d:=by
    have an:=ñ (b:=10) (by norm_num) d0
    rw[hd]at an
    exact(List.cons.inj an).1.symm
  rw[Ŋ]
  have cb:d≠0:=fun e=>c2 (c0.trans e)
  simp[cb]
set_option maxHeartbeats 800000 in
theorem cf {a v m:ℕ} (c0:m.Coprime 30):
  ¬10∣2^a*3^v*m:=by
 intro h
 have h5:5∣2^a*3^v*m:=
  dvd_trans (by norm_num:(5:ℕ)∣10) h
 rcases(Nat.Prime.dvd_mul (by norm_num:ć 5)).mp h5
    with c2 | h5m
 ·rcases(Nat.Prime.dvd_mul (by norm_num:ć 5)).mp c2
      with h52 | h53
  · exact absurd (Nat.Prime.dvd_of_dvd_pow
      (by norm_num:ć 5) h52) (by decide)
  · exact absurd (Nat.Prime.dvd_of_dvd_pow
      (by norm_num:ć 5) h53) (by decide)
 ·have an:m.Coprime 5:=
    c0.coprime_dvd_right (by norm_num:(5:ℕ)∣30)
  have hg:(5:ℕ)∣C m 5:=ģ h5m (dvd_refl 5)
  rw[an]at hg
  exact absurd hg (by decide)
set_option maxHeartbeats 800000 in
abbrev jl (n z:ℕ) (L:List ℕ):Prop:=
 (∀x∈L,x<10)/\L≠[]/\L.getLast? ≠some 0
  /\L.Palindrome/\L.length+z=n
  /\z=tz n/\n∣H 10 L*10^z/\n∣L.sum
set_option maxHeartbeats 800000 in
abbrev aj (n:ℕ):Prop:=
 ∃P z:ℕ,P≠0
  /\z=tz n
  /\(G 10 P).Palindrome
  /\(G 10 P).length+z=n
  /\n∣P*10^z
  /\n∣(G 10 P).sum
set_option maxHeartbeats 800000 in
abbrev ch (n:ℕ):Prop:=
 ∃P z:ℕ,P≠0
  /\(0<z->10∣n)
  /\(G 10 P).Palindrome
  /\(G 10 P).length+z=n
  /\n∣P*10^z
  /\n∣(G 10 P).sum
set_option maxHeartbeats 800000 in
theorem cB {n:ℕ} (an:¬10∣n):
  ch n->aj n:=by
 rintro⟨P,z,hP,cb,c2,hlen,c0,hσ⟩
 have d0:z=0:=by
  rcases K z with e | hp
  · exact e
  · exact absurd (cb hp) an
 subst d0
 refine⟨P,0,hP,(bW an).symm,c2, ?_, ?_,hσ⟩
 ·simpa using hlen
 ·simpa using c0
variable {m:ℕ} [NeZero m]
variable {M:ℕ} [NeZero M]
set_option maxHeartbeats 800000 in
theorem b9 (m:ℕ):72*((m-1)/9+1)<=8*(m-1)+72:=by
 have h:=p (m-1) 9
 omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def iA:List (ℕ×ℕ×List ℕ):=[
 (22,0,[2,0,0,0,0,0,0,0,0,0,9,9,0,0,0,0,0,0,0,0,0,2]),
 (44,0,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,9,9,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]),
 (66,0,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,9,9,9,9,9,9,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4]),
 (14,0,[2,8,1,3,0,0,0,0,0,0,3,1,8,2]),
 (19,0,[6,9,5,6,1,0,0,0,0,3,0,0,0,0,1,6,5,9,6]),
 (26,0,[2,9,2,9,9,9,3,0,0,9,0,0,0,0,0,0,9,0,0,3,9,9,9,2,9,2]),
 (28,0,[2,3,1,9,9,9,5,0,0,9,0,0,9,0,0,9,0,0,9,0,0,5,9,9,9,1,3,2]),
 (34,0,[6,9,9,9,9,9,9,9,9,9,3,9,3,0,0,0,0,0,0,0,0,3,9,3,9,9,9,9,9,9,9,9,9,6]),
 (37,0,[2,9,9,9,9,5,0,0,0,0,5,0,0,0,0,5,0,0,5,0,0,5,0,0,0,0,5,0,0,0,0,5,9,9,9,9,2]),
 (38,0,[2,9,5,9,2,9,9,9,9,9,6,0,9,0,9,0,0,9,9,9,9,0,0,9,0,9,0,6,9,9,9,9,9,2,9,5,9,2]),
 (46,0,[6,5,1,0,0,9,9,9,9,9,9,9,9,0,9,0,9,9,9,0,9,0,9,9,0,9,0,9,9,9,0,9,0,9,9,9,9,9,9,9,9,0,0,1,5,6]),
 (7,0,[1,0,3,6,3,0,1]),
 (11,0,[1,0,1,0,9,0,9,0,1,0,1]),
 (13,0,[1,0,0,0,2,7,6,7,2,0,0,0,1]),
 (17,0,[2,7,5,9,0,0,0,0,5,0,0,0,0,9,5,7,2]),
 (23,0,[6,8,1,9,0,0,0,0,0,9,0,3,0,9,0,0,0,0,0,9,1,8,6]),
 (29,0,[2,9,7,9,9,9,9,0,0,9,0,0,9,0,1,0,9,0,0,9,0,0,9,9,9,9,7,9,2]),
 (31,0,[6,9,3,9,9,9,9,9,3,1,0,0,0,0,9,3,9,0,0,0,0,1,3,9,9,9,9,9,3,9,6]),
 (41,0,[2,9,9,9,9,9,0,0,0,0,6,0,0,0,0,0,0,5,0,3,1,3,0,5,0,0,0,0,0,0,6,0,0,0,0,9,9,9,9,9,2]),
 (43,0,[2,9,7,9,9,9,9,9,9,9,9,0,0,9,9,0,9,9,9,9,4,5,4,9,9,9,9,0,9,9,0,0,9,9,9,9,9,9,9,9,7,9,2]),
 (47,0,[6,9,7,6,9,9,9,9,9,9,9,9,9,0,9,0,9,9,9,0,9,0,9,3,9,0,9,0,9,9,9,0,9,0,9,9,9,9,9,9,9,9,9,6,7,9,6]),
 (49,0,[6,7,9,9,8,9,9,9,9,9,9,9,3,0,0,0,0,0,0,0,9,0,7,0,3,0,7,0,9,0,0,0,0,0,0,0,3,9,9,9,9,9,9,9,8,9,9,7,6]),
 (59,0,[2,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0,9,9,9,9,9,9,8,0,8,6,0,0,0,5,0,0,0,6,8,0,8,9,9,9,9,9,9,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,2]),
 (67,0,[2,9,8,9,9,9,9,9,4,0,0,0,0,0,0,0,0,0,0,5,0,0,9,0,0,0,9,0,0,9,0,0,0,1,0,0,0,9,0,0,9,0,0,0,9,0,0,5,0,0,0,0,0,0,0,0,0,0,4,9,9,9,9,9,8,9,2]),
 (83,0,[4,0,9,2,9,9,2,0,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0,9,9,9,9,9,0,9,9,9,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,9,0,9,9,9,9,9,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0,0,2,9,9,2,9,0,4])
 ]
set_option maxHeartbeats 800000 in
def aL (n:ℕ):ℕ×List ℕ:=
 match iA.find? (fun t=>t.1==n)with
 | some (_,z,L)=>(z,L)
 | none=>(0,[])
set_option maxHeartbeats 800000 in
theorem b3 {n:ℕ}
  (h:decide (jl n (aL n).1 (aL n).2)=true):
  aj n:=by
 obtain⟨d0,e3,ds,c2,hlen,cb,c0,hσ⟩:=
  of_decide_eq_true h
 have hlast:∀h':(aL n).2≠[],((aL n).2).getLast h'≠0:=by
  intro h' hh
  apply ds
  rw[List.getLast?_eq_getLast_of_ne_nil h']
  rw[hh]
 have an:G 10 (H 10 (aL n).2)=(aL n).2:=
  ą 10 (by norm_num) _ d0 hlast
 refine⟨H 10 (aL n).2,(aL n).1, ?_,cb, ?_, ?_, ?_, ?_⟩
 ·intro h0
  rw[h0,t]at an
  exact e3 an.symm
 ·rw[an];exact c2
 ·rw[an];exact hlen
 ·exact c0
 ·rw[an];exact hσ
set_option maxHeartbeats 800000 in
def d7 (a b v m:ℕ):Prop:=
 1<=a/\b=0/\(11∣m\/101∣m)
end o
end A084017src
section A084017R2src
namespace o
open Finset List Nat BigOperators Pointwise
theorem bg {α:Type*} [Semiring α] (b:α) (d:ℕ)
  (L:List ℕ):
  H b (d::L)=(d:α)+b*H b L:=rfl
theorem eH (L:List ℕ):
  H (-1:ZMod 11) L.reverse
    =(-1:ZMod 11)^(L.length+1)
        *H (-1:ZMod 11) L:=by
 induction L with
 | nil=>simp[H]
 | cons x L ih=>
  rw[ı,a3,r,
    aq,ih,m,bg]
  have hpow:(-1:ZMod 11)^(L.length+2)=(-1)^L.length:=by
    rw[pow_add]
    have h2:(-1:ZMod 11)^2=1:=by norm_num
    rw[h2,mul_one]
  rw[show L.length+1+1=L.length+2 from rfl,hpow,pow_succ]
  ring
theorem bC (A:List ℕ):
  H (10:ZMod 11) (A++A.reverse)=0:=by
 have an:(10:ZMod 11)=-1:=by decide
 rw[an,a3,eH]
 have e:(-1:ZMod 11)^A.length
      *((-1:ZMod 11)^(A.length+1)
         *H (-1:ZMod 11) A)
    =-H (-1:ZMod 11) A:=by
  rw[←mul_assoc,←pow_add,
    show A.length+(A.length+1)=2*A.length+1 from by ring,
    pow_succ,pow_mul]
  have h2:(-1:ZMod 11)^2=1:=by norm_num
  rw[h2,one_pow,one_mul]
  ring
 rw[e,add_neg_cancel]
theorem bb {L:List ℕ} (hL:L.Palindrome)
  (c2:Even L.length):
  H (10:ZMod 11) L=0:=by
 set n:=L.length/2 with hn
 have cb:n+n=L.length:=by
  obtain⟨c,hc⟩:=c2;omega
 have an:L=L.take n++(L.take n).reverse:=by
  have e1:L.drop n=(L.take n).reverse:=by
    have e2:L.reverse.take n=(L.drop (L.length-n)).reverse:=
      List.take_reverse
    rw[hL.reverse_eq]at e2
    have c0:L.length-n=n:=by omega
    rw[c0]at e2
    rw[e2]
    exact(ù _).symm
  have e3:L=L.take n++L.drop n:=(List.take_append_drop n L).symm
  rw[e1]at e3
  exact e3
 conv_lhs=>rw[an]
 exact bC _
theorem iq {L i:ℕ} (c0:Even L) (hi:i<L):
  I 11 L i=0:=by
 unfold I
 have an:(10:ZMod 11)=-1:=by decide
 rw[an]
 obtain⟨c,hc⟩:=c0
 rcases Nat.even_or_odd i with he | ho
 ·have cb:Odd (L-1-i):=by
    obtain⟨k,hk⟩:=he
    exact⟨c-k-1,by omega⟩
  rw[he.neg_one_pow,cb.neg_one_pow]
  norm_num
 ·have c2:Even (L-1-i):=by
    obtain⟨k,hk⟩:=ho
    exact⟨c-k-1,by omega⟩
  rw[ho.neg_one_pow,c2.neg_one_pow]
  norm_num
theorem ofDigits_append_zero {α:Type*} [Semiring α] (b:α) (D:List ℕ):
  H b (D++[0])=H b D:=by
 rw[a3,aq]
 simp
end o
namespace o
open Finset List Nat BigOperators Pointwise
theorem gr (s:ℕ):99∣10^(2*s)-1:=by
 have h:(10:ℕ)^(2*s)≡1 [MOD 99]:=by
  have an:(10:ℕ)^2≡1 [MOD 99]:=by decide
  have:=Nat.ModEq.pow s an
  rwa[←pow_mul,one_pow]at this
 exact(Ĭ (S _ _ (by norm_num))).mp h.symm
theorem b2 (s:ℕ):
  99*((10^(2*s)-1)/99)=10^(2*s)-1:=
 Û (gr s)
theorem dw (s:ℕ):
  (10^(2*s)-1)/9=11*((10^(2*s)-1)/99):=by
 have h:=b2 s
 have h':=aP (2*s)
 omega
theorem fP (s:ℕ):
  (10^(2*(s+1))-1)/99=100*((10^(2*s)-1)/99)+1:=by
 have c0:=b2 s
 have an:=b2 (s+1)
 have e:10^(2*(s+1))-1
    =100*(10^(2*s)-1)+99:=by
  have hp:1<=10^(2*s):=S _ _ (by norm_num)
  rw[show 2*(s+1)=2*s+2 from by ring,pow_add,
    show(10:ℕ)^2=100 from by norm_num]
  omega
 omega
theorem e8 {s:ℕ} (hs:1<= s):
  y ((10^(2*s)-1)/99) 100:=by
 obtain⟨s,rfl⟩:∃k,s=k+1:=⟨s-1,by omega⟩
 rw[fP]
 have h:(100:ℕ).Coprime (1+((10^(2*s)-1)/99)*100):=
  (Ą 100 1 _).mpr (Ğ 100)
 have e:100*((10^(2*s)-1)/99)+1
    =1+((10^(2*s)-1)/99)*100:=by ring
 rw[e]
 exact h.symm
theorem gs (a b:ℕ):
  C ((10^(2*a)-1)/99) ((10^(2*b)-1)/99)
    =(10^(2*C a b)-1)/99:=by
 have an:=b2 a
 have c0:=b2 b
 have c2:=b2 (C a b)
 have h:=ó 99 ((10^(2*a)-1)/99)
  ((10^(2*b)-1)/99)
 rw[an,c0]at h
 have e:C (10^(2*a)-1) (10^(2*b)-1)
    =10^(2*C a b)-1:=by
  rw[ă,ó]
 rw[e,←c2]at h
 exact(ĩ (by norm_num:0<99) h).symm
theorem gu:(10^(2*1)-1)/99=1:=by norm_num
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
theorem ec {K g:ℕ} (h0:M.Coprime 10) (cb:11∣M)
  (hg:4<=g) (hT:g%4=0)
  (hK:M<=1+9*(K/2)) (t:ZMod M)
  (ht:(F cb (ZMod 11)) t=0):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\(∑k∈A K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))
        =t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set an:=M/11 with hM
 have g2:M=11*an:=(Û cb).symm
 have hE:0<an:=by
  have h1:11<=M:=é (ĕ M) cb
  omega
 haveI:NeZero an:=⟨by omega⟩
 set u:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/99)else 1 with hu
 set w:ℕ->ZMod an:=fun i=>(u i:ZMod an)with hw
 have h4:∀i,C (C (u (2*i)) (u (2*i+1))) an=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[hu];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    obtain⟨c,hc⟩:∃c,g=4*c:=⟨g/4,by omega⟩
    have ds:2∣L-2-4*(2*i):=by
      refine⟨2*K+2*c-1-4*i, ?_⟩
      rw[hL]
      omega
    have e3:2∣L-2-4*(2*i+1):=by
      refine⟨2*K+2*c-1-2*(2*i+1), ?_⟩
      rw[hL]
      omega
    have hR:1<=L-2-4*(2*i):=by rw[hL];omega
    have hS:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have e4:∀d:ℕ,2∣d->(10^d-1)/99
        =(10^(2*(d/2))-1)/99:=fun d hd=>by
      obtain⟨s,rfl⟩:=hd
      rw[show 2*s/2=s from by omega]
    have hz:(L-2-4*(2*i))/2
        =(L-2-4*(2*i+1))/2+2:=by
      obtain⟨x1,hV⟩:=ds
      obtain⟨x2,hX⟩:=e3
      omega
    have g6:Odd ((L-2-4*(2*i+1))/2):=by
      refine⟨K+c-2-2*i, ?_⟩
      have e:L-2-4*(2*i+1)
         =2*(2*K+2*c-3-4*i):=by
        rw[hL];omega
      rw[e,show 2*(2*K+2*c-3-4*i)/2
         =2*K+2*c-3-4*i from by omega]
      omega
    have hn:C (10^(2*(2*i))
        *((10^(L-2-4*(2*i))-1)/99))
        (10^(2*(2*i+1))
         *((10^(L-2-4*(2*i+1))-1)/99))
        =10^(4*i)*((10^(2*C
          ((L-2-4*(2*i))/2)
          ((L-2-4*(2*i+1))/2))-1)/99):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,ö,ó]
      have g7:1<=(L-2-4*(2*i))/2:=by omega
      rw[e4 _ ds]
      have h3:y
         ((10^(2*((L-2-4*(2*i))/2))-1)/99) (10^2):=
        e8 g7
      rw[show C ((10^(2*((L-2-4*(2*i))/2))-1)/99)
         (10^2*((10^(L-2-4*(2*i+1))-1)/99))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/99))
          ((10^(2*((L-2-4*(2*i))/2))-1)/99)
         from v _ _]
      rw[Nat.Coprime.gcd_mul_left_cancel
        ((10^(L-2-4*(2*i+1))-1)/99) h3.symm]
      rw[v,e4 _ e3,gs]
    rw[hn]
    have hl:C ((L-2-4*(2*i))/2)
        ((L-2-4*(2*i+1))/2)=1:=by
      rw[hz,ý]
      obtain⟨c2,h9⟩:=g6
      rw[h9,v]
      exact Nat.coprime_iff_gcd_eq_one.mp
        (Nat.coprime_two_right.mpr ⟨c2,rfl⟩)
    rw[hl,gu,mul_one,v]
    have e6:an.Coprime 10:=
      Nat.Coprime.coprime_dvd_left ⟨11,by omega⟩ h0
    exact Nat.coprime_iff_gcd_eq_one.mp (e6.pow_right (4*i))
  · rw[hu];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have h8:∀i,w i=(u i:ZMod an):=fun i=>rfl
 have h6:(0:ZMod an)∈({0}:D (ZMod an)):=
  Ä 0
 have g5:({0}:D (ZMod an)).card=1:=þ 0
 have hF:an<=1+9*(K/2):=by
  have h:=hK
  omega
 have en:({0}:D (ZMod an))
    +∑i∈A (2*r),Y (w i) 9=Ò:=
  bO (m:=an) h8 h4 h6 (r:=r) (by rw[g5];omega)
 have g1:11∣t.val:=by
  have hc:((t.val:ℕ):ZMod 11)
      =(F cb (ZMod 11)) t:=by
    have h2:t=((t.val:ℕ):ZMod M):=
      ((Ï t).trans (æ _ _)).symm
    conv_rhs=>rw[h2]
    rw[map_natCast]
  rw[←hc]at ht
  exact(R (ZMod 11) 11 _).mp ht
 set c0:ℕ:=t.val/11 with hN
 have hB:11*c0=t.val:=Û g1
 have d0:((c0:ℕ):ZMod an)∈({0}:D (ZMod an))
    +∑i∈A (2*r),Y (w i) 9:=by
  rw[en];exact û _
 rw[X]at d0
 obtain⟨s,hs,c',hc',hsum⟩:=d0
 rw[q]at hs
 obtain⟨d,hd,hh⟩:=bP hc'
 have eb:∑k∈A (2*r),(d k:ZMod an)*w k
    =((c0:ℕ):ZMod an):=by
  rw[←hh,←hsum,hs,zero_add]
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact Ú 9
 ·
  have h7:∀k,k<K->
      (10:ℕ)^(2*k)*((10^(L-2-4*k)-1)/9)
        =11*(10^(2*k)*((10^(L-2-4*k)-1)/99)):=by
    intro k hk
    have hD:2∣L-2-4*k:=by
      obtain⟨c,hc⟩:∃c,g=4*c:=⟨g/4,by omega⟩
      refine⟨2*K+2*c-1-2*k, ?_⟩
      rw[hL]
      omega
    obtain⟨s',hU⟩:=hD
    have e:L-2-4*k=2*s':=by omega
    rw[e,dw,←e]
    ring
  have h5:∑k∈A K,
      ((if k<2*r then d k else 0:ℕ):ZMod M)
      *(((10:ℕ)^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have hA:A (2*r)⊆A K:=by
      intro x hx;rw[b]at hx⊢;omega
    rw[←č hA (fun k hk ho=>by
      rw[if_neg (mt Finset.mem_range.mpr ho),õ,zero_mul])]
    refine W rfl fun k hk=> ?_
    rw[if_pos (Finset.mem_range.mp hk)]
  rw[h5]
  have hcast:(∑k∈A (2*r),(d k:ZMod M)
      *(((10:ℕ)^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))
      =((11*∑k∈A (2*r),
         d k*(10^(2*k)*((10^(4*K+g-2-4*k)-1)/99))
        :ℕ):ZMod M):=by
    conv_rhs=>rw[E,à,Æ]
    refine W rfl fun k hk=> ?_
    rw[b]at hk
    rw[h7 k (by omega)]
    push_cast
    ring
  rw[hcast]
  have g4:11*∑k∈A (2*r),
      d k*(10^(2*k)*((10^(4*K+g-2-4*k)-1)/99))
      ≡11*c0 [MOD M]:=by
    have hv:((∑k∈A (2*r),
        d k*(10^(2*k)*((10^(4*K+g-2-4*k)-1)/99))
        :ℕ):ZMod an)=((c0:ℕ):ZMod an):=by
      rw[à]
      rw[←eb]
      refine W rfl fun k hk=> ?_
      rw[b]at hk
      rw[E,hw,hu];dsimp only
      rw[if_pos (by omega:k<K)]
    have hC:(∑k∈A (2*r),
        d k*(10^(2*k)*((10^(4*K+g-2-4*k)-1)/99)))
        ≡c0 [MOD an]:=by
      have e5:((∑k∈A (2*r),
         d k*(10^(2*k)*((10^(4*K+g-2-4*k)-1)/99))
         :ℕ):ZMod an).val
         =((c0:ℕ):ZMod an).val:=congrArg Ě hv
      rw[n,n]at e5
      rw[z,e5]
    have hmul:=Nat.ModEq.mul_left' 11 hC
    rwa[←g2]at hmul
  have ej:((11*∑k∈A (2*r),
      d k*(10^(2*k)*((10^(4*K+g-2-4*k)-1)/99))
      :ℕ):ZMod M)=((11*c0:ℕ):ZMod M):=
    (P _ _ _).mpr g4
  rw[ej,hB,Ï,æ]
theorem eo {K g:ℕ} (ds:M.Coprime 10)
  (e3:¬(11:ℕ)∣M)
  (hg:4<=g) (g7:g%4=0)
  (hK:M<=1+9*(K/2)) (t:ZMod M):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\(∑k∈A K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))
        =t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set a:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/9)else 1 with ha
 set w:ℕ->ZMod M:=fun i=>(a i:ZMod M)with hw
 have ej:∀i,2*i+1<K
    ->C (L-2-4*(2*i)) (L-2-4*(2*i+1))=2:=by
  intro i hi
  obtain⟨c,hc⟩:∃c,g=4*c:=⟨g/4,by omega⟩
  have an:L-2-4*(2*i)=(L-2-4*(2*i+1))+4:=by omega
  rw[an,ý]
  have d0:(L-2-4*(2*i+1))%4=2:=by rw[hL];omega
  rw[Nat.gcd_rec,d0]
  decide
 have g1:∀i,w i=(a i:ZMod M):=fun i=>rfl
 have c2:M.Coprime 11:=
  (((by norm_num:ć 11).coprime_iff_not_dvd).mpr e3).symm
 have e5:∀i,C (C (a (2*i)) (a (2*i+1))) M=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[ha];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    have eb:1<=L-2-4*(2*i):=by rw[hL];omega
    have an:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have hg:C (10^(2*(2*i))
        *((10^(L-2-4*(2*i))-1)/9))
        (10^(2*(2*i+1))
         *((10^(L-2-4*(2*i+1))-1)/9))
        =10^(4*i)*((10^C (L-2-4*(2*i))
          (L-2-4*(2*i+1))-1)/9):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,ö,ó]
      have e4:y ((10^(L-2-4*(2*i))-1)/9)
         (10^2):=
        (bD eb).pow_right 2
      rw[show C ((10^(L-2-4*(2*i))-1)/9)
         (10^2*((10^(L-2-4*(2*i+1))-1)/9))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/9))
          ((10^(L-2-4*(2*i))-1)/9) from v _ _]
      rw[Nat.Coprime.gcd_mul_left_cancel
        ((10^(L-2-4*(2*i+1))-1)/9) e4.symm]
      rw[v,bQ]
    rw[hg,Nat.Coprime.gcd_mul_left_cancel _ (ds.pow_right (4*i)).symm]
    rw[ej i hi,show((10^2-1)/9:ℕ)=11 from by norm_num,
      v]
    exact Nat.coprime_iff_gcd_eq_one.mp c2
  · rw[ha];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have en:(0:ZMod M)∈({0}:D (ZMod M)):=Ä 0
 have cb:({0}:D (ZMod M)).card=1:=þ 0
 have c0:({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) 9=Ò:=
  bO (m:=M) g1 e5 en (r:=r) (by rw[cb];omega)
 have ht:t∈({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) 9:=by
  rw[c0];exact û t
 rw[X]at ht
 obtain⟨s,hs,c',hc',hsum⟩:=ht
 rw[q]at hs
 obtain⟨d,hd,g2⟩:=bP hc'
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact Ú 9
 ·have e6:∑k∈A K,
        ((if k<2*r then d k else 0:ℕ):ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have g5:A (2*r)⊆A K:=by
      intro x hx;rw[b]at hx⊢;omega
    rw[←č g5 (fun k hk g4=>by
      rw[if_neg (mt Finset.mem_range.mpr g4),õ,zero_mul])]
    refine W rfl fun k hk=> ?_
    rw[if_pos (Finset.mem_range.mp hk)]
  rw[e6]
  have g6:∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)*w k:=by
    refine W rfl fun k hk=> ?_
    rw[b]at hk
    rw[hw,ha];dsimp only
    rw[if_pos (by omega:k<K)]
  rw[g6]
  rw[←g2,←hsum,hs,zero_add]
end o
namespace o
open Finset List Nat BigOperators Pointwise
theorem dW {m v K g:ℕ} [NeZero m]
  (hu:m.Coprime 3) (h9:m.Coprime 10)
  (hg:4<=g) (g4:g%4=0)
  (hK:m*3^(v-4)<=1+9*(K/2)) (t:ZMod m)
  (ht:∀h:11∣m,(F h (ZMod 11)) t=0)
  (s₀:ℕ):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\∃T:ZMod (m*3^v),
        (∑k∈A K,(e k:ZMod (m*3^v))
          *aB (m*3^v) (4*K+g) k)=T
      /\((F (d m (3^v)) (ZMod m)) T
         =81*t)
      /\((F (w (3^v) m) (ZMod (3^v))) T
         =81*(s₀:ZMod (3^v))):=by
 set M:=m*3^(v-4)with hM
 have hz:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g2:M.Coprime 10:=Nat.coprime_mul_iff_left.mpr
  ⟨h9,Nat.Coprime.pow_left _ (by norm_num)⟩
 have h8:m.Coprime (3^(v-4)):=hu.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with hl
 set s:ℕ:=(iv*(s₀%3^(v-4)+3^(v-4)
    -t.val%3^(v-4)))%3^(v-4)with hs
 set an:ℕ:=t.val+m*s with e4
 have h7:IsUnit (↑m:ZMod (3^(v-4))):=
  (x m (3^(v-4))).mpr h8
 have g1:(↑an:ZMod m)=t:=by
  rw[e4,a,E]
  have h0:(m:ZMod m)=0:=ß m
  rw[h0,zero_mul,add_zero,Ï,æ]
 have en:an≡s₀ [MOD 3^(v-4)]:=by
  have h6:(↑an:ZMod (3^(v-4)))=↑(s₀%3^(v-4)):=by
    rw[e4,a,E]
    have g7:(↑s:ZMod (3^(v-4)))
        =↑(iv*(s₀%3^(v-4)+3^(v-4)
         -t.val%3^(v-4))):=by
      rw[hs,P]
      exact Ă _ _
    rw[g7,E]
    have g5:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[hl,Ï,æ]
    rw[g5]
    have hn:t.val%3^(v-4)<= s₀%3^(v-4)+3^(v-4):=by
      have h:=l (t.val) h3
      have h':=l s₀ h3
      omega
    have hh:(↑(s₀%3^(v-4)+3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=↑(s₀%3^(v-4))
         -↑(t.val%3^(v-4)):=by
      rw[ÿ hn,a]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        ß _
      rw[hN,add_zero]
    rw[hh]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[P]
      exact Ă _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      Î _ h7
    rw[←mul_assoc,h1,one_mul,add_sub_cancel]
  have c0:(↑an:ZMod (3^(v-4))).val
      =(↑(s₀%3^(v-4)):ZMod (3^(v-4))).val:=
    congrArg Ě h6
  rw[n,n]at c0
  rw[z,c0,Ň]
 have g6:11∣M↔11∣m:=by
  rw[hM]
  have hc:y 11 (3^(v-4)):=
    Nat.Coprime.pow_right _ (by decide:y 11 3)
  exact⟨fun h=>hc.dvd_of_dvd_mul_right h,
    fun h=>dvd_mul_of_dvd_left h _⟩
 by_cases cb:11∣M
 ·
  have h4:(F cb (ZMod 11)) (↑an:ZMod M)=0:=by
    have e5:11∣m:=g6.mp cb
    have h5:(F cb (ZMod 11)) (↑an:ZMod M)
        =((an:ℕ):ZMod 11):=by
      rw[map_natCast]
    rw[h5]
    rw[e4,a,E]
    have ho:((m:ℕ):ZMod 11)=0:=
      (R (ZMod 11) 11 _).mpr e5
    rw[ho,zero_mul,add_zero]
    have hv:((t.val:ℕ):ZMod 11)
        =(F e5 (ZMod 11)) t:=by
      have h2:t=((t.val:ℕ):ZMod m):=
        ((Ï t).trans (æ _ _)).symm
      conv_rhs=>rw[h2]
      rw[map_natCast]
    rw[hv]
    exact ht e5
  obtain⟨e,he,hsum⟩:=ec g2 cb hg g4
    (by omega:M<=1+9*(K/2)) (↑an:ZMod M) h4
  ·
    refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
    · rw[bk]
      set S:=∑k∈A K,
         e k*(10^(2*k)
           *((10^(4*K+g-2-4*k)-1)/9))with hS
      have ej:(↑S:ZMod M)=(↑an:ZMod M):=by
        rw[hS,à,←hsum]
        apply W rfl
        intro k _
        rw[E]
      have e3:S≡an [MOD M]:=by
        have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
         congrArg Ě ej
        rw[n,n]at c0
        rw[z,c0]
      have d0:81*S≡81*an [MOD 81*M]:=
        Nat.ModEq.mul_left' 81 e3
      have c2:m*3^v∣81*M:=by
        rw[hM,show(81:ℕ)=3^4 from by norm_num]
        have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
         ring
        rw[hA,←pow_add]
        exact í m (pow_dvd_pow 3 (by omega))
      have ds:81*S≡81*an [MOD m*3^v]:=by
        rw[z]at d0⊢
        rw[←Ó _ c2,d0,
         Ó _ c2]
      have hcast:((81*S:ℕ):ZMod (m*3^v))
         =((81*an:ℕ):ZMod (m*3^v)):=
        (P _ _ _).mpr ds
      rw[←hcast,E,u,à,
        Æ,Æ]
      apply W rfl
      intro k _
      push_cast
      ring
    · have hc:=map_natCast (F (d m (3^v))
         (ZMod m)) (81*an)
      rw[hc,E,u,g1]
    · have hc:=map_natCast (F (w (3^v) m)
         (ZMod (3^v))) (81*an)
      rw[hc]
      have e6:3^v∣81*3^(v-4):=by
        refine⟨3^(4-v), ?_⟩
        rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
        congr 1
        omega
      have eb:81*an≡81*s₀ [MOD 3^v]:=
        Nat.ModEq.of_dvd e6 (Nat.ModEq.mul_left' 81 en)
      have hcast:((81*an:ℕ):ZMod (3^v))
         =((81*s₀:ℕ):ZMod (3^v)):=
        (P _ _ _).mpr eb
      rw[hcast]
      push_cast
      ring
 ·
  obtain⟨e,he,hsum⟩:=eo g2 cb hg g4 hK
    (↑an:ZMod M)
  refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
  · rw[bk]
    set S:=∑k∈A K,
        e k*(10^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9))with hS
    have ej:(↑S:ZMod M)=(↑an:ZMod M):=by
      rw[hS,à,←hsum]
      apply W rfl
      intro k _
      rw[E]
    have e3:S≡an [MOD M]:=by
      have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
        congrArg Ě ej
      rw[n,n]at c0
      rw[z,c0]
    have d0:81*S≡81*an [MOD 81*M]:=
      Nat.ModEq.mul_left' 81 e3
    have c2:m*3^v∣81*M:=by
      rw[hM,show(81:ℕ)=3^4 from by norm_num]
      have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
        ring
      rw[hA,←pow_add]
      exact í m (pow_dvd_pow 3 (by omega))
    have ds:81*S≡81*an [MOD m*3^v]:=by
      rw[z]at d0⊢
      rw[←Ó _ c2,d0,
        Ó _ c2]
    have hcast:((81*S:ℕ):ZMod (m*3^v))
        =((81*an:ℕ):ZMod (m*3^v)):=
      (P _ _ _).mpr ds
    rw[←hcast,E,u,à,
      Æ,Æ]
    apply W rfl
    intro k _
    push_cast
    ring
  · have hc:=map_natCast (F (d m (3^v))
        (ZMod m)) (81*an)
    rw[hc,E,u,g1]
  · have hc:=map_natCast (F (w (3^v) m)
        (ZMod (3^v))) (81*an)
    rw[hc]
    have e6:3^v∣81*3^(v-4):=by
      refine⟨3^(4-v), ?_⟩
      rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
      congr 1
      omega
    have eb:81*an≡81*s₀ [MOD 3^v]:=
      Nat.ModEq.of_dvd e6 (Nat.ModEq.mul_left' 81 en)
    have hcast:((81*an:ℕ):ZMod (3^v))
        =((81*s₀:ℕ):ZMod (3^v)):=
      (P _ _ _).mpr eb
    rw[hcast]
    push_cast
    ring
theorem cY {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10)
  (de:List ℕ) (hle:de.length=le)
  (eb:H (10:ZMod 11) de=0)
  (e4:H (10:ZMod 11) de.reverse=0)
  (C:List ℕ) (hC:C.length=g)
  (g2:H (10:ZMod 11) C=0)
  (hg:4<=g) (h5:g%4=0)
  (e6:m*3^(v-4)<=1+9*(K/2))
  (s₀:ℕ)
  (h6:(H (10:ZMod (3^v)) de
      +H (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+g)))
    +(10:ZMod (3^v))^le
      *(H (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(9*∑k∈A K,I (3^v) (4*K+g) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0):
  ∃e':ℕ->ℕ,(∀k,e' k<=9)
    /\m*3^v∣H 10
        (de++(((N (2*K)).map (U e')++C)
         ++((N (2*K)).map (U e')).reverse)
         ++de.reverse):=by
 classical
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have e3:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have g1:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[x]
  exact Nat.coprime_mul_iff_left.mpr ⟨cb.symm.pow_left le,e3.symm⟩
 set E:ZMod m:=H (10:ZMod m) de
    +H (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=H (10:ZMod m) C*(10:ZMod m)^(2*K)
    +9*∑k∈A K,I m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 have e5:∀h:11∣m,(F h (ZMod 11)) t=0:=by
  intro h
  rw[ht,map_mul,map_neg]
  have ds:(F h (ZMod 11))
      (E+(10:ZMod m)^le*X)=0:=by
    rw[map_add,hE,hX,map_add,a4,map_mul,
      a4,map_pow,a6,map_mul,map_pow,
      a6,map_add,map_mul,a4,map_pow,
      a6,map_mul,aQ,map_sum]
    have g4:∀k∈A K,
        (F h (ZMod 11)) (I m (4*K+g) (2*k+1))
         =I 11 (4*K+g) (2*k+1):=
      fun k _=>aE h (4*K+g) (2*k+1)
    rw[W rfl g4]
    have ej:∑k∈A K,I 11 (4*K+g) (2*k+1)
        =0:=by
      apply Finset.sum_eq_zero
      intro k hk
      apply iq
      · exact⟨2*K+g/2,by
         obtain⟨c,hc⟩:∃c,g=4*c:=⟨g/4,by omega⟩
         omega⟩
      · rw[b]at hk;omega
    rw[eb,e4,g2,ej]
    simp
  rw[ds]
  simp
 obtain⟨e',d0,T,c2,h0,g7⟩:=
  dW c0 cb hg h5 e6 t e5 s₀
 refine⟨e',d0, ?_⟩
 have an:(H (10:ZMod q)
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))
    =(H (10:ZMod q) de
        +H (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(H (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈A K,
            ((9:ZMod q)*I q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(I q (4*K+g) (2*k)
               -I q (4*K+g) (2*k+1)))):=
  c9 de hle e' d0 C hC
 simp only[aB]at c2
 have en:∑k∈A K,
    ((9:ZMod q)*I q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(I q (4*K+g) (2*k)-I q (4*K+g) (2*k+1)))
    =9*(∑k∈A K,I q (4*K+g) (2*k+1))+T:=by
  rw[ä,c2,←Æ]
 rw[en]at an
 have g6:(H (10:ZMod m)
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (d m (3^v))
    (ZMod m)) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have h9:(F (d m (3^v)) (ZMod m))
      (9*∑k∈A K,I q (4*K+g) (2*k+1))
      =9*∑k∈A K,I m (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,aQ]
    congr 1
    apply W rfl
    intro k _
    exact aE _ _ _
  rw[h9,h0]at hcast
  rw[hcast]
  have h8:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[Î _ g1,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(H (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(9*∑k∈A K,I m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[h8]
  ring
 have g5:(H (10:ZMod (3^v))
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (w (3^v) m)
    (ZMod (3^v))) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have h7:(F (w (3^v) m) (ZMod (3^v)))
      (9*∑k∈A K,I q (4*K+g) (2*k+1))
      =9*∑k∈A K,
         I (3^v) (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,aQ]
    congr 1
    apply W rfl
    intro k _
    exact aE _ _ _
  rw[h7,g7]at hcast
  rw[hcast]
  linear_combination h6
 have h4:m∣H 10
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[ai]
  exact g6
 have h3:3^v∣H 10
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[ai]
  exact g5
 exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (c0.pow_right v) h4 h3
theorem jk {v le K g:ℕ} (g5:2<=v) (g6:v<=4) (g1:1<=K)
  (de:List ℕ)
  (cb:3^v∣H 10 de)
  (c0:3^v∣H 10 de.reverse)
  (C:List ℕ) (e3:3^v∣H 10 C)
  (g2:3^(v-2)∣K):
  ∃s₀:ℕ,
    (H (10:ZMod (3^v)) de
        +H (10:ZMod (3^v)) de.reverse
          *(10:ZMod (3^v))^(le+(4*K+g)))
      +(10:ZMod (3^v))^le
        *(H (10:ZMod (3^v)) C
          *(10:ZMod (3^v))^(2*K)
         +(9*∑k∈A K,I (3^v) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^v))))=0:=by
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 refine⟨0, ?_⟩
 have e4:H (10:ZMod (3^v)) de=0:=by
  rw[←ai]
  exact(R (ZMod (3^v)) (3^v) _).mpr cb
 have c2:H (10:ZMod (3^v)) de.reverse=0:=by
  rw[←ai]
  exact(R (ZMod (3^v)) (3^v) _).mpr c0
 have en:H (10:ZMod (3^v)) C=0:=by
  rw[←ai]
  exact(R (ZMod (3^v)) (3^v) _).mpr e3
 have ej:(9:ZMod (3^v))
    *∑k∈A K,I (3^v) (4*K+g) (2*k+1)=0:=by
  rcases Å v 3 with hv | hv
  · have h9:((9:ℕ):ZMod (3^v))=0:=by
      have hd:3^v∣3^2:=pow_dvd_pow 3 (by omega)
      norm_num at hd
      exact(R (ZMod (3^v)) (3^v) _).mpr hd
    rw[show(9:ZMod (3^v))=((9:ℕ):ZMod (3^v)) from by norm_cast]
    rw[h9,zero_mul]
  · have g4:=d8 (m:=3^v) (K:=K) (g:=g) g1
    rw[g4]
    have e5:∑k∈A K,(10:ZMod (3^v))^(2*k)
        =((∑k∈A K,(100:ℕ)^k:ℕ):ZMod (3^v)):=by
      rw[à]
      apply W rfl
      intro k _
      rw[pow_mul]
      have h2:(10:ZMod (3^v))^2=((100:ℕ):ZMod (3^v)):=by
        norm_cast
      rw[h2]
      exact(Ī ..).symm
    rw[e5]
    rw[show(10+(10:ZMod (3^v))^(2*K+g))
        =((10+10^(2*K+g):ℕ):ZMod (3^v)) from by
         push_cast;ring]
    rw[←E]
    rw[show(9:ZMod (3^v))=((9:ℕ):ZMod (3^v)) from by norm_cast]
    rw[←E]
    rw[R (ZMod (3^v)) (3^v) _]
    have e6:(10+10^(2*K+g))*(∑k∈A K,100^k)
        ≡2*K [MOD 9]:=by
      have h1:((10+10^(2*K+g)):ℕ)≡2 [MOD 9]:=by
        have an:(10:ℕ)≡1 [MOD 9]:=by decide
        have hp:=Nat.ModEq.pow (2*K+g) an
        simpa using an.add hp
      exact Nat.ModEq.mul h1 (cP K)
    have ds:3^(v-2)∣(10+10^(2*K+g))
        *∑k∈A K,100^k:=by
      have eb:(10+10^(2*K+g))*(∑k∈A K,100^k)
         ≡2*K [MOD 3^(v-2)]:=
        Nat.ModEq.of_dvd (show 3^(v-2)∣9 from by
         have h:3^(v-2)∣3^2:=pow_dvd_pow 3 (by omega)
         norm_num at h⊢;exact h) e6
      have d0:2*K≡0 [MOD 3^(v-2)]:=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right g2 2)
      exact Nat.modEq_zero_iff_dvd.mp (eb.trans d0)
    rw[show(3:ℕ)^v=9*3^(v-2) from by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]]
    exact í 9 ds
 rw[e4,c2,en,ej]
 simp
theorem dq {le K g:ℕ}
  (de:List ℕ)
  (cb:3∣H 10 de)
  (c0:3∣H 10 de.reverse)
  (C:List ℕ) (e3:3∣H 10 C):
  ∃s₀:ℕ,
    (H (10:ZMod (3^1)) de
        +H (10:ZMod (3^1)) de.reverse
          *(10:ZMod (3^1))^(le+(4*K+g)))
      +(10:ZMod (3^1))^le
        *(H (10:ZMod (3^1)) C
          *(10:ZMod (3^1))^(2*K)
         +(9*∑k∈A K,I (3^1) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^1))))=0:=by
 refine⟨0, ?_⟩
 have c2:H (10:ZMod 3) de=0:=by
  rw[←ai]
  exact(R (ZMod 3) 3 _).mpr cb
 have an:H (10:ZMod 3) de.reverse=0:=by
  rw[←ai]
  exact(R (ZMod 3) 3 _).mpr c0
 have ds:H (10:ZMod 3) C=0:=by
  rw[←ai]
  exact(R (ZMod 3) 3 _).mpr e3
 have h9:(9:ZMod 3)=0:=by decide
 have d0:(81:ZMod 3)=0:=by decide
 rw[pow_one]
 simp only[õ]
 rw[c2,an,ds,h9,d0]
 simp
theorem hZ {v le K g:ℕ} (hv:5<=v) (g7:1<=K)
  (de:List ℕ)
  (ds:81∣H 10 de)
  (d0:81∣H 10 de.reverse)
  (C:List ℕ)
  (e6:81∣H 10 C)
  (h0:9∣K):
  ∃s₀:ℕ,
    (H (10:ZMod (3^v)) de
        +H (10:ZMod (3^v)) de.reverse
          *(10:ZMod (3^v))^(le+(4*K+g)))
      +(10:ZMod (3^v))^le
        *(H (10:ZMod (3^v)) C
          *(10:ZMod (3^v))^(2*K)
         +(9*∑k∈A K,I (3^v) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^v))))=0:=by
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 obtain⟨eb,h6⟩:=ds
 obtain⟨g4,en⟩:=d0
 obtain⟨cb,h4⟩:=e6
 have h3:9∣(10+10^(2*K+g))
    *∑k∈A K,(100:ℕ)^k:=by
  have h1:((10+10^(2*K+g)):ℕ)≡2 [MOD 9]:=by
    have c2:(10:ℕ)≡1 [MOD 9]:=by decide
    have hp:=Nat.ModEq.pow (2*K+g) c2
    have:=c2.add hp
    simpa using this
  have g2:=Nat.ModEq.mul h1 (cP K)
  have g5:2*K≡0 [MOD 9]:=Nat.modEq_zero_iff_dvd.mpr (by
    rw[mul_comm]
    exact dvd_mul_of_dvd_left h0 2)
  exact Nat.modEq_zero_iff_dvd.mp (g2.trans g5)
 obtain⟨wb,h9⟩:=h3
 set an:ℕ:=(eb+g4*10^(le+(4*K+g)))
    +10^le*(cb*10^(2*K)+wb)with hrest
 have e4:IsUnit (((10^le:ℕ):ZMod (3^(v-4)))):=by
  rw[x]
  exact((by decide:y 10 3).pow_right (v-4)).pow_left le
 set c0:ZMod (3^(v-4)):=
  -↑an*((10^le:ℕ):ZMod (3^(v-4)))⁻¹ with hs₀z
 set s₀:ℕ:=c0.val with e3
 have e5:((an+10^le*s₀:ℕ):ZMod (3^(v-4)))=0:=by
  rw[a,E,e3,Ï,æ]
  have hmul:((10^le:ℕ):ZMod (3^(v-4)))*c0=-↑an:=by
    have hinv:((10^le:ℕ):ZMod (3^(v-4)))
        *((10^le:ℕ):ZMod (3^(v-4)))⁻¹=1:=
      Î _ e4
    calc((10^le:ℕ):ZMod (3^(v-4)))*c0
        =-↑an*(((10^le:ℕ):ZMod (3^(v-4)))
          *((10^le:ℕ):ZMod (3^(v-4)))⁻¹):=by
         rw[hs₀z];ring
      _=-↑an*1:=by rw[hinv]
      _=-↑an:=by ring
  rw[hmul,add_neg_cancel]
 have h5:3^(v-4)∣an+10^le*s₀:=
  (R (ZMod (3^(v-4))) (3^(v-4)) _).mp e5
 obtain⟨w',h8⟩:=h5
 have ej:(H (10:ZMod (3^v)) de
    +H (10:ZMod (3^v)) de.reverse
        *(10:ZMod (3^v))^(le+(4*K+g)))
  +(10:ZMod (3^v))^le
    *(H (10:ZMod (3^v)) C
        *(10:ZMod (3^v))^(2*K)
      +(9*∑k∈A K,I (3^v) (4*K+g) (2*k+1)
        +81*(s₀:ZMod (3^v))))
    =((81*(an+10^le*s₀):ℕ):ZMod (3^v)):=by
  simp only[←ai]
  rw[h6,en,h4]
  have h7:=d8 (m:=3^v) (K:=K) (g:=g) g7
  rw[h7]
  have g1:∑k∈A K,(10:ZMod (3^v))^(2*k)
      =((∑k∈A K,(100:ℕ)^k:ℕ):ZMod (3^v)):=by
    rw[à]
    apply W rfl
    intro k _
    rw[pow_mul]
    have h2:(10:ZMod (3^v))^2=((100:ℕ):ZMod (3^v)):=by
      norm_cast
    rw[h2]
    exact(Ī ..).symm
  rw[g1]
  rw[show(10+(10:ZMod (3^v))^(2*K+g))
      =((10+10^(2*K+g):ℕ):ZMod (3^v)) from by
        push_cast;ring]
  rw[←E,h9,hrest]
  push_cast
  ring
 refine⟨s₀, ?_⟩
 rw[ej]
 have g6:(81:ℕ)*(an+10^le*s₀)=3^v*w':=by
  rw[h8]
  rw[show(81:ℕ)=3^4 from by norm_num,←mul_assoc,←pow_add,
    show 4+(v-4)=v from by omega]
 rw[g6]
 exact(R (ZMod (3^v)) (3^v) _).mpr (dvd_mul_right _ _)
theorem cN {a m:ℕ} (ha:1<=a) (iz:1<= m)
  (c2:m.Coprime 30)
  (hB:72*a+72*((m-1)/9+1)+99<=8*(2^a)*m)
  (de:List ℕ) (le:ℕ) (hle:de.length=le)
  (ho:∀x∈de,x<10) (cb:de≠[])
  (hS:∀h:de≠[],de.head h≠0)
  (ht:2^a*5^0∣H 10 de)
  (jD:le<=4*a+5) (jC:a<=le)
  (hr:H (10:ZMod 11) de=0)
  (h3:H (10:ZMod 11) de.reverse=0)
  (hU:4∣2^a*m-2*le):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*m
    /\2^a*m∣P*10^z
    /\2^a*m∣(G 10 P).sum:=by
 classical
 set n:=2^a*m with hn
 have:NeZero m:=⟨by omega⟩
 have jr:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have hT:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 set K:=2*((m-1)/9+1)with hK
 have e5:2^a=2*2^(a-1):=by
  rw[←î,Ì,
    Ã (by omega:1<=a)]
 have h4:Even n:=by
  refine⟨2^(a-1)*m, ?_⟩
  rw[hn,e5]
  ring
 have d0:0<n:=by rw[hn];positivity
 have jG:72*a+72*((m-1)/9+1)+99<=8*n:=by
  rw[hn,←ö]
  exact hB
 have jz:36*K=72*((m-1)/9+1):=by rw[hK];ring
 have jB:18*le+36*K<=8*n-9:=by omega
 set base:=2*de.sum+18*K with hl
 set g:=n-(2*le+4*K)with hg
 have jA:n<=9*g+1:=by omega
 have g1:g%4=0:=by
  obtain⟨c,hc⟩:=ň hU (d 4 K)
  rw[hg,hn,←Nat.sub_sub,hc]
  omega
 have jH:2<=n:=by
  rw[hn,e5,mul_assoc]
  have h:1<=2^(a-1)*m:=
    k (S _ _ (by norm_num)) iz
  omega
 have hz:4<=g:=by omega
 have ds:Even g:=by
  obtain⟨c,hc⟩:=M g1
  exact⟨2*c,by omega⟩
 set g2:=(base+n-1)/n with e4
 set an:=n*g2 with c0
 have jx:base<=an:=by
  have ej:=p (base+n-1) n
  have e3:(base+n-1)%n<n:=l _ d0
  rw[c0,e4]
  omega
 have jy:an-base<=n-1:=by
  have ej:=p (base+n-1) n
  have e3:(base+n-1)%n<n:=l _ d0
  rw[c0,e4]
  omega
 set v:=an-base with hv
 have jE:v<=9*g:=by omega
 have jw:Even v:=by
  have g6:Even an:=by
    obtain⟨w,hw⟩:=h4
    refine⟨w*g2, ?_⟩
    rw[c0,hw]
    ring
  have iv:Even base:=by
    refine⟨de.sum+9*K, ?_⟩
    rw[hl]
    omega
  obtain⟨x,hx⟩:=g6
  obtain⟨y,hy⟩:=iv
  refine⟨x-y, ?_⟩
  rw[hv]
  omega
 set R:=v/2 with hR
 have jF:2*R=v:=by
  obtain⟨w,hw⟩:=jw
  omega
 obtain⟨F,h6,eb,h7⟩:=
  aY (g/2) R (by
    obtain⟨w,hw⟩:=ds
    omega)
 set C:=F++F.reverse with hC
 have h5:C.Palindrome:=by
  rw[hC]
  exact List.Palindrome.append_reverse F
 have hE:∀x∈C,x<10:=by
  intro x hx
  rw[hC]at hx
  rcases List.mem_append.mp hx with hx | hx
  · have:=eb x hx
    omega
  · have:=eb x (List.mem_reverse.mp hx)
    omega
 have e6:C.length=g:=by
  rw[hC,f,h6,r]
  obtain⟨w,hw⟩:=ds
  omega
 have hM:C.sum=v:=by
  rw[hC,Á,Ñ,h7]
  omega
 have hF:H (10:ZMod 11) C=0:=by
  rw[hC]
  exact bC F
 have h8:m*3^(0-4)<=1+9*(K/2):=by
  have hX:K/2=(m-1)/9+1:=by
    rw[hK]
    exact á _ (by norm_num:(0:ℕ)<2)
  have ej:=p (m-1) 9
  have e3:(m-1)%9<9:=l _ (by norm_num)
  have hV:0-4=0:=rfl
  rw[hV,pow_zero,mul_one,hX]
  omega
 obtain⟨s₀,jv⟩:=bo (le:=le) (K:=K) (g:=g) de C
 obtain⟨e',en,hu⟩:=
  cY (v:=0) (le:=le) (K:=K) (g:=g)
    jr hT de hle hr h3 C e6 hF hz g1 h8 s₀ jv
 set MID:=(N (2*K)).map (U e')++C
    ++((N (2*K)).map (U e')).reverse with hMID
 have g5:MID.Palindrome:=b7 e' C h5
 have g7:∀x∈MID,x<10:=b6 e' en C hE
 have g4:MID.length=4*K+g:=by
  rw[hMID,f,f,
    r,Ë,É,e6]
  ring
 have h0:MID.sum=18*K+C.sum:=b8 e' en C
 obtain⟨ih,hh,h9,hN⟩:=aH de MID
  cb ho (hS cb) g5 g7 rfl rfl
 have hA:2^a*5^0∣H 10
    (de++MID++de.reverse):=
  bn (le:=le) hle ht (by omega)
 set P:=H 10 (de++MID++de.reverse)with hP
 have jt:3^0*m∣P:=by simpa using hu
 have ju:n∣P:=by
  have h:=bf (a:=a) (b:=0) (v:=0) (m:=m)
    (z:=0) (a':=a) (b':=0) (P:=P) hA jt
    (by omega) (by omega) c2
  have h':2^a*m∣P:=by simpa using h
  rw[hn]
  exact h'
 have hσ:(G 10 P).sum=an:=by
  rw[hN,h0,hM]
  omega
 refine⟨P,0,ih,fun h=>(Č 0 h).elim,hh,
  ?_, ?_, ?_⟩
 ·rw[h9,g4,hle]
  omega
 ·simpa using ju
 ·rw[hσ,c0]
  rw[hn]
  exact dvd_mul_right _ _
theorem fl {a m:ℕ} (ha:1<=a) (an:m.Coprime 30)
  (c0:11∣m\/101∣m)
  (ds:¬((a=1/\m=11)\/(a=2/\m=11))):
  72*a+72*((m-1)/9+1)+99<=8*(2^a)*m:=by
 have d0:1<= m:=by
  rcases K m with h0 | h0
  · rw[h0]at an
    exact absurd an (by decide)
  · exact h0
 have eb:11<= m:=by
  rcases c0 with h | h
  · exact é d0 h
  · exact le_trans (by norm_num) (é d0 h)
 have hb:=b9 m
 rcases Å a 3 with cb | cb
 ·have e5:a=1\/a=2:=by omega
  rcases e5 with rfl | rfl
  · have ej:30<= m:=by
      by_contra c2
      have e6:m<30:=Nat.not_le.mp c2
      interval_cases m<;>
        first
         | exact absurd an (by decide)
         | exact absurd c0 (by decide)
         | exact absurd (V ⟨rfl,rfl⟩) ds
    rw[pow_one]
    omega
  · have ej:13<= m:=by
      by_contra c2
      have e6:m<13:=Nat.not_le.mp c2
      interval_cases m<;>
        first
         | exact absurd an (by decide)
         | exact absurd c0 (by decide)
         | exact absurd (B ⟨rfl,rfl⟩) ds
    rw[show(2:ℕ)^2=4 from by norm_num]
    omega
 ·have h9:72*a+251<=616*2^(a-3):=by
    induction a,cb using j with
    | base=>norm_num
    | succ n hn ih=>
        rw[show n+1-3=n-3+1 by omega,pow_succ]
        omega
  have hp:1<=2^a:=S _ _ (by norm_num)
  have e4:(2:ℕ)^a=8*2^(a-3):=by
    conv_lhs=>rw[show a=a-3+3 by omega]
    rw[pow_add]
    ring
  have g1:88*(2^a-1)<=8*(2^a-1)*m:=by
    calc 88*(2^a-1)=8*(2^a-1)*11:=by ring
      _<=8*(2^a-1)*m:=À _ eb
  have en:72*a+163<=88*(2^a-1):=by
    rw[e4]
    omega
  have hlast:8*(2^a-1)*m+8*m=8*2^a*m:=by
    have e3:2^a=2^a-1+1:=by omega
    calc 8*(2^a-1)*m+8*m
        =8*m*((2^a-1)+1):=by ring
      _=8*m*2^a:=by rw[←e3]
      _=8*2^a*m:=by ring
  calc 72*a+72*((m-1)/9+1)+99
      <=72*a+(8*(m-1)+72)+99:=by omega
    _=72*a+163+8*m:=by omega
    _<=88*(2^a-1)+8*m:=by omega
    _<=8*(2^a-1)*m+8*m:=by omega
    _=8*2^a*m:=hlast
theorem fy {a m:ℕ} (ha:1<=a) (an:m.Coprime 30)
  (en:11∣m\/101∣m):aj (2^a*m):=by
 have d0:1<= m:=by
  rcases K m with h0 | h0
  · rw[h0]at an
    exact absurd an (by decide)
  · exact h0
 have hr:11<= m:=by
  rcases en with h | h
  · exact é d0 h
  · exact le_trans (by norm_num) (é d0 h)
 by_cases g6:(a=1/\m=11)\/(a=2/\m=11)
 ·rcases g6 with⟨rfl,rfl⟩ |⟨rfl,rfl⟩
  · exact b3 rfl
  · exact b3 rfl
 obtain⟨D,e5,eb,cb,g2,ej,_hD3v,_hDσ,h3,hl⟩:=
  aJ (a':=a) (b':=0) (q:=2) (s₁:=a) (t:=0)
    (by norm_num) (by norm_num) (B rfl)
    (le_of_eq (ċ (Ú a)))
 set c0:=D.length with e4
 have ht:a7 a 0 2=0:=by
  have h:=h3
  norm_num at h
  omega
 have hn:c0
    =2*((G 10 (9*2^a)).length+a):=by
  have h:=hl
  rw[ht]at h
  norm_num at h⊢
  omega
 have hE:(G 10 (9*2^a)).length<=a+2:=by
  have h6:(9*2^a:ℕ)≠0:=by positivity
  have hB:=Ø 10 (9*2^a)
    (by norm_num) h6
  have g5:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=
      Ö (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=À 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by
         rw[pow_add]
         ring
  have hpow:10^((G 10 (9*2^a)).length)
      <10^(a+2):=lt_of_le_of_lt hB g5
  have:=(ê (by norm_num:1<10)).mp hpow
  omega
 have h5:c0<=4*a+4:=by omega
 have g1:=fl ha an en g6
 have e3:Even c0:=by
  rw[hn]
  exact⟨(G 10 (9*2^a)).length+a,by ring⟩
 have c2:H (10:ZMod 11) D=0:=
  bb e5 (by rw[←e4];exact e3)
 have g7:H (10:ZMod 11) D.reverse=0:=by
  rw[e5.reverse_eq]
  exact c2
 by_cases g4:a=1
 ·
  have h9:2^a*5^0∣H 10 (D++[0]):=by
    rw[ofDigits_append_zero]
    exact ej
  have h7:∀x∈D++[0],x<10:=by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact eb x hx
    · rw[Ô]at hx
      omega
  have hh:D++[0]≠[]:=by
    intro h
    exact cb (List.append_eq_nil_iff.mp h).1
  have ho:∀h:D++[0]≠[],(D++[0]).head h≠0:=by
    intro h
    rcases D with _ |⟨d,ds⟩
    · exact absurd rfl cb
    · exact g2 cb
  have h8:H (10:ZMod 11) (D++[0])=0:=by
    rw[ofDigits_append_zero]
    exact c2
  have h4:H (10:ZMod 11) (D++[0]).reverse=0:=by
    rw[Â,Í,
      Ý,bg,e5.reverse_eq]
    simp[c2]
  have e6:4∣2^a*m-2*(c0+1):=by
    have hC:Odd m:=by
      have h2:¬(2:ℕ)∣m:=
        (Nat.prime_two.coprime_iff_not_dvd).mp
         (an.coprime_dvd_right (by norm_num:(2:ℕ)∣30)).symm
      rw[←ú]
      rintro⟨c,hc⟩
      exact h2 ⟨c,by omega⟩
    have hK:c0+1<= m:=by
      rw[g4]at h5
      omega
    obtain⟨c,hc⟩:=e3
    obtain⟨w,hw⟩:=hC
    rw[g4,pow_one]
    refine⟨w-c, ?_⟩
    omega
  exact cB
    (by simpa using cf (a:=a) (v:=0) (m:=m) an)
    (cN ha d0 an g1 (D++[0]) (c0+1)
      (by simp[←e4]) h7 hh ho h9
      (by omega) (by omega) h8 h4 e6)
 ·have hF:2<=a:=by omega
  have e6:4∣2^a*m-2*c0:=by
    have hz:2^a=4*2^(a-2):=by
      conv_lhs=>rw[show a=a-2+2 by omega]
      rw[pow_add]
      ring
    obtain⟨w,hw⟩:=e3
    have hM:w<=2^(a-2)*m:=by
      have hu:w<=2*a+2:=by omega
      have hA:11*2^(a-2)<=2^(a-2)*m:=by
        rw[mul_comm 11]
        exact À _ hr
      have hv:2*a+2<=11*2^(a-2):=by
        have g5:a-2<2^(a-2):=đ
        omega
      exact le_trans hu (le_trans hv hA)
    rw[hz,show 4*2^(a-2)*m
        =4*(2^(a-2)*m) from by ring]
    refine⟨2^(a-2)*m-w, ?_⟩
    omega
  exact cB
    (by simpa using cf (a:=a) (v:=0) (m:=m) an)
    (cN ha d0 an g1 D c0 e4.symm
      eb cb g2 ej (by omega) (by omega) c2 g7 e6)
theorem js:aj 66:=by
 classical
 set F:List ℕ:=[6,9,9,9]++Q 29 0 with hF
 set L:=F++F.reverse with hL
 set P:=H 10 L with hP
 have c2:∀x∈F,x<10:=by
  intro x hx
  rw[hF]at hx
  simp only[ò,Ē,Ô,
    Ļ,ĉ,ne_eq,or_false]at hx
  rcases hx with(h | h | h | h) | h<;>omega
 have e4:∀x∈L,x<10:=by
  intro x hx
  rw[hL]at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact c2 x hx
  · exact c2 x (List.mem_reverse.mp hx)
 have e3:F≠[]:=by rw[hF];simp
 have e5:L≠[]:=by
  rw[hL]
  intro h
  exact e3 (List.append_eq_nil_iff.mp h).1
 have hlast? :L.getLast? =some 6:=by
  rw[hL,List.getLast?_append,List.getLast?_reverse]
  have g1:F.head? =some 6:=by rw[hF];rfl
  rw[g1]
  simp
 have hlast:∀h:L≠[],L.getLast h≠0:=by
  intro h hh
  rw[List.getLast?_eq_getLast_of_ne_nil h]at hlast?
  rw[hh]at hlast?
  exact absurd (Option.some.inj hlast?) (by decide)
 have an:G 10 P=L:=
  ą 10 (by norm_num) _ e4 hlast
 have ej:P≠0:=by
  intro h0
  rw[h0,t]at an
  exact e5 an.symm
 have h2:2∣P:=by
  have d0:L=6
      ::(([9,9,9]++Q 29 0)++F.reverse):=by
    rw[hL,hF]
    simp only[Ð,Ď]
  rw[hP,d0,Þ]
  exact⟨3+5*H 10 _,by ring⟩
 have h3:3∣P:=by
  rw[hP]
  apply bT
  intro d hd
  have en:d=6\/d=9\/d=0:=by
    have c0:d∈F:=by
      have cb:=hd
      rw[hL]at cb
      rcases List.mem_append.mp cb with h | h
      · exact h
      · exact List.mem_reverse.mp h
    rw[hF]at c0
    simp only[ò,Ē,Ô,
      Ļ,ĉ,ne_eq,or_false]at c0
    rcases c0 with(h | h | h | h) | h<;>omega
  rcases en with rfl | rfl | rfl<;>norm_num
 have e6:11∣P:=by
  have h:=bC F
  rw[←hL]at h
  rw[hP]
  rw[←ai]at h
  exact(R (ZMod 11) 11 _).mp h
 have h6:6∣P:=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide:y 2 3) h2 h3
 have eb:66∣P:=by
  have h:=Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide:y 6 11) h6 e6
  simpa using h
 have ds:L.sum=66:=by
  rw[hL,Á,Ñ,hF]
  simp[â]
 refine⟨P,0,ej,(by decide:(0:ℕ)=tz 66), ?_, ?_, ?_, ?_⟩
 ·rw[an,hL]
  exact List.Palindrome.of_reverse_eq (by
    rw[Â,ù])
 ·rw[an,hL,f,r,hF]
  simp
 ·simpa using eb
 ·rw[an,ds]
theorem bx {a v m le K j T:ℕ} (ha:1<=a)
  (hF:1<= m) (c0:m.Coprime 30)
  (hT:2*T=2^a*3^v*m-(4*K+2*j+2*le))
  (hbound:4*K+2*j+2*le+4<=2^a*3^v*m)
  (hE:1<=j)
  (en:m*3^(v-4)<=1+9*(K/2))
  (de:List ℕ) (hle:de.length=le)
  (g4:∀x∈de,x<10) (c2:de≠[])
  (h8:∀h:de≠[],de.head h≠0)
  (g6:2^a*5^0∣H 10 de)
  (g5:H (10:ZMod 11) de=0)
  (e6:H (10:ZMod 11) de.reverse=0)
  (hh:4∣2^a*3^v*m-2*le)
  (hB:a<=le)
  (C:List ℕ) (an:C=Q j 9++Q T 0
      ++Q T 0++Q j 9)
  (s₀:ℕ) (hA:(H (10:ZMod (3^v)) de
      +H (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+(2*j+2*T))))
    +(10:ZMod (3^v))^le
      *(H (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(9*∑k∈A K,
          I (3^v) (4*K+(2*j+2*T)) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0)
  (eb:2^a*3^v*m∣2*de.sum+18*(K+j)):
  aj (2^a*3^v*m):=by
 classical
 haveI:NeZero m:=⟨by omega⟩
 have hu:m.Coprime 3:=c0.coprime_dvd_right (by norm_num)
 have h9:m.Coprime 10:=c0.coprime_dvd_right (by norm_num)
 set n:=2^a*3^v*m with hn
 have cb:C.length=2*j+2*T:=by
  rw[an]
  exact(ct j T).1
 have h6:C.sum=18*j:=by
  rw[an]
  exact(ct j T).2
 have ej:C.Palindrome:=by
  rw[an]
  exact dE j T
 have h4:∀x∈C,x<10:=by
  rw[an]
  exact dB j T
 have h5:H (10:ZMod 11) C=0:=by
  rw[an]
  have hl:Q j 9++Q T 0
      ++Q T 0++Q j 9
      =(Q j 9++Q T 0)
        ++(Q j 9++Q T 0).reverse:=by
    rw[Â,Ę,
      Ę,←Ð]
  rw[hl]
  exact bC _
 have hr:(2*j+2*T)%4=0:=by
  have ht:2*j+2*T=n-2*le-4*K:=by
    rw[hn]
    omega
  obtain⟨c,hc⟩:=hh
  rw[ht]
  omega
 have h0:4<=2*j+2*T:=by omega
 obtain⟨e',d0,g7⟩:=cY (v:=v) (le:=le) (K:=K)
  (g:=2*j+2*T) hu h9 de hle g5 e6 C cb h5
  h0 hr en s₀ hA
 set MID:=(N (2*K)).map (U e')++C
    ++((N (2*K)).map (U e')).reverse with hMID
 have e3:MID.Palindrome:=b7 e' C ej
 have e4:∀x∈MID,x<10:=b6 e' d0 C h4
 have ds:MID.length=4*K+(2*j+2*T):=by
  rw[hMID,f,f,
    r,Ë,É,cb]
  ring
 have e5:MID.sum=18*K+C.sum:=b8 e' d0 C
 obtain⟨ho,g2,g1,h7⟩:=aH de MID
  c2 g4 (h8 c2) e3 e4 rfl rfl
 have h3:2^a*5^0∣H 10
    (de++MID++de.reverse):=
  bn (le:=le) hle g6 (by omega)
 set P:=H 10 (de++MID++de.reverse)with hP
 have hv:3^v*m∣P:=by
  obtain⟨w,hw⟩:=g7
  exact⟨w,by rw[hw];ring⟩
 have hz:n∣P:=by
  have h:=bf (a:=a) (b:=0) (v:=v) (m:=m)
    (z:=0) (a':=a) (b':=0) (P:=P) h3 hv
    (by omega) (by omega) c0
  have h':2^a*3^v*m∣P:=by simpa using h
  rw[hn]
  exact h'
 have hσ:(G 10 P).sum=2*de.sum+18*(K+j):=by
  rw[h7,e5,h6]
  have hC:de.reverse.sum=de.sum:=Ñ _
  omega
 refine⟨P,0,ho,
  (bW (hn.symm▸cf c0)).symm,g2,
  ?_, ?_, ?_⟩
 ·rw[g1,ds,hle]
  omega
 ·simpa using hz
 ·rw[hσ,hn]
  exact eb
theorem eD {m:ℕ} (hm:25<= m):
  8*((m-1)/9+1)+20<=2*m:=by
 have an:=p (m-1) 9
 have c0:(m-1)%9<9:=l _ (by norm_num)
 have h9:9*((m-1)/9+1)<= m+8:=by omega
 omega
theorem ew {m:ℕ} (jH:1<= m) (cb:m.Coprime 30)
  (hB:8*((m-1)/9+1)+20<=2*m):
  aj (2^1*3^1*m):=by
 classical
 set n:=2^1*3^1*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have g2:m.Coprime 3:=cb.coprime_dvd_right (by norm_num)
 have jT:m.Coprime 10:=cb.coprime_dvd_right (by norm_num)
 have d0:m.Coprime 2:=cb.coprime_dvd_right (by norm_num)
 set K:=2*((m-1)/9+1)with hK
 set j:=1 with hj
 set M:=m with hM
 have jB:0<M:=by rw[hM];omega
 have jv:(4:ℕ).Coprime m:=d0.symm.pow_left 2
 have jx:(9:ℕ).Coprime m:=g2.symm.pow_left 2
 have h0:(4*3^2).Coprime M:=by
  rw[hM]
  exact jv.mul_left jx
 have jL:¬(2:ℕ)∣M:=by
  rw[hM]
  rintro⟨r,hr⟩
  exact(Nat.prime_two.coprime_iff_not_dvd).mp d0.symm ⟨r,hr⟩
 have h8:M.Coprime (2^(1-2)):=
  ((Nat.prime_two.coprime_iff_not_dvd).mpr jL).symm.pow_right _
 obtain⟨t,iz,jY,hz⟩:=bI (v:=2)
  (ρ:=a2 1 0 2) (S:=K+j) (M:=M) (w:=1-2)
  jB h0 h8
 have jO:t+1<=M:=by
  have h:=iz
  norm_num at h
  omega
 obtain⟨D,e3,hF,e5,jz,hN,g1,hR,g4,hv⟩:=
  aJ (a':=1) (b':=0) (q:=2) (s₁:=1) (t:=t)
    (by norm_num) (by norm_num) (B rfl)
    (le_of_eq (ċ (Ú 1)))
 set c2:=D.length with en
 have iv:a7 1 0 2=0:=by
  have h:=g4
  norm_num at h
  omega
 have e4:c2=2*((G 10 (9*2^1)).length+1)
    +2*t:=by
  have h:=hv
  rw[iv]at h
  norm_num at h⊢
  omega
 have jP:(G 10 (9*2^1)).length<=3:=by
  norm_num
 have jR:c2<=2*m+6:=by
  rw[e4]
  have h:=jO
  rw[hM]at h
  omega
 have eb:Even c2:=by
  rw[e4]
  exact⟨(G 10 (9*2^1)).length+1+t,by ring⟩
 have ej:H (10:ZMod 11) D=0:=
  bb e3 (by rw[←en];exact eb)
 set de:=D++[0]with c0
 set le:=c2+1 with e6
 have hle:de.length=le:=by
  rw[c0,e6,f,È,en]
 have h9:∀x∈de,x<10:=by
  intro x hx
  rw[c0]at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hF x hx
  · rw[Ô]at hx
    omega
 have ht:de≠[]:=by
  rw[c0]
  intro h
  exact e5 (List.append_eq_nil_iff.mp h).1
 have hU:∀h:de≠[],de.head h≠0:=by
  intro h
  rw[c0]at h
  rcases D with _ |⟨d,ds⟩
  · exact absurd rfl e5
  · exact jz e5
 have hl:2^1*5^0∣H 10 de:=by
  rw[c0,ofDigits_append_zero]
  exact hN
 have hh:H (10:ZMod 11) de=0:=by
  rw[c0,ofDigits_append_zero]
  exact ej
 have h4:H (10:ZMod 11) de.reverse=0:=by
  rw[c0,Â,Í,
    Ý,bg,e3.reverse_eq]
  simp[ej]
 have hV:3∣H 10 de:=by
  rw[c0,ofDigits_append_zero]
  exact dvd_trans (by norm_num:(3:ℕ)∣3^2) g1
 have ho:3∣H 10 de.reverse:=by
  rw[c0,Â,Í,
    Ý,Þ,e3.reverse_eq]
  simp only[õ,zero_add]
  exact dvd_mul_of_dvd_right
    (dvd_trans (by norm_num:(3:ℕ)∣3^2) g1) 10
 have ih:4∣2^1*3^1*m-2*le:=by
  have jJ:Odd m:=by
    have h2:¬(2:ℕ)∣m:=
      (Nat.prime_two.coprime_iff_not_dvd).mp d0.symm
    rw[←ú]
    rintro⟨c',hc'⟩
    exact h2 ⟨c',by omega⟩
  obtain⟨w',jZ⟩:=jJ
  obtain⟨w,hw⟩:=eb
  have jW:c2+1<=3*m:=by omega
  rw[e6]
  refine⟨(3*m-(c2+1))/2, ?_⟩
  omega
 set S:=4*K+2*j+2*le with hS
 have g7:Even S:=⟨2*K+j+le,by rw[hS];ring⟩
 have jM:Even n:=by
  rw[hn]
  exact⟨3*m,by ring⟩
 set X:=n-S with hX
 have jQ:Even X:=by
  obtain⟨an,jF⟩:=jM
  obtain⟨as,jG⟩:=g7
  refine⟨an-as, ?_⟩
  rw[hX,jF,jG]
  omega
 set T:=X/2 with jC
 have hbound:4*K+2*j+2*le+4<=n:=by
  set E:=2*m with hE
  have jK:n=3*E:=by rw[hn,hE];ring
  have ju:4*K=8*((m-1)/9+1):=by rw[hK];ring
  have jU:4*K+20<=E:=by
    rw[hE,ju]
    exact hB
  have jS:2*c2<=4*t+16:=by
    rw[e4]
    omega
  rw[hj,e6,jK]
  omega
 have jt:2*T=X:=by
  rw[jC]
  omega
 have hT:2*T=n-(4*K+2*j+2*le):=by
  rw[jt,hX,hS]
 have h7:m*3^(1-4)<=1+9*(K/2):=by
  have jV:=p (m-1) 9
  have jX:(m-1)%9<9:=l _ (by norm_num)
  have jA:K/2=(m-1)/9+1:=by
    rw[hK]
    exact á _ (by norm_num)
  rw[show(1:ℕ)-4=0 from rfl,pow_zero,mul_one,jA]
  omega
 set C:=Q j 9++Q T 0
    ++Q T 0++Q j 9 with hCdef
 have g6:3∣H 10 C:=by
  apply bT
  intro d hd
  rw[hCdef]at hd
  rcases List.mem_append.mp hd with hC | g5
  · rcases List.mem_append.mp hC with jy | jE
    · rcases List.mem_append.mp jy with jw | jD
      · rw[Õ jw]
        exact⟨3,by norm_num⟩
      · rw[Õ jD]
        exact dvd_zero _
    · rw[Õ jE]
      exact dvd_zero _
  · rw[Õ g5]
    exact⟨3,by norm_num⟩
 obtain⟨s₀,jN⟩:=dq (le:=le) (K:=K)
  (g:=2*j+2*T) de hV ho C g6
 have h5:2^1*3^1*m∣2*de.sum+18*(K+j):=by
  have hu:de.sum=D.sum:=by
    rw[c0,Á,ì]
    simp
  have jr:2*de.sum+18*(K+j)
      =4*3^2*(a2 1 0 2+t)+18*(K+j):=by
    rw[hu,hR]
    ring
  rw[jr]
  have h2:2∣4*3^2*(a2 1 0 2+t)+18*(K+j):=
    ⟨2*3^2*(a2 1 0 2+t)+9*(K+j),by ring⟩
  have h3:3∣4*3^2*(a2 1 0 2+t)+18*(K+j):=
    ⟨4*3*(a2 1 0 2+t)+6*(K+j),by ring⟩
  have h6:6∣4*3^2*(a2 1 0 2+t)+18*(K+j):=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide:y 2 3)
      h2 h3
  have jI:(6:ℕ).Coprime m:=Nat.Coprime.mul_left d0.symm g2.symm
  have hA:6*m∣4*3^2*(a2 1 0 2+t)+18*(K+j):=
    jI.mul_dvd_of_dvd_of_dvd h6 (by rw[←hM];exact hz)
  have e:2^1*3^1*m=6*m:=by norm_num
  rw[e]
  exact hA
 exact bx (a:=1) (v:=1) (le:=le) (K:=K)
  (j:=j) (T:=T) (by norm_num) jH cb hT hbound (by omega)
  h7 de hle h9 ht hU hl hh h4 ih (by omega)
  C hCdef s₀ jN h5
theorem eS {a m:ℕ} (ha:2<=a) (hm:11<= m):
  4*m+2^a+8*a+8+2^a*m<=3*(2^a*m):=by
 have an:(4:ℕ)<=2^a:=
  i (n:=2) (by norm_num) ha
 have c0:a<2^a:=đ
 have g1:4*m<=2^a*m:=Ê m an
 have g2:2^a+8*a+8<=2^a*m:=by
  calc 2^a+8*a+8<=9*2^a:=by omega
    _<= m*2^a:=
        Ê (2^a) (by omega)
    _=2^a*m:=by ring
 omega
theorem eN {a m:ℕ} (ha:2<=a) (jR:1<= m)
  (c2:m.Coprime 30)
  (hB:4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)):
  aj (2^a*3*m):=by
 classical
 set n:=2^a*3*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have g2:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have k1:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have e3:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 set p2:=2^(a-1)with jW
 have eb:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have jS:p2∣m+c:=by
  have ds:m%p2<p2:=l _ eb
  have h2:=p m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=Đ _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc,h3]
  omega
 have iz:c<=p2:=ŏ _ _
 have jQ:1<=c:=by
  have ds:m%p2<p2:=l _ eb
  rw[hc]
  omega
 set K:=m with hK
 set j:=c with hj
 set M:=m with hM
 have jJ:0<M:=by rw[hM];omega
 have jD:(4:ℕ).Coprime m:=e3.symm.pow_left 2
 have jG:(9:ℕ).Coprime m:=g2.symm.pow_left 2
 have h6:(4*3^2).Coprime M:=by
  rw[hM]
  exact jD.mul_left jG
 have jU:¬(2:ℕ)∣M:=by
  rw[hM]
  rintro⟨r,hr⟩
  exact(Nat.prime_two.coprime_iff_not_dvd).mp e3.symm ⟨r,hr⟩
 have hv:M.Coprime (2^(a-2)):=
  ((Nat.prime_two.coprime_iff_not_dvd).mpr jU).symm.pow_right _
 obtain⟨t,ju,jY,hF⟩:=bI (v:=2)
  (ρ:=a2 a 0 2) (S:=K+j) (M:=M) (w:=a-2)
  jJ h6 hv
 obtain⟨D,cb,hR,ih,jI,hU,hV,iv,g5,hC⟩:=
  aJ (a':=a) (b':=0) (q:=2) (s₁:=a) (t:=t)
    (by norm_num) (by norm_num) (B rfl)
    (le_of_eq (ċ (Ú a)))
 set c0:=D.length with e6
 have jt:a7 a 0 2=0:=by
  have h:=g5
  norm_num at h
  omega
 have en:c0
    =2*((G 10 (9*2^a)).length+a)+2*t:=by
  have h:=hC
  rw[jt]at h
  norm_num at h⊢
  omega
 have g6:(G 10 (9*2^a)).length<=a+2:=by
  have ht:(9*2^a:ℕ)≠0:=by positivity
  have jP:=Ø 10 (9*2^a)
    (by norm_num) ht
  have ds:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=Ö (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=À 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((G 10 (9*2^a)).length)
      <10^(a+2):=lt_of_le_of_lt jP ds
  have:=(ê (by norm_num:1<10)).mp hpow
  omega
 have e5:Even c0:=by
  rw[en]
  exact⟨(G 10 (9*2^a)).length+a+t,by ring⟩
 have ej:H (10:ZMod 11) D=0:=
  bb cb (by rw[←e6];exact e5)
 have h7:H (10:ZMod 11) D.reverse=0:=by
  rw[cb.reverse_eq]
  exact ej
 have g1:3∣H 10 D:=
  dvd_trans (by norm_num:(3:ℕ)∣3^2) hV
 have hA:3∣H 10 D.reverse:=by
  rw[cb.reverse_eq]
  exact g1
 have jr:4∣2^a*3*m-2*c0:=by
  have jE:4∣2^a*3*m:=by
    have d0:(4:ℕ)∣2^a:=by
      have h:=pow_dvd_pow 2 ha
      norm_num at h
      exact h
    rw[mul_assoc]
    exact dvd_mul_of_dvd_left d0 _
  have jC:4∣2*c0:=by
    obtain⟨w,hw⟩:=e5
    exact⟨w,by omega⟩
  exact ň jE jC
 set S:=4*K+2*j+2*c0 with hS
 have h4:Even S:=⟨2*K+j+c0,by rw[hS];ring⟩
 have jV:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←î,Ì,
      Ã (by omega:1<=a)]]
  ring
 set X:=n-S with hX
 have jZ:Even X:=by
  obtain⟨an,jN⟩:=jV
  obtain⟨as,jO⟩:=h4
  refine⟨an-as, ?_⟩
  rw[hX,jN,jO]
  omega
 set T:=X/2 with jK
 have hbound:4*K+2*j+2*c0+4<=n:=by
  set E:=2^a*m with hE
  have jT:n=3*E:=by rw[hn,hE];ring
  have k2:4*K+2^a+8*a+8+E<=3*E:=by
    rw[hK,hE]
    exact hB
  have k3:2*c<=2^a:=by
    calc 2*c<=2*2^(a-1):=
          À 2 iz
      _=2^a:=by
         rw[←î,Ì,
          Ã (by omega:1<=a)]
  have g4:4*t+12<=E+8:=by
    have k6:t+1<=M*2^(a-2):=ju
    have d0:4*2^(a-2)=2^a:=by
      rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
        show 2+(a-2)=a from by omega]
    calc 4*t+12=4*(t+1)+8:=by ring
      _<=4*(M*2^(a-2))+8:=by omega
      _=M*(4*2^(a-2))+8:=by ring
      _=M*2^a+8:=by rw[d0]
      _=E+8:=by rw[hM,hE];ring
  have k0:2*c0<=8*a+4*t+8:=by
    rw[en]
    have k5:=g6
    omega
  rw[hK,hj,jT]
  omega
 have jy:2*T=X:=by
  rw[jK]
  omega
 have hT:2*T=n-(4*K+2*j+2*c0):=by
  rw[jy,hX,hS]
 have hl:m*3^(1-4)<=1+9*(K/2):=by
  rw[show(1:ℕ)-4=0 from rfl,pow_zero,mul_one,hK]
  have k4:=p m 2
  omega
 set C:=Q j 9++Q T 0
    ++Q T 0++Q j 9 with hCdef
 have h0:3∣H 10 C:=by
  apply bT
  intro d hd
  rw[hCdef]at hd
  rcases List.mem_append.mp hd with hN | g7
  · rcases List.mem_append.mp hN with jH | jM
    · rcases List.mem_append.mp jH with jF | jL
      · rw[Õ jF]
        exact⟨3,by norm_num⟩
      · rw[Õ jL]
        exact dvd_zero _
    · rw[Õ jM]
      exact dvd_zero _
  · rw[Õ g7]
    exact⟨3,by norm_num⟩
 obtain⟨s₀,jX⟩:=dq (le:=c0) (K:=K)
  (g:=2*j+2*T) D g1 hA C h0
 have hh:2^a*3*m∣2*D.sum+18*(K+j):=by
  have jv:2*D.sum+18*(K+j)
      =4*3^2*(a2 a 0 2+t)+18*(K+j):=by
    rw[iv]
    ring
  rw[jv]
  have jz:2^a∣4*3^2*(a2 a 0 2+t)+18*(K+j):=by
    apply Ü
    · have jw:2^a∣4*(a2 a 0 2+t):=by
        obtain⟨u,hu⟩:=jY
        have e4:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[e4]
        exact⟨u,by rw[hu];ring⟩
      have e1:4*3^2*(a2 a 0 2+t)
         =3^2*(4*(a2 a 0 2+t)):=by ring
      rw[e1]
      exact dvd_mul_of_dvd_right jw _
    · have jx:2^a∣2*(m+c):=by
        obtain⟨u,hu⟩:=jS
        rw[jW]at hu
        have e4:2^a=2^(a-1)*2:=by
         rw[←pow_succ,Ã (by omega:1<=a)]
        rw[e4]
        exact⟨u,by rw[hu];ring⟩
      have e2:18*(K+j)=9*(2*(m+c)):=by
        rw[hK,hj]
        ring
      rw[e2]
      exact dvd_mul_of_dvd_right jx _
  have h3:3∣4*3^2*(a2 a 0 2+t)+18*(K+j):=by
    apply Ü
    · exact⟨4*3*(a2 a 0 2+t),by ring⟩
    · exact⟨6*(K+j),by ring⟩
  have ho:m∣4*3^2*(a2 a 0 2+t)+18*(K+j):=by
    rw[←hM]
    exact hF
  have h5:(2^a).Coprime 3:=
    ((by decide:y 2 3).pow_left a)
  have h8:=h5.mul_dvd_of_dvd_of_dvd jz h3
  have hz:(2^a*3).Coprime m:=by
    have jA:m.Coprime (2^a):=e3.pow_right a
    have jB:m.Coprime 3:=g2
    exact(jA.mul_right jB).symm
  have h9:=hz.mul_dvd_of_dvd_of_dvd h8 ho
  exact h9
 exact bx (a:=a) (v:=1) (le:=c0) (K:=K)
  (j:=j) (T:=T) (by omega) jR c2 hT hbound jQ
  hl D e6.symm hR ih jI hU ej h7 jr
  (by omega) C hCdef s₀ jX hh
theorem fA {a m:ℕ} (ha:1<=a) (an:m.Coprime 30)
  (cb:11∣m\/101∣m):aj (2^a*3*m):=by
 have c0:1<= m:=by
  rcases K m with h0 | h0
  · rw[h0]at an
    exact absurd an (by decide)
  · exact h0
 have e5:11<= m:=by
  rcases cb with h | h
  · exact é c0 h
  · exact le_trans (by norm_num) (é c0 h)
 rcases Å a 2 with eb | d0
 ·have e3:a=1:=by omega
  subst e3
  by_cases c2:m=11
  · subst c2
    simpa using js
  · have e4:25<= m:=by
      rcases cb with h | h
      · obtain⟨q,hq⟩:=h
        rcases Å q 7 with ds | ds
        ·exfalso
         rw[hq]at c0 c2 an
         interval_cases q
         ·exact absurd c0 (by decide)
         ·exact c2 (by omega)
         ·exact absurd an (by decide)
         ·exact absurd an (by decide)
         ·exact absurd an (by decide)
         ·exact absurd an (by decide)
         ·exact absurd an (by decide)
        ·have:77<=11*q:=by
          calc 77=11*7:=by norm_num
           _<=11*q:=À 11 ds
         rw[hq]
         omega
      · obtain⟨q,hq⟩:=h
        rw[hq]
        have e6:1<=q:=ē (fun h=>by
         rw[h]at hq
         omega)
        calc 25<=101:=by norm_num
         _<=101*q:=Ç _ e6
    exact ew c0 an (eD e4)
 ·exact eN d0 c0 an (eS d0 e5)
theorem eV {a v m:ℕ} (ha:1<=a) (h6:1<= m)
  (h8:2<=v) (hC:v<=4) (ej:m.Coprime 30)
  (jK:11∣m\/101∣m):aj (2^a*3^v*m):=by
 classical
 set n:=2^a*3^v*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have hA:m.Coprime 3:=ej.coprime_dvd_right (by norm_num)
 have ky:m.Coprime 10:=ej.coprime_dvd_right (by norm_num)
 have g5:m.Coprime 2:=ej.coprime_dvd_right (by norm_num)
 have hB:11<= m:=by
  rcases jK with h | h
  · exact é h6 h
  · exact le_trans (by norm_num) (é h6 h)
 set p2:=2^(a-1)with kn
 have hh:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have kj:p2∣m+c:=by
  have en:m%p2<p2:=l _ hh
  have h2:=p m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=Đ _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc,h3]
  omega
 have jL:c<=p2:=ŏ _ _
 have kd:1<=c:=by
  have en:m%p2<p2:=l _ hh
  rw[hc]
  omega
 set K:=m*3^(v-2)with hK
 set j:=c*3^(v-2)with hj
 set M:=m with hM
 have k7:0<M:=by rw[hM];omega
 have k2:(4:ℕ).Coprime m:=g5.symm.pow_left 2
 have jJ:(3^v).Coprime m:=hA.symm.pow_left v
 have hU:(4*3^v).Coprime M:=by
  rw[hM]
  exact k2.mul_left jJ
 have kl:¬(2:ℕ)∣M:=by
  rw[hM]
  rintro⟨r,hr⟩
  exact(Nat.prime_two.coprime_iff_not_dvd).mp g5.symm ⟨r,hr⟩
 have jw:M.Coprime (2^(a-2)):=
  ((Nat.prime_two.coprime_iff_not_dvd).mpr kl).symm.pow_right _
 obtain⟨t,hv,kq,jH⟩:=bI (v:=v)
  (ρ:=a2 a 0 v) (S:=K+j) (M:=M) (w:=a-2)
  k7 hU jw
 have jR:a=0\/(0:ℕ)=0:=B rfl
 obtain⟨D,cb,hl,eb,hz,ho,e6,ht,h9,jG⟩:=
  aJ (a':=a) (b':=0) (q:=v) (s₁:=a) (t:=t)
    h8 hC jR (le_of_eq (ċ (Ú a)))
 set c0:=D.length with h0
 have e5:c0
    =2*((G 10 (9*2^a)).length+a+a7 a 0 v)
      +2*(3^(v-2)*t):=by
  have h:=jG
  rw[show 9*2^a*5^0=9*2^a from by simp]at h
  rw[h]
  ring
 have g6:(G 10 (9*2^a)).length<=a+2:=by
  have jv:(9*2^a:ℕ)≠0:=by positivity
  have kc:=Ø 10 (9*2^a)
    (by norm_num) jv
  have en:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=Ö (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=À 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((G 10 (9*2^a)).length)
      <10^(a+2):=lt_of_le_of_lt kc en
  have:=(ê (by norm_num:1<10)).mp hpow
  omega
 have g7:Even c0:=by
  rw[e5]
  exact⟨(G 10 (9*2^a)).length+a+a7 a 0 v
    +3^(v-2)*t,by ring⟩
 have d0:H (10:ZMod 11) D=0:=
  bb cb (by rw[←h0];exact g7)
 have ks:H (10:ZMod 11) D.reverse=0:=by
  rw[cb.reverse_eq]
  exact d0
 set de:=if a=1 then D++[0]else D with c2
 set le:=if a=1 then c0+1 else c0 with e4
 have hle:de.length=le:=by
  rw[c2,e4]
  split_ifs with h1
  · rw[f,È,←h0]
  · rw[←h0]
 have iv:le<=c0+1:=by
  rw[e4]
  split_ifs
  · omega
  · omega
 have jy:∀x∈de,x<10:=by
  rw[c2]
  split_ifs with h1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl x hx
    · rw[Ô]at hx
      omega
  · exact hl
 have jD:de≠[]:=by
  rw[c2]
  split_ifs with h1
  · intro h
    exact eb (List.append_eq_nil_iff.mp h).1
  · exact eb
 have jM:∀h:de≠[],de.head h≠0:=by
  rw[c2]
  split_ifs with h1
  · intro h
    rcases D with _ |⟨d,ds⟩
    · exact absurd rfl eb
    · exact hz eb
  · exact hz
 have jA:2^a*5^0∣H 10 de:=by
  rw[c2]
  split_ifs with h1
  · rw[ofDigits_append_zero]
    exact ho
  · exact ho
 have jz:H (10:ZMod 11) de=0:=by
  rw[c2]
  split_ifs with h1
  · rw[ofDigits_append_zero]
    exact d0
  · exact d0
 have hV:H (10:ZMod 11) de.reverse=0:=by
  rw[c2]
  split_ifs with h1
  · rw[Â,Í,
      Ý,bg,cb.reverse_eq]
    simp[d0]
  · rw[cb.reverse_eq]
    exact d0
 have jC:3^v∣H 10 de:=by
  rw[c2]
  split_ifs with h1
  · rw[ofDigits_append_zero]
    exact e6
  · exact e6
 have jB:3^v∣H 10 de.reverse:=by
  rw[c2]
  split_ifs with h1
  · rw[Â,Í,
      Ý,Þ,cb.reverse_eq]
    simp only[õ,zero_add]
    exact dvd_mul_of_dvd_right e6 10
  · rw[cb.reverse_eq]
    exact e6
 have jS:4∣2^a*3^v*m-2*le:=by
  by_cases h1:a=1
  · have jN:le=c0+1:=by
      rw[e4,if_pos h1]
    rw[jN,h1,pow_one]
    have kk:Odd (3^v*m):=by
      have hm:Odd m:=by
        have h2:¬(2:ℕ)∣m:=
         (Nat.prime_two.coprime_iff_not_dvd).mp g5.symm
        rw[←ú]
        rintro⟨c',hc'⟩
        exact h2 ⟨c',by omega⟩
      exact ŷ (ġ (by decide:Odd 3)) hm
    obtain⟨w',kK⟩:=kk
    obtain⟨w,hw⟩:=g7
    have h4:3^v=9*3^(v-2):=by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]
    have kr:t+1<= m:=by
      have h:=hv
      rw[hM,h1]at h
      have jV:(2:ℕ)^(1-2)=1:=by norm_num
      rw[jV,mul_one]at h
      exact h
    have kJ:3^(v-2)*t+3^(v-2)<=3^(v-2)*m:=by
      have h2:=À (3^(v-2)) kr
      rw[Đ]at h2
      exact h2
    have jF:c0
        =2*((G 10 (9*2^1)).length+1+a7 1 0 v)
         +2*(3^(v-2)*t):=by
      have h:=e5
      rw[h1]at h
      exact h
    have kx:(G 10 (9*2^1)).length<=3:=by
      have h:=g6
      rw[h1]at h
      omega
    have kz:a7 1 0 v+1<=3^(v-2):=by
      have h:=h9
      rw[h1]at h
      exact h
    have kF:11<=3^(v-2)*m:=by
      calc 11<= m:=hB
        _<=3^(v-2)*m:=
          ç _ (by positivity)
    have kG:c0+1<=3^v*m:=by
      rw[h4,jF,
        show 9*3^(v-2)*m=9*(3^(v-2)*m) from by ring]
      omega
    refine⟨(3^v*m-(c0+1))/2, ?_⟩
    rw[show 2*3^v*m=2*(3^v*m) from by ring]
    omega
  · have k9:2<=a:=by omega
    have jO:le=c0:=by
      rw[e4,if_neg h1]
    rw[jO]
    have k3:4∣2^a*3^v*m:=by
      have k0:(4:ℕ)∣2^a:=by
        have h:=pow_dvd_pow 2 k9
        norm_num at h
        exact h
      rw[mul_assoc]
      exact dvd_mul_of_dvd_left k0 _
    have k1:4∣2*c0:=by
      obtain⟨w,hw⟩:=g7
      exact⟨w,by omega⟩
    exact ň k3 k1
 set S:=4*K+2*j+2*le with hS
 have hN:Even S:=⟨2*K+j+le,by rw[hS];ring⟩
 have km:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3^v*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←î,Ì,
      Ã ha]]
  ring
 set X:=n-S with hX
 have kt:Even X:=by
  obtain⟨an,ka⟩:=km
  obtain⟨as,kb⟩:=hN
  refine⟨an-as, ?_⟩
  rw[hX,ka,kb]
  omega
 set T:=X/2 with k8
 have hbound:4*K+2*j+2*le+4<=n:=by
  set E:=2^a*3^(v-2)*m with hE
  have h4:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have k4:n=9*E:=by
    rw[hn,hE,h4]
    ring
  have g1:4*(m*3^(v-2))<=2*E:=by
    have h5:4<=2*2^a:=by
      have h:(2:ℕ)^1<=2^a:=
        i (by norm_num) ha
      norm_num at h⊢
      omega
    calc 4*(m*3^(v-2))
        <=(2*2^a)*(m*3^(v-2)):=
          Ê _ h5
      _=2*(2^a*3^(v-2)*m):=by ring
      _=2*E:=by rw[hE]
  have g2:2*(c*3^(v-2))<=E:=by
    have ke:2*c<=2^a:=by
      calc 2*c<=2*2^(a-1):=
            À 2 jL
        _=2^a:=by
          rw[←î,Ì,
           Ã ha]
    calc 2*(c*3^(v-2))=(2*c)*3^(v-2):=by ring
      _<=2^a*3^(v-2):=Ê _ ke
      _<=E:=by
         rw[hE]
         calc 2^a*3^(v-2)
           <=(2^a*3^(v-2))*m:=
               Ç _ (by omega)
          _=2^a*3^(v-2)*m:=by ring
  have jr:4*2^(a-2)<=2*2^a:=by
    rcases Å a 2 with en | kg
    · have e1:a=1:=by omega
      rw[e1];norm_num
    · have e3:2^a=4*2^(a-2):=by
        conv_lhs=>rw[←Ã kg]
        rw[pow_add]
        ring
      rw[e3]
      exact ç _ (by norm_num)
  have g4:4*(3^(v-2)*t)+4*3^(v-2)<=2*E:=by
    have kp:t+1<=M*2^(a-2):=hv
    calc 4*(3^(v-2)*t)+4*3^(v-2)
        =4*3^(v-2)*(t+1):=by ring
      _<=4*3^(v-2)*(M*2^(a-2)):=
         À _ kp
      _=(4*2^(a-2))*(3^(v-2)*M):=by ring
      _<=(2*2^a)*(3^(v-2)*M):=
         Ê _ jr
      _=2*E:=by rw[hE,hM];ring
  have ku:2*le
      <=8*a+4*(3^(v-2)*t)+4*3^(v-2)+14:=by
    have ki:=g6
    have kI:a7 a 0 v+1<=3^(v-2):=h9
    have jQ:=iv
    rw[e5]at jQ
    omega
  rw[hK,hj,k4]
  have kB:8*a+18<=4*E:=by
    have h5:a<=2^a:=le_of_lt đ
    have kD:4*(2^a*m)<=4*E:=by
      apply À 4
      rw[hE]
      exact Ê m
        (Ç _ (by positivity))
    have kA:8*a+18<=44*a:=by omega
    have kv:44*a<=44*2^a:=À 44 h5
    have kC:44*2^a<=4*(2^a*m):=by
      calc 44*2^a=4*(2^a*11):=by ring
        _<=4*(2^a*m):=
          À 4 (À (2^a) hB)
    omega
  omega
 have jY:2*T=X:=by
  rw[k8]
  omega
 have hT:2*T=n-(4*K+2*j+2*le):=by
  rw[jY,hX,hS]
 have jt:m*3^(v-4)<=1+9*(K/2):=by
  have jT:v-4=0:=by omega
  rw[jT,pow_zero,mul_one]
  have kH:m<=K:=by
    rw[hK]
    exact Ç _ (by positivity)
  have kE:K<=1+9*(K/2):=by
    have h:=p K 2
    omega
  omega
 set C:=Q j 9++Q T 0
    ++Q T 0++Q j 9 with hCdef
 have hF:3^v∣H 10 C:=
  cv h8 ⟨c,by rw[hj];ring⟩
 have k5:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have k6:3^(v-2)∣K:=by
  rw[hK]
  exact dvd_mul_of_dvd_right (dvd_refl _) m
 obtain⟨s₀,ko⟩:=jk (le:=le) (K:=K)
  (g:=2*j+2*T) h8 hC k5 de jC jB C hF k6
 have jE:de.sum=2*3^v*(a2 a 0 v+t):=by
  rw[c2]
  split_ifs with h1
  · rw[Á,ì]
    have h:=ht
    omega
  · exact ht
 have iz:2^a*3^v*m∣2*de.sum+18*(K+j):=by
  have jU:2*de.sum+18*(K+j)
      =4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    rw[jE]
    ring
  rw[jU]
  have jZ:2^a∣4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    apply Ü
    · have jW:2^a∣4*(a2 a 0 v+t):=by
        rcases Å 2 a with h | h
        ·obtain⟨u,hu⟩:=kq
         have h7:2^a=2^(a-2)*4:=by
          rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
           show a-2+2=a from by omega]
         rw[h7]
         exact⟨u,by rw[hu];ring⟩
        ·exact dvd_mul_of_dvd_left
          (show 2^a∣4 from by
           have h':=pow_dvd_pow 2 (by omega:a<=2)
           norm_num at h'
           exact h') _
      have e1:4*3^v*(a2 a 0 v+t)
         =3^v*(4*(a2 a 0 v+t)):=by ring
      rw[e1]
      exact dvd_mul_of_dvd_right jW _
    · have jX:2^a∣2*(m+c):=by
        obtain⟨u,hu⟩:=kj
        rw[kn]at hu
        have h7:2^a=2^(a-1)*2:=by
         rw[←pow_succ,Ã ha]
        rw[h7]
        exact⟨u,by rw[hu];ring⟩
      have e2:18*(K+j)=(9*3^(v-2))*(2*(m+c)):=by
        rw[hK,hj,←Ĳ]
        ring
      rw[e2]
      exact dvd_mul_of_dvd_right jX _
  have jI:3^v∣4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    apply Ü
    · exact⟨4*(a2 a 0 v+t),by ring⟩
    · refine⟨2*(m+c), ?_⟩
      rw[hK,hj,←Ĳ]
      rw[show(3:ℕ)^v=9*3^(v-2) from by
        rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
         show 2+(v-2)=v from by omega]]
      ring
  have ju:m∣4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    rw[←hM]
    exact jH
  have hR:(2^a).Coprime (3^v):=
    ((by decide:y 2 3).pow_right v).pow_left a
  have jx:(2^a*3^v).Coprime m:=
    Nat.Coprime.mul_left (g5.symm.pow_left a) (hA.symm.pow_left v)
  have ih:=hR.mul_dvd_of_dvd_of_dvd jZ jI
  exact jx.mul_dvd_of_dvd_of_dvd ih ju
 have jP:a<=le:=by
  rw[e4]
  split_ifs with h1
  · rw[h1]
    omega
  · rw[e5]
    have ki:=g6
    omega
 have kh:1<=j:=by
  rw[hj]
  exact ü kd (by positivity)
 exact bx (a:=a) (v:=v) (le:=le) (K:=K)
  (j:=j) (T:=T) ha h6 ej hT hbound kh jt de hle jy
  jD jM jA jz hV jS jP C hCdef s₀ ko iz
theorem fB {a v m:ℕ} (ha:1<=a) (h6:1<= m)
  (kz:5<=v) (ej:m.Coprime 30)
  (jO:11∣m\/101∣m):aj (2^a*3^v*m):=by
 classical
 set n:=2^a*3^v*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have hz:m.Coprime 3:=ej.coprime_dvd_right (by norm_num)
 have kE:m.Coprime 10:=ej.coprime_dvd_right (by norm_num)
 have g6:m.Coprime 2:=ej.coprime_dvd_right (by norm_num)
 have hA:11<= m:=by
  rcases jO with h | h
  · exact é h6 h
  · exact le_trans (by norm_num) (é h6 h)
 have ky:2<=v:=by omega
 set p2:=2^(a-1)with kr
 have h9:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have kn:p2∣m+c:=by
  have en:m%p2<p2:=l _ h9
  have h2:=p m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=Đ _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc,h3]
  omega
 have jP:c<=p2:=ŏ _ _
 have ki:1<=c:=by
  have en:m%p2<p2:=l _ h9
  rw[hc]
  omega
 set K:=m*3^(v-2)with hK
 set j:=c*3^(v-2)with hj
 set M:=m with hM
 have kb:0<M:=by rw[hM];omega
 have k6:(4:ℕ).Coprime m:=g6.symm.pow_left 2
 have jK:(3^v).Coprime m:=hz.symm.pow_left v
 have hR:(4*3^v).Coprime M:=by
  rw[hM]
  exact k6.mul_left jK
 have kp:¬(2:ℕ)∣M:=by
  rw[hM]
  rintro⟨r,hr⟩
  exact(Nat.prime_two.coprime_iff_not_dvd).mp g6.symm ⟨r,hr⟩
 have jw:M.Coprime (2^(a-2)):=
  ((Nat.prime_two.coprime_iff_not_dvd).mpr kp).symm.pow_right _
 obtain⟨t,ht,ku,jG⟩:=bI (v:=v)
  (ρ:=a2 a 0 v) (S:=K+j) (M:=M) (w:=a-2)
  kb hR jw
 have jV:a=0\/(0:ℕ)=0:=B rfl
 obtain⟨D,cb,hh,eb,hv,hl,jM,ho,h8,jF⟩:=
  ia (a':=a) (b':=0) (q:=v) (s₁:=a) (t:=t)
    (by omega) jV (le_of_eq (ċ (Ú a)))
 set c0:=D.length with h4
 have e6:c0
    =2*((G 10 (9*2^a)).length+a+a7 a 0 v)
      +2*(3^(v-2)*t):=by
  have h:=jF
  rw[show 9*2^a*5^0=9*2^a from by simp]at h
  rw[h]
  ring
 have g7:(G 10 (9*2^a)).length<=a+2:=by
  have jv:(9*2^a:ℕ)≠0:=by positivity
  have kh:=Ø 10 (9*2^a)
    (by norm_num) jv
  have en:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=Ö (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=À 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((G 10 (9*2^a)).length)
      <10^(a+2):=lt_of_le_of_lt kh en
  have:=(ê (by norm_num:1<10)).mp hpow
  omega
 have h0:Even c0:=by
  rw[e6]
  exact⟨(G 10 (9*2^a)).length+a+a7 a 0 v
    +3^(v-2)*t,by ring⟩
 have d0:H (10:ZMod 11) D=0:=
  bb cb (by rw[←h4];exact h0)
 have kA:H (10:ZMod 11) D.reverse=0:=by
  rw[cb.reverse_eq]
  exact d0
 set de:=if a=1 then D++[0]else D with c2
 set le:=if a=1 then c0+1 else c0 with e4
 have hle:de.length=le:=by
  rw[c2,e4]
  split_ifs with h1
  · rw[f,È,←h4]
  · rw[←h4]
 have iv:le<=c0+1:=by
  rw[e4]
  split_ifs
  · omega
  · omega
 have jy:∀x∈de,x<10:=by
  rw[c2]
  split_ifs with h1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hh x hx
    · rw[Ô]at hx
      omega
  · exact hh
 have jC:de≠[]:=by
  rw[c2]
  split_ifs with h1
  · intro h
    exact eb (List.append_eq_nil_iff.mp h).1
  · exact eb
 have jQ:∀h:de≠[],de.head h≠0:=by
  rw[c2]
  split_ifs with h1
  · intro h
    rcases D with _ |⟨d,ds⟩
    · exact absurd rfl eb
    · exact hv eb
  · exact hv
 have jA:2^a*5^0∣H 10 de:=by
  rw[c2]
  split_ifs with h1
  · rw[ofDigits_append_zero]
    exact hl
  · exact hl
 have jz:H (10:ZMod 11) de=0:=by
  rw[c2]
  split_ifs with h1
  · rw[ofDigits_append_zero]
    exact d0
  · exact d0
 have hU:H (10:ZMod 11) de.reverse=0:=by
  rw[c2]
  split_ifs with h1
  · rw[Â,Í,
      Ý,bg,cb.reverse_eq]
    simp[d0]
  · rw[cb.reverse_eq]
    exact d0
 have e5:81∣H 10 D:=by
  have h:((H 10 D:ℕ):ZMod 81)=0:=by
    rw[ai]
    exact jM
  exact(R (ZMod 81) 81 _).mp h
 have jB:81∣H 10 de:=by
  rw[c2]
  split_ifs with h1
  · rw[ofDigits_append_zero]
    exact e5
  · exact e5
 have hV:81∣H 10 de.reverse:=by
  rw[c2]
  split_ifs with h1
  · rw[Â,Í,
      Ý,Þ,cb.reverse_eq]
    simp only[õ,zero_add]
    exact dvd_mul_of_dvd_right e5 10
  · rw[cb.reverse_eq]
    exact e5
 have jW:4∣2^a*3^v*m-2*le:=by
  by_cases h1:a=1
  · have jR:le=c0+1:=by
      rw[e4,if_pos h1]
    rw[jR,h1,pow_one]
    have ko:Odd (3^v*m):=by
      have hm:Odd m:=by
        have h2:¬(2:ℕ)∣m:=
         (Nat.prime_two.coprime_iff_not_dvd).mp g6.symm
        rw[←ú]
        rintro⟨c',hc'⟩
        exact h2 ⟨c',by omega⟩
      exact ŷ (ġ (by decide:Odd 3)) hm
    obtain⟨w',kL⟩:=ko
    obtain⟨w,hw⟩:=h0
    have h5:3^v=9*3^(v-2):=by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]
    have kv:t+1<= m:=by
      have h:=ht
      rw[hM,h1]at h
      have jY:(2:ℕ)^(1-2)=1:=by norm_num
      rw[jY,mul_one]at h
      exact h
    have kK:3^(v-2)*t+3^(v-2)<=3^(v-2)*m:=by
      have h2:=À (3^(v-2)) kv
      rw[Đ]at h2
      exact h2
    have jE:c0
        =2*((G 10 (9*2^1)).length+1+a7 1 0 v)
         +2*(3^(v-2)*t):=by
      have h:=e6
      rw[h1]at h
      exact h
    have kD:(G 10 (9*2^1)).length<=3:=by
      have h:=g7
      rw[h1]at h
      omega
    have kF:a7 1 0 v+1<=3^(v-2):=by
      have h:=h8
      rw[h1]at h
      exact h
    have kH:11<=3^(v-2)*m:=by
      calc 11<= m:=hA
        _<=3^(v-2)*m:=
          ç _ (by positivity)
    have kI:c0+1<=3^v*m:=by
      rw[h5,jE,
        show 9*3^(v-2)*m=9*(3^(v-2)*m) from by ring]
      omega
    refine⟨(3^v*m-(c0+1))/2, ?_⟩
    rw[show 2*3^v*m=2*(3^v*m) from by ring]
    omega
  · have kd:2<=a:=by omega
    have jS:le=c0:=by
      rw[e4,if_neg h1]
    rw[jS]
    have k7:4∣2^a*3^v*m:=by
      have k4:(4:ℕ)∣2^a:=by
        have h:=pow_dvd_pow 2 kd
        norm_num at h
        exact h
      rw[mul_assoc]
      exact dvd_mul_of_dvd_left k4 _
    have k5:4∣2*c0:=by
      obtain⟨w,hw⟩:=h0
      exact⟨w,by omega⟩
    exact ň k7 k5
 set S:=4*K+2*j+2*le with hS
 have hC:Even S:=⟨2*K+j+le,by rw[hS];ring⟩
 have kq:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3^v*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←î,Ì,
      Ã ha]]
  ring
 set X:=n-S with hX
 have kB:Even X:=by
  obtain⟨an,ke⟩:=kq
  obtain⟨as,kg⟩:=hC
  refine⟨an-as, ?_⟩
  rw[hX,ke,kg]
  omega
 set T:=X/2 with kc
 have hbound:4*K+2*j+2*le+4<=n:=by
  set E:=2^a*3^(v-2)*m with hE
  have h5:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have k8:n=9*E:=by
    rw[hn,hE,h5]
    ring
  have g1:4*(m*3^(v-2))<=2*E:=by
    have jH:4<=2*2^a:=by
      have h:(2:ℕ)^1<=2^a:=
        i (by norm_num) ha
      norm_num at h⊢
      omega
    calc 4*(m*3^(v-2))
        <=(2*2^a)*(m*3^(v-2)):=
          Ê _ jH
      _=2*(2^a*3^(v-2)*m):=by ring
      _=2*E:=by rw[hE]
  have g2:2*(c*3^(v-2))<=E:=by
    have kj:2*c<=2^a:=by
      calc 2*c<=2*2^(a-1):=
            À 2 jP
        _=2^a:=by
          rw[←î,Ì,
           Ã ha]
    calc 2*(c*3^(v-2))=(2*c)*3^(v-2):=by ring
      _<=2^a*3^(v-2):=Ê _ kj
      _<=E:=by
         rw[hE]
         calc 2^a*3^(v-2)
           <=(2^a*3^(v-2))*m:=
               Ç _ (by omega)
          _=2^a*3^(v-2)*m:=by ring
  have jr:4*2^(a-2)<=2*2^a:=by
    rcases Å a 2 with en | kk
    · have e1:a=1:=by omega
      rw[e1];norm_num
    · have e3:2^a=4*2^(a-2):=by
        conv_lhs=>rw[←Ã kk]
        rw[pow_add]
        ring
      rw[e3]
      exact ç _ (by norm_num)
  have g4:4*(3^(v-2)*t)+4*3^(v-2)<=2*E:=by
    have kt:t+1<=M*2^(a-2):=ht
    calc 4*(3^(v-2)*t)+4*3^(v-2)
        =4*3^(v-2)*(t+1):=by ring
      _<=4*3^(v-2)*(M*2^(a-2)):=
         À _ kt
      _=(4*2^(a-2))*(3^(v-2)*M):=by ring
      _<=(2*2^a)*(3^(v-2)*M):=
         Ê _ jr
      _=2*E:=by rw[hE,hM];ring
  have g5:8*a<=2*E:=by
    have jN:a<=2^a:=le_of_lt đ
    have k1:4<=3^(v-2)*m:=by
      have h:(3:ℕ)^3<=3^(v-2):=
        i (by norm_num) (by omega:3<=v-2)
      norm_num at h
      have h1:27*1<=3^(v-2)*m:=k h (by omega)
      omega
    rw[hE]
    calc 8*a<=8*2^a:=À 8 jN
      _=4*(2*2^a):=by ring
      _<=(3^(v-2)*m)*(2*2^a):=
         Ê _ k1
      _=2*(2^a*3^(v-2)*m):=by ring
  have kC:2*le
      <=8*a+4*(3^(v-2)*t)+4*3^(v-2)+14:=by
    have km:=g7
    have kJ:a7 a 0 v+1<=3^(v-2):=h8
    have jU:=iv
    rw[e6]at jU
    omega
  have kG:18<=2*E:=by
    rw[hE]
    have kx:27<=3^(v-2):=by
      have h:(3:ℕ)^3<=3^(v-2):=
        i (by norm_num) (by omega:3<=v-2)
      norm_num at h⊢;exact h
    have jI:2<=2^a:=by
      have h:(2:ℕ)^1<=2^a:=
        i (by norm_num) ha
      norm_num at h⊢;exact h
    have h1:2*27*11<=2^a*3^(v-2)*m:=
      k (k jI kx) hA
    omega
  rw[hK,hj,k8]
  omega
 have k2:2*T=X:=by
  rw[kc]
  omega
 have hT:2*T=n-(4*K+2*j+2*le):=by
  rw[k2,hX,hS]
 have jt:m*3^(v-4)<=1+9*(K/2):=by
  have hpow:3^(v-2)=9*3^(v-4):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-4)=v-2 from by omega]
  have hF:0< m*3^(v-4):=by positivity
  rw[hK,hpow]
  have e:m*(9*3^(v-4))=9*(m*3^(v-4)):=by ring
  rw[e]
  omega
 set C:=Q j 9++Q T 0
    ++Q T 0++Q j 9 with hCdef
 have hB:3^v∣H 10 C:=
  cv ky ⟨c,by rw[hj];ring⟩
 have jL:81∣H 10 C:=
  dvd_trans (pow_dvd_pow 3 (by omega:4<=v)) hB
 have k9:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have ka:9∣K:=by
  rw[hK]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega:2<=v-2)) m
 obtain⟨s₀,ks⟩:=hZ (le:=le) (K:=K)
  (g:=2*j+2*T) kz k9 de jB hV C jL ka
 have jD:de.sum=2*3^v*(a2 a 0 v+t):=by
  rw[c2]
  split_ifs with h1
  · rw[Á,ì]
    have h:=ho
    omega
  · exact ho
 have iz:2^a*3^v*m∣2*de.sum+18*(K+j):=by
  have jX:2*de.sum+18*(K+j)
      =4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    rw[jD]
    ring
  rw[jX]
  have k3:2^a∣4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    apply Ü
    · have jZ:2^a∣4*(a2 a 0 v+t):=by
        rcases Å 2 a with h | h
        ·obtain⟨u,hu⟩:=ku
         have h7:2^a=2^(a-2)*4:=by
          rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
           show a-2+2=a from by omega]
         rw[h7]
         exact⟨u,by rw[hu];ring⟩
        ·exact dvd_mul_of_dvd_left
          (show 2^a∣4 from by
           have h':=pow_dvd_pow 2 (by omega:a<=2)
           norm_num at h'
           exact h') _
      have e1:4*3^v*(a2 a 0 v+t)
         =3^v*(4*(a2 a 0 v+t)):=by ring
      rw[e1]
      exact dvd_mul_of_dvd_right jZ _
    · have k0:2^a∣2*(m+c):=by
        obtain⟨u,hu⟩:=kn
        rw[kr]at hu
        have h7:2^a=2^(a-1)*2:=by
         rw[←pow_succ,Ã ha]
        rw[h7]
        exact⟨u,by rw[hu];ring⟩
      have e2:18*(K+j)=(9*3^(v-2))*(2*(m+c)):=by
        rw[hK,hj,←Ĳ]
        ring
      rw[e2]
      exact dvd_mul_of_dvd_right k0 _
  have jJ:3^v∣4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    apply Ü
    · exact⟨4*(a2 a 0 v+t),by ring⟩
    · refine⟨2*(m+c), ?_⟩
      rw[hK,hj,←Ĳ]
      rw[show(3:ℕ)^v=9*3^(v-2) from by
        rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
         show 2+(v-2)=v from by omega]]
      ring
  have ju:m∣4*3^v*(a2 a 0 v+t)+18*(K+j):=by
    rw[←hM]
    exact jG
  have hN:(2^a).Coprime (3^v):=
    ((by decide:y 2 3).pow_right v).pow_left a
  have jx:(2^a*3^v).Coprime m:=
    Nat.Coprime.mul_left (g6.symm.pow_left a) (hz.symm.pow_left v)
  have ih:=hN.mul_dvd_of_dvd_of_dvd k3 jJ
  exact jx.mul_dvd_of_dvd_of_dvd ih ju
 have jT:a<=le:=by
  rw[e4]
  split_ifs with h1
  · rw[h1]
    omega
  · rw[e6]
    have km:=g7
    omega
 have kl:1<=j:=by
  rw[hj]
  exact ü ki (by positivity)
 exact bx (a:=a) (v:=v) (le:=le) (K:=K)
  (j:=j) (T:=T) ha h6 ej hT hbound kl jt de hle jy
  jC jQ jA jz hU jW jT C hCdef s₀ ks iz
theorem hH {a b v m:ℕ} (an:m.Coprime 30)
  (hh:d7 a b v m):
  aj (2^a*5^b*3^v*m):=by
 obtain⟨ha,cb,c0⟩:=hh
 subst cb
 have c2:1<= m:=by
  rcases K m with h0 | h0
  · rw[h0]at an
    exact absurd an (by decide)
  · exact h0
 rcases K v with rfl | e3
 ·simpa only[pow_zero,mul_one,one_mul]using
    fy ha an c0
 ·rcases Å v 2 with e4 | d0
  · have hv:v=1:=by omega
    subst hv
    simpa only[pow_one,pow_zero,mul_one,one_mul]using
      fA ha an c0
  · rcases Å v 5 with e5 | ds
    · simpa only[pow_zero,mul_one]using
        eV ha c2 d0 (by omega) an c0
    · simpa only[pow_zero,mul_one]using
        fB ha c2 ds an c0
end o
end A084017R2src
section SpecA084017src
end SpecA084017src
section PinnedTensrc
namespace bl
open Finset List Nat BigOperators Pointwise
open o
end bl
end PinnedTensrc
end OMA.au
theorem ff:OMA.aU.H1:=by
 intro a b v m an hh
 exact OMA.au.o.hH an hh
end
section
namespace OMA.au
section A084013src
open scoped Pointwise
section DeadCount
section PalDiag
end PalDiag
end DeadCount
end A084013src
section A084017src
open Classical Finset
open scoped Pointwise
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
open Finset List Nat BigOperators Pointwise
open Finset List Nat BigOperators Pointwise
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
end o
namespace o
end o
namespace o
end o
namespace o
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
set_option maxHeartbeats 800000 in
theorem f8 {K g:ℕ} (e3:M.Coprime 10)
  (h3:3<=g) (ds:Odd g)
  (hK:M<=1+9*(K/2)) (t:ZMod M):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\(∑k∈A K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))=t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set a:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/9)else 1 with ha
 set w:ℕ->ZMod M:=fun i=>(a i:ZMod M)with hw
 have en:∀i,2*i+1<K
    ->C (L-2-4*(2*i)) (L-2-4*(2*i+1))=1:=by
  intro i hi
  obtain⟨c,hc⟩:=ds
  have h0:1<=L-2-4*(2*i+1):=by
    rw[hL];omega
  have c2:L-2-4*(2*i)=(L-2-4*(2*i+1))+4:=by omega
  have c0:Odd (L-2-4*(2*i+1)):=by
    refine⟨2*K+c-4*i-3, ?_⟩
    rw[hL]
    omega
  rw[c2,ý]
  have hd:C 4 (L-2-4*(2*i+1))∈ě 4:=
    Nat.mem_divisors.mpr ⟨ô _ _,by norm_num⟩
  rw[show ě 4={1,2,4} from by decide,
    ā,ā,q]at hd
  rcases hd with h1 | h2 | eb
  · exact h1
  · exfalso
    have an:C 4 (L-2-4*(2*i+1))∣L-2-4*(2*i+1):=
      h _ _
    rw[h2]at an
    obtain⟨c',hc'⟩:=c0
    omega
  · exfalso
    have an:C 4 (L-2-4*(2*i+1))∣L-2-4*(2*i+1):=
      h _ _
    rw[eb]at an
    obtain⟨c',hc'⟩:=c0
    omega
 have g2:∀i,w i=(a i:ZMod M):=fun i=>rfl
 have e5:∀i,C (C (a (2*i)) (a (2*i+1))) M=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[ha];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    have ej:1<=L-2-4*(2*i):=by rw[hL];omega
    have c2:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have hg:C (10^(2*(2*i))*((10^(L-2-4*(2*i))-1)/9))
        (10^(2*(2*i+1))*((10^(L-2-4*(2*i+1))-1)/9))
        =10^(4*i):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,ö,ó]
      have e4:y ((10^(L-2-4*(2*i))-1)/9) (10^2):=
        (bD ej).pow_right 2
      rw[show C ((10^(L-2-4*(2*i))-1)/9)
         (10^2*((10^(L-2-4*(2*i+1))-1)/9))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/9))
          ((10^(L-2-4*(2*i))-1)/9) from v _ _]
      rw[Nat.Coprime.gcd_mul_left_cancel
        ((10^(L-2-4*(2*i+1))-1)/9) e4.symm]
      rw[v,bQ,en i hi]
      simp
    rw[hg]
    exact(e3.pow_right (4*i)).symm
  · rw[ha];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have g1:(0:ZMod M)∈({0}:D (ZMod M)):=Ä 0
 have d0:({0}:D (ZMod M)).card=1:=þ 0
 have cb:({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) 9=Ò:=
  bO (m:=M) g2 e5 g1 (r:=r) (by rw[d0];omega)
 have ht:t∈({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) 9:=by
  rw[cb];exact û t
 rw[X]at ht
 obtain⟨s,hs,c',hc',hsum⟩:=ht
 rw[q]at hs
 obtain⟨d,hd,g4⟩:=bP hc'
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact Ú 9
 ·have e6:∑k∈A K,
        ((if k<2*r then d k else 0:ℕ):ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have g6:A (2*r)⊆A K:=by
      intro x hx;rw[b]at hx⊢;omega
    rw[←č g6 (fun k hk g5=>by
      rw[if_neg (mt Finset.mem_range.mpr g5),õ,zero_mul])]
    refine W rfl fun k hk=> ?_
    rw[if_pos (Finset.mem_range.mp hk)]
  rw[e6]
  have g7:∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)*w k:=by
    refine W rfl fun k hk=> ?_
    rw[b]at hk
    rw[hw,ha];dsimp only
    rw[if_pos (by omega:k<K)]
  rw[g7]
  rw[←g4,←hsum,hs,zero_add]
set_option maxHeartbeats 800000 in
theorem dX {K g:ℕ} (e4:M.Coprime 10)
  (an:M.Coprime 11) (ds:M.Coprime 101)
  (h6:3<=g) (eb:Even g)
  (hK:M<=1+9*(K/2)) (t:ZMod M):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\(∑k∈A K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))=t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set a:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/9)else 1 with ha
 set w:ℕ->ZMod M:=fun i=>(a i:ZMod M)with hw
 have g2:∀i,2*i+1<K
    ->C (L-2-4*(2*i)) (L-2-4*(2*i+1))=2
      \/C (L-2-4*(2*i)) (L-2-4*(2*i+1))=4:=by
  intro i hi
  obtain⟨c,hc⟩:=eb
  have c0:L-2-4*(2*i)=(L-2-4*(2*i+1))+4:=by omega
  have g7:2∣L-2-4*(2*i+1):=by
    refine⟨2*K+c-4*i-3, ?_⟩
    rw[hL]
    omega
  rw[c0,ý]
  have hd:C 4 (L-2-4*(2*i+1))∈ě 4:=
    Nat.mem_divisors.mpr ⟨ô _ _,by norm_num⟩
  rw[show ě 4={1,2,4} from by decide,
    ā,ā,q]at hd
  rcases hd with h1 | h2 | en
  · exfalso
    have c2:(2:ℕ)∣C 4 (L-2-4*(2*i+1)):=
      ģ (by norm_num) g7
    rw[h1]at c2
    norm_num at c2
  · exact V h2
  · exact B en
 have g5:∀i,w i=(a i:ZMod M):=fun i=>rfl
 have cb:M.Coprime 1111:=by
  have h:=Nat.coprime_mul_iff_right.mpr ⟨an,ds⟩
  rwa[show(1111:ℕ)=11*101 from by norm_num]
 have e6:∀i,C (C (a (2*i)) (a (2*i+1))) M=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[ha];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    have g1:1<=L-2-4*(2*i):=by rw[hL];omega
    have c0:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have hg:C (10^(2*(2*i))*((10^(L-2-4*(2*i))-1)/9))
        (10^(2*(2*i+1))*((10^(L-2-4*(2*i+1))-1)/9))
        =10^(4*i)*((10^C (L-2-4*(2*i))
          (L-2-4*(2*i+1))-1)/9):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,ö,ó]
      have e5:y ((10^(L-2-4*(2*i))-1)/9) (10^2):=
        (bD g1).pow_right 2
      rw[show C ((10^(L-2-4*(2*i))-1)/9)
         (10^2*((10^(L-2-4*(2*i+1))-1)/9))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/9))
          ((10^(L-2-4*(2*i))-1)/9) from v _ _]
      rw[Nat.Coprime.gcd_mul_left_cancel
        ((10^(L-2-4*(2*i+1))-1)/9) e5.symm]
      rw[v,bQ]
    rw[hg,Nat.Coprime.gcd_mul_left_cancel _ (e4.pow_right (4*i)).symm]
    rcases g2 i hi with h2 | h4
    · rw[h2,show((10^2-1)/9:ℕ)=11 from by norm_num,v]
      exact Nat.coprime_iff_gcd_eq_one.mp an
    · rw[h4,show((10^4-1)/9:ℕ)=1111 from by norm_num,v]
      exact Nat.coprime_iff_gcd_eq_one.mp cb
  · rw[ha];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have g4:(0:ZMod M)∈({0}:D (ZMod M)):=Ä 0
 have e3:({0}:D (ZMod M)).card=1:=þ 0
 have d0:({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) 9=Ò:=
  bO (m:=M) g5 e6 g4 (r:=r) (by rw[e3];omega)
 have ht:t∈({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) 9:=by
  rw[d0];exact û t
 rw[X]at ht
 obtain⟨s,hs,c',hc',hsum⟩:=ht
 rw[q]at hs
 obtain⟨d,hd,g6⟩:=bP hc'
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact Ú 9
 ·have ej:∑k∈A K,
        ((if k<2*r then d k else 0:ℕ):ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have h3:A (2*r)⊆A K:=by
      intro x hx;rw[b]at hx⊢;omega
    rw[←č h3 (fun k hk h0=>by
      rw[if_neg (mt Finset.mem_range.mpr h0),õ,zero_mul])]
    refine W rfl fun k hk=> ?_
    rw[if_pos (Finset.mem_range.mp hk)]
  rw[ej]
  have h5:∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)*w k:=by
    refine W rfl fun k hk=> ?_
    rw[b]at hk
    rw[hw,ha];dsimp only
    rw[if_pos (by omega:k<K)]
  rw[h5]
  rw[←g6,←hsum,hs,zero_add]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem eE {m v K g:ℕ} [NeZero m]
  (h9:m.Coprime 3) (g6:m.Coprime 10)
  (h6:3<=g) (ej:Odd g)
  (hK:m*3^(v-4)<=1+9*(K/2)) (t:ZMod m) (s₀:ℕ):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\∃T:ZMod (m*3^v),
        (∑k∈A K,(e k:ZMod (m*3^v))
          *aB (m*3^v) (4*K+g) k)=T
      /\((F (d m (3^v)) (ZMod m)) T
         =81*t)
      /\((F (w (3^v) m) (ZMod (3^v))) T
         =81*(s₀:ZMod (3^v))):=by
 set M:=m*3^(v-4)with hM
 have hh:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g2:M.Coprime 10:=Nat.coprime_mul_iff_left.mpr
  ⟨g6,Nat.Coprime.pow_left _ (by norm_num)⟩
 have g4:m.Coprime (3^(v-4)):=h9.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with h7
 set s:ℕ:=(iv*(s₀%3^(v-4)+3^(v-4)
    -t.val%3^(v-4)))%3^(v-4)with hs
 set an:ℕ:=t.val+m*s with cb
 have g1:IsUnit (↑m:ZMod (3^(v-4))):=
  (x m (3^(v-4))).mpr g4
 have e5:(↑an:ZMod m)=t:=by
  rw[cb,a,E]
  have h0:(m:ZMod m)=0:=ß m
  rw[h0,zero_mul,add_zero,Ï,æ]
 have e4:an≡s₀ [MOD 3^(v-4)]:=by
  have en:(↑an:ZMod (3^(v-4)))=↑(s₀%3^(v-4)):=by
    rw[cb,a,E]
    have e3:(↑s:ZMod (3^(v-4)))
        =↑(iv*(s₀%3^(v-4)+3^(v-4)
         -t.val%3^(v-4))):=by
      rw[hs,P]
      exact Ă _ _
    rw[e3,E]
    have ds:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[h7,Ï,æ]
    rw[ds]
    have h8:t.val%3^(v-4)<= s₀%3^(v-4)+3^(v-4):=by
      have h:=l (t.val) h3
      have h':=l s₀ h3
      omega
    have g7:(↑(s₀%3^(v-4)+3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=↑(s₀%3^(v-4))
         -↑(t.val%3^(v-4)):=by
      rw[ÿ h8,a]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        ß _
      rw[hN,add_zero]
    rw[g7]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[P]
      exact Ă _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      Î _ g1
    rw[←mul_assoc,h1,one_mul,add_sub_cancel]
  have c0:(↑an:ZMod (3^(v-4))).val
      =(↑(s₀%3^(v-4)):ZMod (3^(v-4))).val:=
    congrArg Ě en
  rw[n,n]at c0
  rw[z,c0,Ň]
 obtain⟨e,he,hsum⟩:=
  f8 g2 h6 ej hK (↑an:ZMod M)
 refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
 ·rw[bk]
  set S:=∑k∈A K,
      e k*(10^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9))with hS
  have h5:(↑S:ZMod M)=(↑an:ZMod M):=by
    rw[hS,à,←hsum]
    apply W rfl
    intro k _
    rw[E]
  have eb:S≡an [MOD M]:=by
    have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
      congrArg Ě h5
    rw[n,n]at c0
    rw[z,c0]
  have d0:81*S≡81*an [MOD 81*M]:=
    Nat.ModEq.mul_left' 81 eb
  have c2:m*3^v∣81*M:=by
    rw[hM,show(81:ℕ)=3^4 from by norm_num]
    have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
      ring
    rw[hA,←pow_add]
    exact í m (pow_dvd_pow 3 (by omega))
  have e6:81*S≡81*an [MOD m*3^v]:=by
    rw[z]at d0⊢
    rw[←Ó _ c2,d0,
      Ó _ c2]
  have hcast:((81*S:ℕ):ZMod (m*3^v))
      =((81*an:ℕ):ZMod (m*3^v)):=
    (P _ _ _).mpr e6
  rw[←hcast,E,u,à,
    Æ,Æ]
  apply W rfl
  intro k _
  push_cast
  ring
 ·have hc:=map_natCast (F (d m (3^v))
      (ZMod m)) (81*an)
  rw[hc,E,u,e5]
 ·have hc:=map_natCast (F (w (3^v) m)
      (ZMod (3^v))) (81*an)
  rw[hc]
  have g5:3^v∣81*3^(v-4):=by
    refine⟨3^(4-v), ?_⟩
    rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
    congr 1
    omega
  have h4:81*an≡81*s₀ [MOD 3^v]:=
    Nat.ModEq.of_dvd g5 (Nat.ModEq.mul_left' 81 e4)
  have hcast:((81*an:ℕ):ZMod (3^v))
      =((81*s₀:ℕ):ZMod (3^v)):=
    (P _ _ _).mpr h4
  rw[hcast]
  push_cast
  ring
set_option maxHeartbeats 800000 in
theorem cj {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10)
  (de:List ℕ) (hle:de.length=le)
  (C:List ℕ) (hC:C.length=g)
  (g5:3<=g) (e4:Odd g)
  (e3:m*3^(v-4)<=1+9*(K/2))
  (s₀:ℕ)
  (g6:(H (10:ZMod (3^v)) de
      +H (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+g)))
    +(10:ZMod (3^v))^le
      *(H (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(9*∑k∈A K,I (3^v) (4*K+g) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0):
  ∃e':ℕ->ℕ,(∀k,e' k<=9)
    /\m*3^v∣H 10
        (de++(((N (2*K)).map (U e')++C)
         ++((N (2*K)).map (U e')).reverse)
         ++de.reverse):=by
 classical
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have ds:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have e6:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[x]
  exact Nat.coprime_mul_iff_left.mpr ⟨cb.symm.pow_left le,ds.symm⟩
 set E:ZMod m:=H (10:ZMod m) de
    +H (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=H (10:ZMod m) C*(10:ZMod m)^(2*K)
    +9*∑k∈A K,I m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 obtain⟨e',d0,T,c2,g1,en⟩:=
  eE c0 cb g5 e4 e3 t s₀
 refine⟨e',d0, ?_⟩
 have an:(H (10:ZMod q)
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))
    =(H (10:ZMod q) de
        +H (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(H (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈A K,
            ((9:ZMod q)*I q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(I q (4*K+g) (2*k)
               -I q (4*K+g) (2*k+1)))):=
  c9 de hle e' d0 C hC
 simp only[aB]at c2
 have e5:∑k∈A K,
    ((9:ZMod q)*I q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(I q (4*K+g) (2*k)-I q (4*K+g) (2*k+1)))
    =9*(∑k∈A K,I q (4*K+g) (2*k+1))+T:=by
  rw[ä,c2,←Æ]
 rw[e5]at an
 have ej:(H (10:ZMod m)
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (d m (3^v))
    (ZMod m)) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have h9:(F (d m (3^v)) (ZMod m))
      (9*∑k∈A K,I q (4*K+g) (2*k+1))
      =9*∑k∈A K,I m (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,aQ]
    congr 1
    apply W rfl
    intro k _
    exact aE _ _ _
  rw[h9,g1]at hcast
  rw[hcast]
  have h0:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[Î _ e6,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(H (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(9*∑k∈A K,I m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[h0]
  ring
 have eb:(H (10:ZMod (3^v))
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (w (3^v) m)
    (ZMod (3^v))) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have g7:(F (w (3^v) m) (ZMod (3^v)))
      (9*∑k∈A K,I q (4*K+g) (2*k+1))
      =9*∑k∈A K,
         I (3^v) (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,aQ]
    congr 1
    apply W rfl
    intro k _
    exact aE _ _ _
  rw[g7,en]at hcast
  rw[hcast]
  linear_combination g6
 have g4:m∣H 10
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[ai]
  exact ej
 have g2:3^v∣H 10
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[ai]
  exact eb
 exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (c0.pow_right v) g4 g2
set_option maxHeartbeats 800000 in
theorem dN {m v K g:ℕ} [NeZero m]
  (ho:m.Coprime 3) (h5:m.Coprime 10)
  (h6:m.Coprime 11) (en:m.Coprime 101)
  (hh:3<=g) (h4:Even g)
  (hK:m*3^(v-4)<=1+9*(K/2)) (t:ZMod m) (s₀:ℕ):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\∃T:ZMod (m*3^v),
        (∑k∈A K,(e k:ZMod (m*3^v))
          *aB (m*3^v) (4*K+g) k)=T
      /\((F (d m (3^v)) (ZMod m)) T
         =81*t)
      /\((F (w (3^v) m) (ZMod (3^v))) T
         =81*(s₀:ZMod (3^v))):=by
 set M:=m*3^(v-4)with hM
 have ht:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g4:M.Coprime 10:=Nat.coprime_mul_iff_left.mpr
  ⟨h5,Nat.Coprime.pow_left _ (by norm_num)⟩
 have g5:M.Coprime 11:=Nat.coprime_mul_iff_left.mpr
  ⟨h6,Nat.Coprime.pow_left _ (by norm_num)⟩
 have eb:M.Coprime 101:=Nat.coprime_mul_iff_left.mpr
  ⟨en,Nat.Coprime.pow_left _ (by norm_num)⟩
 have g6:m.Coprime (3^(v-4)):=ho.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with hl
 set s:ℕ:=(iv*(s₀%3^(v-4)+3^(v-4)
    -t.val%3^(v-4)))%3^(v-4)with hs
 set an:ℕ:=t.val+m*s with cb
 have g2:IsUnit (↑m:ZMod (3^(v-4))):=
  (x m (3^(v-4))).mpr g6
 have e5:(↑an:ZMod m)=t:=by
  rw[cb,a,E]
  have h0:(m:ZMod m)=0:=ß m
  rw[h0,zero_mul,add_zero,Ï,æ]
 have e4:an≡s₀ [MOD 3^(v-4)]:=by
  have g1:(↑an:ZMod (3^(v-4)))=↑(s₀%3^(v-4)):=by
    rw[cb,a,E]
    have e3:(↑s:ZMod (3^(v-4)))
        =↑(iv*(s₀%3^(v-4)+3^(v-4)
         -t.val%3^(v-4))):=by
      rw[hs,P]
      exact Ă _ _
    rw[e3,E]
    have ds:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[hl,Ï,æ]
    rw[ds]
    have hn:t.val%3^(v-4)<= s₀%3^(v-4)+3^(v-4):=by
      have h:=l (t.val) h3
      have h':=l s₀ h3
      omega
    have h7:(↑(s₀%3^(v-4)+3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=↑(s₀%3^(v-4))
         -↑(t.val%3^(v-4)):=by
      rw[ÿ hn,a]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        ß _
      rw[hN,add_zero]
    rw[h7]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[P]
      exact Ă _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      Î _ g2
    rw[←mul_assoc,h1,one_mul,add_sub_cancel]
  have c0:(↑an:ZMod (3^(v-4))).val
      =(↑(s₀%3^(v-4)):ZMod (3^(v-4))).val:=
    congrArg Ě g1
  rw[n,n]at c0
  rw[z,c0,Ň]
 obtain⟨e,he,hsum⟩:=
  dX g4 g5 eb hh h4 hK (↑an:ZMod M)
 refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
 ·rw[bk]
  set S:=∑k∈A K,
      e k*(10^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9))with hS
  have h9:(↑S:ZMod M)=(↑an:ZMod M):=by
    rw[hS,à,←hsum]
    apply W rfl
    intro k _
    rw[E]
  have ej:S≡an [MOD M]:=by
    have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
      congrArg Ě h9
    rw[n,n]at c0
    rw[z,c0]
  have d0:81*S≡81*an [MOD 81*M]:=
    Nat.ModEq.mul_left' 81 ej
  have c2:m*3^v∣81*M:=by
    rw[hM,show(81:ℕ)=3^4 from by norm_num]
    have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
      ring
    rw[hA,←pow_add]
    exact í m (pow_dvd_pow 3 (by omega))
  have e6:81*S≡81*an [MOD m*3^v]:=by
    rw[z]at d0⊢
    rw[←Ó _ c2,d0,
      Ó _ c2]
  have hcast:((81*S:ℕ):ZMod (m*3^v))
      =((81*an:ℕ):ZMod (m*3^v)):=
    (P _ _ _).mpr e6
  rw[←hcast,E,u,à,
    Æ,Æ]
  apply W rfl
  intro k _
  push_cast
  ring
 ·have hc:=map_natCast (F (d m (3^v))
      (ZMod m)) (81*an)
  rw[hc,E,u,e5]
 ·have hc:=map_natCast (F (w (3^v) m)
      (ZMod (3^v))) (81*an)
  rw[hc]
  have g7:3^v∣81*3^(v-4):=by
    refine⟨3^(4-v), ?_⟩
    rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
    congr 1
    omega
  have h8:81*an≡81*s₀ [MOD 3^v]:=
    Nat.ModEq.of_dvd g7 (Nat.ModEq.mul_left' 81 e4)
  have hcast:((81*an:ℕ):ZMod (3^v))
      =((81*s₀:ℕ):ZMod (3^v)):=
    (P _ _ _).mpr h8
  rw[hcast]
  push_cast
  ring
set_option maxHeartbeats 800000 in
theorem f1 {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10)
  (ej:m.Coprime 11) (e4:m.Coprime 101)
  (de:List ℕ) (hle:de.length=le)
  (C:List ℕ) (hC:C.length=g)
  (g7:3<=g) (eb:Even g)
  (e3:m*3^(v-4)<=1+9*(K/2))
  (s₀:ℕ)
  (h0:(H (10:ZMod (3^v)) de
      +H (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+g)))
    +(10:ZMod (3^v))^le
      *(H (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(9*∑k∈A K,I (3^v) (4*K+g) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0):
  ∃e':ℕ->ℕ,(∀k,e' k<=9)
    /\m*3^v∣H 10
        (de++(((N (2*K)).map (U e')++C)
         ++((N (2*K)).map (U e')).reverse)
         ++de.reverse):=by
 classical
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have ds:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have e6:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[x]
  exact Nat.coprime_mul_iff_left.mpr ⟨cb.symm.pow_left le,ds.symm⟩
 set E:ZMod m:=H (10:ZMod m) de
    +H (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=H (10:ZMod m) C*(10:ZMod m)^(2*K)
    +9*∑k∈A K,I m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 obtain⟨e',d0,T,c2,g4,g2⟩:=
  dN c0 cb ej e4 g7 eb e3 t s₀
 refine⟨e',d0, ?_⟩
 have an:(H (10:ZMod q)
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))
    =(H (10:ZMod q) de
        +H (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(H (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈A K,
            ((9:ZMod q)*I q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(I q (4*K+g) (2*k)
               -I q (4*K+g) (2*k+1)))):=
  c9 de hle e' d0 C hC
 simp only[aB]at c2
 have e5:∑k∈A K,
    ((9:ZMod q)*I q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(I q (4*K+g) (2*k)-I q (4*K+g) (2*k+1)))
    =9*(∑k∈A K,I q (4*K+g) (2*k+1))+T:=by
  rw[ä,c2,←Æ]
 rw[e5]at an
 have g1:(H (10:ZMod m)
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (d m (3^v))
    (ZMod m)) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have h9:(F (d m (3^v)) (ZMod m))
      (9*∑k∈A K,I q (4*K+g) (2*k+1))
      =9*∑k∈A K,I m (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,aQ]
    congr 1
    apply W rfl
    intro k _
    exact aE _ _ _
  rw[h9,g4]at hcast
  rw[hcast]
  have h4:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[Î _ e6,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(H (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(9*∑k∈A K,I m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[h4]
  ring
 have en:(H (10:ZMod (3^v))
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (w (3^v) m)
    (ZMod (3^v))) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have h3:(F (w (3^v) m) (ZMod (3^v)))
      (9*∑k∈A K,I q (4*K+g) (2*k+1))
      =9*∑k∈A K,
         I (3^v) (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,aQ]
    congr 1
    apply W rfl
    intro k _
    exact aE _ _ _
  rw[h3,g2]at hcast
  rw[hcast]
  linear_combination h0
 have g6:m∣H 10
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[ai]
  exact g1
 have g5:3^v∣H 10
    (de++(((N (2*K)).map (U e')++C)
        ++((N (2*K)).map (U e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[ai]
  exact en
 exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (c0.pow_right v) g6 g5
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
set_option maxHeartbeats 800000 in
theorem f5 {n:ℕ} (h:0<tz n):10∣n:=by
 by_contra hn
 rw[bW hn]at h
 exact Č 0 h
set_option maxHeartbeats 800000 in
def gP (a b v m:ℕ):Prop:=
 v=0\/(1<=a/\b=0/\(11∣m\/101∣m))
set_option maxHeartbeats 800000 in
theorem aX {n:ℕ}:aj n-> ch n:=by
 rintro⟨P,z,hP,c2,c0,hlen,an,hσ⟩
 exact⟨P,z,hP,fun hz=>f5 (c2▸hz),c0,
  hlen,an,hσ⟩
set_option maxHeartbeats 800000 in
theorem gb (N:ℕ):
  (G 10 N).sum<=9*(G 10 N).length:=by
 have h:∀x∈G 10 N,x<=9:=fun x hx=>
  Nat.lt_succ_iff.mp (Ė (by norm_num) hx)
 have hs:=List.sum_le_card_nsmul (G 10 N) 9 h
 rwa[nsmul_eq_mul,Ũ]at hs
set_option maxHeartbeats 800000 in
theorem ek (N:ℕ):
  (G 10 N).sum<=N:=by
 have hL:∀L:List ℕ,L.sum<=H 10 L:=by
  intro L
  induction L with
  | nil=>simp[H]
  | cons a t ih=>
    rw[c]
    show a+t.sum<=a+10*H 10 t
    omega
 calc(G 10 N).sum<=H 10 (G 10 N):=hL _
  _=N:=Ć 10 N
set_option maxHeartbeats 800000 in
theorem bV (d:ℕ->ℕ) (k:ℕ):
  ((N k).map d).sum=(A k).sum d:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[Ċ,Ĥ,Á,ih,
    T]
  simp
set_option maxHeartbeats 800000 in
theorem eF (a:ℕ):¬(5:ℕ)∣2^a:=by
 have hc:y 5 2:=by norm_num
 have an:=hc.pow_right a
 exact(Nat.Prime.coprime_iff_not_dvd (by norm_num:ć 5)).mp an
set_option maxHeartbeats 800000 in
theorem iu {b:ℕ} (hb:1<=b):5^b%10=5:=by
 obtain⟨t,ht⟩:Odd (5^(b-1)):=(by norm_num:Odd (5:ℕ)).pow
 have an:5^b=10*t+5:=by
  calc 5^b=5^(b-1+1):=by congr 1;omega
    _=5^(b-1)*5:=pow_succ _ _
    _=(2*t+1)*5:=by rw[ht]
    _=10*t+5:=by ring
 rw[an]
 omega
set_option maxHeartbeats 800000 in
theorem fk {a:ℕ} (ha:2<=a):2*a<=2^a:=by
 induction a,ha using j with
 | base=>norm_num
 | succ k hk ih=>
  have hp:(2:ℕ)^(k+1)=2*2^k:=by rw[pow_succ']
  rw[hp]
  omega
set_option maxHeartbeats 800000 in
theorem ir {a:ℕ} (ha:3<=a):a<=2^(a-1):=by
 induction a,ha using j with
 | base=>norm_num
 | succ k hk ih=>
  have hp:(2:ℕ)^(k+1-1)=2*2^(k-1):=by
    rw[show k+1-1=k-1+1 from by omega,pow_succ']
  rw[hp]
  omega
set_option maxHeartbeats 800000 in
theorem i4 {a:ℕ} (ha:3<=a):9*a<=7*2^(a-1):=by
 induction a,ha using j with
 | base=>norm_num
 | succ k hk ih=>
  have hp:(2:ℕ)^(k+1-1)=2*2^(k-1):=by
    rw[show k+1-1=k-1+1 from by omega,pow_succ']
  rw[hp]
  omega
set_option maxHeartbeats 800000 in
theorem dd {b:ℕ} (hb:2<=b):18*b+1<=3*5^b:=by
 induction b,hb using j with
 | base=>norm_num
 | succ k hk ih=>
  have hp:(5:ℕ)^(k+1)=5*5^k:=by rw[pow_succ']
  rw[hp]
  omega
set_option maxHeartbeats 800000 in
theorem i6 {b:ℕ} (hb:1<=b):2*b+1<=5^b:=by
 induction b,hb using j with
 | base=>norm_num
 | succ k hk ih=>
  have hp:(5:ℕ)^(k+1)=5*5^k:=by rw[pow_succ']
  rw[hp]
  omega
set_option maxHeartbeats 800000 in
theorem cD (V s:ℕ) (an:List ℕ)
  (hl:(G 10 V).length<= s):
  H 10 ((G 10 V
      ++Q (s-(G 10 V).length) 0)++an)
    =V+10^s*H 10 an:=by
 rw[ð,ë,
  Ć]
 have hX:(G 10 V
    ++Q (s-(G 10 V).length) 0).length=s:=by
  rw[f,g]
  omega
 rw[hX]
set_option maxHeartbeats 800000 in
theorem cd (A MID:List ℕ) (hA:A≠[])
  (an:∀x∈A,x<10) (cb:A.head hA≠0)
  (c2:MID.Palindrome) (c0:∀x∈MID,x<10):
  H 10 (A++MID++A.reverse)≠0
    /\(G 10
        (H 10 (A++MID++A.reverse))).Palindrome
    /\(G 10 (H 10 (A++MID++A.reverse))).length
        =2*A.length+MID.length
    /\(G 10 (H 10 (A++MID++A.reverse))).sum
        =2*A.sum+MID.sum:=
 aH A MID hA an cb c2 c0 rfl rfl
set_option maxHeartbeats 800000 in
theorem eB {a b:ℕ} (ha:1<=a) (hb:1<=b):
  ∃P z:ℕ,P≠0/\(0<z->10∣2^a*5^b)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*5^b
    /\2^a*5^b∣P*10^z
    /\2^a*5^b∣(G 10 P).sum:=by
 set n:=2^a*5^b with hn
 have h8:10<=n:=by
  rw[hn]
  calc(10:ℕ)=2^1*5^1:=by norm_num
    _<=2^a*5^b:=
        k (pow_le_pow_right' (by norm_num) ha)
         (pow_le_pow_right' (by norm_num) hb)
 set z:=2*((ł a b+1)/2)with hz
 have h3:2∣z:=⟨(ł a b+1)/2,rfl⟩
 have eb:ł a b<=z:=by
  have:=p (ł a b+1) 2
  omega
 have h9:z<=ł a b+1:=by
  have:=p (ł a b+1) 2
  omega
 have e3:2∣n:=by
  rw[hn]
  exact dvd_mul_of_dvd_left (by simpa using pow_dvd_pow (2:ℕ) ha) _
 have hC:z+2<=n:=by
  have c0:a+1<=2^a:=Ń (by norm_num)
  have g2:b+1<=5^b:=Ń (by norm_num)
  have h6:(a+1)*(b+1)<=n:=by
    rw[hn];exact k c0 g2
  have h7:(a+1)*(b+1)=a*b+a+b+1:=by ring
  have g1:ł a b<=a*b:=Nat.max_le.mpr
    ⟨Ç a hb,ç b ha⟩
  omega
 set t:=(n-z)/2 with ht
 have e6:1<=t:=by rw[ht];omega
 have hB:2*t=n-z:=by
  obtain⟨q,hq⟩:2∣n-z:=by
    obtain⟨u,hu⟩:=e3
    obtain⟨w,hw⟩:=h3
    refine⟨u-w, ?_⟩
    rw[hu,hw,ė]
  rw[ht]
  omega
 set S:=n/2 with hS
 have g5:2*S=n:=by
  obtain⟨u,hu⟩:=e3
  rw[hS]
  omega
 have ho:S<=9*t:=by
  have hh:9*z<=8*n:=by
    have c0:2*a<=2^a:=by
      rcases Å a 2 with h | h
      · interval_cases a;norm_num
      · exact fk h
    have g6:b<=5^b:=Ŗ (Ń (by norm_num))
    have g1:ł a b<=a*b:=Nat.max_le.mpr
      ⟨Ç a hb,ç b ha⟩
    have h4:2*(a*b)<=n:=by
      rw[hn]
      calc 2*(a*b)=(2*a)*b:=by ring
        _<=2^a*5^b:=k c0 g6
    have hv:3<=n:=by
      have h2:(2:ℕ)<=2^a:=by
        calc(2:ℕ)=2^1:=by norm_num
         _<=2^a:=pow_le_pow_right' (by norm_num) ha
      have h5:(5:ℕ)<=5^b:=by
        calc(5:ℕ)=5^1:=by norm_num
         _<=5^b:=pow_le_pow_right' (by norm_num) hb
      calc 3<=2*5:=by norm_num
        _<=2^a*5^b:=k h2 h5
    omega
  rw[hS,ht]
  omega
 obtain⟨d,g7,hr,h0⟩:=
  bB (t-1) (S-min 9 S) (by
    have h1:min 9 S<=S:=ď _ _
    have h2:1<=t:=e6
    omega)
 set F:=(N (t-1)).map d with hF
 set A:=min 9 S::F with hA
 set L:=A++A.reverse with hL
 set P:=H 10 L with hP
 have an:A≠[]:=by rw[hA];exact ļ _ _
 have ej:∀x∈A,x<10:=by
  intro x hx
  rw[hA,Ē]at hx
  rcases hx with rfl | hx
  · omega
  · rw[hF,Ĉ]at hx
    obtain⟨i,_,rfl⟩:=hx
    have:=g7 i
    omega
 have g4:A.head an≠0:=by
  have hl:1<=S:=by rw[hS];omega
  have e5:A.head an=min 9 S:=rfl
  rw[e5]
  omega
 obtain⟨ds,cb,c2,d0⟩:=cd A [] an ej g4
  (List.Palindrome.of_reverse_eq (by simp)) (by simp)
 simp only[ş,ħ,ę,add_zero]
  at ds cb c2 d0
 have e4:A.length=t:=by
  rw[hA,m,hF,Ë,É]
  omega
 have en:A.sum=S:=by
  rw[hA,c,hF,bV,h0]
  have h1:min 9 S<=S:=ď _ _
  omega
 refine⟨P,z,ds, ?_,cb, ?_, ?_, ?_⟩
 ·intro _
  rw[hn]
  have h2:2∣2^a:=by simpa using pow_dvd_pow (2:ℕ) ha
  have h5:5∣5^b:=by simpa using pow_dvd_pow (5:ℕ) hb
  exact Ħ h2 h5
 ·rw[hP,hL,c2,e4]
  omega
 ·rw[hP]
  rw[hn]
  exact Nat.dvd_trans (ar eb) (dvd_mul_left (10^z) P)
 ·rw[hP,hL,d0,en,g5]
set_option maxHeartbeats 800000 in
theorem ez {b:ℕ} (hb:1<=b):
  ∃P z:ℕ,P≠0/\(0<z->10∣5^b)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=5^b
    /\5^b∣P*10^z
    /\5^b∣(G 10 P).sum:=by
 rcases Å b 2 with en | en
 ·have h8:b=1:=by omega
  subst h8
  exact⟨52125,0,by norm_num,by omega,by decide,by decide,
    by decide,by decide⟩
 ·have g1:2<=b:=en
  set n:=5^b with hn
  have e6:Odd n:=(by norm_num:Odd (5:ℕ)).pow
  set an:=(G 10 (5^b)).length with c0
  set d0:=(G 10 (5^b)).sum with g5
  have g2:an<=b:=by
    rw[c0,ĵ (by norm_num)]
    exact ō (by norm_num:(5:ℕ)<10)
      (by omega:b≠0)
  have hr:1<=an:=by
    rw[c0]
    exact İ
      (Nat.digits_ne_nil_iff_ne_zero.mpr (pow_pos (by norm_num) b).ne')
  have hV5:5^b%10=5:=iu hb
  set t:=(n-1)/2 with ht
  have hM:2*t=n-1:=by
    obtain⟨u,hu⟩:=e6
    rw[ht]
    omega
  have hN:b<=t:=by
    have:=i6 hb
    rw[ht,hn]
    omega
  set e4:=(3*n-1)/2 with cb
  have hB:d0<=e4:=by
    have h1:d0<=9*an:=by
      rw[g5,c0]
      exact gb _
    have hC:18*b+1<=3*5^b:=dd g1
    rw[cb,hn]
    omega
  obtain⟨d,hh,hK,hl⟩:=
    bB (t-b) (e4-d0) (by
      have hE:9*b+4<=3*n:=by
        rw[hn]
        have:=dd g1
        omega
      rw[ht,cb]
      omega)
  set F:=(N (t-b)).map d with hF
  set ds:=G 10 (5^b/10)with ho
  have e3:G 10 (5^b)=5^b%10::ds:=
    ñ (by norm_num) (pow_pos (by norm_num) b)
  have hv:ds.length=an-1:=by
    have h9:=congrArg Ů e3
    rw[m,←c0]at h9
    omega
  have hz:(G 10 (5^b)).sum=5^b%10+ds.sum:=by
    rw[e3,c]
  set W:=(ds++Q (b-an) 0)++F with hW
  set A:=5^b%10::W with hA
  set L:=A++[1]++A.reverse with hL
  set P:=H 10 L with hP
  have h0:A=(G 10 (5^b)
      ++Q (b-an) 0)++F:=by
    rw[hA,e3,hW]
    simp only[Ð,Ď]
  have eb:A≠[]:=by rw[hA];exact ļ _ _
  have g7:∀x∈A,x<10:=by
    intro x hx
    rw[hA,Ē]at hx
    rcases hx with rfl | hx
    · exact l _ (by norm_num)
    · rw[hW,ò]at hx
      rcases hx with hx | hx
      · rw[ò]at hx
        rcases hx with hx | hx
        ·rw[ho]at hx
         exact Ė (by norm_num) hx
        ·rw[ĉ]at hx
         rcases hx with⟨_,rfl⟩
         norm_num
      · rw[hF,Ĉ]at hx
        obtain⟨i,_,rfl⟩:=hx
        have:=hh i
        omega
  have h6:A.head eb≠0:=by
    show 5^b%10≠0
    rw[hV5]
    norm_num
  obtain⟨h7,g4,e5,ej⟩:=cd A [1] eb g7 h6
    (List.Palindrome.of_reverse_eq (by simp))
    (by intro x hx;rw[Ô]at hx;subst hx;norm_num)
  simp only[È,ì]
    at e5 ej
  have c2:A.length=t:=by
    rw[hA,m,hW,f,f,
      g,hF,Ë,É]
    omega
  have h3:A.sum=e4:=by
    rw[hA,c,hW,Á,Á,
      â,nsmul_eq_mul,mul_zero,add_zero,hF,
      bV,hl]
    omega
  have h4:P=5^b+10^b*H 10 F
      +10^t*H 10 ([1]++A.reverse):=by
    rw[hP,hL,ð,ð,c2,
      Ĝ,f,c2,
      È,h0,c0,
      cD (5^b) b F g2,
      Ý,Þ,pow_succ']
    ring
  have g6:5^b∣P:=by
    rw[h4]
    apply Ü
    · apply Ü
      · exact dvd_refl _
      · exact dvd_mul_of_dvd_left
         (by simpa using@ar 0 b b (by omega))
         _
    · exact dvd_mul_of_dvd_left
        (by simpa using@ar 0 b t (by omega))
        _
  have h5:(G 10 P).sum=3*n:=by
    rw[hP,hL,ej,h3,cb]
    obtain⟨u,hu⟩:=e6
    omega
  refine⟨P,0,h7,by omega,g4, ?_, ?_, ?_⟩
  · rw[hP,hL,e5,c2]
    omega
  · simpa using g6
  · rw[h5,hn]
    exact dvd_mul_of_dvd_right (dvd_refl n) 3
set_option maxHeartbeats 800000 in
theorem eA {a:ℕ} (ha:1<=a):
  ∃P z:ℕ,P≠0/\(0<z->10∣2^a)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a
    /\2^a∣P*10^z
    /\2^a∣(G 10 P).sum:=by
 rcases Å a 3 with ej | ej
 ·interval_cases a
  · exact⟨22,0,by norm_num,by omega,by decide,by decide,
      by decide,by decide⟩
  · exact⟨4004,0,by norm_num,by omega,by decide,by decide,
      by decide,by decide⟩
 ·have en:3<=a:=ej
  set n:=2^a with hn
  set an:=(G 10 (2^a)).length with c0
  set e6:=(G 10 (2^a)).sum with g2
  have g1:an<=a:=by
    rw[c0,ĵ (by norm_num)]
    exact ō (by norm_num:(2:ℕ)<10)
      (by omega:a≠0)
  have hl:1<=an:=by
    rw[c0]
    exact İ
      (Nat.digits_ne_nil_iff_ne_zero.mpr (pow_pos (by norm_num) a).ne')
  have hV2:2^a%10≠0:=by
    intro h5
    have h3:(10:ℕ)∣2^a:=M h5
    exact eF a
      (dvd_trans (by norm_num:(5:ℕ)∣10) h3)
  set t:=2^(a-1)with ht
  have hz:2*t=n:=by
    rw[ht,hn,←pow_succ']
    congr 1
    omega
  have hE:a<=t:=by rw[ht];exact ir en
  have hu:e6<=2^a:=by
    rw[g2]
    exact ek (2^a)
  obtain⟨d,h8,hC,h9⟩:=
    bB (t-a) (2^a-e6) (by
      have hB:9*a<=7*2^(a-1):=i4 en
      have hv:2^a=2*2^(a-1):=by
        rw[←pow_succ']
        congr 1
        omega
      rw[ht]
      omega)
  set F:=(N (t-a)).map d with hF
  set ds:=G 10 (2^a/10)with hh
  have c2:G 10 (2^a)=2^a%10::ds:=
    ñ (by norm_num) (pow_pos (by norm_num) a)
  have ho:ds.length=an-1:=by
    have h7:=congrArg Ů c2
    rw[m,←c0]at h7
    omega
  have hr:(G 10 (2^a)).sum=2^a%10+ds.sum:=by
    rw[c2,c]
  set W:=(ds++Q (a-an) 0)++F with hW
  set A:=2^a%10::W with hA
  set L:=A++A.reverse with hL
  set P:=H 10 L with hP
  have g6:A=(G 10 (2^a)
      ++Q (a-an) 0)++F:=by
    rw[hA,c2,hW]
    simp only[Ð,Ď]
  have e4:A≠[]:=by rw[hA];exact ļ _ _
  have g5:∀x∈A,x<10:=by
    intro x hx
    rw[hA,Ē]at hx
    rcases hx with rfl | hx
    · exact l _ (by norm_num)
    · rw[hW,ò]at hx
      rcases hx with hx | hx
      · rw[ò]at hx
        rcases hx with hx | hx
        ·rw[hh]at hx
         exact Ė (by norm_num) hx
        ·rw[ĉ]at hx
         rcases hx with⟨_,rfl⟩
         norm_num
      · rw[hF,Ĉ]at hx
        obtain⟨i,_,rfl⟩:=hx
        have:=h8 i
        omega
  have h6:A.head e4≠0:=by
    show 2^a%10≠0
    exact hV2
  obtain⟨eb,e3,d0,e5⟩:=cd A [] e4 g5 h6
    (List.Palindrome.of_reverse_eq (by simp)) (by simp)
  simp only[ş,ħ,ę,add_zero]
    at eb e3 d0 e5
  have cb:A.length=t:=by
    rw[hA,m,hW,f,f,
      g,hF,Ë,É]
    omega
  have g7:A.sum=2^a:=by
    rw[hA,c,hW,Á,Á,
      â,nsmul_eq_mul,mul_zero,add_zero,hF,
      bV,h9]
    omega
  have h0:P=2^a+10^a*H 10 F
      +10^t*H 10 A.reverse:=by
    rw[hP,hL,ð,cb,g6,c0,
      cD (2^a) a F g1]
  have g4:2^a∣P:=by
    rw[h0]
    apply Ü
    · apply Ü
      · exact dvd_refl _
      · exact dvd_mul_of_dvd_left
         (by simpa using@ar a 0 a (by omega))
         _
    · exact dvd_mul_of_dvd_left
        (by simpa using@ar a 0 t (by omega))
        _
  have h4:(G 10 P).sum=2^(a+1):=by
    rw[hP,hL,e5,g7,pow_succ']
  refine⟨P,0,eb,by omega,e3, ?_, ?_, ?_⟩
  · rw[hP,hL,d0,cb]
    omega
  · simpa using g4
  · rw[h4,hn]
    exact pow_dvd_pow 2 (by omega)
set_option maxHeartbeats 800000 in
theorem fq (a b:ℕ):
  ∃P z:ℕ,P≠0/\(0<z->10∣2^a*5^b)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*5^b
    /\2^a*5^b∣P*10^z
    /\2^a*5^b∣(G 10 P).sum:=by
 rcases K a with ha | ha
 ·rcases K b with hb | hb
  · subst ha;subst hb
    exact⟨1,0,by norm_num,by omega,by decide,by decide,
      by decide,by decide⟩
  · subst ha
    simp only[pow_zero,one_mul]
    exact ez hb
 ·rcases K b with hb | hb
  · subst hb
    simp only[pow_zero,mul_one]
    exact eA ha
  · exact eB ha hb
set_option maxHeartbeats 800000 in
theorem bF (F:List ℕ) (c:ℕ):
  (F++[c]++F.reverse).Palindrome:=by
 apply List.Palindrome.of_reverse_eq
 rw[Â,Â,ù,
  Í,←Ð]
set_option maxHeartbeats 800000 in
theorem gC {b m:ℕ} (hb:1<=b) (jK:1<= m)
  (c2:m.Coprime 30)
  (hB:72*b+72*((m-1)/9+1)+81<=8*(5^b)*m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣5^b*m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=5^b*m
    /\5^b*m∣P*10^z
    /\5^b*m∣(G 10 P).sum:=by
 classical
 set n:=5^b*m with hn
 have:NeZero m:=⟨by omega⟩
 have iz:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have hE:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have iv:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 set K:=2*((m-1)/9+1)with hK
 obtain⟨D,_hDpal,ht,e4,hN,hu,_hD3v,_hDσ,g5,
  hlenD⟩:=aJ (a':=0) (b':=b) (q:=2) (s₁:=b)
    (t:=0) (by norm_num) (by norm_num) (V rfl)
    (le_of_eq (Ľ (Ú b)))
 set an:=D.length with ds
 have hF:a7 0 b 2=0:=by
  have h:=g5
  norm_num at h
  exact h
 have jC:an
    =2*((G 10 (9*5^b)).length+b):=by
  have h:=hlenD
  rw[hF]at h
  norm_num at h⊢
  omega
 have jz:(G 10 (9*5^b)).length<=b+2:=by
  have h8:(9*5^b:ℕ)≠0:=by positivity
  have hV:=Ø 10 (9*5^b)
    (by norm_num) h8
  have ih:10*(9*5^b)<10^(b+2):=by
    have h1:(5:ℕ)^b<=10^b:=
      Ö (by norm_num) _
    calc 10*(9*5^b)=90*5^b:=by ring
      _<=90*10^b:=À 90 h1
      _<100*10^b:=by omega
      _=10^(b+2):=by ring
  have hpow:10^((G 10 (9*5^b)).length)
      <10^(b+2):=lt_of_le_of_lt hV ih
  have:=(ê (by norm_num:1<10)).mp hpow
  omega
 have jA:an<=4*b+4:=by omega
 have hh:Odd n:=by
  have jt:Odd m:=by
    have h2:¬(2:ℕ)∣m:=
      (Nat.prime_two.coprime_iff_not_dvd).mp iv.symm
    rw[←ú]
    rintro⟨c',hc'⟩
    exact h2 ⟨c',by omega⟩
  rw[hn]
  exact((by decide:Odd (5:ℕ)).pow).mul jt
 have e3:0<n:=by rw[hn];positivity
 have jI:72*b+72*((m-1)/9+1)+81<=8*n:=by
  rw[hn,←ö]
  exact hB
 have jE:36*K=72*((m-1)/9+1):=by rw[hK];ring
 have jG:18*an+36*K<=8*n-9:=by omega
 set base:=2*D.sum+18*K with jB
 set g:=n-(2*an+4*K)with hg
 have jF:n<=9*g+1:=by omega
 have hX:3<=g:=by omega
 have d0:Odd g:=by
  obtain⟨w,hw⟩:=hh
  refine⟨w-(an+2*K), ?_⟩
  rw[hg]
  omega
 set jw:=(base+n-1)/n with e6
 set c0:=n*jw with cb
 have jx:base<=c0:=by
  have en:=p (base+n-1) n
  have e5:(base+n-1)%n<n:=l _ e3
  rw[cb,e6]
  omega
 have jy:c0-base<=n-1:=by
  have en:=p (base+n-1) n
  have e5:(base+n-1)%n<n:=l _ e3
  rw[cb,e6]
  omega
 set v:=c0-base with hv
 have jH:v<=9*g:=by omega
 set R:=min (v/2) (9*(g/2))with hR
 set c:=v-2*R with hc
 have jD:2*R+c=v:=by
  have:R<=v/2:=Š _ _
  omega
 have jJ:c<=9:=by
  obtain⟨w,hw⟩:=d0
  rcases min_choice (v/2) (9*(g/2))with hU | hU
  · omega
  · omega
 have hA:R<=9*(g/2):=ď _ _
 obtain⟨F,h3,ej,h4⟩:=
  aY (g/2) R hA
 set C:=F++[c]++F.reverse with hC
 have h0:C.Palindrome:=bF F c
 have ho:∀x∈C,x<10:=by
  intro x hx
  rw[hC]at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · have:=ej x hx
      omega
    · rw[Ô]at hx
      omega
  · have:=ej x (List.mem_reverse.mp hx)
    omega
 have eb:C.length=g:=by
  obtain⟨w,hw⟩:=d0
  rw[hC,f,f,h3,
    È,r]
  omega
 have hr:C.sum=v:=by
  rw[hC,Á,Á,Ñ,
    h4,ì]
  omega
 have h5:m*3^(0-4)<=1+9*(K/2):=by
  have hS:K/2=(m-1)/9+1:=by
    rw[hK]
    exact á _ (by norm_num:0<2)
  have en:=p (m-1) 9
  have e5:(m-1)%9<9:=l _ (by norm_num)
  have hM:0-4=0:=rfl
  rw[hM,pow_zero,mul_one,hS]
  omega
 obtain⟨s₀,jv⟩:=bo (le:=an) (K:=K) (g:=g) D C
 obtain⟨e',g1,h9⟩:=
  cj (v:=0) (le:=an) (K:=K) (g:=g)
    iz hE D ds.symm C eb hX d0 h5 s₀ jv
 set MID:=(N (2*K)).map (U e')++C
    ++((N (2*K)).map (U e')).reverse with hMID
 have g4:MID.Palindrome:=b7 e' C h0
 have g6:∀x∈MID,x<10:=b6 e' g1 C ho
 have g2:MID.length=4*K+g:=by
  rw[hMID,f,f,
    r,Ë,É,eb]
  ring
 have g7:MID.sum=18*K+C.sum:=b8 e' g1 C
 obtain⟨hT,h7,h6,hz⟩:=aH D MID
  e4 ht (hN e4) g4 g6 rfl rfl
 have hl:2^0*5^b∣H 10
    (D++MID++D.reverse):=
  bn (le:=an) ds.symm hu (by omega)
 set P:=H 10 (D++MID++D.reverse)with hP
 have jr:3^0*m∣P:=by simpa using h9
 have ju:n∣P:=by
  have h:=bf (a:=0) (b:=b) (v:=0) (m:=m)
    (z:=0) (a':=0) (b':=b) (P:=P) hl jr
    (by omega) (by omega) c2
  have h':5^b*m∣P:=by simpa using h
  rw[hn]
  exact h'
 have hσ:(G 10 P).sum=c0:=by
  rw[hz,g7,hr]
  omega
 refine⟨P,0,hT,fun h=>(Č 0 h).elim,h7,
  ?_, ?_, ?_⟩
 ·rw[h6,g2]
  omega
 ·simpa using ju
 ·rw[hσ,cb]
  rw[hn]
  exact dvd_mul_right _ _
set_option maxHeartbeats 800000 in
theorem gD {a b m:ℕ} (ha:1<=a) (hb:1<=b)
  (jS:1<= m) (d0:m.Coprime 30)
  (hB:9*(a+b+2)+72*((m-1)/9+1)+63
    <=8*(2^a)*(5^b)*m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*5^b*m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*5^b*m
    /\2^a*5^b*m∣P*10^z
    /\2^a*5^b*m∣(G 10 P).sum:=by
 classical
 set z:=a+b+1+(a+b)%2 with hz
 set n:=2^a*5^b*m with hn
 have:NeZero m:=⟨by omega⟩
 have jy:m.Coprime 3:=d0.coprime_dvd_right (by norm_num)
 have hX:m.Coprime 10:=d0.coprime_dvd_right (by norm_num)
 set K:=2*((m-1)/9+1)with hK
 have hA:Odd z:=by
  refine⟨(a+b+1)/2, ?_⟩
  rw[hz]
  omega
 have jP:a<z:=by rw[hz];omega
 have jQ:b<z:=by rw[hz];omega
 have jG:0<z:=by omega
 have hE:10∣2^a*5^b*m:=by
  have ds:2^a=2*2^(a-1):=by
    rw[←î,Ì,
      Ã (by omega:1<=a)]
  have jr:5^b=5*5^(b-1):=by
    rw[←î,Ì,
      Ã (by omega:1<=b)]
  rw[ds,jr]
  exact⟨2^(a-1)*5^(b-1)*m,by ring⟩
 have h6:Even n:=by
  have ds:2^a=2*2^(a-1):=by
    rw[←î,Ì,
      Ã (by omega:1<=a)]
  refine⟨2^(a-1)*5^b*m, ?_⟩
  rw[hn,ds]
  ring
 have jT:z<=n:=by
  have h1:a+1<=2^a:=by
    refine j (by norm_num) ?_ a ha
    intro k _ ih
    have e:2^(k+1)=2*2^k:=by ring
    rw[e]
    omega
  have h2:b+1<=5^b:=by
    refine j (by norm_num) ?_ b hb
    intro k _ ih
    have e:5^(k+1)=5*5^k:=by ring
    rw[e]
    omega
  have h3:2^a+5^b<=2^a*5^b:=
    Nat.add_le_mul (by omega) (by omega)
  have h4:2^a*5^b<=n:=by
    rw[hn]
    exact Ç _ (by omega)
  omega
 have h7:Odd (n-z):=by
  obtain⟨an,jO⟩:=h6
  obtain⟨az,jJ⟩:=hA
  refine⟨an-az-1, ?_⟩
  omega
 obtain⟨D,_hDpal,hS,e6,jt,hT,_hD3v,_hDσ,g7,
  hlenD⟩:=aJ (a':=0) (b':=0) (q:=2) (s₁:=0)
    (t:=0) (by norm_num) (by norm_num) (V rfl)
    (le_of_eq (Ľ (Ú 0)))
 set c0:=D.length with e3
 have iv:a7 0 0 2=0:=by
  have h:=g7
  norm_num at h
  exact h
 have hu:c0=2:=by
  have h:=hlenD
  rw[iv]at h
  norm_num at h⊢
  omega
 have jN:9*(a+b+2)+72*((m-1)/9+1)+63
    <=8*n:=by
  rw[hn,←ö,←ö]
  exact hB
 have jI:36*K=72*((m-1)/9+1):=by rw[hK];ring
 have jL:9*z+18*c0+36*K<=8*n-9:=by
  rw[hu]
  omega
 set base:=2*D.sum+18*K with jF
 set g:=(n-z)-(2*c0+4*K)with hg
 have jK:n<=9*g+1:=by omega
 have jx:3<=g:=by omega
 have e4:Odd g:=by
  obtain⟨w,hw⟩:=h7
  refine⟨w-(c0+2*K), ?_⟩
  rw[hg]
  omega
 have e5:0<n:=by rw[hn];positivity
 set jC:=(base+n-1)/n with ej
 set c2:=n*jC with cb
 have jD:base<=c2:=by
  have g2:=p (base+n-1) n
  have eb:(base+n-1)%n<n:=l _ e5
  rw[cb,ej]
  omega
 have jE:c2-base<=n-1:=by
  have g2:=p (base+n-1) n
  have eb:(base+n-1)%n<n:=l _ e5
  rw[cb,ej]
  omega
 set v:=c2-base with hv
 have jM:v<=9*g:=by omega
 set R:=min (v/2) (9*(g/2))with hR
 set c:=v-2*R with hc
 have jH:2*R+c=v:=by
  have:R<=v/2:=Š _ _
  omega
 have jR:c<=9:=by
  obtain⟨w,hw⟩:=e4
  rcases min_choice (v/2) (9*(g/2))with jw | jw
  · omega
  · omega
 have hV:R<=9*(g/2):=ď _ _
 obtain⟨F,h9,g1,hh⟩:=
  aY (g/2) R hV
 set C:=F++[c]++F.reverse with hC
 have h8:C.Palindrome:=bF F c
 have hM:∀x∈C,x<10:=by
  intro x hx
  rw[hC]at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · have:=g1 x hx
      omega
    · rw[Ô]at hx
      omega
  · have:=g1 x (List.mem_reverse.mp hx)
    omega
 have en:C.length=g:=by
  rw[hC,f,f,h9,
    È,r]
  omega
 have hN:C.sum=v:=by
  rw[hC,Á,Á,Ñ,
    hh,ì]
  omega
 have hl:m*3^(0-4)<=1+9*(K/2):=by
  have ju:K/2=(m-1)/9+1:=by
    rw[hK]
    exact á _ (by norm_num:0<2)
  have g2:=p (m-1) 9
  have eb:(m-1)%9<9:=l _ (by norm_num)
  have iz:0-4=0:=rfl
  rw[iz,pow_zero,mul_one,ju]
  omega
 obtain⟨s₀,jB⟩:=bo (le:=c0) (K:=K) (g:=g) D C
 obtain⟨e',g4,ht⟩:=
  cj (v:=0) (le:=c0) (K:=K) (g:=g)
    jy hX D e3.symm C en jx e4 hl s₀ jB
 set MID:=(N (2*K)).map (U e')++C
    ++((N (2*K)).map (U e')).reverse with hMID
 have g6:MID.Palindrome:=b7 e' C h8
 have h0:∀x∈MID,x<10:=b6 e' g4 C hM
 have g5:MID.length=4*K+g:=by
  rw[hMID,f,f,
    r,Ë,É,en]
  ring
 have h5:MID.sum=18*K+C.sum:=b8 e' g4 C
 obtain⟨jv,hr,ho,hU⟩:=aH D MID
  e6 hS (jt e6) g6 h0 rfl rfl
 have hF:2^0*5^0∣H 10
    (D++MID++D.reverse):=
  bn (le:=c0) e3.symm hT (by omega)
 set P:=H 10 (D++MID++D.reverse)with hP
 have jz:3^0*m∣P:=by simpa using ht
 have jA:n∣P*10^z:=by
  have h:=bf (a:=a) (b:=b) (v:=0) (m:=m)
    (z:=z) (a':=0) (b':=0) (P:=P) hF jz
    (by omega) (by omega) d0
  have h':2^a*5^b*m∣P*10^z:=by simpa using h
  rw[hn]
  exact h'
 have hσ:(G 10 P).sum=c2:=by
  rw[hU,h5,hN]
  omega
 refine⟨P,z,jv,fun _=>hE,hr, ?_, ?_, ?_⟩
 ·rw[ho,g5]
  omega
 ·rwa[hn]at jA
 ·rw[hσ,cb,hn]
  exact dvd_mul_right _ _
set_option maxHeartbeats 800000 in
theorem c7 {a m:ℕ} (ha:1<=a) (jL:1<= m)
  (d0:m.Coprime 30)
  (hS:m.Coprime 11) (ht:m.Coprime 101)
  (hB:72*a+72*((m-1)/9+1)+81<=8*(2^a)*m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=2^a*m
    /\2^a*m∣P*10^z
    /\2^a*m∣(G 10 P).sum:=by
 classical
 set n:=2^a*m with hn
 have:NeZero m:=⟨by omega⟩
 have jv:m.Coprime 3:=d0.coprime_dvd_right (by norm_num)
 have hN:m.Coprime 10:=d0.coprime_dvd_right (by norm_num)
 set K:=2*((m-1)/9+1)with hK
 obtain⟨D,_hDpal,hE,e5,hX,hF,_hD3v,_hDσ,g7,
  hlenD⟩:=aJ (a':=a) (b':=0) (q:=2) (s₁:=a)
    (t:=0) (by norm_num) (by norm_num) (B rfl)
    (le_of_eq (ċ (Ú a)))
 set an:=D.length with ds
 have hT:a7 a 0 2=0:=by
  have h:=g7
  norm_num at h
  exact h
 have jE:an
    =2*((G 10 (9*2^a)).length+a):=by
  have h:=hlenD
  rw[hT]at h
  norm_num at h⊢
  omega
 have jC:(G 10 (9*2^a)).length<=a+2:=by
  have hl:(9*2^a:ℕ)≠0:=by positivity
  have iz:=Ø 10 (9*2^a)
    (by norm_num) hl
  have ju:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=
      Ö (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=À 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((G 10 (9*2^a)).length)
      <10^(a+2):=lt_of_le_of_lt iz ju
  have:=(ê (by norm_num:1<10)).mp hpow
  omega
 have jD:an<=4*a+4:=by omega
 have e3:Even n:=by
  have hV:2^a=2*2^(a-1):=by
    rw[←î,Ì,
      Ã (by omega:1<=a)]
  refine⟨2^(a-1)*m, ?_⟩
  rw[hn,hV]
  ring
 have e4:0<n:=by rw[hn];positivity
 have jK:72*a+72*((m-1)/9+1)+81<=8*n:=by
  rw[hn,←ö]
  exact hB
 have jF:36*K=72*((m-1)/9+1):=by rw[hK];ring
 have jH:18*an+36*K<=8*n-9:=by omega
 set base:=2*D.sum+18*K with ho
 set g:=n-(2*an+4*K)with hg
 have jG:n<=9*g+1:=by omega
 have jt:3<=g:=by omega
 have cb:Even g:=by
  obtain⟨w,hw⟩:=e3
  refine⟨w-(an+2*K), ?_⟩
  rw[hg]
  omega
 set g4:=(base+n-1)/n with eb
 set c0:=n*g4 with c2
 have jA:base<=c0:=by
  have g1:=p (base+n-1) n
  have e6:(base+n-1)%n<n:=l _ e4
  rw[c2,eb]
  omega
 have jB:c0-base<=n-1:=by
  have g1:=p (base+n-1) n
  have e6:(base+n-1)%n<n:=l _ e4
  rw[c2,eb]
  omega
 set v:=c0-base with hv
 have jI:v<=9*g:=by omega
 have jz:Even v:=by
  have h0:Even c0:=by
    obtain⟨w,hw⟩:=e3
    refine⟨w*g4, ?_⟩
    rw[c2,hw]
    ring
  have jr:Even base:=by
    refine⟨D.sum+9*K, ?_⟩
    rw[ho]
    omega
  obtain⟨x,hx⟩:=h0
  obtain⟨y,hy⟩:=jr
  refine⟨x-y, ?_⟩
  rw[hv]
  omega
 set R:=v/2 with hR
 have jJ:2*R=v:=by
  obtain⟨w,hw⟩:=jz
  omega
 obtain⟨F,h6,en,h7⟩:=
  aY (g/2) R (by
    obtain⟨w,hw⟩:=cb
    omega)
 set C:=F++F.reverse with hC
 have h5:C.Palindrome:=by
  rw[hC]
  exact List.Palindrome.append_reverse F
 have hz:∀x∈C,x<10:=by
  intro x hx
  rw[hC]at hx
  rcases List.mem_append.mp hx with hx | hx
  · have:=en x hx
    omega
  · have:=en x (List.mem_reverse.mp hx)
    omega
 have ej:C.length=g:=by
  rw[hC,f,h6,r]
  obtain⟨w,hw⟩:=cb
  omega
 have hA:C.sum=v:=by
  rw[hC,Á,Ñ,h7]
  omega
 have h8:m*3^(0-4)<=1+9*(K/2):=by
  have ih:K/2=(m-1)/9+1:=by
    rw[hK]
    exact á _ (by norm_num:0<2)
  have g1:=p (m-1) 9
  have e6:(m-1)%9<9:=l _ (by norm_num)
  have hU:0-4=0:=rfl
  rw[hU,pow_zero,mul_one,ih]
  omega
 obtain⟨s₀,jy⟩:=bo (le:=an) (K:=K) (g:=g) D C
 obtain⟨e',g2,hr⟩:=
  f1 (v:=0) (le:=an) (K:=K) (g:=g)
    jv hN hS ht D ds.symm C ej jt cb h8 s₀ jy
 set MID:=(N (2*K)).map (U e')++C
    ++((N (2*K)).map (U e')).reverse with hMID
 have g6:MID.Palindrome:=b7 e' C h5
 have h3:∀x∈MID,x<10:=b6 e' g2 C hz
 have g5:MID.length=4*K+g:=by
  rw[hMID,f,f,
    r,Ë,É,ej]
  ring
 have h4:MID.sum=18*K+C.sum:=b8 e' g2 C
 obtain⟨iv,hh,h9,hM⟩:=aH D MID
  e5 hE (hX e5) g6 h3 rfl rfl
 have hu:2^a*5^0∣H 10
    (D++MID++D.reverse):=
  bn (le:=an) ds.symm hF (by omega)
 set P:=H 10 (D++MID++D.reverse)with hP
 have jw:3^0*m∣P:=by simpa using hr
 have jx:n∣P:=by
  have h:=bf (a:=a) (b:=0) (v:=0) (m:=m)
    (z:=0) (a':=a) (b':=0) (P:=P) hu jw
    (by omega) (by omega) d0
  have h':2^a*m∣P:=by simpa using h
  rw[hn]
  exact h'
 have hσ:(G 10 P).sum=c0:=by
  rw[hM,h4,hA]
  omega
 refine⟨P,0,iv,fun h=>(Č 0 h).elim,hh,
  ?_, ?_, ?_⟩
 ·rw[h9,g5]
  omega
 ·simpa using jx
 ·rw[hσ,c2]
  rw[hn]
  exact dvd_mul_right _ _
set_option maxHeartbeats 800000 in
theorem fX {m:ℕ} (iv:1<= m) (c0:m.Coprime 30)
  (hU:m%9=1) (hX:55<= m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=m
    /\m∣P*10^z
    /\m∣(G 10 P).sum:=by
 classical
 have:NeZero m:=⟨by omega⟩
 have hB:m.Coprime 3:=c0.coprime_dvd_right (by norm_num)
 have hl:m.Coprime 10:=c0.coprime_dvd_right (by norm_num)
 have hA:m.Coprime 2:=c0.coprime_dvd_right (by norm_num)
 have hq:m-1=9*(m/9):=by
  have ih:=p m 9
  omega
 set K:=2*(m/9)with hK
 have hS:18*K=4*(m-1):=by
  rw[hK]
  omega
 obtain⟨D,_hDpal,h6,d0,hr,_hD25,_hD3v,h8,eb,
  hlenD⟩:=aJ (a':=0) (b':=0) (q:=2) (s₁:=0)
    (t:=0) (by norm_num) (by norm_num) (V rfl)
    (le_of_eq (Ľ (Ú 0)))
 set an:=D.length with g1
 have hn:a7 0 0 2=0:=by
  have h:=eb
  norm_num at h
  exact h
 have hN:an=2:=by
  have h:=hlenD
  rw[hn]at h
  norm_num at h⊢
  omega
 have cb:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (Nat.prime_two.coprime_iff_not_dvd).mp hA.symm
  rw[←ú]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 set g:=m-(2*an+4*K)with hg
 have hz:3<=g:=by omega
 have c2:Odd g:=by
  obtain⟨w,hw⟩:=cb
  refine⟨w-(an+2*K), ?_⟩
  rw[hg]
  omega
 set v:=m-32 with hv
 have hV:v<=9*g:=by omega
 set R:=(v-5)/2 with hR
 set c:=5 with hc
 have hT:2*R+c=v:=by
  obtain⟨w,hw⟩:=cb
  omega
 have hh:R<=9*(g/2):=by
  obtain⟨w,hw⟩:=c2
  omega
 obtain⟨F,g4,e3,g5⟩:=
  aY (g/2) R hh
 set C:=F++[c]++F.reverse with hC
 have g2:C.Palindrome:=bF F c
 have h4:∀x∈C,x<10:=by
  intro x hx
  rw[hC]at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · have:=e3 x hx
      omega
    · rw[Ô]at hx
      omega
  · have:=e3 x (List.mem_reverse.mp hx)
    omega
 have ds:C.length=g:=by
  rw[hC,f,f,g4,
    È,r]
  omega
 have h5:C.sum=v:=by
  rw[hC,Á,Á,Ñ,
    g5,ì]
  omega
 have g6:m*3^(0-4)<=1+9*(K/2):=by
  have ht:K/2=m/9:=by
    rw[hK]
    exact á _ (by norm_num:0<2)
  have ho:0-4=0:=rfl
  rw[ho,pow_zero,mul_one,ht]
  omega
 obtain⟨s₀,hF⟩:=bo (le:=an) (K:=K) (g:=g) D C
 obtain⟨e',e4,h3⟩:=
  cj (v:=0) (le:=an) (K:=K) (g:=g)
    hB hl D g1.symm C ds hz c2 g6 s₀ hF
 set MID:=(N (2*K)).map (U e')++C
    ++((N (2*K)).map (U e')).reverse with hMID
 have e6:MID.Palindrome:=b7 e' C g2
 have ej:∀x∈MID,x<10:=b6 e' e4 C h4
 have e5:MID.length=4*K+g:=by
  rw[hMID,f,f,
    r,Ë,É,ds]
  ring
 have en:MID.sum=18*K+C.sum:=b8 e' e4 C
 obtain⟨hu,h0,g7,h9⟩:=aH D MID
  d0 h6 (hr d0) e6 ej rfl rfl
 set P:=H 10 (D++MID++D.reverse)with hP
 have hE:m∣P:=by simpa using h3
 have hM:a2 0 0 2=1:=by decide
 have h7:D.sum=18:=by rw[h8,hM];norm_num
 have hσ:(G 10 P).sum=5*m:=by
  rw[h9,en,h5,h7,hv]
  omega
 refine⟨P,0,hu,fun h=>(Č 0 h).elim,h0,
  ?_, ?_, ?_⟩
 ·rw[g7,e5]
  omega
 ·simpa using hE
 ·rw[hσ]
  exact⟨5,by ring⟩
variable {m:ℕ} [NeZero m]
variable {M:ℕ} [NeZero M]
set_option maxHeartbeats 800000 in
def a1 (s e:ℕ->ℕ) (i:ℕ):ℕ:=
 if i%2=0 then e (i/2)else s (i/2)-e (i/2)
set_option maxHeartbeats 800000 in
theorem cO (s e:ℕ->ℕ) (k:ℕ):
  a1 s e (2*k)=e k:=by
 unfold a1
 rw[show(2*k)%2=0 by omega,show(2*k)/2=k by omega]
 simp
set_option maxHeartbeats 800000 in
theorem cS (s e:ℕ->ℕ) (k:ℕ):
  a1 s e (2*k+1)=s k-e k:=by
 unfold a1
 rw[show(2*k+1)%2=1 by omega,
  show(2*k+1)/2=k by omega]
 simp
set_option maxHeartbeats 800000 in
theorem gp {S:D (ZMod m)} {a b:ℕ} {w₁ w₂:ZMod m}
  {c:ℕ}
  (ha:w₁=(a:ZMod m)) (hb:w₂=(b:ZMod m))
  (eb:C (C a b) m=1) (en:(0:ZMod m)∈S):
  min (S.card+c) m<=(S+Y w₁ c+Y w₂ c).card:=by
 set an:=S+Y w₁ c with e4
 set c0:=an+Y w₂ c with d0
 have e3:S⊆an:=bw (aR w₁ c)
 have ds:an⊆c0:=bw (aR w₂ c)
 by_cases cb:S.card+c<=an.card
 ·calc min (S.card+c) m<=S.card+c:=min_le_left _ _
    _<=c0.card:=le_trans cb (ï ds)
 ·push_neg at cb
  have e6:(S+Y w₁ c).card<S.card+c:=by rwa[e4]at cb
  have g2:an+{w₁}=an:=by
    rw[e4]
    exact bH e6
  by_cases c2:an.card+c<=c0.card
  · have hs:S.card<=an.card:=ï e3
    calc min (S.card+c) m<=S.card+c:=min_le_left _ _
      _<=an.card+c:=by omega
      _<=c0.card:=c2
  · push_neg at c2
    have e5:(an+Y w₂ c).card<an.card+c:=by
      rwa[d0]at c2
    have g4:c0+{w₂}=c0:=by
      rw[d0]
      exact bH e5
    have ej:c0+{w₁}=c0:=by
      rw[d0,cZ,g2]
    have g1:c0.Nonempty:=⟨0,ds (e3 en)⟩
    have hu:c0=Ò:=
      cA g1 (dr ej g4 ha hb eb)
    rw[hu,ĸ,Ĺ]
    exact min_le_right _ _
set_option maxHeartbeats 800000 in
theorem eu (w:ℕ->ZMod m) (c:ℕ->ℕ) (r:ℕ):
  (0:ZMod m)∈∑i∈A r,Y (w i) (c i):=by
 induction r with
 | zero=>simp
 | succ r ih=>
  rw[T]
  exact(zero_add (0:ZMod m))▸
    e ih (aR (w r) (c r))
set_option maxHeartbeats 800000 in
theorem eW {x y m c:ℕ} (h:min x m<=y):
  min (x+c) m<= min (y+c) m:=by
 rcases Å x m with hc | hc
 ·rw[min_eq_left (le_of_lt hc)]at h
  exact le_min (by omega) (min_le_right _ _)
 ·rw[min_eq_right hc]at h
  rw[min_eq_right (by omega:m<=y+c)]
  exact min_le_right _ _
set_option maxHeartbeats 800000 in
theorem es {S:D (ZMod m)} {w:ℕ->ZMod m}
  {a:ℕ->ℕ} {c:ℕ->ℕ}
  (ha:∀i,w i=(a i:ZMod m))
  (c0:∀i,C (C (a (2*i)) (a (2*i+1))) m=1)
  (cb:(0:ZMod m)∈S) (r:ℕ):
  min (S.card+∑j∈A r,c j) m<=
    (S+∑i∈A (2*r),Y (w i) (c (i/2))).card:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  rw[T]
  have c2:2*(r+1)=2*r+1+1:=by ring
  rw[c2,T,T]
  rw[show 2*r/2=r by omega,show(2*r+1)/2=r by omega]
  rw[←add_assoc,←add_assoc,←add_assoc]
  have d0:(0:ZMod m)∈
      S+∑i∈A (2*r),Y (w i) (c (i/2)):=
    (zero_add (0:ZMod m))▸
      e cb
        (eu w (fun i=>c (i/2)) (2*r))
  have an:=gp (c:=c r) (ha (2*r)) (ha (2*r+1))
    (c0 r) d0
  exact(eW ih).trans an
set_option maxHeartbeats 800000 in
theorem g9 {S:D (ZMod m)} {w:ℕ->ZMod m} {a:ℕ->ℕ}
  {c:ℕ->ℕ}
  (ha:∀i,w i=(a i:ZMod m))
  (an:∀i,C (C (a (2*i)) (a (2*i+1))) m=1)
  (c0:(0:ZMod m)∈S) {r:ℕ}
  (hr:m<=S.card+∑j∈A r,c j):
  S+∑i∈A (2*r),Y (w i) (c (i/2))=Ò:=by
 have h:=es (c:=c) ha an c0 r
 rw[min_eq_right hr]at h
 exact Ŀ _ (by
  rw[Ĺ]
  exact le_antisymm
    (le_trans (ŋ _) (le_of_eq (Ĺ m))) h)
set_option maxHeartbeats 800000 in
theorem gk {w:ℕ->ZMod m} {cc:ℕ->ℕ} {r:ℕ} {x:ZMod m}
  (hx:x∈∑i∈A r,Y (w i) (cc i)):
  ∃d:ℕ->ℕ,(∀i,d i<=cc i)
    /\x=∑i∈A r,(d i:ZMod m)*w i:=by
 induction r generalizing x with
 | zero=>
  rw[œ,Ś,Ű]at hx
  exact⟨fun _=>0,fun _=>Ú _,by simpa using hx⟩
 | succ r ih=>
  rw[T]at hx
  rw[X]at hx
  obtain⟨y,hy,z,hz,hsum⟩:=hx
  obtain⟨d,hd,an⟩:=ih hy
  rw[aT]at hz
  obtain⟨j,hj,rfl⟩:=hz
  refine⟨ĥ d r j, ?_, ?_⟩
  · intro i
    by_cases hi:i=r
    · rw[hi,ø];exact hj
    · rw[è hi];exact hd i
  · rw[←hsum,an,T]
    rw[ø]
    rw[add_right_cancel_iff]
    refine W rfl fun i hi=> ?_
    rw[b]at hi
    rw[è (by omega:i≠r)]
set_option maxHeartbeats 800000 in
theorem ed {K g:ℕ} (e4:M.Coprime 10)
  (h6:3<=g) (e3:Odd g) (c:ℕ->ℕ)
  (hK:M<=1+∑j∈A (K/2),c j) (t:ZMod M):
  ∃e:ℕ->ℕ,(∀k,e k<=c (k/2))
    /\(∑k∈A K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))
      =t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set a:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/9)else 1
  with ha
 set w:ℕ->ZMod M:=fun i=>(a i:ZMod M)with hw
 have g4:∀i,2*i+1<K
    ->C (L-2-4*(2*i)) (L-2-4*(2*i+1))=1:=by
  intro i hi
  obtain⟨c',hc'⟩:=e3
  have h5:1<=L-2-4*(2*i+1):=by
    rw[hL];omega
  have c2:L-2-4*(2*i)=(L-2-4*(2*i+1))+4:=by
    omega
  have c0:Odd (L-2-4*(2*i+1)):=by
    refine⟨2*K+c'-4*i-3, ?_⟩
    rw[hL]
    omega
  rw[c2,ý]
  have hd:C 4 (L-2-4*(2*i+1))∈ě 4:=
    Nat.mem_divisors.mpr ⟨ô _ _,by norm_num⟩
  rw[show ě 4={1,2,4} from by decide,
    ā,ā,q]at hd
  rcases hd with h1 | h2 | g1
  · exact h1
  · exfalso
    have an:C 4 (L-2-4*(2*i+1))
        ∣L-2-4*(2*i+1):=h _ _
    rw[h2]at an
    obtain⟨en,e5⟩:=c0
    omega
  · exfalso
    have an:C 4 (L-2-4*(2*i+1))
        ∣L-2-4*(2*i+1):=h _ _
    rw[g1]at an
    obtain⟨en,e5⟩:=c0
    omega
 have g6:∀i,w i=(a i:ZMod M):=fun i=>rfl
 have eb:∀i,C (C (a (2*i)) (a (2*i+1))) M=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[ha];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    have g2:1<=L-2-4*(2*i):=by rw[hL];omega
    have c2:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have hg:C
        (10^(2*(2*i))*((10^(L-2-4*(2*i))-1)/9))
        (10^(2*(2*i+1))
         *((10^(L-2-4*(2*i+1))-1)/9))
        =10^(4*i):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,ö,ó]
      have e6:y
         ((10^(L-2-4*(2*i))-1)/9) (10^2):=
        (bD g2).pow_right 2
      rw[show C ((10^(L-2-4*(2*i))-1)/9)
         (10^2*((10^(L-2-4*(2*i+1))-1)/9))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/9))
          ((10^(L-2-4*(2*i))-1)/9) from v _ _]
      rw[Nat.Coprime.gcd_mul_left_cancel
        ((10^(L-2-4*(2*i+1))-1)/9) e6.symm]
      rw[v,bQ,g4 i hi]
      simp
    rw[hg]
    exact(e4.pow_right (4*i)).symm
  · rw[ha];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have g5:(0:ZMod M)∈({0}:D (ZMod M)):=
  Ä 0
 have ds:({0}:D (ZMod M)).card=1:=þ 0
 have d0:({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) (c (i/2))=Ò:=
  g9 (m:=M) g6 eb g5 (r:=r) (by rw[ds];exact hK)
 have ht:t∈({0}:D (ZMod M))
    +∑i∈A (2*r),Y (w i) (c (i/2)):=by
  rw[d0];exact û t
 rw[X]at ht
 obtain⟨s',cb,c',hc',hsum⟩:=ht
 rw[q]at cb
 obtain⟨d,hd,g7⟩:=gk hc'
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact Ú _
 ·have ej:∑k∈A K,
        ((if k<2*r then d k else 0:ℕ):ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have h3:A (2*r)⊆A K:=by
      intro x hx;rw[b]at hx⊢;omega
    rw[←č h3 (fun k hk h0=>by
      rw[if_neg (mt Finset.mem_range.mpr h0),õ,zero_mul])]
    refine W rfl fun k hk=> ?_
    rw[if_pos (Finset.mem_range.mp hk)]
  rw[ej]
  have h4:∑k∈A (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈A (2*r),(d k:ZMod M)*w k:=by
    refine W rfl fun k hk=> ?_
    rw[b]at hk
    rw[hw,ha];dsimp only
    rw[if_pos (by omega:k<K)]
  rw[h4]
  rw[←g7,←hsum,cb,zero_add]
set_option maxHeartbeats 800000 in
theorem db {q m':ℕ} (h:m'∣q) (n:ℕ):
  (F h (ZMod m')) (n:ZMod q)=n:=by
 have hh:=map_natCast (F h (ZMod m')) n
 simpa using hh
set_option maxHeartbeats 800000 in
theorem dR {m v K g:ℕ} [NeZero m]
  (h9:m.Coprime 3) (g6:m.Coprime 10)
  (h6:3<=g) (ej:Odd g) (c:ℕ->ℕ)
  (hK:m*3^(v-4)<=1+∑j∈A (K/2),c j)
  (t:ZMod m) (s₀:ℕ):
  ∃e:ℕ->ℕ,(∀k,e k<=c (k/2))
    /\∃T:ZMod (m*3^v),
        (∑k∈A K,(e k:ZMod (m*3^v))
          *aB (m*3^v) (4*K+g) k)=T
      /\((F (d m (3^v)) (ZMod m)) T
         =81*t)
      /\((F (w (3^v) m) (ZMod (3^v))) T
         =81*(s₀:ZMod (3^v))):=by
 set M:=m*3^(v-4)with hM
 have hh:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g2:M.Coprime 10:=Nat.coprime_mul_iff_left.mpr
  ⟨g6,Nat.Coprime.pow_left _ (by norm_num)⟩
 have g4:m.Coprime (3^(v-4)):=h9.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with h7
 set s:ℕ:=(iv*(s₀%3^(v-4)+3^(v-4)
    -t.val%3^(v-4)))%3^(v-4)with hs
 set an:ℕ:=t.val+m*s with cb
 have g1:IsUnit (↑m:ZMod (3^(v-4))):=
  (x m (3^(v-4))).mpr g4
 have e5:(↑an:ZMod m)=t:=by
  rw[cb,a,E]
  have h0:(m:ZMod m)=0:=ß m
  rw[h0,zero_mul,add_zero,Ï,æ]
 have e4:an≡s₀ [MOD 3^(v-4)]:=by
  have en:(↑an:ZMod (3^(v-4)))=↑(s₀%3^(v-4)):=by
    rw[cb,a,E]
    have e3:(↑s:ZMod (3^(v-4)))
        =↑(iv*(s₀%3^(v-4)+3^(v-4)
         -t.val%3^(v-4))):=by
      rw[hs,P]
      exact Ă _ _
    rw[e3,E]
    have ds:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[h7,Ï,æ]
    rw[ds]
    have h8:t.val%3^(v-4)<= s₀%3^(v-4)+3^(v-4):=by
      have h:=l (t.val) h3
      have h':=l s₀ h3
      omega
    have g7:(↑(s₀%3^(v-4)+3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=↑(s₀%3^(v-4))
         -↑(t.val%3^(v-4)):=by
      rw[ÿ h8,a]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        ß _
      rw[hN,add_zero]
    rw[g7]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[P]
      exact Ă _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      Î _ g1
    rw[←mul_assoc,h1,one_mul,add_sub_cancel]
  have c0:(↑an:ZMod (3^(v-4))).val
      =(↑(s₀%3^(v-4)):ZMod (3^(v-4))).val:=
    congrArg Ě en
  rw[n,n]at c0
  rw[z,c0,Ň]
 obtain⟨e,he,hsum⟩:=
  ed g2 h6 ej c hK (↑an:ZMod M)
 refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
 ·rw[bk]
  set S:=∑k∈A K,
      e k*(10^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9))with hS
  have h5:(↑S:ZMod M)=(↑an:ZMod M):=by
    rw[hS,à,←hsum]
    apply W rfl
    intro k _
    rw[E]
  have eb:S≡an [MOD M]:=by
    have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
      congrArg Ě h5
    rw[n,n]at c0
    rw[z,c0]
  have d0:81*S≡81*an [MOD 81*M]:=
    Nat.ModEq.mul_left' 81 eb
  have c2:m*3^v∣81*M:=by
    rw[hM,show(81:ℕ)=3^4 from by norm_num]
    have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
      ring
    rw[hA,←pow_add]
    exact í m (pow_dvd_pow 3 (by omega))
  have e6:81*S≡81*an [MOD m*3^v]:=by
    rw[z]at d0⊢
    rw[←Ó _ c2,d0,
      Ó _ c2]
  have hcast:((81*S:ℕ):ZMod (m*3^v))
      =((81*an:ℕ):ZMod (m*3^v)):=
    (P _ _ _).mpr e6
  rw[←hcast,E,u,à,
    Æ,Æ]
  apply W rfl
  intro k _
  push_cast
  ring
 ·have hc:=map_natCast (F (d m (3^v))
      (ZMod m)) (81*an)
  rw[hc,E,u,e5]
 ·have hc:=map_natCast (F (w (3^v) m)
      (ZMod (3^v))) (81*an)
  rw[hc]
  have g5:3^v∣81*3^(v-4):=by
    refine⟨3^(4-v), ?_⟩
    rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
    congr 1
    omega
  have h4:81*an≡81*s₀ [MOD 3^v]:=
    Nat.ModEq.of_dvd g5 (Nat.ModEq.mul_left' 81 e4)
  have hcast:((81*an:ℕ):ZMod (3^v))
      =((81*s₀:ℕ):ZMod (3^v)):=
    (P _ _ _).mpr h4
  rw[hcast]
  push_cast
  ring
set_option maxHeartbeats 800000 in
theorem dD {m K L:ℕ} (s e:ℕ->ℕ)
  (he:∀k,e k<= s k):
  ∑i∈A (2*K),
      (a1 s e i:ZMod m)*I m L i
  =∑k∈A K,
      ((s k:ZMod m)*I m L (2*k+1)
      +(e k:ZMod m)*(I m L (2*k)
         -I m L (2*k+1))):=by
 rw[c3
  (fun i=>(a1 s e i:ZMod m)*I m L i) K]
 refine W rfl fun k _=> ?_
 simp only[cO,cS]
 rw[ÿ (he k)]
 push_cast
 ring
set_option maxHeartbeats 800000 in
theorem dC {m K g:ℕ} (s e:ℕ->ℕ)
  (he:∀k,e k<= s k) (C:List ℕ) (hC:C.length=g):
  H (10:ZMod m)
    ((N (2*K)).map (a1 s e)++C
      ++((N (2*K)).map (a1 s e)).reverse)
  =H (10:ZMod m) C*(10:ZMod m)^(2*K)
    +∑k∈A K,
        ((s k:ZMod m)*I m (4*K+g) (2*k+1)
        +(e k:ZMod m)
         *(I m (4*K+g) (2*k)
          -I m (4*K+g) (2*k+1))):=by
 have hlen:((N (2*K)).map (a1 s e)).length
    =2*K:=by
  rw[Ë,É]
 rw[a3,a3,hlen,
  f,hlen,hC]
 rw[bU,cF]
 rw[Æ]
 have an:∀i∈A (2*K),
    (10:ZMod m)^(2*K+g)
        *((a1 s e i:ZMod m)*10^(2*K-1-i))
    =(a1 s e i:ZMod m)
        *(10:ZMod m)^(4*K+g-1-i):=by
  intro i hi
  rw[b]at hi
  calc(10:ZMod m)^(2*K+g)
        *((a1 s e i:ZMod m)*10^(2*K-1-i))
      =(a1 s e i:ZMod m)
         *((10:ZMod m)^(2*K+g)*10^(2*K-1-i)):=by
        ring
    _=(a1 s e i:ZMod m)
         *(10:ZMod m)^(2*K+g+(2*K-1-i)):=by
        rw[←pow_add]
    _=(a1 s e i:ZMod m)
         *(10:ZMod m)^(4*K+g-1-i):=by
        rw[show 2*K+g+(2*K-1-i)
          =4*K+g-1-i by omega]
 have hsum:∑i∈A (2*K),
      (a1 s e i:ZMod m)*(10:ZMod m)^i
    +∑i∈A (2*K),(10:ZMod m)^(2*K+g)
        *((a1 s e i:ZMod m)*10^(2*K-1-i))
    =∑i∈A (2*K),
        (a1 s e i:ZMod m)*I m (4*K+g) i:=by
  rw[←ä]
  refine W rfl fun i hi=> ?_
  rw[b]at hi
  rw[an i (Finset.mem_range.mpr hi)]
  unfold I
  rw[mul_add]
 rw[add_right_comm,hsum]
 rw[show(10:ZMod m)^(2*K)*H (10:ZMod m) C
    =H (10:ZMod m) C*(10:ZMod m)^(2*K)
    from mul_comm _ _,add_comm]
 rw[dD s e he]
set_option maxHeartbeats 800000 in
theorem eU {m le K g:ℕ} (de:List ℕ)
  (hle:de.length=le) (s e:ℕ->ℕ) (he:∀k,e k<= s k)
  (C:List ℕ) (hC:C.length=g):
  H (10:ZMod m)
    (de++(((N (2*K)).map (a1 s e)++C)
        ++((N (2*K)).map (a1 s e)).reverse)
      ++de.reverse)
  =(H (10:ZMod m) de
      +H (10:ZMod m) de.reverse
         *(10:ZMod m)^(le+(4*K+g)))
    +(10:ZMod m)^le
        *(H (10:ZMod m) C*(10:ZMod m)^(2*K)
         +∑k∈A K,
           ((s k:ZMod m)*I m (4*K+g) (2*k+1)
           +(e k:ZMod m)
             *(I m (4*K+g) (2*k)
              -I m (4*K+g) (2*k+1)))):=by
 set G:=(N (2*K)).map (a1 s e)with hG
 set X:=(G++C)++G.reverse with hX
 have c0:G.length=2*K:=by
  rw[hG,Ë,É]
 have c2:X.length=4*K+g:=by
  rw[hX,f,f,c0,
    r,c0,hC];ring
 have hlen:(de++X).length=le+(4*K+g):=by
  rw[f,hle,c2]
 rw[a3,a3,hlen]
 have an:=
  dC (m:=m) (K:=K) (g:=g) s e he C hC
 rw[←hG]at an
 rw[hX,an,hle]
 ring
set_option maxHeartbeats 800000 in
theorem fm {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10)
  (de:List ℕ) (hle:de.length=le)
  (C:List ℕ) (hC:C.length=g)
  (g6:3<=g) (e5:Odd g)
  (c s:ℕ->ℕ) (ds:∀k,s k=c (k/2))
  (e4:m*3^(v-4)<=1+∑j∈A (K/2),c j)
  (s₀:ℕ)
  (h0:(H (10:ZMod (3^v)) de
      +H (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+g)))
    +(10:ZMod (3^v))^le
      *(H (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(∑k∈A K,(s k:ZMod (3^v))
           *I (3^v) (4*K+g) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0):
  ∃e':ℕ->ℕ,(∀k,e' k<= s k)
    /\m*3^v∣H 10
        (de++(((N (2*K)).map (a1 s e')++C)
         ++((N (2*K)).map (a1 s e')).reverse)
         ++de.reverse):=by
 classical
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have e3:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have eb:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[x]
  exact Nat.coprime_mul_iff_left.mpr ⟨cb.symm.pow_left le,e3.symm⟩
 set E:ZMod m:=H (10:ZMod m) de
    +H (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=H (10:ZMod m) C*(10:ZMod m)^(2*K)
    +∑k∈A K,(s k:ZMod m)
        *I m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 obtain⟨e',d0,T,c2,g2,g1⟩:=
  dR c0 cb g6 e5 c e4 t s₀
 refine⟨e',fun k=>(ds k).symm▸d0 k, ?_⟩
 have an:(H (10:ZMod q)
    (de++(((N (2*K)).map (a1 s e')++C)
        ++((N (2*K)).map (a1 s e')).reverse)
        ++de.reverse))
    =(H (10:ZMod q) de
        +H (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(H (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈A K,
            ((s k:ZMod q)*I q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(I q (4*K+g) (2*k)
               -I q (4*K+g) (2*k+1)))):=
  eU de hle s e' (fun k=>(ds k).symm▸d0 k) C hC
 simp only[aB]at c2
 have e6:∑k∈A K,
    ((s k:ZMod q)*I q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(I q (4*K+g) (2*k)-I q (4*K+g) (2*k+1)))
    =(∑k∈A K,(s k:ZMod q)
         *I q (4*K+g) (2*k+1))+T:=by
  rw[ä,c2]
 rw[e6]at an
 have en:(H (10:ZMod m)
    (de++(((N (2*K)).map (a1 s e')++C)
        ++((N (2*K)).map (a1 s e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (d m (3^v))
    (ZMod m)) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have g7:(F (d m (3^v)) (ZMod m))
      (∑k∈A K,(s k:ZMod q)
         *I q (4*K+g) (2*k+1))
      =∑k∈A K,(s k:ZMod m)
         *I m (4*K+g) (2*k+1):=by
    rw[map_sum]
    apply W rfl
    intro k _
    rw[map_mul,db _ _,aE _ _ _]
  rw[g7,g2]at hcast
  rw[hcast]
  have h4:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[Î _ eb,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(H (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(∑k∈A K,(s k:ZMod m)
           *I m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[h4]
  ring
 have ej:(H (10:ZMod (3^v))
    (de++(((N (2*K)).map (a1 s e')++C)
        ++((N (2*K)).map (a1 s e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (F (w (3^v) m)
    (ZMod (3^v))) an
  rw[a4]at hcast
  rw[map_add,map_add,a4,map_mul,a4,
    map_pow,a6]at hcast
  rw[map_mul,map_pow,a6]at hcast
  rw[map_add,map_mul,a4,map_pow,a6]at hcast
  rw[map_add]at hcast
  have h3:(F (w (3^v) m) (ZMod (3^v)))
      (∑k∈A K,(s k:ZMod q)
         *I q (4*K+g) (2*k+1))
      =∑k∈A K,(s k:ZMod (3^v))
         *I (3^v) (4*K+g) (2*k+1):=by
    rw[map_sum]
    apply W rfl
    intro k _
    rw[map_mul,db _ _,aE _ _ _]
  rw[h3,g1]at hcast
  rw[hcast]
  linear_combination h0
 have g5:m∣H 10
    (de++(((N (2*K)).map (a1 s e')++C)
        ++((N (2*K)).map (a1 s e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[ai]
  exact en
 have g4:3^v∣H 10
    (de++(((N (2*K)).map (a1 s e')++C)
        ++((N (2*K)).map (a1 s e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[ai]
  exact ej
 exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (c0.pow_right v) g5 g4
set_option maxHeartbeats 800000 in
theorem ie {le K g:ℕ} (de:List ℕ) (C:List ℕ) (s:ℕ->ℕ):
  ∃s₀:ℕ,
    (H (10:ZMod (3^0)) de
        +H (10:ZMod (3^0)) de.reverse
          *(10:ZMod (3^0))^(le+(4*K+g)))
      +(10:ZMod (3^0))^le
        *(H (10:ZMod (3^0)) C
          *(10:ZMod (3^0))^(2*K)
         +(∑k∈A K,(s k:ZMod (3^0))
            *I (3^0) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^0))))=0:=by
 refine⟨0, ?_⟩
 rw[pow_zero]
 exact ŕ _ _
set_option maxHeartbeats 800000 in
theorem i1 {K:ℕ} (s e:ℕ->ℕ) (C:List ℕ)
  (hC:C.Palindrome):
  ((N (2*K)).map (a1 s e)++C
    ++((N (2*K)).map (a1 s e)).reverse).Palindrome:=by
 apply List.Palindrome.of_reverse_eq
 rw[Â,Â,ù,
  hC.reverse_eq,Ð]
set_option maxHeartbeats 800000 in
theorem gH {K:ℕ} (s e:ℕ->ℕ) (hs:∀k,s k<=9)
  (he:∀k,e k<= s k) (C:List ℕ) (hC:∀x∈C,x<10):
  ∀x∈(N (2*K)).map (a1 s e)++C
    ++((N (2*K)).map (a1 s e)).reverse,x<10:=by
 have an:∀i,a1 s e i<10:=by
  intro i
  unfold a1
  by_cases h:i%2=0
  · rw[if_pos h]
    have c2:=hs (i/2)
    have c0:=he (i/2)
    omega
  · rw[if_neg h]
    have c2:=hs (i/2)
    have c0:=he (i/2)
    omega
 intro x hx
 rcases List.mem_append.mp hx with hx | hx
 ·rcases List.mem_append.mp hx with hx | hx
  · rw[Ĉ]at hx
    obtain⟨i,_,rfl⟩:=hx
    exact an i
  · exact hC x hx
 ·rw[ĺ,Ĉ]at hx
  obtain⟨i,_,rfl⟩:=hx
  exact an i
set_option maxHeartbeats 800000 in
theorem fO (s e:ℕ->ℕ) (he:∀k,e k<= s k) (K:ℕ):
  ((N (2*K)).map (a1 s e)).sum
    =∑k∈A K,s k:=by
 induction K with
 | zero=>simp
 | succ k ih=>
  rw[show 2*(k+1)=2*k+2 from by ring,ţ,
    Ĥ,Á,ih]
  have an:(N 2).map (2*k+ ·)=[2*k,2*k+1]:=by
    rw[Ċ,Ċ,Ş]
    simp[Ĵ,ŀ]
  rw[an]
  simp only[Ĵ,ŀ,c,ę,
    add_zero]
  rw[cO,cS,T]
  have:=he k
  omega
set_option maxHeartbeats 800000 in
theorem i2 {K:ℕ} (s e:ℕ->ℕ) (he:∀k,e k<= s k)
  (C:List ℕ):
  ((N (2*K)).map (a1 s e)++C
    ++((N (2*K)).map (a1 s e)).reverse).sum
    =2*(∑k∈A K,s k)+C.sum:=by
 rw[Á,Á,Ñ,
  fO s e he]
 ring
set_option maxHeartbeats 800000 in
theorem ey {m:ℕ} (hT:1<= m) (an:m.Coprime 30)
  (hM:m%9≠1) (hk:13<=(m-1)/9+m%9):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣m)
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=m
    /\m∣P*10^z
    /\m∣(G 10 P).sum:=by
 classical
 have:NeZero m:=⟨by omega⟩
 have e3:m.Coprime 3:=an.coprime_dvd_right (by norm_num)
 have h9:m.Coprime 10:=an.coprime_dvd_right (by norm_num)
 have hu:m.Coprime 2:=an.coprime_dvd_right (by norm_num)
 have hN:2<= m%9:=by
  have hS:m%9<9:=l _ (by norm_num)
  have h3:¬(3:ℕ)∣m:=
    ((by norm_num:ć 3).coprime_iff_not_dvd).mp e3.symm
  have hU:m%9%3≠0:=by
    rw[Ó _ (by norm_num:(3:ℕ)∣9)]
    intro hh
    exact h3 (M hh)
  omega
 set q:=(m-1)/9 with hq
 have hF:m=9*q+m%9:=by rw[hq];omega
 set K:=2*(q+1)with hK
 set c:ℕ->ℕ:=fun j=>if j<q then 9 else m%9-1 with hc
 have c2:∑j∈A (q+1),c j=m-1:=by
  have hr:∀j∈A q,c j=9:=by
    intro j hj
    rw[b]at hj
    simp only[hc]
    exact if_pos hj
  have h1:∑j∈A q,c j=9*q:=by
    rw[W rfl hr,Finset.sum_const,
      Finset.card_range,smul_eq_mul,mul_comm]
  have h2:c q=m%9-1:=by
    simp only[hc]
    exact if_neg (by omega:¬q<q)
  rw[T,h1,h2]
  omega
 set s:ℕ->ℕ:=fun i=>c (i/2)with hs
 have hB:∀k,s k=c (k/2):=fun k=>by simp only[hs]
 have hA:∀k,s k<=9:=by
  intro k
  simp only[hs,hc]
  rcases Å (k/2) q with h | h
  · rw[if_pos h]
  · rw[if_neg (by omega:¬k/2<q)]
    omega
 have h0:∑k∈A K,s k=2*(m-1):=by
  rw[hK,c3 s (q+1)]
  have g7:∀j,s (2*j)+s (2*j+1)=2*c j:=by
    intro j
    simp only[hs]
    rw[show(2*j)/2=j by omega,
      show(2*j+1)/2=j by omega]
    ring
  rw[W rfl (fun j _=>g7 j),←Æ,
    c2]
 set g:=m-(2+4*K)with hg
 have hE:m%2=1:=by
  have h2:¬(2:ℕ)∣m:=
    (Nat.prime_two.coprime_iff_not_dvd).mp hu.symm
  omega
 have ht:3<=g:=by omega
 have c0:Odd g:=by
  have hR:g%2=1:=by rw[hg,hK];omega
  refine⟨g/2, ?_⟩
  omega
 obtain⟨F,en,d0,g1⟩:=
  aY (g/2) 0 (Ú _)
 set C:=F++[2]++F.reverse with hC
 have ej:C.Palindrome:=bF F 2
 have h4:∀x∈C,x<10:=by
  intro x hx
  rw[hC]at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · have:=d0 x hx
      omega
    · rw[Ô]at hx
      omega
  · have:=d0 x (List.mem_reverse.mp hx)
    omega
 have cb:C.length=g:=by
  obtain⟨w,hw⟩:=c0
  rw[hC,f,f,en,
    È,r]
  omega
 have h5:C.sum=2:=by
  rw[hC]
  simp[Á,Ñ,ì,g1]
 have g2:m*3^(0-4)<=1+∑j∈A (K/2),c j:=by
  have hn:K/2=q+1:=by
    rw[hK]
    exact á _ (by norm_num:(0:ℕ)<2)
  have hl:0-4=0:=rfl
  rw[hl,pow_zero,mul_one,hn,c2]
  omega
 obtain⟨s₀,hz⟩:=ie (le:=1) (K:=K) (g:=g) [1] C s
 obtain⟨e',ds,g6⟩:=
  fm (v:=0) (le:=1) (K:=K) (g:=g)
    e3 h9 [1] rfl C cb ht c0 c s hB g2 s₀ hz
 set MID:=(N (2*K)).map (a1 s e')++C
    ++((N (2*K)).map (a1 s e')).reverse with hMID
 have e5:MID.Palindrome:=i1 s e' C ej
 have e6:∀x∈MID,x<10:=gH s e' hA ds C h4
 have e4:MID.length=4*K+g:=by
  rw[hMID,f,f,
    r,Ë,É,cb]
  ring
 have eb:MID.sum=2*(∑k∈A K,s k)+C.sum:=
  i2 s e' ds C
 obtain⟨ho,g5,g4,h8⟩:=aH [1] MID
  (by simp) (by decide) (by decide) e5 e6 rfl rfl
 set P:=H 10 ([1]++MID++[1].reverse)with hP
 have hv:m∣P:=by simpa using g6
 have h7:([1]:List ℕ).sum=1:=by simp
 have h6:([1]:List ℕ).length=1:=by simp
 have hσ:(G 10 P).sum=4*m:=by
  rw[h8,eb,h5,h0,h7]
  omega
 refine⟨P,0,ho,fun h=>(Č 0 h).elim,g5,
  ?_, ?_, ?_⟩
 ·rw[g4,e4,h6]
  omega
 ·simpa using hv
 ·rw[hσ]
  exact⟨4,by ring⟩
set_option maxHeartbeats 800000 in
theorem iD {m:ℕ} (an:m.Coprime 30) (c2:1<= m)
  (h1:m≠1):7<= m:=by
 have h2:¬(2:ℕ)∣m:=
  (Nat.prime_two.coprime_iff_not_dvd).mp
    (an.coprime_dvd_right (by norm_num:(2:ℕ)∣30)).symm
 have h3:¬(3:ℕ)∣m:=
  ((by norm_num:ć 3).coprime_iff_not_dvd).mp
    (an.coprime_dvd_right (by norm_num:(3:ℕ)∣30)).symm
 have h5:¬(5:ℕ)∣m:=
  ((by norm_num:ć 5).coprime_iff_not_dvd).mp
    (an.coprime_dvd_right (by norm_num:(5:ℕ)∣30)).symm
 by_contra c0
 push_neg at c0
 interval_cases m<;>
  first
    | exact absurd rfl h1
    | exact absurd (by decide) h2
    | exact absurd (by decide) h3
    | exact absurd (by decide) h5
set_option maxHeartbeats 800000 in
theorem i7 (b:ℕ) (hb:1<=b):
  72*b+145<=224*5^(b-1):=by
 induction b with
 | zero=>omega
 | succ b ih=>
  rcases K b with rfl | an
  · norm_num
  · have c0:=ih an
    rw[show b+1-1=b-1+1 from by omega,pow_succ]
    have hx:1<=5^(b-1):=S _ _ (by norm_num)
    omega
set_option maxHeartbeats 800000 in
theorem iH (a:ℕ) (ha:1<=a):
  9*a+81<=112*2^(a-1):=by
 induction a with
 | zero=>omega
 | succ a ih=>
  rcases K a with rfl | an
  · norm_num
  · have c0:=ih an
    rw[show a+1-1=a-1+1 from by omega,pow_succ]
    have hx:1<=2^(a-1):=S _ _ (by norm_num)
    omega
set_option maxHeartbeats 800000 in
theorem iI (b:ℕ) (hb:1<=b):
  9*b+72<=112*5^(b-1):=by
 induction b with
 | zero=>omega
 | succ b ih=>
  rcases K b with rfl | an
  · norm_num
  · have c0:=ih an
    rw[show b+1-1=b-1+1 from by omega,pow_succ]
    have hx:1<=5^(b-1):=S _ _ (by norm_num)
    omega
set_option maxHeartbeats 800000 in
theorem fb (n:ℕ):
  72*(n+3)+145<=392*2^n:=by
 induction n with
 | zero=>norm_num
 | succ n ih=>
  rw[pow_succ]
  have hx:1<=2^n:=S _ _ (by norm_num)
  omega
set_option maxHeartbeats 800000 in
theorem gU {b m:ℕ} (hb:1<=b) (c2:7<= m):
  72*b+72*((m-1)/9+1)+81<=8*(5^b)*m:=by
 have hk:=b9 m
 have cb:=i7 b hb
 have hx:1<=5^(b-1):=S _ _ (by norm_num)
 have h5:5^b=5*5^(b-1):=by
  conv_lhs=>rw[show b=b-1+1 by omega]
  rw[pow_succ']
 rw[h5]
 have h8:8*m<=8*m*5^(b-1):=Ç _ hx
 have c0:224<=32*m:=by
  calc(224:ℕ)=32*7:=by norm_num
    _<=32*m:=À _ c2
 have d0:224*5^(b-1)<=32*m*5^(b-1):=by
  calc 224*5^(b-1)<=(32*m)*5^(b-1):=
        k c0 (le_refl _)
    _=32*m*5^(b-1):=by ring
 have an:8*(5*5^(b-1))*m
    =8*m*5^(b-1)+32*m*5^(b-1):=by ring
 rw[an]
 omega
set_option maxHeartbeats 800000 in
theorem gV {a b m:ℕ} (ha:1<=a) (hb:1<=b) (e3:7<= m):
  9*(a+b+2)+72*((m-1)/9+1)+63
    <=8*(2^a)*(5^b)*m:=by
 have hk:=b9 m
 have hu:1<=2^(a-1):=S _ _ (by norm_num)
 have hw:1<=5^(b-1):=S _ _ (by norm_num)
 have cb:=iH a ha
 have d0:=iI b hb
 have c0:2^a=2*2^(a-1):=by
  conv_lhs=>rw[show a=a-1+1 by omega]
  rw[pow_succ']
 have c2:5^b=5*5^(b-1):=by
  conv_lhs=>rw[show b=b-1+1 by omega]
  rw[pow_succ']
 rw[c0,c2]
 have ds:8*(2*2^(a-1))*(5*5^(b-1))*m
    =8*m*(2^(a-1)*5^(b-1))
      +72*m*(2^(a-1)*5^(b-1)):=by ring
 rw[ds]
 have h1:8*m<=8*m*(2^(a-1)*5^(b-1)):=
  Ç _ (ü hu hw)
 have h9:9*a+9*b+145
    <=224*(2^(a-1)*5^(b-1)):=by
  have e1:9*a+81<=112*(2^(a-1)*5^(b-1)):=
    le_trans cb (À _
      (Ç _ hw))
  have e2:9*b+72<=112*(2^(a-1)*5^(b-1)):=
    le_trans d0 (À _
      (ç _ hu))
  omega
 have an:224<=72*m:=by
  calc(224:ℕ)<=72*4:=by norm_num
    _<=72*m:=À _ (by omega:4<= m)
 have h2:224*(2^(a-1)*5^(b-1))
    <=72*m*(2^(a-1)*5^(b-1)):=by
  calc 224*(2^(a-1)*5^(b-1))
      <=(72*m)*(2^(a-1)*5^(b-1)):=
        k an (le_refl _)
    _=72*m*(2^(a-1)*5^(b-1)):=by ring
 omega
set_option maxHeartbeats 800000 in
theorem gz {m:ℕ} (an:29<= m):
  72*1+72*((m-1)/9+1)+81<=8*(2^1)*m:=by
 have hk:=b9 m
 norm_num
 omega
set_option maxHeartbeats 800000 in
theorem gA {m:ℕ} (an:13<= m):
  72*2+72*((m-1)/9+1)+81<=8*(2^2)*m:=by
 have hk:=b9 m
 norm_num
 omega
set_option maxHeartbeats 800000 in
theorem gB {a m:ℕ} (cb:3<=a) (d0:7<= m):
  72*a+72*((m-1)/9+1)+81<=8*(2^a)*m:=by
 have hk:=b9 m
 have e3:72*a+145<=392*2^(a-3):=by
  have h:=fb (a-3)
  rwa[Ã cb]at h
 have an:2^a=8*2^(a-3):=by
  conv_lhs=>rw[show a=a-3+3 by omega]
  rw[pow_add];ring
 have e5:1<=2^(a-3):=S _ _ (by norm_num)
 have e4:1<=2^a:=S _ _ (by norm_num)
 have c0:7*2^(a-3)<=2^a-1:=by rw[an];omega
 have ds:8*2^a*m=8*m+8*m*(2^a-1):=by
  have hp:2^a=(2^a-1)+1:=by omega
  conv_lhs=>rw[hp]
  ring
 have h1:392*2^(a-3)<=8*m*(2^a-1):=by
  have c2:56*7*2^(a-3)<=8*m*(2^a-1):=by
    calc 56*7*2^(a-3)=8*7*(7*2^(a-3)):=by ring
      _<=8*m*(2^a-1):=
        k (À _ d0) c0
  calc 392*2^(a-3)=56*7*2^(a-3):=by ring
    _<=_:=c2
 rw[ds]
 omega
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 800000 in
theorem fK {n:ℕ} (m:ℕ) (hn:n=m)
  (an:m.Coprime 30) (c2:7<= m) (c0:m%9=1)
  (cb:m<55):aj n:=by
 subst n
 interval_cases m<;>
  first
    | exact absurd an (by decide)
    | exact absurd c0 (by decide)
    | exact b3 rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 800000 in
theorem fL {n:ℕ} (m:ℕ) (hn:n=m)
  (an:m.Coprime 30) (c2:7<= m) (c0:m%9≠1)
  (hK:¬(13<=(m-1)/9+m%9)):aj n:=by
 subst n
 have cb:m<=117:=by omega
 interval_cases m<;>
  first
    | exact absurd an (by decide)
    | exact absurd (by decide) c0
    | exact absurd (by decide) hK
    | exact b3 rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 800000 in
theorem fM {n:ℕ} (m:ℕ)
  (hn:n=2^1*5^0*3^0*m)
  (c0:m.Coprime 30) (c2:7<= m) (an:¬(11:ℕ)∣m)
  (cb:m<=28):aj n:=by
 subst hn
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd (by decide) an
    | exact b3 rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 800000 in
theorem fN {n:ℕ} (m:ℕ)
  (hn:n=2^2*5^0*3^0*m)
  (c0:m.Coprime 30) (c2:7<= m) (an:¬(11:ℕ)∣m)
  (cb:m<=12):aj n:=by
 subst hn
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd (by decide) an
    | exact b3 rfl
set_option maxHeartbeats 800000 in
theorem iF {n:ℕ} (a b v m:ℕ)
  (hn:n=2^a*5^b*3^v*m)
  (an:m.Coprime 30) (ho:gP a b v m)
  (e4:∀a b v m:ℕ,m.Coprime 30->
    d7 a b v m->aj (2^a*5^b*3^v*m)):
  ch n:=by
 have c2:1<= m:=by
  rcases K m with h0 | h0
  · rw[h0]at an
    exact absurd an (by decide)
  · exact h0
 subst hn
 rcases ho with g4 | en
 ·subst g4
  by_cases e5:m=1
  · subst e5
    simpa only[pow_zero,mul_one,one_mul]using fq a b
  · have cb:7<= m:=iD an c2 e5
    rcases K a with rfl | ha
    · rcases K b with rfl | hb
      ·
        by_cases d0:m%9=1
        ·by_cases ej:55<= m
         ·simpa only[pow_zero,mul_one,one_mul]using
           fX c2 an d0 ej
         ·exact aX
           (fK m (by simp) an cb d0 (by omega))
        ·by_cases hK:13<=(m-1)/9+m%9
         ·simpa only[pow_zero,mul_one,one_mul]using
           ey c2 an d0 hK
         ·exact aX
           (fL m (by simp) an cb d0 hK)
      ·
        simpa only[pow_zero,mul_one,one_mul]using
         gC hb c2 an (gU hb cb)
    · rcases K b with rfl | hb
      ·
        by_cases c0:11∣m\/101∣m
        ·exact aX
          (e4 a 0 0 m an ⟨ha,rfl,c0⟩)
        ·push_neg at c0
         have e3:m.Coprime 11:=
          (((by norm_num:ć 11).coprime_iff_not_dvd).mpr
           c0.1).symm
         have ds:m.Coprime 101:=
          (((by norm_num:ć 101).coprime_iff_not_dvd).mpr
           c0.2).symm
         by_cases g1:3<=a
         ·simpa only[pow_zero,mul_one,one_mul]using
           c7 ha c2 an e3 ds
           (gB g1 cb)
         ·have g5:a<=2:=by omega
          interval_cases a
          ·by_cases eb:29<= m
           ·simpa only[pow_zero,mul_one,one_mul]using
             c7 (a:=1) (by norm_num)
             c2 an e3 ds (gz eb)
           ·exact aX
             (fM m (by simp) an cb c0.1
              (by omega))
          ·by_cases e6:13<= m
           ·simpa only[pow_zero,mul_one,one_mul]using
             c7 (a:=2) (by norm_num)
             c2 an e3 ds (gA e6)
           ·exact aX
             (fN m rfl an cb c0.1 (by omega))
      ·
        simpa only[pow_zero,mul_one,one_mul]using
         gD ha hb c2 an
         (gV ha hb cb)
 ·obtain⟨ha,g2,c0⟩:=en
  subst g2
  exact aX
    (e4 a 0 v m an ⟨ha,rfl,c0⟩)
end o
end A084017src
section A084017R2src
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
end A084017R2src
section SpecA084017src
end SpecA084017src
section PinnedTensrc
namespace bl
open Finset List Nat BigOperators Pointwise
open o
end bl
end PinnedTensrc
end OMA.au
theorem fh:OMA.aU.H2:=by
 intro h1 n a b v m c0 an ho
 exact OMA.au.o.iF a b v m c0 an ho h1
end
section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 32768 in
section
namespace OMA.au
section A084017src
open Classical Finset
open scoped Pointwise
namespace o
theorem dh (a:ℕ):a<=2^a:=by
 induction a with
 | zero=>norm_num
 | succ k ih=>
  calc k+1<=2^k+1:=by omega
    _<=2*2^k:=by
      have:1<=2^k:=S _ _ (by norm_num)
      omega
    _=2^(k+1):=by ring
theorem i0 (b:ℕ):b<=5^b:=by
 induction b with
 | zero=>norm_num
 | succ k ih=>
  calc k+1<=5^k+1:=by omega
    _<=5*5^k:=by
      have:1<=5^k:=S _ _ (by norm_num)
      omega
    _=5^(k+1):=by ring
theorem gL {b:ℕ} (hb:4<=b):8*b+44<=5^b:=by
 induction b,hb using j with
 | base=>norm_num
 | succ k hk ih=>
  have an:5^4<=5^k:=i (by norm_num) hk
  calc 8*(k+1)+44=8*k+44+8:=by ring
    _<=5^k+8:=by omega
    _<=5*5^k:=by omega
    _=5^(k+1):=by ring
theorem gM {b:ℕ} (hb:3<=b):8*b+45<=5^b:=by
 induction b,hb using j with
 | base=>norm_num
 | succ k hk ih=>
  have an:5^3<=5^k:=i (by norm_num) hk
  calc 8*(k+1)+45=8*k+45+8:=by ring
    _<=5^k+8:=by omega
    _<=5*5^k:=by omega
    _=5^(k+1):=by ring
theorem i3 {a:ℕ} (ha:6<=a):4*a+6<=2^a:=by
 induction a,ha using j with
 | base=>norm_num
 | succ k hk ih=>
  have an:2^6<=2^k:=i (by norm_num) hk
  calc 4*(k+1)+6=4*k+6+4:=by ring
    _<=2^k+4:=by omega
    _<=2*2^k:=by omega
    _=2^(k+1):=by ring
theorem i5 {a:ℕ} (ha:6<=a):a+44<=2^a:=by
 induction a,ha using j with
 | base=>norm_num
 | succ k hk ih=>
  have an:2^6<=2^k:=i (by norm_num) hk
  calc k+1+44=k+44+1:=by ring
    _<=2^k+1:=by omega
    _<=2*2^k:=by omega
    _=2^(k+1):=by ring
theorem gJ {a:ℕ} (ha:6<=a):8*a+12<=2^a:=by
 induction a,ha using j with
 | base=>norm_num
 | succ k hk ih=>
  have an:2^6<=2^k:=i (by norm_num) hk
  calc 8*(k+1)+12=8*k+12+8:=by ring
    _<=2^k+8:=by omega
    _<=2*2^k:=by omega
    _=2^(k+1):=by ring
def iO:List (ℕ×ℕ×List ℕ):=[
 (6,0,[12,10,11]),
 (42,0,[16,109,10,19,13,29,50]),
 (66,0,[12,259,10,19,10,11,39]),
 (78,0,[12,209,16,109,10,29,20,17,19]),
 (114,0,[12,309,16,13,29,14,19,10,69,10,69,10,19,10,39]),
 (45,0,[15,29,10,99,10,14,70,19]),
 (63,0,[13,159,16,19,10,12,29,10,19,10,19,20,39,15]),
 (99,0,[16,39,17,40,19,390,11]),
 (117,0,[13,59,12,15,270,11,220,15]),
 (135,0,[15,109,14,99,10,209,10,99,10,49,10,49,20,39,10]),
 (153,0,[14,109,10,19,10,39,10,29,13,410,11,130,12]),
 (171,0,[12,109,10,59,11,239,11,89,18,340,13]),
 (189,0,[16,109,10,59,10,369,17,390,11]),
 (207,0,[13,109,10,509,20,59,10,39,10,11,119,16,11,150,15]),
 (225,0,[15,12,139,10,249,10,119,10,209,10,139,20,59,13,170,17]),
 (261,0,[15,209,12,39,11,89,10,49,10,79,11,820,19]),
 (279,0,[13,209,10,39,11,89,10,149,10,329,12,419,10,19,10,49,11,70,14]),
 (297,0,[12,159,15,40,15,1260,13])
 ]
def iP:List (ℕ×ℕ×List ℕ):=[
 (315,0,[15,209,10,129,11,479,10,259,13,490]),
 (333,0,[12,209,10,129,13,229,17,1080,13]),
 (351,0,[16,209,10,129,10,899,10,19,13,109,10,39,14,330,11]),
 (369,0,[16,199,13,11,120,13,1490,11]),
 (387,0,[16,209,10,16,1010,11,680,11]),
 (405,0,[15,209,10,699,14,1110]),
 (90,1,[12,59,10,29,10,119,10,69,16,150,12]),
 (18,0,[12,39,17,40]),
 (36,0,[14,18,29,20,16,110]),
 (54,0,[12,199,10,19,10,17,39]),
 (72,0,[12,59,10,29,10,17,250]),
 (108,0,[12,59,10,189,17,280]),
 (144,0,[14,16,90,19,10,19,30,19,70,19,360,18,19,50,19,20]),
 (30,1,[16,39,10,39,70]),
 (60,1,[12,29,10,79,16,170,12])
 ]
def iQ:List (ℕ×ℕ×List ℕ):=[
 (120,1,[12,59,10,249,20,29,10,19,10,19,200,12]),
 (240,1,[12,109,10,299,16,770,12]),
 (480,1,[12,29,10,589,10,289,20,459,10,469,10,59,10,29,12,440,14]),
 (15,0,[15,29,17,40]),
 (75,0,[15,17,40,19,20,19,110,13,150,19]),
 (105,0,[15,59,10,59,18,220,12,170]),
 (165,0,[15,109,10,59,10,219,11,430]),
 (195,0,[15,109,10,59,10,169,11,270,12,100,11,230,19]),
 (255,0,[15,109,10,579,10,39,10,11,129,10,139,10,109,12,29,10,59,14,60]),
 (285,0,[15,209,11,39,11,89,10,149,10,179,15,750]),
 (345,0,[15,209,10,129,10,249,12,640,11,120,11,340,19]),
 (435,0,[15,209,10,1029,10,19,10,109,12,89,20,39,12,660])
 ]
def iR:List (ℕ×ℕ×List ℕ):=[
 (465,0,[15,209,11,309,18,840,11,950]),
 (555,0,[15,409,10,89,10,179,10,289,16,659,10,259,17,880]),
 (615,0,[15,409,10,269,10,949,10,849,10,39,15,219,10,39,16,150,15,130]),
 (645,0,[15,409,12,269,10,769,14,1020,11,740])
 ]
def iS:List (ℕ×ℕ×List ℕ):=[
 (705,0,[15,379,17,2350,12,160,11,600,19]),
 (3,0,[21]),
 (21,0,[13,29,16,14,10,19,30,14]),
 (33,0,[13,19,14,59,10,19,30,11,10,19,15]),
 (39,0,[12,29,10,29,10,49,10,19,14,10,19,30,13]),
 (51,0,[16,39,11,19,100,19,10,19,20,11,17,10,17,11]),
 (57,0,[13,39,15,110,19,10,18,19,20,15,10,18,10,19,10,15]),
 (69,0,[12,59,10,49,12,49,12,49,10,49,10,29,10,29,10,19,13]),
 (87,0,[12,59,11,29,10,119,10,59,14,70,11,50,11,10,13]),
 (93,0,[16,59,11,29,10,179,18,90,11,80,11]),
 (111,0,[13,59,14,249,20,29,10,19,10,69,10,49,11,50,15]),
 (123,0,[18,59,11,259,10,29,10,19,10,69,24,150,12]),
 (129,0,[18,59,11,289,12,19,11,69,10,69,10,29,14,90,17]),
 (141,0,[14,109,10,19,10,39,10,169,15,270,12,70,12]),
 (147,0,[13,109,10,19,10,39,12,19,14,420,11,100,14]),
 (159,0,[12,109,11,59,10,239,10,209,20,39,11,50,12,50,13]),
 (177,0,[16,89,17,10,11,50,11,450,11,240,11]),
 (183,0,[16,109,10,59,10,449,20,59,10,39,20,39,13,80,11,30,11]),
 (201,0,[16,109,10,12,490,21,360,11]),
 (213,0,[13,109,10,18,500,11,50,12,360,15])
 ]
def iT:List (ℕ×ℕ×List ℕ):=[
 (219,0,[13,109,10,499,16,11,100,14,350,15]),
 (231,0,[18,109,12,519,10,59,10,39,15,10,129,10,139,10,69,18,60,12]),
 (237,0,[18,109,10,279,17,330,11,270,13,160,17]),
 (249,0,[18,109,12,29,11,970,12,110,17]),
 (267,0,[15,139,14,190,11,40,12,930,19]),
 (273,0,[15,139,12,190,18,1010,19]),
 (291,0,[13,209,10,39,11,89,10,14,130,11,760,11,180,14]),
 (303,0,[13,339,10,479,10,419,10,19,10,109,16,19,14,110,14]),
 (309,0,[12,209,10,129,10,479,10,409,14,220,11,12,60,13]),
 (321,0,[12,209,10,129,10,209,18,700,12,330,13])
 ]
def iU:List (ℕ×ℕ×List ℕ):=[
 (327,0,[12,209,10,129,10,479,12,119,11,510,11,160,13]),
 (339,0,[16,179,17,1070,12,390,11,20,11]),
 (357,0,[16,209,10,129,10,899,10,19,11,109,12,59,17,340,11]),
 (363,0,[14,209,10,1029,12,19,10,109,10,89,20,199,15,130,12]),
 (381,0,[16,209,10,129,10,739,180,11,630,11]),
 (393,0,[16,209,10,17,1030,11,190,21,480,11]),
 (399,0,[16,209,10,129,13,899,10,19,12,109,10,89,20,139,17,120,11,240,11])
 ]
def iV:List (ℕ×ℕ×List ℕ):=[
 (411,0,[13,209,10,929,16,90,18,800,15]),
 (417,0,[13,209,10,959,90,11,190,11,610,15]),
 (429,0,[13,209,12,489,17,550,19,470,18,390,15]),
 (447,0,[13,209,10,1029,11,19,10,109,10,89,10,12,269,10,59,18,420,15]),
 (453,0,[18,209,10,799,11,350,13,80,12,790,12]),
 (471,0,[18,209,11,49,14,1190,12,11,870,17])
 ]
def iW:List (ℕ×ℕ×List ℕ):=[
 (483,0,[18,209,10,589,17,560,12,920,12,100,17]),
 (489,0,[18,209,10,59,14,1180,21,530,12,420,17]),
 (501,0,[18,209,10,1159,10,29,16,830,11,50,11,190,17]),
 (507,0,[18,209,10,1159,12,49,40,13,1060,17]),
 (519,0,[15,409,12,89,10,179,12,89,11,119,18,1690,19])
 ]
def iX:List (ℕ×ℕ×List ℕ):=[
 (537,0,[15,409,11,89,10,179,11,89,10,159,11,30,11,1700,19]),
 (543,0,[15,409,10,89,10,179,12,89,11,199,10,659,10,529,17,540,19]),
 (561,0,[13,409,11,89,10,179,10,289,12,309,17,1510,14]),
 (573,0,[13,409,10,89,10,179,10,289,11,339,14,1200,11,210,11,110,14]),
 (579,0,[13,409,10,89,10,159,13,10,11,280,11,650,11,880,11,360,14])
 ]
def iY:List (ℕ×ℕ×List ℕ):=[
 (591,0,[12,409,10,269,11,949,10,699,11,570,12,30,13]),
 (597,0,[12,409,10,269,10,949,10,719,12,380,13,190,12,30,13]),
 (609,0,[12,409,10,269,10,349,16,590,12,1100,11,190,11,90,13]),
 (627,0,[12,339,18,1280,15,1490,13])
 ]
def iZ:List (ℕ×ℕ×List ℕ):=[
 (633,0,[12,349,13,320,12,940,11,880,11,630,13]),
 (651,0,[12,409,10,269,10,949,10,209,11,1060,13,330,13]),
 (663,0,[12,409,10,269,10,949,10,239,12,860,11,160,13,20,11,360,13]),
 (669,0,[16,409,10,269,11,1189,16,640,11,410,12,390,11])
 ]
def j0:List (ℕ×ℕ×List ℕ):=[
 (681,0,[16,369,18,2100,11,30,11,870,11]),
 (687,0,[16,409,12,269,10,1799,10,39,10,189,610,12,100,11]),
 (699,0,[16,409,10,269,13,499,13,1330,11,960,11]),
 (717,0,[16,409,10,269,10,1319,16,510,16,210,11,830,11])
 ]
def j1:List (ℕ×ℕ×List ℕ):=[
 (723,0,[16,389,17,10,11,260,14,1830,11,1080,11]),
 (741,0,[16,409,10,269,10,1799,10,39,10,219,11,169,13,29,760,11]),
 (753,0,[16,409,10,17,2510,13,810,11])
 ]
def j2:List (ℕ×ℕ×List ℕ):=[
 (759,0,[16,409,10,269,16,1799,11,39,11,219,10,169,10,29,10,69,14,460,11,300,11]),
 (771,0,[16,409,10,19,17,240,11,2790,12,360,11]),
 (777,0,[16,409,18,19,13,240,12,3190,11])
 ]
def j3:List (ℕ×ℕ×List ℕ):=[
 (789,0,[16,409,12,269,10,1799,10,39,10,219,10,169,10,29,11,189,16,340,11,450,11]),
 (807,0,[13,409,11,939,14,1160,12,410,11,1080,15]),
 (813,0,[13,1339,17,1170,15,1480,15,40,15])
 ]
def j4:List (ℕ×ℕ×List ℕ):=[
 (831,0,[13,409,12,2069,10,39,10,219,12,169,10,29,12,339,18,860,15]),
 (843,0,[13,409,10,1939,12,580,12,1060,11,190,15]),
 (849,0,[13,409,10,1949,17,150,12,950,12,750,15])
 ]
def j5:List (ℕ×ℕ×List ℕ):=[
 (861,0,[13,409,16,1019,17,1300,14,1550,15]),
 (867,0,[13,409,10,2069,10,39,10,219,10,169,12,29,10,489,11,570,12,310,15]),
 (879,0,[13,409,10,2069,10,39,10,219,10,169,12,29,11,529,18,910,15])
 ]
def j6:List (ℕ×ℕ×List ℕ):=[
 (897,0,[18,409,12,589,11,1900,12,1550,11,12]),
 (903,0,[18,409,13,2109,10,219,12,169,10,29,10,539,10,529,10,59,17,430,12]),
 (921,0,[18,409,10,99,14,2220,12,190,11,1640,11,17])
 ]
def j7:List (ℕ×ℕ×List ℕ):=[
 (933,0,[18,409,10,2179,17,1990,11,60,17]),
 (939,0,[18,409,10,2199,14,290,11,1770,17])
 ]
def j8:List (ℕ×ℕ×List ℕ):=[
 (951,0,[18,409,10,119,12,2400,12,1060,11,730,17]),
 (957,0,[18,409,10,1179,12,1140,14,190,15,1830,17])
 ]
def j9:List (ℕ×ℕ×List ℕ):=[
 (969,0,[18,409,11,129,11,2360,11,560,11,980,11,360,17]),
 (987,0,[18,409,10,2329,11,14,150,12,20,11,1980,17])
 ]
def ja:List (ℕ×ℕ×List ℕ):=[
 (993,0,[18,409,12,2329,10,169,10,29,11,539,10,419,14,560,11,480,17]),
 (1011,0,[18,409,11,1269,17,1050,11,730,11,1100,11,450,17])
 ]
def jb:List (ℕ×ℕ×List ℕ):=[
 (1023,0,[18,409,10,2329,12,169,10,29,11,539,10,529,10,19,440,12,630,17]),
 (1029,0,[15,819,10,179,10,359,11,169,11,219,1510,11,1680,11,180,19])
 ]
def jc:List (ℕ×ℕ×List ℕ):=[
 (1041,0,[15,569,12,420,12,350,11,560,11,3010,11,240,19]),
 (1047,0,[15,569,15,420,11,350,12,3660,12,190,19])
 ]
def jd:List (ℕ×ℕ×List ℕ):=[
 (1059,0,[15,579,14,230,11,700,11,1720,11,2020,19]),
 (1077,0,[15,819,11,179,10,359,10,169,10,399,10,1099,17,220,11,1680,11,420,19])
 ]
def je:List (ℕ×ℕ×List ℕ):=[
 (1083,0,[15,819,10,179,10,359,10,169,11,399,12,1329,10,999,13,760,14,370,19]),
 (1101,0,[13,819,10,179,10,359,10,569,11,549,17,2460,11,510,11,20,14])
 ]
def jf:List (ℕ×ℕ×List ℕ):=[
 (1113,0,[13,819,10,179,12,359,17,569,10,569,17,3050,14]),
 (1119,0,[13,819,11,179,11,359,11,569,10,1329,10,1689,10,79,22,540,14])
 ]
def jg:List (ℕ×ℕ×List ℕ):=[
 (1137,0,[13,819,11,179,11,359,10,569,12,629,15,2460,11,640,14]),
 (1149,0,[13,819,10,179,10,359,10,569,11,659,14,660,12,2470,14])
 ]
def jh:List (ℕ×ℕ×List ℕ):=[
 (1167,0,[14,819,10,179,10,359,10,1899,10,1689,10,79,10,209,16,220,14,350,12]),
 (1173,0,[14,819,11,179,10,359,11,1269,18,3220,12])
 ]
def ji:List (ℕ×ℕ×List ℕ):=[
 (1191,0,[12,819,10,539,10,1899,10,69,18,1610,11,510,13,340,11,120,13]),
 (1221,0,[12,1359,11,1899,10,1509,13,1320,13]),
 (12,0,[12,19,11,30]),
 (24,0,[14,18,19,17,10,29,12,40]),
 (48,0,[16,19,28,10,19,100,18,70]),
 (96,0,[16,19,18,30,19,20,19,210,17,160])
 ]
def jq:List (ℕ×ℕ×List ℕ):=
 iO++iP++iQ++iR++iS++iT++iU++iV++iW++iX++iY++iZ++j0++j1++j2++j3++j4++j5++j6++j7++j8++j9++ja++jb++jc++jd++je++jf++jg++jh++ji
def aM (n:ℕ):ℕ×List ℕ:=
 match jq.find? (fun t=>t.1==n)with
 | some (_,z,R)=>(z,let H:=R.flatMap (fun p=>Q (p/10) (p%10));H++H.reverse.drop ((n-z)%2))
 | none=>(0,[])
def cq (x:ℕ):ℕ:=((G 10 x).takeWhile (· =0)).length
abbrev iy (n z:ℕ) (L:List ℕ):Prop:=
 (∀x∈L,x<10)/\L≠[]/\L.getLast? ≠some 0
  /\L.Palindrome/\L.length+z=n
  /\z=cq n/\n∣H 10 L*10^z/\n∣L.sum
theorem aa {n:ℕ}
  (h:decide (iy n (aM n).1 (aM n).2)=true):
  ∃P z:ℕ,P≠0
    /\z=cq n
    /\(G 10 P).Palindrome
    /\(G 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(G 10 P).sum:=by
 obtain⟨d0,e3,ds,c2,hlen,cb,c0,hσ⟩:=
  of_decide_eq_true h
 have hlast:∀h':(aM n).2≠[],((aM n).2).getLast h'≠0:=by
  intro h' hh
  apply ds
  rw[List.getLast?_eq_getLast_of_ne_nil h']
  rw[hh]
 have an:G 10 (H 10 (aM n).2)=(aM n).2:=
  ą 10 (by norm_num) _ d0 hlast
 refine⟨H 10 (aM n).2,(aM n).1, ?_,cb, ?_, ?_, ?_, ?_⟩
 ·intro h0
  rw[h0,t]at an
  exact e3 an.symm
 ·rw[an];exact c2
 ·rw[an];exact hlen
 ·exact c0
 ·rw[an];exact hσ
def i8 (a b v m:ℕ):Prop:=
 (a=0/\2<=v/\v<=4
    /\¬(8*b+44<=5^b*m*3^(v-2))/\(b≠0\/m≠1))
 \/(1<=a/\1<=b/\2<=v/\v<=4
    /\¬(36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)))
 \/(1<=a/\b=0/\2<=v/\v<=4
    /\¬(4*a+6<=2^a*3^(v-2)*m))
 \/(1<=a/\1<=b/\v=1
    /\¬(4*m+39+36*2^(a-2)+(a+b)
        <=2*(2^a*5^b*m)))
 \/(a=0/\1<=b/\v=1/\¬(4*m+8*b+41<=5^b*m))
 \/(a=0/\b=0/\v=1/\¬(8*((m-1)/9+1)+41<= m))
 \/(2<=a/\b=0/\v=1
    /\¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)))
 \/(a=1/\b=0/\v=1/\¬(8*((m-1)/9+1)+18<=2*m))
abbrev ag (n:ℕ):Prop:=
 ∃P z:ℕ,P≠0
  /\z=cq n
  /\(G 10 P).Palindrome
  /\(G 10 P).length+z=n
  /\n∣P*10^z
  /\n∣(G 10 P).sum
theorem fC {n:ℕ} (b m:ℕ)
  (hn:n=2^0*5^b*3^2*m)
  (c0:m.Coprime 30) (ds:1<= m) (d0:b<=3) (e4:m<=70)
  (an:¬(8*b+44<=5^b*m*3^(2-2)))
  (c2:b≠0\/m≠1):
  ag n:=by
 have e3:(3:ℕ)^(2-2)=1:=by norm_num
 rw[e3]at an
 interval_cases b
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=43:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=10:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=2:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  omega
theorem fD {n:ℕ} (b m:ℕ)
  (hn:n=2^0*5^b*3^3*m)
  (c0:m.Coprime 30) (ds:1<= m) (d0:b<=3) (e4:m<=70)
  (an:¬(8*b+44<=5^b*m*3^(3-2)))
  (c2:b≠0\/m≠1):
  ag n:=by
 have e3:(3:ℕ)^(3-2)=3:=by norm_num
 rw[e3]at an
 interval_cases b
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=14:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=3:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  omega
 ·have h:=lt_of_not_ge an
  norm_num at h
  omega
theorem fE {n:ℕ} (b m:ℕ)
  (hn:n=2^0*5^b*3^4*m)
  (c0:m.Coprime 30) (ds:1<= m) (d0:b<=3) (e4:m<=70)
  (an:¬(8*b+44<=5^b*m*3^(4-2)))
  (c2:b≠0\/m≠1):
  ag n:=by
 have e3:(3:ℕ)^(4-2)=9:=by norm_num
 rw[e3]at an
 interval_cases b
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=4:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  have cb:m<=1:=by omega
  interval_cases m<;>
    first
      | exact absurd c0 (by decide)
      | exact absurd an (by decide)
      | exact absurd c2 (by decide)
      |(subst hn;exact aa rfl)
 ·have h:=lt_of_not_ge an
  norm_num at h
  omega
 ·have h:=lt_of_not_ge an
  norm_num at h
  omega
theorem hJ {n:ℕ} (b v m:ℕ)
  (hn:n=2^1*5^b*3^v*m)
  (c0:m.Coprime 30) (cb:1<= m) (hb:1<=b) (c2:b<=1)
  (ds:2<=v) (e3:v<=4) (d0:m<=9)
  (an:¬(36*2^(1-2)<=2*(2^1*5^b*3^(v-2)*m))):
  ag n:=by
 interval_cases v<;>interval_cases b<;>interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem fF {n:ℕ} (v m:ℕ)
  (hn:n=2^1*5^0*3^v*m)
  (c0:m.Coprime 30) (c2:1<= m)
  (d0:2<=v) (ds:v<=4) (cb:m<=26)
  (an:¬(4*1+6<=2^1*3^(v-2)*m)):
  ag n:=by
 interval_cases v<;>interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem fG {n:ℕ} (v m:ℕ)
  (hn:n=2^2*5^0*3^v*m)
  (c0:m.Coprime 30) (c2:1<= m)
  (d0:2<=v) (ds:v<=4) (cb:m<=26)
  (an:¬(4*2+6<=2^2*3^(v-2)*m)):
  ag n:=by
 interval_cases v<;>interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem fH {n:ℕ} (v m:ℕ)
  (hn:n=2^3*5^0*3^v*m)
  (c0:m.Coprime 30) (c2:1<= m)
  (d0:2<=v) (ds:v<=4) (cb:m<=26)
  (an:¬(4*3+6<=2^3*3^(v-2)*m)):
  ag n:=by
 interval_cases v<;>interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem fI {n:ℕ} (v m:ℕ)
  (hn:n=2^4*5^0*3^v*m)
  (c0:m.Coprime 30) (c2:1<= m)
  (d0:2<=v) (ds:v<=4) (cb:m<=26)
  (an:¬(4*4+6<=2^4*3^(v-2)*m)):
  ag n:=by
 interval_cases v<;>interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem fJ {n:ℕ} (v m:ℕ)
  (hn:n=2^5*5^0*3^v*m)
  (c0:m.Coprime 30) (c2:1<= m)
  (d0:2<=v) (ds:v<=4) (cb:m<=26)
  (an:¬(4*5+6<=2^5*3^(v-2)*m)):
  ag n:=by
 interval_cases v<;>interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem hO {n:ℕ} (a m:ℕ)
  (hn:n=2^a*5^1*3^1*m)
  (c2:m.Coprime 30) (d0:1<= m)
  (ha:1<=a) (cb:a<=5)
  (c0:m*(10*2^a-4)<36*2^(a-2)+a+40)
  (an:¬(4*m+39+36*2^(a-2)+(a+1)
      <=2*(2^a*5^1*m))):
  ag n:=by
 interval_cases a<;>
  (norm_num at c0
   have ds:m<=6:=by omega
   interval_cases m<;>
     first
       | exact absurd c2 (by decide)
       | exact absurd an (by decide)
       |(subst hn;exact aa rfl))
theorem hQ {n:ℕ} (b m:ℕ)
  (hn:n=2^0*5^b*3^1*m)
  (c0:m.Coprime 30) (d0:1<= m)
  (hb:1<=b) (cb:b<=2)
  (c2:5^b*m<4*m+8*b+41)
  (an:¬(4*m+8*b+41<=5^b*m)):
  ag n:=by
 interval_cases b<;>
  (norm_num at c2
   have ds:m<=48:=by omega
   interval_cases m<;>
     first
       | exact absurd c0 (by decide)
       | exact absurd an (by decide)
       |(subst hn;exact aa rfl))
theorem gd {n:ℕ} (m:ℕ)
  (hn:n=2^0*5^0*3^1*m)
  (c0:m.Coprime 30) (cb:1<= m) (c2:m<91)
  (an:¬(8*((m-1)/9+1)+41<= m)):
  ag n:=by
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem gf {n:ℕ} (m:ℕ)
  (hn:n=2^0*5^0*3^1*m)
  (c0:m.Coprime 30) (cb:91<= m) (c2:m<181)
  (an:¬(8*((m-1)/9+1)+41<= m)):
  ag n:=by
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem gg {n:ℕ} (m:ℕ)
  (hn:n=2^0*5^0*3^1*m)
  (c0:m.Coprime 30) (cb:181<= m) (c2:m<271)
  (an:¬(8*((m-1)/9+1)+41<= m)):
  ag n:=by
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem gh {n:ℕ} (m:ℕ)
  (hn:n=2^0*5^0*3^1*m)
  (c0:m.Coprime 30) (cb:271<= m) (c2:m<361)
  (an:¬(8*((m-1)/9+1)+41<= m)):
  ag n:=by
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem gj {n:ℕ} (m:ℕ)
  (hn:n=2^0*5^0*3^1*m)
  (c0:m.Coprime 30) (cb:361<= m) (c2:m<=450)
  (an:¬(8*((m-1)/9+1)+41<= m)):
  ag n:=by
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem hY {n:ℕ} (a m:ℕ)
  (hn:n=2^a*5^0*3^1*m)
  (c0:m.Coprime 30) (d0:1<= m)
  (ha:2<=a) (cb:a<=5)
  (c2:3*(2^a*m)<4*m+2^a+8*a+8+2^a*m)
  (an:¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m))):
  ag n:=by
 interval_cases a<;>
  (norm_num at c2
   have ds:m<=6:=by omega
   interval_cases m<;>
     first
       | exact absurd c0 (by decide)
       | exact absurd an (by decide)
       |(subst hn;exact aa rfl))
theorem gF {n:ℕ} (m:ℕ)
  (hn:n=2^1*5^0*3^1*m)
  (c0:m.Coprime 30) (c2:1<= m) (cb:m<=27)
  (an:¬(8*((m-1)/9+1)+18<=2*m)):
  ag n:=by
 interval_cases m<;>
  first
    | exact absurd c0 (by decide)
    | exact absurd an (by decide)
    |(subst hn;exact aa rfl)
theorem iL {n:ℕ} (a b v m:ℕ)
  (hn:n=2^a*5^b*3^v*m)
  (c2:m.Coprime 30) (hN:i8 a b v m):
  ag n:=by
 have c0:1<= m:=by
  rcases K m with h0 | h0
  · rw[h0]at c2
    exact absurd c2 (by decide)
  · exact h0
 rcases hN with h3 | h4 | h5 | h6 | h7 | h8 | h9 | hS
 ·
  obtain⟨ej,e3,e4,an,hz⟩:=h3
  subst ej
  have hle:5^b*m*3^(v-2)<=8*b+43:=by omega
  have eb:b<=3:=by
    by_contra iv
    push_neg at iv
    have g2:8*b+44<=5^b:=gL (by omega)
    have ht:5^b<=5^b*m*3^(v-2):=by
      have h2:1<= m*3^(v-2):=
        ü c0 (pow_pos (by norm_num) _)
      calc 5^b=5^b*1:=by ring
        _<=5^b*(m*3^(v-2)):=À _ h2
        _=5^b*m*3^(v-2):=by ring
    omega
  have cb:m<=70:=by
    have h2:m<=5^b*m*3^(v-2):=by
      have hp:1<=5^b*3^(v-2):=
        ü (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      calc m=1*m*1:=by ring
        _<=5^b*m*3^(v-2):=by
         apply k
         ·exact k
           (S _ _ (by norm_num)) (le_refl m)
         ·exact S _ _ (by norm_num)
    omega
  interval_cases v
  · exact fC b m hn c2 c0 eb cb an hz
  · exact fD b m hn c2 c0 eb cb an hz
  · exact fE b m hn c2 c0 eb cb an hz
 ·
  obtain⟨ha,hb,e3,e4,an⟩:=h4
  have d0:2*(2^a*5^b*3^(v-2)*m)<36*2^(a-2):=by
    omega
  have en:a=1:=by
    rcases Å a 2 with h' | h'
    · omega
    · exfalso
      have hpow:2^a=4*2^(a-2):=by
        conv_lhs=>rw[show a=a-2+2 by omega]
        rw[pow_add]
        ring
      have hV:(5:ℕ)<=5^b:=by
        calc(5:ℕ)=5^1:=by norm_num
         _<=5^b:=i (by norm_num) hb
      have jA:40*2^(a-2)
         <=2*(2^a*5^b*3^(v-2)*m):=by
        rw[hpow]
        have e:2*(4*2^(a-2)*5^b*3^(v-2)*m)
          =8*2^(a-2)*(5^b*3^(v-2)*m):=by ring
        rw[e]
        have h2:5<=5^b*3^(v-2)*m:=by
         have hp:1<=3^(v-2)*m:=
          ü (pow_pos (by norm_num) _) c0
         calc(5:ℕ)=5*1:=by ring
          _<=5^b*(3^(v-2)*m):=
           k hV hp
          _=5^b*3^(v-2)*m:=by ring
        calc 40*2^(a-2)=8*2^(a-2)*5:=by ring
         _<=8*2^(a-2)*(5^b*3^(v-2)*m):=
          À _ h2
      omega
  subst en
  have hv:b<=1:=by
    by_contra g5
    push_neg at g5
    have hC:(25:ℕ)<=5^b:=by
      calc(25:ℕ)=5^2:=by norm_num
        _<=5^b:=i (by norm_num) (by omega)
    have ht:5^b<=5^b*3^(v-2)*m:=by
      have h2:1<=3^(v-2)*m:=
        ü (pow_pos (by norm_num) _) c0
      calc 5^b=5^b*1:=by ring
        _<=5^b*(3^(v-2)*m):=À _ h2
        _=5^b*3^(v-2)*m:=by ring
    have h9:5^b*3^(v-2)*m<9:=by
      have e:36*2^((1:ℕ)-2)=36:=by norm_num
      rw[e]at d0
      have e2:2*(2^1*5^b*3^(v-2)*m)
         =4*(5^b*3^(v-2)*m):=by ring
      rw[e2]at d0
      omega
    omega
  have h9:5^b*3^(v-2)*m<9:=by
    have e:36*2^((1:ℕ)-2)=36:=by norm_num
    rw[e]at d0
    have e2:2*(2^1*5^b*3^(v-2)*m)
        =4*(5^b*3^(v-2)*m):=by ring
    rw[e2]at d0
    omega
  have cb:m<=9:=by
    have h2:m<=5^b*3^(v-2)*m:=by
      have hp:1<=5^b*3^(v-2):=
        ü (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      calc m=1*m:=by ring
        _<=(5^b*3^(v-2))*m:=mul_le_mul_left hp m
        _=5^b*3^(v-2)*m:=by ring
    omega
  exact hJ b v m hn c2 c0 hb hv e3 e4 cb an
 ·
  obtain⟨ha,e6,e3,e4,an⟩:=h5
  subst e6
  have hle:2^a*3^(v-2)*m<4*a+6:=by omega
  have g4:a<=5:=by
    by_contra g1
    push_neg at g1
    have g2:4*a+6<=2^a:=i3 (by omega)
    have ht:2^a<=2^a*3^(v-2)*m:=by
      have h2:1<=3^(v-2)*m:=
        ü (pow_pos (by norm_num) _) c0
      calc 2^a=2^a*1:=by ring
        _<=2^a*(3^(v-2)*m):=À _ h2
        _=2^a*3^(v-2)*m:=by ring
    omega
  have cb:m<=26:=by
    have h2:m<=2^a*3^(v-2)*m:=by
      have hp:1<=2^a*3^(v-2):=
        ü (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      calc m=1*m:=by ring
        _<=(2^a*3^(v-2))*m:=mul_le_mul_left hp m
        _=2^a*3^(v-2)*m:=by ring
    omega
  interval_cases a
  · exact fF v m hn c2 c0 e3 e4 cb an
  · exact fG v m hn c2 c0 e3 e4 cb an
  · exact fH v m hn c2 c0 e3 e4 cb an
  · exact fI v m hn c2 c0 e3 e4 cb an
  · exact fJ v m hn c2 c0 e3 e4 cb an
 ·
  obtain⟨ha,hb,ds,an⟩:=h6
  subst ds
  have d0:2*(2^a*5^b*m)
      <4*m+39+36*2^(a-2)+(a+b):=by
    omega
  have hv:b=1:=by
    rcases Å b 2 with iz | iz
    · omega
    · exfalso
      have ho:m*(2*(2^a*5^b)-4)
         =2*(2^a*5^b*m)-4*m:=by
        rw[ė];congr 1<;>ring
      have hU:4*m<=2*(2^a*5^b*m):=by
        have h2:(4:ℕ)<=2*(2^a*5^b):=by
         have ih:(2:ℕ)<=2^a:=by
          calc(2:ℕ)=2^1:=by norm_num
           _<=2^a:=i (by norm_num) ha
         have hE:(1:ℕ)<=5^b:=S _ _ (by norm_num)
         calc(4:ℕ)=2*(2*1):=by norm_num
          _<=2*(2^a*5^b):=
           À _ (k ih hE)
        calc 4*m<=(2*(2^a*5^b))*m:=
              mul_le_mul_left h2 m
         _=2*(2^a*5^b*m):=by ring
      have hr:m*(2*(2^a*5^b)-4)
         <36*2^(a-2)+a+b+39:=by
        omega
      have g2:2*(2^a*5^b)-4
         <= m*(2*(2^a*5^b)-4):=by
        calc 2*(2^a*5^b)-4
          =1*(2*(2^a*5^b)-4):=(ŉ _).symm
         _<= m*(2*(2^a*5^b)-4):=
          k c0 (le_refl _)
      have jx:2*(2^a*5^b)-4
         <36*2^(a-2)+a+b+39:=by
        omega
      have jy:36*2^(a-2)<=36*2^a:=
        À _
         (i (by norm_num) (ŏ a 2))
      have hA:2*(2^a*5^b)<36*2^a+a+b+43:=by
        omega
      have g5:b<=2:=by
        by_contra eb
        push_neg at eb
        have hC:(125:ℕ)<=5^b:=by
         calc(125:ℕ)=5^3:=by norm_num
          _<=5^b:=i (by norm_num) (by omega)
        have hab:a+b+43<=2^a*5^b:=by
         have jv:a<=2^a:=dh a
         have jw:b<=5^b:=i0 b
         have jF:(44:ℕ)<=(2^a-1)*(5^b-1):=by
          have hT:(2:ℕ)<=2^a:=by
           calc(2:ℕ)=2^1:=by norm_num
            _<=2^a:=i (by norm_num) ha
          have h1:(1:ℕ)<=2^a-1:=by omega
          have h2:(124:ℕ)<=5^b-1:=by omega
          calc(44:ℕ)<=1*124:=by norm_num
           _<=(2^a-1)*(5^b-1):=k h1 h2
         have jz:2^a+5^b+43<=2^a*5^b:=by
          have e1:2^a*5^b=2^a*(5^b-1)+2^a:=by
           have h:5^b=5^b-1+1:=by omega
           conv_lhs=>rw[h]
           rw[Ū,ņ]
          have e2:2^a*(5^b-1)
            =(2^a-1)*(5^b-1)+(5^b-1):=by
           have h:2^a=2^a-1+1:=by omega
           conv_lhs=>rw[h]
           rw[Ĳ,ŉ]
          omega
         omega
        have jB:2^a*5^b<36*2^a:=by omega
        have hB:125*2^a<=2^a*5^b:=by
         calc 125*2^a<=5^b*2^a:=
               k hC (le_refl _)
          _=2^a*5^b:=by ring
        have jD:(1:ℕ)<=2^a:=S _ _ (by norm_num)
        omega
      have hl:b=2->False:=by
        intro hl
        subst hl
        have en:a=1:=by
         have e5:(5:ℕ)^2=25:=by norm_num
         rw[e5]at hA
         have e:2*(2^a*25)=50*2^a:=by ring
         rw[e]at hA
         have jC:14*2^a<a+45:=by omega
         rcases Å a 2 with h' | h'
         ·omega
         ·exfalso
          have hle:a<=2^a:=dh a
          have h4:(4:ℕ)<=2^a:=by
           calc(4:ℕ)=2^2:=by norm_num
            _<=2^a:=i (by norm_num) h'
          omega
        subst en
        have e:(2:ℕ)^((1:ℕ)-2)=1:=by norm_num
        rw[e]at hr
        norm_num at hr
        omega
      exact hl (by omega)
  subst hv
  have e5:(5:ℕ)^1=5:=by norm_num
  rw[e5]at d0
  have hR:2*(2^a*5*m)=10*(2^a*m):=by ring
  rw[hR]at d0
  have hU:4*m<=10*(2^a*m):=by
    have h2:(4:ℕ)<=10*2^a:=by
      have:(1:ℕ)<=2^a:=S _ _ (by norm_num)
      omega
    calc 4*m<=(10*2^a)*m:=mul_le_mul_left h2 m
      _=10*(2^a*m):=by ring
  have g4:a<=5:=by
    rcases Å a 2 with h' | h'
    · omega
    · by_contra g1
      push_neg at g1
      have g2:a+44<=2^a:=i5 (by omega)
      have jt:36*2^(a-2)<=9*2^a:=by
        have e:2^a=4*2^(a-2):=by
         conv_lhs=>rw[show a=a-2+2 by omega]
         rw[pow_add]
         ring
        calc 36*2^(a-2)=9*(4*2^(a-2)):=by ring
         _<=9*2^a:=le_of_eq (by rw[e])
      have ho:m*(10*2^a-4)
         =10*(2^a*m)-4*m:=by
        rw[ė];congr 1<;>ring
      have hr:m*(10*2^a-4)<9*2^a+a+40:=by
        omega
      have hK:10*2^a-4<= m*(10*2^a-4):=by
        calc 10*2^a-4=1*(10*2^a-4):=
              (ŉ _).symm
         _<= m*(10*2^a-4):=k c0 (le_refl _)
      omega
  have hM:m*(10*2^a-4)<36*2^(a-2)+a+40:=by
    have ho:m*(10*2^a-4)=10*(2^a*m)-4*m:=by
      rw[ė];congr 1<;>ring
    omega
  exact hO a m hn c2 c0 ha g4 hM an
 ·
  obtain⟨ej,hb,ds,an⟩:=h7
  subst ej
  subst ds
  have d0:5^b*m<4*m+8*b+41:=by omega
  have g5:b<=2:=by
    by_contra eb
    push_neg at eb
    have g2:8*b+45<=5^b:=gM (by omega)
    have hB:(125:ℕ)<=5^b:=by
      calc(125:ℕ)=5^3:=by norm_num
        _<=5^b:=i (by norm_num) (by omega)
    have ju:125*m<=5^b*m:=mul_le_mul_left hB m
    have ht:5^b<=5^b*m:=by
      calc 5^b=5^b*1:=by ring
        _<=5^b*m:=À _ c0
    have jr:2<= m:=by omega
    have jE:2*(5:ℕ)^b<=(5:ℕ)^b*m:=by
      calc 2*(5:ℕ)^b=(5:ℕ)^b*2:=by ring
        _<=(5:ℕ)^b*m:=À _ jr
    omega
  exact hQ b m hn c2 c0 hb g5 d0 an
 ·
  obtain⟨ej,e6,ds,an⟩:=h8
  subst ej
  subst e6
  subst ds
  have cb:m<=450:=by omega
  rcases Å m 91 with hu | hu
  · exact gd m hn c2 c0 hu an
  · rcases Å m 181 with g6 | g6
    · exact gf m hn c2 hu g6 an
    · rcases Å m 271 with g7 | g7
      · exact gg m hn c2 g6 g7 an
      · rcases Å m 361 with hh | hh
        ·exact gh m hn c2 g7 hh an
        ·exact gj m hn c2 hh cb an
 ·
  obtain⟨ha,e6,ds,an⟩:=h9
  subst e6
  subst ds
  have d0:3*(2^a*m)<4*m+2^a+8*a+8+2^a*m:=by
    omega
  have g4:a<=5:=by
    by_contra g1
    push_neg at g1
    have g2:8*a+12<=2^a:=gJ (by omega)
    have hX:2*(2^a*m)-4*m<2^a+8*a+8:=by
      have h4:4*m<=3*(2^a*m):=by
        have hF:(4:ℕ)<=3*2^a:=by
         have hT:(4:ℕ)<=2^a:=by
          calc(4:ℕ)=2^2:=by norm_num
           _<=2^a:=i (by norm_num) ha
         omega
        calc 4*m<=(3*2^a)*m:=mul_le_mul_left hF m
         _=3*(2^a*m):=by ring
      omega
    have ho:m*(2*2^a-4)=2*(2^a*m)-4*m:=by
      rw[ė];congr 1<;>ring
    have hK:2*2^a-4<= m*(2*2^a-4):=by
      calc 2*2^a-4=1*(2*2^a-4):=(ŉ _).symm
        _<= m*(2*2^a-4):=k c0 (le_refl _)
    omega
  exact hY a m hn c2 c0 ha g4 d0 an
 ·
  obtain⟨en,e6,ds,an⟩:=hS
  subst en
  subst e6
  subst ds
  have cb:m<=27:=by omega
  exact gF m hn c2 c0 cb an
variable {m:ℕ} [NeZero m]
variable {M:ℕ} [NeZero M]
end o
end A084017src
end OMA.au
theorem fi:OMA.aU.H3:=by
 intro n a b v m c0 an hf
 exact OMA.au.o.iL a b v m c0 an hf
end
end
end
section
open Finset renaming range->𝒥,sum_congr->𝒴,mem_add->𝒾,mem_range->𝓋,mem_singleton_self->𝓌,mem_singleton->𝓎,add_mem_add->𝓗,sum_range_succ->𝓜,mul_sum->𝓡,sum_add_distrib->𝓺,mem_insert->𝔓,univ->𝔜,card_le_card->𝔣,eq_of_subset_of_card_le->𝔰,add_subset_add_left->𝔸,sum_range_reflect->𝔾,card_singleton->𝕌,sum_subset->𝕗,mem_image->𝕚,mem_univ->𝕝,sum_empty->𝕾,ssubset_iff_subset_ne->𝕿,range_zero->𝖀,image->𝖁,eq_univ_of_card->𝖂,eq_univ_iff_forall->𝖃,card_univ->𝖄,card_lt_card->𝖅,card_le_univ->𝖆,card_image_of_injective->𝖇,add_subset_add->𝖈
open Function renaming update_of_ne->𝕁,update_self->𝕆,update->𝕽
open List renaming replicate->𝒞,length_append->𝒬,range->𝒯,eq_of_mem_replicate->𝒱,mem_append->𝒳,length_reverse->𝓀,length_range->𝓆,length_replicate->𝓇,length_map->𝓍,sum_append->𝓣,append_eq_nil_iff->𝓩,sum_replicate->𝓳,mem_replicate->𝓴,reverse_append->𝓹,head?_append->𝓿,append_assoc->𝔔,sum_reverse->𝔗,mem_reverse->𝔘,head?_eq_some_head->𝔙,reverse_replicate->𝔚,replicate_succ->𝔨,mem_singleton->𝔮,range_succ->𝔶,sum_cons->𝕂,map_cons->𝕃,mem_map->𝕍,length_singleton->𝕐,reverse_reverse->𝕔,reverse_cons->𝕜,length_cons->𝕣,cons_append->𝕤,map_append->𝕨,sum_nil->𝕰,map_nil->𝕱,singleton_append->𝖉,reverse_nil->𝖊,reverse_ne_nil_iff->𝖋,replicate_eq_nil_iff->𝖌,range_zero->𝖍,range_add->𝖎,not_mem_nil->𝖏,nil_append->𝖐,mem_cons_self->𝖑,mem_cons_of_mem->𝖒,mem_cons->𝖓,map_singleton->𝖔,map->𝖕,length_eq_zero_iff->𝖖,getLast_replicate->𝖗,getLast_map->𝖘,getLast_eq_iff_getLast?_eq_some->𝖙,getLast_append_of_right_ne_nil->𝖚,getLast?_reverse->𝖛,getLast?_append->𝖜,getElem_reverse->𝖝,getElem_range->𝖞,getElem_map->𝖟,ext_getElem->Ā
open List.Palindrome renaming of_reverse_eq->𝓫,append_reverse->𝔛
open Nat renaming ofDigits->𝒜,digits->𝒢,Coprime->𝒦,mul_le_mul_left->𝒩,sub_add_cancel->𝒪,le_mul_of_pos_right->𝒰,succ_eq_add_one->𝒲,mul_le_mul_right->𝒶,pow_le_pow_right->𝒸,ModEq->𝒹,cast_mul->𝒻,dvd_add->𝒿,prime_two->𝓂,mod_lt->𝓃,base_pow_length_digits_le->𝓅,div_add_mod->𝓈,pow_le_pow_left->𝓉,lt_two_pow_self->𝓊,one_le_pow->𝓐,dvd_mul_right->𝓑,not_even_iff_odd->𝓒,pow_succ'->𝓓,pow_lt_pow_iff_right->𝓔,dvd_mul_left->𝓖,lt_or_ge->𝓘,eq_zero_or_pos->𝓙,modEq_zero_iff_dvd->𝓚,le_mul_of_pos_left->𝓛,coprime_mul_iff_left->𝓠,mul_le_mul->𝓢,ofDigits_append_replicate_zero->𝓧,dvd_of_mod_eq_zero->𝓪,mul_pos->𝓭,cast_ofNat->𝓮,mul_succ->𝓰,cast_add->𝓱,mod_eq_zero_of_dvd->𝓲,pos_of_ne_zero->𝓵,sub_eq_zero_of_le->𝓶,cast_sum->𝓸,sub_zero->𝓻,mod_mod_of_dvd->𝓼,mod_modEq->𝓾,ofDigits_cons->𝔀,zero_le->𝔂,add_mul->𝔃,divMaxPow_mul_pow_padicValNat->𝔇,cast_sub->𝔈,Prime->𝔉,sub_le->𝔊,mul_dvd_mul_left->𝔍,zero_add->𝔎,gcd_comm->𝔏,coprime_mul_iff_right->𝔖,max_eq_left->𝔞,not_dvd_divMaxPow->𝔢,mul_one->𝔤,dvd_gcd->𝔥,prime_five->𝔦,div_le_div_right->𝔧,ofDigits_digits->𝔩,ofDigits_append->𝔪,mul_left_cancel->𝔫,mul_div_cancel'->𝔬,cast_zero->𝔭,modEq_iff_dvd'->𝔯,divisors->𝔱,cast_pow->𝔲,mod_eq_of_lt->𝔴,gcd_mul_left->𝔵,digits_ne_nil_iff_ne_zero->𝔷,coprime_iff_gcd_eq_one->𝕀,modEq_nine_digits_sum->𝕄,divMaxPow->𝕊,mod_self->𝕏,mul_dvd_mul_right->𝕒,gcd_self_add_left->𝕓,mul_sub->𝕕,mul_add->𝕖,digits_ofDigits->𝕘,digits_lt_base'->𝕙,mul_div_cancel->𝕛,succ_le_of_lt->𝕟,gcd_eq_gcd_ab->𝕠,gcd_dvd_right->𝕡,add_mod_right->𝕢,mem_divisors->𝕥,gcd_dvd_left->𝕦,coprime_comm->𝕧,prime_three->𝕩,mul_dvd_mul->𝕪,min_le_left->𝕫,digits_def'->𝕬,add_le_add->𝕮,mul_assoc->𝕯,sub_self->𝕲,pow_succ->𝕳,min_zero->𝕴,add_zero->𝕵,mod_mod->𝕷,cast_id->𝕸
open Nat.Coprime renaming mul_left->𝒽,mul_right->𝓦,pow_left->𝓬,mul_dvd_of_dvd_of_dvd->𝔄,gcd_mul_left_cancel->𝔅,dvd_of_dvd_mul_left->𝕺
open Nat.ModEq renaming mul_left'->𝔁,pow->𝔐,mul->𝔑,of_dvd->𝔒,rfl->𝔟,add->𝔡,refl->𝕻,mul_left->𝕼
open ZMod renaming natCast_eq_natCast_iff->𝒵,castHom->𝒷,isUnit_iff_coprime->𝓁,mul_inv_of_unit->𝓏,natCast_val->𝓥,val_natCast->𝓨,cast_id->𝓯,natCast_self->𝓷,val_lt->𝔳,val->𝔹,card->𝕞
namespace OMA.au
section A084013src
open scoped Pointwise
section DeadCount
section PalDiag
end PalDiag
theorem cw (m:ℕ) (g:ℕ->ℕ) (j:ℕ):
  𝒜 (10:ZMod m) ((𝒯 j).map g)=
    ∑i∈𝒥 j,(g i:ZMod m)*(10:ZMod m)^i:=by
 induction j with
 | zero=>simp[𝒜]
 | succ n ih=>
  rw[𝔶,𝕨,𝖔,
    a3,aq,𝓍,
    𝓆,𝓜,ih]
  ring
theorem dZ (m:ℕ) (g:ℕ->ℕ) (j:ℕ):
  𝒜 (10:ZMod m) ((𝒯 j).map g).reverse=
    ∑i∈𝒥 j,(g i:ZMod m)*(10:ZMod m)^(j-1-i):=by
 have an:((𝒯 j).map g).reverse=
    (𝒯 j).map (fun i=>g (j-1-i)):=by
  apply Ā (by simp)
  intro i h1 h2
  simp only[𝖝,𝓍,𝓆,
    𝖟,𝖞]
 rw[an,cw m (fun i=>g (j-1-i)) j]
 have hr:∑i∈𝒥 j,
    (g (j-1-i):ZMod m)*(10:ZMod m)^i=
    ∑i∈𝒥 j,
      (g i:ZMod m)*(10:ZMod m)^(j-1-i):=by
  rw[←𝔾]
  refine 𝒴 rfl (fun i hi=> ?_)
  rw[𝓋]at hi
  rw[show j-1-(j-1-i)=i by omega]
 exact hr
theorem bS (s:ℕ):
  𝒜 10 (𝒞 s 0)=0:=by
 induction s with
 | zero=>simp
 | succ s ih=>simp[𝔨,𝔀,ih]
end DeadCount
end A084013src
section A084017src
open Classical Finset
open scoped Pointwise
theorem f0 (i:ℕ):
  (10:ZMod 81)^i=1+9*((i%9:ℕ):ZMod 81):=by
 conv_lhs=>rw[←𝓈 i 9,pow_add,pow_mul]
 have h9:(10:ZMod 81)^9=1:=by decide
 rw[h9,one_pow,one_mul]
 have an:i%9<9:=𝓃 _ (by norm_num)
 set r:=i%9 with hr
 interval_cases r<;>decide
theorem dS (i:ℕ):
  (9:ZMod 81)*((i%9:ℕ):ZMod 81)=9*(i:ZMod 81):=by
 have hcast:(i:ZMod 81)=9*((i/9:ℕ):ZMod 81)
    +((i%9:ℕ):ZMod 81):=by
  have h1:(i:ZMod 81)
      =((9*(i/9)+i%9:ℕ):ZMod 81):=by
    rw[𝓈]
  rw[h1];push_cast;ring
 have an:((81:ℕ):ZMod 81)=0:=𝓷 81
 calc(9:ZMod 81)*((i%9:ℕ):ZMod 81)
    =9*((i:ZMod 81)-9*((i/9:ℕ):ZMod 81)):=by
      rw[hcast];ring
  _=9*(i:ZMod 81)-81*((i/9:ℕ):ZMod 81):=by ring
  _=9*(i:ZMod 81):=by
      have:(81:ZMod 81)=0:=by
        rw[←𝓮];exact an
      rw[show(81:ZMod 81)=((81:ℕ):ZMod 81) from rfl,an]
      ring
theorem eX (l:List ℕ):
  ((𝒜 10 l:ℕ):ZMod 81)
    =𝒜 (10:ZMod 81) l:=by
 induction l with
 | nil=>rfl
 | cons d ds ih=>
  rw[𝔀,𝓱,𝒻,ih]
  rw[show d::ds=[d]++ds from rfl,a3,
    aq,𝕐,pow_one,
    𝓮]
theorem cH:∀(A:List ℕ),
  𝒜 (10:ZMod 81) (A++A.reverse)
    =((A.sum:ℕ):ZMod 81)
        *(2+9*(2*(A.length:ZMod 81)-1)):=by
 intro A;induction A with
 | nil=>simp[𝒜]
 | cons a A' ih=>
  have h1:(a::A')++(a::A').reverse
      =a::((A'++A'.reverse)++[a]):=by
    simp[𝕜]
  rw[h1]
  rw[show a::((A'++A'.reverse)++[a])
      =[a]++((A'++A'.reverse)++[a]) from rfl]
  rw[a3,aq,𝕐,
    pow_one,
    show(A'++A'.reverse)++[a]=A'++A'.reverse++[a]
      from rfl,
    a3,aq,ih]
  have hlen:((A'++A'.reverse).length:ℕ)=2*A'.length:=by
    simp;omega
  rw[hlen]
  have hpow:(10:ZMod 81)^(2*A'.length+1)
      =1+9*((2*A'.length+1:ℕ):ZMod 81):=by
    rw[f0]
    congr 1
    exact dS _
  have h2:(10:ZMod 81)^(2*A'.length+1)
      =10*10^(2*A'.length):=pow_succ' _ _
  have an:
      (10:ZMod 81)*(10^(2*A'.length)*(a:ZMod 81))
        =10^(2*A'.length+1)*(a:ZMod 81):=by
    rw[←mul_assoc,←h2]
  rw[mul_add,an,hpow,𝕂,𝕣]
  push_cast
  have c0:(81:ZMod 81)=0:=by decide
  linear_combination
    (((𝖕 Ŷ A').sum:ZMod 81)
      *(2*(A'.length:ZMod 81)-1))*c0
theorem dy (A:List ℕ) {v:ℕ} (hv:v<=4)
  (hσ:3^v∣2*A.sum):
  3^v∣𝒜 10 (A++A.reverse):=by
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have hdiv:3^v∣81:=
  ⟨3^(4-v),by
    rw[←pow_add,show v+(4-v)=4 by omega];norm_num⟩
 have an:3^v∣A.sum:=
  𝕺
    (𝓬 _ (by decide:𝒦 3 2)) hσ
 by_cases hA:A=[]
 ·subst hA;simp[𝒜]
 have hl:1<=2*A.length:=by
  have:A.length≠0:=by
    intro h;apply hA;exact 𝖖.mp h
  omega
 have hU:((2+9*(2*A.length-1):ℕ):ZMod 81)
    =2+9*(2*(A.length:ZMod 81)-1):=by
  rw[𝓱,𝒻,𝔈 hl,𝒻]
  norm_num
 have c2:𝒜 10 (A++A.reverse)
    ≡A.sum*(2+9*(2*A.length-1)) [MOD 81]:=by
  have h:=cH A
  rw[←eX]at h
  rw[←hU,←𝒻]at h
  exact(𝒵 _ _ _).mp h
 have c0:𝒜 10 (A++A.reverse)
    ≡A.sum*(2+9*(2*A.length-1)) [MOD 3^v]:=
  𝔒 hdiv c2
 have cb:A.sum*(2+9*(2*A.length-1))≡0 [MOD 3^v]:=
  𝓚.mpr (dvd_mul_of_dvd_left an _)
 exact 𝓚.mp (c0.trans cb)
def Z (m L i:ℕ):ZMod m:=
 (10:ZMod m)^i+(10:ZMod m)^(L-1-i)
def J (e:ℕ->ℕ) (i:ℕ):ℕ:=
 if i%2=0 then e (i/2)else 9-e (i/2)
theorem cG (e:ℕ->ℕ) (k:ℕ):
  J e (2*k)=e k:=by
 unfold J
 rw[show(2*k)%2=0 by omega,show(2*k)/2=k by omega]
 simp
theorem cK (e:ℕ->ℕ) (k:ℕ):
  J e (2*k+1)=9-e k:=by
 unfold J
 rw[show(2*k+1)%2=1 by omega,
  show(2*k+1)/2=k by omega]
 simp
theorem eK {α:Type*} [AddCommMonoid α] (f:ℕ->α) (K:ℕ):
  ∑i∈𝒥 (2*K),f i
    =∑k∈𝒥 K,(f (2*k)+f (2*k+1)):=by
 induction K with
 | zero=>simp
 | succ K ih=>
  have h1:∑i∈𝒥 (2*(K+1)),f i
      =∑i∈𝒥 (2*K),f i+f (2*K)
        +f (2*K+1):=by
    rw[show 2*(K+1)=2*K+1+1 from by ring,
      𝓜,𝓜]
  rw[h1,ih,𝓜,add_assoc]
def aF (m L k:ℕ):ZMod m:=Z m L (2*k)-Z m L (2*k+1)
theorem iE (n:ℕ) (hn:n≠0):
  ∃a b v m:ℕ,n=2^a*5^b*3^v*m
    /\m.Coprime 30/\(¬2∣m)/\(¬5∣m)/\(¬3∣m):=by
 haveI:Fact (𝔉 2):=⟨𝓂⟩
 haveI:Fact (𝔉 5):=⟨𝔦⟩
 haveI:Fact (𝔉 3):=⟨𝕩⟩
 set a:=padicValNat 2 n with ha
 set q1:=𝕊 n 2 with g2
 set b:=padicValNat 5 q1 with hb
 set q2:=𝕊 q1 5 with g4
 set v:=padicValNat 3 q2 with hv
 set m:=𝕊 q2 3 with g6
 have c2:q1*2^a=n:=𝔇 2 n
 have c0:q2*5^b=q1:=𝔇 5 q1
 have an:m*3^v=q2:=𝔇 3 q2
 have d0:q1≠0:=by
  intro h;rw[h,zero_mul]at c2;exact hn c2.symm
 have ds:q2≠0:=by
  intro h;rw[h,zero_mul]at c0;exact d0 c0.symm
 have g5:m≠0:=by
  intro h;rw[h,zero_mul]at an;exact ds an.symm
 have eb:¬2∣q1:=𝔢 (by norm_num) hn
 have ej:¬5∣q2:=𝔢 (by norm_num) d0
 have e4:¬3∣m:=𝔢 (by norm_num) ds
 have cb:m∣q2:=⟨3^v,an.symm⟩
 have e6:q2∣q1:=⟨5^b,c0.symm⟩
 have e3:¬2∣m:=fun h=>
  eb (h.trans (cb.trans e6))
 have e5:¬5∣m:=fun h=>ej (h.trans cb)
 have en:m.Coprime 30:=by
  have h2:𝒦 m 2:=
    ((𝓂.coprime_iff_not_dvd).mpr e3).symm
  have h3:𝒦 m 3:=
    ((𝕩.coprime_iff_not_dvd).mpr e4).symm
  have h5:𝒦 m 5:=
    ((𝔦.coprime_iff_not_dvd).mpr e5).symm
  have h6:𝒦 m 6:=𝓦 h2 h3
  have g1:𝒦 m (6*5):=𝓦 h6 h5
  exact g1
 refine⟨a,b,v,m, ?_,en,e3,e5,e4⟩
 have e1:n=q1*2^a:=c2.symm
 rw[e1,←c0,←an];ring
theorem dK {m K L:ℕ} (e:ℕ->ℕ) (he:∀k,e k<=9):
  ∑i∈𝒥 (2*K),
      (J e i:ZMod m)*Z m L i
  =∑k∈𝒥 K,
      ((9:ZMod m)*Z m L (2*k+1)
      +(e k:ZMod m)*(Z m L (2*k)
         -Z m L (2*k+1))):=by
 rw[eK
  (fun i=>(J e i:ZMod m)*Z m L i) K]
 refine 𝒴 rfl fun k _=> ?_
 simp only[cG,cK]
 rw[𝔈 (he k)]
 push_cast
 ring
theorem dI {m K g:ℕ} (e:ℕ->ℕ)
  (he:∀k,e k<=9) (C:List ℕ) (hC:C.length=g):
  𝒜 (10:ZMod m)
    ((𝒯 (2*K)).map (J e)++C
      ++((𝒯 (2*K)).map (J e)).reverse)
  =𝒜 (10:ZMod m) C*(10:ZMod m)^(2*K)
    +∑k∈𝒥 K,
        ((9:ZMod m)*Z m (4*K+g) (2*k+1)
        +(e k:ZMod m)
         *(Z m (4*K+g) (2*k)
          -Z m (4*K+g) (2*k+1))):=by
 have hlen:((𝒯 (2*K)).map (J e)).length=2*K:=by
  rw[𝓍,𝓆]
 rw[a3,a3,hlen,
  𝒬,hlen,hC]
 rw[cw,dZ]
 rw[𝓡]
 have an:∀i∈𝒥 (2*K),
    (10:ZMod m)^(2*K+g)
        *((J e i:ZMod m)*10^(2*K-1-i))
    =(J e i:ZMod m)
        *(10:ZMod m)^(4*K+g-1-i):=by
  intro i hi
  rw[𝓋]at hi
  calc(10:ZMod m)^(2*K+g)
        *((J e i:ZMod m)*10^(2*K-1-i))
      =(J e i:ZMod m)
         *((10:ZMod m)^(2*K+g)*10^(2*K-1-i)):=by
        ring
    _=(J e i:ZMod m)
         *(10:ZMod m)^(2*K+g+(2*K-1-i)):=by
        rw[←pow_add]
    _=(J e i:ZMod m)
         *(10:ZMod m)^(4*K+g-1-i):=by
        rw[show 2*K+g+(2*K-1-i)
          =4*K+g-1-i by omega]
 have hsum:∑i∈𝒥 (2*K),
      (J e i:ZMod m)*(10:ZMod m)^i
    +∑i∈𝒥 (2*K),(10:ZMod m)^(2*K+g)
        *((J e i:ZMod m)*10^(2*K-1-i))
    =∑i∈𝒥 (2*K),
        (J e i:ZMod m)*Z m (4*K+g) i:=by
  rw[←𝓺]
  refine 𝒴 rfl fun i hi=> ?_
  rw[𝓋]at hi
  rw[an i (𝓋.mpr hi)]
  unfold Z
  rw[mul_add]
 rw[add_right_comm,hsum]
 rw[show(10:ZMod m)^(2*K)*𝒜 (10:ZMod m) C
    =𝒜 (10:ZMod m) C*(10:ZMod m)^(2*K)
    from mul_comm _ _,add_comm]
 rw[dK e he]
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
set_option maxHeartbeats 800000 in
noncomputable def a0 (w:ZMod m) (k:ℕ):D (ZMod m):=
 𝖁 (fun j:ℕ=>(j:ZMod m)*w) (𝒥 (k+1))
set_option maxHeartbeats 800000 in
theorem b5 {w:ZMod m} {k:ℕ} {x:ZMod m}:
  x∈a0 w k↔∃j≤k,(j:ZMod m)*w=x:=by
 simp[a0]
set_option maxHeartbeats 800000 in
theorem df {w:ZMod m} {a b:ℕ} (h:a<=b):a0 w a⊆a0 w b:=by
 intro x hx
 simp[a0]at hx⊢
 obtain⟨j,hj,rfl⟩:=hx
 exact⟨j,le_trans hj h,rfl⟩
set_option maxHeartbeats 800000 in
theorem bG (w:ZMod m) (k:ℕ):(0:ZMod m)∈a0 w k:=by
 simp[a0]
 exact⟨0,by simp⟩
set_option maxHeartbeats 800000 in
theorem gQ (w:ZMod m) (k:ℕ):
  a0 w k+{w}⊆a0 w (k+1):=by
 intro x hx
 rw[𝒾]at hx
 obtain⟨y,hy,z,hz,hsum⟩:=hx
 rw[𝓎]at hz
 subst hz
 rw[←hsum]
 rw[b5]at hy⊢
 obtain⟨j,hj,rfl⟩:=hy
 exact⟨j+1,by omega,by push_cast;ring⟩
set_option maxHeartbeats 800000 in
theorem bX (S:D (ZMod m)) (x y:ZMod m):
  (S+{x})+{y}=S+{x+y}:=by
 ext e
 simp[𝒾,add_assoc]
set_option maxHeartbeats 800000 in
theorem bE (S:D (ZMod m)):
  S+({(0:ZMod m)})=S:=by
 ext e
 simp[𝒾]
set_option maxHeartbeats 800000 in
theorem i9 (w:ZMod m):a0 w 0=({(0:ZMod m)}):=by
 simp[a0]
set_option maxHeartbeats 800000 in
theorem eh (S:D (ZMod m)) (w:ZMod m) (k:ℕ):
  min (S.card+k) ((S+a0 w m).card)<=(S+a0 w k).card:=by
 induction k with
 | zero=>
  rw[i9,bE]
  simp
 | succ k ih=>
  set T:=S+a0 w k with c0
  have ds:T⊆S+a0 w (k+1):=
    𝔸 (df (ŝ k))
  by_cases an:S+a0 w (k+1)=T
  ·
    have hinv:T+{w}⊆T:=by
      have h1:T+{w}⊆S+a0 w (k+1):=by
        intro x hx
        rw[𝒾]at hx
        obtain⟨t,ht,z,hz,hsum⟩:=hx
        rw[𝓎]at hz
        subst hz
        rw[←hsum]
        rw[c0,𝒾]at ht
        obtain⟨a,ha,b,hb,e3⟩:=ht
        rw[←e3,add_assoc]
        exact 𝓗 ha
         (gQ z k (𝓗 hb (𝓌 _)))
      exact an▸h1
    have hS:S⊆T:=by
      intro x hx
      have h:=𝓗 hx (bG w k)
      rw[c0]
      rwa[add_zero]at h
    have cb:∀j:ℕ,S+{((j:ℕ):ZMod m)*w}⊆T:=by
      intro j
      induction j with
      | zero=>
        simp only[𝔭,zero_mul]
        rw[bE]
        exact hS
      | succ j ih=>
        have d0:(((j+1:ℕ):ZMod m)*w)=((j:ℕ):ZMod m)*w+w:=by
         push_cast;ring
        rw[d0]
        rw[←bX]
        exact(𝖈 ih (Finset.Subset.refl _)).trans hinv
    have e4:S+a0 w m⊆T:=by
      intro x hx
      rw[𝒾]at hx
      obtain⟨a,ha,b,hb,hsum⟩:=hx
      rw[←hsum]
      rw[b5]at hb
      obtain⟨j,hj,rfl⟩:=hb
      exact cb j (𝓗 ha (𝓌 _))
    rw[an]
    exact le_trans (min_le_right _ _) (𝔣 e4)
  ·
    have e5:T⊂S+a0 w (k+1):=
      𝕿.mpr ⟨ds,fun h=>an h.symm⟩
    have c2:T.card+1<=(S+a0 w (k+1)).card:=𝖅 e5
    rcases 𝓘 (S.card+k) ((S+a0 w m).card)with hB | hB
    ·
      rw[min_eq_left (le_of_lt hB)]at ih
      calc min (S.card+(k+1)) (S+a0 w m).card
         <=S.card+(k+1):=min_le_left _ _
        _=S.card+k+1:=rfl
        _<=T.card+1:=by omega
        _<=(S+a0 w (k+1)).card:=c2
    ·
      rw[min_eq_right hB]at ih
      calc min (S.card+(k+1)) (S+a0 w m).card
         <=(S+a0 w m).card:=min_le_right _ _
        _<=T.card:=ih
        _<=T.card+1:=by omega
        _<=(S+a0 w (k+1)).card:=c2
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem eO (T:D (ZMod m)) (g:ZMod m):
  (T+{g}).card=T.card:=by
 have h:T+{g}=T.image (· +g):=by
  ext e
  constructor
  · intro h
    rw[𝒾]at h
    obtain⟨y,hy,z,hz,hsum⟩:=h
    rw[𝓎]at hz;subst hz
    rw[𝕚]
    exact⟨y,hy,hsum⟩
  · intro h
    rw[𝕚]at h
    obtain⟨y,hy,hsum⟩:=h
    rw[𝒾]
    exact⟨y,hy,g,𝓌 g,hsum⟩
 rw[h]
 exact 𝖇 T (add_left_injective g)
set_option maxHeartbeats 800000 in
theorem dg {T:D (ZMod m)} {x y:ZMod m}
  (hx:T+{x}=T) (hy:T+{y}=T):T+{x+y}=T:=by
 rw[←bX,hx,hy]
set_option maxHeartbeats 800000 in
theorem il {T:D (ZMod m)} {x:ZMod m}
  (hx:T+{x}=T):T+{-x}=T:=by
 have h:(T+{x})+{-x}=T:=by
  rw[bX]
  simp[bE]
 rw[hx]at h
 exact h
set_option maxHeartbeats 800000 in
theorem eM (T A:D (ZMod m)) (y:ZMod m):
  (T+A)+{y}=(T+{y})+A:=by
 ext e
 constructor<;>intro he
 ·rw[𝒾]at he
  obtain⟨u,hu,v,hv,hsum⟩:=he
  rw[𝓎]at hv;subst hv
  rw[𝒾]at hu
  obtain⟨t,ht,a,ha,c0⟩:=hu
  have an:(t+v)+a=e:=by
    rw[add_right_comm,c0,hsum]
  exact 𝒾.mpr
    ⟨t+v,𝒾.mpr ⟨t,ht,v,𝓌 v,rfl⟩,a,ha,an⟩
 ·rw[𝒾]at he
  obtain⟨u,hu,a,ha,hsum⟩:=he
  rw[𝒾]at hu
  obtain⟨t,ht,v,hv,c0⟩:=hu
  rw[𝓎]at hv;subst hv
  have an:(t+a)+v=e:=by
    rw[←add_right_comm,c0,hsum]
  exact 𝒾.mpr
    ⟨t+a,𝒾.mpr ⟨t,ht,a,ha,rfl⟩,v,𝓌 v,an⟩
set_option maxHeartbeats 800000 in
theorem d6 {T:D (ZMod m)} {x:ZMod m}
  (hx:T+{x}=T):∀n:ℕ,T+{n•x}=T:=by
 intro n
 induction n with
 | zero=>simp[bE]
 | succ n ih=>
  have hs:(n+1)•x=n•x+x:=by rw[succ_nsmul]
  rw[hs]
  exact dg ih hx
set_option maxHeartbeats 800000 in
theorem ca {T:D (ZMod m)} {x:ZMod m}
  (hx:T+{x}=T) (z:ℤ):T+{z•x}=T:=by
 cases z with
 | ofNat n=>
  have h:((n:ℤ)•x)=n•x:=by simp
  rw[ř,h]
  exact d6 hx n
 | negSucc n=>
  have h1:(Ņ n•x)=-(((n+1:ℕ):ℤ)•x):=by
    have e:(Ņ n:ℤ)=-((n:ℤ)+1):=rfl
    rw[e,neg_zsmul]
    simp
  rw[h1]
  have h2:(((n+1:ℕ):ℤ)•x)=(n+1:ℕ)•x:=by simp
  rw[h2]
  exact il (d6 hx (n+1))
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem fw {a b:ℕ} (an:C (C a b) m=1):
  ∃x y:ℤ,(x:ZMod m)*(a:ZMod m)+(y:ZMod m)*(b:ZMod m)=1:=by
 have h1:=𝕠 (C a b) m
 rw[an]at h1
 have h2:=𝕠 a b
 refine⟨a.gcdA b*(C a b).gcdA m,a.gcdB b*(C a b).gcdA m, ?_⟩
 have eq:(a.gcdA b*(C a b).gcdA m:ℤ)*a
    +(a.gcdB b*(C a b).gcdA m:ℤ)*b
    =(C a b:ℤ)*(C a b).gcdA m:=by
  rw[h2];ring
 have key:(((C a b:ℤ)*(C a b).gcdA m:ℤ):ZMod m)=1:=by
  have c0:((C a b:ℤ)*(C a b).gcdA m:ℤ)
      =1-(m:ℤ)*(C a b).gcdB m:=by
    rw[Œ]at h1
    linarith
  rw[c0]
  push_cast
  simp[Ĕ (ZMod m) m]
 have conv:((a.gcdA b*(C a b).gcdA m:ℤ):ZMod m)*(a:ZMod m)
    +((a.gcdB b*(C a b).gcdA m:ℤ):ZMod m)*(b:ZMod m)
    =(((a.gcdA b*(C a b).gcdA m:ℤ)*a
        +(a.gcdB b*(C a b).gcdA m:ℤ)*b:ℤ):ZMod m):=by
  push_cast;ring
 rw[conv,eq]
 exact key
set_option maxHeartbeats 800000 in
theorem ik {T:D (ZMod m)} {w₁ w₂:ZMod m} {a b:ℕ}
  (an:T+{w₁}=T) (c0:T+{w₂}=T)
  (ha:w₁=(a:ZMod m)) (hb:w₂=(b:ZMod m))
  (c2:C (C a b) m=1):
  ∀g:ZMod m,T+{g}=T:=by
 obtain⟨x,y,ds⟩:=fw c2
 have h1:T+{(1:ZMod m)}=T:=by
  rw[←ds]
  have cb:T+{((x:ℤ):ZMod m)*w₁}=T:=by
    rw[←zsmul_eq_mul]
    exact ca an x
  have d0:T+{((y:ℤ):ZMod m)*w₂}=T:=by
    rw[←zsmul_eq_mul]
    exact ca c0 y
  rw[←ha,←hb]
  exact dg cb d0
 intro g
 have hg:g=((g.val:ℤ)•(1:ZMod m)):=by
  rw[zsmul_eq_mul]
  simp
 rw[hg]
 exact ca h1 _
set_option maxHeartbeats 800000 in
theorem dQ {T:D (ZMod m)} (hT:T.Nonempty)
  (h:∀g:ZMod m,T+{g}=T):T=𝔜:=by
 apply 𝖃.mpr
 intro y
 obtain⟨t,ht⟩:=hT
 have an:t+(y-t)∈T+{y-t}:=
  𝓗 ht (𝓌 _)
 rw[h]at an
 have:t+(y-t)=y:=by simp
 rwa[this]at an
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem gv {w:ZMod m} {k:ℕ} (hk:m-1<=k):
  a0 w k+{w}⊆a0 w k:=by
 intro x hx
 rw[𝒾]at hx
 obtain⟨y,hy,z,hz,hsum⟩:=hx
 rw[𝓎]at hz;subst hz
 rw[←hsum]
 rw[b5]at hy⊢
 obtain⟨j,hj,rfl⟩:=hy
 rcases 𝓘 j k with c0 | c0
 ·exact⟨j+1,by omega,by push_cast;ring⟩
 ·have an:j=k:=by omega
  rw[an]
  have c2:m<=k+1:=by omega
  refine⟨k+1-m,by have:=L m;omega, ?_⟩
  have e:((k+1-m:ℕ):ZMod m)=((k+1:ℕ):ZMod m):=by
    rw[𝔈 c2,Ĕ (ZMod m) m,sub_zero]
  rw[e]
  push_cast
  ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
set_option maxHeartbeats 800000 in
theorem cu {S T:D (ZMod m)} (h0:(0:ZMod m)∈T):
  S⊆S+T:=by
 intro x hx
 have h:=𝓗 hx h0
 rwa[add_zero]at h
set_option maxHeartbeats 800000 in
theorem cI {S:D (ZMod m)} {w:ZMod m} {k:ℕ}
  (h:(S+a0 w k).card<S.card+k):
  (S+a0 w k)+{w}=S+a0 w k:=by
 have hg:=eh S w k
 refine 𝔰 ?_ ?_
 ·intro x hx
  rw[𝒾]at hx
  obtain⟨t,ht,z,hz,hsum⟩:=hx
  rw[𝓎]at hz
  rw[←hsum,hz]
  rw[𝒾]at ht
  obtain⟨a',c2,b',an,e4⟩:=ht
  rw[←e4,add_assoc]
  rcases 𝓘 m (k+2)with hm | hm
  ·
    have c0:b'+w∈a0 w k:=
      gv (k:=k) (by have:=L m;omega)
        (𝓗 an (𝓌 w))
    exact 𝓗 c2 c0
  ·
    have e3:a0 w k⊆a0 w m:=df (by omega)
    have d0:S+a0 w k⊆S+a0 w m:=𝔸 e3
    have cb:(S+a0 w m).card<=(S+a0 w k).card:=by
      have ds:min (S.card+k) (S+a0 w m).card=(S+a0 w m).card:=by
        apply min_eq_right
        by_contra hc
        push_neg at hc
        rw[min_eq_left (le_of_lt hc)]at hg
        omega
      rw[ds]at hg
      exact hg
    have heq:S+a0 w k=S+a0 w m:=
      𝔰 d0 cb
    rw[b5]at an
    obtain⟨j,hj,rfl⟩:=an
    have c0:(↑j*w+w:ZMod m)∈a0 w m:=
      b5.mpr ⟨j+1,by omega,by push_cast;ring⟩
    rw[heq]
    exact 𝓗 c2 c0
 ·rw[eO]
set_option maxHeartbeats 800000 in
theorem fa {S:D (ZMod m)} {a b:ℕ} {w₁ w₂:ZMod m}
  (ha:w₁=(a:ZMod m)) (hb:w₂=(b:ZMod m))
  (eb:C (C a b) m=1) (en:(0:ZMod m)∈S):
  min (S.card+9) m<=(S+a0 w₁ 9+a0 w₂ 9).card:=by
 set an:=S+a0 w₁ 9 with e4
 set c0:=an+a0 w₂ 9 with d0
 have e3:S⊆an:=cu (bG w₁ 9)
 have ds:an⊆c0:=cu (bG w₂ 9)
 by_cases cb:S.card+9<=an.card
 ·calc min (S.card+9) m<=S.card+9:=min_le_left _ _
    _<=c0.card:=le_trans cb (𝔣 ds)
 ·push_neg at cb
  have e6:(S+a0 w₁ 9).card<S.card+9:=by rwa[e4]at cb
  have g2:an+{w₁}=an:=by
    rw[e4]
    exact cI e6
  by_cases c2:an.card+9<=c0.card
  · have hs:S.card<=an.card:=𝔣 e3
    calc min (S.card+9) m<=S.card+9:=min_le_left _ _
      _<=an.card+9:=by omega
      _<=c0.card:=c2
  · push_neg at c2
    have e5:(an+a0 w₂ 9).card<an.card+9:=by rwa[d0]at c2
    have g4:c0+{w₂}=c0:=by
      rw[d0]
      exact cI e5
    have ej:c0+{w₁}=c0:=by
      rw[d0,eM,g2]
    have g1:c0.Nonempty:=⟨0,ds (e3 en)⟩
    have hu:c0=𝔜:=
      dQ g1 (ik ej g4 ha hb eb)
    rw[hu,𝖄,𝕞]
    exact min_le_right _ _
set_option maxHeartbeats 800000 in
theorem ea (w:ℕ->ZMod m) (r:ℕ):
  (0:ZMod m)∈∑i∈𝒥 r,a0 (w i) 9:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  rw[𝓜]
  exact(zero_add (0:ZMod m))▸
    𝓗 ih (bG (w r) 9)
set_option maxHeartbeats 800000 in
theorem e7 {S:D (ZMod m)} {w:ℕ->ZMod m} {a:ℕ->ℕ}
  (ha:∀i,w i=(a i:ZMod m))
  (c0:∀i,C (C (a (2*i)) (a (2*i+1))) m=1)
  (d0:(0:ZMod m)∈S) (r:ℕ):
  min (S.card+9*r) m<=
    (S+∑i∈𝒥 (2*r),a0 (w i) 9).card:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  have cb:2*(r+1)=2*r+1+1:=by ring
  rw[cb,𝓜,𝓜]
  rw[←add_assoc,←add_assoc]
  have ds:(0:ZMod m)∈
      S+∑i∈𝒥 (2*r),a0 (w i) 9:=
    (zero_add (0:ZMod m))▸
      𝓗 d0 (ea w (2*r))
  have an:=fa (ha (2*r)) (ha (2*r+1)) (c0 r) ds
  have c2:min (S.card+9*(r+1)) m
      <= min ((S+∑i∈𝒥 (2*r),a0 (w i) 9).card+9) m:=by
    rw[show S.card+9*(r+1)=(S.card+9*r)+9 by ring]
    exact min_add_le_min' ih
  exact c2.trans an
 where
  min_add_le_min' {x y:ℕ} (h:min x m<=y):
      min (x+9) m<= min (y+9) m:=by
    rcases 𝓘 x m with hc | hc
    · rw[min_eq_left (le_of_lt hc)]at h
      exact le_min (by omega) (min_le_right _ _)
    · rw[min_eq_right hc]at h
      rw[min_eq_right (by omega:m<=y+9)]
      exact min_le_right _ _
set_option maxHeartbeats 800000 in
theorem cQ {S:D (ZMod m)} {w:ℕ->ZMod m} {a:ℕ->ℕ}
  (ha:∀i,w i=(a i:ZMod m))
  (an:∀i,C (C (a (2*i)) (a (2*i+1))) m=1)
  (c0:(0:ZMod m)∈S) {r:ℕ} (hr:m<=S.card+9*r):
  S+∑i∈𝒥 (2*r),a0 (w i) 9=𝔜:=by
 have h:=e7 ha an c0 r
 rw[min_eq_right hr]at h
 exact 𝖂 _ (by
  rw[𝕞]
  exact le_antisymm
    (le_trans (𝖆 _) (le_of_eq (𝕞 m))) h)
end o
namespace o
end o
namespace o
set_option maxHeartbeats 800000 in
theorem ef {m L k:ℕ} (hk:4*k+2<=L):
  Z m L (2*k)-Z m L (2*k+1)
    =(9:ZMod m)*(10:ZMod m)^(2*k)
        *((10:ZMod m)^(L-2-4*k)-1):=by
 unfold Z
 have h1:L-1-2*k=(L-2-4*k)+(2*k+1):=by omega
 have h2:L-1-(2*k+1)=(L-2-4*k)+2*k:=by omega
 rw[h1,h2,pow_add,pow_add]
 ring
end o
namespace o
set_option maxHeartbeats 800000 in
theorem bZ {m le K g:ℕ} (de:List ℕ) (hle:de.length=le)
  (e:ℕ->ℕ) (he:∀k,e k<=9) (C:List ℕ) (hC:C.length=g):
  𝒜 (10:ZMod m)
    (de++(((𝒯 (2*K)).map (J e)++C)
        ++((𝒯 (2*K)).map (J e)).reverse)
      ++de.reverse)
  =(𝒜 (10:ZMod m) de
      +𝒜 (10:ZMod m) de.reverse*(10:ZMod m)^(le+(4*K+g)))
    +(10:ZMod m)^le
        *(𝒜 (10:ZMod m) C*(10:ZMod m)^(2*K)
         +∑k∈𝒥 K,
           ((9:ZMod m)*Z m (4*K+g) (2*k+1)
           +(e k:ZMod m)
             *(Z m (4*K+g) (2*k)-Z m (4*K+g) (2*k+1)))):=by
 set G:=(𝒯 (2*K)).map (J e)with hG
 set X:=(G++C)++G.reverse with hX
 have c0:G.length=2*K:=by rw[hG,𝓍,𝓆]
 have c2:X.length=4*K+g:=by
  rw[hX,𝒬,𝒬,c0,
    𝓀,c0,hC];ring
 have hlen:(de++X).length=le+(4*K+g):=by
  rw[𝒬,hle,c2]
 rw[a3,a3,hlen]
 have an:=dI (m:=m) (K:=K) (g:=g) e he C hC
 rw[←hG]at an
 rw[hX,an,hle]
 ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
set_option maxHeartbeats 800000 in
theorem cR {w:ℕ->ZMod m} {r:ℕ} {x:ZMod m}
  (hx:x∈∑i∈𝒥 r,a0 (w i) 9):
  ∃d:ℕ->ℕ,(∀i,d i<=9)
    /\x=∑i∈𝒥 r,(d i:ZMod m)*w i:=by
 induction r generalizing x with
 | zero=>
  rw[𝖀,𝕾,Ű]at hx
  exact⟨fun _=>0,fun _=>𝔂 9,by simpa using hx⟩
 | succ r ih=>
  rw[𝓜]at hx
  rw[𝒾]at hx
  obtain⟨y,hy,z,hz,hsum⟩:=hx
  obtain⟨d,hd,an⟩:=ih hy
  rw[b5]at hz
  obtain⟨j,hj,rfl⟩:=hz
  refine⟨𝕽 d r j, ?_, ?_⟩
  · intro i
    by_cases hi:i=r
    · rw[hi,𝕆];exact hj
    · rw[𝕁 hi];exact hd i
  · rw[←hsum,an,𝓜]
    rw[𝕆]
    rw[add_right_cancel_iff]
    refine 𝒴 rfl fun i hi=> ?_
    rw[𝓋]at hi
    rw[𝕁 (by omega:i≠r)]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {m:ℕ} [NeZero m]
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
set_option maxHeartbeats 800000 in
theorem aV (t:ℕ):9*((10^t-1)/9)=10^t-1:=by
 have h9:9∣10^t-1:=by
  have hm:(10:ℕ)≡1 [MOD 9]:=by decide
  have h2:(10:ℕ)^t≡1^t [MOD 9]:=hm.pow t
  rw[one_pow]at h2
  exact(𝔯 (𝓐 t 10 (by norm_num))).mp h2.symm
 exact 𝔬 h9
set_option maxHeartbeats 800000 in
theorem cV (a b:ℕ):
  C ((10^a-1)/9) ((10^b-1)/9)
    =(10^C a b-1)/9:=by
 have an:=aV a
 have c0:=aV b
 have c2:=aV (C a b)
 have h:=𝔵 9 ((10^a-1)/9) ((10^b-1)/9)
 rw[an,c0,ă]at h
 rw[←c2]at h
 exact(𝔫 (by norm_num:0<9) h).symm
set_option maxHeartbeats 800000 in
theorem fe (t:ℕ):
  (10^(t+1)-1)/9=10*((10^t-1)/9)+1:=by
 have h9:=aV t
 have c0:=aV (t+1)
 have hA:9*((10^(t+1)-1)/9)=9*(10*((10^t-1)/9)+1):=by
  rw[c0]
  have an:10^(t+1)-1=9*(10*((10^t-1)/9)+1):=by
    rw[𝕖,𝔤]
    have e1:9*(10*((10^t-1)/9))=10*(10^t-1):=by
      rw[Ŕ,h9]
    rw[e1]
    have hp:1<=10^t:=𝓐 t 10 (by norm_num)
    rw[𝕕,𝔤,pow_succ]
    omega
  exact an
 exact 𝔫 (by norm_num:0<9) hA
set_option maxHeartbeats 800000 in
theorem cy {t:ℕ} (ht:1<=t):
  𝒦 ((10^t-1)/9) 10:=by
 obtain⟨t,rfl⟩:=Ģ (by omega:t≠0)
 rw[𝒲,fe]
 have h:(10:ℕ).Coprime (1+((10^t-1)/9)*10):=
  (Ą 10 1 _).mpr (Ğ 10)
 have e:10*((10^t-1)/9)+1=1+((10^t-1)/9)*10:=by ring
 rw[e]
 exact h.symm
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
set_option maxHeartbeats 800000 in
theorem cC {K g:ℕ} (e3:M.Coprime 10)
  (h3:3<=g) (ds:Odd g)
  (hK:M<=1+9*(K/2)) (t:ZMod M):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\(∑k∈𝒥 K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))=t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set a:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/9)else 1 with ha
 set w:ℕ->ZMod M:=fun i=>(a i:ZMod M)with hw
 have en:∀i,2*i+1<K
    ->C (L-2-4*(2*i)) (L-2-4*(2*i+1))=1:=by
  intro i hi
  obtain⟨c,hc⟩:=ds
  have h0:1<=L-2-4*(2*i+1):=by
    rw[hL];omega
  have c2:L-2-4*(2*i)=(L-2-4*(2*i+1))+4:=by omega
  have c0:Odd (L-2-4*(2*i+1)):=by
    refine⟨2*K+c-4*i-3, ?_⟩
    rw[hL]
    omega
  rw[c2,𝕓]
  have hd:C 4 (L-2-4*(2*i+1))∈𝔱 4:=
    𝕥.mpr ⟨𝕦 _ _,by norm_num⟩
  rw[show 𝔱 4={1,2,4} from by decide,
    𝔓,𝔓,𝓎]at hd
  rcases hd with h1 | h2 | eb
  · exact h1
  · exfalso
    have an:C 4 (L-2-4*(2*i+1))∣L-2-4*(2*i+1):=
      𝕡 _ _
    rw[h2]at an
    obtain⟨c',hc'⟩:=c0
    omega
  · exfalso
    have an:C 4 (L-2-4*(2*i+1))∣L-2-4*(2*i+1):=
      𝕡 _ _
    rw[eb]at an
    obtain⟨c',hc'⟩:=c0
    omega
 have g2:∀i,w i=(a i:ZMod M):=fun i=>rfl
 have e5:∀i,C (C (a (2*i)) (a (2*i+1))) M=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[ha];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    have ej:1<=L-2-4*(2*i):=by rw[hL];omega
    have c2:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have hg:C (10^(2*(2*i))*((10^(L-2-4*(2*i))-1)/9))
        (10^(2*(2*i+1))*((10^(L-2-4*(2*i+1))-1)/9))
        =10^(4*i):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,𝕯,𝔵]
      have e4:𝒦 ((10^(L-2-4*(2*i))-1)/9) (10^2):=
        (cy ej).pow_right 2
      rw[show C ((10^(L-2-4*(2*i))-1)/9)
         (10^2*((10^(L-2-4*(2*i+1))-1)/9))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/9))
          ((10^(L-2-4*(2*i))-1)/9) from 𝔏 _ _]
      rw[𝔅
        ((10^(L-2-4*(2*i+1))-1)/9) e4.symm]
      rw[𝔏,cV,en i hi]
      simp
    rw[hg]
    exact(e3.pow_right (4*i)).symm
  · rw[ha];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have g1:(0:ZMod M)∈({0}:D (ZMod M)):=𝓌 0
 have d0:({0}:D (ZMod M)).card=1:=𝕌 0
 have cb:({0}:D (ZMod M))
    +∑i∈𝒥 (2*r),a0 (w i) 9=𝔜:=
  cQ (m:=M) g2 e5 g1 (r:=r) (by rw[d0];omega)
 have ht:t∈({0}:D (ZMod M))
    +∑i∈𝒥 (2*r),a0 (w i) 9:=by
  rw[cb];exact 𝕝 t
 rw[𝒾]at ht
 obtain⟨s,hs,c',hc',hsum⟩:=ht
 rw[𝓎]at hs
 obtain⟨d,hd,g4⟩:=cR hc'
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact 𝔂 9
 ·have e6:∑k∈𝒥 K,
        ((if k<2*r then d k else 0:ℕ):ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈𝒥 (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have g6:𝒥 (2*r)⊆𝒥 K:=by
      intro x hx;rw[𝓋]at hx⊢;omega
    rw[←𝕗 g6 (fun k hk g5=>by
      rw[if_neg (mt 𝓋.mpr g5),𝔭,zero_mul])]
    refine 𝒴 rfl fun k hk=> ?_
    rw[if_pos (𝓋.mp hk)]
  rw[e6]
  have g7:∑k∈𝒥 (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈𝒥 (2*r),(d k:ZMod M)*w k:=by
    refine 𝒴 rfl fun k hk=> ?_
    rw[𝓋]at hk
    rw[hw,ha];dsimp only
    rw[if_pos (by omega:k<K)]
  rw[g7]
  rw[←g4,←hsum,hs,zero_add]
set_option maxHeartbeats 800000 in
theorem dG {K g:ℕ} (e4:M.Coprime 10)
  (an:M.Coprime 11) (ds:M.Coprime 101)
  (h6:3<=g) (eb:Even g)
  (hK:M<=1+9*(K/2)) (t:ZMod M):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\(∑k∈𝒥 K,(e k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M))=t:=by
 set L:=4*K+g with hL
 set r:=K/2 with hr
 set a:ℕ->ℕ:=fun i=>
  if i<K then 10^(2*i)*((10^(L-2-4*i)-1)/9)else 1 with ha
 set w:ℕ->ZMod M:=fun i=>(a i:ZMod M)with hw
 have g2:∀i,2*i+1<K
    ->C (L-2-4*(2*i)) (L-2-4*(2*i+1))=2
      \/C (L-2-4*(2*i)) (L-2-4*(2*i+1))=4:=by
  intro i hi
  obtain⟨c,hc⟩:=eb
  have c0:L-2-4*(2*i)=(L-2-4*(2*i+1))+4:=by omega
  have g7:2∣L-2-4*(2*i+1):=by
    refine⟨2*K+c-4*i-3, ?_⟩
    rw[hL]
    omega
  rw[c0,𝕓]
  have hd:C 4 (L-2-4*(2*i+1))∈𝔱 4:=
    𝕥.mpr ⟨𝕦 _ _,by norm_num⟩
  rw[show 𝔱 4={1,2,4} from by decide,
    𝔓,𝔓,𝓎]at hd
  rcases hd with h1 | h2 | en
  · exfalso
    have c2:(2:ℕ)∣C 4 (L-2-4*(2*i+1)):=
      𝔥 (by norm_num) g7
    rw[h1]at c2
    norm_num at c2
  · exact V h2
  · exact B en
 have g5:∀i,w i=(a i:ZMod M):=fun i=>rfl
 have cb:M.Coprime 1111:=by
  have h:=𝔖.mpr ⟨an,ds⟩
  rwa[show(1111:ℕ)=11*101 from by norm_num]
 have e6:∀i,C (C (a (2*i)) (a (2*i+1))) M=1:=by
  intro i
  by_cases hi:2*i+1<K
  · rw[ha];dsimp only
    rw[if_pos (by omega:2*i<K),if_pos hi]
    have g1:1<=L-2-4*(2*i):=by rw[hL];omega
    have c0:1<=L-2-4*(2*i+1):=by rw[hL];omega
    have hg:C (10^(2*(2*i))*((10^(L-2-4*(2*i))-1)/9))
        (10^(2*(2*i+1))*((10^(L-2-4*(2*i+1))-1)/9))
        =10^(4*i)*((10^C (L-2-4*(2*i))
          (L-2-4*(2*i+1))-1)/9):=by
      have e1:2*(2*i+1)=4*i+2:=by ring
      have e2:2*(2*i)=4*i:=by ring
      rw[e1,e2,pow_add,𝕯,𝔵]
      have e5:𝒦 ((10^(L-2-4*(2*i))-1)/9) (10^2):=
        (cy g1).pow_right 2
      rw[show C ((10^(L-2-4*(2*i))-1)/9)
         (10^2*((10^(L-2-4*(2*i+1))-1)/9))
         =C (10^2*((10^(L-2-4*(2*i+1))-1)/9))
          ((10^(L-2-4*(2*i))-1)/9) from 𝔏 _ _]
      rw[𝔅
        ((10^(L-2-4*(2*i+1))-1)/9) e5.symm]
      rw[𝔏,cV]
    rw[hg,𝔅 _ (e4.pow_right (4*i)).symm]
    rcases g2 i hi with h2 | h4
    · rw[h2,show((10^2-1)/9:ℕ)=11 from by norm_num,𝔏]
      exact 𝕀.mp an
    · rw[h4,show((10^4-1)/9:ℕ)=1111 from by norm_num,𝔏]
      exact 𝕀.mp cb
  · rw[ha];dsimp only
    rw[if_neg (by omega:¬2*i+1<K)]
    simp
 have g4:(0:ZMod M)∈({0}:D (ZMod M)):=𝓌 0
 have e3:({0}:D (ZMod M)).card=1:=𝕌 0
 have d0:({0}:D (ZMod M))
    +∑i∈𝒥 (2*r),a0 (w i) 9=𝔜:=
  cQ (m:=M) g5 e6 g4 (r:=r) (by rw[e3];omega)
 have ht:t∈({0}:D (ZMod M))
    +∑i∈𝒥 (2*r),a0 (w i) 9:=by
  rw[d0];exact 𝕝 t
 rw[𝒾]at ht
 obtain⟨s,hs,c',hc',hsum⟩:=ht
 rw[𝓎]at hs
 obtain⟨d,hd,g6⟩:=cR hc'
 refine⟨fun k=>if k<2*r then d k else 0, ?_, ?_⟩
 ·intro k
  by_cases hk:k<2*r
  · simp only[hk,ite_true];exact hd k
  · simp only[hk,ite_false];exact 𝔂 9
 ·have ej:∑k∈𝒥 K,
        ((if k<2*r then d k else 0:ℕ):ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈𝒥 (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M):=by
    have h3:𝒥 (2*r)⊆𝒥 K:=by
      intro x hx;rw[𝓋]at hx⊢;omega
    rw[←𝕗 h3 (fun k hk h0=>by
      rw[if_neg (mt 𝓋.mpr h0),𝔭,zero_mul])]
    refine 𝒴 rfl fun k hk=> ?_
    rw[if_pos (𝓋.mp hk)]
  rw[ej]
  have h5:∑k∈𝒥 (2*r),(d k:ZMod M)
        *(((10:ℕ)^(2*k)
          *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod M)
      =∑k∈𝒥 (2*r),(d k:ZMod M)*w k:=by
    refine 𝒴 rfl fun k hk=> ?_
    rw[𝓋]at hk
    rw[hw,ha];dsimp only
    rw[if_pos (by omega:k<K)]
  rw[h5]
  rw[←g6,←hsum,hs,zero_add]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem aZ (j:ℕ):
  𝒜 10 (𝒞 j 9)=10^j-1:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[𝔨,𝔀,ih,pow_succ]
  have h1:1<=10^j:=𝓐 _ _ (by norm_num)
  omega
set_option maxHeartbeats 800000 in
theorem fc (y:ℕ) (hy:1<=y):
  y^3-1=(y-1)*(y^2+y+1):=by
 have an:1<=y^3:=𝓐 _ _ hy
 zify [hy,an]
 ring
set_option maxHeartbeats 800000 in
theorem dt (k:ℕ):
  3^(k+2)∣10^(3^k)-1:=by
 induction k with
 | zero=>norm_num
 | succ k ih=>
  obtain⟨t,ht⟩:=ih
  have h1:1<=10^(3^k):=𝓐 _ _ (by norm_num)
  have h2:(10:ℕ)^(3^(k+1))=(10^(3^k))^3:=by
    rw[pow_succ,pow_mul]
  rw[h2,fc _ h1,ht]
  have an:(10^(3^k))%3=1:=by
    rw[ū];norm_num
  obtain⟨q,hq⟩:∃q,10^(3^k)=3*q+1:=
    ⟨(10^(3^k)-1)/3,by
      have:=𝓈 (10^(3^k)) 3
      omega⟩
  rw[hq]
  use t*(3*q*q+3*q+1)
  rw[pow_succ 3 (k+2)]
  ring
set_option maxHeartbeats 800000 in
theorem bu {v j:ℕ} (hv:2<=v) (hj:3^(v-2)∣j):
  3^v∣10^j-1:=by
 obtain⟨t,rfl⟩:=hj
 rw[pow_mul]
 obtain⟨s,hs⟩:=dt (v-2)
 rw[𝒪 hv]at hs
 have cb:1<=10^(3^(v-2)):=𝓐 _ _ (by norm_num)
 have hx:(10:ℕ)^(3^(v-2))=1+3^v*s:=by omega
 rw[hx]
 have c2:(3^v*s:ℕ)≡0 [MOD 3^v]:=
  𝓚.mpr (𝓑 _ _)
 have an:(1+3^v*s:ℕ)≡1 [MOD 3^v]:=by
  have h:=(𝕻 1).add c2
  simpa using h
 have c0:(1+3^v*s:ℕ)^t≡1 [MOD 3^v]:=by
  induction t with
  | zero=>rfl
  | succ t iht=>
    rw[pow_succ]
    simpa using 𝔑 iht an
 have hle:1<=(1+3^v*s)^t:=𝓐 _ _ (by omega)
 exact(𝔯 hle).mp c0.symm
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem ei (j T:ℕ):
  𝒜 10 (𝒞 j 9++𝒞 T 0++[0]
      ++𝒞 T 0++𝒞 j 9)
    =(10^j-1)*(1+10^(j+2*T+1)):=by
 have h1:𝒜 10 (𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0)=10^j-1:=by
  rw[𝓧,𝔪,
    𝓧,aZ]
  simp[𝒜]
 have hlen:((𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0):List ℕ).length=j+2*T+1:=by
  simp[𝒬,𝓇]
  omega
 rw[𝔪,h1,aZ,hlen]
 rw[mul_add,mul_one,mul_comm (10^(j+2*T+1)) (10^j-1)]
set_option maxHeartbeats 800000 in
theorem al (j T:ℕ):
  (𝒞 j 9++𝒞 T 0++[0]
      ++𝒞 T 0++𝒞 j 9).length=2*j+2*T+1
  /\(𝒞 j 9++𝒞 T 0++[0]
      ++𝒞 T 0++𝒞 j 9).sum=18*j:=by
 constructor
 ·simp[𝒬,𝓇]
  omega
 ·simp only[𝓣,𝓳,nsmul_eq_mul,
    𝕂,𝕰,𝕸]
  ring
set_option maxHeartbeats 800000 in
theorem aO (j T:ℕ):
  (𝒞 j 9++𝒞 T 0++[0]
      ++𝒞 T 0++𝒞 j 9).Palindrome:=by
 apply 𝓫
 simp only[𝓹,𝔚,𝕜,
  𝖊,𝔔,𝕤,𝖐,
  𝖉]
set_option maxHeartbeats 800000 in
theorem aN (j T:ℕ):
  ∀x∈(𝒞 j 9++𝒞 T 0++[0]
      ++𝒞 T 0++𝒞 j 9),x<10:=by
 intro x hx
 simp only[𝒳,𝓴,𝖓,
  𝖏,or_false]at hx
 omega
set_option maxHeartbeats 800000 in
theorem bz {v j T:ℕ} (hv:2<=v) (hj:3^(v-2)∣j):
  3^v∣𝒜 10 (𝒞 j 9++𝒞 T 0++[0]
      ++𝒞 T 0++𝒞 j 9):=by
 rw[ei]
 exact dvd_mul_of_dvd_left (bu hv hj) _
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem dx (j T:ℕ):
  𝒜 10 (𝒞 j 9++𝒞 T 0
      ++𝒞 T 0++𝒞 j 9)
    =(10^j-1)*(1+10^(j+2*T)):=by
 have h1:𝒜 10 (𝒞 j 9++𝒞 T 0
    ++𝒞 T 0)=10^j-1:=by
  rw[𝓧,𝓧,
    aZ]
 have hlen:((𝒞 j 9++𝒞 T 0
    ++𝒞 T 0):List ℕ).length=j+2*T:=by
  simp[𝒬,𝓇]
  omega
 rw[𝔪,h1,aZ,hlen]
 rw[mul_add,mul_one,mul_comm (10^(j+2*T)) (10^j-1)]
set_option maxHeartbeats 800000 in
theorem aG (j T:ℕ):
  (𝒞 j 9++𝒞 T 0
      ++𝒞 T 0++𝒞 j 9).length=2*j+2*T
  /\(𝒞 j 9++𝒞 T 0
      ++𝒞 T 0++𝒞 j 9).sum=18*j:=by
 constructor
 ·simp[𝒬,𝓇]
  omega
 ·simp only[𝓣,𝓳,nsmul_eq_mul,𝕸]
  ring
set_option maxHeartbeats 800000 in
theorem bt (j T:ℕ):
  (𝒞 j 9++𝒞 T 0
      ++𝒞 T 0++𝒞 j 9).Palindrome:=by
 apply 𝓫
 simp only[𝓹,𝔚,𝔔]
set_option maxHeartbeats 800000 in
theorem bs (j T:ℕ):
  ∀x∈(𝒞 j 9++𝒞 T 0
      ++𝒞 T 0++𝒞 j 9),x<10:=by
 intro x hx
 simp only[𝒳,𝓴]at hx
 omega
set_option maxHeartbeats 800000 in
theorem cr {v j T:ℕ} (hv:2<=v) (hj:3^(v-2)∣j):
  3^v∣𝒜 10 (𝒞 j 9++𝒞 T 0
      ++𝒞 T 0++𝒞 j 9):=by
 rw[dx]
 exact dvd_mul_of_dvd_left (bu hv hj) _
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem dH (L:List ℕ) (hL:∀d∈L,d<=9):
  𝒜 10 L+𝒜 10 (L.map (9- ·))=10^L.length-1:=by
 induction L with
 | nil=>simp
 | cons d t ih=>
  have hd:d<=9:=hL d 𝖑
  have ht:∀x∈t,x<=9:=fun x hx=>hL x (𝖒 _ hx)
  rw[𝕃,𝔀,𝔀,𝕣,
    pow_succ]
  have h1:1<=10^t.length:=𝓐 _ _ (by norm_num)
  have:=ih ht
  omega
set_option maxHeartbeats 800000 in
theorem eQ {B u:ℕ} (hB:B≠0) (e5:B<=10^u)
  (hlen:(𝒢 10 (B-1)).length<u):
  𝒢 10 (10^u-B)
    =(𝒢 10 (B-1)
        ++𝒞 (u-(𝒢 10 (B-1)).length) 0).map (9- ·):=by
 set D:=𝒢 10 (B-1)with hD
 have d0:∀l∈D,l<10:=fun l hl=>
  Ė (by norm_num) hl
 have c0:∀l∈D++𝒞 (u-D.length) 0,l<=9:=by
  intro l hl
  rcases 𝒳.mp hl with hl | hl
  · have:=d0 l hl
    omega
  · have:=(𝓴.mp hl).2
    omega
 have cb:𝒜 10
      ((D++𝒞 (u-D.length) 0).map (9- ·))=10^u-B:=by
  have hcomp:=dH (D++𝒞 (u-D.length) 0)
    c0
  rw[𝒬,𝓇,
    Nat.add_sub_of_le (Ŗ hlen),𝓧,
    𝔩]at hcomp
  have e4:1<=B:=Nat.one_le_iff_ne_zero.mpr hB
  have e3:1<=10^u:=𝓐 _ _ (by norm_num)
  omega
 have an:=𝕘 10 (by norm_num:1<10)
  ((D++𝒞 (u-D.length) 0).map (9- ·)) ?_ ?_
 ·rw[cb]at an
  exact an
 ·intro l hl
  rw[𝕍]at hl
  obtain⟨x,hx,rfl⟩:=hl
  have:=c0 x hx
  omega
 ·
  intro ds
  have c2:𝒞 (u-D.length) 0≠[]:=by
    intro h
    rw[𝖌]at h
    omega
  rw[𝖘,𝖚 _ _ c2,
    𝖗]
  norm_num
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem ax {K:ℕ} (e:ℕ->ℕ) (C:List ℕ) (hC:C.Palindrome):
  ((𝒯 (2*K)).map (J e)++C
    ++((𝒯 (2*K)).map (J e)).reverse).Palindrome:=by
 apply 𝓫
 rw[𝓹,𝓹,𝕔,
  hC.reverse_eq,𝔔]
set_option maxHeartbeats 800000 in
theorem av {K:ℕ} (e:ℕ->ℕ) (he:∀k,e k<=9) (C:List ℕ)
  (hC:∀x∈C,x<10):
  ∀x∈(𝒯 (2*K)).map (J e)++C
    ++((𝒯 (2*K)).map (J e)).reverse,x<10:=by
 have an:∀i,J e i<10:=by
  intro i
  unfold J
  by_cases h:i%2=0
  · rw[if_pos h]
    have:=he (i/2)
    omega
  · rw[if_neg h]
    have:=he (i/2)
    omega
 intro x hx
 rcases 𝒳.mp hx with hx | hx
 ·rcases 𝒳.mp hx with hx | hx
  · rw[𝕍]at hx
    obtain⟨i,_,rfl⟩:=hx
    exact an i
  · exact hC x hx
 ·rw[𝔘,𝕍]at hx
  obtain⟨i,_,rfl⟩:=hx
  exact an i
set_option maxHeartbeats 800000 in
theorem eY (e:ℕ->ℕ) (he:∀k,e k<=9) (K:ℕ):
  ((𝒯 (2*K)).map (J e)).sum=9*K:=by
 induction K with
 | zero=>simp
 | succ k ih=>
  rw[show 2*(k+1)=2*k+2 from by ring,𝖎,
    𝕨,𝓣,ih]
  have an:(𝒯 2).map (2*k+ ·)=[2*k,2*k+1]:=by
    rw[𝔶,𝔶,𝖍]
    simp[𝕃,𝕱]
  rw[an]
  simp only[𝕃,𝕱,𝕂,𝕰,
    add_zero]
  rw[cG,cK]
  have:=he k
  omega
set_option maxHeartbeats 800000 in
theorem ay {K:ℕ} (e:ℕ->ℕ) (he:∀k,e k<=9) (C:List ℕ):
  ((𝒯 (2*K)).map (J e)++C
    ++((𝒯 (2*K)).map (J e)).reverse).sum
    =18*K+C.sum:=by
 rw[𝓣,𝓣,𝔗,
  eY e he]
 ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem c6 {q K g:ℕ} (e:ℕ->ℕ):
  ∑k∈𝒥 K,(e k:ZMod q)*aF q (4*K+g) k
    =(81:ZMod q)
        *∑k∈𝒥 K,(e k:ZMod q)
          *(((10^(2*k))
            *((10^(4*K+g-2-4*k)-1)/9):ℕ):ZMod q):=by
 rw[𝓡]
 refine 𝒴 rfl fun k hk=> ?_
 rw[𝓋]at hk
 set D:=4*K+g-2-4*k with hD
 have hf:=ef (m:=q) (L:=4*K+g) (k:=k)
  (by omega:4*k+2<=4*K+g)
 have c2:aF q (4*K+g) k
    =(9:ZMod q)*(10:ZMod q)^(2*k)
        *((10:ZMod q)^D-1):=by
  unfold aF
  rw[hf]
 rw[c2]
 have h9:(9:ZMod q)*(((10^D-1)/9:ℕ):ZMod q)
    =(10:ZMod q)^D-1:=by
  conv_lhs=>rw[←𝓮]
  rw[←𝒻,aV,
    𝔈 (𝓐 _ _ (by norm_num:(0:ℕ)<10))]
  push_cast
  ring
 have an:(81:ZMod q)
      *(((10^(2*k))*((10^D-1)/9):ℕ):ZMod q)
    =9*(10:ZMod q)^(2*k)
        *(9*(((10^D-1)/9:ℕ):ZMod q)):=by
  have c0:(81:ℕ)*((10^(2*k))*((10^D-1)/9))
      =9*(10^(2*k))*(9*((10^D-1)/9)):=by ring
  conv_lhs=>rw[←𝓮,←𝒻,c0]
  push_cast
  ring
 rw[show(81:ZMod q)*((e k:ZMod q)
      *(((10^(2*k))*((10^D-1)/9):ℕ):ZMod q))
    =(e k:ZMod q)*((81:ZMod q)
        *(((10^(2*k))*((10^D-1)/9):ℕ):ZMod q)) from by ring]
 rw[an,h9]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem f6 {m v K g:ℕ} [NeZero m]
  (h6:m.Coprime 3) (g5:m.Coprime 10)
  (h4:3<=g) (ej:Odd g)
  (hK:m*3^(v-4)<=1+9*(K/2)) (t:ZMod m):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\∃T:ZMod (m*3^v),
        (∑k∈𝒥 K,(e k:ZMod (m*3^v))
          *aF (m*3^v) (4*K+g) k)=T
      /\((𝒷 (𝓑 m (3^v)) (ZMod m)) T
         =81*t)
      /\((𝒷 (𝓖 (3^v) m) (ZMod (3^v))) T
         =0):=by
 set M:=m*3^(v-4)with hM
 have h7:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g2:M.Coprime 10:=𝓠.mpr
  ⟨g5,𝓬 _ (by norm_num)⟩
 have g4:m.Coprime (3^(v-4)):=h6.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with h5
 set s:ℕ:=(iv*(3^(v-4)-t.val%3^(v-4)))
    %3^(v-4)with hs
 set an:ℕ:=t.val+m*s with c2
 have g1:IsUnit (↑m:ZMod (3^(v-4))):=
  (𝓁 m (3^(v-4))).mpr g4
 have e5:(↑an:ZMod m)=t:=by
  rw[c2,𝓱,𝒻]
  have h0:(m:ZMod m)=0:=𝓷 m
  rw[h0,zero_mul,add_zero,𝓥,𝓯]
 have e4:3^(v-4)∣an:=by
  have en:(↑an:ZMod (3^(v-4)))=0:=by
    rw[c2,𝓱,𝒻]
    have e3:(↑s:ZMod (3^(v-4)))
        =↑(iv*(3^(v-4)-t.val%3^(v-4))):=by
      rw[hs,𝒵]
      exact 𝓾 _ _
    rw[e3,𝒻]
    have ds:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[h5,𝓥,𝓯]
    rw[ds]
    have g6:(↑(3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=-(↑(t.val%3^(v-4))):=by
      rw[𝔈 ((𝓃 _ h3).le)]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        𝓷 _
      rw[hN,zero_sub]
    rw[g6]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[𝒵]
      exact 𝓾 _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      𝓏 _ g1
    rw[←mul_assoc,h1,one_mul,add_neg_cancel]
  rw[←R (ZMod (3^(v-4))) (3^(v-4)) an]
  exact en
 obtain⟨e,he,hsum⟩:=
  cC g2 h4 ej hK (↑an:ZMod M)
 refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
 ·rw[c6]
  set S:=∑k∈𝒥 K,
      e k*(10^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9))with hS
  have g7:(↑S:ZMod M)=(↑an:ZMod M):=by
    rw[hS,𝓸,←hsum]
    apply 𝒴 rfl
    intro k _
    rw[𝒻]
  have eb:S≡an [MOD M]:=by
    have d0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
      congrArg 𝔹 g7
    rw[𝓨,𝓨]at d0
    rw[𝒹,d0]
  have cb:81*S≡81*an [MOD 81*M]:=
    𝔁 81 eb
  have c0:m*3^v∣81*M:=by
    rw[hM,show(81:ℕ)=3^4 from by norm_num]
    have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
      ring
    rw[hA,←pow_add]
    exact 𝔍 m (pow_dvd_pow 3 (by omega))
  have e6:81*S≡81*an [MOD m*3^v]:=by
    rw[𝒹]at cb⊢
    rw[←𝓼 _ c0,cb,
      𝓼 _ c0]
  have hcast:((81*S:ℕ):ZMod (m*3^v))
      =((81*an:ℕ):ZMod (m*3^v)):=
    (𝒵 _ _ _).mpr e6
  rw[←hcast,𝒻,𝓮,𝓸,
    𝓡,𝓡]
  apply 𝒴 rfl
  intro k _
  push_cast
  ring
 ·have hc:=map_natCast (𝒷 (𝓑 m (3^v))
      (ZMod m)) (81*an)
  rw[hc,𝒻,𝓮,e5]
 ·have hc:=map_natCast (𝒷 (𝓖 (3^v) m)
      (ZMod (3^v))) (81*an)
  rw[hc]
  rw[R (ZMod (3^v)) (3^v) (81*an)]
  obtain⟨w,hw⟩:=e4
  rw[hw,show(81:ℕ)=3^4 from by norm_num]
  have hA:3^4*(3^(v-4)*w)=3^(4+(v-4))*w:=by
    rw[←mul_assoc,←pow_add]
  rw[hA]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
end o
namespace o
set_option maxHeartbeats 800000 in
theorem a9 {q:ℕ} (L:List ℕ):
  ((𝒜 10 L:ℕ):ZMod q)=𝒜 (10:ZMod q) L:=by
 induction L with
 | nil=>simp[𝒜]
 | cons d t ih=>simp[𝒜,ih]
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem c1 {m K g:ℕ} (hK:1<=K):
  ∑k∈𝒥 K,Z m (4*K+g) (2*k+1)
    =((10:ZMod m)+(10:ZMod m)^(2*K+g))
        *∑k∈𝒥 K,(10:ZMod m)^(2*k):=by
 have an:∑k∈𝒥 K,Z m (4*K+g) (2*k+1)
    =∑k∈𝒥 K,(10:ZMod m)^(2*k+1)
      +∑k∈𝒥 K,
         (10:ZMod m)^(4*K+g-1-(2*k+1)):=by
  rw[←𝓺]
  apply 𝒴 rfl
  intro k _
  rfl
 rw[an]
 have hA:∑k∈𝒥 K,(10:ZMod m)^(2*k+1)
    =(10:ZMod m)*∑k∈𝒥 K,(10:ZMod m)^(2*k):=by
  rw[𝓡]
  apply 𝒴 rfl
  intro k _
  rw[pow_succ]
  ring
 have hB:∑k∈𝒥 K,(10:ZMod m)^(4*K+g-1-(2*k+1))
    =(10:ZMod m)^(2*K+g)
        *∑k∈𝒥 K,(10:ZMod m)^(2*k):=by
  have c0:∑k∈𝒥 K,
      (10:ZMod m)^(4*K+g-1-(2*k+1))
      =∑j∈𝒥 K,(10:ZMod m)^(2*K+g+2*j):=by
    rw[←𝔾 (fun j=>(10:ZMod m)^(2*K+g+2*j)) K]
    apply 𝒴 rfl
    intro k hk
    rw[𝓋]at hk
    congr 1
    omega
  rw[c0,𝓡]
  apply 𝒴 rfl
  intro j _
  rw[pow_add]
 rw[hA,hB]
 ring
end o
namespace o
set_option maxHeartbeats 800000 in
theorem gR {v K:ℕ} (hv:2<=v) (hK:3^(v-2)∣K):
  3^v∣9*(∑k∈𝒥 K,(100:ℕ)^k):=by
 have an:(100:ℕ)^K≡1^K [MOD 99]:=
  𝔐 K (by norm_num:(100:ℕ)≡1 [MOD 99])
 rw[one_pow]at an
 have e3:99∣100^K-1:=
  (𝔯 (𝓐 _ _ (by norm_num))).mp an.symm
 have cb:(∑k∈𝒥 K,(100:ℕ)^k)
    =(100^K-1)/99:=
  Nat.geomSum_eq (by norm_num) K
 have ds:99*(∑k∈𝒥 K,(100:ℕ)^k)
    =100^K-1:=by
  rw[cb,mul_comm,Nat.div_mul_cancel e3]
 have c0:3^v∣100^K-1:=by
  have h:100^K=10^(2*K):=by
    rw[show(100:ℕ)=10^2 from by norm_num,←pow_mul]
  rw[h]
  exact bu hv (mul_comm K 2▸dvd_mul_of_dvd_left hK 2)
 rw[←ds]at c0
 obtain⟨w,hw⟩:=c0
 have d0:3^(v-2)∣11*(∑k∈𝒥 K,(100:ℕ)^k):=by
  refine⟨w, ?_⟩
  have heq:9*(11*(∑k∈𝒥 K,(100:ℕ)^k))
      =9*(3^(v-2)*w):=by
    have h1:9*(11*(∑k∈𝒥 K,(100:ℕ)^k))
        =99*(∑k∈𝒥 K,(100:ℕ)^k):=by ring
    rw[h1,hw]
    have h2:9*(3^(v-2)*w)=3^v*w:=by
      rw[show(9:ℕ)=3^2 from by norm_num,←mul_assoc,←pow_add,
        show 2+(v-2)=v from by omega]
    rw[h2]
  exact 𝔫 (by norm_num) heq
 have c2:(3^(v-2)).Coprime 11:=
  𝓬 _ (by norm_num)
 have hR:3^(v-2)∣∑k∈𝒥 K,(100:ℕ)^k:=
  c2.dvd_of_dvd_mul_left d0
 obtain⟨s,hs⟩:=hR
 refine⟨s, ?_⟩
 rw[hs]
 have:9*(3^(v-2)*s)=3^v*s:=by
  rw[show(9:ℕ)=3^2 from by norm_num,←mul_assoc,←pow_add,
    show 2+(v-2)=v from by omega]
 rw[this]
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem af {q m':ℕ} (h:m'∣q):
  (𝒷 h (ZMod m')) (10:ZMod q)=10:=by
 have hh:=map_natCast (𝒷 h (ZMod m')) (10:ℕ)
 simpa using hh
set_option maxHeartbeats 800000 in
theorem b0 {q m':ℕ} (h:m'∣q):
  (𝒷 h (ZMod m')) (9:ZMod q)=9:=by
 have hh:=map_natCast (𝒷 h (ZMod m')) (9:ℕ)
 simpa using hh
set_option maxHeartbeats 800000 in
theorem a8 {q m':ℕ} (h:m'∣q) (L:List ℕ):
  (𝒷 h (ZMod m')) (𝒜 (10:ZMod q) L)
    =𝒜 (10:ZMod m') L:=by
 induction L with
 | nil=>simp[𝒜]
 | cons d t ih=>
  rw[show 𝒜 (10:ZMod q) (d::t)
      =(d:ZMod q)+10*𝒜 (10:ZMod q) t from rfl]
  rw[map_add,map_natCast,map_mul,ih,af]
  rfl
set_option maxHeartbeats 800000 in
theorem b1 {q m':ℕ} (h:m'∣q) (L i:ℕ):
  (𝒷 h (ZMod m')) (Z q L i)=Z m' L i:=by
 unfold Z
 rw[map_add,map_pow,map_pow,af]
set_option maxHeartbeats 800000 in
theorem dm {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10) (hv:2<=v) (g6:1<=K)
  (de:List ℕ) (hle:de.length=le)
  (C:List ℕ) (hC:C.length=g)
  (hl:3<=g) (e4:Odd g)
  (e3:m*3^(v-4)<=1+9*(K/2))
  (g7:3^(v-2)∣K)
  (hh:3^v∣𝒜 10 de)
  (en:3^v∣𝒜 10 de.reverse)
  (g5:3^v∣𝒜 10 C):
  ∃e':ℕ->ℕ,(∀k,e' k<=9)
    /\m*3^v∣𝒜 10
        (de++(((𝒯 (2*K)).map (J e')++C)
         ++((𝒯 (2*K)).map (J e')).reverse)
         ++de.reverse):=by
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have ds:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have eb:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[𝓁]
  exact 𝓠.mpr ⟨cb.symm.pow_left le,ds.symm⟩
 set E:ZMod m:=𝒜 (10:ZMod m) de
    +𝒜 (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=𝒜 (10:ZMod m) C*(10:ZMod m)^(2*K)
    +9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 obtain⟨e',d0,T,c2,h5,h4⟩:=
  f6 c0 cb hl e4 e3 t
 refine⟨e',d0, ?_⟩
 have an:(𝒜 (10:ZMod q)
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))
    =(𝒜 (10:ZMod q) de
        +𝒜 (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(𝒜 (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈𝒥 K,
            ((9:ZMod q)*Z q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(Z q (4*K+g) (2*k)
               -Z q (4*K+g) (2*k+1)))):=
  bZ de hle e' d0 C hC
 simp only[aF]at c2
 have e6:∑k∈𝒥 K,
    ((9:ZMod q)*Z q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(Z q (4*K+g) (2*k)-Z q (4*K+g) (2*k+1)))
    =9*(∑k∈𝒥 K,Z q (4*K+g) (2*k+1))+T:=by
  rw[𝓺,c2,←𝓡]
 rw[e6]at an
 have h3:(𝒜 (10:ZMod m)
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (𝒷 (𝓑 m (3^v))
    (ZMod m)) an
  rw[a8]at hcast
  rw[map_add,map_add,a8,map_mul,a8,
    map_pow,af]at hcast
  rw[map_mul,map_pow,af]at hcast
  rw[map_add,map_mul,a8,map_pow,af]at hcast
  rw[map_add]at hcast
  have h9:(𝒷 (𝓑 m (3^v)) (ZMod m))
      (9*∑k∈𝒥 K,Z q (4*K+g) (2*k+1))
      =9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,b0]
    congr 1
    apply 𝒴 rfl
    intro k _
    exact b1 _ _ _
  rw[h9,h5]at hcast
  rw[hcast]
  have ho:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[𝓏 _ eb,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(𝒜 (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[ho]
  ring
 have h0:(𝒜 (10:ZMod (3^v))
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (𝒷 (𝓖 (3^v) m)
    (ZMod (3^v))) an
  rw[a8]at hcast
  rw[map_add,map_add,a8,map_mul,a8,
    map_pow,af]at hcast
  rw[map_mul,map_pow,af]at hcast
  rw[map_add,map_mul,a8,map_pow,af]at hcast
  rw[map_add]at hcast
  have h6:𝒜 (10:ZMod (3^v)) de=0:=by
    rw[←a9]
    exact(R (ZMod (3^v)) (3^v) _).mpr hh
  have ej:𝒜 (10:ZMod (3^v)) de.reverse=0:=by
    rw[←a9]
    exact(R (ZMod (3^v)) (3^v) _).mpr en
  have g4:𝒜 (10:ZMod (3^v)) C=0:=by
    rw[←a9]
    exact(R (ZMod (3^v)) (3^v) _).mpr g5
  have g2:(𝒷 (𝓖 (3^v) m) (ZMod (3^v)))
      (9*∑k∈𝒥 K,Z q (4*K+g) (2*k+1))=0:=by
    rw[map_mul,map_sum,b0]
    have hn:∑k∈𝒥 K,
        (𝒷 (𝓖 (3^v) m) (ZMod (3^v)))
         (Z q (4*K+g) (2*k+1))
        =∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1):=
      𝒴 rfl (fun k _=>b1 _ _ _)
    rw[hn,c1 g6]
    have g1:∑k∈𝒥 K,(10:ZMod (3^v))^(2*k)
        =((∑k∈𝒥 K,(100:ℕ)^k:ℕ):ZMod (3^v)):=by
      rw[𝓸]
      apply 𝒴 rfl
      intro k _
      rw[pow_mul]
      rw[show(10:ZMod (3^v))^2
         =((100:ℕ):ZMod (3^v)) from by norm_cast]
      rw[←𝔲]
    rw[g1]
    have e5:(9:ZMod (3^v))
        *((∑k∈𝒥 K,(100:ℕ)^k:ℕ):ZMod (3^v))
        =0:=by
      rw[show(9:ZMod (3^v))=((9:ℕ):ZMod (3^v)) from by
        norm_cast]
      rw[←𝒻]
      exact(R (ZMod (3^v)) (3^v) _).mpr
        (gR hv g7)
    rw[show(9:ZMod (3^v))
        *(((10:ZMod (3^v))+(10:ZMod (3^v))^(2*K+g))
         *((∑k∈𝒥 K,(100:ℕ)^k:ℕ):ZMod (3^v)))
        =(9*((∑k∈𝒥 K,(100:ℕ)^k:ℕ):ZMod (3^v)))
         *((10:ZMod (3^v))+(10:ZMod (3^v))^(2*K+g))
        from by ring]
    rw[e5,zero_mul]
  rw[g2,h4]at hcast
  rw[hcast,h6,ej,g4]
  ring
 have h8:m∣𝒜 10
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[a9]
  exact h3
 have h7:3^v∣𝒜 10
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[a9]
  exact h0
 exact 𝔄 (c0.pow_right v) h8 h7
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem dV {m v K g:ℕ} [NeZero m]
  (h9:m.Coprime 3) (g6:m.Coprime 10)
  (h6:3<=g) (ej:Odd g)
  (hK:m*3^(v-4)<=1+9*(K/2)) (t:ZMod m) (s₀:ℕ):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\∃T:ZMod (m*3^v),
        (∑k∈𝒥 K,(e k:ZMod (m*3^v))
          *aF (m*3^v) (4*K+g) k)=T
      /\((𝒷 (𝓑 m (3^v)) (ZMod m)) T
         =81*t)
      /\((𝒷 (𝓖 (3^v) m) (ZMod (3^v))) T
         =81*(s₀:ZMod (3^v))):=by
 set M:=m*3^(v-4)with hM
 have hh:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g2:M.Coprime 10:=𝓠.mpr
  ⟨g6,𝓬 _ (by norm_num)⟩
 have g4:m.Coprime (3^(v-4)):=h9.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with h7
 set s:ℕ:=(iv*(s₀%3^(v-4)+3^(v-4)
    -t.val%3^(v-4)))%3^(v-4)with hs
 set an:ℕ:=t.val+m*s with cb
 have g1:IsUnit (↑m:ZMod (3^(v-4))):=
  (𝓁 m (3^(v-4))).mpr g4
 have e5:(↑an:ZMod m)=t:=by
  rw[cb,𝓱,𝒻]
  have h0:(m:ZMod m)=0:=𝓷 m
  rw[h0,zero_mul,add_zero,𝓥,𝓯]
 have e4:an≡s₀ [MOD 3^(v-4)]:=by
  have en:(↑an:ZMod (3^(v-4)))=↑(s₀%3^(v-4)):=by
    rw[cb,𝓱,𝒻]
    have e3:(↑s:ZMod (3^(v-4)))
        =↑(iv*(s₀%3^(v-4)+3^(v-4)
         -t.val%3^(v-4))):=by
      rw[hs,𝒵]
      exact 𝓾 _ _
    rw[e3,𝒻]
    have ds:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[h7,𝓥,𝓯]
    rw[ds]
    have h8:t.val%3^(v-4)<= s₀%3^(v-4)+3^(v-4):=by
      have h:=𝓃 (t.val) h3
      have h':=𝓃 s₀ h3
      omega
    have g7:(↑(s₀%3^(v-4)+3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=↑(s₀%3^(v-4))
         -↑(t.val%3^(v-4)):=by
      rw[𝔈 h8,𝓱]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        𝓷 _
      rw[hN,add_zero]
    rw[g7]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[𝒵]
      exact 𝓾 _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      𝓏 _ g1
    rw[←mul_assoc,h1,one_mul,add_sub_cancel]
  have c0:(↑an:ZMod (3^(v-4))).val
      =(↑(s₀%3^(v-4)):ZMod (3^(v-4))).val:=
    congrArg 𝔹 en
  rw[𝓨,𝓨]at c0
  rw[𝒹,c0,𝕷]
 obtain⟨e,he,hsum⟩:=
  cC g2 h6 ej hK (↑an:ZMod M)
 refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
 ·rw[c6]
  set S:=∑k∈𝒥 K,
      e k*(10^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9))with hS
  have h5:(↑S:ZMod M)=(↑an:ZMod M):=by
    rw[hS,𝓸,←hsum]
    apply 𝒴 rfl
    intro k _
    rw[𝒻]
  have eb:S≡an [MOD M]:=by
    have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
      congrArg 𝔹 h5
    rw[𝓨,𝓨]at c0
    rw[𝒹,c0]
  have d0:81*S≡81*an [MOD 81*M]:=
    𝔁 81 eb
  have c2:m*3^v∣81*M:=by
    rw[hM,show(81:ℕ)=3^4 from by norm_num]
    have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
      ring
    rw[hA,←pow_add]
    exact 𝔍 m (pow_dvd_pow 3 (by omega))
  have e6:81*S≡81*an [MOD m*3^v]:=by
    rw[𝒹]at d0⊢
    rw[←𝓼 _ c2,d0,
      𝓼 _ c2]
  have hcast:((81*S:ℕ):ZMod (m*3^v))
      =((81*an:ℕ):ZMod (m*3^v)):=
    (𝒵 _ _ _).mpr e6
  rw[←hcast,𝒻,𝓮,𝓸,
    𝓡,𝓡]
  apply 𝒴 rfl
  intro k _
  push_cast
  ring
 ·have hc:=map_natCast (𝒷 (𝓑 m (3^v))
      (ZMod m)) (81*an)
  rw[hc,𝒻,𝓮,e5]
 ·have hc:=map_natCast (𝒷 (𝓖 (3^v) m)
      (ZMod (3^v))) (81*an)
  rw[hc]
  have g5:3^v∣81*3^(v-4):=by
    refine⟨3^(4-v), ?_⟩
    rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
    congr 1
    omega
  have h4:81*an≡81*s₀ [MOD 3^v]:=
    𝔒 g5 (𝔁 81 e4)
  have hcast:((81*an:ℕ):ZMod (3^v))
      =((81*s₀:ℕ):ZMod (3^v)):=
    (𝒵 _ _ _).mpr h4
  rw[hcast]
  push_cast
  ring
set_option maxHeartbeats 800000 in
theorem bh {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10)
  (de:List ℕ) (hle:de.length=le)
  (C:List ℕ) (hC:C.length=g)
  (g5:3<=g) (e4:Odd g)
  (e3:m*3^(v-4)<=1+9*(K/2))
  (s₀:ℕ)
  (g6:(𝒜 (10:ZMod (3^v)) de
      +𝒜 (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+g)))
    +(10:ZMod (3^v))^le
      *(𝒜 (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(9*∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0):
  ∃e':ℕ->ℕ,(∀k,e' k<=9)
    /\m*3^v∣𝒜 10
        (de++(((𝒯 (2*K)).map (J e')++C)
         ++((𝒯 (2*K)).map (J e')).reverse)
         ++de.reverse):=by
 classical
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have ds:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have e6:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[𝓁]
  exact 𝓠.mpr ⟨cb.symm.pow_left le,ds.symm⟩
 set E:ZMod m:=𝒜 (10:ZMod m) de
    +𝒜 (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=𝒜 (10:ZMod m) C*(10:ZMod m)^(2*K)
    +9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 obtain⟨e',d0,T,c2,g1,en⟩:=
  dV c0 cb g5 e4 e3 t s₀
 refine⟨e',d0, ?_⟩
 have an:(𝒜 (10:ZMod q)
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))
    =(𝒜 (10:ZMod q) de
        +𝒜 (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(𝒜 (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈𝒥 K,
            ((9:ZMod q)*Z q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(Z q (4*K+g) (2*k)
               -Z q (4*K+g) (2*k+1)))):=
  bZ de hle e' d0 C hC
 simp only[aF]at c2
 have e5:∑k∈𝒥 K,
    ((9:ZMod q)*Z q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(Z q (4*K+g) (2*k)-Z q (4*K+g) (2*k+1)))
    =9*(∑k∈𝒥 K,Z q (4*K+g) (2*k+1))+T:=by
  rw[𝓺,c2,←𝓡]
 rw[e5]at an
 have ej:(𝒜 (10:ZMod m)
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (𝒷 (𝓑 m (3^v))
    (ZMod m)) an
  rw[a8]at hcast
  rw[map_add,map_add,a8,map_mul,a8,
    map_pow,af]at hcast
  rw[map_mul,map_pow,af]at hcast
  rw[map_add,map_mul,a8,map_pow,af]at hcast
  rw[map_add]at hcast
  have h9:(𝒷 (𝓑 m (3^v)) (ZMod m))
      (9*∑k∈𝒥 K,Z q (4*K+g) (2*k+1))
      =9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,b0]
    congr 1
    apply 𝒴 rfl
    intro k _
    exact b1 _ _ _
  rw[h9,g1]at hcast
  rw[hcast]
  have h0:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[𝓏 _ e6,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(𝒜 (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[h0]
  ring
 have eb:(𝒜 (10:ZMod (3^v))
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (𝒷 (𝓖 (3^v) m)
    (ZMod (3^v))) an
  rw[a8]at hcast
  rw[map_add,map_add,a8,map_mul,a8,
    map_pow,af]at hcast
  rw[map_mul,map_pow,af]at hcast
  rw[map_add,map_mul,a8,map_pow,af]at hcast
  rw[map_add]at hcast
  have g7:(𝒷 (𝓖 (3^v) m) (ZMod (3^v)))
      (9*∑k∈𝒥 K,Z q (4*K+g) (2*k+1))
      =9*∑k∈𝒥 K,
         Z (3^v) (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,b0]
    congr 1
    apply 𝒴 rfl
    intro k _
    exact b1 _ _ _
  rw[g7,en]at hcast
  rw[hcast]
  linear_combination g6
 have g4:m∣𝒜 10
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[a9]
  exact ej
 have g2:3^v∣𝒜 10
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[a9]
  exact eb
 exact 𝔄 (c0.pow_right v) g4 g2
set_option maxHeartbeats 800000 in
theorem dz {m v K g:ℕ} [NeZero m]
  (ho:m.Coprime 3) (h5:m.Coprime 10)
  (h6:m.Coprime 11) (en:m.Coprime 101)
  (hh:3<=g) (h4:Even g)
  (hK:m*3^(v-4)<=1+9*(K/2)) (t:ZMod m) (s₀:ℕ):
  ∃e:ℕ->ℕ,(∀k,e k<=9)
    /\∃T:ZMod (m*3^v),
        (∑k∈𝒥 K,(e k:ZMod (m*3^v))
          *aF (m*3^v) (4*K+g) k)=T
      /\((𝒷 (𝓑 m (3^v)) (ZMod m)) T
         =81*t)
      /\((𝒷 (𝓖 (3^v) m) (ZMod (3^v))) T
         =81*(s₀:ZMod (3^v))):=by
 set M:=m*3^(v-4)with hM
 have ht:0< m:=ĕ m
 have h3:(0:ℕ)<3^(v-4):=pow_pos (by norm_num) _
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero M:=⟨by
  rw[hM]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 have g4:M.Coprime 10:=𝓠.mpr
  ⟨h5,𝓬 _ (by norm_num)⟩
 have g5:M.Coprime 11:=𝓠.mpr
  ⟨h6,𝓬 _ (by norm_num)⟩
 have eb:M.Coprime 101:=𝓠.mpr
  ⟨en,𝓬 _ (by norm_num)⟩
 have g6:m.Coprime (3^(v-4)):=ho.pow_right _
 set iv:ℕ:=((m:ZMod (3^(v-4)))⁻¹).val with hl
 set s:ℕ:=(iv*(s₀%3^(v-4)+3^(v-4)
    -t.val%3^(v-4)))%3^(v-4)with hs
 set an:ℕ:=t.val+m*s with cb
 have g2:IsUnit (↑m:ZMod (3^(v-4))):=
  (𝓁 m (3^(v-4))).mpr g6
 have e5:(↑an:ZMod m)=t:=by
  rw[cb,𝓱,𝒻]
  have h0:(m:ZMod m)=0:=𝓷 m
  rw[h0,zero_mul,add_zero,𝓥,𝓯]
 have e4:an≡s₀ [MOD 3^(v-4)]:=by
  have g1:(↑an:ZMod (3^(v-4)))=↑(s₀%3^(v-4)):=by
    rw[cb,𝓱,𝒻]
    have e3:(↑s:ZMod (3^(v-4)))
        =↑(iv*(s₀%3^(v-4)+3^(v-4)
         -t.val%3^(v-4))):=by
      rw[hs,𝒵]
      exact 𝓾 _ _
    rw[e3,𝒻]
    have ds:(↑iv:ZMod (3^(v-4)))=(↑m)⁻¹:=by
      rw[hl,𝓥,𝓯]
    rw[ds]
    have hn:t.val%3^(v-4)<= s₀%3^(v-4)+3^(v-4):=by
      have h:=𝓃 (t.val) h3
      have h':=𝓃 s₀ h3
      omega
    have h7:(↑(s₀%3^(v-4)+3^(v-4)-t.val%3^(v-4))
        :ZMod (3^(v-4)))=↑(s₀%3^(v-4))
         -↑(t.val%3^(v-4)):=by
      rw[𝔈 hn,𝓱]
      have hN:((3^(v-4):ℕ):ZMod (3^(v-4)))=0:=
        𝓷 _
      rw[hN,add_zero]
    rw[h7]
    have hr:(↑(t.val%3^(v-4)):ZMod (3^(v-4)))
        =↑(t.val):=by
      rw[𝒵]
      exact 𝓾 _ _
    rw[hr]
    have h1:(↑m:ZMod (3^(v-4)))*(↑m)⁻¹=1:=
      𝓏 _ g2
    rw[←mul_assoc,h1,one_mul,add_sub_cancel]
  have c0:(↑an:ZMod (3^(v-4))).val
      =(↑(s₀%3^(v-4)):ZMod (3^(v-4))).val:=
    congrArg 𝔹 g1
  rw[𝓨,𝓨]at c0
  rw[𝒹,c0,𝕷]
 obtain⟨e,he,hsum⟩:=
  dG g4 g5 eb hh h4 hK (↑an:ZMod M)
 refine⟨e,he,(((81*an:ℕ):ZMod (m*3^v))), ?_, ?_, ?_⟩
 ·rw[c6]
  set S:=∑k∈𝒥 K,
      e k*(10^(2*k)
         *((10^(4*K+g-2-4*k)-1)/9))with hS
  have h9:(↑S:ZMod M)=(↑an:ZMod M):=by
    rw[hS,𝓸,←hsum]
    apply 𝒴 rfl
    intro k _
    rw[𝒻]
  have ej:S≡an [MOD M]:=by
    have c0:(↑S:ZMod M).val=(↑an:ZMod M).val:=
      congrArg 𝔹 h9
    rw[𝓨,𝓨]at c0
    rw[𝒹,c0]
  have d0:81*S≡81*an [MOD 81*M]:=
    𝔁 81 ej
  have c2:m*3^v∣81*M:=by
    rw[hM,show(81:ℕ)=3^4 from by norm_num]
    have hA:3^4*(m*3^(v-4))=m*(3^4*3^(v-4)):=by
      ring
    rw[hA,←pow_add]
    exact 𝔍 m (pow_dvd_pow 3 (by omega))
  have e6:81*S≡81*an [MOD m*3^v]:=by
    rw[𝒹]at d0⊢
    rw[←𝓼 _ c2,d0,
      𝓼 _ c2]
  have hcast:((81*S:ℕ):ZMod (m*3^v))
      =((81*an:ℕ):ZMod (m*3^v)):=
    (𝒵 _ _ _).mpr e6
  rw[←hcast,𝒻,𝓮,𝓸,
    𝓡,𝓡]
  apply 𝒴 rfl
  intro k _
  push_cast
  ring
 ·have hc:=map_natCast (𝒷 (𝓑 m (3^v))
      (ZMod m)) (81*an)
  rw[hc,𝒻,𝓮,e5]
 ·have hc:=map_natCast (𝒷 (𝓖 (3^v) m)
      (ZMod (3^v))) (81*an)
  rw[hc]
  have g7:3^v∣81*3^(v-4):=by
    refine⟨3^(4-v), ?_⟩
    rw[show(81:ℕ)=3^4 from by norm_num,←pow_add,←pow_add]
    congr 1
    omega
  have h8:81*an≡81*s₀ [MOD 3^v]:=
    𝔒 g7 (𝔁 81 e4)
  have hcast:((81*an:ℕ):ZMod (3^v))
      =((81*s₀:ℕ):ZMod (3^v)):=
    (𝒵 _ _ _).mpr h8
  rw[hcast]
  push_cast
  ring
set_option maxHeartbeats 800000 in
theorem bA {m v le K g:ℕ} [NeZero m]
  (c0:m.Coprime 3) (cb:m.Coprime 10)
  (ej:m.Coprime 11) (e4:m.Coprime 101)
  (de:List ℕ) (hle:de.length=le)
  (C:List ℕ) (hC:C.length=g)
  (g7:3<=g) (eb:Even g)
  (e3:m*3^(v-4)<=1+9*(K/2))
  (s₀:ℕ)
  (h0:(𝒜 (10:ZMod (3^v)) de
      +𝒜 (10:ZMod (3^v)) de.reverse
         *(10:ZMod (3^v))^(le+(4*K+g)))
    +(10:ZMod (3^v))^le
      *(𝒜 (10:ZMod (3^v)) C
         *(10:ZMod (3^v))^(2*K)
        +(9*∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1)
         +81*(s₀:ZMod (3^v))))=0):
  ∃e':ℕ->ℕ,(∀k,e' k<=9)
    /\m*3^v∣𝒜 10
        (de++(((𝒯 (2*K)).map (J e')++C)
         ++((𝒯 (2*K)).map (J e')).reverse)
         ++de.reverse):=by
 classical
 set q:=m*3^v with hq
 haveI:NeZero q:=⟨by
  rw[hq]
  exact mul_ne_zero (L m) (pow_ne_zero _ (by norm_num))⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 have ds:m.Coprime 81:=by
  have h:=c0.pow_right 4
  norm_num at h⊢
  exact h
 have e6:IsUnit ((10:ZMod m)^le*81):=by
  rw[show((10:ZMod m)^le*81)
      =((10^le*81:ℕ):ZMod m) from by push_cast;ring]
  rw[𝓁]
  exact 𝓠.mpr ⟨cb.symm.pow_left le,ds.symm⟩
 set E:ZMod m:=𝒜 (10:ZMod m) de
    +𝒜 (10:ZMod m) de.reverse
        *(10:ZMod m)^(le+(4*K+g))with hE
 set X:ZMod m:=𝒜 (10:ZMod m) C*(10:ZMod m)^(2*K)
    +9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1)with hX
 set t:ZMod m:=-(E+(10:ZMod m)^le*X)
    *((10:ZMod m)^le*81)⁻¹ with ht
 obtain⟨e',d0,T,c2,g4,g2⟩:=
  dz c0 cb ej e4 g7 eb e3 t s₀
 refine⟨e',d0, ?_⟩
 have an:(𝒜 (10:ZMod q)
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))
    =(𝒜 (10:ZMod q) de
        +𝒜 (10:ZMod q) de.reverse
          *(10:ZMod q)^(le+(4*K+g)))
      +(10:ZMod q)^le
         *(𝒜 (10:ZMod q) C*(10:ZMod q)^(2*K)
          +∑k∈𝒥 K,
            ((9:ZMod q)*Z q (4*K+g) (2*k+1)
            +(e' k:ZMod q)
              *(Z q (4*K+g) (2*k)
               -Z q (4*K+g) (2*k+1)))):=
  bZ de hle e' d0 C hC
 simp only[aF]at c2
 have e5:∑k∈𝒥 K,
    ((9:ZMod q)*Z q (4*K+g) (2*k+1)
      +(e' k:ZMod q)
         *(Z q (4*K+g) (2*k)-Z q (4*K+g) (2*k+1)))
    =9*(∑k∈𝒥 K,Z q (4*K+g) (2*k+1))+T:=by
  rw[𝓺,c2,←𝓡]
 rw[e5]at an
 have g1:(𝒜 (10:ZMod m)
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (𝒷 (𝓑 m (3^v))
    (ZMod m)) an
  rw[a8]at hcast
  rw[map_add,map_add,a8,map_mul,a8,
    map_pow,af]at hcast
  rw[map_mul,map_pow,af]at hcast
  rw[map_add,map_mul,a8,map_pow,af]at hcast
  rw[map_add]at hcast
  have h9:(𝒷 (𝓑 m (3^v)) (ZMod m))
      (9*∑k∈𝒥 K,Z q (4*K+g) (2*k+1))
      =9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,b0]
    congr 1
    apply 𝒴 rfl
    intro k _
    exact b1 _ _ _
  rw[h9,g4]at hcast
  rw[hcast]
  have h4:((10:ZMod m)^le*81)*t
      =-(E+(10:ZMod m)^le*X):=by
    rw[ht]
    rw[show(10:ZMod m)^le*81
        *(-(E+(10:ZMod m)^le*X)*((10:ZMod m)^le*81)⁻¹)
        =-(E+(10:ZMod m)^le*X)
         *((10:ZMod m)^le*81*((10:ZMod m)^le*81)⁻¹)
        from by ring]
    rw[𝓏 _ e6,mul_one]
  rw[←hE]
  rw[show E+(10:ZMod m)^le*(𝒜 (10:ZMod m) C
         *(10:ZMod m)^(2*K)
        +(9*∑k∈𝒥 K,Z m (4*K+g) (2*k+1)
         +81*t))
      =E+(10:ZMod m)^le*X+((10:ZMod m)^le*81)*t
      from by rw[hX];ring]
  rw[h4]
  ring
 have en:(𝒜 (10:ZMod (3^v))
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse))=0:=by
  have hcast:=congrArg (𝒷 (𝓖 (3^v) m)
    (ZMod (3^v))) an
  rw[a8]at hcast
  rw[map_add,map_add,a8,map_mul,a8,
    map_pow,af]at hcast
  rw[map_mul,map_pow,af]at hcast
  rw[map_add,map_mul,a8,map_pow,af]at hcast
  rw[map_add]at hcast
  have h3:(𝒷 (𝓖 (3^v) m) (ZMod (3^v)))
      (9*∑k∈𝒥 K,Z q (4*K+g) (2*k+1))
      =9*∑k∈𝒥 K,
         Z (3^v) (4*K+g) (2*k+1):=by
    rw[map_mul,map_sum,b0]
    congr 1
    apply 𝒴 rfl
    intro k _
    exact b1 _ _ _
  rw[h3,g2]at hcast
  rw[hcast]
  linear_combination h0
 have g6:m∣𝒜 10
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod m) m _]
  rw[a9]
  exact g1
 have g5:3^v∣𝒜 10
    (de++(((𝒯 (2*K)).map (J e')++C)
        ++((𝒯 (2*K)).map (J e')).reverse)
        ++de.reverse):=by
  rw[←R (ZMod (3^v)) (3^v) _]
  rw[a9]
  exact en
 exact 𝔄 (c0.pow_right v) g6 g5
set_option maxHeartbeats 800000 in
theorem ao (D MID:List ℕ) (hD:D≠[])
  (c0:∀x∈D,x<10) (e3:D.head hD≠0)
  (d0:MID.Palindrome) (hd:∀x∈MID,x<10)
  {L:List ℕ} (hL:L=D++MID++D.reverse) {P:ℕ}
  (hP:P=𝒜 10 L):
  P≠0/\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length=2*D.length+MID.length
    /\(𝒢 10 P).sum=2*D.sum+MID.sum:=by
 subst hP;subst hL
 have c2:D.reverse≠[]:=𝖋.mpr hD
 have ds:∀x∈D++MID++D.reverse,x<10:=by
  intro x hx
  rcases 𝒳.mp hx with hx | hx
  · rcases 𝒳.mp hx with hx | hx
    · exact c0 x hx
    · exact hd x hx
  · exact c0 x (𝔘.mp hx)
 have cb:D++MID++D.reverse≠[]:=by
  intro h
  exact c2 (𝓩.mp h).2
 have hgl? :(D++MID++D.reverse).getLast?
    =some (D.head hD):=by
  rw[𝖜,𝖛]
  have e5:D.head? =some (D.head hD):=𝔙 hD
  rw[e5]
  simp
 have hlast:∀h:D++MID++D.reverse≠[],
    (D++MID++D.reverse).getLast h≠0:=by
  intro h
  have heq:=(𝖙 h
    (a:=D.head hD)).mpr hgl?
  rw[heq];exact e3
 have an:𝒢 10 (𝒜 10 (D++MID++D.reverse))
    =D++MID++D.reverse:=
  𝕘 10 (by norm_num) _ ds hlast
 refine⟨?_, ?_, ?_, ?_⟩
 ·intro e4
  rw[e4]at an
  rw[t]at an
  exact cb an.symm
 ·rw[an]
  apply 𝓫
  show(D++MID++D.reverse).reverse=D++MID++D.reverse
  rw[𝓹,𝓹,𝕔,
    d0.reverse_eq,𝔔]
 ·rw[an]
  show(D++MID++D.reverse).length=_
  simp only[𝒬,𝓀]
  ring
 ·rw[an]
  show(D++MID++D.reverse).sum=_
  simp only[𝓣,𝔗]
  ring
set_option maxHeartbeats 800000 in
theorem bS (s:ℕ):
  𝒜 10 (𝒞 s 0)=0:=by
 induction s with
 | zero=>simp[𝒜]
 | succ s ih=>
  rw[𝔨,𝒜,ih]
  ring
set_option maxHeartbeats 800000 in
theorem aW {a' b' k:ℕ} (h:max a' b'<=k):
  2^a'*5^b'∣10^k:=by
 have an:(10:ℕ)^k=2^k*5^k:=by
  rw[show(10:ℕ)=2*5 from by norm_num,mul_pow]
 rw[an]
 exact 𝕪 (pow_dvd_pow 2 (by omega))
  (pow_dvd_pow 5 (by omega))
set_option maxHeartbeats 800000 in
def a5 (a' b' q:ℕ):ℕ:=
 (3^(q-2)-(𝒢 10 (9*2^a'*5^b')).sum/9%3^(q-2))
  %3^(q-2)
set_option maxHeartbeats 800000 in
def O (a' b' q:ℕ):ℕ:=
 ((𝒢 10 (9*2^a'*5^b')).sum/9+a5 a' b' q)/3^(q-2)
set_option maxHeartbeats 800000 in
theorem aI {a' b' q s₁ t:ℕ} (hq:4<=q)
  (hA:a'=0\/b'=0) (hM:max a' b'<= s₁):
  ∃D:List ℕ,D.Palindrome/\(∀x∈D,x<10)/\D≠[]
    /\(∀h:D≠[],D.head h≠0)
    /\2^a'*5^b'∣𝒜 10 D
    /\((𝒜 10 D:ZMod 81)=0)
    /\(D.sum=2*3^q*(O a' b' q+t))
    /\(a5 a' b' q<3^(q-2)
        /\D.length=2*((𝒢 10 (9*2^a'*5^b')).length
          +s₁+a5 a' b' q)+2*3^(q-2)*t):=by
 classical
 set V:=9*2^a'*5^b' with hV
 have hE:9∣V:=⟨2^a'*5^b',by rw[hV];ring⟩
 have e5:0<V:=by
  rw[hV]
  positivity
 have g6:9∣(𝒢 10 V).sum:=by
  have c0:=𝕄 V
  have:(𝒢 10 V).sum%9=0:=by
    have h':=c0
    rw[𝒹]at h'
    rw[h'.symm]
    exact 𝓲 hE
  exact 𝓪 this
 set an:=(𝒢 10 V).sum/9 with hN
 have h6:9*an=(𝒢 10 V).sum:=
  𝔬 g6
 set p3:=3^(q-2)with hK
 have d0:0<p3:=pow_pos (by norm_num) _
 set c2:=(p3-an%p3)%p3 with e6
 have g1:c2<p3:=𝓃 _ d0
 set w':=c2+p3*t with ej
 set X:=𝒢 10 V++𝒞 s₁ 0
    ++𝒞 w' 9 with hX
 have eb:∀x∈X,x<10:=by
  intro x hx
  rw[hX]at hx
  rcases 𝒳.mp hx with hx | hx
  · rcases 𝒳.mp hx with hx | hx
    · exact 𝕙 (b:=8) hx
    · have:=𝓴.mp hx
      omega
  · have:=𝓴.mp hx
    omega
 have ht:X≠[]:=by
  rw[hX]
  intro h
  have h1:=(𝓩.mp
    (𝓩.mp h).1).1
  exact(𝔷.mpr e5.ne') h1
 have h8:X.sum=9*(an+w'):=by
  rw[hX,𝓣,𝓣,𝓳,
    𝓳,←h6]
  ring
 have h7:(an+c2)%p3=0:=by
  have hS:an%p3<p3:=𝓃 _ d0
  by_cases hz:an%p3=0
  · have hB:c2=0:=by
      rw[e6,hz,𝓻,𝕏]
    rw[hB,𝕵]
    exact hz
  · apply 𝓲
    refine⟨an/p3+1, ?_⟩
    have hR:p3*(an/p3)+an%p3=an:=𝓈 _ _
    have h1:p3-an%p3<p3:=by omega
    have h2:c2=p3-an%p3:=by
      rw[e6]
      exact 𝔴 h1
    rw[h2,𝓰]
    omega
 obtain⟨c,hc⟩:=𝓪 h7
 have ds:X.sum=3^q*(c+t):=by
  rw[h8]
  rw[show an+w'=p3*c+p3*t from by
    rw[ej,←hc];ring]
  rw[show(3:ℕ)^q=9*3^(q-2) from by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(q-2)=q from by omega]]
  rw[←hK]
  ring
 set D:=X++X.reverse with hD
 have g7:D.Palindrome:=hD.symm▸𝔛 X
 have hn:∀x∈D,x<10:=by
  intro x hx
  rcases 𝒳.mp (hD▸hx)with hx | hx
  · exact eb x hx
  · exact eb x (𝔘.mp hx)
 have ho:D≠[]:=by
  rw[hD]
  intro h
  have:=𝓩.mp h
  exact ht this.1
 have hr:V%10≠0:=by
  intro h0
  have cb:10∣V:=𝓪 h0
  rcases hA with rfl | rfl
  · rw[hV,pow_zero,mul_one]at cb
    have h2:2∣9*5^b':=dvd_trans (by norm_num:2∣10) cb
    have c0:(9*5^b')≡1 [MOD 2]:=by
      have h5:(5:ℕ)≡1 [MOD 2]:=by decide
      have:=𝔑 (by decide:(9:ℕ)≡1 [MOD 2])
        (𝔐 b' h5)
      simpa using this
    rw[𝒹]at c0
    rw[𝓲 h2]at c0
    norm_num at c0
  · rw[hV,pow_zero,mul_one]at cb
    have h5:5∣9*2^a':=dvd_trans (by norm_num:5∣10) cb
    have hv:(5:ℕ).Coprime (2^a'):=
      (𝕧.mp (by decide:𝒦 2 5)).pow_right _
    have h9:5∣9:=hv.dvd_of_dvd_mul_right h5
    norm_num at h9
 have g2:(𝒢 10 V).head? =some (V%10):=by
  rw[𝕬 (by norm_num) e5]
  rfl
 have g4:X.head? =some (V%10):=by
  rw[hX,𝓿,𝓿,g2]
  simp
 have hC:∀h:D≠[],D.head h≠0:=by
  intro h
  have e3:D.head? =some (V%10):=by
    rw[hD,𝓿,g4]
    simp
  have e4:D.head? =some (D.head h):=𝔙 h
  rw[e3]at e4
  have hh:D.head h=V%10:=Option.some.inj e4.symm
  rw[hh]
  exact hr
 have h4:𝒜 10 X
    =V+10^((𝒢 10 V).length+s₁)*(10^w'-1):=by
  rw[hX,a3,a3,bS,
    aZ,𝔩]
  rw[𝒬,𝓇]
  ring
 have en:2^a'*5^b'∣𝒜 10 X:=by
  rw[h4]
  apply 𝒿
  · rw[hV]
    exact⟨9,by ring⟩
  · apply dvd_mul_of_dvd_left
    apply aW
    omega
 have h3:𝒜 10 D
    =𝒜 10 X+10^X.length
        *𝒜 10 X.reverse:=by
  rw[hD]
  rw[a3]
 have hF:X.length=(𝒢 10 V).length+s₁+w':=by
  rw[hX,𝒬,𝒬,
    𝓇,𝓇]
 refine⟨D,g7,hn,ho,hC, ?_, ?_, ?_, ?_⟩
 ·rw[h3]
  apply 𝒿 en
  apply dvd_mul_of_dvd_left
  apply aW
  omega
 ·have c0:=cH X
  have g5:((X.sum:ℕ):ZMod 81)=0:=by
    rw[ds]
    have hl:81∣3^q*(c+t):=
      dvd_mul_of_dvd_left (pow_dvd_pow 3 hq) _
    exact(R (ZMod 81) 81 _).mpr hl
  rw[hD,c0,g5,zero_mul]
 ·have hu:O a' b' q=c:=by
    show((𝒢 10 (9*2^a'*5^b')).sum/9+a5 a' b' q)
        /3^(q-2)=c
    rw[←hV]
    show(an+c2)/p3=c
    conv_lhs=>rw[hc,mul_comm p3 c]
    exact 𝕛 _ d0
  rw[hu,hD,𝓣,𝔗,ds]
  ring
 ·refine⟨?_, ?_⟩
  · show a5 a' b' q<3^(q-2)
    exact g1
  · show D.length=2*((𝒢 10 V).length+s₁+c2)+2*p3*t
    rw[hD,𝒬,𝓀,hF,ej]
    ring
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem aw {a' b' le:ℕ} {de MID:List ℕ} (hle:de.length=le)
  (he:2^a'*5^b'∣𝒜 10 de) (an:max a' b'<=le):
  2^a'*5^b'∣𝒜 10 (de++MID++de.reverse):=by
 rw[a3,a3]
 apply 𝒿
 ·apply 𝒿 he
  apply dvd_mul_of_dvd_left
  rw[hle]
  exact aW an
 ·apply dvd_mul_of_dvd_left
  apply aW
  rw[𝒬,hle]
  omega
set_option maxHeartbeats 800000 in
theorem d2 {a b v m z a' b' P:ℕ}
  (e4:2^a'*5^b'∣P) (e6:3^v*m∣P)
  (ha:a'+z=a) (hb:b'+z=b) (an:m.Coprime 30):
  2^a*5^b*3^v*m∣P*10^z:=by
 have ej:m.Coprime 2:=by
  have h:𝒦 2 m:=(𝓂.coprime_iff_not_dvd).mpr
    (by
      intro h2
      have c0:(2:ℕ)∣m.gcd 30:=𝔥 h2 (by norm_num)
      have hg:m.gcd 30=1:=an
      rw[hg]at c0
      norm_num at c0)
  exact h.symm
 have en:m.Coprime 5:=by
  have h:𝒦 5 m:=(𝔦.coprime_iff_not_dvd).mpr
    (by
      intro h5
      have c2:(5:ℕ)∣m.gcd 30:=𝔥 h5 (by norm_num)
      have hg:m.gcd 30=1:=an
      rw[hg]at c2
      norm_num at c2)
  exact h.symm
 have ds:(2^a'*5^b').Coprime (3^v*m):=by
  apply 𝔖.mpr
  constructor
  · apply 𝒽
    · exact((by decide:𝒦 2 3).pow_right v).pow_left a'
    · exact((by decide:𝒦 5 3).pow_right v).pow_left b'
  · apply 𝒽
    · exact(ej.symm.pow_left a')
    · exact(en.symm.pow_left b')
 have d0:2^a'*5^b'*(3^v*m)∣P:=
  ds.mul_dvd_of_dvd_of_dvd e4 e6
 have e3:10^z=2^z*5^z:=by
  rw[show(10:ℕ)=2*5 from by norm_num,mul_pow]
 have e5:2^a=2^a'*2^z:=by rw[←ha,pow_add]
 have eb:5^b=5^b'*5^z:=by rw[←hb,pow_add]
 rw[e5,eb,e3]
 have cb:2^a'*2^z*(5^b'*5^z)*3^v*m
    =(2^a'*5^b'*(3^v*m))*(2^z*5^z):=by ring
 rw[cb]
 exact 𝕒 d0 _
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem cE (K:ℕ):
  (∑k∈𝒥 K,(100:ℕ)^k)≡K [MOD 9]:=by
 rw[←𝒵,𝓸]
 simp only[𝔲]
 have an:((100:ℕ):ZMod 9)=1:=by decide
 rw[an]
 simp
set_option maxHeartbeats 800000 in
theorem ck {v le K g:ℕ} (hv:5<=v) (g6:1<=K)
  (de:List ℕ)
  (d0:de.reverse=de)
  (e3:81∣𝒜 10 de)
  (C:List ℕ)
  (ej:81∣𝒜 10 C)
  (g7:9∣K):
  ∃s₀:ℕ,
    (𝒜 (10:ZMod (3^v)) de
        +𝒜 (10:ZMod (3^v)) de.reverse
          *(10:ZMod (3^v))^(le+(4*K+g)))
      +(10:ZMod (3^v))^le
        *(𝒜 (10:ZMod (3^v)) C
          *(10:ZMod (3^v))^(2*K)
         +(9*∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^v))))=0:=by
 haveI:NeZero (3^(v-4)):=⟨pow_ne_zero _ (by norm_num)⟩
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 obtain⟨eb,h5⟩:=e3
 obtain⟨cb,h3⟩:=ej
 have h0:9∣(10+10^(2*K+g))
    *∑k∈𝒥 K,(100:ℕ)^k:=by
  have h1:((10+10^(2*K+g)):ℕ)≡2 [MOD 9]:=by
    have c2:(10:ℕ)≡1 [MOD 9]:=by decide
    have hp:=𝔐 (2*K+g) c2
    have:=c2.add hp
    simpa using this
  have g2:=𝔑 h1 (cE K)
  have g4:2*K≡0 [MOD 9]:=𝓚.mpr (by
    rw[mul_comm]
    exact dvd_mul_of_dvd_left g7 2)
  exact 𝓚.mp (g2.trans g4)
 obtain⟨wb,h8⟩:=h0
 set an:ℕ:=eb*(1+10^(le+(4*K+g)))
    +10^le*(cb*10^(2*K)+wb)with hrest
 have e5:IsUnit (((10^le:ℕ):ZMod (3^(v-4)))):=by
  rw[𝓁]
  exact((by decide:𝒦 10 3).pow_right (v-4)).pow_left le
 set c0:ZMod (3^(v-4)):=-↑an*((10^le:ℕ):ZMod (3^(v-4)))⁻¹ with ds
 set s₀:ℕ:=c0.val with e4
 have e6:((an+10^le*s₀:ℕ):ZMod (3^(v-4)))=0:=by
  rw[𝓱,𝒻,e4,𝓥,𝓯]
  have hmul:((10^le:ℕ):ZMod (3^(v-4)))*c0=-↑an:=by
    have hinv:((10^le:ℕ):ZMod (3^(v-4)))
        *((10^le:ℕ):ZMod (3^(v-4)))⁻¹=1:=
      𝓏 _ e5
    calc((10^le:ℕ):ZMod (3^(v-4)))*c0
        =-↑an*(((10^le:ℕ):ZMod (3^(v-4)))
          *((10^le:ℕ):ZMod (3^(v-4)))⁻¹):=by
         rw[ds];ring
      _=-↑an*1:=by rw[hinv]
      _=-↑an:=by ring
  rw[hmul,add_neg_cancel]
 have h4:3^(v-4)∣an+10^le*s₀:=
  (R (ZMod (3^(v-4))) (3^(v-4)) _).mp e6
 obtain⟨w',h7⟩:=h4
 refine⟨s₀, ?_⟩
 have en:(𝒜 (10:ZMod (3^v)) de
    +𝒜 (10:ZMod (3^v)) de.reverse
        *(10:ZMod (3^v))^(le+(4*K+g)))
  +(10:ZMod (3^v))^le
    *(𝒜 (10:ZMod (3^v)) C
        *(10:ZMod (3^v))^(2*K)
      +(9*∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1)
        +81*(s₀:ZMod (3^v))))
    =((81*(an+10^le*s₀):ℕ):ZMod (3^v)):=by
  rw[d0]
  rw[←a9,←a9]
  rw[h5,h3]
  have h6:=c1 (m:=3^v) (K:=K) (g:=g) g6
  rw[h6]
  have g1:∑k∈𝒥 K,(10:ZMod (3^v))^(2*k)
      =((∑k∈𝒥 K,(100:ℕ)^k:ℕ):ZMod (3^v)):=by
    rw[𝓸]
    apply 𝒴 rfl
    intro k _
    rw[pow_mul]
    have h2:(10:ZMod (3^v))^2=((100:ℕ):ZMod (3^v)):=by
      norm_cast
    rw[h2]
    exact(𝔲 ..).symm
  rw[g1]
  rw[show(10+(10:ZMod (3^v))^(2*K+g))
      =((10+10^(2*K+g):ℕ):ZMod (3^v)) from by
        push_cast;ring]
  rw[←𝒻,h8,hrest]
  push_cast
  ring
 rw[en]
 have g5:(81:ℕ)*(an+10^le*s₀)=3^v*w':=by
  rw[h7]
  rw[show(81:ℕ)=3^4 from by norm_num,←mul_assoc,←pow_add,
    show 4+(v-4)=v from by omega]
 rw[g5]
 exact(R (ZMod (3^v)) (3^v) _).mpr (dvd_mul_right _ _)
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem jm {v le K g:ℕ} (g5:2<=v) (g6:v<=4) (g1:1<=K)
  (de:List ℕ) (c2:de.reverse=de)
  (d0:3^v∣𝒜 10 de)
  (C:List ℕ) (e4:3^v∣𝒜 10 C)
  (g2:3^(v-2)∣K):
  ∃s₀:ℕ,
    (𝒜 (10:ZMod (3^v)) de
        +𝒜 (10:ZMod (3^v)) de.reverse
          *(10:ZMod (3^v))^(le+(4*K+g)))
      +(10:ZMod (3^v))^le
        *(𝒜 (10:ZMod (3^v)) C
          *(10:ZMod (3^v))^(2*K)
         +(9*∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^v))))=0:=by
 haveI:NeZero (3^v):=⟨pow_ne_zero _ (by norm_num)⟩
 refine⟨0, ?_⟩
 have an:𝒜 (10:ZMod (3^v)) de=0:=by
  rw[←a9]
  exact(R (ZMod (3^v)) (3^v) _).mpr d0
 have cb:𝒜 (10:ZMod (3^v)) de.reverse=0:=by
  rw[c2];exact an
 have en:𝒜 (10:ZMod (3^v)) C=0:=by
  rw[←a9]
  exact(R (ZMod (3^v)) (3^v) _).mpr e4
 have ej:(9:ZMod (3^v))
    *∑k∈𝒥 K,Z (3^v) (4*K+g) (2*k+1)=0:=by
  rcases 𝓘 v 3 with hv | hv
  · have h9:((9:ℕ):ZMod (3^v))=0:=by
      have hd:3^v∣3^2:=pow_dvd_pow 3 (by omega)
      norm_num at hd
      exact(R (ZMod (3^v)) (3^v) _).mpr hd
    rw[show(9:ZMod (3^v))=((9:ℕ):ZMod (3^v)) from by norm_cast]
    rw[h9,zero_mul]
  · have g4:=c1 (m:=3^v) (K:=K) (g:=g) g1
    rw[g4]
    have e5:∑k∈𝒥 K,(10:ZMod (3^v))^(2*k)
        =((∑k∈𝒥 K,(100:ℕ)^k:ℕ):ZMod (3^v)):=by
      rw[𝓸]
      apply 𝒴 rfl
      intro k _
      rw[pow_mul]
      have h2:(10:ZMod (3^v))^2=((100:ℕ):ZMod (3^v)):=by
        norm_cast
      rw[h2]
      exact(𝔲 ..).symm
    rw[e5]
    rw[show(10+(10:ZMod (3^v))^(2*K+g))
        =((10+10^(2*K+g):ℕ):ZMod (3^v)) from by
         push_cast;ring]
    rw[←𝒻]
    rw[show(9:ZMod (3^v))=((9:ℕ):ZMod (3^v)) from by norm_cast]
    rw[←𝒻]
    rw[R (ZMod (3^v)) (3^v) _]
    have e6:(10+10^(2*K+g))*(∑k∈𝒥 K,100^k)
        ≡2*K [MOD 9]:=by
      have h1:((10+10^(2*K+g)):ℕ)≡2 [MOD 9]:=by
        have c0:(10:ℕ)≡1 [MOD 9]:=by decide
        have hp:=𝔐 (2*K+g) c0
        simpa using c0.add hp
      exact 𝔑 h1 (cE K)
    have e3:3^(v-2)∣(10+10^(2*K+g))
        *∑k∈𝒥 K,100^k:=by
      have eb:(10+10^(2*K+g))*(∑k∈𝒥 K,100^k)
         ≡2*K [MOD 3^(v-2)]:=
        𝔒 (show 3^(v-2)∣9 from by
         have h:3^(v-2)∣3^2:=pow_dvd_pow 3 (by omega)
         norm_num at h⊢;exact h) e6
      have ds:2*K≡0 [MOD 3^(v-2)]:=
        𝓚.mpr (dvd_mul_of_dvd_right g2 2)
      exact 𝓚.mp (eb.trans ds)
    rw[show(3:ℕ)^v=9*3^(v-2) from by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]]
    exact 𝔍 9 e3
 rw[an,cb,en,ej]
 simp
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem cL {v ρ S M:ℕ} (hM:0<M)
  (cb:(4*3^v).Coprime M):
  ∃t:ℕ,t<M/\M∣4*3^v*(ρ+t)+18*S:=by
 haveI:NeZero M:=⟨hM.ne'⟩
 set u:ZMod M:=((4*3^v:ℕ):ZMod M)with hu
 have c2:IsUnit u:=by
  rw[hu,𝓁]
  exact cb
 set t:ℕ:=(-(↑(4*3^v*ρ+18*S)*u⁻¹):ZMod M).val with ht
 have d0:u*(t:ZMod M)=-(↑(4*3^v*ρ+18*S):ZMod M):=by
  show u*((-(↑(4*3^v*ρ+18*S)*u⁻¹):ZMod M).val:ZMod M)=_
  rw[𝓥,𝓯]
  calc u*(-(↑(4*3^v*ρ+18*S)*u⁻¹))
      =-(u*(↑(4*3^v*ρ+18*S)*u⁻¹)):=by rw[mul_neg]
    _=-(↑(4*3^v*ρ+18*S)*(u*u⁻¹)):=by ring
    _=-↑(4*3^v*ρ+18*S):=by
        rw[𝓏 _ c2];ring
 refine⟨t, ?_, ?_⟩
 ·show t<M
  exact 𝔳 _
 ·have hcast:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)=0:=by
    have ds:u=(4:ZMod M)*(3:ZMod M)^v:=by
      rw[hu];push_cast;ring
    have an:u*(t:ZMod M)=-(u*↑ρ+18*↑S):=by
      rw[d0]
      congr 1
      rw[hu]
      push_cast
      ring
    have c0:u*((ρ:ZMod M)+(t:ZMod M))+18*(S:ZMod M)
        =0:=by
      linear_combination an
    have heq:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)
        =u*(↑ρ+↑t)+18*↑S:=by
      rw[ds]
      push_cast
      ring
    rw[heq,c0]
  exact(R (ZMod M) M _).mp hcast
set_option maxHeartbeats 800000 in
theorem fx (b:ℕ):8*b+5<=27*5^b:=by
 induction b with
 | zero=>norm_num
 | succ k ih=>
  have an:1<=5^k:=𝓐 _ _ (by norm_num)
  calc 8*(k+1)+5=(8*k+5)+8:=by ring
    _<=27*5^k+8:=by omega
    _<=27*5*5^k:=by omega
    _=27*5^(k+1):=by ring
set_option maxHeartbeats 800000 in
theorem d9 {b v m:ℕ} (c2:m.Coprime 30)
  (hv:5<=v) (hm:(2<= m)\/(m=1/\1<=b)):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣5^b*3^v*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=5^b*3^v*m
    /\5^b*3^v*m∣P*10^z
    /\5^b*3^v*m∣(𝒢 10 P).sum:=by
 classical
 have g2:0< m:=by rcases hm with h |⟨h,_⟩<;>omega
 haveI:NeZero m:=⟨g2.ne'⟩
 have g5:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jw:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have g4:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 set K:=m*3^(v-2)with hK
 set j:=3^(v-2)with hj
 set M:=m*5^b with hM
 have jJ:0<M:=by
  rw[hM]
  exact 𝓭 g2 (pow_pos (by norm_num) _)
 have jD:(4:ℕ).Coprime m:=g4.symm.pow_left 2
 have ds:(3^v).Coprime m:=g5.symm.pow_left v
 have hU:(4:ℕ).Coprime (5^b):=(by decide:𝒦 4 5).pow_right b
 have cb:(3^v).Coprime (5^b):=
  ((by decide:𝒦 3 5).pow_right b).pow_left v
 have h7:(4*3^v).Coprime M:=by
  rw[hM]
  exact 𝓦 (jD.mul_left ds) (hU.mul_left cb)
 obtain⟨t,jx,hB⟩:=cL (v:=v) (ρ:=O 0 b v)
  (S:=K+j) (M:=M) jJ h7
 obtain⟨D,h9,iv,eb,jF,iz,jr,jt,jU,d0⟩:=
  aI (a':=0) (b':=b) (q:=v) (s₁:=b) (t:=t)
    (by omega) (V rfl) (by simp)
 set c0:=D.length with jW
 have jT:2<=v:=by omega
 have jV:(𝒢 10 (9*2^0*5^b)).length<=b+2:=by
  have hr:(9*2^0*5^b:ℕ)≠0:=by positivity
  have hb:=𝓅 10 (9*2^0*5^b)
    (by norm_num) hr
  have g1:10*(9*2^0*5^b)<10^(b+2):=by
    have h1:(5:ℕ)^b<=10^b:=𝓉 (by norm_num) b
    calc 10*(9*2^0*5^b)=90*5^b:=by ring
      _<=90*10^b:=𝒩 90 h1
      _<100*10^b:=by omega
      _=10^(b+2):=by ring
  have hpow:10^((𝒢 10 (9*2^0*5^b)).length)
      <10^(b+2):=lt_of_le_of_lt hb g1
  have k0:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have hA:Odd (5^b*3^v*m):=by
  have jE:Odd (5^b):=ġ (by decide:Odd 5)
  have jC:Odd (3^v):=ġ (by decide:Odd 3)
  have jQ:Odd m:=by
    have h2:¬(2:ℕ)∣m:=
      (𝓂.coprime_iff_not_dvd).mp g4.symm
    rw[←𝓒]
    rintro⟨c,hc⟩
    exact h2 ⟨c,by omega⟩
  exact(jE.mul jC).mul jQ
 have ho:Odd (1+4*K+2*j+2*c0):=by
  have jO:Even (4*K+2*j+2*c0):=by
    have e1:Even (4*K):=⟨2*K,by ring⟩
    have e2:Even (2*j):=⟨j,by ring⟩
    have e3:Even (2*c0):=⟨c0,by ring⟩
    exact(e1.add e2).add e3
  have:=jO.add_one
  convert this using 1
  ring
 set X:=5^b*3^v*m
    -(1+4*K+2*j+2*c0)with hX
 have h6:Even X:=by
  obtain⟨an,jM⟩:=hA
  obtain⟨as,jN⟩:=ho
  use an-as
  rw[hX,jM,jN]
  omega
 set T:=X/2 with hT
 have hbound:1+4*K+2*j+2*c0<=5^b*3^v*m:=by
  have hN:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have hd:2*c0<=8*b+4+4*(3^(v-2)*(m*5^b)):=by
    rw[d0]
    have k9:t+1<= m*5^b:=jx
    have h2:4*(3^(v-2)*t)
        <=4*(3^(v-2)*(m*5^b-1)):=
      𝒩 4 (𝒩 (3^(v-2)) (by omega))
    calc 2*(2*((𝒢 10 (9*2^0*5^b)).length+b
          +a5 0 b v)+2*3^(v-2)*t)
        =4*((𝒢 10 (9*2^0*5^b)).length+b+a5 0 b v)
         +4*(3^(v-2)*t):=by ring
      _<=4*((b+2)+b+(3^(v-2)-1))
         +4*(3^(v-2)*(m*5^b-1)):=by
        apply 𝕮 _ h2
        apply 𝒩
        omega
      _<=8*b+4+4*(3^(v-2)*(m*5^b)):=by
        rw[𝕕]
        have h1:1<=3^(v-2):=𝓐 _ _ (by norm_num)
        have jK:0< m*5^b:=by positivity
        have hE:3^(v-2)<=3^(v-2)*(m*5^b):=
         𝒰 _ jK
        omega
  have h8:5^b<=5*(m*5^b)-4*m-2:=by
    rcases hm with h2 |⟨hR,jz⟩
    · have k7:7<= m:=by
        by_contra g1
        interval_cases m<;>revert c2<;>decide
      have jZ:5*(m*5^b)≥5^b+4*m+2:=by
        have e1:5*(m*5^b)=5^b*(5*m):=by ring
        have jY:(5*m-1)<=5^b*(5*m-1):=
         𝓛 _ (by positivity)
        have e2:5^b*(5*m)=5^b*(5*m-1)+5^b:=by
         conv_lhs=>rw[show 5*m=(5*m-1)+1 from by omega]
         rw[𝕖,𝔤]
        rw[e1,e2]
        omega
      omega
    · subst hR
      have hb:1<=b:=jz
      have h1:1<=5^(b-1):=𝓐 _ _ (by norm_num)
      have hpow:5^b=5*5^(b-1):=by
        conv_lhs=>rw[show b=(b-1)+1 from by omega,pow_succ]
        ring
      have e6:5*(1*5^b)=25*5^(b-1):=by
        rw[hpow]
        ring
      rw[e6,hpow]
      omega
  have k6:=fx b
  have jR:27<=3^(v-2):=by
    rw[show(27:ℕ)=3^3 from by norm_num]
    exact 𝒸 (by norm_num) (by omega)
  have k1:8*b+5
      <=3^(v-2)*(5*(m*5^b)-4*m-2):=by
    have e2:3^(v-2)*5^b
        <=3^(v-2)*(5*(m*5^b)-4*m-2):=
      𝒩 _ h8
    have e3:27*5^b<=3^(v-2)*5^b:=
      𝒶 _ jR
    omega
  calc 1+4*K+2*j+2*c0
      <=5+8*b+3^(v-2)*(4*m+2+4*(m*5^b)):=by
        rw[hK,hj]
        have e4:3^(v-2)*(4*m+2+4*(m*5^b))
          =4*(m*3^(v-2))+2*3^(v-2)
           +4*(3^(v-2)*(m*5^b)):=by ring
        rw[e4]
        omega
    _<=3^(v-2)*(5*(m*5^b)-4*m-2)
         +3^(v-2)*(4*m+2+4*(m*5^b)):=by omega
    _=5^b*3^v*m:=by
        have k3:4*m+2<=5*(m*5^b):=by omega
        have e5:3^(v-2)*(5*(m*5^b)-4*m-2)
          +3^(v-2)*(4*m+2+4*(m*5^b))
          =3^(v-2)*(9*(m*5^b)):=by
         rw[←𝕖]
         congr 1
         omega
        rw[e5,hN]
        ring
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have ej:C.length=2*j+2*T+1:=(al j T).1
 have ih:C.sum=18*j:=(al j T).2
 have h4:3^v∣𝒜 10 C:=
  bz jT ⟨1,by rw[hj];ring⟩
 have jG:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have h0:D.reverse=D:=h9.reverse_eq
 have ht:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jr
  exact(R (ZMod 81) 81 _).mp h
 have hV:81∣𝒜 10 C:=
  dvd_trans (pow_dvd_pow 3 (by omega:4<=v)) h4
 have jH:9∣K:=by
  rw[hK]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega:2<=v-2)) m
 obtain⟨s₀,jS⟩:=ck hv jG D h0 ht C hV jH
 have jP:3<=2*j+2*T+1:=by omega
 have hz:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have hh:m*3^(v-4)<=1+9*(K/2):=by
  have hpow:3^(v-2)=9*3^(v-4):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-4)=v-2 from by omega]
  have hF:0< m*3^(v-4):=by positivity
  rw[hK,hj,hpow]
  have e:m*(9*3^(v-4))=9*(m*3^(v-4)):=by ring
  rw[e]
  omega
 obtain⟨e',en,hu⟩:=bh g5 jw D rfl C ej jP hz
  hh s₀ jS
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have g7:MID.Palindrome:=ax e' C (aO j T)
 have h5:∀x∈MID,x<10:=av e' en C
  (aN j T)
 obtain⟨jL,hn,hl,ju⟩:=ao D MID eb iv
  (jF eb) g7 h5 rfl rfl
 have g6:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,k8⟩:=h6
 have k2:2*T=X:=by rw[hT];omega
 have k5:X+(1+4*K+2*j+2*c0)=5^b*3^v*m:=by
  rw[hX]
  exact 𝒪 hbound
 have hlen:(𝒢 10 P).length=5^b*3^v*m:=by
  rw[hl,g6,ej]
  omega
 have hσ:5^b*3^v*m∣(𝒢 10 P).sum:=by
  have jy:(𝒢 10 P).sum=4*3^v*(O 0 b v+t)
      +18*(K+j):=by
    rw[ju,ay e' en C,ih,jt]
    ring
  rw[jy]
  have hS:3^v∣4*3^v*(O 0 b v+t)+18*(K+j):=by
    have h1:3^v∣4*3^v*(O 0 b v+t):=
      ⟨4*(O 0 b v+t),by ring⟩
    have h2:3^v∣18*(K+j):=by
      rw[hK,hj]
      exact⟨2*(m+1),by
        rw[show(3:ℕ)^v=9*3^(v-2) from by
         rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
          show 2+(v-2)=v from by omega]]
        ring⟩
    exact 𝒿 h1 h2
  have jI:m*5^b∣4*3^v*(O 0 b v+t)+18*(K+j):=by
    rw[←hM]
    exact hB
  have jv:(3^v).Coprime (m*5^b):=ds.mul_right cb
  have jX:=jv.mul_dvd_of_dvd_of_dvd hS jI
  rwa[show 5^b*3^v*m=3^v*(m*5^b) from by ring]
 have k4:5^b*3^v*m∣P:=by
  have jA:2^0*5^b∣P:=by
    have h3:max 0 b<=c0:=by
      rw[d0]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl iz h3
    rwa[hP]
  obtain⟨w,hw⟩:=hu
  have jB:3^v*m∣P:=⟨w,by rw[hw];ring⟩
  have:=d2 (a:=0) (b:=b) (v:=v) (m:=m) (z:=0)
    (a':=0) (b':=b) (P:=P) jA jB rfl (add_zero b) c2
  rwa[pow_zero,one_mul,pow_zero,mul_one]at this
 refine⟨P,0,jL, ?_,hn, ?_, ?_,hσ⟩
 ·intro h
  omega
 ·rw[hlen,add_zero]
 ·rwa[pow_zero,mul_one]
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem d1 {v:ℕ} (hv:2<=v):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣3^v)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=3^v
    /\3^v∣P*10^z
    /\3^v∣(𝒢 10 P).sum:=by
 have hn:0<3^v:=by positivity
 have an:𝒢 10 (10^(3^v)-1)=𝒞 (3^v) 9:=by
  have h:=eQ (B:=1) (u:=3^v) (by norm_num)
    (𝓐 _ _ (by norm_num)) (by simp)
  simpa using h
 refine⟨10^(3^v)-1,0, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·have c0:2<=10^(3^v):=by
    calc(2:ℕ)<=10:=by norm_num
      _<=10^(3^v):=Nat.le_pow (by omega)
  omega
 ·intro h
  omega
 ·rw[an]
  exact 𝓫 𝔚
 ·rw[an,𝓇,add_zero]
 ·rw[pow_zero,mul_one]
  exact bu hv (pow_dvd_pow 3 (by omega:v-2<=v))
 ·rw[an,𝓳]
  exact⟨9,by ring⟩
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bd {v ρ S M w:ℕ} (hM:0<M)
  (e3:(4*3^v).Coprime M) (cb:M.Coprime (2^w)):
  ∃t:ℕ,t<M*2^w/\2^w∣(ρ+t)
      /\M∣4*3^v*(ρ+t)+18*S:=by
 obtain⟨t0,e6,c0⟩:=cL (v:=v) (ρ:=ρ) (S:=S) (M:=M)
  hM e3
 by_cases hw:0<w
 ·haveI:NeZero (2^w):=⟨by positivity⟩
  set Mu:ZMod (2^w):=(M:ZMod (2^w))with an
  have ds:IsUnit Mu:=by
    rw[an,𝓁]
    exact cb
  set s:=(-(↑ρ+↑t0:ZMod (2^w))*Mu⁻¹).val with hs
  have e4:Mu*(s:ZMod (2^w))=-(↑ρ+↑t0):=by
    show Mu*((-(↑ρ+↑t0)*Mu⁻¹:ZMod (2^w)).val:ZMod (2^w))=_
    rw[𝓥,𝓯]
    calc Mu*(-(↑ρ+↑t0)*Mu⁻¹)
        =-((↑ρ+↑t0)*(Mu*Mu⁻¹)):=by ring
      _=-(↑ρ+↑t0):=by rw[𝓏 _ ds];ring
  set t:=t0+M*s with ht
  refine⟨t, ?_, ?_, ?_⟩
  · show t<M*2^w
    have g2:s<2^w:=𝔳 _
    have e5:M*s<=M*(2^w-1):=
      𝒩 M (by omega)
    have g1:0<M*2^w:=𝓭 hM (by positivity)
    have en:M<=M*2^w:=𝒰 M (by positivity)
    have e:(M-1)+M*(2^w-1)=M*2^w-1:=by
      rw[𝕕,𝔤]
      omega
    calc t0+M*s<=(M-1)+M*(2^w-1):=by
          apply 𝕮 _ e5
          omega
      _=M*2^w-1:=e
      _<M*2^w:=by omega
  · have eb:((ρ+t:ℕ):ZMod (2^w))=0:=by
      have e:((ρ+t:ℕ):ZMod (2^w))=↑ρ+(↑t0+Mu*↑s):=by
        rw[ht]
        push_cast
        rw[←an]
      rw[e,e4]
      ring
    exact(R (ZMod (2^w)) (2^w) _).mp eb
  · have d0:t%M=t0%M:=by
      rw[ht,į]
    have hcast:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)=0:=by
      have ej:(t:ZMod M)=(t0:ZMod M):=by
        rw[𝒵]
        exact d0
      have c2:((4*3^v*(ρ+t0)+18*S:ℕ):ZMod M)=0:=
        (R (ZMod M) M _).mpr c0
      have e:((4*3^v*(ρ+t)+18*S:ℕ):ZMod M)
         =((4*3^v*(ρ+t0)+18*S:ℕ):ZMod M):=by
        push_cast
        rw[ej]
      rw[e]
      exact c2
    exact(R (ZMod M) M _).mp hcast
 ·have h0:w=0:=Ł hw
  subst h0
  refine⟨t0, ?_, ?_,c0⟩
  · rw[pow_zero,mul_one]
    exact e6
  · rw[pow_zero]
    exact one_dvd _
set_option maxHeartbeats 800000 in
theorem aD {a b v m z a' b' P:ℕ}
  (e5:2^a'*5^b'∣P) (eb:3^v*m∣P)
  (ha:a<=a'+z) (hb:b<=b'+z) (an:m.Coprime 30):
  2^a*5^b*3^v*m∣P*10^z:=by
 have en:m.Coprime 2:=by
  have h:𝒦 2 m:=(𝓂.coprime_iff_not_dvd).mpr
    (by
      intro h2
      have c0:(2:ℕ)∣m.gcd 30:=𝔥 h2 (by norm_num)
      have hg:m.gcd 30=1:=an
      rw[hg]at c0
      norm_num at c0)
  exact h.symm
 have g1:m.Coprime 5:=by
  have h:𝒦 5 m:=(𝔦.coprime_iff_not_dvd).mpr
    (by
      intro h5
      have c2:(5:ℕ)∣m.gcd 30:=𝔥 h5 (by norm_num)
      have hg:m.gcd 30=1:=an
      rw[hg]at c2
      norm_num at c2)
  exact h.symm
 have cb:(2^a*5^b).Coprime (3^v*m):=by
  apply 𝔖.mpr
  constructor
  · apply 𝒽
    · exact((by decide:𝒦 2 3).pow_right v).pow_left a
    · exact((by decide:𝒦 5 3).pow_right v).pow_left b
  · apply 𝒽
    · exact(en.symm.pow_left a)
    · exact(g1.symm.pow_left b)
 have e4:10^z=2^z*5^z:=by
  rw[show(10:ℕ)=2*5 from by norm_num,mul_pow]
 have e6:2^a∣2^a'*2^z:=by
  rw[←pow_add]
  exact pow_dvd_pow 2 ha
 have ej:5^b∣5^b'*5^z:=by
  rw[←pow_add]
  exact pow_dvd_pow 5 hb
 have ds:2^a*5^b∣(2^a'*5^b')*10^z:=by
  rw[e4]
  have e:2^a'*5^b'*(2^z*5^z)
      =(2^a'*2^z)*(5^b'*5^z):=by ring
  rw[e]
  exact 𝕪 e6 ej
 have d0:2^a*5^b∣P*10^z:=
  dvd_trans ds (𝕒 e5 (10^z))
 have e3:3^v*m∣P*10^z:=dvd_mul_of_dvd_left eb _
 have h:=cb.mul_dvd_of_dvd_of_dvd d0 e3
 have e:2^a*5^b*(3^v*m)=2^a*5^b*3^v*m:=
  by ring
 rwa[e]at h
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem fp {a v m:ℕ} (ha:1<=a)
  (kC:1<= m) (hv:5<=v) (c2:m.Coprime 30)
  (jS:m.Coprime 11) (jA:m.Coprime 101):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*3^v*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^a*3^v*m
    /\2^a*3^v*m∣P*10^z
    /\2^a*3^v*m∣(𝒢 10 P).sum:=by
 classical
 set z:=min a 0 with hz
 have cb:z=0:=𝕴 a
 set n:=2^a*3^v*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e5:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jR:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have e4:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 have ko:2<=v:=by omega
 have kG:z<=a:=𝕫 a 0
 set p2:=2^(a-1)with kD
 have eb:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have kg:p2∣m+c:=by
  have d0:m%p2<p2:=𝓃 _ eb
  have h2:=𝓈 m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=𝓰 _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc]
  omega
 have jP:c<=p2:=𝔊 _ _
 have h0:1<=c:=by
  have d0:m%p2<p2:=𝓃 _ eb
  rw[hc]
  omega
 set K:=m*3^(v-2)with hK
 set j:=c*3^(v-2)with hj
 set M:=m with hM
 have k6:0<M:=by
  rw[hM]
  exact 𝓵 (L m)
 have k2:(4:ℕ).Coprime m:=e4.symm.pow_left 2
 have jG:(3^v).Coprime m:=e5.symm.pow_left v
 have hN:(4*3^v).Coprime M:=by
  rw[hM]
  exact k2.mul_left jG
 have kh:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp e4.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have iz:Odd M:=by
  rw[hM]
  exact kh
 have ki:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=iz
  omega
 have jv:M.Coprime (2^(a-2)):=
  ((𝓂.coprime_iff_not_dvd).mpr ki).symm.pow_right _
 obtain⟨t,jV,km,jB⟩:=bd (v:=v)
  (ρ:=O a 0 v) (S:=K+j) (M:=M) (w:=a-2)
  k6 hN jv
 have jT:a=0\/(0:ℕ)=0:=B rfl
 obtain⟨D,hV,jJ,en,k3,jK,jL,jM,h9,jz⟩:=
  aI (a':=a) (b':=0) (q:=v)
    (s₁:=a) (t:=t)
    (by omega) jT (le_of_eq (𝔞 (𝔂 a)))
 set c0:=D.length with kq
 have ej:c0
    =2*((𝒢 10 (9*2^a)).length+a+a5 a 0 v)
      +2*(3^(v-2)*t):=by
  rw[jz]
  ring
 have hh:(𝒢 10 (9*2^a)).length<=a+2:=by
  have ju:(9*2^a:ℕ)≠0:=by positivity
  have kb:=𝓅 10 (9*2^a) (by norm_num) ju
  have d0:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=𝓉 (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=𝒩 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((𝒢 10 (9*2^a)).length)<10^(a+2):=
    lt_of_le_of_lt kb d0
  have:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have kj:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3^v*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←pow_succ',𝒲,𝒪 ha]]
  ring
 have ks:z<n:=by
  have ky:a<2^a:=𝓊
  have ku:2^a<=n:=by
    rw[hn]
    calc 2^a<=2^a*3^v:=
          𝒰 _ (by positivity)
      _<=2^a*3^v*m:=
         𝒰 _ (by omega)
  omega
 have jU:Even (n-z):=by
  rw[cb,𝓻]
  exact kj
 set S:=4*K+2*j+2*c0 with hS
 have ht:Even S:=by
  refine⟨2*K+j+c0, ?_⟩
  rw[hS]
  ring
 set X:=(n-z)-S with hX
 have hA:Even X:=by
  obtain⟨an,k9⟩:=jU
  obtain⟨as,ka⟩:=ht
  refine⟨an-as, ?_⟩
  rw[hX,k9,ka]
  omega
 set T:=X/2 with hT
 have hbound:S+z<=n:=by
  set E:=2^a*3^(v-2)*m with hE
  have jC:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have kx:n=9*E:=by
    rw[hn,hE,jC]
    ring
  have g1:4*(m*3^(v-2))<=2*E:=by
    have jD:4<=2*2^a:=by
      have h:(2:ℕ)^1<=2^a:=𝒸 (by norm_num) ha
      norm_num at h⊢;omega
    calc 4*(m*3^(v-2))
        <=(2*2^a)*(m*3^(v-2)):=𝒶 _ jD
      _=2*(2^a*3^(v-2)*m):=by ring
      _=2*E:=by rw[hE]
  have g2:2*(c*3^(v-2))<=E:=by
    have kc:2*c<=2^a:=by
      calc 2*c<=2*2^(a-1):=
            𝒩 2 jP
        _=2^a:=by
          rw[←pow_succ',𝒲,𝒪 ha]
    calc 2*(c*3^(v-2))=(2*c)*3^(v-2):=by ring
      _<=2^a*3^(v-2):=𝒶 _ kc
      _<=E:=by
         rw[hE]
         calc 2^a*3^(v-2)
           <=(2^a*3^(v-2))*m:=
               𝒰 _ (by omega)
          _=2^a*3^(v-2)*m:=by ring
  have hU:4*2^(a-2)<=2*2^a:=by
    rcases 𝓘 a 2 with d0 | ke
    · have e1:a=1:=by omega
      rw[e1];norm_num
    · have e3:2^a=4*2^(a-2):=by
        conv_lhs=>rw[←𝒪 ke]
        rw[pow_add]
        ring
      rw[e3]
      exact 𝓛 _ (by norm_num)
  have g4:4*(3^(v-2)*t)+4*3^(v-2)<=2*E:=by
    have kl:t+1<=M*2^(a-2):=jV
    calc 4*(3^(v-2)*t)+4*3^(v-2)
        =4*3^(v-2)*(t+1):=by ring
      _<=4*3^(v-2)*(M*2^(a-2)):=
         𝒩 _ kl
      _=(4*2^(a-2))*(3^(v-2)*M):=by ring
      _<=(2*2^a)*(3^(v-2)*M):=
         𝒶 _ hU
      _=2*E:=by rw[hE,hM];ring
  have g5:8*a<=2*E:=by
    have jO:a<=2^a:=le_of_lt 𝓊
    have jZ:4<=3^(v-2)*m:=by
      have h:(3:ℕ)^3<=3^(v-2):=
        𝒸 (by norm_num) (by omega:3<=v-2)
      norm_num at h
      have h1:27*1<=3^(v-2)*m:=𝓢 h (by omega)
      omega
    rw[hE]
    calc 8*a<=8*2^a:=𝒩 8 jO
      _=4*(2*2^a):=by ring
      _<=(3^(v-2)*m)*(2*2^a):=
         𝒶 _ jZ
      _=2*(2^a*3^(v-2)*m):=by ring
  have g6:4*3^(v-2)<=4*E:=by
    apply 𝒩
    rw[hE]
    calc 3^(v-2)
        <=(2^a*m)*3^(v-2):=
          𝓛 _ (by positivity)
      _=2^a*3^(v-2)*m:=by ring
  have hr:a5 a 0 v+1<=3^(v-2):=h9
  have kr:2*c0
      <=8*a+4*(3^(v-2)*t)+4*3^(v-2)+12:=by
    rw[ej]
    have kB:=hh
    omega
  have kv:8<=E:=by
    rw[hE]
    have kn:27<=3^(v-2):=by
      have h:(3:ℕ)^3<=3^(v-2):=
        𝒸 (by norm_num) (by omega:3<=v-2)
      norm_num at h⊢;exact h
    have jE:2<=2^a:=by
      have h:(2:ℕ)^1<=2^a:=𝒸 (by norm_num) ha
      norm_num at h⊢;exact h
    have h1:2*27*1<=2^a*3^(v-2)*m:=
      𝓢 (𝓢 jE kn) (by omega)
    omega
  rw[cb,hS,hK,hj]
  omega
 set C:=𝒞 j 9++𝒞 T 0
    ++𝒞 T 0++𝒞 j 9 with hC
 have g7:C.length=2*j+2*T:=(aG j T).1
 have jI:C.sum=18*j:=(aG j T).2
 have hl:3^v∣𝒜 10 C:=
  cr ko ⟨c,by rw[hj];ring⟩
 have k4:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have h7:D.reverse=D:=hV.reverse_eq
 have jx:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jL
  exact(R (ZMod 81) 81 _).mp h
 have jH:81∣𝒜 10 C:=
  dvd_trans (pow_dvd_pow 3 (by omega:4<=v)) hl
 have k5:9∣K:=by
  rw[hK]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega:2<=v-2)) m
 obtain⟨s₀,kk⟩:=ck hv k4 D h7 jx C jH k5
 have kz:1<=j:=by
  rw[hj]
  exact 𝓭 h0 (by positivity)
 have kd:3<=2*j+2*T:=by
  have kA:2<=j:=by
    rw[hj]
    calc 2<=3^(v-2):=by
          have h:=𝒸 (by norm_num:1<=3)
           (by omega:1<=v-2)
          norm_num at h⊢;omega
        _<=c*3^(v-2):=𝓛 _ h0
  omega
 have jQ:Even (2*j+2*T):=⟨j+T,by ring⟩
 have ih:m*3^(v-4)<=1+9*(K/2):=by
  have hpow:3^(v-2)=9*3^(v-4):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-4)=v-2 from by omega]
  have hF:0< m*3^(v-4):=by positivity
  rw[hK,hpow]
  have e:m*(9*3^(v-4))=9*(m*3^(v-4)):=by ring
  rw[e]
  omega
 obtain⟨e',h4,jy⟩:=bA e5 jR jS jA D rfl C g7 kd jQ
  ih s₀ kk
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have h6:MID.Palindrome:=ax e' C (bt j T)
 have ho:∀x∈MID,x<10:=av e' h4 C
  (bs j T)
 obtain⟨k7,jt,jr,jN⟩:=ao D MID en jJ
  (k3 en) h6 ho rfl rfl
 have h5:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kE⟩:=hA
 have kt:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[jr,h5,g7]
  omega
 have ds:(𝒢 10 P).sum
    =4*3^v*(O a 0 v+t)+18*(K+j):=by
  rw[jN,ay e' h4 C,jI,jM]
  ring
 have k0:2^a∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · have jW:2^a∣4*(O a 0 v+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=km
        have e6:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[e6]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*3^v*(O a 0 v+t)
        =3^v*(4*(O a 0 v+t)):=by ring
    rw[e1]
    exact dvd_mul_of_dvd_right jW _
  · have jX:2^a∣2*(m+c):=by
      obtain⟨u,hu⟩:=kg
      have e6:2^a=2^(a-1)*2:=by
        rw[←pow_succ,𝒪 ha]
      rw[e6]
      exact⟨u,by rw[hu];ring⟩
    have e2:18*(K+j)=(9*3^(v-2))*(2*(m+c)):=by
      rw[hK,hj,←𝔃]
      ring
    rw[e2]
    exact dvd_mul_of_dvd_right jX _
 have jF:3^v∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · exact⟨4*(O a 0 v+t),by ring⟩
  · refine⟨2*(m+c), ?_⟩
    rw[hK,hj,←𝔃]
    rw[show(3:ℕ)^v=9*3^(v-2) from by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]]
    ring
 have iv:m∣(𝒢 10 P).sum:=by
  rw[ds,←hM]
  exact jB
 have hσ:n∣(𝒢 10 P).sum:=by
  have hB:(2^a).Coprime (3^v):=
    ((by decide:𝒦 2 3).pow_right v).pow_left a
  have jw:(2^a*3^v).Coprime m:=
    𝒽 (e4.symm.pow_left a) (e5.symm.pow_left v)
  have hR:=hB.mul_dvd_of_dvd_of_dvd k0 jF
  have kp:=jw.mul_dvd_of_dvd_of_dvd hR iv
  rw[hn]
  rwa[show 2^a*3^v*m=2^a*3^v*m from rfl]
 have k8:n∣P*10^z:=by
  have jY:2^a*5^0∣P:=by
    have h8:max a 0<=c0:=by
      rw[ej]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl jK h8
    rwa[hP]
  obtain⟨w,hw⟩:=jy
  have k1:3^v*m∣P:=⟨w,by rw[hw];ring⟩
  have:=aD (a:=a) (b:=0) (v:=v) (m:=m) (z:=0)
    (a':=a) (b':=0) (P:=P) jY k1
    (by omega) (by omega) c2
  rw[cb]
  convert this using 2<;>ring
 refine⟨P,z,k7, ?_,jt, ?_,k8,hσ⟩
 ·intro kF
  omega
 ·rw[hlen,cb]
  omega
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem c5 {v ρ m M:ℕ} (hM:0<M)
  (cb:(18*3^(v-2)).Coprime M):
  ∃c:ℕ,c<M/\M∣4*81*ρ+18*3^(v-2)*(m+c):=by
 haveI:NeZero M:=⟨hM.ne'⟩
 set u:ZMod M:=((18*3^(v-2):ℕ):ZMod M)with hu
 have c2:IsUnit u:=by
  rw[hu,𝓁]
  exact cb
 set c:ℕ:=(-(↑(4*81*ρ+18*3^(v-2)*m)*u⁻¹):ZMod M).val
  with hc
 have d0:u*(c:ZMod M)
    =-(↑(4*81*ρ+18*3^(v-2)*m):ZMod M):=by
  show u*((-(↑(4*81*ρ+18*3^(v-2)*m)*u⁻¹):ZMod M).val
      :ZMod M)=_
  rw[𝓥,𝓯]
  calc u*(-(↑(4*81*ρ+18*3^(v-2)*m)*u⁻¹))
      =-(u*(↑(4*81*ρ+18*3^(v-2)*m)*u⁻¹)):=by
        rw[mul_neg]
    _=-(↑(4*81*ρ+18*3^(v-2)*m)*(u*u⁻¹)):=by ring
    _=-↑(4*81*ρ+18*3^(v-2)*m):=by
        rw[𝓏 _ c2];ring
 refine⟨c, ?_, ?_⟩
 ·show c<M
  exact 𝔳 _
 ·have hcast:((4*81*ρ+18*3^(v-2)*(m+c):ℕ):ZMod M)
      =0:=by
    have ds:u=(18:ZMod M)*(3:ZMod M)^(v-2):=by
      rw[hu];push_cast;ring
    have an:u*(c:ZMod M)
        =-(4*81*(ρ:ZMod M)+u*↑m):=by
      rw[d0]
      congr 1
      rw[hu]
      push_cast
      ring
    have c0:u*((m:ZMod M)+(c:ZMod M))+4*81*(ρ:ZMod M)
        =0:=by
      linear_combination an
    have heq:((4*81*ρ+18*3^(v-2)*(m+c):ℕ):ZMod M)
        =u*(↑m+↑c)+4*81*↑ρ:=by
      rw[ds]
      push_cast
      ring
    rw[heq,c0]
  exact(R (ZMod M) M _).mp hcast
set_option maxHeartbeats 800000 in
theorem gE {b v m:ℕ} (c2:m.Coprime 30)
  (g5:2<=v) (g6:v<=4)
  (hB:8*b+44<=5^b*m*3^(v-2)):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣5^b*3^v*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=5^b*3^v*m
    /\5^b*3^v*m∣P*10^z
    /\5^b*3^v*m∣(𝒢 10 P).sum:=by
 classical
 have g2:0< m:=by
  rcases 𝓙 m with h | h
  · subst h
    simp at c2
  exact h
 haveI:NeZero m:=⟨g2.ne'⟩
 have g4:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jv:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have cb:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 set K:=m*3^(v-2)with hK
 set M:=m*5^b with hM
 have jI:0<M:=by
  rw[hM]
  exact 𝓭 g2 (pow_pos (by norm_num) _)
 have jW:(4:ℕ).Coprime m:=cb.symm.pow_left 2
 have e4:(3^v).Coprime m:=g4.symm.pow_left v
 have jS:(4:ℕ).Coprime (5^b):=
  (by decide:𝒦 4 5).pow_right b
 have d0:(3^v).Coprime (5^b):=
  ((by decide:𝒦 3 5).pow_right b).pow_left v
 have jy:(18*3^(v-2)).Coprime M:=by
  have e:18*3^(v-2)=2*3^v:=by
    rw[show(18:ℕ)=2*3^2 from by norm_num,mul_assoc,←pow_add,
      show 2+(v-2)=v from by omega]
  rw[hM,e]
  have e6:(2*3^v).Coprime m:=cb.symm.mul_left e4
  have hN:(2*3^v).Coprime (5^b):=
    ((by decide:𝒦 2 5).pow_right b).mul_left d0
  exact e6.mul_right hN
 obtain⟨c,jT,hcdvd⟩:=c5 (v:=v) (ρ:=O 0 b 4)
  (m:=m) (M:=M) jI jy
 set j:=(c+M)*3^(v-2)with hj
 obtain⟨D,hh,hV,e5,jE,ih,iv,iz,h5,ds⟩:=
  aI (a':=0) (b':=b) (q:=4) (s₁:=b) (t:=0)
    (by norm_num) (V rfl) (by simp)
 set c0:=D.length with jQ
 have h6:(𝒢 10 (9*2^0*5^b)).length<=b+2:=by
  have hu:(9*2^0*5^b:ℕ)≠0:=by positivity
  have hb:=𝓅 10 (9*2^0*5^b)
    (by norm_num) hu
  have jO:10*(9*2^0*5^b)<10^(b+2):=by
    have h1:(5:ℕ)^b<=10^b:=𝓉 (by norm_num) b
    calc 10*(9*2^0*5^b)=90*5^b:=by ring
      _<=90*10^b:=𝒩 90 h1
      _<100*10^b:=by omega
      _=10^(b+2):=by ring
  have hpow:10^((𝒢 10 (9*2^0*5^b)).length)
      <10^(b+2):=lt_of_le_of_lt hb jO
  have jU:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have hE:Odd (5^b*3^v*m):=by
  have jC:Odd (5^b):=ġ (by decide:Odd 5)
  have jB:Odd (3^v):=ġ (by decide:Odd 3)
  have jP:Odd m:=by
    have h2:¬(2:ℕ)∣m:=
      (𝓂.coprime_iff_not_dvd).mp cb.symm
    rw[←𝓒]
    rintro⟨c',hc'⟩
    exact h2 ⟨c',by omega⟩
  exact(jC.mul jB).mul jP
 have ht:Odd (1+4*K+2*j+2*c0):=by
  have jM:Even (4*K+2*j+2*c0):=by
    have e1:Even (4*K):=⟨2*K,by ring⟩
    have e2:Even (2*j):=⟨j,by ring⟩
    have e3:Even (2*c0):=⟨c0,by ring⟩
    exact(e1.add e2).add e3
  have:=jM.add_one
  convert this using 1
  ring
 set X:=5^b*3^v*m
    -(1+4*K+2*j+2*c0)with hX
 have h9:Even X:=by
  obtain⟨an,jK⟩:=hE
  obtain⟨as,jL⟩:=ht
  use an-as
  rw[hX,jK,jL]
  omega
 set T:=X/2 with hT
 have hbound:1+4*K+2*j+2*c0<=5^b*3^v*m:=by
  have hF:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have hd:2*c0<=8*b+40:=by
    rw[ds]
    have hr:a5 0 b 4<=8:=by
      have h:=h5
      norm_num at h⊢
      omega
    have k1:=h6
    omega
  have ej:4*K<=4*(M*3^(v-2)):=by
    rw[hK]
    have k2:m*3^(v-2)<=M*3^(v-2):=by
      apply 𝒶
      rw[hM]
      exact 𝒰 _ (pow_pos (by norm_num) _)
    omega
  have jZ:2*j<=4*(M*3^(v-2)):=by
    rw[hj]
    calc 2*((c+M)*3^(v-2))=(2*(c+M))*3^(v-2):=by
          ring
      _<=(4*M)*3^(v-2):=𝒶 _ (by omega)
      _=4*(M*3^(v-2)):=by ring
  have jX:8*b+44<=M*3^(v-2):=by
    have e:(5:ℕ)^b*m*3^(v-2)=m*5^b*3^(v-2):=by
      ring
    rw[e]at hB
    rw[hM]
    exact hB
  calc 1+4*K+2*j+2*c0
      <=1+8*(M*3^(v-2))+(8*b+40):=by omega
    _<=9*(M*3^(v-2)):=by omega
    _=5^b*3^v*m:=by rw[hM,hF];ring
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have eb:C.length=2*j+2*T+1:=(al j T).1
 have hU:C.sum=18*j:=(al j T).2
 have h7:3^v∣𝒜 10 C:=
  bz g5 ⟨c+M,by rw[hj];ring⟩
 have jF:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have h3:D.reverse=D:=hh.reverse_eq
 have hv:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact iv
  exact(R (ZMod 81) 81 _).mp h
 have g1:3^v∣𝒜 10 D:=by
  have h:3^v∣(3:ℕ)^4:=pow_dvd_pow 3 g6
  norm_num at h
  exact dvd_trans h hv
 have ju:3^v∣𝒜 10 D.reverse:=by
  rw[h3];exact g1
 have jD:3^v∣𝒜 10 C:=h7
 have jG:3^(v-2)∣K:=⟨m,by rw[hK];ring⟩
 have jN:3<=2*j+2*T+1:=by
  have k0:1<=j:=by
    rw[hj]
    have:0<(c+M)*3^(v-2):=by positivity
    omega
  omega
 have hA:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have hl:m*3^(v-4)<=1+9*(K/2):=by
  have jw:v-4=0:=by omega
  rw[jw,pow_zero,mul_one]
  have ej:m<=K:=by
    rw[hK]
    exact 𝒰 _ (pow_pos (by norm_num) _)
  have hdiv:m/2<=K/2:=𝔧 ej
  have e6:m<=2*(m/2)+1:=by
    have:=𝓈 m 2
    omega
  omega
 obtain⟨e',en,hz⟩:=dm g4 jv g5 jF D rfl C eb jN
  hA hl jG g1 ju jD
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have h0:MID.Palindrome:=ax e' C (aO j T)
 have h8:∀x∈MID,x<10:=av e' en C
  (aN j T)
 obtain⟨jJ,ho,hn,jr⟩:=ao D MID e5 hV
  (jE e5) h0 h8 rfl rfl
 have g7:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,k3⟩:=h9
 have jV:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=5^b*3^v*m:=by
  rw[hn,g7,eb]
  omega
 have hσ:5^b*3^v*m∣(𝒢 10 P).sum:=by
  have jx:(𝒢 10 P).sum
      =4*81*O 0 b 4+18*(K+j):=by
    rw[jr,ay e' en C,hU,iz]
    ring
  rw[jx]
  have hR:3^v∣4*81*O 0 b 4+18*(K+j):=by
    have h1:3^v∣4*81*O 0 b 4:=by
      have hS:3^v∣81:=by
        have h:3^v∣(3:ℕ)^4:=pow_dvd_pow 3 g6
        norm_num at h
        exact h
      obtain⟨w,hw⟩:=hS
      exact⟨4*O 0 b 4*w,by rw[hw];ring⟩
    have h2:3^v∣18*(K+j):=by
      rw[hK,hj]
      refine⟨2*(m+(c+M)), ?_⟩
      rw[show(3:ℕ)^v=9*3^(v-2) from by
        rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
         show 2+(v-2)=v from by omega]]
      ring
    exact 𝒿 h1 h2
  have jH:M∣4*81*O 0 b 4+18*(K+j):=by
    have e:4*81*O 0 b 4+18*(K+j)
        =(4*81*O 0 b 4+18*3^(v-2)*(m+c))
         +18*3^(v-2)*M:=by
      rw[hK,hj]
      ring
    rw[e]
    exact 𝒿 hcdvd ⟨18*3^(v-2),by ring⟩
  have jt:(3^v).Coprime (m*5^b):=e4.mul_right d0
  have jR:=jt.mul_dvd_of_dvd_of_dvd hR jH
  rwa[show 5^b*3^v*m=3^v*(m*5^b) from by ring]
 have jY:5^b*3^v*m∣P:=by
  have jz:2^0*5^b∣P:=by
    have h4:max 0 b<=c0:=by
      rw[ds]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl ih h4
    rwa[hP]
  obtain⟨w,hw⟩:=hz
  have jA:3^v*m∣P:=⟨w,by rw[hw];ring⟩
  have:=d2 (a:=0) (b:=b) (v:=v) (m:=m) (z:=0)
    (a':=0) (b':=b) (P:=P) jz jA rfl (add_zero b) c2
  rwa[pow_zero,one_mul,pow_zero,mul_one]at this
 refine⟨P,0,jJ, ?_,ho, ?_, ?_,hσ⟩
 ·intro h
  omega
 ·rw[hlen,add_zero]
 ·rwa[pow_zero,mul_one]
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem fZ {a b v m:ℕ} (ha:1<=a) (hb:1<=b)
  (h9:1<= m) (hv:5<=v) (cb:m.Coprime 30):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*5^b*3^v*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^a*5^b*3^v*m
    /\2^a*5^b*3^v*m∣P*10^z
    /\2^a*5^b*3^v*m∣(𝒢 10 P).sum:=by
 classical
 set z:=a+b+1+(a+b)%2 with hz
 set n:=2^a*5^b*3^v*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e6:m.Coprime 3:=cb.coprime_dvd_right (by norm_num)
 have k2:m.Coprime 10:=cb.coprime_dvd_right (by norm_num)
 have e5:m.Coprime 2:=cb.coprime_dvd_right (by norm_num)
 have kE:2<=v:=by omega
 have hh:a<z:=by rw[hz];omega
 have hl:b<z:=by rw[hz];omega
 have jM:Odd z:=by
  refine⟨(a+b)/2+(a+b)%2, ?_⟩
  rw[hz]
  omega
 have l1:0<z:=by rw[hz];omega
 have h7:a-z=0:=𝓶 (le_of_lt hh)
 have ko:b-z=0:=𝓶 (le_of_lt hl)
 set p2:=2^(a-1)with kY
 have eb:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have kt:p2∣m+c:=by
  have e4:m%p2<p2:=𝓃 _ eb
  have h2:=𝓈 m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=𝓰 _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc]
  omega
 have k1:c<=p2:=𝔊 _ _
 have kp:1<=c:=by
  have e4:m%p2<p2:=𝓃 _ eb
  rw[hc]
  omega
 set K:=m*3^(v-2)with hK
 set j:=c*3^(v-2)with hj
 set M:=m*5^b with hM
 have ki:0<M:=by
  rw[hM]
  exact 𝓭 (by omega) (pow_pos (by norm_num) _)
 have kc:(4:ℕ).Coprime m:=e5.symm.pow_left 2
 have jQ:(3^v).Coprime m:=e6.symm.pow_left v
 have jR:(4:ℕ).Coprime (5^b):=(by decide:𝒦 4 5).pow_right b
 have jr:(3^v).Coprime (5^b):=
  ((by decide:𝒦 3 5).pow_right b).pow_left v
 have iv:(4*3^v).Coprime M:=by
  rw[hM]
  exact 𝓦 (kc.mul_left jQ) (jR.mul_left jr)
 have ku:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp e5.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have jx:Odd M:=by
  rw[hM]
  exact ku.mul (ġ (by decide:Odd 5))
 have kv:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=jx
  omega
 have jD:M.Coprime (2^(a-2)):=
  ((𝓂.coprime_iff_not_dvd).mpr kv).symm.pow_right _
 obtain⟨t,k4,kD,jK⟩:=bd (v:=v)
  (ρ:=O (a-z) (b-z) v) (S:=K+j) (M:=M) (w:=a-2)
  ki iv jD
 have k3:a-z=0\/b-z=0:=V h7
 obtain⟨D,ju,jV,h0,kd,jW,jX,jY,hN,jI⟩:=
  aI (a':=a-z) (b':=b-z) (q:=v)
    (s₁:=max (a-z) (b-z)) (t:=t)
    (by omega) k3 (le_refl _)
 set c0:=D.length with kH
 have ej:c0
    =2*((𝒢 10 (9*2^(a-z)*5^(b-z))).length
        +max (a-z) (b-z)+a5 (a-z) (b-z) v)
      +2*(3^(v-2)*t):=by
  rw[jI]
  ring
 have kF:(𝒢 10 (9*2^(a-z)*5^(b-z))).length
    <=a+b:=by
  have jB:(9*2^(a-z)*5^(b-z):ℕ)≠0:=by positivity
  have kn:=𝓅 10
    (9*2^(a-z)*5^(b-z)) (by norm_num) jB
  have e4:10*(9*2^(a-z)*5^(b-z))<10^(a+b):=by
    have h1:2^(a-z)<=10^(a-z):=
      𝓉 (by norm_num) _
    have h2:5^(b-z)<=10^(b-z):=
      𝓉 (by norm_num) _
    have h3:2^(a-z)*5^(b-z)<=10^(a-z)*10^(b-z):=
      𝓢 h1 h2
    have h4:10^(a-z)*10^(b-z)=10^(a+b-2*z):=by
      rw[←pow_add]
      congr 1
      omega
    calc 10*(9*2^(a-z)*5^(b-z))
        =90*(2^(a-z)*5^(b-z)):=by ring
      _<=90*(10^(a-z)*10^(b-z)):=
         𝒩 90 h3
      _=90*10^(a+b-2*z):=by rw[h4]
      _<100*10^(a+b-2*z):=by
         have kP:0<10^(a+b-2*z):=by positivity
         omega
      _=10^(a+b-2*z+2):=by
         rw[show(100:ℕ)=10^2 from by norm_num,←pow_add]
         congr 1
         omega
      _<=10^(a+b):=
         𝒸 (by norm_num) (by omega)
  have hpow:=lt_of_le_of_lt kn e4
  have:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have kx:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*5^b*3^v*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←𝓓,𝒲,𝒪 ha]]
  ring
 have h5:z<n:=by
  have kV:a<2^a:=𝓊
  have kW:b<5^b:=by
    have ka:b<2^b:=𝓊
    have jN:2^b<=5^b:=𝓉 (by norm_num) _
    omega
  have kT:1<=2^a*5^b:=𝕟 (by positivity)
  have kJ:2^a<=2^a*5^b:=
    𝒰 _ (by positivity)
  have kK:5^b<=2^a*5^b:=
    𝓛 _ (by positivity)
  have kU:243*(2^a*5^b)<=n:=by
    rw[hn]
    have h3:243<=3^v*m:=by
      have h:(3:ℕ)^5<=3^v:=𝒸 (by norm_num) hv
      norm_num at h
      calc 243<=3^v*1:=by omega
        _<=3^v*m:=𝒩 _ h9
    calc 243*(2^a*5^b)
        <=(3^v*m)*(2^a*5^b):=𝒶 _ h3
      _=2^a*5^b*3^v*m:=by ring
  rw[hz]
  omega
 have ky:Odd (n-z):=by
  obtain⟨en,kr⟩:=kx
  obtain⟨oz,kz⟩:=jM
  refine⟨en-oz-1, ?_⟩
  rw[kz,kr]at h5⊢
  omega
 set S:=1+4*K+2*j+2*c0 with hS
 have jA:Odd S:=by
  have e1:Even (4*K):=⟨2*K,by ring⟩
  have e2:Even (2*j):=⟨j,by ring⟩
  have e3:Even (2*c0):=⟨c0,by ring⟩
  obtain⟨w,hw⟩:=(e1.add e2).add e3
  use w
  rw[hS]
  omega
 set X:=(n-z)-S with hX
 have hV:Even X:=by
  obtain⟨an,kl⟩:=ky
  obtain⟨as,km⟩:=jA
  refine⟨an-as, ?_⟩
  rw[hX,kl,km]
  omega
 set T:=X/2 with hT
 have hbound:S+z<=n:=by
  set E:=2^a*5^b*3^(v-2)*m with hE
  have jL:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have kS:n=9*E:=by
    rw[hn,hE,jL]
    ring
  have g1:10*(m*3^(v-2))<=E:=by
    rw[hE]
    have k5:10<=2^a*5^b:=by
      calc 10=2*5:=by norm_num
        _<=2^a*5^b:=
          𝓢 (𝒸 (n:=2) (by norm_num) ha)
           (𝒸 (n:=5) (by norm_num) hb)
    calc 10*(m*3^(v-2))
        <=(2^a*5^b)*(m*3^(v-2)):=
          𝒶 _ k5
      _=2^a*5^b*3^(v-2)*m:=by ring
  have g2:2*(c*3^(v-2))<=E:=by
    have kq:2*c<=2^a:=by
      calc 2*c<=2*2^(a-1):=
            𝒩 2 k1
        _=2^a:=by
          rw[←𝓓,𝒲,𝒪 ha]
    calc 2*(c*3^(v-2))=(2*c)*3^(v-2):=by ring
      _<=2^a*3^(v-2):=𝒶 _ kq
      _<=E:=by
         rw[hE]
         calc 2^a*3^(v-2)
           <=(2^a*3^(v-2))*(5^b*m):=
               𝒰 _ (by positivity)
          _=2^a*5^b*3^(v-2)*m:=by ring
  have jt:4*2^(a-2)<=2*2^a:=by
    rcases Nat.eq_or_lt_of_le ha with rfl | h2
    · norm_num
    · have e:a=(a-2)+2:=by omega
      calc 4*2^(a-2)<=8*2^(a-2):=by
            apply 𝒶
            norm_num
        _=2*2^((a-2)+2):=by
          rw[pow_add]
          ring
        _=2*2^a:=by rw[←e]
  have g4:4*(3^(v-2)*t)+4*3^(v-2)<=2*E:=by
    have kC:t+1<=M*2^(a-2):=k4
    calc 4*(3^(v-2)*t)+4*3^(v-2)
        =4*3^(v-2)*(t+1):=by ring
      _<=4*3^(v-2)*(M*2^(a-2)):=
         𝒩 _ kC
      _=(4*2^(a-2))*(3^(v-2)*M):=by ring
      _<=(2*2^a)*(3^(v-2)*M):=
         𝒶 _ jt
      _=2*E:=by rw[hE,hM];ring
  have c2:2*a<=2^a:=by
    have h:a-1<2^(a-1):=𝓊
    calc 2*a=2*((a-1)+1):=by
          rw[𝒪 ha]
        _<=2*2^(a-1):=𝒩 2 (by omega)
        _=2^a:=by
          rw[←𝓓,𝒲,𝒪 ha]
  have kA:5*b<=5^b:=by
    have h:b-1<2^(b-1):=𝓊
    have h2:2^(b-1)<=5^(b-1):=
      𝓉 (by norm_num) _
    calc 5*b=5*((b-1)+1):=by
          rw[𝒪 hb]
        _<=5*5^(b-1):=𝒩 5 (by omega)
        _=5^b:=by
          rw[←𝓓,𝒲,𝒪 hb]
  have k0:a<=a*b:=𝒰 _ hb
  have kM:b<=a*b:=𝓛 _ ha
  have ds:2*a*(5*b)<=2^a*5^b:=𝓢 c2 kA
  have g5:8*(a+b)<=2*E:=by
    have hab:a+b<=2*(a*b):=by
      have h1:a<=a*b:=𝒰 _ hb
      have h2:b<=a*b:=𝓛 _ ha
      omega
    have ke:2^a*5^b<=E:=by
      rw[hE]
      calc 2^a*5^b
         <=(2^a*5^b)*(3^(v-2)*m):=
            𝒰 _ (by positivity)
        _=2^a*5^b*3^(v-2)*m:=by ring
    calc 8*(a+b)<=8*(2*(a*b)):=𝒩 _ hab
      _=16*(a*b):=by ring
      _<=20*(a*b):=by
         have h3:1<=a*b:=𝓭 ha hb
         omega
      _=2*(2*a*(5*b)):=by ring
      _<=2*(2^a*5^b):=𝒩 _ ds
      _<=2*E:=𝒩 _ ke
  have g6:4*3^(v-2)<=4*E:=by
    apply 𝒩
    rw[hE]
    calc 3^(v-2)
        <=(2^a*5^b*m)*3^(v-2):=
          𝓛 _ (by positivity)
      _=2^a*5^b*3^(v-2)*m:=by ring
  have g7:z<=E:=by
    have l2:z<=a+b+2:=by rw[hz];omega
    have k0:1<=a*b:=𝓭 ha hb
    have kL:a+b<=a*b+1:=by
      have e:a*b=(a-1)*(b-1)+(a-1)+(b-1)+1:=by
        conv_lhs=>rw[show a=(a-1)+1
          from(𝒪 ha).symm,
          show b=(b-1)+1 from(𝒪 hb).symm]
        ring
      omega
    have h3:(27:ℕ)<=3^(v-2)*m:=by
      have k8:(3:ℕ)^3<=3^(v-2):=
        𝒸 (by norm_num) (by omega:3<=v-2)
      norm_num at k8
      calc 27<=3^(v-2)*1:=by omega
        _<=3^(v-2)*m:=𝒩 _ h9
    have jC:a*b<=2^a*5^b:=by
      have h1:a<=2^a:=le_of_lt 𝓊
      have h2:b<=5^b:=by
        have ka:b<2^b:=𝓊
        have jN:2^b<=5^b:=𝓉 (by norm_num) _
        omega
      exact 𝓢 h1 h2
    have kN:27*(a*b)<=E:=by
      have jJ:=𝓢 h3 jC
      rw[hE]
      calc 27*(a*b)
         <=(3^(v-2)*m)*(2^a*5^b):=jJ
        _=2^a*5^b*3^(v-2)*m:=by ring
    omega
  have kO:max (a-z) (b-z)<=a+b:=by
    rw[Nat.max_le]
    omega
  have hr:a5 (a-z) (b-z) v+1<=3^(v-2):=hN
  have kI:2*c0
      <=8*(a+b)+4*(3^(v-2)*t)+4*3^(v-2):=by
    rw[ej]
    omega
  have kR:2<=E:=by
    rw[hE]
    have l0:2<=3^(v-2):=by
      have h:(3:ℕ)^3<=3^(v-2):=
        𝒸 (by norm_num) (by omega:3<=v-2)
      norm_num at h
      omega
    calc 2<=3^(v-2)*1:=by omega
      _<=3^(v-2)*(2^a*5^b*m):=
         𝒩 _ (𝕟 (by positivity))
      _=2^a*5^b*3^(v-2)*m:=by ring
  rw[hS,hK,hj]
  omega
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have h6:C.length=2*j+2*T+1:=(al j T).1
 have jU:C.sum=18*j:=(al j T).2
 have hR:3^v∣𝒜 10 C:=
  bz kE ⟨c,by rw[hj];ring⟩
 have kg:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have hA:D.reverse=D:=ju.reverse_eq
 have jF:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jX
  exact(R (ZMod 81) 81 _).mp h
 have jT:81∣𝒜 10 C:=
  dvd_trans (pow_dvd_pow 3 (by omega:4<=v)) hR
 have kh:9∣K:=by
  rw[hK]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega:2<=v-2)) m
 obtain⟨s₀,kB⟩:=ck hv kg D hA jF C jT kh
 have kX:1<=j:=by
  rw[hj]
  exact 𝓭 kp (by positivity)
 have ks:3<=2*j+2*T+1:=by omega
 have jH:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have jv:m*3^(v-4)<=1+9*(K/2):=by
  have hpow:3^(v-2)=9*3^(v-4):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-4)=v-2 from by omega]
  have hF:0< m*3^(v-4):=by positivity
  rw[hK,hpow]
  have e:m*(9*3^(v-4))=9*(m*3^(v-4)):=by ring
  rw[e]
  omega
 obtain⟨e',h8,jG⟩:=bh e6 k2 D rfl C h6 ks jH
  jv s₀ kB
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have ht:MID.Palindrome:=ax e' C (aO j T)
 have hU:∀x∈MID,x<10:=av e' h8 C
  (aN j T)
 obtain⟨kj,jz,jy,jZ⟩:=ao D MID h0 jV
  (kd h0) ht hU rfl rfl
 have ho:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kZ⟩:=hV
 have kQ:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[jy,ho,h6]
  omega
 have d0:(𝒢 10 P).sum
    =4*3^v*(O (a-z) (b-z) v+t)+18*(K+j):=by
  rw[jZ,ay e' h8 C,jU,jY]
  ring
 have k9:2^a∣(𝒢 10 P).sum:=by
  rw[d0]
  apply 𝒿
  · have k6:2^a∣4*(O (a-z) (b-z) v+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=kD
        have c2:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[c2]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*3^v*(O (a-z) (b-z) v+t)
        =3^v*(4*(O (a-z) (b-z) v+t)):=by ring
    rw[e1]
    exact dvd_mul_of_dvd_right k6 _
  · have k7:2^a∣2*(m+c):=by
      obtain⟨u,hu⟩:=kt
      have c2:2^a=2^(a-1)*2:=by
        rw[←pow_succ,𝒪 ha]
      rw[c2]
      exact⟨u,by rw[hu];ring⟩
    have e2:18*(K+j)=(9*3^(v-2))*(2*(m+c)):=by
      rw[hK,hj,←𝔃]
      ring
    rw[e2]
    exact dvd_mul_of_dvd_right k7 _
 have jP:3^v∣(𝒢 10 P).sum:=by
  rw[d0]
  apply 𝒿
  · exact⟨4*(O (a-z) (b-z) v+t),by ring⟩
  · refine⟨2*(m+c), ?_⟩
    rw[hK,hj,←𝔃]
    rw[show(3:ℕ)^v=9*3^(v-2) from by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]]
    ring
 have jw:m*5^b∣(𝒢 10 P).sum:=by
  rw[d0,←hM]
  exact jK
 have hσ:n∣(𝒢 10 P).sum:=by
  have ih:(2^a).Coprime (3^v):=
    ((by decide:𝒦 2 3).pow_right v).pow_left a
  have jE:(2^a*3^v).Coprime (m*5^b):=by
    apply 𝓦
    · exact 𝒽 (e5.symm.pow_left a) (e6.symm.pow_left v)
    · exact 𝒽
        (((by decide:𝒦 2 5).pow_right b).pow_left a)
        (((by decide:𝒦 3 5).pow_right b).pow_left v)
  have iz:=ih.mul_dvd_of_dvd_of_dvd k9 jP
  have kG:=jE.mul_dvd_of_dvd_of_dvd iz jw
  rw[hn]
  rwa[show 2^a*5^b*3^v*m=2^a*3^v*(m*5^b)
    from by ring]
 have kk:n∣P*10^z:=by
  have ds:2^(a-z)*5^(b-z)∣P:=by
    have hB:max (a-z) (b-z)<=c0:=by
      rw[ej]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl jW hB
    rwa[hP]
  obtain⟨w,hw⟩:=jG
  have kb:3^v*m∣P:=⟨w,by rw[hw];ring⟩
  have:=aD (a:=a) (b:=b) (v:=v) (m:=m) (z:=z)
    (a':=a-z) (b':=b-z) (P:=P) ds kb
    (by rw[h7,𝔎];exact le_of_lt hh)
    (by rw[ko,𝔎];exact le_of_lt hl) cb
  rwa[hn]
 refine⟨P,z,kj, ?_,jz, ?_,kk,hσ⟩
 ·intro _
  rw[hn]
  have jO:2^a=2*2^(a-1):=by
    rw[←𝓓,𝒲,𝒪 ha]
  have jS:5^b=5*5^(b-1):=by
    rw[←𝓓,𝒲,𝒪 hb]
  exact⟨2^(a-1)*5^(b-1)*3^v*m,by rw[jO,jS];ring⟩
 ·rw[hlen]
  exact 𝒪 (le_of_lt h5)
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem cW {v ρ' m M a:ℕ} (hM:0<M) (ha:1<=a)
  (e5:(18*3^(v-2)).Coprime M) (d0:M.Coprime (2^(a-1))):
  ∃c:ℕ,1<=c/\c<=2^(a-1)*M/\2^(a-1)∣m+c
    /\M∣4*81*ρ'+18*3^(v-2)*(m+c):=by
 haveI:NeZero M:=⟨hM.ne'⟩
 set p2:=2^(a-1)with g7
 have an:0<p2:=pow_pos (by norm_num) _
 set c0:=p2-m%p2 with c2
 have eb:p2∣m+c0:=by
  have g1:m%p2<p2:=𝓃 _ an
  have h2:=𝓈 m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=𝓰 _ _
  refine⟨m/p2+1, ?_⟩
  rw[c2]
  omega
 have g5:c0<=p2:=𝔊 _ _
 have g4:1<=c0:=by
  have g1:m%p2<p2:=𝓃 _ an
  rw[c2]
  omega
 set u:ZMod M:=((18*3^(v-2):ℕ):ZMod M)with hu
 have e4:IsUnit u:=by
  rw[hu,𝓁]
  exact e5
 have ej:IsUnit (p2:ZMod M):=by
  rw[𝓁]
  exact d0.symm
 have cb:IsUnit (↑p2*u:ZMod M):=ej.mul e4
 set s:ℕ:=(-(↑(4*81*ρ'+18*3^(v-2)*(m+c0))
    *(↑p2*u)⁻¹):ZMod M).val with hs
 have e6:(↑p2*u)*(s:ZMod M)
    =-(↑(4*81*ρ'+18*3^(v-2)*(m+c0)):ZMod M):=by
  show(↑p2*u)*((-(↑(4*81*ρ'+18*3^(v-2)*(m+c0))
      *(↑p2*u)⁻¹):ZMod M).val:ZMod M)=_
  rw[𝓥,𝓯]
  calc(↑p2*u)*(-(↑(4*81*ρ'+18*3^(v-2)*(m+c0))
        *(↑p2*u)⁻¹))
      =-((↑p2*u)*(↑(4*81*ρ'+18*3^(v-2)*(m+c0))
         *(↑p2*u)⁻¹)):=by rw[mul_neg]
    _=-(↑(4*81*ρ'+18*3^(v-2)*(m+c0))
         *((↑p2*u)*(↑p2*u)⁻¹)):=by ring
    _=-↑(4*81*ρ'+18*3^(v-2)*(m+c0)):=by
        rw[𝓏 _ cb];ring
 refine⟨c0+p2*s,by omega, ?_, ?_, ?_⟩
 ·have g6:s<M:=𝔳 _
  have en:s<=M-1:=by omega
  have hle:p2*s<=p2*(M-1):=𝒩 p2 en
  calc c0+p2*s<=p2+p2*(M-1):=by omega
    _=p2*M:=by
        have h:p2*(M-1)+p2=p2*M:=by
         rw[←𝓰,𝒲,𝒪 hM]
        omega
 ·have e:m+(c0+p2*s)=(m+c0)+p2*s:=by ring
  rw[e]
  exact 𝒿 eb (dvd_mul_right p2 s)
 ·have hcast:((4*81*ρ'+18*3^(v-2)*(m+(c0+p2*s)):ℕ)
      :ZMod M)=0:=by
    have g2:u=(18:ZMod M)*(3:ZMod M)^(v-2):=by
      rw[hu];push_cast;ring
    have e3:u*((m:ZMod M)+↑c0)+(↑p2*u)*↑s
        +4*81*(ρ':ZMod M)=0:=by
      have ds:(↑p2*u)*(s:ZMod M)
         =-(4*81*(ρ':ZMod M)+u*(↑m+↑c0)):=by
        rw[e6]
        congr 1
        rw[hu]
        push_cast
        ring
      linear_combination ds
    have heq:((4*81*ρ'+18*3^(v-2)*(m+(c0+p2*s)):ℕ)
        :ZMod M)
        =u*(↑m+↑c0)+(↑p2*u)*↑s+4*81*↑ρ':=by
      rw[g2]
      push_cast
      ring
    rw[heq,e3]
  exact(R (ZMod M) M _).mp hcast
set_option maxHeartbeats 800000 in
theorem fu {a b v m:ℕ} (ha:1<=a) (hb:1<=b)
  (kK:1<= m) (hh:2<=v) (hl:v<=4) (c2:m.Coprime 30)
  (k8:36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*5^b*3^v*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^a*5^b*3^v*m
    /\2^a*5^b*3^v*m∣P*10^z
    /\2^a*5^b*3^v*m∣(𝒢 10 P).sum:=by
 classical
 set z:=a+b+1+(a+b)%2 with hz
 set n:=2^a*5^b*3^v*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e5:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jV:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have d0:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 have ho:a<z:=by rw[hz];omega
 have hv:b<z:=by rw[hz];omega
 have jH:Odd z:=by
  refine⟨(a+b)/2+(a+b)%2, ?_⟩
  rw[hz]
  omega
 have kN:0<z:=by rw[hz];omega
 have cb:a-z=0:=𝓶 (le_of_lt ho)
 have e4:b-z=0:=𝓶 (le_of_lt hv)
 set K:=m*3^(v-2)with hK
 set M:=m*5^b with hM
 set E:=2^a*5^b*3^(v-2)*m with hE
 have h7:n=9*E:=by
  have jG:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  rw[hn,hE,jG]
  ring
 have ke:0<M:=by
  rw[hM]
  exact 𝓭 (by omega) (pow_pos (by norm_num) _)
 have kF:(4:ℕ).Coprime m:=d0.symm.pow_left 2
 have jL:(3^v).Coprime m:=e5.symm.pow_left v
 have kB:(4:ℕ).Coprime (5^b):=
  (by decide:𝒦 4 5).pow_right b
 have jr:(3^v).Coprime (5^b):=
  ((by decide:𝒦 3 5).pow_right b).pow_left v
 have kq:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp d0.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have jw:Odd M:=by
  rw[hM]
  exact kq.mul (ġ (by decide:Odd 5))
 have kr:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=jw
  omega
 set t:=2^(a-2)-O 0 0 4%2^(a-2)with ht
 have kv:2^(a-2)∣O 0 0 4+t:=by
  have kJ:O 0 0 4%2^(a-2)<2^(a-2):=
    𝓃 _ (by positivity)
  have kH:=𝓈 (O 0 0 4) (2^(a-2))
  have kL:2^(a-2)*(O 0 0 4/2^(a-2)+1)
      =2^(a-2)*(O 0 0 4/2^(a-2))+2^(a-2):=
    𝓰 _ _
  refine⟨O 0 0 4/2^(a-2)+1, ?_⟩
  rw[ht]
  omega
 have jX:t<=2^(a-2):=𝔊 _ _
 have k0:(18*3^(v-2)).Coprime M:=by
  have e:18*3^(v-2)=2*3^v:=by
    rw[show(18:ℕ)=2*3^2 from by norm_num,mul_assoc,←pow_add,
      show 2+(v-2)=v from by omega]
  rw[hM,e]
  have h5:(2*3^v).Coprime m:=d0.symm.mul_left jL
  have jI:(2*3^v).Coprime (5^b):=
    ((by decide:𝒦 2 5).pow_right b).mul_left jr
  exact h5.mul_right jI
 have jA:M.Coprime (2^(a-1)):=
  ((𝓂.coprime_iff_not_dvd).mpr kr).symm.pow_right _
 obtain⟨c,kk,jT,kp,hcdvd⟩:=cW (v:=v)
  (ρ':=O 0 0 4+t) (m:=m) (M:=M) (a:=a) ke ha k0 jA
 set j:=c*3^(v-2)with hj
 have jW:a-z=0\/b-z=0:=V cb
 obtain⟨D,jt,jP,g6,ka,g5,jQ,h3,eb,ej⟩:=
  aI (a':=a-z) (b':=b-z) (q:=4)
    (s₁:=max (a-z) (b-z)) (t:=t)
    (by norm_num) jW (le_refl _)
 rw[cb,e4]at h3 eb ej g5
 set c0:=D.length with ky
 have km:𝒢 10 9=[9]:=by decide
 have jF:c0=2*(1+a5 0 0 4)+18*t:=by
  rw[ej]
  have hd:(9:ℕ)*2^0*5^0=9:=by norm_num
  rw[hd,km]
  norm_num
 have ks:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*5^b*3^v*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←𝓓,𝒲,𝒪 ha]]
  ring
 set S:=1+4*K+2*j+2*c0 with hS
 have jz:Odd S:=by
  have e1:Even (4*K):=⟨2*K,by ring⟩
  have e2:Even (2*j):=⟨j,by ring⟩
  have e3:Even (2*c0):=⟨c0,by ring⟩
  obtain⟨w,hw⟩:=(e1.add e2).add e3
  use w
  rw[hS]
  omega
 have g7:z<=E:=by
  have kO:z<=a+b+2:=by rw[hz];omega
  have k1:a+1<=2^a:=𝓊
  have k7:b+4<=5^b:=by
    have h:∀k:ℕ,k+5<=5^(k+1):=by
      intro k
      induction k with
      | zero=>norm_num
      | succ k ih=>
         calc k+1+5<=5*(k+5):=by omega
          _<=5*5^(k+1):=𝒩 5 ih
          _=5^(k+1+1):=by ring
    have h2:=h (b-1)
    rw[𝒪 hb]at h2
    omega
  have jS:a+b+2<=(a+1)*(b+4):=by
    have e:(a+1)*(b+4)=a*b+4*a+b+4:=by ring
    rw[e]
    have h0:0<=a*b:=𝔂 _
    omega
  have kz:a+b+2<=2^a*5^b:=
    le_trans jS (𝓢 k1 k7)
  have kD:2^a*5^b<=E:=by
    rw[hE]
    have h1:0<3^(v-2)*m:=by positivity
    calc 2^a*5^b=2^a*5^b*1:=by ring
      _<=2^a*5^b*(3^(v-2)*m):=
         𝒩 _ (by omega)
      _=2^a*5^b*3^(v-2)*m:=by ring
  omega
 have h4:z<n:=by
  rw[h7]
  have kG:0<E:=by rw[hE];positivity
  omega
 have kt:Odd (n-z):=by
  obtain⟨en,kn⟩:=ks
  obtain⟨oz,ku⟩:=jH
  refine⟨en-oz-1, ?_⟩
  rw[ku,kn]at h4⊢
  omega
 set X:=(n-z)-S with hX
 have hV:Even X:=by
  obtain⟨an,ki⟩:=kt
  obtain⟨as,kj⟩:=jz
  refine⟨an-as, ?_⟩
  rw[hX,ki,kj]
  omega
 set T:=X/2 with hT
 have hbound:S+z<=n:=by
  have g1:10*(m*3^(v-2))<=E:=by
    rw[hE]
    have jZ:10<=2^a*5^b:=by
      calc 10=2*5:=by norm_num
        _<=2^a*5^b:=
          𝓢 (𝒸 (n:=2) (by norm_num) ha)
           (𝒸 (n:=5) (by norm_num) hb)
    calc 10*(m*3^(v-2))
        <=(2^a*5^b)*(m*3^(v-2)):=
          𝒶 _ jZ
      _=2^a*5^b*3^(v-2)*m:=by ring
  have g2:2*j<=E:=by
    rw[hj]
    have kl:2*c<=2^a*M:=by
      calc 2*c<=2*(2^(a-1)*M):=𝒩 2 jT
        _=(2*2^(a-1))*M:=by ring
        _=2^a*M:=by
          rw[←𝓓,𝒲,
           𝒪 ha]
    calc 2*(c*3^(v-2))=(2*c)*3^(v-2):=by ring
      _<=(2^a*M)*3^(v-2):=𝒶 _ kl
      _=E:=by rw[hE,hM];ring
  have g4:36*t<=2*E:=
    le_trans (𝒩 36 jX) k8
  have kA:2*c0<=2*E+36:=by
    rw[jF]
    have hr:a5 0 0 4<=8:=by
      have h:=eb
      norm_num at h
      omega
    calc 2*(2*(1+a5 0 0 4)+18*t)
        =4*(1+a5 0 0 4)+36*t:=by ring
      _<=36+36*t:=by omega
      _<=36+2*E:=by omega
      _=2*E+36:=by ring
  have kC:11<=E:=by
    have h1:1<=2^(a-2):=𝓐 _ _ (by norm_num)
    omega
  rw[hS,hK,h7]
  omega
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have h6:C.length=2*j+2*T+1:=(al j T).1
 have jO:C.sum=18*j:=(al j T).2
 have hR:3^v∣𝒜 10 C:=
  bz hh ⟨c,by rw[hj];ring⟩
 have kb:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have hF:D.reverse=D:=jt.reverse_eq
 have jC:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jQ
  exact(R (ZMod 81) 81 _).mp h
 have h9:3^v∣𝒜 10 D:=by
  have h:3^v∣(3:ℕ)^4:=pow_dvd_pow 3 hl
  norm_num at h
  exact dvd_trans h jC
 have jU:3^v∣𝒜 10 D.reverse:=by
  rw[hF];exact h9
 have k9:3^v∣𝒜 10 C:=hR
 have kc:3^(v-2)∣K:=⟨m,by rw[hK];ring⟩
 have kI:1<=j:=𝓭 kk (by positivity)
 have ko:3<=2*j+2*T+1:=by omega
 have jE:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have ju:m*3^(v-4)<=1+9*(K/2):=by
  have jY:v-4=0:=by omega
  rw[jY,pow_zero,mul_one]
  have kd:m<=K:=by
    rw[hK]
    exact 𝒰 _ (by positivity)
  have hdiv:m/2<=K/2:=𝔧 kd
  have h5:m<=2*(m/2)+1:=by
    have:=𝓈 m 2
    omega
  omega
 obtain⟨e',h8,jD⟩:=dm e5 jV hh kb D rfl C h6 ko
  jE ju kc h9 jU k9
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have hB:MID.Palindrome:=ax e' C (aO j T)
 have hU:∀x∈MID,x<10:=av e' h8 C
  (aN j T)
 obtain⟨kg,jy,jx,jR⟩:=ao D MID g6 jP
  (ka g6) hB hU rfl rfl
 have hA:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kM⟩:=hV
 have kE:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[jx,hA,h6]
  omega
 have ds:(𝒢 10 P).sum
    =4*81*(O 0 0 4+t)+18*(K+j):=by
  rw[jR,ay e' h8 C,jO,h3]
  ring
 have k5:2^a∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · have k2:2^a∣4*(O 0 0 4+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=kv
        have e6:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[e6]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left
         (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*81*(O 0 0 4+t)
        =81*(4*(O 0 0 4+t)):=by ring
    rw[e1]
    obtain⟨w,hw⟩:=k2
    exact⟨81*w,by rw[hw];ring⟩
  · have k3:2^a∣2*(m+c):=by
      obtain⟨u,hu⟩:=kp
      have e6:2^a=2^(a-1)*2:=by
        rw[←𝕳,𝒲,𝒪 ha]
      rw[e6]
      exact⟨u,by rw[hu];ring⟩
    have e2:18*(K+j)=(9*3^(v-2))*(2*(m+c)):=by
      rw[hK,hj,←𝔃]
      ring
    rw[e2]
    exact dvd_mul_of_dvd_right k3 _
 have jK:3^v∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · have jN:3^v∣81:=by
      have h:3^v∣(3:ℕ)^4:=pow_dvd_pow 3 hl
      norm_num at h
      exact h
    obtain⟨w,hw⟩:=jN
    exact⟨4*(O 0 0 4+t)*w,by rw[hw];ring⟩
  · refine⟨2*(m+c), ?_⟩
    rw[hK,hj,←𝔃]
    rw[show(3:ℕ)^v=9*3^(v-2) from by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]]
    ring
 have jv:m*5^b∣(𝒢 10 P).sum:=by
  have e:18*(K+j)=18*3^(v-2)*(m+c):=by
    rw[hK,hj,←𝔃]
    ring
  rw[ds,e,←hM]
  exact hcdvd
 have hσ:n∣(𝒢 10 P).sum:=by
  have iv:(2^a).Coprime (3^v):=
    ((by decide:𝒦 2 3).pow_right v).pow_left a
  have jB:(2^a*3^v).Coprime (m*5^b):=by
    apply 𝓦
    · exact 𝒽 (d0.symm.pow_left a) (e5.symm.pow_left v)
    · exact 𝒽
        (((by decide:𝒦 2 5).pow_right b).pow_left a)
        (((by decide:𝒦 3 5).pow_right b).pow_left v)
  have iz:=iv.mul_dvd_of_dvd_of_dvd k5 jK
  have kx:=jB.mul_dvd_of_dvd_of_dvd iz jv
  rw[hn]
  rwa[show 2^a*5^b*3^v*m=2^a*3^v*(m*5^b)
    from by ring]
 have kh:n∣P*10^z:=by
  have k4:2^(a-z)*5^(b-z)∣P:=by
    have hN:max 0 0<=c0:=by simp
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl g5 hN
    rwa[hP,cb,e4]
  obtain⟨w,hw⟩:=jD
  have k6:3^v*m∣P:=⟨w,by rw[hw];ring⟩
  have:=aD (a:=a) (b:=b) (v:=v) (m:=m) (z:=z)
    (a':=a-z) (b':=b-z) (P:=P) k4 k6
    (by rw[cb,𝔎];exact le_of_lt ho)
    (by rw[e4,𝔎];exact le_of_lt hv) c2
  rwa[hn]
 refine⟨P,z,kg, ?_,jy, ?_,kh,hσ⟩
 ·intro _
  rw[hn]
  have jJ:2^a=2*2^(a-1):=by
    rw[←𝓓,𝒲,𝒪 ha]
  have jM:5^b=5*5^(b-1):=by
    rw[←𝓓,𝒲,𝒪 hb]
  exact⟨2^(a-1)*5^(b-1)*3^v*m,by rw[jJ,jM];ring⟩
 ·rw[hlen]
  exact 𝒪 (le_of_lt h4)
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem bY {a' b' q s₁ t:ℕ} (hS:2<=q) (hF:q<=4)
  (hu:a'=0\/b'=0) (hK:max a' b'<= s₁):
  ∃D:List ℕ,D.Palindrome/\(∀x∈D,x<10)/\D≠[]
    /\(∀h:D≠[],D.head h≠0)
    /\2^a'*5^b'∣𝒜 10 D
    /\(3^q∣𝒜 10 D)
    /\(D.sum=2*3^q*(O a' b' q+t))
    /\(a5 a' b' q<3^(q-2)
        /\D.length=2*((𝒢 10 (9*2^a'*5^b')).length
          +s₁+a5 a' b' q)+2*3^(q-2)*t):=by
 classical
 set V:=9*2^a'*5^b' with hV
 have hB:9∣V:=⟨2^a'*5^b',by rw[hV];ring⟩
 have e5:0<V:=by
  rw[hV]
  positivity
 have g5:9∣(𝒢 10 V).sum:=by
  have c2:=𝕄 V
  have:(𝒢 10 V).sum%9=0:=by
    have h':=c2
    rw[𝒹]at h'
    rw[h'.symm]
    exact 𝓲 hB
  exact 𝓪 this
 set an:=(𝒢 10 V).sum/9 with hM
 have h4:9*an=(𝒢 10 V).sum:=
  𝔬 g5
 set p3:=3^(q-2)with hE
 have d0:0<p3:=pow_pos (by norm_num) _
 set c0:=(p3-an%p3)%p3 with e6
 have g1:c0<p3:=𝓃 _ d0
 set w':=c0+p3*t with ej
 set X:=𝒢 10 V++𝒞 s₁ 0
    ++𝒞 w' 9 with hX
 have eb:∀x∈X,x<10:=by
  intro x hx
  rw[hX]at hx
  rcases 𝒳.mp hx with hx | hx
  · rcases 𝒳.mp hx with hx | hx
    · exact 𝕙 (b:=8) hx
    · have:=𝓴.mp hx
      omega
  · have:=𝓴.mp hx
    omega
 have ho:X≠[]:=by
  rw[hX]
  intro h
  have h1:=(𝓩.mp
    (𝓩.mp h).1).1
  exact(𝔷.mpr e5.ne') h1
 have h7:X.sum=9*(an+w'):=by
  rw[hX,𝓣,𝓣,𝓳,
    𝓳,←h4]
  ring
 have h6:(an+c0)%p3=0:=by
  have hR:an%p3<p3:=𝓃 _ d0
  by_cases hz:an%p3=0
  · have hv:c0=0:=by
      rw[e6,hz,𝓻,𝕏]
    rw[hv,𝕵]
    exact hz
  · apply 𝓲
    refine⟨an/p3+1, ?_⟩
    have hN:p3*(an/p3)+an%p3=an:=𝓈 _ _
    have h1:p3-an%p3<p3:=by omega
    have h2:c0=p3-an%p3:=by
      rw[e6]
      exact 𝔴 h1
    rw[h2,𝓰]
    omega
 obtain⟨c,hc⟩:=𝓪 h6
 have ds:X.sum=3^q*(c+t):=by
  rw[h7]
  rw[show an+w'=p3*c+p3*t from by
    rw[ej,←hc];ring]
  rw[show(3:ℕ)^q=9*3^(q-2) from by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(q-2)=q from by omega]]
  rw[←hE]
  ring
 set D:=X++X.reverse with hD
 have g6:D.Palindrome:=hD.symm▸𝔛 X
 have h8:∀x∈D,x<10:=by
  intro x hx
  rcases 𝒳.mp (hD▸hx)with hx | hx
  · exact eb x hx
  · exact eb x (𝔘.mp hx)
 have hl:D≠[]:=by
  rw[hD]
  intro h
  have:=𝓩.mp h
  exact ho this.1
 have hn:V%10≠0:=by
  intro h0
  have cb:10∣V:=𝓪 h0
  rcases hu with rfl | rfl
  · rw[hV,pow_zero,mul_one]at cb
    have h2:2∣9*5^b':=dvd_trans (by norm_num:2∣10) cb
    have c2:(9*5^b')≡1 [MOD 2]:=by
      have h5:(5:ℕ)≡1 [MOD 2]:=by decide
      have:=𝔑 (by decide:(9:ℕ)≡1 [MOD 2])
        (𝔐 b' h5)
      simpa using this
    rw[𝒹]at c2
    rw[𝓲 h2]at c2
    norm_num at c2
  · rw[hV,pow_zero,mul_one]at cb
    have h5:5∣9*2^a':=dvd_trans (by norm_num:5∣10) cb
    have ht:(5:ℕ).Coprime (2^a'):=
      (𝕧.mp (by decide:𝒦 2 5)).pow_right _
    have h9:5∣9:=ht.dvd_of_dvd_mul_right h5
    norm_num at h9
 have g2:(𝒢 10 V).head? =some (V%10):=by
  rw[𝕬 (by norm_num) e5]
  rfl
 have g4:X.head? =some (V%10):=by
  rw[hX,𝓿,𝓿,g2]
  simp
 have hA:∀h:D≠[],D.head h≠0:=by
  intro h
  have e3:D.head? =some (V%10):=by
    rw[hD,𝓿,g4]
    simp
  have e4:D.head? =some (D.head h):=𝔙 h
  rw[e3]at e4
  have hh:D.head h=V%10:=Option.some.inj e4.symm
  rw[hh]
  exact hn
 have h3:𝒜 10 X
    =V+10^((𝒢 10 V).length+s₁)*(10^w'-1):=by
  rw[hX,a3,a3,bS,
    aZ,𝔩]
  rw[𝒬,𝓇]
  ring
 have en:2^a'*5^b'∣𝒜 10 X:=by
  rw[h3]
  apply 𝒿
  · rw[hV]
    exact⟨9,by ring⟩
  · apply dvd_mul_of_dvd_left
    apply aW
    omega
 have g7:𝒜 10 D
    =𝒜 10 X+10^X.length
        *𝒜 10 X.reverse:=by
  rw[hD]
  rw[a3]
 have hC:X.length=(𝒢 10 V).length+s₁+w':=by
  rw[hX,𝒬,𝒬,
    𝓇,𝓇]
 refine⟨D,g6,h8,hl,hA, ?_, ?_, ?_, ?_⟩
 ·rw[g7]
  apply 𝒿 en
  apply dvd_mul_of_dvd_left
  apply aW
  omega
 ·rw[hD]
  apply dy X hF
  rw[ds]
  exact⟨2*(c+t),by ring⟩
 ·have hr:O a' b' q=c:=by
    show((𝒢 10 (9*2^a'*5^b')).sum/9+a5 a' b' q)
        /3^(q-2)=c
    rw[←hV]
    show(an+c0)/p3=c
    conv_lhs=>rw[hc,mul_comm p3 c]
    exact 𝕛 _ d0
  rw[hr,hD,𝓣,𝔗,ds]
  ring
 ·refine⟨?_, ?_⟩
  · show a5 a' b' q<3^(q-2)
    exact g1
  · show D.length=2*((𝒢 10 V).length+s₁+c0)+2*p3*t
    rw[hD,𝒬,𝓀,hC,ej]
    ring
set_option maxHeartbeats 800000 in
theorem fW {a v m:ℕ} (ha:1<=a)
  (kv:1<= m) (eb:2<=v) (h4:v<=4) (c2:m.Coprime 30)
  (jM:m.Coprime 11) (jx:m.Coprime 101)
  (hB:4*a+6<=2^a*3^(v-2)*m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*3^v*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^a*3^v*m
    /\2^a*3^v*m∣P*10^z
    /\2^a*3^v*m∣(𝒢 10 P).sum:=by
 classical
 set z:=min a 0 with hz
 have cb:z=0:=𝕴 a
 set n:=2^a*3^v*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e5:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jL:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have e4:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 have kB:z<=a:=𝕫 a 0
 set p2:=2^(a-1)with ky
 have ej:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have ka:p2∣m+c:=by
  have d0:m%p2<p2:=𝓃 _ ej
  have h2:=𝓈 m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=𝓰 _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc]
  omega
 have jJ:c<=p2:=𝔊 _ _
 have k6:1<=c:=by
  have d0:m%p2<p2:=𝓃 _ ej
  rw[hc]
  omega
 set K:=m*3^(v-2)with hK
 set j:=c*3^(v-2)with hj
 set M:=m with hM
 have k0:0<M:=by
  rw[hM]
  exact 𝓵 (L m)
 have jW:(4:ℕ).Coprime m:=e4.symm.pow_left 2
 have jC:(3^v).Coprime m:=e5.symm.pow_left v
 have hA:(4*3^v).Coprime M:=by
  rw[hM]
  exact jW.mul_left jC
 have kb:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp e4.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have ih:Odd M:=by
  rw[hM]
  exact kb
 have kc:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=ih
  omega
 have jt:M.Coprime (2^(a-2)):=
  ((𝓂.coprime_iff_not_dvd).mpr kc).symm.pow_right _
 obtain⟨t,jP,kh,jy⟩:=bd (v:=v)
  (ρ:=O a 0 v) (S:=K+j) (M:=M) (w:=a-2)
  k0 hA jt
 have jN:a=0\/(0:ℕ)=0:=B rfl
 obtain⟨D,hR,jE,g6,jX,jF,jG,jH,ki,jw⟩:=
  bY (a':=a) (b':=0) (q:=v)
    (s₁:=a) (t:=t)
    eb h4 jN (le_of_eq (𝔞 (𝔂 a)))
 set c0:=D.length with kk
 have en:c0
    =2*((𝒢 10 (9*2^a)).length+a+a5 a 0 v)
      +2*(3^(v-2)*t):=by
  rw[jw]
  ring
 have h9:(𝒢 10 (9*2^a)).length<=a+2:=by
  have jr:(9*2^a:ℕ)≠0:=by positivity
  have k5:=𝓅 10 (9*2^a) (by norm_num) jr
  have d0:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=𝓉 (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=𝒩 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((𝒢 10 (9*2^a)).length)<10^(a+2):=
    lt_of_le_of_lt k5 d0
  have:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have kd:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3^v*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←pow_succ',𝒲,𝒪 ha]]
  ring
 have km:z<n:=by
  have ks:a<2^a:=𝓊
  have ko:2^a<=n:=by
    rw[hn]
    calc 2^a<=2^a*3^v:=
          𝒰 _ (by positivity)
      _<=2^a*3^v*m:=
         𝒰 _ (by omega)
  omega
 have jO:Even (n-z):=by
  rw[cb,𝓻]
  exact kd
 set S:=4*K+2*j+2*c0 with hS
 have ho:Even S:=by
  refine⟨2*K+j+c0, ?_⟩
  rw[hS]
  ring
 set X:=(n-z)-S with hX
 have ht:Even X:=by
  obtain⟨an,k3⟩:=jO
  obtain⟨as,k4⟩:=ho
  refine⟨an-as, ?_⟩
  rw[hX,k3,k4]
  omega
 set T:=X/2 with hT
 have hbound:S+4<=n:=by
  set E:=2^a*3^(v-2)*m with hE
  have jz:3^v=9*3^(v-2):=by
    rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
      show 2+(v-2)=v from by omega]
  have kp:n=9*E:=by
    rw[hn,hE,jz]
    ring
  have g1:4*(m*3^(v-2))<=2*E:=by
    have jA:4<=2*2^a:=by
      have h:(2:ℕ)^1<=2^a:=𝒸 (by norm_num) ha
      norm_num at h⊢;omega
    calc 4*(m*3^(v-2))
        <=(2*2^a)*(m*3^(v-2)):=𝒶 _ jA
      _=2*(2^a*3^(v-2)*m):=by ring
      _=2*E:=by rw[hE]
  have g2:2*(c*3^(v-2))<=E:=by
    have k7:2*c<=2^a:=by
      calc 2*c<=2*2^(a-1):=
            𝒩 2 jJ
        _=2^a:=by
          rw[←pow_succ',𝒲,𝒪 ha]
    calc 2*(c*3^(v-2))=(2*c)*3^(v-2):=by ring
      _<=2^a*3^(v-2):=𝒶 _ k7
      _<=E:=by
         rw[hE]
         calc 2^a*3^(v-2)
           <=(2^a*3^(v-2))*m:=
               𝒰 _ (by omega)
          _=2^a*3^(v-2)*m:=by ring
  have hN:4*2^(a-2)<=2*2^a:=by
    rcases 𝓘 a 2 with d0 | k9
    · have e1:a=1:=by omega
      rw[e1];norm_num
    · have e3:2^a=4*2^(a-2):=by
        conv_lhs=>rw[←𝒪 k9]
        rw[pow_add]
        ring
      rw[e3]
      exact 𝓛 _ (by norm_num)
  have g4:4*(3^(v-2)*t)+4*3^(v-2)<=2*E:=by
    have kg:t+1<=M*2^(a-2):=jP
    calc 4*(3^(v-2)*t)+4*3^(v-2)
        =4*3^(v-2)*(t+1):=by ring
      _<=4*3^(v-2)*(M*2^(a-2)):=
         𝒩 _ kg
      _=(4*2^(a-2))*(3^(v-2)*M):=by ring
      _<=(2*2^a)*(3^(v-2)*M):=
         𝒶 _ hN
      _=2*E:=by rw[hE,hM];ring
  have g5:8*a+16<=4*E:=by
    omega
  have kl:2*c0
      <=8*a+4*(3^(v-2)*t)+4*3^(v-2)+12:=by
    rw[en]
    have ku:=h9
    omega
  rw[hS,hK,hj]
  omega
 set C:=𝒞 j 9++𝒞 T 0
    ++𝒞 T 0++𝒞 j 9 with hC
 have g7:C.length=2*j+2*T:=(aG j T).1
 have jD:C.sum=18*j:=(aG j T).2
 have hh:3^v∣𝒜 10 C:=
  cr eb ⟨c,by rw[hj];ring⟩
 have jY:1<=K:=by
  rw[hK]
  have:0< m*3^(v-2):=by positivity
  omega
 have h7:D.reverse=D:=hR.reverse_eq
 have jZ:3^(v-2)∣K:=by
  rw[hK]
  exact dvd_mul_of_dvd_right (dvd_refl _) m
 obtain⟨s₀,ke⟩:=jm eb h4 jY D h7 jG C hh jZ
 have kt:1<=j:=by
  rw[hj]
  exact 𝓭 k6 (by positivity)
 have k8:3<=2*j+2*T:=by
  have kr:4<=X:=by
    rw[hX,cb,𝓻]
    omega
  rw[hT]
  omega
 have jK:Even (2*j+2*T):=⟨j+T,by ring⟩
 have hU:m*3^(v-4)<=1+9*(K/2):=by
  have jQ:v-4=0:=by omega
  rw[jQ,pow_zero,mul_one]
  have kx:m<=K:=by
    rw[hK]
    exact 𝒰 _ (by positivity)
  have kq:K<=1+9*(K/2):=by
    have h:=𝓈 K 2
    omega
  omega
 obtain⟨e',h0,jv⟩:=bA e5 jL jM jx D rfl C g7 k8 jK
  hU s₀ ke
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have h6:MID.Palindrome:=ax e' C (bt j T)
 have hl:∀x∈MID,x<10:=av e' h0 C
  (bs j T)
 obtain⟨k1,iz,iv,jI⟩:=ao D MID g6 jE
  (jX g6) h6 hl rfl rfl
 have h5:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kz⟩:=ht
 have kn:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[iv,h5,g7]
  omega
 have ds:(𝒢 10 P).sum
    =4*3^v*(O a 0 v+t)+18*(K+j):=by
  rw[jI,ay e' h0 C,jD,jH]
  ring
 have jU:2^a∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · have jR:2^a∣4*(O a 0 v+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=kh
        have e6:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[e6]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*3^v*(O a 0 v+t)
        =3^v*(4*(O a 0 v+t)):=by ring
    rw[e1]
    exact dvd_mul_of_dvd_right jR _
  · have jS:2^a∣2*(m+c):=by
      obtain⟨u,hu⟩:=ka
      have e6:2^a=2^(a-1)*2:=by
        rw[←pow_succ,𝒪 ha]
      rw[e6]
      exact⟨u,by rw[hu];ring⟩
    have e2:18*(K+j)=(9*3^(v-2))*(2*(m+c)):=by
      rw[hK,hj,←𝔃]
      ring
    rw[e2]
    exact dvd_mul_of_dvd_right jS _
 have jB:3^v∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · exact⟨4*(O a 0 v+t),by ring⟩
  · refine⟨2*(m+c), ?_⟩
    rw[hK,hj,←𝔃]
    rw[show(3:ℕ)^v=9*3^(v-2) from by
      rw[show(9:ℕ)=3^2 from by norm_num,←pow_add,
        show 2+(v-2)=v from by omega]]
    ring
 have hV:m∣(𝒢 10 P).sum:=by
  rw[ds,←hM]
  exact jy
 have hσ:n∣(𝒢 10 P).sum:=by
  have hv:(2^a).Coprime (3^v):=
    ((by decide:𝒦 2 3).pow_right v).pow_left a
  have ju:(2^a*3^v).Coprime m:=
    𝒽 (e4.symm.pow_left a) (e5.symm.pow_left v)
  have hF:=hv.mul_dvd_of_dvd_of_dvd jU jB
  have kj:=ju.mul_dvd_of_dvd_of_dvd hF hV
  rw[hn]
  rwa[show 2^a*3^v*m=2^a*3^v*m from rfl]
 have k2:n∣P*10^z:=by
  have jT:2^a*5^0∣P:=by
    have h8:max a 0<=c0:=by
      rw[en]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl jF h8
    rwa[hP]
  obtain⟨w,hw⟩:=jv
  have jV:3^v*m∣P:=⟨w,by rw[hw];ring⟩
  have:=aD (a:=a) (b:=0) (v:=v) (m:=m) (z:=0)
    (a':=a) (b':=0) (P:=P) jT jV
    (by omega) (by omega) c2
  rw[cb]
  convert this using 2<;>ring
 refine⟨P,z,k1, ?_,iz, ?_,k2,hσ⟩
 ·intro kA
  omega
 ·rw[hlen,cb]
  omega
end o
namespace o
open Finset List Nat BigOperators Pointwise
set_option maxHeartbeats 800000 in
theorem ba {b k:ℕ}:∀(L:List ℕ),
  (∀d∈L,k∣d)->k∣𝒜 b L:=by
 intro L hL
 induction L with
 | nil=>exact dvd_zero _
 | cons d t ih=>
    rw[𝔀]
    exact 𝒿 (hL d (by simp))
      (dvd_mul_of_dvd_right (ih (fun x hx=>hL x (by simp[hx]))) b)
set_option maxHeartbeats 800000 in
theorem bq {le K g:ℕ}
  (de:List ℕ) (c0:de.reverse=de)
  (cb:3∣𝒜 10 de)
  (C:List ℕ) (e3:3∣𝒜 10 C):
  ∃s₀:ℕ,
    (𝒜 (10:ZMod (3^1)) de
        +𝒜 (10:ZMod (3^1)) de.reverse
          *(10:ZMod (3^1))^(le+(4*K+g)))
      +(10:ZMod (3^1))^le
        *(𝒜 (10:ZMod (3^1)) C
          *(10:ZMod (3^1))^(2*K)
         +(9*∑k∈𝒥 K,Z (3^1) (4*K+g) (2*k+1)
          +81*(s₀:ZMod (3^1))))=0:=by
 refine⟨0, ?_⟩
 have an:𝒜 (10:ZMod 3) de=0:=by
  rw[←a9]
  exact(R (ZMod 3) 3 _).mpr cb
 have c2:𝒜 (10:ZMod 3) de.reverse=0:=by
  rw[c0];exact an
 have ds:𝒜 (10:ZMod 3) C=0:=by
  rw[←a9]
  exact(R (ZMod 3) 3 _).mpr e3
 have h9:(9:ZMod 3)=0:=by decide
 have d0:(81:ZMod 3)=0:=by decide
 rw[pow_one]
 simp only[𝔭]
 rw[an,c2,ds,h9,d0]
 simp
set_option maxHeartbeats 800000 in
theorem ft {a b m:ℕ} (ha:1<=a) (hb:1<=b)
  (h9:1<= m) (c2:m.Coprime 30)
  (hB:4*m+39+36*2^(a-2)+(a+b)
      <=2*(2^a*5^b*m)):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*5^b*3*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^a*5^b*3*m
    /\2^a*5^b*3*m∣P*10^z
    /\2^a*5^b*3*m∣(𝒢 10 P).sum:=by
 classical
 set z:=a+b+1+(a+b)%2 with hz
 set n:=2^a*5^b*3*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have d0:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jW:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have e5:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 have hh:a<z:=by rw[hz];omega
 have hl:b<z:=by rw[hz];omega
 have jH:Odd z:=by
  refine⟨(a+b)/2+(a+b)%2, ?_⟩
  rw[hz]
  omega
 have kM:0<z:=by rw[hz];omega
 have cb:a-z=0:=𝓶 (le_of_lt hh)
 have e4:b-z=0:=𝓶 (le_of_lt hl)
 set K:=m with hK
 set M:=m*5^b with hM
 set E:=2^a*5^b*m with hE
 have h7:n=3*E:=by rw[hn,hE];ring
 have kd:0<M:=by
  rw[hM]
  exact 𝓭 (by omega) (pow_pos (by norm_num) _)
 have kE:(3:ℕ).Coprime m:=d0.symm
 have kp:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp e5.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have jx:Odd M:=by
  rw[hM]
  exact kp.mul (ġ (by decide:Odd 5))
 have kq:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=jx
  omega
 set t:=2^(a-2)-O 0 0 4%2^(a-2)with ht
 have kv:2^(a-2)∣O 0 0 4+t:=by
  have kJ:O 0 0 4%2^(a-2)<2^(a-2):=
    𝓃 _ (by positivity)
  have kH:=𝓈 (O 0 0 4) (2^(a-2))
  have kK:2^(a-2)*(O 0 0 4/2^(a-2)+1)
      =2^(a-2)*(O 0 0 4/2^(a-2))+2^(a-2):=
    𝓰 _ _
  refine⟨O 0 0 4/2^(a-2)+1, ?_⟩
  rw[ht]
  omega
 have jY:t<=2^(a-2):=𝔊 _ _
 have k3:(18*3^(1-2)).Coprime M:=by
  show(18:ℕ).Coprime M
  have jI:(18:ℕ)=2*3^2:=by norm_num
  rw[jI,hM]
  have h5:(2*3^2).Coprime m:=
    e5.symm.mul_left (d0.symm.pow_left 2)
  have jJ:(2*3^2).Coprime (5^b):=by
    apply 𝒽
    · exact((by decide:𝒦 2 5).pow_right b)
    · exact((by decide:𝒦 3 5).pow_right b).pow_left 2
  exact h5.mul_right jJ
 have jB:M.Coprime (2^(a-1)):=
  ((𝓂.coprime_iff_not_dvd).mpr kq).symm.pow_right _
 obtain⟨c,kj,jT,ko,hcdvd⟩:=cW (v:=1)
  (ρ':=O 0 0 4+t) (m:=m) (M:=M) (a:=a) kd ha k3 jB
 have iz:M∣4*81*(O 0 0 4+t)+18*(m+c):=by
  have e:18*3^(1-2)=18:=by norm_num
  rw[e]at hcdvd
  exact hcdvd
 set j:=c with hj
 have jX:a-z=0\/b-z=0:=V cb
 obtain⟨D,ju,jP,g6,kb,g5,jQ,h3,eb,ej⟩:=
  aI (a':=a-z) (b':=b-z) (q:=4)
    (s₁:=max (a-z) (b-z)) (t:=t)
    (by norm_num) jX (le_refl _)
 rw[cb,e4]at h3 eb ej g5
 set c0:=D.length with kz
 have kl:𝒢 10 9=[9]:=by decide
 have jG:c0=2*(1+a5 0 0 4)+18*t:=by
  rw[ej]
  have hd:(9:ℕ)*2^0*5^0=9:=by norm_num
  rw[hd,kl]
  norm_num
 have kr:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*5^b*3*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←𝓓,𝒲,𝒪 ha]]
  ring
 set S:=1+4*K+2*j+2*c0 with hS
 have jA:Odd S:=by
  have e1:Even (4*K):=⟨2*K,by ring⟩
  have e2:Even (2*j):=⟨j,by ring⟩
  have e3:Even (2*c0):=⟨c0,by ring⟩
  obtain⟨w,hw⟩:=(e1.add e2).add e3
  use w
  rw[hS]
  omega
 have g7:z<=2^a*5^b:=by
  have kx:z<=a+b+2:=by rw[hz];omega
  have k4:a+1<=2^a:=𝓊
  have k9:b+4<=5^b:=by
    have h:∀k:ℕ,k+5<=5^(k+1):=by
      intro k
      induction k with
      | zero=>norm_num
      | succ k ih=>
         calc k+1+5<=5*(k+5):=by omega
          _<=5*5^(k+1):=𝒩 5 ih
          _=5^(k+1+1):=by ring
    have h2:=h (b-1)
    rw[𝒪 hb]at h2
    omega
  have jS:a+b+2<=(a+1)*(b+4):=by
    have e:(a+1)*(b+4)=a*b+4*a+b+4:=by ring
    rw[e]
    have h0:0<=a*b:=𝔂 _
    omega
  exact le_trans kx (le_trans jS (𝓢 k4 k9))
 have h4:z<n:=by
  rw[h7]
  have kF:0<E:=by rw[hE];positivity
  have kN:z<=E:=le_trans g7
    (by rw[hE];exact 𝒰 _ h9)
  omega
 have ks:Odd (n-z):=by
  obtain⟨en,km⟩:=kr
  obtain⟨oz,kt⟩:=jH
  refine⟨en-oz-1, ?_⟩
  rw[kt,km]at h4⊢
  omega
 set X:=(n-z)-S with hX
 have iv:Even X:=by
  obtain⟨an,kh⟩:=ks
  obtain⟨as,ki⟩:=jA
  refine⟨an-as, ?_⟩
  rw[hX,kh,ki]
  omega
 set T:=X/2 with hT
 have hbound:S+z<=n:=by
  have g1:4*m<=E:=by
    rw[hE]
    have kC:10<=2^a*5^b:=
      calc 10=2*5:=by norm_num
        _<=2^a*5^b:=
          𝓢 (𝒸 (n:=2) (by norm_num) ha)
           (𝒸 (n:=5) (by norm_num) hb)
    calc 4*m<=(2^a*5^b)*m:=
          𝒶 _ (by omega)
      _=2^a*5^b*m:=by ring
  have g2:2*j<=E:=by
    rw[hj]
    have kk:2*c<=2^a*M:=by
      calc 2*c<=2*(2^(a-1)*M):=𝒩 2 jT
        _=(2*2^(a-1))*M:=by ring
        _=2^a*M:=by
          rw[←𝓓,𝒲,
           𝒪 ha]
    calc 2*c<=2^a*M:=kk
      _=E:=by rw[hE,hM];ring
  have g4:36*t<=36*2^(a-2):=𝒩 36 jY
  have kA:2*c0<=36+36*2^(a-2):=by
    rw[jG]
    have hr:a5 0 0 4<=8:=by
      have h:=eb
      norm_num at h
      omega
    calc 2*(2*(1+a5 0 0 4)+18*t)
        =4*(1+a5 0 0 4)+36*t:=by ring
      _<=36+36*2^(a-2):=by omega
  have kB:z<=a+b+2:=by rw[hz];omega
  rw[hS,hK,h7]
  omega
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have h6:C.length=2*j+2*T+1:=(al j T).1
 have jO:C.sum=18*j:=(al j T).2
 have hU:3∣𝒜 10 C:=by
  apply ba
  intro d hd
  have jU:d=9\/d=0:=by
    rw[hC]at hd
    rcases 𝒳.mp hd with hA | hR
    · rcases 𝒳.mp hA with hA | k2
      · rcases 𝒳.mp hA with hA | k0
        ·rcases 𝒳.mp hA with ka | k1
         ·exact V (𝒱 ka)
         ·exact B (𝒱 k1)
        ·exact B (𝔮.mp k0)
      · exact B (𝒱 k2)
    · exact V (𝒱 hR)
  rcases jU with rfl | rfl
  · exact⟨3,by norm_num⟩
  · exact dvd_zero _
 have kG:1<=K:=by rw[hK];exact h9
 have hF:D.reverse=D:=ju.reverse_eq
 have jD:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jQ
  exact(R (ZMod 81) 81 _).mp h
 have jV:3∣𝒜 10 D:=dvd_trans (by norm_num) jD
 have kI:1<=j:=kj
 have kn:3<=2*j+2*T+1:=by omega
 have jF:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have jv:m*3^(1-4)<=1+9*(K/2):=by
  have jZ:(1:ℕ)-4=0:=rfl
  rw[jZ,pow_zero,mul_one]
  have kc:m<=K:=by rw[hK]
  have hdiv:m/2<=K/2:=𝔧 kc
  have h5:m<=2*(m/2)+1:=by
    have:=𝓈 m 2
    omega
  omega
 obtain⟨s₀,ku⟩:=bq (le:=c0) (K:=K)
  (g:=2*j+2*T+1) D hF jV C hU
 obtain⟨e',h8,jE⟩:=bh (m:=m) (v:=1)
  (le:=c0) (K:=K) (g:=2*j+2*T+1)
  d0 jW D rfl C h6 kn jF jv s₀ ku
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have hv:MID.Palindrome:=ax e' C (aO j T)
 have hV:∀x∈MID,x<10:=av e' h8 C
  (aN j T)
 obtain⟨ke,jz,jy,jR⟩:=ao D MID g6 jP
  (kb g6) hv hV rfl rfl
 have ho:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kL⟩:=iv
 have kD:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[jy,ho,h6]
  omega
 have ds:(𝒢 10 P).sum
    =4*81*(O 0 0 4+t)+18*(K+j):=by
  rw[jR,ay e' h8 C,jO,h3]
  ring
 have k8:2^a∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · have k5:2^a∣4*(O 0 0 4+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=kv
        have e6:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[e6]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left
         (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*81*(O 0 0 4+t)
        =81*(4*(O 0 0 4+t)):=by ring
    rw[e1]
    obtain⟨w,hw⟩:=k5
    exact⟨81*w,by rw[hw];ring⟩
  · have k6:2^a∣2*(m+c):=by
      obtain⟨u,hu⟩:=ko
      have e6:2^a=2^(a-1)*2:=by
        rw[←𝕳,𝒲,𝒪 ha]
      rw[e6]
      exact⟨u,by rw[hu];ring⟩
    have e2:18*(K+j)=9*(2*(m+c)):=by
      rw[hK,hj]
      ring
    rw[e2]
    exact dvd_mul_of_dvd_right k6 _
 have jM:3∣(𝒢 10 P).sum:=by
  rw[ds]
  apply 𝒿
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣4*81) _
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣18) _
 have jw:m*5^b∣(𝒢 10 P).sum:=by
  have e:18*(K+j)=18*(m+c):=by
    rw[hK,hj]
  rw[ds,e,←hM]
  exact iz
 have hσ:n∣(𝒢 10 P).sum:=by
  have jr:(2^a).Coprime 3:=
    ((by decide:𝒦 2 3)).pow_left a
  have jC:(2^a*3).Coprime (m*5^b):=by
    apply 𝓦
    · exact 𝒽 (e5.symm.pow_left a) d0.symm
    · exact 𝒽
        (((by decide:𝒦 2 5).pow_right b).pow_left a)
        ((by decide:𝒦 3 5).pow_right b)
  have jt:=jr.mul_dvd_of_dvd_of_dvd k8 jM
  have ky:=jC.mul_dvd_of_dvd_of_dvd jt jw
  rw[hn]
  rwa[show 2^a*5^b*3*m=2^a*3*(m*5^b)
    from by ring]
 have kg:n∣P*10^z:=by
  have k7:2^(a-z)*5^(b-z)∣P:=by
    have hN:max 0 0<=c0:=by simp
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl g5 hN
    rwa[hP,cb,e4]
  obtain⟨w,hw⟩:=jE
  have jL:3^1*m∣P:=⟨w,by rw[hw];ring⟩
  have h:=aD (a:=a) (b:=b) (v:=1) (m:=m) (z:=z)
    (a':=a-z) (b':=b-z) (P:=P) k7 jL
    (by rw[cb,𝔎];exact le_of_lt hh)
    (by rw[e4,𝔎];exact le_of_lt hl) c2
  rw[pow_one,←hn]at h
  exact h
 refine⟨P,z,ke, ?_,jz, ?_,kg,hσ⟩
 ·intro _
  rw[hn]
  have jK:2^a=2*2^(a-1):=by
    rw[←𝓓,𝒲,𝒪 ha]
  have jN:5^b=5*5^(b-1):=by
    rw[←𝓓,𝒲,𝒪 hb]
  exact⟨2^(a-1)*5^(b-1)*3*m,by rw[jK,jN];ring⟩
 ·rw[hlen]
  exact 𝒪 (le_of_lt h4)
set_option maxHeartbeats 800000 in
theorem fY {b m:ℕ} (hb:1<=b)
  (jV:1<= m) (cb:m.Coprime 30)
  (hB:4*m+8*b+41<=5^b*m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣5^b*3*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=5^b*3*m
    /\5^b*3*m∣P*10^z
    /\5^b*3*m∣(𝒢 10 P).sum:=by
 classical
 set z:=0 with hz
 set n:=5^b*3*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e4:m.Coprime 3:=cb.coprime_dvd_right (by norm_num)
 have jD:m.Coprime 10:=cb.coprime_dvd_right (by norm_num)
 have g4:m.Coprime 2:=cb.coprime_dvd_right (by norm_num)
 set K:=m with hK
 set M:=m*5^b with hM
 have g1:n=3*M:=by rw[hn,hM];ring
 have jN:0<M:=by
  rw[hM]
  exact 𝓭 (by omega) (pow_pos (by norm_num) _)
 have g5:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp g4.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have k0:Odd M:=by
  rw[hM]
  exact g5.mul (ġ (by decide:Odd 5))
 have jH:(18*3^(1-2)).Coprime M:=by
  show(18:ℕ).Coprime M
  have iz:(18:ℕ)=2*3^2:=by norm_num
  rw[iz,hM]
  have jJ:(2*3^2).Coprime m:=
    g4.symm.mul_left (e4.symm.pow_left 2)
  have jr:(2*3^2).Coprime (5^b):=by
    apply 𝒽
    · exact((by decide:𝒦 2 5).pow_right b)
    · exact((by decide:𝒦 3 5).pow_right b).pow_left 2
  exact jJ.mul_right jr
 obtain⟨c,k1,hcdvd⟩:=c5 (v:=1) (ρ:=O 0 b 4)
  (m:=m) (M:=M) jN jH
 have h9:M∣4*81*O 0 b 4+18*(m+c):=by
  have e:18*3^(1-2)=18:=by norm_num
  rw[e]at hcdvd
  exact hcdvd
 set j:=if c=0 then M else c with hj
 have d0:(c≠0/\j=c)\/(c=0/\j=M):=by
  rw[hj]
  by_cases c2:c=0
  · rw[if_pos c2]
    exact B ⟨c2,rfl⟩
  · rw[if_neg c2]
    exact V ⟨c2,rfl⟩
 have jT:M∣j-c:=by
  rcases d0 with⟨-,h⟩ |⟨c2,h⟩
  · rw[h,𝕲]
    exact dvd_zero _
  · rw[h,c2,𝓻]
 have k7:1<=j:=by
  rcases d0 with⟨c2,h⟩ |⟨-,h⟩
  · rw[h]
    omega
  · rw[h]
    omega
 have k8:2*j<=2*M:=by
  rcases d0 with⟨-,h⟩ |⟨-,h⟩
  · rw[h];omega
  · rw[h]
 obtain⟨D,hl,jw,e6,jM,jx,jy,jz,h4,ih⟩:=
  aI (a':=0) (b':=b) (q:=4) (s₁:=b) (t:=0)
    (by norm_num) (V rfl) (by simp)
 set c0:=D.length with jZ
 have jY:(𝒢 10 (9*2^0*5^b)).length<=b+2:=by
  have hF:(9*2^0*5^b:ℕ)≠0:=by positivity
  have jR:=𝓅 10 (9*2^0*5^b)
    (by norm_num) hF
  have jU:10*(9*2^0*5^b)<10^(b+2):=by
    have h1:(5:ℕ)^b<=10^b:=𝓉 (by norm_num) b
    calc 10*(9*2^0*5^b)=90*5^b:=by ring
      _<=90*10^b:=𝒩 90 h1
      _<100*10^b:=by omega
      _=10^(b+2):=by ring
  have hpow:10^((𝒢 10 (9*2^0*5^b)).length)
      <10^(b+2):=lt_of_le_of_lt jR jU
  have k2:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have e5:c0=2*((𝒢 10 (9*2^0*5^b)).length
    +b+a5 0 b 4):=by
  have e:2*3^(4-2)*0=0:=by ring
  rw[ih,e,add_zero]
 have jW:Odd (n-z):=by
  have iv:Odd n:=by
    rw[hn]
    exact((ġ (by decide:Odd 5)).mul
      (by decide:Odd 3)).mul g5
  obtain⟨an,ds⟩:=iv
  refine⟨an, ?_⟩
  rw[ds]
  omega
 set S:=1+4*K+2*j+2*c0 with hS
 have hE:Odd S:=by
  have e1:Even (4*K):=⟨2*K,by ring⟩
  have e2:Even (2*j):=⟨j,by ring⟩
  have e3:Even (2*c0):=⟨c0,by ring⟩
  obtain⟨w,hw⟩:=(e1.add e2).add e3
  use w
  rw[hS]
  omega
 set X:=(n-z)-S with hX
 have h8:Even X:=by
  obtain⟨an,ds⟩:=jW
  obtain⟨as,jQ⟩:=hE
  refine⟨an-as, ?_⟩
  rw[hX,ds,jQ]
  omega
 set T:=X/2 with hT
 have hbound:S+z<=n:=by
  have hd:2*c0<=8*b+40:=by
    rw[e5]
    have hr:a5 0 b 4<=8:=by
      have h:=h4
      norm_num at h
      omega
    calc 2*(2*((𝒢 10 (9*2^0*5^b)).length
         +b+a5 0 b 4))
        =4*((𝒢 10 (9*2^0*5^b)).length
         +b+a5 0 b 4):=by ring
      _<=4*(b+2+b+8):=by omega
      _=8*b+40:=by ring
  have k4:4*m+8*b+41<=M:=by
    have ej:=hB
    rw[hK]at ej
    rw[hM]
    rwa[mul_comm (5^b) m]at ej
  rw[hz,hS,hK,g1]
  omega
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have en:C.length=2*j+2*T+1:=(al j T).1
 have jv:C.sum=18*j:=(al j T).2
 have h6:3∣𝒜 10 C:=by
  apply ba
  intro d hd
  have jB:d=9\/d=0:=by
    rw[hC]at hd
    rcases 𝒳.mp hd with hA | h5
    · rcases 𝒳.mp hA with hA | jG
      · rcases 𝒳.mp hA with hA | jE
        ·rcases 𝒳.mp hA with jL | jF
         ·exact V (𝒱 jL)
         ·exact B (𝒱 jF)
        ·exact B (𝔮.mp jE)
      · exact B (𝒱 jG)
    · exact V (𝒱 h5)
  rcases jB with rfl | rfl
  · exact⟨3,by norm_num⟩
  · exact dvd_zero _
 have k6:1<=K:=by rw[hK];exact jV
 have h0:D.reverse=D:=hl.reverse_eq
 have hN:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jy
  exact(R (ZMod 81) 81 _).mp h
 have jC:3∣𝒜 10 D:=dvd_trans (by norm_num) hN
 have jS:3<=2*j+2*T+1:=by omega
 have hU:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have ho:m*3^(1-4)<=1+9*(K/2):=by
  rw[show(1:ℕ)-4=0 from rfl,pow_zero,mul_one,←hK]
  omega
 obtain⟨s₀,jX⟩:=bq (le:=c0) (K:=K)
  (g:=2*j+2*T+1) D h0 jC C h6
 obtain⟨e',g2,hR⟩:=bh (m:=m) (v:=1)
  (le:=c0) (K:=K) (g:=2*j+2*T+1)
  e4 jD D rfl C en jS hU ho s₀ jX
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have g7:MID.Palindrome:=ax e' C (aO j T)
 have h7:∀x∈MID,x<10:=av e' g2 C
  (aN j T)
 obtain⟨jO,hv,hu,jA⟩:=ao D MID e6 jw
  (jM e6) g7 h7 rfl rfl
 have g6:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,k9⟩:=h8
 have k3:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[hu,g6,en]
  omega
 have eb:(𝒢 10 P).sum
    =4*81*O 0 b 4+18*(K+j):=by
  rw[jA,ay e' g2 C,jv,jz]
  ring
 have ju:3∣(𝒢 10 P).sum:=by
  rw[eb]
  apply 𝒿
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣4*81) _
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣18) _
 have ht:M∣(𝒢 10 P).sum:=by
  have e:18*(K+j)=18*(m+c)+18*(j-c):=by
    rcases d0 with⟨-,h⟩ |⟨c2,h⟩
    · rw[h,𝕲,hK];ring
    · rw[h,c2,𝓻,hK];ring
  rw[eb,e,←Ť]
  exact 𝒿 h9 (dvd_mul_of_dvd_right jT 18)
 have hσ:n∣(𝒢 10 P).sum:=by
  have jK:(3:ℕ).Coprime M:=by
    rw[hM,←hK]
    exact 𝓦 e4.symm
      ((by decide:𝒦 3 5).pow_right b)
  have hV:=jK.mul_dvd_of_dvd_of_dvd ju ht
  rw[g1]
  exact hV
 have jP:n∣P*10^z:=by
  have jI:2^(0-z)*5^(b-z)∣P:=by
    have h3:max (0-z) (b-z)<=c0:=by
      rw[hz,e5]
      omega
    have hh:2^(0-z)*5^(b-z)∣𝒜 10 D:=by
      rw[hz]
      simpa using jx
    have k5:=aw (le:=c0) (de:=D) (MID:=MID) rfl hh
      h3
    rwa[hP]
  obtain⟨w,hw⟩:=hR
  have jt:3^1*m∣P:=⟨w,by rw[hw];ring⟩
  have h:=aD (a:=0) (b:=b) (v:=1) (m:=m) (z:=z)
    (a':=0-z) (b':=b-z) (P:=P) jI jt
    (by omega) (by omega) cb
  rw[hz]
  simpa[hn,hz]using h
 refine⟨P,z,jO, ?_,hv, ?_,jP,hσ⟩
 ·intro ka
  omega
 ·rw[hlen]
  omega
set_option maxHeartbeats 800000 in
theorem fU {a m:ℕ} (ha:2<=a)
  (k4:1<= m) (c2:m.Coprime 30)
  (jE:m.Coprime 11) (ih:m.Coprime 101)
  (hB:4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^a*3*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^a*3*m
    /\2^a*3*m∣P*10^z
    /\2^a*3*m∣(𝒢 10 P).sum:=by
 classical
 set z:=0 with hz
 set n:=2^a*3*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e3:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jD:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have ds:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 set p2:=2^(a-1)with ks
 have e5:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have k5:p2∣m+c:=by
  have d0:m%p2<p2:=𝓃 _ e5
  have h2:=𝓈 m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=𝓰 _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc,h3]
  omega
 have jA:c<=p2:=𝔊 _ _
 have k2:1<=c:=by
  have d0:m%p2<p2:=𝓃 _ e5
  rw[hc]
  omega
 set K:=m with hK
 set j:=c with hj
 set M:=m with hM
 have jU:0<M:=by
  rw[hM]
  exact 𝓵 (L m)
 have jO:(4:ℕ).Coprime m:=ds.symm.pow_left 2
 have jQ:(9:ℕ).Coprime m:=e3.symm.pow_left 2
 have h9:(4*3^2).Coprime M:=by
  rw[hM]
  exact jO.mul_left jQ
 have k6:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp ds.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have hv:Odd M:=by
  rw[hM]
  exact k6
 have k8:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=hv
  omega
 have hR:M.Coprime (2^(a-2)):=
  ((𝓂.coprime_iff_not_dvd).mpr k8).symm.pow_right _
 obtain⟨t,jH,kc,iv⟩:=bd (v:=2)
  (ρ:=O a 0 2) (S:=K+j) (M:=M) (w:=a-2)
  jU h9 hR
 have jF:a=0\/(0:ℕ)=0:=B rfl
 obtain⟨D,hl,jv,eb,jS,jw,jx,jy,g7,hV⟩:=
  bY (a':=a) (b':=0) (q:=2)
    (s₁:=a) (t:=t)
    (by norm_num) (by norm_num) jF (le_of_eq (𝔞 (𝔂 a)))
 set c0:=D.length with kg
 have e6:c0
    =2*((𝒢 10 (9*2^a)).length+a+a5 a 0 2)
      +2*t:=by
  rw[hV]
  ring
 have kd:(𝒢 10 (9*2^a)).length<=a+2:=by
  have hN:(9*2^a:ℕ)≠0:=by positivity
  have k1:=𝓅 10 (9*2^a) (by norm_num) hN
  have d0:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=𝓉 (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=𝒩 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((𝒢 10 (9*2^a)).length)<10^(a+2):=
    lt_of_le_of_lt k1 d0
  have:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have k9:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←𝓓,𝒲,
      𝒪 (by omega:1<=a)]]
  ring
 have kj:z<n:=by
  have kp:a<2^a:=𝓊
  have kl:2^a<=n:=by
    rw[hn]
    calc 2^a<=2^a*3:=
          𝒰 _ (by norm_num)
      _<=2^a*3*m:=
         𝒰 _ (𝓵 (L m))
  omega
 have jG:Even (n-z):=by
  rw[hz,𝓻]
  exact k9
 set S:=4*K+2*j+2*c0 with hS
 have h6:Even S:=by
  refine⟨2*K+j+c0, ?_⟩
  rw[hS]
  ring
 set X:=(n-z)-S with hX
 have h7:Even X:=by
  obtain⟨an,jZ⟩:=jG
  obtain⟨as,k0⟩:=h6
  refine⟨an-as, ?_⟩
  rw[hX,jZ,k0]
  omega
 set T:=X/2 with hT
 have hbound:S+4<=n:=by
  set E:=2^a*m with hE
  have k7:n=3*E:=by rw[hn,hE];ring
  have km:4*K+2^a+8*a+8+E<=3*E:=hB
  have kq:2*c<=2^a:=by
    calc 2*c<=2*2^(a-1):=
          𝒩 2 jA
      _=2^a:=by
         rw[←𝓓,𝒲,
          𝒪 (by omega:1<=a)]
  have g4:4*t+12<=E+8:=by
    have ku:t+1<=M*2^(a-2):=jH
    have jN:4*2^(a-2)=2^a:=by
      rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
        show 2+(a-2)=a from by omega]
    calc 4*t+12=4*(t+1)+8:=by ring
      _<=4*(M*2^(a-2))+8:=by omega
      _=M*(4*2^(a-2))+8:=by ring
      _=M*2^a+8:=by rw[jN]
      _=E+8:=by rw[hM,hE];ring
  have kh:2*c0<=8*a+4*t+8:=by
    rw[e6]
    have ka:a5 a 0 2=0:=by
      have h:=g7
      norm_num at h
      omega
    rw[ka]
    omega
  rw[hS,hj,k7]
  omega
 set C:=𝒞 j 9++𝒞 T 0
    ++𝒞 T 0++𝒞 j 9 with hC
 have ej:C.length=2*j+2*T:=(aG j T).1
 have ju:C.sum=18*j:=(aG j T).2
 have h4:3∣𝒜 10 C:=by
  apply ba
  intro d hd
  have jB:d=9\/d=0:=by
    rw[hC]at hd
    rcases 𝒳.mp hd with jt | h0
    · rcases 𝒳.mp jt with jR | jY
      · rcases 𝒳.mp jR with jP | jX
        ·exact V (𝒱 jP)
        ·exact B (𝒱 jX)
      · exact B (𝒱 jY)
    · exact V (𝒱 h0)
  rcases jB with rfl | rfl
  · exact⟨3,by norm_num⟩
  · exact dvd_zero _
 have kn:1<=K:=by rw[hK];exact k4
 have g5:D.reverse=D:=hl.reverse_eq
 have jT:3∣𝒜 10 D:=
  dvd_trans (by norm_num:(3:ℕ)∣3^2) jx
 obtain⟨s₀,kb⟩:=bq (le:=c0) (K:=K)
  (g:=2*j+2*T) D g5 jT C h4
 have kr:1<=j:=by rw[hj];exact k2
 have k3:3<=2*j+2*T:=by
  have ko:4<=X:=by
    have ki:=hbound
    rw[hX]
    omega
  rw[hT]
  omega
 have jC:Even (2*j+2*T):=⟨j+T,by ring⟩
 have ho:m*3^(1-4)<=1+9*(K/2):=by
  rw[show(1:ℕ)-4=0 from rfl,pow_zero,mul_one]
  show K<=1+9*(K/2)
  omega
 obtain⟨e',en,hU⟩:=bA e3 jD jE ih D rfl C ej k3 jC
  ho s₀ kb
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have g2:MID.Palindrome:=ax e' C (bt j T)
 have h5:∀x∈MID,x<10:=av e' en C
  (bs j T)
 obtain⟨jV,hF,hA,jz⟩:=ao D MID eb jv
  (jS eb) g2 h5 rfl rfl
 have g1:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kt⟩:=h7
 have kk:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[hA,g1,ej]
  omega
 have cb:(𝒢 10 P).sum
    =4*3^2*(O a 0 2+t)+18*(K+j):=by
  rw[jz,ay e' en C,ju,jy]
  ring
 have jL:2^a∣(𝒢 10 P).sum:=by
  rw[cb]
  apply 𝒿
  · have jI:2^a∣4*(O a 0 2+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=kc
        have e4:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[e4]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left
         (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*3^2*(O a 0 2+t)
        =9*(4*(O a 0 2+t)):=by ring
    rw[e1]
    exact dvd_mul_of_dvd_right jI _
  · have jJ:2^a∣2*(m+c):=by
      obtain⟨u,hu⟩:=k5
      have e4:2^a=2^(a-1)*2:=by
        rw[←pow_succ,𝒪 (by omega:1<=a)]
      rw[e4]
      exact⟨u,by rw[hu];ring⟩
    have e2:18*(K+j)=9*(2*(m+c)):=by
      rw[hK,hj]
      ring
    rw[e2]
    exact dvd_mul_of_dvd_right jJ _
 have jr:3∣(𝒢 10 P).sum:=by
  rw[cb]
  apply 𝒿
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣4*3^2) _
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣18) _
 have ht:m∣(𝒢 10 P).sum:=by
  rw[cb,←hM]
  exact iv
 have hσ:n∣(𝒢 10 P).sum:=by
  have h8:(2^a).Coprime 3:=
    (by decide:𝒦 2 3).pow_left a
  have iz:(2^a*3).Coprime m:=
    𝒽 (ds.symm.pow_left a) e3.symm
  have hh:=h8.mul_dvd_of_dvd_of_dvd jL jr
  have ke:=iz.mul_dvd_of_dvd_of_dvd hh ht
  rw[hn]
  rwa[show 2^a*3*m=2^a*3*m from rfl]
 have jW:n∣P*10^z:=by
  have jK:2^a*5^0∣P:=by
    have g6:max a 0<=c0:=by
      rw[e6]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl jw g6
    rwa[hP]
  obtain⟨w,hw⟩:=hU
  have jM:3^1*m∣P:=⟨w,by rw[hw];ring⟩
  have h:=aD (a:=a) (b:=0) (v:=1) (m:=m) (z:=0)
    (a':=a) (b':=0) (P:=P) jK jM
    (by omega) (by omega) c2
  rw[hz]
  simpa[hn]using h
 refine⟨P,z,jV, ?_,hF, ?_,jW,hσ⟩
 ·intro kv
  omega
 ·rw[hlen]
  omega
set_option maxHeartbeats 800000 in
theorem fo {m:ℕ}
  (ku:1<= m) (c2:m.Coprime 30)
  (jD:m.Coprime 11) (ih:m.Coprime 101)
  (hB:8*((m-1)/9+1)+18<=2*m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣2^1*3*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=2^1*3*m
    /\2^1*3*m∣P*10^z
    /\2^1*3*m∣(𝒢 10 P).sum:=by
 classical
 set a:=1 with ha
 set z:=0 with hz
 set n:=2^a*3*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have e4:m.Coprime 3:=c2.coprime_dvd_right (by norm_num)
 have jC:m.Coprime 10:=c2.coprime_dvd_right (by norm_num)
 have e3:m.Coprime 2:=c2.coprime_dvd_right (by norm_num)
 set p2:=2^(a-1)with k8
 have e5:0<p2:=pow_pos (by norm_num) _
 set c:=p2-m%p2 with hc
 have kv:p2∣m+c:=by
  have ds:m%p2<p2:=𝓃 _ e5
  have h2:=𝓈 m p2
  have h3:p2*(m/p2+1)=p2*(m/p2)+p2:=𝓰 _ _
  refine⟨m/p2+1, ?_⟩
  rw[hc,h3]
  omega
 have kk:c<=p2:=𝔊 _ _
 have k2:1<=c:=by
  have ds:m%p2<p2:=𝓃 _ e5
  rw[hc]
  omega
 set K:=2*((m-1)/9+1)with hK
 set j:=c with hj
 set M:=m with hM
 have jU:0<M:=by
  rw[hM]
  exact 𝓵 (L m)
 have jN:(4:ℕ).Coprime m:=e3.symm.pow_left 2
 have jP:(9:ℕ).Coprime m:=e4.symm.pow_left 2
 have h9:(4*3^2).Coprime M:=by
  rw[hM]
  exact jN.mul_left jP
 have k4:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp e3.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have hv:Odd M:=by
  rw[hM]
  exact k4
 have k6:¬(2:ℕ)∣M:=by
  rintro⟨r,hr⟩
  obtain⟨s,hs⟩:=hv
  omega
 have hR:M.Coprime (2^(a-2)):=
  ((𝓂.coprime_iff_not_dvd).mpr k6).symm.pow_right _
 obtain⟨t,jG,kc,iv⟩:=bd (v:=2)
  (ρ:=O a 0 2) (S:=K+j) (M:=M) (w:=a-2)
  jU h9 hR
 have jE:a=0\/(0:ℕ)=0:=B rfl
 obtain⟨D,hl,jv,eb,jR,jw,jx,jy,g6,hV⟩:=
  bY (a':=a) (b':=0) (q:=2)
    (s₁:=a) (t:=t)
    (by norm_num) (by norm_num) jE (le_of_eq (𝔞 (𝔂 a)))
 set c0:=D.length with kg
 have e6:c0
    =2*((𝒢 10 (9*2^a)).length+a+a5 a 0 2)
      +2*t:=by
  rw[hV]
  ring
 have kd:(𝒢 10 (9*2^a)).length<=a+2:=by
  have hN:(9*2^a:ℕ)≠0:=by positivity
  have k1:=𝓅 10 (9*2^a) (by norm_num) hN
  have ds:10*(9*2^a)<10^(a+2):=by
    have h1:(2:ℕ)^a<=10^a:=𝓉 (by norm_num) _
    calc 10*(9*2^a)=90*2^a:=by ring
      _<=90*10^a:=𝒩 90 h1
      _<100*10^a:=by omega
      _=10^(a+2):=by ring
  have hpow:10^((𝒢 10 (9*2^a)).length)<10^(a+2):=
    lt_of_le_of_lt k1 ds
  have:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have k7:Even n:=by
  rw[hn]
  refine⟨2^(a-1)*3*m, ?_⟩
  rw[show 2^a=2*2^(a-1) from by
    rw[←𝓓,𝒲,
      𝒪 (by omega:1<=a)]]
  ring
 have kl:z<n:=by
  have kr:a<2^a:=𝓊
  have kn:2^a<=n:=by
    rw[hn]
    calc 2^a<=2^a*3:=
          𝒰 _ (by norm_num)
      _<=2^a*3*m:=
         𝒰 _ (𝓵 (L m))
  omega
 have jF:Even (n-z):=by
  rw[hz,𝓻]
  exact k7
 set S:=4*K+2*j+2*c0 with hS
 have h6:Even S:=by
  refine⟨2*K+j+c0, ?_⟩
  rw[hS]
  ring
 set X:=(n-z)-S with hX
 have h7:Even X:=by
  obtain⟨an,jZ⟩:=jF
  obtain⟨as,k0⟩:=h6
  refine⟨an-as, ?_⟩
  rw[hX,jZ,k0]
  omega
 set T:=X/2 with hT
 have hbound:S+4<=n:=by
  set E:=2^a*m with hE
  have k5:n=3*E:=by rw[hn,hE,ha,pow_one];ring
  have jT:E=2*M:=by rw[hE,ha,pow_one,←hM]
  have jM:4*K=8*((M-1)/9+1):=by rw[hK];ring
  have ko:4*K+18<=E:=by
    have d0:=hB
    rw[ha]at d0
    rw[←jM,←jT]at d0
    exact d0
  have ks:2*c<=2:=by
    have kh:c=1:=by
      show p2-m%p2=1
      rw[k8,ha]
      simp[Nat.mod_one]
    omega
  have ky:t+1<=M:=by
    have h:=jG
    rw[ha]at h
    simp at h
    omega
  have ki:2*c0<=8*a+4*t+8:=by
    rw[e6]
    have ka:a5 a 0 2=0:=by
      have h:=g6
      norm_num at h
      omega
    rw[ka]
    omega
  rw[hS,hj,k5]
  omega
 set C:=𝒞 j 9++𝒞 T 0
    ++𝒞 T 0++𝒞 j 9 with hC
 have ej:C.length=2*j+2*T:=(aG j T).1
 have ju:C.sum=18*j:=(aG j T).2
 have h0:3∣𝒜 10 C:=by
  apply ba
  intro d hd
  have jA:d=9\/d=0:=by
    rw[hC]at hd
    rcases 𝒳.mp hd with jt | g7
    · rcases 𝒳.mp jt with jQ | jY
      · rcases 𝒳.mp jQ with jO | jX
        ·exact V (𝒱 jO)
        ·exact B (𝒱 jX)
      · exact B (𝒱 jY)
    · exact V (𝒱 g7)
  rcases jA with rfl | rfl
  · exact⟨3,by norm_num⟩
  · exact dvd_zero _
 have kp:1<=K:=by
  rw[hK]
  omega
 have g4:D.reverse=D:=hl.reverse_eq
 have jS:3∣𝒜 10 D:=
  dvd_trans (by norm_num:(3:ℕ)∣3^2) jx
 obtain⟨s₀,kb⟩:=bq (le:=c0) (K:=K)
  (g:=2*j+2*T) D g4 jS C h0
 have kt:1<=j:=k2
 have k3:3<=2*j+2*T:=by
  have kq:4<=X:=by
    have kj:=hbound
    rw[hX]
    omega
  rw[hT]
  omega
 have jB:Even (2*j+2*T):=⟨j+T,by ring⟩
 have ho:m*3^(1-4)<=1+9*(K/2):=by
  rw[show(1:ℕ)-4=0 from rfl,pow_zero,mul_one]
  show M<=1+9*(K/2)
  have h4:K/2=(M-1)/9+1:=by
    rw[hK]
    omega
  rw[h4]
  omega
 obtain⟨e',en,hU⟩:=bA e4 jC jD ih D rfl C ej k3 jB
  ho s₀ kb
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have g2:MID.Palindrome:=ax e' C (bt j T)
 have h5:∀x∈MID,x<10:=av e' en C
  (bs j T)
 obtain⟨jV,hF,hA,jz⟩:=ao D MID eb jv
  (jR eb) g2 h5 rfl rfl
 have g1:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,kx⟩:=h7
 have km:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[hA,g1,ej]
  omega
 have cb:(𝒢 10 P).sum
    =4*3^2*(O a 0 2+t)+18*(K+j):=by
  rw[jz,ay e' en C,ju,jy]
  ring
 have jK:2^a∣(𝒢 10 P).sum:=by
  rw[cb]
  apply 𝒿
  · have jH:2^a∣4*(O a 0 2+t):=by
      rcases 𝓘 2 a with h | h
      · obtain⟨u,hu⟩:=kc
        have k9:2^a=2^(a-2)*4:=by
         rw[show(4:ℕ)=2^2 from by norm_num,←pow_add,
          show a-2+2=a from by omega]
        rw[k9]
        exact⟨u,by rw[hu];ring⟩
      · exact dvd_mul_of_dvd_left
         (show 2^a∣4 from pow_dvd_pow 2 (by omega)) _
    have e1:4*3^2*(O a 0 2+t)
        =9*(4*(O a 0 2+t)):=by ring
    rw[e1]
    exact dvd_mul_of_dvd_right jH _
  · have jI:2^a∣18*(K+j):=by
      rw[ha,pow_one]
      exact dvd_mul_of_dvd_left (by norm_num:(2:ℕ)∣18) _
    exact jI
 have jr:3∣(𝒢 10 P).sum:=by
  rw[cb]
  apply 𝒿
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣4*3^2) _
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣18) _
 have ht:m∣(𝒢 10 P).sum:=by
  rw[cb,←hM]
  exact iv
 have hσ:n∣(𝒢 10 P).sum:=by
  have h8:(2^a).Coprime 3:=
    (by decide:𝒦 2 3).pow_left a
  have iz:(2^a*3).Coprime m:=
    𝒽 (e3.symm.pow_left a) e4.symm
  have hh:=h8.mul_dvd_of_dvd_of_dvd jK jr
  have ke:=iz.mul_dvd_of_dvd_of_dvd hh ht
  rw[hn]
  rwa[show 2^a*3*m=2^a*3*m from rfl]
 have jW:n∣P*10^z:=by
  have jJ:2^a*5^0∣P:=by
    have g5:max a 0<=c0:=by
      rw[e6]
      omega
    have:=aw (le:=c0) (de:=D) (MID:=MID) rfl jw g5
    rwa[hP]
  obtain⟨w,hw⟩:=hU
  have jL:3^1*m∣P:=⟨w,by rw[hw];ring⟩
  have h:=aD (a:=a) (b:=0) (v:=1) (m:=m) (z:=0)
    (a':=a) (b':=0) (P:=P) jJ jL
    (by omega) (by omega) c2
  rw[hz]
  simpa[hn]using h
 refine⟨P,z,jV, ?_,hF, ?_,jW,hσ⟩
 ·intro kz
  omega
 ·rw[hlen]
  omega
end o
namespace o
set_option maxHeartbeats 800000 in
theorem fT {m:ℕ}
  (kl:1<= m) (d0:m.Coprime 30)
  (hB:8*((m-1)/9+1)+41<= m):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣3*m)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=3*m
    /\3*m∣P*10^z
    /\3*m∣(𝒢 10 P).sum:=by
 classical
 set b:=0 with hb
 set z:=0 with hz
 set n:=3*m with hn
 haveI:NeZero m:=⟨by omega⟩
 have ej:m.Coprime 3:=d0.coprime_dvd_right (by norm_num)
 have jO:m.Coprime 10:=d0.coprime_dvd_right (by norm_num)
 have h3:m.Coprime 2:=d0.coprime_dvd_right (by norm_num)
 set K:=2*((m-1)/9+1)with hK
 set M:=m with hM
 have g7:n=3*M:=hn
 have c2:0<M:=by
  rw[hM]
  exact 𝓵 (L m)
 have h4:Odd m:=by
  have h2:¬(2:ℕ)∣m:=
    (𝓂.coprime_iff_not_dvd).mp h3.symm
  rw[←𝓒]
  rintro⟨c',hc'⟩
  exact h2 ⟨c',by omega⟩
 have kb:Odd M:=by
  rw[hM]
  exact h4
 have jU:(18*3^(1-2)).Coprime M:=by
  show(18:ℕ).Coprime M
  have jC:(18:ℕ)=2*3^2:=by norm_num
  rw[jC,hM]
  exact h3.symm.mul_left (ej.symm.pow_left 2)
 obtain⟨c,jL,hcdvd⟩:=c5 (v:=1) (ρ:=O 0 0 4)
  (m:=m) (M:=M) c2 jU
 have hF:M∣4*81*O 0 0 4+18*(m+c):=by
  have e:18*3^(1-2)=18:=by norm_num
  rw[e]at hcdvd
  exact hcdvd
 set jr:=(c+M-K%M)%M with eb
 set j:=if jr=0 then M else jr with hj
 have e6:(jr≠0/\j=jr)\/(jr=0/\j=M):=by
  rw[hj]
  by_cases ds:jr=0
  · rw[if_pos ds]
    exact B ⟨ds,rfl⟩
  · rw[if_neg ds]
    exact V ⟨ds,rfl⟩
 have kj:1<=j:=by
  rcases e6 with⟨g1,h⟩ |⟨-,h⟩
  · rw[h]
    omega
  · rw[h]
    omega
 have kk:2*j<=2*M:=by
  rcases e6 with⟨-,h⟩ |⟨-,h⟩
  · rw[h]
    have cb:jr<M:=by rw[eb];exact 𝓃 _ c2
    omega
  · rw[h]
 have k0:(K+j)≡c [MOD M]:=by
  rcases e6 with⟨-,e5⟩ |⟨g1,e5⟩
  · rw[e5]
    show(K+jr)%M=c%M
    rw[eb]
    have h1:(K+(c+M-K%M)%M)%M
        =(K%M+(c+M-K%M))%M:=
      ((𝔡 𝔟 (𝓾 _ _)).trans
        (𝔡 (𝓾 _ _) 𝔟).symm)
    rw[h1]
    rw[Nat.add_comm (K%M) (c+M-K%M),
      𝒪 (show K%M<=c+M by
        have cb:=𝓃 K c2
        omega)]
    rw[𝕢]
  · rw[e5]
    show(K+M)%M=c%M
    rw[𝕢]
    have hX:c+M-K%M=M:=by
      have g2:0<c+M-K%M:=by
        have cb:=𝓃 K c2
        omega
      have hd:M∣c+M-K%M:=by
        have jA:(c+M-K%M)%M=0:=by
         rw[←eb]
         exact g1
        exact 𝓪 jA
      obtain⟨w,hw⟩:=hd
      have k9:w=1:=by
        have k5:c+M-K%M<M*2:=by
         have cb:=𝓃 K c2
         omega
        rw[hw]at k5
        have ko:w<2:=by
         rcases 𝓘 w 2 with h | h
         ·exact h
         ·have:M*2<=M*w:=𝓢 (Nat.le_refl M) h
          omega
        have kn:0<w:=by
         rcases 𝓙 w with h | h
         ·rw[hw,h]at g2
          simp at g2
         ·exact h
        omega
      rw[hw,k9]
      exact 𝔤 M
    have:K%M=c:=by
      have cb:=𝓃 K c2
      omega
    rw[this]
    exact(𝔴 jL).symm
 obtain⟨D,hR,jG,en,jZ,jH,jI,jJ,h9,jy⟩:=
  aI (a':=0) (b':=0) (q:=4) (s₁:=0) (t:=0)
    (by norm_num) (V rfl) (by omega)
 set c0:=D.length with ka
 have hl:(𝒢 10 (9*2^0*5^0)).length<=0+2:=by
  have jt:(9*2^0*5^0:ℕ)≠0:=by positivity
  have k4:=𝓅 10 (9*2^0*5^0)
    (by norm_num) jt
  have cb:10*(9*2^0*5^0)<10^(0+2):=by
    have h1:(5:ℕ)^0<=10^0:=𝓉 (by norm_num) 0
    calc 10*(9*2^0*5^0)=90*5^0:=by ring
      _<=90*10^0:=𝒩 90 h1
      _<100*10^0:=by norm_num
      _=10^(0+2):=by norm_num
  have hpow:10^((𝒢 10 (9*2^0*5^0)).length)
      <10^(0+2):=lt_of_le_of_lt k4 cb
  have kd:=(𝓔 (by norm_num:1<10)).mp hpow
  omega
 have jz:c0=2*((𝒢 10 (9*2^0*5^0)).length
    +0+a5 0 0 4):=by
  have e:2*3^(4-2)*0=0:=by ring
  rw[jy,e,add_zero]
 have k7:Odd (n-z):=by
  have jB:Odd n:=by
    rw[hn,hM]
    exact((by decide:Odd 3).mul h4)
  obtain⟨an,e4⟩:=jB
  refine⟨an, ?_⟩
  rw[e4]
  omega
 set S:=1+4*K+2*j+2*c0 with hS
 have iz:Odd S:=by
  have e1:Even (4*K):=⟨2*K,by ring⟩
  have e2:Even (2*j):=⟨j,by ring⟩
  have e3:Even (2*c0):=⟨c0,by ring⟩
  obtain⟨w,hw⟩:=(e1.add e2).add e3
  use w
  rw[hS]
  omega
 set X:=(n-z)-S with hX
 have hE:Even X:=by
  obtain⟨an,e4⟩:=k7
  obtain⟨as,k3⟩:=iz
  refine⟨an-as, ?_⟩
  rw[hX,e4,k3]
  omega
 set T:=X/2 with hT
 have hbound:S+z<=n:=by
  have hd:2*c0<=40:=by
    rw[jz]
    have hr:a5 0 0 4<=8:=by
      have h:=h9
      norm_num at h
      omega
    have lv:(𝒢 10 (9*2^0*5^0)).length<=2:=
      hl
    omega
  have jX:4*K=8*((M-1)/9+1):=by rw[hK];ring
  have kg:4*K+41<=M:=by
    have g5:=hB
    rw[←jX]at g5
    exact g5
  rw[hz,hS,g7]
  omega
 set C:=𝒞 j 9++𝒞 T 0++[0]
    ++𝒞 T 0++𝒞 j 9 with hC
 have g6:C.length=2*j+2*T+1:=(al j T).1
 have jF:C.sum=18*j:=(al j T).2
 have ht:3∣𝒜 10 C:=by
  apply ba
  intro d hd
  have jM:d=9\/d=0:=by
    rw[hC]at hd
    rcases 𝒳.mp hd with hA | ho
    · rcases 𝒳.mp hA with hA | jS
      · rcases 𝒳.mp hA with hA | jQ
        ·rcases 𝒳.mp hA with jY | jR
         ·exact V (𝒱 jY)
         ·exact B (𝒱 jR)
        ·exact B (𝔮.mp jQ)
      · exact B (𝒱 jS)
    · exact V (𝒱 ho)
  rcases jM with rfl | rfl
  · exact⟨3,by norm_num⟩
  · exact dvd_zero _
 have ki:1<=K:=by
  rw[hK]
  omega
 have h7:D.reverse=D:=hR.reverse_eq
 have ju:81∣𝒜 10 D:=by
  have h:((𝒜 10 D:ℕ):ZMod 81)=0:=by
    rw[a9]
    exact jI
  exact(R (ZMod 81) 81 _).mp h
 have jN:3∣𝒜 10 D:=dvd_trans (by norm_num) ju
 have k6:3<=2*j+2*T+1:=by
  have kc:=hbound
  omega
 have jw:Odd (2*j+2*T+1):=⟨j+T,by ring⟩
 have hU:m*3^(1-4)<=1+9*(K/2):=by
  rw[show(1:ℕ)-4=0 from rfl,pow_zero,mul_one]
  show M<=1+9*(K/2)
  have hu:K/2=(M-1)/9+1:=by
    rw[hK]
    omega
  rw[hu]
  omega
 obtain⟨s₀,k8⟩:=bq (le:=c0) (K:=K)
  (g:=2*j+2*T+1) D h7 jN C ht
 obtain⟨e',h0,jv⟩:=bh (m:=m) (v:=1)
  (le:=c0) (K:=K) (g:=2*j+2*T+1)
  ej jO D rfl C g6 k6 jw hU s₀ k8
 set MID:=(𝒯 (2*K)).map (J e')++C
    ++((𝒯 (2*K)).map (J e')).reverse with hMID
 set P:=𝒜 10 (D++MID++D.reverse)with hP
 have h6:MID.Palindrome:=ax e' C (aO j T)
 have hv:∀x∈MID,x<10:=av e' h0 C
  (aN j T)
 obtain⟨k1,iv,ih,jK⟩:=ao D MID en jG
  (jZ en) h6 hv rfl rfl
 have h5:MID.length=4*K+C.length:=by
  rw[hMID,𝒬,𝒬,𝓀,
    𝓍,𝓆]
  ring
 obtain⟨rr,km⟩:=hE
 have ke:2*T=X:=by rw[hT];omega
 have hlen:(𝒢 10 P).length=n-z:=by
  rw[ih,h5,g6]
  omega
 have g4:(𝒢 10 P).sum
    =4*81*O 0 0 4+18*(K+j):=by
  rw[jK,ay e' h0 C,jF,jJ]
  ring
 have jE:3∣(𝒢 10 P).sum:=by
  rw[g4]
  apply 𝒿
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣4*81) _
  · exact dvd_mul_of_dvd_left (by norm_num:(3:ℕ)∣18) _
 have hV:M∣(𝒢 10 P).sum:=by
  rw[g4]
  have hN:(m+c)≡c [MOD M]:=by
    have jT:(m:ℕ)≡0 [MOD M]:=by
      show m%M=0
      rw[←hM]
      exact 𝕏 M
    simpa using 𝔡 jT (𝔟:c≡c [MOD M])
  have hh:(K+j)≡(m+c) [MOD M]:=k0.trans hN.symm
  have jP:=𝔡
    (𝔟:4*81*O 0 0 4≡4*81*O 0 0 4 [MOD M])
    (𝕼 18 hh)
  exact 𝓚.mp
    (jP.trans (𝓚.mpr hF))
 have hσ:n∣(𝒢 10 P).sum:=by
  have jW:(3:ℕ).Coprime M:=by
    rw[hM]
    exact ej.symm
  have jx:=jW.mul_dvd_of_dvd_of_dvd jE hV
  rw[g7]
  exact jx
 have k2:n∣P*10^z:=by
  have jV:2^0*5^0∣P:=by
    have h8:max 0 0<=c0:=by
      omega
    have kh:=aw (le:=c0) (de:=D) (MID:=MID) rfl jH
      h8
    rwa[hP]
  obtain⟨w,hw⟩:=jv
  have jD:3^1*m∣P:=⟨w,by rw[hw];ring⟩
  have h:=aD (a:=0) (b:=0) (v:=1) (m:=m) (z:=0)
    (a':=0) (b':=0) (P:=P) jV jD
    (by omega) (by omega) d0
  rw[hz]
  simpa[hn]using h
 refine⟨P,z,k1, ?_,iv, ?_,k2,hσ⟩
 ·intro kp
  omega
 ·rw[hlen]
  omega
set_option maxHeartbeats 800000 in
def gO (a b v m:ℕ):Prop:=
 v=0
 \/(1<=a/\b=0/\(11∣m\/101∣m))
 \/(a=0/\2<=v/\v<=4
    /\¬(8*b+44<=5^b*m*3^(v-2))/\(b≠0\/m≠1))
 \/(1<=a/\1<=b/\2<=v/\v<=4
    /\¬(36*2^(a-2)<=2*(2^a*5^b*3^(v-2)*m)))
 \/(1<=a/\b=0/\2<=v/\v<=4
    /\¬(4*a+6<=2^a*3^(v-2)*m))
 \/(1<=a/\1<=b/\v=1
    /\¬(4*m+39+36*2^(a-2)+(a+b)
        <=2*(2^a*5^b*m)))
 \/(a=0/\1<=b/\v=1/\¬(4*m+8*b+41<=5^b*m))
 \/(a=0/\b=0/\v=1/\¬(8*((m-1)/9+1)+41<= m))
 \/(2<=a/\b=0/\v=1
    /\¬(4*m+2^a+8*a+8+2^a*m<=3*(2^a*m)))
 \/(a=1/\b=0/\v=1/\¬(8*((m-1)/9+1)+18<=2*m))
set_option maxHeartbeats 800000 in
theorem eg (n:ℕ) (hn:n≠0)
  (c2:∀a b v m:ℕ,n=2^a*5^b*3^v*m->
    m.Coprime 30-> gO a b v m->
    ∃P z:ℕ,P≠0
      /\(0<z->10∣n)
      /\(𝒢 10 P).Palindrome
      /\(𝒢 10 P).length+z=n
      /\n∣P*10^z
      /\n∣(𝒢 10 P).sum):
  ∃P z:ℕ,P≠0
    /\(0<z->10∣n)
    /\(𝒢 10 P).Palindrome
    /\(𝒢 10 P).length+z=n
    /\n∣P*10^z
    /\n∣(𝒢 10 P).sum:=by
 classical
 obtain⟨a,b,v,m,g5,an,_h2,_h5,_h3⟩:=iE n hn
 have cb:1<= m:=by
  rcases 𝓙 m with h0 | h0
  · rw[h0]at an
    exact absurd an (by decide)
  · exact h0
 subst g5
 by_cases g7:v=0
 ·exact c2 a b v m rfl an (V g7)
 have h3:v=1\/(2<=v/\v<=4)\/5<=v:=by omega
 rcases h3 with rfl |⟨d0,e4⟩ | e5
 ·
  rcases 𝓙 a with rfl | ha
  · rcases 𝓙 b with rfl | hb
    ·
      by_cases hB:8*((m-1)/9+1)+41<= m
      · simpa using fT cb an hB
      · exact c2 0 0 1 m rfl an
         (B (B (B (B (B (B (B
          (V ⟨rfl,rfl,rfl,hB⟩))))))))
    ·
      by_cases hB:4*m+8*b+41<=5^b*m
      · simpa using fY hb cb an hB
      · exact c2 0 b 1 m rfl an
         (B (B (B (B (B (B
          (V ⟨rfl,hb,rfl,hB⟩)))))))
  · rcases 𝓙 b with rfl | hb
    ·
      by_cases c0:11∣m\/101∣m
      · exact c2 a 0 1 m rfl an
         (B (V ⟨ha,rfl,c0⟩))
      · push_neg at c0
        have e3:m.Coprime 11:=
         (((by norm_num:𝔉 11).coprime_iff_not_dvd).mpr
          c0.1).symm
        have ds:m.Coprime 101:=
         (((by norm_num:𝔉 101).coprime_iff_not_dvd).mpr
          c0.2).symm
        rcases 𝓘 a 2 with h4 | eb
        ·
         have g1:a=1:=by omega
         subst g1
         by_cases hB:8*((m-1)/9+1)+18<=2*m
         ·simpa using fo cb an e3 ds hB
         ·exact c2 1 0 1 m rfl an
           (B (B (B (B (B (B (B
            (B (B ⟨rfl,rfl,rfl,hB⟩)))))))))
        ·
         by_cases hB:4*m+2^a+8*a+8+2^a*m
           <=3*(2^a*m)
         ·simpa using fU eb cb an e3 ds hB
         ·exact c2 a 0 1 m rfl an
           (B (B (B (B (B (B (B
            (B (V ⟨eb,rfl,rfl,hB⟩)))))))))
    ·
      by_cases hB:4*m+39+36*2^(a-2)+(a+b)
         <=2*(2^a*5^b*m)
      · simpa using ft ha hb cb an hB
      · exact c2 a b 1 m rfl an
         (B (B (B (B (B
          (V ⟨ha,hb,rfl,hB⟩))))))
 ·
  rcases 𝓙 a with rfl | ha
  ·
    by_cases e6:b=0/\m=1
    · obtain⟨rfl,rfl⟩:=e6
      simpa using d1 d0
    · push_neg at e6
      by_cases hB:8*b+44<=5^b*m*3^(v-2)
      · simpa using gE an d0 e4 hB
      · have g6:b≠0\/m≠1:=by
         by_cases ej:b=0
         ·exact B (e6 ej)
         ·exact V ej
        exact c2 0 b v m rfl an
         (B (B (V ⟨rfl,d0,e4,hB,g6⟩)))
  · rcases 𝓙 b with rfl | hb
    ·
      by_cases c0:11∣m\/101∣m
      · exact c2 a 0 v m rfl an
         (B (V ⟨ha,rfl,c0⟩))
      · push_neg at c0
        have e3:m.Coprime 11:=
         (((by norm_num:𝔉 11).coprime_iff_not_dvd).mpr
          c0.1).symm
        have ds:m.Coprime 101:=
         (((by norm_num:𝔉 101).coprime_iff_not_dvd).mpr
          c0.2).symm
        by_cases hB:4*a+6<=2^a*3^(v-2)*m
        ·simpa using fW ha cb d0 e4 an e3 ds hB
        ·exact c2 a 0 v m rfl an
          (B (B (B (B
           (V ⟨ha,rfl,d0,e4,hB⟩)))))
    ·
      by_cases hB:36*2^(a-2)
         <=2*(2^a*5^b*3^(v-2)*m)
      · simpa using fu ha hb cb d0 e4 an hB
      · exact c2 a b v m rfl an
         (B (B (B
          (V ⟨ha,hb,d0,e4,hB⟩))))
 ·
  rcases 𝓙 a with rfl | ha
  · rcases 𝓙 b with rfl | hb
    ·
      rcases eq_or_ne m 1 with rfl | en
      · have g2:2<=v:=by omega
        simpa using d1 g2
      · have g4:2<= m:=by omega
        simpa using d9 (b:=0) an e5 (V g4)
    ·
      have hm:2<= m\/m=1/\1<=b:=by
        rcases 𝓘 m 2 with h | h
        ·have en:m=1:=by omega
         exact B ⟨en,hb⟩
        ·exact V h
      simpa using d9 (b:=b) an e5 hm
  · rcases 𝓙 b with rfl | hb
    ·
      by_cases c0:11∣m\/101∣m
      · exact c2 a 0 v m rfl an
         (B (V ⟨ha,rfl,c0⟩))
      · push_neg at c0
        have e3:m.Coprime 11:=
         (((by norm_num:𝔉 11).coprime_iff_not_dvd).mpr
          c0.1).symm
        have ds:m.Coprime 101:=
         (((by norm_num:𝔉 101).coprime_iff_not_dvd).mpr
          c0.2).symm
        simpa using fp ha cb e5 an e3 ds
    ·
      simpa using fZ ha hb cb e5 an
variable {m:ℕ} [NeZero m]
variable {M:ℕ} [NeZero M]
end o
end A084017src
section A084017R2src
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
namespace o
open Finset List Nat BigOperators Pointwise
variable {M:ℕ} [NeZero M]
end o
namespace o
open Finset List Nat BigOperators Pointwise
end o
end A084017R2src
section SpecA084017src
end SpecA084017src
section PinnedTensrc
namespace bl
open Finset List Nat BigOperators Pointwise
open o
end bl
end PinnedTensrc
end OMA.au
theorem fj:OMA.aU.H4:=by
 intro n an hn
 exact OMA.au.o.eg n hn an
end
theorem jn:OMA.bc.H1:=
 OMA.aU.main ff fh fi fj
end
section
namespace OMA.aA
open OMA.S_oeis_a084017
private def eT:Array ℕ:=#[
 0,
 992000299,
 8999500000000059998,
 99999960000000000000006999999,
 889999999100000000000000000001999999988,
 5999999999950000000000000000000000000599999999995,
 89999999999994000000000000000000000000000000049999999999998,
 999999999999989600000000000000000000000000000000000006989999999999999,
 8889999999999999991000000000000000000000000000000000000000001999999999999999888,
 99999999999999999999000000000000000000000000000000000000000000000000099999999999999999999,
 99999999999999999999992000000000000000000000000000000000000000000000000000029999999999999999999999,
 9999999999999999999999992200000000000000000000000000000000000000000000000000000000022999999999999999999999999,
 88999999999999999999999999800000000000000000000000000000000000000000000000000000000000000000899999999999999999999999988]
private def cp (n:ℕ):Prop:=
 let P:=eT[n/10]!
 let l:=G 10 P
 let z:=tz n
 P≠0/\l.reverse=l/\l.length+z=n/\
  (P*10^z)%n=0/\l.sum%n=0
private instance (n:ℕ):Decidable (cp n):=by
 unfold cp
 infer_instance
private theorem f7:∀k:Fin 13,0<k.val->cp (10*k.val):=by
 decide+kernel
theorem dU (n:ℕ) (hn:0<n) (c2:n<128) (c0:10∣n):
  qualifies n:=by
 obtain⟨k,rfl⟩:=c0
 obtain⟨hP,an,hlen,hdiv,hsum⟩:=f7 ⟨k,by omega⟩ (by simp;omega)
 exact⟨_,_,hP,rfl,List.Palindrome.iff_reverse_eq.mpr an,hlen,
  M hdiv,M hsum⟩
end OMA.aA
namespace OMA.aA
open scoped BigOperators
def frame (outer inner:List ℕ):List ℕ:=
 outer++inner++outer.reverse
theorem cJ (outer inner:List ℕ) (hi:inner.Palindrome):
  (frame outer inner).Palindrome:=by
 apply List.Palindrome.of_reverse_eq
 simp[frame,hi.reverse_eq,Ð]
theorem bL (outer inner:List ℕ):
  (frame outer inner).length=2*outer.length+inner.length:=by
 simp[frame]
 omega
theorem cm (outer inner:List ℕ):
  (frame outer inner).sum=2*outer.sum+inner.sum:=by
 simp[frame]
 omega
theorem d5 (outer inner:List ℕ)
  (ho:∀x∈outer,x<10) (hi:∀x∈inner,x<10):
  ∀x∈frame outer inner,x<10:=by
 intro x hx
 simp only[frame,ò,ĺ]at hx
 rcases hx with(an | c0) | an
 ·exact ho x an
 ·exact hi x c0
 ·exact ho x an
theorem b4 (outer inner:List ℕ):
  H 10 (frame outer inner)=
    H 10 outer+10^outer.length*H 10 inner+
      10^(outer.length+inner.length)*H 10 outer.reverse:=by
 simp[frame,ð,pow_add]
 ring
def aS (v:Fin 9) (inner:List ℕ):List ℕ:=
 frame [v.val,8-v.val] inner
private theorem da (v:Fin 9) (inner:List ℕ):
  H 10 (aS v inner)=
    v.val+10*(8-v.val)+100*H 10 inner+
      (100*10^inner.length)*((8-v.val)+10*v.val):=by
 rw[aS,b4]
 simp only[m,ħ,ũ,ı,
  List.reverse_nil,List.nil_append,Ď,Þ,
  Nat.ofDigits_nil,mul_zero,add_zero]
 norm_num[pow_add]
private theorem g0 (v:Fin 9) (inner other:List ℕ) (delta:ℕ)
  (hlen:inner.length=other.length)
  (an:H 10 inner=H 10 other+delta):
  H 10 (aS v inner)=
    H 10 (aS 0 other)+100*delta+
      v.val*(9*(100*10^inner.length-1)):=by
 rw[da,da,an,←hlen]
 change v.val+10*(8-v.val)+100*(H 10 other+delta)+
    (100*10^inner.length)*((8-v.val)+10*v.val)=
  0+10*(8-0)+100*H 10 other+
    (100*10^inner.length)*((8-0)+10*0)+100*delta+
    v.val*(9*(100*10^inner.length-1))
 have hv:v.val<=8:=by omega
 have hpow:1<=100*10^inner.length:=ŗ (by positivity)
 zify [hv,hpow]
 ring
def c8 (an:Bool):List ℕ:=
 if an then[4]else[]
def aK (an:Bool):ℕ:=
 if an then 1 else 0
theorem dT (an:Bool):
  (c8 an).length=aK an:=by
 cases an<;>rfl
def ab (an:Bool):(r:ℕ)->(Fin r->Fin 9)->List ℕ
 | 0,_=>c8 an
 | r+1,v=>aS (v (ů r))
    (ab an r (fun j=>v j.castSucc))
theorem bj (an:Bool) (r:ℕ) (v:Fin r->Fin 9):
  (ab an r v).length=4*r+aK an:=by
 induction r with
 | zero=>simpa[ab]using dT an
 | succ r ih=>
  rw[ab,aS,bL,ih]
  simp
  omega
theorem iK (an:Bool) (r:ℕ) (v:Fin r->Fin 9):
  (ab an r v).sum=16*r+4*aK an:=by
 induction r with
 | zero=>cases an<;>rfl
 | succ r ih=>
  rw[ab,aS,cm,ih]
  simp only[c,ę,add_zero]
  have hv:=(v (ů r)).isLt
  omega
theorem f3 (an:Bool) (r:ℕ) (v:Fin r->Fin 9):
  (ab an r v).Palindrome:=by
 induction r with
 | zero=>
  cases an
  · exact List.Palindrome.nil
  · exact List.Palindrome.singleton 4
 | succ r ih=>exact cJ _ _ (ih _)
theorem gY (an:Bool) (r:ℕ) (v:Fin r->Fin 9):
  ∀x∈ab an r v,x<10:=by
 induction r with
 | zero=>cases an<;>simp[ab,c8]
 | succ r ih=>
  apply d5 _ _ _ (ih _)
  intro x hx
  simp only[Ē,Ļ,or_false]at hx
  rcases hx with rfl | rfl
  · exact(v (ů r)).isLt.trans (by decide)
  · omega
def bR (an:Bool):ℕ:=if an then 81 else 891
def bm (an:Bool) (j:ℕ):ℕ:=
 if an then
  ∑k∈A (3+4*j),10^k
 else
  ∑k∈A (1+2*j),100^k
private theorem f9 (an:Bool) (j:ℕ):
  9*(100*10^(4*j+aK an)-1)=
    bR an*bm an j:=by
 cases an
 ·change 9*(100*10^(4*j+0)-1)=
    891*∑k∈A (1+2*j),100^k
  have hpow:100*10^(4*j+0)=100^(1+2*j):=by
    rw[show(100:ℕ)=10^2 by decide,←pow_add,←pow_mul]
    congr 1
    omega
  rw[hpow,←geom_sum_mul_of_one_le (by decide:1<=(100:ℕ))]
  ring
 ·change 9*(100*10^(4*j+1)-1)=
    81*∑k∈A (3+4*j),10^k
  have hpow:100*10^(4*j+1)=10^(3+4*j):=by
    rw[show(100:ℕ)=10^2 by decide,←pow_add]
    congr 1
    omega
  rw[hpow,←geom_sum_mul_of_one_le (by decide:1<=(10:ℕ))]
  ring
def aC (an:Bool) (r:ℕ) (j:Fin r):ℕ:=
 100^(r-1-j.val)*bm an j.val
theorem ib (an:Bool) (r:ℕ) (v:Fin r->Fin 9):
  H 10 (ab an r v)=
    H 10 (ab an r (fun _=>0))+
      bR an*∑j:Fin r,(v j).val*aC an r j:=by
 induction r with
 | zero=>simp[ab]
 | succ r ih=>
  rw[ab,ab]
  rw[g0 _ _ _ _ (by simp[bj]) (ih _)]
  rw[bj,f9,Fin.sum_univ_castSucc]
  have hsum:
      (∑j:Fin r,(v j.castSucc).val*aC an (r+1) j.castSucc)=
        100*∑j:Fin r,(v j.castSucc).val*aC an r j:=by
    rw[Æ]
    apply W rfl
    intro j hj
    have ej:r+1-1-j.castSucc.val=(r-1-j.val)+1:=by
      change r+1-1-j.val=(r-1-j.val)+1
      have c0:=j.isLt
      omega
    unfold aC
    rw[ej,pow_succ]
    simp only[Fin.val_castSucc]
    ring
  rw[hsum]
  simp only[aC,Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
  ring
end OMA.aA
namespace OMA.aA
open OMA.S_oeis_a084017
private theorem fS (n:ℕ) (hn:0<n):
  ∃u:ℕ,0<u/\¬10∣u/\n=10^tz n*u:=by
 induction n using ľ with
 | h n ih=>
  by_cases c0:10∣n
  · have an:n%10=0:=Ù c0
    have cb:10*(n/10)=n:=by
      simpa only[an,zero_add]using Nat.mod_add_div n 10
    have d0:0<n/10:=by omega
    have c2:tz n=tz (n/10)+1:=by
      unfold tz
      rw[ñ (by decide) hn,an]
      simp
    obtain⟨u,hu,ds,heq⟩:=ih (n/10) (Nat.div_lt_self hn (by decide)) d0
    refine⟨u,hu,ds, ?_⟩
    rw[c2,pow_succ',mul_assoc,←heq,cb]
  · have an:n%10≠0:=fun h=>c0 (M h)
    have c2:tz n=0:=by
      unfold tz
      rw[ñ (by decide) hn]
      simp[an]
    exact⟨n,hn,c0,by simp[c2]⟩
private theorem gT (u:ℕ) (hu:0<u):
  ∃a b m:ℕ,0< m/\m.Coprime 10/\u=(2^a*5^b)*m:=by
 induction u using ľ with
 | h u ih=>
  by_cases h2:2∣u
  · obtain⟨w,hw⟩:=h2
    have c0:0<w:=by omega
    have c2:w<u:=by omega
    obtain⟨a,b,m,hm,an,h⟩:=ih w c2 c0
    refine⟨a+1,b,m,hm,an, ?_⟩
    rw[hw,h,pow_succ']
    ring
  by_cases h5:5∣u
  · obtain⟨w,hw⟩:=h5
    have c0:0<w:=by omega
    have c2:w<u:=by omega
    obtain⟨a,b,m,hm,an,h⟩:=ih w c2 c0
    refine⟨a,b+1,m,hm,an, ?_⟩
    rw[hw,h,pow_succ']
    ring
  refine⟨0,0,u,hu, ?_,by simp⟩
  have cb:=(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have d0:=((by decide:ć 5).coprime_iff_not_dvd.mpr h5).symm
  exact cb.mul_right d0
theorem ga (n:ℕ) (hn:0<n):
  ∃a b m:ℕ,0< m/\m.Coprime 10/\¬10∣2^a*5^b/\
    n=10^tz n*((2^a*5^b)*m):=by
 obtain⟨u,hu,c2,cb⟩:=fS n hn
 obtain⟨a,b,m,hm,c0,heq⟩:=gT u hu
 refine⟨a,b,m,hm,c0, ?_,cb.trans (congrArg (10^tz n* ·) heq)⟩
 exact fun an=>c2 (heq▸dvd_mul_of_dvd_left an m)
theorem g3 (r s:ℕ) (hs:s<=9*r):
  ∃l:List ℕ,l.length=r/\l.sum=s/\∀x∈l,x<10:=by
 induction r generalizing s with
 | zero=>
  have c2:s=0:=by omega
  exact⟨[],rfl,by simp[c2],by simp⟩
 | succ r ih=>
  let x:=min s 9
  have hx:x<10:=(min_le_right s 9).trans_lt (by decide)
  have cb:x<= s:=min_le_left s 9
  have c0:s-x<=9*r:=by
    dsimp [x]
    omega
  obtain⟨l,hl,hsum,an⟩:=ih (s-x) c0
  refine⟨x::l,by simp[hl], ?_, ?_⟩
  · simp only[c,hsum]
    omega
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact an y hy
private theorem gl (a b z:ℕ):
  2^(a+b+z)<=10^z*(2^a*5^b):=by
 rw[pow_add,pow_add]
 calc
  2^a*2^b*2^z=2^z*(2^a*2^b):=by ring
  _<=10^z*(2^a*5^b):=
    k (Ö (by decide) _) (À _ (Ö (by decide) _))
private theorem eG (e:ℕ) (he:7<=e):16*e<=2^e:=by
 induction e,he using j with
 | base=>decide
 | succ e he ih=>
  rw[pow_succ]
  omega
theorem fv (a b z m n:ℕ) (hn:128<=n) (hm:0< m)
  (an:n=10^z*((2^a*5^b)*m)):
  let L:=n-z
  let d:=a+b+1
  let R:=(L/2-(3*d+z))/2
  3*d+z<=L/2/\m-1<=16*(R/3):=by
 dsimp
 let e:=a+b+z
 have hpow:2^e*m<=n:=by
  rw[an,←mul_assoc]
  exact Ê m (gl a b z)
 have c0:1<=2^e:=S _ _ (by decide)
 have cb:m<=n:=
  (by simpa using Ê m c0:m<=2^e*m).trans hpow
 have he:16*e<=n:=by
  by_cases h:e<=8
  · omega
  exact(eG e (by omega)).trans
    ((by simpa using À (2^e) (ŗ hm):2^e<=2^e*m).trans hpow)
 by_cases h:e=0
 ·dsimp [e]at h
  omega
 ·have c2:2<=2^e:=by
    simpa using i (by decide:0<(2:ℕ)) (ē h)
  have d0:2*m<=n:=(Ê _ c2).trans hpow
  dsimp [e]at he
  omega
end OMA.aA
namespace OMA.aA
private theorem fR {q:ℕ} (hq:q∣81) (j:ℕ):
  (10:ZMod q)^j=1+9*(j:ZMod q):=by
 have an:(81:ZMod q)=0:=(s 81 q).mpr hq
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[pow_succ,ih,Nat.cast_succ]
  calc
    (1+9*(j:ZMod q))*10=
        1+9*((j:ZMod q)+1)+81*(j:ZMod q):=by ring
    _=_:=by rw[an,zero_mul,add_zero]
private theorem eJ {q:ℕ} (hq:q∣81) {l:List ℕ}
  (h:l.Palindrome):
  2*(↑(H (α:=ℕ) 10 l):ZMod q)=
    (2+9*((l.length:ZMod q)-1))*(l.sum:ZMod q):=by
 have an:(81:ZMod q)=0:=(s 81 q).mpr hq
 induction h with
 | nil=>simp
 | singleton x=>simp
 | @cons_concat x l hl ih=>
  change 2*(↑(H (α:=ℕ) 10 (frame [x] l)):ZMod q)=
    (2+9*(((frame [x] l).length:ZMod q)-1))*((frame [x] l).sum:ZMod q)
  rw[b4,bL,cm]
  simp only[m,ħ,ũ,pow_one,
    Í,Ĝ,c,ę,add_zero,
    a,E,Ī,u]
  rw[fR hq]
  simp only[a,Œ]
  have ht:
      2*((x:ZMod q)+10*(↑(H (α:=ℕ) 10 l):ZMod q)+
         (1+9*((1:ZMod q)+(l.length:ZMod q)))*(x:ZMod q))=
        10*(2*(↑(H (α:=ℕ) 10 l):ZMod q))+
         2*(x:ZMod q)*(2+9*((l.length:ZMod q)+1)):=by ring
  rw[ht,ih]
  have hz:
      (81:ZMod q)*((l.length:ZMod q)-1)*(l.sum:ZMod q)=0:=by simp[an]
  linear_combination hz
private theorem dM {l:List ℕ} (hp:l.Palindrome)
  (he:Even l.length):11∣H 10 l:=by
 have c2:(10:ZMod 11)=-1:=by decide
 have c0:(10:ZMod 11)^2=1:=by decide
 induction hp with
 | nil=>simp
 | singleton x=>simp at he
 | @cons_concat x l hl ih=>
  change Even (frame [x] l).length at he
  rw[bL]at he
  simp only[È]at he
  have an:Even l.length:=by
    obtain⟨k,hk⟩:=he
    exact⟨k-1,by omega⟩
  have hzero:(↑(H (α:=ℕ) 10 l):ZMod 11)=0:=
    (s _ _).mpr (ih an)
  apply(s _ _).mp
  change(↑(H (α:=ℕ) 10 (frame [x] l)):ZMod 11)=0
  rw[b4]
  simp only[È,pow_one,Í,Ĝ,
    a,E,Ī,u,hzero,mul_zero,add_zero]
  have cb:(10:ZMod 11)^l.length=1:=by
    obtain⟨k,hk⟩:=an
    rw[show l.length=2*k by omega,pow_mul,c0,one_pow]
  rw[pow_add,cb,pow_one,mul_one,c2]
  ring
private theorem di {l:List ℕ} (m:ℕ) (hp:l.Palindrome)
  (hsum:m∣l.sum):C m 81∣H 10 l:=by
 let g:=C m 81
 have hg:g∣81:=h _ _
 have hc:y g 2:=(by decide:y 81 2).coprime_dvd_left hg
 apply hc.dvd_of_dvd_mul_left
 apply(s _ _).mp
 have hs:(l.sum:ZMod g)=0:=
  (s _ _).mpr ((ô _ _).trans hsum)
 rw[E,u,eJ hg hp,hs,mul_zero]
theorem gw (m:ℕ) (an:Bool) {l:List ℕ} (hp:l.Palindrome)
  (hsum:m∣l.sum) (hlen:l.length%2=aK an):
  C m (bR an)∣H 10 l:=by
 cases an
 ·change C m 891∣ _
  have c2:=di m hp hsum
  have c0:Even l.length:=even_iff_two_dvd.mpr (M hlen)
  have cb:=dM hp c0
  let g:=C m 891
  have hg:g∣81*11:=h _ _
  change g∣ _
  rw[←(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x:=g)
    (by decide:y 81 11)).mpr hg]
  have ha:C g 81∣C m 81:=ģ
    ((ô g 81).trans (ô m 891)) (h g 81)
  have hc:=(by decide:y 81 11).gcd_both g g
  exact hc.mul_dvd_of_dvd_of_dvd (ha.trans c2) ((h g 11).trans cb)
 ·exact di m hp hsum
theorem fQ {m F P:ℕ} (hm:0< m)
  (hP:C m F∣P):
  ∃t:ZMod (m/C m F),
    ∀D:ℕ,(D:ZMod (m/C m F))=t->m∣P+F*D:=by
 let g:=C m F
 let M:=m/g
 let f:=F/g
 let p:=P/g
 have an:y f M:=
  (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left F hm)).symm
 have c2:g*M=m:=Û (ô m F)
 have c0:g*f=F:=Û (h m F)
 have cb:g*p=P:=Û hP
 let u:(ZMod M)ˣ:=ZMod.unitOfCoprime f an
 have hu:(u:ZMod M)=f:=ZMod.coe_unitOfCoprime f an
 refine⟨-(p:ZMod M)*↑u⁻¹, ?_⟩
 intro D hD
 change(D:ZMod M)=-(p:ZMod M)*↑u⁻¹ at hD
 have hzero:((p+f*D:ℕ):ZMod M)=0:=by
  push_cast
  rw[hD,←hu,mul_left_comm,Units.mul_inv,mul_one,add_neg_cancel]
 obtain⟨w,hw⟩:=(s (p+f*D) M).mp hzero
 refine⟨w, ?_⟩
 calc
  P+F*D=g*(p+f*D):=by rw[mul_add,←mul_assoc,c0,cb]
  _=m*w:=by rw[hw,←mul_assoc,c2]
end OMA.aA
namespace OMA.aA
open OMA.S_oeis_a084017
open scoped BigOperators
def cX:Prop:=
 ∀base start step R p:ℕ,p.Prime->p≠2->(¬p∣base)->Odd start->
  (step=2\/step=4)->
  2*(R/3)<=((Ò:D (Fin R)).filter (fun i=>
    (∑k∈A (start+step*i.val),base^k)%p≠0)).card
def gW:Prop:=
 ∀(R M:ℕ),0<M->∀(a:Fin R->ℕ),
  (∀d:ℕ,d∣M->1<d->
    d-1<=8*((Ò:D (Fin R)).filter (fun i=>a i%d≠0)).card)->
  ∀t:ZMod M,∃c:Fin R->Fin 9,
    (∑i:Fin R,((c i:ℕ):ZMod M)*(a i:ZMod M))=t
private theorem f4 (l:List ℕ) (h:∀x∈l,x<10):
  l.sum<=9*l.length:=by
 induction l with
 | nil=>simp
 | cons x l ih=>
  have hx:=h x (by simp)
  have ht:=ih (fun y hy=>h y (by simp[hy]))
  simp only[c,m]
  omega
private theorem er (a b:ℕ) (c2:¬10∣2^a*5^b):
  ∃first tail,first≠0/\(first::tail:List ℕ).length=a+b+1/\
    H 10 (first::tail)=2^a*5^b/\
    ∀x∈(first::tail:List ℕ),x<10:=by
 let B:=2^a*5^b
 let d:=a+b+1
 have hB:0<B:=by positivity
 have cb:B<10^d:=by
  calc
    B<=10^a*10^b:=k
      (Ö (by decide) _) (Ö (by decide) _)
    _=10^(a+b):=(pow_add _ _ _).symm
    _<10^d:=Nat.pow_lt_pow_right (by decide) (by omega)
 let l:=Ġ 10 d B
 have hlen:l.length=d:=Nat.length_digitsAppend (by decide) _ cb
 have d0:H 10 l=B:=by
  change H 10 (Ġ 10 d B)=B
  rw[Ġ,ë,Ć]
 have c0:∀x∈l,x<10:=fun x hx=>
  Nat.lt_of_mem_digitsAppend (by decide) _ _ hx
 let tail:=G 10 (B/10)++Q (d-(G 10 B).length) 0
 have an:l=B%10::tail:=by
  unfold l tail Ġ
  conv_lhs=>lhs;rw[ñ (by decide) hB]
  rfl
 exact⟨B%10,tail,fun h=>c2 (M h),
  an▸hlen,an▸d0,an▸c0⟩
private theorem dP (d0:cX)
  (c0:Bool) {R p d outerLength:ℕ} (hp:p.Prime)
  (an:¬p∣10) (hd:p∣d):
  2*(R/3)<=((Ò:D (Fin R)).filter fun i=>
    (10^outerLength*aC c0 R i)%d≠0).card:=by
 have e3:p≠2:=by
  rintro rfl
  exact an (by decide)
 have ds:¬p∣100:=fun h=>an (hp.dvd_of_dvd_pow (n:=2) h)
 have hg:2*(R/3)<=((Ò:D (Fin R)).filter (fun i=>
    bm c0 i.val%p≠0)).card:=by
  cases c0
  · simpa only[bm,Bool.false_eq_true,↓reduceIte]using
      d0 100 1 2 R p hp e3 ds (by decide) (V rfl)
  · simpa only[bm,↓reduceIte]using
      d0 10 3 4 R p hp e3 an (by decide) (B rfl)
 apply hg.trans (ï ?_)
 intro i hi
 have e4:=(Finset.mem_filter.mp hi).2
 refine Finset.mem_filter.mpr ⟨û _, ?_⟩
 intro hzero
 have h:=hd.trans (M hzero)
 rw[aC]at h
 rcases hp.dvd_mul.mp h with cb | c2
 ·exact an (hp.dvd_of_dvd_pow cb)
 ·rcases hp.dvd_mul.mp c2 with cb | c2
  · exact ds (hp.dvd_of_dvd_pow cb)
  · exact e4 (Ù c2)
private theorem dO (outer inner an:List ℕ) (F D:ℕ)
  (hlen:inner.length=an.length)
  (h:H 10 inner=H 10 an+F*D):
  H 10 (frame outer inner)=
    H 10 (frame outer an)+F*(10^outer.length*D):=by
 rw[b4,b4,h,hlen]
 ring
private theorem el {first:ℕ} {tail inner:List ℕ} (an:first≠0):
  ∀h:frame (first::tail) inner≠[],
    (frame (first::tail) inner).getLast h≠0:=by
 have c0:frame (first::tail) inner=
    ((first::tail)++inner++tail.reverse)++[first]:=by
  simp[frame,Ð]
 simp only[c0,List.getLast_append_singleton,ne_eq]
 exact fun _=>an
theorem du (h7:cX) (cover:gW)
  (n:ℕ) (hn:128<=n):qualifies n:=by
 obtain⟨a,b,m,hm,g5,hS,hf⟩:=ga n (by omega)
 let z:=tz n
 let B:=2^a*5^b
 let L:=n-z
 let d:=a+b+1
 let c0:=2*d+z
 let R:=(L/2-(3*d+z))/2
 let extra:=(L/2-(3*d+z))%2
 let an:=decide (L%2=1)
 have e5:aK an=L%2:=by
  by_cases h:L%2=1
  · simp[an,aK,h]
  · simp[an,aK,h]
    omega
 have hf':n=10^z*(B*m):=hf
 have hh:m∣n:=by
  rw[hf']
  exact dvd_mul_of_dvd_right (dvd_mul_left m B) _
 obtain⟨hT,hB⟩:=fv a b z m n hn hm hf'
 have hF:3*d+z<=L/2:=hT
 have hr:m-1<=16*(R/3):=hB
 obtain⟨first,tail,hE,hN,hR,ho⟩:=er a b hS
 let initial:=first::tail
 have e3:initial.length=d:=hN
 have h8:H 10 initial=B:=hR
 have g2:∀x∈initial,x<10:=ho
 have h9:=f4 initial g2
 rw[e3]at h9
 let cb:=4*c0+2*z+4*d-initial.sum
 have h6:cb<=9*c0:=by
  dsimp [cb,c0]
  omega
 obtain⟨d0,hz,hA,h4⟩:=
  g3 c0 cb h6
 let outer:=initial++d0++Q extra 4
 have g1:outer.length=d+c0+extra:=by
  simp[outer,e3,hz,Ť]
 have hu:outer.sum=4*(d+c0+extra)+2*z:=by
  simp only[outer,Á,â,hA]
  dsimp [cb,c0]
  omega
 have g7:∀x∈outer,x<10:=by
  intro x hx
  simp only[outer,ò]at hx
  rcases hx with(h | h) | h
  · exact g2 x h
  · exact h4 x h
  · obtain⟨_,rfl⟩:=List.mem_replicate.mp h
    decide
 let word (v:Fin R->Fin 9):=frame outer (ab an R v)
 have e4 (v:Fin R->Fin 9):(word v).length=L:=by
  change(frame outer (ab an R v)).length=L
  rw[bL,bj,e5,g1]
  dsimp [L,c0,R,extra]at*
  omega
 have en (v:Fin R->Fin 9):(word v).sum=4*n:=by
  change(frame outer (ab an R v)).sum=4*n
  rw[cm,iK,e5,hu]
  dsimp [L,c0,R,extra]at*
  omega
 have ej (v:Fin R->Fin 9):(word v).Palindrome:=
  cJ _ _ (f3 _ _ _)
 let F:=bR an
 let P0:=H 10 (word (fun _=>0))
 have iz:C m F∣P0:=by
  apply gw m an (ej _)
  · rw[en]
    exact dvd_mul_of_dvd_right hh _
  · rw[e4,e5]
 let M:=m/C m F
 have g4:M∣m:=Nat.div_dvd_of_dvd (ô m F)
 have hK:0<M:=Nat.pos_of_dvd_of_pos g4 hm
 let c2 (i:Fin R):=10^outer.length*aC an R i
 have hC (q:ℕ) (jv:q∣M) (hq:1<q):
    q-1<=8*((Ò:D (Fin R)).filter
      (fun i=>c2 i%q≠0)).card:=by
  obtain⟨p,hp,hpq⟩:=Nat.exists_prime_and_dvd (by omega:q≠1)
  have g6:q∣m:=jv.trans g4
  have ju:p∣m:=hpq.trans g6
  have hV:¬p∣10:=by
    intro hd
    have he:=ģ ju hd
    rw[g5.gcd_eq_one]at he
    exact hp.not_dvd_one he
  have hl:=dP h7 an
    (R:=R) (outerLength:=outer.length) hp hV hpq
  have hX:=é hm g6
  calc
    q-1<= m-1:=Nat.sub_le_sub_right hX 1
    _<=16*(R/3):=hr
    _=8*(2*(R/3)):=by ring
    _<=_:=À 8 hl
 obtain⟨t,ht⟩:=fQ hm iz
 obtain⟨v,hv⟩:=cover R M hK c2 hC t
 let P:=H 10 (word v)
 have jr:P=P0+F*∑i:Fin R,(v i).val*c2 i:=by
  have ha:=dO outer (ab an R v)
    (ab an R (fun _=>0)) F
    (∑i:Fin R,(v i).val*aC an R i)
    (by rw[bj,bj]) (ib an R v)
  change P=P0+F*_ at ha
  have hsum:10^outer.length*(∑i:Fin R,(v i).val*aC an R i)=
      ∑i:Fin R,(v i).val*c2 i:=by
    rw[Æ]
    apply W rfl
    intro i hi
    dsimp [c2]
    ring
  rw[ha,hsum]
 have jt:m∣P:=by
  rw[jr]
  apply ht
  push_cast
  exact hv
 have e6:B∣10^d:=by
  rw[show(10:ℕ)=2*5 by decide,mul_pow]
  exact Ħ (ń _ (by dsimp [d];omega))
    (ń _ (by dsimp [d];omega))
 have eb:B∣10^outer.length:=
  e6.trans (ń _ (by rw[g1];omega))
 have h5:B∣H 10 outer:=by
  unfold outer
  rw[Ð,ð,h8,e3]
  exact dvd_add dvd_rfl (dvd_mul_of_dvd_left e6 _)
 have ih:B∣P:=by
  change B∣H 10 (frame outer (ab an R v))
  rw[b4,pow_add]
  exact dvd_add (dvd_add h5 (dvd_mul_of_dvd_left eb _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left eb _) _)
 have hU:B.Coprime m:=(g5.symm.pow_left d).coprime_dvd_left e6
 have iv:n∣P*10^z:=by
  rw[hf',mul_comm P]
  exact í _ (hU.mul_dvd_of_dvd_of_dvd ih jt)
 have h3:outer=first::(tail++d0++Q extra 4):=by
  simp[outer,initial,Ð]
 have hlast:∀h:word v≠[],(word v).getLast h≠0:=by
  have hM:word v=frame (first::(tail++d0++Q extra 4))
      (ab an R v):=by
    change frame outer _=_
    rw[h3]
  simpa only[hM]using
    (el (tail:=tail++d0++Q extra 4)
      (inner:=ab an R v) hE)
 have ds:G 10 P=word v:=
  ą 10 (by decide) _ (d5 _ _ g7 (gY _ _ _)) hlast
 have hP:P≠0:=by
  intro hzero
  have h0:(word v).length=0:=by rw[←ds,hzero];simp
  rw[e4]at h0
  dsimp [d]at hF
  omega
 refine⟨P,z,hP,rfl, ?_, ?_,iv, ?_⟩
 ·rw[ds]
  exact ej v
 ·rw[ds,e4]
  dsimp [L]
  exact Ã (by omega)
 ·rw[ds,en]
  exact dvd_mul_left n 4
end OMA.aA
namespace cM
open scoped BigOperators
private def br (base n:ℕ):ℕ:=
 ∑k∈A n,base^k
private theorem dj (base n p:ℕ):
  (br base n:ZMod p)=∑k∈A n,(base:ZMod p)^k:=by
 simp[br]
private theorem gS (step an:ℕ) (ht:step=2\/step=4)
  (c0:1<=an) (hg':an<=2):step*an∣8:=by
 rcases ht with rfl | rfl<;>interval_cases an<;>decide
private theorem iG {start step:ℕ} (hs:Odd start) (ht:step=2\/step=4)
  (i:ℕ):Odd (start+step*i):=by
 obtain⟨k,hk⟩:=hs
 rcases ht with rfl | rfl
 ·exact⟨k+i,by omega⟩
 ·exact⟨k+2*i,by omega⟩
private theorem ee {base start step p i j:ℕ} (hp:p.Prime) (e5:p≠2)
  (hs:Odd start) (ht:step=2\/step=4)
  (hij:i<j) (eb:j<= i+2)
  (hi:br base (start+step*i)%p=0)
  (hj:br base (start+step*j)%p=0):False:=by
 let m:=start+step*i
 let an:=j-i
 let k:=step*an
 let r:ZMod p:=base
 have hsum:m+k=start+step*j:=by
  dsimp [m,k,an]
  rw[Nat.mul_sub_left_distrib]
  have hle:=À step (Ŗ hij)
  omega
 have hk:k∣8:=gS step an ht (by dsimp [an];omega) (by dsimp [an];omega)
 have c2:p.Coprime (2^3):=(Nat.coprime_two_right.mpr (hp.odd_of_ne_two e5)).pow_right 3
 have iz:(∑l∈A m,r^l)=0:=by
  rw[←dj]
  exact(s _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hi)
 have jz:(∑l∈A (m+k),r^l)=0:=by
  rw[hsum,←dj]
  exact(s _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hj)
 by_cases hr:r=1
 ·have hm:(m:ZMod p)=0:=by simpa[hr]using iz
  have c0:((m+k:ℕ):ZMod p)=0:=by simpa[hr]using jz
  have e4:(k:ZMod p)=0:=by simpa[a,hm]using c0
  have e6:p∣k:=(s _ _).mp e4
  exact hp.ne_one (ĭ c2 (dvd_refl _) (dvd_trans e6 hk))
 ·have hm:r^m=1:=by
    have h:=geom_sum_mul r m
    rw[iz,zero_mul]at h
    exact sub_eq_zero.mp h.symm
  have c0:r^(m+k)=1:=by
    have h:=geom_sum_mul r (m+k)
    rw[jz,zero_mul]at h
    exact sub_eq_zero.mp h.symm
  have e3:r^k=1:=by rwa[pow_add,hm,one_mul]at c0
  have ds:orderOf r∣m:=orderOf_dvd_of_pow_eq_one hm
  have d0:orderOf r∣2^3:=dvd_trans (orderOf_dvd_of_pow_eq_one e3) hk
  have cb:m.Coprime (2^3):=
    (Nat.coprime_two_right.mpr (iG hs ht i)).pow_right 3
  exact hr (orderOf_eq_one_iff.mp (ĭ cb ds d0))
theorem dA (base start step R p:ℕ) (hp:p.Prime) (e3:p≠2)
  (_hpBase:¬p∣base) (hs:Odd start) (ht:step=2\/step=4):
  2*(R/3)<=((Ò:D (Fin R)).filter
    (fun i=>(∑k∈A (start+step*i.val),base^k)%p≠0)).card:=by
 let good (i:ℕ):=br base (start+step*i)%p≠0
 have c2:∀a b,a<b->b<=a+2->¬good a-> good b:=by
  intro a b hab hd ha hb
  exact ee hp e3 hs ht hab hd (not_not.mp ha) hb
 let select (i:ℕ) (j:ℕ):=
  if j=0 then(if good i then 0 else 1)
  else if good i/\good (i+1)then 1 else 2
 have c0 (i:ℕ) (j:Fin 2):select i j<3/\good (i+select i j):=by
  rcases j with⟨j,hj⟩
  interval_cases j
  · by_cases hi:good i
    · simp[select,hi]
    · have h:=c2 i (i+1) (by omega) (by omega) hi
      simp[select,hi,h]
  · by_cases hi:good i
    · by_cases an:good (i+1)
      · simp[select,hi,an]
      · have h:=c2 (i+1) (i+2) (by omega) (by omega) an
        simp[select,hi,an,h]
    · have h:=c2 i (i+2) (by omega) (by omega) hi
      simp[select,hi,h]
 have cb (i:ℕ):select i 0<select i 1:=by
  by_cases hi:good i
  · by_cases an:good (i+1)<;>simp[select,hi,an]
  · simp[select,hi]
 let f (a:Fin (R/3)×Fin 2):Fin R:=
  ⟨3*a.1.val+select (3*a.1.val) a.2.val,
    by have:=a.1.isLt;have:=(c0 (3*a.1.val) a.2).1;omega⟩
 have hf (a:Fin (R/3)×Fin 2):good (f a).val:=
  (c0 (3*a.1.val) a.2).2
 let target:=(Ò:D (Fin R)).filter (fun i=>good i.val)
 let f' (a:Fin (R/3)×Fin 2):{b//b∈target}:=
  ⟨f a,Finset.mem_filter.mpr ⟨û _,hf a⟩⟩
 have hinj:Ő f':=by
  rintro⟨i,j⟩ ⟨i',j'⟩ he
  have d0:=congrArg (fun b:{b//b∈target}=>b.val.val) he
  change 3*i.val+select (3*i.val) j.val=3*i'.val+select (3*i'.val) j'.val at d0
  have h₁:=(c0 (3*i.val) j).1
  have h₂:=(c0 (3*i'.val) j').1
  have e6:i=i':=Ÿ (by omega)
  subst i'
  have e4:select (3*i.val) j.val=select (3*i.val) j'.val:=by omega
  have ej:j=j':=by
    by_contra ds
    have e5:j.val≠j'.val:=fun q=>ds (Ÿ q)
    have en:=cb (3*i.val)
    have hj:=j.isLt
    have eb:=j'.isLt
    interval_cases j.val<;>interval_cases j'.val<;>omega
  subst j'
  rfl
 have h:=š f' hinj
 rw[ų]at h
 change 2*(R/3)<=target.card
 simpa only[ű,Ŵ,Ũ]using h
end cM
open scoped BigOperators
namespace d4
private def step {A:Type*} [AddCommGroup A] [DecidableEq A]
  (b:A) (s:D A):D A:=
 s∪s.image (fun x=>x+b)
private def ah {A:Type*} [AddCommGroup A] [DecidableEq A]
  (b:A):ℕ->D A->D A
 | 0,s=>s
 | k+1,s=>step b (ah b k s)
private def ak {A:Type*} [AddCommGroup A] [DecidableEq A]:
  (R:ℕ)->(Fin R->A)->D A
 | 0,_=>{0}
 | R+1,a=>ah (a 0) 8 (ak R (fun i=>a i.succ))
private def periods {A:Type*} [AddCommGroup A] (s:D A):AddSubgroup A where
 carrier:={d | ∀x:A,x+d∈s↔x∈s}
 zero_mem':=fun x=>by simp
 add_mem':=by
  intro a b ha hb x
  change(∀x:A,x+a∈s↔x∈s)at ha
  change(∀x:A,x+b∈s↔x∈s)at hb
  change x+(a+b)∈s↔x∈s
  rw[←add_assoc,hb,ha]
 neg_mem':=by
  intro a ha x
  change(∀x:A,x+a∈s↔x∈s)at ha
  change x+-a∈s↔x∈s
  simpa[add_assoc]using(ha (x+-a)).symm
private lemma dc {A:Type*} [AddCommGroup A] [DecidableEq A]
  {s:D A} {d:A} (hd:d∈periods s) (b:A):
  d∈periods (step b s):=by
 change(∀x:A,x+d∈s↔x∈s)at hd
 change∀x:A,x+d∈step b s↔x∈step b s
 intro x
 simp only[step,Finset.mem_union,ķ]
 constructor
 ·rintro(hx |⟨y,hy,he⟩)
  · exact V ((hd x).mp hx)
  · refine B ⟨y-d,(hd (y-d)).mp (by simpa using hy), ?_⟩
    calc
      y-d+b=(y+b)-d:=by abel
      _=x:=by rw[he];abel
 ·rintro(hx |⟨y,hy,he⟩)
  · exact V ((hd x).mpr hx)
  · refine B ⟨y+d,(hd y).mpr hy, ?_⟩
    calc
      y+d+b=(y+b)+d:=by abel
      _=x+d:=by rw[he]
private lemma gq {A:Type*} [AddCommGroup A] [DecidableEq A]
  {s:D A} {d:A} (hd:d∈periods s) (b:A) (k:ℕ):
  d∈periods (ah b k s):=by
 induction k with
 | zero=>exact hd
 | succ k ih=>exact dc ih b
private lemma iB {A:Type*} [AddCommGroup A] [DecidableEq A]
  (s:D A) (b:A):s.card<=(step b s).card:=
 ï Ķ
private lemma eP {A:Type*} [AddCommGroup A] [DecidableEq A]
  (s:D A) (b:A) (hb:b∉periods s):s.card<(step b s).card:=by
 by_contra h
 have he:step b s=s:=
  (å Ķ (Ŝ h)).symm
 have c2:s.image (fun x=>x+b)⊆s:=by
  intro x hx
  have an:x∈step b s:=Finset.mem_union.mpr (B hx)
  rwa[he]at an
 have c0:s.image (fun x=>x+b)=s:=by
  have hinj:Ő (fun x:A=>x+b):=fun _ _ cb=>add_right_cancel cb
  apply å c2
  rw[ğ s hinj]
 apply hb
 change∀x:A,x+b∈s↔x∈s
 intro x
 constructor
 ·intro hx
  rw[←c0]at hx
  obtain⟨y,hy,he⟩:=Finset.mem_image.mp hx
  rwa[add_right_cancel he]at hy
 ·intro hx
  have an:x+b∈s.image (fun x=>x+b):=Finset.mem_image.mpr ⟨x,hx,rfl⟩
  rwa[c0]at an
private lemma gX {A:Type*} [AddCommGroup A] [DecidableEq A]
  (s:D A) (b:A) (k:ℕ)
  (h:∀d∈periods (ah b k s),d=0):
  s.card+(if b=0 then 0 else k)<=(ah b k s).card:=by
 induction k with
 | zero=>simp[ah]
 | succ k ih=>
  have hp:∀d∈periods (ah b k s),d=0:=
    fun d hd=>h d (dc hd b)
  have hrec:=ih hp
  by_cases hb:b=0
  · have hs:=iB (ah b k s) b
    simp only[hb,if_true,ah]at hrec hs⊢
    omega
  · have hs:=eP (ah b k s) b (fun an=>hb (hp b an))
    simp only[hb,if_false,ah]at hrec⊢
    omega
private lemma iC {A:Type*} [AddCommGroup A] [DecidableEq A]
  (R:ℕ) (a:Fin R->A) (h:∀d∈periods (ak R a),d=0):
  1+8*(∑i:Fin R,if a i≠0 then 1 else 0)<=(ak R a).card:=by
 induction R with
 | zero=>simp[ak]
 | succ R ih=>
  let s:=ak R (fun i:Fin R=>a i.succ)
  have an:∀d∈periods s,d=0:=
    fun d hd=>h d (gq hd (a 0) 8)
  have hrec:=ih (fun i:Fin R=>a i.succ) an
  have c0:=gX s (a 0) 8 h
  rw[Ř]
  change _<=(ah (a 0) 8 s).card
  change 1+8*(∑i:Fin R,if a i.succ≠0 then 1 else 0)<= s.card at hrec
  by_cases hb:a 0=0<;>simp only[hb,ne_eq,not_true_eq_false,not_false_eq_true,
    if_true,if_false]at c0 hrec⊢<;>omega
private lemma ig {A B:Type*} [AddCommGroup A] [AddCommGroup B]
  [DecidableEq A] [DecidableEq B] (f:A→+B) (b:A) (s:D A):
  (step b s).image f=step (f b) (s.image f):=by
 simp only[step,Finset.image_union,Finset.image_image,Ų,map_add]
private lemma gG {A B:Type*} [AddCommGroup A] [AddCommGroup B]
  [DecidableEq A] [DecidableEq B] (f:A→+B) (b:A) (s:D A) (k:ℕ):
  (ah b k s).image f=ah (f b) k (s.image f):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw[ah,ah,ig,ih]
private lemma ij {A B:Type*} [AddCommGroup A] [AddCommGroup B]
  [DecidableEq A] [DecidableEq B] (f:A→+B) (R:ℕ) (a:Fin R->A):
  (ak R a).image f=ak R (fun i=>f (a i)):=by
 induction R with
 | zero=>simp[ak]
 | succ R ih=>rw[ak,ak,gG,ih]
private lemma cx {A:Type*} [AddCommGroup A] [DecidableEq A]
  (s:D A) [DecidableEq (A⧸periods s)] (x:A):
  ã (periods s) x∈s.image (ã (periods s))↔x∈s:=by
 constructor
 ·intro hx
  obtain⟨y,hy,hq⟩:=Finset.mem_image.mp hx
  have hp:x-y∈periods s:=QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
  change∀z:A,z+(x-y)∈s↔z∈s at hp
  have an:y+(x-y)=x:=by abel
  exact an▸(hp y).mpr hy
 ·intro hx
  exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
private lemma et {A:Type*} [AddCommGroup A] [DecidableEq A]
  (s:D A) [DecidableEq (A⧸periods s)]:
  ∀d∈periods (s.image (ã (periods s))),d=0:=by
 intro d hd
 obtain⟨y,rfl⟩:=ĝ (periods s) d
 have hy:y∈periods s:=by
  change∀x:A,x+y∈s↔x∈s
  intro x
  change∀e,e+ã (periods s) y∈
    s.image (ã (periods s))↔
    e∈s.image (ã (periods s))at hd
  simpa only[←map_add,cx]using
    hd (ã (periods s) x)
 exact(Ţ y).mpr hy
private lemma ip {A:Type*} [AddCommGroup A] [DecidableEq A]
  (s:D A) (b:A) (k:ℕ) {x:A} (hx:x∈ah b k s):
  ∃j≤k,∃y∈s,x=y+j•b:=by
 induction k generalizing x with
 | zero=>exact⟨0,le_rfl,x,hx,by simp⟩
 | succ k ih=>
  change x∈step b (ah b k s)at hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain⟨j,hj,y,hy,rfl⟩:=ih hx
    exact⟨j,hj.trans (ŝ _),y,hy,rfl⟩
  · obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain⟨j,hj,y,hy,rfl⟩:=ih hz
    exact⟨j+1,Nat.succ_le_succ hj,y,hy,by rw[succ_nsmul,add_assoc]⟩
private lemma iM {A:Type*} [AddCommGroup A] [DecidableEq A]
  (R:ℕ) (a:Fin R->A) {x:A} (hx:x∈ak R a):
  ∃c:Fin R->Fin 9,(∑i:Fin R,(c i:ℕ)•a i)=x:=by
 induction R generalizing x with
 | zero=>
  have an:x=0:=Finset.mem_singleton.mp hx
  subst x
  exact⟨Fin.elim0,by simp⟩
 | succ R ih=>
  obtain⟨j,hj,y,hy,rfl⟩:=
    ip (ak R (fun i:Fin R=>a i.succ)) (a 0) 8 hx
  obtain⟨c,hc⟩:=ih _ hy
  refine⟨Fin.cons ⟨j,by omega⟩ c, ?_⟩
  rw[Ř,add_comm]
  simp only[Fin.cons_zero,Fin.cons_succ,Fin.val_mk,hc]
theorem eC (M:ℕ) [NeZero M] {R:ℕ} (a:Fin R->ℕ)
  (h:∀d:ℕ,d∣M->1<d->
    d-1<=8*((Ò:D (Fin R)).filter (fun i=>a i%d≠0)).card)
  (t:ZMod M):
  ∃c:Fin R->Fin 9,
    (∑i:Fin R,((c i:ℕ):ZMod M)*(a i:ZMod M))=t:=by
 classical
 let s:=ak R (fun i=>(a i:ZMod M))
 let H:=periods s
 let Q:=ZMod M⧸H
 let q:ZMod M→+Q:=ã H
 let:Fintype Q:=ŵ Q
 let d:=addOrderOf (q 1)
 have an (n:ℕ):n•q 1=q (n:ZMod M):=by
  rw[←map_nsmul,nsmul_eq_mul,mul_one]
 have hdiv (n:ℕ):d∣n↔q (n:ZMod M)=0:=by
  rw[←an]
  exact addOrderOf_dvd_iff_nsmul_eq_zero
 have d0:d∣M:=(hdiv M).mpr (by rw[ß,map_zero])
 have ds:d=Ź Q:=by
  rw[←Nat.card_eq_fintype_card]
  apply addOrderOf_eq_card_of_forall_mem_zmultiples
  intro x
  obtain⟨y,rfl⟩:=ĝ H x
  refine⟨(y.val:ℤ), ?_⟩
  change(y.val:ℤ)•q 1=q y
  rw[natCast_zsmul,an,ZMod.natCast_zmod_val]
 have cb (i:Fin R):(q (a i:ZMod M)≠0)↔a i%d≠0:=by
  change¬(q (a i:ZMod M)=0)↔¬(a i%d=0)
  rw[←hdiv,Nat.dvd_iff_mod_eq_zero]
 have hs:s.image q=ak R (fun i=>q (a i:ZMod M)):=
  ij q R _
 have c0:∀e∈periods (ak R (fun i=>q (a i:ZMod M))),e=0:=by
  rw[←hs]
  exact et s
 have e4:1+8*((Ò:D (Fin R)).filter (fun i=>a i%d≠0)).card<=
    (ak R (fun i=>q (a i:ZMod M))).card:=by
  simpa only[cb,Finset.sum_boole,Ŭ]using
    iC R (fun i=>q (a i:ZMod M)) c0
 have e5:d<=(s.image q).card:=by
  rw[hs]
  by_cases hd:1<d
  · have e3:=h d d0 hd
    omega
  · omega
 have c2:s.image q=Ò:=
  å (Finset.subset_univ _) (by simpa only[ĸ,←ds])
 have ht:t∈s:=(cx s t).mp (by
  change q t∈s.image q
  rw[c2]
  exact û _)
 simpa only[nsmul_eq_mul]using iM R (fun i=>(a i:ZMod M)) ht
end d4
theorem jo:OMA.bc.H2:=by
 intro n hn _
 by_cases an:n<128
 ·exact OMA.aA.dU n (by omega) an ‹_›
 ·refine OMA.aA.du
    cM.dA ?_ n (Ŝ an)
  intro R M hM a h t
  let:NeZero M:=⟨Nat.ne_of_gt hM⟩
  exact d4.eC M a h t
end
theorem OMA.solution:type_of%@OMA.S_oeis_a084017.main:=
 OMA.bc.main jn jo
