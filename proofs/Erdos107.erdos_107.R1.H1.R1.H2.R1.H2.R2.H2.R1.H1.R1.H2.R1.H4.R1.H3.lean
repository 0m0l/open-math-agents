import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
section
namespace OMA.aG
open OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1
def H1:Prop:= ∀g:Fin 16->Fin 16->Fin 16->Bool,
 let ab:Prop:= ∀a b c d,a<b->b<c->c<d->(g a b c=g a b d/\g a b d=g a c d)\/(g a b c=g a b d/\g a c d=g b c d)\/(g a b d=g a c d/\g a c d=g b c d)
 let mono (t:Bool) (n:Nat):Prop:= ∃S:Finset (Fin 16),S.card=n/\ ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c-> g a b c=t
 let chain (S:Finset (Fin 16)) (t:Bool):Prop:=
  ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c->(∀x∈S,a<x->x<c->x=b)-> g a b c=t
 let joined (n m:Nat):Prop:= ∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\chain A false/\chain B true/\A.card=n/\B.card=m
 ab-> ¬mono true 5->mono false 5-> ¬mono false 6->(g 6 7 8=false/\g 7 8 9=false)->(g 5 6 7=true/\g 8 9 10=true/\g 3 4 5=false/\g 10 11 12=false)->(g 5 6 8=true/\g 7 9 10=true)->(g 4 5 7=true/\g 8 10 11=true)->(g 5 6 9=false/\g 6 9 10=false)->joined 4 4\/joined 5 3
def H2:Prop:= ∀g:Fin 16->Fin 16->Fin 16->Bool,
 let ab:Prop:= ∀a b c d,a<b->b<c->c<d->(g a b c=g a b d/\g a b d=g a c d)\/(g a b c=g a b d/\g a c d=g b c d)\/(g a b d=g a c d/\g a c d=g b c d)
 let mono (t:Bool) (n:Nat):Prop:= ∃S:Finset (Fin 16),S.card=n/\ ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c-> g a b c=t
 let chain (S:Finset (Fin 16)) (t:Bool):Prop:=
  ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c->(∀x∈S,a<x->x<c->x=b)-> g a b c=t
 let joined (n m:Nat):Prop:= ∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\chain A false/\chain B true/\A.card=n/\B.card=m
 ab-> ¬mono true 5->mono false 5-> ¬mono false 6->(g 6 7 8=false/\g 7 8 9=false)->(g 5 6 7=true/\g 8 9 10=true/\g 3 4 5=false/\g 10 11 12=false)->(g 5 6 8=true/\g 7 9 10=true)->(g 4 5 7=true/\g 8 10 11=true)->(g 5 6 9=false/\g 6 9 10=true)->joined 4 4\/joined 5 3
def H3:Prop:= ∀g:Fin 16->Fin 16->Fin 16->Bool,
 let ab:Prop:= ∀a b c d,a<b->b<c->c<d->(g a b c=g a b d/\g a b d=g a c d)\/(g a b c=g a b d/\g a c d=g b c d)\/(g a b d=g a c d/\g a c d=g b c d)
 let mono (t:Bool) (n:Nat):Prop:= ∃S:Finset (Fin 16),S.card=n/\ ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c-> g a b c=t
 let chain (S:Finset (Fin 16)) (t:Bool):Prop:=
  ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c->(∀x∈S,a<x->x<c->x=b)-> g a b c=t
 let joined (n m:Nat):Prop:= ∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\chain A false/\chain B true/\A.card=n/\B.card=m
 ab-> ¬mono true 5->mono false 5-> ¬mono false 6->(g 6 7 8=false/\g 7 8 9=false)->(g 5 6 7=true/\g 8 9 10=true/\g 3 4 5=false/\g 10 11 12=false)->(g 5 6 8=true/\g 7 9 10=true)->(g 4 5 7=true/\g 8 10 11=true)->(g 5 6 9=true/\g 6 9 10=true)->joined 4 4\/joined 5 3
theorem main:H1->H2->H3->OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1.H3:=by
 intro h1 h2 h3 g
 dsimp only
 intro hp br cd bx b0 ax b1 b2
 let ab:Fin 16->Fin 16->Fin 16->Bool:=fun a b c=>g c.rev b.rev a.rev
 have cJ:=packet_rev g hp
 have cC: ¬ ∃S:Finset (Fin 16),S.card=5/\ ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c-> ab a b c=true:=
  fun h=>br (mono_of_rev g true 5 h)
 have cG:=mono_rev g false 5 cd
 have cD: ¬ ∃S:Finset (Fin 16),S.card=6/\ ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c-> ab a b c=false:=
  fun h=>bx (mono_of_rev g false 6 h)
 have cB:ab 6 7 8=false/\ab 7 8 9=false:=⟨b0.2,b0.1⟩
 have cA:ab 5 6 7=true/\ab 8 9 10=true/\ab 3 4 5=false/\ab 10 11 12=false:=⟨ax.2.1,ax.1,ax.2.2.2,ax.2.2.1⟩
 have cE:ab 5 6 8=true/\ab 7 9 10=true:=⟨b1.2,b1.1⟩
 have cF:ab 4 5 7=true/\ab 8 10 11=true:=⟨b2.2,b2.1⟩
 have unrev:
   (∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\(∀a∈A, ∀b∈A, ∀c∈A,a<b->b<c->(∀x∈A,a<x->x<c->x=b)-> ab a b c=false)/\(∀a∈B, ∀b∈B, ∀c∈B,a<b->b<c->(∀x∈B,a<x->x<c->x=b)-> ab a b c=true)/\A.card=4/\B.card=4)\/
   (∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\(∀a∈A, ∀b∈A, ∀c∈A,a<b->b<c->(∀x∈A,a<x->x<c->x=b)-> ab a b c=false)/\(∀a∈B, ∀b∈B, ∀c∈B,a<b->b<c->(∀x∈B,a<x->x<c->x=b)-> ab a b c=true)/\A.card=5/\B.card=3)->
   (∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\(∀a∈A, ∀b∈A, ∀c∈A,a<b->b<c->(∀x∈A,a<x->x<c->x=b)-> g a b c=false)/\(∀a∈B, ∀b∈B, ∀c∈B,a<b->b<c->(∀x∈B,a<x->x<c->x=b)-> g a b c=true)/\A.card=4/\B.card=4)\/
   (∃lo hi:Fin 16, ∃A B:Finset (Fin 16),lo<hi/\lo∈A/\lo∈B/\hi∈A/\hi∈B/\(∀x∈A∪B,lo≤x/\x≤hi)/\(∀a∈A, ∀b∈A, ∀c∈A,a<b->b<c->(∀x∈A,a<x->x<c->x=b)-> g a b c=false)/\(∀a∈B, ∀b∈B, ∀c∈B,a<b->b<c->(∀x∈B,a<x->x<c->x=b)-> g a b c=true)/\A.card=5/\B.card=3):=
  fun h=>h.elim (fun cH=>Or.inl (joined_of_rev g 4 4 cH))
         (fun cI=>Or.inr (joined_of_rev g 5 3 cI))
 cases bc:g 5 6 9<;>cases b3:g 6 9 10
 ·exact h1 g hp br cd bx b0 ax b1 b2 ⟨bc,b3⟩
 ·exact h2 g hp br cd bx b0 ax b1 b2 ⟨bc,b3⟩
 ·exact unrev (h2 ab cJ cC cG cD cB cA cE cF ⟨b3,bc⟩)
 ·exact h3 g hp br cd bx b0 ax b1 b2 ⟨bc,b3⟩
end OMA.aG
end
section
namespace OMA.bX
private abbrev P:=Fin 16
private abbrev Table:=P->P->P->Bool
private abbrev Clause:=Nat×Nat
private def O (g:Table):Prop:= ∀a b c d:P,a<b->b<c->c<d->(g a b c=g a b d/\g a b d=g a c d)\/(g a b c=g a b d/\g a c d=g b c d)\/(g a b d=g a c d/\g a c d=g b c d)
private def I (g:Table):Prop:= ∀a b c d e:P,a<b->b<c->c<d->d<e-> ¬(g a b c=true/\g b c d=true/\g c d e=true)
private def a9 (g:Table):Prop:= ∀a b c d e f:P,a<b->b<c->c<d->d<e->e<f-> ¬(g a b c=false/\g b c d=false/\g c d e=false/\g d e f=false)
private def a6 (g:Table):Prop:= ∀a b c d e f:P,a<c->c<d->d<b->a<e->e<f->f<b-> ¬(g a c d=true/\g c d b=true/\g a e f=false/\g e f b=false)
private def a7 (g:Table):Prop:= ∀a b x d e f:P,a<x->x<b->a<d->d<e->e<f->f<b-> ¬(g a x b=true/\g a d e=false/\g d e f=false/\g e f b=false)
private def aj (g:Table):Prop:=g 6 7 8=false/\g 7 8 9=false/\g 5 6 7=true/\g 8 9 10=true/\g 3 4 5=false/\g 10 11 12=false/\g 5 6 8=true/\g 7 9 10=true/\g 4 5 7=true/\g 8 10 11=true/\g 5 6 9=false/\g 6 9 10=false
private inductive T8 where
 | z
 | l (a b c d e f g h:Nat)
 | n (a b c d e f g h:T8)
private def T8.get (t:T8) (sh i:Nat):Nat:=
 match t with
 | .z=>0
 | .l a b c d e f g h=>
  match i&&&7 with
  | 0=>a | 1=>b | 2=>c | 3=>d | 4=>e | 5=>f | 6=>g | _=>h
 | .n a b c d e f g h=>
  let ab:=sh-3
  match (i>>>sh)&&&7 with
  | 0=>a.get ab i | 1=>b.get ab i | 2=>c.get ab i | 3=>d.get ab i
  | 4=>e.get ab i | 5=>f.get ab i | 6=>g.get ab i | _=>h.get ab i
private def c3:Nat->Nat
 | 3=>1 | 4=>4 | 5=>10 | 6=>20 | 7=>35 | 8=>56 | 9=>84
 | 10=>120 | 11=>165 | 12=>220 | 13=>286 | 14=>364 | 15=>455 | _=>0
private def c2:Nat->Nat
 | 2=>1 | 3=>3 | 4=>6 | 5=>10 | 6=>15 | 7=>21 | 8=>28
 | 9=>36 | 10=>45 | 11=>55 | 12=>66 | 13=>78 | 14=>91 | 15=>105 | _=>0
private def p (a b c:Nat):Nat:=c3 c+c2 b+a
open T8 in
private def bA:T8:=(n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)
private def aD (i:Nat):Nat:=(bA.get 3 (i>>>6)>>>((i&&&63)*12))&&&0xFFF
private def aa (i:Nat):Nat:=(aD i>>>8)&&&15
private def a1 (i:Nat):Nat:=(aD i>>>4)&&&15
private def a2 (i:Nat):Nat:=aD i&&&15
private def val (g:Table) (i:Nat):Bool:=g (Fin.ofNat 16 (aa i)) (Fin.ofNat 16 (a1 i)) (Fin.ofNat 16 (a2 i))
private theorem bk: ∀a b c:Fin 16,a<b->b<c->aa (p a.val b.val c.val)=a.val/\a1 (p a.val b.val c.val)=b.val/\a2 (p a.val b.val c.val)=c.val:=by
 decide+kernel
private theorem bi: ∀i:Fin 560,aa i.val<a1 i.val/\a1 i.val<a2 i.val/\a2 i.val<16/\p (aa i.val) (a1 i.val) (a2 i.val)=i.val:=by
 decide+kernel
@[simp] private theorem C (g:Table) (a b c:P) (ab:a<b) (bc:b<c):val g (p a.val b.val c.val)=g a b c:=by
 have h:=bk a b c ab bc
 unfold val
 rw [h.1,h.2.1,h.2.2]
 simp
private def pt (i:Nat):Nat:=Nat.shiftLeft 1 i
@[simp] private theorem Z (i j:Nat):(pt i).testBit j=decide (i=j):=by
 simp [pt,Nat.shiftLeft_eq,Nat.testBit_two_pow]
private theorem L (x:Nat):x&&&15<16:=by
 have h:x&&&15=x%16:=Nat.and_two_pow_sub_one_eq_mod x 4
 omega
private theorem U {x:Nat} (h:(x != 0)=true):x≠0:=by simpa using h
private def H (v:Nat->Bool) (c:Clause):Prop:= ∃i,(c.1.testBit i=true/\v i=true)\/(c.2.testBit i=true/\v i=false)
private def J (v:Nat->Bool) (s:Clause):Prop:=(∀i,s.1.testBit i=true->v i=true)/\(∀i,s.2.testBit i=true->v i=false)
private def R (v:Nat->Bool):Option Clause->Prop
 | none=>False
 | some s=>J v s
private def bG (v:Nat->Bool):Option (Option Clause)->Prop
 | none=>True
 | some none=>False
 | some (some s)=>J v s
private def F (o:Option Clause) (f:Clause->Option Clause):Option Clause:=
 match o with | none=>none | some s=>f s
private theorem G {v:Nat->Bool} {o:Option Clause} {f:Clause->Option Clause}
  (ho:R v o) (hf: ∀s,J v s->R v (f s)):R v (F o f):=by
 cases o with | none=>exact ho | some s=>exact hf s ho
private def ap (a b:Nat):Nat:=a^^^(a&&&b)
private def rem (c s:Clause):Clause:=(ap c.1 s.2,ap c.2 s.1)
private theorem bz {v:Nat->Bool} {c s:Clause}
  (hc:H v c) (hs:J v s):H v (rem c s):=by
 rcases hc with ⟨i,⟨hi,hv⟩ | ⟨hi,hv⟩⟩
 ·have hnot:s.2.testBit i=false:=Bool.eq_false_iff.mpr fun h=>by simpa [hv] using hs.2 i h
  exact ⟨i,Or.inl ⟨by simp [rem,ap,Nat.testBit_xor,hi,hnot],hv⟩⟩
 ·have hnot:s.1.testBit i=false:=Bool.eq_false_iff.mpr fun h=>by simpa [hv] using hs.1 i h
  exact ⟨i,Or.inr ⟨by simp [rem,ap,Nat.testBit_xor,hi,hnot],hv⟩⟩
private theorem aM (v:Nat->Bool): ¬H v (0,0):=by simp [H]
private theorem X {a b:Nat} (h:a&&&b≠0): ∃i,a.testBit i=true/\b.testBit i=true:=by
 by_contra! hall
 apply h
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
 cases ha:a.testBit i
 ·exact Or.inl rfl
 ·exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))
private theorem b8 {v:Nat->Bool} {s:Clause}
  (hs:J v s) (h:s.1&&&s.2≠0):False:=by
 obtain ⟨i,h1,h2⟩:=X h
 have e1:=hs.1 i h1;have e2:=hs.2 i h2;rw [e1] at e2;exact Bool.noConfusion e2
private def a8 (x:Nat):Nat:=
 let (x,r):=if x>>>512 != 0 then (x>>>512,512) else (x,0)
 let (x,r):=if x>>>256 != 0 then (x>>>256,r+256) else (x,r)
 let (x,r):=if x>>>128 != 0 then (x>>>128,r+128) else (x,r)
 let (x,r):=if x>>>64 != 0 then (x>>>64,r+64) else (x,r)
 let (x,r):=if x>>>32 != 0 then (x>>>32,r+32) else (x,r)
 let (x,r):=if x>>>16 != 0 then (x>>>16,r+16) else (x,r)
 let (x,r):=if x>>>8 != 0 then (x>>>8,r+8) else (x,r)
 let (x,r):=if x>>>4 != 0 then (x>>>4,r+4) else (x,r)
 let (x,r):=if x>>>2 != 0 then (x>>>2,r+2) else (x,r)
 if x>>>1 != 0 then r+1 else r
private theorem bC {v:Nat->Bool} {i:Nat} (h:H v (pt i,0)):v i=true:=by simpa [H] using h
private theorem bB {v:Nat->Bool} {i:Nat} (h:H v (0,pt i)):v i=false:=by simpa [H] using h
private theorem bg {v:Nat->Bool} {s:Clause} {i:Nat}
  (hs:J v s) (hi:v i=true):J v (s.1 |||pt i,s.2):=by
 refine ⟨fun j hj=> ?_,hs.2⟩
 simp only [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at hj
 exact hj.elim (hs.1 j) (fun e=>e▸hi)
private theorem bf {v:Nat->Bool} {s:Clause} {i:Nat}
  (hs:J v s) (hi:v i=false):J v (s.1,s.2 |||pt i):=by
 refine ⟨hs.1,fun j hj=> ?_⟩
 simp only [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at hj
 exact hj.elim (hs.2 j) (fun e=>e▸hi)
private theorem aX {v:Nat->Bool} {s:Clause} {m:Nat}
  (hs:J v s) (hm: ∀j,m.testBit j=true->v j=false):
  J v (s.1,s.2 |||m):=by
 refine ⟨hs.1,fun j hj=> ?_⟩
 rw [Nat.testBit_or,Bool.or_eq_true] at hj
 exact hj.elim (hs.2 j) (hm j)
private def W (a b:Nat):Nat:=((1<<<a)-1)<<<(c3 b+c2 a)
private def aE (b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>aE b c k (d+1) (acc |||pt (p b c d))
private def a0 (b c:Nat):Nat:=aE b c (15-c) (c+1) 0
private def aU:Nat->Nat
 | 2=>0x1
 | 3=>0xe
 | 4=>0x3f0
 | 5=>0xffc00
 | 6=>0x7fff00000
 | 7=>0xfffff800000000
 | 8=>0xfffffff00000000000000
 | 9=>0xfffffffff000000000000000000000
 | 10=>0x1fffffffffff000000000000000000000000000000
 | 11=>0xfffffffffffffe00000000000000000000000000000000000000000
 | 12=>0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
 | 13=>0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
 | 14=>0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 15=>0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | _=>0
private def aV:Nat->Nat
 | 0=>0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
 | 1=>0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
 | 2=>0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
 | 3=>0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
 | 4=>0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
 | 5=>0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
 | 6=>0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
 | 7=>0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
 | 8=>0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
 | 9=>0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
 | 10=>0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
 | 11=>0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 12=>0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 13=>0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | _=>0
private theorem ak {a b j:Nat} (ha:a<b) (hb:b<16)
  (hj:(W a b).testBit j=true):
  ∃x:P,x.val<a/\j=p x.val a b:=by
 unfold W at hj
 rw [Nat.testBit_shiftLeft] at hj
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hj
 have ab:j-(c3 b+c2 a)<a:=by
  have h2:=hj.2
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h2
  exact h2
 exact ⟨⟨j-(c3 b+c2 a),by omega⟩,ab,by dsimp only;unfold p;omega⟩
private theorem aZ {b c j:Nat}: ∀k d acc,c<d->(k>0->d+k≤16)->(acc.testBit j=true-> ∃e:P,c<e.val/\j=p b c e.val)->(aE b c k d acc).testBit j=true-> ∃e:P,c<e.val/\j=p b c e.val:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab hj;exact ab hj
 | succ k ih=>
  intro d acc hd hle ab hj
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega) _ hj
  intro h
  rw [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | rfl
  ·exact ab h
  ·have:=hle (by omega);exact ⟨⟨d,by omega⟩,hd,rfl⟩
private theorem al {b c j:Nat} (hc:c<16)
  (hj:(a0 b c).testBit j=true): ∃d:P,c<d.val/\j=p b c d.val:=
 aZ (15-c) (c+1) 0 (by omega) (by intro _;omega) (by simp) hj
private theorem aP {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h1:val g (p a b c)=true) (h2:val g (p b c d)=true):
  val g (p c d e)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pa pb pc hab ab] at h1;rw [C g pb pc pd ab ax] at h2
 rw [C g pc pd pe ax b0]
 cases h3:g pc pd pe; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private theorem aK {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h2:val g (p b c d)=true) (h3:val g (p c d e)=true):
  val g (p a b c)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pb pc pd ab ax] at h2;rw [C g pc pd pe ax b0] at h3
 rw [C g pa pb pc hab ab]
 cases h1:g pa pb pc; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private theorem aL {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h1:val g (p a b c)=true) (h3:val g (p c d e)=true):
  val g (p b c d)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pa pb pc hab ab] at h1;rw [C g pc pd pe ax b0] at h3
 rw [C g pb pc pd ab ax]
 cases h2:g pb pc pd; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private def au (pos b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>
  let ab:=if pos.testBit (p b c d) then acc |||a0 c d else acc
  au pos b c k (d+1) ab
private def av (pos a b:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,x,acc=>
  let ab:=if pos.testBit (p x a b) then acc |||W x a else acc
  av pos a b k (x+1) ab
private def aw (pos b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>
  let ab:=if pos&&&a0 c d != 0 then acc |||pt (p b c d) else acc
  aw pos b c k (d+1) ab
private def ay (pos a b:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,x,acc=>
  let ab:=if pos&&&W x a != 0 then acc |||pt (p x a b) else acc
  ay pos a b k (x+1) ab
private def aB (pos a b c:Nat):Nat:=
 let mL:=W a b
 let mR:=a0 b c
 let ab:=pos&&&mL
 let ax:=pos&&&mR
 let acc:=if ab != 0 then mR else 0
 let acc:=if ax != 0 then acc |||mL else acc
 let acc:=if ax != 0 then au pos b c (15-c) (c+1) acc else acc
 let acc:=if ab != 0 then av pos a b a 0 acc else acc
 let acc:=if pos&&&aV c != 0 then aw pos b c (14-c) (c+1) acc else acc
 if pos&&&aU a != 0 then ay pos a b (a-1) 1 acc else acc
private theorem bl {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c)
  (hv:val g (p a b c)=true):
  ∀k d acc,c<d->(k>0->d+k≤16)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(au pos b c k d acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab;exact ab
 | succ k ih=>
  intro d acc hd hle ab
  have ax:d<16:=by have:=hle (by omega);omega
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hbit
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨e,b1,rfl⟩:=al ax hj
    exact aP hm hab b0 hd b1 e.isLt hv (hp _ hbit)
  ·exact ab j hj
private theorem bm {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀k x acc,(k>0->x+k≤a)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(av pos a b k x acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ ab;exact ab
 | succ k ih=>
  intro x acc hle ab
  have ax:x<a:=by have:=hle (by omega);omega
  apply ih (x+1) _ (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hbit
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨y,b1,rfl⟩:=ak ax (by omega) hj
    exact aK hm b1 ax hab b0 hc (hp _ hbit) hv
  ·exact ab j hj
private theorem bn {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (ax:b<c)
  (hv:val g (p a b c)=true):
  ∀k d acc,c<d->(k>0->d+k≤15)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(aw pos b c k d acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab;exact ab
 | succ k ih=>
  intro d acc hd hle ab
  have b3:d<15:=by have:=hle (by omega);omega
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·rw [Z,decide_eq_true_eq] at hj;subst j
    obtain ⟨idx,b2,b1⟩:=X (U hne)
    obtain ⟨e,b0,rfl⟩:=al (by omega) b1
    exact aL hm hab ax hd b0 e.isLt hv (hp _ b2)
  ·exact ab j hj
private theorem bo {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀k x acc,(k>0->x+k≤a)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(ay pos a b k x acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ ab;exact ab
 | succ k ih=>
  intro x acc hle ab
  have ax:x<a:=by have:=hle (by omega);omega
  apply ih (x+1) _ (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·rw [Z,decide_eq_true_eq] at hj;subst j
    obtain ⟨idx,b2,b1⟩:=X (U hne)
    obtain ⟨y,b3,rfl⟩:=ak ax (by omega) b1
    exact aL hm b3 ax hab b0 hc (hp _ b2) hv
  ·exact ab j hj
private theorem bb {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (ax:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀j,(aB pos a b c).testBit j=true->val g j=false:=by
 unfold aB;dsimp only
 have h1: ∀j,(if (pos&&&W a b) != 0 then a0 b c else 0).testBit j=true->val g j=false:=by
  intro j hj;split at hj
  ·rename_i hne
   obtain ⟨k,b2,b1⟩:=X (U hne)
   obtain ⟨x,b3,rfl⟩:=ak hab (by omega) b1
   obtain ⟨d,b0,rfl⟩:=al hc hj
   exact aP hm b3 hab ax b0 d.isLt (hp _ b2) hv
  ·simp at hj
 have h2: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&a0 b c) != 0 then acc |||W a b else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨k,b2,b1⟩:=X (U hne)
    obtain ⟨d,b0,rfl⟩:=al hc b1
    obtain ⟨x,b3,rfl⟩:=ak hab (by omega) hj
    exact aK hm b3 hab ax b0 d.isLt hv (hp _ b2)
  ·exact ab j hj
 have h3: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&a0 b c) != 0 then au pos b c (15-c) (c+1) acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bl hm hp hab ax hv (15-c) (c+1) acc (by omega) (by intro _;omega) ab j hj
  ·exact ab j hj
 have h4: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&W a b) != 0 then av pos a b a 0 acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bm hm hp hab ax hc hv a 0 acc (by intro _;omega) ab j hj
  ·exact ab j hj
 have h5: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&aV c) != 0 then aw pos b c (14-c) (c+1) acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bn hm hp hab ax hv (14-c) (c+1) acc (by omega) (by intro _;omega) ab j hj
  ·exact ab j hj
 have h6: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&aU a) != 0 then ay pos a b (a-1) 1 acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bo hm hp hab ax hc hv (a-1) 1 acc (by intro _;omega) ab j hj
  ·exact ab j hj
 exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))
private def addLit (s:Clause) (v:Nat) (sign:Bool):Option Clause:=if v<560 then
  let b:=pt v
  if sign then
   if s.2&&&b != 0 then none
   else if s.1&&&b != 0 then some s
   else
    let p':=s.1 |||b
    let n':=s.2 |||aB s.1 (aa v) (a1 v) (a2 v)
    if p'&&&n' != 0 then none else some (p',n')
  else
   if s.1&&&b != 0 then none
   else some (s.1,s.2 |||b)
 else some s
private theorem K {g:Table} (hm:I g) {s:Clause} {v:Nat} {sign:Bool}
  (hs:J (val g) s) (hv:val g v=sign):R (val g) (addLit s v sign):=by
 unfold addLit;dsimp only
 split
 ·rename_i hlt
  cases sign
  ·simp only [Bool.false_eq_true,ite_false]
   split
   ·rename_i hne
    obtain ⟨k,h1,h2⟩:=X (U hne)
    rw [Z,decide_eq_true_eq] at h2;subst k
    have:=hs.1 v h1;rw [hv] at this;exact Bool.noConfusion this
   ·exact bf hs hv
  ·simp only [ite_true]
   split
   ·rename_i hne
    obtain ⟨k,h1,h2⟩:=X (U hne)
    rw [Z,decide_eq_true_eq] at h2;subst k
    have:=hs.2 v h1;rw [hv] at this;exact Bool.noConfusion this
   ·split
    ·exact hs
    ·have hc:=bi ⟨v,hlt⟩
     have b0:val g (p (aa v) (a1 v) (a2 v))=true:=by rw [hc.2.2.2];exact hv
     have ax:=bg hs hv
     have ab:=aX ax (bb hm hs.1 hc.1 hc.2.1 hc.2.2.1 b0)
     split
     ·rename_i hne;exact b8 ab (U hne)
     ·exact ab
 ·exact hs
open T8 in
private def bp:T8:=(l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def ai (idx:Nat):Nat:=(bp.get 0 (idx>>>5)>>>((idx&&&31)*8))&&&0xFF
private def E (b0 b1 b2 b3:Bool):Nat:=(if b0 then 1 else 0) |||(if b1 then 2 else 0) |||(if b2 then 4 else 0) |||(if b3 then 8 else 0)
private theorem bq: ∀m:Fin 16,(m.val=0\/m.val=1\/m.val=3\/m.val=7\/m.val=15\/m.val=14\/m.val=12\/m.val=8)-> ∀p4 n4:Fin 16,(m.val&&&p4.val=p4.val)->(((15^^^m.val)&&&n4.val)=n4.val)->
    let r:=ai (p4.val*16+n4.val)
    r≠255/\(m.val&&&(r&&&15)=(r&&&15))/\(((15^^^m.val)&&&(r>>>4))=(r>>>4)):=by
 decide+kernel
private theorem bd: ∀p4 n4:Fin 16,
   let r:=ai (p4.val*16+n4.val)
   r≠255->((r&&&15)&&&p4.val=p4.val)/\((r>>>4)&&&n4.val=n4.val)/\r>>>4<16:=by
 decide+kernel
private theorem aY {g:Table} (hp:O g) {a b c d:P}
  (ab:a<b) (bc:b<c) (cd:c<d):
  let m:=E (g a b c) (g a b d) (g a c d) (g b c d)
  m=0\/m=1\/m=3\/m=7\/m=15\/m=14\/m=12\/m=8:=by
 have h:=hp a b c d ab bc cd
 cases e0:g a b c<;>cases e1:g a b d<;>cases e2:g a c d<;>cases e3:g b c d<;>simp_all [E]
private def M (s:Clause) (mask bit i:Nat) (sign:Bool):Option Clause:=if mask&&&bit != 0 then addLit s i sign else some s
private theorem T {g:Table} (hm:I g) {s:Clause} {mask bit i:Nat} {sign:Bool}
  (hs:J (val g) s) (himp:mask&&&bit≠0->val g i=sign):
  R (val g) (M s mask bit i sign):=by
 unfold M;split
 ·rename_i hne;exact K hm hs (himp (U hne))
 ·exact hs
private def af (s:Clause) (w:Nat):Option Clause:=
 let a:=(w>>>12)&&&15;let b:=(w>>>8)&&&15
 let c:=(w>>>4)&&&15;let d:=w&&&15
 if a<b/\b<c/\c<d then
  let i0:=p a b c;let i1:=p a b d;let i2:=p a c d;let i3:=p b c d
  let p4:=E (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
  let n4:=E (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
  let r:=ai (p4*16+n4)
  if r==255 then none
  else
   let np:=(r&&&15)^^^p4
   let nn:=(r>>>4)^^^n4
   F (M s np 1 i0 true) fun s=>
   F (M s np 2 i1 true) fun s=>
   F (M s np 4 i2 true) fun s=>
   F (M s np 8 i3 true) fun s=>
   F (M s nn 1 i0 false) fun s=>
   F (M s nn 2 i1 false) fun s=>
   F (M s nn 4 i2 false) fun s=>
   M s nn 8 i3 false
 else some s
private theorem bj {b0 b1 b2 b3 q0 q1 q2 q3:Bool}
  (h0:q0=true->b0=true) (h1:q1=true->b1=true)
  (h2:q2=true->b2=true) (h3:q3=true->b3=true):
  (E b0 b1 b2 b3&&&E q0 q1 q2 q3)=E q0 q1 q2 q3:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases q0<;>cases q1<;>cases q2<;>cases q3<;>simp_all [E]
private theorem b5 {b0 b1 b2 b3 q0 q1 q2 q3:Bool}
  (h0:q0=true->b0=false) (h1:q1=true->b1=false)
  (h2:q2=true->b2=false) (h3:q3=true->b3=false):
  ((15^^^E b0 b1 b2 b3)&&&E q0 q1 q2 q3)=E q0 q1 q2 q3:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases q0<;>cases q1<;>cases q2<;>cases q3<;>simp_all [E]
private theorem Y (b0 b1 b2 b3:Bool):E b0 b1 b2 b3<16:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>decide
private theorem aO: ∀m x:Fin 16,m.val&&&x.val=x.val->(x.val&&&1≠0->m.val&&&1≠0)/\(x.val&&&2≠0->m.val&&&2≠0)/\(x.val&&&4≠0->m.val&&&4≠0)/\(x.val&&&8≠0->m.val&&&8≠0):=by
 decide+kernel
private theorem aQ (b0 b1 b2 b3:Bool):((E b0 b1 b2 b3&&&1≠0->b0=true)/\(E b0 b1 b2 b3&&&2≠0->b1=true)/\(E b0 b1 b2 b3&&&4≠0->b2=true)/\(E b0 b1 b2 b3&&&8≠0->b3=true))/\(((15^^^E b0 b1 b2 b3)&&&1≠0->b0=false)/\((15^^^E b0 b1 b2 b3)&&&2≠0->b1=false)/\((15^^^E b0 b1 b2 b3)&&&4≠0->b2=false)/\((15^^^E b0 b1 b2 b3)&&&8≠0->b3=false)):=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>decide
private theorem V {a b bit:Nat} (ab:a&&&b=b) (h:(a^^^b)&&&bit≠0):a&&&bit≠0:=by
 intro h0
 have hb:b&&&bit=0:=by
  rw [<-ab,Nat.and_assoc,Nat.and_comm b bit,<-Nat.and_assoc,h0,Nat.zero_and]
 rw [Nat.and_xor_distrib_right,h0,hb] at h;exact h rfl
private theorem aI {g:Table} (hp:O g) (hm:I g)
  {s:Clause} (hs:J (val g) s) (w:Nat):R (val g) (af s w):=by
 unfold af;dsimp only
 split
 ·rename_i hord
  let pa:P:=⟨(w>>>12)&&&15,L _⟩
  let pb:P:=⟨(w>>>8)&&&15,L _⟩
  let pc:P:=⟨(w>>>4)&&&15,L _⟩
  let pd:P:=⟨w&&&15,L _⟩
  have ab:pa<pb:=hord.1;have bc:pb<pc:=hord.2.1;have cd:pc<pd:=hord.2.2
  have e0:=C g pa pb pc ab bc
  have e1:=C g pa pb pd ab (bc.trans cd)
  have e2:=C g pa pc pd (ab.trans bc) cd
  have e3:=C g pb pc pd bc cd
  let p4:=E (s.1.testBit (p pa.val pb.val pc.val)) (s.1.testBit (p pa.val pb.val pd.val))
    (s.1.testBit (p pa.val pc.val pd.val)) (s.1.testBit (p pb.val pc.val pd.val))
  let n4:=E (s.2.testBit (p pa.val pb.val pc.val)) (s.2.testBit (p pa.val pb.val pd.val))
    (s.2.testBit (p pa.val pc.val pd.val)) (s.2.testBit (p pb.val pc.val pd.val))
  let m:=E (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
  have bx:=aY hp ab bc cd
  have cC:(m&&&p4)=p4:=bj (fun h=>e0▸hs.1 _ h) (fun h=>e1▸hs.1 _ h) (fun h=>e2▸hs.1 _ h) (fun h=>e3▸hs.1 _ h)
  have cB:((15^^^m)&&&n4)=n4:=b5 (fun h=>e0▸hs.2 _ h) (fun h=>e1▸hs.2 _ h) (fun h=>e2▸hs.2 _ h) (fun h=>e3▸hs.2 _ h)
  have br:=bq ⟨m,Y _ _ _ _⟩ bx ⟨p4,Y _ _ _ _⟩ ⟨n4,Y _ _ _ _⟩ cC cB
  have ax:=bd ⟨p4,Y _ _ _ _⟩ ⟨n4,Y _ _ _ _⟩ br.1
  have b3:=(aQ (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
  have b2:=(aQ (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
  have b1:=aO ⟨m,Y _ _ _ _⟩ ⟨ai (p4*16+n4)&&&15,L _⟩ br.2.1
  have cA:15^^^m<16:=Nat.xor_lt_two_pow (n:=4) (by decide) (Y _ _ _ _)
  have b0:=aO ⟨15^^^m,cA⟩ ⟨ai (p4*16+n4)>>>4,ax.2.2⟩ br.2.2
  split
  ·rename_i h255;exact br.1 (beq_iff_eq.mp h255)
  ·refine G (T hm hs fun h=>e0.trans (b3.1 (b1.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e1.trans (b3.2.1 (b1.2.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e2.trans (b3.2.2.1 (b1.2.2.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e3.trans (b3.2.2.2 (b1.2.2.2 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e0.trans (b2.1 (b0.1 (V ax.2.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e1.trans (b2.2.1 (b0.2.1 (V ax.2.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e2.trans (b2.2.2.1 (b0.2.2.1 (V ax.2.1 h)))) fun s hs=> ?_
   exact T hm hs fun h=>e3.trans (b2.2.2.2 (b0.2.2.2 (V ax.2.1 h)))
 ·exact hs
private def a5 (s c:Clause):Option (Option Clause):=
 let r:=rem c s
 if r.1==0&&r.2==0 then some none
 else if r.2==0 then
  let i:=a8 r.1
  if r.1==pt i then some (addLit s i true) else none
 else if r.1==0 then
  let i:=a8 r.2
  if r.2==pt i then some (addLit s i false) else none
 else none
private theorem aJ {g:Table} (hm:I g) {s c:Clause}
  (hs:J (val g) s) (hc:H (val g) c):bG (val g) (a5 s c):=by
 have hr:=bz hc hs
 unfold a5;dsimp only
 generalize b3:rem c s=r at hr⊢
 rcases r with ⟨p',n'⟩;dsimp only
 split
 ·rename_i h0
  simp only [Bool.and_eq_true,beq_iff_eq] at h0
  rw [h0.1,h0.2] at hr;exact aM _ hr
 ·split
  ·rename_i hn0;have ax:n'=0:=beq_iff_eq.mp hn0
   split
   ·rename_i hp;have b2:p'=pt (a8 p'):=beq_iff_eq.mp hp
    rw [b2,ax] at hr
    have ha:=K hm hs (bC hr)
    cases ab:addLit s (a8 p') true<;>rw [ab] at ha<;>exact ha
   ·trivial
  ·split
   ·rename_i hp0;have b0:p'=0:=beq_iff_eq.mp hp0
    split
    ·rename_i hn;have b1:n'=pt (a8 n'):=beq_iff_eq.mp hn
     rw [b0,b1] at hr
     have ha:=K hm hs (bB hr)
     cases ab:addLit s (a8 n') false<;>rw [ab] at ha<;>exact ha
    ·trivial
   ·trivial
open T8 in
private def bt:T8:=(n
(n (l 0x86948da2a534615a6f380259ae00497bc2569ae056b3794c5a7b6bf3af40125af006b7bd3b5a484ed69e24e569a004977805acde4e1591c05adef048d6bc015def15b37bd7c9a8b15a737815adef16b37bc01235a85948d29facde819448c569ace52d69e2065124 0x97f6b380125ad04eb7be5fa9de0d6b7bc0acdef048d7be4c578b5f66a2d17562441d58492b6938055a6b83569ae0056bbd3b694897fab354c6a7b015a6ba5ea9bd976a6f14c697b531a9e00125ce49d58d13b5a474a158d01235de005737801acde9315e298d9abc 0xa7eaf7a0a21350048ebc01239a82848d62c549a52d69a54b597863a6b354d6a8b4a158dd3b6a7815ab3794c6a8b5f66a3118562415a6b7a0a5123535a5f20a51249396b354b6a78048d73805cdef04ab7be0a512653169e14c5a8b049a6b94b69788a551e12b6948 0x4a518dd17562397f2b780125cd00496b001235c87289a413acde828c4953b594853569ee1a523400573bc2345ef4f1a52e3c578a00496b81235df97eb3781acdef00eb37a3da56b53165ec1235ac63a6af54c698b5f6722d2946784ad691c569bde004ebbc01235f 0x8714a6a0a5136048d734015ade535a62c123aef4eda51c012ade5f66a264e569d8a94d2423469a4ad651d4d6c8b0491ab81236ae8b15e292b5a78048d1793b594763eb37a3ca59b97eaf794d5a8b53569e002acde81484d002569a97aaf361a52465fa6b36065134 0x48dab40125df8b14d1a5ea9cd97ea7393b6a478b14e691735244f569e023adef8b295ae2ca56986e88d61a5249535a5ed3d697b8ee91e13c6a784ad69202345ce4f169e23c569b97f9a6d2c694b5f26a243469ae8a54d1c1235cf8754a6803adef048d6b43acdef 0x48d6ba5ea69a0048d797d9abc4eda920569acd00d77be3d569c8328494125cde8f152691b56274ada51e3e569d82e849425adef8ee95e23ca5784f1a5ed7e9a8d46491e23e546a9355a700126ae8b151ea2c548a9b71e2e5fe6cd8f151e92c69488f95a6a3d578a 0x48d765ea9bc8694d1812349a8fea77a3da5788f295ec02369aa7eaf394c598b4ed65e11826478ba95b5172634004ab350725134ed69a61ba2694f5a5f012abcd8b15a6d6fbecd531a5e056acdf8b95a697d9c8a16af3793c6a474f169213c5a69abfaf352c5a78) (l 0x536722d29347808da6b92c693b8b55a6e3c548b08d16b93c5a479729a6e5ec69a97f9ab53946784a4d91d2936784b1a4e24d58bc8b15e264f5ade8b54e698fadce63ab6f18e9dbc53269ed4c5a698fd6b7a3d569b535b1e035acde8b291a52b593741cd44a5fa6de 0x5ba76f23da56c4f1692c02adef8b695b012acde8f295ad3d694b4f16a2e1a23698f2962c01236a4148c522ca47b8b695ad4d597b06af3792d694c97a9a761c546a97b2b352b6a4708d1668012aef15a6bbd05123446498d26c978b8714da93c6a4b8b94da8015cdf 0x91a6b23ba5698ae95a43abcde53669f25dc69b535aa326feacd4f1a9212c5a474b16a2d0856129719a6d1b59278f15e261c52798f552692d694b049b7bd7e9d8b16737bd7facde00977be0c512653a76301569cd53165e22ca36982944e65ea6bd41c548e3da6bc 0x8f151a93b4a780566f791836278ae91a52b59780096b78135aef4b5a5f14d5a7c8f695ed4d598b97ea7356fcdbe4eda5e23da47b5baf2362ea56c5fa6af56e9b8d095ab353c5b4886e95a423569a0d5a7797e9c8d0d173bc56acef8a951a62c534997b1a762a5369 0x8b151aa2c536a461588e3c548a9395ef52b69788a54de24d578b8b55e2a2d547a9355a69afdebc97b5a6801234500973781246ad4b569e12d9a4b87689a57e9d8c4f5b1e21c52368b691a64d678a0056b354e9d8b535a9e21a323587288d52c597b4b169ee3c549b 0x8b2966e2ba578095a7782569ad8a8d5a52d69484f5a53001abcd8ee91a62ba3454b5a4e20a512953669ec025cef04d5a694e9a8d0aaf3780abcde8ba91b16c9b780d16bbd4c9a7863e7b358faecd465189e2e549c4f269212c6a4753671ec025cdf15aaf354d6a7b 0x4f6692e2c539b63a72f52b59488ae8da60a53460d6af363ea56d97ea6f94e9a8b4ed692459bdef4f56a2e0a21594f169ec023ade4f165e21a246908eb37a3da47c5bf7af2293478420d4492b39565bf3af56dbc788b295e22ca58b46158dd4d597c4f559302569ac 0x91a6f62d549b19e2f356ecd789b69e2e5da6bc8b5526a4d578987149192c9a3b4f269ed2d3a7b4b4ea2e3da4690d1a6b41246ac97e9b380125cf4ad28de0a52364ada8e20a514946d249e1a54694244c921a52394f1a9ec135cef05673792b564787289ac0126ac) (l 0x93963351926374ada9e056abce5366a323e549a46499e25c669a9315a6a5fe69a93966f66fe8cd9bf9f363c569a8b552281245de8f55a681269ad15a6f365dc69a9315e263c54798b14de4235cde04d177c3569cd4f5692c0569cd9bb5e301369bc4f2692e0c5136 0x4b66ce21c529b42448d02345ac424904e2c549b82949191b29374b129e128564753a6a30569adfabf6f392b5a492af37be2ea46b4ad68e21a5269096af7815abde004d7be3e578a5326a2d1923475fe7b362c578b8b952322e539a8b95e322e546a8b94d71193627 0x8ea55a56fce8d095a6bd0825135ba723401359a5bf7a316d9b7c4ed59226ca78b5ba72f62ea59d86895a412569a04eaf353c5b47535a5e14e6b8d86e891812369a868c914045ade97a9a6c12345a5316de12d693c87149aa5ecabdabf2f79091423829451a195234 0x15a6fbd4d6a7c00966bc2369af4f569ed6fbcde5bef73a3da9bc8f6962e3da59c8b28d2e0a13594f565e0259def4b4e5e02acdef8b695e23ea68c8e591e12836578ae8d1c02abcd096af363ca68b8688d654d567c8fea6f94b56788fea7397e9abc8fa9af56d9c8b 0x97a9a725ca78953a722e2ca46b4b129ed092314828c5654c5a6b8e959e23ea59c4b5ace12b563886e88dd7e9cbd4ada4dd2d5b474ace9e02469af4ad64e13d69488ba91b53d467c0096bbd3d497c8b952764d59bc97faaf23ea59d004eb792d467c8fa95b012346a 0x4b4e9e21c539a97f5a6d3d6a784b2692d4d9a8b5fa76f22da3695feb7397f9ace0096b362da46b8b54d254e6a8b8754e681349ad091b7bc1345cf9355ef01346ad8f6922d2c697b8f6966e3d549b0d66f350934120d1a6b21ca2468f291a508562304eb3be4e59cd 0x8b14e2d4d5c8b8f952723954789355a6e6fe8bc4b5b0ea2c569a5b6b22d4c568b5fe6a2c59bcde00d66b801245e08d1aba3d548a9355e2a3d547a0d17378146def8f691ad3d6a4746cd91c15cdef4f571e23d678a004db7c015acf4b1692e6ed78b4b571e23da678 0x15a73bc1569bc531aa6e2e59bd4b12a2c0569de00491705abdef5fa6a320ba56900491691b2a780496bbc235aef8f951717faecd8f95e723e548c8b94de62953488b95e24569cdf051b37d3c468a8f15e2d1856274b1a9e22e545c6bf7b352c69784ada9222e549a) (l 0x46c991e3ca67846c98de2ea6bd8b28de16fde8b8b299e11826348ba95ac259bef4f559ee2ca38b46098de2ea68d0055a6a2da59b0049a693b56788b295ee2ea59c82849a415abcd868c9a43569bc4f16de17d9b8c9769a6e5fa6be08d16b4569acf15aaf781269bc 0x82889a61953788b68d653c564b8b6962c23478946d64dd1b564700aaf78259bde868916619247800ab3bc25acde8aa55a423abcd8ee99e21a23455fa6a2d18563445d58d001259a8fa962e3ea68d53559ed2c398b00d5a694c56784acd91d2c397b4b0e5e23ea9cd 0x8f96af22d569c08d17790934279356af25edabd8fa91b53b49785396a323ea46c8fa95ae3a94695396a34045aef004e7794d9b7cabfaf3a3e549d4b525f056bdef0491abd4d5b8c116b7bd6fcd8ea7eaf362da57b8b69af12d3c56832848e3facde4b4e5ed2d398b 0x8f96af63e5acd8f291ed1b36274f129ee3c547b46d689d1b39278694da619524786e891c159cef4ace91c035cef048dab001abde87295ed2b56484f165ec67bdef8b95a763d5abc4b56de12d564c4f56de11b5a464b16de12c5b479baa3366ea7cd15af3793c78ab 0x5326de23d546b97ea6f63da46c08d6b780135cd04d17361c5346004926a1c5249004dab0035aef420548d3c4a8b0d6b3bc059cef0d5a7381569ce0d673794e6c8d53972365ea6cd9baa2f22c548b539aa365fc6ae4f5711a3ca46b97ea6f068bdef4b0e9ed2b9a47 0x1177bd4e5d8c8b28d1a1d529b871526a5ed9bc8b55a6a2d539b8f5522d6d9c7b8b551f21da26b4ee69200159ad4b5b11d7f9ade4b5711d2d5c46539b6322da46c539aa325fd6ae8b5522d0856374244c9e1d534953571ec2346ac8b6922c1346ac8f69a2e1a3246 0x4f529ec135def4f5691e0c51468768dee3d547901673792d4a7b4b5a4ed2c473b53571e24d578c8b68d15afcdde8b58de412379c4b5592e5d669a08db7bd3c594b4b571222d578b4b5a9212d6a788b552252d6c78004d77d19364719e2fbe0c52464f669ee065234 0x4b5aa2d08564797f9ab00126ce63e6af53c568b048db3a5fe6ab4b169200159ae091a6ba2d536a04d177834569a15a6af0235adf87288d81236af048db3e6fc8de4f569213b9a784f5b1211936284f165224d678987549261d539b875526d3d6c4787551a94e5d78) (l 0x9315a6d3c4a9b871526e0a5159a7aaf36aecbcd4f26d212b5a398a959e22e647a0049bbc2379ce8b95e286789ce8f9522a3e547a8f95e263e54798b18de4126cde9395e265e669a8b9522a4e578a15aaf3e6fe78b8b9516a1c53798f9522e5feabd9bfa2f52c483b 0x4f26d5c239bef4ace5e23ea9bd8fa9b352c368b8a4d9e23ea9bc4ed591d3d564b8b696ae2da68c8b699f22da3ab004aaf10923174648de22ca37b8b291e23ca478055a6f81269de048de242569bc82849194d698c9ba9e34123abc9b69e262963474284914045cef 0x55a6b013abde04d1a681269af049a6b012469a04917bc1245ce04917341245af04916b41245ac049166812359a048d1e412345f048d17412345c02af7bc05abde016af340569bd015a6bc0569ad015a6b00345de0056af001369a00491e401245f0049174012379 0x4ee691d2b9a384a518e12936484a4d5e1293547464d09d19264746490dd09124742448dd07562341d584d0513241a337bc67cdef15ab7bc569def0eaf7bc35abde0d5a6f43569af0d5a6b43569ac0aaf7bc2469ad08d16bc1abdef055a7781569bd055a6bc1569ad 0x8b551e62c54898b151e62a346987295a61ca245868d5a60ca569828d5a60a256982855a60a1345828496605312481448d1afcdbe63e6b798f9ace63a6af16ecd8b5baf6316ebd785ba76316e9d8b5ba75e16e9c7d5b6b1e16d9c785b66e316d9b7853159ed4b9a78 0x8d5e24259cde82484de092138095a73aafebde9bf633a6fa8de9be9f7a6ed8bc9b29e265fdabe97f5a6a5fc69a97e9a6a5edabc97b5ab25ed69c97b5a6e5da69c9769a6a5ca69a93d5a6a4e5abd8fd5a6a3e54898f695a63ca5698f152263a54698b695a62d6479 0x95a6f52b36488fea6f16fbdde8fea6f52b36789be6f7a3fa5698b69a2e2da38b421584d18564753565e21ca3598b691e119355604d16be2ca67b8b29a2e3ca67b095a7363fa9cd4b0e51a3da68c4a0d91d2b36578ae91e012abde46ca8de3da67c008ebbe396578 0x5ba6e323e549b9395a6c359bef53969b63ea46b0566fbc035ade5396a6d4e9b8d460d91e3d968c864d1e0156ade5fa6f340235af4f56d214d6b8c162f7bd4d9b8c0d1a6bc3459af5356de13c69784b56d222b536963e6af8259bcd4f159222da37b8ae8d222da678) (l 0x86889a61ca56b4b668e13d9b4857ab1a56eac9a08d73bc359bde00eaf34056def4f5ed325e669d86e95e13d5b4786e89220ba2598ae8d183abcdf8b951ac2345cf5396a2d2c5b489baa2f518243708eaf7801345a4688d166ea7bd8b56af12b4a78979aaf58e9bbd 0x86548e25ec69b8f95a725e669c4f1262e19524897fa7341234899bea2f22ca48b8b28d152d5b46872896c01238900566bc0569bc5bab1f62c535a4b164d52b5a378b151ee2ca39b8b96b36095124008d1712b46374ad58de3e59bd8714e6d19362404d67392d6b48 0x4d7792b467887688d40135af83284d52d3c9a8fd737a0c51238314d194d6c9a008d6b80235ac4b12a6c01246a8fd5b352c369b4b0e91a3f5ace464d9e01245cf008d73a1932484b0ea2e5feace8728e2e1ca58b460d49003acef4b1662e3e59cd82544a13c6a8b 0x4ace51e3d59bc0096b7d2c59474b5691d2b35478f696f23da49b8b691662da3465355a2e6fa7bc8b552322d57894b5b1223da7890d177be6d98bc04d26bc1245df8728d261da349876962e1da38b0d677be3da478460d8912d5a8b0d5ab792d697b4b4ea6e3d546a 0x9bea334056aef8f55e2d1926384b1592d0913474f5a9ec235def8fd52693c9a789beb3782346af49d58d52c9b484ae6920678cdf8b566f20c52360096af12934474b159225da78c4b569ed7eadbc9b69ef16ead784b1ad200259ad00966b13d6c9a97b1aac059bce 0x4b52a2d2d4a780491b7d6eac8b04916b92d9a3b4b1ace22c5389049737e2d53794b26ce11c5a3597ea37a3c556915f37bc2369ad049a73a6d978b4648c9c01279c63f37793c784b0da37be3e568b4a8d5e22d578c4648d210756144b165e12c3a788f591e52d5a48 0x87695a53d596c4b0d92d3d4a784f52a2e1da246004d1a93d568b8f55e313c6948048de761ca57886548dd6dac7b4f52a6d7dac8b87552694d5a6b53669e16eac784f5711e1d536a97f5ab21d546c46ce89c02345d87695ee1da57863e6b352c4978825449d8f9abc 0x492253c59479395e753c4a6982948d24e569c00d73793c49780d1a73a4e59bc8f19e293d5c488f192293d6a48048eb357eac89004dab41279cd04927361d526a876966e6ea78b5356a6c159def) z z)
z
z
z
z
z
z
z)
open T8 in
private def bw:T8:=(n (l 0xbcdf345a378b1acd3acd2569246a347b256a2378abce8abc345c235c3467569b89bf23591267bcef015a469b135a5cef48bcacdf89de59bc124748bd345e69ae346a78cd2346013569bd8bcd7bcd234801232478adef478b78bd89cd2347bcde235a69ac5acd35673478acef123469bc25675ade0125cdef125aacde78bc1235 0x56bd0569269a013424691237025a35696bcd68de023659ae56ad056a789c23793bcd569c56de8bde35ad39ad03472acd356a469a79ac79cd278b5cdf235d69adabde89ce59cd236a5aef347c024556aebdef89bc79bc68ce89bd6abc56ac23492369245a234b4bcd5cde6acd59bd59ce012a47bd15ac34690235123a235e247b 0x348b8ade56cd15cd478e569d39ab01371345245c1348369a234a457825ac013a89ad5bcd59af235b38bc38bd79bd5def5abe045a1246247c345b69af235623673abd359a2abd129a029a3abc59ac3568234568be0145467b68bc89be1279abef145a56ef2479245e36ab346c69ce5abc245d456879ab248b69ab59ab9cde349d 0x12480124125c1359459b8cef67bc136a36ad389d7abc3ade5ace459a247a059a0246159a478d48cd8acd67de25ae35ae13569abe123634592abc1467abcd79ad78ab6abd68cd68bd5abd59ad56af4abd489b3479345d246824672459156a156915671479124523ae23ad47cd456a12499cef9ace79bf9acd1379378c8bce126a 0x237b2368256859de3468356d789d79de0234367879ce126926ad29ad568d015c57ac567c15ad89ae239a6ace489d38ab1349 0 0 0) z z z z z z z)
private def aC (i:Nat):Nat:=(bt.get 6 (i>>>5)>>>((i&&&31)*26))&&&0x3FFFFFF
private def aF (i:Nat):Nat:=(bw.get 3 (i>>>6)>>>((i&&&63)*16))&&&0xFFFF
private def ah:Clause:=(1,1)
private theorem an (v:Nat->Bool):H v ah:=by
 cases h:v 0
 ·exact ⟨0,Or.inr ⟨by decide,h⟩⟩
 ·exact ⟨0,Or.inl ⟨by decide,h⟩⟩
private def am (w:Nat):Clause:=
 let tag:=w>>>24
 let a:=(w>>>20)&&&15;let b:=(w>>>16)&&&15;let c:=(w>>>12)&&&15
 let d:=(w>>>8)&&&15;let e:=(w>>>4)&&&15;let f:=w&&&15
 if tag==0 then
  if a<b/\b<c/\c<d/\d<e/\e<f then
   (pt (p a b c) |||pt (p b c d) |||pt (p c d e) |||pt (p d e f),0)
  else ah
 else if tag==1 then
  if a<c/\c<d/\d<b/\a<e/\e<f/\f<b then
   (pt (p a e f) |||pt (p e f b),pt (p a c d) |||pt (p c d b))
  else ah
 else if tag==2 then
  if a<c/\c<b/\a<d/\d<e/\e<f/\f<b then
   (pt (p a d e) |||pt (p d e f) |||pt (p e f b),pt (p a c b))
  else ah
 else ah
private theorem b7 {g:Table} (b0:a9 g) (ab:a6 g) (ax:a7 g)
  (w:Nat):H (val g) (am w):=by
 unfold am;dsimp only
 let pa:P:=⟨(w>>>20)&&&15,L _⟩
 let pb:P:=⟨(w>>>16)&&&15,L _⟩
 let pc:P:=⟨(w>>>12)&&&15,L _⟩
 let pd:P:=⟨(w>>>8)&&&15,L _⟩
 let pe:P:=⟨(w>>>4)&&&15,L _⟩
 let pf:P:=⟨w&&&15,L _⟩
 split
 ·split
  ·rename_i hord;by_contra h
   have f1:val g (p pa.val pb.val pc.val)=false:=by
    cases hv:val g (p pa.val pb.val pc.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pb,pc],hv⟩⟩).elim
   have f2:val g (p pb.val pc.val pd.val)=false:=by
    cases hv:val g (p pb.val pc.val pd.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pb,pc,pd],hv⟩⟩).elim
   have f3:val g (p pc.val pd.val pe.val)=false:=by
    cases hv:val g (p pc.val pd.val pe.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pc,pd,pe],hv⟩⟩).elim
   have f4:val g (p pd.val pe.val pf.val)=false:=by
    cases hv:val g (p pd.val pe.val pf.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pd,pe,pf],hv⟩⟩).elim
   rw [C g pa pb pc hord.1 hord.2.1] at f1
   rw [C g pb pc pd hord.2.1 hord.2.2.1] at f2
   rw [C g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
   rw [C g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
   exact b0 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1,f2,f3,f4⟩
  ·exact an _
 ·split
  ·split
   ·rename_i hord;by_contra h
    have f1:val g (p pa.val pe.val pf.val)=false:=by
     cases hv:val g (p pa.val pe.val pf.val); · rfl
     ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pe,pf],hv⟩⟩).elim
    have f2:val g (p pe.val pf.val pb.val)=false:=by
     cases hv:val g (p pe.val pf.val pb.val); · rfl
     ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pe,pf,pb],hv⟩⟩).elim
    have t1:val g (p pa.val pc.val pd.val)=true:=by
     cases hv:val g (p pa.val pc.val pd.val)
     ·exact (h ⟨_,Or.inr ⟨by simp [Nat.testBit_or,pa,pc,pd],hv⟩⟩).elim
     ·rfl
    have t2:val g (p pc.val pd.val pb.val)=true:=by
     cases hv:val g (p pc.val pd.val pb.val)
     ·exact (h ⟨_,Or.inr ⟨by simp [Nat.testBit_or,pc,pd,pb],hv⟩⟩).elim
     ·rfl
    rw [C g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
    rw [C g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
    rw [C g pa pc pd hord.1 hord.2.1] at t1
    rw [C g pc pd pb hord.2.1 hord.2.2.1] at t2
    exact ab pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1,t2,f1,f2⟩
   ·exact an _
  ·split
   ·split
    ·rename_i hord;by_contra h
     have f1:val g (p pa.val pd.val pe.val)=false:=by
      cases hv:val g (p pa.val pd.val pe.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pd,pe],hv⟩⟩).elim
     have f2:val g (p pd.val pe.val pf.val)=false:=by
      cases hv:val g (p pd.val pe.val pf.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pd,pe,pf],hv⟩⟩).elim
     have f3:val g (p pe.val pf.val pb.val)=false:=by
      cases hv:val g (p pe.val pf.val pb.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pe,pf,pb],hv⟩⟩).elim
     have t1:val g (p pa.val pc.val pb.val)=true:=by
      cases hv:val g (p pa.val pc.val pb.val)
      ·exact (h ⟨_,Or.inr ⟨by simp [pa,pc,pb],hv⟩⟩).elim
      ·rfl
     rw [C g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
     rw [C g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
     rw [C g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
     rw [C g pa pc pb hord.1 hord.2.1] at t1
     exact ax pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1,f1,f2,f3⟩
    ·exact an _
   ·exact an _
private def a3:Nat->Nat->Clause->Clause
 | 0, _,acc=>acc
 | fuel+1,code,acc=>
  if code==0 then acc
  else
   let c:=code&&&2047;let v:=(c>>>1)-1;let s:=(c&&&1)==1
   let ab:=if s then (acc.1 |||pt v,acc.2) else (acc.1,acc.2 |||pt v)
   a3 fuel (code>>>11) ab
private def Q (code:Nat):Clause:=a3 32 code (0,0)
private theorem aH {v:Nat->Bool}: ∀f cd a,H v a->H v (a3 f cd a):=by
 intro f;induction f with
 | zero=>intro _ _ h;exact h
 | succ k ih=>
  intro cd a ha;unfold a3;dsimp only;split
  ·exact ha
  ·apply ih;split
   ·rcases ha with ⟨j,⟨hj,ab⟩ | ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inl ⟨by simp [Nat.testBit_or,hj],ab⟩⟩
    ·exact ⟨j,Or.inr ⟨hj,ab⟩⟩
   ·rcases ha with ⟨j,⟨hj,ab⟩ | ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inl ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inr ⟨by simp [Nat.testBit_or,hj],ab⟩⟩
private def ag:Nat->Nat->Clause->Option Clause
 | 0, _,s=>some s
 | fuel+1,code,s=>
  if code==0 then some s
  else
   let c:=code&&&2047;let v:=(c>>>1)-1;let ab:=(c&&&1)==1
   F (addLit s v (!ab)) fun s'=>ag fuel (code>>>11) s'
private theorem b4 {g:Table} (hm:I g): ∀fuel code acc s,J (val g) s-> ¬H (val g) (a3 fuel code acc)->R (val g) (ag fuel code s):=by
 intro fuel;induction fuel with
 | zero=>intro _ _ s hs _;exact hs
 | succ n ih=>
  intro code acc s hs ab
  unfold ag;dsimp only
  unfold a3 at ab;dsimp only at ab
  split
  ·exact hs
  ·rename_i hne
   rw [if_neg hne] at ab
   let c:=code&&&2047;let v:=(c>>>1)-1;let b0:=(c&&&1)==1
   have b1:val g v= !b0:=by
    cases hv:val g v<;>cases ax:b0
    ·exfalso;apply ab;apply aH
     rw [if_neg (by simp [c,b0] at ax;simp [ax])]
     exact ⟨v,Or.inr ⟨by simp [Nat.testBit_or,v,c],hv⟩⟩
    ·rfl
    ·rfl
    ·exfalso;apply ab;apply aH
     rw [if_pos (by simp [c,b0] at ax;simp [ax])]
     exact ⟨v,Or.inl ⟨by simp [Nat.testBit_or,v,c],hv⟩⟩
   exact G (K hm hs b1) fun s' b2=>ih (code>>>11) _ s' b2 ab
private def aR:List Nat:=[0x4567,0x5689,0x569a,0x579a,0x589a,0x678a,0x89ab]
private def ao (s:Clause):List Nat->Option Clause
 | []=>some s
 | q::qs=>F (af s q) fun s'=>ao s' qs
private def ar:Option Clause:=F (addLit (0,0) (p 6 7 8) false) fun s=>
 F (addLit s (p 7 8 9) false) fun s=>
 F (addLit s (p 5 6 7) true) fun s=>
 F (addLit s (p 8 9 10) true) fun s=>
 F (addLit s (p 3 4 5) false) fun s=>
 F (addLit s (p 10 11 12) false) fun s=>
 F (addLit s (p 5 6 8) true) fun s=>
 F (addLit s (p 7 9 10) true) fun s=>
 F (addLit s (p 4 5 7) true) fun s=>
 F (addLit s (p 8 10 11) true) fun s=>
 F (addLit s (p 5 6 9) false) fun s=>
 F (addLit s (p 6 9 10) false) fun s=>
 ao s aR
private def initState:Clause:=ar.getD (0,0)
private theorem b9 {g:Table} (hp:O g) (hm:I g): ∀qs s,J (val g) s->R (val g) (ao s qs):=by
 intro qs;induction qs with
 | nil=>intro s hs;exact hs
 | cons q qs ih=>
  intro s hs;unfold ao
  exact G (aI hp hm hs q) fun s' ab=>ih s' ab
private theorem ba {g:Table} (hp:O g) (hm:I g) (ha:aj g):J (val g) initState:=by
 have ab:R (val g) ar:=by
  unfold ar
  refine G (K hm ⟨by simp,by simp⟩ ((C g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 10 11 12 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2)) fun s hs=> ?_
  exact b9 hp hm aR s hs
 unfold initState
 cases h:ar with
 | none=>rw [h] at ab;exact ab.elim
 | some s'=>rw [h] at ab;exact ab
open T8 in private def ml0:T8:=(n
(n (l 0x1b9 0x47 0x2c0 0x35c 0xe8 0xea 0x1a3 0x1b5) (l 0xd6 0xd8 0xda 0xdc 0x8f 0x99 0x22 0x24) (l 0x26 0x182 0x1f0 0x190 0x1fe 0x282 0x46068f11166a27 0x46068e6ca222ab) (l 0x1a3c4455488052803340056150d0 0xd1c018d1 0x1181a3c4455510852002 0x68e00cd0009 0x230347888aa8d823614864c01009 0x46068f111552bc3608d91c0a4 0x68e02507015 0x68e00c50809) (l 0x10a4727ec0721e 0x45e3a80d02da27 0x68e02451815 0x11822f45088a8ecc99a1 0x22f3478a11156c2d05a400c042d7 0x4608bd16a29450 0x11822e34783e0257a444 0x347012bd16c2d05a40088b20e) (l 0x23045e080750010cc55416d1c993 0x1178ea38f22c4e5008a3 0x45e68e0257a2d414a4cdb8b72 0x22f1d61a08ec52993 0x25527416a0a0 0x22f34788a1f4661d60a264cc6a27 0x45e5b01f466238 0x1181a3c510111116a802) (l 0x4608bcd1c044445aa00d79238 0x68e022222d75aa00c8b0cc473182150a1 0x4608bd1722d452 0x23045e68f14404444 0x45e68e021c78033a87591c993 0x11822f0400131146823b00464c52015 0x22d45142402222b8f472bd852ad3 0x8c117a2e45a) (l 0x13971a008669b1 0x45b32662c010210fa5fcd833f 0x8bd1722d80888a64cd51ac3608e8019a0 0x83266b0cf0a5 0x80066c01f10e2183402c193 0x10d1801ad91ec8e8d0b8f 0x43460068e9c70d0214430d803e 0x86085470e39c6ad2))
(n (l 0xe3d1dad9 0xd138d1 0x223045f21400cd005a07c6490838c 0x35af1822f8082146802d192 0x880850ce326e341f1068a27480a97f144804be93f2068eccd003 0xa842004100680a3 0xe340a8420046862fad8 0x21a025c4a93) (l 0x234243e300cc 0x468466a3b 0x48425246c165ad14001b1ac006 0x234318066809 0x2d908718004002 0x21c60430ce0d621a0108056c0a5 0x43430110032d8326ae80917e 0x10648030b4) (l 0x87180018f7 0xb00b 0x8303f 0xd00f 0x5704d 0x87908 0x5c057 0x34840) (l 0x60041 0x84041 0x10015 0x5a053 0x638c2 0x8790a 0x12da56 0x2c83a) (l 0x4183a 0x5d059 0x61043 0x66043 0x85043 0x8790c 0xeb9d4 0x12da58) (l 0x5e05b 0x36844 0x4b844 0x62045 0x67045 0x86045 0xa10d1 0xce98c) (l 0x1501af 0xd099e 0x1069e2 0x1079e2 0x110a1e 0x152aa2 0x1a0b3e 0x1fbbf4) (l 0x113a1e 0x155aa2 0x1a3b3e 0x10f1b1 0x1511b1 0x11ca34 0x15eab8 0x169ace))
(n (l 0x1c3b82 0x110a0e 0x113a0e 0x113a20 0x155a92 0x155aa4 0x1101b3 0x1521b3) (l 0x109a10 0xc9938 0x113211 0x155295 0x11b211 0x11d237 0x11c213 0x11d239) (l 0x1ad359 0x16cad6 0x1c6b8a 0x22ec5a 0x92058 0xa10ba 0x9205a 0xa10bc) (l 0x11a174 0x11c18e 0xc0a809 0xc04853 0xc0790f 0xc079d7 0xc07a5b 0xc07af7) (l 0xc07bad 0xc2c80f 0x6c018c3 0x3340182f 0x1467833 0x20817 0x5c849b1 0xb64799a9) (l 0x21819 0xe0408a5b 0x2281d 0x11383f 0x15583f 0x1fe83f 0x6841fabf 0xe241fa93) (l 0xb64839b1 0xe34839b1 0xe36309a7 0x2487815 0x240a9d7 0x240aa5b 0x240aaf7 0x240abad) (l 0x240a85b 0x84048c5 0x33c04835 0x6380f 0x87c8780f 0x43d5180f 0x43dfa80f 0x3d669d7))
(n (l 0x3db49d7 0xe0407a5b 0x3e28af7 0xec078d1 0x2181b 0x33417a27 0x33417aab 0x33417bfd) (l 0x4c1e8d1 0x2281f 0x6b56c8fb 0x6b5c68fb 0x113841 0x155841 0x1a3841 0x1fe841) (l 0x104d0abf 0xe2420a93 0xb64849b1 0xe36309a9 0x63815 0x5487bf5 0xf40a8d1 0x22821) (l 0x3455583b 0x113843 0x155843 0x1fe843 0xe36309ab 0x113845 0x155845 0x1a3845) (l 0x1fe845 0x114d0abf 0x435c69b1 0xe36309ad 0x16ba27 0x1b9a27 0x214a27 0x1c5aab) (l 0x220aab 0x22db47 0xb64d0a3b 0xe34d0abf 0xe3d6aa0f 0x11156aa0f 0x83e2fb71 0x118549b89) (l 0x16c9b3 0x1c69b3 0xb5dc7a21 0xb5e22a21 0xe2e30aa5 0xe34d8c61 0xe3e30ad1 0xe3d69c61) (l 0xb65c7c61 0x100f00d 0x800300b 0xc1f04d 0x141f051 0x1c2983e 0xc1f077 0x8278ae))
(n (l 0x82a8ae 0x2420053 0x10007859 0x1002d813 0x242007d 0x10007883 0x100268a1 0x10009885) (l 0x10051851 0x202b8b4 0x144070ba 0x27c070ba 0x3302882e 0x3302b82e 0x1345e012 0x13467032) (l 0x34026838 0x542105b 0x5421085 0x14c210a3 0x10852859 0x2840a0bc 0x802c8c4 0x284100c4) (l 0x1641a0ce 0x20c1a0ce 0x2841a0ce 0x14c6803a 0x1f46803a 0x2846803a 0x1f49f18b 0x1105285b) (l 0x28c6803c 0x16ca017f 0x64c52974 0x64c52942 0x5fd1b9e2 0x8e4c69e2 0x804d023a 0x68142abe) (l 0xb44d02be 0xb4cd02be 0x83942ad4 0xaf5072d4 0x8816b285 0x8815ead6 0xb6142a34 0xe1cd035a) (l 0x839c2b70 0x839c3b70 0xc85c4292 0xd65c4292 0xdbdc4292 0xe3190ab8 0xdbdc62b8 0xe39acace) (l 0x118207b82 0x109a26 0x898c9a39 0x14baaa 0xaa8c9abd 0xaa969a01 0xaa96ca37 0xd18c9b59))
(n (l 0xd1900b6f 0xd19c3a85 0xd19baa37 0xd19c6abb 0xaa96ca39 0xd19baa39 0xd19c6abd 0xd19c7ad3) (l 0xff22fb6f 0xff230b87 0x1176222d6 0x118215b8a 0x540b007 0xc0781c 0x64618f2 0x43c79011) (l 0x1f8f2 0x1f8f4 0x1f8f8 0x698d083f 0x83c1fa14 0x3d80990f 0x3d8198cf 0x208f6) (l 0x43c078fa 0x334178fa 0x208fa 0x33417908 0x104d09a8 0x3d0b1d7 0x1050b20f 0x3f06883b) (l 0x218fc 0xd4850cf 0x3448503b 0x10cd09aa 0x7482ca11 0x74841a13 0x335139d2 0x9582ca95) (l 0x1654aa60 0x10d4e293 0xf4860d1 0x22940 0x6b0d0845 0x6b0c986d 0x7510885b 0x75109885) (l 0x89cea0cf 0x1150d20f 0x961558cf 0xa4c22a9e 0xbd042b33 0xff5d50cf 0x344eb227 0x75852a13) (l 0x3452d2ab 0xe357b1af 0x345d63fd 0x1139e2 0x113a1e 0x878d0a3b 0x155aa2 0x6855faa2))
(n (l 0xa896aa0f 0x155acc 0x6855facc 0xe259f293 0x1a3b68 0xe25b4293 0xe34d8b68 0x1a3b80) (l 0x685adb80 0x83db8b80 0xdcd10b80 0xdd4d8b80 0x1febf4 0x1fec1e 0x1fec36 0x6c62ec36) (l 0x838c9a39 0x109a20 0x880c9a39 0xdd51cb82 0xfda30b85 0xfda30b87 0x117db7c38 0xdd62fc40) (l 0xe362d461 0x10e30003 0x21c60 0x10cc9002 0x10cc938f 0x866491886a538110020a4 0x866491bb55142a71f80b4 0x10d69b8d) (l 0x21992 0x43 0x6b 0x18 0x1a 0x1b071cd180423a3420f80190a 0x12ff451815 0xb06c0049a107c0850000e) (l 0x71ab6452c61 0x14a050261ec 0x38901268149803 0x1c58a5712024682d102868050840 0x46071edd4d0ad1 0x8c0dd4d0b47 0x1c6ad914a024d80d0 0x240a8bc34116dada3a) (l 0xe2d1c0a536034486a925a205cf690e 0xb00246883d474b491a4456b60c99d36f 0xa501234409004 0x2387120248410c5a228cce0d1 0x71ab6452809 0x46067ec0e2f450 0xe356c8a5 0xa596ca3614864d5e38f) (l 0x38d14868230bfc 0xe356c802 0x8d8108593606340410a 0x1c6ad904216630809 0x38d5b3185428a1 0x1b25b200c109ad 0x71a2923083f 0xc68bfd))
(n (l 0x1c6ad9 0x1c6ad3 0x71a29230347 0x38d0048e0040cc 0x1c7aba0041656b98d0128691ba350286790610d 0x38f574b5c04a1e46e050fd90c 0xfb0c4434038f2 0x38d574b5cc68092188dc0a21e) (l 0xe362d84d2f65f4848a257e054b9009 0x71a29230002 0x1080286c0c6808 0x1c780301233d0d821 0x71a29230108 0x5b1181a32ba0065ecc6a1e4708600417e 0x71a2923021e010750bf814 0x1c68a48c0b5c0497f) (l 0xe34524602f6634e921e 0xe34524606d0020bfa1e 0x38d1491800497f 0x1c68a4 0x87bfd 0x43c10bf5 0x15e21e0128e410803 0x1c6c61) (l 0x71a2108721e 0x2a634c900344edc05db47 0x1c6808 0xe351cc5e6e2838633f4 0x161fa90f 0x11822f45a 0x2c0c7 0xe350f015) (l 0xb03e07d10f 0x38d8be10113815 0x1c6a39 0x160ebb69 0x1c69d7 0x71a00d6b90d 0x1c6803 0x38d07a01cea10c) (l 0x38d 0x2be 0xf452993 0x14a6482284000443866460 0x5299208a3f07d0d1 0x8a340bfc60 0xc904553c00d1b461 0x294c9045) (l 0x8c2e3d07841 0x3d57b1840980f41e78c0a38f 0x3d14b184bf80401ea791b814 0xf452c612fe04c0129e70c8dc0aa26 0x3d3251840980201e1011b227 0x1e8a58c25fc02002 0x296309d63c078d138a2 0x294c946100800c1f2cd710460071e041e78c7ea27) (l 0x324054422ab71003850a365b2b4c5da56 0x1e8a58c25fc022ab 0x30771850f3f4554a714f21831ae3907237 0x603a30aa27e8a714f18d71c8391b0a5 0x8c264c1daaa340345b732070c635fa291 0xe31a64ccf285716b6230802 0x1642d28554518401b8f 0x164d005a54600dc7c61)))
open T8 in private def ml1:T8:=(n
(n (l 0xe31a67951802 0xc685933c05001aab 0x59006024ea227 0x59006025d53fd 0x430683fc5ae33e30b8f 0x164c999f04200c1e809 0x3268e0d0c60 0x18d32620cd0a39) (l 0x18d0122151c0178c278d55835 0x38c68a4 0x1c63630abd0d8169c58d007a8496b808 0x314208555809 0x718d324aadc40bb2307ed2d220 0x718d8c2649558bb14646167a21 0x1c634d0461 0x3b2fe00cd0c60324054a18bb) (l 0x6684d8a57 0x718d 0xc61a132616630c5c 0xe342b60ea193 0x1a13c6014518a4066cc9c7c61 0xe3420d40a0a5 0x342b601a8a3148891c0b322ba02457b8e 0x1c6856c005) (l 0x1c6856c009 0x1c6856c38f 0x1816 0x401e 0x7b10b 0x29834 0x1491a1 0x1c3abc) (l 0x16cb8f 0x23045d 0x102e 0x15d17a 0x15d17c 0x15e18a 0x15d17e 0x15e18c) (l 0x2302b4 0xc92bc 0x2302ba 0x2302bc 0x18c3 0x87c0190b 0xa8c0190b 0xcfc0190b) (l 0xfd40190b 0xb34019d3 0x107c019d3 0xe0401a57 0x1185c0a57 0x1f9a1 0x209a1 0x229a1) (l 0xa85b 0xa885 0x298a3 0x52859 0x575189e2 0x190ab8 0x618f2 0xc7c10b))
(n (l 0x9605e99d 0x6852c0cf 0x68468a5a 0x1511a1 0x1661a1 0xd014610001015 0x1c6856c226 0x71a1) (l 0x6800197f0123414a460 0x57a00c0490c754e2e30a38 0x1c00cc90a5 0x36b318450a8543cfd14e29e462b550715f 0x6d66308a1544a154f009 0x230b880b6dbc1aa01 0x7003 0x7460) (l 0x396caaa 0x1c148fd1b0880431a3238 0x38290097f88c0fd2d93609650f021 0xe41ce381aaaa 0x3907015 0x395aa0e 0x20f556025080cf 0x291168be8e500a26) (l 0x3907aab 0x8c283c04853 0x118507841 0x11855ab8b0b657c04a11 0x395aa27 0x1cad40ea1f 0x72b5 0x400e) (l 0x193880685b82d7 0x5e14c3ea0141c8e16baab 0x20010a4 0x3c29b8b8c24652d1a1 0x2029a0f7171848cad5 0x364b5e302ab 0x4002 0x21073fd) (l 0x420e 0x2029ad5 0x2029a27 0x8 0x28a30853 0x220470aadc40580b68dcd0258 0x83955815 0x5f1850099300e839b9aab) (l 0x25a3084d41ce2c0785b5b28d8682a3 0x5146109aaa85205b5b2a88cf10e 0x1185909313c6101558a444e3401c815 0x8c264d07aab47016c19b8e 0x1185c58580b689cd02a3 0x46124a16d13b85 0x8c264c268177161602da39 0x46150a1340bb8b0b016dc7aa3) (l 0x230a0f0b016dc7ad7 0x10a2 0x85a0a59 0x11855580f2302f5b79fb 0x518507192 0xa38c264dc58a5 0xa30a0e 0xa30aab))
(n (l 0x41e0841e8d1 0x1461 0x8c0e24bf883 0x4e240aa93 0x2 0xe 0x59 0x1d7) (l 0x15 0x45 0x20 0x10d 0x1d5 0xd1 0x38e 0x2d9) (l 0x20e 0x2d5 0xa5 0x5a 0x226 0 0 0) z z z z z)
z
z
z
z
z)
open T8 in private def multiLits:T8:=n ml0 ml1 z z z z z z
private structure BR where
 wi:Nat
 cur:Nat
 rem:Nat
private def BR.at (t:T8) (wi bit:Nat):BR:=⟨wi,t.get 9 wi>>>bit,1024-bit⟩
private def BR.read (t:T8) (br:BR) (w:Nat):Nat×BR:=if w≤br.rem then
  (br.cur&&&((1<<<w)-1),⟨br.wi,br.cur>>>w,br.rem-w⟩)
 else
  let ax:=br.rem;let ab:=w-ax;let b0:=br.wi+1
  let nw:=t.get 9 b0
  (br.cur |||((nw&&&((1<<<ab)-1))<<<ax),⟨b0,nw>>>ab,1024-ab⟩)
private def aS (t:T8) (br:BR):Nat×BR:=
 let (b1,br):=br.read t 1
 if b1==0 then br.read t 9
 else
  let (b2,br):=br.read t 1
  if b2==0 then let (x,br):=br.read t 10;(512+x,br)
  else let (x,br):=br.read t 13;(1536+x,br)
private def aW (t:T8) (br:BR):Nat×BR:=
 let (d0,br):=br.read t 1
 if d0==0 then br.read t 6
 else
  let (d1,br):=br.read t 1
  if d1==0 then let (x,br):=br.read t 10;(64+x,br)
  else let (x,br):=br.read t 11;(1088+x,br)
private def aT (t:T8) (br:BR):Nat×BR:=
 let (p0,br):=br.read t 1
 if p0==0 then br.read t 6
 else
  let (p1,br):=br.read t 1
  if p1==0 then let (x,br):=br.read t 7;(64+x,br)
  else let (x,br):=br.read t 10;(192+x,br)
private def N (t:T8) (ci:Nat):Nat->Clause->BR->Option BR
 | 0, _, _=>none
 | fuel+1,s,br=>
  let (b0,br):=br.read t 1
  if b0==0 then
   let (r,br):=aS t br
   match a5 s (am (aC r)) with
   | none=>none
   | some none=>some br
   | some (some s')=>N t ci fuel s' br
  else
   let (b1,br):=br.read t 1
   if b1==0 then
    let (delta,br):=aW t br
    if delta<ci then
     match a5 s (Q (multiLits.get 9 (ci-1-delta))) with
     | none=>none
     | some none=>some br
     | some (some s')=>N t ci fuel s' br
    else none
   else
    let (b2,br):=br.read t 1
    if b2==0 then
     let (r,br):=aT t br
     match af s (aF r) with
     | none=>some br
     | some s'=>N t ci fuel s' br
    else
     let (code,br):=br.read t 11
     let v:=code>>>1;let ab:=(code&&&1)==1
     let ax:=match addLit s v (!ab) with
      | none=>some br
      | some sSub=>N t ci fuel sSub br
     match ax with
     | none=>none
     | some br'=>
      match addLit s v ab with
      | none=>some br'
      | some s'=>N t ci fuel s' br'
private theorem bh {g:Table} (hp:O g) (hm:I g)
  (cK:a9 g) (cI:a6 g) (cJ:a7 g)
  (t:T8) (ci:Nat)
  (cH: ∀j<ci,H (val g) (Q (multiLits.get 9 j))):
  ∀fuel s br ax,J (val g) s-> N t ci fuel s br=some ax->False:=by
 intro fuel;induction fuel with
 | zero=>intro _ _ _ _ h;cases h
 | succ n ih=>
  intro s br ax hs ab
  unfold N at ab
  generalize cM:br.read t 1=p0 at ab;rcases p0 with ⟨b0,cE⟩;dsimp only at ab
  split at ab
  ·generalize cR:aS t cE=pi at ab;rcases pi with ⟨r,cC⟩;dsimp only at ab
   have ha:=aJ hm hs (b7 cK cI cJ (aC r))
   cases bx:a5 s (am (aC r)) with
   | none=>rw [bx] at ab;cases ab
   | some o=>
    rw [bx] at ha ab
    cases o with | none=>exact ha | some s'=>exact ih s' cC ax ha ab
  ·generalize cN:cE.read t 1=p1 at ab;rcases p1 with ⟨b1,cC⟩;dsimp only at ab
   split at ab
   ·generalize cQ:aW t cC=pd at ab;rcases pd with ⟨delta,cD⟩;dsimp only at ab
    split at ab
    ·rename_i hlt
     have ha:=aJ hm hs (cH (ci-1-delta) (by omega))
     cases bx:a5 s (Q (multiLits.get 9 (ci-1-delta))) with
     | none=>rw [bx] at ab;cases ab
     | some o=>
      rw [bx] at ha ab
      cases o with | none=>exact ha | some s'=>exact ih s' cD ax ha ab
    ·cases ab
   ·generalize cO:cC.read t 1=p2 at ab;rcases p2 with ⟨b2,cD⟩;dsimp only at ab
    split at ab
    ·generalize cS:aT t cD=pp at ab;rcases pp with ⟨r,b3⟩;dsimp only at ab
     have hq:=aI hp hm hs (aF r)
     cases hpq:af s (aF r) with
     | none=>rw [hpq] at hq;exact hq
     | some s'=>rw [hpq] at hq ab;exact ih s' b3 ax hq ab
    ·generalize cP:cD.read t 11=pc at ab;rcases pc with ⟨code,b3⟩;dsimp only at ab
     let v:=code>>>1;let bc:=(code&&&1)==1
     have hv:val g v=bc:=by
      by_contra cL
      have cG:val g v= !bc:=by cases cU:val g v<;>cases cT:bc<;>simp_all
      have cB:=K hm hs cG
      cases ha:addLit s v (!bc) with
      | none=>rw [ha] at cB;exact cB
      | some sSub=>
       rw [ha] at cB ab;dsimp only at ab
       cases cd:N t ci n sSub b3 with
       | none=>rw [cd] at ab;cases ab
       | some br4=>exact ih sSub b3 br4 cB cd
     cases cd:(match addLit s v (!bc) with | none=>some b3 | some sSub=>N t ci n sSub b3) with
     | none=>rw [cd] at ab;cases ab
     | some br4=>
      rw [cd] at ab;dsimp only at ab
      have cA:=K hm hs hv
      cases cF:addLit s v bc with
      | none=>rw [cF] at cA;exact cA
      | some s'=>rw [cF] at cA ab;exact ih s' br4 ax cA ab
private def aq (t:T8) (ci:Nat) (br:BR):Option BR:=
 match ag 32 (multiLits.get 9 ci) initState with
 | none=>some br
 | some s=>N t ci 5000 s br
private theorem be {g:Table} (hp:O g) (hm:I g)
  (bc:a9 g) (b2:a6 g) (b3:a7 g)
  (ha:aj g) (t:T8) (ci:Nat)
  (b1: ∀j<ci,H (val g) (Q (multiLits.get 9 j)))
  {br b0:BR} (ax:aq t ci br=some b0):
  H (val g) (Q (multiLits.get 9 ci)):=by
 by_contra bx
 have ab:=b4 hm 32 (multiLits.get 9 ci) (0,0) initState (ba hp hm ha) bx
 unfold aq at ax
 cases h:ag 32 (multiLits.get 9 ci) initState with
 | none=>rw [h] at ab;exact ab
 | some s=>
  rw [h] at ab ax
  exact bh hp hm bc b2 b3 t ci b1 5000 s br b0 ab ax
private def D (t:T8):Nat->Nat->BR->Bool
 | 0, _, _=>true
 | k+1,ci,br=>
  match aq t ci br with
  | none=>false
  | some br'=>D t k (ci+1) br'
private theorem b6 {g:Table} (hp:O g) (hm:I g)
  (bx:a9 g) (b1:a6 g) (b2:a7 g)
  (ha:aj g) (t:T8):
  ∀k ci br,(∀j<ci,H (val g) (Q (multiLits.get 9 j)))->D t k ci br=true-> ∀j<ci+k,H (val g) (Q (multiLits.get 9 j)):=by
 intro k;induction k with
 | zero=>intro ci _ ax _ j hj;exact ax j (by omega)
 | succ k ih=>
  intro ci br ax ab
  unfold D at ab
  cases hc:aq t ci br with
  | none=>rw [hc] at ab;exact Bool.noConfusion ab
  | some br'=>
   rw [hc] at ab
   have b3:=be hp hm bx b1 b2 ha t ci ax hc
   have b0: ∀j<ci+1,H (val g) (Q (multiLits.get 9 j)):=by
    intro j hj;by_cases bc:j<ci
    ·exact ax j bc
    ·have:j=ci:=by omega
     subst j;exact b3
   intro j hj;exact ih (ci+1) br' b0 ab j (by omega)
open T8 in private def ad0:T8:=(n
(n (l 0x79141c1436ccb8fa201807a42b0001106a205801ea614a6263400e596000044003c0a654050f9a198399e42c730c380a2e06a08c04d807281f581889e0b4c981a0640c5439221e54402d5400290128126441180423351c6da0660681906128965329144a04f2713498632cb3196512892482398ab18c558a4421908825f24f8a 0x38da26321839868608dd0060b4190a80120d81008d336230a906a2288360800d0cd0621b80dc050fb234d0c8323c860cc1cc3429c6d1319a48243ea8822e04000034510880c5a1040e01a0114252200000199832a01ea3ad0ac221a080a0908819933019eb2a0208a00cc2081c0007078c00481001b00a0ce4240fc01c8660e6 0x168513ccde378c8c504580d032182c990b8a82f26331017004314050c42a6074808488a08d00a0cc61913012402192a9220fba1cb609121ba00c16832024234028332220242882700243182374018a50c60000a1398242888e0f30c9bc1a82d1bc0c80e00078e61a14e36898c242340282606c3080485102637c3f0331bc0c85 0xe024a245e6aa15219fe1d0840e01b04023045c1780a032167a980b80201402a98a074548c4172c24105ba631468f1027f331eb323c92032ff1b7c3f001f90c1cc0070510269c20b48b110fbf0a03198de0640700d11144c86087528142ac028010000fe04c1b8e011e09fe19aa8aeb8003202500203caa039699147d02c380d4 0x6b2050340126aa059464c8f5611904a09c2a81211a0147204505e5601b00208068636186100028c502e31005d0087e90e00519992435502cb3a3a51bf049500b8021240bc62179c5ca98a91246700b80218811594cab852122298105d0f733de52c2250082008178ab0e00a2efca92ba88490c874805008238c55831220e205 0x91a28c225009f2100f0b267b844aa0007bfc88264c1ce2a3fa94228f8b430db44c71039a58a3105291a18e05cd4d92e9575c1840200000484124124f0d94fe28a80ca630250ac67c0000f0c83a55174792d6c433c1b08184020d740192b7ed0a61e0bc0115502e2bae6182c86a550378643e46591400205e114108c502e31001 0x801b9041c8806e115202500afccd44930a209c1811d000124c43701b80a0e247424824548a52f3100a70c872c9451a0d0090a60840dc10055238234100bd71c0aa234563c243245300505c4008405642b02912203c28033ba9c321cc82441b9a0005dde6620db4a91e267f8208860329903fe86e5e71b0c42a4608dd00615836 0x904e380cfc0cc0910990c1cc341b88b20309e0a81c846093f3288090620306a1240239404e262402a04a20345001b40d22091e038068321d94064a24067e0662d1ff1b7c6f0dc040000e71d08b5fa9c01b67944b16869a190c1024427590282443205014c0a42209804f8dbe5640001e0c845056859379990130091904a0b407) (l 0x91b86bbb70100b9d08092382d6e7f0241c88c8270aa10c80dbc0e61c034484680743286fa811688900342b41bc96570481735338c040cc0d021c46a3501cc4443a0e02106ea8f91e072383380840b9a9e664922c0c89c808298ae0e00d82006218605c0100a06e406524006c028720ae2ae148105ca01282081c092c51f65041 0x268860e6453b040515655473f0332f2003b842c84884f331c849003fa0cc3018b40d0618c878e8408d924f04e304e2441c88048530400685caa8e70a1280fa6400f00002601122370c8f048e52b61c088232c079320075150323c001902881c06a38cedc1820e21681a163317210c319101c0a9bc39c7ca44250410a23940088 0x72290810a608a00d97984801e0a2708218e739887d020a0621d122b1c900306a1bab46478078794790f052090e3d112002338d1f581889e05c310020140dc919200525686504d7140c870810748991212014865079ab9580040e40b431280410c40140b8020920a00a0747215806c0082001d3430b3d1b71b841145c12144380 0x4404c02c420c482070147ce64332f227f9fc09072158094138550862e7a623e32c6302102e0080487194c09514814887b8941883c928271901cab4a5600913058083816c73564108d23c58f1341145c224000c843cd215804e3200103003a686a523431c0b9a9d44ca0080480a248237e000fe012862410e11d01343504f7738 0x28620e947420b80201469c0e8b1a26050fc674c8d654a46863817353b0e24ca0080480a2480000251fc39d0e01681c05006868d25b2202075f982414045ce4840d835032a71c2897018b40d141986320020a0da409739210360d408a9c6ca2594c1480212208458d1ac420a2064647866b405cc880202640a03a6682980205c2 0x804e9d01da84e320000020b2540600740716871d24239c46dc1204eb481da84e1282a0300ec40f3523083891d68cc0280e08dfb20000ca092c8338e3a015c847388339c88214e91401b06a4c400f7082186473d0806f41c56f3962130e2c41486406816901de6c304a0001b3324e70423a903eb502462d0380481280f0640686 0xe801413c38b98049a99c60200a489784ea0e4092c90c1ceb26478703f033182000ee102420613ccc721248354188ca3140b8490100901449029829004244d482120b4410380a3e7f024104e42b0138550862e7a623e32c6302102e00829812a2902910f71280f34a00809105094a04691e070ac8a2fa902240021e1d68c80474 0x47400a0e243012d9278621cc1940481735338c040e7a144bcb39d333248120c8f708219de902c12131c87e066070a0c03f01f6a9050594001d172d9c90031731a8020c214a048793b93c661010093543a43ffc1a51e0d227b840a464801495a194135831f121205a48af280411201a626564517d4907a50d44720361201000e8) (l 0x6bcb904079a82135a5004048828411a478b438a00d83514a5645170e1092321dc20871d03308a07d008308528121e4ee4f198404024d50e90241ffeb439400692408f112173570a4082e50092d20115e1d1722e0523a0011a802a4700923280900f09bf209a802a4900d3132b2b43924145d430823c10d872090012c1b646007 0x154c80000081801d34308b9c08506c328490480a2481044a154218b98e6003964241de8f15099942482405124082ac04a4288aa10c0d815a02b1cd79f010530520844887f0aa0042406c390ac00ac360449220a4740020fe084d311f1963181081700402438ca604a8a40a443dc000a00d8ca1d38a1993422878044a1e282442 0xc04c2ab1cb1a969323cb2f626e7b9661118504702701e254d80192658000c8266015686304a058e592939eb0cc6a578ae87b268d93ae1af1ca6b82b881031459655769d88003f80102662652160578ea0305ad1281eaa500045787a228b20f5815c10e4e52653260f340104c05eb561e4a1741720b5058b52782859690740272 0x930b181ba2581e0e40a40802f0a63805abc9e39848d22c364c56b4b9542985a05c0000f151a5839162283d9161122f46024581c1b3464c1200a97be5d621d8030f62007b98d43e502eabe6048251d05c9c86d4348315e10a1399f0bc219a0d103683549515a06484a32c0000f0c80261a20cd14486509c8611ee982cc60251 0x72932c8c4a8928290fd449645b9887588003847e221067bd8c261b403609cdcf924c0fb5630961c80f01005e148aa867003540ce110580100fa4c969709e0460f795464b08001228670ae0a0e9576424e146da072c23600c3d880188625373c895c93851930b181ba2581e0e40a40802f1c01ffe71824d905a2c26cc588002a3 0x7508a8e77da8cc00a0041115848b04f0fadb3710d2048a6040109082a1e5a70e81903f88221d47ea6601fa0f96a8023620259066b87e83e41ea6601d260c364250067259270e41ccd91650a31792b00e5670e2209ce343dc0280a13881fe6d19359884010e67fa20cfe5f919dc3c5170035dc8148a05503b41d20791184a9c98 0xc2b92f3720988b66e0b483601e13430e25461625a59fdc2f97004ed054252019564f4116dc125345c4881a37c3ced060624203fc029709e6500356e40155afc474830ae08c9984b4db1b525a384eec2234d16cd71722251910341e22a910ae8c015f0f24037f8dbe4b4b3822288116487d1cc0fd5980284a25807caa069ca2b0 0xd8ef1aacb600692e2b461a0cabc216ab34290a29b3979b802e484a8a93b81cd2e13cca010382404500914a138242769b904c439c5090046810851725c096ab80a2abc5a813914013509e913dd0cc06c20e85040f02cf3f0b32d220c2b88125e6e0b4913a1b11324192041412cc4192f00adacee27add16a04e45004d4b32d220) (l 0x706b00ed00a48cad0801ca00a81ffd9819bae919202f7281e24629306ece01bc03421eba300d4005e8fe40d58c145e80658b93c04390ae96a21aaa2d080acad67001552188d22d498129013a6b44efc46de2d516232b420b40545d1a5cde005af27e3be01e14426859ae8ec1280a6ad049814d080a48406f44b9bc1d8025d74d 0x7089e5195ac1ec2877e236e8c2acb54d868ba4596067940e355b9ad7e6711548a2171307c41ec19c3c9089809410a003e86244d3cc9482da4495b06cb078f1ad015125c2b87fbbc07a9be05a4f33820b29e4002e0f10a70c34be1058252058e88ae10f42523cce082ca7900f02cfaab70c0a74414688a24668584200544971c6 0x9124686342b24890aaada5ac189235e30a48524086043715df2e85c2683e447d238ada0dc998f819c23c80377b82f2b796e38c375ad49882ea2e7ccad082758a2f699e5195ac0a22d017d01ca7ffb85d75a3aa6421404c6e9e4059e8e24393dc1795bcb71c61bad6a4c4175173f6d06e2369e022aa364f311a4671e471450cc8 0x2878cae2041993cce59ca04038cf3106e0cc9e672ce51c823d51e2161080b71c706351da499474b924d43c906322b70516ea2c31955bce408ba5a85cf8b6ad83c6571022d04954d04eb2e8e3799cb4e394e2f97032b4202fa0397c200a807f6f2385c63902d418d71c4890262aa191172f6d12149021810dc577cba170b70114 0xb06b76560cecc2d9ac8ad72d72f03063616a82fb0a5532d3adc2dc2ec2cc305b60ea82bbccfe3dcfa3e8e6ac1750536092827b8eb035472c0c504b605ab05822b5d604a823b043607ec0ed81ab3d602ad15816a06ec03564baab00963f4798f94d44a519cb80f40ae2047a1cc04038ce01998f81284892b60cf1f424e9e6365f 0x9090a4d437ac9886e592d1f4a4a524a92148e9255232421b8245488a91121e92a521a155642427a9a484e590509aa7ca1314f5425ac808505c902628aca2b289ca2a2898b41627a9f589ea10ee92cb2cb2caac4652ab115420da5583fb10558ac1ed888a496816816719c671b65854a0eec2a50736152d35852a0dec39590b68 0xc966f4e80a62028ae5d093723fd1d481218803549c0d113c4090086d136a28166c44facd6a6a432269534299d132a2eade1c02665681284caa524c889054294c6a62530a19930297d4bc88851456c49754b880e52da1494b4a59438a82087059610deb2ba1b9656436acaa86c59510d6b29a1a944c52929450d8b28246927a93 0x115068d451611aab412d606b238d6814712d008e251911c0b3fa38162803c9f91baa6427d46ba9fc3416244f88d35898662cf6a7a4652c780d91541282734e18ca1023156794622cf08c15079182acb27745fa8508bd5e18962399140ce895a1b07e27645a2cea8b45aa13a29cd0d4998552ce48a850c54e28a259c1146a7c22) (l 0x238b4fa46d4d854f247d69d48c2d74b1960376538a9b54d24316d205ca99484a12d20ea29a9b0972a611eca9754b2a55528a9354923f16915942904832d1ea8e4570ce51a8405b41893303dd25a9b81441b89701429c4691c8b46238d68b470ad14a8946fad108df5a1d0b68db5a191dca9cbdb036578c1ae8d95a150c08d75a 0x60e643825a10a7b29e8a3f286868bf836b10ff1fd79a260ad2f76700357eba4aaa866ab94a0ad7093f5add2a4a9cbd6c93f515956aa4856894b5acd564ab15582abd55caad5930444a1ad848b12d2b4018aac482aaad45caa9030aa955424d972a016817553aa9925cb52a03d548812551a4a540a4912a5eabc0beaa2550aa81 0x4ad7cb9e2d0430f011b5c510c2100a3d5657a8bc5b58f2f3826c002fce022da568ce4dcaf1178b6b4302e245171053150b760d3345e168576be33304412acc5f46d51855afcce2c44a08daa30a440ce2c0e193608a25892e485008f07884051f4c915c7693610a1344a0043f0c0782010838ce33ab4061f47b9a62b7a25c14d0 0x5d4860a352353d3645e1ea04c143f72004a00b80400d4555005408f19d0c3e40ab3c4bd1861af836a0a28d28d7f10cb05de8a4783aae3382aa0e2d849f07409984d39c008e9a2100b139c4cc338f826a0d0ac1494a9988b2e708c2880e8d354b5fdb04d13c6ce39a15c408a62a8aaa1ab8df5e2c055fa30f7a25cb8b4c528caa 0x84dd2aca3cfa72ac341800351555365710603640155adc025210412a18df85e1180980b3fa20b8a5e007543085283597ced946d432546156bf19d0c3f391384152abc4615f233c17943253f95f0005f612054ec5087cbc102a9ba559479f3d104c6787fba14023cb0500542d4ab29afe08af34007d32431ac8d4b7c00eaf005c 0x809f1b50ccf3219304d54d5575c6c5c40684a32895f63a4a1288a25793ea9a10d546576211ecd4f78d6bfe29cd0125408b3fce820164c00fe832804a29962ae37d8c86144faa681ad26456155b74352d40ad674232a19a838b62adf1b10596c44aba9a9e0ea900b26007f419402514cb15323c024aa8febc90d0d17a36a8c2f4 0x54127ca805b32f8ad2ab6eb503053795e2b4106f1c101018d480534da00248153dd482553978805ea04062528153a404f8da86679900b2982a9da2f83620c56c84a32895eb63a326007f41d773756ac29a9fc506f408ab8ceb4106f50b23801a8a659292ca3fa902a4028049f51b11daa37251544af4d001838a86a8864faa74 0x8bc87a09e20ed6761c0a7fbb86442a1ca01b974a4da83fea6b9a622babcad4bda6b52ce4a72869f66a531449f2f14fc542decc4a7286bed00fb50594845ececb48379aaa432ad6e1910ad81490abf9ec86aa41297c20d442fb0714152f28147c3959d9722ca564a09956674294995051432412824d352117429e29d812abc82e) (l 0xc88504b02167811cf0c2a226b83b4d1a41d5116a2028453d42d2007ed248538e887871cd0e49e00de82c508dc80a16e6114b3b0d20600ed457542800fda2b8343149b52f9c405147c24d8c5e7ea96ebb1185c8852e1a10497400c9b500fcb85e593ee09b410c2e5d003b91730d2050a45acecb3d3f3e9225794f07228202bd00 0x9e8a10fda882af2dd5354a828c5fd205ff6ab4fd02be7e28a3e072cf004b021542de23d01955f43e000bcb8684125d00326d403f7a032abe86ab4fd02be0973c08e29be1dacf80a155356adc8853cd66a585842e31aadc03967a17838804a802e2e2a1c4f90a1e052b340254277151a92f085008f007c75420296ebd205ff147 0x1702e863af2435161d0910a5aa8ee87257427e230a625ae849fd8a604402c2814a0428f4f6b260c5c49b13b5b19e1d30bc5aa83cf03947972254b75021c8b500c4053f549b56807da978a7e2842e70a8041331941b52f0b7088518d4e2012a00bbe817150e27c850f02959a012a13b8a8d4978428047803e2029a41954764442 0x43a15f59f03ca38543a51e1206152ad7eafaa64f6e2b6d1a8715e727207d8a0a0b952356d2a001128100d96d941f2abeaadb990a656a9280be5c2da6d84f8f972f69e0597009765d0c55d4807e5ea9fab99003d065bce848953d150d5ecc24538dac43fc875087c037d6af29abe0baad868031001485521949c53f15f6280a7e 0x22964c00fe29970a112800e7ea8a2e7f2e670aedf467fb8ae34286ca92aefc147d6820de3820207f29c6d621fe43aad6e01990b400d45bc82b52f80406f41ca86ca4715e14ca09689a60515012a8fa4e15d43214d4044a15a97c0201ca86ca332abc678f8002f0e94784342a8895f54c9d4343d25090e8b752d6e09511286942 0x502397224412bc49551d53014543920b96626e5395d205ff3a805a812b3c08e29be2b02b542800f874a4629663da1303229780294bc0c00a0122883e2ea81ea04acf02393b1484b33dc694741d2846a152856b310574f02e24a32b850d6913bab353c09f7917020d3c1ac245535ce450b3cb850894bd51ad28c9d81a9e470095 0x7b9d2240b0112c894aa92876340543ee64d105450514b55143c4150f94cf70195a00ac1f551cfb95357e5f01e52eb36d4295db059f916afeb8aaa49a890a7f293ca018e6a3f29e40371bd49451c942352014d5518bbc13140c00c8cc455ac8142b949654994b21e683a80611048e601495456074a1cafa41242297c4208526c2 0x9d504d5149413008ef102506975a19fdb243a930a5d2bfbe29a908a6da852a04be44c000c3b15914b431280dfe90483404ee32c03ea183eea4317b648752614ba5c4b7e9fa817c1f145351cd55ef31d6d202ad640f00006771f14223eaa39eaf3ab40b02a28260109251f10cded92e9512124b74a009392c865a8005295d0906) (l 0xa91ad9c087eb6134048c8a41a8acb51925a43740185d2d9c087c1b52f94495c8b15147291296402d43e504c0219aa5a298aa5628262b076082a8e387ca202fa76e224bc15de82804c068252a24135294aee58d659f9f9e3128044a4acace4023a404cfff598242a98814502d7b381972f76a3394b5544c6770794280c4b76201 0x8b19d458500892aa44a00389ca00a93428d49c504d41ff579cd2c2151f95e4951f321480494289aa2d280434d4b552e9409f1292beb69008e90133ffce150bd45950c94c2e33852a4329b6a294d554f51778fea2df20d426dad8ad63a68aa7a8bbc7f516f904b78a5955ac7408d138e48a913ba9c87e4a6a410b20029c2ec20a 0x359eb23aa758161468518826010626ac21bef009299e716562d706975c1a5e61025f63418a9257d59ef11d00413dc26500e35967eb309ad5df1a54015209411597869fa5ab5c0d5fbd55e884af32555143a2948b79a161c6d433389ca4d11c52714c85089082094c35139420526829abbc018392a4ca5f2a91fd512655415dcc 0x5eb8aba7517d21ad4ad52d5428daac806fbe53a82d556f5599c814aaa14c27d996a8c29a41ff28b6d1d5444fb80ca6c2ddc051422503546954e1792f8576002194a6930844a3101352d16f745dae261af96ca6a29840a09aa92aa44a06026004b50831534792bd9050ea842ba4aaee0006558d0a314cc13321c58514145951fd 0x1b8ce04a845aa889f7530d17956a312fb40c2904aee0daa67284eaed0b95009d33510888a79a8c0a99a58cd8121a2f2c17130d7cb20047e06ca97aa49976a60286aa82a813e2917d5129135dc2f52c870a4629c2a362ddc05d5584961f81b0a5e2810a822a32a812b947855cca8514945d540ba82052aa86545d00c1700454b2 0xa5419546d453e81cc014506d41ac6d5288640219ca433946f87301b9095eaf0834610a951f3ccf570cc951514d754ad5285001ef6096a2c0b858ccb0170a68a960bd0999e6a9a3b0028a060d75565184209160a0da800ee078daa27f99ce352353dcad524b2ab3df996b2a904e191992e4a993860a16a99ca163a58a05786ca2 0xaf5e39085513b8a8a8e3ab68d6f43150d51209d03651c944341951a55692e2adfbb9471bfb210be50a986a132992a0a2a6806969308844c20f9e67a826c317141a5f8bae170a32a2e85c0145019e2df1115e320c4d5db8162a66b5c0d5f21118470f84146f87301b9095e41a30867a8f4a5528a8a167960be825aedc2c14b852 0x50c52b1403049a4e450c548e538d543396a7a9b59040a290a01219112a36addcbf09429d036552c012aa6a5900305951b553c3f41914a812813dd4e5da15c403b92817945d76915b09a01414d482517d5215488cef802577eff467bf6857100ee4a05e5bf92a089ad5df22140a0a6a217e17ea090d17812a82a8cfe412b59f09) (l 0xf5ecf7a84a30a874a1c2a6627f10dc6711927ab8122603d2a46a0078c4aed12c1c85ebc0209a8d2aaf2230111047262d28aaa9508855b087435286c00031290aa2772501e01df211461548d51c519dd5b46b7870aaea4b3c4305155a4b9ab7ef80a5cd5807728e378d2884f28d4c55ceb5c959e73a543750e94d7f18d4a15159 0xc86250e17221d2a6400718d9e777096a9b2a4d2f600ce67289aa132bb0353c58295840a0f28f4e9d28045811abe312a667aaa74a45a160452135429d9b2a4faf6c0516ec13457d1abf81a353dda1a586c02b0d8bcf844d0b0c94630a1c9a250021f2235290e80011085854a8960c65ad8ed0d2c360c4a0a28042256ac21bce42 0xd6f5573c2252096422941453ccde0c4a0123210decf7ac2b032e5f6c167faf0d4fd70697a6aa0130b601c62534bbb00108b44523d5708499f704e945813ea26a9342697b0cff940ec0d4fc1d2e6a6af9b2b832007c205c152cca3eb8c2b822573cff53ed49a250021f221d29a6a437bb833944d5099458295a74a0116046af88 0x1276b872750182d6851641ba8d6986a28bb0171a54836618a83189426ba2c4feafa5e5d2d4020a3323ec3eb84fa88ca67b9b2a502858eb899288ca0005850894b219fea9a55d61680210cf2830a49c2867362c025033dc7a7688312bc623a58d2d1eb1259ff094aefa0c3ed4ff54a9b00324cb0001904cd5a18c2cb2ab5bd74a 0xa830de2c88c63440afc6552cef066428118a23107c3554186f16548e1a209fe3da85ebdb092512c9af0d4f23176c0d547b51955654b2258d2d1eb1259fd06664fc54014de1b4a8caa22baf0d4f688437812a01b846a05285eaaea8a0a67beb834bc00f7286bfcbc34fd365ae06af8fcaa95089cb0f48221556f60929acfacb0c 0x1ac043b519d4a4500cec540d6201b8243c50d14221d287aa48a9ccab91414be05ca9eaea5ed4968cf386aa32aacc8620ccb99d8c0a1663a2b061408c511883e260355778133743301b083a14120c4bd6f01442f559842f8caa1679644b94755585034b81972e01fbb824814a17a90c68bc50533dc5e57782600c00c3714000b6 0x4c1d9477507dc3950ed4b21daa72a1316741dac65842244057820d0761d8ab3085f60c765c4948512202a0d04c2cc0adc77503141c52554a5519d5664080685e0ac60531140e2a988a552c81da92662a966762e065cb858f17f9aee43a91ca32bac4cff888ee38229299ee31bf8ea09fa91ab5acbe0fa9fdfc4118ca30794aa4 0x9533965c34850147204c0cb7c30b601c583d42fd443b883ba81feb421d95620fb8b29c070ed4505f881430544c2cc29542cf1d95834e543b50980d07451dd6c24c2952a0120d62ff2955dc25aad225c0c0a1f07652a03903b51dd50b547d485513b906bd9085f29942616c1ed52e50a140c502d4d152b941c529d41e54c565c0))
(n (l 0x39e290a94d0532d5fe1c5ad492b74c10fbf2d689a94aa8902c2d291c0a43752514e952195a2192a115c80c0154cd5088c4a031de04ea67f818300210490aa6428d0a140c61e6c13457134142d041ed5ea17ebd816846117015ea10fa5cacf00b52b943950b12eca6bfdf429d41e52a94d3547d520507d4c24b870fb059c523c9 0x7ec5b447898be21335528536945370857e4b2ad895cf22967239291833d56b40ea4701b0a26f0845f0e2898073417720b0bd02baf6cb4dd81a9e6e29bc0cc7ac1e54a14da514c66f23d108a4e12d533d426018391403f1b9442510d1652a15e317b9e6a11239564f03fcdd51890443524882a1da888a4c29daad937940452390 0x43355e267f908b69a50a6d28a666ab8425f048cee51a914a72a8985055a0006e3b3f24aa8e40552c833f800049bea71a92282c5371484574bb4c327faa3821142c62ca007042a15e2e07e2a84253b1013f39da810946e520948450b1569448259d6e58e5126d5bfbe160ff50ab6e0f8a46e5e08482acc0044884285814950ae0 0xbe5e2a4a94676a8464ba857b2254395deb54fc9953b950300de8c6140415d59e026b8ba357d1c108a7702d51edc42504d4724e293eb17f93aa6aaa24a8a29c6a592f60e402295014425109e6162f4000ccf501cda810946e50c920b72ea35944884285868884e55130a0aa929a0006e3b3f2000de53cd406f25549659cec5b4 0xeaf0adc454002fe0d2a030e751994a80000995986d98e21c17c04a892816392cad32c4598cd111f7c180270c30b3c9e39833dfbc2e44994a87743a949247ca96838141d548141b525541219855e3690e780d96721942bfcf08c2816b650eaf00dc5a03de007926a7fa822b8d243df641ccc65146a529dcbe92894b3526149058 0xad08188051a803ef210a00942d503188a4bc52d9c16b7a11141034537d487520d7a238c5bd5041105b16d46528ae8ba5379570102ab72c790882094b62da8ec194b390b9f7c9114f14682a8a1184d982014a84463829c2bba6782491f2b2a06951fd41d50298ea5d12c24659824927c1c54725a8083fa5aab1934a77a816b650 0x7a85aaa828e67232f888f081d292a92650816030aa9ea9faaa0a2911d45a52510eea01ce4037d8a0aad314251dd4475dd013003500957240c28e0ab8a11d6236d85408a760cd0108a43a89aa50a9eca8a2956a01f90ca51986a5e2946a4b2ce50ff0afc9751154425408b3f8c4832198872ab82615478f81049a0ed6fa1c4a97 0xcb608805d4f20bcabc0421916030a859b709d3d506d4bd5a8b2e3c32d9e71dd5f2640bc208ea2d2bdc17945cf6f1b972054e433d5ea0341c957622890dfc19de2baa82e261133c849a5d50885c130ca69f8aeb03174430ac86fe058260a9303a5acd2951e1dbae841129344c8319e2173460aa7aa5eace8c7d0f4e5f79e00c81) (l 0x272b03210ea05a8746e7cfe40ffb4c3414121807050f8aa3ca10021d4865f2097acac0c887788ca91aa35e8da9d82d83a2187c44054a5faae0f18f9042782fa05cabb217dc8651dd6a3200d300b5820ed694ace485fbc0195c0ad0f3461096590a109d8068392aec45121bf833bc5853c82202267285018016ec4753b03a2187 0x4c4fd42d55416840146a0310e350f14914bca8c04c255805aa1aaa128746e7fd47a4f400df82a8cf7101014a18bc25dd031f9224c9e713c646b224aa09d533ffcc60019d574240a16788c3194721240bb62ffa5ea2f0d39581902012e835f43bc5239195d1a746d52351394a45215c5a59cad5fa9623aac638287c550ba3c82 0x74a4aa2355081604a2bc001afa8f0060a6aa8602611aaa012cd7c430a3914c211eb390bf533d5181e0be8172a60b390d613287b733d6a4230160311a803ee9902cf469c03f0c0bca4cd483718540b5820532af68e810ea4b17a4293197c805aa97a8bc9581903008cbe104412a90b43c3d080bf6a7ae4cb254012610c2a1904c 0x7d1e536b0154da52a573ad885679cd7f4d94bef0cc9a52c890a22a92423515f9034add0f4050a4c03948145d1232587ac1e54785115030a0929ccf20642804a0928145094d4513017a9c9aef49866092e4e8eaf029610677130130d010ebb525a07be730620559c4a26a942a7b2986a662818a41f94655a978a51a8b8a223c20 0x9b4a52fb41c1498000f012a24a3ac28154754001c23f119efb403a414a863bcad30098b5279d2a54b14a2c2291efde13050afcb31e972a54309a4f1794a1f95085230eb0a05f619e3004a84c8352ae824c0970a94a05ca1000c0091a842ab9a27078a861b17bc03f5fd312a6af824a057316bdaaf5f91920a1b050272a4ba0d 0x70a9402c0a1cd49c00c00fc9051409ca92e835f47940553694a9582057280581439a9380180988c4a5c08482a72a210a1499c2b013023e40806b05150e54e0506d47350183339e80a14995cb11840129702120a0f3905e8e0d771e954f55294e050804b09b4a52a9ea4829304e54ec5209c306588f151301329338543e53184b 0xc6c201bfa517546d4f2262892a693b5463593587711418c49820a9c8a91a818130713b14e85088a67a28a6a3591715760cca162437f02c28818c4609917a4499cea310b229820a8611550eb0cc1269b8ceb54914c4500e9351a202e28c05d81607b5c098204a50cb3a940f548d4c3500eb23f2918758716301b6094a13288cc5 0x5079eb3188a64913144f540c5ee81a47125a2818130113ad452299eea41b89e8a1812640816034a9663fa8bea332885af0a2196a4c81149d4c7500d0c230a1d619812e09aa04ee518821388a639bcda6c20f28bea6b1760183b8160838130409aa196013d54f350c0932040b01a14b31f941211c8c0318829824a8603ac330cd) (l 0x820284be10058539d51c1ec05945151616230c9d102250307a0ee7159ac08010a96aa10f8c4a21782032c02030f75559551531879a6aa7b03202533429cbd370e002802a8f29ec3cc28085902b82032cbe700c3ac3300dc50102a630061f0a01f844a140006479725454b553d8190227439e0a07a8c415d4ab54014c5f25d4ec 0x6832d40018c0b099003c9d550e6285ffc0a34e032964a61ab4415503812a8b0a562b0495df5b12b9e57a886990584dc12013b9c566b021503031296481510b14865e083d96640602fbcf054301d619a35e280227600c1648153d96640602fbd0c07586620bdc6742c047c8e96018108d38b03bd6d33c153b53b54626608cff35 0x69141b434d4d8536d4d83660378dea5f04d508a62a412a800654e352f863a922a69a804be2282d947f5500196c62f03dd365220010825065486700fc0e160ac12577ca1510d328b09ba06b10cea7233700c66499150f7c2c0342fd52f54dd7021601a17ca03a966a972a6cb790c05ea902a3007c4337f4406848a807f523a86 0xac4aac0eaf41941552c14535577c87531547a534140364f258a4e3108f076362101527516814082a828a57ae8560528d0452b945152200111c547d57221009100099a23e947a44e23e9519f20d58346028dead9a242f826a824223820654c25ccd6d82cfcba5360437908a3ba99aa01a281fd53a50307a2b0ab060f487f56113 0xf3930dd5821c2a60a1e02d4cba909e4a0a855607578a004d41cf27954753a1400f008882826aac1b3f0083809806ea7da1e5496136a1e0e42f5ea3a948178100a75d805a1884c3a568c3267fc135f70280e8f0091ca1e0000f2a3e2956a1719758b9d5853b951752d153344bcf610cbf9990e0946fc86750d1752ad7ba146112 0x27d20df0317a0d0ac625d9ef22ef140c5a9407eab148865cd93129b9f1d15ec238a998d0b441760e4b21bf816058070260a647e6a8eaf4308faa46a4f2423c1c548543372b8c8cf78843c4877a88b996c5a904eb0aac49613695851f97da5f8e6bcd81029303e95555ef09f291aba56c9aab9f41bac2b948c3d593ce3caadcb9 0x2e738ab4a1528144194ec5808c7f27704755097b231ce1332a20f9d6a213ed4e25505792b2aa12a160dd54f9773c71564c22308780d7510553412c83b520d40c1fca9aa801f413494e75b98c520c02a0d20ecbf99a6318aaa2a28aea6d658aac6b61e6ea14f48d50856890ca390c8051d50295185e0f275a71c2712b6e61a8a8 0xf99eaf28392c23133c4c03b1e821f27d33cec7207fc622951560806ea1805420ea4339fea6633b4416b203754cd49d519fca046fa8e42716c2616c03a68a232a90a19ee080645054de5ce967298d5e3169f22844092873c07f221629348313994007235506733dc8e51a14af519d4bc528ec317145b51794b8510c24a2390016) (l 0x35499138ba123301ba9d064912c84d7af1c89a2b22b4144e2d54220873f980cd34084a4b250548a5068bc0884dc188190130c019054235e472822a2f2c0483fe8b27df404f960f7e7e83df52545341b209744bb042d205417d955319c5b52e14a347d4b3540e12390c91aa002b6feaa08752481f032794cf9366e122a10821f0 0x872108aa7a86ea9a28400c8c8ad2115ea118cea5eaa1de04ba070927556af2c15a279b85120f7cb6044515209444060a21a8e0a998642850cea23a9aaaa42c24a20ff91aa3900155d79b85120f7cb60a2a221935a3ad19214fd56412b866c2e8aa6a14284753f149c5d114d413d792146a7bae868b27fa801e47abd8b2b43bca 0xd634050107c9c5289a009548252950cfe0101bcc453d951e53a0c920c84b02275a904a2218c45223b02c0a344e29e4f7850a069840b27428469728e0a998cea5ea944245fca14e5b194537002faa851a9dcd2900de44012a8a54b13d7b33c06b1c30c14f751994ba543d47054cc6752f54a210fe9289c146a52104138a037afc 0x12b5361446539d44b5e4b149cef501bd4654f940203aa012496004c645247aa04025389450765b24a743fc6ca054a0eaf7416d49d4cb243149c56a8462b04a011c0490e65943abca343941d53094b85d350e0655062a9da9e8018b99246a8c5ad80462a66381875f004f4c3267fc1c5d31322b0779c2a332974a87a9d5fa5a06 0x4c3b4174a7a0f452580103b54e15975a92419509500ea2a0a6a0b4f447a5fd346a6afe9cb681382e95ba1803d14842f4a0103b54e1540500826683e719922af564f3f2602280ce7a2fe190a912a25e85a96494168a41286652913588a0ee272aa3a804030612944b0046423124151201a9ac4509c2a56a770f601874888578cf 0x86a8a43217c8044429a0a07fac2a1d1b9ff51e93d0037e0aa33dd7b5b1df82994e829cab7a8400c99b09605ca0108278a9e8a8f2908aa183ae58092b57824324a343447c526940926aa19c8d8a602a2aa5b280ca4c2e002315643f4f60aa0bb50b1348a41f9eaa42002078aa0a906a012495f32502198a64b550154a65803534 0xd2f4d5916aa48016244a4a1a36a97f07008c0213583351d5e432a4ca8c29baae3784ea4208a52950cfe66298aa902a25e9bac86fd625643aa39e580b24aa824020428049200422574c626813e5f8018a856a6529b6a922984a39008780d618aa8a13a54f142155c92f8a010021eaa84a3b2aec2014a34fe0581e00a975540d30 0x796bc8e651d575d4cea1e01519c5f200c6b8b82d6c254b499e636a9a6a70a87ebf1154f20d44ad0333dc8a57cc94172a10b9ccac2a031ada8006d0d353854d2a229080089f2abc0b152e54516966af81c5003a1a366d07ebf1154f2109f297ea2b0a74b5f8deacd2665011ea1a884d69352a4f3eb2b5845323004da928acc2d5) (l 0x13153e54054cb53394cd514540950c91418d6080cca522ec496354f54cb500ce1533546f533142203292544184dc8040d3636a807dd6cd2811fd90d7f2a5190a652996a702a78a9f294cb614542838cfa2706009a549173011eb063604a1287cd7d2780f0fd3b403ca34a213cd753e5402288a81a008a13b21afe42f854a3ca6 0x155057634a8f8a8a037844835d00cd506b53bd0a540a60aa1aa84a00f807dd6cfa811e6729a0a68a9caa822934a310354ba3ecf98a02e493f07748a28d2a04103533d4cd50e9515535097a904a1e2f6668297000ce45109409514ac459553f500ce351c54ce510810a55202033a94ab080d3440870760c4a01149453517954b5 0xe12d55c35cf6757427e0d4a692f86cc802cbe702032a8ceb7c070500b089844d0422980091cd4bef33d68a45efb2a18548449a2607d0009a48cc73533d40671d9106a1eab4284af351d9876a710f55400101a976445828603b82e29a63b1415219d440243d550004030005950a698ec19546a50c8aab850ac655b4085652a546 0x50a412794541d4a472ba608aa4eb46169f395602c9c5c302106753357ea424449cc450e945c1e4a56254b0c152c50c54103f41e14ac19aa5ea846e27984a9b0a952a9513275410507dc022a0e9524942239235492d1220d4ac1b02f1453537905ea231984920a950580136028a9c6a352a2aa3ba020bea0f54ab5d98f4048a8b 0xc9a28903ce152e3b42e98627f55944ad1a2380805d543d55b52bd51b5103ca1525d4c051c14c30c3d54704d6bf58a34e35abfae7629854e7281495552d4525104d56e5f4c22912870a98a99ea75a86bb443c1252c948a0a1b0058a3018050a5f2fd8171851fa15ab0e296a1815acf550c94795719cb35028b6a8468c2d3e0ffa 0xd20a358058210f550cd4c05c28b7ab488e854c54d050484490536043aed69a251f0ac13eab7a95aa213015247dc118b7a95aa19a9ceaaa782c5094975f4d1ac087a6b7ac288810174709f55bd41d546dd4d50db6a57ab595aa62aaa586ca73aa60a662ed4a8e054b8bdc53d51006aa4fa8202012083154ac156936054da50c8a 0xf5220070bd52f15c6f0082676295aa7ba86ca61469cf552b1066a73aa5ea1c6c37d8f43015c4fbeb6c9558785062aedc9487f4d6f580ba380eaaa5998a0dadb513ea62ac404d804badea4400e17aa5e2b8de0104d7a4146b00b0d0504ca662ab4a962084f4d6f508920a5723abc27546bff0295fb6269152cf2b56021329caab 0x8bd0163584586729a0bf617ad4615a8186de92cf0a951272d54b3544c4205aa0c3ac34c9aa13eb860420d4a68298ead3a2c513ea0c0b04152fd4848893a740c958ab7a942a62aa60a56a87aa2a0ec5308a1e4828b80b541806a9a64582a384faadea62a83aa982998a14a2c12deb51994a92aa37f880af50b02152657d3141d6) (l 0x8a782932ab4aba6b98654f5249c4145a38d4a0816186e681150a2202b2a8df9669205fc9b9252bccf504cf3b8a94e3e520dc1295e6caa40a7782c82b2400ca059c2205ea59aeb0592689f0c0d8ac60c953495c67b108fa9682ad7c2da841378045055ccaf54454533e01fab328eaf25d472092826a718280b1160843454cf582 0xa15197575517550554250a154550554121eaf95b70a6afae44d959851c147e0e6ad5a56816a842a8dbb5499ff0a943155f01100256af85b50826fc4057a85812afa628384658aa26a299a2a6828f80e94bd504c155449fea15cb0d3f25240b9612027cadb85357fbc0b8251454256a0aaa35ebd0f80002b1192a1baa18a99aa6 0xc595af8897a441750615ac49da8f28b44432928a3c31233a856095fe8409602615ad4f73765890e459f8a438185556000f02d1136ad1a441baa6e55327ba09e298413dab7f7d22643abca8c2876a3b2a82a890595ac5723de1c6b618182194781b882cf289d5dcc1d92a8b891432515ec1103303fa938b744d42c29e3da873b6 0x8e558f701603050c55b04febb5c1d0d7a2454da292a160f66f6937f31d527506549253c8043c30a84128dca7aa9eebdc080296a0ca834a9eade91d8de50ac1f543bdbdc021bc20eb64aa922aa9afb5a24e553cd402096b935c3683a1c6f29d7130b3c1a5075e006ee862ff4b4c9c8e4fef9f0b7908155b02e296aa0628591c0c 0x5df90ac00c1c2214b84181497a2c9f72b1406192a09079dc24528445a5300ff0f401871007008154a0304d54554a9501828aa2ca54289ca031fe1d80f36d9217fce2545145307577d47caab4200a72c259afe0e283aa7d03d5f71910905206bd362a940b0ac71285058a62ef891c53614e87039560c851f00d2836a6bad2834d 0x932f88498d3013039493584b35fd6e524c265469d132cd32555d42c709d4ce750e0212abe78258a0161cce05388ad9b8389b9f35d5b62fc6cd38ea4fba84a1f2830f8b1f143dde88c88712b1088c51114f650894235748f4a6da9bcad1912ae9158382b881d069b8dec82071c0290c88545951855c95f2c5e7fa04e37f40e086 0x355d42655afcb752dd7109b55962ac0fc2d936be432874a20aaf8088957b267029c2a722ff446fc8a54dd6046580882d3262a670a918a496387229f02397eaff82ccee33b35a64eb5b8f84994821b28a5ff0599ca259e1d2d7fc32711ff62bbea9aaa0e043f413cbc2a3c8da2f0c2a5e422d48c51e947d4feff08954fe0d225e 0xac5fec577d4f554d482003cf85212ccfc5a51d144bc5224949353503d10f5fd8aef8dea80a9d853d55355b910060c82a22ea0ecb010cd57d85d0965fa02aafa5a8eea47a88238770335057128bcfb8d1e500c7b496a81860cec5c607fc1cfa0600cd556d49c2eca3b01c7c5380a6a87914a4628e7dad26770499612cd7f003d0) (l 0x71b745422394e454adc600ceab57f1a884f5354c24b2928a3c0b8498162c607ec577c49553d55351f0160333cfe2140d776cd390a4fb8678c4dea8bae49aceaafa9e2a04bbf5e065cb84ea00789584ca07f80c2c14745710db2419c0801c148e8239462600f40183b1718aeadb2419d400102394e853ad421f2315260e52652c 0x63ccf72394e452892550f231446511d5b1548294120059250ca262ac706251914b41f059d4e251354dc5519565f6387c3eaff82ccee33a6eab5396699296ea49f1cb161200584d268e34390a2db97eab6ae465a1721f011946026ea33a9159e0e1ca880abe022215b70a861349e2cbb58d94908c07abec0e2db61bca8c29b0a0 0x4b5929fe2360442301eaa30b2a00e54ed4de536156751f024aad7e116c5553e41443e70ab464628fc53540e56e95581f85b26d7c8650e9441546bd7c0442dd36a8b94c9b4c2450f597bedca197f2c0c2a702a54e6caa88a1c2da08038f5a01804e4293cebb284435141c0c6452aa8e1e06651f02b0a24971bdd38bfca2586b3 0x83c00250681414c5040b164628dea36aa04a872900181c9a0c3d5f53c5427533dd833c84f29b0a582b010118a4728daa812a06b219002897924de20f56301857fc030a481fab080c55025381488518c4156fdcde536543d498aa7c6ed08c038232896ab5b8453a5049f0ad9892bc8a72149e733fcb652dd4275027d7250fb607 0x8b8148520e352e54031996ea562b8422152c64b051614063fc4794e22a0495e552486f511c7883e02c066b639441e0e2cb5500be6560d550a154022829d0d2bd008c523941aca9473a9d4a75aa3ca59287aa241544182c14021f0b056d90614151206a28c6912b89e456783a9aa140229d142024f85119449530928a4b2e340a 0xac0cc483c2003c44c0fd63e02c1ec0cd6c0958d6a3729eab5f112f2c055ac66f2647c665ca8842c50a5652a1fa9cb2868d628fc0d54f2c4355f01112af08822a966bac1649a27c30412b1837d4e854d54b4225e0b08acf0752d4e4537554851f0272c3c423cf8096a5ca974a416098ccb852b55d2190ad42856f90444c868ad1 0x28190ff7dc20e360331f315ad4e7248b0a4e0c019ea1f17b50f00801c33687c02c490dea1355e21980cc0c2f0ab428ac440adac86a1aaa0e677878aa529e86915fc43fdf3a8d2299020512c0c238f107c0583d819ad81ad46e52393fbf5f112f19fcac1b2a5d24ad528514d645551cae578a4532d726b86d07438df89859e4d 0xd2b19aa9e58ac24c8708d04cf72f1473390bd440511d57c0440ad4c252b948c078e4c5c1b8a101931454e452d1fe3fe1f01316360441194bad2a0f813d42a59886a92a08ca1b2b7e9bf56ffc12290a4005242f40f05da844d15400a1a8cf80f83794f5513144f548554953955b0198f98ad64e01c125102d0bcba8393400c180) (l 0x62f7ecb3abd7353e03e3fe09ca28a9f0a4a29084d833284ca062a322117aac99c8a6608c546ff4c31aa43a0d85a05958a913b8a0560757e8012d43c26c4a85d2173c6e55e0f608c52291168bd5e58c9a36e52ac0c3e96503c44d851a96884d555955c54c06f0f606642792791027c955dc9c4ac6a998ccd463e1532154527c29 0xc654e5422cb05075da94b929c2ad9d052a72f9452742960a3101862296ca51a9188311b33e727cc20885601c0c66e2aceb41713e334894b153bd4595321cdd55c8c0a94870538083c160a5ea9c8a6608c55a7cc653154125d23a577262a9c4a5190799cb8a990aae2380c2d960c66042b5c9422090a5d719a44a58a9dea2cad0 0x285cae379dca4c28e014141241ad8b511a96925301254e256cc2e5a08769d05161cc655c85a00e1cca1da3197fc045b708028e387292053815c244801638de02faeaaaea926aaa960a3800215ab316c147e072a79623a906762856a432882a8962428b5892abe02206442416206dd05161e1a302a920d45400e025e81e173f90 0x1395465719d800c4ae2a0ad17aa1a754913bb889cb5061ef381dc58f50c12622a002d96a2211e61a864bd55506d2b348529428a8bff0f554194831656a61e0f710d56d270a97894607c2ed4a7870f15060732b6682a8b0b610185aa980a79aa4ca19ad6716000a532400b0e456cc515a88c6a72a910ae1a6afc023729946b073 0xd230888c3a94026b2ae69e39940e0e25f289e0e45080e37ae486866a8440187c0575003d800c4ae2a0ad09ca5ea869d5244eeeb293eee2272d41875196f381dce027cc7071aab835943e00c0814317277c33540373bd42215691b58118752a8c3894bb45e235943e00c0714321a0028cd500de53c38792830a4873a8aead99c0 0x4ad9d4c3c1cec520d12f14bac02135815945b50090256f53dd472010dd7021a2de71602cfcb3c15c145f239155c07cc501569188c3ad412c002a431a9b81c827a97aa1a754913b99ea6baf349cc5161d475bce077380a18d0a2108a7435957324c55541d4831696a61e0e5f2804802b729eca31bcdc53e1c6b8e15c1dea1f02a 0xde094a3e04953d8242a92a23a804a00a800bf9f8fa7c3d9e887ea5d7c140f72b17b16cf438161d28661ba8061b28a61b29c5c8823065a98ea49848193115695147d9318b038732840849d2a20ecd5fd19fd76217a18ca193114f15ef8e32a408b09002c47917f9baab91cc196a67a98ea3a29e4a28b845a82b9f0b42aaab4aa5 0x1c222b299f0b0d1c74a57c6c071465f005214a891f54fc534aeaa81145cb54312909e65ab2ca1104910a012b8b38a71d0da5165b0ce5bf518d481506948350654db40c2c1805d4a840b29dc1694af51694c7505179b42d29cca2ca9cca2c29cca2ba9cca2b2a2aa06aa4aa062a8ca05ad2414142209cbee04d53e026285812d4))
(n (l 0xa550c0057cb2ab319cd975ff80ea8cfec10c991e85a8eea6e02673a8c6547546f55cd51e5d0994a002a844154b2f90ca0673001cd2bbaa38ae1ad09a4e39947991aa50b508a44a01003d8c2a4d3892c844025796755225008a3f69b8ad6e893cea48c39281c222bf9112216d3e71f579c40b3bac4a9fd6a184861c09448c3908 0x2aa7b130320a3e0331a142151954665213e2ff4096aa3a0080b810f6f9f3c99ff57155e59a00305436001557f5251499519bcc55008257e527d7e26000c3dcaff0f412601f9d4a0d2ac67188b34bc108b5aae94295b65271f320e187e0e3a6208ab1adc45d5588e914bfc3b171273ab94b6230a98ca8eaae6a37a802ba14794c 0x114865150b11335077cd2327b30c554894115f814af58aba92cf5ab49d410a9939a2af9400082abaa2e1e9503889298aa8d38a5b92bc022c28d5235630b9e81180a7d07c5839d6a745543c2a8e53ae243594540f02254eacda3969ae0e844959151d1592571bcd21b472d35c1d1cfa5a3d9151d1592531551a75914530b03c2b 0x806e64a9a4b0994aa8e6aac5eea90cad0b99321e63e186b363c63d0a8055cd58c0034e039b0afb09851c51700317964fbadcd8cba20eab32e24bf46babec25d47145c0ba0181e07566bab988b857180633281ee01b9c40054f478b24a6020d7cbf46f2c0c5e13a1a36929d6be225e8b28b82d049287814032a9d1e132b451d52 0xd4f75670060d62ac38c059c404358b1a976a8929e6ab1c0744842544949c376ad02840820877cd05708da908e7a00b54c1512f3195f2543156b41b06955e3c8c1ca85e040469572150a918a01a54e8f449521522155e53893827a158a79d109d0712ce0381578114accabc60389213da45ef8e62b8d4454114031a540f7c88c5 0xfce54334944ff3254e2108ae00c551f83fac5de94a990a2d6432af81a561af68b8ca9022c2400b0695249663e99430d2800a08d295cb8b57c28868dca197dc75042a95e932a4aa8f2b12bd2a8214597e91009e953958a012a3c2a15c2f9691512523148f54bd5615553f2e3456ad125739264eb0aa4cbd1a6351c4b0109c558 0x92354d3c78a83ad8ea1095e226c0ac3600634aaf3e822bd593ce6a2a52a11b8ce3b31e74e8e26014441c0704e0125fa539c03fd0b0891aad70c143a05adc6f049c0aa209e4847b32a980e2e980e271e0c6dfbb9091950891aad706953050e816b71bc12702a88279211eccaa6038ba60389c786228fea31af81a561af68a55ea 0x75a96d31ad4167020577972a3a0e255a5d635808fa0d35106228382ed56055895bb54497ac483ff569e34817aa471132b007c4337f5284af300052a5aa01fb800388b2b8de93aa2c478542b65d28f2900a40aca6622b64fa14eb8f203e009153814da1829d2d706953a3dc00e8038f1a2eab57abc8e21182b141c3e530045d38) (l 0x49d4cf53496d2647b9e86d54c9e6339f4d8532014815f651f55533094a55a694c0c24e03986a53aa52a9029a6a3eab749a37a1ca40133548f44e15d50980617253fddf25141403f2cc7659cffa237f0949551255855a354bd53555afd1e5eb9290f17f9942a55c2462a4ca68aa86b700c218a063ad401bcf41eb38802241bc66 0xe0c4b3810f916b4e02acf2166a32f9cca0c44566791cac6b5209e9c1868895958d9bc8846d44302be74112a7329c27c525542544bee2f1c21cb177ef5a95ff9622eda1f41bcc7518b341527554cc9549d71c3004f8240e614686a862a452a5eaa02a4aa872ad5b45e356b13595432a94ca35848946a51f94430c54c3549548d5 0x556198bfd0c8f00914a241422c43294a926a093414260f2bf954844cb534d683f150824c27605155555e78bc089435ab3dece0c35893c01915452d54b353854e22a038d58d53d95a407c1c94e0dac6275e89f4cf3b1e821f63903ff2211c5355529528c485a20ce0684fda895ee22700883c01913d52c14b456d55a41eca3903 0x259547563d52c5048f038547358d01a2b6a1504e59f0c13755f4342a01512bc0543d010084d852ed54e54d9422622289547510a84ac21500cae65aa70015144a0d0dc10ca442a68aa2abfbe356e9ee6d20cbb2483f540a6a8c5810d09d2b6971bd92500d4d391188a483568b64025608a5585388356d1089acb5900557221325 0xf8116654865439c8d5370240a2531918aa180fcacd0c64e6a85840ab73e862ab81c8fab710845323d7e166ac964d419f44d40349a6cac7aa58a96a885255610a829c34c2e54331c1484f6ed4d556cb84c6462a8603f2b3443155c19ebfd0c8f0ca8444d57e6158e6a07bcc6c9ada403f2354182dcac215034c11b7d8219bd4e5 0x8077399aa952d3032981323e53525d335009e5900a94ad3038066aa66b39944dd52ed28c45d6163002a10d66c7a05305143d1272c15b20308c91ca21c5cebf0fe504950a54aa7444c47d9eced22a5eac9292ca9ca850e942a94ac9a80cba97092482ae2c821fe6e2918a3f0dc09071051a94aaa109754e84a2a6ea192254cf51 0xe05108e75205ac24e263a5207d253015258a68090093ba7011a7c55949f54f95375e49c0b8e11b51ab08c66026937d433a1029412313080a8fa1a05209ea891b439cac564152ad10763d4295a30b4fa0eea6a850b46169f74141ca83fa2eb4d0af5309380f4c1e2f94594d8538048299ab194a97b14582a4588c3818a01662c3 0x62ff88811ab4a9cab34acfa910a9aa9caa732cc69da9c4a3128cc633b94081aaa00ac50192d3e153c3acf06768802b9a864c746d3b344ea834bc83d2aa1f3d0c3401ec9043e256d3f773d0f8a9938c59a44274b81be09088d5ca4e151490762062c44f2716c0822b640f831e1c34c0e04594504c8814b00a50a6918b308d5c84) (l 0xcea9eac5fe11ad5ee6aac68faab6a502aa8a9d2854f0eb33c86328d04dd7b54071a656f1070a65f85e8185e41f9484f18de267f9cea9eaba6400d04f8ae2ba490355a9dcd558d1f51cf87627229caaaa3a0df21a492611fcbd2a21aa7f9a68e8a85952f700d380f8c089500d112b4d04cda6ca25efd60d04094c4f4c55385671 0xbf87627229caa013d549153dd5a057d544626ab4d1d150baa5ee612701e981aebdc28757440fca747a68b10f932a6ba830edd0fab10fa8c37d0d040d4c4f058992b5caceab14599da39009f0d752614995060a3068206be14e555d78bfd9057a944354c005ed95a718130a452eb5930a0c012a3068206a627a64a9cab3aacba9 0x1af6fd42eadff95aa84ae404d54235055a052b95aa5008b4294eab57b64a2122ff1c0b32abea522a7caaa7a0de2561e2a8ee5803b56f155c5029493a8991e19ac806ab528c60d554ce349eab2400bf45894100c651a9262141083a82080be6321508d4da2159dca3ed7f43c41001031955a54c960ac0351a1110657251100a5c 0x8bfdce4993a7caaa7a95da493499506f3c54b843c0ff512545621c040040ca5579468045d3496791c00367dafac0014065e89d2a00ec9a5008be2ad0a212b54a7568d554f67d4955691560574920ea6c19b550556af6487904dd8d008ba692cf238006fd633ca98a964005e89d2a340da507d7ee214a6420bd4af51f84e280ea 0x8126f2a46016dd546d0dc5125451522864281c360cdaa15e091482967ff9d8aa0ad453c554d6af4c562ff3854ea55f156accf476afdc4294c8417a95ebf621428cfc0a5783059149c54dd4f2c1828c26d7ec0a4c80d1a14aea22b547e138a03a86bd7c54b3c8a340ab4294ea119ffea0aab0a572a6cad0aad5ed928845994a45 0xf1c2222d0b31abea53aa7aa9f2f78a1256e1d54fa8a95da4938bfcf8567d4fa56914a31214e6140aeba4f8b02ab2aa029aca450440643c8652bae92c212ab1aa081798708a776a15521bca25551548f148762a66aa0aad5e91a72bdd20f555872bd4ae4757a12a7d3e021cc285721084c2a2c3715c2f5a54a954fd4f857590fc 0xceabca8e402bc35633df4508a0643794ca5218d17c705eb3854021eaab0f8d0f250a83c0d6512550e0203714ca557962252c3ab3a168a6343c942a0f03594495bb008384194aeb28e06f2805b4f15533fdce153754e0525d49e501d435ebe295ab880af50b0925ef562023d61845de0e79caa3f09e501d435ebe2ba888a1ff 0xa01a9d490838761006bed12c5260eaab6ea4139d2a040fd525d4b3261cd60e1ab5bf0013e3dfa4a54983aaa0e1101c6a040fc5b8abbe5aa2114c650c0cd1a55e0d1afb49d2a381d8401af7cbda258a4c1d550700410e1faac529bca283b6ea28fc38ecb0ea018bfd9c500057aaf6ac4aaa9edf2abca062de49362d5885049040) (l 0x47401c0294f150082428fc4b1aa118bfcef542950f574c00164abf2b18aaa7b16ac728872249965c1558540f54394003d0abf29443286a80064802207bd8a508924020012c2f0ab00c65e49d4e0ed307ac1cbe1a887ce05f09782825f65d3b2b545145b15a552811f8a7ff907e02853ce356615a65009d6be1141fd22b204202 0x7a936a153c446dad044b94e21ceb99619578544d0e60451f3894c8704004352ae2abcae92ae2a914a940e500a1aa0012c2f6ab00c95f09d4e0dd2f021ba4bd4983b0a1008a12c48c02092cd58d5141cee50017f2072103d2a852b40a6b28e841dd7f5005400080ae983bee9a14a0019200881ef631569f2cd4b30006b2c202b5 0x3983aa9628fc28d4dc0902f15b355f8261744602d936be3f0ec52814a753702401241b42a8d7b50ad6ab52aa10b0554143215b807c645b2888ae9051f4fd56156a954652794b555e140a2c0a117205ba5f85ca339174aed2527d44569d5985049d45e1732153c546dad044b9586500bc0756116d249a8105ef8c015876a808a7 0x4d518b18a9ba992a8078823d42bf6614d42ceabbaa64460052bb69c30a8b806a5ba83da3a8ae78f477d4d6562d5441a82650f6ed42a401aabba9d446097283ef9907d40953d1442792da452bc2a183c21e9715dd031fe3a03143e2d48d5fd00ba10e56c896ab84a821d650703b0100c6d4ab5ca9da8869a18ca01a701f1812eb 0x9d6943609fd753955752499483e52861861aa903e80813f567d54d5559482ba3ca40c1a552a55485489729da4a4f9b8b21177f92a1a713b654a890720295f887ba6470988a9d15452c547267ba84aa72a94ad6aa86ad72a60ad160e8688fbb6aee26ed1201180b0a9506073af908e94742fe0b33b8cecd288080a160ad9217fd 0x10e1f4ac1ab02ac2ad2c1395d2514f352faa28f84ea08a9f8a49f31370e862950a872b6ebd9419f633082ca698bffcb451a9b470141a60c31963028036007141530c8c118652c8a4ea110498ca852a90039181c953e83b142568954052cc8c49944668712ef2048c6652775004d00465caab0aa8a946a7daa82ad0a9454830c2 0x6814d42deabfaa64460092bb69c30a8b80725ba97015cf79d5935350d401555fd6e02304d941f71e8702ba6a39159a92089fb12bc6773e956bffd0d40155f391d4f480aafa877d1d0f400df8380410e150f3e94864892810d897ca99650381464d5133b158356055855511409ff480aafa877d10c8e87a006fd125070083630e 0x849e2ddc448016290af0af3d0304a14394c42a90ae122400b1c6f073de046028a1b60d4020e045544e56cd451f4e89b2af2abdaa92ab92c04b752e955a56d15515715554f78c600689b2958aac2ad2a07008284abe265168027ea0aaadeb700cb43d17f53815180e456224ba91d8eca84599cabaab28a9fa992a8078825d42bf) (l 0xc0a1c3aa88a21c60d5815611585513970a288a28fb48a9b284ea08a9f8a5f28e149f7f383d6002c50f1268d5aa0a3b48b24023016046a128a529588994ae82bc2818290a57ab042318a50a60281460d55056cd409f001468789022a48016528f4130c4d546294aa50a642984aa92aa8a7f2b48a8df962803dc60a2c3c70a4fb8 0xc6032087cb853e95b155115aa508b8ce07210184a862cb0038230bb5d0a50a0c28ceef1a13d5e2553944140c128507031b242e15aa5719cc85a1960942846612aa8a5329fca8dfbf04cb281c0a306ac22b0aaa22813e942cb030950c503821278d09ea2dfb3e8414a72a50ac907038cf50107ff4509ea667fc59d00600e0103 0x2b60a296d4af36968c2d3eb5aad8aefaafcae828b9507ff5545caa4fa6ea0da820a690a3c447a88e85a089da800b450f15f193816755a959355f94f45f4d0bee9ba836a7e29faa99f4944eab53b64a86ab6ea08281cabead24d283381aaeea340192f155b500825e4427a807b161d4e54f09912956c1e61de40c17422ea0e010 0xa98adbaa0011958f546fd265c40662858542a35a6aa12f8a8c809b2a38ae900056d97e20cfe69147d42046baa97aaaeaadcaa9aaa8a0cab72aaa7a20a092802a1140bca81834aadf2a78e9a8068e35694b56d956d55715aa45929b81207183154c539821968a2daaa6b5aaa2a7e2ec645185500153b59c074286459d4442467e 0xf692faa55a0a8883823d312dfdfacd3834094b4820677f6508cadeafb0ae80baa561475077d3654dd41f704d1b747144c50015b95147cdc0fcf5d2ac37056ab003cd61836dec00130b1894cfbb73ea8184272aa1960a2402836e802522b8c3cd47e15aa6e0c9514f662a34114ab0c3d64333bcc8cc50a0a856e7e22c83330d62 0x4740e050654837870040f2561158852557e4210a3d07861006875668a9a4150f3aa58a22b8dfef19c561dc84217e419687a0f0b998401a1a2abc2a2caf60cc5d06f54f65549553317d825025d36517541f73dd510310a2a6e2e5107c46570c1032caf129d0f6d02087088184562167e7c832d0f41e18401a1a2abc2b5aa003dc 0x55668c0a804eb71f4180835f41147a0103c94101c2ab62bc4af1a8f49f0712fe550208a0415b5e794b14454214786340681527a5666223817de4a83dd4822d05b95719d82574806a5981fe9ca832a0fb9eea0aaa87c18601d51deac42892a04ba859a63d08e01070c101c2a722ad8acb2bc4a9aa805a1c0c09c0c449aafb88aa 0x34d4d23b313075d50f3fd5e754b146571bdea3a6ac22acca07f800ab1a70a9da9660fba26a010b1416507950150077f126afcb250c89038996a29a84c508e9aafc3c97eaafab70a0dab76a541b756f1554f2b541221489d0bf0081cc5f850a6aa83c3856130aac4abf0465452544fe5704f85c958251cd7c09085f7d291e1507) (l 0xe8a12625ea980ab02aaea2972d642014cb2cbf95d524c05d6ea2e0a0064a6955995350a22800a15b952854533bd7457497e342a28547a85b184503fcff560d4c041afadcb883d0083d8a08007538d56e56615e457954e551e8a209943dbb50a900d29d4219cd43500696e029ce53a3fd51750203b00655755d057495175159d1 0xdcaa062b2b73e62f8602d145c2fab900ad4ad2d5c3cbb2087faa0af323314282ad5b9f88b5f54b45880520c5f7cd7e505b4556951a75515ad56e55af50ca52bc9a42bf220d94182faa92296ab4162b41fca7504c1c55595b9546dd6bf400c92b02ae3388aa8fa82aaa7ab74b51108ff8833f990e632f25895027daa54e553c54 0x7ee97ad04365618682bacab196673a098f528f949f7151714248af4a8289212f54854005f7252ceff33965348c9008c05811a8ea3f0b553702429e42456973839eaf9fce8b24f42061e8221a790915a5f9946aa83fa60a7011ada9579553cc300c1b216ab6193abe54d4a9e8ad515a5b20dc7aa0aa8ac5de2e320242a94a89fe 0x54262a91aa787cc6674e80e010787d26c11352917c0073d2415808140262f82c5254fc52b02e131548d53c2087cc8bf6c06b2b640703b0100c6602a0ea296ae2846e33896ae6ab72aa62a76a04ba42a28aa7ca03782ea64382662111caa7e94799468d55295225ea10a97ce352bf42663cb154f023060d90b2aa2966a2d62aab 0x83a8a5ab8a11a98ae3380ab8124e2207192194a64ac20ecb16ac62b1aaa40d052cd4f7534deb4682a903e8a87bd08667655226a071c67d8b0678655aa26a150da392ae6296c06868085f7a53debc344d4ab50a8b8a7b916c4eb229d167d695a57b53d8a0f734dc63d68857569516670039f52520e303e1f41d808150f067e22d 0xaa62bb0ad92b8ce5158d3e50bd4b306542150ca08aa00cf558d56e1eea7d0b35520680d053114c7455a9b472541a60c7106c00e2d5e93aadcfb53da9163d8a0f770bcd0188aad2956b8b1ee4f7aa49b057140655abd162b4a702925e25201f0fa02001954c5543c43525419f058e6a81fe93ab600f8d90100c6032087cc05910 0x5768c4a804e9b025500be08ea3f063559050895da504813e24055dcc0d989228a8a82a9fea83aa10af16e550a5199553557d4430254a20c2832ac42e85c6708b07d296171524b18ab9588b82afca9e2bc2a0bae44d0188ab1aadc24905e442baf9c4f0ab2a62b7100056c1e601836407008063019043e602bd4a40527dca8372 0xabb28e145f750574228b8468b2966a8c2b84a10a812a5168c18564c23506550675909c159526168c03fe61a806bf7a590418c42614c055c9560045806aaca3084123ad54c345f7c39633eabdab00a9b1fc5e98881a426c1c86ca9b5be0863543c08576559e4e2a8afb15b6512893e1efb12a3378250674b949054e1f723dd494) (l 0x19555d4097580c4a8faaab19c23c835f0c8220f02e4a72a9d2abbabd4aa0aa4683aa10a6aab98fc5184ab2aab8a59aa9e04a944185065742aba8a2e9c0ea1d0a0165524f57f04fc1d55f8b3ca7ba9f8a502668c4a804f10ab1aac82bb4aca25e06caa9868bcd20a84915885025c54502157a562957073c670780fc5f1874aaea 0xb58004a832ad1846a0c2998a7e2c42a51199c03f814afc4c35f63558e563d590502d5a40e47e89a2a4ca9e1043e600f8b8080a8a8cce2f10034e80174d552e52f935465149208c695105ac8d98897a703314ea06060d5de52f95fc55c95085a78d72a5cacb285d44808c16b30957655717462a9eb10329228a8a2cae859308d4 0x81aac31e554c1552500002207bc045015509570941856854000a809152e5300ea7c442221419c63535946228f80492417f849888652bf6e54917048e4527128841d7049e8808e41206062f9008059e53ed44219035dad570865a9504845a45008276201fd17e689604084066aba6c4afb0b0840841f9233553d5f8b3ca7ba8b1 0xa92281c72955d50a15c611048cda518b6aa437fee840f00944228738a43317fb8caab288cad2aaa9e9928cea21349866249209241d759142201fd900ea041d9481167f6895f2c5e7fd5293f1a280082b20c722d25cc0171881ce30fc84b21124825b052caf5e5100a38e17280563576b0002610f56755a157ed4220f7a26ab4a 0x76b1c8003ca05a950083de0e7b7ead5082f628245d700941e2e3b640219348a42853281134824c873954720141fd5df8bdca2014d155650000e2812a002fe34c 0 0 0) z)
z
z
z
z
z)
open T8 in private def allData:T8:=n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bH:D allData 53 0 (BR.at allData 0 0)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bI:D allData 27 53 (BR.at allData 12 854)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bJ:D allData 64 80 (BR.at allData 24 672)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bK:D allData 64 144 (BR.at allData 29 398)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bL:D allData 64 208 (BR.at allData 30 493)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bM:D allData 64 272 (BR.at allData 31 505)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bN:D allData 64 336 (BR.at allData 32 639)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bO:D allData 24 400 (BR.at allData 33 587)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bP:D allData 15 424 (BR.at allData 46 347)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bQ:D allData 18 439 (BR.at allData 60 111)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bD:D allData 17 457 (BR.at allData 70 127)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bE:D allData 21 474 (BR.at allData 83 777)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bF:D allData 26 495 (BR.at allData 97 638)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bR:D allData 14 521 (BR.at allData 109 730)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bS:D allData 56 535 (BR.at allData 123 485)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bT:D allData 25 591 (BR.at allData 136 864)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bU:D allData 20 616 (BR.at allData 151 6)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bV:D allData 8 636 (BR.at allData 163 495)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bW:D allData 18 644 (BR.at allData 174 506)=true:=by decide+kernel
private theorem bs {g:Table} (hp:O g) (hm:I g)
  (b0:a9 g) (ab:a6 g) (ax:a7 g)
  (ha:aj g):False:=by
 have step:=fun k ci wi bit h ok=>b6 hp hm b0 ab ax ha allData k ci (BR.at allData wi bit) h ok
 have h: ∀j<0,H (val g) (Q (multiLits.get 9 j)):=fun _ hj=>by omega
 have h:=step 53 0 0 0 h bH
 have h:=step 27 53 12 854 h bI
 have h:=step 64 80 24 672 h bJ
 have h:=step 64 144 29 398 h bK
 have h:=step 64 208 30 493 h bL
 have h:=step 64 272 31 505 h bM
 have h:=step 64 336 32 639 h bN
 have h:=step 24 400 33 587 h bO
 have h:=step 15 424 46 347 h bP
 have h:=step 18 439 60 111 h bQ
 have h:=step 17 457 70 127 h bD
 have h:=step 21 474 83 777 h bE
 have h:=step 26 495 97 638 h bF
 have h:=step 14 521 109 730 h bR
 have h:=step 56 535 123 485 h bS
 have h:=step 25 591 136 864 h bT
 have h:=step 20 616 151 6 h bU
 have h:=step 8 636 163 495 h bV
 have h:=step 18 644 174 506 h bW
 have hlast:=h 661 (by omega)
 have hzero:multiLits.get 9 661=0:=by decide+kernel
 rw [hzero] at hlast
 exact aM (val g) hlast
private theorem aN {g:Table} (hp:O g) {a b c d:P} {t:Bool}
  (ab:a<b) (bc:b<c) (cd:c<d) (h1:g a b c=t) (h2:g b c d=t):
  g a b d=t/\g a c d=t:=by
 rcases hp a b c d ab bc cd with h | h | h<;>simp_all
private theorem a4 {g:Table} (hp:O g) {S:Finset P} {t:Bool}
  (b0: ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c->(∀x∈S,a<x->x<c->x=b)-> g a b c=t)
  (a b c:P) (ha:a∈S) (hb:b∈S) (hc:c∈S) (ab:a<b) (bc:b<c):g a b c=t:=by
 classical
 by_cases b1: ∀x∈S,a<x->x<c->x=b
 ·exact b0 a ha b hb c hc ab bc b1
 ·push Not at b1
  obtain ⟨x,hx,ax,xc,ne⟩:=b1
  rcases lt_or_gt_of_ne ne with xb | bx
  ·exact (aN hp ax xb bc (a4 hp b0 a x b ha hx hb ax xb) (a4 hp b0 x b c hx hb hc xb bc)).2
  ·exact (aN hp ab bx xc (a4 hp b0 a b x ha hb hx ab bx) (a4 hp b0 b x c hb hx hc bx xc)).1
termination_by c.val-a.val
decreasing_by
 all_goals
  first
  | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
  | exact Nat.sub_lt_sub_left (ab.trans bc) ax
  | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
  | exact Nat.sub_lt_sub_left (ab.trans bc) ab
private theorem card_cons {a:P} {S:Finset P} (h: ∀x∈S,a<x):(insert a S).card=S.card+1:=Finset.card_insert_of_notMem fun ha=>(lt_irrefl a) (h a ha)
private theorem bu {g:Table} {t:Bool} {a b c:P} (ab:a<b) (bc:b<c) (h1:g a b c=t): ∀u∈({a,b,c}:Finset P), ∀v∈({a,b,c}:Finset P), ∀w∈({a,b,c}:Finset P),u<v->v<w->(∀x∈({a,b,c}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw _
 have hab:a.val<b.val:=ab;have ax:b.val<c.val:=bc
 have b0:u.val<v.val:=uv;have b1:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
 rcases hu with rfl | rfl | rfl<;>rcases hv with rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl<;>first | exact h1 | omega
private theorem az {g:Table} {t:Bool} {a b c d:P} (ab:a<b) (bc:b<c) (cd:c<d)
  (h1:g a b c=t) (h2:g b c d=t):
  ∀u∈({a,b,c,d}:Finset P), ∀v∈({a,b,c,d}:Finset P), ∀w∈({a,b,c,d}:Finset P),u<v->v<w->(∀x∈({a,b,c,d}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b1:b.val<c.val:=bc;have b2:c.val<d.val:=cd
 have b3:u.val<v.val:=uv;have br:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
 rcases hu with rfl | rfl | rfl | rfl
 ·have b0:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl<;>omega
  subst b0
  rcases hw with rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;have:=ax c (by simp) (ab.trans bc) cd;exact bc.ne' this
 ·rcases hv with rfl | rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl | rfl<;>first | exact h2 | omega
 ·rcases hv with rfl | rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl | rfl<;>omega
 ·rcases hv with rfl | rfl | rfl | rfl<;>omega
private theorem aA {g:Table} {t:Bool} {a b c d e:P}
  (ab:a<b) (bc:b<c) (cd:c<d) (de:d<e)
  (h1:g a b c=t) (h2:g b c d=t) (h3:g c d e=t):
  ∀u∈({a,b,c,d,e}:Finset P), ∀v∈({a,b,c,d,e}:Finset P), ∀w∈({a,b,c,d,e}:Finset P),u<v->v<w->(∀x∈({a,b,c,d,e}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b3:b.val<c.val:=bc
 have br:c.val<d.val:=cd;have bx:d.val<e.val:=de
 have cA:u.val<v.val:=uv;have cB:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu
 rcases hu with rfl | b0
 ·simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  have b1:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·exact (ax b (by simp) ab ((bc.trans cd).trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl | rfl<;>omega
  subst b1
  rcases hw with rfl | rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) cd)
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) (cd.trans de))
 ·have b1:v∈({b,c,d,e}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv b0⊢
   rcases hv with rfl | b1
   ·rcases b0 with rfl | rfl | rfl | rfl<;>omega
   ·exact b1
  have b2:w∈({b,c,d,e}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hw b0⊢
   rcases hw with rfl | b2
   ·rcases b0 with rfl | rfl | rfl | rfl<;>omega
   ·exact b2
  exact az bc cd de h2 h3 u (by simpa using b0) v b1 w b2 uv vw (fun x hx=>ax x (Finset.mem_insert_of_mem hx))
private theorem bv {g:Table} {t:Bool} {a b c d e f:P}
  (ab:a<b) (bc:b<c) (cd:c<d) (de:d<e) (ef:e<f)
  (h1:g a b c=t) (h2:g b c d=t) (h3:g c d e=t) (h4:g d e f=t):
  ∀u∈({a,b,c,d,e,f}:Finset P), ∀v∈({a,b,c,d,e,f}:Finset P), ∀w∈({a,b,c,d,e,f}:Finset P),u<v->v<w->(∀x∈({a,b,c,d,e,f}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b3:b.val<c.val:=bc
 have br:c.val<d.val:=cd;have bx:d.val<e.val:=de;have cA:e.val<f.val:=ef
 have cB:u.val<v.val:=uv;have cC:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu
 rcases hu with rfl | b0
 ·simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  have b1:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·exact (ax b (by simp) ab ((bc.trans cd).trans vw)).symm
   ·exact (ax b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl | rfl | rfl<;>omega
  subst b1
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) cd)
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) (cd.trans de))
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
 ·have b1:v∈({b,c,d,e,f}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv b0⊢
   rcases hv with rfl | b1
   ·rcases b0 with rfl | rfl | rfl | rfl | rfl<;>omega
   ·exact b1
  have b2:w∈({b,c,d,e,f}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hw b0⊢
   rcases hw with rfl | b2
   ·rcases b0 with rfl | rfl | rfl | rfl | rfl<;>omega
   ·exact b2
  exact aA bc cd de ef h2 h3 h4 u (by simpa using b0) v b1 w b2 uv vw (fun x hx=>ax x (Finset.mem_insert_of_mem hx))
end OMA.bX
open OMA.bX in
theorem cx:OMA.aG.H1:=by
 classical
 dsimp only [OMA.aG.H1]
 intro g hp cD _ cE b1 b0 b2 b3 br
 by_contra bx
 have cF:I g:=by
  intro a b c d e ab bc cd de ⟨h1,h2,h3⟩
  apply cD;refine ⟨{a,b,c,d,e}, ?_, ?_⟩
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact ab;exact ab.trans bc;exact ab.trans (bc.trans cd);exact ab.trans (bc.trans (cd.trans de))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact bc;exact bc.trans cd;exact bc.trans (cd.trans de)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact cd;exact cd.trans de),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact de),Finset.card_singleton]
  ·exact fun x hx y hy z hz xy yz=>a4 hp (aA ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
 have cG:a9 g:=by
  intro a b c d e f ab bc cd de ef ⟨h1,h2,h3,h4⟩
  apply cE;refine ⟨{a,b,c,d,e,f}, ?_, ?_⟩
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl|rfl);exact ab;exact ab.trans bc;exact ab.trans (bc.trans cd);exact ab.trans (bc.trans (cd.trans de));exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact bc;exact bc.trans cd;exact bc.trans (cd.trans de);exact bc.trans (cd.trans (de.trans ef))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact cd;exact cd.trans de;exact cd.trans (de.trans ef)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact de;exact de.trans ef),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact ef),Finset.card_singleton]
  ·exact fun x hx y hy z hz xy yz=>a4 hp (bv ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
 have cB:a6 g:=by
  intro a b c d e f ac cd db ae ef fb ⟨t1,t2,f1,f2⟩
  apply bx;left
  refine ⟨a,b,{a,e,f,b},{a,c,d,b},ac.trans (cd.trans db),by simp,by simp,by simp,by simp, ?_, ?_, ?_, ?_, ?_⟩
  ·intro x hx;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)<;>
    exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
        by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
  ·exact az ae ef fb f1 f2
  ·exact az ac cd db t1 t2
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact ae;exact ae.trans ef;exact ae.trans (ef.trans fb)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact ef;exact ef.trans fb),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact fb),Finset.card_singleton]
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact ac;exact ac.trans cd;exact ac.trans (cd.trans db)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact cd;exact cd.trans db),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact db),Finset.card_singleton]
 have cC:a7 g:=by
  intro a b x d e f ax xb ad de ef fb ⟨t1,f1,f2,f3⟩
  apply bx;right
  refine ⟨a,b,{a,d,e,f,b},{a,x,b},ax.trans xb,by simp,by simp,by simp,by simp, ?_, ?_, ?_, ?_, ?_⟩
  ·intro u hu;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
   rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)<;>
    exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
        by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
  ·exact aA ad de ef fb f1 f2 f3
  ·exact bu ax xb t1
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact ad;exact ad.trans de;exact ad.trans (de.trans ef);exact ad.trans (de.trans (ef.trans fb))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact de;exact de.trans ef;exact de.trans (ef.trans fb)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact ef;exact ef.trans fb),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact fb),Finset.card_singleton]
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro y (rfl|rfl);exact ax;exact ax.trans xb),
     card_cons (by simp only [Finset.mem_singleton];rintro y rfl;exact xb),Finset.card_singleton]
 have cA:aj g:=⟨b1.1,b1.2,b0.1,b0.2.1,b0.2.2.1,b0.2.2.2,b2.1,b2.2,b3.1,b3.2,br.1,br.2⟩
 exact bs hp cF cG cB cC cA
end
section
namespace OMA.bY
private abbrev P:=Fin 16
private abbrev Table:=P->P->P->Bool
private abbrev Clause:=Nat×Nat
private def O (g:Table):Prop:= ∀a b c d:P,a<b->b<c->c<d->(g a b c=g a b d/\g a b d=g a c d)\/(g a b c=g a b d/\g a c d=g b c d)\/(g a b d=g a c d/\g a c d=g b c d)
private def I (g:Table):Prop:= ∀a b c d e:P,a<b->b<c->c<d->d<e-> ¬(g a b c=true/\g b c d=true/\g c d e=true)
private def a9 (g:Table):Prop:= ∀a b c d e f:P,a<b->b<c->c<d->d<e->e<f-> ¬(g a b c=false/\g b c d=false/\g c d e=false/\g d e f=false)
private def a6 (g:Table):Prop:= ∀a b c d e f:P,a<c->c<d->d<b->a<e->e<f->f<b-> ¬(g a c d=true/\g c d b=true/\g a e f=false/\g e f b=false)
private def a7 (g:Table):Prop:= ∀a b x d e f:P,a<x->x<b->a<d->d<e->e<f->f<b-> ¬(g a x b=true/\g a d e=false/\g d e f=false/\g e f b=false)
private def aj (g:Table):Prop:=g 6 7 8=false/\g 7 8 9=false/\g 5 6 7=true/\g 8 9 10=true/\g 3 4 5=false/\g 10 11 12=false/\g 5 6 8=true/\g 7 9 10=true/\g 4 5 7=true/\g 8 10 11=true/\g 5 6 9=false/\g 6 9 10=true
private inductive T8 where
 | z
 | l (a b c d e f g h:Nat)
 | n (a b c d e f g h:T8)
private def T8.get (t:T8) (sh i:Nat):Nat:=
 match t with
 | .z=>0
 | .l a b c d e f g h=>
  match i&&&7 with
  | 0=>a | 1=>b | 2=>c | 3=>d | 4=>e | 5=>f | 6=>g | _=>h
 | .n a b c d e f g h=>
  let ab:=sh-3
  match (i>>>sh)&&&7 with
  | 0=>a.get ab i | 1=>b.get ab i | 2=>c.get ab i | 3=>d.get ab i
  | 4=>e.get ab i | 5=>f.get ab i | 6=>g.get ab i | _=>h.get ab i
private def c3:Nat->Nat
 | 3=>1 | 4=>4 | 5=>10 | 6=>20 | 7=>35 | 8=>56 | 9=>84
 | 10=>120 | 11=>165 | 12=>220 | 13=>286 | 14=>364 | 15=>455 | _=>0
private def c2:Nat->Nat
 | 2=>1 | 3=>3 | 4=>6 | 5=>10 | 6=>15 | 7=>21 | 8=>28
 | 9=>36 | 10=>45 | 11=>55 | 12=>66 | 13=>78 | 14=>91 | 15=>105 | _=>0
private def p (a b c:Nat):Nat:=c3 c+c2 b+a
open T8 in
private def bA:T8:=(n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)
private def aD (i:Nat):Nat:=(bA.get 3 (i>>>6)>>>((i&&&63)*12))&&&0xFFF
private def aa (i:Nat):Nat:=(aD i>>>8)&&&15
private def a1 (i:Nat):Nat:=(aD i>>>4)&&&15
private def a2 (i:Nat):Nat:=aD i&&&15
private def val (g:Table) (i:Nat):Bool:=g (Fin.ofNat 16 (aa i)) (Fin.ofNat 16 (a1 i)) (Fin.ofNat 16 (a2 i))
private theorem bk: ∀a b c:Fin 16,a<b->b<c->aa (p a.val b.val c.val)=a.val/\a1 (p a.val b.val c.val)=b.val/\a2 (p a.val b.val c.val)=c.val:=by
 decide+kernel
private theorem bi: ∀i:Fin 560,aa i.val<a1 i.val/\a1 i.val<a2 i.val/\a2 i.val<16/\p (aa i.val) (a1 i.val) (a2 i.val)=i.val:=by
 decide+kernel
@[simp] private theorem C (g:Table) (a b c:P) (ab:a<b) (bc:b<c):val g (p a.val b.val c.val)=g a b c:=by
 have h:=bk a b c ab bc
 unfold val
 rw [h.1,h.2.1,h.2.2]
 simp
private def pt (i:Nat):Nat:=Nat.shiftLeft 1 i
@[simp] private theorem Z (i j:Nat):(pt i).testBit j=decide (i=j):=by
 simp [pt,Nat.shiftLeft_eq,Nat.testBit_two_pow]
private theorem L (x:Nat):x&&&15<16:=by
 have h:x&&&15=x%16:=Nat.and_two_pow_sub_one_eq_mod x 4
 omega
private theorem U {x:Nat} (h:(x != 0)=true):x≠0:=by simpa using h
private def H (v:Nat->Bool) (c:Clause):Prop:= ∃i,(c.1.testBit i=true/\v i=true)\/(c.2.testBit i=true/\v i=false)
private def J (v:Nat->Bool) (s:Clause):Prop:=(∀i,s.1.testBit i=true->v i=true)/\(∀i,s.2.testBit i=true->v i=false)
private def R (v:Nat->Bool):Option Clause->Prop
 | none=>False
 | some s=>J v s
private def bG (v:Nat->Bool):Option (Option Clause)->Prop
 | none=>True
 | some none=>False
 | some (some s)=>J v s
private def F (o:Option Clause) (f:Clause->Option Clause):Option Clause:=
 match o with | none=>none | some s=>f s
private theorem G {v:Nat->Bool} {o:Option Clause} {f:Clause->Option Clause}
  (ho:R v o) (hf: ∀s,J v s->R v (f s)):R v (F o f):=by
 cases o with | none=>exact ho | some s=>exact hf s ho
private def ap (a b:Nat):Nat:=a^^^(a&&&b)
private def rem (c s:Clause):Clause:=(ap c.1 s.2,ap c.2 s.1)
private theorem bz {v:Nat->Bool} {c s:Clause}
  (hc:H v c) (hs:J v s):H v (rem c s):=by
 rcases hc with ⟨i,⟨hi,hv⟩ | ⟨hi,hv⟩⟩
 ·have hnot:s.2.testBit i=false:=Bool.eq_false_iff.mpr fun h=>by simpa [hv] using hs.2 i h
  exact ⟨i,Or.inl ⟨by simp [rem,ap,Nat.testBit_xor,hi,hnot],hv⟩⟩
 ·have hnot:s.1.testBit i=false:=Bool.eq_false_iff.mpr fun h=>by simpa [hv] using hs.1 i h
  exact ⟨i,Or.inr ⟨by simp [rem,ap,Nat.testBit_xor,hi,hnot],hv⟩⟩
private theorem aM (v:Nat->Bool): ¬H v (0,0):=by simp [H]
private theorem X {a b:Nat} (h:a&&&b≠0): ∃i,a.testBit i=true/\b.testBit i=true:=by
 by_contra! hall
 apply h
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
 cases ha:a.testBit i
 ·exact Or.inl rfl
 ·exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))
private theorem b8 {v:Nat->Bool} {s:Clause}
  (hs:J v s) (h:s.1&&&s.2≠0):False:=by
 obtain ⟨i,h1,h2⟩:=X h
 have e1:=hs.1 i h1;have e2:=hs.2 i h2;rw [e1] at e2;exact Bool.noConfusion e2
private def a8 (x:Nat):Nat:=
 let (x,r):=if x>>>512 != 0 then (x>>>512,512) else (x,0)
 let (x,r):=if x>>>256 != 0 then (x>>>256,r+256) else (x,r)
 let (x,r):=if x>>>128 != 0 then (x>>>128,r+128) else (x,r)
 let (x,r):=if x>>>64 != 0 then (x>>>64,r+64) else (x,r)
 let (x,r):=if x>>>32 != 0 then (x>>>32,r+32) else (x,r)
 let (x,r):=if x>>>16 != 0 then (x>>>16,r+16) else (x,r)
 let (x,r):=if x>>>8 != 0 then (x>>>8,r+8) else (x,r)
 let (x,r):=if x>>>4 != 0 then (x>>>4,r+4) else (x,r)
 let (x,r):=if x>>>2 != 0 then (x>>>2,r+2) else (x,r)
 if x>>>1 != 0 then r+1 else r
private theorem bC {v:Nat->Bool} {i:Nat} (h:H v (pt i,0)):v i=true:=by simpa [H] using h
private theorem bB {v:Nat->Bool} {i:Nat} (h:H v (0,pt i)):v i=false:=by simpa [H] using h
private theorem bg {v:Nat->Bool} {s:Clause} {i:Nat}
  (hs:J v s) (hi:v i=true):J v (s.1 |||pt i,s.2):=by
 refine ⟨fun j hj=> ?_,hs.2⟩
 simp only [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at hj
 exact hj.elim (hs.1 j) (fun e=>e▸hi)
private theorem bf {v:Nat->Bool} {s:Clause} {i:Nat}
  (hs:J v s) (hi:v i=false):J v (s.1,s.2 |||pt i):=by
 refine ⟨hs.1,fun j hj=> ?_⟩
 simp only [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at hj
 exact hj.elim (hs.2 j) (fun e=>e▸hi)
private theorem aX {v:Nat->Bool} {s:Clause} {m:Nat}
  (hs:J v s) (hm: ∀j,m.testBit j=true->v j=false):
  J v (s.1,s.2 |||m):=by
 refine ⟨hs.1,fun j hj=> ?_⟩
 rw [Nat.testBit_or,Bool.or_eq_true] at hj
 exact hj.elim (hs.2 j) (hm j)
private def W (a b:Nat):Nat:=((1<<<a)-1)<<<(c3 b+c2 a)
private def aE (b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>aE b c k (d+1) (acc |||pt (p b c d))
private def a0 (b c:Nat):Nat:=aE b c (15-c) (c+1) 0
private def aU:Nat->Nat
 | 2=>0x1
 | 3=>0xe
 | 4=>0x3f0
 | 5=>0xffc00
 | 6=>0x7fff00000
 | 7=>0xfffff800000000
 | 8=>0xfffffff00000000000000
 | 9=>0xfffffffff000000000000000000000
 | 10=>0x1fffffffffff000000000000000000000000000000
 | 11=>0xfffffffffffffe00000000000000000000000000000000000000000
 | 12=>0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
 | 13=>0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
 | 14=>0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 15=>0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | _=>0
private def aV:Nat->Nat
 | 0=>0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
 | 1=>0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
 | 2=>0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
 | 3=>0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
 | 4=>0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
 | 5=>0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
 | 6=>0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
 | 7=>0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
 | 8=>0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
 | 9=>0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
 | 10=>0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
 | 11=>0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 12=>0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 13=>0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | _=>0
private theorem ak {a b j:Nat} (ha:a<b) (hb:b<16)
  (hj:(W a b).testBit j=true):
  ∃x:P,x.val<a/\j=p x.val a b:=by
 unfold W at hj
 rw [Nat.testBit_shiftLeft] at hj
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hj
 have ab:j-(c3 b+c2 a)<a:=by
  have h2:=hj.2
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h2
  exact h2
 exact ⟨⟨j-(c3 b+c2 a),by omega⟩,ab,by dsimp only;unfold p;omega⟩
private theorem aZ {b c j:Nat}: ∀k d acc,c<d->(k>0->d+k≤16)->(acc.testBit j=true-> ∃e:P,c<e.val/\j=p b c e.val)->(aE b c k d acc).testBit j=true-> ∃e:P,c<e.val/\j=p b c e.val:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab hj;exact ab hj
 | succ k ih=>
  intro d acc hd hle ab hj
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega) _ hj
  intro h
  rw [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | rfl
  ·exact ab h
  ·have:=hle (by omega);exact ⟨⟨d,by omega⟩,hd,rfl⟩
private theorem al {b c j:Nat} (hc:c<16)
  (hj:(a0 b c).testBit j=true): ∃d:P,c<d.val/\j=p b c d.val:=
 aZ (15-c) (c+1) 0 (by omega) (by intro _;omega) (by simp) hj
private theorem aP {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h1:val g (p a b c)=true) (h2:val g (p b c d)=true):
  val g (p c d e)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pa pb pc hab ab] at h1;rw [C g pb pc pd ab ax] at h2
 rw [C g pc pd pe ax b0]
 cases h3:g pc pd pe; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private theorem aK {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h2:val g (p b c d)=true) (h3:val g (p c d e)=true):
  val g (p a b c)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pb pc pd ab ax] at h2;rw [C g pc pd pe ax b0] at h3
 rw [C g pa pb pc hab ab]
 cases h1:g pa pb pc; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private theorem aL {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h1:val g (p a b c)=true) (h3:val g (p c d e)=true):
  val g (p b c d)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pa pb pc hab ab] at h1;rw [C g pc pd pe ax b0] at h3
 rw [C g pb pc pd ab ax]
 cases h2:g pb pc pd; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private def au (pos b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>
  let ab:=if pos.testBit (p b c d) then acc |||a0 c d else acc
  au pos b c k (d+1) ab
private def av (pos a b:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,x,acc=>
  let ab:=if pos.testBit (p x a b) then acc |||W x a else acc
  av pos a b k (x+1) ab
private def aw (pos b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>
  let ab:=if pos&&&a0 c d != 0 then acc |||pt (p b c d) else acc
  aw pos b c k (d+1) ab
private def ay (pos a b:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,x,acc=>
  let ab:=if pos&&&W x a != 0 then acc |||pt (p x a b) else acc
  ay pos a b k (x+1) ab
private def aB (pos a b c:Nat):Nat:=
 let mL:=W a b
 let mR:=a0 b c
 let ab:=pos&&&mL
 let ax:=pos&&&mR
 let acc:=if ab != 0 then mR else 0
 let acc:=if ax != 0 then acc |||mL else acc
 let acc:=if ax != 0 then au pos b c (15-c) (c+1) acc else acc
 let acc:=if ab != 0 then av pos a b a 0 acc else acc
 let acc:=if pos&&&aV c != 0 then aw pos b c (14-c) (c+1) acc else acc
 if pos&&&aU a != 0 then ay pos a b (a-1) 1 acc else acc
private theorem bl {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c)
  (hv:val g (p a b c)=true):
  ∀k d acc,c<d->(k>0->d+k≤16)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(au pos b c k d acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab;exact ab
 | succ k ih=>
  intro d acc hd hle ab
  have ax:d<16:=by have:=hle (by omega);omega
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hbit
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨e,b1,rfl⟩:=al ax hj
    exact aP hm hab b0 hd b1 e.isLt hv (hp _ hbit)
  ·exact ab j hj
private theorem bm {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀k x acc,(k>0->x+k≤a)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(av pos a b k x acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ ab;exact ab
 | succ k ih=>
  intro x acc hle ab
  have ax:x<a:=by have:=hle (by omega);omega
  apply ih (x+1) _ (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hbit
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨y,b1,rfl⟩:=ak ax (by omega) hj
    exact aK hm b1 ax hab b0 hc (hp _ hbit) hv
  ·exact ab j hj
private theorem bn {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (ax:b<c)
  (hv:val g (p a b c)=true):
  ∀k d acc,c<d->(k>0->d+k≤15)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(aw pos b c k d acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab;exact ab
 | succ k ih=>
  intro d acc hd hle ab
  have b3:d<15:=by have:=hle (by omega);omega
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·rw [Z,decide_eq_true_eq] at hj;subst j
    obtain ⟨idx,b2,b1⟩:=X (U hne)
    obtain ⟨e,b0,rfl⟩:=al (by omega) b1
    exact aL hm hab ax hd b0 e.isLt hv (hp _ b2)
  ·exact ab j hj
private theorem bo {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀k x acc,(k>0->x+k≤a)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(ay pos a b k x acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ ab;exact ab
 | succ k ih=>
  intro x acc hle ab
  have ax:x<a:=by have:=hle (by omega);omega
  apply ih (x+1) _ (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·rw [Z,decide_eq_true_eq] at hj;subst j
    obtain ⟨idx,b2,b1⟩:=X (U hne)
    obtain ⟨y,b3,rfl⟩:=ak ax (by omega) b1
    exact aL hm b3 ax hab b0 hc (hp _ b2) hv
  ·exact ab j hj
private theorem bb {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (ax:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀j,(aB pos a b c).testBit j=true->val g j=false:=by
 unfold aB;dsimp only
 have h1: ∀j,(if (pos&&&W a b) != 0 then a0 b c else 0).testBit j=true->val g j=false:=by
  intro j hj;split at hj
  ·rename_i hne
   obtain ⟨k,b2,b1⟩:=X (U hne)
   obtain ⟨x,b3,rfl⟩:=ak hab (by omega) b1
   obtain ⟨d,b0,rfl⟩:=al hc hj
   exact aP hm b3 hab ax b0 d.isLt (hp _ b2) hv
  ·simp at hj
 have h2: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&a0 b c) != 0 then acc |||W a b else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨k,b2,b1⟩:=X (U hne)
    obtain ⟨d,b0,rfl⟩:=al hc b1
    obtain ⟨x,b3,rfl⟩:=ak hab (by omega) hj
    exact aK hm b3 hab ax b0 d.isLt hv (hp _ b2)
  ·exact ab j hj
 have h3: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&a0 b c) != 0 then au pos b c (15-c) (c+1) acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bl hm hp hab ax hv (15-c) (c+1) acc (by omega) (by intro _;omega) ab j hj
  ·exact ab j hj
 have h4: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&W a b) != 0 then av pos a b a 0 acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bm hm hp hab ax hc hv a 0 acc (by intro _;omega) ab j hj
  ·exact ab j hj
 have h5: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&aV c) != 0 then aw pos b c (14-c) (c+1) acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bn hm hp hab ax hv (14-c) (c+1) acc (by omega) (by intro _;omega) ab j hj
  ·exact ab j hj
 have h6: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&aU a) != 0 then ay pos a b (a-1) 1 acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bo hm hp hab ax hc hv (a-1) 1 acc (by intro _;omega) ab j hj
  ·exact ab j hj
 exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))
private def addLit (s:Clause) (v:Nat) (sign:Bool):Option Clause:=if v<560 then
  let b:=pt v
  if sign then
   if s.2&&&b != 0 then none
   else if s.1&&&b != 0 then some s
   else
    let p':=s.1 |||b
    let n':=s.2 |||aB s.1 (aa v) (a1 v) (a2 v)
    if p'&&&n' != 0 then none else some (p',n')
  else
   if s.1&&&b != 0 then none
   else some (s.1,s.2 |||b)
 else some s
private theorem K {g:Table} (hm:I g) {s:Clause} {v:Nat} {sign:Bool}
  (hs:J (val g) s) (hv:val g v=sign):R (val g) (addLit s v sign):=by
 unfold addLit;dsimp only
 split
 ·rename_i hlt
  cases sign
  ·simp only [Bool.false_eq_true,ite_false]
   split
   ·rename_i hne
    obtain ⟨k,h1,h2⟩:=X (U hne)
    rw [Z,decide_eq_true_eq] at h2;subst k
    have:=hs.1 v h1;rw [hv] at this;exact Bool.noConfusion this
   ·exact bf hs hv
  ·simp only [ite_true]
   split
   ·rename_i hne
    obtain ⟨k,h1,h2⟩:=X (U hne)
    rw [Z,decide_eq_true_eq] at h2;subst k
    have:=hs.2 v h1;rw [hv] at this;exact Bool.noConfusion this
   ·split
    ·exact hs
    ·have hc:=bi ⟨v,hlt⟩
     have b0:val g (p (aa v) (a1 v) (a2 v))=true:=by rw [hc.2.2.2];exact hv
     have ax:=bg hs hv
     have ab:=aX ax (bb hm hs.1 hc.1 hc.2.1 hc.2.2.1 b0)
     split
     ·rename_i hne;exact b8 ab (U hne)
     ·exact ab
 ·exact hs
open T8 in
private def bp:T8:=(l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def ai (idx:Nat):Nat:=(bp.get 0 (idx>>>5)>>>((idx&&&31)*8))&&&0xFF
private def E (b0 b1 b2 b3:Bool):Nat:=(if b0 then 1 else 0) |||(if b1 then 2 else 0) |||(if b2 then 4 else 0) |||(if b3 then 8 else 0)
private theorem bq: ∀m:Fin 16,(m.val=0\/m.val=1\/m.val=3\/m.val=7\/m.val=15\/m.val=14\/m.val=12\/m.val=8)-> ∀p4 n4:Fin 16,(m.val&&&p4.val=p4.val)->(((15^^^m.val)&&&n4.val)=n4.val)->
    let r:=ai (p4.val*16+n4.val)
    r≠255/\(m.val&&&(r&&&15)=(r&&&15))/\(((15^^^m.val)&&&(r>>>4))=(r>>>4)):=by
 decide+kernel
private theorem bd: ∀p4 n4:Fin 16,
   let r:=ai (p4.val*16+n4.val)
   r≠255->((r&&&15)&&&p4.val=p4.val)/\((r>>>4)&&&n4.val=n4.val)/\r>>>4<16:=by
 decide+kernel
private theorem aY {g:Table} (hp:O g) {a b c d:P}
  (ab:a<b) (bc:b<c) (cd:c<d):
  let m:=E (g a b c) (g a b d) (g a c d) (g b c d)
  m=0\/m=1\/m=3\/m=7\/m=15\/m=14\/m=12\/m=8:=by
 have h:=hp a b c d ab bc cd
 cases e0:g a b c<;>cases e1:g a b d<;>cases e2:g a c d<;>cases e3:g b c d<;>simp_all [E]
private def M (s:Clause) (mask bit i:Nat) (sign:Bool):Option Clause:=if mask&&&bit != 0 then addLit s i sign else some s
private theorem T {g:Table} (hm:I g) {s:Clause} {mask bit i:Nat} {sign:Bool}
  (hs:J (val g) s) (himp:mask&&&bit≠0->val g i=sign):
  R (val g) (M s mask bit i sign):=by
 unfold M;split
 ·rename_i hne;exact K hm hs (himp (U hne))
 ·exact hs
private def af (s:Clause) (w:Nat):Option Clause:=
 let a:=(w>>>12)&&&15;let b:=(w>>>8)&&&15
 let c:=(w>>>4)&&&15;let d:=w&&&15
 if a<b/\b<c/\c<d then
  let i0:=p a b c;let i1:=p a b d;let i2:=p a c d;let i3:=p b c d
  let p4:=E (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
  let n4:=E (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
  let r:=ai (p4*16+n4)
  if r==255 then none
  else
   let np:=(r&&&15)^^^p4
   let nn:=(r>>>4)^^^n4
   F (M s np 1 i0 true) fun s=>
   F (M s np 2 i1 true) fun s=>
   F (M s np 4 i2 true) fun s=>
   F (M s np 8 i3 true) fun s=>
   F (M s nn 1 i0 false) fun s=>
   F (M s nn 2 i1 false) fun s=>
   F (M s nn 4 i2 false) fun s=>
   M s nn 8 i3 false
 else some s
private theorem bj {b0 b1 b2 b3 q0 q1 q2 q3:Bool}
  (h0:q0=true->b0=true) (h1:q1=true->b1=true)
  (h2:q2=true->b2=true) (h3:q3=true->b3=true):
  (E b0 b1 b2 b3&&&E q0 q1 q2 q3)=E q0 q1 q2 q3:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases q0<;>cases q1<;>cases q2<;>cases q3<;>simp_all [E]
private theorem b5 {b0 b1 b2 b3 q0 q1 q2 q3:Bool}
  (h0:q0=true->b0=false) (h1:q1=true->b1=false)
  (h2:q2=true->b2=false) (h3:q3=true->b3=false):
  ((15^^^E b0 b1 b2 b3)&&&E q0 q1 q2 q3)=E q0 q1 q2 q3:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases q0<;>cases q1<;>cases q2<;>cases q3<;>simp_all [E]
private theorem Y (b0 b1 b2 b3:Bool):E b0 b1 b2 b3<16:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>decide
private theorem aO: ∀m x:Fin 16,m.val&&&x.val=x.val->(x.val&&&1≠0->m.val&&&1≠0)/\(x.val&&&2≠0->m.val&&&2≠0)/\(x.val&&&4≠0->m.val&&&4≠0)/\(x.val&&&8≠0->m.val&&&8≠0):=by
 decide+kernel
private theorem aQ (b0 b1 b2 b3:Bool):((E b0 b1 b2 b3&&&1≠0->b0=true)/\(E b0 b1 b2 b3&&&2≠0->b1=true)/\(E b0 b1 b2 b3&&&4≠0->b2=true)/\(E b0 b1 b2 b3&&&8≠0->b3=true))/\(((15^^^E b0 b1 b2 b3)&&&1≠0->b0=false)/\((15^^^E b0 b1 b2 b3)&&&2≠0->b1=false)/\((15^^^E b0 b1 b2 b3)&&&4≠0->b2=false)/\((15^^^E b0 b1 b2 b3)&&&8≠0->b3=false)):=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>decide
private theorem V {a b bit:Nat} (ab:a&&&b=b) (h:(a^^^b)&&&bit≠0):a&&&bit≠0:=by
 intro h0
 have hb:b&&&bit=0:=by
  rw [<-ab,Nat.and_assoc,Nat.and_comm b bit,<-Nat.and_assoc,h0,Nat.zero_and]
 rw [Nat.and_xor_distrib_right,h0,hb] at h;exact h rfl
private theorem aI {g:Table} (hp:O g) (hm:I g)
  {s:Clause} (hs:J (val g) s) (w:Nat):R (val g) (af s w):=by
 unfold af;dsimp only
 split
 ·rename_i hord
  let pa:P:=⟨(w>>>12)&&&15,L _⟩
  let pb:P:=⟨(w>>>8)&&&15,L _⟩
  let pc:P:=⟨(w>>>4)&&&15,L _⟩
  let pd:P:=⟨w&&&15,L _⟩
  have ab:pa<pb:=hord.1;have bc:pb<pc:=hord.2.1;have cd:pc<pd:=hord.2.2
  have e0:=C g pa pb pc ab bc
  have e1:=C g pa pb pd ab (bc.trans cd)
  have e2:=C g pa pc pd (ab.trans bc) cd
  have e3:=C g pb pc pd bc cd
  let p4:=E (s.1.testBit (p pa.val pb.val pc.val)) (s.1.testBit (p pa.val pb.val pd.val))
    (s.1.testBit (p pa.val pc.val pd.val)) (s.1.testBit (p pb.val pc.val pd.val))
  let n4:=E (s.2.testBit (p pa.val pb.val pc.val)) (s.2.testBit (p pa.val pb.val pd.val))
    (s.2.testBit (p pa.val pc.val pd.val)) (s.2.testBit (p pb.val pc.val pd.val))
  let m:=E (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
  have bx:=aY hp ab bc cd
  have cC:(m&&&p4)=p4:=bj (fun h=>e0▸hs.1 _ h) (fun h=>e1▸hs.1 _ h) (fun h=>e2▸hs.1 _ h) (fun h=>e3▸hs.1 _ h)
  have cB:((15^^^m)&&&n4)=n4:=b5 (fun h=>e0▸hs.2 _ h) (fun h=>e1▸hs.2 _ h) (fun h=>e2▸hs.2 _ h) (fun h=>e3▸hs.2 _ h)
  have br:=bq ⟨m,Y _ _ _ _⟩ bx ⟨p4,Y _ _ _ _⟩ ⟨n4,Y _ _ _ _⟩ cC cB
  have ax:=bd ⟨p4,Y _ _ _ _⟩ ⟨n4,Y _ _ _ _⟩ br.1
  have b3:=(aQ (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
  have b2:=(aQ (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
  have b1:=aO ⟨m,Y _ _ _ _⟩ ⟨ai (p4*16+n4)&&&15,L _⟩ br.2.1
  have cA:15^^^m<16:=Nat.xor_lt_two_pow (n:=4) (by decide) (Y _ _ _ _)
  have b0:=aO ⟨15^^^m,cA⟩ ⟨ai (p4*16+n4)>>>4,ax.2.2⟩ br.2.2
  split
  ·rename_i h255;exact br.1 (beq_iff_eq.mp h255)
  ·refine G (T hm hs fun h=>e0.trans (b3.1 (b1.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e1.trans (b3.2.1 (b1.2.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e2.trans (b3.2.2.1 (b1.2.2.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e3.trans (b3.2.2.2 (b1.2.2.2 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e0.trans (b2.1 (b0.1 (V ax.2.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e1.trans (b2.2.1 (b0.2.1 (V ax.2.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e2.trans (b2.2.2.1 (b0.2.2.1 (V ax.2.1 h)))) fun s hs=> ?_
   exact T hm hs fun h=>e3.trans (b2.2.2.2 (b0.2.2.2 (V ax.2.1 h)))
 ·exact hs
private def a5 (s c:Clause):Option (Option Clause):=
 let r:=rem c s
 if r.1==0&&r.2==0 then some none
 else if r.2==0 then
  let i:=a8 r.1
  if r.1==pt i then some (addLit s i true) else none
 else if r.1==0 then
  let i:=a8 r.2
  if r.2==pt i then some (addLit s i false) else none
 else none
private theorem aJ {g:Table} (hm:I g) {s c:Clause}
  (hs:J (val g) s) (hc:H (val g) c):bG (val g) (a5 s c):=by
 have hr:=bz hc hs
 unfold a5;dsimp only
 generalize b3:rem c s=r at hr⊢
 rcases r with ⟨p',n'⟩;dsimp only
 split
 ·rename_i h0
  simp only [Bool.and_eq_true,beq_iff_eq] at h0
  rw [h0.1,h0.2] at hr;exact aM _ hr
 ·split
  ·rename_i hn0;have ax:n'=0:=beq_iff_eq.mp hn0
   split
   ·rename_i hp;have b2:p'=pt (a8 p'):=beq_iff_eq.mp hp
    rw [b2,ax] at hr
    have ha:=K hm hs (bC hr)
    cases ab:addLit s (a8 p') true<;>rw [ab] at ha<;>exact ha
   ·trivial
  ·split
   ·rename_i hp0;have b0:p'=0:=beq_iff_eq.mp hp0
    split
    ·rename_i hn;have b1:n'=pt (a8 n'):=beq_iff_eq.mp hn
     rw [b0,b1] at hr
     have ha:=K hm hs (bB hr)
     cases ab:addLit s (a8 n') false<;>rw [ab] at ha<;>exact ha
    ·trivial
   ·trivial
open T8 in
private def bt:T8:=(n
(n (l 0x4a8e5e25dc9ab865491a1952348aa55e26f98de9ba6b340139cf5b6b22e6e98cdabf2f796ead8b4e965226f9cde4ee691c019cde6bf3af69fdacea7fab366e9abd9ba62f54a56789be6b789abdef00677bd3a59788ea55e23a94785b6722d6e9d8b9b662f14a5978 0x48d6409acde02737bd6e9c8b5bb362e6d97bc04916754c567b9ba5ef439cdefa7b2af4019acd86a4916093125571a9ee5d96ac4e959209acdef0048da401239c16737bc19cdef00577bd4c597b5ba76320912358a54d1819acde86a48da1932458f255a81239cf 0x491a60a9123166af7a3c957a9ba6f352a497886a4d18139def5b672ad3b9a56004f7bc01239e86a48d53a5947a7f2b790513244a0d91d3b68476bf36fa165234166b3794c697b8aa4d1a1a924605673793c6a4b4148c52091236a7f2f7809adef4184c900139de 0xd677be2a947897a6b356fcdbe08e77bd4c698b05677bd3b9a574a965215b6a78004e6b4059cde0049678015cde8f655b039acde0048e7c0139ef004d6760a9156066b7bc12459e0066b7a3c546986548da0951230048d723d956a01677be3c956b53169ec59adef 0x8654d1a5f96de00673be0a91258aa4d592a394697b66ac129cde81944913a5678a7f6af809abde00e77be0931240048e765f9ade5ba76ac1235cf8f251ed3b9a684a0d51c0239ad04d1a7412469d82484d41239de8f256294c6a7b86a4d2039adef004a7396e9dac 0x5be722e0952368f151a801235e8f726ac12369d4a965e22c53694a959212a3648005673c12459f8f656294c6a8b575a9ee5e96ad86a49599fdeab0d6737a2a9378004d67e3c968b4a9651d6eac8d4e925e21a935652d69e29fcabe5ae69e0012459819448e091135 0x9be6f794c598b5bb36ad1623454a8d9e056cdef575b1ee3d546997b66b0015cef9355a703569cd0a6b3791826474184d1402369f4f1a12d6eadbc066af78129def8f251a80124894eda91d5d6a7c00497380129ac008e6b13b9a5808d1a741245690048f361d3269 0x531a6280125cf41c548c01cdef0d5ab791a592793562b22c934608d1a713a56478f151e40139df9be5f7a5f9cde5ba75ec01235f57229ed4b6a78048e6f1061245048e6b8139ade0e6af78239cde9b25e280129ef08e6b792c467b87248da2a934700497bc01259c) (l 0x491a70356cde00a77bc259def82a4958012cef008da7459acef4eda92001269e4e9651a2c546b0048e6a1a92485bf7aae3c946b0566b35081523048d77d4d697b87549a66e98bc4a1591e0951249396734259cde00e737907351282a48d802369e5bab22d8fbcde 0x82448e00139ac5b671ec12369c4a8e5211735240d5ab359ecdab0048f7a0531245be72ad3b5a4697662f26c978b4f119ee1c956a8f65a314d568b0a737bd4c568b0049a712a493782a44981239ef5f62af14d6a7c5bf7af14e6d8b0495ab0139cde08e6b34139acd 0x67f3af53c9a4b8ee91a21932560d66b796f9cbe00497361c924697a5b3401245e00496763f9ade004d6796ebc8d4a8d91d3b5a485316a2d3c694b8f652f18eacbd8b255a829adef8aa4d214c597a0d277be0931284eda95e5d97bc8fa5ab63c947a004a7351a2978 0x4f6715a3d95ac0d66af013cdefa3e6f7a4d58bc8f151ae4c578a00977be5fd6ce8f715a8012cde4a959e23a945686a4de00239af86a491e5e9abd87249aa5fe9cd460951d4b56788b255e823cdef93966b63d546a97b26b52a467897f2f7a3c94784a8e5581239ac 0x86e88e401245d004917012359c45d58920a91350d15a74256cde008e779072513420d4491923454a9651a0a9136a7faaf56fcebd8f65a2e1a92389be6b3a3d957a008e73d5d6c7893d67781236ad0048f3e3d946c539aa3412369e9395a757d9c8b0166b34123489 0x4dab7a9fabde8f2562e5fd9ce97e6b380159ef095ab780123898f252298e9dbca3a6f363d946a9be63356fadbc0166b780129ae8b25628039acd8648d1802cdef049a77812359d048dab16e9cab04b37be9fcabd5be73792a564700f37be1c3569048e6b52b9a56 0x4f125ed8eadbc4f165ec25cdef535b22e5e96ac5bf3a2e09513497b26ac2356ac8a4d5e19fcdbe004e6b96ead8c8b4d1a62c54690048d754e6c8b87248d4259ade15ab3791a5627870c9a4139abc8f152291726344b159ee1a934746958de5f96ce8724da8136acd 0x8a4d1e12b9a574ee6918359acd5bf7a2d185624049a7362c946a049737a3f59de45c94d0239cef4ace9596f9dbe004d7356fbcde0055ab26f98ce97e5ab93d6c574f1a9ed4b697815ab7bc56abde8b655aa2d956c4f165ea076123539b2354c596a531a5e93c697b) (l 0x4eda5222c34698f96734039cef575aaf14d598b82a4d594c598a57629f0039ade0d26b7a2d53698b0d5a81235ef01737bd2b6a3886a48dc1235ce97f27794d598a53565ec356ace5be72356e9c8d67f3aac013cef04a6b363a945863a72f53d9c680d1a3358f9cde 0x4a8e51c013cde008d67801369c8f15e2a6dc78b00d7378345cde095ab342369cd8fa6b3401259f46098dd3c5a4b4b1a12c0135ef5bf3aad6f9eab46964d93b9a48535a9ed5dac7b8764da92a354886a4d617eacbd4188d163c957b97e6b361c928a87249591a2647 0x97a5af401247982544a00123ef4a4d5192b9a588b0d5ad7e9d8b0566b78346ade048d1a65fe6cd4f5662a1c52694248d16195248460d89d6d9c78468d89c35cdef5be71e13d9c578a4d158139aef048d5a42345690d1ab356d9a8b539762c1235cd8b151aa4e56cd 0x535aaf00123df00a73bc0123ce4b1592e1932488fa56b4359cef004d77d3c698a4f2292d0813248724e2a5f96cd87655aa5fe9ad8fa55b00159ac04d5ab40159ad04e6b7d3d6a4b4f1592d0812454f5a12e4d56ac0a6af794d6a8c8648d226f9abe468a4dd2c397a 0x5737be3c547b82449195d6c8b004e7366c97ab04e6b396f9cbd45cd8923ed59a5357228129ace02b37bd8f9cbd86e8da26d98ac53a762c0259cd04917346789cd8f55a700125de048f37812359e00a737812459c0d15a70569cde8f655ae4c57890e6af349abcde 0x916752c6a3b8244914019cdf04a73be1c236946964dd8facdea3e737a4f59ac4b165e94c567a93d5a78059cef004917e3d546c8fa55b54d567c8aa4d600125bc0966b36092146004a6b412469e08d1a7a4f59ae0495b341269ce049173d3d9c4793566b16fadbe 0x8714da52a563841d584d1a397808da77a0a92359b65e3034569e82544980129cf5bab2f5183527004e6bc12359a4acd92128364583245593c5a8b57a31f53a46785be7a2e1c935a86a55e25f96ad876491a3d98bca7aaf363d957ba7eb37a1a923405673bc0159de 0x9315a6d5e8d7b8b715a81256bc460d4901239ce004e7381239cd5baae343569ce8ee55e1283657048f37d6fcd8e53571e96f9c8e8f655f001acde4f2695d6e9dbc5ba6a356d9a788fb66ae2c346a5be72f01245de0d167352a697808d5af0356abc42449e22c5479) (l 0x535b1ed4d567b8b24e28019adf4ad69201269cf8764a2a2c948a53229ed3b564887091a52a49384f5a9f20931460e6b3bd2c497a4f1a5ea3d948a4eda9e26e97cd0966b380129bc8f65ab15c6a784188c511b9a5693966b12c9a5787649a94d5c8b87709a61d5279 0x4648d1c239aef095ab396fce8d9be62f95ead7b460d8940136ad004da754d5a7c52e69592c697b4f1662a06523482a48e11a59380d5ab7d5e9dac04e73bc13469e4b1a92c0239ae4f1a11d3b68578f255e13c6a5b4f1a62d4c5a781a2f7bc68bcde5315a2a2c936a 0x8f715ac129abc8b255ae6d978a45d588e065134008f378678bcda7b6af0156cde009737801359c8f15a6e3a96780d167794d69bc8b656b22d934608da77e2d958a4648d2107251483244962ba3684208c511a2936468a51d1a293508d67bd08251346094d02469ef 0x4ada4e15e9c7b4ada91d6e9d8a5ba71f4019ace67f3ab66ec8bd5bf362e3dc6ab5b66de23ed59c004f37c3569bc04eb37a3ed56c4f26d5d6f9ccd4f269161932464ee69143469de0d66bbd6c9a784a4d5e059abef8b552722c548a529a5e01569cd095a735091245 0x93d673a0c956a9396b363c948b8f951a52a593663eb73907341257a35f0059aef4ad69180123bc8b251ac0136ac8b255e0349acd0049158239ace0049270125def9395ab64e58ac8b2562d4d698b53571ed1a39274a964dd3d5c7a5beaf7a5fc9ab53571e01269bc 0x4f169ee1c536a8724d194d6a8b5355a321a9456048d67e3d958b4f5a1316f9d8b055ab78159cdf4f1e12e1a94784a918e25ed6ab53569ec2369cf15ab3bc1269ef4ada9212d8a4b4b2292c23469f8b6562c1269df008da722c547b8b551e52c598a8748d655dab78 0x4e9a5e25d9abc468a51a2d96bc87491a52d3a8b4b566293d564b8b25a2e0c91264ace95d1b26474ae69a025acde46898dc2469ce09673be3e9abd41cd84a3e56ad63f36f93c7a4b5be7af25fd9ae97f66b23d58ac4b0d9ee1d956c4f5a6280156ad0dab7bd5d8c7b 0x5bb35e0358acd8f6515801adef4f5b1143acdef5be72b8129ade00492756d9a8c5b26a2d6c9a7b008d7340159cd87549265fd9ab8f5527138564797b5a700569cd8b55a719fcdab4a958dc01345e0d9e2b023459e86a4d166d978b091e2761c537987149e4056cde) (l 0x97f26f96e9b8d93d73795d9cab4ed69e12b56389771aae0c12354f5722812349c97f26b64d579c0962b364d59ab8f711a18f9cbe049ab341368ad048daf23b94565ba72f4126abc0d5e270359ace048f3bc356cef5b6ade16ead788fb5a2e2d35690d5e2b21c3245 0xe6b3e4f58ac53165e24f569c81444924f569d9355ef14c596b53565f18faecd575aa313d6a7b93d67354e5d9c00967392b9a460966bbd3d9c4b4b6715d2d3b564b56d193c9a6800e6b382368cd536722c159aef86e89581235de0d1b37a3e569d4f5a5ed284637 0x4d5ab036acde5be7af53d5a7b4244d1e0ba23902af7bc1356cd4244d1507132497e6f792c5a4b876496819acef8fa62f41239df5feb3793c9a5b87149a8268bcd67f7ab21c546a04966b92b9a3404967be5d96bc4b6ad222c947a8b655ec246cde0d6737c01269f 0xd6b3796fcdab82844e52a457882a44e11a39565beb2fa3e946d0e6b37d1a362882544d859acdf0d6b7bd4d5a8c0e6afbd1a39264b1a9ed4d5a8b8f95a7036abde82445593c498a4ace11e1d536c46958e0139cdf4f165a93d8a4b57629ed5d8c7a57ab1f40159df 0x8d5ab62dc46a8f711a82578ac8b15e2a6ca78b008d67467abcd08d16726dc789166af366d9abc45d58d22c537919e273829abcd8b65a322d938a8b64daa2ed68b08da2f62d356c8fe737a0c91234b4e62a2e956d46098d20a91284ad691c246ace08dab78023cef 0x8f291581acdef5fe737823569d82e84e41247898aa51592b9a4704a6bbc1abcde8fb55a80156cd04916b6afdbce53569e1afdebc97b6af26ed8bc08d1b362d5349004977e2953489759a7012345d871491927563453e722d2934784a158dc345def9771a700359cd 0x8d77be3c5489055b37c256cdf8b71aad5e6b7d0d1a2f26e978c86488da2a96784b6715a3dc58a5bef6392b564883048e56fad8b4244c953d9b568fb1ab66d97ab04d5a719fcdae9b71e2a0c31599b71ead6e9b780d5b37d6e9d784b5a12c1345694f671163ca468 0x579b5ee0ca1298a551e26ed78c0066bbc159ace97faaf01abcdf9315e2d7d9cab5ff3af42345ce5bebaf51a462786548e0015cdf4f525ed2d467b049b378156cef97b1ab467bdef055a6f13d9c464a964e13d597a4f56d1859bdef87656281235bc8f55e717e9dab) (l 0x9ba5ef20c9356539766a4d578a93d6b393c4a7b00e6bbc349adf8f6522d0834129355eb12c467a0166b7e0761244b526295eadbca3e6f380239ef63e7af22e356d8f966b4059ace82e84a4029aef0aaf3795d9c7b0d337be3fcbde4b66d1a3d59ac00a6b360a9127 0x4f5722c12369f0966b3d2b9a4506af7bc34789d85d88d13c598b424491d6fac8b055ab352dab3887549a90a192404967341256de87249ae1d926b5fab234125abc8b652292b9a488b255ed072534830d5a4012cdf4b0da2a5e969d004b7be2dc569015b3bc0239ce 0x8d1753d6c8a4ee699d7f8ade008dab55c6a8b5fa36f21d938a8724d5a4e58bd04d1ab25f96ac04dab38019acf04dab3c1369de8754da60913568754da93d9b6704dab7d5c9a7b066b37c1346ad04d5b7a193346575adf16f9ade4f5aa2d4d5b8c539b63039abcf 0x468d49d2d5a4b87249692d6a4b4b4e5ed6facbd4ed691e3e968d8fa51755e9d7b5feb7391a4628468d4a26f9acd4b519f11a392887648d52c597b539aa303469df8fb51b00359cf4f6ad2019abcf0d5eb363d96bc4f565ed3d697a4b529f11a592482449213d598b 0x8fe5b7a2ed9ab8748da64d68bc8bb51b11a29489b6a2f22e968d4608d162e95ad0095a7d3d467b46899223d59ab8b4d5a91826454b5b15c029cdf46898d22c99ab8ba55b02369ef8a94d18268bde0a6b3be3fe9cd8fa55a40123568fd5a712c398a8b14da92d568b 0x8fb51aa2c534608d177e4c59ab4a9a520678acd00d77bd075612048d166192345095aaf03478ac0d5a77a3e56cd0d9e2f12a39450d5af3423459d8b0de2424789c095af365dc78b9771e255fcd9a8b94e74239adf8748daa2d56ac08e737e2d935a8b655e96ebc78 0x4b5a5ee3dc47b8f71a2e3dc59a87726ac19abce8fb16696fab8d0d5eaf26ec7ad8f715e94d597a8b0d5a56e9a8b87289a18e9abd424495a1da3686366af034569f04d5a743456ce4f26d1d3c9b4504da3343456cd0d26af23dc4690055af16e9a8c048d6b5091378 0x8d737a6fc7de9771a6d3d5c7897f1b793d568a87715a61dc57a83055a54d5c9a008d73d3d9b6a41c54d17e9c8b9bb1e2c25789c08d1ab02569bc52d65e00159bc04da2f18f9dbe8f2516c3456de0d1a2b15f9cab0d1673a3c945a53671593e9ccd4f66d152d6847) (l 0x8fa56361a9258575a1f23fe9ad00496b92a495683144a6093126004a6ac3469cd8f951b01259ce00d673a5ec69c9799a724e579c008d7bd091235095eaf24f56ce4b525ed2a46379355e2e5ed9ad08d73be5ec69d8b15e2c035cef864c8d62dc39a535b22a1c5469 0x536ade00123794b126ac345abc5fa72b63c54ab824c49d2c498a0d27378039cdf8244490059acf0d26b3c0678ac93d66b52746340d1a2f4039adf41d14480357890049a752b6a37535a5f0036789531a6ae0631248fd51a60951278b651623d947c5ba75f23d9478 0x42454de2c937a4b5a8ed2d7a3c9395eb52b4a384ade8e01256ad8714aad0a19254b1ad201259df42894d22c94ab87649e90812344b1e8ed1a56474b4f22a0c51238fd73793d5c484b5711d08561383095a52d5b478b95a742469de8b70da65fc69d830c4950a3412 0x5fa2b355e8a7d9fe73791b9a384f1a91d4e5d8a575a9e13d684704d1b7a1ca36804e6b3d3c9a478b551a43459df04eaf355d6a8b4f5a9e20a123957ab62c01578942849163b96784f1652d3b68454fab1ec1234794f12a2d1a59230566b3c12469f0051b36095146 0x874d5a91836245bab5ec359adf5bebaf00359de8f951b40259ad824c4d401349d4f5262d2d7a4c4b1e52d2c497b8f962b16fbc8d4284c9056abcf8724dad07162346d58dd1a56348724d623d947b056b37a3d958c4f56a2e1d936c8725628138acd056b7bd6e9acd 0x8a4cd591a25478fb26b40123ac5febb357e8abd5be7b358fcebd4b559ed5dac78576b22e2c35ab5be7a363e96bd4f125ea3ec9cd97a5f343469ef97fa6b21c92454ada5218fdebc4b1a52e5fd69d8f259ee0931564b5a1318f9dce049a2b62d9478004da7d183647 0x41c904e2e546d8ff277a2ec56d004a6bd2b3a458fe5aba2c939a4a8d95e3f96ce8ba5af51b26374f159ed2b3a4719eb37a0921384b0e9592c3a7b4b0ea2e3f9acd824855a0923568b24eac246abc8b152ae09524608dab3a2e546900496b02abdef8fd67363f9ace 0x4648d5a2d957c8b64e2e2d956b08e6f363f96ad4b4e96d5e6d8c8fe5a2a2c94780d1e2722963788bb566a2ed59c8a591e22ed39a4f159223f569d0d6af3409acdf8bb55b23fd9ce814448e1c23598b65a2c0129de41c8c511a25488b24d6918253708d5b7a2e946d) (l 0x8de2721c27899725e2a2c53895beade056abcd0048d142569de055a778036cde8f166ae1c378915a6f34239abc46965e22c57898f15e6d6f9b788aa4d1409abcd8ba56353d584c0096b794d5abc00a6b780259de08d5b3429acdf97f6778259cdf0a6afbd182347 0x48f7bcabcdef82e88d95e6c7dabfaf343abcde02af3796d9a7c5b26aae6e98ad0495a797f9cbc5b269e58f9cbc5b26a263ed9ac9355e24159abc048de256f9cad0095e265ed6ad97b5a740235df539722d2856348e591e22c93788a54de1092578048d1723c5789 0x8d5a701259ac461589e3dc5785baf5e23c956987708e56dac788f256ad2d564b8fb15b63dc67b4b5a52e3ec56b5befa3401569c870c9655d9c695beae396fae8b0d5b7be2c348a0495a741257898f715a43569df5ba71e0234789066af3609145657e737a9fdcde 0x93d5b353c4689048e2b16eab78049737e2c538a8b715ea2dc67804a737e1dc3688724e6a1c339a4f6695d5e8b7d4f5ad1c0139bc4eda9156d9c8a57a722c126ace8ea51a01368ac8f2515a6e98ac0d15af15d687b0d15ab039abce9ba6af13d6b458f7115812569c 0x97b2af54e5c9a8f15e2d3d7a4b4b5e52e3e579d97fa6ae3e549d8b14d254e5c9d8fb11b64e579d049b3bd7e9cbd864c8d95ecdab8f711ac1235ac08d173e6fc8de19e37be3c547a535b1e91a49274f5711d3d5b7819f37be1c59ab83049654d5c6a4f66d197f9cbe 0x57a71f52c9b575ba69f609234500a6b3a2ba35608eaf792d9a574f669595d9c6b4ed19e13dbc560d26b3a2dc9ab8b70da23c548b00d16754e5d8c5be71ee3e549c0d1ab393c9a468a559e25c69ab9ba5eb23d54798f95e702678bc8f951f26fe7bd9395a725fc9ae 0x8fa51b001478900496696d9c898f251a00359ac00491e8056cdf83144920521244b129ec01249a0049278349aef0d1a2b94b9a680051a243abdef4b5262c346def579b6ad2b5a37015ab794e69bc82a44914d698c016737d1834274b115ed5fadce4b561313d784c 0x962b392d7a4b87249e90712348b715ac2469bc08da6f22c547a4b5b11e3c57ab4b4f1ea2c569b83144992d5c7a4b5722a0c21594f571a41345cf8708d18678bde8b951f22dc34683084960c21358708d162dc46911673780356ac53671e12c468a04973bc349cef))
(n (l 0x87648e93d6a574f1a6ad3c4aab4f5a62c159adf87589e4016def9395ab02578ad09277bc49abcd0091a7609134642454901469de4b5ace25e96bc4b628ed4d567a4b228ee2d946a4ae68dd4d8c7b8b24d212d6b4842848d209134808e2b34238ace095eb362c948b 0x8724d153c568b00566b8136bde8f962f65e98bd4f5b1e20ca23687291a10735240d9e2b402359f42865e01368bd8ea51654b7856531a9e25d96ab86e88da1752344f5a5313b7a48048db361c923a4248d593d9b570d1e27c123abc8ee91e02359df048e6bd3fad7b 0x4d6af12a35474f126ac36abcf8724de8137acd42865594d596b4b229ed1a562804db37a5fe6ab872562c156ace04d2b793c498b0055b38156acf4b0d9e93c568a04d62b0158acd04dabbd6f9abe4f1ad1d1b9a2486e91a0034789048d2755d8b7c4f2291e195378 0x4ee2916091136004d6b65f96be4b5a9f11a592600917bd2d567c0d15ab93d5a488f55ab13d5a464f1691a3d946b9365ab12c357b874c8d40135de468e5223e57ad4b1e92e3d57ac5ff36fa3e54ad19eafbe1d569c8714d2402345f0d1a73d3c5978428d4921c93ab 0x4d1a46789de468d9213d6c5883244da5f9abc4ad19e056bdef0d66b3d6fde8c5bef2396f9d8e5baf6311b362726af37d1b56278f55e2a3ed56941c5492193578049b7be1932474b515f15fdebc579a9ed6f9dae4f66da17f9dce4f1a95e2d968a8b652f11b3825 0x8db37a3e57ac026af3835abde026b3bc0123ae42894522c34ab8b0deac367abc0e6f7bc036abc8bb11aa3ec58b08e6b3e3f59ce8ff26ad7f9ecd8fa55e95e8abd575b2ad5fbcde461189c0149cf46924992d457b57eb37a3e945c0d16b7a3ec9ab0daaf3801369e 0x8b24d602368bc4a8d9155e6c8d8fe5ab23e96ac428a4d425abde095af7a2e5369091ab78249ade4b16a2e3f569e8fd6b340259ef8bb1ab51a3547428d4511a23474288c525ec9bd8ae4d162c53ab0926af026abde41c984d0a2956091a73e2e946c00a6b3e2e546c 0x83248da2d546a461591d3d694b82489593d5a4b86495e20c925646898e209213682485222c36ab8a8d5e12a39684b0e5592c59468708daa2ec9cd464951e2e56ad4b571e12d5c488b711ae3ec68b4b0e9e23fc9ad4ada95e0ba13608da3392c3a58579aaf4236abc) (l 0xd166bc23adef8b54da93c468b8b566ae2d946b46491e21934784b5a95e2d93588b651ec25abcd4b4e95e1d245987495a42346df8b5522a1d2345095b7bc26abcd00d737d2d3a7b8ff66ba3fd9ac095ab7e3fd59c8fb5aad2c594a8b25a2a2ca3688fe5b352d397a 0x8b0de290a29788b1522436789c428e5e00135bc0da73793f5b9a01a737a19367801173781469ce051b37816789d5be69e013459c9315e6d6fcd784f5e9302359de8b966b42346de4a9a4d23f54bc8b566b22c945608eaf366f9bce8b551ad3d9b47004aaf20a1129 0x95e2756fab8a5ba69e26ed78a9719e2aafcbcd5ba6af41368ce0d1637a0ca13987288d90c1a39824c91a3ca45987288e66f9bcd0d6af3d3c6b45575a2f23ba459579a9f16f9cce57e76f00356cd5be72315f9dab8fb51ac1246cd8f592721d5236008d179093578 0x8d5a4023459006af34019abc0055a7c01569e0055a74014569004d5a401345f004d1740134590049e240125694f669153d9a58579aef55d9c8b049a2b21c32498ee51612a36588b70d5a3ec59d870c8e63d95ab9325e2c1249ce0d1eaf00239bc468d91e3c5569 0x4d9e2413578904d5a7c13569e04d1e241345ef04d167c13459e04d16741345890495a7c123689048d17c12345e0166af0056abc015a7bc0569df015a7780569cf015a7380569bc00e6af003569f00d5a7803569d00d5a7003456900a6af002569e0095a7402569c 0xd1aaf03468ad0d167bc3459cf0d166b43456bd0d15ab429abcf0a6af3826789c0966af02569ef095a77c2569cf095a7382368ad08da2b023678908d5e2423569f08d5a782345ef08d17782345cd08d167c234589055aaf01569ef055a77c1569cf055a738136abc 0x4e159152a69474a9a4e12a693746495e119237846158dd185634461588d09237842455e1085623421584907562341d585105123426af3bc68acde19eaf78678ade19e2b386789cf16af37859abcf166af3856abce15a77bc569cef15a737c36abcd0d5a7bc3569cf 0x87095a61a967886a4da21a9268864d15a19327886491e21924568648de2192356864895a0a9678824d15a093256824915a091345824495a05213481448d18f9ade63a6b357f9ade5fa6b356eac785b6f1e16d9abc5b669ed5c687b53166ad3b8a474e9a5213a6947) (l 0x9725aae4d5abc9315eae4c56ab8fa5a2a3d9abc8f65a2a3d945c8f6516a3d94588f25aae3c968a8f259e23c94ab8f251623c56ab8ee915a3964568e559e23954788e5115a2c96ab8b256ae2c93458b166ae2c56ab8b0e6ae2a93688a4d9e2293458874d5a61c92ab 0x87148e60c134500d173d4d597887715ae0c126941c988e1dc59a055e2701569bd048e2700345cd8a98d1e2dc58a8b255a69feabca7f6af26f9abc9be62ba6f98ad9be62b26ed7ab9bb5e2e6e97ad9ba5e366d97ac97f9a765fe69c97f5a725fc69c97a6af25c99ab 0xabb2f362c648a63eaf341578ac048deb21c524953a722c13469c0d1a6f12d4678a7b2b352d793b5fa72352d793a04deaf0157abc9bb1ef40235bc97726b13d5b9a9719e260c51394f531ea0c51494f5322a1c52344f56d1e3b54698f5522a1dc24687708d61c5569 0x8e7357f9d8b4b6711a0c213983288e52d4c68830c4924c96ab4ace9e22c538b87549713c56780491b390756244fd75aa5ed9cd162b3796f9c7c048d6b92b7a4800567382678aca7f2af03479de97b1b365ec69b048de723ec46a00973bc147abc4b5a8e26ec78d 0x48d6a0ba3560d1a3380359ad00eaf364d968a00526b60933564b51a294d698a4f121ed1523248fd52756f9dab8f552680678ad531a5e25d6abc5be7ab55e6a7d02af3bd5f6c7d5be71f53f9c454f6691e0c31294b66d5a2c34598f251652b59780d166f18e9cbc 0x535e62d3a79480048de80126ac42914494d9c8a00492b26f97ac005273a4e57ac93a62b24c968a93a5eb0349cdf00491fe0c939a4b5322a4f57bc00491aa0861248325a2e0c967a015b7be4f56de4b531e92c498b4ad64dd2b563793a5ab54c9a8b4b12a2c34acde 0x99e2b4258acf8b251ec129acf04a6b7d2c574b8308d654d697a4b5b1e94d5c794b571a65fc7de04d1b3e4c678997b5b353d794b8b95e74569bce5fe76f62e549c8b952742346ce4b1a6292c697a576f1a54d5c694b11aae09534600d6af11a352400491680357ac 0x85488d01235794b1e4e849acde46924e14d568a876495a5ca9ab4b118ec235abc8aa4d5e4d9abc82a4d161d54694b1e4ec146abc0526af014abde052b3791a7947052af352c6b384b1e8e12d7a3b53159e21c99ab0492af12b8a3797b27352c5a4819e33796f9d78) (l 0x8fa51653c6b578f1915836789f8f295ec13469f424548d2834679765e29091356055e2b41236bd57669f13d6b5782488da09323686a48e51a69474f5ed323c69ab04916263e97bc0d1e27a2a34784b19d2c126789048eb3412345a4f1eaad3b4a7804967780259cf 0x5b6b2281345de4f5a5f21d938b53161ec15acef04db37d2b8a47420491d3d6c47876562c056acd055b7bc1368ae00915a41356ae0d15abc1238ad46e69617fadbc63e76f23d645887648da0914788764e721c92384f6312c368acf5b6b1ed0915479ba5e2813abde 0x4ad591d2b36585bab1f40359ef9be6af4134abc8e995e0157ace87295ee3a64564a958d10a142387152ad1a4623428651e3c99ab9bea3781346af87255ea3ba578056af353b5948055eb361d957b8724e2d2c368b0562b3812349e47966761c53468e951613d6c7a 0x57b36691a56784a8d5e13c6a4697f66fa6fd8ad93d62b4348acd870e6ad1c5678430d44d19357893655b10c591304927363d547c19eaf381249cf0491b3d1a69379396af54d5cab535a6ae4e5abc97b1aae5ed6ac469a4d21c538a008db3c139bde8f719e21c53ab 0x4b0e52d29354763a6af21ba268464d558015ade87689a21daabc87649a23c658a8766af024789f9be5f3a3d945b4b115e92c458b57ab6311a4956026afbd5f8ace5be76283459bd0d16fbc015acd57f36fa1a927857f7a726f98bc16af3be3e546b04d6b7a3d546b 0x4f169e12c568b4a8d1e11a34279395f36095138008d6b8346bde0055b781245bc421589e1952784b0e5ec035aef82e85596d9cac5b671e859abdf0d5af3c68cdef83244d53d5c46824c4d12d564c0d1eb352c56484b1612d2c784b45cd88d1a564846965221d356c 0x8f95ab22e356c8ffa6b23e59ac0d5ab3e3f59ac5be79e13d9a4b5762af01268ae57ebb363e945a5be6b380236ac57af234456abc4ad15e1184527864c9615fdeab4b559e03459ac57f3af55eacbd0d5af392b35480d1eb390a1524870d6ac01349e004d73a1c326a 0x8fb26f52b397a8fd5b38067abc8b8deb0357ace4ace9223f9abd8fa6af22e35694b0e6ae3f95698fe6f7a3f9abc4b4e95809abcf8fd66ba2e34698e519e23ec5698bb11ae1c239a0da2f7a1c34690d1a7380259ac004d2b001345c4b1666a3ecabd8ff26ba3ec56a) (l 0x9ba9ef4256aef08deaf0267abc091eaf22ec56b095b3bc26abce092af38234abc87096ad0a1534428a4d11a25340d6af38256bce428904c2369ce08deb38257ace42864d4346cef4b165e0358ace8ba56b25e97bd8bb1668236cef4f119ea29535697a62b4246acf 0x4a4d5592d5c6a00d5b7a2ec5698648d1e2dc59a08d5ab91923464b0e9193d6b488b24dad5e6a8d8b24e2e3e968c57a32f57e9abd08da2b83459ae8ba55f22e936a8ba55e92c3a5b4f6291d3d68575fa32f52c36ab579b1e10a39564b169ee3e5abd0966f7a6ea8bd 0x8fa5b362ecacd4b4f1613d9c585315dec26acdea7b6b352d597a8acd9e23cb5698b155a42356bd4b4f15a0c99ab4b571196e9ccd81d448e0c957a8bb0f362dc68b8b719ee2dc5788bb16762ec46d468d5222a634887095aa2e59cd41cd4522c93568fb1aae3e59ab 0x41c944a2d378a0d9eb7e3f96ab8ffaaf22e39ad8fb6af16f9dbc8ff6af22d356b0048eb52d597b4a9e5203578ad4b4e9e23fd6ce8ff5aae3e956a4b56a2dafdebe8f662b12c36898fd5b343569bd0048de036abef8724da02acdef4b0e95e2c339a4ee295d2d3c57 0x8db7bd19255642094526ec7ac8bb55a62ed39c091eb34237acd092af342569bd4689ce22c57ab8b551f13c478b15a6fbc2479bc5fa76b22d53794f1e52e2d579c0d5e2f03478bc4b4e62c01236a00496b42468ad004a77c2469df8b551b22d946c091ab363f59ad 0x4f1651825acef468a5140256cd468a5580134895bb35ed18354709ab7be2e958c4f1612c0239df0d162f62a94688b64ded3b56784f1ad222d936b4ed591d6ecdbc63eb6f15e6d8b4b4da2a2ed56a005167435789d8b55e280126cd8b14e6a5fd6be8bb51aa6ed7bc 0x4a964d22d547a858c8d63e54bd004d2f15fde9a97a5ef15eac7b63eb6fa6f97be00a6b7d6e9abc5b26a29aecdbc82485162d9578579adf15e8b7c091abbc259adf97f6af95d689a8f691a12d9b5746894dd2d5a784f161ed1a293846899e22d56ab46895e02345ad 0x12b68574f669322d9abc4f559322e57ad97e5a763e59bc0da2f3a3984568ee51e29daabc8ae51e14d7abc97f9ab66da78c53626f14d56bc091a3353d467c8b952b53d4a7c) z z z)
z
z
z
z
z
z)
open T8 in
private def bw:T8:=(n (l 0x346859ab19ac24566abd347b2459135959cf478a9bcf78bdabde56ac56ab9def13699ace12593469bcef1245239a59ad015969cd0135256a235901348acd23679abd68bd347839ac9cdfcdef235659ac01398bcd9acfbcde78ac123956cd12359cef7bcd12349ade2347acde9cde6acd59cd478b236978bc356a68bc01239acd 0x58ad78ab234b2457469d235a259d346c378b014569bd56bcbdef56ad68ac4568369d47bd478e2357359c69ac59bc278b235c12698bde35690124478d247b139a9abcabef1267569d69bc124739ad236a47ab1257469c78ad578a012589cf9adf569c39cd59ce68cd69cfacef456a346a23465acd56de239c369c234802352478 0x49cd249a036969ce56bd1236345978cd2467345669ad459a3467369a8bdf1248348b347c1346359a8bce9bdf59de02343567235d29cd369f6abe237b39ab4bcd37ab7acd6bde6ade689c568b45698abe356c5abc8abf239d156a29ad48ac49ad56ce269c89cd78be8ade47bc568d2567245a135619cd24699bde234959ae68de 0x2358134858bd368b1358357b0149259a47ac347a8adf159c56cf23782468269a678d56be6aceabce567d268a129c359d2345456c69beadef5ade245c4789569e1467125d125c39de89de458b19ad024549ac1237124679cd5cef68ad1345457889acabcd019a567b68ce9bcd156969ab68be256959ef369e247a29ac256c056c 0x36ad69df1258146836ac258a2678378a8bcf15682568568a67bd48bd679f456d1abc369b467b3579678c127a034745890359469e034534ab24585bcd0249abdf59df7abd349a8cde156c9bce8abd6abc469a368a345814576cde69ae79cf12565def3457489a6abf389a136729de25de6bcd8cef27ab3678568c247c46ab1347 0x39cf679e468a58bc09ac8bef269d016967bc89ae467c67cd489b1249147a478c0348259c79de2cde246a279b03561469234a58ab39bc029c039cbcdf56ef5cde7ade8abc89bc7abc68ab67ad678b569a3abc3789356827890569019c679c689d578b48ab67abacdf8aef457b58cd47cd045968aeabcf58de345d35cd123c0346 0x136a159d68af89bd15cd0236458c456b01464abc124a1279059c235e479c278d457f679b0678039a279a234c58ce69af38ad789d238989ad689f689e67ac679d569f567c479a46894679457c38ab345e345c045757ac139c3cde245d9abf69bf569b59bf345b129a23de39df236c1357126869de257a359e0259237a02692489 0x3679348914560129589d239b3abd178b357814582479129d5cdf7abe79be15672579278a123d9aef289a29bc35ac25cd36ae145a125a2589248a49ab29ce259e126a467a39ae2379379a23ce46ac36ce39ce5bce5abd578c389b14596bce139d5aef7bde79ab459d56df135c79ce0136016a345a39bd) z z z z z z z)
private def aC (i:Nat):Nat:=(bt.get 6 (i>>>5)>>>((i&&&31)*26))&&&0x3FFFFFF
private def aF (i:Nat):Nat:=(bw.get 3 (i>>>6)>>>((i&&&63)*16))&&&0xFFFF
private def ah:Clause:=(1,1)
private theorem an (v:Nat->Bool):H v ah:=by
 cases h:v 0
 ·exact ⟨0,Or.inr ⟨by decide,h⟩⟩
 ·exact ⟨0,Or.inl ⟨by decide,h⟩⟩
private def am (w:Nat):Clause:=
 let tag:=w>>>24
 let a:=(w>>>20)&&&15;let b:=(w>>>16)&&&15;let c:=(w>>>12)&&&15
 let d:=(w>>>8)&&&15;let e:=(w>>>4)&&&15;let f:=w&&&15
 if tag==0 then
  if a<b/\b<c/\c<d/\d<e/\e<f then
   (pt (p a b c) |||pt (p b c d) |||pt (p c d e) |||pt (p d e f),0)
  else ah
 else if tag==1 then
  if a<c/\c<d/\d<b/\a<e/\e<f/\f<b then
   (pt (p a e f) |||pt (p e f b),pt (p a c d) |||pt (p c d b))
  else ah
 else if tag==2 then
  if a<c/\c<b/\a<d/\d<e/\e<f/\f<b then
   (pt (p a d e) |||pt (p d e f) |||pt (p e f b),pt (p a c b))
  else ah
 else ah
private theorem b7 {g:Table} (b0:a9 g) (ab:a6 g) (ax:a7 g)
  (w:Nat):H (val g) (am w):=by
 unfold am;dsimp only
 let pa:P:=⟨(w>>>20)&&&15,L _⟩
 let pb:P:=⟨(w>>>16)&&&15,L _⟩
 let pc:P:=⟨(w>>>12)&&&15,L _⟩
 let pd:P:=⟨(w>>>8)&&&15,L _⟩
 let pe:P:=⟨(w>>>4)&&&15,L _⟩
 let pf:P:=⟨w&&&15,L _⟩
 split
 ·split
  ·rename_i hord;by_contra h
   have f1:val g (p pa.val pb.val pc.val)=false:=by
    cases hv:val g (p pa.val pb.val pc.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pb,pc],hv⟩⟩).elim
   have f2:val g (p pb.val pc.val pd.val)=false:=by
    cases hv:val g (p pb.val pc.val pd.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pb,pc,pd],hv⟩⟩).elim
   have f3:val g (p pc.val pd.val pe.val)=false:=by
    cases hv:val g (p pc.val pd.val pe.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pc,pd,pe],hv⟩⟩).elim
   have f4:val g (p pd.val pe.val pf.val)=false:=by
    cases hv:val g (p pd.val pe.val pf.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pd,pe,pf],hv⟩⟩).elim
   rw [C g pa pb pc hord.1 hord.2.1] at f1
   rw [C g pb pc pd hord.2.1 hord.2.2.1] at f2
   rw [C g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
   rw [C g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
   exact b0 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1,f2,f3,f4⟩
  ·exact an _
 ·split
  ·split
   ·rename_i hord;by_contra h
    have f1:val g (p pa.val pe.val pf.val)=false:=by
     cases hv:val g (p pa.val pe.val pf.val); · rfl
     ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pe,pf],hv⟩⟩).elim
    have f2:val g (p pe.val pf.val pb.val)=false:=by
     cases hv:val g (p pe.val pf.val pb.val); · rfl
     ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pe,pf,pb],hv⟩⟩).elim
    have t1:val g (p pa.val pc.val pd.val)=true:=by
     cases hv:val g (p pa.val pc.val pd.val)
     ·exact (h ⟨_,Or.inr ⟨by simp [Nat.testBit_or,pa,pc,pd],hv⟩⟩).elim
     ·rfl
    have t2:val g (p pc.val pd.val pb.val)=true:=by
     cases hv:val g (p pc.val pd.val pb.val)
     ·exact (h ⟨_,Or.inr ⟨by simp [Nat.testBit_or,pc,pd,pb],hv⟩⟩).elim
     ·rfl
    rw [C g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
    rw [C g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
    rw [C g pa pc pd hord.1 hord.2.1] at t1
    rw [C g pc pd pb hord.2.1 hord.2.2.1] at t2
    exact ab pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1,t2,f1,f2⟩
   ·exact an _
  ·split
   ·split
    ·rename_i hord;by_contra h
     have f1:val g (p pa.val pd.val pe.val)=false:=by
      cases hv:val g (p pa.val pd.val pe.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pd,pe],hv⟩⟩).elim
     have f2:val g (p pd.val pe.val pf.val)=false:=by
      cases hv:val g (p pd.val pe.val pf.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pd,pe,pf],hv⟩⟩).elim
     have f3:val g (p pe.val pf.val pb.val)=false:=by
      cases hv:val g (p pe.val pf.val pb.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pe,pf,pb],hv⟩⟩).elim
     have t1:val g (p pa.val pc.val pb.val)=true:=by
      cases hv:val g (p pa.val pc.val pb.val)
      ·exact (h ⟨_,Or.inr ⟨by simp [pa,pc,pb],hv⟩⟩).elim
      ·rfl
     rw [C g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
     rw [C g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
     rw [C g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
     rw [C g pa pc pb hord.1 hord.2.1] at t1
     exact ax pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1,f1,f2,f3⟩
    ·exact an _
   ·exact an _
private def a3:Nat->Nat->Clause->Clause
 | 0, _,acc=>acc
 | fuel+1,code,acc=>
  if code==0 then acc
  else
   let c:=code&&&2047;let v:=(c>>>1)-1;let s:=(c&&&1)==1
   let ab:=if s then (acc.1 |||pt v,acc.2) else (acc.1,acc.2 |||pt v)
   a3 fuel (code>>>11) ab
private def Q (code:Nat):Clause:=a3 32 code (0,0)
private theorem aH {v:Nat->Bool}: ∀f cd a,H v a->H v (a3 f cd a):=by
 intro f;induction f with
 | zero=>intro _ _ h;exact h
 | succ k ih=>
  intro cd a ha;unfold a3;dsimp only;split
  ·exact ha
  ·apply ih;split
   ·rcases ha with ⟨j,⟨hj,ab⟩ | ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inl ⟨by simp [Nat.testBit_or,hj],ab⟩⟩
    ·exact ⟨j,Or.inr ⟨hj,ab⟩⟩
   ·rcases ha with ⟨j,⟨hj,ab⟩ | ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inl ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inr ⟨by simp [Nat.testBit_or,hj],ab⟩⟩
private def ag:Nat->Nat->Clause->Option Clause
 | 0, _,s=>some s
 | fuel+1,code,s=>
  if code==0 then some s
  else
   let c:=code&&&2047;let v:=(c>>>1)-1;let ab:=(c&&&1)==1
   F (addLit s v (!ab)) fun s'=>ag fuel (code>>>11) s'
private theorem b4 {g:Table} (hm:I g): ∀fuel code acc s,J (val g) s-> ¬H (val g) (a3 fuel code acc)->R (val g) (ag fuel code s):=by
 intro fuel;induction fuel with
 | zero=>intro _ _ s hs _;exact hs
 | succ n ih=>
  intro code acc s hs ab
  unfold ag;dsimp only
  unfold a3 at ab;dsimp only at ab
  split
  ·exact hs
  ·rename_i hne
   rw [if_neg hne] at ab
   let c:=code&&&2047;let v:=(c>>>1)-1;let b0:=(c&&&1)==1
   have b1:val g v= !b0:=by
    cases hv:val g v<;>cases ax:b0
    ·exfalso;apply ab;apply aH
     rw [if_neg (by simp [c,b0] at ax;simp [ax])]
     exact ⟨v,Or.inr ⟨by simp [Nat.testBit_or,v,c],hv⟩⟩
    ·rfl
    ·rfl
    ·exfalso;apply ab;apply aH
     rw [if_pos (by simp [c,b0] at ax;simp [ax])]
     exact ⟨v,Or.inl ⟨by simp [Nat.testBit_or,v,c],hv⟩⟩
   exact G (K hm hs b1) fun s' b2=>ih (code>>>11) _ s' b2 ab
private def aR:List Nat:=[0x4567,0x5689,0x678a,0x89ab]
private def ao (s:Clause):List Nat->Option Clause
 | []=>some s
 | q::qs=>F (af s q) fun s'=>ao s' qs
private def ar:Option Clause:=F (addLit (0,0) (p 6 7 8) false) fun s=>
 F (addLit s (p 7 8 9) false) fun s=>
 F (addLit s (p 5 6 7) true) fun s=>
 F (addLit s (p 8 9 10) true) fun s=>
 F (addLit s (p 3 4 5) false) fun s=>
 F (addLit s (p 10 11 12) false) fun s=>
 F (addLit s (p 5 6 8) true) fun s=>
 F (addLit s (p 7 9 10) true) fun s=>
 F (addLit s (p 4 5 7) true) fun s=>
 F (addLit s (p 8 10 11) true) fun s=>
 F (addLit s (p 5 6 9) false) fun s=>
 F (addLit s (p 6 9 10) true) fun s=>
 ao s aR
private def initState:Clause:=ar.getD (0,0)
private theorem b9 {g:Table} (hp:O g) (hm:I g): ∀qs s,J (val g) s->R (val g) (ao s qs):=by
 intro qs;induction qs with
 | nil=>intro s hs;exact hs
 | cons q qs ih=>
  intro s hs;unfold ao
  exact G (aI hp hm hs q) fun s' ab=>ih s' ab
private theorem ba {g:Table} (hp:O g) (hm:I g) (ha:aj g):J (val g) initState:=by
 have ab:R (val g) ar:=by
  unfold ar
  refine G (K hm ⟨by simp,by simp⟩ ((C g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 10 11 12 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2)) fun s hs=> ?_
  exact b9 hp hm aR s hs
 unfold initState
 cases h:ar with
 | none=>rw [h] at ab;exact ab.elim
 | some s'=>rw [h] at ab;exact ab
open T8 in private def ml0:T8:=(n
(n (l 0x85011d6bb8f 0x460855092091e35b22d463a92 0xcf16a1b149b89 0x1038f1b8f426af4eaacd 0x460888b051da2782478e081757fae3ca02d4 0x222227824e3d06ad5 0x11822f444884aae1542884d09210412 0xe3d5285a0b06c8689c541e75410814) (l 0xe3c2d2d518a31c0fa07 0x2224263fe78c2338f13a27c518a5442a942d05836433c689c5 0x88904dc7993 0x5aa83dc08cd 0x5aa09cc920f850b5dc0803 0x1c72d584c09cf199281e83e30802 0x5aa83c01809 0x71cb561304682678cc940f) (l 0x38e5ab09813c133c664a0720f 0x1c743e08cd651ba92 0x1c72d584c118f199213a28452a0e3640500481705e03dc0359 0x38e87c7fcc89928b6cb949375 0x295492276e431862ad7 0x38e88883a2ead6 0x38e888b5613046826648508a51a246c1e80902e03cc6c5d6a8cb96ba92 0x71d1116ac2608d04cf19920040512d840) (l 0x38e888b561304682678cc900202889cdc844 0x28118c90a584c838202d571cd642d227 0x8a6e11a38b55631c07846 0x10980104544d0adc5aab 0x44c7fcc82ab5a60ee0f00f 0x84c00822a26 0x113c28854b64a20a714a03c0da92 0x84c00822ad9) (l 0x114f1ad46426e5adb8e 0x42600411423293 0x20f71f18460ac9 0x10980104508c1089c8a6 0x2928c0dc160993 0x41154904224e0782c9b5 0x21304508c10804a216e0164da2c0 0x2132d841d03a1e0a4) (l 0x2838c0e3d07370 0x84d0a96c0465251850745e 0x84c1151384652401c049398c283852a6701edc1b9192 0x813842272834a20a5 0x42600411423042 0x84c00822846 0x426004114c9b704cc0d160043 0x84c00822993) (l 0x84d179c4c61 0x426004115b893927c8dd5d027 0x109a140473245d1ac842 0x201229c218b2 0x668095aa2cd549b043e6401d826 0x411db838f71857512c60 0x109801045 0x2a822) (l 0x5f03f 0xf013 0x2b824 0x2f824 0x2b838 0x60041 0x10015 0x13015))
(n (l 0x13021 0x2c826 0x30826 0x30858 0x2c83a 0x3583a 0x35842 0x35860) (l 0x61043 0x66043 0x660c3 0x730a1 0x730d9 0x2283c 0x2383c 0x23844) (l 0x3185a 0x46884 0x628bc 0x638c4 0xeb9d4 0x12da58 0x17baf4 0x2d83c) (l 0x3685a 0x36844 0x36862 0x46844 0x4b844 0x62045 0x67045 0x670c5) (l 0x8b097 0x98097 0x98117 0xa08ce 0xa0916 0x740a3 0x740db 0xc5930) (l 0x10d1ad 0x47846 0x4c846 0x63047 0x68047 0x530a5 0xc017f 0xf71ed) (l 0x6e0d1 0x750d1 0x8c8d0 0xa18d0 0x750a5 0x750dd 0x928dc 0x998ea) (l 0xc6932 0xc1181 0xf81ef 0x13a273 0xc8175 0xc818f 0xa291a 0xa291a))
(n (l 0x1079e2 0x107a0c 0x148a66 0x149a66 0x149a90 0x197b2c 0x1f2be2 0xc8982) (l 0xc9982 0x141a74 0x108a0e 0x14aa92 0x111a20 0x153aa4 0x109a0e 0x14ba92) (l 0x199b2e 0x1f4be4 0xd9990 0x1109fe 0x1129fe 0x112a20 0x152a82 0x154aa4) (l 0x1a2b40 0xdc1b3 0x11020f 0x11320f 0x152293 0x155293 0x1552a5 0x1101b3) (l 0x11a221 0xc9938 0xda992 0x11b1b5 0x11b223 0x154297 0x11d239 0x11c225) (l 0x11c225 0x15e2a9 0x1602a9 0x1602bd 0x1ae359 0x20940f 0x1131b9 0x11d1b9) (l 0x11d227 0x16bac0 0x16cac0 0x16cad6 0xc0a809 0xc2181b 0x2840184d 0x31c02813) (l 0x152d813 0x1409af7 0x4c02bad 0x1140281f 0x11c05825 0x83c20817 0xa4c20817 0xcbc20817))
(n (l 0x1040bbe5 0x2acdc93d 0xb64799a9 0x31c0a807 0x11403821 0x10d07819 0xa4c21819 0x10c0cb2f) (l 0x29c0c861 0x2b4dc93f 0x23811 0x1150781d 0x1154981d 0x1159781d 0x1140ebe5 0x2c4dc941) (l 0x8ec1f9a1 0x83d6a83f 0xdc50783f 0xfe13a0f 0xfd49b89 0xa4c1fc3f 0x11641fb2f 0xfcd991b) (l 0x6e45f945 0xb64dc93b 0xb65c79a7 0x31c0a809 0x240a9d7 0x240aa5b 0x240aaf7 0x240abad) (l 0x11404821 0x244b835 0x2451853 0x11c07827 0x29407859 0x10d0781b 0xa4c0d843 0x10c0db2f) (l 0x10c0dbe5 0x29c0d861 0x2bcdc93f 0x23813 0x47813 0x31d48813 0x31c09b2d 0x31c09be3) (l 0x4e28af7 0x2942d813 0x1154981f 0x1159781f 0x115f281f 0x29c3181f 0x36833 0x8944b833) (l 0x45cd9833 0x2ccdc941 0x105b8a0f 0x10613a0f 0xa4c20b89 0xa4c20c3f 0x1062cb2f 0x104d991b))
(n (l 0x304a29b9 0xb64dc93d 0x6e49eb75 0x23815 0x47815 0x83463815 0x31d48815 0x31d96815) (l 0x31c0abe3 0xb340a9d7 0x55c0a5b 0x561ba5b 0x5628af7 0x2940a85b 0x11507821 0x11549821) (l 0x11597821 0x11410be5 0x29c10863 0x36835 0x8941a897 0xaa41a897 0x6e45a941 0x10d07ad5) (l 0x10d07b71 0x10e13a0f 0xa4c21b89 0xa4c21c3f 0x10e2cb2f 0x10c8d9b3 0x30ca29b9 0x10986b) (l 0xb64dc93f 0x6e5ba93f 0x6e49fc2b 0x107847 0x149847 0x197847 0x1f2847 0x11c8da21) (l 0x11c8daa5 0x11d1a975 0x11d5c975 0x11d679e3 0x11dc1a67 0xaac63945 0x109d068c7 0x31dc4a91) (l 0x31e2cb2d 0x11852db81 0xf512899 0xf554899 0xf4d9919 0x2f4dc943 0x1151d9a1 0x115b8a0f) (l 0x109d07845 0x11549b89 0x1161fa93 0x1162cb2f 0x1148d9b3 0x314dc945 0x64d1c86d 0xb648b9b3))
(n (l 0xb64dc941 0x6e4a0b75 0xb65c79ad 0x8ed6c9a1 0xe3d07ad5 0x83e22ad5 0x83e2fb71 0x118549b89) (l 0xb648d9b3 0xdd48d9b3 0xb64dc945 0x6e5ba945 0x6e615945 0xb65c79b1 0x16aa13 0x1b8a13) (l 0x213a13 0x4e512ad7 0x4e512b73 0x4e5c5aa9 0xb64c9a39 0x16c9b5 0x6d5c6ac1 0xe3d12ad7) (l 0xb65c79b9 0x6e62fb75 0xb6630b8f 0x80d011 0xc1f04d 0x15c1f00b 0xf803853 0xc1f077) (l 0x1c1f07d 0x84e8ae 0x2c84e804 0x2740b0c0 0x2745a006 0x2420053 0x16407840 0x16c20013) (l 0x242007d 0x3c41840 0x2842004d 0x10009885 0x28c20051 0x27c040b4 0x27c6101a 0x1082d815) (l 0x1080a885 0x28c21053 0x10852859 0x28462020 0x33091853 0x3309887d 0x164928cc 0x4cc66083) (l 0x4e4508cc 0x47844 0x1105285b 0x3389285b 0x33899885 0x28c67139 0x6c8b4916 0x5fc2d930))
(n (l 0x500b49b8 0x4e4528d0 0x318d7a0c 0x8dcc09fe 0x605412bb 0xc99b8 0x100a26 0x60d13237) (l 0x64513239 0xd9a26 0x142aaa 0x60d552bb 0x7c568aaa 0x6455eaaa 0x7fd69aaa 0xb651aaaa) (l 0x68142abe 0x83942ad4 0x83954ad4 0x6c942ac0 0xb5910285 0xb611a285 0x645acb46 0x7fdb7b46) (l 0xa0dc3b46 0x68190b5a 0x83990b70 0xa49c4321 0xc8510372 0xc85c52a4 0xe3190ab8 0xe3967321) (l 0x1099073d7 0xe3d68b46 0x1185c2bfc 0xb651caaa 0xaf5c6b46 0xe3d69b46 0xe1e30bfc 0x10ae3038a) (l 0x5403816 0x140c013 0x10c0c8aa 0x31c088aa 0x11c118aa 0x11c56023 0x10c58019 0x11c118b0) (l 0x4e49d067 0x10c0d8ae 0x31c57013 0x1145701f 0x28c57051 0x11c57025 0x29457057 0x2c82181b) (l 0x2c85084d 0x11c128b2 0xbc9e095 0x4f00990f 0x4f019897 0x4e49e069 0x83c209be 0x3dd021ab))
(n (l 0xa4c20a46 0x11c138b4 0x9c478b4 0x2945a059 0x358b4 0x28c61053 0x4f80a90f 0x4f81a897) (l 0x4e49f06b 0x10d079c4 0x6e4e213f 0x6cce9115 0x6e4e913f 0x8180a9d7 0x42d031b1 0x6cc8aa06) (l 0x238bc 0x2946205b 0x368c4 0x238ce 0x2946705b 0x11ca011b 0x23ca0135 0xf44c940) (l 0x5009c86d 0x11cd6175 0x6cc8b9d4 0x28d099d4 0x504dc9d4 0x11d041e3 0x23d041fd 0x43d0fa08) (l 0x5a519a08 0x415041af 0x11507a08 0x435041b1 0x8210086d 0x8944ba08 0x6cd04117 0x23d46281) (l 0x43d462a3 0x75d462cd 0xaa44ba8c 0xb65461ad 0x11549ac8 0xd144bb28 0x758d9919 0x295099d6) (l 0x494da9d6 0x758dc943 0x2952d297 0xb652d1af 0x8308d9b3 0x6e4a2a0c 0xb64d8a90 0xdd5961b1) (l 0xe0107b71 0xa4dc0389 0x109d07c1e 0x10da13a0f 0x114213a0f 0x11421fa93 0x8389ca25 0x838c9a39)))
open T8 in private def ml1:T8:=(n
(n (l 0xdaa0e 0xa489caa9 0xa495e993 0xa4969a01 0xa49609b5 0xa496ba23 0xa496ba25 0xb64d9a92) (l 0x14bace 0xb389caa9 0xb38c9abd 0xb39609b5 0xcb942b87 0xcb9c5aa7 0xcb912b73 0xcb9c5aa9) (l 0xcb8d9b75 0xda9c5aa7 0x64dc1359 0x6d5c135d 0xf9214a25 0xf9154c41 0xf922db45 0xf92159b3) (l 0x6e5c4375 0x10f8dcc2b 0x1160dcc2b 0x1101bac5f 0xb662d445 0x1b03246cdc843 0x14a31860993 0x84c64630b8641c294518094770a00aad4) (l 0x10982246141d17d97226 0x1098013708c283821992 0x28c2e19078ae 0x2130028c283c57843 0x84cdc10782f02a1f42d1393ac344dcad5 0x10980137041e109c7008 0x84c009b846141e109c71b9 0x4268c26e554138) (l 0x109a30b86084b30048c6372648eb015 0x84c00a3094070c83cd02cc0126e49c8a3 0x84c00a3094070c83dc78cd 0x2130026e1184a0386 0x212822be0f9b9 0x84c009b8461 0x506dc23020e 0x208ca0e3020d4766e45283a6d0b3142139) (l 0x120f14a0ec29842 0x2088dc23045f3722900a38d 0x28c083dc7c455b0b50dc93902a100c9aa9 0x13708c117cdc93902a05c6e99350aaa0040cc 0x426004dc22f9b9 0x810b708c08ee2f225326da420009 0x109801370 0x6e202507815) (l 0x204260e2f040606331c4ad400e16cbf2c0 0x10993288025ba8a3 0x84c00a30193 0x84c008c90a2 0x821840 0x1098221920868380da26 0x8404a268410adb5b474680f40383a 0x7fd002d968ee2c59941))
(n (l 0x4263fe80220c44 0x944cd1e2d815 0x109801460 0x109801226 0x84c0094983d3c6050c920e 0x213002 0x632cff84716ab4cc8141 0x20e888e39ac2d6) (l 0x3326b6450809 0x185a03e31c9f9b9 0xc5093904e6e45f00f 0xc509393722f810809 0x180922e09d60047 0x6344538a127264c5d826 0x5289f2726e40a008 0x1099074615a864960991) (l 0xc66c61506e3c1eaca01e0e904990 0x46ad5022815 0x35a82956081f0b464c0a8c7 0x301246c13847 0x808e0e403034 0x31a3185c128371f1701e80816a640a0a09 0x18d18c2e096a38f14a2844f9393264645985a04e99c0aac1 0x84ca4907461) (l 0x42641d180c900816ab056a208 0x19001625c03225 0x1c5aab37009c0180f 0xe2d55a260060ec1e945 0x11821580346a114049ef07a7b4dc38e 0x1b8280aa16c863 0x11d689ef0120d407387 0xa48048b50b6e1852c60) (l 0x8e7bdc700916a2cca02a522c165c3238 0x1c3239524f9001208518a28102d13de4582d8a56baaa56980e 0x5240094638e71450154c4071845813224 0x1233d07ad5 0x4b8e19e37407a0f 0x3fee396aaaa 0x1c71915aa00c078c64b4eb00d8190100d499ad6 0x1c70445aa00c07809) (l 0x232ab03a115c5c61 0x4637207422ad9 0x603d6b8d0 0x30744cc1ec61162a489a84704ce28d9938 0x301eb5c1eb8e41c114102d8 0x301eb5c04b8e08e4e0a1140 0x5820f56c9925a60e230aaa 0xe9c72d55246490022616250630898) (l 0x5b211c53993 0x301eb5c04b8e 0x5ae6456c2aa 0x1eb734011144cc5a 0x5823185f9b9324635c4c61 0x4119118c2fd972d52feb611cc60 0xd4614605b27ad521b9 0xc07ad7) (l 0xc07c6175809cdcb8a0b01b0da122 0x603ceb1a1 0x18ba27250829015 0x30b00fca20a458208462009 0x603e30bac17409cc9b88 0x180f8c205c9c859 0x35ad185d60ba08c074c9942524160998d007e885ba2d5 0x301f185d60ba04e64c68a0f))
(n (l 0x301f184eb20f14a4ccdc83b 0x180f7580746325a036064611913681b10738e 0x301f184631913246e5c7ad5 0x301f185d60ba 0x603e308bb5a8b2823939 0x7ad641c3190638e 0x23084603ae3d01045 0x35ad18458a0e04c0e899a02) (l 0x603e30bac 0x46141d0a15e225 0xc07c61 0x603d6a20e 0x301e83c68814 0x46041e06d7b1d671717c1a943 0x301e83d4919357ee2c91370 0xc07ad4) (l 0x301e0f48299350ae3505026 0x2d614a4cd060c6 0x180f 0x1db8f52683e308d1 0x6e3d49a0f8c275409043 0x16738a08411004132 0x6e3d49a0f8c274cea812 0x6e3d6b293) (l 0xdc7ad68c283ce9015 0x1b8f5ad18507ac801050052085 0x7184f1a0d59c8cd3a9d35982900a842 0x1911488389f8af 0x4608606cdcad9 0x15d086aac3001b5b0e2cf638e 0x462ba10d071323721800d939 0x1182181b24ab59acb8e) (l 0x322838579925ac81d4938e 0x2320e27eb04c90af7c8a4997225 0x8c8389f99215ea491238e 0x4641c4fd6099215e891c7a27 0x2301b44e10dc7ad7 0x80a95d0224f91384371eaa052192 0x1180d84341ce3c52461 0xdc82f19a8e1b9a93) (l 0x406c668ae 0x40200980e 0xa80f01889c0804341cb609f38e 0x1503604021a0e27ce3d6b0a4 0x2a06c219b427cb59c685b 0x8c06c21a0e71e6495cc61 0x40542987d02603c061b9 0x40542987d02603c1780c) (l 0x152ae03d070431564f89e0a409ae3d6b192 0x3e82f01a6e42119364280426b8e5b2b5cd7292 0x1538a1f41780d3726802112544815cc9b214021351c38e 0x9cc880f05e035acc61546455c48c7 0x19105e6e56baab6b31848a945 0xab82732203c1780d236e3d5ead5443181c58c7 0x81a82750603c210a214a46c57a38362dc5c6944 0x40541a9c50a61f4ab80f014034dca0e) (l 0x55c0b98a09a64dc7293421179c0ad8 0x5308c06c0c9b815e83852843 0x40200980a 0xaa2444edc4a2a5b 0x13a8301e294512d571e75900c61 0x542980f44ee3c52ad7 0x80a9c50fa03c068170226e4da1a03268e11238e 0x802008))
(n (l 0x3fe51460a92550801baaab 0x118c9145182a4954226 0x2325a41c64852ac128a30549139 0xc64b4644ffa0e32429499945182a489c38e 0x484618c9681aa0e324294999b8 0x120d5071b92fadcc20a93 0x18c648421b98c2af460a38 0x120d507192373184c5a93) (l 0x19141c64960b8f41adc9b88c1 0xdca38082dce30a93 0x401003015 0x8048060b657c52ad771cb563084716a5747ead8 0x84e024033e80c6b5dc7c61 0xc5370b5d1c8c6 0x2ceb6110116 0x90c68211138f06af9214461) (l 0x18d60b2e22d18146181 0x24afa3981ed65c72d70420d5559b8 0x15f57ae3cc8ad85af1808b32e 0x80485b07664cd00a5 0x910a64d1c1a05b2b041ac61 0x802006 0x1201d07192272b041a815 0x40124e56b814076260528bf1566e11c884) (l 0x16b9331568e442813 0x3b5242acfd80f3ff185c136f 0x401229c9c93571cb5d1cc0f6b20945aa92156f9230abb08e5748693c 0x2446190 0x80220e3244e5c7035 0x249cad714a6e11c815 0x45ae294689b84720f4a0846 0x8c2dd5002923feaac9e8ab) (l 0x802403b8e5aa0d0528d1371181bac2b400aa00a084 0x84e41a0a55a2e2c59847 0x109c8a53720f4118b2 0x4272294dc847 0x80220e3244e5c70a5 0x100441c6489cb8e 0x41ce3e309175ac64419abd 0x21380401201d07192272e3cdc46122e2956b046) (l 0x109c0200941c29c9cb8f3711848b8a457a08d13940 0x38f8c02adc5ad7322a0d6913d 0x802403a0e14e4e5c7c6016acb855b8b57a08086ad6 0x29c9ca3708e08110140 0x41ce3c8bad63220cc55abd 0x1121176e20cc55a21 0xe649c79b8550118a02920262a91303d 0x8025c7c605ae11ca09ef156644191ff) (l 0x1004b8f8c00d16b847688504f78ab 0x8025c78d1068b5c239413dee1c55191 0x100441c6489c9b8 0x42701201c9c9b946a28d5c03c 0x42726e452941 0x109c0200900e838c913971e6e56b0a5 0x2008838c9139 0x8e3d5da3718e050f005a) (l 0x100441c2956b22571e0d08bc61 0x492319eb59c7035524644221e302649407840 0x80220e27033d6b38e06a06cc891b 0x2403a0e2703456b38e32225809c2840aa252a8ab 0x4364a942285a 0x100441c648dc2d6 0x84e0d938e5aa1163085a 0x4807324b5dc719112c2d5698208c216c23941))
(n (l 0x40249c0b3364e38c88b55242adf2224041184af8472805f88b2a5 0x8049381666e16bb8e3222d5490ab7c80823085b2be11ca0116 0x2756bc616e6954a2a27 0x2cd6b9178c2a49b9a21 0x294dc19106816d1b140 0x200849c5393836433467ad771c64230835 0x2007320e244baa9 0x93242cd6bb8f8c06441ab2e15611cafad8) (l 0x200914e3356bb8f8c0641c3835 0x2008838c91b8 0x401201d07138557184c18355ae8dc2d11b 0x21380401201d071922706e63099106ae396b846 0x80220e325184c8835 0xe0d08d930 0x1022840 0x109c048a53220d11c859) (l 0x80220e325184c8b8e 0x2008838c9461 0x100441c648c8b8e 0x91d689506015 0x124683d840 0x100441c648c8835 0x2008838c9191 0x900e49c9c4607126402dad95a28909d035) (l 0x401107192 0x326b64098a5 0x24da2d908c05c2891a 0x401201d071833728e16cad78c21185205a 0x1201c9c93a27846c51200 0x64d6cc6118221486389 0x40110738e 0x900e6e41a917) (l 0x42700802403a0e326e3e30835 0x41c4e51c38f8c20d08d916 0x932629451815 0x220e2726e51c38f8c20d02d813 0x864c2d8a5 0x401107461 0x900e839c78131a20d48b20d58005c8c2d5 0x40110705a) (l 0x401107035 0x900e635c68855824f062821 0x1004 0x120f 0x109dc72d502e06c07b5d2f60851b8d107a4614520d 0x4e38c90173224c41780f8c2d76098af2f6634ea0444ceb601ead6 0x173220be3098d19a969c4359 0x4e38c90173227fc9a93105e03c99c612705ecbe9b931a750222d8) (l 0x2324644ff80f2671849c1b931a1180f8215b20f40a389 0x299208003e309b957a634a0045400b649e389 0x138e3241009c2bd31a754f1844 0x4e38c904001f1849c2bd31a8dc22b89 0x271c6482000f8c24e0dc98d 0x280f2f65fcdc80d59e8dc13b8907a46d6b8c7 0x25aa05e3097d2fe8ddc483c 0x2d501f184bfa3704e31546b89) (l 0x55aa03e3097b2fe46cc6a3946e89c2238907ab5d678c5 0x648202d971080220292 0x2ab8c24e08d847 0x9c719208016230938 0x271c648c88a301e4e4689b908899dc40a0 0x8010955c61550d643b847 0x71cb54c88420b003e308457128e56797b 0x403d6b84518e8e51a98d27917486827))
(n (l 0x9c70a5324102309b9 0x9c70a532410230b89 0x1192080aac2c4605b2b4d68b89 0x271c294c9040 0x9c70a73251840785808a8e5558477122e4ba11b 0x464a3081e472f901311a410501462a25aed4d12237 0x138e14e6491caab52411dc411b 0x9c70a5325184079b8) (l 0x2081b3721180bad9 0xc90418c26e55599102e831aa91b 0x138e14a64a3080f 0x9c70a5324038231b8 0x852c6101cb4d493e46baa29461902344e15dad9 0x9c746104e575040205a6235493e46baa29462882705f96c2a5 0x214b1842c95d0b657c23b886e85011bad9 0x271c294c9461) (l 0x9c70a5 0x227248459140 0x50b2a4c3100f 0x9c7192 0x138e08d1851b01b09ae242c044 0x293a0d846c07859 0x138e 0x8d41d372232e34ea03d) (l 0x10468c2294079b8 0x10468c229407a354104f0a238d 0x411a308a5 0x28c2290c9945 0x823461 0x284601eb39c3c435ac2ac59be265c0f4b9220 0x102714a084078d115ee34508a38868d4dc945 0x42703a05c078d12880f4d920d) (l 0x8230a508803cc92d4 0x41185284401e6496b145 0x28468c005c079925acb04d90ab6582cdf1014408751672bc 0x128a501eb59060c0 0x41185284401e6496b014 0x38f3231816b97f3deaf48732c 0x1c784602eb5c9d041 0x104614a11007992) (l 0x208c314c9145 0x82304501e6496b1b8 0x1c788d410500c918f 0x8230a5 0x823192 0x823044 0x104601eb594291b 0x1046) (l 0x12d604cb051099221e2cd5bb8d 0x4b5853826036b048d1b8 0x4b5853826036b048d38d 0x96b0a704c06c8d38c4102aca01b2 0x406cdc9392424688c0b2 0x96b0a704c06d42b8c 0x96b0a5 0x12d6) (l 0x9c6842 0x4e3459941 0x4295c680f 0x10a5 0x8a00a7 0x2 0xf 0x26))
(n (l 0x3a 0xe34a0a278c24646281b 0x71ee34231415ac46c04c61 0xe3c231415ac02630220 0x38f08c45d048098c0884dc021 0x5060263001b370e2c62a0f 0x71ee342314114ab588d809 0x38d28289e308b5) (l 0xe342314114a89c04461 0x824042c1324dc9b8abc 0x506e2e30346 0x71ee3423141 0x280024dc93914a64c8b821 0x500049b90b216c62125 0x1c78e744a835040b4 0x38f71a1196b009) (l 0x3708940ac29 0xc8a27582e2cdc09f442055b8945 0x7c2d37118a31e2fa07 0x1b802aae08c93e 0x38f71a1196b2c114a084dc20e 0x1c68465820849f045 0x1c7ad6368294a209602a28e09b2f128b54d98d1 0x1c7b8d08cb59608a5) (l 0x71e1196b0a457a46e3032d8b0bcc50a0e 0x38f71a1196b2c1 0x38f71a1196b0a5 0x38f50629107370 0x16b2c047030db981b 0x465acb005223824adc461a20 0x71ee34232d6 0x38f322b5cc9461) (l 0x38f08c5016bc5f370cb95e009 0x16c14431a880508c2 0x71ee356b8a55b0438c6b2c 0xe3dc6ad714a838214595b05108718d 0x71ee34230e788b1649d2d50808e410809 0xe3dc6846099178dc009 0x1c7b8d08c29507042 0xe34c1ac10b20201a9442746362c842) (l 0xe3dc6846 0x71a11d6b009 0x470c4dc459a09 0x71a11d6b2395826e41a991 0xe3dc6ad6 0x38f71a02519ab6 0xe3dc685b0c22bc1a93868317a22c59 0xe3dc6a39) (l 0xe3dc6809 0xe3dc69922e2b4057346 0x71ee34dc034 0x38f71a6e09f8af 0x1c7b8d 0x1c7846658aecf017f 0x71e118dc009 0x71e118dc141) (l 0x71e644dc06c52483ce9815 0xe3c231b8442b542d01b 0x1c78463708850405a 0x71e7fcc911b010b5c9d13e18e2511b85a 0xe3c231b8 0x1c7a2101246e30ad5 0x1b95240242d46141e4e067844 0x1c78090b4b5512821))
(n (l 0x38f08c0255293844b18422ad5 0x1c78465ac6480485a 0x2c1372b58c90090b683c51844 0xb58c90090b646821044 0xe3cc8ad63248dc0d8c54125105a20e 0xe3d490090b6aed0797f 0x1108090861156a91b 0x38f08cb58c9009) (l 0x202281b 0x1c78465aa11410c61 0x38f26ab58042d508a16d1b938 0xa708a6cc2b98c2662b00f021 0x38f08cb58c920e 0xe3cdcad601083c2204218829042c61 0xc8abd05c28dc4851 0x71e1196b192) (l 0x1c78465ac084048a5 0xe3c23193088020218a5 0x71e1196b20e 0x2c108c6e4d019341e114048a5 0xe3c232d6 0x38f08c29506042 0x71e1182281d 0x1917124e95e8431465f00991b) (l 0x27c648041390b20480c15e 0x1c7846 0x71e0251093988a60426192 0xe3c2dabd8511844b2d4 0x38f01064a302d4 0x1c7ad6 0x71e024c9461 0x38f) (l 0x322024628d10366e1c4359 0x5ac4e1048c55aa8380db58 0x11804ad6 0x8c02422aab2705002c1b8 0x460121156a938 0x6456b8c5036504dc239 0x2300908aaae309927bc189520a4 0x1196b8c555606e30141) (l 0x838a0993 0x2300908a10def28c324d54bfa39 0x460120816a91b 0x120809c9b3148068a0192 0x8c024102d5 0x16bad4 0x6440283d5ae83955844754bd12c141 0x1122d6) (l 0x1072d4 0x1092d4 0x23842 0x11c0491b 0x238b4 0x52058 0xf6058 0xbf058) (l 0x1f04d 0xf12ce 0x190ace 0xf02ce 0xd74d9ace 0x645acace 0xd843 0x6c61a91)))
open T8 in private def ml2:T8:=(n
(n (l 0x83c689d2 0xa948cb8b 0xb5c8ca21 0x46552a8a 0x308a2119 0x2422821 0x16b222 0x4804) (l 0x4815 0x2507ad5 0x2467835 0xa29679e1 0xb3cf0a56 0x16c38d 0x1ba38d 0xa4c68b89) (l 0x5ac839ac444 0x245aa8d 0xc6082 0xfd082 0xb50dcb5d 0x16b38b 0x2462821 0x6c61be3) (l 0x83c6682f 0x1002d2 0xa834 0x16c236 0x2be2cb27 0xa4c68c3f 0x2be1fa8b 0x6dc0a57) (l 0x34549a56 0x46552a56 0xf62d0 0x2410af5 0x2f8178cd 0xa4c6682f 0x2410bab 0x6d2bc37) (l 0xaac5793f 0xb5457a07 0x2bdc4a8b 0x245ab29 0xd04b08f 0x6d79c51 0x118521b7b 0x7fd6aaaa) (l 0x11c8d93e 0x245a941 0x245a8be 0x11c2d8 0x688cc 0x154899 0x428d8173 0x6e09f173) (l 0xd1275aa11d11980 0x16c375 0x16c230 0x241f035 0x2410a59 0x1b903e31c2d13f 0x6d669d3 0x249d0fd))
(n (l 0x6c9d10b 0x4e817915 0x6d5190b 0x1115639bf 0x460126488dc61 0x37283d90841 0x148808326b051c8a5 0x6e5079335aa2106118c) (l 0x148808272500a20a5 0x8c2a4c04193 0x230a9301016c9ca24148dd09f015 0x8c2a4c9cc0f44edd0a20442bedccfd043 0x11854980827289052374288084af932 0x118549ad7272d6607a272370f84295f6f4dd022043 0x118042d7282314dc239 0x46152616c5aa0e6e21591b80a) (l 0x4615260216c85b 0x14985a14a04c2817e 0x5aa335b8a0f 0x230a93324b642d0156e81001745e 0x149ad702a2501745f41cd7512813 0x5266496c8a502a8e62f939 0x4615260216cb74 0x8c2a4c042d9) (l 0x16081518c29512b5c 0x4615260200a8cf 0x11b8150883396aacf59ad646697d 0x8c2a4c04015 0x38a3248c44295f0b66e56a8ce 0x10b5467a0f 0x230a93 0x4617c8468100347bca300d26659e4e11b97f) (l 0x230809 0x230a0f 0x16c93a0b25fc6181b 0x1184dc993 0x230abd02a46db783d2304e14518d 0x23093a27c510d92bd0b42951c09f1d2e25b7812 0x8c2510d92bd02a4384b238712dbc0983c 0x46108e0e545b89) (l 0x4617180691c88b7c84694628a6eb1791b17e 0x1184dcad9 0x11851b8476ba22c1c8a5552e18c097e04218859b89 0x230b5d7c82949c1834427fcbf388 0x1184dc990 0x8c26e4528a32fc09567b895180602338b 0x2308a516a4d55497e08a2140f389 0x8c26e49c0465525fdc48af) (l 0x8c22d55280523631545b89 0x2308a51a20f506842 0x8c26e452938 0x461372294bfb88 0x461372a91ae945 0x5a03e2b8560c7 0x1184dc8a5 0x8c26e4a2015) (l 0x167b8927c3146189622e07cf1be3 0x8c26e4a213e 0x2309b9 0x23081a5540d4579747f816cd5191 0x1184a2857 0x1184a2aaa 0x46128a06c8cb59 0x230945))
(n (l 0x230a91 0x37046d559406ac2941085b 0x1184232d7710054bf8af 0x46108c89d6bb88 0x46108c259c485a27ca2a2ea36 0x23084612ce240a93e5151722f236 0x118423227 0x118423359) (l 0x8c21182d940 0x230846 0x11862d94144caac191ff 0x23093f 0x4613d815d1b238 0x230a3046e185b6a8a 0x230a26 0x230a36) (l 0x4610aea2918980 0x230a8a302db9b90a4 0x461 0x2d6 0x2d8 0x2d2 0x2ca 0x2d0) (l 0x45f 0x2d4 0x2c0 0x1b5 0x126 0x370 0x118b890acaad4684615c0d51c05b 0x2a6c852993) (l 0x2317121595595f0d8ff4230ae06a8e00aa92 0x462e24af8af 0x118b8924aaacaf809 0x118b890acaacaf896 0xa491c38a 0xe2404a93 0x8c5c4aab168085c5809 0x645c5292) (l 0x7124940ab8a 0x38924a0200aa93 0xaac57b8b6ea054d92a314627e1583c 0x11884508e6c9c5809 0x8c5c4856 0x388 0x374 0x127bc1a190) (l 0x93de45dc5847 0x168a2009 0x5564f80a8967166ca1589f146a90619ed 0x370e2d52815 0x5a 0x3c 0x1c51b8 0x38a) (l 0x85466900238 0x42a 0x9 0x14a7fc17057 0xdc8a5 0xdc847 0x1b9 0x193))
(n (l 0x293 0x1a 0 0 0 0 0 0) z z z z z z z)
z
z
z
z)
open T8 in private def multiLits:T8:=n ml0 ml1 ml2 z z z z z
private structure BR where
 wi:Nat
 cur:Nat
 rem:Nat
private def BR.at (t:T8) (wi bit:Nat):BR:=⟨wi,t.get 9 wi>>>bit,1024-bit⟩
private def BR.read (t:T8) (br:BR) (w:Nat):Nat×BR:=if w≤br.rem then
  (br.cur&&&((1<<<w)-1),⟨br.wi,br.cur>>>w,br.rem-w⟩)
 else
  let ax:=br.rem;let ab:=w-ax;let b0:=br.wi+1
  let nw:=t.get 9 b0
  (br.cur |||((nw&&&((1<<<ab)-1))<<<ax),⟨b0,nw>>>ab,1024-ab⟩)
private def aS (t:T8) (br:BR):Nat×BR:=
 let (b1,br):=br.read t 1
 if b1==0 then br.read t 9
 else
  let (b2,br):=br.read t 1
  if b2==0 then let (x,br):=br.read t 10;(512+x,br)
  else let (x,br):=br.read t 13;(1536+x,br)
private def aW (t:T8) (br:BR):Nat×BR:=
 let (d0,br):=br.read t 1
 if d0==0 then br.read t 6
 else
  let (d1,br):=br.read t 1
  if d1==0 then let (x,br):=br.read t 10;(64+x,br)
  else let (x,br):=br.read t 11;(1088+x,br)
private def aT (t:T8) (br:BR):Nat×BR:=
 let (p0,br):=br.read t 1
 if p0==0 then br.read t 6
 else
  let (p1,br):=br.read t 1
  if p1==0 then let (x,br):=br.read t 7;(64+x,br)
  else let (x,br):=br.read t 10;(192+x,br)
private def N (t:T8) (ci:Nat):Nat->Clause->BR->Option BR
 | 0, _, _=>none
 | fuel+1,s,br=>
  let (b0,br):=br.read t 1
  if b0==0 then
   let (r,br):=aS t br
   match a5 s (am (aC r)) with
   | none=>none
   | some none=>some br
   | some (some s')=>N t ci fuel s' br
  else
   let (b1,br):=br.read t 1
   if b1==0 then
    let (delta,br):=aW t br
    if delta<ci then
     match a5 s (Q (multiLits.get 9 (ci-1-delta))) with
     | none=>none
     | some none=>some br
     | some (some s')=>N t ci fuel s' br
    else none
   else
    let (b2,br):=br.read t 1
    if b2==0 then
     let (r,br):=aT t br
     match af s (aF r) with
     | none=>some br
     | some s'=>N t ci fuel s' br
    else
     let (code,br):=br.read t 11
     let v:=code>>>1;let ab:=(code&&&1)==1
     let ax:=match addLit s v (!ab) with
      | none=>some br
      | some sSub=>N t ci fuel sSub br
     match ax with
     | none=>none
     | some br'=>
      match addLit s v ab with
      | none=>some br'
      | some s'=>N t ci fuel s' br'
private theorem bh {g:Table} (hp:O g) (hm:I g)
  (cK:a9 g) (cI:a6 g) (cJ:a7 g)
  (t:T8) (ci:Nat)
  (cH: ∀j<ci,H (val g) (Q (multiLits.get 9 j))):
  ∀fuel s br ax,J (val g) s-> N t ci fuel s br=some ax->False:=by
 intro fuel;induction fuel with
 | zero=>intro _ _ _ _ h;cases h
 | succ n ih=>
  intro s br ax hs ab
  unfold N at ab
  generalize cM:br.read t 1=p0 at ab;rcases p0 with ⟨b0,cE⟩;dsimp only at ab
  split at ab
  ·generalize cR:aS t cE=pi at ab;rcases pi with ⟨r,cC⟩;dsimp only at ab
   have ha:=aJ hm hs (b7 cK cI cJ (aC r))
   cases bx:a5 s (am (aC r)) with
   | none=>rw [bx] at ab;cases ab
   | some o=>
    rw [bx] at ha ab
    cases o with | none=>exact ha | some s'=>exact ih s' cC ax ha ab
  ·generalize cN:cE.read t 1=p1 at ab;rcases p1 with ⟨b1,cC⟩;dsimp only at ab
   split at ab
   ·generalize cQ:aW t cC=pd at ab;rcases pd with ⟨delta,cD⟩;dsimp only at ab
    split at ab
    ·rename_i hlt
     have ha:=aJ hm hs (cH (ci-1-delta) (by omega))
     cases bx:a5 s (Q (multiLits.get 9 (ci-1-delta))) with
     | none=>rw [bx] at ab;cases ab
     | some o=>
      rw [bx] at ha ab
      cases o with | none=>exact ha | some s'=>exact ih s' cD ax ha ab
    ·cases ab
   ·generalize cO:cC.read t 1=p2 at ab;rcases p2 with ⟨b2,cD⟩;dsimp only at ab
    split at ab
    ·generalize cS:aT t cD=pp at ab;rcases pp with ⟨r,b3⟩;dsimp only at ab
     have hq:=aI hp hm hs (aF r)
     cases hpq:af s (aF r) with
     | none=>rw [hpq] at hq;exact hq
     | some s'=>rw [hpq] at hq ab;exact ih s' b3 ax hq ab
    ·generalize cP:cD.read t 11=pc at ab;rcases pc with ⟨code,b3⟩;dsimp only at ab
     let v:=code>>>1;let bc:=(code&&&1)==1
     have hv:val g v=bc:=by
      by_contra cL
      have cG:val g v= !bc:=by cases cU:val g v<;>cases cT:bc<;>simp_all
      have cB:=K hm hs cG
      cases ha:addLit s v (!bc) with
      | none=>rw [ha] at cB;exact cB
      | some sSub=>
       rw [ha] at cB ab;dsimp only at ab
       cases cd:N t ci n sSub b3 with
       | none=>rw [cd] at ab;cases ab
       | some br4=>exact ih sSub b3 br4 cB cd
     cases cd:(match addLit s v (!bc) with | none=>some b3 | some sSub=>N t ci n sSub b3) with
     | none=>rw [cd] at ab;cases ab
     | some br4=>
      rw [cd] at ab;dsimp only at ab
      have cA:=K hm hs hv
      cases cF:addLit s v bc with
      | none=>rw [cF] at cA;exact cA
      | some s'=>rw [cF] at cA ab;exact ih s' br4 ax cA ab
private def aq (t:T8) (ci:Nat) (br:BR):Option BR:=
 match ag 32 (multiLits.get 9 ci) initState with
 | none=>some br
 | some s=>N t ci 5000 s br
private theorem be {g:Table} (hp:O g) (hm:I g)
  (bc:a9 g) (b2:a6 g) (b3:a7 g)
  (ha:aj g) (t:T8) (ci:Nat)
  (b1: ∀j<ci,H (val g) (Q (multiLits.get 9 j)))
  {br b0:BR} (ax:aq t ci br=some b0):
  H (val g) (Q (multiLits.get 9 ci)):=by
 by_contra bx
 have ab:=b4 hm 32 (multiLits.get 9 ci) (0,0) initState (ba hp hm ha) bx
 unfold aq at ax
 cases h:ag 32 (multiLits.get 9 ci) initState with
 | none=>rw [h] at ab;exact ab
 | some s=>
  rw [h] at ab ax
  exact bh hp hm bc b2 b3 t ci b1 5000 s br b0 ab ax
private def D (t:T8):Nat->Nat->BR->Bool
 | 0, _, _=>true
 | k+1,ci,br=>
  match aq t ci br with
  | none=>false
  | some br'=>D t k (ci+1) br'
private theorem b6 {g:Table} (hp:O g) (hm:I g)
  (bx:a9 g) (b1:a6 g) (b2:a7 g)
  (ha:aj g) (t:T8):
  ∀k ci br,(∀j<ci,H (val g) (Q (multiLits.get 9 j)))->D t k ci br=true-> ∀j<ci+k,H (val g) (Q (multiLits.get 9 j)):=by
 intro k;induction k with
 | zero=>intro ci _ ax _ j hj;exact ax j (by omega)
 | succ k ih=>
  intro ci br ax ab
  unfold D at ab
  cases hc:aq t ci br with
  | none=>rw [hc] at ab;exact Bool.noConfusion ab
  | some br'=>
   rw [hc] at ab
   have b3:=be hp hm bx b1 b2 ha t ci ax hc
   have b0: ∀j<ci+1,H (val g) (Q (multiLits.get 9 j)):=by
    intro j hj;by_cases bc:j<ci
    ·exact ax j bc
    ·have:j=ci:=by omega
     subst j;exact b3
   intro j hj;exact ih (ci+1) br' b0 ab j (by omega)
open T8 in private def ad0:T8:=(n
(n (l 0x2ea122632fcf1239149a55907483b5c70824010e12cbea11e14110d492087e5551c80e51ba9137816600e94a6efa48b0f10cbb1068801b89544063aa5d4a7a9fa848980421d83b4a9a3a5c4adaa48187007c6a522803aab0e94782090728385970db4bd6710da597021b8083bc95146ca0095574820866205100ae41c00c86c2 0x60432a5d07819ae209758a630f53cc8fa565bcab341aee620480f8258e81ce20ce0406a0cd33c8a6403fb145c32a92199e07f65574b219960e1104ba9428f926e1b93ef551e35d5a5612ae8722a28e2c434aa2052d7e331cfeb973ec1703bdc8205528852e733210a822f12f7556111c4b26439c238422aab2010cc30000201d 0x33b61ea7991f4acb79566835dcc44140000400c0cef0901f04b26439c2110243a51e0229867583e4339cf3a739798ce32ec380e939072593fe40280dc321fa365000ec1085de4716a8a18bd574ac2a6575ebae5330230000400c190e10eca92089ea55102a984e339d5f5ab922b283e4337cf3a738298cdb5e6bb0e0044b7201 0xdc6708ce7a55cce50f612c0463045f7669574ac2a611b28404972ac1c095b549a78908095a4f427a99b1425248dd400f8809e84406dea66c5e1d9208b637d2e006b19bce42aa8222f12c2dc379226f028f0ab2cc01d21a948a2114c8ec51009c6f0504639a3b343667ec22983a41f244c2379aec08ae749c8392c6798120152b 0x2e5583812b6a934f121012b49e84f5336284a491ba801f1013d0880dbd4cd8bc3b24116c6fa5c00d63378cf70473076b8e1048e42aa8221c244de051e15659803a4352915cb08454d2991d8a1376402323c321fa365000ec1085de4716a8a18bd574ac2a6575ebae5330230000400c190fc9611bc266d52411ad4aa205530982 0xc2be883471a1336712560063a859c3ee04775368fa5659109e559a0d770302407c12c5abc03f5791c289607680c1941f8d3067d887411dcaeaa5d0001337cc3b54036eb2de559a0d773e82407c1cc738012110785550005c14ba5a5c2075711b6803777d001e10b89db2010708825d4a24dc370bdf9ace0010ed1059ef18809 0x6813d600815707e0980f52f4511f801cf7c0124c162ae041bedd3cc809f00d759d2f072ac4203381c20e0d072f800bc414250cc0741cb5652f4025c394aaa1a06091e09161cd5a4182387439ad05fba8aca04d3cb3a5d07b8121c04f9048241823f823d884483789db439db221d2608f94ea328aca6994e20d870067f83e1129 0x93beaa54343d5221a16261c72a35fa1635fa1f22c696af84828f916882db54149dcaa892a6a96dfffe42312c4aa1472a90b5855409a80f5849b2847c8125c45a3911a5bccb2297709ec4b0a6a0012293d6bf2485ac2a641088804f5251840ee9f5741604014c19561039a098108a23f0039ef8024982c55c0837dba799013e11) (l 0x285d645de208b75527b9043b26dce5428fae000d64ee1027f43e458d354399424eed66cee90a2e110c855fec589552a2f7239675aa750a6a0b0a7b10f5aa5afc22d73c508f626a0d52a844c2ec7380946a9d3587bd049f54a8d0548809710904c4c8a42a35616990001c889bf2357e87b942456d0184c9532b0b145ded4adaa9 0x25f90253832ae2ad5d039c5d8cf021a7b509fb59525cab1354aad77a9ec50d791eb036cfbc4116e2ff520efaaa92e004d64ceb2390f5801ef7284951a90b54e63a853505852c4952c8c499033616b90e4555a7c13d68001c8aee2caaa54971aa5449664993be5ce2ec7407b5678ef5544aee2ca843552a4b8d512c7521d16462 0x8aa4d01a2eac10e4095664b440c00e2faad48f39d55e9f54fa254dae000bc1e02e0caa2ce9f3422aefd2f421b6c564dbbe4b42c7222060071601ab90a590bb235426e2224ab213615725679a263c07600fb6cf030103a2ec3da82518e6441edf1447a7bd606293b9421a7c8d9a58fce06898d05489aa550898013ea40e45fa04 0x10484bb3cbad0213997e8849216286c257892c8ac8c4046e6a0c47233032c68120fe9200680c052159a19834032d507110346cb2fce639087dde410907459d3e4873048c4e61838111606faa08d9aeb350c22d99159188f2dce134001fc090427303ac9049b20b7d90870a0661a4ac54e611eeb05a5781808e0d675e02f053e4 0xc6cec2cf31e059b60ee50c452f9abc9fc0002a639073440716097c812ec235a008dc5bf7a3f4004b20d013129818f0d29008d681880444929d68876357e12ec04ec2307fcb380dee59d6d9cd41c84b7107533eb5a52cebc25e0a9a1592abd3ea9684f9a59d5e4fe011800d4d533eb44bd8ac455a163907364b0966440717d560 0x101bc62c6939514417fe1b37e156c30c0348b16b22b5a11ce952c26982678e14132c131ca30fadd4158110d70520007c50e49b9d10e941f1f7491000f2d0e73c549109864d0742ad54dce89360691982244e78292160c425f81301f35ad48007f113601d829735208f76b5eb38b1c804521f52c0adea6a98067d62d6347d61af 0xd4eba0c5ef175d21a5eae54a5e80ae11e75bab8c279888d84db5bd792bc859f04745988c86958eb5e12ff8d13c2409a6d4ce14fca019d6e413bc13ad5b209ce7d904e31d481358248b8bdc2658e74137c2d6b42853c8ac51da8c54b098e099e3ebecbf1d10414cea2285b5685ad898408c826d826b8fc424750b5aae0c23c640 0x819ca8014d9ac7e6a1a862d9e625afef6000a2ff11d08c8d85992cac237d5300f2d1402a8917f44eeb09fe1a7e2b1a13fe16615fae083364b6195e2cc8717d204e017bac90270320b7d936613ec75a5a5595922882576827bbc8434eda17b9b0811957052b1a6e3ad0908ac0881212d6ab8345b08f29045e05ecf3b8da2f1a66) (l 0xf412da8e32276fa21abe03375c1843c5da5d8482b7f0b0b0b4224979e96b7f391047f10d5b0d570d535829fb4353c141d6021a9624ca37e957c8934b723cdf44066eb830878b6c84e002425224ebf4351c79bf4abe4121a37d95780a066cf42006aa7bd5967ff2ba4b42249798abd415fa86312e40443b56842cc494013b16e7 0x6b057e25a6a1fc00303b6917d96a9ea67d6090a1e198a314a3bc8020e4009696762e4008a944c2022f008a32b8102a4013fe000904076c625c808877ad08860b312500773395002bcd45b2c35e8a3b90d671d680ddbac40b3b53b00a1622b6066df45e82758110e3469dfd4861232cffe5748820d6358089c2e28f340be9801a 0x7008a98ae6a0001c8883321c5805e2cf047e2e4102a904761462c670a51802aa4109c3f04f39b288ac8c4b47d8889054a255d1e6ac2518145c041fe5211167fc147cf04bf0b360b6195e2cc8a47e06144ddb200009928923ff84a200fcfc13ce6ca50ac6b439209462b878d2fc5a9664523d82d191591885ae2f7d4b02b6d98d 0xd1135181f25cd40088d57d2f0000147da84029ce2e88781542804d23c58a98022098c965e922a84d03e4b9a280883923002557e8801688be02629c0ae0dbf6a0837be5936ead63d639012037cd46a1393ba401b15ad5fe5a447e42c293829195338b033d740a5e61ea5905d78828fbb34d56146dd56916b923eb0cf50b153fea 0xa304c57c15aec7531853b4263d762a5b92cded9919b1c8002124c85f9fc1a80240fdc42e14dc35ecf5238928c14b7e92b29117bad51540a66600b7146006ca56321aee63fec5479a0a563c95929ff4b338d73052f052b59288951e1c6f6a035bd00a739091f41e2ac85a304c5002d1163aa5907ca3c006fa58c946005ce81d84 0x228043200b0adecc50223f8510861d4afa126d42c4517fd968f643d625a5d53c8946021b48b5c91f58a593571026c85a23465f01eb3c566c8013e8b211dc5c814fda2346098af87a6ac9563aa59112a3c0046c19a80f5df412d58c94629080d04ff2300287aad08ed0f4435fdd5162e02478acd90027d17d2c85dda391724d11 0x939002203e2a4f84e33988ad011a45aa7a99f5db5afc7383c2642e5b3acda31390108936cc4e53202a5a074151c03a521ec23dd1d0a055d99c4b48775c245b93a0e25ebab3111bb1a8f2251966a1b0e0190788a0365e880a86d21ca3d75eb2b9903238957c8150d43b99b029fb445f0d21753d54b1bdd45d9005f409a83c5ea 0xe8587005eb67ec5dd5558888631c8a463092065eb2af8baa1b1e0017d006566ad1026ae501e238957c28102a5d5005800be86cbfb280640f0eb5c90a00888ea55b23e00058d0e55ff21904fb1eb0adee3b2d1eca6354b5c9135b05ab8906f64c8317bc85937e916a9ea6713094486400212088e400003e5f41b16b3905421803) (l 0x1982884821d2804a5f8056c9a0cfed21b2e51862098411990e7d20f8158c17048298028364c4cae4c4400002941089846202e0477e14a0cc0abe5e91f29732000521100020856d619803e798641442410b9c0252fc7d96820236bca01d055b12e82ab82a98064b9a0a9ecd9c93441c0ebc28190f5878a2ef750050ee4028a059 0x1d49724a3bdf0d1015cd9b274125765a73b0ee081e476d2ac2a0a462c9935b05aa59ecad3415bcafab496980a93a052310a36159cfc2f81eaad14367ced00ad9326b60b54b3d9056b0b3e15fb8de01be8f225184198cc8f00ecb4d407ac66294f6d0d9b056710c7e1672b453b40f9c82fe09c844126002fa4c85180914b3cc22 0x636a03d6c1721610ed06f241315c247cb1d84d1130f911aaf02e6a83f71088b920542817d23e00563443224dd4b4d6e1dc34f6032d1015cc503364e8101e830a12d67f0a23463b004088977431c245714c615fabead24b9ab4d1e4b4c7249d0b5704a7fd286499fcb115d45d9125f409a83c5ea228043200bb314088861445d5 0x47d679110ad24400c0787986562361b31e0030f3088548bfc42014a6a5a88927da1410188fe1448611f0a007cbdf415ddc93441c0fefae4827a42b02d0da309e8064707878bde450011d802feea58dd5cf0113806a29001d6980197b281e1d68444752f7107c89a0ec5cd5f0f7108882a45fe5023e724be850fdc6432b2d1eca 0xa7e0a32d144300a59cac03b4167c002bc0af6ae0036c1400cbf80678da769c0a7670ab5509c8930015b5e9471bdce09685204a5f82963c09bf3cc33ed2990a30c4130823321cfa4171340902652bcae09b03612896040000a5042050e73aa1f484248ceb0c573509b73cc43e189685204a5f917baa7a99a50670096582d22d72 0x7a92b14c5ee81b6b11913484b427224e641c485401b3540ebb555f08640aa0447ea289a717644157fc894ffa5d51d4ac0014ea8297ab886a7ba9181e6ac07fc279d627cb26dc6d5962e78103ba8fd34160c15fc7b298da82e46c3663c00605410848262bd40f967e20d802aad0b0260cc8b00053aa2c584546720ff9610515ed 0xc0a4ac62c20fc055800b4a5b5c5fe156d7b4162d0520af706ab907aa1b5e8312bcac03b4b5d7a58a705a009d8b90571762bffa5062103858722447447ed6371391262327cb26978abcad22cf2dbbcc85186c212d10a812ed3e141f390308ae07e0362bc8e14156002219a53e04156e0a4bda611721524022e415c0365ac95e5e 0x62dbf859f0463122b12d5b588c885565641d4d533eb60f65bb01b6e0b36b0d184855072208299368f85f22ea95c1239a97302cb82e62476130bc64bf05ac8544924687e0b33e90929845b590a84641904b6781b47720ec0593058f1e636cc5a2f80c4095f1a92bbe06a6ca35c003a5062103e6414faa264e24a08b2257c49847) (l 0x2036ecf16b4b885b22dcbe8429ed62c04561216b2697cab5229400be2cc8e1b9b7e050474c20fc008ad85697a9d6b850a19b09b9f251247e520b76e37dc8265045ce05ab104018299f2a441f4ab87c89e2d843645b92342e0169d620fa4598928474033858357629078166d7c4168df3af99664361134be544db86452eb33cd 0x1702ccf8424a610091e1012417cebe65f4a6107c20bb61f2b41f8610bead4016ddf52b0b2436d5fafca0f4022029722d65200054e709ad2326ff321348474b128ee3395366e33846b406420714a005f166470dc43ed6d90985f425f53086c84e20b660115ac82c1b089a416bd89c40f716b7228f52046d6b4d9fd2bdacf944c2 0x6dcb3b0024a61023a139025e01ab4b1e0172cb96c40f00440a83500822c2cec009298405434f20020150d306ae41f5a0b8e0204101cff85055800b4a258e430d3256af20112d682e1a7c246272f6b26b269003e413eb5a927c1a42df96b4c56150ae0d426deda4f17612b650dbf5d5d68049e7a00c98b11d356e16ec49afc91a 0xb25779d79d7cd7cd66c6c83d9afbf2bf2b1576276fb2fb2fb2c94d929b01b6036c06dc85c85f75f75bc5bc5bc584fb09f613ec09d83fb15362a6c11d927b35b6156371d256511fac044fc02ed892d904275422af80a6175d3e02e9ac013fe002d293d00cdaf6800415ed12c080143f90441b860b9e7cca2000abd40124770822 0x726c9cd939b7cb7cb16362c6faafaafaad52d52c08d90db04b6096d8ad8ad8ac9bd9c7b38b6486edac9ad9c3b383648ec2fd933b26766fec20d9c59c59c58f58f5931b263769769615ecded819b23b626ecddd843b08762bec57d9b9b36f66d6c8ad821bb2bb2b60b60b25f66cec96d92dbe4be4b15b62b6c56da45a45a4592b 0xc395c135c149c160d5d261012dc394c23a1c9e1c96aa1048776e8273821987238721871f871d871b871987179ec438ac389c388c387c386c385c384c383c12bc382c381c380c37fc37ec37dc37cc37bc37ac379c150c378c377c376cf421bae1ba61b9e1b9608ce03b6076c0ed9f59f59f5d55d858b3b16762cec9ed93db2776 0xdf42f190eeb059f0ee705977988d859908543b8c3b7d4821db61daeed50ed30ecf04630ecb0ec72c282258761875f875d875b87598757abc415fc144c3aaddea1d4e1d461d3e79975ca9743a6c232f69050f04bb0e970e930e8f045f0e8b0e877201d060b561cfe1cf61cee1ce6f2d0e6f0e6b0e670e630e5f0e5b58495e4148 0xa12546824daa643dbc3dac3d9c3d8c15ddfa07afa9359b15b43d6c3d5de023850f530f4f0f4b0f4777087a1827d879f88043cec3cdd4c25610f330f2f7748795a9144621e4e1e461e3ea550f1b046b0f170f130f0f1088227827582c988143c2dd8abe87121e0e0a36ecd0f031ec9725e2a1dfe1df6f9d544877b95143bcc3bb) (l 0x1fd6ae03f9c3f8c3f7c3f6ddb21fae1fa61f9e1f961f8e0a161f861f7e1f761f6eac10fb30faf7a0bcd43eac3e9c25a7fd056f40887d1ac44145d6323ad784bd243e7c158d02a0b761392ea87cd9f6422209c61f2e3a904df3ea9f44b42518166c3e4c3e3cb1a5ad0f8b05bf3be87c387c19ee43dfc722eed0f7b0f770f732ce 0x847884582539ed4421cef2210620fe20f6097eef1107710488398837828f883588338831882f882d882b8829882782af82b58825be95f22208e0b4e08ae09062086207e54905af008ae40497103b10371033102f102b10271023101f101b10177a6ad64404c10dc123c403dff08058494401c400c3ffc3fec3fdcf2a1fe61fde 0x7315b350d42598855108a58b4a2baa62aa8a80037942a0047b50e0a73ec5092fb50b2a9ea870fb129cb490c0a8812b8be80a815e0304d540d4dd50002c2a78a8daabc0c94277ab24430c42fcaba2176216e2166215e2156214ef59058f04db05a310a3109f58e83a564aa595288904426d6623653c895c44d2990e7084b88498 0x7a87e0852f9c0433d6da0bce0507ea21965ce9c6d0c9ab0eae3790c288f73ef414ec87540c863902732d4fd5fb919fed62a90ab12a64aa3a846ba7092cca53f142f1962730959b54cb0c3632b900a7e0f650a8030930bbe72d5525719c364268054b57d46aea3f15681fd42364558555f83c04053c108caa9ea6982807e2daa5 0xfe70004dbfd8f5012d42f782f5b533800300a96a7fa7b845b9b2b0a2bb1f92fc5368ea417d51bd7f212cbd4180417bc37a85eb4e000d69718d564519dc8698eaf0f00005f5115476226b2b8c6af700775894df51d5473504dae558d59e524d4316b69a2a92bf8abc0a42ec1b0abfa1b95aa7e42555635b8cff499aa90b6e210d 0x558903febd14b5340d52a844c162404f884aa14b2b937ff93a8098a17fc7fa0bf6260832bd4d88fea0976f264544248988ca2120f0052818143c805fcd10df05deb57d42dd426288cac7f84c6e94e554a1486d8cff6a141ff5b96706709c017dc435c018faa1efad2ecb2b5eab2ab3eaa18b5b4d554a500ea7f20beba90be663 0x36c0f83b2870539b943150d5027c585218d5acf03a143c0d6a06138554d4d5148c738364ab3a87039d54e0000092a98143ba8f0bb1288f9bb0aeaaa88b0d2e15763f25f8a6d1dcd55b546e51fd4a4245320558d4b70222d200adf4291bff7a8b1a856ea41ec13aaa1293c83019ea0fea372b5ae3228daa49e705914a0525d480 0x44aa58a40a8deac22c2ea02a402620483c10c28868012caa9d2ec82b1cb71252b321e165fb2340caa940bfa3c4a86aa0485051f07751bd40442a80d5faa541422e8321c63a7d014fc2d142e2955cf006b0a8322b20a6dbb2cb9c15300fc9f4c02149334ad9aad0a9caa9cad1a8c472da169560d168ac120c0e0e88e3f44ed0d0) (l 0x9127cb3c1825f19d2a1e06c50304dfb08a36a8c73c0775289019662fac0450743542675c288127c9ea8beb0160d16aa1d3f44ed1b607c1dd6e55632e449f2cf06097c674a8781b140c5c680e4389f829a3c880a8f8962bf00c764028a0a1844aa1dd46f55d5422bfa936ec228a1e090391d4e8e1014071f85c6bf746e3c389f8 0x57b803bc04e451e94785865728260962882a196df8060f7b6985407a0a3c3058f14262a1aa3d2bf0fe110eb3f421ce6115cc80d4fd04e5fe12029f843091c1d3e962906ab5652012c0970980003c3c48614416545f500c05485b8d438038962cfc205453406a01080a7e10c252037a8458345aa874fd13b46d81f0775b9558cb 0x1d3fa3a4b3505ae08f7556b4046b32ea873140c140b591955495323db35f8e33815b36ba50097d4d534e94782b8a252a0659a10a01f944705f8b1414f04833b22ada28084050c8afc00d41e087d8dc721ee83bc8799be56054e60704e521de4053f040d5a6183d0d20415ce83c098a25abe46458651bc851721851059517d468 0x2a09870878a70003e42853aabaa1cc5030502d646555254c8f24db32ca1ea86ae0024094aec44c37ea060ea50e8181ced0d21f12c10c0a82cab2ea0003c09827d252a184c73b93e83c10ff37eb74287143689014c275cd21f1dc0caaa4a95c0182cab8ae499201a1b1130dfa8188781d2201f083e2583f11201a03004c6a8878 0x2e35fba371e1c4fc229422872813e299cbb1c1585580c2541527d11031cee96a8eaa412b1ebc9b40acda87bf091d5479500dca2005b40617126502a7547c3cd0f0a4d3fa0ec439615489fea9f3407ac0601845cf006bfc8a8a8caa215a15975ce02928c935a56e353d5a45719c72415a94385000802998aac065552549212a8f 0xf0f92195ea7a8187dfaa222eff958c0cf70738d2a42290aa444dfea57bee940ff99ff6311c7fa95efff1061b02450f1cd612392a92a9fa878030392c90221e22162055b07f281ff220e7e006afed43091c0a6bfa50ba5203c28e0a4db8dca31cf01e16032ce12283990f19dc494ac0974e979368159b50c3644facaffca038fc 0x340449cf90c46224621839280031fe888fa1d41c098111b216a9d2f2434dad2a42a813e2dec9f408a0e11d5fffa3c57288653e4861fe8981e29f23b290c10952d5ba519fe0ffd8c471fea57bffc4186c09b892958a1e392a92a182c11321d0e51ed7f94fc00d50c24717326113f0fe17ee8dc77e8462851e96a908a520260000 0x2a9e46515ad56c5545552564d58950cd88541bc13e90c6e3abc7d596b2891934008aa386d02e6e6ace6da95e4f2812e83afe082ff0cf644bc7838633010800418bca0fb85edb2a3848c0f53c94df444ac5121bd586434a8e4a001d53a205474527f6422dd487357c93c88450c561cd4d9784d4e831387851c1451f5196f2d52f) (l 0xa4d01d8190c5028f8f2a8f4a3928080c7ef115f071bc0d489c2aa834709d6f9a00c5f578cd07e4e4815153519d58345c2d908f83d28c4b72a2266b181e04c4c12008c4105b89295a78a6dfec5cf00c76ce02eefb21c1105e0d233cd7d28828e7f650b24414005b4e13e9c6f0a762fa955fe41494e585419d47d536dc09f69949 0x58f83f28fab0fa28d43c80056011eeaeb565154feb9f182870d4a2fc36a55a3715532ee55630d244ec39a95878d8b1090647000f005935041456f5b1052a1429aca79a9429345ec1790424b62229489bb0248075d6333e1126d9d680183da8f4a119642a0ceabf078387a99b6ea9a78a61d29f162929e08a054ea8f879a1e949 0xf042c74127954855c55ab520952c524b7e8451c487914305de1300c1487cca6782dd893356cd4df426a1d554d505949e4d600098a43e6ca4f5b66e2ea8cca452805c3e91c43c8d00ccb653ae358f8c524c020983ca825a80aaaa881e0fb914a3cabd49cb00260c9e9ebbb1064b113f2b9ea328d45c17382dead52a16a818446e 0x40cae7b1517581d2ccb10222b628b000a4a878b2850fb0286954eb507c394007ca1ab5ea4323a7f632ab0c77e1b5cac4aae4a455c49838e3cab34acba8a3ed22ab2ab9aaa6ac28a5bd568c62454c194cf0a3995ac027b229e00366cddce51a873ec7d51e954d5570194c452c3e2930785155880800b8e559cb391f7054576a44 0x524197c009c732391f7001183c0d41a145edab9edb2c2679ade07217df42922255ac26ca25ac42a78004e9b2912a25aa15dde9874196c506db37c190b245546a4409af526de6ac0350114025340cfaa6ca44a896a857d1b0e91751a910210c3ebae7c6e42ddc86a09e89b70cae0f140e91c43cac322c622be7b89d60efc05c4 0xb916b002f11670663024b8e35804f6004c44a914a006cd9b9eeb0c15c2901a8a928e4ac02c7c2cc6a4307b84c29b2a872ab9e002b26aae606ad4330c06a26ca25aa15f465f39eea4c07258f800a9a68b29661439dcab92813f79200060154e40c0ac0a0cb6a72f150b210b58bc10c0a29201547f5005650d428f1a84728fcaa7 0x3ee45ec46adda95650991772d1f5953955c7fe9ea2278229215bc073c00c587493cd5fa11730673116f04c88818290c42a4d44f353dd6ec49b28cef6ea6d95e1419bc19ac3da8248e46ac151226e7ae08a4854f4448524092390199c1e00c0ecaa32990e46a91ca0fbffe9ea2278229215bdc79c172570fc22d6aa1ca8192604 0xd835955f7006e367c9854397ef4422b38af4a3d1460543948c58d9f73d498574c2c7889eeb51ac896ad9679adbaaec49b2b6cad60001aeb5792e5001a80aa302c45cf50066c18556196c8b52608a2a2aa8badd688c3a0a444f9bc8605230670bdcf56b0193dab0525396016b54037539412e9908a41aa5ca49645fcb5fdc6498))
(n (l 0x5358bc109ab0b24656ca0d0b61881118f2e09e00cfc7cbb50a488356bd510526959e57b8782ce5813f91955ab8a3828249368d9c562d5a6556d62efd4ee351557455d555a51c905bf51a95f2a23228808ff417ec4c11657a847282580ab6f20cee68148f503905f70b5b29944bd8e6ebea80e86f5007609884a86ca710c6e7ab 0xd4a7535944bd8e6e03a287c70555140e5d701a5729548501d3dca4f07b54657b25949eb039275834a465d3c199529d4685078ae2e7036de7aef44d9ff64bc0432908a01ba20bf820bfda65321eb3b28342d848358f979a9a01a0c19fc2ea8d0a35ad942326a75038e44a81d220a8e000f93ac31da7867040cd044685d50cf660 0x5529e61900548850da030aba94c3d94735007e28761a3c1a2d7aa0536468c48a900a1a1c4c11853f16be0caa35035dd66c201233e55914eab378048cd9b37ba503fe67faf280c670af832a8d40d7759b0dda9794c029cb2014f0508fe143ca75359407401bd7c0f032afdc60100ca11cc402de88eaf219402dc2b5abd70f5535 0x9279045f411af0182054b5524c0e4e72928a013c52200966cdc02398073854ff55e1579510ca85ec91ab069ea92a23e81b40ad52ab0aa9942eac0d856cca151a176204ad585220c54845361612a8aaa64562839daa010c2a2c1179d30c92908a5aa94888a538557952954349834fe8a37eac2806f59dc6469d0a7a96a3a2b86a 0x70a8b045e4ba0249e57ba291044b5524c33b9a552517a2106d807039378a1a9c1a795eb057d70f9536d4ae50d463c1c34fb0801ea03009eebd11656f64092d54a450d367a84f255549352911483b80600e4e72b66b12225140298027822012cd9b8047300e70a802a7faaf0a837824834b8545822f246cc49a946aaebe982900 0x32910a89794e8a652376031ca055f874a920a3100dc72e5a9e64565929643844c8a6490aa4aa38a905b67111c14484ea08dba0ae685f28d7f8cc01f9d6005706ab44a8e757c234fc7451d9462ca542d6d6a9258a1b2154a453d77a26cffb25e022d511f6d149552714e2540152855e95535f83a2b75b88a79915956a21049069 0x9d1b7f5c12d91bf305c34ee70fa0cc3501f0001c0120d30962d5ed329c41b02ff26fc9357d482e6a38df59b64afdab662d63a2812e0322072cc8755f9a9aa2a833aa701a3ea316a1512f40e6a48c00d56c52512b0445d53108e6b297e156e85a51a950443ca8f6a0f33201a928958222e031303128364268054b57ea6a9aa2ad 0xe920a800006ac520784dbe0048d5265027db35a7ca2dac64920e04720e5e8c00922a46a932bd0a011124a75a207fc3a11cb30692ad4a2fee1a11c74488ce2f43381d1fa70e50e6470cad20c11c3a09d75802055c1301ea5e8fca9d2e82b8269f855e86703a0728735690608e1d04ebac0102ae0980f52f47e54e97415c134fc2) (l 0x506b70b58f2ab328f6aa9a803f0a88359bb644eb8e17aa473c4c2fe87c8b5791ea43a91cb4ec18c5320143b442284aa4df900ba60925107820a681ad56b140e51222911440259b37f8b3a5409541d52f56054a841abd995b14ae03c2411017a47d2ed026233350d72de40e8072be90d5800189c0354b0d928464c226fc3829cb 0x54573148acb3574940279984380aeace246a932920348b004c11085740b03a1508322aa1e141df183609c29120905f684c44c83a064022e6df94d1ca621fd8c3814ca2652904ad4ac5a48952354994985c288322417da1311327e54a4121d0325165421596456a554fc554a9687f83be3c2936e2d29ce86a502f647a90ea2102 0xaaaa6d8281c8e9d916a3d6783ea86f951e540c09700fc1df6ad5a8573948adb6f321c736015d45acf53551412a47b46113ccb5538a2494eb443b1ea507dc8955f8da2b9aa5a2b66d1826b3d4d535009e669440212cd860a4169435d92555d10b09156ed4528ca94ebf9b52ad3283ae73a13835a817b22145ac7d51e956751f15 0xdd40c56180149d443449a86bf0c5e8f28b8a2901450b2fd415f805331882839ab554dbd546d5bff5f8322952bf9b5aad4283ae83391d3125b5573945c51481aecba127524d6fc47ffc2cd2869ab54031506f6f951e52a57f325549357e544fda84ec503150a56181d62aa34be8a41a87688750a149bf7dd402d8a4499280492d 0x2444b943e2cca63a904a03abe2aa9ade71423a883a88c5052a55268a13b51dd4014dbad847f5008eda8086d55ce57516b3d4d54504cc680216142888ed8955348b08361900409770a2794895b811169004f518250adc9f5009e60d483500b620b76fa739409723ae2314523f2a69a9d8a062a14a02ad847f558d48c57e55f457 0x29377fa2a90bea49abf931815bc0249a23de628017c2282c3932fb4011688ad2683a6e11303d514554a43884b54314824629c690d574948f5803188f38a3de8c84505454c8650185a28103dd4a050dd4ec27aa478c6c7d90490c6a2f843a84aa1b28b089825285ca1f0ca1982d00c2c20ce88705654fd402f9b5523be0714bc 0xca905f44d5c856ad416508bcf300d64903205558a531c83678e5482f882a232b56bf12454020087b56b3d4d665089d00030a296a9920abe2687c4e45ce3da8503606d98eca45604a5a7ebd5a5000489631588516b00ce23eea0024a964115dc13d50f000032e42dfc0c91f3000d61ad0f750d9600be1284901df241436389c6b 0xd5ef53b047ed08218cc875f9322a820c2aee2810168db0b2d094b1691193065d094db1220b40207fb87ca050415908a98b40211524091cbd958922a482ad0a8938aaa48a91cab42a482d1ae190489787cd4d22618ec802862d629235c006b082ac82421120a7ff88aac8165ba8a6997c63d256a23280dec5a818e0c2b8ea4df9) (l 0x12d20c2a5fb85b70f08054105088bf216908241115288e51857b31525b51d5eb42ac5534cc51dee688b87ea472f6502b14ce42020a80ab249075118f01854e45630c5201528d4c56c96935a9c9ff5854555f0c04402a0829c8a013b200a23d562a9a6688b97c049fe64baaeb82414dc44da18b04c3953ad5033c132632161503 0x1c191701454a64d5042494009e7180882a8800ce340400a4842a54646b816507c6082c15f46207e007fc9b86a317bc60a143b8d53240608c8e5ecac44346deb4040aa511051414e2003004040f6533153d53596e35a141752455755323c1150414f2782010bf107481291ff1380dd5231856820b4a1018a845ebc409cbad7e54 0x88a012af700e11d5eb2fd8c7f115a8a0e2f8942c958845528d4c25429b2a9f29f0a48a874a1f0ca198129631fc456a2803ae612b108aa51a950a6caa7ca7c285454c17523951bf018a56001ab5189da973cda3467c76522bd4cbc526fc8552114b4142a106788a0252b2150a22ae042ad0e78120f9cf0cc146b81003f8094002 0x475385472310f82c0e25ba15903b54be7958baf82a70b168093807ee4a843f822c391621650c851d43e32885806d35fc28c4c10545551650c83cd28eabb03e0b0bf81139d82b8affb6c1f82d082492190e2c0d2944290a0a492801a5dc1c68225050a21115425513575d5d85027cb41c2a482c48af958bae481c677991ee1a87 0x60b23f036b84a4202d1140255ee01c23abcb8f4f943c1f0a0004204f922a392714217babad181a248852a001129a486222aa20720307e2582715c75b4011618fd102104f18e482292a545800485551ce08b0e45885943214751650c83cd28eabb15ff0f82aab2885814bb0a8510197f002481baa6b42b6c36fc5a7269200359 0x2a2006f027c4150206e2401459f77048ae26118b1b363ed41c6913576148248a8e62d57f25f90c0a49a270ad65120093860902089aac2a63b952a312f82aa8b00090e4915490a3a87c1554580048721b6c152d6a032bb03e304160484c483c81ba0bea2092760130006ca991e5a0e15d40e229b7f82a70b16801fb92adcaa7ca 0x2f82aa8b0c150049c2c5a007e89aac2b08228839bcaeab40090d84c5d1879a5d94004c542961c242ec1110c717ed55162190195c8493654b4146a70a994a910baeca251d43a55894a5d87c2a547e018bf89f28b03316720b8634800d687c2805f0942496322b4fe0ac45429f0aa560004a5191680214b0340eb90c00a7ca000c 0xceea8c4a04aaa6822b480ba86c14149c37aa2525895ca34d2c50bdf602041dd4924b129e4a79b02b16a409832270489c01202531ca49258955adba5503c56f00d0e6b172289074a8a28b598ee488ceafa4451db1aa456c4a95c21949357f26301b8d16abfd0c0a4e0a257f00241b8cc60605bfd06df121f3861101281f952a31) (l 0xfea402b44e512b6956818943e545148151fd6928710b5ad04a152ac710b43561bcc317c50fe85c7a0aaac0c3b071cac06ef13281e1e6dbf847a9aceacaa00de12854ac15c5e865543850b8c3bc2114c8375bb383a353cca539d11ea893a28ae3a91eae1b04225880b3c85518567a345e1b9d498acfa609841adc0317e320a48a 0xc28841d208a732b96b081964532ec91eb08105585244beac46084a462bb2fcac28b2092460944768398ad719812861f07853a9e7a02928a2bbc0257b20f0ad4fca3cc919837f85a56b16254d8c9a0eaad6112c417de512275446521567a7f80b3dd753c149ec0c2506fb122f1a5fa991eac63fc338a1bdc9cfd88289228ab128 0x5434364a7bab1ca7cab1aa01dca03a188f854f55ce5b5d620640242e8414c91568d4b33ab62d04a546964e0143c04bab2011945640b24905f2863202a041169412fc310b8864007302c8a8498d9057a7d8092b956c6f94227055118a3a2c94b0d82516824a924a66362616978007e2505b4d7af30ad876a92aab62c20d89672a 0xa0e102a6cafea4cbc9a034bb31de13aa8d019564871a34f87a3f932e804796622c63d4ef4022cb303852c0cba010e01140a5048010208b0ec51494b6483a01856614fb53e55a554fd5d051294b3471404190c61c891b803f9161f800fe94186a9988df8707007b02e8d23f080e51d968811058b64877a43502ca860ee50e0604 0x229028a324020783c712466b1148828402ea8c9220aee3ee8144ed6020783c4c607170e62f7a1e8b455bd5da509d42556a8b8294633f83089e52594037a8212dab0d155850f16749b0b7a826f134d40280284eb0d1d245a6a010fc28a1c4c8720e1e18f625a923b2d7e536c9970e143950cb0e160e1462de208a350695de3f5a 0x4ea0fad9002d49e52814a15c4d6045394b44200126179cebd8d6e44af483006137162f76656cc45422fc9bf248e2cc215179586d80be36cabaaad5edaa84c3d04214d51d94921953fc4914829540d5545438daf404c250ca091f8ac56c95855cf04dba9caf72a5c09946777810c2a75d64ce951baebcf07e2e4a0955152e3fc 0x8aa1796785e153aeb26740a55c672e54ba564cd324a60576028c1afae8b51809f1adead2fd5809b127b18dc037c08ac2be2b360034b9656317b7aa0ca08554f55714194090842b2a582c513745c14be2f40a142656506e298030b1eb6622a622a100ba8c60e628092781223c2496ecc1f576d4d8f2b153374d404b94f532952c 0x829c66e52aa6a0b01a430ee9d1b782e1588525002ac1c8c370182a6a0d027587d40c150a4df8c2e326ca7d985aaaa1c7c9c25232828c5c1263e0d153a05aa81807119aa8a02bc5c2800e8c94054b173d54045405580b5290c60200894742a0a132854ae9950a0d23180800200a712576e5871b170a99b10a4dbaaaaca1c3f7c9) (l 0xca450b14be3286e96c304925f0733072f62c9fd4997a1c8425498fd68f160524b6650001b459d002cc187854a0900abaab728443203295c51f8131943786d558850c80ca3b941a0fc0a94a462487952a1429526fc7c1a2a741745a8d75571bc13250370395827574ca850591a26f05c2b10a4db87275659afe1903918fa45839 0xc0068e02440022a20c620acb4731142712451844545290413fef02a67ae07c502002dc083b3086208a8565b20920b46b864113fe27f8bc9bb526fdde04aa542a0aa83acd8197603fb308085900082411510631148515956153f80200c4de0002880c844eef054509575c00b3061f50257555f524c615dc5e4ddaff073940df00 0x5afea5f022f10aa0ae9a924c2e02d86be28c45a53bd4ec154a142a16a27126026a02ec65649299439d8a05ae845293ea9212624ca318b20401cdd47010187ef0a8b8e0a2a44c5d02076d4ac58d5036b6828ae2b264042ac5ee010575155594376ab12ae0a8d6a4a84aa01531452416f16c35e14be0458b54cc26542171149228 0x45b56402b229162f70a54a0710c0217a80424d612fc895059148a820221cfc0df9faa098bfdf74192c9267151b0e7e12fc1551385429fab47282f1840aa08836e010fd52254154522c5ee5078043f54895055148a0aa89c2a14fd5a394178c20550462ff44924815dd82549114a3c1432c8244bd3363d42a526dc7429aa862a3 0xc392ca889b0ccaef000ac6102a88d500827005fa8e02ab99d05e30815411449126f5743b360915fc5dd82a8a458bdcfb546dd904cca0176ef000a1654595059389e0108d54898ba040efa960b1aa06d6d0515c3e0b6a090e86d7078293fefaaa36e041984b0a968171cb400b704be92081515dc5e4ca1bf559957454900b23c1 0xa161622108ec0c40e3e18545f51703e0e05c6b62aa6acba8ac8941842c32225e86244543203296950c8cda8a8bc07e01fe4b07c310ae110927f4d024f629d5c274aab8a6f2ad7f36022728c5361b04a01fb2817917c7155c6530b0aa89a6691d6a6ea82c38c503783a00d204063093ba3642961d1cd0f952a562806f9b00a49c 0x89a06d4b052c54945b022bca4f293ea502b44e18abb59558cdb7dd075331aa10074f00c3059e1d6f905cfab058acf0a23c37316a352d411d822e69bf4ac04492922a9203a5b194d178645f52b9524074b63281a50b04f2d74fe9b50b61e8a6e2b4cbe16b5f9c658a95ea582b10bfd0b61bcace2071518c59428250e46fc163d6 0x955323c06182cf8bde12ce60be894b89498504708a1552b1b86f29d00e5602d270575474080a630100b88bfc9b50dd434574c00066a9989c3185921cc500b804b349135550947a37447a8441e500817a9bcab5ff47b977198aacaa8007794ff7c0801b0ca6308f5a0dc25428080694f2d96458a95ca582b10a8939b8a542958b) (l 0x634bbe29c0a1ca7dfe5b5417050a00cae510ad6e222bbca030c16781fb423df2190e2ea0482c2cd03438fbe74662abd6a4a6c0020e12c00cae500853206949e52a14ac5708058b417a98aa47a886ef2f268dbe0c1115fe53a06d28a01b859a0eae0691629bcacea0cd4001740d17062b8beb9501b2b54539f9601c2498852c55 0x4ca1c250700f2c74b060e83695fe5005e3198901e502d234f8aabeb9501ba86cad514e0b800c1042498852c55955bb98ea05113ea27312036b416031c1cdc2eac48110400f29b7e0e0b46d8285474b0615ca0111bf10e394f52f460b6cc552851d8a572800141d126e2a288c0638800375c408144452139192c498dafeb4cfc0 0xb62c05ac6a33ec953a035e78d80d304ca80cf500bfe2ab6a8182850a1da9b3e4a8d0d6ed6512940af12a5c37d4a9de782d00f3cd8e4d8f4116694c31294b65ce8dcaa880ade3b4b4adec83a5290f50ca30caa7212d8554b87fa5a1585504a26701b6a4a7c1d7c006e1d408a71bd8353c516701968802a233c674a8c3ad98f 0x65f2a5c2f8dfa8a0a650d01a621950310e948615cb2d6511e558f12e6b360525a04d52e573a07aa7ba84412ceac7682463c96f57b019950cf2c6d0f4f081f2bfc0f5663fcb2f159c51e84aac80380cb223ebfa97cc491aca1d9cfc28a57d52f86aabeebd403b196a56ed43050a143b50cca8008188cd6f586b2894a052ad4635 0x250ce3e8b352a0a21f28e40c466430a22deabba8871f4b5280a306beb62c14a60a809b25c256e2f8493ed59439aa0e7886c7a968fcbc0c628d78a45152f55a158ed191fc9875b5479d33c2889b0c7a04bd1acb200018589225663b7619792af098a3d05631ca5168b25e35a8116a994398ac52884a4925502281855b156e5003 0x14d4dc561563b4837bd0a02cc187b40ab5294882952e2a88c150caeeae0a8852e17c2c542463c97457b0272f888f50ac1e858a838eca1cd558c4053a55a32b976200934b5800505caadb1ea776cd0f24882a7da8c4b420ce099a641950cf2b3ea1231e4ba2bd8139483e225415cb4823d58da1583d20012bb162b3d169710d44 0xd9439ab00a990e120b74023b3892335fd688263151051114425719e0756c54be30ca392a38a8f2a3eaeb2c06a5a01000c00825c2d9158031e550a8c1876b16c851513764c3941ec729a05c0262ac9fb22d542a3542d90a2ae7a875f022895f89540da9683994e3506d4954000114b52801b82941ef8753548f1045c253654a07 0xc59101be00ccc876f5b284bf1b163f45c20d0e17847b1115590530a4863517cb0a3eba16bcaac0b3561dcca57b1ca5961a04f7821587546b2c9520547558d52cb0d058a8d80d18a06550ede40dcb421aa5eab42bb706c57c549c432ab863600678b41708b2d105635722031697875404b002c25a1aa150b645a23e41509b7575) (l 0x53854a22f8ac5290c5bd4051835f5d1404d92e17c6cb46b9b071ce8e02a36d03d6783839e592510eea80c45563e4151c5f699432ca0be0d1b1d1df954915db577161d4117b4708169763524810a0424068c5034aaccf6404851577b71b291282426dd960e2a37a92c3147b81d52050918f25dd5605a40232888a1523f4ba287c 0xb6b032c10a091f852193574d061a601bb3c92e3d28015828ff11480b351254a3f6a6994523d022a56311d545654088e59e105f6194622b075560c3b583bbb3c143ec92c76aa35113618f4ca280d7025e23a98fe9717652ab41bc2a184a034cb7a9b7e0023e4151a6526dc084030b652ab0c7701aba6616151481c9e6330f14de 0x9a896a038d460b43fca92017d868c5036289ee1101be0903d06c32875149638efdbc0ee378d870c72545d44bf34d255125569f8394be31aa3caa46a932bbab0529628128d6910a824a894ad0a8f400a2aaca0be0d1b1d1d64576d5dc57e94005010036c931966d04998611e374363f144c8aa40a24a9463d002ca0be3a4a91ab 0x7b50e861cd5fd500d444adbb875331aa1000d7074f2489e85f0022e783fb0cfc3bd82af6502f22e55bc570151ad32292d0033c1aa80c00a2ea292e1165a2eaca2f240608ea150c454514b40055d784b81d45c784df054e16ca296586813de632e15104920965806d8025010882491fd69328e0e5b87f861220c086c540df144c 0xab058a02100c84b7f15fd512941d765d6632e160559e85f0022a6c2ef84dd4411eb0e2f4d9616493a03881e00c2b825a92d712d3097e262b6aad1ae148b24001443f8ac02b309445906585925403aaa8800016ef0a4dc7877f15061912cf07c0711f2b20481f8e6a25f8261d731cd58773295e2528100714529c327fc1df445d 0xa650d01a6c02cd84a14b447c8b6458a3ab901248a819505b22c53f8b1fa61900e706004cb41a7096033c1d761aa60ef86ca4b8c88797c7c5d1553154b41e1bb6500697b5112869f4580c463ab2d01b3c4b7c1e0cdbf878303881e06af01080615c12d51851315b5568d511f84bb0d8a40f04b51315a3540ca841512db222ecfa 0x957a585952e19aaedac54add72a14e2851440984b6694222f287aa00cd830aacb1433fcd5c2607ed08f5ca22f561f55171d2e06872f8b561b7f8cce553a1552c1ab8064573a4d8a8db2d2b57355ce50ca358852e0033642abe078b14a8bab14a990a6cb864b155633a1ceac82b65a54a8d731867b168a1e1cb80c25b382daa52 0x860cd28d42257c619aa1e3c28f94809990a5e965600ef2ecac6aa5c05764bac55678edf74c6a840035c09ccd9a5088d40f0e0cb65c177a885425b34b0c02204bab9e6a28bea44a80eb06db32869a86540062a513545d52f94c95bc04b9d4564df88ca202c181e2c970ef511957a578103deb9523d432a0a40bca1eae4297658a) (l 0x1e69a20a541eab0821953a04a005586e12f34585e952e02bb2f8f4a3754015bc4520679505713d4bd51793a6712b38b67233551d582c528867554e5849403141409f14d45154355c65145d48724c2239688000613064bbc03dc6a7940a9220a0dca03cc437b408abd83046d4ec17c4a152a578d452012ed582e99b4acd2807a3 0x633c25c3d54f257d160958410cabccaad20c1d00f2e00c51543556d5417d943baaf2280eb7e59740e5420290399d0905130f130b03033d58450f26260e510c7a65947e14860c13415e6c02406f91c5b0cbd513d4cc535947e32cbe527411c260685166c1d6a1d9d08282615f86db25fe4a04bec20f942a2f225ee01f6f205985 0xd405b825f2d003dc6a7944a9220a010313171a9e0c01311ac5027ad90658cc20203e28e8ae197cb2b19dd03727144683c581862ca0051d15966dc828038d4612440ca2bbb78a5f2cac67784549b761d52c505f709280df288f2b175c02040c38280ff17426260751e5b004e5cb849516c00016884c07b8d4f05f688201c68395 0xad3e4c7c8c3b72a2168d52a368a6a2c900f563994d9500810f1947f14695021687bffb5a33583f8020e0f4e04ba4ada1d5530d0e508864da512d4e451294261b2a1e8cd0ac8d0cebac0acdda04d57224b13914b05ab9eada1d3530d0c5008243cfbc444c6da72d07700f36079740c195612e2faa96a83002063b0094a94bd513 0x4f265e6293845295644001c4cadf164162a2165413dc4ef55237149150886423db5578d4e6648995726dcdb51125e0a1003f638fea801b366e9e2a3aa7d2b87e7ba89cac12bc081ef19de2f7759429d905798ed8384250045c4c9cd123914e052646022e7082cab666aa8b0a7d28aca4df9cc3dd4089b244cabb04a9e2926892 0x934b0a3f21244c9a3b3047884e6ac4e56c555c220a0f06a134352483d99c5fc10aef933f38413141e0a8813dc4ef4da4115ea4ef29b4a73aaa42e8802933b348b52c99ba20f165413db84bd5220ad2201de4015b3538143d7808b97876b5414de083813468e664899572290baa1639aaa6caa20a0f06a44e86a5de8999832f90 0xd82c726a6021687bd9957f1550ac449615ed38774d42073554954e92aa40f025ad8c02363556481dc4a81e1b5526deaa1588e750f56c89041e042d0f7ff6b265ff259143dda0ef0f6e269e34e1d50084db8095d3574953253abc98f1394e8f595c3261a20a87ab46da04e59090113155f64b254bc1421cead1a2295bc8394efa 0xa1a9403a30d3020e3996174048c1e7844eb5371408f81ef26146a5d61a72d0644962723544d5083cb94189c1edc56ab088dd413f844a41dea047c0f7859e0602607c3096ad0ac8d130a35290cd60566f4e5a06ab4e17224b1391aac8aa7abf7233fe0e5d4b12d5aad8656112843c54db536943df80277a9ceaa903c096b63008))
(n (l 0xa9b8afea859e7ba812ef0022c097ad07c4963fbb82dec7a5aeb3cf6006c8a50076506c9f42620457703e944b5c9d03dfa3352daac6a547152054ebd4b6ab12d58156195421e2ac2202560f7e3a5ce752b764d6c16387cb1c0a049c6aa9bea4aa85d6e04eb048d4ba332746fb9eea1f1c272930ecca9259357003b08b7b80130b 0xd5a4e9916a006ce673595884b22040db2936e7429cea014d1401dbaea576dd65e80290fc612d46150d6019cd573961f4c1f3c1f7c56ed5a4d1a3654d55000e5c00939d7be41d6d12813701331aaa0a23306da87e9421e2a6d2aa6a1ac4b50fb6243c1f4b8009983eb83e983e789af88ff5ab3e9552f051198369676025881e26 0x6c60450c8294bac0fd44d9c2f02177011984c0f02a290c95829b4a83f38dc52887b1e6568c67718b4aaec2baea9aaf707f02f2a7eb0979f8a2b2b0aa5129b4081e05371402b814a58cd3afa015db0076317615d7598ce8715d41240293fb300049c4d8ca901157526910a6ad9a922e019c30a9cb38543f1aea4d2214d5b35245 0xa94720200d469ad061e02610c28864299ca18cc19ee337f0e01481ee99acd354ed52accb56e94ce52881e8c5d2d61a703f7916569ad302b29a6a5da8503f50bc589cd07e6fe2a94b172db5a632641028111fab4e2ec88af1594d354557aa80a114959116d2a15140f72186429b8b2d6892b46e23841e1fad932b6d134a102027 0x2d89c6605d288cafc226dea4b3654db5f080a8062600097681e064ab9575c02d8a4a2d2898a07ed127010cc32ac2efa4a574562df6b14a545a21d8af0320900086fb16145c5d8c5f56bd5f35dd576504b205784dac090d62e8aaf054556957552ed128802d9a4a3c0d555c145c55481e04e5b18046dff2351433dbf87005623 0x923062574d55e0641208ba445d5b52898581560958056e942f7591492190ef829b7f4909e753d61f58814f85107c07708d56550d4eb4d32c1c09cad32d58dc28a835142141a0242faa2ba87fb07f70480852f8a322c5fe10130174a0b0066509c407f32f6aa5a83eabea80509558555e064120be28548e94bb40313013731288 0x8900df6af063536d4021c0a33a86c1a95c42eeac32b84e7a9c6a1b0c232aa9ca282a20b4567ff8d4a34ab8eac33c21053000c2ed03c0e95f2aeb87ff6bc26f684d03814154d553964c6e43055a740819845fe2828c2a011105521c16298ac4a0682e1301c601ad6e8ba6e9511756d4362fea10a150120e326ee4c0491890302b 0x6b56586cfc0d2ae3a88032604414c15661b93ce0a0a30a804660803cc2c8960b5b8c8862dc671414f429cac3148f00d333f031990edd2924445c9e752962f52bf71028d0a6dfa9ea7b29f2a1039a0b5ba43944c5f0b3814e2514858188e4a74c31a8431a38d69434c26fe54fc6a57c54634996b0241d54855f954a56e94dbf2c) (l 0x2858148c47253a619ad1a8595238d4654f614b557de5a2c6000f43eca5aaeb458120eaa42afca030bb40f03a57cabae98054520b0c6a10d2a203c202c8c27f8352b82a0c1815a59693294af06e06453141a2d5ecd0240429805b482a05c45feb1a6044141c0a0aa6aa9cb21a6600807419aa32aa90e201c61719cbacd7571089 0x32c4427e342ed030161646144a1d2a1fe1119946950c9f810c261615e02435995a6600225814a862d333f0051c590385f286fb0119427101fccbfa8d2a28b82446501c578f106808132b6afa29451754900a19a94bfa8d2a20f813f0c6a01985c67445c685605582560154f5083dba536fc9e74354d05add21ca262f859c0a71 0x1ccb9015b0157236a464392815319aa4e0d0f3ab7e08065504998b07a6ad1dc48156754795b75719ed243528d2a6729aea342a3496e1e2a7b29eea7ca9f0b1128b2ad5209010a08904010260286bcb911230930124180c48ae2b6afa2c8c1a546251a95d357055c41a8aee28402a54be5915014f08171aeb96a029635be444e2 0xbd57455d350e36058caf2466806056205ae139ea107ef5b5ca48595238d645596a02be353dad4d609c7840b91f55a547453556dc236a474056c79840b6816ccd5a3b9e819a17457fcd4508197a02b61036271617d1f41716474d623b80d04812c5abdab43a2db43514560a817117f814b1adf22258cd35270e5a3d30220a6528 0xc08537c090c22c8c060491c4428ab42b08b2e33040c2925c5b881a546c510b08ac1a8d4b230922cea497c04194a87021061555e02435949068518c34302a28b8d4a01accac1a970b5192489516cbe11a7e7029c4a290b0311cb02ac12b00a7b29a5ae471aafca010c3632b9eca7ca9f80c8d03814b66c84711c2a01a8d0719c 0x1d810a295184a38050312a09224358a282986b9421b1463615587561145171b94fc598a8955c6729d583544978aaa2ad4b51b7ea107bb82483cab06b98a129ad0dc505076287aa34ecfc53f942242a09c98967e0b1046103ea4857ed1d49801815c050c4a846461242c06492306a896194bc55515bf5083d6a5a8c0770a14540 0x7590ee2241206b1460184a1afca3f8f2a0024255b543a0283b156c51b96de0daa28b8deae33ad4b519fca7eaa0ce7e2c87962213c1429473151e59828880c2463b0a172460285604df804fc411b0ca643b12b962029e30d59a358b6f0124e5c6b7807b02ce1ad46e56b1624186b942611463321c6f51cb0ea36a8a2e493e05e2 0x2049069dac2ac528901085c0087328a2e03b871b104ed0112a2d97c234fce653a142c164c24f7bb2a058caf24644cb51baaa1079509100744692659d2a010a556b541d43d55c95303e0019db1dc448241571ac5273e3094d40f2a0024250b169adaa5420e80a0ec56682a0da558c9cd90175b94dc51b97485bc41d46d5455451) (l 0x805ad0d27d069293a70201ad46d535546e56f952655bd43fb89d182000c0cdbc1bd462524ad8a372b12ac42d47182d6047d040ab861a9a8140470415828210480b406035e9981e42a161e185d55010e338e01a760b00600439947056295bacfd53fd4681cca171580256a72d8ce0e75348340095719d8a51a0170e65145cc354 0x6e375721550240b761768e25b703f29a85a040a8009296b2d0e702ee0596d1603dea100d417a85266682846ca990c043c7155c750a081a4800716817a9f401736e802de3295655c9132ae952ae8a3a28b2a2ba8b0a6aac1e8a20825fd189e014a545955d560a51a9409d8de446393af1ade93aadca58ef2e44eac0724659923c 0xaa0ea3b28f0a28ba0aa20dc11219d782c41992159820854440809124f05a32a5814a841780e0241c15ba2e51e320ae338c48ae030b500a19251a973445ba8d5b060514e8059c3a28eea3112152281028e038022de013f0eea0907151e15c6734b6414665145cfc4eb2b6aac62998a2cab458f531558e5a8c765083d73505760c 0x2b8ce582b18a4efc507a65951b3d5414334cc904002d6b684eec082275ce35cd165a80af8d4f02f66b51c81cfd025aabba904a6c78208825b682b05445fe712e5e93a083f66485f420ec352816b48e9ac47b6cd6fb9d0341704edc240962d5e6f28692fea0f558ce154c08f2884f5d9e9b3954dc51dd4b1d93b30d4e6966d6e3 0x6c947abd30402b05445fe8a20b9099843e86a1b240004812c5abc75510862a54934c0031cb56eb1e14c874794000e44b148055283ba97e9f250000112c56bd064043649f256d54bf45ea000112f9362b1c41d14557c936089e188bf2097d20cc96b5128f829250001c8300d8720f35487fa8608ab94a702ad6ee4ab75990e3c 0xce209da022545b2f8469f9e0a79285854ac49ef78d55e48c33940b199156494f3577d4584802acc9e3852260aa1aa038964a5181b14d6042383a0d5a56abb2902a011214002dca952be0b000340208825b682b0541c4a72aa83f17fadca0002344b16af45141eb596873ac6a507759293628e408470740f0bb280004b0e9e42d 0x232e08078010c99ab6fe23a8dea081b445fe93a8069aaa42a094cd42aff2433a93449552857494729b2a4aa9228248154cd6e3729511785155293274d1663719d2957e557e55b547d54296125405451741156e528d210a8d26b90fca3faac0a1136ff42c18d94415d868abb2d46818e942e2b01a078a96c67078a9a41a009ab8 0xe496a0266c9ae3585bd64a433243fc6ac0bf9838783909e5842784219f55008293334d70be5011ae3585bd64a433243fc280d5817f094300c1c3c92535e8625f2010d92180faa8d02fd17a862f50cb350152d6ee338f038d4ec501878a8f6add6842a12a011a0170f1557923042590a58894517469265bc0a7a2806d52f01f0a) (l 0x61c02cbf443a80052828fdbc4394b55279e21be12aeaaf8a99ab48abd2d471f2bb8a9220b07d1f753500010b52d95824b1a62f2b51c7aac0a0d0f21f555a11ea158d73782e0ab7ab0725239005fc2507315d492a822161d3c86c92d0f4e3d491a1502b22ff0b9098f0a610fa1a86c9090258b57eac2b14b3524d30244962291a 0x27b635fc9eb96c51f940e75bd421f8d963550bfc805595571543940875ed63f54b9439502e602de35957154d9480519546458597941bc9bf54d547655c540b7880502e635946457d060238560f4b10412fe8c4f7e547a55704f4c215c61389514470ac1e9620825fd291f0b2a6ca3da8caa62382072d44298a0f8bfc237a0873 0xb2d1ac42a9578190480f6ad9a719e22e82d15ab09215248cb2ea66ab30b4a1a604c58164c59ba8194262b8ab028fea7ca991e99600ed190d8216c00ecca284ca483daac8a332a4cb457032930eb028fea7ca8a4e98002d80a8061eca1b01840ca9b292328a3e29f2ab72991e65a8caba2e5a2c095e565156053b547c51fd4f95 0xa49a606cb5c149010664462864726ac858213cfd2804ac51643417c8043f0a301fa55a05fa14999a6b85f28083320c85030050f966b145f21801a00417e80c591013df604030e030606fcf151d8b5b970a02a719c781d0a030f6520150d54394531ba8d00b87b2abc918212c87ac4ea28bb2aad7258bcaa7cad460c6cdb788d 0x30d5f857e95bd51807eaa1feb40bf45ea2294004a6ad8a1996388a25f280887b8740c980a0c9f190e78789a29faa50f9d0b17f8f074550d5185414100b1bab2aa0ca937eb57b34a28fb8ce6439b58fcb51831b7415cf5419c0bba98316a4d4217c72172512839db09255a492110b909a4882c1f47e54d412c5abc7d5d5858a97 0xc2da069b00169080490e764fbc112354b154c0b14256130b8031d353f5414100add686aa1cb1bab2aa1038259a508d265147c0a380e008b7804fc0907952015bd5351461588b30acb2a1ea696dd0a5430aa1aa5a220140a189f591944f9c0711e024105e1e14d45185622cc2b2ca86a97e9fa50000113452cd628be41a004004 0x5828d0741abdccba266abf2912a411414615000bb2a64afc2c000d00822296da0ac1507529daaa0fc5fe0a14a7a804c2ea5c2ab0147cb65651562059cbfa8195634994024028feaeea9c5bd56515a26a2f9e856743d521534b08908377058dea90a10660856608204442b80c1120a0fc46a28c2acbab1680bb9b14b928742e96 0x160c1231206e51415bd5609a8a30ab2eb6d010410334596a02be353c0bd9ad472073f409aa914a6c7873b1ab6596d14401646aa30a58af869301d4a74a9daa0822296da0ac1507529dab17f9bca1a487a840f97a107e08074a873b1c945f4596dac523a86921eb73a45103400c5c3449613f342eab57aa09351d6a482c606c53) (l 0xc3c83228aea8310d612d44c5c100f002193856dfc745040da22ff4e94433843185843629efb2689ba93f74289aa272b31b8ce962b96a014ed52a54a5462432a70b71c28a634e95f2006e7aa1cab57806d52f01faa28fc2ea832a12a8d25c9573528d242a86aa1eb1c2b5c882520d484560d5ab55955fe5cd117ea356c7254e80 0x29441c0e0ac5aa82aed283c01860a238372a4a93f55d07901a436a838f00362b0eaba18857594c140f0555e880c2397d2031ec884613878f916af0b00104ae833984004076a791b4589138790db519d4fa54ce1e3e410d615d2d5f4183aa150064b2a470c150f2fa4063cc18071c441a9d0b13219152653c94f65009f0a7d289 0x2084c04064c09a93ca501c86237460a1399c23c81933821bc11d500d2deb295200f587919a43994030a002fc700040c886f1490a87be082245e8ee318b4ce2ff25d5255dcb5f15117719da7500090aa4a8ce498ac4aa7ea50fbb6a29c010aab56ad628a3e69b0ca643912affab5ca4ffc063a0cfe9717a93fb061ed52c96a22 0x94c244b2da58857614d36b15865719d9f51ad6d353892287093149856b545f776d48b522950457a15a20c6cdf56eb7215a753314b30336ce5234a21dc064c670122da80c00145645ff1f2629705bc02c62d5b4490a834032638c0cbb1a421cc6af9848036750b8120b57a62a2128086d11e45d06710f4398309f236a8e252094 0xa4700a7b2c44279beacd1c8503d52074bc4f6562959a3d280f54811a5491420741d4a09886f415c0f5e9d2015060a3e14ef5469632d1b0cb17f8a01b97d6c5aa34a4704398d5f03d18481a4a4036750b8120d5ab0ca922ad5ee9e002cf63a3ac698ab1aa432ab802d1e43b94740041045ff7d6503c6af81e9245c555bc281646 0x4459b640121e2e8338fbaa10ad828303115147182a3d8094a4f412126487abdca822ff088544a461a3a544438ed420030b92751af67bba0aa5ba170220c21fc3aa81c4000908c087b08c1a1272021a11e604aa5a6d9e141f352a506c1a784a9d81bca067c1226a15d36a9510559956452b544008aa505c4c23c4c72819b1f0 0x37a2a81001985ea28a8ad42277b95fb546fd30543174205ebfc362e295189e2ff719c44b9f3f16156af6c964c5e0d2336de61567d40adb45ce9295e602a34ae98a3e643928a8d7a168339444f554c5c23149151ed41f4a62ae8523c1008c64950e55b11423332a224c3ef810f50223cf8aa1ab816460160640a06b31008c2303 0x550c1a6a2315409010019a18a28a089c73b50a13998f7ed51bf661482d9a84a9b747e29de9d65261aaa183c098288642a86eb8c3422185bd444f859700878aa37e472b30a226d9f37c6768f2541d4443b421e04c144340047281c10fef58220d8802547428feafea86ea780086843c5493856ed0d356c556e55c14d605011988) (l 0xa295189c4a4100451a4f4067c742900b8d0f00102fd70acb8580768200d355b9408214b0020051515a844e0300b51598960f3d41c6e295189da38bfd3053e11702595c6778556f462a3cd5d61e0cf8982d6c8d3f10cf057586223c012a6cd46747e29e0aeb24e4068c59f894e86288c09524c8f06788484840150645bd512f0d 0xb0024400ba33e5d9beaa6b02808cc41bd033361d54237eff28ad403089cb037087c511821ec6b0122cc2c0021e62e8cf92a8de914aa37e346c46f7cc62704117f8b0a93a719c44b9f3f6c95e655abcb8080020cdaa74114697d40cf8e8509910ca78008615970b00ed0401a6ad8aadea0410a58010028a8ad4227308ccac1a16 0x50952dea230339781139deb1811aa86198564d71e08c2c14507c5235593510e335c6850adeb1284231b35067f1c18ca9a00464d46848ca598070e8504841b52824412a30b09124c89287bad6f280b06060e25041222a94255eb1285881b35067d265880022a831fc7c530d00386e01adca5fa91ca8dfb62ab829606e10f8ab30 0xe12c5a708c29a5740081f15c3743162ff286627fc32136dc2c45387620eb22ab68b1d2bcea18392cae33cbaa9d25f5089354868474284c84242aa1814900a432ea4cf9610285e01be2b52bd50a3feb7972825140d0c4412255012ac70232325188645bd5264190466105507c6c2278816965cfef4430240829e2d1493823085 0xf58e39a7a6f205445fedca22104c60c8e02c339841185179a92130b8cb2a5ea0d1175a71840222305c0905abd2240310c56d163a5259430767817a9e2ad9ae840950a2872862b36b20261502b028c128d9b185d2c5319330a860022b8230230833597163008c0bcc40141c474f0dca034e1ccf22266706954e002126aa6ab2ea 0xc085d5ac260486515da080cf919c14c5c09078d56af799419f8bfd5f507d2c69e291aaba10d48ba8dcc2050dc22bc492df588ab330a07a4bd60c50a3ca954303e2b46011185e2aa8ac9abc6ae33824dade55259495543d5f350af6145580b01d502ff3bd5d60a290e51c8905abd02d9b598564c502b028c128d9b185c6a4b033 0xd58cc78ed4d559150403a15b15035e12b10962acb352110a802a06a5c0f54da2aa0949200ac92ea4119170a0517810bab584c65146e218768200ce61014e0c58b80c046009b9405e2834380241e355abde659ab511419f80081aa60ba02853c6c3b42f14b050356331fd838c150f310350bf69cb9ea9b45d48802c5c2814340b 0x504021b640100dba1c5048b10274818146e9143f372b25298e80e68284e21ea34106358a30164352a480686044394141a6d5aa9c4c14384b0acaac2480022763116603660bbced56e15ba564949553388baad446963b54bd55c566561353197a2cbb428a199532cdd52876191cd35113e07bcd0502b748a9ab36aed1b452f140) (l 0x50dda81048544e01c201419da388365418d82811f6ba10e2ff240322348b004668691c46422014229e255517fb5aad62e84b3c4d90d95bb5c9050d829f3b04b157623799cb5d08620bb3c0d94f854500403221fcd1bf6e945336dc9a5220511c510cbe2325868d2ec61d628f8a5c23126b26d5ea52755ba5875654529abf0072 0x2615969602514e0a568117f934a442327d59f5b36dcdadee57d54635806422014229e255421c5fe3226ed68491d559022fc22ec30012c1435aad62b5ca831b0510b1187e0080007695d257315c357cdb7481aa5483c5020d529a443d50616bb3ddc2c7d15144b4188b9f116ecf975694a7654f95d11381e1b2a1cb4981bb5c04 0x8010db200825681992822710b09d08c76949a514da01105f119261596940a0cdf856376ca298100dbb2e3df38bfc274dda8148794d202c8021f0a7aaa22b70114778358513c3104638a1f31940a460a4fb961b54b43fd1551a009c4dbb56e14461a4c5360421fa268a832e2118f58300c94230c60d001001113544157c044f7b 0xb527e944e106a0711c40ceccc540caeb4652011550e050a8788a2b7eae0ab32a9eaa3cae3aae80080109d01456d59a5570091db5360fd0c946b084134a515cfd0c37755545523d36547951f58f541205080e1812dda98cadc2c98b2a2bf01428912b2b88b16ddaca688c0c017819085cd83f44d940df884024713c0e18c94106 0xe4fb944b2ba58c80020692a36a8917f5523cf84b08ac050131a4a358340b269096407cb2021e70046d65868c93e6d5b70bf9ca4a20b8c60a546fe2ff36dc5e538be4a52a8e5a953a5408446dbabb0ab229a0a002575a324815a2354b132a28aea00836ab252855d1d098348591f32603a5df8dda4f9b5669b68ae9fe7272c0ca 0x6dc2fe7292c14a20b8a4c7542c43144e624221682c0638380d883e597943acfb57195c457215a05027d415509443688d6aa40a8e287ca802904f1d0029995a523897bc2eca35a450822385553d1b54756401d4b11bb2a293e12c22b0143484261080e0359a4a8781f280446d7801653e370a050cb5021b1810349623419b193a 0x344245676a5941f2a2ca232c41060d9c4a35a4502708852c035a32b3fbd54fae8071c6afa058106e159c1581b50988ca7c0285128283582700e110a0ced1c42a7a0c0202708852c035a32b27fc3e5d8c227521c6b4442958e90ce06d4260426b0885d2d145bc45909d79552786d1742519cf107ca00a944bc01bb49f1126d59a 0x5a810119e000db089522948b558d5a25565443d8d1b700812e1128b6161c02144b2ba58c80020692a36a8917f5523c621c06c5670fb57155c8545d64a512ba3a131194f857234883054f028041d41f845d4015d8d4255a93fca19541443025c22a0a9f8a8dba203814a02286c5408252a8917f581974c5be25a5700e258a1482) (l 0xb90a890080046a9412d12a0c3107c0404b0934050d210982f5210030003355a4a358d1aa70a594189f070166051f557cc140468d78106a9412620f80809612680a0260bd5a4a358f12964d212c8180db2818000d52b46b2c203d1927c28c60d3e5257d55f305011882fb1c5fe91281c0a550c191164418517d2800e5947f0f86 0xae50cdc4584d4a353e15a2382a71acaaabf2b00baa1ae3189b25039e88140408d32403012e20a05302940714c5c4148519cd721e098d351900a0340d613be581c3f809c000a198b01c800d86e2a469175471409598173741139e66358bfe5b505a9b6efbacdab352c9aa31804824d652294caa7038406d1acbcb0920001d6e32 0x60985b1c0046db4e406f8da821f0a07decd63c6a184c73b93be136f0c160010010a350eb1d8a43c066629e5f85089c0a1dc59d6cf4235ca9f9a4a412715bcd04356a4ff82098d66057cdf358bfcd21d0b07254fcf85689c0336525a33156a520002238a63fa02a074dde0d60c4118e287ccf50291caacfe34114145195bd9c01 0x3c590a3593e03be01bc6a590c01ac553f514153330099ca0409f7e082a02e00c008742ea08cc55915a35570090284b10a2f1ab88a51a99ea7c2b82a71acaaabf2b00a2926754c8d22818a6569e9b2588140c098c0a5686d410ff000391216c2d80a5286e14012360aa61204b89b945300ff030601c4f9595c414933aa6469142 0x75d24655c52059eab11bc8b2a29581305b2c29624f892aa74e09a9ae081002e00c1886aa8144796981a45e904e8e26520a90400180b0c7f8c140a3142a54ab5bed220a46286ca8f2a44a69048170b5258a02404e8ca53ed5bf530a0609100050cf529d4a95170075ca22854018361c30e0b50b647f2b8eae5a958131a926f806 0x3fae81f2ba828d2a5381242ae2902cf7588de653b95d610442940248a45d4705129eba07aa410ee50f15d609090b54914a37a365688dcacaaa2428d9214a94281db06afb5122587d58a5577c6fd9a7e772037694a9c091d571481692aba83d96237954a33b573e1045bd18a85237a858625528538037ecd3f3b901bb0f15d414 0xad51279e9670518c063f00bb624b64109d508abe0175c174c63b8542e10d83c140eb9c36287c281088dc6579d66352898684a5700401deb2ba904688076c237c040b7511c40ae32bceac5ac68a94ad7c85c2d5e59a8a3eaba832f17fc30a362e45c2612751deaeb07153bd73e13a96f462a4615a2795949148c28e2a253d6c8d 0x1501a27a044e216496282e127495acf4b7b0637097544034c151bd42a3b600c577d0600c0a8103525e993be21651719408314f6087ab64b804e0083a2a86a94771e1f7da64a05c84081c0b11a0c275c47192950936d124d0b828c3aff374156afd8d5755f044051f2dd04888144034014db20306c1e0ae1b1424947316e92a54))
(n (l 0x55c65989506058bda12ab851a220bb84b691c36077c8cac05f8588bf7e7b181010b40b118410b0191c1902274e8bd2f4c4620cf18deaf4f84274ed0e12b86b691c36077d017a182c2212c0d8815a4915c57c8c3310b229c835719408314d8d6a774157c0a3f10a960a4420446414db259a833ed91d1535166255314473a6038c 0x2ae9abaca5917a4a8043a18a454fdf901d5ea200d9502106293ee41a844e11c26ff2966ab538a3e862a56aeb0e00c4320e7137454461a625360fd07c5c4418a52c6886a4b00a3f995f32508c941b10d2196816248a952af8089f6a0c651ec5b03f58d9437b939f435445b86fd9a7e078c33a3b9232a88281bb3ac45029281074 0xf15df80eaf50286ca81083155e527dc22728feb4412ba4168a41a9806ff25ab44a9e0a96a70db7f40b26501d73143e1408446c1ab8caf3acc6b232d6c4914df595d29eb79a5a8994e18b1ecfa05f682a0e139a12ae92ba6a37ac812825252ea540210c4098bc8e1b03be80bd0c2b5aaa0b80b15df4b127c20c0970e037241521 0xa6a194a552b51216712350e023dc4aa8e0a84aba6aeb2fb425570a164418e12904b6058c0a5893e7f4d8e475025d2954ad7da12ab851a29220b0590fa458ae12b86af729eca83096090d8e47544bc54f4657431c1024b641a86f944798477847582c286b1cfc4a54d2090d59286a174d5bc4590097419b193aef1a48b2429a7b 0x5283155e5979146390cdd154154f0598958c56b0522d650574261be5a9a108843656443a81e00312450b92da089e132cd56a7cdd4f4b382cb4a3193a8f050f95d609090d5da80149952a58e1505504a4ea95aa05d41c03e1408446521cd0fc42ae32bceb31ab18a8caa4ea392ba853d52954ad4e059c48d43812ab398e0a84ab 0xf8db010180a2b0061c55df80cc056194460007cd5dc5220be1375040831bd5db0c5ff4db40a8c8de20302e412aaef833f17f8143714080041422533508e132d955c5e6b44de6dd2ca0a810e0a716a182b1c24295d6575d4e00c52a5da8ddaba2b10ab4498958c53e8dfa0f514c5317100a4064b0481c03a5402252a0b2844eb 0xa7c120609fed81746d1423503130a8984f866298118ca22ec23fc7578409801001ff20b662a7cbe80605c82555df80f9c37ab842743cbf69da30a085980a23ece2ab8caf8ab0ca8314c638118001f357714882f84dd7437195600000ad6aa82e02c545db454b127c78c12aaef833e432898030f9ab68a5913e024c4766201bc5 0x38a1795d6239c6c1fa2a0a06fc079c42012389f8a1c601c1501a00400c78da213a32508c090fa2b402211900a272b856376df306a36b067c1004709c14af99f9b579e2ff9c5463008e0a5baad4eaeac0ea1940935ec6025aaf666219a08cf0982c8397cd454f030da2a7c2e8003b37654120eb8806f143e36cef81c20e1c6e22) (l 0xb1bf046db4e406fcbe821f4256564b62e2125f45153c2e414a63fa070181437567459f961327dc284599593aab7112c2c003d0d48339a4740b0cb4d18cc2748304604c40df457754a8514c882f8810051395c2b1bb6f98351b5847052c260cfcac96c5c4e09e98a8291e9e9019baa771785b3d1c6a412825bcd04378a4ffaa0a 0x5632453f46319645908339602848ec645bbe4a000080a3e1d6d5ac0c5c480c323eca6c1fa5c45395ca5e8db7554141a270b4e308464aef5908339602802091d8c51f10b118f981147c192819f6884ea4401437549609000ce00b83b8bc2d9e8e35209412de6de2964334254f4573959388d56c37c8e429eb3c28786d540c0985 0xe178871530002a3aa7eb233230cdd752e54a38c844243a93a35807245e21c540401c1c90e2b241c618ea2ad4370eb4f0eeab72bfa5483ca4e6b50ba51854ce4f028d5055355d45208030f4561542e51b18b26a5292684fcd2570165b50b9513a8a88944a71c96235707023e9c8572d54c0c43e8dfa0f514c03fe5e4961c2530 0xcae8aaf8023e8a03cd0f522baf692e0e023794222147455dc584b64d5d3b8a111425980a8aba2a047f6c70bf60fcabcc71919ab062a1e315882f80c09063f8542a162ff0b0572b14100d008840814ddb52f160958a16275067dc6f1dd7d33956946311a8da9d059ad40f5852224aeea8a5fe69d1120f001039a81c2f10081c94 0x98fe39a0813228b904c8b81e03357b8078b9731a0c1cad59891bca1110a3a2aee2879b84b54822456a8d0b181e00ef6851163b2a3a21cd149b1497066ee2edc088a12b96ae98a5c2df95718c19c6100e800c058be3522188b563218fe6524e930a5ed482b89ae5958771422284be31c2f8439aafcaaa2b301c63069d0b259191 0xa4357455dc5c4e4050100707558ab2f11949dc5c4c228198fe5c0406a4221190532f1419f28c821f6b8b18a535d5c559bd482314ae2a9f6b37ad28a96a0784ca70d8a35856546acc1532a1312fa745422274078472b7cb826a689e1e04604fbe864ea7655960847e544c3067215951cc8e20be816f913c35d64400c577e27510 0xa020b00eaa397332a10528c14f8080383aa949f4cc8b80081d540e17882946528cb0cc0ef153d9854400207553e54b04ccb161403202125f4113804a6493281eb0eaa1c0525e0a734515df57757f31d54041e46d12244f80ef8e629a99509804e9a8294df2e09a8a509660598d65a5085cbc58954c7f7880709a455978992194 0x581094800522bcad721e0c6ac808c01ef10714a8062752e94221d6a2fa804a28461e2200a282fa8e80083424653529de2d6eb31163b8a2ea81c2c0e1f954adf034024ece2958e1444db4559f37c1cab75694a7f144498d5f4717444e07a60a262a62b4981bb5c04506b14c0b0b132ba4a099b568853ed716314a6bacdeb89c80) (l 0x60e40c7b24b3c2b3c4855365d888c73d64e1ac58841c5ab8c250452cc52bc93273d4620c6acc0b03c0bb612848d381ef514d6532e8a5593ff1d509076b08a53804196601c2c18d10021fe57a868c400922e558d6931aa81a3167e2007f50f36a8f9dea8a1e452717b2335679554f22029bc6a02ade5d954ccbe568149e044460 0x60c040087fa66612c5fe2aa0eb0115eb57b57f3075cd318d54e59b567955f010b9108111905379d419f9054c7f32162f5719cb241a812b99599522700f2550146249cae9289011833a4bd5235759272449d264068c59f965e4e0537995e750c8ee2ed48dd5a250f77a1e0eb48461e2a691d40a8a51864799677541172e10436d 0x1048586b56202b2a76a074c6906846aa315119ada1c9e6a49d908e250546351a0110466b6b405261984cac9844eeba94567568099984b17fbd0a642930eca920349b10b95485402462a4235b5031d95bcabaa9e0714c96f83d06070c609c2b54b3541937c5754d84385757434aef8c8884024713ca5ba9201108085b40229cc 0x5e9ea4458b14522caba567904e15aaa028c45342634d5a5a02a64b90388c06725014ad51380200e7828295a5a7eb2976153e31503e60081f6d0820c81546458e20552c845f980359e91c4f99954874ce3358f17800c6a8193c53966c59b566f59e542178bfc6a57914f0044758982b6e9dd5118690334f1422728b2e552151d0 0x6fe78d69ba452fcfd79e6a4678a454f8c549e044460232c41060da0ea35a450270ad52c035a32b3fbc9ff10de5527831118480008a02a37ecaab40ae0a8a9452a8f940278a6022230358ea2315a895aac404e0082c097a32036a97d551f18d42274ccc2588c489807f28a90e56aa62b8ea5014520c448792057ad4726969123b 0xbbf1215008a43a671e2f00f4b4f154e59bd42174608a09e20aa880a03acad22c56ba62df19f2e020ea41048b89159da10a82b26aa74a9da8066b11c5d316f8cf97024d541d5a210424557481953a54ed40e38d5f037635a40b10886f2a93c1888c24000450151bfd316f8cf970107520848a122e81975c49d28aca9da81bb3f7 0x506b1dd588dfe5553e3154508329e09b9482344839031ecaa8248a964b59ed551f0cdec8dd5a254ce2ff3095a457a15d4242a211d00118f5ce9295ed11d2593953c54e9554780bd1d14595ca3b57754c33c2858e1d6f42cf6af5a9aca89356070b38ec2a7c1c10ae84c1a40e002ad9c7ad5ea57b56821f6c0f9b1c4cca4ebc62 0x8d100eda2a4932dc0f6076a6c84e047185379d5e85bd80cf88df16e80fba232c942446ea38edf2fafd1e1eeeabfcad12c96aa02849b7e957c89342e16e58bfca3df8c835d435a9e6aea24e04417413a1ad4d2172aef3182cc4855c474308a09c11014de75b4b46aeea833e92ab44749545550552554e9403588d1022218add27) (l 0x52a2c795572c6b5088a4293ee247cd1613dd2d23bd46e0e82d8f72b0caa1a44812f42bbab3cabb2bed30a32c95d5419158a5b072d918590b5b82c12362212c0d8815a4ed5c5734d4e50cc42c460aa93057c8580115eb57b57f379d41d70c8113945972ad00882f881119053905419f8bd5335c54c7f30d094ae008041966e520 0x9625754875419158af94e553a500c380aeace3d4af6a958a249d8502c1644b107583be1f6c0f9b1c1a4553c54f22549ff0586720ad276ae2b9643e921abb4b02a94cc704b048280a8dfcd8af42ccca07fa60a51718ac76ba82df9382cf0a1639264d2844f2f2b690923353eb7a223662a4c95275b80eb00fd8b253c94ac56203 0x9f700945ed42e5638568d5e8541d4823ac2db6d13b2582b968848aae8982912a253d6c8d3f98145655c53a840b298e1884f042110f354604fb945972aeeacf4ad1a88489510ca013c53011118090a8a80b38aa37e982945c76afb14e5121345f3182858120530ceaaa98a2953a5b3856290eaf5287001d5a22404c09276142c8 0x15f304130aad6ed7a48541038d8535ababeb0834394467a42106b1c353f08818c1808017c7acf00070714f115d52f5cc35153c942244855c24aeaf805d0a47e208c9664554fde756c88e2b05245040659bc48407fc83a904758532c0c78747097e5b6da279ed5a1fafd1e1eb8a40b9390904315d35688310221e6aa428647754 0x468230754202095311453680442323d4a7b2aa0aecaba6912a3ca0a5299ee19e01a05c58243295c353f0886000310e03c8e22120617df864eebe026b50316007bd7129e03af22edac0ea89a2e8500e02fbc34de34318671a02f834c66f8ab03899a3c311656520c54f99549422448960c5e19e0174291e652aa7e017a142c75a 0x8912258317867805d08d7806a61a94d74380386c27e2c4ba1af48e1a9f8443129e0af564b2d543addb581d4565680be1c34b12abea38a038698a9ee23964a01130530258941c00ab1aa820b2d4ad6a29a643fcb2500d583591961c5523c4300ccaaf982060148cf7a14ca598542c7818f8a8e89166b090e4b300e16004880033 0x4aad3a804e453f91600104d0845125ed988b2c4234a10f5abc0b3e2a2c7ad6842a2a917113265a20b14d30b1c0e092f0c491e374989422744970b4820034056a29b402211910f51bac30ab52bd2a65aad4e432ec5d255a55c6703161d501839ee44578c100455261ac640ccf655416674b1280ab062c3858941058495911f250 0x680090cf50e1635d792a7f05ac3858944999214da0242cdede22c9e920850616bc9b42c6ab02e473008cf545559564c1e5041ed79312ec7d3089dc605c9683607a0a81582e162165920e83115660d09194d4a7784cba2c7a1474434a96cbac243901c2c0091001063aa2308d16b71182020a514c883d6a62a9eca7c2bc0b3e2b) (l 0xb4489053532a130a13fb693a8e29d05980e121276a4942d539a64508a4d4569a8295c10524d09b04dd0d8f126e59541f7088daa38528dd85233fc2168a7759fd5ed50b1fa2113c76a67aadaa0816a722959310a8c432aa04013c42d6538cb7d556c59a94a719b20448a6fbd814db3d6af30241dcaf02cf8ad2a99ea1c2c6a3b2 0xebd1040163d88d993322214041602794231e0e5a8aef22b52ad5af84440862e2c2e0501dd54785809e508c78396a2bf844400208854314b04ccb161403202106d51c2946467aaabe50731307900e23c44893ab88ab4549281c47939a244f9afa027c434290885deb9a1021314e709374ce965559d564507de584dd0885010791 0x211512759cc4c4fc29d633909c0105ba81c1c0011275042e360081c4223857110529437c705320e57cc62de3a6b153dcf5a4952e5302a789500416ea8a2812a011f457153788b2012f1c2821305280e3e6e1fc1cb3985a9c5534234b0aa50facaab228c5bc60fb98512b6acd4a114ccc95361d487233de35791411d822f3bacf 0xc01c9f15c44710500e049d40c5801f451c009049fa0f596d40af1ccf2524bb02d2b1302900e4d081099c5533a59556758cb07dc2dd960478642992ab6a906a43ea0148e82b6089422407093aba4b08a838ee93025a8b1a83ee16a34c74bc02994eeac96a45796eba7a6215c54292684d826e8777acaae82990a7936045ba8044 0xe1c4c5d63c2c1d196d5d655b5462de370ff7a0da92d51c289c0105ba9865800214ef021b3708a02983591c293c3218f14573e54fa51d364cbbe6eb2adaa467dc699992a082485521c12aaabbcae9c38041612560701f6c5e1283d0891b2d27574961158c909433e4a243ced6890f46f5cce8522ceab2283ee5bae9e9dd562144 0x69082c3859d44999214da0242cde083cf22842ef2ad00a1639e881275a8d81e82a0560b85e140221019d931fc10116a08a9a0ad18894724a1100041c3fc8a016eb33296caeeab10ad5aba4a010622007885ba974a36a82403853cdb0a1d12628023eca310c336a915ef62b52a073585b0a1d121c8123b6a500754380c85089c9 0x9bd5c3f34a66593295e201c8ab2692ba994b661104685c2c41d6a2010f57b569c58f14a38757b389ca8af82ad4ef9ca6b43ace4ad629f6a7cabaeab72b8cef2ab54b1f2aa2a39a6c83a209010a7a14d043aec2074281209c4ee2eae84577c176e2acae9848771757439acfd13ea1c0b7b33d67e9e43c2a39a0fd568559541f7e 0xb259eb3aae2a6c2baaafeaae893564c1644a55b546c3742c033889a29ee59541f74a94b753294023ccaa439a6163c0c04964a5067dd0561d5f85f0bb0ab7aab800905b2c10054b83643cd44013814def5a1d5f050900cf978a2e01c4a090e5188411a21ccb072063cb8530e6946327b554d5a65482344c708a29ac978512c1d9) (l 0xe22aaf72b44640411105c390aca866fc547cfc59788609e21cb26090056e501f6298089d2a52dd4ca5008cc2aaeb3d2c982c894a9b08394b246ea4c6e5980965507df7e05a92a53294026a09e659e542c71cd5ed50055920e4a86074194a29c080cd9857c54fd555d5325831e15128e35152a52e15255b1ad892608de530114f 0x58b50c65220672044688764b42ad8ab4a81bf6a407dcce2d41d90308d42d8ab4aac06d51a6a8fe471fa94cab53d5c2a067995c6520080740882f8c8f64579653fc87ba84a51b88f37abe4a6a2d08a467cc0af4a858e4b13043b23012e8a92a76160055d1282a91e47a82abf95c962655701978af8a112ccce96b50616007dd49 0x4ae223ea604a78204389f86722993ca842e0b1d6506815a308216962821f1b0a6bdd127aa6081624aa9e1f4dd00b0ce40819bc1a468bd62d0ab62ad2a0fba4a930467374034f58b42ad8ab01b54a8fa32a2339612c1f0240039f89d076487a0789d02b5aaa058aef910810337a58b303de094b78c6f57084e80f1e5584544350 0xd4253515c471d10e6811183fda2c0808501815c9ad4227db8632be8ad002c0462010c0a6b538662321352210210055695e351c09628348555d65559005255840321070e2155041e0601027e430b0c764e9140e1671b8c0800c08840819bc1247297570b749c6e321150802fa830220be2047463b25ad56855b14d307de6f57a1 0xf97d106405233cd557a54a755a9dea59f56855a4942c7188057d50c920a0b2800b30ac4eaee29857357c884321a5f1545831ed0a150708df31a32905482000c217c1819a811393a7b84580f06a2e5e866520a90400180b15dfc4d921b0eefab548224100684f8acf40992140114b81a8b26a81ce62aa2c044ea101026258c2f2 0xd25aa06acd680afa6166a41c20e3caa9f005dbfc2a1e9cd6a507de7e455840788a06f50440d5a614384d4834dc1c08beea542c723b6095767eb7adc55cd012b5aadab196b5283ee71a02e17206063ace0aae22232ce570e40785c942d406acca84c03c4e949153f8237cb5349f0383fc9a941c5a95e55238eb289531c2a570d8 0xa42caebaf74069ba169507dc8846a25050ad02c2c8253c1021c4fc3394f4aaeb821f25ab4d66c0161c6dfaa787d3742d2ab5283ee0d02c4e0a118f84694a632ce4737e05aa365531cb0a31204b08cf4cc3155f94032a2e8714813347991c8595d75a6160e09433eea544c336d2c4ff012b5283ee442350f12ca0ba3a4790984c 0x1cd0409910e8b614632a34bcb38f6e5089100c0ae4c28a247b2a5a81e0d40184ea4e9c11965083c1644126b4fbe4b34ae266c398ea6aab2ce0f12d4030a759102104a59005233e405791472b53a08aadaba62812d506847216575d698579559d42a2032e11f612be12b604822b2d6a0fb951b1a812ae789650520c320a04b541) (l 0x270c757798c16625eae238eea8609c40c14df559117b3012d1aafb2b62a280d4140068cd2bc4ad82ca0a547c100745b0a058b131c104c390aca866fc547df25120e0691b28644310582df611c9cb3f2946241967058cd283438d0812046bf7a1403fd54c72c401474d932e2408cf671266ad2442fca01c884285726c57895b05 0x81468b2e2c208792bc0a39a0813228b904c8b82508cd5ee01e2e5cc683073e54c85044ea101026258c2f2d455711d0a2181001e6c9c11014df659e55f756c55ec532542c486a0cfad4ebfaa02a0ba6888daa2402eb2bfca68ac06af62b8ce802a04ad92d14b472cb4a0957031779629538aeab0924941850094d751e15f25a29 0x1e2ab0a6f28a6a01cca6d29e46554102aeb1529b07e8bb29928c253cf03045e9190e812c695941c184b302d2b51fd3e5dd03322e51305d54d8324b00ab20affabfab15f8053c5501532574cda5041142f0c5d161b53495eb53894002948dd58e54755d7554d6504a281a4d28e37d15155188411a263846d67653c945990a1904 0x5815e155d06b2844e5ca3012feaf0ac12b2ca9b4a0943532ab022919e62ab46fd04b58a938145359432070a9184b39fa2feadaa8d14428bdf0466d91171b22007071404ec647711f03509474028b9aa361022975820233d6ad765e219ca74c22217c940959554dae2e537d62b548162ff1186ea833e82ab3aaee2b26a0f2810b 0x3880e80514bac9173154d15b32b7841a2eb4fd4c447aa280a60da55002940704c02076caa5c4530bad4c164e21522d0ca047a01b1d06da9e42c0cb2c5cae1f952f1aff4d7aa0e752a56a8062a804a67d897658cb8b941f70202108858e071c6afca2a7fec2d5c019554216045233c101beb15ab7aa6eac5ff019b4a36ab72a19 0x67a06fa2d1ea6fa858f3da8063e599d587538145c462aad2c3aa440467258ccea60a453b0050da5359750462ab4608dc055c68acb945581c7e9531550953f53694db51b55b95a89b3a2800a2bd6a7917825ac206c1452eb441d765e20047ccaa62ab2ca6b2b3ca1138107c944211089c2c70d9542550556752a66280a60da550 0x5bc3d05415c4b0f61930e55035e15f45a994df5023e2e29cb0016a0ac0476853ceb5363d78553945417090d530049d9e0538541ff10ba2148cf0201221f533d70ca402b07a29cac9a6eb022872ae98289802a14e54ab04086a7814ce29cb0016a0ac0476853ceb5f104c204508d447f8eaf1582a14e54351a6bd29b0e0fbac64 0x779bf2b01d18a722c86a210b1c5c13ea12a81eb1b2ac6c628c55f53954c2042f3212abca25bce9f10419e98a8545768571200081b505e037b15f15dab38966a562945c468b45aa9c0e0782986b02ac0cb202ab8aa7ac0015808ed0a79d8adb314575fb07182a1e629cb2b2c00090642bfead005e2c6b1702419ea1f57e854dc2) (l 0x5507c263748ef54014aa189fff4c560d8150b4f8665a539166c562d5a388c1221233c02120cf51228f4e19022aa6a9e2d4cae98280cfc0bf86204007c130060a9fa235da1429ef22953b164a9d4b20a6be98ac150b4f8467388d53e16408c42a590535f4c560a85a7fd41b5815eee2d4704150a82aa6aa0fbd8b362915ef5a96 0x90561539d4e859154e2554c060c553c3ff954b08588771abe9f0ce1c83a04707312e68007615354017820d8150b4faa6b8a024402a83ab7cb510b8140091aba7c140ef1501138d85a7c10255d44505d6c1c8a2f26c5048848a73450237274a900422a8eb7887aa18a0836844efbd6a9570025b4a9a88d33e0b2f2868029c1150 0xaaa7cb05ad50ae9c46a590003342e8a9aca49e45540593554218e15417770f72897733e83840ea9f0c856e17d033aa792985828229e03338aaa9828027c287bb1d5ec42ee7e81e7583d59d53c943052e886a52880ec86f361cc9502b0cc7269a074b282848f220cffa82854dacb85147dfb5a3942750454e6597941309ac6c72 0x2fa1b9ba0b340d15258e178823816a3605d1282a6af72efc12ee0e0473d01e4a617072085229e38581d55150eb233d9380d645060472275aa5786302a0fb88598481844aa027c6b7c4eb35a151c5544c01df00a648f85f4107a9e4a08bc2fa1b9ba0b340d2385e208e172898302a6c0ba2508e160755454d8782948cf1c833ea 0xa79a99c8b8b5a8dc2abe7a54ee40d26004040b6259cfd011998951b9eb1e95e580d04c040f293008e554ab53850eab2f104a94d8225b344a1171923d0b4d6c02c72a216047af0a652a060565ca866556c117919e4128942850494e7597d4e95a0166f508ac6c7a9256253a1432013cac8a0c08e44ea5ca2aaee180fbcd0a08bc 0x9045b7825ec08fc260c3e7ed28201b6aab2a10b30a12fe35fc4bd8ab3912d417c688328808994181aeb03ac90a299106810205e45c5ad6265221c416c57e8558de50f3069442f107a56285c20cd018472aaff91c559512cc240c2265013e35be2859ad0a8e2aa4fd409f89948820c5ad441f2e56aa56015fc5a41408f30533c 0xc6e37e9eb5043e06826020794980aaa91c5a9cda45d6a63883344a0ab2ab0a6212d5d98980486668f3ac50bb42853ee20181036a0bbd4b4d71dabd2a467956b1ade1b6e032ed6ac5bcdf3560976adfe5ac1408f048a692508886715a095636454b2752ac8b30ac90a893a5506705142a56654a45b715003d4531285035e91534 0x342e8ab2aa8aac2c606794a46d4b763728b0513163d15057298a62524f3a93be55dccb0404061fa02888abe0b2da9cd6385a816e0da455cca600a04cc88e919a1744a0afff15a25a82f1dac466c3919e261da72037e28512fe217ea23d8e21e503d40d3883d6afb2cc8acd018476aaff91c5615f552ade4b1c575114177c544a))
(n (l 0xb55b785c01a1405b0d72becae22cd88181a2811b82040ca9ea9d8361e44222ae919a476aaa2abfeac2a22af82be2b2daa8939ab5cb910182bffc56761417178560c08fc616d62a2414889f1ab01d635bd0f52ed51c546bb9fa07a95cc56815ad53d54abf8244af06e157b35ca23cc0d0a02aaa6214c08400c884455ba4131d23 0x3b969353e16955147d324264d1e2131e19fc30d913e8d2da92d4049238a4158b5a8d63953b54ef56c55ee58595d059a1669593944ae7d527520ca55ec4c3b4e406fa10b142d449101004c19017cc9023f210a61751244414889ff4b275df15bcd325d208daa602802568faa60a44a2b162b0e58dc0d58cc78cb88d59536b061d 0x2155ad4e32acc9a11e9f14092cd12bde8523609a056855a4598c4a39425d8d6c4af433ea2909a38c8434566cdfb899b15970c8e20ee7756914d8711de078d1aa6086a174132e89d15931c888530e9305a1a301e935e4da22ff715c123b9634aae37afea563c516b949ea2d67baafaa0cf919f242ad0abf2adeabbab12b4a2c34 0x2a8a44c8cfa899b1728ad986474010b0852344a093c156267d16f9acaca29b3ec02ce2ab6aad8b70aaa5264e45a98e1a1dcab8ab8ce7203c1be88658f940c2d8a643b04b71b46ae32acc9a3e285211e8434d5f824b344af7a69144cba274721a5571bcad78ad58ad38ad19b9f3d9411597f52b3e0f016a361dac1e67226d46fa 0x9a55c676014adb981592556953e1578516b629695586877ad28aad29dd451f46926481248e18c5a9144c9a3c4263c33f9dca782b64af7ac2eae8acd4acd294aa09804b85b911e7f1cda95341316d58650780b51b0e720df4d2a2e517464d4e43c4913c106faabbf38aadaab628cceaff9c87892277b23797861b2e9605e118ed 0x58454136d2295c3566269d70268d49e456fcdcfb2ab23a869b056eb6a990e81ed6f5b85552932722d34ab31c343bd56a6d4a695719d725078d22eac86a15bb002f44e9c570cc6ed8081b445ffc701238036997635b1213466815435bd07badc6d22b8cab3268f8a14847a10d357e092d7a0d2568d62ff5b95ef4d2acc6432ad4 0x6916f54192d7b20d1e7a815b829b0cd63814104e4ab9ab08b75237d42b76d0e3ac5fe4f291958641801ac31596f5439491f0c026dc0d6c6a87696d518d0e5321e6ac0369944d9812994357d0d02b2ca26bcfa04d596644d0433843185846c2b57e093ccb29a4ad1ac5fe8021610a468d412782ac4cfa2df35d5955367e7255cd 0x229564856031d49031d39018924cc30dd0eff363e2ac0e2789995400cfb5a099a19d402cc0724b40675a9d368af041d0a550108f1c370bd6d6b786a019d4aa0ee9c80e4600d81104d0a9a2523d7a14ea1124ba614f40265853aadd0b04e4332c3a395ad4cc503c69146a07b32bbe721e1489866f6083815c5766167255cd5845) (l 0x540e4601b626c08826a58a8b2044590025c92a2cc8e85010a43d3cacd3f59865827219961d1cad6a6629c8120c30b222d5200301400886fd7ba378415e4818e9c80c49266183bfc0e2789a15400cfb5a1dd1bc045005363c62d333a159834ea496e1f82489563565c53ea7a01df4d128654a826210c9fab4d28a485821a01039 0xd23a54021fc6a56935db57b4da1d22a0585b43e401201f2a63ada1d224801c2009013c0c0500d5f800f2ac3681d02958a81329c5185d9653b158847428046a14139711e2b4aab1e68859453372198f72820c6d3e4acca75008757624fcbfeb8cd15c777c0e0b51bc46cb1a2c6ea17ade03c22a6d69323782a895077426ece43 0x248209c116041071062e5b540d26737a9995ba15cf396a2124818e9c80c49266186e877f9b1f3628605cc29796808897056a906a556ad41a4113d1ca8150ff03939da7b721ccfe11aa39ab178a310a5b2d2aa4d0ec52f126739cc63b0ae587344c89dc95a7efcd105dfc49715128263918f48320900804dc9680881988dab2ea 0xaa10b83ce8bab004d11545d10f08783781c89536c4e7accc0087a0db53c1422d62be4ab1b87e574c30bd74bf1062d87bb06b68eab66aba21e0de0721544a8c036c4e7acdea562c82a723789bd0889c13d04a938a320e5a8084792e2986472a90e01a99696504a68b8a1e85adc8274f8edb10fd8b5ab54b75629712d895639413 0xd0e4d510f2a20d7d013f4f2ccc0087a2f41b6a198c147f570fea4520c36b5da842f09a89c30856b706b68eab9ea012581b6a112bbe277caed8aeb84e1abaca9dc26a095d890381b6a16ade88ed63958f17f3721b5a0bd6f01e05522a3784a826fc3bad503936c48829e5998010f45e836d43299220b52a0ef886975a9141ada3 0x65541325010bb9ea9a2e283c076235e319314dbf42b6415024aa9e6b452f95915411312a48ae8a9baa27002120720b230c0d0180015006d2a85140220732c07f3be070feb5a989050476b1f2960a09965c8120c30842335200300bd4221c5573d65800436d4f0508b58af92ac6e1fd75ed69c805eb780f02a8de22a254137e1d 0x92e25b2abc502175c95431db621fad6e0998be019855c050706d0af18260388e93e4261212c80a09882e712b66b3b28046c165655d10a02a8391804eca020327129d5ef919204b6909426264149aa2163b5ceca020500a4733182f38e584b37a11944e38261c55ac500a45e71ca396196aacc1995079c98087c07c444dc3fc4b 0x2842f23a8e49d942d51c91812e5599e8a0214872a8c009640216452cd6414de0441368422d4f4f2b34fd731a98639a754b358cd142bbe0705a8616f1212c80b21accaae3a1150ee8da3604413b28e48c0972accf45010a439a59959700efd3cacd3f59865827210d03a38e96a774088c5a667a29a442d9ab32b2e1c3f2096aac) (l 0x3008593b2826cc43441b7202818b15eb436e579c72acc6b0ff88732af057a1b4d7d013e882165108e52e6a3a28c546bfe2065ff49facc304aec49d82405b3131aca2b9966303a395980a0c47ba49410a9beb660e5598d53c2406ed4e48666de82c51ba836a073a64e8aa0383558692187c4300861b306cd599570fc76d887ec9 0x39473e25864c11310f14008cc1b352d55995c4b65541370fd725085c762c8a6faac6a4b20b54aa0e46013b28252f531a9860dace739a6713923205602c4403a60cc1101993af418043f861b66ae1fa673729309c956ad3aab1a9bea53203d6bd0096d212c80a6faae4ab1af05c8532acc4abd3bf43ba6c00ef9541486d1dad10 0x5542e929c418d40a097f1442b008db2a080a093aba8a0904ad88c77595b04340e0f827ed54e0184294da11aa77544c040ec93941344d58a4b22a8391804eca020e20678a0046cd5c3fa7571d4096d212af4808d73e20a436889bb5a208593b2ceea0226f599a0a0332e098038a0fbee953a9207208430c0d0180195006d061fe 0x629f008d09cf5608ab298272c3b00e47ca411ca80558f18c3e4994550af12cbcfb20132ed0e915013c10042552034caa016808874163c5042e10c0c000cd0011b5589959755afcfe56e149a560952c387e0d6e5c020939501550d60ac3298becd2826a9ae557e5085d96510b1aa61afc87a17e0c453c0c13d28cc1103921b52e 0x8d390880dfa240531640088f163e50c03027b5501c1aac3686922e952c6258c3e9a29454dac2346bd9550c9ceab204ebacc4eca1a050ec13aa7c118022d40c558a9002809d3598dbd14c920b223c50391f2a78180001402ac368692187d4e21ca46a44c764a4aa16caa9f01d8582bc8e42df5f103a695ce883c3fea0d20315 0x13b62981a23c58f95264f2a3000028004be5586d0d2430fa85b2aa556e6f4271c25aa6450000a38cc0a3618aea494d1215e258ec2f3c021fcadc2974a846cd0f3fd49a560964e5405542c2aa58ac1652570fe5353680626636aae72a2532160a1a1f02bde8b7c25dde40e0a71c821ca1d3e211aa745f1bfea398187a1863e41f 0xcffbaca0a2d3cbf03308209786657cc418ec7514e210412f59be3e59ced3db971442b2f3cfc538bfcadfaac6b5f820939501587d5d152e94c5f3f94c36e149a550930ac941354b87e001c25a89452264858061875368199ed67c5011b403829c4654800604396765b8234d48d41427541d18241e0c044eaffa8180a1b4120210 0xfea416cc1b95c0c1358936acbaa04a2963955333aa65806ba53114723b6b3da80876d4020067158d695289df33feeb2804afdad3db97147454ba546be3e59ccafb9955088e960eda8e49ed5d451d87878086afd01550c3ea09aa42339d4c5f1c071008100e9822022a16caa82476004200710444b0088ec50b65571ae714277c) (l 0x2c12bb127609196cc665850cccc6395874301418263080a63ada1d224801c2009013c0c0001e3692e010b92aca60688f542159e95402ac3490c3fad621d98b7d0500e9a566006c40d2ab552005013a6da0532482c81a09e060125402ac368bc28c3e89a872c00242808d5ac4c328ec46fd9856aff3c558ab36a61d25842e62f9 0xfcacd6a3529976091959c1603598077de3869998746593908c0080ace2cc1caa64209d490039e9e2554901bb5a129c94d01985336f41628f542150398caf8d40025f2ac3490c3e219f02c15e47210d3e20749d13908aff86c47c0234273d580a609cb2741a04920a80558498c3ef1d66a180485011a846bc2b58a62d96546fcf 0x11a8d6cc66585072b0e860013186c49002809db6d02981a1080d09e9460125402ac36830fb0cb58a842e3b002046abc29003882225806542d965088ec3e13ba08a56a9aa65941219d05d1cab9419d81c9cd78508dab76708212b5761535410ace739a6713923205602c4403a60cc1101993ae61844e21d05d1cab951b7a0c981 0x490a182be544ee582d34030438204ced9125119fb30581d4183be03ec380267405d9c13ce049686856d09d9e5b35cc5b56fb8a891074d88008d0563623713c2725494dc54d02405324c47ca691604f8bf1a80e0ea61a4861fac9413085c4f1842db2eaad2804d593429866dbae6bb53154701c4020400d3422032a16cb2866a 0x167d50087d2e0c260c5a1346aad4125b1a13de0177b1213d6d2b30146eaae59293c2dc51201914d05815023e53e94dc216b1ba9f5783a986d061f4394e6411ed364216d9755694e7504f34450a3311b7ac959856dd42177056005928eaaa6a8dc392a7853e2c941106a2e75ad14227dc51203493982aa4c56cabd5f6548b673b 0xe9418d88e75321052a4804f9a6814c0b11d8a3f508d4ea2789f97e3501c1aac36869297030f9e5b3aa21859b6e1e2df30d89546deb35669421778e1adf3317c1334a84581541147209b06bc58bfd99564149d53194bd55c8f28dc26ca70433042d89ef3ec0cd2c565d55a539d4fa5008e42e0c569490b7a0261cc8135a2d542 0xa43af4bc81d3e24e886c439e183e0f40235f238419cab3240533fa16132c80103b1abf1a1ae27c51813f2a80e0c12f9561b4187e5804aa11af4a09bce42efd4d0abd1afe3ba2a86d04fb9d15d7d013f56ab004413f281b7284042d8ad821a182ae425ad4e75001482e1634c8063bb0490b340b078d7fc4d124ec427148713ee 0x64882ab6aef2986016b90104543905242c440ef2cfca0202555e95d75e287c27740112d54d53bca191a0cc2ce72c1de51c93f2baea3b0f0f010d5fb20bf806aa11af4a4b25ad4721cea5512f4c01de59f96665110750ac3b0a09cc493b1290e21a36f58286752acf2a0238e9ae0ee8523608585827210d1c74cc29f09e500401) (l 0x1a36e588c09dc423de1b070953589fb26e8a1594e32eb759b5421770b643361ac44bc51da55354f84ee8040045f56d253a8ef2a60a09b65db578e1ac0adcbead106f73b2870f236a587c6a2de806dc09372441a5ca311de0a4f8161b4ee8680505ed439dda0aa52a083a8ee2a5caeda9241364b040003098392d16172f4a390e 0x12b0ca752d3568b77162353ad413984e1d42b022062f089de33b143582406d62091e56194801d4b4d62357814fb539a6713923205602c44006606662fb1009d4ea2e62229d592d4c367169aa083a898abbca9aa08bc5555cad05d1cad148cf4416833c936ab87ef9a90f64aaa9e218268dbd52a610660d0008bf2a0c99c04ea2 0xee020856610665f806766400e084550400ea2e6180445067905555ca866e1f80408d7e5a7542279dd4c1504ec959b564b502b7302aa9eb8297ea4b20e54721546cd4658255e25a09548ff85055ef8d11381e176cd34589cd47b0cb5da88d625569ab45b35e76a59421ecf0f5dd4a155e556f52591d6a390aa105a8cb04abc4b4 0x7f3de82708a4547154573c55de135a60b44a8251e57a1f200400431fc2eda00ac32a4ea750305a6a017715e306f7b621acc33c54385b104982a3aa09062d836a66025005479586549d4801d40c169a845355417470f2568ae1ffc658ac677c46af02d36b20a2682803951c8d03ed6f4108b9860110198c5ef100464821027a04 0x1dead829e2a812b92b042c60a36acaea21a36f632a90f04ad98b562d56a113c9ca8f1c44062c011728e004824fd24ad2aada781c3c935a151dc3f6e80a003e1a04ad492d65363d6ba5b316c65085c0ad8072d2cb6a118954c4504df2f1188502c6e2118d6e123608a29b040162e51ad649560d623558d4a155b516330382c5e 0x5515b594122cc050e35109e90ac701c455040030540a2c7a3c6e80a27a44da9c52b58a0000511a07dade8211730c02203318bc043c40a00d24103d21113d2c90420141813b8c2365df8008cc921442188550401730c0198e62c7839b2a864013f951f3c94aaa86e1fd40a4678049b90f2813dba4648978640333704027a43301 0xf4a5480420a18143163d095af169d5711c6200431fd39592133562d40e181b49ca4e1266ac5a963f6208122a3e90ae3c2016b28206c151354095c958c1657510d1b7781452e4a963b268aea2d6ea4679e4b316c659e15c3f9e9626578d5e550700c214009ec0a0cba280d0f04a8000aa3659e2a391374a4ac18b25ac1ab42a96 0x37b3c561acc314069ed164b2b5e27fc4bb8368f454e114ea8fac3ee09151f319460aef10354cd52a5201082860b596f6627462ceea4182428d1251d2ee8b704a177310852cb7454549b77556d655414f452c8e351240ab303218a6d932f42103529d61e5b2561f7dcd24ca590c902865a10a85a937e91ae2681a8852154a9486) (l 0x304e120a2ca8f9c6281c4f1186c8471306a3402208cd6d6800cc6859c563211064c19f48d0a542a8b22a56414b334c4018aa8a0a557c8270151d41c3d03d1538453aa3eb0fbcf0aa2bbbc40d49ad3354a961050c16b2e27462ceea8f2e65aca214855e87c840d52a50bb694ac20a1800223cc4e7c44338b1e020c7f77d5e30c8 0x3bd630a68a2b828f093eec1001f0b3b2d28a83a9c7270744b4a86ac4523b102014a532162d564d4138cbd2af3a837b78d295e9c28103f9170268832808f6cc1a12329a94ef11170c52cc1416127c340249d950c584c9c5893a2e30dd56b28aa52a976c250a7c52708d3a7092153d94340249d550b58088031952352162b52ccd 0x509ffcf8595c69f887332a36e63fc5581c430cc0b299f3f5cd16262ae1fbc694af36dde857a9574008fca543d95e81600cc12340bc93c5998f1457040190208a10a152b52aa74a8b02278b96c427aaca2a46201eacb352d4d310992a09c850e58cc5481c029309c07018aaf08bf93cc40284c593c283c7bf918a0948a77a1baa 0x2ae68dba70a4f0f02306201100822c7a54043c4a1d53957995315233c9f731fc1bd862a5e2a8aec20611821041ac404fa601d78088440209cabb02cbe62d4314b42ad6a54a9a68ea13ff7b00478fe45c0b2d89a01aa230220100d1b33d3628f188a7046c32ac7f964188252cf0014a06a8440209ca8a176f85a1581503d4d347 0x98ab87eb982031feb947e0037e162459815d81667316a18a7f12d6a54acfa8ea210a2701c0629b8f051e127cb83b0143efa90a1b3d0dd9170268842a00231b31384cf12450a36a2b98601d78008440209caaf89a1fdb04fbe7c142edf007a9a68cc72cc634fd637f1302b3e27d475108531d5de6cc08e14320c4006aca588733 0x50d92a3d0dd9170268842a00231b31384cf12450a36a2ba347a09228382708428065b55afcc35f1343e7b2cbc0c52a8b79760460835880946898a63d669463208c6aab5f81c430cc116262b26aae6081c3f42140e531d5926ccbc847f901061a3c3d941241a34230b100e56488428e841d65b5a1d56bfbc93cc780710c330458 0x429eab920339e9004421636573d548764db2e531c8e6a332cc583d6d2583942b77bd44252cde185d68594c7236aa515a2d67352bd4a66e0b359c95250ae49b2198832088690ea2e74528883512628ae96850083a2d2560d69ad4878ad4433b29b6e61089da3008272943d4c87a8964284289c07018a6e3c147849f2e0ec050f8 0x878d44f1a4a2aeb6e29d4144eddd259e6e0d44e4a620288cd169cab1ea0ba40149f74d502a96854fd654546dd835a55688232af02d48a093cfeaf52c5eb6029b6e842a12af22c18af5a88c34819b06b8c10853d12c5cbc65562d584d4802e6598e6a919a67e1e34a57b3aaa62c56a0015c0e484d68b54d902830f2a5e1b8200b) (l 0xdc1eaa9ca804b4b011428e0ba4015275641162bd4b2a2a32af02d48a037900b7153a57bd5cf58396365de11b82c5403b9407c35164b2710057798c1662d0ae238100889522cee689dd81673029752ab26aaeeac1acfaba61d42c540b53c04fb8e8a214c7fa68582bd5a2c2cd0c246a72c58a80282e92754e54801d4b7166642 0x5aed58a536de655089edb5b456d8518c13a09358451259cca729ace86ad43e30c92304d4a232a330721f8000f7ac1cae2a93ea882b14b37282972aabbc27606e2d853d5669527131492ad5ca632e0aaaaec014bb784c809e50cc0962b4522f5229cdc2d0a7aa8e800944298fe5829f82cd4e5ddd0a230a27322a6a2a18086d33 0x8cad04545a46ab1201800a081a4ad06589d7064b6f45304153883da5783400e3d05cc7606c7ab03366d90b1ecc0040041ed2e0bb203880939378306d721a6a803feae428bd770aa173b039e6c0c01a65162d1ca3c036291e6c0844a73a07144800a01c1a04ef808900b9e6a9100a2b358b67280dec2ac5fea528eeb9ba9e5514 0xca4f56698b1e26bc8d6b7013f851b828029b015e55104486b01a4e9444d894e4bab7d451982efbcc120bc24ca4b29caeb9ca9d0aaa81494561955cc58f1ccf2013b191ed556b1407d80de02002222a86ab0aa3b1487451666562962ff9c99b2137692d055b60d5947a804fd807103539a56bf84e404fe2cf62a99960e6c28604 0x17394aaa86c02928a8eeb0caae618123335458f3e95cb52d1603939a068b4392b4eaace4ad57e226ca1408cf410092d062a80e6d131cb1ed167f29cb6faa4729a9515f80481428a947451ed1c48c952c095aac030900c02f85b06310943012b481a0a0e238658648a61c41ed2bca7046781e836294b28a81c1dd5e82e691b6c9 0x54e1a940e1b454b11eabb0b0f7a85a58ab72e6038ec90117042115b4061320a436919610b9544dd300858d32a703da054e147e6d147751ea82a3434eec2838368061705d90b478aa0384dd217b7a14e07b54d117f1ed0debb2038371010cb421051d996f2a86d18034c826336a4c7b90ab5fd1ca61b0aa0a7ca52919ef56018b 0xc5eaaead86af6abdcb53a81804d66b55d95a396165008e42ab8145ebf1380e5cecb49815381c515adc3a5154028a92805ac501bdb454b11eabb0b0f7dcc9c12568e95390aa0184c95321486d02176010b015381c2569d859c9c1ce084db80c3a4ae42ad7e9ba65551adac56b54e945527a4a9283ff472919ea72dbea91a6ea76 0x98951550cd058e50082ab007f4a0c354cc70bc383a88007b0140d80b2348fc278d56f50dd65352a24e95f8038f413b4db231fd3a529a72d4a8810dafc01c20022f85090f572d09c788e1b9697007b0d0dc931ea3a18b509d7bc0245894caac58144f556c56214d347509ffbd88a2ab2b40abd8b17fc64b412a22ab1aaccaa8a) (l 0xb2406641a5dd466389e09200bd280402e245470a280de291d10f8b1f4ea8e843951358f153d5040a439a0aeaac5fe8aa9b5cccae5a844ea6abeaa8b2b20b46a84664545d45209d66a219ca7920d812e9ae5bbd6240e11a288bb7d0520f21fc9190a430963016898470bbca47554776b94b39a25304e931d2b92a8a2a26abaa82 0x55e541c0cca3a44c23858d94a44aea6d253085c02e6ac78a467805c4899d61454f5406fa7575acfd573969153f95c28168127ea8044408bb9d961042919b48e24368b4d91f51e540a99e8224a294c7920d82717a54336711bc53c908db149e5dd48346d2d9970480387e68a80c4f584153b8d5a04b34d785320292cd7ad994e6 0x56482aee2d22a21370094c57a4214b519da51e54fb5371452d877d8043672512543951458f161454f55d55521cfd568f1afaf495052b8badaf2b3912f53f14da2d8100372b4c82603e974033f3b0157812cd32d3e13512e81c5aea9ba76d6355add41c474b1544c23858d979414895d4da4a619ceb0c3c2177595795071391db 0x2b30a8018aef86879148abe0f10030012e20380c0a8103525e993beb9d5ab298b1e09d85a3085c5c046c7acfcac929a4b696f54126aa5e97900abb6659723452eea083629300e5148c956655a557a544963551d0872a26a52ad8caf8a860918513663f156e504a6055e0c948c184c2375027df4180813599d56dd73ac30f8657 0x1413bcd60a6d6dfa866e248220248a298d2aabd4b89800050080d3504ee20119948aad06f817362cc40849f01802a00c14be1b0e1888b08b0f5d296c8b53a5d500c7e82a238dcc06306361114e1ad88447bc240d72863b0a85b20181c0560dc88658e163c53552f40188e03a0acdce300dc88655a0483544df02a012b204b9a0 0x4f558854710003a0acdcdcd586552454697d4143e7e28289e1658500ae61802308d9009945318100746d1588547189db8a2b3738c1f1c32a922d34ad184650f87c0409eaa38159b9910a3d211091d4aa2c384833d4b2ad82812b204b9a02b30a80d0f229355a12b2910a2b04071e803253577cc8702ba8c5c4d6a10b82406f35 0x2cd56534c6629496153655cc300880cc000289e15024f21686dc2214fb48501402b30841501700600658556b5cc3000c5680808850003d211152a8b0e118b89ad6e059794c877716bc52d5e1e85aad742f81100535a14f14ce528c2a8cc2401a1964b0aee0303c8a4d54024aa221684acb632ddca003e05d0a20080dc87c14ce 0xe798f229555585202cf61d5b550912da99e81ffe680171225a55cfca36ca51b79762c0c7062c3ca610b977b1e82a056018b068b5d58a55a5c02cb2cc0b3a05e24ea600d81501700636aad628c66438eab51a36a0378b865551d50496b334609e2702296256000ac739525510b2aa8dade4083141708519154591ca88cacfa880))
(n (l 0xc963b5507dc2547159651d556e3228424b41b017006190ed5a49d6da30ea2b054314a1a2955558130028e2ff88343c8a5555604c6d979a307300540ac0b8030c87b55475540c5e382a10bb3ea09669a35d0813512e8240a6f0287031e9aab0ea31108467805dbab12137564e3b5af57d31b1ca1324cf249d48cff114824050c3 0x18b53b0eb356c6a96bf2a5ec72cc6e7a9b4a098a7b295e49deea19d092653d48748a8b536a51002a5075fb30c097a986c81e2a51a0e9b996bb43aa9429b0a09e651d5c8877f1b8c812eadd8480662f495076625cc6c78a770202d6e050ea9095700034225ac629cc1203fdb8c680b607554d556e0841b02a18750c5e70bd8a5a 0xda3de32c08d34ab40d4004b870c004b8053256ab901415c363ca64bcab9b3e8384caa0f11158a8d62c88570002d8b831102c382762db2f8cac1e9f084e80f3de768658118814d2880971556707532339cc02b830590015ba306f4882bd2f203c67d20a8384ccb32a83ae8e03a6e637260ca1fa194db708e6c54cbb61657502b0 0xc15b00b841b18abd2f203be1d287536ddbb56e17ee14691c0a0ae351cce86e637260cdb524ef8510ea4a3562b4cb29a0609ec40211cdab850900588355bda06ca952558a02339a05b2c1d20ac5e5287db653794b639035749645564159759c54b6180367d03c0e0c525a800300480b20ac88b103c6560a81c213a43881e36cb 0x3329f25a95245450486eeae5f181b0d5838403c6e157a768f7821d0e9c5bc811cdca333d39a929c8381c2ca59d9244aa173c2940172889772ded5902da6097c4ff66d28cb3aab0c3a1285e804b900dc1244aa16db296cf2462c383a83058da86675b089dce32e81727553d011575d5454bd544505f7073b04ceb9023000572a0 0x2ee8a79722030050014bd415d9fe644060282000471f5537978357aa0be6c1ba54a0492800b680918d5ca795681a8d0e2006037942318bcf40a0842470de5e0a0bf91f341981026255cc427a09251e90883797822c3d5eb6e2cb6a0573829b0eaeb8e6b023e97a02c0b809ab9918cce69e9d3ca1015670753273a294726db844 0x9e50e2606b66a26c524945e2428b6dab2d18712be0c98f88810273050014bd6ee5ab204ce13ce0c15b088d628a7e510b874e38ff222372a5b5c127f60bad4505732a380007408e6e6faa9bca91af06af5417c57d941ef7aa3eab002c6595729e5080180d44e7c1924a017f97c28878282fb74bef3234194de502b40c2e1b0f3c 0x716e34d00c10e099b5b20b632ea8cf8ac83a0caa54215922eb47aaa7eeca83bea1eac67959d56816785e584b2a7524efe5ecd94a51943f3aacd48385e288e582a4aac1c00180248592d422295a9c628128d64b29dbeb2f2815827e19094321b09994e33080b015f8fa53ea8f20605b7d322b74b3c2bb9560371db02e423ad572) (l 0x54db73d0dea82bb450a0c0234ab0ce59c26f94d81e81410e48e1c2a82f9b0e530a2de444a0cd1ce52d95e07c20c8d837aa396f0a120f6885296ca78162fe862fa48848d86607aa160fa542a952559532339cc53fa8d528d8e5d0cdb7575eb75ecb58a04bb30a852d9c39558e50e032ae8747aeac98b536afe6c72e87056f196e 0x1e12b460e0857faf85ea544bd12592cd02c06871e348b77b12c42db78a4c003282962a048c0f396eb644d0d5d7032eb054c251206951f0241ce5675000c0123ac90b25ab9006854205763d02f1bc56f5667588d06420dbd55901322a131e6c396119e002a61a8048cc1f0241ce59e14e33080b06602bf1f4a854d254c9cca366 0xa2a9cb18a93fee2a94683a5e2aed5dccba4a4aefa8dc9834a9653b8d6625af55a959f150ed8e6e50fac686aba4a0a2d4256ad2ad12a1902b40c06f6c142173954130016c1524f02538fe542e8ab10de85965142e107100422e6182a35110b40d451ea71afc4c36da806cb508e7555a5216ac7ab32acead6c28d9f568541e00c 0xf656ca467800c886a1ef5a95596fd0e815088473ba8255d79bd56a7a8cc87b35406fbb15f159296cc52ccd301fea9099adb8880a514951982164826957701805f4a013651106a2675b5d6ff50009e2de4997503060cb711810a6996f716f3292a03fc26a5414c299a908e2304eaac3505c53f80970c091b251c75c0e5001f707 0x72328455406004f61e953cc903312833474969e16c3ed0cc6205604150b1d3173a954441a89bd42251b24ba19b6f3fa0ceb659e555d7233dd3537057a0b94b8a954d46dc2654fb4852220281081809951e9088ad94587568170060300503d226d132a2115a52aa3c23e503c1088e2d2aab4b80034c40108b9860110b4062f20d 0xab45859acea3314a4d2aa3aae6180440000cded5050d2ad12a257d3b206827a2df615067bd6ca58f043286497910691ab42a0a15406013d2e4a85661000034350f7ad4aaaa03009e972542b3087182c0b0cb3a48b240cc1f0241d259f144f59210ac7c248852d128cc58d18082a1610c5d3173a954441a828cc36754db79fd06 0xb526a5b0182390672d80e6c1da8a33f8dc84c580c6f8ada02c080b02a6550153061f0b909a5ab40280cb91663502b7155ae54b0b53b8ca291f02f2600400b80308cf4b566b42a3ad4e22cc06cc177ca63183fe09842ed1aa44801524f0353c800aa9008b0a233081a406d5224cea806895020952649573598850cb5430918807 0x1b00a34c3803cadf91b832d02cdf56105b01b02028aa482ae618123be156e09597036f88064b3a82c362ca602100a4fb02e119e142146e053602bc51982ef1e94b8b19281408b8ab3a063ad1406f39952d501966ac96a09ad4e952be4b38296ff0583e9532d4c2980604812cdf1398a4d45d16c0608e419cb603982cdf139899) (l 0x32a7caccab36ae32946aef5dccba4a8a37260ca1f00b89135aae6180163a0e0709395f41486192a0a5c1c5d2ca42650fb36ad12b8cae3addea017c18f48b3d8e8e2c3a58a972ca60379ceb822826d3502b5a9c1300967e5ad15637515a7558a5aa010055021fec8f2b44af4156c6e3f60b1e0b1f050691e07b4bba885c8759d0 0x1ca60fa591491521141578dad03287c5e0259a6f1af2810be058e3ccb858b34336ca850709849ab27294866159b57195c75a9936ad4ebef018120b78e32dd0ad52ad47d06129454183d87d0471385f400b1c1c1f411cf110709849cb28adb8a99bca290167b32ae3a9b0fef0a6336acc2919e3702b7659c065260d8acea84d4a 0x32cd1309354a454ca9d46e0bea385ba16a3e8148611778d267513030949cb28adb8a99bca2901679cea531c7500b890cbaab8ee32a58a09068311f12980de240964f6aa83763728f356e3d96332a01a94c80e6b554129266162a5d482322e033e9c288050118a8cc261dc54126a66555256b11816c238338357b997478546e4c 0x13170f107ed62829b015e03211105016189b4a5aefeb9423ca0c04ac02ad19d500bb4542b71b849ce6acb3e0ca982da0b782ad4f51a5ca037c9ca09ad956375968054bd5a95088652274a826022806ac1a404ba70de62212d55555d213699a5108f8a806a1158dd556a152e504a26cf566555a338a012da0a015c806a13012cd 0x4a0059e0d8cd2906211f60809d80c1d20ca99a426aff8509967c195305b4156a72e3605963106e0303a4525845db32a6127f592192198300c837002d937cd6240cc55948a50683e0481c09f544d42a1c4579717004974016ab2c487b562c53cc5419f351796de3248804daacd2de627ec4ba028ab2d70a28ace9235527fe7417 0xbaab5213c4cca8de8c408fb059634501ea302864940201f359d80d0e07665c7d910121b8ad9a50290a871b1eb60f34516043e6a0b4d4025dd416189b4a5aadc12b4795f2566d59d50c0a5adf6ab704add554f15481bd188940202762a03a1222a8042a2cf6a93fe419eebb37d8f92c2646782cf282f521d553109e2b490de95e 0x8bcdb66aa8a824305fca76313060e90ec504c0759f942c53cad9831402e30543f68ee7b052d2ec924e50a97296a8e2ab4aa9284805ae008549b0554567c060bf57e3a5d5ab53ad41301960a52e56287ec550b14eab460b53702a4cc9bcba8b93816b95950cbc6890a8a8f2a1e5c8d99c14b04acf854143000aa752fb5c0cb47a 0x6abaee8942ee626cb042c442e5e26dd3254490d8829642c00b732a07ebeaaf6b40a8b0e77ac20b072cf2b72a814a0b6c49b46a04aa1fbf0b431574b07abc60d56816f248929916e64457c55e96c7510b8c080fda3b9ec14b4bb2493942a5ca6aa3ca1215c555142a40b5ca9a9d8c4c1302160c50b14fab860d553155b54e5324) (l 0x3a094c87f29369e1717e55f15c39f041c1cab02c1aab2af75869e467c22aaffc1eaa0bde4b292ca2b3d2d90a0379e0a9aa814af984163259556e651882605aee6942e7c49b297336ee854d8dc05c8d44dff936edc24c955150918a012ab2aaaaaba9009f0b986028a6ca6a2dcd714e0108ae9929c7042aa2a12053daacaaaab8 0x54ab575c805aaa1009353d51e5eccae0467c2e6181375dc1173b700816fa09509029ed5854dd77442a9dc0205be825602d1250506c592a5eec4bf40fd5f54dd77442a9dc0205be825602d12436266570ec952f7625f93ff00a95c2e6e113d7e55f145870c8842c544bf1ab8b1b0820551854f9d23e7002b60a88ac806aa83142 0x7c83162ff92b501d5f553d67c06004a3cb00aa4ab4aafc6be00d8a910628aa32fcabe28a9f3e8ba02853dc39f1d9ac0a5d0c6c7f75869f002acaa467d16bb9a50b9f126ebbba1536370172351136e426cb2a92aaeaab2b8082a429bcfda3b9d39411ed57553549c42abc0907a04856162ff4cd5fb42aace315556d85cfc12294 0x526b69cbc5fee30207660c0ae3548224932a74c0146652e034270104c8b85143357b8078b9731a0c1d2650a999b8bec9127548560f5361e6245d2caba9a082c2a0a852a25020b02ae6c51231008b0b35d177f4a928609f1024079886f8055a041900c1cad0aefea7c4a928a8f10de886d5552e8e0b1615568352aaadb3dac343 0xd927a57aa31ac582e36341b94c2bd518ed84db7b8be7612756d1ab4101d834aa9bad06a293c20b09ab2a200f1558558a1b0eb98509235d5653554d4306fe822d028094427620f56c5412d12805de8b7aa9e2a9b2dd0b3da824e9aaa70a0102d603092c22b2b2dcea3904c0c50890d09aa4932b809c04db2ebcbd80247981220f 0x831173eed28352376603b8c5b0a828803c562ffdf56fc82a43ca9401a25ac16783624ea10584c401e2af1c188b9f76941aa82e100ae7b0798122454bba81af38c0800b6c952b4aa17ed39798540049d225a82f8d137555d41603084d53558558a24ca8fac20ab6150510078ab8be4da937b31dc795bf2941bea05ce0901002a4 0x981eb4d286408c6614528d98bf02f453b09554279bc84757adeabb427a974f369e62a9795de53195a1544cee4ca2b26a080cb37b2ead92a05cfa8d34753a64f89616e9504ca304c457356d43001ca79a9255e52d8faab64ad7aba4380b12d0cb4c286400c26125208f2b7e52837d465a05b60d89a2fb0c50f3024420aaca8e7b 0x7cec2caa09c1d4234dab8bf66a826082c6ea1912b528c33218554b33da4a0280cdcaab2a27fc4bba23b2eae15263abcba999ef6cfc52d235156684d4a32cde5146e16d48983405ce8add635da95e282c4e52a82f36b1e484a0f0ab76adcaab2bad22d81eeda2cb37575c625ecb2b2caab54ae46ae28603d14ec2c8a01c194120) (l 0x586ca8c01970885d7cf12866a15aac6b9bd5a37e3116458514b340a2c00cb4a180f556c945c3c0b54ac28b17fe8728a37134a0698e2795a315bb508831055b8dc02ef0abb1da8dc02ef118141e818a6a8ab73d5b26e0d07c225e16031510b975b093e922bb005d64e940f58514bedb2ff2d2a1080817efb5016554ab99660157 0xd80c4a3145c04438d1a728b020f5659caeab6a44c5c04838c62428aaea8603d541275cf0754212caad12d8684a4cc2986a2fff453b06c8012270ca298695c72ce5750abb05259fa22703cc34d9113049cee4d82b2aa080cb37abab3ea34d1d4e981830756c95b55a314e01eab2d2dd6a4ffa8607ec922a3ca6e2ae59baadd2ca 0x206d97a370100103c8a3725957605d9d15ba60ad5aa7aadbad68a015cf09560d4587c4d675c255b650c9c027fc4208acb8b76a826092d16b4ea86485d5c5f14c30a6998ed418cec0a0b55acb6a09822b4e286410ca616500acca61371bc20684f2c3416031510b88c60148c5783498165d8c76a17007dc38edf2f85165a58bfd 0xc1ac110abf61c009d082a176f40ab722daa8d65403e02eeba02853c39d8595f30022dac385fecea53552a06b56a75ab1417990f70a8b2a976b19478007fa2286c346552b28897da2cee188412323264e2b01a8c88fd0a5f2080a999abfe19008240255a8045c36ca9d2807a6306acbae04adb29c00494124ff83aa68aa280b2c 0xd2e010290b681399b80a6dbdc2a29033c221905e61680d6e1dc4a416b15ba5f655941f131c7000f2e8161a8e4420f0561b1b5018680bbf81d4651783c0a3d5be518c02aa1ab7aa2e22ef62eeec81bd216504747a85c20cc871919320842da5e088a2ee61f12a03dd038a2942bfa25bb4171a56b96a85a8d6ad570c13088a62c4 0xb8aabc2c1aa00053ca11a2ba436fc4379dcea2c3cd8814118f70a8a3e6930ad4f732b7ead8a987f401e3b6b052aeaae1280014f283b4a0148d5c8a152305158ebcd7cc2f167014bc385459ad53dd376a0bdcbc22f0644f77530e0f8982026a28564e0850002dae4dc453283216959d95d20c8ad9050031903c207103c0198eaa 0x62ae2a84651526517ab386212f4e7a140642b2c5e8c7964513e4c51b2577574300d179f3baae514c56f5698027225419e094847e18af73225fa0d0a83c2f366f5783728e82c67d600ff4f5604a2eecbd52f2ec8969152f263abd14d8d5b1c12940ae053a0b782978f3271c2da681840ec7277555005c6d950f7ccdc348c2200f 0x70545ff3dae15c28a2b4c0bfcd8ab150cc4ac55fb0e7b08e84dbac1ca6516e57483e22f666c5c1340b06456c8280180cc8956971481485b40678c5c5570cdb71c9048cf00fd4952cd6975b9d516d8d8f79a159e7b8e82f5815962f5e457603ee3403c3cb12137aa0f200ba87755ca298adead3004e44a833e66a802e36ca87bd) (l 0x745da8a81807b835615505fe03fe0c55e14bdb85d715b6367ef1505b68bec53ca14fac68b04acf6ae91ca37aa9fa7154db76e9600428a2b5d062de2ba02853f0adc5514c3291a8bfc57385718d6f05f600f6a52b02ace2d2ab0324e56be374b09ad94ae6a44b15be23fd4a515b60d7d6e690081c169884f1f159a9ba596b15ae 0x8e87049026627450fd1483c9984d139abb8000b8adf0a6507e1c4b2972b78a9f2728eeaa5cade2ad28ef51902da4b95bc52f7ec2d2f01f8aa7bc003fc5c45eec01cdb20b6376bf3372410a2bac8c6c20fa5952e56f171940b215fcd25100fc02f82b8aae12b88ae90e01474cacbc857385718d6f05a6213e8044519c505ee4fd 0x22c45ded9443d0369afe2d6a5f3c2c0de5c5a68ece1250cc2d5bdd1a0be94226505a01fff00be5a14f2f8e2f09c036fbe01082f86853c9cf5ad4c45501606f134424a19847d20b4b50e279881f8df00c645ceca2c0de1980f811990f61828735451f0405607e37cc8b01a63786602a1b6f52aa46a2ffa694325bad36a89408ba 0x581f80f0b25852ce10c2fa190793282c1b94301ac04d8b02a06f0cc0b4dc199d6aae4a9b6eb42d441b0deaa9cb0b290c6f965ad4e58596a2144705560ae278b48616f052193dacfcaa108637cbc1a54d0cde896a728bc7b0651e070880ff2fa63781a134376b09290ce0d2a69421a09dd54e5467645f824ca0fc78007f919e9c 0x7d7235b075306a1e3cc713406b30d5a06a66326535d415ceca68222c42001cd5a914cc004e803a8ae2d2e0f0061648e81980080c0780c1c2b0c81f919badd5cc42d2ad5361e6d53e2a841d90cce091c99a0005d06a666f00c0ddb4bb82e8557fcd2d5d52cefa5bed5d453283f178207c2203fc51f2f00c0c2bbd901500de8421 0xa245f6c1078b8a8c70ca0a207f1e0b453f2885ca813c56940af0a9937bb94ae0309b1115e0a3e639c8a8270ec1475a94b519006f40c0c540de1aa93405c310211a243228c4145683207840e20780316970f805234b4d16118b516081f84641beccccc8715e60ccbc250233e1751a8fc2dcaa2d2f0530370cadf8b78adb4aaff9 0xd6a215c0613621085aa7350c8fab1e103880a49a03f561058207e46797e717e353491bfe2b3788969a02e374a87baa0a2d2175bc167c550936a8215bd51813e4a6631653a00ea5a7c57dbca018048fc5e03c6c0fff20cf29784a05d06a3f0abb2abfea6a9782fbe357c57b89cfa90620581504d1d9b76b092828ca9c12428321 0x94f23e22ffe15be385cbfda087ae830f4f560655f1be544b9d82c28355b16175b3954e57d56a42788c40de9bb5ecc835a16860b02a01faa882d2f05247e185af990a9f167e58b0a13d2ebe17f74da95340cba7aaa0a9a098ece5f201f6c487a9ca5fcc197824ca0fc5e0f000ff17170c8bf78605040bf58a81e740af0a993784) (l 0x9450638f2ad0486ad0b5ad1a154087cafa0517f0f2ac50dcf3d5ad1a153590603f142a416b2b52f15b7702053aa0928aa51cad42a065d95eb15f2a23e03057f822dd0035df2ab14ca07e219054835d2846e72d40a49230491438cfa8fa902285c35078e7ae6085a10531c128f12d6ea814c8c0e356c1b96ad4230064ed6b65ae 0xe7a9834cab6e50f81df25a84754487f9f8a1501859234d1978b99ac62ff00ea890e342a2c1cc609ef92d6283f8128f2aee79ea60d3250f9583f142a416878656a5e2ac5b775554086c6517e31184f81e35b4d52b170bff052c04f080780b3b4180759cb262c96a11cad42a065d95c8c4257cb752e669926ddc20b0302b7640de 0x5e0fc62369f0030f524fc14b002df0804f6893164b5f8c23a1d048a754c0162bbf91a1c685437798c398161697564024801279d8d5dd9c3a8bbece593164b57082c0c0add9037a51418e09479546ad0b518183287d5005c6fd48343df3354ac532077b7c0dd69095be006cd5438d0a8b0731827be4b53554608a0fe04a3cabb9 0xd6a9817522af42818ebc25c02779813035c5de619455ee054b8d537717237410b0f490b6aadacb5e2846bd5745733bf1644536dcbf560ac59207fdd2b76a8e4b3212301e9f95b0709060c450cd7e71601898a75117272da0aa9608304d92228deb201b863577670ea2ef92d65d46aa22d58342d0c4e4182c3016181ce35d6243 0xe4e5c0d4c5573d09473d64cf1045f8c4eff1334048c1e7a1c162618d0fa90239ea965549e65107f23060f329e88e95404cb7e8756adc4aaeb9e7177d82ac7adf8b222c00a4db84751a820419e4f5b700014a56aa647b20aee2824ba0d41954f5af0af44d9facea0f1784caa0cfe159ebcd4680d060776fe15bf6380c3c5d28d0 0xc0fbb41989f07e0f18a83846ec8bbc4019934e6102644a01a1c28058606d68a8e4ae8593d64e5c8e920003f0ac2828d8d424a0aa3d6a1510160ffe799412fc23fc3d0014f53ccbe11fe14ebd0119f0632678822fe4f5b45406710816290af329e88e95404cb783cc88aebbccaff23a550102cf188c27c169fe0a59c20c8421e4 0x71154556b81d04013ab9eb1e761a7c5806265015a6b91af0b884e5aa4682e02cc717015afd5d3536dd80504c04a69305492d968db0304e7087313d479ab2b97a80c84d56530142e344061a61f51a8e8200d4f4620781626dbba030464295aa814825211f252b1495a5079a61884772314f32baab1f2c20ae82b554585b207128 0x563c5061a40265222a0d030f5b846f74b1cc17de811af518546ca4169b4ca2b3b5a88cf830a91c750b1dc4388b662a1ee196495d3c1d5c45028212a42ba9c451ad502270305e5113a5e68a816e1164a1a0c81ff170187148263b8a20ffd07fd4f36689422ef5656a55575d5a56414654833b559741a8f9da08fd4bcaba060acc) (l 0xc19a2c522b87ab887a55d14d7ad20a4560c458d20a91e250b1e515b4d458d8ae030548731e95ed09ea233dc4388b662a1eee98408b81149215d04088b02f058d8ae030f4117018b938236b8b56e1cc286b22278b8ad45405112dc4520ecc54a087b8a6131dc5107fca21c162e3077c607d5292964860c1cf51e2e1eb882b887a 0xe0508298e0d5bf88a1b9a04b05acc55b77ae5559543fc4a622a6ba06368ed60d58397e3a055833095815163e283e22ca1f050052ec5419c3f58083b0a71a994a20164b841e40ca0fa77155657c54dd400fae4548c2a8c53f8aedac80b432c24a60ed2f2daea2f13d5c60e64580c9dc78540a5a6a31d300b80b1565cb1c60c1b8 0x210b2d1105e31204f1bab16a6b2a00c9a93cf21c56be0158993429ad0a78b27167e491935359214a905b4cc3d840e27cc6e2955204acd6612ca2ae32b84fd9acab2a290fbe4e5250011418e75c8c0166dad7ecf034852f80a328a0c6abf8ec1b9a9cb91204a6aa540e2ab70f5d2983f0b231abe0c7c407985b74531ca216662 0x789022ba945552387501ac5de01ecd50370ee429075eabe5382c8a2bdc4e7a7015dedd91778688e63c5c950211260c8cc1a33158c8ad380e12ee1e50fa72558242cadd70ac4fe18e622b1dafc600254552bae55ee740b616bf538d5484416385408d3ab16a491935279e43a90c9a589492326a812905b4cc3d840e042bf9f003 0xf4a621ec480a10b895b2c5f16415fa079d7ab542c5dff4196394ab4a826315a4020700aa4da50ac1646357d51573145978204c92af8bc52639f40f31abfa0cb1ca5361d50392a87bc60c5557c1aea3f5849685560de15287c09708bcea01ed5e557d55d56156b25419c3359a884e3552a4602f95095cc024328ab8b4610d1daa 0xd28ac7a8fa98f5309e279cc258115b555c2940a5902776d4d6f73172450b1d7a512b90170656580efb94a6c3fd073d550b177807155e35324a0c7c6b79aebee1d01cd6957315ca57b9748040e611d26aa9aaf62405085c4ae8240c5c2cec2cdcd52832b01be8107d4a8a82fb6d298f5064e357d027165e16661f5dbe498b4caa 0x38747d74bc6a649418f8d6fb2861ad64638e9a9d1f2b1523cea01edc0394a48fbdcb0f287d39aa2cadd71fc31cf8d7007e704c785633700c9883ec2adb8b31b45d7ab61a829b8656d253194207b7578d5160c31889f5355c4185f1adf1e283170b370b3b032b01bed52985b1adf4a2b187b01b6dc418571853468065e02bd1cd 0x8e6ab68af60c378d9f247e4f574f0c5901401b94c5167e8d0cfa840809d891f218e6a81422927a8bc9016a856953c2ac2a883e61ac151d1a14822a8f7590add6bd9b94a6c3986757eb202af2bd841aedcd5af803a8b9e56488b22ad30bf7233ff1457081ebc50eef541a2c011cc03c2ea03bc7023155b77691298a61acf5d646))
(n (l 0x2c3a02eace12bae0cdc2d1c3f1e00a5fb52f13106263d01901360ab8400002ee325168600c4652a529e5b83e9582ac8afd7262e480e54066e0651781f0eba96c2b03f19640ccc6f0cc346297632b10bd9552017694a388baca2e2045cb000dc17fa98a431ee718c19486298ae6a858e61dc4879873069f1a059f99f574570c21 0xd81ed05f5698689434caa00de12905717a287cb6430a7d29e28699f56984b1dd546fdf5540c52d918e860b06e280822598af02b4452ca336dcf368cf3500e0b5b8c93cf54a36ddc92f1958bbef6534b7cd6b451cd06723f19645614852d821833b1781f10a1dc546fc2c0dc0d5009b2a0661a2d19463177d593395082d2d46a8 0x2e05b4c344731c20e085adb643aca5b05ab995401bc2520ac3bba185287c434890b4f000a7d28447311edb3ea9c1a60f82588eeddd516a63cd622d6b77d54021135d5662bc0ad16c9466dbb467300053b8faa825eb5ec838b2a518169e9fd0328330600b232e2a5bf15a210facca118eb4e1f900d2817404106ad6eb8532a491 0xe2a4b70732834a915c77dd54356e026540bb9441f74b4e0c9c20b49001432732624848831280d1f45109e808ae43b8b328c0efaabd6ac9a06626ca81f40993b0c222ea2a504c280688d3af066d2b40c8de043c99cc3d019317d66568c1cb8ca807f924bac5403f0883446de3ad382502e906ad6ebb6af684914958c116c0b1b0 0x502d7d34ac28069162c280680183ee38058546fc5ac47dd842a01aa20c19fb301e1f6a019bbe639c8181a844540de0f5bb092183005925a9e77f2c5de5e12841eb5ca8e4220b0b2c04d9e88a823036dc5a612a81df4b592a3fb1c9c03fc7d41228f9eaa01c1ab719279fab6ee01c46b662a0df08a9475b2925c351a4dc2a7306 0xc0b1712cc0af6a96c2b12ba843eecaa96bcc22f450fb1010cc24281b9712cc0ad0a91481819a44223daa167b4874d4a46983e0963bebaea46fdb55439842699b01ed5d00560b6284a855bd74f1434d0a98bf2427b540ad222d274d4a48d8d307c3bea8df9e0310630fe92d4c3da2f4798a5c5dee9290dd241b395e25bf94db7b 0x712ba48c24870a0180dc659da154684501a3488111624b5e2102cf4a459357b56fe5550e802cf5a171e52e9060036250b84c0718c694143ea62503432848ce59a001fa78611a157b540ad23812ef45a16f35ac946e02cbf96360b633a4a4306125a9e6941d0007177a37e621cf98caa0f5ae55a636aa871127d81842d00a5a96 0xa59e0284a4562c5828122312682105a988f5068579a7f40ca0ce0b5cbd4e8033b77406963116168e1f8bc1e0178f20dba81fe0c06e0069c12832ce0d20f5ae55e25a696080fc030b90e6790b895b750580507c12c77d568546fc0cf068e443c03f63d5a1514c6ea0401a7daac656f94335d1f10850000c880d26058b1502c96b) (l 0xd9218301b925a8041a3a067d4034a05d065507ad72af12ab0cb00d3c34acc0bba069f52a0592d6b25729034615522a0b6e0b55c8731f85b8942074882c0d8051a612c18d224efaad0a0d1c887a37e0cec0d2ce720666c0115037862eec24860c06e496a0d0bc25083d6b9578943e150e15326e5960b0c94241df55a150346fc5 0x5a510a8aac86b8cab2aad3ad66be1ad0b22ad6ab49ac8fa8589b2946ea079f2c37eb1f59a0bad22e2316506ae730a2a3105d6e92ba882440508a246a441ca9e22ebe2d3a4a5bed5d423ee23731c7216becd0a2216ce459042f032a045c16c6107f8c03572ba9cc2041855f5835306e73a59847495be56855d3c5d42c7948e928 0xacb6ca810f941178d2b50b61a8989b241b06b674b312e6154b2d5856d80d7c2ddc8e2baa8bc1d84a0e72060f1aabfe372e15b015b6238b5eab06b4c05b9b7a035b03c3412a805863f81e750c16d61ef608018666affb06b4c05b9988035b03c3412a805863f81e7054a182dbc2dac3def33b3d4db75a5626237ec5a8b02a06f0 0x8979cf8d0d5b8588b1870e4349b1c89ff1b82dec0b2e4531fe59564f1c5b6961357173303fedd536deb65f0d5ff5b151bf08d70b232c8ab342b54ab5ac90a19b09549b551f52046314cd4c4ab5994a5cb648902409fdc32c0790957151c51b80b2e35bf96445ad57c3add41333aad6b23a83084d5b5cce45504035195574969 0x356d9622c61c390d26c726287806e5b28165c8a63fde4a3703602e3318c68db2d30b6136deb6a821b11bed22046d56f251b94201e7b816fe3356bcff08118c36aab96627cdb3d885754080a3e09088cb2b249b8595d6d654094c01b198e583a93ff7b0035772c447831aa172c66af71fe02a03c16931855d55d5b58daaae5810 0xeaa2220105863fabaa0506e02e35e4b6c26dbc36010c68aeab18a1526d55b654096926341323357b807994a571c5bf8c5391d5af10275b5698370e09bcc9c079bbb9402d22cb2ac9b30b89c84a11c26ae2e660c01032ca07fb28a350654e91025a46d94264aea9e00289424495b654094c01b198e4c509ff00d0b7b18a320eb4 0xa44b6315a040beccea9aff8a2000488bfc3631ca297ed299c5064e357d02318ad97c31f7db65abd5a0403cc6bfa43bcc541176297e806cbc16a255ed37cb00334503c640ba2b5b2f86dbbe34c2d554556d45c188af408db2a40a2e1d81a80c15ff020c9ab2cb2aabccb61a8109556c05409691b650992509a45c8130ca8ba832 0x4a3951b58998fa807e5f6d97f36dde6500d5c6dbbed45bd64859ad5ad5b8164b5b796b95f0ca30c80c2bd508c92a31bce24c5b80f78c598c578177957503fe057e91d567f7311eae04b5c2f86b6ac94a190132428a703711f05e24e462ad13103add7c30d51506ad44201bcda4599b8f4eb20810f47981215f576942fda72f30) (l 0xf6710258c7bd692109d0332acba8069406552c2d80a8221576068010b0cf221714b5616d6505d60d8d3aec06e0dca98c3344e3110841119958d918bf343e2e3c8d29f6a4e34a4296dcaa7c92a5b00c5d8a1f7295e657a169390981a93ff1b2171620d4575922d8367330a2e1c2acc096054d048c01618fe1aad693dca540de0b 0x32030af94320b06e5d0a0192947391c08a5805585b594175836372a3109c1549b951f5204319e9ed28ea23e413ae9027948617031923dea3107cd8dc8500b2e75c09683531fc1a05867910bb4eb28ac390344c5234a3115461aadc01978d9106a632cc0a836702c318e170e0f7609171606d673906a8bc1503782d28e566d403 0xb5b0123a5d456f4315eeb11d279ba8daadc28656c14133728865b24c5ae917abd8a11c8d49391521238a2e4d2d288fc94ddab74b532cdab3131535ea518051221c1d1a9f4b2d748b9413912907120d9ca9a98d30580154d04633a3085d74340886eaa2f07612839c9ea5323c620b02a06f05a51ea8e2c4cc8159c56b96ba5f0c 0x9a9e055d53e4110b0247c94a4315f2adeab7ca01a4d48409c1d1a9e4ffb45b34a5b231550886f72c9aa0b0db70c8dcbb14420c032584a39af97c36c967059394b3a1d8db484919a9f03c60df6a098a9dc574541b7b60612abd5f0ca308cdea9918d30accac60a515210070746a7bdaa19d4e642c2aaa8eaa7c92a401f2518aab 0x83e6e0b681cde259aca041415f42e6d7530e3043280f23400306c20878ec158bfc2e1bca656701c37a149ff1696e2bdaaf82a8609e0ee7535711f4380e350c020d5c636cea231ae948e638e42e5cdf2d6eae32acea0419b5189898343b1692b3ca01a500412eac36b62aabaaaba81fb15a848585a5fe0036b1be55cb94b088f 0x704abdc7356b157f171c52e903bbeb132280cba0451d0000b2287a573a510572459f3a15049154032e83a0001631c67a57920df85c380e1dbaaf72be2aa184403b18202e7c0506650098df2a60ca2f01aa0d517884dc7c2c42e08431363f1833a00302c035809b160540cc0c860e0a2b4019751826041e483782f70f88135c8a 0xec351756ed81a1e42929f03508345042d2cfc0c18f49682b1b464717f845f057cd543b7d443d9e8d3caca5d0281008a790ba701aa155ac1fc07a73c741c5fec701dd974ae839ca63ad592e5ea107ce4af72de57a95f250cdecbb9e8914a0118e763aa2e8cf3a447c52db3ee45143540269160accb42e8cf02bce911fca0cb38a 0xc65033ee45ba80420153894a25a08bfc22067e2c5879d04d2a5c12b2fa50182bfc1172201afd281fb2ce170e457b975d48c043d95a9c52f9adc4afb2a8639f8ca490c335042d86bd18584911843e97aab68b39afa7c3b8ab0706296662a017c55430180d6fa28a4425c0b956d5add061d03bb555064e677c84a0828e87819492) (l 0x638a4636ef651a90bbf21cdc91a0c779839682eec43aa090629627a85dbb2ad23da40b81435235d0bb36c470802ee4b5580a8f91482add85fb05d78343c8bd543450faa9299e4c18f415917fc18b632819e65a5f557a58054120304203583733b0a347584557ecec99fa81474d1529a438aa453ac402a28fae4b652095700c72 0x12bbf8c4a48d9218648fa3a5c18a73138207632819e011e761a7e059c6e9a6983e096385d040317959571a2e80bbf54c1a95a0a6b5e61b900a2f4ae9a2a534871548a758805451f29d044c914064880c82401de46163d2c31e66c1f33563975a5c16825e963300a8657000c08858e3823ab64f355708732c6516b6033f038111 0x59166f3825950f95a212141e8363165c8540253307430299a0750fc5e19929a5ee0c614b3b29401500145d543a319f60534ab29a0e0d194780aa204f31534bdc18ba96764adf8a2c01ac005fccca87e284679310a2107a0ac1b1f9cb01b1581673728345dd398cc14321a53b09367ec02845136348805451f8184611872c0882 0x5787dc8354cc07890d6a8562d4a1fc497345033c5a5870c2c22ec160c119e504d327e972b1c066cb56aab2aa11c34117655183f893004190ba55482b2b242e46a10fae4dc18d28c0e04dc04bc04cc9aabc004541aa2ea3001e2435aa15f3287eff501819cd162ff1085c233cd2cb350f1755f14e9530d98a01a804a04dc09289 0xdd66750180140d6624cca9461d94aca9fc9216b55c8d42356aab2aa11c34333b80bfd41207c75f4a2620d1575b44b255950fa5525214168091e82b06c0ec80620cf9a2ee0c6940cf10c5fe8f0145845d82c18208404d3277502b5930ca3047006801e5832018060123f05e186423ea0a2b48f02132303dd69f075644067404d5 0x2a9dc7015bc0a0e4c64414568031433c80aa02280ca032de416e01818c7e410b82280aa022cec1600d61da811792431994e7903a808a01af0c85e385c45430c457a8f13f2885f2a70490a4141902f0c8fa2a0ad23c18f715ea0d5033c120302ab8ca0f88d003c906f1c08f286071c44a1d65406eeb510b0c38c115956796b556 0x1272d76b82a8c58855b8ce21b00314374e0364f405419f2950cda2b8eabe7842819f610582ec108c1013481c1caeca3f8930c829026de56454b13a98fb64e81ef020ed1975326144131492b272d75c94b94a886215f78e0092df3c8f05501849033c2e119f17f8a522513bd4085025472d8208404d010a0f2225430f79008ac 0x5181454a6634e53a00ea645792060c818060fc5e021831582566b085e215f7817092c8cfb454e350c0cf06eea1d23c57d5b618fb1796127cead764bb1c25c38c10584ac6f564e56914060c5b62d82cb3d13389a055503614374c07d86cd8d8e63fc30bad3e2d3285cf55033b831b0aa0a16624cca9461d947f11e676a4db9447) (l 0xb0a2f4c44f8bcf4141f102f3340a641c926d6c0508636214140b8b8658628f05a29f9442e8f24683bacd4888c129c64db895804062861719ad067169942e7aa81c02a082dcb9831b86a2c012d22d76ac4293c5b0d02a346712a8088b040fdd380f405419d93ca5433842c02a081dc5c831b86a0970182a84458492a1e4c21329 0xca467a9287a4b415917fdaca067e64a10b80cc894f27a2a861717221039453b85ed85c188af321e64e785cb1419580df17ae74d48754103bda3aace551d4476b35e204f62aedc4288d1d0530b8aaba70e28240c532160912d277564d03b4940a50f8757ff09e7589f2c9b75d8e12b041612b012deac9ead22c84aa52e4d00633 0x7dc35d031b094b60399d083111682fb1aac52be058fe0a117835ee828197506f67091104a98415ca2fb82507383082fc34a4dbc308654e30b1c9303548cf178c6ac38b08aa049e4506ab223e961b5050116c0d50b1c5d78343c8c154344b9211517560d0f23055a714fa5ed8da0c5f86d5f0646cbafe003540b50b1e2f567932 0x8af2881c19f039858da7422f06bdd1a242801bdb944e104a00bb83035649a0bfc161725b9113530d2c3086d414432ac3ae5ea3aec49f38f0d503542c71a9240960204399699dc65945d9b934352e0545cae13ee1aeb535b60399d0851505f63558a518e1c584542b4b03f0508bc1ae70a2801bf85ef9badbc533119130829c2 0xc6ab14a31c22a16352208d0c040f9414ecab987c1432ed92e02e5a9cc08c23e95fe24280d5263f5e4440514b1d7431a3e9450706b9c28c5f41316540bd875cbd60c1c61638bcfa81b18d518e11550923a9414096812ee000ed18490a035498fd78df28280b1c240be372a9f1f02fe9671889ef1e92d22ff9b57435178c6ac38b 0xa2dbcb098c6c6ab14a0a0122578a2a9698d5228de15959421e51cb741d604202695a65ca4679c68500a386111b117f838b6bc18d1f4bc1a8c5f41316540bed05d497a347903871c7110220a3ac676aad32e50b1c33f9a065e02bc5f382ef21d5046457d489145e0d489f59cd0e706132245322e8d043a1776dc94b13d4467c26 0x94223968a44f7504541cf81cd8334eca820a79a845812f5a0f892c7e820f75ee0b803c420a13098f9195a37cd83319eab99a81eaa5252d7540bfe7550280117de02fdd8521d5045293baaa5aaf167550280e5cac0c8f8c8d838f4f2b63a81fe0e4dcb217d67311185c81c79d85b41698540cc8d9bc503bfea322b8c44f7a04f8 0x534aa2007c0c4b3ac70c6572958bfc0400e948000a2570d50b1e78595919ce0b3aad92b3b2e8aba32ae43ab0f12b2b20a6b805f98130fac28bca232468d11121d50bd000c993d61e18e03bbac8253a043001006a5200620005103c328b097bf8ee07b2c3cb17fc38b872f26082858f19e90ae02d95c3540cfcd572557cc21792) (l 0x52b2802f59d40a5a89765a0c9562ff958e2ae8ab04a423e575959463402e60b740c979d05e3113ac6806e62e93b085f9b2c095ba710180980dccec28d00e8caa2187f0d5021ff65d032567417ea44ea7aacb5da0288e2ab1ab17f80eae1518e1458d0649c5d202d442ba300bcab0c1ee010e282c0e6d42a18d47453103432848 0xa808bb104f2487e73c34c13500fd53782e32a10bb1aab1a86956c7a844fa574e50a0a2b84aa5388572954754f973d590c000288595c377ace4ba42a841351b96f746833b500d4ca0b4b0e0e5b6d4145dcac6a804f85e4973c6ca6412552d4f0a050638608aa17ee0abdd05f797ba9a419371933468ba1a829bde28f9140aa669 0x3710bfb5568ae400a89b68de02b0c00780d463c1d9c5287d3b5f801e24550dae8a0d02f700e11d5e5c7d72a1e2735467cdc40013f52b9002beea650c49b6ee491dc15299d5b4dc0094077e7b514e22cd2c147a887d6175b50f9b55b4628fe70a09a840e3028d54cc6b2a7401d42bede500c2f01e3664fd89a993b0f450c00afe 0x782a74b2a2aa451f68f345081c5a026a01fe66b963ea017b5a47101f7c121e63aca404e8a9113d0a09a858ee128bc4b01205f1b954f8f817f4b38c44f78f4969002bfaa01b71748567562e0bc88940939e63c8c2d4344a902c752524099c51e92d056400afeaa78f6b328e164e2cfd494f2125d8f4a257f29fae7ca002e2d3b5 0x1af9ab5a212847a0d88015fd5329ea255d59bc11f7612884621c31e8361c75a01870d645feed557f2eac36da0055a5e6350000a2d45e0a9d2ca8b9a2aa451fb7143e58123c8c2d43445aa8205c348216aa4a508f41b1002bfaa3c2d88f43296401efe2706555d59069ae531091022d341acac25b4c643b8e4e5550cc00028b51 0x1ea957892842e096454427e2be5720b2a685d8ee1824aca0f2051ea2f15160d82824a0aa84088a3ac85ffb8f429cc121e61140813409013e3ee1297049d35aa210823d25a0d88015fd54ed4dc5756fea904ca9bef4050084f6aee3284e8a000147a8b51922b55de0ba22ca8b9a2aa451fd214921f5c0928959166f0604597510 0x8f745172bd451c1f657e15ea50b1e8e574cfa59f56d07702892b2339d55ca532ae3a1e7a5b3974a5d2d4f95ac87da8c63370131b45e26b79adf2a1038780015928e5e8011f510cab55de4a09a8a3f1ba801b0450c033088a20b0e0d035944b017644a105a033ff622e50194d05acadbabc0074e0c9941f96fae26a0aa807ef9b 0x7871824ac72974a5d19eaa58df2746fbc108dd4cb18fe3f0ab56a93261dc701892d90a103804caf834f160ca263d5aaef25c6d4cad91676c56565cd94a23e60aa807faaacb6b42adccb2c2a882f3b8c3880bc60d3c365ae646ea09fca4458a047c0f783a33aabac2e82c5f1c1ee678a1f0ceaaeb0d387ea75574e70cb6d4328d) (l 0x6466d210251151780fc8796e45085c037cce3147cbc12c1f001fb32ab1b4c3802e003951506f10dd4ae150e420da834aac32c1661b083291ed590e36032a1901956428f804dceac9399c985ea2832558eb4e11128f838c5c006e6560a870105d4165c994fa55d8b62814b512ecca9452fb40e529641bb9f8518060f81fa5d875 0xd15502f7480005051a980d3d163135cc01908304f46611d2521ba4a467bdea51b4562c064048a0ee9a2ac18d41461732ced3d450f98921220e275129930001288301e5c1989942078794960f8085c037cce3147c2c0b9f009b0d51500f9040223f21b5031e400a3d0a44a8b58e0b0854035441833f6603c3c322d15a674b9da8 0x8648d968a8f802ffea5c6a4619a41903247d1d2ce627040c60f8a55ca40d185561282db8f15721cc8a5713565bc1a3910f2583e302d543a000df3081c36014a45433514065bc7b3ba4a451a4510b0222c055b127c32196b5047895d74d20497229292064869b03364c8cf4683e1543a014f3a50b3c65d80fead0239dabaeb905 0x50d60a5849e785769698508ce41e507164f56922d46b279570644e0064c6e55f0d9a59b154359dd6765cbd4120ea836b4421e865dc65cc5c2a251389b20c070f7b16de6d929b917c3ae574a5168e329bc6f1458336ae1a935b32b3b2c4c7614020e2834a19136510a1925113a49cc4860d177441d0cb303b08695817fb021700 0x8136edfab18160919bc8982d1495725403f50e833c2cecb4cabb6b73af86ce2cf2a1907d41d57994d64117912c5ca7a60c8aa4a3abccbf2a417f204811d45b495b83dcb0ba8ce808586ab6eee22e60a0334c50aa65ecc606059d456e10ba8cea34010829da049e9912d26f328ace0309240a6f11582541ae20f22bc354db708b 0xa479d510f6c90eaa3ab974a3a0f5f5e1388607849fdb8dfa8f496836013442db0ac981fe1218858bfefb59dd74d526df2f5cc1451f3306a210f4c5105ad128243cc4ab6694225961b00a578ba6a990ea5055785bb82436caee19a50896586c02997ad78ba6ab2c147d9e5711725465fc4e21f761fed0a1a09b75bed6bc5d354a 0x82175331606c6158ea4d8a387432b3ca0411d532221d31abcba7bd6f2c2445c122e800239a0813220ef6f82b1aae0298937ca9174179e462e4031697dd14675442b27452858c2140ff38ccc3b9048ea75972e94741eb993b17fef6127a181e127d0a170db8dba8f496836316290adbad10a09019352a8aab4bf1e9d6527ae415 0xa860fad462a5f12dd0b8c316775008b47296263b8a2107942050813acb8f5692e0573562e62848137ea3d25a7d079905a802b89a8487115c754aba1959d56696175e590beb39805ce090d901c79bf5a08e827a054b2350281b2930726630f3adc0bb128c73bab36acf2990fac0a4d86c71549485845026d01709e750080c630e) (l 0x589c0446c916a7f14c340dbd7f24113d2b74a92680fb871dbe5e5fbd80abf4787de0a121475fc96e9fa4664c2e27b59e970d59e14134dac5fe71966a010c8099e56be5d3d6261781f0663c76a03fe6c54f44b100374af86a5ad7cba7ac4c0d550c168e5adfea1927952a0518249b7085403f171782b38b0cacf4a09323ddd514 0x795a6d42152fddc30d8d30625787256e95f0c32026795a6d702dcc034e610ce82c33c885da43aeb291a60f8af0616dc1e95b894244e601a73086741619e442e19ab8d5e9575d652075b6983e0625787254c2d93a3174f503fca2d3391d58f528d1a118c0b0c8099e569b526dc21527ddd01c6111293f8a61ab818b3445529460 0x11a820df75182610bd6a385e702d2f172ab4a0201839b01a0fb0e32b8abcf1e019470ccac0ff1c0ef2c4ccf57005c294a3bad5f2cd9f27fc9b7bb96ed509142211aedc864482806d959598bbb56ff5ba941211a92ca6e554e898da808825422507d725585d4ccb86740a2bf2bb02175a4ca37a54203e4b45a985b70231816192 0x4d413517445aa9b9553a263aa0206098640e6930fe387e89883b2503c07626800a448bd442190c8db332ae14a467c5ca2d10f4667c07bf26a51dd6af966cfee0cf1569f1ccb547f064008e8889d14a6e5a4add0ccd860bb0853f802073e88304d370641d2ad25048c8a0d261fc70fcdb700883b6cccaa656742608396e1919fe 0xd92ec6d570e3047357d5f02b692f5a84ff079686a70be7aa51bce835f24c9ff334633fd4316010ff90e4d721501960cbda35161380042b4a63038b8cc0c08042b4bf60183872d03f6c1e1053499a89d79e3c01f9c220bd2e081d5a6e0fca8a4306c5aa1f9554e898eaa3c2d50c81cd261fc70fc0cf18124444ce21281c0492b7 0xdf465d6140cf78162667ea094f94424ffe04a2d3455e5542550995da45e32a1086f95413a55195887328701c418b4cf0b5335e321916910de158c257395bb9403b83455c0573350c848aa10cd583b18cd3ba824db1c9ce05382025ac9780d0076821fb4d578065103e0560855ab38cecbd567007c57d1409e3ba90e280817365 0xc42e16b0dad6a8611a6e0fc860fb91499e1cb8baba48cf20f0c5016572171007320828bc317165545cfe3b28047444104a28c0c89b96a29d2a71531acd4a1900866ccfe28c8ad80b215fdc4f8315a31a961b5c7d75c554190c42c18ab4a359793181ec2da1f0c8c8a0d261fc70fdc2497ac31504195925c5fe99e2eb3930a536 0xd71f5478c5ae8cb7aaea09a8e1bb744d1260a83ec1e53f8a9b28eb0089c26a5b2955c370926654a31cca30866dd1d61969c27344213b530f0c507134a8d4ac5abb2a8c0c84987f1c3f4209a12225e9f619070968ca4977aaa678bae1caa8f820d6167245fe19919e018c56ee5ce94129f28840cfa290e09b8305d322c18a309c))
(n (l 0xb9b8b82a290e025142ddb38acea825ba0854879a9a82864572928ed2aa00822fff994222f0011b85b2947039800a4fb30c9e1c497831785ae18a66ec6417ad331eb6919504886f317590ec23a73a504a7ca21233f5a567146424ce4ce20a01c0ce28e67f34658bfe6a5ca8ff26890f081c0fc860dba20a02508d7f27552695b5 0xc0ecc7c0761c41c110280418af5e94a15a9266756a16225208c8ad80b215fc29583d5ff510c1310acccad18e4ce38bc410aa04213d50a01a322f4750a1464727ae0d758714275095703c9519c30385b03825803ab05e85e381d78f0fc8d316b2e299bf45fe17231f628eccb78bcb093ef02a51b9b83f248802bd01248de6955e 0xfb16673c672c039d041645348c8fc98b92da59b166953cb63961255a57271678864910c48a6dbd544bd5bab312e4ab86aac83b9930645b4b362cd2a320139805d9114c72859b6e1c431089c19141a4c3f8e1fc48a6566dbb50aa43a0827ff1d59c917fde8ba628a433033f405be1473a5aa88ad4af36a510ad42c5067e2f00cc 0xe90ed2aa0e279909415221bca1134ca5e03e253b008b1da0a7c01d99380ec8eb38861070106afc2444d08416b734b8dd60807c5054de0500c9907357d587c49891145f01005051778cc87745410290f7dabb48bc654aa0421415620ce0021f007664e03b23ace21841c110aad6f1ba865be5f8320bd7916051221bc2b11229b6 0x97aa8a49ff1eb662ee434d90f2a3752a01f1615820051a65008d42ce0aae23ad38280b682a9ab1ba8045eb028910ac448b7aa9b6e11076e35fe08014a69191e0e1520005c9c9b22b5526f5b756625c956a81bc1856ded4108314c446412619d339a8647d58aee7f20e5a0d2d5a9446d475a702f00edc6bf8e85016d0569d5aa5 0x443796105c467bd12b99eb7ccd00a6abcca012695c355043ec179e04de184e8497e619e71abec728873ca808308c130c2ca88542346feb553707e4307d01248df0d5f98678c677c6af995b1f933833b6e45246e011e651c0140f8050a291e1fc8a1f9195bf91cc2c3cf3ba165442ab5bbc799a90f391c4704b041cb33ae32b89 0xaa1729842d537867cc1f1b6165ac5dfaa0505a698a16a8c2b0200696aa1062b4cb6a3e66008bc5a0adf2ac2a3a1aa52bd4942b97cc3f05e2d056f94023b4aa85088bc338b4140241a78cfc0200cc5fe05052643a9aa7e0023b48bc0fbbaa04205a4ce0027e1be06722e2ff0287a2460562245bd545a0a4db72a51905eb48ca82 0x133f6e4d4dc3a50bd3113e8214a57faf540bfc03180739fd560831db8abb26b50cc4cd8949ff4ab635bc102d56ce87840e1935aa938ace4b93aa84ad22b58a091aa5b755425b7d56e41002831dcc321c46b8cfba1ff5b8e6a18d040ad302fe1910e8eb7309ffd41a42f65033e225c4941465aa091cb56aa32f3ab7d29245a69) (l 0x25663c2211d726086a20ac2129a07082a2d5c202f400fd6aa082b842880a3b1d2dd1c2d98695a2c996d43a50e143750d95f250d155f50d54335f0c32544a04f3f620651d15b0465c4ab13ade785a3406c097248526567534a5bf14e388a8066918103ab038d403f233fe488c9ad4406be809246f72ace2abd7392cd8ad22b58a 0x5ae50e0ac4a81eb91a1c15c20dea6821b14a80daa0e6c362d041ad4a94352d56869578034280af0cea6ba1995780caa0128bfb0c0a073c2fa9148615342e1814d0985c57302f2f643ac595e4cac16943442ca8fc1614a3d4ce0d08a8a29aa4414d5885c0811309caa1dc543b49a0f096a682c2528b41317ba512d71351294131 0xd555487219485509156b7041a92f5cbdea80aa8198c32967b59f57c65c4d6c4c08362a0ccc360091486536dc15580ba7e3d1ecf84720e9c432814f6905d5420b2842b9322154d0f884594841aa702094bc102b5908056cd47f5e783f2a841f541a550c195a096924251e963043b2b2a875534361d1622c73504d4cc0e8b13073 0xf80c512b4f29283d1e934556c1b3a9080466d91171b22007071404ec647711e53534461d940453cbe420300006302198a794ba51cc0c18cc09e5a80fba9d43e0b2e0203e7d8488a2fac8099150c60c040087fe0433143a04841f05a109d89a0597420801347d8488a2f809722e894512afea936e09c06bd82a57b0cfc0d982ef 0xad5931f7d29a2f594ac7b826a11e21609554f0abd15addf05a0d7675e116c15c054000104c9fdaeb4a7728f5d08780017e2dfeb7ba3456d916805ea16ea9ad665509570374a33fd624b4feaabc2298cd811a272245d4432875e2f3fd87ad4021072e50776070f5ad78aa47c72a895ee15c640629b5a796b952ed676198cad451 0xd1f8584e523476a514d1b9eb468cd61a820b9baa54f4cad16b78a86cb434eaf20b65286498744c0e5002e28820b9bade2bd52d0f20b556f52bad5ea56520a6e22f66c3945fc7185e07461484c3c9078021ee1d435dbfebd5244c82d4d5b5aacaf6f205d43654628bce30005d81a456915c09d584bfc8adc8a1a4c1a7914a203 0x7a84deb6e234b633fe995e387024eb28a06052819e07ed117d0852a83b82ea695c694c47fc24d27a0d5134e0c063811a4b5feb61a989e691c67fa5bb548faaa640abb81524ad1aff558c4dffb5bec6268d0558b09f656afc12966cd219a454ca946d304168c57c966eb78a86cad3c3ad94a195a7df6552106a855c26ee56ea4d 0x2a48cc09564dd14699d2fae5834c6100e178f638c059e960205b3a229192f95ea9421f1866227c375362975b4a97caa2cbab4295dc43075023c0a2d5df2af601db885fe350958c33113e1ba01942f98d879b158ff7bd4d2f8d6f00f6756d6bdc8baaac80b742eb5e84b19efd41c5dabad2841e09a8079058c16b45af96c85acd) (l 0xdc97a65bad76d518844bae2c04d359db48d094650908a02d0aa0ebc0efdd90120e2021568375e22dd0a3aa07173acd941356eb030b9233031403457c3ad06a11b9d6fc568501870b6681d7afc47ff8d2bb2038186ebbd7875e196e656cd5f88fff071457490315fa8ac061baee5d0d40b52ce9a5e19463a056e550d801a65426 0x8a2785a895f4510c1297ac016cf58f96955021472828de0d7183a0820a11c01448dd5c80a42478073348476d30c00b6448ed779c8a7eb765e2d03bf764cc8841c196b9a5010d37996f0dd426236851b4535020a2f026526a7703269922a0478a70050291bad8ab77ad9eafbad90be936fe875f4d463e2d7b85af94517dcd49bf 0x4e6443c0bdf368925989211876481f5a54491ca250da7826a656e3c9b7a15128618043806b3b114255d7d70c5e3968a59315dca01b619599d74a5a797a3065414fb16464228016900e153b8e4c543abb6a124501e19144f0ac41f457dd76c590adcfa66ff2d9d105d45a820df6aae00a29d2ab1dae7494afa895db5092280f0c 0xc975097c3bd82afbc5483de56c75013cc2142ec4bdea8a5864f29c751409452e3ed2b1808092f98b180ab489343662800050197b0ab25f22bbc2847462de0a047d26b872f20ba8378224c215fe0309f250ab0d5e3d4115df958c5e52b5c2ad64400522b60a85e9127368925989211876481f5a54491ca6d3c1057f809a995333 0xe1702d201e386570794be79315e2a833f38bb09521d51fb7852dc8a310c7a2f4738a58006b4f2818754ab4eac27cc5c0f38030e5217621a50554e3715c91caa557ad06cafe5e517955187eb8806b52a9e80546869efa5e0838d3d4d3baa557f87a186026135d62a23f46aa0ce0108987672ef0a196c97c92c98b5756cb059cd2 0xbc94d3d92f38bb09521d51fb756ac296e451886bd1ce23482aa71b2d572472a956fe5e517955e454830cb64be497795b1d49f70d9128079614069ec3038a1b08b489ce05db509c3d7915b1d467f04838c0b0ce0c25424203d09aa15038c0df4ba7af98b52a838dcf34b2b4ff098f04b00d6f553d1d628cee01a3562ef30ece5d 0xbe95ad72e9050aa96ce21fa8f3aa6f5d497d05c1554d5f9d16820ff054395465e905051010f03af9914ef453cfa40b504fc7125e5170e50f1780004daba82f3a81edd041379c8501bca86a85abd1afe6a1c4b2b3fe0f3c246dbc79fd4437ed6ae46a0c41669fcc30144a6a5ebdf55fe500e20bdf28c7795e496cf564be4d77a5 0xde7c3d79553abc021caa1ee14ae260a0d45b1ae7940b2b8e8006a01e1bc0420e01656c135ce6566273689853bfc2f553a828a810654a178b9d4d43aec49f9081b20ad5adf8a04c2971ed10cb64be5577c55abc5054421507b789bb95328e45006681e5a8c43c12a20436455a90815a808b80a83cf0f0a0941e589a30eab53800) (l 0x23916cda754ae070251cbd6a72c1a7bc0596b462a8866b9d531639daba5d70b512b60639d4d0aa8df4bcf2f414e3b62d52b63abe7055c257da5145c9406c82b500ed8a02286cb0b5f090d2824a833852bbb2ad4ec326273689853bfc2f553aa041954c9bc37f51e020a26148bf351e5c04d1a2976c395595c9a036aa944c3cf8 0x9430c9c57035d516a9500dd8889732246fbe5589654953f3823d2647012870b08d6aa532760f4c14783c7057f31f417d1535262754edfd4d98a0b7ea41e986570cd02db09fe8c4de3e16bee29064e28b8f14ae22a196c97cbaefca287edcad5fc8cbf9bd9451f0b54c3b4d613015abc138a2f2cbbc2a240d50cd5ab9c5d80655 0x8f14ae22b662a2603283abb72f2eb69af62b7b2fe41456afc2b510b6cb14f2d66a311c0ffd869c73cb035d51503b72d56b4ead92a31dc6f92d45c3d6aa52500a8d0d3dfebe94a94ead67317e92b188ab4993a200299523d77cab12ca946f4c83dbaa97d05c0d403e009430c9c57035d5140354a83d30cae147ccca97eec224ec 0xa751af88b21085c02090254c3e0140256b7cdbf08d2ab1918a879a500ded65be57995f0d4364d4021fd0be08d4b97211c8235d297045034e91d69c53ebde2e1abe121c50517d36aaa54268032846ec738ab5444b773320d2f7cab12ca92a743d552a47a0214b45781644e1aa96ab5c4ebc99941c590f50e2e06a0e2841e4e28b 0x9bf27ff0e59316a35ed1451fe884eaa46fe9e0b9ebb8aa94baa05fea5ac1d40a0c6450e3902ac145fb82af00028f8c4b0c4703ff7932f701a053ed0baea675690050e383a91414e32707d45067c784049237d5d4d4d94af4a97028aab71ae1cbe02de5a14810982f1137fafaaab913203cb770eafd75081c2e5e0c3ea0a25350 0x2abbc0785369706c5f22edc0f3cd700d38030fad9482999026a8c5d20b55a2d9c43e0f29b48ce43c22800a1e6c4eaac4f22ae1ca0501e193f430f9d5c06879d869e65ec48dd18af2eda44fe15a1d4205a315e5a404ca24b8c4b1a9f310089b167199d4781146302b781aa8a2933cf00a016cc2c507ae423c005ac142e53cf688 0xc51700f7150485eb0fa9b7e833934180ebf0e2a35560e5ebfd73e8d5387dd9840ff71b2acc7ebc8c68a09083189d82efabb42942a12fc441ddb485070a90285f5169ad4494546b11d2141dd81c234e9616e016ac93d10f2830a0fab8cab5546fcdac4d5a055db96b856c1afa83cb09dc83a7140a053a070ea862a0a2860a1da8 0x4b1034502810a81cb7105573f50b142d50ad64c5f41422f18e205755468a10a81cad7a85aa15a866bbda0126289425fb498cd957d8a114baca4018e4812a07fa61bebd77b413ada7e75319b2a2ebfb05239204a866bd9a8cefe40a250a3ca15171e6f5808853141e3a2d55d197985b082ea8db820db9430588561e534ca15023) (l 0xcb212ec5fd4997842a2c0a2540fd230394de144af77dc4155cfd42c50b542b59317555f416f95b498ca1d02420f82e7626828549f5165c73012e1408ba250022fd886151e3677e5b0c40b6aab640002826fe435f316a55e49942894e9f02541a586543350f54175089fb259bd48479028943271789601a56c866bde062382909 0xa065853f9f43fec1f581f381b5541c14e27ac79201b58a052cfc4380c68ad7ac30ba32808a0c2a34e0836e50c1598451284bf24ac8eb10a81087949ac1f381b5541c140f8d632acc00999e7d46aa3fedc4706d62814b3f80c68b0c2e8ca21808a313d01a716a8108979ae201941ef9fcf8d541ed89e050a0146bc106fca4db84 0xaa8e03288602285cf694b5c40f7cfe793c00c285189e80d38b540844bcd7100ca0f7cfe7c6aa0f6c4f0285553c0284a0c1534588549bfe857629184cb2128b0289503f46bdfd4997d3ea10a81ca6f0a257bbee39faf1ca16285aa15afa0b7ca85ea0aa845fc32d34adb22054255853451d0cca979de00203e358cad3a0054d57 0x6d5d218dd077bc611ec6f3c62a0f5c167934e1d69b502d4db7c4961c50814085825061f80ada0a092862a49882ae1f882a83b85ea6acc20ab73e41846a132f00b31dfabcfaf0cbcaa8440219287aa0b2df8ad98083e7036aa80fae421995de01f58122a3f7b25e2308d541f1b9f50228ffb07d68d53100099904894e8c27c5c0 0x485d7252859edcb9e49b250a156670b56225148e887f495b61474734a0fbdb9a820dc16205145e1b5c096f21d2c46bc0a8842209a0d456b090895c007ef2a47487845522c8617a22b2ffc8a792b4d3d4e30f616af1b56883d7059e4eed1b7147eaadfcfe2b8794838daba4a643e980314a054f2281551f8550ba7140a5c7bdcc 0x675587d60c45cfb64a117c2606388de52fa992175c94b16297df1c2c95031faa50b3e0a57717041a986153cac6c00f409197a1d71f584aa474d7d57d6ee2e0ba8a6d5d997a048cbd0ead92bb8b83d02465e87575128a8f54451360a53008bd0263ffcc75694440efc6adc10bd4018a635fe4387d75adc4044e0184c0c548bea6 0xc0fcc315ca23cf2b1b2131c002bea549422e3eae9f0613105574bacd62281848b21a6610fa886b36a9d8358ecb06b0c8b207e690d6ca858b90e5403076a228e9c1513f8c425364871b25a5f6562c53111ec233fe851b765c79144d8a2a5117041f988a26c75122c9dc5232467d44711b6293d422ab6eee2357e7511abb474d99 0xe9e1ee94225e91d948139ae3aa0d28e13720857f3c8959a42f6d1c0437b6048701a1a3a284a3603f7568a0960169d640aa23e82812d3c03f74b85394f6ba38e2d241e37400006c64df924103631891433e62a6cc857d4510e8293c020a062e56bce7a4128de26214b8ead453902a9c8923b802084adf58168615382f05dc40d4) (l 0x5ca8dbe36a04003de943851cc44bbaa9acb150a25fc4aab1a36a820aae82bce2786f14b88c97205a48a7280800d8fe2152a82ab8510b4ebe3922936ec42d6831a159c920443367ac20be1a8049856625c957b35f4174f5b7962158955630b1c51f041742e10bbb29448229531480bde197521a94b4fdc1206858951a954a7158 0x5b97a2139a814a4e01c47cb08298609513cc654d028d808369eb2baf56a302e04aa2b9dca010aa539ac74f8cf6a2307eee4172e94741ebce606185b24aa5597521a94b2f9e415649b62d1aad6263b038669d1acf08de637839f091300fe302e3c511c34604bde2b70a5254d83a6c997233c7cde2e8f659eb082bc621e9eb10ad 0x6a4d0fe5b3223518b60415de5885310fea1124c4a56ddcb381ae4ca49a997bc0241d0b13af50a971754d80103601489d463138cf01c4c2a052b709cd4623a8b89a9ad31380708d3c20a800c3a8b3d8ea2cc2a98a27154a80434025b501f5952711afb3d77540fedd0a84d4e3a212709c4c2adc107530aa6289c552b4401178a1 0xe1d452fbe2b50b55c47020e5a4e9450bd120c91adb29e80f50057038a15cb4271e2386fb9204831162764a6b5ccf03615aa645c054fcb3b2878a0525358b54630436237c56a41079713ebd79950b57ae5145e5659517155ca17055f7941ff85973496403df543b528e2410508822a0f6db300152693a2c48af11001843a52486 0x64869b033233f1f5ac9640457a8241794555a0d7a30b1c8452800f7e50f14b20f1c32b86ab8f01f50c924c347aa8b3c30b9915b8024a4606226641886255210092941860b2b3c139322ec4a0e00d510d1c8754100d12aa6612acecbb7ab709f973379824c4520a9ec0083cbe6af5cbd92d50a3103472aa5ffbaeb8b31654684 0x9c9200e2a9cb2b5312be5af54235f303120c94d8f4f1d42e4ca2807372b08d662064b34a894181d1342027aacae15acc2a08280aa59e5d470128c0d1a0e59ecb0543e534826a2938d1ca3a28e85ebb69535c60ef68725987b0d3dca855b35be6904524040b7b40c6d4120cbb01fdc45a7191125ce25049d95d74d20497229292 0x227a216b759f943adcfaa996c075598a6210f90b8118be2100928e4d20754100c0e7d15ac740ad5e66eab422f272e5c2d6315dc8e7b78c24508bf6950cd6bf53d81d2bc435ce149566723f7e1a9c7aa52fdec454ca2403e0d44154082ca4114d6ca2506852392044053ca1c3211d0f649007941c51c92308335af95f029c8607 0x340b97ce045826a042842a102c16a85ea283d64febad14655bafb0a91a9aef4faa2b384072cc92a23c010e1b802e4a07000801d5894a620216d64f6b11bd0320318c2c3a54478f1004067765add5d3007f4050311aeb6f4aa6201d41c5a7d509fe383c4e8c2c70cd6fd4303d7ea1d2f7aa5f3bf5f34aed29c783e42aa7e11fc4) (l 0x9651fe2b5080e4a810a80804db8bce5a7c98c0fef28c5e2c7c5078c67166a2e3acde0efa1cf7963a0a0f3039c70b4c4a77cec0632c050311af3510bbd2fe60ebd6eb8f3face21ec10ae0d551e048a319c59a8b8e6c78ace1aa84aa082814b61a840f4701ce620a09fd75a4faa114683967b02151c90c00d941a572b7c0251082 0x684a072cbef18b0615333d915a908a5061838b94a8e483650855f0456a312dd9d5abe0ee56132cc40d566c512830385ca610135360621bd2a5668d00406008810a91a640b56ee11c850020b442ef4a870d7fb8e4102cf804a084469d1a0854830d14365ace2b50854d7dadc521c5de022387d2a011ccc20a0e8b4b918435ee03 0x82eaf18c4255249e6b1510d634500a262b50855000083d9d1a1cb46839b58318c2c3d080ad62b551d5aca392988754ef37288b9447cdedaa8723110e58243d8b106318af54a11868c2d5e30914e32d2e36a34afc4a5f38c43dd72e5049caa7c7e3657ea210e966204aa052cd8a252c358e0398a013f794a847b4801966126b54 0x98b2a500011a5991f0c6b09d66271281918b25363c8bf360e53d1849b15580c6b164a5c7d25bc2b8d6101da9f9029ab268b252e3c145025492500279c00210c5171550dd588a9523e504f12b03f205356a7d934592971e0a2812b362d001cc506875333293de81868a61819e29aa32f92aa89e0a32f57914042852201f08a212 0x1ac325e25032316aa6c79b0f1b0b022ae56250c64701808408b753d06598415956579bd668518d62d54b8fa4bcab78d4471595197fdd4701ec0889df8fa8a60a01b5cc9403e1d445548850a0d298492232c6eaa10056b452fbf280001056f85c7d664502016786552872825f854282cc8c0007c2a886a91408e4335180251081 0x8038518ae287daf537ad25837f0c731988d898295051473141b99a549ef4c9770eafef54abefd415f894fb54138ba98002d000008c3b4cb8e805ac68ab988b2d545c7e254e2070a7b02238144f4cf67c02804173c8bb438341a8004218ba86eac7507b74a020986378075a0024ec0b556011a3e0152cc42f7c28240cb5400027 0xf099f9a065e02bc63567a811fdfa85002145f382efa51cf2db574c5f0f14a23ad1681c50a54f6467fc280827bc3852cec75ccd56201f10a2329a4634cc6aac18e1402a9001c1c5d7fc53f17ea181c3e50c94282104803032d5b480006fe17bee9119886398325045418d8b55017dcac4209d75717560cc0468ab9e2542a5f303 0x71240008d2936226a35593aa58049e9151f362e2b563c8ccf62b00300501658d55b342ca8a0e2caad0e4210406fba2bd8c03e29448526b8e163750ed42b58cd4987f89e404344c21328c6a912563a508ae412c10357cc28c8205558093954f8fc6c17963356cd0aea577908a2ba49f515806c1ad4c8118e9506e90e0bca0d40e) (l 0x4f40913b46c7d93a874a2f16e0c023146a0394614b16226c35f729466a1b05073636e0a4000f981a50b9b1655c2f03954c210a355185191b6cd2b074b97170520007cc0d280e54d9cd25881d6c1cba06050f802097cc2d985e3c3d8052605358421041180a041807c52890a15a876ae528cd55178e0130ee7988e9c116ce74b9 0x82f3dd5085c26050349a65da811e11d3d459f17de02ffc2507b605ad28e790c6f6e0a010b14a171294275e3563b58e14630cfe502b100f8b56cb2449560a8c882072d1a88c0c08cc5e7b8befaa94a8a552d6b8c8940a064ba24a7a03941c9b9a49d2072e4ed6e8b93ae4ea093d2389eac00ff1c178a50d9e0a843fd124e90649 0x103c63002008b3163d530141fc4a0628e6b64aba6b65e8942074fd1a597aa15b801d6c896ad104f78ba2a3646c2517aa65f830bbe1be4b29294a42ab56b5500e28a05a894ac9a6148c748863bb935770155b716ca5b09400efe2b33a8a5326c2b8da980bf154a5d502ff52d0dca6400a1ecc8d404508bffad0ca463a541ba43 0xae56b5546bcd93863da9a5a5969318fe7f7e675ce57725c597d15fbd41ff859703540370898ad9add423dea807ce55a2b3c0814015a61402fe2190e353e95519061e1f285333631fcfefcc4b432b706e9670ba82fa0a9a6c63d80c500c0450ab1c3d0504d683c395d35b2aa9f49871b0f57f35231d2218ee051417500544c50a 0x2810bf20d9785fd82ea01262064ace0f80c8f17ca5c783aa953cf2a019d10beab538828be543fc005f082631a473081d831395d2897bc799fa6a60283c454d9594070484602f1ae57a551082ca0e2840f050010f9a0cc07a4b882806231726a1d548584a15bde854d772d219160b8edf0df25940c2d57ad32a10af00a36ecbef 0x502eb45aa295b8087b3f7c405047f15568bf9021ecf0f139692808017e10e2453b16d8ec1482de386b7ce8392b501d36da7eedcfb679ca81cb43df882c25f227abc6ba5008a59c0c8f17ca5c783aa0ba8bfb057a2fac3ce296d96f366e2f959ff3cb008949b56d058cc4e446b1c0d99ab85183ed15ad942e5010102c55a8e1fb 0x87ad628400aae56423ccb2102f5add40418ff799d4450111e278cb11805da29639507082201d542313c651fb65ff810f1963c572d3c4303d915620fffb10236e2e70894981ea1160ba82cb1fa880b52289c010e1af67bb8ade25ad07a9282eb3c2d14adc19e578a0a4dd82d067f3845f45a7ad52948a2bf5367e3676ff02d24a 0xbea973b58c884920107004171d88f8158348413602802093c0021e2486bd5ea541351496132132806483112486428994649802086132cc40d94235561f20f804692e4490c221084cf6a8d7814acfa8c4a4f7c76a30013d429860928a2b01138022335e2f76b9ca844720c2d14a9b2c650880e2395c4f68808137f5985eb5ba80)))
open T8 in private def ad1:T8:=(n
(n (l 0x4b3291fd282bce08cb6a2a789212e0c5f5391247883ae2d200821852b31f6d7ab5cf14533f2c9099aebf528c50a642db50c88305ca95a6ba009223680150c16d35db579c10159c6c74904555055a6ad3a2499fa936ee99b93c520108051453588b89edf041d8649be3c4d7039f553b5deaa33e15280410c28594d7ca062fb43c 0x155ed35e8c4e548014032c42530884002152804309ad7bb3dc45df01262074b710f871cbbb0234492b33088431f4094ed2808c5565bf0303962df9fd468036ad1a8cca4f7a6fb321454700838020b99c1f02b014152810826c05528a4ba4d7f55159e3f5180294605f7868efd73d508858f212c0505945555abe7321eb17280c 0x805a918b4d68d5e7151f74d525918e9542854d1ea1438754a0175368e12771d027550118aacb7e0701144f1214600a51853e88c74a8374873e95085c2852805d693512771d02758d84206d5fa81424846d0de7292c4750d0d42fb9544702d402488a31dacb9c2807dc0c09f139422045abf210372850f380a2d1d262f430de6 0xbe61031d0275513d3b5dfae7ab65a9903d889834d19961e7010242f1c802da042751c9094af837677ea212e55e7aaa23d96a213a34d9d661aa8aab6029b4b0ccadcf8cca87bb56fd72e4723a854a332a1ce1828acbc929e010cc59144d8d200458192186769ad96ae96192015432d20798348d288c26c02d402014145c840500 0x5d3227fcf2c13602d84a110657287beb4116167361af5ea49388c5884e7ae5061457598d7ea09f79662c036129a41e5a41536598a1102853ea942263a01de14282692e5e05ab602a88fee13b5e02e7cbad781858ec40cacf6008a0f5ab940733105d456594d7eb60a986be500fbaa19aa78920cd760298beb2253900eb6aa884 0x9162dff45623021b62aa075f5045e931696922b2904bfdae8ea09a8d82afaac508c77ac962e54f974c9b9f005526c453cff6a182d86a8a055500b38a7d158a51842a5950e0aae014386d5c5622d5a594da9919fac54c300d82ad1381de210a9462d328d2a4f79b4f223e8c2c1506ba34ac3cfe1ae82a01a88adec42b158b553e 0x452f6c008bccf61d4451d3232beed6c2aa78440bd6c359894f62749e20447c54041ecbcc5b532b9f12118a13ff4a003b0fc65944bd9afa344d1c3909be0645ae04b49f655214b28185abd5ae894aa9d6be506d5f65a2d00bf1b5f3ecb9aa82aaa9f806f3cccea228e995283cb553c64b8d5f0bd6c35f415e679ea89384436b6c 0x495b0c6ea1a012da80f2703658ea9104824b9328666453d8cba010e8c163651695ac02169b194225262bae90be8a8246400da86800ee501ffc0051241aff8b590a5725508f9cac3567817a820b53a9e6715190e353dfc5522836a0c9c6afb1844bcccd8c830f0e0dbcfef844a10ae6eb4aab70af56a756653ecb9aa82aaa9f80) (l 0x3163db187a025a1194befd70271ef572852197ff50794225261916974b514dc54204f6527b263b630f533012df3455fe3be5bc9a7bc5c9d4855ff941d5d002dad780ad40e9938df22a08fed8142608d42f500a08b4a421f84bdf2de6c853890abff2d7846bc225261116574a510da533baad657428145a4c5ac8aaa112931617 0x3117574e5005b95a90513662ae461594570389ccb968db1b724a7a18564d594972379b2d72a5221400efc689089498b8ba6ae0562090814523918be039412108a393481d5040351ea4950d944950d8c8a05d71327ad94a43a800d00c12f30b4d8d7b3ddd9e698b442b70bc8aca326c78784ca21548beb71ca546331bd87b2733 0xba912a8bbd1a8c300c32a23ed807f638c17510826736b00800412068c69ee16259aa7806259ca21ae1ead66bc94d462553d064ba249d218b6e3566a50487f2588780340c5b3cacc43536ce0615b9fd997e3161464d8d253c3f9550b11ecc8570348c5cfe0297ff5122540aeb87f452b7002fbe1288615784422c22050b49842a 0xcc2d925c6b970744b4b2b28a66dab8949259208444387286508f00e0aa31ea14623ca8c5a31e14523ba8847650c8eaa111d141239a80632091de6ec962496a08ec0ef12d7955a1004014999e496a25a86c065662043ea5bb2f614bff07162046dc5ce2708950cd6ca7f7866b3102001401ec289c230096794401fd8e31085fe0 0xa6801349c4832f280436e68890ca307aa1d2d381d14575389559748c6c5140ea8b0d969a1c4c2397295c2864a02ed606e49154db794644907f44608330aa2f78a880a55a36d6ab54800c9f67aa6127beb85af04fb807a7429af5cb8b2c28269a1a4a2592499f2a8aaee2d95289144d8eeacf547f4112814e52b65111e192e357 0x492333905f4e8355ffd665536d690a013a741aaffea9929954db5a42f1ca29a844424168dbb20a356814e52bb50084e192510ab55f25a8b97d65b5ccd46e5d7d73e5fdd4b2117839ba68226c35f24c3de0900a04a271348e5dc0d8a0125a54d070a917e1fa8890e6a328c12a87ca1da9b770eab798dab4e123141458516545a5 0xa422011220197942a50e4ec7548cf7310fe9341caa45f8eea14a884a1fa8b8a2ea8bca38a82ff043e89489879058892f050995a9cea0f3cc2bdd2d78a8902129ab94aed614138a20f92e66b56aebeb9eafeeb2fad78728a9d76a42ee1370c844420125f596d69a089b0d7c22736d0a6326e6f5194e207f5850416695b9d69c0a 0xbd8e955e1c1c18e95649e4a6c80c94db73716be142751ad461513d572a948819e342882bb329b87076a6e0d35ac9eb7baf38bd400015947353a948073b86dfca932559d5420db1e5ee54655b5e5be17395b8b9bd74e51657e45f314028950f38801385551c9461f8dbd86558485d756f759b974d531b62c2807be5b0176454ca) (l 0xb28d4ae52c450090bac2ea63be5c7ed6b651dd4dc78eb512fe68564845e28ae58ac9e64a03b6285e3a017a03f4824928d345c95de1e2ac522813fbd420daa1866ecb2fa683028eea32a87ea2ca80cd1d9563f22b92b6250c964f51357965cc243bed433592939283831d2ae079cc657c4d57cd64f5d897e451c139283c513541 0xfaa06384237458d4b5cac9468b070e3884010e041f692b150920feb72730b4f5a0943726728c9231592b3383bf5ba8b5318622ceb5171c020e85414d0b32284433142145768548d7299159c720105231011a29806e03f417f821f1fd40f71dd5722cb99bb2cbf2b5ca0451dd5a5a8fe8223ec7280dfe5c167eb60e4020e86414 0x51e162a3201917f8b4337afa31856c3dc077287be3a1505322ec44e76310e5440584b398772ac0dc83fa248250126108465414d0b322d4aa1118d768510d53204ffc8a6e5c29eca57ae5c4f0081118d76851856c3008a8218812eb946fe5e545882bb203551c15f28d7f0f94657b20519d4295b4d134a32d2d6c25084ee6121d 0x8ac33d35b9d6c5530fcf5d995927936df3a4167b0403702fb3d286e84d5cd9055c96bf65c8ad1af4d6e75c617bf595155c305426df8eebf4ab24517d21532d17294aadbea0bafc56b65288065c51856c3008a825cd02a491696175d5972e1069a0843655c806e39e5d59281711c775da17465f31443d9fbfec28c432211fd455 0x17995d356665c957d45194e09991aa659b9f0c9f74886598405139464d8c01077b902559f6668ac1087f1a51b148c502b4b51df7742bba87f46e6c7fff32982a8b831d361e955af0e53a754d2b75b856b8530a44aefcb553f42cbb450201b833d58b89e69677a856e096ca85920145fc8050c14245571962e44beba8d4ad8adc 0xb00ff2a5b1947370a902b5c28b8a61a69d18e808980e03ec782851e9d6c6c7b0d505332966411956e8500933a9ba74a6a8523c14cbf71028abba8dd1b9643faf81643dc80126a5999418e842354eba6ab04dbfd5575351bd66a510dfcb7dab0522103ed2bb5288ab6a78cadf2b7f2ce2a0da880b4e2e62581d554541af7535cd 0xd2063d7aa3924926136555aedca1968c9873145413545a521140249048ccb61801d014e9a54b2342b2572e10cd0c6402228f8a3dab0686508ac8043517547b51e9667524b8572d104aa719504541f41af4437f2df6ac148813e0537535cd145e518986b85da9419e845f96aa7e859710968051e54635b0e6c518aa088232a849 0xcc05a2b1713c645014e1283ea8b43602bb91600e4b47a12543355fad94bb9613b864a098d921d5cb812a26a8f424a866abf5b29772c2778d980a8faa090c959a46164579bab2a8fcd2d58a06f7535545e595508049c166c52896770508e52ae17cbc4dbf18b076b5581cc04a6debea28e2becada689a519590a109dcc243afd5) (l 0x20f9d15251456f1f54135c2f6945c7a7056cbc49e7d901ea8e0af946bf88ca32bc109c49c15424580b712941f308bd0c1fed2db8b382b65e250fb9400973a8e814c595dc141aee04a24420a90ea008d0c29e6a7b2a24fb10805b9d7f459305aecf7708812e282b9885b479a81ef5b069508807d55f69551fbb942159b5612e17 0xae407d074dbf140ee8fcae579eaf44a89fc94f34401118785a8bd1d4845209405e8bdbe85345c2117e66b962e6ca01511ecf510562321025c9211a20088dd0aa8b12d760588549c65ca35688247602880b89ff2bee28acfa32902a02b4775008332de0b6728bdb8482592418c81dd00feaa402844c2599280e1c560ae5f1b054 0xa938648112f95938040360a0b442c3518c10d88de28bcd2ba9a8f4b50ab94998012d55c914033aace2bfa283ef02432a3be6aa21167ca3218cbe4b26ebc3bec3279d717075dcd761588949c65ca39688247a3ad82a41280bdc4ffa53ccdeb912ae407d041b074dbf140ee8fcbae2e7abd12a27f25ccd72c5cd9402a47898b912 0x70b57fa8aca31af32b76a91aa42a8267e2804f3928a62301165e76550ca42321309bbb0045550093aa918a99bcd4ddbb38502ba29894e01b908b922ae407d041b076dcb97095bf940fe900baf2e7ebd22a64695008049d541f7806ee92aa43baaa8d520872a33a98cb2e448a01bc48a98adc07da807e6ecc39b87bf58aeb0bcf 0x7425c0575b5ced4127110c867239a3d0a0ad22c45949a5d541d2f40b2721c50d8519a946f5e1532de3a281bd1ed45150096b293c1bd5185e8a491ed61b5a29cca9f6a45392ab83ac34a042ff590155d52356095de172f52c8a2eeaa0e97a059c94747e4b019c9b7e41a808b0a6228dbd1ca91890a2728d0a0615d5cbd7785e81 0xc598949ac0331a0d4432119c9e60313ae5c1e94ef4c81b854cb261dd40114548a074b517972437d92f3a2598844ec9d68b51628abbaa4c008b0048a074b032437d819a6c691cc20e945f5172eefd6c65019a10bc2fa842b5acb154ad4c928a5028174c80f6fa9964e145cd8ba02cc2a041b75b72ca6921108bfa25129e7452cd 0x2ce5718a635fe70590e366c2bf527650d9aea8a5b0c40c79ed402748b99acc6b52a8067654d9aea80421f9cd66322103fe7a5196e6151bc30cca282e00b87290aa6efcf83d00aa6ad8d7a95ccd6645a9567231889250221523c139ea8668349085e085618166602ab15aac75085b0628142d16795d35779505bbac2811dd7173 0x1b6f451455ca52789adc5333927fc43a4846a26104a36f38a84467724964636100804c195ca626a780025e8a3a3705248c42349087f5b504d84026165bc63ccadcd4d3bea826c2612484409f395c70548824677be5402052875196686d0180e069c578a422bc396dd2cd65c3943d51fd61b4a221850c2b432196e378e5619637) (l 0x8e0ea692e547201087c51f00809b4906a0131dd1bf2a9596a107c2c29bd349c05d13595a82158217b984dba1916b950556c357e0a00f4136c46b49048a4f51088e6e24f3d52ae501ff85970096ea95a81742d2ff02c2dacb296235379e088dba5211eca6f2c6a7ec040d5a2f1595b8596a0 0 0 0 0 0 0 0) z z z)
z
z
z
z
z
z
z)
open T8 in private def allData:T8:=n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bH:D allData 29 0 (BR.at allData 0 0)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bI:D allData 16 29 (BR.at allData 14 236)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bJ:D allData 64 45 (BR.at allData 27 1000)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bK:D allData 64 109 (BR.at allData 36 224)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bL:D allData 64 173 (BR.at allData 37 103)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bM:D allData 64 237 (BR.at allData 38 55)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bN:D allData 64 301 (BR.at allData 38 1021)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bO:D allData 64 365 (BR.at allData 39 937)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bP:D allData 64 429 (BR.at allData 40 840)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bQ:D allData 64 493 (BR.at allData 41 798)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bD:D allData 21 557 (BR.at allData 55 459)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bE:D allData 21 578 (BR.at allData 69 786)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bF:D allData 15 599 (BR.at allData 78 348)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bR:D allData 23 614 (BR.at allData 92 578)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bS:D allData 21 637 (BR.at allData 107 282)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bT:D allData 23 658 (BR.at allData 120 375)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bU:D allData 14 681 (BR.at allData 133 616)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bV:D allData 9 695 (BR.at allData 145 990)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bW:D allData 24 704 (BR.at allData 160 956)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0:D allData 26 728 (BR.at allData 175 737)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1:D allData 11 754 (BR.at allData 190 232)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4:D allData 12 765 (BR.at allData 203 227)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5:D allData 6 777 (BR.at allData 209 553)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6:D allData 7 783 (BR.at allData 224 290)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7:D allData 17 790 (BR.at allData 236 678)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8:D allData 8 807 (BR.at allData 249 949)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9:D allData 17 815 (BR.at allData 264 55)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem ca:D allData 7 832 (BR.at allData 275 135)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cb:D allData 9 839 (BR.at allData 288 753)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cc:D allData 10 848 (BR.at allData 302 133)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem ce:D allData 17 858 (BR.at allData 316 941)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cf:D allData 11 875 (BR.at allData 330 417)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cg:D allData 21 886 (BR.at allData 344 519)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem ch:D allData 12 907 (BR.at allData 357 751)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cj:D allData 15 919 (BR.at allData 371 509)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem ck:D allData 9 934 (BR.at allData 385 333)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cl:D allData 23 943 (BR.at allData 399 630)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cm:D allData 12 966 (BR.at allData 414 69)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cn:D allData 13 978 (BR.at allData 425 743)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem co:D allData 11 991 (BR.at allData 439 990)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cp:D allData 64 1002 (BR.at allData 450 40)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cq:D allData 47 1066 (BR.at allData 457 831)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cr:D allData 10 1113 (BR.at allData 470 598)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cs:D allData 16 1123 (BR.at allData 484 608)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem ct:D allData 19 1139 (BR.at allData 498 898)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cu:D allData 35 1158 (BR.at allData 512 1004)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cv:D allData 20 1193 (BR.at allData 527 267)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cw:D allData 6 1213 (BR.at allData 541 909)=true:=by decide+kernel
private theorem bs {g:Table} (hp:O g) (hm:I g)
  (b0:a9 g) (ab:a6 g) (ax:a7 g)
  (ha:aj g):False:=by
 have step:=fun k ci wi bit h ok=>b6 hp hm b0 ab ax ha allData k ci (BR.at allData wi bit) h ok
 have h: ∀j<0,H (val g) (Q (multiLits.get 9 j)):=fun _ hj=>by omega
 have h:=step 29 0 0 0 h bH
 have h:=step 16 29 14 236 h bI
 have h:=step 64 45 27 1000 h bJ
 have h:=step 64 109 36 224 h bK
 have h:=step 64 173 37 103 h bL
 have h:=step 64 237 38 55 h bM
 have h:=step 64 301 38 1021 h bN
 have h:=step 64 365 39 937 h bO
 have h:=step 64 429 40 840 h bP
 have h:=step 64 493 41 798 h bQ
 have h:=step 21 557 55 459 h bD
 have h:=step 21 578 69 786 h bE
 have h:=step 15 599 78 348 h bF
 have h:=step 23 614 92 578 h bR
 have h:=step 21 637 107 282 h bS
 have h:=step 23 658 120 375 h bT
 have h:=step 14 681 133 616 h bU
 have h:=step 9 695 145 990 h bV
 have h:=step 24 704 160 956 h bW
 have h:=step 26 728 175 737 h c0
 have h:=step 11 754 190 232 h c1
 have h:=step 12 765 203 227 h c4
 have h:=step 6 777 209 553 h c5
 have h:=step 7 783 224 290 h c6
 have h:=step 17 790 236 678 h c7
 have h:=step 8 807 249 949 h c8
 have h:=step 17 815 264 55 h c9
 have h:=step 7 832 275 135 h ca
 have h:=step 9 839 288 753 h cb
 have h:=step 10 848 302 133 h cc
 have h:=step 17 858 316 941 h ce
 have h:=step 11 875 330 417 h cf
 have h:=step 21 886 344 519 h cg
 have h:=step 12 907 357 751 h ch
 have h:=step 15 919 371 509 h cj
 have h:=step 9 934 385 333 h ck
 have h:=step 23 943 399 630 h cl
 have h:=step 12 966 414 69 h cm
 have h:=step 13 978 425 743 h cn
 have h:=step 11 991 439 990 h co
 have h:=step 64 1002 450 40 h cp
 have h:=step 47 1066 457 831 h cq
 have h:=step 10 1113 470 598 h cr
 have h:=step 16 1123 484 608 h cs
 have h:=step 19 1139 498 898 h ct
 have h:=step 35 1158 512 1004 h cu
 have h:=step 20 1193 527 267 h cv
 have h:=step 6 1213 541 909 h cw
 have hlast:=h 1218 (by omega)
 have hzero:multiLits.get 9 1218=0:=by decide+kernel
 rw [hzero] at hlast
 exact aM (val g) hlast
private theorem aN {g:Table} (hp:O g) {a b c d:P} {t:Bool}
  (ab:a<b) (bc:b<c) (cd:c<d) (h1:g a b c=t) (h2:g b c d=t):
  g a b d=t/\g a c d=t:=by
 rcases hp a b c d ab bc cd with h | h | h<;>simp_all
private theorem a4 {g:Table} (hp:O g) {S:Finset P} {t:Bool}
  (b0: ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c->(∀x∈S,a<x->x<c->x=b)-> g a b c=t)
  (a b c:P) (ha:a∈S) (hb:b∈S) (hc:c∈S) (ab:a<b) (bc:b<c):g a b c=t:=by
 classical
 by_cases b1: ∀x∈S,a<x->x<c->x=b
 ·exact b0 a ha b hb c hc ab bc b1
 ·push Not at b1
  obtain ⟨x,hx,ax,xc,ne⟩:=b1
  rcases lt_or_gt_of_ne ne with xb | bx
  ·exact (aN hp ax xb bc (a4 hp b0 a x b ha hx hb ax xb) (a4 hp b0 x b c hx hb hc xb bc)).2
  ·exact (aN hp ab bx xc (a4 hp b0 a b x ha hb hx ab bx) (a4 hp b0 b x c hb hx hc bx xc)).1
termination_by c.val-a.val
decreasing_by
 all_goals
  first
  | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
  | exact Nat.sub_lt_sub_left (ab.trans bc) ax
  | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
  | exact Nat.sub_lt_sub_left (ab.trans bc) ab
private theorem card_cons {a:P} {S:Finset P} (h: ∀x∈S,a<x):(insert a S).card=S.card+1:=Finset.card_insert_of_notMem fun ha=>(lt_irrefl a) (h a ha)
private theorem bu {g:Table} {t:Bool} {a b c:P} (ab:a<b) (bc:b<c) (h1:g a b c=t): ∀u∈({a,b,c}:Finset P), ∀v∈({a,b,c}:Finset P), ∀w∈({a,b,c}:Finset P),u<v->v<w->(∀x∈({a,b,c}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw _
 have hab:a.val<b.val:=ab;have ax:b.val<c.val:=bc
 have b0:u.val<v.val:=uv;have b1:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
 rcases hu with rfl | rfl | rfl<;>rcases hv with rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl<;>first | exact h1 | omega
private theorem az {g:Table} {t:Bool} {a b c d:P} (ab:a<b) (bc:b<c) (cd:c<d)
  (h1:g a b c=t) (h2:g b c d=t):
  ∀u∈({a,b,c,d}:Finset P), ∀v∈({a,b,c,d}:Finset P), ∀w∈({a,b,c,d}:Finset P),u<v->v<w->(∀x∈({a,b,c,d}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b1:b.val<c.val:=bc;have b2:c.val<d.val:=cd
 have b3:u.val<v.val:=uv;have br:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
 rcases hu with rfl | rfl | rfl | rfl
 ·have b0:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl<;>omega
  subst b0
  rcases hw with rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;have:=ax c (by simp) (ab.trans bc) cd;exact bc.ne' this
 ·rcases hv with rfl | rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl | rfl<;>first | exact h2 | omega
 ·rcases hv with rfl | rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl | rfl<;>omega
 ·rcases hv with rfl | rfl | rfl | rfl<;>omega
private theorem aA {g:Table} {t:Bool} {a b c d e:P}
  (ab:a<b) (bc:b<c) (cd:c<d) (de:d<e)
  (h1:g a b c=t) (h2:g b c d=t) (h3:g c d e=t):
  ∀u∈({a,b,c,d,e}:Finset P), ∀v∈({a,b,c,d,e}:Finset P), ∀w∈({a,b,c,d,e}:Finset P),u<v->v<w->(∀x∈({a,b,c,d,e}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b3:b.val<c.val:=bc
 have br:c.val<d.val:=cd;have bx:d.val<e.val:=de
 have cA:u.val<v.val:=uv;have cB:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu
 rcases hu with rfl | b0
 ·simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  have b1:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·exact (ax b (by simp) ab ((bc.trans cd).trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl | rfl<;>omega
  subst b1
  rcases hw with rfl | rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) cd)
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) (cd.trans de))
 ·have b1:v∈({b,c,d,e}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv b0⊢
   rcases hv with rfl | b1
   ·rcases b0 with rfl | rfl | rfl | rfl<;>omega
   ·exact b1
  have b2:w∈({b,c,d,e}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hw b0⊢
   rcases hw with rfl | b2
   ·rcases b0 with rfl | rfl | rfl | rfl<;>omega
   ·exact b2
  exact az bc cd de h2 h3 u (by simpa using b0) v b1 w b2 uv vw (fun x hx=>ax x (Finset.mem_insert_of_mem hx))
private theorem bv {g:Table} {t:Bool} {a b c d e f:P}
  (ab:a<b) (bc:b<c) (cd:c<d) (de:d<e) (ef:e<f)
  (h1:g a b c=t) (h2:g b c d=t) (h3:g c d e=t) (h4:g d e f=t):
  ∀u∈({a,b,c,d,e,f}:Finset P), ∀v∈({a,b,c,d,e,f}:Finset P), ∀w∈({a,b,c,d,e,f}:Finset P),u<v->v<w->(∀x∈({a,b,c,d,e,f}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b3:b.val<c.val:=bc
 have br:c.val<d.val:=cd;have bx:d.val<e.val:=de;have cA:e.val<f.val:=ef
 have cB:u.val<v.val:=uv;have cC:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu
 rcases hu with rfl | b0
 ·simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  have b1:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·exact (ax b (by simp) ab ((bc.trans cd).trans vw)).symm
   ·exact (ax b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl | rfl | rfl<;>omega
  subst b1
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) cd)
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) (cd.trans de))
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
 ·have b1:v∈({b,c,d,e,f}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv b0⊢
   rcases hv with rfl | b1
   ·rcases b0 with rfl | rfl | rfl | rfl | rfl<;>omega
   ·exact b1
  have b2:w∈({b,c,d,e,f}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hw b0⊢
   rcases hw with rfl | b2
   ·rcases b0 with rfl | rfl | rfl | rfl | rfl<;>omega
   ·exact b2
  exact aA bc cd de ef h2 h3 h4 u (by simpa using b0) v b1 w b2 uv vw (fun x hx=>ax x (Finset.mem_insert_of_mem hx))
end OMA.bY
open OMA.bY in
theorem cy:OMA.aG.H2:=by
 classical
 dsimp only [OMA.aG.H2]
 intro g hp cD _ cE b1 b0 b2 b3 br
 by_contra bx
 have cF:I g:=by
  intro a b c d e ab bc cd de ⟨h1,h2,h3⟩
  apply cD;refine ⟨{a,b,c,d,e}, ?_, ?_⟩
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact ab;exact ab.trans bc;exact ab.trans (bc.trans cd);exact ab.trans (bc.trans (cd.trans de))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact bc;exact bc.trans cd;exact bc.trans (cd.trans de)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact cd;exact cd.trans de),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact de),Finset.card_singleton]
  ·exact fun x hx y hy z hz xy yz=>a4 hp (aA ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
 have cG:a9 g:=by
  intro a b c d e f ab bc cd de ef ⟨h1,h2,h3,h4⟩
  apply cE;refine ⟨{a,b,c,d,e,f}, ?_, ?_⟩
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl|rfl);exact ab;exact ab.trans bc;exact ab.trans (bc.trans cd);exact ab.trans (bc.trans (cd.trans de));exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact bc;exact bc.trans cd;exact bc.trans (cd.trans de);exact bc.trans (cd.trans (de.trans ef))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact cd;exact cd.trans de;exact cd.trans (de.trans ef)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact de;exact de.trans ef),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact ef),Finset.card_singleton]
  ·exact fun x hx y hy z hz xy yz=>a4 hp (bv ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
 have cB:a6 g:=by
  intro a b c d e f ac cd db ae ef fb ⟨t1,t2,f1,f2⟩
  apply bx;left
  refine ⟨a,b,{a,e,f,b},{a,c,d,b},ac.trans (cd.trans db),by simp,by simp,by simp,by simp, ?_, ?_, ?_, ?_, ?_⟩
  ·intro x hx;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)<;>
    exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
        by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
  ·exact az ae ef fb f1 f2
  ·exact az ac cd db t1 t2
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact ae;exact ae.trans ef;exact ae.trans (ef.trans fb)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact ef;exact ef.trans fb),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact fb),Finset.card_singleton]
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact ac;exact ac.trans cd;exact ac.trans (cd.trans db)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact cd;exact cd.trans db),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact db),Finset.card_singleton]
 have cC:a7 g:=by
  intro a b x d e f ax xb ad de ef fb ⟨t1,f1,f2,f3⟩
  apply bx;right
  refine ⟨a,b,{a,d,e,f,b},{a,x,b},ax.trans xb,by simp,by simp,by simp,by simp, ?_, ?_, ?_, ?_, ?_⟩
  ·intro u hu;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
   rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)<;>
    exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
        by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
  ·exact aA ad de ef fb f1 f2 f3
  ·exact bu ax xb t1
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact ad;exact ad.trans de;exact ad.trans (de.trans ef);exact ad.trans (de.trans (ef.trans fb))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact de;exact de.trans ef;exact de.trans (ef.trans fb)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact ef;exact ef.trans fb),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact fb),Finset.card_singleton]
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro y (rfl|rfl);exact ax;exact ax.trans xb),
     card_cons (by simp only [Finset.mem_singleton];rintro y rfl;exact xb),Finset.card_singleton]
 have cA:aj g:=⟨b1.1,b1.2,b0.1,b0.2.1,b0.2.2.1,b0.2.2.2,b2.1,b2.2,b3.1,b3.2,br.1,br.2⟩
 exact bs hp cF cG cB cC cA
end
section
namespace OMA.bZ
private abbrev P:=Fin 16
private abbrev Table:=P->P->P->Bool
private abbrev Clause:=Nat×Nat
private def O (g:Table):Prop:= ∀a b c d:P,a<b->b<c->c<d->(g a b c=g a b d/\g a b d=g a c d)\/(g a b c=g a b d/\g a c d=g b c d)\/(g a b d=g a c d/\g a c d=g b c d)
private def I (g:Table):Prop:= ∀a b c d e:P,a<b->b<c->c<d->d<e-> ¬(g a b c=true/\g b c d=true/\g c d e=true)
private def a9 (g:Table):Prop:= ∀a b c d e f:P,a<b->b<c->c<d->d<e->e<f-> ¬(g a b c=false/\g b c d=false/\g c d e=false/\g d e f=false)
private def a6 (g:Table):Prop:= ∀a b c d e f:P,a<c->c<d->d<b->a<e->e<f->f<b-> ¬(g a c d=true/\g c d b=true/\g a e f=false/\g e f b=false)
private def a7 (g:Table):Prop:= ∀a b x d e f:P,a<x->x<b->a<d->d<e->e<f->f<b-> ¬(g a x b=true/\g a d e=false/\g d e f=false/\g e f b=false)
private def aj (g:Table):Prop:=g 6 7 8=false/\g 7 8 9=false/\g 5 6 7=true/\g 8 9 10=true/\g 3 4 5=false/\g 10 11 12=false/\g 5 6 8=true/\g 7 9 10=true/\g 4 5 7=true/\g 8 10 11=true/\g 5 6 9=true/\g 6 9 10=true
private inductive T8 where
 | z
 | l (a b c d e f g h:Nat)
 | n (a b c d e f g h:T8)
private def T8.get (t:T8) (sh i:Nat):Nat:=
 match t with
 | .z=>0
 | .l a b c d e f g h=>
  match i&&&7 with
  | 0=>a | 1=>b | 2=>c | 3=>d | 4=>e | 5=>f | 6=>g | _=>h
 | .n a b c d e f g h=>
  let ab:=sh-3
  match (i>>>sh)&&&7 with
  | 0=>a.get ab i | 1=>b.get ab i | 2=>c.get ab i | 3=>d.get ab i
  | 4=>e.get ab i | 5=>f.get ab i | 6=>g.get ab i | _=>h.get ab i
private def c3:Nat->Nat
 | 3=>1 | 4=>4 | 5=>10 | 6=>20 | 7=>35 | 8=>56 | 9=>84
 | 10=>120 | 11=>165 | 12=>220 | 13=>286 | 14=>364 | 15=>455 | _=>0
private def c2:Nat->Nat
 | 2=>1 | 3=>3 | 4=>6 | 5=>10 | 6=>15 | 7=>21 | 8=>28
 | 9=>36 | 10=>45 | 11=>55 | 12=>66 | 13=>78 | 14=>91 | 15=>105 | _=>0
private def p (a b c:Nat):Nat:=c3 c+c2 b+a
open T8 in
private def bA:T8:=(n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)
private def aD (i:Nat):Nat:=(bA.get 3 (i>>>6)>>>((i&&&63)*12))&&&0xFFF
private def aa (i:Nat):Nat:=(aD i>>>8)&&&15
private def a1 (i:Nat):Nat:=(aD i>>>4)&&&15
private def a2 (i:Nat):Nat:=aD i&&&15
private def val (g:Table) (i:Nat):Bool:=g (Fin.ofNat 16 (aa i)) (Fin.ofNat 16 (a1 i)) (Fin.ofNat 16 (a2 i))
private theorem bk: ∀a b c:Fin 16,a<b->b<c->aa (p a.val b.val c.val)=a.val/\a1 (p a.val b.val c.val)=b.val/\a2 (p a.val b.val c.val)=c.val:=by
 decide+kernel
private theorem bi: ∀i:Fin 560,aa i.val<a1 i.val/\a1 i.val<a2 i.val/\a2 i.val<16/\p (aa i.val) (a1 i.val) (a2 i.val)=i.val:=by
 decide+kernel
@[simp] private theorem C (g:Table) (a b c:P) (ab:a<b) (bc:b<c):val g (p a.val b.val c.val)=g a b c:=by
 have h:=bk a b c ab bc
 unfold val
 rw [h.1,h.2.1,h.2.2]
 simp
private def pt (i:Nat):Nat:=Nat.shiftLeft 1 i
@[simp] private theorem Z (i j:Nat):(pt i).testBit j=decide (i=j):=by
 simp [pt,Nat.shiftLeft_eq,Nat.testBit_two_pow]
private theorem L (x:Nat):x&&&15<16:=by
 have h:x&&&15=x%16:=Nat.and_two_pow_sub_one_eq_mod x 4
 omega
private theorem U {x:Nat} (h:(x != 0)=true):x≠0:=by simpa using h
private def H (v:Nat->Bool) (c:Clause):Prop:= ∃i,(c.1.testBit i=true/\v i=true)\/(c.2.testBit i=true/\v i=false)
private def J (v:Nat->Bool) (s:Clause):Prop:=(∀i,s.1.testBit i=true->v i=true)/\(∀i,s.2.testBit i=true->v i=false)
private def R (v:Nat->Bool):Option Clause->Prop
 | none=>False
 | some s=>J v s
private def bG (v:Nat->Bool):Option (Option Clause)->Prop
 | none=>True
 | some none=>False
 | some (some s)=>J v s
private def F (o:Option Clause) (f:Clause->Option Clause):Option Clause:=
 match o with | none=>none | some s=>f s
private theorem G {v:Nat->Bool} {o:Option Clause} {f:Clause->Option Clause}
  (ho:R v o) (hf: ∀s,J v s->R v (f s)):R v (F o f):=by
 cases o with | none=>exact ho | some s=>exact hf s ho
private def ap (a b:Nat):Nat:=a^^^(a&&&b)
private def rem (c s:Clause):Clause:=(ap c.1 s.2,ap c.2 s.1)
private theorem bz {v:Nat->Bool} {c s:Clause}
  (hc:H v c) (hs:J v s):H v (rem c s):=by
 rcases hc with ⟨i,⟨hi,hv⟩ | ⟨hi,hv⟩⟩
 ·have hnot:s.2.testBit i=false:=Bool.eq_false_iff.mpr fun h=>by simpa [hv] using hs.2 i h
  exact ⟨i,Or.inl ⟨by simp [rem,ap,Nat.testBit_xor,hi,hnot],hv⟩⟩
 ·have hnot:s.1.testBit i=false:=Bool.eq_false_iff.mpr fun h=>by simpa [hv] using hs.1 i h
  exact ⟨i,Or.inr ⟨by simp [rem,ap,Nat.testBit_xor,hi,hnot],hv⟩⟩
private theorem aM (v:Nat->Bool): ¬H v (0,0):=by simp [H]
private theorem X {a b:Nat} (h:a&&&b≠0): ∃i,a.testBit i=true/\b.testBit i=true:=by
 by_contra! hall
 apply h
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
 cases ha:a.testBit i
 ·exact Or.inl rfl
 ·exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))
private theorem b8 {v:Nat->Bool} {s:Clause}
  (hs:J v s) (h:s.1&&&s.2≠0):False:=by
 obtain ⟨i,h1,h2⟩:=X h
 have e1:=hs.1 i h1;have e2:=hs.2 i h2;rw [e1] at e2;exact Bool.noConfusion e2
private def a8 (x:Nat):Nat:=
 let (x,r):=if x>>>512 != 0 then (x>>>512,512) else (x,0)
 let (x,r):=if x>>>256 != 0 then (x>>>256,r+256) else (x,r)
 let (x,r):=if x>>>128 != 0 then (x>>>128,r+128) else (x,r)
 let (x,r):=if x>>>64 != 0 then (x>>>64,r+64) else (x,r)
 let (x,r):=if x>>>32 != 0 then (x>>>32,r+32) else (x,r)
 let (x,r):=if x>>>16 != 0 then (x>>>16,r+16) else (x,r)
 let (x,r):=if x>>>8 != 0 then (x>>>8,r+8) else (x,r)
 let (x,r):=if x>>>4 != 0 then (x>>>4,r+4) else (x,r)
 let (x,r):=if x>>>2 != 0 then (x>>>2,r+2) else (x,r)
 if x>>>1 != 0 then r+1 else r
private theorem bC {v:Nat->Bool} {i:Nat} (h:H v (pt i,0)):v i=true:=by simpa [H] using h
private theorem bB {v:Nat->Bool} {i:Nat} (h:H v (0,pt i)):v i=false:=by simpa [H] using h
private theorem bg {v:Nat->Bool} {s:Clause} {i:Nat}
  (hs:J v s) (hi:v i=true):J v (s.1 |||pt i,s.2):=by
 refine ⟨fun j hj=> ?_,hs.2⟩
 simp only [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at hj
 exact hj.elim (hs.1 j) (fun e=>e▸hi)
private theorem bf {v:Nat->Bool} {s:Clause} {i:Nat}
  (hs:J v s) (hi:v i=false):J v (s.1,s.2 |||pt i):=by
 refine ⟨hs.1,fun j hj=> ?_⟩
 simp only [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at hj
 exact hj.elim (hs.2 j) (fun e=>e▸hi)
private theorem aX {v:Nat->Bool} {s:Clause} {m:Nat}
  (hs:J v s) (hm: ∀j,m.testBit j=true->v j=false):
  J v (s.1,s.2 |||m):=by
 refine ⟨hs.1,fun j hj=> ?_⟩
 rw [Nat.testBit_or,Bool.or_eq_true] at hj
 exact hj.elim (hs.2 j) (hm j)
private def W (a b:Nat):Nat:=((1<<<a)-1)<<<(c3 b+c2 a)
private def aE (b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>aE b c k (d+1) (acc |||pt (p b c d))
private def a0 (b c:Nat):Nat:=aE b c (15-c) (c+1) 0
private def aU:Nat->Nat
 | 2=>0x1
 | 3=>0xe
 | 4=>0x3f0
 | 5=>0xffc00
 | 6=>0x7fff00000
 | 7=>0xfffff800000000
 | 8=>0xfffffff00000000000000
 | 9=>0xfffffffff000000000000000000000
 | 10=>0x1fffffffffff000000000000000000000000000000
 | 11=>0xfffffffffffffe00000000000000000000000000000000000000000
 | 12=>0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
 | 13=>0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
 | 14=>0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 15=>0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | _=>0
private def aV:Nat->Nat
 | 0=>0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
 | 1=>0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
 | 2=>0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
 | 3=>0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
 | 4=>0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
 | 5=>0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
 | 6=>0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
 | 7=>0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
 | 8=>0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
 | 9=>0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
 | 10=>0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
 | 11=>0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 12=>0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | 13=>0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
 | _=>0
private theorem ak {a b j:Nat} (ha:a<b) (hb:b<16)
  (hj:(W a b).testBit j=true):
  ∃x:P,x.val<a/\j=p x.val a b:=by
 unfold W at hj
 rw [Nat.testBit_shiftLeft] at hj
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hj
 have ab:j-(c3 b+c2 a)<a:=by
  have h2:=hj.2
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h2
  exact h2
 exact ⟨⟨j-(c3 b+c2 a),by omega⟩,ab,by dsimp only;unfold p;omega⟩
private theorem aZ {b c j:Nat}: ∀k d acc,c<d->(k>0->d+k≤16)->(acc.testBit j=true-> ∃e:P,c<e.val/\j=p b c e.val)->(aE b c k d acc).testBit j=true-> ∃e:P,c<e.val/\j=p b c e.val:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab hj;exact ab hj
 | succ k ih=>
  intro d acc hd hle ab hj
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega) _ hj
  intro h
  rw [Nat.testBit_or,Z,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | rfl
  ·exact ab h
  ·have:=hle (by omega);exact ⟨⟨d,by omega⟩,hd,rfl⟩
private theorem al {b c j:Nat} (hc:c<16)
  (hj:(a0 b c).testBit j=true): ∃d:P,c<d.val/\j=p b c d.val:=
 aZ (15-c) (c+1) 0 (by omega) (by intro _;omega) (by simp) hj
private theorem aP {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h1:val g (p a b c)=true) (h2:val g (p b c d)=true):
  val g (p c d e)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pa pb pc hab ab] at h1;rw [C g pb pc pd ab ax] at h2
 rw [C g pc pd pe ax b0]
 cases h3:g pc pd pe; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private theorem aK {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h2:val g (p b c d)=true) (h3:val g (p c d e)=true):
  val g (p a b c)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pb pc pd ab ax] at h2;rw [C g pc pd pe ax b0] at h3
 rw [C g pa pb pc hab ab]
 cases h1:g pa pb pc; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private theorem aL {g:Table} (hm:I g)
  {a b c d e:Nat} (hab:a<b) (ab:b<c) (ax:c<d) (b0:d<e) (he:e<16)
  (h1:val g (p a b c)=true) (h3:val g (p c d e)=true):
  val g (p b c d)=false:=by
 let pa:P:=⟨a,by omega⟩;let pb:P:=⟨b,by omega⟩;let pc:P:=⟨c,by omega⟩
 let pd:P:=⟨d,by omega⟩;let pe:P:=⟨e,he⟩
 rw [C g pa pb pc hab ab] at h1;rw [C g pc pd pe ax b0] at h3
 rw [C g pb pc pd ab ax]
 cases h2:g pb pc pd; · rfl
 ·exact (hm pa pb pc pd pe hab ab ax b0 ⟨h1,h2,h3⟩).elim
private def au (pos b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>
  let ab:=if pos.testBit (p b c d) then acc |||a0 c d else acc
  au pos b c k (d+1) ab
private def av (pos a b:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,x,acc=>
  let ab:=if pos.testBit (p x a b) then acc |||W x a else acc
  av pos a b k (x+1) ab
private def aw (pos b c:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,d,acc=>
  let ab:=if pos&&&a0 c d != 0 then acc |||pt (p b c d) else acc
  aw pos b c k (d+1) ab
private def ay (pos a b:Nat):Nat->Nat->Nat->Nat
 | 0, _,acc=>acc
 | k+1,x,acc=>
  let ab:=if pos&&&W x a != 0 then acc |||pt (p x a b) else acc
  ay pos a b k (x+1) ab
private def aB (pos a b c:Nat):Nat:=
 let mL:=W a b
 let mR:=a0 b c
 let ab:=pos&&&mL
 let ax:=pos&&&mR
 let acc:=if ab != 0 then mR else 0
 let acc:=if ax != 0 then acc |||mL else acc
 let acc:=if ax != 0 then au pos b c (15-c) (c+1) acc else acc
 let acc:=if ab != 0 then av pos a b a 0 acc else acc
 let acc:=if pos&&&aV c != 0 then aw pos b c (14-c) (c+1) acc else acc
 if pos&&&aU a != 0 then ay pos a b (a-1) 1 acc else acc
private theorem bl {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c)
  (hv:val g (p a b c)=true):
  ∀k d acc,c<d->(k>0->d+k≤16)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(au pos b c k d acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab;exact ab
 | succ k ih=>
  intro d acc hd hle ab
  have ax:d<16:=by have:=hle (by omega);omega
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hbit
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨e,b1,rfl⟩:=al ax hj
    exact aP hm hab b0 hd b1 e.isLt hv (hp _ hbit)
  ·exact ab j hj
private theorem bm {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀k x acc,(k>0->x+k≤a)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(av pos a b k x acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ ab;exact ab
 | succ k ih=>
  intro x acc hle ab
  have ax:x<a:=by have:=hle (by omega);omega
  apply ih (x+1) _ (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hbit
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨y,b1,rfl⟩:=ak ax (by omega) hj
    exact aK hm b1 ax hab b0 hc (hp _ hbit) hv
  ·exact ab j hj
private theorem bn {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (ax:b<c)
  (hv:val g (p a b c)=true):
  ∀k d acc,c<d->(k>0->d+k≤15)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(aw pos b c k d acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ _ ab;exact ab
 | succ k ih=>
  intro d acc hd hle ab
  have b3:d<15:=by have:=hle (by omega);omega
  apply ih (d+1) _ (by omega) (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·rw [Z,decide_eq_true_eq] at hj;subst j
    obtain ⟨idx,b2,b1⟩:=X (U hne)
    obtain ⟨e,b0,rfl⟩:=al (by omega) b1
    exact aL hm hab ax hd b0 e.isLt hv (hp _ b2)
  ·exact ab j hj
private theorem bo {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (b0:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀k x acc,(k>0->x+k≤a)->(∀j,acc.testBit j=true->val g j=false)-> ∀j,(ay pos a b k x acc).testBit j=true->val g j=false:=by
 intro k;induction k with
 | zero=>intro _ _ _ ab;exact ab
 | succ k ih=>
  intro x acc hle ab
  have ax:x<a:=by have:=hle (by omega);omega
  apply ih (x+1) _ (by intro _;have:=hle (by omega);omega)
  intro j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·rw [Z,decide_eq_true_eq] at hj;subst j
    obtain ⟨idx,b2,b1⟩:=X (U hne)
    obtain ⟨y,b3,rfl⟩:=ak ax (by omega) b1
    exact aL hm b3 ax hab b0 hc (hp _ b2) hv
  ·exact ab j hj
private theorem bb {g:Table} (hm:I g) {pos:Nat}
  (hp: ∀i,pos.testBit i=true->val g i=true)
  {a b c:Nat} (hab:a<b) (ax:b<c) (hc:c<16)
  (hv:val g (p a b c)=true):
  ∀j,(aB pos a b c).testBit j=true->val g j=false:=by
 unfold aB;dsimp only
 have h1: ∀j,(if (pos&&&W a b) != 0 then a0 b c else 0).testBit j=true->val g j=false:=by
  intro j hj;split at hj
  ·rename_i hne
   obtain ⟨k,b2,b1⟩:=X (U hne)
   obtain ⟨x,b3,rfl⟩:=ak hab (by omega) b1
   obtain ⟨d,b0,rfl⟩:=al hc hj
   exact aP hm b3 hab ax b0 d.isLt (hp _ b2) hv
  ·simp at hj
 have h2: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&a0 b c) != 0 then acc |||W a b else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·rename_i hne
   rw [Nat.testBit_or,Bool.or_eq_true] at hj
   rcases hj with hj | hj
   ·exact ab j hj
   ·obtain ⟨k,b2,b1⟩:=X (U hne)
    obtain ⟨d,b0,rfl⟩:=al hc b1
    obtain ⟨x,b3,rfl⟩:=ak hab (by omega) hj
    exact aK hm b3 hab ax b0 d.isLt hv (hp _ b2)
  ·exact ab j hj
 have h3: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&a0 b c) != 0 then au pos b c (15-c) (c+1) acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bl hm hp hab ax hv (15-c) (c+1) acc (by omega) (by intro _;omega) ab j hj
  ·exact ab j hj
 have h4: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&W a b) != 0 then av pos a b a 0 acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bm hm hp hab ax hc hv a 0 acc (by intro _;omega) ab j hj
  ·exact ab j hj
 have h5: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&aV c) != 0 then aw pos b c (14-c) (c+1) acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bn hm hp hab ax hv (14-c) (c+1) acc (by omega) (by intro _;omega) ab j hj
  ·exact ab j hj
 have h6: ∀acc,(∀j,acc.testBit j=true->val g j=false)->
   ∀j,(if (pos&&&aU a) != 0 then ay pos a b (a-1) 1 acc else acc).testBit j=true->val g j=false:=by
  intro acc ab j hj;split at hj
  ·exact bo hm hp hab ax hc hv (a-1) 1 acc (by intro _;omega) ab j hj
  ·exact ab j hj
 exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))
private def addLit (s:Clause) (v:Nat) (sign:Bool):Option Clause:=if v<560 then
  let b:=pt v
  if sign then
   if s.2&&&b != 0 then none
   else if s.1&&&b != 0 then some s
   else
    let p':=s.1 |||b
    let n':=s.2 |||aB s.1 (aa v) (a1 v) (a2 v)
    if p'&&&n' != 0 then none else some (p',n')
  else
   if s.1&&&b != 0 then none
   else some (s.1,s.2 |||b)
 else some s
private theorem K {g:Table} (hm:I g) {s:Clause} {v:Nat} {sign:Bool}
  (hs:J (val g) s) (hv:val g v=sign):R (val g) (addLit s v sign):=by
 unfold addLit;dsimp only
 split
 ·rename_i hlt
  cases sign
  ·simp only [Bool.false_eq_true,ite_false]
   split
   ·rename_i hne
    obtain ⟨k,h1,h2⟩:=X (U hne)
    rw [Z,decide_eq_true_eq] at h2;subst k
    have:=hs.1 v h1;rw [hv] at this;exact Bool.noConfusion this
   ·exact bf hs hv
  ·simp only [ite_true]
   split
   ·rename_i hne
    obtain ⟨k,h1,h2⟩:=X (U hne)
    rw [Z,decide_eq_true_eq] at h2;subst k
    have:=hs.2 v h1;rw [hv] at this;exact Bool.noConfusion this
   ·split
    ·exact hs
    ·have hc:=bi ⟨v,hlt⟩
     have b0:val g (p (aa v) (a1 v) (a2 v))=true:=by rw [hc.2.2.2];exact hv
     have ax:=bg hs hv
     have ab:=aX ax (bb hm hs.1 hc.1 hc.2.1 hc.2.2.1 b0)
     split
     ·rename_i hne;exact b8 ab (U hne)
     ·exact ab
 ·exact hs
open T8 in
private def bp:T8:=(l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def ai (idx:Nat):Nat:=(bp.get 0 (idx>>>5)>>>((idx&&&31)*8))&&&0xFF
private def E (b0 b1 b2 b3:Bool):Nat:=(if b0 then 1 else 0) |||(if b1 then 2 else 0) |||(if b2 then 4 else 0) |||(if b3 then 8 else 0)
private theorem bq: ∀m:Fin 16,(m.val=0\/m.val=1\/m.val=3\/m.val=7\/m.val=15\/m.val=14\/m.val=12\/m.val=8)-> ∀p4 n4:Fin 16,(m.val&&&p4.val=p4.val)->(((15^^^m.val)&&&n4.val)=n4.val)->
    let r:=ai (p4.val*16+n4.val)
    r≠255/\(m.val&&&(r&&&15)=(r&&&15))/\(((15^^^m.val)&&&(r>>>4))=(r>>>4)):=by
 decide+kernel
private theorem bd: ∀p4 n4:Fin 16,
   let r:=ai (p4.val*16+n4.val)
   r≠255->((r&&&15)&&&p4.val=p4.val)/\((r>>>4)&&&n4.val=n4.val)/\r>>>4<16:=by
 decide+kernel
private theorem aY {g:Table} (hp:O g) {a b c d:P}
  (ab:a<b) (bc:b<c) (cd:c<d):
  let m:=E (g a b c) (g a b d) (g a c d) (g b c d)
  m=0\/m=1\/m=3\/m=7\/m=15\/m=14\/m=12\/m=8:=by
 have h:=hp a b c d ab bc cd
 cases e0:g a b c<;>cases e1:g a b d<;>cases e2:g a c d<;>cases e3:g b c d<;>simp_all [E]
private def M (s:Clause) (mask bit i:Nat) (sign:Bool):Option Clause:=if mask&&&bit != 0 then addLit s i sign else some s
private theorem T {g:Table} (hm:I g) {s:Clause} {mask bit i:Nat} {sign:Bool}
  (hs:J (val g) s) (himp:mask&&&bit≠0->val g i=sign):
  R (val g) (M s mask bit i sign):=by
 unfold M;split
 ·rename_i hne;exact K hm hs (himp (U hne))
 ·exact hs
private def af (s:Clause) (w:Nat):Option Clause:=
 let a:=(w>>>12)&&&15;let b:=(w>>>8)&&&15
 let c:=(w>>>4)&&&15;let d:=w&&&15
 if a<b/\b<c/\c<d then
  let i0:=p a b c;let i1:=p a b d;let i2:=p a c d;let i3:=p b c d
  let p4:=E (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
  let n4:=E (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
  let r:=ai (p4*16+n4)
  if r==255 then none
  else
   let np:=(r&&&15)^^^p4
   let nn:=(r>>>4)^^^n4
   F (M s np 1 i0 true) fun s=>
   F (M s np 2 i1 true) fun s=>
   F (M s np 4 i2 true) fun s=>
   F (M s np 8 i3 true) fun s=>
   F (M s nn 1 i0 false) fun s=>
   F (M s nn 2 i1 false) fun s=>
   F (M s nn 4 i2 false) fun s=>
   M s nn 8 i3 false
 else some s
private theorem bj {b0 b1 b2 b3 q0 q1 q2 q3:Bool}
  (h0:q0=true->b0=true) (h1:q1=true->b1=true)
  (h2:q2=true->b2=true) (h3:q3=true->b3=true):
  (E b0 b1 b2 b3&&&E q0 q1 q2 q3)=E q0 q1 q2 q3:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases q0<;>cases q1<;>cases q2<;>cases q3<;>simp_all [E]
private theorem b5 {b0 b1 b2 b3 q0 q1 q2 q3:Bool}
  (h0:q0=true->b0=false) (h1:q1=true->b1=false)
  (h2:q2=true->b2=false) (h3:q3=true->b3=false):
  ((15^^^E b0 b1 b2 b3)&&&E q0 q1 q2 q3)=E q0 q1 q2 q3:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>cases q0<;>cases q1<;>cases q2<;>cases q3<;>simp_all [E]
private theorem Y (b0 b1 b2 b3:Bool):E b0 b1 b2 b3<16:=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>decide
private theorem aO: ∀m x:Fin 16,m.val&&&x.val=x.val->(x.val&&&1≠0->m.val&&&1≠0)/\(x.val&&&2≠0->m.val&&&2≠0)/\(x.val&&&4≠0->m.val&&&4≠0)/\(x.val&&&8≠0->m.val&&&8≠0):=by
 decide+kernel
private theorem aQ (b0 b1 b2 b3:Bool):((E b0 b1 b2 b3&&&1≠0->b0=true)/\(E b0 b1 b2 b3&&&2≠0->b1=true)/\(E b0 b1 b2 b3&&&4≠0->b2=true)/\(E b0 b1 b2 b3&&&8≠0->b3=true))/\(((15^^^E b0 b1 b2 b3)&&&1≠0->b0=false)/\((15^^^E b0 b1 b2 b3)&&&2≠0->b1=false)/\((15^^^E b0 b1 b2 b3)&&&4≠0->b2=false)/\((15^^^E b0 b1 b2 b3)&&&8≠0->b3=false)):=by
 cases b0<;>cases b1<;>cases b2<;>cases b3<;>decide
private theorem V {a b bit:Nat} (ab:a&&&b=b) (h:(a^^^b)&&&bit≠0):a&&&bit≠0:=by
 intro h0
 have hb:b&&&bit=0:=by
  rw [<-ab,Nat.and_assoc,Nat.and_comm b bit,<-Nat.and_assoc,h0,Nat.zero_and]
 rw [Nat.and_xor_distrib_right,h0,hb] at h;exact h rfl
private theorem aI {g:Table} (hp:O g) (hm:I g)
  {s:Clause} (hs:J (val g) s) (w:Nat):R (val g) (af s w):=by
 unfold af;dsimp only
 split
 ·rename_i hord
  let pa:P:=⟨(w>>>12)&&&15,L _⟩
  let pb:P:=⟨(w>>>8)&&&15,L _⟩
  let pc:P:=⟨(w>>>4)&&&15,L _⟩
  let pd:P:=⟨w&&&15,L _⟩
  have ab:pa<pb:=hord.1;have bc:pb<pc:=hord.2.1;have cd:pc<pd:=hord.2.2
  have e0:=C g pa pb pc ab bc
  have e1:=C g pa pb pd ab (bc.trans cd)
  have e2:=C g pa pc pd (ab.trans bc) cd
  have e3:=C g pb pc pd bc cd
  let p4:=E (s.1.testBit (p pa.val pb.val pc.val)) (s.1.testBit (p pa.val pb.val pd.val))
    (s.1.testBit (p pa.val pc.val pd.val)) (s.1.testBit (p pb.val pc.val pd.val))
  let n4:=E (s.2.testBit (p pa.val pb.val pc.val)) (s.2.testBit (p pa.val pb.val pd.val))
    (s.2.testBit (p pa.val pc.val pd.val)) (s.2.testBit (p pb.val pc.val pd.val))
  let m:=E (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
  have bx:=aY hp ab bc cd
  have cC:(m&&&p4)=p4:=bj (fun h=>e0▸hs.1 _ h) (fun h=>e1▸hs.1 _ h) (fun h=>e2▸hs.1 _ h) (fun h=>e3▸hs.1 _ h)
  have cB:((15^^^m)&&&n4)=n4:=b5 (fun h=>e0▸hs.2 _ h) (fun h=>e1▸hs.2 _ h) (fun h=>e2▸hs.2 _ h) (fun h=>e3▸hs.2 _ h)
  have br:=bq ⟨m,Y _ _ _ _⟩ bx ⟨p4,Y _ _ _ _⟩ ⟨n4,Y _ _ _ _⟩ cC cB
  have ax:=bd ⟨p4,Y _ _ _ _⟩ ⟨n4,Y _ _ _ _⟩ br.1
  have b3:=(aQ (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
  have b2:=(aQ (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
  have b1:=aO ⟨m,Y _ _ _ _⟩ ⟨ai (p4*16+n4)&&&15,L _⟩ br.2.1
  have cA:15^^^m<16:=Nat.xor_lt_two_pow (n:=4) (by decide) (Y _ _ _ _)
  have b0:=aO ⟨15^^^m,cA⟩ ⟨ai (p4*16+n4)>>>4,ax.2.2⟩ br.2.2
  split
  ·rename_i h255;exact br.1 (beq_iff_eq.mp h255)
  ·refine G (T hm hs fun h=>e0.trans (b3.1 (b1.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e1.trans (b3.2.1 (b1.2.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e2.trans (b3.2.2.1 (b1.2.2.1 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e3.trans (b3.2.2.2 (b1.2.2.2 (V ax.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e0.trans (b2.1 (b0.1 (V ax.2.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e1.trans (b2.2.1 (b0.2.1 (V ax.2.1 h)))) fun s hs=> ?_
   refine G (T hm hs fun h=>e2.trans (b2.2.2.1 (b0.2.2.1 (V ax.2.1 h)))) fun s hs=> ?_
   exact T hm hs fun h=>e3.trans (b2.2.2.2 (b0.2.2.2 (V ax.2.1 h)))
 ·exact hs
private def a5 (s c:Clause):Option (Option Clause):=
 let r:=rem c s
 if r.1==0&&r.2==0 then some none
 else if r.2==0 then
  let i:=a8 r.1
  if r.1==pt i then some (addLit s i true) else none
 else if r.1==0 then
  let i:=a8 r.2
  if r.2==pt i then some (addLit s i false) else none
 else none
private theorem aJ {g:Table} (hm:I g) {s c:Clause}
  (hs:J (val g) s) (hc:H (val g) c):bG (val g) (a5 s c):=by
 have hr:=bz hc hs
 unfold a5;dsimp only
 generalize b3:rem c s=r at hr⊢
 rcases r with ⟨p',n'⟩;dsimp only
 split
 ·rename_i h0
  simp only [Bool.and_eq_true,beq_iff_eq] at h0
  rw [h0.1,h0.2] at hr;exact aM _ hr
 ·split
  ·rename_i hn0;have ax:n'=0:=beq_iff_eq.mp hn0
   split
   ·rename_i hp;have b2:p'=pt (a8 p'):=beq_iff_eq.mp hp
    rw [b2,ax] at hr
    have ha:=K hm hs (bC hr)
    cases ab:addLit s (a8 p') true<;>rw [ab] at ha<;>exact ha
   ·trivial
  ·split
   ·rename_i hp0;have b0:p'=0:=beq_iff_eq.mp hp0
    split
    ·rename_i hn;have b1:n'=pt (a8 n'):=beq_iff_eq.mp hn
     rw [b0,b1] at hr
     have ha:=K hm hs (bB hr)
     cases ab:addLit s (a8 n') false<;>rw [ab] at ha<;>exact ha
    ·trivial
   ·trivial
open T8 in
private def bt:T8:=(n
(n (l 0x82584969fdace9ba6af65f69de8a58d1d3a6948531662d18362500da77801369c0da77be0a91268588d140169ce6bf3af53b6a475f6722d5c698a4148c526c978b9b662f2063125818c49105132426af7bc369cde26af3795a6978571a62c0169dea7b6af26e98bd 0x531e62e5e67ad67b36ac12345681884d65d68ac8e59162196247005a7bd5c697b6bf36f93a695800491581369de4a0d9141269cea7f2f7a6e97bd9ba6b365d68bc576722e9ecabd5f62af26f9cde0049a74016cde979a736163245825848c0123699be6b78269def 0x4204c911857244f1a92d4d697b86589225f6cde575b2294c697b00492242369ef5fa76ad2857344e9a51423456f9b65ef00126cd4184c925d67ac049a7be0a912367f3af63c968b1a737bd5d698b0da73be5e68bd0048fbe3ec69da7f2b7a2a934767f7aac069cde 0x9a737a2a93570049bbdafdebc01a77bd5d697b468991e06123586589161932584a9a521062314529a5e2196235004da780139ef82a44e20a91365f672ac01236f0d1a7340369cd0049a7c09cdef46099161a92584f1a12d2a6947a7f6af00139de19e2f342369de 0x49b7a5d6abc0048e755c697a9bb5e2c39abcd19eaf352a39575fa2af40129ef575b1e819cdef00677be1a9357005b7bd1b682482a45a013cdef97da7395e9d8b53169ed5d6c8b979a2b009abde535a5f29feacd26b37be0a9236004a77918264708db7bc0129cd 0x82a4da209312808d16253c594b571a6ad3d7a4c4a9a4de6c97ab08d15b4012cde9799f3423456e0048d5867acde4588d152a394704da7340169cd8184d141269cf86a48d81269cd5fa72b4019cde86a4d617fcebd19ef7bc069cef0048f393b68474a9a5603456ef 0x8aa4d617e9d8ba7faaf25e679d8a58d157fcdbe4a9a55d3b6947a7f6afa2c357b871891e3c6479049a7793a69784e9a51e6f97de00737bd185723004f3be3e98bd04915b00123cf0da737c36cdef97da7363dc48a8f2522a5e6abd979ab359fceab82584a00369ef 0x4a0d91c139def04da7380139ce005a6f001369f529a5629fcabe0d15b3e6fe7bd579b62e3d948a0e737bc039def8f6522c09abcd8a591614d5a7c8b0d1580136ef53165ec01236e8f2522c3469de57671ee3d98bc575a6f002369f4ed69212c583b004da76192478) (l 0x26b7bc9abcef8b64e293b8a4783244995d698a571a5e0348acd4ad68e22a93458a58d5d3c794b009a7342357bc97d9f3908571200495be5f6ace0048f7d3b6a489759e701369bc04915b80123cd048e7783456de468a51c02369e8ba5a341239cd5fa2b357f8ade 0x82449214c79ab870c9652d597b04e73794e69bd005b3bc169cef469a4d012456d005a77c169def01b37bc0126ce53166ad7e9cbd53a762e29637800f37be5f6ade00da73c3469df0d167bc01236c8fda7395d69ab8ff9a754d597b0e6af783469ce08da73e2d968c 0x48db63fd69c048f7bc2369cd08da6f0126cde004f37a2c63478b191e52a693819e2b363fe9ab0d162b63fe69c4a0d95c0269ce8b24da823cdef08e73bc239def4ada9221a9247048da7812369f4ace95e3e9acd4a8d91c01239f4f5b15c0269cf0049a70016cdf 0x979a2b4069cdf8f9a7354d5a7b4b0e6283459de575b1ec01256c4b0e62e3e659da7faaf43456ce00e737a3a946800da7383459ce4f1612e2a93680a6b7be6d98ac9ba62b52d6c57004962619245841448d02347895ff7aad18253409a73bd0a69575316a2d2a6934 0x5a73780139df469a4966fe9cd87189e55b697887589e40169cf87189152c497b87589252c457b86589e012456f46ce0963d968b04d16241369cf004f7bc3459cd004e7363fc6de049b37d4d598b9bf1f794d5a8b19eb7be3ed69c0d15b343469cf0d277bd2a6945 0x8f726ad2c684ba7b6af61c9236048da7019adef066b378126cef049a77d3b6a454ada11e3d9abc8f25aad3dab484ada91d5f698a8fe6b7a0931265fb36ad3b694853572ae3d968a8f715ea0c116904da77c136cdf04da7bd2d7a4c97d9e794e79bd8f195ec12356e 0x8b18d263c657900db3783579de9b25e299fcdab9bf9eae2934788a4d9e00269de8a4d160013456008f7be063145009a6f0269cdf82a44d401239c0048e7829cdef0a6af78268cde08e73793d684b004b3bc02369c8708da40239cd82a48e01239ce8fa6af51a3947 0xa6af355e6d8c531a62c23469d08d5e240269ef08da77d3c59488b595f0678bde9ba5e2d2c594a19eaf3d5e6dab0049b7e6fd7be8b191ed4c578b4f1e92d1a29379b65e30678bcf4e9a55e5f679d9b66af00269df8fb66ae6ed7ab8f7115a2d34560d15b7c136cde) (l 0x8b18d140126cf9719ead2d4c8a830c49034cdef8b4d6722d345957a722e3f69de00da77e3c645926af37e5e68bc8f996715e69bc53565f15d697c8a58d200126894b5a95d3b8a454f5b22a0c92368b65a2a09214800a77bd1823454208c502368ad46899162a9348 0x4f5e52e1c6579539f2b63c647b4b5e52c13456e08db37c368bde0d1737a3a945886589612a6978469a49e3c945b4b5a4e26d978b4b1e8ee6dc78b8658d163d649c048db7d29347883244da3c968a004e73c3458ac8b711595e9dac19eaf7867abce536722d4d5c8a 0x4b0e95d3b57484b4e95c01269e4b0e6ad0a69124b1662e2e657c9b65e2801257983184963fcbde8b195ee2d65798f595f0129def4b1e92c678cdf4f5722a1c62354b1e52e1d938a8770da69dcabc0da2f34357abc0d5eb7a5d9abc4ada51d09137804d5ef013579c 0x19e33792a3958008e77a3a96788b0d5e8235ade009b37c26cdef4ed691e2c96ab008e7382369ce00b37be2dc3698b65a2d2b3845048e73d2b3a47008e7bd0a19234acd91e1c926a04daaf20c1239870c9a436abcd87709a55b697a9ba5eb412369d4eda95e2c938a 0x8d5e74012def0a6af3d3d574b8b995f53c574b865895d7ecd8b8b58de401256e8b591e62d647c4b5662dafdebe004a77d4d798c5fe72f826abcd08dab356fde7800495b423479c048db341269bc8b0d5e4236cde009b37a5c679b8b0d1e40123de5bf35e14c698a 0x8d15b15e6c8b4b0e5ee3f659c4b4e6292d498b535a62d2d398b8b8d6b52c397a8e591e23e65ad0049e255e6c8d579b22809acde00db3be3fe6cd8b8d6762e34560d1a7be2c34594b5a92d2b68344f2292d5d697a04962b54c8a7b04a6af21c925a0066af002369d 0x9ba5e354c598a97d9e70169cdf579b2ac13456f9bf67395e9cab4f5a52d4d69bc4f5b1155f69de8f71a2a1d32594b165ee1932788f596723dc4598fda7363d64590048e266ec7ad9b71e2a4d6abc57dba762e649d4f525ed5f6ecd535662a6dc7ab9bf2f794a5978 0x48d5b23e657d048db39183524825855d081524469a56039acde4b5e8f0127abc05b37bc1236cf04d16711a394546ce114345ade4b569f23e649d4b525ec1236ef87189255fdeab4b515ed5fcdab9b65eae296478575a630678ace066af7819abcd86a4da15e69bd) (l 0xda6f00123bc420d44a0963574f5652d3d598b4b15d2d2b7a484f166292a693597d9f361d6579048de7412356d048daf16dbc784f5712a1c33698a595e13d9c698724e2a1d938b04e2b352b6948864d1601236de535e6294d7cab8658d5c1579de4ad69214d7c8b 0x86a49150a1245575a6b12d583b0496b3a2b93474ad5ce21a9257049b7bd2d583c048d6253d584c5febaf66f98ae579a5ea0a91255fab6f26f98ac5feb37868adef8fe5a292b6a458b64dad4d578b8b18de4236cef469a4a12c694b4ada4d17f9cbd4b571292d3b57 0xa737a2ec36908da2b108361404b37bd3d684c4ace15e1a92384b4e96e0931240da337a3e968d8f65a323e96bd4b5ad221c926b8fa5ab63ec9ad9bb1e352a3648468d9153d6c474f5a91e2d936a86a48d508124582451617eacbd4288d16091236048eaf12dab48 0x115b3426789c8b4d5f14c578a531a6ae3fe9ac9bf9eb0368acd818c9151a69378b0e6ae2c36ab8b8da722d369c4648de2293578870915a2dc36a468d91e0c21398188514026cef08daaf11a294546c991c235ace09aaf78235adf095e77a2a96784b0e96e3c947b 0x9a2b34068acd42449e0235acd00673be2ed68c00d1e261d237982584d4026def08d5f34678cef0a6afbd4e8a56026afbc67abef19e2fbd2d594b535e6f12b6a3700515b63d9456095e7359fcdbe8b192262c638987095e62c34898718da61c62690d1aaf036789c 0x8fdb3790836128b991f22e64ad4f529f14d5c7a08d1b793c497b8b592722d63494b5ad1c0126bc8a58d1a3fd6ce535b22801246c4b5a62a5e98ac5356a314d8a7c57671e94d597a008f3be9fcabd9719e252c698b0d22b3a3d969c82a49a13d6a5708e2b36086345 0x4e6af013678904d5e24124789049162412356f00e6af12d793b4b5e8ed2c693b5fa76b26ed7ac4b1e4ecabcdef83185a413459d8718d265f6abe04d673413456c04d15b55e6d9c8fb51715fceab8f591715ecdab9bb6af23d945b870c958358acd4b4f22a0c6123 0x57672283458ae04d6b7a3e64ad4b529f01246de8f991754d5c8b048f3be3ec45d9b71e265e679c8fa5a2a3d65798f2515a2c657986a49a20612455bb35e15e698d579a6295d697856e29e14c57ab469a55d1a69244188d15061345418491439adef08e6af023579c) (l 0xd1a2b435abcd571aa2c136cef0d9eaf0157abc468e49c369bcd870d5e61c938b04e2b381357ce8658d1c12379c004d5ba3e647c8f192ad3c594a4b55d2c013579004db793c598b57e76ac03456f420d8901359de8724daa1a934586588e26fc9de04916703459cf 0x4ad68d25e6abc8f195ea3e657c8b192ae5e67ac19f37bd2c594883195e52d5c8a00db37e6cb7ab4b0e51c678bce53566f24d9abc8b6515a3d647c8f591e41357cd055e7352b69384f5ad1c126789874c9e43579df0d5e7361c93698f255e8013cdf864c921183624 0x4a6f353d574c579a5f52b6a344b1a92d2c6a5b4b1a91d3d8a4b4a8d9162c93ab4688d160c936a4ad691d2d6c47026f7bd18234700516262d948a4b5a91d2d6a5b42cda680368ac008d6254d5abc4eda1140456ce0d9e2fa6ec78b429a4a15d9c89535e62d2c594b 0x8724a2a6e98ac8724aac1236ac4f1a91d3c6a5b4b56ce21c925b52d69e12b683753561ec1258ac0496af12d5a38579a6b61d925a52da5e023469c08d1a7a6ec7ab066af38129bcea7b2af0125acd4ad68de1d925b4b16ce22b93454ad60dd3d6a4b4f5a96c034589 0x4b5a12d2d684c4b1a11e6d97ac87649ad2c6b488f65af10a1925049ab3a3d96ab870caad7ebc8d0daaf3a3ec6ab4b5a920126abc87726ae1dc26a8f71aac12469d8fb5a301268ad004db34126acd579a6315e6d8a83051592c8a4b8764a293d6b579be6f792d8a4b 0x4a6f02357ce4a8d95e3ca58b575a9f21622358ae59e0129bde8f25a6c1239ef008e73e3dc68b8b24e2e2e968a8b25a2e2c968a460d9160c23690d162740239df048e77c268ade42449622d938b4f22d1e09245882a45212c498b0d2737919345804da2b23ec68a 0xa6af12d3c57832448e3f9cde4f1ad222d96bc8ee515829acde4f5612e3c946953161ee19647808d16702359de8e595e21c2379099e2b023459d08d6734258cde4588cd63c95798708ead0a134582484da2ec9ad9ba6af11a29360a6af3a2e96bd4f5ad222c936b 0x22d357a8fb66b20c31294b4edaa2d35795f6722a2d358a4b4f1a4023cde4248de039acef8b8e6b63fe9cd0e6b37d5b6a7809a6f365d67ab095e738257abc8bb1ab53d6a488f7116a2e369d4a0d99c123cdf4f1a5222dc6ab) z z z)
z
z
z
z
z
z
z)
open T8 in
private def bw:T8:=(n (l 0x345969ce45899ade69ef69bd569d9cdf7bcf234b39cd7bcd45ab36de9adf36cd169c236c268969cf7abc269a369e59cd678b24574bcd38ab23453458457b9ace01239acd27890134269d34788bcd458b236a47892347cdef69de9cefbcef2368016913690136126948ab246945789cde47ab69cd269c78ab12362369369d369c 0x45bc34571256457cbcdfabce48ac9bcd69df356d26cd0156469a9acf145719ac239d6abd89bd23483678457a24ab013923582356126c156c356824786abc6cde459a357812399bdf9def7bde6acd0146368a2346abde569e78ad36ef03697ade78ac13562359bdef8abcabcd0126579c239c0124bcde79cd8abd0348139c3469 0x678d3bcdacde136d56ab069c67ad356f5abc356c456924581368129d26de57cd57adacdf8abe34ab37ab123c389a489a57ac7acf0356369f29ac39bc67ab0269129c12469bef45bd09ac569b29ad123447bc6cdf345c019c234c59ac134569bc245678bc3467036c3589568b039c346c58ab7acd7abd569c9aef6cef356e39ef 0x356936cf36ce39ceabcf0246349c39ac369a58ad578a1468567b124519cd36ac478a7abf47bd239e09ab479b79bc78bd25899abd6bcd03452459236d79bd679d36bc678c357a38bd569f37895acd 0 0 0 0) z z z z z z z)
private def aC (i:Nat):Nat:=(bt.get 6 (i>>>5)>>>((i&&&31)*26))&&&0x3FFFFFF
private def aF (i:Nat):Nat:=(bw.get 3 (i>>>6)>>>((i&&&63)*16))&&&0xFFFF
private def ah:Clause:=(1,1)
private theorem an (v:Nat->Bool):H v ah:=by
 cases h:v 0
 ·exact ⟨0,Or.inr ⟨by decide,h⟩⟩
 ·exact ⟨0,Or.inl ⟨by decide,h⟩⟩
private def am (w:Nat):Clause:=
 let tag:=w>>>24
 let a:=(w>>>20)&&&15;let b:=(w>>>16)&&&15;let c:=(w>>>12)&&&15
 let d:=(w>>>8)&&&15;let e:=(w>>>4)&&&15;let f:=w&&&15
 if tag==0 then
  if a<b/\b<c/\c<d/\d<e/\e<f then
   (pt (p a b c) |||pt (p b c d) |||pt (p c d e) |||pt (p d e f),0)
  else ah
 else if tag==1 then
  if a<c/\c<d/\d<b/\a<e/\e<f/\f<b then
   (pt (p a e f) |||pt (p e f b),pt (p a c d) |||pt (p c d b))
  else ah
 else if tag==2 then
  if a<c/\c<b/\a<d/\d<e/\e<f/\f<b then
   (pt (p a d e) |||pt (p d e f) |||pt (p e f b),pt (p a c b))
  else ah
 else ah
private theorem b7 {g:Table} (b0:a9 g) (ab:a6 g) (ax:a7 g)
  (w:Nat):H (val g) (am w):=by
 unfold am;dsimp only
 let pa:P:=⟨(w>>>20)&&&15,L _⟩
 let pb:P:=⟨(w>>>16)&&&15,L _⟩
 let pc:P:=⟨(w>>>12)&&&15,L _⟩
 let pd:P:=⟨(w>>>8)&&&15,L _⟩
 let pe:P:=⟨(w>>>4)&&&15,L _⟩
 let pf:P:=⟨w&&&15,L _⟩
 split
 ·split
  ·rename_i hord;by_contra h
   have f1:val g (p pa.val pb.val pc.val)=false:=by
    cases hv:val g (p pa.val pb.val pc.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pb,pc],hv⟩⟩).elim
   have f2:val g (p pb.val pc.val pd.val)=false:=by
    cases hv:val g (p pb.val pc.val pd.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pb,pc,pd],hv⟩⟩).elim
   have f3:val g (p pc.val pd.val pe.val)=false:=by
    cases hv:val g (p pc.val pd.val pe.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pc,pd,pe],hv⟩⟩).elim
   have f4:val g (p pd.val pe.val pf.val)=false:=by
    cases hv:val g (p pd.val pe.val pf.val); · rfl
    ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pd,pe,pf],hv⟩⟩).elim
   rw [C g pa pb pc hord.1 hord.2.1] at f1
   rw [C g pb pc pd hord.2.1 hord.2.2.1] at f2
   rw [C g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
   rw [C g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
   exact b0 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1,f2,f3,f4⟩
  ·exact an _
 ·split
  ·split
   ·rename_i hord;by_contra h
    have f1:val g (p pa.val pe.val pf.val)=false:=by
     cases hv:val g (p pa.val pe.val pf.val); · rfl
     ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pe,pf],hv⟩⟩).elim
    have f2:val g (p pe.val pf.val pb.val)=false:=by
     cases hv:val g (p pe.val pf.val pb.val); · rfl
     ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pe,pf,pb],hv⟩⟩).elim
    have t1:val g (p pa.val pc.val pd.val)=true:=by
     cases hv:val g (p pa.val pc.val pd.val)
     ·exact (h ⟨_,Or.inr ⟨by simp [Nat.testBit_or,pa,pc,pd],hv⟩⟩).elim
     ·rfl
    have t2:val g (p pc.val pd.val pb.val)=true:=by
     cases hv:val g (p pc.val pd.val pb.val)
     ·exact (h ⟨_,Or.inr ⟨by simp [Nat.testBit_or,pc,pd,pb],hv⟩⟩).elim
     ·rfl
    rw [C g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
    rw [C g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
    rw [C g pa pc pd hord.1 hord.2.1] at t1
    rw [C g pc pd pb hord.2.1 hord.2.2.1] at t2
    exact ab pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1,t2,f1,f2⟩
   ·exact an _
  ·split
   ·split
    ·rename_i hord;by_contra h
     have f1:val g (p pa.val pd.val pe.val)=false:=by
      cases hv:val g (p pa.val pd.val pe.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pa,pd,pe],hv⟩⟩).elim
     have f2:val g (p pd.val pe.val pf.val)=false:=by
      cases hv:val g (p pd.val pe.val pf.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pd,pe,pf],hv⟩⟩).elim
     have f3:val g (p pe.val pf.val pb.val)=false:=by
      cases hv:val g (p pe.val pf.val pb.val); · rfl
      ·exact (h ⟨_,Or.inl ⟨by simp [Nat.testBit_or,pe,pf,pb],hv⟩⟩).elim
     have t1:val g (p pa.val pc.val pb.val)=true:=by
      cases hv:val g (p pa.val pc.val pb.val)
      ·exact (h ⟨_,Or.inr ⟨by simp [pa,pc,pb],hv⟩⟩).elim
      ·rfl
     rw [C g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
     rw [C g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
     rw [C g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
     rw [C g pa pc pb hord.1 hord.2.1] at t1
     exact ax pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1,f1,f2,f3⟩
    ·exact an _
   ·exact an _
private def a3:Nat->Nat->Clause->Clause
 | 0, _,acc=>acc
 | fuel+1,code,acc=>
  if code==0 then acc
  else
   let c:=code&&&2047;let v:=(c>>>1)-1;let s:=(c&&&1)==1
   let ab:=if s then (acc.1 |||pt v,acc.2) else (acc.1,acc.2 |||pt v)
   a3 fuel (code>>>11) ab
private def Q (code:Nat):Clause:=a3 32 code (0,0)
private theorem aH {v:Nat->Bool}: ∀f cd a,H v a->H v (a3 f cd a):=by
 intro f;induction f with
 | zero=>intro _ _ h;exact h
 | succ k ih=>
  intro cd a ha;unfold a3;dsimp only;split
  ·exact ha
  ·apply ih;split
   ·rcases ha with ⟨j,⟨hj,ab⟩ | ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inl ⟨by simp [Nat.testBit_or,hj],ab⟩⟩
    ·exact ⟨j,Or.inr ⟨hj,ab⟩⟩
   ·rcases ha with ⟨j,⟨hj,ab⟩ | ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inl ⟨hj,ab⟩⟩
    ·exact ⟨j,Or.inr ⟨by simp [Nat.testBit_or,hj],ab⟩⟩
private def ag:Nat->Nat->Clause->Option Clause
 | 0, _,s=>some s
 | fuel+1,code,s=>
  if code==0 then some s
  else
   let c:=code&&&2047;let v:=(c>>>1)-1;let ab:=(c&&&1)==1
   F (addLit s v (!ab)) fun s'=>ag fuel (code>>>11) s'
private theorem b4 {g:Table} (hm:I g): ∀fuel code acc s,J (val g) s-> ¬H (val g) (a3 fuel code acc)->R (val g) (ag fuel code s):=by
 intro fuel;induction fuel with
 | zero=>intro _ _ s hs _;exact hs
 | succ n ih=>
  intro code acc s hs ab
  unfold ag;dsimp only
  unfold a3 at ab;dsimp only at ab
  split
  ·exact hs
  ·rename_i hne
   rw [if_neg hne] at ab
   let c:=code&&&2047;let v:=(c>>>1)-1;let b0:=(c&&&1)==1
   have b1:val g v= !b0:=by
    cases hv:val g v<;>cases ax:b0
    ·exfalso;apply ab;apply aH
     rw [if_neg (by simp [c,b0] at ax;simp [ax])]
     exact ⟨v,Or.inr ⟨by simp [Nat.testBit_or,v,c],hv⟩⟩
    ·rfl
    ·rfl
    ·exfalso;apply ab;apply aH
     rw [if_pos (by simp [c,b0] at ax;simp [ax])]
     exact ⟨v,Or.inl ⟨by simp [Nat.testBit_or,v,c],hv⟩⟩
   exact G (K hm hs b1) fun s' b2=>ih (code>>>11) _ s' b2 ab
private def aR:List Nat:=[0x3456,0x4567,0x569a,0x5789,0x678a,0x89ab,0x9abc]
private def ao (s:Clause):List Nat->Option Clause
 | []=>some s
 | q::qs=>F (af s q) fun s'=>ao s' qs
private def ar:Option Clause:=F (addLit (0,0) (p 6 7 8) false) fun s=>
 F (addLit s (p 7 8 9) false) fun s=>
 F (addLit s (p 5 6 7) true) fun s=>
 F (addLit s (p 8 9 10) true) fun s=>
 F (addLit s (p 3 4 5) false) fun s=>
 F (addLit s (p 10 11 12) false) fun s=>
 F (addLit s (p 5 6 8) true) fun s=>
 F (addLit s (p 7 9 10) true) fun s=>
 F (addLit s (p 4 5 7) true) fun s=>
 F (addLit s (p 8 10 11) true) fun s=>
 F (addLit s (p 5 6 9) true) fun s=>
 F (addLit s (p 6 9 10) true) fun s=>
 ao s aR
private def initState:Clause:=ar.getD (0,0)
private theorem b9 {g:Table} (hp:O g) (hm:I g): ∀qs s,J (val g) s->R (val g) (ao s qs):=by
 intro qs;induction qs with
 | nil=>intro s hs;exact hs
 | cons q qs ih=>
  intro s hs;unfold ao
  exact G (aI hp hm hs q) fun s' ab=>ih s' ab
private theorem ba {g:Table} (hp:O g) (hm:I g) (ha:aj g):J (val g) initState:=by
 have ab:R (val g) ar:=by
  unfold ar
  refine G (K hm ⟨by simp,by simp⟩ ((C g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 10 11 12 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 5 6 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.1)) fun s hs=> ?_
  refine G (K hm hs ((C g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2)) fun s hs=> ?_
  exact b9 hp hm aR s hs
 unfold initState
 cases h:ar with
 | none=>rw [h] at ab;exact ab.elim
 | some s'=>rw [h] at ab;exact ab
open T8 in private def ml0:T8:=(n
(n (l 0x29385083ca02d571234093ad7 0x389072a341a0b5 0x500190301686382c027 0x149b892661a807002 0x8c08e5698a6 0x2937121680f8cd 0x42a8a5132202931a033dc4c29 0x1182154528991122043e1a033dbeb89) (l 0xe3d1c98d04eb546500f 0x2222d4 0x5aa00c53211 0x1845a2d9 0x88800c53267 0x1c3f03e21066a93 0x314c3382993a7186816ca92 0xc530533690fd6081f1080556ca93) (l 0x11116780314c0206745d 0x16a9930b2841ae924198054c6a39 0x22200314c0206735d03ea4c66133 0x629a2e2933188e00dc61 0xb540190341e06d0eb8f 0x22200314c0206745c03e189498cc 0x11105300352717004132 0x19e3340429300c29e30896462dbcc0003) (l 0x3519e02107293 0x810223c0307c 0xe2401c611023ac47a8b 0xd46780841c00e309325529cd4538f 0x1a8cf01083801c5f8c2a30992a9 0x41ca491cb8c12ce382d981 0x3340420e52400e30a3971809d5409671c9cd4508f 0x3519e02001c6114ae2d699fc4e6a289a825462600bf15f) (l 0x13a0b46400f82e 0x358c28d89f135006e2c9c18e4725a0070cf 0x1d620c0a8cc 0x60242c181583181c48c719e2d0c720f 0x4e042b714444ce22c58 0x330019813de4e23008541c8884103a 0xcc1d600cf69813de4e2300cf10a8391100f 0x660eb0060245297f0b07b4928a724e604f7c60) (l 0xc946157a8386798f 0x74a491cad9 0xcc1d600c049273024e230a0e 0xcc1d600c101388c283dc4a92 0xcc1d600c0497f27118507b89 0xc04c138c283cc7c266b2a4467ad5 0x468ce 0x341e33c07ad5) (l 0x758036ba39e30a0f5522146780f 0x18092ff04e30a0f7108e46782771cb54c7b59 0x5e3302d003 0x27033d07c44526dd09ac5d 0x6c0051840793803633d07ad5 0x23080f27006dc7ace26a239acb88 0x46101e4e00d8cf41ee3d12935 0x2d0028c205067a0f) (l 0x46103633d6aa2211609802a25 0xcf0680156c833 0xdb8c57a2cc130055b21e84ba92 0x23082b46cdcc65a93 0x2d0028c20246738e 0xeb8c20500793819ce3c1382b 0xbe308152604ccc9b8f 0x4612ae999dc10e18c21098133272135c7120))
(n (l 0x980cb056a49c38a6 0xcc0b400a3013019603cab82b 0x1991809802b09a480c9933604020ababd 0x6606c262050c080f036e2415abd71ee349d13c6e22616b8cb 0xa00f1944cc4718e 0x15017 0x1901f 0x1a015) (l 0x1a021 0x1d027 0x30858 0x66095 0x46884 0x638c4 0x3685a 0x688ce) (l 0x98097 0x5308f 0x530a5 0xc017f 0xf71ed 0x7508f 0x750a5 0x750dd) (l 0xc6932 0xc9982 0x142a74 0x1071a1 0xc9938 0xda938 0x11b1b5 0x11b223) (l 0x15e2a9 0x16bad4 0x1c5b88 0x22dc58 0x16bac0 0x16cac0 0x16cad6 0xc10809) (l 0xc1380f 0xcf181b 0xc0db03 0xddc81b 0x9e8ab 0xa08b1 0x16c93b 0xb05c693b) (l 0xe3d6b93b 0x11849db8b 0xa809 0x2410bb9 0x3c13b03 0x3c13bb9 0x3c47827 0x3c52859) (l 0xbc669a1 0x9f8af 0x47813 0x29c3181f 0x36833 0xa08b3 0x16c93d 0xb05c693d))
(n (l 0xf1815 0x133815 0x1dc815 0x47815 0x2940a85b 0x84410863 0xa08b5 0x16c93f) (l 0x1c1a67 0xdc5068c7 0xe2463a91 0xe2468a93 0x16c941 0xb04a0b8d 0x1184a0b8b 0x4e512b73) (l 0x64d1cad9 0x64dc6abd 0x16c9b5 0xb04dab8d 0x1c7ad9 0x222ad9 0x118560b8d 0x11856bb8f) (l 0x80881a 0x81182e 0x8c02032 0xd011806 0x2012834 0x3c65103 0x13465121 0x49c6505f) (l 0x3300a905 0x3303e931 0x3301390f 0x33092859 0x33041933 0x33093861 0x3309a88b 0x3309c8a1) (l 0x878ce 0x4942d8ce 0x4cc428ce 0x49c318ce 0x3389c8a3 0x29468139 0x6351c9ee 0xd79ee) (l 0x9c8a7 0x29cd0193 0x29cc9934 0x29d07201 0x49d07223 0x60507237 0x8949aa0e 0x8e50718f) (l 0xd8a0e 0x29d49285 0x49d492a7 0x605492bb 0x7bd492d1 0xa489aaa9 0xaf54918f 0xa48fead3))
(n (l 0xa496ca33 0x4d597345 0xe1d40b2e 0xe35972b7 0xc85c72ce 0x1181ebb82 0xd756a38e 0x104e2f370) (l 0x118209b88 0x118215b8a 0x1c1082a 0x9c1500d 0x882a 0x7c16005 0xc1801b 0x4e818897) (l 0x3c19027 0x6c5908b 0x284268b2 0x6c65061 0x6c6508b 0x284268ca 0xbc9e095 0x4f019897) (l 0x2d01388f 0x2945a059 0x33047827 0x33052859 0x4f80a90f 0x4f81a897 0x185089c4 0x77030a11) (l 0x478ce 0x2946705b 0x4d4a008f 0x4c940 0x4e4a006d 0x844ef063 0xf1a08 0x89504097) (l 0x18d31295 0x25d642a9 0x25da2b28 0xd19e2 0x49cf11b5 0x998d8ad9 0xdc581211 0xee213a11) (l 0x64d07239 0xdaa0e 0x64d492bd 0xa4900ad3 0xb04daa92 0xa496c9b3 0x14bace 0x4e554ace) (l 0x64d5eace 0xb04daace 0xa15c3b2e 0xe2db52a7 0xd74dab82 0xb05b838d 0x1bab88 0x11861338b))
(n (l 0xdce1f45f 0x215c58 0xb062c443 0xb5e22c58 0x3302d4602620240781b0565ed5eb8f 0xb51800a00f0360acf4b8e 0x660eb77003c9c02b71eaf1c6827 0x4e1c7abc6e2c086788a) (l 0x1981689898127006c1502057ab61c688b 0xaf5c7a396e223867826 0x6c8c07b4079927120a81038e 0x46000a4e00d8c771e33c192bc 0x298127006d6c0cf064dc447c58 0xbc6605a 0xcc0051809c809056e3c1080e 0x19c2980a38f01e8e4652d5) (l 0x6605b00518067005 0x23013219683db92bc 0x4602722880f93201257c1538f 0x8c0438921393c40acda8cb 0xcc0b600a300ce 0x33c1a07c24e06c0213810ae3c1338d 0x19800a300cf05401413b8f 0xb633001460) (l 0x2308cf066b60c0ad7 0x28c233c3613801e06c9aa25 0x6646119e0cc9e19314809c31ad7 0x46119e0d03e0332702155e80d3028d8c8ad7 0x2308cf2628380d93810a09845ad6 0x33c9c1816e825e1f208 0x28c233c1913810a03c0da93 0x11841909d57a035c4804) (l 0x19816c010cf 0x124326dd21f20e 0x461196e2167b8f 0x19800a308ca59e025c535d20a08498ad4 0x350cc005184532c1526329678143bce24932d4 0x111a0e 0x2f19800865015 0xbc66002) (l 0x19800c5300819ca4d67c44 0xbc66461 0x5e330530cf 0x3302d8038c02986720e 0x330018a619c83c0db8d5ac890421b0 0xcc0b6039dc38b58117cee015 0x178cc14c06d5e0ca57e8dd1cac0 0x5e3305301b71ee3465239) (l 0x5e3305301b71a8e0421b1 0x5e3305301b 0x178cc 0x18b165cb5407992508ae968460 0xbc0180f 0x3524a2a30abd46c5fc1a88e 0x29204ea301a2a9 0x5e00e30abd) (l 0x11855e138 0x5e00e30b8d 0x17803 0xbc1aad9 0x25b0a489e20e2705fa2c015 0x16c32e24864d5e20e 0xbc1aa92 0x17835))
(n (l 0x17a93 0x3406601560b8d 0x178a6 0x1780e 0x582ae9c593d 0x1780c 0x2f 0x1b) (l 0xcc 0x13 0xe6 0x9a026 0x4d230803716594c5009 0x4d23080371609430834 0x4d149b89 0x9a38e) (l 0x9a035 0x9a461 0x9a008 0x9a20e5aeaf43e38d 0x134 0x8e41c68149022 0x6c1032c0 0x16a821c6809) (l 0xa641cb61978ce 0x3c4022300a606ae2493ad9 0x38d8c0299078ce043178161b5 0x1c68088c04e1070ce 0x16a821c6c60 0x20f19ce39c4138 0x1078ce59e2980fad5 0xf138c41e33868461) (l 0x41e33a302bd56ad740facf 0x1078ce8c0aec0f0a7 0xf120e8c0aed5e8ce 0x16a33dc4a93 0x11ce3107461270b4d1c835 0x5aa08 0x1078a619e0189380b 0x2d630a92) (l 0x2d6308ce 0x16a33d07ad5 0x16b18622809 0xc708a 0x15c92914 0x500458b4 0xe2549ae4 0xb5) (l 0x2 0xce 0x35 0x7130a404a93 0x20e 0x208 0x1de 0xa7) (l 0x192 0xa5 0x24 0x60 0x6 0x8 0x2d9 0x157))
(n (l 0x1c5b64 0xe2dc6926 0x460 0x1b5 0x140 0 0 0) z z z z z z z)
z)
open T8 in private def multiLits:T8:=n ml0 z z z z z z z
private structure BR where
 wi:Nat
 cur:Nat
 rem:Nat
private def BR.at (t:T8) (wi bit:Nat):BR:=⟨wi,t.get 9 wi>>>bit,1024-bit⟩
private def BR.read (t:T8) (br:BR) (w:Nat):Nat×BR:=if w≤br.rem then
  (br.cur&&&((1<<<w)-1),⟨br.wi,br.cur>>>w,br.rem-w⟩)
 else
  let ax:=br.rem;let ab:=w-ax;let b0:=br.wi+1
  let nw:=t.get 9 b0
  (br.cur |||((nw&&&((1<<<ab)-1))<<<ax),⟨b0,nw>>>ab,1024-ab⟩)
private def aS (t:T8) (br:BR):Nat×BR:=
 let (b1,br):=br.read t 1
 if b1==0 then br.read t 9
 else
  let (b2,br):=br.read t 1
  if b2==0 then let (x,br):=br.read t 10;(512+x,br)
  else let (x,br):=br.read t 13;(1536+x,br)
private def aW (t:T8) (br:BR):Nat×BR:=
 let (d0,br):=br.read t 1
 if d0==0 then br.read t 6
 else
  let (d1,br):=br.read t 1
  if d1==0 then let (x,br):=br.read t 10;(64+x,br)
  else let (x,br):=br.read t 11;(1088+x,br)
private def aT (t:T8) (br:BR):Nat×BR:=
 let (p0,br):=br.read t 1
 if p0==0 then br.read t 6
 else
  let (p1,br):=br.read t 1
  if p1==0 then let (x,br):=br.read t 7;(64+x,br)
  else let (x,br):=br.read t 10;(192+x,br)
private def N (t:T8) (ci:Nat):Nat->Clause->BR->Option BR
 | 0, _, _=>none
 | fuel+1,s,br=>
  let (b0,br):=br.read t 1
  if b0==0 then
   let (r,br):=aS t br
   match a5 s (am (aC r)) with
   | none=>none
   | some none=>some br
   | some (some s')=>N t ci fuel s' br
  else
   let (b1,br):=br.read t 1
   if b1==0 then
    let (delta,br):=aW t br
    if delta<ci then
     match a5 s (Q (multiLits.get 9 (ci-1-delta))) with
     | none=>none
     | some none=>some br
     | some (some s')=>N t ci fuel s' br
    else none
   else
    let (b2,br):=br.read t 1
    if b2==0 then
     let (r,br):=aT t br
     match af s (aF r) with
     | none=>some br
     | some s'=>N t ci fuel s' br
    else
     let (code,br):=br.read t 11
     let v:=code>>>1;let ab:=(code&&&1)==1
     let ax:=match addLit s v (!ab) with
      | none=>some br
      | some sSub=>N t ci fuel sSub br
     match ax with
     | none=>none
     | some br'=>
      match addLit s v ab with
      | none=>some br'
      | some s'=>N t ci fuel s' br'
private theorem bh {g:Table} (hp:O g) (hm:I g)
  (cK:a9 g) (cI:a6 g) (cJ:a7 g)
  (t:T8) (ci:Nat)
  (cH: ∀j<ci,H (val g) (Q (multiLits.get 9 j))):
  ∀fuel s br ax,J (val g) s-> N t ci fuel s br=some ax->False:=by
 intro fuel;induction fuel with
 | zero=>intro _ _ _ _ h;cases h
 | succ n ih=>
  intro s br ax hs ab
  unfold N at ab
  generalize cM:br.read t 1=p0 at ab;rcases p0 with ⟨b0,cE⟩;dsimp only at ab
  split at ab
  ·generalize cR:aS t cE=pi at ab;rcases pi with ⟨r,cC⟩;dsimp only at ab
   have ha:=aJ hm hs (b7 cK cI cJ (aC r))
   cases bx:a5 s (am (aC r)) with
   | none=>rw [bx] at ab;cases ab
   | some o=>
    rw [bx] at ha ab
    cases o with | none=>exact ha | some s'=>exact ih s' cC ax ha ab
  ·generalize cN:cE.read t 1=p1 at ab;rcases p1 with ⟨b1,cC⟩;dsimp only at ab
   split at ab
   ·generalize cQ:aW t cC=pd at ab;rcases pd with ⟨delta,cD⟩;dsimp only at ab
    split at ab
    ·rename_i hlt
     have ha:=aJ hm hs (cH (ci-1-delta) (by omega))
     cases bx:a5 s (Q (multiLits.get 9 (ci-1-delta))) with
     | none=>rw [bx] at ab;cases ab
     | some o=>
      rw [bx] at ha ab
      cases o with | none=>exact ha | some s'=>exact ih s' cD ax ha ab
    ·cases ab
   ·generalize cO:cC.read t 1=p2 at ab;rcases p2 with ⟨b2,cD⟩;dsimp only at ab
    split at ab
    ·generalize cS:aT t cD=pp at ab;rcases pp with ⟨r,b3⟩;dsimp only at ab
     have hq:=aI hp hm hs (aF r)
     cases hpq:af s (aF r) with
     | none=>rw [hpq] at hq;exact hq
     | some s'=>rw [hpq] at hq ab;exact ih s' b3 ax hq ab
    ·generalize cP:cD.read t 11=pc at ab;rcases pc with ⟨code,b3⟩;dsimp only at ab
     let v:=code>>>1;let bc:=(code&&&1)==1
     have hv:val g v=bc:=by
      by_contra cL
      have cG:val g v= !bc:=by cases cU:val g v<;>cases cT:bc<;>simp_all
      have cB:=K hm hs cG
      cases ha:addLit s v (!bc) with
      | none=>rw [ha] at cB;exact cB
      | some sSub=>
       rw [ha] at cB ab;dsimp only at ab
       cases cd:N t ci n sSub b3 with
       | none=>rw [cd] at ab;cases ab
       | some br4=>exact ih sSub b3 br4 cB cd
     cases cd:(match addLit s v (!bc) with | none=>some b3 | some sSub=>N t ci n sSub b3) with
     | none=>rw [cd] at ab;cases ab
     | some br4=>
      rw [cd] at ab;dsimp only at ab
      have cA:=K hm hs hv
      cases cF:addLit s v bc with
      | none=>rw [cF] at cA;exact cA
      | some s'=>rw [cF] at cA ab;exact ih s' br4 ax cA ab
private def aq (t:T8) (ci:Nat) (br:BR):Option BR:=
 match ag 32 (multiLits.get 9 ci) initState with
 | none=>some br
 | some s=>N t ci 5000 s br
private theorem be {g:Table} (hp:O g) (hm:I g)
  (bc:a9 g) (b2:a6 g) (b3:a7 g)
  (ha:aj g) (t:T8) (ci:Nat)
  (b1: ∀j<ci,H (val g) (Q (multiLits.get 9 j)))
  {br b0:BR} (ax:aq t ci br=some b0):
  H (val g) (Q (multiLits.get 9 ci)):=by
 by_contra bx
 have ab:=b4 hm 32 (multiLits.get 9 ci) (0,0) initState (ba hp hm ha) bx
 unfold aq at ax
 cases h:ag 32 (multiLits.get 9 ci) initState with
 | none=>rw [h] at ab;exact ab
 | some s=>
  rw [h] at ab ax
  exact bh hp hm bc b2 b3 t ci b1 5000 s br b0 ab ax
private def D (t:T8):Nat->Nat->BR->Bool
 | 0, _, _=>true
 | k+1,ci,br=>
  match aq t ci br with
  | none=>false
  | some br'=>D t k (ci+1) br'
private theorem b6 {g:Table} (hp:O g) (hm:I g)
  (bx:a9 g) (b1:a6 g) (b2:a7 g)
  (ha:aj g) (t:T8):
  ∀k ci br,(∀j<ci,H (val g) (Q (multiLits.get 9 j)))->D t k ci br=true-> ∀j<ci+k,H (val g) (Q (multiLits.get 9 j)):=by
 intro k;induction k with
 | zero=>intro ci _ ax _ j hj;exact ax j (by omega)
 | succ k ih=>
  intro ci br ax ab
  unfold D at ab
  cases hc:aq t ci br with
  | none=>rw [hc] at ab;exact Bool.noConfusion ab
  | some br'=>
   rw [hc] at ab
   have b3:=be hp hm bx b1 b2 ha t ci ax hc
   have b0: ∀j<ci+1,H (val g) (Q (multiLits.get 9 j)):=by
    intro j hj;by_cases bc:j<ci
    ·exact ax j bc
    ·have:j=ci:=by omega
     subst j;exact b3
   intro j hj;exact ih (ci+1) br' b0 ab j (by omega)
open T8 in private def ad0:T8:=(n
(n (l 0xb655426ffb4550ec84c3807ae6558a42e1801900996611050240180104c1530ec1880484f263113c33d80060864dbaf6aa42f49794c963202e75c1098004c260ec699d607f4610ea34c0503f2121d51621d08383ea048310305441d0bc25803ea5dd1cc1f101026fd5e05c04cc02ec95c750568d20e60e868839066727106133 0x10a8260a6c12ef8332b03e7570067ea004790aaac1d466b6052d45a032baccef1dd0340ccec023b1f83003c42f4af42dc6f2112fe8814498105f97680c8250ee4240600600a2fa88344128400a03381f70120b108147300801818900bb455010c9b74c8b233af32d7c47b381818d4c3b06201213c98c44f10f6001821a0ce063 0x30ed8b8023ae0b118b4498044ccc6006e0908b14bc6788231116866f6eb4d8b71b2fc2418e4d302684c845a858c4aad81a162420c0da811482614020d55c19844a6a10a078090ab0750884003b1087a0983c0d5034350ef001f805a8242120f061d30cab42d86ab615366d162562601410e9845a96242b210cbba606c1a00c76 0xc3818d13b080c3d4237e521c2dae3228417271e92aa0a58d4641348dab6b7d8f5398cc148c43253068126c720f8070f60706351208366c5eb5d805c8d90c81d4048cc24fd0148028130283606311e8f38510939cc260ec139e61ae1661a2be260f29e408f4d60035e134260060b810678695d13a4202394303c846a0f09c04e0 0xc22d0290db3e2128be0368f78500360ec0991304e0cbeda22432a830f8883f3dc14818d762780d089ba5830b1901b642a0b93da58c0606120368804bb28913f511009356203e1ec0e00707c2e824945ef0f0a82e46c9ec1740f824904c2450ec100271b3f30c9a6b832f80446dc7f5eb1cad9245986803809f59d18040a19008 0xc308837fd876bf503e1741f004950500d93b3028dd3e67d446dcb308ae41a049b48320d106612648f87cfa04004a12c89351003e5883d81c062c027cc878011b80780d84e0229905ac021c0aa094a0c3612a8320fc4f9f213c1486d86bfad03a81a06612639208a4a6348320d106612648f9542550706597901294186c0c83f0 0x9c6cd40004f2fb3fc87e1be004028dd0c613a8182e0fa88339840ff4d859926b101813889b564197401fc04004a2c8b2881b004d2b21f70994356bc03e5067b03815425d4508785402f778b25113094328a7c4d917f9f4501d93e807ca0f82cf60702610077adbc6e592e89c450f690f0a8364289053e26c24bd5c165420958c 0xc136ffc2235d8630417263c02707899802817e404c234e0b83f60e5b84068e193c99a5c96821c0055e652cc33282609c6cc084264110218004c680062a0804c85509f5e90763309bc13c8404503083e1741f0500203b3f60011ba13abe6236ff538adb309827001740029c4c3f85969032fd705d1ec07c1f01d8130914203f40) (l 0x17389cb3852a710522ff01e1cac1c5985e8b700070208100244101818c323cb300114699d4011b01e002441232010068ce23c800a23943013846a001078ff8e301803031862b926bb05278c1170a256719b4270f3568130e31cb211160fc078ff80c0e6010330e20a15670f313871ab4098397fe1027f40181e0820f5886b701 0xe2da0168420503486724019414801b49d16bd23e0108c80c0162881b07a06c398011474b60e50a74052445c977008257a105dac8d09c0a64195c05612358c080302ce3c0128500109c80263a4703d16a05046c348670bf73401181cb48bd234044074032b4002a41801a011735b429c20069c3338d0267d33c81c078008d88c9 0x4601c8f43a010dd3208361a548612304931c05340286911ac350060aa4091461100b8e81ce1e815101918091ce488b89701b7f5a5c2c3e606a3a854a2a10840a0062348016f8fd6f96e50160650a038908150440476e3c38f84300e0ec68d04c7ab0a0b98344108402801682ff689084068821c81a408df1f900df0ca5bc8f96 0x6038419c0a48cccd0e1e89300195c91400c419df389dd46e9252a84059259142b522478c22018018460ac40508a49403d49051dc146474985c19009a66a47846f99f58cdf173b4eae8086e9f55a846d3fd3189c822cc02000180025d22fcb980511021c3d045617012146012b82190408c6c5cc5f0e9000156802d32b90052 0x7e3004410d7790b140a2f018ce816a1c7810e2ef08df3508337800600bf014160b4348cb000c07056a920450141258a82bd52647003f8d06f08eee08c60927148118151240065d8360ec0683e6a0066704d2870971e00a02480f4eb2ec022a0add40d0088890ac4451143c721450d4290d48895c630317102c30004121805058 0xb51567c0465f80180924585aa1e02cbbb5b0c78c0a224770110b443308c310bd8231821006197d13c2eceeb2d15f0158e9b8afa1a2c618462f65dc118c114849c74cd80269430191e22ef1582a0836dddc4f1a10560a27512807214c2cd087c9de8199c9adaa4592bb1d96ea2500d088bf8d843529da1104504805411c018001 0xc00002185f80511021c3d01701403850851f54008d84e01988dae41125211cba82a0aa4091461100b8e8056120577de32dd3b8229802a41f064b049311609e134028358319a8030b4fb5ab0016e8ea1140480a1ac52502e3a0bf807228b948050f83743180317620cf1d621f277a0c6f08e32cb64c304622cbe8403430182c1a 0x6bd15c21851e0874c67f88c6324007043628f310a004ba4be1e43c446dc2a6048c01e254106011c3788cae024a300b0f00101541501617294875f8090ae046ef0721708463040591ec008030901b01a01e00202a82a02c5f80a01211a8419bc467780850ae3bc201038447c6771b09c3f3598e981c10ee402c4d00102a00c240) (l 0xbc4434af0194600a0d403897c036a4ae5a03487a0058c15c90b00c121ac350340723086c96108695d01955d308030817482b8242f960c0506b0633500197ab532482b2f81788584b02185c22ed0d00597859b0830231820e4298999ec0a801598e981c10e5610c0503423428477857086362a56360812068101cb94f217c3d0 0x24f92f1ea0e8870351138b7d8e0f4b081905816808100407d07028061a2c92e04330119084b1c0c9012486d2ae140398040c24b813208611866daa30561c0797bcacdb44856730aad4a01cf2b717c917038219808c803ab0c4b0c28e27adc3eb8b151c5ff39ca5b06331b35601b61e57a1485a05fa8cc0377cb58dd60b006503 0xa6b30781948c95320a037a94c1f4468f62601b45a8253dc0649888d260046993089236fef2ae566990ed70751903987d0c74de203d3768c84050f818cc488a0fa18c8c7462aef989dfc31918a8fa77c31137481f4e239043b5f100428222342302a1c5f44941128c32c20641607d68dfcb844b10e2c546dca5b84dbb709b74db 0x128d857c9400e26f9036a62e5a19cb143d465012a768097ad84ab48b4500d26403d04321609806337a307c0350742300910309d622c16180192032bc40f486809014320af12b0032d908c3355f81a83a1180488cc4eb1161241582c0bc4d966c2be14c2cd0cce591ee608b0e12f46b32d4b581c115c02786291c945d310c082 0xf861531c10c1211a09001c521c26421b2000d1819c91c386996164f0cd2468ac698408e02e918005f26303b0682c58010480545786b063648218063a3c2406dd64706a35c44e0370911c1a889804143243503d3143d465012a768b61f0255d8778122dee164640e37a847780904c030cc46e0a608e02f4b998dfa1e867a331 0x586200e00111b73b85b002480d74900d640b0025b034306017d411e3c0319c746489b0097d668d39a615203800f8f458e1354c43020498f0298691c81e0024d49a1911cc388b20188729e70dc3847806aa0a50a03406a2b60fa1c20600a162c3b069a2181802741611c015e3c3b0011e8f1844039ab98d5302049d86f71f0164 0xd2189d160d84808f0d740b0f01ac8904d000878002e50064e08f101c5df373331d09e1e056607002d1a772d6580b16544888125e3d41a83a21c658ca816297891102394913611173870639880320248ee648849361c94e42c686caf8b0ad38e8d84e32c6194012760c3416cc98ae1160d89cb36538abc24183612785d9ed78c0 0xe58614713d5a02581c90c0842c1e86ea2180f09204081803eab41687491480b901c90c3416cc319825810c08116ccb8e8a131330b232c2d0a9f81c10ca6038428393240d44603a0f004895c1b8a683a082d431e54cb12f1cf491272658ca816297891102226c222e77397c836d16799cdcc98ae0f00040e0e6aa0dd60549cc46) (l 0x8251b67e66f2415c680e40d0b208003c0bd030cd9f962600a04681da617271bdd84ebafb121b702085d1200b40013a06e218018eb20701211e0141508810e1701e12e334010008628043ec2eb208519658e408d03b4eea0dc37d060a43cc8911bc26c1a8c70de5553322447553a89b8f74d05e8c20040e061a30817a271863ea 0xf277563c28d1109dc4edac91091da43c23e1609103c0765142a1e12caf00cc5982962962970d7e1bc60d759d6621887417fd739966b1ac7e9bc5c26499265d6017357f9c4769cc73d6996596396d161a0e3120c1e446601923813b0ec3e4378240e14b99749d051a40168000e043710c0d8240120045460511e3c67c07c1844c 0x2651a08ec0905f80a0762b47b91e03e0411840f42313da8e04f627ad3943951208d00723d05327a92ec0180e06c2708c8f4acd0041e85ee0e6348f481a1a214c0d12846c8750c8600ab1601e7419a7992c47953c89e356710a01c04d01408d264fb0610e44f129189a1d05e8b81063fe3c29e056617a1485b85fa38d1c49df4e 0x700dd2800036460bb5c30c1868298061e341bc3645b0354402886880e35722462d5e2a1c5f0bd47551b1470519d42a42ebf641351c54515431751ba078218010547903291be8c241723253eabce1cebd60609700303753e893c03a8844f9a34d3e48284f8aef03e2b901b22d50e47c110eadc4583993bcec1d50e14f7ac981aa 0xf0ff8cee476a3b11d6a12c4c17caf232c7dd3ecae33a90288e9409384285620aec20836ddc19506d59a4f46113c2e05e81582400c11038c66f1fd5f208de5b2f20728080e1743021462ce20000c014208e7663c2554ec0380901ba3a16502999c00c0acb81091401181fd41c04c8b606a86479eb28ce30d0243fa0cee033286 0x8d4a8906450888d0436e1cbd50c8770b60480394515ac862a34a90742ec1fc478221bfb3ec864584dc023c8057c82379908d6f5cbf68ef4fd20f14b604eb9d084fc0a6602039502146d51c14685f0828a392bb0ce0fca5f9ce842b0ea41ba597c2d4047874b940e947723b11da8c4475a7e10428ba5cb85da89ea097898bc974 0x17f934a4105964201bf00c1d17f9133e342945ca4657c943f00c1c90c86cac03904d2372bfa80057702c0d326d42153c9188e482632066f70985882a9987ca06a87aa3aa81815808a87ea78a0114c2d98526700a310870a02180001c4c0831e092806fc0de047691354995d8842a2c2890a5190874a890220caa4700c01ea192 0x8ab006a6d8552c58290b71141eaaf33c047ab2c80912ea481f01e8839500a801028b3010c390ffa15882b8ac3cd1e034c147fcd4324831783842848293ca3909351214561b25389a0e248501c078cf0010130a849286024d4de3c04284a2bbcc7876103b4c99729146c270255532c2384c66f0382181098c9354c78007f51ac7) (l 0x4e01211e0141508810e1701e045ae682314c80628e74021f60c9e5d1200b40013a06e2180185801c048478050542204385c33401023147806288b5010fb0c80668f6447fac721c669d64f284be06a04b3c0ad1634eb27941471c851846596411032ebb4c9771f95db73180c26a2b80cd11aa3d08e50c12b40d101003809721cb 0xb3c114847022023c245620516c07ca4657c62513c89aa2ea9043851c8eaa12b8f2a3c2829e0228e0a0e2904a3d2aa62d2856a5d1200b40013a06e2180185801c048478050542204385c0044068781cca5c003b10c3447220888d1e331140a1ee87c0a808d035914a5528f00b50749a3398043261744802d0004e81b886006160 0x1311e104c880c89210323cd0c5e6993ca333b9ccf80bae8608a87488c1a64f2a9ca2b039c8c000389a9007c585f08642319bea2210fd4f226ab8be3caabbe1c28440250e8710238150a4a4f28609482ca44a874370118dc0c1611494a24a0155575d504ec0901c29e45d5a4820a08a8c0a27a8083cfa3b9370180940747e0373 0x5948274950b7e06204f50c1d9e08fca8184640a889e190e1412dbfbe800b6f8b8cdfb9010390414223f2b8ce212808a3828aea0e2904a2ca8f4aa9894a6d2023e08403fa80ecc53f184ca0aac75932f03a250e91f87672240298ce6982aa292bf4005d120441ad67067c0e9301e0aa9a761199ca2796693d00559e021a884bd 0xf01229666b79003195e218a9f2843fb887ca11186234a4b439e0a4ce0e405ca1203c540874a2517803c3919b04c0080ed4a6a96cec62dab70527dc577480aa3aa852a0ea84ca1ca8b4ba0180f948516cab94588107733520952614874eb34c9e50916787467a1886680991073808a9e405520cf84132447ea22122545c504546 0xb0948878aa561929ace7205c5908c8e37a87ca13a8eca7fa3c3dc5f04e80603e0d47f2f0bb0011653b2450ed90f142b507863ad4593f0002162d90f16620229d81dc0c95ec048549a12a27ea50835aa7eafb84aa7e2285476583101de38abc406f9c848b05a03dc3b571bc5d534df30994295bc850a23a814a0fadc4fb47d22 0x424570c443f50f5500412ab542f0b51a807c82ef10b3d9c1e006f37cf80130c9ae46e0b830834af906d4242443c59c8a1259798488c82eaafbb607d867fb540f54e48884b1a82a47b0381d84f81b5e104a60704f81b5d1a2fcf0998882b9dc6dfe0f440f8788fd4a18c8e2ac416a0e799840ba30c3a220e4bc04a18ea5e07006 0x82a29d00c0786aa81a0c3c2c5191c14fa6bd8c6151ed403f02d4b335bc2f50b57320338640e509d4235c894ab391724b0244c5f619fec96c898bce1220280eb092101061e1fa0782028044251c173e4243d51e55024a4f918a10a812b3802226478501947c69040504aa4822f038006f6e0a4f860a18ae74213e114c0780801d) (l 0xfa8480fd56301848089b8323816a398f4a6cb8bcb41658787812e14a85eb190901faac603090101a287c8700844c00868be4415367df33502e50014a806c027d024a4f816a8965e07b5261c2b50a942d5cc858a0a78beaf901003a85ca0029500cd5722e81f004ae80603c0a50a144351054121428a5f3010100528f8d2021a8 0x38214530022cda67c1054444151d5440483fd642850c3d06409614a9664c3864a19a8c2a04f80ea1aa8082456127ba0fd43551b83f1932944ac403dabae3e09151014f6447f9b3e82a6e0a4f816b21989e19286c1855aa098411345aa4e40f53062212c06b54fd5f794ad49f083b848b09a9b840f8067220a8dc170810796320 0x23592174703e060f1d221119474500c0c4a42551f54315f080aa2328e8a21031298c84aa3ea862be10154335eca90e20a8464829a64f1fa48819fe164a80be4fc2781c2f4800d28253abbe5f2154582a25238adf22e927603aa0fa840a3f2e245751090b0e2028f0a2aaa0ceb902947c2e810d44151ed572121e090a54095531 0x72b8ce3d284ca69824e4f064096a0d2816a2d2984065015c9e0c812d41b504a674a00008142153cbf4fcb245752e041a860a320a318940b50197c246a884a097a0645ab8de072f65a31e94265d282e13210acc42257e8212b263321190072ac0165443471c2833fc0b50f147d52114527005c315365c91524bc14723948f508c 0x132c3482ef1e574843284546200d504e3269281ca17a84ca8420cd7d203293ab0c233fc4a500870830094f9928e859224a830a0da896a519859e28135661499c03785141d0b0ec919d418506d67a4f066807a8ac20d057649a5074237808a62013220262a91e08f9650322d40e51094f246166201312d41a51111afe252898a0 0x889810944750886564721d487b83eac91095e242aaccee37f70527c0e51f943250cd42f5019c04d868a42284ca13288c830f367c9bf0c543b59b3b8293e2600e536821aba43250195b3741b4f7c8674c1c6a96437aa5923e0199aa0c78180bd6522228f2a493c38896365d2f9d30fd21419fe66a804030312986d06be2228f2a 0xa5cc8b2a31294646a860a0738c2be11a94f338c12f1900c7a0645aad6e072f6480568c7a50401603350795e2c9d3066a84800c0c4c43a1b83880803351703702154c8e648b844afd19233ab268db8faaaff8c80396330f235fc4255afd240d4a799c6032e90115070a06a8088c88cb9b03b40f02211c6488aae2f88ea3aa8189 0xc4f7c82379de8b6674213c02500544446bff2699780812d44c5069412710959a4f403d67809aa4f1ce002a0600411012d421506d7430c964466009a9c01b813a015402548ca3a134964de0259233a892ae2f898a0328743707101233a836a8106141b55382da8b437071010126a5c08352fbc6653c840a5c0103242c04841bc5) (l 0x7ef91ed42a102a06ab84275d480651a97c42d3144a0f3001709d6a28524985f27e3c47f00b1a2e1d3815148f2f918109488f942a1138c8450794a2325b3a702a291e21a0d9410140a12aa48a4d055e086a2128f0a3aac2833fe73301c02508c1252894a4508942255782028eca0805b54380d293aa320a301948d50354581e09 0x5883782ea8e00ac9408e84242c393c29d41751f171a1a4b081a291802e8474552ab5894ec90a95c6082f90729663bad3e5aad4c11bc0c502d5d2142b1400f16015c4490c46a2ad2f9e2540cff0f78262c788ea00fb18ac80ba815e2c0093c0a14d620de0baa3802b25023a071c9e67895033fc3dfa1885440887504c40f87d09 0x7c498c60494cf11c404195d40872c7055a97c42d3144a0f302b5419c0171c904a09397c4293c4498fe016148a5f230212911f0a94b0148a0801629c1d051cd84cbc055259412f2dd55e14ca2425a5c795021449520d56bf43505fe022b4631a936e39a9e671829f0a0cff25d418f40c23251483903b2fe06151090b0e4f02853 0x4a9460a280aa4b2825e5ba892a022b4617285ea30a8a44850f14145bc91aa15a8a4e1d2dc462538d067e0fb6223e0dab3ca006b2ea0bcd5e20dfa704941e2820095524566022f31c05814014a7d00803c5340922235a9de6e23caa0cefe14871491aa17a9b8108372b400895f4384040322918a391880aa53a852a15a8581291 0xd722df89d44ca1ef527c4b4c9225483f832ac8003bc89eb0904c2a4e6d224a90ea1da81ea22a870a17a92ea4df878ba911c028a0da91aa17a89292633c12954597c9f802ab1818a3806540452255a318d42c44887e50e949b798e98808bc35950e58e15e0060428c2a211c867d2152be613a702a184a0428c2a2428e4b0118a1 0x50f9404514b04305cc88ca0138175609aaaaceaf2d02621c159c7c43e4177d00368419b4b851c4f11543e543d09a84c45a280038a6ca8deb799ea88380858b81bc8a2be9a98a9f81ca242864bd40194aa13a379011b97542a7e183d39e06250914022c7842a0903d449543505fe022b4641ac0755111f238351136f09b323c68 0xc289b99c856a38a8e00b147342174791191f4246aa90fb91793e10771c024a8bccc0fb0cff193c4140e29a60a3c52b0e1828f441e20adfb2cb0f0f1c551143a2910a172878a21288aa882465c81552828287ca5c291aa462b8be1b280aa1ea8c4f31420d3d9253a94ca2229506d83178c6a3228e6a710f5435504943f5015447 0xb0997c06dc7884a2a2ce023945ad11f46dc1c5d601daec75245aa0cf15a41fcdd507143c5101061e1029b8b6228ac43e2104b0f14b3261c4551194745027cd30694a15a006eade6ae05335014f658212a54bcda5667a0908b340b850e9464f0fd51af13d4325d8944cc13907142b51d142c50ed473d61152e8f2227a864a318f) (l 0x812d22882efcc90b107f4882f2954a8c5ca2236844caa45abe05442b48324c3c700fc85883f870b36132f1c543c510948d5263cdd51516217367e82422b86e1e2225335941e4baacde0112162c4da01c5105038a5ff870a1e2a26a28038bf1408552a2d6f8d4270de3da22688e55c8487c500f141c5449265e1da9b2e2b29389 0x156bfa4b439c707a0527d62c06798b8ce48aca5e03c513d0645adc9c22e8995415ff00646382725a3c515265621f85883f906193908924cbd16442f8e6ace04750ed4736a0d50b431c4556ac98882b86eb970ee092a38a884a24aa1e8425d5826a2d0102f07556757fa087bc4c439ab3845105dff1488552a2d6f856a8056597 0xc619178132a30b85ce39a870a0ccf482f9240891ca71a8e02f003783cdcce4324e0bc078a27a0c8883a2ebf00641392d1f10fd064909955a7c381c81cd59c0e623af443b58bd265e282a8c9ef24bf6209a880a7ca10fc0653d88113346ff061e1eb5be04cc8911bc26c701c6a13813d09691841e28fc1c05e006f8704e056520 0x6442ce772950701fe8f0f1cd51841dadc6d231a95892a71aa3688e58c523489950e072073567023a876b18235bc565151773391c019e8876a1124809d585a32e092a38a9c6a47289813d64325dc3c53e90649886b79dc12545147235a2f04656c671a80ce7da02bf5a0a2919471a878a190ee1f88b8501bd0340779c82f01e2e 0xd1232fb922948e5249d1d45da47101be2301647b0aa07ca1d28a2846466afc19a9b46b459dc921b4d0a94d09851c4fdc8aca452800a01a9b0af92803d52e94965199c81523d403f025c425201405d9eee4bad464f7b64527245c126929aeb15030f2e5449538d54ac8e546d2348381c81cd59c08ea019a119246fe835d61da8e 0xe2565804a06076315030f14949052e943e5199c3328816a8e6a20aa0a8a478a2a1a2f07524b4a4844b3172b0d40068378a4a0d28e6232367c43548161c15103c9940a69ac034a2f25623e8cff05fd4a034a04ac6a8df50e97ee7c41115b47c014927c2a9616b7dac034a6a1922d3f71b20280152f3a108c56557fd1e4036c038 0x6f2844ae339b4bd19aca3d28a6ab5f8e62929b2e4907e012a502f22b2ee44350bff922f27c20eeafb98cb6405640679666b7950001083fe908e2a061ea9890a1b06651a1476528563303dc23fb84d2d68490da70409510d45350f91c2bf0c702258811ba0b7e36549e483c155168249331c6fe08a6a6aaa36e3ea89c968f033f 0xce5181ca150bd52194b852f948052815d31c9c06f1454be52e548052dd4b55a8834a5e2b2418cd4084a5f292aa07280ce112b8ced1918aa96493922a198461fab649b711540d522d43850e95154822a4f252146a28645545a2660a2a407c729c6fac05000379d08acbc9a49a8a194a949e4a428d450c8aa8b44cc59bc5151f8))
(n (l 0x880458a4949f06d732173ba02fe4b0af57111f467f836a2c25307d08e3d89800528a682ff9917108bd4ee4574a9f80fb527d4870302ba916bb9b085cb8810a836a232367c445285492f00d3e048a1984683780490511d44652054224ba900a4b2870b8a1ea3280953b45b0f812aec3bc0916f70b232004c8652f140310941c2 0x25a87c468a408458e9080b711617331254805205448520d499549168848d06c719a3197f64e722aa8446349168848d06cd18cbfce5c60acbb9e0a90e8b2217c8351fd43f5115453d1e4864a47a88ea412930a2e1804c4345155763b90b80da888a10a886843c9e0862a47283cac31612983e8471ec4c03b5d2246d00b56b0a3 0xab1016f87c468a40220beb8916d44a520d4c5723d484500de200b2ac405be1f08009459088791aa422ad5e25a90ca4e2864422984806a42a8e45d5fc92c1f8010d81f1480b294c02295268402163c4ea086500fee3991910fd401510d4495495075e25290aa4da8443301211482520d46246a8843d51123b440787ab5804c5fa 0x47a8baa210088ca4c28b5a23e09ce84278085ab52bc5f513948552195c5f309409da7c0ad56b7a0b465d48f12b1354885279452311c926322da1182d21ebe4e2905480529b0221422932991a100d63e4dcfb101314875275442298890ca42290aa4123d45e51880408d8b6ba123d528087523d7120028047e06c11149658802c 0x68e2037c4607cbe8402ec03c02d408575044ad604012d410b3d9c465131642482b906142b7070fc8007c07835693a078251274bc06170fd19cb20a2a01b009f15905fea4b888a432806e541780d5912a26288aa1f2c2100128c3164221e47a89ca2b20bfc8655abf0328129b27c19016888fd06c22543e08aba3197f200252d2 0xe8f615224a83af0494534f1991740f0fd888ea26a922a2f28c0a2564c289ea272912a4fa926a1126e7dc5f590b578bea26281db1c9c02311c8a4e4128c8412c4043ac05ad11f21d4855219490546dc24747990376af3804465048baae91394875367dc2d6bf23d463f4fc4455225482066c5e516d6f608cb8811d405ec07f02b 0x510552847f23a833246522a91126c315eca5dcbd82da353efa08c75045286c41508ea4176509b5640b335bc51513549c4942317ea327bc89512d4a054e1cfa6708a8187924c35149293e9f02c500de4341cfb041690f5e4001e024a50193e0fa44237a8b6a4e08c36001f8b487af5217724e08c360a414c06c1610fc10d51bf3 0x303fe33027c8b5b4c7271ed45c42703b5a08432eb804846a092474253800748532dcc17942f520d430503d48558cc0ff1094ae7a63a3914a090cc530942e124a1161aad75885a0fe6528d0ba103f61aa85c04865a998a61048a308805c7402b09019ca612a0deaef95c2254ca527549e5019c3308c295041416526d5a3251495) (l 0xc30c3c501568209c1084462070baa04af0dd47604ca114101c2142a50842a11a40a0062351416490a3e4b0290b5f9a4ab31a20d029869a8cc60ecac860e759ac608ec10d81c713c3651114025091412194a0b05c52095e2236ef418a022a53a86aba98bab811e40044415c12d7f3175fd31d1c3750f943850e9442510d6c2e3 0x1085500bd036d442002ab985092d139e94a1106960cf850a100442e63102750a02214404ea0b11bf0054885a197188818925212bc4058d8280d00beae37990b19813e6960bf8405cd72c280842154dd58e8f4153f8e04bbc92802f1cd623115c1247a95ca07f9a4d4de46b8b4b2e7c7e5107c4150ed43851814bff119404544a 0x8beb660d7560cd8508c065b8b6872a8c8e33da4113c4402aa05a2e86562205f51cd4c854b9223fb0099f4b5400707c104dcfae726a0a02904210aa96254fcd20b8a22cf0f1816132cfe72dc4f175050a4c027580042aebc4ad3f9f441fe00433791ae01d5065d12ca354cb04c46237954a3100f510145f50d964c49525cb0a02 0x52571da88d96d64e7900a20a80419f1406806250f9762050288022916b39980e015afda013ea04a94ea24a824226914317f8a43f54180428b8a8209c30c736a2360a034098204b64e7928b28a1894805101533411a013ca242804126906230a936b1d2d839429d014911725dcdb594108893d009e39a990b2720e5482d2f4202 0xbe222c2659f9a440098a683ccb5110492807e15a8be82a5260222d1822560201ea0929287f819818849f04f6102a58065c4252f9c4950256575b308af9596c89550880754515067f620500e8452abfe222fe45c090b39980ec9900a20aa0046dc2bfb9832a902bae1c6fb58a9f856b2a2b51452360bc84452496534421305432 0x357c1851d543e55eb0814526c41254a550a003287aa022916a1017311031076532d412510d45a196a2209255100002a59715a4113c2b596d4b490f7b8b4a90500e845286ca21287ca242892a53294ea1f2ec40a01d08a5717ca655ce02070a3aa8eca5d259445385016844acb086040221d94435447e534cd264a2cf4b81b2b8 0x2ac54c775059b503c5088c8a1f2aac0803bacc0807f059b503c5088c8a3129984d90eca3ba910a9aa185268956535812e1c2c5ee4d393b994ca41a9ece122857e20a894a5428a3e1fa874a02a902a4aa8f8b2fa32fcc3521c4552094023328caaaa0484b4b97fe3429065e430a110b9856b4702a55cdfe032f2ea4e3c14ded0 0x8062426a8c4b3421116675fc067f0794840eea442902a61928a212813e39f45433190a7f876e34c49879ccc86250b966553222cfc84110a10156012e398c8a03a894a10156110a9b20e14cc134e4908bb994ca1f299898d0eea442a3c480182cc4a6142101607ab4808452f95fac206d82cfd56118a04b878a1119162ff2c142) (l 0xb6e1cc32cb73ecb786433088b811d46551cc0c55c816a51a878ae238266063511547751e148951eb588a4b58a9f894a4d39297a2854a2080a1d2b88ff1d111d44a51a95394661384312894ac92103b2859e2228eea3ca910a252b24515065462404ba6e8325f0b67b71a6102a618047c55502425a5ca750576a47c2659f97cad 0x4fa23981aa19aeb014940d5051d82062948a833816a26a8a8a0e2859e572d24025cdaeeac9a526842a908a61964545a489da19562e10808548b5211409f4ed0cab1713a410a916ad829210aa04b908a5f7f440d52ad44d51216920f4a67a88ebd1887c1c5a48092a96132cfe6b44ef97ee4db9346088aa3026a465fcd29b7774 0xf180aa1587269978faa2028f4a837812a21a8bcf8822a0028c6952f8bdc602b000816a26a9081e547d510147a50b3c21522d48552114c32c813e26a81aa3caa4648a824f313543150354b0246163ee036d12c00140b5135770162836526dc600a6837cda867f08547a51f5448548c60000a5c0aa51417704d89b472580028c01 0x1500d40d59dd098a6606557101f2a2cdd04ef8cca242cec80025c1954cc4ea93c4e2b84ea1daee4277c3c58bdd3d487788ca252888a26a880a23a8f4a643e6606288ab3a219553c44d6950b248169ff970f8800a26a8866cfce6a724002ce2950f8b9260d7f9c124c179f18bfcf3195431500d66f405a898a647938bf1cdc867 0x802d4a4513543c580843a90cbb197494d3349928b3d2e074ae2fd2007176c167f3da26dc48508098a683d562159b1e7f37213be2d164221e4e29656af4789003352e93d216823a80021d4465b8bdb059fa101801d2874239400510944c51354aa52ad5532154b2163c5ef3ca0e9466510953953c2289270950122a79c5c19543 0x1355580558bc19d48552cb8bf4029fd2a021d5464a2a151c42512142028883a305c5fb58a9f88ebbb04359f9371e0e2940a26aa82b6428694243f2922a2a2a869424a0a1f7d506c89f5202eb16a024fd27c83a040361c54512145c148a4eb8044551514005dd830106f1911b3e31a54bc03502d4574a9f956a42a9645279f10b 0xeaa325150a8e20288432b1694337826a80ff1409412d497284fc475b60b57a23e21172c09423aef00811c097714094252702884a50a97fea4a109003603f9e20290ea432ec65d252332a1ee4dbd209306bf8cdec1419c4350254205211774290956115e28230cb2167d049a0502a9028e855560b277ca354a088a11550ad197 0xdae45be0ea944a6183ca4db95ea31223146540029c590ca01fa6e843b71b327162ff698010c9843353014c1533d455521d4d54967ef011d45025035137fec194d20dd833787ea291354aa52ad4a6554e4c1afe2a2fc7762b003546651354545071562dc652851d294a866f060b277c502506800128d40d502d44d5a115069261) (l 0x4f502543758bdce2c9d51956dc6986190ea692dd40229d6820c0852950ccae207a5a1d1fbff11214b0096aaa03852688164da9643d57122a814c0e5210950325d4002ab3c20dc242a98632a38b2195c6f14544e526fe865fc067f1ed47d51f952a50a8f0f67802a874b890f5555029ba50671555b00a2a272992ae12d14c2554 0x94895a3116ca073825e142902ab5fc24b5522168b5be3f35d01855eb810ff026504c015019d03a29093e59a898a27a9aea6328200bd68a2988664457820a255280bd417dd2c361e884923f240a82db2b55e207a89ca51a802bc181ca647b44f65c48aa05341bc53bd1c5f59bdc67008a5a3083324f0a18a75a08371bc7750e94 0x2556001c5fe33a180298ae953f41bcc32e540f571bc6650394a852bd6d2cb9f2254f2111c824dc0742454e22c01a16a40d146452b5427532546853f2a23fc56b0d7d8c02cad189ea342d45831b0254c852e1452297efc27fd1c0ceb50218806567841ba44f50e54630ed410108a562ce5c24844a553844afe40152c024a82031 0xf4b06a5b30d8f7989406a58bfd014a622a54115103c9a7c442e104549171b540570414495bab381c014f549253913ff48a66833a862a34a063e8a0658204901609550c54f30cb0d9405f1911b3e032a9a9c2fdc1482227c96008a920955040798580d94315a514b28f44efd1c99e51a8685451606fc27fc2bf11d40d54702f00 0x9550c54f30cb0d948254a0c1680b8d28d8fa5018ad145412a05450d895243721ad098bc105c00ea36a269f1e094706d4918d8a984a225414ba1a93850ff20956052c21146946c79c633a8d69524262aa285c00ea7009a7c46a4a82a58a82964a17073802c00cb1d154054aa353eb252884c5d4d3e5b31037a4d373f156afb803 0x512549d73ab30e2f755153cb6a6401b14a317f9c00054685dcc465a752a684751eb0ad42c5a71221e2908451b949c51254eacc35aff542a7f071fe052a810c904222928052653686c54d21b9532b681abf0706b4b0294190a18a8200cb4905ca80be3988ca35a9441d54835275411570820aaa0830a50a0340017d00813f4920 0xa80449511d4b1522148e50d1419d94452212354122a2844845dd117faa6b7c0d6a0da89ea1628de9586e8277c0351a14475a85031ea1641aee45abc9656681da8ce8607e41b581027aa0cf5026c5c9f5380aaa5516f8a7d4a6aaadf1f93800da89ea0c2f08180970055717c685da84a04d5e1030005511d45152294bff0ad42c 0x854fdfc11ea1a296aa4cb894a257868a65a846a6f2621aa85ca65a8600d14235379310d54165449f52880d6cc0740c2f531fcbac977041479521d49751bd56bf2bd4b9511d4d25ff93436b2f94bd500c5fe5da91ca1112d4a851554322918965320b2c2232d64c200a93400027a89cbe918003a8e0a9124144852c14cc45ee16) (l 0x5e11a8a8a46a8f0a4cfa063002f5259408504894a6e05a12ab0104f511142c1c4331410114a47a86aa59297ca5ea804bf73704a288432b16887fbe83316c224282022548a523d43552c944a4930be4fc7a003285856149b4bf81881803450d54235b48eeb6112155ac35f267d030d542e508d4123ba890a372d24505560032ea 0xe400156996f3996a342aaca42759108378faa06a8eca2c28a2a27a89caa43884a05a9b4b82212f798c507358bfdc6f2b97973185ff512175cbe53714b55169402210c826d30484c08825eac02192c88cc04253804d3a26f39221c0cec1c5449523d7d3189cb950d147151394495f888ca4614e02010922a1aa97aa011494cc02 0x5afeda13def40c2516d498f2e5400fa60b118e2ff151455522d4b151794bd50d943239521c4853814828629802094355088266fac001752569fcfd784c2880e0a3105c52ed434504936aabad78382261440cb52d639b866a011d549a52e92f85593c878891c082729c2a3fac600f12a002386e2aaca4db511147f5a912f85592 0xa840330c55cc0e0b866403a03100a44bb832fb608a71394195149459508b981394595048e4a290ca1e2a19862a0cfc801c519c16d411f27552c4a9f8f0a0dec2b52216cac9ef713cf4532819862a0990002a339532155c5953a1c3072508862a5f2b98110a203f505fc160a6a2904e50ad48851e14ce0e28f45a95236e4eabc4 0x25ab1556a540cff4d3122caa35e743881ac00d06f1c94755c4a7481001f8bca5ea820a011890f386ca1904c197569062b0307254b04c00d5a39b9ed0357c522f5d54953f418672d00ace3aa8a4a43a940aaca5613982414be51c50b2a198a0aa942b38eaa0ca840165453550d484792866820ce30407424f905d50aa747aa9e0 0xa8aca2e2823fc92067204b0082abcb8e00e953fbeb418672d00ace7aa9ecb1d14476314e0105a611c097715158ac2af2e978c5c601822eaea12bc4850496036e3e420e8853159506f571318a7189fe4263eaf401212bee3ab971400c734ada2b54f751c9026ad4a57a91e19986a70a918a2fa97ca1ba88402493d96b80667407 0x8a44239000d1e6aa4a181314a794c3980f0aa19a59ecb59a420100000741811eca062c106002d2ab8996f57d00c8ac0003ad6a2e905a50fdd441bc0c94a05e584f7974a3da8baae18c5c5f8e04bb8a8ac56157f28328062a58ac9324e9700c54b1ca206194e4129ab3e2d28f0aa22b15582447c3254004b299cb402b38f6a2e 0xbcd02851e552e2c28980e0959427ab30a3149d6c80f517547e5289432592ffc62530543a5188111c804c236a0395982c0894054bc307547439212891083785ca45a836e512828a2b2b15855e3aa91ca30a872a3ea8445f53014c15048c43224a804e80e8b5aa1bd022a13ad68a9c075852a3cab046052fd42d52294385048c40) (l 0x86e4028beb5ca323d6244df8faa4ea800f5c21796b7467f80675619868a4828450200a1d9113e32a9e4805708aca2ea8b0a31a8c8a01250162807c201655611e45851e145851e94165e703aa17d404a3014a930e683d28b0a01e1851a9280b140330a06e6900bc122ca8a44b508986a310323fa8843b52096ca30a8c6a6129ca 0x46e50983b3ac082e812a10a36a980095483521147f548fe812941451b146e51b54c55c884ca5fa84ea793897aa3328b84b84c06e5c10a752097661b1f5ea3314235199583585578a8c104b5da59fd4f54705452601d38214ea4d65d2d7480ff14d49b718145c509546153c97fe402804555a4c13401cd13a0262d2c1c20977a3 0xa0cafd197e15af2c27bcac557fd000ade110a94635309482554a0ceb56a57976a452992a1ba8d6a1aaa45324df872a4aa88472003f402ea31a90ca8704d53e951552195dc0c6ab2218940e7bf858168301e1ca9d8a392996a5f2ef470dcaacab51915423144a988915f2131422c6f53f843290ea5daac6949f5ab52bc88540a4 0x448420a040788cca1428744cf9613de562abfe2e021548ec34dcf95859903471905084030a91c102b1b15a113ce190ad596f149f8e780d1c359d5849085828202580e810aacc81a0028f22ca82053c0615238205636239b60301596f1dd27486653c80d16547e2180bc88453c0616081580c8b8181762ae7d8091048cb850ad9 0xc54881de012e95121fc088ee08c2c8afe310139568301e1d29daa39ad40b180183ca9948a0de562955ef470df9613de0e6cbf5088462986a38a974a2729fc1c142209a816316a4272d94830f2292a408142f51c541e50c15b771c94ed500c53b256c8b2171cb1d58c9b0757d296968562a6e7d6944578cca3928a4fc0343556c 0xb48c007caa9067c2ad04728328b020680c2c102b0332a884b80005a5659c3e51fd464521d4685195552e3793588aa33027dbe10ea2fa9801914f2d1ac4af115d3442ca95825d41a5dccc7517d452055d98ade030ba50665510970000b4acb392ea000e21f6aa90b1c64521d4685195444550b8de3128bca3214e596819735549 0xfaa280f566228ad081d141f5319475509947151b9473526fd2a1640954f0528acce29aa56283a8e6a86a8ec099130417e80198c6422ae51859c947f1d10e06a2265217a45beeb1160b0b3509ea4dac4ce802b2876a6028e8a7728660f2a65628d28264828bea3fac0c4b0821c00ace0d108034a30adccc751482fa84ca2f2a 0x9a4a34a860ad91e90aea22235fc581fc73969a417e485f027d6d242c287ea622da2830f1c147850ccf255cb443e51bd452504c4c0fd5a09634a4f83c5b039a8deb67a0d3c5750f9475514947948b297cad56c164ad2e29ac5723a28a2a3ca161515500a1ca553a00e6a4fa527c9953c14332155821878dca09100318f08515a1) (l 0xfa866a238209b9f2b0212daa86e5b684f79b5a06a7aaa0ca8128a40597965960e396aa232938ab5f8c8a9ea43bc66508d7cc0aca5221e544253d5425542d440066a47918a36ab064528d8ad174a42a4ba98004d930c548238a880a5c11c560858f7c07a42c2da882af0103628e0a38a8d4a31a9a66328eca79a81ce2ca8663ca 0x438443e58bdc6e532549253f80f079527d4322110d474534542c5bc8d9599c62c52199ecb6b219fc030f9506f179423a219fe2bac4831547a51ed4f6500ce3cc06c5419d4a1a4b8566038e8a1565fa980a472904d2d9717c4252795d28178ad6b02c064e01062c61ff80aa006c07f3c1a20872011be3e822c80328232b7cb784 0xcd5b2293a40a3a2a86418b8a132826020be83a5a304c39a54422145a1748208401a042a9639440c329c8104380159c2af11d4332816d844f7b6419f2d1653fd807f8a434548b51a546b53c8cea38a8e8a192842a5606551896de5ae94e6e4277ca0594cbd53714521a2a45a8d2a35a9e46751c54a951d14325323cde56c81dea 0x94a418b3a828157a100804202f52754b655290a00213900687e39e38679076444f840a796d64e7e3593de6839811aae378ee87334b1a56863401400427200d0f20ec889f3f10c05e44229e63593de6839811ab39288560dacbf70cc6c50c54325067e98218a9d013523ed945cfe25999e202996a6528cde45a868a69287cbf90 0x55224db98aba9d3004ba6027e2df44f79beb8161601a2d6815770dd2e11bd46451752ae898400d7859aec07f3f22ee209d104e84428048b560c6d510033284ca8db91aa39a8e2a3a2806a8ba84ca3d288043951654514b6523d48d50cc7b51e14795a384c3681abe5b2944b795baadc4681c6f681917440fc73c068e1db6ada4 0x984a61a8fea7cabc55f70ccd8531544000612f9179423a219fe2cac480e954a120a3929947c52414ce5261cc751f54f8535d56c4305b95c09627e28462adc8734b6a5b1058007cf2700008d8a19284ea2f242718ad867f940a41914a337f3823543453354d451d96420e48a57b87878deac3c1033f84ea342920b711114a051a 0x542c5fe49b914a47e4c13c9298c880b71a129d6244df960b7124e875619875884c7510009824231984c083a0b138857035801806e19119430529d7062cde411dd433c90375b8508aa50a844cf50a55328338fab4d3fa104a7508852af1105c91538be8867fa34a2d2c484a86428f087e57cca7514d4a0deb8566038f4a3ea855 0x894a92af005b12545bd1e1fc508239a5b035286aa1ca1c9140895537144a51f944292a998a2007201d0662affd3811546854e951272253fc85bd023f72a21bfc6265e5915b54e0394342a4aa8107240eeda20cf875998a2000304c733126dc52832ec493545947d51f978840845949254e80992ab41149cd35131472d1419c62) (l 0xa906a33a8f2aa024aa2982be42a9b8b39365ca651a562e7e89500962bdea12a54615548b52a6819ac5df74224bc84506b54fc532154dc59cabee802dceae65c738a0585b51e4208c88d9f535385e19aa4c969445792c0c543650dd48643a2e315b0cff00cdc51294a8519bf9c12aa3f2937e66a875ca682b4b8bc9095b0cff10 0xc0c3c2c03470d5e49638e40cbeb410e005670abf90718575095e492f382a9495536d47350c546753a04928e8a440cfe3aae10dbf8eaa5923030a844a814d0315349704a540ef37d55cf448b4180f0cc4d54014d25688cce332952a710781b28c5862b4d0e254aa261aa9b426d6ea41126e7c2213ea6b2908a0f0615ba520fe33 0xa51f95121828f48aaddc252b3103bcd294acc6520779beaae7ca4f57135441529947e54cd5264aa00a31b87ea1a0de432964665648cca08724d4f2d1ac4af6f9cf01a3863ba7001578a44003f292ab762323cda554872a3928e2a8b2875980a53ad0419f1d9452262950bc42eb467fd85ca662d119bf061e1e4e2c08e48742fe 0x54fc03613d9d71401b8f581cae1fae082ff2094835400e9828532dde89efe90027914799196457772bb52d5e63283fb40dd934a1534442e98097510d6c217b9c2a3da81ca212864122938faaf9447cd8510a58a63214fc4e1ff24b9284532310a6653a826090884611008675107b64ff82693d70021a7985323f2aa46651d952 0x7840d241550358b7fca13fe1c2f4c7c91111bc405c5c3f350b92b8a46fd02e310f9ac19fc6341d470517542c3e7f114b8ce106c02c522eb9cae29dc4ed731bef14013c5ff792fdd70417fae2803736946209088e49b700c420900c320118906f044ff8f8a3f286ab612fdec2311d14a55208f8a313e113fe4fab8de3ba8ecaf9 0xd735715c5c3450e547851ed4b215c92f5c4e1ff768787925c9408b70a7914087791a8c0c907ac5c415f4cc88156a098dca0114a91e59249047b52295422572a546e527fef4511e98542f946f5c92590712f8b0875e0da92b968ed012fbcd5c56377a98a3c6265eca2f2409be08b7ec37b907f8a4e1f3514405c5c3f4503c2fc4 0x304d52ba2227fa4009e4565a29a8a3da4c0015180913d4845b4aa7e7029fce4ad3e411ca4492690ca90e3e28c5122140945ea7a90912228b9ae0ae2ed615215aa7128c4aa3002613ca043229a4c634cb3849b11153029c89ff40884e28f238e2592516704a64a7108940a5108940a4910820f990c844e650480486522901611e 0x24804b3d20a24569935d4022bf82fe027854ee23a605090402493a408545870495097781b2884047a1196bc6470d3a62e4ba291b8266d04e5528d6064539151271189d2a51301ce171c864027429654174e5cc29114dec8023da0797aa82831aaea89ef519d2004f4184402e1c0a7f392b4fb67c9511c92411c9a432e1f904b2))
(n (l 0x5b284403d32fa57ca6f5e0a4b4be120019977e2c6ec15d1113e0957dd4229f85028138ade3da5d513df7ba1513077e2bffa9194420148d5aa426da6461734860ea11c9c3e4108824927 0 0 0 0 0 0 0) z z z z z z z)
z
z
z
z
z)
open T8 in private def allData:T8:=n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bH:D allData 39 0 (BR.at allData 0 0)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bI:D allData 26 39 (BR.at allData 11 317)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bJ:D allData 64 65 (BR.at allData 24 338)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bK:D allData 64 129 (BR.at allData 26 57)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bL:D allData 64 193 (BR.at allData 26 799)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bM:D allData 19 257 (BR.at allData 27 547)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bN:D allData 18 276 (BR.at allData 39 669)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bO:D allData 11 294 (BR.at allData 53 974)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bP:D allData 13 305 (BR.at allData 67 577)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bQ:D allData 8 318 (BR.at allData 80 931)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bD:D allData 22 326 (BR.at allData 95 249)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bE:D allData 19 348 (BR.at allData 106 617)=true:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem bF:D allData 23 367 (BR.at allData 118 988)=true:=by decide+kernel
private theorem bs {g:Table} (hp:O g) (hm:I g)
  (b0:a9 g) (ab:a6 g) (ax:a7 g)
  (ha:aj g):False:=by
 have step:=fun k ci wi bit h ok=>b6 hp hm b0 ab ax ha allData k ci (BR.at allData wi bit) h ok
 have h: ∀j<0,H (val g) (Q (multiLits.get 9 j)):=fun _ hj=>by omega
 have h:=step 39 0 0 0 h bH
 have h:=step 26 39 11 317 h bI
 have h:=step 64 65 24 338 h bJ
 have h:=step 64 129 26 57 h bK
 have h:=step 64 193 26 799 h bL
 have h:=step 19 257 27 547 h bM
 have h:=step 18 276 39 669 h bN
 have h:=step 11 294 53 974 h bO
 have h:=step 13 305 67 577 h bP
 have h:=step 8 318 80 931 h bQ
 have h:=step 22 326 95 249 h bD
 have h:=step 19 348 106 617 h bE
 have h:=step 23 367 118 988 h bF
 have hlast:=h 389 (by omega)
 have hzero:multiLits.get 9 389=0:=by decide+kernel
 rw [hzero] at hlast
 exact aM (val g) hlast
private theorem aN {g:Table} (hp:O g) {a b c d:P} {t:Bool}
  (ab:a<b) (bc:b<c) (cd:c<d) (h1:g a b c=t) (h2:g b c d=t):
  g a b d=t/\g a c d=t:=by
 rcases hp a b c d ab bc cd with h | h | h<;>simp_all
private theorem a4 {g:Table} (hp:O g) {S:Finset P} {t:Bool}
  (b0: ∀a∈S, ∀b∈S, ∀c∈S,a<b->b<c->(∀x∈S,a<x->x<c->x=b)-> g a b c=t)
  (a b c:P) (ha:a∈S) (hb:b∈S) (hc:c∈S) (ab:a<b) (bc:b<c):g a b c=t:=by
 classical
 by_cases b1: ∀x∈S,a<x->x<c->x=b
 ·exact b0 a ha b hb c hc ab bc b1
 ·push Not at b1
  obtain ⟨x,hx,ax,xc,ne⟩:=b1
  rcases lt_or_gt_of_ne ne with xb | bx
  ·exact (aN hp ax xb bc (a4 hp b0 a x b ha hx hb ax xb) (a4 hp b0 x b c hx hb hc xb bc)).2
  ·exact (aN hp ab bx xc (a4 hp b0 a b x ha hb hx ab bx) (a4 hp b0 b x c hb hx hc bx xc)).1
termination_by c.val-a.val
decreasing_by
 all_goals
  first
  | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
  | exact Nat.sub_lt_sub_left (ab.trans bc) ax
  | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
  | exact Nat.sub_lt_sub_left (ab.trans bc) ab
private theorem card_cons {a:P} {S:Finset P} (h: ∀x∈S,a<x):(insert a S).card=S.card+1:=Finset.card_insert_of_notMem fun ha=>(lt_irrefl a) (h a ha)
private theorem bu {g:Table} {t:Bool} {a b c:P} (ab:a<b) (bc:b<c) (h1:g a b c=t): ∀u∈({a,b,c}:Finset P), ∀v∈({a,b,c}:Finset P), ∀w∈({a,b,c}:Finset P),u<v->v<w->(∀x∈({a,b,c}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw _
 have hab:a.val<b.val:=ab;have ax:b.val<c.val:=bc
 have b0:u.val<v.val:=uv;have b1:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
 rcases hu with rfl | rfl | rfl<;>rcases hv with rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl<;>first | exact h1 | omega
private theorem az {g:Table} {t:Bool} {a b c d:P} (ab:a<b) (bc:b<c) (cd:c<d)
  (h1:g a b c=t) (h2:g b c d=t):
  ∀u∈({a,b,c,d}:Finset P), ∀v∈({a,b,c,d}:Finset P), ∀w∈({a,b,c,d}:Finset P),u<v->v<w->(∀x∈({a,b,c,d}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b1:b.val<c.val:=bc;have b2:c.val<d.val:=cd
 have b3:u.val<v.val:=uv;have br:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
 rcases hu with rfl | rfl | rfl | rfl
 ·have b0:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl<;>omega
  subst b0
  rcases hw with rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;have:=ax c (by simp) (ab.trans bc) cd;exact bc.ne' this
 ·rcases hv with rfl | rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl | rfl<;>first | exact h2 | omega
 ·rcases hv with rfl | rfl | rfl | rfl<;>rcases hw with rfl | rfl | rfl | rfl<;>omega
 ·rcases hv with rfl | rfl | rfl | rfl<;>omega
private theorem aA {g:Table} {t:Bool} {a b c d e:P}
  (ab:a<b) (bc:b<c) (cd:c<d) (de:d<e)
  (h1:g a b c=t) (h2:g b c d=t) (h3:g c d e=t):
  ∀u∈({a,b,c,d,e}:Finset P), ∀v∈({a,b,c,d,e}:Finset P), ∀w∈({a,b,c,d,e}:Finset P),u<v->v<w->(∀x∈({a,b,c,d,e}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b3:b.val<c.val:=bc
 have br:c.val<d.val:=cd;have bx:d.val<e.val:=de
 have cA:u.val<v.val:=uv;have cB:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu
 rcases hu with rfl | b0
 ·simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  have b1:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·exact (ax b (by simp) ab ((bc.trans cd).trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl | rfl<;>omega
  subst b1
  rcases hw with rfl | rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) cd)
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) (cd.trans de))
 ·have b1:v∈({b,c,d,e}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv b0⊢
   rcases hv with rfl | b1
   ·rcases b0 with rfl | rfl | rfl | rfl<;>omega
   ·exact b1
  have b2:w∈({b,c,d,e}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hw b0⊢
   rcases hw with rfl | b2
   ·rcases b0 with rfl | rfl | rfl | rfl<;>omega
   ·exact b2
  exact az bc cd de h2 h3 u (by simpa using b0) v b1 w b2 uv vw (fun x hx=>ax x (Finset.mem_insert_of_mem hx))
private theorem bv {g:Table} {t:Bool} {a b c d e f:P}
  (ab:a<b) (bc:b<c) (cd:c<d) (de:d<e) (ef:e<f)
  (h1:g a b c=t) (h2:g b c d=t) (h3:g c d e=t) (h4:g d e f=t):
  ∀u∈({a,b,c,d,e,f}:Finset P), ∀v∈({a,b,c,d,e,f}:Finset P), ∀w∈({a,b,c,d,e,f}:Finset P),u<v->v<w->(∀x∈({a,b,c,d,e,f}:Finset P),u<x->x<w->x=v)-> g u v w=t:=by
 intro u hu v hv w hw uv vw ax
 have hab:a.val<b.val:=ab;have b3:b.val<c.val:=bc
 have br:c.val<d.val:=cd;have bx:d.val<e.val:=de;have cA:e.val<f.val:=ef
 have cB:u.val<v.val:=uv;have cC:v.val<w.val:=vw
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu
 rcases hu with rfl | b0
 ·simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  have b1:v=b:=by
   rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
   ·omega
   ·rfl
   ·exact (ax b (by simp) ab (bc.trans vw)).symm
   ·exact (ax b (by simp) ab ((bc.trans cd).trans vw)).symm
   ·exact (ax b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
   ·rcases hw with rfl | rfl | rfl | rfl | rfl | rfl<;>omega
  subst b1
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  ·omega
  ·omega
  ·exact h1
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) cd)
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) (cd.trans de))
  ·exfalso;exact bc.ne' (ax c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
 ·have b1:v∈({b,c,d,e,f}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hv b0⊢
   rcases hv with rfl | b1
   ·rcases b0 with rfl | rfl | rfl | rfl | rfl<;>omega
   ·exact b1
  have b2:w∈({b,c,d,e,f}:Finset P):=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hw b0⊢
   rcases hw with rfl | b2
   ·rcases b0 with rfl | rfl | rfl | rfl | rfl<;>omega
   ·exact b2
  exact aA bc cd de ef h2 h3 h4 u (by simpa using b0) v b1 w b2 uv vw (fun x hx=>ax x (Finset.mem_insert_of_mem hx))
end OMA.bZ
open OMA.bZ in
theorem cz:OMA.aG.H3:=by
 classical
 dsimp only [OMA.aG.H3]
 intro g hp cD _ cE b1 b0 b2 b3 br
 by_contra bx
 have cF:I g:=by
  intro a b c d e ab bc cd de ⟨h1,h2,h3⟩
  apply cD;refine ⟨{a,b,c,d,e}, ?_, ?_⟩
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact ab;exact ab.trans bc;exact ab.trans (bc.trans cd);exact ab.trans (bc.trans (cd.trans de))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact bc;exact bc.trans cd;exact bc.trans (cd.trans de)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact cd;exact cd.trans de),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact de),Finset.card_singleton]
  ·exact fun x hx y hy z hz xy yz=>a4 hp (aA ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
 have cG:a9 g:=by
  intro a b c d e f ab bc cd de ef ⟨h1,h2,h3,h4⟩
  apply cE;refine ⟨{a,b,c,d,e,f}, ?_, ?_⟩
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl|rfl);exact ab;exact ab.trans bc;exact ab.trans (bc.trans cd);exact ab.trans (bc.trans (cd.trans de));exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact bc;exact bc.trans cd;exact bc.trans (cd.trans de);exact bc.trans (cd.trans (de.trans ef))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact cd;exact cd.trans de;exact cd.trans (de.trans ef)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact de;exact de.trans ef),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact ef),Finset.card_singleton]
  ·exact fun x hx y hy z hz xy yz=>a4 hp (bv ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
 have cB:a6 g:=by
  intro a b c d e f ac cd db ae ef fb ⟨t1,t2,f1,f2⟩
  apply bx;left
  refine ⟨a,b,{a,e,f,b},{a,c,d,b},ac.trans (cd.trans db),by simp,by simp,by simp,by simp, ?_, ?_, ?_, ?_, ?_⟩
  ·intro x hx;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)<;>
    exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
        by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
  ·exact az ae ef fb f1 f2
  ·exact az ac cd db t1 t2
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact ae;exact ae.trans ef;exact ae.trans (ef.trans fb)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact ef;exact ef.trans fb),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact fb),Finset.card_singleton]
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact ac;exact ac.trans cd;exact ac.trans (cd.trans db)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact cd;exact cd.trans db),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact db),Finset.card_singleton]
 have cC:a7 g:=by
  intro a b x d e f ax xb ad de ef fb ⟨t1,f1,f2,f3⟩
  apply bx;right
  refine ⟨a,b,{a,d,e,f,b},{a,x,b},ax.trans xb,by simp,by simp,by simp,by simp, ?_, ?_, ?_, ?_, ?_⟩
  ·intro u hu;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
   rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)<;>
    exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
        by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
  ·exact aA ad de ef fb f1 f2 f3
  ·exact bu ax xb t1
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl|rfl);exact ad;exact ad.trans de;exact ad.trans (de.trans ef);exact ad.trans (de.trans (ef.trans fb))),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl|rfl);exact de;exact de.trans ef;exact de.trans (ef.trans fb)),
     card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro x (rfl|rfl);exact ef;exact ef.trans fb),
     card_cons (by simp only [Finset.mem_singleton];rintro x rfl;exact fb),Finset.card_singleton]
  ·rw [card_cons (by simp only [Finset.mem_insert,Finset.mem_singleton];rintro y (rfl|rfl);exact ax;exact ax.trans xb),
     card_cons (by simp only [Finset.mem_singleton];rintro y rfl;exact xb),Finset.card_singleton]
 have cA:aj g:=⟨b1.1,b1.2,b0.1,b0.2.1,b0.2.2.1,b0.2.2.2,b2.1,b2.2,b3.1,b3.2,br.1,br.2⟩
 exact bs hp cF cG cB cC cA
end
theorem OMA.solution:OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1.H3:=OMA.aG.main cx cy cz
