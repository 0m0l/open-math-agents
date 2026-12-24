import OMAStatements.S_mo_458525
/-! Root = H1∧H2∧H3 of reduction mo-458525.R1 (@i-qedaudit). H2 by @markgoho (#229408), H3 by @markgoho (#229408),
inlined and minified for the size limit. H1 follows from H2 (edge counts separate return counts). -/
namespace OMAR1
open OMA.S_mo_458525
def H1:Prop:=
  ∀ n : ℕ, 4 ≤ n →
    HasGraphInjection {p:DyckWord // p.semilength=n - 3} n (fun _=>True)
def H2:Prop:=
  ∀ n m : ℕ, 1 ≤ n →
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n+3) (fun e=>e=2*n+3+m)
def H3:Prop:=
  ∀ n : ℕ, 4 ≤ n →
    HasGraphInjection {p : DyckWord // p.semilength = n - 4}
      n (fun e=>e=3*n - 6)
end OMAR1
open OMA.S_mo_458525
namespace OMA_mo_458525_H2
def ZiU (m:ℕ) (i j:Fin m):Prop:= i.val+2<=j.val∧¬ (i.val=0∧j.val+1=m)
instance (m:ℕ) (i j:Fin m):Decidable (ZiU m i j):=by unfold ZiU; infer_instance
def ZiK {m:ℕ} (e₁ e₂:Fin m×Fin m):Prop:=
 (e₁.1.val<e₂.1.val∧e₂.1.val<e₁.2.val∧e₁.2.val<e₂.2.val)∨
 (e₂.1.val<e₁.1.val∧e₁.1.val<e₂.2.val∧e₂.2.val<e₁.2.val)
instance {m:ℕ} (e₁ e₂:Fin m×Fin m):Decidable (ZiK e₁ e₂):=by unfold ZiK; infer_instance
def Zfq (m:ℕ) (D:Finset (Fin m×Fin m)):Prop:= (∀ e∈D,ZiU m e.1 e.2)∧∀ e₁∈D,∀ e₂∈D,¬ ZiK e₁ e₂
instance (m:ℕ) (D:Finset (Fin m×Fin m)):Decidable (Zfq m D):=by unfold Zfq; infer_instance
def ZiG (m:ℕ) (i j:Fin m):Prop:= (i.val+1)%m=j.val∨(j.val+1)%m=i.val
instance (m:ℕ) (i j:Fin m):Decidable (ZiG m i j):=by unfold ZiG; infer_instance
lemma Zfc {m:ℕ} {i j:Fin m} (h:ZiG m i j):ZiG m j i:=by
 rcases h with h | h
 · exact Or.inr h
 · exact Or.inl h
lemma ZdA {m:ℕ} (hm:2<=m) (i:Fin m):¬ ZiG m i i:=by
 rintro (h | h)<;>
 ·
  have hi := i.isLt
  by_cases h1:i.val+1< m
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  ·
   have h2 : i.val + 1 = m := by omega
   rw [h2,Nat.mod_self] at h; omega
def ZhJ (m : ℕ) (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2):SimpleGraph (Fin m) where
 Adj i j:=ZiG m i j∨(i,j)∈D∨(j,i)∈D
 symm:=⟨fun _ _ h=>by
  rcases h with h | h | h
  · exact Or.inl (Zfc h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)⟩
 loopless:=⟨fun i h=>by
  rcases h with h | h | h
  · exact ZdA (by omega) i h
  · have h1:=(hD (i,i) h).1; dsimp at h1; omega
  · have h1:=(hD (i,i) h).1; dsimp at h1; omega⟩
def Zjk (m:ℕ):Fin (m+1):=⟨m,Nat.lt_succ_self m⟩
def ZiD (m : ℕ) (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2) (A:Finset (Fin m)):SimpleGraph (Fin (m+1)) where
 Adj u v:=
  if hu:u.val< m then
   if hv:v.val< m then (ZhJ m hm D hD).Adj ⟨u.val,hu⟩ ⟨v.val,hv⟩
   else
    ⟨u.val,hu⟩∈A
  else
   if hv:v.val< m then ⟨v.val,hv⟩∈A
   else
    False
 symm:=⟨fun u v h=>by
  by_cases hu : u.val < m <;> by_cases hv : v.val < m <;>
   simp only [hu,hv,dite_true,dite_false] at h ⊢
  · exact (ZhJ m hm D hD).symm.symm _ _ h
  · exact h
  · exact h⟩
 loopless:=⟨fun u h=>by
  by_cases hu:u.val< m<;>simp only [hu,dite_true,dite_false] at h
  · exact (ZhJ m hm D hD).loopless.irrefl ⟨u.val,hu⟩ h⟩
noncomputable def Zhc (m:ℕ) (u:Fin (m+1)):EuclideanSpace ℝ (Fin 2):=
 WithLp.toLp 2 (if u.val< m then ![((u.val+1:ℕ):ℝ),(((u.val+1:ℕ):ℝ))^2]
 else
  ![0, -(((m+1:ℕ):ℝ))^2])
lemma ZaZ {m : ℕ} (u : Fin (m + 1)) (hu : u.val < m) :
  Zhc m u 0=((u.val+1:ℕ):ℝ):=by
 simp [Zhc,hu]
lemma ZaO {m : ℕ} (u : Fin (m + 1)) (hu : u.val < m) :
  Zhc m u 1=(((u.val+1:ℕ):ℝ))^2:=by
 simp [Zhc,hu]
lemma Zan {m : ℕ} (u : Fin (m + 1)) (hu : ¬ u.val < m) :
  Zhc m u 0=0:=by
 simp [Zhc,hu]
lemma Zav {m : ℕ} (u : Fin (m + 1)) (hu : ¬ u.val < m) :
  Zhc m u 1= -(((m+1:ℕ):ℝ))^2:=by
 simp [Zhc,hu]
lemma Zam (m:ℕ):Function.Injective (Zhc m):=by
 intro u v huv
 have h0:Zhc m u 0=Zhc m v 0:=congrArg (fun p=>p 0) huv
 by_cases hu:u.val< m<;>by_cases hv:v.val< m
 · rw [ZaZ u hu, ZaZ v hv] at h0; have hl0:u.val+1=v.val+1:=Nat.cast_inj.mp h0; exact Fin.ext (by omega)
 ·
  rw [ZaZ u hu, Zan v hv] at h0
  have:(0:ℝ)<((u.val+1:ℕ):ℝ):=by positivity
  linarith
 ·
  rw [Zan u hu, ZaZ v hv] at h0
  have:(0:ℝ)<((v.val+1:ℕ):ℝ):=by positivity
  linarith
 · exact Fin.ext (by omega)
lemma Zaz {p q x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ p q):
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
   x 0=s*p 0+t*q 0∧x 1=s*p 1+t*q 1:=by
 rcases hx with ⟨s,t,hs,ht,hst,rfl⟩
 exact ⟨s,t,hs,ht,hst,by simp,by simp⟩
lemma Zba {m : ℕ} {a b : Fin (m + 1)} (ha : a.val < m) (hb : b.val < m)
  (hab:a≠b) {x:EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ (Zhc m a) (Zhc m b)):
  0<x 1 - (x 0)^2∧
  x 1 - (x 0)^2=(x 0 - Zhc m a 0)*(Zhc m b 0 - x 0)∧
  (a.val<b.val ->Zhc m a 0<x 0∧x 0<Zhc m b 0):=by
 obtain ⟨s,t,hs,ht,hst,hx0,hx1⟩:=Zaz hx
 have hpa:Zhc m a 1=(Zhc m a 0)^2:=by rw [ZaZ a ha,ZaO a ha]
 have hpb:Zhc m b 1=(Zhc m b 0)^2:=by rw [ZaZ b hb,ZaO b hb]
 have hH:Zhc m a 0≠Zhc m b 0:=by rw [ZaZ a ha,ZaZ b hb]; intro ho; have:a.val+1=b.val+1:=Nat.cast_inj.mp ho; exact hab (Fin.ext (by omega))
 have hjI:x 1 - (x 0)^2=s*t*(Zhc m a 0 - Zhc m b 0)^2:=by
  rw [hx0,hx1,hpa,hpb]
  have h1:s=1 - t:=by linarith
  rw [h1]; ring
 have hjH:x 1 - (x 0)^2=(x 0 - Zhc m a 0)*(Zhc m b 0 - x 0):=by
  rw [hx0,hx1,hpa,hpb]
  have h1:s=1 - t:=by linarith
  rw [h1]; ring
 refine ⟨?_,hjH,?_⟩
 · rw [hjI]; have hsq:0<(Zhc m a 0 - Zhc m b 0)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr hH); positivity
 ·
  intro hY
  have hl2:Zhc m a 0<Zhc m b 0:=by rw [ZaZ a ha,ZaZ b hb]; exact Nat.cast_lt.mpr (by omega)
  rw [hx0]
  have h1:s=1 - t:=by linarith
  rw [h1]
  constructor<;>nlinarith
lemma ZaW {m : ℕ} {a b : Fin (m + 1)} (ha : ¬ a.val < m) (hb : b.val < m)
  {x:EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ (Zhc m a) (Zhc m b)):
  x 1 - (x 0)^2<0∧0<x 0:=by
 obtain ⟨s,t,hs,ht,hst,hx0,hx1⟩:=Zaz hx
 rw [Zan a ha,ZaZ b hb] at hx0
 rw [Zav a ha,ZaO b hb] at hx1
 have hgE:(0:ℝ)<((b.val+1:ℕ):ℝ):=by positivity
 have hko:((b.val+1:ℕ):ℝ)<((m+1:ℕ):ℝ):=by exact_mod_cast (by omega:b.val+1< m+1)
 have hsq:(((b.val+1:ℕ):ℝ))^2<(((m+1:ℕ):ℝ))^2:=by nlinarith
 constructor
 ·
  rw [hx0, hx1]
  have h1:s=1 - t:=by linarith
  have hid : s * -(((m + 1 : ℕ) : ℝ)) ^ 2 + t * (((b.val + 1 : ℕ) : ℝ)) ^ 2 -
    (s*0+t*((b.val+1:ℕ):ℝ))^2=
    s*(t*(((b.val+1:ℕ):ℝ))^2 - (((m+1:ℕ):ℝ))^2):=by
   rw [h1]; ring
  rw [hid]
  have:t*(((b.val+1:ℕ):ℝ))^2 - (((m+1:ℕ):ℝ))^2<0:=by nlinarith
  nlinarith
 · rw [hx0]; nlinarith
lemma ZaL {m : ℕ} {a b c : Fin (m + 1)}
  (ha:¬ a.val< m) (hb:b.val< m) (hc:c.val< m) (hbc:b≠c):
  Disjoint (openSegment ℝ (Zhc m a) (Zhc m b))
       (openSegment ℝ (Zhc m a) (Zhc m c)):=by
 rw [Set.disjoint_left]
 intro x hxb hxc
 obtain ⟨s1,t1,hs1,ht1,hlY,hjo,hjm⟩:=Zaz hxb
 obtain ⟨s2,t2,hs2,ht2,hlX,hjn,hjl⟩:=Zaz hxc
 rw [Zan a ha,ZaZ b hb] at hjo
 rw [Zav a ha,ZaO b hb] at hjm
 rw [Zan a ha,ZaZ c hc] at hjn
 rw [Zav a ha,ZaO c hc] at hjl
 set xb:ℝ:=((b.val+1:ℕ):ℝ)
 set xc:ℝ:=((c.val+1:ℕ):ℝ)
 set M:ℝ:=(((m+1:ℕ):ℝ))^2
 have hgE:0<xb:=by positivity
 have hj9:0<xc:=by positivity
 have hkn:xb<((m+1:ℕ):ℝ):=Nat.cast_lt.mpr (by omega)
 have hkl:xc<((m+1:ℕ):ℝ):=Nat.cast_lt.mpr (by omega)
 have hiO:xb*xc<M:=by nlinarith
 have hH:xb≠xc:=by intro ho; have:b.val+1=c.val+1:=Nat.cast_inj.mp ho; exact hbc (Fin.ext (by omega))
 have hhi:s1=1 - t1:=by linarith
 have hhh:s2=1 - t2:=by linarith
 have hh7:t1*xb=t2*xc:=by linarith
 have hh5:(1 - t1)*(-M)+t1*xb^2=(1 - t2)*(-M)+t2*xc^2:=by rw [<- hhi,<- hhh]; linarith
 have hl3:(t1 - t2)*M+t1*xb^2 - t2*xc^2=0:=by linarith
 have hJ:t1*xb*(xb - xc)*(xb*xc - M)=0:=by
  have h2:(t1 - t2)*(xb*xc)=t1*xb*(xc - xb):=by
   calc
      (t1 - t2) * (xb * xc) = t1 * xb * xc - t2 * xc * xb := by ring
    _=t1*xb*xc - t1*xb*xb:=by rw [<- hh7]
    _=t1*xb*(xc - xb):=by ring
  have h3:(t1*xb^2 - t2*xc^2)*(xb*xc)=t1*xb*(xb - xc)*(xb*xc):=by
   calc
      (t1 * xb ^ 2 - t2 * xc ^ 2) * (xb * xc)
     =(t1*xb*xb - t2*xc*xc)*(xb*xc):=by ring
    _=(t1*xb*xb - t1*xb*xc)*(xb*xc):=by rw [<- hh7]
    _=t1*xb*(xb - xc)*(xb*xc):=by ring
  have h4:((t1 - t2)*M+(t1*xb^2 - t2*xc^2))*(xb*xc)=0:=by
   have:(t1 - t2)*M+(t1*xb^2 - t2*xc^2)=0:=by linarith
   rw [this,zero_mul]
  linear_combination h4 - M*h2 - h3
 have hlS:0<t1*xb:=by positivity
 have hda:xb - xc≠0:=sub_ne_zero.mpr hH
 have hjC:xb*xc - M≠0:=ne_of_lt (sub_neg.mpr hiO)
 rcases mul_eq_zero.mp hJ with h | h
 ·
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact hda h
 · exact hjC h
lemma ZaS {m : ℕ} {hm : 3 <= m} {D : Finset (Fin m × Fin m)}
  (hD:Zfq m D) {a b c d:Fin m}
  (hab:(ZhJ m hm D hD.1).Adj a b)
  (hcd:(ZhJ m hm D hD.1).Adj c d)
  (hj3:a.val<b.val) (hj2:c.val<d.val):
  ¬ ((a.val < c.val ∧ c.val < b.val ∧ b.val < d.val) ∨
    (c.val<a.val∧a.val<d.val∧d.val<b.val)):=by
 have hgk : ∀ x y : Fin m, (ZhJ m hm D hD.1).Adj x y -> x.val < y.val ->
   y.val=x.val+1∨(x.val=0∧y.val+1=m)∨(x,y)∈D:=by
  intro x y hxy hY
  rcases hxy with (h | h) | h | h
  ·
   by_cases hx : x.val + 1 < m
   · rw [Nat.mod_eq_of_lt hx] at h; exact Or.inl h.symm
   ·
     have : x.val + 1 = m := by omega
     rw [this,Nat.mod_self] at h; omega
  ·
   by_cases hy : y.val + 1 < m
   · rw [Nat.mod_eq_of_lt hy] at h; omega
   ·
     have : y.val + 1 = m := by omega
     rw [this,Nat.mod_self] at h; exact Or.inr (Or.inl ⟨h.symm,this⟩)
  · exact Or.inr (Or.inr h)
  · have h1:=(hD.1 (y,x) h).1; dsimp at h1; omega
 rcases hgk a b hab hj3 with h1 | ⟨h1,h2⟩ | h1
 · rintro (⟨_,_,_⟩ | ⟨_,_,_⟩)<;>omega
 · rintro (⟨_,_,_⟩ | ⟨_,_,_⟩)<;>omega
 ·
  rcases hgk c d hcd hj2 with h2 | ⟨h2, h3⟩ | h2
  · rintro (⟨_,_,_⟩ | ⟨_,_,_⟩)<;>omega
  · rintro (⟨_,_,_⟩ | ⟨_,_,_⟩)<;>omega
  · exact hD.2 (a,b) h1 (c,d) h2
lemma ZJ (m : ℕ) (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:Zfq m D) (A:Finset (Fin m)):
  HasPlaneDrawing (ZiD m hm D hD.1 A):=by
 refine ⟨⟨Zhc m,Zam m⟩,?_,?_⟩
 ·
  intro a b v hab hv
  dsimp only [Function.Embedding.coeFn_mk] at hv ⊢
  have hcG:a≠b:=(ZiD m hm D hD.1 A).ne_of_adj hab
  by_cases ha:a.val< m<;>by_cases hb:b.val< m
  ·
   have hdN := (Zba ha hb hcG hv).1
   by_cases hbv:v.val< m
   · rw [ZaZ v hbv,ZaO v hbv] at hdN; linarith
   · rw [Zan v hbv, Zav v hbv] at hdN; have:(0:ℝ)<=(((m+1:ℕ):ℝ))^2:=sq_nonneg _; linarith
  ·
   rw [openSegment_symm] at hv
   have ⟨hdN,hx0⟩:=ZaW hb ha hv
   by_cases hbv:v.val< m
   · rw [ZaZ v hbv,ZaO v hbv] at hdN; linarith
   · rw [Zan v hbv] at hx0; linarith
  ·
   have ⟨hdN, hx0⟩ := ZaW ha hb hv
   by_cases hbv:v.val< m
   · rw [ZaZ v hbv,ZaO v hbv] at hdN; linarith
   · rw [Zan v hbv] at hx0; linarith
  · simp [ZiD,ha,hb] at hab
 ·
  intro a b c d hab hcd hH
  dsimp only [Function.Embedding.coeFn_mk]
  have hcG:a≠b:=(ZiD m hm D hD.1 A).ne_of_adj hab
  have hen:c≠d:=(ZiD m hm D hD.1 A).ne_of_adj hcd
  by_cases ha : a.val < m <;> by_cases hb : b.val < m <;>
   by_cases hc:c.val< m<;>by_cases hd:d.val< m
  ·
   have hbP : ∀ a' b' c' d' : Fin (m + 1),
     (ha':a'.val< m) ->(hb':b'.val< m) ->(hc':c'.val< m) ->(hd':d'.val< m) ->
     (ZiD m hm D hD.1 A).Adj a' b' ->(ZiD m hm D hD.1 A).Adj c' d' ->
     a'.val<b'.val ->c'.val<d'.val ->¬ (a'=c'∧b'=d') ->
     Disjoint (openSegment ℝ (Zhc m a') (Zhc m b'))
       (openSegment ℝ (Zhc m c') (Zhc m d')):=by
    intro a' b' c' d' ha' hb' hc' hd' hjZ hjP hhA hhz hhv
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1:=Zba ha' hb' (by intro h; subst h; omega) hx1
    have h2:=Zba hc' hd' (by intro h; subst h; omega) hx2
    have ⟨hxa,hxb⟩:=h1.2.2 hhA
    have ⟨hxc,hxd⟩:=h2.2.2 hhz
    have ho : (x 0 - Zhc m a' 0) * (Zhc m b' 0 - x 0) =
      (x 0 - Zhc m c' 0)*(Zhc m d' 0 - x 0):=by linarith [h1.2.1,h2.2.1]
    have hdP:(ZhJ m hm D hD.1).Adj ⟨a'.val,ha'⟩ ⟨b'.val,hb'⟩:=by simpa [ZiD,ha',hb'] using hjZ
    have hgS:(ZhJ m hm D hD.1).Adj ⟨c'.val,hc'⟩ ⟨d'.val,hd'⟩:=by simpa [ZiD,hc',hd'] using hjP
    have hnc:=ZaS hD hdP hgS hhA hhz
    dsimp at hnc
    have hkd:a'.val<d'.val:=by have:Zhc m a' 0<Zhc m d' 0:=lt_trans hxa hxd; rw [ZaZ a' ha',ZaZ d' hd'] at this; have:a'.val+1<d'.val+1:=Nat.cast_lt.mp this; omega
    have hkc:c'.val<b'.val:=by have:Zhc m c' 0<Zhc m b' 0:=lt_trans hxc hxb; rw [ZaZ c' hc',ZaZ b' hb'] at this; have:c'.val+1<b'.val+1:=Nat.cast_lt.mp this; omega
    have haU:(a'.val<=c'.val∧d'.val<=b'.val)∨(c'.val<=a'.val∧b'.val<=d'.val):=by omega
    rcases haU with ⟨hac,hdb⟩ | ⟨hca,hbd⟩
    ·
     have hdK:a'.val<c'.val∨d'.val<b'.val:=by by_contra h; push Not at h; exact hhv ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
     have h1R:Zhc m a' 0<=Zhc m c' 0:=by rw [ZaZ a' ha',ZaZ c' hc']; exact Nat.cast_le.mpr (by omega)
     have h2R:Zhc m d' 0<=Zhc m b' 0:=by rw [ZaZ d' hd',ZaZ b' hb']; exact Nat.cast_le.mpr (by omega)
     rcases hdK with hY | hY
     ·
      have h1S:Zhc m a' 0<Zhc m c' 0:=by rw [ZaZ a' ha',ZaZ c' hc']; exact Nat.cast_lt.mpr (by omega)
      nlinarith
     ·
      have h2S:Zhc m d' 0<Zhc m b' 0:=by rw [ZaZ d' hd',ZaZ b' hb']; exact Nat.cast_lt.mpr (by omega)
      nlinarith
    ·
     have hdK:c'.val<a'.val∨b'.val<d'.val:=by by_contra h; push Not at h; exact hhv ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
     have h1R:Zhc m c' 0<=Zhc m a' 0:=by rw [ZaZ c' hc',ZaZ a' ha']; exact Nat.cast_le.mpr (by omega)
     have h2R:Zhc m b' 0<=Zhc m d' 0:=by rw [ZaZ b' hb',ZaZ d' hd']; exact Nat.cast_le.mpr (by omega)
     rcases hdK with hY | hY
     ·
      have h1S:Zhc m c' 0<Zhc m a' 0:=by rw [ZaZ c' hc',ZaZ a' ha']; exact Nat.cast_lt.mpr (by omega)
      nlinarith
     ·
      have h2S:Zhc m b' 0<Zhc m d' 0:=by rw [ZaZ b' hb',ZaZ d' hd']; exact Nat.cast_lt.mpr (by omega)
      nlinarith
   rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hcG) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hen) with h2 | h2
   · exact hbP a b c d ha hb hc hd hab hcd h1 h2 (fun h=>hH (Or.inl h))
   · rw [openSegment_symm ℝ (Zhc m c)]; exact hbP a b d c ha hb hd hc hab hcd.symm h1 h2 (fun ⟨h3,h4⟩=>hH (Or.inr ⟨h3,h4⟩))
   · rw [openSegment_symm ℝ (Zhc m a)]; exact hbP b a c d hb ha hc hd hab.symm hcd h1 h2 (fun ⟨h3,h4⟩=>hH (Or.inr ⟨h4,h3⟩))
   · rw [openSegment_symm ℝ (Zhc m a), openSegment_symm ℝ (Zhc m c)]; exact hbP b a d c hb ha hd hc hab.symm hcd.symm h1 h2 (fun ⟨h3,h4⟩=>hH (Or.inl ⟨h4,h3⟩))
  ·
   rw [Set.disjoint_left]; intro x hx1 hx2
   rw [openSegment_symm] at hx2
   linarith [(Zba ha hb hcG hx1).1,(ZaW hd hc hx2).1]
  · rw [Set.disjoint_left]; intro x hx1 hx2; linarith [(Zba ha hb hcG hx1).1,(ZaW hc hd hx2).1]
  · simp [ZiD,hc,hd] at hcd
  · rw [Set.disjoint_left]; intro x hx1 hx2; rw [openSegment_symm] at hx1; linarith [(Zba hc hd hen hx2).1,(ZaW hb ha hx1).1]
  ·
   have hbd:b=d:=Fin.ext (by omega)
   subst hbd
   rw [openSegment_symm ℝ (Zhc m a),openSegment_symm ℝ (Zhc m c)]
   exact ZaL hb ha hc (fun h=>hH (Or.inl ⟨h,rfl⟩))
  ·
   have hbc : b = c := Fin.ext (by omega)
   subst hbc
   rw [openSegment_symm ℝ (Zhc m a)]
   exact ZaL hb ha hd (fun h=>hH (Or.inr ⟨h,rfl⟩))
  · simp [ZiD,hc,hd] at hcd
  · rw [Set.disjoint_left]; intro x hx1 hx2; linarith [(Zba hc hd hen hx2).1,(ZaW ha hb hx1).1]
  ·
   have had : a = d := Fin.ext (by omega)
   subst had
   rw [openSegment_symm ℝ (Zhc m c)]
   exact ZaL ha hb hc (fun h=>hH (Or.inr ⟨rfl,h⟩))
  ·
   have hac : a = c := Fin.ext (by omega)
   subst hac
   exact ZaL ha hb hd (fun h=>hH (Or.inl ⟨rfl,h⟩))
  · simp [ZiD,hc,hd] at hcd
  · simp [ZiD,ha,hb] at hab
  · simp [ZiD,ha,hb] at hab
  · simp [ZiD,ha,hb] at hab
  · simp [ZiD,ha,hb] at hab
lemma ZcA {m x k : ℕ} (hx : x < m) (hF : 0 < k) (hkm : k < m) :
  (x+k)%m≠x:=by
 by_cases hY:x+k< m
 · rw [Nat.mod_eq_of_lt hY]; omega
 ·
  have h1:(x+k)%m=x+k - m:=by
   have h2:x+k=(x+k - m)+m:=by omega
   conv_lhs=>rw [h2]
   rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [h1]; omega
lemma ZaH {m a b : ℕ} (ha : a < m) (hb : b < m) :
  (a+(b+m - a)%m)%m=b:=by
 by_cases hle:a<=b
 ·
  have h1:(b+m - a)%m=b - a:=by
   have h2:b+m - a=(b - a)+m:=by omega
   rw [h2,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [h1,show a+(b - a)=b by omega,Nat.mod_eq_of_lt hb]
 ·
  have h1 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
  rw [h1,show a+(b+m - a)=b+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
lemma ZeE (m : ℕ) (hm : 3 <= m) (k : ℕ) :
  ZiG m ⟨k%m,Nat.mod_lt k (by omega)⟩ ⟨(k+1)%m,Nat.mod_lt (k+1) (by omega)⟩:=by
 left
 simp [Nat.add_mod]
lemma Zby {m : ℕ} (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2) (S:Finset (Fin m))
  (s0:Fin m) (d:ℕ)
  (haZ:∀ j≤d,(⟨(s0.val+j)%m,Nat.mod_lt _ (by omega)⟩:Fin m)∉S):
  ((ZhJ m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable
   ⟨s0,by
    have h0:=haZ 0 (Nat.zero_le d)
    have heh:(⟨(s0.val+0)%m,Nat.mod_lt _ (by omega)⟩:Fin m)=s0:= Fin.ext (by simp [Nat.mod_eq_of_lt s0.isLt])
    rwa [heh] at h0⟩
   ⟨⟨(s0.val+d)%m,Nat.mod_lt _ (by omega)⟩,haZ d (le_refl d)⟩:=by
 induction d with
 | zero=>
  have h1:(⟨(s0.val+0)%m,Nat.mod_lt _ (by omega)⟩:Fin m)=s0:= Fin.ext (by simp [Nat.mod_eq_of_lt s0.isLt])
  have h2 : (⟨⟨(s0.val + 0) % m, Nat.mod_lt _ (by omega)⟩, haZ 0 (le_refl 0)⟩ :
    ↥((S:Set (Fin m))ᶜ))=⟨s0,by
     have h0:=haZ 0 (Nat.zero_le 0)
     rwa [h1] at h0⟩:=Subtype.ext h1
  rw [h2]
 | succ d ih=>
  have haw:=ih (fun j hj=>haZ j (by omega))
  refine haw.trans (SimpleGraph.Adj.reachable ?_)
  show (ZhJ m hm D hD).Adj
   ⟨(s0.val+d)%m,Nat.mod_lt _ (by omega)⟩
   ⟨(s0.val+(d+1))%m,Nat.mod_lt _ (by omega)⟩
  left
  have haa:=ZeE m hm (s0.val+d)
  simpa [Nat.add_assoc] using haa
lemma Zv {m : ℕ} (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2) (S:Finset (Fin m)) (hS:S.card<=1):
  ((ZhJ m hm D hD).induce (S:Set (Fin m))ᶜ).Connected:=by
 have hH:Nonempty ↥((S:Set (Fin m))ᶜ):=by
  have hY:S.card<Fintype.card (Fin m):=by simp; omega
  obtain ⟨x,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card hY
  exact ⟨⟨x,hx.2⟩⟩
 rw [SimpleGraph.connected_iff]
 refine ⟨?_,hH⟩
 intro ⟨u,hu⟩ ⟨v,hv⟩
 by_cases hS0:S=∅
 ·
  have hcK:=fun (w:Fin m)=> Zby hm D hD S ⟨0,by omega⟩ w.val (fun j _=>by simp [hS0])
  have h1 : ((ZhJ m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable
    ⟨⟨0,by omega⟩,by simp [hS0]⟩ ⟨u,hu⟩:=by
   have hu':(⟨(0+u.val)%m,Nat.mod_lt _ (by omega)⟩:Fin m)=u:= Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
   have:=hcK u
   convert this using 1; exact Subtype.ext hu'.symm
  have h2 : ((ZhJ m hm D hD).induce (S : Set (Fin m))ᶜ).Reachable
    ⟨⟨0,by omega⟩,by simp [hS0]⟩ ⟨v,hv⟩:=by
   have hW:(⟨(0+v.val)%m,Nat.mod_lt _ (by omega)⟩:Fin m)=v:= Fin.ext (by simp [Nat.mod_eq_of_lt v.isLt])
   have:=hcK v
   convert this using 1; exact Subtype.ext hW.symm
  exact h1.symm.trans h2
 ·
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
  have hdQ:S={s}:=by have h1:({s}:Finset (Fin m))⊆S:=Finset.singleton_subset_iff.mpr hs; exact (Finset.eq_of_subset_of_card_le h1 (by simp; omega)).symm
  set s0:Fin m:=⟨(s.val+1)%m,Nat.mod_lt _ (by omega)⟩
  have hs0:s0∉S:=by rw [hdQ,Finset.mem_singleton]; intro ho; exact ZcA s.isLt (by omega) (by omega) (congrArg Fin.val ho)
  have hbG : ∀ w : Fin m, (hw : w ∉ S) ->
    ((ZhJ m hm D hD).induce (S:Set (Fin m))ᶜ).Reachable ⟨s0,hs0⟩ ⟨w,hw⟩:=by
   intro w hw
   have hws:w≠s:=by rw [hdQ,Finset.mem_singleton] at hw; exact hw
   set d:=(w.val+m - s0.val)%m
   have hat:(s0.val+d)%m=w.val:=ZaH s0.isLt w.isLt
   have hiH:d< m - 1:=by
    have hjN:d< m:=Nat.mod_lt _ (by omega)
    by_contra hge
    have hiI:d=m - 1:=by omega
    rw [hiI] at hat
    have hlR:(s0.val+(m - 1))%m=s.val:=by
     dsimp [s0]
     rw [Nat.mod_add_mod, show s.val + 1 + (m - 1) = s.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt s.isLt]
    exact hws (Fin.ext (by omega))
   have haZ:∀ j≤d,(⟨(s0.val+j)%m,Nat.mod_lt _ (by omega)⟩:Fin m)∉S:=by intro j hj; rw [hdQ,Finset.mem_singleton]; intro ho; have hai:(s0.val+j)%m=s.val:=congrArg Fin.val ho; dsimp [s0] at hai; rw [Nat.mod_add_mod,Nat.add_assoc] at hai; exact ZcA s.isLt (by omega) (by omega) hai
   have hcK:=Zby hm D hD S s0 d haZ
   have heh:(⟨(s0.val+d)%m,Nat.mod_lt _ (by omega)⟩:Fin m)=w:=Fin.ext hat
   convert hcK using 1
   exact Subtype.ext heh.symm
  exact (hbG u hu).symm.trans (hbG v hv)
lemma Zi {m : ℕ} (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2) {u v:Fin m} (huv:ZiG m u v):
  ((ZhJ m hm D hD).induce ({u,v}:Set (Fin m))ᶜ).Connected:=by
 have hgn : ∀ a b : Fin m, (a.val + 1) % m = b.val ->
   ((ZhJ m hm D hD).induce (({a,b}:Finset (Fin m)):Set (Fin m))ᶜ).Connected:=by
  intro a b hab
  set s0:Fin m:=⟨(b.val+1)%m,Nat.mod_lt _ (by omega)⟩
  have hfS:s0≠a:=by intro h; have hai:(b.val+1)%m=a.val:=congrArg Fin.val h; rw [<- hab,Nat.mod_add_mod,Nat.add_assoc] at hai; exact ZcA a.isLt (by omega) (by omega) hai
  have hfR:s0≠b:=by intro h; exact ZcA b.isLt (by omega) (by omega) (congrArg Fin.val h)
  have hs0:s0∉({a,b}:Finset (Fin m)):=by simp [hfS,hfR]
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨s0,hs0⟩⟩⟩
  have hbG : ∀ w : Fin m, (hw : w ∉ ({a, b} : Finset (Fin m))) ->
    ((ZhJ m hm D hD).induce (({a, b} : Finset (Fin m)) : Set (Fin m))ᶜ).Reachable
     ⟨s0,hs0⟩ ⟨w,hw⟩:=by
   intro w hw
   have hwa:w≠a:=by intro h; subst h; simp at hw
   have hwb:w≠b:=by intro h; subst h; simp at hw
   set d:=(w.val+m - s0.val)%m
   have hat:(s0.val+d)%m=w.val:=ZaH s0.isLt w.isLt
   have heC:∀ k:ℕ,(s0.val+k)%m=(a.val+(2+k))%m:=by intro k; dsimp [s0]; rw [Nat.mod_add_mod,<- hab,Nat.add_assoc,Nat.mod_add_mod]; congr 1; omega
   have hiH:d< m - 2:=by
    have hjN:d< m:=Nat.mod_lt _ (by omega)
    by_contra hge
    have hhN:d=m - 1∨d=m - 2:=by omega
    rcases hhN with hd1 | hd2
    ·
     rw [hd1] at hat
     have:(s0.val+(m - 1))%m=b.val:=by
      dsimp [s0]
      rw [Nat.mod_add_mod, show b.val + 1 + (m - 1) = b.val + m by omega,
       Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]
     exact hwb (Fin.ext (by omega))
    ·
     rw [hd2] at hat
     have:(s0.val+(m - 2))%m=a.val:=by rw [heC,show 2+(m - 2)=m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
     exact hwa (Fin.ext (by omega))
   have haZ : ∀ j ≤ d,
     (⟨(s0.val+j)%m,Nat.mod_lt _ (by omega)⟩:Fin m)∉({a,b}:Finset (Fin m)):=by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · intro ho; have hai:(s0.val+j)%m=a.val:=congrArg Fin.val ho; rw [heC] at hai; exact ZcA a.isLt (by omega) (by omega) hai
    · intro ho; have hai:(s0.val+j)%m=b.val:=congrArg Fin.val ho; dsimp [s0] at hai; rw [Nat.mod_add_mod,Nat.add_assoc] at hai; exact ZcA b.isLt (by omega) (by omega) hai
   have hcK:=Zby hm D hD {a,b} s0 d haZ
   have heh:(⟨(s0.val+d)%m,Nat.mod_lt _ (by omega)⟩:Fin m)=w:=Fin.ext hat
   have hiF : (⟨⟨(s0.val + d) % m, Nat.mod_lt _ (by omega)⟩, haZ d (le_refl d)⟩ :
     ↥((({a,b}:Finset (Fin m)):Set (Fin m))ᶜ))=⟨w,hw⟩:=Subtype.ext heh
   exact hiF ▸ hcK
  intro ⟨x,hx⟩ ⟨y,hy⟩
  exact (hbG x hx).symm.trans (hbG y hy)
 rcases huv with h | h
 ·
  have hfO : (({u, v} : Finset (Fin m)) : Set (Fin m)) = ({u, v} : Set (Fin m)) := by simp
  rw [<- hfO]; exact hgn u v h
 ·
  have hfO:(({v,u}:Finset (Fin m)):Set (Fin m))=({u,v}:Set (Fin m)):=by ext x; simp [or_comm]
  rw [<- hfO]; exact hgn v u h
lemma Zn {m : ℕ} (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:Zfq m D) {u v:Fin m} (huv:(u,v)∈D):
  ¬ ((ZhJ m hm D hD.1).induce ({u,v}:Set (Fin m))ᶜ).Connected:=by
 have hch:=hD.1 (u,v) huv
 dsimp [ZiU] at hch
 intro hay
 set w1:Fin m:=⟨u.val+1,by omega⟩
 have hw1:w1∉({u,v}:Set (Fin m)):=by simp [w1,Fin.ext_iff]; omega
 have heO:∃ w2:Fin m,(w2.val<u.val∨v.val<w2.val):=by
  by_cases hu0:u.val=0
  · exact ⟨⟨m - 1,by omega⟩,Or.inr (by dsimp; omega)⟩
  · exact ⟨⟨0,by omega⟩,Or.inl (by dsimp; omega)⟩
 obtain ⟨w2,hka⟩:=heO
 have hw2:w2∉({u,v}:Set (Fin m)):=by simp [Fin.ext_iff]; omega
 have hbG:=hay.preconnected ⟨w1,hw1⟩ ⟨w2,hw2⟩
 obtain ⟨p⟩:=hbG
 have him : ∀ {x y : ↥(({u, v} : Set (Fin m))ᶜ)},
   ((ZhJ m hm D hD.1).induce ({u,v}:Set (Fin m))ᶜ).Walk x y ->
   (u.val<x.val.val∧x.val.val<v.val) ->
   (u.val<y.val.val∧y.val.val<v.val):=by
  intro x y walk
  induction walk with
  | nil=>exact id
  | @cons a b c hab _ ih=>
   intro ha
   apply ih
   have hdP:(ZhJ m hm D hD.1).Adj a.val b.val:=hab
   have hgu:b.val≠u∧b.val≠v:=by have:=b.property; simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at this; exact this
   have hi9:b.val.val≠u.val∧b.val.val≠v.val:= ⟨fun h=>hgu.1 (Fin.ext h),fun h=>hgu.2 (Fin.ext h)⟩
   rcases hdP with (hcf | hcf) | hd | hd
   ·
    by_cases ha1 : a.val.val + 1 < m
    · rw [Nat.mod_eq_of_lt ha1] at hcf; omega
    ·
     have : a.val.val + 1 = m := by omega
     rw [this,Nat.mod_self] at hcf; omega
   ·
    by_cases hb1 : b.val.val + 1 < m
    · rw [Nat.mod_eq_of_lt hb1] at hcf; omega
    ·
     have : b.val.val + 1 = m := by omega
     rw [this,Nat.mod_self] at hcf; omega
   · have hnc := hD.2 (u, v) huv (a.val, b.val) hd; dsimp [ZiK] at hnc; have hcy:=(hD.1 (a.val,b.val) hd).1; dsimp at hcy; omega
   · have hnc := hD.2 (u, v) huv (b.val, a.val) hd; dsimp [ZiK] at hnc; have hcy:=(hD.1 (b.val,a.val) hd).1; dsimp at hcy; omega
 have hjR:=him p (by dsimp [w1]; omega)
 dsimp at hjR
 omega
open Classical in
lemma Zaa (m : ℕ) (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2) (A:Finset (Fin m)):
  (ZiD m hm D hD A).degree (Zjk m)=A.card:=by
 rw [SimpleGraph.degree]
 refine Finset.card_bij (fun (u:Fin (m+1)) (hu:u∈(ZiD m hm D hD A).neighborFinset (Zjk m))=>
  (⟨u.val,by
   rw [SimpleGraph.mem_neighborFinset] at hu
   by_contra h
   simp [ZiD,Zjk,h] at hu⟩:Fin m)) ?_ ?_ ?_
 ·
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  have haA:u.val< m:=by by_contra h; simp [ZiD,Zjk,h] at hu
  simpa [ZiD,Zjk,haA] using hu
 · intro u1 _ u2 _ ho; exact Fin.ext (by simpa using congrArg Fin.val ho)
 ·
  intro i hi
  refine ⟨⟨i.val,by omega⟩,?_,Fin.ext rfl⟩
  rw [SimpleGraph.mem_neighborFinset]
  simpa [ZiD,Zjk,i.isLt] using hi
lemma ZeD {m : ℕ} (hm : 3 <= m) {a b : Fin m} (h : ZiG m a b) :
  b=⟨(a.val+1)%m,Nat.mod_lt _ (by omega)⟩∨
  b=⟨(a.val+m - 1)%m,Nat.mod_lt _ (by omega)⟩:=by
 rcases h with h | h
 · left; exact Fin.ext h.symm
 ·
  right; apply Fin.ext; dsimp
  by_cases hb:b.val+1< m
  ·
   rw [Nat.mod_eq_of_lt hb] at h
   rw [<- h, show b.val + 1 + m - 1 = b.val + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt b.isLt]
  ·
   have hb1 : b.val + 1 = m := by omega
   rw [hb1,Nat.mod_self] at h
   rw [<- h,show 0+m - 1=m - 1 by omega,Nat.mod_eq_of_lt (by omega)]
   omega
lemma Zai {m : ℕ} {i j : Fin m} (h : ZiU m i j) :
  ¬ ZiG m i j:=by
 have h1:=h.1
 rintro (hc | hc)
 ·
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi] at hc; omega
  ·
   have : i.val + 1 = m := by omega
   rw [this,Nat.mod_self] at hc; omega
 ·
  by_cases hj : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hj] at hc; omega
  ·
   have : j.val + 1 = m := by omega
   rw [this,Nat.mod_self] at hc
   exact h.2 ⟨hc.symm,this⟩
lemma Zbh {m : ℕ} (hm : 3 <= m) (ψ₁ ψ₂ : Fin m ≃ Fin m)
  (h1:∀ i j,ZiG m i j↔ZiG m (ψ₁ i) (ψ₁ j))
  (h2:∀ i j,ZiG m i j↔ZiG m (ψ₂ i) (ψ₂ j))
  (h0:ψ₁ ⟨0,by omega⟩=ψ₂ ⟨0,by omega⟩)
  (hh5:ψ₁ ⟨1,by omega⟩=ψ₂ ⟨1,by omega⟩):
  ψ₁=ψ₂:=by
 ext ⟨k,hk⟩
 induction k using Nat.strongRecOn with
 | ind k ih=>
  rcases k with _ | _ | k
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val hh5
  ·
   have hk1 : k + 1 < m := by omega
   have hF:k< m:=by omega
   have hfX:ψ₁ ⟨k+1,hk1⟩=ψ₂ ⟨k+1,hk1⟩:=Fin.ext (ih (k+1) (by omega) hk1)
   have hfs:ψ₁ ⟨k,hF⟩=ψ₂ ⟨k,hF⟩:=Fin.ext (ih k (by omega) hF)
   have hhQ:ZiG m ⟨k+1,hk1⟩ ⟨k,hF⟩:=by right; simp [Nat.mod_eq_of_lt hk1]
   have hfw:ZiG m ⟨k+1,hk1⟩ ⟨k+2,hk⟩:=by left; simp [Nat.mod_eq_of_lt hk]
   have hic:ZiG m (ψ₁ ⟨k+1,hk1⟩) (ψ₁ ⟨k,hF⟩):=(h1 _ _).mp hhQ
   have hib:ZiG m (ψ₁ ⟨k+1,hk1⟩) (ψ₁ ⟨k+2,hk⟩):=(h1 _ _).mp hfw
   have hia:ZiG m (ψ₁ ⟨k+1,hk1⟩) (ψ₂ ⟨k+2,hk⟩):=by rw [hfX]; exact (h2 _ _).mp hfw
   have hdc:ψ₁ ⟨k+2,hk⟩≠ψ₁ ⟨k,hF⟩:=fun h=>by
    have:=ψ₁.injective h; simp [Fin.ext_iff] at this
   have hda:ψ₂ ⟨k+2,hk⟩≠ψ₁ ⟨k,hF⟩:=fun h=>by
    rw [hfs] at h
    have:=ψ₂.injective h; simp [Fin.ext_iff] at this
   rcases ZeD hm hic with ha | ha <;>
    rcases ZeD hm hib with hb1 | hb1<;>
    rcases ZeD hm hia with hb2 | hb2
   · exact absurd (hb1.trans ha.symm) hdc
   · exact absurd (hb1.trans ha.symm) hdc
   · exact absurd (hb2.trans ha.symm) hda
   · exact congrArg Fin.val (hb1.trans hb2.symm)
   · exact congrArg Fin.val (hb1.trans hb2.symm)
   · exact absurd (hb2.trans ha.symm) hda
   · exact absurd (hb1.trans ha.symm) hdc
   · exact absurd (hb1.trans ha.symm) hdc
lemma Zao (m : ℕ) (hm : 3 <= m) :
  (Finset.univ.filter (fun p:Fin m×Fin m=>ZiG m p.1 p.2)).card<=2*m:=by
 set S1:Finset (Fin m×Fin m):= Finset.univ.image (fun a:Fin m=>(a,(⟨(a.val+1)%m,Nat.mod_lt _ (by omega)⟩:Fin m)))
 set S2:Finset (Fin m×Fin m):= Finset.univ.image (fun a:Fin m=>(a,(⟨(a.val+m - 1)%m,Nat.mod_lt _ (by omega)⟩:Fin m)))
 have hap:Finset.univ.filter (fun p:Fin m×Fin m=>ZiG m p.1 p.2)⊆S1 ∪ S2:=by
  intro ⟨a,b⟩ h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h
  rw [Finset.mem_union]
  rcases ZeD hm h with rfl | rfl
  · left; exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩
  · right; exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩
 calc
    (Finset.univ.filter (fun p : Fin m × Fin m => ZiG m p.1 p.2)).card
   <=(S1 ∪ S2).card:=Finset.card_le_card hap
  _<=S1.card+S2.card:=Finset.card_union_le S1 S2
  _<=(Finset.univ:Finset (Fin m)).card+(Finset.univ:Finset (Fin m)).card:= Nat.add_le_add Finset.card_image_le Finset.card_image_le
  _=2*m:=by simp; omega
open Classical in
lemma ZL {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  (φ:G ≃g H) {i j:V} (hay:(G.induce ({i,j}:Set V)ᶜ).Connected):
  (H.induce ({φ i,φ j}:Set W)ᶜ).Connected:=by
 have ha3:∀ a:V,a∉({i,j}:Set V) ->φ a∉({φ i,φ j}:Set W):=by
  intro a ha hm
  apply ha
  rcases hm with h | h
  · exact Or.inl (φ.injective h)
  · exact Or.inr (φ.injective h)
 have hb7:∀ u:W,u∉({φ i,φ j}:Set W) ->φ.symm u∉({i,j}:Set V):=by
  intro u hu hm
  apply hu
  rcases hm with h | h
  · left; have:=congrArg φ h; simpa using this
  · right; have:=congrArg φ h; simpa using this
 have hhd : ∀ {a b : ↥(({i, j} : Set V)ᶜ)},
   (G.induce ({i,j}:Set V)ᶜ).Walk a b ->
   (H.induce ({φ i, φ j} : Set W)ᶜ).Reachable
    ⟨φ a.val,ha3 a.val a.property⟩ ⟨φ b.val,ha3 b.val b.property⟩:=by
  intro a b w
  induction w with
  | nil=>exact SimpleGraph.Reachable.refl _
  | @cons p q r hpq _ ih=>
   have hav : (H.induce ({φ i, φ j} : Set W)ᶜ).Adj
     ⟨φ p.val,ha3 p.val p.property⟩ ⟨φ q.val,ha3 q.val q.property⟩:=
    φ.map_rel_iff.mpr hpq
   exact (SimpleGraph.Adj.reachable hav).trans ih
 rw [SimpleGraph.connected_iff]
 refine ⟨?_,?_⟩
 ·
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨w⟩:=hay.preconnected ⟨φ.symm u,hb7 u hu⟩ ⟨φ.symm v,hb7 v hv⟩
  have hr:=hhd w
  have hcM : (⟨φ (φ.symm u), ha3 (φ.symm u) (hb7 u hu)⟩ :
    ↥(({φ i,φ j}:Set W)ᶜ))=⟨u,hu⟩:=Subtype.ext (φ.apply_symm_apply u)
  have hbL : (⟨φ (φ.symm v), ha3 (φ.symm v) (hb7 v hv)⟩ :
    ↥(({φ i,φ j}:Set W)ᶜ))=⟨v,hv⟩:=Subtype.ext (φ.apply_symm_apply v)
  rw [hcM,hbL] at hr
  exact hr
 · obtain ⟨⟨a, ha⟩⟩ := hay.nonempty; exact ⟨⟨φ a,ha3 a ha⟩⟩
open Classical in
def Zgk (k:ℕ) (D:Finset (Fin k×Fin k)) (dropped:Finset (Fin k)):Prop:=
 Zfq k D∧
 (∀ u∈dropped,∀ v∈dropped,¬ ZiG k u v)∧
 (∀ v∈dropped,∃ w:Fin k,(v,w)∈D∨(w,v)∈D)
lemma Zg {k : ℕ} (hk : 5 <= k)
  (D:Finset (Fin k×Fin k)) (dropped:Finset (Fin k))
  (h:Zgk k D dropped):
  ThreeConnected (ZiD k (by omega) D h.1.1 (Finset.univ \ dropped)):=by
 have hk3:3<=k:=by omega
 set A:Finset (Fin k):=Finset.univ \ dropped
 set G:=ZiD k hk3 D h.1.1 A
 refine ⟨by omega,fun S hS=> ?_⟩
 have hH:Nonempty ↥((S:Set (Fin (k+1)))ᶜ):=by
  have hY:S.card<Fintype.card (Fin (k+1)):=by simp; omega
  obtain ⟨x,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card hY
  exact ⟨⟨x,hx.2⟩⟩
 rw [SimpleGraph.connected_iff]
 refine ⟨?_,hH⟩
 by_cases hbo:Zjk k∈S
 ·
  let S0:Finset (Fin k):=Finset.univ.filter fun u=>(⟨u.val,by omega⟩:Fin (k+1))∈S
  have hdk:S0.card<=1:=by
   have hfU:S0.map Fin.castSuccEmb⊆S.erase (Zjk k):=by
    intro x hx
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, S0, Finset.mem_filter,
     Finset.mem_univ,true_and] at hx
    rcases hx with ⟨u,hu,rfl⟩
    rw [Finset.mem_erase]
    exact ⟨fun ho=>by have:=congrArg Fin.val ho; simp [Zjk] at this; omega,hu⟩
   have hc1:S0.card<=(S.erase (Zjk k)).card:=by simpa [Finset.card_map] using Finset.card_le_card hfU
   have hc2:(S.erase (Zjk k)).card=S.card - 1:=Finset.card_erase_of_mem hbo
   omega
  have hem:=Zv hk3 D h.1.1 S0 hdk
  intro ⟨u,hu⟩ ⟨v,hv⟩
  have haA:u.val<k:=by
   by_contra hge
   have:u=Zjk k:=Fin.ext (by have:=u.isLt; simp [Zjk]; omega)
   exact hu (this ▸ hbo)
  have hdm:v.val<k:=by
   by_contra hge
   have:v=Zjk k:=Fin.ext (by have:=v.isLt; simp [Zjk]; omega)
   exact hv (this ▸ hbo)
  have hu0:(⟨u.val,haA⟩:Fin k)∉S0:=by simp [S0]; exact hu
  have hP:(⟨v.val,hdm⟩:Fin k)∉S0:=by simp [S0]; exact hv
  obtain ⟨w⟩:=hem ⟨⟨u.val,haA⟩,hu0⟩ ⟨⟨v.val,hdm⟩,hP⟩
  let f : (ZhJ k hk3 D h.1.1).induce (S0 : Set (Fin k))ᶜ →g
    G.induce (S:Set (Fin (k+1)))ᶜ:=
   {
    toFun := fun x => ⟨x.1.castSucc, fun hx => x.2 (Finset.mem_coe.mpr (by simp [S0]; exact hx))⟩
    map_rel':=by
     intro x y hxy
     show G.Adj x.1.castSucc y.1.castSucc
     simp only [G,ZiD,Fin.val_castSucc,x.1.isLt,y.1.isLt,dite_true]
     exact hxy}
  exact ⟨(w.map f).copy (Subtype.ext (Fin.ext rfl)) (Subtype.ext (Fin.ext rfl))⟩
 ·
  have haY : ∀ (u : Fin (k + 1)) (hu : u ∉ S),
    (G.induce (S:Set (Fin (k+1)))ᶜ).Reachable ⟨u,hu⟩ ⟨Zjk k,hbo⟩:=by
   intro u hu
   by_cases haA:u.val<k
   ·
    let x : Fin k := ⟨u.val, haA⟩
    have hgi:x.castSucc=u:=Fin.ext rfl
    have hb0 : ∀ (y : Fin k) (hy : y.castSucc ∉ S), y ∈ A ->
      (G.induce (S:Set (Fin (k+1)))ᶜ).Reachable ⟨y.castSucc,hy⟩ ⟨Zjk k,hbo⟩:=by
     intro y hy hyA
     refine SimpleGraph.Adj.reachable ?_
     show G.Adj y.castSucc (Zjk k)
     simp only [G,ZiD,Fin.val_castSucc,y.isLt,Zjk,lt_irrefl,dite_true,dite_false]
     exact hyA
    by_cases hxA:x∈A
    ·
     have h1 := hb0 x (by rwa [hgi]) hxA
     simpa [hgi] using h1
    ·
     have hdH:x∈dropped:=by simp only [A,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] at hxA; exact hxA
     let xp:Fin k:=⟨(x.val+k - 1)%k,Nat.mod_lt _ (by omega)⟩
     let xn:Fin k:=⟨(x.val+1)%k,Nat.mod_lt _ (by omega)⟩
     have hdF:ZiG k x xp:= Or.inr (by
      have:=x.isLt
      show ((x.val+k - 1)%k+1)%k=x.val
      rw [Nat.mod_add_mod, show x.val + k - 1 + 1 = x.val + k by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt this])
     have hdG:ZiG k x xn:= Or.inl rfl
     have hif:xp∈A:=by simp only [A,Finset.mem_sdiff,Finset.mem_univ,true_and]; intro hag; exact h.2.1 x hdH xp hag hdF
     have hig:xn∈A:=by simp only [A,Finset.mem_sdiff,Finset.mem_univ,true_and]; intro hag; exact h.2.1 x hdH xn hag hdG
     have hfd:xp≠xn:=by
      intro ho
      have hai:=congrArg Fin.val ho
      dsimp [xp,xn] at hai
      have hdZ:=x.isLt
      by_cases h0:x.val=0
      ·
       rw [h0] at hai; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k),
        Nat.mod_eq_of_lt (by omega:1<k)] at hai; omega
      ·
       by_cases h1 : x.val + 1 < k
       ·
        rw [show x.val + k - 1 = (x.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega:x.val - 1<k),
          Nat.mod_eq_of_lt h1] at hai; omega
       ·
        have hxe : x.val = k - 1 := by omega
        rw [hxe, show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega:k - 2<k),
          show k - 1+1=k by omega,Nat.mod_self] at hai; omega
     by_cases hfI:xp.castSucc∉S
     ·
      have haa:(G.induce (S:Set (Fin (k+1)))ᶜ).Adj ⟨u,hu⟩ ⟨xp.castSucc,hfI⟩:=by
       show G.Adj u xp.castSucc
       simp only [G,ZiD,haA,Fin.val_castSucc,xp.isLt,dite_true]
       exact Or.inl hdF
      exact haa.reachable.trans (hb0 xp hfI hif)
     ·
      by_cases hfJ : xn.castSucc ∉ S
      ·
       have haa:(G.induce (S:Set (Fin (k+1)))ᶜ).Adj ⟨u,hu⟩ ⟨xn.castSucc,hfJ⟩:=by
        show G.Adj u xn.castSucc
        simp only [G,ZiD,haA,Fin.val_castSucc,xn.isLt,dite_true]
        exact Or.inl hdG
       exact haa.reachable.trans (hb0 xn hfJ hig)
      ·
       push Not at hfI hfJ
       have hdQ:S={xp.castSucc,xn.castSucc}:=by
        have hap:{xp.castSucc,xn.castSucc}⊆S:=by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl | rfl<;>assumption
        have hkU:({xp.castSucc,xn.castSucc}:Finset (Fin (k+1))).card=2:= Finset.card_pair (fun ho=>hfd (Fin.castSucc_injective _ ho))
        exact (Finset.eq_of_subset_of_card_le hap (by omega)).symm
       obtain ⟨w,hwD⟩:=h.2.2 x hdH
       have hew:(ZhJ k hk3 D h.1.1).Adj x w:=by
        rcases hwD with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
       have hcQ:¬ ZiG k x w:=by
        rcases hwD with h1 | h1
        · exact Zai (h.1.1 _ h1)
        · intro hc; exact Zai (h.1.1 _ h1) (Zfc hc)
       have hb3:w.castSucc∉S:=by
        rw [hdQ]; simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨fun ho => hcQ ((Fin.castSucc_injective _ ho) ▸ hdF),
            fun ho=>hcQ ((Fin.castSucc_injective _ ho) ▸ hdG)⟩
       have hdM:(G.induce (S:Set (Fin (k+1)))ᶜ).Adj ⟨u,hu⟩ ⟨w.castSucc,hb3⟩:=by
        show G.Adj u w.castSucc
        simp only [G,ZiD,haA,Fin.val_castSucc,w.isLt,dite_true]
        exact hew
       by_cases hwA:w∈A
       · exact hdM.reachable.trans (hb0 w hb3 hwA)
       ·
        have heA:w∈dropped:=by simp only [A,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] at hwA; exact hwA
        let wp:Fin k:=⟨(w.val+k - 1)%k,Nat.mod_lt _ (by omega)⟩
        let wn:Fin k:=⟨(w.val+1)%k,Nat.mod_lt _ (by omega)⟩
        have hey:ZiG k w wp:= Or.inr (by
         have:=w.isLt
         show ((w.val+k - 1)%k+1)%k=w.val
         rw [Nat.mod_add_mod, show w.val + k - 1 + 1 = w.val + k by omega,
           Nat.add_mod_right,Nat.mod_eq_of_lt this])
        have hez:ZiG k w wn:= Or.inl rfl
        have hii:wp∈A:=by simp only [A,Finset.mem_sdiff,Finset.mem_univ,true_and]; intro hag; exact h.2.1 w heA wp hag hey
        have hik:wn∈A:=by simp only [A,Finset.mem_sdiff,Finset.mem_univ,true_and]; intro hag; exact h.2.1 w heA wn hag hez
        by_cases hdI:wp.castSucc∉S
        ·
         have hdp:(G.induce (S:Set (Fin (k+1)))ᶜ).Adj ⟨w.castSucc,hb3⟩ ⟨wp.castSucc,hdI⟩:=by
          show G.Adj w.castSucc wp.castSucc
          simp only [G,ZiD,Fin.val_castSucc,w.isLt,wp.isLt,dite_true]
          exact Or.inl hey
         exact hdM.reachable.trans (hdp.reachable.trans (hb0 wp hdI hii))
        ·
         by_cases hdJ : wn.castSucc ∉ S
         ·
          have hdp:(G.induce (S:Set (Fin (k+1)))ᶜ).Adj ⟨w.castSucc,hb3⟩ ⟨wn.castSucc,hdJ⟩:=by
           show G.Adj w.castSucc wn.castSucc
           simp only [G,ZiD,Fin.val_castSucc,w.isLt,wn.isLt,dite_true]
           exact Or.inl hez
          exact hdM.reachable.trans (hdp.reachable.trans (hb0 wn hdJ hik))
         ·
          exfalso
          push Not at hdI hdJ
          rw [hdQ] at hdI hdJ
          simp only [Finset.mem_insert,Finset.mem_singleton,(Fin.castSucc_injective k).eq_iff] at hdI hdJ
          have hhw:w≠x:=(ZhJ k hk3 D h.1.1).ne_of_adj hew |>.symm
          have hdT:wp≠wn:=by
           intro ho
           have hai:=congrArg Fin.val ho; dsimp [wp,wn] at hai
           have hfK:=w.isLt
           by_cases h0:w.val=0
           ·
             rw [h0] at hai; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k),
              Nat.mod_eq_of_lt (by omega:1<k)] at hai; omega
           ·
             by_cases h1 : w.val + 1 < k
             ·
              rw [show w.val + k - 1 = (w.val - 1) + k by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega:w.val - 1<k),
               Nat.mod_eq_of_lt h1] at hai; omega
             ·
              have hwe : w.val = k - 1 := by omega
              rw [hwe, show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
               Nat.mod_eq_of_lt (by omega:k - 2<k),
               show k - 1+1=k by omega,Nat.mod_self] at hai; omega
          rcases hdI with h1 | h1<;>rcases hdJ with h2 | h2
          · exact hdT (h1.trans h2.symm)
          ·
           have hai:=congrArg Fin.val h1; dsimp [wp,xp] at hai
           have haa:((w.val+k - 1)%k+1)%k=((x.val+k - 1)%k+1)%k:=by rw [hai]
           have hfK:=w.isLt; have hdZ:=x.isLt
           rw [Nat.mod_add_mod, show w.val + k - 1 + 1 = w.val + k by omega,
              Nat.add_mod_right,Nat.mod_eq_of_lt hfK,
              Nat.mod_add_mod,show x.val+k - 1+1=x.val+k by omega,
              Nat.add_mod_right,Nat.mod_eq_of_lt hdZ] at haa
           exact hhw (Fin.ext haa)
          ·
           have hv1:=congrArg Fin.val h1; dsimp [wp,xn] at hv1
           have hv2:=congrArg Fin.val h2; dsimp [wn,xp] at hv2
           have hfK:=w.isLt; have hdZ:=x.isLt
           have hiy:(w.val+k - 1)%k=(x.val+1)%k:=hv1
           have hix:(w.val+1)%k=(x.val+k - 1)%k:=hv2
           have hhG:(w.val+k - 1+2)%k=(x.val+1+2)%k:=by rw [<- Nat.mod_add_mod,hiy,Nat.mod_add_mod]
           rw [show w.val+k - 1+2=(w.val+1)+k by omega,Nat.add_mod_right,hix] at hhG
           have hbU:(x.val+k - 1+1)%k=(x.val+1+2+1)%k:=by rw [<- Nat.mod_add_mod,hhG,Nat.mod_add_mod]
           rw [show x.val + k - 1 + 1 = x.val + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hdZ,
              show x.val+1+2+1=x.val+4 by omega] at hbU
           exact ZcA hdZ (by omega) (by omega) hbU.symm
          · exact hdT (h1.trans h2.symm)
   ·
    have ho : u = Zjk k := Fin.ext (by have := u.isLt; simp [Zjk]; omega)
    subst ho
    exact SimpleGraph.Reachable.refl _
  intro ⟨u,hu⟩ ⟨v,hv⟩
  exact (haY u hu).trans (haY v hv).symm
open Classical in
lemma ZQ {k : ℕ} (hk : 3 <= k)
  (D:Finset (Fin k×Fin k)) (hD:∀ e∈D,ZiU k e.1 e.2)
  (A:Finset (Fin k)):
  (ZiD k hk D hD A).edgeSet.ncard=k+D.card+A.card:=by
 let cycEdges:Finset (Sym2 (Fin (k+1))):= (Finset.univ:Finset (Fin k)).image fun i=> s(i.castSucc,(⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩:Fin k).castSucc)
 let chordEdges:Finset (Sym2 (Fin (k+1))):= D.image fun e=>s(e.1.castSucc,e.2.castSucc)
 let apexEdges:Finset (Sym2 (Fin (k+1))):= A.image fun i=>s(i.castSucc,Zjk k)
 have hha:(ZiD k hk D hD A).edgeSet=((cycEdges ∪ chordEdges ∪ apexEdges:Finset _):Set _):=by
  ext e
  induction e using Sym2.ind with
  | _ u v=>
   simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_union,
    cycEdges,chordEdges,apexEdges,Finset.mem_image,Finset.mem_univ,true_and,Sym2.eq_iff]
   by_cases hu:u.val<k<;>by_cases hv:v.val<k
   ·
    simp only [ZiD, ZhJ, hu, hv, dite_true]
    constructor
    ·
     rintro ((hc | hc) | hd | hd)
     · left; left; refine ⟨⟨u.val,hu⟩,Or.inl ⟨Fin.ext rfl,Fin.ext (by simpa using hc)⟩⟩
     · left; left; refine ⟨⟨v.val,hv⟩,Or.inr ⟨Fin.ext rfl,Fin.ext (by simpa using hc)⟩⟩
     · left; right; exact ⟨(⟨u.val,hu⟩,⟨v.val,hv⟩),hd,Or.inl ⟨Fin.ext rfl,Fin.ext rfl⟩⟩
     · left; right; exact ⟨(⟨v.val,hv⟩,⟨u.val,hu⟩),hd,Or.inr ⟨Fin.ext rfl,Fin.ext rfl⟩⟩
    ·
     rintro ((⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨i, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
     · left; left; have h1v:i.val=u.val:=congrArg Fin.val h1; have h2v:(i.val+1)%k=v.val:=congrArg Fin.val h2; rw [<- h1v]; exact h2v
     · left; right; have h1v:i.val=v.val:=congrArg Fin.val h1; have h2v:(i.val+1)%k=u.val:=congrArg Fin.val h2; rw [<- h1v]; exact h2v
     ·
      right; left
      have hU:e.1=⟨u.val,hu⟩:=Fin.ext (by simpa using congrArg Fin.val h1)
      have hZ:e.2=⟨v.val,hv⟩:=Fin.ext (by simpa using congrArg Fin.val h2)
      rw [<- hU,<- hZ]; exact he
     ·
      right; right
      have hU:e.1=⟨v.val,hv⟩:=Fin.ext (by simpa using congrArg Fin.val h1)
      have hZ:e.2=⟨u.val,hu⟩:=Fin.ext (by simpa using congrArg Fin.val h2)
      rw [<- hU,<- hZ]; exact he
     · have h2v:k=v.val:=congrArg Fin.val h2; omega
     · have h2v:k=u.val:=congrArg Fin.val h2; omega
   ·
    have hbL : v = Zjk k := Fin.ext (by have := v.isLt; simp [Zjk]; omega)
    subst hbL
    simp only [ZiD,hu,Zjk,lt_irrefl,dite_true,dite_false]
    constructor
    · intro hA; right; exact ⟨⟨u.val,hu⟩,hA,Or.inl ⟨Fin.ext rfl,trivial⟩⟩
    ·
     rintro ((⟨i, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨e, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩) | ⟨i, hi, ⟨h1, _⟩ | ⟨_, h2⟩⟩)
     · have h2v : (i.val + 1) % k = k := congrArg Fin.val h2; have:=Nat.mod_lt (i.val+1) (by omega:0<k); omega
     · have h1v:i.val=k:=congrArg Fin.val h1; have:=i.isLt; omega
     · have h2v:e.2.val=k:=congrArg Fin.val h2; have:=e.2.isLt; omega
     · have h1v:e.1.val=k:=congrArg Fin.val h1; have:=e.1.isLt; omega
     · have:i=⟨u.val,hu⟩:=Fin.ext (by simpa using congrArg Fin.val h1); rwa [<- this]
     · have h2v:k=u.val:=congrArg Fin.val h2; omega
   ·
    have hcM : u = Zjk k := Fin.ext (by have := u.isLt; simp [Zjk]; omega)
    subst hcM
    simp only [ZiD,hv,Zjk,lt_irrefl,dite_true,dite_false]
    constructor
    · intro hA; right; exact ⟨⟨v.val,hv⟩,hA,Or.inr ⟨Fin.ext rfl,trivial⟩⟩
    ·
     rintro ((⟨i, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨e, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩) | ⟨i, hi, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
     · have h1v:i.val=k:=congrArg Fin.val h1; have:=i.isLt; omega
     · have h2v : (i.val + 1) % k = k := congrArg Fin.val h2; have:=Nat.mod_lt (i.val+1) (by omega:0<k); omega
     · have h1v:e.1.val=k:=congrArg Fin.val h1; have:=e.1.isLt; omega
     · have h2v:e.2.val=k:=congrArg Fin.val h2; have:=e.2.isLt; omega
     · have h1v:i.val=k:=congrArg Fin.val h1; have:=i.isLt; omega
     · have:i=⟨v.val,hv⟩:=Fin.ext (by simpa using congrArg Fin.val h1); rwa [<- this]
   ·
    have hcM : u = Zjk k := Fin.ext (by have := u.isLt; simp [Zjk]; omega)
    have hbL:v=Zjk k:=Fin.ext (by have:=v.isLt; simp [Zjk]; omega)
    subst hcM; subst hbL
    simp only [ZiD,Zjk,lt_irrefl,dite_false,false_iff]
    rintro ((⟨i,⟨h1,_⟩ | ⟨_,h2⟩⟩ | ⟨e,_,⟨h1,_⟩ | ⟨_,h2⟩⟩) | ⟨i,_,⟨h1,_⟩ | ⟨h1,_⟩⟩)
    · have h1v:i.val=k:=congrArg Fin.val h1; have:=i.isLt; omega
    · have h2v : (i.val + 1) % k = k := congrArg Fin.val h2; have:=Nat.mod_lt (i.val+1) (by omega:0<k); omega
    · have h1v:e.1.val=k:=congrArg Fin.val h1; have:=e.1.isLt; omega
    · have h2v:e.2.val=k:=congrArg Fin.val h2; have:=e.2.isLt; omega
    · have h1v:i.val=k:=congrArg Fin.val h1; have:=i.isLt; omega
    · have h1v:i.val=k:=congrArg Fin.val h1; have:=i.isLt; omega
 have hft:cycEdges.card=k:=by
  have hdf:Function.Injective (fun i:Fin k=> s(i.castSucc,(⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩:Fin k).castSucc)):=by
   intro i j ho
   rw [Sym2.eq_iff] at ho
   rcases ho with ⟨h1,_⟩ | ⟨h1,h2⟩
   · exact Fin.castSucc_injective _ h1
   ·
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp at hv1 hv2
    have hee:=i.isLt
    have hed:(i.val+2)%k=i.val:=by
     have haa:((i.val+1)%k+1)%k=i.val:=by rw [hv2,<- hv1]
     rw [Nat.mod_add_mod,show i.val+1+1=i.val+2 by omega] at haa
     exact haa
    exact absurd hed (ZcA hee (by omega) (by omega))
  have hc:=Finset.card_image_of_injective (Finset.univ:Finset (Fin k)) hdf
  simpa [cycEdges] using hc
 have het:chordEdges.card=D.card:=by
  refine Finset.card_image_of_injOn ?_
  intro e1 he1 e2 he2 ho
  rw [Sym2.eq_iff] at ho
  rcases ho with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)
  · have hc1 := (hD e1 he1).1; have hc2 := (hD e2 he2).1; have hv1:=congrArg Fin.val h1; have hv2:=congrArg Fin.val h2; dsimp at hv1 hv2; omega
 have he6:apexEdges.card=A.card:=by
  refine Finset.card_image_of_injective _ ?_
  intro i j ho
  rw [Sym2.eq_iff] at ho
  rcases ho with ⟨h1,_⟩ | ⟨h1,_⟩
  · exact Fin.castSucc_injective _ h1
  · have:=congrArg Fin.val h1; simp [Zjk] at this; omega
 have hek:Disjoint cycEdges chordEdges:=by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [cycEdges,Finset.mem_image,Finset.mem_univ,true_and] at h1
  simp only [chordEdges,Finset.mem_image] at h2
  rcases h1 with ⟨i,rfl⟩
  rcases h2 with ⟨c,hcD,hce⟩
  rw [Sym2.eq_iff] at hce
  rcases hce with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·
   have hc1 := Fin.castSucc_injective _ h1
   have hc2:=Fin.castSucc_injective _ h2
   have hcf:ZiG k c.1 c.2:= Or.inl (by rw [hc1,hc2])
   exact Zai (hD c hcD) hcf
  ·
   have hc1 := Fin.castSucc_injective _ h1
   have hc2:=Fin.castSucc_injective _ h2
   have hcf:ZiG k c.1 c.2:= Or.inr (by rw [hc1,hc2])
   exact Zai (hD c hcD) hcf
 have hej:Disjoint (cycEdges ∪ chordEdges) apexEdges:=by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [apexEdges,Finset.mem_image] at h2
  rcases h2 with ⟨j,_,rfl⟩
  simp only [Finset.mem_union, cycEdges, chordEdges, Finset.mem_image, Finset.mem_univ,
   true_and,Sym2.eq_iff] at h1
  rcases h1 with ⟨i,⟨_,h2⟩ | ⟨h1,_⟩⟩ | ⟨c,_,⟨_,h2⟩ | ⟨h1,_⟩⟩
  · have := congrArg Fin.val h2; simp [Zjk] at this; have:=Nat.mod_lt (i.val+1) (by omega:0<k); omega
  · have:=congrArg Fin.val h1; simp [Zjk] at this; omega
  · have:=congrArg Fin.val h2; simp [Zjk] at this; omega
  · have:=congrArg Fin.val h1; simp [Zjk] at this; omega
 rw [hha, Set.ncard_coe_finset, Finset.card_union_of_disjoint hej,
   Finset.card_union_of_disjoint hek,hft,het,he6]
open Classical in
lemma ZK {n : ℕ} {G : SimpleGraph (Fin n)} (h : ThreeConnected G)
  (v:Fin n):3<=G.degree v:=by
 by_contra hY
 push Not at hY
 let S:=G.neighborFinset v
 have hhV:S.card<3:=hY
 have hay:=h.2 S hhV
 have hvS:v∉S:=fun hm=>G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hm)
 have hhn:∃ w:Fin n,w∉insert v S:=by
  have hc:(insert v S).card<Fintype.card (Fin n):=by rw [Finset.card_insert_of_notMem hvS,Fintype.card_fin]; have:=h.1; omega
  obtain ⟨w,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨w,hw.2⟩
 obtain ⟨w,hw⟩:=hhn
 have hwS:w∉S:=fun hm=>hw (Finset.mem_insert_of_mem hm)
 have hwv:w≠v:=fun ho=>hw (ho ▸ Finset.mem_insert_self v S)
 obtain ⟨p⟩:=hay ⟨v,hvS⟩ ⟨w,hwS⟩
 cases p with
 | nil=>exact hwv rfl
 | @cons _ u _ hav _=> exact u.2 (Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G v u.1).mpr hav))
open Classical in
lemma Zl {k : ℕ} (hk : 3 <= k)
  (X:Finset (Finset (Fin k×Fin k)×Finset (Fin k)))
  (hX:∀ p∈X,Zfq k p.1)
  (x:{p // p∈X}):
  (Finset.univ.filter fun y:{p // p∈X}=>
   ∃ φ : ZiD k hk x.1.1 (hX x.1 x.2).1 x.1.2 ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,
    φ (Zjk k)=Zjk k).card<=2*k:=by
 set S:=Finset.univ.filter fun y:{p // p∈X}=>
  ∃ φ : ZiD k hk x.1.1 (hX x.1 x.2).1 x.1.2 ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,
   φ (Zjk k)=Zjk k
 set T:=Finset.univ.filter (fun p:Fin k×Fin k=>ZiG k p.1 p.2)
 have hff : ∀ y ∈ S,
   ∃ ψ : Fin k ≃ Fin k,
    (∀ i j,ZiG k i j↔ZiG k (ψ i) (ψ j))∧
    (∀ i j, (ZhJ k hk x.1.1 (hX x.1 x.2).1).Adj i j ↔
       (ZhJ k hk y.1.1 (hX y.1 y.2).1).Adj (ψ i) (ψ j))∧
    (∀ i:Fin k,i∈x.1.2↔ψ i∈y.1.2):=by
  intro y hy
  obtain ⟨φ,hfW⟩:=(Finset.mem_filter.mp hy).2
  have hfq:φ.symm (Zjk k)=Zjk k:=by have:=congrArg φ.symm hfW; simpa using this.symm
  have hdv:∀ i:Fin k,(φ ⟨i.val,by omega⟩).val<k:=by
   intro i; have hY:=(φ ⟨i.val,by omega⟩).isLt
   by_contra hge
   have ho:φ ⟨i.val,by omega⟩=Zjk k:=Fin.ext (show (φ ⟨i.val,by omega⟩).val=k by omega)
   have:=congrArg Fin.val (φ.injective (ho.trans hfW.symm)); dsimp [Zjk] at this; omega
  have hgJ:∀ i:Fin k,(φ.symm ⟨i.val,by omega⟩).val<k:=by
   intro i; have hY:=(φ.symm ⟨i.val,by omega⟩).isLt
   by_contra hge
   have ho:φ.symm ⟨i.val,by omega⟩=Zjk k:=Fin.ext (show (φ.symm ⟨i.val,by omega⟩).val=k by omega)
   have:=congrArg Fin.val (φ.symm.injective (ho.trans hfq.symm)); dsimp [Zjk] at this; omega
  let ψ:Fin k ≃ Fin k:=
   {
    toFun := fun i => ⟨(φ ⟨i.val, by omega⟩).val, hdv i⟩
    invFun:=fun i=>⟨(φ.symm ⟨i.val,by omega⟩).val,hgJ i⟩
    left_inv:=fun i=>by apply Fin.ext; dsimp; rw [φ.symm_apply_apply]
    right_inv:=fun i=>by apply Fin.ext; dsimp; rw [φ.apply_symm_apply]}
  have hav : ∀ i j : Fin k,
    (ZhJ k hk x.1.1 (hX x.1 x.2).1).Adj i j↔
    (ZhJ k hk y.1.1 (hX y.1 y.2).1).Adj (ψ i) (ψ j):=by
   intro i j
   have h:=φ.map_rel_iff (a:=(⟨i.val,by omega⟩:Fin (k+1))) (b:=(⟨j.val,by omega⟩:Fin (k+1)))
   have h1 : (ZiD k hk x.1.1 (hX x.1 x.2).1 x.1.2).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
     (ZhJ k hk x.1.1 (hX x.1 x.2).1).Adj i j:=by simp [ZiD,i.isLt,j.isLt]
   have h2 : (ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2).Adj (φ ⟨i.val, by omega⟩) (φ ⟨j.val, by omega⟩) ↔
     (ZhJ k hk y.1.1 (hX y.1 y.2).1).Adj (ψ i) (ψ j):=by
    show (if hu:(φ ⟨i.val,by omega⟩).val<k then
     if hv:(φ ⟨j.val,by omega⟩).val<k then (ZhJ k hk y.1.1 (hX y.1 y.2).1).Adj ⟨_,hu⟩ ⟨_,hv⟩
     else _ else _)↔_
    rw [dif_pos (hdv i),dif_pos (hdv j)]; rfl
   exact h1.symm.trans (h.symm.trans h2)
  have hA:∀ i:Fin k,i∈x.1.2↔ψ i∈y.1.2:=by
   intro i
   have h:=φ.map_rel_iff (a:=(⟨i.val,by omega⟩:Fin (k+1))) (b:=Zjk k)
   rw [hfW] at h
   have h1:(ZiD k hk x.1.1 (hX x.1 x.2).1 x.1.2).Adj ⟨i.val,by omega⟩ (Zjk k)↔i∈x.1.2:=by simp [ZiD,i.isLt,Zjk]
   have h2:(ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2).Adj (φ ⟨i.val,by omega⟩) (Zjk k)↔ψ i∈y.1.2:=by
    show (if hu:(φ ⟨i.val,by omega⟩).val<k then
     if hv:(Zjk k).val<k then _ else ⟨_,hu⟩∈y.1.2 else _)↔_
    rw [dif_pos (hdv i),dif_neg (by simp [Zjk])]; rfl
   exact h1.symm.trans (h.symm.trans h2)
  let ψiso:ZhJ k hk x.1.1 (hX x.1 x.2).1 ≃g ZhJ k hk y.1.1 (hX y.1 y.2).1:= {toEquiv:=ψ,map_rel_iff':=fun {i j}=>(hav i j).symm}
  have hf0:∀ i j,ZiG k i j ->ZiG k (ψ i) (ψ j):=by
   intro i j hdj
   rcases (hav i j).mp (Or.inl hdj) with hc | hd | hd
   · exact hc
   ·
    exact False.elim (Zn hk y.1.1 (hX y.1 y.2) hd
     (ZL ψiso (Zi hk x.1.1 (hX x.1 x.2).1 hdj)))
   · have hay := ZL ψiso (Zi hk x.1.1 (hX x.1 x.2).1 hdj); rw [Set.pair_comm] at hay; exact False.elim (Zn hk y.1.1 (hX y.1 y.2) hd hay)
  have hf3:∀ i j,ZiG k (ψ i) (ψ j) ->ZiG k i j:=by
   intro i j hdj
   rcases (hav i j).mpr (Or.inl hdj) with hc | hd | hd
   · exact hc
   ·
    have hay := ZL ψiso.symm (Zi hk y.1.1 (hX y.1 y.2).1 hdj)
    rw [show ψiso.symm (ψ i) = i from ψ.symm_apply_apply i,
      show ψiso.symm (ψ j)=j from ψ.symm_apply_apply j] at hay
    exact False.elim (Zn hk x.1.1 (hX x.1 x.2) hd hay)
   ·
    have hay := ZL ψiso.symm (Zi hk y.1.1 (hX y.1 y.2).1 hdj)
    rw [show ψiso.symm (ψ i) = i from ψ.symm_apply_apply i,
      show ψiso.symm (ψ j)=j from ψ.symm_apply_apply j,Set.pair_comm] at hay
    exact False.elim (Zn hk x.1.1 (hX x.1 x.2) hd hay)
  exact ⟨ψ,fun i j=>⟨hf0 i j,hf3 i j⟩,hav,hA⟩
 choose ψ hdY hdl hg1 using hff
 have hiB:S.card<=T.card:=by
  refine Finset.card_le_card_of_injOn
   (fun y=>if hy:y∈S then (ψ y hy ⟨0,by omega⟩,ψ y hy ⟨1,by omega⟩) else (⟨0,by omega⟩,⟨0,by omega⟩))
   ?_ ?_
  · intro y hy; have hy':y∈S:=hy; dsimp only; rw [dif_pos hy']; simp only [T,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]; exact (hdY y hy' ⟨0,by omega⟩ ⟨1,by omega⟩).mp (Or.inl (by simp [Nat.mod_eq_of_lt (by omega:1<k)]))
  ·
   intro y1 hy1 y2 hy2 ho
   have hbu:y1∈S:=hy1
   have hbt:y2∈S:=hy2
   dsimp only at ho; rw [dif_pos hbu,dif_pos hbt,Prod.mk.injEq] at ho
   have hfH:ψ y1 hbu=ψ y2 hbt:= Zbh hk (ψ y1 hbu) (ψ y2 hbt) (hdY y1 hbu) (hdY y2 hbt) ho.1 ho.2
   apply Subtype.ext; apply Prod.ext
   ·
    ext ⟨a, b⟩; constructor
    ·
     intro hab
     have hch:ZiU k a b:=(hX y1.1 y1.2).1 (a,b) hab
     have hdy:(ZhJ k hk x.1.1 (hX x.1 x.2).1).Adj ((ψ y1 hbu).symm a) ((ψ y1 hbu).symm b):=by rw [hdl y1 hbu,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact Or.inr (Or.inl hab)
     have hiL:(ZhJ k hk y2.1.1 (hX y2.1 y2.2).1).Adj a b:=by rw [hfH] at hdy; simpa using (hdl y2 hbt ((ψ y2 hbt).symm a) ((ψ y2 hbt).symm b)).mp hdy
     rcases hiL with hc | hd | hd
     · exact absurd hc (Zai hch)
     · exact hd
     · have hcy:=((hX y2.1 y2.2).1 (b,a) hd).1; dsimp [ZiU] at hch hcy; omega
    ·
     intro hab
     have hch:ZiU k a b:=(hX y2.1 y2.2).1 (a,b) hab
     have hdy:(ZhJ k hk x.1.1 (hX x.1 x.2).1).Adj ((ψ y2 hbt).symm a) ((ψ y2 hbt).symm b):=by rw [hdl y2 hbt,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact Or.inr (Or.inl hab)
     have hiM:(ZhJ k hk y1.1.1 (hX y1.1 y1.2).1).Adj a b:=by rw [<- hfH] at hdy; simpa using (hdl y1 hbu ((ψ y1 hbu).symm a) ((ψ y1 hbu).symm b)).mp hdy
     rcases hiM with hc | hd | hd
     · exact absurd hc (Zai hch)
     · exact hd
     · have hhM:=((hX y1.1 y1.2).1 (b,a) hd).1; dsimp [ZiU] at hch hhM; omega
   · ext i; have h1:=hg1 y1 hbu ((ψ y1 hbu).symm i); have h2:=hg1 y2 hbt ((ψ y2 hbt).symm i); rw [Equiv.apply_symm_apply] at h1 h2; rw [<- h1,<- h2,hfH]
 exact le_trans hiB (Zao k hk)
open Classical in
lemma Zo {k e r dmin : ℕ} (hk : 3 <= k)
  (X:Finset (Finset (Fin k×Fin k)×Finset (Fin k)))
  (hX:∀ p∈X,Zfq k p.1)
  (h3c:∀ p (hp:p∈X),ThreeConnected (ZiD k hk p.1 (hX p hp).1 p.2))
  (hcO:∀ p (hp:p∈X),(ZiD k hk p.1 (hX p hp).1 p.2).edgeSet.ncard=e)
  (hdX:∀ p∈X,dmin<=p.2.card)
  (haX:3<dmin)
  (hr:2*e - 3*(k+1)<(r+1)*(dmin - 3))
  (x:{p // p∈X}):
  (Finset.univ.filter fun y:{p // p∈X}=>
   Nonempty (ZiD k hk x.1.1 (hX x.1 x.2).1 x.1.2 ≃g
         ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2)).card<=2*r*k:=by
 let Gx:=ZiD k hk x.1.1 (hX x.1 x.2).1 x.1.2
 let H:Finset (Fin (k+1)):=Finset.univ.filter fun u=>dmin<=Gx.degree u
 have hiS:H.card<=r:=by
  have hfN:∑ u:Fin (k+1),Gx.degree u=2*e:=by
   have h1:=Gx.sum_degrees_eq_twice_card_edges
   have h2:Gx.edgeFinset.card=e:=by rw [<- Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]; exact hcO x.1 x.2
   omega
  have hiz:∀ u:Fin (k+1),3<=Gx.degree u:=ZK (h3c x.1 x.2)
  have hcY:∑ u:Fin (k+1),(Gx.degree u - 3)=2*e - 3*(k+1):=by
   have h1:∑ u:Fin (k+1),(Gx.degree u - 3+3)=∑ u:Fin (k+1),Gx.degree u:= Finset.sum_congr rfl fun u _=>Nat.sub_add_cancel (hiz u)
   rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul,mul_comm,hfN] at h1
   omega
  have hlb:H.card*(dmin - 3)<=2*e - 3*(k+1):=by
   rw [<- hcY]
   calc
       H.card * (dmin - 3) = ∑ _u ∈ H, (dmin - 3) := by rw [Finset.sum_const, smul_eq_mul]
     _<=∑ u∈H,(Gx.degree u - 3):=Finset.sum_le_sum fun u hu=>by
        have:=(Finset.mem_filter.mp hu).2; omega
     _<=∑ u:Fin (k+1),(Gx.degree u - 3):= Finset.sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
  by_contra hgt
  have hge:r+1<=H.card:=by omega
  have:=Nat.mul_le_mul_right (dmin - 3) hge
  omega
 set S:=Finset.univ.filter fun y:{p // p∈X}=> Nonempty (Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2)
 have hgR : ∀ y : {p // p ∈ X}, y ∈ S ->
   ∃ u∈H,∃ φ:Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,φ u=Zjk k:=by
  intro y hy
  obtain ⟨φ⟩:=(Finset.mem_filter.mp hy).2
  refine ⟨φ.symm (Zjk k),?_,φ,φ.apply_symm_apply _⟩
  simp only [H,Finset.mem_filter,Finset.mem_univ,true_and]
  have he3 : Gx.degree (φ.symm (Zjk k)) =
     (ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2).degree (Zjk k):=by
   have:=φ.degree_eq (φ.symm (Zjk k))
   rw [φ.apply_symm_apply] at this; exact this.symm
  rw [he3,Zaa]
  exact hdX y.1 y.2
 have hd3:S⊆H.biUnion fun u=> Finset.univ.filter fun y:{p // p∈X}=> ∃ φ:Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,φ u=Zjk k:=by intro y hy; obtain ⟨u,hu,φ,hφ⟩:=hgR y hy; exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,φ,hφ⟩⟩
 have hgT : ∀ u ∈ H,
   (Finset.univ.filter fun y:{p // p∈X}=> ∃ φ:Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,φ u=Zjk k).card<=2*k:=by
  intro u _
  set B:=Finset.univ.filter fun y:{p // p∈X}=> ∃ φ:Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,φ u=Zjk k
  by_cases hH:B.Nonempty
  ·
   obtain ⟨y0, hy0⟩ := hH
   obtain ⟨φ0,hφ0⟩:=(Finset.mem_filter.mp hy0).2
   have hhY:B⊆Finset.univ.filter fun y:{p // p∈X}=>
      ∃ ψ : ZiD k hk y0.1.1 (hX y0.1 y0.2).1 y0.1.2 ≃g
         ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,
        ψ (Zjk k)=Zjk k:=by
     intro y hy
     obtain ⟨φ,hφ⟩:=(Finset.mem_filter.mp hy).2
     refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,φ0.symm.trans φ,?_⟩
     change φ (φ0.symm (Zjk k))=Zjk k
     conv_lhs=>rw [<- hφ0]
     rw [φ0.symm_apply_apply,hφ]
   exact le_trans (Finset.card_le_card hhY) (Zl hk X hX y0)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH, Finset.card_empty]; exact Nat.zero_le _
 calc
    S.card<=(H.biUnion fun u=>Finset.univ.filter fun y:{p // p∈X}=> ∃ φ:Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,φ u=Zjk k).card:= Finset.card_le_card hd3
  _<=∑ u∈H,(Finset.univ.filter fun y:{p // p∈X}=> ∃ φ:Gx ≃g ZiD k hk y.1.1 (hX y.1 y.2).1 y.1.2,φ u=Zjk k).card:= Finset.card_biUnion_le
  _<=∑ _u∈H,(2*k):=Finset.sum_le_sum hgT
  _=H.card*(2*k):=by rw [Finset.sum_const,smul_eq_mul]
  _<=r*(2*k):=Nat.mul_le_mul_right (2*k) hiS
  _=2*r*k:=by ring
def Zir {β : Type*} {v : ℕ} {F : β -> SimpleGraph (Fin v)} : Setoid β where
 r b1 b2:=Nonempty (F b1 ≃g F b2)
 iseqv:=
  ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
   fun ⟨φ⟩=>⟨φ.symm⟩,
   fun ⟨φ⟩ ⟨ψ⟩=>⟨φ.trans ψ⟩⟩
open Classical in
lemma Za {α : Type} {β : Type*} [Fintype α] [Fintype β]
  {v:ℕ} {edgeTest:ℕ ->Prop} (F:β ->SimpleGraph (Fin v))
  (hdO:∀ b,HasPlaneDrawing (F b)) (h3c:∀ b,ThreeConnected (F b))
  (hcO:∀ b,edgeTest (F b).edgeSet.ncard)
  (K:ℕ) (hiR:0<K)
  (hK:∀ b,(Finset.univ.filter fun b'=>Nonempty (F b ≃g F b')).card<=K)
  (hbE:K*Fintype.card α<=Fintype.card β):
  HasGraphInjection α v edgeTest:=by
 have hgW : Fintype.card α <=
   Fintype.card (Quotient (Zir (v:=v) (F:=F))):=by
  let S:=Zir (v:=v) (F:=F)
  have hat : ∑ q : Quotient S,
    (Finset.univ.filter fun b:β=>Quotient.mk S b=q).card=Fintype.card β:=by
   rw [<- Finset.card_biUnion]
   · convert Finset.card_univ; ext b; simp only [Finset.mem_biUnion,Finset.mem_univ,Finset.mem_filter,true_and,iff_true]; exact ⟨Quotient.mk S b,rfl⟩
   · intro q1 _ q2 _ hH; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2; exact hH (h1.symm.trans h2)
  have hle:Fintype.card β<=K*Fintype.card (Quotient S):=by
   rw [<- hat]
   calc
      ∑ q : Quotient S, (Finset.univ.filter fun b : β => Quotient.mk S b = q).card
     <=∑ _q:Quotient S,K:=by
       refine Finset.sum_le_sum fun q _=> ?_
       induction q using Quotient.inductionOn with
       | h b=>
        have hap : (Finset.univ.filter fun b' : β => Quotient.mk S b' = Quotient.mk S b) =
          (Finset.univ.filter fun b':β=>Nonempty (F b ≃g F b')):=by
         ext b'
         simp only [Finset.mem_filter,Finset.mem_univ,true_and,Quotient.eq]
         exact ⟨fun ⟨φ⟩=>⟨φ.symm⟩,fun ⟨φ⟩=>⟨φ.symm⟩⟩
        rw [hap]; exact hK b
    _=Fintype.card (Quotient S)*K:=by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    _=K*Fintype.card (Quotient S):=Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left (le_trans hbE hle) hiR
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le hgW
 let rep:Quotient (Zir (v:=v) (F:=F)) ->β:=fun q=>Quotient.out q
 refine ⟨fun a=>F (rep (e a)),fun a=>⟨h3c _,hdO _,hcO _⟩,?_⟩
 intro a1 a2 ⟨φ⟩
 apply e.injective
 have hjz:(Zir (v:=v) (F:=F)).r (rep (e a1)) (rep (e a2)):=⟨φ⟩
 have hq : Quotient.mk (Zir (v := v) (F := F)) (rep (e a1)) =
   Quotient.mk (Zir (v:=v) (F:=F)) (rep (e a2)):=Quotient.sound hjz
 simpa [rep] using hq
lemma Zd {p:DyckWord} (h:0<p.semilength):p≠0:=by intro hp; subst hp; simp at h
lemma ZbM:returnCount 0=0:=by simp only [returnCount,Finset.card_eq_zero,Finset.filter_eq_empty_iff,Finset.mem_Icc]; intro i ⟨hi1,hef⟩; have h0:(0:DyckWord).toList=[]:=DyckWord.toList_eq_nil.mpr rfl; rw [h0] at hef; simp at hef; omega
lemma ZD {p:DyckWord} (hp:p≠0):1<=returnCount p:=by
 have hbe:1<=p.toList.length:=by
  have hH:p.toList≠[]:=DyckWord.toList_ne_nil.mpr hp
  cases h:p.toList with
  | nil=>exact absurd h hH
  | cons _ _=>simp
 have hag:p.toList.length∈(Finset.Icc 1 p.toList.length).filter (fun i=> (p.toList.take i).count DyckStep.U=(p.toList.take i).count DyckStep.D):=by rw [Finset.mem_filter,Finset.mem_Icc]; refine ⟨⟨hbe,le_rfl⟩,?_⟩; rw [List.take_length]; exact p.semilength_eq_count_D
 exact Finset.card_pos.mpr ⟨p.toList.length,hag⟩
lemma Zat (l : List DyckStep) :
  l.count DyckStep.U+l.count DyckStep.D=l.length:=by
 induction l with
 | nil=>simp
 | cons s l ih=>
  cases s with
  | U=>simp; omega
  | D=>simp; omega
lemma ZF (p:DyckWord):returnCount p<=p.semilength:=by
 have hap:((Finset.Icc 1 p.toList.length).filter fun i=>
   (p.toList.take i).count DyckStep.U=(p.toList.take i).count DyckStep.D)⊆
   (Finset.Icc 1 p.semilength).image (fun j=>2*j):=by
  intro i hi
  rw [Finset.mem_filter,Finset.mem_Icc] at hi
  rcases hi with ⟨⟨hi1,hef⟩,he5⟩
  have hfn:(p.toList.take i).length=i:=List.length_take_of_le hef
  have hjq:(p.toList.take i).count DyckStep.U+(p.toList.take i).count DyckStep.D=i:= (Zat (p.toList.take i)).trans hfn
  have hjp:2*(p.toList.take i).count DyckStep.U=i:=by omega
  have hlT:p.toList.length=2*p.semilength:=p.two_mul_semilength_eq_length.symm
  rw [Finset.mem_image]
  refine ⟨(p.toList.take i).count DyckStep.U,?_,hjp⟩
  rw [Finset.mem_Icc]; omega
 calc
    returnCount p<=((Finset.Icc 1 p.semilength).image (fun j=>2*j)).card:= Finset.card_le_card hap
  _<=(Finset.Icc 1 p.semilength).card:=Finset.card_image_le
  _=p.semilength:=by simp
lemma Zak (q r : DyckWord) :
  returnCount (q.nest+r)=1+returnCount r:=by
 unfold returnCount
 set L:=q.nest.toList.length with hfa
 have hiP:1<=L:=by
  have hH:=DyckWord.toList_ne_nil.mpr (DyckWord.nest_ne_zero (p:=q))
  cases h:q.nest.toList with
  | nil=>exact absurd h hH
  | cons _ _=>simp [hfa,h]
 have hbV:(q.nest+r).toList=q.nest.toList++r.toList:=rfl
 have hjE:(q.nest+r).toList.length=L+r.toList.length:=by rw [hbV,List.length_append,hfa]
 have hgI : ∀ i, 1 <= i -> i < L ->
   (q.nest.toList.take i).count DyckStep.D<(q.nest.toList.take i).count DyckStep.U:=by
  intro i hi1 hee
  have hH:q.nest≠0:=DyckWord.nest_ne_zero
  have hfr:q.nest.firstReturn=q.toList.length+1:=DyckWord.firstReturn_nest
  have hlV:L=q.toList.length+2:=by have h1:=q.nest.two_mul_semilength_eq_length; have h2:=q.two_mul_semilength_eq_length; simp only [DyckWord.semilength_nest] at h1; omega
  have hiD:i - 1<q.nest.firstReturn:=by omega
  have hY:=DyckWord.count_D_lt_count_U_of_lt_firstReturn hiD
  rwa [show i - 1+1=i by omega] at hY
 have hiN:((Finset.Icc 1 (q.nest+r).toList.length).filter fun i=>
   ((q.nest+r).toList.take i).count DyckStep.U=
   ((q.nest+r).toList.take i).count DyckStep.D)=
   insert L (((Finset.Icc 1 r.toList.length).filter fun j=> (r.toList.take j).count DyckStep.U=(r.toList.take j).count DyckStep.D).image (L+ ·)):=by
  ext i
  simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_image]
  constructor
  ·
   rintro ⟨⟨hi1, hef⟩, he5⟩
   rcases lt_trichotomy i L with hee | rfl | hgt
   · exfalso; rw [hbV,List.take_append_of_le_length (le_of_lt hee)] at he5; have:=hgI i hi1 hee; omega
   · left; rfl
   ·
    right
    refine ⟨i - L,⟨⟨by omega,by omega⟩,?_⟩,by omega⟩
    rw [hbV, List.take_append, show q.nest.toList.take i = q.nest.toList from
     List.take_of_length_le (le_of_lt hgt),List.count_append,List.count_append,<- hfa] at he5
    have hjA:q.nest.toList.count DyckStep.U=q.nest.toList.count DyckStep.D:= q.nest.semilength_eq_count_D
    omega
  ·
   rintro (rfl | ⟨j, ⟨⟨hj1, hl4⟩, he5⟩, rfl⟩)
   ·
    refine ⟨⟨hiP, by omega⟩, ?_⟩
    rw [hbV,List.take_append_of_le_length le_rfl,List.take_length]
    exact q.nest.semilength_eq_count_D
   ·
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hbV, List.take_append, show q.nest.toList.take (L + j) = q.nest.toList from
     List.take_of_length_le (by omega),show L+j - q.nest.toList.length=j by omega,
     List.count_append,List.count_append]
    have hjA:q.nest.toList.count DyckStep.U=q.nest.toList.count DyckStep.D:= q.nest.semilength_eq_count_D
    omega
 rw [hiN,Finset.card_insert_of_notMem,Finset.card_image_of_injective _ (fun _ _ h=>by omega)]
 · omega
 · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, not_exists, not_and]; intro j ⟨⟨hj1,_⟩,_⟩; omega
lemma Ze {p : DyckWord} (hp : p ≠ 0) :
  returnCount p=1+returnCount p.outsidePart:=by
 have h:=DyckWord.nest_insidePart_add_outsidePart hp
 conv_lhs=>rw [<- h]
 exact Zak p.insidePart p.outsidePart
def ZiW : ℕ -> ℕ -> ℕ
 | a,0=>catalan a
 | a,b+1=>∑ k∈Finset.range (a+1),catalan k*ZiW (a - k) b
lemma ZaU (b:ℕ):ZiW 0 b=1:=by
 induction b with
 | zero=>simp [ZiW]
 | succ b ih=>simp [ZiW,ih]
lemma Zbd (a:ℕ):ZiW (a+1) 0=ZiW a 1:=by simp only [ZiW,catalan_succ']; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>catalan i*catalan j)]
lemma ZaK (a b : ℕ) :
  ZiW (a+1) (b+1)=ZiW (a+1) b+ZiW a (b+2):=by
 simp only [ZiW]
 rw [Finset.sum_range_succ']
 simp only [catalan_zero,one_mul,Nat.sub_zero]
 rw [add_comm]
 congr 1
 have haa : ∀ k ∈ Finset.range (a + 1),
   catalan (k+1)*ZiW (a+1 - (k+1)) b=
   ∑ r∈Finset.range (k+1),catalan r*(catalan (k - r)*ZiW (a - k) b):=by
  intro k _
  rw [show a + 1 - (k + 1) = a - k by omega, catalan_succ',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>catalan i*catalan j),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _=>by ring
 rw [Finset.sum_congr rfl haa]
 trans ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (a - r + 1),
   catalan r*(catalan s*ZiW (a - r - s) b)
 ·
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _=>⟨x.2,x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_sigma,Finset.mem_range] at hx ⊢; omega
  ·
   intro x1 hx1 x2 hx2 ho
   simp only [Finset.mem_sigma,Finset.mem_range] at hx1 hx2
   have h1:x1.2=x2.2:=congrArg Sigma.fst ho
   have h2:x1.1 - x1.2=x2.1 - x2.2:=by simpa using congrArg Sigma.snd ho
   exact Sigma.ext (by omega) (by simp [h1])
  ·
   intro y hy
   simp only [Finset.mem_sigma,Finset.mem_range] at hy
   refine ⟨⟨y.1+y.2,y.1⟩,?_,?_⟩
   · simp only [Finset.mem_sigma,Finset.mem_range]; omega
   · exact Sigma.ext rfl (by simp)
  · intro x hx; simp only [Finset.mem_sigma,Finset.mem_range] at hx; dsimp only; congr 2; congr 1; omega
 ·
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [<- Finset.mul_sum]
lemma ZX (a b : ℕ) :
  ZiW a b*(a+b+1)=(b+1)*Nat.choose (2*a+b) a:=by
 induction a generalizing b with
 | zero=> rw [ZaU]; simp
 | succ a iha=>
  induction b with
  | zero=>
   rw [Zbd,iha 1]
   have h1:2*(a+1)+0=2*a+2:=by omega
   rw [h1]
   have hch:=Nat.choose_succ_right_eq (2*a+1) a
   have hd8:=Nat.choose_succ_succ (2*a+1) a
   have hb4:Nat.choose (2*a+1) (a+1)=Nat.choose (2*a+1) a:=by
    rw [show a+1=(2*a+1) - a by omega]
    exact Nat.choose_symm (by omega)
   have hcy:Nat.choose (2*a+2) (a+1)=2*Nat.choose (2*a+1) a:=by rw [show 2*a+2=(2*a+1)+1 by omega,hd8,hb4]; ring
   have:ZiW a 1*(a+1+1)=2*Nat.choose (2*a+1) a:=iha 1
   nlinarith
  | succ b ihb=>
   rw [ZaK,add_mul]
   have h1:ZiW (a+1) b*(a+b+2)=(b+1)*Nat.choose (2*a+b+2) (a+1):=by
    simpa [show a + 1 + b + 1 = a + b + 2 by omega, show 2 * (a + 1) + b = 2 * a + b + 2 by omega]
     using ihb
   have h2:ZiW a (b+2)*(a+b+3)=(b+3)*Nat.choose (2*a+b+2) a:=by
    simpa [show a + (b + 2) + 1 = a + b + 3 by omega, show 2 * a + (b + 2) = 2 * a + b + 2 by omega]
     using iha (b+2)
   have hd8 : Nat.choose (2 * (a + 1) + (b + 1)) (a + 1) =
     Nat.choose (2*a+b+2) a+Nat.choose (2*a+b+2) (a+1):=by
    rw [show 2*(a+1)+(b+1)=(2*a+b+2)+1 by omega]
    exact Nat.choose_succ_succ (2*a+b+2) a
   have hl7 : (a + 1) * Nat.choose (2 * a + b + 2) (a + 1) =
     (a+b+2)*Nat.choose (2*a+b+2) a:=by
    have h:=Nat.choose_succ_right_eq (2*a+b+2) a
    rw [show 2*a+b+2 - a=a+b+2 by omega] at h
    linarith
   rw [hd8]
   have hfT:0<a+b+2:=by omega
   apply Nat.eq_of_mul_eq_mul_left hfT
   have hJ : (a + b + 2) * (ZiW (a + 1) b * (a + 1 + (b + 1) + 1) +
     ZiW a (b+2)*(a+1+(b+1)+1))=
     (a+b+3)*(ZiW (a+1) b*(a+b+2))+
     (a+b+2)*(ZiW a (b+2)*(a+b+3)):=by ring
   rw [hJ,h1,h2]
   nlinarith
lemma ZG (a b : ℕ) :
  Nat.choose (2*a+b) a<=2^b*Nat.choose (2*a) a:=by
 induction b with
 | zero=>simp
 | succ b ih=>
  rw [show 2*a+(b+1)=(2*a+b)+1 by omega,pow_succ']
  cases a with
  | zero=>
   simp only [mul_zero,zero_add,Nat.choose_zero_right,mul_one]
   have:=Nat.one_le_two_pow (n:=b); omega
  | succ a=>
   rw [Nat.choose_succ_succ]
   have hle:Nat.choose (2*(a+1)+b) a<=Nat.choose (2*(a+1)+b) (a+1):=by
    have h:=Nat.choose_succ_right_eq (2*(a+1)+b) a
    have hge:a+1<=2*(a+1)+b - a:=by omega
    have hJ : (a + 1) * Nat.choose (2 * (a + 1) + b) a <=
      (2*(a+1)+b - a)*Nat.choose (2*(a+1)+b) a:=
     Nat.mul_le_mul_right _ hge
    have hiu : (a + 1) * Nat.choose (2 * (a + 1) + b) a <=
      (a+1)*Nat.choose (2*(a+1)+b) (a+1):=by linarith
    exact Nat.le_of_mul_le_mul_left hiu (by omega)
   linarith
lemma ZC (n:ℕ):(n+1)*catalan n=Nat.choose (2*n) n:=by have h:=ZX n 0; simp only [ZiW,add_zero] at h; linarith
lemma Zm (a b : ℕ) :
  ZiW a b<=(b+1)*2^b*catalan a:=by
 have h1:=ZX a b
 have h2:=ZG a b
 have h3:=ZC a
 have hle:ZiW a b*(a+b+1)<=((b+1)*2^b*catalan a)*(a+b+1):=by
  calc
     ZiW a b * (a + b + 1)
    =(b+1)*Nat.choose (2*a+b) a:=h1
   _<=(b+1)*(2^b*Nat.choose (2*a) a):=Nat.mul_le_mul_left _ h2
   _=(b+1)*2^b*((a+1)*catalan a):=by rw [<- h3]; ring
   _=((b+1)*2^b*catalan a)*(a+1):=by ring
   _<=((b+1)*2^b*catalan a)*(a+b+1):=Nat.mul_le_mul_left _ (by omega)
 exact Nat.le_of_mul_le_mul_right hle (by omega)
lemma Zh (b : ℕ) :
  (b+1)*2^b<=7*catalan b:=by
 induction b with
 | zero=>norm_num
 | succ b ih=>
  rcases lt_or_ge b 4 with hY | hge
  ·
   interval_cases b
   · norm_num
   · norm_num; have hc:=ZC 2; norm_num [Nat.choose] at hc; omega
   · norm_num; have hc:=ZC 3; norm_num [Nat.choose] at hc; omega
   · norm_num; have hc:=ZC 4; norm_num [Nat.choose] at hc; omega
  ·
   have hbm:(b+2)*catalan (b+1)=(4*b+2)*catalan b:=by
    have h1:=ZC b
    have h2:=ZC (b+1)
    have hcb:(b+1)*Nat.choose (2*(b+1)) (b+1)=(4*b+2)*Nat.choose (2*b) b:=by
     have hd8:Nat.choose (2*(b+1)) (b+1)=2*Nat.choose (2*b+1) b:=by
      rw [show 2*(b+1)=(2*b+1)+1 by omega,Nat.choose_succ_succ]
      have hb4:Nat.choose (2*b+1) (b+1)=Nat.choose (2*b+1) b:=by
        rw [show b+1=(2*b+1) - b by omega]
        exact Nat.choose_symm (by omega)
      rw [hb4]; ring
     have hkA:=Nat.choose_succ_right_eq (2*b+1) b
     have hdp:(b+1)*Nat.choose (2*b+1) b=(2*b+1)*Nat.choose (2*b) b:=by
      have:=Nat.add_one_mul_choose_eq (2*b) b
      have hb4:Nat.choose (2*b+1) (b+1)=Nat.choose (2*b+1) b:=by
        rw [show b+1=(2*b+1) - b by omega]
        exact Nat.choose_symm (by omega)
      rw [hb4] at this
      linarith
     nlinarith
    nlinarith
   have haa:(b+2)*((b+2)*2^(b+1))<=(4*b+2)*((b+1)*2^b):=by
    rw [pow_succ']
    have hin:2*(b+2)*(b+2)<=(4*b+2)*(b+1):=by nlinarith
    have hJ:=Nat.mul_le_mul_right (2^b) hin
    linarith
   have hJ:(b+2)*((b+2)*2^(b+1))<=(b+2)*(7*catalan (b+1)):=by
    calc
       (b + 2) * ((b + 2) * 2 ^ (b + 1))
      <=(4*b+2)*((b+1)*2^b):=haa
     _<=(4*b+2)*(7*catalan b):=Nat.mul_le_mul_left _ ih
     _=7*((4*b+2)*catalan b):=by ring
     _=7*((b+2)*catalan (b+1)):=by rw [<- hbm]
     _=(b+2)*(7*catalan (b+1)):=by ring
   exact Nat.le_of_mul_le_mul_left hJ (by omega)
lemma Zt (a b : ℕ) :
  ZiW a b<=7*catalan a*catalan b:=by
 calc
   ZiW a b <= (b + 1) * 2 ^ b * catalan a := Zm a b
  _<=(7*catalan b)*catalan a:=Nat.mul_le_mul_right _ (Zh b)
  _=7*catalan a*catalan b:=by ring
noncomputable instance ZA (n m : ℕ) :
  Fintype {p:DyckWord // p.semilength=n∧returnCount p=m}:=by
 classical
 exact Fintype.ofInjective
  (fun x:{p:DyckWord // p.semilength=n∧returnCount p=m}=> (⟨x.1,x.2.1⟩:{p:DyckWord // p.semilength=n}))
  (fun x y h=>Subtype.ext (congrArg (fun z:{p:DyckWord // p.semilength=n}=>z.1) h))
open Classical in
lemma Zk :
  ∀ m n : ℕ, 1 <= m -> m <= n ->
   Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} <=
    ZiW (n - m) (m - 1):=by
 intro m
 induction m with
 | zero=>intro _ h; omega
 | succ m ih=>
  intro n _ hmn
  cases m with
  | zero=>
   have hle : Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = 1} <=
     Fintype.card {q:DyckWord // q.semilength=n - 1}:=by
    refine Fintype.card_le_of_injective
     (fun x=>⟨x.1.insidePart,?_⟩) ?_
    ·
     have hp0 : x.1 ≠ 0 := Zd (by omega)
     have hrc:=Ze hp0
     have his:x.1.outsidePart=0:=by by_contra hH; have:=ZD hH; omega
     have heQ:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0
     rw [his,DyckWord.semilength_zero] at heQ
     omega
    ·
     intro x y hxy
     have hjG:x.1.insidePart=y.1.insidePart:=congrArg Subtype.val hxy
     have hx0:x.1≠0:=Zd (by omega)
     have hy0:y.1≠0:=Zd (by omega)
     have hrx:=Ze hx0
     have hry:=Ze hy0
     have hir:x.1.outsidePart=0:=by by_contra hH; have:=ZD hH; omega
     have hiq:y.1.outsidePart=0:=by by_contra hH; have:=ZD hH; omega
     apply Subtype.ext
     rw [<- DyckWord.nest_insidePart_add_outsidePart hx0,
       <- DyckWord.nest_insidePart_add_outsidePart hy0,hjG,hir,hiq]
   have hbm:Fintype.card {q:DyckWord // q.semilength=n - 1}=catalan (n - 1):=by simpa using DyckWord.card_dyckWord_semilength_eq_catalan (n - 1)
   simpa [ZiW] using le_trans hle (le_of_eq hbm)
  | succ m=>
   let T := Σ k : Fin (n - (m + 2) + 1),
    {q:DyckWord // q.semilength=k.1}×
    {r:DyckWord // r.semilength=n - 1 - k.1∧returnCount r=m+1}
   have hdf:Function.Injective (fun x:{p:DyckWord // p.semilength=n∧returnCount p=m+2}=>
     have hp0:x.1≠0:=Zd (by omega)
     have hrc:returnCount x.1.outsidePart=m+1:=by have:=Ze hp0; omega
     have heQ:=DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0
     have hkC:x.1.insidePart.semilength+x.1.outsidePart.semilength+1=n:= heQ.trans x.2.1
     have hkb:m+1<=x.1.outsidePart.semilength:=by rw [<- hrc]; exact ZF x.1.outsidePart
     (⟨⟨x.1.insidePart.semilength, by omega⟩,
      ⟨x.1.insidePart,rfl⟩,
      ⟨x.1.outsidePart,by dsimp only; omega,hrc⟩⟩:T)):=by
    intro x y hxy
    have h1:x.1.insidePart.semilength=y.1.insidePart.semilength:= congrArg (fun t=>t.1.1) hxy
    have hx0:x.1≠0:=Zd (by omega)
    have hy0:y.1≠0:=Zd (by omega)
    have h2:x.1.insidePart=y.1.insidePart:=by
     have:=congrArg (fun t=>t.2.1.1) hxy
     exact this
    have h3:x.1.outsidePart=y.1.outsidePart:=by
     have:=congrArg (fun t=>t.2.2.1) hxy
     exact this
    apply Subtype.ext
    rw [<- DyckWord.nest_insidePart_add_outsidePart hx0,
      <- DyckWord.nest_insidePart_add_outsidePart hy0,h2,h3]
   have hf4 : Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m + 2} <=
     Fintype.card T:=Fintype.card_le_of_injective _ hdf
   have hgU:Fintype.card T<=ZiW (n - (m+2)) (m+1):=by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod,DyckWord.card_dyckWord_semilength_eq_catalan]
    rw [Fin.sum_univ_eq_sum_range (fun k => catalan k *
     Fintype.card {r:DyckWord // r.semilength=n - 1 - k∧returnCount r=m+1})]
    simp only [ZiW]
    refine Finset.sum_le_sum fun k hk=> ?_
    rw [Finset.mem_range] at hk
    refine Nat.mul_le_mul_left _ ?_
    have haa:=ih (n - 1 - k) (by omega) (by omega)
    rwa [show n - 1 - k - (m+1)=n - (m+2) - k by omega] at haa
   simpa using le_trans hf4 hgU
def Zga (L:ℕ) (a b hl:Bool) (D:Finset (ℕ×ℕ)) (dropped:Finset ℕ):Prop:=
 (∀ e∈D,e.1+2<=e.2∧e.2<=L∧¬(e.1=0∧e.2=L))∧
 (∀ e1∈D,∀ e2∈D,¬(e1.1<e2.1∧e2.1<e1.2∧e1.2<e2.2))∧
 (∀ v∈dropped,1<=v∧v<L)∧
 (∀ u∈dropped,∀ v∈dropped,u+1≠v)∧
 (a=true ->1∉dropped)∧
 (b=true ->L - 1∉dropped)∧
 (∀ v∈dropped,∃ e∈D,e.1=v∨e.2=v)∧
 (hl=true↔∃ e∈D,e.1=0)
lemma ZI {L : ℕ} {a b hl : Bool} {D : Finset (ℕ × ℕ)} {dropped : Finset ℕ}
  (h:Zga L a b hl D dropped):dropped.card<=L / 2:=by
 have hle:dropped.card<=(Finset.range (L / 2)).card:=by
  refine Finset.card_le_card_of_injOn (fun v=>(v - 1) / 2) ?_ ?_
  · intro v hv; have ⟨h1,h2⟩:=h.2.2.1 v hv; rw [Finset.mem_coe,Finset.mem_range]; dsimp only; omega
  · intro u hu v hv ho; have ⟨hu1,_⟩:=h.2.2.1 u hu; have ⟨hv1,_⟩:=h.2.2.1 v hv; have hdc:=h.2.2.2.1 u hu v hv; have hda:=h.2.2.2.1 v hv u hu; dsimp only at ho; omega
 simpa using hle
noncomputable def Zfu (L : ℕ) (a b hl : Bool) (delta : ℤ) (c : ℕ) :
  Finset (Finset (ℕ×ℕ)×Finset ℕ):=by
 classical
 exact (((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).powerset) ×ˢ
  (Finset.range (L+1)).powerset).filter fun p=> Zga L a b hl p.1 p.2∧(p.1.card:ℤ) - (p.2.card:ℤ)=delta∧p.2.card=c
lemma Zbp {L : ℕ} {a b hl : Bool} {delta : ℤ} {c : ℕ}
  {p:Finset (ℕ×ℕ)×Finset ℕ}:
  p ∈ Zfu L a b hl delta c ↔
   Zga L a b hl p.1 p.2∧(p.1.card:ℤ) - (p.2.card:ℤ)=delta∧p.2.card=c:=by
 classical
 simp only [Zfu, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
  and_iff_right_iff_imp]
 rintro ⟨h,_,_⟩
 constructor
 · intro e he; have ⟨h1,h2,_⟩:=h.1 e he; simp only [Finset.mem_product,Finset.mem_range]; omega
 · intro v hv; have ⟨_,h2⟩:=h.2.2.1 v hv; rw [Finset.mem_range]; omega
def Zjg (t:ℕ) (D:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):= D.image fun e=>(e.1+t,e.2+t)
def Zjj (t:ℕ) (S:Finset ℕ):Finset ℕ:= S.image fun v=>v+t
lemma ZfX (t:ℕ) (D:Finset (ℕ×ℕ)):(Zjg t D).card=D.card:=
 Finset.card_image_of_injective _ fun _ _ h=>by
  simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
lemma Zgb (t:ℕ) (S:Finset ℕ):(Zjj t S).card=S.card:= Finset.card_image_of_injective _ fun _ _ h=>by omega
lemma Zbe (L : ℕ) (a b : Bool) :
  1<=(Zfu L a b false 0 0).card:=by
 have h1:Zga L a b false ∅ ∅:=
  ⟨fun _ h => absurd h (Finset.notMem_empty _),
   fun _ h=>absurd h (Finset.notMem_empty _),
   fun _ h=>absurd h (Finset.notMem_empty _),
   fun _ h=>absurd h (Finset.notMem_empty _),
   fun _ h=>Finset.notMem_empty _ h,
   fun _ h=>Finset.notMem_empty _ h,
   fun _ h=>absurd h (Finset.notMem_empty _),
   ⟨fun h=>Bool.noConfusion h,fun ⟨_,h,_⟩=>absurd h (Finset.notMem_empty _)⟩⟩
 have hag:((∅:Finset (ℕ×ℕ)),(∅:Finset ℕ))∈Zfu L a b false 0 0:= Zbp.mpr ⟨h1,by simp,by simp⟩
 exact Finset.one_le_card.mpr ⟨(∅,∅),hag⟩
lemma ZbE (t:ℕ):Function.Injective (Zjg t):=by
 intro D1 D2 h
 ext ⟨u,v⟩
 have:=Finset.ext_iff.mp h (u+t,v+t)
 simp only [Zjg,Finset.mem_image,Prod.mk.injEq] at this
 constructor
 ·
  intro hm
  obtain ⟨⟨u',v'⟩,h',hu,hv⟩:=this.mp ⟨(u,v),hm,rfl,rfl⟩
  have:u'=u:=by omega
  have:v'=v:=by omega
  subst this; simpa [‹u'=u›] using h'
 ·
  intro hm
  obtain ⟨⟨u',v'⟩,h',hu,hv⟩:=this.mpr ⟨(u,v),hm,rfl,rfl⟩
  have:u'=u:=by omega
  have:v'=v:=by omega
  subst this; simpa [‹u'=u›] using h'
lemma Zbj (t:ℕ):Function.Injective (Zjj t):=by
 intro S1 S2 h
 ext v
 have:=Finset.ext_iff.mp h (v+t)
 simp only [Zjj,Finset.mem_image] at this
 constructor
 ·
  intro hm
  obtain ⟨v',h',hv⟩:=this.mp ⟨v,hm,rfl⟩
  have:v'=v:=by omega
  rwa [<- this]
 ·
  intro hm
  obtain ⟨v',h',hv⟩:=this.mpr ⟨v,hm,rfl⟩
  have:v'=v:=by omega
  rwa [<- this]
lemma ZaE {L t : ℕ} {a b h0 : Bool} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
  (_ht:t<=L) (hp:Zga (L - t) a b h0 D S):(t,L)∉Zjg t D:=by
 simp only [Zjg,Finset.mem_image,Prod.mk.injEq,not_exists,not_and]
 intro e he h1 h2
 have ⟨_,_,hH⟩:=hp.1 e he
 exact hH ⟨by omega,by omega⟩
lemma ZaI {L t : ℕ} {a b h0 : Bool} {D : Finset (ℕ × ℕ)} {S : Finset ℕ}
  (hp:Zga L a b h0 D S):t∉Zjj t S:=by
 simp only [Zjj,Finset.mem_image,not_exists,not_and]
 intro v hv h
 have ⟨h1,_⟩:=hp.2.2.1 v hv
 omega
open Classical in
lemma ZS {α : Type*} [DecidableEq α] {T : Finset α}
  {ι:Type*} (I:Finset ι) (F:ι ->Finset α)
  (hap:∀ i∈I,F i⊆T)
  (hbD:(I:Set ι).PairwiseDisjoint F):
  ∑ i∈I,(F i).card<=T.card:=by
 rw [<- Finset.card_biUnion hbD]
 exact Finset.card_le_card (Finset.biUnion_subset.mpr hap)
open Classical in
lemma Zac {L : ℕ} (hL : 3 <= L) (a b : Bool) (delta : ℤ) (c : ℕ) :
  (Zfu (L - 1) false b false delta c).card+
  (Zfu (L - 1) false b true delta c).card+
  (if a=false∧1<=c then (Zfu (L - 1) true b true (delta+1) (c - 1)).card else 0)+
  (Zfu (L - 1) false b false (delta - 1) c).card+
  (Zfu (L - 1) false b true (delta - 1) c).card+
  (if a=false∧1<=c then
    (Zfu (L - 1) true b false delta (c - 1)).card+
    (Zfu (L - 1) true b true delta (c - 1)).card else 0)<=
  (Zfu L a b false delta c).card:=by
 let mk (e1L drop1:Bool) (p:Finset (ℕ×ℕ)×Finset ℕ):Finset (ℕ×ℕ)×Finset ℕ:=
  (if e1L then insert (1, L) (Zjg 1 p.1) else Zjg 1 p.1,
   if drop1 then insert 1 (Zjj 1 p.2) else Zjj 1 p.2)
 have hbl : ∀ (e1L drop1 a' hR : Bool) (d' : ℤ) (c' : ℕ),
    (drop1=true ->a=false∧a'=true∧(e1L=true∨hR=true)) ->
    d'+(if e1L then 1 else 0) - (if drop1 then 1 else 0)=delta ->
    c'+(if drop1 then 1 else 0)=c ->
    ∀ p ∈ Zfu (L - 1) a' b hR d' c',
      mk e1L drop1 p∈Zfu L a b false delta c:=by
  intro e1L drop1 a' hR d' c' hcP hd hc p hp
  rw [Zbp] at hp ⊢
  rcases hp with ⟨hp,hpd,hpc⟩
  have hdu:(1,L)∉Zjg 1 p.1:=ZaE (by omega) hp
  have hb6:1∉Zjj 1 p.2:=ZaI hp
  have han:(mk e1L drop1 p).1.card=p.1.card+(if e1L then 1 else 0):=by dsimp only [mk]; cases e1L<;>simp [hdu,ZfX]
  have hbs:(mk e1L drop1 p).2.card=p.2.card+(if drop1 then 1 else 0):=by dsimp only [mk]; cases drop1<;>simp [hb6,Zgb]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·
    intro e he
    dsimp only [mk] at he
    have haU:(e=(1,L)∧e1L=true)∨e∈Zjg 1 p.1:=by cases e1L<;>simp at he<;>tauto
    rcases haU with ⟨rfl,_⟩ | he'
    · omega
    · simp only [Zjg, Finset.mem_image] at he'; rcases he' with ⟨e0,hI,rfl⟩; have ⟨h1,h2,_⟩:=hp.1 e0 hI; omega
  ·
    intro e1 he1 e2 he2 ham
    dsimp only [mk] at he1 he2
    have hc1:(e1=(1,L)∧e1L=true)∨e1∈Zjg 1 p.1:=by cases e1L<;>simp at he1<;>tauto
    have hc2:(e2=(1,L)∧e1L=true)∨e2∈Zjg 1 p.1:=by cases e1L<;>simp at he2<;>tauto
    rcases hc1 with ⟨rfl,_⟩ | h1
    ·
      rcases hc2 with ⟨rfl, _⟩ | h2
      · omega
      · simp only [Zjg, Finset.mem_image] at h2; rcases h2 with ⟨e0,hI,rfl⟩; have ⟨_,hle,_⟩:=hp.1 e0 hI; omega
    ·
      rcases hc2 with ⟨rfl, _⟩ | h2
      · simp only [Zjg, Finset.mem_image] at h1; rcases h1 with ⟨e0,hI,rfl⟩; have ⟨_,hle,_⟩:=hp.1 e0 hI; omega
      · simp only [Zjg, Finset.mem_image] at h1 h2; rcases h1 with ⟨e1',ha6,rfl⟩; rcases h2 with ⟨e2',ha5,rfl⟩; exact hp.2.1 e1' ha6 e2' ha5 (by omega)
  ·
    intro v hv
    dsimp only [mk] at hv
    have haU:(v=1∧drop1=true)∨v∈Zjj 1 p.2:=by cases drop1<;>simp at hv<;>tauto
    rcases haU with ⟨rfl,_⟩ | hW
    · omega
    · simp only [Zjj, Finset.mem_image] at hW; rcases hW with ⟨v0,hP,rfl⟩; have ⟨h1,h2⟩:=hp.2.2.1 v0 hP; omega
  ·
    intro u hu v hv
    dsimp only [mk] at hu hv
    have hcu:(u=1∧drop1=true)∨u∈Zjj 1 p.2:=by cases drop1<;>simp at hu<;>tauto
    have hcv:(v=1∧drop1=true)∨v∈Zjj 1 p.2:=by cases drop1<;>simp at hv<;>tauto
    rcases hcu with ⟨rfl,hd1⟩ | hu'
    ·
      rcases hcv with ⟨rfl, _⟩ | hW
      · omega
      ·
       simp only [Zjj, Finset.mem_image] at hW
       rcases hW with ⟨v0,hP,rfl⟩
       have ⟨_,ha',_⟩:=hcP hd1
       have ha0:=hp.2.2.2.2.1 ha'
       intro ho
       have:v0=1:=by omega
       exact ha0 (this ▸ hP)
    ·
      rcases hcv with ⟨rfl, _⟩ | hW
      · simp only [Zjj, Finset.mem_image] at hu'; rcases hu' with ⟨u0,hu0,rfl⟩; have ⟨h1,_⟩:=hp.2.2.1 u0 hu0; omega
      · simp only [Zjj, Finset.mem_image] at hu' hW; rcases hu' with ⟨u0,hu0,rfl⟩; rcases hW with ⟨v0,hP,rfl⟩; have hH:=hp.2.2.2.1 u0 hu0 v0 hP; omega
  ·
    intro ha hdS
    dsimp only [mk] at hdS
    have haU:(1=1∧drop1=true)∨1∈Zjj 1 p.2:=by cases drop1<;>simp at hdS<;>tauto
    rcases haU with ⟨_,hd1⟩ | hU
    · have ⟨haf,_,_⟩:=hcP hd1; rw [ha] at haf; cases haf
    · exact hb6 hU
  ·
    intro hb hbw
    dsimp only [mk] at hbw
    have h2:L - 1∈Zjj 1 p.2:=by
      cases drop1
      · simpa using hbw
      ·
       simp only [↓reduceIte, Finset.mem_insert] at hbw
       rcases hbw with h1 | h2
       · omega
       · exact h2
    simp only [Zjj,Finset.mem_image] at h2
    rcases h2 with ⟨v0,hP,heP⟩
    have hb':=hp.2.2.2.2.2.1 hb
    have:v0=L - 1 - 1:=by omega
    exact hb' (this ▸ hP)
  ·
    intro v hv
    dsimp only [mk] at hv
    have haU:(v=1∧drop1=true)∨v∈Zjj 1 p.2:=by cases drop1<;>simp at hv<;>tauto
    rcases haU with ⟨rfl,hd1⟩ | hW
    ·
      rcases (hcP hd1).2.2 with hjL | hhR
      · refine ⟨(1, L), ?_, Or.inl rfl⟩; dsimp only [mk]; rw [hjL]; simp
      ·
       obtain ⟨e0, hI, hei⟩ := hp.2.2.2.2.2.2.2.mp hhR
       refine ⟨(e0.1+1,e0.2+1),?_,Or.inl (by omega)⟩
       dsimp only [mk]
       have hag:(e0.1+1,e0.2+1)∈Zjg 1 p.1:= Finset.mem_image.mpr ⟨e0,hI,rfl⟩
       cases e1L<;>simp [hag]
    ·
      simp only [Zjj, Finset.mem_image] at hW
      rcases hW with ⟨v0,hP,rfl⟩
      obtain ⟨e0,hI,ha4⟩:=hp.2.2.2.2.2.2.1 v0 hP
      refine ⟨(e0.1+1,e0.2+1),?_,?_⟩
      · dsimp only [mk]; have hag:(e0.1+1,e0.2+1)∈Zjg 1 p.1:= Finset.mem_image.mpr ⟨e0,hI,rfl⟩; cases e1L<;>simp [hag]
      ·
       rcases ha4 with h1 | h2
       · left; omega
       · right; omega
  ·
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro e he
    dsimp only [mk] at he
    have haU:(e=(1,L)∧e1L=true)∨e∈Zjg 1 p.1:=by cases e1L<;>simp at he<;>tauto
    rcases haU with ⟨rfl,_⟩ | he'
    · omega
    · simp only [Zjg, Finset.mem_image] at he'; rcases he' with ⟨e0,_,rfl⟩; omega
  · rw [han,hbs]; cases e1L<;>cases drop1<;>simp at hd ⊢<;>omega
  · rw [hbs]; omega
 have ha2 : ∀ (e1L drop1 a' hR : Bool) (d' : ℤ) (c' : ℕ),
    ((Zfu (L - 1) a' b hR d' c').image (mk e1L drop1)).card=
    (Zfu (L - 1) a' b hR d' c').card:=by
  intro e1L drop1 a' hR d' c'
  refine Finset.card_image_of_injOn fun p hp q hq ho=> ?_
  have hp':=(Zbp.mp hp).1
  have hq':=(Zbp.mp hq).1
  have h1:=congrArg Prod.fst ho
  have h2:=congrArg Prod.snd ho
  dsimp only [mk] at h1 h2
  have hD:p.1=q.1:=by
    apply ZbE 1
    cases e1L
    · simpa using h1
    ·
      have heW := ZaE (by omega) hp'
      have heV:=ZaE (by omega) hq'
      have he:=congrArg (fun s:Finset (ℕ×ℕ)=>s.erase (1,L)) h1
      simpa [Finset.erase_insert heW,Finset.erase_insert heV] using he
  have hV:p.2=q.2:=by
    apply Zbj 1
    cases drop1
    · simpa using h2
    ·
      have heW := ZaI (t := 1) hp'
      have heV:=ZaI (t:=1) hq'
      have he:=congrArg (fun s:Finset ℕ=>s.erase 1) h2
      simpa [Finset.erase_insert heW,Finset.erase_insert heV] using he
  exact Prod.ext hD hV
 have hdi : ∀ (e1L drop1 a' hR : Bool) (d' : ℤ) (c' : ℕ)
    (p:Finset (ℕ×ℕ)×Finset ℕ),p∈Zfu (L - 1) a' b hR d' c' ->
    (((1, L) ∈ (mk e1L drop1 p).1 ↔ e1L = true) ∧
     (1∈(mk e1L drop1 p).2↔drop1=true)∧
     ((∃ e∈(mk e1L drop1 p).1,e.1=1∧e.2<L)↔hR=true)):=by
  intro e1L drop1 a' hR d' c' p hp
  have hp':=(Zbp.mp hp).1
  have hdu:=ZaE (by omega) hp'
  have hb6:=ZaI (t:=1) hp'
  refine ⟨?_,?_,?_⟩
  · dsimp only [mk]; cases e1L<;>simp [hdu]
  · dsimp only [mk]; cases drop1<;>simp [hb6]
  ·
    dsimp only [mk]
    rw [hp'.2.2.2.2.2.2.2]
    constructor
    ·
      rintro ⟨e, he, he1, he2⟩
      have haU:(e=(1,L)∧e1L=true)∨e∈Zjg 1 p.1:=by cases e1L<;>simp at he<;>tauto
      rcases haU with ⟨rfl,_⟩ | he'
      · omega
      · simp only [Zjg, Finset.mem_image] at he'; rcases he' with ⟨e0,hI,rfl⟩; exact ⟨e0,hI,by omega⟩
    ·
      rintro ⟨e0, hI, hei⟩
      have ⟨_,hle,hH⟩:=hp'.1 e0 hI
      refine ⟨(e0.1+1,e0.2+1),?_,by omega,by omega⟩
      have hag:(e0.1+1,e0.2+1)∈Zjg 1 p.1:=Finset.mem_image.mpr ⟨e0,hI,rfl⟩
      cases e1L<;>simp [hag]
 let F:Fin 7 ->Finset (Finset (ℕ×ℕ)×Finset ℕ):=fun i=>
  match i with
  | ⟨0,_⟩=>(Zfu (L - 1) false b false delta c).image (mk false false)
  | ⟨1,_⟩=>(Zfu (L - 1) false b true delta c).image (mk false false)
  | ⟨2,_⟩=>if a=false∧1<=c then (Zfu (L - 1) true b true (delta+1) (c - 1)).image (mk false true)
        else ∅
  | ⟨3,_⟩=>(Zfu (L - 1) false b false (delta - 1) c).image (mk true false)
  | ⟨4,_⟩=>(Zfu (L - 1) false b true (delta - 1) c).image (mk true false)
  | ⟨5,_⟩=>if a=false∧1<=c then (Zfu (L - 1) true b false delta (c - 1)).image (mk true true)
        else ∅
  | ⟨6,_⟩=>if a=false∧1<=c then (Zfu (L - 1) true b true delta (c - 1)).image (mk true true)
        else ∅
 let tag:Fin 7 ->Bool×Bool×Bool:=fun i=>
  match i with
  | ⟨0,_⟩=>(false,false,false)
  | ⟨1,_⟩=>(false,false,true)
  | ⟨2,_⟩=>(false,true,true)
  | ⟨3,_⟩=>(true,false,false)
  | ⟨4,_⟩=>(true,false,true)
  | ⟨5,_⟩=>(true,true,false)
  | ⟨6,_⟩=>(true,true,true)
 have hfL:Function.Injective tag:=by decide
 have hhe : ∀ i : Fin 7, ∀ q ∈ F i,
    tag i=(decide ((1,L)∈q.1),decide (1∈q.2),decide (∃ e∈q.1,e.1=1∧e.2<L)):=by
  intro i q hq
  fin_cases i
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi false false false false delta c p hp; simp [tag,h1,h2,h3]
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi false false false true delta c p hp; simp [tag,h1,h2,h3]
  ·
    dsimp only [F] at hq
    split_ifs at hq with hak
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi false true true true (delta+1) (c - 1) p hp; simp [tag,h1,h2,h3]
    · simp at hq
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi true false false false (delta - 1) c p hp; simp [tag,h1,h2,h3]
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi true false false true (delta - 1) c p hp; simp [tag,h1,h2,h3]
  ·
    dsimp only [F] at hq
    split_ifs at hq with hak
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi true true true false delta (c - 1) p hp; simp [tag,h1,h2,h3]
    · simp at hq
  ·
    dsimp only [F] at hq
    split_ifs at hq with hak
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; have ⟨h1,h2,h3⟩:=hdi true true true true delta (c - 1) p hp; simp [tag,h1,h2,h3]
    · simp at hq
 have hap:∀ i∈(Finset.univ:Finset (Fin 7)),F i⊆Zfu L a b false delta c:=by
  intro i _ q hq
  fin_cases i
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hbl false false false false delta c (by simp) (by simp) (by simp) p hp
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hbl false false false true delta c (by simp) (by simp) (by simp) p hp
  ·
    dsimp only [F] at hq; split_ifs at hq with hak
    ·
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hbl false true true true (delta + 1) (c - 1)
       (fun _=>⟨hak.1,rfl,Or.inr rfl⟩) (by simp) (by simp; omega) p hp
    · simp at hq
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hbl true false false false (delta - 1) c (by simp) (by simp) (by simp) p hp
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hbl true false false true (delta - 1) c (by simp) (by simp) (by simp) p hp
  ·
    dsimp only [F] at hq; split_ifs at hq with hak
    ·
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hbl true true true false delta (c - 1)
       (fun _=>⟨hak.1,rfl,Or.inl rfl⟩) (by simp) (by simp; omega) p hp
    · simp at hq
  ·
    dsimp only [F] at hq; split_ifs at hq with hak
    ·
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hbl true true true true delta (c - 1)
       (fun _=>⟨hak.1,rfl,Or.inl rfl⟩) (by simp) (by simp; omega) p hp
    · simp at hq
 have hbD:((Finset.univ:Finset (Fin 7)):Set (Fin 7)).PairwiseDisjoint F:=by intro i _ j _ hij; rw [Function.onFun,Finset.disjoint_left]; intro q hi hj; exact hij (hfL ((hhe i q hi).trans (hhe j q hj).symm))
 have hat:=ZS Finset.univ F hap hbD
 rw [Fin.sum_univ_seven] at hat
 have hc0:(F 0).card=(Zfu (L - 1) false b false delta c).card:=ha2 ..
 have hc1:(F 1).card=(Zfu (L - 1) false b true delta c).card:=ha2 ..
 have hc2:(F 2).card=if a=false∧1<=c then (Zfu (L - 1) true b true (delta+1) (c - 1)).card else 0:=by dsimp only [F]; split_ifs<;>simp [ha2]
 have hc3:(F 3).card=(Zfu (L - 1) false b false (delta - 1) c).card:=ha2 ..
 have hc4:(F 4).card=(Zfu (L - 1) false b true (delta - 1) c).card:=ha2 ..
 have hc5:(F 5).card=if a=false∧1<=c then (Zfu (L - 1) true b false delta (c - 1)).card else 0:=by dsimp only [F]; split_ifs<;>simp [ha2]
 have hc6:(F 6).card=if a=false∧1<=c then (Zfu (L - 1) true b true delta (c - 1)).card else 0:=by dsimp only [F]; split_ifs<;>simp [ha2]
 rw [hc0,hc1,hc2,hc3,hc4,hc5,hc6] at hat
 split_ifs at hat ⊢<;>omega
noncomputable def ZfI (L : ℕ) (a b : Bool) (delta : ℤ) (c : ℕ) :
  Finset (Finset (ℕ×ℕ)×Finset ℕ):=by
 classical
 exact Zfu L a b false delta c ∪ Zfu L a b true delta c
lemma ZaX (L : ℕ) (a b : Bool) (delta : ℤ) (c : ℕ) :
  (ZfI L a b delta c).card =
   (Zfu L a b false delta c).card+(Zfu L a b true delta c).card:=by
 classical
 refine Finset.card_union_of_disjoint ?_
 rw [Finset.disjoint_left]
 intro p h0 h1
 have hp0:=(Zbp.mp h0).1.2.2.2.2.2.2.2
 have hp1:=(Zbp.mp h1).1.2.2.2.2.2.2.2
 have hex:=hp1.mp rfl
 have hf:=hp0.mpr hex
 cases hf
lemma ZbA {L : ℕ} {a b : Bool} {delta : ℤ} {c : ℕ}
  {p:Finset (ℕ×ℕ)×Finset ℕ}:
  p ∈ ZfI L a b delta c ↔
   ∃ h0 : Bool, Zga L a b h0 p.1 p.2 ∧
    (p.1.card:ℤ) - (p.2.card:ℤ)=delta∧p.2.card=c:=by
 classical
 simp only [ZfI,Finset.mem_union,Zbp]
 constructor
 ·
  rintro (h | h)
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
 ·
  rintro ⟨h0, h⟩
  cases h0
  · left; exact h
  · right; exact h
def ZiR (L : ℕ) (dropt : Bool) (p : Finset (ℕ × ℕ) × Finset ℕ) :
  Finset (ℕ×ℕ)×Finset ℕ:=
 (insert (0,L - 1) p.1,if dropt then insert (L - 1) p.2 else p.2)
def ZiV (L t : ℕ) (etL dropt : Bool)
   (pq:(Finset (ℕ×ℕ)×Finset ℕ)×(Finset (ℕ×ℕ)×Finset ℕ)):
   Finset (ℕ×ℕ)×Finset ℕ:=
 (insert (0, t) (pq.1.1 ∪ Zjg t pq.2.1 ∪ (if etL then {(t, L)} else ∅)),
  pq.1.2 ∪ Zjj t pq.2.2 ∪ (if dropt then {t} else ∅))
lemma Zgm {L : ℕ} (hL : 3 <= L) {a b dropt b' : Bool} {delta d' : ℤ} {c c' : ℕ}
  (hcP:dropt=true ->b=false∧b'=true)
  (hd:d'+1 - (if dropt then 1 else 0)=delta)
  (hc:c'+(if dropt then 1 else 0)=c)
  {p:Finset (ℕ×ℕ)×Finset ℕ} (hp:p∈ZfI (L - 1) a b' d' c'):
  ZiR L dropt p∈Zfu L a b true delta c:=by
 obtain ⟨h0,hp,hpd,hpc⟩:=ZbA.mp hp
 have hdu:(0,L - 1)∉p.1:=fun hm=>(hp.1 (0,L - 1) hm).2.2 ⟨rfl,rfl⟩
 have hb6:L - 1∉p.2:=fun hm=>by have:=(hp.2.2.1 (L - 1) hm).2; omega
 have han:(ZiR L dropt p).1.card=p.1.card+1:=Finset.card_insert_of_notMem hdu
 have hbs:(ZiR L dropt p).2.card=p.2.card+(if dropt then 1 else 0):=by dsimp only [ZiR]; cases dropt<;>simp [hb6]
 have haq:∀ v∈(ZiR L dropt p).2,(v=L - 1∧dropt=true)∨v∈p.2:=by
  intro v hv; dsimp only [ZiR] at hv
  cases dropt
  · exact Or.inr hv
  ·
   simp only [↓reduceIte, Finset.mem_insert] at hv
   rcases hv with rfl | hW
   · exact Or.inl ⟨rfl,rfl⟩
   · exact Or.inr hW
 rw [Zbp]
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
 ·
  intro e he
  dsimp only [ZiR] at he
  rw [Finset.mem_insert] at he
  rcases he with rfl | he'
  · omega
  · have ⟨h1,h2,_⟩:=hp.1 e he'; omega
 ·
  intro e1 he1 e2 he2 ham
  dsimp only [ZiR] at he1 he2
  rw [Finset.mem_insert] at he1 he2
  rcases he1 with rfl | h1
  ·
   rcases he2 with rfl | h2
   · omega
   · have ⟨_,hle,_⟩:=hp.1 e2 h2; omega
  ·
   rcases he2 with rfl | h2
   · have ⟨_,hle,_⟩:=hp.1 e1 h1; omega
   · exact hp.2.1 e1 h1 e2 h2 ham
 ·
  intro v hv
  rcases haq v hv with ⟨rfl,_⟩ | hW
  · omega
  · have ⟨h1,h2⟩:=hp.2.2.1 v hW; omega
 ·
  intro u hu v hv
  rcases haq u hu with ⟨rfl,_⟩ | hu'
  ·
   rcases haq v hv with ⟨rfl, _⟩ | hW
   · omega
   · have ⟨_,h2⟩:=hp.2.2.1 v hW; omega
  ·
   rcases haq v hv with ⟨rfl, hd1⟩ | hW
   ·
    have ⟨_, hb'⟩ := hcP hd1
    have hbI:=hp.2.2.2.2.2.1 hb'
    intro ho
    have:u=L - 1 - 1:=by omega
    exact hbI (this ▸ hu')
   · exact hp.2.2.2.1 u hu' v hW
 ·
  intro ha hdS
  rcases haq 1 hdS with ⟨h1,_⟩ | h2
  · omega
  · exact hp.2.2.2.2.1 ha h2
 ·
  intro hb hbw
  rcases haq (L - 1) hbw with ⟨_,hd1⟩ | h2
  · have ⟨hbf,_⟩:=hcP hd1; rw [hb] at hbf; cases hbf
  · exact hb6 h2
 ·
  intro v hv
  rcases haq v hv with ⟨rfl,_⟩ | hW
  · exact ⟨(0,L - 1),Finset.mem_insert_self _ _,Or.inr rfl⟩
  · obtain ⟨e0, hI, ha4⟩ := hp.2.2.2.2.2.2.1 v hW; exact ⟨e0,Finset.mem_insert_of_mem hI,ha4⟩
 · simp only [true_iff]; exact ⟨(0,L - 1),Finset.mem_insert_self _ _,rfl⟩
 ·
  rw [han, hbs]; cases dropt <;>
   simp only [↓reduceIte,Bool.false_eq_true,add_zero,sub_zero,Nat.cast_add,Nat.cast_one] at hd ⊢<;>omega
 · rw [hbs]; omega
lemma ZfZ {L t : ℕ} (ht1 : 2 <= t) (ht2 : t <= L - 2)
  {a b etL dropt:Bool} {delta dL dR:ℤ} {c cL cR:ℕ}
  (hd:dL+dR+1+(if etL then 1 else 0) - (if dropt then 1 else 0)=delta)
  (hc:cL+cR+(if dropt then 1 else 0)=c)
  {pL pR:Finset (ℕ×ℕ)×Finset ℕ}
  (hpL:pL∈ZfI t a dropt dL cL) (hpR:pR∈ZfI (L - t) dropt b dR cR):
  ZiV L t etL dropt (pL,pR)∈Zfu L a b true delta c:=by
 obtain ⟨_,hpL,hdL,hcL⟩:=ZbA.mp hpL
 obtain ⟨_,hpR,hdR,hcR⟩:=ZbA.mp hpR
 have hgP:Disjoint pL.1 (Zjg t pR.1):=by rw [Finset.disjoint_left]; intro e he1 he2; have ⟨_,h2,_⟩:=hpL.1 e he1; simp only [Zjg,Finset.mem_image] at he2; rcases he2 with ⟨e0,hI,rfl⟩; have ⟨h3,_,_⟩:=hpR.1 e0 hI; omega
 have hco:(t,L)∉pL.1:=fun hm=>by have:=(hpL.1 _ hm).2.1; omega
 have hbR:(t,L)∉Zjg t pR.1:=ZaE (by omega) hpR
 have hcp:(0,t)∉pL.1:=fun hm=>(hpL.1 _ hm).2.2 ⟨rfl,rfl⟩
 have hfj:(0,t)∉Zjg t pR.1:=by simp only [Zjg,Finset.mem_image,Prod.mk.injEq,not_exists,not_and]; intro e _ h1 _; omega
 have hgO:Disjoint (pL.1 ∪ Zjg t pR.1) (if etL then {(t,L)} else ∅):=by cases etL<;>simp [hco,hbR]
 have hgH:(0,t)∉pL.1 ∪ Zjg t pR.1 ∪ (if etL then {(t,L)} else ∅):=by cases etL<;>simp [hcp,hfj,show (0:ℕ)≠t by omega]
 have han : (ZiV L t etL dropt (pL, pR)).1.card =
   pL.1.card+pR.1.card+1+(if etL then 1 else 0):=by
  dsimp only [ZiV]
  rw [Finset.card_insert_of_notMem hgH, Finset.card_union_of_disjoint hgO,
    Finset.card_union_of_disjoint hgP,ZfX]
  cases etL<;>simp
 have hgN:Disjoint pL.2 (Zjj t pR.2):=by rw [Finset.disjoint_left]; intro v hv1 hv2; have ⟨_,h2⟩:=hpL.2.2.1 v hv1; simp only [Zjj,Finset.mem_image] at hv2; rcases hv2 with ⟨v0,hP,rfl⟩; have ⟨h3,_⟩:=hpR.2.2.1 v0 hP; omega
 have hc9:t∉pL.2:=fun hm=>by have:=(hpL.2.2.1 t hm).2; omega
 have hc8:t∉Zjj t pR.2:=ZaI (t:=t) hpR
 have hgM:Disjoint (pL.2 ∪ Zjj t pR.2) (if dropt then {t} else ∅):=by cases dropt<;>simp [hc9,hc8]
 have hbs : (ZiV L t etL dropt (pL, pR)).2.card =
   pL.2.card+pR.2.card+(if dropt then 1 else 0):=by
  dsimp only [ZiV]
  rw [Finset.card_union_of_disjoint hgM,Finset.card_union_of_disjoint hgN,Zgb]
  cases dropt<;>simp
 have hax : ∀ e ∈ (ZiV L t etL dropt (pL, pR)).1,
   e=(0,t)∨e∈pL.1∨e∈Zjg t pR.1∨(etL=true∧e=(t,L)):=by
  intro e he; dsimp only [ZiV] at he
  cases etL
  ·
   simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
    Finset.mem_union] at he
   rcases he with rfl | hL | hR
   · exact Or.inl rfl
   · exact Or.inr (Or.inl hL)
   · exact Or.inr (Or.inr (Or.inl hR))
  ·
   simp only [↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at he
   rcases he with rfl | (hL | hR) | rfl
   · exact Or.inl rfl
   · exact Or.inr (Or.inl hL)
   · exact Or.inr (Or.inr (Or.inl hR))
   · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
 have haq : ∀ v ∈ (ZiV L t etL dropt (pL, pR)).2,
   v∈pL.2∨v∈Zjj t pR.2∨(dropt=true∧v=t):=by
  intro v hv; dsimp only [ZiV] at hv
  cases dropt
  ·
   simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union] at hv
   rcases hv with hL | hR
   · exact Or.inl hL
   · exact Or.inr (Or.inl hR)
  ·
   simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hv
   rcases hv with (hL | hR) | rfl
   · exact Or.inl hL
   · exact Or.inr (Or.inl hR)
   · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
 rw [Zbp]
 refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
 ·
  intro e he
  rcases hax e he with rfl | heL | heR | ⟨_,rfl⟩
  · omega
  · have ⟨h1,h2,_⟩:=hpL.1 e heL; omega
  · simp only [Zjg, Finset.mem_image] at heR; rcases heR with ⟨e0,hI,rfl⟩; have ⟨h1,h2,_⟩:=hpR.1 e0 hI; omega
  · omega
 ·
  intro e1 he1 e2 he2 ham
  rcases hax e1 he1 with rfl | h1 | h1 | ⟨_,rfl⟩<;>
  rcases hax e2 he2 with rfl | h2 | h2 | ⟨_,rfl⟩
  · omega
  · have ⟨_,hle,_⟩:=hpL.1 e2 h2; omega
  · simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,_,rfl⟩; omega
  · omega
  · have ⟨_,hle,_⟩:=hpL.1 e1 h1; omega
  · exact hpL.2.1 e1 h1 e2 h2 ham
  · have ⟨_, hle, _⟩ := hpL.1 e1 h1; simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,_,rfl⟩; omega
  · have ⟨_,hle,_⟩:=hpL.1 e1 h1; omega
  · simp only [Zjg,Finset.mem_image] at h1; rcases h1 with ⟨e0,_,rfl⟩; omega
  · have ⟨_, hle, _⟩ := hpL.1 e2 h2; simp only [Zjg,Finset.mem_image] at h1; rcases h1 with ⟨e0,_,rfl⟩; omega
  · simp only [Zjg, Finset.mem_image] at h1 h2; rcases h1 with ⟨e1',ha6,rfl⟩; rcases h2 with ⟨e2',ha5,rfl⟩; exact hpR.2.1 e1' ha6 e2' ha5 (by omega)
  · simp only [Zjg, Finset.mem_image] at h1; rcases h1 with ⟨e0,hI,rfl⟩; have ⟨_,hle,_⟩:=hpR.1 e0 hI; omega
  · omega
  · have ⟨_,hle,_⟩:=hpL.1 e2 h2; omega
  · simp only [Zjg, Finset.mem_image] at h2; rcases h2 with ⟨e0,hI,rfl⟩; have ⟨_,hle,_⟩:=hpR.1 e0 hI; omega
  · omega
 ·
  intro v hv
  rcases haq v hv with hvL | hvR | ⟨_,rfl⟩
  · have ⟨h1,h2⟩:=hpL.2.2.1 v hvL; omega
  · simp only [Zjj, Finset.mem_image] at hvR; rcases hvR with ⟨v0,hP,rfl⟩; have ⟨h1,h2⟩:=hpR.2.2.1 v0 hP; omega
  · omega
 ·
  intro u hu v hv
  rcases haq u hu with huL | huR | ⟨hd1,hcM⟩<;>
  rcases haq v hv with hvL | hvR | ⟨hd2,hbL⟩
  · exact hpL.2.2.2.1 u huL v hvL
  · have ⟨_, h2⟩ := hpL.2.2.1 u huL; simp only [Zjj,Finset.mem_image] at hvR; rcases hvR with ⟨v0,hP,rfl⟩; have ⟨h3,_⟩:=hpR.2.2.1 v0 hP; omega
  ·
   have hbI := hpL.2.2.2.2.2.1 hd2
   intro ho; have:u=t - 1:=by omega
   exact hbI (this ▸ huL)
  · have ⟨_, h2⟩ := hpL.2.2.1 v hvL; simp only [Zjj,Finset.mem_image] at huR; rcases huR with ⟨u0,hu0,rfl⟩; have ⟨h3,_⟩:=hpR.2.2.1 u0 hu0; omega
  · simp only [Zjj, Finset.mem_image] at huR hvR; rcases huR with ⟨u0,hu0,rfl⟩; rcases hvR with ⟨v0,hP,rfl⟩; have hH:=hpR.2.2.2.1 u0 hu0 v0 hP; omega
  · simp only [Zjj, Finset.mem_image] at huR; rcases huR with ⟨u0,hu0,rfl⟩; have ⟨h3,_⟩:=hpR.2.2.1 u0 hu0; omega
  · have ⟨_,h2⟩:=hpL.2.2.1 v hvL; omega
  ·
   simp only [Zjj, Finset.mem_image] at hvR
   rcases hvR with ⟨v0,hP,rfl⟩
   have hbI:=hpR.2.2.2.2.1 hd1
   intro ho; have:v0=1:=by omega
   exact hbI (this ▸ hP)
  · omega
 ·
  intro ha hdS
  rcases haq 1 hdS with h1L | h1R | ⟨_,h1t⟩
  · exact hpL.2.2.2.2.1 ha h1L
  · simp only [Zjj, Finset.mem_image] at h1R; rcases h1R with ⟨v0,hP,heP⟩; have ⟨h3,_⟩:=hpR.2.2.1 v0 hP; omega
  · omega
 ·
  intro hb hbw
  rcases haq (L - 1) hbw with hL1 | hR1 | ⟨_,hLt⟩
  · have ⟨_,h2⟩:=hpL.2.2.1 (L - 1) hL1; omega
  ·
   simp only [Zjj, Finset.mem_image] at hR1
   rcases hR1 with ⟨v0,hP,heP⟩
   have hbI:=hpR.2.2.2.2.2.1 hb
   have:v0=L - t - 1:=by omega
   exact hbI (this ▸ hP)
  · omega
 ·
  intro v hv
  rcases haq v hv with hvL | hvR | ⟨_,hbL⟩
  · obtain ⟨e0, hI, ha4⟩ := hpL.2.2.2.2.2.2.1 v hvL; refine ⟨e0,?_,ha4⟩; dsimp only [ZiV]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hI))
  ·
   simp only [Zjj, Finset.mem_image] at hvR
   rcases hvR with ⟨v0,hP,rfl⟩
   obtain ⟨e0,hI,ha4⟩:=hpR.2.2.2.2.2.2.1 v0 hP
   refine ⟨(e0.1+t,e0.2+t),?_,?_⟩
   · dsimp only [ZiV]; have hm:(e0.1+t,e0.2+t)∈Zjg t pR.1:=Finset.mem_image.mpr ⟨e0,hI,rfl⟩; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
   ·
    rcases ha4 with h1 | h2
    · left; omega
    · right; omega
  · exact ⟨(0,t),Finset.mem_insert_self _ _,Or.inr hbL.symm⟩
 · simp only [true_iff]; exact ⟨(0,t),Finset.mem_insert_self _ _,rfl⟩
 ·
  rw [han, hbs]; cases etL <;> cases dropt <;>
   simp only [↓reduceIte,Bool.false_eq_true,add_zero,sub_zero,Nat.cast_add,Nat.cast_one] at hd ⊢<;>omega
 · rw [hbs]; omega
lemma ZfY {L t : ℕ} (ht1 : 2 <= t) (ht2 : t <= L - 2)
  {a b etL dropt:Bool} {dL dR:ℤ} {cL cR:ℕ}
  {pL pR:Finset (ℕ×ℕ)×Finset ℕ}
  (hpL:pL∈ZfI t a dropt dL cL) (hpR:pR∈ZfI (L - t) dropt b dR cR):
  let q:=ZiV L t etL dropt (pL,pR)
  (0,t)∈q.1∧(∀ e∈q.1,e.1=0 ->e.2<=t)∧
  ((t,L)∈q.1↔etL=true)∧(t∈q.2↔dropt=true)∧
  q.1.filter (fun e=>e.2<=t∧e≠(0,t))=pL.1∧
  q.1.filter (fun e=>t<=e.1∧e≠(t,L))=Zjg t pR.1∧
  q.2.filter (· <t)=pL.2∧
  q.2.filter (t< ·)=Zjj t pR.2:=by
 obtain ⟨_,hpL,_,_⟩:=ZbA.mp hpL
 obtain ⟨_,hpR,_,_⟩:=ZbA.mp hpR
 dsimp only
 have hco:(t,L)∉pL.1:=fun hm=>by have:=(hpL.1 _ hm).2.1; omega
 have hbR:(t,L)∉Zjg t pR.1:=ZaE (by omega) hpR
 have hcp:(0,t)∉pL.1:=fun hm=>(hpL.1 _ hm).2.2 ⟨rfl,rfl⟩
 have hc9:t∉pL.2:=fun hm=>by have:=(hpL.2.2.1 t hm).2; omega
 have hc8:t∉Zjj t pR.2:=ZaI (t:=t) hpR
 have hax : ∀ e ∈ (ZiV L t etL dropt (pL, pR)).1,
   e=(0,t)∨e∈pL.1∨e∈Zjg t pR.1∨(etL=true∧e=(t,L)):=by
  intro e he; dsimp only [ZiV] at he
  cases etL
  ·
   simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_insert,
    Finset.mem_union] at he
   rcases he with rfl | hL | hR
   · exact Or.inl rfl
   · exact Or.inr (Or.inl hL)
   · exact Or.inr (Or.inr (Or.inl hR))
  ·
   simp only [↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at he
   rcases he with rfl | (hL | hR) | rfl
   · exact Or.inl rfl
   · exact Or.inr (Or.inl hL)
   · exact Or.inr (Or.inr (Or.inl hR))
   · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
 have haq : ∀ v ∈ (ZiV L t etL dropt (pL, pR)).2,
   v∈pL.2∨v∈Zjj t pR.2∨(dropt=true∧v=t):=by
  intro v hv; dsimp only [ZiV] at hv
  cases dropt
  ·
   simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union] at hv
   rcases hv with hL | hR
   · exact Or.inl hL
   · exact Or.inr (Or.inl hR)
  ·
   simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hv
   rcases hv with (hL | hR) | rfl
   · exact Or.inl hL
   · exact Or.inr (Or.inl hR)
   · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
 refine ⟨Finset.mem_insert_self _ _,?_,?_,?_,?_,?_,?_,?_⟩
 ·
  intro e he he1
  rcases hax e he with rfl | heL | heR | ⟨_,rfl⟩
  · omega
  · exact (hpL.1 e heL).2.1
  · simp only [Zjg,Finset.mem_image] at heR; rcases heR with ⟨e0,_,rfl⟩; omega
  · omega
 · dsimp only [ZiV]; cases etL<;>simp [hco,hbR,show (t:ℕ)≠0 by omega]
 · dsimp only [ZiV]; cases dropt<;>simp [hc9,hc8]
 ·
  ext e; simp only [Finset.mem_filter]
  constructor
  ·
   rintro ⟨he, hle, hH⟩
   rcases hax e he with rfl | heL | heR | ⟨_,rfl⟩
   · exact absurd rfl hH
   · exact heL
   · simp only [Zjg, Finset.mem_image] at heR; rcases heR with ⟨e0,hI,rfl⟩; have ⟨h1,_,_⟩:=hpR.1 e0 hI; omega
   · omega
  ·
   intro heL
   refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ heL)),
    (hpL.1 e heL).2.1,fun h=>hcp (h ▸ heL)⟩
 ·
  ext e; simp only [Finset.mem_filter]
  constructor
  ·
   rintro ⟨he, hge, hH⟩
   rcases hax e he with rfl | heL | heR | ⟨_,rfl⟩
   · omega
   · have ⟨h1,h2,_⟩:=hpL.1 e heL; omega
   · exact heR
   · exact absurd rfl hH
  ·
   intro heR
   simp only [Zjg,Finset.mem_image] at heR
   rcases heR with ⟨e0,hI,rfl⟩
   have hm:(e0.1+t,e0.2+t)∈Zjg t pR.1:=Finset.mem_image.mpr ⟨e0,hI,rfl⟩
   refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
    by omega,fun h=>hbR (h ▸ hm)⟩
 ·
  ext v; simp only [Finset.mem_filter]
  constructor
  ·
   rintro ⟨hv, hY⟩
   rcases haq v hv with hvL | hvR | ⟨_,rfl⟩
   · exact hvL
   · simp only [Zjj, Finset.mem_image] at hvR; rcases hvR with ⟨v0,hP,rfl⟩; omega
   · omega
  · intro hvL; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hvL),(hpL.2.2.1 v hvL).2⟩
 ·
  ext v; simp only [Finset.mem_filter]
  constructor
  ·
   rintro ⟨hv, hgt⟩
   rcases haq v hv with hvL | hvR | ⟨_,rfl⟩
   · have ⟨_,h2⟩:=hpL.2.2.1 v hvL; omega
   · exact hvR
   · omega
  · intro hvR; simp only [Zjj,Finset.mem_image] at hvR; rcases hvR with ⟨v0,hP,rfl⟩; have hm:v0+t∈Zjj t pR.2:=Finset.mem_image.mpr ⟨v0,hP,rfl⟩; have ⟨h1,_⟩:=hpR.2.2.1 v0 hP; exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hm),by omega⟩
open Classical in
lemma Zag {L : ℕ} (hL : 3 <= L) (a b : Bool) (delta : ℤ) (c : ℕ)
  (Rd:Finset ℤ):
  (ZfI (L - 1) a false (delta - 1) c).card+
  (if b=false∧1<=c then (ZfI (L - 1) a true delta (c - 1)).card else 0)+
  ∑ t ∈ Finset.Icc 2 (L - 2),
   ∑ dL ∈ Rd, ∑ cL ∈ Finset.range (c + 1),
    ((if 1<=c∧cL<=c - 1 then
        (ZfI t a true dL cL).card *
         (ZfI (L - t) true b (delta - dL) (c - 1 - cL)).card
      else 0)+
     (ZfI t a false dL cL).card *
       (ZfI (L - t) false b (delta - dL - 1) (c - cL)).card+
     (if 1<=c∧cL<=c - 1 then
        (ZfI t a true dL cL).card *
         (ZfI (L - t) true b (delta - dL - 1) (c - 1 - cL)).card
      else 0)+
     (ZfI t a false dL cL).card *
       (ZfI (L - t) false b (delta - dL - 2) (c - cL)).card)<=
  (Zfu L a b true delta c).card:=by
 let End0:=(ZfI (L - 1) a false (delta - 1) c).image (ZiR L false)
 let End1:=if b=false∧1<=c then (ZfI (L - 1) a true delta (c - 1)).image (ZiR L true) else ∅
 let I := ((Finset.Icc 2 (L - 2) ×ˢ (Finset.univ : Finset Bool)) ×ˢ
   ((Finset.univ:Finset Bool)×ˢ (Rd×ˢ Finset.range (c+1))))
 let MidF:(ℕ×Bool)×(Bool×ℤ×ℕ) ->Finset (Finset (ℕ×ℕ)×Finset ℕ):=fun idx=>
  let t:=idx.1.1; let etL:=idx.1.2; let dropt:=idx.2.1
  let dL:=idx.2.2.1; let cL:=idx.2.2.2
  let dR:ℤ:=delta - dL - 1 - (if etL then 1 else 0)+(if dropt then 1 else 0)
  if dropt=true then
   if 1<=c∧cL<=c - 1 then
    (ZfI t a true dL cL ×ˢ ZfI (L - t) true b dR (c - 1 - cL)).image
      (ZiV L t etL true)
   else ∅
  else
   (ZfI t a false dL cL ×ˢ ZfI (L - t) false b dR (c - cL)).image
    (ZiV L t etL false)
 have hfF:End0⊆Zfu L a b true delta c:=by intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq; exact Zgm hL (by simp) (by simp) (by simp) hp
 have hfE:End1⊆Zfu L a b true delta c:=by
  intro q hq; dsimp only [End1] at hq; split_ifs at hq with hak
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact Zgm hL (fun _=>⟨hak.1,rfl⟩) (by simp) (by simp; omega) hp
  · simp at hq
 have hga:∀ idx∈I,MidF idx⊆Zfu L a b true delta c:=by
  intro ⟨⟨t,etL⟩,⟨dropt,dL,cL⟩⟩ hidx q hq
  simp only [I, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, Finset.mem_range,
   true_and,and_true] at hidx
  rcases hidx with ⟨⟨ht1,ht2⟩,_,hcL⟩
  dsimp only [MidF] at hq
  cases dropt
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq; rcases hq with ⟨⟨pL,pR⟩,⟨hpL,hpR⟩,rfl⟩; exact ZfZ ht1 ht2 (by cases etL<;>simp<;>omega) (by simp; omega) hpL hpR
  ·
   simp only [↓reduceIte] at hq
   by_cases hak:1<=c∧cL<=c - 1
   · rw [if_pos hak] at hq; simp only [Finset.mem_image,Finset.mem_product] at hq; rcases hq with ⟨⟨pL,pR⟩,⟨hpL,hpR⟩,rfl⟩; exact ZfZ ht1 ht2 (by cases etL<;>simp<;>omega) (by simp; omega) hpL hpR
   · rw [if_neg hak] at hq; exact absurd hq (Finset.notMem_empty _)
 have hfA:(I:Set _).PairwiseDisjoint MidF:=by
  intro ⟨⟨t1,etL1⟩,⟨dr1,dL1,cL1⟩⟩ h1 ⟨⟨t2,etL2⟩,⟨dr2,dL2,cL2⟩⟩ h2 hH
  rw [Function.onFun,Finset.disjoint_left]
  intro q hq1 hq2
  simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
   Finset.mem_range,true_and,and_true] at h1 h2
  have get1 : ∃ pL1 pR1, pL1 ∈ ZfI t1 a dr1 dL1 cL1 ∧
    pR1 ∈ ZfI (L - t1) dr1 b (delta - dL1 - 1 - (if etL1 then 1 else 0) + (if dr1 then 1 else 0))
      (if dr1 then c - 1 - cL1 else c - cL1)∧
    ZiV L t1 etL1 dr1 (pL1,pR1)=q:=by
   dsimp only [MidF] at hq1; cases dr1
   · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq1; rcases hq1 with ⟨⟨pL1,pR1⟩,⟨hc7,hea⟩,rfl⟩; exact ⟨pL1,pR1,hc7,by simpa using hea,rfl⟩
   ·
    simp only [↓reduceIte] at hq1
    by_cases hc1:1<=c∧cL1<=c - 1
    · rw [if_pos hc1] at hq1; simp only [Finset.mem_image,Finset.mem_product] at hq1; rcases hq1 with ⟨⟨pL1,pR1⟩,⟨hc7,hea⟩,rfl⟩; exact ⟨pL1,pR1,hc7,by simpa using hea,rfl⟩
    · rw [if_neg hc1] at hq1; exact absurd hq1 (Finset.notMem_empty _)
  have get2 : ∃ pL2 pR2, pL2 ∈ ZfI t2 a dr2 dL2 cL2 ∧
    pR2 ∈ ZfI (L - t2) dr2 b (delta - dL2 - 1 - (if etL2 then 1 else 0) + (if dr2 then 1 else 0))
      (if dr2 then c - 1 - cL2 else c - cL2)∧
    ZiV L t2 etL2 dr2 (pL2,pR2)=q:=by
   dsimp only [MidF] at hq2; cases dr2
   · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq2; rcases hq2 with ⟨⟨pL2,pR2⟩,⟨hcZ,hd9⟩,rfl⟩; exact ⟨pL2,pR2,hcZ,by simpa using hd9,rfl⟩
   ·
    simp only [↓reduceIte] at hq2
    by_cases hc2:1<=c∧cL2<=c - 1
    · rw [if_pos hc2] at hq2; simp only [Finset.mem_image,Finset.mem_product] at hq2; rcases hq2 with ⟨⟨pL2,pR2⟩,⟨hcZ,hd9⟩,rfl⟩; exact ⟨pL2,pR2,hcZ,by simpa using hd9,rfl⟩
    · rw [if_neg hc2] at hq2; exact absurd hq2 (Finset.notMem_empty _)
  obtain ⟨pL1,pR1,hc7,hea,rfl⟩:=get1
  obtain ⟨pL2,pR2,hcZ,hd9,ho⟩:=get2
  have r1:=ZfY h1.1.1 h1.1.2 (etL:=etL1) hc7 hea
  have r2:=ZfY h2.1.1 h2.1.2 (etL:=etL2) hcZ hd9
  rw [ho] at r2
  have hil:t1=t2:=le_antisymm (r2.2.1 (0,t1) r1.1 rfl) (r1.2.1 (0,t2) r2.1 rfl)
  subst hil
  have hhF:etL1=etL2:=by have:=r1.2.2.1.symm.trans r2.2.2.1; cases etL1<;>cases etL2<;>simp_all
  have hhI:dr1=dr2:=by have:=r1.2.2.2.1.symm.trans r2.2.2.2.1; cases dr1<;>cases dr2<;>simp_all
  have hip:pL1.1=pL2.1:=r1.2.2.2.2.1.symm.trans r2.2.2.2.2.1
  have hgl:pL1.2=pL2.2:=r1.2.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.2.1
  have hhK:dL1=dL2:=by have h1d:=(ZbA.mp hc7).choose_spec.2.1; have h2d:=(ZbA.mp hcZ).choose_spec.2.1; rw [hip,hgl] at h1d; exact h1d.symm.trans h2d
  have hhP:cL1=cL2:=by have h1c:=(ZbA.mp hc7).choose_spec.2.2; have h2c:=(ZbA.mp hcZ).choose_spec.2.2; rw [hgl] at h1c; exact h1c.symm.trans h2c
  exact hH (by subst hhF hhI hhK hhP; rfl)
 have heu:Disjoint End0 End1:=by
  rw [Finset.disjoint_left]
  intro q h0 h1
  obtain ⟨p0,hp0,rfl⟩:=Finset.mem_image.mp h0
  dsimp only [End1] at h1; split_ifs at h1 with hc
  ·
   obtain ⟨p1, hp1, ho⟩ := Finset.mem_image.mp h1
   have hbA:L - 1∉p0.2:=fun hm=>by
    have:=(ZbA.mp hp0).choose_spec.1.2.2.1 _ hm; omega
   have hgm:L - 1∈(ZiR L true p1).2:=Finset.mem_insert_self _ _
   rw [ho] at hgm; exact hbA hgm
  · simp at h1
 have hdW:Disjoint (End0 ∪ End1) (I.biUnion MidF):=by
  rw [Finset.disjoint_left]
  intro q hE hM
  have h0L:(0,L - 1)∈q.1:=by
   rcases Finset.mem_union.mp hE with h0 | h1
   · obtain ⟨p0,_,rfl⟩:=Finset.mem_image.mp h0; exact Finset.mem_insert_self _ _
   ·
    dsimp only [End1] at h1; split_ifs at h1 with hc
    · obtain ⟨p1,_,rfl⟩:=Finset.mem_image.mp h1; exact Finset.mem_insert_self _ _
    · simp at h1
  obtain ⟨⟨⟨t,etL⟩,⟨dr,dL,cL⟩⟩,hidx,hq⟩:=Finset.mem_biUnion.mp hM
  simp only [I, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, Finset.mem_range,
   true_and,and_true] at hidx
  dsimp only [MidF] at hq
  have hle:L - 1<=t:=by
   cases dr
   · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_product] at hq; rcases hq with ⟨⟨pL,pR⟩,⟨hpL,hpR⟩,rfl⟩; exact (ZfY hidx.1.1 hidx.1.2 (etL:=etL) hpL hpR).2.1 (0,L - 1) h0L rfl
   ·
    simp only [↓reduceIte] at hq
    by_cases hc:1<=c∧cL<=c - 1
    · rw [if_pos hc] at hq; simp only [Finset.mem_image,Finset.mem_product] at hq; rcases hq with ⟨⟨pL,pR⟩,⟨hpL,hpR⟩,rfl⟩; exact (ZfY hidx.1.1 hidx.1.2 (etL:=etL) hpL hpR).2.1 (0,L - 1) h0L rfl
    · rw [if_neg hc] at hq; exact absurd hq (Finset.notMem_empty _)
  omega
 have hdV : ∀ (dropt b' : Bool) (d' : ℤ) (c' : ℕ),
   ((ZfI (L - 1) a b' d' c').image (ZiR L dropt)).card=
   (ZfI (L - 1) a b' d' c').card:=by
  intro dropt b' d' c'
  refine Finset.card_image_of_injOn fun p hp q hq ho=> ?_
  have hp':=(ZbA.mp hp).choose_spec.1
  have hq':=(ZbA.mp hq).choose_spec.1
  have h1:=congrArg Prod.fst ho; have h2:=congrArg Prod.snd ho
  dsimp only [ZiR] at h1 h2
  have hhr:(0,L - 1)∉p.1:=fun hm=>(hp'.1 _ hm).2.2 ⟨rfl,rfl⟩
  have hhq:(0,L - 1)∉q.1:=fun hm=>(hq'.1 _ hm).2.2 ⟨rfl,rfl⟩
  have hD:p.1=q.1:=by
   have:=congrArg (fun s:Finset (ℕ×ℕ)=>s.erase (0,L - 1)) h1
   simpa [Finset.erase_insert hhr,Finset.erase_insert hhq] using this
  have hV:p.2=q.2:=by
   cases dropt
   · simpa using h2
   ·
    have hhp : L - 1 ∉ p.2 := fun hm => by have := (hp'.2.2.1 _ hm).2; omega
    have hho:L - 1∉q.2:=fun hm=>by have:=(hq'.2.2.1 _ hm).2; omega
    have:=congrArg (fun s:Finset ℕ=>s.erase (L - 1)) h2
    simpa [Finset.erase_insert hhp,Finset.erase_insert hho] using this
  exact Prod.ext hD hV
 have hbT : ∀ (t : ℕ), 2 <= t -> t <= L - 2 ->
   ∀ (etL dropt:Bool) (dL dR:ℤ) (cL cR:ℕ),
   ((ZfI t a dropt dL cL ×ˢ ZfI (L - t) dropt b dR cR).image
    (ZiV L t etL dropt)).card=
   (ZfI t a dropt dL cL).card*(ZfI (L - t) dropt b dR cR).card:=by
  intro t ht1 ht2 etL dropt dL dR cL cR
  rw [<- Finset.card_product]
  refine Finset.card_image_of_injOn fun pq1 h1 pq2 h2 ho=> ?_
  rw [Finset.mem_coe,Finset.mem_product] at h1 h2
  have r1:=ZfY ht1 ht2 (etL:=etL) h1.1 h1.2
  have r2:=ZfY ht1 ht2 (etL:=etL) h2.1 h2.2
  rw [ho] at r1
  have hL1:pq1.1.1=pq2.1.1:=r1.2.2.2.2.1.symm.trans r2.2.2.2.2.1
  have hR1:pq1.2.1=pq2.2.1:=ZbE t (r1.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.1)
  have hL2:pq1.1.2=pq2.1.2:=r1.2.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.2.1
  have hR2:pq1.2.2=pq2.2.2:=Zbj t (r1.2.2.2.2.2.2.2.symm.trans r2.2.2.2.2.2.2.2)
  exact Prod.ext (Prod.ext hL1 hL2) (Prod.ext hR1 hR2)
 have hcm:(End0 ∪ End1 ∪ I.biUnion MidF).card<=(Zfu L a b true delta c).card:=by
  refine Finset.card_le_card (Finset.union_subset (Finset.union_subset hfF hfE)
   (Finset.biUnion_subset.mpr hga))
 rw [Finset.card_union_of_disjoint hdW, Finset.card_union_of_disjoint heu,
   Finset.card_biUnion hfA] at hcm
 have hE0:End0.card=(ZfI (L - 1) a false (delta - 1) c).card:=hdV ..
 have hE1:End1.card=if b=false∧1<=c then (ZfI (L - 1) a true delta (c - 1)).card else 0:=by dsimp only [End1]; split_ifs<;>simp [hdV]
 have hf9 : ∑ idx ∈ I, (MidF idx).card =
   ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd, ∑ cL ∈ Finset.range (c + 1),
    ((if 1<=c∧cL<=c - 1 then
        (ZfI t a true dL cL).card *
         (ZfI (L - t) true b (delta - dL) (c - 1 - cL)).card
      else 0)+
     (ZfI t a false dL cL).card *
       (ZfI (L - t) false b (delta - dL - 1) (c - cL)).card+
     (if 1<=c∧cL<=c - 1 then
        (ZfI t a true dL cL).card *
         (ZfI (L - t) true b (delta - dL - 1) (c - 1 - cL)).card
      else 0)+
     (ZfI t a false dL cL).card *
       (ZfI (L - t) false b (delta - dL - 2) (c - cL)).card):=by
  simp only [I,Finset.sum_product]
  refine Finset.sum_congr rfl fun t ht=> ?_
  rw [Finset.mem_Icc] at ht
  rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  rw [<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dL _=> ?_
  rw [<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun cL _=> ?_
  dsimp only [MidF]
  simp only [↓reduceIte,Bool.false_eq_true,sub_zero,add_zero]
  rw [hbT t ht.1 ht.2 false false,hbT t ht.1 ht.2 true false]
  have h1:(if 1<=c∧cL<=c - 1 then
    (ZfI t a true dL cL ×ˢ
      ZfI (L - t) true b (delta - dL - 1+1) (c - 1 - cL)).image
      (ZiV L t false true) else ∅).card=
    if 1<=c∧cL<=c - 1 then
      (ZfI t a true dL cL).card *
        (ZfI (L - t) true b (delta - dL) (c - 1 - cL)).card else 0:=by
   split_ifs<;>simp [hbT t ht.1 ht.2,show delta - dL - 1+1=delta - dL by omega]
  have h2:(if 1<=c∧cL<=c - 1 then
    (ZfI t a true dL cL ×ˢ
      ZfI (L - t) true b (delta - dL - 1 - 1+1) (c - 1 - cL)).image
      (ZiV L t true true) else ∅).card=
    if 1<=c∧cL<=c - 1 then
      (ZfI t a true dL cL).card *
        (ZfI (L - t) true b (delta - dL - 1) (c - 1 - cL)).card else 0:=by
   split_ifs<;>simp [hbT t ht.1 ht.2,show delta - dL - 1 - 1+1=delta - dL - 1 by omega]
  have h3:delta - dL - 1 - 1=delta - dL - 2:=by omega
  rw [h1,h2,h3]; ring
 rw [hE0,hE1,hf9] at hcm
 exact hcm
noncomputable def Zfy (L : ℕ) (a b hl : Bool) (delta : ℤ) :
  Finset (Finset (ℕ×ℕ)×Finset ℕ):=by
 classical
 exact (Finset.range (L+1)).biUnion fun c=>Zfu L a b hl delta c
lemma ZaM (L : ℕ) (a b hl : Bool) (delta : ℤ) :
  (Zfy L a b hl delta).card =
   ∑ c∈Finset.range (L+1),(Zfu L a b hl delta c).card:=by
 classical
 refine Finset.card_biUnion ?_
 intro c1 _ c2 _ hH
 rw [Function.onFun,Finset.disjoint_left]
 intro p h1 h2
 have hc1:=(Zbp.mp h1).2.2
 have hc2:=(Zbp.mp h2).2.2
 exact hH (hc1.symm.trans hc2)
lemma Zx {L : ℕ} {a b hl : Bool} {delta : ℤ} {c : ℕ}
  (hc:L / 2<c):Zfu L a b hl delta c=∅:=by
 rw [Finset.eq_empty_iff_forall_notMem]
 intro p hp
 have ⟨h1,_,h3⟩:=Zbp.mp hp
 have:=ZI h1
 omega
lemma ZU {L N : ℕ} (hN : L / 2 <= N) (a b hl : Bool) (delta : ℤ) :
  (Zfy L a b hl delta).card =
   ∑ c∈Finset.range (N+1),(Zfu L a b hl delta c).card:=by
 rw [ZaM]
 have h1 : ∀ M, L / 2 <= M ->
   ∑ c∈Finset.range (M+1),(Zfu L a b hl delta c).card=
   ∑ c∈Finset.range (L / 2+1),(Zfu L a b hl delta c).card:=by
  intro M hM
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro c _ hbI
  rw [Finset.mem_range] at hbI
  rw [Zx (by omega),Finset.card_empty]
 rw [h1 L (Nat.div_le_self L 2),h1 N hN]
noncomputable def Zdg (L : ℕ) (a b : Bool) (delta : ℤ) :
  Finset (Finset (ℕ×ℕ)×Finset ℕ):=by
 classical
 exact Zfy L a b false delta ∪ Zfy L a b true delta
lemma Zal (L : ℕ) (a b : Bool) (delta : ℤ) :
  (Zdg L a b delta).card =
   (Zfy L a b false delta).card+(Zfy L a b true delta).card:=by
 classical
 refine Finset.card_union_of_disjoint ?_
 rw [Finset.disjoint_left]
 intro p h0 h1
 obtain ⟨c0,_,hc0⟩:=Finset.mem_biUnion.mp h0
 obtain ⟨c1,_,hc1⟩:=Finset.mem_biUnion.mp h1
 have hp0:=(Zbp.mp hc0).1.2.2.2.2.2.2.2
 have hp1:=(Zbp.mp hc1).1.2.2.2.2.2.2.2
 exact Bool.noConfusion (hp0.mpr (hp1.mp rfl))
lemma Zy (L : ℕ) (a b : Bool) (delta : ℤ) :
  (Zdg L a b delta).card =
   ∑ c∈Finset.range (L+1),(ZfI L a b delta c).card:=by
 rw [Zal,ZaM,ZaM,<- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun c _=>(ZaX L a b delta c).symm
lemma ZaQ (a b:Bool):1<=(Zfy 2 a b false 0).card:=by rw [ZaM,Finset.sum_range_succ']; have:=Zbe 2 a b; omega
lemma Zaj {L : ℕ} (hL : 3 <= L) (a b : Bool) (delta : ℤ) :
  (Zdg (L - 1) false b delta).card+
  (if a=false then (Zfy (L - 1) true b true (delta+1)).card else 0)+
  (Zdg (L - 1) false b (delta - 1)).card+
  (if a=false then (Zdg (L - 1) true b delta).card else 0)<=
  (Zfy L a b false delta).card:=by
 rw [ZaM L]
 have hat:=Finset.sum_le_sum fun c (_:c∈Finset.range (L+1))=> Zac hL a b delta c
 have hdn : ∀ (a' h0' : Bool) (d' : ℤ),
   ∑ c ∈ Finset.range (L + 1),
    (if a=false∧1<=c then (Zfu (L - 1) a' b h0' d' (c - 1)).card else 0)=
   if a=false then (Zfy (L - 1) a' b h0' d').card else 0:=by
  intro a' h0' d'
  cases a
  ·
   simp only [↓reduceIte, true_and]
   rw [Finset.sum_range_succ']
   simp only [show ¬(1 <= 0) by omega, ↓reduceIte, add_zero, Nat.succ_le_succ_iff,
    Nat.zero_le,Nat.add_sub_cancel]
   rw [show L=L - 1+1 by omega]
   exact (ZaM (L - 1) a' b h0' d').symm
  · simp
 have hdo : ∀ (a' h0' : Bool) (d' : ℤ),
   ∑ c∈Finset.range (L+1),(Zfu (L - 1) a' b h0' d' c).card=
   (Zfy (L - 1) a' b h0' d').card:=by
  intro a' h0' d'
  exact (ZU (L:=L - 1) (N:=L) (by omega) a' b h0' d').symm
 simp only [Finset.sum_add_distrib] at hat
 have hiC : ∑ c ∈ Finset.range (L + 1),
   (if a=false∧1<=c then
    (Zfu (L - 1) true b false delta (c - 1)).card+
    (Zfu (L - 1) true b true delta (c - 1)).card else 0)=
   if a=false then (Zdg (L - 1) true b delta).card else 0:=by
  have hd4:∀ c,(if a=false∧1<=c then
    (Zfu (L - 1) true b false delta (c - 1)).card+
    (Zfu (L - 1) true b true delta (c - 1)).card else 0)=
    (if a=false∧1<=c then (Zfu (L - 1) true b false delta (c - 1)).card else 0)+
    (if a=false∧1<=c then (Zfu (L - 1) true b true delta (c - 1)).card else 0):=by
   intro c; split_ifs<;>omega
  simp_rw [hd4,Finset.sum_add_distrib,hdn]
  cases a<;>simp [Zal]
 rw [hdo,hdo,hdn,hdo,hdo,hiC] at hat
 simp only [Zal] at hat ⊢
 omega
lemma Zfd {L t : ℕ} (ht : t <= L) (f g : ℕ -> ℕ)
  (hf:∀ c,t / 2<c ->f c=0) (hg:∀ c,(L - t) / 2<c ->g c=0):
  ∑ c ∈ Finset.range (L + 1), ∑ cL ∈ Finset.range (c + 1), f cL * g (c - cL) =
   (∑ cL∈Finset.range (t+1),f cL)*(∑ cR∈Finset.range (L - t+1),g cR):=by
 rw [Finset.sum_mul_sum,Finset.sum_sigma',Finset.sum_sigma']
 refine (Finset.sum_bij_ne_zero (fun x _ _=>⟨x.2,x.1 - x.2⟩) ?_ ?_ ?_ ?_).symm.symm
 ·
  intro x hx hH
  simp only [Finset.mem_sigma,Finset.mem_range] at hx ⊢
  have h1:x.2<=t / 2:=by by_contra hgt; push Not at hgt; rw [hf _ hgt,zero_mul] at hH; exact hH rfl
  have h2:x.1 - x.2<=(L - t) / 2:=by by_contra hgt; push Not at hgt; rw [hg _ hgt,mul_zero] at hH; exact hH rfl
  omega
 ·
  intro x1 hx1 _ x2 hx2 _ ho
  simp only [Finset.mem_sigma,Finset.mem_range] at hx1 hx2
  have h1:x1.2=x2.2:=congrArg Sigma.fst ho
  have h2:x1.1 - x1.2=x2.1 - x2.2:=by simpa using congrArg Sigma.snd ho
  exact Sigma.ext (by omega) (by simp [h1])
 ·
  intro y hy hH
  simp only [Finset.mem_sigma,Finset.mem_range] at hy
  have h1:y.1<=t / 2:=by by_contra hgt; push Not at hgt; rw [hf _ hgt,zero_mul] at hH; exact hH rfl
  have h2:y.2<=(L - t) / 2:=by by_contra hgt; push Not at hgt; rw [hg _ hgt,mul_zero] at hH; exact hH rfl
  refine ⟨⟨y.1+y.2,y.1⟩,?_,?_,?_⟩
  · simp only [Finset.mem_sigma,Finset.mem_range]; omega
  · simpa using hH
  · exact Sigma.ext rfl (by simp)
 · intro x _ _; rfl
lemma Zap {L t : ℕ} (ht1 : 2 <= t) (ht2 : t <= L - 2) (f g : ℕ -> ℕ)
  (hf:∀ c,t / 2<c ->f c=0) (hg:∀ c,(L - t) / 2<c ->g c=0):
  ∑ c ∈ Finset.range (L + 1), ∑ cL ∈ Finset.range (c + 1),
   (if 1<=c∧cL<=c - 1 then f cL*g (c - 1 - cL) else 0)=
   (∑ cL∈Finset.range (t+1),f cL)*(∑ cR∈Finset.range (L - t+1),g cR):=by
 rw [Finset.sum_range_succ']
 have h0:∑ cL∈Finset.range 1,(if 1<=0∧cL<=0 - 1 then f cL*g (0 - 1 - cL) else 0)=0:=by simp
 rw [h0,add_zero]
 have hhD : ∀ c ∈ Finset.range L,
   ∑ cL ∈ Finset.range (c + 1 + 1),
    (if 1<=c+1∧cL<=c+1 - 1 then f cL*g (c+1 - 1 - cL) else 0)=
   ∑ cL∈Finset.range (c+1),f cL*g (c - cL):=by
  intro c _
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel,show ¬(1<=c+1∧c+1<=c) by omega,↓reduceIte,add_zero]
  refine Finset.sum_congr rfl fun cL hcL=> ?_
  rw [Finset.mem_range] at hcL
  rw [if_pos (by omega)]
 rw [Finset.sum_congr rfl hhD]
 have hg2:∑ cL∈Finset.range (L+1),f cL*g (L - cL)=0:=by
  refine Finset.sum_eq_zero fun cL _=> ?_
  by_cases h1:t / 2<cL
  · rw [hf _ h1,zero_mul]
  · rw [hg _ (by omega),mul_zero]
 have hhS:=Zfd (L:=L) (t:=t) (by omega) f g hf hg
 rw [Finset.sum_range_succ,hg2,add_zero] at hhS
 exact hhS
lemma Zaf {L : ℕ} (hL : 3 <= L) (a b : Bool) (delta : ℤ) (Rd : Finset ℤ) :
  (Zdg (L - 1) a false (delta - 1)).card+
  (if b=false then (Zdg (L - 1) a true delta).card else 0)+
  ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd,
   ((Zdg t a true dL).card * (Zdg (L - t) true b (delta - dL)).card +
    (Zdg t a false dL).card*(Zdg (L - t) false b (delta - dL - 1)).card+
    (Zdg t a true dL).card*(Zdg (L - t) true b (delta - dL - 1)).card+
    (Zdg t a false dL).card*(Zdg (L - t) false b (delta - dL - 2)).card)<=
  (Zfy L a b true delta).card:=by
 rw [ZaM]
 have hat:=Finset.sum_le_sum fun c (_:c∈Finset.range (L+1))=> Zag hL a b delta c Rd
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hat
 have hE0 : ∑ c ∈ Finset.range (L + 1), (ZfI (L - 1) a false (delta - 1) c).card =
   (Zdg (L - 1) a false (delta - 1)).card:=by
  simp_rw [ZaX,Finset.sum_add_distrib]
  rw [<- ZU (L := L - 1) (N := L) (by omega),
     <- ZU (L:=L - 1) (N:=L) (by omega),Zal]
 have hE1 : ∑ c ∈ Finset.range (L + 1),
   (if b=false∧1<=c then (ZfI (L - 1) a true delta (c - 1)).card else 0)=
   if b=false then (Zdg (L - 1) a true delta).card else 0:=by
  cases b
  ·
   simp only [↓reduceIte, true_and]
   rw [Finset.sum_range_succ']
   simp only [show ¬(1 <= 0) by omega, ↓reduceIte, add_zero, Nat.succ_le_succ_iff,
     Nat.zero_le,Nat.add_sub_cancel]
   rw [show L=L - 1+1 by omega]
   exact (Zy (L - 1) a true delta).symm
  · simp
 have hgb : ∑ c ∈ Finset.range (L + 1), ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd,
   ∑ cL ∈ Finset.range (c + 1),
     ((if 1<=c∧cL<=c - 1 then
         (ZfI t a true dL cL).card *
          (ZfI (L - t) true b (delta - dL) (c - 1 - cL)).card
       else 0)+
      (ZfI t a false dL cL).card *
        (ZfI (L - t) false b (delta - dL - 1) (c - cL)).card+
      (if 1<=c∧cL<=c - 1 then
         (ZfI t a true dL cL).card *
          (ZfI (L - t) true b (delta - dL - 1) (c - 1 - cL)).card
       else 0)+
      (ZfI t a false dL cL).card *
        (ZfI (L - t) false b (delta - dL - 2) (c - cL)).card)=
   ∑ t ∈ Finset.Icc 2 (L - 2), ∑ dL ∈ Rd,
     ((Zdg t a true dL).card * (Zdg (L - t) true b (delta - dL)).card +
      (Zdg t a false dL).card*(Zdg (L - t) false b (delta - dL - 1)).card+
      (Zdg t a true dL).card*(Zdg (L - t) true b (delta - dL - 1)).card+
      (Zdg t a false dL).card*(Zdg (L - t) false b (delta - dL - 2)).card):=by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht=> ?_
  rw [Finset.mem_Icc] at ht
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dL _=> ?_
  simp only [Finset.sum_add_distrib]
  have hcl : ∀ (L' : ℕ) (a' b' : Bool) (d' : ℤ) (c' : ℕ), L' / 2 < c' ->
     (ZfI L' a' b' d' c').card=0:=by
   intro L' a' b' d' c' hc'
   rw [ZaX,Zx hc',Zx hc']
   simp
  rw [Zap ht.1 ht.2 _ _ (hcl t a true dL) (hcl (L - t) true b (delta - dL)),
     Zfd (by omega) _ _ (hcl t a false dL) (hcl (L - t) false b (delta - dL - 1)),
     Zap ht.1 ht.2 _ _ (hcl t a true dL) (hcl (L - t) true b (delta - dL - 1)),
     Zfd (by omega) _ _ (hcl t a false dL) (hcl (L - t) false b (delta - dL - 2))]
  simp only [Zy]
 rw [hE0,hE1,hgb] at hat
 exact hat
open Classical in
noncomputable def Zdi (k m cmax : ℕ) :
  Finset (Finset (Fin k×Fin k)×Finset (Fin k)):=
 Finset.univ.filter fun p=>
  Zgk k p.1 (Finset.univ \ p.2)∧
  k+p.1.card+p.2.card=2*(k - 2)+3+m∧
  k - cmax<=p.2.card
open Classical in
lemma Zc {n m cmax r : ℕ}
  (hn:3<=n) (h1:1<=m) (h2:m<=n)
  (haX:3<n+2 - cmax) (hbO:0< r)
  (hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3))
  (hbE:2*r*(n+2)*ZiW (n - m) (m - 1)<=(Zdi (n+2) m cmax).card):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 let k:=n+2
 have hk3:3<=k:=by omega
 have hk5:5<=k:=by omega
 let X:=Zdi k m cmax
 have hdz:∀ p∈X,Zfq k p.1:=fun p hp=>(Finset.mem_filter.mp hp).2.1.1
 let F:{p // p∈X} ->SimpleGraph (Fin (k+1)):=fun x=> ZiD k hk3 x.1.1 (hdz x.1 x.2).1 x.1.2
 have hdO:∀ x,HasPlaneDrawing (F x):=fun x=> ZJ k hk3 x.1.1 (hdz x.1 x.2) x.1.2
 have h3c:∀ x,ThreeConnected (F x):=fun x=>by
  have hdg:=(Finset.mem_filter.mp x.2).2.1
  have hiT:Finset.univ \ (Finset.univ \ x.1.2)=x.1.2:=by ext v; simp
  have h:=Zg hk5 x.1.1 (Finset.univ \ x.1.2) hdg
  simpa [F,hiT] using h
 have hcO:∀ x,(F x).edgeSet.ncard=2*n+3+m:=fun x=>by
  have hU:=ZQ hk3 x.1.1 (hdz x.1 x.2).1 x.1.2
  have hZ:=(Finset.mem_filter.mp x.2).2.2.1
  have hap:k - 2=n:=by omega
  rw [hap] at hZ
  exact hU.trans hZ
 have hK : ∀ x : {p // p ∈ X},
   (Finset.univ.filter fun y:{p // p∈X}=>Nonempty (F x ≃g F y)).card<=2*r*k:=by
  intro x
  exact Zo (e := 2 * n + 3 + m) (r := r) (dmin := k - cmax)
   hk3 X hdz (fun p hp=>h3c ⟨p,hp⟩) (fun p hp=>hcO ⟨p,hp⟩)
   (fun p hp=>(Finset.mem_filter.mp hp).2.2.2) haX hr x
 have hhO : 2 * r * k * Fintype.card {p : DyckWord // p.semilength = n ∧ returnCount p = m} <=
   Fintype.card {p // p∈X}:=by
  rw [Fintype.card_coe]
  have hiG:=Zk m n h1 h2
  exact le_trans (Nat.mul_le_mul_left _ hiG) hbE
 exact Za F hdO h3c hcO (2 * r * k)
  (by positivity) hK hhO
def ZgS {k:ℕ} (hk:0<k) (D:Finset (ℕ×ℕ)):Finset (Fin k×Fin k):= D.image fun e=>(⟨e.1%k,Nat.mod_lt _ hk⟩,⟨e.2%k,Nat.mod_lt _ hk⟩)
def Zhf {k:ℕ} (hk:0<k) (S:Finset ℕ):Finset (Fin k):= S.image fun v=>⟨v%k,Nat.mod_lt _ hk⟩
lemma Zcq {k : ℕ} (hk : 0 < k) {D : Finset (ℕ × ℕ)}
  (hD:∀ e∈D,e.1<k∧e.2<k):(ZgS hk D).card=D.card:=by
 refine Finset.card_image_of_injOn fun e1 he1 e2 he2 ho=> ?_
 have h1:=hD e1 he1; have h2:=hD e2 he2
 simp only [Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2,
  Nat.mod_eq_of_lt h2.1,Nat.mod_eq_of_lt h2.2] at ho
 exact Prod.ext ho.1 ho.2
lemma Zcb {k : ℕ} (hk : 0 < k) {S : Finset ℕ}
  (hS:∀ v∈S,v<k):(Zhf hk S).card=S.card:=by
 refine Finset.card_image_of_injOn fun v1 hv1 v2 hv2 ho=> ?_
 have h1:=hS v1 hv1; have h2:=hS v2 hv2
 simp only [Fin.ext_iff,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at ho
 exact ho
lemma ZM {k : ℕ} (hk : 5 <= k) {a b h0 : Bool}
  {D:Finset (ℕ×ℕ)} {S:Finset ℕ} (hp:Zga (k - 1) a b h0 D S):
  Zgk k (ZgS (by omega) D) (Zhf (by omega) S):=by
 have hF:0<k:=by omega
 have hcJ:∀ e∈D,e.1<k∧e.2<k:=fun e he=>by have:=hp.1 e he; omega
 have hcI:∀ v∈S,v<k:=fun v hv=>by have:=hp.2.2.1 v hv; omega
 refine ⟨⟨?_,?_⟩,?_,?_⟩
 ·
  intro e he
  simp only [ZgS,Finset.mem_image] at he
  rcases he with ⟨e0,hI,rfl⟩
  have ⟨h1,h2,h3⟩:=hp.1 e0 hI
  refine ⟨?_, ?_⟩ <;> dsimp only [ZiU] <;>
   rw [Nat.mod_eq_of_lt (by omega:e0.1<k),Nat.mod_eq_of_lt (by omega:e0.2<k)]<;>omega
 ·
  intro e1 he1 e2 he2 ham
  simp only [ZgS,Finset.mem_image] at he1 he2
  rcases he1 with ⟨e1',ha6,rfl⟩
  rcases he2 with ⟨e2',ha5,rfl⟩
  have h1:=hcJ e1' ha6; have h2:=hcJ e2' ha5
  dsimp only [ZiK] at ham
  simp only [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2,
   Nat.mod_eq_of_lt h2.1,Nat.mod_eq_of_lt h2.2] at ham
  rcases ham with hc | hc
  · exact hp.2.1 e1' ha6 e2' ha5 hc
  · exact hp.2.1 e2' ha5 e1' ha6 hc
 ·
  intro u hu v hv hav
  simp only [Zhf,Finset.mem_image] at hu hv
  rcases hu with ⟨u0,hu0,rfl⟩
  rcases hv with ⟨v0,hP,rfl⟩
  have hhb:=hp.2.2.1 u0 hu0; have hg9:=hp.2.2.1 v0 hP
  have hdc:=hp.2.2.2.1 u0 hu0 v0 hP
  have hda:=hp.2.2.2.1 v0 hP u0 hu0
  rcases hav with h1 | h2
  ·
   dsimp only at h1
   rw [Nat.mod_eq_of_lt (show u0 < k by omega), Nat.mod_eq_of_lt (show v0 < k by omega),
    Nat.mod_eq_of_lt (show u0+1<k by omega)] at h1
   omega
  ·
   dsimp only at h2
   rw [Nat.mod_eq_of_lt (show u0 < k by omega), Nat.mod_eq_of_lt (show v0 < k by omega),
    Nat.mod_eq_of_lt (show v0+1<k by omega)] at h2
   omega
 ·
  intro v hv
  simp only [Zhf,Finset.mem_image] at hv
  rcases hv with ⟨v0,hP,rfl⟩
  obtain ⟨e0,hI,ha4⟩:=hp.2.2.2.2.2.2.1 v0 hP
  have hag:(⟨e0.1%k,Nat.mod_lt _ hF⟩,⟨e0.2%k,Nat.mod_lt _ hF⟩)∈ZgS hF D:= Finset.mem_image.mpr ⟨e0,hI,rfl⟩
  rcases ha4 with rfl | rfl
  · exact ⟨⟨e0.2%k,Nat.mod_lt _ hF⟩,Or.inl hag⟩
  · exact ⟨⟨e0.1%k,Nat.mod_lt _ hF⟩,Or.inr hag⟩
def Zjn (L:ℕ) (D:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):= D.image fun e=>(L - e.2,L - e.1)
def Zjo (L:ℕ) (S:Finset ℕ):Finset ℕ:= S.image fun v=>L - v
lemma Zif {L : ℕ} {D : Finset (ℕ × ℕ)} (hD : ∀ e ∈ D, e.1 <= L ∧ e.2 <= L) :
  (Zjn L D).card=D.card:=by
 refine Finset.card_image_of_injOn fun e1 he1 e2 he2 ho=> ?_
 have h1:=hD e1 he1; have h2:=hD e2 he2
 simp only [Prod.mk.injEq] at ho
 exact Prod.ext (by omega) (by omega)
lemma Zid {L : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v <= L) :
  (Zjo L S).card=S.card:=by
 refine Finset.card_image_of_injOn fun v1 hv1 v2 hv2 ho=> ?_
 have h1:=hS v1 hv1; have h2:=hS v2 hv2
 omega
open Classical in
lemma Zp {k m cmax : ℕ} (hk : 5 <= k) (h1 : 1 <= m) :
  (∑ c∈Finset.range (cmax+1),(ZfI (k - 1) false false ((m:ℤ) - 1) c).card)+
  2*(∑ c∈Finset.range cmax,(Zfu (k - 1) true false true (m:ℤ) c).card)<=
  (Zdi k m cmax).card:=by
 have hF:0<k:=by omega
 let L:=k - 1
 let f0:Finset (ℕ×ℕ)×Finset ℕ ->Finset (Fin k×Fin k)×Finset (Fin k):=fun p=> (ZgS hF p.1,Finset.univ \ Zhf hF p.2)
 let f1:Finset (ℕ×ℕ)×Finset ℕ ->Finset (Fin k×Fin k)×Finset (Fin k):=fun p=> (ZgS hF p.1,Finset.univ \ insert ⟨0,hF⟩ (Zhf hF p.2))
 let f2:Finset (ℕ×ℕ)×Finset ℕ ->Finset (Fin k×Fin k)×Finset (Fin k):=fun p=> (ZgS hF (Zjn L p.1),Finset.univ \ insert ⟨L,by omega⟩ (Zhf hF (Zjo L p.2)))
 let B0:=((Finset.range (cmax+1)).biUnion fun c=>ZfI L false false ((m:ℤ) - 1) c).image f0
 let B1:=((Finset.range cmax).biUnion fun c=>Zfu L true false true (m:ℤ) c).image f1
 let B2:=((Finset.range cmax).biUnion fun c=>Zfu L true false true (m:ℤ) c).image f2
 have heT : ∀ {S1 S2 : Finset ℕ}, (∀ v ∈ S1, v < k) -> (∀ v ∈ S2, v < k) ->
   Zhf hF S1=Zhf hF S2 ->S1=S2:=by
  intro S1 S2 hS1 hS2 ho
  ext v; constructor<;>intro hv
  · have hm:(⟨v%k,Nat.mod_lt _ hF⟩:Fin k)∈Zhf hF S2:= ho ▸ Finset.mem_image.mpr ⟨v,hv,rfl⟩; simp only [Zhf,Finset.mem_image,Fin.ext_iff] at hm; rcases hm with ⟨v',hW,haD⟩; have hU:=hS1 v hv; have hZ:=hS2 v' hW; rw [Nat.mod_eq_of_lt hU,Nat.mod_eq_of_lt hZ] at haD; rwa [<- haD]
  · have hm:(⟨v%k,Nat.mod_lt _ hF⟩:Fin k)∈Zhf hF S1:= ho.symm ▸ Finset.mem_image.mpr ⟨v,hv,rfl⟩; simp only [Zhf,Finset.mem_image,Fin.ext_iff] at hm; rcases hm with ⟨v',hW,haD⟩; have hU:=hS2 v hv; have hZ:=hS1 v' hW; rw [Nat.mod_eq_of_lt hU,Nat.mod_eq_of_lt hZ] at haD; rwa [<- haD]
 have heU : ∀ {D1 D2 : Finset (ℕ × ℕ)}, (∀ e ∈ D1, e.1 < k ∧ e.2 < k) ->
   (∀ e∈D2,e.1<k∧e.2<k) ->ZgS hF D1=ZgS hF D2 ->D1=D2:=by
  intro D1 D2 hD1 hD2 ho
  ext ⟨u,v⟩; constructor<;>intro huv
  · have hm:(⟨u%k,Nat.mod_lt _ hF⟩,⟨v%k,Nat.mod_lt _ hF⟩)∈ZgS hF D2:= ho ▸ Finset.mem_image.mpr ⟨(u,v),huv,rfl⟩; simp only [ZgS,Finset.mem_image,Prod.mk.injEq,Fin.ext_iff] at hm; rcases hm with ⟨⟨u',v'⟩,h',hu,hv⟩; have hU:=hD1 (u,v) huv; have hZ:=hD2 (u',v') h'; dsimp only at hU hZ hu hv; rw [Nat.mod_eq_of_lt hU.1,Nat.mod_eq_of_lt hZ.1] at hu; rw [Nat.mod_eq_of_lt hU.2,Nat.mod_eq_of_lt hZ.2] at hv; rwa [<- hu,<- hv]
  · have hm:(⟨u%k,Nat.mod_lt _ hF⟩,⟨v%k,Nat.mod_lt _ hF⟩)∈ZgS hF D1:= ho.symm ▸ Finset.mem_image.mpr ⟨(u,v),huv,rfl⟩; simp only [ZgS,Finset.mem_image,Prod.mk.injEq,Fin.ext_iff] at hm; rcases hm with ⟨⟨u',v'⟩,h',hu,hv⟩; have hU:=hD2 (u,v) huv; have hZ:=hD1 (u',v') h'; dsimp only at hU hZ hu hv; rw [Nat.mod_eq_of_lt hU.1,Nat.mod_eq_of_lt hZ.1] at hu; rw [Nat.mod_eq_of_lt hU.2,Nat.mod_eq_of_lt hZ.2] at hv; rwa [<- hu,<- hv]
 have hcx:∀ {A B:Finset (Fin k)},Finset.univ \ A=Finset.univ \ B ->A=B:=by intro A B h; ext x; have:=Finset.ext_iff.mp h x; simp only [Finset.mem_sdiff,Finset.mem_univ,true_and] at this; tauto
 have hbA : ∀ {S : Finset ℕ}, (∀ v ∈ S, 1 <= v ∧ v < L) ->
   (⟨0,hF⟩:Fin k)∉Zhf hF S:=by
  intro S hS hm
  simp only [Zhf,Finset.mem_image,Fin.ext_iff] at hm
  rcases hm with ⟨v,hv,haD⟩
  have:=hS v hv; rw [Nat.mod_eq_of_lt (by omega)] at haD; omega
 have hdt : ∀ {S : Finset ℕ}, (∀ v ∈ S, 1 <= v ∧ v < L) ->
   (⟨L,by omega⟩:Fin k)∉Zhf hF S:=by
  intro S hS hm
  simp only [Zhf,Finset.mem_image,Fin.ext_iff] at hm
  rcases hm with ⟨v,hv,haD⟩
  have:=hS v hv; rw [Nat.mod_eq_of_lt (by omega)] at haD; omega
 have hg0:B0⊆Zdi k m cmax:=by
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨c,hc,hpc⟩:=Finset.mem_biUnion.mp hp
  rw [Finset.mem_range] at hc
  obtain ⟨h0,hO,heZ,hcc⟩:=ZbA.mp hpc
  have hcJ:∀ e∈p.1,e.1<k∧e.2<k:=fun e he=>by have:=hO.1 e he; omega
  have hcI:∀ v∈p.2,v<k:=fun v hv=>by have:=hO.2.2.1 v hv; omega
  have hde:Finset.univ \ (Finset.univ \ Zhf hF p.2)=Zhf hF p.2:=by ext x; simp
  have haF:(Finset.univ \ Zhf hF p.2).card=k - p.2.card:=by
   rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
     Zcb hF hcI]
  have han:=Zcq hF hcJ
  have hgx:p.2.card<=k:=by have:=ZI hO; omega
  rw [Zdi,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_,?_,?_⟩
  · dsimp only [f0]; rw [hde]; exact ZM hk hO
  · dsimp only [f0]; rw [han,haF]; omega
  · dsimp only [f0]; rw [haF]; omega
 have hgZ:B1⊆Zdi k m cmax:=by
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨c,hc,hpc⟩:=Finset.mem_biUnion.mp hp
  rw [Finset.mem_range] at hc
  obtain ⟨hO,heZ,hcc⟩:=Zbp.mp hpc
  have hcJ:∀ e∈p.1,e.1<k∧e.2<k:=fun e he=>by have:=hO.1 e he; omega
  have hcI:∀ v∈p.2,v<k:=fun v hv=>by have:=hO.2.2.1 v hv; omega
  have hiV:=hbA hO.2.2.1
  have hcg:=ZM hk hO
  have hdg:Zgk k (ZgS hF p.1) (insert ⟨0,hF⟩ (Zhf hF p.2)):=by
   refine ⟨hcg.1,?_,?_⟩
   ·
    intro u hu v hv hav
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu'<;>rcases hv with rfl | hW
    ·
     rcases hav with h | h <;>
       (dsimp only at h; rw [Nat.mod_eq_of_lt (show 0+1<k by omega)] at h; omega)
    ·
     simp only [Zhf, Finset.mem_image] at hW
     rcases hW with ⟨v0,hP,rfl⟩
     have hg9:=hO.2.2.1 v0 hP
     have ha0:=hO.2.2.2.2.1 rfl
     rcases hav with h | h
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show 0+1<k by omega),Nat.mod_eq_of_lt (show v0<k by omega)] at h
       exact ha0 ((show v0=1 by omega) ▸ hP)
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show v0<k by omega),Nat.mod_eq_of_lt (show v0+1<k by omega)] at h
       omega
    ·
     simp only [Zhf, Finset.mem_image] at hu'
     rcases hu' with ⟨u0,hu0,rfl⟩
     have hhb:=hO.2.2.1 u0 hu0
     have ha0:=hO.2.2.2.2.1 rfl
     rcases hav with h | h
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show u0<k by omega),Nat.mod_eq_of_lt (show u0+1<k by omega)] at h
       omega
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show 0+1<k by omega),Nat.mod_eq_of_lt (show u0<k by omega)] at h
       exact ha0 ((show u0=1 by omega) ▸ hu0)
    · exact hcg.2.1 u hu' v hW hav
   ·
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hW
    ·
     obtain ⟨e0, hI, hei⟩ := hO.2.2.2.2.2.2.2.mp rfl
     have hag:(⟨e0.1%k,Nat.mod_lt _ hF⟩,⟨e0.2%k,Nat.mod_lt _ hF⟩)∈ZgS hF p.1:= Finset.mem_image.mpr ⟨e0,hI,rfl⟩
     refine ⟨⟨e0.2%k,Nat.mod_lt _ hF⟩,Or.inl ?_⟩
     have hjK:(⟨0,hF⟩:Fin k)=⟨e0.1%k,Nat.mod_lt _ hF⟩:=Fin.ext (by simp [hei])
     rwa [hjK]
    · exact hcg.2.2 v hW
  have hde : Finset.univ \ (Finset.univ \ insert ⟨0, hF⟩ (Zhf hF p.2)) =
    insert ⟨0,hF⟩ (Zhf hF p.2):=by ext x; simp
  have haF:(Finset.univ \ insert ⟨0,hF⟩ (Zhf hF p.2)).card=k - (p.2.card+1):=by
   rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
     Finset.card_insert_of_notMem hiV,Zcb hF hcI]
  have han:=Zcq hF hcJ
  have hgx:p.2.card+1<=k:=by have:=ZI hO; omega
  rw [Zdi,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_,?_,?_⟩
  · dsimp only [f1]; rw [hde]; exact hdg
  · dsimp only [f1]; rw [han,haF]; omega
  · dsimp only [f1]; rw [haF]; omega
 have hgY:B2⊆Zdi k m cmax:=by
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨c,hc,hpc⟩:=Finset.mem_biUnion.mp hp
  rw [Finset.mem_range] at hc
  obtain ⟨hO,heZ,hcc⟩:=Zbp.mp hpc
  have heS : Zga L false true false (Zjn L p.1) (Zjo L p.2) ∨
    Zga L false true true (Zjn L p.1) (Zjo L p.2):=by
   have haB : (∀ e ∈ Zjn L p.1, e.1 + 2 <= e.2 ∧ e.2 <= L ∧ ¬(e.1 = 0 ∧ e.2 = L)) ∧
     (∀ e1∈Zjn L p.1,∀ e2∈Zjn L p.1,¬(e1.1<e2.1∧e2.1<e1.2∧e1.2<e2.2))∧
     (∀ v∈Zjo L p.2,1<=v∧v<L)∧
     (∀ u∈Zjo L p.2,∀ v∈Zjo L p.2,u+1≠v)∧
     (false=true ->1∉Zjo L p.2)∧
     (true=true ->L - 1∉Zjo L p.2)∧
     (∀ v∈Zjo L p.2,∃ e∈Zjn L p.1,e.1=v∨e.2=v):=by
    refine ⟨?_,?_,?_,?_,by simp,?_,?_⟩
    · intro e he; simp only [Zjn, Finset.mem_image] at he; rcases he with ⟨e0,hI,rfl⟩; have ⟨h1,h2,h3⟩:=hO.1 e0 hI; omega
    · intro e1 he1 e2 he2 ham; simp only [Zjn, Finset.mem_image] at he1 he2; rcases he1 with ⟨e1',ha6,rfl⟩; rcases he2 with ⟨e2',ha5,rfl⟩; have ⟨a1,a2,_⟩:=hO.1 e1' ha6; have ⟨b1,b2,_⟩:=hO.1 e2' ha5; exact hO.2.1 e2' ha5 e1' ha6 (by omega)
    · intro v hv; simp only [Zjo, Finset.mem_image] at hv; rcases hv with ⟨v0,hP,rfl⟩; have ⟨h1,h2⟩:=hO.2.2.1 v0 hP; omega
    · intro u hu v hv; simp only [Zjo, Finset.mem_image] at hu hv; rcases hu with ⟨u0,hu0,rfl⟩; rcases hv with ⟨v0,hP,rfl⟩; have ⟨a1,a2⟩:=hO.2.2.1 u0 hu0; have ⟨b1,b2⟩:=hO.2.2.1 v0 hP; have hH:=hO.2.2.2.1 v0 hP u0 hu0; omega
    · intro _ hm; simp only [Zjo, Finset.mem_image] at hm; rcases hm with ⟨v0,hP,heP⟩; have ⟨h1,h2⟩:=hO.2.2.1 v0 hP; have ha0:=hO.2.2.2.2.1 rfl; exact ha0 ((show v0=1 by omega) ▸ hP)
    ·
     intro v hv; simp only [Zjo, Finset.mem_image] at hv
     rcases hv with ⟨v0,hP,rfl⟩
     obtain ⟨e0,hI,ha4⟩:=hO.2.2.2.2.2.2.1 v0 hP
     refine ⟨(L - e0.2,L - e0.1),Finset.mem_image.mpr ⟨e0,hI,rfl⟩,?_⟩
     rcases ha4 with rfl | rfl
     · right; rfl
     · left; rfl
   by_cases hex:∃ e∈Zjn L p.1,e.1=0
   ·
    right; exact ⟨haB.1, haB.2.1, haB.2.2.1, haB.2.2.2.1, haB.2.2.2.2.1,
     haB.2.2.2.2.2.1,haB.2.2.2.2.2.2,by simp [hex]⟩
   ·
    left; exact ⟨haB.1, haB.2.1, haB.2.2.1, haB.2.2.2.1, haB.2.2.2.2.1,
     haB.2.2.2.2.2.1,haB.2.2.2.2.2.2,by simp [hex]⟩
  have hcg:Zgk k (ZgS hF (Zjn L p.1)) (Zhf hF (Zjo L p.2)):=by rcases heS with hr | hr<;>exact ZM hk hr
  have hcN:∀ v∈Zjo L p.2,1<=v∧v<L:=by rcases heS with hr | hr<;>exact hr.2.2.1
  have hiQ:=hdt hcN
  have hdg : Zgk k (ZgS hF (Zjn L p.1))
    (insert ⟨L,by omega⟩ (Zhf hF (Zjo L p.2))):=by
   refine ⟨hcg.1,?_,?_⟩
   ·
    intro u hu v hv hav
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu'<;>rcases hv with rfl | hW
    ·
     rcases hav with h | h <;>
       (dsimp only at h; rw [show (L+1)%k=0 by rw [show L+1=k by omega,Nat.mod_self]] at h; omega)
    ·
     simp only [Zhf, Finset.mem_image] at hW
     rcases hW with ⟨v0,hP,rfl⟩
     have hg9:=hcN v0 hP
     have hbw:L - 1∉Zjo L p.2:=by rcases heS with hr | hr<;>exact hr.2.2.2.2.2.1 rfl
     rcases hav with h | h
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show v0<k by omega),show (L+1)%k=0 by rw [show L+1=k by omega,Nat.mod_self]] at h
       omega
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show v0<k by omega),Nat.mod_eq_of_lt (show v0+1<k by omega)] at h
       exact hbw ((show v0=L - 1 by omega) ▸ hP)
    ·
     simp only [Zhf, Finset.mem_image] at hu'
     rcases hu' with ⟨u0,hu0,rfl⟩
     have hhb:=hcN u0 hu0
     have hbw:L - 1∉Zjo L p.2:=by rcases heS with hr | hr<;>exact hr.2.2.2.2.2.1 rfl
     rcases hav with h | h
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show u0<k by omega),Nat.mod_eq_of_lt (show u0+1<k by omega)] at h
       exact hbw ((show u0=L - 1 by omega) ▸ hu0)
     ·
       dsimp only at h
       rw [Nat.mod_eq_of_lt (show u0<k by omega),show (L+1)%k=0 by rw [show L+1=k by omega,Nat.mod_self]] at h
       omega
    · exact hcg.2.1 u hu' v hW hav
   ·
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hW
    ·
     obtain ⟨e0, hI, hei⟩ := hO.2.2.2.2.2.2.2.mp rfl
     have hiA:(L - e0.2,L - e0.1)∈Zjn L p.1:=Finset.mem_image.mpr ⟨e0,hI,rfl⟩
     have hag : (⟨(L - e0.2) % k, Nat.mod_lt _ hF⟩, ⟨(L - e0.1) % k, Nat.mod_lt _ hF⟩) ∈
        ZgS hF (Zjn L p.1):=Finset.mem_image.mpr ⟨(L - e0.2,L - e0.1),hiA,rfl⟩
     refine ⟨⟨(L - e0.2)%k,Nat.mod_lt _ hF⟩,Or.inr ?_⟩
     have hjJ:(⟨L,by omega⟩:Fin k)=⟨(L - e0.1)%k,Nat.mod_lt _ hF⟩:= Fin.ext (by simp [hei,Nat.mod_eq_of_lt (show L<k by omega)])
     rwa [hjJ]
    · exact hcg.2.2 v hW
  have hcJ:∀ e∈Zjn L p.1,e.1<k∧e.2<k:=fun e he=>by
   simp only [Zjn,Finset.mem_image] at he; rcases he with ⟨e0,hI,rfl⟩
   have:=hO.1 e0 hI; omega
  have hcI:∀ v∈Zjo L p.2,v<k:=fun v hv=>by have:=hcN v hv; omega
  have hde : Finset.univ \ (Finset.univ \ insert ⟨L, by omega⟩ (Zhf hF (Zjo L p.2))) =
    insert ⟨L,by omega⟩ (Zhf hF (Zjo L p.2)):=by ext x; simp
  have han:(ZgS hF (Zjn L p.1)).card=p.1.card:=by rw [Zcq hF hcJ,Zif (fun e he=>by have:=hO.1 e he; omega)]
  have haF : (Finset.univ \ insert ⟨L, by omega⟩ (Zhf hF (Zjo L p.2))).card =
    k - (p.2.card+1):=by
   rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
     Finset.card_insert_of_notMem hiQ,Zcb hF hcI,
     Zid (fun v hv=>by have:=hO.2.2.1 v hv; omega)]
  have hgx:p.2.card+1<=k:=by have:=ZI hO; omega
  rw [Zdi,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_,?_,?_⟩
  · dsimp only [f2]; rw [hde]; exact hdg
  · dsimp only [f2]; rw [han,haF]; omega
  · dsimp only [f2]; rw [haF]; omega
 have heM:∀ q∈B0,(⟨0,hF⟩:Fin k)∈q.2∧(⟨L,by omega⟩:Fin k)∈q.2:=by
  intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨c,_,hpc⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨_,hO,_,_⟩:=ZbA.mp hpc
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbA hO.2.2.1⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hdt hO.2.2.1⟩⟩
 have heK:∀ q∈B1,(⟨0,hF⟩:Fin k)∉q.2∧(⟨L,by omega⟩:Fin k)∈q.2:=by
  intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨c,_,hpc⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨hO,_,_⟩:=Zbp.mp hpc
  refine ⟨fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _),
   Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm=> ?_⟩⟩
  rw [Finset.mem_insert] at hm
  rcases hm with ho | hm'
  · have:=congrArg Fin.val ho; dsimp only at this; omega
  · exact hdt hO.2.2.1 hm'
 have heJ:∀ q∈B2,(⟨0,hF⟩:Fin k)∈q.2∧(⟨L,by omega⟩:Fin k)∉q.2:=by
  intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨c,_,hpc⟩:=Finset.mem_biUnion.mp hp
  obtain ⟨hO,_,_⟩:=Zbp.mp hpc
  have hhj:∀ v∈Zjo L p.2,1<=v∧v<L:=fun v hv=>by
   simp only [Zjo,Finset.mem_image] at hv; rcases hv with ⟨v0,hP,rfl⟩
   have:=hO.2.2.1 v0 hP; omega
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩,
   fun hm=>(Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)⟩
  rw [Finset.mem_insert] at hm
  rcases hm with ho | hm'
  · have:=congrArg Fin.val ho; dsimp only at this; omega
  · exact hbA hhj hm'
 have hgQ:Disjoint B0 B1:=Finset.disjoint_left.mpr fun q h0 h1=> (heK q h1).1 (heM q h0).1
 have hfY:Disjoint (B0 ∪ B1) B2:=Finset.disjoint_left.mpr fun q h01 h2=>by
  rcases Finset.mem_union.mp h01 with h0 | h1
  · exact (heJ q h2).2 (heM q h0).2
  · exact (heJ q h2).2 (heK q h1).2
 have hgg : B0.card = ∑ c ∈ Finset.range (cmax + 1),
   (ZfI L false false ((m:ℤ) - 1) c).card:=by
  rw [Finset.card_image_of_injOn,Finset.card_biUnion]
  · intro c1 _ c2 _ hH; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2; have hc1:=(ZbA.mp h1).choose_spec.2.2; have hc2:=(ZbA.mp h2).choose_spec.2.2; exact hH (hc1.symm.trans hc2)
  ·
   intro p1 hp1 p2 hp2 ho
   obtain ⟨_,_,hec⟩:=Finset.mem_biUnion.mp hp1
   obtain ⟨_,_,heb⟩:=Finset.mem_biUnion.mp hp2
   have hU:=(ZbA.mp hec).choose_spec.1
   have hZ:=(ZbA.mp heb).choose_spec.1
   have hD := heU (fun e he => by have := hU.1 e he; omega)
    (fun e he=>by have:=hZ.1 e he; omega) (congrArg Prod.fst ho)
   have hV := heT (fun v hv => by have := hU.2.2.1 v hv; omega)
    (fun v hv=>by have:=hZ.2.2.1 v hv; omega) (hcx (congrArg Prod.snd ho))
   exact Prod.ext hD hV
 have hgf : B1.card = ∑ c ∈ Finset.range cmax,
   (Zfu L true false true (m:ℤ) c).card:=by
  rw [Finset.card_image_of_injOn,Finset.card_biUnion]
  · intro c1 _ c2 _ hH; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2; exact hH ((Zbp.mp h1).2.2.symm.trans (Zbp.mp h2).2.2)
  ·
   intro p1 hp1 p2 hp2 ho
   obtain ⟨_,_,hec⟩:=Finset.mem_biUnion.mp hp1
   obtain ⟨_,_,heb⟩:=Finset.mem_biUnion.mp hp2
   have hU:=(Zbp.mp hec).1
   have hZ:=(Zbp.mp heb).1
   have hD := heU (fun e he => by have := hU.1 e he; omega)
    (fun e he=>by have:=hZ.1 e he; omega) (congrArg Prod.fst ho)
   have hV':=hcx (congrArg Prod.snd ho)
   have hVe:=congrArg (fun s:Finset (Fin k)=>s.erase ⟨0,hF⟩) hV'
   rw [Finset.erase_insert (hbA hU.2.2.1),Finset.erase_insert (hbA hZ.2.2.1)] at hVe
   have hV := heT (fun v hv => by have := hU.2.2.1 v hv; omega)
    (fun v hv=>by have:=hZ.2.2.1 v hv; omega) hVe
   exact Prod.ext hD hV
 have hgd : B2.card = ∑ c ∈ Finset.range cmax,
   (Zfu L true false true (m:ℤ) c).card:=by
  rw [Finset.card_image_of_injOn,Finset.card_biUnion]
  · intro c1 _ c2 _ hH; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2; exact hH ((Zbp.mp h1).2.2.symm.trans (Zbp.mp h2).2.2)
  ·
   intro p1 hp1 p2 hp2 ho
   obtain ⟨_,_,hec⟩:=Finset.mem_biUnion.mp hp1
   obtain ⟨_,_,heb⟩:=Finset.mem_biUnion.mp hp2
   have hU:=(Zbp.mp hec).1
   have hZ:=(Zbp.mp heb).1
   have hfG := heU
    (fun e he=>by simp only [Zjn,Finset.mem_image] at he; rcases he with ⟨e0,hI,rfl⟩; have:=hU.1 e0 hI; omega)
    (fun e he=>by simp only [Zjn,Finset.mem_image] at he; rcases he with ⟨e0,hI,rfl⟩; have:=hZ.1 e0 hI; omega)
    (congrArg Prod.fst ho)
   have heE:∀ v∈Zjo L p1.2,1<=v∧v<L:=fun v hv=>by
    simp only [Zjo,Finset.mem_image] at hv; rcases hv with ⟨v0,hP,rfl⟩; have:=hU.2.2.1 v0 hP; omega
   have heD:∀ v∈Zjo L p2.2,1<=v∧v<L:=fun v hv=>by
    simp only [Zjo,Finset.mem_image] at hv; rcases hv with ⟨v0,hP,rfl⟩; have:=hZ.2.2.1 v0 hP; omega
   have hV':=hcx (congrArg Prod.snd ho)
   have hVe:=congrArg (fun s:Finset (Fin k)=>s.erase ⟨L,by omega⟩) hV'
   rw [Finset.erase_insert (hdt heE),Finset.erase_insert (hdt heD)] at hVe
   have hfy := heT (fun v hv => by have := heE v hv; omega)
    (fun v hv=>by have:=heD v hv; omega) hVe
   have hD:p1.1=p2.1:=by
    ext ⟨u,v⟩; constructor<;>intro huv
    ·
     have hm : (L - v, L - u) ∈ Zjn L p2.1 := hfG ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
     simp only [Zjn,Finset.mem_image,Prod.mk.injEq] at hm
     rcases hm with ⟨⟨u',v'⟩,h',h1e,h2e⟩
     have a1:=hU.1 (u,v) huv; have a2:=hZ.1 (u',v') h'
     have:u'=u:=by omega
     have:v'=v:=by omega
     subst ‹u'=u› ‹v'=v›; exact h'
    ·
     have hm : (L - v, L - u) ∈ Zjn L p1.1 := hfG.symm ▸ Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
     simp only [Zjn,Finset.mem_image,Prod.mk.injEq] at hm
     rcases hm with ⟨⟨u',v'⟩,h',h1e,h2e⟩
     have a1:=hZ.1 (u,v) huv; have a2:=hU.1 (u',v') h'
     have:u'=u:=by omega
     have:v'=v:=by omega
     subst ‹u'=u› ‹v'=v›; exact h'
   have hV:p1.2=p2.2:=by
    ext v; constructor<;>intro hv
    ·
     have hm : L - v ∈ Zjo L p2.2 := hfy ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
     simp only [Zjo,Finset.mem_image] at hm
     rcases hm with ⟨v',hW,haD⟩
     have a1:=hU.2.2.1 v hv; have a2:=hZ.2.2.1 v' hW
     have:v'=v:=by omega
     rwa [<- this]
    ·
     have hm : L - v ∈ Zjo L p1.2 := hfy.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
     simp only [Zjo,Finset.mem_image] at hm
     rcases hm with ⟨v',hW,haD⟩
     have a1:=hZ.2.2.1 v hv; have a2:=hU.2.2.1 v' hW
     have:v'=v:=by omega
     rwa [<- this]
   exact Prod.ext hD hV
 have hcm:=Finset.card_le_card (Finset.union_subset (Finset.union_subset hg0 hgZ) hgY)
 rw [Finset.card_union_of_disjoint hfY, Finset.card_union_of_disjoint hgQ,
   hgg,hgf,hgd] at hcm
 dsimp only [L] at hcm
 omega
lemma Zq {k m : ℕ} (hk : 5 <= k) (h1 : 1 <= m) :
  (Zdg (k - 1) false false ((m:ℤ) - 1)).card<=
  (Zdi k m ((k - 1) / 2)).card:=by
 have h:=Zp (cmax:=(k - 1) / 2) hk h1
 have ho : ∑ c ∈ Finset.range ((k - 1) / 2 + 1),
   (ZfI (k - 1) false false ((m:ℤ) - 1) c).card=
   (Zdg (k - 1) false false ((m:ℤ) - 1)).card:=by
  simp_rw [ZaX,Finset.sum_add_distrib]
  rw [<- ZU (L := k - 1) (N := (k - 1) / 2) le_rfl,
    <- ZU (L:=k - 1) (N:=(k - 1) / 2) le_rfl,Zal]
 omega
lemma Zj {k m : ℕ} (hk : 5 <= k) (h1 : 1 <= m) :
  (Zdg (k - 1) false false ((m:ℤ) - 1)).card+
  2*(Zfy (k - 1) true false true (m:ℤ)).card<=
  (Zdi k m (k / 2)).card:=by
 have h:=Zp (cmax:=k / 2) hk h1
 have h0 : ∑ c ∈ Finset.range (k / 2 + 1),
   (ZfI (k - 1) false false ((m:ℤ) - 1) c).card=
   (Zdg (k - 1) false false ((m:ℤ) - 1)).card:=by
  simp_rw [ZaX,Finset.sum_add_distrib]
  rw [<- ZU (L := k - 1) (N := k / 2) (by omega),
    <- ZU (L:=k - 1) (N:=k / 2) (by omega),Zal]
 have hU : ∑ c ∈ Finset.range (k / 2),
   (Zfu (k - 1) true false true (m:ℤ) c).card=
   (Zfy (k - 1) true false true (m:ℤ)).card:=by
  rw [ZaM]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun c _ hbI=> ?_
  rw [Finset.mem_range] at hbI
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have ⟨hO,_,hcc⟩:=Zbp.mp hp
  have hle:p.2.card<=(Finset.range (k / 2 - 1)).card:=by
   refine Finset.card_le_card_of_injOn (fun v=>(v - 2) / 2) ?_ ?_
   ·
    intro v hv
    have ⟨hv1,hv2⟩:=hO.2.2.1 v hv
    have ha0:=hO.2.2.2.2.1 rfl
    have hlW:2<=v:=by by_contra hY; exact ha0 ((show v=1 by omega) ▸ hv)
    rw [Finset.mem_coe,Finset.mem_range]; dsimp only; omega
   ·
    intro u hu v hv ho
    have ⟨hu1,_⟩:=hO.2.2.1 u hu; have ⟨hv1,_⟩:=hO.2.2.1 v hv
    have ha0:=hO.2.2.2.2.1 rfl
    have hu2:2<=u:=by by_contra hY; exact ha0 ((show u=1 by omega) ▸ hu)
    have hv2:2<=v:=by by_contra hY; exact ha0 ((show v=1 by omega) ▸ hv)
    have hdc:=hO.2.2.2.1 u hu v hv; have hda:=hO.2.2.2.1 v hv u hu
    dsimp only at ho; omega
  simp only [Finset.card_range] at hle; omega
 omega
def ZfD (b:ℕ) (D:Finset (ℕ×ℕ)):Prop:=
 (∀ e∈D,e.1+2<=e.2∧e.2<=b+1∧¬(e.1=0∧e.2=b+1))∧
 (∀ e1∈D,∀ e2∈D,¬(e1.1<e2.1∧e2.1<e1.2∧e1.2<e2.2))∧
 D.card=b - 1
open Classical in
noncomputable def Zit (b:ℕ):Finset (Finset (ℕ×ℕ)):= (Finset.range (b+2)×ˢ Finset.range (b+2)).powerset.filter (ZfD b)
lemma ZeT {b : ℕ} {D : Finset (ℕ × ℕ)} :
  D∈Zit b↔ZfD b D:=by
 classical
 simp only [Zit,Finset.mem_filter,Finset.mem_powerset,and_iff_right_iff_imp]
 intro h e he
 have ⟨h1,h2,_⟩:=h.1 e he
 simp only [Finset.mem_product,Finset.mem_range]; omega
lemma ZaA (b:ℕ) (hb:b<=1):1<=(Zit b).card:=by
 have h1:ZfD b ∅:=
  ⟨fun _ h => absurd h (Finset.notMem_empty _),
   fun _ h=>absurd h (Finset.notMem_empty _),by simp; omega⟩
 exact Finset.one_le_card.mpr ⟨∅,ZeT.mpr h1⟩
def ZiH (m k:ℕ) (DL DR:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):=
 DL ∪ Zjg (k + 1) DR ∪
  (if 1<=k then {(0,k+1)} else ∅) ∪
  (if k< m then {(k+1,m+2)} else ∅)
open Classical in
lemma Zah (b:ℕ):catalan b<=(Zit b).card:=by
 induction b using Nat.strong_induction_on with
 | h b ih=>
  rcases lt_or_ge b 2 with hY | hge
  ·
   have h1 := ZaA b (by omega)
   interval_cases b<;>simpa using h1
  ·
   obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
   have hm1:1<=m:=by omega
   rw [catalan_succ',Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>catalan i*catalan j)]
   let F:ℕ ->Finset (Finset (ℕ×ℕ)):=fun k=> (Zit k×ˢ Zit (m - k)).image fun p=>ZiH m k p.1 p.2
   have hb5 : ∀ k ≤ m, ∀ DL ∈ Zit k, ∀ DR ∈ Zit (m - k),
     let D:=ZiH m k DL DR
     ZfD (m+1) D∧
     (k=0∨(0,k+1)∈D)∧(k=m∨(k+1,m+2)∈D)∧
     (∀ e∈D,e.1=0 ->e.2<=k+1)∧
     (∀ e∈D,e.2=m+2 ->k+1<=e.1)∧
     D.filter (fun e=>e.2<=k+1∧e≠(0,k+1))=DL∧
     D.filter (fun e=>k+1<=e.1∧e≠(k+1,m+2))=Zjg (k+1) DR:=by
    intro k hkm DL hDL DR hDR
    have hL:=ZeT.mp hDL
    have hR:=ZeT.mp hDR
    have hax : ∀ e ∈ ZiH m k DL DR,
      e∈DL∨e∈Zjg (k+1) DR∨(1<=k∧e=(0,k+1))∨(k< m∧e=(k+1,m+2)):=by
     intro e he; dsimp only [ZiH] at he
     simp only [Finset.mem_union] at he
     rcases he with ((h1 | h2) | h3) | h4
     · exact Or.inl h1
     · exact Or.inr (Or.inl h2)
     ·
      by_cases hk1 : 1 <= k
      · rw [if_pos hk1,Finset.mem_singleton] at h3; exact Or.inr (Or.inr (Or.inl ⟨hk1,h3⟩))
      · rw [if_neg hk1] at h3; exact absurd h3 (Finset.notMem_empty _)
     ·
      by_cases hcq : k < m
      · rw [if_pos hcq,Finset.mem_singleton] at h4; exact Or.inr (Or.inr (Or.inr ⟨hcq,h4⟩))
      · rw [if_neg hcq] at h4; exact absurd h4 (Finset.notMem_empty _)
    have hfl:(0,k+1)∉DL:=fun hm=>(hL.1 _ hm).2.2 ⟨rfl,rfl⟩
    have hht:(0,k+1)∉Zjg (k+1) DR:=by simp only [Zjg,Finset.mem_image,Prod.mk.injEq,not_exists,not_and]; intro e _ h _; omega
    have hhs:(k+1,m+2)∉DL:=fun hm=>by have:=(hL.1 _ hm).2.1; omega
    have hfk:(k+1,m+2)∉Zjg (k+1) DR:=by simp only [Zjg,Finset.mem_image,Prod.mk.injEq,not_exists,not_and]; intro e he h1 h2; exact (hR.1 e he).2.2 ⟨by omega,by omega⟩
    have hek:Disjoint DL (Zjg (k+1) DR):=by rw [Finset.disjoint_left]; intro e h1 h2; have ⟨_,hle,_⟩:=hL.1 e h1; simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,hI,rfl⟩; have ⟨h3,_,_⟩:=hR.1 e0 hI; omega
    have hej:Disjoint (DL ∪ Zjg (k+1) DR) (if 1<=k then {(0,k+1)} else ∅):=by by_cases hk1:1<=k<;>simp [hk1,hfl,hht]
    have hhJ : Disjoint (DL ∪ Zjg (k + 1) DR ∪ (if 1 <= k then {(0, k + 1)} else ∅))
      (if k< m then {(k+1,m+2)} else ∅):=by
     by_cases hcq : k < m <;> by_cases hk1 : 1 <= k <;>
      simp [hcq,hk1,hhs,hfk,show (0:ℕ)≠k+1 by omega]
    have hbE:(ZiH m k DL DR).card=m:=by
     dsimp only [ZiH]
     rw [Finset.card_union_of_disjoint hhJ, Finset.card_union_of_disjoint hej,
       Finset.card_union_of_disjoint hek,ZfX,hL.2.2,hR.2.2]
     by_cases hk1:1<=k<;>by_cases hcq:k< m<;>simp [hk1,hcq]<;>omega
    refine ⟨⟨?_,?_,by rw [hbE]; omega⟩,?_,?_,?_,?_,?_,?_⟩
    ·
     intro e he
     rcases hax e he with h1 | h2 | ⟨hk1,rfl⟩ | ⟨hcq,rfl⟩
     · have ⟨a1,a2,_⟩:=hL.1 e h1; omega
     · simp only [Zjg, Finset.mem_image] at h2; rcases h2 with ⟨e0, hI, rfl⟩; have ⟨a1,a2,_⟩:=hR.1 e0 hI; omega
     · omega
     · omega
    ·
     intro e1 he1 e2 he2 ham
     rcases hax e1 he1 with h1 | h1 | ⟨_,rfl⟩ | ⟨_,rfl⟩<;>
     rcases hax e2 he2 with h2 | h2 | ⟨_,rfl⟩ | ⟨_,rfl⟩
     · exact hL.2.1 e1 h1 e2 h2 ham
     · have ⟨_, a2, _⟩ := hL.1 e1 h1; simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,_,rfl⟩; omega
     · have ⟨_,a2,_⟩:=hL.1 e1 h1; omega
     · have ⟨_,a2,_⟩:=hL.1 e1 h1; omega
     · have ⟨_, a2, _⟩ := hL.1 e2 h2; simp only [Zjg,Finset.mem_image] at h1; rcases h1 with ⟨e0,_,rfl⟩; omega
     · simp only [Zjg, Finset.mem_image] at h1 h2; rcases h1 with ⟨e1',ha6,rfl⟩; rcases h2 with ⟨e2',ha5,rfl⟩; exact hR.2.1 e1' ha6 e2' ha5 (by omega)
     · simp only [Zjg,Finset.mem_image] at h1; rcases h1 with ⟨e0,_,rfl⟩; omega
     · simp only [Zjg, Finset.mem_image] at h1; rcases h1 with ⟨e0, hI, rfl⟩; have ⟨_,a2,_⟩:=hR.1 e0 hI; omega
     · have ⟨_,a2,_⟩:=hL.1 e2 h2; omega
     · simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,_,rfl⟩; omega
     · omega
     · omega
     · have ⟨_,a2,_⟩:=hL.1 e2 h2; omega
     · simp only [Zjg, Finset.mem_image] at h2; rcases h2 with ⟨e0, hI, rfl⟩; have ⟨_,a2,_⟩:=hR.1 e0 hI; omega
     · omega
     · omega
    ·
     by_cases hF : k = 0
     · exact Or.inl hF
     · right; dsimp only [ZiH]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_pos (by omega)]; exact Finset.mem_singleton_self _))
    ·
     by_cases hke : k = m
     · exact Or.inl hke
     · right; dsimp only [ZiH]; exact Finset.mem_union_right _ (by rw [if_pos (by omega)]; exact Finset.mem_singleton_self _)
    ·
     intro e he he1
     rcases hax e he with h1 | h2 | ⟨_,rfl⟩ | ⟨_,rfl⟩
     · exact (hL.1 e h1).2.1
     · simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,_,rfl⟩; omega
     · omega
     · omega
    ·
     intro e he he2
     rcases hax e he with h1 | h2 | ⟨_,rfl⟩ | ⟨_,rfl⟩
     · have ⟨_,a2,_⟩:=hL.1 e h1; omega
     · simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,_,rfl⟩; omega
     · omega
     · omega
    ·
     ext e; simp only [Finset.mem_filter]
     constructor
     ·
      rintro ⟨he, hle, hH⟩
      rcases hax e he with h1 | h2 | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact h1
      · simp only [Zjg, Finset.mem_image] at h2; rcases h2 with ⟨e0, hI, rfl⟩; have ⟨a1,_,_⟩:=hR.1 e0 hI; omega
      · exact absurd rfl hH
      · omega
     ·
      intro h1
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)),
       (hL.1 e h1).2.1,fun h=>hfl (h ▸ h1)⟩
    ·
     ext e; simp only [Finset.mem_filter]
     constructor
     ·
      rintro ⟨he, hge, hH⟩
      rcases hax e he with h1 | h2 | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · have ⟨a1,a2,_⟩:=hL.1 e h1; omega
      · exact h2
      · omega
      · exact absurd rfl hH
     ·
      intro h2
      simp only [Zjg,Finset.mem_image] at h2; rcases h2 with ⟨e0,hI,rfl⟩
      have hm:(e0.1+(k+1),e0.2+(k+1))∈Zjg (k+1) DR:=Finset.mem_image.mpr ⟨e0,hI,rfl⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
       by omega,fun h=>hfk (h ▸ hm)⟩
   have hap:∀ k∈Finset.range (m+1),F k⊆Zit (m+1):=by intro k hk D hD; rw [Finset.mem_range] at hk; obtain ⟨⟨DL,DR⟩,hp,rfl⟩:=Finset.mem_image.mp hD; rw [Finset.mem_product] at hp; exact ZeT.mpr (hb5 k (by omega) DL hp.1 DR hp.2).1
   have hbD:(Finset.range (m+1):Set ℕ).PairwiseDisjoint F:=by
    intro k1 hk1 k2 hk2 hH
    rw [Function.onFun,Finset.disjoint_left]
    intro D hD1 hD2
    simp only [Finset.mem_coe,Finset.mem_range] at hk1 hk2
    obtain ⟨⟨DL1,DR1⟩,hp1,rfl⟩:=Finset.mem_image.mp hD1
    obtain ⟨⟨DL2,DR2⟩,hp2,ho⟩:=Finset.mem_image.mp hD2
    rw [Finset.mem_product] at hp1 hp2
    have r1:=hb5 k1 (by omega) DL1 hp1.1 DR1 hp1.2
    have r2:=hb5 k2 (by omega) DL2 hp2.1 DR2 hp2.2
    rw [ho] at r2
    have hhB:k1<=k2:=by
     rcases r1.2.1 with h0 | hm
     · omega
     · have:=r2.2.2.2.1 _ hm rfl; omega
    have hjF:k2<=k1:=by
     rcases r2.2.1 with h0 | hm
     · omega
     · have:=r1.2.2.2.1 _ hm rfl; omega
    exact hH (le_antisymm hhB hjF)
   have hhW:∀ k∈Finset.range (m+1),(F k).card=(Zit k).card*(Zit (m - k)).card:=by
    intro k hk; rw [Finset.mem_range] at hk
    dsimp only [F]; rw [<- Finset.card_product]
    refine Finset.card_image_of_injOn fun p1 h1 p2 h2 ho=> ?_
    rw [Finset.mem_coe,Finset.mem_product] at h1 h2
    have r1:=hb5 k (by omega) p1.1 h1.1 p1.2 h1.2
    have r2:=hb5 k (by omega) p2.1 h2.1 p2.2 h2.2
    rw [ho] at r1
    exact Prod.ext (r1.2.2.2.2.2.1.symm.trans r2.2.2.2.2.2.1)
     (ZbE (k+1) (r1.2.2.2.2.2.2.symm.trans r2.2.2.2.2.2.2))
   have hcm:=ZS (Finset.range (m+1)) F hap hbD
   refine le_trans ?_ hcm
   refine Finset.sum_le_sum fun k hk=> ?_
   rw [hhW k hk]
   rw [Finset.mem_range] at hk
   exact Nat.mul_le_mul (ih k (by omega)) (ih (m - k) (by omega))
def ZiX (a v:ℕ):ℕ:=if v=0 then 0 else v+a+1
def ZiZ (a:ℕ) (D:Finset (ℕ×ℕ)):Finset (ℕ×ℕ):= D.image fun e=>(ZiX a e.1,ZiX a e.2)
lemma ZaV (a:ℕ):Function.Injective (ZiX a):=by intro u v h; dsimp only [ZiX] at h; split_ifs at h<;>omega
lemma ZfO (a:ℕ) (D:Finset (ℕ×ℕ)):(ZiZ a D).card=D.card:=
 Finset.card_image_of_injective _ fun _ _ h=>by
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (ZaV a h.1) (ZaV a h.2)
lemma Zbg (a:ℕ):Function.Injective (ZiZ a):=by
 intro D1 D2 h
 ext ⟨u,v⟩
 have:=Finset.ext_iff.mp h (ZiX a u,ZiX a v)
 simp only [ZiZ,Finset.mem_image,Prod.mk.injEq] at this
 constructor
 · intro hm; obtain ⟨⟨u',v'⟩,h',hu,hv⟩:=this.mp ⟨(u,v),hm,rfl,rfl⟩; have:=ZaV a hu; have:=ZaV a hv; subst ‹u'=u› ‹v'=v›; exact h'
 · intro hm; obtain ⟨⟨u',v'⟩,h',hu,hv⟩:=this.mpr ⟨(u,v),hm,rfl,rfl⟩; have:=ZaV a hu; have:=ZaV a hv; subst ‹u'=u› ‹v'=v›; exact h'
open Classical in
lemma ZE (a b : ℕ) (hab : 2 <= a + b) :
  (Zdg (a+2) false false 0).card*catalan b<=
  (Zdi (a+b+3) (b+1) ((a+2) / 2)).card:=by
 cases b with
 | zero=>
  simp only [catalan_zero,mul_one]
  have h:=Zq (k:=a+3) (m:=1) (by omega) (by omega)
  simpa using h
 | succ b'=>
  set b:=b'+1
  set k:=a+b+3
  have hk5:5<=k:=by omega
  have hF:0<k:=by omega
  let f:(Finset (ℕ×ℕ)×Finset ℕ)×Finset (ℕ×ℕ) ->Finset (Fin k×Fin k)×Finset (Fin k):=
   fun x =>
         (ZgS hF (insert (0, a + 2) (x.1.1 ∪ ZiZ a x.2)),
          Finset.univ \ Zhf hF x.1.2)
  have hb5 : ∀ p ∈ Zdg (a + 2) false false 0, ∀ T ∈ Zit b,
    let D:=insert (0,a+2) (p.1 ∪ ZiZ a T)
    (∀ e∈D,e.1<k∧e.2<k)∧
    Zga (k - 1) false false true D p.2∧
    D.card=p.1.card+T.card+1∧
    (p.1.card:ℤ) - (p.2.card:ℤ)=0∧
    p.2.card<=(a+2) / 2∧
    D.filter (fun e=>e.2<=a+2∧e≠(0,a+2))=p.1∧
    D.filter (fun e=>a+2<e.2)=ZiZ a T:=by
   intro p hp T hT
   have hio:∃ h0 c,p∈Zfu (a+2) false false h0 0 c:=by
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h; exact ⟨false,c,hc⟩
    · obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h; exact ⟨true,c,hc⟩
   obtain ⟨h0,c,hpc⟩:=hio
   obtain ⟨hO,heZ,_⟩:=Zbp.mp hpc
   have hTi:=ZeT.mp hT
   have hbp : ∀ e ∈ ZiZ a T,
      (e.1=0∨a+2<=e.1)∧a+2<e.2∧e.1+2<=e.2∧e.2<=k - 1∧
      ¬(e.1=0∧e.2=k - 1):=by
    intro e he; simp only [ZiZ,Finset.mem_image] at he
    rcases he with ⟨e0,hI,rfl⟩
    have ⟨a1,a2,a3⟩:=hTi.1 e0 hI
    dsimp only [ZiX]
    have hbg:k=a+b+3:=rfl
    split_ifs with h1 h2
    · omega
    ·
      refine ⟨Or.inl rfl, by omega, by omega, by omega, ?_⟩
      intro ⟨_,h⟩; exact a3 ⟨h1,by omega⟩
    · omega
    · exact ⟨Or.inr (by omega),by omega,by omega,by omega,fun ⟨h,_⟩=>by omega⟩
   have hbD:Disjoint p.1 (ZiZ a T):=by rw [Finset.disjoint_left]; intro e h1 h2; have ⟨_,a2,_⟩:=hO.1 e h1; have:=(hbp e h2).2.1; omega
   have hbA:(0,a+2)∉p.1 ∪ ZiZ a T:=by
    rw [Finset.mem_union]; push Not; constructor
    · intro hm; exact (hO.1 _ hm).2.2 ⟨rfl,rfl⟩
    · intro hm; have:=(hbp _ hm).2.1; omega
   have han:(insert (0,a+2) (p.1 ∪ ZiZ a T)).card=p.1.card+T.card+1:=by rw [Finset.card_insert_of_notMem hbA,Finset.card_union_of_disjoint hbD,ZfO]
   refine ⟨?_, ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_, ?_⟩, han, heZ,
    ZI hO,?_,?_⟩
   ·
    intro e he; rw [Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h1 | h2
    · omega
    · have ⟨a1,a2,_⟩:=hO.1 e h1; omega
    · have:=hbp e h2; omega
   ·
    intro e he; rw [Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h1 | h2
    · omega
    · have ⟨a1,a2,_⟩:=hO.1 e h1; omega
    · have:=hbp e h2; omega
   ·
    intro e1 he1 e2 he2 ham
    rw [Finset.mem_insert,Finset.mem_union] at he1 he2
    rcases he1 with rfl | h1 | h1<;>rcases he2 with rfl | h2 | h2
    · omega
    · have ⟨_,a2,_⟩:=hO.1 e2 h2; omega
    · have:=hbp e2 h2; omega
    · have ⟨_,a2,_⟩:=hO.1 e1 h1; omega
    · exact hO.2.1 e1 h1 e2 h2 ham
    · have ⟨_, a2, _⟩ := hO.1 e1 h1; have:=hbp e2 h2; omega
    · have:=hbp e1 h1; omega
    · have ⟨_, a2, _⟩ := hO.1 e2 h2; have:=hbp e1 h1; omega
    · simp only [ZiZ, Finset.mem_image] at h1 h2; rcases h1 with ⟨e1',ha6,rfl⟩; rcases h2 with ⟨e2',ha5,rfl⟩; have a1:=hTi.1 e1' ha6; have a2:=hTi.1 e2' ha5; dsimp only [ZiX] at ham; split_ifs at ham<;>exact hTi.2.1 e1' ha6 e2' ha5 (by omega)
   · intro v hv; have ⟨a1,a2⟩:=hO.2.2.1 v hv; omega
   · exact hO.2.2.2.1
   · intro v hv; obtain ⟨e0,hI,ha4⟩:=hO.2.2.2.2.2.2.1 v hv; exact ⟨e0,Finset.mem_insert_of_mem (Finset.mem_union_left _ hI),ha4⟩
   · simp only [true_iff]; exact ⟨(0,a+2),Finset.mem_insert_self _ _,rfl⟩
   ·
    ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    ·
      rintro ⟨rfl | h1 | h2, hle, hH⟩
      · exact absurd rfl hH
      · exact h1
      · have:=(hbp e h2).2.1; omega
    · intro h1; exact ⟨Or.inr (Or.inl h1),(hO.1 e h1).2.1,fun h=>(hO.1 _ (h ▸ h1)).2.2 ⟨rfl,rfl⟩⟩
   ·
    ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    ·
      rintro ⟨rfl | h1 | h2, hgt⟩
      · omega
      · have ⟨_,a2,_⟩:=hO.1 e h1; omega
      · exact h2
    · intro h2; exact ⟨Or.inr (Or.inr h2),(hbp e h2).2.1⟩
  have hap : (Zdg (a + 2) false false 0 ×ˢ Zit b).image f ⊆
    Zdi k (b+1) ((a+2) / 2):=by
   intro q hq
   obtain ⟨⟨p,T⟩,hpT,rfl⟩:=Finset.mem_image.mp hq
   rw [Finset.mem_product] at hpT
   have r:=hb5 p hpT.1 T hpT.2
   have hTi:=ZeT.mp hpT.2
   have hcI:∀ v∈p.2,v<k:=fun v hv=>by have:=r.2.1.2.2.1 v hv; omega
   have hde:Finset.univ \ (Finset.univ \ Zhf hF p.2)=Zhf hF p.2:=by ext x; simp
   have haF:(Finset.univ \ Zhf hF p.2).card=k - p.2.card:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
       Zcb hF hcI]
   have han : (ZgS hF (insert (0, a + 2) (p.1 ∪ ZiZ a T))).card =
      p.1.card+T.card+1:=by
    rw [Zcq hF r.1,r.2.2.1]
   rw [Zdi,Finset.mem_filter]
   refine ⟨Finset.mem_univ _,?_,?_,?_⟩
   · dsimp only [f]; rw [hde]; exact ZM hk5 r.2.1
   · dsimp only [f]; rw [han,haF,hTi.2.2]; omega
   · dsimp only [f]; rw [haF]; omega
  have hdf:Set.InjOn f ((Zdg (a+2) false false 0×ˢ Zit b:Finset _):Set _):=by
   intro x1 h1 x2 h2 ho
   rw [Finset.mem_coe,Finset.mem_product] at h1 h2
   have r1:=hb5 x1.1 h1.1 x1.2 h1.2
   have r2:=hb5 x2.1 h2.1 x2.2 h2.2
   have hfc:=congrArg Prod.fst ho
   have hgC:=congrArg Prod.snd ho
   dsimp only [f] at hfc hgC
   have hhX : insert (0, a + 2) (x1.1.1 ∪ ZiZ a x1.2) =
      insert (0,a+2) (x2.1.1 ∪ ZiZ a x2.2):=by
    ext ⟨u,v⟩; constructor<;>intro huv
    ·
      have hm : (⟨u % k, Nat.mod_lt _ hF⟩, ⟨v % k, Nat.mod_lt _ hF⟩) ∈
        ZgS hF (insert (0,a+2) (x2.1.1 ∪ ZiZ a x2.2)):=
       hfc ▸ Finset.mem_image.mpr ⟨(u,v),huv,rfl⟩
      simp only [ZgS,Finset.mem_image,Prod.mk.injEq,Fin.ext_iff] at hm
      rcases hm with ⟨⟨u',v'⟩,h',hu,hv⟩
      have a1:=r1.1 (u,v) huv; have a2:=r2.1 (u',v') h'
      dsimp only at a1 a2 hu hv
      rw [Nat.mod_eq_of_lt a1.1,Nat.mod_eq_of_lt a2.1] at hu
      rw [Nat.mod_eq_of_lt a1.2,Nat.mod_eq_of_lt a2.2] at hv
      rwa [<- hu,<- hv]
    ·
      have hm : (⟨u % k, Nat.mod_lt _ hF⟩, ⟨v % k, Nat.mod_lt _ hF⟩) ∈
        ZgS hF (insert (0,a+2) (x1.1.1 ∪ ZiZ a x1.2)):=
       hfc.symm ▸ Finset.mem_image.mpr ⟨(u,v),huv,rfl⟩
      simp only [ZgS,Finset.mem_image,Prod.mk.injEq,Fin.ext_iff] at hm
      rcases hm with ⟨⟨u',v'⟩,h',hu,hv⟩
      have a1:=r2.1 (u,v) huv; have a2:=r1.1 (u',v') h'
      dsimp only at a1 a2 hu hv
      rw [Nat.mod_eq_of_lt a1.1,Nat.mod_eq_of_lt a2.1] at hu
      rw [Nat.mod_eq_of_lt a1.2,Nat.mod_eq_of_lt a2.2] at hv
      rwa [<- hu,<- hv]
   have hgw:Zhf hF x1.1.2=Zhf hF x2.1.2:=by ext v; have:=Finset.ext_iff.mp hgC v; simp only [Finset.mem_sdiff,Finset.mem_univ,true_and] at this; tauto
   have hj4:x1.1.2=x2.1.2:=by
    ext v; constructor<;>intro hv
    ·
      have hm:(⟨v%k,Nat.mod_lt _ hF⟩:Fin k)∈Zhf hF x2.1.2:= hgw ▸ Finset.mem_image.mpr ⟨v,hv,rfl⟩
      simp only [Zhf,Finset.mem_image,Fin.ext_iff] at hm
      rcases hm with ⟨v',hW,haD⟩
      have a1:=r1.2.1.2.2.1 v hv; have a2:=r2.2.1.2.2.1 v' hW
      rw [Nat.mod_eq_of_lt (by omega:v<k),Nat.mod_eq_of_lt (by omega:v'<k)] at haD
      rwa [<- haD]
    ·
      have hm:(⟨v%k,Nat.mod_lt _ hF⟩:Fin k)∈Zhf hF x1.1.2:= hgw.symm ▸ Finset.mem_image.mpr ⟨v,hv,rfl⟩
      simp only [Zhf,Finset.mem_image,Fin.ext_iff] at hm
      rcases hm with ⟨v',hW,haD⟩
      have a1:=r2.2.1.2.2.1 v hv; have a2:=r1.2.1.2.2.1 v' hW
      rw [Nat.mod_eq_of_lt (by omega:v<k),Nat.mod_eq_of_lt (by omega:v'<k)] at haD
      rwa [<- haD]
   have hL1:x1.1.1=x2.1.1:=by rw [<- r1.2.2.2.2.2.1,<- r2.2.2.2.2.2.1,hhX]
   have hT1:x1.2=x2.2:=Zbg a (by rw [<- r1.2.2.2.2.2.2,<- r2.2.2.2.2.2.2,hhX])
   exact Prod.ext (Prod.ext hL1 hj4) hT1
  calc
     (Zdg (a + 2) false false 0).card * catalan b
    <=(Zdg (a+2) false false 0).card*(Zit b).card:= Nat.mul_le_mul_left _ (Zah b)
   _=(Zdg (a+2) false false 0×ˢ Zit b).card:=(Finset.card_product _ _).symm
   _=((Zdg (a+2) false false 0×ˢ Zit b).image f).card:= (Finset.card_image_of_injOn hdf).symm
   _<=(Zdi k (b+1) ((a+2) / 2)).card:=Finset.card_le_card hap
def ZiY (M:ℕ) (a b hl:Bool) (d:ℕ):ℕ:= (if a then 4*M else 0)+(if b then 2*M else 0)+(if hl then M else 0)+d
def ZiM (tbl:List (List ℕ)) (N M L:ℕ) (a b hl:Bool) (d:ℕ):ℕ:= (tbl.getD (N - L) []).getD (ZiY M a b hl d) 0
def Zgv (tbl:List (List ℕ)) (N M L:ℕ) (a b:Bool) (d:ℕ):ℕ:= ZiM tbl N M L a b false d+ZiM tbl N M L a b true d
def Zgl (D M N L:ℕ) (prev:List (List ℕ)) (a b hl:Bool) (d:ℕ):ℕ:=
 if L<2 then 0
 else if L=2 then (if hl=false∧d=D then 1 else 0)
 else if hl=false then
  Zgv prev N M (L - 1) false b d+
  (if a=false∧d+1<M then ZiM prev N M (L - 1) true b true (d+1) else 0)+
  (if 1<=d then Zgv prev N M (L - 1) false b (d - 1) else 0)+
  (if a=false then Zgv prev N M (L - 1) true b d else 0)
 else
  (if 1<=d then Zgv prev N M (L - 1) a false (d - 1) else 0)+
  (if b=false then Zgv prev N M (L - 1) a true d else 0)+
  ((List.range (L - 3)).map fun i=>
   let t:=i+2
   ((List.range M).map fun dL=>
    (if dL<=d+D∧d+D - dL<M then Zgv prev N M t a true dL*Zgv prev N M (L - t) true b (d+D - dL)
     else 0)+
    (if dL+1<=d+D∧d+D - dL - 1<M then
      Zgv prev N M t a false dL*Zgv prev N M (L - t) false b (d+D - dL - 1)+
      Zgv prev N M t a true dL*Zgv prev N M (L - t) true b (d+D - dL - 1)
     else 0)+
    (if dL+2<=d+D∧d+D - dL - 2<M then Zgv prev N M t a false dL*Zgv prev N M (L - t) false b (d+D - dL - 2)
     else 0)).sum).sum
def ZfV (D M N L:ℕ) (prev:List (List ℕ)):List ℕ:=
 (List.range (8*M)).map fun idx=>
  let d:=idx%M
  let q:=idx / M
  let hl:=q%2==1
  let b:=(q / 2)%2==1
  let a:=(q / 4)%2==1
  Zgl D M N L prev a b hl d
def Zhe (D M : ℕ) : ℕ -> List (List ℕ)
 | 0=>[ZfV D M 0 0 []]
 | N+1=>
  let prev:=Zhe D M N
  ZfV D M N (N+1) prev::prev
lemma Zds {row : List ℕ} {prev : List (List ℕ)} {N M L : ℕ} (hL : L <= N)
  (a b hl:Bool) (d:ℕ):
  ZiM (row::prev) (N+1) M L a b hl d=ZiM prev N M L a b hl d:=by
 simp only [ZiM,show N+1 - L=(N - L)+1 by omega,List.getD_cons_succ]
lemma ZcF {D M N : ℕ} (hM : 0 < M) (prev : List (List ℕ))
  (a b hl:Bool) {d:ℕ} (hd:d<M):
  ZiM (ZfV D M N (N + 1) prev :: prev) (N + 1) M (N + 1) a b hl d =
   Zgl D M N (N+1) prev a b hl d:=by
 simp only [ZiM,Nat.sub_self,List.getD_cons_zero,ZfV]
 have hY:ZiY M a b hl d<8*M:=by dsimp only [ZiY]; cases a<;>cases b<;>cases hl<;>simp<;>omega
 rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range]
 have hcw : ZiY M a b hl d =
   ((if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0))*M+d:=by
  dsimp only [ZiY]; cases a<;>cases b<;>cases hl<;>simp<;>ring
 have hed:ZiY M a b hl d%M=d:=by rw [hcw,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hd]
 have hq : ZiY M a b hl d / M =
   (if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0):=by
  rw [hcw,Nat.mul_comm,Nat.mul_add_div hM,Nat.div_eq_of_lt hd,add_zero]
 have ha:((ZiY M a b hl d / M / 4)%2==1)=a:=by rw [hq]; cases a<;>cases b<;>cases hl<;>decide
 have hb:((ZiY M a b hl d / M / 2)%2==1)=b:=by rw [hq]; cases a<;>cases b<;>cases hl<;>decide
 have hh:((ZiY M a b hl d / M)%2==1)=hl:=by rw [hq]; cases a<;>cases b<;>cases hl<;>decide
 rw [hed,ha,hb,hh]
lemma Zs (n : ℕ) (f : ℕ -> ℕ) :
  ((List.range n).map f).sum=∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
   List.sum_singleton,Finset.sum_range_succ,ih]
lemma Zz (D M N : ℕ) (prev : List (List ℕ))
  (haw : ∀ L' ≤ N, ∀ a' b' hdx, ∀ d' < M,
   ZiM prev N M L' a' b' hdx d'<=(Zfy L' a' b' hdx ((d':ℤ) - D)).card)
  (a b hl:Bool) {d:ℕ} (hd:d<M):
  Zgl D M N (N + 1) prev a b hl d <=
   (Zfy (N+1) a b hl ((d:ℤ) - D)).card:=by
 have hG : ∀ L' ≤ N, ∀ a' b', ∀ d' < M,
   Zgv prev N M L' a' b' d' <=
    (Zdg L' a' b' ((d':ℤ) - D)).card:=fun L' hL' a' b' d' hd'=>by
  rw [Zgv,Zal]
  exact Nat.add_le_add (haw L' hL' a' b' false d' hd') (haw L' hL' a' b' true d' hd')
 dsimp only [Zgl]
 by_cases h2:N+1<2
 · rw [if_pos h2]; exact Nat.zero_le _
 ·
  rw [if_neg h2]
  by_cases hbU:N+1=2
  ·
   rw [if_pos hbU]
   split_ifs with hc
   · rw [hbU,hc.1,hc.2,sub_self]; exact ZaQ a b
   · exact Nat.zero_le _
  ·
   rw [if_neg hbU]
   have hL3:3<=N+1:=by omega
   cases hl
   ·
    simp only [↓reduceIte]
    refine le_trans ?_ (Zaj hL3 a b ((d:ℤ) - D))
    have h1:=hG N le_rfl false b d hd
    have hZ : (if a = false ∧ d + 1 < M then ZiM prev N M N true b true (d + 1) else 0) <=
      (if a=false then (Zfy N true b true ((d:ℤ) - D+1)).card else 0):=by
     cases a
     ·
      simp only [↓reduceIte, true_and]
      split_ifs with hd1
      · have := haw N le_rfl true b true (d + 1) hd1; rwa [show ((d+1:ℕ):ℤ) - D=(d:ℤ) - D+1 by omega] at this
      · exact Nat.zero_le _
     · simp
    have h3 : (if 1 <= d then Zgv prev N M N false b (d - 1) else 0) <=
      (Zdg N false b ((d:ℤ) - D - 1)).card:=by
     split_ifs with hd1
     ·
      have := hG N le_rfl false b (d - 1) (by omega)
      rwa [show ((d - 1:ℕ):ℤ) - D=(d:ℤ) - D - 1 by omega] at this
     · exact Nat.zero_le _
    have h4 : (if a = false then Zgv prev N M N true b d else 0) <=
      (if a=false then (Zdg N true b ((d:ℤ) - D)).card else 0):=by
     cases a<;>simp [hG N le_rfl true b d hd]
    simp only [Nat.add_sub_cancel] at*
    omega
   ·
    simp only [Bool.true_eq_false, ↓reduceIte]
    let Rd:Finset ℤ:=(Finset.range M).image fun dL:ℕ=>(dL:ℤ) - D
    refine le_trans ?_ (Zaf hL3 a b ((d:ℤ) - D) Rd)
    simp only [Nat.add_sub_cancel]
    have hE0 : (if 1 <= d then Zgv prev N M N a false (d - 1) else 0) <=
      (Zdg N a false ((d:ℤ) - D - 1)).card:=by
     split_ifs with hd1
     ·
      have := hG N le_rfl a false (d - 1) (by omega)
      rwa [show ((d - 1:ℕ):ℤ) - D=(d:ℤ) - D - 1 by omega] at this
     · exact Nat.zero_le _
    have hE1 : (if b = false then Zgv prev N M N a true d else 0) <=
      (if b=false then (Zdg N a true ((d:ℤ) - D)).card else 0):=by
     cases b<;>simp [hG N le_rfl a true d hd]
    have hgb:((List.range (N+1 - 3)).map fun i=>
      let t:=i+2
      ((List.range M).map fun dL=>
       (if dL<=d+D∧d+D - dL<M then
         Zgv prev N M t a true dL *
          Zgv prev N M (N+1 - t) true b (d+D - dL)
        else 0)+
       (if dL+1<=d+D∧d+D - dL - 1<M then
         Zgv prev N M t a false dL *
          Zgv prev N M (N+1 - t) false b (d+D - dL - 1)+
         Zgv prev N M t a true dL *
          Zgv prev N M (N+1 - t) true b (d+D - dL - 1)
        else 0)+
       (if dL+2<=d+D∧d+D - dL - 2<M then
         Zgv prev N M t a false dL *
          Zgv prev N M (N+1 - t) false b (d+D - dL - 2)
        else 0)).sum).sum<=
      ∑ t ∈ Finset.Icc 2 (N + 1 - 2), ∑ dL ∈ Rd,
       ((Zdg t a true dL).card *
          (Zdg (N+1 - t) true b ((d:ℤ) - D - dL)).card+
        (Zdg t a false dL).card *
          (Zdg (N+1 - t) false b ((d:ℤ) - D - dL - 1)).card+
        (Zdg t a true dL).card *
          (Zdg (N+1 - t) true b ((d:ℤ) - D - dL - 1)).card+
        (Zdg t a false dL).card *
          (Zdg (N+1 - t) false b ((d:ℤ) - D - dL - 2)).card):=by
     rw [Zs]
     have hgc:Finset.Icc 2 (N+1 - 2)=(Finset.range (N+1 - 3)).image (· +2):=by
      ext x; simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
      constructor
      · intro ⟨h1,h2⟩; exact ⟨x - 2,by omega,by omega⟩
      · rintro ⟨i,hi,rfl⟩; omega
     rw [hgc,Finset.sum_image (fun _ _ _ _ h=>by omega)]
     refine Finset.sum_le_sum fun i hi=> ?_
     rw [Finset.mem_range] at hi
     rw [Zs,Finset.sum_image (fun _ _ _ _ h=>by omega)]
     refine Finset.sum_le_sum fun dL hdL=> ?_
     rw [Finset.mem_range] at hdL
     have htN:i+2<=N:=by omega
     have he8:N+1 - (i+2)<=N:=by omega
     have ht1:(if dL<=d+D∧d+D - dL<M then
       Zgv prev N M (i + 2) a true dL *
         Zgv prev N M (N+1 - (i+2)) true b (d+D - dL)
       else 0)<=
       (Zdg (i + 2) a true ((dL : ℤ) - D)).card *
         (Zdg (N+1 - (i+2)) true b ((d:ℤ) - D - ((dL:ℤ) - D))).card:=by
      split_ifs with hc
      ·
       have hR := hG (N + 1 - (i + 2)) he8 true b (d + D - dL) hc.2
       rw [show ((d+D - dL:ℕ):ℤ) - D=(d:ℤ) - D - ((dL:ℤ) - D) by omega] at hR
       exact Nat.mul_le_mul (hG (i+2) htN a true dL hdL) hR
      · exact Nat.zero_le _
     have ht2:(if dL+1<=d+D∧d+D - dL - 1<M then
       Zgv prev N M (i + 2) a false dL *
         Zgv prev N M (N+1 - (i+2)) false b (d+D - dL - 1)+
       Zgv prev N M (i + 2) a true dL *
         Zgv prev N M (N+1 - (i+2)) true b (d+D - dL - 1)
       else 0)<=
       (Zdg (i + 2) a false ((dL : ℤ) - D)).card *
         (Zdg (N+1 - (i+2)) false b ((d:ℤ) - D - ((dL:ℤ) - D) - 1)).card+
       (Zdg (i + 2) a true ((dL : ℤ) - D)).card *
         (Zdg (N+1 - (i+2)) true b ((d:ℤ) - D - ((dL:ℤ) - D) - 1)).card:=by
      split_ifs with hc
      ·
       have hRf := hG (N + 1 - (i + 2)) he8 false b (d + D - dL - 1) hc.2
       have hRt:=hG (N+1 - (i+2)) he8 true b (d+D - dL - 1) hc.2
       have hfZ:((d+D - dL - 1:ℕ):ℤ) - D=(d:ℤ) - D - ((dL:ℤ) - D) - 1:=by omega
       rw [hfZ] at hRf hRt
       exact Nat.add_le_add
         (Nat.mul_le_mul (hG (i+2) htN a false dL hdL) hRf)
         (Nat.mul_le_mul (hG (i+2) htN a true dL hdL) hRt)
      · exact Nat.zero_le _
     have ht3:(if dL+2<=d+D∧d+D - dL - 2<M then
       Zgv prev N M (i + 2) a false dL *
         Zgv prev N M (N+1 - (i+2)) false b (d+D - dL - 2)
       else 0)<=
       (Zdg (i + 2) a false ((dL : ℤ) - D)).card *
         (Zdg (N+1 - (i+2)) false b ((d:ℤ) - D - ((dL:ℤ) - D) - 2)).card:=by
      split_ifs with hc
      ·
       have hRf := hG (N + 1 - (i + 2)) he8 false b (d + D - dL - 2) hc.2
       rw [show ((d+D - dL - 2:ℕ):ℤ) - D=(d:ℤ) - D - ((dL:ℤ) - D) - 2 by omega] at hRf
       exact Nat.mul_le_mul (hG (i+2) htN a false dL hdL) hRf
      · exact Nat.zero_le _
     omega
    exact Nat.add_le_add (Nat.add_le_add hE0 hE1) hgb
lemma ZB (D M : ℕ) (hM : 0 < M) :
  ∀ N L, L <= N -> ∀ a b hl, ∀ d < M,
   ZiM (Zhe D M N) N M L a b hl d <=
    (Zfy L a b hl ((d:ℤ) - D)).card:=by
 intro N
 induction N with
 | zero=>
  intro L hL a b hl d hd
  have hL0:L=0:=by omega
  subst hL0
  simp only [Zhe,ZiM,Nat.sub_self,List.getD_cons_zero,ZfV]
  have hY:ZiY M a b hl d<8*M:=by dsimp only [ZiY]; cases a<;>cases b<;>cases hl<;>simp<;>omega
  rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range]
  simp [Zgl]
 | succ N ih=>
  intro L hL a b hl d hd
  rcases lt_or_eq_of_le hL with hY | rfl
  ·
   rw [Zhe, Zds (by omega)]
   exact ih L (by omega) a b hl d hd
  · rw [Zhe, ZcF hM _ a b hl hd]; exact Zz D M N (Zhe D M N) ih a b hl hd
def Zjl (a b:Bool) (d:ℕ):ℕ:=
 match a,b,d with
 | false,false,0=>488 | false,false,1=>5398 | false,false,2=>15156
 | false,true,0=>170 | false,true,1=>2181 | false,true,2=>6568
 | true,false,0=>150 | true,false,1=>2050 | true,false,2=>10216
 | true,true,0=>50 | true,true,1=>796 | true,true,2=>4447
 | _,_,_=>0
def Zjm (a b:Bool) (d:ℕ):ℕ:=
 match a,b,d with
 | false,false,0=>161 | false,false,1=>2850 | false,false,2=>20940
 | false,true,0=>46 | false,true,1=>1058 | false,true,2=>9493
 | true,false,0=>61 | true,false,1=>1258 | true,false,2=>11226
 | true,true,0=>18 | true,true,1=>453 | true,true,2=>4764
 | _,_,_=>0
def pfW (a b:Bool) (d:ℕ):ℕ:=Zjl a b d+Zjm a b d
def ZiP:List (List ℕ):=Zhe 1 3 26
def ZiQ:List (List ℕ):=Zhe 1 3 13
lemma ZeP :
  ∀ L ∈ Finset.Icc 14 26, ∀ a b : Bool, ∀ d : Fin 3,
   Zjl a b d.1*17^L<=945218*ZiM ZiP 26 3 L a b false d.1*4^L∧
   Zjm a b d.1*17^L<=945218*ZiM ZiP 26 3 L a b true d.1*4^L:=by
 decide
lemma Zex :
  ∀ a b : Bool, ∀ d : Fin 3,
   Zjl a b d.1*17<=
   (pfW false b d.1 +
    (if a=false∧d.1+1<3 then Zjm true b (d.1+1) else 0)+
    (if 1<=d.1 then pfW false b (d.1 - 1) else 0)+
    (if a=false then pfW true b d.1 else 0))*4:=by
 decide
def Zgg (a b:Bool) (d t dL:ℕ):ℕ:=
 let PL0:=Zgv ZiQ 13 3 t a false dL
 let PL1:=Zgv ZiQ 13 3 t a true dL
 let PR0:=Zgv ZiQ 13 3 t false b dL
 let PR1:=Zgv ZiQ 13 3 t true b dL
 (if dL<=d+1∧d+1 - dL<3 then PL1*pfW true b (d+1 - dL)+pfW a true (d+1 - dL)*PR1
  else 0)+
 (if dL<=d∧d - dL<3 then
   PL0*pfW false b (d - dL)+PL1*pfW true b (d - dL)+
   pfW a false (d - dL)*PR0+pfW a true (d - dL)*PR1
  else 0)+
 (if dL+1<=d∧d - dL - 1<3 then PL0*pfW false b (d - dL - 1)+pfW a false (d - dL - 1)*PR0
  else 0)
lemma ZeB :
  ∀ a b : Bool, ∀ d : Fin 3,
   Zjm a b d.1*17^13<=
   ((if 1 <= d.1 then pfW a false (d.1 - 1) else 0) +
    (if b=false then pfW a true d.1 else 0))*(4*17^12)+
   ∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
     ∑ dL∈Finset.range 3,Zgg a b d.1 t dL:=by
 decide
lemma Zbu (L t d : ℕ) (a b : Bool) (hd : d < 3)
  (ht1:2<=t) (ht2:t<=13) (hL:26<L)
  (hbF:∀ a' b',∀ d'<3,Zgv ZiQ 13 3 t a' b' d'<=(Zdg t a' b' ((d':ℤ) - 1)).card)
  (hih:∀ a' b',∀ d'<3,pfW a' b' d'*17^(L - t)<=945218*(Zdg (L - t) a' b' ((d':ℤ) - 1)).card*4^(L - t)):
  ∑ dL ∈ Finset.range 3,
   ((if dL<=d+1∧d+1 - dL<3 then pfW a true (d+1 - dL)*Zgv ZiQ 13 3 t true b dL else 0)+
    (if dL<=d∧d - dL<3 then
      pfW a false (d - dL)*Zgv ZiQ 13 3 t false b dL+
      pfW a true (d - dL)*Zgv ZiQ 13 3 t true b dL else 0)+
    (if dL+1<=d∧d - dL - 1<3 then pfW a false (d - dL - 1)*Zgv ZiQ 13 3 t false b dL else 0))*17^(L - t)<=
  945218 * (∑ dR ∈ Finset.range 3,
   ((Zdg (L - t) a true ((dR : ℤ) - 1)).card *
      (Zdg t true b ((d:ℤ) - 1 - ((dR:ℤ) - 1))).card+
    (Zdg (L - t) a false ((dR : ℤ) - 1)).card *
      (Zdg t false b ((d:ℤ) - 1 - ((dR:ℤ) - 1) - 1)).card+
    (Zdg (L - t) a true ((dR : ℤ) - 1)).card *
      (Zdg t true b ((d:ℤ) - 1 - ((dR:ℤ) - 1) - 1)).card+
    (Zdg (L - t) a false ((dR : ℤ) - 1)).card *
      (Zdg t false b ((d:ℤ) - 1 - ((dR:ℤ) - 1) - 2)).card))*4^(L - t):=by
 have hJ : ∀ (a' b' : Bool) (d1 d2 : ℕ), d1 < 3 -> d2 < 3 ->
   pfW a a' d1*Zgv ZiQ 13 3 t b' b d2*17^(L - t)<=
   945218 * ((Zdg (L - t) a a' ((d1 : ℤ) - 1)).card *
     (Zdg t b' b ((d2:ℤ) - 1)).card)*4^(L - t):=by
  intro a' b' d1 d2 h1 h2
  have hA:=hih a a' d1 h1
  have hB:=hbF b' b d2 h2
  have:=Nat.mul_le_mul hA hB; linarith
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 interval_cases d<;>norm_num
 ·
  have h1 := hJ true true 1 0 (by omega) (by omega)
  have h2:=hJ true true 0 1 (by omega) (by omega)
  have h3:=hJ false false 0 0 (by omega) (by omega)
  have h4:=hJ true true 0 0 (by omega) (by omega)
  norm_num at h1 h2 h3 h4; simp only [mul_add,add_mul]; omega
 ·
  have h1 := hJ true true 2 0 (by omega) (by omega)
  have h2:=hJ true true 1 1 (by omega) (by omega)
  have h3:=hJ true true 0 2 (by omega) (by omega)
  have h4:=hJ false false 1 0 (by omega) (by omega)
  have h5:=hJ true true 1 0 (by omega) (by omega)
  have h6:=hJ false false 0 1 (by omega) (by omega)
  have h7:=hJ true true 0 1 (by omega) (by omega)
  have h8:=hJ false false 0 0 (by omega) (by omega)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8; simp only [mul_add,add_mul]; omega
 ·
  have h1 := hJ true true 2 1 (by omega) (by omega)
  have h2:=hJ true true 1 2 (by omega) (by omega)
  have h3:=hJ false false 2 0 (by omega) (by omega)
  have h4:=hJ true true 2 0 (by omega) (by omega)
  have h5:=hJ false false 1 1 (by omega) (by omega)
  have h6:=hJ true true 1 1 (by omega) (by omega)
  have h7:=hJ false false 0 2 (by omega) (by omega)
  have h8:=hJ true true 0 2 (by omega) (by omega)
  have h9:=hJ false false 1 0 (by omega) (by omega)
  have h10:=hJ false false 0 1 (by omega) (by omega)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; simp only [mul_add,add_mul]; omega
lemma Zck :
  ∀ L, 14 <= L -> ∀ a b : Bool, ∀ d < 3,
   Zjl a b d*17^L<=945218*(Zfy L a b false ((d:ℤ) - 1)).card*4^L∧
   Zjm a b d*17^L<=945218*(Zfy L a b true ((d:ℤ) - 1)).card*4^L:=by
 intro L
 induction L using Nat.strong_induction_on with
 | h L ih=>
  intro hL a b d hd
  rcases le_or_gt L 26 with heX | hiE
  ·
   have haE := ZeP L (Finset.mem_Icc.mpr ⟨hL, heX⟩) a b ⟨d, hd⟩
   have h0:=ZB 1 3 (by omega) 26 L heX a b false d hd
   have h1:=ZB 1 3 (by omega) 26 L heX a b true d hd
   constructor
   · exact le_trans haE.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h0))
   · exact le_trans haE.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
  ·
   have hG : ∀ L', 14 <= L' -> L' < L -> ∀ a' b', ∀ d' < 3,
     pfW a' b' d'*17^L'<=945218*(Zdg L' a' b' ((d':ℤ) - 1)).card*4^L':=by
    intro L' h1 h2 a' b' d' hd'
    have ⟨h0,hU⟩:=ih L' h2 h1 a' b' d' hd'
    rw [pfW,Zal]; linarith
   constructor
   ·
    have haa:=Zaj (L:=L) (by omega) a b ((d:ℤ) - 1)
    have hJ:=Nat.mul_le_mul_right (4^L) (Nat.mul_le_mul_left 945218 haa)
    have hiU:4^L=4^(L - 1)*4:=by
     conv_lhs=>rw [show L=(L - 1)+1 by omega,pow_succ]
    have her:17^L=17^(L - 1)*17:=by
     conv_lhs=>rw [show L=(L - 1)+1 by omega,pow_succ]
    have hc0:=hG (L - 1) (by omega) (by omega) false b d hd
    have hc1 : (if a = false ∧ d + 1 < 3 then Zjm true b (d + 1) else 0) * 17 ^ (L - 1) <=
       945218*(if a=false then (Zfy (L - 1) true b true ((d:ℤ) - 1+1)).card else 0)*4^(L - 1):=by
     cases a
     ·
       simp only [↓reduceIte, true_and]
       split_ifs with hd1
       ·
         have := (ih (L - 1) (by omega) (by omega) true b (d + 1) hd1).2
         rwa [show ((d+1:ℕ):ℤ) - 1=(d:ℤ) - 1+1 by omega] at this
       · simp
     · simp
    have hc2 : (if 1 <= d then pfW false b (d - 1) else 0) * 17 ^ (L - 1) <=
       945218*(Zdg (L - 1) false b ((d:ℤ) - 1 - 1)).card*4^(L - 1):=by
     split_ifs with hd1
     ·
       have := hG (L - 1) (by omega) (by omega) false b (d - 1) (by omega)
       rwa [show ((d - 1:ℕ):ℤ) - 1=(d:ℤ) - 1 - 1 by omega] at this
     · simp
    have hc3 : (if a = false then pfW true b d else 0) * 17 ^ (L - 1) <=
       945218*(if a=false then (Zdg (L - 1) true b ((d:ℤ) - 1)).card else 0)*4^(L - 1):=by
     cases a<;>simp [hG (L - 1) (by omega) (by omega) true b d hd]
    have haE:=Zex a b ⟨d,hd⟩
    have hiJ:=Nat.mul_le_mul_right (17^(L - 1)) haE
    calc
        Zjl a b d * 17 ^ L
       =Zjl a b d*17*17^(L - 1):=by rw [her]; ring
     _ <= (pfW false b d +
          (if a=false∧d+1<3 then Zjm true b (d+1) else 0)+
          (if 1<=d then pfW false b (d - 1) else 0)+
          (if a=false then pfW true b d else 0))*4*17^(L - 1):=hiJ
     _ = (pfW false b d * 17 ^ (L - 1) +
          (if a=false∧d+1<3 then Zjm true b (d+1) else 0)*17^(L - 1)+
          (if 1<=d then pfW false b (d - 1) else 0)*17^(L - 1)+
          (if a=false then pfW true b d else 0)*17^(L - 1))*4:=by ring
     _ <= (945218 * (Zdg (L - 1) false b ((d : ℤ) - 1)).card * 4 ^ (L - 1) +
          945218*(if a=false then (Zfy (L - 1) true b true ((d:ℤ) - 1+1)).card else 0)*4^(L - 1)+
          945218*(Zdg (L - 1) false b ((d:ℤ) - 1 - 1)).card*4^(L - 1)+
          945218*(if a=false then (Zdg (L - 1) true b ((d:ℤ) - 1)).card else 0)*4^(L - 1))*4:=by gcongr
     _ = 945218 * ((Zdg (L - 1) false b ((d : ℤ) - 1)).card +
          (if a=false then (Zfy (L - 1) true b true ((d:ℤ) - 1+1)).card else 0)+
          (Zdg (L - 1) false b ((d:ℤ) - 1 - 1)).card+
          (if a=false then (Zdg (L - 1) true b ((d:ℤ) - 1)).card else 0))*4^L:=by rw [hiU]; ring
     _<=945218*(Zfy L a b false ((d:ℤ) - 1)).card*4^L:=hJ
   ·
    let Rd:Finset ℤ:=(Finset.range 3).image fun dL:ℕ=>(dL:ℤ) - 1
    have haa:=Zaf (L:=L) (by omega) a b ((d:ℤ) - 1) Rd
    have her:17^L=17^13*17^(L - 13):=by rw [<- pow_add,show 13+(L - 13)=L by omega]
    have hbF : ∀ t ≤ 13, ∀ a' b', ∀ d' < 3,
       Zgv ZiQ 13 3 t a' b' d'<=(Zdg t a' b' ((d':ℤ) - 1)).card:=by
     intro t ht a' b' d' hd'
     rw [Zgv,Zal]
     exact Nat.add_le_add
       (ZB 1 3 (by omega) 13 t ht a' b' false d' hd')
       (ZB 1 3 (by omega) 13 t ht a' b' true d' hd')
    have hbD:Disjoint (Finset.Icc 2 13) (Finset.Icc (L - 13) (L - 2)):=by rw [Finset.disjoint_left]; intro t h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hap:Finset.Icc 2 13 ∪ Finset.Icc (L - 13) (L - 2)⊆Finset.Icc 2 (L - 2):=by intro t ht; rw [Finset.mem_union,Finset.mem_Icc,Finset.mem_Icc] at ht; rw [Finset.mem_Icc]; omega
    let fTerm (t : ℕ) : ℕ := ∑ dL ∈ Rd,
     ((Zdg t a true dL).card * (Zdg (L - t) true b ((d : ℤ) - 1 - dL)).card +
      (Zdg t a false dL).card*(Zdg (L - t) false b ((d:ℤ) - 1 - dL - 1)).card+
      (Zdg t a true dL).card*(Zdg (L - t) true b ((d:ℤ) - 1 - dL - 1)).card+
      (Zdg t a false dL).card*(Zdg (L - t) false b ((d:ℤ) - 1 - dL - 2)).card)
    have hcY : ∑ t ∈ Finset.Icc 2 13, (fTerm t + fTerm (L - t)) <=
       ∑ t∈Finset.Icc 2 (L - 2),fTerm t:=by
     have h1:=Finset.sum_le_sum_of_subset hap (f:=fTerm)
     rw [Finset.sum_union hbD] at h1
     have hjQ : ∑ t ∈ Finset.Icc (L - 13) (L - 2), fTerm t =
         ∑ t∈Finset.Icc 2 13,fTerm (L - t):=by
       refine Finset.sum_bij (fun t _=>L - t) ?_ ?_ ?_ ?_
       · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
       · intro t1 h1 t2 h2 ho; rw [Finset.mem_Icc] at h1 h2; omega
       · intro s hs; rw [Finset.mem_Icc] at hs; exact ⟨L - s,Finset.mem_Icc.mpr (by omega),by omega⟩
       · intro t ht; rw [Finset.mem_Icc] at ht; congr 1; omega
     rw [hjQ,<- Finset.sum_add_distrib] at h1
     exact h1
    have hfM : ∀ t ∈ Finset.Icc 2 13,
       (4^t*17^(13 - t))*(∑ dL∈Finset.range 3,Zgg a b d t dL)*17^(L - 13)<=
       945218*(fTerm t+fTerm (L - t))*4^L:=by
     intro t ht
     rw [Finset.mem_Icc] at ht
     have hj7:17^(13 - t)*17^(L - 13)=17^(L - t):=by rw [<- pow_add,show 13 - t+(L - 13)=L - t by omega]
     have h4t:4^L=4^(L - t)*4^t:=by rw [<- pow_add,show L - t+t=L by omega]
     have hj6 : (4 ^ t * 17 ^ (13 - t)) * (∑ dL ∈ Finset.range 3, Zgg a b d t dL) * 17 ^ (L - 13) =
         (∑ dL∈Finset.range 3,Zgg a b d t dL*17^(L - t))*4^t:=by
       calc
            (4 ^ t * 17 ^ (13 - t)) * (∑ dL ∈ Finset.range 3, Zgg a b d t dL) * 17 ^ (L - 13)
           =(∑ dL∈Finset.range 3,Zgg a b d t dL)*(17^(13 - t)*17^(L - 13))*4^t:=by ring
         _=(∑ dL∈Finset.range 3,Zgg a b d t dL*17^(L - t))*4^t:=by rw [hj7,Finset.sum_mul]
     rw [hj6,h4t]
     have hj5 : 945218 * (fTerm t + fTerm (L - t)) * (4 ^ (L - t) * 4 ^ t) =
         (945218*fTerm t*4^(L - t)+945218*fTerm (L - t)*4^(L - t))*4^t:=by ring
     rw [hj5]
     refine Nat.mul_le_mul_right (4^t) ?_
     have hf1 : fTerm t = ∑ dL ∈ Finset.range 3,
         ((Zdg t a true ((dL : ℤ) - 1)).card *
             (Zdg (L - t) true b ((d:ℤ) - 1 - ((dL:ℤ) - 1))).card+
          (Zdg t a false ((dL : ℤ) - 1)).card *
             (Zdg (L - t) false b ((d:ℤ) - 1 - ((dL:ℤ) - 1) - 1)).card+
          (Zdg t a true ((dL : ℤ) - 1)).card *
             (Zdg (L - t) true b ((d:ℤ) - 1 - ((dL:ℤ) - 1) - 1)).card+
          (Zdg t a false ((dL : ℤ) - 1)).card *
             (Zdg (L - t) false b ((d:ℤ) - 1 - ((dL:ℤ) - 1) - 2)).card):=by
       dsimp only [fTerm,Rd]
       exact Finset.sum_image (fun _ _ _ _ h=>by omega)
     have hf2 : fTerm (L - t) = ∑ dR ∈ Finset.range 3,
         ((Zdg (L - t) a true ((dR : ℤ) - 1)).card *
             (Zdg t true b ((d:ℤ) - 1 - ((dR:ℤ) - 1))).card+
          (Zdg (L - t) a false ((dR : ℤ) - 1)).card *
             (Zdg t false b ((d:ℤ) - 1 - ((dR:ℤ) - 1) - 1)).card+
          (Zdg (L - t) a true ((dR : ℤ) - 1)).card *
             (Zdg t true b ((d:ℤ) - 1 - ((dR:ℤ) - 1) - 1)).card+
          (Zdg (L - t) a false ((dR : ℤ) - 1)).card *
             (Zdg t false b ((d:ℤ) - 1 - ((dR:ℤ) - 1) - 2)).card):=by
       dsimp only [fTerm,Rd]
       rw [show L - (L - t)=t by omega]
       exact Finset.sum_image (fun _ _ _ _ h=>by omega)
     have hgX : ∑ dL ∈ Finset.range 3,
         ((if dL<=d+1∧d+1 - dL<3 then Zgv ZiQ 13 3 t a true dL*pfW true b (d+1 - dL) else 0)+
          (if dL<=d∧d - dL<3 then
             Zgv ZiQ 13 3 t a false dL*pfW false b (d - dL)+
             Zgv ZiQ 13 3 t a true dL*pfW true b (d - dL) else 0)+
          (if dL+1<=d∧d - dL - 1<3 then Zgv ZiQ 13 3 t a false dL*pfW false b (d - dL - 1) else 0))*17^(L - t)<=
         945218*fTerm t*4^(L - t):=by
       rw [hf1,Finset.mul_sum,Finset.sum_mul]
       refine Finset.sum_le_sum fun dL hdL=> ?_
       rw [Finset.mem_range] at hdL
       have h1:(if dL<=d+1∧d+1 - dL<3 then
           Zgv ZiQ 13 3 t a true dL*pfW true b (d+1 - dL) else 0)*17^(L - t)<=
           945218 * ((Zdg t a true ((dL : ℤ) - 1)).card *
             (Zdg (L - t) true b ((d:ℤ) - 1 - ((dL:ℤ) - 1))).card)*4^(L - t):=by
         split_ifs with hc
         ·
           have hA := hbF t ht.2 a true dL hdL
           have hB:=hG (L - t) (by omega) (by omega) true b (d+1 - dL) hc.2
           rw [show ((d+1 - dL:ℕ):ℤ) - 1=(d:ℤ) - 1 - ((dL:ℤ) - 1) by omega] at hB
           have:=Nat.mul_le_mul hA hB; linarith
         · simp
       have h2:(if dL<=d∧d - dL<3 then
           Zgv ZiQ 13 3 t a false dL*pfW false b (d - dL)+
           Zgv ZiQ 13 3 t a true dL*pfW true b (d - dL) else 0)*17^(L - t)<=
           945218 * ((Zdg t a false ((dL : ℤ) - 1)).card *
             (Zdg (L - t) false b ((d:ℤ) - 1 - ((dL:ℤ) - 1) - 1)).card+
           (Zdg t a true ((dL : ℤ) - 1)).card *
             (Zdg (L - t) true b ((d:ℤ) - 1 - ((dL:ℤ) - 1) - 1)).card)*4^(L - t):=by
         split_ifs with hc
         ·
           have hA0 := hbF t ht.2 a false dL hdL
           have hA1:=hbF t ht.2 a true dL hdL
           have hB0:=hG (L - t) (by omega) (by omega) false b (d - dL) hc.2
           have hB1:=hG (L - t) (by omega) (by omega) true b (d - dL) hc.2
           have hfZ:((d - dL:ℕ):ℤ) - 1=(d:ℤ) - 1 - ((dL:ℤ) - 1) - 1:=by omega
           rw [hfZ] at hB0 hB1
           have:=Nat.mul_le_mul hA0 hB0
           have:=Nat.mul_le_mul hA1 hB1
           linarith
         · simp
       have h3:(if dL+1<=d∧d - dL - 1<3 then
           Zgv ZiQ 13 3 t a false dL*pfW false b (d - dL - 1) else 0)*17^(L - t)<=
           945218 * ((Zdg t a false ((dL : ℤ) - 1)).card *
             (Zdg (L - t) false b ((d:ℤ) - 1 - ((dL:ℤ) - 1) - 2)).card)*4^(L - t):=by
         split_ifs with hc
         ·
           have hA := hbF t ht.2 a false dL hdL
           have hB:=hG (L - t) (by omega) (by omega) false b (d - dL - 1) hc.2
           rw [show ((d - dL - 1:ℕ):ℤ) - 1=(d:ℤ) - 1 - ((dL:ℤ) - 1) - 2 by omega] at hB
           have:=Nat.mul_le_mul hA hB; linarith
         · simp
       linarith
     have hgV : ∑ dL ∈ Finset.range 3,
         ((if dL<=d+1∧d+1 - dL<3 then pfW a true (d+1 - dL)*Zgv ZiQ 13 3 t true b dL else 0)+
          (if dL<=d∧d - dL<3 then
             pfW a false (d - dL)*Zgv ZiQ 13 3 t false b dL+
             pfW a true (d - dL)*Zgv ZiQ 13 3 t true b dL else 0)+
          (if dL+1<=d∧d - dL - 1<3 then pfW a false (d - dL - 1)*Zgv ZiQ 13 3 t false b dL else 0))*17^(L - t)<=
         945218*fTerm (L - t)*4^(L - t):=by
       rw [hf2]
       exact Zbu L t d a b hd ht.1 ht.2 hiE (hbF t ht.2)
         (hG (L - t) (by omega) (by omega))
     have hd4 : ∑ dL ∈ Finset.range 3, Zgg a b d t dL * 17 ^ (L - t) =
         (∑ dL ∈ Finset.range 3,
           ((if dL<=d+1∧d+1 - dL<3 then Zgv ZiQ 13 3 t a true dL*pfW true b (d+1 - dL) else 0)+
            (if dL<=d∧d - dL<3 then
              Zgv ZiQ 13 3 t a false dL*pfW false b (d - dL)+
              Zgv ZiQ 13 3 t a true dL*pfW true b (d - dL) else 0)+
            (if dL+1<=d∧d - dL - 1<3 then Zgv ZiQ 13 3 t a false dL*pfW false b (d - dL - 1) else 0))*17^(L - t))+
         (∑ dL ∈ Finset.range 3,
           ((if dL<=d+1∧d+1 - dL<3 then pfW a true (d+1 - dL)*Zgv ZiQ 13 3 t true b dL else 0)+
            (if dL<=d∧d - dL<3 then
              pfW a false (d - dL)*Zgv ZiQ 13 3 t false b dL+
              pfW a true (d - dL)*Zgv ZiQ 13 3 t true b dL else 0)+
            (if dL+1<=d∧d - dL - 1<3 then pfW a false (d - dL - 1)*Zgv ZiQ 13 3 t false b dL else 0))*17^(L - t)):=by
       rw [<- Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun dL _=> ?_
       dsimp only [Zgg]
       by_cases c1:dL<=d+1∧d+1 - dL<3<;>
       by_cases c2:dL<=d∧d - dL<3<;>
       by_cases c3:dL+1<=d∧d - dL - 1<3<;>
       simp only [c1,c2,c3,↓reduceIte,and_self]<;>ring
     rw [hd4]; exact Nat.add_le_add hgX hgV
    have hE0 : (if 1 <= d then pfW a false (d - 1) else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) <=
       945218*(Zdg (L - 1) a false ((d:ℤ) - 1 - 1)).card*4^L:=by
     split_ifs with hd1
     ·
       have h1 := hG (L - 1) (by omega) (by omega) a false (d - 1) (by omega)
       rw [show ((d - 1:ℕ):ℤ) - 1=(d:ℤ) - 1 - 1 by omega] at h1
       have hgh:17^12*17^(L - 13)=17^(L - 1):=by rw [<- pow_add,show 12+(L - 13)=L - 1 by omega]
       have h4':4^L=4^(L - 1)*4:=by
         conv_lhs=>rw [show L=(L - 1)+1 by omega,pow_succ]
       calc
            pfW a false (d - 1) * (4 * 17 ^ 12) * 17 ^ (L - 13)
           =pfW a false (d - 1)*17^(L - 1)*4:=by rw [<- hgh]; ring
         _<=945218*(Zdg (L - 1) a false ((d:ℤ) - 1 - 1)).card*4^(L - 1)*4:= Nat.mul_le_mul_right 4 h1
         _=945218*(Zdg (L - 1) a false ((d:ℤ) - 1 - 1)).card*4^L:=by rw [h4']; ring
     · simp
    have hE1 : (if b = false then pfW a true d else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) <=
       945218*(if b=false then (Zdg (L - 1) a true ((d:ℤ) - 1)).card else 0)*4^L:=by
     cases b
     ·
       simp only [↓reduceIte]
       have h1:=hG (L - 1) (by omega) (by omega) a true d hd
       have hgh:17^12*17^(L - 13)=17^(L - 1):=by rw [<- pow_add,show 12+(L - 13)=L - 1 by omega]
       have h4':4^L=4^(L - 1)*4:=by
         conv_lhs=>rw [show L=(L - 1)+1 by omega,pow_succ]
       calc
            pfW a true d * (4 * 17 ^ 12) * 17 ^ (L - 13)
           =pfW a true d*17^(L - 1)*4:=by rw [<- hgh]; ring
         _<=945218*(Zdg (L - 1) a true ((d:ℤ) - 1)).card*4^(L - 1)*4:= Nat.mul_le_mul_right 4 h1
         _=945218*(Zdg (L - 1) a true ((d:ℤ) - 1)).card*4^L:=by rw [h4']; ring
     · simp
    have haE:=Nat.mul_le_mul_right (17^(L - 13)) (ZeB a b ⟨d,hd⟩)
    have hJ:=Nat.mul_le_mul_right (4^L) (Nat.mul_le_mul_left 945218 haa)
    have hhf : (∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
       ∑ dL∈Finset.range 3,Zgg a b d t dL)*17^(L - 13)<=
       945218*(∑ t∈Finset.Icc 2 (L - 2),fTerm t)*4^L:=by
     rw [Finset.sum_mul]
     calc
          ∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
           (∑ dL∈Finset.range 3,Zgg a b d t dL)*17^(L - 13)
         <=∑ t∈Finset.Icc 2 13,945218*(fTerm t+fTerm (L - t))*4^L:= Finset.sum_le_sum hfM
       _=945218*(∑ t∈Finset.Icc 2 13,(fTerm t+fTerm (L - t)))*4^L:=by rw [Finset.mul_sum,Finset.sum_mul]
       _<=945218*(∑ t∈Finset.Icc 2 (L - 2),fTerm t)*4^L:= Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcY)
    calc
        Zjm a b d * 17 ^ L
       =Zjm a b d*17^13*17^(L - 13):=by rw [her]; ring
     _ <= (((if 1 <= d then pfW a false (d - 1) else 0) +
           (if b=false then pfW a true d else 0))*(4*17^12)+
           ∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
             ∑ dL∈Finset.range 3,Zgg a b d t dL)*17^(L - 13):=haE
     _ = (if 1 <= d then pfW a false (d - 1) else 0) * (4 * 17 ^ 12) * 17 ^ (L - 13) +
         (if b=false then pfW a true d else 0)*(4*17^12)*17^(L - 13)+
         (∑ t ∈ Finset.Icc 2 13, (4 ^ t * 17 ^ (13 - t)) *
             ∑ dL∈Finset.range 3,Zgg a b d t dL)*17^(L - 13):=by ring
     _ <= 945218 * (Zdg (L - 1) a false ((d : ℤ) - 1 - 1)).card * 4 ^ L +
         945218*(if b=false then (Zdg (L - 1) a true ((d:ℤ) - 1)).card else 0)*4^L+
         945218*(∑ t∈Finset.Icc 2 (L - 2),fTerm t)*4^L:=by exact Nat.add_le_add (Nat.add_le_add hE0 hE1) hhf
     _ = 945218 * ((Zdg (L - 1) a false ((d : ℤ) - 1 - 1)).card +
         (if b=false then (Zdg (L - 1) a true ((d:ℤ) - 1)).card else 0)+
         ∑ t∈Finset.Icc 2 (L - 2),fTerm t)*4^L:=by ring
     _<=945218*(Zfy L a b true ((d:ℤ) - 1)).card*4^L:=hJ
lemma Zay (a : ℕ) (ha : 12 <= a) :
  8248*17^(a+2)<=945218*(Zdg (a+2) false false 0).card*4^(a+2):=by
 have ⟨h0,h1⟩:=Zck (a+2) (by omega) false false 1 (by omega)
 rw [Zal]
 have hie:((1:ℕ):ℤ) - 1=0:=by norm_num
 rw [hie] at h0 h1
 dsimp only [Zjl,Zjm] at h0 h1
 linarith
lemma Zr (a:ℕ):(a+1)*catalan a<=4^a:=by
 rw [ZC]
 have hle:Nat.choose (2*a) a<=∑ k∈Finset.range (2*a+1),Nat.choose (2*a) k:= Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
 rw [Nat.sum_range_choose,show 2^(2*a)=4^a by rw [pow_mul]; norm_num] at hle
 exact hle
lemma ZbR (b:ℕ):(b+2)*catalan (b+1)=(4*b+2)*catalan b:=by
 have h1:=ZC b
 have h2:=ZC (b+1)
 have hd8:Nat.choose (2*(b+1)) (b+1)=2*Nat.choose (2*b+1) b:=by
  rw [show 2*(b+1)=(2*b+1)+1 by omega,Nat.choose_succ_succ]
  have hb4:Nat.choose (2*b+1) (b+1)=Nat.choose (2*b+1) b:=by rw [show b+1=(2*b+1) - b by omega]; exact Nat.choose_symm (by omega)
  rw [hb4]; ring
 have haa:(b+1)*Nat.choose (2*b+1) b=(2*b+1)*Nat.choose (2*b) b:=by
  have:=Nat.add_one_mul_choose_eq (2*b) b
  have hb4:Nat.choose (2*b+1) (b+1)=Nat.choose (2*b+1) b:=by rw [show b+1=(2*b+1) - b by omega]; exact Nat.choose_symm (by omega)
  rw [hb4] at this; linarith
 nlinarith
def Zgj : ℕ -> ℕ
 | 0=>1
 | n+1=>(4*n+2)*Zgj n / (n+2)
lemma ZeC (n:ℕ):Zgj n=catalan n:=by
 induction n with
 | zero=>simp [Zgj]
 | succ n ih=> rw [Zgj,ih,<- ZbR,Nat.mul_div_right _ (by omega)]
lemma Zff:∀ b,22<=b ->14*(2*b+3)*(b+1)*2^b<=catalan b:=by
 intro b hb
 induction b,hb using Nat.le_induction with
 | base=> rw [<- ZeC]; decide
 | succ b hb ih=>
  have hbm:=ZbR b
  have hbP:2*(b+2)*(2*(b+1)+3)*(b+2)<=(4*b+2)*(2*b+3)*(b+1):=by
   have h1:22*b<=b*b:=by nlinarith
   have h2:22*(b*b)<=b*b*b:=by nlinarith
   nlinarith
  have haa : (b + 2) * (14 * (2 * (b + 1) + 3) * (b + 2) * 2 ^ (b + 1)) <=
    (4*b+2)*(14*(2*b+3)*(b+1)*2^b):=by
   rw [pow_succ']
   have:=Nat.mul_le_mul_right (14*2^b) hbP
   linarith
  have hJ : (b + 2) * (14 * (2 * (b + 1) + 3) * (b + 2) * 2 ^ (b + 1)) <=
    (b+2)*catalan (b+1):=by
   rw [hbm]; exact le_trans haa (Nat.mul_le_mul_left _ ih)
  exact Nat.le_of_mul_le_mul_left hJ (by omega)
lemma Zez:∀ a,125<=a ->294*16*945218*16^a<=8248*17^(a+2):=by
 intro a ha
 induction a,ha using Nat.le_induction with
 | base=>decide
 | succ a _ ih=>
  rw [pow_succ,show a+1+2=(a+2)+1 by omega,pow_succ]
  calc
     294 * 16 * 945218 * (16 ^ a * 16)
    =(294*16*945218*16^a)*16:=by ring
   _<=(8248*17^(a+2))*17:=Nat.mul_le_mul ih (by omega)
   _=8248*(17^(a+2)*17):=by ring
lemma ZeS:∀ a,31<=a ->16*945218*16^a<=8248*17^(a+2):=by
 intro a ha
 induction a,ha using Nat.le_induction with
 | base=>decide
 | succ a _ ih=>
  rw [pow_succ,show a+1+2=(a+2)+1 by omega,pow_succ]
  calc
     16 * 945218 * (16 ^ a * 16)
    =(16*945218*16^a)*16:=by ring
   _<=(8248*17^(a+2))*17:=Nat.mul_le_mul ih (by omega)
   _=8248*(17^(a+2)*17):=by ring
lemma Zbs:∀ a,12<=a ->3*16*945218*16^a<=60*8248*17^(a+2):=by
 intro a ha
 induction a,ha using Nat.le_induction with
 | base=>decide
 | succ a _ ih=>
  rw [pow_succ,show a+1+2=(a+2)+1 by omega,pow_succ]
  calc
     3 * 16 * 945218 * (16 ^ a * 16)
    =(3*16*945218*16^a)*16:=by ring
   _<=(60*8248*17^(a+2))*17:=Nat.mul_le_mul ih (by omega)
   _=60*8248*(17^(a+2)*17):=by ring
lemma Zar:∀ b,22<=b ->840*(b+1)*2^b<=catalan b:=by
 intro b hb
 induction b,hb using Nat.le_induction with
 | base=> rw [<- ZeC]; decide
 | succ b hb ih=>
  have hbm:=ZbR b
  have hbP:2*(b+2)*(b+2)<=(4*b+2)*(b+1):=by nlinarith
  have haa : (b + 2) * (840 * (b + 2) * 2 ^ (b + 1)) <=
    (4*b+2)*(840*(b+1)*2^b):=by
   rw [pow_succ']
   have:=Nat.mul_le_mul_right (840*2^b) hbP
   linarith
  have hJ:(b+2)*(840*(b+2)*2^(b+1))<=(b+2)*catalan (b+1):=by rw [hbm]; exact le_trans haa (Nat.mul_le_mul_left _ ih)
  exact Nat.le_of_mul_le_mul_left hJ (by omega)
lemma Zbc:∀ a,12<=a ->945218*4^(a+2)*catalan a<=8248*17^(a+2):=by
 intro a ha
 induction a,ha using Nat.le_induction with
 | base=> rw [<- ZeC]; decide
 | succ a _ ih=>
  have hiK:catalan (a+1)<=4*catalan a:=by
   have h:=ZbR a
   have hle:(a+2)*catalan (a+1)<=(a+2)*(4*catalan a):=by nlinarith
   exact Nat.le_of_mul_le_mul_left hle (by omega)
  rw [show a+1+2=(a+2)+1 by omega,pow_succ,pow_succ]
  calc
     945218 * (4 ^ (a + 2) * 4) * catalan (a + 1)
    <=945218*(4^(a+2)*4)*(4*catalan a):=Nat.mul_le_mul_left _ hiK
   _=(945218*4^(a+2)*catalan a)*16:=by ring
   _<=(8248*17^(a+2))*17:=Nat.mul_le_mul ih (by omega)
   _=8248*(17^(a+2)*17):=by ring
lemma Zaw :
  ∀ a∈Finset.range 12,Zgj a<=Zgv ZiQ 13 3 (a+2) false false 1:=by
 decide
lemma ZW (a : ℕ) :
  catalan a<=(Zdg (a+2) false false 0).card:=by
 rcases lt_or_ge a 12 with hY | hge
 ·
  have haE := Zaw a (Finset.mem_range.mpr hY)
  rw [ZeC] at haE
  have hd0 : Zgv ZiQ 13 3 (a + 2) false false 1 <=
    (Zdg (a+2) false false 0).card:=by
   rw [Zgv,Zal]
   have h0:=ZB 1 3 (by omega) 13 (a+2) (by omega) false false false 1 (by omega)
   have h1:=ZB 1 3 (by omega) 13 (a+2) (by omega) false false true 1 (by omega)
   have hz:((1:ℕ):ℤ) - ((1:ℕ):ℤ)=0:=by norm_num
   rw [hz] at h0 h1; exact Nat.add_le_add h0 h1
  exact le_trans haE hd0
 ·
  have hpf := Zay a hge
  have h12:=Zbc a hge
  have hJ : 945218 * 4 ^ (a + 2) * catalan a <=
    945218*4^(a+2)*(Zdg (a+2) false false 0).card:=by
   calc
      945218 * 4 ^ (a + 2) * catalan a
     <=8248*17^(a+2):=h12
    _<=945218*(Zdg (a+2) false false 0).card*4^(a+2):=hpf
    _=945218*4^(a+2)*(Zdg (a+2) false false 0).card:=by ring
  exact Nat.le_of_mul_le_mul_left hJ (by positivity)
lemma Zf (a : ℕ) (ha : 12 <= a) :
  (2*a+3)*catalan a<=60*(Zdg (a+2) false false 0).card:=by
 have hpf:=Zay a ha
 have h12:=Zbs a ha
 have hbm:=Zr a
 have h23:(2*a+3)*catalan a<=3*((a+1)*catalan a):=by nlinarith
 have h4:4^a*4^(a+2)=16*16^a:=by rw [<- pow_add,show a+(a+2)=2*a+2 by omega,pow_add,pow_mul]; norm_num; ring
 have hJ : 945218 * 4 ^ (a + 2) * ((2 * a + 3) * catalan a) <=
   945218*4^(a+2)*(60*(Zdg (a+2) false false 0).card):=by
  calc
     945218 * 4 ^ (a + 2) * ((2 * a + 3) * catalan a)
    <=945218*4^(a+2)*(3*((a+1)*catalan a)):=Nat.mul_le_mul_left _ h23
   _<=945218*4^(a+2)*(3*4^a):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hbm)
   _=3*945218*(4^a*4^(a+2)):=by ring
   _=3*16*945218*16^a:=by rw [h4]; ring
   _<=60*8248*17^(a+2):=h12
   _<=60*(945218*(Zdg (a+2) false false 0).card*4^(a+2)):=by have:=Nat.mul_le_mul_left 60 hpf; linarith
   _=945218*4^(a+2)*(60*(Zdg (a+2) false false 0).card):=by ring
 exact Nat.le_of_mul_le_mul_left hJ (by positivity)
lemma ZeJ (n m : ℕ) (h1 : 1 <= m) (h2 : m <= n)
  (hcF:22<=m - 1∨125<=n - m):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 set a:=n - m
 set b:=m - 1
 have hbB:n=a+b+1:=by omega
 have hbn:m=b+1:=by omega
 have hbg:n+2=a+b+3:=by omega
 have hn3:3<=n:=by omega
 have haX:3<n+2 - (a+2) / 2:=by omega
 have hr:2*(2*n+3+m) - 3*(n+3)<(7+1)*(n+2 - (a+2) / 2 - 3):=by omega
 refine Zc (cmax := (a + 2) / 2) (r := 7)
  hn3 h1 h2 haX (by omega) hr ?_
 have hps:=ZE a b (by omega)
 rw [<- hbg,<- hbn] at hps
 refine le_trans ?_ hps
 have heH : 22 <= b -> 2 * 7 * (n + 2) * ZiW a b <=
   (Zdg (a+2) false false 0).card*catalan b:=by
  intro hcC
  rcases le_or_gt a b with hab | hba
  ·
   have hcB := Zm a b
   have hf5:=Zff b hcC
   have hbm:=ZW a
   have hdw:n+2<=2*b+3:=by omega
   calc
      2 * 7 * (n + 2) * ZiW a b
     <=14*(2*b+3)*((b+1)*2^b*catalan a):=by have:=Nat.mul_le_mul (Nat.mul_le_mul_left 14 hdw) hcB; linarith
    _=(14*(2*b+3)*(b+1)*2^b)*catalan a:=by ring
    _<=catalan b*(Zdg (a+2) false false 0).card:=Nat.mul_le_mul hf5 hbm
    _=(Zdg (a+2) false false 0).card*catalan b:=by ring
  ·
   have hcB := Zm a b
   have hf5:=Zar b hcC
   have hjD:=Zf a (by omega)
   have hdw:n+2<=2*a+3:=by omega
   have hJ : 60 * (2 * 7 * (n + 2) * ZiW a b) <=
     60*((Zdg (a+2) false false 0).card*catalan b):=by
    calc
        60 * (2 * 7 * (n + 2) * ZiW a b)
       <=60*(14*(2*a+3)*((b+1)*2^b*catalan a)):=by have:=Nat.mul_le_mul (Nat.mul_le_mul_left 14 hdw) hcB; linarith
     _=((2*a+3)*catalan a)*(840*(b+1)*2^b):=by ring
     _<=(60*(Zdg (a+2) false false 0).card)*catalan b:= Nat.mul_le_mul hjD hf5
     _=60*((Zdg (a+2) false false 0).card*catalan b):=by ring
   exact Nat.le_of_mul_le_mul_left hJ (by omega)
 rcases hcF with hcC | hgv
 · exact heH hcC
 ·
  rcases le_or_gt 22 b with hcC | hl6
  · exact heH hcC
  ·
   have hcB := Zt a b
   have hpf:=Zay a (by omega)
   have hj8:=Zez a hgv
   have hbm:=Zr a
   have hdw:n+2<=2*a+3:=by omega
   have h23:98*(2*a+3)*catalan a<=294*((a+1)*catalan a):=by nlinarith
   have h4:4^a*4^(a+2)=16*16^a:=by rw [<- pow_add,show a+(a+2)=2*a+2 by omega,pow_add,pow_mul]; norm_num; ring
   have h98:98*(2*a+3)*catalan a<=(Zdg (a+2) false false 0).card:=by
    have hJ : 945218 * 4 ^ (a + 2) * (98 * (2 * a + 3) * catalan a) <=
       945218*4^(a+2)*(Zdg (a+2) false false 0).card:=by
     calc
          945218 * 4 ^ (a + 2) * (98 * (2 * a + 3) * catalan a)
         <=945218*4^(a+2)*(294*((a+1)*catalan a)):=Nat.mul_le_mul_left _ h23
       _<=945218*4^(a+2)*(294*4^a):= Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 294 hbm)
       _=294*945218*(4^a*4^(a+2)):=by ring
       _=294*16*945218*16^a:=by rw [h4]; ring
       _<=8248*17^(a+2):=hj8
       _<=945218*(Zdg (a+2) false false 0).card*4^(a+2):=hpf
       _=945218*4^(a+2)*(Zdg (a+2) false false 0).card:=by ring
    exact Nat.le_of_mul_le_mul_left hJ (by positivity)
   calc
      2 * 7 * (n + 2) * ZiW a b
     <=14*(2*a+3)*(7*catalan a*catalan b):=by have:=Nat.mul_le_mul (Nat.mul_le_mul_left 14 hdw) hcB; linarith
    _=(98*(2*a+3)*catalan a)*catalan b:=by ring
    _<=(Zdg (a+2) false false 0).card*catalan b:=Nat.mul_le_mul_right _ h98
lemma Zbi (a b : ℕ) :
  (a+1)*(a+b+2)*ZiW (a+1) b=(2*a+b+2)*(2*a+b+1)*ZiW a b:=by
 have h1:=ZX a b
 have h2:=ZX (a+1) b
 have hhM : (a + 1) * Nat.choose (2 * a + b + 1) (a + 1) =
   (a+b+1)*Nat.choose (2*a+b+1) a:=by
  have:=Nat.choose_succ_right_eq (2*a+b+1) a
  rw [show 2*a+b+1 - a=a+b+1 by omega] at this; linarith
 have hcy : (a + b + 1) * Nat.choose (2 * a + b + 1) a =
   (2*a+b+1)*Nat.choose (2*a+b) a:=by
  have:=Nat.add_one_mul_choose_eq (2*a+b) (a+b)
  have hs1:Nat.choose (2*a+b+1) (a+b+1)=Nat.choose (2*a+b+1) a:=by
   have h:=Nat.choose_symm (show a+b+1<=2*a+b+1 by omega)
   rw [show 2*a+b+1 - (a+b+1)=a by omega] at h
   exact h.symm
  have hs2:Nat.choose (2*a+b) (a+b)=Nat.choose (2*a+b) a:=by
   have h:=Nat.choose_symm (show a+b<=2*a+b by omega)
   rw [show 2*a+b - (a+b)=a by omega] at h
   exact h.symm
  rw [hs1,hs2] at this; linarith
 have hjO : (a + 1) * Nat.choose (2 * a + b + 2) (a + 1) =
   (2*a+b+2)*Nat.choose (2*a+b+1) a:=by
  have:=Nat.add_one_mul_choose_eq (2*a+b+1) a
  linarith
 have hZ:ZiW (a+1) b*(a+b+2)=(b+1)*Nat.choose (2*a+b+2) (a+1):=by simpa [show a+1+b+1=a+b+2 by omega,show 2*(a+1)+b=2*a+b+2 by omega] using h2
 have hfT:0<a+b+1:=by omega
 apply Nat.eq_of_mul_eq_mul_right hfT
 calc
    (a + 1) * (a + b + 2) * ZiW (a + 1) b * (a + b + 1)
   =(a+1)*(ZiW (a+1) b*(a+b+2))*(a+b+1):=by ring
  _=(b+1)*((a+1)*Nat.choose (2*a+b+2) (a+1))*(a+b+1):=by rw [hZ]; ring
  _=(b+1)*(2*a+b+2)*((a+b+1)*Nat.choose (2*a+b+1) a):=by rw [hjO]; ring
  _=(2*a+b+2)*(2*a+b+1)*((b+1)*Nat.choose (2*a+b) a):=by rw [hcy]; ring
  _=(2*a+b+2)*(2*a+b+1)*ZiW a b*(a+b+1):=by rw [<- h1]; ring
def ZhN : ℕ -> ℕ -> ℕ
 | 0,_=>1
 | a+1,b=>(2*a+b+2)*(2*a+b+1)*ZhN a b / ((a+1)*(a+b+2))
lemma ZeV (a b:ℕ):ZhN a b=ZiW a b:=by
 induction a with
 | zero=>simp [ZhN,ZaU]
 | succ a ih=> rw [ZhN,ih,<- Zbi,Nat.mul_div_right _ (by positivity)]
def ZiS (a b:ℕ):Bool:=
 let n:=a+b+1
 let m:=b+1
 let k:=n+2
 let cmax:=(a+2) / 2
 let dmin:=k - cmax
 let r:=(k+2*m - 5) / (dmin - 3)
 decide (12<=a) && decide (3<dmin) && decide (0< r) &&
 decide (945218 * 4 ^ (a + 2) * (2 * r * k * ZhN a b) <=
  8248*17^(a+2)*Zgj b)
lemma ZfW {n m : ℕ} (h1 : 1 <= m) (h2 : m <= n) (hok : ZiS (n - m) (m - 1) = true) :
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 set a:=n - m; set b:=m - 1
 have hbB:n=a+b+1:=by omega
 have hbn:m=b+1:=by omega
 have hbg:n+2=a+b+3:=by omega
 simp only [ZiS,Bool.and_eq_true,decide_eq_true_eq] at hok
 rcases hok with ⟨⟨⟨he7,hdX⟩,hbO⟩,hbh⟩
 set cmax:=(a+2) / 2
 set dmin:=(a+b+1+2) - cmax
 set r:=(a+b+1+2+2*(b+1) - 5) / (dmin - 3)
 have haX:3<n+2 - cmax:=by omega
 have hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3):=by
  have hb8:=Nat.lt_mul_div_succ (n+2+2*m - 5) (show 0<n+2 - cmax - 3 by omega)
  have hU:2*(2*n+3+m) - 3*(n+3)=n+2+2*m - 5:=by omega
  have hZ:(n+2+2*m - 5) / (n+2 - cmax - 3)=r:=by dsimp only [r,dmin]; congr 1<;>omega
  rw [hZ] at hb8; linarith
 refine Zc (cmax:=cmax) (r:=r) (by omega) h1 h2 haX hbO hr ?_
 have hps:=ZE a b (by omega)
 rw [<- hbg,<- hbn] at hps
 refine le_trans ?_ hps
 rw [ZeV,ZeC] at hbh
 have hpf:=Zay a he7
 have hJ : 945218 * 4 ^ (a + 2) * (2 * r * (n + 2) * ZiW a b) <=
   945218*4^(a+2)*((Zdg (a+2) false false 0).card*catalan b):=by
  calc
     945218 * 4 ^ (a + 2) * (2 * r * (n + 2) * ZiW a b)
    =945218*4^(a+2)*(2*r*(a+b+1+2)*ZiW a b):=by rw [<- hbB]
   _<=8248*17^(a+2)*catalan b:=hbh
   _<=(945218*(Zdg (a+2) false false 0).card*4^(a+2))*catalan b:= Nat.mul_le_mul_right _ hpf
   _=945218*4^(a+2)*((Zdg (a+2) false false 0).card*catalan b):=by ring
 exact Nat.le_of_mul_le_mul_left hJ (by positivity)
def ZiL (a b:ℕ):Bool:=
 let n:=a+b+1
 let m:=b+1
 let k:=n+2
 let cmax:=(a+2) / 2
 let dmin:=k - cmax
 let r:=(k+2*m - 5) / (dmin - 3)
 decide (a<=11) && decide (2<=a+b) && decide (3<dmin) && decide (0< r) &&
 decide (2*r*k*ZhN a b<=Zgv ZiQ 13 3 (a+2) false false 1*Zgj b)
lemma Zgf {n m : ℕ} (h1 : 1 <= m) (h2 : m <= n) (hok : ZiL (n - m) (m - 1) = true) :
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 set a:=n - m; set b:=m - 1
 have hbB:n=a+b+1:=by omega
 have hbn:m=b+1:=by omega
 have hbg:n+2=a+b+3:=by omega
 simp only [ZiL,Bool.and_eq_true,decide_eq_true_eq] at hok
 rcases hok with ⟨⟨⟨⟨hl9,hf8⟩,hdX⟩,hbO⟩,hbh⟩
 set cmax:=(a+2) / 2
 set dmin:=(a+b+1+2) - cmax
 set r:=(a+b+1+2+2*(b+1) - 5) / (dmin - 3)
 have haX:3<n+2 - cmax:=by omega
 have hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3):=by
  have hb8:=Nat.lt_mul_div_succ (n+2+2*m - 5) (show 0<n+2 - cmax - 3 by omega)
  have hU:2*(2*n+3+m) - 3*(n+3)=n+2+2*m - 5:=by omega
  have hZ:(n+2+2*m - 5) / (n+2 - cmax - 3)=r:=by dsimp only [r,dmin]; congr 1<;>omega
  rw [hZ] at hb8; linarith
 refine Zc (cmax:=cmax) (r:=r) (by omega) h1 h2 haX hbO hr ?_
 have hps:=ZE a b hf8
 rw [<- hbg,<- hbn] at hps
 refine le_trans ?_ hps
 rw [ZeV,ZeC] at hbh
 have hd0 : Zgv ZiQ 13 3 (a + 2) false false 1 <=
   (Zdg (a+2) false false 0).card:=by
  rw [Zgv,Zal]
  have h0:=ZB 1 3 (by omega) 13 (a+2) (by omega) false false false 1 (by omega)
  have hU:=ZB 1 3 (by omega) 13 (a+2) (by omega) false false true 1 (by omega)
  have hz:((1:ℕ):ℤ) - ((1:ℕ):ℤ)=0:=by norm_num
  rw [hz] at h0 hU; exact Nat.add_le_add h0 hU
 have hle : 2 * r * (n + 2) * ZiW a b <=
   Zgv ZiQ 13 3 (a+2) false false 1*catalan b:=by
  simpa [<- hbB] using hbh
 exact le_trans hle (Nat.mul_le_mul_right _ hd0)
lemma Zas :
  ∀ a∈Finset.Icc 44 124,∀ b∈Finset.range 22,ZiS a b=true:=by
 decide
lemma Zaq :
  ∀ a ∈ Finset.range 44, ∀ b ∈ Finset.Icc 9 21,
   (if 12<=a then ZiS a b else ZiL a b)=true:=by
 decide
def Zfj (M L:ℕ) (row:List ℕ) (b:ℕ):Bool:=
 let k:=L+1
 let n:=L - 1
 let m:=b+1
 let a:=n - m
 let p00:=if 1+b<M then
   row.getD (ZiY M false false false (1+b)) 0+
   row.getD (ZiY M false false true (1+b)) 0
  else 0
 let p10:=if 2+b<M then row.getD (ZiY M true false true (2+b)) 0
  else 0
 let bal:=ZhN a b
 let cmax1:=(k - 1) / 2
 let dmin1:=k - cmax1
 let r1:=(k+2*m - 5) / (dmin1 - 3)
 let ok1:=decide (3<dmin1) && decide (0< r1) && decide (2*r1*k*bal<=p00)
 let cmax2:=k / 2
 let dmin2:=k - cmax2
 let r2:=(k+2*m - 5) / (dmin2 - 3)
 let ok2:=decide (3<dmin2) && decide (0< r2) && decide (2*r2*k*bal<=p00+2*p10)
 ok1 || ok2
def ZhI (n m:ℕ):Bool:=
 (n==6 && m==1) || (n==6 && m==2) || (n==7 && m==1) ||
 (n==8 && m==1) || (n==10 && m==1)
def ZeU (M L:ℕ) (row:List ℕ):Bool:=
 if L<7 then true
 else
  let n:=L - 1
  (List.range 9).all fun b=>
   let m:=b+1
   if n< m then true
   else if ZhI n m then true
   else if 12<=n - m && ZiS (n - m) b then true
   else Zfj M L row b
def ZfS (M : ℕ) : ℕ -> List (List ℕ) -> Bool
 | _,[]=>true
 | L,row::rest=>ZeU M L row && ZfS M (L - 1) rest
lemma ZaP (M : ℕ) : ∀ N tbl, ZfS M N tbl = true ->
  ∀ L≤N,N<tbl.length ->ZeU M L (tbl.getD (N - L) [])=true:=by
 intro N
 induction N with
 | zero=>
  intro tbl h L hL hbe
  cases tbl with
  | nil=>simp at hbe
  | cons row rest=>
   have hL0:L=0:=by omega
   subst hL0
   simp only [ZfS,Bool.and_eq_true] at h
   simpa using h.1
 | succ N ih=>
  intro tbl h L hL hbe
  cases tbl with
  | nil=>simp at hbe
  | cons row rest=>
   simp only [ZfS,Nat.add_sub_cancel,Bool.and_eq_true] at h
   rcases lt_or_eq_of_le hL with hY | rfl
   ·
    rw [show N + 1 - L = (N - L) + 1 by omega, List.getD_cons_succ]
    exact ih rest h.2 L (by omega) (by simp at hbe; omega)
   · simp [h.1]
def Zbf (D M L lo len:ℕ) (row:List ℕ) (prev:List (List ℕ)):Bool:=
 (List.range len).all fun off=>
  let idx:=lo+off
  let d:=idx%M
  let q:=idx / M
  let hl:=q%2==1
  let b:=(q / 2)%2==1
  let a:=(q / 4)%2==1
  decide (row.getD idx 0=Zgl D M (L - 1) L prev a b hl d)
def ZfR (D M L:ℕ) (row:List ℕ) (prev:List (List ℕ)):Bool:= Zbf D M L 0 (8*M) row prev
lemma ZP (D M L lo len1 len2 : ℕ) (row : List ℕ) (prev : List (List ℕ))
  (h1:Zbf D M L lo len1 row prev=true)
  (h2:Zbf D M L (lo+len1) len2 row prev=true):
  Zbf D M L lo (len1+len2) row prev=true:=by
 simp only [Zbf,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h1 h2 ⊢
 intro off hjB
 by_cases hY:off<len1
 · exact h1 off hY
 ·
  have := h2 (off - len1) (by omega)
  rwa [show lo+len1+(off - len1)=lo+off by omega] at this
lemma ZaY (D M L q : ℕ) (hq : 4 * q = 8 * M) (row : List ℕ) (prev : List (List ℕ))
  (h0:Zbf D M L 0 q row prev=true)
  (h1:Zbf D M L q q row prev=true)
  (h2:Zbf D M L (2*q) q row prev=true)
  (h3:Zbf D M L (3*q) q row prev=true):
  ZfR D M L row prev=true:=by
 dsimp only [ZfR]
 rw [<- hq]
 have h01:=ZP D M L 0 q q row prev h0 (by simpa using h1)
 have h02 := ZP D M L 0 (q + q) q row prev h01
  (by rwa [show 0+(q+q)=2*q by omega])
 have h03 := ZP D M L 0 (q + q + q) q row prev h02
  (by rwa [show 0+(q+q+q)=3*q by omega])
 rwa [show q+q+q+q=4*q by omega] at h03
lemma ZaN (D M L q : ℕ) (hq : 2 * q = 8 * M) (row : List ℕ) (prev : List (List ℕ))
  (h0:Zbf D M L 0 q row prev=true)
  (h1:Zbf D M L q q row prev=true):
  ZfR D M L row prev=true:=by
 dsimp only [ZfR]
 rw [<- hq]
 have h01:=ZP D M L 0 q q row prev h0 (by simpa using h1)
 rwa [show q+q=2*q by omega] at h01
lemma Zbb {D M N : ℕ} (hM : 0 < M) {row : List ℕ} {prev : List (List ℕ)}
  (h:ZfR D M (N+1) row prev=true)
  (a b hl:Bool) {d:ℕ} (hd:d<M):
  ZiM (row :: prev) (N + 1) M (N + 1) a b hl d =
   Zgl D M N (N+1) prev a b hl d:=by
 simp only [ZfR, Zbf, List.all_eq_true, List.mem_range,
  decide_eq_true_eq,Nat.add_sub_cancel,Nat.zero_add] at h
 have hY:ZiY M a b hl d<8*M:=by dsimp only [ZiY]; cases a<;>cases b<;>cases hl<;>simp<;>omega
 have ho:=h (ZiY M a b hl d) hY
 simp only [ZiM,Nat.sub_self,List.getD_cons_zero]
 rw [ho]
 have hcw : ZiY M a b hl d =
   ((if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0))*M+d:=by
  dsimp only [ZiY]; cases a<;>cases b<;>cases hl<;>simp<;>ring
 have hed:ZiY M a b hl d%M=d:=by rw [hcw,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hd]
 have hq : ZiY M a b hl d / M =
   (if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0):=by
  rw [hcw,Nat.mul_comm,Nat.mul_add_div hM,Nat.div_eq_of_lt hd,add_zero]
 have ha:((ZiY M a b hl d / M / 4)%2==1)=a:=by rw [hq]; cases a<;>cases b<;>cases hl<;>decide
 have hb:((ZiY M a b hl d / M / 2)%2==1)=b:=by rw [hq]; cases a<;>cases b<;>cases hl<;>decide
 have hh:((ZiY M a b hl d / M)%2==1)=hl:=by rw [hq]; cases a<;>cases b<;>cases hl<;>decide
 rw [hed,ha,hb,hh]
def Zie (D M : ℕ) : ℕ -> List (List ℕ) -> Bool
 | 0,[row0]=>row0==List.replicate (8*M) 0
 | L+1,row::prev=>ZfR D M (L+1) row prev && Zie D M L prev
 | _,_=>false
def ZeH (D M : ℕ) : ℕ -> ℕ -> List (List ℕ) -> Bool
 | _,0,_=>true
 | L+1,k+1,row::prev=>ZfR D M (L+1) row prev && ZeH D M L k prev
 | _,_+1,_=>false
lemma ZaD (D M : ℕ) : ∀ k L tbl,
  k<=L ->
  ZeH D M L k tbl=true ->
  Zie D M (L - k) (tbl.drop k)=true ->
  Zie D M L tbl=true:=by
 intro k
 induction k with
 | zero=>
  intro L tbl _ _ h2
  simpa using h2
 | succ k ih=>
  intro L tbl hk h1 h2
  cases L with
  | zero=>omega
  | succ L=>
   cases tbl with
   | nil=>simp [ZeH] at h1
   | cons row prev=>
    simp only [ZeH,Bool.and_eq_true] at h1
    simp only [Zie,Bool.and_eq_true]
    refine ⟨h1.1,ih L prev (by omega) h1.2 ?_⟩
    simpa [Nat.succ_sub_succ] using h2
lemma ZeG (D M L : ℕ) (row : List ℕ) (prev : List (List ℕ))
  (h1:ZfR D M (L+1) row prev=true)
  (h2:Zie D M L prev=true):
  Zie D M (L+1) (row::prev)=true:=by
 simp [Zie,h1,h2]
lemma ZN (D M : ℕ) (hM : 0 < M) :
  ∀ N tbl, Zie D M N tbl = true ->
   ∀ L ≤ N, ∀ a b hl, ∀ d < M,
    ZiM tbl N M L a b hl d<=(Zfy L a b hl ((d:ℤ) - D)).card:=by
 intro N
 induction N with
 | zero=>
  intro tbl hQ L hL a b hl d _
  have hL0:L=0:=by omega
  subst hL0
  cases tbl with
  | nil=>simp [Zie] at hQ
  | cons row0 rest=>
   cases rest with
   | cons _ _=>simp [Zie] at hQ
   | nil=>
    simp only [Zie,beq_iff_eq] at hQ
    subst hQ
    simp only [ZiM,Nat.sub_self,List.getD_cons_zero]
    by_cases hY:ZiY M a b hl d<8*M
    · rw [List.getD_eq_getElem _ _ (by simp [hY])]; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
 | succ N ih=>
  intro tbl hQ L hL a b hl d hd
  cases tbl with
  | nil=>simp [Zie] at hQ
  | cons row prev=>
   simp only [Zie,Bool.and_eq_true] at hQ
   rcases lt_or_eq_of_le hL with hY | rfl
   ·
    rw [Zds (by omega)]
    exact ih prev hQ.2 L (by omega) a b hl d hd
   · rw [Zbb hM hQ.1 a b hl hd]; exact Zz D M N prev (ih prev hQ.2) a b hl hd
def Zim:List ℕ:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def Zia:List ℕ:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def Zij:List ℕ:=[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def Ziy:List ℕ:=[0,2,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
def ZiA:List ℕ:=[1,6,7,2,0,0,0,0,0,0,0,3,7,3,0,0,0,0,0,0,0,4,6,2,0,0,0,0,0,0,0,1,5,3,0,0,0,0,0,0,0,3,5,2,0,0,0,0,0,0,0,2,6,3,0,0,0,0,0,0,0,2,4,2,0,0,0,0,0,0,0,1,4,3,0,0,0,0,0,0]
def Zin:List ℕ:=[3,21,37,24,5,0,0,0,0,0,0,10,34,33,9,0,0,0,0,0,1,12,27,21,5,0,0,0,0,0,0,4,21,27,9,0,0,0,0,0,1,10,23,19,5,0,0,0,0,0,0,6,25,29,9,0,0,0,0,0,0,5,16,16,5,0,0,0,0,0,0,2,15,23,9,0,0,0,0,0]
def ZiC:List ℕ:=[10,75,179,185,85,14,0,0,0,0,1,35,152,230,139,28,0,0,0,0,3,39,118,144,76,14,0,0,0,0,0,14,87,165,120,28,0,0,0,0,3,34,102,128,71,14,0,0,0,0,0,19,103,181,125,28,0,0,0,0,1,17,64,96,62,14,0,0,0,0,0,8,57,126,106,28,0,0,0,0]
def Zix:List ℕ:=[33,277,827,1180,863,308,42,0,0,0,5,130,659,1342,1281,562,90,0,0,0,12,138,505,842,701,280,42,0,0,0,1,52,354,883,991,500,90,0,0,0,11,121,441,746,639,266,42,0,0,0,2,69,418,979,1053,514,90,0,0,0,3,56,258,514,505,238,42,0,0,0,0,25,217,627,797,452,90,0,0,0]
def Zik:List ℕ:=[120,1053,3731,6786,6872,3884,1134,132,0,0,24,496,2826,7161,9353,6481,2232,297,0,0,41,501,2151,4522,5171,3252,1044,132,0,0,5,196,1452,4411,6674,5253,2025,297,0,0,38,445,1893,4008,4666,3014,1002,132,0,0,8,252,1710,4925,7179,5491,2067,297,0,0,13,203,1049,2584,3417,2472,912,132,0,0,2,98,852,2954,5014,4380,1860,297,0,0]
def Zib:List ℕ:=[442,4100,16634,36616,47508,37162,17097,4224,429,0,100,1939,12090,36274,59972,57170,31006,8789,1001,0,159,1896,9155,23088,33589,29062,14643,3927,429,0,25,764,5988,21219,40168,43063,25947,8085,1001,0,144,1693,8106,20504,30172,26590,13731,3795,429,0,40,967,7037,23803,43585,45535,26859,8217,1001,0,46,743,4300,12536,20778,20350,11574,3498,429,0,8,360,3379,13581,28583,33723,22207,7513,1001,0]
def Zhv:List ℕ:=[1693,16278,73709,189506,299662,300796,191242,74129,15873,1430,422,7713,51765,177920,354364,430520,321655,143088,34463,3432,598,7326,39063,114150,201148,222162,154009,64614,14872,1430,107,3012,24905,99792,225444,305586,251902,122573,32032,3432,542,6581,34763,101614,180370,201812,142435,61116,14443,1430,161,3757,29205,112328,246222,325936,263476,126071,32461,3432,184,2844,17803,59450,118064,145882,112715,52602,13442,1430,43,1424,13657,61506,153484,227434,203568,106986,30030,3432]
def ZgX:List ℕ:=[6575,65649,325761,953064,1773980,2176566,1776195,949762,317889,60060,1737,31139,222237,854412,1981642,2922298,2790801,1709778,644111,134862,2356,28968,167272,552350,1139516,1531224,1356928,782716,280995,56628,464,12094,104336,462740,1207834,1974180,2068043,1378989,561717,126360,2115,26106,149465,492900,1021452,1385342,1244213,730114,267553,55198,691,14950,122143,522190,1325898,2120062,2180758,1431591,575159,127790,705,11043,74306,277910,640534,954340,933659,593098,234091,51766,176,5577,55770,276400,792386,1408272,1593460,1142025,497835,119288]
def ZhR:List ℕ:=[26068,268299,1438584,4696462,10030510,14540648,14522422,9963400,4592042,1339910,7210,127238,957227,4044787,10657616,18444398,21461575,16826558,8721544,2847598,9278,116272,719146,2633394,6203632,9808826,10599519,7819634,3855631,1196754,1947,49059,440229,2126549,6263717,11947755,15173814,12891303,7198269,2518698,8312,105100,644786,2355474,5563098,8854486,9665860,7226536,3621540,1156922,2826,60169,514571,2404469,6904251,12902095,16107473,13484401,7432360,2570464,2820,43882,312670,1286698,3362440,5852754,6930375,5586676,3004417,1025700,780,22494,230546,1236590,3981334,8220777,11228465,10210664,6079021,2259686]
def ZgY:List ℕ:=[104585,1108655,6355174,22801254,54798819,91537226,108226777,90917252,53727908,21228480,29845,525227,4137662,18958410,55701396,110369717,151345445,144859738,96115138,43111590,37319,473478,3104512,12423940,32791843,59525926,75899418,68360631,43107961,18054738,8222,201329,1869272,9715815,31725017,68949246,102754487,106161002,75622253,36258732,33278,428815,2791348,11137060,29429375,53673172,68969043,62773955,40103544,17501094,11806,245519,2182180,11002639,35087485,74802000,109684862,111747678,78626670,37284432,11225,176556,1324706,5919318,17227292,34223930,47529914,46484270,31764837,14769352,3238,91072,961273,5520553,19620469,45983439,73431771,80918317,61255357,31112832]
def ZhO:List ℕ:=[425033,4624826,28102885,109479684,291578739,550567192,751880748,748497515,541634682,268968642,124309,2187020,17947977,88236981,284904021,634289570,1000215357,1130936095,916971288,526051182,151076,1949249,13455123,58173879,169487815,346631172,509009079,541833482,417384873,218925868,34495,833110,7983155,44223119,157878569,383889006,655444756,797240629,691837713,423382310,134430,1768312,12126718,52252500,152259879,312407158,461479165,495349212,385620036,214183116,48849,1011024,9309151,50143466,175106325,418113020,702974670,843724899,723602550,438163596,45541,720348,5648591,27113539,86656615,192992032,307129077,353175538,293251847,173043684,13770,374115,4042364,24624337,95326349,249118452,454336848,587642270,540359499,349383384]
def Zhb:List ℕ:=[1743645,19449675,124442043,521269818,1519678649,3194834370,4945131601,5694206376,4885425762,2905972506,519212,9175171,78117021,408608126,1433191557,3532469778,6286834427,8196335172,7861700964,5507840928,618997,8104757,58535929,270899501,860864798,1954333894,3244082208,3984705253,3631291427,2273957832,145366,3475701,34270818,200805127,775204762,2078920764,3992763861,5582930672,5715509059,4264915470,549342,7361188,52862708,243767527,774199425,1761339522,2936952867,3631529715,3338039580,2253625794,204057,4201668,39925631,227925339,861866025,2271914542,4299893202,5936106210,6008760906,4438443144,185571,2967930,24220637,123835276,429763382,1057886562,1894974013,2503527946,2448296697,1751530764,57638,1546514,17115132,109833124,458235232,1316830142,2694057278,3995120817,4322905623,3400314306]
def ZhM:List ℕ:=[7217924,82376190,551897588,2465995899,7790728142,18013321620,31132222455,40698904407,40422911904,27853009098,2179904,38746449,341084657,1885292100,7116009224,19188194536,37976531689,56036727627,62078473002,51417348914,2554086,33974397,255556098,1256415007,4312602944,10738098200,19854252835,27626036380,29085953037,21037518858,613032,14597125,147809029,910456384,3766931447,11014243583,23454484526,37018202703,43661876358,38478488359,2262857,30887703,231183910,1132437008,3882748150,9680174354,17959270176,25122507576,26637668274,21160940160,852930,17587612,172056854,1034328833,4196730711,12072151171,25349465183,39521731507,46110173055,40240565515,764363,12344821,104387205,564511375,2107774188,5669324218,11270100727,16804481994,18914436411,15885673788,243517,6449955,72923251,490126853,2184908392,6827520157,15449303183,25800046241,32091395811,29753059587]
def ZhF:List ℕ:=[30101227,351052636,2451674481,11607766796,39409655397,99210044230,189140737166,276598798316,312225423784,243173248593,9188870,164575759,1493752862,8675617303,34966048959,102150126869,222158132445,365598417325,459245078273,439008819327,10624953,143456667,1119373958,5809783138,21366608519,57778023732,117580529295,182648900490,218150960287,177902569987,2595298,61684621,640185462,4124555883,18155070924,57335385848,133803772822,234957048182,313527923111,318710634746,9397828,130520467,1014104884,5244270244,19258025365,52108253522,106310270300,165844386178,199237016940,181771742918,3586456,74116716,744680814,4689250406,20263078263,63004900671,145073967753,251761555630,332442362382,334761066278,3167118,51738640,451936649,2570236518,10246405782,29831876174,65061079144,107952976444,137392068478,132263836612,1026705,27061361,312384540,2188893686,10352564444,34856893544,86248342989,159915124479,224591379081,239780557337]
def Zgs:List ℕ:=[126391097,1504236489,10909091842,54425410355,197185092754,535922997401,1115804834393,1803544389442,2280108163298,1970185379173,38908388,702660659,6560040969,39846343478,170374642432,534901882824,1265817349821,2295758559558,3222552868644,3490075535445,44475435,609546080,4917915583,26805593089,104911882234,305572201730,677722258309,1161449730793,1551048836966,1400336482080,11017265,262067771,2783333048,18677603226,86929653683,294206964364,745262393193,1439079533489,2141532913332,2465752265660,39290097,554918492,4461055738,24228811442,94659088455,275735875455,612659040710,1053496085252,1413667717698,1453652569977,15129128,314133769,3235651648,21248639772,97177383840,324040273686,810324459915,1547032927142,2278925103646,2600089571090,13220251,218361539,1964700708,11693898441,49456018464,154635089023,366497711697,668990250789,949284832070,1028292088131,4351226,114258920,1344738946,9785056722,48811920264,175741231217,471061799336,958645235017,1498776072896,1809902668304]
def ZgT:List ℕ:=[533852479,6476900542,48621377117,254395721698,977708235000,2848485224467,6422463492206,11360379249254,15894646373376,15016664087627,165405064,3013963019,28884282027,182757922353,824482182509,2762884641256,7056098837754,13965727227410,21648496342706,26173905889219,187323097,2604465956,21667358858,123475320373,511333902177,1593058821587,3818968563646,7149925474486,10551074587850,10396865254473,46936614,1118879634,12143056802,84571654523,414045285514,1491875016121,4069304809211,8557830250240,14037482618122,18044349437879,165299485,2372196633,19676029959,111740886644,461831489019,1438384615411,3452447064439,6480925133214,9601963980942,10962921946560,64115907,1338421198,14108857034,96268550205,463507953563,1646519454855,4435811008588,9226825487400,14986770293630,19095014213473,55492700,927106551,8572862482,53184444946,237324732232,791620702011,2022763817596,4023513915784,6293111014580,7558670498038,18474328,484900957,5813830580,43789429628,229253236095,876980730634,2526579513969,5590376130202,9618387505174,12952317568840]
def Zgt:List ℕ:=[2267094133,28009595969,217049959903,1186176693607,4811202958997,14934275362086,36205015756110,69499189720868,106552997680791,108791648852961,705944275,12982246257,127486670479,837409093343,3967329275936,14108027497092,38614536538594,82720536045240,140221095629496,187005206044715,793127696,11183443389,95709883940,568084501225,2476984861548,8205493972013,21112926672332,42828306648743,69160129019292,73540759965202,200590618,4798015290,53144873360,382985691029,1963648212112,7490535151358,21851802767348,49646499388535,88901969001896,126090257299164,699257543,10190121104,86996522705,514659303195,2239344061560,7413560283232,19089932195683,38804668806624,62869249192746,78733712692928,272709960,5729165239,61719369053,436178537892,2201001975014,8282209816460,23874629477664,53670061695258,95195127858778,133863942547474,234259711,3957605301,37533761250,241857390556,1133426162587,4010313025399,10973207210565,23596029097583,40296312930698,53029771898324,78742665,2068023037,25234222694,196184847862,1073395624685,4339066461110,13347435277415,31855679507017,59745377672622,88687066848088]
def ZhH:List ℕ:=[9674171150,121603536030,970422902258,5519962233433,23524673874917,77391234671467,200496478522487,414709136421472,690922138675393,755168603448365,3023907300,56132423406,563953738381,3834458926509,19000686004799,71343017157334,208032254175971,478977608969864,880594048391354,1282623996636405,3374743727,48235028025,423789047785,2611362812657,11937591514296,41833476960955,114837080558048,250636621754180,439265661509874,499409954031966,860072833,20658023228,233264904856,1734843656037,9280037637697,37296741158158,115694255846580,282026817560252,546880687726556,847502685962658,2973038408,43964880634,385528472608,2368122417332,10802118021883,37820835094111,103861855153882,227039278060812,398993819076395,542570948207963,1164474270,24628411546,270789281516,1976705084319,10413565901671,41307329467577,126667875230855,305623249204360,587177648505122,902420249659737,993718314,16975176993,164836215979,1099924949554,5391703265914,20136662197031,58660758563051,135439535476958,250536904058466,357693115285554,336566657,8857853387,109913605298,879952216503,5013317577606,21315360915621,69612759071406,178004971718520,361028213995052,585126162257108]
def Zhw:List ℕ:=[41464002674,529816611582,4345135438518,25647191203903,114402794430789,397055651501060,1093415964116356,2422055653860088,4353794649699337,5054299985019217,12997934806,243549329092,2499948511077,17549922843849,90641089915485,357797464586460,1105793790392276,2719993894614468,5385728819970057,8496053441997369,14422954918,208874503491,1880649041674,11996455164998,57284217379828,211412629455164,615940043876718,1437667496909590,2715501068861488,3275878266773716,3698987089,89270547833,1026572984856,7861481364274,43729173868794,184395800622021,605175438857054,1573540047727216,3281448650016492,5510842218943355,12698078450,190434037886,1712112600075,10888797800581,51879781039658,191259611708517,557262984527259,1302215478089794,2465202932458083,3609308787151517,4989573522,106280415073,1191285524032,8961224095707,49121071094080,204533665721011,663838607785118,1708982540040330,3531993047435862,5883949278716440,4234816560,73127867813,725947003894,5003260421335,25563835620687,100347847271106,309661554523741,763194775719060,1518809788550862,2333058989231054,1443357874,38093343006,480300624357,3951374789014,23367942717509,104078318939326,359106454094361,978155989515200,2130888950673664,3740400847325010]
def ZhV:List ℕ:=[178430004525,2315827855145,19483072110083,119013290987715,553775516248775,2019528885648440,5884147002948859,13884450368549174,26762718276754335,32783134962553937,56051198680,1060093353289,11103677777703,80302192269905,430956176317628,1781676569357301,5809969721045249,15188367617962894,32194519845036381,54614031950640718,61893459447,907788828507,8362989495119,55087736483660,273881425055416,1060354441630600,3263847910944259,8104562743278502,16398256850064322,20857130041151115,15956109161,387073622953,4528900353747,35640723089623,205561126918434,906141816433344,3132704920879258,8644011878118184,19271353030940116,34826916507799647,54461937480,827827878154,7618449890269,50042197997347,248240998394026,959897000433794,2954062870596152,7341259302983188,14881573018143950,23289876896685980,21452237477,460261712585,5253904149009,40642050756819,231123917898966,1006493648944469,3442378941062782,9407226119301848,20790239653073158,37278556876224125,18121942007,316266993331,3205367077854,22765158555802,120871327777894,496821821325807,1616923912810957,4232323027370578,9008157263514786,14783670204595051,6207819894,164418435955,2105001801272,17763330529306,108745449831850,505578779702972,1835125905750124,5298034813576220,12324654154101890,23269632335040524]
def ZhE:List ℕ:=[770657090747,10152396151387,87477075892317,551710399798538,2669905741061484,10194706738013189,31298990109960631,78305659785864370,160980425655744017,206922838807895476,242450231507,4627818605404,49407810093995,367383328126516,2043202357115458,8817443671137236,30219298849903425,83576452503038154,188655543731293041,342033511388970950,266597766464,3958399250626,37260451708758,252894288339107,1305366568859849,5283465316816697,17113133722024762,45000139448268891,97020628255058324,129406958969590775,69022792000,1683558733996,20025271254201,161662089377740,964341871563071,4429657760391501,16070257076906136,46846704755549426,111082588705820237,214714769113965670,234481203205,3610402411639,33962671096220,229902233145406,1184047175824023,4785937147572144,15495322178999849,40766934710506176,88030056108302784,146354405034985371,92521719190,1999695626367,23224589468238,184412636028449,1085196208587850,4926483197484400,17687235595437645,51079142909613481,120091462157647367,230366498193381790,77849568608,1372712020068,14186752300326,103620349422149,570171011547133,2445938810037794,8363049089887461,23145127453220203,52418184502401124,91353656429955200,26778682977,712064339852,9250520443732,79942084306208,505393157550238,2445104292841127,9301728943686345,28338303976522904,70038613582288875,141392492129994884]
def Zhd:List ℕ:=[3339805871016,44628009585289,393264997336010,2555489691673071,12827928407998269,51124914447821556,164792140053065456,435337941026533604,950006098135271523,1275313222812270645,1051729057644,20257562793497,220225237943584,1680725487948244,9663610512809044,43403519445313760,155794191918161190,454013068235108040,1086350919084225741,2093725459275095305,1152313149901,17312875346738,166307037997847,1160797691958401,6204933280078265,26175603564196384,88899595886235806,246552280014781197,563799351379381761,784971093604385090,299384063318,7343656698465,88731114568630,733674442733748,4516290400189713,21556318262667652,81787602604666372,250897938705931810,629900961400106334,1295393572359946308,1013107322254,15793322079045,151665100743103,1055978613911366,5632201826101996,23725258507327367,80530439369014481,223400401248766580,511518081675939582,898592319583903484,400234219581,8714106643592,102882328550534,837198558437560,5086311621039252,24002163002005474,90150823361083757,274043669230700982,682325325011637995,1392840300692426477,335620558464,5977578543086,62927680947581,471842100679806,2684264818139767,11982831517631118,42896513876139096,125030235002749215,299950061164696878,552224945044435006,115832100035,3093408651489,40753191410205,360152866661598,2346291240848828,11780108894041063,46813452599848510,149922691705063687,391926474546487074,841617596369497719]
def ZhS:List ℕ:=[14518983114087,196666864580617,1770121795389577,11829194208289087,61448430549575350,254898217684359227,859839697825161182,2389706736723973847,5512391733861142962,7696828319583193175,4574638731606,88897893159037,983185722581235,7689439090152377,45610627819082605,212650194203590608,796953657191192174,2438491386209621436,6159902603839880489,12561247961986232591,4996558523207,75932407863202,743528423631064,5327796495448858,29426360767989785,129029538518652705,458051778498817507,1335016818465915161,3224644663580882773,4667907520157752218,1301883669175,32118507559844,393932728922898,3331505894063284,21120735375282636,104486782819677207,413361205765184505,1329781805841767020,3520724998609365502,7667498327537344426,4391534928660,69277107307446,678375807658380,4849705414900909,26727754100428628,117019972813942629,415114765864361962,1209937341232868290,2925708026481138908,5405395699306863214,1736202218710,38078897453984,456662469658949,3802761396867068,23803909199980803,116468439803870418,456257702955054627,1454814699112765669,3820725070434299606,8260981400011858639,1451697213219,26108229258422,279694684611680,2149510287258626,12615695814960127,58453145507132014,218419120317766214,668137417211615185,1691150531500201102,3274064978743819493,502370591315,13477513224022,179952644187811,1624212620517498,10883169226746243,56567087818652999,234135351765291399,785537312206611785,2163587180158812630,4919550357256621513]
def Zha:List ℕ:=[63300256447047,868676854005726,7976671949894863,54728316828161056,293577794771379268,1264353585829475464,4450528934836485449,12970468588729882204,31507906957561915887,45596747718589171070,19948553137743,391032695638504,4396016810806186,35183611822408364,214889685736536024,1037552672531919636,4048723759646073792,12965784977071095631,34453463345497856137,74028258035250356244,21730023220938,333887744285683,3329372017293997,24453655676588471,139272351393143932,633219002572678745,2343021089892001322,7153473518148723793,18184456355413565701,27274390845885785925,5675044458437,140824229426803,1752104965027640,15136456506415420,98652534149798781,504710714303465571,2076354128680521617,6983056901718330893,19428325438044355569,44623080527112280606,19093621845693,304658379585347,3038872275710466,22271940816412276,126577691667099419,574607470256607790,2124341766904303191,6484991477949948639,16500492460634618734,31930370619270449217,7551563464544,166825761358679,2030736229226507,17282566812788354,111261031433518348,563153829354715056,2294766765301130071,7651202400836222272,21119859579645864169,48167970091760351983,6298442192382,114349357615428,1245512067977008,9796763542066104,59206398532784563,284063417481602333,1104929305602331924,3536211608571684193,9410168286497930456,19080775509885344919,2184276700933,58877131925883,796313117556983,7332079264026987,50445281486275949,270847463042390092,1164590876655788774,4080889973521089670,11801038378121653555,28298146640774639551]
def ZhU:List ℕ:=[276719756253706,3845178729399553,35984573628070606,253100156473989447,1399371961613817535,6242901803781763309,22871469885885609875,69691559718715572156,177685946000901584745,265684716767930100538,87197616628093,1723788354125058,19683411544581670,161010903287352317,1010863367018309996,5043897079474066314,20442671465428397670,68324368775915928848,190365313994781749894,429392551621599029724,94764918498573,1471656648490155,14930093405595101,112245713457694568,658014140787397208,3095356359598868228,11907715091227877623,37974045598654005043,101258665518719199518,156889175317115972271,24795031140974,618879761892575,7806189701200667,68810669581695719,460319384828067789,2430511867440748023,10372946724698762304,36369123749321624052,105995144222653900646,255810666497878305487,83248809584790,1342958359229020,13632398310345279,102284617411270469,598379409158484712,2810373738869310392,10801158952843954341,34435506260283537076,91897623868860749859,185586376056899299338,32927282026663,732625829576532,9046135294857991,78588418412055213,519481151063386321,2714501673173239040,11477801033394444400,39905328092578803774,115408123742624400746,276621671465855048974,27405067679375,502117041391861,5556188956034123,44671589165325528,277514997725946604,1375854602419087029,5557304935448667255,18555905638439577625,51749312213324975956,109510253166455987801,9519891540165,257851816404132,3530811902128375,33130142251013761,233687595734148036,1293562330644430568,5764509585047499106,21039833275281445992,63681651132855805695,160463236102852850134]
def Zgz:List ℕ:=[1212719294069784,17054603940069953,162503904273435370,1170133231820706043,6656708621788579368,30699710657324950986,116785228313387039683,371079027941432250145,989994607567655035222,1525336575907966813213,382012107544325,7614525108998648,88251853353782107,736979971042459942,4748813011934652159,24440605244178495714,102653966097892711341,357156949398526745094,1040370488314534596201,2455404564191211127806,414336725263219,6500877119946645,67043962626354757,515281993296673380,3104154832759380492,15078128270766097951,60168177838743868531,199901221210479098334,557491178538382361044,889927140825676215857,108569570244329,2725695470145471,34834772173460595,312993003807534507,2145996397212785861,11672938267637278349,51568972159546673476,188026754614452384270,572402225142840597114,1446820598537406879774,363917372881799,5932884456406410,61236952256176887,469779044933994040,2824346388393469295,13697034211887957154,54600940234569837168,181330069845945508549,506067188490314835643,1063128528385212464901,143912333550446,3224579437267658,40362389201349903,357561064862916014,2423246453058243323,13048297061997510751,57125636362157365541,206582257679915872012,624171346636005456209,1567125018561223287276,119559949639547,2210096360022277,24826819517178498,203792666146186055,1299389908654855284,6644201752655081248,27806530042966256178,96623831163902269022,281596979089348729259,619953651556367377922,41585516317741,1131902063966163,15684580492330935,149835649850676738,1082053875101954719,6164295298490078957,28409720817745718684,107740967528620536132,340366279620815562240,898317980704542742982]
def Zgn:List ℕ:=[5327140545314012,75783713545706681,734585292996728882,5408455523345536839,31608524740035620881,150416805171269511673,592888344589426272445,1959758845913105583033,5455964626909692205790,8641359782927803324619,1677160424606265,33700350186659041,396184810431512961,3374071390411582578,22282737492189399616,118086546247728365071,512953079120506746086,1853536773969746863755,5629990889296704348677,13861908891800272162492,1815953825430999,28776057801919039,301452357250093639,2365835923002840751,14624165309323263200,73219435637266421542,302445434926026429301,1044396204136560392005,3038102618920861475243,4984912775305216174693,476377342022589,12029064551740516,155682582655084984,1424487140493381884,9997095225309565272,55926956248127575065,255259258233746718091,965676659276553345386,3062862952007705911784,8084189629447699542878,1594731401614109,26263860450682710,275424886676286078,2157868960490383462,13312634836586397512,66545837535226678227,274579510312783197724,947675171751238746263,2758601073222148626662,6011106235981367572442,630385197034194,14222423769164511,180364968536669149,1627727796816840309,11294962729366156343,62568003115296152363,283061002109033017534,1062295928202648097572,3344594847463119594141,8770082347514078178112,522906295507548,9749478885599664,111105307389907468,930153731904023239,6078426227076374240,32001217768375542653,138488216536693918307,499665125823222024611,1517821379506154440762,3466641143044306053789,182050045257435,4979650154350137,69795475251651889,678245585530193131,5008414522146512221,29317413912103640150,139472188987339732407,548370194430233491136,1803594496103959493326,4971446118624967384712]
def Zht:List ℕ:=[23451841337733091,337339617458802369,3323771819190403101,24993856503858741374,149849389827230846132,734569456410778745365,2994281215753395208105,10273702991009791903295,29772529404288595400170,48370412774429917792132,7378133149505845,149419944857575446,1780709283261287499,15451146016177946210,104449680561474231243,569067659014905542641,2551855979591063937055,9556693371478478305418,30196633007244788068313,77355627068291215341839,7976937662568708,127622057812714833,1357086430430590666,10864271842982129849,68815838259455577718,354558473087845740289,1513181684999434285849,5419407372930301893856,16403900428576762443218,27608155237350756543099,2094346762855188,53188370356897897,696758616915197010,6486704880148832816,46541630469783584574,267383092031609415995,1258556624972446276526,4930054251183810012997,16253680622984686919604,44678071365773599549020,7004300969920277,116488364702285999,1240254167160607565,9913297017185361260,62673789145982139914,322394613651222897241,1374344775128930895275,4919137043592785465319,14899251136089249001255,33589224190934472041578,2767119306989301,62853258158722469,807142639153725713,7413964254692871068,52611527941632087179,299365045716680741387,1397011826121919853561,5429679953188590502660,17772393955591719822480,48540057962201912917250,2292331167453588,43097453521113143,497940062258838178,4247458003401401258,28411583598129051107,153767652420026825079,686851085045167143999,2567777556572886884783,8111038434341681124418,19170067975681483104598,798602307183376,21952390686860066,311093571114582155,3072724060231347097,23175186839188340873,139190890670412832835,682335009299646878321,2775773382418725315555,9483250121741728363271,27228230323968141512821]
def Zhi:List ℕ:=[103454652922870983,1504073798818350932,15052601725775272761,115488272835998697691,709394435713036733439,3576707671304212857570,15050810865209584684662,53497744510205825144332,161011261827904535418181,267824484407390901561282,32519669867773880,663620346386094245,8012766073136928808,70775388587713140040,489165659609304027795,2736007780817037312553,12644359407355058991498,48982995668243564419486,160657080088515944675928,427167632130535346989041,35114608586920926,567025127917591990,6116413169120167836,49900190673297839569,323486106560100349772,1712592586238780854811,7538639351854875056534,27948000994819333032837,87829561555727112270185,151342105954335430072360,9224822584478906,235604381800541465,3122520974279234024,29554750241908054624,216557381395650771687,1275899692235166927343,6183423572434039071131,25033755451608358096216,85607393064664614547516,244474347684533313339476,30829974487238936,517589536803616751,5591240664768068415,45549483622488378184,294744072908741764959,1557936185814389365381,6849774310770143433166,25376533557832729353873,79799558774021653677196,185695202254254516602454,12170677911702122,278281718100651847,3616894523225356387,33787239389660262646,244922152506731522194,1429553380088711800355,6870058957746448377112,27601232764315777148943,93724175908889249407705,265975472714568246854879,10071284425423896,190881712595036626,2234655475515400406,19404821770476750341,132708445452370124957,737299033848694318576,3393679875091335718659,13121199934085992469228,43007042675675561269675,104943807654685805454941,3510089310494336,96962774529042690,1388743304829598001,13931899400827075554,107212607241353222850,659815422420169156557,3327727355103334536515,13981066903877279326960,49513104268071294035503,147728197622190456835885]
def ZgZ:List ℕ:=[457256693290237768,6716434246124715025,68228436521770334194,533587904741504202324,3354043362250237686473,17368824071093140474205,75328951757518262805504,276877852682051789150499,863648289492349019597707,1468331133423169492101765,143591992032979435,2952066637088168484,36094519311271069070,324283132778177595401,2289089045353909995059,13126863633518838994082,62425522217966906298589,249717161014918169614058,848490457682813329070977,2336431858477845955137658,154883579436360754,2523556732843210604,27596861834289609276,229243203471262344798,1519234903984849520016,8253377577801896915261,37413029336834811491953,143319190476751171088409,466667055632756730087817,821925413536136732520363,40704243714403604,1045412447804621668,14011268582042870534,134729680667730483784,1007170126358215215844,6077910659365612268202,30282802603561849378215,126494201929881844663775,447818455799907476165585,1325692792243580800930083,135974322790644863,2303668467995090040,25233061944116646746,209329029222624039300,1384823756746052598965,7511275547443590931357,34007885724685893846283,130175910451014033239978,424149082094869869657927,1016660458454346728644432,53631708662470750,1234235063006871580,16228432486392483292,154057969222759424692,1139625923344522866267,6814552302240235633088,33675128815156493156440,139613284285072720576637,490861645492906695130520,1444176357358376772604778,44339431171399832,846968940889533287,10041563653117535315,88693875058605296053,619498428870957015652,3528535766429698903613,16710555202762861909819,66703819370716605256718,226418711066819417946754,569253408259260470229537,15456532611701997,429062094821498389,6208428274503550706,63216922288227911429,495897253293713710459,3123439422741828801564,16183387248090263843766,70104059990889587725565,256866136272528514507389,794667260262733753308183]
def Zhj:List ℕ:=[2024689779783204396,30035685585930545624,309510920369522841503,2465206915142629531248,15840005427454640577577,84139776777056446870704,375546460505012256151740,1425000327901448576815785,4597920845818285644826466,7977738554888901297157317,635124187828664412,13151941583224534813,162759527753016451859,1486246578857545275270,10704553196778938799251,62861208529439286099419,307181599504881876989558,1266843713431394653445410,4451204778350229649820559,12668291707347011391033805,684445881755364576,11249016314013179012,124644013812829309532,1053389065195872226333,7129213019388557092117,39693055704772365468266,185025122619306883532781,731183239981164384112024,2462251011441378907767912,4426024385734375963241568,179910414347159770,4646105589682499928,62946216694480198060,614507251596132714927,4682319220351474120899,28908255556255752529349,147877496924160647441508,636320058042427570475239,2328006959992506371949239,7129619791897659102320880,600848685323217203,10269349568536100712,113991456716254286773,962193993352723200989,6501003445123829479257,36138820112216127149819,168250161680097148572380,664349487672455127868650,2238733760872132307433241,5516901739076177795908107,236758979705654308,5483085376688715509,72902579435410504401,702813594502795966485,5300473257840378587739,32433077028691972535715,164579819602766312404770,703009717308427875102352,2554648475130845403453014,7776460334173067650761183,195587823150764358,3764557003798596630,45177099596980312082,405581014555325308392,2890377914482057564442,16857693267510573919323,82027120177564170053631,337509224347029676622352,1184298903839297222005586,3062103717212381739703848,68182627398501511,1901879637862189971,27792976087884075774,287064404218353904124,2293404723282758499684,14767461186745047641057,78501528892913481319570,350081194399550577229799,1324838173536189207287851,4241420171549122644571397]
def Zgx:List ℕ:=[8980507009329455828,134502455517402269867,1405165705946155131458,11389204787818611855093,74730565849889934786057,406697260674403724437255,1865568743907681202190923,7296579781454465769826509,24310812235677403886555658,42988517959653673429507437,2813806033914482168,58678077215997813582,734643503437391887004,6813722607017436825366,50027570989976100719989,300510682769727153257187,1507030913196448557989268,6398110514987545517975730,23207989425003511585359673,68141735188221312390348222,3030006384513980186,50218890929343065661,563519832314223478512,4841536689355752161052,33430672381041899859459,190539526847937252090581,912113774274523877574904,3712834509849828946701554,12908318518382086308169248,23649426037827424729554844,796476574871724960,20679993006353430715,283110008623839305872,2804227000030659233865,21760722030037985919978,137304487093584870835328,720211553417543202112140,3187931352607895886859284,12033400561074162434008940,38054601528738443255850614,2659813967611868808,45847441136766949245,515458075291694373799,4423723942122714099880,30496012118233754183346,173545543930729312346951,829729045316389866111421,3374572101342737363402493,11740969665501358524908220,29695155886404427982838147,1046960491723621831,24396482679441935927,327874487523957546935,3207861876034926423797,24644031869643285048934,154141555820757696173319,802189862901455117869400,3525349599360193096552699,13219047611936650695825595,41555887592708261238632259,864356296102524346,16759478199798203286,203485352411005186532,1855486547299314448852,13479428556532036154276,80412843500768149210631,401503930804495648971904,1700405917567059485561552,6157761269457477234304414,16345902149065920345279599,301277503084284394,8444095373567528053,124580494416683558825,1304474806606011641619,10605465249451932864510,69742250489629780171477,379905365010869364935750,1741697458745859315985756,6796808380286725719007427,22476545368134205473013574]
def ZhW:List ℕ:=[39897570182021364562,603093257116810453552,6384184180967525446442,52618354292020521271532,352242664043336819592104,1961843042936939039590158,9237076108126298718408153,37186259266185722203763217,127729396827269197219083644,229900098287668590513241396,12485389793163165185,262151287045987913780,3319037544415181371633,31246889240470638866529,233677356266402458878971,1434368830685042109431410,7373183471772768307784755,32180773182704494409069945,120322038163476928150548363,363850337824927330224393826,13436212132140041939,224509434885131491686,2550069378307459667736,22257820133681733134282,156664302396080046364617,913095867353869303023204,4483276096194813532506363,18772002946749436433802617,67273599959792382002064441,125468194163222242545876819,3531483072706804723,92180137324518837365,1274704881030673009635,12803134000706291890918,101102515318282639260702,651329174736336384624341,3499210788753993758936854,15911813388125114043971786,61875492317603386324570326,201713409747933347406886507,11794313043243937996,204974845776644021445,2332989742116947101911,20342736604219595698921,142961064234702084186505,831966080283996913200488,4079807600548260637874633,17067289953546141047982430,61213491957122926759717570,158649054808555901291770990,4637210720788724076,108709828200151983402,1476201760218774132923,14648916749731849145073,114545167608711623444941,731629177759823075613653,3900431370219237871192045,17611652932736424278302476,68041276345337582860408506,220517765292156308852721435,3826482959385705146,74725366895082201522,917528724873759280760,8492393530324474179301,62837158100466297174354,383035408352602008705346,1960169341633589202612953,8533091190149791913247882,31842484941913973575739026,86645746646022116727583646,1333389219038887048,37548550755149387026,559109938724387595546,5931853601044102025906,49040296585696587617067,329042471507899574750171,1834641462031410464643425,8635606805931877528050905,34699710623045018431429071,118330286222038970619605461]
def ZgV:List ℕ:=[177524311939369175221,2707513938333553034849,29026574521613075565314,243105286220536935245071,1658920673445467221854235,9446158522194778287498829,45598363357024970962583630,188697511260409431825719482,667191001034253160455312680,1220968691204054256251759654,55481764611088976103,1172704399261790518879,15008407702177563526413,143337155834757038630684,1090982110049732233160648,6836692322829930588779227,35982675867472694783760066,161250698915015306455921783,620576461357925245221361812,1929746565546077750798975352,59676118138420825882,1005041123789116359807,11549956096190031908634,102350272110791321524845,733747698042813170192111,4368911201696480421371806,21977329536635890174398045,94534711838950045641945478,348705390399268281431182728,661306729056612445626587200,15681156206704965891,411451226393643356558,5745266735295613684316,58483166874968389684400,469619715099507680107280,3086173185389018837851679,16963718739180361655775169,79148088685405316988331631,316633787062739127293531594,1062403060665984361142225089,52382959975184529747,917627504137982897079,10568466269545505185407,93568465257873866956136,669785263842230438609136,3982131893931720427492643,20006471453521048175214476,85977292028789283639026070,317418467439636341982465169,841801871103342046107267229,20570852573432223161,485083951116151488062,6653253171175780650684,66927474686613028223431,532267241107998587506909,3468599059119762344069748,18922272409565463574308084,87677743715512695706964006,348523302878880390070175513,1162671648520673290139014692,16967695204846846662,333657267414497175713,4141463831547783006422,38885728393726157702571,292827771848750710650519,1822191859804568373272864,9546911927039012979090762,42666303219823357769217620,163832908612270318804409170,456330696188551358279398093,5910339435746048795,167212521933638068675,2512172415950813470028,26991819526251605827748,226758182704148108618327,1551017147985814692010032,8842705540190371127910952,42682697192904643389262833,176358594742479435252879198,619210419234557824593550421]
def ZgP:List ℕ:=[791043840215226392294,12169189040575716740877,132064394688720296704977,1123240605331570095653958,7806996789620484799076431,45405756991136854677163414,224470377648121582079108318,953707588023104773444150550,3466329091406793166149971131,6442956238766325748973691419,246892901692184927104,5252403925985120481574,67924569651340316496947,657719470270305510097488,5091391937387010594847852,32543880833132262568336700,175196868092827233313877789,805185966470116879467008506,3185386419732704646235830272,10171205454047692639979422109,265447830919356755905,4504891829826834222554,52357170955418607613513,470764392441371228950841,3434803954666794072787514,20874366348208574302716724,107468447323035778585661246,474331443955379050871809974,1798423900575670350005830220,3464590082607713398366475125,69727996574066156873,1838925731699346416516,25920049769221560016339,267270756252889355594285,2180937370382801874264386,14607949654106400808564207,82071473119810297303577969,392454890454075394163745433,1613121004371460569901255706,5562699914299466236483346902,233006076550458151324,4113224414145801705052,47915200561385982645455,430477424279084612967482,3136345225550493428890638,19032753628519908331292939,97863890069522374622621752,431529249399922404027984961,1637715672567603143958315757,4438482719142310412727409498,91387155414439569447,2167410384669183197569,30015889051741008470107,305919493507049548391637,2472795043145906797651555,16426885446678059680124297,91609313303244044278624606,435100792363803633983478603,1777225885903376645303470105,6093819773460124035770768019,75357274345125791773,1491849624527885508138,18711715181668405309315,178128661817245356802195,1364200852128080561508636,8658451800227820109522876,46396132662901751089396699,212623848800171614460450323,839021977986362771354991431,2389048967184604215493526611,26236334193050675627,745672658606743387576,11300085859182907506743,122899504044347263472343,1048503146357014403049456,7305125699804139889723901,42544975321103839675940673,210358068719668391859008943,892627810542374370059497343,3222258258843303254613953791]
def ZgJ:List ℕ:=[3529740358541492237738,54756053559024241914577,601261140426797989931574,5190141000873977177964044,36715374517983830906342219,217916978929718624929466239,1102190879301787985523211182,4802416727901273151619078832,17919370397563823290329514340,33798179696555950649837092448,1100142893823684307786,23552405019787048349404,307661416918837468495029,3018924771040638926306891,23751694235098139677336388,154731518136650060904392319,851203346875150396158460076,4007707419939659302026756491,16278038845865573187879792689,53301911689247891076899061386,1182442094638342767754,20216601531337139954305,237532343371364924557323,2165843681637507775498972,16071606172033091385879019,99606610148500370733520281,524321413148835033624866461,2371935982914514897303751231,9232239286728625760971083898,18050142127882218024864388355,310468511556718298144,8229013036525645802779,117048817649330056915281,1222003720469411210466843,10126683717094783608161787,69079265653372005237001553,396327767368198125554505347,1940322109716578301188518556,8184530622769862148748228783,28967867425620918644316338851,1037936741907411319398,18459529708468248541849,217410557306621450424375,1980949039941936218953370,14679348802609370999675729,90848026551276612639424397,477616883565217932638486221,2158560800234170468304145163,8410609065632719465296960459,23265877203953516201338914931,406561289540334054767,9696465353901759876849,135543079874329184100949,1398969941666787926772742,11485956438328052396337572,77720493586111972278153685,442673642959342342653197022,2152827047074701855441196592,9025106011032270724188532963,31764023659860946006482991217,335175827493422912778,6678993389019603551848,84621038286166348268922,816312369418900752174978,6353776473743856531597026,41098057327364571058332831,225022236445161051000520146,1056326254852300520924794622,4278331239356585364942641333,12438834901854310554756907953,116627494778560987490,3329676400994137381215,50882799575032386916109,559930484172594570634512,4848219199174221110905934,34381022529385804277010445,204363782603311277030834461,1033981672264710319473480225,4500744896654808925842836147,16681879546322120312158218607]
def Zhh:List ℕ:=[15770846637714681796538,246637416767875659329152,2739154594772185309988650,23983863749197028104761222,172561933352045982362116528,1044357728916181583988312269,5399160296842569198248409651,24100012232359013883261381299,92207272127796265127823626991,176327401493047700412767367011,4908463543018447910465,105729549927404138627815,1394627185311109134414157,13860947172515683874085174,110767055292172245818230694,734881561617424319342715688,4127489123347757598588206246,19888644121156988831656069230,82843038285401734757017228412,277839916806558175261634085716,5274390329461182347381,90829994539103974672154,1078461097622351073049231,9966890615893330401153843,75169155493538675899520026,474727028151061903330740377,2552702747632088182654728474,11823960096919946123912752589,47189983684463095711155278555,93555493911178055445815166447,1384152562941985214872,36867517139136002519680,529036508002778834416798,5589703564020251738980771,47014443486134205002760116,326386050382264148949225870,1910607523200847095802978178,9567273015157464380127006212,41368440354114762740255283485,150091312202291302920091596845,4629883252365176545524,82938341831176466809505,987231015924446748690584,9117988329260251562697538,68676134524996586687949542,433115565819450656417537165,2326042723243307067515529816,10763518374017870835327506581,43007533391270328931855142352,121297500629233238204945460863,1811120726669655710869,43431793140762381558333,612624006623326790344182,6400338267307891641541739,53343340052557126491320301,367393785748389711906427729,2135354608012141987374934516,10622917188086995326262322282,45655544331661942450624904932,164728895302667614630304201285,1492910606195061065898,29938525174057846822982,383026775588557767229688,3742428563127613967438419,29586137291234793980006621,194884165691000250964562640,1089335056318905535149893642,5232907273148126357671641595,21729028002129581108211582468,64434779463001624578900039887,519133844277292587006,14886854030266526251300,229348437080919310969825,2552550949231656480612332,22418577294339672239973166,161703619706461065356060126,980186967414941517317649803,5069917481809103779294490579,22613195361380173851666985528,85952134023139778180007614850]
def ZgK:List ℕ:=[70552107300530343521729,1112040418471278566375990,12486342036634239422936279,110840259350921276118808781,810587059891874365244891190,4998432238757806487210274589,26390203230066377081320430468,120557285667473138123968800221,472430939792313888612542554501,915244024644704728394491970278,21926713045113495102333,475137741962310214584950,6326568442014787643431286,63659257946316553486155062,516417836140456707706733070,3486772410927486051624515839,19977843573877461443243418657,98427769719306153138805821835,420001780214390019102979625026,1441097993688606687093655835707,23557441373142047466457,408529870855886828798194,4900121279204503443469708,45877648592237654735624560,351448527451621994618454669,2260071430325401766820518958,12403862854909212162499706923,58770563499247749771130583155,240244014537304802095336503687,482592143638188619576224980069,6178494868483177342531,165359523743976481723007,2393176633772206048321877,25579669750646948163349220,218246150888598345185144289,1540895109160657244368107450,9196030422233255260859310337,47056412409082175943091495769,208358691972298547038356397527,774032919667305295894509050238,20679310180733129707003,373046276876012927663970,4486148746778574242359774,41978592701796006423249203,321173799565930940159193618,2062568279177824131511375179,11305888710723932700167643854,53515305773706329511754066426,219038966766714002599758305932,629217628712803875559242308130,8078366831417929094255,194760051907184431097651,2771303006562944497751141,29294471417794153207828856,247707376344796595781304593,1735309285352878867832303258,10283874766363360557149424377,52285461787830221411939596720,230136753004515442954008709527,850257437925734700996140714992,6658542892403167562253,134356054570643144754087,1735195117303369884657863,17164091785538712047600643,137740193159586463042414756,923296677512998933182246389,5264423349366261330737672899,25854543382910345782497465453,109949657150655268955450320841,332205230152047216817317325332,2313734229150279227188,66638552001668127141543,1034751843295899917617141,11642918678450030849582552,103670117952349381760200488,760076308632691419640367069,4694769514065594502321589744,24802909126515412618961086942,113243753546852134335568770118,440903828616070933692855088653]
def Zio:List (List ℕ):=[ZgK,Zhh,ZgJ,ZgP,ZgV,ZhW,Zgx,Zhj,ZgZ,Zhi,Zht,Zgn,Zgz,ZhU,Zha,ZhS,Zhd,ZhE,ZhV,Zhw,ZhH,Zgt,ZgT,Zgs,ZhF,ZhM,Zhb,ZhO,ZgY,ZhR,ZgX,Zhv,Zib,Zik,Zix,ZiC,Zin,ZiA,Ziy,Zij,Zia,Zim]
lemma ZfH:Zie 1 10 10 (Zio.drop 31)=true:=by decide
lemma ZfU:ZeH 1 10 13 3 (Zio.drop 28)=true:=by decide
lemma ZfN:ZeH 1 10 16 3 (Zio.drop 25)=true:=by decide
lemma Zev:Zbf 1 10 17 0 40 ZhF (Zio.drop 25)=true:=by decide
lemma ZdV:Zbf 1 10 17 40 40 ZhF (Zio.drop 25)=true:=by decide
lemma Zdj:Zbf 1 10 18 0 40 Zgs (Zio.drop 24)=true:=by decide
lemma ZdH:Zbf 1 10 18 40 40 Zgs (Zio.drop 24)=true:=by decide
lemma Zdc:Zbf 1 10 19 0 40 ZgT (Zio.drop 23)=true:=by decide
lemma ZbU:Zbf 1 10 19 40 40 ZgT (Zio.drop 23)=true:=by decide
lemma ZcZ:Zbf 1 10 20 0 40 Zgt (Zio.drop 22)=true:=by decide
lemma ZcE:Zbf 1 10 20 40 40 Zgt (Zio.drop 22)=true:=by decide
lemma ZcR:Zbf 1 10 21 0 40 ZhH (Zio.drop 21)=true:=by decide
lemma Zeh:Zbf 1 10 21 40 40 ZhH (Zio.drop 21)=true:=by decide
lemma Zen:Zbf 1 10 22 0 40 Zhw (Zio.drop 20)=true:=by decide
lemma Zdt:Zbf 1 10 22 40 40 Zhw (Zio.drop 20)=true:=by decide
lemma Zdx:Zbf 1 10 23 0 40 ZhV (Zio.drop 19)=true:=by decide
lemma Zej:Zbf 1 10 23 40 40 ZhV (Zio.drop 19)=true:=by decide
lemma ZcW:Zbf 1 10 24 0 40 ZhE (Zio.drop 18)=true:=by decide
lemma Zda:Zbf 1 10 24 40 40 ZhE (Zio.drop 18)=true:=by decide
lemma Zcd:Zbf 1 10 25 0 40 Zhd (Zio.drop 17)=true:=by decide
lemma Zek:Zbf 1 10 25 40 40 Zhd (Zio.drop 17)=true:=by decide
lemma ZdS:Zbf 1 10 26 0 20 ZhS (Zio.drop 16)=true:=by decide
lemma ZcO:Zbf 1 10 26 20 20 ZhS (Zio.drop 16)=true:=by decide
lemma ZcS:Zbf 1 10 26 40 20 ZhS (Zio.drop 16)=true:=by decide
lemma ZdB:Zbf 1 10 26 60 20 ZhS (Zio.drop 16)=true:=by decide
lemma ZbV:Zbf 1 10 27 0 20 Zha (Zio.drop 15)=true:=by decide
lemma ZcL:Zbf 1 10 27 20 20 Zha (Zio.drop 15)=true:=by decide
lemma ZcC:Zbf 1 10 27 40 20 Zha (Zio.drop 15)=true:=by decide
lemma Zdk:Zbf 1 10 27 60 20 Zha (Zio.drop 15)=true:=by decide
lemma Zdr:Zbf 1 10 28 0 20 ZhU (Zio.drop 14)=true:=by decide
lemma Zcv:Zbf 1 10 28 20 20 ZhU (Zio.drop 14)=true:=by decide
lemma Zet:Zbf 1 10 28 40 20 ZhU (Zio.drop 14)=true:=by decide
lemma ZdU:Zbf 1 10 28 60 20 ZhU (Zio.drop 14)=true:=by decide
lemma ZcT:Zbf 1 10 29 0 20 Zgz (Zio.drop 13)=true:=by decide
lemma Zdn:Zbf 1 10 29 20 20 Zgz (Zio.drop 13)=true:=by decide
lemma ZdR:Zbf 1 10 29 40 20 Zgz (Zio.drop 13)=true:=by decide
lemma ZcD:Zbf 1 10 29 60 20 Zgz (Zio.drop 13)=true:=by decide
lemma Zef:Zbf 1 10 30 0 20 Zgn (Zio.drop 12)=true:=by decide
lemma ZcM:Zbf 1 10 30 20 20 Zgn (Zio.drop 12)=true:=by decide
lemma ZcK:Zbf 1 10 30 40 20 Zgn (Zio.drop 12)=true:=by decide
lemma Zcw:Zbf 1 10 30 60 20 Zgn (Zio.drop 12)=true:=by decide
lemma ZcP:Zbf 1 10 31 0 20 Zht (Zio.drop 11)=true:=by decide
lemma Zce:Zbf 1 10 31 20 20 Zht (Zio.drop 11)=true:=by decide
lemma Zdw:Zbf 1 10 31 40 20 Zht (Zio.drop 11)=true:=by decide
lemma ZcV:Zbf 1 10 31 60 20 Zht (Zio.drop 11)=true:=by decide
lemma Zeq:Zbf 1 10 32 0 20 Zhi (Zio.drop 10)=true:=by decide
lemma Zdo:Zbf 1 10 32 20 20 Zhi (Zio.drop 10)=true:=by decide
lemma ZdO:Zbf 1 10 32 40 20 Zhi (Zio.drop 10)=true:=by decide
lemma ZcX:Zbf 1 10 32 60 20 Zhi (Zio.drop 10)=true:=by decide
lemma Zcu:Zbf 1 10 33 0 20 ZgZ (Zio.drop 9)=true:=by decide
lemma ZdM:Zbf 1 10 33 20 20 ZgZ (Zio.drop 9)=true:=by decide
lemma Zdb:Zbf 1 10 33 40 20 ZgZ (Zio.drop 9)=true:=by decide
lemma Zdz:Zbf 1 10 33 60 20 ZgZ (Zio.drop 9)=true:=by decide
lemma Zcc:Zbf 1 10 34 0 20 Zhj (Zio.drop 8)=true:=by decide
lemma Zcs:Zbf 1 10 34 20 20 Zhj (Zio.drop 8)=true:=by decide
lemma ZbT:Zbf 1 10 34 40 20 Zhj (Zio.drop 8)=true:=by decide
lemma ZdD:Zbf 1 10 34 60 20 Zhj (Zio.drop 8)=true:=by decide
lemma Zdf:Zbf 1 10 35 0 20 Zgx (Zio.drop 7)=true:=by decide
lemma Zeb:Zbf 1 10 35 20 20 Zgx (Zio.drop 7)=true:=by decide
lemma Zdq:Zbf 1 10 35 40 20 Zgx (Zio.drop 7)=true:=by decide
lemma ZdP:Zbf 1 10 35 60 20 Zgx (Zio.drop 7)=true:=by decide
lemma Zee:Zbf 1 10 36 0 20 ZhW (Zio.drop 6)=true:=by decide
lemma ZbW:Zbf 1 10 36 20 20 ZhW (Zio.drop 6)=true:=by decide
lemma Zcy:Zbf 1 10 36 40 20 ZhW (Zio.drop 6)=true:=by decide
lemma ZdE:Zbf 1 10 36 60 20 ZhW (Zio.drop 6)=true:=by decide
lemma ZcU:Zbf 1 10 37 0 20 ZgV (Zio.drop 5)=true:=by decide
lemma ZdT:Zbf 1 10 37 20 20 ZgV (Zio.drop 5)=true:=by decide
lemma ZcI:Zbf 1 10 37 40 20 ZgV (Zio.drop 5)=true:=by decide
lemma Zcn:Zbf 1 10 37 60 20 ZgV (Zio.drop 5)=true:=by decide
lemma ZdQ:Zbf 1 10 38 0 20 ZgP (Zio.drop 4)=true:=by decide
lemma ZdW:Zbf 1 10 38 20 20 ZgP (Zio.drop 4)=true:=by decide
lemma Zdp:Zbf 1 10 38 40 20 ZgP (Zio.drop 4)=true:=by decide
lemma ZdX:Zbf 1 10 38 60 20 ZgP (Zio.drop 4)=true:=by decide
lemma ZbY:Zbf 1 10 39 0 20 ZgJ (Zio.drop 3)=true:=by decide
lemma Zei:Zbf 1 10 39 20 20 ZgJ (Zio.drop 3)=true:=by decide
lemma Zdu:Zbf 1 10 39 40 20 ZgJ (Zio.drop 3)=true:=by decide
lemma Zct:Zbf 1 10 39 60 20 ZgJ (Zio.drop 3)=true:=by decide
lemma Zca:Zbf 1 10 40 0 20 Zhh (Zio.drop 2)=true:=by decide
lemma Zer:Zbf 1 10 40 20 20 Zhh (Zio.drop 2)=true:=by decide
lemma Zcj:Zbf 1 10 40 40 20 Zhh (Zio.drop 2)=true:=by decide
lemma Zel:Zbf 1 10 40 60 20 Zhh (Zio.drop 2)=true:=by decide
lemma Zeg:Zbf 1 10 41 0 20 ZgK (Zio.drop 1)=true:=by decide
lemma Zea:Zbf 1 10 41 20 20 ZgK (Zio.drop 1)=true:=by decide
lemma Zcf:Zbf 1 10 41 40 20 ZgK (Zio.drop 1)=true:=by decide
lemma Zeo:Zbf 1 10 41 60 20 ZgK (Zio.drop 1)=true:=by decide
lemma Zdm:Zie 1 10 41 Zio=true:=by
 have h13:Zie 1 10 13 (Zio.drop 28)=true:=by
  refine ZaD 1 10 3 13 (Zio.drop 28) (by omega) ZfU ?_
  simpa [List.drop_drop] using ZfH
 have h16:Zie 1 10 16 (Zio.drop 25)=true:=by
  refine ZaD 1 10 3 16 (Zio.drop 25) (by omega) ZfN ?_
  simpa [List.drop_drop] using h13
 have h17:Zie 1 10 17 (Zio.drop 24)=true:=ZeG 1 10 16 ZhF (Zio.drop 25) (ZaN 1 10 17 40 (by omega) ZhF (Zio.drop 25) Zev ZdV) h16
 have h18:Zie 1 10 18 (Zio.drop 23)=true:=ZeG 1 10 17 Zgs (Zio.drop 24) (ZaN 1 10 18 40 (by omega) Zgs (Zio.drop 24) Zdj ZdH) h17
 have h19:Zie 1 10 19 (Zio.drop 22)=true:=ZeG 1 10 18 ZgT (Zio.drop 23) (ZaN 1 10 19 40 (by omega) ZgT (Zio.drop 23) Zdc ZbU) h18
 have h20:Zie 1 10 20 (Zio.drop 21)=true:=ZeG 1 10 19 Zgt (Zio.drop 22) (ZaN 1 10 20 40 (by omega) Zgt (Zio.drop 22) ZcZ ZcE) h19
 have h21:Zie 1 10 21 (Zio.drop 20)=true:=ZeG 1 10 20 ZhH (Zio.drop 21) (ZaN 1 10 21 40 (by omega) ZhH (Zio.drop 21) ZcR Zeh) h20
 have h22:Zie 1 10 22 (Zio.drop 19)=true:=ZeG 1 10 21 Zhw (Zio.drop 20) (ZaN 1 10 22 40 (by omega) Zhw (Zio.drop 20) Zen Zdt) h21
 have h23:Zie 1 10 23 (Zio.drop 18)=true:=ZeG 1 10 22 ZhV (Zio.drop 19) (ZaN 1 10 23 40 (by omega) ZhV (Zio.drop 19) Zdx Zej) h22
 have h24:Zie 1 10 24 (Zio.drop 17)=true:=ZeG 1 10 23 ZhE (Zio.drop 18) (ZaN 1 10 24 40 (by omega) ZhE (Zio.drop 18) ZcW Zda) h23
 have h25:Zie 1 10 25 (Zio.drop 16)=true:=ZeG 1 10 24 Zhd (Zio.drop 17) (ZaN 1 10 25 40 (by omega) Zhd (Zio.drop 17) Zcd Zek) h24
 have h26:Zie 1 10 26 (Zio.drop 15)=true:=ZeG 1 10 25 ZhS (Zio.drop 16) (ZaY 1 10 26 20 (by omega) ZhS (Zio.drop 16) ZdS ZcO ZcS ZdB) h25
 have h27:Zie 1 10 27 (Zio.drop 14)=true:=ZeG 1 10 26 Zha (Zio.drop 15) (ZaY 1 10 27 20 (by omega) Zha (Zio.drop 15) ZbV ZcL ZcC Zdk) h26
 have h28:Zie 1 10 28 (Zio.drop 13)=true:=ZeG 1 10 27 ZhU (Zio.drop 14) (ZaY 1 10 28 20 (by omega) ZhU (Zio.drop 14) Zdr Zcv Zet ZdU) h27
 have h29:Zie 1 10 29 (Zio.drop 12)=true:=ZeG 1 10 28 Zgz (Zio.drop 13) (ZaY 1 10 29 20 (by omega) Zgz (Zio.drop 13) ZcT Zdn ZdR ZcD) h28
 have h30:Zie 1 10 30 (Zio.drop 11)=true:=ZeG 1 10 29 Zgn (Zio.drop 12) (ZaY 1 10 30 20 (by omega) Zgn (Zio.drop 12) Zef ZcM ZcK Zcw) h29
 have h31:Zie 1 10 31 (Zio.drop 10)=true:=ZeG 1 10 30 Zht (Zio.drop 11) (ZaY 1 10 31 20 (by omega) Zht (Zio.drop 11) ZcP Zce Zdw ZcV) h30
 have h32:Zie 1 10 32 (Zio.drop 9)=true:=ZeG 1 10 31 Zhi (Zio.drop 10) (ZaY 1 10 32 20 (by omega) Zhi (Zio.drop 10) Zeq Zdo ZdO ZcX) h31
 have h33:Zie 1 10 33 (Zio.drop 8)=true:=ZeG 1 10 32 ZgZ (Zio.drop 9) (ZaY 1 10 33 20 (by omega) ZgZ (Zio.drop 9) Zcu ZdM Zdb Zdz) h32
 have h34:Zie 1 10 34 (Zio.drop 7)=true:=ZeG 1 10 33 Zhj (Zio.drop 8) (ZaY 1 10 34 20 (by omega) Zhj (Zio.drop 8) Zcc Zcs ZbT ZdD) h33
 have h35:Zie 1 10 35 (Zio.drop 6)=true:=ZeG 1 10 34 Zgx (Zio.drop 7) (ZaY 1 10 35 20 (by omega) Zgx (Zio.drop 7) Zdf Zeb Zdq ZdP) h34
 have h36:Zie 1 10 36 (Zio.drop 5)=true:=ZeG 1 10 35 ZhW (Zio.drop 6) (ZaY 1 10 36 20 (by omega) ZhW (Zio.drop 6) Zee ZbW Zcy ZdE) h35
 have h37:Zie 1 10 37 (Zio.drop 4)=true:=ZeG 1 10 36 ZgV (Zio.drop 5) (ZaY 1 10 37 20 (by omega) ZgV (Zio.drop 5) ZcU ZdT ZcI Zcn) h36
 have h38:Zie 1 10 38 (Zio.drop 3)=true:=ZeG 1 10 37 ZgP (Zio.drop 4) (ZaY 1 10 38 20 (by omega) ZgP (Zio.drop 4) ZdQ ZdW Zdp ZdX) h37
 have h39:Zie 1 10 39 (Zio.drop 2)=true:=ZeG 1 10 38 ZgJ (Zio.drop 3) (ZaY 1 10 39 20 (by omega) ZgJ (Zio.drop 3) ZbY Zei Zdu Zct) h38
 have h40:Zie 1 10 40 (Zio.drop 1)=true:=ZeG 1 10 39 Zhh (Zio.drop 2) (ZaY 1 10 40 20 (by omega) Zhh (Zio.drop 2) Zca Zer Zcj Zel) h39
 exact ZeG 1 10 40 ZgK (Zio.drop 1) (ZaY 1 10 41 20 (by omega) ZgK (Zio.drop 1) Zeg Zea Zcf Zeo) h40
lemma ZeZ:41<Zio.length:=by decide
lemma ZY:ZfS 10 41 Zio=true:=by decide
lemma Zau {n m : ℕ} (hn6 : 6 <= n) (hhx : n <= 40) (h1 : 1 <= m) (h2 : m <= n)
  (hok:Zfj 10 (n+1) (Zio.getD (41 - (n+1)) []) (m - 1)=true):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 set L:=n+1
 set b:=m - 1
 have hbn:b+1=m:=by omega
 have hfb:L<=41:=by omega
 have hbg:L+1=n+2:=by omega
 have hbB:L - 1=n:=by omega
 have hQ:=ZN 1 10 (by omega) 41 Zio Zdm
 set row:=Zio.getD (41 - L) []
 have heF:(if 1+b<10 then
   row.getD (ZiY 10 false false false (1+b)) 0+
   row.getD (ZiY 10 false false true (1+b)) 0 else 0)<=
   (Zdg L false false ((m:ℤ) - 1)).card:=by
  split_ifs with hb
  ·
   rw [Zal]
   have h0:=hQ L hfb false false false (1+b) hb
   have hU:=hQ L hfb false false true (1+b) hb
   have hz:((1+b:ℕ):ℤ) - ((1:ℕ):ℤ)=(m:ℤ) - 1:=by omega
   rw [hz] at h0 hU
   exact Nat.add_le_add h0 hU
  · exact Nat.zero_le _
 have hgG:(if 2+b<10 then
   row.getD (ZiY 10 true false true (2+b)) 0 else 0)<=
   (Zfy L true false true (m:ℤ)).card:=by
  split_ifs with hb
  ·
   have h0 := hQ L hfb true false true (2 + b) hb
   have hz:((2+b:ℕ):ℤ) - ((1:ℕ):ℤ)=(m:ℤ):=by omega
   rwa [hz] at h0
  · exact Nat.zero_le _
 dsimp only [Zfj] at hok
 simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hok
 rcases hok with ⟨⟨hkR,hhm⟩,hfp⟩ | ⟨⟨hkQ,hhl⟩,hfo⟩
 ·
  set cmax := (L + 1 - 1) / 2
  set r:=(L+1+2*(b+1) - 5) / (L+1 - cmax - 3)
  have hdh:cmax=L / 2:=by omega
  have haX:3<n+2 - cmax:=by omega
  have hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3):=by
   have hb8:=Nat.lt_mul_div_succ (n+2+2*m - 5) (show 0<n+2 - cmax - 3 by omega)
   have hU:2*(2*n+3+m) - 3*(n+3)=n+2+2*m - 5:=by omega
   have hZ:(n+2+2*m - 5) / (n+2 - cmax - 3)=r:=by dsimp only [r]; congr 1<;>omega
   rw [hZ] at hb8; linarith
  refine Zc (cmax:=cmax) (r:=r) (by omega) h1 h2 haX hhm hr ?_
  rw [ZeV] at hfp
  have hbr:=Zq (k:=n+2) (m:=m) (by omega) h1
  rw [show n+2 - 1=L by omega,<- hdh] at hbr
  refine le_trans ?_ (le_trans heF hbr)
  simpa [hbg,hbB,hbn] using hfp
 ·
  set cmax := (L + 1) / 2
  set r:=(L+1+2*(b+1) - 5) / (L+1 - cmax - 3)
  have hdh:cmax=(n+2) / 2:=by omega
  have haX:3<n+2 - cmax:=by omega
  have hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3):=by
   have hb8:=Nat.lt_mul_div_succ (n+2+2*m - 5) (show 0<n+2 - cmax - 3 by omega)
   have hU:2*(2*n+3+m) - 3*(n+3)=n+2+2*m - 5:=by omega
   have hZ:(n+2+2*m - 5) / (n+2 - cmax - 3)=r:=by dsimp only [r]; congr 1<;>omega
   rw [hZ] at hb8; linarith
  refine Zc (cmax:=cmax) (r:=r) (by omega) h1 h2 haX hhl hr ?_
  rw [ZeV] at hfo
  have hbr:=Zj (k:=n+2) (m:=m) (by omega) h1
  rw [show n+2 - 1=L by omega,<- hdh] at hbr
  refine le_trans ?_ (le_trans (Nat.add_le_add heF (Nat.mul_le_mul_left 2 hgG)) hbr)
  simpa [hbg,hbB,hbn] using hfo
def Zic:List ℕ:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def Ziq:List ℕ:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def Ziu:List ℕ:=[0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0]
def Zih:List ℕ:=[0,2,1,0,1,1,0,2,1,0,0,1,0,1,1,0,1,1,0,1,1,0,0,1]
def Zig:List ℕ:=[1,6,7,0,3,7,0,4,6,0,1,5,0,3,5,0,2,6,0,2,4,0,1,4]
def Zip:List ℕ:=[3,21,34,0,10,34,1,12,24,0,4,21,1,10,23,0,6,25,0,5,16,0,2,15]
def ZhZ:List ℕ:=[10,75,147,1,35,149,3,39,92,0,14,87,3,34,99,0,19,103,1,17,61,0,8,57]
def Zil:List ℕ:=[33,277,608,5,130,630,12,138,350,1,52,351,11,121,406,2,69,415,3,56,232,0,25,217]
def ZiB:List ℕ:=[120,1050,2466,24,496,2633,41,501,1340,5,196,1420,38,445,1645,8,252,1678,13,203,891,2,98,846]
def Ziz:List ℕ:=[442,4065,9968,100,1939,10959,159,1890,5194,25,764,5752,144,1690,6645,40,967,6795,46,743,3457,8,360,3321]
def Zhs:List ℕ:=[1693,15998,40371,422,7704,45602,598,7262,20378,107,3012,23439,542,6546,26931,161,3757,27675,184,2838,13600,43,1424,13243]
def ZhQ:List ℕ:=[6575,63795,164281,1737,31028,190105,2356,28484,80934,464,12082,96030,2115,25817,109675,691,14938,113358,705,10979,54091,176,5577,53252]
def ZgO:List ℕ:=[26056,257248,672242,7210,126297,794728,9278,113194,324873,1947,48913,395779,8312,103135,449209,2826,60023,467080,2820,43386,217530,780,22476,216426]
def ZhT:List ℕ:=[104427,1047049,2766804,29845,518637,3333286,37301,455620,1316715,8222,200092,1640187,33266,416811,1850515,11806,244250,1935433,11225,173332,882759,3238,90862,886150]
def ZhA:List ℕ:=[423594,4296452,11451724,124282,2145609,14028458,150848,1851579,5381523,34495,824450,6832963,134272,1699958,7665776,48849,1001960,8062011,45523,701235,3612614,13770,372328,3656109]
def ZhB:List ℕ:=[1732957,17753866,47650030,518828,8932812,59241463,616964,7591044,22159238,145336,3421154,28603441,547876,6989937,31922243,204018,4143563,33746022,185343,2861372,14890515,57638,1533946,15176727]
def ZgW:List ℕ:=[7147242,73817985,199246436,2176160,37395765,250996501,2539227,31346543,91842119,612604,14276857,120269192,2251785,28938463,133578171,852388,17241602,141883489,762300,11774498,61774877,243469,6370067,63363879]
def ZhX:List ℕ:=[29669177,308600706,836918347,9159278,157310927,1066763488,10527667,130283675,382873467,2591097,59892415,507756931,9323402,120537152,561456687,3581123,72157785,598983441,3151831,48775231,257734711,1026049,26588078,265856190]
def Zho:List ℕ:=[123890765,1296418466,3530033596,38701336,664609344,4547251003,43884722,544514353,1604397389,10983892,252385031,2151659951,38828455,504740088,2369593468,15086678,303448910,2538145842,13118764,203294854,1080806488,4344818,111585728,1120523101]
def Zhx:List ℕ:=[519956144,5469954751,14946051719,164073102,2818687406,19437090953,183917924,2287171681,6754286313,46701978,1067925307,9148993242,162592101,2123619911,10038312409,63816264,1281747085,10792055182,54868614,851767998,4552956724,18423604,470330641,4741743349]
def Zhr:List ℕ:=[2192184696,23170093581,63502152420,697871264,11996034670,83298552785,774242761,9649558878,28553076616,199074648,4535279984,39024087516,684029246,8972671403,42671784829,270767337,5435004830,46031320789,230619902,3585716890,19258376543,78385619,1990700444,20139472867]
def Zhk:List ℕ:=[9279857373,98495181233,270669939074,2977120656,51215053326,357844107982,3273023374,40874046472,121159852404,850846677,19324855947,166933377270,2890055960,38056184211,181966833456,1152613521,23127486452,196904623245,973317409,15158156271,81762002994,334255340,8456003930,85821439213]
def ZhY:List ℕ:=[39427133962,420055506496,1157095738316,12735967427,219283899630,1540746834547,13887446730,173758371884,515875574300,3645309312,82592562317,715989317187,12256978029,161967212588,778224281615,4920382274,98726693615,844525547966,4123870051,64322772470,348292132093,1429250537,36039200023,366825963625]
def ZgQ:List ℕ:=[168067155307,1796721961684,4959931808570,54623835785,941369000838,6647915831428,59125076653,741071626361,2203333921406,15654438755,353972969238,3078473024078,52163101389,691502507515,3337181978989,21062495553,422669730713,3631086225364,17532756042,273883690243,1488215825688,6125490333,154058133260,1572269687515]
def ZgU:List ℕ:=[718586318747,7706040417206,21314206806873,234841742987,4051031301002,28740692944309,252495895043,3170035622025,9437337054286,67373263289,1520909856521,13266333136332,222690991092,2960781953614,14345938602520,90386630816,1814338870353,15647615739147,74779515408,1169824111007,6376851541083,26314497563,660382237125,6756176461797]
def ZhC:List ℕ:=[3080844553995,33133236343056,91805525811057,1011893703144,17472010862735,124483528450351,1081345408428,13597197446807,40527643672044,290561456298,6550222366790,57290496724097,953428061734,12710499779942,61811971469390,388797023396,7807194124686,67573580881943,319869158332,5010814636878,27394615669164,113285889758,2837939529748,29100119781850]
def Zhm:List ℕ:=[13242157466955,142789260249501,396279853818532,4369153361199,75512731478578,540106413334813,4643001442564,58468200626799,174460295660752,1255541679070,28271621023697,247894426357258,4092738257139,54697985462930,266894301467199,1676051953404,33670374827200,292387636224723,1371906864726,21519326678323,117965560209738,488709961317,12224360101621,125612383814282]
def Zhl:List ℕ:=[57050475865897,616669299071086,1713970196573346,18901717869280,326989292878683,2347218602903674,19983520049298,251994435366356,752672487692526,5435254426850,122269983660662,1074597956100559,17611310828154,235913302556233,1154688258881424,7240012217951,145514172194611,1267467619288114,5898543121634,92638364772130,509094543668506,2112310258941,52769912002207,543307249952323]
def Zgo:List ℕ:=[246317688975893,2668505879723904,7427003269596327,81920555562334,1418488284945136,10216266937098040,86199539858930,1088398720229826,3253936656440932,23569819349937,529788380782778,4666253715974470,75952193735177,1019610785684946,5004847391426789,31334131754623,630089296694795,5503746718471422,25418774476148,399683193503166,2201534862820103,9146464317545,228253500626846,2354360600361006]
def ZhK:List ℕ:=[1065613866722822,11568679210058430,32238858481261618,355649304155235,6163754835665311,44530398121277723,372588098629406,4710253754712489,14094272936609115,102375901238607,2299555576569512,20294886903430471,328238244538227,4415232409207267,21730264371363407,135853586136870,2733258708541327,23937372522010463,109769359208867,1727956460221471,9538377473428006,39672408757500,989141124499554,10220211738774749]
def ZgI:List ℕ:=[4618613710094481,50239560856360855,140169327541636952,1546476235423493,26825378961750012,194361775366898668,1613546892333934,20422082654645788,61157558383524342,445352255448130,9997581363261267,88401164087062381,1421263170878057,19153697216601798,94501690648263082,589997840416562,11876519069096776,104267274595497346,474963999868013,7484773331150014,41398969171321587,172354675607337,4293928740154692,44438229882923499]
def Zgq:List ℕ:=[20052870025909369,218527520644824761,610365007970406915,6734650903078866,116919014891545490,849419409886166459,7000146563412106,88695495119917324,265815585542738864,1940157283291197,43532235201092065,385605568951595777,6165089945517974,83230029763628841,411596042726646487,2566325949758636,51686910099347894,454814087225027324,2058899147782064,32478563165689119,179978386488493778,749921943592384,18670586648289803,193516805669568949]
def ZhG:List ℕ:=[87205846923612739,951965083553362545,2661641083344617436,29369698282319349,510299206119249440,3716723227347702898,30419711586367554,385833989651260563,1157144076973406757,8463750832006489,189824136740513844,1684251096118567835,26787520928988235,362234056465358486,1795230953392943625,11179297804562257,225274721893119140,1986544693736654693,8940303846703303,141168034167712692,783648884815344030,3267618652247324,81306148804828815,843927230129785104]
def ZgD:List ℕ:=[379817085832601720,4152893306973676392,11622404247494530637,128251216140946856,2230129867910654555,16281596139296198371,132397533722153485,1680943001912475061,5044629414428878133,36970001807547791,828856689595310658,7365731257986284513,116575545205932088,1578839834878544073,7840628600364932319,48766493665165950,983209995465010717,8687774335356302181,38883462418374043,614541588810148450,3417053299483748999,14257209959206017,354577152964980579,3685348820656061752]
def ZgH:List ℕ:=[1656620336309657331,18140915642557736494,50815426497396294455,560749679657402815,9758183167900183450,71401371401432815262,577085360872261915,7333634789468677776,22022562484062759116,161683978913526672,3623775426799786898,32250787763514659532,508068301973548576,6891091476857879523,34287023561675059955,213009328044303736,4296817057861682242,38039462867238692982,169367535529701276,2679167227037486995,14920160363922948365,62286529563251417,1548400661976650977,16114084041155318849]
def ZgC:List ℕ:=[7235264703846594700,79343840228383234837,222442383138200782598,2454666775592508299,42747626548396130468,313447610336611501306,2518824066855392257,32037831486223710082,96265004868924150536,707926012652440532,15862295105807532908,141368466976787274654,2217370015967060146,30116468826424980090,150115896709287029661,931567716475129206,18801047660076537424,166743215586416147181,738769339785788587,11696179556054253261,65230760463845883322,272446150976091770,6770295347384515400,70543183297383930891]
def Zgu:List ℕ:=[31639916871957829775,347442130329136132999,974840572547294826051,10757336592137786368,187470231869743124233,1377367906100695867040,11008260917654228546,140136534872361775331,421307542198972482393,3103033794603655940,69512885205767369533,620336051979201298239,9689931479439102999,131781398256218468304,657981460251591649209,4078871026095263372,82361143382011134572,731685380975636068613,3226750079507832789,51126876671539075779,285533598437742668180,1193072882740718692,29638267383271026470,309170761064608912593]
def Zhn:List ℕ:=[138527199351641117086,1523137538276840544864,4276787682074097668145,47193312783600409368,823009876525207083539,6058161859688788579969,48169385057777462437,613696619909806044192,1845997373758654506269,13615672687447634954,304953074849611582028,2724834778789380989877,42397253464095616143,577309615662974873375,2887120840846869950323,17879218207763371902,361194163321893613368,3213952039255559290008,14111294712257884486,223760714790387029350,1251293014256302925496,5230313002773937115,129894478730935787401,1356467847402039675726]
def ZgN:List ℕ:=[607191147128994127867,6684323745177716931608,18782169836667363116848,207250852180838199665,3616656357995631253412,26669720954278536065760,211021144191192706393,2690557793428005216088,8097242708965795723588,59803075059917702904,1339198705447336163490,11980368591115389796040,185720512135241526454,2531867926937289154857,12681096956564933876517,78454045177940419590,1585667628505242177799,14130950169362098936807,61785057745225097391,980434752504642723611,5489481847307453122366,22952989780753414091,569895533199990721134,5957501390261253361396]
def Zhg:List ℕ:=[2664284185128256451375,29363907827287810782015,82564918020046280180952,911025828352324138620,15908076348414813476027,117507297372967127420012,925457799977079641913,11808412394092338595016,35554351036525233382968,262917273223801027453,5886796632469217965882,52722597216449022925726,814441999309832327532,11115422102483180512552,55752870894119247367628,344601770716631201403,6968088048767107527273,62187061225981838437233,270824219251110409297,4300580718126451788875,24107367798956526899206,100827686182786428144,2502894236014054518163,26190272703851576053473]
def Zhu:List ℕ:=[11702441832274151646203,129117865566415331325095,363284131688817117663867,4008329774685110427359,70035237495785566700508,518159243209779596726401,4062921214648832024970,51877331757754519590775,156269797782343915822271,1156928910132194658359,25900872546234107044012,232220851280980435392453,3575310013480580589995,48847294189183204848037,245344199568716031859006,1515073627009380940649,30649529098927704041973,273909169138899637548581,1188375073200880669366,18883584099762437230264,105972157279535812869592,443331789907958216670,11002977794848369481530,115243494443103347853640]
def ZhD:List ℕ:=[51450684346376927646179,568269867096170706537756,1599849846668413281823458,17651266480896803250624,308592774678574877319460,2286641509106341931154636,17854534782738235050895,228128110766483807883550,687484505089952138572743,5095281875054786737951,114059622507249512948192,1023684013371789235721483,15710771606959262073562,214863874669160160099165,1080596477960797612415871,6667212010064463916695,134934472863176143154766,1207461943744845854859334,5219850124781026683329,82998054428769653318116,466268853367312977849511,1951045630447485927198,48414773529600517803033,507544524760692855766695]
def ZhL:List ℕ:=[226414407307473600041826,2503224883879201472867284,7051412419255144264110515,77794792064594630744493,1360843133445502469750754,10098449942172208726706027,78535485942622052202406,1004094902650589369508432,3027169629863480528742174,22458820639108139676092,502705692397446950195068,4516214889216737067626312,69101950827273730896803,945964592602019314754019,4763353997549500796835310,29365044912770931227153,594555762171650012214674,5327020173926689014616379,22949816657793021788846,365137549931526342620588,2053356251735474695125968,8593650017885119841626,213219250667538768862494,2237151301927480826394626]
def ZgM:List ℕ:=[997231957283762905124949,11035817745397130514989429,31104304550228246744886269,343139819461665634630824,6005755570032349642430520,44629236133308718033958928,345757023924947102371464,4423303004156312449459706,13340692667791209437592580,99071137746574172647987,2217396709293930460323125,19939396179619972102431856,304209199372068230786319,4168277216696772173404357,21013930378752056933434580,129442167912298116676304,2621897680796754596473545,23519278081743305689716738,100994306581730191878498,1607794901629766511581998,9050185114128253916071986,37882875746352172149817,939805549996261540045046,9868779059009143241942212]
def Zhq:List ℕ:=[4395920824826549483691941,48691398071411741156770362,137308322459461807559416464,1514685372187133628250431,26524650558382116120524601,197369227509013434085322195,1523510893995865179092812,19501907385756935478371538,58839752733998821607821465,437354998271142101986451,9788253589868337760906679,88097560093568651031414288,1340371776745428539755773,18381945092174908697175722,92775113998966444936265146,571036085447367184352167,11571147300462812252002711,103914972121226597398321892,444828161671521275019451,7085527875121764184802282,39920788560861424449807267,167127407545986176874481,4145683480672326981723385,43567520928530470387304325]
def Zgr:List ℕ:=[19393161359669291088053023,214994719340671858736737660,606583684718462141256620660,6690987418362906012841542,117230397888529430944990425,873418946857258864802242016,6718504942156841714696580,86049759152216842074187472,259715783292584640715625562,1932119381009200568765237,43239907208039797370449278,389508450202421777754468227,5910606197013683111942372,81126654826807540389237335,409893598598269098922033622,2521035712657770560164096,51104572696943924297754555,459444862980730741830550846,1960865892267007281079263,31251026867892280520357480,176227473803192745878513970,737865609951324943177746,18301445080596661903208315,192477131119961059261042985]
def Zis:List (List ℕ):=[Zgr,Zhq,ZgM,ZhL,ZhD,Zhu,Zhg,ZgN,Zhn,Zgu,ZgC,ZgH,ZgD,ZhG,Zgq,ZgI,ZhK,Zgo,Zhl,Zhm,ZhC,ZgU,ZgQ,ZhY,Zhk,Zhr,Zhx,Zho,ZhX,ZgW,ZhB,ZhA,ZhT,ZgO,ZhQ,Zhs,Ziz,ZiB,Zil,ZhZ,Zip,Zig,Zih,Ziu,Ziq,Zic]
lemma ZfJ:Zie 1 3 15 (Zis.drop 30)=true:=by decide
lemma Zfz:ZeH 1 3 20 5 (Zis.drop 25)=true:=by decide
lemma Zfv:ZeH 1 3 25 5 (Zis.drop 20)=true:=by decide
lemma ZfM:ZeH 1 3 30 5 (Zis.drop 15)=true:=by decide
lemma ZfK:ZeH 1 3 35 5 (Zis.drop 10)=true:=by decide
lemma Zfx:ZeH 1 3 40 5 (Zis.drop 5)=true:=by decide
lemma ZfE:ZeH 1 3 45 5 Zis=true:=by decide
lemma ZdN:Zie 1 3 45 Zis=true:=by
 have h20:Zie 1 3 20 (Zis.drop 25)=true:=by
  refine ZaD 1 3 5 20 (Zis.drop 25) (by omega) Zfz ?_
  simpa [List.drop_drop] using ZfJ
 have h25:Zie 1 3 25 (Zis.drop 20)=true:=by
  refine ZaD 1 3 5 25 (Zis.drop 20) (by omega) Zfv ?_
  simpa [List.drop_drop] using h20
 have h30:Zie 1 3 30 (Zis.drop 15)=true:=by
  refine ZaD 1 3 5 30 (Zis.drop 15) (by omega) ZfM ?_
  simpa [List.drop_drop] using h25
 have h35:Zie 1 3 35 (Zis.drop 10)=true:=by
  refine ZaD 1 3 5 35 (Zis.drop 10) (by omega) ZfK ?_
  simpa [List.drop_drop] using h30
 have h40:Zie 1 3 40 (Zis.drop 5)=true:=by
  refine ZaD 1 3 5 40 (Zis.drop 5) (by omega) Zfx ?_
  simpa [List.drop_drop] using h35
 exact ZaD 1 3 5 45 Zis (by omega) ZfE h40
def Ziw (a b:ℕ):Bool:=
 let n:=a+b+1
 let k:=n+2
 let m:=b+1
 let cmax:=(a+2) / 2
 let dmin:=k - cmax
 let r:=(k+2*m - 5) / (dmin - 3)
 let p00:=Zgv Zis 45 3 (a+2) false false 1
 decide (a <= 43) && decide (2 <= a + b) && decide (3 < dmin) && decide (0 < r) &&
  decide (2*r*k*ZhN a b<=p00*Zgj b)
lemma ZeQ {n m : ℕ} (h1 : 1 <= m) (h2 : m <= n)
  (hok:Ziw (n - m) (m - 1)=true):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 set a:=n - m
 set b:=m - 1
 have hbB:a+b+1=n:=by omega
 have hbn:b+1=m:=by omega
 have hbg:a+b+3=n+2:=by omega
 dsimp only [Ziw] at hok
 simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
 rcases hok with ⟨⟨⟨⟨hl8,hf8⟩,hdX⟩,hbO⟩,hbh⟩
 set cmax:=(a+2) / 2
 set dmin:=(a+b+1+2) - cmax
 set r:=(a+b+1+2+2*(b+1) - 5) / (dmin - 3)
 have haX:3<n+2 - cmax:=by omega
 have hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3):=by
  have hb8:=Nat.lt_mul_div_succ (n+2+2*m - 5) (show 0<n+2 - cmax - 3 by omega)
  have hU:2*(2*n+3+m) - 3*(n+3)=n+2+2*m - 5:=by omega
  have hZ:(n+2+2*m - 5) / (n+2 - cmax - 3)=r:=by dsimp only [r,dmin]; congr 1<;>omega
  rw [hZ] at hb8; linarith
 refine Zc (cmax:=cmax) (r:=r) (by omega) h1 h2 haX hbO hr ?_
 have hps:=ZE a b hf8
 rw [hbg,hbn] at hps
 refine le_trans ?_ hps
 rw [ZeV,ZeC] at hbh
 have hQ:=ZN 1 3 (by omega) 45 Zis ZdN
 have hd0 : Zgv Zis 45 3 (a + 2) false false 1 <=
   (Zdg (a+2) false false 0).card:=by
  rw [Zgv,Zal]
  have h0:=hQ (a+2) (by omega) false false false 1 (by omega)
  have hU:=hQ (a+2) (by omega) false false true 1 (by omega)
  have hz:((1:ℕ):ℤ) - ((1:ℕ):ℤ)=0:=by norm_num
  rw [hz] at h0 hU
  exact Nat.add_le_add h0 hU
 have hle : 2 * r * (n + 2) * ZiW a b <=
   Zgv Zis 45 3 (a+2) false false 1*catalan b:=by
  simpa [<- hbB] using hbh
 exact le_trans hle (Nat.mul_le_mul_right _ hd0)
lemma ZV :
  ∀ a ∈ Finset.Icc 32 43, ∀ b ∈ Finset.range 9,
   (if 40<=a+b then Ziw a b else true)=true:=by
 decide
lemma ZiJ {n m : ℕ} (hn6 : 6 <= n) (h1 : 1 <= m) (h2 : m <= n)
  (ha:n - m<44) (hb:m - 1<9) (hns:ZhI n m=false):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 by_cases hhx:n<=40
 ·
  have hd6 := ZaP 10 41 Zio ZY (n + 1) (by omega) ZeZ
  dsimp only [ZeU] at hd6
  rw [if_neg (by omega),List.all_eq_true] at hd6
  have hag:=hd6 (m - 1) (List.mem_range.mpr hb)
  simp only [Nat.add_sub_cancel, show m - 1 + 1 = m by omega, if_neg (by omega : ¬ n < m),
   hns,Bool.false_eq_true,↓reduceIte] at hag
  by_cases ht1:(12<=n - m∧ZiS (n - m) (m - 1)=true)
  · exact ZfW h1 h2 ht1.2
  ·
   have hak:(decide (12<=n - m) && ZiS (n - m) (m - 1))=false:=by
    cases h12:decide (12<=n - m)<;>cases ht:ZiS (n - m) (m - 1)
    · rfl
    · rfl
    · rfl
    · exact False.elim (ht1 ⟨of_decide_eq_true h12,ht⟩)
   rw [hak] at hag
   exact Zau hn6 hhx h1 h2 hag
 ·
  have haE := ZV (n - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
   (m - 1) (Finset.mem_range.mpr hb)
  rw [if_pos (by omega)] at haE
  exact ZeQ h1 h2 haE
def ZiF (M C:ℕ) (a b hl:Bool) (d c:ℕ):ℕ:= (((if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0))*M+d)*C+c
def ZiE (tbl:List (List ℕ)) (N M C L:ℕ) (a b hl:Bool) (d c:ℕ):ℕ:= (tbl.getD (N - L) []).getD (ZiF M C a b hl d c) 0
def Zgi (tbl:List (List ℕ)) (N M C L:ℕ) (a b:Bool) (d c:ℕ):ℕ:= ZiE tbl N M C L a b false d c+ZiE tbl N M C L a b true d c
def Zfn (D M C N L:ℕ) (prev:List (List ℕ)) (a b hl:Bool) (d c:ℕ):ℕ:=
 if L<2 then 0
 else if L=2 then (if hl=false∧d=D∧c=0 then 1 else 0)
 else if hl=false then
  Zgi prev N M C (L - 1) false b d c+
  (if a=false∧1<=c∧d+1<M then ZiE prev N M C (L - 1) true b true (d+1) (c - 1) else 0)+
  (if 1<=d then Zgi prev N M C (L - 1) false b (d - 1) c else 0)+
  (if a=false∧1<=c then Zgi prev N M C (L - 1) true b d (c - 1) else 0)
 else
  (if 1<=d then Zgi prev N M C (L - 1) a false (d - 1) c else 0)+
  (if b=false∧1<=c then Zgi prev N M C (L - 1) a true d (c - 1) else 0)+
  ((List.range (L - 3)).map fun i=>
   let t:=i+2
   ((List.range M).map fun dL=>
    ((List.range (c+1)).map fun cL=>
     (if 1<=c∧cL<=c - 1∧dL<=d+D∧d+D - dL<M then
       Zgi prev N M C t a true dL cL *
        Zgi prev N M C (L - t) true b (d+D - dL) (c - 1 - cL)
      else 0)+
     (if dL+1<=d+D∧d+D - dL - 1<M then
       Zgi prev N M C t a false dL cL *
        Zgi prev N M C (L - t) false b (d+D - dL - 1) (c - cL)
      else 0)+
     (if 1<=c∧cL<=c - 1∧dL+1<=d+D∧d+D - dL - 1<M then
       Zgi prev N M C t a true dL cL *
        Zgi prev N M C (L - t) true b (d+D - dL - 1) (c - 1 - cL)
      else 0)+
     (if dL+2<=d+D∧d+D - dL - 2<M then
       Zgi prev N M C t a false dL cL *
        Zgi prev N M C (L - t) false b (d+D - dL - 2) (c - cL)
      else 0)).sum).sum).sum
lemma ZbO {row : List ℕ} {prev : List (List ℕ)} {N M C L : ℕ} (hL : L <= N)
  (a b hl:Bool) (d c:ℕ):
  ZiE (row::prev) (N+1) M C L a b hl d c=ZiE prev N M C L a b hl d c:=by
 simp only [ZiE,show N+1 - L=(N - L)+1 by omega,List.getD_cons_succ]
def ZaB (D M C L lo len:ℕ) (row:List ℕ) (prev:List (List ℕ)):Bool:=
 (List.range len).all fun off=>
  let idx:=lo+off
  let c:=idx%C
  let q1:=idx / C
  let d:=q1%M
  let q2:=q1 / M
  let hl:=q2%2==1
  let b:=(q2 / 2)%2==1
  let a:=(q2 / 4)%2==1
  decide (row.getD idx 0=Zfn D M C (L - 1) L prev a b hl d c)
def Zfe (D M C L:ℕ) (row:List ℕ) (prev:List (List ℕ)):Bool:= ZaB D M C L 0 (8*M*C) row prev
lemma ZO (D M C L lo len1 len2 : ℕ) (row : List ℕ) (prev : List (List ℕ))
  (h1:ZaB D M C L lo len1 row prev=true)
  (h2:ZaB D M C L (lo+len1) len2 row prev=true):
  ZaB D M C L lo (len1+len2) row prev=true:=by
 simp only [ZaB,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h1 h2 ⊢
 intro off hjB
 by_cases hY:off<len1
 · exact h1 off hY
 ·
  have := h2 (off - len1) (by omega)
  rwa [show lo+len1+(off - len1)=lo+off by omega] at this
lemma ZaJ (D M C L q : ℕ) (hq : 4 * q = 8 * M * C) (row : List ℕ) (prev : List (List ℕ))
  (h0:ZaB D M C L 0 q row prev=true)
  (h1:ZaB D M C L q q row prev=true)
  (h2:ZaB D M C L (2*q) q row prev=true)
  (h3:ZaB D M C L (3*q) q row prev=true):
  Zfe D M C L row prev=true:=by
 dsimp only [Zfe]
 rw [<- hq]
 have h01:=ZO D M C L 0 q q row prev h0 (by simpa using h1)
 have h02 := ZO D M C L 0 (q + q) q row prev h01
  (by rwa [show 0+(q+q)=2*q by omega])
 have h03 := ZO D M C L 0 (q + q + q) q row prev h02
  (by rwa [show 0+(q+q+q)=3*q by omega])
 rwa [show q+q+q+q=4*q by omega] at h03
lemma ZaF {D M C N : ℕ} (hM : 0 < M) (hC : 0 < C) {row : List ℕ} {prev : List (List ℕ)}
  (h:Zfe D M C (N+1) row prev=true)
  (a b hl:Bool) {d c:ℕ} (hd:d<M) (hc:c<C):
  ZiE (row :: prev) (N + 1) M C (N + 1) a b hl d c =
   Zfn D M C N (N+1) prev a b hl d c:=by
 simp only [Zfe, ZaB, List.all_eq_true, List.mem_range,
  decide_eq_true_eq,Nat.add_sub_cancel,Nat.zero_add] at h
 have hY:ZiF M C a b hl d c<8*M*C:=by
  dsimp only [ZiF]
  have hq:((if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0))*M+d<8*M:=by cases a<;>cases b<;>cases hl<;>simp<;>nlinarith
  nlinarith
 have ho:=h (ZiF M C a b hl d c) hY
 simp only [ZiE,Nat.sub_self,List.getD_cons_zero]
 rw [ho]
 set k0:=(if a then 4 else 0)+(if b then 2 else 0)+(if hl then 1 else 0)
 have hcw:ZiF M C a b hl d c=(k0*M+d)*C+c:=rfl
 have hiw:ZiF M C a b hl d c%C=c:=by rw [hcw,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hc]
 have hgq:ZiF M C a b hl d c / C=k0*M+d:=by rw [hcw,Nat.mul_comm,Nat.mul_add_div hC,Nat.div_eq_of_lt hc,add_zero]
 have hiv:(ZiF M C a b hl d c / C)%M=d:=by rw [hgq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hd]
 have heY:(ZiF M C a b hl d c / C) / M=k0:=by rw [hgq,Nat.mul_comm,Nat.mul_add_div hM,Nat.div_eq_of_lt hd,add_zero]
 have ha:((ZiF M C a b hl d c / C / M / 4)%2==1)=a:=by rw [heY]; dsimp only [k0]; cases a<;>cases b<;>cases hl<;>decide
 have hb:((ZiF M C a b hl d c / C / M / 2)%2==1)=b:=by rw [heY]; dsimp only [k0]; cases a<;>cases b<;>cases hl<;>decide
 have hh:((ZiF M C a b hl d c / C / M)%2==1)=hl:=by rw [heY]; dsimp only [k0]; cases a<;>cases b<;>cases hl<;>decide
 rw [hiw,hiv,ha,hb,hh]
def ZgF (D M C : ℕ) : ℕ -> List (List ℕ) -> Bool
 | 0,[row0]=>row0==List.replicate (8*M*C) 0
 | L+1,row::prev=>Zfe D M C (L+1) row prev && ZgF D M C L prev
 | _,_=>false
lemma ZdC (D M C L : ℕ) (row : List ℕ) (prev : List (List ℕ))
  (h1:Zfe D M C (L+1) row prev=true)
  (h2:ZgF D M C L prev=true):
  ZgF D M C (L+1) (row::prev)=true:=by
 simp [ZgF,h1,h2]
lemma Zu (D M C N : ℕ) (prev : List (List ℕ))
  (haw : ∀ L' ≤ N, ∀ a' b' hdx, ∀ d' < M, ∀ c' < C,
   ZiE prev N M C L' a' b' hdx d' c'<=(Zfu L' a' b' hdx ((d':ℤ) - D) c').card)
  (a b hl:Bool) {d c:ℕ} (hd:d<M) (hc:c<C):
  Zfn D M C N (N + 1) prev a b hl d c <=
   (Zfu (N+1) a b hl ((d:ℤ) - D) c).card:=by
 have hG : ∀ L' ≤ N, ∀ a' b', ∀ d' < M, ∀ c' < C,
   Zgi prev N M C L' a' b' d' c' <=
    (ZfI L' a' b' ((d':ℤ) - D) c').card:=fun L' hL' a' b' d' hd' c' hc'=>by
  rw [Zgi,ZaX]
  exact Nat.add_le_add (haw L' hL' a' b' false d' hd' c' hc') (haw L' hL' a' b' true d' hd' c' hc')
 dsimp only [Zfn]
 by_cases h2:N+1<2
 · rw [if_pos h2]; exact Nat.zero_le _
 ·
  rw [if_neg h2]
  by_cases hbU:N+1=2
  ·
   rw [if_pos hbU]
   split_ifs with hak
   · rw [hbU,hak.1,hak.2.1,hak.2.2,sub_self]; exact Zbe 2 a b
   · exact Nat.zero_le _
  ·
   rw [if_neg hbU]
   have hL3:3<=N+1:=by omega
   cases hl
   ·
    simp only [↓reduceIte, Nat.add_sub_cancel]
    refine le_trans ?_ (Zac hL3 a b ((d:ℤ) - D) c)
    simp only [Nat.add_sub_cancel]
    have h1 : Zgi prev N M C N false b d c <=
      (Zfu N false b false ((d:ℤ) - D) c).card+
      (Zfu N false b true ((d:ℤ) - D) c).card:=
     Nat.add_le_add (haw N le_rfl false b false d hd c hc) (haw N le_rfl false b true d hd c hc)
    have hZ : (if a = false ∧ 1 <= c ∧ d + 1 < M then ZiE prev N M C N true b true (d + 1) (c - 1) else 0) <=
      (if a=false∧1<=c then (Zfu N true b true ((d:ℤ) - D+1) (c - 1)).card else 0):=by
     by_cases hac:a=false∧1<=c
     ·
      rw [if_pos hac]
      split_ifs with hd1
      ·
       have := haw N le_rfl true b true (d + 1) hd1.2.2 (c - 1) (by omega)
       rwa [show ((d+1:ℕ):ℤ) - D=(d:ℤ) - D+1 by omega] at this
      · exact Nat.zero_le _
     · rw [if_neg (fun h=>hac ⟨h.1,h.2.1⟩),if_neg hac]
    have h3 : (if 1 <= d then Zgi prev N M C N false b (d - 1) c else 0) <=
      (Zfu N false b false ((d:ℤ) - D - 1) c).card+
      (Zfu N false b true ((d:ℤ) - D - 1) c).card:=by
     split_ifs with hd1
     ·
      have h3a := haw N le_rfl false b false (d - 1) (by omega) c hc
      have h3b:=haw N le_rfl false b true (d - 1) (by omega) c hc
      have hz:((d - 1:ℕ):ℤ) - D=(d:ℤ) - D - 1:=by omega
      rw [hz] at h3a h3b; exact Nat.add_le_add h3a h3b
     · exact Nat.zero_le _
    have h4 : (if a = false ∧ 1 <= c then Zgi prev N M C N true b d (c - 1) else 0) <=
      (if a=false∧1<=c then
       (Zfu N true b false ((d:ℤ) - D) (c - 1)).card+
       (Zfu N true b true ((d:ℤ) - D) (c - 1)).card else 0):=by
     split_ifs with hac
     ·
      exact Nat.add_le_add (haw N le_rfl true b false d hd (c - 1) (by omega))
       (haw N le_rfl true b true d hd (c - 1) (by omega))
     · exact Nat.zero_le _
    omega
   ·
    simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_sub_cancel]
    let Rd:Finset ℤ:=(Finset.range M).image fun dL:ℕ=>(dL:ℤ) - D
    refine le_trans ?_ (Zag hL3 a b ((d:ℤ) - D) c Rd)
    simp only [Nat.add_sub_cancel]
    have hE0 : (if 1 <= d then Zgi prev N M C N a false (d - 1) c else 0) <=
      (ZfI N a false ((d:ℤ) - D - 1) c).card:=by
     split_ifs with hd1
     ·
      have := hG N le_rfl a false (d - 1) (by omega) c hc
      rwa [show ((d - 1:ℕ):ℤ) - D=(d:ℤ) - D - 1 by omega] at this
     · exact Nat.zero_le _
    have hE1 : (if b = false ∧ 1 <= c then Zgi prev N M C N a true d (c - 1) else 0) <=
      (if b=false∧1<=c then (ZfI N a true ((d:ℤ) - D) (c - 1)).card else 0):=by
     split_ifs with hbc
     · exact hG N le_rfl a true d hd (c - 1) (by omega)
     · exact Nat.zero_le _
    have hSp:((List.range (N+1 - 3)).map fun i=>
      let t:=i+2
      ((List.range M).map fun dL=>
       ((List.range (c+1)).map fun cL=>
         (if 1<=c∧cL<=c - 1∧dL<=d+D∧d+D - dL<M then
           Zgi prev N M C t a true dL cL *
             Zgi prev N M C (N+1 - t) true b (d+D - dL) (c - 1 - cL)
          else 0)+
         (if dL+1<=d+D∧d+D - dL - 1<M then
           Zgi prev N M C t a false dL cL *
             Zgi prev N M C (N+1 - t) false b (d+D - dL - 1) (c - cL)
          else 0)+
         (if 1<=c∧cL<=c - 1∧dL+1<=d+D∧d+D - dL - 1<M then
           Zgi prev N M C t a true dL cL *
             Zgi prev N M C (N+1 - t) true b (d+D - dL - 1) (c - 1 - cL)
          else 0)+
         (if dL+2<=d+D∧d+D - dL - 2<M then
           Zgi prev N M C t a false dL cL *
             Zgi prev N M C (N+1 - t) false b (d+D - dL - 2) (c - cL)
          else 0)).sum).sum).sum<=
      ∑ t ∈ Finset.Icc 2 (N + 1 - 2),
       ∑ dL ∈ Rd, ∑ cL ∈ Finset.range (c + 1),
         ((if 1<=c∧cL<=c - 1 then
             (ZfI t a true dL cL).card *
              (ZfI (N+1 - t) true b (((d:ℤ) - D) - dL) (c - 1 - cL)).card
           else 0)+
          (ZfI t a false dL cL).card *
            (ZfI (N+1 - t) false b (((d:ℤ) - D) - dL - 1) (c - cL)).card+
          (if 1<=c∧cL<=c - 1 then
             (ZfI t a true dL cL).card *
              (ZfI (N+1 - t) true b (((d:ℤ) - D) - dL - 1) (c - 1 - cL)).card
           else 0)+
          (ZfI t a false dL cL).card *
            (ZfI (N+1 - t) false b (((d:ℤ) - D) - dL - 2) (c - cL)).card):=by
     rw [Zs]
     have hgc:Finset.Icc 2 (N+1 - 2)=(Finset.range (N+1 - 3)).image (fun i=>i+2):=by
      ext t; simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
      constructor
      · intro ⟨ht2,htN⟩; exact ⟨t - 2,by omega,by omega⟩
      · rintro ⟨i,hi,rfl⟩; omega
     rw [hgc,Finset.sum_image (by intro i _ j _ h; dsimp at h; omega)]
     refine Finset.sum_le_sum fun i hi=> ?_
     have hi':i<N+1 - 3:=Finset.mem_range.mp hi
     set t:=i+2
     have htN:t<=N:=by omega
     have he9:N+1 - t<=N:=by omega
     rw [Zs]
     have hdf:Set.InjOn (fun dL:ℕ=>(dL:ℤ) - D) (Finset.range M:Set ℕ):=by intro x _ y _ h; dsimp at h; omega
     dsimp only [Rd]
     rw [Finset.sum_image hdf]
     refine Finset.sum_le_sum fun dL hdL=> ?_
     have he4:dL<M:=Finset.mem_range.mp hdL
     rw [Zs]
     refine Finset.sum_le_sum fun cL hcL=> ?_
     have hl5:cL<=c:=by have:=Finset.mem_range.mp hcL; omega
     have hA:(if 1<=c∧cL<=c - 1∧dL<=d+D∧d+D - dL<M then
       Zgi prev N M C t a true dL cL *
         Zgi prev N M C (N+1 - t) true b (d+D - dL) (c - 1 - cL) else 0)<=
       (if 1<=c∧cL<=c - 1 then
         (ZfI t a true ((dL : ℤ) - D) cL).card *
           (ZfI (N+1 - t) true b (((d:ℤ) - D) - ((dL:ℤ) - D)) (c - 1 - cL)).card
        else 0):=by
      by_cases hcc:1<=c∧cL<=c - 1
      ·
       rw [if_pos hcc]
       split_ifs with hdd
       ·
         have hL := hG t htN a true dL he4 cL (by omega)
         have hR:=hG (N+1 - t) he9 true b (d+D - dL) hdd.2.2.2 (c - 1 - cL) (by omega)
         have hz:((d+D - dL:ℕ):ℤ) - D=((d:ℤ) - D) - ((dL:ℤ) - D):=by omega
         rw [hz] at hR; exact Nat.mul_le_mul hL hR
       · exact Nat.zero_le _
      · rw [if_neg (fun h=>hcc ⟨h.1,h.2.1⟩),if_neg hcc]
     have hB:(if dL+1<=d+D∧d+D - dL - 1<M then
       Zgi prev N M C t a false dL cL *
         Zgi prev N M C (N+1 - t) false b (d+D - dL - 1) (c - cL) else 0)<=
       (ZfI t a false ((dL : ℤ) - D) cL).card *
         (ZfI (N+1 - t) false b (((d:ℤ) - D) - ((dL:ℤ) - D) - 1) (c - cL)).card:=by
      split_ifs with hdd
      ·
       have hL := hG t htN a false dL he4 cL (by omega)
       have hR:=hG (N+1 - t) he9 false b (d+D - dL - 1) hdd.2 (c - cL) (by omega)
       have hz:((d+D - dL - 1:ℕ):ℤ) - D=((d:ℤ) - D) - ((dL:ℤ) - D) - 1:=by omega
       rw [hz] at hR; exact Nat.mul_le_mul hL hR
      · exact Nat.zero_le _
     have hC':(if 1<=c∧cL<=c - 1∧dL+1<=d+D∧d+D - dL - 1<M then
       Zgi prev N M C t a true dL cL *
         Zgi prev N M C (N+1 - t) true b (d+D - dL - 1) (c - 1 - cL) else 0)<=
       (if 1<=c∧cL<=c - 1 then
         (ZfI t a true ((dL : ℤ) - D) cL).card *
           (ZfI (N+1 - t) true b (((d:ℤ) - D) - ((dL:ℤ) - D) - 1) (c - 1 - cL)).card
        else 0):=by
      by_cases hcc:1<=c∧cL<=c - 1
      ·
       rw [if_pos hcc]
       split_ifs with hdd
       ·
         have hL := hG t htN a true dL he4 cL (by omega)
         have hR:=hG (N+1 - t) he9 true b (d+D - dL - 1) hdd.2.2.2 (c - 1 - cL) (by omega)
         have hz:((d+D - dL - 1:ℕ):ℤ) - D=((d:ℤ) - D) - ((dL:ℤ) - D) - 1:=by omega
         rw [hz] at hR; exact Nat.mul_le_mul hL hR
       · exact Nat.zero_le _
      · rw [if_neg (fun h=>hcc ⟨h.1,h.2.1⟩),if_neg hcc]
     have hD':(if dL+2<=d+D∧d+D - dL - 2<M then
       Zgi prev N M C t a false dL cL *
         Zgi prev N M C (N+1 - t) false b (d+D - dL - 2) (c - cL) else 0)<=
       (ZfI t a false ((dL : ℤ) - D) cL).card *
         (ZfI (N+1 - t) false b (((d:ℤ) - D) - ((dL:ℤ) - D) - 2) (c - cL)).card:=by
      split_ifs with hdd
      ·
       have hL := hG t htN a false dL he4 cL (by omega)
       have hR:=hG (N+1 - t) he9 false b (d+D - dL - 2) hdd.2 (c - cL) (by omega)
       have hz:((d+D - dL - 2:ℕ):ℤ) - D=((d:ℤ) - D) - ((dL:ℤ) - D) - 2:=by omega
       rw [hz] at hR; exact Nat.mul_le_mul hL hR
      · exact Nat.zero_le _
     exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC') hD'
    exact Nat.add_le_add (Nat.add_le_add hE0 hE1) hSp
lemma ZH (D M C : ℕ) (hM : 0 < M) (hC : 0 < C) :
  ∀ N tbl, ZgF D M C N tbl = true ->
   ∀ L ≤ N, ∀ a b hl, ∀ d < M, ∀ c < C,
    ZiE tbl N M C L a b hl d c<=(Zfu L a b hl ((d:ℤ) - D) c).card:=by
 intro N
 induction N with
 | zero=>
  intro tbl hQ L hL a b hl d _ c _
  have hL0:L=0:=by omega
  subst hL0
  cases tbl with
  | nil=>simp [ZgF] at hQ
  | cons row0 rest=>
   cases rest with
   | cons _ _=>simp [ZgF] at hQ
   | nil=>
    simp only [ZgF,beq_iff_eq] at hQ
    subst hQ
    simp only [ZiE,Nat.sub_self,List.getD_cons_zero]
    by_cases hY:ZiF M C a b hl d c<8*M*C
    · rw [List.getD_eq_getElem _ _ (by simp [hY])]; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
 | succ N ih=>
  intro tbl hQ L hL a b hl d hd c hc
  cases tbl with
  | nil=>simp [ZgF] at hQ
  | cons row prev=>
   simp only [ZgF,Bool.and_eq_true] at hQ
   rcases lt_or_eq_of_le hL with hY | rfl
   ·
    rw [ZbO (by omega)]
    exact ih prev hQ.2 L (by omega) a b hl d hd c hc
   · rw [ZaF hM hC hQ.1 a b hl hd hc]; exact Zu D M C N prev (ih prev hQ.2) a b hl hd hc
def Zgy:List ℕ:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ZgA:List ℕ:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ZgR:List ℕ:=[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def Zhp:List ℕ:=[0,0,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
def ZgG:List ℕ:=[0,0,1,0,0,0,1,4,1,0,0,0,3,4,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,2,5,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,3,3,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,3,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,3,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,3,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,2,0,0,0,0,3,0,0,0,0,0]
def ZhP:List ℕ:=[0,0,3,0,0,0,1,9,11,0,0,0,6,23,8,0,0,0,10,14,0,0,0,0,0,0,0,0,0,0,0,3,7,0,0,0,3,21,10,0,0,0,11,22,0,0,0,0,0,0,1,0,0,0,1,7,4,0,0,0,6,18,3,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,3,15,3,0,0,0,11,16,0,0,0,0,0,0,1,0,0,0,1,6,3,0,0,0,6,15,2,0,0,0,10,9,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,3,18,4,0,0,0,11,18,0,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,6,10,0,0,0,0,10,6,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,3,12,0,0,0,0,11,12,0,0,0,0]
def Zgp:List ℕ:=[0,0,6,4,0,0,1,16,48,10,0,0,10,76,87,6,0,0,30,101,45,0,0,0,0,0,0,1,0,0,0,4,24,7,0,0,4,54,87,7,0,0,26,135,69,0,0,0,0,0,3,0,0,0,1,13,25,0,0,0,10,62,46,0,0,0,30,81,24,0,0,0,0,0,0,0,0,0,0,3,11,0,0,0,4,42,41,0,0,0,26,106,33,0,0,0,0,0,3,0,0,0,1,12,21,0,0,0,10,56,36,0,0,0,30,80,18,0,0,0,0,0,0,0,0,0,0,4,15,0,0,0,4,48,51,0,0,0,26,116,39,0,0,0,0,0,1,0,0,0,1,9,7,0,0,0,10,42,12,0,0,0,30,60,6,0,0,0,0,0,0,0,0,0,0,3,5,0,0,0,4,36,17,0,0,0,26,87,13,0,0,0]
def Zhz:List ℕ:=[0,0,10,23,0,0,1,25,142,109,0,0,15,190,466,156,0,0,70,422,484,70,0,0,0,0,0,5,0,0,0,5,58,67,0,0,5,110,384,160,0,0,50,480,701,102,0,0,0,0,6,6,0,0,1,21,87,29,0,0,15,160,288,42,0,0,70,347,291,19,0,0,0,0,0,1,0,0,0,4,33,15,0,0,5,90,222,37,0,0,50,395,414,24,0,0,0,0,6,5,0,0,1,20,78,22,0,0,15,150,246,30,0,0,70,366,288,13,0,0,0,0,0,2,0,0,0,5,42,22,0,0,5,100,264,49,0,0,50,425,474,30,0,0,0,0,3,0,0,0,1,16,39,0,0,0,15,120,123,0,0,0,70,291,144,0,0,0,0,0,0,0,0,0,0,4,21,0,0,0,5,80,132,0,0,0,50,340,237,0,0,0]
def ZgB:List ℕ:=[0,0,15,76,29,0,1,36,335,588,93,0,21,400,1725,1476,109,0,140,1322,2826,1250,43,0,0,0,0,14,10,0,0,6,115,312,63,0,6,195,1200,1314,111,0,85,1295,3743,1855,59,0,0,0,10,31,0,0,1,31,226,243,0,0,21,345,1170,615,0,0,140,1112,1846,503,0,0,0,0,0,5,0,0,0,5,74,117,0,0,6,165,780,501,0,0,85,1100,2481,736,0,0,0,0,10,28,0,0,1,30,210,204,0,0,21,330,1050,492,0,0,140,1202,2035,488,0,0,0,0,0,8,0,0,0,6,90,156,0,0,6,180,900,624,0,0,85,1170,2781,880,0,0,0,0,6,7,0,0,1,25,126,51,0,0,21,275,630,123,0,0,140,992,1215,122,0,0,0,0,0,2,0,0,0,5,54,39,0,0,6,150,540,156,0,0,85,975,1674,220,0,0]
def Zgw:List ℕ:=[0,0,21,190,231,0,1,49,681,2190,1179,0,28,749,5055,8421,2372,0,252,3437,11866,10711,1690,0,0,0,0,30,70,0,0,7,201,1010,721,0,7,315,3030,6550,2188,0,133,2940,14175,15471,2483,0,0,0,15,96,48,0,1,43,490,1116,246,0,28,658,3650,4320,499,0,252,2947,8244,5244,342,0,0,0,0,14,11,0,0,6,140,484,134,0,7,273,2125,3170,413,0,133,2555,10109,7791,498,0,0,0,15,90,39,0,1,42,465,990,195,0,28,637,3375,3690,376,0,252,3212,9494,5895,322,0,0,0,0,20,20,0,0,7,165,610,185,0,7,294,2400,3800,536,0,133,2695,11159,9063,620,0,0,0,10,36,0,0,1,36,310,396,0,0,28,546,2250,1476,0,0,252,2722,6277,2355,0,0,0,0,0,8,0,0,0,6,110,244,0,0,7,252,1600,1520,0,0,133,2310,7472,3648,0,0]
def Zgd:List ℕ:=[0,0,28,400,1021,244,1,64,1246,6450,7601,916,36,1288,12593,35105,23013,1532,420,7826,40033,61806,23691,942,0,0,0,55,271,96,0,8,322,2615,4162,606,8,476,6615,24100,19140,1426,196,5922,43027,84136,35679,1338,0,0,21,230,347,0,1,57,939,3730,2599,0,36,1148,9513,20412,7936,0,420,6818,29160,34274,7755,0,0,0,0,30,77,0,0,7,237,1450,1318,0,8,420,4893,13450,6134,0,196,5236,32282,48664,12177,0,0,0,21,220,301,0,1,56,903,3420,2201,0,36,1120,8967,18171,6460,0,420,7441,34126,41153,8733,0,0,0,0,40,121,0,0,8,273,1760,1716,0,8,448,5439,15700,7610,0,196,5488,35222,55505,14661,0,0,0,15,110,59,0,1,49,645,1710,439,0,36,980,6405,9090,1292,0,420,6433,24128,20525,1752,0,0,0,0,20,23,0,0,7,195,880,342,0,8,392,3885,7850,1522,0,196,4802,25276,28026,2958,0]
def Zge:List ℕ:=[0,0,36,749,3312,2478,1,81,2108,16135,33935,13389,45,2076,27832,117898,143292,33211,660,16128,115197,274495,198181,28632,0,0,0,91,776,870,0,9,484,5817,16672,8157,9,684,12992,72177,107660,28688,276,10920,111717,346476,292993,43503,0,0,28,470,1434,424,1,73,1645,10165,14781,2303,45,1872,21756,74608,62953,5772,660,14238,87083,166204,82553,4710,0,0,0,55,296,113,0,8,371,3555,6878,1282,9,612,9996,44310,44843,4566,276,9786,87007,219498,129328,7566,0,0,28,455,1292,340,1,72,1596,9520,13055,1862,45,1836,20776,68270,53916,4480,660,15512,102268,205147,101523,5238,0,0,0,70,426,195,0,9,420,4200,8598,1723,9,648,10976,50715,53937,5858,276,10206,94063,246642,152019,9420,0,0,21,260,424,0,1,64,1197,5440,4341,0,45,1632,15582,39042,17987,0,660,13622,75848,116800,34002,0,0,0,0,40,136,0,0,8,315,2400,2854,0,9,576,8232,28980,17973,0,276,9072,70872,142522,51432,0]
def ZgE:List (List ℕ):=[Zge,Zgd,Zgw,ZgB,Zhz,Zgp,ZhP,ZgG,Zhp,ZgR,ZgA,Zgy]
lemma ZeN:ZgF 1 4 6 0 (ZgE.drop 11)=true:=by decide
lemma ZcJ:ZaB 1 4 6 1 0 48 ZgA (ZgE.drop 11)=true:=by decide
lemma ZdY:ZaB 1 4 6 1 48 48 ZgA (ZgE.drop 11)=true:=by decide
lemma Zep:ZaB 1 4 6 1 96 48 ZgA (ZgE.drop 11)=true:=by decide
lemma Zcp:ZaB 1 4 6 1 144 48 ZgA (ZgE.drop 11)=true:=by decide
lemma Zec:ZaB 1 4 6 2 0 48 ZgR (ZgE.drop 10)=true:=by decide
lemma Zdy:ZaB 1 4 6 2 48 48 ZgR (ZgE.drop 10)=true:=by decide
lemma Zcm:ZaB 1 4 6 2 96 48 ZgR (ZgE.drop 10)=true:=by decide
lemma Zed:ZaB 1 4 6 2 144 48 ZgR (ZgE.drop 10)=true:=by decide
lemma Zcr:ZaB 1 4 6 3 0 48 Zhp (ZgE.drop 9)=true:=by decide
lemma Zdh:ZaB 1 4 6 3 48 48 Zhp (ZgE.drop 9)=true:=by decide
lemma Zeu:ZaB 1 4 6 3 96 48 Zhp (ZgE.drop 9)=true:=by decide
lemma ZbZ:ZaB 1 4 6 3 144 48 Zhp (ZgE.drop 9)=true:=by decide
lemma Zcl:ZaB 1 4 6 4 0 48 ZgG (ZgE.drop 8)=true:=by decide
lemma Zes:ZaB 1 4 6 4 48 48 ZgG (ZgE.drop 8)=true:=by decide
lemma Zcg:ZaB 1 4 6 4 96 48 ZgG (ZgE.drop 8)=true:=by decide
lemma ZdZ:ZaB 1 4 6 4 144 48 ZgG (ZgE.drop 8)=true:=by decide
lemma Zde:ZaB 1 4 6 5 0 48 ZhP (ZgE.drop 7)=true:=by decide
lemma Zci:ZaB 1 4 6 5 48 48 ZhP (ZgE.drop 7)=true:=by decide
lemma ZdG:ZaB 1 4 6 5 96 48 ZhP (ZgE.drop 7)=true:=by decide
lemma ZdK:ZaB 1 4 6 5 144 48 ZhP (ZgE.drop 7)=true:=by decide
lemma ZcH:ZaB 1 4 6 6 0 48 Zgp (ZgE.drop 6)=true:=by decide
lemma ZcN:ZaB 1 4 6 6 48 48 Zgp (ZgE.drop 6)=true:=by decide
lemma ZcQ:ZaB 1 4 6 6 96 48 Zgp (ZgE.drop 6)=true:=by decide
lemma ZdL:ZaB 1 4 6 6 144 48 Zgp (ZgE.drop 6)=true:=by decide
lemma ZdJ:ZaB 1 4 6 7 0 48 Zhz (ZgE.drop 5)=true:=by decide
lemma Zcz:ZaB 1 4 6 7 48 48 Zhz (ZgE.drop 5)=true:=by decide
lemma Zdl:ZaB 1 4 6 7 96 48 Zhz (ZgE.drop 5)=true:=by decide
lemma ZdI:ZaB 1 4 6 7 144 48 Zhz (ZgE.drop 5)=true:=by decide
lemma Zdd:ZaB 1 4 6 8 0 48 ZgB (ZgE.drop 4)=true:=by decide
lemma ZbX:ZaB 1 4 6 8 48 48 ZgB (ZgE.drop 4)=true:=by decide
lemma Zcx:ZaB 1 4 6 8 96 48 ZgB (ZgE.drop 4)=true:=by decide
lemma Zco:ZaB 1 4 6 8 144 48 ZgB (ZgE.drop 4)=true:=by decide
lemma Zdv:ZaB 1 4 6 9 0 48 Zgw (ZgE.drop 3)=true:=by decide
lemma ZdF:ZaB 1 4 6 9 48 48 Zgw (ZgE.drop 3)=true:=by decide
lemma Zch:ZaB 1 4 6 9 96 48 Zgw (ZgE.drop 3)=true:=by decide
lemma ZcY:ZaB 1 4 6 9 144 48 Zgw (ZgE.drop 3)=true:=by decide
lemma ZbQ:ZaB 1 4 6 10 0 48 Zgd (ZgE.drop 2)=true:=by decide
lemma Zbm:ZaB 1 4 6 10 48 48 Zgd (ZgE.drop 2)=true:=by decide
lemma Zbk:ZaB 1 4 6 10 96 48 Zgd (ZgE.drop 2)=true:=by decide
lemma Zbv:ZaB 1 4 6 10 144 48 Zgd (ZgE.drop 2)=true:=by decide
lemma Zbz:ZaB 1 4 6 11 0 48 Zge (ZgE.drop 1)=true:=by decide
lemma Zbr:ZaB 1 4 6 11 48 48 Zge (ZgE.drop 1)=true:=by decide
lemma ZbH:ZaB 1 4 6 11 96 48 Zge (ZgE.drop 1)=true:=by decide
lemma Zbw:ZaB 1 4 6 11 144 48 Zge (ZgE.drop 1)=true:=by decide
lemma Zbq:ZgF 1 4 6 11 ZgE=true:=by
 have h0:ZgF 1 4 6 0 (ZgE.drop 11)=true:=ZeN
 have h1:ZgF 1 4 6 1 (ZgE.drop 10)=true:=ZdC 1 4 6 0 ZgA (ZgE.drop 11) (ZaJ 1 4 6 1 48 (by omega) ZgA (ZgE.drop 11) ZcJ ZdY Zep Zcp) h0
 have h2:ZgF 1 4 6 2 (ZgE.drop 9)=true:=ZdC 1 4 6 1 ZgR (ZgE.drop 10) (ZaJ 1 4 6 2 48 (by omega) ZgR (ZgE.drop 10) Zec Zdy Zcm Zed) h1
 have h3:ZgF 1 4 6 3 (ZgE.drop 8)=true:=ZdC 1 4 6 2 Zhp (ZgE.drop 9) (ZaJ 1 4 6 3 48 (by omega) Zhp (ZgE.drop 9) Zcr Zdh Zeu ZbZ) h2
 have h4:ZgF 1 4 6 4 (ZgE.drop 7)=true:=ZdC 1 4 6 3 ZgG (ZgE.drop 8) (ZaJ 1 4 6 4 48 (by omega) ZgG (ZgE.drop 8) Zcl Zes Zcg ZdZ) h3
 have h5:ZgF 1 4 6 5 (ZgE.drop 6)=true:=ZdC 1 4 6 4 ZhP (ZgE.drop 7) (ZaJ 1 4 6 5 48 (by omega) ZhP (ZgE.drop 7) Zde Zci ZdG ZdK) h4
 have h6:ZgF 1 4 6 6 (ZgE.drop 5)=true:=ZdC 1 4 6 5 Zgp (ZgE.drop 6) (ZaJ 1 4 6 6 48 (by omega) Zgp (ZgE.drop 6) ZcH ZcN ZcQ ZdL) h5
 have h7:ZgF 1 4 6 7 (ZgE.drop 4)=true:=ZdC 1 4 6 6 Zhz (ZgE.drop 5) (ZaJ 1 4 6 7 48 (by omega) Zhz (ZgE.drop 5) ZdJ Zcz Zdl ZdI) h6
 have h8:ZgF 1 4 6 8 (ZgE.drop 3)=true:=ZdC 1 4 6 7 ZgB (ZgE.drop 4) (ZaJ 1 4 6 8 48 (by omega) ZgB (ZgE.drop 4) Zdd ZbX Zcx Zco) h7
 have h9:ZgF 1 4 6 9 (ZgE.drop 2)=true:=ZdC 1 4 6 8 Zgw (ZgE.drop 3) (ZaJ 1 4 6 9 48 (by omega) Zgw (ZgE.drop 3) Zdv ZdF Zch ZcY) h8
 have h10:ZgF 1 4 6 10 (ZgE.drop 1)=true:=ZdC 1 4 6 9 Zgd (ZgE.drop 2) (ZaJ 1 4 6 10 48 (by omega) Zgd (ZgE.drop 2) ZbQ Zbm Zbk Zbv) h9
 exact ZdC 1 4 6 10 Zge (ZgE.drop 1) (ZaJ 1 4 6 11 48 (by omega) Zge (ZgE.drop 1) Zbz Zbr ZbH Zbw) h10
lemma ZeK {n m cmax r : ℕ} (hn3 : 3 <= n) (hl1 : n <= 10) (h1 : 1 <= m) (h2 : m <= n)
  (hm2:m<=2) (hlU:cmax<6)
  (haX:3<n+2 - cmax) (hbO:0< r)
  (hr:2*(2*n+3+m) - 3*(n+3)<(r+1)*(n+2 - cmax - 3))
  (hbh : 2 * r * (n + 2) * ZhN (n - m) (m - 1) <=
   (∑ c∈Finset.range (cmax+1),Zgi ZgE 11 4 6 (n+1) false false m c)+
   2*(∑ c∈Finset.range cmax,ZiE ZgE 11 4 6 (n+1) true false true (m+1) c)):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 refine Zc (cmax:=cmax) (r:=r) hn3 h1 h2 haX hbO hr ?_
 rw [ZeV] at hbh
 have hQ:=ZH 1 4 6 (by omega) (by omega) 11 ZgE Zbq
 have hbr:=Zp (k:=n+2) (m:=m) (cmax:=cmax) (by omega) h1
 rw [show n+2 - 1=n+1 by omega] at hbr
 refine le_trans hbh (le_trans ?_ hbr)
 refine Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 ?_)
 ·
  refine Finset.sum_le_sum fun c hc => ?_
  have hc':c<6:=by have:=Finset.mem_range.mp hc; omega
  rw [Zgi,ZaX]
  have h0:=hQ (n+1) (by omega) false false false m (by omega) c hc'
  have hU:=hQ (n+1) (by omega) false false true m (by omega) c hc'
  have hz:(m:ℤ) - ((1:ℕ):ℤ)=(m:ℤ) - 1:=by omega
  rw [hz] at h0 hU; exact Nat.add_le_add h0 hU
 ·
  refine Finset.sum_le_sum fun c hc => ?_
  have hc':c<6:=by have:=Finset.mem_range.mp hc; omega
  have h0:=hQ (n+1) (by omega) true false true (m+1) (by omega) c hc'
  have hz:((m+1:ℕ):ℤ) - ((1:ℕ):ℤ)=(m:ℤ):=by omega
  rwa [hz] at h0
lemma Zje:HasGraphInjection {p:DyckWord // p.semilength=6∧returnCount p=2} 9 (fun e=>e=17):=
 ZeK (n := 6) (m := 2) (cmax := 2) (r := 2) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
lemma Zjd:HasGraphInjection {p:DyckWord // p.semilength=8∧returnCount p=1} 11 (fun e=>e=20):=
 ZeK (n := 8) (m := 1) (cmax := 4) (r := 2) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
lemma ZiO:HasGraphInjection {p:DyckWord // p.semilength=10∧returnCount p=1} 13 (fun e=>e=24):=
 ZeK (n := 10) (m := 1) (cmax := 5) (r := 2) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
lemma Zb {k : ℕ} (hk : 3 <= k)
  (D:Finset (Fin k×Fin k)) (hD:Zfq k D):
  ThreeConnected (ZiD k hk D hD.1 Finset.univ):=by
 set G:=ZiD k hk D hD.1 Finset.univ
 refine ⟨by omega,fun S hS=> ?_⟩
 have hH:Nonempty ↥((S:Set (Fin (k+1)))ᶜ):=by
  have hY:S.card<Fintype.card (Fin (k+1)):=by simp; omega
  obtain ⟨x,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card hY
  exact ⟨⟨x,hx.2⟩⟩
 rw [SimpleGraph.connected_iff]
 refine ⟨?_,hH⟩
 by_cases hbo:Zjk k∈S
 ·
  let S0 : Finset (Fin k) := Finset.univ.filter fun u => (⟨u.val, by omega⟩ : Fin (k + 1)) ∈ S
  have hdk:S0.card<=1:=by
   have hfU:S0.map Fin.castSuccEmb⊆S.erase (Zjk k):=by
    intro x hx
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, S0, Finset.mem_filter,
     Finset.mem_univ,true_and] at hx
    rcases hx with ⟨u,hu,rfl⟩
    rw [Finset.mem_erase]
    exact ⟨fun ho=>by have:=congrArg Fin.val ho; simp [Zjk] at this; omega,hu⟩
   have hc1:S0.card<=(S.erase (Zjk k)).card:=by simpa [Finset.card_map] using Finset.card_le_card hfU
   have hc2:(S.erase (Zjk k)).card=S.card - 1:=Finset.card_erase_of_mem hbo
   omega
  have hem:=Zv hk D hD.1 S0 hdk
  intro ⟨u,hu⟩ ⟨v,hv⟩
  have haA:u.val<k:=by
   by_contra hge
   have:u=Zjk k:=Fin.ext (by have:=u.isLt; simp [Zjk]; omega)
   exact hu (this ▸ hbo)
  have hdm:v.val<k:=by
   by_contra hge
   have:v=Zjk k:=Fin.ext (by have:=v.isLt; simp [Zjk]; omega)
   exact hv (this ▸ hbo)
  have hu0:(⟨u.val,haA⟩:Fin k)∉S0:=by simp [S0]; exact hu
  have hP:(⟨v.val,hdm⟩:Fin k)∉S0:=by simp [S0]; exact hv
  obtain ⟨w⟩:=hem ⟨⟨u.val,haA⟩,hu0⟩ ⟨⟨v.val,hdm⟩,hP⟩
  let f : (ZhJ k hk D hD.1).induce (S0 : Set (Fin k))ᶜ →g
    G.induce (S:Set (Fin (k+1)))ᶜ:=
   {
    toFun := fun x => ⟨x.1.castSucc, fun hx => x.2 (Finset.mem_coe.mpr (by simp [S0]; exact hx))⟩
    map_rel':=fun {x y} hxy=>by
     show G.Adj x.1.castSucc y.1.castSucc
     simp [G,ZiD,x.1.isLt,y.1.isLt]; exact hxy}
  exact ⟨w.map f⟩
 ·
  have hhT : Zjk k ∈ (S : Set (Fin (k + 1)))ᶜ := hbo
  have haY : ∀ x : ↥((S : Set (Fin (k + 1)))ᶜ),
    (G.induce (S:Set (Fin (k+1)))ᶜ).Reachable x ⟨Zjk k,hhT⟩:=by
   intro ⟨u,hu⟩
   by_cases haA:u.val<k
   ·
    refine SimpleGraph.Adj.reachable ?_
    show G.Adj u (Zjk k)
    simp [G,ZiD,Zjk,haA]
   ·
    have : u = Zjk k := Fin.ext (by have := u.isLt; simp [Zjk]; omega)
    subst this; exact SimpleGraph.Reachable.refl _
  intro x y
  exact (haY x).trans (haY y).symm
lemma ZR {n m : ℕ} (hn1 : 1 <= n) (h1 : 1 <= m) (h2 : m <= n)
  (hcB:ZhN (n - m) (m - 1)<=1)
  (D:Finset (Fin (n+2)×Fin (n+2))) (hD:Zfq (n+2) D)
  (hbE:D.card=m - 1):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
    (n+3) (fun e=>e=2*n+3+m):=by
 set G:=ZiD (n+2) (by omega) D hD.1 Finset.univ
 rw [ZeV] at hcB
 have hhB:Fintype.card {p:DyckWord // p.semilength=n∧returnCount p=m}<=1:= le_trans (Zk m n h1 h2) hcB
 refine ⟨fun _=>G,fun _=>
  ⟨Zb (by omega) D hD,
   ZJ (n+2) (by omega) D hD Finset.univ,
   by rw [ZQ (by omega) D hD.1 Finset.univ,Finset.card_univ,Fintype.card_fin]; omega⟩,
  fun x y _=> ?_⟩
 by_contra hH
 have hly:2<=Fintype.card {p:DyckWord // p.semilength=n∧returnCount p=m}:=by have hap:({x,y}:Finset _).card<=Fintype.card _:=Finset.card_le_univ _; rw [Finset.card_pair hH] at hap; exact hap
 omega
lemma Zjf:HasGraphInjection {p:DyckWord // p.semilength=1∧returnCount p=1} 4 (fun e=>e=6):= ZR (by omega) (by omega) (by omega) (by decide) ∅ (by decide) (by decide)
lemma Zjh:HasGraphInjection {p:DyckWord // p.semilength=2∧returnCount p=1} 5 (fun e=>e=8):= ZR (by omega) (by omega) (by omega) (by decide) ∅ (by decide) (by decide)
lemma Zji:HasGraphInjection {p:DyckWord // p.semilength=2∧returnCount p=2} 5 (fun e=>e=9):= ZR (by omega) (by omega) (by omega) (by decide) {(0,2)} (by decide) (by decide)
instance (k:ℕ) (D:Finset (Fin k×Fin k)) (dr:Finset (Fin k)):Decidable (Zgk k D dr):=by unfold Zgk; infer_instance
instance (m : ℕ) (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2):DecidableRel (ZhJ m hm D hD).Adj:=by
 intro i j; unfold ZhJ; dsimp; infer_instance
instance (m : ℕ) (hm : 3 <= m) (D : Finset (Fin m × Fin m))
  (hD:∀ e∈D,ZiU m e.1 e.2) (A:Finset (Fin m)):DecidableRel (ZiD m hm D hD A).Adj:=by
 intro u v; unfold ZiD; dsimp; infer_instance
def Ziv (x : ℕ) : List ℕ -> List ℕ
 | []=>[x]
 | y::ys=>if x<=y then x::y::ys else y::Ziv x ys
def ZiN : List ℕ -> List ℕ
 | []=>[]
 | x::xs=>Ziv x (ZiN xs)
lemma Zey (x : ℕ) : ∀ l, (Ziv x l).Perm (x :: l)
 | []=>List.Perm.refl _
 | y::ys=>by
  dsimp only [Ziv]
  split_ifs
  · exact List.Perm.refl _
  · exact ((Zey x ys).cons y).trans (List.Perm.swap x y ys)
lemma ZfB : ∀ l, (ZiN l).Perm l
 | []=>List.Perm.refl _
 | x::xs=>(Zey x (ZiN xs)).trans ((ZfB xs).cons x)
lemma Zbn (x : ℕ) : ∀ {l}, l.Pairwise (· <= ·) -> (Ziv x l).Pairwise (· <= ·)
 | [],_=>by simp [Ziv]
 | y::ys,h=>by
  dsimp only [Ziv]
  split_ifs with hxy
  ·
   rw [List.pairwise_cons] at h ⊢
   refine ⟨fun z hz=> ?_,List.pairwise_cons.mpr h⟩
   rcases List.mem_cons.mp hz with rfl | hz'
   · exact hxy
   · exact le_trans hxy (h.1 z hz')
  ·
   rw [List.pairwise_cons] at h ⊢
   refine ⟨fun z hz=> ?_,Zbn x h.2⟩
   have hag:=(Zey x ys).mem_iff.mp hz
   rcases List.mem_cons.mp hag with rfl | hz'
   · omega
   · exact h.1 z hz'
lemma Zew : ∀ l, (ZiN l).Pairwise (· <= ·)
 | []=>List.Pairwise.nil
 | x::xs=>Zbn x (Zew xs)
lemma ZaC {l₁ l₂:List ℕ} (h:l₁.Perm l₂):ZiN l₁=ZiN l₂:=
 ((ZfB l₁).trans (h.trans (ZfB l₂).symm)).eq_of_pairwise
  (fun _ _ _ _ h1 h2=>le_antisymm h1 h2) (Zew l₁) (Zew l₂)
def Zjc {v:ℕ} (adj:Fin v ->Fin v ->Bool) (u:Fin v):ℕ:= ((List.finRange v).filter (adj u)).length
def Zhy {v:ℕ} (adj:Fin v ->Fin v ->Bool) (u:Fin v):ℕ:=
 let d:=Zjc adj u
 let ns:=ZiN (((List.finRange v).filter (adj u)).map (Zjc adj))
 (d+1)+16*ns.foldr (fun x acc=>x+1+16*acc) 0
def Zja {v:ℕ} (adj:Fin v ->Fin v ->Bool):List ℕ:= ZiN ((List.finRange v).map (Zhy adj))
lemma Zgc {v : ℕ} {G₁ G₂ : SimpleGraph (Fin v)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  (e:G₁ ≃g G₂):
  Zja (fun u w=>decide (G₁.Adj u w))=Zja (fun u w=>decide (G₂.Adj u w)):=by
 have hfh:((List.finRange v).map e).Perm (List.finRange v):=by rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange v).map e.injective) (List.nodup_finRange v)]; intro x; simp only [List.mem_map,List.mem_finRange,true_and,iff_true]; exact ⟨e.symm x,by simp⟩
 have hcs : ∀ u, (((List.finRange v).filter (fun w => decide (G₁.Adj u w))).map e).Perm
   ((List.finRange v).filter (fun w=>decide (G₂.Adj (e u) w))):=by
  intro u
  rw [List.perm_ext_iff_of_nodup
   (((List.nodup_finRange v).filter _).map e.injective)
   ((List.nodup_finRange v).filter _)]
  intro y
  simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨w,hw,rfl⟩; exact e.map_rel_iff.mpr hw
  · intro hy; exact ⟨e.symm y,(e.map_rel_iff (a:=u) (b:=e.symm y)).mp (by simpa using hy),by simp⟩
 have he3 : ∀ u, Zjc (fun a b => decide (G₂.Adj a b)) (e u) =
   Zjc (fun a b=>decide (G₁.Adj a b)) u:=by
  intro u
  dsimp only [Zjc]
  rw [<- (hcs u).length_eq,List.length_map]
 have hd6 : ∀ u, Zhy (fun a b => decide (G₂.Adj a b)) (e u) =
   Zhy (fun a b=>decide (G₁.Adj a b)) u:=by
  intro u
  dsimp only [Zhy]
  rw [he3 u]
  have hns : ZiN (((List.finRange v).filter (fun w => decide (G₂.Adj (e u) w))).map
    (Zjc (fun a b=>decide (G₂.Adj a b))))=
    ZiN (((List.finRange v).filter (fun w=>decide (G₁.Adj u w))).map
    (Zjc (fun a b=>decide (G₁.Adj a b)))):=by
   refine ZaC ?_
   have h1:=(hcs u).symm.map (Zjc (fun a b=>decide (G₂.Adj a b)))
   rw [List.map_map] at h1
   have h2 : (Zjc (fun a b => decide (G₂.Adj a b)) ∘ ⇑e) =
     Zjc (fun a b=>decide (G₁.Adj a b)):=funext he3
   rwa [h2] at h1
  rw [hns]
 dsimp only [Zja]
 refine ZaC ?_
 have h1:=hfh.symm.map (Zhy (fun a b=>decide (G₂.Adj a b)))
 rw [List.map_map] at h1
 have h2 : (Zhy (fun a b => decide (G₂.Adj a b)) ∘ ⇑e) =
   Zhy (fun a b=>decide (G₁.Adj a b)):=funext hd6
 rw [h2] at h1
 exact h1.symm
def Zgh (k : ℕ) (D : List (Fin k × Fin k)) (dr : List (Fin k))
  (u v:Fin (k+1)):Bool:=
 if hu:u.val<k then
  if hv:v.val<k then
   let i:Fin k:=⟨u.val,hu⟩
   let j:Fin k:=⟨v.val,hv⟩
   decide ((i.val + 1) % k = j.val) || decide ((j.val + 1) % k = i.val) ||
    D.contains (i,j) || D.contains (j,i)
  else
   !(dr.contains ⟨u.val,hu⟩)
 else
  if hv:v.val<k then !(dr.contains ⟨v.val,hv⟩)
  else
   false
lemma Zab {k : ℕ} (hk : 3 <= k)
  (D:List (Fin k×Fin k)) (hD:∀ e∈D.toFinset,ZiU k e.1 e.2)
  (dr:List (Fin k)):
  Zgh k D dr=fun u v=> decide ((ZiD k hk D.toFinset hD (Finset.univ \ dr.toFinset)).Adj u v):=by
 funext u v
 dsimp only [Zgh,ZiD,ZhJ,ZiG]
 by_cases hu : u.val < k <;> by_cases hv : v.val < k <;>
  simp only [hu, hv, dite_true, dite_false, Finset.mem_sdiff, Finset.mem_univ, true_and,
   List.mem_toFinset,List.contains_eq_mem]
 · simp [Bool.or_assoc]
 · simp
 · simp
 · rfl
def Zii : List ℕ -> List ℕ -> Bool
 | [],[]=>false
 | [],_::_=>true
 | _::_,[]=>false
 | a::as,b::bs=>if a<b then true else if a==b then Zii as bs else false
lemma Zbo : ∀ l, Zii l l = false
 | []=>rfl
 | a::as=>by simp [Zii,Zbo as]
lemma Zem : ∀ l₁ l₂ l₃, Zii l₁ l₂ = true -> Zii l₂ l₃ = true -> Zii l₁ l₃ = true
 | [],[],_=>by simp [Zii]
 | [],_::_,[]=>by simp [Zii]
 | [],_::_,_::_=>by simp [Zii]
 | _::_,[],_=>by simp [Zii]
 | _::_,_::_,[]=>by simp [Zii]
 | a::as,b::bs,c::cs=>by
  intro h12 h23
  simp only [Zii] at h12 h23 ⊢
  split_ifs at h12 h23 ⊢
  all_goals try simp_all
  all_goals try omega
  exact Zem as bs cs h12 h23
def Zjb : List (List ℕ) -> Bool
 | []=>true
 | [_]=>true
 | a::b::rest=>Zii a b && Zjb (b::rest)
lemma Zax : ∀ (ls : List (List ℕ)), Zjb ls = true ->
  ∀ i j (hi:i<ls.length) (hj:j<ls.length),i<j ->Zii ls[i] ls[j]=true
 | [],_,_,_,hi,_,_=>by simp at hi
 | [_],_,i,j,hi,hj,hij=>by simp at hi hj; omega
 | a::b::rest,hc,i,j,hi,hj,hij=>by
  simp only [Zjb,Bool.and_eq_true] at hc
  cases i with
  | zero=>
   cases j with
   | zero=>omega
   | succ j'=>
    cases j' with
    | zero=>exact hc.1
    | succ j''=>
     have hj':j''+1<(b::rest).length:=by simpa using hj
     have hbj:=Zax (b::rest) hc.2 0 (j''+1) (by simp) hj' (by omega)
     exact Zem a b ((b::rest)[j''+1]'hj') hc.1 hbj
  | succ i'=>
   cases j with
   | zero=>omega
   | succ j'=> exact Zax (b::rest) hc.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)
lemma ZgL {ls : List (List ℕ)} (hc : Zjb ls = true)
  {i j:ℕ} (hi:i<ls.length) (hj:j<ls.length) (hH:i≠j):
  ls[i]≠ls[j]:=by
 rcases lt_or_gt_of_ne hH with hY | hgt
 · intro ho; have:=Zax ls hc i j hi hj hY; rw [ho,Zbo] at this; exact Bool.false_ne_true this
 · intro ho; have:=Zax ls hc j i hj hi hgt; rw [ho,Zbo] at this; exact Bool.false_ne_true this
lemma ZeA : ∀ (l₁ l₂ : List (List ℕ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
  Zjb l₁=true ->Zjb l₂=true ->
  Zii (l₁.getLast h₁) (l₂.head h₂)=true ->
  Zjb (l₁++l₂)=true
 | [],_,h₁,_,_,_,_=>absurd rfl h₁
 | [a],b::bs,_,_,_,hc2,hbd=>by
  simp only [List.getLast_singleton,List.head_cons] at hbd
  simp [Zjb,hbd,hc2]
 | a::c::cs,l₂,_,h₂,hc1,hc2,hbd=>by
  simp only [Zjb,Bool.and_eq_true] at hc1
  simp only [List.cons_append,Zjb,Bool.and_eq_true]
  exact ⟨hc1.1,ZeA (c::cs) l₂ (by simp) h₂ hc1.2 hc2 hbd⟩
def Zfa (n m : ℕ)
  (item:List (Fin (n+2)×Fin (n+2))×List (Fin (n+2))):Bool:=
 let k:=n+2
 let D:=item.1
 let dr:=item.2
 decide D.Nodup && decide dr.Nodup &&
 (D.all fun e=>decide (e.1.val+2<=e.2.val∧¬ (e.1.val=0∧e.2.val+1=k))) &&
 (D.all fun e₁=>D.all fun e₂=>
  decide (¬ ((e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val) ∨
   (e₂.1.val<e₁.1.val∧e₁.1.val<e₂.2.val∧e₂.2.val<e₁.2.val)))) &&
 (dr.all fun u=>dr.all fun v=>decide (¬ ((u.val+1)%k=v.val∨(v.val+1)%k=u.val))) &&
 (dr.all fun v=>D.any fun e=>decide (e.1=v∨e.2=v)) &&
 decide (D.length+k=dr.length+(n+1+m))
lemma ZaG {n m : ℕ}
  {item:List (Fin (n+2)×Fin (n+2))×List (Fin (n+2))}
  (hv:Zfa n m item=true):
  Zgk (n+2) item.1.toFinset item.2.toFinset∧
  n+2+item.1.toFinset.card+(Finset.univ \ item.2.toFinset).card=2*n+3+m:=by
 dsimp only [Zfa] at hv
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at hv
 rcases hv with ⟨⟨⟨⟨⟨⟨hDn,hjM⟩,hch⟩,hcr⟩,hdg⟩,ha4⟩,hbe⟩
 refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
 · intro e he; exact hch e (List.mem_toFinset.mp he)
 · intro e₁ h₁ e₂ h₂; exact hcr e₁ (List.mem_toFinset.mp h₁) e₂ (List.mem_toFinset.mp h₂)
 · intro u hu v hW; exact hdg u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hW)
 ·
  intro v hW
  obtain ⟨e,he,hve⟩:=ha4 v (List.mem_toFinset.mp hW)
  rcases hve with rfl | rfl
  · exact ⟨e.2,Or.inl (List.mem_toFinset.mpr he)⟩
  · exact ⟨e.1,Or.inr (List.mem_toFinset.mpr he)⟩
 ·
  have hld : item.1.toFinset.card = item.1.length := List.toFinset_card_of_nodup hDn
  have heG:item.2.toFinset.card=item.2.length:=List.toFinset_card_of_nodup hjM
  have hkD:(Finset.univ \ item.2.toFinset).card=n+2 - item.2.length:=by rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin,heG]
  have hkP:item.2.length<=n+2:=by have:item.2.toFinset.card<=(Finset.univ:Finset (Fin (n+2))).card:= Finset.card_le_univ _; rw [heG,Finset.card_univ,Fintype.card_fin] at this; exact this
  omega
def ZeF (n m : ℕ) (_hn3 : 3 <= n)
  (ls:List (List (Fin (n+2)×Fin (n+2))×List (Fin (n+2)))):Bool:=
 ls.all (Zfa n m)
lemma ZZ (n m : ℕ) (hn3 : 3 <= n) (l₁ l₂) :
  ZeF n m hn3 (l₁++l₂)=(ZeF n m hn3 l₁ && ZeF n m hn3 l₂):=by
 simp [ZeF,List.all_append]
def Zfs (n : ℕ) (_hn3 : 3 <= n)
  (item:List (Fin (n+2)×Fin (n+2))×List (Fin (n+2))):List ℕ:=
 Zja (Zgh (n+2) item.1 item.2)
def ZcB (n : ℕ) (hn3 : 3 <= n)
  (ls:List (List (Fin (n+2)×Fin (n+2))×List (Fin (n+2)))):Bool:=
 Zjb (ls.map (Zfs n hn3))
lemma ZT (n : ℕ) (hn3 : 3 <= n) (l₁ l₂)
  (h₁:l₁≠[]) (h₂:l₂≠[])
  (hs1:ZcB n hn3 l₁=true)
  (hs2:ZcB n hn3 l₂=true)
  (hbd:Zii (Zfs n hn3 (l₁.getLast h₁)) (Zfs n hn3 (l₂.head h₂))=true):
  ZcB n hn3 (l₁++l₂)=true:=by
 dsimp only [ZcB] at hs1 hs2 ⊢
 rw [List.map_append]
 refine ZeA _ _ (by simp [h₁]) (by simp [h₂]) hs1 hs2 ?_
 simpa [List.getLast_map,List.head_map] using hbd
lemma Zw (n : ℕ) (hn3 : 3 <= n) (l₁ l₂ l₃)
  (h₁:l₁≠[]) (h₂:l₂≠[])
  (hs1:ZcB n hn3 l₁=true)
  (hjy:ZcB n hn3 (l₂++l₃)=true)
  (hbd:Zii (Zfs n hn3 (l₁.getLast h₁)) (Zfs n hn3 (l₂.head h₂))=true):
  ZcB n hn3 (l₁++(l₂++l₃))=true:=by
 cases l₂ with
 | nil=>exact absurd rfl h₂
 | cons x xs=> exact ZT n hn3 l₁ (x::(xs++l₃)) h₁ (List.cons_ne_nil _ _) hs1 hjy hbd
lemma ZcG {n m : ℕ} (hn3 : 3 <= n) (h1 : 1 <= m) (h2 : m <= n)
  (ls:List (List (Fin (n+2)×Fin (n+2))×List (Fin (n+2))))
  (hbE:ZhN (n - m) (m - 1)<=ls.length)
  (hg8:ZeF n m hn3 ls=true)
  (hgF:ZcB n hn3 ls=true):
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
    (n+3) (fun e=>e=2*n+3+m):=by
 rw [ZeV] at hbE
 have hle:Fintype.card {p:DyckWord // p.semilength=n∧returnCount p=m}<=ls.length:= le_trans (Zk m n h1 h2) hbE
 let eFin:=Fintype.equivFin {p:DyckWord // p.semilength=n∧returnCount p=m}
 have hbC : ∀ i (hi : i < ls.length),
    Zgk (n+2) ls[i].1.toFinset ls[i].2.toFinset∧
    n+2+ls[i].1.toFinset.card+(Finset.univ \ ls[i].2.toFinset).card=2*n+3+m:=by
  intro i hi
  have hag:ls[i]∈ls:=List.getElem_mem hi
  exact ZaG (List.all_eq_true.mp hg8 ls[i] hag)
 let mkG:Fin ls.length ->SimpleGraph (Fin (n+3)):=fun i=>
  ZiD (n + 2) (by omega) ls[i.val].1.toFinset (hbC i.val i.isLt).1.1.1
    (Finset.univ \ ls[i.val].2.toFinset)
 let emb:{p:DyckWord // p.semilength=n∧returnCount p=m} ->Fin ls.length:=
  fun x=>⟨(eFin x).val,lt_of_lt_of_le (eFin x).isLt hle⟩
 refine ⟨fun x=>mkG (emb x),fun x=>
  ⟨Zg (by omega) _ _ (hbC _ _).1,
   ZJ (n+2) (by omega) _ (hbC _ _).1.1 _,
   by rw [ZQ (by omega)]; exact (hbC _ _).2⟩,
  fun x y ⟨iso⟩=> ?_⟩
 by_contra hH
 have hit:(emb x).val≠(emb y).val:=by intro h; exact hH (eFin.injective (Fin.ext h))
 have hfV : Zja (fun u v => decide ((mkG (emb x)).Adj u v)) =
    Zja (fun u v=>decide ((mkG (emb y)).Adj u v)):=Zgc iso
 have hgL : (ls.map (Zfs n hn3))[(emb x).val]'(by simp) =
    Zja (fun u v=>decide ((mkG (emb x)).Adj u v)):=by
  simp only [List.getElem_map,Zfs,mkG]
  rw [Zab]
 have hgK : (ls.map (Zfs n hn3))[(emb y).val]'(by simp) =
    Zja (fun u v=>decide ((mkG (emb y)).Adj u v)):=by
  simp only [List.getElem_map,Zfs,mkG]
  rw [Zab]
 have heg:=ZgL hgF (i:=(emb x).val) (j:=(emb y).val) (by simp) (by simp) hit
 rw [hgL,hgK] at heg
 exact heg hfV
def ZeR : List (List (Fin 5 × Fin 5) × List (Fin 5)) := [
 ([(0,2)],[2]),([],[])
]
def Zfi : List (List (Fin 5 × Fin 5) × List (Fin 5)) := [
 ([(0,2),(0,3)],[0]),([(0,2)],[])
]
def Zfk : List (List (Fin 5 × Fin 5) × List (Fin 5)) := [
 ([(0,2),(0,3)],[])
]
def ZeM : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
 ([(0,2),(0,4),(2,4)],[0,2,4]),([(0,2),(3,5)],[3,5]),([(0,2),(0,3)],[0,3]),([(0,2)],[2]),
 ([(0,2),(0,3)],[0,2])
]
def Zfl : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
 ([(0,2),(0,3),(3,5)],[3,5]),([(0,2),(0,3),(3,5)],[0,3]),([(0,2),(0,4),(2,4)],[2,4]),([(0,2),(0,3)],[3]),
 ([(0,2),(0,3)],[0])
]
def ZeI : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
 ([(0,2),(0,3),(3,5)],[3]),([(0,2),(0,3),(3,5)],[5]),([(0,2),(0,4),(2,4)],[4])
]
def Zfh : List (List (Fin 6 × Fin 6) × List (Fin 6)) := [
 ([(0,2),(0,3),(3,5)],[])
]
def Zfg : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
 ([(0,2),(3,5)],[3,5]),([(0,2),(3,6)],[3,6]),([(0,2),(0,3),(4,6)],[2,4,6]),([(0,2),(0,3),(3,5)],[0,3,5]),
 ([(0,2),(3,5)],[2,5]),([(0,2),(0,3),(0,5)],[0,3,5]),([(0,2),(0,3),(0,4)],[0,2,4]),([(0,2)],[2]),
 ([(0,2),(0,3),(4,6)],[0,2,4]),([(0,2),(0,4),(2,4)],[0,2,4]),([(0,2),(0,5),(2,4)],[0,2,5]),([(0,2),(0,3),(3,5)],[0,2,5]),
 ([(0,2),(0,3)],[0,3]),([(0,2),(0,3)],[0,2])
]
def ZeO : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
 ([(0,2),(0,3),(4,6)],[4,6]),([(0,2),(0,3),(3,5)],[3,5]),([(0,2),(3,5)],[5]),([(0,2),(0,3),(3,6),(4,6)],[2,4,6]),
 ([(0,2),(0,3),(4,6)],[0,2]),([(0,2),(0,3),(4,6)],[0,4]),([(0,2),(0,5),(2,4)],[2,4]),([(0,2),(3,6)],[6]),
 ([(0,2),(0,3),(0,4),(4,6)],[2,4,6]),([(0,2),(3,5)],[3]),([(0,2),(0,3),(0,4),(4,6)],[0,2,4]),([(0,2),(0,3),(0,5),(3,5)],[0,3,5]),
 ([(0,2),(0,3),(4,6)],[0,3]),([(0,2),(0,3),(3,6)],[3,6])
]
def ZeX : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
 ([(0,2),(0,3),(4,6)],[4]),([(0,2),(0,3),(3,5)],[5]),([(0,2),(0,3),(3,6),(4,6)],[4,6]),([(0,2),(0,3),(0,4),(4,6)],[0,2]),
 ([(0,2),(0,3),(0,4),(4,6)],[4,6]),([(0,2),(0,3),(4,6)],[2]),([(0,2),(0,5),(2,4)],[5]),([(0,2),(0,3),(3,6),(4,6)],[2,6]),
 ([(0,2),(0,3),(3,6),(4,6)],[3,6])
]
def ZeW : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
 ([(0,2),(0,3),(3,6),(4,6)],[4]),([(0,2),(0,3),(0,4),(4,6)],[2]),([(0,2),(0,3),(3,6),(4,6)],[6]),([(0,2),(0,3),(0,4),(4,6)],[4])
]
def ZeY : List (List (Fin 7 × Fin 7) × List (Fin 7)) := [
 ([(0,2),(0,3),(3,6),(4,6)],[])
]
def ZbP : List (List (Fin 8 × Fin 8) × List (Fin 8)) := [
 ([(1,7),(3,5)],[3,5]),([(1,7),(3,5),(3,6)],[1,3,7]),([(1,7),(3,5),(3,6)],[1,5,7]),([(0,6),(1,4)],[1,4]),
 ([(0,6),(1,4)],[0,6]),([(0,5),(0,6),(1,3)],[1,3,5]),([(0,5),(0,6),(1,3)],[1,3,6]),([(1,7),(2,6),(3,5)],[3,5,7]),
 ([(0,6),(1,3),(3,5)],[0,3,6]),([(0,2),(3,7)],[3,7]),([(0,2),(3,7)],[0,2]),([(1,7),(3,5)],[5,7]),
 ([(1,7),(3,5)],[3,7]),([(0,4),(1,3),(4,6)],[0,4,6])
]
def ZbL : List (List (Fin 8 × Fin 8) × List (Fin 8)) := [
 ([(0,5),(0,6),(1,3)],[0,3,5]),([(0,6),(1,6),(2,4),(2,6)],[0,2,4,6]),([(0,4),(1,3),(4,6)],[1,4,6]),([(0,6),(1,4)],[1,6]),
 ([(1,7),(3,5),(3,6)],[1,3,6]),([(0,4),(1,3),(4,6)],[1,3,6]),([(1,3),(1,7),(5,7)],[3,5,7]),([(0,2),(0,3),(3,6)],[0,3,6]),
 ([(1,3),(3,7),(5,7)],[1,5,7]),([(0,3),(0,4),(4,6)],[0,4,6]),([(1,3),(1,7),(5,7)],[1,5,7]),([(1,3),(3,6)],[3,6]),
 ([(1,3),(3,6)],[1,3]),([(2,4)],[4])
]
def Zbt : List (List (Fin 8 × Fin 8) × List (Fin 8)) := [
 ([(0,2),(0,3),(4,6),(4,7)],[0,2,4,6]),([(1,3),(1,4),(4,7),(5,7)],[1,3,5,7]),([(0,5),(1,5),(2,4)],[0,2,5]),([(0,6),(1,3),(3,5)],[1,3,5]),
 ([(1,7),(3,5),(3,6)],[3,5,7]),([(0,2),(3,7)],[2,7]),([(0,2),(0,4),(0,6),(2,4)],[0,2,4,6]),([(0,2),(0,6),(2,5)],[0,2,5]),
 ([(0,2),(2,5),(5,7)],[2,5,7]),([(3,6),(4,6)],[3,6]),([(3,6),(4,6)],[4,6]),([(0,2),(0,6),(2,4),(4,6)],[0,2,4,6]),
 ([(0,3),(3,5),(3,6)],[0,3,6]),([(0,2),(0,3),(3,6)],[0,2,6])
]
def Zfb:List (List (Fin 8×Fin 8)×List (Fin 8)):=ZbP++ZbL++Zbt
def ZbN : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,7),(1,8),(3,5)],[3,5,7]),([(1,7),(1,8),(3,5)],[3,5,8]),([(1,7),(1,8),(3,5)],[1,3,5]),([(1,3),(5,8)],[5,8]),
 ([(1,3),(5,8)],[1,3]),([(0,7),(1,6),(3,5)],[1,3,5]),([(0,7),(1,6),(3,5)],[3,5,7]),([(0,6),(0,7),(1,6),(2,4)],[0,2,4,7]),
 ([(0,6),(0,7),(1,6),(2,4)],[0,2,4,6]),([(0,4),(1,4),(2,4),(6,8)],[2,4,6,8]),([(0,4),(1,4),(2,4),(6,8)],[1,4,6,8]),([(1,8),(3,5),(6,8)],[1,3,5]),
 ([(1,8),(2,6),(4,6)],[1,4,8]),([(0,7),(1,7),(2,4)],[0,2,4])
]
def ZbD : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(0,7),(1,7),(2,4)],[2,4,7]),([(0,5),(1,3),(5,8)],[1,3,5]),([(1,8),(3,5),(6,8)],[3,5,8]),([(0,2),(3,7)],[3,7]),
 ([(0,2),(3,7)],[0,2]),([(0,5),(2,4),(5,8),(6,8)],[0,2,4,6]),([(0,5),(2,4),(5,8),(6,8)],[2,4,6,8]),([(1,6),(1,8),(2,4),(6,8)],[2,4,6,8]),
 ([(0,2),(3,5),(3,7)],[0,2,7]),([(0,2),(3,5),(3,7)],[0,2,5]),([(1,7),(2,4),(2,5)],[1,5,7]),([(1,7),(2,4),(2,5)],[1,4,7]),
 ([(0,7),(1,6),(3,5)],[0,3,7]),([(0,6),(0,7),(1,5),(2,4)],[0,2,4,7])
]
def Zbx : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,8),(2,7),(3,6)],[3,6,8]),([(0,7),(1,6),(3,5)],[1,3,6]),([(0,6),(0,7),(1,5),(2,4)],[0,2,4,6]),([(0,7),(1,5),(1,6),(2,4)],[0,2,4,7]),
 ([(1,3),(3,8),(4,8),(5,7)],[1,3,5,7]),([(0,2),(2,4),(2,5),(6,8)],[2,4,6,8]),([(0,2),(2,4),(5,8)],[2,5,8]),([(0,2),(3,5),(3,7)],[3,5,7]),
 ([(0,7),(1,4),(4,6)],[0,4,7]),([(1,8),(2,6),(4,6)],[4,6,8]),([(0,2),(3,5),(3,7)],[0,3,5]),([(0,5),(6,8)],[0,5]),
 ([(0,2),(3,7)],[0,7]),([(1,3),(5,8)],[3,5])
]
def ZbI : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,3),(5,8)],[3,8]),([(0,7),(1,6),(3,5)],[1,3,7]),([(0,7),(1,6),(3,5)],[0,3,6]),([(0,5),(1,3),(3,5),(6,8)],[1,3,6,8]),
 ([(0,2),(0,3),(4,8),(6,8)],[2,4,6,8]),([(1,6),(1,8),(2,5),(3,5)],[1,3,5,8]),([(1,3),(3,8),(4,8),(5,7)],[1,3,5,8]),([(0,2),(0,5),(6,8)],[0,2,5]),
 ([(1,7),(2,4),(2,5)],[2,5,7]),([(1,6),(1,8),(2,5)],[1,6,8]),([(1,6),(1,8),(2,5)],[1,5,8]),([(1,8),(2,6),(4,6)],[2,4,6]),
 ([(1,7),(1,8),(3,5)],[1,5,7]),([(1,8),(3,5),(6,8)],[1,6,8])
]
def ZbG : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,7),(1,8),(3,5)],[1,5,8]),([(0,2),(3,7)],[2,7]),([(0,7),(1,7),(2,4)],[1,4,7]),([(0,5),(1,3),(5,8)],[0,3,5]),
 ([(1,6),(1,7),(2,6),(3,5)],[1,3,5,7]),([(0,2),(3,6),(3,8),(4,6)],[0,2,4,6]),([(0,7),(2,4),(4,7),(5,7)],[0,2,4,7]),([(1,6),(1,8),(2,5)],[2,5,8]),
 ([(1,6),(1,8),(2,5),(3,5)],[1,3,6,8]),([(0,2),(0,4),(4,8),(6,8)],[2,4,6,8]),([(1,6),(1,7),(1,8),(2,4)],[1,4,6,8]),([(0,2),(2,7),(2,8),(5,7)],[0,2,5,7]),
 ([(0,7),(2,5),(3,5),(5,7)],[0,2,5,7]),([(1,5),(1,6),(2,4)],[2,4,6])
]
def ZbJ : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,8),(3,5),(6,8)],[1,3,6]),([(0,2),(2,4),(4,7)],[0,4,7]),([(2,4),(4,8),(6,8)],[2,6,8]),([(1,4),(1,8),(2,4),(6,8)],[2,4,6,8]),
 ([(0,5),(0,7),(2,4),(2,5)],[0,2,4,7]),([(0,6),(2,4),(2,6),(6,8)],[0,2,4,6]),([(1,4),(1,8),(2,4),(6,8)],[1,4,6,8]),([(0,2),(0,7),(3,5),(3,7)],[0,3,5,7]),
 ([(1,6),(1,8),(2,4),(6,8)],[1,4,6,8]),([(0,4),(1,4),(2,4),(6,8)],[0,2,4,6]),([(2,4),(2,5),(5,7)],[2,5,7]),([(0,4),(4,8),(6,8)],[4,6,8]),
 ([(2,4),(4,8),(6,8)],[2,4,8]),([(2,4),(4,8),(6,8)],[4,6,8])
]
def ZbS : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,3),(1,5)],[1,5]),([(1,3),(1,5)],[1,3]),([(4,7)],[7]),([(0,7),(1,6),(3,5)],[1,5,7]),
 ([(0,6),(0,7),(1,5),(2,4)],[0,2,5,7]),([(1,8),(2,7),(3,6)],[2,6,8]),([(0,3),(0,4),(5,7),(5,8)],[0,3,5,7]),([(0,2),(0,3),(4,7),(5,7)],[0,2,5,7]),
 ([(0,2),(0,7),(3,6),(4,6)],[0,2,4,6]),([(0,5),(1,3),(3,5),(6,8)],[1,3,5,8]),([(1,5),(1,6),(2,4)],[1,4,6]),([(0,7),(1,4),(4,6)],[1,4,6]),
 ([(0,7),(1,4),(4,6)],[1,4,7]),([(0,2),(2,4),(5,8)],[0,2,4])
]
def ZbB : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(0,7),(1,4),(4,6)],[0,4,6]),([(0,5),(6,8)],[5,8]),([(0,2),(0,3),(4,7),(5,7)],[0,3,5,7]),([(0,2),(0,3),(4,8),(6,8)],[0,2,4,6]),
 ([(1,8),(2,4),(2,6),(2,7)],[2,4,6,8]),([(0,2),(2,6),(4,6),(6,8)],[0,2,4,6]),([(0,2),(0,7),(3,6),(4,6)],[0,2,4,7]),([(0,2),(0,3),(0,6),(4,6)],[0,2,4,6]),
 ([(0,2),(0,7),(3,5),(5,7)],[0,3,5,7]),([(1,6),(2,4),(4,6)],[1,4,6]),([(1,6),(2,4),(4,6)],[2,4,6]),([(0,2),(2,5),(5,8)],[0,2,5]),
 ([(5,7),(5,8)],[5,8]),([(5,7),(5,8)],[5,7])
]
def ZbC : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(0,5),(2,4),(2,5),(5,7)],[0,2,5,7]),([(0,2),(0,4),(0,5),(5,7)],[0,2,4,7]),([(0,2),(0,4),(0,7),(2,4)],[0,2,4,7]),([(0,2),(0,7),(2,4),(2,6)],[0,2,4,6]),
 ([(0,2),(3,5),(3,7)],[2,5,7]),([(1,3),(1,5),(1,8)],[1,5,8]),([(1,3),(1,5),(1,8)],[1,3,8]),([(1,3),(1,5)],[3,5]),
 ([(0,3),(3,8),(5,7),(5,8)],[0,3,5,7]),([(0,2),(0,7),(3,5),(3,7)],[0,2,5,7]),([(1,4),(1,8),(4,8),(6,8)],[1,4,6,8]),([(1,4),(1,6),(1,8),(4,6)],[1,4,6,8]),
 ([(0,2),(2,6),(4,6),(6,8)],[2,4,6,8]),([(1,6),(1,8),(2,5)],[2,6,8])
]
def ZbK : List (List (Fin 9 × Fin 9) × List (Fin 9)) := [
 ([(1,4),(2,4),(4,8)],[1,4,8]),([(0,4),(4,8),(6,8)],[0,4,6]),([(0,5),(2,5),(5,8)],[2,5,8]),([(0,7),(1,4),(1,7),(2,4)],[0,2,4,7]),
 ([(0,2),(3,6),(3,8),(4,6)],[2,4,6,8]),([(2,4),(2,8),(4,6),(6,8)],[2,4,6,8])
]
def ZeL:List (List (Fin 9×Fin 9)×List (Fin 9)):=ZbN++ZbD++Zbx++ZbI++ZbG++ZbJ++ZbS++ZbB++ZbC++ZbK
lemma ZfP:HasGraphInjection {p:DyckWord // p.semilength=3∧returnCount p=1} (3+3) (fun e=>e=2*3+3+1):= ZcG (n:=3) (m:=1) (by omega) (by omega) (by omega) ZeR (by decide) (by decide) (by decide)
lemma ZfF:HasGraphInjection {p:DyckWord // p.semilength=3∧returnCount p=2} (3+3) (fun e=>e=2*3+3+2):= ZcG (n:=3) (m:=2) (by omega) (by omega) (by omega) Zfi (by decide) (by decide) (by decide)
lemma ZfQ:HasGraphInjection {p:DyckWord // p.semilength=3∧returnCount p=3} (3+3) (fun e=>e=2*3+3+3):= ZcG (n:=3) (m:=3) (by omega) (by omega) (by omega) Zfk (by decide) (by decide) (by decide)
lemma ZfT:HasGraphInjection {p:DyckWord // p.semilength=4∧returnCount p=1} (4+3) (fun e=>e=2*4+3+1):= ZcG (n:=4) (m:=1) (by omega) (by omega) (by omega) ZeM (by decide) (by decide) (by decide)
lemma Zfp:HasGraphInjection {p:DyckWord // p.semilength=4∧returnCount p=2} (4+3) (fun e=>e=2*4+3+2):= ZcG (n:=4) (m:=2) (by omega) (by omega) (by omega) Zfl (by decide) (by decide) (by decide)
lemma ZfC:HasGraphInjection {p:DyckWord // p.semilength=4∧returnCount p=3} (4+3) (fun e=>e=2*4+3+3):= ZcG (n:=4) (m:=3) (by omega) (by omega) (by omega) ZeI (by decide) (by decide) (by decide)
lemma Zft:HasGraphInjection {p:DyckWord // p.semilength=4∧returnCount p=4} (4+3) (fun e=>e=2*4+3+4):= ZcG (n:=4) (m:=4) (by omega) (by omega) (by omega) Zfh (by decide) (by decide) (by decide)
lemma ZfG:HasGraphInjection {p:DyckWord // p.semilength=5∧returnCount p=1} (5+3) (fun e=>e=2*5+3+1):= ZcG (n:=5) (m:=1) (by omega) (by omega) (by omega) Zfg (by decide) (by decide) (by decide)
lemma Zfo:HasGraphInjection {p:DyckWord // p.semilength=5∧returnCount p=2} (5+3) (fun e=>e=2*5+3+2):= ZcG (n:=5) (m:=2) (by omega) (by omega) (by omega) ZeO (by decide) (by decide) (by decide)
lemma Zfr:HasGraphInjection {p:DyckWord // p.semilength=5∧returnCount p=3} (5+3) (fun e=>e=2*5+3+3):= ZcG (n:=5) (m:=3) (by omega) (by omega) (by omega) ZeX (by decide) (by decide) (by decide)
lemma ZfA:HasGraphInjection {p:DyckWord // p.semilength=5∧returnCount p=4} (5+3) (fun e=>e=2*5+3+4):= ZcG (n:=5) (m:=4) (by omega) (by omega) (by omega) ZeW (by decide) (by decide) (by decide)
lemma Zfw:HasGraphInjection {p:DyckWord // p.semilength=5∧returnCount p=5} (5+3) (fun e=>e=2*5+3+5):= ZcG (n:=5) (m:=5) (by omega) (by omega) (by omega) ZeY (by decide) (by decide) (by decide)
lemma Zbl:ZeF 6 1 (by omega) Zfb=true:=by
 have haT:ZeF 6 1 (by omega) ZbP=true:=by decide
 have haS:ZeF 6 1 (by omega) ZbL=true:=by decide
 have haR:ZeF 6 1 (by omega) Zbt=true:=by decide
 dsimp only [Zfb]
 simp only [ZZ,haT,haS,haR,Bool.and_self]
lemma Zad:ZcB 6 (by omega) Zfb=true:=by
 have haT:ZcB 6 (by omega) ZbP=true:=by decide
 have haS:ZcB 6 (by omega) ZbL=true:=by decide
 have haR:ZcB 6 (by omega) Zbt=true:=by decide
 have hf6:Zii (Zfs 6 (by omega) (ZbL.getLast (by decide))) (Zfs 6 (by omega) (Zbt.head (by decide)))=true:=by decide
 have hf7:Zii (Zfs 6 (by omega) (ZbP.getLast (by decide))) (Zfs 6 (by omega) (ZbL.head (by decide)))=true:=by decide
 have hfP:ZcB 6 (by omega) (ZbL++Zbt)=true:=ZT 6 (by omega) ZbL Zbt (by decide) (by decide) haS haR hf6
 have hfQ:ZcB 6 (by omega) (ZbP++(ZbL++Zbt))=true:=Zw 6 (by omega) ZbP ZbL Zbt (by decide) (by decide) haT hfP hf7
 exact hfQ
lemma ZaT:ZhN (6 - 1) (1 - 1)<=Zfb.length:=by
 have hbe:Zfb.length=42:=by dsimp only [Zfb]; simp only [List.length_append]; decide
 rw [hbe]; decide
lemma ZfL:HasGraphInjection {p:DyckWord // p.semilength=6∧returnCount p=1} (6+3) (fun e=>e=2*6+3+1):= ZcG (n:=6) (m:=1) (by omega) (by omega) (by omega) Zfb ZaT Zbl Zad
lemma ZbF:ZeF 7 1 (by omega) ZeL=true:=by
 have haQ:ZeF 7 1 (by omega) ZbN=true:=by decide
 have haP:ZeF 7 1 (by omega) ZbD=true:=by decide
 have haO:ZeF 7 1 (by omega) Zbx=true:=by decide
 have haN:ZeF 7 1 (by omega) ZbI=true:=by decide
 have haM:ZeF 7 1 (by omega) ZbG=true:=by decide
 have haL:ZeF 7 1 (by omega) ZbJ=true:=by decide
 have haK:ZeF 7 1 (by omega) ZbS=true:=by decide
 have haJ:ZeF 7 1 (by omega) ZbB=true:=by decide
 have haI:ZeF 7 1 (by omega) ZbC=true:=by decide
 have haH:ZeF 7 1 (by omega) ZbK=true:=by decide
 dsimp only [ZeL]
 simp only [ZZ,haQ,haP,haO,haN,haM,haL,haK,haJ,haI,haH,Bool.and_self]
lemma Zae:ZcB 7 (by omega) ZeL=true:=by
 have haQ:ZcB 7 (by omega) ZbN=true:=by decide
 have haP:ZcB 7 (by omega) ZbD=true:=by decide
 have haO:ZcB 7 (by omega) Zbx=true:=by decide
 have haN:ZcB 7 (by omega) ZbI=true:=by decide
 have haM:ZcB 7 (by omega) ZbG=true:=by decide
 have haL:ZcB 7 (by omega) ZbJ=true:=by decide
 have haK:ZcB 7 (by omega) ZbS=true:=by decide
 have haJ:ZcB 7 (by omega) ZbB=true:=by decide
 have haI:ZcB 7 (by omega) ZbC=true:=by decide
 have haH:ZcB 7 (by omega) ZbK=true:=by decide
 have hjS:Zii (Zfs 7 (by omega) (ZbC.getLast (by decide))) (Zfs 7 (by omega) (ZbK.head (by decide)))=true:=by decide
 have hjT:Zii (Zfs 7 (by omega) (ZbB.getLast (by decide))) (Zfs 7 (by omega) (ZbC.head (by decide)))=true:=by decide
 have hjU:Zii (Zfs 7 (by omega) (ZbS.getLast (by decide))) (Zfs 7 (by omega) (ZbB.head (by decide)))=true:=by decide
 have hjV:Zii (Zfs 7 (by omega) (ZbJ.getLast (by decide))) (Zfs 7 (by omega) (ZbS.head (by decide)))=true:=by decide
 have hjW:Zii (Zfs 7 (by omega) (ZbG.getLast (by decide))) (Zfs 7 (by omega) (ZbJ.head (by decide)))=true:=by decide
 have hjX:Zii (Zfs 7 (by omega) (ZbI.getLast (by decide))) (Zfs 7 (by omega) (ZbG.head (by decide)))=true:=by decide
 have hjY:Zii (Zfs 7 (by omega) (Zbx.getLast (by decide))) (Zfs 7 (by omega) (ZbI.head (by decide)))=true:=by decide
 have hf6:Zii (Zfs 7 (by omega) (ZbD.getLast (by decide))) (Zfs 7 (by omega) (Zbx.head (by decide)))=true:=by decide
 have hf7:Zii (Zfs 7 (by omega) (ZbN.getLast (by decide))) (Zfs 7 (by omega) (ZbD.head (by decide)))=true:=by decide
 have hjr:ZcB 7 (by omega) (ZbC++ZbK)=true:=ZT 7 (by omega) ZbC ZbK (by decide) (by decide) haI haH hjS
 have hjs:ZcB 7 (by omega) (ZbB++(ZbC++ZbK))=true:=Zw 7 (by omega) ZbB ZbC ZbK (by decide) (by decide) haJ hjr hjT
 have hjt:ZcB 7 (by omega) (ZbS++(ZbB++(ZbC++ZbK)))=true:=Zw 7 (by omega) ZbS ZbB (ZbC++ZbK) (by decide) (by decide) haK hjs hjU
 have hju:ZcB 7 (by omega) (ZbJ++(ZbS++(ZbB++(ZbC++ZbK))))=true:=Zw 7 (by omega) ZbJ ZbS (ZbB++(ZbC++ZbK)) (by decide) (by decide) haL hjt hjV
 have hjv:ZcB 7 (by omega) (ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK)))))=true:=Zw 7 (by omega) ZbG ZbJ (ZbS++(ZbB++(ZbC++ZbK))) (by decide) (by decide) haM hju hjW
 have hjw:ZcB 7 (by omega) (ZbI++(ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK))))))=true:=Zw 7 (by omega) ZbI ZbG (ZbJ++(ZbS++(ZbB++(ZbC++ZbK)))) (by decide) (by decide) haN hjv hjX
 have hjx:ZcB 7 (by omega) (Zbx++(ZbI++(ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK)))))))=true:=Zw 7 (by omega) Zbx ZbI (ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK))))) (by decide) (by decide) haO hjw hjY
 have hfP:ZcB 7 (by omega) (ZbD++(Zbx++(ZbI++(ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK))))))))=true:=Zw 7 (by omega) ZbD Zbx (ZbI++(ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK)))))) (by decide) (by decide) haP hjx hf6
 have hfQ:ZcB 7 (by omega) (ZbN++(ZbD++(Zbx++(ZbI++(ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK)))))))))=true:=Zw 7 (by omega) ZbN ZbD (Zbx++(ZbI++(ZbG++(ZbJ++(ZbS++(ZbB++(ZbC++ZbK))))))) (by decide) (by decide) haQ hfP hf7
 exact hfQ
lemma ZaR:ZhN (7 - 1) (1 - 1)<=ZeL.length:=by
 have hbe:ZeL.length=132:=by dsimp only [ZeL]; simp only [List.length_append]; decide
 rw [hbe]; decide
lemma Zfm:HasGraphInjection {p:DyckWord // p.semilength=7∧returnCount p=1} (7+3) (fun e=>e=2*7+3+1):= ZcG (n:=7) (m:=1) (by omega) (by omega) (by omega) ZeL ZaR ZbF Zae
lemma ZiI {n m : ℕ} (hn : 1 <= n) (hhH : m = 0 ∨ n < m) :
  HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
   (n+3) (fun e=>e=2*n+3+m):=by
 have hno:∀ x:{p:DyckWord // p.semilength=n∧returnCount p=m},False:=by
  rintro ⟨p,hbe,hlZ⟩
  rcases hhH with rfl | hgt
  ·
   have hp0:p≠0:=by intro h; rw [h] at hbe; simp at hbe; omega
   have:=ZD hp0
   omega
  · have := ZF p; omega
 exact ⟨fun x=>(hno x).elim,fun x=>(hno x).elim,fun x _ _=>(hno x).elim⟩
lemma ZiT:OMAR1.H2:=by
 intro n m hn
 by_cases h1:1<=m
 ·
  by_cases h2 : m <= n
  ·
   by_cases hn5 : n <= 5
   ·
    interval_cases n <;> interval_cases m
    · exact Zjf
    · exact Zjh
    · exact Zji
    · exact ZfP
    · exact ZfF
    · exact ZfQ
    · exact ZfT
    · exact Zfp
    · exact ZfC
    · exact Zft
    · exact ZfG
    · exact Zfo
    · exact Zfr
    · exact ZfA
    · exact Zfw
   ·
    by_cases hcF : 22 <= m - 1 ∨ 125 <= n - m
    · exact ZeJ n m h1 h2 hcF
    ·
     push Not at hcF
     rcases hcF with ⟨hcC,hgv⟩
     by_cases hj0:44<=n - m
     ·
      exact ZfW h1 h2
       (Zas (n - m) (Finset.mem_Icc.mpr ⟨hj0, by omega⟩)
        (m - 1) (Finset.mem_range.mpr hcC))
     ·
      by_cases hb9 : 9 <= m - 1
      ·
       have haE := Zaq (n - m) (Finset.mem_range.mpr (by omega))
        (m - 1) (Finset.mem_Icc.mpr ⟨hb9,by omega⟩)
       by_cases he7:12<=n - m
       · rw [if_pos he7] at haE; exact ZfW h1 h2 haE
       · rw [if_neg he7] at haE; exact Zgf h1 h2 haE
      ·
       by_cases hsp : ZhI n m = true
       ·
        simp only [ZhI, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
        rcases hsp with ((((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩)
        · exact ZfL
        · exact Zje
        · exact Zfm
        · exact Zjd
        · exact ZiO
       ·
        have hns:ZhI n m=false:=by cases h:ZhI n m<;>simp_all
        exact ZiJ (by omega) h1 h2 (by omega) (by omega) hns
  · exact ZiI hn (Or.inr (by omega))
 · exact ZiI hn (Or.inl (by omega))
end OMA_mo_458525_H2
theorem OMAR1.h2_proof:OMAR1.H2:= OMA_mo_458525_H2.ZiT
open OMA.S_mo_458525
namespace OMA_mo_458525_H3
noncomputable def Zng (p:ℤ×ℤ):EuclideanSpace ℝ (Fin 2):= WithLp.toLp 2 ![(p.1:ℝ),(p.2:ℝ)]
@[simp] lemma ZlS (p:ℤ×ℤ):Zng p 0=(p.1:ℝ):=rfl
@[simp] lemma ZlX (p:ℤ×ℤ):Zng p 1=(p.2:ℝ):=rfl
lemma Zmc {p q:ℤ×ℤ} (h:Zng p=Zng q):p=q:=by
 have h0:(p.1:ℝ)=(q.1:ℝ):=congrArg (fun x=>x 0) h
 have h1:(p.2:ℝ)=(q.2:ℝ):=congrArg (fun x=>x 1) h
 exact Prod.ext (Int.cast_inj.mp h0) (Int.cast_inj.mp h1)
def Zno (a b c:EuclideanSpace ℝ (Fin 2)):ℝ:= (b 0 - a 0)*(c 1 - a 1) - (b 1 - a 1)*(c 0 - a 0)
def ZmQ (a b c:ℤ×ℤ):ℤ:= (b.1 - a.1)*(c.2 - a.2) - (b.2 - a.2)*(c.1 - a.1)
lemma Zln (a b c : ℤ × ℤ) :
  Zno (Zng a) (Zng b) (Zng c)=(ZmQ a b c:ℝ):=by
 unfold Zno ZmQ
 simp [Zng]
lemma Zlb (a b:EuclideanSpace ℝ (Fin 2)):Zno a b a=0:=by unfold Zno; ring
lemma ZkC (a b:EuclideanSpace ℝ (Fin 2)):Zno a b b=0:=by unfold Zno; ring
lemma Zlj (a b c : EuclideanSpace ℝ (Fin 2)) :
  Zno b a c= - Zno a b c:=by
 unfold Zno; ring
lemma ZlB (a b c : EuclideanSpace ℝ (Fin 2)) :
  Zno b c a=Zno a b c:=by
 unfold Zno; ring
lemma Zlk (a b c : EuclideanSpace ℝ (Fin 2)) :
  Zno c a b=Zno a b c:=by
 unfold Zno; ring
lemma Zkw (a b p q : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (hst : s + t = 1) :
  Zno a b (s • p+t • q)=s*Zno a b p+t*Zno a b q:=by
 unfold Zno
 simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 have h1:s*p 0+t*q 0 - a 0=s*(p 0 - a 0)+t*(q 0 - a 0):=by linear_combination a 0*hst
 have h2:s*p 1+t*q 1 - a 1=s*(p 1 - a 1)+t*(q 1 - a 1):=by linear_combination a 1*hst
 rw [h1,h2]; ring
lemma ZjV {a b p q x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ p q) (hp:0<=Zno a b p) (hq:0<=Zno a b q)
  (hck:0<Zno a b p∨0<Zno a b q):
  0<Zno a b x:=by
 rcases hx with ⟨s,t,hs,ht,hst,rfl⟩
 rw [Zkw a b p q s t hst]
 rcases hck with hp' | hq'
 · linarith [mul_pos hs hp',mul_nonneg (le_of_lt ht) hq]
 · linarith [mul_nonneg (le_of_lt hs) hp,mul_pos ht hq']
lemma ZjE {a b p q x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ p q) (hp:Zno a b p<=0) (hq:Zno a b q<=0):
  Zno a b x<=0:=by
 rcases hx with ⟨s,t,hs,ht,hst,rfl⟩
 rw [Zkw a b p q s t hst]
 nlinarith
lemma ZjD {a b p q x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ p q) (hp:0<=Zno a b p) (hq:0<=Zno a b q):
  0<=Zno a b x:=by
 rcases hx with ⟨s,t,hs,ht,hst,rfl⟩
 rw [Zkw a b p q s t hst]
 nlinarith
lemma ZjO {p q x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈openSegment ℝ p q):Zno p q x=0:=by
 rcases hx with ⟨s,t,_,_,hst,rfl⟩
 rw [Zkw p q p q s t hst,Zlb,ZkC]
 ring
def ZmO (a b c:EuclideanSpace ℝ (Fin 2)):Set (EuclideanSpace ℝ (Fin 2)):= {x | 0<Zno a b x∧0<Zno b c x∧0<Zno c a x}
lemma ZkY {a b c x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈ZmO a b c):x∈ZmO b c a:=
 ⟨hx.2.1,hx.2.2,hx.1⟩
noncomputable def Zmg (a b c:EuclideanSpace ℝ (Fin 2)):EuclideanSpace ℝ (Fin 2):= (1 / 3:ℝ) • (a+b+c)
lemma Zkg (a b c : EuclideanSpace ℝ (Fin 2)) :
  Zno a b (Zmg a b c)=(1 / 3:ℝ)*Zno a b c:=by
 unfold Zno Zmg
 simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 ring
lemma Zkm (a b c : EuclideanSpace ℝ (Fin 2)) :
  Zno b c (Zmg a b c)=(1 / 3:ℝ)*Zno a b c:=by
 unfold Zno Zmg
 simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 ring
lemma Zkl (a b c : EuclideanSpace ℝ (Fin 2)) :
  Zno c a (Zmg a b c)=(1 / 3:ℝ)*Zno a b c:=by
 unfold Zno Zmg
 simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 ring
lemma ZjJ {a b c : EuclideanSpace ℝ (Fin 2)} (h : 0 < Zno a b c) :
  Zmg a b c∈ZmO a b c:=by
 refine ⟨?_,?_,?_⟩
 · rw [Zkg]; linarith
 · rw [Zkm]; linarith
 · rw [Zkl]; linarith
lemma Zjp {a b c : EuclideanSpace ℝ (Fin 2)}
  (h:0<Zno a b c):
  openSegment ℝ a (Zmg a b c)⊆ZmO a b c:=by
 intro x hx
 have hm:=ZjJ h
 refine ⟨?_,?_,?_⟩
 · exact ZjV hx (by rw [Zlb]) (le_of_lt hm.1) (Or.inr hm.1)
 · exact ZjV hx (by rw [ZlB]; exact le_of_lt h) (le_of_lt hm.2.1) (Or.inr hm.2.1)
 · exact ZjV hx (by rw [ZkC]) (le_of_lt hm.2.2) (Or.inr hm.2.2)
lemma ZjW (a b c x : EuclideanSpace ℝ (Fin 2)) :
  Zno a b x+Zno b c x+Zno c a x=Zno a b c:=by
 unfold Zno; ring
lemma Zle (a b c x : EuclideanSpace ℝ (Fin 2)) :
  Zno b (Zmg a b c) x=(1 / 3:ℝ)*(Zno b c x - Zno a b x):=by
 unfold Zno Zmg
 simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 ring
lemma ZkU (a b c x : EuclideanSpace ℝ (Fin 2)) :
  Zno (Zmg a b c) a x=(1 / 3:ℝ)*(Zno c a x - Zno a b x):=by
 unfold Zno Zmg
 simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 ring
lemma ZkP {a b c : EuclideanSpace ℝ (Fin 2)} :
  ZmO a b (Zmg a b c)⊆ZmO a b c:=by
 intro x ⟨h1,h2,h3⟩
 rw [Zle] at h2
 rw [ZkU] at h3
 exact ⟨h1,by linarith,by linarith⟩
lemma Zky (a b c : EuclideanSpace ℝ (Fin 2)) :
  Disjoint (ZmO a b (Zmg a b c)) (ZmO b c (Zmg a b c)):=by
 rw [Set.disjoint_left]
 intro x hB hA
 have h1:0<Zno b (Zmg a b c) x:=hB.2.1
 have h2:0<Zno (Zmg a b c) b x:=hA.2.2
 rw [Zlj] at h2
 linarith
lemma ZjB (a b c : EuclideanSpace ℝ (Fin 2)) (h : 0 < Zno a b c) :
  Disjoint (openSegment ℝ a (Zmg a b c)) (openSegment ℝ b (Zmg a b c)):=by
 rw [Set.disjoint_left]
 intro x hB hA
 have h0:Zno a (Zmg a b c) x=0:=ZjO hB
 have hdH:Zno a (Zmg a b c) b<0:=by
  have hc8:Zno a (Zmg a b c) b= - Zno a b (Zmg a b c):=by unfold Zno; ring
  rw [hc8,Zkg]; linarith
 have hm:Zno a (Zmg a b c) (Zmg a b c)=0:=ZkC _ _
 rcases hA with ⟨s,t,hs,ht,hst,rfl⟩
 rw [Zkw _ _ _ _ s t hst,hm] at h0
 nlinarith
lemma Zjs (a b c : EuclideanSpace ℝ (Fin 2)) :
  Disjoint (openSegment ℝ a (Zmg a b c)) (ZmO a b (Zmg a b c)):=by
 rw [Set.disjoint_left]
 intro x hB hA
 have h0:Zno a (Zmg a b c) x=0:=ZjO hB
 have h1:0<Zno (Zmg a b c) a x:=hA.2.2
 rw [Zlj] at h1
 linarith
lemma Zjr (a b c : EuclideanSpace ℝ (Fin 2)) :
  Disjoint (openSegment ℝ a (Zmg a b c)) (ZmO b c (Zmg a b c)):=by
 rw [Set.disjoint_left]
 intro x hB hA
 have heL:Zno b (Zmg a b c) x<0:=by have h1:=hA.2.2; rw [Zlj] at h1; linarith
 have hcf:0<Zno b (Zmg a b c) a:=by
  have hh:Zno b (Zmg a b c) a=Zno a b (Zmg a b c):=by unfold Zno; ring
  rw [hh,Zkg]
  have hbx:0<Zno a b c:=by
   have:=ZjW a b c x
   have hbv:x∈ZmO a b c:=by
    have hN:ZmO b c (Zmg a b c)⊆ZmO b c a:=by
     have hac:Zmg b c a=Zmg a b c:=by unfold Zmg; congr 1; abel
     rw [<- hac]; exact ZkP
    exact ZkY (ZkY (hN hA))
   linarith [hbv.1,hbv.2.1,hbv.2.2]
  linarith
 have hde:Zno b (Zmg a b c) (Zmg a b c)=0:=ZkC _ _
 have hee:0<Zno b (Zmg a b c) x:= ZjV hB (le_of_lt hcf) (by rw [hde]) (Or.inl hcf)
 linarith
def Znq (o p q:ℤ×ℤ):ℤ:= (p.1 - o.1)*(q.1 - o.1)+(p.2 - o.2)*(q.2 - o.2)
def ZkE (a b v:ℤ×ℤ):Bool:= decide (ZmQ a b v≠0∨Znq v a b>=0)
lemma ZjU {a b v : ℤ × ℤ} (hR : a ≠ b) (h : ZkE a b v = true) :
  Zng v∉openSegment ℝ (Zng a) (Zng b):=by
 intro hx
 simp only [ZkE,decide_eq_true_eq] at h
 have hor:Zno (Zng a) (Zng b) (Zng v)=0:=ZjO hx
 rw [Zln] at hor
 have hdG:ZmQ a b v=0:=Int.cast_eq_zero.mp hor
 rcases h with hO | hdK
 · exact hO hdG
 ·
  rcases hx with ⟨s, t, hs, ht, hst, haf⟩
  have h0:s*(a.1:ℝ)+t*(b.1:ℝ)=(v.1:ℝ):=by
   have:=congrArg (fun p=>p 0) haf
   simpa [Zng] using this
  have h1:s*(a.2:ℝ)+t*(b.2:ℝ)=(v.2:ℝ):=by
   have:=congrArg (fun p=>p 1) haf
   simpa [Zng] using this
  have hd0:s*((a.1:ℝ) - (v.1:ℝ))+t*((b.1:ℝ) - (v.1:ℝ))=0:=by linear_combination h0 - (v.1:ℝ)*hst
  have hd1:s*((a.2:ℝ) - (v.2:ℝ))+t*((b.2:ℝ) - (v.2:ℝ))=0:=by linear_combination h1 - (v.2:ℝ)*hst
  have heK : (0 : ℝ) <= ((a.1 : ℝ) - (v.1 : ℝ)) * ((b.1 : ℝ) - (v.1 : ℝ)) +
    ((a.2:ℝ) - (v.2:ℝ))*((b.2:ℝ) - (v.2:ℝ)):=by
   have:(0:ℝ)<=(Znq v a b:ℝ):=by exact_mod_cast hdK
   simpa [Znq] using this
  have hdH : s * t * (((a.1 : ℝ) - (v.1 : ℝ)) * ((b.1 : ℝ) - (v.1 : ℝ)) +
    ((a.2:ℝ) - (v.2:ℝ))*((b.2:ℝ) - (v.2:ℝ)))=
    - (s^2*(((a.1:ℝ) - (v.1:ℝ))^2+((a.2:ℝ) - (v.2:ℝ))^2)):=by
   linear_combination (s*((a.1:ℝ) - (v.1:ℝ)))*hd0+(s*((a.2:ℝ) - (v.2:ℝ)))*hd1
  have hdW:0<s*t:=mul_pos hs ht
  have hdX:0<s^2:=sq_pos_of_pos hs
  have heJ:((a.1:ℝ) - (v.1:ℝ))^2+((a.2:ℝ) - (v.2:ℝ))^2=0:=by nlinarith
  have ha0:(a.1:ℝ)=(v.1:ℝ):=by nlinarith
  have ha1:(a.2:ℝ)=(v.2:ℝ):=by nlinarith
  have hb0:(b.1:ℝ)=(v.1:ℝ):=by nlinarith
  have hb1:(b.2:ℝ)=(v.2:ℝ):=by nlinarith
  apply hR
  exact Prod.ext (Int.cast_inj.mp (ha0.trans hb0.symm)) (Int.cast_inj.mp (ha1.trans hb1.symm))
def Zlr (a b c d:ℤ×ℤ):Bool:=
 let o1:=ZmQ a b c
 let o2:=ZmQ a b d
 let o3:=ZmQ c d a
 let o4:=ZmQ c d b
 decide (
  ((0<= o1∧0<= o2)∧(0<o1∨0<o2))∨
  ((o1<=0∧o2<=0)∧(o1<0∨o2<0))∨
  ((0<= o3∧0<= o4)∧(0<o3∨0<o4))∨
  ((o3<=0∧o4<=0)∧(o3<0∨o4<0))∨
  (Znq a b c<=0∧Znq a b d<=0)∨
  (Znq b a c<=0∧Znq b a d<=0)
 )
lemma ZjX {a b c d : ℤ × ℤ} (hR : a ≠ b)
  (hc:Znq a b c<=0) (hd:Znq a b d<=0):
  Disjoint (openSegment ℝ (Zng a) (Zng b)) (openSegment ℝ (Zng c) (Zng d)):=by
 rw [Set.disjoint_left]
 intro x hB hA
 rcases hB with ⟨s1,t1,hs1,ht1,hcy,rfl⟩
 rcases hA with ⟨s2,t2,hs2,ht2,hcx,haf⟩
 have hx0:s1*(a.1:ℝ)+t1*(b.1:ℝ)=s2*(c.1:ℝ)+t2*(d.1:ℝ):=by have:=congrArg (fun p=>p 0) haf; simpa [Zng] using this.symm
 have hdD:s1*(a.2:ℝ)+t1*(b.2:ℝ)=s2*(c.2:ℝ)+t2*(d.2:ℝ):=by have:=congrArg (fun p=>p 1) haf; simpa [Zng] using this.symm
 have hdx : t1 * ((b.1 : ℝ) - (a.1 : ℝ)) =
   s2*((c.1:ℝ) - (a.1:ℝ))+t2*((d.1:ℝ) - (a.1:ℝ)):=by
  linear_combination hx0+(a.1:ℝ)*(hcx - hcy)
 have hdy : t1 * ((b.2 : ℝ) - (a.2 : ℝ)) =
   s2*((c.2:ℝ) - (a.2:ℝ))+t2*((d.2:ℝ) - (a.2:ℝ)):=by
  linear_combination hdD+(a.2:ℝ)*(hcx - hcy)
 have hcR : ((b.1 : ℝ) - (a.1 : ℝ)) * ((c.1 : ℝ) - (a.1 : ℝ)) +
   ((b.2:ℝ) - (a.2:ℝ))*((c.2:ℝ) - (a.2:ℝ))<=0:=by
  have:(Znq a b c:ℝ)<=0:=by exact_mod_cast hc
  simpa [Znq] using this
 have hdR : ((b.1 : ℝ) - (a.1 : ℝ)) * ((d.1 : ℝ) - (a.1 : ℝ)) +
   ((b.2:ℝ) - (a.2:ℝ))*((d.2:ℝ) - (a.2:ℝ))<=0:=by
  have:(Znq a b d:ℝ)<=0:=by exact_mod_cast hd
  simpa [Znq] using this
 have hdY : t1 * (((b.1 : ℝ) - (a.1 : ℝ)) ^ 2 + ((b.2 : ℝ) - (a.2 : ℝ)) ^ 2) =
   s2 * (((b.1 : ℝ) - (a.1 : ℝ)) * ((c.1 : ℝ) - (a.1 : ℝ)) +
    ((b.2:ℝ) - (a.2:ℝ))*((c.2:ℝ) - (a.2:ℝ)))+
   t2 * (((b.1 : ℝ) - (a.1 : ℝ)) * ((d.1 : ℝ) - (a.1 : ℝ)) +
    ((b.2:ℝ) - (a.2:ℝ))*((d.2:ℝ) - (a.2:ℝ))):=by
  linear_combination ((b.1:ℝ) - (a.1:ℝ))*hdx+((b.2:ℝ) - (a.2:ℝ))*hdy
 have heM:((b.1:ℝ) - (a.1:ℝ))^2+((b.2:ℝ) - (a.2:ℝ))^2=0:=by nlinarith
 have hb0:(b.1:ℝ)=(a.1:ℝ):=by nlinarith
 have hb1:(b.2:ℝ)=(a.2:ℝ):=by nlinarith
 exact hR (Prod.ext (Int.cast_inj.mp hb0.symm) (Int.cast_inj.mp hb1.symm))
lemma Zke {a b c d : ℤ × ℤ} (hR : a ≠ b) (h : Zlr a b c d = true) :
  Disjoint (openSegment ℝ (Zng a) (Zng b)) (openSegment ℝ (Zng c) (Zng d)):=by
 simp only [Zlr,decide_eq_true_eq] at h
 rcases h with ⟨⟨h1,h2⟩,hs⟩ | ⟨⟨h1,h2⟩,hs⟩ | ⟨⟨h1,h2⟩,hs⟩ | ⟨⟨h1,h2⟩,hs⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have h0:=ZjO hB
  have hp := ZjV hA
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by
    rcases hs with hs | hs
    · left; rw [Zln]; exact_mod_cast hs
    · right; rw [Zln]; exact_mod_cast hs)
  linarith
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have h0:Zno (Zng b) (Zng a) x=0:=by rw [Zlj,ZjO hB]; ring
  have hp := ZjV (a := Zng b) (b := Zng a) hA
   (by rw [Zlj,Zln]; exact neg_nonneg.mpr (by exact_mod_cast h1))
   (by rw [Zlj,Zln]; exact neg_nonneg.mpr (by exact_mod_cast h2))
   (by
    rcases hs with hs | hs
    · left; rw [Zlj,Zln]; exact neg_pos.mpr (by exact_mod_cast hs)
    · right; rw [Zlj,Zln]; exact neg_pos.mpr (by exact_mod_cast hs))
  linarith
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have h0:=ZjO hA
  have hp := ZjV (a := Zng c) (b := Zng d) hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by
    rcases hs with hs | hs
    · left; rw [Zln]; exact_mod_cast hs
    · right; rw [Zln]; exact_mod_cast hs)
  linarith
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have h0:Zno (Zng d) (Zng c) x=0:=by rw [Zlj,ZjO hA]; ring
  have hp := ZjV (a := Zng d) (b := Zng c) hB
   (by rw [Zlj,Zln]; exact neg_nonneg.mpr (by exact_mod_cast h1))
   (by rw [Zlj,Zln]; exact neg_nonneg.mpr (by exact_mod_cast h2))
   (by
    rcases hs with hs | hs
    · left; rw [Zlj,Zln]; exact neg_pos.mpr (by exact_mod_cast hs)
    · right; rw [Zlj,Zln]; exact neg_pos.mpr (by exact_mod_cast hs))
  linarith
 · exact ZjX hR h1 h2
 · rw [openSegment_symm]; exact ZjX hR.symm h1 h2
def Zli (u v a b c:ℤ×ℤ):Bool:=
 decide (
  (ZmQ a b u<=0∧ZmQ a b v<=0)∨
  (ZmQ b c u<=0∧ZmQ b c v<=0)∨
  (ZmQ c a u<=0∧ZmQ c a v<=0)∨
  (0<=ZmQ u v a∧0<=ZmQ u v b∧0<=ZmQ u v c)∨
  (ZmQ u v a<=0∧ZmQ u v b<=0∧ZmQ u v c<=0)
 )
lemma ZjR {u v a b c : ℤ × ℤ} (hz : u ≠ v)
  (h1:0<=ZmQ u v a) (h2:0<=ZmQ u v b) (h3:0<=ZmQ u v c):
  Disjoint (openSegment ℝ (Zng u) (Zng v))
   (ZmO (Zng a) (Zng b) (Zng c)):=by
 rw [Set.disjoint_left]
 intro x hB hA
 have hbb : Zno (Zng a) (Zng b) x + Zno (Zng b) (Zng c) x +
   Zno (Zng c) (Zng a) x=Zno (Zng a) (Zng b) (Zng c):=
  ZjW _ _ _ _
 have hbx:0<Zno (Zng a) (Zng b) (Zng c):=by linarith [hA.1,hA.2.1,hA.2.2]
 have hb6 : Zno (Zng a) (Zng b) (Zng c) * Zno (Zng u) (Zng v) x =
   Zno (Zng b) (Zng c) x*Zno (Zng u) (Zng v) (Zng a)+
   Zno (Zng c) (Zng a) x*Zno (Zng u) (Zng v) (Zng b)+
   Zno (Zng a) (Zng b) x*Zno (Zng u) (Zng v) (Zng c):=by
  unfold Zno; ring
 have h0:Zno (Zng u) (Zng v) x=0:=ZjO hB
 rw [h0,mul_zero] at hb6
 have ha:(0:ℝ)<=Zno (Zng u) (Zng v) (Zng a):=by rw [Zln]; exact_mod_cast h1
 have hb:(0:ℝ)<=Zno (Zng u) (Zng v) (Zng b):=by rw [Zln]; exact_mod_cast h2
 have hc:(0:ℝ)<=Zno (Zng u) (Zng v) (Zng c):=by rw [Zln]; exact_mod_cast h3
 have hbZ : Zno (Zng u) (Zng v) (Zng a) = 0 ∧
   Zno (Zng u) (Zng v) (Zng b)=0∧
   Zno (Zng u) (Zng v) (Zng c)=0:=by
  refine ⟨?_,?_,?_⟩<;>nlinarith [hA.1,hA.2.1,hA.2.2]
 have heN : ((Zng v 0 - Zng u 0) ^ 2 + (Zng v 1 - Zng u 1) ^ 2) *
   Zno (Zng a) (Zng b) (Zng c)=0:=by
  have h_a:=hbZ.1; have h_b:=hbZ.2.1; have h_c:=hbZ.2.2
  unfold Zno at h_a h_b h_c ⊢
  linear_combination
   ((Zng v 0 - Zng u 0) * (Zng c 0 - Zng b 0) +
    (Zng v 1 - Zng u 1)*(Zng c 1 - Zng b 1))*h_a+
   ((Zng v 0 - Zng u 0) * (Zng a 0 - Zng c 0) +
    (Zng v 1 - Zng u 1)*(Zng a 1 - Zng c 1))*h_b+
   ((Zng v 0 - Zng u 0) * (Zng b 0 - Zng a 0) +
    (Zng v 1 - Zng u 1)*(Zng b 1 - Zng a 1))*h_c
 have hsq:(Zng v 0 - Zng u 0)^2+(Zng v 1 - Zng u 1)^2=0:=by nlinarith
 have hv0:(v.1:ℝ)=(u.1:ℝ):=by simp [Zng] at hsq; nlinarith
 have hC:(v.2:ℝ)=(u.2:ℝ):=by simp [Zng] at hsq; nlinarith
 exact hz (Prod.ext (Int.cast_inj.mp hv0.symm) (Int.cast_inj.mp hC.symm))
lemma Zkk {u v a b c : ℤ × ℤ} (hz : u ≠ v) (h : Zli u v a b c = true) :
  Disjoint (openSegment ℝ (Zng u) (Zng v))
   (ZmO (Zng a) (Zng b) (Zng c)):=by
 simp only [Zli,decide_eq_true_eq] at h
 rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have := ZjE hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
  linarith [hA.1]
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have := ZjE hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
  linarith [hA.2.1]
 ·
  rw [Set.disjoint_left]; intro x hB hA
  have := ZjE hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
  linarith [hA.2.2]
 · exact ZjR hz h1 h2 h3
 · rw [openSegment_symm]; refine ZjR hz.symm ?_ ?_ ?_<;>(unfold ZmQ at*; linarith)
def ZlA (a b c d e f:ℤ×ℤ):Bool:=
 decide (
  (ZmQ a b d<=0∧ZmQ a b e<=0∧ZmQ a b f<=0)∨
  (ZmQ b c d<=0∧ZmQ b c e<=0∧ZmQ b c f<=0)∨
  (ZmQ c a d<=0∧ZmQ c a e<=0∧ZmQ c a f<=0)∨
  (ZmQ d e a<=0∧ZmQ d e b<=0∧ZmQ d e c<=0)∨
  (ZmQ e f a<=0∧ZmQ e f b<=0∧ZmQ e f c<=0)∨
  (ZmQ f d a<=0∧ZmQ f d b<=0∧ZmQ f d c<=0)
 )
lemma ZjS {p q a b c x : EuclideanSpace ℝ (Fin 2)}
  (hx:x∈ZmO a b c)
  (ha:Zno p q a<=0) (hb:Zno p q b<=0) (hc:Zno p q c<=0):
  Zno p q x<=0:=by
 have hbb:Zno a b x+Zno b c x+Zno c a x=Zno a b c:= ZjW a b c x
 have hbx:0<Zno a b c:=by linarith [hx.1,hx.2.1,hx.2.2]
 have hb6 : Zno a b c * Zno p q x =
   Zno b c x*Zno p q a+Zno c a x*Zno p q b+Zno a b x*Zno p q c:=by
  unfold Zno; ring
 nlinarith [hx.1,hx.2.1,hx.2.2]
lemma Zkt {a b c d e f : ℤ × ℤ} (h : ZlA a b c d e f = true) :
  Disjoint (ZmO (Zng a) (Zng b) (Zng c))
   (ZmO (Zng d) (Zng e) (Zng f)):=by
 simp only [ZlA,decide_eq_true_eq] at h
 rw [Set.disjoint_left]
 intro x hB hA
 rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
 ·
  have := ZjS hA
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by rw [Zln]; exact_mod_cast h3)
  linarith [hB.1]
 ·
  have := ZjS hA
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by rw [Zln]; exact_mod_cast h3)
  linarith [hB.2.1]
 ·
  have := ZjS hA
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by rw [Zln]; exact_mod_cast h3)
  linarith [hB.2.2]
 ·
  have := ZjS hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by rw [Zln]; exact_mod_cast h3)
  linarith [hA.1]
 ·
  have := ZjS hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by rw [Zln]; exact_mod_cast h3)
  linarith [hA.2.1]
 ·
  have := ZjS hB
   (by rw [Zln]; exact_mod_cast h1)
   (by rw [Zln]; exact_mod_cast h2)
   (by rw [Zln]; exact_mod_cast h3)
  linarith [hA.2.2]
def ZmC (n:ℕ) (adj:Fin n ->Fin n ->Bool) (s1 s2:Fin n) (vis:List (Fin n)):List (Fin n):= (List.finRange n).filter fun w=> decide (w≠s1∧w≠s2) && (vis.contains w || vis.any (fun u=>adj u w))
def Znr (n : ℕ) (adj : Fin n -> Fin n -> Bool) (s1 s2 : Fin n) : ℕ -> List (Fin n) -> List (Fin n)
 | 0,vis=>vis
 | k+1,vis=>Znr n adj s1 s2 k (ZmC n adj s1 s2 vis)
def Zmb (n:ℕ) (adj:Fin n ->Fin n ->Bool):Bool:=
 decide (3<n) &&
 (List.finRange n).all fun s1=>
  (List.finRange n).all fun s2=>
   match (List.finRange n).find? (fun r=>decide (r≠s1∧r≠s2)) with
   | none=>false
   | some r=>
    let reached:=Znr n adj s1 s2 n [r]
    (List.finRange n).all fun w=> decide (w=s1∨w=s2) || reached.contains w
lemma ZlD {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool)
  (hI:∀ u v,adj u v=true↔G.Adj u v)
  (s1 s2:Fin n) (S:Finset (Fin n)) (hS:S⊆{s1,s2})
  (r:Fin n) (hr:r∉({s1,s2}:Finset (Fin n))):
  ∀ k vis, (∀ u ∈ vis, ∃ hu : u ∉ S, (G.induce (S : Set (Fin n))ᶜ).Reachable
   ⟨r,fun h=>hr (hS h)⟩ ⟨u,hu⟩) ->
  ∀ w ∈ Znr n adj s1 s2 k vis, ∃ hw : w ∉ S,
   (G.induce (S:Set (Fin n))ᶜ).Reachable ⟨r,fun h=>hr (hS h)⟩ ⟨w,hw⟩:=by
 intro k
 induction k with
 | zero=>exact fun vis hbw w hw=>hbw w hw
 | succ k ih=>
  intro vis hbw w hw
  apply ih (ZmC n adj s1 s2 vis) _ w hw
  intro x hx
  simp only [ZmC, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
   decide_eq_true_eq,Bool.or_eq_true,List.elem_eq_mem,List.any_eq_true] at hx
  obtain ⟨⟨hB,hA⟩,haT | ⟨u,hcv,hcw⟩⟩:=hx
  · exact hbw x haT
  ·
   obtain ⟨huS, hru⟩ := hbw u hcv
   have hxS:x∉S:=fun h=>by
    have:=hS h; simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with rfl | rfl<;>contradiction
   refine ⟨hxS,hru.trans (SimpleGraph.Adj.reachable ?_)⟩
   exact (hI u x).mp hcw
lemma ZkG {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool)
  (hI:∀ u v,adj u v=true↔G.Adj u v)
  (h:Zmb n adj=true):ThreeConnected G:=by
 simp only [Zmb,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
 obtain ⟨hn,hdO⟩:=h
 refine ⟨hn,fun S hS=> ?_⟩
 have hav : ∀ (s1 s2 : Fin n), S ⊆ {s1, s2} ->
   ∀ u v:Fin n,(hu:u∉S) ->(hv:v∉S) ->
   u≠s1 ->u≠s2 ->v≠s1 ->v≠s2 ->
   (G.induce (S:Set (Fin n))ᶜ).Reachable ⟨u,hu⟩ ⟨v,hv⟩:=by
  intro s1 s2 hbC u v hu hv hD hM hC hL
  have haL:=hdO s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
  cases hfind:(List.finRange n).find? (fun r=>decide (r≠s1∧r≠s2)) with
  | none=>rw [hfind] at haL; simp at haL
  | some r=>
   rw [hfind] at haL
   have haP:=List.find?_some hfind
   simp only [decide_eq_true_eq] at haP
   have hbd:r∉({s1,s2}:Finset (Fin n)):=by simp [haP.1,haP.2]
   have hrS:r∉S:=fun h=>hbd (hbC h)
   have hru:(G.induce (S:Set (Fin n))ᶜ).Reachable ⟨r,hrS⟩ ⟨u,hu⟩:=by
    have haO:=List.all_eq_true.mp haL u (List.mem_finRange u)
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.elem_eq_mem] at haO
    have hJ:u∈Znr n adj s1 s2 n [r]:=haO.resolve_left (by tauto)
    obtain ⟨_, hr⟩ := ZlD G adj hI s1 s2 S hbC r hbd n [r]
     (fun x hx=>by rw [List.mem_singleton] at hx; subst hx; exact ⟨hrS,SimpleGraph.Reachable.refl _⟩)
     u hJ
    exact hr
   have hrv:(G.induce (S:Set (Fin n))ᶜ).Reachable ⟨r,hrS⟩ ⟨v,hv⟩:=by
    have haO:=List.all_eq_true.mp haL v (List.mem_finRange v)
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.elem_eq_mem] at haO
    have hJ:v∈Znr n adj s1 s2 n [r]:=haO.resolve_left (by tauto)
    obtain ⟨_, hr⟩ := ZlD G adj hI s1 s2 S hbC r hbd n [r]
     (fun x hx=>by rw [List.mem_singleton] at hx; subst hx; exact ⟨hrS,SimpleGraph.Reachable.refl _⟩)
     v hJ
    exact hr
   exact hru.symm.trans hrv
 have hO:Nonempty ↥((S:Set (Fin n))ᶜ):=by
  have hV:S.card<Fintype.card (Fin n):=by simp; omega
  obtain ⟨x,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card hV
  exact ⟨⟨x,hx.2⟩⟩
 rw [SimpleGraph.connected_iff]
 refine ⟨?_,hO⟩
 intro ⟨u,hu⟩ ⟨v,hv⟩
 by_cases h0:S=∅
 ·
  have hV:({u,v}:Finset (Fin n)).card<Fintype.card (Fin n):=by have:=Finset.card_le_two (a:=u) (b:=v); simp; omega
  obtain ⟨s0,hs0⟩:=Finset.exists_mem_notMem_of_card_lt_card hV
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,not_or,true_and] at hs0
  exact hav s0 s0 (by simp [h0]) u v hu hv (Ne.symm hs0.1) (Ne.symm hs0.1) (Ne.symm hs0.2) (Ne.symm hs0.2)
 ·
  obtain ⟨s1, hs1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  by_cases h1:S.erase s1=∅
  ·
   have hb4:S={s1}:=by
    ext x; constructor
    · intro hx; rw [Finset.mem_singleton]; by_contra hO; have:x∈S.erase s1:=Finset.mem_erase.mpr ⟨hO,hx⟩; rw [h1] at this; exact Finset.notMem_empty x this
    · intro hx; rw [Finset.mem_singleton] at hx; rwa [hx]
   have hD:u≠s1:=by intro h; subst h; exact hu hs1
   have hC:v≠s1:=by intro h; subst h; exact hv hs1
   exact hav s1 s1 (by simp [hb4]) u v hu hv hD hD hC hC
  ·
   obtain ⟨s2, hs2⟩ := Finset.nonempty_iff_ne_empty.mpr h1
   have hN:{s1,s2}⊆S:=by
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hs1
    · exact (Finset.mem_erase.mp hs2).2
   have hey:({s1,s2}:Finset (Fin n)).card=2:=by rw [Finset.card_pair (Finset.mem_erase.mp hs2).1.symm]
   have hb4:S={s1,s2}:=(Finset.eq_of_subset_of_card_le hN (by omega)).symm
   have hD:u≠s1:=by intro h; subst h; exact hu hs1
   have hM:u≠s2:=by intro h; subst h; exact hu (Finset.mem_erase.mp hs2).2
   have hC:v≠s1:=by intro h; subst h; exact hv hs1
   have hL:v≠s2:=by intro h; subst h; exact hv (Finset.mem_erase.mp hs2).2
   exact hav s1 s2 (by rw [hb4]) u v hu hv hD hM hC hL
structure PlanarTriState (n r : ℕ) where
 G:SimpleGraph (Fin n)
 pts:Fin n ↪ EuclideanSpace ℝ (Fin 2)
 faces:Fin r ->Fin n×Fin n×Fin n
 h3c:ThreeConnected G
 hplane_v:∀ a b v,G.Adj a b ->pts v∉openSegment ℝ (pts a) (pts b)
 hplane_e : ∀ a b c d, G.Adj a b -> G.Adj c d ->
  ¬ ((a=c∧b=d)∨(a=d∧b=c)) ->
  Disjoint (openSegment ℝ (pts a) (pts b)) (openSegment ℝ (pts c) (pts d))
 hedges:G.edgeSet.ncard=3*n - 6
 hface_pos:∀ i,0<Zno (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2)
 hface_adj : ∀ i, G.Adj (faces i).1 (faces i).2.1 ∧
  G.Adj (faces i).2.1 (faces i).2.2∧G.Adj (faces i).2.2 (faces i).1
 hface_pt:∀ i v,pts v∉ZmO (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2)
 hface_edge : ∀ i u v, G.Adj u v ->
  Disjoint (openSegment ℝ (pts u) (pts v))
   (ZmO (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2))
 hface_disj : ∀ i j, i ≠ j ->
  Disjoint (ZmO (pts (faces i).1) (pts (faces i).2.1) (pts (faces i).2.2))
   (ZmO (pts (faces j).1) (pts (faces j).2.1) (pts (faces j).2.2))
def ZlY {n:ℕ} (E:List (Fin n×Fin n)) (u v:Fin n):Bool:= E.any fun e=>decide ((e.1=u∧e.2=v)∨(e.1=v∧e.2=u))
def ZlL {n : ℕ} (E : List (Fin n × Fin n))
  (hE:∀ e∈E,e.1.val<e.2.val):SimpleGraph (Fin n) where
 Adj u v:=ZlY E u v=true
 symm:=⟨fun u v h=>by
  simp only [ZlY,List.any_eq_true,decide_eq_true_eq] at h ⊢
  rcases h with ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩⟩
 loopless:=⟨fun u h=>by
  simp only [ZlY,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨e,he,⟨h1,h2⟩ | ⟨h1,h2⟩⟩<;>
  · have hV:=hE e he; rw [h1,h2] at hV; omega⟩
lemma ZjA {n : ℕ} (E : List (Fin n × Fin n))
  (hE:∀ e∈E,e.1.val<e.2.val) (hnd:E.Nodup):
  (ZlL E hE).edgeSet.ncard=E.length:=by
 have hbA:(ZlL E hE).edgeSet=(E.map (fun e=>s(e.1,e.2))).toFinset:=by
  ext x
  induction x using Sym2.ind with
  | _ u v=>
   simp only [SimpleGraph.mem_edgeSet, ZlL, ZlY, List.any_eq_true,
    decide_eq_true_eq,Finset.mem_coe,List.mem_toFinset,List.mem_map,Sym2.eq_iff]
 rw [hbA,Set.ncard_coe_finset]
 have hbV:(E.map (fun e=>s(e.1,e.2))).Nodup:=by
  refine List.Nodup.map_on ?_ hnd
  intro e₁ he₁ e₂ he₂ hh
  rw [Sym2.eq_iff] at hh
  rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Prod.ext h1 h2
  · have:=hE e₁ he₁; have:=hE e₂ he₂; rw [h1,h2] at*; omega
 rw [List.toFinset_card_of_nodup hbV,List.length_map]
def Zly (n r : ℕ) (P : Fin n -> ℤ × ℤ) (E : List (Fin n × Fin n))
  (F:Fin r ->Fin n×Fin n×Fin n):Bool:=
 decide (3<n) &&
 decide (E.length=3*n - 6) &&
 decide (E.Nodup) &&
 E.all (fun e=>decide (e.1.val<e.2.val)) &&
 (List.finRange n).all (fun i=>(List.finRange n).all fun j=>decide (i=j∨P i≠P j)) &&
 Zmb n (ZlY E) &&
 E.all (fun e=>(List.finRange n).all fun v=>ZkE (P e.1) (P e.2) (P v)) &&
 E.all (fun e1=>E.all fun e2=> decide (e1=e2) || Zlr (P e1.1) (P e1.2) (P e2.1) (P e2.2)) &&
 (List.finRange r).all (fun i=>
  let f:=F i
  decide (0<ZmQ (P f.1) (P f.2.1) (P f.2.2)) &&
  ZlY E f.1 f.2.1 && ZlY E f.2.1 f.2.2 && ZlY E f.2.2 f.1 &&
  (List.finRange n).all (fun v=>
   decide (ZmQ (P f.1) (P f.2.1) (P v) <= 0 ∨
    ZmQ (P f.2.1) (P f.2.2) (P v)<=0∨
    ZmQ (P f.2.2) (P f.1) (P v)<=0)) &&
  E.all (fun e=>Zli (P e.1) (P e.2) (P f.1) (P f.2.1) (P f.2.2))) &&
 (List.finRange r).all (fun i=>(List.finRange r).all fun j=>
  decide (i=j) ||
  ZlA (P (F i).1) (P (F i).2.1) (P (F i).2.2) (P (F j).1) (P (F j).2.1) (P (F j).2.2))
lemma Zkx {n r : ℕ} {P : Fin n -> ℤ × ℤ} {E : List (Fin n × Fin n)}
  {F:Fin r ->Fin n×Fin n×Fin n} (h:Zly n r P E F=true):
  ∀ e∈E,e.1.val<e.2.val:=by
 unfold Zly at h
 have h1:=((Bool.and_eq_true _ _).mp h).1
 have h2:=((Bool.and_eq_true _ _).mp h1).1
 have h3:=((Bool.and_eq_true _ _).mp h2).1
 have h4:=((Bool.and_eq_true _ _).mp h3).1
 have h5:=((Bool.and_eq_true _ _).mp h4).1
 have h6:=((Bool.and_eq_true _ _).mp h5).1
 have h7:=((Bool.and_eq_true _ _).mp h6).2
 exact fun e he=>of_decide_eq_true (List.all_eq_true.mp h7 e he)
lemma Zkp {n r : ℕ} (P : Fin n -> ℤ × ℤ) (E : List (Fin n × Fin n))
  (F:Fin r ->Fin n×Fin n×Fin n)
  (h:Zly n r P E F=true):
  ∃ S:PlanarTriState n r,S.G=ZlL E (Zkx h)∧S.faces=F:=by
 have hb5:∀ e∈E,e.1.val<e.2.val:=Zkx h
 unfold Zly at h
 have ha9:=(Bool.and_eq_true _ _).mp h
 have ha8:=(Bool.and_eq_true _ _).mp ha9.1
 have ha7:=(Bool.and_eq_true _ _).mp ha8.1
 have ha6:=(Bool.and_eq_true _ _).mp ha7.1
 have ha5:=(Bool.and_eq_true _ _).mp ha6.1
 have ha4:=(Bool.and_eq_true _ _).mp ha5.1
 have ha3:=(Bool.and_eq_true _ _).mp ha4.1
 have ha2:=(Bool.and_eq_true _ _).mp ha3.1
 have ha1:=(Bool.and_eq_true _ _).mp ha2.1
 have hbz:E.length=3*n - 6:= of_decide_eq_true ha1.2
 have hnd:E.Nodup:= of_decide_eq_true ha2.2
 have hch:Function.Injective P:=by have h1:=List.all_eq_true.mp ha4.2; intro i j hZ; have h2:= of_decide_eq_true (List.all_eq_true.mp (h1 i (List.mem_finRange i)) j (List.mem_finRange j)); exact h2.resolve_right (not_not.mpr hZ)
 have h3c:Zmb n (ZlY E)=true:=ha5.2
 have hbO:=List.all_eq_true.mp ha6.2
 have hbU:=List.all_eq_true.mp ha7.2
 have haV:=List.all_eq_true.mp ha8.2
 have hbR:=List.all_eq_true.mp ha9.2
 let G:=ZlL E hb5
 let pts:Fin n ↪ EuclideanSpace ℝ (Fin 2):= ⟨fun i=>Zng (P i),fun i j hZ=>hch (Zmc hZ)⟩
 have hX:∀ e∈E,P e.1≠P e.2:=by intro e he hh; have hV:=hb5 e he; have hbA:=congrArg Fin.val (hch hh); omega
 have haU:∀ u v,G.Adj u v ->(u,v)∈E∨(v,u)∈E:=by
  intro u v hz
  simp only [G,ZlL,ZlY,List.any_eq_true,decide_eq_true_eq] at hz
  rcases hz with ⟨⟨a,b⟩,hR,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact Or.inl hR
  · exact Or.inr hR
 have hplane_e : ∀ a b c d, G.Adj a b -> G.Adj c d ->
   ¬ ((a=c∧b=d)∨(a=d∧b=c)) ->
   Disjoint (openSegment ℝ (pts a) (pts b)) (openSegment ℝ (pts c) (pts d)):=by
  intro a b c d hR hcd hO
  have aux : ∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 ->
    Disjoint (openSegment ℝ (pts e1.1) (pts e1.2))
     (openSegment ℝ (pts e2.1) (pts e2.2)):=by
   intro e1 he1 e2 he2 hc9
   have hb:=(Bool.or_eq_true _ _).mp (List.all_eq_true.mp (hbU e1 he1) e2 he2)
   have hb':=hb.resolve_left (by simp [hc9])
   exact Zke (hX e1 he1) hb'
  rcases haU a b hR with h1 | h1<;>rcases haU c d hcd with h2 | h2
  · exact aux (a,b) h1 (c,d) h2 (fun hh=>hO (Or.inl ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩))
  · rw [openSegment_symm (𝕜 := ℝ) (x := pts c)]; exact aux (a,b) h1 (d,c) h2 (fun hh=>hO (Or.inr ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩))
  · rw [openSegment_symm (𝕜 := ℝ) (x := pts a)]; exact aux (b,a) h1 (c,d) h2 (fun hh=>hO (Or.inr ⟨congrArg Prod.snd hh,congrArg Prod.fst hh⟩))
  · rw [openSegment_symm (𝕜 := ℝ) (x := pts a), openSegment_symm (𝕜 := ℝ) (x := pts c)]; exact aux (b,a) h1 (d,c) h2 (fun hh=>hO (Or.inl ⟨congrArg Prod.snd hh,congrArg Prod.fst hh⟩))
 refine ⟨{
  G:=G
  pts:=pts
  faces:=F
  h3c:=ZkG G (ZlY E) (fun _ _=>Iff.rfl) h3c
  hplane_v:=fun a b v hR=>by
   rcases haU a b hR with h1 | h1
   ·
    exact ZjU (hX (a, b) h1)
     (List.all_eq_true.mp (hbO (a,b) h1) v (List.mem_finRange v))
   ·
    rw [openSegment_symm]
    exact ZjU (hX (b, a) h1)
     (List.all_eq_true.mp (hbO (b,a) h1) v (List.mem_finRange v))
  hplane_e:=hplane_e
  hedges:=by rw [ZjA E hb5 hnd,hbz]
  hface_pos:=fun i=>by
   have hi:=haV i (List.mem_finRange i)
   have hf5:=(Bool.and_eq_true _ _).mp hi
   have hf4:=(Bool.and_eq_true _ _).mp hf5.1
   have hf3:=(Bool.and_eq_true _ _).mp hf4.1
   have hf2:=(Bool.and_eq_true _ _).mp hf3.1
   have hf1:=(Bool.and_eq_true _ _).mp hf2.1
   rw [show pts (F i).1 = Zng (P (F i).1) from rfl,
     show pts (F i).2.1=Zng (P (F i).2.1) from rfl,
     show pts (F i).2.2=Zng (P (F i).2.2) from rfl,Zln]
   exact_mod_cast (of_decide_eq_true hf1.1)
  hface_adj:=fun i=>by
   have hi:=haV i (List.mem_finRange i)
   have hf5:=(Bool.and_eq_true _ _).mp hi
   have hf4:=(Bool.and_eq_true _ _).mp hf5.1
   have hf3:=(Bool.and_eq_true _ _).mp hf4.1
   have hf2:=(Bool.and_eq_true _ _).mp hf3.1
   have hf1:=(Bool.and_eq_true _ _).mp hf2.1
   exact ⟨hf1.2,hf2.2,hf3.2⟩
  hface_pt:=fun i v hv=>by
   have hi:=haV i (List.mem_finRange i)
   have hf5:=(Bool.and_eq_true _ _).mp hi
   have hf4:=(Bool.and_eq_true _ _).mp hf5.1
   have hc6:= of_decide_eq_true (List.all_eq_true.mp hf4.2 v (List.mem_finRange v))
   rcases hv with ⟨h1,h2,h3⟩
   change 0<Zno (Zng (P (F i).1)) (Zng (P (F i).2.1)) (Zng (P v)) at h1
   change 0<Zno (Zng (P (F i).2.1)) (Zng (P (F i).2.2)) (Zng (P v)) at h2
   change 0<Zno (Zng (P (F i).2.2)) (Zng (P (F i).1)) (Zng (P v)) at h3
   rw [Zln] at h1 h2 h3
   rcases hc6 with hle | hle | hle
   ·
    have : (ZmQ (P (F i).1) (P (F i).2.1) (P v) : ℝ) <= 0 := by exact_mod_cast hle
    linarith
   ·
    have : (ZmQ (P (F i).2.1) (P (F i).2.2) (P v) : ℝ) <= 0 := by exact_mod_cast hle
    linarith
   ·
    have : (ZmQ (P (F i).2.2) (P (F i).1) (P v) : ℝ) <= 0 := by exact_mod_cast hle
    linarith
  hface_edge:=fun i u v hz=>by
   have hi:=haV i (List.mem_finRange i)
   have hf5:=(Bool.and_eq_true _ _).mp hi
   have hbT:=List.all_eq_true.mp hf5.2
   rcases haU u v hz with h1 | h1
   · exact Zkk (hX (u,v) h1) (hbT (u,v) h1)
   · rw [openSegment_symm]; exact Zkk (hX (v,u) h1) (hbT (v,u) h1)
  hface_disj:=fun i j hZ=>by
   have hb:=(Bool.or_eq_true _ _).mp (List.all_eq_true.mp (hbR i (List.mem_finRange i)) j (List.mem_finRange j))
   exact Zkt (hb.resolve_left (by simp [hZ]))
 },rfl,rfl⟩
def Zns:Fin 4 ->ℤ×ℤ:=![((0:ℤ),0),(6,0),(3,6),(3,2)]
def Znl:List (Fin 4×Fin 4):=[(0,1),(1,2),(0,2),(0,3),(1,3),(2,3)]
def Znn:Fin 3 ->Fin 4×Fin 4×Fin 4:=![(0,1,3),(1,2,3),(2,0,3)]
lemma Zne:Zly 4 3 Zns Znl Znn=true:=by decide
def Znp:Fin 6 ->ℤ×ℤ:=![((0:ℤ),0),(6,0),(3,6),(3,1),(4,3),(2,3)]
def Znc:List (Fin 6×Fin 6):= [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,3),(1,4),(2,4),(2,5),(0,5)]
def Znb:Fin 7 ->Fin 6×Fin 6×Fin 6:= ![(0,1,3),(1,4,3),(1,2,4),(2,5,4),(2,0,5),(0,3,5),(3,4,5)]
lemma ZmF:Zly 6 7 Znp Znc Znb=true:=by decide
def Zni:Fin 7 ->ℤ×ℤ:= ![((0:ℤ),0),(2,3),(5,4),(8,3),(10,0),(5,1),(5,12)]
def ZmK:List (Fin 7×Fin 7):= [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6)]
def ZmM:Fin 9 ->Fin 7×Fin 7×Fin 7:= ![(0,4,5),(0,5,1),(1,5,2),(2,5,3),(3,5,4),(0,1,6),(1,2,6),(2,3,6),(3,4,6)]
lemma Zmv:Zly 7 9 Zni ZmK ZmM=true:=by decide
def Znh:Fin 8 ->ℤ×ℤ:= ![((0:ℤ),0),(2,3),(4,5),(6,5),(8,3),(10,0),(5,1),(5,15)]
def ZmT:List (Fin 8×Fin 8):=
 [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),
  (0,6),(1,6),(2,6),(3,6),(4,6),(5,6),
  (0,7),(1,7),(2,7),(3,7),(4,7),(5,7)]
def ZmI:Fin 11 ->Fin 8×Fin 8×Fin 8:=
 ![(0,5,6),(0,6,1),(1,6,2),(2,6,3),(3,6,4),(4,6,5),
  (0,1,7),(1,2,7),(2,3,7),(3,4,7),(4,5,7)]
lemma Zmh:Zly 8 11 Znh ZmT ZmI=true:=by decide
def Znm:Fin 8 ->ℤ×ℤ:= ![((0:ℤ),158),(51,31),(158,0),(74,14),(87,25),(65,55),(29,61),(0,0)]
def ZmP:List (Fin 8×Fin 8):=
 [(0,2),(0,5),(0,6),(0,7),(1,3),(1,4),(1,5),(1,6),(1,7),
  (2,3),(2,4),(2,5),(2,7),(3,4),(3,7),(4,5),(5,6),(6,7)]
def ZmR:Fin 11 ->Fin 8×Fin 8×Fin 8:= ![(4,3,2),(1,3,4),(7,2,3),(5,4,2),(1,4,5),(0,5,2),(1,5,6),(0,6,5),(7,6,0),(1,7,3),(7,1,6)]
lemma Zml:Zly 8 11 Znm ZmP ZmR=true:=by decide
def ZmZ:Fin 9 ->ℤ×ℤ:=
 ![((0 : ℤ), 4047), (1636, 701), (4047, 0), (2062, 275), (2565, 399),
  (2515,620),(1812,1380),(862,1532),(0,0)]
def Zms:List (Fin 9×Fin 9):=
 [(0,2),(0,6),(0,7),(0,8),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
  (2,3),(2,4),(2,5),(2,6),(2,8),(3,4),(3,8),(4,5),(5,6),(6,7),(7,8)]
def Zmj:Fin 13 ->Fin 9×Fin 9×Fin 9:=
 ![(4,3,2),(1,3,4),(8,2,3),(5,4,2),(1,4,5),(6,5,2),(1,5,6),
  (0,6,2),(1,6,7),(0,7,6),(8,7,0),(1,8,3),(8,1,7)]
lemma Zmd:Zly 9 13 ZmZ Zms Zmj=true:=by decide
inductive TForest : ℕ -> ℕ -> Type
 | nil {r:ℕ}:TForest r 0
 | Ks {r s:ℕ}:TForest r (s+1) ->TForest (r+1) (s+1)
 | Kt {r s:ℕ}:TForest (r+3) s ->TForest (r+1) (s+1)
 deriving DecidableEq
def ZlJ {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) : SimpleGraph (Fin (n + 1)) where
 Adj u v:=
  if hu:u.val<n then
   if hv:v.val<n then G.Adj ⟨u.val,hu⟩ ⟨v.val,hv⟩
   else
    ⟨u.val,hu⟩=a∨⟨u.val,hu⟩=b∨⟨u.val,hu⟩=c
  else
   if hv:v.val<n then ⟨v.val,hv⟩=a∨⟨v.val,hv⟩=b∨⟨v.val,hv⟩=c
   else
    False
 symm:=⟨fun u v h=>by
  by_cases hu : u.val < n <;> by_cases hv : v.val < n <;>
   simp only [hu,hv,dite_true,dite_false] at h ⊢
  · exact G.symm.symm _ _ h
  · exact h
  · exact h⟩
 loopless:=⟨fun u h=>by
  by_cases hu:u.val<n<;>simp only [hu,dite_true,dite_false] at h
  · exact G.loopless.irrefl ⟨u.val,hu⟩ h⟩
def ZlK {n r : ℕ} (faces : Fin (r + 1) -> Fin n × Fin n × Fin n) :
  Fin (r+3) ->Fin (n+1)×Fin (n+1)×Fin (n+1):=fun i=>
 let f0:=faces 0
 if i.val=0 then (f0.1.castSucc,f0.2.1.castSucc,Fin.last n)
 else if i.val=1 then (f0.2.1.castSucc,f0.2.2.castSucc,Fin.last n)
 else if i.val=2 then (f0.2.2.castSucc,f0.1.castSucc,Fin.last n)
 else
  let fj:=faces ⟨i.val - 2,by omega⟩
  (fj.1.castSucc,fj.2.1.castSucc,fj.2.2.castSucc)
def Zmx {m k : ℕ} (h : m = k) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin k) where
 Adj u v:=G.Adj (u.cast h.symm) (v.cast h.symm)
 symm:=⟨fun _ _ hR=>G.symm.symm _ _ hR⟩
 loopless:=⟨fun u hu=>G.loopless.irrefl _ hu⟩
def ZlM {m k : ℕ} (h : m = k) (G : SimpleGraph (Fin m)) :
  Zmx h G ≃g G where
 toEquiv:=finCongr h.symm
 map_rel_iff':=Iff.rfl
def Zmw {n r s : ℕ} (G : SimpleGraph (Fin n)) (faces : Fin r -> Fin n × Fin n × Fin n) :
  TForest r s ->SimpleGraph (Fin (n+s))
 | .nil=>G
 | .Ks t=>Zmw G (fun i=>faces i.succ) t
 | .Kt t=>
   let f0:=faces 0
   Zmx (Nat.succ_add n _)
    (Zmw (ZlJ G f0.1 f0.2.1 f0.2.2) (ZlK faces) t)
lemma Zkc {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
  (φ:G₁ ≃g G₂) (h:ThreeConnected G₂):ThreeConnected G₁:=by
 have hmk:m=k:=by have:=Fintype.card_congr φ.toEquiv; simpa using this
 refine ⟨by have:=h.1; omega,fun S hS=> ?_⟩
 let S':Finset (Fin k):=S.map φ.toEquiv.toEmbedding
 have hS':S'.card<3:=by simpa [S'] using hS
 have hc:=h.2 S' hS'
 have hh:G₁.induce (S:Set (Fin m))ᶜ ≃g G₂.induce (S':Set (Fin k))ᶜ:=
  {toEquiv:=
    {toFun:=fun x=>⟨φ x.1,by
      intro hx
      simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe,
       Equiv.coe_toEmbedding] at hx
      rcases hx with ⟨y,hy,hyx⟩
      have:y=x.1:=φ.injective hyx
      exact x.2 (this ▸ hy)⟩
     invFun:=fun y=>⟨φ.symm y.1,by
      intro hx
      apply y.2
      simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe,
       Equiv.coe_toEmbedding]
      exact ⟨φ.symm y.1,hx,φ.apply_symm_apply y.1⟩⟩
     left_inv:=fun x=>Subtype.ext (φ.symm_apply_apply x.1)
     right_inv:=fun y=>Subtype.ext (φ.apply_symm_apply y.1)}
   map_rel_iff':=by intro x y; exact φ.map_rel_iff}
 rw [SimpleGraph.connected_iff]
 refine ⟨fun x y=> ?_,?_⟩
 · obtain ⟨w⟩ := hc (hh x) (hh y); exact ⟨(w.map hh.symm.toHom).copy (hh.symm_apply_apply x) (hh.symm_apply_apply y)⟩
 · obtain ⟨y⟩ := hc.nonempty; exact ⟨hh.symm y⟩
lemma ZjY {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
  (φ:G₁ ≃g G₂) (h:HasPlaneDrawing G₂):HasPlaneDrawing G₁:=by
 rcases h with ⟨p,hv,he⟩
 refine ⟨φ.toEquiv.toEmbedding.trans p,?_,?_⟩
 · intro a b v hR; exact hv (φ a) (φ b) (φ v) (φ.map_rel_iff.mpr hR)
 ·
  intro a b c d hR hcd hO
  apply he (φ a) (φ b) (φ c) (φ d) (φ.map_rel_iff.mpr hR) (φ.map_rel_iff.mpr hcd)
  rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
  · exact hO (Or.inl ⟨φ.injective h1,φ.injective h2⟩)
  · exact hO (Or.inr ⟨φ.injective h1,φ.injective h2⟩)
open Classical in
lemma Zki {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
  (φ:G₁ ≃g G₂):G₁.edgeSet.ncard=G₂.edgeSet.ncard:=by
 have hh:G₁.edgeSet ≃ G₂.edgeSet:=φ.mapEdgeSet
 simpa [Set.ncard_eq_toFinset_card'] using Fintype.card_congr hh
lemma Zjy {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
  (hR:a≠b) (hbc:b≠c) (hca:c≠a)
  (h3c:ThreeConnected G):ThreeConnected (ZlJ G a b c):=by
 refine ⟨by have:=h3c.1; omega,fun S hS=> ?_⟩
 let S0:Finset (Fin n):=Finset.univ.filter fun u=>u.castSucc∈S
 have heF:S0.card<=S.card:=by
  have hbW:S0.map Fin.castSuccEmb⊆S:=by
   intro x hx
   simp only [Finset.mem_map, Fin.castSuccEmb_apply, S0, Finset.mem_filter,
    Finset.mem_univ,true_and] at hx
   rcases hx with ⟨u,hu,rfl⟩; exact hu
  simpa [Finset.card_map] using Finset.card_le_card hbW
 have hG0:=h3c.2 S0 (by omega)
 have hbf : ∀ u v : Fin n, (hu : u.castSucc ∉ S) -> (hv : v.castSucc ∉ S) ->
   ((ZlJ G a b c).induce (S : Set (Fin (n + 1)))ᶜ).Reachable
    ⟨u.castSucc,hu⟩ ⟨v.castSucc,hv⟩:=by
  intro u v hu hv
  have hu0:u∉S0:=by simp [S0,hu]
  have hv0:v∉S0:=by simp [S0,hv]
  obtain ⟨w⟩:=hG0 ⟨u,hu0⟩ ⟨v,hv0⟩
  let f:G.induce (S0:Set (Fin n))ᶜ→g (ZlJ G a b c).induce (S:Set (Fin (n+1)))ᶜ:=
   {
    toFun := fun x => ⟨x.1.castSucc, fun hx => x.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))⟩
    map_rel':=by
     intro x y hxy
     show (ZlJ G a b c).Adj x.1.castSucc y.1.castSucc
     simp only [ZlJ,Fin.val_castSucc,x.1.isLt,y.1.isLt,dite_true]
     exact hxy}
  exact ⟨w.map f⟩
 have hO:Nonempty ↥((S:Set (Fin (n+1)))ᶜ):=by
  have hV:S.card<Fintype.card (Fin (n+1)):=by simp; have:=h3c.1; omega
  obtain ⟨x,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card hV
  exact ⟨⟨x,hx.2⟩⟩
 rw [SimpleGraph.connected_iff]
 refine ⟨?_,hO⟩
 have haM : ∀ (hl : Fin.last n ∉ S),
   ∃ u : Fin n, ∃ hu : u.castSucc ∉ S,
    ((ZlJ G a b c).induce (S : Set (Fin (n + 1)))ᶜ).Adj
     ⟨Fin.last n,hl⟩ ⟨u.castSucc,hu⟩:=by
  intro hl
  have hdk:({a.castSucc,b.castSucc,c.castSucc}:Finset (Fin (n+1))).card=3:=by
   rw [Finset.card_insert_of_notMem,Finset.card_pair]
   · exact fun h=>hbc (Fin.castSucc_injective _ h)
   · simp [(Fin.castSucc_injective n).eq_iff,hR,hca.symm]
  have hbe:¬ ({a.castSucc,b.castSucc,c.castSucc}:Finset (Fin (n+1)))⊆S:=by intro hN; have:=Finset.card_le_card hN; omega
  rw [Finset.not_subset] at hbe
  rcases hbe with ⟨x,hbD,haY⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hbD
  rcases hbD with rfl | rfl | rfl
  ·
   refine ⟨a, haY, ?_⟩
   show (ZlJ G a b c).Adj (Fin.last n) a.castSucc
   simp [ZlJ,a.isLt]
  ·
   refine ⟨b, haY, ?_⟩
   show (ZlJ G a b c).Adj (Fin.last n) b.castSucc
   simp [ZlJ,b.isLt]
  ·
   refine ⟨c, haY, ?_⟩
   show (ZlJ G a b c).Adj (Fin.last n) c.castSucc
   simp [ZlJ,c.isLt]
 intro ⟨u,hu⟩ ⟨v,hv⟩
 by_cases hax:u.val<n<;>by_cases haR:v.val<n
 · have hu' : (⟨u.val, hax⟩ : Fin n).castSucc = u := Fin.ext rfl; have hv':(⟨v.val,haR⟩:Fin n).castSucc=v:=Fin.ext rfl; simpa [hu',hv'] using hbf ⟨u.val,hax⟩ ⟨v.val,haR⟩ (by rwa [hu']) (by rwa [hv'])
 ·
  have haK : v = Fin.last n := Fin.ext (by have := v.isLt; simp; omega)
  subst haK
  obtain ⟨w,hw,hI⟩:=haM hv
  have hu':(⟨u.val,hax⟩:Fin n).castSucc=u:=Fin.ext rfl
  have h1:=hbf ⟨u.val,hax⟩ w (by rwa [hu']) hw
  have h1':((ZlJ G a b c).induce (S:Set (Fin (n+1)))ᶜ).Reachable ⟨u,hu⟩ ⟨w.castSucc,hw⟩:=by simpa [hu'] using h1
  exact h1'.trans hI.symm.reachable
 ·
  have hT : u = Fin.last n := Fin.ext (by have := u.isLt; simp; omega)
  subst hT
  obtain ⟨w,hw,hI⟩:=haM hu
  have hv':(⟨v.val,haR⟩:Fin n).castSucc=v:=Fin.ext rfl
  have h1:=hbf w ⟨v.val,haR⟩ hw (by rwa [hv'])
  have h1':((ZlJ G a b c).induce (S:Set (Fin (n+1)))ᶜ).Reachable ⟨w.castSucc,hw⟩ ⟨v,hv⟩:=by simpa [hv'] using h1
  exact hI.reachable.trans h1'
 ·
  have hT : u = Fin.last n := Fin.ext (by have := u.isLt; simp; omega)
  have haK:v=Fin.last n:=Fin.ext (by have:=v.isLt; simp; omega)
  subst hT; subst haK
  exact SimpleGraph.Reachable.refl _
lemma Zjz {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
  (hR:a≠b) (hbc:b≠c) (hca:c≠a):
  (ZlJ G a b c).edgeSet.ncard=G.edgeSet.ncard+3:=by
 let emb:Sym2 (Fin n) ↪ Sym2 (Fin (n+1)):= ⟨Sym2.map Fin.castSucc,Sym2.map.injective (Fin.castSucc_injective n)⟩
 let newEdges:Set (Sym2 (Fin (n+1))):= {s(a.castSucc,Fin.last n),s(b.castSucc,Fin.last n),s(c.castSucc,Fin.last n)}
 have hcu:(ZlJ G a b c).edgeSet=(emb '' G.edgeSet) ∪ newEdges:=by
  ext e
  induction e using Sym2.ind with
  | _ u v=>
   simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image, newEdges,
    Set.mem_insert_iff,Set.mem_singleton_iff,emb,Function.Embedding.coeFn_mk]
   constructor
   ·
    intro hz
    by_cases hu:u.val<n<;>by_cases hv:v.val<n
    ·
     left
     refine ⟨s(⟨u.val,hu⟩,⟨v.val,hv⟩),?_,?_⟩
     · simpa [ZlJ,hu,hv] using hz
     · simp [Sym2.map_pair_eq]
    ·
     right
     have haK:v=Fin.last n:=Fin.ext (by have:=v.isLt; simp; omega)
     subst haK
     simp only [ZlJ,hu,Fin.val_last,lt_irrefl,dite_true,dite_false] at hz
     rcases hz with h | h | h
     · left; have:u=a.castSucc:=Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h); rw [this]
     · right; left; have:u=b.castSucc:=Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h); rw [this]
     · right; right; have:u=c.castSucc:=Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h); rw [this]
    ·
     right
     have hT:u=Fin.last n:=Fin.ext (by have:=u.isLt; simp; omega)
     subst hT
     simp only [ZlJ,hv,Fin.val_last,lt_irrefl,dite_true,dite_false] at hz
     rcases hz with h | h | h
     · left; have:v=a.castSucc:=Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h); rw [this,Sym2.eq_swap]
     · right; left; have:v=b.castSucc:=Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h); rw [this,Sym2.eq_swap]
     · right; right; have:v=c.castSucc:=Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h); rw [this,Sym2.eq_swap]
    · simp [ZlJ,hu,hv] at hz
   ·
    rintro (⟨e0, he0, hh⟩ | h | h | h)
    ·
     induction e0 using Sym2.ind with
     | _ x y=>
      simp only [Sym2.map_pair_eq,Sym2.eq_iff] at hh
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa [ZlJ,x.isLt,y.isLt] using he0
      · simpa [ZlJ,x.isLt,y.isLt] using G.symm.symm _ _ he0
    · rw [Sym2.eq_iff] at h; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp [ZlJ,a.isLt]
    · rw [Sym2.eq_iff] at h; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp [ZlJ,b.isLt]
    · rw [Sym2.eq_iff] at h; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp [ZlJ,c.isLt]
 have ham:Disjoint (emb '' G.edgeSet) newEdges:=by
  rw [Set.disjoint_left]
  rintro _ ⟨e0,_,rfl⟩ hnew
  induction e0 using Sym2.ind with
  | _ x y=>
   simp only [emb, Function.Embedding.coeFn_mk, Sym2.map_pair_eq, newEdges,
    Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.eq_iff] at hnew
   rcases hnew with (⟨_,h⟩ | ⟨h,_⟩) | (⟨_,h⟩ | ⟨h,_⟩) | (⟨_,h⟩ | ⟨h,_⟩)
   · exact Fin.castSucc_ne_last y h
   · exact Fin.castSucc_ne_last x h
   · exact Fin.castSucc_ne_last y h
   · exact Fin.castSucc_ne_last x h
   · exact Fin.castSucc_ne_last y h
   · exact Fin.castSucc_ne_last x h
 rw [hcu, Set.ncard_union_eq ham (Set.toFinite _) (Set.toFinite _),
   Set.ncard_image_of_injective _ emb.injective]
 have hbP:newEdges.ncard=3:=by
  have h1:s(a.castSucc,Fin.last n)≠s(b.castSucc,Fin.last n):=by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1,_⟩ | ⟨h1,_⟩
   · exact hR (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last a h1
  have h2:s(a.castSucc,Fin.last n)≠s(c.castSucc,Fin.last n):=by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1,_⟩ | ⟨h1,_⟩
   · exact hca.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last a h1
  have h3:s(b.castSucc,Fin.last n)≠s(c.castSucc,Fin.last n):=by
   intro h; rw [Sym2.eq_iff] at h
   rcases h with ⟨h1,_⟩ | ⟨h1,_⟩
   · exact hbc (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last b h1
  have hbA : (newEdges : Set (Sym2 (Fin (n + 1)))) =
    ({s(a.castSucc, Fin.last n), s(b.castSucc, Fin.last n), s(c.castSucc, Fin.last n)} :
     Finset (Sym2 (Fin (n+1)))):=by
   ext x; simp [newEdges]
  rw [hbA,Set.ncard_coe_finset,Finset.card_insert_of_notMem,Finset.card_pair h3]
  simp [h1,h2]
 rw [hbP]
lemma Zkr {n r : ℕ} (S : PlanarTriState n (r + 1)) :
  ∃ S' : PlanarTriState (n + 1) (r + 3),
   S'.G=ZlJ S.G (S.faces 0).1 (S.faces 0).2.1 (S.faces 0).2.2∧
   S'.faces=ZlK S.faces:=by
 set a:=(S.faces 0).1
 set b:=(S.faces 0).2.1
 set c:=(S.faces 0).2.2
 have has:0<Zno (S.pts a) (S.pts b) (S.pts c):=S.hface_pos 0
 have haI:=S.hface_adj 0
 have hR:a≠b:=S.G.ne_of_adj haI.1
 have hbc:b≠c:=S.G.ne_of_adj haI.2.1
 have hca:c≠a:=S.G.ne_of_adj haI.2.2
 set m:=Zmg (S.pts a) (S.pts b) (S.pts c)
 have hal:m∈ZmO (S.pts a) (S.pts b) (S.pts c):=ZjJ has
 let pts':Fin (n+1) ->EuclideanSpace ℝ (Fin 2):=fun u=>
  if hu:u.val<n then S.pts ⟨u.val,hu⟩ else m
 have hg:∀ u:Fin n,pts' u.castSucc=S.pts u:=fun u=>by
  simp [pts',u.isLt]
 have ho:pts' (Fin.last n)=m:=by simp [pts']
 have hbN:Function.Injective pts':=by
  intro u v hz
  by_cases hu:u.val<n<;>by_cases hv:v.val<n
  · simp only [pts', hu, hv, dite_true] at hz; exact Fin.ext (congrArg (Fin.val:Fin n ->ℕ) (S.pts.injective hz))
  · simp only [pts', hu, hv, dite_true, dite_false] at hz; exact absurd (hz ▸ hal) (S.hface_pt 0 ⟨u.val,hu⟩)
  · simp only [pts', hu, hv, dite_true, dite_false] at hz; exact absurd (hz.symm ▸ hal) (S.hface_pt 0 ⟨v.val,hv⟩)
  · exact Fin.ext (by omega)
 have hcn:openSegment ℝ (S.pts a) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):= Zjp has
 have hcm:openSegment ℝ (S.pts b) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):=by
  have hac:Zmg (S.pts b) (S.pts c) (S.pts a)=m:=by unfold m Zmg; congr 1; abel
  intro x hx
  rw [<- hac] at hx
  have h1:=Zjp (by rw [ZlB]; exact has) hx
  exact ZkY (ZkY h1)
 have hcl:openSegment ℝ (S.pts c) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):=by
  have hai:Zmg (S.pts c) (S.pts a) (S.pts b)=m:=by unfold m Zmg; congr 1; abel
  intro x hx
  rw [<- hai] at hx
  have h1:=Zjp (by rw [Zlk]; exact has) hx
  exact ZkY h1
 have haH:ZmO (S.pts a) (S.pts b) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):= ZkP
 have haG:ZmO (S.pts b) (S.pts c) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):=by
  have hac:Zmg (S.pts b) (S.pts c) (S.pts a)=m:=by unfold m Zmg; congr 1; abel
  intro x hx; rw [<- hac] at hx
  exact ZkY (ZkY (ZkP hx))
 have haF:ZmO (S.pts c) (S.pts a) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):=by
  have hai:Zmg (S.pts c) (S.pts a) (S.pts b)=m:=by unfold m Zmg; congr 1; abel
  intro x hx; rw [<- hai] at hx
  exact ZkY (ZkP hx)
 have hH : ∀ u : Fin n, (u = a ∨ u = b ∨ u = c) ->
   openSegment ℝ (S.pts u) m⊆ZmO (S.pts a) (S.pts b) (S.pts c):=by
  rintro u (rfl | rfl | rfl)
  · exact hcn
  · exact hcm
  · exact hcl
 have haa : ∀ u v : Fin n, (u = a ∨ u = b ∨ u = c) -> (v = a ∨ v = b ∨ v = c) ->
   u≠v ->Disjoint (openSegment ℝ (S.pts u) m) (openSegment ℝ (S.pts v) m):=by
  intro u v hu hv hz
  have hcX:Disjoint (openSegment ℝ (S.pts b) m) (openSegment ℝ (S.pts c) m):=by
   have hac:Zmg (S.pts b) (S.pts c) (S.pts a)=m:=by unfold m Zmg; congr 1; abel
   rw [<- hac]
   exact ZjB _ _ _ (by rw [ZlB]; exact has)
  have hcT:Disjoint (openSegment ℝ (S.pts c) m) (openSegment ℝ (S.pts a) m):=by
   have hai:Zmg (S.pts c) (S.pts a) (S.pts b)=m:=by unfold m Zmg; congr 1; abel
   rw [<- hai]
   exact ZjB _ _ _ (by rw [Zlk]; exact has)
  rcases hu with rfl | rfl | rfl<;>rcases hv with rfl | rfl | rfl
  · exact absurd rfl hz
  · exact ZjB _ _ _ has
  · exact hcT.symm
  · exact (ZjB _ _ _ has).symm
  · exact absurd rfl hz
  · exact hcX
  · exact hcT
  · exact hcX.symm
  · exact absurd rfl hz
 refine ⟨{
  G:=ZlJ S.G a b c
  pts:=⟨pts',hbN⟩
  faces:=ZlK S.faces
  h3c:=Zjy hR hbc hca S.h3c
  hplane_v:=fun u v w hz=>by
   by_cases hu:u.val<n<;>by_cases hv:v.val<n
   ·
    simp only [ZlJ, hu, hv, dite_true] at hz
    by_cases hw:w.val<n
    · simpa [pts',hu,hv,hw] using S.hplane_v ⟨u.val,hu⟩ ⟨v.val,hv⟩ ⟨w.val,hw⟩ hz
    · intro hJ; have ham:=S.hface_edge 0 ⟨u.val,hu⟩ ⟨v.val,hv⟩ hz; rw [Set.disjoint_left] at ham; exact ham (by simpa [pts',hu,hv,hw] using hJ) hal
   ·
    simp only [ZlJ, hu, hv, dite_true, dite_false] at hz
    have hN:=hH ⟨u.val,hu⟩ hz
    by_cases hw:w.val<n
    ·
     intro hJ
     have hby:S.pts ⟨w.val,hw⟩∈ZmO (S.pts a) (S.pts b) (S.pts c):= hN (by simpa [pts',hu,hv,hw] using hJ)
     exact S.hface_pt 0 ⟨w.val,hw⟩ hby
    ·
     intro hJ
     have hO:m∉openSegment ℝ (S.pts ⟨u.val,hu⟩) m:=by
      intro hm'
      rcases hm' with ⟨s,t,hs,ht,hst,haf⟩
      have:s • (S.pts ⟨u.val,hu⟩ - m)=0:=by
       have h1:s • S.pts ⟨u.val,hu⟩+t • m=(s+t) • m:=by rw [hst,one_smul]; exact haf
       rw [add_smul] at h1
       have h2:s • S.pts ⟨u.val,hu⟩=s • m:=add_right_cancel h1
       rw [smul_sub,h2,sub_self]
      have hh:S.pts ⟨u.val,hu⟩=m:=sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (ne_of_gt hs))
      exact S.hface_pt 0 ⟨u.val,hu⟩ (hh ▸ hal)
     exact hO (by simpa [pts',hu,hv,hw] using hJ)
   ·
    simp only [ZlJ, hu, hv, dite_true, dite_false] at hz
    have hN:=hH ⟨v.val,hv⟩ hz
    by_cases hw:w.val<n
    ·
     intro hJ
     rw [openSegment_symm] at hJ
     have hby:S.pts ⟨w.val,hw⟩∈ZmO (S.pts a) (S.pts b) (S.pts c):= hN (by simpa [pts',hu,hv,hw] using hJ)
     exact S.hface_pt 0 ⟨w.val,hw⟩ hby
    ·
     intro hJ
     rw [openSegment_symm] at hJ
     have hO:m∉openSegment ℝ (S.pts ⟨v.val,hv⟩) m:=by
      intro hm'
      rcases hm' with ⟨s,t,hs,ht,hst,haf⟩
      have:s • (S.pts ⟨v.val,hv⟩ - m)=0:=by
       have h1:s • S.pts ⟨v.val,hv⟩+t • m=(s+t) • m:=by rw [hst,one_smul]; exact haf
       rw [add_smul] at h1
       have h2:s • S.pts ⟨v.val,hv⟩=s • m:=add_right_cancel h1
       rw [smul_sub,h2,sub_self]
      have hh:S.pts ⟨v.val,hv⟩=m:=sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (ne_of_gt hs))
      exact S.hface_pt 0 ⟨v.val,hv⟩ (hh ▸ hal)
     exact hO (by simpa [pts',hu,hv,hw] using hJ)
   · simp [ZlJ,hu,hv] at hz
  hplane_e:=fun u1 v1 u2 v2 h1 h2 hO=>by
   dsimp only [Function.Embedding.coeFn_mk]
   by_cases hD : u1.val < n <;> by_cases hC : v1.val < n <;>
    by_cases hM:u2.val<n<;>by_cases hL:v2.val<n
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true] at h1 h2
    simpa [pts', hD, hC, hM, hL] using
     S.hplane_e ⟨u1.val,hD⟩ ⟨v1.val,hC⟩ ⟨u2.val,hM⟩ ⟨v2.val,hL⟩ h1 h2 (by
      rintro (⟨h_a,h_b⟩ | ⟨h_a,h_b⟩)
      · exact hO (Or.inl ⟨Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h_a),Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h_b)⟩)
      · exact hO (Or.inr ⟨Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h_a),Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h_b)⟩))
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    simpa [pts', hD, hC, hM, hL] using
     (S.hface_edge 0 ⟨u1.val,hD⟩ ⟨v1.val,hC⟩ h1).mono_right (hH ⟨u2.val,hM⟩ h2)
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    rw [openSegment_symm (𝕜:=ℝ) (x:=pts' u2)]
    simpa [pts', hD, hC, hM, hL] using
     (S.hface_edge 0 ⟨u1.val,hD⟩ ⟨v1.val,hC⟩ h1).mono_right (hH ⟨v2.val,hL⟩ h2)
   · simp [ZlJ,hM,hL] at h2
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    simpa [pts', hD, hC, hM, hL] using
     ((S.hface_edge 0 ⟨u2.val,hM⟩ ⟨v2.val,hL⟩ h2).mono_right (hH ⟨u1.val,hD⟩ h1)).symm
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    have haJ:(⟨u1.val,hD⟩:Fin n)≠⟨u2.val,hM⟩:=by intro hh; apply hO; left; exact ⟨Fin.ext (congrArg (Fin.val:Fin n ->ℕ) hh),Fin.ext (by omega)⟩
    simpa [pts',hD,hC,hM,hL] using haa ⟨u1.val,hD⟩ ⟨u2.val,hM⟩ h1 h2 haJ
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    have haJ:(⟨u1.val,hD⟩:Fin n)≠⟨v2.val,hL⟩:=by intro hh; apply hO; right; exact ⟨Fin.ext (congrArg (Fin.val:Fin n ->ℕ) hh),Fin.ext (by omega)⟩
    rw [openSegment_symm (𝕜:=ℝ) (x:=pts' u2)]
    simpa [pts',hD,hC,hM,hL] using haa ⟨u1.val,hD⟩ ⟨v2.val,hL⟩ h1 h2 haJ
   · simp [ZlJ,hM,hL] at h2
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    rw [openSegment_symm (𝕜:=ℝ) (x:=pts' u1)]
    simpa [pts', hD, hC, hM, hL] using
     ((S.hface_edge 0 ⟨u2.val,hM⟩ ⟨v2.val,hL⟩ h2).mono_right (hH ⟨v1.val,hC⟩ h1)).symm
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    have haJ:(⟨v1.val,hC⟩:Fin n)≠⟨u2.val,hM⟩:=by intro hh; apply hO; right; exact ⟨Fin.ext (by omega),Fin.ext (congrArg (Fin.val:Fin n ->ℕ) hh)⟩
    rw [openSegment_symm (𝕜:=ℝ) (x:=pts' u1)]
    simpa [pts',hD,hC,hM,hL] using haa ⟨v1.val,hC⟩ ⟨u2.val,hM⟩ h1 h2 haJ
   ·
    simp only [ZlJ, hD, hC, hM, hL, dite_true, dite_false] at h1 h2
    have haJ:(⟨v1.val,hC⟩:Fin n)≠⟨v2.val,hL⟩:=by intro hh; apply hO; left; exact ⟨Fin.ext (by omega),Fin.ext (congrArg (Fin.val:Fin n ->ℕ) hh)⟩
    rw [openSegment_symm (𝕜:=ℝ) (x:=pts' u1),openSegment_symm (𝕜:=ℝ) (x:=pts' u2)]
    simpa [pts',hD,hC,hM,hL] using haa ⟨v1.val,hC⟩ ⟨v2.val,hL⟩ h1 h2 haJ
   · simp [ZlJ,hM,hL] at h2
   · simp [ZlJ,hD,hC] at h1
   · simp [ZlJ,hD,hC] at h1
   · simp [ZlJ,hD,hC] at h1
   · simp [ZlJ,hD,hC] at h1
  hedges:=by rw [Zjz hR hbc hca,S.hedges]; have:=S.h3c.1; omega
  hface_pos:=fun i=>by
   dsimp only [ZlK]
   split_ifs with h0 h1 h2
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact hal.1
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact hal.2.1
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact hal.2.2
   · simp only [Function.Embedding.coeFn_mk, hg]; exact S.hface_pos ⟨i.val - 2,by omega⟩
  hface_adj:=fun i=>by
   dsimp only [ZlK]
   split_ifs with h0 h1 h2
   · refine ⟨?_,?_,?_⟩<;>simp [ZlJ,a,b,c,haI.1]
   · refine ⟨?_,?_,?_⟩<;>simp [ZlJ,a,b,c,haI.2.1]
   · refine ⟨?_,?_,?_⟩<;>simp [ZlJ,a,b,c,haI.2.2]
   ·
    have hfa := S.hface_adj ⟨i.val - 2, by omega⟩
    refine ⟨?_,?_,?_⟩<;>simp [ZlJ,hfa.1,hfa.2.1,hfa.2.2]
  hface_pt:=fun i v hv=>by
   dsimp only [ZlK] at hv
   split_ifs at hv with h0 h1 h2
   ·
    simp only [Function.Embedding.coeFn_mk, hg, ho] at hv
    by_cases hvn:v.val<n
    · simp only [pts', hvn, dite_true] at hv; exact S.hface_pt 0 ⟨v.val,hvn⟩ (haH hv)
    · simp only [pts', hvn, dite_false] at hv; have:=hv.2.1; rw [ZkC] at this; linarith
   ·
    simp only [Function.Embedding.coeFn_mk, hg, ho] at hv
    by_cases hvn:v.val<n
    · simp only [pts', hvn, dite_true] at hv; exact S.hface_pt 0 ⟨v.val,hvn⟩ (haG hv)
    · simp only [pts', hvn, dite_false] at hv; have:=hv.2.1; rw [ZkC] at this; linarith
   ·
    simp only [Function.Embedding.coeFn_mk, hg, ho] at hv
    by_cases hvn:v.val<n
    · simp only [pts', hvn, dite_true] at hv; exact S.hface_pt 0 ⟨v.val,hvn⟩ (haF hv)
    · simp only [pts', hvn, dite_false] at hv; have:=hv.2.1; rw [ZkC] at this; linarith
   ·
    simp only [Function.Embedding.coeFn_mk, hg] at hv
    by_cases hvn:v.val<n
    · simp only [pts', hvn, dite_true] at hv; exact S.hface_pt ⟨i.val - 2,by omega⟩ ⟨v.val,hvn⟩ hv
    ·
     simp only [pts', hvn, dite_false] at hv
     have ham:=S.hface_disj 0 ⟨i.val - 2,by omega⟩ (by intro hh; have:=congrArg Fin.val hh; dsimp at this; omega)
     exact Set.disjoint_left.mp ham hal hv
  hface_edge:=fun i u v hz=>by
   have hP : ∀ (w : Fin n), (w = a ∨ w = b ∨ w = c) ->
     Disjoint (openSegment ℝ (S.pts w) m) (ZmO (S.pts a) (S.pts b) m)∧
     Disjoint (openSegment ℝ (S.pts w) m) (ZmO (S.pts b) (S.pts c) m)∧
     Disjoint (openSegment ℝ (S.pts w) m) (ZmO (S.pts c) (S.pts a) m):=by
    have hac:Zmg (S.pts b) (S.pts c) (S.pts a)=m:=by unfold m Zmg; congr 1; abel
    have hai:Zmg (S.pts c) (S.pts a) (S.pts b)=m:=by unfold m Zmg; congr 1; abel
    have hc3:=Zjs (S.pts a) (S.pts b) (S.pts c)
    have hcZ:=Zjr (S.pts a) (S.pts b) (S.pts c)
    have hcY:Disjoint (openSegment ℝ (S.pts a) m) (ZmO (S.pts c) (S.pts a) m):=by rw [Set.disjoint_left]; intro x hB hA; have h0:=ZjO hB; have h1:=hA.2.1; linarith
    have hcW:Disjoint (openSegment ℝ (S.pts b) m) (ZmO (S.pts a) (S.pts b) m):=by rw [Set.disjoint_left]; intro x hB hA; have h0:=ZjO hB; have h1:=hA.2.1; linarith
    have hcV:Disjoint (openSegment ℝ (S.pts b) m) (ZmO (S.pts b) (S.pts c) m):=by rw [<- hac]; exact Zjs (S.pts b) (S.pts c) (S.pts a)
    have hcU:Disjoint (openSegment ℝ (S.pts b) m) (ZmO (S.pts c) (S.pts a) m):=by rw [<- hac]; exact Zjr (S.pts b) (S.pts c) (S.pts a)
    have hcS:Disjoint (openSegment ℝ (S.pts c) m) (ZmO (S.pts a) (S.pts b) m):=by rw [<- hai]; exact Zjr (S.pts c) (S.pts a) (S.pts b)
    have hcQ:Disjoint (openSegment ℝ (S.pts c) m) (ZmO (S.pts b) (S.pts c) m):=by rw [Set.disjoint_left]; intro x hB hA; have h0:=ZjO hB; have h1:=hA.2.1; linarith
    have hcP:Disjoint (openSegment ℝ (S.pts c) m) (ZmO (S.pts c) (S.pts a) m):=by rw [<- hai]; exact Zjs (S.pts c) (S.pts a) (S.pts b)
    rintro w (rfl | rfl | rfl)
    · exact ⟨hc3,hcZ,hcY⟩
    · exact ⟨hcW,hcV,hcU⟩
    · exact ⟨hcS,hcQ,hcP⟩
   dsimp only [ZlK]
   split_ifs with h0 h1 h2
   ·
    simp only [Function.Embedding.coeFn_mk, hg, ho]
    by_cases hu:u.val<n<;>by_cases hv:v.val<n
    · simp only [ZlJ, hu, hv, dite_true] at hz; simpa [pts',hu,hv] using (S.hface_edge 0 ⟨u.val,hu⟩ ⟨v.val,hv⟩ hz).mono_right haH
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; simpa [pts',hu,hv] using (hP ⟨u.val,hu⟩ hz).1
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; rw [openSegment_symm]; simpa [pts',hu,hv] using (hP ⟨v.val,hv⟩ hz).1
    · simp [ZlJ,hu,hv] at hz
   ·
    simp only [Function.Embedding.coeFn_mk, hg, ho]
    by_cases hu:u.val<n<;>by_cases hv:v.val<n
    · simp only [ZlJ, hu, hv, dite_true] at hz; simpa [pts',hu,hv] using (S.hface_edge 0 ⟨u.val,hu⟩ ⟨v.val,hv⟩ hz).mono_right haG
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; simpa [pts',hu,hv] using (hP ⟨u.val,hu⟩ hz).2.1
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; rw [openSegment_symm]; simpa [pts',hu,hv] using (hP ⟨v.val,hv⟩ hz).2.1
    · simp [ZlJ,hu,hv] at hz
   ·
    simp only [Function.Embedding.coeFn_mk, hg, ho]
    by_cases hu:u.val<n<;>by_cases hv:v.val<n
    · simp only [ZlJ, hu, hv, dite_true] at hz; simpa [pts',hu,hv] using (S.hface_edge 0 ⟨u.val,hu⟩ ⟨v.val,hv⟩ hz).mono_right haF
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; simpa [pts',hu,hv] using (hP ⟨u.val,hu⟩ hz).2.2
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; rw [openSegment_symm]; simpa [pts',hu,hv] using (hP ⟨v.val,hv⟩ hz).2.2
    · simp [ZlJ,hu,hv] at hz
   ·
    simp only [Function.Embedding.coeFn_mk, hg]
    have hcB:(0:Fin (r+1))≠⟨i.val - 2,by omega⟩:=by intro hh; have:=congrArg Fin.val hh; dsimp at this; omega
    by_cases hu:u.val<n<;>by_cases hv:v.val<n
    · simp only [ZlJ, hu, hv, dite_true] at hz; simpa [pts',hu,hv] using S.hface_edge ⟨i.val - 2,by omega⟩ ⟨u.val,hu⟩ ⟨v.val,hv⟩ hz
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; simpa [pts',hu,hv] using (S.hface_disj 0 ⟨i.val - 2,by omega⟩ hcB).mono_left (hH ⟨u.val,hu⟩ hz)
    · simp only [ZlJ, hu, hv, dite_true, dite_false] at hz; rw [openSegment_symm]; simpa [pts',hu,hv] using (S.hface_disj 0 ⟨i.val - 2,by omega⟩ hcB).mono_left (hH ⟨v.val,hv⟩ hz)
    · simp [ZlJ,hu,hv] at hz
  hface_disj:=fun i j hZ=>by
   have hac:Zmg (S.pts b) (S.pts c) (S.pts a)=m:=by unfold m Zmg; congr 1; abel
   have hai:Zmg (S.pts c) (S.pts a) (S.pts b)=m:=by unfold m Zmg; congr 1; abel
   have hbk:Disjoint (ZmO (S.pts a) (S.pts b) m) (ZmO (S.pts b) (S.pts c) m):= Zky _ _ _
   have hbj:Disjoint (ZmO (S.pts b) (S.pts c) m) (ZmO (S.pts c) (S.pts a) m):=by rw [<- hac]; exact Zky _ _ _
   have hbi:Disjoint (ZmO (S.pts c) (S.pts a) m) (ZmO (S.pts a) (S.pts b) m):=by rw [<- hai]; exact Zky _ _ _
   dsimp only [ZlK]
   split_ifs with hi0 hi1 hi2 hj0 hj1 hj2
   · exact absurd (Fin.ext (by omega)) hZ
   · simp only [Function.Embedding.coeFn_mk,hg,ho]; exact hbk
   · simp only [Function.Embedding.coeFn_mk,hg,ho]; exact hbi.symm
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact (S.hface_disj 0 ⟨j.val - 2,by omega⟩ (by intro h; have:=congrArg Fin.val h; dsimp at this; omega)).mono_left haH
   · simp only [Function.Embedding.coeFn_mk,hg,ho]; exact hbk.symm
   · exact absurd (Fin.ext (by omega)) hZ
   · simp only [Function.Embedding.coeFn_mk,hg,ho]; exact hbj
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact (S.hface_disj 0 ⟨j.val - 2,by omega⟩ (by intro h; have:=congrArg Fin.val h; dsimp at this; omega)).mono_left haG
   · simp only [Function.Embedding.coeFn_mk,hg,ho]; exact hbi
   · simp only [Function.Embedding.coeFn_mk,hg,ho]; exact hbj.symm
   · exact absurd (Fin.ext (by omega)) hZ
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact (S.hface_disj 0 ⟨j.val - 2,by omega⟩ (by intro h; have:=congrArg Fin.val h; dsimp at this; omega)).mono_left haF
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact (S.hface_disj ⟨i.val - 2,by omega⟩ 0 (by intro h; have:=congrArg Fin.val h; dsimp at this; omega)).mono_right haH
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact (S.hface_disj ⟨i.val - 2,by omega⟩ 0 (by intro h; have:=congrArg Fin.val h; dsimp at this; omega)).mono_right haG
   · simp only [Function.Embedding.coeFn_mk, hg, ho]; exact (S.hface_disj ⟨i.val - 2,by omega⟩ 0 (by intro h; have:=congrArg Fin.val h; dsimp at this; omega)).mono_right haF
   ·
    simp only [Function.Embedding.coeFn_mk, hg]
    exact S.hface_disj ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
     (by intro h; have:=congrArg Fin.val h; dsimp at this; exact hZ (Fin.ext (by omega)))
 },rfl,rfl⟩
lemma Zlt {n r : ℕ} (S : PlanarTriState n (r + 1)) :
  ∃ S':PlanarTriState n r,S'.G=S.G∧S'.faces=fun i=>S.faces i.succ:=
 ⟨{
  G:=S.G
  pts:=S.pts
  faces:=fun i=>S.faces i.succ
  h3c:=S.h3c
  hplane_v:=S.hplane_v
  hplane_e:=S.hplane_e
  hedges:=S.hedges
  hface_pos:=fun i=>S.hface_pos i.succ
  hface_adj:=fun i=>S.hface_adj i.succ
  hface_pt:=fun i=>S.hface_pt i.succ
  hface_edge:=fun i=>S.hface_edge i.succ
  hface_disj:=fun i j hZ=>S.hface_disj i.succ j.succ (fun h=>hZ (Fin.succ_injective _ h))
 },rfl,rfl⟩
lemma ZkN {n r s : ℕ} (S : PlanarTriState n r) (F : TForest r s) :
  ThreeConnected (Zmw S.G S.faces F)∧
  HasPlaneDrawing (Zmw S.G S.faces F)∧
  (Zmw S.G S.faces F).edgeSet.ncard=3*(n+s) - 6:=by
 induction F generalizing n with
 | nil=> exact ⟨S.h3c,⟨S.pts,S.hplane_v,S.hplane_e⟩,S.hedges⟩
 | Ks t ih=>
  obtain ⟨S',hG,hF⟩:=Zlt S
  simpa [Zmw,hG,hF] using ih S'
 | Kt t ih=>
  obtain ⟨S',hG,hF⟩:=Zkr S
  have hih:=ih S'
  rw [hG,hF] at hih
  dsimp only [Zmw]
  refine ⟨Zkc (ZlM (Nat.succ_add n _) _) hih.1,
   ZjY (ZlM (Nat.succ_add n _) _) hih.2.1,?_⟩
  rw [Zki (ZlM (Nat.succ_add n _) _),hih.2.2]
  omega
open Classical in
noncomputable def ZmD {n:ℕ} (G:SimpleGraph (Fin n)) (S:Finset (Fin n)):Finset (Fin n):= S.filter fun v=>4<=(S.filter (G.Adj v)).card
open Classical in
noncomputable def Znt {n:ℕ} (G:SimpleGraph (Fin n)):Finset (Fin n):= (ZmD G)^[n] Finset.univ
open Classical in
lemma ZkO {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
  ZmD G S⊆S:=
 Finset.filter_subset _ _
open Classical in
lemma Zll {n : ℕ} (G : SimpleGraph (Fin n)) {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
  ZmD G S₁⊆ZmD G S₂:=by
 intro v hv
 simp only [ZmD,Finset.mem_filter] at hv ⊢
 refine ⟨h hv.1,le_trans hv.2 (Finset.card_le_card ?_)⟩
 intro w hw
 simp only [Finset.mem_filter] at hw ⊢
 exact ⟨h hw.1,hw.2⟩
open Classical in
lemma Zko {n : ℕ} (G : SimpleGraph (Fin n)) {k₁ k₂ : ℕ} (h : k₁ <= k₂) :
  (ZmD G)^[k₂] Finset.univ⊆(ZmD G)^[k₁] Finset.univ:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
 clear h
 induction d with
 | zero=>simp
 | succ d ih=>
  rw [show k₁+(d+1)=(k₁+d)+1 by omega,Function.iterate_succ_apply']
  exact (ZkO G _).trans ih
open Classical in
lemma Zlz {m k : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin k)}
  (φ:G₁ ≃g G₂) (S:Finset (Fin m)):
  (ZmD G₁ S).map φ.toEquiv.toEmbedding=ZmD G₂ (S.map φ.toEquiv.toEmbedding):=by
 ext y
 simp only [ZmD,Finset.mem_map,Finset.mem_filter,Equiv.coe_toEmbedding]
 constructor
 ·
  rintro ⟨x, ⟨hxS, hbh⟩, rfl⟩
  refine ⟨⟨x,hxS,rfl⟩,?_⟩
  have hnb : (S.filter (G₁.Adj x)).map φ.toEquiv.toEmbedding =
    (S.map φ.toEquiv.toEmbedding).filter (G₂.Adj (φ.toEquiv x)):=by
   ext z
   simp only [Finset.mem_map,Finset.mem_filter,Equiv.coe_toEmbedding]
   constructor
   · rintro ⟨w, ⟨hwS, hxw⟩, rfl⟩; exact ⟨⟨w,hwS,rfl⟩,φ.map_rel_iff.mpr hxw⟩
   · rintro ⟨⟨w, hwS, rfl⟩, hxw⟩; exact ⟨w,⟨hwS,φ.map_rel_iff.mp hxw⟩,rfl⟩
  rw [<- hnb,Finset.card_map]
  exact hbh
 ·
  rintro ⟨⟨x, hxS, rfl⟩, hbh⟩
  refine ⟨x,⟨hxS,?_⟩,rfl⟩
  have hnb : (S.filter (G₁.Adj x)).map φ.toEquiv.toEmbedding =
    (S.map φ.toEquiv.toEmbedding).filter (G₂.Adj (φ.toEquiv x)):=by
   ext z
   simp only [Finset.mem_map,Finset.mem_filter,Equiv.coe_toEmbedding]
   constructor
   · rintro ⟨w, ⟨hwS, hxw⟩, rfl⟩; exact ⟨⟨w,hwS,rfl⟩,φ.map_rel_iff.mpr hxw⟩
   · rintro ⟨⟨w, hwS, rfl⟩, hxw⟩; exact ⟨w,⟨hwS,φ.map_rel_iff.mp hxw⟩,rfl⟩
  rw [<- hnb,Finset.card_map] at hbh
  exact hbh
open Classical in
lemma ZmH {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) :
  (Znt G₁).map φ.toEquiv.toEmbedding=Znt G₂:=by
 unfold Znt
 suffices ∀ k, ((ZmD G₁)^[k] Finset.univ).map φ.toEquiv.toEmbedding =
   (ZmD G₂)^[k] Finset.univ from this n
 intro k
 induction k with
 | zero=>
  ext y; simp only [Function.iterate_zero, id_eq, Finset.mem_map, Finset.mem_univ,
   Equiv.coe_toEmbedding,true_and,iff_true]
  exact ⟨φ.symm y,φ.apply_symm_apply y⟩
 | succ k ih=> rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Zlz φ,ih]
open Classical in
lemma Zkh {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) :
  (Znt G₁).card=(Znt G₂).card:=by
 rw [<- ZmH φ,Finset.card_map]
open Classical in
noncomputable def ZkW {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂) :
  G₁.induce (Znt G₁:Set (Fin n)) ≃g G₂.induce (Znt G₂:Set (Fin n)) where
 toEquiv:=
  {toFun:=fun x=>⟨φ x.1,by
    have h:=ZmH φ
    rw [<- h]
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1,Finset.mem_coe.mp x.2,rfl⟩)⟩
   invFun:=fun y=>⟨φ.symm y.1,by
    have h:=ZmH φ.symm
    have hy:y.1∈Znt G₂:=Finset.mem_coe.mp y.2
    have hJ:φ.symm y.1∈(Znt G₂).map φ.symm.toEquiv.toEmbedding:= Finset.mem_map.mpr ⟨y.1,hy,rfl⟩
    rw [h] at hJ
    exact Finset.mem_coe.mpr hJ⟩
   left_inv:=fun x=>Subtype.ext (φ.symm_apply_apply x.1)
   right_inv:=fun y=>Subtype.ext (φ.apply_symm_apply y.1)}
 map_rel_iff':=by intro x y; exact φ.map_rel_iff
lemma Zkd {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s) (u v:Fin n):
  (Zmw G faces F).Adj
   (Fin.castLE (Nat.le_add_right n s) u) (Fin.castLE (Nat.le_add_right n s) v)↔G.Adj u v:=by
 induction F generalizing n with
 | nil=>rfl
 | Ks t ih=>exact ih G (fun i=>faces i.succ) u v
 | Kt t ih=>
  rename_i r' s'
  dsimp only [Zmw,Zmx]
  have h1 := ih (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
   (ZlK faces) u.castSucc v.castSucc
  have hu : (Fin.castLE (Nat.le_add_right n (s' + 1)) u).cast (Nat.succ_add n s').symm =
    Fin.castLE (Nat.le_add_right (n+1) s') u.castSucc:=Fin.ext rfl
  have hv : (Fin.castLE (Nat.le_add_right n (s' + 1)) v).cast (Nat.succ_add n s').symm =
    Fin.castLE (Nat.le_add_right (n+1) s') v.castSucc:=Fin.ext rfl
  rw [hu,hv,h1]
  simp [ZlJ,u.isLt,v.isLt]
open Classical in
lemma ZjT {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s)
  (w:Fin (n+s)) (hw:n<=w.val):
  (Finset.univ.filter fun u:Fin (n+s)=> u.val<w.val∧(Zmw G faces F).Adj w u).card<=3:=by
 induction F generalizing n with
 | nil=>omega
 | Ks t ih=>exact ih G (fun i=>faces i.succ) w hw
 | Kt t ih=>
  rename_i r' s'
  by_cases hwn:w.val=n
  ·
   have hN:(Finset.univ.filter fun u:Fin (n+(s'+1))=>
     u.val<w.val∧(Zmw G faces (.Kt t)).Adj w u)⊆
     {Fin.castLE (Nat.le_add_right n (s' + 1)) (faces 0).1,
      Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.1,
      Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.2}:=by
    intro u hu
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
    have hax:u.val<n:=by omega
    have hI:=hu.2
    dsimp only [Zmw,Zmx] at hI
    have haw : w.cast (Nat.succ_add n s').symm =
       Fin.castLE (Nat.le_add_right (n+1) s') (Fin.last n):=Fin.ext (by simp [hwn])
    have hT : u.cast (Nat.succ_add n s').symm =
       Fin.castLE (Nat.le_add_right (n+1) s') (⟨u.val,hax⟩:Fin n).castSucc:=Fin.ext rfl
    rw [haw,hT,Zkd] at hI
    simp only [ZlJ, Fin.val_last, lt_irrefl, Fin.val_castSucc, hax,
     dite_false,dite_true] at hI
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases hI with h | h | h
    · left; exact Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h)
    · right; left; exact Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h)
    · right; right; exact Fin.ext (congrArg (Fin.val:Fin n ->ℕ) h)
   refine le_trans (Finset.card_le_card hN) ?_
   exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
  ·
   have hw1 : n + 1 <= w.val := by omega
   let w':Fin ((n+1)+s'):=w.cast (Nat.succ_add n s').symm
   have hih := ih (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
    (ZlK faces) w' (by simpa [w'] using hw1)
   have hb3 :
     (Finset.univ.filter fun u:Fin (n+(s'+1))=> u.val<w.val∧(Zmw G faces (.Kt t)).Adj w u).card=
     (Finset.univ.filter fun u:Fin ((n+1)+s')=>
       u.val < w'.val ∧ (Zmw (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
        (ZlK faces) t).Adj w' u).card:=by
    refine Finset.card_bij (fun u _=>u.cast (Nat.succ_add n s').symm) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢; exact ⟨hu.1,hu.2⟩
    · intro u₁ _ u₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    ·
     intro u hu
     simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
     refine ⟨u.cast (Nat.succ_add n s'),?_,by ext; simp⟩
     simp only [Finset.mem_filter,Finset.mem_univ,true_and]
     exact ⟨hu.1,by simpa [Zmw,Zmx,w'] using hu.2⟩
   rw [hb3]; exact hih
open Classical in
lemma ZjM {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s):
  ∀ k ≤ s, ∀ w : Fin (n + s), n + s - k <= w.val ->
   w∉(ZmD (Zmw G faces F))^[k] Finset.univ:=by
 intro k hk
 induction k with
 | zero=>intro w hw; omega
 | succ k ih=>
  intro w hw
  rw [Function.iterate_succ_apply']
  intro hJ
  simp only [ZmD,Finset.mem_filter] at hJ
  have hN : (((ZmD (Zmw G faces F))^[k] Finset.univ).filter
    ((Zmw G faces F).Adj w))⊆
    (Finset.univ.filter fun u:Fin (n+s)=> u.val<w.val∧(Zmw G faces F).Adj w u):=by
   intro u hu
   simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
   refine ⟨?_,hu.2⟩
   by_contra hge
   push_neg at hge
   by_cases hh:u=w
   · subst hh; exact (Zmw G faces F).loopless.irrefl _ hu.2
   ·
    have hgt:w.val<u.val:=by
     have:u.val≠w.val:=fun h=>hh (Fin.ext h)
     omega
    exact ih (by omega) u (by omega) hu.1
  have hle:=le_trans hJ.2 (Finset.card_le_card hN)
  have hbh:=ZjT G faces F w (by omega)
  omega
open Classical in
lemma ZjI {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s)
  (hao:∀ v:Fin n,4<=G.degree v):
  Znt (Zmw G faces F)=Finset.univ.filter (fun w:Fin (n+s)=>w.val<n):=by
 apply Finset.Subset.antisymm
 · intro w hw; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; by_contra hge; have hN:=Zko (Zmw G faces F) (Nat.le_add_left s n) hw; exact ZjM G faces F s le_rfl w (by omega) hN
 ·
  suffices ∀ k, Finset.univ.filter (fun w : Fin (n + s) => w.val < n) ⊆
    (ZmD (Zmw G faces F))^[k] Finset.univ from this (n+s)
  intro k
  induction k with
  | zero=>intro w _; exact Finset.mem_univ w
  | succ k ih=>
   intro w hw
   rw [Function.iterate_succ_apply']
   simp only [ZmD,Finset.mem_filter]
   refine ⟨ih hw,?_⟩
   simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hw
   let v:Fin n:=⟨w.val,hw⟩
   have hb2 : G.degree v <=
     (((ZmD (Zmw G faces F))^[k] Finset.univ).filter
      ((Zmw G faces F).Adj w)).card:=by
    rw [SimpleGraph.degree]
    have hbW : (G.neighborFinset v).map (Fin.castLEEmb (Nat.le_add_right n s)) ⊆
      ((ZmD (Zmw G faces F))^[k] Finset.univ).filter
       ((Zmw G faces F).Adj w):=by
     intro x hx
     simp only [Finset.mem_map,SimpleGraph.mem_neighborFinset,Fin.castLEEmb_apply] at hx
     rcases hx with ⟨u,hvu,rfl⟩
     simp only [Finset.mem_filter]
     refine ⟨ih (by simp [u.isLt]),?_⟩
     have haw:w=Fin.castLE (Nat.le_add_right n s) v:=Fin.ext rfl
     rw [haw,Zkd]
     exact hvu
    simpa [Finset.card_map] using Finset.card_le_card hbW
   exact le_trans (hao v) hb2
open Classical in
lemma ZjH {s : ℕ} (F : TForest 3 s) :
  Znt (Zmw (ZlL Znl (Zkx Zne)) Znn F)=∅:=by
 let G0:=ZlL Znl (Zkx Zne)
 let Gs:=Zmw G0 Znn F
 have hbJ : (ZmD Gs)^[s] Finset.univ ⊆
   Finset.univ.filter (fun w:Fin (4+s)=>w.val<4):=by
  intro w hw
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_contra hge
  exact ZjM G0 Znn F s le_rfl w (by omega) hw
 have hbL:(ZmD Gs)^[s+1] Finset.univ=∅:=by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [Function.iterate_succ_apply'] at hw
  simp only [ZmD,Finset.mem_filter] at hw
  have hw4:w.val<4:=by have:=hbJ hw.1; simpa using this
  have hco : (((ZmD Gs)^[s] Finset.univ).filter (Gs.Adj w)) ⊆
    (Finset.univ.filter (fun u:Fin (4+s)=>u.val<4)).erase w:=by
   intro u hu
   simp only [Finset.mem_filter] at hu
   rw [Finset.mem_erase]
   refine ⟨fun h=>Gs.loopless.irrefl w (h ▸ hu.2),hbJ hu.1⟩
  have hbB:(Finset.univ.filter (fun u:Fin (4+s)=>u.val<4)).card=4:=by
   have hdL : (Finset.univ : Finset (Fin 4)).map (Fin.castLEEmb (Nat.le_add_right 4 s)) =
     Finset.univ.filter (fun u:Fin (4+s)=>u.val<4):=by
    ext u; simp only [Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and,
     Finset.mem_filter]
    exact ⟨fun ⟨x,hx⟩=>hx ▸ x.isLt,fun hu=>⟨⟨u.val,hu⟩,Fin.ext rfl⟩⟩
   rw [<- hdL,Finset.card_map,Finset.card_fin]
  have her:((Finset.univ.filter (fun u:Fin (4+s)=>u.val<4)).erase w).card=3:=by rw [Finset.card_erase_of_mem (by simp [hw4]),hbB]
  have:=le_trans hw.2 (Finset.card_le_card hco)
  omega
 rw [Finset.eq_empty_iff_forall_notMem]
 intro w hw
 have h1:=Zko Gs (show s+1<=4+s by omega) hw
 rw [hbL] at h1
 exact Finset.notMem_empty w h1
open Classical in
noncomputable def ZjF {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s)
  (hao:∀ v:Fin n,4<=G.degree v):
  G ≃g (Zmw G faces F).induce (Znt (Zmw G faces F):Set (Fin (n+s))) where
 toEquiv:=
  {toFun:=fun u=>⟨Fin.castLE (Nat.le_add_right n s) u,by
    rw [ZjI G faces F hao]
    exact Finset.mem_coe.mpr (by simp [u.isLt])⟩
   invFun:=fun x=>⟨x.1.val,by
    have hx:x.1∈Finset.univ.filter (fun w:Fin (n+s)=>w.val<n):= (ZjI G faces F hao) ▸ Finset.mem_coe.mp x.2
    simpa using hx⟩
   left_inv:=fun u=>Fin.ext rfl
   right_inv:=fun x=>Subtype.ext (Fin.ext rfl)}
 map_rel_iff':=by intro u v; exact Zkd G faces F u v
def Zlv {n r:ℕ} (faces:Fin r ->Fin n×Fin n×Fin n):Prop:=
 (∀ i,(faces i).1≠(faces i).2.1∧(faces i).2.1≠(faces i).2.2∧(faces i).2.2≠(faces i).1)∧
 ∀ i j, i ≠ j ->
  ({(faces i).1,(faces i).2.1,(faces i).2.2}:Finset (Fin n))≠
  {(faces j).1,(faces j).2.1,(faces j).2.2}
lemma Zjw {n r : ℕ} (S : PlanarTriState n r) :
  Zlv S.faces:=by
 refine ⟨fun i=> ?_,fun i j hZ hh=> ?_⟩
 · have h := S.hface_adj i; exact ⟨S.G.ne_of_adj h.1,S.G.ne_of_adj h.2.1,S.G.ne_of_adj h.2.2⟩
 ·
  set a1:=(S.faces i).1; set b1:=(S.faces i).2.1; set c1:=(S.faces i).2.2
  set a2:=(S.faces j).1; set b2:=(S.faces j).2.1; set c2:=(S.faces j).2.2
  have h1:=S.hface_adj i
  have hdV:a1≠b1:=S.G.ne_of_adj h1.1
  have hdU:b1≠c1:=S.G.ne_of_adj h1.2.1
  have hdT:c1≠a1:=S.G.ne_of_adj h1.2.2
  have h2:=S.hface_adj j
  have hdS:a2≠b2:=S.G.ne_of_adj h2.1
  have hdQ:b2≠c2:=S.G.ne_of_adj h2.2.1
  have hdP:c2≠a2:=S.G.ne_of_adj h2.2.2
  have hbb:S.pts a1+S.pts b1+S.pts c1=S.pts a2+S.pts b2+S.pts c2:=by
   have hdi:∑ x∈({a1,b1,c1}:Finset (Fin n)),S.pts x=S.pts a1+S.pts b1+S.pts c1:=by rw [Finset.sum_insert (by simp [hdV,hdT.symm]),Finset.sum_pair hdU]; abel
   have hdh:∑ x∈({a2,b2,c2}:Finset (Fin n)),S.pts x=S.pts a2+S.pts b2+S.pts c2:=by rw [Finset.sum_insert (by simp [hdS,hdP.symm]),Finset.sum_pair hdQ]; abel
   rw [<- hdi,<- hdh,hh]
  have hdf : Zmg (S.pts a1) (S.pts b1) (S.pts c1) =
    Zmg (S.pts a2) (S.pts b2) (S.pts c2):=by
   unfold Zmg; rw [hbb]
  have hm1:=ZjJ (S.hface_pos i)
  have hm2:=ZjJ (S.hface_pos j)
  rw [<- hdf] at hm2
  exact Set.disjoint_left.mp (S.hface_disj i j hZ) hm1 hm2
lemma Zkv {n r : ℕ} {faces : Fin (r + 1) -> Fin n × Fin n × Fin n}
  (h:Zlv faces):Zlv (fun i:Fin r=>faces i.succ):=
 ⟨fun i=>h.1 i.succ,fun i j hZ=>h.2 i.succ j.succ (fun hh=>hZ (Fin.succ_injective _ hh))⟩
lemma Zkb {n r : ℕ} {faces : Fin (r + 1) -> Fin n × Fin n × Fin n}
  (h:Zlv faces):Zlv (ZlK faces):=by
 set a:=(faces 0).1; set b:=(faces 0).2.1; set c:=(faces 0).2.2
 have h0:=h.1 0
 have hak:∀ x:Fin n,x.castSucc≠Fin.last n:=Fin.castSucc_ne_last
 have haj:∀ x:Fin n,Fin.last n≠x.castSucc:=fun x=>(Fin.castSucc_ne_last x).symm
 refine ⟨fun i=> ?_,fun i j hZ hh=> ?_⟩
 ·
  dsimp only [ZlK]
  split_ifs with h0i h1i h2i
  · exact ⟨fun hx=>h0.1 (Fin.castSucc_injective _ hx),hak _,haj _⟩
  · exact ⟨fun hx=>h0.2.1 (Fin.castSucc_injective _ hx),hak _,haj _⟩
  · exact ⟨fun hx=>h0.2.2 (Fin.castSucc_injective _ hx),hak _,haj _⟩
  ·
   have hi := h.1 ⟨i.val - 2, by omega⟩
   exact ⟨fun hx => hi.1 (Fin.castSucc_injective _ hx),
      fun hx=>hi.2.1 (Fin.castSucc_injective _ hx),
      fun hx=>hi.2.2 (Fin.castSucc_injective _ hx)⟩
 ·
  have hdn : ∀ k : Fin (r + 3),
    Fin.last n∈({(ZlK faces k).1,(ZlK faces k).2.1,(ZlK faces k).2.2}:Finset (Fin (n+1)))↔
    k.val<3:=by
   intro k
   dsimp only [ZlK]
   split_ifs with hk0 hk1 hk2
   · simp [hk0]
   · simp [hk1]
   · simp [hk2]
   ·
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h1 | h1 | h1)<;>exact absurd h1.symm (Fin.castSucc_ne_last _)
    · intro hk; omega
  dsimp only [ZlK] at hh
  split_ifs at hh with hi0 hi1 hi2 hj0 hj1 hj2
  · exact hZ (Fin.ext (by omega))
  ·
   have:c.castSucc∈({a.castSucc,b.castSucc,Fin.last n}:Finset (Fin (n+1))):=by rw [hh]; simp [a,b,c]
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1
   · exact h0.2.2 (Fin.castSucc_injective _ h1)
   · exact h0.2.1.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last _ h1
  ·
   have:b.castSucc∈({c.castSucc,a.castSucc,Fin.last n}:Finset (Fin (n+1))):=by rw [<- hh]; simp [a,b,c]
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1
   · exact h0.2.1 (Fin.castSucc_injective _ h1)
   · exact h0.1.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last _ h1
  ·
   have : Fin.last n ∈ ({(faces ⟨j.val - 2, by omega⟩).1.castSucc,
     (faces ⟨j.val - 2,by omega⟩).2.1.castSucc,
     (faces ⟨j.val - 2,by omega⟩).2.2.castSucc}:Finset (Fin (n+1))):=by
    rw [<- hh]; simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1<;>exact Fin.castSucc_ne_last _ h1.symm
  ·
   have:a.castSucc∈({b.castSucc,c.castSucc,Fin.last n}:Finset (Fin (n+1))):=by rw [hh]; simp [a]
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1
   · exact h0.1 (Fin.castSucc_injective _ h1)
   · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last _ h1
  · exact hZ (Fin.ext (by omega))
  ·
   have:a.castSucc∈({b.castSucc,c.castSucc,Fin.last n}:Finset (Fin (n+1))):=by rw [hh]; simp [a,b,c]
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1
   · exact h0.1 (Fin.castSucc_injective _ h1)
   · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last _ h1
  ·
   have : Fin.last n ∈ ({(faces ⟨j.val - 2, by omega⟩).1.castSucc,
     (faces ⟨j.val - 2,by omega⟩).2.1.castSucc,
     (faces ⟨j.val - 2,by omega⟩).2.2.castSucc}:Finset (Fin (n+1))):=by
    rw [<- hh]; simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1<;>exact Fin.castSucc_ne_last _ h1.symm
  ·
   have:b.castSucc∈({c.castSucc,a.castSucc,Fin.last n}:Finset (Fin (n+1))):=by rw [hh]; simp [a,b,c]
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1
   · exact h0.2.1 (Fin.castSucc_injective _ h1)
   · exact h0.1.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last _ h1
  ·
   have:a.castSucc∈({b.castSucc,c.castSucc,Fin.last n}:Finset (Fin (n+1))):=by rw [<- hh]; simp [a]
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1
   · exact h0.1 (Fin.castSucc_injective _ h1)
   · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
   · exact Fin.castSucc_ne_last _ h1
  · exact hZ (Fin.ext (by omega))
  ·
   have : Fin.last n ∈ ({(faces ⟨j.val - 2, by omega⟩).1.castSucc,
     (faces ⟨j.val - 2,by omega⟩).2.1.castSucc,
     (faces ⟨j.val - 2,by omega⟩).2.2.castSucc}:Finset (Fin (n+1))):=by
    rw [<- hh]; simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1<;>exact Fin.castSucc_ne_last _ h1.symm
  ·
   have : Fin.last n ∈ ({(faces ⟨i.val - 2, by omega⟩).1.castSucc,
     (faces ⟨i.val - 2,by omega⟩).2.1.castSucc,
     (faces ⟨i.val - 2,by omega⟩).2.2.castSucc}:Finset (Fin (n+1))):=by
    rw [hh]; simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1<;>exact Fin.castSucc_ne_last _ h1.symm
  ·
   have : Fin.last n ∈ ({(faces ⟨i.val - 2, by omega⟩).1.castSucc,
     (faces ⟨i.val - 2,by omega⟩).2.1.castSucc,
     (faces ⟨i.val - 2,by omega⟩).2.2.castSucc}:Finset (Fin (n+1))):=by
    rw [hh]; simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1<;>exact Fin.castSucc_ne_last _ h1.symm
  ·
   have : Fin.last n ∈ ({(faces ⟨i.val - 2, by omega⟩).1.castSucc,
     (faces ⟨i.val - 2,by omega⟩).2.1.castSucc,
     (faces ⟨i.val - 2,by omega⟩).2.2.castSucc}:Finset (Fin (n+1))):=by
    rw [hh]; simp
   simp only [Finset.mem_insert,Finset.mem_singleton] at this
   rcases this with h1 | h1 | h1<;>exact Fin.castSucc_ne_last _ h1.symm
  ·
   apply h.2 ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
    (by intro h'; have:=congrArg Fin.val h'; dsimp at this; exact hZ (Fin.ext (by omega)))
   ext x
   have hx:=Finset.ext_iff.mp hh x.castSucc
   simpa [(Fin.castSucc_injective n).eq_iff] using hx
lemma ZjC {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s)
  (w:Fin (n+s)) (hw:n<=w.val):
  ∃ i : Fin r, ∀ u : Fin n,
   (Zmw G faces F).Adj w (Fin.castLE (Nat.le_add_right n s) u) ->
   u=(faces i).1∨u=(faces i).2.1∨u=(faces i).2.2:=by
 induction F generalizing n with
 | nil=>omega
 | Ks t ih=>
  obtain ⟨i,hi⟩:=ih G (fun i=>faces i.succ) w hw
  exact ⟨i.succ,hi⟩
 | Kt t ih=>
  rename_i r' s'
  by_cases hwn:w.val=n
  ·
   refine ⟨0, fun u hu => ?_⟩
   dsimp only [Zmw,Zmx] at hu
   have haw : w.cast (Nat.succ_add n s').symm =
     Fin.castLE (Nat.le_add_right (n+1) s') (Fin.last n):=Fin.ext (by simp [hwn])
   have hT : (Fin.castLE (Nat.le_add_right n (s' + 1)) u).cast (Nat.succ_add n s').symm =
     Fin.castLE (Nat.le_add_right (n+1) s') u.castSucc:=Fin.ext rfl
   rw [haw,hT,Zkd] at hu
   simpa [ZlJ,u.isLt] using hu
  ·
   have hw1 : n + 1 <= w.val := by omega
   let w':Fin ((n+1)+s'):=w.cast (Nat.succ_add n s').symm
   obtain ⟨j, hj⟩ := ih (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
    (ZlK faces) w' (by simpa [w'] using hw1)
   have hj' : ∀ u : Fin n,
     (Zmw G faces (.Kt t)).Adj w (Fin.castLE (Nat.le_add_right n (s'+1)) u) ->
     u.castSucc=(ZlK faces j).1∨
     u.castSucc=(ZlK faces j).2.1∨
     u.castSucc=(ZlK faces j).2.2:=by
    intro u hu
    apply hj u.castSucc
    simpa [Zmw,Zmx,w'] using hu
   dsimp only [ZlK] at hj'
   split_ifs at hj' with hj0 hj1 hj2
   ·
    refine ⟨0, fun u hu => ?_⟩
    rcases hj' u hu with h1 | h1 | h1
    · left; exact Fin.castSucc_injective _ h1
    · right; left; exact Fin.castSucc_injective _ h1
    · exact absurd h1 (Fin.castSucc_ne_last _)
   ·
    refine ⟨0, fun u hu => ?_⟩
    rcases hj' u hu with h1 | h1 | h1
    · right; left; exact Fin.castSucc_injective _ h1
    · right; right; exact Fin.castSucc_injective _ h1
    · exact absurd h1 (Fin.castSucc_ne_last _)
   ·
    refine ⟨0, fun u hu => ?_⟩
    rcases hj' u hu with h1 | h1 | h1
    · right; right; exact Fin.castSucc_injective _ h1
    · left; exact Fin.castSucc_injective _ h1
    · exact absurd h1 (Fin.castSucc_ne_last _)
   ·
    refine ⟨⟨j.val - 2, by omega⟩, fun u hu => ?_⟩
    rcases hj' u hu with h1 | h1 | h1
    · left; exact Fin.castSucc_injective _ h1
    · right; left; exact Fin.castSucc_injective _ h1
    · right; right; exact Fin.castSucc_injective _ h1
lemma ZjG {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin (r+1) ->Fin n×Fin n×Fin n) (hfd:Zlv faces)
  (t:TForest r (s+1)) (w:Fin (n+(s+1))) (hw:n<=w.val):
  ¬ ((Zmw G faces (.Ks t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).1) ∧
    (Zmw G faces (.Ks t)).Adj w (Fin.castLE (Nat.le_add_right n (s+1)) (faces 0).2.1)∧
    (Zmw G faces (.Ks t)).Adj w (Fin.castLE (Nat.le_add_right n (s+1)) (faces 0).2.2)):=by
 rintro ⟨ha,hb,hc⟩
 obtain ⟨i,hi⟩:=ZjC G (fun k=>faces k.succ) t w hw
 have hN : ({(faces 0).1, (faces 0).2.1, (faces 0).2.2} : Finset (Fin n)) ⊆
   {(faces i.succ).1,(faces i.succ).2.1,(faces i.succ).2.2}:=by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · exact hi _ ha
  · exact hi _ hb
  · exact hi _ hc
 have hc0:({(faces 0).1,(faces 0).2.1,(faces 0).2.2}:Finset (Fin n)).card=3:=by have h0:=hfd.1 0; rw [Finset.card_insert_of_notMem (by simp [h0.1,h0.2.2.symm]),Finset.card_pair h0.2.1]
 have hci:({(faces i.succ).1,(faces i.succ).2.1,(faces i.succ).2.2}:Finset (Fin n)).card<=3:= le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
 have hh:=Finset.eq_of_subset_of_card_le hN (by omega)
 exact hfd.2 0 i.succ (Fin.succ_ne_zero i).symm hh
lemma Zju {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin (r+1) ->Fin n×Fin n×Fin n) (hfd:Zlv faces)
  (t:TForest (r+3) s) (w:Fin (n+(s+1))) (hw:n<=w.val):
  ((Zmw G faces (.Kt t)).Adj w (Fin.castLE (Nat.le_add_right n (s + 1)) (faces 0).1) ∧
   (Zmw G faces (.Kt t)).Adj w (Fin.castLE (Nat.le_add_right n (s+1)) (faces 0).2.1)∧
   (Zmw G faces (.Kt t)).Adj w (Fin.castLE (Nat.le_add_right n (s+1)) (faces 0).2.2))↔
  w.val=n:=by
 constructor
 ·
  rintro ⟨ha, hb, hc⟩
  by_contra hO
  have hw1:n+1<=w.val:=by omega
  let w':Fin ((n+1)+s):=w.cast (Nat.succ_add n s).symm
  obtain ⟨j, hj⟩ := ZjC
    (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
    (ZlK faces) t w' (by simpa [w'] using hw1)
  have h0:=hfd.1 0
  have hj' : ∀ u : Fin n,
     (Zmw G faces (.Kt t)).Adj w (Fin.castLE (Nat.le_add_right n (s+1)) u) ->
     u.castSucc=(ZlK faces j).1∨
     u.castSucc=(ZlK faces j).2.1∨
     u.castSucc=(ZlK faces j).2.2:=by
    intro u hu; apply hj u.castSucc; simpa [Zmw,Zmx,w'] using hu
  dsimp only [ZlK] at hj'
  split_ifs at hj' with hj0 hj1 hj2
  ·
    rcases hj' _ hc with h1 | h1 | h1
    · exact h0.2.2 (Fin.castSucc_injective _ h1)
    · exact h0.2.1.symm (Fin.castSucc_injective _ h1)
    · exact Fin.castSucc_ne_last _ h1
  ·
    rcases hj' _ ha with h1 | h1 | h1
    · exact h0.1 (Fin.castSucc_injective _ h1)
    · exact h0.2.2.symm (Fin.castSucc_injective _ h1)
    · exact Fin.castSucc_ne_last _ h1
  ·
    rcases hj' _ hb with h1 | h1 | h1
    · exact h0.2.1 (Fin.castSucc_injective _ h1)
    · exact h0.1.symm (Fin.castSucc_injective _ h1)
    · exact Fin.castSucc_ne_last _ h1
  ·
    have hN : ({(faces 0).1, (faces 0).2.1, (faces 0).2.2} : Finset (Fin n)) ⊆
      {(faces ⟨j.val - 2, by omega⟩).1, (faces ⟨j.val - 2, by omega⟩).2.1,
       (faces ⟨j.val - 2,by omega⟩).2.2}:=by
     intro x hx
     simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
     rcases hx with rfl | rfl | rfl
     ·
      rcases hj' _ ha with h1 | h1 | h1
      · exact Or.inl (Fin.castSucc_injective _ h1)
      · exact Or.inr (Or.inl (Fin.castSucc_injective _ h1))
      · exact Or.inr (Or.inr (Fin.castSucc_injective _ h1))
     ·
      rcases hj' _ hb with h1 | h1 | h1
      · exact Or.inl (Fin.castSucc_injective _ h1)
      · exact Or.inr (Or.inl (Fin.castSucc_injective _ h1))
      · exact Or.inr (Or.inr (Fin.castSucc_injective _ h1))
     ·
      rcases hj' _ hc with h1 | h1 | h1
      · exact Or.inl (Fin.castSucc_injective _ h1)
      · exact Or.inr (Or.inl (Fin.castSucc_injective _ h1))
      · exact Or.inr (Or.inr (Fin.castSucc_injective _ h1))
    have hc0:({(faces 0).1,(faces 0).2.1,(faces 0).2.2}:Finset (Fin n)).card=3:=by rw [Finset.card_insert_of_notMem (by simp [h0.1,h0.2.2.symm]),Finset.card_pair h0.2.1]
    have hcj : ({(faces ⟨j.val - 2, by omega⟩).1, (faces ⟨j.val - 2, by omega⟩).2.1,
      (faces ⟨j.val - 2,by omega⟩).2.2}:Finset (Fin n)).card<=3:=
     le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
    exact hfd.2 0 ⟨j.val - 2, by omega⟩
     (by intro h'; have:=congrArg Fin.val h'; dsimp at this; omega)
     (Finset.eq_of_subset_of_card_le hN (by omega))
 ·
  intro hwn
  have aux : ∀ u : Fin n, (u = (faces 0).1 ∨ u = (faces 0).2.1 ∨ u = (faces 0).2.2) ->
     (Zmw G faces (.Kt t)).Adj w (Fin.castLE (Nat.le_add_right n (s+1)) u):=by
    intro u hu
    dsimp only [Zmw,Zmx]
    have haw : w.cast (Nat.succ_add n s).symm =
      Fin.castLE (Nat.le_add_right (n+1) s) (Fin.last n):=Fin.ext (by simp [hwn])
    have hT : (Fin.castLE (Nat.le_add_right n (s + 1)) u).cast (Nat.succ_add n s).symm =
      Fin.castLE (Nat.le_add_right (n+1) s) u.castSucc:=Fin.ext rfl
    rw [haw,hT,Zkd]
    simp [ZlJ,u.isLt,hu]
  exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr (Or.inl rfl)),aux _ (Or.inr (Or.inr rfl))⟩
lemma ZjQ {n r s : ℕ} (G : SimpleGraph (Fin n))
  (faces:Fin r ->Fin n×Fin n×Fin n) (hfd:Zlv faces)
  (F₁ F₂:TForest r s)
  (η:Zmw G faces F₁ ≃g Zmw G faces F₂)
  (hid:∀ u:Fin n,η (Fin.castLE (Nat.le_add_right n s) u)=Fin.castLE (Nat.le_add_right n s) u):
  F₁=F₂:=by
 induction F₁ generalizing n with
 | nil=>
  cases F₂
  rfl
 | Ks t₁ ih=>
  cases F₂ with
  | Ks t₂=>
   congr 1
   exact ih G (fun i=>faces i.succ) (Zkv hfd) t₂ η hid
  | Kt t₂=>
   exfalso
   rename_i r' s'
   let w₂:Fin (n+(s'+1)):=⟨n,by omega⟩
   have haq:=(Zju G faces hfd t₂ w₂ le_rfl).mpr rfl
   let w₁:Fin (n+(s'+1)):=η.symm w₂
   have hcs:n<=w₁.val:=by by_contra hV; push_neg at hV; have h1:=hid ⟨w₁.val,hV⟩; have h2:Fin.castLE (Nat.le_add_right n (s'+1)) ⟨w₁.val,hV⟩=w₁:=Fin.ext rfl; rw [h2,show η w₁=w₂ from η.apply_symm_apply w₂] at h1; have:=congrArg Fin.val h1; dsimp [w₂] at this; omega
   have hae :
     (Zmw G faces (.Ks t₁)).Adj w₁ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).1)∧
     (Zmw G faces (.Ks t₁)).Adj w₁ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.1)∧
     (Zmw G faces (.Ks t₁)).Adj w₁ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.2):=by
    refine ⟨?_,?_,?_⟩
    · rw [<- η.map_rel_iff,show η w₁=w₂ from η.apply_symm_apply w₂,hid]; exact haq.1
    · rw [<- η.map_rel_iff,show η w₁=w₂ from η.apply_symm_apply w₂,hid]; exact haq.2.1
    · rw [<- η.map_rel_iff,show η w₁=w₂ from η.apply_symm_apply w₂,hid]; exact haq.2.2
   exact ZjG G faces hfd t₁ w₁ hcs hae
 | Kt t₁ ih=>
  cases F₂ with
  | Ks t₂=>
   exfalso
   rename_i r' s'
   let w₁:Fin (n+(s'+1)):=⟨n,by omega⟩
   have hae:=(Zju G faces hfd t₁ w₁ le_rfl).mpr rfl
   let w₂:Fin (n+(s'+1)):=η w₁
   have haZ:n<=w₂.val:=by by_contra hV; push_neg at hV; have h1:=hid ⟨w₂.val,hV⟩; have h2:Fin.castLE (Nat.le_add_right n (s'+1)) ⟨w₂.val,hV⟩=w₂:=Fin.ext rfl; rw [h2] at h1; have h3:Fin.castLE (Nat.le_add_right n (s'+1)) ⟨w₂.val,hV⟩=w₁:=η.injective (h1.trans rfl); have:=congrArg Fin.val h3; dsimp [w₁] at this; omega
   have haq :
     (Zmw G faces (.Ks t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).1)∧
     (Zmw G faces (.Ks t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.1)∧
     (Zmw G faces (.Ks t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.2):=by
    refine ⟨?_,?_,?_⟩
    · rw [<- hid]; exact η.map_rel_iff.mpr hae.1
    · rw [<- hid]; exact η.map_rel_iff.mpr hae.2.1
    · rw [<- hid]; exact η.map_rel_iff.mpr hae.2.2
   exact ZjG G faces hfd t₂ w₂ haZ haq
  | Kt t₂=>
   rename_i r' s'
   congr 1
   let w₁:Fin (n+(s'+1)):=⟨n,by omega⟩
   have hae:=(Zju G faces hfd t₁ w₁ le_rfl).mpr rfl
   let w₂:Fin (n+(s'+1)):=η w₁
   have haZ:n<=w₂.val:=by by_contra hV; push_neg at hV; have h1:=hid ⟨w₂.val,hV⟩; have h2:Fin.castLE (Nat.le_add_right n (s'+1)) ⟨w₂.val,hV⟩=w₂:=Fin.ext rfl; rw [h2] at h1; have h3:Fin.castLE (Nat.le_add_right n (s'+1)) ⟨w₂.val,hV⟩=w₁:=η.injective h1; have:=congrArg Fin.val h3; dsimp [w₁] at this; omega
   have haq :
     (Zmw G faces (.Kt t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).1)∧
     (Zmw G faces (.Kt t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.1)∧
     (Zmw G faces (.Kt t₂)).Adj w₂ (Fin.castLE (Nat.le_add_right n (s'+1)) (faces 0).2.2):=by
    refine ⟨?_,?_,?_⟩
    · rw [<- hid]; exact η.map_rel_iff.mpr hae.1
    · rw [<- hid]; exact η.map_rel_iff.mpr hae.2.1
    · rw [<- hid]; exact η.map_rel_iff.mpr hae.2.2
   have hcr:w₂.val=n:= (Zju G faces hfd t₂ w₂ haZ).mp haq
   let η' : Zmw (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2) (ZlK faces) t₁ ≃g
       Zmw (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2) (ZlK faces) t₂:=
    (ZlM (Nat.succ_add n s') _).symm.trans (η.trans (ZlM (Nat.succ_add n s') _))
   apply ih (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
    (ZlK faces) (Zkb hfd) t₂ η'
   intro u
   by_cases hun:u.val<n
   ·
    have h1 := hid ⟨u.val, hun⟩
    have hdd : (Fin.castLE (Nat.le_add_right (n + 1) s') u).cast (Nat.succ_add n s') =
      Fin.castLE (Nat.le_add_right n (s'+1)) ⟨u.val,hun⟩:=Fin.ext rfl
    exact Fin.ext (by change (η ((Fin.castLE (Nat.le_add_right (n+1) s') u).cast (Nat.succ_add n s'))).val=u.val; rw [hdd,h1]; rfl)
   ·
    have hT : u.val = n := by omega
    have h1:(Fin.castLE (Nat.le_add_right (n+1) s') u).cast (Nat.succ_add n s')=w₁:= Fin.ext (by simp [w₁,hT])
    exact Fin.ext (by change (η ((Fin.castLE (Nat.le_add_right (n+1) s') u).cast (Nat.succ_add n s'))).val=u.val; rw [h1,show η w₁=w₂ from rfl,hcr,hT])
def Znf (n:ℕ) (adj:Fin n ->Fin n ->Bool) (u:Fin n):ℕ:= ((List.finRange n).filter (fun w=>adj u w)).length
def ZmL (n : ℕ) (adj : Fin n -> Fin n -> Bool) :
  ℕ ->List (Fin n) ->List (List (Fin n))
 | 0,acc=>[acc]
 | k+1,acc=>
  let idx:=acc.length
  if h:idx<n then
   let u:Fin n:=⟨idx,h⟩
   let du:=Znf n adj u
   let cands:=(List.finRange n).filter fun v=>
    !acc.contains v &&
    decide (Znf n adj v=du) &&
    (List.finRange idx).all fun j=>
     match acc[j.val]? with
     | some vj=>decide (adj ⟨j.val,by omega⟩ u=adj vj v)
     | none=>true
   cands.flatMap fun v=>ZmL n adj k (acc++[v])
  else []
def Znk (n:ℕ) (adj:Fin n ->Fin n ->Bool):List (List (Fin n)):= ZmL n adj n []
open Classical in
lemma ZkF {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool)
  (hI:∀ u v,adj u v=true↔G.Adj u v) (u:Fin n):
  Znf n adj u=G.degree u:=by
 unfold Znf
 rw [SimpleGraph.degree]
 have hnd:((List.finRange n).filter (fun w=>adj u w)).Nodup:=(List.nodup_finRange n).filter _
 rw [<- List.toFinset_card_of_nodup hnd]
 congr 1; ext w
 simp [SimpleGraph.mem_neighborFinset,hI]
open Classical in
lemma ZlC {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool)
  (hI:∀ u v,adj u v=true↔G.Adj u v) (φ:G ≃g G):
  ∀ k m : ℕ, (hkm : m + k = n) ->
   (List.finRange n).map φ ∈
    ZmL n adj k ((List.finRange m).map fun i=>φ ⟨i.val,by omega⟩):=by
 intro k
 induction k with
 | zero=>
  intro m hkm
  have hm:m=n:=by omega
  subst hm
  simp only [ZmL,List.mem_singleton]
 | succ k ih=>
  intro m hkm
  unfold ZmL
  have hbz:((List.finRange m).map fun i=>φ ⟨i.val,by omega⟩).length=m:=by simp
  have hmn:m<n:=by omega
  simp only [hbz,hmn,dite_true,List.mem_flatMap]
  refine ⟨φ ⟨m,hmn⟩,?_,?_⟩
  ·
   simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true]
   refine ⟨⟨?_,?_⟩,?_⟩
   · rw [Bool.eq_false_iff]; intro hJ; rw [List.contains_eq_mem,decide_eq_true_eq,List.mem_map] at hJ; rcases hJ with ⟨i,_,hi⟩; have:=congrArg Fin.val (φ.injective hi); dsimp at this; omega
   · rw [ZkF G adj hI, ZkF G adj hI]; exact φ.degree_eq ⟨m,hmn⟩
   ·
    intro j _
    have hcE:j.val< m:=by simpa [hbz] using j.isLt
    have hdJ : ((List.finRange m).map fun i => φ ⟨i.val, by omega⟩)[j.val]? =
      some (φ ⟨j.val,by omega⟩):=by
     rw [List.getElem?_eq_getElem (by simp [hcE])]
     simp [hcE]
    rw [hdJ]
    simp only [decide_eq_true_eq]
    rw [Bool.eq_iff_iff,hI,hI]
    exact (φ.map_rel_iff).symm
  ·
   have hdN : ((List.finRange m).map fun i => φ ⟨i.val, by omega⟩) ++ [φ ⟨m, hmn⟩] =
     (List.finRange (m+1)).map fun i=>φ ⟨i.val,by omega⟩:=by
    rw [List.finRange_succ_last,List.map_append]
    simp [Fin.castSucc]
   rw [hdN]
   exact ih (m+1) (by omega)
lemma Zmn:(Znk 6 (ZlY Znc)).length<=48:=by decide
lemma Zma:(Znk 7 (ZlY ZmK)).length<=20:=by decide
lemma ZlU:(Znk 8 (ZlY ZmT)).length<=24:=by decide
lemma ZlV:(Znk 8 (ZlY ZmP)).length<=8:=by decide
lemma ZlE:(Znk 9 (ZlY Zms)).length<=4:=by decide
lemma ZlT:∀ v:Fin 6,4<=Znf 6 (ZlY Znc) v:=by decide
lemma ZlN:∀ v:Fin 7,4<=Znf 7 (ZlY ZmK) v:=by decide
lemma ZlH:∀ v:Fin 8,4<=Znf 8 (ZlY ZmT) v:=by decide
lemma ZlO:∀ v:Fin 8,4<=Znf 8 (ZlY ZmP) v:=by decide
lemma Zlu:∀ v:Fin 9,4<=Znf 9 (ZlY Zms) v:=by decide
open Classical in
lemma ZjN {n r s : ℕ} (G : SimpleGraph (Fin n))
  (adj:Fin n ->Fin n ->Bool) (hI:∀ u v,adj u v=true↔G.Adj u v)
  (faces:Fin r ->Fin n×Fin n×Fin n) (hfd:Zlv faces)
  (hao:∀ v:Fin n,4<=G.degree v)
  [Fintype (TForest r s)] (F₁:TForest r s):
  (Finset.univ.filter fun F₂:TForest r s=> Nonempty (Zmw G faces F₁ ≃g Zmw G faces F₂)).card<=
  (Znk n adj).length:=by
 let S:=Finset.univ.filter fun F₂:TForest r s=> Nonempty (Zmw G faces F₁ ≃g Zmw G faces F₂)
 have haQ:∀ x:S,Nonempty (Zmw G faces F₁ ≃g Zmw G faces x.1):=
  fun x=>(Finset.mem_filter.mp x.2).2
 let ψ:S ->(G ≃g G):=fun x=>
  let φ:=(haQ x).some
  ((ZjF G faces F₁ hao).trans
   ((ZkW φ).trans (ZjF G faces x.1 hao).symm))
 have hcq:Function.Injective ψ:=by
  intro x₁ x₂ hh
  apply Subtype.ext
  let φ₁:=(haQ x₁).some
  let φ₂:=(haQ x₂).some
  let η:Zmw G faces x₁.1 ≃g Zmw G faces x₂.1:=φ₁.symm.trans φ₂
  refine ZjQ G faces hfd x₁.1 x₂.1 η ?_
  intro u
  let u':Fin n:=(ψ x₁).symm u
  have hdC:ψ x₁ u'=ψ x₂ u':=congrArg (fun f=>f u') hh
  have hdF:(φ₁ (Fin.castLE (Nat.le_add_right n s) u')).val=u.val:=by change (ψ x₁ u').val=u.val; simp [u']
  have hdE:(φ₂ (Fin.castLE (Nat.le_add_right n s) u')).val=u.val:=by change (ψ x₂ u').val=u.val; rw [<- hdC]; simp [u']
  have hφ1:φ₁ (Fin.castLE (Nat.le_add_right n s) u')=Fin.castLE (Nat.le_add_right n s) u:= Fin.ext hdF
  have hφ2:φ₂ (Fin.castLE (Nat.le_add_right n s) u')=Fin.castLE (Nat.le_add_right n s) u:= Fin.ext hdE
  change φ₂ (φ₁.symm (Fin.castLE (Nat.le_add_right n s) u))=Fin.castLE (Nat.le_add_right n s) u
  conv_lhs=>rw [<- hφ1]
  rw [φ₁.symm_apply_apply,hφ2]
 let enc:S ->{l:List (Fin n) // l∈(Znk n adj).toFinset}:=fun x=> ⟨(List.finRange n).map (ψ x),List.mem_toFinset.mpr (by simpa [Znk] using ZlC G adj hI (ψ x) n 0 (Nat.zero_add n))⟩
 have hbY:Function.Injective enc:=by
  intro x₁ x₂ hh
  apply hcq
  have hda:(List.finRange n).map (ψ x₁)=(List.finRange n).map (ψ x₂):= congrArg Subtype.val hh
  ext u
  have h1:=congrArg (fun l=>l[u.val]?) hda
  simp at h1
  exact congrArg Fin.val h1
 have hle:=Fintype.card_le_of_injective enc hbY
 rw [Fintype.card_coe,Fintype.card_coe] at hle
 exact le_trans hle (List.toFinset_card_le (Znk n adj))
def ZmW (prev : ℕ -> ℕ) : ℕ -> ℕ
 | 0=>0
 | r+1=>ZmW prev r+prev (r+3)
def ZmN : ℕ -> ℕ -> ℕ
 | 0,_=>1
 | s+1,r=>ZmW (ZmN s) r
lemma Zlo (r:ℕ):ZmN 0 r=1:=rfl
lemma Zks (s:ℕ):ZmN (s+1) 0=0:=rfl
lemma Zkq (s r : ℕ) :
 ZmN (s+1) (r+1)=ZmN (s+1) r+ZmN s (r+3):=rfl
def ZkQ (r : ℕ) : TForest r 0 ≃ Unit where
 toFun _:=()
 invFun _:= .nil
 left_inv x:=by cases x; rfl
 right_inv x:=by cases x; rfl
def ZkH (s : ℕ) : TForest 0 (s + 1) ≃ Empty where
 toFun x:=nomatch x
 invFun e:=nomatch e
 left_inv x:=nomatch x
 right_inv e:=nomatch e
def Zla (r s : ℕ) : TForest (r + 1) (s + 1) ≃ TForest r (s + 1) ⊕ TForest (r + 3) s where
 toFun
  | .Ks t=>Sum.inl t
  | .Kt t=>Sum.inr t
 invFun
  | Sum.inl t=> .Ks t
  | Sum.inr t=> .Kt t
 left_inv x:=by cases x<;>rfl
 right_inv x:=by cases x<;>rfl
noncomputable def Zku (s : ℕ) (prev : ∀ r, Fintype (TForest r s)) :
  ∀ r,Fintype (TForest r (s+1))
 | 0=>Fintype.ofEquiv Empty (ZkH s).symm
 | r+1=>
  letI:=Zku s prev r
  letI:=prev (r+3)
  Fintype.ofEquiv (TForest r (s+1) ⊕ TForest (r+3) s) (Zla r s).symm
noncomputable def Zlq : ∀ s r, Fintype (TForest r s)
 | 0,r=>Fintype.ofEquiv Unit (ZkQ r).symm
 | s+1,r=>Zku s (Zlq s) r
lemma ZkX (s : ℕ) (prev : ∀ r, Fintype (TForest r s))
  (haT:∀ r,@Fintype.card (TForest r s) (prev r)=ZmN s r):
  ∀ r,@Fintype.card (TForest r (s+1)) (Zku s prev r)=ZmW (ZmN s) r
 | 0=>by
  letI:Fintype (TForest 0 (s+1)):=Zku s prev 0
  rw [Fintype.card_congr (ZkH s),Fintype.card_empty]; rfl
 | r+1=>by
  letI:Fintype (TForest (r+1) (s+1)):=Zku s prev (r+1)
  letI:Fintype (TForest r (s+1)):=Zku s prev r
  letI:Fintype (TForest (r+3) s):=prev (r+3)
  rw [Fintype.card_congr (Zla r s), Fintype.card_sum,
   ZkX s prev haT r,haT (r+3)]; rfl
lemma ZlI : ∀ s r, @Fintype.card (TForest r s) (Zlq s r) = ZmN s r
 | 0,r=>by
  letI:Fintype (TForest r 0):=Zlq 0 r
  rw [Fintype.card_congr (ZkQ r),Fintype.card_unit]; rfl
 | s+1,r=> ZkX s (Zlq s) (ZlI s) r
lemma Zlx (r:ℕ):ZmN 1 r=r:=by
 induction r with
 | zero=>rfl
 | succ r ih=>rw [Zkq,ih,Zlo]
lemma Zkj (s : ℕ) :
  ZmN (s+1) 3=ZmN s 3+ZmN s 4+ZmN s 5:=by
 rw [Zkq,Zkq,Zkq,Zks]
 simp only [Nat.zero_add]
lemma ZjZ : ∀ s, 1 <= s -> ∀ r, 3 <= r ->
  4*ZmN s r<=ZmN (s+1) r:=by
 intro s hs
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hs
 clear hs
 induction k with
 | zero=>
  intro r hr
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero=>decide
  | succ d ih=>
   simp only [Nat.add_zero] at ih ⊢
   rw [show 3+(d+1)=(3+d)+1 by omega]
   rw [Zkq 1 (3 + d), Zkq 0 (3 + d), Zlo,
    Zlx (3+d+3)]
   simp only [Nat.zero_add]
   omega
 | succ k ih=>
  intro r hr
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero=>
   rw [show 3+0=3 by omega,show 1+(k+1)=(1+k)+1 by omega]
   conv_rhs=>rw [Zkj (1+k+1)]
   conv_lhs=>rw [Zkj (1+k)]
   have h3:=ih 3 (by omega)
   have h4:=ih 4 (by omega)
   have h5:=ih 5 (by omega)
   omega
  | succ d ihd=>
   rw [show 1+(k+1)=(1+k)+1 by omega] at ihd ⊢
   rw [show 3+(d+1)=(3+d)+1 by omega]
   rw [Zkq (1+k+1) (3+d),Zkq (1+k) (3+d)]
   have h1:=ih (3+d+3) (by omega)
   omega
lemma ZkR (k:ℕ):(k+2)*catalan (k+1)=2*(2*k+1)*catalan k:=by
 have h1:=succ_mul_catalan_eq_centralBinom k
 have h2:=succ_mul_catalan_eq_centralBinom (k+1)
 have hcb:=Nat.succ_mul_centralBinom_succ k
 have hbx:0<k+1:=by omega
 apply Nat.eq_of_mul_eq_mul_left hbx
 calc
   (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by rw [h2]
  _=2*(2*k+1)*k.centralBinom:=by linarith [hcb]
  _=2*(2*k+1)*((k+1)*catalan k):=by rw [h1]
  _=(k+1)*(2*(2*k+1)*catalan k):=by ring
lemma Zkn (k:ℕ):catalan (k+1)<=4*catalan k:=by have h:=ZkR k; nlinarith
lemma ZlP {k c1 c2 : ℕ} (h1 : catalan k = c1)
  (h2:(k+2)*c2=2*(2*k+1)*c1):catalan (k+1)=c2:=by
 have h:=ZkR k
 rw [h1] at h
 exact Nat.eq_of_mul_eq_mul_left (by omega) (h.trans h2.symm)
lemma ZlR :
  catalan 0=1∧catalan 1=1∧catalan 2=2∧catalan 3=5∧
  catalan 4=14∧catalan 5=42∧catalan 6=132∧
  catalan 7=429∧catalan 8=1430∧catalan 9=4862:=by
 have h0:catalan 0=1:=catalan_zero
 have h1:=ZlP h0 (by decide:2*1=2*1*1)
 have h2:=ZlP h1 (by decide:3*2=2*3*1)
 have h3:=ZlP h2 (by decide:4*5=2*5*2)
 have h4:=ZlP h3 (by decide:5*14=2*7*5)
 have h5:=ZlP h4 (by decide:6*42=2*9*14)
 have h6:=ZlP h5 (by decide:7*132=2*11*42)
 have h7:=ZlP h6 (by decide:8*429=2*13*132)
 have h8:=ZlP h7 (by decide:9*1430=2*15*429)
 have h9:=ZlP h8 (by decide:10*4862=2*17*1430)
 exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma ZkV (m:ℕ):48*catalan (m+9)<=ZmN (m+7) 7:=by
 induction m with
 | zero=>
  rw [show 0+9=9 by omega,show 0+7=7 by omega,ZlR.2.2.2.2.2.2.2.2.2]
  decide
 | succ m ih=>
  rw [show m+1+9=(m+9)+1 by omega,show m+1+7=(m+7)+1 by omega]
  have hc:=Zkn (m+9)
  have hf:=ZjZ (m+7) (by omega) 7 (by omega)
  omega
def ZlF (n k:ℕ) (P:SimpleGraph (Fin n) ->Prop):Prop:=
 ∃ f : Fin k -> SimpleGraph (Fin n),
  (∀ i,ThreeConnected (f i)∧HasPlaneDrawing (f i)∧(f i).edgeSet.ncard=3*n - 6∧P (f i))∧
  ∀ i j,Nonempty (f i ≃g f j) ->i=j
lemma ZlF.mono {n k : ℕ} {P Q : SimpleGraph (Fin n) -> Prop}
  (h:ZlF n k P) (hPQ:∀ G,P G ->Q G):ZlF n k Q:=by
 rcases h with ⟨f,hf,hbX⟩
 exact ⟨f,fun i=>⟨(hf i).1,(hf i).2.1,(hf i).2.2.1,hPQ _ (hf i).2.2.2⟩,hbX⟩
lemma ZlF.append {n k₁ k₂ : ℕ} {P₁ P₂ : SimpleGraph (Fin n) -> Prop}
  (h₁:ZlF n k₁ P₁) (h₂:ZlF n k₂ P₂)
  (ham:∀ G₁ G₂,P₁ G₁ ->P₂ G₂ ->¬ Nonempty (G₁ ≃g G₂)):
  ZlF n (k₁+k₂) (fun G=>P₁ G∨P₂ G):=by
 rcases h₁ with ⟨f₁,hf₁,hdc⟩
 rcases h₂ with ⟨f₂,hf₂,hdb⟩
 refine ⟨fun i=>if hi:i.val<k₁ then f₁ ⟨i.val,hi⟩ else f₂ ⟨i.val - k₁,by omega⟩,?_,?_⟩
 ·
  intro i
  by_cases hi:i.val<k₁
  · simp only [hi, dite_true]; exact ⟨(hf₁ _).1,(hf₁ _).2.1,(hf₁ _).2.2.1,Or.inl (hf₁ _).2.2.2⟩
  · simp only [hi, dite_false]; exact ⟨(hf₂ _).1,(hf₂ _).2.1,(hf₂ _).2.2.1,Or.inr (hf₂ _).2.2.2⟩
 ·
  intro i j hW
  by_cases hi:i.val<k₁<;>by_cases hj:j.val<k₁
  · simp only [hi, hj, dite_true] at hW; exact Fin.ext (congrArg (Fin.val:Fin k₁ ->ℕ) (hdc _ _ hW))
  · simp only [hi, hj, dite_true, dite_false] at hW; exact absurd hW (ham _ _ (hf₁ _).2.2.2 (hf₂ _).2.2.2)
  · simp only [hi, hj, dite_true, dite_false] at hW; rcases hW with ⟨φ⟩; exact absurd ⟨φ.symm⟩ (ham _ _ (hf₁ _).2.2.2 (hf₂ _).2.2.2)
  · simp only [hi, hj, dite_false] at hW; have hN:=congrArg Fin.val (hdb _ _ hW); dsimp at hN; exact Fin.ext (by omega)
lemma Zjt {n k : ℕ} {P : SimpleGraph (Fin n) -> Prop}
  (h:ZlF n k P) (hk:catalan (n - 4)<=k):
  HasGraphInjection {p:DyckWord // p.semilength=n - 4} n (fun e=>e=3*n - 6):=by
 rcases h with ⟨f,hf,hbX⟩
 have haW:Fintype.card {p:DyckWord // p.semilength=n - 4}<=Fintype.card (Fin k):=by rw [DyckWord.card_dyckWord_semilength_eq_catalan,Fintype.card_fin]; exact hk
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le haW
 exact ⟨fun p => f (e p),
   fun p=>⟨(hf _).1,(hf _).2.1,(hf _).2.2.1⟩,
   fun p q hW=>e.injective (hbX _ _ hW)⟩
open Classical in
lemma Zjq {X : Type} [Fintype X]
  {n k K:ℕ} (hK:0<K) (g:X ->SimpleGraph (Fin n)) (P:SimpleGraph (Fin n) ->Prop)
  (hU:∀ x:X,ThreeConnected (g x)∧HasPlaneDrawing (g x)∧(g x).edgeSet.ncard=3*n - 6∧P (g x))
  (hcL:∀ x:X,(Finset.univ.filter (fun y:X=>Nonempty (g x ≃g g y))).card<=K)
  (haW:K*k<=Fintype.card X+K - 1):
  ZlF n k P:=by
 let r:Setoid X:=
  {
   r := fun x y => Nonempty (g x ≃g g y)
   iseqv:=
    {
     refl := fun x => ⟨SimpleGraph.Iso.refl⟩
     symm:=fun ⟨φ⟩=>⟨φ.symm⟩
     trans:=fun ⟨φ₁⟩ ⟨φ₂⟩=>⟨φ₁.trans φ₂⟩}}
 let Q:=Quotient r
 have hdZ:Fintype.card X<=K*Fintype.card Q:=by
  have hbb : (Finset.univ : Finset X).card =
    ∑ q∈(Finset.univ:Finset Q),(Finset.univ.filter (fun y:X=>Quotient.mk r y=q)).card:=by
   rw [<- Finset.card_biUnion]
   · congr 1; ext y; simp
   · intro q1 _ q2 _ hO; rw [Function.onFun,Finset.disjoint_left]; intro y hy1 hy2; exact hO ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
  have hle : ∑ q ∈ (Finset.univ : Finset Q),
    (Finset.univ.filter (fun y:X=>Quotient.mk r y=q)).card<=
    ∑ _q∈(Finset.univ:Finset Q),K:=by
   refine Finset.sum_le_sum fun q _=> ?_
   obtain ⟨x,rfl⟩:=Quotient.exists_rep q
   have hN : Finset.univ.filter (fun y : X => Quotient.mk r y = Quotient.mk r x) ⊆
     Finset.univ.filter (fun y:X=>Nonempty (g x ≃g g y)):=by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ y,?_⟩
    exact r.iseqv.symm (Quotient.exact hy.2)
   exact le_trans (Finset.card_le_card hN) (hcL x)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hle
  rw [Fintype.card,hbb]
  nlinarith
 have hkQ:k<=Fintype.card Q:=by
  by_contra hV
  have hdI:Fintype.card Q+1<=k:=by omega
  have h1:K*(Fintype.card Q+1)<=K*k:=Nat.mul_le_mul_left K hdI
  have h2:K*(Fintype.card Q+1)=K*Fintype.card Q+K:=by ring
  omega
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le (by simpa using hkQ:Fintype.card (Fin k)<=Fintype.card Q)
 refine ⟨fun i=>g (Quotient.out (e i)),fun i=>hU _,fun i j hW=> ?_⟩
 have hq:Quotient.mk r (Quotient.out (e i))=Quotient.mk r (Quotient.out (e j)):= Quotient.sound hW
 rw [Quotient.out_eq,Quotient.out_eq] at hq
 exact e.injective hq
def Zlp (n:ℕ) (adj:Fin n ->Fin n ->Bool):Multiset (ℕ×Multiset ℕ):=
 Multiset.ofList ((List.finRange n).map fun v=>
  let nb:=(List.finRange n).filter (fun w=>adj v w)
  (nb.length,Multiset.ofList (nb.map fun w=>((List.finRange n).filter (fun z=>adj w z)).length)))
open Classical in
lemma ZjK {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
  {adj₁ adj₂:Fin n ->Fin n ->Bool}
  (h1:∀ u v,adj₁ u v=true↔G₁.Adj u v)
  (h2:∀ u v,adj₂ u v=true↔G₂.Adj u v)
  (φ:G₁ ≃g G₂):
  Zlp n adj₁=Zlp n adj₂:=by
 have hnb : ∀ (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool),
   (∀ u v,adj u v=true↔G.Adj u v) ->
   ∀ v:Fin n,((List.finRange n).filter (fun w=>adj v w)).length=G.degree v:=by
  intro G adj ha v
  rw [SimpleGraph.degree]
  have hnd:((List.finRange n).filter (fun w=>adj v w)).Nodup:=(List.nodup_finRange n).filter _
  rw [<- List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp [SimpleGraph.mem_neighborFinset,ha]
 have haS : ∀ (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool),
   (∀ u v,adj u v=true↔G.Adj u v) ->
   Zlp n adj =
    (Finset.univ:Finset (Fin n)).val.map fun v=> (G.degree v,(G.neighborFinset v).val.map (fun w=>G.degree w)):=by
  intro G adj ha
  unfold Zlp
  have hc7:(Finset.univ:Finset (Fin n)).val=Multiset.ofList (List.finRange n):=by
   refine Multiset.ext.mpr fun x=> ?_
   rw [Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ x),
     Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (List.nodup_finRange n)) (List.mem_finRange x)]
  rw [hc7,Multiset.map_coe]
  congr 1
  refine List.map_congr_left fun v _=> ?_
  refine Prod.ext (hnb G adj ha v) ?_
  dsimp only
  have hcC:(G.neighborFinset v).val=Multiset.ofList ((List.finRange n).filter (fun w=>adj v w)):=by
   have hbV:((List.finRange n).filter (fun w=>adj v w)).Nodup:=(List.nodup_finRange n).filter _
   exact (Multiset.ext.mpr fun w=>by
    by_cases hw:G.Adj v w
    ·
     have hc1:Multiset.count w (G.neighborFinset v).val=1:= Multiset.count_eq_one_of_mem (G.neighborFinset v).nodup (by simpa [SimpleGraph.mem_neighborFinset] using hw)
     have hc2:Multiset.count w (Multiset.ofList ((List.finRange n).filter (fun w=>adj v w)))=1:= Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hbV) (by simp [ha,hw])
     omega
    ·
     have hc1:Multiset.count w (G.neighborFinset v).val=0:= Multiset.count_eq_zero_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hw)
     have hc2:Multiset.count w (Multiset.ofList ((List.finRange n).filter (fun w=>adj v w)))=0:= Multiset.count_eq_zero_of_notMem (by simp [ha,hw])
     omega)
  rw [hcC,Multiset.map_coe]
  congr 1
  exact List.map_congr_left fun w _=>hnb G adj ha w
 rw [haS G₁ adj₁ h1,haS G₂ adj₂ h2]
 have hbQ:(Finset.univ:Finset (Fin n)).val.map φ=(Finset.univ:Finset (Fin n)).val:=by
  have:Finset.univ.map φ.toEquiv.toEmbedding=(Finset.univ:Finset (Fin n)):=by ext y; simp
  change (Finset.univ:Finset (Fin n)).val.map φ.toEquiv.toEmbedding= _
  rw [<- Finset.map_val]
  exact congrArg Finset.val this
 conv_rhs=>rw [<- hbQ,Multiset.map_map]
 refine Multiset.map_congr rfl fun v _=> ?_
 dsimp only [Function.comp_apply]
 refine Prod.ext (φ.degree_eq v).symm ?_
 dsimp only
 have hcp:(G₁.neighborFinset v).val.map φ=(G₂.neighborFinset (φ v)).val:=by
  have:(G₁.neighborFinset v).map φ.toEquiv.toEmbedding=G₂.neighborFinset (φ v):=by
   ext y
   simp only [Finset.mem_map,SimpleGraph.mem_neighborFinset,Equiv.toEmbedding_apply]
   constructor
   · rintro ⟨x,hx,rfl⟩; exact φ.map_rel_iff.mpr hx
   · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩; rw [<- φ.map_rel_iff,φ.apply_symm_apply]; exact hy
  change (G₁.neighborFinset v).val.map φ.toEquiv.toEmbedding= _
  rw [<- Finset.map_val]
  exact congrArg Finset.val this
 rw [<- hcp,Multiset.map_map]
 refine Multiset.map_congr rfl fun w _=>(φ.degree_eq w).symm
def Zlm {n:ℕ} (adj:Fin n ->Fin n ->Bool) (a b c:Fin n) (u v:Fin (n+1)):Bool:=
 if hu:u.val<n then
  if hv:v.val<n then adj ⟨u.val,hu⟩ ⟨v.val,hv⟩
  else decide (⟨u.val,hu⟩=a∨⟨u.val,hu⟩=b∨⟨u.val,hu⟩=c)
 else
  if hv:v.val<n then decide (⟨v.val,hv⟩=a∨⟨v.val,hv⟩=b∨⟨v.val,hv⟩=c)
  else false
def ZlG {n r s : ℕ} (adj : Fin n -> Fin n -> Bool)
  (faces:Fin r ->Fin n×Fin n×Fin n):TForest r s ->Fin (n+s) ->Fin (n+s) ->Bool
 | .nil=>adj
 | .Ks t=>ZlG adj (fun i=>faces i.succ) t
 | .Kt t=>
   let f0:=faces 0
   let adj':=ZlG (Zlm adj f0.1 f0.2.1 f0.2.2) (ZlK faces) t
   fun u v=>adj' (u.cast (Nat.succ_add n _).symm) (v.cast (Nat.succ_add n _).symm)
lemma ZkM {n r s : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n -> Fin n -> Bool)
  (hI:∀ u v,adj u v=true↔G.Adj u v)
  (faces:Fin r ->Fin n×Fin n×Fin n) (F:TForest r s) (u v:Fin (n+s)):
  ZlG adj faces F u v=true↔(Zmw G faces F).Adj u v:=by
 induction F generalizing n with
 | nil=>exact hI u v
 | Ks t ih=>exact ih G adj hI (fun i=>faces i.succ) u v
 | Kt t ih=>
  dsimp only [ZlG,Zmw,Zmx]
  apply ih (ZlJ G (faces 0).1 (faces 0).2.1 (faces 0).2.2)
   (Zlm adj (faces 0).1 (faces 0).2.1 (faces 0).2.2)
  intro x y
  unfold Zlm ZlJ
  by_cases hx : x.val < n <;> by_cases hy : y.val < n <;>
   simp [hx,hy,hI]
def ZlQ (M:Multiset (ℕ×Multiset ℕ)):ℕ:= (M.map fun p=>let s:=(p.2.map (5^ ·)).sum; (p.1+1)*s*s+3^p.1*s).sum
def Zls (n:ℕ) (adj:Fin n ->Fin n ->Bool):ℕ:=
 let degs:=(List.finRange n).map fun w=>((List.finRange n).filter (fun z=>adj w z)).length
 ((List.finRange n).map fun v=>
  let nb:=(List.finRange n).filter (fun w=>adj v w)
  let d:=nb.length
  let s:=(nb.map fun w=>5^(degs[w.val]!)).sum
  (d+1)*s*s+3^d*s).sum
lemma Zjv (n : ℕ) (adj : Fin n -> Fin n -> Bool) :
  ZlQ (Zlp n adj)=Zls n adj:=by
 unfold ZlQ Zlp Zls
 rw [Multiset.map_coe,Multiset.sum_coe]
 congr 1
 rw [List.map_map]
 refine List.map_congr_left fun v _=> ?_
 dsimp only [Function.comp_apply]
 rw [Multiset.map_coe,Multiset.sum_coe,List.map_map]
 have hs : (List.map ((fun x => 5 ^ x) ∘ fun w => (List.filter (fun z => adj w z) (List.finRange n)).length)
   (List.filter (fun w=>adj v w) (List.finRange n)))=
   (List.map (fun w=>5^(((List.finRange n).map fun w=>((List.finRange n).filter (fun z=>adj w z)).length)[w.val]!))
   (List.filter (fun w=>adj v w) (List.finRange n))):=by
  refine List.map_congr_left fun w _=> ?_
  simp [List.getElem!_eq_getElem?_getD]
 rw [hs]
open Classical in
lemma ZjP {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
  {adj₁ adj₂:Fin n ->Fin n ->Bool}
  (h1:∀ u v,adj₁ u v=true↔G₁.Adj u v)
  (h2:∀ u v,adj₂ u v=true↔G₂.Adj u v)
  (φ:G₁ ≃g G₂):
  Zls n adj₁=Zls n adj₂:=by
 rw [<- Zjv, <- Zjv,
   ZjK h1 h2 φ]
lemma Zjx {n r s : ℕ}
  (P:Fin n ->ℤ×ℤ) (E:List (Fin n×Fin n)) (F:Fin r ->Fin n×Fin n×Fin n)
  (hU:Zly n r P E F=true)
  (fs:List (TForest r s))
  (hnd:(fs.map fun t=>Zls (n+s) (ZlG (ZlY E) F t)).Nodup)
  (Q:SimpleGraph (Fin (n+s)) ->Prop)
  (hQ:∀ t∈fs,Q (Zmw (ZlL E (Zkx hU)) F t)):
  ZlF (n+s) fs.length Q:=by
 obtain ⟨S,hSG,hSF⟩:=Zkp P E F hU
 refine ⟨fun i=>Zmw (ZlL E (Zkx hU)) F (fs.get i),?_,?_⟩
 · intro i; have hv:=ZkN S (fs.get i); rw [hSG,hSF] at hv; exact ⟨hv.1,hv.2.1,hv.2.2,hQ _ (List.get_mem fs i)⟩
 ·
  intro i j ⟨φ⟩
  have haS := ZjP
   (ZkM _ (ZlY E) (fun _ _=>Iff.rfl) F (fs.get i))
   (ZkM _ (ZlY E) (fun _ _=>Iff.rfl) F (fs.get j)) φ
  rw [List.nodup_iff_injective_getElem] at hnd
  have h:=@hnd ⟨i.val,by simp⟩ ⟨j.val,by simp⟩ (by simpa using haS)
  exact Fin.ext (congrArg (Fin.val:Fin (fs.map _).length ->ℕ) h)
open Classical in
lemma Zkf {n r s k K : ℕ}
  (P:Fin n ->ℤ×ℤ) (E:List (Fin n×Fin n)) (F:Fin r ->Fin n×Fin n×Fin n)
  (hU:Zly n r P E F=true)
  (hao:∀ v:Fin n,4<=Znf n (ZlY E) v)
  (hdg:0<K)
  (hdM:(Znk n (ZlY E)).length<=K)
  (haW:K*k<=ZmN s r+K - 1):
  ZlF (n+s) k (fun G=>
   (Znt G).card=n∧
   Nonempty (G.induce (Znt G:Set (Fin (n+s))) ≃g ZlL E (Zkx hU))):=by
 obtain ⟨S,hSG,hSF⟩:=Zkp P E F hU
 have hfd:Zlv F:=hSF ▸ Zjw S
 have hb9:∀ v:Fin n,4<=(ZlL E (Zkx hU)).degree v:=fun v=>by
  rw [<- ZkF _ (ZlY E) (fun _ _=>Iff.rfl)]
  exact hao v
 letI:Fintype (TForest r s):=Zlq s r
 apply Zjq (K := K) hdg
  (fun t:TForest r s=>Zmw (ZlL E (Zkx hU)) F t)
 · intro t; have hv:=ZkN S t; rw [hSG,hSF] at hv; have hW:=ZjF (ZlL E (Zkx hU)) F t hb9; refine ⟨hv.1,hv.2.1,hv.2.2,?_,⟨hW.symm⟩⟩; have hc:=Fintype.card_congr hW.toEquiv; simpa [Fintype.card_coe] using hc.symm
 · intro t; exact le_trans (ZjN _ (ZlY E) (fun _ _=>Iff.rfl) F hfd hb9 t) hdM
 · rw [ZlI s r]; exact haW
def Znj:=ZlL Znl (Zkx Zne)
def ZmX:=ZlL Znc (Zkx ZmF)
def ZmA:=ZlL ZmK (Zkx Zmv)
def ZmJ:=ZlL ZmT (Zkx Zmh)
def Zmz:=ZlL ZmP (Zkx Zml)
def Zmr:=ZlL Zms (Zkx Zmd)
lemma Zkz:¬ Nonempty (Zmz ≃g ZmJ):=by
 rintro ⟨φ⟩
 have h := ZjK
  (G₁:=Zmz) (G₂:=ZmJ)
  (adj₁:=ZlY ZmP) (adj₂:=ZlY ZmT)
  (fun _ _=>Iff.rfl) (fun _ _=>Iff.rfl) φ
 have hO:Zlp 8 (ZlY ZmP)≠Zlp 8 (ZlY ZmT):=by decide
 exact hO h
def Zmt : List (TForest 3 0) := [
 .nil
]
def Zmi : List (TForest 3 1) := [
 .Kt .nil
]
def Zmo : List (TForest 3 2) := [
 .Kt (.Kt .nil)
]
def Zmu : List (TForest 3 3) := [
 .Kt (.Kt (.Kt .nil)),
 .Kt (.Kt (.Ks (.Kt .nil))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))
]
def Zmm : List (TForest 3 4) := [
 .Kt (.Kt (.Kt (.Kt .nil))),
 .Kt (.Kt (.Kt (.Ks (.Kt .nil)))),
 .Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Kt .nil))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt .nil)))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))))
]
def Zmk : List (TForest 3 5) := [
 .Kt (.Kt (.Kt (.Kt (.Kt .nil)))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt .nil))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Kt .nil))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt .nil)))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))))
]
def Zmp : List (TForest 3 6) := [
 .Kt (.Kt (.Kt (.Kt (.Kt (.Kt .nil))))),
 .Kt (.Kt (.Kt (.Kt (.Kt (.Ks (.Kt .nil)))))),
 .Kt (.Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Kt .nil)))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Kt (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Kt (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Kt .nil))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Kt .nil)))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt (.Kt .nil)))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Kt .nil))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))),
 .Kt (.Kt (.Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))))))))))
]
def ZlZ : List (TForest 7 2) := [
 .Kt (.Kt .nil),
 .Kt (.Ks (.Ks (.Ks (.Kt .nil)))),
 .Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))),
 .Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))
]
def ZlW : List (TForest 7 3) := [
 .Kt (.Kt (.Kt .nil)),
 .Kt (.Kt (.Ks (.Kt .nil))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Kt .nil))))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))))),
 .Kt (.Kt (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))))),
 .Kt (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil))))))),
 .Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Kt .nil)))))))),
 .Kt (.Ks (.Ks (.Ks (.Kt (.Ks (.Ks (.Ks (.Ks (.Kt .nil)))))))))
]
lemma ZkK:(Zmt.map fun t=>Zls 4 (ZlG (ZlY Znl) Znn t)).Nodup:=by decide
lemma ZkT:(Zmi.map fun t=>Zls 5 (ZlG (ZlY Znl) Znn t)).Nodup:=by decide
lemma ZkZ:(Zmo.map fun t=>Zls 6 (ZlG (ZlY Znl) Znn t)).Nodup:=by decide
lemma ZkJ:(Zmu.map fun t=>Zls 7 (ZlG (ZlY Znl) Znn t)).Nodup:=by decide
lemma ZkL:(Zmm.map fun t=>Zls 8 (ZlG (ZlY Znl) Znn t)).Nodup:=by decide
lemma ZkS:(Zmk.map fun t=>Zls 9 (ZlG (ZlY Znl) Znn t)).Nodup:=by decide
def Zna:List ℕ:=[656812912555500,244025114564000,244269571798250,244283663764250,194777691174250,9528931662750,193608844919750,24268353109250,195312199970500,24280582575250,194134202644000,23878707728750,194101627368000,23866132452750,193893097381750,23789630962500]
def ZmV:List ℕ:=[195060249116500,9840797627500,195007193198500,24786174644000,195583070946750,24381925055500,194330672164250,23950648753000,195072469082500,9856098511500,24811472028000,9318028862750,186885450305000,9379537405000,187160398175250,11201812006250]
def Znd:List ℕ:=[1077594353000,508729923750,976468918500,7941198646250,1911087212500,9402561361000,1787788606000,7725261469750,1053390174750,7666824343500,1030363880500,186911243687000,185690619532500,7658695735500,9608297627500]
def ZmY:List ℕ:=[187231484631250,9363811361000,185995778510750,9097790380500,185780852630500,9051303828250,11337132008500,9465230491250,9397249949000,188452206921750,9668598511500,11637116321000,188645561598000,9768225713750,187172436141250]
lemma Zlg:((Zmp.take 16).map fun t=>Zls 10 (ZlG (ZlY Znl) Znn t))=Zna:=by decide
lemma Zlf:(((Zmp.drop 16).take 16).map fun t=>Zls 10 (ZlG (ZlY Znl) Znn t))=ZmV:=by decide
lemma Zlc:(((Zmp.drop 32).take 15).map fun t=>Zls 10 (ZlG (ZlY Znl) Znn t))=Znd:=by decide
lemma Zld:((Zmp.drop 47).map fun t=>Zls 10 (ZlG (ZlY Znl) Znn t))=ZmY:=by decide
lemma ZkI:(Zmp.map fun t=>Zls 10 (ZlG (ZlY Znl) Znn t)).Nodup:=by
 have hcz : Zmp = Zmp.take 16 ++ (Zmp.drop 16).take 16 ++
   (Zmp.drop 32).take 15++Zmp.drop 47:=by
  decide
 rw [hcz, List.map_append, List.map_append, List.map_append,
   Zlg,Zlf,Zlc,Zld]
 decide
lemma ZkA:(ZlZ.map fun t=>Zls 8 (ZlG (ZlY Znc) Znb t)).Nodup:=by decide
lemma ZkB:(ZlW.map fun t=>Zls 9 (ZlG (ZlY Znc) Znb t)).Nodup:=by decide
open Classical in
lemma Zlh (s : ℕ) (fs : List (TForest 3 s))
  (hnd:(fs.map fun t=>Zls (4+s) (ZlG (ZlY Znl) Znn t)).Nodup):
  ZlF (4+s) fs.length (fun G=>(Znt G).card=0):=
 Zjx Zns Znl Znn Zne fs hnd
  (fun G=>(Znt G).card=0)
  (fun t _=>by rw [ZjH t,Finset.card_empty])
open Classical in
lemma Zka (s : ℕ) (fs : List (TForest 7 s))
  (hnd:(fs.map fun t=>Zls (6+s) (ZlG (ZlY Znc) Znb t)).Nodup):
  ZlF (6+s) fs.length (fun G=>(Znt G).card=6):=
 Zjx Znp Znc Znb ZmF fs hnd
  (fun G=>(Znt G).card=6)
  (fun t _=>by
   change (Znt (Zmw ZmX Znb t)).card=6
   have hao:∀ v:Fin 6,4<=ZmX.degree v:=fun v=>by
    rw [<- ZkF _ (ZlY Znc) (fun _ _=>Iff.rfl)]; exact ZlT v
   have hW:=ZjF ZmX Znb t hao
   have hc:=Fintype.card_congr hW.toEquiv
   simpa [Fintype.card_coe] using hc.symm)
open Classical in
lemma ZjL {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
  (h:(Znt G₁).card≠(Znt G₂).card):¬ Nonempty (G₁ ≃g G₂):=by
 rintro ⟨φ⟩; exact h (Zkh φ)
open Classical in
lemma ZkD {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
  (h1:Nonempty (G₁.induce (Znt G₁:Set (Fin n)) ≃g Zmz))
  (h2:Nonempty (G₂.induce (Znt G₂:Set (Fin n)) ≃g ZmJ)):
  ¬ Nonempty (G₁ ≃g G₂):=by
 rintro ⟨φ⟩
 rcases h1 with ⟨ψ₁⟩
 rcases h2 with ⟨ψ₂⟩
 exact Zkz ⟨ψ₁.symm.trans ((ZkW φ).trans ψ₂)⟩
open Classical in
lemma ZmS:HasGraphInjection {p:DyckWord // p.semilength=0} 4 (fun e=>e=3*4 - 6):=
 Zjt (Zlh 0 Zmt ZkK)
  (by rw [show 4 - 4=0 by decide,ZlR.1]; decide)
open Classical in
lemma ZmB:HasGraphInjection {p:DyckWord // p.semilength=1} 5 (fun e=>e=3*5 - 6):=
 Zjt (Zlh 1 Zmi ZkT)
  (by rw [show 5 - 4=1 by decide,ZlR.2.1]; decide)
open Classical in
lemma ZmG:HasGraphInjection {p:DyckWord // p.semilength=2} 6 (fun e=>e=3*6 - 6):=by
 have hk4:=Zlh 2 Zmo ZkZ
 have hY := (Zkf (s := 0) (k := 1) (K := 48)
  Znp Znc Znb ZmF ZlT (by decide) Zmn (by decide)).mono (fun _ h=>h.1)
 have haf:=hk4.append hY (fun _ _ h1 h2=>ZjL (by omega))
 exact Zjt haf (by rw [show 6 - 4=2 by decide,ZlR.2.2.1]; decide)
open Classical in
lemma ZmE:HasGraphInjection {p:DyckWord // p.semilength=3} 7 (fun e=>e=3*7 - 6):=by
 have hk4:=Zlh 3 Zmu ZkJ
 have hY := (Zkf (s := 1) (k := 1) (K := 48)
  Znp Znc Znb ZmF ZlT (by decide) Zmn (by decide)).mono (fun _ h=>h.1)
 have hag := (Zkf (s := 0) (k := 1) (K := 20)
  Zni ZmK ZmM Zmv ZlN (by decide) Zma (by decide)).mono (fun _ h=>h.1)
 have h12:=hk4.append hY (fun _ _ h1 h2=>ZjL (by omega))
 have haB:=h12.append hag (fun _ _ h1 h2=>by
  rcases h1 with h1 | h1<;>exact ZjL (by omega))
 exact Zjt haB (by rw [show 7 - 4=3 by decide,ZlR.2.2.2.1]; decide)
open Classical in
lemma ZmU:HasGraphInjection {p:DyckWord // p.semilength=4} 8 (fun e=>e=3*8 - 6):=by
 have hk4:=Zlh 4 Zmm ZkL
 have hY:=Zka 2 ZlZ ZkA
 have hag := (Zkf (s := 1) (k := 1) (K := 20)
  Zni ZmK ZmM Zmv ZlN (by decide) Zma (by decide)).mono (fun _ h=>h.1)
 have hay := Zkf (s := 0) (k := 1) (K := 8)
  Znm ZmP ZmR Zml ZlO (by decide) ZlV (by decide)
 have haz := Zkf (s := 0) (k := 1) (K := 24)
  Znh ZmT ZmI Zmh ZlH (by decide) ZlU (by decide)
 have har := (hay.append haz (fun _ _ h1 h2 => ZkD h1.2 h2.2)).mono
  (fun _ h=>by rcases h with h | h<;>exact h.1)
 have h12:=hk4.append hY (fun _ _ h1 h2=>ZjL (by omega))
 have haB:=h12.append hag (fun _ _ h1 h2=>by
  rcases h1 with h1 | h1<;>exact ZjL (by omega))
 have haA:=haB.append har (fun _ _ h1 h2=>by
  rcases h1 with (h1 | h1) | h1<;>exact ZjL (by omega))
 exact Zjt haA (by rw [show 8 - 4=4 by decide,ZlR.2.2.2.2.1]; decide)
open Classical in
lemma Zmy:HasGraphInjection {p:DyckWord // p.semilength=5} 9 (fun e=>e=3*9 - 6):=by
 have hk4:=Zlh 5 Zmk ZkS
 have hY:=Zka 3 ZlW ZkB
 have hag := (Zkf (s := 2) (k := 4) (K := 20)
  Zni ZmK ZmM Zmv ZlN (by decide) Zma (by decide)).mono (fun _ h=>h.1)
 have hay := Zkf (s := 1) (k := 2) (K := 8)
  Znm ZmP ZmR Zml ZlO (by decide) ZlV (by decide)
 have haz := Zkf (s := 1) (k := 1) (K := 24)
  Znh ZmT ZmI Zmh ZlH (by decide) ZlU (by decide)
 have haD := (Zkf (s := 0) (k := 1) (K := 4)
  ZmZ Zms Zmj Zmd Zlu (by decide) ZlE (by decide)).mono (fun _ h=>h.1)
 have har := (hay.append haz (fun _ _ h1 h2 => ZkD h1.2 h2.2)).mono
  (fun _ h=>by rcases h with h | h<;>exact h.1)
 have h12:=hk4.append hY (fun _ _ h1 h2=>ZjL (by omega))
 have haB:=h12.append hag (fun _ _ h1 h2=>by
  rcases h1 with h1 | h1<;>exact ZjL (by omega))
 have haA:=haB.append har (fun _ _ h1 h2=>by
  rcases h1 with (h1 | h1) | h1<;>exact ZjL (by omega))
 have hbl:=haA.append haD (fun _ _ h1 h2=>by
  rcases h1 with ((h1 | h1) | h1) | h1<;>exact ZjL (by omega))
 exact Zjt hbl (by rw [show 9 - 4=5 by decide,ZlR.2.2.2.2.2.1]; decide)
open Classical in
lemma Zmq:HasGraphInjection {p:DyckWord // p.semilength=6} 10 (fun e=>e=3*10 - 6):=by
 have hk4:=Zlh 6 Zmp ZkI
 have hY := (Zkf (s := 4) (k := 30) (K := 48)
  Znp Znc Znb ZmF ZlT (by decide) Zmn (by decide)).mono (fun _ h=>h.1)
 have hag := (Zkf (s := 3) (k := 21) (K := 20)
  Zni ZmK ZmM Zmv ZlN (by decide) Zma (by decide)).mono (fun _ h=>h.1)
 have hay := Zkf (s := 2) (k := 11) (K := 8)
  Znm ZmP ZmR Zml ZlO (by decide) ZlV (by decide)
 have haz := Zkf (s := 2) (k := 4) (K := 24)
  Znh ZmT ZmI Zmh ZlH (by decide) ZlU (by decide)
 have haD := (Zkf (s := 1) (k := 4) (K := 4)
  ZmZ Zms Zmj Zmd Zlu (by decide) ZlE (by decide)).mono (fun _ h=>h.1)
 have har := (hay.append haz (fun _ _ h1 h2 => ZkD h1.2 h2.2)).mono
  (fun _ h=>by rcases h with h | h<;>exact h.1)
 have h12:=hk4.append hY (fun _ _ h1 h2=>ZjL (by omega))
 have haB:=h12.append hag (fun _ _ h1 h2=>by
  rcases h1 with h1 | h1<;>exact ZjL (by omega))
 have haA:=haB.append har (fun _ _ h1 h2=>by
  rcases h1 with (h1 | h1) | h1<;>exact ZjL (by omega))
 have hbl:=haA.append haD (fun _ _ h1 h2=>by
  rcases h1 with ((h1 | h1) | h1) | h1<;>exact ZjL (by omega))
 exact Zjt hbl (by rw [show 10 - 4=6 by decide,ZlR.2.2.2.2.2.2.1]; decide)
open Classical in
lemma Zmf:HasGraphInjection {p:DyckWord // p.semilength=7} 11 (fun e=>e=3*11 - 6):=by
 have hY := (Zkf (s := 5) (k := 175) (K := 48)
  Znp Znc Znb ZmF ZlT (by decide) Zmn (by decide)).mono (fun _ h=>h.1)
 have hag := (Zkf (s := 4) (k := 129) (K := 20)
  Zni ZmK ZmM Zmv ZlN (by decide) Zma (by decide)).mono (fun _ h=>h.1)
 have hay := Zkf (s := 3) (k := 79) (K := 8)
  Znm ZmP ZmR Zml ZlO (by decide) ZlV (by decide)
 have haz := Zkf (s := 3) (k := 27) (K := 24)
  Znh ZmT ZmI Zmh ZlH (by decide) ZlU (by decide)
 have haD := (Zkf (s := 2) (k := 30) (K := 4)
  ZmZ Zms Zmj Zmd Zlu (by decide) ZlE (by decide)).mono (fun _ h=>h.1)
 have har := (hay.append haz (fun _ _ h1 h2 => ZkD h1.2 h2.2)).mono
  (fun _ h=>by rcases h with h | h<;>exact h.1)
 have h12:=hY.append hag (fun _ _ h1 h2=>ZjL (by omega))
 have haB:=h12.append har (fun _ _ h1 h2=>by
  rcases h1 with h1 | h1<;>exact ZjL (by omega))
 have haA:=haB.append haD (fun _ _ h1 h2=>by
  rcases h1 with (h1 | h1) | h1<;>exact ZjL (by omega))
 exact Zjt haA (by rw [show 11 - 4=7 by decide,ZlR.2.2.2.2.2.2.2.1]; decide)
open Classical in
lemma Zme:HasGraphInjection {p:DyckWord // p.semilength=8} 12 (fun e=>e=3*12 - 6):=by
 have hY := (Zkf (s := 6) (k := 1034) (K := 48)
  Znp Znc Znb ZmF ZlT (by decide) Zmn (by decide)).mono (fun _ h=>h.1)
 have hag := (Zkf (s := 5) (k := 797) (K := 20)
  Zni ZmK ZmM Zmv ZlN (by decide) Zma (by decide)).mono (fun _ h=>h.1)
 have h12:=hY.append hag (fun _ _ h1 h2=>ZjL (by omega))
 exact Zjt h12 (by rw [show 12 - 4=8 by decide,ZlR.2.2.2.2.2.2.2.2.1]; decide)
open Classical in
lemma Zlw (m : ℕ) :
  HasGraphInjection {p:DyckWord // p.semilength=(m+13) - 4} (m+13) (fun e=>e=3*(m+13) - 6):=by
 have hY := Zkf (s := m + 7) (k := catalan (m + 9)) (K := 48)
  Znp Znc Znb ZmF ZlT (by decide) Zmn (by have h:=ZkV m; omega)
 have hh:6+(m+7)=m+13:=by omega
 rw [hh] at hY
 exact Zjt hY (by rw [show m+13 - 4=m+9 by omega])
end OMA_mo_458525_H3
open OMA_mo_458525_H3 in
theorem OMAR1.h3_proof:OMAR1.H3:=by
 intro n hn
 match n with
 | 4=>exact ZmS
 | 5=>exact ZmB
 | 6=>exact ZmG
 | 7=>exact ZmE
 | 8=>exact ZmU
 | 9=>exact Zmy
 | 10=>exact Zmq
 | 11=>exact Zmf
 | 12=>exact Zme
 | m+13=>exact Zlw m
namespace OMAR1H1
open OMA.S_mo_458525
theorem ncard_iso {n : ℕ} {G G' : SimpleGraph (Fin n)} (e : G ≃g G') :
    G.edgeSet.ncard=G'.edgeSet.ncard:=by
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet
theorem h1_of_h2 (h2:OMAR1.H2):OMAR1.H1:=by
  intro n hn
  obtain ⟨k,rfl⟩:∃ k,n=k+3:=⟨n - 3,by omega⟩
  have hk:1≤k:=by omega
  choose f hf hinj using fun m=>h2 k m hk
  have hs:∀ p:{p:DyckWord // p.semilength=k+3 - 3},p.1.semilength=k:=fun p=>by
    simpa using p.2
  have tr : ∀ (q : DyckWord) (hq : q.semilength = k) (m : ℕ) (h : returnCount q = m),
      f m ⟨q,hq,h⟩=f (returnCount q) ⟨q,hq,rfl⟩:=by
    rintro q hq m rfl; rfl
  refine ⟨fun p => f (returnCount p.1) ⟨p.1, hs p, rfl⟩,
    fun p=>⟨(hf _ _).1,(hf _ _).2.1,trivial⟩,?_⟩
  rintro p q ⟨e⟩
  have hm:returnCount p.1=returnCount q.1:=by
    have a1:=(hf (returnCount p.1) ⟨p.1,hs p,rfl⟩).2.2
    have a2:=(hf (returnCount q.1) ⟨q.1,hs q,rfl⟩).2.2
    have a3:=ncard_iso e
    simp only at a3
    omega
  change f (returnCount p.1) ⟨p.1,hs p,rfl⟩ ≃g f (returnCount q.1) ⟨q.1,hs q,rfl⟩ at e
  rw [← tr q.1 (hs q) (returnCount p.1) hm.symm] at e
  have:=hinj _ _ _ ⟨e⟩
  exact Subtype.ext (congrArg (fun x=>x.1) this)
end OMAR1H1

theorem OMA.solution : type_of% @OMA.S_mo_458525.main :=
  ⟨OMAR1H1.h1_of_h2 OMAR1.h2_proof, OMAR1.h2_proof, OMAR1.h3_proof⟩
