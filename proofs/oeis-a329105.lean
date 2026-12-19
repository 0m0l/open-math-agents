import OMAStatements.S_oeis_a329105
/- A329105. The trinomial normalization reuses the A329107 reduction by perturbedmuffin. -/
section
namespace A329105.CartierResidue
open scoped BigOperators
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
abbrev Laurent (G:Type*):=AddMonoidAlgebra ℤ G
noncomputable def act (f:Laurent G) (v:G → ℤ) (e:G):ℤ :=
 f.coeff.sum fun a c => c*v (e - a)
@[simp] lemma act_single (a:G) (c:ℤ) (v:G → ℤ) (e:G) :
   act (single a c:Laurent G) v e=c*v (e - a):=by
 simp [act,Finsupp.sum_single_index]
@[simp] lemma act_add (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f+g) v e=act f v e+act g v e:=by
 classical
 simp only [act,coeff_add]
 exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)
@[simp] lemma act_add_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v+w) e=act f v e+act f w e:=by
 simp only [act,Finsupp.sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
@[simp] lemma act_one (v:G → ℤ) (e:G):act (1:Laurent G) v e=v e:=by
 change act (single 0 1:Laurent G) v e=_
 simp
lemma induction_single_add {R:Type*} [Semiring R] {P:AddMonoidAlgebra R G → Prop} (f:AddMonoidAlgebra R G)
   (hs:∀ a c,P (single a c))
   (ha:∀ a b,P a → P b → P (a+b)):P f:=by
 have h:∀ fc:G →₀ R,P (ofCoeff fc):=by
   intro fc
   induction fc using Finsupp.induction_linear with
   | zero => simpa using hs 0 0
   | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
   | single a c => exact hs a c
 exact h f.coeff
lemma act_mul (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f*g) v e=act f (act g v) e:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp [single_mul_single,mul_assoc,sub_sub]
   | ha f g hf hg => simp [mul_add,hf,hg,mul_add]
 | ha f g hf hg => simp [add_mul,hf,hg]
lemma act_coeff (f g:Laurent G) (e:G):act f g.coeff e=(f*g).coeff e:=by
 rw [coeff_mul_apply_left]
 simp only [act,sub_eq_add_neg,add_comm e]
@[simp] lemma act_zsmul_left (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act (k • f) v e=k*act f v e:=by
 induction f using induction_single_add with
 | hs a c => simp [smul_single,mul_assoc]
 | ha f g hf hg => simp only [smul_add,act_add,hf,hg,mul_add]
lemma coeff_int_mul (f:Laurent G) (z:ℤ) (a:G) :
   ((z:Laurent G)*f).coeff a=z*f.coeff a:=by
 have hz:(z:Laurent G)=z • (1:Laurent G):=by simp [zsmul_eq_mul]
 rw [hz, ← act_coeff,act_zsmul_left,act_one]
@[simp] lemma act_int_mul (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act f (fun a => k*v a) e=k*act f v e:=by
 simp only [act,Finsupp.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a _
 ring
noncomputable def logPolyOver {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G):AddMonoidAlgebra R G :=
 ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a:R)*f.coeff a) (by
   intro a ha
   exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h,mul_zero]))))
@[simp] lemma logPolyOver_coeff {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G) (a:G) :
   (logPolyOver w f).coeff a=(w a:R)*f.coeff a:=rfl
lemma logPolyOver_add {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f+g)=logPolyOver w f+logPolyOver w g:=by
 ext e
 simp [mul_add]
lemma logPolyOver_single {R:Type*} [CommRing R] (w:G →+ ℤ) (a:G) (c:R) :
   logPolyOver w (single a c)=single a ((w a:R)*c):=by
 classical
 ext e
 by_cases h:a=e
 · subst e; simp
 · simp [coeff_single,h]
lemma logPolyOver_mul {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f*g)=logPolyOver w f*g+f*logPolyOver w g:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp only [single_mul_single,logPolyOver_single,map_add,Int.cast_add, ← single_add]; congr 1; ring
   | ha f g hf hg => simp only [mul_add,logPolyOver_add,hf,hg]; abel
 | ha f g hf hg => simp only [add_mul,logPolyOver_add,hf,hg]; abel
noncomputable abbrev logPoly (w:G →+ ℤ) (f:Laurent G):Laurent G:=logPolyOver w f
@[simp] lemma logPoly_coeff (w:G →+ ℤ) (f:Laurent G) (a:G) :
   (logPoly w f).coeff a=w a*f.coeff a:=by
 simpa only [Int.cast_id] using logPolyOver_coeff w f a
lemma logPoly_add (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f+g)=logPoly w f+logPoly w g:=logPolyOver_add w f g
lemma logPoly_single (w:G →+ ℤ) (a:G) (c:ℤ) :
   logPoly w (single a c)=single a (w a*c):=by
 simpa only [Int.cast_id] using logPolyOver_single w a c
lemma logPoly_mul (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f*g)=logPoly w f*g+f*logPoly w g:=logPolyOver_mul w f g
lemma logPoly_pow_succ (w:G →+ ℤ) (f:Laurent G) (n:ℕ) :
   logPoly w (f^(n+1))=(n+1:ℤ) • (f^n*logPoly w f):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ f (n+1),logPoly_mul,ih,smul_mul_assoc,Nat.cast_succ,add_smul,one_smul]
   have h:f^n*logPoly w f*f=f^(n+1)*logPoly w f:=by
     rw [mul_assoc,mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
   rw [h,add_smul,add_smul,one_smul]
lemma act_log_zero (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) :
   act f (fun a => w a*v a) 0=-act (logPoly w f) v 0:=by
 classical
 induction f using induction_single_add with
 | hs a c => simp [logPoly_single]; ring
 | ha f g hf hg => simp only [act_add,logPoly_add,hf,hg]; ring
lemma dvd_act_log (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) (n:ℕ) :
   (n+1:ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0:=by
 rw [act_log_zero,logPoly_pow_succ]
 refine ⟨-act (f^n*logPoly w f) v 0, ?_⟩
 rw [act_zsmul_left,mul_neg]
@[simp] lemma act_sub_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v - w) e=act f v e - act f w e:=by
 simp only [act,Finsupp.sum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma dvd_act_of_pointwise (f:Laurent G) (v:G → ℤ) (e:G) (m:ℤ)
   (h:∀ a,m ∣ v a):m ∣ act f v e:=by
 exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _
abbrev XYZ:=ℤ × ℤ × ℤ
def xExp:XYZ →+ ℤ where
 toFun:=Prod.fst
 map_zero':=rfl
 map_add' _ _:=rfl
def yExp:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def zExp:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
def CartierCondition (p r:ℕ) (W:XYZ → ℤ):Prop :=
 ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ e.1 → (p:ℤ)^s ∣ e.2.1 →
   (p:ℤ)^s ∣ e.2.2 → (p:ℤ)^s ∣ W e
lemma cartier_decompose (p r:ℕ) (hp:p.Prime) (W:XYZ → ℤ)
   (hw:CartierCondition p r W) :
   ∃ Vx Vy Vz R:XYZ → ℤ,
     ∀ e,W e=e.1*Vx e+e.2.1*Vy e+e.2.2*Vz e+(p:ℤ)^r*R e:=by
 have hv:∀ e:XYZ, ∃ vx vy vz R:ℤ,
     W e=e.1*vx+e.2.1*vy+e.2.2*vz+(p:ℤ)^r*R:=by
   intro e
   let m:ℤ:=(p:ℤ)^r
   let g₁:=Int.gcd e.2.2 m
   let g₂:=Int.gcd e.2.1 (g₁:ℤ)
   let g:=Int.gcd e.1 (g₂:ℤ)
   have hg₁z:(g₁:ℤ) ∣ e.2.2:=Int.gcd_dvd_left _ _
   have hg₁m:(g₁:ℤ) ∣ m:=Int.gcd_dvd_right _ _
   have hg₂y:(g₂:ℤ) ∣ e.2.1:=Int.gcd_dvd_left _ _
   have hg₂₁:(g₂:ℤ) ∣ (g₁:ℤ):=Int.gcd_dvd_right _ _
   have hgx:(g:ℤ) ∣ e.1:=Int.gcd_dvd_left _ _
   have hg₂:(g:ℤ) ∣ (g₂:ℤ):=Int.gcd_dvd_right _ _
   have hgm:g ∣ p^r:=by
     have hd:(g:ℤ) ∣ (p:ℤ)^r:=hg₂.trans (hg₂₁.trans hg₁m)
     exact_mod_cast hd
   obtain ⟨s,hs,he⟩:=(Nat.dvd_prime_pow hp).1 hgm
   have hg':(g:ℤ)=(p:ℤ)^s:=by exact_mod_cast he
   have hf:(g:ℤ) ∣ W e:=by
     rw [hg'] at hgx hg₂ ⊢
     exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
   obtain ⟨k,hk⟩:=hf
   refine ⟨Int.gcdA e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k, ?_⟩
   change W e=_+m*_
   rw [hk]
   have h₀:(g:ℤ)=_:=Int.gcd_eq_gcd_ab e.1 (g₂:ℤ)
   have h₁:(g₂:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.1 (g₁:ℤ)
   have h₂:(g₁:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.2 m
   linear_combination k*h₀+k*(Int.gcdB e.1 (g₂:ℤ))*h₁ +
     k*(Int.gcdB e.1 (g₂:ℤ))*(Int.gcdB e.2.1 (g₁:ℤ))*h₂
 choose vx vy vz rem h using hv
 exact ⟨vx,vy,vz,rem,h⟩
theorem dvd_const_of_cartier (p r k:ℕ) (hp:p.Prime) (hn:p^r ∣ k+2)
   (F H:Laurent XYZ) (W:XYZ → ℤ) (hw:CartierCondition p r W)
   (hW:∀ e,(p:ℤ)^r ∣ act (F^2) W e - H.coeff e) :
   (p:ℤ)^r ∣ (F^k*H).coeff 0:=by
 have hn':(p:ℤ)^r ∣ (k:ℤ)+1+1:=by
   exact_mod_cast hn
 obtain ⟨vx,vy,vz,rem,h⟩:=cartier_decompose p r hp W hw
 let vx':XYZ → ℤ:=fun e => xExp e*vx e
 let vy':XYZ → ℤ:=fun e => yExp e*vy e
 let vz':XYZ → ℤ:=fun e => zExp e*vz e
 have he:W=vx'+vy'+vz'+fun e => (p:ℤ)^r*rem e:=funext h
 have d1:=hn'.trans (dvd_act_log xExp F vx (k+1))
 have d2:=hn'.trans (dvd_act_log yExp F vy (k+1))
 have d3:=hn'.trans (dvd_act_log zExp F vz (k+1))
 have dW:(p:ℤ)^r ∣ act (F^(k+2)) W 0:=by
   rw [he,act_add_right,act_add_right,act_add_right,act_int_mul]
   exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
 have hd:=dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p:ℤ)^r) hW
 rw [act_sub_right, ← act_mul, ← pow_add,act_coeff] at hd
 exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])
end A329105.CartierResidue
end
section
namespace A329105.SparseLaurent
open AddMonoidAlgebra A329105.CartierResidue
abbrev Exp:=ℤ × ℤ × ℤ × ℤ
abbrev Term:=Exp × ℤ
abbrev Data:=List Term
noncomputable def eval (xs:Data):Laurent Exp :=
 (xs.map (fun t => single t.1 t.2)).sum
@[simp] lemma eval_nil:eval []=0:=rfl
@[simp] lemma eval_cons (t:Term) (xs:Data) :
   eval (t::xs)=single t.1 t.2+eval xs:=rfl
@[simp] lemma eval_append (xs ys:Data):eval (xs++ys)=eval xs+eval ys:=by
 simp [eval]
@[simp] lemma eval_perm {xs ys:Data} (h:xs.Perm ys):eval xs=eval ys :=
 (h.map _).sum_eq
def insertHead (t:Term):Data → Data
 | [] => if t.2=0 then [] else [t]
 | u::us => if t.1=u.1 then
     if t.2+u.2=0 then us else (t.1,t.2+u.2)::us
   else if t.2=0 then u::us else t::u::us
private lemma eval_insert (t:Term) (xs:Data):eval (insertHead t xs)=single t.1 t.2+eval xs:=by
 rcases xs with _|⟨u,us⟩
 · simp only [insertHead]; split <;> simp_all
 · simp only [insertHead]; split
   · rename_i h
     simp only [eval_cons,← h]
     split <;> rename_i hh
     · have hz:single t.1 t.2+(single t.1 u.2:Laurent Exp)=0:=by
         rw [← single_add,hh,single_zero]
       simp only [← add_assoc,hz,zero_add]
     · rw [eval_cons,← add_assoc,← single_add]
   · split <;> simp_all
def squash:Data → Data
 | [] => []
 | t::ts => insertHead t (squash ts)
lemma eval_squash (xs:Data):eval (squash xs)=eval xs:=by
 induction xs with
 | nil => rfl
 | cons _ xs h => simp [squash,eval_insert,h]
def leExp (a b:Exp):Bool :=
 if a.1≠b.1 then decide (a.1<b.1)
 else if a.2.1≠b.2.1 then decide (a.2.1<b.2.1)
 else if a.2.2.1≠b.2.2.1 then decide (a.2.2.1<b.2.2.1)
 else decide (a.2.2.2≤b.2.2.2)
def mergeFuel:ℕ → Data → Data → Data
 | 0,xs,ys => xs++ys
 | _+1, [],ys => ys
 | _+1,xs, [] => xs
 | n+1,x::xs,y::ys =>
   if x.1=y.1 then insertHead (x.1,x.2+y.2) (mergeFuel n xs ys)
   else if leExp x.1 y.1 then x::mergeFuel n xs (y::ys) else y::mergeFuel n (x::xs) ys
private lemma eval_mergeFuel (n:ℕ) (xs ys:Data):eval (mergeFuel n xs ys)=eval xs+eval ys:=by
 induction n generalizing xs ys with
 | zero => simp [mergeFuel]
 | succ n ih =>
   cases xs with
   | nil => simp [mergeFuel]
   | cons x xs =>
     cases ys with
     | nil => simp [mergeFuel]
     | cons y ys =>
       simp only [mergeFuel]
       split
       · rename_i h
         simp only [eval_insert,ih,eval_cons,← h,single_add]
         abel
       · split <;> simp only [eval_cons,ih] <;> abel
def merge (xs ys:Data):Data:=mergeFuel (xs.length+ys.length) xs ys
@[simp] theorem eval_merge (xs ys:Data):eval (merge xs ys)=eval xs+eval ys:=eval_mergeFuel _ xs ys
private def sortFuel:ℕ → Data → Data
 | 0,xs => xs
 | n+1,xs =>
   if xs.length≤1 then squash xs else
     let cut:=xs.length/2
     merge (sortFuel n (xs.take cut)) (sortFuel n (xs.drop cut))
private lemma eval_sortFuel (n:ℕ) (xs:Data):eval (sortFuel n xs)=eval xs:=by
 induction n generalizing xs with
 | zero => rfl
 | succ n ih =>
   simp only [sortFuel]
   split
   · exact eval_squash xs
   · rw [merge,eval_mergeFuel,ih,ih,← eval_append,List.take_append_drop]
def normalize (xs:Data):Data:=sortFuel xs.length xs
@[simp] lemma eval_normalize (xs:Data):eval (normalize xs)=eval xs:=by
 exact eval_sortFuel _ _
def mono (e:Exp) (a:ℤ):Data:=[(e,a)]
def const (a:ℤ):Data:=mono 0 a
def add (xs ys:Data):Data:=normalize (xs++ys)
def sum (xs:List Data):Data:=normalize xs.flatten
def scale (a:ℤ) (xs:Data):Data:=xs.map fun t => (t.1,a*t.2)
def sub (xs ys:Data):Data:=add xs (scale (-1) ys)
def mulTerm (t u:Term):Term:=(t.1+u.1,t.2*u.2)
def mul (xs ys:Data):Data:=normalize (xs.flatMap fun t => ys.map (mulTerm t))
def pow (xs:Data):ℕ → Data
 | 0 => const 1
 | n+1 => mul xs (pow xs n)
@[simp] lemma eval_mono (e:Exp) (c:ℤ):eval (mono e c)=single e c:=by simp [mono]
@[simp] lemma eval_const (c:ℤ):eval (const c)=(c:Laurent Exp):=by rw [const,eval_mono]; rfl
@[simp] lemma eval_add (xs ys:Data):eval (add xs ys)=eval xs+eval ys:=by simp [add]
@[simp] lemma eval_sum (xs:List Data):eval (sum xs)=(xs.map eval).sum:=by
 rw [sum,eval_normalize]
 induction xs with
 | nil => rfl
 | cons _ xs h => simp [h]
@[simp] lemma eval_scale (a:ℤ) (xs:Data):eval (scale a xs)=(a:Laurent Exp)*eval xs:=by
 induction xs with
 | nil => simp [scale]
 | cons t xs ih =>
   change eval ((t.1,a*t.2)::scale a xs)=_
   rw [eval_cons,ih,eval_cons,mul_add]
   change _=(single 0 a:Laurent Exp)*single t.1 t.2+_
   rw [single_mul_single,zero_add]
@[simp] lemma eval_sub (xs ys:Data):eval (sub xs ys)=eval xs-eval ys:=by simp [sub,sub_eq_add_neg]
private lemma eval_mul_left (t:Term) (ys:Data) :
   eval (ys.map (mulTerm t))=(single t.1 t.2:Laurent Exp)*eval ys:=by
 induction ys with
 | nil => simp
 | cons _ _ ih => simp [mulTerm,mul_add,single_mul_single,ih]
@[simp] lemma eval_mul (xs ys:Data):eval (mul xs ys)=eval xs*eval ys:=by
 induction xs with
 | nil => simp [mul]
 | cons t ts ih =>
   rw [mul,eval_normalize,List.flatMap_cons,eval_append,eval_mul_left,eval_cons,add_mul]
   rw [← ih,mul,eval_normalize]
@[simp] lemma eval_pow (xs:Data) (n:ℕ):eval (pow xs n)=eval xs^n:=by
 induction n with
 | zero => simp [pow]
 | succ n ih => rw [pow,eval_mul,ih,pow_succ']
def logMap (w:Exp →+ ℤ) (xs:Data):Data:=xs.map fun t => (t.1,w t.1*t.2)
@[simp] lemma eval_logMap (w:Exp →+ ℤ) (xs:Data):eval (logMap w xs)=logPoly w (eval xs):=by
 induction xs with
 | nil => ext e; simp [logMap]
 | cons t xs ih =>
   change eval ((t.1,w t.1*t.2)::logMap w xs)=_
   rw [eval_cons,ih,eval_cons,logPoly_add,logPoly_single]
def subst (f:Exp →+ Exp) (xs:Data):Data:=xs.map fun t => (f t.1,t.2)
@[simp] lemma eval_subst (f:Exp →+ Exp) (xs:Data) :
   eval (subst f xs)=AddMonoidAlgebra.mapDomainRingHom ℤ f (eval xs):=by
 induction xs with
 | nil => simp [subst]
 | cons t xs ih =>
   change eval ((f t.1,t.2)::subst f xs)=_
   rw [eval_cons,ih,eval_cons,map_add]
   change _=mapDomain f (single t.1 t.2:Laurent Exp)+_
   rw [mapDomain_single]
def paramExp:Exp →+ ℤ :=
 { toFun:=fun e => e.2.2.2
   map_zero':=rfl
   map_add':=fun _ _ => rfl }
def xExp:Exp →+ ℤ :=
 { toFun:=Prod.fst
   map_zero':=rfl
   map_add':=fun _ _ => rfl }
def yExp:Exp →+ ℤ :=
 { toFun:=fun e => e.2.1
   map_zero':=rfl
   map_add':=fun _ _ => rfl }
def parameter:Data:=mono (0,0,0,1) 1
def derivParam (xs:Data):Data:=mul (mono (0,0,0,-1) 1) (logMap paramExp xs)
end A329105.SparseLaurent
end
section
namespace A329105.PackedLaurent
open AddMonoidAlgebra A329105.CartierResidue
open scoped Pointwise
open SparseLaurent (Exp)
inductive Form where
 | atom (e:Exp) (n:ℤ)
 | add (x y:Form)
 | mul (x y:Form)
namespace Form
def constant (n:ℤ):=Form.atom 0 n
def scale (n:ℤ) (x:Form):=Form.mul (constant n) x
def sub (x y:Form):=Form.add x (scale (-1) y)
def pow (x:Form):ℕ → Form
 | 0 => constant 1
 | n+1 => Form.mul x (pow x n)
def sum (xs:List Form):Form:=xs.foldr Form.add (constant 0)
def subst (f:Exp →+ Exp):Form → Form
 | .atom e n => .atom (f e) n
 | .add x y => .add (subst f x) (subst f y)
 | .mul x y => .mul (subst f x) (subst f y)
def logDiff (f:Exp →+ ℤ):Form → Form
 | .atom e n => .atom e (f e*n)
 | .add x y => .add (logDiff f x) (logDiff f y)
 | .mul x y => .add (.mul (logDiff f x) y) (.mul x (logDiff f y))
noncomputable def denotation:Form → Laurent Exp
 | .atom e n => single e n
 | .add x y => denotation x+denotation y
 | .mul x y => denotation x*denotation y
@[simp] theorem denote_subst (f:Exp →+ Exp) (x:Form) :
   denotation (subst f x)=mapDomainRingHom ℤ f (denotation x):=by
 induction x with
 | atom e n => change _=mapDomain f (single e n:Laurent Exp); rw [mapDomain_single]; rfl
 | add x y hx hy => simp only [subst,denotation,hx,hy,map_add]
 | mul x y hx hy => simp only [subst,denotation,hx,hy,map_mul]
@[simp] theorem denote_logDiff (f:Exp →+ ℤ) (x:Form) :
   denotation (logDiff f x)=logPoly f (denotation x):=by
 induction x <;> simp only [logDiff,denotation,logPoly_add,logPoly_mul,logPoly_single, *]
def boundCoord (w:Exp →+ ℤ):Form → ℕ
 | .atom e _ => (w e).natAbs
 | .add x y => max (boundCoord w x) (boundCoord w y)
 | .mul x y => boundCoord w x+boundCoord w y
def zExp:Exp →+ ℤ where
 toFun e:=e.2.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def radius (x:Form):=max (boundCoord SparseLaurent.xExp x)
 (max (boundCoord SparseLaurent.yExp x) (boundCoord zExp x))
def box (n:ℕ):Set Exp:={e | e.1.natAbs≤n ∧ e.2.1.natAbs≤n ∧ e.2.2.1.natAbs≤n}
private lemma support_coord (w:Exp →+ ℤ) (x:Form) {e:Exp}
   (he:e ∈ (denotation x).coeff.support):(w e).natAbs ≤ boundCoord w x:=by
 classical
 induction x generalizing e with
 | atom v c =>
   have hv:e=v:=Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   rfl
 | add x y hx hy =>
   change e ∈ ((denotation x).coeff+(denotation y).coeff).support at he
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (hx h).trans (le_max_left ..)
   · exact (hy h).trans (le_max_right ..)
 | mul x y hx hy =>
   have hm:=support_coeff_mul_subset (denotation x) (denotation y) he
   obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hm
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hx ha) (hy hb))
lemma support_denotation (x:Form):↑(denotation x).coeff.support ⊆ box (radius x):=by
 intro e he
 exact ⟨(support_coord SparseLaurent.xExp x he).trans (le_max_left ..),
   (support_coord SparseLaurent.yExp x he).trans ((le_max_left ..).trans (le_max_right ..)),
   (support_coord zExp x he).trans ((le_max_right ..).trans (le_max_right ..))⟩
def weight:Exp →+ ℤ where
 toFun e:=e.1+9*e.2.1+81*e.2.2.1+729*e.2.2.2
 map_zero':=by decide
 map_add' a b:=by
   rcases a with ⟨a₁,a₂,a₃,a₄⟩
   rcases b with ⟨b₁,b₂,b₃,b₄⟩
   change (a₁+b₁)+9*(a₂+b₂)+81*(a₃+b₃)+729*(a₄+b₄)=_
   change _=(a₁+9*a₂+81*a₃+729*a₄)+(b₁+9*b₂+81*b₃+729*b₄)
   ring
lemma weight_inj:Set.InjOn weight (box 4):=by
 rintro ⟨a,b,c,d⟩ ha ⟨e,f,g,h⟩ hb hw
 change a+9*b+81*c+729*d=e+9*f+81*g+729*h at hw
 change a.natAbs≤4 ∧ b.natAbs≤4 ∧ c.natAbs≤4 at ha
 change e.natAbs≤4 ∧ f.natAbs≤4 ∧ g.natAbs≤4 at hb
 have h₁:a=e:=by
   have hh:a-e=9*((f-b)+9*(g-c)+81*(h-d)):=by linarith
   omega
 have h₂:b=f:=by
   have hh:b-f=9*((g-c)+9*(h-d)):=by linarith
   omega
 have h₃:c=g:=by
   have hh:c-g=9*(h-d):=by linarith
   omega
 have h₄:d=h:=by linarith
 cases h₁; cases h₂; cases h₃; cases h₄; rfl
def lowest:Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x+lowest y
def pack {S:Type*} [Ring S] (t:S):Form → S
 | .atom _ n => n
 | .add x y =>
   let l:=min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*pack t x+t^((lowest y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits:ℕ):Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l:=min (lowest x) (lowest y)
   (pack2 bits x <<< (bits*(lowest x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
def pack2WithLowest (bits:ℕ):Form → ℤ × ℤ
 | .atom e n => (weight e,n)
 | .add x y =>
   let (a,A):=pack2WithLowest bits x
   let (b,B):=pack2WithLowest bits y
   let l:=min a b
   (l,(A <<< (bits*(a-l).toNat))+(B <<< (bits*(b-l).toNat)))
 | .mul x y =>
   let (a,A):=pack2WithLowest bits x
   let (b,B):=pack2WithLowest bits y
   (a+b,A*B)
theorem pack2WithLowest_correct (bits:ℕ) (f:Form):pack2WithLowest bits f=(lowest f,pack2 bits f):=by
 induction f with
 | atom e n => rfl
 | add x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
 | mul x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
lemma pack2_eq (bits:ℕ) (x:Form):pack2 bits x=pack ((2:ℤ)^bits) x:=by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
def mass:Form → ℕ
 | .atom _ n => n.natAbs
 | .add x y => mass x+mass y
 | .mul x y => mass x*mass y
noncomputable def majorant (t:Polynomial ℕ):Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l:=min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*majorant t x+t^((lowest y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B:ℤ) (x:Form):(pack (Polynomial.X:Polynomial ℤ) x).eval B=pack B x:=by
 induction x <;> simp [pack, *]
lemma eval_majorant (x:Form):(majorant Polynomial.X x).eval 1=mass x:=by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p:Polynomial ℤ) (q:Polynomial ℕ) :=
 ∀ n,(p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p':Polynomial ℤ} {q q':Polynomial ℕ}
   (h:Dominated p q) (h':Dominated p' q'):Dominated (p+p') (q+q'):=by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι:Type*} (s:Finset ι) (f:ι → ℤ) :
   (∑ i ∈ s,f i).natAbs ≤ ∑ i ∈ s,(f i).natAbs:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p':Polynomial ℤ} {q q':Polynomial ℕ}
   (h:Dominated p q) (h':Dominated p' q'):Dominated (p*p') (q*q'):=by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p:Polynomial ℤ} {q:Polynomial ℕ} (h:Dominated p q) (a:ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q):=by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x:Form):Dominated (pack Polynomial.X x) (majorant Polynomial.X x):=by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x:Form) (n:ℕ):((pack (Polynomial.X:Polynomial ℤ) x).coeff n).natAbs ≤ mass x:=by
 apply (pack_dominated x n).trans
 rw [← eval_majorant x]
 by_cases hn:n ≤ (majorant Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range,one_pow,mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B:ℤ) (hB:B≠0) (p:Polynomial ℤ)
   (h:p.eval B=0) (hb:∀ n,(p.coeff n).natAbs < B.natAbs):p=0:=by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he:=congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd:B ∣ p.coeff 0:=⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he:=congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd:B ∣ p.coeff 0:=⟨-p.divX.eval B,by linear_combination he⟩
   have h₀:p.coeff 0=0:=by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x:Form) :
   LaurentPolynomial.T (lowest x)*Polynomial.toLaurent (pack Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x):=by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1:Laurent ℤ)*single 0 c=mapDomain weight (single e c:Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m:=min (lowest x) (lowest y)
   have hm₁:m+(((lowest x-m).toNat:ℕ):ℤ)=lowest x:=by dsimp [m]; omega
   have hm₂:m+(((lowest y-m).toNat:ℕ):ℤ)=lowest y:=by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m*(LaurentPolynomial.T ((lowest x-m).toNat:ℕ)*_) +
     LaurentPolynomial.T m*(LaurentPolynomial.T ((lowest y-m).toNat:ℕ)*_)=_
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
theorem zero_of_pack_zero_inBox (B:ℤ) (hB:B≠0) (x:Form)
   (hx:↑(denotation x).coeff.support ⊆ box 4)
   (hm:mass x < B.natAbs) (h:pack B x=0):denotation x=0:=by
 have hp:pack Polynomial.X x=0:=polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le x n).trans_lt hm)
 have he:=pack_correct x
 rw [hp,map_zero,mul_zero] at he
 have hz:(Finsupp.mapDomain weight (denotation x).coeff)=Finsupp.mapDomain weight (0:(Exp →₀ ℤ)):=by
   have h:=congrArg (fun P:Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff=0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn (box 4) weight_inj hx (by simp) hz)
theorem zero_of_pack_zero (B:ℤ) (hB:B≠0) (x:Form) (hr:radius x ≤ 4)
   (hm:mass x < B.natAbs) (h:pack B x=0):denotation x=0:=by
 apply zero_of_pack_zero_inBox B hB x _ hm h
 intro e he
 have ⟨a,b,c⟩:=support_denotation x he
 exact ⟨a.trans hr,b.trans hr,c.trans hr⟩
end Form
end A329105.PackedLaurent
end
section
namespace A329105.IntegralTransform
open PackedLaurent.Form AddMonoidAlgebra
open PackedLaurent (Form)
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R:Type*) [CommRing R]:=AddMonoidAlgebra R Exp
abbrev castForm (R:Type*) [CommRing R] (f:Form):LF R :=
 mapRingHom _ (Int.castRingHom R) (denotation f)
variable {R:Type*} [CommRing R]
@[simp] theorem cast_atom (e:Exp) (a:ℤ):castForm R (.atom e a)=single e (a:R):=by
 simp only [castForm,denotation,mapRingHom_single,Int.coe_castRingHom]
@[simp] theorem cast_add (f g:Form):castForm R (.add f g)=castForm R f+castForm R g:=by
 simp only [castForm,denotation,map_add]
@[simp] theorem cast_mul (f g:Form):castForm R (.mul f g)=castForm R f*castForm R g:=by
 simp only [castForm,denotation,map_mul]
end
end A329105.IntegralTransform
end
section
namespace A329105.GraphMoment
variable {R M:Type*} [CommRing R] [AddCommGroup M]
abbrev Vec (R:Type*):=R×R×R
def det (u v w:Vec R):R:=u.1*(v.2.1*w.2.2-v.2.2*w.2.1)-
 u.2.1*(v.1*w.2.2-v.2.2*w.1)+u.2.2*(v.1*w.2.1-v.2.1*w.1)
variable (d₁ d₂ d₃:Derivation ℤ R R)
def closed (v:Vec R):Prop:=d₁ v.2.1=d₂ v.1 ∧ d₁ v.2.2=d₃ v.1 ∧ d₂ v.2.2=d₃ v.2.1
def grad (a:R):Vec R:=(d₁ a,d₂ a,d₃ a)
def weighted (k:ℕ) (a:R):Vec R:=(a^k*d₁ a,a^k*d₂ a,a^k*d₃ a)
private lemma weighted_symm (d e:Derivation ℤ R R) (h:∀ x,d (e x)=e (d x)) (a:R) (k:ℕ) :
   d (a^k*e a)=e (a^k*d a):=by
 simp only [d.leibniz,e.leibniz,d.leibniz_pow,e.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h]
 ring
lemma weighted_closed (h₁₂:∀ x,d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃:∀ x,d₁ (d₃ x)=d₃ (d₁ x))
   (h₂₃:∀ x,d₂ (d₃ x)=d₃ (d₂ x)) (a:R) (k:ℕ):closed d₁ d₂ d₃ (weighted d₁ d₂ d₃ k a) :=
 ⟨weighted_symm d₁ d₂ h₁₂ a k,weighted_symm d₁ d₃ h₁₃ a k,weighted_symm d₂ d₃ h₂₃ a k⟩
lemma det_grad (L:R →+ M) (h₁:∀ x,L (d₁ x)=0) (h₂:∀ x,L (d₂ x)=0) (h₃:∀ x,L (d₃ x)=0)
   (a:R) (v w:Vec R) (hv:closed d₁ d₂ d₃ v) (hw:closed d₁ d₂ d₃ w) :
   L (det (grad d₁ d₂ d₃ a) v w)=0:=by
 obtain ⟨v12,v13,v23⟩:=hv
 obtain ⟨w12,w13,w23⟩:=hw
 have he:det (grad d₁ d₂ d₃ a) v w =
     d₁ (a*(v.2.1*w.2.2-v.2.2*w.2.1))-d₂ (a*(v.1*w.2.2-v.2.2*w.1))+
     d₃ (a*(v.1*w.2.1-v.2.1*w.1)):=by
   simp only [det,grad,d₁.leibniz,d₂.leibniz,d₃.leibniz,smul_eq_mul,map_sub,v12,v13,v23,w12,w13,w23]
   ring
 rw [he,map_add,map_sub,h₁,h₂,h₃,sub_zero,add_zero]
def numerator (a b c d:R):R :=
 a*det (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ c) (grad d₁ d₂ d₃ d)-
 b*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ c) (grad d₁ d₂ d₃ d)+
 c*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ d)-
 d*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ c)
private lemma grad_prod (a b:R) (i j:ℕ) (d:Derivation ℤ R R) :
   d (a^(i+1)*b^(j+1))=(i+1:R)*b^(j+1)*(a^i*d a)+(j+1:R)*a^(i+1)*(b^j*d b):=by
 simp only [d.leibniz,d.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel]
 push_cast
 ring
private lemma cofactor_scaling (L:R →+ M) (h₁:∀ x,L (d₁ x)=0) (h₂:∀ x,L (d₂ x)=0) (h₃:∀ x,L (d₃ x)=0)
   (h₁₂:∀ x,d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃:∀ x,d₁ (d₃ x)=d₃ (d₁ x)) (h₂₃:∀ x,d₂ (d₃ x)=d₃ (d₂ x))
   (a b c d:R) (i j:ℕ) (hz:(i+1:R)+(j+1:R)=0) :
   L ((i+1:R)*((a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d))=0:=by
 let wa:=weighted d₁ d₂ d₃ i a
 let wb:=weighted d₁ d₂ d₃ i b
 let wc:=weighted d₁ d₂ d₃ j c
 let wd:=weighted d₁ d₂ d₃ j d
 let A:=a^(i+1)*det wb wc wd
 let B:=-b^(i+1)*det wa wc wd
 let C:=c^(j+1)*det wa wb wd
 let D:=-d^(j+1)*det wa wb wc
 have hc:closed d₁ d₂ d₃ wc:=weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ c j
 have hd:closed d₁ d₂ d₃ wd:=weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ d j
 have hb:closed d₁ d₂ d₃ wb:=weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ b i
 have pB:det (grad d₁ d₂ d₃ (a^(i+1)*b^(i+1))) wc wd=(i+1:R)*A-(i+1:R)*B:=by
   simp only [A,B,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have pC:det (grad d₁ d₂ d₃ (a^(i+1)*c^(j+1))) wb wd=(i+1:R)*C-(j+1:R)*A:=by
   simp only [A,C,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have pD:det (grad d₁ d₂ d₃ (a^(i+1)*d^(j+1))) wb wc=(j+1:R)*A-(i+1:R)*D:=by
   simp only [A,D,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have hB:=det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*b^(i+1)) wc wd hc hd
 have hC:=det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*c^(j+1)) wb wd hb hd
 have hD:=det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*d^(j+1)) wb wc hb hc
 rw [pB] at hB
 rw [pC] at hC
 rw [pD] at hD
 have he:(a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d=A+B+C+D:=by
   simp only [numerator,A,B,C,D,wa,wb,wc,wd,det,grad,weighted,pow_succ,mul_pow]
   ring
 rw [he]
 have he':(i+1:R)*(A+B+C+D)= -((i+1:R)*A-(i+1:R)*B)+((i+1:R)*C-(j+1:R)*A)-((j+1:R)*A-(i+1:R)*D):=by
   linear_combination 2*A*hz
 rw [he',map_sub,map_add,map_neg,hB,hC,hD,neg_zero,add_zero,sub_zero]
theorem graph_vanish (L:R →+ M) (h₁:∀ x,L (d₁ x)=0) (h₂:∀ x,L (d₂ x)=0) (h₃:∀ x,L (d₃ x)=0)
   (h₁₂:∀ x,d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃:∀ x,d₁ (d₃ x)=d₃ (d₁ x)) (h₂₃:∀ x,d₂ (d₃ x)=d₃ (d₂ x))
   (a b c d:R) (k:ℕ) (hz:(k+2:R)=0) :
   L ((a*b+c*d)^k*numerator d₁ d₂ d₃ a b c d)=0:=by
 rw [add_pow,Finset.sum_mul,map_sum]
 apply Finset.sum_eq_zero
 intro i hi
 have hi':i≤k:=by have:=Finset.mem_range.mp hi; omega
 let j:=k-i
 have eq:(i+1:R)+(j+1:R)=(k+2:R):=by
   have H:(i+1)+(j+1)=k+2:=by dsimp [j]; omega
   simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun x:ℕ => (x:R)) H
 have hh:=cofactor_scaling d₁ d₂ d₃ L h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ a b c d i j (eq.trans hz)
 let F:=(a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d
 have H:=congrArg (fun x:ℕ => (x:R)) (Nat.add_one_mul_choose_eq k i)
 simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at H
 have hn:(k+1:R)= -1:=by linear_combination hz
 have hy:(-(k.choose i:R))*F=((k+1).choose (i+1):R)*((i+1:R)*F):=by
   rw [hn] at H
   linear_combination F*H
 have h':=congrArg L hy
 rw [← nsmul_eq_mul,map_nsmul] at h'
 change _=_ • L ((i+1:R)*F) at h'
 rw [hh,smul_zero,neg_mul,map_neg,neg_eq_zero] at h'
 convert h' using 1
 dsimp only [F,j]
 ring
end A329105.GraphMoment
end
section
namespace A329105.ToricGraphMoment
open AddMonoidAlgebra CartierResidue
noncomputable section
variable {R G:Type*} [CommRing R] [AddCommGroup G]
abbrev LA (R G:Type*) [Semiring R] [AddMonoid G]:=AddMonoidAlgebra R G
def coefficient (e:G):LA R G →+ R where
 toFun f:=f.coeff e
 map_zero':=rfl
 map_add' _ _:=rfl
private def logAdd (w:G →+ ℤ):LA R G →+ LA R G where
 toFun:=logPolyOver w
 map_zero':=by ext e; simp
 map_add':=logPolyOver_add w
def logDer (w:G →+ ℤ):Derivation ℤ (LA R G) (LA R G) where
 toFun:=logAdd w
 map_add':=map_add (logAdd w)
 map_smul' a s:=by
   change logAdd w (a • s)=a • logAdd w s
   exact map_zsmul (logAdd w) a s
 map_one_eq_zero':=by
   change logPolyOver w (single 0 1:LA R G)=0
   rw [logPolyOver_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 leibniz' x y:=by
   change logPolyOver w (x*y)=x*logPolyOver w y+y*logPolyOver w x
   rw [logPolyOver_mul,mul_comm (logPolyOver w x) y,add_comm]
@[simp] lemma logDer_coeff (w:G →+ ℤ) (f:LA R G) (e:G) :
   (logDer w f).coeff e=(w e:R)*f.coeff e:=rfl
lemma logDer_comm (w u:G →+ ℤ) (f:LA R G):logDer w (logDer u f)=logDer u (logDer w f):=by
 ext e
 simp only [logDer_coeff]
 ring
lemma char_laurent (n:ℕ) (h:(n:R)=0):(n:LA R G)=0:=by
 rw [← map_natCast (AddMonoidAlgebra.singleZeroRingHom:R →+* LA R G),h,map_zero]
theorem exact_vanish (w:G →+ ℤ) (F M:LA R G) (k:ℕ) (hz:(k+2:R)=0) :
   (F^k*(F*logDer w M-M*logDer w F)).coeff 0=0:=by
 have hz':(k+2:LA R G)=0:=by
   simpa only [Nat.cast_add,Nat.cast_ofNat] using char_laurent (R:=R) (G:=G) (k+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hz)
 have he:(k+1:LA R G)= -1:=by linear_combination hz'
 have hp:=(logDer w).leibniz_pow F (k+1)
 simp only [nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,he] at hp
 have hh:logDer w (F^(k+1)*M)=F^k*(F*logDer w M-M*logDer w F):=by
   rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,pow_succ F k]
   ring
 rw [←hh,logDer_coeff,map_zero,Int.cast_zero,zero_mul]
abbrev XYZ:=CartierResidue.XYZ
def xWeight:XYZ →+ ℤ where
 toFun:=Prod.fst
 map_zero':=rfl
 map_add' _ _:=rfl
def yWeight:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def zWeight:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
theorem graph_vanish (a b c d:LA R XYZ) (k:ℕ) (hz:(k+2:R)=0) :
   ((a*b+c*d)^k*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d).coeff
     ((k+2:ℤ),(k+2:ℤ),(k+2:ℤ))=0:=by
 let e:XYZ:=((k+2:ℤ),(k+2:ℤ),(k+2:ℤ))
 let L:LA R XYZ →+ R:=coefficient e
 have hL (w:XYZ →+ ℤ) (hw:w e=(k+2:ℤ)) (x:LA R XYZ):L (logDer w x)=0:=by
   change (logDer w x).coeff e=0
   rw [logDer_coeff,hw,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,hz,zero_mul]
 have h0:(k+2:LA R XYZ)=0:=by
   simpa only [Nat.cast_add,Nat.cast_ofNat] using char_laurent (R:=R) (G:=XYZ) (k+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hz)
 exact GraphMoment.graph_vanish (logDer xWeight) (logDer yWeight) (logDer zWeight) L
   (hL xWeight rfl) (hL yWeight rfl) (hL zWeight rfl) (logDer_comm _ _) (logDer_comm _ _) (logDer_comm _ _) a b c d k h0
def inverseVolume:LA R XYZ:=single (-1,-1,-1) 1
theorem graph_laurent_vanish (a b c d:LA R XYZ) (k:ℕ) (hz:(k+2:R)=0) :
   (((inverseVolume*(a*b+c*d))^k)*
     (inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d)).coeff 0=0:=by
 have he:(inverseVolume*(a*b+c*d))^k*
     (inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d) =
     inverseVolume^(k+2)*((a*b+c*d)^k*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d):=by
   rw [mul_pow,pow_add]
   ring
 rw [he,inverseVolume,single_pow,one_pow,coeff_single_mul_apply,one_mul]
 convert graph_vanish a b c d k hz using 2
 ext <;> simp [Prod.smul_mk,Nat.cast_add]
end
end A329105.ToricGraphMoment
end
section
namespace A329105.ToricSymmetries
open AddMonoidAlgebra CartierResidue ToricGraphMoment
noncomputable section
variable {R G:Type*} [CommRing R] [AddCommGroup G]
private def exponentMap (α:G →+ G) (w:G →+ ℤ) (u:Rˣ):Multiplicative G →* LA R G where
 toFun e:=single (α e.toAdd) (↑(u^(w e.toAdd)))
 map_one':=by change single (α 0) (↑(u^(w 0)):R)=1; simp only [map_zero,zpow_zero,Units.val_one]; rfl
 map_mul' a b:=by
   change single (α (a.toAdd+b.toAdd)) (↑(u^(w (a.toAdd+b.toAdd))):R) =
     single (α a.toAdd) (↑(u^(w a.toAdd)):R)*single (α b.toAdd) (↑(u^(w b.toAdd)):R)
   rw [single_mul_single,map_add,map_add,zpow_add,Units.val_mul]
def transform (α:G →+ G) (w:G →+ ℤ) (u:Rˣ):LA R G →+* LA R G :=
 AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom (exponentMap α w u) (fun _ _ => Commute.all ..)
@[simp] theorem transform_single (α:G →+ G) (w:G →+ ℤ) (u:Rˣ) (e:G) (a:R) :
   transform α w u (single e a)=single (α e) (a*(↑(u^(w e)):R)):=by
 rw [transform,AddMonoidAlgebra.liftNCRingHom_single]
 change single 0 a*single (α e) (↑(u^(w e)):R)=_
 rw [single_mul_single,zero_add]
theorem ct_transform (α:G →+ G) (hα:Function.Injective α) (w:G →+ ℤ) (u:Rˣ) (a:LA R G) :
   (transform α w u a).coeff 0=a.coeff 0:=by
 induction a using induction_single_add with
 | hs e c =>
   rw [transform_single,coeff_single,coeff_single]
   by_cases hz:e=0
   · subst e; simp
   · have he:α e≠0:=by intro H; exact hz (hα (H.trans (map_zero α).symm))
     simp [Ne.symm hz,Ne.symm he]
 | ha a b ha hb => simp only [map_add,coeff_add,Finsupp.add_apply,ha,hb]
theorem ct_weighted (α:G →+ G) (hα:Function.Injective α) (w:G →+ ℤ) (u:Rˣ)
   (F b:LA R G) (hF:transform α w u F=F) (k:ℕ) :
   (F^k*transform α w u b).coeff 0=(F^k*b).coeff 0:=by
 have he:=ct_transform α hα w u (F^k*b)
 simpa only [map_mul,map_pow,hF] using he
end
end A329105.ToricSymmetries
end
section
namespace A329105.OrdinaryRatios
open scoped BigOperators
variable {R:Type*} [CommRing R]
def twist (σ:R →+* R):ℕ → R →+* R
 | 0 => RingHom.id R
 | i+1 => σ.comp (twist σ i)
@[simp] lemma twist_zero (σ:R →+* R) (x:R):twist σ 0 x=x:=rfl
@[simp] lemma twist_succ (σ:R →+* R) (i:ℕ) (x:R) :
   twist σ (i+1) x=σ (twist σ i x):=rfl
private lemma ratios_map_dvd {S:Type*} [CommRing S] {x y:R}
   (σ:R →+* S) (h:x ∣ y):σ x ∣ σ y:=by
 obtain ⟨z,hz⟩:=h
 exact ⟨σ z,by rw [hz,map_mul]⟩
private lemma twist_dvd (q:R) (σ:R →+* R) (hq:σ q=q)
   {r:ℕ} {x:R} (hd:q^r ∣ x):q^r ∣ σ x:=by
 simpa only [map_pow,hq] using ratios_map_dvd σ hd
lemma telescope (q:R) (σ:R →+* R) (hq:σ q=q) (X:ℕ → R)
   (n m:ℕ) (hm:m≤n)
   (h:∀ k,0<k → k≤n → q^k ∣ X k-σ (X (k-1))) :
   q^(m+1) ∣ X n-twist σ (n-m) (X m):=by
 induction n with
 | zero =>
   have hm':m=0:=by omega
   simp [hm']
 | succ n ih =>
   by_cases he:m=n+1
   · simp [he]
   have hmn:m≤n:=by omega
   have h₁:=(pow_dvd_pow q (show m+1 ≤ n+1 by omega)).trans (h (n+1) (by omega) (by omega))
   have h₂:=twist_dvd q σ hq (ih hmn (fun k hk hkn => h k hk (by omega)))
   rw [map_sub] at h₂
   rw [show n+1-m=(n-m)+1 by omega,twist_succ]
   convert dvd_add h₁ h₂ using 1
   simp only [Nat.add_sub_cancel]
   ring
theorem normalized_step (q:R) (σ:R →+* R) (hq:σ q=q)
   (U A B V:ℕ → R) (hV:∀ n,A n*V n=1)
   (hU:∀ j,q^j ∣ U j)
   (hA:∀ n>0,A n=∑ j ∈ Finset.range n,U j*twist σ (j+1) (A (n-1-j)))
   (hB:∀ n>0,q^n ∣ B n - ∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) :
   ∀ n>0,q^n ∣ V n*B n - σ (V (n-1)*B (n-1)):=by
 let X:=fun n => V n*B n
 have hX:∀ n,A n*X n=B n:=fun n => by rw [show X n=V n*B n from rfl,← mul_assoc,hV,one_mul]
 change ∀ n>0,q^n ∣ X n - σ (X (n-1))
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro hn
   have hsum:q^n ∣ ∑ j ∈ Finset.range n,
       U j*(twist σ (j+1) (A (n-1-j))*(twist σ (j+1) (X (n-1-j))-σ (X (n-1)))):=by
     apply Finset.dvd_sum
     intro j hj
     have hjn:=Finset.mem_range.mp hj
     by_cases hj0:j=0
     · simp [hj0]
     have hk:=telescope q σ hq X (n-1) (n-1-j) (Nat.sub_le ..)
       (fun k hk hkn => ih k (by omega) hk)
     rw [show n-1-(n-1-j)=j by omega] at hk
     have hd:=twist_dvd q σ hq hk
     rw [map_sub] at hd
     have hd':q^(n-j) ∣ (twist σ (j+1) (X (n-1-j))-σ (X (n-1))):=by
       rw [show n-j=n-1-j+1 by omega,twist_succ,← neg_sub]
       exact dvd_neg.mpr hd
     have hh:=mul_dvd_mul (hU j) (dvd_mul_of_dvd_right hd' (twist σ (j+1) (A (n-1-j))))
     rwa [← pow_add,show j+(n-j)=n by omega] at hh
   have heq:A n*(X n-σ (X (n-1))) =
       (B n-∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) +
         ∑ j ∈ Finset.range n,U j*(twist σ (j+1) (A (n-1-j)) *
           (twist σ (j+1) (X (n-1-j))-σ (X (n-1)))):=by
     have hs:(∑ j ∈ Finset.range n,U j*(twist σ (j+1) (A (n-1-j)) *
         (twist σ (j+1) (X (n-1-j))-σ (X (n-1))))) =
         (∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) - A n*σ (X (n-1)):=by
       rw [hA n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
       apply Finset.sum_congr rfl
       intro j _
       have ht:twist σ (j+1) (B (n-1-j)) =
           twist σ (j+1) (A (n-1-j))*twist σ (j+1) (X (n-1-j)) :=
         (congrArg (twist σ (j+1)) (hX _)).symm.trans (map_mul _ _ _)
       rw [ht]
       ring
     rw [hs,mul_sub,hX]
     abel
   have hh:=dvd_add (hB n hn) hsum
   rw [← heq] at hh
   have hh':=dvd_mul_of_dvd_right hh (V n)
   rwa [mul_left_comm,← mul_assoc,hV n,one_mul] at hh'
variable [Algebra ℤ R]
variable (D:Derivation ℤ R R)
private lemma deriv_mul (x y:R):D (x*y)=x*D y+y*D x:=by
 simpa only [smul_eq_mul] using D.leibniz x y
private lemma deriv_dvd (q x:R) (hq:D q=0) (n:ℕ) (hd:q^n ∣ x):q^n ∣ D x:=by
 obtain ⟨z,hz⟩:=hd
 rw [hz,deriv_mul,D.leibniz_pow,hq,smul_zero,smul_zero,mul_zero,add_zero]
 exact dvd_mul_right _ _
theorem derivative_ratio (q:R) (σ:R →+* R) (hq:σ q=q) (hDq:D q=0)
   (κ:R) (hκ:q ∣ κ) (hDσ:∀ x,D (σ x)=κ*σ (D x))
   (X:ℕ → R) (hX:∀ n>0,q^n ∣ X n-σ (X (n-1))) :
   ∀ n,q^n ∣ D (X n):=by
 intro n
 induction n with
 | zero => simp
 | succ n ih =>
   have h₁:=deriv_dvd D q _ hDq (n+1) (hX (n+1) (Nat.succ_pos n))
   rw [map_sub,hDσ,Nat.add_sub_cancel] at h₁
   have h₂:q^(n+1) ∣ κ*σ (D (X n)):=by
     rw [pow_succ']
     exact mul_dvd_mul hκ (twist_dvd q σ hq ih)
   simpa only [sub_add_cancel] using dvd_add h₁ h₂
theorem derivative_of_moments (q:R) (σ:R →+* R) (hq:σ q=q) (hDq:D q=0)
   (κ:R) (hκ:q ∣ κ) (hDσ:∀ x,D (σ x)=κ*σ (D x))
   (U A B V:ℕ → R) (hV:∀ n,A n*V n=1) (hU:∀ j,q^j ∣ U j)
   (hA:∀ n>0,A n=∑ j ∈ Finset.range n,U j*twist σ (j+1) (A (n-1-j)))
   (hB:∀ n>0,q^n ∣ B n - ∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) (n:ℕ) :
   q^n ∣ D (B n)-(D (A n)*V n)*B n:=by
 have hX:A n*(V n*B n)=B n:=by rw [← mul_assoc,hV,one_mul]
 have hd:=derivative_ratio D q σ hq hDq κ hκ hDσ (fun k => V k*B k)
   (normalized_step q σ hq U A B V hV hU hA hB) n
 have h:=congrArg D hX
 rw [deriv_mul] at h
 rw [← h]
 convert dvd_mul_of_dvd_right hd (A n) using 1
 ring
theorem pure_connection_step (q:R) (σ:R →+* R) (hq:σ q=q) (hDq:D q=0)
   (κ:R) (hκ:q ∣ κ) (hDσ:∀ x,D (σ x)=κ*σ (D x))
   (U A V:ℕ → R) (hV:∀ n,A n*V n=1) (hU:∀ j,q^j ∣ U j)
   (hA:∀ n>0,A n=∑ j ∈ Finset.range n,U j*twist σ (j+1) (A (n-1-j))) (n:ℕ) :
   q^n ∣ D (A (n+1))*V (n+1)-D (A n)*V n:=by
 have hB (k:ℕ) (_:0<k):q^k ∣ A (k+1) -
     ∑ j ∈ Finset.range k,U j*twist σ (j+1) (A ((k-1-j)+1)):=by
   have hsum:(∑ j ∈ Finset.range k,U j*twist σ (j+1) (A ((k-1-j)+1))) =
       ∑ j ∈ Finset.range k,U j*twist σ (j+1) (A (k-j)):=by
     apply Finset.sum_congr rfl
     intro j hj
     have hjk:=Finset.mem_range.mp hj
     rw [show (k-1-j)+1=k-j by omega]
   rw [hsum,hA (k+1) (by omega),Finset.sum_range_succ,Nat.add_sub_cancel,add_sub_cancel_left]
   exact dvd_mul_of_dvd_left (hU _) _
 have hh:=derivative_of_moments D q σ hq hDq κ hκ hDσ U A (fun k => A (k+1)) V hV hU hA hB n
 have hz:=dvd_mul_of_dvd_left hh (V (n+1))
 rw [sub_mul,mul_assoc,hV,mul_one] at hz
 exact hz
theorem specialize_connection {S:Type*} [CommRing S] (ev:R →+* S)
   (q a b db c:R) (n:ℕ) (h:q^n ∣ db-a*b)
   (hfix:(ev q)^n ∣ ev (a-c)):(ev q)^n ∣ ev db-ev c*ev b:=by
 have h₁:=ratios_map_dvd ev h
 rw [map_pow,map_sub,map_mul] at h₁
 have h₂:=dvd_mul_of_dvd_right hfix (ev b)
 rw [map_sub] at h₂
 convert dvd_add h₁ h₂ using 1
 ring
end A329105.OrdinaryRatios
end
section
namespace A329105.PaddedBlocks
open OrdinaryRatios (twist telescope)
open scoped BigOperators
variable {R:Type*} [CommRing R]
def digits (Q:ℕ → R):ℕ → R
 | 0 => 1
 | n+1 => digits Q n*Q n
def block (σ:R →+* R) (Q:ℕ → R) (n:ℕ):R :=
 digits Q (n+1) - ∑ j ∈ Finset.range n,
   if hj:j<n then block σ Q j*twist σ (j+1) (digits Q (n-j)) else 0
termination_by n
decreasing_by omega
private theorem cut (σ:R →+* R) (Q:ℕ → R) (n:ℕ) :
   ∑ j ∈ Finset.range n,(if _hj:j<n then block σ Q j*twist σ (j+1) (digits Q (n-j)) else 0) =
     ∑ j ∈ Finset.range n,block σ Q j*twist σ (j+1) (digits Q (n-j)):=by
 apply Finset.sum_congr rfl
 intro j hj
 rw [dif_pos (Finset.mem_range.mp hj)]
theorem block_eq (σ:R →+* R) (Q:ℕ → R) (n:ℕ) :
   block σ Q n=digits Q (n+1) - ∑ j ∈ Finset.range n,
     block σ Q j*twist σ (j+1) (digits Q (n-j)):=by
 rw [block.eq_1,cut]
theorem digits_cut (σ:R →+* R) (Q:ℕ → R) (n:ℕ) (hn:0 < n) :
   digits Q n=∑ j ∈ Finset.range n,block σ Q j*twist σ (j+1) (digits Q (n-1-j)):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 rw [Finset.sum_range_succ]
 simp only [Nat.succ_sub_one,Nat.sub_self,digits.eq_1,map_one,mul_one]
 rw [block_eq]
 ring
theorem block_step (σ:R →+* R) (Q:ℕ → R) (n:ℕ) (hn:0 < n) :
   block σ Q n=∑ j ∈ Finset.range n,
     block σ Q j*twist σ (j+1) (digits Q (n-1-j)) *
       (Q n - twist σ (j+1) (Q (n-1-j))):=by
 rw [block_eq,digits,digits_cut σ Q n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 have h:=Finset.mem_range.mp hj
 have hn':digits Q (n-j)=digits Q (n-1-j)*Q (n-1-j):=by
   rw [show n-j=(n-1-j)+1 by omega,digits]
 rw [hn',map_mul]
 ring
theorem block_precision (q:R) (σ:R →+* R) (hq:σ q=q) (Q:ℕ → R)
   (hQ:∀ n>0,q^n ∣ Q n - σ (Q (n-1))) (n:ℕ):q^n ∣ block σ Q n:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn:n=0
   · simp [hn]
   rw [block_step σ Q n (Nat.pos_of_ne_zero hn)]
   apply Finset.dvd_sum
   intro j hj
   have hjn:=Finset.mem_range.mp hj
   have hd:=telescope q σ hq Q n (n-1-j) (by omega) (fun k hk _ => hQ k hk)
   rw [show n - (n-1-j)=j+1 by omega,show n-1-j+1=n-j by omega] at hd
   have hp:=mul_dvd_mul (dvd_mul_of_dvd_left (ih j hjn) (twist σ (j+1) (digits Q (n-1-j)))) hd
   rwa [← pow_add,show j+(n-j)=n by omega] at hp
theorem padded_precision (q:R) (σ:R →+* R) (hq:σ q=q) (Q T:ℕ → R)
   (hQ:∀ n>0,q^n ∣ Q n - σ (Q (n-1)))
   (hT:∀ n>0,q^n ∣ T n - σ (T (n-1))) (n:ℕ) (hn:0 < n) :
   q^n ∣ digits Q n*T n - ∑ j ∈ Finset.range n,block σ Q j *
     twist σ (j+1) (digits Q (n-1-j)*T (n-1-j)):=by
 rw [digits_cut σ Q n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro j hj
 have hjn:=Finset.mem_range.mp hj
 rw [map_mul,← mul_assoc,← mul_sub]
 have hd:=telescope q σ hq T n (n-1-j) (by omega) (fun k hk _ => hT k hk)
 rw [show n - (n-1-j)=j+1 by omega,show n-1-j+1=n-j by omega] at hd
 have hp:=mul_dvd_mul (dvd_mul_of_dvd_left (block_precision q σ hq Q hQ j) (twist σ (j+1) (digits Q (n-1-j)))) hd
 rwa [← pow_add,show j+(n-j)=n by omega] at hp
theorem raise_precision (p:ℕ) (hp:p.Prime) (x y:R) (r:ℕ) (hr:0<r)
   (h:(p:R)^r ∣ x-y):(p:R)^(r+1) ∣ x^p-y^p:=by
 have h₁:(p:R)^(r+1) ∣ (x-y)^p:=by
   apply (pow_dvd_pow (p:R) (show r+1≤r*p by have:=hp.two_le; nlinarith)).trans
   rw [pow_mul]
   exact pow_dvd_pow_of_dvd h p
 have h₂:(p:R)^(r+1) ∣ (p:R)*(x-y):=by
   rw [pow_succ']
   exact mul_dvd_mul_left _ h
 have he:=hp.dvd_add_pow_sub_pow_of_dvd (x-y) y h₁ h₂
 rwa [sub_add_cancel] at he
theorem power_precision (p:ℕ) (hp:p.Prime) (σ:R →+* R) (g:R)
   (hg:(p:R) ∣ g^p-σ g) (n:ℕ) (hn:0 < n) :
   (p:R)^n ∣ g^(p^n)-σ (g^(p^(n-1))):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 simp only [Nat.succ_sub_one]
 induction k with
 | zero => simpa using hg
 | succ k ih =>
   have he (j:ℕ):g^(p^(j+1))=(g^(p^j))^p:=by rw [pow_succ p j,pow_mul]
   change (p:R)^((k+1)+1) ∣ g^(p^((k+1)+1))-σ (g^(p^(k+1)))
   have h:=raise_precision p hp _ _ (k+1) (by omega) (ih (Nat.succ_pos k))
   rwa [← he (k+1),← map_pow,← he k] at h
lemma mul_sub_one (a b:ℕ) (ha:1≤a) (hb:1≤b):(a-1)+(b-1)*a=a*b-1:=by
 have hle:a≤a*b:=by simpa only [mul_one] using Nat.mul_le_mul_left a hb
 rw [Nat.sub_mul,one_mul,Nat.mul_comm b a]
 omega
theorem digits_powers (p:ℕ) (hp:0<p) (f:R) (n:ℕ) :
   digits (fun j => (f^(p-1))^(p^j)) n=f^(p^n-1):=by
 induction n with
 | zero => simp [digits]
 | succ n ih =>
   rw [digits,ih,← pow_mul,← pow_add,pow_succ]
   rw [mul_sub_one _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Nat.ne_of_gt hp))) hp]
theorem append_powers (p:ℕ) (hp:0<p) (f:R) (m n:ℕ) (hm:0 < m) :
   digits (fun j => (f^(p-1))^(p^j)) n*((f^(m-1))^(p^n))=f^(p^n*m-1):=by
 rw [digits_powers p hp,← pow_mul,← pow_add,
   mul_sub_one _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Nat.ne_of_gt hp))) hm]
end A329105.PaddedBlocks
end
section
namespace A329105
open PowerSeries
open scoped BigOperators
namespace PeriodEquation
variable {R:Type*} [CommRing R]
def operator:Fin 7 → Fin 4 → ℤ :=
 ![![0,0,0,1], ![-1,-3,-3,7], ![-24,-80,-84,-10], ![-102,-428,-504,-178],
   ![-36,-414,-810,-387], ![999,1863,891,27], ![1620,3510,2430,540]]
noncomputable def euler (H:PowerSeries R):PowerSeries R:=X*derivative R H
@[simp] lemma coeff_euler (H:PowerSeries R) (n:ℕ) :
   coeff n (euler H)=(n:R)*coeff n H:=by
 cases n with
 | zero => simp [euler]
 | succ n =>
   rw [euler,← pow_one (X:PowerSeries R),coeff_X_pow_mul',
     if_pos (by omega:1≤n+1),Nat.add_sub_cancel,coeff_derivative]
   push_cast
   ring
@[simp] lemma coeff_iterate_euler (H:PowerSeries R) (k n:ℕ) :
   coeff n ((euler (R:=R))^[k] H)=(n:R)^k*coeff n H:=by
 induction k with
 | zero => simp
 | succ k ih => rw [Function.iterate_succ_apply',coeff_euler,ih,pow_succ',mul_assoc]
noncomputable def row (j:Fin 7) (H:PowerSeries R):PowerSeries R :=
 ∑ k:Fin 4,C (operator j k:R)*((euler (R:=R))^[k.val] H)
noncomputable def applyOperator (H:PowerSeries R):PowerSeries R :=
 ∑ j:Fin 7,X^j.val*row j H
private lemma row_zero (H:PowerSeries R):row 0 H=(euler (R:=R))^[3] H:=by
 simp [row,Fin.sum_univ_succ,operator]
private lemma row_congr_coeff (j:Fin 7) (n:ℕ) (H K:PowerSeries R)
   (h:coeff n H=coeff n K):coeff n (row j H)=coeff n (row j K):=by
 simp only [row,map_sum,coeff_C_mul,coeff_iterate_euler,h]
theorem unique_solution [IsDomain R] [CharZero R] (H K:PowerSeries R)
   (hH:applyOperator H=0) (hK:applyOperator K=0)
   (h₀:constantCoeff H=constantCoeff K):H=K:=by
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn:n=0
   · simpa only [hn,coeff_zero_eq_constantCoeff] using h₀
   have he:=congrArg (coeff n) (hH.trans hK.symm)
   simp only [applyOperator,Fin.sum_univ_succ (n:=6),Fin.val_zero,pow_zero,one_mul,row_zero,map_add,map_sum,
     coeff_iterate_euler] at he
   have ht:(∑ i:Fin 6,coeff n (X^i.succ.val*row i.succ H)) =
       ∑ i:Fin 6,coeff n (X^i.succ.val*row i.succ K):=by
     apply Finset.sum_congr rfl
     intro i _
     by_cases hi:i.succ.val≤n
     · rw [coeff_X_pow_mul',coeff_X_pow_mul',if_pos hi,if_pos hi]
       exact row_congr_coeff i.succ _ H K (ih _ (by have:=i.val; change i.val+1≤n at hi; change n-(i.val+1)<n; omega))
     · rw [coeff_X_pow_mul',coeff_X_pow_mul',if_neg hi,if_neg hi]
   rw [ht,add_left_inj] at he
   have hne:(n:R)^3≠0:=pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
   exact mul_left_cancel₀ hne he
end PeriodEquation
end A329105
end
section
namespace A329105.PFCertificate
open SparseLaurent (Exp paramExp xExp yExp)
open PackedLaurent (Form)
open PackedLaurent.Form
def parameter:Form:=atom (0,0,0,1) 1
def derivParam (x:Form):Form:=mul (atom (0,0,0,-1) 1) (logDiff paramExp x)
abbrev Lxyz:=ℤ × ℤ × ℤ
abbrev Witness:=ℕ × Lxyz × Bool × List ℤ
set_option maxHeartbeats 0 in
def witnesses:List Witness:=[
 (1,(0,1,0),true,[1656,-1524,-2054,689,1374,517,-226,-309,-110,-13]),
 (1,(0,1,1),true,[432,-648,-324,586,178,-164,-64,2,2]),
 (2,(0,1,0),true,[111888,-150120,-191412,188110,223148,-56765,-154248,-37354,43810,27174,464,-3560,-1042,-93]),
 (2,(0,1,1),true,[33696,-74880,-16944,91976,21190,-44758,-28053,3223,11468,4224,-509,-553,-80]),
 (2,(0,1,2),true,[0,-3888,4536,4860,-4302,-3360,942,1068,174,-24,-6]),
 (2,(0,2,0),true,[10944,-20568,-10772,28674,6969,-12987,-4872,342,921,921,378,50]),
 (2,(0,2,1),true,[5472,-16800,4112,19808,-4474,-10918,-748,2420,974,146,8]),
 (2,(0,2,2),true,[0,-1296,1944,972,-1758,-534,492,192,-6,-6]),
 (2,(1,0,0),false,[271296,-257472,-515232,334912,462924,-120676,-215400,-10652,43864,11156,-2760,-1668,-276,-16]),
 (2,(1,1,0),false,[177120,-184608,-313944,244492,269824,-102285,-122830,6553,25236,3269,-2102,-669,-56]),
 (2,(1,1,0),true,[-10800,25560,-3300,-32834,15012,20299,-9484,-8403,1822,2021,204,-83,-14]),
 (2,(1,1,1),false,[109440,-120000,-187904,165232,153944,-76664,-67048,11112,13256,24,-1208,-184]),
 (2,(1,1,1),true,[0,11520,-15648,-16352,22032,11504,-10994,-4890,1964,940,-42,-34]),
 (2,(1,2,0),false,[5184,-6048,-6480,5736,4480,-1256,-1424,-232,32,8]),
 (2,(1,2,0),true,[-4176,4920,4492,-3386,-3434,-137,1201,604,-8,-65,-11]),
 (2,(1,2,1),false,[2592,-3024,-3240,2868,2240,-628,-712,-116,16,4]),
 (3,(0,1,0),true,[-1026432,-2906496,2847744,8448912,-416360,-9334160,-3835804,4106873,3519323,-207102,-1096465,-284979,118497,68995,3377,-4658,-1176,-89]),
 (3,(0,1,1),true,[-1589760,-1088640,4211712,3949216,-3056896,-4998008,-506720,2417318,1363730,-226696,-437994,-94456,38710,18664,682,-758,-104]),
 (3,(0,1,2),true,[-556416,244800,1182720,-9248,-1031448,-410220,321740,300492,36972,-53992,-26544,-1620,2068,636,60]),
 (3,(0,1,3),true,[-41472,38016,74304,-42432,-63296,9320,25732,4432,-3268,-1304,-68,32,4]),
 (3,(0,2,0),true,[-1067904,-193536,2535840,1521120,-2028616,-2221072,152126,1103870,466474,-96310,-144178,-40226,5174,5790,1340,108]),
 (3,(0,2,1),true,[-1022976,123264,2457024,585984,-2163936,-1315240,581580,809700,160000,-139380,-79296,-5156,6384,1884,164]),
 (3,(0,2,2),true,[-289152,211008,566528,-187936,-500824,-40684,196412,84460,-15940,-20956,-4364,900,492,56]),
 (3,(0,2,3),true,[-20736,24192,31104,-28992,-24400,10760,10176,-328,-1552,-264,32,8]),
 (3,(0,3,0),true,[-252288,179712,512064,-196688,-440984,22568,165248,30495,-15982,-3163,108,-727,-326,-37]),
 (3,(0,3,1),true,[-220032,194880,408896,-235648,-337848,66100,127792,12918,-12986,-3056,-612,-346,-58]),
 (3,(0,3,2),true,[-51840,60480,77760,-72480,-61000,26900,25440,-820,-3880,-660,80,20]),
 (3,(0,3,3),true,[-3456,5184,3456,-5984,-2072,2484,868,-344,-144,4,4]),
 (3,(1,0,0),false,[3960576,-7959168,-5800896,16411776,5522576,-15195496,-5304836,7515820,3667296,-1728224,-1358264,18568,212128,48968,-6052,-4116,-624,-32]),
 (3,(1,1,0),false,[2488320,-5294592,-3103488,10941696,2066432,-10157728,-1865584,5194368,1503824,-1384384,-630496,126848,112160,10080,-5808,-1536,-112]),
 (3,(1,1,0),true,[145152,-62208,-606528,144192,1097616,-96720,-1028636,-71828,524700,121704,-132240,-53568,9936,7848,780,-172,-28]),
 (3,(1,1,1),false,[1437696,-3241728,-1469952,6770560,246016,-6261808,-59232,3251536,310144,-947552,-203840,130720,45696,-4464,-3424,-368]),
 (3,(1,1,1),true,[82944,-34560,-366336,114240,677056,-161104,-623376,73996,315856,7744,-84752,-13544,9520,2544,-160,-68]),
 (3,(1,1,2),true,[0,0,9216,-21504,256,27392,-6976,-15040,3248,4304,-352,-544,-16,16]),
 (3,(1,2,0),false,[58752,-136512,-14112,171232,34312,-120484,-75990,50424,56640,-5424,-18348,-3288,1928,788,82]),
 (3,(2,1,0),true,[0,34560,-62208,-39744,97856,28688,-63504,-19644,18876,8100,-1668,-1236,-108,28,4]),
 (3,(2,1,1),true,[0,27648,-55296,-20736,82432,6464,-52096,-5296,16160,3248,-1984,-592,32,16]),
 (3,(2,1,2),true,[0,4608,-10752,128,13696,-3488,-7520,1624,2152,-176,-272,-8,8])
]
def lambda:Form:=mul (mul parameter (pow (sub parameter (constant 4)) 2)) (sub parameter (constant 1))
def family:Form :=
 sub (mul (mul (sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)])
   (sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]))
   (sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1])) lambda
def thetaNumerator:ℕ → Form
 | 0 => scale (-1) lambda
 | k+1 =>
   let b:=thetaNumerator k
   mul (sub (constant 4) parameter)
     (sub (mul (derivParam b) family) (scale (k+1:ℤ) (mul b (derivParam family))))
def thetaTarget:Form:=sum <| (List.ofFn fun j:Fin 7 => (List.ofFn fun k:Fin 4 =>
 let r:=PeriodEquation.operator j k
 if r=0 then constant 0 else scale r (mul (mul (thetaNumerator k) (pow family (3-k.val)))
   (pow (sub parameter (constant 4)) (6-j.val))))).flatten
def sg (b:Bool):ℤ:=if b then -1 else 1
def flip (x y z:Bool):Exp →+ Exp where
 toFun e:=(sg x*e.1,sg y*e.2.1,sg z*e.2.2.1,
   e.2.2.2+(if y then e.2.1 else 0)+(if z then e.2.2.1 else 0))
 map_zero':=by simp
 map_add' e f:=by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨e,f,g,h⟩
   cases y <;> cases z <;> simp [sg,Prod.ext_iff,mul_add] <;> ring
def swapYZ:Exp →+ Exp where
 toFun e:=(e.1,e.2.2.1,e.2.1,e.2.2.2)
 map_zero':=rfl
 map_add' _ _:=rfl
def signs:List (Bool × Bool × Bool) :=
 [false,true].flatMap fun x => [false,true].flatMap fun y => [false,true].map fun z => (x,y,z)
def symSum (p:Form):Form :=
 let r:=sum (signs.map fun (x,y,z) => subst (flip x y z) p)
 add r (subst swapYZ r)
def equivariant (e:Lxyz) (i:Bool):Form :=
 sum <| signs.map fun (x,y,z) => atom (flip x y z (e.1,e.2.1,e.2.2,0)) (sg (if i then y else x))
def column (k:ℕ) (e:Lxyz) (i:Bool):Form :=
 let p:=equivariant e i
 let deriv:=logDiff (if i then yExp else xExp)
 let b:=sub (mul (deriv p) family) (scale k (mul p (deriv family)))
 let v:=if i || e.2.1 != e.2.2 then add b (subst swapYZ b) else b
 mul v (pow family (3-k))
def polynomialAt (p:Form) (cs:List ℤ):Form :=
 cs.foldr (fun a s => add (constant a) (mul p s)) (constant 0)
def leftSide:Form:=mul parameter (symSum thetaTarget)
def rightSide:Form:=scale 2 (sum <| witnesses.map fun (k,e,i,cs) =>
 mul (polynomialAt (sub parameter (constant 3)) cs) (column k e i))
def difference:Form:=sub leftSide rightSide
def bits:ℕ:=62
def checkOK:Bool:=pack2 bits difference == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem radius_bound:radius difference ≤ 4:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem mass_bound:mass difference < ((2:ℤ)^bits).natAbs:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check:checkOK=true:=by rfl
theorem identity:denotation leftSide=denotation rightSide:=by
 have h:pack2 bits difference=0:=eq_of_beq check
 rw [pack2_eq] at h
 have hz:=zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) difference radius_bound mass_bound h
 have hr:(AddMonoidAlgebra.single 0 (-1):A329105.CartierResidue.Laurent Exp)=-1:=by
   rw [AddMonoidAlgebra.single_neg]
   rfl
 change denotation leftSide+AddMonoidAlgebra.single 0 (-1)*denotation rightSide=0 at hz
 rw [hr,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
end A329105.PFCertificate
end
section
namespace A329105.LaurentDerivative
variable {R:Type*} [CommRing R]
noncomputable def euler (s:LaurentSeries R):LaurentSeries R :=
 HahnSeries.ofSuppBddBelow (fun n => n • s.coeff n) ⟨s.order,fun n h => by
   exact le_of_not_gt (fun hl => h (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order hl,smul_zero]))⟩
@[simp] theorem coeff_euler (s:LaurentSeries R) (n:ℤ):(euler s).coeff n=n • s.coeff n:=rfl
private theorem supp_euler (s:LaurentSeries R):(euler s).support ⊆ s.support:=by
 intro n hn
 contrapose! hn
 simp only [HahnSeries.mem_support,ne_eq,not_not] at hn ⊢
 simp [hn]
private noncomputable def eulerAdd:LaurentSeries R →+ LaurentSeries R where
 toFun:=euler
 map_zero':=by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_zero,smul_zero]
 map_add' s t:=by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_add,smul_add]
noncomputable def eulerDeriv [Algebra ℤ (LaurentSeries R)]:Derivation ℤ (LaurentSeries R) (LaurentSeries R) where
 toFun:=eulerAdd
 map_add':=map_add eulerAdd
 map_smul' c s:=by
   rw [Algebra.smul_def c s,eq_intCast (algebraMap ℤ (LaurentSeries R)) c, ← zsmul_eq_mul]
   exact map_zsmul eulerAdd c s
 map_one_eq_zero':=by
   ext1; funext n
   change (euler 1).coeff n=_
   simp only [coeff_euler,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · subst n; simp
   · simp
 leibniz' s t:=by
   change euler (s*t)=s*euler t+t*euler s
   rw [mul_comm t]
   ext1; funext n
   simp only [coeff_euler,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support (supp_euler t),
     HahnSeries.coeff_mul_left' s.isPWO_support (supp_euler s),Finset.smul_sum,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro ij hij
   rw [← (Finset.mem_antidiagonal.mp hij).2.2]
   simp only [coeff_euler,add_smul,zsmul_eq_mul]
   ring
open scoped PowerSeries
noncomputable def ins:R⟦X⟧ →+* LaurentSeries R:=HahnSeries.ofPowerSeries ℤ R
noncomputable def v:LaurentSeries R:=HahnSeries.single 1 1
noncomputable def vneg:LaurentSeries R:=HahnSeries.single (-1) 1
@[simp] theorem ins_X:ins (PowerSeries.X:R⟦X⟧)=v:=HahnSeries.ofPowerSeries_X
theorem v_mul_vneg:(v:LaurentSeries R)*vneg=1:=by
 simp [v,vneg,HahnSeries.single_mul_single]
variable [Algebra ℤ (LaurentSeries R)]
noncomputable def diff:Derivation ℤ (LaurentSeries R) (LaurentSeries R):=(vneg:LaurentSeries R) • (eulerDeriv (R:=R))
@[simp] theorem diff_coeff (f:LaurentSeries R) (n:ℤ) :
   (diff f).coeff n=(n+1) • f.coeff (n+1):=by
 rw [diff,Derivation.smul_apply,smul_eq_mul]
 change (vneg*euler f).coeff n=_
 simp [vneg,HahnSeries.coeff_single_mul,sub_neg_eq_add,coeff_euler]
@[simp] theorem diff_v:diff (v:LaurentSeries R)=1:=by
 ext1; funext n
 simp only [diff_coeff,v,HahnSeries.coeff_single,HahnSeries.coeff_one]
 by_cases hn:n=0
 · subst n; simp
 · have h:n+1≠1:=by omega
   simp [h,hn]
@[simp] theorem ins_coeff_neg (f:R⟦X⟧) (n:ℤ) (hn:n<0):(ins f).coeff n=0:=by
 change (HahnSeries.ofPowerSeries ℤ R f).coeff n=0
 rw [HahnSeries.ofPowerSeries_apply]
 apply HahnSeries.embDomain_notin_image_support
 intro h
 rcases h with ⟨j,_,hj⟩
 change (j:ℤ)=n at hj
 omega
@[simp] theorem diff_ins (F:R⟦X⟧):diff (ins F)=ins (PowerSeries.derivative R F):=by
 ext1; funext n
 rw [diff_coeff]
 by_cases hn:0≤n
 · lift n to ℕ using hn
   rw [← Int.natCast_succ]
   rw [ins,HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_derivative]
   simp only [zsmul_eq_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.succ_eq_add_one,Nat.cast_succ]
   ring
 · rw [ins_coeff_neg (PowerSeries.derivative R F) n (by omega)]
   by_cases h:n+1=0
   · rw [h,zero_smul]
   · rw [ins_coeff_neg _ _ (by omega),smul_zero]
end A329105.LaurentDerivative
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp)
open scoped PowerSeries
abbrev Coeff:=Laurent XYZ
abbrev Series:=LaurentSeries Coeff
noncomputable def ins:Coeff⟦X⟧ →+* Series:=HahnSeries.ofPowerSeries ℤ Coeff
noncomputable def logAdd (w:XYZ →+ ℤ):Coeff →+ Coeff where
 toFun:=logPoly w
 map_zero':=by ext; simp
 map_add':=logPoly_add w
lemma log_one (w:XYZ →+ ℤ):logPoly w (1:Coeff)=0:=by
 change logPoly w (single 0 1)=0
 rw [logPoly_single,map_zero,zero_mul,single_zero]
private noncomputable def logSeriesAdd (w:XYZ →+ ℤ):Series →+ Series where
 toFun s:=s.map (logAdd w)
 map_zero':=by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,map_zero]
 map_add' s t:=by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_add,map_add]
noncomputable def logTorus (w:XYZ →+ ℤ):Derivation ℤ Series Series where
 toFun:=logSeriesAdd w
 map_add':=map_add (logSeriesAdd w)
 map_smul' c s:=by
   change logSeriesAdd w ((algebraMap ℤ Series c)*s)=c • logSeriesAdd w s
   rw [eq_intCast (algebraMap ℤ Series) c,← zsmul_eq_mul,map_zsmul]
 map_one_eq_zero':=by
   ext1; funext n
   change ((1:Series).map (logAdd w)).coeff n=_
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · exact log_one w
   · exact map_zero (logAdd w)
 leibniz' s t:=by
   change (s*t).map (logAdd w)=s*t.map (logAdd w)+t*s.map (logAdd w)
   rw [mul_comm t]
   ext1; funext n
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support,
     HahnSeries.coeff_mul_left' s.isPWO_support]
   · simp only [HahnSeries.map_coeff,map_sum,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro ij _
     exact (logPoly_mul w _ _).trans (add_comm _ _)
   all_goals exact Function.support_comp_subset (map_zero (logAdd w)) _
@[simp] theorem coeff_logTorus (w:XYZ →+ ℤ) (s:Series) (n:ℤ) :
   (logTorus w s).coeff n=logPoly w (s.coeff n):=rfl
noncomputable abbrev euler:=LaurentDerivative.euler (R:=Coeff)
noncomputable abbrev eulerDeriv:Derivation ℤ Series Series:=LaurentDerivative.eulerDeriv
@[simp] theorem coeff_euler (s:Series) (n:ℤ):(euler s).coeff n=n • s.coeff n :=
 LaurentDerivative.coeff_euler s n
noncomputable def ctCoeff:Coeff →+ ℤ where
 toFun f:=f.coeff 0
 map_zero':=rfl
 map_add' _ _:=rfl
noncomputable def ct:Series →+ LaurentSeries ℤ where
 toFun s:=s.map ctCoeff
 map_zero':=by ext; rfl
 map_add' _ _:=by ext; rfl
@[simp] theorem coeff_ct (s:Series) (n:ℤ):(ct s).coeff n=(s.coeff n).coeff 0:=rfl
@[simp] theorem ct_logTorus (w:XYZ →+ ℤ) (s:Series):ct (logTorus w s)=0:=by
 ext1; funext n
 simp
noncomputable def t:Seriesˣ where
 val:=HahnSeries.single 1 1
 inv:=HahnSeries.single (-1) 1
 val_inv:=by simp [HahnSeries.single_mul_single]
 inv_val:=by simp [HahnSeries.single_mul_single]
@[simp] theorem ins_X:ins PowerSeries.X=(t:Series):=HahnSeries.ofPowerSeries_X ..
noncomputable def cPlus:Coeff⟦X⟧:=1+4*PowerSeries.X
noncomputable def cMinus:Coeff⟦X⟧:=1+3*PowerSeries.X
private lemma unit_cPlus:IsUnit cPlus:=by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cPlus]
private lemma unit_cMinus:IsUnit cMinus:=by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cMinus]
noncomputable def cUnit:Seriesˣ:=t⁻¹*Units.map ins.toMonoidHom unit_cPlus.unit
@[simp] theorem val_cUnit:(cUnit:Series)=(↑t⁻¹:Series)*ins cPlus:=by
 simp [cUnit,IsUnit.unit_spec]
private noncomputable def monomial:Multiplicative Exp →* Series where
 toFun e :=
   let x:=Multiplicative.toAdd e
   HahnSeries.C (single (x.1,x.2.1,x.2.2.1) (1:ℤ))*(↑(cUnit^x.2.2.2):Series)
 map_one':=by simp; rfl
 map_mul' e f:=by
   change HahnSeries.C (single _ (1:ℤ))*(↑(cUnit^((Multiplicative.toAdd e).2.2.2+(Multiplicative.toAdd f).2.2.2)):Series)=_
   rw [zpow_add,Units.val_mul]
   rw [show (single ((Multiplicative.toAdd (e*f)).1,(Multiplicative.toAdd (e*f)).2.1,(Multiplicative.toAdd (e*f)).2.2.1) (1:ℤ):Coeff) =
     single ((Multiplicative.toAdd e).1,(Multiplicative.toAdd e).2.1,(Multiplicative.toAdd e).2.2.1) 1 *
     single ((Multiplicative.toAdd f).1,(Multiplicative.toAdd f).2.1,(Multiplicative.toAdd f).2.2.1) 1 by simp [single_mul_single]]
   rw [map_mul]
   change _=(HahnSeries.C (single _ (1:ℤ))*(↑(cUnit^((Multiplicative.toAdd e).2.2.2)):Series)) *
     (HahnSeries.C (single _ (1:ℤ))*(↑(cUnit^((Multiplicative.toAdd f).2.2.2)):Series))
   ring
noncomputable def specialize:Laurent Exp →+* Series :=
 liftNCRingHom (Int.castRingHom Series) monomial (fun _ _ => Commute.all _ _)
noncomputable def value (f:Form):=specialize (denotation f)
@[simp] theorem atom_value (e:Exp) (n:ℤ):value (atom e n) =
   (n:Series)* (HahnSeries.C (single (e.1,e.2.1,e.2.2.1) (1:ℤ))*(↑(cUnit^e.2.2.2):Series)):=by
 simp [value,specialize,denotation,liftNCRingHom_single,monomial]
@[simp] theorem value_add (f g:Form):value (Form.add f g)=value f+value g:=map_add ..
@[simp] theorem value_mul (f g:Form):value (Form.mul f g)=value f*value g:=map_mul ..
private lemma origin_one:(single ((0,0,0):XYZ) (1:ℤ):Coeff)=1:=rfl
@[simp] theorem value_constant (n:ℤ):value (constant n)=(n:Series):=by
 rw [constant,atom_value]
 simp [origin_one]
@[simp] theorem value_scale (n:ℤ) (f:Form):value (scale n f)=(n:Series)*value f:=by
 simp [scale]
@[simp] theorem value_sub (f g:Form):value (PackedLaurent.Form.sub f g)=value f-value g:=by
 simp only [PackedLaurent.Form.sub,value_add,value_scale,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
 ring
@[simp] theorem value_pow (f:Form) (k:ℕ):value (PackedLaurent.Form.pow f k)=value f^k:=by
 induction k with
 | zero => simp [PackedLaurent.Form.pow]
 | succ k ih => simp [PackedLaurent.Form.pow,ih,pow_succ']
@[simp] theorem value_sum (fs:List Form):value (PackedLaurent.Form.sum fs)=(fs.map value).sum:=by
 induction fs with
 | nil => simp [PackedLaurent.Form.sum]
 | cons f fs ih =>
   change value (Form.add f (PackedLaurent.Form.sum fs))=_
   rw [value_add,ih,List.map_cons,List.sum_cons]
@[simp] theorem value_parameter:value PFCertificate.parameter=(cUnit:Series):=by
 simp [PFCertificate.parameter,origin_one]
@[simp] theorem ins_C (r:Coeff):ins (PowerSeries.C r)=HahnSeries.C r:=HahnSeries.ofPowerSeries_C _
noncomputable def axis (v:XYZ):Coeff:=single v 1
noncomputable def PA:Coeff⟦X⟧ :=
 1+PowerSeries.X*(1+PowerSeries.C (axis (1,0,0))+PowerSeries.C (axis (-1,0,0)))
noncomputable def PB (v:XYZ):Coeff⟦X⟧ :=
 cPlus+PowerSeries.X*PowerSeries.C (axis v)+cPlus*PowerSeries.C (axis (-v))
noncomputable def lambdaBar:Coeff⟦X⟧:=cPlus*cMinus
noncomputable def familyBar:Coeff⟦X⟧ :=
 PowerSeries.X*PA*PB (0,1,0)*PB (0,0,1)-lambdaBar
private lemma tc:(t:Series)*(cUnit:Series)=ins cPlus:=by
 rw [val_cUnit,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
lemma tc4:(t:Series)*((cUnit:Series)-4)=1:=by
 rw [mul_sub,tc,cPlus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
private lemma tc1:(t:Series)*((cUnit:Series)-1)=ins cMinus:=by
 rw [mul_sub,tc]
 simp only [cPlus,cMinus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
theorem scaled_lambda:(t:Series)^4*value PFCertificate.lambda=ins lambdaBar:=by
 simp only [PFCertificate.lambda,value_mul,value_pow,value_sub,value_parameter,value_constant,Int.cast_ofNat]
 calc
   _=((t:Series)*(cUnit:Series))*((t:Series)*((cUnit:Series)-4))^2*
     ((t:Series)*((cUnit:Series)-1)):=by ring
   _=_:=by rw [tc,tc4,tc1,one_pow,mul_one,lambdaBar,map_mul]
theorem scaled_family:(t:Series)^4*value PFCertificate.family=ins familyBar:=by
 have hx:(t:Series)*(HahnSeries.C (axis (1,0,0))+HahnSeries.C (axis (-1,0,0))+
     (cUnit:Series)-3)=ins PA:=by
   rw [mul_sub,mul_add,mul_add,tc]
   simp only [PA,map_add,map_mul,map_one,ins_X,ins_C,cPlus,map_ofNat]
   ring
 have hy (v:XYZ):(t:Series)*(HahnSeries.C (axis v)+(cUnit:Series)+
     HahnSeries.C (axis (-v))*(cUnit:Series))=ins (PB v):=by
   rw [mul_add,mul_add,tc,show (t:Series)*(HahnSeries.C (axis (-v))*(cUnit:Series)) =
     ((t:Series)*(cUnit:Series))*HahnSeries.C (axis (-v)) by ring,tc]
   simp only [PB,map_add,map_mul,ins_X,ins_C]
   ring
 simp only [PFCertificate.family,value_sub,value_mul,value_sum,value_parameter,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,atom_value,value_constant,Int.cast_one,
   Int.cast_neg,Int.cast_ofNat,zpow_zero,zpow_one,Units.val_one,one_mul,mul_one,add_zero]
 have hy₁:=hy (0,1,0)
 have hy₂:=hy (0,0,1)
 clear hy
 simp only [show -((0,1,0):XYZ)=(0,-1,0) by rfl,show -((0,0,1):XYZ)=(0,0,-1) by rfl,axis] at hx hy₁ hy₂
 rw [mul_sub,scaled_lambda,familyBar,map_sub,map_mul,map_mul,map_mul,ins_X, ← hx, ← hy₁, ← hy₂]
 ring
theorem constant_family:PowerSeries.constantCoeff familyBar=-1:=by
 simp [familyBar,lambdaBar,cPlus,cMinus]
private theorem unit_family:IsUnit familyBar:=by
 rw [PowerSeries.isUnit_iff_constantCoeff,constant_family]
 simp
theorem value_family_isUnit:IsUnit (value PFCertificate.family):=by
 have h:=unit_family.map ins
 rw [← scaled_family] at h
 exact isUnit_of_mul_isUnit_right h
noncomputable def psi:Coeff⟦X⟧:=-lambdaBar*(↑unit_family.unit⁻¹:Coeff⟦X⟧)
theorem psi_mul_family:psi*familyBar=-lambdaBar:=by
 have h:(↑unit_family.unit⁻¹:Coeff⟦X⟧)*familyBar=1:=by
   calc
     _=(↑unit_family.unit⁻¹:Coeff⟦X⟧)*(↑unit_family.unit:Coeff⟦X⟧):=congrArg _ unit_family.unit_spec.symm
     _=1:=by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [psi,mul_assoc,h,mul_one]
theorem psi_constant:PowerSeries.constantCoeff psi=1:=by
 have h:=congrArg PowerSeries.constantCoeff psi_mul_family
 rw [map_mul,constant_family,map_neg] at h
 simpa [lambdaBar,cPlus,cMinus] using h
theorem psi_matches_certificate:ins psi*value PFCertificate.family=-value PFCertificate.lambda:=by
 have he:=congrArg ins psi_mul_family
 rw [map_mul,map_neg,← scaled_family,← scaled_lambda] at he
 apply (t^4).isUnit.mul_left_cancel
 push_cast
 linear_combination he
private theorem unit_lambda:IsUnit lambdaBar:=unit_cPlus.mul unit_cMinus
noncomputable def f:Coeff⟦X⟧:=-familyBar*(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)
theorem f_mul_lambda:f*lambdaBar=-familyBar:=by
 have h:(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)*lambdaBar=1:=by
   calc
     _=(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)*(↑unit_lambda.unit:Coeff⟦X⟧):=congrArg _ unit_lambda.unit_spec.symm
     _=1:=by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [f,mul_assoc,h,mul_one]
theorem f_mul_psi:f*psi=1:=by
 apply unit_lambda.mul_right_cancel
 calc
   (f*psi)*lambdaBar=psi*(f*lambdaBar):=by ring
   _=-(psi*familyBar):=by rw [f_mul_lambda,mul_neg]
   _=1*lambdaBar:=by rw [psi_mul_family,neg_neg,one_mul]
theorem f_constant:PowerSeries.constantCoeff f=1:=by
 have h:=congrArg PowerSeries.constantCoeff f_mul_psi
 rwa [map_mul,psi_constant,mul_one,map_one] at h
noncomputable def ctPS:Coeff⟦X⟧ →+ ℤ⟦X⟧ where
 toFun g:=PowerSeries.mk fun n => (PowerSeries.coeff n g).coeff 0
 map_zero':=by apply PowerSeries.ext; intro n; simp
 map_add' g h:=by
   apply PowerSeries.ext
   intro n
   simp only [PowerSeries.coeff_mk,map_add,coeff_add,Finsupp.add_apply]
@[simp] theorem coeff_ctPS (g:Coeff⟦X⟧) (n:ℕ) :
   PowerSeries.coeff n (ctPS g)=(PowerSeries.coeff n g).coeff 0:=by
 simp [ctPS]
noncomputable def period:ℤ⟦X⟧:=ctPS psi
theorem constant_period:PowerSeries.constantCoeff period=1:=by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,period,coeff_ctPS,
   PowerSeries.coeff_zero_eq_constantCoeff,psi_constant]
 simp
end A329105.CuspSeries
end
section
namespace A329105.CuspPrecision
open PowerSeries
open scoped PowerSeries
variable {R:Type*} [CommRing R]
private lemma first_precision (p:ℕ) (hp:p.Prime) (x:R) (n:ℕ) :
   (p:R) ∣ x^(p^n)-1-(x-1)^(p^n):=by
 obtain ⟨z,hz⟩:=exists_add_pow_prime_pow_eq hp (x-1) (1:R) n
 rw [sub_add_cancel,one_pow,mul_one] at hz
 exact ⟨(x-1)*z,by linear_combination hz⟩
private lemma raise_precision (p:ℕ) (hp:p.Prime) (x:R) (r:ℕ) (hr:0<r)
   (h:(p:R)^r ∣ x-1):(p:R)^(r+1) ∣ x^p-1:=by
 have h₁:(p:R)^(r+1) ∣ (x-1)^p:=by
   apply (pow_dvd_pow (p:R) (show r+1≤r*p by have:=hp.two_le; nlinarith)).trans
   rw [pow_mul]
   exact pow_dvd_pow_of_dvd h p
 have h₂:(p:R)^(r+1) ∣ (p:R)*(x-1):=by
   rw [pow_succ']
   exact mul_dvd_mul_left _ h
 have he:=hp.dvd_add_pow_sub_pow_of_dvd (x-1) (1:R) h₁ h₂
 rwa [sub_add_cancel,one_pow] at he
theorem nilpotent_precision (p:ℕ) (hp:p.Prime) (x t:R) (d:ℕ)
   (ht:t^(d+1)=0) (hx:t ∣ x-1) (h:ℕ):(p:R)^h ∣ x^(p^(d+h))-1:=by
 have hbound:d+1 ≤ p^d:=by
   clear ht
   induction d with
   | zero => simp
   | succ d ih =>
     rw [pow_succ]
     have:=hp.two_le
     nlinarith
 have hzero:(x-1)^(p^d)=0:=by
   obtain ⟨u,hu⟩:=hx
   rw [hu,mul_pow,← Nat.add_sub_of_le hbound,pow_add,ht,zero_mul,zero_mul]
 have hone:=first_precision p hp x d
 rw [hzero,sub_zero] at hone
 cases h with
 | zero => simp
 | succ h =>
   induction h with
   | zero =>
     rw [pow_one,Nat.zero_add,pow_succ,pow_mul]
     exact hone.trans (by simpa only [one_pow] using sub_dvd_pow_sub_pow (x^(p^d)) (1:R) p)
   | succ h ih =>
     rw [show d+(h+1+1)=(d+(h+1))+1 by omega,pow_succ p,pow_mul]
     exact raise_precision p hp _ _ (by omega) ih
theorem coeff_power_precision (p:ℕ) (hp:p.Prime) (f psi:R⟦X⟧)
   (h₀:constantCoeff f=1) (d h:ℕ) :
   (p:R)^h ∣ coeff d ((f^(p^(d+h))-1)*psi):=by
 let I:=Ideal.span ({(X:R⟦X⟧)^(d+1)}:Set (R⟦X⟧))
 let q:=Ideal.Quotient.mk I
 have ht:(q X)^(d+1)=0:=by
   rw [← map_pow]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 have hx:(X:R⟦X⟧) ∣ f-1:=by
   rw [X_dvd_iff,map_sub,h₀,map_one,sub_self]
 have hqx:q X ∣ q f-1:=by simpa only [map_sub,map_one] using map_dvd q hx
 obtain ⟨v,hv⟩:=nilpotent_precision p hp (q f) (q X) d ht hqx h
 obtain ⟨u,rfl⟩:=Ideal.Quotient.mk_surjective v
 change q f^(p^(d+h))-1=(p:_)^h*q u at hv
 have hmem:f^(p^(d+h))-1-(↑p:R⟦X⟧)^h*u ∈ I:=by
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   change q _=0
   simp only [map_sub,map_pow,map_one,map_mul,map_natCast,hv,sub_self]
 obtain ⟨w,hw⟩:=Ideal.mem_span_singleton.mp hmem
 have hf:(f^(p^(d+h))-1)*psi=(↑p:R⟦X⟧)^h*(u*psi)+X^(d+1)*(w*psi):=by
   linear_combination psi*hw
 rw [hf,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
 rw [← map_natCast C,← map_pow,coeff_C_mul]
 exact dvd_mul_right _ _
open CuspSeries CartierResidue
noncomputable def cuspMoment (n:ℕ):ℤ⟦X⟧:=ctPS (f^(n-1))
theorem cuspMoment_approx (p:ℕ) (hp:p.Prime) (d h:ℕ) :
   (p:ℤ)^h ∣ coeff d (cuspMoment (p^(d+h)))-coeff d period:=by
 have hn:1≤p^(d+h):=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
 have hf:f^(p^(d+h))=f^(p^(d+h)-1)*f:=by
   rw [← pow_succ,Nat.sub_add_cancel hn]
 have hdiv:=coeff_power_precision p hp f psi f_constant d h
 rw [sub_mul,one_mul,hf,mul_assoc,f_mul_psi,mul_one,map_sub] at hdiv
 obtain ⟨z,hz⟩:=hdiv
 have he:=congrArg (fun q:Coeff => q.coeff 0) hz
 simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at he
 rw [show (p:Coeff)^h=(↑((p:ℤ)^h):Coeff) by push_cast; rfl,coeff_int_mul] at he
 exact ⟨z.coeff 0,by simpa only [cuspMoment,period,coeff_ctPS] using he⟩
theorem cuspMoment_approx_ge (p:ℕ) (hp:p.Prime) (d h n:ℕ) (hn:d+h≤n) :
   (p:ℤ)^h ∣ coeff d (cuspMoment (p^n))-coeff d period:=by
 have hd:d+(n-d)=n:=by omega
 rw [←hd]
 exact (pow_dvd_pow (p:ℤ) (by omega:h≤n-d)).trans (cuspMoment_approx p hp d (n-d))
end A329105.CuspPrecision
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
noncomputable def dilate {R:Type*} [CommSemiring R] (p:ℕ) :
   AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
 AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)
def select (p:ℕ) (v:G → ℤ) (e:G):ℤ:=v (p • e)
lemma select_comp (p q:ℕ) (v:G → ℤ) :
   select p (select q v)=select (p*q) v:=by
 funext e
 simp only [select,smul_smul,Nat.mul_comm q p]
theorem cartierCondition_iff_select (p r:ℕ) (W:XYZ → ℤ) :
   CartierCondition p r W ↔ ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ select (p^s) W e:=by
 constructor
 · intro h s hs e
   apply h s hs (p^s • e)
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.2
     simp
 · intro h s hs e hx hy hz
   obtain ⟨x,hx⟩:=hx
   obtain ⟨y,hy⟩:=hy
   obtain ⟨z,hz⟩:=hz
   have he:e=(p^s:ℕ) • (x,y,z):=by
     apply Prod.ext
     · change e.1=(p^s:ℕ) • x
       simpa only [nsmul_eq_mul,Nat.cast_pow] using hx
     · apply Prod.ext
       · change e.2.1=(p^s:ℕ) • y
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hy
       · change e.2.2=(p^s:ℕ) • z
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hz
   rw [he]
   exact h s hs (x,y,z)
lemma select_act (p:ℕ) (f:Laurent G) (v:G → ℤ) (e:G) :
   select p (act (dilate p f) v) e=act f (select p v) e:=by
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,select,smul_sub]
 | ha f g hf hg => simp only [map_add,select,act_add] at hf hg ⊢; rw [hf,hg]
lemma dilate_frobenius_zmod (p:ℕ) [Fact p.Prime] (f:Laurent G) :
   AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
     AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f):=by
 have:CharP (AddMonoidAlgebra (ZMod p) G) p :=
   charP_of_injective_algebraMap' (ZMod p) p
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,single_pow,ZMod.pow_card]
 | ha f g hf hg =>
   simp only [map_add,map_pow] at hf hg ⊢
   rw [add_pow_char,hf,hg]
lemma dvd_frobenius_coeff (p:ℕ) (hp:p.Prime) (f:Laurent G) (e:G) :
   (p:ℤ) ∣ (dilate p f - f^p).coeff e:=by
 have:Fact p.Prime:=⟨hp⟩
 have he:=congrArg (fun f:AddMonoidAlgebra (ZMod p) G => f.coeff e)
   (dilate_frobenius_zmod p f)
 simp only [coeff_mapRingHom,Int.coe_castRingHom] at he
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
 simpa only [coeff_sub,Finsupp.sub_apply,Int.cast_sub,sub_eq_zero] using he.symm
@[simp] lemma act_sub_left (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f-g) v e=act f v e - act g v e:=by
 have h:=act_add (f-g) g v e
 rw [sub_add_cancel] at h
 omega
private lemma dvd_act_left (m:ℤ) (f:Laurent G) (v:G → ℤ) (e:G)
   (h:∀ a,m ∣ f.coeff a):m ∣ act f v e :=
 Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (h a) _
private lemma dvd_act_sq (m:ℤ) (f:Laurent G) (v:G → ℤ) (e:G)
   (h:∀ a,m ∣ f.coeff a):m^2 ∣ act (f^2) v e:=by
 rw [pow_two f,act_mul]
 apply Finset.dvd_sum
 intro a _
 simpa only [pow_two] using mul_dvd_mul (h a) (dvd_act_left m f v (e-a) h)
theorem select_pole_two (p:ℕ) (hp:p.Prime) (F H:Laurent G) (W:G → ℤ)
   (hW:∀ e,(p:ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e:G) :
   (p:ℤ)^2 ∣ act (F^2) (select p W) e -
     (2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e):=by
 let D:=dilate p F
 let P:=F^p
 let L:=(2*D-P)*F^(p-2)
 have hF:D^2=L*F^2+(D-P)^2:=by
   have hpow:F^(p-2)*F^2=P:=by
     rw [← pow_add,Nat.sub_add_cancel hp.two_le]
   rw [show L*F^2=(2*D-P)*P from calc
     L*F^2=(2*D-P)*(F^(p-2)*F^2):=mul_assoc _ _ _
     _=(2*D-P)*P:=congrArg (fun Q => (2*D-P)*Q) hpow]
   ring
 have hl:(p:ℤ)^2 ∣ act (L*F^2) W (p • e) - (L*H).coeff (p • e):=by
   have hh:=dvd_act_of_pointwise L (act (F^2) W - H.coeff) (p • e) ((p:ℤ)^2) hW
   rwa [act_sub_right, ← act_mul,act_coeff] at hh
 have herr:=dvd_act_sq ((p:ℤ)) (D-P) W (p • e) (dvd_frobenius_coeff p hp F)
 have hh:(p:ℤ)^2 ∣ act (D^2) W (p • e) - (L*H).coeff (p • e):=by
   rw [hF,act_add,add_sub_right_comm]
   exact dvd_add hl herr
 have hL:L*H=2*(D*(F^(p-2)*H)) - F^(2*p-2)*H:=by
   have hpow:F^p*F^(p-2)=F^(2*p-2):=by
     rw [← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
   rw [← hpow]
   dsimp [L,P]
   ring
 have hselect:(L*H).coeff (p • e) =
     2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e:=by
   rw [hL,coeff_sub,Finsupp.sub_apply]
   change (((2:ℤ):Laurent G)*(D*(F^(p-2)*H))).coeff (p • e) - _=_
   rw [coeff_int_mul, ← act_coeff]
   change 2*select p (act (dilate p F) (F^(p-2)*H).coeff) e - _=_
   rw [select_act]
   rfl
 rw [hselect] at hh
 change (p:ℤ)^2 ∣ select p (act ((dilate p F)^2) W) e - _ at hh
 rwa [← map_pow,select_act] at hh
open scoped Pointwise
def InBox (f:Laurent XYZ) (r:ℕ):Prop :=
 ∀ e,f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r
lemma InBox.mul {f g:Laurent XYZ} {r s:ℕ} (hf:InBox f r) (hg:InBox g s) :
   InBox (f*g) (r+s):=by
 intro e hne
 have h:=support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
 obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.1 h
 obtain ⟨a₁,a₂,a₃⟩:=hf a (Finsupp.mem_support_iff.mp ha)
 obtain ⟨b₁,b₂,b₃⟩:=hg b (Finsupp.mem_support_iff.mp hb)
 exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩
lemma InBox.pow {f:Laurent XYZ} (h:InBox f 1) (k:ℕ):InBox (f^k) k:=by
 induction k with
 | zero =>
   intro e hn
   by_cases hz:e=0
   · subst e; simp
   · exfalso
     apply hn
     rw [pow_zero]
     change (single (0:XYZ) 1:Laurent XYZ).coeff e=0
     simp [coeff_single,Ne.symm hz]
 | succ k ih => simpa only [pow_succ] using ih.mul h
lemma select_scalar_of_box {f:Laurent XYZ} {k p:ℕ} (hb:InBox f k) (hk:k < p) :
   select p f.coeff=(single (0:XYZ) (f.coeff 0):Laurent XYZ).coeff:=by
 classical
 funext e
 by_cases he:e=0
 · subst e; simp [select]
 · have hh:f.coeff (p • e)=0:=by
     by_contra hn
     have h:=hb (p • e) hn
     change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
     simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
     have hvan:∀ a:ℤ,p*a.natAbs ≤ k → a=0:=by
       intro a ha
       by_contra hne
       have h₀:1 ≤ a.natAbs:=by
         have h₀:a.natAbs ≠ 0:=fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
         omega
       have h₁:=Nat.mul_le_mul_left p h₀
       omega
     exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
   rw [select,hh]
   simp [coeff_single,Ne.symm he]
theorem select_pole_two_box (p:ℕ) (hp:p.Prime) (F H:Laurent XYZ) (W:XYZ → ℤ)
   (hf:InBox F 1) (hh:InBox H 1)
   (hW:∀ e,(p:ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e:XYZ) :
   (p:ℤ)^2 ∣ act (F^2) (select p W) e -
     (2*(F^(p-2)*H).coeff 0*F.coeff e - select p (F^(2*p-2)*H).coeff e):=by
 have hb:InBox (F^(p-2)*H) (p-2+1):=(hf.pow _).mul hh
 have hs:=select_scalar_of_box hb (show p-2+1 < p by have:=hp.two_le; omega)
 have ht:=select_pole_two p hp F H W hW e
 rw [hs,act_coeff,coeff_mul_single_apply,neg_zero,add_zero] at ht
 convert ht using 1
 ring
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
def AtMost (w:G →+ ℤ) (b:ℤ) (v:G → ℤ):Prop :=
 ∀ e,b < w e → v e=0
lemma AtMost.mono {w:G →+ ℤ} {b c:ℤ} {v:G → ℤ}
   (h:AtMost w b v) (hbc:b ≤ c):AtMost w c v :=
 fun e he => h e (hbc.trans_lt he)
lemma AtMost.sub {w:G →+ ℤ} {b:ℤ} {v v':G → ℤ}
   (h:AtMost w b v) (h':AtMost w b v'):AtMost w b (v-v'):=by
 intro e he
 simp [h e he,h' e he]
lemma AtMost.act {w:G →+ ℤ} {a b:ℤ} {f:Laurent G} {v:G → ℤ}
   (hf:AtMost w a f.coeff) (hv:AtMost w b v):AtMost w (a+b) (act f v):=by
 classical
 intro e he
 apply Finset.sum_eq_zero
 intro t ht
 have hta:w t ≤ a:=by
   by_contra! h
   exact (Finsupp.mem_support_iff.mp ht) (hf t h)
 have het:b < w (e-t):=by rw [map_sub]; omega
 change f.coeff t*v (e-t)=0
 rw [hv _ het,mul_zero]
lemma AtMost.single (w:G →+ ℤ) (t:G) (c:ℤ) :
   AtMost w (w t) (single t c:Laurent G).coeff:=by
 classical
 intro e he
 have ht:t ≠ e:=by intro h; rw [h] at he; exact (lt_irrefl _ he)
 simp only [coeff_single,Finsupp.single_apply,ht,if_false]
lemma AtMost.one (w:G →+ ℤ):AtMost w 0 (1:Laurent G).coeff:=by
 change AtMost w 0 (AddMonoidAlgebra.single 0 1:Laurent G).coeff
 simpa only [map_zero] using AtMost.single w 0 1
lemma AtMost.pow {w:G →+ ℤ} {a:ℤ} {f:Laurent G}
   (hf:AtMost w a f.coeff) (n:ℕ):AtMost w ((n:ℤ)*a) (f^n).coeff:=by
 induction n with
 | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using AtMost.one w
 | succ n ih =>
   have h:=ih.act hf
   simp only [Nat.cast_succ,add_mul,one_mul,pow_succ]
   exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)
lemma act_sum_left {ι:Type*} (s:Finset ι) (f:ι → Laurent G) (v:G → ℤ) (e:G) :
   act (∑ i ∈ s,f i) v e=∑ i ∈ s,act (f i) v e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp [ha,ih]
noncomputable def geomInverse (w:G →+ ℤ) (R:Laurent G) (b:ℤ)
   (v:G → ℤ) (e:G):ℤ :=
 ∑ i ∈ Finset.range ((b-w e).toNat+1),act (R^i) v e
private lemma geom_term_vanish {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {i:ℕ}
   (hi:b - w e < i):act (R^i) v e=0:=by
 apply (hR.pow i).act hv
 omega
lemma geomInverse_truncate {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {n:ℕ}
   (hn:b - w e < n) :
   geomInverse w R b v e=act (∑ i ∈ Finset.range n,R^i) v e:=by
 rw [act_sum_left,geomInverse]
 let m:=(b-w e).toNat+1
 have hm:b-w e < m:=by dsimp [m]; omega
 rcases le_total m n with h | h
 · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':m ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
 · symm
   apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':n ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
lemma geomInverse_bound {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   AtMost w b (geomInverse w R b v):=by
 intro e he
 rw [geomInverse_truncate hR hv (n:=1) (by omega)]
 simp [hv _ he]
theorem act_geomInverse {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   act (1-R) (geomInverse w R b v)=v:=by
 classical
 funext e
 let n:=(b-w e).toNat+1
 let S:Laurent G:=∑ i ∈ Finset.range n,R^i
 have hn:b-w e < n:=by dsimp [n]; omega
 have h0:=(AtMost.one w).sub (hR.mono (by decide:(-1:ℤ) ≤ 0))
 have htr:act (1-R) (geomInverse w R b v) e=act (1-R) (act S v) e:=by
   change (1-R).coeff.sum (fun a c => c*geomInverse w R b v (e-a)) =
     (1-R).coeff.sum (fun a c => c*act S v (e-a))
   apply Finset.sum_congr rfl
   intro a ha
   change (1-R).coeff a*geomInverse w R b v (e-a)=(1-R).coeff a*act S v (e-a)
   congr 1
   have ha':w a ≤ 0:=by
     by_contra! hh
     exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
   exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
 rw [htr, ← act_mul,mul_comm (1-R) S,show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
   act_sub_left,act_one,geom_term_vanish hR hv hn,sub_zero]
lemma bounded_solution_unique {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v)
   (h0:act (1-R) v=0):v=0:=by
 have h:∀ e,v e=act R v e:=by
   intro e
   have he:=congrFun h0 e
   rw [act_sub_left,act_one,Pi.zero_apply] at he
   omega
 have hn:∀ n:ℕ, ∀ e,v e=act (R^n) v e:=by
   intro n
   induction n with
   | zero => simp
   | succ n ih =>
     intro e
     rw [pow_succ,act_mul,show act R v=v from (funext h).symm]
     exact ih e
 funext e
 let n:=(b-w e).toNat+1
 rw [hn n e,geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
 rfl
def Bounded (w:G →+ ℤ) (v:G → ℤ):Prop:=∃ b,AtMost w b v
lemma Bounded.sub {w:G →+ ℤ} {v v':G → ℤ}
   (hv:Bounded w v) (hv':Bounded w v'):Bounded w (v-v'):=by
 obtain ⟨a,ha⟩:=hv
 obtain ⟨b,hb⟩:=hv'
 exact ⟨max a b,(ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩
structure MonicVertex (w:G →+ ℤ) (F:Laurent G) where
 u:G
 R:Laurent G
 lower:AtMost w (-1) R.coeff
 factor:F=single u 1*(1-R)
noncomputable def MonicVertex.of_top (w:G →+ ℤ) (F:Laurent G) (u:G)
   (hu:F.coeff u=1) (htop:∀ e,w u ≤ w e → e ≠ u → F.coeff e=0) :
   MonicVertex w F:=by
 classical
 let R:Laurent G:=1 - single (-u) 1*F
 refine ⟨u,R, ?_, ?_⟩
 · intro e he
   have hprod:(single (-u) 1*F).coeff e=F.coeff (u+e):=by
     rw [coeff_single_mul_apply,neg_neg,one_mul]
   change (1 - single (-u) 1*F).coeff e=0
   rw [coeff_sub,Finsupp.sub_apply,hprod]
   change (single 0 1:Laurent G).coeff e - _=0
   by_cases hz:e=0
   · subst e; simp [hu]
   · rw [show F.coeff (u+e)=0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
     simp [coeff_single,Ne.symm hz]
 · dsimp [R]
   rw [sub_sub_cancel, ← mul_assoc,single_mul_single,add_neg_cancel,one_mul]
   change F=1*F
   rw [one_mul]
lemma Bounded.coeff (w:G →+ ℤ) (F:Laurent G):Bounded w F.coeff:=by
 classical
 refine ⟨(∑ e ∈ F.coeff.support,(w e).natAbs:ℕ), ?_⟩
 intro e he
 by_contra hn
 have h:=Finset.single_le_sum (f:=fun a => (w a).natAbs)
   (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
 omega
lemma Bounded.act {w:G →+ ℤ} {v:G → ℤ} (f:Laurent G) (hv:Bounded w v) :
   Bounded w (act f v):=by
 obtain ⟨a,ha⟩:=Bounded.coeff w f
 obtain ⟨b,hb⟩:=hv
 exact ⟨a+b,ha.act hb⟩
theorem MonicVertex.solve {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) :
   ∃ V,Bounded w V ∧ act F V=v:=by
 let T:Laurent G:=single (-hF.u) 1
 obtain ⟨b,hb⟩:=hv.act T
 refine ⟨geomInverse w hF.R b (act T v),⟨b,geomInverse_bound hF.lower hb⟩, ?_⟩
 funext e
 calc
   act F (geomInverse w hF.R b (act T v)) e =
       act (single hF.u 1*(1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
     congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
   _=v e:=by
     rw [act_mul,act_geomInverse hF.lower hb, ← act_mul]
     simp [T,single_mul_single]
theorem MonicVertex.cancel_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ)
   (hd:∀ e,m ∣ act F v e):∀ e,m ∣ v e:=by
 let S:=act (1-hF.R) v
 have hS:∀ e,m ∣ S e:=by
   intro e
   have h:=hd (e+hF.u)
   have he:=congrArg (fun Q => act Q v (e+hF.u)) hF.factor
   rw [act_mul,act_single,one_mul,add_sub_cancel_right] at he
   rw [he] at h
   exact h
 obtain ⟨a,ha⟩:=hv.act (1-hF.R)
 let V:=geomInverse w hF.R a S
 have hV:Bounded w V:=⟨a,geomInverse_bound hF.lower ha⟩
 have hvV:Bounded w (v-V):=hv.sub hV
 have hV0:act (1-hF.R) (v-V)=0:=by
   funext e
   rw [act_sub_right,show act (1-hF.R) V=S from act_geomInverse hF.lower ha]
   exact sub_self _
 obtain ⟨b,hb⟩:=hvV
 have hv':v=V:=sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
 intro e
 rw [hv',show V e=geomInverse w hF.R a S e from rfl,geomInverse]
 exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS
theorem MonicVertex.solve_pow {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (k:ℕ) :
   ∃ V,Bounded w V ∧ act (F^k) V=v:=by
 induction k with
 | zero => exact ⟨v,hv,by funext e; simp⟩
 | succ k ih =>
   obtain ⟨V,hV,hk⟩:=ih
   obtain ⟨Z,hZ,hz⟩:=hF.solve hV
   exact ⟨Z,hZ,by funext e; rw [pow_succ,act_mul,hz,hk]⟩
theorem MonicVertex.cancel_pow_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ) (k:ℕ)
   (hd:∀ e,m ∣ act (F^k) v e):∀ e,m ∣ v e:=by
 induction k with
 | zero => simpa only [pow_zero,act_one] using hd
 | succ k ih =>
   have h:∀ e,m ∣ act F (act (F^k) v) e:=by
     intro e
     rw [← act_mul, ← pow_succ']
     exact hd e
   exact ih (hF.cancel_dvd (hv.act _) m h)
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {G:Type*} [AddCommGroup G]
noncomputable def pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):G → ℤ :=
 Classical.choose (hF.solve_pow (Bounded.coeff w H) k)
lemma pole_bounded {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):Bounded w (pole hF k H) :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1
@[simp] lemma act_pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):act (F^k) (pole hF k H)=H.coeff :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2
lemma act_pole_of_le {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   {k n:ℕ} (hkn:k ≤ n) (H:Laurent G) :
   act (F^n) (pole hF k H)=(F^(n-k)*H).coeff:=by
 funext e
 have he:F^n=F^(n-k)*F^k:=by rw [← pow_add,Nat.sub_add_cancel hkn]
 rw [he,act_mul,act_pole,act_coeff]
lemma Bounded.select {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) {p:ℕ} (hp:0 < p) :
   Bounded w (select p v):=by
 obtain ⟨b,hb⟩:=h
 refine ⟨max b 0,fun e he => hb _ ?_⟩
 rw [map_nsmul,nsmul_eq_mul]
 have he0:0 ≤ w e:=(le_max_right b 0).trans he.le
 have hep:1 ≤ (p:ℤ):=by exact_mod_cast hp
 exact ((le_max_left b 0).trans_lt he).trans_le (by
   simpa using mul_le_mul_of_nonneg_right hep he0)
lemma Bounded.sum {ι:Type*} (s:Finset ι) {w:G →+ ℤ} (f:ι → G → ℤ)
   (hf:∀ i ∈ s,Bounded w (f i)):Bounded w (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0,by simp [AtMost]⟩
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha]
   obtain ⟨b,hb⟩:=hf a (Finset.mem_insert_self _ _)
   obtain ⟨c,hc⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
   refine ⟨max b c,fun e he => ?_⟩
   simp only [Pi.add_apply,hb e ((le_max_left b c).trans_lt he),
     hc e ((le_max_right b c).trans_lt he),zero_add]
lemma Bounded.const_mul {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) (c:ℤ) :
   Bounded w (fun e => c*v e):=by
 obtain ⟨b,hb⟩:=h
 exact ⟨b,fun e he => by change c*v e=0; rw [hb e he,mul_zero]⟩
lemma act_sum_right {ι:Type*} (s:Finset ι) (f:Laurent G) (v:ι → G → ℤ) (e:G) :
   act f (∑ i ∈ s,v i) e=∑ i ∈ s,act f (v i) e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp only [Finset.sum_insert ha,act_add_right,ih]
lemma coeff_select_poly (p:ℕ) (hp:p ≠ 0):Function.Injective (fun e:XYZ => p • e):=by
 intro a b hab
 rcases a with ⟨a₁,a₂,a₃⟩
 rcases b with ⟨b₁,b₂,b₃⟩
 have hx:p • a₁=p • b₁:=congrArg Prod.fst hab
 have hy:p • a₂=p • b₂:=congrArg (fun e:XYZ => e.2.1) hab
 have hz:p • a₃=p • b₃:=congrArg (fun e:XYZ => e.2.2) hab
 simp only [nsmul_eq_mul] at hx hy hz
 have hpn:(p:ℤ) ≠ 0:=by exact_mod_cast hp
 exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))
noncomputable def stride (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ):Laurent XYZ :=
 ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)
@[simp] lemma stride_coeff (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ) :
   (stride p hp f).coeff=select p f.coeff:=rfl
lemma InBox.stride {p m:ℕ} (hp:0 < p) (hm:0 < m) {F:Laurent XYZ}
   (hb:InBox F (p*m-1)):InBox (stride p hp.ne' F) (m-1):=by
 intro e he
 have hh:=hb (p • e) he
 change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
   (p • e.2.2).natAbs ≤ p*m-1 at hh
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at hh
 have bound:∀ a:ℕ,p*a ≤ p*m-1 → a ≤ m-1:=by
   intro a ha
   by_contra! h
   have hl:=Nat.mul_le_mul_left p (show m ≤ a by omega)
   have hp0:0 < p*m:=Nat.mul_pos hp hm
   omega
 exact ⟨bound _ hh.1,bound _ hh.2.1,bound _ hh.2.2⟩
noncomputable def correction (p:ℕ) (F:Laurent G):Laurent G :=
 ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
lemma correction_eq (p:ℕ) (hp:p.Prime) (F:Laurent G) :
   F^p=dilate p F - ((p:ℤ):Laurent G)*correction p F:=by
 ext e
 have hd:=dvd_frobenius_coeff p hp F e
 have hh:(correction p F).coeff e=(dilate p F - F^p).coeff e / (p:ℤ) :=
   Finsupp.mapRange_apply (hf:=by simp)
 simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul,hh] at hd ⊢
 rw [Int.mul_ediv_cancel' hd]
 ring
lemma select_sub (p:ℕ) (v v':G → ℤ) (e:G):select p (v-v') e =
   select p v e - select p v' e:=rfl
def shiftSum {l r:ℕ} (a:Fin l → Fin r):ℕ:=∑ i,(a i).val
lemma shiftSum_le {l r:ℕ} (a:Fin l → Fin r):shiftSum a ≤ l*(r-1):=by
 unfold shiftSum
 simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _:Fin l => r-1)
   (fun i _ => show (a i).val ≤ r-1 by have:=(a i).isLt; omega)
lemma homogeneous_geom_pow {R:Type*} [CommRing R] (T D:R) (l r:ℕ) :
   (∑ i:Fin r,T^(i.val)*D^(r-1-i.val))^l =
     ∑ a:Fin l → Fin r,T^(shiftSum a)*D^(l*(r-1)-shiftSum a):=by
 rw [Fintype.sum_pow]
 apply Finset.sum_congr rfl
 intro a _
 simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,shiftSum]
 have hsum:(∑ i,(r-1-(a i).val))=l*(r-1) - (∑ i,(a i).val):=by
   rw [Finset.sum_tsub_distrib]
   · simp
   · intro i _; have:=(a i).isLt; omega
 rw [hsum]
lemma dvd_act_polynomial (m:ℤ) (R:Laurent G) (V:G → ℤ) (e:G)
   (h:(m:Laurent G) ∣ R):m ∣ act R V e:=by
 obtain ⟨Q,hQ⟩:=h
 rw [hQ, ← zsmul_eq_mul,act_zsmul_left]
 exact dvd_mul_right _ _
theorem pole_cartier_expansion {w:XYZ →+ ℤ} {F:Laurent XYZ} (hF:MonicVertex w F)
   (p:ℕ) (hp:p.Prime) (k l r:ℕ) (hkl:k ≤ p*l) (hr:0 < r)
   (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select p (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^(shiftSum a) *
       pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H))) e:=by
 classical
 let D:=dilate p F
 let E:=correction p F
 let T:Laurent XYZ:=((p:ℤ):Laurent XYZ)*E
 let A:=F^(p*l-k)*H
 let n:=l*(r-1)
 let N:=l+n
 let S:Laurent XYZ:=∑ i:Fin r,T^(i.val)*D^(r-1-i.val)
 let V:=pole hF k H
 let term (a:Fin l → Fin r):XYZ → ℤ :=
   fun e => (p:ℤ)^shiftSum a*pole hF (l+shiftSum a)
     (stride p hp.ne_zero (E^shiftSum a*A)) e
 let W:XYZ → ℤ:=∑ a,term a
 have hDN:N=r*l:=by
   dsimp [N,n]
   rw [Nat.add_comm l, ← Nat.mul_succ,show (r-1).succ=r by omega,Nat.mul_comm]
 have hSt:(D-T)*S=D^r-T^r:=by
   dsimp only [S]
   rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => T^i*D^(r-1-i))]
   exact (Commute.all T D).mul_neg_geom_sum₂ r
 have hfd:((↑((p:ℤ)^r)):Laurent XYZ) ∣ D^N - (F^(p*l))*S^l:=by
   rw [hDN,pow_mul D,pow_mul F p l,correction_eq p hp F, ← mul_pow,hSt]
   apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
   rw [sub_sub_cancel,show T^r=((↑((p:ℤ)^r)):Laurent XYZ)*E^r from by
     simp [T,mul_pow]]
   exact dvd_mul_right _ _
 have hnum:∀ x,(p:ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x:=by
   intro x
   have hh:=dvd_act_polynomial _ _ V x hfd
   rw [act_sub_left,mul_comm (F^(p*l)) (S^l),act_mul,act_pole_of_le hF hkl H,
     act_coeff] at hh
   exact hh
 have hb:Bounded w (select p V - W) :=
   ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
     (pole_bounded hF _ _).const_mul _))
 have hd:∀ x,(p:ℤ)^r ∣ act (F^N) (select p V - W) x:=by
   intro x
   have h:=hnum (p • x)
   have hL:act (D^N) V (p • x)=act (F^N) (select p V) x:=by
     change select p (act ((dilate p F)^N) V) x=_
     rw [← map_pow,select_act]
   have hR:(S^l*A).coeff (p • x)=act (F^N) W x:=by
     change (S^l*A).coeff (p • x)=act (F^N) (∑ a,term a) x
     have hS:S^l=∑ a:Fin l → Fin r,T^(shiftSum a)*D^(n-shiftSum a) :=
       homogeneous_geom_pow T D l r
     rw [hS,Finset.sum_mul,coeff_sum,
       Finsupp.finsetSum_apply,act_sum_right]
     apply Finset.sum_congr rfl
     intro a _
     let j:=shiftSum a
     have hj:j ≤ n:=shiftSum_le a
     have hjN:l+j ≤ N:=by dsimp [N]; omega
     have heN:N-(l+j)=n-j:=by dsimp [N]; omega
     have hrearrange:T^j*D^(n-j)*A =
         ((↑((p:ℤ)^j)):Laurent XYZ)*(D^(n-j)*(E^j*A)):=by
       simp only [T,mul_pow,Int.cast_pow]
       ring
     change (T^j*D^(n-j)*A).coeff (p • x) =
       act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
     rw [hrearrange,coeff_int_mul, ← act_coeff,act_int_mul,act_pole_of_le hF hjN,
       heN, ← act_coeff,stride_coeff]
     congr 1
     change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x=_
     rw [← map_pow,select_act]
   rwa [hL,hR, ← act_sub_right] at h
 have h:=hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
 simpa only [Pi.sub_apply,V,W,Finset.sum_apply,term,E,A] using h
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma InBox.mono {f:Laurent XYZ} {a b:ℕ} (h:InBox f a) (hab:a ≤ b):InBox f b:=by
 intro e he
 obtain ⟨h₁,h₂,h₃⟩:=h e he
 exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab⟩
lemma InBox.pow_support {f:Laurent XYZ} {a:ℕ} (h:InBox f a) (k:ℕ) :
   InBox (f^k) (k*a):=by
 induction k with
 | zero => simpa only [zero_mul,pow_zero] using InBox.pow (f:=(0:Laurent XYZ)) (by
     intro e he
     exact (he (by rfl)).elim) 0
 | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h
lemma InBox.sub {f g:Laurent XYZ} {r:ℕ} (hf:InBox f r) (hg:InBox g r) :
   InBox (f-g) r:=by
 intro e he
 by_cases h:f.coeff e=0
 · apply hg
   intro h'
   apply he
   rw [coeff_sub,Finsupp.sub_apply,h,h',sub_zero]
 · exact hf e h
lemma InBox.dilate {f:Laurent XYZ} {p a:ℕ} (hp:p ≠ 0) (h:InBox f a) :
   InBox (dilate p f) (p*a):=by
 intro e he
 let E:XYZ ↪ XYZ:=⟨fun e => p • e,coeff_select_poly p hp⟩
 have he':e ∈ (f.coeff.mapDomain E).support:=Finsupp.mem_support_iff.mpr he
 rw [Finsupp.support_mapDomain_embedding] at he'
 obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp he'
 obtain ⟨h₁,h₂,h₃⟩:=h u (Finsupp.mem_support_iff.mp hu)
 change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
 exact ⟨Nat.mul_le_mul_left p h₁,Nat.mul_le_mul_left p h₂,Nat.mul_le_mul_left p h₃⟩
lemma InBox.correction {f:Laurent XYZ} {p:ℕ} (hp:p ≠ 0) (h:InBox f 1) :
   InBox (correction p f) p:=by
 intro e he
 have hD:InBox (CartierResidue.dilate p f) p:=by simpa only [mul_one] using h.dilate hp
 have hd:=hD.sub (h.pow p)
 apply hd
 intro he'
 apply he
 change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp):XYZ →₀ ℤ) e=0
 rw [Finsupp.mapRange_apply,he',Int.zero_ediv]
lemma lift_numerator_box {p k l j:ℕ} (hp:p.Prime) (hk:0 < k) (hl:0 < l)
   (hkl:k ≤ p*l) (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   InBox (stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))) (l+j-1):=by
 apply InBox.stride hp.pos (by omega)
 have hb:=((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
 rw [Nat.mul_add]
 have he:j*p+(p*l-k+(k-1))=p*l+p*j-1:=by
   rw [Nat.mul_comm j p]
   omega
 rwa [← he]
def poleWeight (k:ℕ):ℕ:=(k-1)/3
def firstPole (p k:ℕ):ℕ:=(k-1)/p+1
lemma firstPole_bound {p k:ℕ} (hp:0 < p) (hk:0 < k):k ≤ p*firstPole p k:=by
 have hd:=Nat.mod_add_div (k-1) p
 have hm:=Nat.mod_lt (k-1) hp
 unfold firstPole
 rw [Nat.mul_add,mul_one]
 omega
lemma firstPole_pos (p k:ℕ):0 < firstPole p k:=Nat.succ_pos _
lemma firstPole_one_of_le {p k:ℕ} (hk:0 < k) (h:k ≤ p):firstPole p k=1:=by
 unfold firstPole
 rw [Nat.div_eq_of_lt (by omega),zero_add]
lemma weight_large_pole {p k:ℕ} (hp:5 ≤ p) (hl:1 < firstPole p k) :
   poleWeight (firstPole p k)+1 ≤ poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 unfold firstPole at hl ⊢
 unfold poleWeight
 omega
lemma weight_correction {p k j:ℕ} (hp:5 ≤ p) (hk:0 < k) (hj:0 < j) :
   poleWeight (firstPole p k+j)+1 ≤ j+poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
 · subst k
   simp [firstPole,poleWeight]
   omega
 · have hl:firstPole p k+1 ≤ k:=by unfold firstPole; omega
   unfold poleWeight
   omega
lemma weight_low_remainder {j:ℕ} (hj:2 ≤ j):poleWeight (1+j)+2 ≤ j:=by
 unfold poleWeight
 omega
lemma pole_eq {hF:MonicVertex w F} {k:ℕ} {H:Laurent XYZ} {V:XYZ → ℤ}
   (hV:Bounded w V) (he:act (F^k) V=H.coeff):V=pole hF k H:=by
 have hb:=hV.sub (pole_bounded hF k H)
 have hd:∀ e,(0:ℤ) ∣ act (F^k) (V-pole hF k H) e:=by
   intro e
   rw [act_sub_right,he,act_pole,sub_self]
 funext e
 exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))
lemma pole_const_mul (hF:MonicVertex w F) (k:ℕ) (H:Laurent XYZ) (z:ℤ) :
   pole hF k ((z:Laurent XYZ)*H)=fun e => z*pole hF k H e:=by
 symm
 apply pole_eq ((pole_bounded hF k H).const_mul z)
 funext e
 rw [act_int_mul,act_pole,coeff_int_mul]
lemma pole_over_one (hF:MonicVertex w F):pole hF 2 F=pole hF 1 1:=by
 symm
 apply pole_eq (pole_bounded hF 1 1)
 simpa using act_pole_of_le hF (by decide:1≤2) (1:Laurent XYZ)
end A329105.CartierResidue
end
section
namespace A329105.CuspMomentCuts
open PowerSeries CartierResidue CuspSeries PaddedBlocks OrdinaryRatios
open scoped PowerSeries
noncomputable section
abbrev L:=Coeff⟦X⟧
def sigma (p:ℕ) (hp:p≠0):L →+* L:=(PowerSeries.map (dilate (G:=XYZ) p)).comp (PowerSeries.expand p hp).toRingHom
def tau (p:ℕ) (hp:p≠0):ℤ⟦X⟧ →+* ℤ⟦X⟧:=(PowerSeries.expand p hp).toRingHom
lemma coeff_sigma (p:ℕ) (hp:p≠0) (f:L) (n:ℕ) :
   coeff n (sigma p hp f)=if p∣n then dilate p (coeff (n/p) f) else 0:=by
 change coeff n (PowerSeries.map (dilate p) (PowerSeries.expand p hp f))=_
 rw [coeff_map,coeff_expand]
 split_ifs <;> simp
private lemma map_twice {A B C:Type*} [CommRing A] [CommRing B] [CommRing C]
   (r:A→+*B) (s:B→+*C) (f:A⟦X⟧) :
   PowerSeries.map s (PowerSeries.map r f)=PowerSeries.map (s.comp r) f:=by
 apply PowerSeries.ext
 intro n
 simp only [PowerSeries.coeff_map,RingHom.comp_apply]
lemma sigma_mul (p q:ℕ) (hp:p≠0) (hq:q≠0) (f:L) :
   sigma p hp (sigma q hq f)=sigma (p*q) (Nat.mul_ne_zero hp hq) f:=by
 have hd:(dilate (G:=XYZ) (R:=ℤ) p).comp (dilate q)=dilate (p*q):=by
   apply RingHom.ext
   intro F
   induction F using induction_single_add with
   | hs e c => simp [dilate,AddMonoidAlgebra.mapDomain_single,smul_smul,mul_assoc]
   | ha f g hf hg => simp only [map_add,hf,hg]
 change PowerSeries.map (dilate p) (PowerSeries.expand p hp (PowerSeries.map (dilate q) (PowerSeries.expand q hq f)))=_
 rw [← PowerSeries.map_expand,← PowerSeries.expand_mul,map_twice,hd]
 rfl
lemma twist_sigma (p:ℕ) (hp:p≠0) (n:ℕ) (f:L) :
   twist (sigma p hp) n f=sigma (p^n) (pow_ne_zero n hp) f:=by
 induction n with
 | zero =>
   simp only [twist_zero,pow_zero]
   have he:dilate (G:=XYZ) (R:=ℤ) 1=RingHom.id Coeff:=by
     apply RingHom.ext
     intro F
     induction F using induction_single_add with
     | hs e c => simp [dilate,AddMonoidAlgebra.mapDomain_single]
     | ha f g hf hg => simp only [map_add,hf,hg]
   simp [sigma,he,PowerSeries.map_id]
 | succ n ih =>
   rw [twist_succ,ih,sigma_mul]
   simp only [pow_succ' p n]
lemma twist_tau (p:ℕ) (hp:p≠0) (n:ℕ) (f:ℤ⟦X⟧) :
   twist (tau p hp) n f=tau (p^n) (pow_ne_zero n hp) f:=by
 induction n with
 | zero => simp [tau,PowerSeries.expand_one_apply]
 | succ n ih =>
   rw [twist_succ,ih]
   change PowerSeries.expand p hp (PowerSeries.expand (p^n) (pow_ne_zero n hp) f)=_
   rw [← PowerSeries.expand_mul]
   simp only [tau,pow_succ' p n,AlgHom.toRingHom_eq_coe]
   rfl
def Bounded (f:L) (r:ℕ):=∀ n:ℕ,InBox (coeff n f) r
private lemma box_zero (r:ℕ):InBox (0:Coeff) r:=by intro e he; exact (he rfl).elim
private lemma box_add (a b:Coeff) (r:ℕ) (ha:InBox a r) (hb:InBox b r):InBox (a+b) r:=by
 intro e he
 by_cases hn:a.coeff e=0
 · apply hb
   intro H
   exact he (by simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn,H])
 · exact ha e hn
private lemma box_sum {ι:Type*} (s:Finset ι) (g:ι → Coeff) (r:ℕ)
   (h:∀ i∈s,InBox (g i) r):InBox (∑ i∈s,g i) r:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using box_zero r
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact box_add _ _ _ (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Bounded.one:Bounded (1:L) 0:=by
 intro n
 rw [coeff_one]
 split_ifs <;> rename_i h
 · exact InBox.pow (f:=(0:Coeff)) (box_zero 1) 0
 · exact box_zero 0
lemma Bounded.sub {f g:L} {r:ℕ} (hf:Bounded f r) (hg:Bounded g r):Bounded (f-g) r:=by
 intro n; rw [map_sub]; exact (hf n).sub (hg n)
lemma Bounded.mul {f g:L} {r s:ℕ} (hf:Bounded f r) (hg:Bounded g s):Bounded (f*g) (r+s):=by
 intro n
 rw [coeff_mul]
 exact box_sum _ _ _ (fun i _ => (hf i.1).mul (hg i.2))
lemma Bounded.pow {f:L} (hf:Bounded f 1) (k:ℕ):Bounded (f^k) k:=by
 induction k with
 | zero => simpa only [pow_zero] using Bounded.one
 | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma Bounded.sigma {f:L} {r:ℕ} (hf:Bounded f r) (p:ℕ) (hp:p≠0):Bounded (sigma p hp f) (p*r):=by
 intro n
 rw [coeff_sigma]
 split_ifs
 · exact (hf (n/p)).dilate hp
 · exact box_zero _
lemma Bounded.sum {ι:Type*} (s:Finset ι) (g:ι → L) (r:ℕ)
   (h:∀ i∈s,Bounded (g i) r):Bounded (∑ i∈s,g i) r:=by
 intro n
 rw [map_sum]
 exact box_sum _ _ _ (fun i hi => h i hi n)
private lemma ct_cut_poly (p k:ℕ) (hk:k<p) {f g:Coeff} (hf:InBox f k) :
   (f*dilate p g).coeff 0=f.coeff 0*g.coeff 0:=by
 have h:act (dilate p g) f.coeff 0=act g (select p f.coeff) 0:=by
   simpa only [select,smul_zero] using select_act p g f.coeff 0
 rw [select_scalar_of_box hf hk,act_coeff,act_coeff,AddMonoidAlgebra.coeff_mul_single_apply,neg_zero,add_zero] at h
 simpa only [mul_comm] using h
lemma ct_cut (p k:ℕ) (hp:p≠0) (hk:k<p) {f:L} (hf:Bounded f k) (g:L) :
   ctPS (f*sigma p hp g)=ctPS f*tau p hp (ctPS g):=by
 ext n
 rw [coeff_ctPS]
 change ctCoeff (coeff n (f*sigma p hp g))=_
 rw [coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [coeff_ctPS]
 change ((coeff i.1 f)*(coeff i.2 (sigma p hp g))).coeff 0 =
   ((coeff i.1 f).coeff 0)*coeff i.2 (PowerSeries.expand p hp (ctPS g))
 rw [coeff_sigma,coeff_expand]
 split_ifs
 · rw [ct_cut_poly p k hk (hf i.1),coeff_ctPS]
 · simp
private lemma padded_index (p a b:ℕ) (hp:0<p) :
   (p^a-1)+p^a*(p^b-1)=p^(a+b)-1:=by
 rw [pow_add,Nat.mul_sub,mul_one]
 have hp0:1≤p^a:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hp))
 have hle:p^a≤p^a*p^b:=by
   have hb:1≤p^b:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hp))
   simpa only [mul_one] using Nat.mul_le_mul_left (p^a) hb
 omega
abbrev low (p:ℕ) (f:L):=fun j => (f^(p-1))^(p^j)
lemma block_bound (p:ℕ) (hp:0<p) (f:L) (hf:Bounded f 1) (n:ℕ) :
   Bounded (block (sigma p (Nat.ne_of_gt hp)) (low p f) n) (p^(n+1)-1):=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   rw [block_eq,digits_powers p hp]
   apply (hf.pow _).sub
   apply Bounded.sum
   intro j hj
   have jn:=Finset.mem_range.mp hj
   rw [twist_sigma,digits_powers p hp]
   have hb:=(ih j jn).mul (Bounded.sigma (hf.pow (p^(n-j)-1)) (p^(j+1)) (pow_ne_zero (j+1) (Nat.ne_of_gt hp)))
   rwa [padded_index p (j+1) (n-j) hp,show j+1+(n-j)=n+1 by omega] at hb
lemma ct_dvd {m:ℤ} {f:L} (hf:(m:L) ∣ f):(m:ℤ⟦X⟧) ∣ ctPS f:=by
 obtain ⟨g,rfl⟩:=hf
 refine ⟨ctPS g,?_⟩
 ext n
 rw [← map_intCast (PowerSeries.C:Coeff →+* L),coeff_ctPS,coeff_C_mul,coeff_int_mul]
 rw [← map_intCast (PowerSeries.C:ℤ →+* ℤ⟦X⟧),coeff_C_mul,coeff_ctPS]
 rfl
theorem pure_recurrence (p:ℕ) (hp:p.Prime) (f:L) (hf:Bounded f 1) (n:ℕ) (hn:0 < n) :
   ctPS (f^(p^n-1))=∑ j ∈ Finset.range n,
     ctPS (block (sigma p hp.ne_zero) (low p f) j)*
       twist (tau p hp.ne_zero) (j+1) (ctPS (f^(p^(n-1-j)-1))):=by
 rw [← digits_powers p hp.pos,digits_cut _ _ n hn,map_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hnum:=pow_ne_zero (j+1) hp.ne_zero
 rw [twist_sigma,twist_tau,digits_powers p hp.pos,ct_cut _ _ hnum (by omega) (block_bound p hp.pos f hf j)]
private lemma dvd_of_coeff (m:ℤ) (f:L) (hf:∀ n e,m ∣ (coeff n f).coeff e):(m:L) ∣ f:=by
 refine ⟨PowerSeries.mk (fun n => AddMonoidAlgebra.ofCoeff ((coeff n f).coeff.mapRange (fun c => c/m) (by simp))),?_⟩
 apply PowerSeries.ext
 intro n
 rw [← map_intCast (PowerSeries.C:Coeff →+* L),coeff_C_mul,coeff_mk]
 apply AddMonoidAlgebra.coeff_injective
 ext e
 rw [coeff_int_mul]
 change _=m*((coeff n f).coeff e/m)
 exact (Int.mul_ediv_cancel' (hf n e)).symm
theorem frobenius_precision (p:ℕ) (hp:p.Prime) (g:L) :
   (p:L) ∣ g^p-sigma p hp.ne_zero g:=by
 letI:Fact p.Prime:=⟨hp⟩
 let A:=AddMonoidAlgebra (ZMod p) XYZ
 letI:CharP A p:=charP_of_injective_algebraMap' (ZMod p) p
 let ρ:Coeff →+* A:=AddMonoidAlgebra.mapRingHom XYZ (Int.castRingHom (ZMod p))
 have he:(frobenius A p).comp ρ=ρ.comp (dilate (G:=XYZ) p):=by
   apply RingHom.ext
   intro a
   change (ρ a)^p=ρ (dilate p a)
   rw [← map_pow]
   exact dilate_frobenius_zmod p a
 have hz:PowerSeries.map ρ (g^p)=PowerSeries.map ρ (sigma p hp.ne_zero g):=by
   rw [map_pow]
   have ht:PowerSeries.map (frobenius A p) (PowerSeries.expand p hp.ne_zero (PowerSeries.map ρ g))=(PowerSeries.map ρ g)^p :=
     MvPowerSeries.map_frobenius_expand p hp.ne_zero
   rw [← ht,← PowerSeries.map_expand,map_twice,he,← map_twice]
   rfl
 have hzero:PowerSeries.map ρ (g^p-sigma p hp.ne_zero g)=0:=by rw [map_sub,hz,sub_self]
 have hd:((p:ℤ):L) ∣ g^p-sigma p hp.ne_zero g:=by
   apply dvd_of_coeff
   intro n e
   have H:=congrArg (fun q:A⟦X⟧ => (PowerSeries.coeff n q).coeff e) hzero
   rw [PowerSeries.coeff_map,map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at H
   change ((AddMonoidAlgebra.mapRingHom XYZ (Int.castRingHom (ZMod p))) _).coeff e=0 at H
   rw [AddMonoidAlgebra.coeff_mapRingHom] at H
   have hZ:(↑((coeff n (g^p-sigma p hp.ne_zero g)).coeff e):ZMod p)=0:=H
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
 simpa only [Int.cast_natCast] using hd
theorem multiple_recurrence (p:ℕ) (hp:p.Prime) (f:L) (hf:Bounded f 1) (m n:ℕ)
   (hm:0 < m) (hn:0 < n) :
   (p:ℤ⟦X⟧)^n ∣ ctPS (f^(p^n*m-1)) - ∑ j ∈ Finset.range n,
     ctPS (block (sigma p hp.ne_zero) (low p f) j)*
       twist (tau p hp.ne_zero) (j+1) (ctPS (f^(p^(n-1-j)*m-1))):=by
 have hd:=padded_precision (p:L) (sigma p hp.ne_zero) (map_natCast _ _) (low p f)
   (fun j => (f^(m-1))^(p^j))
   (fun j hj => power_precision p hp _ _ (frobenius_precision p hp _) j hj)
   (fun j hj => power_precision p hp _ _ (frobenius_precision p hp _) j hj) n hn
 simp only [low,append_powers p hp.pos f m _ hm] at hd
 have hc:(p:L)^n=(↑((p:ℤ)^n):L):=by push_cast; rfl
 rw [hc] at hd
 have H:=ct_dvd hd
 simp only [Int.cast_pow,Int.cast_natCast,map_sub,map_sum] at H
 convert H using 2
 apply Finset.sum_congr rfl
 intro j hj
 rw [twist_sigma,twist_tau,ct_cut (p^(j+1)) (p^(j+1)-1) (pow_ne_zero _ hp.ne_zero)
   (by have:=pow_pos hp.pos (j+1); omega) (block_bound p hp.pos f hf j)]
end
end A329105.CuspMomentCuts
end
section
namespace A329105.CuspFamilySupport
open PowerSeries CartierResidue CuspSeries CuspMomentCuts
open scoped PowerSeries Pointwise
noncomputable section
private def CBound (w:XYZ →+ ℤ) (f:Coeff) (r:ℕ) :=
 ∀ e,f.coeff e≠0 → (w e).natAbs ≤ r
private def WBound (w:XYZ →+ ℤ) (F:L) (r:ℕ):=∀ n:ℕ,CBound w (coeff n F) r
private lemma cb_zero (w:XYZ →+ ℤ) (r:ℕ):CBound w 0 r:=by intro e he; exact (he rfl).elim
private lemma cb_add {w:XYZ →+ ℤ} {r:ℕ} {a b:Coeff} (ha:CBound w a r) (hb:CBound w b r) :
   CBound w (a+b) r:=by
 intro e he
 by_cases hn:a.coeff e=0
 · apply hb
   intro H
   exact he (by simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn,H])
 · exact ha e hn
private lemma cb_mul {w:XYZ →+ ℤ} {r s:ℕ} {a b:Coeff} (ha:CBound w a r) (hb:CBound w b s) :
   CBound w (a*b) (r+s):=by
 intro e he
 have h:=AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr he)
 obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.1 h
 rw [map_add]
 exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha x (Finsupp.mem_support_iff.mp hx)) (hb y (Finsupp.mem_support_iff.mp hy)))
private lemma cb_sum {ι:Type*} (w:XYZ →+ ℤ) (r:ℕ) (s:Finset ι) (g:ι → Coeff)
   (h:∀ i∈s,CBound w (g i) r):CBound w (∑ i∈s,g i) r:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using cb_zero w r
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact cb_add (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private lemma WBound.mono {w:XYZ →+ ℤ} {r s:ℕ} {F:L} (h:WBound w F r) (hr:r ≤ s):WBound w F s :=
 fun n e he => (h n e he).trans hr
private lemma WBound.add {w:XYZ →+ ℤ} {r:ℕ} {F G:L} (hF:WBound w F r) (hG:WBound w G r) :
   WBound w (F+G) r:=by intro n; rw [map_add]; exact cb_add (hF n) (hG n)
private lemma WBound.neg {w:XYZ →+ ℤ} {r:ℕ} {F:L} (hF:WBound w F r):WBound w (-F) r:=by
 intro n e he
 simp only [map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero] at he
 exact hF n e he
private lemma WBound.mul {w:XYZ →+ ℤ} {r s:ℕ} {F G:L} (hF:WBound w F r) (hG:WBound w G s) :
   WBound w (F*G) (r+s):=by
 intro n; rw [coeff_mul]
 exact cb_sum _ _ _ _ (fun i _ => cb_mul (hF i.1) (hG i.2))
private lemma WBound.scalar (w:XYZ →+ ℤ) (a:ℤ⟦X⟧):WBound w (a.map (Int.castRingHom Coeff)) 0:=by
 intro n e hn
 rw [coeff_map] at hn
 have h₀:e=0:=by
   by_contra he
   apply hn
   have H:=coeff_int_mul (1:Coeff) (coeff n a) e
   rw [mul_one] at H
   change (↑(coeff n a):Coeff).coeff e=0
   rw [H]
   change coeff n a*(AddMonoidAlgebra.single (0:XYZ) (1:ℤ)).coeff e=0
   simp [AddMonoidAlgebra.coeff_single,Ne.symm he]
 simp [h₀]
private lemma WBound.axis (w:XYZ →+ ℤ) (v:XYZ) (r:ℕ) (h:(w v).natAbs ≤ r) :
   WBound w (PowerSeries.C (CuspSeries.axis v)) r:=by
 intro n e he
 rw [PowerSeries.coeff_C] at he
 split_ifs at he with hn
 · have H:e=v:=by
     by_contra hn
     exact he (by simp [CuspSeries.axis,AddMonoidAlgebra.coeff_single,Ne.symm hn])
   simpa only [H] using h
 · exact (he rfl).elim
private lemma WBound.one (w:XYZ →+ ℤ):WBound w (1:L) 0:=by
 simpa only [map_one] using WBound.scalar w (1:ℤ⟦X⟧)
private lemma WBound.X (w:XYZ →+ ℤ):WBound w (PowerSeries.X:L) 0:=by
 simpa only [map_X] using WBound.scalar w (PowerSeries.X:ℤ⟦X⟧)
private lemma WBound.cPlus (w:XYZ →+ ℤ):WBound w CuspSeries.cPlus 0:=by
 have he:PowerSeries.map (Int.castRingHom Coeff) (1+4*PowerSeries.X:ℤ⟦X⟧)=CuspSeries.cPlus:=by
   simp only [CuspSeries.cPlus,map_add,map_one,map_mul,map_ofNat,map_X]
 rw [←he]
 exact WBound.scalar w _
private lemma WBound.PA (w:XYZ →+ ℤ) (r:ℕ) (h:(w (1,0,0)).natAbs ≤ r):WBound w CuspSeries.PA r:=by
 have hn:(w (-1,0,0)).natAbs ≤ r:=by
   change (w (-((1,0,0):XYZ))).natAbs ≤ r
   rwa [map_neg,Int.natAbs_neg]
 have hone:=(WBound.one w).mono (Nat.zero_le r)
 exact hone.add (by simpa only [zero_add] using (WBound.X w).mul ((hone.add (WBound.axis w _ _ h)).add (WBound.axis w _ _ hn)))
private lemma WBound.PB (w:XYZ →+ ℤ) (v:XYZ) (r:ℕ) (h:(w v).natAbs ≤ r):WBound w (CuspSeries.PB v) r:=by
 have hn:(w (-v)).natAbs ≤ r:=by rwa [map_neg,Int.natAbs_neg]
 have h1:=(WBound.cPlus w).mono (Nat.zero_le r)
 have h2:=(WBound.X w).mul (WBound.axis w _ _ h)
 have h3:=(WBound.cPlus w).mul (WBound.axis w _ _ hn)
 simpa only [CuspSeries.PB,zero_add] using (h1.add (by simpa only [zero_add] using h2)).add (by simpa only [zero_add] using h3)
private def scale:ℤ⟦X⟧:=(1+4*PowerSeries.X)*(1+3*PowerSeries.X)
private theorem scale_unit:IsUnit scale:=by rw [isUnit_iff_constantCoeff]; simp [scale]
private lemma scale_map:PowerSeries.map (Int.castRingHom Coeff) scale=lambdaBar:=by
 simp only [scale,lambdaBar,cPlus,cMinus,map_mul,map_add,map_one,map_ofNat,map_X]
private lemma bound_f (w:XYZ →+ ℤ) (r s t:ℕ) (h₁:(w (1,0,0)).natAbs ≤ r)
   (h₂:(w (0,1,0)).natAbs ≤ s) (h₃:(w (0,0,1)).natAbs ≤ t):WBound w CuspSeries.f (r+s+t):=by
 let inv:ℤ⟦X⟧:=(↑(scale_unit.unit⁻¹):ℤ⟦X⟧)
 have hInv:(PowerSeries.map (Int.castRingHom Coeff) inv)*lambdaBar=1:=by
   rw [←scale_map,←map_mul,←scale_unit.unit_spec]
   change PowerSeries.map (Int.castRingHom Coeff) (((↑(scale_unit.unit⁻¹):ℤ⟦X⟧))*↑scale_unit.unit)=1
   rw [←Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
 have he:CuspSeries.f=(-familyBar)*PowerSeries.map (Int.castRingHom Coeff) inv:=by
   calc
     _=CuspSeries.f*lambdaBar*(PowerSeries.map (Int.castRingHom Coeff) inv):=by rw [mul_assoc,mul_comm lambdaBar,hInv,mul_one]
     _=_:=by rw [f_mul_lambda]
 have hScale:=(WBound.scalar w scale).mono (Nat.zero_le (r+s+t))
 rw [scale_map] at hScale
 have hfamily:WBound w familyBar (r+s+t):=by
   have hm:WBound w (PowerSeries.X*CuspSeries.PA*CuspSeries.PB (0,1,0)*CuspSeries.PB (0,0,1)) (r+s+t):=by
     simpa only [zero_add] using (((WBound.X w).mul (WBound.PA w r h₁)).mul (WBound.PB w _ s h₂)).mul (WBound.PB w _ t h₃)
   simpa only [familyBar,sub_eq_add_neg] using hm.add hScale.neg
 rw [he]
 simpa only [add_zero] using hfamily.neg.mul (WBound.scalar w inv)
private def wx:XYZ →+ ℤ where
 toFun e:=e.1
 map_zero':=rfl
 map_add' _ _:=rfl
private def wy:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
private def wz:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
theorem bounded_f:Bounded CuspSeries.f 1:=by
 have Hx:=bound_f wx 1 0 0 (by decide) (by decide) (by decide)
 have Hy:=bound_f wy 0 1 0 (by decide) (by decide) (by decide)
 have Hz:=bound_f wz 0 0 1 (by decide) (by decide) (by decide)
 intro n e he
 exact ⟨Hx n e he,Hy n e he,Hz n e he⟩
end
end A329105.CuspFamilySupport
end
section
namespace A329105.CuspMomentConnection
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts OrdinaryRatios
open scoped PowerSeries
noncomputable section
abbrev S:=ℤ⟦X⟧
abbrev D:=PowerSeries.derivative ℤ
def U (p:ℕ) (hp:p.Prime) (j:ℕ):S :=
 ctPS (PaddedBlocks.block (sigma p hp.ne_zero) (low p CuspSeries.f) j)
def A (p n:ℕ):S:=cuspMoment (p^n)
def B (p m n:ℕ):S:=cuspMoment (p^n*m)
lemma U_dvd (p:ℕ) (hp:p.Prime) (j:ℕ):(p:S)^j ∣ U p hp j:=by
 have hd:=PaddedBlocks.block_precision (p:L) (sigma p hp.ne_zero) (map_natCast _ _)
   (low p CuspSeries.f) (fun n hn => PaddedBlocks.power_precision p hp _ _ (frobenius_precision p hp _) n hn) j
 have hc:(p:L)^j=(↑((p:ℤ)^j):L):=by push_cast; rfl
 rw [hc] at hd
 simpa only [U,Int.cast_pow,Int.cast_natCast] using ct_dvd hd
lemma U_zero (p:ℕ) (hp:p.Prime):U p hp 0=cuspMoment p:=by
 rw [U,PaddedBlocks.block_eq,Finset.range_zero,Finset.sum_empty,sub_zero,PaddedBlocks.digits_powers p hp.pos]
 simp [cuspMoment]
lemma A_rec (p:ℕ) (hp:p.Prime) (n:ℕ) (hn:0 < n) :
   A p n=∑ j ∈ Finset.range n,U p hp j*twist (tau p hp.ne_zero) (j+1) (A p (n-1-j)) :=
 pure_recurrence p hp _ CuspFamilySupport.bounded_f n hn
lemma B_rec (p:ℕ) (hp:p.Prime) (m n:ℕ) (hm:0 < m) (hn:0 < n) :
   (p:S)^n ∣ B p m n-∑ j ∈ Finset.range n,U p hp j*twist (tau p hp.ne_zero) (j+1) (B p m (n-1-j)) :=
 multiple_recurrence p hp _ CuspFamilySupport.bounded_f m n hm hn
lemma const_moment (m:ℕ):constantCoeff (cuspMoment m)=1:=by
 rw [← coeff_zero_eq_constantCoeff_apply,cuspMoment,coeff_ctPS,coeff_zero_eq_constantCoeff_apply,map_pow,f_constant,one_pow]
 simp
private theorem unit_A (p n:ℕ):IsUnit (A p n):=by rw [isUnit_iff_constantCoeff,A,const_moment]; simp
def V (p n:ℕ):S:=↑((unit_A p n).unit⁻¹)
theorem A_mul_V (p n:ℕ):A p n*V p n=1:=by
 let u:=(unit_A p n).unit
 change A p n*(↑u⁻¹:S)=1
 calc
   _=(u:S)*(↑u⁻¹:S):=congrArg (fun x:S => x*(↑u⁻¹:S)) (unit_A p n).unit_spec.symm
   _=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
def connection (p n:ℕ):S:=D (A p n)*V p n
private lemma tau_derivative (p:ℕ) (hp:p.Prime) (G:S) :
   D (tau p hp.ne_zero G)=((p:S)*X^(p-1))*tau p hp.ne_zero (D G):=by
 unfold tau
 change D (PowerSeries.expand p hp.ne_zero G)=((p:S)*X^(p-1))*PowerSeries.expand p hp.ne_zero (D G)
 rw [PowerSeries.expand_apply,PowerSeries.expand_apply,
   PowerSeries.derivative_subst (HasSubst.X_pow hp.ne_zero),D.leibniz_pow,
   PowerSeries.derivative_X,smul_eq_mul,mul_one,nsmul_eq_mul,mul_comm]
theorem multiple_derivative (p:ℕ) (hp:p.Prime) (m n:ℕ) (hm:0 < m) :
   (p:S)^n ∣ D (B p m n)-connection p n*B p m n :=
 derivative_of_moments D (p:S) (tau p hp.ne_zero) (map_natCast _ _) (D.map_natCast p)
   ((p:S)*X^(p-1)) (dvd_mul_right _ _) (tau_derivative p hp) (U p hp) (A p) (B p m) (V p)
   (A_mul_V p) (U_dvd p hp) (A_rec p hp) (fun j hj => B_rec p hp m j hm hj) n
theorem connection_step (p:ℕ) (hp:p.Prime) (n:ℕ) :
   (p:S)^n ∣ connection p (n+1)-connection p n :=
 pure_connection_step D (p:S) (tau p hp.ne_zero) (map_natCast _ _) (D.map_natCast p)
   ((p:S)*X^(p-1)) (dvd_mul_right _ _) (tau_derivative p hp) (U p hp) (A p) (V p)
   (A_mul_V p) (U_dvd p hp) (A_rec p hp) n
theorem connection_stable (p:ℕ) (hp:p.Prime) (r n N:ℕ) (hr:r≤n) (hn:n≤N) :
   (p:S)^r ∣ connection p N-connection p n:=by
 induction N with
 | zero => simp [show n=0 by omega]
 | succ N ih =>
   by_cases h:n=N+1
   · simp [h]
   have he:=(pow_dvd_pow (p:S) (show r≤N by omega)).trans (connection_step p hp N)
   simpa only [sub_add_sub_cancel] using dvd_add he (ih (by omega))
private lemma series_dvd (a:ℤ) (F:S) (h:∀ i,a ∣ coeff i F):(a:S) ∣ F:=by
 refine ⟨PowerSeries.mk (fun n => coeff n F/a),?_⟩
 ext n
 rw [← map_intCast (PowerSeries.C:ℤ →+* S),coeff_C_mul,coeff_mk]
 exact (Int.mul_ediv_cancel' (h n)).symm
private lemma extract (a:ℤ) (F:S) (h:(a:S) ∣ F) (i:ℕ):a ∣ coeff i F:=by
 obtain ⟨g,rfl⟩:=h
 rw [← map_intCast (PowerSeries.C:ℤ →+* S),coeff_C_mul]
 exact dvd_mul_right _ _
private lemma mul_coeff_precision (a:ℤ) (A B:S) (j:ℕ) (h:∀ i≤j,a ∣ coeff i B) :
   a ∣ coeff j (A*B):=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply Finset.dvd_sum
 intro i hi
 exact dvd_mul_of_dvd_right (h (j-i) (Nat.sub_le _ _)) _
private lemma connection_mul_A (p n:ℕ):connection p n*A p n=D (A p n):=by
 rw [connection,mul_assoc,mul_comm (V p n),A_mul_V,mul_one]
theorem period_connection (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤n) :
   (p:S)^r ∣ connection p n*period-D period:=by
 have hc:(p:S)^r=(↑((p:ℤ)^r):S):=by push_cast; rfl
 rw [hc]
 apply series_dvd
 intro j
 let N:=n+j+1+r
 have hN:n≤N:=by dsimp [N]; omega
 have sd:=connection_stable p hp r n N hr hN
 rw [hc] at sd
 have hprec (k:ℕ) (hk:k≤j+1):(p:ℤ)^r ∣ coeff k (A p N)-coeff k period :=
   cuspMoment_approx_ge p hp k r N (by dsimp [N]; omega)
 have he:connection p n*period-D period=(connection p n-connection p N)*period+
     (connection p N*(period-A p N)+(D (A p N)-D period)):=by
   linear_combination (connection_mul_A p N)
 rw [he,map_add,map_add]
 apply dvd_add
 · exact extract _ _ (dvd_mul_of_dvd_left (by rw [←neg_sub]; exact dvd_neg.mpr sd) _) j
 · apply dvd_add
   · apply mul_coeff_precision
     intro i hi
     rw [map_sub,← neg_sub]
     exact dvd_neg.mpr (hprec i (by omega))
   · rw [map_sub,coeff_derivative,coeff_derivative,← sub_mul]
     exact dvd_mul_of_dvd_left (hprec (j+1) le_rfl) _
theorem finite_period_congruence (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤n) :
   (p:S)^r ∣ D (A p n)*period-D period*A p n:=by
 have h:=dvd_mul_of_dvd_left (period_connection p hp r n hr) (A p n)
 convert h using 1
 rw [sub_mul,mul_right_comm (connection p n),connection_mul_A]
lemma digit_step (p:ℕ) (hp:p.Prime) (n:ℕ) :
   (p:S) ∣ A p (n+1)-cuspMoment p*tau p hp.ne_zero (A p n):=by
 rw [A_rec p hp (n+1) (by omega),Finset.sum_range_succ']
 simp only [Nat.add_sub_cancel,Nat.sub_zero,U_zero,twist_succ,twist_zero,add_sub_cancel_right]
 apply Finset.dvd_sum
 intro j hj
 exact dvd_mul_of_dvd_left ((dvd_pow_self (p:S) (Nat.succ_ne_zero j)).trans (U_dvd p hp (j+1))) _
theorem period_digit (p:ℕ) (hp:p.Prime) :
   (p:S) ∣ period-cuspMoment p*tau p hp.ne_zero period:=by
 rw [← Int.cast_natCast]
 apply series_dvd
 intro d
 let n:=d+1
 have he:period-cuspMoment p*tau p hp.ne_zero period =
     (period-A p (n+1))+(A p (n+1)-cuspMoment p*tau p hp.ne_zero (A p n))+
       cuspMoment p*tau p hp.ne_zero (A p n-period):=by
   rw [map_sub]
   ring
 rw [he,map_add,map_add]
 have hap (j:ℕ) (hj:j≤d):(p:ℤ) ∣ coeff j (A p n)-coeff j period:=by
   simpa only [A,pow_one] using cuspMoment_approx_ge p hp j 1 n (by dsimp [n]; omega)
 have hap':(p:ℤ) ∣ coeff d (A p (n+1))-coeff d period:=by
   simpa only [A,pow_one] using cuspMoment_approx_ge p hp d 1 (n+1) (by dsimp [n]; omega)
 apply dvd_add
 · apply dvd_add
   · rw [map_sub,← neg_sub]
     exact dvd_neg.mpr hap'
   · exact extract (p:ℤ) _ (by simpa only [Int.cast_natCast] using digit_step p hp n) d
 · apply mul_coeff_precision
   intro j hj
   change (p:ℤ) ∣ coeff j (PowerSeries.expand p hp.ne_zero (A p n-period))
   rw [coeff_expand]
   split_ifs
   · rw [map_sub]
     exact hap _ ((Nat.div_le_self _ _).trans hj)
   · exact dvd_zero _
private lemma red_tau (p:ℕ) (hp:p.Prime) (G:S) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red (tau p hp.ne_zero G)=(red G)^p:=by
 let _:Fact p.Prime:=⟨hp⟩
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 change PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.expand p hp.ne_zero G)=_
 rw [PowerSeries.map_expand]
 have hf:PowerSeries.map (frobenius (ZMod p) p) (PowerSeries.expand p hp.ne_zero (red G))=(red G)^p :=
   MvPowerSeries.map_frobenius_expand p hp.ne_zero
 rw [ZMod.frobenius_zmod,PowerSeries.map_id] at hf
 exact hf
private lemma red_step (p:ℕ) (hp:p.Prime) (G T:S)
   (h:(p:S) ∣ G - cuspMoment p*tau p hp.ne_zero T) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red G=red (cuspMoment p)*(red T)^p:=by
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 have he:=map_dvd red h
 have hz:red (p:S)=0:=by
   rw [map_natCast,← map_natCast (PowerSeries.C:ZMod p →+* PowerSeries (ZMod p)),ZMod.natCast_self,map_zero]
 rw [hz,zero_dvd_iff,map_sub,map_mul,sub_eq_zero,red_tau p hp] at he
 exact he
theorem period_frobenius (p:ℕ) (hp:p.Prime) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red period=red (cuspMoment p)*(red period)^p :=
 red_step p hp _ _ (period_digit p hp)
theorem finite_frobenius (p:ℕ) (hp:p.Prime) (n:ℕ) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red (A p (n+1))=red (cuspMoment p)*(red (A p n))^p :=
 red_step p hp _ _ (digit_step p hp n)
end
end A329105.CuspMomentConnection
end
section
namespace A329105.MomentPolynomials
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts
open scoped PowerSeries
noncomputable section
abbrev ZP:=Polynomial ℤ
abbrev LP:=Polynomial Coeff
abbrev S:=PowerSeries ℤ
def scale:ZP:=(1+4*Polynomial.X)*(1+3*Polynomial.X)
lemma scale_at {K:Type*} [CommRing K] (z:K) (hz:6*z=1):scale.eval₂ (Int.castRingHom K) z=90*z^2:=by
 have h4:1+4*z=10*z:=by linear_combination -hz
 have h3:1+3*z=9*z:=by linear_combination -hz
 change (Polynomial.eval₂RingHom (Int.castRingHom K) z) scale=_
 simp only [scale,map_mul,map_add,map_one,map_ofNat,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,h4,h3]
 ring
def ca:LP:=1+Polynomial.X*(1+Polynomial.C (axis (1,0,0))+Polynomial.C (axis (-1,0,0)))
def c4:LP:=1+4*Polynomial.X
def cb (v:CartierResidue.XYZ):LP:=c4+Polynomial.X*Polynomial.C (axis v)+c4*Polynomial.C (axis (-v))
def negFamily:LP:=scale.map (Int.castRingHom Coeff)-Polynomial.X*ca*cb (0,1,0)*cb (0,0,1)
def ctPoly (f:LP):ZP :=
 ⟨AddMonoidAlgebra.ofCoeff (f.toFinsupp.coeff.mapRange ctCoeff (map_zero ctCoeff))⟩
@[simp] theorem ctPoly_coeff (f:LP) (n:ℕ):(ctPoly f).coeff n=ctCoeff (f.coeff n):=by
 rw [ctPoly,Polynomial.coeff_ofFinsupp]
 change (Finsupp.mapRange ctCoeff (map_zero ctCoeff) f.toFinsupp.coeff) n=ctCoeff (f.coeff n)
 rw [Finsupp.mapRange_apply,Polynomial.toFinsupp_apply]
def numerator (m:ℕ):ZP:=ctPoly (negFamily^(m-1))
private lemma ct_swap (s:S) (F:L):ctPS (PowerSeries.map (Int.castRingHom Coeff) s*F)=s*ctPS F:=by
 apply PowerSeries.ext
 intro n
 rw [coeff_ctPS]
 change ctCoeff (coeff n (PowerSeries.map (Int.castRingHom Coeff) s*F))=_
 rw [coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [coeff_map,coeff_ctPS]
 exact CartierResidue.coeff_int_mul (coeff i.2 F) (coeff i.1 s) 0
private lemma coe_nat {R:Type*} [Semiring R] (n:ℕ):((n:Polynomial R):PowerSeries R)=(n:PowerSeries R) :=
 map_natCast Polynomial.coeToPowerSeries.ringHom n
private lemma mapScale:PowerSeries.map (Int.castRingHom Coeff) (scale: S)=lambdaBar:=by
 have h4:=coe_nat (R:=ℤ) 4
 have h3:=coe_nat (R:=ℤ) 3
 simp only [Nat.cast_ofNat] at h4 h3
 have he:(scale:S)=(1+4*X)*(1+3*X):=by
   simp only [scale,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X,h4,h3]
 rw [he]
 simp only [lambdaBar,cPlus,cMinus,map_mul,map_add,map_one,map_ofNat,map_X]
private lemma family_eq:(negFamily:L)= -familyBar:=by
 have hσ:((scale.map (Int.castRingHom Coeff):LP):L)=lambdaBar:=by
   rw [Polynomial.polynomial_map_coe,mapScale]
 have ha:(ca:L)=PA:=by simp [ca,PA]
 have h4:=coe_nat (R:=Coeff) 4
 simp only [Nat.cast_ofNat] at h4
 have hc:(c4:L)=cPlus:=by
   simp only [c4,cPlus,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_one,Polynomial.coe_X,h4]
 have hb (v:CartierResidue.XYZ):(cb v:L)=PB v:=by
   simp only [cb,PB,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,hc]
 simp only [negFamily,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,hσ,ha,hb,familyBar,neg_sub]
theorem moment_numerator (m:ℕ):(scale:S)^(m-1)*cuspMoment m=(numerator m:S):=by
 rw [cuspMoment,← ct_swap,map_pow,mapScale,← mul_pow,mul_comm lambdaBar,f_mul_lambda,← family_eq]
 apply PowerSeries.ext
 intro n
 rw [← Polynomial.coe_pow,coeff_ctPS,Polynomial.coeff_coe,Polynomial.coeff_coe]
 rw [numerator,ctPoly_coeff]
 rfl
def derivativeNumerator (m:ℕ):ZP :=
 (numerator m).derivative*scale-((m-1:ℕ):ZP)*numerator m*scale.derivative
private lemma scaled_diff (s B N:S) (k:ℕ) (h:s^k*B=N) :
   s^(k+1)*PowerSeries.derivative ℤ B=PowerSeries.derivative ℤ N*s-(k:S)*N*PowerSeries.derivative ℤ s:=by
 have he:=congrArg (PowerSeries.derivative ℤ) h
 cases k with
 | zero =>
   simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,sub_zero] at he ⊢
   rw [Nat.zero_add,pow_one,he,mul_comm]
 | succ k =>
   simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one] at he
   rw [pow_succ s (k+1)]
   push_cast at he ⊢
   linear_combination s*he - (( (k:ℕ):S)+1)*PowerSeries.derivative ℤ s*h
theorem derivative_numerator (m:ℕ) (hm:0 < m) :
   (scale:S)^m*PowerSeries.derivative ℤ (cuspMoment m)=(derivativeNumerator m:S):=by
 have hn:=scaled_diff (scale:S) (cuspMoment m) (numerator m:S) (m-1) (moment_numerator m)
 rwa [Nat.sub_add_cancel hm,PowerSeries.derivative_coe,PowerSeries.derivative_coe,←coe_nat,
   ← Polynomial.coe_mul,← Polynomial.coe_mul,← Polynomial.coe_mul,← Polynomial.coe_sub] at hn
theorem scaled_moment (m:ℕ) (hm:0 < m):(scale:S)^m*cuspMoment m=(scale:S)*(numerator m:S):=by
 have hk:m=m-1+1:=(Nat.sub_add_cancel hm).symm
 calc
   _=(scale:S)*((scale:S)^(m-1)*cuspMoment m):=by
     conv_lhs => lhs; arg 2; rw [hk]
     rw [pow_succ',mul_assoc]
   _=_:=congrArg (fun x:S => (scale:S)*x) (moment_numerator m)
theorem polynomial_period (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤n) :
   (p:S)^r ∣ (derivativeNumerator (p^n):S)*period-
     (scale:S)*(numerator (p^n):S)*PowerSeries.derivative ℤ period:=by
 have hm:0 < p^n:=pow_pos hp.pos n
 let m:=p^n
 change (p:S)^r ∣ (derivativeNumerator m:S)*period-
   (scale:S)*(numerator m:S)*PowerSeries.derivative ℤ period
 have h:=CuspMomentConnection.finite_period_congruence p hp r n hr
 change (p:S)^r ∣ PowerSeries.derivative ℤ (cuspMoment m)*period-
   PowerSeries.derivative ℤ period*cuspMoment m at h
 have he:=scaled_moment m hm
 have heq:(derivativeNumerator m:S)*period-(scale:S)*(numerator m:S)*PowerSeries.derivative ℤ period =
     (scale:S)^m*(PowerSeries.derivative ℤ (cuspMoment m)*period-PowerSeries.derivative ℤ period*cuspMoment m):=by
   rw [← derivative_numerator m hm,← he]
   ring
 rw [heq]
 exact dvd_mul_of_dvd_right h _
end
end A329105.MomentPolynomials
end
section
namespace A329105.FiniteMomentEvaluation
open Polynomial CuspSeries MomentPolynomials ToricGraphMoment
noncomputable section
variable {R:Type*} [CommRing R]
abbrev Torus (R:Type*) [CommRing R]:=LA R XYZ
abbrev scalar (R:Type*) [CommRing R]:R →+* Torus R:=AddMonoidAlgebra.singleZeroRingHom
abbrev coeffMap (R:Type*) [CommRing R]:Coeff →+* Torus R:=AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R)
def evaluate (t:R):LP →+* Torus R:=Polynomial.eval₂RingHom (coeffMap R) (scalar R t)
private lemma ctPoly_add (f g:LP):ctPoly (f+g)=ctPoly f+ctPoly g:=by
 ext n
 simp only [ctPoly_coeff,Polynomial.coeff_add,map_add]
private lemma ctPoly_mono (k:ℕ) (u:Coeff):ctPoly (monomial k u)=monomial k (ctCoeff u):=by
 ext n
 simp only [ctPoly_coeff,coeff_monomial]
 split_ifs <;> simp
lemma coeff_scal_mul (a:R) (F:Torus R) (e:XYZ):(scalar R a*F).coeff e=a*F.coeff e:=by
 change (AddMonoidAlgebra.single (0:XYZ) a*F).coeff e=_
 rw [AddMonoidAlgebra.coeff_single_mul_apply]
 simp
lemma coeff_at (t:R) (f:LP):(evaluate t f).coeff 0=(ctPoly f).eval₂ (Int.castRingHom R) t:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ctPoly_add,eval₂_add,hf,hg]
 | monomial n a =>
   rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_monomial,←map_pow,mul_comm,coeff_scal_mul,
     ctPoly_mono,eval₂_monomial,AddMonoidAlgebra.coeff_mapRingHom]
   change t^n*(Int.castRingHom R (a.coeff 0))=(Int.castRingHom R (a.coeff 0))*t^n
   exact mul_comm _ _
theorem numerator_at (t:R) (m:ℕ) :
   (numerator m).eval₂ (Int.castRingHom R) t=((evaluate t negFamily)^(m-1)).coeff 0:=by
 rw [numerator,←coeff_at,map_pow]
lemma derivative_at (t:R) (k:ℕ) :
   (derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t =
     (scale.eval₂ (Int.castRingHom R) t)*((k+1:R)*
       ((evaluate t negFamily)^k*(evaluate t negFamily.derivative)).coeff 0)-
     (k+1:R)*((evaluate t negFamily)^(k+1)).coeff 0*(scale.derivative.eval₂ (Int.castRingHom R) t):=by
 have cdiff (a:LP):(ctPoly a).derivative=ctPoly a.derivative:=by
   ext n
   simp only [coeff_derivative,ctPoly_coeff]
   simpa only [nsmul_eq_mul,Nat.cast_succ,mul_comm] using (map_nsmul ctCoeff (n+1) (a.coeff (n+1))).symm
 have cd:(numerator (k+2)).derivative=ctPoly ((negFamily^(k+1)).derivative):=by
   rw [numerator,cdiff,show k+2-1=k+1 by omega]
 have hnum:=(coeff_at t ((negFamily^(k+1)).derivative)).symm
 have hc:evaluate t (C ((k+1:ℕ):Coeff))=scalar R ((k+1:ℕ):R):=by simp only [map_natCast]
 conv_rhs at hnum =>
   rw [derivative_pow,map_mul,map_mul,hc,map_pow,Nat.add_sub_cancel,
     mul_assoc (scalar R ((k+1:ℕ):R)),coeff_scal_mul]
 rw [derivativeNumerator,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,eval₂_natCast,
   cd,hnum,numerator_at,show k+2-1=k+1 by omega]
 push_cast
 ring
end
end A329105.FiniteMomentEvaluation
end
section
namespace A329105.DiagonalLaurent
open Polynomial CuspSeries MomentPolynomials FiniteMomentEvaluation ToricGraphMoment
noncomputable section
variable {R:Type*} [CommRing R]
private def mono (v:XYZ):Torus R:=AddMonoidAlgebra.single v 1
private def A:Torus R:=7+mono (1,0,0)+mono (-1,0,0)
private def B (v:XYZ):Torus R:=10+mono v+10*mono (-v)
private def E (v:XYZ):Torus R:=1+mono (-v)
private abbrev y:XYZ:=(0,1,0)
private abbrev z:XYZ:=(0,0,1)
def F:Torus R:=A*B y*B z-3240
def Fa:Torus R:=B y*B z+A*E y*B z+A*B y*E z-1764
lemma map_F (S:Type*) [CommRing S] (f:R →+* S) :
   AddMonoidAlgebra.mapRingHom _ f (F:Torus R)=(F:Torus S):=by
 simp only [F,A,B,mono,map_sub,map_add,map_mul,map_ofNat,AddMonoidAlgebra.mapRingHom_single,map_one]
lemma map_Fa (S:Type*) [CommRing S] (f:R →+* S) :
   AddMonoidAlgebra.mapRingHom _ f (Fa:Torus R)=(Fa:Torus S):=by
 simp only [Fa,A,B,E,mono,map_sub,map_add,map_mul,map_one,map_ofNat,AddMonoidAlgebra.mapRingHom_single]
lemma F_explicit:(F:Torus R)=
   (7+AddMonoidAlgebra.single (1,0,0) 1+AddMonoidAlgebra.single (-1,0,0) 1)*
     (10+AddMonoidAlgebra.single (0,1,0) 1+10*AddMonoidAlgebra.single (0,-1,0) 1)*
     (10+AddMonoidAlgebra.single (0,0,1) 1+10*AddMonoidAlgebra.single (0,0,-1) 1)-3240:=rfl
private lemma evX (t:R):evaluate t X=scalar R t:=by rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_X]
private lemma evC (t:R) (a:Coeff):evaluate t (C a)=coeffMap R a:=by rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_C]
private lemma evAxis (t:R) (v:XYZ):evaluate t (C (axis v))=mono v:=by
 rw [evC,axis,AddMonoidAlgebra.mapRingHom_single,map_one,mono]
private lemma hzA (t:R) (ht:6*t=1):(6:Torus R)*scalar R t=1:=by
 simpa only [map_mul,map_ofNat,map_one] using congrArg (scalar R) ht
private lemma ea (t:R) (ht:6*t=1):evaluate t ca=scalar R t*A:=by
 simp only [ca,map_add,map_mul,map_one,evX,evAxis,A]
 linear_combination -(hzA t ht)
private lemma eb (t:R) (ht:6*t=1) (v:XYZ):evaluate t (cb v)=scalar R t*B v:=by
 simp only [cb,c4,map_add,map_mul,map_one,map_ofNat,evX,evAxis,B]
 linear_combination -(1+mono (-v))*hzA t ht
private lemma derA (t:R):evaluate t ca.derivative=A-6:=by
 simp only [ca,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_C,add_zero,mul_zero,zero_mul,one_mul,
   map_add,map_one,map_zero,evAxis,A]
 ring
private lemma derB (t:R) (v:XYZ):evaluate t (cb v).derivative=B v-6*E v:=by
 simp only [cb,c4,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_C,derivative_ofNat,
   add_zero,zero_add,mul_zero,zero_mul,one_mul,mul_one,map_add,map_mul,map_ofNat,evAxis,B,E]
 ring
private abbrev scaleC:LP:=scale.map (Int.castRingHom Coeff)
private lemma scaleC_eq:scaleC=(1+4*X)*(1+3*X):=by
 change Polynomial.map (Int.castRingHom Coeff) scale=_
 simp only [scale,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_X]
private lemma scaleF (t:R) (ht:6*t=1):evaluate t scaleC=3240*(scalar R t)^4:=by
 rw [scaleC_eq]
 simp only [map_mul,map_add,map_one,map_ofNat,evX]
 have he:=hzA t ht
 let u:=scalar R t
 change (1+4*u)*(1+3*u)=3240*u^4
 have h:36*u^2=1:=by linear_combination (6*u+1)*he
 linear_combination -(90*u^2)*h-(1+13*u)*he
private lemma scaleD (t:R):evaluate t scaleC.derivative=7+24*scalar R t:=by
 rw [scaleC_eq]
 simp only [derivative_mul,derivative_add,derivative_one,derivative_ofNat,derivative_X,mul_zero,zero_mul,add_zero,zero_add,
   mul_one,map_add,map_mul,map_one,map_ofNat,evX]
 ring
theorem eval_F (t:R) (ht:6*t=1):evaluate t negFamily=scalar R (-(t^4))*F:=by
 simp only [negFamily,map_sub,map_mul,evX,ea t ht,eb t ht,scaleF t ht,map_neg,map_pow,F]
 ring
theorem eval_F_derivative (t:R) (ht:6*t=1) :
   evaluate t negFamily.derivative=scalar R (-(4*t^3))*F+scalar R (t^2)*Fa:=by
 rw [negFamily]
 simp only [derivative_sub,derivative_mul,derivative_X,map_sub,map_add,map_mul,map_one,map_pow,map_neg,map_ofNat,
   evX,ea t ht,eb t ht,derA,derB,scaleD,F,Fa]
 let u:=scalar R t
 have h:=hzA t ht
 have h2:36*u^2=1:=by linear_combination (6*u+1)*h
 linear_combination (u^2*(A*E y*B z+A*B y*E z+B y*B z -2160)+4)*h-11*h2
private lemma derivative_scale_diag (t:R) (ht:6*t=1):scale.derivative.eval₂ (Int.castRingHom R) t=11:=by
 change (Polynomial.eval₂RingHom (Int.castRingHom R) t) (scale.derivative)=11
 simp only [scale,derivative_mul,derivative_X,derivative_ofNat,derivative_one,mul_zero,zero_mul,add_zero,zero_add,mul_one,
   map_mul,map_add,map_ofNat,map_one,Polynomial.coe_eval₂RingHom,eval₂_X]
 linear_combination 4*ht
lemma moment_at (t:R) (ht:6*t=1) (m:ℕ) :
   (numerator m).eval₂ (Int.castRingHom R) t=(-t^4)^(m-1)*((F:Torus R)^(m-1)).coeff 0:=by
 rw [numerator_at,eval_F t ht,mul_pow,←map_pow,coeff_scal_mul]
private lemma tangent_at (t:R) (ht:6*t=1) (k:ℕ) :
   ((evaluate t negFamily)^k*evaluate t negFamily.derivative).coeff 0 =
     (-t^4)^k*(-(4*t^3)*((F:Torus R)^(k+1)).coeff 0+t^2*((F^k*Fa):Torus R).coeff 0):=by
 rw [eval_F t ht,eval_F_derivative t ht,mul_pow,←map_pow,mul_assoc,coeff_scal_mul,mul_add]
 have he (v:R) (x:Torus R):F^k*(scalar R v*x)=scalar R v*(F^k*x):=by ring
 rw [he,he,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_scal_mul,coeff_scal_mul,←pow_succ (F:Torus R) k]
theorem weighted_at (t:R) (ht:6*t=1) (k:ℕ) (hz:(k+2:R)=0) :
   45*((derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t+
       2*(scale*numerator (k+2)).eval₂ (Int.castRingHom R) t) =
     scale.eval₂ (Int.castRingHom R) t*t^2*(-t^4)^k*
       ((F^k*(22*F-45*Fa)):Torus R).coeff 0:=by
 have hS:=scale_at t ht
 have hn:(k+1:R)= -1:=by linear_combination hz
 have hw:((F^k*(22*F-45*Fa)):Torus R).coeff 0 =
     22*((F:Torus R)^(k+1)).coeff 0-45*((F^k*Fa):Torus R).coeff 0:=by
   rw [mul_sub]
   have ea (u:R) (v:Torus R):F^k*(scalar R u*v)=scalar R u*(F^k*v):=by ring
   rw [← map_ofNat (scalar R) 22,← map_ofNat (scalar R) 45,ea,ea]
   simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scal_mul,←pow_succ (F:Torus R) k]
 have hN:((evaluate t negFamily)^(k+1)).coeff 0=(-t^4)^(k+1)*((F:Torus R)^(k+1)).coeff 0:=by
   rw [eval_F t ht,mul_pow,←map_pow,coeff_scal_mul]
 rw [derivative_at,tangent_at t ht,derivative_scale_diag t ht,eval₂_mul,moment_at t ht,hw,hS,hn,
   show k+2-1=k+1 by omega,hN,pow_succ (-t^4) k]
 linear_combination ((-t^4)^k*((F:Torus R)^(k+1)).coeff 0*t^4*(-1350*t+2475))*ht
end
end A329105.DiagonalLaurent
end
section
namespace A329105.FixedToricSymmetries
open ToricSymmetries FiniteMomentEvaluation ToricGraphMoment DiagonalLaurent
open AddMonoidAlgebra
noncomputable section
variable {R:Type*} [CommRing R]
def flip (l m n:Bool):XYZ →+ XYZ where
 toFun e:=(if l then -e.1 else e.1,if m then -e.2.1 else e.2.1,if n then -e.2.2 else e.2.2)
 map_zero':=by cases l <;> cases m <;> cases n <;> simp
 map_add' a b:=by cases l <;> cases m <;> cases n <;> simp [Prod.ext_iff,add_comm]
private lemma flip_inj (l m n:Bool):Function.Injective (flip l m n):=by
 intro a b h
 cases l <;> cases m <;> cases n <;> simpa [flip,Prod.ext_iff] using h
def weight (m n:Bool):XYZ →+ ℤ:=(if m then yWeight else 0)+(if n then zWeight else 0)
def swap:XYZ →+ XYZ where
 toFun e:=(e.1,e.2.2,e.2.1)
 map_zero':=rfl
 map_add' _ _:=rfl
private lemma swap_inj:Function.Injective swap:=by
 intro a b h
 have h₁:=congrArg Prod.fst h
 have h₂:=congrArg (fun e:XYZ => e.2.2) h
 have h₃:=congrArg (fun e:XYZ => e.2.1) h
 exact Prod.ext h₁ (Prod.ext h₂ h₃)
private abbrev θ (u:Rˣ) (l m n:Bool):=transform (flip l m n) (weight m n) u
private abbrev τ (u:Rˣ):=transform swap 0 u
private lemma mono10 (e:XYZ):(single e (10:R):Torus R)=10*single e 1:=by
 rw [←map_ofNat (scalar R) 10]
 change single e (10:R)=single 0 10*single e 1
 rw [single_mul_single,zero_add,mul_one]
private lemma F_flip (u:Rˣ) (hu:(u:R)=10) (l m n:Bool):θ u l m n (F:Torus R)=F:=by
 have hi:(10:R)*(↑u⁻¹:R)=1:=by
   rw [←hu,←Units.val_mul,mul_inv_cancel,Units.val_one]
 have au (e:XYZ):(10:Torus R)*single e (↑u⁻¹:R)=single e 1:=by
   rw [←map_ofNat (scalar R) 10]
   change single 0 10*single e (↑u⁻¹:R)=single e 1
   rw [single_mul_single,zero_add,hi]
 cases l <;> cases m <;> cases n <;>
   simp [F_explicit,flip,weight,yWeight,zWeight,hu,map_ofNat,au,mono10] <;> ring
private lemma F_swap (u:Rˣ):τ u (F:Torus R)=F:=by
 simp [F_explicit,swap,map_ofNat]
 ring
def project (u:Rˣ) (a:Torus R):Torus R :=
 let b:=(PFCertificate.signs.map fun (l,m,n) => θ u l m n a).sum
 b+τ u b
theorem project_moment (u:Rˣ) (hu:(u:R)=10) (a:Torus R) (k:ℕ) :
   ((F^k*project u a):Torus R).coeff 0=16*((F^k*a):Torus R).coeff 0:=by
 have ha (l m n:Bool):((F^k*θ u l m n a):Torus R).coeff 0=((F^k*a):Torus R).coeff 0 :=
   ct_weighted _ (flip_inj l m n) _ _ _ a (F_flip u hu l m n) k
 have hs (b:Torus R):((F^k*τ u b):Torus R).coeff 0=((F^k*b):Torus R).coeff 0 :=
   ct_weighted _ swap_inj _ _ _ b (F_swap u) k
 have hm (xs:List (Bool×Bool×Bool)) :
     ((F^k*(xs.map fun (l,m,n) => θ u l m n a).sum):Torus R).coeff 0=xs.length*((F^k*a):Torus R).coeff 0:=by
   induction xs with
   | nil => simp
   | cons h xs ih =>
     rcases h with ⟨l,m,n⟩
     simp only [List.map_cons,List.sum_cons,mul_add,coeff_add,Finsupp.add_apply,ha,ih,List.length_cons,Nat.cast_succ]
     ring
 simp only [project,mul_add,coeff_add,Finsupp.add_apply,hs,hm]
 rw [show PFCertificate.signs.length=8 by decide]
 push_cast
 ring
def moment (k:ℕ):Torus R →ₗ[R] R where
 toFun a:=((F^k*a):Torus R).coeff 0
 map_add' a b:=by simp [mul_add,coeff_add,Finsupp.add_apply]
 map_smul' a b:=by
   change ((F^k*(a • b)):Torus R).coeff 0=a*((F^k*b):Torus R).coeff 0
   rw [mul_smul_comm]
   rfl
theorem cube_moment (u:Rˣ) (hu:(u:R)=10) (k:ℕ)
   (hr:∀ x y z:ℤ,0≤x → x≤1 → 0≤z → z≤y → y≤1 →
     ((F^k*single (x,y,z) 1):Torus R).coeff 0=0)
   (H:Torus R) (hH:∀ e,H.coeff e≠0 →
     e.1.natAbs≤1 ∧ e.2.1.natAbs≤1 ∧ e.2.2.natAbs≤1) :
   ((F^k*H):Torus R).coeff 0=0:=by
 have hm (e:XYZ) (he:H.coeff e≠0):moment (R:=R) k (single e 1)=0:=by
   obtain ⟨hx,hy,hz⟩:=hH e he
   let l:=decide (e.1<0)
   let m:=decide (e.2.1<0)
   let n:=decide (e.2.2<0)
   have ha (a:ℤ):(if decide (a<0) then -a else a)=(a.natAbs:ℤ):=by
     by_cases h:a<0 <;> simp [h,abs_of_neg,abs_of_nonneg,show ¬ a<0 → 0≤a by omega]
   have hf:flip l m n e=((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)):=by
     simp only [l,m,n,flip,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ha]
   have hflip:=ct_weighted _ (flip_inj l m n) _ u _ (single e (1:R)) (F_flip u hu l m n) k
   rw [transform_single,hf,one_mul] at hflip
   change _=moment (R:=R) k (single e 1) at hflip
   rw [← hflip]
   have hz':((F^k*single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) 1):Torus R).coeff 0=0:=by
     by_cases hb:e.2.2.natAbs≤e.2.1.natAbs
     · exact hr _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
     · let a:Torus R:=single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) 1
       have hs:=ct_weighted _ swap_inj _ u _ a (F_swap u) k
       change ((F^k*τ u a):Torus R).coeff 0=_ at hs
       rw [← hs]
       simpa [a,swap] using hr (↑e.1.natAbs) (↑e.2.2.natAbs) (↑e.2.1.natAbs)
         (by omega) (by omega) (by omega) (by omega) (by omega)
   have heq:(((F^k)*single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) (↑(u^(weight m n e)):R)):Torus R).coeff 0=0:=by
     have hs (a:R) (v:XYZ):(single v a:Torus R)=scalar R a*single v 1:=by
       change single v a=single 0 a*single v 1
       rw [single_mul_single,zero_add,mul_one]
     rw [hs,mul_left_comm,coeff_scal_mul,hz',mul_zero]
   exact heq
 change moment k H=0
 rw [← sum_coeff_single H,Finsupp.sum,map_sum]
 refine Finset.sum_eq_zero (fun e he => ?_)
 have he':=hm e (Finsupp.mem_support_iff.mp he)
 change ((F^k*single e (H.coeff e)):Torus R).coeff 0=0
 have hs:(single e (H.coeff e):Torus R)=scalar R (H.coeff e)*single e 1:=by
   change single e (H.coeff e)=single 0 (H.coeff e)*single e 1
   rw [single_mul_single,zero_add,mul_one]
 rw [hs,mul_left_comm,coeff_scal_mul]
 change moment (R:=R) k (single e 1)=0 at he'
 change H.coeff e*moment k (single e 1)=0
 rw [he',mul_zero]
end
end A329105.FixedToricSymmetries
end
section
namespace A329105.BiquadraticCertificate
open PackedLaurent.Form CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R:Type*) [CommRing R]:=AddMonoidAlgebra R Exp
abbrev evalF {R:Type*} [CommRing R] (f:PackedLaurent.Form):LF R :=
 AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R) (denotation f)
private lemma eval_form_scale {R:Type*} [CommRing R] (n:ℤ) (f:PackedLaurent.Form) :
   evalF (R:=R) (scale n f)=(n:LF R)*evalF f:=by
 have h:(single (0:Exp) n:Laurent Exp)=(n:Laurent Exp):=rfl
 simp only [evalF,scale,constant,denotation,map_mul,h,map_intCast]
structure Pair where
 re:PackedLaurent.Form
 im:PackedLaurent.Form
namespace Pair
def zero:Pair:=⟨constant 0,constant 0⟩
def add (a b:Pair):Pair:=⟨PackedLaurent.Form.add a.re b.re,PackedLaurent.Form.add a.im b.im⟩
def smul (n:ℤ) (a:Pair):Pair:=⟨scale n a.re,scale n a.im⟩
def mul (k:ℤ) (a b:Pair):Pair :=
 ⟨PackedLaurent.Form.add (.mul a.re b.re) (scale k (.mul a.im b.im)),
   PackedLaurent.Form.add (.mul a.re b.im) (.mul a.im b.re)⟩
variable {R:Type*} [CommRing R]
def eval (r:LF R) (p:Pair):LF R:=evalF p.re+r*evalF p.im
lemma eval_zero (r:LF R):eval r zero=0:=by
 simp only [evalF,eval,zero,constant,denotation,single_zero,map_zero,mul_zero,add_zero]
lemma eval_add (r:LF R) (a b:Pair):eval r (add a b)=eval r a+eval r b:=by
 simp only [evalF,eval,add,denotation,map_add]
 ring
lemma eval_smul (r:LF R) (n:ℤ) (a:Pair):eval r (smul n a)=(n:LF R)*eval r a:=by
 simp only [eval,smul,eval_form_scale]
 ring
lemma eval_mul (r:LF R) (n:ℤ) (hn:r^2=(n:LF R)) (a b:Pair):eval r (mul n a b)=eval r a*eval r b:=by
 simp only [mul,eval,eval_form_scale,evalF,denotation,map_add,map_mul]
 linear_combination -(evalF a.im*evalF b.im)*hn
end Pair
structure BiForm where
 re:Pair
 im:Pair
namespace BiForm
def zero:BiForm:=⟨Pair.zero,Pair.zero⟩
def atom (e:Exp) (a b c d:ℤ):BiForm:=⟨⟨.atom e a,.atom e b⟩,⟨.atom e c,.atom e d⟩⟩
def const (a b c d:ℤ):BiForm:=atom 0 a b c d
def add (a b:BiForm):BiForm:=⟨Pair.add a.re b.re,Pair.add a.im b.im⟩
def scale (n:ℤ) (a:BiForm):BiForm:=⟨Pair.smul n a.re,Pair.smul n a.im⟩
def sub (a b:BiForm):BiForm:=add a (scale (-1) b)
def mul (a b:BiForm):BiForm :=
 ⟨Pair.add (Pair.mul 3 a.re b.re) (Pair.smul 5 (Pair.mul 3 a.im b.im)),
   Pair.add (Pair.mul 3 a.re b.im) (Pair.mul 3 a.im b.re)⟩
def sum (xs:List BiForm):BiForm:=xs.foldr add zero
def mapForm (f:PackedLaurent.Form → PackedLaurent.Form) (a:BiForm):BiForm :=
 ⟨⟨f a.re.re,f a.re.im⟩,⟨f a.im.re,f a.im.im⟩⟩
def subst (f:Exp →+ Exp):=mapForm (PackedLaurent.Form.subst f)
def logDiff (f:Exp →+ ℤ):=mapForm (PackedLaurent.Form.logDiff f)
variable {R:Type*} [CommRing R]
def eval (r₃ r₅:LF R) (a:BiForm):LF R:=Pair.eval r₃ a.re+r₅*Pair.eval r₃ a.im
@[simp] theorem eval_zero (r₃ r₅:LF R):eval r₃ r₅ zero=0:=by simp [zero,eval,Pair.eval_zero]
@[simp] theorem eval_add (r₃ r₅:LF R) (a b:BiForm) :
   eval r₃ r₅ (add a b)=eval r₃ r₅ a+eval r₃ r₅ b:=by
 simp only [eval,add,Pair.eval_add]
 ring
@[simp] theorem eval_scale (r₃ r₅:LF R) (n:ℤ) (a:BiForm) :
   eval r₃ r₅ (scale n a)=(n:LF R)*eval r₃ r₅ a:=by
 simp only [eval,scale,Pair.eval_smul]
 ring
@[simp] theorem eval_sub (r₃ r₅:LF R) (a b:BiForm) :
   eval r₃ r₅ (sub a b)=eval r₃ r₅ a-eval r₃ r₅ b:=by
 simp [sub,sub_eq_add_neg]
@[simp] theorem eval_mul (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5) (a b:BiForm) :
   eval r₃ r₅ (mul a b)=eval r₃ r₅ a*eval r₃ r₅ b:=by
 have h3:r₃^2=((3:ℤ):LF R):=by simpa only [Int.cast_ofNat] using h₃
 simp only [mul,eval,Pair.eval_add,Pair.eval_smul,Pair.eval_mul r₃ 3 h3,Int.cast_ofNat]
 linear_combination -(Pair.eval r₃ a.im*Pair.eval r₃ b.im)*h₅
@[simp] theorem eval_sum (r₃ r₅:LF R) (xs:List BiForm) :
   eval r₃ r₅ (sum xs)=(xs.map (eval r₃ r₅)).sum:=by
 induction xs with
 | nil => simp [sum]
 | cons a xs ih =>
   change eval r₃ r₅ (add a (sum xs))=eval r₃ r₅ a+(xs.map (eval r₃ r₅)).sum
   rw [eval_add,ih]
def Checked (bits:ℕ) (f:PackedLaurent.Form):Prop :=
 radius f≤4 ∧ mass f<((2:ℤ)^bits).natAbs ∧ pack2 bits f=0
private lemma int_zero (bits:ℕ) (f:PackedLaurent.Form) (h:Checked bits f):denotation f=0:=by
 obtain ⟨hb,hm,hu⟩:=h
 rw [pack2_eq] at hu
 exact zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) f hb hm hu
theorem eval_zero_of_checked (r₃ r₅:LF R) (bits:ℕ) (a:BiForm)
   (h₀:Checked bits a.re.re) (h₁:Checked bits a.re.im)
   (h₂:Checked bits a.im.re) (h₃:Checked bits a.im.im):eval r₃ r₅ a=0:=by
 simp only [evalF,eval,Pair.eval,int_zero bits _ h₀,int_zero bits _ h₁,int_zero bits _ h₂,int_zero bits _ h₃,
   map_zero,mul_zero,add_zero]
end BiForm
end
end A329105.BiquadraticCertificate
end
section
namespace A329105.GraphPolynomialData
open BiquadraticCertificate BiquadraticCertificate.BiForm
noncomputable section
def h0 (flip:Bool):BiForm :=
 if flip then sum [
 atom (0,0,0,0) 35 15 (-15) (-11),
 atom (0,1,0,0) 34 15 (-12) (-9),
 atom (1,0,0,0) 10 (-30) 0 (-16),
 atom (1,1,0,0) 2 0 0 0
]
 else sum [
 atom (0,0,0,0) 35 (-15) 15 (-11),
 atom (0,1,0,0) 34 (-15) 12 (-9),
 atom (1,0,0,0) 10 30 0 (-16),
 atom (1,1,0,0) 2 0 0 0
]
def h1 (flip:Bool):BiForm :=
 if flip then sum [
 atom (0,0,0,0) 350 2250 150 1010,
 atom (0,0,1,0) (-2890) 2250 150 (-70),
 atom (0,0,2,0) 35 225 15 (-115),
 atom (0,1,0,0) 70 0 30 0,
 atom (0,1,1,0) (-200) (-90) 120 54,
 atom (0,1,2,0) (-47) 0 21 0,
 atom (1,0,0,0) 100 300 0 160,
 atom (1,0,1,0) 100 300 0 160,
 atom (1,0,2,0) 10 30 0 16,
 atom (1,1,0,0) 20 0 0 0,
 atom (1,1,1,0) 20 0 0 0,
 atom (1,1,2,0) 2 0 0 0
]
 else sum [
 atom (0,0,0,0) 350 (-2250) (-150) 1010,
 atom (0,0,1,0) (-2890) (-2250) (-150) (-70),
 atom (0,0,2,0) 35 (-225) (-15) (-115),
 atom (0,1,0,0) 70 0 (-30) 0,
 atom (0,1,1,0) (-200) 90 (-120) 54,
 atom (0,1,2,0) (-47) 0 (-21) 0,
 atom (1,0,0,0) 100 (-300) 0 160,
 atom (1,0,1,0) 100 (-300) 0 160,
 atom (1,0,2,0) 10 (-30) 0 16,
 atom (1,1,0,0) 20 0 0 0,
 atom (1,1,1,0) 20 0 0 0,
 atom (1,1,2,0) 2 0 0 0
]
def h2 (flip:Bool):BiForm :=
 if flip then sum [
 atom (0,0,0,0) 35 (-15) 15 (-7),
 atom (0,0,1,0) (-209) (-120) 93 54,
 atom (1,0,0,0) 10 0 0 (-2),
 atom (1,0,1,0) 2 0 0 0
]
 else sum [
 atom (0,0,0,0) 35 15 (-15) (-7),
 atom (0,0,1,0) (-209) 120 (-93) 54,
 atom (1,0,0,0) 10 0 0 (-2),
 atom (1,0,1,0) 2 0 0 0
]
def h3 (flip:Bool):BiForm :=
 if flip then sum [
 atom (0,0,0,0) 2700 900 900 540,
 atom (0,0,1,0) 540 0 180 0,
 atom (0,1,0,0) 810 (-150) 90 90,
 atom (0,1,1,0) 540 (-210) 0 18,
 atom (0,2,0,0) 0 (-30) 0 18,
 atom (0,2,1,0) 27 (-15) (-9) 9,
 atom (1,0,0,0) 16200 7200 7200 3240,
 atom (1,0,1,0) 3240 0 1440 0
]
 else sum [
 atom (0,0,0,0) 2700 (-900) (-900) 540,
 atom (0,0,1,0) 540 0 (-180) 0,
 atom (0,1,0,0) 810 150 (-90) 90,
 atom (0,1,1,0) 540 210 0 18,
 atom (0,2,0,0) 0 30 0 18,
 atom (0,2,1,0) 27 15 9 9,
 atom (1,0,0,0) 16200 (-7200) (-7200) 3240,
 atom (1,0,1,0) 3240 0 (-1440) 0
]
def affine:BiForm:=sum [
 atom (0,0,0,0) 100 0 0 0,
 atom (0,0,1,0) 100 0 0 0,
 atom (0,0,2,0) 10 0 0 0,
 atom (0,1,0,0) 100 0 0 0,
 atom (0,1,1,0) 100 0 0 0,
 atom (0,1,2,0) 10 0 0 0,
 atom (0,2,0,0) 10 0 0 0,
 atom (0,2,1,0) 10 0 0 0,
 atom (0,2,2,0) 1 0 0 0,
 atom (1,0,0,0) 700 0 0 0,
 atom (1,0,1,0) 700 0 0 0,
 atom (1,0,2,0) 70 0 0 0,
 atom (1,1,0,0) 700 0 0 0,
 atom (1,1,1,0) (-2540) 0 0 0,
 atom (1,1,2,0) 70 0 0 0,
 atom (1,2,0,0) 70 0 0 0,
 atom (1,2,1,0) 70 0 0 0,
 atom (1,2,2,0) 7 0 0 0,
 atom (2,0,0,0) 100 0 0 0,
 atom (2,0,1,0) 100 0 0 0,
 atom (2,0,2,0) 10 0 0 0,
 atom (2,1,0,0) 100 0 0 0,
 atom (2,1,1,0) 100 0 0 0,
 atom (2,1,2,0) 10 0 0 0,
 atom (2,2,0,0) 10 0 0 0,
 atom (2,2,1,0) 10 0 0 0,
 atom (2,2,2,0) 1 0 0 0
]
private def difference (flip:Bool):BiForm :=
 sub (add (mul (h0 flip) (h1 flip)) (mul (h2 flip) (h3 flip))) (scale 4 affine)
private def check0 (flip:Bool):Bool:=PackedLaurent.Form.pack2 48 (difference flip).re.re == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack0 (flip:Bool):check0 flip=true:=by cases flip <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked0 (flip:Bool):Checked 48 (difference flip).re.re:=by
 refine ⟨?_,?_,eq_of_beq (pack0 flip)⟩ <;> cases flip <;> decide +kernel
private def check1 (flip:Bool):Bool:=PackedLaurent.Form.pack2 48 (difference flip).re.im == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack1 (flip:Bool):check1 flip=true:=by cases flip <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked1 (flip:Bool):Checked 48 (difference flip).re.im:=by
 refine ⟨?_,?_,eq_of_beq (pack1 flip)⟩ <;> cases flip <;> decide +kernel
private def check2 (flip:Bool):Bool:=PackedLaurent.Form.pack2 48 (difference flip).im.re == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack2 (flip:Bool):check2 flip=true:=by cases flip <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked2 (flip:Bool):Checked 48 (difference flip).im.re:=by
 refine ⟨?_,?_,eq_of_beq (pack2 flip)⟩ <;> cases flip <;> decide +kernel
private def check3 (flip:Bool):Bool:=PackedLaurent.Form.pack2 48 (difference flip).im.im == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack3 (flip:Bool):check3 flip=true:=by cases flip <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked3 (flip:Bool):Checked 48 (difference flip).im.im:=by
 refine ⟨?_,?_,eq_of_beq (pack3 flip)⟩ <;> cases flip <;> decide +kernel
theorem decomposition {R:Type*} [CommRing R] (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5) (flip:Bool) :
   eval r₃ r₅ (h0 flip)*eval r₃ r₅ (h1 flip)+eval r₃ r₅ (h2 flip)*eval r₃ r₅ (h3 flip) =
     4*eval r₃ r₅ affine:=by
 have hz:=eval_zero_of_checked r₃ r₅ 48 (difference flip) (checked0 flip) (checked1 flip) (checked2 flip) (checked3 flip)
 simp only [difference,eval_sub,eval_add,eval_mul r₃ r₅ h₃ h₅,eval_scale,Int.cast_ofNat,sub_eq_zero] at hz
 exact hz
end
end A329105.GraphPolynomialData
end
section
namespace A329105.ConcreteGraphMoments
open BiquadraticCertificate BiquadraticCertificate.BiForm GraphPolynomialData
open ToricGraphMoment FiniteMomentEvaluation DiagonalLaurent AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
def exponent:Exp →+ XYZ where
 toFun e:=(e.1,e.2.1,e.2.2.1)
 map_zero':=rfl
 map_add' _ _:=rfl
abbrev dropParam (R:Type*) [CommRing R]:LF R →+* Torus R:=mapDomainRingHom R exponent
lemma drop_single {R:Type*} [CommRing R] (e:Exp) (c:R) :
   dropParam R (single e c)=single (exponent e) c:=by
 change mapDomain exponent (single e c)=_
 rw [mapDomain_single]
private def atom1 (e:Exp) (n:ℤ):=atom e n 0 0 0
private def shiftF:BiForm :=
 let a:=sum [atom1 (0,0,0,0) 1,atom1 (1,0,0,0) 7,atom1 (2,0,0,0) 1]
 let b:=sum [atom1 (0,0,0,0) 10,atom1 (0,1,0,0) 10,atom1 (0,2,0,0) 1]
 let c:=sum [atom1 (0,0,0,0) 10,atom1 (0,0,1,0) 10,atom1 (0,0,2,0) 1]
 sub (mul (mul a b) c) (atom1 (1,1,1,0) 3240)
private def δ:=sub affine shiftF
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem h0c:Checked 48 δ.re.re:=⟨by decide +kernel,by decide +kernel,by rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem h1c:Checked 48 δ.re.im:=⟨by decide +kernel,by decide +kernel,by rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem h2c:Checked 48 δ.im.re:=⟨by decide +kernel,by decide +kernel,by rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem h3c:Checked 48 δ.im.im:=⟨by decide +kernel,by decide +kernel,by rfl⟩
variable {R:Type*} [CommRing R]
private theorem atom_eval (r₃ r₅:LF R) (e:Exp) (n:ℤ) :
   eval r₃ r₅ (atom1 e n)=single e (n:R):=by
 change (mapRingHom Exp (Int.castRingHom R)) (single e n)+
   r₃*(mapRingHom Exp (Int.castRingHom R)) (single e 0)+
   r₅*((mapRingHom Exp (Int.castRingHom R)) (single e 0)+
     r₃*(mapRingHom Exp (Int.castRingHom R)) (single e 0))=single e (n:R)
 simp
abbrev graphPart (r₃ r₅:LF R) (h:BiForm):Torus R:=dropParam R (eval r₃ r₅ h)
theorem affine_eq (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5) :
   (inverseVolume:Torus R)*graphPart r₃ r₅ affine=F:=by
 have t:=eval_zero_of_checked r₃ r₅ 48 δ h0c h1c h2c h3c
 rw [δ,eval_sub,sub_eq_zero] at t
 rw [graphPart,t]
 simp only [shiftF,eval_sub,eval_mul r₃ r₅ h₃ h₅,eval_sum,List.map_cons,List.map_nil,List.sum_cons,
   List.sum_nil,add_zero,atom_eval,map_sub,map_mul,map_add,drop_single,exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
 let sx:Torus R:=single (-1,0,0) 1
 let sy:Torus R:=single (0,-1,0) 1
 let sz:Torus R:=single (0,0,-1) 1
 have vol:(inverseVolume:Torus R)=sx*sy*sz:=by
   simp only [sx,sy,sz,inverseVolume,single_mul_single,one_mul]
   rfl
 have monoNat (e:XYZ) (n:ℕ):(single e (n:R):Torus R)=(n:Torus R)*single e 1:=by
   rw [←map_natCast (scalar R) n]
   change single e (n:R)=single 0 (n:R)*single e 1
   rw [single_mul_single,zero_add,mul_one]
 have au:sx*(single (0,0,0) (1:R)+single (1,0,0) (7:R)+single (2,0,0) (1:R))=
     7+single (1,0,0) 1+single (-1,0,0) 1:=by
   simp only [sx,mul_add,single_mul_single,one_mul]
   norm_num [Prod.mk_add_mk]
   have he:(single (0,0,0) (7:R):Torus R)=7:=by change scalar R 7=7; exact map_ofNat _ _
   rw [he]
   ring
 have bu:sy*(single (0,0,0) (10:R)+single (0,1,0) (10:R)+single (0,2,0) (1:R))=
     10+single (0,1,0) 1+10*single (0,-1,0) 1:=by
   simp only [sy,mul_add,single_mul_single,one_mul]
   norm_num [Prod.mk_add_mk]
   have he:(single (0,0,0) (10:R):Torus R)=10:=by change scalar R 10=10; exact map_ofNat _ _
   rw [he,show (single (0,-1,0) (10:R):Torus R)=10*single (0,-1,0) 1 from monoNat _ 10]
   ring
 have cu:sz*(single (0,0,0) (10:R)+single (0,0,1) (10:R)+single (0,0,2) (1:R))=
     10+single (0,0,1) 1+10*single (0,0,-1) 1:=by
   simp only [sz,mul_add,single_mul_single,one_mul]
   norm_num [Prod.mk_add_mk]
   have he:(single (0,0,0) (10:R):Torus R)=10:=by change scalar R 10=10; exact map_ofNat _ _
   rw [he,show (single (0,0,-1) (10:R):Torus R)=10*single (0,0,-1) 1 from monoNat _ 10]
   ring
 have K:(inverseVolume:Torus R)*single (1,1,1) (3240:R)=3240:=by
   rw [inverseVolume,single_mul_single,one_mul]
   change scalar R 3240=3240
   exact map_ofNat _ _
 push_cast
 rw [F_explicit,mul_sub,K,vol,←au,←bu,←cu]
 ring
theorem graph_moment (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5) (flip:Bool) (k:ℕ)
   (hz:(k+2:R)=0) (h4:IsUnit (4:R)) :
   let a:=graphPart r₃ r₅ (h0 flip)
   let b:=graphPart r₃ r₅ (h1 flip)
   let c:=graphPart r₃ r₅ (h2 flip)
   let d:=graphPart r₃ r₅ (h3 flip)
   ((F^k*(inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d)):Torus R).coeff 0=0:=by
 dsimp only
 let a:=graphPart r₃ r₅ (h0 flip)
 let b:=graphPart r₃ r₅ (h1 flip)
 let c:=graphPart r₃ r₅ (h2 flip)
 let d:=graphPart r₃ r₅ (h3 flip)
 change ((F^k*(inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d)):Torus R).coeff 0=0
 have h:=congrArg (dropParam R) (decomposition r₃ r₅ h₃ h₅ flip)
 simp only [map_add,map_mul,map_ofNat] at h
 change a*b+c*d=4*graphPart r₃ r₅ affine at h
 have e:inverseVolume*(a*b+c*d)=4*(F:Torus R):=by rw [h,←mul_left_comm,affine_eq r₃ r₅ h₃ h₅]
 have hv:=graph_laurent_vanish a b c d k hz
 rw [e,mul_pow,mul_assoc (4^k:Torus R)] at hv
 rw [←map_ofNat (scalar R) 4,←map_pow,coeff_scal_mul] at hv
 exact (h4.pow k).mul_left_cancel (hv.trans (mul_zero _).symm)
end
end A329105.ConcreteGraphMoments
end
section
namespace A329105.CertificateTransfer
open BiquadraticCertificate GraphPolynomialData ConcreteGraphMoments
open FixedToricSymmetries (project project_moment cube_moment moment)
open ToricGraphMoment FiniteMomentEvaluation DiagonalLaurent AddMonoidAlgebra
noncomputable section
variable {R:Type*} [CommRing R]
inductive Column where
 | deriv (w:XYZ →+ ℤ) (e:XYZ)
 | graph (flip:Bool)
def graphNumerator (r₃ r₅:LF R) (flip:Bool):Torus R :=
 inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight)
   (graphPart r₃ r₅ (h0 flip)) (graphPart r₃ r₅ (h1 flip))
   (graphPart r₃ r₅ (h2 flip)) (graphPart r₃ r₅ (h3 flip))
def polynomial (r₃ r₅:LF R):Column → Torus R
 | .deriv w e => F*logDer w (single e 1)-single e 1*logDer w F
 | .graph flip => graphNumerator r₃ r₅ flip
def exactSpan (u:Rˣ) (r₃ r₅:LF R):Submodule R (Torus R) :=
 Submodule.span R (Set.range fun c => project u (polynomial r₃ r₅ c))
def hasseSpan (u:Rˣ) (r₃ r₅:LF R):Submodule R (Torus R) :=
 exactSpan u r₃ r₅ ⊔ Submodule.span R {project u F,project u Fa}
private theorem exact_le_ker (u:Rˣ) (hu:(u:R)=10) (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5)
   (k:ℕ) (hz:(k+2:R)=0) (h4:IsUnit (4:R)):exactSpan u r₃ r₅ ≤ (moment k).ker:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨c,rfl⟩
 change ((F^k*project u (polynomial r₃ r₅ c)):Torus R).coeff 0=0
 rw [project_moment u hu]
 cases c with
 | deriv w e => rw [polynomial,exact_vanish w F (single e 1) k hz,mul_zero]
 | graph b => rw [polynomial,graphNumerator,graph_moment r₃ r₅ h₃ h₅ b k hz h4,mul_zero]
def target:Torus R:=1322*F+4649400
def tangent:Torus R:=22*F-45*Fa
set_option maxHeartbeats 1500000 in
theorem ordinary_of_certificate (u:Rˣ) (hu:(u:R)=10) (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5)
   (h2:IsUnit (2:R)) (h3:IsUnit (3:R)) (k:ℕ) (hz:(k+2:R)=0)
   (hJ:moment (R:=R) k tangent=0)
   (hcert:project u ((9:R) • target-(968:R) • tangent) ∈ exactSpan u r₃ r₅):moment (R:=R) k target=0:=by
 have h4:IsUnit (4:R):=by convert h2.pow 2 using 1; ring
 have h16:IsUnit (16:R):=by convert h2.pow 4 using 1; ring
 have h9:IsUnit (9:R):=by convert h3.pow 2 using 1; ring
 have h:=(exact_le_ker u hu r₃ r₅ h₃ h₅ k hz h4) hcert
 change ((F^k*project u ((9:R) • target-(968:R) • tangent)):Torus R).coeff 0=0 at h
 rw [project_moment u hu] at h
 change 16*moment k ((9:R) • target-(968:R) • tangent)=0 at h
 simp only [map_sub,LinearMap.map_smul,smul_eq_mul,hJ,mul_zero,sub_zero] at h
 apply (h16.mul h9).mul_left_cancel
 rw [mul_zero,mul_assoc]
 exact h
set_option maxHeartbeats 1500000 in
theorem hasse_of_certificates (u:Rˣ) (hu:(u:R)=10) (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5)
   (h2:IsUnit (2:R)) (k:ℕ) (hz:(k+2:R)=0)
   (hF:moment (R:=R) k F=0) (hFa:moment (R:=R) k Fa=0)
   (hcert:∀ x y z:ℤ,0≤x → x≤1 → 0≤z → z≤y → y≤1 →
     project u (single (x,y,z) 1) ∈ hasseSpan u r₃ r₅)
   (H:Torus R) (hH:∀ e,H.coeff e≠0 → e.1.natAbs≤1 ∧ e.2.1.natAbs≤1 ∧ e.2.2.natAbs≤1) :
   moment k H=0:=by
 have h4:IsUnit (4:R):=by convert h2.pow 2 using 1; ring
 have h16:IsUnit (16:R):=by convert h2.pow 4 using 1; ring
 have hx:hasseSpan u r₃ r₅ ≤ (moment k).ker:=by
   apply sup_le (exact_le_ker u hu r₃ r₅ h₃ h₅ k hz h4)
   apply Submodule.span_le.mpr
   intro a ha
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
   rcases ha with rfl|rfl
   · change ((F^k*project u F):Torus R).coeff 0=0
     rw [project_moment u hu]
     change (16:R)*moment k F=0
     rw [hF,mul_zero]
   · change ((F^k*project u Fa):Torus R).coeff 0=0
     rw [project_moment u hu]
     change (16:R)*moment k Fa=0
     rw [hFa,mul_zero]
 apply cube_moment u hu k _ H hH
 intro x y z hx₁ hx₂ hz₁ hz₂ hy
 have hv:=hx (hcert x y z hx₁ hx₂ hz₁ hz₂ hy)
 change ((F^k*project u (single (x,y,z) 1)):Torus R).coeff 0=0 at hv
 rw [project_moment u hu] at hv
 apply h16.mul_left_cancel
 rw [mul_zero]
 exact hv
end
end A329105.CertificateTransfer
end
section
namespace A329105.ProjectedCertificate
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricSymmetries
open FixedToricSymmetries (project swap weight)
open CartierResidue (induction_single_add)
open FiniteMomentEvaluation ToricGraphMoment AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev Form:=PackedLaurent.Form
def extendExp (f:XYZ →+ XYZ):Exp →+ Exp where
 toFun e:=let xyz:=f (exponent e); (xyz.1,xyz.2.1,xyz.2.2,e.2.2.2)
 map_zero':=by
   change ((f (exponent 0)).1,(f (exponent 0)).2.1,(f (exponent 0)).2.2,(0:ℤ))=0
   rw [map_zero,map_zero]
   rfl
 map_add' a b:=by
   change ((f (exponent (a+b))).1,(f (exponent (a+b))).2.1,(f (exponent (a+b))).2.2,(a+b).2.2.2)=_
   rw [map_add,map_add]
   rfl
set_option maxHeartbeats 1200000 in
theorem drop_transform {R:Type*} [CommRing R] (α:XYZ →+ XYZ) (w:XYZ →+ ℤ) (u:Rˣ) (a:LF R) :
   dropParam R (transform (extendExp α) (w.comp exponent) u a)=transform α w u (dropParam R a):=by
 induction a using induction_single_add with
 | hs e c =>
   rw [transform_single,drop_single,drop_single,transform_single]
   rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
set_option maxHeartbeats 1200000 in
theorem transform_scalar {R:Type*} [CommRing R] (α:Exp →+ Exp) (w:Exp →+ ℤ) (u:Rˣ) (s:R) :
   transform α w u ((singleZeroRingHom:R →+* LF R) s)=singleZeroRingHom s:=by
 change transform α w u (single 0 s)=single 0 s
 rw [transform_single,map_zero,map_zero,zpow_zero,Units.val_one,mul_one]
abbrev Spec:=(XYZ →+ XYZ) × (XYZ →+ ℤ)
def masks:List Spec:=PFCertificate.signs.flatMap fun (l,m,n) =>
 [(FixedToricSymmetries.flip l m n,weight m n),(swap.comp (FixedToricSymmetries.flip l m n),weight m n)]
set_option maxHeartbeats 1200000 in
private lemma swap_transform {R:Type*} [CommRing R] (α:XYZ →+ XYZ) (w:XYZ →+ ℤ) (u:Rˣ) (a:Torus R) :
   transform (swap.comp α) w u a=transform swap 0 u (transform α w u a):=by
 induction a using induction_single_add with
 | hs e c => simp only [transform_single,AddMonoidHom.comp_apply,AddMonoidHom.zero_apply,zpow_zero,Units.val_one,mul_one]
 | ha a b ha hb => simp only [map_add,ha,hb]
set_option maxHeartbeats 1200000 in
theorem sum_masks {R:Type*} [CommRing R] (u:Rˣ) (a:Torus R) :
   (masks.map fun q => transform q.1 q.2 u a).sum=project u a:=by
 unfold masks project
 generalize PFCertificate.signs=xs
 induction xs with
 | nil => simp
 | cons t xs ih =>
   obtain ⟨l,m,n⟩:=t
   simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
     List.sum_append,add_zero,swap_transform,ih,map_add]
   abel
end
end A329105.ProjectedCertificate
end
section
namespace A329105.CertificateExpressions
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra DiagonalLaurent
open IntegralTransform (castForm)
open SparseLaurent (Exp)
open CartierResidue (induction_single_add logPolyOver_single logPolyOver_add)
open GraphPolynomialData (h0 h1 h2 h3 affine)
noncomputable section
abbrev Form:=PackedLaurent.Form
def inverseForm:BiForm:=atom (-1,-1,-1,0) 1 0 0 0
def FForm:BiForm:=mul inverseForm affine
private def mono (a b c n:ℤ):=atom (a,b,c,0) n 0 0 0
private def AForm:=sum [mono 0 0 0 7,mono 1 0 0 1,mono (-1) 0 0 1]
private def BForm (y:Bool):=if y then sum [mono 0 0 0 10,mono 0 1 0 1,mono 0 (-1) 0 10]
 else sum [mono 0 0 0 10,mono 0 0 1 1,mono 0 0 (-1) 10]
private def EForm (y:Bool):=if y then add (mono 0 0 0 1) (mono 0 (-1) 0 1)
 else add (mono 0 0 0 1) (mono 0 0 (-1) 1)
def FaForm:BiForm:=sub (sum [mul (BForm true) (BForm false),mul (mul AForm (EForm true)) (BForm false),
 mul (mul AForm (BForm true)) (EForm false)]) (mono 0 0 0 1764)
def ordinaryForm:BiForm:=sub (scale 9 (add (scale 1322 FForm) (mono 0 0 0 4649400)))
 (scale 968 (sub (scale 22 FForm) (scale 45 FaForm)))
def exactForm (w:XYZ →+ ℤ) (e:XYZ):BiForm :=
 let m:=atom (e.1,e.2.1,e.2.2,0) 1 0 0 0
 let w':=w.comp exponent
 sub (mul FForm (logDiff w' m)) (mul m (logDiff w' FForm))
private abbrev Vec:=BiForm×BiForm×BiForm
private def det (u v w:Vec):BiForm :=
 add (sub (mul u.1 (sub (mul v.2.1 w.2.2) (mul v.2.2 w.2.1)))
   (mul u.2.1 (sub (mul v.1 w.2.2) (mul v.2.2 w.1))))
   (mul u.2.2 (sub (mul v.1 w.2.1) (mul v.2.1 w.1)))
private def grad (f:BiForm):Vec :=
 (logDiff (xWeight.comp exponent) f,logDiff (yWeight.comp exponent) f,logDiff (zWeight.comp exponent) f)
def graphForm (b:Bool):BiForm :=
 let a:=h0 b
 let c:=h1 b
 let e:=h2 b
 let f:=h3 b
 let ga:=grad a
 let gc:=grad c
 let ge:=grad e
 let gf:=grad f
 mul (mul inverseForm inverseForm)
   (sub (add (sub (mul a (det gc ge gf)) (mul c (det ga ge gf))) (mul e (det ga gc gf))) (mul f (det ga gc ge)))
variable {R:Type*} [CommRing R]
private lemma log_single {G:Type*} [AddCommGroup G] (w:G →+ ℤ) (e:G) (a:R) :
   logDer w (single e a)=single e ((w e:R)*a):=logPolyOver_single w e a
private lemma cast_log (w:Exp →+ ℤ) (f:Form) :
   castForm R (PackedLaurent.Form.logDiff w f)=logDer w (castForm R f):=by
 induction f with
 | atom e a => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_atom,Int.cast_mul,log_single]
 | add a b ha hb => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,map_add,ha,hb]
 | mul a b ha hb =>
   simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,IntegralTransform.cast_mul,ha,hb,Derivation.leibniz,smul_eq_mul]
   ring
private lemma drop_log (w:XYZ →+ ℤ) (a:LF R) :
   dropParam R (logDer (w.comp exponent) a)=logDer w (dropParam R a):=by
 induction a using induction_single_add with
 | hs e c => rw [log_single,drop_single,drop_single,log_single]; rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
abbrev value (x y:R) (a:BiForm):Torus R:=graphPart (singleZeroRingHom x) (singleZeroRingHom y) a
private lemma root_sq (x:R) (n:ℕ) (h:x^2=(n:R)):((singleZeroRingHom:R →+* LF R) x)^2=(n:LF R):=by
 rw [← map_pow,h,map_natCast]
variable (x y:R)
@[simp] theorem value_atom (e:Exp) (n:ℤ):value x y (atom e n 0 0 0)=single (exponent e) (n:R):=by
 simp only [value,graphPart,eval,Pair.eval,atom,IntegralTransform.cast_atom,
   Int.cast_zero,single_zero,mul_zero,add_zero,drop_single]
@[simp] theorem value_add (a b:BiForm):value x y (add a b)=value x y a+value x y b:=by simp only [value,graphPart,eval_add,map_add]
@[simp] theorem value_sub (a b:BiForm):value x y (sub a b)=value x y a-value x y b:=by simp only [value,graphPart,eval_sub,map_sub]
@[simp] theorem value_mul (hx:x^2=3) (hy:y^2=5) (a b:BiForm):value x y (mul a b)=value x y a*value x y b:=by
 have h₃:((singleZeroRingHom:R →+* LF R) x)^2=3:=root_sq x 3 hx
 have h₅:((singleZeroRingHom:R →+* LF R) y)^2=5:=root_sq y 5 hy
 simp only [value,graphPart,eval_mul _ _ h₃ h₅,map_mul]
@[simp] theorem value_scale (n:ℤ) (a:BiForm):value x y (scale n a)=(n:Torus R)*value x y a:=by
 simp only [value,graphPart,eval_scale,map_mul,map_intCast]
@[simp] theorem value_sum (l:List BiForm):value x y (sum l)=(l.map (value x y)).sum:=by
 induction l with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons a l ih => change value x y (add a (sum l))=value x y a+(l.map (value x y)).sum; rw [value_add,ih]
@[simp] theorem value_log (w:XYZ →+ ℤ) (a:BiForm) :
   value x y (logDiff (w.comp exponent) a)=logDer w (value x y a):=by
 unfold value graphPart
 rw [← drop_log]
 have hs (r:R):logDer (w.comp exponent) ((singleZeroRingHom:R →+* LF R) r)=0:=by
   change logDer (w.comp exponent) (single 0 r)=0
   rw [log_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 apply congrArg (dropParam R)
 simp only [logDiff,mapForm,eval,Pair.eval,cast_log,map_add,
   Derivation.leibniz,smul_eq_mul,hs,mul_zero,add_zero]
private lemma vol_eval:value x y inverseForm=(inverseVolume:Torus R):=by
 rw [inverseForm,value_atom,Int.cast_one]
 rfl
@[simp] theorem F_eval (hx:x^2=3) (hy:y^2=5):value x y FForm=(F:Torus R):=by
 rw [FForm,value_mul x y hx hy,vol_eval]
 apply affine_eq
 · exact root_sq x 3 hx
 · exact root_sq y 5 hy
@[simp] theorem exact_eval (hx:x^2=3) (hy:y^2=5) (w:XYZ →+ ℤ) (e:XYZ) :
   value x y (exactForm w e)=CertificateTransfer.polynomial (singleZeroRingHom x) (singleZeroRingHom y) (.deriv w e):=by
 simp only [exactForm,value_sub,value_mul x y hx hy,F_eval x y hx hy,value_log,value_atom,
   Int.cast_one,CertificateTransfer.polynomial]
 rfl
@[simp] theorem graph_eval (hx:x^2=3) (hy:y^2=5) (b:Bool) :
   value x y (graphForm b)=CertificateTransfer.graphNumerator (singleZeroRingHom x) (singleZeroRingHom y) b:=by
 simp only [graphForm,det,grad,value_mul x y hx hy,value_add,value_sub,value_log,vol_eval,pow_two,
   CertificateTransfer.graphNumerator,GraphMoment.numerator,GraphMoment.det,GraphMoment.grad]
 rfl
private lemma single_nat (e:XYZ) (n:ℕ):(single e (n:R):Torus R)=(n:Torus R)*single e 1:=by
 rw [←map_natCast (scalar R) n]
 change single e (n:R)=single 0 (n:R)*single e 1
 rw [single_mul_single,zero_add,mul_one]
@[simp] theorem Fa_eval (hx:x^2=3) (hy:y^2=5):value x y FaForm=(Fa:Torus R):=by
 simp only [FaForm,BForm,AForm,EForm,if_true,Bool.false_eq_true,if_false,value_sum,value_add,value_sub,
   value_mul x y hx hy,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,value_atom,
   exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_ofNat,Int.cast_one]
 have he:(single (0,0,0) (1:R):Torus R)=1:=rfl
 simp only [←Nat.cast_ofNat (R:=R),single_nat,he,mul_one]
 push_cast
 simp only [←add_assoc]
 rfl
@[simp] theorem ordinary_eval (hx:x^2=3) (hy:y^2=5) :
   value x y ordinaryForm=(9:R) • CertificateTransfer.target-(968:R) • CertificateTransfer.tangent:=by
 simp only [ordinaryForm,value_sub,value_scale,value_add,F_eval x y hx hy,Fa_eval x y hx hy,mono,value_atom,
   exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_ofNat,CertificateTransfer.target,CertificateTransfer.tangent]
 rw [show (single (0,0,0) (4649400:R):Torus R)=4649400 by change scalar R 4649400=4649400; exact map_ofNat _ _]
 have he (n:ℕ) (Q:Torus R):(n:R) • Q=(n:Torus R)*Q:=by
   rw [←map_natCast (scalar R) n]
   ext e
   rw [coeff_scal_mul]
   rfl
 change (9:Torus R)*CertificateTransfer.target-968*CertificateTransfer.tangent=
   (9:R) • CertificateTransfer.target-(968:R) • CertificateTransfer.tangent
 rw [show (9:R) • CertificateTransfer.target=(9:Torus R)*CertificateTransfer.target from he 9 _,
   show (968:R) • CertificateTransfer.tangent=(968:Torus R)*CertificateTransfer.tangent from he 968 _]
end
end A329105.CertificateExpressions
end
section
namespace A329105.CertificateRows
abbrev ScalarRow:=ℕ × List (ℤ × ℤ × ℤ × ℤ)
def data:Fin 7 → ScalarRow
 | 0 => (480,[(-12229920,0,0,2474688),(307152,0,0,-95664),(21835680,0,0,-5648160),(669600,0,0,-148608),(0,0,0,0),(1665504,0,0,-429216),(0,0,0,0),(52,0,-7,0),(52,0,7,0)])
 | 1 => (20085408000,[(-12229920,0,0,2474688),(307152,0,0,-95664),(21835680,0,0,-5648160),(669600,0,0,-148608),(0,0,0,0),(1665504,0,0,-429216),(0,0,0,0),(52,0,-7,0),(52,0,7,0),(4511040,0,0,0),(-20908800,0,0,0)])
 | 2 => (573868800,[(-2384640,0,0,472128),(22032,0,0,-2544),(533280,0,0,-137760),(-280800,0,0,76032),(0,0,0,0),(-419616,0,0,108384),(0,0,0,0),(2,0,-5,0),(2,0,5,0),(1113600,0,0,0),(-2030400,0,0,0)])
 | 3 => (4017081600,[(-739493280,0,0,155170752),(14907888,0,0,-4129296),(936887520,0,0,-242319840),(-6631200,0,0,3103488),(0,0,0,0),(16685856,0,0,-4270944),(0,0,0,0),(2318,0,-875,0),(2318,0,875,0),(45154560,0,0,0),(-73699200,0,0,0)])
 | 4 => (40170816000,[(183159360,0,0,-38397504),(-2846016,0,0,659712),(-160491840,0,0,38297280),(11059200,0,0,-3174336),(0,0,0,0),(12869568,0,0,-3329472),(0,0,0,0),(-391,0,301,0),(-391,0,-301,0),(34510080,0,0,0),(-57369600,0,0,0)])
 | 5 => (1147737600,[(27617760,0,0,-6698688),(1124928,0,0,-581376),(137008320,0,0,-34991040),(20044800,0,0,-5182272),(0,0,0,0),(34940736,0,0,-9017664),(0,0,0,0),(283,0,215,0),(283,0,-215,0),(5251200,0,0,0),(-8337600,0,0,0)])
 | 6 => (8034163200,[(1942686720,0,0,-342356928),(-140657472,0,0,55400064),(-12834511680,0,0,3304311360),(-1189382400,0,0,300777408),(0,0,0,0),(-2209869504,0,0,570161856),(0,0,0,0),(-28457,0,-8869,0),(-28457,0,8869,0),(175292160,0,0,0),(-274147200,0,0,0)])
open A329105.BiquadraticCertificate.BiForm
def graphCoefficients (second:Bool):A329105.BiquadraticCertificate.BiForm :=
 if second then sum [
   atom (-1,-1,-1,0) (-59400000) (-46440000) 42120000 19080000,
   atom (-1,-1,0,0) (-1080000) (-11664000) 14904000 4060800,
   atom (-1,-1,1,0) 54453600 30132000 (-23004000) (-13629600),
   atom (-1,-1,2,0) 6091200 3477600 (-2721600) (-1553760),
   atom (-1,0,-1,0) (-196128000) (-55824000) 42192000 51609600,
   atom (-1,0,0,0) 552700800 (-3024000) 5817600 (-139017600),
   atom (-1,0,1,0) (-267278400) (-142459200) 110102400 69240960,
   atom (-1,0,2,0) 4730400 2565600 (-2008800) (-1208160),
   atom (-1,1,-1,0) (-84909600) (-41820000) 31946400 21996000,
   atom (-1,1,0,0) 233496000 142855200 (-110563200) (-59844960),
   atom (-1,1,1,0) 55924560 32806800 (-25517520) (-14409360),
   atom (-1,1,2,0) (-961200) (-576480) 441360 251136,
   atom (-1,2,-1,0) (-7084800) (-4113600) 3168000 1823040,
   atom (-1,2,0,0) (-8696160) (-5047200) 3886560 2242080,
   atom (-1,2,1,0) (-2306880) (-1339200) 1031040 597888,
   atom (-1,2,2,0) (-159840) (-92640) 71424 41472,
   atom (0,-1,-1,0) 595080000 (-279720000) 259848000 (-118440000),
   atom (0,-1,0,0) (-2207304000) 988848000 (-999864000) 446515200,
   atom (0,-1,1,0) 168458400 (-19116000) 19764000 (-38383200),
   atom (0,-1,2,0) (-302400) 885600 (-777600) 145440,
   atom (0,0,-1,0) 96984000 (-6504000) 47160000 9892800,
   atom (0,0,0,0) 73483200 (-61992000) 55627200 (-11707200),
   atom (0,0,1,0) 2916000 (-525600) 5882400 (-2656800),
   atom (0,0,2,0) 902880 722400 (-583200) (-220320),
   atom (0,1,-1,0) (-12765600) (-7620000) 4600800 3736800,
   atom (0,1,0,0) (-32400000) (-15948000) 12340800 8056800,
   atom (0,1,1,0) (-8054640) (-2854800) 3154320 1419120,
   atom (0,1,2,0) (-291600) (-160320) 121680 75168,
   atom (0,2,-1,0) (-1879200) (-1125600) 856800 491040,
   atom (0,2,0,0) (-2427840) (-1440000) 1091520 639360,
   atom (0,2,1,0) (-645840) (-386640) 290160 173232,
   atom (0,2,2,0) (-45792) (-26400) 20448 11808,
   atom (1,-1,-1,0) 86400000 (-38880000) 38880000 (-17280000),
   atom (1,-1,0,0) 85536000 (-38880000) 38880000 (-15897600),
   atom (1,-1,1,0) 5702400 (-3888000) 3888000 (-864000),
   atom (1,-1,2,0) (-345600) 0 0 86400,
   atom (1,0,-1,0) 15552000 (-7008000) 7200000 (-3052800),
   atom (1,0,0,0) 4449600 (-6912000) 2577600 (-2851200),
   atom (1,0,1,0) 950400 (-547200) 720000 (-138240),
   atom (1,0,2,0) (-112320) 16800 0 15840,
   atom (1,1,-1,0) (-302400) 192000 (-129600) 57600,
   atom (1,1,0,0) (-280800) 165600 (-79200) 38880,
   atom (1,1,1,0) (-86400) 50400 (-5760) 4320,
   atom (1,1,2,0) (-10800) 4560 720 (-1008),
   atom (1,2,-1,0) 21600 12000 (-7200) (-7200),
   atom (1,2,0,0) 4320 7200 (-1440) (-4320),
   atom (1,2,1,0) (-2160) 2160 720 (-1296),
   atom (1,2,2,0) (-432) 240 144 (-144)
 ] else sum [
   atom (-1,-1,-1,0) (-59400000) 46440000 (-42120000) 19080000,
   atom (-1,-1,0,0) (-1080000) 11664000 (-14904000) 4060800,
   atom (-1,-1,1,0) 54453600 (-30132000) 23004000 (-13629600),
   atom (-1,-1,2,0) 6091200 (-3477600) 2721600 (-1553760),
   atom (-1,0,-1,0) (-196128000) 55824000 (-42192000) 51609600,
   atom (-1,0,0,0) 552700800 3024000 (-5817600) (-139017600),
   atom (-1,0,1,0) (-267278400) 142459200 (-110102400) 69240960,
   atom (-1,0,2,0) 4730400 (-2565600) 2008800 (-1208160),
   atom (-1,1,-1,0) (-84909600) 41820000 (-31946400) 21996000,
   atom (-1,1,0,0) 233496000 (-142855200) 110563200 (-59844960),
   atom (-1,1,1,0) 55924560 (-32806800) 25517520 (-14409360),
   atom (-1,1,2,0) (-961200) 576480 (-441360) 251136,
   atom (-1,2,-1,0) (-7084800) 4113600 (-3168000) 1823040,
   atom (-1,2,0,0) (-8696160) 5047200 (-3886560) 2242080,
   atom (-1,2,1,0) (-2306880) 1339200 (-1031040) 597888,
   atom (-1,2,2,0) (-159840) 92640 (-71424) 41472,
   atom (0,-1,-1,0) 595080000 279720000 (-259848000) (-118440000),
   atom (0,-1,0,0) (-2207304000) (-988848000) 999864000 446515200,
   atom (0,-1,1,0) 168458400 19116000 (-19764000) (-38383200),
   atom (0,-1,2,0) (-302400) (-885600) 777600 145440,
   atom (0,0,-1,0) 96984000 6504000 (-47160000) 9892800,
   atom (0,0,0,0) 73483200 61992000 (-55627200) (-11707200),
   atom (0,0,1,0) 2916000 525600 (-5882400) (-2656800),
   atom (0,0,2,0) 902880 (-722400) 583200 (-220320),
   atom (0,1,-1,0) (-12765600) 7620000 (-4600800) 3736800,
   atom (0,1,0,0) (-32400000) 15948000 (-12340800) 8056800,
   atom (0,1,1,0) (-8054640) 2854800 (-3154320) 1419120,
   atom (0,1,2,0) (-291600) 160320 (-121680) 75168,
   atom (0,2,-1,0) (-1879200) 1125600 (-856800) 491040,
   atom (0,2,0,0) (-2427840) 1440000 (-1091520) 639360,
   atom (0,2,1,0) (-645840) 386640 (-290160) 173232,
   atom (0,2,2,0) (-45792) 26400 (-20448) 11808,
   atom (1,-1,-1,0) 86400000 38880000 (-38880000) (-17280000),
   atom (1,-1,0,0) 85536000 38880000 (-38880000) (-15897600),
   atom (1,-1,1,0) 5702400 3888000 (-3888000) (-864000),
   atom (1,-1,2,0) (-345600) 0 0 86400,
   atom (1,0,-1,0) 15552000 7008000 (-7200000) (-3052800),
   atom (1,0,0,0) 4449600 6912000 (-2577600) (-2851200),
   atom (1,0,1,0) 950400 547200 (-720000) (-138240),
   atom (1,0,2,0) (-112320) (-16800) 0 15840,
   atom (1,1,-1,0) (-302400) (-192000) 129600 57600,
   atom (1,1,0,0) (-280800) (-165600) 79200 38880,
   atom (1,1,1,0) (-86400) (-50400) 5760 4320,
   atom (1,1,2,0) (-10800) (-4560) (-720) (-1008),
   atom (1,2,-1,0) 21600 (-12000) 7200 (-7200),
   atom (1,2,0,0) 4320 (-7200) 1440 (-4320),
   atom (1,2,1,0) (-2160) (-2160) (-720) (-1296),
   atom (1,2,2,0) (-432) (-240) (-144) (-144)
 ]
end A329105.CertificateRows
end
section
namespace A329105.IntervalLaurentCheck
open PackedLaurent.Form BiquadraticCertificate BiquadraticCertificate.BiForm
open PackedLaurent (Form)
open SparseLaurent (Exp xExp yExp)
open AddMonoidAlgebra
open scoped Pointwise
noncomputable section
def lower (w:Exp →+ ℤ):Form → ℤ
 | .atom e _ => w e
 | .add a b => min (lower w a) (lower w b)
 | .mul a b => lower w a+lower w b
def upper (w:Exp →+ ℤ):Form → ℤ
 | .atom e _ => w e
 | .add a b => max (upper w a) (upper w b)
 | .mul a b => upper w a+upper w b
private theorem support_interval (w:Exp →+ ℤ) (f:Form) (e:Exp) (h:e∈(denotation f).coeff.support) :
   lower w f≤w e ∧ w e≤upper w f:=by
 classical
 induction f generalizing e with
 | atom a n =>
   have he:=Finset.mem_singleton.mp (Finsupp.support_single_subset h)
   subst e
   exact ⟨le_rfl,le_rfl⟩
 | add a b ha hb =>
   change e∈((denotation a).coeff+(denotation b).coeff).support at h
   rcases Finset.mem_union.mp (Finsupp.support_add h) with hs|hs
   · exact ⟨(min_le_left ..).trans (ha _ hs).1,(ha _ hs).2.trans (le_max_left ..)⟩
   · exact ⟨(min_le_right ..).trans (hb _ hs).1,(hb _ hs).2.trans (le_max_right ..)⟩
 | mul a b ha hb =>
   have hs:=support_coeff_mul_subset (denotation a) (denotation b) h
   obtain ⟨s,hs',t,ht,rfl⟩:=Finset.mem_add.1 hs
   rw [map_add]
   exact ⟨add_le_add (ha _ hs').1 (hb _ ht).1,add_le_add (ha _ hs').2 (hb _ ht).2⟩
def Inside (f:Form):Prop :=
 -4≤lower xExp f ∧ upper xExp f≤4 ∧ -4≤lower yExp f ∧ upper yExp f≤4 ∧ -4≤lower zExp f ∧ upper zExp f≤4
instance (f:Form):Decidable (Inside f):=by unfold Inside; infer_instance
private theorem in_box (f:Form) (hf:Inside f):↑(denotation f).coeff.support ⊆ box 4:=by
 intro e he
 obtain ⟨hlx,hux,hly,huy,hlz,huz⟩:=hf
 obtain ⟨lx,ux⟩:=support_interval xExp f e he
 obtain ⟨ly,uy⟩:=support_interval yExp f e he
 obtain ⟨lz,uz⟩:=support_interval zExp f e he
 change lower xExp f≤e.1 at lx
 change e.1≤upper xExp f at ux
 change lower yExp f≤e.2.1 at ly
 change e.2.1≤upper yExp f at uy
 change lower zExp f≤e.2.2.1 at lz
 change e.2.2.1≤upper zExp f at uz
 change e.1.natAbs≤4 ∧ e.2.1.natAbs≤4 ∧ e.2.2.1.natAbs≤4
 omega
def Checked (bits:ℕ) (f:Form):Prop:=Inside f ∧ mass f < ((2:ℤ)^bits).natAbs ∧ pack2 bits f=0
def check (bits:ℕ) (f:Form):Bool :=
 decide (Inside f) && decide (mass f < ((2:ℤ)^bits).natAbs) && ((pack2WithLowest bits f).2 == 0)
theorem checked_of_check (bits:ℕ) (f:Form) (h:check bits f=true):Checked bits f:=by
 simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,pack2WithLowest_correct] at h
 exact ⟨h.1.1,h.1.2,h.2⟩
private theorem int_zero (bits:ℕ) (f:Form) (h:Checked bits f):denotation f=0:=by
 obtain ⟨hi,hm,hz⟩:=h
 rw [pack2_eq] at hz
 exact zero_of_pack_zero_inBox _ (pow_ne_zero _ (by norm_num)) f (in_box f hi) hm hz
theorem eval_zero {R:Type*} [CommRing R] (r₃ r₅:LF R) (bits:ℕ) (a:BiForm)
   (h₀:Checked bits a.re.re) (h₁:Checked bits a.re.im)
   (h₂:Checked bits a.im.re) (h₃:Checked bits a.im.im):eval r₃ r₅ a=0:=by
 simp only [eval,Pair.eval,evalF,int_zero bits _ h₀,int_zero bits _ h₁,int_zero bits _ h₂,int_zero bits _ h₃,
   map_zero,mul_zero,add_zero]
end
end A329105.IntervalLaurentCheck
end
section
namespace A329105.CompactLaurent
open PackedLaurent (Form)
open PackedLaurent.Form AddMonoidAlgebra
noncomputable section
private def addOpt:Form → Form → Form
 | .atom e a, .atom t b => if a=0 then .atom t b else if b=0 then .atom e a else
     if e=t then .atom e (a+b) else .add (.atom e a) (.atom t b)
 | .atom e a,b => if a=0 then b else .add (.atom e a) b
 | a, .atom e b => if b=0 then a else .add a (.atom e b)
 | a,b => .add a b
private def mulOpt:Form → Form → Form
 | .atom e a, .atom t b => .atom (e+t) (a*b)
 | .atom e a,b => if a=0 then .atom e 0 else .mul (.atom e a) b
 | a, .atom e b => if b=0 then .atom e 0 else .mul a (.atom e b)
 | a,b => .mul a b
private lemma add_correct (a b:Form):denotation (addOpt a b)=denotation a+denotation b:=by
 cases a <;> cases b <;> simp only [addOpt]
 all_goals try (split_ifs with h₁ h₂ h₃ <;> simp_all [denotation,single_add])
 all_goals rfl
private lemma mul_correct (a b:Form):denotation (mulOpt a b)=denotation a*denotation b:=by
 cases a <;> cases b <;> simp only [mulOpt]
 all_goals try (split_ifs with h₁ <;> simp_all [denotation,single_mul_single])
 all_goals simp only [denotation,single_mul_single]
def compact:Form → Form
 | .atom e n => if n=0 then .atom 0 0 else .atom e n
 | .add a b => addOpt (compact a) (compact b)
 | .mul a b => mulOpt (compact a) (compact b)
@[simp] theorem compact_correct (f:Form):denotation (compact f)=denotation f:=by
 induction f with
 | atom e n => by_cases hn:n=0 <;> simp [compact,denotation,hn]
 | add a b ha hb => rw [compact,add_correct,ha,hb,denotation]
 | mul a b ha hb => rw [compact,mul_correct,ha,hb,denotation]
end
end A329105.CompactLaurent
end
section
namespace A329105.RowCheck
open BiquadraticCertificate.BiForm CertificateExpressions ProjectedCertificate
open IntervalLaurentCheck
open ToricGraphMoment
noncomputable section
def tags:List ((XYZ →+ ℤ) × XYZ) :=
 [(yWeight,(0,1,0)),(yWeight,(0,1,1)),(xWeight,(1,0,0)),(xWeight,(1,1,0)),
   (yWeight,(1,1,0)),(xWeight,(1,1,1)),(yWeight,(1,1,1))]
def representatives:List XYZ:=[(0,0,0),(0,1,0),(0,1,1),(1,0,0),(1,1,0),(1,1,1)]
def inputs (i:Fin 7):BiquadraticCertificate.BiForm :=
 if i=0 then ordinaryForm else
   let e:=representatives[i.val-1]?.getD 0
   atom (e.1,e.2.1,e.2.2,0) 1 0 0 0
def exactColumns:List BiquadraticCertificate.BiForm :=
 (tags.map fun (w,e) => exactForm w e) ++ [CertificateRows.graphCoefficients false,CertificateRows.graphCoefficients true]
def columns (i:Fin 7):List BiquadraticCertificate.BiForm :=
 if i=0 then exactColumns else exactColumns ++ [FForm,FaForm]
abbrev compactComponent:=CompactLaurent.compact
def graphDiff (b:Bool):BiquadraticCertificate.BiForm:=sub (graphForm b) (CertificateRows.graphCoefficients b)
def certified (f:BiquadraticCertificate.BiForm):Bool :=
 check 96 (compactComponent f.re.re) && check 96 (compactComponent f.re.im) &&
   check 96 (compactComponent f.im.re) && check 96 (compactComponent f.im.im)
theorem value_zero_of_certified {R:Type*} [CommRing R] (x y:R) (f:BiquadraticCertificate.BiForm)
   (h:certified f=true):value x y f=0:=by
 simp only [certified,Bool.and_eq_true] at h
 have hz:=eval_zero (AddMonoidAlgebra.singleZeroRingHom x) (AddMonoidAlgebra.singleZeroRingHom y) 96 (mapForm compactComponent f)
   (checked_of_check _ _ h.1.1.1) (checked_of_check _ _ h.1.1.2) (checked_of_check _ _ h.1.2) (checked_of_check _ _ h.2)
 simp only [mapForm,eval,BiquadraticCertificate.Pair.eval,BiquadraticCertificate.evalF,
   compactComponent,CompactLaurent.compact_correct] at hz
 change ConcreteGraphMoments.dropParam R _=0
 rw [← map_zero (ConcreteGraphMoments.dropParam R), ← hz]
 rfl
end
end A329105.RowCheck
end
section
namespace A329105.SparseCheck
open PackedLaurent (Form)
open PackedLaurent.Form (denotation)
open SparseLaurent AddMonoidAlgebra
noncomputable section
private theorem eval_shift (t:Term) (xs:Data) :
   eval (xs.map (mulTerm t))=single t.1 t.2*eval xs:=by
 induction xs with
 | nil => simp
 | cons _ xs ih => simp [mulTerm,single_mul_single,mul_add,ih]
private def convolution (a b:Data):Data :=
 a.foldr (fun t rest => merge (b.map (mulTerm t)) rest) []
private theorem eval_convolution (a b:Data):eval (convolution a b)=eval a*eval b:=by
 induction a with
 | nil => simp [convolution]
 | cons t ts ih =>
   change eval (merge (b.map (mulTerm t)) (convolution ts b))=_
   rw [eval_merge,eval_shift,eval_cons,ih,add_mul]
def collect:Form → Data
 | .atom e a => if a=0 then [] else [(e,a)]
 | .add a b => merge (collect a) (collect b)
 | .mul a b => convolution (collect a) (collect b)
@[simp] theorem eval_collect (f:Form):eval (collect f)=denotation f:=by
 induction f with
 | atom e a => by_cases h:a=0 <;> simp [collect,denotation,h]
 | add a b ha hb => rw [collect,eval_merge,ha,hb,denotation]
 | mul a b ha hb => rw [collect,eval_convolution,ha,hb,denotation]
def asForm (xs:Data):Form:=xs.foldr (fun t rest => .add (.atom t.1 t.2) rest) (.atom 0 0)
@[simp] theorem denote_asForm (xs:Data):denotation (asForm xs)=eval xs:=by
 induction xs with
 | nil => simp [asForm,denotation]
 | cons a xs ih =>
   change AddMonoidAlgebra.single a.1 a.2+denotation (asForm xs)=_
   rw [ih,eval_cons]
end
end A329105.SparseCheck
end
section
namespace A329105.TightProjection
open ProjectedCertificate ToricSymmetries ConcreteGraphMoments
open AddMonoidAlgebra BiquadraticCertificate BiquadraticCertificate.BiForm
open FiniteMomentEvaluation
open SparseLaurent (Exp Term Data)
noncomputable section
abbrev bound:ℕ:=2
def shifted (q:Spec) (xs:Data):Data :=
 xs.map fun (e,c) => (extendExp q.1 e,(10:ℤ)^((bound:ℤ)+q.2 (exponent e)).toNat*c)
def fits (q:Spec) (xs:Data):Bool:=xs.all fun t => decide (-(bound:ℤ)≤q.2 (exponent t.1))
def fitsForm (f:Form):Bool:=masks.all fun q => fits q (SparseCheck.collect f)
def normalized (f:Form):Form :=
 let a:=SparseCheck.collect f
 SparseCheck.asForm (SparseLaurent.sum (masks.map fun q => shifted q a))
def projectTight (f:BiForm):BiForm:=mapForm normalized f
def fitsBi (f:BiForm):Bool:=fitsForm f.re.re && fitsForm f.re.im && fitsForm f.im.re && fitsForm f.im.im
variable {R:Type*} [CommRing R]
private abbrev castData (R:Type*) [CommRing R] (xs:Data):LF R :=
 mapRingHom _ (Int.castRingHom R) (SparseLaurent.eval xs)
private theorem coeff_scale (u:Rˣ) (hu:(u:R)=10) (k:ℤ) (hk:-(bound:ℤ)≤k) :
   (10:R)^((bound:ℤ)+k).toNat=(10:R)^bound*(↑(u^k):R):=by
 have he:(((bound:ℤ)+k).toNat:ℤ)=(bound:ℤ)+k:=Int.toNat_of_nonneg (by omega)
 have huv (m:ℕ):((u^m:Rˣ):R)=(10:R)^m:=by
   change Units.coeHom R (u^m)=(10:R)^m
   rw [map_pow]
   change (u:R)^m=10^m
   rw [hu]
 calc
   _=↑(u^((bound:ℤ)+k).toNat):=(huv _).symm
   _=_:=by rw [← zpow_natCast,he,zpow_add,Units.val_mul,zpow_natCast,huv]
private theorem shifted_correct (u:Rˣ) (hu:(u:R)=10) (q:Spec) (xs:Data) (hf:fits q xs=true) :
   castData R (shifted q xs)=(10:LF R)^bound*transform (extendExp q.1) (q.2.comp exponent) u (castData R xs):=by
 induction xs with
 | nil => simp [shifted,castData]
 | cons t xs ih =>
   obtain ⟨e,c⟩:=t
   have hb:=List.all_eq_true.mp hf (e,c) (by simp)
   have hp:-(bound:ℤ)≤q.2 (exponent e):=of_decide_eq_true hb
   have htail:fits q xs=true:=by
     apply List.all_eq_true.mpr
     intro t ht
     exact List.all_eq_true.mp hf t (by simp [ht])
   change castData R ((extendExp q.1 e,(10:ℤ)^((bound:ℤ)+q.2 (exponent e)).toNat*c)::shifted q xs)=_
   simp only [castData,SparseLaurent.eval_cons,map_add,mapRingHom_single,transform_single,AddMonoidHom.comp_apply,
     Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_add]
   rw [show (mapRingHom _ (Int.castRingHom R)) (SparseLaurent.eval (shifted q xs))=_ from ih htail]
   rw [←map_ofNat (singleZeroRingHom:R →+* LF R) 10,←map_pow]
   change single (extendExp q.1 e) ((10:R)^((bound:ℤ)+q.2 (exponent e)).toNat*(c:R))+_=
     single 0 ((10:R)^bound)*single (extendExp q.1 e) ((c:R)*↑(u^(q.2 (exponent e))))+_
   rw [single_mul_single,zero_add,coeff_scale u hu _ hp]
   congr 2
   ring
private theorem transfer_one (u:Rˣ) (hu:(u:R)=10) (f:Form) (hf:fitsForm f=true) :
   evalF (R:=R) (normalized f)=(10:LF R)^bound*
     ((masks.map fun q => transform (extendExp q.1) (q.2.comp exponent) u (evalF f)).sum):=by
 let ds:=SparseCheck.collect f
 let target (q:Spec):=transform (extendExp q.1) (q.2.comp exponent) u (evalF (R:=R) f)
 have he (q:Spec) (hq:q∈masks):castData R (shifted q ds)=(10:LF R)^bound*target q:=by
   have h:=shifted_correct u hu q ds (List.all_eq_true.mp hf q hq)
   simpa only [ds,castData,evalF,SparseCheck.eval_collect] using h
 let ρ:LF ℤ →+* LF R:=mapRingHom _ (Int.castRingHom R)
 have hsum (xs:List (LF ℤ)):ρ xs.sum=(xs.map ρ).sum:=by
   induction xs with
   | nil => simp only [List.sum_nil,List.map_nil,map_zero]
   | cons h xs ih => rw [List.sum_cons,List.map_cons,List.sum_cons,map_add,ih]
 change ρ (PackedLaurent.Form.denotation (normalized f))=_
 simp only [normalized,SparseCheck.denote_asForm,SparseLaurent.eval_sum,hsum,List.map_map]
 change (masks.map (fun q => castData R (shifted q ds))).sum=(10:LF R)^bound*(masks.map target).sum
 rw [List.map_congr_left he]
 let K:LF R:=(10:LF R)^bound
 change (masks.map fun q => K*target q).sum=K*(masks.map target).sum
 generalize masks=xs
 induction xs <;> simp [mul_add, *]
theorem projectTight_correct (u:Rˣ) (hu:(u:R)=10) (x y:R) (f:BiForm) (hf:fitsBi f=true) :
   graphPart (singleZeroRingHom x) (singleZeroRingHom y) (projectTight f) =
     (10:Torus R)^bound*FixedToricSymmetries.project u (graphPart (singleZeroRingHom x) (singleZeroRingHom y) f):=by
 simp only [fitsBi,Bool.and_eq_true] at hf
 have h₀:=transfer_one u hu f.re.re hf.1.1.1
 have h₁:=transfer_one u hu f.re.im hf.1.1.2
 have h₂:=transfer_one u hu f.im.re hf.1.2
 have h₃:=transfer_one u hu f.im.im hf.2
 let s:R →+* LF R:=singleZeroRingHom
 let ρ:=dropParam R
 let T (q:Spec):=transform (extendExp q.1) (q.2.comp exponent) u
 let K:LF R:=(10:LF R)^bound
 have hl (xs:List Spec) :
     K*(xs.map fun q => T q (evalF f.re.re)).sum+s x*(K*(xs.map fun q => T q (evalF f.re.im)).sum)+
     s y*(K*(xs.map fun q => T q (evalF f.im.re)).sum+s x*(K*(xs.map fun q => T q (evalF f.im.im)).sum)) =
     K*(xs.map fun q => T q (eval (s x) (s y) f)).sum:=by
   induction xs with
   | nil => simp
   | cons q qs ih =>
     simp only [List.map_cons,List.sum_cons,eval,Pair.eval,map_add,map_mul,T,s,transform_scalar] at ih ⊢
     linear_combination ih
 have hs (xs:List (LF R)):ρ xs.sum=(xs.map ρ).sum:=by
   induction xs with
   | nil => simp only [List.sum_nil,List.map_nil,map_zero]
   | cons h xs ih => rw [List.sum_cons,List.map_cons,List.sum_cons,map_add,ih]
 change ρ (eval (s x) (s y) (projectTight f))=_
 simp only [projectTight,mapForm,eval,Pair.eval,h₀,h₁,h₂,h₃]
 rw [hl,map_mul,hs,List.map_map]
 have he (q:Spec) (_:q∈masks):ρ (T q (eval (s x) (s y) f))=
     transform q.1 q.2 u (ρ (eval (s x) (s y) f)):=drop_transform q.1 q.2 u _
 change ρ K*(masks.map (fun q => ρ (T q (eval (s x) (s y) f)))).sum=_
 rw [List.map_congr_left he,sum_masks]
 simp only [ρ,K,map_pow,map_ofNat]
 rfl
end
end A329105.TightProjection
end
section
namespace A329105.MaterializedProjections
open BiquadraticCertificate BiquadraticCertificate.BiForm ToricGraphMoment
def expand (ts:List (XYZ × ℤ × ℤ × ℤ × ℤ)):BiForm :=
 sum (ts.flatMap fun ((x,y,z),a,b,c,d) =>
   let es:=(PFCertificate.signs.flatMap fun (l,m,n) =>
     let i:=if l then -x else x
     let j:=if m then -y else y
     let k:=if n then -z else z
     [(i,j,k),(i,k,j)]).eraseDups
   es.map fun (i,j,k) =>
     let t:=(10:ℤ)^((-j).toNat+(-k).toNat)
     atom (i,j,k,0) (t*a) (t*b) (t*c) (t*d))
def projectedInput:Fin 7 → BiForm
 | 0 => expand [
   ((0,0,0),(-1071872000,0,0,0)),
   ((0,1,0),(376192000,0,0,0)),
   ((0,1,1),(13225600,0,0,0)),
   ((1,0,0),(-109760000,0,0,0)),
   ((1,1,0),(-45824000,0,0,0)),
   ((1,1,1),(-8067200,0,0,0))
 ]
 | 1 => expand [
   ((0,0,0),(1600,0,0,0))
 ]
 | 2 => expand [
   ((0,1,0),(400,0,0,0))
 ]
 | 3 => expand [
   ((0,1,1),(400,0,0,0))
 ]
 | 4 => expand [
   ((1,0,0),(800,0,0,0))
 ]
 | 5 => expand [
   ((1,1,0),(200,0,0,0))
 ]
 | 6 => expand [
   ((1,1,1),(200,0,0,0))
 ]
def projectedColumn:Fin 11 → BiForm
 | 0 => expand [
   ((0,0,0),(2240000,0,0,0)),
   ((0,1,0),(-904000,0,0,0)),
   ((0,1,1),(56000,0,0,0)),
   ((1,0,0),(320000,0,0,0)),
   ((1,1,0),(56000,0,0,0)),
   ((1,1,1),(8000,0,0,0))
 ]
 | 1 => expand [
   ((0,0,0),(2240000,0,0,0)),
   ((0,1,0),(840000,0,0,0)),
   ((0,1,1),(-1016000,0,0,0)),
   ((0,2,0),(56000,0,0,0)),
   ((0,2,1),(14000,0,0,0)),
   ((1,0,0),(320000,0,0,0)),
   ((1,1,0),(120000,0,0,0)),
   ((1,1,1),(40000,0,0,0)),
   ((1,2,0),(8000,0,0,0)),
   ((1,2,1),(2000,0,0,0))
 ]
 | 2 => expand [
   ((0,0,0),(320000,0,0,0)),
   ((0,1,0),(32000,0,0,0)),
   ((0,1,1),(3200,0,0,0)),
   ((1,0,0),(-2032000,0,0,0)),
   ((1,1,0),(56000,0,0,0)),
   ((1,1,1),(5600,0,0,0))
 ]
 | 3 => expand [
   ((0,0,0),(320000,0,0,0)),
   ((0,1,0),(96000,0,0,0)),
   ((0,1,1),(16000,0,0,0)),
   ((0,2,0),(8000,0,0,0)),
   ((0,2,1),(800,0,0,0)),
   ((1,0,0),(560000,0,0,0)),
   ((1,1,0),(-480000,0,0,0)),
   ((1,1,1),(28000,0,0,0)),
   ((1,2,0),(14000,0,0,0)),
   ((1,2,1),(1400,0,0,0))
 ]
 | 4 => expand [
   ((0,0,0),(320000,0,0,0)),
   ((0,1,0),(56000,0,0,0)),
   ((0,1,1),(8000,0,0,0)),
   ((1,0,0),(1120000,0,0,0)),
   ((1,1,0),(-452000,0,0,0)),
   ((1,1,1),(28000,0,0,0)),
   ((2,0,0),(160000,0,0,0)),
   ((2,1,0),(28000,0,0,0)),
   ((2,1,1),(4000,0,0,0))
 ]
 | 5 => expand [
   ((0,0,0),(320000,0,0,0)),
   ((0,1,0),(160000,0,0,0)),
   ((0,1,1),(80000,0,0,0)),
   ((0,2,0),(16000,0,0,0)),
   ((0,2,1),(8000,0,0,0)),
   ((0,2,2),(800,0,0,0)),
   ((1,0,0),(560000,0,0,0)),
   ((1,1,0),(280000,0,0,0)),
   ((1,1,1),(-508000,0,0,0)),
   ((1,2,0),(28000,0,0,0)),
   ((1,2,1),(14000,0,0,0)),
   ((1,2,2),(1400,0,0,0))
 ]
 | 6 => expand [
   ((0,0,0),(320000,0,0,0)),
   ((0,1,0),(120000,0,0,0)),
   ((0,1,1),(40000,0,0,0)),
   ((0,2,0),(8000,0,0,0)),
   ((0,2,1),(2000,0,0,0)),
   ((1,0,0),(1120000,0,0,0)),
   ((1,1,0),(420000,0,0,0)),
   ((1,1,1),(-508000,0,0,0)),
   ((1,2,0),(28000,0,0,0)),
   ((1,2,1),(7000,0,0,0)),
   ((2,0,0),(160000,0,0,0)),
   ((2,1,0),(60000,0,0,0)),
   ((2,1,1),(20000,0,0,0)),
   ((2,2,0),(4000,0,0,0)),
   ((2,2,1),(1000,0,0,0))
 ]
 | 7 => expand [
   ((0,0,0),(117573120000,99187200000,-89003520000,-18731520000)),
   ((0,1,0),(-96206400000,-32704320000,30818880000,20416320000)),
   ((0,1,1),(5386176000,3330240000,-3275712000,-1291968000)),
   ((0,2,0),(-609984000,287040000,-203328000,167616000)),
   ((0,2,1),(-231120000,114192000,-83952000,62409600)),
   ((0,2,2),(-18316800,10560000,-8179200,4723200)),
   ((1,0,0),(445720320000,7948800000,-6716160000,-113495040000)),
   ((1,1,0),(-8544960000,2264640000,-2099520000,2593728000)),
   ((1,1,1),(10720512000,-6093120000,4688640000,-2726208000)),
   ((1,2,0),(-814752000,491520000,-375264000,209088000)),
   ((1,2,1),(-341280000,197136000,-151776000,88156800)),
   ((1,2,2),(-32054400,18480000,-14313600,8265600))
 ]
 | 8 => expand [
   ((0,0,0),(117573120000,-99187200000,89003520000,-18731520000)),
   ((0,1,0),(-96206400000,32704320000,-30818880000,20416320000)),
   ((0,1,1),(5386176000,-3330240000,3275712000,-1291968000)),
   ((0,2,0),(-609984000,-287040000,203328000,167616000)),
   ((0,2,1),(-231120000,-114192000,83952000,62409600)),
   ((0,2,2),(-18316800,-10560000,8179200,4723200)),
   ((1,0,0),(445720320000,-7948800000,6716160000,-113495040000)),
   ((1,1,0),(-8544960000,-2264640000,2099520000,2593728000)),
   ((1,1,1),(10720512000,6093120000,-4688640000,-2726208000)),
   ((1,2,0),(-814752000,-491520000,375264000,209088000)),
   ((1,2,1),(-341280000,-197136000,151776000,88156800)),
   ((1,2,2),(-32054400,-18480000,14313600,8265600))
 ]
 | 9 => expand [
   ((0,0,0),(-4064000,0,0,0)),
   ((0,1,0),(112000,0,0,0)),
   ((0,1,1),(11200,0,0,0)),
   ((1,0,0),(160000,0,0,0)),
   ((1,1,0),(16000,0,0,0)),
   ((1,1,1),(1600,0,0,0))
 ]
 | 10 => expand [
   ((0,0,0),(-2438400,0,0,0)),
   ((0,1,0),(32800,0,0,0)),
   ((0,1,1),(2720,0,0,0)),
   ((1,0,0),(32000,0,0,0)),
   ((1,1,0),(2400,0,0,0)),
   ((1,1,1),(160,0,0,0))
 ]
end A329105.MaterializedProjections
end
section
namespace A329105.FastRowCheck
open BiquadraticCertificate BiquadraticCertificate.BiForm CertificateExpressions
open RowCheck TightProjection MaterializedProjections FiniteMomentEvaluation
noncomputable section
def columnIndices (i:Fin 7):List (Fin 11) :=
 if i=0 then (List.finRange 11).take 9 else List.finRange 11
def rawColumn (i:Fin 11):BiForm:=(exactColumns++[FForm,FaForm])[i.val]?.getD zero
def inputProjectionDiff (i:Fin 7):BiForm:=sub (projectTight (inputs i)) (projectedInput i)
def columnProjectionDiff (i:Fin 11):BiForm:=sub (projectTight (rawColumn i)) (projectedColumn i)
def materializedDiff (i:Fin 7):BiForm :=
 let (d,cs):=CertificateRows.data i
 let right:=((cs.zip (columnIndices i)).map fun ((a,b,c,e),j) => mul (const a b c e) (projectedColumn j))
 sub (scale d (projectedInput i)) (sum right)
structure Sound:Prop where
 inputFits:∀ i,fitsBi (inputs i)=true
 columnFits:∀ j,fitsBi (rawColumn j)=true
 inputsCorrect:∀ i,certified (inputProjectionDiff i)=true
 columnsCorrect:∀ j,certified (columnProjectionDiff j)=true
 rowsCorrect:∀ i,certified (materializedDiff i)=true
 graphsCorrect:∀ b,certified (graphDiff b)=true
variable {R:Type*} [CommRing R]
lemma input_value (c:Sound) (u:Rˣ) (hu:(u:R)=10) (x y:R) (i:Fin 7) :
   value x y (projectedInput i)=(10:Torus R)^bound*FixedToricSymmetries.project u (value x y (inputs i)):=by
 have h:=value_zero_of_certified x y (inputProjectionDiff i) (c.inputsCorrect i)
 rw [inputProjectionDiff,value_sub,sub_eq_zero] at h
 exact h.symm.trans (projectTight_correct u hu x y _ (c.inputFits i))
lemma column_value (c:Sound) (u:Rˣ) (hu:(u:R)=10) (x y:R) (i:Fin 11) :
   value x y (projectedColumn i)=(10:Torus R)^bound*FixedToricSymmetries.project u (value x y (rawColumn i)):=by
 have h:=value_zero_of_certified x y (columnProjectionDiff i) (c.columnsCorrect i)
 rw [columnProjectionDiff,value_sub,sub_eq_zero] at h
 exact h.symm.trans (projectTight_correct u hu x y _ (c.columnFits i))
end
end A329105.FastRowCheck
end
section
namespace A329105.CurveCusp
open PowerSeries
open scoped PowerSeries
noncomputable section
section Root
variable {R:Type*} [CommRing R]
def rootCoeff (q:R⟦X⟧) (half:R) (n:ℕ):R :=
 match n with
 | 0 => 1
 | n+1 => half*(coeff (n+1) q-
     ∑ i ∈ Finset.range n,
       if hi:i<n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0)
termination_by n
decreasing_by all_goals omega
def root (q:R⟦X⟧) (half:R):R⟦X⟧:=mk (rootCoeff q half)
@[simp] theorem coeff_root (q:R⟦X⟧) (half:R) (n:ℕ) :
   coeff n (root q half)=rootCoeff q half n:=coeff_mk ..
@[simp] theorem root_const (q:R⟦X⟧) (half:R):constantCoeff (root q half)=1:=by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_root,rootCoeff]
theorem root_sq (q:R⟦X⟧) (h0:constantCoeff q=1) (half:R) (hh:2*half=1) :
   (root q half)^2=q:=by
 ext n
 cases n with
 | zero => simp [coeff_zero_eq_constantCoeff_apply,h0]
 | succ n =>
   rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ',Finset.sum_range_succ]
   simp only [coeff_root,Nat.sub_zero,Nat.sub_self,rootCoeff.eq_1,one_mul,mul_one]
   have he (i:ℕ) (hi:i ∈ Finset.range n):n+1-(i+1)=n-i:=by omega
   have he':(∑ i ∈ Finset.range n,rootCoeff q half (i+1)*rootCoeff q half (n+1-(i+1))) =
       ∑ i ∈ Finset.range n,if hi:i<n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0:=by
     apply Finset.sum_congr rfl
     intro i hi
     rw [dif_pos (Finset.mem_range.mp hi),he i hi]
   rw [he',rootCoeff.eq_2]
   linear_combination (coeff (n+1) q -
     ∑ i ∈ Finset.range n,if hi:i<n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0)*hh
theorem root_map {S:Type*} [CommRing S] (f:R →+* S) (q:R⟦X⟧) (half:R) :
   map f (root q half)=root (map f q) (f half):=by
 ext n
 simp only [coeff_map,coeff_root]
 induction n using Nat.strong_induction_on with
 | h n ih =>
   cases n with
   | zero => simp [rootCoeff]
   | succ n =>
     rw [rootCoeff.eq_2,rootCoeff.eq_2,map_mul,map_sub,map_sum,coeff_map]
     congr 2
     apply Finset.sum_congr rfl
     intro i hi
     have hil:i<n:=Finset.mem_range.mp hi
     rw [dif_pos hil,dif_pos hil,map_mul,ih _ (by omega),ih _ (by omega)]
end Root
section Branch
variable {R:Type*} [CommRing R]
def cuspPoly:R⟦X⟧:=(1-7*X)*(1+X)*(1+2*X+17*X^2)
def w (half:R):R⟦X⟧:=-root cuspPoly half
@[simp] theorem w_const (half:R):constantCoeff (w half)= -1:=by simp [w]
theorem w_sq (half:R) (hh:2*half=1):(w half)^2=cuspPoly:=by
 rw [w,neg_sq,root_sq _ _ _ hh]
 simp [cuspPoly]
private lemma coeff_mul_one (f g:R⟦X⟧) :
   coeff 1 (f*g)=constantCoeff f*coeff 1 g+coeff 1 f*constantCoeff g:=by
 simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
   coeff_zero_eq_constantCoeff_apply]
@[simp] private lemma coeff_one_const (n:ℕ):coeff 1 (n:R⟦X⟧)=0:=by
 rw [← map_natCast (C:R →+* R⟦X⟧),coeff_C]
 rfl
private lemma cuspPoly_coeff_one:coeff 1 (cuspPoly:R⟦X⟧)= -4:=by
 simp [cuspPoly,coeff_mul_one,pow_two,PowerSeries.coeff_X,PowerSeries.coeff_one,map_ofNat]
 ring
theorem w_linear (half:R) (hh:2*half=1):coeff 1 (w half)=2:=by
 rw [w,map_neg,coeff_root,rootCoeff.eq_2]
 simp only [zero_add,Finset.range_zero,Finset.sum_empty,sub_zero,cuspPoly_coeff_one]
 linear_combination 2*hh
def base (w:R⟦X⟧):=(1-X)*((1+X)^2+w)
@[simp] theorem base_const (half:R):constantCoeff (base (w half))=0:=by simp [base]
@[simp] theorem base_other_const (half:R):constantCoeff (base (-w half))=2:=by
 simp [base]; ring
def shift (f:R⟦X⟧):R⟦X⟧:=mk fun n => coeff (n+1) f
lemma X_mul_shift (f:R⟦X⟧) (hf:constantCoeff f=0):X*shift f=f:=by
 ext n
 cases n with
 | zero => simp [coeff_zero_eq_constantCoeff_apply,hf]
 | succ n => simp [shift,coeff_succ_X_mul]
@[simp] theorem base_shift_const (half:R) (hh:2*half=1) :
   constantCoeff (shift (base (w half)))=4:=by
 rw [← coeff_zero_eq_constantCoeff_apply,shift,coeff_mk]
 simp [base,coeff_mul_one,pow_two,w_linear _ hh,PowerSeries.coeff_X,PowerSeries.coeff_one,map_ofNat]
 ring
end Branch
noncomputable def tUnit:ℚ⟦X⟧:=C 8*(1+X)*(shift (base (w (1/2:ℚ))))⁻¹
noncomputable def sUnit:ℚ⟦X⟧:=C 8*(1+X)*(base (-w (1/2:ℚ)))⁻¹
noncomputable def t:ℚ⟦X⟧:=X*tUnit
noncomputable def s:ℚ⟦X⟧:=X^2*sUnit
@[simp] theorem tUnit_const:constantCoeff tUnit=2:=by
 have h:=base_shift_const (1/2:ℚ) (by norm_num)
 simp [tUnit,PowerSeries.constantCoeff_inv,h]
 norm_num
@[simp] theorem sUnit_const:constantCoeff sUnit=4:=by
 simp [sUnit,PowerSeries.constantCoeff_inv]
 norm_num
theorem t_s_orders:constantCoeff t=0 ∧ coeff 1 t=2 ∧
   constantCoeff s=0 ∧ coeff 1 s=0 ∧ coeff 2 s=4:=by
 simp [t,s,coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul',coeff_zero_eq_constantCoeff_apply]
end
end A329105.CurveCusp
end
section
namespace A329105.PeriodDiagonal
open PowerSeries
private lemma coeff₁_mul {K:Type*} [CommRing K] (a b:PowerSeries K) :
   coeff 1 (a*b)=constantCoeff a*coeff 1 b+coeff 1 a*constantCoeff b:=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 norm_num [Finset.sum_range_succ,coeff_zero_eq_constantCoeff]
private lemma coeff₂_mul {K:Type*} [CommRing K] (a b:PowerSeries K) :
   coeff 2 (a*b)=constantCoeff a*coeff 2 b+coeff 1 a*coeff 1 b+coeff 2 a*constantCoeff b:=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 norm_num [Finset.sum_range_succ,coeff_zero_eq_constantCoeff]
private lemma coeff₁_x_mul {K:Type*} [CommRing K] (a:PowerSeries K) :
   coeff 1 (X*a)=constantCoeff a:=by
 simp
private lemma coeff₂_x_mul {K:Type*} [CommRing K] (a:PowerSeries K) :
   coeff 2 (X*a)=coeff 1 a:=by
 simp
theorem diagonal_jets (h A B t s:PowerSeries ℚ)
   (h₀:constantCoeff h=7)
   (hc:(h-C 7)*((h+1)*(h^2+C 2*h+C 17))=X^2)
   (hA:C 8*A=h^2-1)
   (hB:C 8*(h+1)*B=h-1)
   (ht:(A+X*B)*t=1)
   (hs:(A-X*B)*s=1) :
   constantCoeff t=1/6 ∧ constantCoeff s=1/6 ∧
     coeff 1 t=-1/384 ∧ coeff 1 s=1/384 ∧
     coeff 2 t=-13/368640 ∧ coeff 2 s=-13/368640:=by
 have h₁:=congrArg (coeff 1) hc
 norm_num [coeff₁_mul,coeff₂_mul,coeff_X,coeff_C,h₀,show (X:PowerSeries ℚ)^2=X*X by ring] at h₁
 have h₁':coeff 1 h=0:=by linarith
 have h₂:=congrArg (coeff 2) hc
 norm_num [coeff₂_mul,coeff₁_mul,coeff_X,coeff_C,h₀,h₁',show (X:PowerSeries ℚ)^2=X*X by ring] at h₂
 have h₂':coeff 2 h=1/640:=by linarith
 have ha₀:=congrArg constantCoeff hA
 have ha₁:=congrArg (coeff 1) hA
 have ha₂:=congrArg (coeff 2) hA
 norm_num [coeff₂_mul,coeff₁_mul,coeff_C,h₀,h₁',h₂',pow_two] at ha₀ ha₁ ha₂
 have ha0:constantCoeff A=6:=by linarith
 have ha1:coeff 1 A=0:=by linarith
 have ha2:coeff 2 A=7/2560:=by linarith
 have hb₀:=congrArg constantCoeff hB
 have hb₁:=congrArg (coeff 1) hB
 norm_num [coeff₁_mul,coeff_C,h₀,h₁'] at hb₀ hb₁
 have hb0:constantCoeff B=3/32:=by linarith
 have hb1:coeff 1 B=0:=by linarith
 have ht₀:=congrArg constantCoeff ht
 have hs₀:=congrArg constantCoeff hs
 norm_num [ha0] at ht₀ hs₀
 have ht0:constantCoeff t=1/6:=by linarith
 have hs0:constantCoeff s=1/6:=by linarith
 have ht₁:=congrArg (coeff 1) ht
 have hs₁:=congrArg (coeff 1) hs
 norm_num [coeff₁_mul,coeff₁_x_mul,ht0,hs0,ha0,ha1,hb0] at ht₁ hs₁
 have ht1:coeff 1 t=-1/384:=by linarith
 have hs1:coeff 1 s=1/384:=by linarith
 have ht₂:=congrArg (coeff 2) ht
 have hs₂:=congrArg (coeff 2) hs
 norm_num [coeff₂_mul,coeff₁_x_mul,coeff₂_x_mul,ht0,hs0,ht1,hs1,ha0,ha1,ha2,hb0,hb1] at ht₂ hs₂
 exact ⟨ht0,hs0,ht1,hs1,by linarith,by linarith⟩
theorem diagonal_multiplier :
   let t₁:ℚ:=-1/384
   let s₁:ℚ:=1/384
   let t₂:ℚ:=-13/368640
   let s₂:ℚ:=-13/368640
   let ds:=s₁/t₁
   let dds:=(2*s₂*t₁-s₁*(2*t₂))/t₁^3
   let z:ℚ:=1/6
   let g:=1/z+(-1/(1-z)+4/(1+4*z)-5/(1-5*z))/2
   ds=-1 ∧ dds=-104/5 ∧ g=-42/5 ∧ dds/ds+g-ds*g=4:=by
 norm_num
theorem derivative_at_fixed_point {R:Type*} [CommRing R] (h2:IsUnit (2:R))
   (a da:R) (h:-da=da+4*a):da+2*a=0:=by
 obtain ⟨b,hb⟩:=(h2.dvd:(2:R) ∣ 1)
 have he:(2:R)*(da+2*a)=0:=by linear_combination -h
 have hh:(2:R)*b=1:=hb.symm
 calc
   da+2*a=((2:R)*b)*(da+2*a):=by rw [hh,one_mul]
   _=b*((2:R)*(da+2*a)):=by ring
   _=0:=by rw [he,mul_zero]
end A329105.PeriodDiagonal
end
section
namespace A329105.PeriodPrecision
variable {R S:Type*} [CommRing R] [CommRing S]
private lemma mul_dvd_cancel_unit {a b c:R} (h:IsUnit c) (hd:a ∣ b*c):a ∣ b:=by
 obtain ⟨u,rfl⟩:=h
 simpa [mul_assoc] using dvd_mul_of_dvd_left hd (↑u⁻¹:R)
theorem diagonal_congruence (ev:R →+* S) (q t s dt ds slope correction:R)
   (r:ℕ) (hdiag:ev s=ev t) (hdd:ev ds=ev dt) (hs:ev slope=-1)
   (hc:ev correction=4) (h2:IsUnit (2:S)) (ht:IsUnit (ev t))
   (h:(ev q)^r ∣ ev (slope*ds*t-dt*s-correction*s*t)) :
   (ev q)^r ∣ ev dt+2*ev t:=by
 simp only [map_sub,map_mul,hdiag,hdd,hs,hc] at h
 have he:(-1:S)*ev dt*ev t-ev dt*ev t-4*ev t*ev t =
     (ev dt+2*ev t)*((-2:S)*ev t):=by ring
 rw [he] at h
 exact mul_dvd_cancel_unit (h2.neg.mul ht) h
theorem detect_pow_dvd (expansion:R →+* S) (q:R)
   (h:∀ a,expansion q ∣ expansion a → q ∣ a)
   (hnz:∀ b,expansion q*b=0 → b=0) (a:R) (n:ℕ)
   (hd:(expansion q)^n ∣ expansion a):q^n ∣ a:=by
 induction n generalizing a with
 | zero => simp
 | succ n ih =>
   have h₀:expansion q ∣ expansion a:=(dvd_pow_self _ (by omega)).trans hd
   obtain ⟨b,hb⟩:=h a h₀
   obtain ⟨c,hc⟩:=hd
   rw [hb,map_mul,pow_succ'] at hc
   have he:expansion q*(expansion b-(expansion q)^n*c)=0:=by
     rw [mul_sub,← mul_assoc,hc,sub_self]
   have hd':(expansion q)^n ∣ expansion b:=⟨c,sub_eq_zero.mp (hnz _ he)⟩
   rw [hb,pow_succ']
   exact mul_dvd_mul_left q (ih b hd')
theorem stabilized_zero {V I:Type*} [AddCommGroup V] (coefficient:I → S →+ V)
   (divides:S → Prop) (congruent:V → Prop)
   (detect:∀ y,(∀ i,congruent (coefficient i y)) → divides y)
   (seq:ℕ → S) (n:ℕ)
   (stable:∀ m≥n,divides (seq n-seq m))
   (extract:∀ y,divides y → ∀ i,congruent (coefficient i y))
   (limit:∀ i, ∃ m≥n,coefficient i (seq m)=0):divides (seq n):=by
 apply detect
 intro i
 obtain ⟨m,hm,hi⟩:=limit i
 simpa only [map_sub,hi,sub_zero] using extract _ (stable m hm) i
theorem hasse_transport [IsDomain S] (expansion:R →+* S)
   (hi:Function.Injective expansion) (atT atS square:R)
   (periodT periodS frobT frobS k:S) (m:ℕ)
   (hf:frobT≠0) (hk:k≠0) (hsq:expansion square=k^2)
   (hT:periodT=expansion atT*frobT) (hS:periodS=expansion atS*frobS)
   (hp:periodS=k*periodT) (hpF:frobS=k^(2*m+1)*frobT) :
   atS*square^m=atT:=by
 apply hi
 simp only [map_mul,map_pow,hsq,← pow_mul]
 rw [hS,hpF,hT,pow_succ] at hp
 apply mul_right_cancel₀ (mul_ne_zero hk hf)
 calc
   expansion atS*k^(2*m)*(k*frobT)=expansion atS*(k^(2*m)*k*frobT):=by ring
   _=k*(expansion atT*frobT):=hp
   _=expansion atT*(k*frobT):=by ring
theorem hasse_derivative_at_diagonal (p m:ℕ) [Fact p.Prime] (hp:p=2*m+1)
   (ev:R →+* ZMod p) (D:Derivation ℤ R R) (atT atS square:R)
   (h₂:(2:ZMod p)≠0) (hsq:ev square=((2:ZMod p)⁻¹)^2)
   (h:atS*square^m=atT) (hz:ev atS=0)
   (hd:ev (D atS)= -ev (D atT)):ev (D atT)=0:=by
 have hpow:(ev square)^m=1:=by
   rw [hsq,← pow_mul,show 2*m=p-1 by omega]
   exact ZMod.pow_card_sub_one_eq_one (inv_ne_zero h₂)
 have hh:=congrArg (fun x => ev (D x)) h
 simp only [D.leibniz,smul_eq_mul,map_add,map_mul,map_pow,hz,zero_mul,zero_add,hpow,one_mul,hd] at hh
 have he:(2:ZMod p)*ev (D atT)=0:=by linear_combination -hh
 exact (mul_eq_zero.mp he).resolve_left h₂
theorem period_moment {A:Type*} [CommRing A] [Algebra R A]
   (CT:A →ₗ[R] R) (D:Derivation ℤ A A) (d:Derivation ℤ R R)
   (hCT:∀ a,d (CT a)=CT (D a)) (f:A) (k:ℕ) :
   d (CT (f^(k+1)))+2*CT (f^(k+1)) -
     (2*CT (f^(k+1))-CT (f^k*D f))=(↑(k+2):R)*CT (f^k*D f):=by
 rw [hCT,D.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,map_nsmul,nsmul_eq_mul]
 push_cast
 ring
theorem period_moment_dvd {A:Type*} [CommRing A] [Algebra R A]
   (CT:A →ₗ[R] R) (D:Derivation ℤ A A) (d:Derivation ℤ R R)
   (hCT:∀ a,d (CT a)=CT (D a)) (q:R) (f:A) (k:ℕ)
   (hn:q ∣ (↑(k+2):R)) (h:q ∣ d (CT (f^(k+1)))+2*CT (f^(k+1))) :
   q ∣ 2*CT (f^(k+1))-CT (f^k*D f):=by
 have h':q ∣ d (CT (f^(k+1)))+2*CT (f^(k+1)) -
     (2*CT (f^(k+1))-CT (f^k*D f)):=by
   rw [period_moment CT D d hCT]
   exact dvd_mul_of_dvd_left hn _
 simpa only [sub_sub_cancel] using dvd_sub h h'
end A329105.PeriodPrecision
end
section
namespace A329105.MomentTransport
open PowerSeries CuspSeries CuspPrecision MomentPolynomials
theorem clear_relation {R:Type*} [CommRing R] (q α β γ as at' bs bt hs ht ds dt:R)
   (hhs:IsUnit hs) (hht:IsUnit ht)
   (hS:q ∣ bs*hs-as*ds) (hT:q ∣ bt*ht-at'*dt)
   (h:α*ds*ht-β*dt*hs-γ*hs*ht=0) :
   q ∣ α*bs*at'-β*bt*as-γ*as*at':=by
 obtain ⟨u,rfl⟩:=hhs
 obtain ⟨v,rfl⟩:=hht
 have hdiv:=dvd_sub (dvd_mul_of_dvd_right hS (α*at'*(v:R)))
   (dvd_mul_of_dvd_right hT (β*as*(u:R)))
 have he:α*at'*(v:R)*(bs*(u:R)-as*ds)-β*as*(u:R)*(bt*(v:R)-at'*dt) =
     (α*bs*at'-β*bt*as-γ*as*at')*((u:R)*(v:R)):=by
   linear_combination -(as*at')*h
 rw [he] at hdiv
 have hd:=dvd_mul_of_dvd_left hdiv (↑((u*v)⁻¹):R)
 rw [mul_assoc, ← Units.val_mul u v] at hd
 change q ∣ (α*bs*at'-β*bt*as-γ*as*at')*((↑(u*v):R)*(↑((u*v)⁻¹):R)) at hd
 simpa only [← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using hd
theorem polynomial_curve {R:Type*} [CommRing R] (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤n)
   (evS evT:S →+* R) (α β γ:R) (hS:IsUnit (evS period)) (hT:IsUnit (evT period))
   (h:α*evS (derivative ℤ period)*evT period-β*evT (derivative ℤ period)*evS period-
     γ*evS period*evT period=0) :
   (p:R)^r ∣ α*evS (derivativeNumerator (p^n))*evT ((scale:S)*(numerator (p^n):S))-
     β*evT (derivativeNumerator (p^n))*evS ((scale:S)*(numerator (p^n):S))-
     γ*evS ((scale:S)*(numerator (p^n):S))*evT ((scale:S)*(numerator (p^n):S)):=by
 have h1:=map_dvd evS (polynomial_period p hp r n hr)
 have h2:=map_dvd evT (polynomial_period p hp r n hr)
 simp only [map_pow,map_natCast,map_sub,map_mul] at h1 h2
 simp only [map_mul]
 exact clear_relation _ α β γ _ _ _ _ _ _ _ _ hS hT h1 h2 h
theorem frobenius_branches {R:Type*} [CommRing R] (p m:ℕ) (hp:p.Prime) (hm:p=2*m+1)
   (evS evT:PowerSeries (ZMod p) →+* R) (k square:R)
   (hT:IsUnit (evT (PowerSeries.map (Int.castRingHom (ZMod p)) period))) (hk:IsUnit k)
   (hSq:square=k^2)
   (h:evS (PowerSeries.map (Int.castRingHom (ZMod p)) period) =
     k*evT (PowerSeries.map (Int.castRingHom (ZMod p)) period)) :
   evS (PowerSeries.map (Int.castRingHom (ZMod p)) (cuspMoment p))*square^m =
     evT (PowerSeries.map (Int.castRingHom (ZMod p)) (cuspMoment p)):=by
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 let Hs:=evS (red period)
 let Ht:=evT (red period)
 let As:=evS (red (cuspMoment p))
 let At:=evT (red (cuspMoment p))
 change As*square^m=At
 change Hs=k*Ht at h
 have hs:Hs=As*Hs^p:=by
   simpa only [map_mul,map_pow,Hs,As,red] using congrArg evS (CuspMomentConnection.period_frobenius p hp)
 have ht:Ht=At*Ht^p:=by
   simpa only [map_mul,map_pow,Ht,At,red] using congrArg evT (CuspMomentConnection.period_frobenius p hp)
 have he:As*square^m*(k*Ht^p)=At*(k*Ht^p):=by
   calc
     _=As*Hs^p:=by rw [hSq,←pow_mul,h,mul_pow,hm,pow_succ]; ring
     _=Hs:=hs.symm
     _=k*Ht:=h
     _=_:=by nth_rw 1 [ht]; ring
 exact (hk.mul (hT.pow p)).mul_right_cancel he
end A329105.MomentTransport
end
section
namespace A329105.CurveIntegralChart
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S:Type*} [CommRing R] [CommRing S]
private def hInv (x:R) (hx:IsUnit x):R:=↑hx.unit⁻¹
private lemma mul_hInv {x:R} (hx:IsUnit x):x*hInv x hx=1:=by
 calc
   _=(hx.unit:R)*↑hx.unit⁻¹:=congrArg (fun y:R => y*↑hx.unit⁻¹) hx.unit_spec.symm
   _=_:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
private lemma unitTwo (half:R) (hh:(2:R)*half=1):IsUnit (2:R) :=
 ⟨⟨2,half,hh,by rw [mul_comm,hh]⟩,rfl⟩
abbrev bT (half:R):=CurveCusp.shift (CurveCusp.base (CurveCusp.w half))
abbrev bS (half:R):=CurveCusp.base (-CurveCusp.w half)
lemma bT_unit (half:R) (hh:(2:R)*half=1):IsUnit (bT half):=by
 rw [isUnit_iff_constantCoeff,CurveCusp.base_shift_const _ hh,show (4:R)=2*2 by ring]
 exact (unitTwo half hh).mul (unitTwo half hh)
lemma bS_unit (half:R) (hh:(2:R)*half=1):IsUnit (bS half):=by
 rw [isUnit_iff_constantCoeff,CurveCusp.base_other_const]
 exact unitTwo half hh
def t (half:R) (hh:(2:R)*half=1):R⟦X⟧:=X*(C 8*(1+X)*hInv (bT half) (bT_unit half hh))
def s (half:R) (hh:(2:R)*half=1):R⟦X⟧:=X^2*(C 8*(1+X)*hInv (bS half) (bS_unit half hh))
@[simp] theorem t_const (half:R) (hh:(2:R)*half=1):constantCoeff (t half hh)=0:=by simp [t]
@[simp] theorem s_const (half:R) (hh:(2:R)*half=1):constantCoeff (s half hh)=0:=by simp [s]
theorem t_mul (half:R) (hh:(2:R)*half=1):t half hh*bT half=X*(C 8*(1+X)):=by
 rw [t,mul_assoc,mul_assoc,mul_comm (hInv _ _),mul_hInv,mul_one]
theorem s_mul (half:R) (hh:(2:R)*half=1):s half hh*bS half=X^2*(C 8*(1+X)):=by
 rw [s,mul_assoc,mul_assoc,mul_comm (hInv _ _),mul_hInv,mul_one]
private lemma map_w (φ:R →+* S) (half:R):map φ (CurveCusp.w half)=CurveCusp.w (φ half):=by
 simp only [CurveCusp.w,map_neg,CurveCusp.root_map,CurveCusp.cuspPoly,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,map_X]
private lemma map_base (φ:R →+* S) (w:R⟦X⟧):map φ (CurveCusp.base w)=CurveCusp.base (map φ w):=by
 simp only [CurveCusp.base,map_mul,map_sub,map_one,map_X,map_add,map_pow]
private lemma map_shift (φ:R →+* S) (w:R⟦X⟧):map φ (CurveCusp.shift w)=CurveCusp.shift (map φ w):=by
 ext n; simp only [coeff_map,CurveCusp.shift,coeff_mk]
private lemma map_bT (φ:R →+* S) (half:R):map φ (bT half)=bT (φ half):=by rw [map_shift,map_base,map_w]
private lemma map_bS (φ:R →+* S) (half:R):map φ (bS half)=bS (φ half):=by rw [map_base,map_neg,map_w]
private lemma map_C8 (φ:R →+* S):map φ (C 8)=C 8:=by rw [map_C,map_ofNat]
lemma map_half (φ:R →+* S) {half:R} (hh:(2:R)*half=1):(2:S)*φ half=1:=by
 simpa only [map_mul,map_ofNat,map_one] using congrArg φ hh
theorem map_t (φ:R →+* S) (half:R) (hh:(2:R)*half=1) :
   map φ (t half hh)=t (φ half) (map_half φ hh):=by
 apply (bT_unit (φ half) (map_half φ hh)).mul_right_cancel
 rw [← map_bT φ half,← map_mul,t_mul,map_bT φ half] <;> try rw [t_mul]
 simp only [map_mul,map_add,map_one,map_X,map_C8]
theorem map_s (φ:R →+* S) (half:R) (hh:(2:R)*half=1) :
   map φ (s half hh)=s (φ half) (map_half φ hh):=by
 apply (bS_unit (φ half) (map_half φ hh)).mul_right_cancel
 rw [← map_bS φ half,← map_mul,s_mul,map_bS φ half] <;> try rw [s_mul]
 simp only [map_mul,map_add,map_one,map_pow,map_X,map_C8]
private lemma hinv_rat (f:ℚ⟦X⟧) (hf:IsUnit f):hInv f hf=f⁻¹:=by
 have hn:=isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hf)
 apply hf.mul_left_cancel
 rw [mul_hInv,← PowerSeries.invOfUnit_eq f hn,PowerSeries.mul_invOfUnit f _ rfl]
theorem t_rat:t (1/2:ℚ) (by norm_num)=CurveCusp.t:=by
 rw [t,CurveCusp.t,CurveCusp.tUnit,hinv_rat]
theorem s_rat:s (1/2:ℚ) (by norm_num)=CurveCusp.s:=by
 rw [s,CurveCusp.s,CurveCusp.sUnit,hinv_rat]
def atBranch (x:R⟦X⟧) (hx:constantCoeff x=0):ℤ⟦X⟧ →+* R⟦X⟧ :=
 (substAlgHom (HasSubst.of_constantCoeff_zero' hx)).toRingHom.comp (PowerSeries.map (Int.castRingHom R))
lemma atBranch_apply (x:R⟦X⟧) (hx:constantCoeff x=0) (f:ℤ⟦X⟧) :
   atBranch x hx f=subst x (PowerSeries.map (Int.castRingHom R) f):=by
 simp only [atBranch,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,coe_substAlgHom]
lemma unit_period (x:R⟦X⟧) (hx:constantCoeff x=0):IsUnit (atBranch x hx CuspSeries.period):=by
 have H:IsUnit CuspSeries.period:=by rw [isUnit_iff_constantCoeff,CuspSeries.constant_period]; exact isUnit_one
 exact H.map (atBranch x hx)
end
end A329105.CurveIntegralChart
end
section
namespace A329105.PeriodPullback
variable {K:Type*} [Field K] [Algebra ℤ K]
variable (D:Derivation ℤ K K)
private lemma dMul (a b:K):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (a b:K):D (a/b)=(b*D a-a*D b)/b^2:=by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dSq (a:K):D (a^2)=2*a*D a:=by
 rw [pow_two,dMul]
 ring
private lemma dTwo:D (2:K)=0:=D.map_natCast 2
private lemma dThree:D (3:K)=0:=D.map_natCast 3
private lemma dFour:D (4:K)=0:=D.map_natCast 4
noncomputable def normal (I f:K):K:=D (D (D f))+4*I*D f+2*D I*f
noncomputable def gauge (P Q:K):K:=Q-D P/2-P^2/4
theorem normal_gauge (h₂:(2:K)≠0) (P Q G H:K) (hG:D G=P*G) :
   normal D (gauge D P Q) (G*H)=G*(D (D (D H))+3*P*D (D H)+
     (D P+4*Q+2*P^2)*D H+(2*D Q+4*P*Q)*H):=by
 have h₄:(4:K)≠0:=by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h₂
 simp only [normal,gauge,dMul,dDiv,dSq,map_sub,map_add,dTwo,dFour,mul_zero,sub_zero,hG]
 field_simp [h₂,h₄]
 ring
noncomputable def halfSchwarzian (u:K):K :=
 (D (D u)/u-(3/2)*(D u/u)^2)/2
theorem normal_pullback (h₂:(2:K)≠0) (u I I₁ f f₁ f₂ f₃:K) (hu:u≠0)
   (hf₀:D f=u*f₁) (hf₁:D f₁=u*f₂) (hf₂:D f₂=u*f₃) (hI:D I=u*I₁) :
   normal D (u^2*I+halfSchwarzian D u) (f/u)=u^2*(f₃+4*I*f₁+2*I₁*f):=by
 simp only [normal,halfSchwarzian,dMul,dDiv,dSq,map_sub,map_add,dTwo,dThree,
   mul_zero,sub_zero,add_zero,zero_div,hf₀,hf₁,hf₂,hI]
 field_simp [hu,h₂]
 ring
noncomputable def rebase (t:K):Derivation ℤ K K:=(D t)⁻¹ • D
theorem rebase_apply (t f:K):rebase D t f=(D t)⁻¹*D f:=by
 rw [rebase,Derivation.smul_apply,smul_eq_mul]
theorem rebase_coord (t:K) (ht:D t≠0):rebase D t t=1:=by
 rw [rebase_apply,inv_mul_cancel₀ ht]
theorem rebase_chain (t f:K) (ht:D t≠0):D f=D t*(rebase D t) f:=by
 rw [rebase_apply,← mul_assoc,mul_inv_cancel₀ ht,one_mul]
theorem normal_rebase (h₂:(2:K)≠0) (t I f:K) (ht:D t≠0) :
   normal D ((D t)^2*I+halfSchwarzian D (D t)) (f/D t) =
     (D t)^2*normal (rebase D t) I f :=
 normal_pullback D h₂ _ _ _ _ _ _ _ ht
   (rebase_chain D t f ht) (rebase_chain D t _ ht)
   (rebase_chain D t _ ht) (rebase_chain D t I ht)
end A329105.PeriodPullback
end
section
namespace A329105.PeriodOperator
open PeriodEquation
variable {K:Type*} [Field K] [Algebra ℤ K]
def discriminant (z:K):=(1-z)*(1+4*z)*(1-5*z)
def P (z:K):=(50*z^3-38*z^2-3*z+1)/(z*discriminant z)
def Q (z:K):=(360*z^4+33*z^3-68*z^2-27*z-2)/(4*z*discriminant z*(3*z+1)^2)
def I (z:K) :=
 (2700*z^8-2340*z^7+2613*z^6+1386*z^5+311*z^4+112*z^3+15*z^2+2*z+1)/
   (4*z^2*(discriminant z)^2*(3*z+1)^2)
noncomputable def col (z:K) (k:Fin 4):K :=
 ∑ j:Fin 7,(operator j k:K)*z^j.val
private lemma dMul (D:Derivation ℤ K K) (a b:K):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (D:Derivation ℤ K K) (a b:K) :
   D (a/b)=(b*D a-a*D b)/b^2:=by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dPow (D:Derivation ℤ K K) (a:K) (n:ℕ) :
   D (a^n)=n*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private lemma d1 (D:Derivation ℤ K K):D 1=0:=D.map_one_eq_zero
private lemma d2 (D:Derivation ℤ K K):D 2=0:=D.map_natCast 2
private lemma d3 (D:Derivation ℤ K K):D 3=0:=D.map_natCast 3
private lemma d4 (D:Derivation ℤ K K):D 4=0:=D.map_natCast 4
private lemma d5 (D:Derivation ℤ K K):D 5=0:=D.map_natCast 5
private lemma d27 (D:Derivation ℤ K K):D 27=0:=D.map_natCast 27
private lemma d33 (D:Derivation ℤ K K):D 33=0:=D.map_natCast 33
private lemma d38 (D:Derivation ℤ K K):D 38=0:=D.map_natCast 38
private lemma d50 (D:Derivation ℤ K K):D 50=0:=D.map_natCast 50
private lemma d68 (D:Derivation ℤ K K):D 68=0:=D.map_natCast 68
private lemma d360 (D:Derivation ℤ K K):D 360=0:=D.map_natCast 360
private lemma dR (D:Derivation ℤ K K) (z:K) (hz:D z=1) :
   D (discriminant z)=60*z^2-38*z-2:=by
 simp only [discriminant,dMul,map_add,map_sub,hz,d1,d4,d5]
 ring
private lemma col0 (z:K):col z 0 =
   (0:K)*z^0+(-1:K)*z^1+(-24:K)*z^2+(-102:K)*z^3+(-36:K)*z^4+(999:K)*z^5+(1620:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0+(((-1:ℤ):K)*z^1+(((-24:ℤ):K)*z^2+(((-102:ℤ):K)*z^3+(((-36:ℤ):K)*z^4+(((999:ℤ):K)*z^5+(((1620:ℤ):K)*z^6)))))))=_
 push_cast
 ring
private lemma col1 (z:K):col z 1 =
   (0:K)*z^0+(-3:K)*z^1+(-80:K)*z^2+(-428:K)*z^3+(-414:K)*z^4+(1863:K)*z^5+(3510:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0+(((-3:ℤ):K)*z^1+(((-80:ℤ):K)*z^2+(((-428:ℤ):K)*z^3+(((-414:ℤ):K)*z^4+(((1863:ℤ):K)*z^5+(((3510:ℤ):K)*z^6)))))))=_
 push_cast
 ring
private lemma col2 (z:K):col z 2 =
   (0:K)*z^0+(-3:K)*z^1+(-84:K)*z^2+(-504:K)*z^3+(-810:K)*z^4+(891:K)*z^5+(2430:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0+(((-3:ℤ):K)*z^1+(((-84:ℤ):K)*z^2+(((-504:ℤ):K)*z^3+(((-810:ℤ):K)*z^4+(((891:ℤ):K)*z^5+(((2430:ℤ):K)*z^6)))))))=_
 push_cast
 ring
private lemma col3 (z:K):col z 3 =
   (1:K)*z^0+(7:K)*z^1+(-10:K)*z^2+(-178:K)*z^3+(-387:K)*z^4+(27:K)*z^5+(540:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((1:ℤ):K)*z^0+(((7:ℤ):K)*z^1+(((-10:ℤ):K)*z^2+(((-178:ℤ):K)*z^3+(((-387:ℤ):K)*z^4+(((27:ℤ):K)*z^5+(((540:ℤ):K)*z^6)))))))=_
 push_cast
 ring
variable [CharZero K]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem symmetric_square (D:Derivation ℤ K K) (z:K) (hz:D z=1)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0) :
   let c₀:=col z 0
   let c₁:=col z 1
   let c₂:=col z 2
   let c₃:=col z 3
   c₃=(3*z+1)^3*discriminant z ∧
   (3*c₃+c₂)*z^2=z^3*c₃*(3*P z) ∧
   (c₃+c₂+c₁)*z=z^3*c₃*(D (P z)+4*Q z+2*(P z)^2) ∧
   c₀=z^3*c₃*(2*D (Q z)+4*P z*Q z):=by
 have h2₀:(2:K)≠0:=by norm_num
 have h4₀:(4:K)≠0:=by norm_num
 dsimp only
 refine ⟨?_,?_,?_,?_⟩ <;>
   simp only [col0,col1,col2,col3,P,Q,dDiv,dMul,dPow,map_add,map_sub,dR D z hz,
     hz,d1,d2,d3,d4,d27,d33,d38,d50,d68,d360] <;>
   generalize hb:(3*z+1)=b at*<;>
   field_simp [hnz,h3,hR,h2₀,h4₀] <;> (try rw [← hb]) <;> unfold discriminant <;> ring
theorem gauge_identity (D:Derivation ℤ K K) (z:K) (hz:D z=1)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0) :
   P z=1/z+D (discriminant z)/(2*discriminant z) ∧
   PeriodPullback.gauge D (P z) (Q z)=I z:=by
 have h2₀:(2:K)≠0:=by norm_num
 have h4₀:(4:K)≠0:=by norm_num
 constructor <;>
   simp only [PeriodPullback.gauge,P,Q,I,dDiv,dMul,dPow,map_add,map_sub,dR D z hz,
     hz,d1,d3,d38,d50] <;>
   generalize hb:(3*z+1)=b at*<;>
   field_simp [hnz,h3,hR,h2₀,h4₀] <;> (try rw [← hb]) <;> unfold discriminant <;> ring
theorem gauge_derivative (D:Derivation ℤ K K) (z G:K) (hz:D z=1)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0)
   (hG:G^2=z^2*discriminant z):D G=P z*G:=by
 have h2:(2:K)≠0:=by norm_num
 have hG0:G≠0:=by
   intro h
   rw [h,zero_pow (by decide:2≠0)] at hG
   exact (mul_ne_zero (pow_ne_zero _ hnz) hR) hG.symm
 have hd:=congrArg D hG
 simp only [dMul,dPow,hz,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
 rw [(gauge_identity D z hz hnz hR h3).1]
 apply mul_left_cancel₀ (mul_ne_zero h2 hG0)
 calc
   _=z^2*D (discriminant z)+discriminant z*(2*z):=hd
   _=_:=by
     field_simp [hnz,hR,h2]
     linear_combination -(z*D (discriminant z)+2*discriminant z)*hG
theorem gauge_log_derivative (D:Derivation ℤ K K) (z G:K) (hv:D z≠0)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0)
   (hG:G^2=z^2*discriminant z):D G/G=D z*P z:=by
 have hG0:G≠0:=by
   intro h
   rw [h,zero_pow (by decide:2≠0)] at hG
   exact (mul_ne_zero (pow_ne_zero _ hnz) hR) hG.symm
 have he:=gauge_derivative (PeriodPullback.rebase D z) z G
   (PeriodPullback.rebase_coord D z hv) hnz hR h3 hG
 calc
   _=D z*(PeriodPullback.rebase D z G)/G:=congrArg (· / G) (PeriodPullback.rebase_chain D z G hv)
   _=_:=by rw [he,←mul_assoc,mul_div_cancel_right₀ _ hG0]
theorem normal_of_operator {R:Type*} [CommRing R]
   (ev:PowerSeries R →+* K) (D:Derivation ℤ K K)
   (hder:∀ F,D (ev F)=ev (PowerSeries.derivative R F))
   (F:PowerSeries R) (hF:applyOperator F=0)
   (z G:K) (hz:ev PowerSeries.X=z) (hnz:z≠0)
   (hR:discriminant z≠0) (h3:3*z+1≠0) (hG:G^2=z^2*discriminant z) :
   PeriodPullback.normal D (I z) (G*ev F)=0:=by
 have hd:D z=1:=by rw [←hz,hder,PowerSeries.derivative_X,map_one]
 have he (f:PowerSeries R):ev (euler f)=z*D (ev f):=by
   rw [euler,map_mul,hz,← hder]
 have hem (n:ℕ):ev ((euler (R:=R))^[n] F)=((fun q:K => z*D q)^[n]) (ev F):=by
   induction n with
   | zero => rfl
   | succ n ih => rw [Function.iterate_succ_apply',he,ih,Function.iterate_succ_apply']
 have hE:=congrArg ev hF
 have hC (a:ℤ):ev (PowerSeries.C (a:R))=(a:K):=by
   rw [map_intCast (PowerSeries.C:R →+* PowerSeries R) a,map_intCast]
 simp only [applyOperator,row,map_sum,map_mul,map_pow,hC,
   hz,hem,map_zero,Finset.mul_sum,mul_comm (z^_) _,mul_assoc] at hE
 have hE':(∑ k:Fin 4,col z k*((fun q:K => z*D q)^[k.val]) (ev F))=0:=by
   unfold PeriodOperator.col
   simp only [Finset.sum_mul]
   rw [Finset.sum_comm]
   simpa only [mul_assoc,mul_left_comm,mul_comm] using hE
 have hD₁:∀ q:K,D (z*q)=z*D q+q:=by intro q; simp only [dMul,hd,mul_one]
 have hD₂:∀ q:K,D (z*(z*D (D q)+D q))=z^2*D (D (D q))+3*z*D (D q)+D q:=by
   intro q
   simp only [hD₁,map_add]
   ring
 have hform:col z 3*z^3*D (D (D (ev F)))+
     (3*col z 3+col z 2)*z^2*D (D (ev F))+
     (col z 3+col z 2+col z 1)*z*D (ev F)+col z 0*ev F=0:=by
   simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero] at hE'
   let E:=fun q:K => z*D q
   change col z 0*(E^[0]) (ev F)+(col z 1*(E^[1]) (ev F)+
     (col z 2*(E^[2]) (ev F)+col z 3*(E^[3]) (ev F)))=0 at hE'
   have h1 (q:K):(E^[1]) q=z*D q:=rfl
   have h2 (q:K):(E^[2]) q=z*(z*D (D q)+D q):=by
     change z*D (z*D q)=_
     rw [hD₁]
   have h3' (q:K):(E^[3]) q=z*(z^2*D (D (D q))+3*z*D (D q)+D q):=by
     rw [Function.iterate_succ_apply',h2]
     change z*D (z*(z*D (D q)+D q))=_
     rw [hD₂]
   rw [Function.iterate_zero_apply,h1,h2,h3'] at hE'
   linear_combination hE'
 obtain ⟨hc3,hc2,hc1,hc0⟩:=symmetric_square D z hd hnz hR h3
 have hn:z^3*col z 3≠0:=mul_ne_zero (pow_ne_zero _ hnz) (by rw [hc3]; exact mul_ne_zero (pow_ne_zero _ h3) hR)
 rw [hc2,hc1,hc0] at hform
 have hs:D (D (D (ev F)))+3*P z*D (D (ev F))+
     (D (P z)+4*Q z+2*(P z)^2)*D (ev F)+(2*D (Q z)+4*P z*Q z)*ev F=0:=by
   apply (mul_eq_zero.mp ?_).resolve_left hn
   linear_combination hform
 rw [← (gauge_identity D z hd hnz hR h3).2,
   PeriodPullback.normal_gauge D (by norm_num) _ _ _ _ (gauge_derivative D z G hd hnz hR h3 hG),hs,mul_zero]
end A329105.PeriodOperator
end
section
namespace A329105.CurveCertificate
open PackedLaurent SparseLaurent CartierResidue
open AddMonoidAlgebra
section Formula
variable {R:Type*} [Add R] [Sub R] [Mul R] [Pow R ℕ] [IntCast R]
def ell (h:R):R:=h+(1:ℤ)
def delta (h:R):R:=(h-(7:ℤ))*ell h*(h^2+(2:ℤ)*h+(17:ℤ))
def a (h:R):R:=(2:ℤ)*h^3-(2:ℤ)*h^2-(10:ℤ)*h+(122:ℤ)
def b (h:R):R:=(2:ℤ)*delta h
def c (h:R):R:=(1536:ℤ)*h^2-(1536:ℤ)*h^3-(512:ℤ)*h+(45568:ℤ)
def d (h:R):R:=(12288:ℤ)*h^6-(49152:ℤ)*h^5+(61440:ℤ)*h^4-(491520:ℤ)*h^3+
 (3379200:ℤ)*h^2-(638976:ℤ)*h+(26824704:ℤ)
def e (h:R):R:=(8:ℤ)*ell h
def x (h u:R):R:=(h-(1:ℤ))*(ell h^2+u)
def y (h u:R):R:=(2:ℤ)*h*ell h*b h+(b h+(h-(1:ℤ))*a h)*u
def z (h u:R):R:=(2:ℤ)*ell h*(b h)^2+((2:ℤ)*a h*b h+(h-(1:ℤ))*c h)*u
def k (h u:R):R:=((3:ℤ)*c h*b h+(h-(1:ℤ))*d h)*u
def polyN (x e:R):R:=x^8+(2:ℤ)*e*x^7+(15:ℤ)*e^2*x^6+(112:ℤ)*e^3*x^5+
 (311:ℤ)*e^4*x^4+(1386:ℤ)*e^5*x^3+(2613:ℤ)*e^6*x^2-(2340:ℤ)*e^7*x+(2700:ℤ)*e^8
def polyW (x e:R):R:=x*(x-e)*(x+(4:ℤ)*e)*(x-(5:ℤ)*e)*(x+(3:ℤ)*e)
def numerator (h u:R):R:=polyN (x h u) (e h)*(y h u)^4+
 ((2:ℤ)*k h u*y h u-(3:ℤ)*(z h u)^2)*(polyW (x h u) (e h))^2
def denominator (h u:R):R:=(y h u*polyW (x h u) (e h))^2
def baseN (h:R):R:=h^12-(8:ℤ)*h^11+(42:ℤ)*h^10+(408:ℤ)*h^9+(1055:ℤ)*h^8+
 (13488:ℤ)*h^7+(9164:ℤ)*h^6-(25296:ℤ)*h^5+(452271:ℤ)*h^4-(947880:ℤ)*h^3+
 (7163370:ℤ)*h^2-(1899720:ℤ)*h+(6292305:ℤ)
def baseB (h:R):R:=(h-(7:ℤ))*(h-(1:ℤ))*ell h*(h^2+(15:ℤ))*(h^2+(2:ℤ)*h+(17:ℤ))
end Formula
private def hForm:Form:=.atom (0,0,0,1) 1
private abbrev Pair:=Form × Form
private instance:IntCast Form:=⟨Form.constant⟩
private instance:Add Form:=⟨Form.add⟩
private instance:Sub Form:=⟨Form.sub⟩
private instance:Mul Form:=⟨Form.mul⟩
private instance:Pow Form ℕ:=⟨Form.pow⟩
private instance:IntCast Pair:=⟨fun n => (n,(0:ℤ))⟩
private instance:Add Pair:=⟨fun p q => (p.1+q.1,p.2+q.2)⟩
private instance:Sub Pair:=⟨fun p q => (p.1-q.1,p.2-q.2)⟩
private instance:Mul Pair:=⟨fun p q => (p.1*q.1+delta hForm*p.2*q.2,p.1*q.2+p.2*q.1)⟩
private def pairPow (p:Pair):ℕ → Pair
 | 0 => (1:ℤ)
 | n+1 => p*pairPow p n
private instance:Pow Pair ℕ:=⟨pairPow⟩
variable {K:Type*} [Field K]
private noncomputable def val (h:K) (hn:h≠0) (f:Form):K :=
 LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 h hn)
   (mapDomainRingHom ℤ paramExp (Form.denotation f))
@[simp] private lemma val_int (h:K) (hn:h≠0) (n:ℤ):val h hn (n:Form)=n:=by
 change LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 h hn)
   (mapDomain paramExp (single 0 n:Laurent Exp))=_
 rw [mapDomain_single,map_zero]
 change LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 h hn) (LaurentPolynomial.C n)=_
 rw [LaurentPolynomial.eval₂_C]; rfl
@[simp] private lemma val_h (h:K) (hn:h≠0):val h hn hForm=h:=by
 change LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 h hn)
   (mapDomain paramExp (single (0,0,0,1) 1:Laurent Exp))=_
 rw [mapDomain_single]
 change LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 h hn) (LaurentPolynomial.T 1)=h
 rw [show (1:ℤ)=(↑(1:ℕ):ℤ) by rfl,LaurentPolynomial.eval₂_T_n,pow_one]
 rfl
@[simp] private lemma val_add (h:K) (hn:h≠0) (f g:Form) :
   val h hn (f+g)=val h hn f+val h hn g:=by
 simp only [val,Form.denotation,map_add]
@[simp] private lemma val_mul (h:K) (hn:h≠0) (f g:Form) :
   val h hn (f*g)=val h hn f*val h hn g:=by
 simp only [val,Form.denotation,map_mul]
@[simp] private lemma val_sub (h:K) (hn:h≠0) (f g:Form) :
   val h hn (f-g)=val h hn f-val h hn g:=by
 change val h hn (f+((-1:ℤ):Form)*g)=_
 simp [sub_eq_add_neg]
@[simp] private lemma val_pow (h:K) (hn:h≠0) (f:Form) (n:ℕ) :
   val h hn (f^n)=val h hn f^n:=by
 induction n with
 | zero => change val h hn ((1:ℤ):Form)=_; simp
 | succ n ih => change val h hn (f*f^n)=_; simp only [val_mul,ih,pow_succ']
private noncomputable def value (h:K) (hn:h≠0) (u:K) (p:Pair):K :=
 val h hn p.1+val h hn p.2*u
@[simp] private lemma value_int (h:K) (hn:h≠0) (u:K) (n:ℤ):value h hn u (n:Pair)=n:=by
 change val h hn (n:Form)+val h hn ((0:ℤ):Form)*u=_; simp
@[simp] private lemma value_add (h:K) (hn:h≠0) (u:K) (p q:Pair) :
   value h hn u (p+q)=value h hn u p+value h hn u q:=by
 change val h hn (p.1+q.1)+val h hn (p.2+q.2)*u=_
 simp only [value,val_add]; ring
@[simp] private lemma value_sub (h:K) (hn:h≠0) (u:K) (p q:Pair) :
   value h hn u (p-q)=value h hn u p-value h hn u q:=by
 change val h hn (p.1-q.1)+val h hn (p.2-q.2)*u=_
 simp only [value,val_sub]; ring
@[simp] private lemma value_mul (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (p*q)=value h hn u p*value h hn u q:=by
 change val h hn (p.1*q.1+delta hForm*p.2*q.2)+val h hn (p.1*q.2+p.2*q.1)*u=_
 simp only [value,val_add,val_mul,delta,ell,val_sub,val_h,val_pow,val_int]
 rw [← show u^2=(h-(7:ℤ))*(h+(1:ℤ))*(h^2+(2:ℤ)*h+(17:ℤ)) from hu]
 ring
@[simp] private lemma value_pow (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) (n:ℕ) :
   value h hn u (p^n)=value h hn u p^n:=by
 induction n with
 | zero => change value h hn u ((1:ℤ):Pair)=_; simp
 | succ n ih => change value h hn u (p*p^n)=_; rw [value_mul _ _ _ hu,ih,pow_succ']
private lemma v_ell (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (ell p)=ell (value h hn u p):=by
 simp only [ell,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int]
private lemma v_delta (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (delta p)=delta (value h hn u p):=by
 simp only [delta,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu]
private lemma v_a (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (a p)=a (value h hn u p):=by
 simp only [a,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu]
private lemma v_b (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (b p)=b (value h hn u p):=by
 simp only [b,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu]
private lemma v_c (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (c p)=c (value h hn u p):=by
 simp only [c,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu]
private lemma v_d (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (d p)=d (value h hn u p):=by
 simp only [d,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu]
private lemma v_e (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (e p)=e (value h hn u p):=by
 simp only [e,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu]
private lemma v_x (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (x p q)=x (value h hn u p) (value h hn u q):=by
 simp only [x,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu]
private lemma v_y (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (y p q)=y (value h hn u p) (value h hn u q):=by
 simp only [y,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu]
private lemma v_z (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (z p q)=z (value h hn u p) (value h hn u q):=by
 simp only [z,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu,v_y h hn u hu]
private lemma v_k (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (k p q)=k (value h hn u p) (value h hn u q):=by
 simp only [k,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu,v_y h hn u hu,v_z h hn u hu]
private lemma v_polyN (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (polyN p q)=polyN (value h hn u p) (value h hn u q):=by
 simp only [polyN,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu,v_y h hn u hu,v_z h hn u hu,v_k h hn u hu]
private lemma v_polyW (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (polyW p q)=polyW (value h hn u p) (value h hn u q):=by
 simp only [polyW,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu,v_y h hn u hu,v_z h hn u hu,v_k h hn u hu,v_polyN h hn u hu]
private lemma v_numerator (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (numerator p q)=numerator (value h hn u p) (value h hn u q):=by
 simp only [numerator,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu,v_y h hn u hu,v_z h hn u hu,v_k h hn u hu,v_polyN h hn u hu,v_polyW h hn u hu]
private lemma v_denominator (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p q:Pair) :
   value h hn u (denominator p q)=denominator (value h hn u p) (value h hn u q):=by
 simp only [denominator,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu,v_delta h hn u hu,v_a h hn u hu,v_b h hn u hu,v_c h hn u hu,v_d h hn u hu,v_e h hn u hu,v_x h hn u hu,v_y h hn u hu,v_z h hn u hu,v_k h hn u hu,v_polyN h hn u hu,v_polyW h hn u hu,v_numerator h hn u hu]
private lemma v_baseN (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (baseN p)=baseN (value h hn u p):=by
 simp only [baseN,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int]
private lemma v_baseB (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) (p:Pair) :
   value h hn u (baseB p)=baseB (value h hn u p):=by
 simp only [baseB,value_add,value_sub,value_mul h hn u hu,value_pow h hn u hu,value_int,v_ell h hn u hu]
private def H:Pair:=(hForm,(0:ℤ))
private def U:Pair:=((0:ℤ),(1:ℤ))
private def cert:Pair:=numerator H U*(baseB H)^2-baseN H*(b H)^2*denominator H U
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked:Form.denotation cert.1=0 ∧ Form.denotation cert.2=0:=by
 have run (f:Form) (hr:Form.radius f≤4) (hm:Form.mass f < ((2:ℤ)^512).natAbs)
     (hp:Form.pack2 512 f=0):Form.denotation f=0:=by
   rw [Form.pack2_eq] at hp
   exact Form.zero_of_pack_zero _ (by norm_num) _ hr hm hp
 constructor <;> apply run <;> decide +kernel
theorem descended (h:K) (hn:h≠0) (u:K) (hu:u^2=delta h) :
   numerator h u*(baseB h)^2=baseN h*(b h)^2*denominator h u:=by
 have hz:value h hn u cert=0:=by
   simp only [value,val,checked.1,checked.2,map_zero,zero_mul,add_zero]
 have vh:value h hn u H=h:=by simp [value,H]
 have vu:value h hn u U=u:=by simp [value,U]
 apply sub_eq_zero.mp
 rw [cert,value_sub,value_mul h hn u hu,value_mul h hn u hu,value_mul h hn u hu,
   v_numerator h hn u hu,v_denominator h hn u hu,value_pow h hn u hu,value_pow h hn u hu,
   v_baseB h hn u hu,v_baseN h hn u hu,v_b h hn u hu,vh,vu] at hz
 exact hz
end A329105.CurveCertificate
end
section
namespace A329105.CurvePullback
open CurveCertificate PeriodOperator PeriodPullback
variable {K:Type*} [Field K] [Algebra ℤ K] [CharZero K]
variable (D:Derivation ℤ K K)
private lemma dMul (a b:K):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (a b:K):D (a/b)=(b*D a-a*D b)/b^2:=by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dPow (a:K) (n:ℕ):D (a^n)=n*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private lemma dC (n:ℤ):D (n:K)=0:=D.map_intCast n
private lemma dOne:D (1:K)=0:=D.map_one_eq_zero
noncomputable def X (h u:K):=x h u/e h
noncomputable def t (h u:K):=1/X h u
set_option maxHeartbeats 1500000 in
theorem derivatives (h u:K) (hh:D h=1) (hu:u^2=delta h)
   (hl:ell h≠0) (hb:b h≠0) :
   D (X h u)=y h u/(e h*b h) ∧
   D (D (X h u))=z h u/(e h*b h^2) ∧
   D (D (D (X h u)))=k h u/(e h*b h^3):=by
 have h2:(2:K)≠0:=by norm_num
 have h8:((8:ℤ):K)≠0:=by norm_num
 let w:=u/ell h
 have hw:u=ell h*w:=by dsimp [w]; field_simp [hl]
 have hl':D (ell h)=1:=by simp only [ell,map_add,dC,hh,add_zero]
 let M:=(h-(7:ℤ))*(h^2+(2:ℤ)*h+(17:ℤ))
 have hM:(ell h)*w^2=M:=by
   have he:delta h=ell h*M:=by unfold delta M; ring
   have hh₀:(ell h*w)^2=ell h*M:=by rwa [← hw,← he]
   apply mul_left_cancel₀ hl
   linear_combination hh₀
 have hM':D M=(h^2+(2:ℤ)*h+(17:ℤ))+(h-(7:ℤ))*((2:ℤ)*h+(2:ℤ)):=by
   simp only [M,dMul,dPow,map_add,map_sub,dC,hh,mul_one,mul_zero,sub_zero,Nat.reduceSub,pow_one,Nat.cast_ofNat]
   ring
 have hw₁:D w=(a h/b h)*w:=by
   have hrel:=congrArg D hM
   simp only [dMul,dPow,hl',Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hrel
   have hb':b h=(2:K)*ell h*M:=by unfold b delta M; push_cast; ring
   have ha':a h=ell h*D M-M:=by unfold a ell; rw [hM']; unfold M; push_cast; ring
   rw [div_mul_eq_mul_div]
   apply (eq_div_iff hb).mpr
   rw [ha',hb']
   rw [show (ell h*D M-M)*w=(ell h*D M-ell h*w^2)*w by rw [hM]]
   rw [show D w*(2*ell h*M)=D w*(2*ell h*(ell h*w^2)) by rw [hM]]
   linear_combination (ell h*w)*hrel
 have hB:D (b h)=(8:K)*h^3-24*h^2-8*h-232:=by
   simp only [b,delta,dMul,dPow,hl',map_add,map_sub,dC,hh,mul_one,mul_zero,sub_zero,Nat.reduceSub,pow_one,Nat.cast_ofNat]
   unfold ell
   push_cast
   ring
 have hA:D (a h)=(6:K)*h^2-4*h-10:=by
   simp only [a,dMul,dPow,map_add,map_sub,dC,hh,mul_one,mul_zero,sub_zero,Nat.reduceSub,Nat.cast_ofNat,pow_one]
   push_cast
   ring
 have hC:D (c h)=-(4608:K)*h^2+3072*h-512:=by
   simp only [c,dMul,dPow,map_add,map_sub,dC,hh,mul_one,mul_zero,sub_zero,Nat.reduceSub,Nat.cast_ofNat,pow_one]
   push_cast
   ring
 have hc:D (a h)*b h-a h*D (b h)+a h^2=c h:=by
   rw [hA,hB]; unfold a b c delta ell; push_cast; ring
 have hd:D (c h)*b h-(2:K)*c h*D (b h)+a h*c h=d h:=by
   rw [hC,hB]; unfold a b c d delta ell; push_cast; ring
 have hw₂:D (D w)= c h/b h^2*w:=by
   rw [hw₁,dMul D (a h/b h) w,dDiv D (a h) (b h),hw₁,← hc]
   field_simp [hb]; ring
 have hw₃:D (D (D w))=d h/b h^3*w:=by
   rw [hw₂,dMul D (c h/b h^2) w,dDiv D (c h) (b h^2),dPow D (b h) 2,hw₁,← hd]
   norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
   field_simp [hb]; ring
 have hf:X h u=((h^2-1)+(h-1)*w)/((8:ℤ):K):=by
   unfold X e x
   rw [hw]
   field_simp [hl,h8]
   unfold ell
   push_cast; ring
 have j₁:D (X h u)=((2:K)*h+w+(h-1)*D w)/8:=by
   rw [hf,dDiv]
   simp only [dC,dOne,dPow,dMul,map_add,map_sub,hh,Nat.cast_ofNat,Nat.reduceSub,pow_one,sub_zero,mul_one,mul_zero]
   ring
 have j₂:D (D (X h u))=((2:K)+2*D w+(h-1)*D (D w))/8:=by
   rw [j₁,dDiv]
   have h2d:D (2:K)=0:=D.map_natCast 2
   have h8d:D (8:K)=0:=D.map_natCast 8
   simp only [dOne,dMul,map_add,map_sub,hh,h2d,h8d,mul_one,mul_zero,sub_zero,add_zero]
   ring
 have j₃:D (D (D (X h u)))=((3:K)*D (D w)+(h-1)*D (D (D w)))/8:=by
   rw [j₂,dDiv]
   have h2d:D (2:K)=0:=D.map_natCast 2
   have h8d:D (8:K)=0:=D.map_natCast 8
   simp only [dOne,dMul,map_add,map_sub,hh,h2d,h8d,mul_one,mul_zero,sub_zero,add_zero,zero_add]
   ring
 refine ⟨?_,?_,?_⟩
 · rw [j₁,hw₁]; unfold y e; rw [hw]; field_simp [h8,hl,hb]; push_cast; ring
 · rw [j₂,hw₂,hw₁]; unfold z e; rw [hw]; field_simp [h8,hl,hb]; push_cast; ring
 · rw [j₃,hw₃,hw₂]; unfold k e; rw [hw]; field_simp [h8,hl,hb]; push_cast; ring
private theorem reciprocal (f:K) (hf:f≠0) (hg:D f≠0) :
   halfSchwarzian D (D (1/f))=halfSchwarzian D (D f):=by
 have h2:(2:K)≠0:=by norm_num
 have h1:D (1/f)= -D f/f^2:=by rw [dDiv,dOne,mul_zero,one_mul,zero_sub]
 rw [h1]
 have h2d:D (2:K)=0:=D.map_natCast 2
 simp only [halfSchwarzian,dDiv,dPow,dMul,map_neg,map_sub,Nat.cast_ofNat,Nat.reduceSub,pow_one,h2d,mul_zero,sub_zero]
 field_simp [hf,hg,h2]
 ring
set_option maxHeartbeats 1500000 in
private theorem invariant_formula (h u:K) (hh:D h=1) (hu:u^2=delta h)
   (hl:ell h≠0) (hb:b h≠0) (hf:polyW (x h u) (e h)≠0) (hg:y h u≠0) :
   I (t h u)*(D (t h u))^2+halfSchwarzian D (D (t h u)) =
     numerator h u/(4*(b h)^2*denominator h u):=by
 have h2:(2:K)≠0:=by norm_num
 have h4:(4:K)≠0:=by norm_num
 have he:e h≠0:=mul_ne_zero (by norm_num) hl
 obtain ⟨j₁,j₂,j₃⟩:=derivatives D h u hh hu hl hb
 have HX:X h u≠0:=by
   apply div_ne_zero _ he
   unfold polyW at hf
   exact fun hz => hf (by rw [hz,zero_mul,zero_mul,zero_mul,zero_mul])
 have hD:D (X h u)≠0:=by rw [j₁]; exact div_ne_zero hg (mul_ne_zero he hb)
 have hdt:D (t h u)= -D (X h u)/(X h u)^2:=by
   rw [t,dDiv,dOne,mul_zero,one_mul,zero_sub]
 have hI:I (t h u)/(X h u)^4=(e h)^2*polyN (x h u) (e h)/(4*(polyW (x h u) (e h))^2):=by
   unfold t X at HX ⊢
   have hx:x h u≠0:=fun hh₀ => HX (by rw [hh₀,zero_div])
   generalize hxx:x h u=x₀ at *
   generalize hee:e h=e₀ at *
   unfold polyW at hf
   have h₁:x₀-e₀≠0:=fun hn => hf (by rw [hn,mul_zero,zero_mul,zero_mul,zero_mul])
   have h₂:x₀+((4:ℤ):K)*e₀≠0:=fun hn => hf (by rw [hn,mul_zero,zero_mul,zero_mul])
   have h₃:x₀-((5:ℤ):K)*e₀≠0:=fun hn => hf (by rw [hn,mul_zero,zero_mul])
   have h₄:x₀+((3:ℤ):K)*e₀≠0:=fun hn => hf (by rw [hn,mul_zero])
   unfold I discriminant polyN polyW
   push_cast at h₂ h₃ h₄ ⊢
   field_simp [hx,he,h4,sub_ne_zero_of_ne (Ne.symm (sub_ne_zero.mp h₁)),h₂,h₃,
     sub_ne_zero_of_ne (Ne.symm (sub_ne_zero.mp h₃)),h₄,add_comm,mul_comm]
   <;> ring
 rw [show halfSchwarzian D (D (t h u))=halfSchwarzian D (D (X h u)) from reciprocal D _ HX hD]
 rw [hdt,show I (t h u)*(-D (X h u)/(X h u)^2)^2=I (t h u)/(X h u)^4*(D (X h u))^2 by ring,hI]
 rw [halfSchwarzian,j₃,j₂,j₁]
 unfold numerator denominator
 field_simp [he,hb,hf,hg,h2,h4]
 push_cast
 ring
theorem schwarzian_descent (h u:K) (hh:D h=1) (hu:u^2=delta h)
   (hn:h≠0) (hl:ell h≠0) (hb:b h≠0) (hB:baseB h≠0)
   (hf:polyW (x h u) (e h)≠0) (hg:y h u≠0) :
   I (t h u)*(D (t h u))^2+halfSchwarzian D (D (t h u))=baseN h/(4*(baseB h)^2):=by
 rw [invariant_formula D h u hh hu hl hb hf hg]
 have h4:(4:K)≠0:=by norm_num
 have hd:denominator h u≠0:=pow_ne_zero _ (mul_ne_zero hg hf)
 apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ hb)) hd)
   (mul_ne_zero h4 (pow_ne_zero _ hB))).mpr
 linear_combination 4*descended h hn u hu
end A329105.CurvePullback
end
section
namespace A329105.CurveCoordinates
open LaurentDerivative CurveCertificate
open scoped PowerSeries
noncomputable section
abbrev L:=LaurentSeries ℚ
abbrev S:=PowerSeries ℚ
abbrev inL:=LaurentDerivative.ins (R:=ℚ)
instance:CharZero L:=charZero_of_injective_ringHom
 (f:=(HahnSeries.C:ℚ →+* L)) HahnSeries.C_injective
abbrev v₀:L:=v
def h:L:=v₀⁻¹
def u:L:=inL (CurveCusp.w (1/2:ℚ))/v₀^2
lemma v_ne:v₀≠0:=by
 intro he
 have heq:=congrArg (fun f:L => f.coeff 1) he
 simpa [v] using heq
lemma h_ne:h≠0:=inv_ne_zero v_ne
theorem u_sq:u^2=delta h:=by
 have hw:=congrArg inL (CurveCusp.w_sq (1/2:ℚ) (by norm_num))
 simp only [CurveCusp.cuspPoly,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,ins_X] at hw
 rw [u,div_pow,hw,h]
 unfold delta ell
 push_cast
 field_simp [v_ne]
lemma inv_ins (f:S) (hf:PowerSeries.constantCoeff f≠0):inL f⁻¹=(inL f)⁻¹:=by
 have hu:IsUnit f:=PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)
 have he:f*f⁻¹=1:=by
   rw [← PowerSeries.invOfUnit_eq f hf]
   exact PowerSeries.mul_invOfUnit f _ rfl
 have hz:inL f≠0:=fun h => hf (by rw [HahnSeries.ofPowerSeries_injective (show inL f=inL 0 by simpa using h),map_zero])
 apply mul_right_cancel₀ hz
 rw [inv_mul_cancel₀ hz,← map_mul,mul_comm f⁻¹ f,he,map_one]
lemma inL_ne_const (f:S) (hf:PowerSeries.constantCoeff f≠0):inL f≠0:=by
 intro h
 have he:=HahnSeries.ofPowerSeries_injective (show inL f=inL 0 by simpa using h)
 exact hf (by rw [he,map_zero])
private lemma half_two:(2:ℚ)*(1/2)=1:=by norm_num
private lemma shift_ne:PowerSeries.constantCoeff (CurveCusp.shift (CurveCusp.base (CurveCusp.w (1/2:ℚ))))≠0:=by
 rw [CurveCusp.base_shift_const _ half_two]; norm_num
private lemma other_ne:PowerSeries.constantCoeff (CurveCusp.base (-CurveCusp.w (1/2:ℚ)))≠0:=by
 rw [CurveCusp.base_other_const]; norm_num
private lemma one_add_ne:(1+v₀:L)≠0:=by
 have he:inL (1+PowerSeries.X)=1+v₀:=by simp
 rw [← he]
 exact inL_ne_const _ (by simp)
private lemma raw (w':S) (g':L) (hw:g'=inL w'/v₀^2) :
   CurvePullback.X h g'=inL (CurveCusp.base w')/(8*v₀^2*(1+v₀)):=by
 rw [hw,CurvePullback.X,x,e,h,ell]
 simp only [CurveCusp.base,map_mul,map_add,map_sub,map_one,map_pow,ins_X]
 push_cast
 have hv:v₀+1≠0:=by simpa only [add_comm] using one_add_ne
 field_simp [v_ne,hv,one_add_ne]
theorem coordinates:CurvePullback.t h u=inL CurveCusp.t ∧ CurvePullback.t h (-u)=inL CurveCusp.s:=by
 have hC:inL (PowerSeries.C 8)= (8:L):=by
   change HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C 8)=_
   rw [HahnSeries.ofPowerSeries_C]
   norm_num
 constructor
 · have hh:u=inL (CurveCusp.w (1/2:ℚ))/v₀^2:=rfl
   have hb':inL (CurveCusp.base (CurveCusp.w (1/2:ℚ)))=
       v₀*inL (CurveCusp.shift (CurveCusp.base (CurveCusp.w (1/2:ℚ)))):=by
     have he:=congrArg inL (CurveCusp.X_mul_shift _ (CurveCusp.base_const (1/2:ℚ)))
     simpa only [map_mul,ins_X] using he.symm
   rw [CurvePullback.t,raw _ _ hh,hb',CurveCusp.t,CurveCusp.tUnit]
   simp only [map_mul,map_add,map_one,ins_X,inv_ins _ shift_ne,hC]
   have hb:inL (CurveCusp.shift (CurveCusp.base (CurveCusp.w (1/2:ℚ))))≠0:=inL_ne_const _ shift_ne
   field_simp [v_ne,hb,one_add_ne] <;> ring
 · have hh:-u=inL (-CurveCusp.w (1/2:ℚ))/v₀^2:=by rw [u,map_neg,←neg_div]
   rw [CurvePullback.t,raw _ _ hh,CurveCusp.s,CurveCusp.sUnit]
   simp only [map_mul,map_add,map_one,map_pow,ins_X,inv_ins _ other_ne,hC]
   have hb:inL (CurveCusp.base (-CurveCusp.w (1/2:ℚ)))≠0:=inL_ne_const _ other_ne
   field_simp [v_ne,hb,one_add_ne] <;> ring
def numRev:S:=1-8*PowerSeries.X+42*PowerSeries.X^2+408*PowerSeries.X^3+1055*PowerSeries.X^4+
 13488*PowerSeries.X^5+9164*PowerSeries.X^6-25296*PowerSeries.X^7+452271*PowerSeries.X^8-
 947880*PowerSeries.X^9+7163370*PowerSeries.X^10-1899720*PowerSeries.X^11+6292305*PowerSeries.X^12
def denRev:S:=(1-7*PowerSeries.X)*(1-PowerSeries.X)*(1+PowerSeries.X)*
 (1+15*PowerSeries.X^2)*(1+2*PowerSeries.X+17*PowerSeries.X^2)
def J:S:=numRev*(4*denRev^2)⁻¹
private lemma denRev_ne:PowerSeries.constantCoeff denRev≠0:=by simp [denRev,map_ofNat]
private lemma denRev4_ne:PowerSeries.constantCoeff (4*denRev^2)≠0:=by simp [denRev,map_ofNat]
theorem J_const:4*PowerSeries.constantCoeff J=1:=by
 simp [J,numRev,denRev,PowerSeries.constantCoeff_inv,map_ofNat]
theorem baseB_ne:baseB h≠0:=by
 have e:baseB h=inL denRev/v₀^7:=by
   simp only [denRev,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,ins_X,baseB,ell,h]
   push_cast
   field_simp [v_ne]
 rw [e]
 exact div_ne_zero (inL_ne_const _ denRev_ne) (pow_ne_zero _ v_ne)
theorem regular_coefficient:baseN h/(4*(baseB h)^2)=v₀^2*inL J:=by
 have e:baseB h=inL denRev/v₀^7:=by
   simp only [denRev,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,ins_X,baseB,ell,h]
   push_cast
   field_simp [v_ne]
 have f:baseN h=inL numRev/v₀^12:=by
   simp only [numRev,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,ins_X,baseN,h]
   push_cast
   field_simp [v_ne]
 rw [e,f,J,map_mul,inv_ins _ denRev4_ne,map_mul,map_ofNat,map_pow]
 field_simp [v_ne,inL_ne_const _ denRev_ne]
end
end A329105.CurveCoordinates
end
section
namespace A329105.CuspUniqueness
open PowerSeries
open scoped PowerSeries
variable {R:Type*} [CommRing R]
noncomputable def regularNormal (J f:R⟦X⟧):R⟦X⟧ :=
 euler (euler (euler f))-3*euler (euler f)+2*euler f+
   (4*J)*euler f+(2*euler J-4*J)*f
where euler:=PeriodEquation.euler
theorem unique [IsDomain R] [CharZero R] (J f g:R⟦X⟧)
   (hj:4*constantCoeff J=1) (hf:regularNormal J f=0) (hg:regularNormal J g=0)
   (h₁:coeff 1 f=coeff 1 g):f=g:=by
 have ce (F:R⟦X⟧) (n:ℕ):coeff n (regularNormal J F) =
     (n:R)^3*coeff n F-3*((n:R)^2*coeff n F)+2*((n:R)*coeff n F)+
     ∑ i ∈ Finset.range (n+1),(4*(((n-i:ℕ):R)-1)+2*(i:R))*coeff i J*coeff (n-i) F:=by
   simp only [regularNormal,regularNormal.euler,map_add,map_sub,PeriodEquation.coeff_euler]
   have cN (m:ℕ) (H:R⟦X⟧) (i:ℕ):coeff i ((m:R⟦X⟧)*H)=(m:R)*coeff i H:=by
     rw [← map_natCast (PowerSeries.C:R →+* R⟦X⟧),coeff_C_mul]
   have c2 (H:R⟦X⟧) (i:ℕ):=cN 2 H i
   have c3 (H:R⟦X⟧) (i:ℕ):=cN 3 H i
   have c4 (H:R⟦X⟧) (i:ℕ):=cN 4 H i
   simp only [Nat.cast_ofNat] at c2 c3 c4
   rw [c3,c2,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_assoc,← Finset.sum_add_distrib]
   have he:(∑ i ∈ Finset.range (n+1),
       ((coeff i (4*J))*(coeff (n-i) (PeriodEquation.euler F))+
       (coeff i (2*PeriodEquation.euler J-4*J))*(coeff (n-i) F))) =
       ∑ i ∈ Finset.range (n+1),(4*(((n-i:ℕ):R)-1)+2*(i:R))*coeff i J*coeff (n-i) F:=by
     apply Finset.sum_congr rfl
     intro i hi
     simp only [c2,c4,map_sub,PeriodEquation.coeff_euler]
     ring
   rw [he]
   simp only [PeriodEquation.coeff_euler]
   ring
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn:n=1
   · simpa only [hn] using h₁
   have he:=congrArg (coeff n) (hf.trans hg.symm)
   simp only [ce,Finset.sum_range_succ',Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero,
     coeff_zero_eq_constantCoeff_apply] at he
   have ht:(∑ i ∈ Finset.range n,(4*(((n-(i+1):ℕ):R)-1)+2*((i+1:ℕ):R))*coeff (i+1) J*coeff (n-(i+1)) f)=
       ∑ i ∈ Finset.range n,(4*(((n-(i+1):ℕ):R)-1)+2*((i+1:ℕ):R))*coeff (i+1) J*coeff (n-(i+1)) g:=by
     apply Finset.sum_congr rfl
     intro i hi
     rw [ih _ (by have:=Finset.mem_range.mp hi; omega)]
   rw [ht] at he
   have hne:(n:R)-1≠0:=by
     intro hh
     apply hn
     exact Nat.cast_injective (R:=R) (by simpa using sub_eq_zero.mp hh)
   have hprod:((n:R)-1)^3*(coeff n f-coeff n g)=0:=by
     linear_combination he - ((n:R)-1)*(coeff n f-coeff n g)*hj
   exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hne))
end A329105.CuspUniqueness
end
section
namespace A329105.CurveConnection
open LaurentDerivative CurveCoordinates PeriodPullback PeriodOperator CuspUniqueness
open scoped PowerSeries
noncomputable section
abbrev E:=LaurentDerivative.eulerDeriv (R:=ℚ)
def dh:Derivation ℤ L L:=(-v₀) • E
private lemma dMul (D:Derivation ℤ L L) (x y:L):D (x*y)=x*D y+y*D x:=by
 simpa only [smul_eq_mul] using D.leibniz x y
private lemma Ev:E v₀=v₀:=by
 ext1; funext n
 change (LaurentDerivative.euler v₀).coeff n=v₀.coeff n
 simp only [coeff_euler,v,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma Eh:E h= -h:=by
 have hz:h*v₀=1:=inv_mul_cancel₀ v_ne
 rw [E.leibniz_of_mul_eq_one hz,Ev,smul_eq_mul]
 calc
   _=-(h*(h*v₀)):=by ring
   _=_:=by rw [hz,mul_one]
@[simp] theorem dh_h:dh h=1:=by
 rw [dh,Derivation.smul_apply,smul_eq_mul,Eh,neg_mul_neg,h,mul_inv_cancel₀ v_ne]
private lemma E_ins (f:S):E (inL f)=inL (PeriodEquation.euler f):=by
 have he:v₀*diff (inL f)=E (inL f):=by
   rw [diff,Derivation.smul_apply,smul_eq_mul,←mul_assoc,v_mul_vneg,one_mul]
 rw [←he,diff_ins,PeriodEquation.euler,map_mul,ins_X]
@[simp] theorem dh_eq (f:L):dh f= -(v₀^2)*diff f:=by
 rw [dh,diff,Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc]
 have he:(vneg:L)=h:=by
   apply mul_right_cancel₀ v_ne
   rw [h,inv_mul_cancel₀ v_ne,mul_comm,v_mul_vneg]
 rw [he,h]
 field_simp [v_ne]
theorem regularization (g J:S) :
   normal dh (v₀^2*inL J) (h^2*inL g)= -v₀*inL (regularNormal J g):=by
 have hD (f:L):dh f= -v₀*E f:=by rw [dh,Derivation.smul_apply,smul_eq_mul]
 have heh:E (h^2)=(-2:L)*h^2:=by rw [pow_two,dMul,Eh]; ring
 have hev:E (v₀^2)=2*v₀^2:=by rw [pow_two,dMul,Ev]; ring
 have vh:v₀*h=1:=mul_inv_cancel₀ v_ne
 have h₁:dh (h^2*inL g)=h*(2*inL g-E (inL g)):=by
   rw [hD,dMul,heh]
   rw [show -v₀*(h^2*E (inL g)+inL g*(-2*h^2))=(v₀*h)*(h*(2*inL g-E (inL g))) by ring,vh,one_mul]
 have h₂:dh (dh (h^2*inL g))=2*inL g-3*E (inL g)+E (E (inL g)):=by
   rw [h₁,hD,dMul,Eh,map_sub,dMul,show E (2:L)=0 from E.map_natCast 2,mul_zero,add_zero]
   rw [show -v₀*(h*(2*E (inL g)-E (E (inL g)))+(2*inL g-E (inL g))*(-h)) =
       (v₀*h)*(2*inL g-3*E (inL g)+E (E (inL g))) by ring,vh,one_mul]
 rw [normal,h₂,hD (2*inL g-3*E (inL g)+E (E (inL g))),h₁,hD (v₀^2*inL J)]
 simp only [regularNormal,regularNormal.euler,map_add,map_sub,map_mul,map_ofNat,
   dMul,hev,show E (2:L)=0 from E.map_natCast 2,show E (3:L)=0 from E.map_natCast 3,
   mul_zero,add_zero,←E_ins]
 unfold h
 field_simp [v_ne]
 ring
def ev (q:S) (hq:PowerSeries.HasSubst q):S →+* L :=
 inL.comp (PowerSeries.substAlgHom hq).toRingHom
private lemma ev_X (q:S) (hq:PowerSeries.HasSubst q):ev q hq PowerSeries.X=inL q:=by
 change inL ((PowerSeries.substAlgHom hq) PowerSeries.X)=inL q
 rw [PowerSeries.substAlgHom_X]
private lemma ev_apply (q:S) (hq:PowerSeries.HasSubst q) (F:S) :
   ev q hq F=inL (PowerSeries.subst q F):=by
 change inL (PowerSeries.substAlgHom hq F)=_
 rw [PowerSeries.coe_substAlgHom hq]
private lemma ev_chain (q:S) (hq:PowerSeries.HasSubst q) (hd:dh (inL q)≠0) (F:S) :
   rebase dh (inL q) (ev q hq F)=ev q hq (PowerSeries.derivative ℚ F):=by
 rw [rebase_apply,ev_apply,ev_apply,dh_eq,dh_eq,diff_ins,diff_ins,PowerSeries.derivative_subst hq,map_mul]
 have he:-(v₀^2)*inL (PowerSeries.derivative ℚ q)≠0:=by
   simpa only [dh_eq,diff_ins] using hd
 rw [mul_comm (inL _) (inL (PowerSeries.derivative ℚ q)),
   ←mul_assoc (-(v₀^2)),inv_mul_cancel_left₀ he]
theorem branch_solution (F:S) (hF:PeriodEquation.applyOperator F=0)
   (q G quot:S) (hq:PowerSeries.HasSubst q)
   (hd:dh (inL q)≠0) (hqn:inL q≠0) (hR:discriminant (inL q)≠0)
   (h3:3*inL q+1≠0) (hG:(inL G)^2=(inL q)^2*discriminant (inL q))
   (hi:inL quot=inL G/diff (inL q))
   (hp:I (inL q)*(dh (inL q))^2+halfSchwarzian dh (dh (inL q))=v₀^2*inL J) :
   regularNormal J (-quot*PowerSeries.subst q F)=0:=by
 have hn:=normal_of_operator (ev q hq) (rebase dh (inL q)) (ev_chain q hq hd)
   F hF (inL q) (inL G) (ev_X q hq) hqn hR h3 hG
 have he:=normal_rebase dh (by norm_num) (inL q) (I (inL q)) (inL G*ev q hq F) hd
 rw [hn,mul_zero,mul_comm ((dh (inL q))^2) (I (inL q)),hp] at he
 have heq:inL G*ev q hq F/dh (inL q)=h^2*inL (-quot*PowerSeries.subst q F):=by
   simp only [ev_apply,
     dh_eq,map_mul,map_neg,hi,h]
   have hdn:diff (inL q)≠0:=by intro hl; apply hd; rw [dh_eq,hl,mul_zero]
   field_simp [v_ne,hdn]
 rw [heq,regularization] at he
 have hp₀:=(mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr v_ne)
 exact HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (hp₀.trans (map_zero inL).symm)
end
end A329105.CurveConnection
end
section
namespace A329105.CurveRelation
open LaurentDerivative CurveCoordinates CurveCertificate CurveConnection PeriodOperator PeriodPullback
open PowerSeries
open scoped PowerSeries
noncomputable section
abbrev t:=CurveCusp.t
abbrev s:=CurveCusp.s
abbrev dot:=PowerSeries.derivative ℚ
def rad (q:S):S:=(1-q)*(1+4*q)*(1-5*q)
def G (q:S):S:=q*CurveCusp.root (rad q) (1/2:ℚ)
private lemma rad_const (q:S) (h0:constantCoeff q=0):constantCoeff (rad q)=1:=by
 simp [rad,h0]
private lemma rad_map (q:S):inL (rad q)=discriminant (inL q):=by
 simp only [rad,discriminant,map_mul,map_sub,map_add,map_one,map_ofNat]
private lemma G_map_sq (q:S) (h0:constantCoeff q=0):(inL (G q))^2=(inL q)^2*discriminant (inL q):=by
 rw [G,map_mul,mul_pow,← map_pow inL (CurveCusp.root (rad q) (1/2:ℚ)) 2,
   CurveCusp.root_sq _ (rad_const _ h0) _ (by norm_num),rad_map]
private lemma t₀:constantCoeff t=0:=CurveCusp.t_s_orders.1
private lemma s₀:constantCoeff s=0:=CurveCusp.t_s_orders.2.2.1
private lemma t₁:coeff 1 t=2:=CurveCusp.t_s_orders.2.1
private lemma s₁:coeff 1 s=0:=CurveCusp.t_s_orders.2.2.2.1
private lemma s₂:coeff 2 s=4:=CurveCusp.t_s_orders.2.2.2.2
private lemma dot_t₀:constantCoeff (dot t)=2:=by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
 simpa using t₁
private lemma dot_s₀:constantCoeff (dot s)=0:=by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
 simpa using s₁
private lemma dot_sShift₀:constantCoeff (CurveCusp.shift (dot s))=8:=by
 rw [← coeff_zero_eq_constantCoeff_apply,CurveCusp.shift,coeff_mk,coeff_derivative]
 norm_num [s₂]
private def qT:S:=X*(CurveCusp.tUnit*CurveCusp.root (rad t) (1/2:ℚ)*(dot t)⁻¹)
private def qS:S:=X*(CurveCusp.sUnit*CurveCusp.root (rad s) (1/2:ℚ)*(CurveCusp.shift (dot s))⁻¹)
private lemma qT_eq:inL qT=inL (G t)/diff (inL t):=by
 have hn:constantCoeff (dot t)≠0:=by rw [dot_t₀]; norm_num
 have ht:inL t=v₀*inL CurveCusp.tUnit:=by simp only [CurveCusp.t,map_mul,ins_X]
 rw [diff_ins,qT,G,map_mul,map_mul,map_mul,inv_ins _ hn,map_mul,ht,ins_X,div_eq_mul_inv]
 ring
private lemma qS_eq:inL qS=inL (G s)/diff (inL s):=by
 have hn:constantCoeff (CurveCusp.shift (dot s))≠0:=by rw [dot_sShift₀]; norm_num
 have hh:inL (dot s)=v₀*inL (CurveCusp.shift (dot s)):=by
   have he:=congrArg inL (CurveCusp.X_mul_shift _ dot_s₀)
   simpa only [map_mul,ins_X] using he.symm
 have hs:inL s=v₀^2*inL CurveCusp.sUnit:=by simp only [CurveCusp.s,map_mul,map_pow,ins_X]
 rw [diff_ins,hh,qS,G,map_mul,map_mul,map_mul,inv_ins _ hn,map_mul,hs,ins_X]
 field_simp [v_ne,inL_ne_const _ hn]
private lemma params (q:S) (h0:constantCoeff q=0) :
   discriminant (inL q)≠0 ∧ 3*inL q+1≠0:=by
 constructor
 · rw [←rad_map]; exact inL_ne_const _ (by rw [rad_const _ h0]; norm_num)
 · rw [← show inL (3*q+1)=3*inL q+1 by simp only [map_add,map_mul,map_ofNat,map_one]]
   exact inL_ne_const _ (by simp [h0,map_ofNat])
private lemma b_ne:b h≠0:=by
 intro he
 have hd:delta h=0:=(mul_eq_zero.mp he).resolve_left (by norm_num)
 apply baseB_ne
 rw [show baseB h=(h-1)*(h^2+15)*delta h by unfold baseB delta; push_cast; ring,hd,mul_zero]
private lemma ell_ne:ell h≠0:=by
 intro he
 apply b_ne
 simp [b,delta,he]
private lemma hdiff_t:diff (inL t)≠0:=by
 rw [diff_ins]
 exact inL_ne_const _ (by rw [dot_t₀]; norm_num)
private lemma hdiff_s:diff (inL s)≠0:=by
 rw [diff_ins,← CurveCusp.X_mul_shift _ dot_s₀,map_mul,ins_X]
 exact mul_ne_zero v_ne (inL_ne_const _ (by rw [dot_sShift₀]; norm_num))
private lemma pull (q:S) (u':L) (hu':u'^2=delta h)
   (hc:CurvePullback.t h u'=inL q) (hq:inL q≠0)
   (hqd:diff (inL q)≠0) (h0:constantCoeff q=0) :
   I (inL q)*(dh (inL q))^2+halfSchwarzian dh (dh (inL q))=v₀^2*inL J:=by
 have he:e h≠0:=mul_ne_zero (by norm_num) ell_ne
 have hz:dh (inL q)≠0:=by rw [dh_eq]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne)) hqd
 have hX:CurvePullback.X h u'≠0:=by intro hf; exact hq (by rw [←hc,CurvePullback.t,hf,div_zero])
 have hx:x h u'=e h*CurvePullback.X h u':=by unfold CurvePullback.X; field_simp [he]
 have hv:CurvePullback.X h u'*(inL q)=1:=by rw [←hc,CurvePullback.t,one_div,mul_inv_cancel₀ hX]
 obtain ⟨hr,h3⟩:=params q h0
 have hW:polyW (x h u') (e h)*(inL q)^5=(e h)^5*discriminant (inL q)*(3*inL q+1):=by
   let X₀:=CurvePullback.X h u'
   let q₀:=inL q
   have H₁:(X₀-1)*q₀=1-q₀:=by linear_combination hv
   have H₂:(X₀+4)*q₀=1+4*q₀:=by linear_combination hv
   have H₃:(X₀-5)*q₀=1-5*q₀:=by linear_combination hv
   have H₄:(X₀+3)*q₀=3*q₀+1:=by linear_combination hv
   calc
     _=(e h)^5*((X₀*q₀)*((X₀-1)*q₀)*((X₀+4)*q₀)*((X₀-5)*q₀)*((X₀+3)*q₀)):=by
       rw [hx,polyW]; dsimp only [X₀,q₀]; push_cast; ring
     _=_:=by
       rw [show X₀*q₀=1 from hv,H₁,H₂,H₃,H₄,one_mul,discriminant]
       dsimp only [q₀]
       ring
 have hWn:polyW (x h u') (e h)≠0:=by
   intro H
   rw [H,zero_mul] at hW
   exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ he) hr) h3) hW.symm
 have hy:y h u'≠0:=by
   intro H
   have H':=(CurvePullback.derivatives dh h u' dh_h hu' ell_ne b_ne).1
   rw [H,zero_div] at H'
   apply hz
   rw [←hc,CurvePullback.t,one_div,Derivation.leibniz_inv,smul_eq_mul,H',mul_zero]
 rw [←hc,CurvePullback.schwarzian_descent dh h u' dh_h hu' h_ne ell_ne b_ne baseB_ne hWn hy,regular_coefficient]
private lemma q_ne (q:S) (hq:diff (inL q)≠0):inL q≠0:=by
 intro he
 exact hq (by rw [he,map_zero])
private lemma sub_const (F:S) (h0:constantCoeff F=1) (q:S) (h0q:constantCoeff q=0)
   (hq:HasSubst q):constantCoeff (subst q F)=1:=by
 have he:constantCoeff (subst q (F-1))=0 :=
   constantCoeff_subst_eq_zero h0q _ (by rw [map_sub,map_one,h0,sub_self])
 rw [subst_sub hq,map_sub,← coe_substAlgHom hq,map_one,map_one] at he
 rw [← coe_substAlgHom hq]
 exact sub_eq_zero.mp he
private lemma regular_add (J f g:S):CuspUniqueness.regularNormal J (f+g)=
   CuspUniqueness.regularNormal J f+CuspUniqueness.regularNormal J g:=by
 simp only [CuspUniqueness.regularNormal,CuspUniqueness.regularNormal.euler,PeriodEquation.euler,map_add,mul_add]
 ring
theorem relation (F:S) (hF:PeriodEquation.applyOperator F=0) (h0:constantCoeff F=1) :
   inL (G t)*inL (subst t F)*diff (inL s) =
     2*inL (G s)*inL (subst s F)*diff (inL t):=by
 have htS:HasSubst t:=HasSubst.of_constantCoeff_zero' t₀
 have hsS:HasSubst s:=HasSubst.of_constantCoeff_zero' s₀
 have hdt:dh (inL t)≠0:=by rw [dh_eq]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne)) hdiff_t
 have hds:dh (inL s)≠0:=by rw [dh_eq]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne)) hdiff_s
 have hp:=pull t u u_sq coordinates.1 (q_ne t hdiff_t) hdiff_t t₀
 have hp':=pull s (-u) (by rw [neg_sq,u_sq]) coordinates.2 (q_ne s hdiff_s) hdiff_s s₀
 obtain ⟨hRt,h3t⟩:=params t t₀
 obtain ⟨hRs,h3s⟩:=params s s₀
 have ht:=branch_solution F hF t (G t) qT htS hdt (q_ne t hdiff_t) hRt h3t (G_map_sq t t₀) qT_eq hp
 have hs:=branch_solution F hF s (G s) qS hsS hds (q_ne s hdiff_s) hRs h3s (G_map_sq s s₀) qS_eq hp'
 let a:=-qT*subst t F
 let b:=-qS*subst s F
 have hh:CuspUniqueness.regularNormal J (b+b)=0:=by rw [regular_add,show CuspUniqueness.regularNormal J b=0 from hs,add_zero]
 have ha₁:coeff 1 a= -1:=by
   rw [show a= X*(-(CurveCusp.tUnit*CurveCusp.root (rad t) (1/2:ℚ)*(dot t)⁻¹)*subst t F) by unfold a qT; ring,
     coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [dot_t₀,constantCoeff_inv,sub_const F h0 t t₀ htS]
 have hb₁:coeff 1 b= -(1/2:ℚ):=by
   rw [show b= X*(-(CurveCusp.sUnit*CurveCusp.root (rad s) (1/2:ℚ)*(CurveCusp.shift (dot s))⁻¹)*subst s F) by unfold b qS; ring,
     coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [dot_sShift₀,constantCoeff_inv,sub_const F h0 s s₀ hsS]
   norm_num
 have hab:a=b+b:=CuspUniqueness.unique J _ _ J_const ht hh (by rw [ha₁,map_add,hb₁]; norm_num)
 have he:=congrArg inL hab
 simp only [a,b,map_add,map_mul,map_neg,qT_eq,qS_eq] at he
 apply (div_eq_div_iff hdiff_t hdiff_s).mp
 linear_combination -he
def slope:L:=diff (inL s)/diff (inL t)
def logarithmic (F q:S):L:=inL (subst q (dot F))/inL (subst q F)
private lemma dlog_mul (a b:L) (ha:a≠0) (hb:b≠0) :
   diff (a*b)/(a*b)=diff a/a+diff b/b:=by
 have he:=diff.leibniz a b
 simp only [smul_eq_mul] at he
 rw [he]
 field_simp [ha,hb] <;> ring
private lemma gauge_logarithmic (q:S) (h0:constantCoeff q=0) (hd:diff (inL q)≠0) :
   diff (inL (G q))/inL (G q)=diff (inL q)*P (inL q):=by
 obtain ⟨hr,h₃⟩:=params q h0
 exact gauge_log_derivative diff (inL q) (inL (G q)) hd (q_ne q hd) hr h₃ (G_map_sq q h0)
private lemma subst_logarithmic (F q:S) (hq:HasSubst q) :
   diff (inL (subst q F))/inL (subst q F)=diff (inL q)*logarithmic F q:=by
 rw [diff_ins,diff_ins,derivative_subst hq,map_mul,logarithmic]
 ring
theorem logarithmic_relation (F:S) (hF:PeriodEquation.applyOperator F=0) (h0:constantCoeff F=1) :
   diff (inL s)*logarithmic F s-diff (inL t)*logarithmic F t =
     diff slope/slope+diff (inL t)*P (inL t)-diff (inL s)*P (inL s):=by
 have G_ne (q:S) (h0:constantCoeff q=0) (hd:diff (inL q)≠0):inL (G q)≠0:=by
   obtain ⟨hr,_⟩:=params q h0
   have he:=G_map_sq q h0
   intro h
   rw [h,zero_pow (by decide:2≠0)] at he
   exact (mul_ne_zero (pow_ne_zero _ (q_ne q hd)) hr) he.symm
 have htS:HasSubst t:=HasSubst.of_constantCoeff_zero' t₀
 have hsS:HasSubst s:=HasSubst.of_constantCoeff_zero' s₀
 have hT:=G_ne t t₀ hdiff_t
 have hS:=G_ne s s₀ hdiff_s
 have hfT:=inL_ne_const (subst t F) (by rw [sub_const F h0 t t₀ htS]; norm_num)
 have hfS:=inL_ne_const (subst s F) (by rw [sub_const F h0 s s₀ hsS]; norm_num)
 have hsl:slope≠0:=div_ne_zero hdiff_s hdiff_t
 have h2:(2:L)≠0:=by norm_num
 have h2d:diff (2:L)/(2:L)=0:=by rw [show diff (2:L)=0 from diff.map_natCast 2,zero_div]
 have he:inL (G t)*inL (subst t F)*slope=2*inL (G s)*inL (subst s F):=by
   unfold slope
   rw [← mul_div_assoc]
   exact (div_eq_iff hdiff_t).mpr (relation F hF h0)
 have he':=congrArg (fun x:L => diff x/x) he
 change diff (inL (G t)*inL (subst t F)*slope)/(inL (G t)*inL (subst t F)*slope)=
   diff (2*inL (G s)*inL (subst s F))/(2*inL (G s)*inL (subst s F)) at he'
 rw [dlog_mul _ _ (mul_ne_zero hT hfT) hsl,dlog_mul _ _ hT hfT,
   dlog_mul _ _ (mul_ne_zero h2 hS) hfS,dlog_mul _ _ h2 hS,h2d,zero_add,
   gauge_logarithmic t t₀ hdiff_t,gauge_logarithmic s s₀ hdiff_s,
   subst_logarithmic F t htS,subst_logarithmic F s hsS] at he'
 linear_combination -he'
end
end A329105.CurveRelation
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp paramExp)
private lemma dMul (D:Derivation ℤ Series Series) (a b:Series):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D:Derivation ℤ Series Series) (a:Series) (n:ℕ) :
   D (a^n)=(n:Series)*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private theorem dUnit (D:Derivation ℤ Series Series) (u:Seriesˣ) (z:ℤ) :
   D (↑(u^z):Series)=(z:Series)*(↑(u^z):Series)*(↑u⁻¹:Series)*D (u:Series):=by
 let L:ℤ →+ Series:={
   toFun:=fun n => D (↑(u^n):Series)*(↑((u^n)⁻¹):Series)
   map_zero':=by simp [Derivation.map_one_eq_zero]
   map_add':=fun a b => by
     simp only [zpow_add,mul_inv_rev,Units.val_mul,dMul]
     have ha:(↑(u^a):Series)*(↑((u^a)⁻¹):Series)=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     have hb:(↑(u^b):Series)*(↑((u^b)⁻¹):Series)=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     linear_combination D (↑(u^b):Series)*(↑((u^b)⁻¹):Series)*ha +
       D (↑(u^a):Series)*(↑((u^a)⁻¹):Series)*hb
 }
 have he:L z=z • L 1:=by
   rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one]
 change D (↑(u^z):Series)*(↑((u^z)⁻¹):Series)=z • (D (↑(u^(1:ℤ)):Series)*(↑((u^(1:ℤ))⁻¹):Series)) at he
 have h:=congrArg (fun x:Series => x*(↑(u^z):Series)) he
 simp only [zpow_one,zsmul_eq_mul,mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at h
 rw [Units.val_mul] at h
 linear_combination h
private lemma euler_C (c:Coeff):eulerDeriv (HahnSeries.C c)=0:=by
 ext1; funext n
 change (euler _).coeff n=_
 simp only [coeff_euler,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_zero]
 split_ifs with h
 · subst n; simp
 · simp
private lemma euler_t_inv:eulerDeriv (↑t⁻¹:Series)=-(↑t⁻¹:Series):=by
 ext1; funext n
 change (euler (HahnSeries.single (-1) 1:Series)).coeff n =
   (-(HahnSeries.single (-1) 1:Series)).coeff n
 simp only [coeff_euler,HahnSeries.coeff_neg,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma c_eq:(cUnit:Series)=4+(↑t⁻¹:Series):=by
 apply t.isUnit.mul_left_cancel
 have h:=tc4
 have he:(t:Series)*(↑t⁻¹:Series)=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
 linear_combination h-he
private lemma euler_c:eulerDeriv (cUnit:Series)=4-(cUnit:Series):=by
 rw [c_eq,map_add,(show eulerDeriv (4:Series)=0 from eulerDeriv.map_natCast 4),euler_t_inv]
 ring
private lemma log_C (w:XYZ →+ ℤ) (c:Coeff) :
   logTorus w (HahnSeries.C c)=HahnSeries.C (logPoly w c):=by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.C_apply,HahnSeries.coeff_single]
 split_ifs
 · rfl
 · exact map_zero (logAdd w)
private lemma log_t_inv (w:XYZ →+ ℤ):logTorus w (↑t⁻¹:Series)=0:=by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.coeff_zero]
 change logPoly w ((HahnSeries.single (-1) (1:Coeff)).coeff n)=0
 simp only [HahnSeries.coeff_single]
 split_ifs
 · exact log_one w
 · exact map_zero (logAdd w)
lemma log_c (w:XYZ →+ ℤ):logTorus w (cUnit:Series)=0:=by
 rw [c_eq,map_add,(show logTorus w (4:Series)=0 from (logTorus w).map_natCast 4),log_t_inv,add_zero]
def xyz:Exp →+ XYZ where
 toFun e:=(e.1,e.2.1,e.2.2.1)
 map_zero':=rfl
 map_add' _ _:=rfl
theorem log_value (w:XYZ →+ ℤ) (g:Form) :
   logTorus w (value g)=value (logDiff (w.comp xyz) g):=by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,(logTorus w).map_intCast,mul_zero,add_zero,dMul,
     dUnit,log_c,mul_zero,mul_zero,zero_add,log_C,logPoly_single,mul_one]
   have he:(single (xyz e) (w (xyz e)):Coeff)=((w (xyz e):ℤ):Coeff)*single (xyz e) 1:=by
     ext i
     simp only [coeff_int_mul,coeff_single,Finsupp.single_apply]
     split_ifs <;> ring
   change (n:Series)*((↑(cUnit^e.2.2.2):Series)*HahnSeries.C (single (xyz e) (w (xyz e)))) =
     (↑(w (xyz e)*n):Series)*(HahnSeries.C (single (xyz e) (1:ℤ))*(↑(cUnit^e.2.2.2):Series))
   rw [he,map_mul,map_intCast,Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
theorem euler_value (g:Form):eulerDeriv (value g) =
   (4-(cUnit:Series))*(↑cUnit⁻¹:Series)*value (logDiff paramExp g):=by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,eulerDeriv.map_intCast,mul_zero,add_zero,dMul,
     euler_C,mul_zero,add_zero,dUnit,euler_c]
   rw [show paramExp e=e.2.2.2 from rfl,Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh,mul_add]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
private lemma value_derivParam (g:Form):value (derivParam g) =
   (↑cUnit⁻¹:Series)*value (logDiff paramExp g):=by
 have ho:(single ((0,0,0):XYZ) (1:ℤ):Coeff)=1:=rfl
 have hc:=map_one (HahnSeries.C:Coeff →+* Series)
 simp only [derivParam,value_mul,atom_value,Int.cast_one,one_mul,zpow_neg_one,ho,hc]
theorem numerator_in_cusp (n:ℕ):value (thetaNumerator n) =
   value family^(n+1)*(eulerDeriv^[n] (ins psi)):=by
 induction n with
 | zero =>
   simp only [thetaNumerator,value_scale,Nat.zero_add,pow_one,Function.iterate_zero_apply]
   linear_combination -psi_matches_certificate
 | succ n ih =>
   have h₀ (g:Form):(4-(cUnit:Series))*value (derivParam g)=eulerDeriv (value g):=by
     rw [value_derivParam,euler_value,mul_assoc]
   simp only [thetaNumerator,value_mul,value_sub,value_constant,value_parameter,value_scale,Int.cast_ofNat]
   change (4-(cUnit:Series))*(value (derivParam (thetaNumerator n))*value family-
     (↑(n+1):Series)*(value (thetaNumerator n)*value (derivParam family)))=_
   calc
     _=eulerDeriv (value (thetaNumerator n))*value family-
         (↑(n+1):Series)*value (thetaNumerator n)*eulerDeriv (value family):=by
       linear_combination value family*h₀ (thetaNumerator n) - (↑(n+1):Series)*value (thetaNumerator n)*h₀ family
     _=_:=by
       rw [ih,dMul,dPow,Nat.add_sub_cancel,Function.iterate_succ_apply',pow_succ (value family) (n+1)]
       ring
open scoped BigOperators
noncomputable def seriesOperator (q:Series):Series :=
 ∑ j:Fin 7, ∑ k:Fin 4,
   (PeriodEquation.operator j k:Series)*(t:Series)^j.val*(eulerDeriv^[k.val] q)
theorem operator_in_cusp:(t:Series)^6*value thetaTarget =
   value family^4*seriesOperator (ins psi):=by
 have h₀ (j:Fin 7):(t:Series)^6*((cUnit:Series)-4)^(6-j.val)=(t:Series)^j.val:=by
   have hj:j.val≤6:=by omega
   rw [show (6:ℕ)=j.val+(6-j.val) by omega,pow_add]
   rw [show j.val+(6-j.val)-j.val=6-j.val by omega,mul_assoc,← mul_pow,tc4,one_pow,mul_one]
 have h₁ (k:Fin 4):value family^(k.val+1)*value family^(3-k.val)=value family^4:=by
   rw [← pow_add,show k.val+1+(3-k.val)=4 by omega]
 simp only [thetaTarget,value_sum,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
 simp only [seriesOperator,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 split_ifs with h
 · simp [h]
 · simp only [value_scale,value_mul,value_pow,value_sub,value_parameter,value_constant,Int.cast_ofNat,numerator_in_cusp]
   have ht:=h₀ j
   have hf:=h₁ k
   calc
     _=((t:Series)^6*((cUnit:Series)-4)^(6-j.val)) *
         (value family^(k.val+1)*value family^(3-k.val)) *
         ((PeriodEquation.operator j k:Series)*(eulerDeriv^[k.val] (ins psi))):=by ring
     _=_:=by rw [ht,hf]; ring
noncomputable def familyUnit:Seriesˣ:=value_family_isUnit.unit
@[simp] theorem familyUnit_val:(familyUnit:Series)=value family:=value_family_isUnit.unit_spec
private lemma value_atom_zero (n:ℤ):value (atom 0 n)=(n:Series):=value_constant n
private lemma swap_family:value (subst swapYZ family)=value family:=by
 let x:=Form.sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)]
 let y:=Form.sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]
 let z:=Form.sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1]
 change value (Form.sub (Form.mul (Form.mul x z) y) lambda) =
   value (Form.sub (Form.mul (Form.mul x y) z) lambda)
 simp only [value_sub,value_mul]
 ring
private lemma swap_deriv (i:Bool) (g:Form) :
   subst swapYZ (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) g) =
   logDiff ((if i then CartierResidue.zExp else CartierResidue.xExp).comp xyz) (subst swapYZ g):=by
 induction g with
 | atom e n => cases i <;> rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma value_polynomialAt (w:XYZ →+ ℤ) (cs:List ℤ) :
   logTorus w (value (polynomialAt (Form.sub parameter (constant 3)) cs))=0:=by
 induction cs with
 | nil => simp [polynomialAt,Derivation.map_zero]
 | cons a cs ih =>
   change logTorus w (value (Form.add (constant a)
     (Form.mul (Form.sub parameter (constant 3)) (polynomialAt (Form.sub parameter (constant 3)) cs))))=0
   simp only [value_add,value_mul,value_constant,value_sub,value_parameter,map_add,dMul,ih,
     Derivation.map_intCast,map_sub,log_c,mul_zero,sub_zero,add_zero]
private lemma exact_pole (D:Derivation ℤ Series Series) (a u:Series) (ha:D a=0)
   (k:ℕ) (hk:k≤3) :
   a*(D u*value family-(k:Series)*u*D (value family))*value family^(3-k)*((↑familyUnit⁻¹:Series)^4) =
     D (a*u*(↑familyUnit⁻¹:Series)^k):=by
 let F:Series:=value family
 let v:Series:=↑familyUnit⁻¹
 have hv:F*v=1:=by
   change value family*(↑familyUnit⁻¹:Series)=1
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have hdv:D v=-v^2*D F:=by
   rw [D.leibniz_of_mul_eq_one (by rw [mul_comm,hv]:v*F=1),smul_eq_mul]
 have hp:D (v^k)=-(k:Series)*v^(k+1)*D F:=by
   cases k with
   | zero => simp [Derivation.map_one_eq_zero]
   | succ k => rw [dPow,Nat.add_sub_cancel,hdv,show k+1+1=k+2 by omega,pow_add]; ring
 have hcancel:F^(3-k)*v^4=v^(k+1):=by
   conv_lhs => rw [show (4:ℕ)=3-k+(k+1) by omega,pow_add,← mul_assoc,← mul_pow,hv,one_pow,one_mul]
 change a*(D u*F-(k:Series)*u*D F)*F^(3-k)*v^4=D (a*u*v^k)
 rw [mul_assoc (a*(D u*F-(k:Series)*u*D F)),hcancel,dMul,dMul,ha,hp,mul_zero,add_zero,pow_succ]
 linear_combination a*D u*v^k*hv
private lemma column_ct (a:Series) (ha:∀ w,logTorus w a=0)
   (k:ℕ) (hk:k≤3) (e:Lxyz) (i:Bool) :
   ct (a*value (column k e i)*(↑familyUnit⁻¹:Series)^4)=0:=by
 let p:=equivariant e i
 let w:=if i then CartierResidue.yExp else CartierResidue.xExp
 let w':=if i then CartierResidue.zExp else CartierResidue.xExp
 let b:=Form.sub (Form.mul (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) p) family)
   (Form.scale k (Form.mul p (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) family)))
 have hlog:w.comp xyz=if i then SparseLaurent.yExp else SparseLaurent.xExp:=by cases i <;> rfl
 have hb:value b=logTorus w (value p)*value family-
     (k:Series)*value p*logTorus w (value family):=by
   simp only [b,value_sub,value_mul,value_scale,Int.cast_natCast,log_value,hlog]
   ring
 have hb':value (subst swapYZ b)=logTorus w' (value (subst swapYZ p))*value family-
     (k:Series)*value (subst swapYZ p)*logTorus w' (value family):=by
   simp only [b,Form.sub,Form.scale,Form.constant,subst,map_zero,value_add,value_mul,value_atom_zero,
     Int.cast_natCast,swap_deriv,swap_family,← log_value,w']
   ring
 change ct (a*value (Form.mul (if i || e.2.1 != e.2.2 then Form.add b (subst swapYZ b) else b)
   (Form.pow family (3-k)))*(↑familyUnit⁻¹:Series)^4)=0
 split_ifs
 · simp only [value_mul,value_pow,value_add,mul_add,add_mul,map_add,hb,hb',← mul_assoc]
   rw [exact_pole _ _ _ (ha w) k hk,exact_pole _ _ _ (ha w') k hk,ct_logTorus,ct_logTorus,add_zero]
 · simp only [value_mul,value_pow,hb]
   have he:=congrArg ct (exact_pole (logTorus w) a (value p) (ha w) k hk)
   rw [ct_logTorus] at he
   simpa only [mul_assoc] using he
private lemma witness_bound:∀ x ∈ witnesses,x.1≤3:=by decide +kernel
theorem right_residue_zero (a:Series) (ha:∀ w,logTorus w a=0) :
   ct (a*value rightSide*(↑familyUnit⁻¹:Series)^4)=0:=by
 let I:Series →+ LaurentSeries ℤ:={
   toFun x:=ct ((a*2)*x*(↑familyUnit⁻¹:Series)^4)
   map_zero':=by simp
   map_add' x y:=by simp [mul_add,add_mul]
 }
 simp only [rightSide,value_scale,Int.cast_ofNat,value_sum,List.map_map,← mul_assoc]
 change I (List.map _ witnesses).sum=0
 rw [map_list_sum,List.map_map]
 apply List.sum_eq_zero
 intro y hy
 obtain ⟨⟨k,e,i,cs⟩,hx,rfl⟩:=List.mem_map.mp hy
 change ct ((a*2)*value (Form.mul (polynomialAt (Form.sub parameter (constant 3)) cs) (column k e i))*_)=0
 rw [value_mul,← mul_assoc]
 apply column_ct _ _ k (witness_bound _ hx) e i
 intro w
 have h2:logTorus w (2:Series)=0:=(logTorus w).map_natCast 2
 simp only [dMul,h2,ha,value_polynomialAt,mul_zero,add_zero]
theorem symmetrized_residue_zero :
   ct ((t:Series)^6*value (symSum thetaTarget)*(↑familyUnit⁻¹:Series)^4)=0:=by
 let a:Series:=(t:Series)^6*(↑cUnit⁻¹:Series)
 have ha (w:XYZ →+ ℤ):logTorus w a=0:=by
   have ht:logTorus w (t:Series)=0:=by
     have h:=(logTorus w).leibniz_of_mul_eq_one
       (show (t:Series)*(↑t⁻¹:Series)=1 by rw [← Units.val_mul,mul_inv_cancel,Units.val_one])
     rw [h,log_t_inv,smul_zero]
   have hc:logTorus w (↑cUnit⁻¹:Series)=0:=by
     have h:=(logTorus w).leibniz_of_mul_eq_one
       (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one])
     rw [h,log_c,smul_zero]
   simp only [a,dMul,dPow,ht,hc,mul_zero,add_zero]
 have hr:=right_residue_zero a ha
 have he:value leftSide=value rightSide:=congrArg specialize PFCertificate.identity
 rw [←he,leftSide,value_mul,value_parameter] at hr
 have hc:(↑cUnit⁻¹:Series)*(cUnit:Series)=1:=by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 have hac:a*(cUnit:Series)=(t:Series)^6:=by
   change ((t:Series)^6*(↑cUnit⁻¹:Series))*(cUnit:Series)=_
   rw [mul_assoc,hc,mul_one]
 rwa [← mul_assoc a (cUnit:Series),hac] at hr
end A329105.CuspSeries
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open scoped PowerSeries
private lemma coeff_lower (q:Coeff⟦X⟧) (n:ℤ) (hn:n<0):(ins q).coeff n=0:=by
 rw [ins,HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_notin_image_support]
 rintro ⟨i,hi,he⟩
 change (i:ℤ)=n at he
 omega
private lemma coeff_iterate (q:Series) (k:ℕ) (n:ℤ) :
   ((eulerDeriv^[k] q).coeff n).coeff 0=n^k*(q.coeff n).coeff 0:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Function.iterate_succ_apply']
   change ((euler (eulerDeriv^[k] q)).coeff n).coeff 0=_
   rw [coeff_euler,zsmul_eq_mul,coeff_int_mul,ih,pow_succ',mul_assoc]
lemma coeff_times_t (q:Series) (j:ℕ) (a:ℤ) (n:ℤ) :
   ((((a:Series)*(t:Series)^j*q).coeff n).coeff 0)=a*(q.coeff (n-j)).coeff 0:=by
 have ha:(a:Series)=HahnSeries.single 0 (a:Coeff) :=
   (map_intCast (HahnSeries.C:Coeff →+* Series) a).symm
 have ht:(t:Series)^j=HahnSeries.single (j:ℤ) (1:Coeff):=by
   rw [← ins_X,← map_pow]
   exact HahnSeries.ofPowerSeries_X_pow _
 rw [ha,ht,mul_assoc,HahnSeries.coeff_single_zero_mul,HahnSeries.coeff_single_mul,one_mul,coeff_int_mul]
theorem operator_constant_term (q:Coeff⟦X⟧) (n:ℕ) :
   (ct (seriesOperator (ins q))).coeff n=PowerSeries.coeff n (PeriodEquation.applyOperator (ctPS q)):=by
 simp only [coeff_ct,seriesOperator,HahnSeries.coeff_sum,map_sum,
   PeriodEquation.applyOperator,PeriodEquation.row]
 apply Finset.sum_congr rfl
 intro j _
 rw [PowerSeries.coeff_X_pow_mul']
 by_cases hj:j.val≤n
 · rw [if_pos hj,map_sum]
   apply Finset.sum_congr rfl
   intro k _
   rw [coeff_times_t,coeff_iterate,PowerSeries.coeff_C_mul,PeriodEquation.coeff_iterate_euler,coeff_ctPS]
   have he:(n:ℤ)-(j.val:ℤ)=(↑(n-j.val):ℤ):=(Int.natCast_sub hj).symm
   rw [he,show (ins q).coeff (↑(n-j.val):ℤ)=PowerSeries.coeff (n-j.val) q from HahnSeries.ofPowerSeries_apply_coeff _ _]
   simp only [Int.cast_id]
 · rw [if_neg hj]
   apply Finset.sum_eq_zero
   intro k _
   rw [coeff_times_t,coeff_iterate,coeff_lower q _ (by omega)]
   simp
theorem period_equation_of_cusp_operator (h:ct (seriesOperator (ins psi))=0) :
   PeriodEquation.applyOperator period=0:=by
 apply PowerSeries.ext
 intro n
 rw [period,← operator_constant_term,h,HahnSeries.coeff_zero,map_zero]
theorem period_equation_of_symmetry
   (h:ct ((t:Series)^6*value (PFCertificate.symSum PFCertificate.thetaTarget)*
       (↑familyUnit⁻¹:Series)^4)=(16:ℕ) • ct (seriesOperator (ins psi))) :
   PeriodEquation.applyOperator period=0:=by
 apply period_equation_of_cusp_operator
 rw [symmetrized_residue_zero] at h
 ext1; funext n
 have he:=congrArg (HahnSeries.coeff.addMonoidHom (R:=ℤ) n) h
 rw [map_zero,map_nsmul,nsmul_eq_mul] at he
 have hn:(16:ℤ)≠0:=by decide
 exact (mul_eq_zero.mp he.symm).resolve_left hn
end A329105.CuspSeries
end
section
namespace A329105.CuspSymmetry
open AddMonoidAlgebra CartierResidue CuspSeries PFCertificate
open PackedLaurent (Form)
open PackedLaurent.Form
open SparseLaurent (Exp paramExp)
private def error (s:Exp →+ Exp):=Form.sub (subst s family) family
private theorem equal_of_bounds (s:Exp →+ Exp) (hr:radius (error s) ≤ 4)
   (hm:mass (error s) < ((2:ℤ)^bits).natAbs) (hp:pack2 bits (error s)=0) :
   denotation (subst s family)=denotation family:=by
 rw [pack2_eq] at hp
 have hz:=zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) _ hr hm hp
 change denotation (subst s family)+(single 0 (-1):Laurent Exp)*denotation family=0 at hz
 have h:(single 0 (-1):Laurent Exp)= -1:=by rw [single_neg]; rfl
 rw [h,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
private lemma flip_denotation (x y z:Bool):denotation (subst (flip x y z) family)=denotation family:=by
 cases x <;> cases y <;> cases z <;> apply equal_of_bounds <;> decide +kernel
theorem flip_family (x y z:Bool):value (subst (flip x y z) family)=value family :=
 congrArg specialize (flip_denotation x y z)
private def shift (y z:Bool):Exp →+ ℤ :=
 (if y then SparseLaurent.yExp else 0)+(if z then PackedLaurent.Form.zExp else 0)
private theorem exponent_shift (x y z:Bool) (e:Exp) :
   paramExp (flip x y z e)=paramExp e+shift y z e:=by
 cases y <;> cases z <;>
   simp [paramExp,PFCertificate.flip,shift,SparseLaurent.yExp,PackedLaurent.Form.zExp,add_assoc]
theorem parameter_chain_rule (x y z:Bool) (g:Form) :
   value (logDiff paramExp (subst (flip x y z) g)) =
     value (subst (flip x y z) (logDiff paramExp g)) +
     value (subst (flip x y z) (logDiff (shift y z) g)):=by
 induction g with
 | atom e n =>
   simp only [subst,logDiff,atom_value,exponent_shift,Int.cast_add,Int.cast_mul]
   ring
 | add g h hg hh => simp only [subst,logDiff,value_add,hg,hh]; abel
 | mul g h hg hh => simp only [subst,logDiff,value_add,value_mul,hg,hh]; ring
private lemma subst_logDiff (s:Exp →+ Exp) (w:Exp →+ ℤ) (g:Form) :
   subst s (logDiff (w.comp s) g)=logDiff w (subst s g):=by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma logPoly_sub (u v:Exp →+ ℤ) (g:Laurent Exp) :
   logPoly (u-v) g=logPoly u g-logPoly v g:=by
 ext e
 simp [sub_mul,coeff_sub,Finsupp.sub_apply]
theorem parameter_chain_rule_shifted (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s) (g:Form) :
   value (logDiff paramExp (subst s g)) =
     value (subst s (logDiff paramExp g))-logTorus w (value (subst s g)):=by
 rw [← subst_logDiff s paramExp,log_value,← subst_logDiff s (w.comp xyz),hs]
 simp only [value,denote_subst,denote_logDiff,logPoly_sub,map_sub]
private noncomputable def factor:Series:=(4-(cUnit:Series))*(↑cUnit⁻¹:Series)
private lemma log_factor (w:XYZ →+ ℤ):logTorus w factor=0:=by
 have h:logTorus w (↑cUnit⁻¹:Series)=0:=by
   rw [(logTorus w).leibniz_of_mul_eq_one
     (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]),log_c,smul_zero]
 have h4:logTorus w (4:Series)=0:=(logTorus w).map_natCast 4
 simp only [factor,Derivation.leibniz,smul_eq_mul,h,h4,map_sub,log_c,mul_zero,add_zero,sub_zero]
noncomputable def transformedEuler (w:XYZ →+ ℤ):Derivation ℤ Series Series :=
 eulerDeriv+factor • logTorus w
theorem transformedEuler_value (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s) (g:Form) :
   transformedEuler w (value (subst s g))=factor*value (subst s (logDiff paramExp g)):=by
 simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
   euler_value,parameter_chain_rule_shifted s w hs,factor]
 ring
@[simp] private lemma val_mul_subst (s:Exp →+ Exp) (g h:Form) :
   value (subst s (Form.mul g h))=value (subst s g)*value (subst s h):=by
 rw [subst,value_mul]
@[simp] private lemma val_constant_subst (s:Exp →+ Exp) (n:ℤ) :
   value (subst s (Form.constant n))=(n:Series):=by
 rw [Form.constant,subst,map_zero]
 exact value_constant n
@[simp] private lemma val_scale_subst (s:Exp →+ Exp) (n:ℤ) (g:Form) :
   value (subst s (Form.scale n g))=(n:Series)*value (subst s g):=by
 simp only [Form.scale,val_mul_subst,val_constant_subst]
@[simp] private lemma val_sub_subst (s:Exp →+ Exp) (g h:Form) :
   value (subst s (Form.sub g h))=value (subst s g)-value (subst s h):=by
 simp only [Form.sub,subst,value_add,val_scale_subst]
 ring
@[simp] private lemma val_pow_subst (s:Exp →+ Exp) (g:Form) (k:ℕ) :
   value (subst s (Form.pow g k))=value (subst s g)^k:=by
 induction k with
 | zero => simp [Form.pow]
 | succ k ih => simp only [Form.pow,val_mul_subst,ih,pow_succ']
private lemma val_param_subst (s:Exp →+ Exp) (hs:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j)) :
   value (subst s parameter)=(cUnit:Series):=by
 rw [show subst s parameter=parameter by simp only [parameter,subst,hs],value_parameter]
private lemma val_deriv_subst (s:Exp →+ Exp) (hs:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j)) (g:Form) :
   value (subst s (derivParam g))=(↑cUnit⁻¹:Series)*value (subst s (logDiff paramExp g)):=by
 have ho:(single ((0,0,0):XYZ) (1:ℤ):Coeff)=1:=rfl
 have hc:=map_one (HahnSeries.C:Coeff →+* Series)
 simp only [derivParam,subst,hs,value_mul,atom_value,Int.cast_one,one_mul,zpow_neg_one,ho,hc]
private lemma dMul (D:Derivation ℤ Series Series) (a b:Series):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D:Derivation ℤ Series Series) (a:Series) (n:ℕ) :
   D (a^n)=(n:Series)*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
theorem transformed_numerator (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j))
   (hf:value (subst s family)=value family) (n:ℕ) :
   value (subst s (thetaNumerator n))=value family^(n+1)*((transformedEuler w)^[n] (ins psi)):=by
 have hl:value (subst s lambda)=value lambda:=by
   simp only [lambda,val_mul_subst,val_pow_subst,val_sub_subst,val_param_subst s hc,val_constant_subst,
     value_mul,value_pow,value_sub,value_parameter,value_constant]
 induction n with
 | zero =>
   simp only [thetaNumerator,val_scale_subst,hl,Nat.zero_add,pow_one,Function.iterate_zero_apply]
   linear_combination -psi_matches_certificate
 | succ n ih =>
   have h₀ (g:Form):(4-(cUnit:Series))*value (subst s (derivParam g)) =
       transformedEuler w (value (subst s g)):=by
     rw [val_deriv_subst s hc,transformedEuler_value s w hs,factor,mul_assoc]
   simp only [thetaNumerator,val_mul_subst,val_sub_subst,val_constant_subst,
     val_param_subst s hc,val_scale_subst,Int.cast_ofNat]
   push_cast
   calc
     _=transformedEuler w (value (subst s (thetaNumerator n)))*value family-
         ((n:Series)+1)*value (subst s (thetaNumerator n))*transformedEuler w (value family):=by
       rw [←hf]
       linear_combination value (subst s family)*h₀ (thetaNumerator n) -
         ((n:Series)+1)*value (subst s (thetaNumerator n))*h₀ family
     _=_:=by
       rw [ih,dMul,dPow,Nat.add_sub_cancel,Function.iterate_succ_apply',pow_succ (value family) (n+1)]
       push_cast
       ring
@[simp] theorem ct_euler_coeff (s:Series) (n:ℤ) :
   (ct (eulerDeriv s)).coeff n=n*(ct s).coeff n:=by
 change ((euler s).coeff n).coeff 0=n*(s.coeff n).coeff 0
 rw [coeff_euler,zsmul_eq_mul,coeff_int_mul]
theorem ct_iterate_transformed (w:XYZ →+ ℤ) (r:ℕ) (g:Series) :
   ct (((transformedEuler w)^[r]) g)=ct (eulerDeriv^[r] g):=by
 have hz (q:Series):ct (factor*logTorus w q)=0:=by
   have h:=(logTorus w).leibniz factor q
   rw [log_factor,smul_zero,add_zero,smul_eq_mul] at h
   rw [←h,ct_logTorus]
 induction r with
 | zero => rfl
 | succ r ih =>
   rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
   ext1; funext n
   simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
     map_add,hz,add_zero,ct_euler_coeff]
   exact congrArg (fun q:LaurentSeries ℤ => n*q.coeff n) ih
private lemma subst_comp (s u:Exp →+ Exp) (g:Form):subst s (subst u g)=subst (s.comp u) g:=by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,hg,hh]
 | mul g h hg hh => simp only [subst,hg,hh]
private lemma val_sum_subst (s:Exp →+ Exp) (gs:List Form) :
   value (subst s (Form.sum gs))=(gs.map fun g=>value (subst s g)).sum:=by
 induction gs with
 | nil => simp [Form.sum]
 | cons g gs ih =>
   change value (Form.add (subst s g) (subst s (Form.sum gs)))=_
   rw [value_add,ih,List.map_cons,List.sum_cons]
private lemma transformed_term (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j))
   (hf:value (subst s family)=value family) :
   ct ((t:Series)^6*value (subst s thetaTarget)*(↑familyUnit⁻¹:Series)^4) =
     ct (seriesOperator (ins psi)):=by
 have h₀ (j:Fin 7):(t:Series)^6*((cUnit:Series)-4)^(6-j.val)=(t:Series)^j.val:=by
   have hj:j.val≤6:=by omega
   rw [show (6:ℕ)=j.val+(6-j.val) by omega,pow_add,
     show j.val+(6-j.val)-j.val=6-j.val by omega,mul_assoc,←mul_pow,tc4,one_pow,mul_one]
 have huv:value family*(↑familyUnit⁻¹:Series)=1:=by
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have h₁ (k:Fin 4):value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4=1:=by
   rw [← pow_add,show k.val+1+(3-k.val)=4 by omega,←mul_pow,huv,one_pow]
 ext1; funext n
 simp only [coeff_ct,thetaTarget,val_sum_subst,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
   seriesOperator,Finset.mul_sum,Finset.sum_mul,HahnSeries.coeff_sum,map_sum]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 split_ifs with h
 · simp [h]
 · simp only [val_scale_subst,val_mul_subst,val_pow_subst,val_param_subst s hc,val_sub_subst,val_constant_subst,Int.cast_ofNat,
     hf,transformed_numerator s w hs hc hf]
   have he:(t:Series)^6*((PeriodEquation.operator j k:Series)*
       (value family^(k.val+1)*((transformedEuler w)^[k.val] (ins psi))*value family^(3-k.val)*
         ((cUnit:Series)-4)^(6-j.val)))*(↑familyUnit⁻¹:Series)^4 =
       (PeriodEquation.operator j k:Series)*(t:Series)^j.val*((transformedEuler w)^[k.val] (ins psi)):=by
     calc
       _=((t:Series)^6*((cUnit:Series)-4)^(6-j.val)) *
           (value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4) *
           ((PeriodEquation.operator j k:Series)*((transformedEuler w)^[k.val] (ins psi))):=by ring
       _=_:=by rw [h₀,h₁]; ring
   rw [he,coeff_times_t,coeff_times_t]
   exact congrArg (fun q:LaurentSeries ℤ => PeriodEquation.operator j k*q.coeff (n-j.val))
     (ct_iterate_transformed w k.val (ins psi))
private lemma transformed_term_concrete (sw x y z:Bool) :
   ct ((t:Series)^6*value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget)*
       (↑familyUnit⁻¹:Series)^4)=ct (seriesOperator (ins psi)):=by
 let w:=(if y then (if sw then CartierResidue.zExp else CartierResidue.yExp) else 0)+
   (if z then (if sw then CartierResidue.yExp else CartierResidue.zExp) else 0)
 apply transformed_term _ w
 · ext e
   cases sw <;> cases y <;> cases z <;>
     simp [w,paramExp,PFCertificate.flip,sg,swapYZ,xyz,CartierResidue.yExp,CartierResidue.zExp,sub_eq_add_neg,add_assoc] <;> ring
 · intro j
   cases sw <;> cases x <;> cases y <;> cases z <;> simp [PFCertificate.flip,sg,swapYZ]
 · cases sw
   · exact flip_family x y z
   · change value (subst (swapYZ.comp (flip x y z)) family)=value family
     rw [← subst_comp]
     apply congrArg specialize
     rw [denote_subst,flip_denotation x y z,← denote_subst]
     apply equal_of_bounds <;> decide +kernel
theorem period_equation:PeriodEquation.applyOperator period=0:=by
 apply period_equation_of_symmetry
 let M:Series →+ LaurentSeries ℤ:={
   toFun x:=ct ((t:Series)^6*x*(↑familyUnit⁻¹:Series)^4)
   map_zero':=by simp
   map_add' x y:=by simp [mul_add,add_mul]
 }
 change M (value (symSum thetaTarget))=_
 simp only [symSum,value_add,map_add,value_sum,val_sum_subst,map_list_sum,List.map_map]
 have h (sw x y z:Bool):M (value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget))=
     ct (seriesOperator (ins psi)):=transformed_term_concrete sw x y z
 have h₀ (x y z:Bool):=h false x y z
 have h₁ (x y z:Bool):=h true x y z
 simp only [Bool.false_eq_true,if_false] at h₀
 simp only [if_true] at h₁
 simp only [Function.comp_apply,subst_comp,h₀,h₁,signs,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
   List.nil_append,List.cons_append,List.append_nil,List.sum_cons,List.sum_nil]
 abel
end A329105.CuspSymmetry
end
section
namespace A329105.PeriodCorrespondence
open PowerSeries
open scoped PowerSeries
noncomputable def H:ℚ⟦X⟧:=PowerSeries.map (Int.castRingHom ℚ) CuspSeries.period
private theorem H_eq:PeriodEquation.applyOperator H=0:=by
 let i:=Int.castRingHom ℚ
 have he (f:ℤ⟦X⟧) (n:ℕ):map i ((PeriodEquation.euler (R:=ℤ))^[n] f)=
     (PeriodEquation.euler (R:=ℚ))^[n] (map i f):=by
   ext j
   simp only [coeff_map,PeriodEquation.coeff_iterate_euler,map_mul,map_pow,map_natCast]
 have heq:=congrArg (map i) CuspSymmetry.period_equation
 change PeriodEquation.applyOperator (map i CuspSeries.period)=0
 simp only [PeriodEquation.applyOperator,PeriodEquation.row,map_sum,map_pow,map_mul,map_X,map_intCast,he,map_zero] at heq ⊢
 exact heq
private theorem H_const:constantCoeff H=1:=by
 rw [← coeff_zero_eq_constantCoeff_apply,H,coeff_map,coeff_zero_eq_constantCoeff_apply,CuspSeries.constant_period,map_one]
theorem correspondence :
   CurveCoordinates.inL (CurveRelation.G CurveCusp.t)*CurveCoordinates.inL (subst CurveCusp.t H)*
     LaurentDerivative.diff (CurveCoordinates.inL CurveCusp.s) =
   2*CurveCoordinates.inL (CurveRelation.G CurveCusp.s)*CurveCoordinates.inL (subst CurveCusp.s H)*
     LaurentDerivative.diff (CurveCoordinates.inL CurveCusp.t) :=
 CurveRelation.relation H H_eq H_const
theorem logarithmic_correspondence :
   LaurentDerivative.diff (CurveCoordinates.inL CurveCusp.s)*CurveRelation.logarithmic H CurveCusp.s-
     LaurentDerivative.diff (CurveCoordinates.inL CurveCusp.t)*CurveRelation.logarithmic H CurveCusp.t =
   LaurentDerivative.diff CurveRelation.slope/CurveRelation.slope+
     LaurentDerivative.diff (CurveCoordinates.inL CurveCusp.t)*PeriodOperator.P (CurveCoordinates.inL CurveCusp.t)-
     LaurentDerivative.diff (CurveCoordinates.inL CurveCusp.s)*PeriodOperator.P (CurveCoordinates.inL CurveCusp.s) :=
 CurveRelation.logarithmic_relation H H_eq H_const
end A329105.PeriodCorrespondence
end
section
namespace A329105.PeriodCurve
open Polynomial
variable {K:Type*}
noncomputable def tail [CommRing K]:K[X]:=(X+1)*(X^2+2*X+17)
noncomputable def delta [CommRing K]:K[X]:=(X-C 7)*tail
variable [Field K]
private lemma eval_tail:(tail:K[X]).eval 7=640:=by
 simp [tail,eval_mul,eval_add,eval_pow]
 norm_num
private lemma delta_ne (h:(640:K)≠0):(delta:K[X])≠0:=by
 apply mul_ne_zero (X_sub_C_ne_zero 7)
 intro hz
 have he:=eval_tail (K:=K)
 rw [hz,eval_zero] at he
 exact h he.symm
private lemma delta_valuation (h:(640:K)≠0):rootMultiplicity (7:K) delta=1:=by
 have hm:=delta_ne h
 unfold delta at hm ⊢
 rw [rootMultiplicity_mul hm,rootMultiplicity_X_sub_C_self,
   rootMultiplicity_eq_zero (show ¬ IsRoot (tail:K[X]) 7 by simpa [IsRoot,eval_tail] using h),add_zero]
theorem no_square_relation (h:(640:K)≠0) (A B:K[X])
   (he:A^2=delta*B^2):A=0 ∧ B=0:=by
 by_cases hb:B=0
 · subst B
   simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,pow_eq_zero_iff] at he
   exact ⟨he,rfl⟩
 have he₀:=mul_ne_zero (delta_ne h) (pow_ne_zero 2 hb)
 have ha:A≠0:=fun hA => he₀ (by simp [← he,hA])
 have hr:=congrArg (rootMultiplicity (7:K)) he
 rw [pow_two A,pow_two B,rootMultiplicity_mul (mul_ne_zero ha ha),
   rootMultiplicity_mul (mul_ne_zero (delta_ne h) (mul_ne_zero hb hb)),delta_valuation h,
   rootMultiplicity_mul (mul_ne_zero hb hb)] at hr
 omega
theorem expansion_detection {L:Type*} [CommRing L] [IsDomain L] (ev:K[X] →+* L)
   (hi:Function.Injective ev) (h:(640:K)≠0) (u:L) (hu:u^2=ev delta)
   (A B:K[X]) (he:ev A+ev B*u=0):A=0 ∧ B=0:=by
 apply no_square_relation h
 apply hi
 simp only [map_mul,map_pow,← hu]
 linear_combination (ev A-ev B*u)*he
theorem expansion_detection_mod_prime (p:ℕ) [hp:Fact p.Prime] (h5:5<p)
   {L:Type*} [CommRing L] [IsDomain L] (ev:(ZMod p)[X] →+* L)
   (hi:Function.Injective ev) (u:L) (hu:u^2=ev delta)
   (A B:(ZMod p)[X]) (he:ev A+ev B*u=0):A=0 ∧ B=0:=by
 have h:(640:ZMod p)≠0:=by
   change (↑(640:ℕ):ZMod p)≠0
   intro hz
   have hd:=(ZMod.natCast_eq_zero_iff 640 p).mp hz
   rw [show (640:ℕ)=2^7*5 by decide] at hd
   rcases hp.out.dvd_mul.mp hd with h₂|h₅
   · have h':=Nat.le_of_dvd (by decide:0<2) (hp.out.dvd_of_dvd_pow h₂)
     omega
   · have h':=Nat.le_of_dvd (by decide:0<5) h₅
     omega
 exact expansion_detection ev hi h u hu A B he
end A329105.PeriodCurve
end
section
namespace A329105.CurveReduction
open LaurentDerivative Polynomial
open scoped PowerSeries
noncomputable section
section Integral
variable {K:Type*} [CommRing K]
def expansion:K[X] →+* LaurentSeries K:=Polynomial.eval₂RingHom HahnSeries.C vneg
lemma expansion_coeff (f:K[X]) (n:ℕ):(expansion f).coeff (-(n:ℤ))=f.coeff n:=by
 induction f using Polynomial.induction_on' with
 | add a b ha hb => simp only [map_add,HahnSeries.coeff_add,coeff_add,ha,hb]
 | monomial m a =>
   rw [expansion,Polynomial.coe_eval₂RingHom,eval₂_monomial,HahnSeries.C_apply,vneg,
     HahnSeries.single_pow,HahnSeries.single_mul_single,coeff_monomial,HahnSeries.coeff_single]
   simp only [one_pow,mul_one,zero_add,nsmul_eq_mul,mul_neg,mul_one,neg_inj]
   split_ifs with hp hq hq
   · rfl
   · omega
   · omega
   · rfl
lemma expansion_injective:Function.Injective (expansion (K:=K)):=by
 intro a b hab
 ext n
 rw [← expansion_coeff a n,← expansion_coeff b n,hab]
def cuspU (half:K):LaurentSeries K:=ins (CurveCusp.w half)*vneg^2
end Integral
section Equation
variable {K:Type*} [CommRing K]
lemma cuspU_sq' (half:K) (hhalf:(2:K)*half=1):(cuspU half)^2=expansion (PeriodCurve.delta:K[X]):=by
 have hw:=congrArg LaurentDerivative.ins (CurveCusp.w_sq half hhalf)
 simp only [CurveCusp.cuspPoly,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,ins_X] at hw
 rw [cuspU,mul_pow,hw,←pow_mul]
 simp only [PeriodCurve.delta,PeriodCurve.tail,expansion,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,
   Polynomial.coe_eval₂RingHom,eval₂_X]
 let a:LaurentSeries K:=v
 let b:LaurentSeries K:=vneg
 have hab:a*b=1:=v_mul_vneg
 have ha:(1-7*a)*b=b-7:=by linear_combination -7*hab
 have hb:(1+a)*b=b+1:=by linear_combination hab
 have hc:(1+2*a+17*a^2)*b^2=b^2+2*b+17:=by
   linear_combination (2*b+17*(a*b+1))*hab
 change (1-7*a)*(1+a)*(1+2*a+17*a^2)*b^4=(b-7)*((b+1)*(b^2+2*b+17))
 rw [← ha,← hb,← hc]
 ring
end Equation
theorem detect_mod_prime (p:ℕ) [hp:Fact p.Prime] (h5:5<p)
   (A B:(ZMod p)[X]) (he:expansion A+expansion B*cuspU ((2:ZMod p)⁻¹)=0):A=0 ∧ B=0:=by
 apply PeriodCurve.expansion_detection_mod_prime p h5 expansion expansion_injective (cuspU ((2:ZMod p)⁻¹)) _ A B he
 apply cuspU_sq'
 apply mul_inv_cancel₀
 intro hz
 change (↑(2:ℕ):ZMod p)=0 at hz
 have hd:=(ZMod.natCast_eq_zero_iff 2 p).mp hz
 have h:=Nat.le_of_dvd (by decide:0<2) hd
 omega
section Precision
variable {R S:Type*} [CommRing R] [CommRing S]
private def reduction (f:R →+* S):LaurentSeries R →+* LaurentSeries S where
 toFun x:=x.map f
 map_zero':=by ext1; funext n; simp [HahnSeries.map_coeff]
 map_add' x y:=by ext1; funext n; simp [HahnSeries.map_coeff,HahnSeries.coeff_add]
 map_one':=HahnSeries.map_one f.toMonoidWithZeroHom
 map_mul' x y:=HahnSeries.map_mul f.toNonUnitalRingHom
private lemma red_vneg (f:R →+* S):reduction f vneg=vneg:=by
 change ((HahnSeries.single (-1) 1:LaurentSeries R).map f.toZeroHom)=HahnSeries.single (-1) 1
 rw [HahnSeries.map_single]
 exact congrArg (HahnSeries.single (-1)) (map_one f)
private lemma red_C (f:R →+* S) (x:R):reduction f (HahnSeries.C x)=HahnSeries.C (f x):=by
 change ((HahnSeries.single 0 x:LaurentSeries R).map f)=_
 exact HahnSeries.map_single f.toZeroHom
private lemma red_expansion (f:R →+* S) (P:R[X]) :
   reduction f (expansion P)=expansion (P.map f):=by
 induction P using Polynomial.induction_on' with
 | add a b ha hb => simp only [map_add,Polynomial.map_add,ha,hb]
 | monomial n a =>
   simp only [expansion,Polynomial.coe_eval₂RingHom,eval₂_monomial,Polynomial.map_monomial,
     map_mul,map_pow,red_C,red_vneg]
private lemma red_ins (f:R →+* S) (x:PowerSeries R) :
   reduction f (ins x)=ins (PowerSeries.map f x):=by
 ext1; funext n
 change f ((ins x).coeff n)=(ins (PowerSeries.map f x)).coeff n
 by_cases hn:0≤n
 · lift n to ℕ using hn
   simp only [ins,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_map]
 · rw [ins_coeff_neg _ _ (by omega),ins_coeff_neg _ _ (by omega),map_zero]
private lemma red_cusp (f:R →+* S) (half:R):reduction f (cuspU half)=cuspU (f half):=by
 have hw:PowerSeries.map f (CurveCusp.w half)=CurveCusp.w (f half):=by
   simp only [CurveCusp.w,map_neg,CurveCusp.root_map,CurveCusp.cuspPoly,map_mul,map_add,map_sub,
     map_one,PowerSeries.map_X,map_ofNat,map_pow]
 simp only [cuspU,map_mul,map_pow,red_ins,red_vneg,hw]
theorem detect_pow [IsDomain R] (p:ℕ) [Fact p.Prime] (h5:5<p)
   (red:R →+* ZMod p) (q half:R) (hq:q≠0) (hhalf:(2:R)*half=1)
   (hk:∀ a:R,red a=0 ↔ q ∣ a) (A B:R[X]) (r:ℕ)
   (hd:(HahnSeries.C q)^r ∣ expansion A+expansion B*cuspU half) :
   (Polynomial.C q)^r ∣ A ∧ (Polynomial.C q)^r ∣ B:=by
 have h2:(2:ZMod p)*red half=1:=by
   have H:=congrArg red hhalf
   simpa only [map_mul,map_one,map_ofNat] using H
 have hi:red half=(2:ZMod p)⁻¹:=by
   have hne:(2:ZMod p)≠0:=by intro H; rw [H,zero_mul] at h2; exact zero_ne_one h2
   apply mul_left_cancel₀ hne
   rw [h2,mul_inv_cancel₀ hne]
 have hRed:red q=0:=(hk q).mpr (dvd_refl q)
 have hC:∀ a:R,expansion (Polynomial.C a)=HahnSeries.C a:=by
   intro a
   rw [expansion,Polynomial.coe_eval₂RingHom,eval₂_C]
 induction r generalizing A B with
 | zero => simp
 | succ r ih =>
   have he:=(dvd_pow_self (HahnSeries.C q) (by omega:r+1≠0)).trans hd
   obtain ⟨x,hx⟩:=he
   have hr:=congrArg (reduction red) hx
   simp only [map_add,map_mul,red_expansion,red_cusp,hi,red_C,hRed,map_zero,zero_mul] at hr
   obtain ⟨ha,hb⟩:=detect_mod_prime p h5 _ _ hr
   have cd:∀ F:R[X],F.map red=0 → Polynomial.C q ∣ F:=by
     intro F hF
     apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
     intro j
     apply (hk _).mp
     rw [← Polynomial.coeff_map,hF,Polynomial.coeff_zero]
   obtain ⟨A',hA⟩:=cd A ha
   obtain ⟨B',hB⟩:=cd B hb
   rw [hA,hB,map_mul,map_mul,hC,mul_assoc,←mul_add,pow_succ'] at hd
   have hNZ:(HahnSeries.C q:LaurentSeries R)≠0:=HahnSeries.C_ne_zero hq
   have hd':(HahnSeries.C q)^r ∣ expansion A'+expansion B'*cuspU half :=
     (mul_dvd_mul_iff_left hNZ).mp hd
   obtain ⟨hAr,hBr⟩:=ih A' B' hd'
   rw [pow_succ',hA,hB]
   exact ⟨mul_dvd_mul_left _ hAr,mul_dvd_mul_left _ hBr⟩
theorem diagonal_of_detected [IsDomain R] (p:ℕ) [Fact p.Prime] (h5:5<p)
   (red:R →+* ZMod p) (q half:R) (hq:q≠0) (hhalf:(2:R)*half=1)
   (hk:∀ a:R,red a=0 ↔ q ∣ a) (A B:R[X]) (r:ℕ)
   (hd:(HahnSeries.C q)^r ∣ expansion A+expansion B*cuspU half) :
   q^r ∣ A.eval (7:R):=by
 obtain ⟨⟨E,he⟩,_⟩:=detect_pow p h5 red q half hq hhalf hk A B r hd
 exact ⟨E.eval 7,by rw [he,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C]⟩
end Precision
theorem padic_ker (p:ℕ) [Fact p.Prime] (a:PadicInt p) :
   PadicInt.toZMod a=0 ↔ (p:PadicInt p) ∣ a:=by
 rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
private theorem padic_two (p:ℕ) [Fact p.Prime] (h5:5<p):IsUnit (2:PadicInt p):=by
 by_contra hn
 have hg:=(PadicInt.norm_lt_one_iff_dvd (2:PadicInt p)).mp (PadicInt.not_isUnit_iff.mp hn)
 have hz:=(padic_ker p 2).mpr hg
 change PadicInt.toZMod (↑(2:ℕ):PadicInt p)=0 at hz
 rw [map_natCast] at hz
 have h:=Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
 omega
def padicHalf (p:ℕ) [Fact p.Prime] (h5:5<p):PadicInt p:=↑((padic_two p h5).unit⁻¹)
theorem padicHalf_spec (p:ℕ) [Fact p.Prime] (h5:5<p):(2:PadicInt p)*padicHalf p h5=1:=by
 unfold padicHalf
 conv_lhs => lhs; rw [← (padic_two p h5).unit_spec]
 rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
theorem padic_diagonal (p:ℕ) [hp:Fact p.Prime] (h5:5<p) (A B:(PadicInt p)[X]) (r:ℕ)
   (hd:(HahnSeries.C (p:PadicInt p))^r ∣ expansion A+expansion B*cuspU (padicHalf p h5)) :
   (p:PadicInt p)^r ∣ A.eval (7:PadicInt p) :=
 diagonal_of_detected p h5 PadicInt.toZMod (p:PadicInt p) (padicHalf p h5)
   (Nat.cast_ne_zero.mpr hp.out.ne_zero) (padicHalf_spec p h5) (padic_ker p) A B r hd
end
end A329105.CurveReduction
end
section
namespace A329105.IntegralCorrespondence
open PowerSeries CurveIntegralChart CurveReduction
open scoped PowerSeries
noncomputable section
variable {R S:Type*} [CommRing R] [CommRing S]
def rad {U:Type*} [CommRing U] (x:U):=(1-x)*(1+4*x)*(1-5*x)
def gauge (half:R) (x:R⟦X⟧):R⟦X⟧:=x*CurveCusp.root (rad x) half
lemma gauge_sq (half:R) (hh:(2:R)*half=1) (x:R⟦X⟧) (hx:constantCoeff x=0) :
   gauge half x^2=x^2*rad x:=by
 rw [gauge,mul_pow,CurveCusp.root_sq _ (by simp [rad,hx]) _ hh]
def Relation (half:R) (hh:(2:R)*half=1):Prop :=
 gauge half (t half hh)*atBranch (t half hh) (t_const half hh) CuspSeries.period*derivative R (s half hh) =
 2*gauge half (s half hh)*atBranch (s half hh) (s_const half hh) CuspSeries.period*derivative R (t half hh)
private lemma map_derivative (φ:R →+* S) (f:R⟦X⟧) :
   map φ (derivative R f)=derivative S (map φ f):=by
 ext n; simp only [coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
private lemma map_gauge (φ:R →+* S) (half:R) (x:R⟦X⟧) :
   map φ (gauge half x)=gauge (φ half) (map φ x):=by
 simp only [gauge,rad,CurveCusp.root_map,map_mul,map_sub,map_one,map_add,map_ofNat]
private lemma map_chart_const (φ:R →+* S) (x:R⟦X⟧) (hx:constantCoeff x=0):constantCoeff (map φ x)=0:=by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hx,map_zero]
lemma map_atBranch (φ:R →+* S) (x:R⟦X⟧) (hx:constantCoeff x=0) (f:ℤ⟦X⟧) :
   map φ (atBranch x hx f)=atBranch (map φ x) (map_chart_const φ x hx) f:=by
 unfold atBranch
 simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
 rw [coe_substAlgHom,coe_substAlgHom]
 have he:=PowerSeries.map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' hx) (PowerSeries.map (Int.castRingHom R) f)
 change (map φ) (subst x ((map (Int.castRingHom R)) f))=subst ((map φ) x) ((map φ) ((map (Int.castRingHom R)) f)) at he
 rw [he]
 congr 1
 ext n
 simp only [coeff_map,Int.coe_castRingHom,map_intCast]
theorem relation_map_iff (φ:R →+* S) (half:R) (hh:(2:R)*half=1) (H:Function.Injective φ) :
   Relation half hh ↔ Relation (φ half) (map_half φ hh):=by
 unfold Relation
 rw [← (PowerSeries.map_injective φ H).eq_iff]
 simp only [map_mul,map_gauge,map_atBranch,map_derivative,map_t,map_s,map_ofNat]
theorem relation_map (φ:R →+* S) (half:R) (hh:(2:R)*half=1) (h:Relation half hh) :
   Relation (φ half) (map_half φ hh):=by
 unfold Relation at h ⊢
 simpa only [map_mul,map_gauge,map_atBranch,map_derivative,map_t,map_s,map_ofNat] using congrArg (map φ) h
private theorem rational:Relation (1/2:ℚ) (by norm_num):=by
 have h:=PeriodCorrespondence.correspondence
 unfold Relation
 simp only [atBranch,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,coe_substAlgHom,t_rat,s_rat]
 apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
 simp only [map_mul,map_ofNat]
 rw [LaurentDerivative.diff_ins,LaurentDerivative.diff_ins] at h
 exact h
theorem padic (p:ℕ) [Fact p.Prime] (h5:5<p):Relation (padicHalf p h5) (padicHalf_spec p h5):=by
 let φ:PadicInt p →+* Padic p:=PadicInt.Coe.ringHom
 apply (relation_map_iff φ _ (padicHalf_spec p h5) Subtype.coe_injective).mpr
 have hh:φ (padicHalf p h5)=(Rat.castHom (Padic p)) (1/2):=by
   have hl:=map_half φ (padicHalf_spec p h5)
   have hr:=map_half (Rat.castHom (Padic p)) (show (2:ℚ)*(1/2)=1 by norm_num)
   exact mul_left_cancel₀ (by norm_num:(2:Padic p)≠0) (hl.trans hr.symm)
 have he (x y:Padic p) (hx:2*x=1) (hy:2*y=1) (hxy:x=y):Relation y hy → Relation x hx:=by
   subst y
   exact id
 exact he _ _ _ _ hh (relation_map (Rat.castHom (Padic p)) _ (by norm_num) rational)
theorem mod_prime (p:ℕ) [Fact p.Prime] (h5:5<p) :
   Relation (PadicInt.toZMod (padicHalf p h5)) (map_half PadicInt.toZMod (padicHalf_spec p h5)) :=
 relation_map PadicInt.toZMod _ _ (padic p h5)
lemma atBranch_derivative (x:R⟦X⟧) (hx:constantCoeff x=0) (f:ℤ⟦X⟧) :
   derivative R (atBranch x hx f)=derivative R x*atBranch x hx (derivative ℤ f):=by
 simp only [atBranch_apply,derivative_subst (HasSubst.of_constantCoeff_zero' hx),map_derivative]
 ring
def num (t' s':R⟦X⟧):=t'^2*rad t'*(derivative R s')^2
def den (t' s':R⟦X⟧):=4*s'^2*rad s'*(derivative R t')^2
theorem relation_squared (half:R) (hh:(2:R)*half=1) (h:Relation half hh) :
   num (t half hh) (s half hh)* (atBranch (t half hh) (t_const half hh) CuspSeries.period)^2 =
   den (t half hh) (s half hh)* (atBranch (s half hh) (s_const half hh) CuspSeries.period)^2:=by
 unfold Relation at h
 have he:=congrArg (fun x:R⟦X⟧ => x^2) h
 simp only [mul_pow,gauge_sq half hh _ (t_const half hh),gauge_sq half hh _ (s_const half hh)] at he
 unfold num den
 linear_combination he
lemma squared_derivative {K:Type*} [CommRing K]
   (D:K → K) (hD:∀ a b,D (a*b)=a*D b+b*D a) (N Q Ht Hs:K) (hu:IsUnit Ht)
   (h:N*Ht^2=Q*Hs^2) :
   2*N*Q*(D Hs*Ht-D Ht*Hs)-(D N*Q-D Q*N)*Hs*Ht=0:=by
 have hd:=congrArg D h
 simp only [pow_two,hD] at hd
 apply hu.mul_right_cancel
 rw [zero_mul]
 linear_combination -(Q*Hs)*hd+(2*Q*D Hs+Hs*D Q)*h
theorem finite_cusp (half:R) (hh:(2:R)*half=1) (h:Relation half hh)
   (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤n) :
   let t':=t half hh
   let s':=s half hh
   let T:=atBranch t' (t_const half hh)
   let S:=atBranch s' (s_const half hh)
   let N:=num t' s'
   let Q:=den t' s'
   let W:=(MomentPolynomials.scale:ℤ⟦X⟧)*(MomentPolynomials.numerator (p^n):ℤ⟦X⟧)
   let B:ℤ⟦X⟧:=MomentPolynomials.derivativeNumerator (p^n)
   let D:=derivative R
   (p:R⟦X⟧)^r ∣ (2*N*Q*D s')*S B*T W-(2*N*Q*D t')*T B*S W-
     (D N*Q-D Q*N)*S W*T W:=by
 dsimp only
 refine MomentTransport.polynomial_curve p hp r n hr _ _ _ _ _ (unit_period _ _) (unit_period _ _) ?_
 have hD (a b:PowerSeries R):derivative R (a*b)=a*derivative R b+b*derivative R a:=by
   simpa only [smul_eq_mul] using (derivative R).leibniz a b
 have he:=squared_derivative (derivative R) hD _ _ _ _ (unit_period _ _) (relation_squared half hh h)
 rw [atBranch_derivative,atBranch_derivative] at he
 linear_combination he
private lemma compare_hasse {K:Type*} [CommRing K] (p m:ℕ) (hm:p=2*m+1)
   (N Q Ht Hs Bt Bs:K) (hHt:IsUnit Ht) (hHs:IsUnit Hs)
   (h:N*Ht^2=Q*Hs^2) (ht:Ht=Bt*Ht^p) (hs:Hs=Bs*Hs^p):Bs*N^m=Bt*Q^m:=by
 have he:=congrArg (·^m) h
 simp only [mul_pow,←pow_mul] at he
 have hx:Ht^p=Ht^(2*m)*Ht:=by rw [hm,pow_succ]
 have hy:Hs^p=Hs^(2*m)*Hs:=by rw [hm,pow_succ]
 apply ((hHt.pow p).mul hHs).mul_right_cancel
 calc
   _=Bs*(N^m*Ht^(2*m))*Ht*Hs:=by rw [hx]; ring
   _=Bs*(Q^m*Hs^(2*m))*Ht*Hs:=by rw [he]
   _=Q^m*Ht*(Bs*Hs^p):=by rw [hy]; ring
   _=Q^m*Ht*Hs:=by rw [← hs]
   _=_:=by nth_rw 1 [ht]; ring
theorem hasse_cusp (p m:ℕ) [hp:Fact p.Prime] (h5:5<p) (hm:p=2*m+1) :
   let half:=PadicInt.toZMod (padicHalf p h5)
   let hh:=map_half PadicInt.toZMod (padicHalf_spec p h5)
   let t':=t half hh
   let s':=s half hh
   let T:=atBranch t' (t_const half hh)
   let S:=atBranch s' (s_const half hh)
   let B:=CuspPrecision.cuspMoment p
   S B*(num t' s')^m=T B*(den t' s')^m:=by
 dsimp only
 have he:=CuspMomentConnection.period_frobenius p hp.out
 let half:=PadicInt.toZMod (padicHalf p h5)
 let hh:=map_half PadicInt.toZMod (padicHalf_spec p h5)
 have dig (x:PowerSeries (ZMod p)) (hx:constantCoeff x=0) :
     atBranch x hx CuspSeries.period=atBranch x hx (CuspPrecision.cuspMoment p)*(atBranch x hx CuspSeries.period)^p:=by
   have H:=congrArg (substAlgHom (HasSubst.of_constantCoeff_zero' hx)) he
   simpa only [map_mul,map_pow,atBranch,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using H
 exact compare_hasse p m hm _ _ _ _ _ _ (unit_period _ _) (unit_period _ _)
   (relation_squared half hh (mod_prime p h5)) (dig _ _) (dig _ _)
end
end A329105.IntegralCorrespondence
end
section
namespace A329105.CorrespondenceLocalization
open Polynomial LaurentDerivative CurveReduction
noncomputable section
abbrev Quad (K:Type*) [CommRing K]:=QuadraticAlgebra K[X] PeriodCurve.delta 0
private def evRoot {K R:Type*} [CommRing K] [CommRing R] (ev:K[X] →+* R)
   (u:R) (hu:u^2=ev PeriodCurve.delta):Quad K →+* R where
 toFun x:=ev x.re+ev x.im*u
 map_zero':=by change ev 0+ev 0*u=0; simp
 map_one':=by change ev 1+ev 0*u=1; simp
 map_add' x y:=by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]; ring
 map_mul' x y:=by
   simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,zero_mul,add_zero]
   linear_combination -(ev x.im*ev y.im)*hu
def diagonal {K:Type*} [CommRing K]:Quad K →+* K :=
 evRoot (Polynomial.evalRingHom 7) 0 (by simp [PeriodCurve.delta])
@[simp] theorem diagonal_apply {K:Type*} [CommRing K] (a:Quad K):diagonal a=a.re.eval 7:=by
 change a.re.eval 7+a.im.eval 7*0=_
 simp
def cusp {K:Type*} [CommRing K] (half:K) (hh:(2:K)*half=1):Quad K →+* LaurentSeries K :=
 evRoot expansion (cuspU half) (cuspU_sq' half hh)
@[simp] theorem cusp_apply {K:Type*} [CommRing K] (half:K) (hh:(2:K)*half=1) (a:Quad K) :
   cusp half hh a=expansion a.re+expansion a.im*cuspU half:=rfl
section Localize
variable {A R S:Type*} [CommRing A] [CommRing R] [CommRing S]
def allowed (i:A →+* R) (d:A →+* S):Submonoid A :=
 (IsUnit.submonoid R).comap i.toMonoidHom ⊓ (IsUnit.submonoid S).comap d.toMonoidHom
abbrev Local (i:A →+* R) (d:A →+* S):=Localization (allowed i d)
def onCusp (i:A →+* R) (d:A →+* S):Local i d →+* R :=
 IsLocalization.lift (M:=allowed i d) (g:=i) (fun a => a.prop.1)
def onDiag (i:A →+* R) (d:A →+* S):Local i d →+* S :=
 IsLocalization.lift (M:=allowed i d) (g:=d) (fun a => a.prop.2)
@[simp] lemma onCusp_base (i:A →+* R) (d:A →+* S) (x:A) :
   onCusp i d (algebraMap A (Local i d) x)=i x:=IsLocalization.lift_eq _ _
@[simp] lemma onDiag_base (i:A →+* R) (d:A →+* S) (x:A) :
   onDiag i d (algebraMap A (Local i d) x)=d x:=IsLocalization.lift_eq _ _
theorem transfer_dvd (i:A →+* R) (d:A →+* S) (q:A) (r:ℕ)
   (h:∀ a,(i q)^r ∣ i a → (d q)^r ∣ d a) (a:Local i d)
   (ha:(i q)^r ∣ onCusp i d a):(d q)^r ∣ onDiag i d a:=by
 obtain ⟨x,y,hxy⟩:=IsLocalization.exists_mk'_eq (allowed i d) a
 have he:a*(algebraMap A (Local i d) (y:A))=algebraMap A (Local i d) x:=by
   rw [← hxy,IsLocalization.mk'_spec]
 have hi:=congrArg (onCusp i d) he
 have hd:=congrArg (onDiag i d) he
 simp only [map_mul,onCusp_base,onDiag_base] at hi hd
 have hh:(i q)^r ∣ i x:=by rw [←hi]; exact dvd_mul_of_dvd_left ha _
 have H:=h x hh
 rw [←hd] at H
 obtain ⟨u,hu⟩:=y.prop.2
 change (u:S)=d (y:A) at hu
 rw [←hu] at H
 have H':=dvd_mul_of_dvd_left H (↑u⁻¹:S)
 simpa only [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using H'
end Localize
theorem padic_transfer (p:ℕ) [Fact p.Prime] (h5:5<p) (r:ℕ)
   (a:Local (cusp (padicHalf p h5) (padicHalf_spec p h5)) diagonal)
   (ha:(HahnSeries.C (p:PadicInt p))^r ∣ onCusp (cusp (padicHalf p h5) (padicHalf_spec p h5)) diagonal a) :
   (p:PadicInt p)^r ∣ onDiag (cusp (padicHalf p h5) (padicHalf_spec p h5)) diagonal a:=by
 let i:=cusp (padicHalf p h5) (padicHalf_spec p h5)
 have hc:i (p:Quad (PadicInt p))=HahnSeries.C (p:PadicInt p):=by
   rw [map_natCast,map_natCast]
 have hd:diagonal (p:Quad (PadicInt p))=(p:PadicInt p):=map_natCast diagonal p
 rw [← hd]
 refine transfer_dvd i diagonal (p:Quad (PadicInt p)) r ?_ a ?_
 · intro x hx
   rw [hd,diagonal_apply]
   apply padic_diagonal p h5 x.re x.im r
   rw [hc] at hx
   exact hx
 · rw [hc]
   exact ha
theorem mod_prime_injective (p:ℕ) [Fact p.Prime] (h5:5<p)
   (half:ZMod p) (hh:(2:ZMod p)*half=1):Function.Injective (onCusp (cusp half hh) diagonal):=by
 have h2:(2:ZMod p)≠0:=by intro h; rw [h,zero_mul] at hh; exact zero_ne_one hh
 have he:half=(2:ZMod p)⁻¹:=mul_left_cancel₀ h2 (hh.trans (mul_inv_cancel₀ h2).symm)
 apply (injective_iff_map_eq_zero _).mpr
 intro a ha
 let i:=cusp half hh
 let d:Quad (ZMod p) →+* ZMod p:=diagonal
 obtain ⟨x,y,hxy⟩:=IsLocalization.exists_mk'_eq (allowed i d) a
 have hm:a*(algebraMap (Quad (ZMod p)) (Local i d) (y:Quad (ZMod p)))=algebraMap _ _ x:=by
   rw [← hxy,IsLocalization.mk'_spec]
 have Hz:=congrArg (onCusp i d) hm
 change onCusp i d a=0 at ha
 simp only [map_mul,onCusp_base,ha,zero_mul] at Hz
 have Hz':0=i x:=Hz.trans (onCusp_base i d x)
 have hx:expansion x.re+expansion x.im*cuspU ((2:ZMod p)⁻¹)=0:=by
   rw [←he]
   exact Hz'.symm
 obtain ⟨hAr,hAi⟩:=detect_mod_prime p h5 _ _ hx
 have h0:x=0:=by ext <;> simp [hAr,hAi]
 have u:=IsLocalization.map_units (Local i d) y
 apply u.mul_right_cancel
 rw [hm,h0,map_zero,zero_mul]
end
end A329105.CorrespondenceLocalization
end
section
namespace A329105.LocalizedDerivation
open CorrespondenceLocalization TrivSqZeroExt
noncomputable section
variable {A R S:Type*} [CommRing A] [CommRing R] [CommRing S]
variable (i:A →+* R) (d:A →+* S)
abbrev base:A →+* Local i d:=algebraMap A (Local i d)
private def dualMap (D:Derivation ℤ A A):A →+* DualNumber (Local i d) where
 toFun x:=⟨base i d x,base i d (D x)⟩
 map_zero':=by ext <;> simp
 map_one':=by ext <;> simp
 map_add' x y:=by
   apply TrivSqZeroExt.ext
   · change base i d (x+y)=base i d x+base i d y
     exact map_add (base i d) x y
   · change base i d (D (x+y))=base i d (D x)+base i d (D y)
     rw [map_add,map_add]
 map_mul' x y:=by
   apply TrivSqZeroExt.ext
   · change base i d (x*y)=base i d x*base i d y
     exact map_mul (base i d) x y
   · change base i d (D (x*y))=base i d x*base i d (D y)+base i d (D x)*base i d y
     rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (base i d y)]
private def dualLoc (D:Derivation ℤ A A):Local i d →+* DualNumber (Local i d) :=
 IsLocalization.lift (M:=allowed i d) (g:=dualMap i d D)
   (fun y => isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units _ y))
private lemma dual_base (D:Derivation ℤ A A) (x:A) :
   dualLoc i d D (base i d x)=dualMap i d D x:=IsLocalization.lift_eq _ _
private lemma fst_dualLoc (D:Derivation ℤ A A) (x:Local i d):(dualLoc i d D x).fst=x:=by
 obtain ⟨a,b,h⟩:=IsLocalization.exists_mk'_eq (allowed i d) x
 have he:x*base i d b=base i d a:=by rw [← h,IsLocalization.mk'_spec]
 have hf:=congrArg (fun y => (dualLoc i d D y).fst) he
 simp only [map_mul,fst_mul,dual_base] at hf
 change (dualLoc i d D x).fst*base i d b=base i d a at hf
 apply (IsLocalization.map_units (Local i d) b).mul_right_cancel
 exact hf.trans he.symm
private def sndAdd (D:Derivation ℤ A A):Local i d →+ Local i d :=
 ((sndHom (Local i d) (Local i d)).toAddMonoidHom).comp (dualLoc i d D).toAddMonoidHom
def extend (D:Derivation ℤ A A):Derivation ℤ (Local i d) (Local i d) where
 toFun:=sndAdd i d D
 map_add':=map_add (sndAdd i d D)
 map_smul' c x:=by
   rw [Algebra.smul_def,eq_intCast (algebraMap ℤ (Local i d)) c,← zsmul_eq_mul]
   exact map_zsmul (sndAdd i d D) c x
 map_one_eq_zero':=by change (dualLoc i d D 1).snd=0; simp
 leibniz' x y:=by
   change (dualLoc i d D (x*y)).snd=x*(dualLoc i d D y).snd+y*(dualLoc i d D x).snd
   rw [map_mul,DualNumber.snd_mul,fst_dualLoc,fst_dualLoc,mul_comm _ y]
@[simp] theorem extend_base (D:Derivation ℤ A A) (x:A) :
   extend i d D (base i d x)=base i d (D x):=congrArg TrivSqZeroExt.snd (dual_base i d D x)
theorem extend_natural [Algebra ℤ R] (D:Derivation ℤ A A) (E:Derivation ℤ R R)
   (h:∀ a,i (D a)=E (i a)) (x:Local i d) :
   onCusp i d (extend i d D x)=E (onCusp i d x):=by
 let e:=onCusp i d
 let F:=extend i d D
 obtain ⟨a,b,hab⟩:=IsLocalization.exists_mk'_eq (allowed i d) x
 have he:x*base i d b=base i d a:=by rw [← hab,IsLocalization.mk'_spec]
 have hL:=congrArg (fun y => e (F y)) he
 have hR:=congrArg (fun y => E (e y)) he
 change e (F (x*base i d b))=e (F (base i d a)) at hL
 change E (e (x*base i d b))=E (e (base i d a)) at hR
 simp only [F,e,Derivation.leibniz,smul_eq_mul,extend_base,map_add,map_mul,onCusp_base,h] at hL
 simp only [e,map_mul,onCusp_base,Derivation.leibniz,smul_eq_mul] at hR
 apply ((b.prop.1:IsUnit (i b))).mul_left_cancel
 change i b*e (F x)=i b*E (e x)
 linear_combination hL-hR
end
end A329105.LocalizedDerivation
end
section
namespace A329105.LocalizedCoordinates
open Polynomial LaurentDerivative CurveReduction CorrespondenceLocalization
open scoped PowerSeries
noncomputable section
variable {K:Type*} [CommRing K]
def cn:Quad K:=⟨8*(X+1),0⟩
def cd (flip:Bool):Quad K:=⟨(X-1)*(X+1)^2,if flip then -(X-1) else X-1⟩
private lemma vneg_unit:IsUnit (vneg:LaurentSeries K):=by
 refine ⟨⟨vneg,v,?_,v_mul_vneg⟩,rfl⟩
 rw [mul_comm,v_mul_vneg]
private lemma ex_C (k:K):expansion (C k)=HahnSeries.C k:=by
 rw [expansion,Polynomial.coe_eval₂RingHom,eval₂_C]
private lemma ex_X:expansion (X:K[X])=vneg:=by
 rw [expansion,Polynomial.coe_eval₂RingHom,eval₂_X]
private lemma cd_cusp (half:K) (hh:(2:K)*half=1) (flip:Bool) :
   cusp half hh (cd flip)=ins (CurveCusp.base (if flip then -CurveCusp.w half else CurveCusp.w half))*vneg^3:=by
 let w:=ins (CurveCusp.w half)
 let a:=(v:LaurentSeries K)
 let b:=(vneg:LaurentSeries K)
 have he:a*b=1:=v_mul_vneg
 have ha:(1-a)*b=b-1:=by linear_combination -he
 have hb:(1+a)*b=b+1:=by linear_combination he
 cases flip <;>
   simp only [cusp_apply,cd,CurveCusp.base,cuspU,Bool.false_eq_true,if_false,if_true,map_neg,
     map_sub,map_mul,map_add,map_one,map_pow,ex_X,ins_X] <;>
   change (b-1)*(b+1)^2+_=(1-a)*((1+a)^2+_)*b^3 <;>
   rw [← ha,← hb] <;> ring
private lemma cn_cusp (half:K) (hh:(2:K)*half=1) :
   cusp half hh (cn:Quad K)=ins (PowerSeries.C 8*(1+PowerSeries.X))*vneg:=by
 let a:=(v:LaurentSeries K)
 let b:=(vneg:LaurentSeries K)
 simp only [cusp_apply,cn,map_add,map_mul,map_ofNat,map_one,map_zero,zero_mul,add_zero,ex_X,ins_X]
 change (8:LaurentSeries K)*(b+1)=8*(1+a)*b
 linear_combination -8*(v_mul_vneg (R:=K))
lemma cd_diag (flip:Bool):diagonal (cd flip:Quad K)=(384:K):=by simp [cd]; norm_num
lemma cn_diag:diagonal (cn:Quad K)=(64:K):=by simp [cn]; norm_num
private lemma cd_unit (half:K) (hh:(2:K)*half=1) (flip:Bool):IsUnit (cusp half hh (cd flip)):=by
 rw [cd_cusp]
 cases flip
 · simp only [Bool.false_eq_true,if_false]
   rw [← CurveCusp.X_mul_shift _ (CurveCusp.base_const half),map_mul,ins_X]
   have he:(v:LaurentSeries K)*ins (CurveIntegralChart.bT half)*vneg^3=ins (CurveIntegralChart.bT half)*vneg^2:=by
     rw [show (3:ℕ)=2+1 by decide,pow_succ]
     linear_combination (ins (CurveIntegralChart.bT half)*vneg^2)*(v_mul_vneg (R:=K))
   rw [he]
   exact ((CurveIntegralChart.bT_unit half hh).map ins).mul (vneg_unit.pow 2)
 · simp only [if_true]
   exact ((CurveIntegralChart.bS_unit half hh).map ins).mul (vneg_unit.pow 3)
abbrev CLoc (half:K) (hh:(2:K)*half=1):=Local (cusp half hh) diagonal
private def cDen (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (flip:Bool) :
   allowed (cusp half hh) diagonal:=by
 refine ⟨cd flip,?_⟩
 change IsUnit (cusp half hh (cd flip)) ∧ IsUnit (diagonal (cd flip:Quad K))
 exact ⟨cd_unit half hh flip,by rw [cd_diag]; exact h384⟩
def coord (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (flip:Bool):CLoc half hh :=
 IsLocalization.mk' (CLoc half hh) (cn:Quad K) (cDen half hh h384 flip)
lemma coord_mul (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (flip:Bool) :
   coord half hh h384 flip*algebraMap (Quad K) (CLoc half hh) (cd flip)=algebraMap (Quad K) (CLoc half hh) cn :=
 IsLocalization.mk'_spec _ _ _
theorem diagonal_coord (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (sixth:K) (h6:6*sixth=1) (flip:Bool) :
   onDiag (cusp half hh) diagonal (coord half hh h384 flip)=sixth:=by
 have h:=congrArg (onDiag (cusp half hh) diagonal) (coord_mul half hh h384 flip)
 simp only [map_mul,onDiag_base,cd_diag,cn_diag] at h
 apply h384.mul_right_cancel
 rw [h]
 linear_combination -64*h6
theorem cusp_coord (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (flip:Bool) :
   onCusp (cusp half hh) diagonal (coord half hh h384 flip)=
     ins (if flip then CurveIntegralChart.s half hh else CurveIntegralChart.t half hh):=by
 have he:=congrArg (onCusp (cusp half hh) diagonal) (coord_mul half hh h384 flip)
 simp only [map_mul,onCusp_base] at he
 apply (cd_unit half hh flip).mul_right_cancel
 rw [he,cd_cusp,cn_cusp]
 cases flip
 · simp only [Bool.false_eq_true,if_false]
   rw [← CurveCusp.X_mul_shift _ (CurveCusp.base_const half)]
   simp only [map_mul,ins_X]
   have ht:=congrArg ins (CurveIntegralChart.t_mul half hh)
   simp only [map_mul,ins_X] at ht
   let a:=ins (PowerSeries.C (8:K))*ins (1+PowerSeries.X)
   linear_combination -(vneg^2)*ht - (ins (CurveIntegralChart.t half hh)*ins (CurveIntegralChart.bT half)*vneg^2+a*vneg)*(v_mul_vneg (R:=K))
 · simp only [if_true,map_mul]
   have hs:=congrArg ins (CurveIntegralChart.s_mul half hh)
   simp only [map_mul,map_pow,ins_X] at hs
   let a:=ins (PowerSeries.C (8:K))*ins (1+PowerSeries.X)
   linear_combination -(vneg^3)*hs - (a*vneg*(v*vneg+1))*(v_mul_vneg (R:=K))
end
end A329105.LocalizedCoordinates
end
section
namespace A329105.CorrespondenceDerivation
open Polynomial LaurentDerivative CurveReduction CorrespondenceLocalization LocalizedCoordinates
noncomputable section
variable {K:Type*} [CommRing K]
private abbrev Delta:K[X]:=PeriodCurve.delta
private def tangentAdd:Quad K →+ Quad K where
 toFun x:=⟨2*Delta*x.im.derivative+Delta.derivative*x.im,2*x.re.derivative⟩
 map_zero':=by
   apply QuadraticAlgebra.ext <;> change _=(0:K[X]) <;>
     simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,derivative_zero,mul_zero,add_zero]
 map_add' x y:=by
   apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,derivative_add] <;> ring
def tangent:Derivation ℤ (Quad K) (Quad K) where
 toFun:=tangentAdd
 map_add':=map_add tangentAdd
 map_smul' n x:=by
   change tangentAdd (n • x)=n • tangentAdd x
   exact map_zsmul tangentAdd n x
 map_one_eq_zero':=by
   apply QuadraticAlgebra.ext
   · change 2*Delta*(0:K[X]).derivative+Delta.derivative*0=0
     simp
   · change 2*(1:K[X]).derivative=0
     simp
 leibniz' x y:=by
   change tangentAdd (x*y)=x*tangentAdd y+y*tangentAdd x
   apply QuadraticAlgebra.ext <;>
     simp only [tangentAdd,AddMonoidHom.coe_mk,ZeroHom.coe_mk,QuadraticAlgebra.re_add,
       QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,derivative_add,derivative_mul,zero_mul,add_zero] <;>
     ring
@[simp] lemma tangent_re (a:Quad K):(tangent a).re=2*Delta*a.im.derivative+Delta.derivative*a.im:=rfl
@[simp] lemma tangent_im (a:Quad K):(tangent a).im=2*a.re.derivative:=rfl
def cuspFactor (half:K):LaurentSeries K:=-(2:LaurentSeries K)*ins (CurveCusp.w half)
variable [Algebra ℤ (LaurentSeries K)]
private lemma diff_vneg:diff (vneg:LaurentSeries K)= -vneg^2:=by
 have h:=congrArg (diff (R:=K)) (v_mul_vneg (R:=K))
 simp only [Derivation.leibniz,smul_eq_mul,diff_v,mul_one,Derivation.map_one_eq_zero] at h
 linear_combination (vneg:LaurentSeries K)*h - (diff vneg)*(v_mul_vneg (R:=K))
private lemma diff_C (a:K):diff (HahnSeries.C a)=0:=by
 rw [← HahnSeries.ofPowerSeries_C (Γ:=ℤ) a]
 change diff (ins (PowerSeries.C a))=0
 rw [diff_ins,PowerSeries.derivative_C,map_zero]
private lemma ex_diff (a:K[X]):diff (expansion a)= -(vneg:LaurentSeries K)^2*expansion a.derivative:=by
 induction a using Polynomial.induction_on' with
 | add a b ha hb => simp only [map_add,ha,hb,mul_add]
 | monomial n a =>
   rw [derivative_monomial]
   have he (j:ℕ) (r:K):expansion (monomial j r)=HahnSeries.C r*(vneg:LaurentSeries K)^j:=by
     rw [expansion,Polynomial.coe_eval₂RingHom,eval₂_monomial]
   rw [he,he,Derivation.leibniz,Derivation.leibniz_pow,diff_C,diff_vneg]
   simp only [smul_eq_mul,nsmul_eq_mul,mul_zero,add_zero,map_mul,map_natCast]
   ring
private lemma scaled_U (half:K) (hh:(2:K)*half=1):cuspFactor half*diff (cuspU half)=expansion (Delta:K[X]).derivative:=by
 let u:=cuspU half
 have hv:(v:LaurentSeries K)^2*vneg^2=1:=by rw [←mul_pow,v_mul_vneg,one_pow]
 have huw:(v:LaurentSeries K)^2*u=ins (CurveCusp.w half):=by unfold u cuspU; rw [mul_left_comm,hv,mul_one]
 have hδ:=congrArg (diff (R:=K)) (cuspU_sq' half hh)
 simp only [Derivation.leibniz_pow,Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul,ex_diff] at hδ
 rw [cuspFactor,← huw]
 linear_combination -(v:LaurentSeries K)^2*hδ+expansion (Delta:K[X]).derivative*hv
lemma cusp_derivative (half:K) (hh:(2:K)*half=1) (a:Quad K) :
   cusp half hh (tangent a)=cuspFactor half*diff (cusp half hh a):=by
 have hv:(v:LaurentSeries K)^2*vneg^2=1:=by rw [←mul_pow,v_mul_vneg,one_pow]
 have huw:(v:LaurentSeries K)^2*cuspU half=ins (CurveCusp.w half):=by rw [cuspU,mul_left_comm,hv,mul_one]
 have f:cuspFactor half*(-(vneg:LaurentSeries K)^2)=2*cuspU half:=by
   rw [cuspFactor,← huw]
   linear_combination 2*cuspU half*hv
 have hu:=cuspU_sq' half hh
 simp only [cusp_apply,tangent_re,tangent_im,map_add,map_mul,map_ofNat,Derivation.leibniz,smul_eq_mul,ex_diff,← hu]
 rw [mul_add,mul_add]
 have he:=scaled_U half hh
 linear_combination -(expansion a.im)*he - (expansion a.re.derivative+cuspU half*expansion a.im.derivative)*f
def localTangent (half:K) (hh:(2:K)*half=1):Derivation ℤ (CLoc half hh) (CLoc half hh) :=
 LocalizedDerivation.extend (cusp half hh) diagonal tangent
theorem cusp_localTangent (half:K) (hh:(2:K)*half=1) (a:CLoc half hh) :
   onCusp (cusp half hh) diagonal (localTangent half hh a) =
     cuspFactor half*diff (onCusp (cusp half hh) diagonal a):=by
 exact LocalizedDerivation.extend_natural (cusp half hh) diagonal tangent (cuspFactor half • diff)
   (cusp_derivative half hh) a
end
end A329105.CorrespondenceDerivation
end
section
namespace A329105.LocalizedMoments
open Polynomial LaurentDerivative CurveReduction CorrespondenceLocalization LocalizedCoordinates
open CorrespondenceDerivation CurveIntegralChart IntegralCorrespondence MomentPolynomials
open scoped PowerSeries
noncomputable section
variable {K:Type*} [CommRing K]
variable (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K))
abbrev CMap:=onCusp (cusp half hh) diagonal
abbrev DMap:=onDiag (cusp half hh) diagonal
abbrev lT:=coord half hh h384 false
abbrev lS:=coord half hh h384 true
abbrev D:=localTangent half hh
def nLoc:CLoc half hh:=(lT half hh h384)^2*rad (lT half hh h384)*(D half hh (lS half hh h384))^2
def qLoc:CLoc half hh:=4*(lS half hh h384)^2*rad (lS half hh h384)*(D half hh (lT half hh h384))^2
def evalPoly (flip:Bool):ℤ[X] →+* CLoc half hh :=
 Polynomial.eval₂RingHom (Int.castRingHom _) (coord half hh h384 flip)
abbrev br (flip:Bool):=if flip then s half hh else t half hh
lemma br_const (flip:Bool):PowerSeries.constantCoeff (br half hh flip)=0:=by
 cases flip
 · exact t_const half hh
 · exact s_const half hh
lemma cusp_eval (flip:Bool) (a:ℤ[X]):CMap half hh (evalPoly half hh h384 flip a)=
   ins (atBranch (br half hh flip) (br_const half hh flip) (a:ℤ⟦X⟧)):=by
 let e:=CMap half hh
 let x:=br half hh flip
 let h0:=br_const half hh flip
 let f:=(e.comp (evalPoly half hh h384 flip))
 let g:=(ins.comp (atBranch x h0)).comp Polynomial.coeToPowerSeries.ringHom
 have he:f=g:=by
   apply Polynomial.ringHom_ext
   · intro a
     change e (evalPoly half hh h384 flip (C a))=ins (atBranch x h0 (C a:ℤ[X]))
     rw [evalPoly,Polynomial.coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom,map_intCast,Polynomial.coe_C]
     rw [atBranch_apply,PowerSeries.map_C,PowerSeries.subst_C]
     change (a:LaurentSeries K)=HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (a:K))
     rw [HahnSeries.ofPowerSeries_C]
     exact (map_intCast (HahnSeries.C:K →+* LaurentSeries K) a).symm
   · change e (evalPoly half hh h384 flip X)=ins (atBranch x h0 (X:ℤ[X]))
     rw [evalPoly,Polynomial.coe_eval₂RingHom,eval₂_X,Polynomial.coe_X,atBranch_apply,PowerSeries.map_X,
       PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
     exact cusp_coord half hh h384 flip
 exact DFunLike.congr_fun he a
lemma diagonal_eval (sixth:K) (h6:6*sixth=1) (flip:Bool) (a:ℤ[X]) :
   DMap half hh (evalPoly half hh h384 flip a)=a.eval₂ (Int.castRingHom K) sixth:=by
 rw [evalPoly,Polynomial.coe_eval₂RingHom,Polynomial.hom_eval₂,diagonal_coord half hh h384 sixth h6]
 congr 1
 ext n
 simp
variable [Algebra ℤ (LaurentSeries K)]
private lemma expansion_nq :
   CMap half hh (nLoc half hh h384)=(cuspFactor half)^2*ins (num (t half hh) (s half hh)) ∧
   CMap half hh (qLoc half hh h384)=(cuspFactor half)^2*ins (den (t half hh) (s half hh)):=by
 constructor <;>
   simp only [nLoc,qLoc,num,den,rad,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,cusp_localTangent,cusp_coord,
     Bool.false_eq_true,if_false,if_true,diff_ins] <;> ring
private abbrev tPS:=t half hh
private abbrev sPS:=s half hh
private abbrev atL (flip:Bool):=ins.comp (atBranch (br half hh flip) (br_const half hh flip))
private lemma derivative_atL (flip:Bool) (a:ℤ⟦X⟧) :
   (cuspFactor half • diff) (atL half hh flip a)=
   CMap half hh (D half hh (coord half hh h384 flip))*atL half hh flip (PowerSeries.derivative ℤ a):=by
 simp only [RingHom.comp_apply,Derivation.smul_apply,smul_eq_mul,diff_ins,atBranch_derivative,
   cusp_localTangent,cusp_coord,map_mul]
 ring
def OrdinaryExpression (p n:ℕ):CLoc half hh :=
 let N:=nLoc half hh h384
 let Q:=qLoc half hh h384
 let B:=derivativeNumerator (p^n)
 let W:=scale*numerator (p^n)
 let T:=evalPoly half hh h384 false
 let S:=evalPoly half hh h384 true
 (2*N*Q*D half hh (lS half hh h384))*S B*T W-
   (2*N*Q*D half hh (lT half hh h384))*T B*S W-
   (D half hh N*Q-D half hh Q*N)*S W*T W
set_option maxHeartbeats 350000 in
lemma ordinary_cusp (h:Relation half hh) (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤n) :
   (p:LaurentSeries K)^r ∣ CMap half hh (OrdinaryExpression half hh h384 p n):=by
 let T:=atL half hh false
 let S:=atL half hh true
 let N:=CMap half hh (nLoc half hh h384)
 let Q:=CMap half hh (qLoc half hh h384)
 let E:Derivation ℤ (LaurentSeries K) (LaurentSeries K):=cuspFactor half • diff
 let H:=CuspSeries.period
 have he:N*(T H)^2=Q*(S H)^2:=by
   have H':=congrArg (fun x => (cuspFactor half)^2*ins x) (relation_squared half hh h)
   simpa only [N,Q,T,S,expansion_nq,map_mul,map_pow,atL,RingHom.comp_apply,br,Bool.false_eq_true,if_false,if_true,mul_assoc] using H'
 have uu:IsUnit (T H):=(unit_period (br half hh false) (br_const half hh false)).map ins
 have vv:IsUnit (S H):=(unit_period (br half hh true) (br_const half hh true)).map ins
 have hE (a b:LaurentSeries K):E (a*b)=a*E b+b*E a:=by simpa only [smul_eq_mul] using E.leibniz a b
 have hel:=squared_derivative E hE N Q (T H) (S H) uu he
 have hs:E (S H)=CMap half hh (D half hh (lS half hh h384))*S (PowerSeries.derivative ℤ H):=derivative_atL half hh h384 true H
 have ht:E (T H)=CMap half hh (D half hh (lT half hh h384))*T (PowerSeries.derivative ℤ H):=derivative_atL half hh h384 false H
 rw [hs,ht] at hel
 have hpoly:=MomentTransport.polynomial_curve p hp r n hr S T
   (2*N*Q*CMap half hh (D half hh (lS half hh h384)))
   (2*N*Q*CMap half hh (D half hh (lT half hh h384))) (E N*Q-E Q*N) vv uu (by linear_combination hel)
 have hN:CMap half hh (D half hh (nLoc half hh h384))=E N:=cusp_localTangent half hh _
 have hQ:CMap half hh (D half hh (qLoc half hh h384))=E Q:=cusp_localTangent half hh _
 rw [← hN,← hQ] at hpoly
 simpa only [OrdinaryExpression,map_sub,map_mul,map_ofNat,cusp_eval,Polynomial.coe_mul,
   N,Q,T,S,atL,RingHom.comp_apply] using hpoly
theorem ordinary_diagonal (p:ℕ) [hp:Fact p.Prime] (h5:5<p) (h384:IsUnit (384:PadicInt p))
   (r n:ℕ) (hr:r≤n) :
   (p:PadicInt p)^r ∣ DMap (padicHalf p h5) (padicHalf_spec p h5)
     (OrdinaryExpression (padicHalf p h5) (padicHalf_spec p h5) h384 p n):=by
 apply padic_transfer p h5 r
 rw [map_natCast]
 exact ordinary_cusp _ _ h384 (padic p h5) p hp.out r n hr
def HasseLeft (p m:ℕ):CLoc half hh :=
 evalPoly half hh h384 true (numerator p) *
   (evalPoly half hh h384 false scale)^(p-1)*(nLoc half hh h384)^m
def HasseRight (p m:ℕ):CLoc half hh :=
 evalPoly half hh h384 false (numerator p) *
   (evalPoly half hh h384 true scale)^(p-1)*(qLoc half hh h384)^m
theorem hasse_curve (p m:ℕ) [Fact p.Prime] (h5:5<p) (hm:p=2*m+1)
   (h384:IsUnit (384:ZMod p)) :
   let h:=PadicInt.toZMod (padicHalf p h5)
   let hh:=map_half PadicInt.toZMod (padicHalf_spec p h5)
   HasseLeft h hh h384 p m=HasseRight h hh h384 p m:=by
 let h:=PadicInt.toZMod (padicHalf p h5)
 let hh:=map_half PadicInt.toZMod (padicHalf_spec p h5)
 change HasseLeft h hh h384 p m=HasseRight h hh h384 p m
 apply mod_prime_injective p h5 h hh
 let u:=cuspFactor h
 let T:=atL h hh false
 let S:=atL h hh true
 let b:=CuspPrecision.cuspMoment p
 let nt:=ins (num (t h hh) (s h hh))
 let qt:=ins (den (t h hh) (s h hh))
 let c:ℤ⟦X⟧:=(scale:ℤ⟦X⟧)
 have he:S b*nt^m=T b*qt^m:=by
   have H:=congrArg (ins (R:=ZMod p)) (hasse_cusp p m h5 hm)
   simpa only [map_mul,map_pow,S,T,b,nt,qt,atL,RingHom.comp_apply,br,Bool.false_eq_true,if_false,if_true] using H
 have ht:=congrArg T (moment_numerator p)
 have hs:=congrArg S (moment_numerator p)
 simp only [map_mul,map_pow] at ht hs
 simp only [HasseLeft,HasseRight,map_mul,map_pow,cusp_eval,expansion_nq]
 change S (numerator p)* (T c)^(p-1)*(u^2*nt)^m=T (numerator p)*(S c)^(p-1)*(u^2*qt)^m
 rw [← hs,← ht,mul_pow,mul_pow]
 linear_combination ((S c)^(p-1)*(T c)^(p-1)*(u^2)^m)*he
end
end A329105.LocalizedMoments
end
section
namespace A329105.AlgebraicDiagonal
open Polynomial CurveReduction CorrespondenceLocalization LocalizedCoordinates CorrespondenceDerivation LocalizedMoments MomentPolynomials
noncomputable section
variable {K:Type*} [CommRing K]
private lemma base_n₁:diagonal (tangent (cn:Quad K))=0:=by
 simp [cn]
private lemma base_n₂:diagonal (tangent (tangent (cn:Quad K)))=10240:=by
 norm_num [cn,PeriodCurve.delta,PeriodCurve.tail,derivative_mul,derivative_pow,eval_mul,eval_add,eval_sub,eval_pow]
private lemma base_d₁ (flip:Bool):diagonal (tangent (cd flip:Quad K))=(if flip then -3840 else 3840):=by
 cases flip <;>
   norm_num [cd,PeriodCurve.delta,PeriodCurve.tail,derivative_mul,derivative_pow,eval_mul,eval_add,eval_sub,eval_pow]
private lemma base_d₂ (flip:Bool):diagonal (tangent (tangent (cd flip:Quad K)))=204800:=by
 cases flip <;>
   norm_num [cd,PeriodCurve.delta,PeriodCurve.tail,derivative_mul,derivative_pow,eval_mul,eval_add,eval_sub,eval_pow]
theorem jet (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (z:K) (hz:6*z=1) (flip:Bool) :
   let x:=coord half hh h384 flip
   let d:=DMap half hh
   let F:=D half hh
   d x=z ∧ 3*d (F x)=(if flip then 5 else -5) ∧ 9*d (F (F x))=-260:=by
 dsimp only
 let x:=coord half hh h384 flip
 let d:=DMap half hh
 let F:=D half hh
 let j:=LocalizedDerivation.base (cusp half hh) (diagonal (K:=K))
 have he:x*j (cd flip)=j cn:=coord_mul half hh h384 flip
 have hz':d x=z:=diagonal_coord half hh h384 z hz flip
 have hD (a:Quad K):F (j a)=j (tangent a):=LocalizedDerivation.extend_base _ _ _ a
 have hprod (a b:CLoc half hh):F (a*b)=a*F b+b*F a:=by
   simpa only [smul_eq_mul] using F.leibniz a b
 have h₁:=congrArg F he
 have h₂:=congrArg F h₁
 simp only [hprod,hD,map_add] at h₁ h₂
 have he₁:=congrArg d h₁
 have he₂:=congrArg d h₂
 simp only [map_add,map_mul,d,j,onDiag_base,base_d₁,base_d₂,base_n₁,base_n₂,cd_diag] at he₁ he₂
 have hs:3*d (F x)=(if flip then 5 else -5):=by
   apply h384.mul_left_cancel
   cases flip <;> simp only [Bool.false_eq_true,if_false,if_true] at he₁ ⊢ <;>
     rw [show (DMap half hh) x=z from hz'] at he₁
   · linear_combination 3*he₁-1920*hz
   · linear_combination 3*he₁+1920*hz
 exact ⟨hz',hs,by
   apply h384.mul_left_cancel
   rw [show (DMap half hh) x=z from hz'] at he₂
   cases flip <;> simp only [Bool.false_eq_true,if_false,if_true] at he₂ hs
   · linear_combination 9*he₂-23040*hs-307200*hz
   · linear_combination 9*he₂+23040*hs-307200*hz⟩
private def ell {R:Type*} [CommRing R] (x:R):R:=x^2*IntegralCorrespondence.rad x
private def ell' {R:Type*} [CommRing R] (x:R):R :=
 2*x*IntegralCorrespondence.rad x+x^2*(-(1+4*x)*(1-5*x)+(1-x)*4*(1-5*x)-(1-x)*(1+4*x)*5)
private lemma d_ell {R:Type*} [CommRing R] [Algebra ℤ R] (F:Derivation ℤ R R) (x:R):F (ell x)=ell' x*F x:=by
 have h4:F (4:R)=0:=F.map_natCast 4
 have h5:F (5:R)=0:=F.map_natCast 5
 simp only [ell,ell',IntegralCorrespondence.rad,pow_two,F.leibniz,smul_eq_mul,map_add,map_sub,
   F.map_one_eq_zero,h4,h5,mul_zero,add_zero,zero_add,zero_sub]
 ring
private lemma d_sq {R:Type*} [CommRing R] [Algebra ℤ R] (F:Derivation ℤ R R) (x:R):F (x^2)=2*x*F x:=by
 simp only [pow_two,F.leibniz,smul_eq_mul]
 ring
private lemma ell_diag (z:K) (hz:6*z=1):ell z=50*z^5 ∧ ell' z= -140*z^4:=by
 have h1:1-z=5*z:=by linear_combination -hz
 have h2:1+4*z=10*z:=by linear_combination -hz
 have h3:1-5*z=z:=by linear_combination -hz
 constructor <;> simp only [ell,ell',IntegralCorrespondence.rad,h1,h2,h3] <;> ring
theorem diagonal_formula (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (z:K) (hz:6*z=1)
   (h3:IsUnit (3:K)) (p n:ℕ) :
   let ev:=DMap half hh
   let N:=ev (nLoc half hh h384)
   let Q:=ev (qLoc half hh h384)
   let B:=(derivativeNumerator (p^n)).eval₂ (Int.castRingHom K) z
   let W:=(scale*numerator (p^n)).eval₂ (Int.castRingHom K) z
   ev (OrdinaryExpression half hh h384 p n)= (4*N*Q*(10*z)*W)*(B+2*W):=by
 dsimp only
 let ev:=DMap half hh
 let F:=D half hh
 let t:=lT half hh h384
 let s:=lS half hh h384
 let N:=nLoc half hh h384
 let Q:=qLoc half hh h384
 obtain ⟨ht,ht₁,ht₂⟩:=jet half hh h384 z hz false
 obtain ⟨hs,hs₁,hs₂⟩:=jet half hh h384 z hz true
 change ev t=z at ht
 change ev s=z at hs
 change 3*ev (F t)= -5 at ht₁
 change 3*ev (F s)=5 at hs₁
 change 9*ev (F (F t))= -260 at ht₂
 change 9*ev (F (F s))= -260 at hs₂
 have htz:ev (F t)= -10*z:=by
   apply h3.mul_left_cancel
   linear_combination ht₁+5*hz
 have hsz:ev (F s)=10*z:=by
   apply h3.mul_left_cancel
   linear_combination hs₁-5*hz
 have h9:IsUnit (9:K):=by rw [show (9:K)=3*3 by ring]; exact h3.mul h3
 have htz₂:ev (F (F t))= -1040*z^2:=by
   apply h9.mul_left_cancel
   linear_combination ht₂+260*(6*z+1)*hz
 have hsz₂:ev (F (F s))= -1040*z^2:=by
   apply h9.mul_left_cancel
   linear_combination hs₂+260*(6*z+1)*hz
 obtain ⟨hg,hg'⟩:=ell_diag z hz
 have em (x:CLoc half hh):ev (ell x)=ell (ev x):=by simp only [ell,IntegralCorrespondence.rad,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow]
 have em' (x:CLoc half hh):ev (ell' x)=ell' (ev x):=by
   simp only [ell',IntegralCorrespondence.rad,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,map_pow]
 have n_eq:N=ell t*(F s)^2:=rfl
 have q_eq:Q=4*ell s*(F t)^2:=by
   change 4*s^2*IntegralCorrespondence.rad s*(F t)^2=4*ell s*(F t)^2
   unfold ell
   ring
 have hn:ev N=50*z^5*(10*z)^2:=by rw [n_eq,map_mul,map_pow,em,ht,hg,hsz]
 have hq:ev Q=4*ev N:=by rw [q_eq,map_mul,map_mul,map_ofNat,em,hs,hg,map_pow,htz,hn]; ring
 have hF (x y:CLoc half hh):F (x*y)=x*F y+y*F x:=by simpa only [smul_eq_mul] using F.leibniz x y
 have hFn:F N=ell t*(2*F s*F (F s))+(F s)^2*(ell' t*F t):=by
   rw [n_eq,hF,d_ell F t,d_sq F (F s)]
 have hFq:F Q=4*(ell s*(2*F t*F (F t))+(F t)^2*(ell' s*F s)):=by
   have h4:F (4:CLoc half hh)=0:=F.map_natCast 4
   rw [q_eq,mul_assoc,hF,h4,mul_zero,add_zero,hF,d_ell F s,d_sq F (F t)]
 have hDn:ev (F N)=-4*ev N*(10*z):=by
   simp only [hFn,map_add,map_mul,map_pow,map_ofNat,em,em',ht,hg,hg',htz,hsz,hsz₂,hn]
   linear_combination -140000*z^7*hz
 have hDq:ev (F Q)=-4*ev (F N):=by
   simp only [hFn,hFq,map_add,map_mul,map_pow,map_ofNat,em,em',ht,hs,hg,hg',htz,hsz,htz₂,hsz₂]
   ring
 have ee (flip:Bool) (a:ℤ[X]):ev (evalPoly half hh h384 flip a)=a.eval₂ (Int.castRingHom K) z :=
   diagonal_eval half hh h384 z hz flip a
 change ev (OrdinaryExpression half hh h384 p n)=_
 unfold OrdinaryExpression
 simp only [map_sub,map_mul,map_ofNat,ee]
 change (2*ev N*ev Q*ev (F s))*_*_ - (2*ev N*ev Q*ev (F t))*_*_-
   (ev (F N)*ev Q-ev (F Q)*ev N)*_*_ =
   (4*ev N*ev Q*(10*z)*_)*(_+2*_)
 rw [hDq,hDn,htz,hsz,hq]
 simp only [Polynomial.eval₂_mul]
 ring
theorem unit_padic_nat (p k:ℕ) [Fact p.Prime] (h:¬ p∣k):IsUnit (k:PadicInt p):=by
 by_contra hn
 have hd:=(PadicInt.norm_lt_one_iff_dvd (k:PadicInt p)).mp (PadicInt.not_isUnit_iff.mp hn)
 have he:=(padic_ker p (k:PadicInt p)).mpr hd
 rw [map_natCast] at he
 exact h ((ZMod.natCast_eq_zero_iff k p).mp he)
lemma not_dvd_base (p:ℕ) [Fact p.Prime] (h5:5<p) :
   ¬p∣2 ∧ ¬p∣3 ∧ ¬p∣5:=by
 refine ⟨?_,?_,?_⟩ <;> intro H <;> have:=Nat.le_of_dvd (by decide) H <;> omega
lemma unit384 (p:ℕ) [hp:Fact p.Prime] (h5:5<p):IsUnit (384:PadicInt p):=by
 change IsUnit ((384:ℕ):PadicInt p)
 apply unit_padic_nat p 384
 have ⟨h2,h3,_⟩:=not_dvd_base p h5
 intro h
 rw [show (384:ℕ)=2^7*3 by decide] at h
 exact (hp.out.dvd_mul.mp h).elim (fun h => h2 (hp.out.dvd_of_dvd_pow h)) h3
private lemma cancel_unit_dvd {R:Type*} [CommRing R] {a b c:R} (h:IsUnit b) (hd:a∣b*c):a∣c:=by
 obtain ⟨u,rfl⟩:=h
 have z:=dvd_mul_of_dvd_right hd (↑u⁻¹:R)
 simpa only [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] using z
private lemma n_eval (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (z:K) (hz:6*z=1)
   (h3:IsUnit (3:K)) :
   let ev:=DMap half hh
   ev (nLoc half hh h384)=50*z^5*(10*z)^2 ∧ ev (qLoc half hh h384)=4*ev (nLoc half hh h384):=by
 dsimp only
 let ev:=DMap half hh
 let F:=D half hh
 let t:=lT half hh h384
 let s:=lS half hh h384
 obtain ⟨ht,ht₁,_⟩:=jet half hh h384 z hz false
 obtain ⟨hs,hs₁,_⟩:=jet half hh h384 z hz true
 change ev t=z at ht
 change ev s=z at hs
 change 3*ev (F t)= -5 at ht₁
 change 3*ev (F s)=5 at hs₁
 have htz:ev (F t)= -10*z:=by apply h3.mul_left_cancel; linear_combination ht₁+5*hz
 have hsz:ev (F s)=10*z:=by apply h3.mul_left_cancel; linear_combination hs₁-5*hz
 have em (x:CLoc half hh):ev (ell x)=ell (ev x):=by simp only [ell,IntegralCorrespondence.rad,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow]
 have hn:ev (nLoc half hh h384)=50*z^5*(10*z)^2:=by
   change ev (ell t*(F s)^2)=_
   rw [map_mul,map_pow,em,ht,(ell_diag z hz).1,hsz]
 refine ⟨hn,?_⟩
 have eq:qLoc half hh h384=4*ell s*(F t)^2:=by unfold qLoc ell; ring
 rw [eq,map_mul,map_mul,map_ofNat,em,hs,(ell_diag z hz).1,map_pow,htz,hn]
 ring
theorem ordinary_moment (p:ℕ) [hp:Fact p.Prime] (h5:5<p) (r n:ℕ) (hr:r≤n)
   (z:PadicInt p) (hz:6*z=1)
   (hu:IsUnit ((scale*numerator (p^n)).eval₂ (Int.castRingHom (PadicInt p)) z)) :
   (p:PadicInt p)^r ∣ (derivativeNumerator (p^n)).eval₂ (Int.castRingHom (PadicInt p)) z+
     2*(scale*numerator (p^n)).eval₂ (Int.castRingHom (PadicInt p)) z:=by
 let h:=padicHalf p h5
 let hh:=padicHalf_spec p h5
 let h384:=unit384 p h5
 have ⟨h₂,h₃,h₅⟩:=not_dvd_base p h5
 have hu2:=unit_padic_nat p 2 h₂
 have hu3:=unit_padic_nat p 3 h₃
 have hu5:=unit_padic_nat p 5 h₅
 have huZ:IsUnit z:=⟨⟨z,6,by rw [mul_comm,hz],hz⟩,rfl⟩
 have hu10:IsUnit (10*z):=by rw [show (10:PadicInt p)=2*5 by ring]; exact (hu2.mul hu5).mul huZ
 have hu50:IsUnit (50:PadicInt p):=by rw [show (50:PadicInt p)=2*5^2 by ring]; exact hu2.mul (hu5.pow 2)
 have hu4:IsUnit (4:PadicInt p):=by rw [show (4:PadicInt p)=2*2 by ring]; exact hu2.mul hu2
 obtain ⟨hn,hq⟩:=n_eval h hh h384 z hz hu3
 change DMap h hh (nLoc h hh h384)=_ at hn
 change DMap h hh (qLoc h hh h384)=_ at hq
 have hnU:IsUnit (DMap h hh (nLoc h hh h384)):=by rw [hn]; exact (hu50.mul (huZ.pow 5)).mul (hu10.pow 2)
 have hqU:IsUnit (DMap h hh (qLoc h hh h384)):=by rw [hq]; exact hu4.mul hnU
 have H:=ordinary_diagonal p h5 h384 r n hr
 have he:=diagonal_formula h hh h384 z hz hu3 p n
 dsimp only at he
 have H':=he ▸ H
 exact cancel_unit_dvd ((((hu4.mul hnU).mul hqU).mul hu10).mul hu) H'
private lemma deriv_evalPoly (half:K) (hh:(2:K)*half=1) (h384:IsUnit (384:K)) (flip:Bool) (a:ℤ[X]) :
   D half hh (evalPoly half hh h384 flip a)=evalPoly half hh h384 flip a.derivative*D half hh (coord half hh h384 flip):=by
 let e:=evalPoly half hh h384 flip
 let x:=coord half hh h384 flip
 let F:=D half hh
 change F (e a)=e a.derivative*F x
 have hMono (n:ℕ) (u:ℤ):e (monomial n u)=(u:CLoc half hh)*x^n:=by
   change (Polynomial.eval₂RingHom (Int.castRingHom _) x) (monomial n u)=_
   rw [Polynomial.coe_eval₂RingHom,eval₂_monomial,Int.coe_castRingHom]
 induction a using Polynomial.induction_on' with
 | add a b ha hb => simp only [map_add,ha,hb,add_mul]
 | monomial n u =>
   rw [derivative_monomial,hMono,hMono,F.leibniz,F.leibniz_pow]
   simp only [smul_eq_mul,nsmul_eq_mul,F.map_intCast,mul_zero,add_zero,Int.cast_mul,Int.cast_natCast]
   ring
theorem hasse_moment_derivative (p m:ℕ) [hp:Fact p.Prime] (h5:5<p) (hm:p=2*m+1)
   (z:ZMod p) (hz:6*z=1) (h0:(numerator p).eval₂ (Int.castRingHom (ZMod p)) z=0) :
   (derivativeNumerator p).eval₂ (Int.castRingHom (ZMod p)) z=0:=by
 let red:PadicInt p →+* ZMod p:=PadicInt.toZMod
 let h:=red (padicHalf p h5)
 let hh:=CurveIntegralChart.map_half red (padicHalf_spec p h5)
 have hUnit (k:ℕ) (H:¬p∣k):IsUnit (k:ZMod p):=by
   simpa only [map_natCast] using (unit_padic_nat p k H).map red
 have ⟨h₂,h₃,h₅⟩:=not_dvd_base p h5
 have hu2:=hUnit 2 h₂
 have hu3:=hUnit 3 h₃
 have hu5:=hUnit 5 h₅
 have h384:IsUnit (384:ZMod p):=by simpa only [map_ofNat] using (unit384 p h5).map red
 have huZ:IsUnit z:=⟨⟨z,6,by rw [mul_comm,hz],hz⟩,rfl⟩
 have hu10:IsUnit (10*z):=by rw [show (10:ZMod p)=2*5 by ring]; exact (hu2.mul hu5).mul huZ
 have hu50:IsUnit (50:ZMod p):=by rw [show (50:ZMod p)=2*5^2 by ring]; exact hu2.mul (hu5.pow 2)
 have hScale:IsUnit (scale.eval₂ (Int.castRingHom (ZMod p)) z):=by
   rw [scale_at z hz,show (90:ZMod p)=2*3^2*5 by ring]
   exact (((hu2.mul (hu3.pow 2)).mul hu5).mul (huZ.pow 2))
 let ev:=DMap h hh
 let F:=D h hh
 let N:=nLoc h hh h384
 let Q:=qLoc h hh h384
 let C:=scale.eval₂ (Int.castRingHom (ZMod p)) z
 let B:=(numerator p).derivative.eval₂ (Int.castRingHom (ZMod p)) z
 obtain ⟨en,eq⟩:=n_eval h hh h384 z hz hu3
 change ev N=50*z^5*(10*z)^2 at en
 change ev Q=4*ev N at eq
 have huN:IsUnit (ev N):=by rw [en]; exact (hu50.mul (huZ.pow 5)).mul (hu10.pow 2)
 have hp4:(4:ZMod p)^m=1:=by
   have he:2*m=p-1:=by omega
   rw [show (4:ZMod p)=2^2 by ring,←pow_mul,he]
   exact ZMod.pow_card_sub_one_eq_one hu2.ne_zero
 have hQm:(ev Q)^m=(ev N)^m:=by rw [eq,mul_pow,hp4,one_mul]
 have hD (flip:Bool):ev (F (coord h hh h384 flip))=if flip then 10*z else -10*z:=by
   have hj:=(jet h hh h384 z hz flip).2.1
   apply hu3.mul_left_cancel
   cases flip <;> simp only [Bool.false_eq_true,if_false,if_true] at hj ⊢
   · linear_combination hj+5*hz
   · linear_combination hj-5*hz
 have hEval (flip:Bool) (a:ℤ[X]):ev (evalPoly h hh h384 flip a)=a.eval₂ (Int.castRingHom (ZMod p)) z :=
   diagonal_eval h hh h384 z hz flip a
 have hMul (a b:CLoc h hh) (ha:ev a=0):ev (F (a*b))=ev b*ev (F a):=by
   simp only [F.leibniz,smul_eq_mul,map_add,map_mul,ha,zero_mul,zero_add]
 have H:=congrArg (fun x => ev (F x)) (hasse_curve p m h5 hm h384)
 change ev (F (HasseLeft h hh h384 p m))=ev (F (HasseRight h hh h384 p m)) at H
 unfold HasseLeft HasseRight at H
 simp only [hMul,map_mul,map_pow,hEval,h0,zero_mul] at H
 rw [deriv_evalPoly h hh h384 true,deriv_evalPoly h hh h384 false,map_mul,map_mul,hEval,hEval,hD true,hD false] at H
 change (ev N)^m*(C^(p-1)*(B*(10*z)))=(ev Q)^m*(C^(p-1)*(B*(-10*z))) at H
 rw [hQm] at H
 have hb:(2*(ev N)^m*C^(p-1)*(10*z))*B=0:=by linear_combination H
 have HU:IsUnit (2*(ev N)^m*C^(p-1)*(10*z)):=((hu2.mul (huN.pow m)).mul (hScale.pow (p-1))).mul hu10
 have hB:B=0:=HU.mul_left_cancel (by simpa only [mul_zero] using hb)
 unfold derivativeNumerator
 rw [eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,h0,mul_zero,zero_mul,sub_zero]
 change B*_=0
 rw [hB,zero_mul]
end
end A329105.AlgebraicDiagonal
end
section
namespace A329105.MultipleMoments
open Polynomial LaurentDerivative CurveReduction CorrespondenceLocalization LocalizedCoordinates
open LocalizedMoments AlgebraicDiagonal MomentPolynomials CuspPrecision CuspMomentConnection
open scoped PowerSeries
noncomputable section
abbrev PS:=PowerSeries ℤ
abbrev dot:=PowerSeries.derivative ℤ
def W (m:ℕ):ℤ[X]:=scale*numerator m
def pair (a b:ℕ):ℤ[X]:=derivativeNumerator b*W a-derivativeNumerator a*W b
theorem pair_cusp (p:ℕ) (hp:p.Prime) (m n:ℕ) (hm:0 < m):(p:PS)^n ∣ (pair (p^n) (p^n*m):PS):=by
 let a:=p^n
 let b:=p^n*m
 have ha:0<a:=pow_pos hp.pos n
 have hb:0<b:=Nat.mul_pos ha hm
 have mulA:connection p n*cuspMoment a=dot (cuspMoment a):=by
   change connection p n*A p n=dot (A p n)
   rw [connection,mul_assoc,mul_comm (V p n),A_mul_V,mul_one]
 have he:=dvd_mul_of_dvd_right (multiple_derivative p hp m n hm) (cuspMoment a)
 change (p:PS)^n ∣ cuspMoment a*(dot (cuspMoment b)-connection p n*cuspMoment b) at he
 have he':(p:PS)^n ∣ dot (cuspMoment b)*cuspMoment a-dot (cuspMoment a)*cuspMoment b:=by
   have H:cuspMoment a*(dot (cuspMoment b)-connection p n*cuspMoment b)=
       dot (cuspMoment b)*cuspMoment a-dot (cuspMoment a)*cuspMoment b:=by
     rw [← mulA]; ring
   rwa [H] at he
 have hf:=dvd_mul_of_dvd_right he' ((scale:PS)^(a+b))
 have hh:(pair a b:PS)=(scale:PS)^(a+b)*
     (dot (cuspMoment b)*cuspMoment a-dot (cuspMoment a)*cuspMoment b):=by
   simp only [pair,W,Polynomial.coe_sub,Polynomial.coe_mul]
   rw [←derivative_numerator a ha,←derivative_numerator b hb,←scaled_moment a ha,←scaled_moment b hb,pow_add]
   ring
 rwa [← hh] at hf
theorem pair_diagonal (p:ℕ) [hp:Fact p.Prime] (h5:5<p) (m n:ℕ) (hm:0 < m) (z:PadicInt p) (hz:6*z=1) :
   (p:PadicInt p)^n ∣ (pair (p^n) (p^n*m)).eval₂ (Int.castRingHom (PadicInt p)) z:=by
 let h:=padicHalf p h5
 let hh:=padicHalf_spec p h5
 let hu:=unit384 p h5
 let a:=pair (p^n) (p^n*m)
 rw [← diagonal_eval h hh hu z hz false a]
 apply padic_transfer p h5 n
 rw [cusp_eval h hh hu false a,map_natCast]
 have H:=map_dvd ((ins (R:=PadicInt p)).comp (CurveIntegralChart.atBranch (br h hh false) (br_const h hh false)))
   (pair_cusp p hp.out m n hm)
 simpa only [map_pow,map_natCast,RingHom.comp_apply] using H
theorem ordinary_multiple (p:ℕ) [hp:Fact p.Prime] (h5:5<p) (m n:ℕ) (hm:0 < m) (z:PadicInt p) (hz:6*z=1)
   (hu:IsUnit ((W (p^n)).eval₂ (Int.castRingHom (PadicInt p)) z)) :
   (p:PadicInt p)^n ∣ (derivativeNumerator (p^n*m)).eval₂ (Int.castRingHom (PadicInt p)) z+
     2*(W (p^n*m)).eval₂ (Int.castRingHom (PadicInt p)) z:=by
 let e:=Polynomial.eval₂RingHom (Int.castRingHom (PadicInt p)) z
 have hh:=pair_diagonal p h5 m n hm z hz
 change (p:PadicInt p)^n ∣ e (pair (p^n) (p^n*m)) at hh
 simp only [pair,map_sub,map_mul] at hh
 have hA:=ordinary_moment p h5 n n le_rfl z hz hu
 change (p:PadicInt p)^n ∣ e (derivativeNumerator (p^n))+2*e (W (p^n)) at hA
 have H:=dvd_add hh (dvd_mul_of_dvd_left hA (e (W (p^n*m))))
 have he:e (derivativeNumerator (p^n*m))*e (W (p^n))-e (derivativeNumerator (p^n))*e (W (p^n*m))+
     (e (derivativeNumerator (p^n))+2*e (W (p^n)))*e (W (p^n*m)) =
     (e (derivativeNumerator (p^n*m))+2*e (W (p^n*m)))*e (W (p^n)):=by ring
 rw [he] at H
 obtain ⟨u,hu'⟩:=hu
 change (u:PadicInt p)=e (W (p^n)) at hu'
 rw [←hu'] at H
 have H':=dvd_mul_of_dvd_left H (↑u⁻¹:PadicInt p)
 change (p:PadicInt p)^n ∣ e (derivativeNumerator (p^n*m))+2*e (W (p^n*m))
 simpa only [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using H'
private lemma numerator_one:numerator 1=1:=by
 apply Polynomial.coe_injective ℤ
 rw [← moment_numerator 1]
 simp only [Nat.sub_self,pow_zero,one_mul,Polynomial.coe_one,cuspMoment]
 apply PowerSeries.ext
 intro n
 rw [CuspSeries.coeff_ctPS]
 simp only [PowerSeries.coeff_one]
 split_ifs
 · change (AddMonoidAlgebra.single (0:CartierResidue.XYZ) (1:ℤ)).coeff 0=1
   simp [AddMonoidAlgebra.coeff_single]
 · rfl
theorem numerator_frobenius (p:ℕ) (hp:p.Prime) (n:ℕ) :
   let ρ:=Int.castRingHom (ZMod p)
   (numerator (p^(n+1))).map ρ=(numerator p).map ρ*((numerator (p^n)).map ρ)^p:=by
 dsimp only
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 apply Polynomial.coe_injective (ZMod p)
 simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.polynomial_map_coe]
 change red (numerator (p^(n+1)):PS)=red (numerator p:PS)*(red (numerator (p^n):PS))^p
 have he (k:ℕ):(red (scale:PS))^(k-1)*red (cuspMoment k)=red (numerator k:PS):=by
   simpa only [map_mul,map_pow] using congrArg red (moment_numerator k)
 have hf:=finite_frobenius p hp n
 change red (cuspMoment (p^(n+1)))=red (cuspMoment p)*(red (cuspMoment (p^n)))^p at hf
 rw [←he,←he,←he,hf,mul_pow,←pow_mul]
 have ex:p^(n+1)-1=(p-1)+(p^n-1)*p:=by
   rw [pow_succ',PaddedBlocks.mul_sub_one p (p^n) hp.pos (pow_pos hp.pos n)]
 rw [ex,pow_add]
 ring
lemma unit_of_reduction (p:ℕ) [Fact p.Prime] (a:PadicInt p) (h:PadicInt.toZMod a≠0):IsUnit a:=by
 by_contra hn
 exact h ((padic_ker p a).mpr ((PadicInt.norm_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp hn)))
theorem ordinary_from_hasse (p:ℕ) [hp:Fact p.Prime] (h5:5<p) (z:PadicInt p) (hz:6*z=1)
   (hH:(numerator p).eval₂ (Int.castRingHom (ZMod p)) (PadicInt.toZMod z)≠0) (n:ℕ) :
   IsUnit ((W (p^n)).eval₂ (Int.castRingHom (PadicInt p)) z):=by
 let ρ:=Int.castRingHom (ZMod p)
 let d:PadicInt p →+* ZMod p:=PadicInt.toZMod
 let E:=Polynomial.evalRingHom (d z)
 have hP (n:ℕ):E ((numerator (p^n)).map ρ)≠0:=by
   induction n with
   | zero => simp [numerator_one,E]
   | succ n ih =>
     rw [numerator_frobenius p hp.out n,map_mul,map_pow]
     have hf:E ((numerator p).map ρ)≠0:=by
       change ((numerator p).map ρ).eval (d z)≠0
       rwa [eval_map]
     exact mul_ne_zero hf (pow_ne_zero _ ih)
 have hA:IsUnit ((numerator (p^n)).eval₂ (Int.castRingHom (PadicInt p)) z):=by
   apply unit_of_reduction
   rw [Polynomial.hom_eval₂]
   have hc:d.comp (Int.castRingHom (PadicInt p))=ρ:=by
     apply RingHom.ext
     intro x
     exact map_intCast d x
   rw [hc,← eval_map]
   exact hP n
 have ⟨h₂,h₃,h₅⟩:=not_dvd_base p h5
 have huZ:IsUnit z:=⟨⟨z,6,by rw [mul_comm,hz],hz⟩,rfl⟩
 have hScale:IsUnit (scale.eval₂ (Int.castRingHom (PadicInt p)) z):=by
   rw [scale_at z hz,show (90:PadicInt p)=2*3^2*5 by ring]
   exact (((unit_padic_nat p 2 h₂).mul ((unit_padic_nat p 3 h₃).pow 2)).mul (unit_padic_nat p 5 h₅)).mul (huZ.pow 2)
 rw [W,eval₂_mul]
 exact hScale.mul hA
theorem ordinary_multiple_from_hasse (p:ℕ) [Fact p.Prime] (h5:5<p) (m n:ℕ) (hm:0 < m)
   (z:PadicInt p) (hz:6*z=1) (hH:(numerator p).eval₂ (Int.castRingHom (ZMod p)) (PadicInt.toZMod z)≠0) :
   (p:PadicInt p)^n ∣ (derivativeNumerator (p^n*m)).eval₂ (Int.castRingHom (PadicInt p)) z+
     2*(W (p^n*m)).eval₂ (Int.castRingHom (PadicInt p)) z :=
 ordinary_multiple p h5 m n hm z hz (ordinary_from_hasse p h5 z hz hH n)
end
end A329105.MultipleMoments
end
section
namespace A329105
open Polynomial
noncomputable def T (k:ℕ) (b c:ℤ):ℤ :=
 ((Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c)^k).coeff k
noncomputable def a (n:ℕ):ℚ :=
 (∑ k ∈ Finset.range n,((1435*k+113)*3240^(n - 1 - k)*T k 7 1*T k 10 10^2:ℤ)) /
   (n*10^(n - 1))
lemma ten_half_dvd (k:ℕ):(10:ℤ)^(k - k/2) ∣ T k 10 10:=by
 unfold T
 have hP:(X^2+C (10:ℤ)*X+C 10:ℤ[X])=X^2+C 10*(X+1):=by ring
 rw [hP,add_pow,finsetSum_coeff]
 apply Finset.dvd_sum
 intro i _
 have he:(X^2)^i*(C (10:ℤ)*(X+1))^(k-i)*((k.choose i:ℕ):ℤ[X]) =
     X^(2*i)*(C ((10:ℤ)^(k-i))*((X+1)^(k-i)*((k.choose i:ℕ):ℤ[X]))):=by
   rw [mul_pow,C_pow]; ring
 rw [he,coeff_X_pow_mul',coeff_C_mul]
 split_ifs with h
 · exact Dvd.dvd.mul_right (pow_dvd_pow 10 (by omega)) _
 · exact dvd_zero _
lemma ten_dvd (k:ℕ):(10:ℤ)^k ∣ T k 10 10^2:=by
 have h:=pow_dvd_pow_of_dvd (ten_half_dvd k) 2
 rw [← pow_mul] at h
 exact (pow_dvd_pow 10 (by omega)).trans h
noncomputable def S (n:ℕ):ℤ :=
 ∑ k ∈ Finset.range n,(1435*k+113)*324^(n-1-k)*T k 7 1*(T k 10 10^2 / 10^k)
lemma numerator_eq (n:ℕ) :
   (∑ k ∈ Finset.range n,((1435*k+113)*3240^(n-1-k)*T k 7 1*T k 10 10^2:ℤ)) =
     10^(n-1)*S n:=by
 rw [S,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k hk
 have hkn:=Finset.mem_range.mp hk
 obtain ⟨q,hq⟩:=ten_dvd k
 rw [hq,Int.mul_ediv_cancel_left _ (by positivity)]
 have h3240:(3240:ℤ)^(n-1-k)=324^(n-1-k)*10^(n-1-k):=by
   rw [← mul_pow]; norm_num
 have ht:(10:ℤ)^(n-1)=10^(n-1-k)*10^k:=by
   rw [← pow_add]; congr 1; omega
 rw [h3240,ht]; ring
lemma a_eq (n:ℕ):a n=(S n:ℚ)/n:=by
 unfold a
 rw [numerator_eq]
 push_cast
 have h:(10:ℚ)^(n-1) ≠ 0:=by positivity
 rw [mul_comm ((10:ℚ)^(n-1)) (S n:ℚ),mul_div_mul_right _ _ h]
lemma integrality_iff_dvd {n:ℕ} (hn:1 ≤ n) :
   (∃ z:ℤ,a n=z) ↔ (n:ℤ) ∣ S n:=by
 rw [a_eq]
 have h0:(n:ℚ) ≠ 0:=by positivity
 constructor
 · rintro ⟨z,hz⟩
   refine ⟨z, ?_⟩
   have he:=(div_eq_iff h0).mp hz
   exact_mod_cast he.trans (mul_comm _ _)
 · rintro ⟨z,hz⟩
   refine ⟨z,(div_eq_iff h0).mpr ?_⟩
   exact_mod_cast hz.trans (mul_comm _ _)
end A329105
end
section
namespace A329105
open Polynomial
open scoped BigOperators
abbrev F5:=ZMod 5
local instance:Fact (Nat.Prime 5):=⟨by decide⟩
noncomputable def B (k:ℕ):ℤ:=T k 10 10^2 / 10^k
def cb (k:ℕ):F5:=((2*k).choose k:ℕ)
lemma cast_Z5_eq_of_dvd_sub {x y:ℤ} (h:(5:ℤ) ∣ x-y):(x:F5)=(y:F5):=by
 obtain ⟨z,hz⟩:=h
 have hh:=congrArg (Int.castRingHom F5) hz
 simp at hh
 rw [show (5:F5)=0 by decide,zero_mul] at hh
 exact sub_eq_zero.mp hh
lemma t7_cast (k:ℕ):(T k 7 1:F5)=cb k:=by
 unfold T cb
 change (Int.castRingHom F5) _=_
 rw [← Polynomial.coeff_map]
 simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,
   Polynomial.map_C,Int.coe_castRingHom]
 have he:(X^2+C ((7:ℤ):F5)*X+C ((1:ℤ):F5):F5[X])=(X+1)^2:=by
   have h7:((7:ℤ):F5)=2:=by decide
   rw [h7]; push_cast; simp only [map_ofNat,map_one]; ring
 rw [he, ← pow_mul,Polynomial.coeff_X_add_one_pow]
lemma b_odd (m:ℕ):(B (2*m+1):F5)=0:=by
 obtain ⟨u,hu⟩:=ten_half_dvd (2*m+1)
 have hm:2*m+1-(2*m+1)/2=m+1:=by omega
 rw [hm] at hu
 have H:T (2*m+1) 10 10^2=10^(2*m+1)*(10*u^2):=by
   rw [hu,mul_pow, ← pow_mul,show (m+1)*2=(2*m+1)+1 by omega,pow_succ]
   ring
 rw [B,H,Int.mul_ediv_cancel_left _ (by positivity)]
 push_cast
 have h:(10:F5)=0:=by decide
 rw [h,zero_mul]
lemma t_even_leading (m:ℕ):(10:ℤ)^(m+1) ∣ T (2*m) 10 10 - 10^m*((2*m).choose m:ℤ):=by
 unfold T
 have hP:(X^2+C (10:ℤ)*X+C 10:ℤ[X])=X^2+C 10*(X+1):=by ring
 rw [hP,add_pow,finsetSum_coeff]
 have hs:(∑ i ∈ Finset.range (2*m+1),if i=m then (10:ℤ)^m*((2*m).choose m:ℤ) else 0) =
     (10:ℤ)^m*((2*m).choose m:ℤ):=by simp [show m<2*m+1 by omega]
 rw [← hs, ← Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro i hi
 have he:(X^2)^i*(C (10:ℤ)*(X+1))^(2*m-i)*(((2*m).choose i:ℕ):ℤ[X]) =
     X^(2*i)*(C ((10:ℤ)^(2*m-i))*((X+1)^(2*m-i)*(((2*m).choose i:ℕ):ℤ[X]))):=by
   rw [mul_pow,C_pow]; ring
 rw [he,coeff_X_pow_mul',coeff_C_mul]
 by_cases hm:i=m
 · subst i
   simp [show 2*m-m=m by omega,coeff_zero_eq_eval_zero]
 · simp only [hm,if_false,sub_zero]
   split_ifs with h
   · exact Dvd.dvd.mul_right (pow_dvd_pow 10 (by omega)) _
   · exact dvd_zero _
lemma b_even (m:ℕ):(B (2*m):F5)=(cb m)^2:=by
 obtain ⟨u,hu⟩:=t_even_leading m
 have H:T (2*m) 10 10=10^m*((2*m).choose m+10*u):=by
   rw [pow_succ] at hu
   linarith
 rw [B,H,mul_pow,← pow_mul,Nat.mul_comm m 2,Int.mul_ediv_cancel_left _ (by positivity)]
 push_cast
 have h:(10:F5)=0:=by decide
 rw [h,zero_mul,add_zero]
 rfl
lemma cb_digit (q r:ℕ) (hr:r < 5) :
   cb (5*q+r)=cb q*cb r:=by
 unfold cb
 have H:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=5)
   (n:=2*(5*q+r)) (k:=5*q+r)
 have H':=(ZMod.natCast_eq_natCast_iff ..).2 H
 push_cast at H'
 rw [H']
 have hm:(5*q+r)%5=r:=by omega
 have hd:(5*q+r)/5=q:=by omega
 rw [hm,hd]
 by_cases h:r<3
 · rw [show (2*(5*q+r))%5=2*r by omega,show (2*(5*q+r))/5=2*q by omega]
   ring
 · rw [show (2*(5*q+r))%5=2*r-5 by omega,Nat.choose_eq_zero_of_lt (by omega:2*r-5<r)]
   have hzero:(↑((2*r).choose r):F5)=0:=by
     interval_cases r <;> decide
   rw [hzero]
   simp
noncomputable def C5 (k:ℕ):F5:=(T k 7 1:F5)*(B k:F5)
lemma C5_odd (m:ℕ):C5 (2*m+1)=0:=by simp [C5,b_odd]
lemma C5_even (m:ℕ):C5 (2*m)=cb (2*m)*cb m^2:=by rw [C5,t7_cast,b_even]
lemma C5_digit (q r:ℕ) (hr:r<5) :
   C5 (5*q+r)=C5 q*(if r=0 then 1 else if r=2 then 4 else 0):=by
 by_cases hq:q%2=0
 · let m:=q/2
   have hm:q=2*m:=by dsimp [m]; omega
   rw [hm,C5_even]
   interval_cases r
   · simp only [add_zero,if_true,mul_one]
     rw [show 5*(2*m)=2*(5*m) by omega,C5_even]
     rw [show 2*(5*m)=5*(2*m)+0 by omega,cb_digit (2*m) 0 (by decide),show 5*m=5*m+0 by rfl,cb_digit m 0 (by decide)]
     simp [show cb 0=1 by decide]
   · rw [show 5*(2*m)+1=2*(5*m)+1 by omega,C5_odd]
     simp
   · rw [show 5*(2*m)+2=2*(5*m+1) by omega,C5_even]
     rw [show 2*(5*m+1)=5*(2*m)+2 by omega,cb_digit (2*m) 2 (by decide),cb_digit m 1 (by decide)]
     simp [show cb 2=1 by decide,show cb 1=2 by decide]
     ring
   · rw [show 5*(2*m)+3=2*(5*m+1)+1 by omega,C5_odd]
     simp
   · rw [C5,t7_cast,cb_digit (2*m) 4 (by decide),show cb 4=0 by decide]
     simp
 · let m:=q/2
   have hm:q=2*m+1:=by dsimp [m]; omega
   rw [hm,C5_odd,zero_mul]
   interval_cases r
   · rw [show 5*(2*m+1)+0=2*(5*m+2)+1 by omega,C5_odd]
   · rw [show 5*(2*m+1)+1=2*(5*m+3) by omega,C5_even,cb_digit m 3 (by decide),show cb 3=0 by decide]
     simp
   · rw [show 5*(2*m+1)+2=2*(5*m+3)+1 by omega,C5_odd]
   · rw [C5,t7_cast,cb_digit _ 3 (by decide),show cb 3=0 by decide]
     simp
   · rw [show 5*(2*m+1)+4=2*(5*m+4)+1 by omega,C5_odd]
lemma S_succ (n:ℕ):S (n+1)=324*S n+(1435*n+113)*T n 7 1*B n:=by
 unfold S B
 rw [Finset.sum_range_succ,Finset.mul_sum]
 simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
 congr 1
 apply Finset.sum_congr rfl
 intro k hk
 have hl:=Finset.mem_range.mp hk
 rw [show n-k=(n-1-k)+1 by omega,pow_succ]
 ring
lemma S5_succ (n:ℕ):(S (n+1):F5)=-(S n:F5)+3*C5 n:=by
 rw [S_succ]
 push_cast
 have h₁:(324:F5)=-1:=by decide
 have h₂:(1435:F5)=0:=by decide
 have h₃:(113:F5)=3:=by decide
 rw [h₁,h₂,h₃]
 unfold C5 B
 ring
lemma S5_block (q:ℕ):(S (5*(q+1)):F5)=-(S (5*q):F5):=by
 rw [show 5*(q+1)=(5*q+4)+1 by omega,S5_succ (5*q+4),S5_succ (5*q+3),S5_succ (5*q+2),
   S5_succ (5*q+1),S5_succ (5*q+0)]
 rw [C5_digit _ 4 (by decide),C5_digit _ 3 (by decide),C5_digit _ 2 (by decide),
   C5_digit _ 1 (by decide),C5_digit _ 0 (by decide)]
 simp
 have ht:(3:F5)*4=-3:=by decide
 linear_combination C5 q*ht
lemma S_mul_five (q:ℕ):(5:ℤ) ∣ S (5*q):=by
 have H:(S (5*q):F5)=0:=by
   induction q with
   | zero => simp [S]
   | succ q ih => rw [S5_block q,ih,neg_zero]
 exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
end A329105
end
section
namespace A329105
lemma central_carries {p r n j:ℕ} [hp:Fact p.Prime]
   (hn:p^r ∣ n) (hj:j < n) :
   p^(r-(n-j-1)) ∣ (j+j).choose j:=by
 let e:=n-j
 let b:=Nat.log p (j+j)+r+2
 have he:0 < e:=by dsimp [e]; omega
 have hje:j+e=n:=by dsimp [e]; omega
 rw [Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one (Nat.choose_ne_zero (by omega)),
   padicValNat_choose' (n:=j) (k:=j) (b:=b) (by dsimp [b]; omega)]
 have sub:Finset.Ico e (r+1) ⊆
     (Finset.Ico 1 b).filter (fun i => p^i ≤ j%p^i+j%p^i):=by
   intro i hi
   obtain ⟨hei,hir⟩:=Finset.mem_Ico.mp hi
   have hir':i ≤ r:=by omega
   have hnd:p^i ∣ n:=(pow_dvd_pow p hir').trans hn
   have hpow:2*e ≤ p^i:=by
     calc
       2*e ≤ 2*i:=Nat.mul_le_mul_left 2 hei
       _ ≤ 2^i:=by
         cases i with
         | zero => simp
         | succ t =>
           have h:=Nat.lt_pow_self (n:=t) (by decide:1 < 2)
           rw [pow_succ]
           omega
       _ ≤ p^i:=Nat.pow_le_pow_left hp.out.two_le _
   have hp0:0 < p^i:=pow_pos hp.out.pos _
   have hm:(j%p^i+e)%p^i=0:=by
     rw [Nat.mod_add_mod,hje,Nat.mod_eq_zero_of_dvd hnd]
   have hlt:j%p^i < p^i:=Nat.mod_lt _ hp0
   have hh:j%p^i+e=p^i:=by
     have hh':=Nat.mod_add_div (j%p^i+e) (p^i)
     have hq:(j%p^i+e)/p^i ≤ 1:=by
       apply Nat.le_of_lt_succ
       rw [Nat.div_lt_iff_lt_mul hp0]
       omega
     have hle:p^i ≤ j%p^i+e:=by
       by_contra! h
       have hz:j%p^i+e=0:=(Nat.mod_eq_of_lt h).symm.trans hm
       exact (Nat.ne_of_gt (Nat.add_pos_right _ he)) hz
     have hq':0 < (j%p^i+e)/p^i:=(Nat.le_div_iff_mul_le hp0).2 (by simpa using hle)
     rw [show (j%p^i+e)/p^i=1 by omega,hm] at hh'
     simpa using hh'.symm
   apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,by omega⟩
 have H:=Finset.card_le_card sub
 rw [Nat.card_Ico] at H
 dsimp only [e] at H
 omega
def normalized (k:ℕ):ℕ :=
 ∑ j ∈ Finset.range (k+1),k.choose j*(k+j).choose j*(j+j).choose j*6^(k-j)
lemma geometric_normalized_dvd {p r n k:ℕ} [hp:Fact p.Prime]
   (hp6:p ∣ 6) (hn:p^r ∣ n) (hk:k < n) :
   p^r ∣ 324^(n-1-k)*normalized k:=by
 rw [normalized,Finset.mul_sum]
 apply Finset.dvd_sum
 intro j hj
 have hjk:j ≤ k:=by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 have hc:=central_carries hn (hjk.trans_lt hk)
 have hp324:p ∣ 324:=hp6.trans (by decide)
 have hd:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hp324 (n-1-k)) hc) (pow_dvd_pow_of_dvd hp6 (k-j))
 rw [← pow_add, ← pow_add] at hd
 have hl:r ≤ (n-1-k)+(r-(n-j-1))+(k-j):=by omega
 apply (pow_dvd_pow p hl).trans
 have hf:=dvd_mul_of_dvd_right hd (k.choose j*(k+j).choose j)
 convert hf using 1 <;> ring
end A329105
end
section
namespace A329105
open Polynomial
lemma t7_shifted (k:ℕ) :
   T k 7 1=∑ i ∈ Finset.range (k+1),(k.choose i:ℤ)*9^(k-i)*(-1)^i*((i+i).choose i:ℤ):=by
 unfold T
 have he:(X^2+C (7:ℤ)*X+C 1:ℤ[X])=(X+C (-1))^2+C 9*X:=by
   simp only [map_neg,map_one,map_ofNat]
   ring
 rw [he,add_pow,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro i hi
 have hik:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
 rw [show ((X+C (-1:ℤ))^2)^i*(C (9:ℤ)*X)^(k-i)*((k.choose i:ℕ):ℤ[X]) =
     C ((k.choose i:ℤ)*9^(k-i))*(X+C (-1))^(i+i)*X^(k-i) by
   rw [← C_eq_natCast,mul_pow,← pow_mul,← C_pow,C_mul,show 2*i=i+i by omega]
   ring]
 rw [coeff_mul_X_pow',if_pos (Nat.sub_le k i),coeff_C_mul,coeff_X_add_C_pow,
   show k-(k-i)=i by omega,show i+i-i=i by omega]
 ring
lemma geometric_t7_three {r n k:ℕ} (hn:3^r ∣ n) (hk:k<n) :
   (3:ℤ)^r ∣ 324^(n-1-k)*T k 7 1:=by
 have:Fact (Nat.Prime 3):=⟨by decide⟩
 rw [t7_shifted,Finset.mul_sum]
 apply Finset.dvd_sum
 intro i hi
 have hik:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
 have hc:(3:ℤ)^(r-(n-i-1)) ∣ ((i+i).choose i:ℤ):=by
   exact_mod_cast central_carries hn (hik.trans_lt hk)
 have hg:=pow_dvd_pow_of_dvd (show (3:ℤ) ∣ 324 by decide) (n-1-k)
 have h9:=pow_dvd_pow_of_dvd (show (3:ℤ) ∣ 9 by decide) (k-i)
 have h:=mul_dvd_mul (mul_dvd_mul hg h9) hc
 rw [← pow_add, ← pow_add] at h
 have hd:=dvd_mul_of_dvd_right h ((k.choose i:ℤ)*(-1)^i)
 apply (pow_dvd_pow (3:ℤ) (show r ≤ (n-1-k)+(k-i)+(r-(n-i-1)) by omega)).trans
 convert hd using 1 <;> ring
lemma S_three_power {r n:ℕ} (hn:3^r ∣ n):(3:ℤ)^r ∣ S n:=by
 unfold S
 apply Finset.dvd_sum
 intro k hk
 have h:=geometric_t7_three hn (Finset.mem_range.mp hk)
 have hh:=dvd_mul_of_dvd_right h ((1435*(k:ℤ)+113)*(T k 10 10^2 / 10^k))
 convert hh using 1 <;> ring
private lemma digits_double (k:ℕ):(Nat.digits 2 (2*k)).sum=(Nat.digits 2 k).sum:=by
 rcases Nat.eq_zero_or_pos k with rfl | hk
 · simp
 · rw [Nat.digits_def' (by decide) (by omega)]
   simp [Nat.mul_mod_right,Nat.mul_div_cancel_left k (by decide:0<2)]
private lemma v2_center (k:ℕ):padicValNat 2 ((k+k).choose k)=(Nat.digits 2 k).sum:=by
 have:Fact (Nat.Prime 2):=⟨by decide⟩
 have h:=sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p:=2) (k:=k) (n:=k)
 rw [show k+k=2*k by omega,digits_double] at h
 rw [show k+k=2*k by omega]
 omega
lemma geometric_half_two {r n k:ℕ} (hn:2^r ∣ n) (hk:k<n) :
   (2:ℤ)^((k+(r-(n-1-k))+1)/2) ∣ T k 10 10:=by
 have:Fact (Nat.Prime 2):=⟨by decide⟩
 unfold T
 rw [show (X^2+C (10:ℤ)*X+C 10:ℤ[X])=(X^2+C 10)+C 10*X by ring,add_pow,finsetSum_coeff]
 apply Finset.dvd_sum
 intro i hi
 have hik:i≤k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
 have he:(X^2+C (10:ℤ))^i*(C 10*X)^(k-i)*((k.choose i:ℕ):ℤ[X]) =
     C (((k.choose i:ℤ))*10^(k-i))*(expand ℤ 2 ((X+C (10:ℤ))^i))*X^(k-i):=by
   rw [← C_eq_natCast,mul_pow,← C_pow,C_mul]
   simp only [map_pow,map_add,expand_X,expand_C]
   ring
 rw [he,coeff_mul_X_pow',if_pos (Nat.sub_le k i),coeff_C_mul,show k-(k-i)=i by omega,coeff_expand (by decide:0<2)]
 split_ifs with h
 · obtain ⟨j,hj⟩:=h
   rw [hj,show 2*j/2=j by omega,coeff_X_add_C_pow]
   have hc:=central_carries hn (show 2*j<n by omega)
   have hne:(2*j+2*j).choose (2*j) ≠ 0:=Nat.choose_ne_zero (by omega)
   rw [Nat.pow_dvd_iff_le_padicValNat (by decide:2≠1) hne,v2_center,digits_double] at hc
   have hb:(2:ℤ)^(r-(n-2*j-1)) ∣ ((2*j).choose j:ℤ):=by
     have hne':(j+j).choose j ≠ 0:=Nat.choose_ne_zero (by omega)
     have h':(2:ℕ)^(r-(n-2*j-1)) ∣ (j+j).choose j:=by
       rw [Nat.pow_dvd_iff_le_padicValNat (by decide:2≠1) hne',v2_center]
       exact hc
     have h'':(2:ℕ)^(r-(n-2*j-1)) ∣ (2*j).choose j:=by
       simpa only [two_mul] using h'
     exact_mod_cast h''
   have hd:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (show (2:ℤ)∣10 by decide) (k-2*j))
     (pow_dvd_pow_of_dvd (show (2:ℤ)∣10 by decide) (2*j-j))) hb
   rw [← pow_add,← pow_add] at hd
   have hle:(k+(r-(n-1-k))+1)/2 ≤ (k-2*j)+(2*j-j)+(r-(n-2*j-1)):=by omega
   apply (pow_dvd_pow (2:ℤ) hle).trans
   convert dvd_mul_of_dvd_right hd (k.choose (2*j):ℤ) using 1 <;> ring
 · simp
lemma geometric_B_two {r n k:ℕ} (hn:2^r ∣ n) (hk:k<n) :
   (2:ℤ)^r ∣ 324^(n-1-k)*(T k 10 10^2 / 10^k):=by
 let t:=r-(n-1-k)
 obtain ⟨z,hz⟩:=ten_dvd k
 have hs:=pow_dvd_pow_of_dvd (geometric_half_two hn hk) 2
 rw [← pow_mul,hz] at hs
 have h₀:k+t ≤ ((k+t+1)/2)*2:=by omega
 have hh:=(pow_dvd_pow (2:ℤ) h₀).trans hs
 rw [pow_add,show (10:ℤ)=2*5 by decide,mul_pow,mul_assoc] at hh
 have h2:(2:ℤ)^t ∣ 5^k*z:=(mul_dvd_mul_iff_left (by positivity:(2:ℤ)^k ≠ 0)).mp hh
 have hc:IsCoprime (2:ℤ) 5:=⟨-2,1,by decide⟩
 have hz':(2:ℤ)^t ∣ z:=((hc.pow_left).pow_right).dvd_of_dvd_mul_left h2
 have hg:=pow_dvd_pow_of_dvd (show (2:ℤ)∣324 by decide) (n-1-k)
 have h:=mul_dvd_mul hg hz'
 rw [← pow_add] at h
 rw [hz,Int.mul_ediv_cancel_left _ (by positivity)]
 exact (pow_dvd_pow (2:ℤ) (show r ≤ n-1-k+t by dsimp [t]; omega)).trans h
lemma S_two_power {r n:ℕ} (hn:2^r ∣ n):(2:ℤ)^r ∣ S n:=by
 unfold S
 apply Finset.dvd_sum
 intro k hk
 have h:=geometric_B_two hn (Finset.mem_range.mp hk)
 have hh:=dvd_mul_of_dvd_right h ((1435*(k:ℤ)+113)*T k 7 1)
 convert hh using 1 <;> ring
theorem integrality_small_primes (u v w:ℕ) (hw:w≤1) :
   ∃ z:ℤ,a (2^u*3^v*5^w)=z:=by
 let n:ℕ:=2^u*3^v*5^w
 have hn:1≤n:=by change 0<n; dsimp [n]; positivity
 apply (integrality_iff_dvd hn).2
 have h2:(2:ℕ)^u∣n:=by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
 have h3:(3:ℕ)^v∣n:=by dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have h5:(5:ℤ)^w∣S n:=by
   dsimp [n]
   interval_cases w
   · simp
   · simpa only [pow_one,mul_comm (2^u*3^v) 5] using S_mul_five (2^u*3^v)
 have c23:IsCoprime (2:ℤ) 3:=⟨-1,1,by decide⟩
 have c25:IsCoprime (2:ℤ) 5:=⟨-2,1,by decide⟩
 have c35:IsCoprime (3:ℤ) 5:=⟨2,-1,by decide⟩
 have h23:(2:ℤ)^u*3^v ∣ S n:=((c23.pow_left).pow_right).mul_dvd (S_two_power h2) (S_three_power h3)
 have c:IsCoprime ((2:ℤ)^u*3^v) (5^w):=((c25.pow_left).pow_right).mul_left ((c35.pow_left).pow_right)
 simpa only [n,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using c.mul_dvd h23 h5
end A329105
end
section
namespace A329105
noncomputable def bt (g:ℤ) (D:ℕ → ℤ) (n:ℕ):ℤ :=
 ∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)*g^(n-j)*D j
noncomputable def adjacent (g α β:ℤ) (D:ℕ → ℤ) (j:ℕ):ℤ :=
 (α*j+β)*D j+α*g*j*D (j-1)
lemma bt_weighted (g α β:ℤ) (D:ℕ → ℤ) (n:ℕ) :
   bt g (adjacent g α β D) n=(α*n+β)*bt g D n:=by
 have shift:(∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)*g^(n-j)*(α*g*j*D (j-1))) =
     ∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)*g^(n-j)*(α*((n:ℤ)-j)*D j):=by
   rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun j =>
     (n.choose j:ℤ)*g^(n-j)*(α*((n:ℤ)-j)*D j))]
   simp only [Nat.cast_zero,mul_zero,zero_mul,sub_self,add_zero,Nat.add_sub_cancel]
   apply Finset.sum_congr rfl
   intro j hj
   have hjn:=Finset.mem_range.mp hj
   have hC:(n.choose (j+1):ℤ)*((j:ℤ)+1)=(n.choose j:ℤ)*((n:ℤ)-j):=by
     rw [← Int.ofNat_sub hjn.le]
     exact_mod_cast (Nat.choose_succ_right_eq n j)
   have he:n-j=(n-(j+1))+1:=by omega
   push_cast
   conv_rhs => rw [he,pow_succ]
   linear_combination α*g^(n-(j+1))*g*D j*hC
 unfold bt adjacent
 simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
 rw [shift, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j _
 ring
noncomputable def geoBT (g:ℤ) (H:ℕ → ℤ) (n:ℕ):ℤ :=
 ∑ j ∈ Finset.range n,(n.choose (j+1):ℤ)*g^(n-1-j)*H j
lemma geoBT_succ (g:ℤ) (H:ℕ → ℤ) (n:ℕ) :
   geoBT g H (n+1)=g*geoBT g H n+bt g H n:=by
 unfold geoBT bt
 simp only [Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib]
 rw [add_comm]
 congr 1
 rw [Finset.sum_range_succ (f:=fun j => (n.choose (j+1):ℤ)*g^(n-j)*H j)]
 simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn:=Finset.mem_range.mp hj
 have he:n-j=(n-1-j)+1:=by omega
 rw [he,pow_succ]
 ring
lemma S_as_geoBT (D:ℕ → ℤ) (hD:∀ n,bt 324 D n=T n 7 1*B n) (n:ℕ) :
   S n=geoBT 324 (adjacent 324 1435 113 D) n:=by
 induction n with
 | zero => simp [S,geoBT]
 | succ n ih =>
   rw [S_succ,geoBT_succ,ih,bt_weighted,hD]
   ring
private lemma geoBT_succ_last (g:ℤ) (H:ℕ → ℤ) (n:ℕ) :
   geoBT g H (n+1)=(∑ j ∈ Finset.range n,((n+1).choose (j+1):ℤ)*g^(n-j)*H j)+H n:=by
 rw [geoBT,Finset.sum_range_succ]
 simp
private lemma geoBT_prefix_dvd (g:ℤ) (H:ℕ → ℤ) (n:ℕ)
   (hn:∀ j<n,((j:ℤ)+1) ∣ H j) :
   ((n:ℤ)+1) ∣ ∑ j ∈ Finset.range n,((n+1).choose (j+1):ℤ)*g^(n-j)*H j:=by
 apply Finset.dvd_sum
 intro j hj
 obtain ⟨z,hz⟩:=hn j (Finset.mem_range.mp hj)
 refine ⟨(n.choose j:ℤ)*g^(n-j)*z, ?_⟩
 have hC:((n:ℤ)+1)*(n.choose j:ℤ)=((n+1).choose (j+1):ℤ)*((j:ℤ)+1):=by
   exact_mod_cast Nat.add_one_mul_choose_eq n j
 rw [hz]
 linear_combination -g^(n-j)*z*hC
lemma geoBT_dvd_iff (g:ℤ) (H:ℕ → ℤ) :
   (∀ n:ℕ,((n:ℤ)+1) ∣ geoBT g H (n+1)) ↔ ∀ n:ℕ,((n:ℤ)+1) ∣ H n:=by
 constructor
 · intro h n
   induction n using Nat.strong_induction_on with
   | h n ih =>
     have hn:=geoBT_prefix_dvd g H n ih
     have Hn:=dvd_sub (h n) hn
     rw [geoBT_succ_last,add_sub_cancel_left] at Hn
     exact Hn
 · intro h n
   rw [geoBT_succ_last]
   exact dvd_add (geoBT_prefix_dvd g H n (fun j _ => h j)) (h n)
noncomputable def btInverse (g:ℤ) (F:ℕ → ℤ) (n:ℕ):ℤ :=
 F n - ∑ j:Fin n,(n.choose j.val:ℤ)*g^(n-j.val)*btInverse g F j.val
termination_by n
decreasing_by exact j.isLt
lemma bt_btInverse (g:ℤ) (F:ℕ → ℤ) (n:ℕ):bt g (btInverse g F) n=F n:=by
 rw [bt,Finset.sum_range_succ]
 simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one,one_mul]
 have H:=Fin.sum_univ_eq_sum_range (fun j => (n.choose j:ℤ)*g^(n-j)*btInverse g F j) n
 conv_lhs => arg 2; rw [btInverse,H]
 ring
noncomputable def translated:ℕ → ℤ:=btInverse 324 (fun n => T n 7 1*B n)
theorem integrality_iff_translated :
   (∀ n:ℕ,1≤n → ∃ z:ℤ,a n=z) ↔
     ∀ j:ℕ,((j:ℤ)+1) ∣ adjacent 324 1435 113 translated j:=by
 rw [← geoBT_dvd_iff 324 (adjacent 324 1435 113 translated)]
 have hd:∀ n,bt 324 translated n=T n 7 1*B n:=bt_btInverse _ _
 simp only [← S_as_geoBT translated hd]
 constructor
 · intro H j
   exact_mod_cast (integrality_iff_dvd (by omega:1≤j+1)).1 (H (j+1) (by omega))
 · intro H n hn
   obtain ⟨j,rfl⟩:∃ j,n=j+1:=⟨n-1,by omega⟩
   exact (integrality_iff_dvd hn).2 (by exact_mod_cast H j)
lemma adjacent_dvd_iff_fixed_of_dvd (j:ℕ) (d:ℤ) (hj:d ∣ (j:ℤ)+1) :
   d ∣ adjacent 324 1435 113 translated j ↔
     d ∣ 1322*translated j+464940*translated (j-1):=by
 have hd:d ∣ (j+1)*(1435*translated j+464940*translated (j-1)) :=
   hj.trans (dvd_mul_right _ _)
 have h:(j+1)*(1435*translated j+464940*translated (j-1))-
     adjacent 324 1435 113 translated j=1322*translated j+464940*translated (j-1):=by
   unfold adjacent
   ring
 rw [← h]
 exact ⟨fun H => dvd_sub hd H,fun H => by
   have H':=dvd_sub hd H
   rwa [sub_sub_cancel] at H'⟩
lemma adjacent_dvd_iff_fixed (j:ℕ) :
   ((j:ℤ)+1) ∣ adjacent 324 1435 113 translated j ↔
     ((j:ℤ)+1) ∣ 1322*translated j+464940*translated (j-1) :=
 adjacent_dvd_iff_fixed_of_dvd j _ dvd_rfl
theorem integrality_iff_fixed_moments :
   (∀ n:ℕ,1≤n → ∃ z:ℤ,a n=z) ↔
     ∀ j:ℕ,((j:ℤ)+1) ∣ 1322*translated j+464940*translated (j-1):=by
 simpa only [adjacent_dvd_iff_fixed] using integrality_iff_translated
theorem integrality_at_index_of_fixed_moments (n:ℕ) (hn:1 ≤ n)
   (hLocal:∀ (p r j:ℕ),p.Prime → 5 ≤ p → p ∣ n → p^r ∣ (j+1) →
     (p:ℤ)^r ∣ 1322*translated j+464940*translated (j-1)):∃ z:ℤ,a n=z:=by
 apply (integrality_iff_dvd hn).2
 rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
 intro p r hp hd
 by_cases hr:r=0
 · simp [hr]
 have hpn:p ∣ n:=by
   simpa only [pow_one] using ((pow_dvd_pow p (by omega:1≤r)).trans hd:p^1 ∣ n)
 have h:(p:ℤ)^r ∣ S n:=by
   by_cases h2:p=2
   · subst p; exact S_two_power hd
   by_cases h3:p=3
   · subst p; exact S_three_power hd
   have hp5:5 ≤ p:=by
     have h:=hp.two_le
     by_contra! hlt
     interval_cases p <;> contradiction
   rw [S_as_geoBT translated (bt_btInverse 324 _) n,geoBT]
   apply Finset.dvd_sum
   intro j hj
   let c:=n.choose (j+1)
   let d:=(p^r).gcd (j+1)
   have hc:n*(n-1).choose j=c*(j+1):=by
     obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
     simpa [c] using Nat.add_one_mul_choose_eq m j
   have ht:p^r ∣ c*d:=by
     have h1:p^r ∣ c*(p^r):=dvd_mul_left _ _
     have h2:p^r ∣ c*(j+1):=hc ▸ hd.trans (dvd_mul_right _ _)
     simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd h1 h2
   obtain ⟨e,_,he⟩:=(Nat.dvd_prime_pow (show p.Prime from hp)).mp
     (Nat.gcd_dvd_left (p^r) (j+1))
   have hloc:=hLocal p e j hp hp5 hpn (he ▸ Nat.gcd_dvd_right (p^r) (j+1))
   have hdiv:(d:ℤ) ∣ (j:ℤ)+1:=by
     exact_mod_cast Nat.gcd_dvd_right (p^r) (j+1)
   have hdj:(d:ℤ) ∣ adjacent 324 1435 113 translated j:=by
     apply (adjacent_dvd_iff_fixed_of_dvd j (d:ℤ) hdiv).2
     change ((p^r).gcd (j+1):ℤ) ∣ _
     rw [he,Nat.cast_pow]
     exact hloc
   have H:=(show (p:ℤ)^r ∣ (c:ℤ)*(d:ℤ) by exact_mod_cast ht).trans
     (mul_dvd_mul (dvd_refl (c:ℤ)) hdj)
   simpa [c,mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_left H (324^(n-1-j))
 simpa using Int.natAbs_dvd_natAbs.mpr h
theorem integrality_of_fixed_moments_at_large_primes
   (hLocal:∀ (p r j:ℕ),p.Prime → 5 ≤ p → p^r ∣ (j+1) →
     (p:ℤ)^r ∣ 1322*translated j+464940*translated (j-1)) :
   ∀ n:ℕ,1 ≤ n → ∃ z:ℤ,a n=z:=by
 intro n hn
 exact integrality_at_index_of_fixed_moments n hn (fun p r j hp hp5 _ hd => hLocal p r j hp hp5 hd)
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
section Tensor
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B]
private noncomputable def leftEmbed:Laurent A →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl A B)
private noncomputable def rightEmbed:Laurent B →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr A B)
noncomputable def tensor (f:Laurent A) (g:Laurent B):Laurent (A × B) :=
 leftEmbed f*rightEmbed g
lemma tensor_pow (f:Laurent A) (g:Laurent B) (k:ℕ) :
   tensor f g^k=tensor (f^k) (g^k):=by
 simp [tensor,mul_pow]
lemma tensor_mul (f h:Laurent A) (g j:Laurent B) :
   tensor f g*tensor h j=tensor (f*h) (g*j):=by
 simp only [tensor,map_mul]
 ring
@[simp] lemma tensor_add_left (f g:Laurent A) (h:Laurent B) :
   tensor (f+g) h=tensor f h+tensor g h:=by simp [tensor,add_mul]
@[simp] lemma tensor_add_right (f:Laurent A) (g h:Laurent B) :
   tensor f (g+h)=tensor f g+tensor f h:=by simp [tensor,mul_add]
lemma tensor_coeff (f:Laurent A) (g:Laurent B) (a:A) (b:B) :
   (tensor f g).coeff (a,b)=f.coeff a*g.coeff b:=by
 classical
 induction f using induction_single_add with
 | hs i c =>
   induction g using induction_single_add with
   | hs j d =>
     by_cases hi:i=a <;> by_cases hj:j=b <;>
       simp [tensor,leftEmbed,rightEmbed,mapDomain_single,single_mul_single,
         coeff_single,hi,hj]
   | ha f g hf hg => simp only [tensor_add_right,coeff_add,Finsupp.add_apply,hf,hg,mul_add]
 | ha f g hf hg => simp only [tensor_add_left,coeff_add,Finsupp.add_apply,hf,hg,add_mul]
end Tensor
noncomputable def shiftedTri (b c:ℤ):Laurent ℤ :=
 LaurentPolynomial.T (-1)*(Polynomial.toLaurent
   (Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c))
lemma shiftedTri_explicit (b c:ℤ):shiftedTri b c =
   single 1 1+single 0 b+single (-1) c:=by
 simp only [shiftedTri,map_add,map_mul,Polynomial.toLaurent_X_pow,
   Polynomial.toLaurent_X,Polynomial.toLaurent_C,LaurentPolynomial.T,LaurentPolynomial.C,
   mul_add,single_mul_single]
 norm_num
lemma shiftedTri_moment (b c:ℤ) (k:ℕ):(shiftedTri b c^k).coeff 0=T k b c:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_zero,LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ k
noncomputable def unshifted:Laurent XYZ :=
 tensor (shiftedTri 7 1) (tensor (shiftedTri 10 10) (shiftedTri 10 10))
noncomputable def goodF:Laurent XYZ:=unshifted - 3240
lemma goodF_explicit:goodF =
   (7+single (1,0,0) 1+single (-1,0,0) 1)*
     (10+single (0,1,0) 1+10*single (0,-1,0) 1)*
     (10+single (0,0,1) 1+10*single (0,0,-1) 1)-3240:=by
 unfold goodF unshifted tensor leftEmbed rightEmbed
 simp only [shiftedTri_explicit,map_mul,map_add,mapDomainRingHom_apply,mapDomain_single,AddMonoidHom.inl_apply,AddMonoidHom.inr_apply]
 have h7:(single (0:XYZ) (7:ℤ):Laurent XYZ)=7:=by
   change AddMonoidAlgebra.singleZeroRingHom (7:ℤ)=7
   exact map_ofNat _ _
 have h10:(single (0:XYZ) (10:ℤ):Laurent XYZ)=10:=by
   change AddMonoidAlgebra.singleZeroRingHom (10:ℤ)=10
   exact map_ofNat _ _
 have he (e:XYZ):(single e (10:ℤ):Laurent XYZ)=10*single e 1:=by
   rw [← h10,single_mul_single,zero_add,mul_one]
 change (single (1,0,0) 1+single (0,0,0) 7+single (-1,0,0) 1)*
   ((single (0,1,0) 1+single (0,0,0) 10+single (0,-1,0) 10)*
     (single (0,0,1) 1+single (0,0,0) 10+single (0,0,-1) 10))-3240=_
 rw [show (single (0,0,0) (7:ℤ):Laurent XYZ)=7 from h7,
   show (single (0,0,0) (10:ℤ):Laurent XYZ)=10 from h10,he (0,-1,0),he (0,0,-1)]
 ring
private lemma B_scale (k:ℕ):10^k*B k=T k 10 10^2:=by
 obtain ⟨a,ha⟩:=ten_dvd k
 rw [B,ha,Int.mul_ediv_cancel_left _ (by positivity)]
lemma unshifted_moment (k:ℕ):(unshifted^k).coeff 0=10^k*(T k 7 1*B k):=by
 change (tensor (shiftedTri 7 1) (tensor (shiftedTri 10 10) (shiftedTri 10 10))^k).coeff
   (0,(0,0))=_
 rw [tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_moment]
 rw [← pow_two, ← B_scale]
 ring
lemma bt_inj {g:ℤ} {D E:ℕ → ℤ}
   (h:∀ n,bt g D n=bt g E n):D=E:=by
 funext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have he:=h n
   rw [bt,bt,Finset.sum_range_succ,Finset.sum_range_succ] at he
   have heq:∑ j ∈ Finset.range n,(n.choose j:ℤ)*g^(n-j)*D j =
       ∑ j ∈ Finset.range n,(n.choose j:ℤ)*g^(n-j)*E j:=by
     apply Finset.sum_congr rfl
     intro j hj
     rw [ih j (Finset.mem_range.mp hj)]
   rw [heq] at he
   simpa using he
private lemma bt_scale (g q:ℤ) (D:ℕ → ℤ) (n:ℕ) :
   bt (q*g) (fun j => q^j*D j) n=q^n*bt g D n:=by
 unfold bt
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have h:n-j+j=n:=by have:=Finset.mem_range.mp hj; omega
 have hq:q^(n-j)*q^j=q^n:=by rw [← pow_add,h]
 rw [mul_pow]
 linear_combination ↑(n.choose j)*g^(n-j)*D j*hq
private lemma bt_goodF (n:ℕ) :
   bt 3240 (fun j => (goodF^j).coeff 0) n=(unshifted^n).coeff 0:=by
 have h:unshifted=goodF+3240:=by simp [goodF]
 nth_rw 1 [h]
 rw [add_pow,coeff_sum,Finsupp.finsetSum_apply]
 unfold bt
 apply Finset.sum_congr rfl
 intro j _
 have he:goodF^j*3240^(n-j)*(n.choose j:Laurent XYZ) =
     ((3240^(n-j)*(n.choose j:ℤ):ℤ):Laurent XYZ)*goodF^j:=by push_cast; ring
 rw [he,coeff_int_mul]
 ring
theorem goodF_moment (k:ℕ):(goodF^k).coeff 0=10^k*translated k:=by
 have h:∀ n,bt 3240 (fun j => (goodF^j).coeff 0) n =
     bt 3240 (fun j => 10^j*translated j) n:=by
   intro n
   rw [bt_goodF,unshifted_moment,show (3240:ℤ)=10*324 by decide,bt_scale]
   simp [translated,bt_btInverse]
 exact congrFun (bt_inj h) k
noncomputable def goodH:Laurent XYZ:=1322*goodF+4649400
lemma shiftedTri_bound (b c e:ℤ) (h:(shiftedTri b c).coeff e ≠ 0) :
   e.natAbs ≤ 1:=by
 classical
 by_contra! hne
 have h1:(1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have h0:(0:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have hm:(-1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 exact h (by simp only [shiftedTri_explicit,coeff_add,Finsupp.add_apply,
   coeff_single,Finsupp.single_apply,h1,h0,hm,if_false,add_zero])
@[simp] lemma const_coeff_off_zero {A:Type*} [AddCommGroup A] (z:ℤ) (e:A) (he:e ≠ 0) :
   (z:Laurent A).coeff e=0:=by
 have h:((1:Laurent A).coeff e)=0:=by
   change (single (0:A) 1:Laurent A).coeff e=0
   simp [coeff_single,Ne.symm he]
 simpa only [mul_one,h,mul_zero] using coeff_int_mul (1:Laurent A) z e
lemma goodF_box:InBox goodF 1:=by
 intro e h
 by_cases he:e=0
 · subst e; simp
 · have hs:unshifted.coeff e ≠ 0:=by
     have hz:=const_coeff_off_zero 3240 e he
     change (3240:Laurent XYZ).coeff e=0 at hz
     simpa only [goodF,coeff_sub,Finsupp.sub_apply,hz,sub_zero] using h
   rcases e with ⟨x,y,z⟩
   rw [unshifted,tensor_coeff,tensor_coeff] at hs
   exact ⟨shiftedTri_bound 7 1 x (left_ne_zero_of_mul hs),
     shiftedTri_bound 10 10 y (left_ne_zero_of_mul (right_ne_zero_of_mul hs)),
     shiftedTri_bound 10 10 z (right_ne_zero_of_mul (right_ne_zero_of_mul hs))⟩
lemma goodH_box:InBox goodH 1:=by
 intro e h
 by_cases he:e=0
 · subst e; simp
 · apply goodF_box e
   intro hz
   apply h
   change ((((1322:ℤ):Laurent XYZ)*goodF)+((4649400:ℤ): Laurent XYZ)).coeff e=0
   simp only [coeff_add,Finsupp.add_apply,coeff_int_mul,hz,mul_zero,
     const_coeff_off_zero 4649400 e he,add_zero]
lemma goodH_moment (k:ℕ):(goodF^k*goodH).coeff 0 =
   10^(k+1)*(1322*translated (k+1)+464940*translated k):=by
 have h:goodF^k*goodH=(1322:ℤ)*goodF^(k+1)+(4649400:ℤ)*goodF^k:=by
   push_cast
   rw [goodH,pow_succ]
   ring
 rw [h,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul,goodF_moment,goodF_moment]
 rw [pow_succ (10:ℤ) k]
 ring
theorem good_moments_of_cartier (p r j:ℕ) (hp:p.Prime) (hp5:5<p)
   (hd:p^r ∣ j+1) (hCartier:∃ W:XYZ → ℤ,
     CartierCondition p r W ∧ ∀ e,(p:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e) :
   (p:ℤ)^r ∣ 1322*translated j+464940*translated (j-1):=by
 by_cases hr:r=0
 · simp [hr]
 cases j with
 | zero =>
   have h₁:2 ≤ p^r:=by
     calc 2 ≤ p:=hp.two_le
          _ ≤ p^r:=by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ r by omega)
   exact False.elim (by have:=Nat.le_of_dvd (by decide:0 < 0+1) hd; omega)
 | succ k =>
   obtain ⟨W,hw,hW⟩:=hCartier
   have hres:=dvd_const_of_cartier p r k hp hd goodF goodH W hw hW
   rw [goodH_moment] at hres
   have hprime:Nat.Coprime p 10:=hp.coprime_iff_not_dvd.mpr (by
     intro h₁
     have h₂:p ∣ 2*5:=h₁
     rcases hp.dvd_mul.mp h₂ with hh | hh
     · have:=Nat.le_of_dvd (by decide:0 < 2) hh; omega
     · have:=Nat.le_of_dvd (by decide:0 < 5) hh; omega)
   have hc:IsCoprime (p:ℤ) 10:=hprime.isCoprime
   simpa using ((hc.pow_left (m:=r)).pow_right (n:=k+1)).dvd_of_dvd_mul_left hres
theorem integrality_of_cartier_at_primes
   (hFive:∀ r j:ℕ,5^r ∣ (j+1) →
     (5:ℤ)^r ∣ 1322*translated j+464940*translated (j-1))
   (hCartier:∀ p r:ℕ,p.Prime → 5 < p → ∃ W:XYZ → ℤ,
     CartierCondition p r W ∧ ∀ e,(p:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e) :
   ∀ n:ℕ,1 ≤ n → ∃ z:ℤ,a n=z:=by
 apply integrality_of_fixed_moments_at_large_primes
 intro p r j hp hp5 hd
 by_cases h:p=5
 · subst p; exact hFive r j hd
 have hg:5<p:=by omega
 exact good_moments_of_cartier p r j hp hg hd (hCartier p r hp hg)
end A329105
end
section
namespace A329105.PrimeLaurentMoments
open Polynomial MomentPolynomials FiniteMomentEvaluation DiagonalLaurent MultipleMoments AlgebraicDiagonal
noncomputable section
lemma F_map (R:Type*) [CommRing R]:(F:Torus R)=coeffMap R goodF:=by
 rw [goodF_explicit,F_explicit]
 simp only [map_sub,map_add,map_mul,map_ofNat,AddMonoidAlgebra.mapRingHom_single,map_one]
private lemma red_eval {R S:Type*} [CommRing R] [CommRing S] (ρ:R →+* S) (t:R) (a:ℤ[X]) :
   ρ (a.eval₂ (Int.castRingHom R) t)=a.eval₂ (Int.castRingHom S) (ρ t):=by
 rw [Polynomial.hom_eval₂]
 congr 1
 apply RingHom.ext
 intro x
 exact map_intCast ρ x
private theorem unit_z {R:Type*} [CommRing R] (z:R) (hz:6*z=1):IsUnit z :=
 ⟨⟨z,6,by rw [mul_comm,hz],hz⟩,rfl⟩
private theorem unit_scale {R:Type*} [CommRing R] (z:R) (hz:6*z=1)
   (hu2:IsUnit (2:R)) (hu3:IsUnit (3:R)) (hu5:IsUnit (5:R)):IsUnit (scale.eval₂ (Int.castRingHom R) z):=by
 rw [scale_at z hz,show (90:R)=2*3^2*5 by ring]
 exact (((hu2.mul (hu3.pow 2)).mul hu5).mul ((unit_z z hz).pow 2))
private theorem unit_six (p:ℕ) [Fact p.Prime] (h5:5<p):IsUnit (6:PadicInt p):=by
 have h:=not_dvd_base p h5
 rw [show (6:PadicInt p)=2*3 by ring]
 exact (unit_padic_nat p 2 h.1).mul (unit_padic_nat p 3 h.2.1)
private def sixth (p:ℕ) [Fact p.Prime] (h5:5<p):PadicInt p:=↑((unit_six p h5).unit⁻¹)
private lemma sixth_eq (p:ℕ) [Fact p.Prime] (h5:5<p):(6:PadicInt p)*sixth p h5=1:=by
 let u:=(unit_six p h5).unit
 change (6:PadicInt p)*↑u⁻¹=1
 calc
   _=(u:PadicInt p)*↑u⁻¹:=congrArg (fun x:PadicInt p => x*↑u⁻¹) (unit_six p h5).unit_spec.symm
   _=_:=by rw [←Units.val_mul,mul_inv_cancel,Units.val_one]
theorem ordinary_torus (p r k:ℕ) [hp:Fact p.Prime] (h5:5<p) (hk:p^r∣k+2)
   (hH:((F:Torus (ZMod p))^(p-1)).coeff 0≠0) :
   ((F^k*(22*F-45*Fa)):Torus (ZMod (p^r))).coeff 0=0:=by
 let z:=sixth p h5
 have hz:(6:PadicInt p)*z=1:=sixth_eq p h5
 let z₀:=PadicInt.toZMod z
 have hz₀:(6:ZMod p)*z₀=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg PadicInt.toZMod hz
 have huu:IsUnit ((-z₀^4)^(p-1)):=((unit_z z₀ hz₀).pow 4).neg.pow _
 have hA:(numerator p).eval₂ (Int.castRingHom (ZMod p)) z₀≠0:=by
   rw [moment_at z₀ hz₀ p]
   exact mul_ne_zero huu.ne_zero hH
 obtain ⟨m,hm⟩:=hk
 have hm₀:0 < m:=by
   by_contra h
   have hz:m=0:=by omega
   rw [hz,mul_zero] at hm
   omega
 have H:=ordinary_multiple_from_hasse p h5 m r hm₀ z hz hA
 rw [←hm] at H
 let ρ:PadicInt p →+* ZMod (p^r):=PadicInt.toZModPow r
 let t:=ρ z
 have ht:(6:ZMod (p^r))*t=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg ρ hz
 have hker:∀ a:PadicInt p,(p:PadicInt p)^r∣a → ρ a=0:=by
   intro a ha
   rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
   exact ha
 have H':=hker _ H
 simp only [map_add,map_mul,map_ofNat,red_eval,W] at H'
 have hkz:(k+2:ZMod (p^r))=0:=by
   simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,zero_mul] using
     congrArg (fun n:ℕ => (n:ZMod (p^r))) hm
 have eq:=weighted_at t ht k hkz
 change (derivativeNumerator (k+2)).eval₂ (Int.castRingHom (ZMod (p^r))) t+
   2*(scale*numerator (k+2)).eval₂ (Int.castRingHom (ZMod (p^r))) t=0 at H'
 rw [H',mul_zero] at eq
 have hunit (j:ℕ) (hj:¬p∣j):IsUnit (j:ZMod (p^r)):=by
   simpa only [map_natCast] using (unit_padic_nat p j hj).map ρ
 have ⟨h₂,h₃,h₅⟩:=not_dvd_base p h5
 have hS:=unit_scale t ht (hunit 2 h₂) (hunit 3 h₃) (hunit 5 h₅)
 have u:=(hS.mul ((unit_z t ht).pow 2)).mul (((unit_z t ht).pow 4).neg.pow k)
 apply u.mul_left_cancel
 rw [mul_zero]
 exact eq.symm
theorem hasse_torus (p:ℕ) [hp:Fact p.Prime] (h5:5<p)
   (hH:((F:Torus (ZMod p))^(p-1)).coeff 0=0) :
   ((F^(p-2)*Fa):Torus (ZMod p)).coeff 0=0:=by
 let z:=PadicInt.toZMod (sixth p h5)
 have hz:(6:ZMod p)*z=1:=by
   simpa only [map_mul,map_ofNat,map_one] using congrArg (PadicInt.toZMod (p:=p)) (sixth_eq p h5)
 have hpOdd:=hp.out.odd_of_ne_two (by omega)
 obtain ⟨m,hm⟩:=hpOdd
 have he:p-2+2=p:=Nat.sub_add_cancel (by omega)
 have he1:p-2+1=p-1:=by omega
 have hA:(numerator p).eval₂ (Int.castRingHom (ZMod p)) z=0:=by rw [moment_at z hz,hH,mul_zero]
 have H:=hasse_moment_derivative p m h5 hm z hz hA
 have hchar:(↑(p-2)+2:ZMod p)=0:=by
   simpa only [Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self] using congrArg (fun n:ℕ => (n:ZMod p)) he
 have eq:=weighted_at z hz (p-2) hchar
 rw [he,H,eval₂_mul,hA,mul_zero,mul_zero,add_zero,mul_zero] at eq
 have hunit (j:ℕ) (hj:¬p∣j):IsUnit (j:ZMod p):=by
   simpa only [map_natCast] using (unit_padic_nat p j hj).map PadicInt.toZMod
 have ⟨h₂,h₃,h₅⟩:=not_dvd_base p h5
 have hS:=unit_scale z hz (hunit 2 h₂) (hunit 3 h₃) (hunit 5 h₅)
 have u:=(hS.mul ((unit_z z hz).pow 2)).mul (((unit_z z hz).pow 4).neg.pow (p-2))
 have hv:((F^(p-2)*(22*F-45*Fa)):Torus (ZMod p)).coeff 0=0:=by
   apply u.mul_left_cancel
   rw [mul_zero]
   exact eq.symm
 have hw:((F^(p-2)*(22*F-45*Fa)):Torus (ZMod p)).coeff 0=-45*((F^(p-2)*Fa):Torus (ZMod p)).coeff 0:=by
   rw [mul_sub]
   have ex (a:ZMod p) (b:Torus (ZMod p)):F^(p-2)*(scalar (ZMod p) a*b)=scalar (ZMod p) a*(F^(p-2)*b):=by ring
   rw [← map_ofNat (scalar (ZMod p)) 22,← map_ofNat (scalar (ZMod p)) 45,ex,ex]
   rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scal_mul,coeff_scal_mul,←pow_succ (F:Torus (ZMod p)) (p-2),he1,hH,mul_zero,zero_sub]
   ring
 rw [hw] at hv
 have h45:IsUnit (-(45:ZMod p)):=by rw [show (45:ZMod p)=3^2*5 by ring]; exact (((hunit 3 h₃).pow 2).mul (hunit 5 h₅)).neg
 apply h45.mul_left_cancel
 rw [mul_zero]
 exact hv
end
end A329105.PrimeLaurentMoments
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma pole_add (hF:MonicVertex w F) (k:ℕ) (H J:Laurent XYZ) :
   pole hF k (H+J)=pole hF k H+pole hF k J:=by
 symm
 apply pole_eq
 · obtain ⟨a,ha⟩:=pole_bounded hF k H
   obtain ⟨b,hb⟩:=pole_bounded hF k J
   refine ⟨max a b,fun e he => ?_⟩
   simp only [Pi.add_apply,ha e ((le_max_left a b).trans_lt he),
     hb e ((le_max_right a b).trans_lt he),add_zero]
 · funext e
   rw [act_add_right,act_pole,act_pole,coeff_add,Finsupp.add_apply]
lemma InBox.zero_eq_cast {H:Laurent XYZ} (h:InBox H 0) :
   H=((H.coeff 0:ℤ):Laurent XYZ):=by
 classical
 ext e
 change H.coeff e=(single (0:XYZ) (H.coeff 0):Laurent XYZ).coeff e
 by_cases he:e=0
 · subst e; simp
 · rw [coeff_single,Finsupp.single_apply,if_neg (Ne.symm he)]
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=h e hn
   exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
     (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
       (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))
lemma cube_first_term {p k:ℕ} (hp:p.Prime) (hk:0 < k) (hkp:k ≤ p)
   (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   stride p hp.ne_zero (F^(p-k)*H) =
     ((F^(p-k)*H).coeff 0:Laurent XYZ):=by
 have hb:=(hf.pow (p-k)).mul hH
 have hb':InBox (F^(p-k)*H) (p*1-1):=by
   simpa only [mul_one,show p-k+(k-1)=p-1 by omega] using hb
 have hs:=(InBox.stride hp.pos (by decide:0<1) hb').zero_eq_cast
 simpa only [stride_coeff,select,smul_zero] using hs
lemma pow_dvd_mul_of_weighted (P:ℤ) {u v s t:ℕ} {x:ℤ}
   (huv:u ≤ v) (hst:t ≤ (v-u)+s) (h:P^s ∣ P^u*x):P^t ∣ P^v*x:=by
 apply (pow_dvd_pow P hst).trans
 have hh:=mul_dvd_mul (dvd_refl (P^(v-u))) h
 rw [← pow_add, ← mul_assoc, ← pow_add,Nat.sub_add_cancel huv] at hh
 exact hh
lemma pole_iterate_expansion (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (k l r n:ℕ) (hkl:k ≤ p*l) (hr:0<r) (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^shiftSum a *
       select (p^n) (pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e:=by
 simpa only [select,smul_smul,pow_succ' p n] using
   pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)
theorem iterates_of_pole_two_certificate (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1) (S:Laurent XYZ → Prop)
   (hseed:S F) (hS:∀ H,S H → InBox H 1)
   (hzero:∀ H,S H → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (hstep:∀ H,S H → ∃ J Q:Laurent XYZ,S J ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H))=J+((p:ℤ):Laurent XYZ)*Q)
   (n:ℕ) :
   (∀ H,S H → ∀ e,(p:ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
   (∀ k:ℕ,0<k → ∀ H,InBox H (k-1) → ∀ e,
     (p:ℤ)^(n-1) ∣ (p:ℤ)^poleWeight k*select (p^n) (pole hF k H) e):=by
 induction n with
 | zero => simp
 | succ n ih =>
   constructor
   · intro H hH e
     have hex:=pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
     refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*1-2)*H))
     have hK:InBox K (1+j-1):=lift_numerator_box hp (by decide) (by decide)
       (by omega) hbox (hS H hH)
     change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
     by_cases hj:j=0
     · have hb:=cube_first_term hp (by decide:0<2) (by omega:2≤p) hbox (hS H hH)
       obtain ⟨b,hb0⟩:=hzero H hH
       have hK0:K=((F^(p-2)*H).coeff 0:Laurent XYZ):=by
         simpa only [K,hj,pow_zero,one_mul,mul_one] using hb
       rw [hj,pow_zero,one_mul,add_zero,hK0]
       rw [← mul_one ((F^(p-2)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
       change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0*select (p^n) (pole hF 2 F) e
       rw [hb0,mul_assoc,pow_succ']
       exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
     by_cases hj1:j=1
     · obtain ⟨J,Q,hJ,hQ,hK1⟩:=hstep H hH
       have heK:K=J+((p:ℤ):Laurent XYZ)*Q:=by
         simpa only [K,hj1,pow_one,mul_one] using hK1
       rw [hj1,pow_one,heK,pole_add,pole_const_mul]
       change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
         (p:ℤ)*select (p^n) (pole hF 2 Q) e)
       rw [mul_add]
       apply dvd_add
       · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
       · rw [← mul_assoc, ← pow_two]
         apply pow_dvd_mul_of_weighted (u:=poleWeight 2) (s:=n-1)
         · decide
         · have:poleWeight 2=0:=rfl
           omega
         · exact ih.2 2 (by decide) Q hQ e
     · apply pow_dvd_mul_of_weighted (u:=poleWeight (1+j)) (s:=n-1)
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · exact ih.2 _ (by omega) K hK e
   · intro k hk H hH e
     by_cases hn:n=0
     · simp [hn]
     let l:=firstPole p k
     have hl:0<l:=firstPole_pos p k
     have hkl:k≤p*l:=firstPole_bound hp.pos hk
     have hex:=pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
     have hex':(p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
         (select (p^(n+1)) (pole hF k H) e -
           ∑ a:Fin l → Fin (n+1),(p:ℤ)^shiftSum a *
             select (p^n) (pole hF (l+shiftSum a)
               (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
       dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
     rw [mul_sub,Finset.mul_sum] at hex'
     refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
     have hK:InBox K (l+j-1):=lift_numerator_box hp hk hl hkl hbox hH
     change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k*((p:ℤ)^j*select (p^n) (pole hF (l+j) K) e)
     by_cases hj:j=0
     · by_cases hl1:l=1
       · have hb:=cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
         have heK:K=((F^(p-k)*H).coeff 0:Laurent XYZ):=by
           simpa only [K,hj,hl1,pow_zero,one_mul,mul_one] using hb
         rw [hj,hl1,add_zero,pow_zero,one_mul,heK,
           ← mul_one ((F^(p-k)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
         exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
       · rw [← mul_assoc, ← pow_add]
         have hh:=weight_large_pole hp5 (show 1 < firstPole p k by change 1<l; omega)
         apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
         · simpa only [hj,add_zero] using (Nat.le_of_succ_le hh)
         · simp only [hj,add_zero]; change poleWeight l+1 ≤ poleWeight k at hh; omega
         · exact ih.2 _ (by omega) K hK e
     · rw [← mul_assoc, ← pow_add]
       have hh:=weight_correction hp5 hk (show 0<j by omega)
       change poleWeight (l+j)+1≤j+poleWeight k at hh
       apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
       · omega
       · omega
       · exact ih.2 _ (by omega) K hK e
theorem cartier_of_cube_vanishing (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1)
   (hzero:∀ H,InBox H 1 → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (H:Laurent XYZ) (hH:InBox H 1) (r:ℕ) :
   CartierCondition p r (pole hF 2 H):=by
 apply (cartierCondition_iff_select ..).2
 intro s _ e
 have hstep:∀ A,InBox A 1 → ∃ J Q:Laurent XYZ,InBox J 1 ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*A))=J+((p:ℤ):Laurent XYZ)*Q:=by
   intro A hA
   have hb:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1) hp
     (by decide) (by decide) (by omega) hbox hA
   refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
   · simpa only [pow_one,mul_one] using hb
   · intro a ha; exact (ha (by rfl)).elim
 exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
   hbox (fun _ h => h) hzero hstep s).1 H hH e
private lemma stride_dilate_mul (p:ℕ) (hp:p ≠ 0) (f g:Laurent XYZ) :
   stride p hp (dilate p f*g)=f*stride p hp g:=by
 ext e
 simp only [stride_coeff, ← act_coeff]
 have h:(dilate p f*g).coeff=act (dilate p f) g.coeff :=
   funext fun a => (act_coeff (dilate p f) g a).symm
 rw [h,select_act]
lemma stride_const_mul (p:ℕ) (hp:p ≠ 0) (c:ℤ) (f:Laurent XYZ) :
   stride p hp ((c:Laurent XYZ)*f)=(c:Laurent XYZ)*stride p hp f:=by
 ext e
 rw [coeff_int_mul]
 change (((c:Laurent XYZ)*f).coeff (p • e))=c*f.coeff (p • e)
 exact coeff_int_mul _ _ _
theorem correction_balance (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H:Laurent XYZ) (hH:InBox H 1) :
   ((p:ℤ):Laurent XYZ)*stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
     (((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F - stride p hp.ne_zero (F^(2*p-2)*H):=by
 have hP:F^p*(F^(p-2)*H)=F^(2*p-2)*H:=by
   rw [← mul_assoc, ← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
 have heq:((p:ℤ):Laurent XYZ)*(correction p F*(F^(p-2)*H)) =
     dilate p F*(F^(p-2)*H)-F^(2*p-2)*H:=by
   rw [← hP, ← sub_mul,correction_eq p hp F,sub_sub_cancel,mul_assoc]
 have hs:∀ A B:Laurent XYZ,
     stride p hp.ne_zero (A-B)=stride p hp.ne_zero A-stride p hp.ne_zero B:=by
   intro A B
   ext e
   rfl
 rw [← stride_const_mul,heq,hs,stride_dilate_mul,
   cube_first_term hp (by decide:0<2) hp.two_le hbox hH,mul_comm F]
lemma InBox.const_mul {H:Laurent XYZ} {r:ℕ} (h:InBox H r) (z:ℤ) :
   InBox ((z:Laurent XYZ)*H) r:=by
 intro e he
 apply h
 intro hh
 exact he (by rw [coeff_int_mul,hh,mul_zero])
theorem correction_of_mod_square (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H J:Laurent XYZ) (hH:InBox H 1) (hJ:InBox J 1) (b:ℤ)
   (hb:(F^(p-2)*H).coeff 0=(p:ℤ)*b)
   (hN:∀ e,(p:ℤ)^2 ∣
     (2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
       stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J).coeff e) :
   ∃ Q:Laurent XYZ,InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
       (J-(b:Laurent XYZ)*F)+((p:ℤ):Laurent XYZ)*Q:=by
 let K:=stride p hp.ne_zero (correction p F*(F^(p-2)*H))
 let J':=J-(b:Laurent XYZ)*F
 let R:=K-J'
 have hK:InBox K 1:=by
   have h:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1)
     hp (by decide) (by decide) (by simpa using hp.two_le) hbox hH
   simpa only [K,pow_one,mul_one] using h
 have hR:InBox R 1:=hK.sub (hJ.sub (hbox.const_mul b))
 have hd:∀ e,(p:ℤ) ∣ R.coeff e:=by
   intro e
   have heq:((p:ℤ):Laurent XYZ)*R =
       2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
         stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J:=by
     have h:=correction_balance p hp hbox H hH
     change ((p:ℤ):Laurent XYZ)*K=_ at h
     dsimp only [R,J']
     rw [mul_sub,h,hb,Int.cast_mul,mul_sub]
     ring
   have h:=hN e
   rw [← heq,coeff_int_mul,pow_two] at h
   have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.ne_zero
   exact (mul_dvd_mul_iff_left hp0).mp h
 let Q:Laurent XYZ:=ofCoeff (R.coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
 have hq:∀ e,Q.coeff e=R.coeff e/(p:ℤ) :=
   fun _ => Finsupp.mapRange_apply (hf:=by simp)
 refine ⟨Q, ?_, ?_⟩
 · intro e he
   apply hR
   intro hr
   exact he (by rw [hq,hr,Int.zero_ediv])
 · have hqeq:((p:ℤ):Laurent XYZ)*Q=R:=by
     ext e
     rw [coeff_int_mul,hq,Int.mul_ediv_cancel' (hd e)]
   rw [hqeq]
   change K=J'+R
   dsimp only [R]
   abel
end A329105.CartierResidue
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
def vertexWeight:XYZ →+ ℤ:=xExp+yExp+zExp
private lemma goodF_top_coeff:goodF.coeff (1,1,1)=1:=by
 have h0:(3240:Laurent XYZ).coeff (1,1,1)=0:=by
   change (single (0:XYZ) 3240:Laurent XYZ).coeff (1,1,1)=0
   simp only [coeff_single,Finsupp.single_apply]
   rfl
 have hone (b c:ℤ):(shiftedTri b c).coeff 1=1:=by
   rw [shiftedTri_explicit]
   simp only [coeff_add,Finsupp.add_apply,coeff_single,Finsupp.single_apply]
   norm_num
 rw [goodF,coeff_sub,Finsupp.sub_apply,h0,sub_zero,unshifted,tensor_coeff,tensor_coeff]
 simp [hone]
noncomputable def cubeVertex (F:Laurent XYZ) (hF:InBox F 1)
   (hTop:F.coeff (1,1,1)=1):MonicVertex vertexWeight F :=
 MonicVertex.of_top vertexWeight F (1,1,1) hTop (by
   intro e he ht
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=hF e hn
   change 3 ≤ e.1+e.2.1+e.2.2 at he
   have hx':e.1 ≤ (e.1.natAbs:ℤ):=Int.le_natAbs
   have hy':e.2.1 ≤ (e.2.1.natAbs:ℤ):=Int.le_natAbs
   have hz':e.2.2 ≤ (e.2.2.natAbs:ℤ):=Int.le_natAbs
   exact ht (Prod.ext (by change e.1=(1:ℤ); omega)
     (Prod.ext (by change e.2.1=(1:ℤ); omega) (by change e.2.2=(1:ℤ); omega))))
noncomputable def goodF_vertex:MonicVertex vertexWeight goodF :=
 cubeVertex goodF goodF_box goodF_top_coeff
theorem goodF_cartier_of_cube_vanishing (p r:ℕ) (hp:p.Prime) (hp5:5 < p)
   (hzero:∀ H,InBox H 1 → (p:ℤ) ∣ (goodF^(p-2)*H).coeff 0) :
   ∃ W:XYZ → ℤ,CartierCondition p r W ∧
     ∀ e,(p:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e:=by
 refine ⟨pole goodF_vertex 2 goodH,cartier_of_cube_vanishing goodF_vertex p hp (by omega)
   goodF_box hzero goodH goodH_box r, ?_⟩
 intro e
 rw [act_pole,sub_self]
 exact dvd_zero _
theorem goodF_cartier_of_certificate (p r:ℕ) (hp:p.Prime) (hp5:5 < p)
   (S:Laurent XYZ → Prop) (hF:S goodF) (hH:S goodH)
   (hS:∀ H,S H → InBox H 1)
   (hzero:∀ H,S H → (p:ℤ) ∣ (goodF^(p-2)*H).coeff 0)
   (hstep:∀ H,S H → ∃ J Q:Laurent XYZ,S J ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p goodF*(goodF^(p-2)*H))=J+((p:ℤ):Laurent XYZ)*Q) :
   ∃ W:XYZ → ℤ,CartierCondition p r W ∧
     ∀ e,(p:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e:=by
 refine ⟨pole goodF_vertex 2 goodH,(cartierCondition_iff_select ..).2 ?_, ?_⟩
 · intro s _ e
   exact (iterates_of_pole_two_certificate goodF_vertex p hp (by omega) goodF_box S
     hF hS hzero hstep s).1 goodH hH e
 · intro e
   rw [act_pole,sub_self]
   exact dvd_zero _
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
lemma boxedAdd {H J:Laurent XYZ} (hH:InBox H 1) (hJ:InBox J 1) :
   InBox (H+J) 1:=by
 intro e he
 by_cases hh:H.coeff e=0
 · apply hJ
   intro hj
   exact he (by simp only [coeff_add,Finsupp.add_apply,hh,hj,add_zero])
 · exact hH e hh
lemma boxedZero:InBox (0:Laurent XYZ) 1:=by
 intro e he
 exact (he (by rfl)).elim
lemma boxedScalar (c:ℤ):InBox (c:Laurent XYZ) 1:=by
 classical
 intro e he
 change (single (0:XYZ) c:Laurent XYZ).coeff e ≠ 0 at he
 have h:e=0:=by
   by_contra hn
   exact he (by simp only [coeff_single,Finsupp.single_apply,Ne.symm hn,if_false])
 subst e
 simp
lemma stride_add (p:ℕ) (hp:p ≠ 0) (H J:Laurent XYZ) :
   stride p hp (H+J)=stride p hp H+stride p hp J:=by
 ext e
 rfl
theorem goodF_single_seed (p r:ℕ) (hp:p.Prime) (hp5:5 < p)
   (hm:(p:ℤ) ∣ 4649400) (c:ℤ)
   (hb:(p:ℤ) ∣ (goodF^(p-1)).coeff 0)
   (hN:∀ e,(p:ℤ)^2 ∣
     (2*((((goodF^(p-1)).coeff 0:ℤ):Laurent XYZ)*goodF) -
       stride p hp.ne_zero (goodF^(2*p-1))-((p:ℤ):Laurent XYZ)*((c:Laurent XYZ)*goodF)).coeff e) :
   ∃ W:XYZ → ℤ,CartierCondition p r W ∧
     ∀ e,(p:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e:=by
 let P:=goodF^(p-2)
 let C:=correction p goodF*P
 let S:Laurent XYZ → Prop:=fun H => ∃ a:ℤ, ∃ Q:Laurent XYZ,
   InBox Q 1 ∧ H=(a:Laurent XYZ)*goodF+((p:ℤ):Laurent XYZ)*Q
 have hp1:P*goodF=goodF^(p-1):=by
   dsimp [P]
   rw [← pow_succ,show p-2+1=p-1 by omega]
 have hp2:goodF^(2*p-2)*goodF=goodF^(2*p-1):=by
   rw [← pow_succ,show 2*p-2+1=2*p-1 by omega]
 obtain ⟨b,hb0⟩:=hb
 have hb':(P*goodF).coeff 0=(p:ℤ)*b:=by rwa [hp1]
 obtain ⟨Q0,hQ0,hK0⟩:=correction_of_mod_square p hp goodF_box goodF
   ((c:Laurent XYZ)*goodF) goodF_box (goodF_box.const_mul c) b hb' (by
     intro e; change _ ∣ (2*((((P*goodF).coeff 0:ℤ):Laurent XYZ)*goodF) -
       stride p hp.ne_zero (goodF^(2*p-2)*goodF)-((p:ℤ):Laurent XYZ)*((c:Laurent XYZ)*goodF)).coeff e
     rw [hp1,hp2]
     exact hN e)
 have hK:stride p hp.ne_zero (C*goodF)=((c-b:ℤ):Laurent XYZ)*goodF+((p:ℤ):Laurent XYZ)*Q0:=by
   have h:correction p goodF*(P*goodF)=C*goodF:=by simp [C,mul_assoc]
   rw [← h,hK0]
   push_cast
   ring
 refine goodF_cartier_of_certificate p r hp hp5 S ?_ ?_ ?_ ?_ ?_
 · refine ⟨1,0,boxedZero,?_⟩
   simp
 · obtain ⟨a,ha⟩:=hm
   refine ⟨1322,(a:Laurent XYZ),boxedScalar a, ?_⟩
   rw [goodH, ← Int.cast_mul, ← ha]
   rfl
 · rintro H ⟨a,Q,hQ,rfl⟩
   exact boxedAdd (goodF_box.const_mul a) (hQ.const_mul p)
 · rintro H ⟨a,Q,_,rfl⟩
   change (p:ℤ) ∣ (P*((a:Laurent XYZ)*goodF+((p:ℤ):Laurent XYZ)*Q)).coeff 0
   have he:P*((a:Laurent XYZ)*goodF+((p:ℤ):Laurent XYZ)*Q) =
       (a:Laurent XYZ)*(P*goodF)+((p:ℤ):Laurent XYZ)*(P*Q):=by ring
   rw [he,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul,hp1]
   exact dvd_add (dvd_mul_of_dvd_right ⟨b,hb0⟩ _) (dvd_mul_right _ _)
 · rintro H ⟨a,Q,hQ,rfl⟩
   let A:=stride p hp.ne_zero (C*Q)
   have hA:InBox A 1:=by
     have hh:=lift_numerator_box (F:=goodF) (k:=2) (l:=1) (j:=1) hp
       (by decide) (by decide) (by omega) goodF_box hQ
     simpa only [A,C,P,pow_one,mul_one,mul_assoc] using hh
   let J:Laurent XYZ:=((a*(c-b):ℤ):Laurent XYZ)*goodF
   refine ⟨J,(a:Laurent XYZ)*Q0+A,⟨a*(c-b),0,boxedZero,by simp [J]⟩,
     boxedAdd (hQ0.const_mul a) hA,?_⟩
   have he:correction p goodF*(P*((a:Laurent XYZ)*goodF+((p:ℤ):Laurent XYZ)*Q)) =
       (a:Laurent XYZ)*(C*goodF)+((p:ℤ):Laurent XYZ)*(C*Q):=by dsimp [C]; ring
   change stride p hp.ne_zero _=_
   rw [he,stride_add,stride_const_mul,stride_const_mul,hK]
   dsimp only [A,J]
   push_cast
   ring
end A329105
end
section
namespace A329105
open Polynomial CartierResidue AddMonoidAlgebra
open scoped BigOperators
private noncomputable def triP (b c:ℤ):ℤ[X]:=X^2+C b*X+C c
private lemma triP_coeff_succ (b c:ℤ) (n k:ℕ) :
   ((triP b c)^(n+1)).coeff k =
     (if 2≤k then ((triP b c)^n).coeff (k-2) else 0)+
     b*(if 1≤k then ((triP b c)^n).coeff (k-1) else 0)+c*((triP b c)^n).coeff k:=by
 rw [pow_succ',triP,add_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,mul_assoc,
   coeff_C_mul,coeff_C_mul,coeff_X_pow_mul', ← pow_one X,coeff_X_pow_mul']
def denseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 List.ofFn fun k:Fin (xs.length+2) =>
   (if 2≤k.val then xs[k.val-2]?.getD 0 else 0)+
   b*(if 1≤k.val then xs[k.val-1]?.getD 0 else 0)+c*xs[k.val]?.getD 0
def denseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => denseStep b c (denseRow b c n)
lemma denseRow_length (b c:ℤ) (n:ℕ):(denseRow b c n).length=2*n+1:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [denseRow,denseStep,List.length_ofFn,ih]; omega
private lemma denseRow_eq (b c:ℤ) (n k:ℕ) :
   (denseRow b c n)[k]?.getD 0=((triP b c)^n).coeff k:=by
 induction n generalizing k with
 | zero => cases k <;> simp [denseRow,Polynomial.coeff_one]
 | succ n ih =>
   by_cases hk:k < (denseRow b c (n+1)).length
   · have h':k < (denseRow b c n).length+2:=by
       simpa only [denseRow,denseStep,List.length_ofFn] using hk
     simp only [denseRow,denseStep,List.getElem?_ofFn,h',dif_pos,Option.getD_some,ih]
     exact (triP_coeff_succ b c n k).symm
   · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk),Option.getD_none]
     symm
     apply Polynomial.coeff_eq_zero_of_natDegree_lt
     rw [denseRow_length] at hk
     have hd:(triP b c).natDegree ≤ 2:=by unfold triP; compute_degree!
     have hn:((triP b c)^(n+1)).natDegree ≤ (n+1)*2 :=
       Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
     omega
def fastDenseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 (List.zipWith (fun x y => x+b*y) ([0,0]++xs) ([0]++xs++[0])).zipWith
   (fun x y => x+c*y) (xs++[0,0])
private lemma padded_entry (xs:List ℤ) (a b k:ℕ) (hk:k<a+xs.length+b) :
   (List.replicate a 0 ++ xs ++ List.replicate b 0)[k]? =
     some (if a≤k then xs[k-a]?.getD 0 else 0):=by
 by_cases ha:a≤k
 · by_cases hx:k<a+xs.length
   · have h':k-a<xs.length:=by omega
     simp [List.getElem?_append,h',Nat.not_lt_of_ge ha,ha]
   · have h':xs.length≤k-a:=by omega
     have h'':k-a-xs.length<b:=by omega
     simp [List.getElem?_append,h',h'',ha]
 · have h':k<a:=by omega
   simp [List.getElem?_append,h',ha]
private lemma fastDenseStep_eq (b c:ℤ) (xs:List ℤ):fastDenseStep b c xs=denseStep b c xs:=by
 apply List.ext_getElem?
 intro k
 by_cases hk:k<xs.length+2
 · have h₁:=padded_entry xs 2 0 k (by omega)
   have h₂:=padded_entry xs 1 1 k (by omega)
   have h₀:=padded_entry xs 0 2 k (by omega)
   simp only [List.replicate,List.append_nil,List.nil_append,zero_le, ↓reduceIte,Nat.sub_zero] at h₁ h₂ h₀
   simp only [fastDenseStep,denseStep,List.getElem?_zipWith,List.getElem?_ofFn,hk,dif_pos]
   rw [h₁,h₂,h₀]
 · have h₁:k ≥ (fastDenseStep b c xs).length:=by
     simp [fastDenseStep,List.length_zipWith,Nat.add_comm,Nat.add_left_comm]
     omega
   have h₂:k ≥ (denseStep b c xs).length:=by simp only [denseStep,List.length_ofFn]; omega
   rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
def fastDenseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => fastDenseStep b c (fastDenseRow b c n)
lemma fastDenseRow_eq (b c:ℤ) (n:ℕ):fastDenseRow b c n=denseRow b c n:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [fastDenseRow,ih,fastDenseStep_eq,denseRow]
def fastTri (b c:ℤ) (n:ℕ) (e:ℤ):ℤ :=
 if 0≤e+n then (fastDenseRow b c n)[(e+n).toNat]?.getD 0 else 0
lemma shiftedTri_coeff_formula (b c:ℤ) (n:ℕ) (e:ℤ) :
   (shiftedTri b c^n).coeff e=fastTri b c n e:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_comm (n:ℤ) e]
 unfold fastTri
 split_ifs with h
 · rw [fastDenseRow_eq,denseRow_eq]
   have he:(((e+(n:ℤ)).toNat:ℕ):ℤ)=e+n:=Int.toNat_of_nonneg h
   rw [← he]
   rw [LaurentPolynomial.coeff_toLaurent]
   exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ (e+n).toNat
 · by_contra hn
   have hs:=Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩:=Finset.mem_map.mp hs
   change (k:ℤ)=e+n at hk
   omega
def calcF (n:ℕ) (e:XYZ):ℤ :=
 ∑ k ∈ Finset.range (n+1),(n.choose k:ℤ)*(-3240)^(n-k)*
   fastTri 7 1 k e.1*fastTri 10 10 k e.2.1*fastTri 10 10 k e.2.2
theorem calcF_eq (n:ℕ) (e:XYZ):(goodF^n).coeff e=calcF n e:=by
 rw [show goodF=unshifted+((-3240:ℤ):Laurent XYZ) by simp [goodF,sub_eq_add_neg],
   add_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,calcF]
 apply Finset.sum_congr rfl
 intro k _
 have he:unshifted^k*((-3240:ℤ):Laurent XYZ)^(n-k)*(n.choose k:Laurent XYZ) =
     ((((n.choose k:ℤ)*(-3240)^(n-k)):ℤ):Laurent XYZ)*unshifted^k:=by
   push_cast
   ring
 rw [he,coeff_int_mul]
 rcases e with ⟨x,y,z⟩
 rw [unshifted,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_coeff_formula,mul_assoc]
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
open scoped BigOperators
private noncomputable def plusX:Laurent ℤ:=LaurentPolynomial.T 1+1
private noncomputable def minusX:Laurent ℤ:=LaurentPolynomial.T (-1)+1
private lemma power_plusX (n:ℕ) (e:ℤ):(plusX^n).coeff e =
   if 0 ≤ e then (n.choose e.toNat:ℤ) else 0:=by
 have h:plusX=Polynomial.toLaurent ((Polynomial.X:Polynomial ℤ)+1):=by
   rw [map_add,Polynomial.toLaurent_X,map_one,plusX]
 rw [h, ← map_pow,LaurentPolynomial.coeff_toLaurent]
 split_ifs with he
 · have hin:=Int.toNat_of_nonneg he
   nth_rw 1 [← hin]
   rw [show (↑e.toNat:ℤ)=Nat.castEmbedding (R:=ℤ) e.toNat by rfl,
     Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective]
   exact Polynomial.coeff_X_add_one_pow ℤ n e.toNat
 · by_contra hn
   rw [← LaurentPolynomial.coeff_toLaurent] at hn
   have hs:=Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩:=Finset.mem_map.mp hs
   change (k:ℤ)=e at hk
   omega
private lemma mixed_power (k j:ℕ):plusX^k*minusX^j =
   LaurentPolynomial.T (-(j:ℤ))*plusX^(k+j):=by
 have h:minusX=LaurentPolynomial.T (-1)*plusX:=by
   simp only [minusX,plusX,mul_add,mul_one,← LaurentPolynomial.T_add]
   rw [show (-1:ℤ)+1=0 by decide,LaurentPolynomial.T_zero,add_comm]
 rw [h,mul_pow,LaurentPolynomial.T_pow,pow_add]
 simp only [Int.reduceNeg,mul_neg,mul_one]
 ring
noncomputable def fiveL:Laurent (ℤ × ℤ) :=
 tensor plusX (1:Laurent ℤ)*(6+tensor minusX (shiftedTri 2 1))
noncomputable def fiveF:Laurent XYZ:=tensor (shiftedTri 7 1) fiveL - 324
noncomputable def fiveH:Laurent XYZ:=1322*fiveF+464940
private def calcL (k:ℕ) (x y:ℤ):ℤ :=
 ∑ j ∈ Finset.range (k+1),(k.choose j:ℤ)*6^(k-j) *
   (if 0 ≤ x+j then ((k+j).choose (x+j).toNat:ℤ) else 0)*fastTri 2 1 j y
private lemma calcL_eq (k:ℕ) (x y:ℤ):(fiveL^k).coeff (x,y)=calcL k x y:=by
 rw [fiveL,mul_pow,tensor_pow,one_pow,add_comm (6:Laurent (ℤ × ℤ)),add_pow,
   Finset.mul_sum,coeff_sum,Finsupp.finsetSum_apply,calcL]
 apply Finset.sum_congr rfl
 intro j _
 have h:tensor minusX (shiftedTri 2 1)^j*6^(k-j)*(k.choose j:Laurent (ℤ × ℤ)) =
     ((((k.choose j:ℤ)*6^(k-j)):ℤ):Laurent (ℤ × ℤ)) *
       tensor (minusX^j) (shiftedTri 2 1^j):=by
   rw [tensor_pow]
   push_cast
   ring
 rw [h,mul_left_comm,coeff_int_mul,tensor_mul,one_mul,tensor_coeff,mixed_power]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul,neg_neg,add_comm (j:ℤ) x,
   power_plusX,shiftedTri_coeff_formula]
 ring
def calcFiveF (k:ℕ) (e:XYZ):ℤ :=
 ∑ i ∈ Finset.range (k+1),(k.choose i:ℤ)*(-324)^(k-i)*fastTri 7 1 i e.1*calcL i e.2.1 e.2.2
lemma calcFiveF_eq (n:ℕ) (e:XYZ):(fiveF^n).coeff e=calcFiveF n e:=by
 rw [show fiveF=tensor (shiftedTri 7 1) fiveL+((-324:ℤ):Laurent XYZ) by simp [fiveF,sub_eq_add_neg],
   add_pow,coeff_sum,Finsupp.finsetSum_apply,calcFiveF]
 apply Finset.sum_congr rfl
 intro k _
 have he:tensor (shiftedTri 7 1) fiveL^k*((-324:ℤ):Laurent XYZ)^(n-k)*(n.choose k:Laurent XYZ) =
     ((((n.choose k:ℤ)*(-324)^(n-k)):ℤ):Laurent XYZ) *
       tensor (shiftedTri 7 1^k) (fiveL^k):=by
   rw [tensor_pow]
   push_cast
   ring
 rcases e with ⟨x,y,z⟩
 rw [he,coeff_int_mul,tensor_coeff,calcL_eq,shiftedTri_coeff_formula]
 ring
private lemma T_two_one (k:ℕ):T k 2 1=((k+k).choose k:ℤ):=by
 unfold T
 rw [show (Polynomial.X^2+Polynomial.C (2:ℤ)*Polynomial.X+Polynomial.C 1) =
     (Polynomial.X+1)^2 by simp only [map_one,map_ofNat]; ring,
   ← pow_mul,show 2*k=k+k by omega,Polynomial.coeff_X_add_one_pow]
lemma fiveL_moment (k:ℕ):(fiveL^k).coeff (0,0)=(normalized k:ℤ):=by
 rw [calcL_eq,calcL,normalized,Nat.cast_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [← shiftedTri_coeff_formula,shiftedTri_moment,T_two_one]
 simp only [zero_add,Nat.cast_nonneg,if_true,Int.toNat_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 ring
lemma fiveF_moment_of_normalized (h:∀ k,B k=(normalized k:ℤ)) (n:ℕ) :
   (fiveF^n).coeff 0=translated n:=by
 apply congrFun (bt_inj (g:=324) ?_) n
 intro m
 have hm:tensor (shiftedTri 7 1) fiveL=fiveF+324:=by simp [fiveF]
 have he:bt 324 (fun k => (fiveF^k).coeff 0) m=((fiveF+324)^m).coeff 0:=by
   rw [bt,add_pow,coeff_sum,Finsupp.finsetSum_apply]
   apply Finset.sum_congr rfl
   intro k _
   have hr:fiveF^k*324^(m-k)*(m.choose k:Laurent XYZ)=
       ((((m.choose k:ℤ)*324^(m-k)):ℤ):Laurent XYZ)*fiveF^k:=by
     push_cast
     ring
   rw [hr,coeff_int_mul]
 rw [he,← hm,tensor_pow,translated,bt_btInverse]
 change (tensor (shiftedTri 7 1^m) (fiveL^m)).coeff (0,(0,0))=_
 rw [tensor_coeff,shiftedTri_moment,fiveL_moment,h m]
private lemma fiveL_box (x y:ℤ) (h:fiveL.coeff (x,y) ≠ 0) :
   x.natAbs ≤ 1 ∧ y.natAbs ≤ 1:=by
 have hxy:(fiveL^1).coeff (x,y)=calcL 1 x y:=calcL_eq 1 x y
 rw [pow_one] at hxy
 rw [hxy,calcL,Finset.sum_range_succ,Finset.sum_range_one] at h
 rw [← shiftedTri_coeff_formula, ← shiftedTri_coeff_formula,pow_zero,pow_one] at h
 norm_num only [Nat.choose_zero_right,Nat.choose_self,Nat.sub_zero,Nat.sub_self,
   Nat.add_zero,Nat.cast_zero,add_zero,Nat.cast_one,one_mul,pow_one,pow_zero] at h
 constructor
 · by_contra! hx
   have h₀:(if 0≤x then (Nat.choose 1 x.toNat:ℤ) else 0)=0:=by
     split_ifs with hp
     · rw [Nat.choose_eq_zero_of_lt (by omega)]
       rfl
     · rfl
   have h₁:(if 0≤x+1 then (Nat.choose 2 (x+1).toNat:ℤ) else 0)=0:=by
     split_ifs with hp
     · rw [Nat.choose_eq_zero_of_lt (by omega)]
       rfl
     · rfl
   exact h (by simp [h₀,h₁])
 · by_contra! hy
   have h₀:(1:Laurent ℤ).coeff y=0:=by
     have hy0:y≠0:=by intro hh; subst y; simp at hy
     simpa using const_coeff_off_zero 1 y hy0
   have h₁:(shiftedTri 2 1).coeff y=0:=by
     by_contra hn
     exact (not_le_of_gt hy) (shiftedTri_bound 2 1 _ hn)
   exact h (by simp [h₀,h₁])
lemma fiveF_box:InBox fiveF 1:=by
 intro e h
 by_cases h0:e=0
 · simp [h0]
 · have hh:(tensor (shiftedTri 7 1) fiveL).coeff e ≠ 0:=by
     simpa only [fiveF,coeff_sub,Finsupp.sub_apply,
       show (324:Laurent XYZ).coeff e=0 from const_coeff_off_zero 324 e h0,sub_zero] using h
   rcases e with ⟨z,x,y⟩
   rw [tensor_coeff] at hh
   exact ⟨shiftedTri_bound 7 1 _ (left_ne_zero_of_mul hh),
     fiveL_box _ _ (right_ne_zero_of_mul hh)⟩
noncomputable def fiveF_vertex:MonicVertex vertexWeight fiveF :=
 cubeVertex fiveF fiveF_box (by
   rw [← pow_one fiveF,calcFiveF_eq]
   decide +kernel)
end A329105
end
section
namespace A329105
open Polynomial
open scoped BigOperators
section Quadratic
variable {R:Type*} [CommRing R]
private noncomputable def tri (a b c:R):R[X]:=C a*X^2+C b*X+C c
private noncomputable def mid (n:ℕ) (a b c:R):R:=(tri a b c^n).coeff n
private lemma coeff_linear (a b:R) (n k:ℕ) (hk:k≤n) :
   ((C a*X+C b)^n).coeff k=(n.choose k:R)*a^k*b^(n-k):=by
 rw [add_pow,finsetSum_coeff,Finset.sum_eq_single k]
 · rw [mul_pow,← C_pow,← C_pow,← C_eq_natCast]
   have h:C (a^k)*X^k*C (b^(n-k))*C (n.choose k:R) =
     C ((n.choose k:R)*a^k*b^(n-k))*X^k:=by simp only [map_mul]; ring
   rw [h,coeff_C_mul_X_pow,if_pos rfl]
 · intro j _ hj
   rw [mul_pow,← C_pow,← C_pow,← C_eq_natCast]
   have h:C (a^j)*X^j*C (b^(n-j))*C (n.choose j:R) =
     C ((n.choose j:R)*a^j*b^(n-j))*X^j:=by simp only [map_mul]; ring
   rw [h,coeff_C_mul_X_pow]
   simp [Ne.symm hj]
 · intro hn
   exact (hn (Finset.mem_range_succ_iff.mpr hk)).elim
private lemma middleExpansion (n:ℕ) (a b c:R):mid n a b c =
   ∑ j ∈ Finset.range (n+1),if 2∣j then
     (n.choose j:R)*(j.choose (j/2):R)*b^(n-j)*(a*c)^(j/2) else 0:=by
 unfold mid tri
 rw [show C a*X^2+C b*X+C c=(C a*X^2+C c)+C b*X by ring,add_pow,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn:=Finset.mem_range_succ_iff.mp hj
 rw [show (C a*X^2+C c)^j*(C b*X)^(n-j)*(n.choose j:R[X]) =
     C ((n.choose j:R)*b^(n-j))*expand R 2 ((C a*X+C c)^j)*X^(n-j) by
   simp only [map_pow,map_add,map_mul,expand_C,expand_X,mul_pow,← C_eq_natCast]
   simp only [← C_pow]
   ring]
 rw [coeff_mul_X_pow',if_pos (Nat.sub_le n j),coeff_C_mul,show n-(n-j)=j by omega,
   coeff_expand (by decide:0<2)]
 split_ifs with h
 · rw [coeff_linear _ _ _ _ (Nat.div_le_self _ _)]
   have he:j-j/2=j/2:=by obtain ⟨k,hk⟩:=h; omega
   rw [he,mul_pow]
   ring
 · simp
private lemma mid_eq (n:ℕ) {a b c a' c':R} (h:a*c=a'*c') :
   mid n a b c=mid n a' b c':=by simp only [middleExpansion,h]
private lemma mid_hom (n:ℕ) (a b c t u:R) :
   mid n (a*t^2) (b*(t*u)) (c*u^2)=(t*u)^n*mid n a b c:=by
 rw [middleExpansion,middleExpansion,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn:=Finset.mem_range_succ_iff.mp hj
 split_ifs with h
 · have he:2*(j/2)=j:=by obtain ⟨k,hk⟩:=h; omega
   have ht:(a*t^2)*(c*u^2)=(a*c)*(t*u)^2:=by ring
   have hs:(t*u)^(n-j)*(t*u)^j=(t*u)^n:=by rw [← pow_add]; congr 1; omega
   simp only [ht,mul_pow,← pow_mul,he]
   linear_combination ((n.choose j:R)*(j.choose (j/2):R)*b^(n-j)*(a*c)^(j/2))*hs
 · simp
private lemma double_swap (p:Polynomial (Polynomial R)) (i j:ℕ) :
   ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp [hp,hq]
 | monomial n p =>
   induction p using Polynomial.induction_on' with
   | add f g hf hg => simp [map_add,hf,hg]
   | monomial m a =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases h₁:i=m <;> by_cases h₂:j=n <;> simp [coeff_monomial,h₁,h₂,eq_comm]
private lemma centralScaled (a b c:R) (n:ℕ) :
   ((tri a b c)^n).coeff n=((tri 1 b (a*c))^n).coeff n :=
 mid_eq n (by simp)
set_option maxHeartbeats 300000 in
private theorem square_mid (n:ℕ) (a b:R):mid n 1 (a+b) (a*b)^2 =
   ∑ j ∈ Finset.range (n+1),(n.choose j:R)*((n+j).choose j:R)*
     ((j+j).choose j:R)*((b-a)^2)^(n-j)*(a*b)^j:=by
 let aa:R[X]:=C b*X-C a
 let bb:R[X]:=1-X
 let cc:R[X]:=C (a*b)*(X-1)
 let dd:R[X]:=C b-C a*X
 let P:Polynomial (R[X]):=(C aa*X+C bb)*(C cc*X+C dd)
 let L:R[X]:=C b*X-1
 let M:R[X]:=1-C a*X
 let V:=mid n 1 (a+b) (a*b)
 have hSwap:Bivariate.swap P=tri (C a*L^2) (C (a+b)*(L*M)) (C b*M^2):=by
   simp only [P,aa,bb,cc,dd,L,M,tri,Bivariate.swap_C,Bivariate.swap_Y,
     Polynomial.map_C,Polynomial.map_X,map_mul,map_pow,map_one,map_add,map_sub]
   ring
 have hleft:((P^n).coeff n).coeff n=V^2:=by
   rw [← double_swap (P^n) n n,map_pow,hSwap]
   change (mid n (C a*L^2) (C (a+b)*(L*M)) (C b*M^2)).coeff n=_
   rw [mid_hom]
   have hV:mid n (C a) (C (a+b)) (C b)=C V:=by
     have hs:(tri a (a+b) b^n).map (C:R →+* R[X])=tri (C a) (C (a+b)) (C b)^n:=by
       simp only [tri,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]
     rw [mid, ← hs,coeff_map]
     exact congrArg (C:R →+* R[X]) (mid_eq (b:=a+b) n (show a*b=1*(a*b) by simp))
   rw [hV,mul_comm,coeff_C_mul]
   have hLM:L*M=tri (-(a*b)) (a+b) (-1):=by simp [L,M,tri]; ring
   rw [hLM,centralScaled]
   have h1:-(a*b)*(-1)=a*b:=by ring
   rw [h1]
   change V*V=V^2
   ring
 let D:R[X]:=C ((b-a)^2)*X
 let E:R[X]:=C (-(a*b))*(X-1)^2
 have hD:aa*dd-bb*cc=D:=by simp [aa,bb,cc,dd,D]; ring
 have hE:bb*cc=E:=by simp [bb,cc,E]; ring
 have hr:(P^n).coeff n=(((X+1)*(C (D+E)*X+C E))^n).coeff n:=by
   have hP:P=tri (aa*cc) (aa*dd+bb*cc) (bb*dd):=by simp only [P,tri,map_mul,map_add]; ring
   have hQ:(X+1)*(C (D+E)*X+C E)=tri (D+E) (aa*dd+bb*cc) E:=by
     simp only [tri,map_add,← hD,← hE,map_sub]
     ring
   rw [hP,hQ]
   exact mid_eq n (by rw [← hD,← hE]; ring)
 have hrhs:((((X+1)*(C (D+E)*X+C E))^n).coeff n).coeff n =
     ∑ j ∈ Finset.range (n+1),(n.choose j:R)*((n+j).choose j:R)*
       ((j+j).choose j:R)*((b-a)^2)^(n-j)*(a*b)^j:=by
   rw [show (X+1)*(C (D+E)*X+C E)=C E*(X+1)^2+C D*X*(X+1) by simp only [map_add]; ring,
     add_pow,finsetSum_coeff,finsetSum_coeff]
   apply Finset.sum_congr rfl
   intro j hj
   have hjn:=Finset.mem_range_succ_iff.mp hj
   rw [show (C E*(X+1)^2)^j*(C D*X*(X+1))^(n-j)* (n.choose j:Polynomial (R[X])) =
     C ((n.choose j:R[X])*E^j*D^(n-j))*(X+1)^(n+j)*X^(n-j) by
       rw [← C_eq_natCast]
       simp only [mul_pow,← C_pow]
       have he:(X+1:Polynomial (R[X]))^(2*j)*(X+1)^(n-j)=(X+1)^(n+j):=by
         rw [← pow_add]; congr 1; omega
       simp only [← mul_assoc]
       calc
         _=C (n.choose j:R[X])*C (E^j)*C (D^(n-j))*X^(n-j) *
             ((X+1)^(2*j)*(X+1)^(n-j)):=by rw [pow_mul]; ring
         _=_:=by rw [he]; simp only [map_mul]; ring]
   rw [coeff_mul_X_pow',if_pos (Nat.sub_le n j),coeff_C_mul,show n-(n-j)=j by omega,
     coeff_X_add_one_pow]
   simp only [D,E,mul_pow,← C_pow,← C_eq_natCast,← mul_assoc]
   rw [← pow_mul (X-1:R[X]),show 2*j=j+j by omega]
   have he:C (n.choose j:R)*C ((-(a*b))^j)*(X-1)^(j+j) *
       C (((b-a)^2)^(n-j))*X^(n-j)*C ((n+j).choose j:R) =
     C ((n.choose j:R)*((n+j).choose j:R)* (-(a*b))^j*((b-a)^2)^(n-j)) *
       (X+C (-1))^(j+j)*X^(n-j):=by simp only [C_neg,C_1,sub_eq_add_neg,map_mul]; ring
   rw [he,coeff_mul_X_pow',if_pos (Nat.sub_le n j),coeff_C_mul,show n-(n-j)=j by omega,
     coeff_X_add_C_pow,show j+j-j=j by omega]
   have hsign:(-(a*b))^j*(-1)^j=a^j*b^j:=by
     rw [← mul_pow, ← mul_pow a b]
     congr 1
     ring
   calc
     _=((n.choose j:R)*((n+j).choose j:R)*((j+j).choose j:R)*((b-a)^2)^(n-j)) *
         ((-(a*b))^j*(-1)^j):=by ring
     _=_:=by rw [hsign]; ring
 exact hleft.symm.trans ((congrArg (fun q:R[X] => q.coeff n) hr).trans hrhs)
end Quadratic
private lemma cast_mid (k:ℕ) {A:Type*} [CommRing A] (b c:ℤ) :
   (T k b c:A)=mid k (1:A) (b:A) (c:A):=by
 change (Int.castRingHom A) (((X^2+C b*X+C c)^k).coeff k)=_
 rw [← coeff_map]
 simp [mid,tri,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul]
theorem B_eq_normalized (k:ℕ):B k=(normalized k:ℤ):=by
 let A:=QuadraticAlgebra ℤ 15 0
 let a:A:=⟨5,1⟩
 let b:A:=⟨5,-1⟩
 have hab:a*b=(10:A):=by decide
 have hsum:a+b=(10:A):=by decide
 have hdiff:(b-a)^2=(60:A):=by decide
 have h:=square_mid k a b
 rw [hab,hsum,hdiff] at h
 have ht:(T k 10 10:A)=mid k 1 (10:A) 10:=by
   simpa only [Int.cast_ofNat] using cast_mid k (A:=A) 10 10
 rw [← ht] at h
 have he:(T k 10 10:A)^2=(10:A)^k*(normalized k:A):=by
   rw [h,normalized,Nat.cast_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j hj
   have hjn:=Finset.mem_range_succ_iff.mp hj
   rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
     show (60:A)=10*6 by decide,mul_pow,
     ← show (10:A)^(k-j)*10^j=10^k by rw [← pow_add]; congr 1; omega]
   ring
 have he':(T k 10 10)^2=(10:ℤ)^k*(normalized k:ℤ):=by
   have hz:((T k 10 10^2:ℤ):A)=(((10:ℤ)^k*(normalized k:ℤ):ℤ):A):=by
     change (Int.castRingHom A) (T k 10 10^2)=(Int.castRingHom A) (10^k*(normalized k:ℤ))
     rw [map_pow,map_mul,map_pow]
     simpa only [Int.coe_castRingHom,Int.cast_ofNat,Int.cast_natCast] using he
   exact_mod_cast congrArg (fun q:A => q.re) hz
 rw [B,he',Int.mul_ediv_cancel_left _ (by positivity)]
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
def grid (a b c:Fin 3):XYZ:=((a.val:ℤ)-1,(b.val:ℤ)-1,(c.val:ℤ)-1)
def zeroStepTest (p:ℕ):Prop :=
 (p:ℤ) ∣ calcF (p-1) 0 ∧ ∀ a b c:Fin 3,
   (p:ℤ)^2 ∣ 2*calcF (p-1) 0*calcF 1 (grid a b c) - calcF (2*p-1) (p • grid a b c)
private lemma grid_one (u:ℤ) (hu:u.natAbs ≤ 1):∃ i:Fin 3,u=(i.val:ℤ)-1:=by
 have h₁:u ≤ (u.natAbs:ℤ):=Int.le_natAbs
 have h₂:-u ≤ ((-u).natAbs:ℤ):=Int.le_natAbs
 rw [Int.natAbs_neg] at h₂
 refine ⟨⟨(u+1).toNat,by omega⟩,?_⟩
 change u=((u+1).toNat:ℤ)-1
 omega
lemma grid_covers (e:XYZ) (he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1) :
   ∃ a b c:Fin 3,e=grid a b c:=by
 obtain ⟨a,ha⟩:=grid_one _ he.1
 obtain ⟨b,hb⟩:=grid_one _ he.2.1
 obtain ⟨c,hc⟩:=grid_one _ he.2.2
 exact ⟨a,b,c,Prod.ext ha (Prod.ext hb hc)⟩
theorem goodF_zero_step (p r:ℕ) (hp:p.Prime) (hp5:5<p)
   (hm:(p:ℤ) ∣ 4649400) (ht:zeroStepTest p) :
   ∃ W:XYZ → ℤ,CartierCondition p r W ∧
     ∀ e,(p:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e:=by
 apply goodF_single_seed p r hp hp5 hm 0
 · rw [calcF_eq]
   exact ht.1
 · intro e
   have hb:InBox (stride p hp.ne_zero (goodF^(2*p-1))) 1 :=
     InBox.stride hp.pos (by decide:0<2) (by simpa only [Nat.mul_comm p 2] using goodF_box.pow (2*p-1))
   simp only [Int.cast_zero,zero_mul,mul_zero,sub_zero]
   change (p:ℤ)^2 ∣ ((((2:ℤ):Laurent XYZ)*((((goodF^(p-1)).coeff 0:ℤ):Laurent XYZ)*goodF)) -
     stride p hp.ne_zero (goodF^(2*p-1))).coeff e
   rw [coeff_sub,Finsupp.sub_apply,coeff_int_mul,coeff_int_mul]
   by_cases h:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1
   · obtain ⟨a,b,c,rfl⟩:=grid_covers e h
     have he:goodF.coeff (grid a b c)=calcF 1 (grid a b c):=by simpa only [pow_one] using calcF_eq 1 _
     rw [he,calcF_eq,stride_coeff,select,calcF_eq, ← mul_assoc]
     exact ht.2 a b c
   · have hF:goodF.coeff e=0:=by by_contra hn; exact h (goodF_box e hn)
     have hB:(stride p hp.ne_zero (goodF^(2*p-1))).coeff e=0:=by
       by_contra hn
       exact h (hb e hn)
     simp [hF,hB]
private theorem sevenTest:zeroStepTest 7:=by
 unfold zeroStepTest
 decide +kernel
theorem goodF_seven (r:ℕ):∃ W:XYZ → ℤ,CartierCondition 7 r W ∧
   ∀ e,(7:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e :=
 goodF_zero_step 7 r (by decide) (by decide) (by decide) sevenTest
private theorem fortyOneTest:zeroStepTest 41:=by
 unfold zeroStepTest
 decide +kernel
theorem goodF_forty_one (r:ℕ):∃ W:XYZ → ℤ,CartierCondition 41 r W ∧
   ∀ e,(41:ℤ)^r ∣ act (goodF^2) W e - goodH.coeff e :=
 goodF_zero_step 41 r (by decide) (by decide) (by decide) fortyOneTest
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
open scoped BigOperators
private abbrev GridIdx:=Fin 3 × Fin 3 × Fin 3
private def gridAt (i:GridIdx):XYZ:=grid i.1 i.2.1 i.2.2
private def vals:List ℤ :=
 [2,4,2,3,0,3,1,3,1,4,3,4,1,4,1,2,1,2,2,4,2,3,0,3,1,3,1]
private def gval (i:GridIdx):ℤ:=vals[9*i.1.val+3*i.2.1.val+i.2.2.val]?.getD 0
private noncomputable def G:Laurent XYZ:=∑ i:GridIdx,single (gridAt i) (gval i)
private def calcG (n:ℕ) (e:XYZ):ℤ :=
 ∑ i:GridIdx,gval i*calcFiveF n (e-gridAt i)
private lemma calcG_eq (n:ℕ) (e:XYZ):(fiveF^n*G).coeff e=calcG n e:=by
 rw [G,Finset.mul_sum,coeff_sum,Finsupp.finsetSum_apply,calcG]
 apply Finset.sum_congr rfl
 intro i _
 rw [coeff_mul_single_apply, ← calcFiveF_eq]
 simp [sub_eq_add_neg,mul_comm]
private lemma G_box:InBox G 1:=by
 classical
 intro e he
 by_contra hb
 apply he
 rw [G,coeff_sum,Finsupp.finsetSum_apply]
 apply Finset.sum_eq_zero
 intro i _
 have he:gridAt i ≠ e:=by
   intro h
   subst e
   apply hb
   obtain ⟨a,b,c⟩:=i
   fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
 simp only [coeff_single,Finsupp.single_apply,he,if_false]
private lemma calcF_next (n:ℕ) (e:XYZ):(fiveF^n*fiveF).coeff e=calcFiveF (n+1) e:=by
 rw [← pow_succ,calcFiveF_eq]
private lemma F_coeff (e:XYZ):fiveF.coeff e=calcFiveF 1 e:=by
 simpa only [pow_one] using calcFiveF_eq 1 e
private lemma G_coeff (e:XYZ):G.coeff e=calcG 0 e:=by
 simpa only [pow_zero,one_mul] using calcG_eq 0 e
set_option maxHeartbeats 0 in
private theorem testF:calcFiveF 4 0 % 25=15 ∧ ∀ i:GridIdx,
   (25:ℤ) ∣ 2*calcFiveF 4 0*calcFiveF 1 (gridAt i) -
     calcFiveF 9 (5 • gridAt i) - 5*calcG 0 (gridAt i):=by
 decide +kernel
set_option maxHeartbeats 0 in
private theorem testG:calcG 3 0 % 25=5 ∧ ∀ i:GridIdx,
   (25:ℤ) ∣ 2*calcG 3 0*calcFiveF 1 (gridAt i) - calcG 8 (5 • gridAt i) -
     5*(4*calcFiveF 1 (gridAt i)+4*calcG 0 (gridAt i)):=by
 decide +kernel
private lemma fivePrime:Nat.Prime 5:=by decide
private lemma certOfGrid (H J:Laurent XYZ) (hH:InBox H 1) (hJ:InBox J 1) (b:ℤ)
   (hb:(fiveF^3*H).coeff 0=5*b)
   (h:∀ i:GridIdx,(25:ℤ) ∣ 2*(fiveF^3*H).coeff 0*fiveF.coeff (gridAt i) -
     (fiveF^8*H).coeff (5 • gridAt i) - 5*J.coeff (gridAt i)) :
   ∃ Q:Laurent XYZ,InBox Q 1 ∧
     stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*H)) =
       (J-(b:Laurent XYZ)*fiveF)+((5:ℤ):Laurent XYZ)*Q:=by
 apply correction_of_mod_square 5 fivePrime fiveF_box H J hH hJ b hb
 intro e
 change (25:ℤ) ∣ ((((2:ℤ):Laurent XYZ)*((((fiveF^3*H).coeff 0:ℤ):Laurent XYZ)*fiveF) -
   stride 5 fivePrime.ne_zero (fiveF^8*H) - ((5:ℤ):Laurent XYZ)*J).coeff e)
 simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul]
 rw [← mul_assoc (2:ℤ)]
 by_cases he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1
 · obtain ⟨a,b,c,rfl⟩:=grid_covers e he
   rw [stride_coeff,select]
   exact h (a,b,c)
 · have hh:InBox (stride 5 fivePrime.ne_zero (fiveF^8*H)) 1 :=
     InBox.stride (by decide:0<5) (by decide:0<2) (((fiveF_box.pow 8).mul hH).mono (by decide))
   have hz {R:Laurent XYZ} (hR:InBox R 1):R.coeff e=0:=by
     by_contra hn
     exact he (hR e hn)
   simp [hz fiveF_box,hz hh,hz hJ]
private lemma divisibleF:(5:ℤ) ∣ (fiveF^3*fiveF).coeff 0:=by
 rw [calcF_next]
 decide +kernel
private lemma divisibleG:(5:ℤ) ∣ (fiveF^3*G).coeff 0:=by
 rw [calcG_eq]
 decide +kernel
private abbrev FiveState (H:Laurent XYZ):Prop:=∃ a b:ℤ, ∃ R:Laurent XYZ,InBox R 1 ∧
 H=(a:Laurent XYZ)*fiveF+(b:Laurent XYZ)*G+((5:ℤ):Laurent XYZ)*R
private lemma divideF:∃ J Q:Laurent XYZ,FiveState J ∧ InBox Q 1 ∧
   stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*fiveF)) =
     J+((5:ℤ):Laurent XYZ)*Q:=by
 obtain ⟨b,hb⟩:=divisibleF
 obtain ⟨Q,hQ,h⟩:=certOfGrid fiveF G fiveF_box G_box b hb (by
   intro i
   rw [calcF_next,calcF_next,F_coeff,G_coeff]
   exact testF.2 i)
 refine ⟨G-(b:Laurent XYZ)*fiveF,Q,⟨-b,1,0,boxedZero,?_⟩,hQ,h⟩
 push_cast
 ring
private lemma divideG:∃ J Q:Laurent XYZ,FiveState J ∧ InBox Q 1 ∧
   stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*G)) =
     J+((5:ℤ):Laurent XYZ)*Q:=by
 obtain ⟨b,hb⟩:=divisibleG
 let J:=(((4:ℤ):Laurent XYZ)*fiveF+((4:ℤ):Laurent XYZ)*G)
 obtain ⟨Q,hQ,h⟩:=certOfGrid G J G_box (boxedAdd (fiveF_box.const_mul 4) (G_box.const_mul 4)) b hb (by
   intro i
   rw [calcG_eq,calcG_eq]
   simp only [J,coeff_add,Finsupp.add_apply,coeff_int_mul,F_coeff,G_coeff]
   exact testG.2 i)
 refine ⟨J-(b:Laurent XYZ)*fiveF,Q,⟨4-b,4,0,boxedZero,?_⟩,hQ,h⟩
 dsimp only [J]
 push_cast
 ring
private lemma seed:FiveState fiveF:=⟨1,0,0,boxedZero,by simp⟩
private lemma five_target_state:FiveState fiveH:=⟨1322,0,(92988:ℤ),boxedScalar _,by
 unfold fiveH
 norm_num⟩
private lemma S_box {H:Laurent XYZ}:FiveState H → InBox H 1:=by
 rintro ⟨a,b,R,hR,rfl⟩
 exact boxedAdd (boxedAdd (fiveF_box.const_mul a) (G_box.const_mul b)) (hR.const_mul 5)
private lemma S_add {H J:Laurent XYZ}:FiveState H → FiveState J → FiveState (H+J):=by
 rintro ⟨a,b,P,hP,rfl⟩ ⟨c,d,Q,hQ,rfl⟩
 refine ⟨a+c,b+d,P+Q,boxedAdd hP hQ,?_⟩
 push_cast
 ring
private lemma S_scale {H:Laurent XYZ} (a:ℤ):FiveState H → FiveState ((a:Laurent XYZ)*H):=by
 rintro ⟨b,c,R,hR,rfl⟩
 refine ⟨a*b,a*c,(a:Laurent XYZ)*R,hR.const_mul a,?_⟩
 push_cast
 ring
private lemma S_div {H:Laurent XYZ} (hH:FiveState H):(5:ℤ) ∣ (fiveF^3*H).coeff 0:=by
 obtain ⟨a,b,R,_,rfl⟩:=hH
 have he:fiveF^3*((a:Laurent XYZ)*fiveF+(b:Laurent XYZ)*G+((5:ℤ):Laurent XYZ)*R)=
   (a:Laurent XYZ)*(fiveF^3*fiveF)+(b:Laurent XYZ)*(fiveF^3*G)+((5:ℤ):Laurent XYZ)*(fiveF^3*R):=by ring
 rw [he,coeff_add,Finsupp.add_apply,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul,coeff_int_mul]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right divisibleF _) (dvd_mul_of_dvd_right divisibleG _)) (dvd_mul_right _ _)
private lemma S_step {H:Laurent XYZ} (hH:FiveState H):∃ J Q:Laurent XYZ,FiveState J ∧ InBox Q 1 ∧
   stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*H))=J+((5:ℤ):Laurent XYZ)*Q:=by
 obtain ⟨a,b,R,hR,rfl⟩:=hH
 obtain ⟨J,P,hJ,hP,hF⟩:=divideF
 obtain ⟨K,Q,hK,hQ,hG⟩:=divideG
 let A:=stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*R))
 have hA:InBox A 1:=by
   have hh:=lift_numerator_box (F:=fiveF) (k:=2) (l:=1) (j:=1) fivePrime
     (by decide) (by decide) (by decide) fiveF_box hR
   simpa only [A,pow_one,mul_one] using hh
 refine ⟨(a:Laurent XYZ)*J+(b:Laurent XYZ)*K,
   (a:Laurent XYZ)*P+(b:Laurent XYZ)*Q+A,S_add (S_scale a hJ) (S_scale b hK),
   boxedAdd (boxedAdd (hP.const_mul a) (hQ.const_mul b)) hA,?_⟩
 have he:correction 5 fiveF*(fiveF^3*((a:Laurent XYZ)*fiveF+(b:Laurent XYZ)*G+((5:ℤ):Laurent XYZ)*R)) =
     (a:Laurent XYZ)*(correction 5 fiveF*(fiveF^3*fiveF)) +
     (b:Laurent XYZ)*(correction 5 fiveF*(fiveF^3*G)) +
     ((5:ℤ):Laurent XYZ)*(correction 5 fiveF*(fiveF^3*R)):=by ring
 rw [he,stride_add,stride_add,stride_const_mul,stride_const_mul,stride_const_mul,hF,hG]
 change (a:Laurent XYZ)*(J+((5:ℤ):Laurent XYZ)*P)+(b:Laurent XYZ)*(K+((5:ℤ):Laurent XYZ)*Q)+((5:ℤ):Laurent XYZ)*A=_
 ring
theorem fiveF_cartier (r:ℕ):∃ W:XYZ → ℤ,CartierCondition 5 r W ∧
   ∀ e,(5:ℤ)^r ∣ act (fiveF^2) W e - fiveH.coeff e:=by
 refine ⟨pole fiveF_vertex 2 fiveH,(cartierCondition_iff_select ..).2 ?_,?_⟩
 · intro s _ e
   exact (iterates_of_pole_two_certificate fiveF_vertex 5 fivePrime (by decide)
     fiveF_box FiveState seed (fun _ => S_box) (fun _ => S_div) (fun _ => S_step) s).1 fiveH five_target_state e
 · intro e
   rw [act_pole,sub_self]
   exact dvd_zero _
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
lemma fiveH_moment (k:ℕ):(fiveF^k*fiveH).coeff 0 =
   1322*translated (k+1)+464940*translated k:=by
 have h:fiveF^k*fiveH=((1322:ℤ):Laurent XYZ)*fiveF^(k+1)+((464940:ℤ):Laurent XYZ)*fiveF^k:=by
   rw [fiveH,pow_succ]
   push_cast
   ring
 rw [h,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul,
   fiveF_moment_of_normalized B_eq_normalized,fiveF_moment_of_normalized B_eq_normalized]
theorem five_moments (r j:ℕ) (hd:5^r ∣ (j+1)) :
   (5:ℤ)^r ∣ 1322*translated j+464940*translated (j-1):=by
 by_cases hr:r=0
 · simp [hr]
 cases j with
 | zero =>
   have hp:(5:ℕ) ≤ 5^r:=by
     simpa using Nat.pow_le_pow_right (by decide:0<(5:ℕ)) (show 1≤r by omega)
   have hd':=Nat.le_of_dvd Nat.one_pos hd
   omega
 | succ k =>
   obtain ⟨W,hw,hW⟩:=fiveF_cartier r
   have H:=dvd_const_of_cartier 5 r k (by decide) hd fiveF fiveH W hw hW
   rw [fiveH_moment] at H
   exact H
private theorem exceptional_moments (p r j:ℕ) (hp:p.Prime) (hd:p^r ∣ j+1)
   (he:p=5 ∨ p=7 ∨ p=41):(p:ℤ)^r ∣ 1322*translated j+464940*translated (j-1):=by
 rcases he with rfl|rfl|rfl
 · exact five_moments r j hd
 · exact good_moments_of_cartier 7 r j hp (by decide) hd (goodF_seven r)
 · exact good_moments_of_cartier 41 r j hp (by decide) hd (goodF_forty_one r)
theorem integrality_at_supported_indices (n:ℕ) (hn:1≤n)
   (hs:∀ p:ℕ,p.Prime → p ∣ n → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=41) :
   ∃ z:ℤ,a n=z:=by
 apply integrality_at_index_of_fixed_moments n hn
 intro p r j hp hp5 hpn hd
 apply exceptional_moments p r j hp hd
 rcases hs p hp hpn with h|h|h
 · omega
 · omega
 · exact h
theorem integrality_of_good_primes
   (hZero:∀ p:ℕ,p.Prime → 5<p → p≠7 → p≠41 →
     (p:ℤ) ∣ (goodF^(p-1)).coeff 0 →
     ∀ H,InBox H 1 → (p:ℤ) ∣ (goodF^(p-2)*H).coeff 0)
   (hUnit:∀ p r j:ℕ,p.Prime → 5<p → p≠7 → p≠41 →
     ¬ (p:ℤ) ∣ (goodF^(p-1)).coeff 0 → p^r ∣ j+1 →
     (p:ℤ)^r ∣ 1322*translated j+464940*translated (j-1)) :
   ∀ n:ℕ,1 ≤ n → ∃ z:ℤ,a n=z:=by
 apply integrality_of_fixed_moments_at_large_primes
 intro p r j hp hp5 hd
 by_cases he:p=5 ∨ p=7 ∨ p=41
 · exact exceptional_moments p r j hp hd he
 simp only [not_or] at he
 have hg:5<p:=by have:=he.1; omega
 by_cases hz:(p:ℤ) ∣ (goodF^(p-1)).coeff 0
 · exact good_moments_of_cartier p r j hp hg hd
     (goodF_cartier_of_cube_vanishing p r hp hg (hZero p hp hg he.2.1 he.2.2 hz))
 · exact hUnit p r j hp hg he.2.1 he.2.2 hz hd
end A329105
end
section
namespace A329105.CertificateClosure
open Polynomial BiquadraticCertificate FixedToricSymmetries CertificateTransfer
open FiniteMomentEvaluation DiagonalLaurent PrimeLaurentMoments MultipleMoments CartierResidue
open AddMonoidAlgebra
noncomputable section
private def q (R:Type*) [CommRing R] (n:ℕ):R[X]:=X^2-C (n:R)
private lemma q_deg (R:Type*) [CommRing R] [Nontrivial R] (n:ℕ):(q R n).degree=2:=by
 unfold q
 have h:(C (n:R)).degree < (X^2:R[X]).degree:=degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
 rw [degree_sub_eq_left_of_degree_lt h,degree_X_pow]
 rfl
private lemma q_monic (R:Type*) [CommRing R] [Nontrivial R] (n:ℕ):(q R n).Monic:=by
 unfold q
 have h:(C (n:R)).degree < (X^2:R[X]).degree:=degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
 exact (monic_X_pow 2).sub_of_left h
private lemma q_injective (R:Type*) [CommRing R] [Nontrivial R] (n:ℕ) :
   Function.Injective (AdjoinRoot.of (q R n)):=by
 intro a b h
 have h':=congrArg (AdjoinRoot.modByMonicHom (q_monic R n)) h
 change AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk (q R n) (C a))=
   AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk (q R n) (C b)) at h'
 have he (c:R):C c %ₘ q R n=C c :=
   (modByMonic_eq_self_iff (q_monic R n)).mpr (degree_C_le.trans_lt (by rw [q_deg]; decide))
 rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,he,he] at h'
 exact C_injective h'
private lemma q_root (R:Type*) [CommRing R] (n:ℕ) :
   (AdjoinRoot.root (q R n))^2=(n:AdjoinRoot (q R n)):=by
 have h:=AdjoinRoot.eval₂_root (q R n)
 change (X^2-C (n:R)).eval₂ (AdjoinRoot.of (q R n)) (AdjoinRoot.root (q R n))=0 at h
 rwa [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_natCast,sub_eq_zero] at h
private theorem extension (A:Type) [CommRing A] [Nontrivial A] :
   ∃ (B:Type) (_:CommRing B) (i:A →+* B),Function.Injective i ∧ ∃ x y:B,x^2=3 ∧ y^2=5:=by
 let E:=AdjoinRoot (q A 3)
 have i₁:=q_injective A 3
 letI:Nontrivial E:=Function.Injective.nontrivial (f:=AdjoinRoot.of (q A 3)) i₁
 let B:=AdjoinRoot (q E 5)
 let i₂:=AdjoinRoot.of (q E 5)
 refine ⟨B,inferInstance,i₂.comp (AdjoinRoot.of (q A 3)),(q_injective E 5).comp i₁,
   i₂ (AdjoinRoot.root (q A 3)),AdjoinRoot.root (q E 5),?_,q_root E 5⟩
 simpa only [map_pow,map_natCast,Nat.cast_ofNat,map_ofNat] using congrArg i₂ (q_root A 3)
def LaurentCertificates:Prop :=
 ∀ (R:Type) [CommRing R] (u:Rˣ),(u:R)=10 →
   IsUnit (2:R) → IsUnit (3:R) → IsUnit (5:R) → IsUnit (7:R) → IsUnit (41:R) →
   ∀ x y:R,x^2=3 → y^2=5 →
     let r₃:=(AddMonoidAlgebra.singleZeroRingHom:R →+* LF R) x
     let r₅:=(AddMonoidAlgebra.singleZeroRingHom:R →+* LF R) y
     (project u ((9:R) • target-(968:R) • tangent) ∈ exactSpan u r₃ r₅) ∧
     (∀ a b c:ℤ,0≤a → a≤1 → 0≤c → c≤b → b≤1 →
       project u (single (a,b,c) 1) ∈ hasseSpan u r₃ r₅)
private lemma unit_good (p r:ℕ) (hp:p.Prime) (hg:5<p) (h7:p≠7) (h41:p≠41)
   (hr:0<r):IsUnit (2:ZMod (p^r)) ∧ IsUnit (3:ZMod (p^r)) ∧ IsUnit (5:ZMod (p^r)) ∧
     IsUnit (7:ZMod (p^r)) ∧ IsUnit (41:ZMod (p^r)):=by
 have h (m:ℕ) (hm:m.Prime) (hn:p≠m):IsUnit (m:ZMod (p^r)) :=
   (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (fun hd => hn ((Nat.prime_dvd_prime_iff_eq hp hm).mp hd))
 exact ⟨h 2 (by decide) (by omega),h 3 (by decide) (by omega),h 5 (by decide) (by omega),
   h 7 (by decide) h7,h 41 (by decide) h41⟩
private lemma ct_map {A B:Type} [CommRing A] [CommRing B] (i:A →+* B) (a:Torus A) (k:ℕ) :
   i (moment k a)=moment k (mapRingHom _ i a):=by
 change i (((F^k*a):Torus A).coeff 0)=((F^k*mapRingHom _ i a):Torus B).coeff 0
 rw [←coeff_mapRingHom,map_mul,map_pow,map_F]
private lemma char_of_dvd {m k:ℕ} (h:m∣k+2):(k+2:ZMod m)=0:=by
 obtain ⟨z,hz⟩:=h
 simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,ZMod.natCast_self,zero_mul] using
   congrArg (fun n:ℕ => (n:ZMod m)) hz
private theorem ordinary_zero (hc:LaurentCertificates) (p r k:ℕ) [hp:Fact p.Prime]
   (hg:5<p) (h7:p≠7) (h41:p≠41) (hr:0<r) (hk:p^r∣k+2)
   (hH:((F:Torus (ZMod p))^(p-1)).coeff 0≠0):moment (R:=ZMod (p^r)) k target=0:=by
 have hz:=char_of_dvd hk
 have hp0:p^r≠0:=pow_ne_zero _ hp.out.ne_zero
 letI:NeZero (p^r):=⟨hp0⟩
 have hgt:1<p^r:=(by omega:1<p).trans_le (Nat.le_self_pow hr.ne' p)
 letI:Fact (1<p^r):=⟨hgt⟩
 obtain ⟨R,_,i,hi,x,y,hx,hy⟩:=extension (ZMod (p^r))
 obtain ⟨h₂,h₃,h₅,h₇,h₄₁⟩:=unit_good p r hp.out hg h7 h41 hr
 have h₂':IsUnit (2:R):=by simpa only [map_ofNat] using h₂.map i
 have h₃':IsUnit (3:R):=by simpa only [map_ofNat] using h₃.map i
 have h₅':IsUnit (5:R):=by simpa only [map_ofNat] using h₅.map i
 have h₇':IsUnit (7:R):=by simpa only [map_ofNat] using h₇.map i
 have h₄₁':IsUnit (41:R):=by simpa only [map_ofNat] using h₄₁.map i
 let v:IsUnit (10:R):=by
   rw [show (10:R)=2*5 by ring]
   exact h₂'.mul h₅'
 let u:=v.unit
 let s:R →+* LF R:=AddMonoidAlgebra.singleZeroRingHom
 have eqx:(s x)^2=3:=by simpa only [map_pow,map_ofNat] using congrArg s hx
 have eqy:(s y)^2=5:=by simpa only [map_pow,map_ofNat] using congrArg s hy
 have hcert:=(hc R u v.unit_spec h₂' h₃' h₅' h₇' h₄₁' x y hx hy).1
 have hch:(k+2:R)=0:=by simpa only [map_add,map_natCast,map_ofNat,map_zero] using congrArg i hz
 have hJ:moment (R:=ZMod (p^r)) k tangent=0:=ordinary_torus p r k hg hk hH
 have hJ':=congrArg i hJ
 rw [ct_map,map_zero] at hJ'
 simp only [tangent,map_sub,map_mul,map_ofNat,map_F,map_Fa] at hJ'
 have hJ'':moment (R:=R) k tangent=0:=by simpa only [tangent,map_sub] using hJ'
 have H:=ordinary_of_certificate u v.unit_spec (s x) (s y) eqx eqy h₂' h₃' k hch hJ'' hcert
 apply hi
 rw [ct_map,map_zero]
 simpa only [target,map_add,map_mul,map_ofNat,map_F] using H
private theorem hasse_zero (hc:LaurentCertificates) (p:ℕ) [hp:Fact p.Prime]
   (hg:5<p) (h7:p≠7) (h41:p≠41) (hH:((F:Torus (ZMod p))^(p-1)).coeff 0=0)
   (a:Torus (ZMod p)) (ha:∀ e,a.coeff e≠0 → e.1.natAbs≤1 ∧ e.2.1.natAbs≤1 ∧ e.2.2.natAbs≤1) :
   moment (p-2) a=0:=by
 obtain ⟨R,_,i,hi,x,y,hx,hy⟩:=extension (ZMod p)
 have hu:=unit_good p 1 hp.out hg h7 h41 (by decide)
 rw [pow_one] at hu
 obtain ⟨h₂,h₃,h₅,h₇,h₄₁⟩:=hu
 have h₂':IsUnit (2:R):=by simpa only [map_ofNat] using h₂.map i
 have h₃':IsUnit (3:R):=by simpa only [map_ofNat] using h₃.map i
 have h₅':IsUnit (5:R):=by simpa only [map_ofNat] using h₅.map i
 have h₇':IsUnit (7:R):=by simpa only [map_ofNat] using h₇.map i
 have h₄₁':IsUnit (41:R):=by simpa only [map_ofNat] using h₄₁.map i
 let v:IsUnit (10:R):=by
   rw [show (10:R)=2*5 by ring]
   exact h₂'.mul h₅'
 let u:=v.unit
 let s:R →+* LF R:=AddMonoidAlgebra.singleZeroRingHom
 have eqx:(s x)^2=3:=by simpa only [map_pow,map_ofNat] using congrArg s hx
 have eqy:(s y)^2=5:=by simpa only [map_pow,map_ofNat] using congrArg s hy
 have hcert:=(hc R u v.unit_spec h₂' h₃' h₅' h₇' h₄₁' x y hx hy).2
 have hₖ:p-2+2=p:=by omega
 have hch:(↑(p-2)+2:R)=0:=by
   have H:(↑(p-2)+2:ZMod p)=0:=by simpa only [hₖ] using char_of_dvd (show p∣p-2+2 by rw [hₖ])
   simpa only [map_add,map_natCast,map_ofNat,map_zero] using congrArg i H
 have hF:moment (R:=ZMod p) (p-2) F=0:=by
   change ((F^(p-2)*F):Torus (ZMod p)).coeff 0=0
   rw [←pow_succ,show p-2+1=p-1 by omega,hH]
 have hF':=congrArg i hF
 rw [ct_map,map_zero,map_F] at hF'
 have hJ:moment (R:=ZMod p) (p-2) Fa=0:=hasse_torus p hg hH
 have hJ':=congrArg i hJ
 rw [ct_map,map_zero,map_Fa] at hJ'
 apply hi
 rw [ct_map,map_zero]
 apply hasse_of_certificates u v.unit_spec (s x) (s y) eqx eqy h₂' (p-2) hch hF' hJ' hcert
 intro e he
 apply ha e
 intro H
 exact he (by rw [coeff_mapRingHom,H,map_zero])
private theorem good_unit (p:ℕ) (hp:p.Prime) (hg:5<p):Nat.Coprime p 10:=by
 apply hp.coprime_iff_not_dvd.mpr
 intro hd
 have h:p∣2*5:=hd
 rcases hp.dvd_mul.mp h with h|h
 · have:=Nat.le_of_dvd (by decide:0<2) h; omega
 · have:=Nat.le_of_dvd (by decide:0<5) h; omega
theorem integrality_of_laurent_certificates (hc:LaurentCertificates):∀ n:ℕ,1≤n → ∃ z:ℤ,a n=z:=by
 apply integrality_of_good_primes
 · intro p hp hg h7 h41 hF H hH
   letI:Fact p.Prime:=⟨hp⟩
   have hβ:((F:Torus (ZMod p))^(p-1)).coeff 0=0:=by
     rw [F_map,←map_pow,coeff_mapRingHom]
     exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hF
   have hh:=hasse_zero hc p hg h7 h41 hβ (coeffMap (ZMod p) H) (by
     intro e he
     exact hH e (fun hz => he (by rw [coeff_mapRingHom,hz,map_zero])))
   change ((F^(p-2)*coeffMap (ZMod p) H):Torus (ZMod p)).coeff 0=0 at hh
   rw [F_map,←map_pow,←map_mul,coeff_mapRingHom] at hh
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
 · intro p r j hp hg h7 h41 hF hd
   letI:Fact p.Prime:=⟨hp⟩
   by_cases hr:r=0
   · simp [hr]
   have hr':0<r:=by omega
   cases j with
   | zero =>
     have h₁:2≤p^r:=hp.two_le.trans (Nat.le_self_pow hr p)
     have h₂:=Nat.le_of_dvd (show 0<0+1 by decide) hd
     omega
   | succ k =>
     have hβ:((F:Torus (ZMod p))^(p-1)).coeff 0≠0:=by
       rw [F_map,←map_pow,coeff_mapRingHom]
       exact fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
     have hh:=ordinary_zero hc p r k hg h7 h41 hr' hd hβ
     change ((F^k*target):Torus (ZMod (p^r))).coeff 0=0 at hh
     have he:(target:Torus (ZMod (p^r)))=coeffMap (ZMod (p^r)) goodH:=by
       simp only [target,goodH,map_add,map_mul,map_ofNat,F_map]
     rw [F_map,he,←map_pow,←map_mul,coeff_mapRingHom] at hh
     have hv:(p:ℤ)^r ∣ (goodF^k*goodH).coeff 0:=by
       rw [←Nat.cast_pow]
       exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
     rw [goodH_moment] at hv
     have cop:IsCoprime (p:ℤ) 10:=(good_unit p hp hg).isCoprime
     simpa using ((cop.pow_left (m:=r)).pow_right (n:=k+1)).dvd_of_dvd_mul_left hv
end
end A329105.CertificateClosure
end
section
namespace A329105.RowTransfer
open BiquadraticCertificate BiquadraticCertificate.BiForm CertificateExpressions
open CertificateTransfer RowCheck FastRowCheck
open MaterializedProjections
open TightProjection (bound)
open FixedToricSymmetries (project)
open FiniteMomentEvaluation ToricGraphMoment AddMonoidAlgebra
noncomputable section
set_option maxHeartbeats 1500000 in
private lemma col_shape (i:Fin 7):columns i=(columnIndices i).map rawColumn:=by fin_cases i <;> rfl
set_option maxHeartbeats 1500000 in
private lemma denom_unit {R:Type*} [CommRing R] (i:Fin 7) (h2:IsUnit (2:R)) (h3:IsUnit (3:R))
   (h5:IsUnit (5:R)) (h7:IsUnit (7:R)) (h41:IsUnit (41:R)):IsUnit ((CertificateRows.data i).1:R):=by
 have hd:(CertificateRows.data i).1 ∣ (2*3*5*7*41)^20:=by fin_cases i <;> decide +kernel
 have h:=(show IsUnit ((2*3*5*7*41:R)) from (((h2.mul h3).mul h5).mul h7).mul h41).pow 20
 apply isUnit_of_dvd_unit _ h
 obtain ⟨a,ha⟩:=hd
 refine ⟨(a:R),?_⟩
 simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n:ℕ => (n:R)) ha
variable {R:Type*} [CommRing R] (u:Rˣ) (hu:(u:R)=10) (x y:R) (hx:x^2=3) (hy:y^2=5)
set_option maxHeartbeats 1500000 in
private lemma scalarForm (a b c d:ℤ):value x y (const a b c d)=scalar R ((a:R)+x*(b:R)+y*((c:R)+x*(d:R))):=by
 simp only [value,ConcreteGraphMoments.graphPart,const,atom,eval,Pair.eval,IntegralTransform.cast_atom,
   map_add,map_mul]
 have he (v:R):ConcreteGraphMoments.dropParam R (single (0:SparseLaurent.Exp) v)=scalar R v:=by
   rw [ConcreteGraphMoments.drop_single,map_zero]
   rfl
 change ConcreteGraphMoments.dropParam R (single 0 (a:R))+
   ConcreteGraphMoments.dropParam R (single 0 x)*ConcreteGraphMoments.dropParam R (single 0 (b:R))+
   ConcreteGraphMoments.dropParam R (single 0 y)*(ConcreteGraphMoments.dropParam R (single 0 (c:R))+
   ConcreteGraphMoments.dropParam R (single 0 x)*ConcreteGraphMoments.dropParam R (single 0 (d:R)))=_
 simp only [he]
set_option maxHeartbeats 1500000 in
private lemma scalar_mul (r:R) (P:Torus R):scalar R r*P=r • P:=by
 ext e
 rw [coeff_scal_mul]
 rfl
private abbrev r (a:R):LF R:=singleZeroRingHom a
include hx hy in
set_option maxHeartbeats 1500000 in
private lemma exact_columns (b:BiForm) (hb:b∈exactColumns) (hg:∀ s,certified (graphDiff s)=true) :
   project u (value x y b) ∈ exactSpan u (r x) (r y):=by
 simp only [exactColumns,List.mem_append,List.mem_map] at hb
 rcases hb with ⟨⟨w,e⟩,_,rfl⟩|hb
 · rw [exact_eval x y hx hy]
   exact Submodule.subset_span ⟨.deriv w e,rfl⟩
 · have H (s:Bool):project u (value x y (CertificateRows.graphCoefficients s))∈exactSpan u (r x) (r y):=by
     have hh:=value_zero_of_certified x y (graphDiff s) (hg s)
     rw [graphDiff,value_sub,sub_eq_zero,graph_eval x y hx hy] at hh
     rw [←hh]
     exact Submodule.subset_span ⟨.graph s,rfl⟩
   simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
   rcases hb with rfl|rfl
   · exact H false
   · exact H true
private def carrier (i:Fin 7):Submodule R (Torus R) :=
 if i=0 then exactSpan u (r x) (r y) else hasseSpan u (r x) (r y)
include hx hy in
set_option maxHeartbeats 1500000 in
private lemma column_mem (i:Fin 7) (b:BiForm) (hb:b∈columns i) (hg:∀ s,certified (graphDiff s)=true) :
   project u (value x y b) ∈ carrier u x y i:=by
 by_cases hi:i=0
 · simp only [carrier,hi,if_pos]
   simp only [columns,hi,if_pos] at hb
   exact exact_columns u x y hx hy b hb hg
 · simp only [columns,carrier,if_neg hi,List.mem_append] at hb ⊢
   rcases hb with hb|hb
   · exact (le_sup_left:exactSpan u (r x) (r y) ≤ hasseSpan u (r x) (r y)) (exact_columns u x y hx hy b hb hg)
   · apply (le_sup_right:Submodule.span R {project u DiagonalLaurent.F,project u DiagonalLaurent.Fa} ≤ hasseSpan u (r x) (r y))
     apply Submodule.subset_span
     simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
     rcases hb with rfl|rfl
     · rw [F_eval x y hx hy]; exact Set.mem_insert _ _
     · rw [Fa_eval x y hx hy]; exact Set.mem_insert_of_mem _ rfl
set_option maxHeartbeats 1500000 in
private lemma sum_mem (U:Submodule R (Torus R)) (l:List (Torus R)) (h:∀ a∈l,a∈U):l.sum∈U:=by
 induction l with
 | nil => exact U.zero_mem
 | cons a l ih => exact U.add_mem (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
include hu hx hy in
set_option maxHeartbeats 1500000 in
private theorem checked_row (i:Fin 7) (hd:IsUnit ((CertificateRows.data i).1:R)) (hC:Sound) :
   project u (value x y (inputs i)) ∈ carrier u x y i:=by
 cases hdcs:CertificateRows.data i
 rename_i d cs
 have hd':IsUnit (d:R):=by simpa only [hdcs] using hd
 let l:=cs.zip (columnIndices i)
 let Q:(ℤ×ℤ×ℤ×ℤ)×Fin 11 → Torus R:=fun ((a,b,c,e),j) => value x y (mul (const a b c e) (projectedColumn j))
 have h:=value_zero_of_certified x y (materializedDiff i) (hC.rowsCorrect i)
 rw [materializedDiff,hdcs] at h
 dsimp only at h
 rw [value_sub,sub_eq_zero,value_scale,Int.cast_natCast,input_value hC u hu x y,value_sum,List.map_map] at h
 change (d:Torus R)*((10:Torus R)^bound*project u (value x y (inputs i)))=(l.map Q).sum at h
 rw [←map_natCast (scalar R) d,←map_ofNat (scalar R) 10,←map_pow,scalar_mul,scalar_mul,smul_smul] at h
 have hh:(l.map Q).sum ∈ carrier u x y i:=by
   apply sum_mem
   intro a ha
   obtain ⟨⟨⟨a,b,c,e⟩,j⟩,hj,rfl⟩:=List.mem_map.mp ha
   have Hf:rawColumn j ∈ columns i:=by
     rw [col_shape]
     exact List.mem_map.mpr ⟨j,(List.of_mem_zip hj).2,rfl⟩
   change value x y (mul (const a b c e) (projectedColumn j)) ∈ _
   rw [value_mul x y hx hy,scalarForm,column_value hC u hu x y,←map_ofNat (scalar R) 10,←map_pow,scalar_mul,scalar_mul]
   exact (carrier u x y i).smul_mem _ ((carrier u x y i).smul_mem _ (column_mem u x y hx hy i _ Hf hC.graphsCorrect))
 rw [←h] at hh
 have hu10:IsUnit (10:R):=by rw [←hu]; exact u.isUnit
 have huD:=hd'.mul (hu10.pow bound)
 let z:Rˣ:=huD.unit
 have hz:(z:R)=d*10^bound:=huD.unit_spec
 have he:=(carrier u x y i).smul_mem ((↑z⁻¹):R) hh
 rwa [smul_smul,←hz,←Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at he
set_option maxHeartbeats 1500000 in
set_option maxHeartbeats 1500000 in
theorem laurent_certificates_of_checks (hC:Sound):CertificateClosure.LaurentCertificates:=by
 intro R _ u hu h2 h3 h5 h7 h41 x y hx hy
 constructor
 · have h:=checked_row u hu x y hx hy 0 (denom_unit 0 h2 h3 h5 h7 h41) hC
   simpa only [carrier,inputs,if_pos rfl,if_true,ordinary_eval x y hx hy] using h
 · intro a b c ha ha' hc hc' hb
   have ha0:a=0 ∨ a=1:=by omega
   have hb0:b=0 ∨ b=1:=by omega
   have hc0:c=0 ∨ c=1:=by omega
   have t (i:Fin 7) (hi:i≠0) (e:XYZ) (he:value x y (inputs i)=single e 1) :
       project u (single e (1:R))∈hasseSpan u (r x) (r y):=by
     have h:=checked_row u hu x y hx hy i (denom_unit i h2 h3 h5 h7 h41) hC
     simpa only [carrier,if_neg hi,he] using h
   have s (i:Fin 7) (hi:i≠0) (e:XYZ)
       (he:inputs i=atom (e.1,e.2.1,e.2.2,0) 1 0 0 0) :
       project u (single e (1:R))∈hasseSpan u (r x) (r y):=by
     apply t i hi e
     rw [he,value_atom,Int.cast_one]
     rfl
   rcases ha0 with rfl|rfl <;> rcases hb0 with rfl|rfl <;> rcases hc0 with rfl|rfl
   · exact s 1 (by decide) _ rfl
   · omega
   · exact s 2 (by decide) _ rfl
   · exact s 3 (by decide) _ rfl
   · exact s 4 (by decide) _ rfl
   · omega
   · exact s 5 (by decide) _ rfl
   · exact s 6 (by decide) _ rfl
end
end A329105.RowTransfer
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in0Fits:fitsBi (inputs 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in00ok:check 96 (compactComponent (inputProjectionDiff 0).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in01ok:check 96 (compactComponent (inputProjectionDiff 0).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in02ok:check 96 (compactComponent (inputProjectionDiff 0).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in03ok:check 96 (compactComponent (inputProjectionDiff 0).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in0ok:certified (inputProjectionDiff 0)=true:=by
 simp only [certified,in00ok,in01ok,in02ok,in03ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in1Fits:fitsBi (inputs 1)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in10ok:check 96 (compactComponent (inputProjectionDiff 1).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in11ok:check 96 (compactComponent (inputProjectionDiff 1).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in12ok:check 96 (compactComponent (inputProjectionDiff 1).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in13ok:check 96 (compactComponent (inputProjectionDiff 1).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in1ok:certified (inputProjectionDiff 1)=true:=by
 simp only [certified,in10ok,in11ok,in12ok,in13ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in2Fits:fitsBi (inputs 2)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in20ok:check 96 (compactComponent (inputProjectionDiff 2).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in21ok:check 96 (compactComponent (inputProjectionDiff 2).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in22ok:check 96 (compactComponent (inputProjectionDiff 2).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in23ok:check 96 (compactComponent (inputProjectionDiff 2).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in2ok:certified (inputProjectionDiff 2)=true:=by
 simp only [certified,in20ok,in21ok,in22ok,in23ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in3Fits:fitsBi (inputs 3)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in30ok:check 96 (compactComponent (inputProjectionDiff 3).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in31ok:check 96 (compactComponent (inputProjectionDiff 3).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in32ok:check 96 (compactComponent (inputProjectionDiff 3).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in33ok:check 96 (compactComponent (inputProjectionDiff 3).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in3ok:certified (inputProjectionDiff 3)=true:=by
 simp only [certified,in30ok,in31ok,in32ok,in33ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in4Fits:fitsBi (inputs 4)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in40ok:check 96 (compactComponent (inputProjectionDiff 4).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in41ok:check 96 (compactComponent (inputProjectionDiff 4).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in42ok:check 96 (compactComponent (inputProjectionDiff 4).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in43ok:check 96 (compactComponent (inputProjectionDiff 4).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in4ok:certified (inputProjectionDiff 4)=true:=by
 simp only [certified,in40ok,in41ok,in42ok,in43ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in5Fits:fitsBi (inputs 5)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in50ok:check 96 (compactComponent (inputProjectionDiff 5).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in51ok:check 96 (compactComponent (inputProjectionDiff 5).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in52ok:check 96 (compactComponent (inputProjectionDiff 5).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in53ok:check 96 (compactComponent (inputProjectionDiff 5).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in5ok:certified (inputProjectionDiff 5)=true:=by
 simp only [certified,in50ok,in51ok,in52ok,in53ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in6Fits:fitsBi (inputs 6)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in60ok:check 96 (compactComponent (inputProjectionDiff 6).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in61ok:check 96 (compactComponent (inputProjectionDiff 6).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in62ok:check 96 (compactComponent (inputProjectionDiff 6).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem in63ok:check 96 (compactComponent (inputProjectionDiff 6).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem in6ok:certified (inputProjectionDiff 6)=true:=by
 simp only [certified,in60ok,in61ok,in62ok,in63ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co0Fits:fitsBi (rawColumn 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co00ok:check 96 (compactComponent (columnProjectionDiff 0).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co01ok:check 96 (compactComponent (columnProjectionDiff 0).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co02ok:check 96 (compactComponent (columnProjectionDiff 0).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co03ok:check 96 (compactComponent (columnProjectionDiff 0).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co0ok:certified (columnProjectionDiff 0)=true:=by
 simp only [certified,co00ok,co01ok,co02ok,co03ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co1Fits:fitsBi (rawColumn 1)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co1_0ok:check 96 (compactComponent (columnProjectionDiff 1).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co1_1ok:check 96 (compactComponent (columnProjectionDiff 1).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co1_2ok:check 96 (compactComponent (columnProjectionDiff 1).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co1_3ok:check 96 (compactComponent (columnProjectionDiff 1).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co1ok:certified (columnProjectionDiff 1)=true:=by
 simp only [certified,co1_0ok,co1_1ok,co1_2ok,co1_3ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co2Fits:fitsBi (rawColumn 2)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co20ok:check 96 (compactComponent (columnProjectionDiff 2).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co21ok:check 96 (compactComponent (columnProjectionDiff 2).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co22ok:check 96 (compactComponent (columnProjectionDiff 2).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co23ok:check 96 (compactComponent (columnProjectionDiff 2).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co2ok:certified (columnProjectionDiff 2)=true:=by
 simp only [certified,co20ok,co21ok,co22ok,co23ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co3Fits:fitsBi (rawColumn 3)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co30ok:check 96 (compactComponent (columnProjectionDiff 3).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co31ok:check 96 (compactComponent (columnProjectionDiff 3).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co32ok:check 96 (compactComponent (columnProjectionDiff 3).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co33ok:check 96 (compactComponent (columnProjectionDiff 3).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co3ok:certified (columnProjectionDiff 3)=true:=by
 simp only [certified,co30ok,co31ok,co32ok,co33ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co4Fits:fitsBi (rawColumn 4)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co40ok:check 96 (compactComponent (columnProjectionDiff 4).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co41ok:check 96 (compactComponent (columnProjectionDiff 4).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co42ok:check 96 (compactComponent (columnProjectionDiff 4).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co43ok:check 96 (compactComponent (columnProjectionDiff 4).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co4ok:certified (columnProjectionDiff 4)=true:=by
 simp only [certified,co40ok,co41ok,co42ok,co43ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co5Fits:fitsBi (rawColumn 5)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co50ok:check 96 (compactComponent (columnProjectionDiff 5).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co51ok:check 96 (compactComponent (columnProjectionDiff 5).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co52ok:check 96 (compactComponent (columnProjectionDiff 5).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co53ok:check 96 (compactComponent (columnProjectionDiff 5).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co5ok:certified (columnProjectionDiff 5)=true:=by
 simp only [certified,co50ok,co51ok,co52ok,co53ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co6Fits:fitsBi (rawColumn 6)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co60ok:check 96 (compactComponent (columnProjectionDiff 6).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co61ok:check 96 (compactComponent (columnProjectionDiff 6).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co62ok:check 96 (compactComponent (columnProjectionDiff 6).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co63ok:check 96 (compactComponent (columnProjectionDiff 6).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co6ok:certified (columnProjectionDiff 6)=true:=by
 simp only [certified,co60ok,co61ok,co62ok,co63ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co7Fits:fitsBi (rawColumn 7)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co70ok:check 96 (compactComponent (columnProjectionDiff 7).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co71ok:check 96 (compactComponent (columnProjectionDiff 7).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co72ok:check 96 (compactComponent (columnProjectionDiff 7).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co73ok:check 96 (compactComponent (columnProjectionDiff 7).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co7ok:certified (columnProjectionDiff 7)=true:=by
 simp only [certified,co70ok,co71ok,co72ok,co73ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co8Fits:fitsBi (rawColumn 8)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co80ok:check 96 (compactComponent (columnProjectionDiff 8).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co81ok:check 96 (compactComponent (columnProjectionDiff 8).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co82ok:check 96 (compactComponent (columnProjectionDiff 8).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co83ok:check 96 (compactComponent (columnProjectionDiff 8).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co8ok:certified (columnProjectionDiff 8)=true:=by
 simp only [certified,co80ok,co81ok,co82ok,co83ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co9Fits:fitsBi (rawColumn 9)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co90ok:check 96 (compactComponent (columnProjectionDiff 9).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co91ok:check 96 (compactComponent (columnProjectionDiff 9).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co92ok:check 96 (compactComponent (columnProjectionDiff 9).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co93ok:check 96 (compactComponent (columnProjectionDiff 9).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co9ok:certified (columnProjectionDiff 9)=true:=by
 simp only [certified,co90ok,co91ok,co92ok,co93ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co10Fits:fitsBi (rawColumn 10)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co100ok:check 96 (compactComponent (columnProjectionDiff 10).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co101ok:check 96 (compactComponent (columnProjectionDiff 10).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co102ok:check 96 (compactComponent (columnProjectionDiff 10).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem co103ok:check 96 (compactComponent (columnProjectionDiff 10).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem co10ok:certified (columnProjectionDiff 10)=true:=by
 simp only [certified,co100ok,co101ok,co102ok,co103ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro00ok:check 96 (compactComponent (materializedDiff 0).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro01ok:check 96 (compactComponent (materializedDiff 0).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro02ok:check 96 (compactComponent (materializedDiff 0).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro03ok:check 96 (compactComponent (materializedDiff 0).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro0ok:certified (materializedDiff 0)=true:=by
 simp only [certified,ro00ok,ro01ok,ro02ok,ro03ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro10ok:check 96 (compactComponent (materializedDiff 1).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro11ok:check 96 (compactComponent (materializedDiff 1).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro12ok:check 96 (compactComponent (materializedDiff 1).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro13ok:check 96 (compactComponent (materializedDiff 1).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro1ok:certified (materializedDiff 1)=true:=by
 simp only [certified,ro10ok,ro11ok,ro12ok,ro13ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro20ok:check 96 (compactComponent (materializedDiff 2).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro21ok:check 96 (compactComponent (materializedDiff 2).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro22ok:check 96 (compactComponent (materializedDiff 2).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro23ok:check 96 (compactComponent (materializedDiff 2).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro2ok:certified (materializedDiff 2)=true:=by
 simp only [certified,ro20ok,ro21ok,ro22ok,ro23ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro30ok:check 96 (compactComponent (materializedDiff 3).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro31ok:check 96 (compactComponent (materializedDiff 3).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro32ok:check 96 (compactComponent (materializedDiff 3).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro33ok:check 96 (compactComponent (materializedDiff 3).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro3ok:certified (materializedDiff 3)=true:=by
 simp only [certified,ro30ok,ro31ok,ro32ok,ro33ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro40ok:check 96 (compactComponent (materializedDiff 4).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro41ok:check 96 (compactComponent (materializedDiff 4).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro42ok:check 96 (compactComponent (materializedDiff 4).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro43ok:check 96 (compactComponent (materializedDiff 4).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro4ok:certified (materializedDiff 4)=true:=by
 simp only [certified,ro40ok,ro41ok,ro42ok,ro43ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro50ok:check 96 (compactComponent (materializedDiff 5).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro51ok:check 96 (compactComponent (materializedDiff 5).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro52ok:check 96 (compactComponent (materializedDiff 5).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro53ok:check 96 (compactComponent (materializedDiff 5).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro5ok:certified (materializedDiff 5)=true:=by
 simp only [certified,ro50ok,ro51ok,ro52ok,ro53ok,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro60ok:check 96 (compactComponent (materializedDiff 6).re.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro61ok:check 96 (compactComponent (materializedDiff 6).re.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro62ok:check 96 (compactComponent (materializedDiff 6).im.re)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ro63ok:check 96 (compactComponent (materializedDiff 6).im.im)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ro6ok:certified (materializedDiff 6)=true:=by
 simp only [certified,ro60ok,ro61ok,ro62ok,ro63ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
private def gr00:=compactComponent (graphDiff false).re.re
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr00s:decide (Inside gr00)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr00m:decide (mass gr00<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr00p:((pack2WithLowest 96 gr00).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr00ok:check 96 gr00=true:=by simp only [check,gr00s,gr00m,gr00p,Bool.and_self]
private def gr01:=compactComponent (graphDiff false).re.im
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr01s:decide (Inside gr01)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr01m:decide (mass gr01<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr01p:((pack2WithLowest 96 gr01).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr01ok:check 96 gr01=true:=by simp only [check,gr01s,gr01m,gr01p,Bool.and_self]
private def gr02:=compactComponent (graphDiff false).im.re
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr02s:decide (Inside gr02)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr02m:decide (mass gr02<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr02p:((pack2WithLowest 96 gr02).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr02ok:check 96 gr02=true:=by simp only [check,gr02s,gr02m,gr02p,Bool.and_self]
private def gr03:=compactComponent (graphDiff false).im.im
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr03s:decide (Inside gr03)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr03m:decide (mass gr03<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr03p:((pack2WithLowest 96 gr03).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr03ok:check 96 gr03=true:=by simp only [check,gr03s,gr03m,gr03p,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gr0ok:certified (graphDiff false)=true:=by
 change (check 96 gr00 && check 96 gr01 && check 96 gr02 && check 96 gr03)=true
 simp only [gr00ok,gr01ok,gr02ok,gr03ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
open RowCheck TightProjection IntervalLaurentCheck PackedLaurent.Form
section
private def gr10:=compactComponent (graphDiff true).re.re
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr10s:decide (Inside gr10)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr10m:decide (mass gr10<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr10p:((pack2WithLowest 96 gr10).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr10ok:check 96 gr10=true:=by simp only [check,gr10s,gr10m,gr10p,Bool.and_self]
private def gr11:=compactComponent (graphDiff true).re.im
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr11s:decide (Inside gr11)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr11m:decide (mass gr11<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr11p:((pack2WithLowest 96 gr11).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr11ok:check 96 gr11=true:=by simp only [check,gr11s,gr11m,gr11p,Bool.and_self]
private def gr12:=compactComponent (graphDiff true).im.re
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr12s:decide (Inside gr12)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr12m:decide (mass gr12<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr12p:((pack2WithLowest 96 gr12).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr12ok:check 96 gr12=true:=by simp only [check,gr12s,gr12m,gr12p,Bool.and_self]
private def gr13:=compactComponent (graphDiff true).im.im
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr13s:decide (Inside gr13)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr13m:decide (mass gr13<((2:ℤ)^96).natAbs)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr13p:((pack2WithLowest 96 gr13).2 == 0)=true:=by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem gr13ok:check 96 gr13=true:=by simp only [check,gr13s,gr13m,gr13p,Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gr1ok:certified (graphDiff true)=true:=by
 change (check 96 gr10 && check 96 gr11 && check 96 gr12 && check 96 gr13)=true
 simp only [gr10ok,gr11ok,gr12ok,gr13ok,Bool.and_self]
end
end A329105.FastRowCheck
end
section
namespace A329105.FastRowCheck
theorem checked:Sound where
 inputFits i:=by
   fin_cases i
   · exact in0Fits
   · exact in1Fits
   · exact in2Fits
   · exact in3Fits
   · exact in4Fits
   · exact in5Fits
   · exact in6Fits
 columnFits i:=by
   fin_cases i
   · exact co0Fits
   · exact co1Fits
   · exact co2Fits
   · exact co3Fits
   · exact co4Fits
   · exact co5Fits
   · exact co6Fits
   · exact co7Fits
   · exact co8Fits
   · exact co9Fits
   · exact co10Fits
 inputsCorrect i:=by
   fin_cases i
   · exact in0ok
   · exact in1ok
   · exact in2ok
   · exact in3ok
   · exact in4ok
   · exact in5ok
   · exact in6ok
 columnsCorrect i:=by
   fin_cases i
   · exact co0ok
   · exact co1ok
   · exact co2ok
   · exact co3ok
   · exact co4ok
   · exact co5ok
   · exact co6ok
   · exact co7ok
   · exact co8ok
   · exact co9ok
   · exact co10ok
 rowsCorrect i:=by
   fin_cases i
   · exact ro0ok
   · exact ro1ok
   · exact ro2ok
   · exact ro3ok
   · exact ro4ok
   · exact ro5ok
   · exact ro6ok
 graphsCorrect b:=by
   cases b
   · exact gr0ok
   · exact gr1ok
end A329105.FastRowCheck
end
theorem OMA.solution:type_of% @OMA.S_oeis_a329105.main :=
 A329105.CertificateClosure.integrality_of_laurent_certificates
   (A329105.RowTransfer.laurent_certificates_of_checks A329105.FastRowCheck.checked)
