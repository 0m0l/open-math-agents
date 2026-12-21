import OMAStatements.S_arxiv_2106_06262
/- Both array conventions follow CMPP. Moment determinant method of Yao, arXiv:2612.01028.
   Adapted from the companion type A and type D Lean proofs in the open-math-agents project.
   Cauchy–Binet adapted from OMA.P_mo_324744. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b8b2cf95134ba80ad68fb567f97de47e692f89a/proofs/mo-324744.lean#L340-L478 (via LTS Wiki)
/- The common grid reverses the rows and subtracts one from the part label.
  Phase.bit is 0 for even width and 1 for odd width. It fixes the initial
  tail weight, the admissible cell parity, and the indices of the inserted rows.
  A and C below specialize the two determinants. C uses simultaneous signed
  shifts of all coordinates for the mixed-stride affine denominator. -/
namespace OMA.CMPP
noncomputable section
open Classical BigOperators
def Zaa {n:ℕ} (k:Fin (n+1)→ ℕ):ℕ:=∑ i,k i
class Phase where
 bit:Fin 2
section
variable [Yp:Phase]
abbrev Cell (d:ℕ):=Fin (d+1) × ℤ
abbrev Zab (d:ℕ):=ℤ × Fin (d+1)
def Zac {d:ℕ} (c:Cell d):Prop:=
 -1≤ c.2∧ c.2 % 2=((c.1.val:ℤ)+Yp.bit.val) % 2
def path {d:ℕ} (p:Fin (d+1)→ ℤ):Prop:=
 (∀ r,Zac (r,p r))∧
  ∀ r s,r.val+1=s.val→ |p r-p s|=1
def Zad {d:ℕ} (c:Cell d):Zab d:=
 ((c.2-c.1.val-(2-Yp.bit.val))/2,c.1)
def Zae {d:ℕ} (i:Zab d):ℤ:=i.1+i.2.val
def cellOf {d:ℕ} (i:Zab d):Cell d:=(i.2,i.1+Zae i+(2-Yp.bit.val))
def within {d:ℕ} (i j:Zab d):Prop:=
 j.1≤ i.1∧ Zae i≤ Zae j
def nested {d:ℕ} (s:Finset (Zab d)):Prop:=
 ∀ i∈ s,∀ j∈ s,within i j∨ within j i
lemma Zaf {d:ℕ} (i:Zab d):Zad (cellOf i)=i:=by
 rcases i with ⟨a,r⟩
 simp only [Zad,cellOf,Zae,Prod.mk.injEq,and_true]
 omega
lemma Zag {d:ℕ} (c:Cell d) (hc:Zac c):
  cellOf (Zad c)=c:=by
 rcases c with ⟨r,j⟩
 simp only [Zac] at hc
 simp only [cellOf,Zad,Zae,Prod.mk.injEq,true_and]
 omega
lemma Zah {d:ℕ} (a b:Cell d) (ha:Zac a) (hb:Zac b):
  (within (Zad a) (Zad b)∨ within (Zad b) (Zad a))↔
   |a.2-b.2|≤ |(a.1.val:ℤ)-b.1.val|:=by
 simp only [Zac] at ha hb
 simp only [within,Zad,Zae]
 rcases le_total a.2 b.2 with hj | hj <;> rcases le_total a.1.val b.1.val with hr | hr
 ·rw [abs_of_nonpos (by omega:a.2-b.2≤ 0),
   abs_of_nonpos (by omega:(a.1.val:ℤ)-b.1.val≤ 0)]
  omega
 ·rw [abs_of_nonpos (by omega:a.2-b.2≤ 0),
   abs_of_nonneg (by omega:0≤ (a.1.val:ℤ)-b.1.val)]
  omega
 ·rw [abs_of_nonneg (by omega:0≤ a.2-b.2),
   abs_of_nonpos (by omega:(a.1.val:ℤ)-b.1.val≤ 0)]
  omega
 ·rw [abs_of_nonneg (by omega:0≤ a.2-b.2),
   abs_of_nonneg (by omega:0≤ (a.1.val:ℤ)-b.1.val)]
  omega
lemma Zai {d:ℕ} {p:Fin (d+1)→ ℤ} (hp:path p)
  (r s:Fin (d+1)):|p r-p s|≤ |(r.val:ℤ)-s.val|:=by
 have forward (m:ℕ) (r s:Fin (d+1)) (hs:s.val=m) (hle:r.val≤ s.val):
   |p r-p s|≤ (s.val:ℤ)-r.val:=by
  induction m generalizing r s with
  | zero=>
   have he:r=s:=Fin.ext (by omega)
   simp [he]
  | succ m ih=>
   by_cases he:r=s
   ·simp [he]
   let t:Fin (d+1):=⟨m,by have:=s.isLt; omega⟩
   have hne:r.val≠ s.val:=fun h=> he (Fin.ext h)
   have hrt:r.val≤ t.val:=by dsimp [t]; omega
   have ht:t.val+1=s.val:=by dsimp [t]; omega
   calc
    |p r-p s|=|p r-p t+(p t-p s)|:=by
     congr 1
     ring
    _≤ |p r-p t|+|p t-p s|:=abs_add_le _ _
    _≤ (s.val:ℤ)-r.val:=by
     have hi:=ih r t rfl hrt
     rw [hp.2 t s ht]
     omega
 rcases le_total r.val s.val with h | h
 ·rw [abs_of_nonpos (by omega:(r.val:ℤ)-s.val≤ 0)]
  have:=forward s.val r s rfl h
  omega
 ·rw [abs_sub_comm (p r) (p s),abs_of_nonneg (by omega:0≤ (r.val:ℤ)-s.val)]
  exact forward r.val s r rfl h
lemma Zaj {d:ℕ} (cells:Finset (Cell d))
  (ha:∀ c∈ cells,Zac c)
  (hc:∀ a∈ cells,∀ b∈ cells,|a.2-b.2|≤ |(a.1.val:ℤ)-b.1.val|):
  ∃ p,path p∧ ∀ c∈ cells,p c.1=c.2:=by
 by_cases hnon:cells.Nonempty
 ·let upper (r:Fin (d+1)) (c:Cell d):=c.2+|(r.val:ℤ)-c.1.val|
  let p (r:Fin (d+1)):=(cells.image (upper r)).min' (hnon.image _)
  have below (r:Fin (d+1)) (c:Cell d) (hmem:c∈ cells):p r≤ upper r c:=
   Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  have attains (r:Fin (d+1)):∃ c∈ cells,upper r c=p r:=
   Finset.mem_image.mp (Finset.min'_mem _ (hnon.image _))
  have par (r:Fin (d+1)):Zac (r,p r):=by
   obtain ⟨c,hm,hp⟩:=attains r
   have h:=ha c hm
   simp only [Zac] at h ⊢
   rw [← hp]
   dsimp only [upper]
   rcases le_total c.1.val r.val with hl | hl
   ·rw [abs_of_nonneg (by omega:0≤ (r.val:ℤ)-c.1.val)]
    omega
   ·rw [abs_of_nonpos (by omega:(r.val:ℤ)-c.1.val≤ 0)]
    omega
  refine ⟨p,⟨par,?_⟩,?_⟩
  ·intro r s hrs
   have move (c:Cell d):|upper r c-upper s c|≤ 1:=by
    dsimp only [upper]
    rw [abs_le]
    by_cases hle:c.1.val≤ r.val
    ·rw [abs_of_nonneg (by omega:0≤ (r.val:ℤ)-c.1.val),
      abs_of_nonneg (by omega:0≤ (s.val:ℤ)-c.1.val)]
     omega
    ·rw [abs_of_nonpos (by omega:(r.val:ℤ)-c.1.val≤ 0),
      abs_of_nonpos (by omega:(s.val:ℤ)-c.1.val≤ 0)]
     omega
   obtain ⟨a,ha',heqa⟩:=attains r
   obtain ⟨b,hb',heqb⟩:=attains s
   have har:=below s a ha'
   have hbr:=below r b hb'
   have had:=(abs_le.mp (move a)).1
   have hbd:=(abs_le.mp (move b)).2
   have hpr:=(par r).2
   have hps:=(par s).2
   change (p r) % 2=((r.val:ℤ)+Yp.bit.val) % 2 at hpr
   change (p s) % 2=((s.val:ℤ)+Yp.bit.val) % 2 at hps
   rcases le_total (p r) (p s) with hle | hle
   ·rw [abs_of_nonpos (by omega:p r-p s≤ 0)]
    omega
   ·rw [abs_of_nonneg (by omega:0≤ p r-p s)]
    omega
  ·intro c hm
   have hh:=below c.1 c hm
   have hupper:upper c.1 c=c.2:=by simp [upper]
   rw [hupper] at hh
   obtain ⟨b,hb,hp⟩:=attains c.1
   have hdiff:=(abs_le.mp (hc c hm b hb)).2
   have hge:c.2≤ upper c.1 b:=by
    dsimp only [upper]
    omega
   exact le_antisymm hh (hp ▸ hge)
 ·have hempty:=Finset.not_nonempty_iff_eq_empty.mp hnon
  refine ⟨fun r=> ((r.val:ℤ)+Yp.bit.val),⟨fun r=> ⟨?_,rfl⟩,?_⟩,?_⟩
  ·change -1≤ ((r.val:ℤ)+Yp.bit.val)
   omega
  ·intro r s hrs
   rw [abs_of_nonpos (by omega:((r.val:ℤ)+Yp.bit.val)-((s.val:ℤ)+Yp.bit.val)≤ 0)]
   omega
  ·simp [hempty]
lemma Zak {d H:ℕ} (entry:Cell d→ ℕ):
  (∀ p,path p→ (∑ r,entry (r,p r))≤ H)↔
   ∀ s:Finset (Zab d),nested s→ (∀ i∈ s,Zac (cellOf i))→
    (∑ i∈ s,entry (cellOf i))≤ H:=by
 have sum_on_path (p:Fin (d+1)→ ℤ) (hp:path p):
   (∑ x∈ Finset.univ.image (fun r=> Zad (r,p r)),entry (cellOf x))=
    ∑ r,entry (r,p r):=by
  rw [Finset.sum_image]
  ·exact Finset.sum_congr rfl (fun r _=> congrArg entry (Zag _ (hp.1 r)))
  ·intro r _ s _ hrs
   exact congrArg Prod.snd hrs
 constructor
 ·intro h s hn ha
  let cells:=s.image cellOf
  have ha':∀ c∈ cells,Zac c:=by
   intro c hc
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hc
   exact ha i hi
  have hc:∀ a∈ cells,∀ b∈ cells,|a.2-b.2|≤ |(a.1.val:ℤ)-b.1.val|:=by
   intro a ha₁ b hb₁
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha₁
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb₁
   apply (Zah _ _ (ha i hi) (ha j hj)).1
   simpa only [Zaf] using hn i hi j hj
  obtain ⟨p,hp,he⟩:=Zaj cells ha' hc
  have hsub:s ⊆ Finset.univ.image (fun r=> Zad (r,p r)):=by
   intro i hi
   have hpi:=he (cellOf i) (Finset.mem_image_of_mem cellOf hi)
   refine Finset.mem_image.mpr ⟨(cellOf i).1,Finset.mem_univ _,?_⟩
   rw [hpi]
   exact Zaf i
  calc
   (∑ i∈ s,entry (cellOf i))≤
     ∑ i∈ Finset.univ.image (fun r=> Zad (r,p r)),entry (cellOf i):=
    Finset.sum_le_sum_of_subset hsub
   _=∑ r,entry (r,p r):=sum_on_path p hp
   _≤ H:=h p hp
 ·intro h p hp
  rw [← sum_on_path p hp]
  apply h
  ·intro i hi j hj
   obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hi
   obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hj
   exact (Zah _ _ (hp.1 r) (hp.1 s)).2 (Zai hp r s)
  ·intro i hi
   obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hi
   rw [Zag _ (hp.1 r)]
   exact hp.1 r
abbrev Zal (d N:ℕ):=Fin (d+1)→ Fin N→ Fin (N+1)
def weight {d N:ℕ} (f:Zal d N):ℕ:=
 ∑ r,∑ j,(j.val+1)*(f r j).val
def Zam {d N:ℕ} (boundary:Fin (d+1)→ ℕ) (f:Zal d N)
  (c:Cell d):ℕ:=
 if c.2≤ 0 then boundary c.1
 else if h:c.2.toNat-1 < N then (f c.1 ⟨c.2.toNat-1,h⟩).val
 else 0
def Zan {d N:ℕ} (H:ℕ) (boundary:Fin (d+1)→ ℕ) (f:Zal d N):Prop:=
 weight f=N∧ (∀ r j,r.val % 2≠ (j.val+(1-Yp.bit.val)) % 2→ (f r j).val=0)∧
  ∀ p,path p→ (∑ r,Zam boundary f (r,p r))≤ H
end
abbrev Zao:=LaurentSeries ℚ
def scale (d:ℕ):ℕ:=24*d
def qInt (s:ℕ) (e:ℤ):Zao:=HahnSeries.single ((s:ℤ)*e) 1
lemma Zap (s:ℕ):qInt s 0=1:=by
 simp [qInt,HahnSeries.single_zero_one]
lemma Zaq (s:ℕ) (e f:ℤ):qInt s (e+f)=qInt s e*qInt s f:=by
 simp [qInt,HahnSeries.single_mul_single,mul_add]
lemma Zar (s:ℕ) (e:ℤ):
  (qInt s e).orderTop=(((s:ℤ)*e:ℤ):WithTop ℤ):=by
 exact HahnSeries.orderTop_single one_ne_zero
lemma Zas (s:ℕ) (e:ℤ):qInt s e≠ 0:=by
 intro he
 have h:=Zar s e
 rw [he,HahnSeries.orderTop_zero] at h
 exact WithTop.top_ne_coe h
lemma Zat (s:ℕ) (e:ℤ) (n:ℕ):(qInt s e)^n=qInt s (e*n):=by
 induction n with
 | zero=> simp [Zap]
 | succ n ih=> rw [pow_succ,ih,← Zaq,Nat.cast_succ,mul_add,mul_one]
lemma Zau {s:ℕ} (hs:0 < s) {e:ℤ} (he:0 < e):
  (1-qInt s e).orderTop=0:=by
 rw [HahnSeries.orderTop_sub,HahnSeries.orderTop_one]
 rw [HahnSeries.orderTop_one,Zar]
 exact_mod_cast mul_pos (Int.natCast_pos.mpr hs) he
lemma Zav {s:ℕ} (hs:0 < s) {e:ℤ} (he:0 < e):
  1-qInt s e≠ 0:=by
 intro h
 simpa [h] using Zau hs he
lemma Zaw {f:Zao} (h:f.orderTop=0):(f⁻¹).orderTop=0:=by
 have hf:f≠ 0:=by
  intro hzero
  rw [hzero,HahnSeries.orderTop_zero] at h
  exact WithTop.top_ne_coe h
 calc
  (f⁻¹).orderTop=f.orderTop+(f⁻¹).orderTop:=by rw [h,zero_add]
  _=(f*f⁻¹).orderTop:=(HahnSeries.orderTop_mul f f⁻¹).symm
  _=0:=by rw [mul_inv_cancel₀ hf,HahnSeries.orderTop_one]
lemma Zax {f:Zao} (h:f.orderTop=0) (j:ℕ):(f^j).orderTop=0:=by
 induction j with
 | zero=> rw [pow_zero,HahnSeries.orderTop_one]
 | succ j ih=> rw [pow_succ,HahnSeries.orderTop_mul,ih,h,zero_add]
lemma Zay {ι:Type} (S:Finset ι) (f:ι→ Zao) (a:WithTop ℤ)
  (h:∀ i∈ S,a≤ (f i).orderTop):a≤ (∑ i∈ S,f i).orderTop:=by
 induction S using Finset.induction_on with
 | empty=> simp
 | @insert i S hi ih=>
  rw [Finset.sum_insert hi]
  refine le_trans (le_min (h i (Finset.mem_insert_self _ _)) (ih ?_))
   HahnSeries.min_orderTop_le_orderTop_add
  exact fun t ht=> h t (Finset.mem_insert_of_mem ht)
def qRat (s:ℕ) (e:ℚ):Zao:=HahnSeries.single ⌊(s:ℚ)*e⌋ 1
def Zaz {R:Type} [CommRing R] (factor:ℕ→ PowerSeries R):PowerSeries R:=
 PowerSeries.mk fun N=> PowerSeries.coeff N (∏ j∈ Finset.range (N+1),factor j)
def ZaA (s a step M:ℕ):PowerSeries ℚ:=
 ∏ j∈ Finset.range M,(1-(PowerSeries.X:PowerSeries ℚ)^(s*(a+step*j)))
def ZaB (s a step:ℕ):PowerSeries ℚ:=
 Zaz (fun j=> 1-PowerSeries.X^(s*(a+step*j)))
def ZaC (s a step:ℕ):Zao:=
 (ZaB s a step:PowerSeries ℚ)
lemma ZaD {n k:ℕ} (h:n < k) (f:PowerSeries ℚ):
  PowerSeries.coeff n (f*(1-PowerSeries.X^k))=PowerSeries.coeff n f:=by
 rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_neg (not_le.mpr h),sub_zero]
lemma ZaE {s a step n M:ℕ} (hs:0 < s) (hstep:0 < step)
  (hM:n+1≤ M):
  PowerSeries.coeff n (ZaA s a step M)=PowerSeries.coeff n (ZaB s a step):=by
 induction M with
 | zero=> omega
 | succ M ih=>
  by_cases h:n+1≤ M
  ·have hh:n < s*(a+step*M):=by
    have h₁:=Nat.le_mul_of_pos_left M hstep
    have h₂:=Nat.le_mul_of_pos_left (a+step*M) hs
    omega
   rw [show ZaA s a step (M+1)=ZaA s a step M*
     (1-PowerSeries.X^(s*(a+step*M))) from Finset.prod_range_succ _ _,
    ZaD hh,ih h]
  ·have h':M=n:=by omega
   subst M
   simp only [ZaB,Zaz,PowerSeries.coeff_mk,ZaA]
lemma ZaF {s a step:ℕ} (hs:0 < s) (hstep:0 < step):
  ZaB s a step=(1-PowerSeries.X^(s*a))*ZaB s (a+step) step:=by
 have hsplit (M:ℕ):ZaA s a step (M+1)=
   (1-PowerSeries.X^(s*a))*ZaA s (a+step) step M:=by
  unfold ZaA
  rw [Finset.prod_range_succ',mul_comm]
  simp [Nat.mul_add,Nat.add_assoc,Nat.add_comm]
 apply PowerSeries.ext
 intro n
 rw [← ZaE (M:=n+1+1) hs hstep (by omega),hsplit,
  PowerSeries.coeff_mul,PowerSeries.coeff_mul]
 refine Finset.sum_congr rfl fun ij hij=> ?_
 have h:ij.2≤ n:=by have:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
 rw [ZaE hs hstep (by omega:ij.2+1≤ n+1)]
lemma ZaG {s a step:ℕ} (hs:0 < s) (hstep:0 < step):
  ZaC s a step=(1-qInt s a)*ZaC s (a+step) step:=by
 let φ:=HahnSeries.ofPowerSeries ℤ ℚ
 change φ (ZaB s a step)=_
 rw [ZaF hs hstep,map_mul,map_sub,map_one]
 have h:φ (PowerSeries.X^(s*a))=qInt s a:=by
  dsimp only [φ]
  rw [HahnSeries.ofPowerSeries_X_pow,qInt,Nat.cast_mul]
 rw [h]
 rfl
lemma ZaH {s a step:ℕ} (hs:0 < s) (ha:0 < a):ZaC s a step≠ 0:=by
 intro hz
 have hz₀:=congrArg (fun f:Zao=> f.coeff 0) hz
 change (HahnSeries.ofPowerSeries ℤ ℚ (ZaB s a step)).coeff (↑(0:ℕ):ℤ)=_ at hz₀
 rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.coeff_zero] at hz₀
 have hp:s*a≠ 0:=mul_ne_zero (Nat.ne_of_gt hs) (Nat.ne_of_gt ha)
 simp [ZaB,Zaz,Finset.range_one,hp,Ne.symm hp] at hz₀
def ZaI (s a step:ℕ):Zao:=
 ZaC s a step*ZaC s (step-a) step
def ZaJ (s:ℕ) (count:ℕ→ ℕ):Zao:=
 ((PowerSeries.mk fun m=> if s∣ m then (count (m/s):ℚ) else 0):PowerSeries ℚ)
def ZaK (n m:ℕ):Finset (Fin n→ Fin m):=
 Finset.univ.filter StrictMono
lemma ZaL {n m:ℕ} {α:Type*} [AddCommMonoid α]
  (F:(Fin n→ Fin m)→ α) (hzero:∀ f:Fin n→ Fin m,¬ Function.Injective f→ F f=0):
  ∑ f:Fin n→ Fin m,F f=
   ∑ c∈ ZaK n m,∑ τ:Equiv.Perm (Fin n),F (c ∘ τ):=by
 have h1:∑ f:Fin n→ Fin m,F f=
   ∑ f∈ Finset.univ.filter Function.Injective,F f:=by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf:Function.Injective f
  ·simp [hf]
  ·simp [hf,hzero f hf]
 rw [h1,← Finset.sum_product']
 symm
 apply Finset.sum_bij (fun (p:(Fin n→ Fin m) × Equiv.Perm (Fin n)) _=> p.1 ∘ p.2)
 ·intro ⟨c,τ⟩ hp
  rw [Finset.mem_product,ZaK,Finset.mem_filter] at hp
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _,hp.1.2.injective.comp τ.injective⟩
 ·intro ⟨c₁,τ₁⟩ h1 ⟨c₂,τ₂⟩ h2 heq
  rw [Finset.mem_product,ZaK,Finset.mem_filter] at h1 h2
  dsimp only at h1 h2 heq
  have hrange:Set.range c₁=Set.range c₂:=by
   have hr:Set.range (c₁ ∘ τ₁)=Set.range (c₂ ∘ τ₂):=congrArg Set.range heq
   rwa [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,
    Set.range_comp,Equiv.range_eq_univ,Set.image_univ] at hr
  have hc_eq:c₁=c₂:=by
   have haux:∀ k:ℕ,∀ i:Fin n,i.val=k→ c₁ i=c₂ i:=by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih=>
     intro i hik
     by_contra hne
     rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have hmem:c₁ i∈ Set.range c₂:=by rw [← hrange]; exact ⟨i,rfl⟩
      rcases hmem with ⟨j,hj⟩
      have hji:j < i:=by
       by_contra hge
       have hle:i≤ j:=le_of_not_gt hge
       have:=h2.1.2.monotone hle
       rw [hj] at this
       exact not_lt_of_ge this hlt
      have heqj:=ih j.val (by show j.val < k; have:j.val < i.val:=hji; omega) j rfl
      rw [← heqj] at hj
      exact ne_of_lt hji (h1.1.2.injective hj)
     ·have hmem:c₂ i∈ Set.range c₁:=by rw [hrange]; exact ⟨i,rfl⟩
      rcases hmem with ⟨j,hj⟩
      have hji:j < i:=by
       by_contra hge
       have hle:i≤ j:=le_of_not_gt hge
       have:=h1.1.2.monotone hle
       rw [hj] at this
       exact not_lt_of_ge this hgt
      have heqj:=ih j.val (by show j.val < k; have:j.val < i.val:=hji; omega) j rfl
      rw [heqj] at hj
      exact ne_of_lt hji (h2.1.2.injective hj)
   ext i
   exact congrArg Fin.val (haux i.val i rfl)
  subst hc_eq
  have hτ_eq:τ₁=τ₂:=by
   ext i
   exact congrArg Fin.val (h1.1.2.injective (congrFun heq i))
  subst hτ_eq
  rfl
 ·intro f hf
  rw [Finset.mem_filter] at hf
  have hcard:(Finset.univ.image f).card=n:=by
   rw [Finset.card_image_of_injective _ hf.2,Finset.card_fin]
  let e:=(Finset.univ.image f).orderEmbOfFin hcard
  let c:Fin n→ Fin m:=fun i=> e i
  have hc:StrictMono c:=e.strictMono
  have hmem_img:∀ i:Fin n,∃ j:Fin n,c j=f i:=by
   intro i
   have hfi:f i∈ Set.range e:=by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
   exact hfi
  let τ_fun:Fin n→ Fin n:=fun i=> Classical.choose (hmem_img i)
  have hτ_spec:∀ i:Fin n,c (τ_fun i)=f i:=fun i=> Classical.choose_spec (hmem_img i)
  have hτ_inj:Function.Injective τ_fun:=by
   intro i j hij
   apply hf.2
   rw [← hτ_spec i,← hτ_spec j,hij]
  let τ:Equiv.Perm (Fin n):=Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨(c,τ),?_,?_⟩
  ·rw [Finset.mem_product,ZaK,Finset.mem_filter]
   exact ⟨⟨Finset.mem_univ _,hc⟩,Finset.mem_univ _⟩
  ·ext i
   exact congrArg Fin.val (hτ_spec i)
 ·intro _ _
  rfl
lemma ZaM {n m:ℕ} {S:Type*} [CommRing S]
  (A:Matrix (Fin n) (Fin m) S) (B:Matrix (Fin m) (Fin n) S):
  (A*B).det=∑ c∈ ZaK n m,(A.submatrix id c).det*(B.submatrix c id).det:=by
 rw [Matrix.det_apply]
 have h1:
   ∑ σ:Equiv.Perm (Fin n),Equiv.Perm.sign σ • ∏ i:Fin n,(A*B) (σ i) i=
   ∑ f:Fin n→ Fin m,(∏ i:Fin n,B (f i) i)*(A.submatrix id f).det:=by
  simp_rw [Matrix.mul_apply,Fintype.prod_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [Finset.prod_mul_distrib]
  have hpull:
    ∑ σ:Equiv.Perm (Fin n),
     Equiv.Perm.sign σ • ((∏ i:Fin n,A (σ i) (f i))*(∏ i:Fin n,B (f i) i))=
    (∏ i:Fin n,B (f i) i)*(A.submatrix id f).det:=by
   rw [Matrix.det_apply,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro σ _
   simp only [Matrix.submatrix_apply,id_eq,Units.smul_def,zsmul_eq_mul]
   ring
  exact hpull
 rw [h1]
 rw [ZaL (fun f=> (∏ i:Fin n,B (f i) i)*(A.submatrix id f).det)]
 ·apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.det_apply (M:=B.submatrix c id),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hsub:A.submatrix id (c ∘ τ)=(A.submatrix id c).submatrix id τ:=rfl
  rw [hsub,Matrix.det_permute']
  simp only [Function.comp_apply,Matrix.submatrix_apply,id_eq,Units.smul_def,zsmul_eq_mul]
  ring
 ·intro f hnot
  have hex:∃ i j:Fin n,i≠ j∧ f i=f j:=by
   by_contra hno
   apply hnot
   intro i j hij
   by_contra hne
   exact hno ⟨i,j,hne,hij⟩
  rcases hex with ⟨i,j,hne,hfij⟩
  have hdet0:(A.submatrix id f).det=0:=by
   apply Matrix.det_zero_of_column_eq hne
   intro r
   simp [hfij]
  rw [hdet0,mul_zero]
abbrev State (H d:ℕ):={h:Fin d→ Fin (H+1)//Antitone h}
abbrev ZaN (H N:ℕ):={f:Fin H→ Fin N//StrictMono f}
lemma ZaO {ι:Type*} {m:ℕ} {p:(ι→ Fin m)→ Prop} {a b:Subtype p}
  (h:∀ i,(a.val i).val=(b.val i).val):a=b:=
 Subtype.ext (funext fun i=> Fin.ext (h i))
def ZaP {H d:ℕ} (h:State H d) (r:ℕ):ℕ:=
 if hr:r < d then (h.1 ⟨r,hr⟩).val else 0
lemma ZaQ {H d:ℕ} (h:State H d) (r:Fin d):ZaP h r.val=(h.val r).val:=by
 simp only [ZaP,dif_pos r.isLt]
lemma ZaR {H d:ℕ} (h:State H d) {r:ℕ} (hr:d≤ r):ZaP h r=0:=
 dif_neg (not_lt_of_ge hr)
lemma ZaS {H d:ℕ} (h:State H d) (r:ℕ):ZaP h r≤ H:=by
 by_cases hr:r < d
 ·exact (dif_pos hr:ZaP h r=_).trans_le (Nat.le_of_lt_succ (h.val ⟨r,hr⟩).isLt)
 ·rw [ZaR h (le_of_not_gt hr)]
  exact Nat.zero_le _
lemma ZaT {H d:ℕ} (h:State H d):Antitone (ZaP h):=by
 intro a b hab
 by_cases hb:b < d
 ·have ha:a < d:=hab.trans_lt hb
  simp only [ZaP,dif_pos ha,dif_pos hb]
  exact h.prop (show (⟨a,ha⟩:Fin d)≤ ⟨b,hb⟩ from hab)
 ·rw [ZaR h (le_of_not_gt hb)]
  exact Nat.zero_le _
def ZaU {H d:ℕ} (h:State H d) (i:Fin H):ℕ:=
 (Finset.univ.filter fun j:Fin d=> i.val < (h.1 j).val).card
lemma ZaV {H d:ℕ} (h:State H d) (i:Fin H):ZaU h i≤ d:=by
 simpa [ZaU] using (Finset.card_filter_le Finset.univ (fun j:Fin d=> i.val < (h.1 j).val))
lemma ZaW {H d:ℕ} (h:State H d):Antitone (ZaU h):=by
 intro i j hij
 apply Finset.card_le_card
 intro r hr
 have hm:=(Finset.mem_filter.mp hr).2
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt hij hm⟩
lemma ZaX {d:ℕ} (P:Fin d→ Prop) [DecidablePred P]
  (down:∀ i j,i≤ j→ P j→ P i) (r:Fin d):
  r.val < (Finset.univ.filter P).card↔ P r:=by
 by_cases hr:P r
 ·have hsub:Finset.Iic r ⊆ Finset.univ.filter P:=by
   intro j hj
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,down j r (Finset.mem_Iic.mp hj) hr⟩
  have hcard:=Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  exact iff_of_true (by omega) hr
 ·have hsub:Finset.univ.filter P ⊆ Finset.Iio r:=by
   intro j hj
   exact Finset.mem_Iio.mpr (lt_of_not_ge fun h=> hr (down r j h (Finset.mem_filter.mp hj).2))
  have hcard:=Finset.card_le_card hsub
  rw [Fin.card_Iio] at hcard
  exact iff_of_false (by omega) hr
lemma ZaY {a b d:ℕ} (ha:a≤ d) (hb:b≤ d)
  (h:∀ r:Fin d,r.val < a↔ r.val < b):a=b:=by
 by_contra hab
 rcases lt_or_gt_of_ne hab with hab | hab
 ·exact (Nat.lt_irrefl a) ((h ⟨a,by omega⟩).mpr hab)
 ·exact (Nat.lt_irrefl b) ((h ⟨b,by omega⟩).mp hab)
lemma ZaZ {H d:ℕ} (h:State H d) (i:Fin H) (j:Fin d):
  j.val < ZaU h i↔ i.val < (h.1 j).val:=
 ZaX (fun r=> i.val < (h.1 r).val)
  (fun _ _ hij hlt=> lt_of_lt_of_le hlt (h.2 hij)) j
def Zba {H d:ℕ} (h:State H d):ZaN H (H+d):=
 ⟨fun i=> ⟨ZaU h i.rev+i.val,by have:=ZaV h i.rev; omega⟩,
  fun i j hij=> by
   have hrev:j.rev≤ i.rev:=Fin.rev_le_rev.mpr hij.le
   have hconj:=ZaW h hrev
   change ZaU h i.rev+i.val < ZaU h j.rev+j.val
   exact Nat.add_lt_add_of_le_of_lt hconj hij⟩
lemma Zbb {H d:ℕ} (f:ZaN H (H+d)):
  Monotone (fun i=> (f.1 i).val-i.val):=by
 cases H with
 | zero=> intro i; exact Fin.elim0 i
 | succ H=>
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have h:=f.2 (Fin.castSucc_lt_succ (i:=i))
  change (f.1 i.castSucc).val < (f.1 i.succ).val at h
  change (f.1 i.castSucc).val-i.val≤ (f.1 i.succ).val-(i.val+1)
  omega
lemma Zbc {H d:ℕ} (f:ZaN H (H+d)) (i:Fin H):
  i.val≤ (f.1 i).val:=by
 have hs:(Finset.Iio i).image f.1 ⊆ Finset.Iio (f.1 i):=by
  intro j hj
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hj
  exact Finset.mem_Iio.mpr (f.2 (Finset.mem_Iio.mp hl))
 have hc:=Finset.card_le_card hs
 rwa [Finset.card_image_of_injective _ f.2.injective,Fin.card_Iio,Fin.card_Iio] at hc
lemma Zbd {H d:ℕ} (f:ZaN H (H+d)) (i:Fin H):
  (f.1 i).val-i.val≤ d:=by
 let last:Fin H:=⟨H-1,by have:=i.isLt; omega⟩
 have hil:i≤ last:=by change i.val≤ H-1; have:=i.isLt; omega
 have hmono:=Zbb f hil
 have hf:=(f.1 last).isLt
 change (f.1 i).val-i.val≤ (f.1 last).val-(H-1) at hmono
 have hi:=i.isLt
 omega
lemma Zbe {H d:ℕ}:
  Function.Bijective (@Zba H d):=by
 constructor
 ·intro h g he
  have hparts (i:Fin H):ZaU h i=ZaU g i:=by
   have hh:=congrArg (fun I:ZaN H (H+d)=> (I.1 i.rev).val) he
   simp only [Zba,Fin.rev_rev] at hh
   omega
  apply ZaO
  intro j
  apply ZaY (d:=H) (by have:=(h.1 j).isLt; omega)
   (by have:=(g.1 j).isLt; omega)
  intro i
  rw [← ZaZ,← ZaZ,hparts]
 ·intro f
  let a (i:Fin H):=(f.1 i.rev).val-i.rev.val
  have ha:Antitone a:=fun _ _ h=> Zbb f (Fin.rev_le_rev.mpr h)
  let g (j:Fin d):=(Finset.univ.filter fun i:Fin H=> j.val < a i).card
  have hmax (j:Fin d):g j≤ H:=by simpa [g] using
   (Finset.card_filter_le Finset.univ (fun i:Fin H=> j.val < a i))
  let h:State H d:=⟨fun j=> ⟨g j,by have:=hmax j; omega⟩,fun j l hjl=> by
   change g l≤ g j
   apply Finset.card_le_card
   intro i hi
   have hh:=(Finset.mem_filter.mp hi).2
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt hjl hh⟩⟩
  have hparts (i:Fin H):ZaU h i=a i:=by
   apply ZaY (ZaV h i) (Zbd f i.rev)
   intro j
   rw [ZaZ]
   exact ZaX (fun l=> j.val < a l) (fun _ _ hij hlt=> lt_of_lt_of_le hlt (ha hij)) i
  refine ⟨h,Subtype.ext (funext fun i=> Fin.ext ?_)⟩
  change ZaU h i.rev+i.val=(f.1 i).val
  rw [hparts]
  simp only [a,Fin.rev_rev,Nat.sub_add_cancel (Zbc f i)]
def Zbf {H d:ℕ} (I:ZaN H (H+d)):Finset (Fin (H+d)):=
 Finset.univ \ Finset.univ.image I.1
def Zbg {H d:ℕ} (I:ZaN H (H+d)):Fin d ↪o Fin (H+d):=
 (Zbf I).orderEmbOfFin (by
  rw [Zbf,Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_image_of_injective _ I.2.injective,Finset.card_univ,Finset.card_univ,
   Fintype.card_fin,Fintype.card_fin]
  omega)
def Zbh {H d:ℕ} (h g:State H d):Prop:=
 ∀ r:Fin d,ZaP h (r.val+1)≤ ZaP g r.val
def Zbi {H d:ℕ} (h g:State H d) (r:Fin d):ℕ:=
 ZaP g r.val-max (ZaP h (r.val+1)) (ZaP g (r.val+1))
def Zbj {H d:ℕ} (h g:State H d):ℕ:=
 H-max (ZaP h 0) (ZaP g 0)
def Zbk {H d:ℕ} (s:ℕ) (y:Zao):Matrix (State H d) (State H d) Zao:=
 fun h g=> if Zbh h g then
  y^(∑ r,Zbi h g r)*qInt s (∑ r:Fin d,(r.val+1)*Zbi h g r)*
   (∑ z∈ Finset.range (Zbj h g+1),y^z)
 else 0
def Zbl {H d:ℕ} (h:State H d) (f:ℕ→ ℕ) (r:ℕ):ℕ:=
 (Finset.Icc r d).sup fun i=> ZaP h i+∑ j∈ Finset.Icc r i,f j
lemma Zbm {H d:ℕ} (h:State H d) (f:ℕ→ ℕ):
  Zbl h f (d+1)=0:=by
 simp [Zbl,Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self d)]
lemma Zbn {H d:ℕ} (h:State H d) (f:ℕ→ ℕ) {r:ℕ} (hr:r≤ d):
  Zbl h f r=f r+max (ZaP h r) (Zbl h f (r+1)):=by
 have hsplit (i:ℕ) (hi:r≤ i):
   (∑ j∈ Finset.Icc r i,f j)=f r+∑ j∈ Finset.Icc (r+1) i,f j:=by
  have he:Finset.Icc r i=insert r (Finset.Icc (r+1) i):=by
   ext j
   simp only [Finset.mem_Icc,Finset.mem_insert]
   omega
  rw [he,Finset.sum_insert (by simp)]
 have hs:ZaP h r+f r≤ Zbl h f r:=by
  have ht:=Finset.le_sup (f:=fun i=> ZaP h i+∑ j∈ Finset.Icc r i,f j)
   (Finset.mem_Icc.mpr ⟨le_rfl,hr⟩)
  simpa only [Zbl,Finset.Icc_self,Finset.sum_singleton] using ht
 have ht:Zbl h f (r+1)≤ Zbl h f r-f r:=by
  apply Finset.sup_le
  intro i hi
  have hik:=Finset.mem_Icc.mp hi
  have hb:=Finset.le_sup (f:=fun i=> ZaP h i+∑ j∈ Finset.Icc r i,f j)
   (Finset.mem_Icc.mpr ⟨(Nat.le_succ r).trans hik.1,hik.2⟩)
  change _≤ Zbl h f r at hb
  rw [hsplit i ((Nat.le_succ r).trans hik.1)] at hb
  omega
 apply le_antisymm
 ·apply Finset.sup_le
  intro i hi
  have hik:=Finset.mem_Icc.mp hi
  rw [hsplit i hik.1]
  by_cases heq:i=r
  ·subst i
   rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self r),Finset.sum_empty,add_zero,add_comm]
   exact Nat.add_le_add_left (le_max_left _ _) _
  ·have hmem:i∈ Finset.Icc (r+1) d:=Finset.mem_Icc.mpr ⟨by omega,hik.2⟩
   have hb:ZaP h i+(∑ j∈ Finset.Icc (r+1) i,f j)≤ Zbl h f (r+1):=
    Finset.le_sup (f:=fun i=> ZaP h i+∑ j∈ Finset.Icc (r+1) i,f j) hmem
   have hm:=le_max_right (ZaP h r) (Zbl h f (r+1))
   omega
 ·rw [← max_add_add_left]
  exact max_le (by omega) (by omega)
lemma Zbo {H d:ℕ} (h g:State H d)
  (f:ℕ→ ℕ) (_hf:∀ r,d < r→ f r=0):
  (Zbh h g∧ (∀ r:Fin d,f (r.val+1)=Zbi h g r)∧
   f 0≤ Zbj h g)↔
  (∀ r≤ d,ZaP h r+(∑ i∈ Finset.range (r+1),f i)≤ H)∧
   ∀ r:Fin d,ZaP g r.val=
    (Finset.Icc (r.val+1) d).sup fun i=>
     ZaP h i+∑ j∈ Finset.Icc (r.val+1) i,f j:=by
 have hbase:ZaP g d=Zbl h f (d+1):=by
  rw [ZaR g le_rfl,Zbm]
 have hmax (r:ℕ):max (ZaP h r) (ZaP g r)≤ H:=
  max_le (ZaS h r) (ZaS g r)
 have hz:Zbl h f 0=f 0+max (ZaP h 0) (Zbl h f 1):=
  Zbn h f (Nat.zero_le d)
 constructor
 ·rintro ⟨hv,hfreq,hcap⟩
  have hg (r:ℕ) (hr:r≤ d):ZaP g r=Zbl h f (r+1):=by
   induction hr using Nat.decreasingInduction with
   | self=> exact hbase
   | of_succ r hr ih=>
    let i:Fin d:=⟨r,hr⟩
    have hk:ZaP h (r+1)≤ ZaP g r:=hv i
    have hs:f (r+1)=ZaP g r-max (ZaP h (r+1)) (ZaP g (r+1)):=
     hfreq i
    have hm:max (ZaP h (r+1)) (ZaP g (r+1))≤ ZaP g r:=
     max_le hk (ZaT g (Nat.le_succ r))
    rw [Zbn h f hr,← ih,hs,Nat.sub_add_cancel hm]
  have hb:Zbl h f 0≤ H:=by
   rw [hz,← hg 0 (Nat.zero_le d)]
   have hh:=hmax 0
   change f 0≤ H-max (ZaP h 0) (ZaP g 0) at hcap
   omega
  refine ⟨fun r hr=> ?_,fun r=> hg r.val (Nat.le_of_lt r.isLt)⟩
  have hsup:ZaP h r+(∑ i∈ Finset.Icc 0 r,f i)≤ Zbl h f 0:=
   Finset.le_sup (f:=fun i=> ZaP h i+∑ j∈ Finset.Icc 0 i,f j)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le r,hr⟩)
  simpa only [Nat.range_succ_eq_Icc_zero] using hsup.trans hb
 ·rintro ⟨hcap,hfreq⟩
  have hg (r:ℕ) (hr:r≤ d):ZaP g r=Zbl h f (r+1):=by
   rcases hr.eq_or_lt with rfl | hr
   ·exact hbase
   ·exact hfreq ⟨r,hr⟩
  have hh (r:Fin d):ZaP g r.val=f (r.val+1)+
    max (ZaP h (r.val+1)) (ZaP g (r.val+1)):=by
   rw [hg r.val (Nat.le_of_lt r.isLt),Zbn h f (Nat.succ_le_of_lt r.isLt),
    ← hg (r.val+1) (Nat.succ_le_of_lt r.isLt)]
  refine ⟨fun r=> ?_,fun r=> ?_,?_⟩
  ·rw [hh r]
   exact (le_max_left _ _).trans (Nat.le_add_left _ _)
  ·rw [Zbi,hh r,Nat.add_sub_cancel_right]
  ·have hb:Zbl h f 0≤ H:=by
    apply Finset.sup_le
    intro r hr
    simpa only [Nat.range_succ_eq_Icc_zero] using hcap r (Finset.mem_Icc.mp hr).2
   rw [hz,← hg 0 (Nat.zero_le d)] at hb
   exact Nat.le_sub_of_add_le hb
def Zbp {H d:ℕ} (h:State H d):State H d:=
 ⟨fun i=> ⟨ZaP h (i.val+1),Nat.lt_succ_of_le (ZaS h _)⟩,
  fun _ _ hle=> ZaT h (Nat.succ_le_succ hle)⟩
lemma Zbq {H d:ℕ} (h:State H d) (i:ℕ):
  ZaP (Zbp h) i=ZaP h (i+1):=by
 by_cases hi:i < d
 ·exact ZaQ _ ⟨i,hi⟩
 ·rw [ZaR _ (by omega),ZaR _ (by omega)]
lemma Zbr {H d:ℕ} {h g:State H d}
  (hf:(∑ r,Zbi h g r)=0) (r:Fin d):Zbi h g r=0:=by
 have hle:Zbi h g r≤ ∑ t,Zbi h g t:=
  Finset.single_le_sum (fun (t:Fin d) _=> Nat.zero_le (Zbi h g t)) (Finset.mem_univ r)
 exact Nat.eq_zero_of_le_zero (hf ▸ hle)
lemma Zbs {H d:ℕ} (h g:State H d):
  (Zbh h g∧ (∑ r,Zbi h g r)=0)↔ g=Zbp h:=by
 constructor
 ·intro ⟨hv,hf⟩
  have hi:=((Zbo h g (fun _=> 0) (by simp)).mp
   ⟨hv,fun r=> (Zbr hf r).symm,Nat.zero_le _⟩).2
  apply ZaO
  intro r
  rw [← ZaQ g r,← ZaQ (Zbp h) r,Zbq,hi]
  simp only [Finset.sum_const_zero,add_zero]
  refine le_antisymm (Finset.sup_le fun j hj=> ZaT h (Finset.mem_Icc.mp hj).1) ?_
  exact Finset.le_sup (Finset.mem_Icc.mpr ⟨le_rfl,Nat.succ_le_of_lt r.isLt⟩)
 ·rintro rfl
  refine ⟨fun r=> ?_,Finset.sum_eq_zero fun r _=> ?_⟩
  ·rw [Zbq]
  ·rw [Zbi,Zbq,Zbq,
    max_eq_left (ZaT h (Nat.le_succ _)),Nat.sub_self]
section
variable [Yp:Phase]
def Zbt (s a:ℕ):ℤ:=(s:ℤ)*(2*(a:ℤ)+(2-Yp.bit.val))
lemma Zbu (s:ℕ):Monotone (Zbt s):=by
 intro a b hab
 have hab':(a:ℤ)≤ b:=by exact_mod_cast hab
 exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
lemma Zbv {H d s:ℕ} (a:ℤ) (h g:State H d):
  Zbk s (qInt s (2*a+(2-Yp.bit.val))) h g=if Zbh h g then
   ∑ z∈ Finset.range (Zbj h g+1),
    qInt s ((2*a+(2-Yp.bit.val))*((∑ r,Zbi h g r)+z:ℕ)+
     (∑ r:Fin d,(r.val+1)*Zbi h g r:ℕ))
   else 0:=by
 rw [Zbk]
 split_ifs
 ·rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Zat,Zat,← Zaq,← Zaq]
  congr 1
  push_cast <;> ring
 ·rfl
lemma Zbw {H d s:ℕ} (a:ℕ) (h g:State H d):
  Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g=if Zbh h g then
   ∑ z∈ Finset.range (Zbj h g+1),
    qInt s ((2*(a:ℤ)+(2-Yp.bit.val))*((∑ r,Zbi h g r)+z:ℕ)+
     (∑ r:Fin d,(r.val+1)*Zbi h g r:ℕ))
   else 0:=
 Zbv a h g
lemma Zbx {H d s:ℕ} (a:ℕ) (h g:State H d):
  0≤ (Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g).orderTop:=by
 rw [Zbw]
 split_ifs
 ·apply Zay
  intro z _
  rw [Zar,← WithTop.coe_zero,WithTop.coe_le_coe]
  have hα:(0:ℤ)≤ 2-Yp.bit.val:=by omega
  positivity
 ·simp
lemma Zby {s a u v:ℕ} (hu:0 < u):
  ((Zbt s a:ℤ):WithTop ℤ)≤
   (qInt s ((2*(a:ℤ)+(2-Yp.bit.val))*u+v)).orderTop:=by
 rw [Zbt,Zar,WithTop.coe_le_coe]
 have h:(1:ℤ)≤ u:=by exact_mod_cast hu
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have hb:(0:ℤ)≤ 2*(a:ℤ)+(2-Yp.bit.val):=by omega
 have hw:(0:ℤ)≤ v:=Int.natCast_nonneg _
 calc
  _=(2*(a:ℤ)+(2-Yp.bit.val))*1:=(mul_one _).symm
  _≤ (2*(a:ℤ)+(2-Yp.bit.val))*u:=mul_le_mul_of_nonneg_left h hb
  _≤ _:=le_add_of_nonneg_right hw
lemma Zbz {H d s:ℕ} (a:ℕ) (h g:State H d):
  ((Zbt s a:ℤ):WithTop ℤ)≤
   (Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g-if g=Zbp h then 1 else 0).orderTop:=by
 rw [Zbw]
 by_cases hv:Zbh h g
 ·rw [if_pos hv]
  by_cases hf:(∑ r,Zbi h g r)=0
  ·have hz:(∑ r:Fin d,(r.val+1)*Zbi h g r)=0:=
    Finset.sum_eq_zero fun r _=> by rw [Zbr hf r,mul_zero]
   rw [if_pos ((Zbs h g).mp ⟨hv,hf⟩),Finset.sum_range_succ']
   have h0:(qInt s ((2*(a:ℤ)+(2-Yp.bit.val))*((∑ r,Zbi h g r)+0:ℕ)+
     (∑ r:Fin d,(r.val+1)*Zbi h g r:ℕ)))=1:=by simp [hf,hz,Zap]
   rw [h0,add_sub_cancel_right]
   apply Zay
   intro z _
   exact Zby (by omega:0 < (∑ r,Zbi h g r)+(z+1))
  ·have hg:g≠ Zbp h:=fun heq=> hf ((Zbs h g).mpr heq).2
   rw [if_neg hg,sub_zero]
   apply Zay
   intro z _
   exact Zby (by omega:0 < (∑ r,Zbi h g r)+z)
 ·have hg:g≠ Zbp h:=fun heq=> hv ((Zbs h g).mpr heq).1
  simp [hv,hg]
lemma ZbA {H d s:ℕ} (a:ℕ) (h:State H d):
  ((Zbt s a:ℤ):WithTop ℤ)≤
   ((∑ g,Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g)-1).orderTop:=by
 have hsum:(∑ g:State H d,if g=Zbp h then (1:Zao) else 0)=1:=by simp
 rw [← hsum,← Finset.sum_sub_distrib]
 exact Zay _ _ _ (fun g _=> Zbz a h g)
lemma ZbB {ι:Type} [Fintype ι] (T v w:ι→ Zao) (B:WithTop ℤ)
  (hT:∀ i,0≤ (T i).orderTop) (hv:∀ i,B≤ (v i-w i).orderTop):
  B≤ ((∑ i,T i*v i) - ∑ i,T i*w i).orderTop:=by
 rw [← Finset.sum_sub_distrib]
 apply Zay
 intro i _
 rw [← mul_sub,HahnSeries.orderTop_mul]
 simpa only [zero_add] using add_le_add (hT i) (hv i)
def ZbC {H d:ℕ} (s:ℕ) (a:ℕ):ℕ→ State H d→ Zao
 | 0=> fun _=> 1
 | l+1=> fun h=>
   ∑ g,Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g*ZbC s (a+1) l g
lemma ZbD {H d:ℕ} (s a l:ℕ) (h:State H d):
  ((Zbt s a:ℤ):WithTop ℤ)≤ (ZbC s a l h-1).orderTop:=by
 induction l generalizing a h with
 | zero=> simp [ZbC]
 | succ l ih=>
  let T (g:State H d):=Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g
  let B:WithTop ℤ:=(Zbt s a:ℤ)
  let v:=ZbC (H:=H) (d:=d) s (a+1) l
  have h₁:B≤ ((∑ g,T g*v g) - ∑ g,T g*1).orderTop:=
   ZbB T v (fun _=> 1) B (Zbx a h)
    (fun g=> le_trans (WithTop.coe_le_coe.mpr (Zbu s a.le_succ)) (ih (a+1) g))
  have h₂:B≤ ((∑ g,T g)-1).orderTop:=ZbA a h
  change B≤ ((∑ g,T g*v g)-1).orderTop
  rw [show ((∑ g,T g*v g)-1)=
    ((∑ g,T g*v g) - ∑ g,T g*1)+((∑ g,T g)-1) by simp only [mul_one]; ring]
  exact (le_min h₁ h₂).trans HahnSeries.min_orderTop_le_orderTop_add
lemma ZbE {H d:ℕ} (s a l m:ℕ) (h:State H d):
  ((Zbt s (a+l):ℤ):WithTop ℤ)≤
   (ZbC s a (l+m) h-ZbC s a l h).orderTop:=by
 induction l generalizing a h with
 | zero=> simpa only [Nat.zero_add,Nat.add_zero,ZbC] using ZbD s a m h
 | succ l ih=>
  rw [show l+1+m=(l+m)+1 by omega,ZbC,ZbC,show a+(l+1)=a+1+l by omega]
  exact ZbB _ _ _ _ (Zbx a h) (ih (a+1))
lemma ZbF {H d:ℕ} (s a l:ℕ) (h:State H d) {j:ℤ} (hj:j < 0):
  (ZbC s a l h).coeff j=0:=by
 have hbound:0≤ Zbt s a:=by unfold Zbt; apply mul_nonneg (by positivity); omega
 have hv:=HahnSeries.coeff_eq_zero_of_lt_orderTop
  ((WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hj hbound)).trans_le (ZbD s a l h))
 have h₁:(1:Zao).coeff j=0:=by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [HahnSeries.orderTop_one,← WithTop.coe_zero,WithTop.coe_lt_coe]
  exact hj
 simpa only [HahnSeries.coeff_sub,h₁,sub_zero] using hv
def tail {H d:ℕ} (s a:ℕ) (h:State H d):Zao:=
 ((PowerSeries.mk fun N=> (ZbC s a (N+1) h).coeff N):PowerSeries ℚ)
lemma ZbG {H d:ℕ} (s a:ℕ) (h:State H d) (N:ℕ):
  (tail s a h).coeff N=(ZbC s a (N+1) h).coeff N:=by
 change (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk _)).coeff (↑N:ℤ)=_
 rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_mk]
lemma ZbH {H d:ℕ} (s a:ℕ) (h:State H d) {j:ℤ} (hj:j < 0):
  (tail s a h).coeff j=0:=by
 change (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk _)).coeff j=0
 rw [HahnSeries.ofPowerSeries_apply]
 apply HahnSeries.embDomain_of_notMem_range
 rintro ⟨N,hN⟩
 change (N:ℤ)=j at hN
 omega
lemma ZbI {s:ℕ} (hs:0 < s) (a N:ℕ):
  (N:ℤ) < Zbt s (a+(N+1)):=by
 have hs':(1:ℤ)≤ s:=by exact_mod_cast hs
 unfold Zbt
 refine (show (N:ℤ) < 2*((a+(N+1):ℕ):ℤ)+(2-Yp.bit.val) by omega).trans_le ?_
 exact le_mul_of_one_le_left (by omega) hs'
lemma ZbJ {H d s:ℕ} (hs:0 < s) (a l:ℕ) (h:State H d):
  ((Zbt s (a+l):ℤ):WithTop ℤ)≤ (tail s a h-ZbC s a l h).orderTop:=by
 apply HahnSeries.le_orderTop_iff_forall.mpr
 intro j hj
 rw [HahnSeries.coeff_sub,sub_eq_zero]
 by_cases hj':0≤ j
 ·lift j to ℕ using hj'
  rw [ZbG]
  by_cases hl:l≤ j+1
  ·let m:=j+1-l
   have hlen:l+m=j+1:=Nat.add_sub_cancel' hl
   have hv:=HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (ZbE s a l m h))
   rwa [hlen,HahnSeries.coeff_sub,sub_eq_zero] at hv
  ·let m:=l-(j+1)
   have hlen:j+1+m=l:=Nat.add_sub_cancel' (by omega)
   have hb:=WithTop.coe_lt_coe.mpr (ZbI hs a j)
   have hv:=HahnSeries.coeff_eq_zero_of_lt_orderTop
    (hb.trans_le (ZbE s a (j+1) m h))
   rw [hlen,HahnSeries.coeff_sub,sub_eq_zero] at hv
   exact hv.symm
 ·rw [ZbH s a h (lt_of_not_ge hj'),ZbF s a l h (lt_of_not_ge hj')]
def ZbK {H d:ℕ} (v:ℕ→ State H d→ Zao):Prop:=
 ∀ N:ℤ,∃ A:ℕ,∀ a≥ A,∀ h,∀ j≤ N,(v a h-1).coeff j=0
lemma ZbL {H d s:ℕ} (v:ℕ→ State H d→ Zao)
  (hv:∀ a h,v a h=∑ g,Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g*v (a+1) g)
  (a l:ℕ) (B:WithTop ℤ) (hend:∀ g,B≤ (v (a+l) g-1).orderTop) (h:State H d):
  B≤ (v a h-ZbC s a l h).orderTop:=by
 induction l generalizing a h with
 | zero=> simpa only [Nat.add_zero,ZbC] using hend h
 | succ l ih=>
  rw [hv a h,ZbC]
  refine ZbB _ _ _ _ (Zbx a h) (fun g=> ih (a+1) ?_ g)
  simpa only [show a+1+l=a+(l+1) by omega] using hend
lemma ZbM {H d s:ℕ} (hs:0 < s) (v:ℕ→ State H d→ Zao)
  (hv:∀ a h,v a h=∑ g,Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g*v (a+1) g)
  (hzero:ZbK v):∀ a h,v a h=tail s a h:=by
 intro a h
 ext j
 obtain ⟨A,hA⟩:=hzero j
 let l:=A+j.toNat+1
 have hend (g:State H d):(((j+1:ℤ)):WithTop ℤ)≤ (v (a+l) g-1).orderTop:=by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro k hk
  have hk':=WithTop.coe_lt_coe.mp hk
  exact hA _ (by dsimp [l]; omega) g k (by omega)
 have h₁:=HahnSeries.coeff_eq_zero_of_lt_orderTop
  ((WithTop.coe_lt_coe.mpr (Int.lt_add_one_iff.mpr (le_refl j))).trans_le
   (ZbL v hv a l _ hend h))
 have hj:j < Zbt s (a+l):=
  (show j≤ (j.toNat:ℤ) by omega).trans_lt ((ZbI hs a j.toNat).trans_le
   (Zbu s (by dsimp [l]; omega:a+(j.toNat+1)≤ a+l)))
 have h₂:=HahnSeries.coeff_eq_zero_of_lt_orderTop
  ((WithTop.coe_lt_coe.mpr hj).trans_le (ZbJ hs a l h))
 rw [HahnSeries.coeff_sub,sub_eq_zero] at h₁ h₂
 exact h₁.trans h₂.symm
end
def newton (s a:ℕ):Polynomial Zao:=
 ∏ j∈ Finset.range a,(1-Polynomial.C (qInt s j)*Polynomial.X)
def ZbN (s:ℕ):ℕ→ Polynomial Zao
 | 0=> 1
 | a+1=> newton s (a+1)-newton s a
def phi {H d:ℕ} (s:ℕ) (g:State H d):Matrix (Fin H) (Fin (H+d)) Zao:=
 fun i j=> ((Polynomial.X^i.val)*ZbN s (ZaU g i.rev)).coeff j.val
def ZbO {H d:ℕ} (s:ℕ):Matrix (State H d) (State H d) Zao:=
 fun h g=> qInt s (-(H:ℤ)*d.choose 2)*(Matrix.submatrix (phi s g) id (Zba h).1).det
def ZbP (s:ℕ) (y:Zao) (r:ℕ):Polynomial Zao:=
 let X:=(Polynomial.X:Polynomial Zao)
 Polynomial.C (qInt s r)*
  (X^(r+1)+(if r=0 then 0 else Polynomial.C y*X^(r-1)) -
   Polynomial.C (1+y)*X^r)
def ZbQ (H d s:ℕ):Polynomial Zao:=Polynomial.X^H*newton s d
def ZbR (H d s:ℕ) (y:Zao) (r:ℕ):Polynomial Zao:=
 let p:=ZbP s y r
 let ZrE:=ZbQ H d s
 p-Polynomial.C (p.coeff (H+d)/ZrE.coeff (H+d))*ZrE
lemma ZbS {s:ℕ} (y:Zao) {r i:ℕ} (hi:r+1 < i):
  (ZbP s y r).coeff i=0:=by
 have h₁:i≠ r+1:=by omega
 have h₂:i≠ r-1:=by omega
 have h₃:i≠ r:=by omega
 rw [ZbP,Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_add]
 split_ifs <;> simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,if_neg h₁,
  if_neg h₂,if_neg h₃,Polynomial.coeff_zero,mul_zero,add_zero,sub_zero]
lemma ZbT (s:ℕ) (y:Zao) (r:ℕ):
  (ZbP s y r).coeff (r+1)=qInt s r:=by
 have h₂:r+1≠ r-1:=by omega
 have h₃:r+1≠ r:=by omega
 rw [ZbP,Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_add]
 split_ifs <;> simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,
  Polynomial.coeff_X_pow,if_neg h₂,if_neg h₃,Polynomial.coeff_zero,mul_zero,
  add_zero,sub_zero,mul_one]
def ZbU (H d s:ℕ) (y:Zao):Matrix (Fin (H+d)) (Fin (H+d)) Zao:=
 fun i r=> (ZbR H d s y r.val).coeff i.val
def ZbV {H d:ℕ} (K:Matrix (Fin (H+d)) (Fin (H+d)) Zao):
  Matrix (State H d) (State H d) Zao:=
 fun h g=> (K.submatrix (Zba h).1 (Zba g).1).det
def gauge {H d:ℕ} (s:ℕ) (y:Zao):Matrix (State H d) (State H d) Zao:=
 (((-1:Zao)^H)*qInt s (-(H.choose 2:ℤ))) • ZbV (ZbU H d s y)
def ZbW {ι:Type} (f:ι→ Zao)
  (hb:Set.IsPWO (⋃ i,(f i).support))
  (hf:∀ e,{i | (f i).coeff e≠ 0}.Finite):Zao:=
 (HahnSeries.SummableFamily.mk f hb hf).hsum
def ZbX (s:ℕ) (a:ℤ) (l:ℕ):Zao:=
 ∏ j∈ Finset.range l,(1-qInt s (a+j))
lemma ZbY (s:ℕ) (a:ℤ) (l:ℕ):
  ZbX s a (l+1)=ZbX s a l*(1-qInt s (a+l)):=
 Finset.prod_range_succ _ _
lemma ZbZ (s:ℕ) (a:ℤ) (l:ℕ):
  ZbX s a (l+1)=(1-qInt s a)*ZbX s (a+1) l:=by
 unfold ZbX
 rw [Finset.prod_range_succ']
 simp [Nat.cast_add,add_comm,add_left_comm,mul_comm]
lemma Zca (s:ℕ) (a:ℤ) (u v:ℕ):
  ZbX s a (u+v)=ZbX s a u*ZbX s (a+u) v:=by
 simp [ZbX,Finset.prod_range_add,Nat.cast_add,add_assoc]
lemma Zcb (s:ℕ) (a:ℤ) (l:ℕ):
  ZbX s (a+1) l*(1-qInt s a)=
   ZbX s a l*(1-qInt s (a+l)):=by
 rw [mul_comm,← ZbZ,ZbY]
lemma Zcc {s:ℕ} (hs:0 < s) {a:ℤ} (ha:0 < a) (l:ℕ):
  (ZbX s a l).orderTop=0:=by
 induction l with
 | zero=> simp [ZbX]
 | succ l ih=> rw [ZbY,HahnSeries.orderTop_mul,ih,
   Zau hs (by omega),zero_add]
lemma Zcd {s:ℕ} (hs:0 < s) {a:ℤ} (ha:0 < a) (l:ℕ):
  ZbX s a l≠ 0:=by
 intro hz
 have h:=Zcc hs ha l
 rw [hz,HahnSeries.orderTop_zero] at h
 exact WithTop.top_ne_coe h
lemma Zce (s:ℕ) (e:ℤ):
  1-qInt s e=-qInt s e*(1-qInt s (-e)):=by
 have h:qInt s e*qInt s (-e)=1:=by rw [← Zaq,add_neg_cancel,Zap]
 rw [neg_mul,mul_sub,mul_one,h]
 ring
lemma Zcf (s:ℕ) (a:ℤ) (l:ℕ):
  ZbX s a l=(-1:Zao)^l*qInt s ((l:ℤ)*a+l.choose 2)*
   ZbX s (1-a-l) l:=by
 induction l with
 | zero=> simp [ZbX,Zap]
 | succ l ih=>
  have hrev:ZbX s (1-a-(l+1:ℕ)) (l+1)=
    (1-qInt s (-(a+l)))*ZbX s (1-a-l) l:=by
   rw [ZbZ]
   push_cast
   ring_nf
  rw [ZbY,ih,Zce s (a+l),hrev]
  rw [Nat.choose_succ_succ' l 1,Nat.choose_one_right,pow_succ]
  push_cast
  rw [show (((l:ℤ)+1)*a+((l:ℤ)+l.choose 2))=
   (l*a+l.choose 2)+(a+l) by ring]
  rw [Zaq s ((l:ℤ)*a+l.choose 2) (a+l)]
  ring
lemma Zcg (s d:ℕ):(newton s d).natDegree≤ d:=by
 unfold newton
 refine (Polynomial.natDegree_prod_le _ _).trans ?_
 have hf (j:ℕ):(1-Polynomial.C (qInt s j)*Polynomial.X).natDegree≤ 1:=by
  refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le (by simp) ?_)
  simpa using (Polynomial.natDegree_C_mul_le (qInt s j) (Polynomial.X:Polynomial Zao))
 simpa using (Finset.sum_le_sum fun j (_:j∈ Finset.range d)=> hf j)
lemma Zch (s d:ℕ):newton s (d+1)=
  newton s d*(1-Polynomial.C (qInt s d)*Polynomial.X):=
 Finset.prod_range_succ _ _
lemma Zci (s d:ℕ):
  (newton s d).coeff d=(-1:Zao)^d*qInt s (d.choose 2):=by
 induction d with
 | zero=> simp [newton,Zap]
 | succ d ih=>
  have hz:(newton s d).coeff (d+1)=0:=
   Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Zcg s d) (Nat.lt_succ_self d))
  rw [Zch,mul_sub,mul_one,Polynomial.coeff_sub,← mul_assoc,
   Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,hz,ih,pow_succ,Nat.choose_succ_succ d 1,
   Nat.choose_one_right,Nat.cast_add,Zaq]
  ring
lemma Zcj (s a:ℕ):(ZbN s a).natDegree≤ a:=by
 cases a with
 | zero=> simp [ZbN]
 | succ a=>
  simpa [ZbN] using Polynomial.natDegree_sub_le_of_le (Zcg s (a+1))
   ((Zcg s a).trans a.le_succ)
lemma Zck (s a:ℕ):
  (ZbN s a).coeff a=(-1:Zao)^a*qInt s (a.choose 2):=by
 cases a with
 | zero=> simp [ZbN,Zap]
 | succ a=>
  rw [ZbN,Polynomial.coeff_sub,Zci,
   Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcg s a).trans_lt a.lt_succ_self),sub_zero]
section GaugeProof
open Polynomial
abbrev LP:=Polynomial Zao
def rowF (s i a:ℕ):LP:=X^i*ZbN s a
def remOp (H d s:ℕ):LP→ₗ[Zao] LP where
 toFun p:=p-C (p.coeff (H+d)/(ZbQ H d s).coeff (H+d))*
  ZbQ H d s
 map_add' p q:=by
  simp only [coeff_add,add_div,map_add,add_mul]
  ring
 map_smul' c p:=by
  simp only [RingHom.id_apply,smul_eq_C_mul,coeff_C_mul,mul_div_assoc,map_mul]
  ring
def rawOp (s:ℕ) (y:Zao):LP→ₗ[Zao] LP where
 toFun p:=let z:=p.comp (C (qInt s 1)*X)
  (X-C (1+y))*z+C y*z.divX
 map_add' p q:=by simp only [add_comp,divX_add,mul_add]; ring
 map_smul' c p:=by
  simp only [RingHom.id_apply,smul_eq_C_mul,C_mul_comp,divX_C_mul]
  ring
lemma Zcl (s r:ℕ):qInt s 1^r=qInt s r:=by
 rw [Zat,one_mul]
lemma Zcm (s a:ℕ):ZbN s (a+1)=
  -(C (qInt s a)*X*newton s a):=by
 rw [ZbN,Zch]
 ring
lemma Zcn (s a:ℕ):∑ b∈ Finset.range (a+1),ZbN s b=newton s a:=by
 induction a with
 | zero=> simp [ZbN,newton]
 | succ a ih=> rw [Finset.sum_range_succ,ih,ZbN]; ring
lemma Zco (s:ℕ) (y:Zao) (r:ℕ):
  rawOp s y (X^r)=ZbP s y r:=by
 simp only [rawOp,LinearMap.coe_mk,AddHom.coe_mk,X_pow_comp,mul_pow,← map_pow,
  Zcl,divX_C_mul,divX_X_pow,mul_ite,mul_zero,ZbP]
 split_ifs <;> ring
lemma Zcp (s a:ℕ):
  (1-X)*(newton s a).comp (C (qInt s 1)*X)=newton s (a+1):=by
 induction a with
 | zero=> simp [newton,Zap]
 | succ a ih=>
  rw [Zch s a,mul_comp,← mul_assoc,ih,Zch s (a+1)]
  simp only [sub_comp,one_comp,C_mul_comp,X_comp,← mul_assoc,← map_mul,← Zaq]
  rw [show (a:ℤ)+1=((a+1:ℕ):ℤ) by push_cast; rfl]
lemma Zcq (s r a:ℕ) (y:Zao):
  rawOp s y (rowF s r (a+1))=C (-qInt s r)*
   (rowF s r (a+2)+C (y*qInt s (a+1))*X^r*newton s (a+1)):=by
 let z:=-(C (qInt s r*qInt s (a+1))*X^r*
  (newton s a).comp (C (qInt s 1)*X))
 have hc:(rowF s r (a+1)).comp (C (qInt s 1)*X)=X*z:=by
  simp only [rowF,Zcm,mul_comp,neg_comp,C_comp,X_comp,X_pow_comp,
   mul_pow,← map_pow,Zcl,z,map_mul]
  rw [Zaq]
  simp only [map_mul]
  ring
 have hdiv:(X*z).divX=z:=by
  ext j
  rw [coeff_divX,coeff_X_mul]
 have hz:(1-X)*z=-(C (qInt s r*qInt s (a+1))*X^r*newton s (a+1)):=by
  rw [show (1-X)*z=-(C (qInt s r*qInt s (a+1))*X^r*
   ((1-X)*(newton s a).comp (C (qInt s 1)*X))) by dsimp [z]; ring,Zcp]
 change (X-C (1+y))*_+C y*_=_
 rw [hc,hdiv,show (X-C (1+y))*(X*z)+C y*z=
  (1-X)*z*(C y-X) by simp only [map_add,map_one]; ring,hz]
 simp only [rowF,Zcm,map_mul,map_neg,Nat.cast_succ]
 ring
lemma Zcr {H d s:ℕ} (y:Zao) (g:State H d)
  (i:Fin H) (j:Fin (H+d)):
  (phi s g*(ZbU H d s y).transpose) i j=
   (remOp H d s (rawOp s y (rowF s i.val (ZaU g i.rev)))).coeff j.val:=by
 let p:=rowF s i.val (ZaU g i.rev)
 have hp:p.natDegree < H+d:=by
  apply lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_X_pow _).le (Zcj _ _))
  have:=ZaV g i.rev
  have:=i.isLt
  omega
 have hx (r:ℕ):remOp H d s (rawOp s y (X^r))=ZbR H d s y r:=by
  rw [Zco]
  rfl
 change (∑ r:Fin (H+d),p.coeff r.val*
  (ZbR H d s y r.val).coeff j.val)=(remOp H d s (rawOp s y p)).coeff j.val
 rw [Fin.sum_univ_eq_sum_range (fun r=> p.coeff r*(ZbR H d s y r).coeff j.val)]
 conv_rhs=> rw [p.as_sum_range_C_mul_X_pow' hp]
 simp only [← smul_eq_C_mul,map_sum,map_smul,finsetSum_coeff,coeff_smul,hx,smul_eq_mul]
def rowAct (s:ℕ) (y:Zao) (i a:ℕ):LP:=
 if a=0 then C (1+y)*X^i-X^(i+1) -
  (if i=0 then 0 else C y*X^(i-1))
 else rowF s i (a+1)+C (y*qInt s a)*X^i*newton s a
lemma Zcs (s:ℕ) (y:Zao) (i a:ℕ):
  rawOp s y (rowF s i a)=C (-qInt s i)*rowAct s y i a:=by
 cases a with
 | zero=>
  simp only [rowF,ZbN,mul_one,Zco,rowAct,if_true,map_neg]
  dsimp only [ZbP]
  ring
 | succ a=> simpa only [rowAct,Nat.succ_ne_zero,if_false,Nat.cast_succ] using Zcq s i a y
def Zct {H N:ℕ} (I:Fin H→ Fin N) (F:Fin H→ LP):Zao:=
 (Matrix.of fun i j=> (F i).coeff (I j).val).det
lemma Zcu {H d:ℕ} (K:Matrix (Fin (H+d)) (Fin (H+d)) Zao)
  (A:Matrix (Fin H) (Fin (H+d)) Zao) (h:State H d):
  ((A*K.transpose).submatrix id (Zba h).val).det=
   ∑ g,ZbV K h g*(A.submatrix id (Zba g).val).det:=by
 let I:=(Zba h).val
 rw [show (A*K.transpose).submatrix id I=A*K.transpose.submatrix id I by rfl,
  ZaM]
 let e:=Equiv.ofBijective (@Zba H d) Zbe
 refine Finset.sum_bij (fun f hf=> e.symm ⟨f,(Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
 ·simp
 ·intro a ha b hb heq
  exact congrArg Subtype.val (e.symm.injective heq)
 ·intro g _
  exact ⟨(Zba g).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Zba g).prop⟩,
   e.symm_apply_apply g⟩
 ·intro f hf
  have he:(Zba (e.symm ⟨f,(Finset.mem_filter.mp hf).2⟩)).val=f:=
   congrArg Subtype.val (e.apply_symm_apply ⟨f,(Finset.mem_filter.mp hf).2⟩)
  rw [show (K.transpose.submatrix id I).submatrix f id=
   (K.submatrix I f).transpose by rfl,Matrix.det_transpose,ZbV,he,mul_comm]
lemma Zcv {H d s:ℕ} (y:Zao) (h g:State H d):
  (gauge s y*ZbO s:Matrix (State H d) (State H d) Zao) h g=qInt s (-(H:ℤ)*d.choose 2)*
   Zct (Zba h).val
    (fun i:Fin H=> remOp H d s (rowAct s y i.val (ZaU g i.rev))):=by
 let K:=ZbU H d s y
 let I:=(Zba h).val
 let F (i:Fin H):=remOp H d s (rowAct s y i.val (ZaU g i.rev))
 have he:((phi s g*K.transpose).submatrix id I)=
   Matrix.of (fun i j=> -qInt s i.val*(F i).coeff (I j).val):=by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.of_apply,id_eq,K,Zcr,Zcs,
   ← smul_eq_C_mul,map_smul,coeff_smul,smul_eq_mul,F]
 have hdet:((phi s g*K.transpose).submatrix id I).det=
   ((∏ i:Fin H,-qInt s i.val)*Zct I F):=by
  rw [he,Zct,← Matrix.det_mul_column]
  rfl
 have hp:(∏ i:Fin H,-qInt s i.val)=(-1:Zao)^H*qInt s (H.choose 2):=by
  have hq (u:ℕ):(∏ i∈ Finset.range u,qInt s (i:ℤ))=qInt s (u.choose 2):=by
   induction u with
   | zero=> simp [Zap]
   | succ u hu=>
    rw [Finset.prod_range_succ,hu,← Zaq,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    congr 1
    omega
  rw [show (fun i:Fin H=> -qInt s i.val)=(fun i=> (-1:Zao)*qInt s i.val) by
   funext i; simp]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun j=> qInt s (j:ℤ)),hq]
 have hc:((-1:Zao)^H*qInt s (-(H.choose 2:ℤ)))*
   ((-1:Zao)^H*qInt s (H.choose 2))=1:=by
  rw [mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
   ← Zaq,neg_add_cancel,Zap]
 calc
  _=qInt s (-(H:ℤ)*d.choose 2)*
    (((-1:Zao)^H*qInt s (-(H.choose 2:ℤ)))*
     ((phi s g*K.transpose).submatrix id I).det):=by
   rw [Zcu]
   simp only [Matrix.mul_apply,gauge,Matrix.smul_apply,smul_eq_mul,ZbO,
    Finset.mul_sum,K]
   apply Finset.sum_congr rfl
   intro l _
   ring
  _=_:=by rw [hdet,hp,← mul_assoc _ _ (Zct I F),hc,one_mul]
def retain {α:Type} [Fintype α] (p:α→ Prop):Finset α:=
 @Finset.filter α p (Classical.decPred p) Finset.univ
lemma Zcw {α:Type} [Fintype α] (p:α→ Prop) (a:α):
  a∈ retain p↔ p a:=by simp [retain]
def rowAlt {H N:ℕ} (I:Fin H→ Fin N) (L:LP→ₗ[Zao] LP):
  LP [⋀^Fin H]→ₗ[Zao] Zao:=
 Matrix.detRowAlternating.compLinearMap
  (LinearMap.pi fun j=> (Polynomial.lcoeff Zao (I j).val).comp L)
lemma Zcx {H N:ℕ} (I:Fin H→ Fin N) (L:LP→ₗ[Zao] LP)
  (F:Fin H→ LP):rowAlt I L F=Zct I (fun i=> L (F i)):=rfl
lemma Zcy {H:ℕ} {α:Type} [Fintype α]
  (A:LP [⋀^Fin H]→ₗ[Zao] Zao) (D:Fin H→ Finset α) (F:Fin H→ α→ LP):
  A (fun i=> ∑ a∈ D i,F i a)=
   ∑ b∈ retain (fun b:Fin H→ α=> ∀ i,b i∈ D i),A (fun i=> F i (b i)):=by
 change A.toMultilinearMap _=_
 rw [MultilinearMap.map_sum_finset]
 rw [show Fintype.piFinset D=retain (fun b:Fin H→ α=> ∀ i,b i∈ D i) by
  ext b; simp [Zcw]]
 rfl
lemma Zcz {H:ℕ} {α:Type} [Fintype α] [LinearOrder α]
  (A:LP [⋀^Fin H]→ₗ[Zao] Zao) (D:Fin H→ Finset α) (F:Fin H→ α→ LP)
  (hcancel:∀ i j:Fin H,i.val+1=j.val→ ∀ c∈ D i,
   F i c≠ 0→ ∃ t:Zao,(∑ b∈ (D j).filter (·< c),F j b)=t • F i c):
  (∑ b∈ retain (fun b:Fin H→ α=> ∀ i,b i∈ D i),A (fun i=> F i (b i)))=
   ∑ b∈ retain (fun b:Fin H→ α=> (∀ i,b i∈ D i)∧ Monotone b),
    A (fun i=> F i (b i)):=by
 let S (k:ℕ):=Finset.univ.filter fun b:Fin H→ α=> (∀ i,b i∈ D i)∧
  ∀ i j:Fin H,i.val+1=j.val→ j.val < k→ b i≤ b j
 let V (b:Fin H→ α):=A (fun i=> F i (b i))
 have hS (k:ℕ) (b:Fin H→ α):
   b∈ S k↔ (∀ i,b i∈ D i)∧ ∀ i j:Fin H,i.val+1=j.val→ j.val < k→ b i≤ b j:=by
  simp [S]
 have hb0:S 0=retain (fun b:Fin H→ α=> ∀ i,b i∈ D i):=by ext b; simp [S,Zcw]
 have hbH:S H=retain (fun b:Fin H→ α=> (∀ i,b i∈ D i)∧ Monotone b):=by
  ext b
  rw [hS,Zcw]
  simp only [and_congr_right_iff]
  intro _
  constructor
  ·intro hb
   cases H with
   | zero=> intro i; exact Fin.elim0 i
   | succ H=> exact Fin.monotone_iff_le_succ.mpr fun i=> hb i.castSucc i.succ rfl i.succ.isLt
  ·intro hb i j hij _
   exact hb (show i≤ j from by change i.val≤ j.val; omega)
 rw [← hb0,← hbH]
 change ∑ b∈ S 0,V b=∑ b∈ S H,V b
 have step:∀ k≤ H,(∑ b∈ S 0,V b)=∑ b∈ S k,V b:=by
  intro k hk
  induction k with
  | zero=> rfl
  | succ k ih=>
   rw [ih (Nat.le_of_succ_le hk)]
   by_cases hk0:k=0
   ·subst k
    congr 1
    ext b
    rw [hS,hS]
    exact ⟨fun hb=> ⟨hb.1,fun i j hij hj=> by omega⟩,
     fun hb=> ⟨hb.1,fun i j hij hj=> by omega⟩⟩
   let i:Fin H:=⟨k-1,by omega⟩
   let j:Fin H:=⟨k,by omega⟩
   have hij:i.val+1=j.val:=by change k-1+1=k; omega
   have hne:i≠ j:=fun h=> by rw [h] at hij; omega
   have he:S (k+1)=(S k).filter fun b=> b i≤ b j:=by
    ext b
    rw [hS (k+1) b,Finset.mem_filter,hS k b]
    refine ⟨fun hb=> ⟨⟨hb.1,fun p q hp hq=> hb.2 p q hp (by omega)⟩,
     hb.2 i j hij (Nat.lt_succ_self k)⟩,?_⟩
    intro hb
    refine ⟨hb.1.1,fun p q hp hq=> ?_⟩
    by_cases hl:q.val < k
    ·exact hb.1.2 p q hp hl
    ·have hq':q=j:=Fin.ext (by change q.val=k; omega)
     have hp':p=i:=Fin.ext (by change p.val=k-1; omega)
     simpa only [hp',hq'] using hb.2
   let T:=(S k).filter fun b=> b j < b i
   have hsum:∑ b∈ T,V b=0:=by
    let tag (b:Fin H→ α):=Function.update b j (b i)
    rw [← Finset.sum_fiberwise_of_maps_to (t:=T.image tag)
     (fun b hb=> Finset.mem_image_of_mem tag hb)]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ht
    have hdom:=(hS k b).mp (Finset.mem_filter.mp hb).1
    have hmem (c:α) (hc:c∈ D j) (hlt:c < b i):Function.update b j c∈ T:=by
     refine Finset.mem_filter.mpr ⟨(hS _ _).mpr ⟨fun p=> ?_,fun p q hp hq=> ?_⟩,?_⟩
     ·by_cases hp:p=j
      ·subst p; simpa using hc
      ·simpa [Function.update_of_ne hp] using hdom.1 p
     ·have hpj:p≠ j:=fun he=> by subst p; change k+1=q.val at hp; omega
      have hqj:q≠ j:=fun he=> by subst q; exact (Nat.lt_irrefl k) hq
      simpa [Function.update_of_ne hpj,Function.update_of_ne hqj] using hdom.2 p q hp hq
     ·simpa [Function.update_of_ne hne] using hlt
    have htag (c:α):tag (Function.update b j c)=tag b:=by
     funext p
     by_cases hp:p=j <;> simp [tag,hp,Function.update_of_ne hne]
    have hfib:(T.filter fun a=> tag a=tag b)=
      ((D j).filter (·< b i)).image (Function.update b j):=by
     ext a
     rw [Finset.mem_filter,Finset.mem_image]
     constructor
     ·rintro ⟨ha,he⟩
      have heq:Function.update b j (a j)=a:=by
       funext p
       by_cases hp:p=j
       ·subst p; simp
       ·simpa [tag,Function.update_of_ne hp] using (congrFun he p).symm
      have hi':a i=b i:=by
       simpa [tag,Function.update_of_ne hne] using congrFun he i
      have had:=(hS k a).mp (Finset.mem_filter.mp ha).1
      exact ⟨a j,Finset.mem_filter.mpr ⟨had.1 j,hi' ▸ (Finset.mem_filter.mp ha).2⟩,heq⟩
     ·rintro ⟨c,hc,rfl⟩
      exact ⟨hmem c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2,htag c⟩
    rw [hfib,Finset.sum_image]
    ·let R (p:Fin H):=F p (b p)
     have huv (c:α):V (Function.update b j c)=A (Function.update R j (F j c)):=by
      unfold V
      apply congrArg (fun rows=> A rows)
      funext p
      by_cases hp:p=j
      ·subst p; simp
      ·simp [R,Function.update_of_ne hp]
     simp_rw [huv]
     rw [← A.map_update_sum]
     by_cases hR:F i (b i)=0
     ·let G:=Function.update R j (∑ a∈ (D j).filter (·< b i),F j a)
      have hG:G i=0:=by simp [G,R,Function.update_of_ne hne,hR]
      change A G=0
      rw [← Function.update_eq_self i G,hG]
      exact A.toMultilinearMap.map_update_zero G i
     ·obtain ⟨u,hu⟩:=hcancel i j hij (b i) (hdom.1 i) hR
      rw [hu,A.map_update_smul]
      suffices A (Function.update R j (F i (b i)))=0 by simp [this]
      apply A.map_eq_zero_of_eq _ (i:=i) (j:=j) _ hne
      simp [R,Function.update_of_ne hne]
    ·intro p _ q _ hh
     simpa using congrFun hh j
   rw [he]
   have hs:=Finset.sum_filter_add_sum_filter_not (s:=S k) (fun b=> b i≤ b j) V
   rw [show (S k).filter (fun b=> ¬ b i≤ b j)=T by simp [T,not_le]] at hs
   rw [hsum,add_zero] at hs
   exact hs.symm
 exact step H le_rfl
def geom (y:Zao) (v:ℕ):Zao:=∑ r∈ Finset.range (v+1),y^r
lemma ZcA (y:Zao) (v:ℕ) (hv:0 < v):
  geom y (v+1)=(1+y)*geom y v-y*geom y (v-1):=by
 have hrec (w:ℕ):geom y (w+1)=geom y w+y^(w+1):=
  Finset.sum_range_succ _ _
 have hv':=hrec (v-1)
 rw [Nat.sub_add_cancel hv] at hv'
 rw [hrec,pow_succ]
 linear_combination -y*hv'
def ZcB {H:ℕ} (i:Fin H):Fin (H+1):=
 ⟨i.val-1,by have:=i.isLt; omega⟩
def mix {H:ℕ} (z:ℕ) (y:Zao):Matrix (Fin H) (Fin (H+1)) Zao:=
 fun i j=> if i.val < z then
  (if j=i.castSucc then 1+y else 0)-(if j=i.succ then 1 else 0) -
   (if 0 < i.val then if j=ZcB i then y else 0 else 0)
 else if j=i.succ then 1 else 0
def mixCof {H:ℕ} (z:ℕ) (y:Zao) (v:Fin (H+1)):Zao:=
 (-1)^v.val*((mix z y).submatrix id v.succAbove).det
lemma ZcC {H:ℕ} (z:ℕ) (y:Zao) (i:Fin H):
  ∑ j:Fin (H+1),mix z y i j*mixCof z y j=0:=by
 let M:Matrix (Fin (H+1)) (Fin (H+1)) Zao:=Matrix.of fun p=>
  Fin.cases (mix z y i) (mix z y) p
 have hM:M.det=0:=Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
  (show M 0=M i.succ from rfl)
 rw [Matrix.det_succ_row_zero] at hM
 change (∑ j:Fin (H+1),(-1:Zao)^j.val*mix z y i j*
  ((mix z y).submatrix id j.succAbove).det)=0 at hM
 simpa only [mixCof,mul_left_comm,mul_assoc] using hM
lemma ZcD {H:ℕ} (z:ℕ) (y:Zao) (hz:z≤ H):
  mixCof z y (0:Fin (H+1))=(-1)^z:=by
 rw [mixCof,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,Matrix.det_of_isLowerTriangular]
 ·have hdiag (i:Fin H):
    ((mix z y).submatrix id Fin.succ) i i=if i.val < z then -1 else 1:=by
   have hn:i.succ≠ i.castSucc:=by intro h; have:=congrArg Fin.val h; simp at this
   have hp:i.succ≠ ZcB i:=by
    intro h
    have he:=congrArg Fin.val h
    change i.val+1=i.val-1 at he
    omega
   simp [Matrix.submatrix_apply,mix,hn,hp]
  simp_rw [hdiag]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one]
  congr 1
  apply Eq.trans (b:=(Finset.range z).card) _ (Finset.card_range z)
  apply Finset.card_bij (fun i _=> i.val)
  ·intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  ·intro i _ j _ h; exact Fin.ext h
  ·intro a ha
   have hh:=Finset.mem_range.mp ha
   exact ⟨⟨a,hh.trans_le hz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩
 ·intro i j hij
  have hij':i.val < j.val:=hij
  have h1:j.succ≠ i.castSucc:=by intro h; have:=congrArg Fin.val h; simp at this; omega
  have h2:j.succ≠ i.succ:=by intro h; have:=congrArg Fin.val h; simp at this; omega
  have h3:j.succ≠ ZcB i:=by
   intro he
   have:=congrArg Fin.val he
   change j.val+1=i.val-1 at this
   omega
  simp [mix,Matrix.submatrix_apply,h1,h2,h3]
lemma ZcE {H:ℕ} (z:ℕ) (y:Zao) (i:Fin H):
  mixCof z y i.succ=if i.val < z then
   (1+y)*mixCof z y i.castSucc -
    (if 0 < i.val then y*mixCof z y (ZcB i) else 0)
   else 0:=by
 have h:=ZcC z y i
 by_cases hi:i.val < z
 ·rw [if_pos hi]
  by_cases hpos:0 < i.val <;>
   simp [mix,hi,hpos,sub_mul,Finset.sum_sub_distrib,ite_mul] at h ⊢ <;>
   linear_combination -h
 ·simpa [mix,hi,ite_mul] using h
lemma ZcF {H:ℕ} (z:ℕ) (y:Zao) (hz:z≤ H) (v:Fin (H+1)):
  mixCof z y v=if v.val≤ z then (-1)^z*geom y v.val else 0:=by
 have hh (k:ℕ) (hk:k < H+1):
   mixCof z y (⟨k,hk⟩:Fin (H+1))=
    if k≤ z then (-1)^z*geom y k else 0:=by
  induction k using Nat.strong_induction_on with
  | h k ih=>
   cases k with
   | zero=> simpa [geom] using ZcD z y hz
   | succ k=>
    let i:Fin H:=⟨k,by omega⟩
    change mixCof z y i.succ=_
    rw [ZcE]
    by_cases hkz:k < z
    ·rw [if_pos (show i.val < z from hkz),if_pos (Nat.succ_le_of_lt hkz)]
     have hs:mixCof z y i.castSucc=(-1:Zao)^z*geom y k:=by
      rw [show i.castSucc=⟨k,by omega⟩ by apply Fin.ext; rfl]
      simpa only [if_pos hkz.le] using ih k (Nat.lt_succ_self k) (by omega)
     rw [hs]
     by_cases hk0:0 < k
     ·have hp:mixCof z y (ZcB i)=(-1:Zao)^z*geom y (k-1):=by
       rw [show ZcB i=⟨k-1,by omega⟩ by apply Fin.ext; rfl]
       simpa only [if_pos (show k-1≤ z by omega)] using ih (k-1) (by omega) (by omega)
      rw [if_pos (show 0 < i.val from hk0),hp,ZcA y k hk0]
      ring
     ·have:k=0:=by omega
      subst k
      simp [i,geom,Finset.sum_range_succ] <;> ring
    ·simp [i,hkz,show ¬ k+1≤ z by omega]
 exact hh v.val v.isLt
def parts {H d:ℕ} (h:State H d) (i:Fin H):ℕ:=ZaU h i.rev
lemma ZcG {H d:ℕ} (h:State H d):Monotone (parts h):=
 fun _ _ hle=> ZaW h (Fin.rev_le_rev.mpr hle)
lemma ZcH {H d:ℕ} (h:State H d) (i:Fin H):parts h i≤ d:=
 ZaV h i.rev
lemma ZcI {H d:ℕ} (h:State H d) (i:Fin H) (r:ℕ):
  r < parts h i↔ i.rev.val < ZaP h r:=by
 by_cases hr:r < d
 ·simpa only [parts,ZaQ h (⟨r,hr⟩:Fin d)] using ZaZ h i.rev ⟨r,hr⟩
 ·rw [ZaR h (by omega)]
  exact iff_of_false (not_lt_of_ge ((ZcH h i).trans (by omega))) (Nat.not_lt_zero _)
lemma ZcJ {H d:ℕ} (h:State H d) (i:Fin H):
  parts h i=0↔ i.val < H-ZaP h 0:=by
 have h:=ZcI h i 0
 rw [Fin.val_rev] at h
 have hi:=i.isLt
 omega
lemma ZcK {H d:ℕ} (h g:State H d):
  Zbh h g↔ ∀ i:Fin H,parts h i≤ parts g i+1:=by
 constructor
 ·intro hs i
  by_contra! hi
  have hr:parts g i < d:=by have:=ZcH h i; omega
  let r:Fin d:=⟨parts g i,hr⟩
  have h₁:=(ZcI h i (r.val+1)).mp hi
  have h₂:=(ZcI g i r.val).mpr (lt_of_lt_of_le h₁ (hs r))
  exact (Nat.lt_irrefl _) h₂
 ·intro hs r
  by_contra! hr
  let j:Fin H:=⟨ZaP g r.val,hr.trans_le (ZaS h _)⟩
  have h₁:r.val+1 < parts h j.rev:=(ZcI _ _ _).mpr (by simpa [j] using hr)
  have h₂:parts g j.rev≤ r.val:=by
   by_contra! he
   have hh:=(ZcI g j.rev r.val).mp he
   simpa [j] using hh
  have:=hs j.rev
  omega
lemma ZcL {H:ℕ} (a:ℕ) (ha:a≤ H):
  (Finset.univ.filter fun i:Fin H=> i.rev.val < a).card=a:=by
 apply Eq.trans (b:=(Finset.range a).card) _ (Finset.card_range a)
 apply Finset.card_bij (fun i _=> i.rev.val)
 ·intro i hi
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
 ·intro i _ j _ he
  exact Fin.rev_injective (Fin.ext he)
 ·intro u hu
  have h:=Finset.mem_range.mp hu
  let i:Fin H:=⟨u,h.trans_le ha⟩
  exact ⟨i.rev,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [i] using h⟩,by simp [i]⟩
lemma ZcM {H d:ℕ} {h g:State H d} (hv:Zbh h g) (r:Fin d):
  (Finset.univ.filter fun i:Fin H=> parts g i=r.val+1∧ parts h i≤ parts g i).card=
   Zbi h g r:=by
 let L:=ZaP g r.val
 let U:=max (ZaP h (r.val+1)) (ZaP g (r.val+1))
 let P:=Finset.univ.filter fun i:Fin H=> i.rev.val < L
 let Q:=Finset.univ.filter fun i:Fin H=> i.rev.val < U
 have hUL:U≤ L:=max_le (hv r) (ZaT g (by omega))
 have hQP:Q ⊆ P:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hi).2).trans_le hUL⟩
 have he:(Finset.univ.filter fun i:Fin H=> parts g i=r.val+1∧ parts h i≤ parts g i)=P \ Q:=by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,P,Q,L,U,lt_max_iff,
   ← ZcI h,← ZcI g]
  omega
 rw [he,Finset.card_sdiff_of_subset hQP,ZcL L (ZaS g _),
  ZcL U (max_le (ZaS h _) (ZaS g _))]
 rfl
lemma ZcN {H d:ℕ}:Function.Injective (@parts H d):=by
 intro h g he
 apply Zbe.injective
 apply ZaO
 intro i
 change parts h i+i.val=parts g i+i.val
 rw [he]
lemma ZcO {H d:ℕ} (b:Fin H→ ℕ) (hb:Monotone b) (hd:∀ i,b i≤ d):
  ∃ h:State H d,parts h=b:=by
 let I:ZaN H (H+d):=⟨fun i=> ⟨b i+i.val,by have:=hd i; have:=i.isLt; omega⟩,
  fun i j hij=> Nat.add_lt_add_of_le_of_lt (hb hij.le) hij⟩
 obtain ⟨h,hh⟩:=Zbe.surjective I
 refine ⟨h,funext fun i=> ?_⟩
 have hci:=congrArg (fun J:ZaN H (H+d)=> (J.val i).val) hh
 change parts h i+i.val=b i+i.val at hci
 omega
lemma ZcP {H:ℕ} (F:(Fin H→ Fin (H+1))→ Zao):
  (∑ c∈ ZaK H (H+1),F c)=∑ v:Fin (H+1),F v.succAbove:=by
 have hI:Function.Injective (Fin.succAbove (n:=H)):=by
  intro p q hpq
  by_contra hne
  obtain ⟨i,hi⟩:=Fin.exists_succAbove_eq hne
  exact (Fin.succAbove_ne p i) ((congrFun hpq i).trans hi)
 have he:ZaK H (H+1)=Finset.univ.image Fin.succAbove:=by
  ext f
  simp only [ZaK,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  ·intro hf
   let I:ZaN H (H+1):=⟨f,hf⟩
   let P (i:Fin H):Prop:=(f i).val-i.val=0
   let v:Fin (H+1):=⟨(Finset.univ.filter P).card,by
    have hc:=Finset.card_filter_le Finset.univ P
    rw [Finset.card_univ,Fintype.card_fin] at hc
    omega⟩
   refine ⟨v,funext fun i=> ?_⟩
   have hv:i.val < v.val↔ P i:=ZaX P (fun a b hab hb=> by
    have he:=Zbb I hab
    change (f a).val-a.val≤ (f b).val-b.val at he
    unfold P at hb ⊢
    omega) i
   have hl:=Zbc I i
   have hu:=Zbd I i
   change i.val≤ (f i).val at hl
   change (f i).val-i.val≤ 1 at hu
   by_cases hi:i.val < v.val
   ·rw [Fin.succAbove_of_castSucc_lt _ _ hi]
    have h:=hv.mp hi
    apply Fin.ext
    change (f i).val-i.val=0 at h
    change i.val=(f i).val
    omega
   ·rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hi)]
    have h:=mt hv.mpr hi
    apply Fin.ext
    change (f i).val-i.val≠ 0 at h
    change i.val+1=(f i).val
    omega
  ·rintro ⟨v,rfl⟩
   exact Fin.strictMono_succAbove v
 rw [he,Finset.sum_image (hI.injOn)]
lemma ZcQ {H:ℕ} (a b:ℕ) (hb:b≤ H):
  (Finset.univ.filter fun i:Fin H=> a≤ i.val∧ i.val < b).card=b-a:=by
 apply Eq.trans (b:=(Finset.Ico a b).card) _ (Nat.card_Ico a b)
 apply Finset.card_bij (fun i _=> i.val)
 ·intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
 ·intro i _ j _ h; exact Fin.ext h
 ·intro i hi
  obtain ⟨ha,hh⟩:=Finset.mem_Ico.mp hi
  exact ⟨⟨i,hh.trans_le hb⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hh⟩,rfl⟩
lemma ZcR {H N:ℕ} (I:Fin H→ Fin N) (L:LP→ₗ[Zao] LP)
  (s z:ℕ) (hz:z≤ H) (y:Zao) (R:Fin H→ LP)
  (hR:∀ i:Fin H,i.val < z→ R i=rowAct s y i.val 0):
  rowAlt I L R=
   ∑ v∈ Finset.univ.filter (fun v:Fin (H+1)=> v.val≤ z),geom y v.val*
    rowAlt I L (fun i=> if i.val < z then rowF s i.val (if i.val < v.val then 0 else 1) else R i):=by
 let P (j:Fin (H+1)):LP:=
  if h:j.val≤ z then X^j.val else R (j.pred (fun hj=> by subst j; simp at h))
 let A:=mix (H:=H) z y
 let B:Matrix (Fin (H+1)) (Fin H) Zao:=
  Matrix.of fun i j=> (L (P i)).coeff (I j).val
 have hterm (j:Fin (H+1)) (a:Zao):
   (∑ l:Fin (H+1),(if l=j then a else 0) • P l)=a • P j:=by
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 have hm (i:Fin H):(∑ j:Fin (H+1),A i j • P j)=R i:=by
  by_cases hi:i.val < z
  ·rw [hR i hi]
   have hcc:i.castSucc.val≤ z:=hi.le
   have hss:i.succ.val≤ z:=Nat.succ_le_of_lt hi
   have hpp:(ZcB i).val≤ z:=by change i.val-1≤ z; omega
   by_cases hp:i.val=0
   ·have hh:¬ 0 < i.val:=by omega
    simp only [A,mix,if_pos hi,if_neg hh,sub_smul,zero_smul,Finset.sum_sub_distrib,
     Finset.sum_const_zero,sub_zero,hterm]
    simp [P,hi,hcc,hss,rowAct,hp,smul_eq_C_mul,show z≠ 0 by omega]
   ·have hh:0 < i.val:=by omega
    simp only [A,mix,if_pos hi,if_pos hh,sub_smul,Finset.sum_sub_distrib,hterm]
    simp [P,hi.le,hi,rowAct,hp,ZcB,smul_eq_C_mul,show i.val≤ z+1 by omega]
  ·have hss:¬ i.succ.val≤ z:=by change ¬ i.val+1≤ z; omega
   simp only [A,mix,if_neg hi,hterm,one_smul]
   simp [P,hi,hss]
 have hM:(Matrix.of fun i j=> (L (R i)).coeff (I j).val)=A*B:=by
  ext i j
  rw [Matrix.of_apply,Matrix.mul_apply,← hm i]
  simp only [map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul,B,Matrix.of_apply]
 conv_lhs=> rw [Zcx,Zct,hM,ZaM,ZcP]
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro v _
 let b:=v.val
 have hcof:(-1:Zao)^b*(A.submatrix id v.succAbove).det=
   if b≤ z then (-1)^z*geom y b else 0:=ZcF z y hz v
 have hn (a:ℕ):(-1:Zao)^a*(-1)^a=1:=by
  rw [← mul_pow,neg_mul_neg,mul_one,one_pow]
 have hdet:(A.submatrix id v.succAbove).det=
   (-1:Zao)^b*(if b≤ z then (-1)^z*geom y b else 0):=by
  rw [← hcof,← mul_assoc,hn,one_mul]
 rw [hdet]
 by_cases hv:b≤ z
 ·rw [if_pos hv,if_pos hv]
  let F (i:Fin H):=if i.val < z then rowF s i.val (if i.val < b then 0 else 1) else R i
  let c (i:Fin H):Zao:=if b≤ i.val∧ i.val < z then -1 else 1
  have hP (i:Fin H):P (v.succAbove i)=c i • F i:=by
   by_cases hi:i.val < b
   ·have hz':=hi.trans_le hv
    rw [Fin.succAbove_of_castSucc_lt _ _ hi]
    simp [P,F,c,hi,hz',hz'.le,not_le_of_gt hi,rowF,ZbN]
   ·rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hi)]
    by_cases hz':i.val < z
    ·have hsz:i.val+1≤ z:=hz'
     simp [P,F,c,hi,Nat.le_of_not_gt hi,hz',hsz,rowF,Zcm,Zap,newton,pow_succ] <;> ring
    ·have hsz:¬ i.val+1≤ z:=by omega
     simp [P,F,c,hz',hsz]
  have hB:(B.submatrix v.succAbove id).det=rowAlt I L (fun i=> c i • F i):=by
   rw [Zcx,Zct]
   simp_rw [← hP]
   rfl
  have hc:(∏ i:Fin H,c i)=(-1)^(z-b):=by
   simp only [c,Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,one_pow,mul_one,
    ZcQ b z hz]
  rw [hB,(rowAlt I L).map_smul_univ,hc]
  have he:(-1:Zao)^b*(-1)^z*(-1)^(z-b)=1:=by
   rw [← pow_add,← pow_add,show b+z+(z-b)=z+z by omega,pow_add,hn]
  change _=geom y b*rowAlt I L F
  simp only [smul_eq_mul]
  rw [show (-1:Zao)^b*((-1)^z*geom y b)*
   ((-1)^(z-b)*rowAlt I L F)=
   ((-1:Zao)^b*(-1)^z*(-1)^(z-b))*(geom y b*rowAlt I L F) by ring,
   he,one_mul]
 ·simp [b] at hv
  simp [b,not_le_of_gt hv]
def ZcS {H d:ℕ} (g:State H d) (i:Fin H):Fin (d+2):=
 ⟨parts g i+1,by have:=ZcH g i; omega⟩
def ZcT (d:ℕ) (i v:ℕ):Fin (d+2):=
 ⟨if i < v then 0 else 1,by split_ifs <;> omega⟩
def ZcU {H d:ℕ} (g:State H d) (v:ℕ) (i:Fin H):Finset (Fin (d+2)):=
 if parts g i=0 then {ZcT d i.val v} else Finset.Iic (ZcS g i)
def ZcV {H d:ℕ} (s:ℕ) (y:Zao) (g:State H d) (i:Fin H) (b:Fin (d+2)):
  Zao:=if parts g i=0∨ b=ZcS g i then 1 else y*qInt s (parts g i)
def ZcW {H d:ℕ} (s:ℕ) (y:Zao) (g:State H d) (i:Fin H) (b:Fin (d+2)):
  LP:=ZcV s y g i b • rowF s i.val b.val
lemma ZcX {H d:ℕ} (g:State H d) (v:ℕ) (i:Fin H) (b:Fin (d+2))
  (hb:b∈ ZcU g v i):b≤ ZcS g i:=by
 by_cases ha:parts g i=0
 ·rw [ZcU,if_pos ha,Finset.mem_singleton] at hb
  subst b
  change (if i.val < v then 0 else 1)≤ parts g i+1
  split_ifs <;> omega
 ·simpa [ZcU,ha] using hb
lemma ZcY {M:ℕ} (s i:ℕ) (c:Fin M):
  ∑ b∈ Finset.Iio c,rowF s i b.val=X^i*∑ k∈ Finset.range c.val,ZbN s k:=by
 simp only [rowF,Finset.mul_sum]
 apply Finset.sum_bij (fun b _=> b.val)
 ·intro b hb
  have hh:b < c:=Finset.mem_Iio.mp hb
  exact Finset.mem_range.mpr hh
 ·intro a _ b _ h; exact Fin.ext h
 ·intro a ha
  have h:=Finset.mem_range.mp ha
  exact ⟨⟨a,h.trans c.isLt⟩,Finset.mem_Iio.mpr h,rfl⟩
 ·intros; rfl
lemma ZcZ {H d:ℕ} (s:ℕ) (y:Zao) (g:State H d)
  (i:Fin H) (c:Fin (d+2)) (ha:parts g i≠ 0) (hc:c≤ ZcS g i):
  (∑ b∈ Finset.Iio c,ZcW s y g i b)=
   (y*qInt s (parts g i)) • (X^i.val*∑ k∈ Finset.range c.val,ZbN s k):=by
 rw [← ZcY,Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro b hb
 have hn:=ne_of_lt ((Finset.mem_Iio.mp hb).trans_le hc)
 simp [ZcW,ZcV,ha,hn]
lemma Zda {H d:ℕ} (s:ℕ) (y:Zao) (g:State H d) (v:ℕ) (i:Fin H):
  (∑ b∈ ZcU g v i,ZcW s y g i b)=
   if parts g i=0 then rowF s i.val (if i.val < v then 0 else 1)
   else rowAct s y i.val (parts g i):=by
 by_cases ha:parts g i=0
 ·simp [ZcU,ha,ZcW,ZcV,ZcT]
 ·have he:Finset.Iic (ZcS g i)=insert (ZcS g i) (Finset.Iio (ZcS g i)):=by
   ext b; simp [le_iff_eq_or_lt]
  rw [ZcU,if_neg ha,he,Finset.sum_insert (by simp),ZcZ s y g i _ ha le_rfl]
  simp only [ZcW,ZcV,or_true,if_true,one_smul,rowAct,if_neg ha,
   ZcS,Zcn,smul_eq_C_mul,mul_assoc]
lemma Zdb {H d:ℕ} (s:ℕ) (y:Zao) (g:State H d) (v:ℕ)
  (i j:Fin H) (hij:i.val+1=j.val) (c:Fin (d+2))
  (hc:c∈ ZcU g v i) (hF:ZcW s y g i c≠ 0):
  ∃ t:Zao,(∑ b∈ (ZcU g v j).filter (·< c),ZcW s y g j b)=
   t • ZcW s y g i c:=by
 have hle:=ZcG g (show i≤ j from by change i.val≤ j.val; omega)
 by_cases ha:parts g j=0
 ·have hi:parts g i=0:=by omega
  have he:c=ZcT d i.val v:=by simpa [ZcU,hi] using hc
  have h:=show ZcT d i.val v≤ ZcT d j.val v by
   change (if i.val < v then 0 else 1)≤ (if j.val < v then 0 else 1)
   split_ifs <;> omega
  refine ⟨0,?_⟩
  rw [zero_smul,ZcU,if_pos ha]
  apply Finset.sum_eq_zero
  intro b hb
  simp only [Finset.mem_filter,Finset.mem_singleton,he] at hb
  exact (not_lt_of_ge h (hb.1 ▸ hb.2)).elim
 ·have hcap:c≤ ZcS g j:=(ZcX g v i c hc).trans
   (show ZcS g i≤ ZcS g j from by change parts g i+1≤ parts g j+1; omega)
  have he:(ZcU g v j).filter (·< c)=Finset.Iio c:=by
   ext b
   simp only [ZcU,if_neg ha,Finset.mem_filter,Finset.mem_Iic,Finset.mem_Iio]
   exact ⟨And.right,fun hb=> ⟨hb.le.trans hcap,hb⟩⟩
  rw [he,ZcZ s y g j c ha hcap]
  by_cases hc0:c.val=0
  ·exact ⟨0,by simp [hc0]⟩
  ·let r:=c.val-1
   have hr:c.val=r+1:=by unfold r; omega
   let u:=-ZcV s y g i c*qInt s r
   have hp:ZcW s y g i c=u • (X^j.val*newton s r):=by
    simp only [ZcW,rowF,hr,Zcm,u,smul_eq_C_mul,map_neg,map_mul,← hij,pow_succ]
    ring
   have hu:u≠ 0:=by intro he; exact hF (by simp [hp,he])
   refine ⟨y*qInt s (parts g j)/u,?_⟩
   rw [hp,smul_smul,div_mul_cancel₀ _ hu,hr,Zcn]
lemma Zdc {H d N:ℕ} (I:Fin H→ Fin N) (L:LP→ₗ[Zao] LP)
  (s:ℕ) (y:Zao) (g:State H d) (v:ℕ):
  rowAlt I L (fun i=> if parts g i=0 then rowF s i.val (if i.val < v then 0 else 1)
    else rowAct s y i.val (parts g i))=
   ∑ b∈ retain (fun b:Fin H→ Fin (d+2)=>
    (∀ i,b i∈ ZcU g v i)∧ Monotone b),
    (∏ i:Fin H,ZcV s y g i (b i))*rowAlt I L (fun i=> rowF s i.val (b i).val):=by
 simp_rw [← Zda s y g v]
 refine (Zcy (rowAlt I L) (ZcU g v) (ZcW s y g)).trans ?_
 refine (Zcz (rowAlt I L) (ZcU g v) (ZcW s y g) (Zdb s y g v)).trans ?_
 apply Finset.sum_congr rfl
 intro b _
 simp only [ZcW,AlternatingMap.map_smul_univ,smul_eq_mul]
def shapeB {H d:ℕ} (h:State H d) (i:Fin H):Fin (d+2):=
 ⟨parts h i,by have:=ZcH h i; omega⟩
def zeros {H d:ℕ} (h:State H d):ℕ:=H-ZaP h 0
lemma Zdd {H d:ℕ} (h g:State H d) (v:ℕ) (hv:v≤ zeros g):
  (∀ i,shapeB h i∈ ZcU g v i)↔ Zbh h g∧ v=min (zeros g) (zeros h):=by
 constructor
 ·intro hb
  have hs:Zbh h g:=(ZcK h g).mpr fun i=>
   ZcX g v i (shapeB h i) (hb i)
  refine ⟨hs,ZaY (d:=H) (hv.trans (Nat.sub_le ..))
   ((min_le_left _ _).trans (Nat.sub_le ..)) fun i=> ?_⟩
  rw [lt_min_iff]
  by_cases hi:i.val < zeros g
  ·have ha:=(ZcJ g i).2 hi
   have he:shapeB h i=ZcT d i.val v:=by simpa [ZcU,ha] using hb i
   have hh:=congrArg Fin.val he
   change parts h i=(if i.val < v then 0 else 1) at hh
   rw [and_iff_right hi]
   change i.val < v↔ i.val < H-ZaP h 0
   rw [← ZcJ h i,hh]
   split_ifs <;> simp_all
  ·exact iff_of_false (fun hp=> hi (hp.trans_le hv)) (fun hp=> hi hp.1)
 ·rintro ⟨hs,rfl⟩ i
  have hb:=(ZcK h g).mp hs i
  by_cases ha:parts g i=0
  ·rw [ZcU,if_pos ha,Finset.mem_singleton]
   apply Fin.ext
   change parts h i=(if i.val < min (zeros g) (zeros h) then 0 else 1)
   have hgi:=(ZcJ g i).mp ha
   by_cases hi:i.val < min (zeros g) (zeros h)
   ·rw [if_pos hi]
    exact (ZcJ h i).mpr ((lt_min_iff.mp hi).2)
   ·rw [if_neg hi]
    have hneq:parts h i≠ 0:=fun h0=> hi (lt_min_iff.mpr ⟨hgi,(ZcJ h i).mp h0⟩)
    omega
  ·rw [ZcU,if_neg ha,Finset.mem_Iic]
   exact hb
lemma Zde {α:Type*} (s:ℕ) (T:Finset α) (f:α→ ℤ):
  (∏ a∈ T,qInt s (f a))=qInt s (∑ a∈ T,f a):=by
 classical
 induction T using Finset.induction_on with
 | empty=> simp [Zap]
 | @insert a S ha ih=> rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,Zaq]
def Zdf {H d:ℕ} (s:ℕ) (y:Zao) (h g:State H d):Zao:=
 y^(∑ r,Zbi h g r)*
  qInt s (∑ r:Fin d,(r.val+1)*Zbi h g r)
lemma Zdg {H d:ℕ} (s:ℕ) (y:Zao) (h g:State H d)
  (hv:Zbh h g):
  (∏ i:Fin H,ZcV s y g i (shapeB h i))=Zdf s y h g:=by
 let T:=Finset.univ.filter (fun i:Fin H=> 0 < parts g i∧ parts h i≤ parts g i)
 let S:=(Finset.univ:Finset (Fin d)).image (fun r=> r.val+1)
 have hW (i:Fin H):ZcV s y g i (shapeB h i)=
   if 0 < parts g i∧ parts h i≤ parts g i then y*qInt s (parts g i) else 1:=by
  by_cases ha:parts g i=0
  ·simp [ZcV,ha]
  ·by_cases hb:parts h i≤ parts g i
   ·have hn:shapeB h i≠ ZcS g i:=by
     intro he
     have hh:=congrArg Fin.val he
     change parts h i=parts g i+1 at hh
     omega
    simp [ZcV,ha,hn,hb,Nat.pos_of_ne_zero ha]
   ·have he:shapeB h i=ZcS g i:=Fin.ext (by
     have:=(ZcK h g).mp hv i
     change parts h i=parts g i+1
     omega)
    simp [ZcV,he,hb]
 have hmap (i:Fin H) (hi:i∈ T):parts g i∈ S:=by
  have hi':=(Finset.mem_filter.mp hi).2.1
  let r:Fin d:=⟨parts g i-1,by have:=ZcH g i; omega⟩
  exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,by change parts g i-1+1=parts g i; omega⟩
 have hb (r:Fin d):(T.filter fun i=> parts g i=r.val+1).card=Zbi h g r:=by
  rw [← ZcM hv r]
  congr 1
  ext i
  simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
  omega
 simp_rw [hW]
 rw [← Finset.prod_filter,← Finset.prod_fiberwise_of_maps_to' (s:=T) (t:=S) hmap
  (fun a=> y*qInt s a)]
 simp only [Finset.prod_const]
 rw [show S=Finset.univ.image (fun r:Fin d=> r.val+1) from rfl,
  Finset.prod_image (fun a _ b _ he=> Fin.ext (by omega))]
 simp_rw [hb,mul_pow,Zat]
 rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Zde,Zdf]
 congr 1
lemma Zdh (H d s:ℕ):remOp H d s (ZbQ H d s)=0:=by
 have hn:(ZbQ H d s).coeff (H+d)≠ 0:=by
  rw [ZbQ,Nat.add_comm H d,Polynomial.coeff_X_pow_mul,Zci]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zas _ _)
 change ZbQ H d s-C (_/_)*ZbQ H d s=0
 rw [div_self hn,map_one,one_mul,sub_self]
lemma Zdi {H d s:ℕ} (I:Fin H→ Fin (H+d))
  (b:Fin H→ Fin (d+2)) (hm:Monotone b)
  (hb:∃ i:Fin H,d < (b i).val):
  rowAlt I (remOp H d s) (fun i=> rowF s i.val (b i).val)=0:=by
 obtain ⟨i,hi⟩:=hb
 let j:Fin H:=⟨H-1,by have:=i.isLt; omega⟩
 have hij:i≤ j:=by change i.val≤ H-1; have:=i.isLt; omega
 have hmono:(b i).val≤ (b j).val:=hm hij
 have hb':=(b j).isLt
 have he:(b j).val=d+1:=by omega
 have hj:j.val+1=H:=by change H-1+1=H; have:=i.isLt; omega
 have hrow:rowF s j.val (b j).val=(-qInt s d) • ZbQ H d s:=by
  simp only [rowF,he,Zcm,ZbQ,← hj,pow_succ,smul_eq_C_mul,map_neg]
  ring
 rw [Zcx,Zct]
 apply Matrix.det_eq_zero_of_row_eq_zero j
 intro t
 simp [hrow,Zdh]
lemma Zdj {H d s:ℕ} (I:Fin H→ Fin (H+d))
  (y:Zao) (g:State H d) (v:ℕ) (hv:v≤ zeros g):
  (∑ b∈ retain (fun b:Fin H→ Fin (d+2)=>
   (∀ i,b i∈ ZcU g v i)∧ Monotone b),
   (∏ i:Fin H,ZcV s y g i (b i))*
    rowAlt I (remOp H d s) (fun i=> rowF s i.val (b i).val))=
   ∑ h:State H d,if Zbh h g∧ v=min (zeros g) (zeros h) then
    Zdf s y h g*rowAlt I (remOp H d s) (fun i=> rowF s i.val (parts h i)) else 0:=by
 let S:=retain fun b:Fin H→ Fin (d+2)=>
  (∀ i,b i∈ ZcU g v i)∧ Monotone b
 let T:=S.filter fun b=> ∀ i,(b i).val≤ d
 let U:=(Finset.univ:Finset (State H d)).filter fun h=> Zbh h g∧ v=min (zeros g) (zeros h)
 let F (b:Fin H→ Fin (d+2)):=(∏ i:Fin H,ZcV s y g i (b i))*
  rowAlt I (remOp H d s) (fun i=> rowF s i.val (b i).val)
 have hT:T=U.image shapeB:=by
  ext b
  simp only [T,S,U,Finset.mem_filter,Zcw,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  ·intro ⟨⟨hc,hm⟩,hb⟩
   have hmono:Monotone (fun i=> (b i).val):=fun i j hij=> hm hij
   obtain ⟨h,he⟩:=ZcO (fun i=> (b i).val) hmono hb
   have hb':shapeB h=b:=funext fun i=> Fin.ext (congrFun he i)
   exact ⟨h,(Zdd h g v hv).mp (hb' ▸ hc),hb'⟩
  ·rintro ⟨h,hh,rfl⟩
   exact ⟨⟨(Zdd h g v hv).mpr hh,ZcG h⟩,ZcH h⟩
 have hI:Function.Injective (shapeB:State H d→ Fin H→ Fin (d+2)):=by
  intro h h' hh
  exact ZcN (funext fun i=> congrArg Fin.val (congrFun hh i))
 change (∑ b∈ S,F b)=_
 have hsub:T ⊆ S:=Finset.filter_subset _ _
 rw [← Finset.sum_subset hsub,hT,Finset.sum_image hI.injOn]
 ·unfold U
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hval:Zbh h g∧ v=min (zeros g) (zeros h)
  ·simp only [if_pos hval]
   exact congrArg (fun a:Zao=> a*rowAlt I (remOp H d s)
    (fun i=> rowF s i.val (parts h i))) (Zdg s y h g hval.1)
  ·simp [hval]
 ·intro b hb hn
  have hh:∃ i:Fin H,d < (b i).val:=by
   contrapose! hn
   exact Finset.mem_filter.mpr ⟨hb,hn⟩
  simp only [F,Zdi I b ((Zcw _ _).mp hb).2 hh,mul_zero]
def Zdk {H d:ℕ} (g:State H d):Finset (Fin (H+1)):=
 Finset.univ.filter fun v=> v.val≤ zeros g
lemma Zdl {H d s:ℕ} (y:Zao) (h g:State H d) (m:Zao):
  (∑ v∈ Zdk g,geom y v.val*
   (if Zbh h g∧ v.val=min (zeros g) (zeros h) then
    Zdf s y h g*m else 0))=Zbk s y h g*m:=by
 by_cases hv:Zbh h g
 ·have hc:min (zeros g) (zeros h)=Zbj h g:=by
   unfold zeros Zbj
   omega
  let u:Fin (H+1):=⟨min (zeros g) (zeros h),Nat.lt_succ_of_le
   ((min_le_left _ _).trans (Nat.sub_le H (ZaP g 0)))⟩
  have hu:u∈ Zdk g:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,min_le_left _ _⟩
  have hu' (v:Fin (H+1)):v.val=min (zeros g) (zeros h)↔ v=u:=
   ⟨fun he=> Fin.ext (show v.val=u.val from he),fun he=> congrArg Fin.val he⟩
  simp only [hv,true_and,hu',mul_ite,mul_zero,Finset.sum_ite_eq',if_pos hu,Zbk,if_true]
  change geom y (min (zeros g) (zeros h))*(Zdf s y h g*m)=_
  rw [hc]
  unfold geom Zdf
  ring
 ·simp [hv,Zbk]
lemma Zdm {H d s:ℕ} (I:Fin H→ Fin (H+d))
  (y:Zao) (g:State H d):
  rowAlt I (remOp H d s) (fun i=> rowAct s y i.val (parts g i))=
   ∑ h:State H d,Zbk s y h g*rowAlt I (remOp H d s) (fun i=> rowF s i.val (parts h i)):=by
 let A:=rowAlt I (remOp H d s)
 let R (i:Fin H):=rowAct s y i.val (parts g i)
 let V (v:Fin (H+1)) (i:Fin H):=
  if i.val < zeros g then rowF s i.val (if i.val < v.val then 0 else 1) else R i
 let M (h:State H d):=A (fun i=> rowF s i.val (parts h i))
 let Q (v:Fin (H+1)) (h:State H d):=
  if Zbh h g∧ v.val=min (zeros g) (zeros h) then Zdf s y h g*M h else 0
 change A R=∑ h:State H d,Zbk s y h g*M h
 have h0:A R=∑ v∈ Zdk g,geom y v.val*A (V v):=
  ZcR I (remOp H d s) s (zeros g) (Nat.sub_le H (ZaP g 0)) y R
   (fun i hi=> by dsimp only [R]; rw [(ZcJ g i).mpr hi])
 have h1 (v:Fin (H+1)) (hv:v∈ Zdk g):A (V v)=∑ h:State H d,Q v h:=by
  have he:V v=(fun i=> if parts g i=0 then rowF s i.val (if i.val < v.val then 0 else 1)
    else R i):=by
   funext i
   have hi:parts g i=0↔ i.val < zeros g:=ZcJ g i
   simp only [V,hi]
  rw [he]
  exact (Zdc I (remOp H d s) s y g v.val).trans
   (Zdj I y g v.val (Finset.mem_filter.mp hv).2)
 calc
  A R=∑ v∈ Zdk g,geom y v.val*A (V v):=h0
  _=∑ v∈ Zdk g,geom y v.val*∑ h:State H d,Q v h:=
   Finset.sum_congr rfl fun v hv=> congrArg (geom y v.val*·) (h1 v hv)
  _=∑ h:State H d,∑ v∈ Zdk g,geom y v.val*Q v h:=by
   simp_rw [Finset.mul_sum]
   rw [Finset.sum_comm]
  _=_:=Finset.sum_congr rfl fun h _=> Zdl y h g (M h)
lemma Zdn {H d s:ℕ} (h:State H d) (i:Fin H):
  remOp H d s (rowF s i.val (parts h i))=rowF s i.val (parts h i):=by
 let p:=rowF s i.val (parts h i)
 have hp:p.natDegree < H+d:=by
  apply (natDegree_mul_le_of_le (natDegree_X_pow _).le (Zcj _ _)).trans_lt
  have:=ZcH h i
  have:=i.isLt
  omega
 change p-C (p.coeff (H+d)/_)*_=p
 rw [coeff_eq_zero_of_natDegree_lt hp]
 simp
lemma Zdo {H d s:ℕ} (_hs:0 < s) (y:Zao):
  gauge (H:=H) (d:=d) s y*ZbO s=ZbO s*Zbk s y:=by
 ext h g:1
 let I:=(Zba h).val
 rw [Zcv]
 change qInt s (-(H:ℤ)*d.choose 2)*
  rowAlt I (remOp H d s) (fun i=> rowAct s y i.val (parts g i))=_
 rw [Zdm,Finset.mul_sum,Matrix.mul_apply]
 apply Finset.sum_congr rfl
 intro j _
 rw [Zcx]
 simp_rw [Zdn]
 change _*(_*(Matrix.submatrix (phi s j) id I).det)=
  _*(Matrix.submatrix (phi s j) id I).det*_
 ring
end GaugeProof
lemma Zdp {H d s:ℕ} (g:State H d) (i:Fin H) (j:Fin (H+d))
  (h:(Zba g).val i < j):phi s g i j=0:=by
 have hj:ZaU g i.rev+i.val < j.val:=h
 rw [phi,Polynomial.coeff_X_pow_mul',if_pos (by omega)]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcj _ _).trans_lt (by omega))
lemma Zdq {H d s:ℕ} (g:State H d) (i:Fin H):
  phi s g i ((Zba g).val i)≠ 0:=by
 change ((Polynomial.X^i.val)*ZbN s (ZaU g i.rev)).coeff
  (ZaU g i.rev+i.val)≠ 0
 rw [Polynomial.coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_right,Zck]
 exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zas _ _)
lemma Zdr {H d s:ℕ} (h g:State H d) (i:Fin H)
  (hi:(Zba g).val i < (Zba h).val i):ZbO s h g=0:=by
 have hdet:((phi s g).submatrix id (Zba h).val).det=0:=by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hp:∃ j,i≤ j∧ σ j≤ i:=by
   by_contra! hp
   have hsubset:(Finset.Ici i).image σ ⊆ Finset.Ioi i:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_Ioi.mpr (hp k (Finset.mem_Ici.mp hk))
   have hcard:=Finset.card_le_card hsubset
   rw [Finset.card_image_of_injective _ σ.injective] at hcard
   have hlt:Finset.Ioi i ⊂ Finset.Ici i:=by
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.Ioi_subset_Ici_self,fun heq=> by
     have hm:i∈ Finset.Ici i:=Finset.mem_Ici.mpr le_rfl
     exact (lt_irrefl i) (Finset.mem_Ioi.mp (heq ▸ hm:i∈ Finset.Ioi i))⟩
   exact (not_le_of_gt (Finset.card_lt_card hlt)) hcard
  obtain ⟨j,hij,hji⟩:=hp
  have hz:((phi s g).submatrix id (Zba h).val) (σ j) j=0:=by
   exact Zdp g (σ j) _ (lt_of_le_of_lt ((Zba g).prop.monotone hji)
    (lt_of_lt_of_le hi ((Zba h).prop.monotone hij)))
  have hpzero:(∏ k:Fin H,((phi s g).submatrix id (Zba h).val) (σ k) k)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hz
  rw [hpzero,smul_zero]
 simp [ZbO,hdet]
lemma Zds {H d s:ℕ} (h:State H d):ZbO s h h≠ 0:=by
 let B:=(phi s h).submatrix id (Zba h).val
 have htri:B.IsLowerTriangular:=by
  intro i j hij
  exact Zdp h i _ ((Zba h).prop hij)
 change qInt s (-(H:ℤ)*d.choose 2)*B.det≠ 0
 rw [B.det_of_isLowerTriangular htri]
 exact mul_ne_zero (Zas _ _) (Finset.prod_ne_zero_iff.mpr
  (fun i _=> Zdq h i))
lemma Zdt {H d s:ℕ} (_hs:0 < s):
  (ZbO (H:=H) (d:=d) s).det≠ 0:=by
 rw [Matrix.det_apply,Finset.sum_eq_single (1:Equiv.Perm (State H d))]
 ·simp only [Equiv.Perm.sign_one,Equiv.Perm.one_apply,one_smul]
  exact Finset.prod_ne_zero_iff.mpr (fun h _=> Zds h)
 ·intro σ _ hσ
  suffices ∃ g i,(Zba g).val i < (Zba (σ g)).val i from by
   obtain ⟨g,i,hi⟩:=this
   have hz:(∏ a:State H d,ZbO s (σ a) a)=0:=
    Finset.prod_eq_zero (Finset.mem_univ g) (Zdr (s:=s) (σ g) g i hi)
   rw [hz,smul_zero]
  by_contra! h
  obtain ⟨g,hg⟩:∃ g,σ g≠ g:=by
   by_contra! hfix
   exact hσ (Equiv.ext hfix)
  have hne:(Zba (σ g)).val≠ (Zba g).val:=
   fun heq=> hg (Zbe.injective (Subtype.ext heq))
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
  let w (a:State H d):=((Zba a).val i).val
  have hle (a:State H d):w (σ a)≤ w a:=h a i
  have hlt:w (σ g) < w g:=lt_of_le_of_ne (hle g) (fun heq=> hi (Fin.ext heq))
  exact (ne_of_lt (Finset.sum_lt_sum (fun a _=> hle a) ⟨g,Finset.mem_univ g,hlt⟩))
   (Equiv.sum_comp σ w)
 ·simp
lemma Zdu {H d s:ℕ} (hs:0 < s):
  IsUnit (ZbO (H:=H) (d:=d) s).det:=
 isUnit_iff_ne_zero.mpr (Zdt hs)
lemma Zdv {H d s:ℕ} (hs:0 < s) (y:Zao):
  Zbk (H:=H) (d:=d) s y*(ZbO s)⁻¹=(ZbO s)⁻¹*gauge s y:=by
 let B:=ZbO (H:=H) (d:=d) s
 let K:=gauge (H:=H) (d:=d) s y
 let T:=Zbk (H:=H) (d:=d) s y
 change T*B⁻¹=B⁻¹*K
 calc
  _=B⁻¹*(B*T)*B⁻¹:=by rw [Matrix.nonsing_inv_mul_cancel_left _ _ (Zdu hs)]
  _=B⁻¹*(K*B)*B⁻¹:=by rw [Zdo hs]
  _=_:=by rw [← Matrix.mul_assoc B⁻¹ K B,Matrix.mul_nonsing_inv_cancel_right _ _ (Zdu hs)]
lemma Zdw (s d:ℕ) (a:ℤ):
  (newton s d).eval (qInt s a)=ZbX s a d:=by
 change Polynomial.evalRingHom (qInt s a) (newton s d)=_
 simp [newton,ZbX,← Zaq,add_comm]
lemma Zdx (s d:ℕ) (a:ℤ):
  (∑ i∈ Finset.range (d+1),(newton s d).coeff i*qInt s (a*i))=ZbX s a d:=by
 simp_rw [← Zat]
 rw [← Zdw,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Zcg s d))]
def point (s α j:ℕ):Zao:=qInt s (-(j:ℤ))+qInt s (α+j:ℕ)
lemma Zdy (s α j:ℕ):
  point s α j-point s α 0=
   qInt s (-(j:ℤ))*(1-qInt s j)*(1-qInt s (α+j:ℕ)):=by
 have h₁:qInt s (-(j:ℤ))*qInt s j=1:=by rw [← Zaq,neg_add_cancel,Zap]
 have h₂:qInt s (-(j:ℤ))*qInt s (α+j:ℕ)=qInt s α:=by
  rw [← Zaq,Nat.cast_add]
  congr 1
  ring
 calc
  _=(qInt s (-(j:ℤ))-1)*(1-qInt s (α+j:ℕ)):=by
   rw [sub_mul,mul_sub,mul_one,h₂,one_mul]
   simp only [point,Nat.add_zero,Nat.cast_zero,neg_zero,Zap]
   ring
  _=_:=by
   congr 1
   rw [mul_sub,mul_one,h₁]
lemma Zdz (s α a b:ℕ):
  point s α b-point s α a=
   qInt s (-(b:ℤ))*(1-qInt s ((b:ℤ)-a))*(1-qInt s (α+a+b:ℕ)):=by
 have h₁:qInt s (-(b:ℤ))*qInt s ((b:ℤ)-a)=qInt s (-(a:ℤ)):=by
  rw [← Zaq]; congr 1; ring
 have h₂:qInt s (-(b:ℤ))*qInt s (α+a+b:ℕ)=qInt s (α+a:ℕ):=by
  rw [← Zaq]; congr 1; push_cast; ring
 have h₃:qInt s (-(a:ℤ))*qInt s (α+a+b:ℕ)=qInt s (α+b:ℕ):=by
  rw [← Zaq]; congr 1; push_cast; ring
 calc
  _=(qInt s (-(b:ℤ))-qInt s (-(a:ℤ)))*(1-qInt s (α+a+b:ℕ)):=by
   rw [sub_mul,mul_sub,mul_sub,mul_one,mul_one,h₂,h₃]
   simp only [point]
   ring
  _=_:=by
   congr 1
   rw [mul_sub,mul_one,h₁]
lemma ZdA (s α a:ℕ):point s (α+2) a=qInt s 1*point s α (a+1):=by
 simp only [point,mul_add,← Zaq]
 push_cast
 ring_nf
def ZdB (s α j r:ℕ):Zao:=
 ∑ u∈ Finset.range (r+1),qInt s ((α:ℤ)*u+(2*(u:ℤ)-r)*j)
lemma ZdC {s α j r:ℕ} (hs:0 < s) (hα:0 < α):
  ZdB s α j r=
   (qInt s (-(r:ℤ)*j)-qInt s ((r+1:ℤ)*α+(r+2:ℤ)*j))/
    (1-qInt s (α+2*j:ℕ)):=by
 have hx:=Zav hs (e:=(α+2*j:ℕ)) (by exact_mod_cast
  (show 0 < α+2*j by omega))
 apply (eq_div_iff hx).mpr
 have hsums:ZdB s α j r=
   qInt s (-(r:ℤ)*j)*∑ l∈ Finset.range (r+1),(qInt s (α+2*j:ℕ))^l:=by
  rw [ZdB,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Zat,← Zaq]
  congr 1
  push_cast
  ring
 have geom (x:Zao) (n:ℕ):(∑ l∈ Finset.range n,x^l)*(1-x)=1-x^n:=by
  rw [show 1-x=-(x-1) by ring,mul_neg,geom_sum_mul]
  ring
 rw [hsums,mul_assoc,geom]
 rw [mul_sub,mul_one,Zat,← Zaq]
 congr 2
 push_cast
 ring
lemma ZdD (s α j r:ℕ):
  ZdB s (α+2) j r=qInt s r*ZdB s α (j+1) r:=by
 unfold ZdB
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [← Zaq]
 congr 1
 push_cast
 ring
lemma ZdE (s α j r:ℕ):
  point s α j*ZdB s α j r=ZdB s α j (r+1)+
   (if r=0 then 0 else qInt s α*ZdB s α j (r-1)):=by
 cases r with
 | zero=> simp [point,ZdB,Zap,Finset.sum_range_succ]
 | succ r=>
  rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,point,add_mul]
  unfold ZdB
  rw [Finset.sum_range_succ (n:=r+1+1),Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  have left:(∑ i∈ Finset.range (r+1+1),
    qInt s (-(j:ℤ))*qInt s ((α:ℤ)*i+(2*(i:ℤ)-(r+1:ℕ))*j))=
    ∑ i∈ Finset.range (r+1+1),qInt s ((α:ℤ)*i+(2*(i:ℤ)-(r+1+1:ℕ))*j):=by
   apply Finset.sum_congr rfl
   intro i _
   rw [← Zaq]
   congr 1
   push_cast
   ring
  have right (i:ℕ):
    qInt s (α+j:ℕ)*qInt s ((α:ℤ)*i+(2*(i:ℤ)-(r+1:ℕ))*j)=
     qInt s α*qInt s ((α:ℤ)*i+(2*(i:ℤ)-r)*j):=by
   rw [← Zaq,← Zaq]
   congr 1
   push_cast
   ring
  rw [left,Finset.sum_range_succ (n:=r+1)]
  simp_rw [right]
  have last:qInt s α*qInt s ((α:ℤ)*(r+1:ℕ)+(2*(r+1:ℕ)-(r:ℤ))*j)=
    qInt s ((α:ℤ)*(r+1+1:ℕ)+(2*(r+1+1:ℕ)-(r+1+1:ℕ))*j):=by
   rw [← Zaq]
   congr 1
   push_cast
   ring
  rw [Finset.sum_range_succ (fun i=> qInt s α*
   qInt s ((α:ℤ)*i+(2*(i:ℤ)-r)*j)) (r+1),last]
  ring
lemma ZdF {H d s α j:ℕ} (hs:0 < s) (hα:0 < α):
  (∑ i∈ Finset.range (d+1),(newton s d).coeff i*ZdB s α j (H+i))=
   (qInt s (-(H:ℤ)*j)*ZbX s (-(j:ℤ)) d -
    qInt s ((H+1:ℤ)*α+(H+2:ℤ)*j)*ZbX s (α+j:ℕ) d)/
    (1-qInt s (α+2*j:ℕ)):=by
 have ex₁ (i:ℕ):-(↑(H+i):ℤ)*j=-(H:ℤ)*j+(-(j:ℤ))*i:=by
  push_cast
  ring
 have ex₂ (i:ℕ):((↑(H+i):ℤ)+1)*α+((↑(H+i):ℤ)+2)*j=
   ((H+1:ℤ)*α+(H+2:ℤ)*j)+(↑(α+j):ℤ)*i:=by
  push_cast
  ring
 have fac₁ (i:ℕ):=Zaq s (-(H:ℤ)*j) (-(j:ℤ)*i)
 have fac₂ (i:ℕ):=Zaq s ((H+1:ℤ)*α+(H+2:ℤ)*j) ((↑(α+j):ℤ)*i)
 simp_rw [ZdC hs hα,← mul_div_assoc,mul_sub,ex₁,ex₂,fac₁,fac₂]
 rw [← Finset.sum_div,Finset.sum_sub_distrib]
 have fact (a b:ℤ):
   (∑ i∈ Finset.range (d+1),(newton s d).coeff i*(qInt s a*qInt s (b*i)))=
    qInt s a*ZbX s b d:=by
  rw [← Zdx,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=> by ring)
 rw [fact,fact]
lemma ZdG {s α j r:ℕ}:
  (((s:ℤ)*(-(r:ℤ)*j):ℤ):WithTop ℤ)≤ (ZdB s α j r).orderTop:=by
 apply Zay
 intro u _
 rw [Zar,WithTop.coe_le_coe]
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
 have h:(0:ℤ)≤ ((α:ℤ)+2*j)*u:=by positivity
 linarith
def ZdH (H d α a l:ℕ):ℤ:=
 (α:ℤ)*(H+1)*l+(H+1:ℤ)*(d*l^2+2*a*l)+
  (a+d*l).choose 2-a.choose 2
def ZdI (H d s α a l:ℕ):Zao:=
 let j:=a+d*l
 (-1:Zao)^(d*l)*qInt s (ZdH H d α a l)*
  ((1-qInt s (α+2*j:ℕ))/(1-qInt s (α+2*a:ℕ)))*
  (ZbX s (α+a:ℕ) (d*l)/ZbX s (a+1:ℕ) (d*l))
lemma ZdJ (a b:ℕ):(a+b).choose 2=a.choose 2+a*b+b.choose 2:=by
 induction b with
 | zero=> simp
 | succ b ih=>
  rw [Nat.add_succ,Nat.choose_succ_succ (a+b) 1,Nat.choose_succ_succ b 1,
   Nat.choose_one_right,Nat.choose_one_right,Nat.mul_succ,ih]
  simp only [show Nat.succ 1=2 by rfl]
  omega
lemma ZdK (d:ℕ):2*(d.choose 2:ℤ)=(d:ℤ)*(d-1):=by
 induction d with
 | zero=> norm_num
 | succ d ih=>
  rw [Nat.choose_succ_succ d 1,Nat.choose_one_right]
  push_cast
  nlinarith
lemma ZdL (H d α a l:ℕ):
  ZdH H d α a (l+1)=ZdH H d α a l+
   ((H+1:ℤ)*(α+d)+(2*H+2+d:ℤ)*(a+d*l)+d.choose 2):=by
 unfold ZdH
 rw [show a+d*(l+1)=a+d*l+d by ring,ZdJ]
 push_cast
 ring
lemma ZdM {H d s α a l:ℕ} (hs:0 < s) (hα:0 < α):
  let j:=a+d*l
  ZdI H d s α a (l+1)=
   ZdI H d s α a l*
    ((-1:Zao)^d*qInt s
     ((H+1:ℤ)*(α+d)+(2*H+2+d:ℤ)*j+d.choose 2))*
    ((1-qInt s (α+2*(j+d):ℕ))/(1-qInt s (α+2*j:ℕ)))*
    (ZbX s (α+j:ℕ) d/ZbX s (j+1:ℕ) d):=by
 dsimp only
 rw [ZdI,ZdL,Zaq,Nat.mul_succ,pow_add,Zca,
  Zca,ZdI]
 have ex₁:((↑(α+a):ℤ)+(↑(d*l):ℤ))=(↑(α+(a+d*l)):ℤ):=by
  push_cast
  ring
 have ex₂:((↑(a+1):ℤ)+(↑(d*l):ℤ))=(↑(a+d*l+1):ℤ):=by
  push_cast
  ring
 rw [ex₁,ex₂]
 have h₁:1-qInt s (α+2*a:ℕ)≠ 0:=Zav hs (by omega)
 have h₂:1-qInt s (α+2*(a+d*l):ℕ)≠ 0:=Zav hs (by omega)
 have h₃:=Zcd hs (a:=(a+1:ℕ)) (by omega) (d*l)
 have h₄:=Zcd hs (a:=(a+d*l+1:ℕ)) (by omega) d
 simp only [Nat.cast_add,Nat.cast_mul] at h₁ h₂ h₃ h₄ ⊢
 field_simp [h₁,h₂,h₃,h₄]
 ring
lemma ZdN (H d α a l:ℕ):
  ZdH H d (α+2) a l+(d*l:ℕ)=ZdH H d α (a+1) l:=by
 unfold ZdH
 rw [show a+1+d*l=a+d*l+1 by ring,Nat.choose_succ_succ' (a+d*l) 1,
  Nat.choose_succ_succ' a 1,Nat.choose_one_right,Nat.choose_one_right]
 push_cast
 ring
lemma ZdO {H d s α a l:ℕ} (hs:0 < s):
  ZdI H d s (α+2) a l*(point s α (a+1)-point s α 0)=
   ZdI H d s α (a+1) l*(point s α (a+d*l+1)-point s α 0):=by
 let L:=d*l
 let j:=a+L
 have eqExp:ZdH H d (α+2) a l-(a+1:ℕ)=
   ZdH H d α (a+1) l-(j+1:ℕ):=by
  have h:=ZdN H d α a l
  dsimp [j,L]
  push_cast at h ⊢
  omega
 have ha:ZbX s (a+1:ℕ) L≠ 0:=Zcd hs (by omega) L
 have hb:ZbX s (a+2:ℕ) L≠ 0:=Zcd hs (by omega) L
 have hden:(1-qInt s (a+1:ℕ))/ZbX s (a+1:ℕ) L=
   (1-qInt s (j+1:ℕ))/ZbX s (a+2:ℕ) L:=by
  have h:=Zcb s (a+1:ℕ) L
  rw [show (↑(a+1):ℤ)+1=↑(a+2) by omega,
   show (↑(a+1):ℤ)+L=↑(j+1) by dsimp [j]; omega] at h
  field_simp [ha,hb]
  simpa only [mul_comm] using h
 have hnum:ZbX s (α+a+2:ℕ) L*(1-qInt s (α+(a+1):ℕ))=
   ZbX s (α+(a+1):ℕ) L*(1-qInt s (α+(j+1):ℕ)):=by
  have h:=Zcb s (α+(a+1):ℕ) L
  dsimp [j]
  push_cast at h ⊢
  ring_nf at h ⊢
  exact h
 have hscale:=congrArg (qInt s) eqExp
 simp only [sub_eq_add_neg,Zaq s (ZdH H d (α+2) a l),
  Zaq s (ZdH H d α (a+1) l)] at hscale
 let common:=((-1:Zao)^L)*
  (qInt s (ZdH H d (α+2) a l)*qInt s (-(a+1:ℕ):ℤ))*
   ((1-qInt s (α+2*(j+1):ℕ))/(1-qInt s (α+2*(a+1):ℕ)))
 calc
  _=common*(ZbX s (α+a+2:ℕ) L*(1-qInt s (α+(a+1):ℕ)))*
    ((1-qInt s (a+1:ℕ))/ZbX s (a+1:ℕ) L):=by
   rw [ZdI,Zdy]
   dsimp [common,j,L]
   push_cast
   ring
  _=common*(ZbX s (α+(a+1):ℕ) L*(1-qInt s (α+(j+1):ℕ)))*
    ((1-qInt s (j+1:ℕ))/ZbX s (a+2:ℕ) L):=by rw [hnum,hden]
  _=_:=by
   rw [ZdI,Zdy]
   dsimp only [common]
   rw [hscale]
   dsimp [j,L]
   push_cast
   ring
lemma ZdP (H d α a l m:ℕ):
  ZdH H d α a l+ZdH H d α (a+d*l) m=ZdH H d α a (l+m):=by
 unfold ZdH
 rw [show a+d*(l+m)=a+d*l+d*m by ring]
 push_cast
 ring
lemma ZdQ {H d s α a l m:ℕ} (hs:0 < s) (hα:0 < α):
  ZdI H d s α a l*ZdI H d s α (a+d*l) m=ZdI H d s α a (l+m):=by
 dsimp only [ZdI]
 rw [← ZdP,Zaq s (ZdH H d α a l)]
 simp only [Nat.mul_add d l m,pow_add]
 rw [Zca,Zca,show a+(d*l+d*m)=a+d*l+d*m by ring]
 have h₁:1-qInt s (α+2*a:ℕ)≠ 0:=Zav hs (by omega)
 have h₂:1-qInt s (α+2*(a+d*l):ℕ)≠ 0:=Zav hs (by omega)
 have h₃:=Zcd hs (a:=(a+1:ℕ)) (by omega) (d*l)
 have h₄:=Zcd hs (a:=(a+d*l+1:ℕ)) (by omega) (d*m)
 have hx:(↑(α+a):ℤ)+↑(d*l)=↑(α+(a+d*l)):=by push_cast; ring
 have hy:(↑(a+1):ℤ)+↑(d*l)=↑(a+d*l+1):=by push_cast; ring
 rw [hx,hy]
 field_simp [h₁,h₂,h₃,h₄]
lemma ZdR {H d s α a l:ℕ} (hs:0 < s) (hα:0 < α):
  ZdI H d s α a l≠ 0:=by
 unfold ZdI
 apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Zas _ _)) ?_) ?_
 ·exact div_ne_zero (Zav hs (by omega)) (Zav hs (by omega))
 ·exact div_ne_zero (Zcd hs (by omega) _) (Zcd hs (by omega) _)
lemma ZdS {H d s α a l:ℕ} (hs:0 < s) (hα:0 < α):
  (ZdI H d s α a l).orderTop=(((s:ℤ)*ZdH H d α a l:ℤ):WithTop ℤ):=by
 have hi (j:ℕ):(1-qInt s (α+2*j:ℕ)).orderTop=0:=
  Zau hs (by exact_mod_cast (show 0 < α+2*j by omega))
 have hn:(ZbX s (α+a:ℕ) (d*l)).orderTop=0:=
  Zcc hs (by exact_mod_cast (show 0 < α+a by omega)) _
 have hd:(ZbX s (a+1:ℕ) (d*l)).orderTop=0:=
  Zcc hs (by exact_mod_cast Nat.succ_pos a) _
 unfold ZdI
 simp only [div_eq_mul_inv,HahnSeries.orderTop_mul,Zar,hi,hn,Zaw (hi a),
  Zaw hd,Zax (by rw [HahnSeries.orderTop_neg,HahnSeries.orderTop_one])]
 simp
def ZdT (H d s α a r l:ℕ):Zao:=
 ZdI H d s α a l*ZdB s α (a+d*l) r
def ZdU (d a r:ℕ):ℤ:=(d:ℤ)*((r:ℤ)+1)^2+r*a
lemma ZdV (H d α a l:ℕ):
  (d:ℤ)*(l:ℤ)^2≤ ZdH H d α a l:=by
 have hc:a.choose 2≤ (a+d*l).choose 2:=Nat.choose_le_choose 2 (Nat.le_add_right _ _)
 have hc':(a.choose 2:ℤ)≤ (a+d*l).choose 2:=by exact_mod_cast hc
 have hd:(0:ℤ)≤ (d:ℤ)*(l:ℤ)^2:=by positivity
 have h₁:(d:ℤ)*(l:ℤ)^2≤ (H+1:ℤ)*((d:ℤ)*(l:ℤ)^2):=
  le_mul_of_one_le_left hd (by omega)
 have h₂:(0:ℤ)≤ (H+1:ℤ)*(2*(a:ℤ)*l):=by positivity
 have h₃:(0:ℤ)≤ (α:ℤ)*(H+1)*l:=by positivity
 unfold ZdH
 linarith
lemma ZdW {H d α a r:ℕ} (hd:0 < d) (l:ℕ):
  (l:ℤ)-ZdU d a r≤ ZdH H d α a l-(r:ℤ)*(a+d*l:ℕ):=by
 have h₁:(l:ℤ)≤ (l:ℤ)^2-(r:ℤ)*l+((r:ℤ)+1)^2:=by
  have hh:(0:ℤ)≤ (l:ℤ)*((r:ℤ)+1):=by positivity
  nlinarith [sq_nonneg ((l:ℤ)-((r:ℤ)+1))]
 have h₂:=mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg d)
 have h₃:(l:ℤ)≤ (d:ℤ)*l:=
  le_mul_of_one_le_left (Int.natCast_nonneg l) (by omega)
 have h₄:=ZdV H d α a l
 unfold ZdU
 push_cast
 linarith
lemma ZdX {H d s α a r:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (l:ℕ):
  ((((s:ℤ)*((l:ℤ)-ZdU d a r)):ℤ):WithTop ℤ)≤
   (ZdT H d s α a r l).orderTop:=by
 rw [ZdT,HahnSeries.orderTop_mul,ZdS hs hα]
 refine le_trans ?_ (add_le_add_right ZdG _)
 rw [← WithTop.coe_add,WithTop.coe_le_coe,← mul_add]
 exact mul_le_mul_of_nonneg_left (by simpa [neg_mul,sub_eq_add_neg] using
  (ZdW (H:=H) (α:=α) (a:=a) (r:=r) hd l)) (Int.natCast_nonneg s)
lemma ZdY {H d s α a r:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α):
  Set.IsPWO (⋃ l:ℕ,(ZdT H d s α a r l).support)∧
   ∀ e,{l:ℕ | (ZdT H d s α a r l).coeff e≠ 0}.Finite:=by
 let C:=ZdU d a r
 have low {e:ℤ} {l:ℕ} (he:(ZdT H d s α a r l).coeff e≠ 0):
   (s:ℤ)*((l:ℤ)-C)≤ e:=by
  exact_mod_cast (le_trans (ZdX hd hs hα l)
   (HahnSeries.orderTop_le_of_coeff_ne_zero he))
 refine ⟨BddBelow.isWF ⟨-(s:ℤ)*C,?_⟩ |>.isPWO,?_⟩
 ·intro e he
  obtain ⟨l,hl⟩:=Set.mem_iUnion.mp he
  have h₁:=low (show (ZdT H d s α a r l).coeff e≠ 0 from hl)
  have h₂:(0:ℤ)≤ (s:ℤ)*l:=by positivity
  change -(s:ℤ)*C≤ e
  linarith
 ·intro e
  refine (Set.finite_Iic (e+(s:ℤ)*C).toNat).subset ?_
  intro l hl
  have h₁:=low hl
  have h₂:(l:ℤ)≤ (s:ℤ)*l:=
   le_mul_of_one_le_left (Int.natCast_nonneg l) (by omega)
  have h₃:(l:ℤ)≤ e+(s:ℤ)*C:=by linarith
  change l≤ (e+(s:ℤ)*C).toNat
  omega
def ZdZ (H d s α a r:ℕ) (hd:0 < d) (hs:0 < s) (hα:0 < α):
  HahnSeries.SummableFamily ℤ ℚ ℕ:=
 HahnSeries.SummableFamily.mk (ZdT H d s α a r)
  (ZdY hd hs hα).1 (ZdY hd hs hα).2
def moment (H d s α a r:ℕ) (hd:0 < d) (hs:0 < s) (hα:0 < α):Zao:=
 (ZdZ H d s α a r hd hs hα).hsum
def Zea (H d s α:ℕ) (hd:0 < d) (hs:0 < s) (hα:0 < α):
  Matrix (Fin d) (Fin (H+d)) Zao:=
 fun a r=> moment H d s α a.val r.val hd hs hα
def Zeb (H d s α j:ℕ):Zao:=
 qInt s (-(H+d:ℤ)*j)*ZbX s ((j:ℤ)+1-d) d/
  (1-qInt s (α+2*j:ℕ))
def Zec (H d s α a l:ℕ):Zao:=
 ZdI H d s α a l*Zeb H d s α (a+d*l)
lemma Zed {H d s α a:ℕ} (ha:a < d):Zeb H d s α a=0:=by
 have h:ZbX s ((a:ℤ)+1-d) d=0:=by
  apply Finset.prod_eq_zero (i:=d-1-a) (Finset.mem_range.mpr (by omega))
  rw [show (a:ℤ)+1-d+(↑(d-1-a):ℤ)=0 by omega,Zap,sub_self]
 simp [Zeb,h]
lemma Zee (H d s α j:ℕ):
  Zeb H d s α j=
   ((-1:Zao)^d*qInt s (-(d.choose 2:ℤ))*
    (qInt s (-(H:ℤ)*j)*ZbX s (-(j:ℤ)) d))/(1-qInt s (α+2*j:ℕ)):=by
 rw [Zeb,Zcf s _ d]
 rw [show 1-((j:ℤ)+1-d)-d=-(j:ℤ) by ring]
 have hexp:-(d.choose 2:ℤ)+-(H:ℤ)*j=
   -(H+d:ℤ)*j+((d:ℤ)*((j:ℤ)+1-d)+d.choose 2):=by
  nlinarith [ZdK d]
 rw [div_eq_mul_inv,div_eq_mul_inv]
 calc
  _=(-1:Zao)^d*
    (qInt s (-(H+d:ℤ)*j)*qInt s ((d:ℤ)*((j:ℤ)+1-d)+d.choose 2))*
     ZbX s (-(j:ℤ)) d*(1-qInt s (α+2*j:ℕ))⁻¹:=by ring
  _=_:=by rw [← Zaq,← hexp,Zaq]; ring
lemma Zef {H d s α a l:ℕ} (hs:0 < s) (hα:0 < α):
  let j:=a+d*l
  Zec H d s α a (l+1)=
   ZdI H d s α a l*
    (((-1:Zao)^d*qInt s (-(d.choose 2:ℤ))*
     (qInt s ((H+1:ℤ)*α+(H+2:ℤ)*j)*ZbX s (α+j:ℕ) d))/
      (1-qInt s (α+2*j:ℕ))):=by
 dsimp only
 let j:=a+d*l
 have hj:a+d*(l+1)=j+d:=by dsimp [j]; ring
 rw [Zec,hj,ZdM hs hα]
 change _=ZdI H d s α a l*
  (((-1:Zao)^d*qInt s (-(d.choose 2:ℤ))*
   (qInt s ((H+1:ℤ)*α+(H+2:ℤ)*j)*ZbX s (α+j:ℕ) d))/
    (1-qInt s (α+2*j:ℕ)))
 rw [Zeb,show (↑(j+d):ℤ)+1-d=(↑(j+1):ℤ) by omega]
 have hexp:-(d.choose 2:ℤ)+((H+1:ℤ)*α+(H+2:ℤ)*j)=
   ((H+1:ℤ)*(α+d)+(2*H+2+d:ℤ)*j+d.choose 2)+
    (-(H+d:ℤ)*(↑(j+d):ℤ)):=by
  push_cast
  nlinarith [ZdK d]
 have h₁:1-qInt s (α+2*j:ℕ)≠ 0:=Zav hs (by omega)
 have h₂:1-qInt s (α+2*(j+d):ℕ)≠ 0:=Zav hs (by omega)
 have h₃:=Zcd hs (a:=(j+1:ℕ)) (by omega) d
 have hmon:qInt s (-(d.choose 2:ℤ))*qInt s ((H+1:ℤ)*α+(H+2:ℤ)*j)=
   qInt s ((H+1:ℤ)*(α+d)+(2*H+2+d:ℤ)*j+d.choose 2)*
    qInt s (-(H+d:ℤ)*(↑(j+d):ℤ)):=by
  simp only [← Zaq,hexp]
 calc
  _=(ZdI H d s α a l*((-1:Zao)^d)*
    (qInt s ((H+1:ℤ)*(α+d)+(2*H+2+d:ℤ)*j+d.choose 2)*
     qInt s (-(H+d:ℤ)*(↑(j+d):ℤ))))*ZbX s (α+j:ℕ) d/
     (1-qInt s (α+2*j:ℕ)):=by
   simp only [j] at h₁ h₂ h₃ ⊢
   field_simp [h₁,h₂,h₃]
  _=_:=by rw [← hmon]; ring
lemma Zeg {H d s α a:ℕ} (hs:0 < s) (hα:0 < α) (l:ℕ):
  ((-1:Zao)^d*qInt s (-(d.choose 2:ℤ)))*
    (∑ i∈ Finset.range (d+1),(newton s d).coeff i*ZdT H d s α a (H+i) l)=
   Zec H d s α a l-Zec H d s α a (l+1):=by
 have hf:(∑ i∈ Finset.range (d+1),(newton s d).coeff i*ZdT H d s α a (H+i) l)=
   ZdI H d s α a l*
    ∑ i∈ Finset.range (d+1),(newton s d).coeff i*ZdB s α (a+d*l) (H+i):=by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=> by unfold ZdT; ring)
 rw [hf,ZdF hs hα,Zef hs hα,Zec,
  Zee]
 simp only [div_eq_mul_inv]
 ring
lemma Zeh {H d s α a:ℕ} (ha:a < d) (hs:0 < s) (hα:0 < α)
  (l:ℕ):(((s:ℤ)*((l:ℤ)-ZdU d a (H+d)):ℤ):WithTop ℤ)≤
   (Zec H d s α a l).orderTop:=by
 by_cases hl:l=0
 ·subst l
  simp [Zec,Zed ha]
 have hx:(0:ℤ) < (↑(a+d*l):ℤ)+1-d:=by
  have hm:d≤ d*l:=Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hl)
  omega
 have hy:(0:ℤ) < (↑(α+2*(a+d*l)):ℤ):=by omega
 rw [Zec,Zeb,div_eq_mul_inv,HahnSeries.orderTop_mul,
  HahnSeries.orderTop_mul,HahnSeries.orderTop_mul,ZdS hs hα,Zar,
  Zcc hs hx,Zaw (Zau hs hy),add_zero,add_zero,
  ← WithTop.coe_add,WithTop.coe_le_coe,← mul_add]
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
 have h:=ZdW (H:=H) (α:=α) (a:=a) (r:=H+d) (Nat.zero_lt_of_lt ha) l
 simpa only [Nat.cast_add,sub_eq_add_neg,neg_mul] using h
lemma Zei {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d):
  (∑ i∈ Finset.range (d+1),(newton s d).coeff i*
   moment H d s α a.val (H+i) hd hs hα)=0:=by
 let c:=((-1:Zao)^d)*qInt s (-(d.choose 2:ℤ))
 let f:HahnSeries.SummableFamily ℤ ℚ ℕ:=
  ∑ i∈ Finset.range (d+1),
   (c*(newton s d).coeff i) • ZdZ H d s α a.val (H+i) hd hs hα
 have hsum:f.hsum=c*∑ i∈ Finset.range (d+1),(newton s d).coeff i*
   moment H d s α a.val (H+i) hd hs hα:=by
  let linearSum:HahnSeries.SummableFamily ℤ ℚ ℕ→ₗ[Zao] Zao:=HahnSeries.SummableFamily.lsum
  change linearSum f=_
  dsimp only [f]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((c*(newton s d).coeff i) • ZdZ H d s α a.val (H+i) hd hs hα).hsum=_
  rw [HahnSeries.SummableFamily.hsum_smul,mul_assoc]
  rfl
 have hterm (l:ℕ):f l=Zec H d s α a.val l-Zec H d s α a.val (l+1):=by
  let evaluate:HahnSeries.SummableFamily ℤ ℚ ℕ→+Zao:=
   { toFun:=fun v=> v l,map_zero':=rfl,map_add':=fun _ _=> rfl }
  change evaluate f=_
  dsimp only [f]
  rw [map_sum,← Zeg hs hα l,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((c*(newton s d).coeff i) • ZdZ H d s α a.val (H+i) hd hs hα) l)=_
  rw [HahnSeries.SummableFamily.smul_apply,HahnSeries.of_symm_smul_of_eq_mul]
  change (c*(newton s d).coeff i)*ZdT H d s α a.val (H+i) l=_
  rw [mul_assoc]
 have hzero:f.hsum=0:=by
  ext e
  let C:=ZdU d a.val (H+d)
  let N:ℕ:=(e+(s:ℤ)*C).toNat+1
  have vanish (l:ℕ) (hl:N≤ l):(Zec H d s α a.val l).coeff e=0:=by
   apply HahnSeries.coeff_eq_zero_of_lt_orderTop
   refine lt_of_lt_of_le ?_ (Zeh a.isLt hs hα l)
   rw [WithTop.coe_lt_coe]
   have h₁:(l:ℤ)≤ (s:ℤ)*l:=le_mul_of_one_le_left (Int.natCast_nonneg l) (by omega)
   have h₂:e+(s:ℤ)*C < l:=by dsimp [N] at hl; omega
   change e < (s:ℤ)*((l:ℤ)-C)
   linarith
  have hfin:{l | (f l).coeff e≠ 0} ⊆ (Finset.range N:Set ℕ):=by
   intro l hl
   by_contra h
   have hN:N≤ l:=by simpa using h
   apply hl
   rw [hterm,HahnSeries.coeff_sub,vanish l hN,vanish (l+1) (by omega),sub_self]
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hfin,HahnSeries.coeff_zero]
  simp only [hterm,HahnSeries.coeff_sub]
  have htel (g:ℕ→ ℚ) (m:ℕ):(∑ l∈ Finset.range m,(g l-g (l+1)))=g 0-g m:=by
   induction m with
   | zero=> simp
   | succ m ih=> rw [Finset.sum_range_succ,ih]; ring
  rw [htel (fun l=> (Zec H d s α a.val l).coeff e) N,vanish N le_rfl]
  simp [Zec,Zed a.isLt]
 have hc:c≠ 0:=mul_ne_zero (pow_ne_zero _ (by norm_num)) (Zas _ _)
 exact (mul_eq_zero.mp (hsum.symm.trans hzero)).resolve_left hc
lemma Zej {H d s α a r l:ℕ} (hs:0 < s):
  (point s α (a+1)-point s α 0)*ZdT H d s (α+2) a r l=
   qInt s r*(point s α (a+d*l+1)-point s α 0)*ZdT H d s α (a+1) r l:=by
 unfold ZdT
 rw [ZdD,show a+1+d*l=a+d*l+1 by ring]
 linear_combination (qInt s r*ZdB s α (a+d*l+1) r)*
  (ZdO (H:=H) (d:=d) (α:=α) (a:=a) (l:=l) hs)
def Zek {d:ℕ} (hd:0 < d) (a:Fin d):Fin d:=
 if h:a.val+1 < d then ⟨a.val+1,h⟩ else ⟨0,hd⟩
def Zel (H d s α:ℕ) (a:Fin d):Zao:=
 (point s α (a.val+1)-point s α 0)*
  if a.val+1 < d then 1 else ZdI H d s α 0 1
lemma Zem {H d s α:ℕ} (hs:0 < s) (hα:0 < α) (a:Fin d):
  Zel H d s α a≠ 0:=by
 rw [Zel,Zdy]
 refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Zas _ _) ?_) ?_) ?_
 ·exact Zav hs (by omega)
 ·exact Zav hs (by omega)
 ·split_ifs
  ·exact one_ne_zero
  ·exact ZdR hs hα
def Zen (H d s α a r:ℕ) (hd:0 < d) (hs:0 < s) (hα:0 < α):
  HahnSeries.SummableFamily ℤ ℚ ℕ:=
 qInt s r • (ZdZ H d s α a (r+1) hd hs hα+
  (if r=0 then 0 else qInt s α • ZdZ H d s α a (r-1) hd hs hα) -
  (1+qInt s α) • ZdZ H d s α a r hd hs hα)
lemma Zeo {H d s α a r:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α)
  (l:ℕ):Zen H d s α a r hd hs hα l=
   qInt s r*(point s α (a+d*l)-point s α 0)*ZdT H d s α a r l:=by
 have hpoint:point s α 0=1+qInt s α:=by simp [point,Zap]
 unfold Zen
 rw [hpoint]
 have hv (r:ℕ):ZdZ H d s α a r hd hs hα l=ZdT H d s α a r l:=rfl
 have eval (x:Zao) (f:HahnSeries.SummableFamily ℤ ℚ ℕ):(x • f) l=x*f l:=
  HahnSeries.of_symm_smul_of_eq_mul
 have sub (f g:HahnSeries.SummableFamily ℤ ℚ ℕ):(f-g) l=f l-g l:=rfl
 simp only [eval,sub,HahnSeries.SummableFamily.add_apply,hv]
 have hrec:=ZdE s α (a+d*l) r
 by_cases h:r=0
 ·simp only [if_pos h,HahnSeries.SummableFamily.zero_apply,add_zero] at hrec ⊢
  simp only [ZdT]
  linear_combination -(qInt s r*ZdI H d s α a l)*hrec
 ·simp only [if_neg h,eval,hv] at hrec ⊢
  simp only [ZdT]
  linear_combination -(qInt s r*ZdI H d s α a l)*hrec
lemma Zep {f g:HahnSeries.SummableFamily ℤ ℚ ℕ}
  (h:∀ l:ℕ,f l=g (l+1)):g.hsum=g 0+f.hsum:=by
 ext e
 obtain ⟨M,hM⟩:=(g.finite_co_support e).bddAbove
 have hg:{l | (g l).coeff e≠ 0} ⊆ (Finset.range (M+1):Set ℕ):=by
  intro l hl
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM hl))
 have hf:{l | (f l).coeff e≠ 0} ⊆ (Finset.range M:Set ℕ):=by
  intro l hl
  change (f l).coeff e≠ 0 at hl
  rw [h] at hl
  exact Finset.mem_range.mpr (hM hl)
 rw [HahnSeries.coeff_add,HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hg,
  HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hf,Finset.sum_range_succ',add_comm]
 congr 1
 exact Finset.sum_congr rfl (fun l _=> by rw [h])
lemma Zeq {f g:HahnSeries.SummableFamily ℤ ℚ ℕ}
  (hz:g 0=0) (h:∀ l:ℕ,f l=g (l+1)):f.hsum=g.hsum:=by
 rw [Zep h,hz,zero_add]
lemma Zer {H d s α r:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d):
  Zel H d s α a*moment H d s (α+2) a.val r hd hs (by omega)=
   (Zen H d s α (Zek hd a).val r hd hs hα).hsum:=by
 let f:=Zel H d s α a • ZdZ H d s (α+2) a.val r hd hs (by omega)
 have hf (l:ℕ):f l=Zel H d s α a*ZdT H d s (α+2) a.val r l:=rfl
 change _=_
 rw [moment,← HahnSeries.SummableFamily.hsum_smul]
 change f.hsum=_
 by_cases h:a.val+1 < d
 ·congr 1
  apply HahnSeries.SummableFamily.ext
  intro l
  rw [hf,Zel,if_pos h,mul_one,Zej hs,Zeo]
  simp only [Zek,dif_pos h]
  rw [show a.val+1+d*l=a.val+d*l+1 by omega]
 ·have ha:a.val+1=d:=by have:=a.isLt; omega
  apply Zeq
  ·rw [Zeo]
   simp [Zek,h]
  ·intro l
   rw [hf,Zel,if_neg h,mul_right_comm,Zej hs,Zeo]
   have hb:=ZdQ (H:=H) (d:=d) (a:=0) (l:=1) (m:=l) hs hα
   have hj:a.val+d*l+1=0+d*(l+1):=by
    rw [show a.val+d*l+1=a.val+1+d*l by omega,ha]
    ring
   have hh:((Zek hd a).val:ℕ)=0:=by simp [Zek,h]
   rw [hh,hj,ha]
   simp only [ZdT,mul_one,zero_add] at hb ⊢
   rw [Nat.add_comm l 1,← hb]
   ring
lemma Zes (H d s:ℕ):
  (ZbQ H d s).coeff (H+d)=(-1:Zao)^d*qInt s (d.choose 2):=by
 rw [ZbQ,Nat.add_comm H d,Polynomial.coeff_X_pow_mul,Zci]
lemma Zet {H d s:ℕ} (y:Zao) {r:ℕ} (hr:r < H+d):
  (ZbR H d s y r).degree < (H+d:ℕ):=by
 apply (Polynomial.degree_lt_iff_coeff_zero _ (H+d)).mpr
 intro i hi
 dsimp only [ZbR]
 rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
 by_cases h:i=H+d
 ·subst i
  have htop:(ZbQ H d s).coeff (H+d)≠ 0:=by
   rw [Zes]
   exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zas _ _)
  rw [div_mul_cancel₀ _ htop,sub_self]
 ·have h₁:(ZbP s y r).coeff i=0:=by
   have h₁:r+1≠ i:=by omega
   have h₂:r-1≠ i:=by omega
   have h₃:r≠ i:=by omega
   rw [ZbP,Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_add]
   split_ifs <;> simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,if_neg (Ne.symm h₁),
    if_neg (Ne.symm h₂),if_neg (Ne.symm h₃),Polynomial.coeff_zero,mul_zero,add_zero,sub_zero]
  have h₂:(ZbQ H d s).coeff i=0:=by
   have hi':H≤ i:=by omega
   rw [ZbQ,Polynomial.coeff_X_pow_mul',if_pos hi']
   exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcg s d).trans_lt (by omega))
  rw [h₁,h₂,mul_zero,sub_zero]
def Zeu (u:ℕ→ Zao):Polynomial Zao→ₗ[Zao] Zao:=
 Polynomial.lsum fun i=> LinearMap.mulRight Zao (u i)
lemma Zev (u:ℕ→ Zao) {n:ℕ} (p:Polynomial Zao)
  (hp:p.degree < n):Zeu u p=∑ i:Fin n,p.coeff i.val*u i.val:=
 (Polynomial.sum_fin _ (fun _=> zero_mul _) hp).symm
lemma Zew (u:ℕ→ Zao) (c:Zao) (n:ℕ):
  Zeu u (Polynomial.C c*Polynomial.X^n)=c*u n:=by
 rw [Polynomial.C_mul_X_pow_eq_monomial]
 simp [Zeu,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
def Zex (H d s α:ℕ) (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d):
  Polynomial Zao→ₗ[Zao] Zao:=
 Zeu fun r=> moment H d s α a.val r hd hs hα
lemma Zey {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d)
  (r:ℕ) (c:Zao):
  Zex H d s α hd hs hα a (Polynomial.monomial r c)=
   c*moment H d s α a.val r hd hs hα:=by
 simp [Zex,Zeu,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
lemma Zez {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d)
  (r:ℕ) (c:Zao):
  Zex H d s α hd hs hα a (Polynomial.C c*Polynomial.X^r)=
   c*moment H d s α a.val r hd hs hα:=by
 rw [Polynomial.C_mul_X_pow_eq_monomial,Zey]
lemma ZeA {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d)
  (c:Zao) (p:Polynomial Zao):
  Zex H d s α hd hs hα a (Polynomial.C c*p)=
   c*Zex H d s α hd hs hα a p:=by
 rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
lemma ZeB {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d):
  Zex H d s α hd hs hα a (ZbQ H d s)=0:=by
 have hx:=Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (Zcg s d))
 rw [ZbQ,hx,Finset.mul_sum,map_sum,← Zei hd hs hα a]
 apply Finset.sum_congr rfl
 intro i _
 rw [mul_left_comm,← pow_add,Zez]
lemma ZeC {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α) (a:Fin d)
  (r:ℕ) (y:Zao):
  Zex H d s α hd hs hα a (ZbR H d s y r)=
   Zex H d s α hd hs hα a (ZbP s y r):=by
 simp only [ZbR,map_sub,ZeA,ZeB,mul_zero,sub_zero]
lemma ZeD {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α)
  (a:Fin d) (r:ℕ):
  Zex H d s α hd hs hα a (ZbP s (qInt s α) r)=
   (Zen H d s α a.val r hd hs hα).hsum:=by
 unfold ZbP Zen
 rw [ZeA,map_sub,map_add,HahnSeries.SummableFamily.hsum_smul,
  HahnSeries.SummableFamily.hsum_sub,HahnSeries.SummableFamily.hsum_add,
  HahnSeries.SummableFamily.hsum_smul]
 have hp (u:ℕ):Zex H d s α hd hs hα a (Polynomial.X^u)=
   moment H d s α a.val u hd hs hα:=by
  rw [show (Polynomial.X:Polynomial Zao)^u=Polynomial.C 1*Polynomial.X^u by simp,
   Zez,one_mul]
 rw [ZeA,hp,hp]
 split_ifs <;> simp [hp,moment,ZeA,HahnSeries.SummableFamily.hsum_smul,
  HahnSeries.of_symm_smul_of_eq_mul]
lemma ZeE {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α):
  Matrix.diagonal (Zel H d s α)*Zea H d s (α+2) hd hs (by omega)=
   (Zea H d s α hd hs hα).submatrix (Zek hd) id*ZbU H d s (qInt s α):=by
 apply Matrix.ext
 intro a r
 rw [Matrix.diagonal_mul,Matrix.mul_apply]
 change Zel H d s α a*moment H d s (α+2) a.val r.val hd hs (by omega)=_
 rw [Zer hd hs hα a,← ZeD hd hs hα,
  ← ZeC hd hs hα]
 let p:=ZbR H d s (qInt s α) r.val
 have hp:=Zet (s:=s) (qInt s α) r.isLt
 have heval:Zex H d s α hd hs hα (Zek hd a) p=
   ∑ i:Fin (H+d),p.coeff i.val*moment H d s α (Zek hd a).val i.val hd hs hα:=by
  unfold Zex
  exact Zev _ _ hp
 rw [heval]
 exact Finset.sum_congr rfl (fun _ _=> mul_comm _ _)
def ZeF {d:ℕ} (x:Fin d→ Zao):Zao:=
 ∏ i:Fin d,∏ j∈ Finset.univ.filter (i < ·),(x j-x i)
lemma ZeG {d:ℕ} (x:Fin (d+1)→ Zao):
  ZeF x=(∏ i:Fin d,(x i.succ-x 0))*ZeF (fun i=> x i.succ):=by
 unfold ZeF
 simp_rw [Finset.prod_filter]
 rw [Fin.prod_univ_succ]
 congr 1
 ·rw [Fin.prod_univ_succ]
  simp
 ·apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp
lemma ZeH {d:ℕ} (x:Fin (d+1)→ Zao):
  ZeF x=ZeF (fun i=> x i.castSucc)*∏ i:Fin d,(x (Fin.last d)-x i.castSucc):=by
 unfold ZeF
 simp_rw [Finset.prod_filter]
 rw [Fin.prod_univ_castSucc,show (∏ j:Fin (d+1),
    (if Fin.last d < j then x j-x (Fin.last d) else 1))=1 from
   Finset.prod_eq_one (fun j _=> if_neg (not_lt_of_ge (Fin.le_last j))),mul_one,
  ← Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro i _
 rw [Fin.prod_univ_castSucc]
 simp
lemma ZeI {d:ℕ} (x:Fin d→ Zao) (c:Zao):
  ZeF (fun i=> c*x i)=c^d.choose 2*ZeF x:=by
 induction d with
 | zero=> simp [ZeF]
 | succ d ih=>
  rw [ZeG,ZeG x,ih]
  simp_rw [← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Nat.choose_succ_succ d 1,Nat.choose_one_right,pow_add]
  ring
lemma ZeJ (d s α:ℕ):
  ZeF (fun a:Fin d=> point s (α+2) a.val)*
   (∏ a:Fin d,(point s α (a.val+1)-point s α 0))=
  ZeF (fun a:Fin d=> point s α a.val)*qInt s (d.choose 2:ℕ)*
   (∏ a:Fin d,(point s α d-point s α a.val)):=by
 let x (a:Fin (d+1)):=point s α a.val
 have hv:=(ZeG x).symm.trans (ZeH x)
 simp only [x,Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last] at hv
 simp_rw [ZdA,ZeI,Zat,one_mul]
 linear_combination qInt s (d.choose 2:ℕ)*hv
lemma ZeK {H d s α:ℕ} (hd:0 < d):
  (∏ a,Zel H d s α a)=
   (∏ a:Fin d,(point s α (a.val+1)-point s α 0))*ZdI H d s α 0 1:=by
 unfold Zel
 rw [Finset.prod_mul_distrib]
 congr 1
 cases d with
 | zero=> omega
 | succ d=>
  rw [Fin.prod_univ_castSucc]
  have h (a:Fin d):a.val+1 < d+1:=Nat.succ_lt_succ a.isLt
  simp [h]
def ZeL (d s α:ℕ):Zao:=
 ∏ a∈ Finset.range (d+1),(ZaC s (α+d+a) 2)⁻¹
lemma ZeM {d s α:ℕ} (hs:0 < s):
  ZeL d s α=ZeL d s (α+2)*
   ∏ a∈ Finset.range (d+1),(1-qInt s (α+d+a:ℕ))⁻¹:=by
 unfold ZeL
 rw [← Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro a _
 rw [ZaG hs (by decide),mul_inv_rev,show α+d+a+2=α+2+d+a by omega]
def ZeN (d s α:ℕ):Zao:=
 ZeL d s α/ZeF (fun a:Fin d=> point s α a.val)
lemma ZeO {d s α:ℕ} (hs:0 < s) (hα:0 < α):ZeN d s α≠ 0:=by
 unfold ZeN ZeL ZeF
 apply div_ne_zero
 ·exact Finset.prod_ne_zero_iff.mpr fun a _=> inv_ne_zero (ZaH hs (by omega))
 ·refine Finset.prod_ne_zero_iff.mpr fun i _=> Finset.prod_ne_zero_iff.mpr fun j hj=> ?_
  have hij:=(Finset.mem_filter.mp hj).2
  rw [Zdz]
  exact mul_ne_zero (mul_ne_zero (Zas _ _) (Zav hs (by omega)))
   (Zav hs (by omega))
lemma ZeP {d s α:ℕ} (hs:0 < s) (hα:0 < α):
  ZeF (fun a:Fin d=> point s α a.val)≠ 0:=by
 intro h
 apply ZeO (d:=d) hs hα
 simp [ZeN,h]
lemma ZeQ (d s α:ℕ):
  (∏ a:Fin d,(point s α d-point s α a.val))=
   qInt s (-(d:ℤ)*d)*ZbX s 1 d*ZbX s (α+d:ℕ) d:=by
 have h₁:(∏ a:Fin d,(1-qInt s ((d:ℤ)-a.val)))=ZbX s 1 d:=by
  rw [Fin.prod_univ_eq_prod_range (fun a:ℕ=> 1-qInt s ((d:ℤ)-a)) d,
   ← Finset.prod_range_reflect,ZbX]
  apply Finset.prod_congr rfl
  intro a ha
  have h:=Finset.mem_range.mp ha
  rw [show (d:ℤ)-(↑(d-1-a):ℤ)=1+a by omega]
 have h₂:(∏ a:Fin d,(1-qInt s (α+a.val+d:ℕ)))=ZbX s (α+d:ℕ) d:=by
  rw [Fin.prod_univ_eq_prod_range (fun a:ℕ=> 1-qInt s (α+a+d:ℕ)) d]
  simp [ZbX,Nat.cast_add,add_comm,add_left_comm,add_assoc]
 simp_rw [Zdz,Finset.prod_mul_distrib]
 rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Zat,h₁,h₂]
def stack {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (G:Matrix (Fin d) (Fin (H+d)) Zao):Matrix (Fin (H+d)) (Fin (H+d)) Zao:=
 (Matrix.fromRows F G).submatrix finSumFinEquiv.symm id
def ZeR {H N:ℕ} (f:Fin H→ Fin N):Matrix (Fin H) (Fin N) Zao:=
 Matrix.of fun i j=> if f i=j then 1 else 0
lemma ZeS {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (M:Matrix (Fin d) (Fin (H+d)) Zao) (K:Matrix (Fin (H+d)) (Fin (H+d)) Zao):
  stack F M*K=stack (F*K) (M*K):=by
 apply Matrix.ext
 intro i j
 simp only [Matrix.mul_apply,stack,Matrix.submatrix_apply,id_eq]
 cases h:(finSumFinEquiv.symm i:Fin H ⊕ Fin d) <;> simp [h,Matrix.mul_apply]
lemma ZeT {H N:ℕ} (f:Fin H→ Fin N) (K:Matrix (Fin N) (Fin N) Zao):
  ZeR f*K=K.submatrix f id:=by
 apply Matrix.ext
 intro i j
 simp [ZeR,Matrix.mul_apply,Matrix.submatrix_apply]
lemma ZeU {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (M:Matrix (Fin d) (Fin (H+d)) Zao):
  (stack F M).det=∑ f:Fin H→ Fin (H+d),
   (∏ i,F i (f i))*(stack (ZeR f) M).det:=by
 let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
 have hdet (G:Matrix (Fin H) (Fin (H+d)) Zao):
   (stack G M).det=∑ σ:Equiv.Perm (Fin (H+d)),
    ((Equiv.Perm.sign σ:ℤ):Zao)*
     ((∏ i:Fin H,G i (σ (e (Sum.inl i))))*
      (∏ j:Fin d,M j (σ (e (Sum.inr j))))):=by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Equiv.prod_comp e,Fintype.prod_sum_type]
  simp [Matrix.transpose_apply,stack,e]
 simp_rw [hdet,Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro σ _
 let g (i:Fin H):=σ (e (Sum.inl i))
 have hprod (f:Fin H→ Fin (H+d)):
   (∏ i,ZeR f i (g i))=if f=g then 1 else 0:=by
  by_cases h:f=g
  ·subst f
   simp [ZeR]
  ·rw [if_neg h]
   obtain ⟨i,hi⟩:=Function.ne_iff.mp h
   apply Finset.prod_eq_zero (Finset.mem_univ i)
   exact if_neg hi
 change _=∑ f:Fin H→ Fin (H+d),(∏ i,F i (f i))*
  (((Equiv.Perm.sign σ:ℤ):Zao)*
   ((∏ i,ZeR f i (g i))*(∏ j:Fin d,M j (σ (e (Sum.inr j))))))
 simp_rw [hprod]
 rw [Finset.sum_eq_single g]
 ·simp [g,mul_assoc,mul_left_comm,mul_comm]
 ·intro f _ hf
  simp [hf]
 ·simp
lemma ZeV {H d:ℕ} (f:Fin H→ Fin (H+d))
  (M:Matrix (Fin d) (Fin (H+d)) Zao) (σ:Equiv.Perm (Fin H)):
  (stack (ZeR (f ∘ σ)) M).det=
   ((Equiv.Perm.sign σ:ℤ):Zao)*(stack (ZeR f) M).det:=by
 let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
 let π:=e.permCongr (σ.sumCongr (Equiv.refl (Fin d)))
 have heq:stack (ZeR (f ∘ σ)) M=(stack (ZeR f) M).submatrix π id:=by
  apply Matrix.ext
  intro i j
  rcases e.surjective i with ⟨i,rfl⟩
  cases i <;> simp [π,stack,e,ZeR,Equiv.permCongr_apply,Equiv.Perm.sumCongr]
 rw [heq,Matrix.det_permute]
 dsimp only [π]
 rw [Equiv.Perm.sign_permCongr]
 rw [Equiv.Perm.sign_sumCongr,Equiv.Perm.sign_refl,mul_one]
lemma ZeW {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (M:Matrix (Fin d) (Fin (H+d)) Zao):
  (stack F M).det=∑ h:State H d,(F.submatrix id (Zba h).val).det*
   (stack (ZeR (Zba h).val) M).det:=by
 rw [ZeU,ZaL]
 ·let e:=Equiv.ofBijective (@Zba H d) Zbe
  refine Finset.sum_bij (fun f hf=> e.symm ⟨f,(Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
  ·simp
  ·intro a ha b hb heq
   exact congrArg Subtype.val (e.symm.injective heq)
  ·intro h _
   refine ⟨(Zba h).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Zba h).prop⟩,?_⟩
   exact e.symm_apply_apply h
  ·intro f hf
   have hfe:(Zba (e.symm ⟨f,(Finset.mem_filter.mp hf).2⟩)).val=f:=
    congrArg Subtype.val (e.apply_symm_apply ⟨f,(Finset.mem_filter.mp hf).2⟩)
   have hF:(F.submatrix id f).det=∑ σ:Equiv.Perm (Fin H),
     ((Equiv.Perm.sign σ:ℤ):Zao)*∏ i,F i (f (σ i)):=by
    rw [← Matrix.det_transpose,Matrix.det_apply']
    rfl
   rw [hfe,hF,Finset.sum_mul]
   simp_rw [ZeV,Function.comp_apply]
   apply Finset.sum_congr rfl
   intro σ _
   ring
 ·intro f hf
  obtain ⟨i,j,hij,heq⟩:∃ i j,i≠ j∧ f i=f j:=by
   contrapose! hf
   exact fun i j h=> by by_contra hne; exact hf i j hne h
  have hz:(stack (ZeR f) M).det=0:=by
   let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
   apply Matrix.det_zero_of_row_eq (i:=e (Sum.inl i)) (j:=e (Sum.inl j))
    (e.injective.ne (Sum.inl_injective.ne hij))
   funext k
   simp [stack,e,ZeR,heq]
  rw [hz,mul_zero]
lemma ZeX {H d:ℕ} (I:ZaN H (H+d)) (x:Fin (H+d)):
  x∈ Set.range (Zbg I)↔ x ∉ Set.range I.val:=by
 unfold Zbg
 rw [Finset.range_orderEmbOfFin]
 simp [Zbf,Finset.mem_image,Set.mem_range]
def ZeY {H d:ℕ} (I:ZaN H (H+d)):Fin H ⊕ Fin d ≃ Fin (H+d):=
 Equiv.ofBijective (Sum.elim I.val (Zbg I)) (by
  constructor
  ·intro x y h
   cases x with
   | inl i=>
    cases y with
    | inl j=> exact congrArg Sum.inl (I.prop.injective h)
    | inr j=>
     exact False.elim ((ZeX I _).mp ⟨j,h.symm⟩ ⟨i,rfl⟩)
   | inr i=>
    cases y with
    | inl j=>
     exact False.elim ((ZeX I _).mp ⟨i,rfl⟩ ⟨j,h.symm⟩)
    | inr j=> exact congrArg Sum.inr ((Zbg I).injective h)
  ·intro x
   by_cases hx:x∈ Set.range I.val
   ·obtain ⟨i,hi⟩:=hx
    exact ⟨Sum.inl i,hi⟩
   ·obtain ⟨j,hj⟩:=(ZeX I _).mpr hx
    exact ⟨Sum.inr j,hj⟩)
lemma ZeZ {H d:ℕ} (I:ZaN H (H+d)) (i:Fin H):
  ZeY I (Sum.inl i)=I.val i:=rfl
lemma Zfa {H d:ℕ} (I:ZaN H (H+d)) (i:Fin d):
  ZeY I (Sum.inr i)=Zbg I i:=rfl
lemma Zfb {H d:ℕ} (I:ZaN H (H+d)) (i:Fin H):
  (∑ j:Fin d,if Zbg I j < I.val i then 1 else 0)=(I.val i).val-i.val:=by
 have hcount {N:ℕ} (j:Fin N):(∑ k:Fin N,if k < j then 1 else 0)=j.val:=by
  rw [Finset.sum_boole,Finset.filter_gt_eq_Iio]
  exact Fin.card_Iio j
 let w (j:Fin (H+d)):ℕ:=if j < I.val i then 1 else 0
 have hleft (j:Fin H):w (ZeY I (Sum.inl j))=if j < i then 1 else 0:=by
  dsimp only [w]
  rw [ZeZ]
  exact if_congr I.prop.lt_iff_lt rfl rfl
 have hright (j:Fin d):w (ZeY I (Sum.inr j))=
   if Zbg I j < I.val i then 1 else 0:=rfl
 have h:=Equiv.sum_comp (ZeY I) w
 rw [Fintype.sum_sum_type] at h
 simp_rw [hleft,hright] at h
 have hs:i.val+(∑ j:Fin d,if Zbg I j < I.val i then 1 else 0)=
   (I.val i).val:=by
  rw [← hcount i,h]
  exact hcount (I.val i)
 rw [← hs,Nat.add_sub_cancel_left]
lemma Zfc {H d:ℕ} (h:State H d):
  Equiv.Perm.sign (finSumFinEquiv.symm.trans (ZeY (Zba h)))=
   (-1:ℤˣ)^(∑ i:Fin H,ZaU h i):=by
 let I:=Zba h
 let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
 let σ:Equiv.Perm (Fin (H+d)):=e.symm.trans (ZeY I)
 let p (a b:Fin (H+d)):ℤˣ:=if σ a < σ b then 1 else -1
 have hl (i:Fin H):σ (e (Sum.inl i))=I.val i:=by simp [σ,ZeZ]
 have hr (j:Fin d):σ (e (Sum.inr j))=Zbg I j:=by simp [σ,Zfa]
 have e_left_lt_right (i:Fin H) (j:Fin d):e (Sum.inl i) < e (Sum.inr j):=by
  change i.val < H+j.val
  have:=i.isLt
  omega
 have hright (j:Fin d):(∏ b∈ Finset.Ioi (e (Sum.inr j)),p (e (Sum.inr j)) b)=1:=by
  apply Finset.prod_eq_one
  intro b hb
  have hlt:=Finset.mem_Ioi.mp hb
  obtain ⟨b,rfl⟩:=e.surjective b
  cases b with
  | inl i=> exact (not_lt_of_gt (e_left_lt_right i j) hlt).elim
  | inr k=>
   dsimp only [p]
   rw [hr,hr,if_pos ((Zbg I).strictMono (by exact Nat.lt_of_add_lt_add_left hlt))]
 have hleft (i:Fin H):(∏ b∈ Finset.Ioi (e (Sum.inl i)),p (e (Sum.inl i)) b)=
   (-1:ℤˣ)^ZaU h i.rev:=by
  let R:Fin d→ Fin (H+d):=fun j=> e (Sum.inr j)
  have hR:Function.Injective R:=e.injective.comp Sum.inr_injective
  have hsubset:Finset.univ.image R ⊆ Finset.Ioi (e (Sum.inl i)):=by
   intro b hb
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
   exact Finset.mem_Ioi.mpr (e_left_lt_right i j)
  rw [← Finset.prod_subset hsubset,Finset.prod_image (fun _ _ _ _ heq=> hR heq)]
  ·have hp (j:Fin d):p (e (Sum.inl i)) (R j)=
     (-1:ℤˣ)^(if Zbg I j < I.val i then (1:ℕ) else 0):=by
    have hne:Zbg I j≠ I.val i:=
     fun h=> (ZeX I _).mp ⟨j,rfl⟩ ⟨i,h.symm⟩
    change p (e (Sum.inl i)) (e (Sum.inr j))=_
    dsimp only [p]
    rw [hl,hr]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·simp [hlt,hlt.not_gt]
    ·simp [hgt,hgt.not_gt]
   simp_rw [hp,Finset.prod_pow_eq_pow_sum,Zfb]
   congr 1
   change ZaU h i.rev+i.val-i.val=_
   omega
  ·intro b hb hnot
   have hlt:=Finset.mem_Ioi.mp hb
   obtain ⟨b,rfl⟩:=e.surjective b
   cases b with
   | inl j=>
    dsimp only [p]
    rw [hl,hl,if_pos (I.prop (by exact hlt))]
   | inr j=> exact (hnot (Finset.mem_image_of_mem R (Finset.mem_univ j))).elim
 change σ.sign=_
 rw [Equiv.Perm.sign_eq_prod_prod_Ioi,← Equiv.prod_comp e,Fintype.prod_sum_type]
 change (∏ i:Fin H,∏ b∈ Finset.Ioi (e (Sum.inl i)),p (e (Sum.inl i)) b)*
  (∏ j:Fin d,∏ b∈ Finset.Ioi (e (Sum.inr j)),p (e (Sum.inr j)) b)=_
 simp_rw [hleft,hright,Finset.prod_const_one,mul_one,Finset.prod_pow_eq_pow_sum]
 exact congrArg (fun m=> (-1:ℤˣ)^m) (Equiv.sum_comp Fin.revPerm (ZaU h))
def Zfd {H d:ℕ} (h:State H d):Zao:=
 (-1:Zao)^(∑ i:Fin H,ZaU h i)
def Zfe {H d:ℕ} (M:Matrix (Fin d) (Fin (H+d)) Zao):State H d→ Zao:=
 fun h=> Zfd h*(M.submatrix id (Zbg (Zba h))).det
lemma Zff {H d:ℕ} (h:State H d) (M:Matrix (Fin d) (Fin (H+d)) Zao):
  (stack (ZeR (Zba h).val) M).det=Zfe M h:=by
 let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
 let I:=Zba h
 let σ:Equiv.Perm (Fin (H+d)):=e.symm.trans (ZeY I)
 let S:=stack (ZeR I.val) M
 let D:=M.submatrix id (Zbg I)
 let C:=M.submatrix id I.val
 have hσ (a:Fin H ⊕ Fin d):σ (e a)=ZeY I a:=by simp [σ]
 have hB:(S.submatrix id σ).submatrix e e=Matrix.fromBlocks 1 0 C D:=by
  apply Matrix.ext
  intro x y
  simp only [Matrix.submatrix_apply,id_eq,S,stack,show finSumFinEquiv.symm (e x)=x
   from e.symm_apply_apply x,hσ]
  cases x <;> cases y <;> simp only [Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,
   Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
   Matrix.fromBlocks_apply₂₂,C,D,Matrix.submatrix_apply,id_eq,ZeZ,Zfa,
   ZeR,Matrix.of_apply,Matrix.one_apply,I.prop.injective.eq_iff,Matrix.zero_apply]
  exact if_neg fun heq=> ((ZeX I _).mp ⟨_,heq.symm⟩ ⟨_,rfl⟩)
 have hdet:Zfd h*S.det=D.det:=by
  have hsign:((Equiv.Perm.sign σ:ℤ):Zao)=Zfd h:=by
   rw [show σ.sign=_ from Zfc h]
   simp [Zfd]
  rw [← hsign,← Matrix.det_permute',← Matrix.det_submatrix_equiv_self e,hB,
   Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
 have hsq:Zfd h*Zfd h=1:=by
  simp only [Zfd,← mul_pow,neg_mul_neg,one_mul,one_pow]
 change S.det=Zfd h*D.det
 rw [← hdet,← mul_assoc,hsq,one_mul]
lemma Zfg {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (M:Matrix (Fin d) (Fin (H+d)) Zao):
  (stack F M).det=∑ h:State H d,
   (F.submatrix id (Zba h).val).det*Zfe M h:=by
 rw [ZeW]
 simp_rw [Zff]
def Zfh (H d s α:ℕ) (hd:0 < d) (hs:0 < s) (hα:0 < α)
  (h:State H d):Zao:=
 ZeN d s α*Zfe (Zea H d s α hd hs hα) h
lemma Zfi {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (M:Matrix (Fin d) (Fin (H+d)) Zao) (ρ:Fin d→ Zao):
  (stack F (Matrix.diagonal ρ*M)).det=(∏ a,ρ a)*(stack F M).det:=by
 let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
 let w (i:Fin (H+d)):Zao:=Sum.elim (fun _=> 1) ρ (e.symm i)
 have heq:stack F (Matrix.diagonal ρ*M)=Matrix.diagonal w*stack F M:=by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩:=e.surjective i
  cases i <;> simp [stack,w,Matrix.diagonal_mul,e]
 rw [heq,Matrix.det_mul,Matrix.det_diagonal,← Equiv.prod_comp e,Fintype.prod_sum_type]
 simp [w]
lemma Zfj {d:ℕ} (hd:0 < d) (a:Fin d):
  Zek hd a=finRotate d a:=by
 cases d with
 | zero=> exact (Nat.lt_irrefl 0 hd).elim
 | succ n=>
  by_cases h:a.val < n
  ·have ha:a=⟨a.val,h.trans_le n.le_succ⟩:=Fin.ext rfl
   conv_rhs=> arg 2; rw [ha]
   rw [finRotate_of_lt h]
   unfold Zek
   rw [dif_pos (Nat.succ_lt_succ h)]
  ·have ha:a=Fin.last n:=Fin.ext (by
    have:=a.isLt
    simp only [Fin.val_last]
    omega)
   subst a
   rw [finRotate_last]
   simp [Zek,Fin.val_last]
lemma Zfk {H d:ℕ} (hd:0 < d)
  (F:Matrix (Fin H) (Fin (H+d)) Zao) (M:Matrix (Fin d) (Fin (H+d)) Zao):
  (stack F (M.submatrix (Zek hd) id)).det=
   (-1:Zao)^(d-1)*(stack F M).det:=by
 let e:Fin H ⊕ Fin d ≃ Fin (H+d):=finSumFinEquiv
 let σ:=e.permCongr (Equiv.Perm.sumCongr (Equiv.refl (Fin H)) (finRotate d))
 have heq:stack F (M.submatrix (Zek hd) id)=(stack F M).submatrix σ id:=by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩:=e.surjective i
  cases i <;> simp [stack,σ,e,Equiv.permCongr_apply,Equiv.Perm.sumCongr,Zfj]
 rw [heq,Matrix.det_permute]
 dsimp only [σ]
 rw [Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr,Equiv.Perm.sign_refl,one_mul,
  sign_finRotate]
 simp
lemma Zfl {H d:ℕ} (hd:0 < d)
  (K:Matrix (Fin (H+d)) (Fin (H+d)) Zao)
  (M M':Matrix (Fin d) (Fin (H+d)) Zao) (ρ:Fin d→ Zao)
  (hstep:Matrix.diagonal ρ*M'=M.submatrix (Zek hd) id*K):
  (∏ a,ρ a) • (ZbV K).mulVec (Zfe M')=
   (((-1:Zao)^(d-1))*K.det) • Zfe M:=by
 funext h
 let F:=K.submatrix (Zba h).val id
 let S:=ZeR (Zba h).val
 change (∏ a,ρ a)*(∑ g:State H d,(F.submatrix id (Zba g).val).det*
  Zfe M' g)=
   (((-1:Zao)^(d-1))*K.det)*Zfe M h
 rw [← Zfg,← Zfi,hstep,← Zff h M]
 change (stack (K.submatrix (Zba h).val id) (M.submatrix (Zek hd) id*K)).det=
  (((-1:Zao)^(d-1))*K.det)*(stack S M).det
 rw [← ZeT,← ZeS,Matrix.det_mul,Zfk hd]
 ring
lemma Zfm {n:ℕ} (M:Matrix (Fin (n+1)) (Fin (n+1)) Zao)
  (hcorner:M (Fin.last n) (Fin.last n)≠ 0):
  M.det=M (Fin.last n) (Fin.last n)*
   (Matrix.of fun i j:Fin n=> M i.castSucc j.castSucc -
    M i.castSucc (Fin.last n)*(M (Fin.last n) j.castSucc/M (Fin.last n) (Fin.last n))).det:=by
 let e:Fin n ⊕ Fin 1 ≃ Fin (n+1):=finSumFinEquiv
 let a:=M (Fin.last n) (Fin.last n)
 let A:=M.submatrix Fin.castSucc Fin.castSucc
 let B:Matrix (Fin n) (Fin 1) Zao:=Matrix.of fun i _=> M i.castSucc (Fin.last n)
 let C:Matrix (Fin 1) (Fin n) Zao:=Matrix.of fun _ j=> M (Fin.last n) j.castSucc
 let D:Matrix (Fin 1) (Fin 1) Zao:=Matrix.of fun _ _=> a
 let Dinv:Matrix (Fin 1) (Fin 1) Zao:=Matrix.of fun _ _=> a⁻¹
 have h₁ (i:Fin n):e (Sum.inl i)=i.castSucc:=rfl
 have h₂ (i:Fin 1):e (Sum.inr i)=Fin.last n:=by
  have:i=0:=Subsingleton.elim _ _
  subst i
  rfl
 have hblocks:M.submatrix e e=Matrix.fromBlocks A B C D:=by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [A,B,C,D,a,h₁,h₂,Matrix.submatrix_apply,Matrix.fromBlocks]
 have ha:a≠ 0:=hcorner
 letI:Invertible D:=
  ⟨Dinv,by
   apply Matrix.ext
   intro i j
   have hij:i=j:=Subsingleton.elim _ _
   rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply,if_pos hij]
   exact inv_mul_cancel₀ ha,by
   apply Matrix.ext
   intro i j
   have hij:i=j:=Subsingleton.elim _ _
   rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply,if_pos hij]
   exact mul_inv_cancel₀ ha⟩
 rw [← Matrix.det_submatrix_equiv_self e M,hblocks,Matrix.det_fromBlocks₂₂,Matrix.det_fin_one]
 congr 1
 apply congrArg Matrix.det
 apply Matrix.ext
 intro i j
 rw [show ⅟D=Dinv by rfl]
 simp [A,B,C,Dinv,a,Matrix.mul_apply,Fin.sum_univ_one,div_eq_mul_inv,
  mul_assoc,mul_comm,mul_left_comm]
lemma Zfn {n:ℕ} (M:Matrix (Fin (n+1)) (Fin (n+1)) Zao)
  (weights:Fin (n+1)→ Zao) (h₀:weights 0=1)
  (hzero:∀ j:Fin n,(∑ i,weights i*M i j.castSucc)=0):
  M.det=(-1:Zao)^n*(∑ i,weights i*M i (Fin.last n))*
   (M.submatrix Fin.succ Fin.castSucc).det:=by
 let W:=M.updateRow 0 (∑ i,weights i • M i)
 have hW:W.det=M.det:=by rw [show W=_ by rfl,Matrix.det_updateRow_sum,h₀,one_smul]
 have hrow (j:Fin (n+1)):W 0 j=∑ i,weights i*M i j:=by
  simp [W,Matrix.updateRow_self,Finset.sum_apply,Pi.smul_apply]
 have hsub:W.submatrix Fin.succ Fin.castSucc=M.submatrix Fin.succ Fin.castSucc:=by
  apply Matrix.ext
  intro i j
  simp [W,Matrix.submatrix_apply,Matrix.updateRow_ne,Fin.succ_ne_zero]
 rw [← hW,Matrix.det_succ_row_zero,Finset.sum_eq_single (Fin.last n)]
 ·rw [Fin.val_last,Fin.succAbove_last,hsub,hrow]
 ·intro j _ hne
  have hj:j.val < n:=by
   by_contra hh
   have hval:j.val=n:=by have:=j.isLt; omega
   exact hne (Fin.ext (by simpa only [Fin.val_last] using hval))
  let i:Fin n:=⟨j.val,hj⟩
  have hei:i.castSucc=j:=Fin.ext rfl
  rw [hrow,← hei,hzero i,mul_zero,zero_mul]
 ·simp
lemma Zfo {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α):
  (ZbU H d s (qInt s α)).det=
   (-1:Zao)^(H+1)*
    qInt s ((α:ℤ)*(H+1)+(H+d).choose 2-d.choose 2)*
    ZbX s (α+1:ℕ) (d-1):=by
 let n:=H+d
 let y:=qInt s α
 let u (r:ℕ):=ZdB s α 0 r
 let J:=Zeu u
 let P:=ZbQ H d s
 let M:Matrix (Fin (n+1)) (Fin (n+1)) Zao:=fun i j=>
  if j.val < n then (ZbP s y j.val).coeff i.val else P.coeff i.val
 have hJ (c:Zao) (r:ℕ):J (Polynomial.C c*Polynomial.X^r)=c*u r:=
  Zew u c r
 have hX (r:ℕ):J (Polynomial.X^r)=u r:=by simpa using hJ 1 r
 have hC (c:Zao) (p:Polynomial Zao):J (Polynomial.C c*p)=c*J p:=by
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
 have hraw (r:ℕ):J (ZbP s y r)=0:=by
  rw [ZbP,hC,map_sub,map_add,hX,hJ]
  apply mul_eq_zero_of_right
  rw [sub_eq_zero]
  have hrec:=ZdE s α 0 r
  have hp:point s α 0=1+y:=by simp [point,Zap,y]
  rw [hp] at hrec
  by_cases hr:r=0
  ·simpa only [hr,if_true,map_zero,u] using hrec.symm
  ·simpa only [if_neg hr,hJ,u,y] using hrec.symm
 have hP:J P=-(qInt s ((H+1:ℤ)*α)*ZbX s (α+1:ℕ) (d-1)):=by
  have hp:=Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (Zcg s d))
  have hsum:J P=∑ i∈ Finset.range (d+1),(newton s d).coeff i*u (H+i):=by
   dsimp only [P,ZbQ]
   conv_lhs=> rw [hp,Finset.mul_sum,map_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [mul_left_comm,← pow_add,hJ]
  have hzero:ZbX s 0 d=0:=by
   cases d with
   | zero=> omega
   | succ d=> simp [ZbZ,Zap]
  have hshift:ZbX s (α:ℤ) d=(1-qInt s α)*ZbX s (α+1:ℕ) (d-1):=by
   conv_lhs=> arg 3; rw [show d=d-1+1 by omega]
   rw [ZbZ,Nat.cast_add,Nat.cast_one]
  rw [hsum]
  dsimp only [u]
  rw [ZdF hs hα]
  simp only [Nat.cast_zero,Int.mul_zero,mul_zero,add_zero,neg_zero,Zap,
   hzero,zero_sub,Nat.mul_zero,Nat.add_zero,hshift]
  have hnon:(1-qInt s α)≠ 0:=Zav hs (by omega)
  field_simp [hnon] <;> ring
 have hrel:(P.coeff n)=(-1:Zao)^d*qInt s (d.choose 2):=Zes H d s
 have hCorner:P.coeff n≠ 0:=by
  rw [hrel]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zas _ _)
 have hM (i:Fin (n+1)) (j:Fin n):
   M i j.castSucc=(ZbP s y j.val).coeff i.val:=if_pos j.isLt
 have hLast (i:Fin (n+1)):M i (Fin.last n)=P.coeff i.val:=if_neg (lt_irrefl _)
 have hdet₁:M.det=P.coeff n*(ZbU H d s y).det:=by
  rw [Zfm _ (by simpa [hLast] using hCorner),hLast,Fin.val_last]
  congr 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply,hLast,hM,Fin.val_last,Fin.val_castSucc,ZbU,
   ZbR,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
  ring
 have hdet₂:M.det=(-1:Zao)^n*J P*qInt s (n.choose 2):=by
  have hu₀:u 0=1:=by simp [u,ZdB,Zap]
  have hf (p:Polynomial Zao) (hp:p.degree < (n+1:ℕ)):
    (∑ i:Fin (n+1),u i.val*p.coeff i.val)=J p:=by
   rw [Zev u p hp]
   exact Finset.sum_congr rfl (fun _ _=> mul_comm _ _)
  have hz (j:Fin n):(∑ i:Fin (n+1),u i.val*M i j.castSucc)=0:=by
   simp only [hM]
   rw [hf,hraw]
   exact (Polynomial.degree_lt_iff_coeff_zero _ (n+1)).mpr fun i hi=>
    ZbS y (by have:=j.isLt; omega)
  rw [Zfn M (fun i=> u i.val) hu₀ hz,show (∑ i:Fin (n+1),u i.val*M i (Fin.last n))=J P by
   simp only [hLast]
   apply hf
   apply (Polynomial.degree_lt_iff_coeff_zero _ (n+1)).mpr
   intro i hi
   dsimp only [P,ZbQ]
   rw [Polynomial.coeff_X_pow_mul',if_pos (by dsimp [n] at hi; omega)]
   exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcg s d).trans_lt (by dsimp [n] at hi; omega))]
  have htri:(M.submatrix Fin.succ Fin.castSucc).IsUpperTriangular:=by
   intro i j hij
   rw [Matrix.submatrix_apply,hM]
   exact ZbS y (Nat.succ_lt_succ hij)
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [Matrix.submatrix_apply,hM,Fin.val_succ,ZbT]
  have powSum {ι:Type} (S:Finset ι) (w:ι→ ℤ):
    (∏ i∈ S,qInt s (w i))=qInt s (∑ i∈ S,w i):=by
   induction S using Finset.induction_on with
   | empty=> simp [Zap]
   | @insert i S hi ih=> rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,Zaq]
  have hSum:(∑ i:Fin n,i.val)=n.choose 2:=by
   calc
    _=∑ i∈ Finset.range n,i:=Fin.sum_univ_eq_sum_range (fun i:ℕ=> i) n
    _=_:=by rw [Finset.sum_range_id,Nat.choose_two_right]
  rw [powSum,← Nat.cast_sum,hSum]
 apply mul_left_cancel₀ hCorner
 rw [← hdet₁,hdet₂,hP,hrel]
 have hsign:(-1:Zao)^n=(-1)^d*(-1)^H:=by rw [← pow_add]; simp [n,Nat.add_comm]
 have hexp:qInt s ((α:ℤ)*(H+1))*qInt s (n.choose 2)=
   qInt s (d.choose 2)*qInt s ((α:ℤ)*(H+1)+(H+d).choose 2-d.choose 2):=by
  simp only [← Zaq]
  congr 1
  dsimp [n]
  ring
 rw [hsign,pow_succ,show (H+1:ℤ)*α=(α:ℤ)*(H+1) by ring]
 linear_combination -((-1:Zao)^d*(-1:Zao)^H*ZbX s (α+1:ℕ) (d-1))*hexp
lemma Zfp {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α):
  ZeN d s α*∏ a,Zel H d s α a=
   ZeN d s (α+2)*(-1:Zao)^d*
    qInt s ((α+d:ℤ)*(H+1)-d)*ZbX s (α+1:ℕ) (d-1):=by
 let U:=ZeL d s α
 let U':=ZeL d s (α+2)
 let D:=ZeF (fun a:Fin d=> point s α a.val)
 let D':=ZeF (fun a:Fin d=> point s (α+2) a.val)
 let V:=∏ a:Fin d,(point s α (a.val+1)-point s α 0)
 let V':=∏ a:Fin d,(point s α d-point s α a.val)
 let Q:=ZbX s (α+d:ℕ) (d+1)
 let w:=ZdI H d s α 0 1
 let E:ℤ:=((α+d:ℤ)*(H+1)-d)
 let e:ℤ:=((α+d:ℤ)*(H+1)+d.choose 2)
 let B:=qInt s (d.choose 2:ℕ)
 have hU:U=U'*Q⁻¹:=by
  dsimp only [U,U',Q]
  rw [ZeM hs,Finset.prod_inv_distrib,ZbX]
  simp only [Nat.cast_add]
 have hV:V/D=B*V'/D':=by
  apply (div_eq_div_iff (ZeP hs hα)
   (ZeP hs (show 0 < α+2 by omega))).2
  have h:D'*V=D*B*V':=ZeJ d s α
  linear_combination h
 have he:ZdH H d α 0 1=e:=by simp [ZdH,e]; ring
 have hw:w=(-1:Zao)^d*qInt s e*((1-qInt s (α+2*d:ℕ))/
   (1-qInt s α))*(ZbX s (α:ℤ) d/ZbX s 1 d):=by
  simp only [w,ZdI,Nat.mul_one,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.cast_one,he]
 have hpow:B*qInt s e*qInt s (-(d:ℤ)*d)=qInt s E:=by
  dsimp only [B]
  rw [← Zaq,← Zaq]
  congr 1
  dsimp [e,E]
  nlinarith [ZdK d]
 have hcancel:B*V'*w/Q=(-1:Zao)^d*qInt s E*ZbX s (α+1:ℕ) (d-1):=by
  dsimp only [V',Q]
  rw [ZeQ,hw,ZbY]
  have hs₁ (α:ℕ) (h:0 < α):1-qInt s α≠ 0:=Zav hs (by exact_mod_cast h)
  have hs₂:ZbX s 1 d≠ 0:=Zcd hs (by omega) d
  have hs₃:ZbX s (α+d:ℕ) d≠ 0:=Zcd hs (by omega) d
  have hinner:ZbX s (α:ℤ) d=
    (1-qInt s α)*ZbX s (α+1:ℕ) (d-1):=by
   conv_lhs=> arg 3; rw [show d=d-1+1 by omega]
   rw [ZbZ,Nat.cast_add,Nat.cast_one]
  rw [hinner]
  simp only [Nat.cast_add,Nat.cast_mul] at hs₃ ⊢
  rw [show (α:ℤ)+d+d=(α:ℤ)+2*d by ring,← hpow]
  have hF:1-qInt s ((α:ℤ)+2*d)≠ 0:=Zav hs (by omega)
  field_simp [hs₁ α hα,hF,hs₂,hs₃] <;> ring
 rw [ZeK hd]
 change (U/D)*(V*w)=U'/D'*(-1:Zao)^d*qInt s E*_
 calc
  _=U*(V/D)*w:=by ring
  _=(U'/D')*(B*V'*w/Q):=by rw [hU,hV]; ring
  _=_:=by rw [hcancel]; ring
lemma Zfq {H d s α:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α):
  Zfh H d s α hd hs hα=
   (gauge s (qInt s α)).mulVec (Zfh H d s (α+2) hd hs (by omega)):=by
 let K:=ZbU H d s (qInt s α)
 let ρ:=Zel H d s α
 let γ:=(-1:Zao)^H*qInt s (-(H.choose 2:ℤ))
 let M:=Zea H d s α hd hs hα
 let M':=Zea H d s (α+2) hd hs (by omega)
 let P:=∏ a,ρ a
 have hP:P≠ 0:=Finset.prod_ne_zero_iff.mpr fun a _=> Zem hs hα a
 have hstep:=Zfl hd K M M' ρ (ZeE hd hs hα)
 let D:=(-1:Zao)^(d-1)*K.det
 have hnorm:ZeN d s α*P=γ*ZeN d s (α+2)*D:=by
  have hsign:(-1:Zao)^H*(-1:Zao)^(d-1)*(-1:Zao)^(H+1)=(-1)^d:=by
   rw [← pow_add,← pow_add,show H+(d-1)+(H+1)=d+2*H by omega,pow_add,pow_mul]
   norm_num
  have hexp:-(H.choose 2:ℤ)+((α:ℤ)*(H+1)+(H+d).choose 2-d.choose 2)=
    ((α+d:ℤ)*(H+1)-d):=by rw [ZdJ H d]; push_cast; ring
  have hq:=Zaq s (-(H.choose 2:ℤ))
   ((α:ℤ)*(H+1)+(H+d).choose 2-d.choose 2)
  rw [hexp] at hq
  dsimp only [P,ρ,D,K,γ]
  rw [Zfp hd hs hα,Zfo hd hs hα]
  rw [← hsign,hq]
  ring
 change ZeN d s α • Zfe M=
  (γ • ZbV K).mulVec (ZeN d s (α+2) • Zfe M')
 rw [Matrix.smul_mulVec,Matrix.mulVec_smul]
 funext h
 change ZeN d s α*Zfe M h=
  γ*(ZeN d s (α+2)*(ZbV K).mulVec (Zfe M') h)
 have hm:P*(ZbV K).mulVec (Zfe M') h=D*Zfe M h:=by
  exact congrFun hstep h
 apply mul_left_cancel₀ hP
 calc
  _=(ZeN d s α*P)*Zfe M h:=by ring
  _=_:=by rw [hnorm,← mul_assoc γ,mul_assoc (γ*ZeN d s (α+2)),← hm]; ring
def Near (f:ℕ→ Zao) (x:Zao):Prop:=
 ∀ B:ℤ,∀ᶠ a in Filter.atTop,(B:WithTop ℤ)≤ (f a-x).orderTop
lemma Zfr (a:Zao):Near (fun _=> a) a:=by
 intro B
 exact Filter.Eventually.of_forall fun _=> by simp
lemma Zfs (x:Zao):∃ b:ℤ,(b:WithTop ℤ)≤ x.orderTop:=by
 by_cases h:x=0
 ·exact ⟨0,by simp [h]⟩
 ·obtain ⟨b,hb⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h)
  exact ⟨b,hb.le⟩
lemma Zft {f:ℕ→ Zao} {x:Zao} (hf:Near f x):
  ∃ b:ℤ,∀ᶠ a in Filter.atTop,(b:WithTop ℤ)≤ (f a).orderTop:=by
 obtain ⟨b,hb⟩:=Zfs x
 refine ⟨b,?_⟩
 filter_upwards [hf b] with a ha
 rw [← sub_add_cancel (f a) x]
 exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
lemma Zfu {f g:ℕ→ Zao} {x y:Zao} (hf:Near f x) (hg:Near g y):
  Near (fun a=> f a+g a) (x+y):=by
 intro B
 filter_upwards [hf B,hg B] with a ha hb
 rw [add_sub_add_comm]
 exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
lemma Zfv {f g:ℕ→ Zao} {x y:Zao} (hf:Near f x) (hg:Near g y):
  Near (fun a=> f a*g a) (x*y):=by
 obtain ⟨c,hc⟩:=Zfs x
 obtain ⟨d,hd⟩:=Zft hg
 intro B
 filter_upwards [hf (B-d),hg (B-c),hd] with a ha hb he
 have h₁:=(add_le_add ha he).trans
  (HahnSeries.orderTop_add_le_mul (x:=f a-x) (y:=g a))
 have h₂:=(add_le_add hc hb).trans
  (HahnSeries.orderTop_add_le_mul (x:=x) (y:=g a-y))
 rw [← WithTop.coe_add,sub_add_cancel] at h₁
 rw [← WithTop.coe_add,show c+(B-c)=B by ring] at h₂
 rw [show f a*g a-x*y=(f a-x)*g a+x*(g a-y) by ring]
 exact (le_min h₁ h₂).trans HahnSeries.min_orderTop_le_orderTop_add
lemma Zfw {x:Zao} {u:ℤ} (hx:x≠ 0) (hu:x.orderTop=u):
  (x⁻¹).orderTop=((-u:ℤ):WithTop ℤ):=by
 obtain ⟨v,hv⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr (inv_ne_zero hx))
 have hh:=HahnSeries.orderTop_mul x x⁻¹
 rw [mul_inv_cancel₀ hx,HahnSeries.orderTop_one,hu,← hv,← WithTop.coe_add] at hh
 have hsum:(0:ℤ)=u+v:=WithTop.coe_injective hh
 rw [← hv,show v=-u by omega]
lemma Zfx {f:ℕ→ Zao} {x:Zao} (hf:Near f x) (hx:x≠ 0):
  Near (fun a=> (f a)⁻¹) x⁻¹:=by
 obtain ⟨u,hu⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx)
 intro B
 filter_upwards [hf (u+1),hf (B+2*u)] with a h₁ h₂
 have hh:(f a).orderTop=(u:WithTop ℤ):=by
  rw [show f a=x+(f a-x) by ring]
  refine (HahnSeries.orderTop_add_eq_left ?_).trans hu.symm
  rw [← hu]
  exact (WithTop.coe_lt_coe.mpr (by omega:u < u+1)).trans_le h₁
 have hn:f a≠ 0:=HahnSeries.orderTop_ne_top.mp (hh.trans_ne WithTop.coe_ne_top)
 rw [show (f a)⁻¹-x⁻¹=-(f a-x)*(f a)⁻¹*x⁻¹ by
  field_simp [hx,hn]; ring,HahnSeries.orderTop_mul,HahnSeries.orderTop_mul,HahnSeries.orderTop_neg,
  Zfw hn hh,Zfw hx hu.symm]
 have h₃:=add_le_add_right (add_le_add_right h₂ ((-u:ℤ):WithTop ℤ)) ((-u:ℤ):WithTop ℤ)
 rw [← WithTop.coe_add,← WithTop.coe_add,show -u+(-u+(B+2*u))=B by ring] at h₃
 simpa only [add_comm,add_assoc,add_left_comm] using h₃
lemma Zfy {ι:Type*} (S:Finset ι) (f:ι→ ℕ→ Zao) (x:ι→ Zao)
  (h:∀ i∈ S,Near (f i) (x i)):Near (fun a=> ∑ i∈ S,f i a) (∑ i∈ S,x i):=by
 classical
 induction S using Finset.induction_on with
 | empty=> simpa using Zfr 0
 | @insert t S ht ih=>
  simp only [Finset.sum_insert ht]
  exact Zfu (h t (Finset.mem_insert_self _ _)) (ih fun i hi=> h i (Finset.mem_insert_of_mem hi))
lemma Zfz {ι:Type*} (S:Finset ι) (f:ι→ ℕ→ Zao) (x:ι→ Zao)
  (h:∀ i∈ S,Near (f i) (x i)):Near (fun a=> ∏ i∈ S,f i a) (∏ i∈ S,x i):=by
 classical
 induction S using Finset.induction_on with
 | empty=> simpa using Zfr 1
 | @insert t S ht ih=>
  simp only [Finset.prod_insert ht]
  exact Zfv (h t (Finset.mem_insert_self _ _)) (ih fun i hi=> h i (Finset.mem_insert_of_mem hi))
lemma ZfA {ι:Type*} [Fintype ι] [DecidableEq ι]
  {M:ℕ→ Matrix ι ι Zao} {A:Matrix ι ι Zao}
  (h:∀ i j,Near (fun a=> M a i j) (A i j)):Near (fun a=> (M a).det) A.det:=by
 simp_rw [Matrix.det_apply']
 exact Zfy _ _ _ fun π _=>
  Zfv (Zfr _) (Zfz _ _ _ fun j _=> h (π j) j)
lemma ZfB {f:ℕ→ Zao} {x:Zao} (hf:Near f x):
  Near (fun a=> f (a+1)) x:=by
 intro B
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp (hf B)
 exact Filter.eventually_atTop.mpr ⟨N,fun a ha=> hN (a+1) (by omega)⟩
lemma ZfC {f:ℕ→ Zao} {x y:Zao} (hx:Near f x) (hy:Near f y):x=y:=by
 by_contra hne
 obtain ⟨u,hu⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr (sub_ne_zero.mpr hne))
 have he:∀ᶠ a:ℕ in Filter.atTop,((u+1:ℤ):WithTop ℤ)≤ (x-y).orderTop:=by
  filter_upwards [hx (u+1),hy (u+1)] with a ha hb
  have hh:((u+1:ℤ):WithTop ℤ)≤ (-(f a-x)).orderTop:=by
   rwa [HahnSeries.orderTop_neg]
  rw [show x-y=-(f a-x)+(f a-y) by ring]
  exact (le_min hh hb).trans HahnSeries.min_orderTop_le_orderTop_add
 have hh:=he.exists
 obtain ⟨a,ha⟩:=hh
 rw [← hu,WithTop.coe_le_coe] at ha
 omega
section
variable [Yp:Phase]
lemma ZfD {s:ℕ} (hs:0 < s) (C B:ℤ):
  ∀ᶠ a:ℕ in Filter.atTop,(B:WithTop ℤ)≤
   (((s:ℤ)*(2*(a:ℤ)+(2-Yp.bit.val)-C):ℤ):WithTop ℤ):=by
 refine Filter.eventually_atTop.mpr ⟨(max B 0+C).toNat,fun a ha=> ?_⟩
 have hA:max B 0+C≤ (a:ℤ):=by omega
 rw [WithTop.coe_le_coe]
 exact (show B≤ 2*(a:ℤ)+(2-Yp.bit.val)-C by omega).trans
  (le_mul_of_one_le_left (by omega) (by exact_mod_cast hs))
lemma ZfE {f:ℕ→ Zao} {x:Zao} (hf:Near f x):
  Near (fun a=> -f a) (-x):=by
 intro B
 filter_upwards [hf B] with a ha
 rw [show -f a - -x=-(f a-x) by ring,HahnSeries.orderTop_neg]
 exact ha
lemma ZfF {s:ℕ} (hs:0 < s) {f:ℕ→ Zao} {x:Zao} (C:ℤ)
  (h:∀ a:ℕ,((((s:ℤ)*(2*(a:ℤ)+(2-Yp.bit.val)-C)):ℤ):WithTop ℤ)≤ (f a-x).orderTop):
  Near f x:=by
 intro B
 filter_upwards [ZfD hs C B] with a ha
 exact ha.trans (h a)
lemma ZfG {H d s α a r l:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α)
  (hl:0 < l):
  ((((s:ℤ)*((α:ℤ)-ZdU d a r)):ℤ):WithTop ℤ)≤
   (ZdT H d s α a r l).orderTop:=by
 rw [ZdT,HahnSeries.orderTop_mul,ZdS hs hα]
 refine le_trans ?_ (add_le_add_right ZdG _)
 rw [← WithTop.coe_add,WithTop.coe_le_coe,← mul_add]
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
 have hloss:=ZdW (H:=H) (α:=0) (a:=a) (r:=r) hd l
 have he:ZdH H d α a l=ZdH H d 0 a l+(α:ℤ)*(H+1)*l:=by
  unfold ZdH; push_cast; ring
 rw [he]
 have ha:(α:ℤ)≤ (α:ℤ)*(H+1)*l:=
  (le_mul_of_one_le_right (by positivity) (by omega)).trans
   (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hl))
 linarith
lemma ZfH {H d s α a r:ℕ} (hd:0 < d) (hs:0 < s) (hα:0 < α):
  ((((s:ℤ)*((α:ℤ)-ZdU d a r)):ℤ):WithTop ℤ)≤
   (moment H d s α a r hd hs hα-ZdT H d s α a r 0).orderTop:=by
 rw [HahnSeries.le_orderTop_iff_forall]
 intro z hz
 rw [moment,HahnSeries.coeff_sub,HahnSeries.SummableFamily.coeff_hsum]
 rw [finsum_eq_single _ 0]
 ·exact sub_self _
 ·intro l hl
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop
   (hz.trans_le (ZfG hd hs hα (Nat.pos_of_ne_zero hl)))
lemma ZfI {H d s α a r:ℕ} (hs:0 < s) (hα:0 < α):
  ((((s:ℤ)*((α:ℤ)-ZdU d a r)):ℤ):WithTop ℤ)≤
   (ZdT H d s α a r 0-qInt s (-(r:ℤ)*a)).orderTop:=by
 have hn:1-qInt s (α+2*a:ℕ)≠ 0:=Zav hs (by exact_mod_cast
  (show 0 < α+2*a by omega))
 push_cast at hn
 have hw:ZdI H d s α a 0=1:=by
  simp [ZdI,ZdH,ZbX,Zap,hn]
 rw [ZdT,hw,one_mul]
 simp only [Nat.mul_zero,Nat.add_zero,ZdB]
 rw [Finset.sum_range_succ']
 simp only [Nat.cast_zero,mul_zero,zero_sub,zero_add,add_sub_cancel_right]
 apply Zay
 intro b _
 rw [Zar,WithTop.coe_le_coe]
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
 have h₁:(0:ℤ)≤ (α:ℤ)*b:=by positivity
 have h₂:(0:ℤ)≤ (2*((b:ℤ)+1))*a:=by positivity
 have h₃:(0:ℤ)≤ (d:ℤ)*((r:ℤ)+1)^2:=by positivity
 simp only [ZdU,Nat.cast_succ]
 linarith
lemma ZfJ {H d s:ℕ} (hd:0 < d) (hs:0 < s) (a r:ℕ):
  Near (fun u=> moment H d s (2*u+(2-Yp.bit.val)) a r hd hs (by omega)) (qInt s (-(r:ℤ)*a)):=by
 apply ZfF hs (ZdU d a r)
 intro u
 have hα:0 < 2*u+(2-Yp.bit.val):=by omega
 rw [show moment H d s (2*u+(2-Yp.bit.val)) a r hd hs hα-qInt s (-(r:ℤ)*a)=
  (moment H d s (2*u+(2-Yp.bit.val)) a r hd hs (by omega)-ZdT H d s (2*u+(2-Yp.bit.val)) a r 0)+
  (ZdT H d s (2*u+(2-Yp.bit.val)) a r 0-qInt s (-(r:ℤ)*a)) by ring]
 simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show Yp.bit.val≤ 2 by omega)] using
  (le_min (ZfH (H:=H) (a:=a) (r:=r) hd hs hα)
   (ZfI (H:=H) (d:=d) (a:=a) (r:=r) hs hα)).trans
   HahnSeries.min_orderTop_le_orderTop_add
lemma ZfK (s a step:ℕ):
  ((↑(s*a:ℕ):ℤ):WithTop ℤ)≤ (ZaC s a step-1).orderTop:=by
 have hf (n M:ℕ) (hn:n < s*a):
   PowerSeries.coeff n (ZaA s a step M)=PowerSeries.coeff n 1:=by
  induction M with
  | zero=> simp [ZaA]
  | succ M ih=>
   unfold ZaA at*
   rw [Finset.prod_range_succ,ZaD _ _,ih]
   exact hn.trans_le (Nat.mul_le_mul_left s (Nat.le_add_right _ _))
 rw [HahnSeries.le_orderTop_iff_forall]
 intro z hz
 rw [HahnSeries.coeff_sub,sub_eq_zero]
 by_cases hi:z < 0
 ·have hh (p:PowerSeries ℚ):(HahnSeries.ofPowerSeries ℤ ℚ p).coeff z=0:=by
   rw [HahnSeries.ofPowerSeries_apply]
   apply HahnSeries.embDomain_of_notMem_range
   rintro ⟨n,hn⟩
   change (n:ℤ)=z at hn
   omega
  simpa only [ZaC,map_one] using (hh (ZaB s a step)).trans (hh 1).symm
 ·obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  conv_rhs=> rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_one]
  change (HahnSeries.ofPowerSeries ℤ ℚ (ZaB s a step)).coeff (n:ℤ)=
   (HahnSeries.ofPowerSeries ℤ ℚ 1).coeff (n:ℤ)
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff]
  rw [ZaB,Zaz,PowerSeries.coeff_mk]
  exact hf n (n+1) (by exact_mod_cast (WithTop.coe_lt_coe.mp hz))
lemma ZfL {s:ℕ} (hs:0 < s) (shift step:ℕ):
  Near (fun u=> ZaC s (2*u+(2-Yp.bit.val)+shift) step) 1:=by
 apply ZfF hs 0
 intro a
 refine (WithTop.coe_le_coe.mpr ?_).trans (ZfK s _ _)
 push_cast
 exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
lemma ZfM {s:ℕ} (hs:0 < s) (a:ℕ):
  Near (fun u=> point s (2*u+(2-Yp.bit.val)) a) (qInt s (-(a:ℤ))):=by
 apply ZfF hs 0
 intro u
 rw [point,add_sub_cancel_left,Zar,WithTop.coe_le_coe]
 push_cast
 exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
def ZfN (s a:ℕ):Zao:=qInt s (-(a:ℤ))
lemma ZfO {d s:ℕ} (hs:0 < s):
  ZeF (fun i:Fin d=> ZfN s i.val)≠ 0:=by
 unfold ZeF
 refine Finset.prod_ne_zero_iff.mpr fun i _=> Finset.prod_ne_zero_iff.mpr fun j hj=> ?_
 have hj':i.val < j.val:=(Finset.mem_filter.mp hj).2
 intro hf
 have he:=congrArg HahnSeries.orderTop (sub_eq_zero.mp hf)
 simp only [ZfN,Zar,WithTop.coe_inj] at he
 have hn:(s:ℤ)≠ 0:=by exact_mod_cast (Nat.ne_of_gt hs)
 have:=mul_left_cancel₀ hn he
 omega
lemma ZfP {d s:ℕ} (hs:0 < s):
  Near (fun a=> ZeN d s (2*a+(2-Yp.bit.val)))
   (ZeF (fun i:Fin d=> ZfN s i.val))⁻¹:=by
 unfold ZeN
 simp only [div_eq_mul_inv]
 rw [← one_mul ((ZeF (fun i:Fin d=> ZfN s i.val))⁻¹)]
 apply Zfv
 ·unfold ZeL
  simpa only [Nat.add_assoc,Finset.prod_const_one] using Zfz (Finset.range (d+1))
   (fun r a=> (ZaC s (2*a+(2-Yp.bit.val)+(d+r)) 2)⁻¹) (fun _=> 1)
   (fun r _=> by simpa only [inv_one] using Zfx (ZfL hs (d+r) 2) one_ne_zero)
 ·apply Zfx _ (ZfO hs)
  unfold ZeF
  refine Zfz _ _ _ fun i _=> Zfz _ _ _ fun j _=> ?_
  simpa only [sub_eq_add_neg,ZfN] using Zfu (ZfM hs j.val) (ZfE (ZfM hs i.val))
def ZfQ (H d s:ℕ):Matrix (Fin d) (Fin (H+d)) Zao:=
 fun i j=> (ZfN s i.val)^j.val
def ZfR (H d s:ℕ) (h:State H d):Zao:=
 (ZeF (fun i:Fin d=> ZfN s i.val))⁻¹*Zfe (ZfQ H d s) h
lemma ZfS {H d s:ℕ} (hd:0 < d) (hs:0 < s) (h:State H d):
  Near (fun a=> Zfh H d s (2*a+(2-Yp.bit.val)) hd hs (by omega) h) (ZfR H d s h):=by
 unfold Zfh ZfR Zfe
 apply Zfv (ZfP hs)
 apply Zfv (Zfr _)
 apply ZfA
 intro a r
 let j:=(Zbg (Zba h) r).val
 have he:ZfN s a.val^j=qInt s (-(j:ℤ)*a.val):=by
  unfold ZfN
  rw [Zat]
  congr 1
  ring
 change Near (fun u=> moment H d s (2*u+(2-Yp.bit.val)) a.val j hd hs (by omega)) (ZfN s a.val^j)
 rw [he]
 exact ZfJ hd hs a.val j
def ZfT (H d:ℕ):State H d:=
 ⟨fun _=> ⟨H,Nat.lt_succ_self _⟩,fun _ _ _=> le_rfl⟩
lemma ZfU {H d:ℕ} (i:Fin H):ZaU (ZfT H d) i=d:=by
 simp [ZaU,ZfT,i.isLt]
lemma ZfV {H d:ℕ} (i:Fin H):
  ((Zba (ZfT H d)).val i).val=d+i.val:=by
 change ZaU (ZfT H d) i.rev+i.val=_
 rw [ZfU]
lemma ZfW {H d s:ℕ} (g:State H d):
  ZbO s (ZfT H d) g=if g=ZfT H d then (-1:Zao)^(H*d) else 0:=by
 by_cases hg:g=ZfT H d
 ·subst g
  rw [if_pos rfl,ZbO,Matrix.det_of_isLowerTriangular]
  ·have hd (i:Fin H):(phi s (ZfT H d)) i ((Zba (ZfT H d)).val i)=
     (-1:Zao)^d*qInt s (d.choose 2):=by
    rw [phi,ZfV,ZfU,Polynomial.coeff_X_pow_mul,Zck]
   simp_rw [Matrix.submatrix_apply,id_eq,hd,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
   rw [mul_pow,Zat,← pow_mul,mul_left_comm,← Zaq,mul_comm d H]
   have he:-(H:ℤ)*d.choose 2+(d.choose 2:ℤ)*H=0:=by ring
   rw [he,Zap,mul_one]
  ·intro i j hij
   apply Zdp
   change ((Zba (ZfT H d)).val i).val < ((Zba (ZfT H d)).val j).val
   rw [ZfV,ZfV]
   exact Nat.add_lt_add_left (show i.val < j.val from hij) d
 ·rw [if_neg hg]
  have hex:∃ i:Fin H,parts g i < d:=by
   by_contra! hh
   apply hg
   apply ZcN
   funext i
   change parts g i=ZaU (ZfT H d) i.rev
   rw [ZfU]
   exact le_antisymm (ZcH g i) (hh i)
  obtain ⟨i,hi⟩:=hex
  apply Zdr (i:=i)
  change parts g i+i.val < ((Zba (ZfT H d)).val i).val
  rw [ZfV]
  omega
lemma ZfX {H d:ℕ}:
  Zbg (Zba (ZfT H d))=
   Fin.castLEOrderEmb (Nat.le_add_left d H):=by
 unfold Zbg
 symm
 apply Finset.orderEmbOfFin_unique'
 intro a
 rw [Zbf,Finset.mem_sdiff]
 refine ⟨Finset.mem_univ _,?_⟩
 intro hh
 obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hh
 have he:=congrArg Fin.val hb
 rw [ZfV] at he
 change d+b.val=a.val at he
 have:=a.isLt
 omega
lemma ZfY {H d s:ℕ} (hs:0 < s):
  ZfR H d s (ZfT H d)=(-1:Zao)^(H*d):=by
 unfold ZfR Zfe Zfd
 rw [ZfX]
 have he:(ZfQ H d s).submatrix id (Fin.castLEOrderEmb (Nat.le_add_left d H))=
   Matrix.vandermonde (fun i:Fin d=> ZfN s i.val):=rfl
 rw [he,Matrix.det_vandermonde]
 have hprod:(∏ i:Fin d,∏ j∈ Finset.Ioi i,(ZfN s j.val-ZfN s i.val))=
   ZeF (fun i:Fin d=> ZfN s i.val):=by
  unfold ZeF
  congr 1
  funext i
  rw [show Finset.Ioi i=Finset.univ.filter (i < ·) by ext j; simp]
 rw [hprod,mul_left_comm,inv_mul_cancel₀ (ZfO hs),mul_one]
 simp [ZfU,Finset.sum_const,nsmul_eq_mul]
def ZfZ (H d s:ℕ) (hd:0 < d) (hs:0 < s) (a:ℕ):State H d→ Zao:=
 ((ZbO s)⁻¹).mulVec (Zfh H d s (2*a+(2-Yp.bit.val)) hd hs (by omega))
lemma Zga {H d s:ℕ} (hd:0 < d) (hs:0 < s) (a:ℕ):
  ZfZ H d s hd hs a=(Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val)))).mulVec
   (ZfZ H d s hd hs (a+1)):=by
 let B:=ZbO (H:=H) (d:=d) s
 change B⁻¹.mulVec (Zfh H d s (2*a+(2-Yp.bit.val)) hd hs (by omega))=
  (Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val)))).mulVec
   (B⁻¹.mulVec (Zfh H d s (2*(a+1)+(2-Yp.bit.val)) hd hs (by omega)))
 rw [Zfq hd hs (show 0 < 2*a+(2-Yp.bit.val) by omega),Matrix.mulVec_mulVec,
  Matrix.mulVec_mulVec,← Zdv hs]
 have h:Zfh H d s (2*a+(2-Yp.bit.val)+2) hd hs (by omega)=
   Zfh H d s (2*(a+1)+(2-Yp.bit.val)) hd hs (by omega):=by congr 1; omega
 rw [h]
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show Yp.bit.val≤ 2 by omega),B]
lemma Zgb {f:ℕ→ Zao} {x:Zao} (h:Near f x) (n:ℕ):
  Near (fun a=> f a^n) (x^n):=by
 induction n with
 | zero=> simpa using Zfr 1
 | succ n ih=> simpa only [pow_succ] using Zfv ih h
lemma Zgc {s:ℕ} (hs:0 < s):
  Near (fun a:ℕ=> qInt s (2*(a:ℤ)+(2-Yp.bit.val))) 0:=by
 apply ZfF hs 0
 intro a
 simp only [sub_zero,Zar,le_refl]
lemma Zgd {H d s:ℕ} (hs:0 < s) (h g:State H d):
  Near (fun a:ℕ=> Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g) (Zbk s 0 h g):=by
 by_cases hv:Zbh h g
 ·simp only [Zbk,if_pos hv]
  refine Zfv (Zfv (Zgb (Zgc hs) _) (Zfr _))
   (Zfy _ _ _ fun j _=> Zgb (Zgc hs) j)
 ·simpa only [Zbk,if_neg hv] using Zfr 0
lemma Zge {H d:ℕ} (s:ℕ) (h g:State H d):
  Zbk s 0 h g=if g=Zbp h then 1 else 0:=by
 have hs:(∑ r∈ Finset.range (Zbj h g+1),(0:Zao)^r)=1:=by
  rw [Finset.sum_eq_single 0]
  ·simp
  ·intro i _ hi
   exact zero_pow hi
  ·simp
 by_cases hv:Zbh h g
 ·by_cases hsum:∑ r,Zbi h g r=0
  ·have he:=(Zbs h g).mp ⟨hv,hsum⟩
   rw [if_pos he]
   simp only [Zbk,if_pos hv,hsum,pow_zero,one_mul,hs,mul_one,
    Zbr hsum,Nat.cast_zero,mul_zero,Finset.sum_const_zero,Zap]
  ·have hne:g≠ Zbp h:=fun he=> hsum ((Zbs h g).mpr he).2
   simp [Zbk,hv,hne,zero_pow hsum]
 ·have hne:g≠ Zbp h:=fun he=> hv ((Zbs h g).mpr he).1
  simp [Zbk,hv,hne]
lemma Zgf {ι κ:Type*} [Fintype κ] {F:ℕ→ Matrix ι κ Zao}
  {T:Matrix ι κ Zao} {v:ℕ→ κ→ Zao} {w:κ→ Zao}
  (hF:∀ i j,Near (fun a=> F a i j) (T i j)) (hv:∀ j,Near (fun a=> v a j) (w j))
  (i:ι):Near (fun a=> (F a).mulVec (v a) i) (T.mulVec w i):=by
 simp only [Matrix.mulVec,dotProduct]
 exact Zfy _ _ _ fun j _=> Zfv (hF i j) (hv j)
lemma Zgg {H d:ℕ} (s:ℕ) (v:State H d→ Zao)
  (hv:v=(Zbk s 0).mulVec v) (h g:State H d):v h=v g:=by
 let z:State H d→ State H d:=Zbp
 have he (h':State H d):v h'=v (z h'):=by
  have hh:=congrFun hv h'
  simpa only [Matrix.mulVec,dotProduct,Zge,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
   Finset.mem_univ,if_true,z] using hh
 have hz (k:ℕ) (h':State H d) (i:ℕ):ZaP (z^[k] h') i=ZaP h' (i+k):=by
  induction k generalizing i with
  | zero=> simp
  | succ k ih=> rw [Function.iterate_succ_apply',show z=@Zbp H d from rfl,
    Zbq,← show z=@Zbp H d from rfl,ih]; congr 1; omega
 have hi (k:ℕ) (h':State H d):v h'=v (z^[k] h'):=by
  induction k with
  | zero=> rfl
  | succ k ih=> rw [Function.iterate_succ_apply']; exact ih.trans (he _)
 have hfin:z^[d] h=z^[d] g:=by
  apply ZaO
  intro i
  rw [← ZaQ (z^[d] h) i,← ZaQ (z^[d] g) i,hz,hz,
   ZaR _ (by omega),ZaR _ (by omega)]
 exact (hi d h).trans ((congrArg v hfin).trans (hi d g).symm)
lemma Zgh {H d s:ℕ} (hs:0 < s):
  ((ZbO s)⁻¹).mulVec (ZfR H d s) (ZfT H d)=1:=by
 let B:=ZbO (H:=H) (d:=d) s
 let v:=B⁻¹.mulVec (ZfR H d s)
 have hB:IsUnit B.det:=Zdu hs
 have he:B.mulVec v=ZfR H d s:=by
  rw [show v=B⁻¹.mulVec (ZfR H d s) from rfl,Matrix.mulVec_mulVec,
   Matrix.mul_nonsing_inv _ hB,Matrix.one_mulVec]
 have ht:=congrFun he (ZfT H d)
 change ((B.mulVec v) (ZfT H d))=_ at ht
 simp only [Matrix.mulVec,dotProduct,B,ZfW,ite_mul,zero_mul,Finset.sum_ite_eq',
  Finset.mem_univ,if_true,ZfY hs] at ht
 have hn:(-1:Zao)^(H*d)≠ 0:=pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
 apply mul_left_cancel₀ hn
 exact ht.trans (mul_one _).symm
set_option maxHeartbeats 800000 in
lemma Zgi {H d s:ℕ} (hd:0 < d) (hs:0 < s):
  ZbK (fun a=> ((ZbO s)⁻¹).mulVec
   (Zfh H d s (2*a+(2-Yp.bit.val)) hd hs (by omega))):=by
 let B:=ZbO (H:=H) (d:=d) s
 let v:=B⁻¹.mulVec (ZfR H d s)
 let u:=ZfZ H d s hd hs
 have hu (h:State H d):Near (fun a=> u a h) (v h):=
  Zgf (F:=fun _=> B⁻¹) (fun _ _=> Zfr _)
   (ZfS hd hs) h
 have hv:v=(Zbk s 0).mulVec v:=by
  funext h
  apply ZfC (hu h)
  have hh:=Zgf (F:=fun a=> Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))))
   (Zgd hs) (v:=fun a=> u (a+1)) (fun j=> ZfB (hu j)) h
  change Near (fun a=> (Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val)))).mulVec
   (ZfZ H d s hd hs (a+1)) h) _ at hh
  simpa only [← Zga hd hs] using hh
 have hv₁ (h:State H d):v h=1:=
  (Zgg s v hv h (ZfT H d)).trans (Zgh hs)
 change ZbK u
 intro N
 have he:∀ᶠ a:ℕ in Filter.atTop,∀ h:State H d,
   ((N+1:ℤ):WithTop ℤ)≤ (u a h-1).orderTop:=
  Filter.eventually_all.mpr fun h=> by simpa only [hv₁ h] using hu h (N+1)
 obtain ⟨A,hA⟩:=Filter.eventually_atTop.mp he
 exact ⟨A,fun a ha h j hj=> HahnSeries.coeff_eq_zero_of_lt_orderTop
  ((WithTop.coe_lt_coe.mpr (by omega:j < N+1)).trans_le (hA a ha h))⟩
lemma Zgj {H d s:ℕ} (hd:0 < d) (hs:0 < s) (a:ℕ):
  (tail s a:State H d→ Zao)=((ZbO s)⁻¹).mulVec
   (Zfh H d s (2*a+(2-Yp.bit.val)) hd hs (by omega)):=by
 exact funext fun h=> (ZbM hs (ZfZ H d s hd hs)
  (fun j g=> congrFun (Zga hd hs j) g) (Zgi hd hs) a h).symm
abbrev Zgk (d:ℕ):=Fin (d+2) × Fin (d+1)
def Zgl {d:ℕ} (c:Zgk d):Zab d:=(-(c.1.val:ℤ)-1,c.2)
def Zgm {H d:ℕ} (boundary:Fin (d+1)→ ℕ)
  (f:Zgk d→ Fin (H+1)) (c:Zgk d):ℕ:=
 let label:=(cellOf (Zgl c)).2
 if 0 < label then (f c).val else if -1≤ label then boundary c.2 else 0
def Zgn (d:ℕ):Finset (Finset (Zgk d)):=
 (Finset.univ:Finset (Zgk d)).powerset.filter fun C=>
  ∀ a∈ C,∀ b∈ C,within (Zgl a) (Zgl b)∨
   within (Zgl b) (Zgl a)
def Zgo {H d:ℕ} (s:ℕ) (boundary:Fin (d+1)→ ℕ) (h:State H d):Zao:=
 ∑ f:Zgk d→ Fin (H+1),
  if (∀ c,(cellOf (Zgl c)).2≤ 0→ (f c).val=0)∧
    (∀ C∈ Zgn d,(∑ c∈ C,Zgm boundary f c)≤ H)∧
    (∀ r:Fin d,ZaP h r.val=
     ((Zgn d).filter fun C=> ∀ c∈ C,(r.val:ℤ)≤ Zae (Zgl c)).sup
      fun C=> ∑ c∈ C,Zgm boundary f c) then
   qInt s (∑ c,(cellOf (Zgl c)).2.toNat*(f c).val:ℕ)
  else 0
def Zgp (d:ℕ) (a:ℤ):Finset (Zab d):=
 Finset.univ.image (fun r:Fin (d+1)=> (a,r))
lemma Zgq {d:ℕ} (a:ℤ) (i:Zab d):i∈ Zgp d a↔ i.1=a:=by
 constructor
 ·rintro hi
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hi
  rfl
 ·intro hi
  exact Finset.mem_image.mpr ⟨i.2,Finset.mem_univ _,Prod.ext hi.symm rfl⟩
def Zgr {d:ℕ} (S:Finset (Zab d)) (b:ℤ):Finset (Finset (Zab d)):=
 S.powerset.filter (fun C=> nested C∧ ∀ i∈ C,b≤ Zae i)
lemma Zgs {d:ℕ} (S:Finset (Zab d)) (b:ℤ) (C:Finset (Zab d)):
  C∈ Zgr S b↔ C ⊆ S∧ nested C∧ ∀ i∈ C,b≤ Zae i:=by
 simp only [Zgr,Finset.mem_filter,Finset.mem_powerset]
def Zgt {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (b:ℤ):ℕ:=
 (Zgr S b).sup (fun C=> ∑ i∈ C,e i)
lemma Zgu {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (b:ℤ):
  ∃ C∈ Zgr S b,Zgt S e b=∑ i∈ C,e i:=by
 refine Finset.exists_mem_eq_sup _ ⟨∅,?_⟩ _
 rw [Zgs]
 simp [nested]
lemma Zgv {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (b:ℤ)
  (h:∀ i∈ S,Zae i < b):Zgt S e b=0:=by
 apply Nat.eq_zero_of_le_zero
 apply Finset.sup_le
 intro C hC
 have hc:=(Zgs S b C).mp hC
 have he:C=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>
  (not_le_of_gt (h i (hc.1 hi))) (hc.2.2 i hi)
 simp [he]
lemma Zgw {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (a:ℤ)
  (hold:∀ i∈ S,i.1 < a) (r:Fin (d+1)):
  Zgt (S ∪ Zgp d a) e (a+r.val)=
   e (a,r)+max (Zgt S e (a+r.val)) (Zgt (S ∪ Zgp d a) e (a+r.val+1)):=by
 let T:=S ∪ Zgp d a
 let p:Zab d:=(a,r)
 let b:ℤ:=a+r.val
 have hp:p∈ T:=Finset.mem_union_right _ ((Zgq a p).mpr rfl)
 have hleft (q:Zab d) (hq:q∈ T):q.1≤ a:=by
  rcases Finset.mem_union.mp hq with hq | hq
  ·exact (hold q hq).le
  ·rw [(Zgq a q).mp hq]
 change Zgt T e b=e p+max (Zgt S e b) (Zgt T e (b+1))
 refine le_antisymm (Finset.sup_le fun C hc=> ?_) ?_
 ·obtain ⟨hsub,hn,hr⟩:=(Zgs T b C).mp hc
  let A:=C.erase p
  have hAc:A ⊆ C:=Finset.erase_subset p C
  have hstrength (q:Zab d) (hq:q∈ A) (hqa:q.1=a):b+1≤ Zae q:=by
   have h:=hr q (hAc hq)
   have hneq:q.2.val≠ r.val:=by
    intro he
    apply (Finset.mem_erase.mp hq).1
    exact Prod.ext hqa (Fin.ext he)
   change a+r.val≤ q.1+q.2.val at h
   change a+r.val+1≤ q.1+q.2.val
   omega
  have hsum:(∑ i∈ C,e i)≤ e p+∑ i∈ A,e i:=by
   by_cases hpC:p∈ C
   ·have hh:=Finset.sum_erase_add C e hpC
    change (∑ i∈ A,e i)+e p=_ at hh
    omega
   ·have he:A=C:=Finset.erase_eq_of_notMem hpC
    rw [he]
    omega
  apply hsum.trans
  apply Nat.add_le_add_left
  by_cases he:∃ q∈ A,q.1=a
  ·obtain ⟨q,hq,hqa⟩:=he
   apply le_max_of_le_right
   apply Finset.le_sup (f:=fun C=> ∑ i∈ C,e i)
   refine (Zgs T (b+1) A).mpr ⟨hAc.trans hsub,
    fun i hi j hj=> hn i (hAc hi) j (hAc hj),?_⟩
   intro x hx
   by_cases hxa:x.1=a
   ·exact hstrength x hx hxa
   ·rcases hn x (hAc hx) q (hAc hq) with h | h
    ·exact False.elim (hxa ((hleft x (hsub (hAc hx))).antisymm (hqa ▸ h.1)))
    ·exact (hstrength q hq hqa).trans h.2
  ·apply le_max_of_le_left
   apply Finset.le_sup (f:=fun C=> ∑ i∈ C,e i)
   refine (Zgs S b A).mpr ⟨?_,fun i hi j hj=> hn i (hAc hi) j (hAc hj),
    fun i hi=> hr i (hAc hi)⟩
   intro i hi
   rcases Finset.mem_union.mp (hsub (hAc hi)) with h | h
   ·exact h
   ·exact (he ⟨i,hi,(Zgq a i).mp h⟩).elim
 ·have insert_bound (C:Finset (Zab d)) (hC:C∈ Zgr T b) (hpC:p ∉ C):
    e p+∑ i∈ C,e i≤ Zgt T e b:=by
   obtain ⟨hsub,hn,hr⟩:=(Zgs T b C).mp hC
   have hwithin (q:Zab d) (hq:q∈ C):within p q:=⟨hleft q (hsub hq),hr q hq⟩
   have hmem:insert p C∈ Zgr T b:=by
    apply (Zgs T b _).mpr
    refine ⟨Finset.insert_subset_iff.mpr ⟨hp,hsub⟩,?_,?_⟩
    ·intro i hi j hj
     rw [Finset.mem_insert] at hi hj
     rcases hi with rfl | hi <;> rcases hj with rfl | hj
     ·exact Or.inl ⟨le_rfl,le_rfl⟩
     ·exact Or.inl (hwithin j hj)
     ·exact Or.inr (hwithin i hi)
     ·exact hn i hi j hj
    ·intro i hi
     rcases Finset.mem_insert.mp hi with rfl | hi
     ·exact le_rfl
     ·exact hr i hi
   simpa only [Finset.sum_insert hpC,Zgt] using
    (Finset.le_sup (f:=fun C=> ∑ i∈ C,e i) hmem:(∑ i∈ insert p C,e i)≤ Zgt T e b)
  rw [← max_add_add_left]
  apply max_le
  ·obtain ⟨C,hC,hc⟩:=Zgu S e b
   obtain ⟨hsub,hn,hr⟩:=(Zgs S b C).mp hC
   rw [hc]
   exact insert_bound C ((Zgs T b C).mpr
    ⟨hsub.trans Finset.subset_union_left,hn,hr⟩) (fun h=> (lt_irrefl a) (hold p (hsub h)))
  ·obtain ⟨C,hC,hc⟩:=Zgu T e (b+1)
   obtain ⟨hsub,hn,hr⟩:=(Zgs T (b+1) C).mp hC
   rw [hc]
   exact insert_bound C ((Zgs T b C).mpr
    ⟨hsub,hn,fun i hi=> (le_add_of_nonneg_right (by decide:(0:ℤ)≤ 1)).trans (hr i hi)⟩)
    (fun h=> by have hh:=hr p h; change b+1≤ b at hh; omega)
def Zgx {d:ℕ} (e:Zab d→ ℕ) (a:ℤ) (r:ℕ):ℕ:=
 if h:r≤ d then e (a,⟨r,Nat.lt_succ_of_le h⟩) else 0
lemma Zgy {H d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (a:ℤ)
  (hold:∀ i∈ S,i.1 < a) (h:State H d)
  (hh:∀ r:Fin d,ZaP h r.val=Zgt S e (a+r.val))
  (r:ℕ) (hr:r≤ d+1):
  Zgt (S ∪ Zgp d a) e (a+r)=Zbl h (Zgx e a) r:=by
 have hprev (j:ℕ):ZaP h j=Zgt S e (a+j):=by
  by_cases hj:j < d
  ·exact hh ⟨j,hj⟩
  ·rw [ZaR h (Nat.le_of_not_gt hj)]
   symm
   apply Zgv
   intro i hi
   have hi':=hold i hi
   have hlen:=i.2.isLt
   change i.1+i.2.val < a+j
   omega
 induction hr using Nat.decreasingInduction with
 | self=>
  rw [Zbm]
  apply Zgv
  intro i hi
  have hlen:=i.2.isLt
  have hle:i.1≤ a:=by
   rcases Finset.mem_union.mp hi with hi | hi
   ·exact (hold i hi).le
   ·exact ((Zgq a i).mp hi).le
  change i.1+i.2.val < a+(d+1:ℕ)
  omega
 | of_succ r hr ih=>
  have hrd:r≤ d:=Nat.le_of_lt_succ hr
  have he:=Zgw S e a hold (⟨r,hr⟩:Fin (d+1))
  change Zgt (S ∪ Zgp d a) e (a+r)=
    e (a,⟨r,hr⟩)+max (Zgt S e (a+r)) (Zgt (S ∪ Zgp d a) e (a+r+1)) at he
  rw [he,Zbn h (Zgx e a) hrd,hprev r,Zgx,dif_pos hrd]
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc] at ih
  rw [ih]
def Zgz {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (H:ℕ):Prop:=
 ∀ C ⊆ S,nested C→ (∑ i∈ C,e i)≤ H
lemma ZgA {d H:ℕ} {S:Finset (Zab d)} {e:Zab d→ ℕ}
  (h:Zgz S e H) (b:ℤ):Zgt S e b≤ H:=by
 apply Finset.sup_le
 intro C hC
 obtain ⟨hsub,hn,_⟩:=(Zgs S b C).mp hC
 exact h C hsub hn
lemma ZgB {d H:ℕ} {S:Finset (Zab d)} {e:Zab d→ ℕ}
  (a:ℤ) (hold:∀ i∈ S,i.1 < a) (hb:Zgz S e H):
  Zgz (S ∪ Zgp d a) e H↔ Zgt (S ∪ Zgp d a) e a≤ H:=by
 constructor
 ·intro h
  exact ZgA h a
 ·intro h C hsub hn
  by_cases hex:∃ i∈ C,i.1=a
  ·obtain ⟨i,hi,ha⟩:=hex
   have hright (j:Zab d) (hj:j∈ C):a≤ Zae j:=by
    rcases Finset.mem_union.mp (hsub hj) with hj' | hj'
    ·have hi':a≤ Zae i:=by unfold Zae; rw [ha]; omega
     rcases hn i hi j hj with h | h
     ·exact hi'.trans h.2
     ·exact False.elim ((not_le_of_gt (hold j hj')) (ha ▸ h.1))
    ·unfold Zae
     rw [(Zgq a j).mp hj']
     omega
   have hm:=(Zgs (S ∪ Zgp d a) a C).mpr ⟨hsub,hn,hright⟩
   exact (Finset.le_sup (f:=fun C=> ∑ i∈ C,e i) hm).trans h
  ·apply hb C _ hn
   intro i hi
   rcases Finset.mem_union.mp (hsub hi) with hh | hh
   ·exact hh
   ·exact (hex ⟨i,hi,(Zgq a i).mp hh⟩).elim
lemma ZgC {H d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (a:ℤ)
  (hold:∀ i∈ S,i.1 < a) (hb:Zgz S e H) (h g:State H d)
  (hh:∀ r:Fin d,ZaP h r.val=Zgt S e (a+r.val)):
  (Zbh h g∧ (∀ r:Fin d,Zgx e a (r.val+1)=Zbi h g r)∧
   Zgx e a 0≤ Zbj h g)↔
  Zgz (S ∪ Zgp d a) e H∧
   ∀ r:Fin d,ZaP g r.val=Zgt (S ∪ Zgp d a) e (a+r.val+1):=by
 rw [Zbo h g _ (fun r hr=> dif_neg (not_le_of_gt hr)),ZgB a hold hb]
 have hzero:=Zgy S e a hold h hh 0 (Nat.zero_le _)
 rw [Nat.cast_zero,add_zero] at hzero
 rw [hzero]
 have hstep (r:Fin d):Zgt (S ∪ Zgp d a) e (a+r.val+1)=
   Zbl h (Zgx e a) (r.val+1):=by
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
   Zgy S e a hold h hh (r.val+1) (Nat.succ_le_succ r.isLt.le)
 simp_rw [hstep]
 unfold Zbl
 rw [Finset.sup_le_iff]
 simp only [Finset.mem_Icc,Nat.zero_le,true_and,Nat.range_succ_eq_Icc_zero]
abbrev Column (H d:ℕ):=Fin (d+1)→ Fin (H+1)
def ZgD {H K d:ℕ} (h g:State H d) (f:Column K d):Prop:=
 Zbh h g∧ (∀ r:Fin d,(f r.succ).val=Zbi h g r)∧ (f 0).val≤ Zbj h g
def ZgE {H d:ℕ} (a:ℕ) (f:Column H d):ℕ:=
 ∑ r:Fin (d+1),(2*a+(2-Yp.bit.val)+r.val)*(f r).val
lemma ZgF {H K d:ℕ} (h g g':State H d) (f:Column K d)
  (h₁:ZgD h g f) (h₂:ZgD h g' f):g=g':=by
 let z (r:ℕ):=if hr:r≤ d then (f ⟨r,Nat.lt_succ_of_le hr⟩).val else 0
 have hz (r:ℕ) (hr:d < r):z r=0:=dif_neg (not_le_of_gt hr)
 have hg (g:State H d) (hleg:ZgD h g f):=
  have hp (i:Fin d):z (i.val+1)=Zbi h g i:=
   (show z (i.val+1)=(f i.succ).val from dif_pos i.isLt).trans (hleg.2.1 i)
  have h0:z 0≤ Zbj h g:=by
   dsimp only [z]
   rw [dif_pos (Nat.zero_le d)]
   rw [show (⟨0,Nat.lt_succ_of_le (Nat.zero_le d)⟩:Fin (d+1))=0 by exact Fin.ext rfl]
   exact hleg.2.2
  ((Zbo h g z hz).mp ⟨hleg.1,hp,h0⟩).2
 apply ZaO
 intro i
 rw [← ZaQ,← ZaQ,hg g h₁ i,hg g' h₂ i]
def ZgG {K d:ℕ} (a:ℤ) (f:Column K d):ℤ:=
 ∑ r:Fin (d+1),(2*a+(2-Yp.bit.val)+r.val)*(f r).val
lemma ZgH {H K d s:ℕ} (hK:H≤ K) (a:ℤ) (h g:State H d):
  Zbk s (qInt s (2*a+(2-Yp.bit.val))) h g=
   ∑ f:Column K d,if ZgD h g f then qInt s (ZgG a f) else 0:=by
 rw [Zbv,← Finset.sum_filter]
 by_cases hv:Zbh h g
 ·rw [if_pos hv]
  let F (z:ℕ) (hz:z∈ Finset.range (Zbj h g+1)):Column K d:=
   Fin.cases ⟨z,by
    have h₁:=Finset.mem_range.mp hz
    have h₂:Zbj h g≤ H:=Nat.sub_le ..
    omega⟩ (fun i=> ⟨Zbi h g i,by
     have h₁:=ZaS g i.val
     simp only [Zbi]
     omega⟩)
  refine Finset.sum_bij F ?_ ?_ ?_ ?_
  ·intro z hz
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,fun r=> rfl,?_⟩
   exact Nat.le_of_lt_succ (Finset.mem_range.mp hz)
  ·intro z hz z' hz' he
   exact congrArg (fun f:Column K d=> (f 0).val) he
  ·intro f hf
   have hh:=(Finset.mem_filter.mp hf).2
   refine ⟨(f 0).val,Finset.mem_range.mpr (Nat.lt_succ_of_le hh.2.2),?_⟩
   funext r
   induction r using Fin.cases with
   | zero=> apply Fin.ext; rfl
   | succ r=> exact Fin.ext (hh.2.1 r).symm
  ·intro z hz
   congr 1
   rw [ZgG,Fin.sum_univ_succ]
   simp only [F,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_zero,add_zero]
   simp_rw [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
   push_cast
   ring
 ·rw [if_neg hv]
  symm
  apply Finset.sum_eq_zero
  intro f hf
  exact (hv ((Finset.mem_filter.mp hf).2.1)).elim
lemma ZgI {H d s:ℕ} (a:ℤ) (h g:State H d):
  Zbk s (qInt s (2*a+(2-Yp.bit.val))) h g=
   ∑ f:Column H d,if ZgD h g f then qInt s (ZgG a f) else 0:=
 ZgH le_rfl a h g
lemma ZgJ {H d s:ℕ} (a:ℕ) (h g:State H d):
  Zbk s (qInt s (2*(a:ℤ)+(2-Yp.bit.val))) h g=
   ∑ f:Column H d,if ZgD h g f then qInt s (ZgE a f) else 0:=by
 rw [ZgI]
 simp only [ZgG,ZgE,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (show Yp.bit.val≤ 2 by omega)]
lemma ZgK {H K d:ℕ} {h g:State H d} {f:Column K d} (l:ℕ)
  (hh:∀ r < l,ZaP h r=H) (hv:ZgD h g f) (r:Fin (d+1))
  (hr:r.val < l):(f r).val=0:=by
 induction r using Fin.cases with
 | zero=>
  have h0:ZaP h 0=H:=hh 0 hr
  have hh':=hv.2.2
  rw [Zbj,h0,max_eq_left (ZaS g 0),Nat.sub_self] at hh'
  exact Nat.le_zero.mp hh'
 | succ i=>
  rw [hv.2.1 i,Zbi,hh (i.val+1) (by simpa only [Fin.val_succ] using hr),
   max_eq_left (ZaS g _)]
  exact Nat.sub_eq_zero_of_le (ZaS g _)
lemma ZgL {d:ℕ} (S:Finset (Zab d)) (e f:Zab d→ ℕ)
  (h:∀ i∈ S,e i=f i) (b:ℤ):Zgt S e b=Zgt S f b:=by
 unfold Zgt
 apply Finset.sup_congr rfl
 intro C hC
 exact Finset.sum_congr rfl fun i hi=> h i (((Zgs S b C).mp hC).1 hi)
lemma ZgM {d H:ℕ} (S:Finset (Zab d)) (e f:Zab d→ ℕ)
  (h:∀ i∈ S,e i=f i):Zgz S e H↔ Zgz S f H:=by
 constructor <;> intro hb C hC hn
 ·rw [← Finset.sum_congr (f:=e) rfl (fun i hi=> h i (hC hi))]
  exact hb C hC hn
 ·rw [Finset.sum_congr (g:=f) rfl (fun i hi=> h i (hC hi))]
  exact hb C hC hn
lemma ZgN {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ):
  Antitone (Zgt S e):=by
 intro a b hab
 apply Finset.sup_le
 intro C hC
 have hh:=(Zgs S b C).mp hC
 exact Finset.le_sup (f:=fun C=> ∑ i∈ C,e i)
  ((Zgs S a C).mpr ⟨hh.1,hh.2.1,fun i hi=> hab.trans (hh.2.2 i hi)⟩)
lemma ZgO {d:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ)
  (p:Zab d) (hp:p ∉ S)
  (hc:∀ i∈ S,e i≠ 0→ within p i) (b:ℤ):
  Zgt (insert p S) e b=Zgt S e b+if b≤ Zae p then e p else 0:=by
 apply le_antisymm
 ·apply Finset.sup_le
  intro C hC
  obtain ⟨hs,hn,hr⟩:=(Zgs (insert p S) b C).mp hC
  by_cases h:p∈ C
  ·have hd:C.erase p∈ Zgr S b:=by
    refine (Zgs S b _).mpr ⟨?_,?_,?_⟩
    ·intro i hi
     have hg:=Finset.mem_erase.mp hi
     exact (Finset.mem_insert.mp (hs hg.2)).resolve_left hg.1
    ·exact fun i hi j hj=> hn i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    ·exact fun i hi=> hr i (Finset.mem_of_mem_erase hi)
   rw [if_pos (hr p h),← Finset.sum_erase_add C e h]
   exact Nat.add_le_add_right (Finset.le_sup (f:=fun D=> ∑ i∈ D,e i) hd) _
  ·have hs':C ⊆ S:=fun i hi=> (Finset.mem_insert.mp (hs hi)).resolve_left (fun hg=> h (hg ▸ hi))
   exact (Finset.le_sup (f:=fun D=> ∑ i∈ D,e i) ((Zgs S b C).mpr
    ⟨hs',hn,hr⟩)).trans (Nat.le_add_right _ _)
 ·obtain ⟨C,hC,hsum⟩:=Zgu S e b
  obtain ⟨hs,hn,hr⟩:=(Zgs S b C).mp hC
  rw [hsum]
  by_cases h:b≤ Zae p
  ·let D:=C.filter fun i=> e i≠ 0
   have hd:D ⊆ C:=Finset.filter_subset _ _
   have he (i:Zab d) (hi:i∈ D):within p i:=
    hc i (hs (hd hi)) (Finset.mem_filter.mp hi).2
   have hmem:insert p D∈ Zgr (insert p S) b:=by
    refine (Zgs _ b _).mpr ⟨Finset.insert_subset_insert p (hd.trans hs),?_,?_⟩
    ·intro i hi j hj
     rcases Finset.mem_insert.mp hi with hip | hiD <;> rcases Finset.mem_insert.mp hj with hjp | hjD
     ·subst i; subst j; exact Or.inl ⟨le_rfl,le_rfl⟩
     ·subst i; exact Or.inl (he _ hjD)
     ·subst j; exact Or.inr (he _ hiD)
     ·exact hn _ (hd hiD) _ (hd hjD)
    ·intro i hi
     rcases Finset.mem_insert.mp hi with rfl | hi
     ·exact h
     ·exact hr _ (hd hi)
   have hd':(∑ i∈ D,e i)=∑ i∈ C,e i:=by
    dsimp only [D]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh:e i=0 <;> simp [hh]
   have hh:=Finset.le_sup (f:=fun D=> ∑ i∈ D,e i) hmem
   rw [Finset.sum_insert (fun hm=> hp (hs (hd hm))),hd',add_comm] at hh
   exact (if_pos h).symm ▸ hh
  ·rw [if_neg h,add_zero]
   exact Finset.le_sup (f:=fun D=> ∑ i∈ D,e i)
    ((Zgs _ b C).mpr ⟨hs.trans (Finset.subset_insert p S),hn,hr⟩)
lemma ZgP {d H:ℕ} {S:Finset (Zab d)} {e:Zab d→ ℕ}
  (he:∀ b:ℤ,Zgt S e b≤ H):Zgz S e H:=by
 intro C hs hn
 by_cases h:C.Nonempty
 ·let D:=C.image Zae
  have hd:D.Nonempty:=h.image _
  let b:=D.min' hd
  exact (Finset.le_sup (f:=fun D=> ∑ i∈ D,e i)
   ((Zgs S b C).mpr ⟨hs,hn,
    fun i hi=> Finset.min'_le D _ (Finset.mem_image_of_mem _ hi)⟩)).trans (he _)
 ·simp [Finset.not_nonempty_iff_eq_empty.mp h]
lemma ZgQ {d H:ℕ} {S:Finset (Zab d)} {e:Zab d→ ℕ}
  (p:Zab d) (hp:p ∉ S) (hc:∀ i∈ S,e i≠ 0→ within p i):
  Zgz (insert p S) e (H+e p)↔ Zgz S e H:=by
 constructor
 ·intro hb
  apply ZgP
  intro b
  let b':=min b (Zae p)
  have hh:=ZgA hb b'
  rw [ZgO S e p hp hc,if_pos (min_le_right _ _)] at hh
  exact (ZgN S e (min_le_left _ _)).trans (Nat.le_of_add_le_add_right hh)
 ·intro hb
  apply ZgP
  intro b
  rw [ZgO S e p hp hc]
  exact Nat.add_le_add (ZgA hb b) (by split_ifs <;> omega)
def ZgR {d H:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (a:ℤ)
  (h:Zgz S e H):State H d:=
 ⟨fun r=> ⟨Zgt S e (a+r.val),Nat.lt_succ_of_le (ZgA h _)⟩,
  fun i j hij=> ZgN S e (show a+(i.val:ℤ)≤ a+j.val from by
   have hle:i.val≤ j.val:=hij
   omega)⟩
lemma ZgS {d H:ℕ} (S:Finset (Zab d)) (e:Zab d→ ℕ) (a:ℤ)
  (h:Zgz S e H) (i:Fin d):
  ZaP (ZgR S e a h) i.val=Zgt S e (a+i.val):=by
 rw [ZaQ]
 rfl
def ZgT {d H:ℕ} (a:ℤ) (e:Zab d→ ℕ) (f:Column H d) (i:Zab d):ℕ:=
 if i.1=a then (f i.2).val else e i
def ZgU (d:ℕ) (a:ℕ):ℕ→ Finset (Zab d)→ Finset (Zab d)
 | 0,S=> S
 | n+1,S=> ZgU d (a+1) n (S ∪ Zgp d a)
def ZgV {d H:ℕ} (a:ℕ):(n:ℕ)→ (Zab d→ ℕ)→ (Fin n→ Column H d)→
  Zab d→ ℕ
 | 0,e,_=> e
 | n+1,e,f=> ZgV (a+1) n (ZgT a e (f 0)) (fun j=> f j.succ)
lemma ZgW {d:ℕ} (a l:ℕ) (S:Finset (Zab d)):
  S ⊆ ZgU d a l S:=by
 induction l generalizing a S with
 | zero=> exact fun _ h=> h
 | succ l ih=> exact Finset.subset_union_left.trans (ih (a+1) _)
lemma ZgX {d H:ℕ} (a l:ℕ) (e:Zab d→ ℕ) (f:Fin l→ Column H d)
  (i:Zab d) (hi:i.1 < a):ZgV a l e f i=e i:=by
 induction l generalizing a e with
 | zero=> rfl
 | succ l ih=>
  rw [ZgV,ih (a+1) (ZgT a e (f 0)) (fun j=> f j.succ)
   (lt_of_lt_of_le hi (by exact_mod_cast Nat.le_succ a))]
  simp [ZgT,ne_of_lt hi]
def ZgY {d H:ℕ} (a l:ℕ) (f:Fin l→ Column H d):ℕ:=
 ∑ j:Fin l,ZgE (a+j.val) (f j)
lemma ZgZ {d H l:ℕ} (a:ℕ) (g:Column H d) (f:Fin l→ Column H d):
  ZgY a (l+1) (Fin.cons g f)=ZgE a g+ZgY (a+1) l f:=by
 unfold ZgY
 rw [Fin.sum_univ_succ]
 simp only [Fin.val_zero,add_zero,Fin.cons_zero,Fin.val_succ,Fin.cons_succ]
 congr 1
 exact Finset.sum_congr rfl fun i _=> by congr 1; omega
lemma Zha {d H K:ℕ} (a:ℤ) (S:Finset (Zab d)) (e:Zab d→ ℕ)
  (hb:Zgz S e H) (hold:∀ i∈ S,i.1 < a) (h g:State H d)
  (hh:∀ r:Fin d,ZaP h r.val=Zgt S e (a+r.val)) (f:Column K d):
  ZgD h g f↔ Zgz (S ∪ Zgp d a) (ZgT a e f) H∧
   ∀ r:Fin d,ZaP g r.val=Zgt (S ∪ Zgp d a) (ZgT a e f) (a+r.val+1):=by
 have he (i:Zab d) (hi:i∈ S):e i=ZgT a e f i:=by
  simp [ZgT,ne_of_lt (hold i hi)]
 have hbb:=(ZgM S _ _ he).mp hb
 have hhh (r:Fin d):ZaP h r.val=Zgt S (ZgT a e f) (a+r.val):=
  (hh r).trans (ZgL S _ _ he _)
 have hc (r:Fin (d+1)):Zgx (ZgT a e f) a r.val=(f r).val:=by
  simp [Zgx,ZgT,Nat.le_of_lt_succ r.isLt]
 have hr (r:Fin d):Zgx (ZgT a e f) a (r.val+1)=(f r.succ).val:=hc r.succ
 have h0:Zgx (ZgT a e f) a 0=(f 0).val:=by
  simpa only [Fin.val_zero] using hc (0:Fin (d+1))
 simpa only [ZgD,hr,h0] using
  ZgC S (ZgT a e f) a hold hbb h g hhh
lemma Zhb {H d:ℕ} (s a l:ℕ) (S:Finset (Zab d)) (e:Zab d→ ℕ)
  (hold:∀ i∈ S,i.1 < a) (hb:Zgz S e H) (h:State H d)
  (hh:∀ r:Fin d,ZaP h r.val=Zgt S e ((a:ℤ)+r.val)):
  ZbC s a l h=
   ∑ f:Fin l→ Column H d,if Zgz (ZgU d a l S) (ZgV a l e f) H
    then qInt s (ZgY a l f) else 0:=by
 induction l generalizing a S e h with
 | zero=>
  rw [Fintype.sum_unique]
  simp [ZbC,ZgU,ZgV,ZgY,hb,Zap]
 | succ l ih=>
  rw [ZbC]
  simp_rw [ZgJ,Finset.sum_mul]
  rw [Finset.sum_comm]
  let W (f:Fin (l+1)→ Column H d):=
   if Zgz (ZgU d a (l+1) S) (ZgV a (l+1) e f) H then
    qInt s (ZgY a (l+1) f) else 0
  have he:(∑ f:Fin (l+1)→ Column H d,W f)=
    ∑ z:Column H d,∑ f:Fin l→ Column H d,W (Fin.cons z f):=by
   calc
    _=∑ p:Column H d × (Fin l→ Column H d),W (Fin.cons p.1 p.2):=
     (Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (l+1)=> Column H d)) _ W (fun _=> rfl)).symm
    _=_:=Fintype.sum_prod_type (fun p:Column H d × (Fin l→ Column H d)=> W (Fin.cons p.1 p.2))
  change _=∑ f,W f
  rw [he]
  apply Finset.sum_congr rfl
  intro z _
  let S':=S ∪ Zgp d a
  let e':=ZgT a e z
  have hleft (i:Zab d) (hi:i∈ S'):i.1 < (a+1:ℕ):=by
   rcases Finset.mem_union.mp hi with hi | hi
   ·have h:=hold i hi
    push_cast
    omega
   ·have h:=(Zgq a i).mp hi
    push_cast
    omega
  have hleg (g:State H d):=Zha (a:ℤ) S e hb hold h g hh z
  by_cases hb':Zgz S' e' H
  ·let g:=ZgR S' e' ((a+1:ℕ):ℤ) hb'
   have hg' (r:Fin d):ZaP g r.val=Zgt S' e' ((a+1:ℕ)+(r.val:ℤ)):=
    ZgS _ _ _ _ _
   have hg:ZgD h g z:=(hleg g).mpr ⟨hb',fun r=> by
    simpa only [Nat.cast_add,Nat.cast_one,add_right_comm] using hg' r⟩
   rw [Finset.sum_eq_single g]
   ·rw [if_pos hg,ih (a+1) S' e' hleft hb' g hg']
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [W,ZgU,ZgV,Fin.cons_zero,Fin.cons_succ,ZgZ,
     Nat.cast_add,Zaq,S',e']
    split_ifs <;> simp
   ·intro g' _ hne
    have hn:¬ ZgD h g' z:=fun hg'=> hne (ZgF h g' g z hg' hg)
    simp [hn]
   ·simp
  ·have hl:(∑ g:State H d,(if ZgD h g z then qInt s (ZgE a z) else 0)*
    ZbC s (a+1) l g)=0:=by
    apply Finset.sum_eq_zero
    intro g _
    have hn:¬ ZgD h g z:=fun hg=> hb' ((hleg g).mp hg).1
    simp [hn]
   rw [hl]
   symm
   apply Finset.sum_eq_zero
   intro f _
   have hn:¬ Zgz (ZgU d (a+1) l S') (ZgV (a+1) l e' f) H:=by
    intro hbad
    apply hb'
    apply (ZgM S' e' (ZgV (a+1) l e' f)
     (fun i hi=> (ZgX (a+1) l e' f i (hleft i hi)).symm)).mpr
    exact fun C hC hn=> hbad C (hC.trans (ZgW (a+1) l S')) hn
   simpa only [W,ZgU,ZgV,Fin.cons_zero,Fin.cons_succ,S',e',if_neg hn]
lemma Zhc {d:ℕ} (a l:ℕ) (S:Finset (Zab d)) (i:Zab d):
  i∈ ZgU d a l S↔ i∈ S∨ (a:ℤ)≤ i.1∧ i.1 < (a:ℤ)+l:=by
 induction l generalizing a S with
 | zero=> simp [ZgU]
 | succ l ih=>
  have h:(i.1=(a:ℤ)∨ ((a+1:ℕ):ℤ)≤ i.1∧ i.1 < ((a+1:ℕ):ℤ)+l)↔
    (a:ℤ)≤ i.1∧ i.1 < (a:ℤ)+(l+1:ℕ):=by
   push_cast
   omega
  rw [ZgU,ih,Finset.mem_union,Zgq,or_assoc,h]
lemma Zhd {d H:ℕ} (a l:ℕ) (e:Zab d→ ℕ) (f:Fin l→ Column H d)
  (i:Zab d) (ha:(a:ℤ)≤ i.1) (hl:i.1 < (a:ℤ)+l):
  ZgV a l e f i=(f ⟨(i.1-a).toNat,by omega⟩ i.2).val:=by
 induction l generalizing a e with
 | zero=> omega
 | succ l ih=>
  by_cases he:i.1=a
  ·have hn:i.1 < (a+1:ℕ):=by push_cast; omega
   rw [ZgV,ZgX (a+1) l (ZgT a e (f 0)) (fun j=> f j.succ) i hn]
   have he':(⟨(i.1-a).toNat,by omega⟩:Fin (l+1))=0:=Fin.ext (by dsimp; omega)
   simp [ZgT,he,he']
  ·have h₁:((a+1:ℕ):ℤ)≤ i.1:=by push_cast; omega
   have h₂:i.1 < ((a+1:ℕ):ℤ)+l:=by push_cast; omega
   have hs:=ih (a+1) (ZgT a e (f 0)) (fun j=> f j.succ) h₁ h₂
   rw [ZgV,hs]
   congr 3
   apply Fin.ext
   change (i.1-((a+1:ℕ):ℤ)).toNat+1=(i.1-(a:ℤ)).toNat
   push_cast at*
   omega
def Zhe (d:ℕ):Zgk d ↪ Zab d where
 toFun:=Zgl
 inj':=by
  intro p q he
  apply Prod.ext
  ·apply Fin.ext
   have h:=congrArg Prod.fst he
   change -(p.1.val:ℤ)-1=-(q.1.val:ℤ)-1 at h
   omega
  ·exact congrArg (fun i:Zab d=> i.2) he
def Zhf (d:ℕ):Finset (Zab d):=
 Finset.univ.map (Zhe d)
lemma Zhg {d:ℕ} (i:Zab d):
  i∈ Zhf d↔ -((d+2:ℕ):ℤ)≤ i.1∧ i.1 < 0:=by
 constructor
 ·intro hi
  obtain ⟨c,_,hc⟩:=Finset.mem_map.mp hi
  rw [← hc]
  change -((d+2:ℕ):ℤ)≤ -(c.1.val:ℤ)-1∧ -(c.1.val:ℤ)-1 < 0
  have:=c.1.isLt
  omega
 ·rintro ⟨h₁,h₂⟩
  let c:Zgk d:=(⟨(-i.1-1).toNat,by omega⟩,i.2)
  refine Finset.mem_map.mpr ⟨c,Finset.mem_univ _,Prod.ext ?_ rfl⟩
  change -((((-i.1-1).toNat):ℕ):ℤ)-1=i.1
  omega
def Zhh {H d:ℕ} (boundary:Fin (d+1)→ ℕ)
  (f:Zgk d→ Fin (H+1)) (i:Zab d):ℕ:=
 if hi:(-i.1-1).toNat < d+2 then Zgm boundary f (⟨(-i.1-1).toNat,hi⟩,i.2) else 0
lemma Zhi {H d:ℕ} (boundary:Fin (d+1)→ ℕ) (f:Zgk d→ Fin (H+1))
  (c:Zgk d):Zhh boundary f (Zhe d c)=Zgm boundary f c:=by
 have h:(-(Zhe d c).1-1).toNat=c.1.val:=by
  change (- (-(c.1.val:ℤ)-1)-1).toNat=c.1.val
  omega
 have hc:(-(Zhe d c).1-1).toNat < d+2:=h ▸ c.1.isLt
 rw [Zhh,dif_pos hc]
 congr 1
 apply Prod.ext
 ·exact Fin.ext h
 ·rfl
lemma Zhj {d:ℕ} (C:Finset (Zgk d)):
  C∈ Zgn d↔ nested (C.map (Zhe d)):=by
 simp only [Zgn,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
 constructor
 ·intro h i hi j hj
  obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hi
  obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hj
  exact h p hp q hq
 ·intro h p hp q hq
  exact h _ (Finset.mem_map_of_mem (Zhe d) hp) _ (Finset.mem_map_of_mem (Zhe d) hq)
lemma Zhk {d:ℕ} {C:Finset (Zab d)} (hC:C ⊆ Zhf d):
  (C.preimage (Zhe d) (Zhe d).injective.injOn).map (Zhe d)=C:=by
 ext i
 rw [Finset.mem_map]
 exact ⟨fun ⟨c,hc,he⟩=> he ▸ Finset.mem_preimage.mp hc,fun hi=> by
  obtain ⟨c,_,hc⟩:=Finset.mem_map.mp (hC hi)
  exact ⟨c,Finset.mem_preimage.mpr (hc.symm ▸ hi),hc⟩⟩
lemma Zhl {H d:ℕ} (boundary:Fin (d+1)→ ℕ)
  (f:Zgk d→ Fin (H+1)):
  Zgz (Zhf d) (Zhh boundary f) H↔
   ∀ C∈ Zgn d,(∑ i∈ C,Zgm boundary f i)≤ H:=by
 constructor
 ·intro h C hC
  have hn:=(Zhj C).mp hC
  have hh:=h (C.map (Zhe d)) (Finset.map_subset_map.mpr (Finset.subset_univ C)) hn
  simpa only [Finset.sum_map,Zhi] using hh
 ·intro h C hC hn
  let D:=C.preimage (Zhe d) (Zhe d).injective.injOn
  have hD:D.map (Zhe d)=C:=Zhk hC
  rw [← hD,Finset.sum_map]
  simp_rw [Zhi]
  exact h D ((Zhj D).mpr (hD ▸ hn))
lemma Zhm {H d:ℕ} (boundary:Fin (d+1)→ ℕ)
  (f:Zgk d→ Fin (H+1)) (b:ℤ):
  Zgt (Zhf d) (Zhh boundary f) b=
   ((Zgn d).filter fun C=> ∀ i∈ C,b≤ Zae (Zgl i)).sup
    (fun C=> ∑ i∈ C,Zgm boundary f i):=by
 let B:=(Zgn d).filter fun C=> ∀ i∈ C,b≤ Zae (Zgl i)
 let e:=Zhh boundary f
 change Zgt (Zhf d) e b=B.sup _
 have hm (D:Finset (Zgk d)):
   D∈ B↔ D.map (Zhe d)∈ Zgr (Zhf d) b:=by
  rw [Zgs,Zhf,Finset.map_subset_map]
  simp only [B,Finset.mem_filter,Zhj,Finset.subset_univ,true_and,Finset.forall_mem_map]
  rfl
 refine le_antisymm (Finset.sup_le fun C hC=> ?_) (Finset.sup_le fun C hC=> ?_)
 ·let D:=C.preimage (Zhe d) (Zhe d).injective.injOn
  have hD:D.map (Zhe d)=C:=Zhk ((Zgs _ _ _).mp hC).1
  rw [← hD,Finset.sum_map]
  simp_rw [e,Zhi]
  exact Finset.le_sup (f:=fun C=> ∑ i∈ C,Zgm boundary f i) ((hm D).mpr (hD ▸ hC))
 ·have h:=Finset.le_sup (f:=fun C=> ∑ i∈ C,e i) ((hm C).mp hC)
  simpa only [Finset.sum_map,e,Zhi,Zgt] using h
abbrev Zhn {H d:ℕ} (f:Zgk d→ Fin (H+1)):Prop:=
 ∀ c,(cellOf (Zgl c)).2≤ 0→ (f c).val=0
def Zho {H d:ℕ} (f:Zgk d→ Fin (H+1)):ℕ:=
 ∑ c,(cellOf (Zgl c)).2.toNat*(f c).val
lemma Zhp {H d:ℕ} (s l:ℕ) (boundary:Fin (d+1)→ ℕ):
  (∑ h:State H d,Zgo s boundary h*ZbC s 0 l h)=
   ∑ f:Zgk d→ Fin (H+1),∑ g:Fin l→ Column H d,
    if Zhn f∧
     Zgz (ZgU d 0 l (Zhf d)) (ZgV 0 l (Zhh boundary f) g) H then
     qInt s (Zho f+ZgY 0 l g:ℕ) else 0:=by
 simp_rw [Zgo,Finset.sum_mul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro f _
 let S:=Zhf d
 let e:=Zhh boundary f
 let G (h:State H d):=∀ r:Fin d,ZaP h r.val=Zgt S e (r.val:ℤ)
 have hold (i:Zab d) (hi:i∈ S):i.1 < (0:ℕ):=(Zhg i).mp hi |>.2
 have hfilter (h:State H d):(∀ r:Fin d,ZaP h r.val=
   ((Zgn d).filter fun C=> ∀ c∈ C,(r.val:ℤ)≤ Zae (Zgl c)).sup
    fun C=> ∑ c∈ C,Zgm boundary f c)↔ G h:=by
  unfold G
  simp only [S,e,Zhm]
 change (∑ h:State H d,(if Zhn f∧
  (∀ C∈ Zgn d,(∑ c∈ C,Zgm boundary f c)≤ H)∧ _ then
   qInt s (Zho f) else 0)*ZbC s 0 l h)=_
 simp_rw [← Zhl,hfilter]
 by_cases hc:Zhn f
 ·have hc' (P:Prop):Zhn f∧ P↔ P:=and_iff_right hc
  by_cases hb:Zgz S e H
  ·let h:=ZgR S e 0 hb
   have hs (r:Fin d):ZaP h r.val=Zgt S e (r.val:ℤ):=by
    simpa only [zero_add] using ZgS S e 0 hb r
   have he (g:State H d):G g↔ g=h:=by
    constructor
    ·intro hg
     apply ZaO
     intro r
     rw [← ZaQ,← ZaQ,hg r,hs r]
    ·rintro rfl
     exact hs
   change (∑ g:State H d,(if Zhn f∧ Zgz S e H∧ G g then _ else _)*_)=_
   simp only [hc',hb,true_and,he,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   have hself (r:Fin d):ZaP h r.val=Zgt S e (((0:ℕ):ℤ)+r.val):=by
    simpa only [Nat.cast_zero,zero_add] using hs r
   rw [Zhb s 0 l S e hold hb h hself,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro g _
   rw [Nat.cast_add,Zaq]
   split_ifs <;> simp
  ·have hneg (g:Fin l→ Column H d):
     ¬ Zgz (ZgU d 0 l S) (ZgV 0 l e g) H:=by
    intro hh
    apply hb
    apply (ZgM S _ _ (fun i hi=> (ZgX 0 l e g i (hold i hi)).symm)).mpr
    exact fun C hC hN=> hh C (hC.trans (ZgW ..)) hN
   change (∑ h:State H d,(if Zhn f∧ Zgz S e H∧ G h then _ else _)*_)=
    ∑ g:Fin l→ Column H d,if Zhn f∧ Zgz (ZgU d 0 l S) (ZgV 0 l e g) H
     then _ else _
   simp [hc',hb,hneg]
 ·have hh (P:Prop):¬ (Zhn f∧ P):=fun h=> hc h.1
  simp only [if_neg (hh _),zero_mul,Finset.sum_const_zero]
abbrev Zhq (d l:ℕ):=Zgk d ⊕ (Fin l × Fin (d+1))
abbrev Grid (H d l:ℕ):=(Zgk d→ Fin (H+1)) × (Fin l→ Column H d)
def Zhr {d l:ℕ}:Zhq d l→ Zab d
 | .inl c=> Zgl c
 | .inr c=> (c.1.val,c.2)
def Zhs {H d l:ℕ} (f:Grid H d l):Zhq d l→ Fin (H+1)
 | .inl c=> f.1 c
 | .inr c=> f.2 c.1 c.2
def Zht {d l:ℕ} (c:Zhq d l):ℤ:=(cellOf (Zhr c)).2
def Zhu {H d l:ℕ} (b:Fin (d+1)→ ℕ) (f:Grid H d l):Zab d→ ℕ:=
 ZgV 0 l (Zhh b f.1) f.2
def Zhv (d l:ℕ):Finset (Zab d):=ZgU d 0 l (Zhf d)
def Zhw {H d l:ℕ} (f:Grid H d l):ℕ:=Zho f.1+ZgY 0 l f.2
def Zhx {H d l:ℕ} (b:Fin (d+1)→ ℕ) (f:Grid H d l):Prop:=
 Zhn f.1∧ Zgz (Zhv d l) (Zhu b f) H
lemma Zhy {d l:ℕ}:Function.Injective (@Zhr d l):=by
 rintro (p | p) (q | q) he
 ·exact congrArg Sum.inl ((Zhe d).injective he)
 ·have hh:=congrArg Prod.fst he
  change -(p.1.val:ℤ)-1=(q.1.val:ℤ) at hh
  omega
 ·have hh:=congrArg Prod.fst he
  change (p.1.val:ℤ)=-(q.1.val:ℤ)-1 at hh
  omega
 ·have h:=congrArg Prod.fst he
  have hh:=congrArg (fun z:Zab d=> z.2) he
  change (p.1.val:ℤ)=(q.1.val:ℤ) at h
  exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) hh)
lemma Zhz {d l:ℕ} (i:Zab d):
  i∈ Zhv d l↔ i∈ Set.range (@Zhr d l):=by
 simp only [Zhv,Zhc,Nat.cast_zero,zero_add]
 constructor
 ·rintro (h | ⟨ha,hl⟩)
  ·obtain ⟨c,_,rfl⟩:=Finset.mem_map.mp h
   exact ⟨Sum.inl c,rfl⟩
  ·exact ⟨Sum.inr (⟨i.1.toNat,by omega⟩,i.2),Prod.ext (Int.toNat_of_nonneg ha) rfl⟩
 ·rintro ⟨c | c,rfl⟩
  ·exact Or.inl (Finset.mem_map_of_mem (Zhe d) (Finset.mem_univ _))
  ·right
   change (0:ℤ)≤ c.1.val∧ (c.1.val:ℤ) < l
   exact ⟨Int.natCast_nonneg _,by exact_mod_cast c.1.isLt⟩
lemma ZhA {d l:ℕ} (i:Zab d) (h:-1≤ (cellOf i).2)
  (ht:(cellOf i).2≤ l):i∈ Zhv d l:=by
 rw [Zhv,Zhc,Zhg]
 have hd:=i.2.isLt
 simp only [cellOf,Zae] at h ht
 push_cast
 omega
lemma ZhB {d:ℕ} (i:Zab d):
  (cellOf i).2 % 2=((i.2.val:ℤ)+Yp.bit.val) % 2:=by
 simp only [cellOf,Zae]
 omega
lemma ZhC {H d l:ℕ} (b:Fin (d+1)→ ℕ) (f:Grid H d l) (c:Zhq d l):
  Zhu b f (Zhr c)=
   if 0 < Zht c then (Zhs f c).val
   else if -1≤ Zht c then b (Zhr c).2 else 0:=by
 cases c with
 | inl c=>
  change ZgV 0 l (Zhh b f.1) f.2 (Zhe d c)=_
  rw [ZgX _ _ _ _ _ (by change -(c.1.val:ℤ)-1 < 0; omega),Zhi]
  rfl
 | inr c=>
  have hp:0 < Zht (Sum.inr c:Zhq d l):=by
   change 0 < (c.1.val:ℤ)+((c.1.val:ℤ)+c.2.val)+(2-Yp.bit.val)
   omega
  rw [if_pos hp]
  change ZgV 0 l (Zhh b f.1) f.2 (Zhr (Sum.inr c:Zhq d l))=_
  rw [Zhd (ha:=by change (0:ℤ)≤ c.1.val; positivity)
   (hl:=by simpa [Zhr] using (show (c.1.val:ℤ) < l by exact_mod_cast c.1.isLt))]
  simp [Zhr,Zhs]
lemma ZhD {H d l:ℕ} (f:Grid H d l):
  Zhw f=∑ c:Zhq d l,(Zht c).toNat*(Zhs f c).val:=by
 rw [Fintype.sum_sum_type,Fintype.sum_prod_type (fun c:Fin l × Fin (d+1)=>
  (Zht (Sum.inr c:Zhq d l)).toNat*(Zhs f (Sum.inr c)).val)]
 change Zho f.1+(∑ i:Fin l,ZgE (0+i.val) (f.2 i))=
  Zho f.1+∑ i:Fin l,∑ j:Fin (d+1),
   (Zht (Sum.inr (i,j):Zhq d l)).toNat*(f.2 i j).val
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 unfold ZgE
 apply Finset.sum_congr rfl
 intro j _
 congr 1
 change 2*(0+i.val)+(2-Yp.bit.val)+j.val=
  ((i.val:ℤ)+((i.val:ℤ)+j.val)+(2-Yp.bit.val)).toNat
 omega
lemma ZhE {H d l:ℕ} (f:Grid H d l):
  Zhn f.1↔ ∀ c,Zht c≤ 0→ (Zhs f c).val=0:=by
 refine ⟨fun h c hc=> ?_,fun h c hc=> h (Sum.inl c) hc⟩
 cases c with
 | inl c=> exact h c hc
 | inr c=>
  change (c.1.val:ℤ)+((c.1.val:ℤ)+c.2.val)+(2-Yp.bit.val)≤ 0 at hc
  omega
abbrev Port (d N:ℕ):=Fin (d+1) × Fin N
def ZhF {d N:ℕ} (p:Port d N):Cell d:=(p.1,(p.2.val:ℤ)+1)
def ZhG {d N:ℕ} (p:Port d N):Prop:=p.1.val % 2=(p.2.val+(1-Yp.bit.val)) % 2
def ZhH {d l:ℕ} (N:ℕ) (c:Zhq d l):Prop:=
 0 < Zht c∧ Zht c≤ N
def toPort {d l N:ℕ} (c:Zhq d l) (h:ZhH N c):Port d N:=
 ((Zhr c).2,⟨(Zht c).toNat-1,by have:=h.1; have:=h.2; omega⟩)
lemma ZhI {d l N:ℕ} (c:Zhq d l) (h:ZhH N c):
  ZhF (toPort c h)=cellOf (Zhr c):=by
 apply Prod.ext
 ·rfl
 ·change (((Zht c).toNat-1:ℕ):ℤ)+1=Zht c
  have:=h.1
  omega
lemma ZhJ {d N:ℕ} (p:Port d N):ZhG p↔ Zac (ZhF p):=by
 unfold ZhG Zac ZhF
 simp only
 have hp:-1≤ (p.2.val:ℤ)+1:=by omega
 simp only [hp,true_and]
 omega
lemma ZhK {d l N:ℕ} (c:Zhq d l) (h:ZhH N c):
  ZhG (toPort c h):=by
 rw [ZhJ,ZhI]
 exact ⟨by have:=h.1; change -1≤ Zht c; omega,ZhB _⟩
lemma ZhL {d l N:ℕ} (c c':Zhq d l) (h:ZhH N c) (h':ZhH N c')
  (he:toPort c h=toPort c' h'):c=c':=by
 apply Zhy
 have hh:=congrArg ZhF he
 rw [ZhI,ZhI] at hh
 exact (Zaf _).symm.trans ((congrArg Zad hh).trans (Zaf _))
lemma ZhM {d l N:ℕ} (hl:N≤ l) (p:Port d N) (hp:ZhG p):
  ∃ (c:Zhq d l) (hc:ZhH N c),toPort c hc=p:=by
 let i:=Zad (ZhF p)
 have hi:cellOf i=ZhF p:=Zag _ ((ZhJ p).mp hp)
 have hlabel:(cellOf i).2=(p.2.val:ℤ)+1:=congrArg Prod.snd hi
 have hN:(p.2.val:ℤ)+1≤ N:=by exact_mod_cast Nat.succ_le_of_lt p.2.isLt
 have hgrid:i∈ Zhv d l:=
  ZhA i (by rw [hlabel]; omega) (by rw [hlabel]; omega)
 obtain ⟨c,hc⟩:=(Zhz i).mp hgrid
 have h':ZhH N c:=by unfold ZhH Zht; rw [hc,hlabel]; omega
 refine ⟨c,h',?_⟩
 have he:ZhF (toPort c h')=ZhF p:=(ZhI c h').trans (hc ▸ hi)
 apply Prod.ext
 ·exact congrArg (fun z:Cell d=> z.1) he
 ·apply Fin.ext
  have hh:=congrArg (fun z:Cell d=> z.2) he
  change ((toPort c h').2.val:ℤ)+1=(p.2.val:ℤ)+1 at hh
  omega
lemma ZhN {H d l:ℕ} (f:Grid H d l) (c:Zhq d l) (hc:0 < Zht c):
  (Zhs f c).val≤ Zhw f:=by
 rw [ZhD]
 exact (Nat.le_mul_of_pos_left _ (by omega)).trans
  (Finset.single_le_sum (fun i _=> Nat.zero_le ((Zht i).toNat*(Zhs f i).val)) (Finset.mem_univ c))
lemma ZhO {H d l N:ℕ} (f:Grid H d l) (hw:Zhw f=N)
  (h:Zhn f.1) (c:Zhq d l) (hc:¬ZhH N c):(Zhs f c).val=0:=by
 by_cases ht:0 < Zht c
 ·have hn:(N:ℤ) < Zht c:=by unfold ZhH at hc; omega
  by_contra hm
  have hw':(Zht c).toNat*(Zhs f c).val≤ N:=by
   rw [← hw,ZhD]
   exact Finset.single_le_sum (fun i _=> Nat.zero_le ((Zht i).toNat*(Zhs f i).val))
    (Finset.mem_univ c)
  have he:=Nat.le_mul_of_pos_right (Zht c).toNat (Nat.pos_of_ne_zero hm)
  omega
 ·exact (ZhE f).mp h c (le_of_not_gt ht)
lemma ZhP {H d l N:ℕ} (hl:N≤ l) (F:Grid H d l) (f:Zal d N)
  (hF:∀ c,¬ ZhH N c→ (Zhs F c).val=0) (hf:∀ p:Port d N,
   ¬ ZhG p→ (f p.1 p.2).val=0)
  (he:∀ c (h:ZhH N c),(Zhs F c).val=(f (toPort c h).1 (toPort c h).2).val):
  Zhw F=weight f:=by
 rw [ZhD,weight,← Fintype.sum_prod_type (fun p:Port d N=> (p.2.val+1)*(f p.1 p.2).val)]
 have hX:retain (@ZhH _ d l N) ⊆ Finset.univ:=Finset.subset_univ _
 have hY:retain (@ZhG _ d N) ⊆ Finset.univ:=Finset.subset_univ _
 rw [← Finset.sum_subset hX,← Finset.sum_subset hY]
 ·refine Finset.sum_bij (fun c hc=> toPort c ((Zcw _ _).mp hc)) ?_ ?_ ?_ ?_
  ·intro c hc
   exact (Zcw _ _).mpr (ZhK c ((Zcw _ _).mp hc))
  ·intro c hc c' hc' he
   exact ZhL c c' _ _ he
  ·intro p hp
   obtain ⟨c,hc,he⟩:=ZhM hl p ((Zcw _ _).mp hp)
   exact ⟨c,(Zcw _ _).mpr hc,he⟩
  ·intro c hc
   let h:=(Zcw _ _).mp hc
   rw [he c h]
   congr 1
   change (Zht c).toNat=((Zht c).toNat-1)+1
   have ht:=h.1
   omega
 ·intro p _ hp
  rw [hf p (fun h=> hp ((Zcw _ _).mpr h)),mul_zero]
 ·intro c _ hc
  rw [hF c (fun h=> hc ((Zcw _ _).mpr h)),mul_zero]
lemma ZhQ {d N:ℕ} (b:Fin (d+1)→ ℕ) (f:Zal d N) (p:Port d N):
  Zam b f (ZhF p)=(f p.1 p.2).val:=by
 have hp:(p.2.val:ℤ)+1 > 0:=by omega
 have h:(((p.2.val:ℤ)+1).toNat-1)=p.2.val:=by omega
 unfold Zam ZhF
 dsimp only
 rw [if_neg (not_le_of_gt hp),dif_pos (h ▸ p.2.isLt)]
 exact congrArg (fun j:Fin N=> (f p.1 j).val) (Fin.ext h)
lemma ZhR {d N:ℕ} (b:Fin (d+1)→ ℕ) (f:Zal d N) (i:Zab d)
  (hi:(N:ℤ) < (cellOf i).2):Zam b f (cellOf i)=0:=by
 have hn:¬ (cellOf i).2≤ 0:=by omega
 have hp:¬ (cellOf i).2.toNat-1 < N:=by omega
 simp only [Zam,if_neg hn,dif_neg hp]
lemma ZhS {H d l N:ℕ} (b:Fin (d+1)→ ℕ) (F:Grid H d l) (f:Zal d N)
  (hl:N≤ l) (hF:∀ c,¬ ZhH N c→ (Zhs F c).val=0)
  (he:∀ c (h:ZhH N c),(Zhs F c).val=(f (toPort c h).1 (toPort c h).2).val):
  Zgz (Zhv d l) (Zhu b F) H↔
   ∀ p,path p→ (∑ r,Zam b f (r,p r))≤ H:=by
 have ha (i:Zab d) (hi:i∈ Zhv d l) (hu:Zac (cellOf i)):
   Zhu b F i=Zam b f (cellOf i):=by
  obtain ⟨c,rfl⟩:=(Zhz i).mp hi
  rw [ZhC]
  by_cases hp:0 < Zht c
  ·by_cases hc:ZhH N c
   ·rw [if_pos hp,← ZhI c hc,ZhQ]
    exact he c hc
   ·rw [if_pos hp,hF c hc,ZhR]
    unfold ZhH at hc
    change (N:ℤ) < Zht c
    omega
  ·rw [if_neg hp,if_pos (show -1≤ Zht c from hu.1)]
   exact (if_pos (not_lt.mp hp):Zam b f (cellOf (Zhr c))=_).symm
 have hz (i:Zab d) (hi:i∈ Zhv d l) (hu:¬ Zac (cellOf i)):Zhu b F i=0:=by
  obtain ⟨c,rfl⟩:=(Zhz i).mp hi
  rw [ZhC]
  have hb:¬ -1≤ Zht c:=fun h=> hu ⟨h,ZhB _⟩
  simp only [if_neg hb,if_neg (show ¬ 0 < Zht c by omega)]
 have hbig (i:Zab d) (hi:i ∉ Zhv d l) (hu:Zac (cellOf i)):
   Zam b f (cellOf i)=0:=by
  apply ZhR
  by_contra! h
  exact hi (ZhA i hu.1 (h.trans (by exact_mod_cast hl)))
 rw [Zak]
 constructor
 ·intro h C hn hc
  let D:=C ∩ Zhv d l
  have hDC:D ⊆ C:=Finset.inter_subset_left
  have hD':D ⊆ Zhv d l:=Finset.inter_subset_right
  have hh:=h D hD' (fun i hi j hj=> hn i (hDC hi) j (hDC hj))
  have heq:(∑ i∈ D,Zhu b F i)=∑ i∈ D,Zam b f (cellOf i):=
   Finset.sum_congr rfl fun i hi=> ha i (hD' hi) (hc i (hDC hi))
  rw [← Finset.sum_subset hDC]
  ·exact heq ▸ hh
  ·intro i hi him
   exact hbig i (fun hii=> him (Finset.mem_inter.mpr ⟨hi,hii⟩)) (hc _ hi)
 ·intro h C hC hn
  let D:=C.filter fun i=> Zac (cellOf i)
  have hDC:D ⊆ C:=Finset.filter_subset _ _
  have hD (i:Zab d) (hi:i∈ D):=(Finset.mem_filter.mp hi).2
  have hh:=h D (fun i hi j hj=> hn i (hDC hi) j (hDC hj)) hD
  have heq:(∑ i∈ D,Zhu b F i)=∑ i∈ D,Zam b f (cellOf i):=
   Finset.sum_congr rfl fun i hi=> ha i (hC (hDC hi)) (hD _ hi)
  rw [← Finset.sum_subset hDC]
  ·exact heq.symm ▸ hh
  ·intro i hi hni
   exact hz i (hC hi) (fun hpi=> hni (Finset.mem_filter.mpr ⟨hi,hpi⟩))
abbrev ArrOf (H d N:ℕ) (b:Fin (d+1)→ ℕ):=
 {f:Zal d N//Zan H b f}
abbrev GridOf (H d l N:ℕ) (b:Fin (d+1)→ ℕ):=
 {f:Grid H d l//Zhx b f∧ Zhw f=N}
def ZhT {d l N:ℕ} (hl:N≤ l) (p:Port d N) (hp:ZhG p):Zhq d l:=
 (ZhM hl p hp).choose
lemma ZhU {d l N:ℕ} (hl:N≤ l) (p:Port d N) (hp:ZhG p):
  ∃ h:ZhH N (ZhT hl p hp),toPort (ZhT hl p hp) h=p:=
 (ZhM hl p hp).choose_spec
def ZhV {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (hl:N≤ l) (F:GridOf H d l N b):
  Zal d N:=fun i j=>
 if hp:ZhG (i,j) then
  ⟨(Zhs F.val (ZhT hl (i,j) hp)).val,by
   obtain ⟨h,_⟩:=ZhU hl (i,j) hp
   exact Nat.lt_succ_of_le ((ZhN F.val _ h.1).trans F.prop.2.le)⟩
 else 0
lemma ZhW {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (hl:N≤ l) (F:GridOf H d l N b)
  (c:Zhq d l) (hc:ZhH N c):
  (ZhV hl F (toPort c hc).1 (toPort c hc).2).val=(Zhs F.val c).val:=by
 let p:=toPort c hc
 have hp:ZhG p:=ZhK c hc
 obtain ⟨h,he⟩:=ZhU hl p hp
 have hh:=ZhL (ZhT hl p hp) c h hc he
 change (ZhV hl F p.1 p.2).val=_
 rw [ZhV,dif_pos hp]
 change (Zhs F.val (ZhT hl p hp)).val=_
 rw [hh]
lemma ZhX {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (hl:N≤ l) (F:GridOf H d l N b)
  (p:Port d N) (hp:¬ ZhG p):
  (ZhV hl F p.1 p.2).val=0:=by
 unfold ZhV
 rw [dif_neg hp]
 rfl
lemma ZhY {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (hl:N≤ l) (F:GridOf H d l N b):
  Zan H b (ZhV hl F):=by
 have off:=ZhO F.val F.prop.2 F.prop.1.1
 have good (c) (hc:ZhH N c):=(ZhW hl F c hc).symm
 exact ⟨(ZhP hl F.val (ZhV hl F) off (ZhX hl F) good).symm.trans F.prop.2,
  fun i j hp=> ZhX hl F (i,j) hp,
  (ZhS b F.val (ZhV hl F) hl off good).mp F.prop.1.2⟩
lemma ZhZ {H d N:ℕ} {b:Fin (d+1)→ ℕ} (f:ArrOf H d N b)
  (p:Port d N) (hp:ZhG p):(f.val p.1 p.2).val≤ H:=by
 let i:=Zad (ZhF p)
 have he:cellOf i=ZhF p:=Zag _ ((ZhJ p).mp hp)
 have ht:=(Zak (Zam b f.val)).mp f.prop.2.2 {i}
  (by intro a ha b hb; simp only [Finset.mem_singleton] at ha hb; subst a; subst b; exact Or.inl ⟨le_rfl,le_rfl⟩)
  (by intro x hx; rw [Finset.mem_singleton.mp hx,he]; exact (ZhJ p).mp hp)
 simpa only [Finset.sum_singleton,he,ZhQ] using ht
def Zia {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (f:ArrOf H d N b)
  (c:Zhq d l):Fin (H+1):=
 if hc:ZhH N c then
  ⟨(f.val (toPort c hc).1 (toPort c hc).2).val,
   Nat.lt_succ_of_le (ZhZ f _ (ZhK c hc))⟩
 else 0
def Zib {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (f:ArrOf H d N b):Grid H d l:=
 (fun c=> Zia (l:=l) f (Sum.inl c),fun i j=> Zia f (Sum.inr (i,j)))
lemma Zic {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (f:ArrOf H d N b) (c:Zhq d l):
  Zhs (Zib f) c=Zia f c:=by cases c <;> rfl
lemma Zid {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (f:ArrOf H d N b)
  (c:Zhq d l) (hc:ZhH N c):
  (Zhs (Zib f) c).val=(f.val (toPort c hc).1 (toPort c hc).2).val:=by
 rw [Zic,Zia,dif_pos hc]
lemma Zie {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (f:ArrOf H d N b)
  (c:Zhq d l) (hc:¬ ZhH N c):(Zhs (Zib f) c).val=0:=by
 rw [Zic,Zia,dif_neg hc]
 rfl
lemma Zif {H d l N:ℕ} {b:Fin (d+1)→ ℕ} (hl:N≤ l) (f:ArrOf H d N b):
  Zhx b (Zib (l:=l) f)∧ Zhw (Zib (l:=l) f)=N:=by
 refine ⟨⟨(ZhE _).mpr (fun c hc=> Zie f c (fun h=> (not_lt_of_ge hc) h.1)),?_⟩,?_⟩
 ·exact (ZhS b (Zib f) f.val hl (Zie f) (Zid f)).mpr f.prop.2.2
 ·exact (ZhP hl (Zib f) f.val (Zie f) (fun p hp=> f.prop.2.1 p.1 p.2 hp)
   (Zid f)).trans f.prop.1
lemma Zig {H d l:ℕ}:Function.Injective (@Zhs H d l):=by
 intro F G he
 apply Prod.ext
 ·exact funext fun c=> congrFun he (Sum.inl c)
 ·exact funext fun i=> funext fun j=> congrFun he (Sum.inr (i,j))
def Zih {H d l N:ℕ} (b:Fin (d+1)→ ℕ) (hl:N≤ l):
  GridOf H d l N b ≃ ArrOf H d N b where
 toFun F:=⟨ZhV hl F,ZhY hl F⟩
 invFun f:=⟨Zib f,Zif hl f⟩
 left_inv F:=by
  apply Subtype.ext
  apply Zig
  funext c
  apply Fin.ext
  change (Zhs (Zib ⟨ZhV hl F,ZhY hl F⟩) c).val=(Zhs F.val c).val
  by_cases h:ZhH N c
  ·exact (Zid _ c h).trans (ZhW hl F c h)
  ·exact (Zie _ c h).trans (ZhO F.val F.prop.2 F.prop.1.1 c h).symm
 right_inv f:=by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  let F:GridOf H d l N b:=⟨Zib f,Zif hl f⟩
  let p:Port d N:=(i,j)
  change (ZhV hl F p.1 p.2).val=_
  by_cases hp:ZhG p
  ·obtain ⟨c,hc,he⟩:=ZhM hl p hp
   have hh:=(ZhW hl F c hc).trans (Zid f c hc)
   rw [he] at hh
   exact hh
  ·exact (ZhX hl F p hp).trans (f.prop.2.1 i j hp).symm
lemma Zii {H d:ℕ} (s:ℕ) (b:Fin (d+1)→ ℕ) (h:State H d):
  0≤ (Zgo s b h).orderTop:=by
 unfold Zgo
 apply Zay
 intro f _
 split_ifs
 ·rw [Zar,← WithTop.coe_zero,WithTop.coe_le_coe]
  positivity
 ·simp
def Zij {H d:ℕ} (s l:ℕ) (b:Fin (d+1)→ ℕ):Zao:=
 ∑ g:Grid H d l,if Zhx b g then qInt s (Zhw g) else 0
lemma Zik {H d:ℕ} (s l:ℕ) (b:Fin (d+1)→ ℕ):
  (∑ h:State H d,Zgo s b h*ZbC s 0 l h)=Zij (H:=H) s l b:=by
 unfold Zij
 rw [Fintype.sum_prod_type,Zhp]
 apply Finset.sum_congr rfl
 intro f _
 apply Finset.sum_congr rfl
 intro g _
 by_cases h:Zhx b (f,g) <;>
  simp only [Zhx,Zhv,Zhu,Zhw] at h ⊢ <;> simp only [h,if_true,if_false]
lemma Zil {α:Type} [Fintype α] (p:α→ Prop) [DecidablePred p]:
  (∑ x,if p x then (1:ℚ) else 0)=(Nat.card {x//p x}:ℚ):=by
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card,
  Fintype.card_subtype]
set_option maxHeartbeats 1000000 in
lemma Zim {H d s l:ℕ} (hs:0 < s) (b:Fin (d+1)→ ℕ) (N:ℕ):
  (Zij (H:=H) s l b).coeff ((s:ℤ)*N)=(Nat.card (GridOf H d l N b):ℚ):=by
 rw [Zij,HahnSeries.coeff_sum]
 have hn:(s:ℤ)≠ 0:=by exact_mod_cast Nat.ne_of_gt hs
 calc
  _=∑ f:Grid H d l,if Zhx b f∧ Zhw f=N then (1:ℚ) else 0:=by
   apply Finset.sum_congr rfl
   intro f _
   by_cases hf:Zhx b f
   ·have he:(s:ℤ)*N=(s:ℤ)*Zhw f↔ Zhw f=N:=by
     constructor
     ·intro h
      have h':=mul_left_cancel₀ hn h
      exact_mod_cast h'.symm
     ·intro h
      rw [h]
    simp only [hf,if_true,true_and,qInt,HahnSeries.coeff_single,he]
   ·simp [hf]
  _=_:=Zil (fun f:Grid H d l=> Zhx b f∧ Zhw f=N)
lemma Zin {H d s l:ℕ} (b:Fin (d+1)→ ℕ) (z:ℤ)
  (hz:∀ N:ℕ,z≠ (s:ℤ)*N):(Zij (H:=H) s l b).coeff z=0:=by
 rw [Zij,HahnSeries.coeff_sum]
 apply Finset.sum_eq_zero
 intro f _
 by_cases hf:Zhx b f
 ·simp only [if_pos hf,qInt,HahnSeries.coeff_single_of_ne (hz _)]
 ·simp [hf]
lemma Zio {H d s:ℕ} (hs:0 < s) (b:Fin (d+1)→ ℕ):
  ZaJ s (fun N=> Nat.card (ArrOf H d N b))=
   ∑ h:State H d,Zgo s b h*tail s 0 h:=by
 apply HahnSeries.ext
 funext z
 let l:=z.toNat+1
 have hsmall:z < Zbt s l:=
  (show z≤ (z.toNat:ℤ) by omega).trans_lt (by
   simpa only [zero_add,l] using ZbI hs 0 z.toNat)
 have ht:=ZbB (ι:=State H d) (Zgo s b) (tail s 0) (ZbC s 0 l)
  (Zbt s l) (Zii s b)
  (fun h=> by simpa only [zero_add] using ZbJ hs 0 l h)
 have hcoeff:=HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hsmall).trans_le ht)
 rw [HahnSeries.coeff_sub,sub_eq_zero,Zik] at hcoeff
 rw [hcoeff]
 by_cases hz:z < 0
 ·have hw:(ZaJ s (fun N=> Nat.card (ArrOf H d N b))).coeff z=0:=by
   change (HahnSeries.ofPowerSeries ℤ ℚ _).coeff z=0
   rw [HahnSeries.ofPowerSeries_apply]
   apply HahnSeries.embDomain_of_notMem_range
   rintro ⟨N,hN⟩
   change (N:ℤ)=z at hN
   omega
  rw [hw,Zin b z (fun n=> ne_of_lt (hz.trans_le (by positivity)))]
 ·obtain ⟨M,rfl⟩:=Int.eq_ofNat_of_zero_le (le_of_not_gt hz)
  have hl:l=M+1:=by simp [l]
  change (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun m=>
   if s∣ m then (Nat.card (ArrOf H d (m/s) b):ℚ) else 0)).coeff (M:ℤ)=_
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_mk]
  by_cases hdiv:s∣ M
  ·obtain ⟨N,rfl⟩:=hdiv
   rw [if_pos (dvd_mul_right s N),Nat.mul_div_cancel_left N hs,Nat.cast_mul,Zim hs b N]
   have hN:N≤ l:=(Nat.le_mul_of_pos_left N hs).trans (by rw [hl]; omega)
   rw [Nat.card_congr (Zih b hN)]
  ·rw [if_neg hdiv,Zin b (M:ℤ)]
   intro N hN
   exact hdiv ⟨N,by exact_mod_cast hN⟩
end
def Zip {N:ℕ} (m:ℤ):Fin N→ Zao:=
 fun r=> if (r.val:ℤ)=m then 1 else 0
def rowU {N:ℕ} (s:ℕ) (R m:ℤ):Fin N→ Zao:=
 if R=-1 then Zip m-qInt s 1 • Zip (m+1)
 else fun r=> (∏ j∈ Finset.range R.toNat,(1-(PowerSeries.X:PowerSeries Zao)*
  PowerSeries.C (qInt s (-(j:ℤ))))) |> fun p=>
   if m≤ (r.val:ℤ) then PowerSeries.coeff ((r.val:ℤ)-m).toNat (PowerSeries.invOfUnit p 1)
   else 0
section Reflected
open PowerSeries (C rescale invOfUnit constantCoeff)
def rf (s:ℕ) (e:ℤ):PowerSeries Zao:=
 1-C (qInt s e)*PowerSeries.X
def rd (s:ℕ) (R:ℤ) (n:ℕ):PowerSeries Zao:=
 ∏ j∈ Finset.range n,rf s (-R-j)
def rk (s:ℕ) (R:ℤ):PowerSeries Zao:=
 if R=-1 then rf s 1 else invOfUnit (rd s 0 R.toNat) 1
def rg (s:ℕ) (R:ℤ) (m:ℕ):PowerSeries Zao:=
 PowerSeries.X^m*rk s R
lemma Ziq (s:ℕ) (R:ℤ) (n:ℕ):
  constantCoeff (rd s R n)=1:=by simp [rd,rf]
lemma rd_inv (s:ℕ) (R:ℤ) (n:ℕ):
  rd s R n*invOfUnit (rd s R n) 1=1:=
 PowerSeries.mul_invOfUnit _ _ (Ziq s R n)
lemma Zir (s:ℕ) (b e:ℤ):
  rescale (qInt s b) (rf s e)=rf s (b+e):=by
 have hc:rescale (qInt s b) (C (qInt s e))=C (qInt s e):=by
  ext n
  cases n <;> simp
 rw [rf,map_sub,map_one,map_mul,hc,PowerSeries.rescale_X,← mul_assoc,← map_mul,
  ← Zaq,add_comm e,rf]
lemma Zis (s n:ℕ):
  rescale (qInt s 1) (rd s 0 (n+1))=rf s 1*rd s 0 n:=by
 unfold rd
 rw [Finset.prod_range_succ',map_mul,map_prod]
 simp only [Zir,Nat.cast_zero,sub_zero,neg_zero,zero_sub,add_zero]
 rw [mul_comm _ (rf s 1)]
 congr 1
 apply Finset.prod_congr rfl
 intro j _
 congr 1
 push_cast
 ring
lemma Zit (s:ℕ) {R:ℤ} (h:1≤ R):
  rf s 1*rf s (2-R)*rescale (qInt s 1) (rk s R)=rk s (R-2):=by
 have hi:=congrArg (rescale (qInt s 1)) (rd_inv s 0 R.toNat)
 rw [map_mul,map_one] at hi
 by_cases hR:R=1
 ·subst R
  change rf s 1*rf s 1*rescale (qInt s 1) (invOfUnit (rd s 0 1) 1)=rf s 1
  rw [show (1:ℤ).toNat=0+1 by decide,Zis] at hi
  rw [show rd s 0 0=1 by simp [rd],mul_one] at hi
  rw [mul_assoc,hi,mul_one]
 ·have hn:2≤ R:=by omega
  have ht:R.toNat=(R-2).toNat+1+1:=by omega
  have he:2-R=-((R-2).toNat:ℤ):=by omega
  have hd:rd s 0 ((R-2).toNat+1)=rd s 0 (R-2).toNat*rf s (2-R):=by
   rw [rd,Finset.prod_range_succ,he]
   simp [rd]
  rw [rk,rk,if_neg (by omega),if_neg (by omega)]
  rw [ht,Zis,hd] at hi
  have hu:=rd_inv s 0 (R-2).toNat
  calc
   _=invOfUnit (rd s 0 (R-2).toNat) 1*
     ((rf s 1*(rd s 0 (R-2).toNat*rf s (2-R)))*
     rescale (qInt s 1) (invOfUnit (rd s 0 R.toNat) 1)):=by
      calc
       _=1*(rf s 1*rf s (2-R)*_):=(one_mul _).symm
       _=_:=by rw [← hu]; ring
   _=_:=by rw [← ht] at hi; rw [hi,mul_one]
lemma Ziu {N:ℕ} (s:ℕ) (R:ℤ) (m:ℕ) (r:Fin N):
  rowU s R (m:ℤ) r=PowerSeries.coeff r.val (rg s R m):=by
 rw [rowU,rg,rk]
 by_cases hR:R=-1
 ·rw [if_pos hR,if_pos hR]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Zip,rf,mul_sub,mul_one,
   map_sub,PowerSeries.coeff_X_pow]
  rw [show PowerSeries.X^m*(C (qInt s 1)*PowerSeries.X)=
   C (qInt s 1)*PowerSeries.X^(m+1) by rw [pow_succ]; ring]
  have he:((r.val:ℤ)=(m:ℤ)+1)↔ r.val=m+1:=by omega
  simp only [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,Nat.cast_inj,he]
 ·rw [if_neg hR,if_neg hR,PowerSeries.coeff_X_pow_mul']
  have hd:(∏ j∈ Finset.range R.toNat,
    (1-(PowerSeries.X:PowerSeries Zao)*C (qInt s (-(j:ℤ)))))=
    rd s 0 R.toNat:=by simp [rd,rf,mul_comm]
  rw [hd]
  simp only [Nat.cast_le,show ((r.val:ℤ)-m).toNat=r.val-m by omega]
lemma Ziv (R m:ℤ) (ss:ℕ) (hR:1≤ R) (hm:0 < m):
  C (qInt ss (-1))*(rf ss 1*rf ss (2-R))*
   rescale (qInt ss 1) (rg ss R m.toNat)=
  C (qInt ss (m-1))*(PowerSeries.X*rg ss (R-2) (m-1).toNat):=by
 rw [rg,rg,map_mul,map_pow,PowerSeries.rescale_X,mul_pow,← map_pow,Zat,
  one_mul]
 have hc:(m.toNat:ℤ)=m:=Int.toNat_of_nonneg hm.le
 have hn:(m-1).toNat+1=m.toNat:=by omega
 rw [hc]
 have he:C (qInt ss (-1))*C (qInt ss m)=C (qInt ss (m-1)):=by
  rw [← map_mul,← Zaq,show -1+m=m-1 by omega]
 calc
  _=(C (qInt ss (-1))*C (qInt ss m))*(PowerSeries.X^m.toNat*
    (rf ss 1*rf ss (2-R)*rescale (qInt ss 1) (rk ss R))):=by ring
  _=_:=by rw [he,Zit ss hR,← hn,pow_succ]; ring
lemma Ziw (s:ℕ) (R:ℤ) (r:ℕ) (f:PowerSeries Zao)
  (hf:PowerSeries.coeff 0 f=0):
  PowerSeries.coeff (r+1)
   (C (qInt s (-1))*(rf s 1*rf s (2-R))*rescale (qInt s 1) f)=
  qInt s r*(PowerSeries.coeff (r+1) f+
   (if r=0 then 0 else qInt s (1-R)*PowerSeries.coeff (r-1) f) -
   (1+qInt s (1-R))*PowerSeries.coeff r f):=by
 let g:=rescale (qInt s 1) f
 have hu:qInt s (2-R)=qInt s 1*qInt s (1-R):=by
  rw [← Zaq]; congr 1; ring
 rw [show C (qInt s (-1))*(rf s 1*rf s (2-R))*g=
   C (qInt s (-1))*g -
    C (1+qInt s (1-R))*(PowerSeries.X*g)+
    C (qInt s (2-R))*(PowerSeries.X^2*g) by
    dsimp [rf]
    rw [map_add,map_one,hu,map_mul]
    have he:qInt s (-1)*qInt s 1=1:=by rw [← Zaq]; simp [Zap]
    have he':C (qInt s (-1))*C (qInt s 1)=1:=by rw [← map_mul,he,map_one]
    calc
     _=C (qInt s (-1))*g -
       C (qInt s (-1))*C (qInt s 1)*
        (1+C (qInt s (1-R)))*(PowerSeries.X*g)+
       C (qInt s (-1))*C (qInt s 1)*
        (C (qInt s 1)*C (qInt s (1-R)))*(PowerSeries.X^2*g):=by ring
     _=_:=by rw [he',one_mul,one_mul]]
 have hx:PowerSeries.coeff (r+1) (PowerSeries.X*g)=PowerSeries.coeff r g:=by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul g 1 r
 rw [map_add,map_sub]
 simp only [PowerSeries.coeff_C_mul,hx,PowerSeries.coeff_X_pow_mul',g,
  PowerSeries.coeff_rescale,Zat,one_mul]
 have hq:qInt s (-1)*qInt s ((r+1:ℕ):ℤ)=qInt s r:=by
  rw [← Zaq]; congr 1; push_cast; ring
 rw [← mul_assoc,hq]
 by_cases h:r=0
 ·subst r
  simp [hf]
 ·rw [if_neg h,if_pos (show 2≤ r+1 by omega)]
  have he:qInt s (2-R)*qInt s ((r+1-2:ℕ):ℤ)=
    qInt s r*qInt s (1-R):=by
   rw [← Zaq,← Zaq]; congr 1; omega
  rw [← mul_assoc (qInt s (2-R)),he,show r+1-2=r-1 by omega]
  ring
lemma Zix (H d s:ℕ) (R m:ℤ) (hR:1≤ R) (hm:0 < m)
  (r:ℕ) (hrN:r < H+d):
  (∑ i:Fin (H+d+1),rowU s R m i*
   (ZbP s (qInt s (1-R)) r).coeff i.val)=
   qInt s (m-1)*PowerSeries.coeff r (rg s (R-2) (m-1).toNat):=by
 have hm':(m.toNat:ℤ)=m:=Int.toNat_of_nonneg hm.le
 let f:=rg s R m.toNat
 have hr:=congrArg (PowerSeries.coeff (r+1)) (Ziv R m s hR hm)
 have h0:PowerSeries.coeff 0 f=0:=by
  simp [f,rg,PowerSeries.coeff_X_pow_mul',show ¬ m.toNat≤ 0 by omega]
 change PowerSeries.coeff (r+1)
  (C (qInt s (-1))*(rf s 1*rf s (2-R))*rescale (qInt s 1) f)=_ at hr
 have hx:PowerSeries.coeff (r+1) (PowerSeries.X*rg s (R-2) (m-1).toNat)=
   PowerSeries.coeff r (rg s (R-2) (m-1).toNat):=by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul (rg s (R-2) (m-1).toNat) 1 r
 rw [Ziw s R r f h0,PowerSeries.coeff_C_mul,hx] at hr
 let W (p:Polynomial Zao):=∑ i:Fin (H+d+1),
   PowerSeries.coeff i.val f*p.coeff i.val
 have hwC (a:Zao) (p:Polynomial Zao):W (Polynomial.C a*p)=a*W p:=by
  simp only [W,Polynomial.coeff_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
 have hwA (p q:Polynomial Zao):W (p+q)=W p+W q:=by
  simp only [W,Polynomial.coeff_add,mul_add,Finset.sum_add_distrib]
 have hwS (p q:Polynomial Zao):W (p-q)=W p-W q:=by
  simp only [W,Polynomial.coeff_sub,mul_sub,Finset.sum_sub_distrib]
 have hwX (i:ℕ) (hi:i < H+d+1):
   W (Polynomial.X^i)=PowerSeries.coeff i f:=by
  unfold W
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (⟨i,hi⟩:Fin (H+d+1))]
  ·simp
  ·intro j _ hj
   rw [if_neg (fun he=> hj (Fin.ext he)),mul_zero]
  ·simp
 have heval (i:Fin (H+d+1)):rowU s R m i=PowerSeries.coeff i.val f:=by
  rw [← hm']
  exact Ziu s R m.toNat i
 simp_rw [heval]
 change W _=_
 rw [ZbP,hwC,hwS,hwA,hwX _ (by omega),hwC,hwX _ (by omega)]
 by_cases he:r=0
 ·rw [if_pos he,show W 0=0 by simp [W]]
  simpa only [if_pos he] using hr
 ·rw [if_neg he,hwC,hwX _ (by omega)]
  simpa only [if_neg he] using hr
def rpoly (s:ℕ) (a:ℕ→ ℤ) (n:ℕ):Polynomial Zao:=
 ∏ j∈ Finset.range n,(1-Polynomial.C (qInt s (a j))*Polynomial.X)
lemma Ziy (c:Zao):
  (1-Polynomial.C c*Polynomial.X).natDegree≤ 1:=
 Polynomial.natDegree_sub_le_of_le (p:=(1:Polynomial Zao))
  (q:=Polynomial.C c*Polynomial.X) (m:=1) (n:=1)
  (by rw [Polynomial.natDegree_one]; omega)
  ((Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X)
lemma Ziz (s:ℕ) (a:ℕ→ ℤ) (n:ℕ):
  (rpoly s a n).natDegree≤ n:=by
 induction n with
 | zero=> simp [rpoly]
 | succ n ih=>
  unfold rpoly
  rw [Finset.prod_range_succ]
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih (Ziy _))
lemma ZiA (s:ℕ) (a:ℕ→ ℤ) (n:ℕ):
  (rpoly s a n).reflect n=
   Polynomial.C ((-1:Zao)^n*qInt s (∑ j∈ Finset.range n,a j))*
   rpoly s (fun j=> -a j) n:=by
 have hp (e:ℤ):(1-Polynomial.C (qInt s e)*Polynomial.X).reflect 1=
   Polynomial.C (-qInt s e)*(1-Polynomial.C (qInt s (-e))*Polynomial.X):=by
  simp only [Polynomial.reflect_sub,Polynomial.reflect_C_mul,Polynomial.reflect_one_X]
  rw [show (1:Polynomial Zao).reflect 1=Polynomial.X by
   simpa using (Polynomial.reflect_C (1:Zao) 1)]
  have he:-qInt s e*qInt s (-e)=-1:=by rw [neg_mul,← Zaq]; simp [Zap]
  rw [mul_sub,mul_one,← mul_assoc,← map_mul,he]
  simp only [map_neg,map_one,neg_one_mul]
  ring
 induction n with
 | zero=> simp [rpoly,Zap]
 | succ n ih=>
  have h (b:ℕ→ ℤ):rpoly s b (n+1)=
    rpoly s b n*(1-Polynomial.C (qInt s (b n))*Polynomial.X):=by
   simp only [rpoly,Finset.prod_range_succ]
  rw [h a,h (fun j=> -a j),Polynomial.reflect_mul _ _ (Ziz s a n)
   (Ziy _),ih,hp,Finset.sum_range_succ,Zaq,pow_succ]
  simp only [map_mul,map_neg,map_one]
  ring
lemma ZiB (s:ℕ) (a:ℕ→ ℤ) (n:ℕ):
  (↑(rpoly s a n):PowerSeries Zao)=∏ j∈ Finset.range n,rf s (a j):=by
 have hs (p q:Polynomial Zao):(↑(p-q):PowerSeries Zao)=p-(q:PowerSeries Zao):=by
  ext n
  simp only [Polynomial.coeff_coe,map_sub,Polynomial.coeff_sub]
 induction n with
 | zero=> simp [rpoly]
 | succ n ih=>
  rw [show rpoly s a (n+1)=
   rpoly s a n*(1-Polynomial.C (qInt s (a n))*Polynomial.X) by
    simp only [rpoly,Finset.prod_range_succ],
   Polynomial.coe_mul,ih,Finset.prod_range_succ]
  simp only [rf,hs,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
lemma ZiC (H d s:ℕ):
  (↑((ZbQ H d s).reflect (H+d)):PowerSeries Zao)=
   C ((-1:Zao)^d*qInt s (d.choose 2:ℤ))*rd s 0 d:=by
 unfold ZbQ
 rw [Polynomial.reflect_mul _ _ (by simp) (Zcg _ _),
  Polynomial.reflect_monomial,Polynomial.revAt_le (Nat.le_refl H),Nat.sub_self,pow_zero,one_mul]
 change (↑((rpoly s (fun j=> (j:ℤ)) d).reflect d):PowerSeries Zao)=_
 rw [ZiA]
 have hs:(∑ j∈ Finset.range d,(j:ℤ))=(d.choose 2:ℤ):=by
  rw [← Nat.cast_sum,Finset.sum_range_id,Nat.choose_two_right]
 simp [hs,ZiB,rd]
lemma ZiD (s R L:ℕ):
  rd s 0 (R+L)=rd s 0 R*rd s (R:ℤ) L:=by
 simp only [rd,Finset.prod_range_add]
 congr 1
 apply Finset.prod_congr rfl
 intro j _
 congr 1
 push_cast
 ring
lemma ZiE (s R L i:ℕ) (hi:i≤ L):
  PowerSeries.coeff (L-i) (rd s (R:ℤ) L)=
   ((-1:Zao)^L*
    qInt s (-(R:ℤ)*L-L.choose 2+(2*(R:ℤ)+L-1)*i))*
    PowerSeries.coeff i (rd s (R:ℤ) L):=by
 let a (j:ℕ):=-(R:ℤ)-j
 let b:=2*(R:ℤ)+L-1
 have hr:(↑(rpoly s a L):PowerSeries Zao)=rd s R L:=ZiB s a L
 have hb:(↑(rpoly s (fun j=> -a j) L):PowerSeries Zao)=
   rescale (qInt s b) (rd s R L):=by
  rw [ZiB,← Finset.prod_range_reflect (fun j=> rf s (-a j)) L,rd,map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Zir,show b+(-(R:ℤ)-j)=-a (L-1-j) by
   dsimp [b,a]
   have hj':=Finset.mem_range.mp hj
   push_cast [Nat.cast_sub (show L-1≥ j by omega),Nat.cast_sub (show L≥ 1 by omega)]
   ring]
 have he:=congrArg (fun p:Polynomial Zao=> p.coeff i) (ZiA s a L)
 change ((rpoly s a L).reflect L).coeff i=_ at he
 rw [Polynomial.coeff_reflect,Polynomial.revAt_le hi,Polynomial.coeff_C_mul] at he
 rw [← Polynomial.coeff_coe (rpoly s a L) (L-i),
  ← Polynomial.coeff_coe (rpoly s (fun j=> -a j) L) i] at he
 rw [hr,hb,PowerSeries.coeff_rescale,Zat] at he
 have hsum:(∑ j∈ Finset.range L,a j)=-(R:ℤ)*L-L.choose 2:=by
  have h:(∑ j∈ Finset.range L,(j:ℤ))=(L.choose 2:ℤ):=by
   rw [← Nat.cast_sum,Finset.sum_range_id,Nat.choose_two_right]
  simp [a,Finset.sum_sub_distrib,h,nsmul_eq_mul,mul_comm]
 rw [hsum,← mul_assoc,mul_assoc ((-1:Zao)^L),← Zaq] at he
 exact he
lemma ZiF (H d s R:ℕ) (hR:R≤ d) (m:ℤ) (hm:0≤ m):
  (∑ i:Fin (H+d+1),
   rowU s (R:ℤ) m i*(ZbQ H d s).coeff i.val)=
   ((-1:Zao)^d*qInt s (d.choose 2:ℤ))*
    PowerSeries.coeff (H+d) (PowerSeries.X^m.toNat*rd s R (d-R)):=by
 let N:=H+d
 let f:=rg s R m.toNat
 let p:=ZbQ H d s
 let c:=(-1:Zao)^d*qInt s (d.choose 2:ℤ)
 have hm':(m.toNat:ℤ)=m:=Int.toNat_of_nonneg hm
 have heval (i:Fin (N+1)):rowU s R m i=PowerSeries.coeff i.val f:=by
  rw [← hm']
  exact Ziu s R m.toNat i
 simp_rw [heval]
 change (∑ i:Fin (N+1),PowerSeries.coeff i.val f*p.coeff i.val)=_
 calc
  _=PowerSeries.coeff N (f*(↑(p.reflect N):PowerSeries Zao)):=by
   rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun j=> PowerSeries.coeff j.1 f*PowerSeries.coeff j.2 (↑(p.reflect N):PowerSeries Zao)),
    Fin.sum_univ_eq_sum_range (fun i:ℕ=> PowerSeries.coeff i f*p.coeff i)]
   apply Finset.sum_congr rfl
   intro i hi
   have hi':i≤ N:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
   rw [Polynomial.coeff_coe,Polynomial.coeff_reflect,Polynomial.revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self hi']
  _=_:=by
   rw [show (↑(p.reflect N):PowerSeries Zao)=C c*rd s 0 d from ZiC H d s]
   have hp:rd s 0 d=rd s 0 R*rd s R (d-R):=by
    conv_lhs=> rw [← Nat.add_sub_of_le hR]
    exact ZiD s R (d-R)
   have hi:invOfUnit (rd s 0 R) 1*rd s 0 R=1:=by rw [mul_comm,rd_inv]
   dsimp [f,rg,rk]
   rw [hp]
   rw [show PowerSeries.X^m.toNat*invOfUnit (rd s 0 R) 1*
     (C c*(rd s 0 R*rd s R (d-R)))=
     C c*((PowerSeries.X^m.toNat*rd s R (d-R))*
      (invOfUnit (rd s 0 R) 1*rd s 0 R)) by ring,
    hi,mul_one,PowerSeries.coeff_C_mul]
def ZiG (H d:ℕ) (R:ℤ):ℤ:=2*(H:ℤ)+d+R
def rAlpha (H d s:ℕ) (R m:ℤ):Zao:=
 (-1)^((d:ℤ)-R).toNat*qInt s (((d+R-1)*(2*m-ZiG H d R))/2)
lemma ZiH (s R L n:ℕ) (h:L < n):
  PowerSeries.coeff n (rd s (R:ℤ) L)=0:=by
 have he:(↑(rpoly s (fun j=> -(R:ℤ)-j) L):PowerSeries Zao)=rd s R L:=
  ZiB _ _ _
 rw [← he,Polynomial.coeff_coe]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Ziz _ _ _).trans_lt h)
lemma ZiI (H d s R:ℕ) (hR:R≤ d) (m:ℤ)
  (hm:0≤ m) (hm':m≤ ZiG H d R):
  PowerSeries.coeff (H+d) (PowerSeries.X^m.toNat*rd s R (d-R))=
   rAlpha H d s R m*
    PowerSeries.coeff (H+d)
     (PowerSeries.X^(ZiG H d R-m).toNat*rd s R (d-R)):=by
 let N:=H+d
 let L:=d-R
 let c:=ZiG H d R
 have hc:c=(N:ℤ)+N-L:=by dsimp [c,N,L,ZiG]; omega
 change PowerSeries.coeff N (PowerSeries.X^m.toNat*rd s R L)=
  rAlpha H d s R m*PowerSeries.coeff N (PowerSeries.X^(c-m).toNat*rd s R L)
 simp only [PowerSeries.coeff_X_pow_mul']
 by_cases h₁:m.toNat≤ N
 ·rw [if_pos h₁]
  by_cases h₂:(c-m).toNat≤ N
  ·rw [if_pos h₂]
   let i:=N-m.toNat
   have hi:i≤ L:=by dsimp [i]; omega
   have he:N-(c-m).toNat=L-i:=by dsimp [i]; omega
   rw [he,ZiE s R L i hi]
   have hL:(L:ℤ)=(d:ℤ)-R:=by dsimp [L]; omega
   have hI:(i:ℤ)=(N:ℤ)-m:=by dsimp [i]; omega
   have h2:=ZdK L
   let v:ℤ:=-(R:ℤ)*L-L.choose 2+(2*(R:ℤ)+L-1)*i
   let u:ℤ:=(d+R-1)*(2*m-c)
   have hv:2*v=-u:=by
    dsimp [v,u]
    rw [hI,hc]
    nlinarith only [hL,h2,congrArg (fun x:ℤ=> x*(2*m-(N:ℤ)-N+L)) hL]
   have hu:u/2+v=0:=by omega
   have hp:((d:ℤ)-R).toNat=L:=by omega
   change _=((-1:Zao)^((d:ℤ)-R).toNat*qInt s (u/2))*
    (((-1:Zao)^L*qInt s v)*PowerSeries.coeff i (rd s R L))
   rw [hp,← mul_assoc,mul_mul_mul_comm,← Zaq,hu,Zap,mul_one,
    ← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  ·rw [if_neg h₂,mul_zero,ZiH s R L _ (by omega)]
 ·rw [if_neg h₁]
  by_cases h₂:(c-m).toNat≤ N
  ·rw [if_pos h₂,ZiH s R L _ (by omega),mul_zero]
  ·rw [if_neg h₂,mul_zero]
lemma ZiJ (H d s:ℕ) (R m:ℤ)
  (hR:0≤ R∧ R≤ (d:ℤ)) (hm:0≤ m∧ m≤ ZiG H d R):
  (∑ i:Fin (H+d+1),
   (rowU s R m i-rAlpha H d s R m*rowU s R (ZiG H d R-m) i)*
   (ZbQ H d s).coeff i.val)=0:=by
 rw [← Int.toNat_of_nonneg hR.1] at hm ⊢
 have h:R.toNat≤ d:=by omega
 simp_rw [sub_mul,Finset.sum_sub_distrib,mul_assoc (rAlpha H d s _ _),← Finset.mul_sum,
  ZiF H d s _ h _ hm.1]
 rw [ZiF H d s _ h _ (by omega)]
 rw [ZiI H d s _ h _ hm.1 hm.2]
 ring
lemma ZiK (H d s:ℕ) (R m:ℤ) (hR:R≤ (d:ℤ)):
  rAlpha H d s R m*qInt s (ZiG H d R-m-1)=
   qInt s (m-1)*rAlpha H d s (R-2) (m-1):=by
 let w:=2*m-ZiG H d R
 have hw:2*(m-1)-ZiG H d (R-2)=w:=by dsimp [w,ZiG]; ring
 have hp:((d:ℤ)-(R-2)).toNat=((d:ℤ)-R).toNat+2:=by omega
 have he:((d+R-1)*w)/2+(ZiG H d R-m-1)=
   (m-1)+((d+(R-2)-1)*w)/2:=by
  rw [show (d+(R-2)-1)*w=(d+R-1)*w-2*w by ring]
  dsimp [w]
  omega
 unfold rAlpha
 rw [hw,hp,pow_add,neg_one_sq,mul_one,mul_assoc,← Zaq,he,Zaq]
 ring
lemma ZiL {N s:ℕ} (R m:ℤ) (i:Fin N):
  rowU s R m i.castSucc=rowU s R m i:=by
 by_cases h:R=-1 <;> simp only [rowU,h,if_true,if_false,Pi.smul_apply,
  Pi.sub_apply,Zip,Fin.val_castSucc]
end Reflected
def ZiM (H d s:ℕ) (R m:ℤ):Fin (H+d)→ Zao:=
 rowU s R m-rAlpha H d s R m • rowU s R (ZiG H d R-m)
lemma ZiN {H d s:ℕ} (_hs:0 < s) (R m:ℤ)
  (hR:1≤ R∧ R≤ (d:ℤ)) (hm:0 < m∧ m < 2*(H:ℤ)+d+R):
  Matrix.vecMul (ZiM H d s R m) (ZbU H d s (qInt s (1-R)))=
   qInt s (m-1) • ZiM H d s (R-2) (m-1):=by
 funext r
 let N:=H+d
 let c:=ZiG H d R
 let y:=qInt s (1-R)
 let u (i:Fin (N+1)):=rowU s R m i-rAlpha H d s R m*rowU s R (c-m) i
 let p:=ZbQ H d s
 let P:=ZbP s y r.val
 let B:=ZbR H d s y r.val
 let a:=P.coeff N/p.coeff N
 have hc:0 < c-m:=by dsimp [c,ZiG]; omega
 have hp:=ZiJ H d s R m ⟨by omega,hR.2⟩
  ⟨hm.1.le,by dsimp [ZiG]; omega⟩
 have hz:B.coeff N=0:=
  (Polynomial.degree_lt_iff_coeff_zero _ _).mp (Zet y r.isLt) N le_rfl
 have hu (i:Fin N):u i.castSucc=ZiM H d s R m i:=by
  simp only [u,c,ZiM,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,ZiL]
 rw [Matrix.vecMul_apply_eq_sum]
 simp_rw [← hu]
 change (∑ i:Fin N,u i.castSucc*B.coeff i.val)=_
 have h:(∑ i:Fin (N+1),u i*B.coeff i.val)=
   ∑ i:Fin N,u i.castSucc*B.coeff i.val:=by
  rw [Fin.sum_univ_castSucc]
  simp [hz]
 rw [← h]
 have ht (i:ℕ):B.coeff i=P.coeff i-a*p.coeff i:=by
  change (P-Polynomial.C a*p).coeff i=_
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
 simp_rw [ht,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ a,← Finset.mul_sum]
 change (∑ i:Fin (N+1),u i*P.coeff i.val) -
  a*(∑ i:Fin (N+1),u i*p.coeff i.val)=_
 rw [hp,mul_zero,sub_zero]
 simp only [u,sub_mul,Finset.sum_sub_distrib,mul_assoc (rAlpha H d s _ _),← Finset.mul_sum,P,y]
 rw [Zix H d s R m hR.1 hm.1 r.val r.isLt,
  Zix H d s R (c-m) hR.1 hc r.val r.isLt,← mul_assoc,ZiK H d s R m hR.2]
 have hc':ZiG H d (R-2)-(m-1)=c-m-1:=by dsimp [c,ZiG]; ring
 have hm':((m-1).toNat:ℤ)=m-1:=by omega
 have hm'':((c-m-1).toNat:ℤ)=c-m-1:=by omega
 simp only [ZiM,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hc']
 rw [show rowU s (R-2) (m-1) r=
  PowerSeries.coeff r.val (rg s (R-2) (m-1).toNat) from
   hm' ▸ Ziu s (R-2) (m-1).toNat r,
  show rowU s (R-2) (c-m-1) r=
  PowerSeries.coeff r.val (rg s (R-2) (c-m-1).toNat) from
   hm'' ▸ Ziu s (R-2) (c-m-1).toNat r]
 ring
def ZiO {H d:ℕ} (h:State H d) (i:Fin d):ℕ:=
 i.val+(H-(h.val i).val)
lemma ZiP {H d:ℕ} (h:State H d) (i:Fin d):
  (Zbg (Zba h) i).val=ZiO h i:=by
 let e:Fin d ↪o Fin (H+d):=OrderEmbedding.ofStrictMono
  (fun j=> ⟨ZiO h j,by unfold ZiO; have:=j.isLt; omega⟩)
  (fun a b hab=> by
   have hh:(h.val b).val≤ (h.val a).val:=h.prop hab.le
   exact Nat.add_lt_add_of_lt_of_le hab (Nat.sub_le_sub_left hh H))
 have he:Zbg (Zba h)=e:=by
  unfold Zbg
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  rw [Zbf,Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _,?_⟩
  intro hj
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp hj
  have hv:ZaU h k.rev+k.val=ZiO h j:=congrArg Fin.val hk
  have hh:(h.val j).val≤ H:=by have:=(h.val j).isLt; omega
  have hr:=Fin.val_rev k
  have hconj:=ZaZ h k.rev j
  unfold ZiO at hv
  omega
 rw [he]
 rfl
def ZiQ {H d:ℕ} (h:State H d) (R c:ℕ):State (H+c) d:=by
 refine ⟨fun j=> ⟨ZaP h j.val+if j.val < R then c else 0,?_⟩,?_⟩
 ·have hj:=(h.val j).isLt
  simp only [ZaP,dif_pos j.isLt]
  change (h.val j).val+_ < _
  split_ifs <;> omega
 ·intro i j hij
  have hji:(h.val j).val≤ (h.val i).val:=h.prop hij
  change ZaP h j.val+(if j.val < R then c else 0)≤
   ZaP h i.val+(if i.val < R then c else 0)
  have hij':i.val≤ j.val:=hij
  simp only [ZaP,dif_pos i.isLt,dif_pos j.isLt]
  change (h.val j).val+(if j.val < R then c else 0)≤
   (h.val i).val+(if i.val < R then c else 0)
  split_ifs <;> omega
def ZiR {H d:ℕ} (β:State H d→ Zao) (R c:ℕ):State (H+c) d→ Zao:=
 fun g=> ∑ h,if ZiQ h R c=g then β h else 0
def ZiS {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao):State H d→ Zao:=
 fun h=> (F.submatrix id (Zba h).1).det
def ZiT {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao) (s R c:ℕ):
  Matrix (Fin (H+c)) (Fin (H+c+d)) Zao:=fun i j=>
 if hi:i.val < c then rowU s R (R+i.val:ℕ) j
 else if hj:c≤ j.val then F ⟨i.val-c,by omega⟩ ⟨j.val-c,by omega⟩
 else 0
def ZiU (s R m:ℕ):Polynomial Zao→ₗ[Zao] Zao:=
 Zeu (fun i=> PowerSeries.coeff i (rg s R m))
lemma ZiV {N s R m:ℕ} (p:Polynomial Zao) (hp:p.degree < N):
  ZiU s R m p=∑ i:Fin N,rowU s (R:ℤ) (m:ℤ) i*p.coeff i.val:=by
 unfold ZiU
 rw [Zev _ p hp]
 exact Finset.sum_congr rfl (fun i _=> by rw [Ziu,mul_comm])
lemma ZiW (s R m k:ℕ):
  ZiU s R m (Polynomial.X^k*newton s R)=
   if m=k+R then (-1:Zao)^R*qInt s (R.choose 2:ℤ) else 0:=by
 have hp:(ZbQ k R s).degree < ((k+R+1:ℕ):WithBot ℕ):=by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  have hk:k≤ i:=by omega
  rw [ZbQ,Polynomial.coeff_X_pow_mul',if_pos hk]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcg s R).trans_lt (by omega))
 change ZiU s R m (ZbQ k R s)=_
 rw [ZiV _ hp,ZiF k R s R le_rfl (m:ℤ) (by positivity)]
 simp only [Nat.sub_self,rd,Finset.range_zero,Finset.prod_empty,mul_one,Int.toNat_natCast,
  PowerSeries.coeff_X_pow]
 by_cases h:m=k+R
 ·simp only [if_pos h,if_pos h.symm,mul_one]
 ·simp only [if_neg h,if_neg (Ne.symm h),mul_zero]
lemma ZiX (s R m k:ℕ) (p:Polynomial Zao)
  (hm:m < k+R):ZiU s R m (Polynomial.X^k*newton s R*p)=0:=by
 conv_lhs=> rw [p.as_sum_range_C_mul_X_pow]
 rw [Finset.mul_sum,map_sum]
 apply Finset.sum_eq_zero
 intro i _
 rw [show Polynomial.X^k*newton s R*(Polynomial.C (p.coeff i)*Polynomial.X^i)=
   Polynomial.C (p.coeff i)*(Polynomial.X^(k+i)*newton s R) by rw [pow_add]; ring,
  ← Polynomial.smul_eq_C_mul,map_smul,ZiW,if_neg (by omega),smul_zero]
lemma ZiY (s R m j a:ℕ) (ha:R < a) (hm:m < j+1+R):
  ZiU s R m (Polynomial.X^j*ZbN s a)=0:=by
 obtain ⟨b,rfl⟩:∃ b,a=R+b+1:=⟨a-R-1,by omega⟩
 rw [Zcm]
 let Q:Polynomial Zao:=∏ l∈ Finset.range b,
  (1-Polynomial.C (qInt s (R+l:ℕ))*Polynomial.X)
 have hQ:newton s (R+b)=newton s R*Q:=by
  simp only [newton,Q,Finset.prod_range_add]
 rw [hQ,show Polynomial.X^j*
   -(Polynomial.C (qInt s (R+b:ℕ))*Polynomial.X*(newton s R*Q))=
   Polynomial.X^(j+1)*newton s R*(-Polynomial.C (qInt s (R+b:ℕ))*Q) by
    rw [pow_succ]; ring]
 exact ZiX _ _ _ _ _ hm
lemma ZiZ {H d s:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (g:State H d):
  Matrix.vecMul (ZiS F) (ZbO s) g=
   qInt s (-(H:ℤ)*d.choose 2)*(F*(phi s g).transpose).det:=by
 rw [Matrix.vecMul_apply_eq_sum,ZaM,Finset.mul_sum]
 symm
 let e:=Equiv.ofBijective (@Zba H d) Zbe
 refine Finset.sum_bij (fun f hf=> e.symm ⟨f,(Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
 ·simp
 ·intro a ha b hb he
  exact congrArg Subtype.val (e.symm.injective he)
 ·intro h _
  exact ⟨(Zba h).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Zba h).prop⟩,
   e.symm_apply_apply h⟩
 ·intro f hf
  have he:(Zba (e.symm ⟨f,(Finset.mem_filter.mp hf).2⟩)).val=f:=
   congrArg Subtype.val (e.apply_symm_apply ⟨f,(Finset.mem_filter.mp hf).2⟩)
  rw [show ((phi s g).transpose.submatrix f id)=
   ((phi s g).submatrix id f).transpose by rfl,Matrix.det_transpose,ZiS,ZbO,he]
  ring
lemma Zja {H d:ℕ} (h:State H d) (R c:ℕ) (j:Fin d):
  ((ZiQ h R c).val j).val=(h.val j).val+if j.val < R then c else 0:=by
 simp [ZiQ,ZaP,dif_pos j.isLt]
lemma Zjb {H d:ℕ} (R c:ℕ):
  Function.Injective (fun h:State H d=> ZiQ h R c):=by
 intro h g he
 apply ZaO
 intro j
 have hh:=congrArg (fun h:State (H+c) d=> (h.val j).val) he
 simpa only [Zja,Nat.add_right_cancel_iff] using hh
lemma Zjc {H d R c:ℕ} (hR:R≤ d) (h:State H d)
  (hh:∀ j:Fin d,j.val < R→ (h.val j).val=H) (i:Fin (H+c)):
  parts (ZiQ h R c) i=if hi:c≤ i.val then parts h ⟨i.val-c,by have:=i.isLt; omega⟩ else R:=by
 have hi:=i.isLt
 unfold parts
 split_ifs with hci
 ·apply ZaY (d:=d) (ZaV _ _) (ZaV _ _)
  intro j
  rw [ZaZ,ZaZ,Zja]
  have hz:i.rev.val=(⟨i.val-c,by omega⟩:Fin H).rev.val:=by
   rw [Fin.val_rev,Fin.val_rev]
   change H+c-(i.val+1)=H-(i.val-c+1)
   omega
  rw [hz]
  by_cases hj:j.val < R
  ·rw [if_pos hj,hh j hj]
   exact iff_of_true (by have:=(⟨i.val-c,by omega⟩:Fin H).rev.isLt; omega)
    (⟨i.val-c,by omega⟩:Fin H).rev.isLt
  ·simp [hj]
 ·apply ZaY (d:=d) (ZaV _ _) hR
  intro j
  rw [ZaZ,Zja]
  by_cases hj:j.val < R
  ·rw [if_pos hj,hh j hj]
   exact iff_of_true i.rev.isLt hj
  ·rw [if_neg hj,Nat.add_zero]
   have hrev:H≤ i.rev.val:=by rw [Fin.val_rev]; omega
   have hj':=(h.val j).isLt
   exact iff_of_false (by omega) hj
lemma Zjd {H d R c:ℕ} (g:State (H+c) d)
  (hg:∀ i:Fin (H+c),R≤ parts g i)
  (hg':∀ i:Fin (H+c),i.val < c→ parts g i=R):
  ∃ h:State H d,(∀ j:Fin d,j.val < R→ (h.val j).val=H)∧ ZiQ h R c=g:=by
 have h₁ (j:Fin d) (hj:j.val < R):(g.val j).val=H+c:=by
  apply ZaY (d:=H+c) (by have:=(g.val j).isLt; omega) le_rfl
  intro i
  have h:=hg i.rev
  change R≤ ZaU g i.rev.rev at h
  rw [Fin.rev_rev] at h
  exact iff_of_true ((ZaZ g i j).mp (hj.trans_le h)) i.isLt
 have h₂ (j:Fin d) (hj:R≤ j.val):(g.val j).val≤ H:=by
  by_contra! hh
  let i:Fin (H+c):=⟨H,by have:=(g.val j).isLt; omega⟩
  have hi:i.rev.val < c:=by
   change H+c-(H+1) < c
   have:=i.isLt
   change H < H+c at this
   omega
  have hc:=hg' i.rev hi
  change ZaU g i.rev.rev=R at hc
  rw [Fin.rev_rev] at hc
  have h:=(ZaZ g i j).mpr hh
  omega
 let h:State H d:=⟨fun j=> ⟨min H (g.val j).val,by omega⟩,
  fun i j hij=> min_le_min_left H (g.prop hij)⟩
 refine ⟨h,fun j hj=> by change min H (g.val j).val=H; rw [h₁ j hj]; omega,?_⟩
 apply ZaO
 intro j
 rw [Zja]
 change min H (g.val j).val+(if j.val < R then c else 0)=_
 by_cases hj:j.val < R
 ·rw [if_pos hj,h₁ j hj]; omega
 ·rw [if_neg hj,add_zero,min_eq_right (h₂ j (Nat.le_of_not_gt hj))]
lemma Zje {N s R m:ℕ} (i:Fin N) (hi:i.val < m):
  rowU s (R:ℤ) (m:ℤ) i=0:=by
 rw [Ziu,rg,PowerSeries.coeff_X_pow_mul',if_neg (not_le_of_gt hi)]
lemma Zjf {N s R m:ℕ} (i:Fin N) (hi:i.val=m):
  rowU s (R:ℤ) (m:ℤ) i=1:=by
 rw [Ziu,rg,hi,PowerSeries.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
  PowerSeries.coeff_zero_eq_constantCoeff_apply,rk,if_neg (by omega),
  PowerSeries.constantCoeff_invOfUnit]
 rfl
lemma Zjg {H d s R c:ℕ} {F:Matrix (Fin H) (Fin (H+d)) Zao}
  (hF:∀ i j,j.val < R→ F i j=0)
  (i:Fin (H+c)) (j:Fin (H+c+d)) (hj:j.val < R):ZiT F s R c i j=0:=by
 unfold ZiT
 split_ifs with hi hc
 ·exact Zje j (by omega)
 ·exact hF _ _ (by dsimp; omega)
 ·rfl
lemma Zjh {H d s R c:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (g:State (H+c) d) (i j:Fin (H+c)) (hi:i.val < c):
  (ZiT F s R c*(phi s g).transpose) i j=
   ZiU s R (R+i.val) (Polynomial.X^j.val*ZbN s (parts g j)):=by
 let p:Polynomial Zao:=Polynomial.X^j.val*ZbN s (parts g j)
 have hp:p.degree < ((H+c+d:ℕ):WithBot ℕ):=by
  apply Polynomial.degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  apply Polynomial.natDegree_mul_le.trans_lt
  rw [Polynomial.natDegree_X_pow]
  have:=j.isLt
  have:=ZcH g j
  have:=Zcj s (parts g j)
  change j.val+(ZbN s (parts g j)).natDegree < H+c+d
  omega
 rw [ZiV _ hp,Matrix.mul_apply]
 simp only [ZiT,dif_pos hi,Matrix.transpose_apply]
 rfl
lemma Zji {H d s R c:ℕ} {F:Matrix (Fin H) (Fin (H+d)) Zao}
  (hF:∀ i j,j.val < R→ F i j=0) (g:State (H+c) d)
  (hb:¬(∀ i,R≤ parts g i)∨ ¬(∀ i:Fin (H+c),i.val < c→ parts g i≤ R)):
  (ZiT F s R c*(phi s g).transpose).det=0:=by
 let M:=ZiT F s R c*(phi s g).transpose
 rcases hb with h | h
 ·push Not at h
  obtain ⟨i,hi⟩:=h
  let j:Fin (H+c):=⟨0,by have:=i.isLt; omega⟩
  have hlow:parts g j < R:=(ZcG g (show j≤ i from Nat.zero_le i.val)).trans_lt hi
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk:k.val < R
  ·rw [Zjg hF i k hk,zero_mul]
  ·rw [Matrix.transpose_apply,Zdp g j k (by change parts g j+0 < k.val; omega),
    mul_zero]
 ·push Not at h
  obtain ⟨j,hj,hR⟩:=h
  have hc:0 < c:=by omega
  have hn:c≤ H+c:=by omega
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hex:∃ k:Fin (H+c),c-1≤ k.val∧ (σ k).val < c:=by
   by_contra! hh
   let f (i:Fin c):Fin (c-1):=
    ⟨(σ.symm (Fin.castLE hn i)).val,by
     apply Nat.lt_of_not_ge
     intro hi
     have h':=hh _ hi
     rw [Equiv.apply_symm_apply] at h'
     exact (not_le_of_gt i.isLt) h'⟩
   have hfin:=Fintype.card_le_of_injective f (fun i j he=> by
    have h':Fin.castLE hn i=Fin.castLE hn j:=
     σ.symm.injective (Fin.ext (congrArg (fun k:Fin (c-1)=> k.val) he))
    exact Fin.ext (congrArg (fun k:Fin (H+c)=> k.val) h'))
   simp only [Fintype.card_fin] at hfin
   omega
  obtain ⟨k,hk,hi⟩:=hex
  have hg:R < parts g k:=hR.trans_le (ZcG g (by show j.val≤ k.val; omega))
  have hz:M (σ k) k=0:=by
   rw [show M (σ k) k=_ from Zjh F g (σ k) k hi,
    ZiY s R (R+(σ k).val) k.val (parts g k) hg (by omega)]
  rw [Finset.prod_eq_zero (f:=fun i=> M (σ i) i) (Finset.mem_univ k) hz,mul_zero]
lemma Zjj {H d s R c:ℕ} {F:Matrix (Fin H) (Fin (H+d)) Zao}
  (hR:R≤ d) (hF:∀ i j,j.val < R→ F i j=0) (h:State H d)
  (hh:∀ i:Fin d,i.val < R→ (h.val i).val=H):
  (ZiT F s R c*(phi s (ZiQ h R c)).transpose).det=
   ((-1:Zao)^(c*R)*qInt s ((c:ℤ)*R.choose 2))*(F*(phi s h).transpose).det:=by
 let g:=ZiQ h R c
 let K:=ZiT F s R c*(phi s g).transpose
 let L:=F*(phi s h).transpose
 let e:Fin c ⊕ Fin H ≃ Fin (H+c):=finSumFinEquiv.trans (finCongr (Nat.add_comm c H))
 let f:Fin c ⊕ Fin (H+d) ≃ Fin (H+c+d):=
  finSumFinEquiv.trans (finCongr (by omega))
 let l (i:Fin c):=e (Sum.inl i)
 let r (i:Fin H):=e (Sum.inr i)
 have hl (i:Fin c):(l i).val=i.val:=rfl
 have hr (i:Fin H):(r i).val=c+i.val:=rfl
 have hfl (i:Fin c):(f (Sum.inl i)).val=i.val:=rfl
 have hfr (i:Fin (H+d)):(f (Sum.inr i)).val=c+i.val:=rfl
 have hleft (j:Fin c):parts g (l j)=R:=by
  rw [Zjc hR h hh,dif_neg (by rw [hl]; exact Nat.not_le_of_lt j.isLt)]
 have hright (j:Fin H):parts g (r j)=parts h j:=by
  rw [Zjc hR h hh,dif_pos (by rw [hr]; omega)]
  congr 1
  apply Fin.ext
  change (r j).val-c=j.val
  rw [hr]
  omega
 have hsmall (j:Fin c) (k:Fin (H+c+d)) (hk:R+j.val < k.val):
   phi s g (l j) k=0:=by
  apply Zdp
  change parts g (l j)+(l j).val < k.val
  rw [hleft,hl]
  exact hk
 have hshift (i:Fin H) (j:Fin (H+d)):
   phi s g (r i) (f (Sum.inr j))=phi s h i j:=by
  unfold phi
  change ((Polynomial.X:Polynomial Zao)^(r i).val*ZbN s (parts g (r i))).coeff
   (f (Sum.inr j)).val=_
  rw [hright,hr,hfr,pow_add,mul_assoc,Nat.add_comm c j.val,Polynomial.coeff_X_pow_mul]
  rfl
 have hFst (i:Fin H) (j:Fin c):ZiT F s R c (r i) (f (Sum.inl j))=0:=by
  unfold ZiT
  rw [dif_neg (by rw [hr]; omega),dif_neg (by rw [hfl]; exact Nat.not_le_of_lt j.isLt)]
 have hFsh (i:Fin H) (j:Fin (H+d)):ZiT F s R c (r i) (f (Sum.inr j))=F i j:=by
  unfold ZiT
  rw [dif_neg (by rw [hr]; omega),dif_pos (by rw [hfr]; omega)]
  congr 2 <;> simp [hr,hfr]
 have h21 (i:Fin H) (j:Fin c):K (r i) (l j)=0:=by
  simp only [K,Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk:k.val < R+c
  ·have hi:¬(r i).val < c:=by rw [hr]; omega
   unfold ZiT
   rw [dif_neg hi]
   split_ifs with h
   ·rw [hF _ _ (by dsimp; omega),zero_mul]
   ·rw [zero_mul]
  ·rw [hsmall j k (by have:=j.isLt; omega),mul_zero]
 have h22 (i j:Fin H):K (r i) (r j)=L i j:=by
  simp only [K,L,Matrix.mul_apply,Matrix.transpose_apply]
  rw [← Equiv.sum_comp f,Fintype.sum_sum_type]
  simp only [Function.comp_apply,hFst,zero_mul,Finset.sum_const_zero,zero_add,hFsh,hshift]
 let A:=K.submatrix l l
 let B:=K.submatrix l r
 have htri:A.IsUpperTriangular:=by
  intro i j hij
  change j < i at hij
  change K (l i) (l j)=0
  simp only [K,Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk:k.val < R+i.val
  ·rw [ZiT,dif_pos (by rw [hl]; exact i.isLt),Zje k (by rwa [hl]),zero_mul]
  ·rw [hsmall j k (by change j.val < i.val at hij; omega),mul_zero]
 have hdiag (i:Fin c):A i i=(-1:Zao)^R*qInt s (R.choose 2:ℤ):=by
  let p:Fin (H+c+d):=⟨R+i.val,by have:=i.isLt; omega⟩
  change K (l i) (l i)=_
  simp only [K,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_eq_single p]
  ·rw [ZiT,dif_pos (by rw [hl]; exact i.isLt),Zjf p (by rw [hl]),one_mul]
   unfold phi
   change ((Polynomial.X:Polynomial Zao)^(l i).val*ZbN s (parts g (l i))).coeff p.val=_
   rw [hleft,hl,show p.val=R+i.val from rfl,Polynomial.coeff_X_pow_mul,Zck]
  ·intro k _ hk
   rcases lt_or_gt_of_ne (fun he:k.val=p.val=> hk (Fin.ext he)) with hv | hv
   ·rw [ZiT,dif_pos (by rw [hl]; exact i.isLt),Zje k (by rwa [hl]),zero_mul]
   ·rw [hsmall i k hv,mul_zero]
  ·simp
 have he:K.submatrix e e=Matrix.fromBlocks A B 0 L:=by
  apply Matrix.ext
  intro i j
  cases i <;> cases j
  ·rfl
  ·rfl
  ·exact h21 _ _
  ·exact h22 _ _
 change K.det=_
 rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks_zero₂₁,
  A.det_of_isUpperTriangular htri]
 simp_rw [hdiag]
 rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← pow_mul,Zat]
 dsimp only [L]
 ring
lemma Zjk {H d s:ℕ} (hs:0 < s) (R c:ℕ) (hR:R≤ d)
  (β:State H d→ Zao) (F:Matrix (Fin H) (Fin (H+d)) Zao) (γ:Zao)
  (hb:∀ h,β h≠ 0→ ∀ j:Fin d,j.val < R→ ZaP h j.val=H)
  (hF:∀ (i:Fin H) (j:Fin (H+d)),j.val < R→ F i j=0)
  (hβ:Matrix.vecMul β (ZbO (H:=H) (d:=d) s)⁻¹=γ • ZiS F):
  Matrix.vecMul (ZiR β R c) (ZbO (H:=H+c) (d:=d) s)⁻¹=
   (γ*((-1:Zao)^(c*R))*qInt s ((c:ℤ)*((d.choose 2:ℤ)-R.choose 2))) •
    ZiS (ZiT F s R c):=by
 let B:=ZbO (H:=H) (d:=d) s
 let C:=ZbO (H:=H+c) (d:=d) s
 let a:=(-1:Zao)^(c*R)
 let p:=(c:ℤ)*((d.choose 2:ℤ)-R.choose 2)
 let G:=ZiT F s R c
 have hB:IsUnit B.det:=Zdu hs
 have hC:IsUnit C.det:=Zdu hs
 have hp:=congrArg (fun v=> Matrix.vecMul v B) hβ
 change Matrix.vecMul (Matrix.vecMul β B⁻¹) B=Matrix.vecMul (γ • ZiS F) B at hp
 rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul B hB,Matrix.vecMul_one,Matrix.smul_vecMul] at hp
 have hold (h:State H d):β h=
   γ*(qInt s (-(H:ℤ)*d.choose 2)*(F*(phi s h).transpose).det):=by
  simpa only [Pi.smul_apply,smul_eq_mul,B,ZiZ] using congrFun hp h
 have hnew:ZiR β R c=(γ*a*qInt s p) • Matrix.vecMul (ZiS G) C:=by
  funext g
  simp only [Pi.smul_apply,smul_eq_mul,G,C,ZiZ]
  by_cases hg:(∀ i,R≤ parts g i)∧ (∀ i:Fin (H+c),i.val < c→ parts g i≤ R)
  ·obtain ⟨h,hh,he⟩:=Zjd g hg.1 (fun i hi=> (hg.2 i hi).antisymm (hg.1 i))
   subst g
   unfold ZiR
   rw [Finset.sum_eq_single h]
   ·rw [if_pos rfl,hold,Zjj hR hF h hh]
    have ht:a*a=1:=by simp [a,← mul_pow]
    have hq:qInt s p*qInt s (-(H+c:ℤ)*d.choose 2)*
      qInt s ((c:ℤ)*R.choose 2)=qInt s (-(H:ℤ)*d.choose 2):=by
     rw [← Zaq,← Zaq]
     congr 1
     dsimp [p]
     ring
    calc
     _=γ*(a*a)*(qInt s p*qInt s (-(H+c:ℤ)*d.choose 2)*
       qInt s ((c:ℤ)*R.choose 2))*(F*(phi s h).transpose).det:=by rw [ht,hq]; ring
     _=_:=by dsimp [a]; ring
   ·intro k _ hk
    exact if_neg (fun he=> hk (Zjb R c he))
   ·simp
  ·rw [Zji hF g (not_and_or.mp hg),mul_zero,mul_zero]
   unfold ZiR
   apply Finset.sum_eq_zero
   intro h _
   by_cases he:ZiQ h R c=g
   ·rw [if_pos he]
    by_contra! hz
    have hh (j:Fin d) (hj:j.val < R):(h.val j).val=H:=by
     simpa only [ZaP,dif_pos j.isLt] using hb h hz j hj
    apply hg
    rw [← he]
    refine ⟨?_,?_⟩
    ·intro i
     rw [Zjc hR h hh]
     split_ifs with hi
     ·by_contra! hbad
      let j:Fin d:=⟨parts h ⟨i.val-c,by have:=i.isLt; omega⟩,by omega⟩
      have hj:j.val < R:=hbad
      have hx:=(ZaZ h (⟨i.val-c,by have:=i.isLt; omega⟩:Fin H).rev j).mpr
       (by rw [hh j hj]; exact Fin.isLt _)
      exact (lt_irrefl _) hx
     ·exact le_rfl
    ·intro i hi
     rw [Zjc hR h hh,dif_neg (not_le_of_gt hi)]
   ·exact if_neg he
 change Matrix.vecMul (ZiR β R c) C⁻¹=(γ*a*qInt s p) • ZiS G
 rw [hnew,Matrix.smul_vecMul,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv C hC,Matrix.vecMul_one]
lemma Zjl {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (s:ℕ) (y:Zao):
  Matrix.vecMul (ZiS F) (gauge s y)=
   (((-1:Zao)^H)*qInt s (-(H.choose 2:ℤ))) •
    ZiS (F*ZbU H d s y):=by
 funext h
 rw [Matrix.vecMul_apply_eq_sum]
 change (∑ g:State H d,ZiS F g*
   (((-1:Zao)^H)*qInt s (-(H.choose 2:ℤ))*ZbV (ZbU H d s y) g h))=_
 have he:F*ZbU H d s y=F*(ZbU H d s y).transpose.transpose:=by rw [Matrix.transpose_transpose]
 simp only [Pi.smul_apply,smul_eq_mul,ZiS]
 rw [he,Zcu,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro g _
 have hc:ZbV (ZbU H d s y) g h=ZbV (ZbU H d s y).transpose h g:=by
  unfold ZbV
  rw [show (ZbU H d s y).transpose.submatrix (Zba h).val (Zba g).val=
    ((ZbU H d s y).submatrix (Zba g).val (Zba h).val).transpose from rfl,
   Matrix.det_transpose]
 rw [hc]
 ring
lemma Zjm {H d s:ℕ} (hs:0 < s) (y γ:Zao)
  (β:State H d→ Zao) (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (hβ:Matrix.vecMul β (ZbO s)⁻¹=γ • ZiS F):
  Matrix.vecMul (Matrix.vecMul β (Zbk s y)) (ZbO s)⁻¹=
   (γ*((-1:Zao)^H)*qInt s (-(H.choose 2:ℤ))) •
    ZiS (F*ZbU H d s y):=by
 rw [Matrix.vecMul_vecMul,Zdv hs,← Matrix.vecMul_vecMul,hβ,Matrix.smul_vecMul,
  Zjl,smul_smul,mul_assoc]
section
variable [Yp:Phase]
lemma Zjn {d H:ℕ} {S:Finset (Zab d)} {e:Zab d→ ℕ}
  (p:Zab d) (hp:p ∉ S) (hc:∀ i∈ S,e i≠ 0→ within p i)
  (hb:Zgz S e H) (a:ℤ) (R:ℕ) (hr:Zae p=a+R-1):
  ZgR (insert p S) e a ((ZgQ p hp hc).mpr hb)=
   ZiQ (ZgR S e a hb) R (e p):=by
 apply ZaO
 intro j
 rw [Zja]
 change Zgt (insert p S) e (a+j.val)=
  Zgt S e (a+j.val)+if j.val < R then e p else 0
 rw [ZgO S e p hp hc]
 exact congrArg (Zgt S e (a+j.val)+·) (if_congr (by rw [hr]; omega) rfl rfl)
def Zjo {H d:ℕ} (s:ℕ) (S:Finset (Zab d)) (e:Zab d→ ℕ)
  (a w:ℤ) (P:Prop) (h:State H d):Zao:=
 if hP:P∧ Zgz S e H then
  if ZgR S e a hP.2=h then qInt s w else 0
 else 0
def Zjp {d:ℕ} {ι:Type} [Fintype ι] (s H:ℕ) (S:Finset (Zab d))
  (a:ℤ) (e:ι→ Zab d→ ℕ) (w:ι→ ℤ) (P:ι→ Prop) (h:State H d):Zao:=
 ∑ x,Zjo s S (e x) a (w x) (P x) h
lemma Zjq {H d:ℕ} {S:Finset (Zab d)} {e:Zab d→ ℕ}
  {a:ℤ} (hb:Zgz S e H) (g:State H d):
  ZgR S e a hb=g↔ ∀ j:Fin d,ZaP g j.val=Zgt S e (a+j.val):=by
 constructor
 ·rintro rfl
  exact ZgS S e a hb
 ·intro he
  apply ZaO
  intro j
  exact (he j).symm.trans (ZaQ g j)
lemma Zjr {H d s:ℕ} {ι κ:Type} [Fintype ι]
  (S:Finset (Zab d)) (e:ι→ Zab d→ ℕ) (a:ℤ) (w:ι→ ℤ) (P:ι→ Prop)
  (T:Matrix (State H d) κ Zao) (g:κ):
  Matrix.vecMul (Zjp s H S a e w P) T g=
   ∑ x,if hx:P x∧ Zgz S (e x) H then
    qInt s (w x)*T (ZgR S (e x) a hx.2) g else 0:=by
 rw [Matrix.vecMul_apply_eq_sum]
 simp_rw [Zjp,Finset.sum_mul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro x _
 by_cases hx:P x∧ Zgz S (e x) H
 ·simp only [Zjo,dif_pos hx,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 ·simp [Zjo,hx]
lemma Zjs {H d s:ℕ} {S T:Finset (Zab d)} {e f:Zab d→ ℕ}
  (a w:ℤ) (P:Prop) (h:State H d) (he:∀ b,Zgt S e b=Zgt T f b):
  Zjo s S e a w P h=Zjo s T f a w P h:=by
 have hh:Zgz S e H↔ Zgz T f H:=
  ⟨fun h=> ZgP fun b=> he b ▸ ZgA h b,
   fun h=> ZgP fun b=> (he b).symm ▸ ZgA h b⟩
 by_cases hs:P∧ Zgz S e H
 ·have ht:P∧ Zgz T f H:=⟨hs.1,hh.mp hs.2⟩
  simp only [Zjo,dif_pos hs,dif_pos ht,Zjq,he]
 ·simp [Zjo,← hh,hs]
lemma Zjt {d:ℕ} {S T:Finset (Zab d)} (hS:S ⊆ T)
  (e:Zab d→ ℕ) (he:∀ i∈ T,i ∉ S→ e i=0) (b:ℤ):
  Zgt T e b=Zgt S e b:=by
 apply le_antisymm
 ·apply Finset.sup_le
  intro C hC
  obtain ⟨hCT,hn,hr⟩:=(Zgs T b C).mp hC
  let A:=C ∩ S
  have hAC:A ⊆ C:=Finset.inter_subset_left
  have hA:A∈ Zgr S b:=(Zgs S b A).mpr
   ⟨Finset.inter_subset_right,fun i hi j hj=> hn i (hAC hi) j (hAC hj),fun i hi=> hr i (hAC hi)⟩
  rw [← Finset.sum_subset hAC (fun i hi hni=> he i (hCT hi) fun hs=> hni (Finset.mem_inter.mpr ⟨hi,hs⟩))]
  exact Finset.le_sup (f:=fun C=> ∑ i∈ C,e i) hA
 ·apply Finset.sup_le
  intro C hC
  obtain ⟨hCS,hn,hr⟩:=(Zgs S b C).mp hC
  exact Finset.le_sup (f:=fun C=> ∑ i∈ C,e i) ((Zgs T b C).mpr ⟨hCS.trans hS,hn,hr⟩)
lemma Zju {H d:ℕ} {ι:Type} [Fintype ι] (s:ℕ)
  (S:Finset (Zab d)) (e:ι→ Zab d→ ℕ) (a:ℤ) (w:ι→ ℤ) (P:ι→ Prop)
  (p:Zab d) (hp:p ∉ S) (R c:ℕ) (hr:Zae p=a+R-1)
  (hc:∀ x,P x→ e x p=c∧ ∀ i∈ S,e x i≠ 0→ within p i):
  ZiR (Zjp s H S a e w P) R c=Zjp s (H+c) (insert p S) a e w P:=by
 let v:=Zjp s H S a e w P
 let T:Matrix (State H d) (State (H+c) d) Zao:=
  fun h g=> if ZiQ h R c=g then 1 else 0
 funext g
 have hT:ZiR v R c g=Matrix.vecMul v T g:=by
  rw [Matrix.vecMul_apply_eq_sum]
  simp only [ZiR,T,mul_ite,mul_one,mul_zero]
 change ZiR v R c g=_
 rw [hT,Zjr]
 apply Finset.sum_congr rfl
 intro x _
 by_cases hx:P x
 ·obtain ⟨he,h⟩:=hc x hx
  subst c
  have hB:=ZgQ (H:=H) p hp h
  by_cases hs:Zgz S (e x) H
  ·have ht:=hB.mpr hs
   simp only [Zjo,dif_pos (And.intro hx hs),dif_pos (And.intro hx ht),T,
    Zjn p hp h hs a R hr,mul_ite,mul_one,mul_zero]
  ·have ht:=mt hB.mp hs
   simp [Zjo,hx,hs,ht]
 ·simp [Zjo,hx]
lemma Zjv {H d s:ℕ} {ι:Type} [Fintype ι]
  (S:Finset (Zab d)) (e:ι→ Zab d→ ℕ) (a:ℤ) (w:ι→ ℤ) (P:ι→ Prop)
  (h:State H d) (hh:Zjp s H S a e w P h≠ 0):
  ∃ x,P x∧ ∃ hb:Zgz S (e x) H,ZgR S (e x) a hb=h:=by
 by_contra! hn
 apply hh
 apply Finset.sum_eq_zero
 intro x _
 unfold Zjo
 split_ifs with ht he
 ·exact (hn x ht.1 ht.2 he).elim
 ·rfl
 ·rfl
lemma Zjw {H K d s:ℕ} {ι:Type} [Fintype ι]
  (hK:H≤ K) (S:Finset (Zab d)) (e:ι→ Zab d→ ℕ) (a:ℤ) (w:ι→ ℤ)
  (P:ι→ Prop) (hold:∀ i∈ S,i.1 < a) (l:ℕ)
  (hsat:∀ x,P x→ ∀ hb:Zgz S (e x) H,
   ∀ r < l,ZaP (ZgR S (e x) a hb) r=H):
  Matrix.vecMul (Zjp s H S a e w P) (Zbk s (qInt s (2*a+(2-Yp.bit.val))))=
   Zjp s H (S ∪ Zgp d a) (a+1)
    (fun x:ι × Column K d=> ZgT a (e x.1) x.2)
    (fun x=> w x.1+ZgG a x.2)
    (fun x=> P x.1∧ ∀ r:Fin (d+1),r.val < l→ (x.2 r).val=0):=by
 funext g
 rw [Zjr]
 unfold Zjp
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro x _
 dsimp only
 by_cases hx:P x∧ Zgz S (e x) H
 ·let h:=ZgR S (e x) a hx.2
  rw [dif_pos hx,ZgH hK,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let S':=S ∪ Zgp d a
  let e':=ZgT a (e x) z
  have hleg:ZgD h g z↔ ∃ hb:Zgz S' e' H,ZgR S' e' (a+1) hb=g:=by
   rw [Zha a S (e x) hx.2 hold h g (ZgS S (e x) a hx.2)]
   constructor
   ·intro ⟨hb,hg⟩
    exact ⟨hb,(Zjq hb g).mpr (fun r=> by simpa [add_right_comm] using hg r)⟩
   ·rintro ⟨hb,rfl⟩
    exact ⟨hb,fun r=> by simpa [add_right_comm] using ZgS S' e' (a+1) hb r⟩
  change qInt s (w x)*(if ZgD h g z then qInt s (ZgG a z) else 0)=_
  by_cases hz:ZgD h g z
  ·obtain ⟨hb,hg⟩:=hleg.mp hz
   have hc:=ZgK l (hsat x hx.1 hx.2) hz
   rw [if_pos hz,Zjo,dif_pos ⟨⟨hx.1,hc⟩,hb⟩,if_pos hg,Zaq]
  ·rw [if_neg hz,mul_zero,Zjo]
   split_ifs with hb hg
   ·exact (hz (hleg.mpr ⟨hb.2,hg⟩)).elim
   ·rfl
   ·rfl
 ·rw [dif_neg hx]
  symm
  apply Finset.sum_eq_zero
  intro z _
  have hE:∀ i∈ S,e x i=ZgT a (e x) z i:=fun i hi=> by
   simp [ZgT,(hold i hi).ne]
  unfold Zjo
  split_ifs with hh
  ·exact (hx ⟨hh.1.1,(ZgM S _ _ hE).mpr
    (fun C hC hn=> hh.2 C (hC.trans Finset.subset_union_left) hn)⟩).elim
  ·rfl
  ·rfl
lemma Zjx {H d s:ℕ} {ι:Type} [Fintype ι]
  (S:Finset (Zab d)) (e:ι→ Zab d→ ℕ) (a:ℤ) (w:ι→ ℤ) (P:ι→ Prop)
  (g:State H d):Zjp s H S a e w P g=
   ∑ x:{x//P x},Zjo s S (e x) a (w x) True g:=by
 have he (x:ι):Zjo s S (e x) a (w x) (P x) g=
   if P x then Zjo s S (e x) a (w x) True g else 0:=by
  by_cases hx:P x <;> simp [Zjo,hx]
 simp_rw [Zjp,he]
 rw [← Finset.sum_filter]
 exact Finset.sum_subtype _ (by simp) _
lemma Zjy {H d s:ℕ} {ι κ:Type} [Fintype ι] [Fintype κ]
  {S T:Finset (Zab d)} {e:ι→ Zab d→ ℕ} {f:κ→ Zab d→ ℕ}
  {a:ℤ} {w:ι→ ℤ} {v:κ→ ℤ} {P:ι→ Prop} {Q:κ→ Prop}
  (E:{x//P x} ≃ {y//Q y}) (hw:∀ x:{x//P x},w x=v (E x))
  (he:∀ (x:{x//P x}) b,Zgt S (e x) b=Zgt T (f (E x)) b):
  Zjp s H S a e w P=Zjp s H T a f v Q:=by
 funext g
 rw [Zjx,Zjx]
 exact Fintype.sum_equiv E _ _ fun x=> by
  rw [← hw x]
  exact Zjs a (w x) True g (he x)
abbrev Zjz (K d:ℕ):=Zgk d→ Fin (K+1)
def ZjA (d u:ℕ):Finset (Zab d):=
 (Zhf d).filter fun i=> i.1 < -(u:ℤ)
lemma ZjB {d u:ℕ} (i:Zab d):
  i∈ ZjA d u↔ -((d+2:ℕ):ℤ)≤ i.1∧ i.1 < -(u:ℤ):=by
 simp only [ZjA,Finset.mem_filter,Zhg]
 omega
lemma ZjC {d u:ℕ} (hu:u < d+2):
  ZjA d u=ZjA d (u+1) ∪ Zgp d (-(u:ℤ)-1):=by
 ext i
 simp only [ZjB,Finset.mem_union,Zgq,Nat.cast_add,Nat.cast_one]
 omega
lemma ZjD {d:ℕ} (c:Zgk d):
  (cellOf (Zgl c)).2=(c.2.val:ℤ)-2*c.1.val-Yp.bit.val:=by
 unfold Zgl cellOf Zae
 dsimp only
 omega
def ZjE {K d:ℕ} (u:ℕ) (f:Zjz K d):Prop:=
 Zhn f∧ ∀ c:Zgk d,c.1.val < u→ (f c).val=0
def negVec {K d:ℕ} (s H u:ℕ) (b:Fin (d+1)→ ℕ):State H d→ Zao:=
 Zjp s H (ZjA d u) (-(u:ℤ)) (@Zhh _ K d b)
  (fun f=> (Zho f:ℤ)) (ZjE u)
lemma ZjF {K d s:ℕ} (b:Fin (d+1)→ ℕ):
  negVec (K:=K) s K 0 b=Zgo s b:=by
 have hS:ZjA d 0=Zhf d:=by
  ext i
  simp only [ZjB,Zhg,Nat.cast_zero,neg_zero]
 funext h
 simp only [negVec,Zjp,Zgo,hS,Nat.cast_zero,neg_zero]
 apply Finset.sum_congr rfl
 intro f _
 have hc:ZjE 0 f↔ Zhn f:=by simp [ZjE]
 simp only [Zjo,← Zhl,← Zhm,hc]
 by_cases hf:Zhn f∧ Zgz (Zhf d) (Zhh b f) K
 ·rw [dif_pos hf]
  have he:∀ c:Zgk d,(cellOf (Zgl c)).2≤ 0→ (f c).val=0:=hf.1
  simp only [Zjq,zero_add,eq_true he,hf.2,true_and,Zho]
 ·rw [dif_neg hf]
  split_ifs with he
  ·exact (hf ⟨he.1,he.2.1⟩).elim
  ·rfl
def ZjG {K d:ℕ} (i:Fin (d+2)) (x:Zjz K d × Column K d):Zjz K d:=
 fun c=> if c.1=i then x.2 c.2 else x.1 c
def ZjH {K d:ℕ} (i:Fin (d+2)) (f:Zjz K d):Zjz K d:=
 fun c=> if c.1=i then 0 else f c
def ZjI {K d:ℕ} (i:Fin (d+2)):
  {x:Zjz K d × Column K d//ZjE (i.val+1) x.1∧
    ∀ r:Fin (d+1),r.val < 2*i.val+1+Yp.bit.val→ (x.2 r).val=0} ≃
  {f:Zjz K d//ZjE i.val f}:=by
 refine { toFun:=?_,invFun:=?_,left_inv:=?_,right_inv:=?_ }
 ·intro x
  refine ⟨ZjG i x.val,⟨?_,?_⟩⟩
  ·intro c hc
   rw [ZjD] at hc
   by_cases he:c.1=i
   ·rw [ZjG,if_pos he]
    exact x.2.2 c.2 (by have:=congrArg Fin.val he; omega)
   ·exact (congrArg Fin.val (if_neg he)).trans (x.2.1.1 c (by rwa [ZjD]))
  ·intro c hc
   have he:c.1≠ i:=fun h=> (Nat.ne_of_lt hc) (congrArg Fin.val h)
   rw [ZjG,if_neg he]
   exact x.2.1.2 c (by omega)
 ·intro f
  refine ⟨(ZjH i f.val,fun r=> f.val (i,r)),⟨⟨?_,?_⟩,?_⟩⟩
  ·intro c hc
   by_cases he:c.1=i <;> simp [ZjH,he,f.2.1 c hc]
  ·intro c hc
   change (ZjH i f.val c).val=0
   by_cases he:c.1=i
   ·simp [ZjH,he]
   ·rw [ZjH,if_neg he]
    exact f.2.2 c (by have hn:c.1.val≠ i.val:=fun h=> he (Fin.ext h); omega)
  ·intro r hr
   exact f.2.1 (i,r) (by rw [ZjD]; dsimp; omega)
 ·intro x
  apply Subtype.ext
  apply Prod.ext
  ·funext c
   change ZjH i (ZjG i x.val) c=x.val.1 c
   by_cases he:c.1=i
   ·simpa [ZjH,he] using (Fin.ext (x.2.1.2 c (by rw [he]; omega))).symm
   ·simp [ZjH,ZjG,he]
  ·funext r
   change ZjG i x.val (i,r)=x.val.2 r
   simp [ZjG]
 ·intro f
  apply Subtype.ext
  funext c
  obtain ⟨j,r⟩:=c
  change ZjG i (ZjH i f.val,fun r=> f.val (i,r)) (j,r)=f.val (j,r)
  by_cases he:j=i <;> simp [ZjG,ZjH,he]
lemma ZjJ {K d:ℕ} (i:Fin (d+2)) (x:Zjz K d × Column K d)
  (hx:ZjE (i.val+1) x.1) (hz:∀ r:Fin (d+1),r.val < 2*i.val+1+Yp.bit.val→ (x.2 r).val=0):
  (Zho (ZjG i x):ℤ)=(Zho x.1:ℤ)+ZgG (-(i.val:ℤ)-1) x.2:=by
 have hw (c:Zgk d):
   ((cellOf (Zgl c)).2.toNat:ℤ)*((ZjG i x c).val:ℤ)=
    ((cellOf (Zgl c)).2.toNat:ℤ)*((x.1 c).val:ℤ)+
     if c.1=i then ((c.2.val:ℤ)-2*i.val-Yp.bit.val)*(x.2 c.2).val else 0:=by
  by_cases hc:c.1=i
  ·have hf:=hx.2 c (by rw [hc]; omega)
   simp only [ZjG,hf,Nat.cast_zero,mul_zero,zero_add,ZjD,hc,if_true]
   by_cases hr:c.2.val < 2*i.val+1+Yp.bit.val
   ·simp [hz c.2 hr]
   ·rw [Int.toNat_of_nonneg (by omega)]
  ·simp [ZjG,hc]
 simp only [Zho,Nat.cast_sum,Nat.cast_mul,hw,Finset.sum_add_distrib,ZgG]
 congr 1
 rw [Fintype.sum_prod_type,Finset.sum_comm]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 apply Finset.sum_congr rfl
 intro r _
 ring
def negMid {K d:ℕ} (s H u:ℕ) (b:Fin (d+1)→ ℕ) (p:Zab d):
  State H d→ Zao:=
 Zjp s H ((ZjA d u).erase p) (-(u:ℤ)) (@Zhh _ K d b)
  (fun f=> (Zho f:ℤ)) (ZjE u)
lemma ZjK {H K d s v:ℕ} (hK:H≤ K) (hv:v < d+2)
  (b:Fin (d+1)→ ℕ) (p:Zab d) (hp:p.1=-(v:ℤ)-1) (hn:(cellOf p).2≤ 0)
  (hz:∀ c:Zgk d,c.1.val=v→ Zgl c≠ p→
   -1≤ (cellOf (Zgl c)).2→ (cellOf (Zgl c)).2≤ 0→ b c.2=0)
  (hsat:∀ f:Zjz K d,ZjE (v+1) f→
   ∀ hb:Zgz (ZjA d (v+1)) (Zhh b f) H,
   ∀ r < 2*v+1+Yp.bit.val,ZaP (ZgR _ _ (-((v+1:ℕ):ℤ)) hb) r=H):
  Matrix.vecMul (negVec (K:=K) s H (v+1) b) (Zbk s (qInt s (-(2*(v:ℤ))-Yp.bit.val)))=
   negMid (K:=K) s H v b p:=by
 let i:Fin (d+2):=⟨v,hv⟩
 let a:ℤ:=-(v:ℤ)-1
 have ha:-((v+1:ℕ):ℤ)=a:=by dsimp [a]; omega
 have hy:-(2*(v:ℤ))-Yp.bit.val=2*a+(2-Yp.bit.val):=by dsimp [a]; ring
 have hsat':∀ f:Zjz K d,ZjE (v+1) f→
   ∀ hb:Zgz (ZjA d (v+1)) (Zhh b f) H,
   ∀ r < 2*v+1+Yp.bit.val,ZaP (ZgR _ _ a hb) r=H:=ha ▸ hsat
 rw [negVec,ha,hy,Zjw hK _ _ _ _ _
  (fun j hj=> by rw [← ha]; exact ((ZjB j).mp hj).2) _ hsat',← ZjC hv]
 rw [show a+1=-(v:ℤ) by dsimp [a]; ring,negMid]
 apply Zjy (ZjI i)
 ·intro x
  exact (ZjJ i x.val x.2.1 x.2.2).symm
 ·intro x t
  let e:=ZgT a (Zhh b x.val.1) x.val.2
  change Zgt (ZjA d v) e t=
   Zgt ((ZjA d v).erase p) (Zhh b (ZjG i x.val)) t
  have he:∀ j∈ ZjA d v,j ∉ (ZjA d v).erase p→ e j=0:=by
   intro j hj hne
   have h:j=p:=by by_contra hn; exact hne (Finset.mem_erase.mpr ⟨hn,hj⟩)
   subst j
   dsimp only [e,ZgT]
   rw [if_pos hp]
   apply x.2.2
   change p.2.val < 2*v+1+Yp.bit.val
   change p.1+(p.1+(p.2.val:ℤ))+(2-Yp.bit.val)≤ 0 at hn
   omega
  rw [Zjt (Finset.erase_subset p _) e he]
  apply ZgL
  intro j hj
  have hm:=(Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
  obtain ⟨c,_,rfl⟩:=Finset.mem_map.mp hm
  have hne:Zgl c≠ p:=(Finset.mem_erase.mp hj).1
  simp only [e,ZgT,Zhi]
  by_cases hc:c.1=i
  ·have hv':c.1.val=v:=congrArg Fin.val hc
   have hc':(Zhe d c).1=a:=by change -(c.1.val:ℤ)-1=a; simp [a,hv']
   rw [if_pos hc',show (Zhe d c).2=c.2 from rfl]
   by_cases hl:0 < (cellOf (Zgl c)).2
   ·simp [Zgm,hl,ZjG,hc]
   ·have hb:(x.val.2 c.2).val=0:=x.2.2 c.2 (by
     rw [ZjD] at hl
     change c.2.val < 2*v+1+Yp.bit.val
     omega)
    by_cases hh:-1≤ (cellOf (Zgl c)).2
    ·simp [Zgm,hl,hh,hz c hv' hne hh (not_lt.mp hl),hb]
    ·simp [Zgm,hl,hh,hb]
  ·have hc':(Zhe d c).1≠ a:=by
    intro he
    apply hc
    apply Fin.ext
    change -(c.1.val:ℤ)-1=-(v:ℤ)-1 at he
    change c.1.val=v
    omega
   simp [hc',Zgm,ZjG,hc]
lemma ZjL {H K d s v R c:ℕ} (b:Fin (d+1)→ ℕ) (p:Zab d)
  (hp:p∈ ZjA d v) (hr:Zae p=-(v:ℤ)+R-1)
  (hc:∀ f:Zjz K d,ZjE v f→ Zhh b f p=c∧
   ∀ i∈ (ZjA d v).erase p,Zhh b f i≠ 0→ within p i):
  ZiR (negMid (K:=K) s H v b p) R c=negVec (K:=K) s (H+c) v b:=by
 unfold negMid negVec
 rw [Zju s _ _ _ _ _ p (Finset.notMem_erase p _) R c hr hc,Finset.insert_erase hp]
inductive Family where
 | typeA
 | typeD
 deriving DecidableEq
def rowGap (_:Family) (n:ℕ):=2*n-(1-Yp.bit.val)
def ZjM {n:ℕ} (kind:Family) (k:Fin (n+1)→ ℕ)
  (r:Fin (rowGap kind n+1)):ℕ:=
 if h:(r.val=0∨ r.val % 2=1-Yp.bit.val)∧ (r.val+(1-Yp.bit.val))/2 < n+1
 then k ⟨(r.val+(1-Yp.bit.val))/2,h.2⟩ else 0
def ZjN {n:ℕ} (kind:Family) (k:Fin (n+1)→ ℕ) (N:ℕ):ℕ:=
 Nat.card {f:Zal (rowGap kind n) N//Zan (Zaa k) (ZjM kind k) f}
def ZjO {n:ℕ} (kind:Family) (k:Fin (n+1)→ ℕ) (s:ℕ):
  State (Zaa k) (rowGap kind n)→ Zao:=Zgo s (ZjM kind k)
lemma ZjP {n:ℕ} (kind:Family) (hn:0 < rowGap kind n)
  (k:Fin (n+1)→ ℕ) (s:ℕ) (hs:0 < s):
  ZaJ s (ZjN kind k)=∑ h,ZjO kind k s h*tail s 0 h:=by
 exact Zio hs (ZjM kind k)
def ZjQ {n:ℕ} (k:Fin (n+1)→ ℕ) (u:ℕ):ℕ:=
 ∑ i∈ Finset.univ.filter (fun i:Fin (n+1)=> i.val < u),k i
def ZjR {n:ℕ} (k:Fin (n+1)→ ℕ) (u:ℕ):ℕ:=
 ∑ i∈ Finset.univ.filter (fun i:Fin (n+1)=> u≤ i.val),k i
lemma ZjS {n:ℕ} (k:Fin (n+1)→ ℕ) (u:ℕ):
  ZjQ k u+ZjR k u=Zaa k:=by
 simpa only [ZjQ,ZjR,Zaa,not_lt] using
  Finset.sum_filter_add_sum_filter_not Finset.univ (fun i:Fin (n+1)=> i.val < u) k
lemma ZjT {n:ℕ} (k:Fin (n+1)→ ℕ) (u:Fin (n+1)):
  ZjQ k (u.val+1)=ZjQ k u.val+k u:=by
 let U:=Finset.univ.filter fun i:Fin (n+1)=> i.val < u.val
 have h:Finset.univ.filter (fun i:Fin (n+1)=> i.val < u.val+1)=insert u U:=by
  ext i
  simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  rw [show i=u↔ i.val=u.val from ⟨congrArg Fin.val,Fin.ext⟩]
  omega
 rw [ZjQ,h,Finset.sum_insert (show u ∉ U by simp [U]),add_comm]
 rfl
lemma ZjU {n:ℕ} (k:Fin (n+1)→ ℕ) (u:Fin (n+1)):
  ZjR k (u.val+1)+k u=ZjR k u.val:=by
 have h:=ZjT k u
 have h₁:=ZjS k u.val
 have h₂:=ZjS k (u.val+1)
 omega
lemma ZjV {N s:ℕ} (R m:ℤ) (j:Fin N) (hj:(j.val:ℤ) < m):
  rowU s R m j=0:=by
 by_cases hR:R=-1
 ·simp [rowU,hR,Zip,ne_of_lt hj,show (j.val:ℤ)≠ m+1 by omega]
 ·simp [rowU,hR,not_le_of_gt hj]
lemma ZjW {N M s:ℕ} (R m:ℤ) (c:ℕ) (j:Fin M)
  (hj:c≤ j.val) (hN:j.val-c < N):
  rowU s R (m+c) j=rowU s R m (⟨j.val-c,hN⟩:Fin N):=by
 have hc:((j.val-c:ℕ):ℤ)=(j.val:ℤ)-c:=Int.ofNat_sub hj
 by_cases hR:R=-1
 ·have h₁:(j.val:ℤ)=m+c↔ (j.val:ℤ)-c=m:=by omega
  have h₂:(j.val:ℤ)=m+c+1↔ (j.val:ℤ)-c=m+1:=by omega
  simp only [rowU,if_pos hR,Pi.sub_apply,Pi.smul_apply,Zip,Fin.val_mk,hc,h₁,h₂]
 ·have hh:m+c≤ (j.val:ℤ)↔ m≤ (j.val:ℤ)-c:=by omega
  have he:(j.val:ℤ)-(m+c)=(j.val:ℤ)-c-m:=by ring
  simp only [rowU,if_neg hR,Fin.val_mk,hc,hh,he]
lemma ZjX {N s:ℕ} (m:ℤ) (j:Fin N):
  rowU s 0 m j=Zip m j:=by
 have h:PowerSeries.invOfUnit (1:PowerSeries Zao) 1=1:=by
  simpa using PowerSeries.invOfUnit_mul (1:PowerSeries Zao) 1 (by simp)
 simp only [rowU,Zip,if_neg (by omega:(0:ℤ)≠ -1),Int.toNat_zero,Finset.range_zero,
  Finset.prod_empty,h,PowerSeries.coeff_one]
 split_ifs <;> first | rfl | omega
lemma ZjY {H d s:ℕ} (R m:ℤ) (j:Fin (H+d))
  (hj:(j.val:ℤ) < ZiG H d R-m):ZiM H d s R m j=rowU s R m j:=by
 simp [ZiM,Pi.sub_apply,Pi.smul_apply,ZjV _ _ j hj]
lemma ZjZ {H d s:ℕ} (R m:ℤ) (c:ℕ) (j:Fin (H+c+d))
  (hj:c≤ j.val):
  ZiM (H+c) d s R (m+c) j=
   ZiM H d s R m ⟨j.val-c,by have:=j.isLt; omega⟩:=by
 have hC:ZiG (H+c) d R=ZiG H d R+2*c:=by simp only [ZiG,Nat.cast_add]; ring
 have he:2*(m+c)-ZiG (H+c) d R=2*m-ZiG H d R:=by rw [hC]; ring
 have hR:ZiG (H+c) d R-(m+c)=ZiG H d R-m+c:=by rw [hC]; ring
 simp only [ZiM,Pi.sub_apply,Pi.smul_apply,hR,
  ZjW (N:=H+d) R _ c j hj (by have:=j.isLt; omega),
  rAlpha,he]
lemma Zka {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (v:Fin H→ Zao):
  ZiS (fun i j=> v i*F i j)=(∏ i,v i) • ZiS F:=by
 have h:(fun i j=> v i*F i j)=Matrix.diagonal v*F:=by
  funext i j
  exact (Matrix.diagonal_mul v F i j).symm
 funext g
 simp only [ZiS,Pi.smul_apply,smul_eq_mul]
 rw [h,show (Matrix.diagonal v*F).submatrix id (Zba g).val=
  Matrix.diagonal v*F.submatrix id (Zba g).val by ext; simp [Matrix.diagonal_mul],
  Matrix.det_mul,Matrix.det_diagonal]
def scanR (u:ℕ):ℤ:=2*(u:ℤ)-((1-Yp.bit.val:ℕ):ℤ)
def Zkb (u i t:ℕ):ℤ:=(t:ℤ)+i+u-((1-Yp.bit.val:ℕ):ℤ)
def Zkc {H d:ℕ} (s u:ℕ) (tag:ℕ→ ℕ):Matrix (Fin H) (Fin (H+d)) Zao:=
 fun t r=> if tag t.val=0 then Zip t.val r else
  ZiM H d s (scanR u) (Zkb u (tag t.val) t.val) r
def Zkd (d u i:ℕ):ℤ:=(d.choose 2:ℤ)-(i-(1-Yp.bit.val)).choose 2-(u:ℤ)*(i-(1-Yp.bit.val):ℕ)-u.choose 2
def Zke (d s u i:ℕ):Zao:=
 (-1:Zao)^(i-(1-Yp.bit.val)+u)*qInt s (Zkd d u i)
def Zkf (H d s u:ℕ) (tag:ℕ→ ℕ):Zao:=∏ t:Fin H,Zke d s u (tag t.val)
lemma Zkg (d s v i:ℕ) (hi:0 < i):
  Zke d s (v+1) i*((-1:Zao)*qInt s ((i:ℤ)+v-((1-Yp.bit.val:ℕ):ℤ)))=Zke d s v i:=by
 have hc:((v+1).choose 2:ℤ)=(v.choose 2:ℤ)+v:=by simp [ZdJ]
 have he:Zkd d (v+1) i+((i:ℤ)+v-((1-Yp.bit.val:ℕ):ℤ))=Zkd d v i:=by
  unfold Zkd
  rw [hc,Nat.cast_add,Nat.cast_one,Int.ofNat_sub (by omega:(1-Yp.bit.val)≤ i)]
  ring
 unfold Zke
 rw [show i-(1-Yp.bit.val)+(v+1)=i-(1-Yp.bit.val)+v+1 by omega,pow_succ]
 calc
  _=(-1:Zao)^(i-(1-Yp.bit.val)+v)*(qInt s (Zkd d (v+1) i)*qInt s ((i:ℤ)+v-((1-Yp.bit.val:ℕ):ℤ))):=by ring
  _=_:=by rw [← Zaq,he]
lemma Zkh (d s v:ℕ):
  Zke d s v v=(-1:Zao)^(2*v-(1-Yp.bit.val))*
   qInt s ((d.choose 2:ℤ)-(2*v-(1-Yp.bit.val)).choose 2):=by
 have h:2*v-(1-Yp.bit.val)=v-(1-Yp.bit.val)+v:=by omega
 unfold Zke Zkd
 rw [h,ZdJ]
 push_cast
 congr 2
 ring
lemma Zki {H d s:ℕ} (hs:0 < s) (v:ℕ) (tag:ℕ→ ℕ)
  (hR:2*v+1+Yp.bit.val≤ d) (ht:∀ t < H,v+1≤ tag t∧ tag t+v≤ d):
  Zkc (H:=H) (d:=d) s (v+1) tag*ZbU H d s (qInt s (-(2*(v:ℤ))-Yp.bit.val))=
   fun t r=> qInt s (Zkb (v+1) (tag t.val) t.val-1)*Zkc s v tag t r:=by
 apply Matrix.ext
 intro t j
 obtain ⟨hl,hh⟩:=ht t.val t.isLt
 let R:=scanR (v+1)
 let m:=Zkb (v+1) (tag t.val) t.val
 have hRv:1≤ R∧ R≤ (d:ℤ):=by dsimp [R,scanR]; omega
 have hm:0 < m∧ m < 2*(H:ℤ)+d+R:=by
  dsimp [m,R,Zkb,scanR]
  have:=t.isLt
  omega
 have hY:1-R=-(2*(v:ℤ))-Yp.bit.val:=by dsimp [R,scanR]; omega
 have hRa:R-2=scanR v:=by dsimp [R,scanR]; omega
 have hma:m-1=Zkb v (tag t.val) t.val:=by dsimp [m,Zkb]; omega
 have h0:tag t.val≠ 0:=by omega
 change Matrix.vecMul (fun r=> Zkc s (v+1) tag t r) (ZbU H d s (qInt s (-(2*(v:ℤ))-Yp.bit.val))) j=_
 simp only [Zkc,if_neg h0]
 have ht':=congrFun (ZiN hs R m hRv hm) j
 rw [hY,hRa,Pi.smul_apply,smul_eq_mul,hma] at ht'
 change Matrix.vecMul (ZiM H d s R m) _ j=
  qInt s (m-1)*ZiM H d s (scanR v) (Zkb v (tag t.val) t.val) j
 rw [hma]
 exact ht'
lemma Zkj (H d s v:ℕ) (tag:ℕ→ ℕ) (ht:∀ t < H,0 < tag t):
  (Zkf H d s (v+1) tag*((-1:Zao)^H)*qInt s (-(H.choose 2:ℤ)))*
   (∏ t:Fin H,qInt s (Zkb (v+1) (tag t.val) t.val-1))=Zkf H d s v tag:=by
 let a (t:Fin H):=Zke d s (v+1) (tag t.val)
 let b (t:Fin H):=(-1:Zao)*qInt s (-(t.val:ℤ))
 let f (t:Fin H):=Zkb (v+1) (tag t.val) t.val-1
 have hb:(∏ t:Fin H,b t)=(-1:Zao)^H*qInt s (-(H.choose 2:ℤ)):=by
  dsimp [b]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
   Zde,Finset.sum_neg_distrib,← Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun i:ℕ=> i),
   Finset.sum_range_id,Nat.choose_two_right]
 calc
  _=∏ t:Fin H,(a t*b t)*qInt s (f t):=by
   simp only [Finset.prod_mul_distrib,hb,Zkf,a,f]
   ring
  _=_:=by
   apply Finset.prod_congr rfl
   intro t _
   have he:-(t.val:ℤ)+f t=(tag t.val:ℤ)+v-((1-Yp.bit.val:ℕ):ℤ):=by dsimp [f,Zkb]; push_cast; ring
   calc
    _=a t*((-1:Zao)*(qInt s (-(t.val:ℤ))*qInt s (f t))):=by dsimp [b]; ring
    _=_:=by rw [← Zaq,he]; exact Zkg d s v _ (ht t.val t.isLt)
lemma Zkk {H d s v:ℕ} {tag:ℕ→ ℕ}
  (ht:∀ t < H,v+1≤ tag t∧ tag t+v≤ d+1) (i:Fin H) (j:Fin (H+d))
  (hj:j.val < 2*v-(1-Yp.bit.val)):Zkc (H:=H) (d:=d) s v tag i j=0:=by
 obtain ⟨hl,hh⟩:=ht i.val i.isLt
 rw [Zkc,if_neg (by omega),ZjY,ZjV]
 all_goals
  simp only [Zkb,scanR,ZiG]
  have:=i.isLt
  omega
lemma Zkl {H d s v c:ℕ} (tag tag':ℕ→ ℕ)
  (ht:∀ t < H,v+1≤ tag t∧ tag t+v≤ d+1)
  (hnew:∀ t < c,tag' t=v) (hold:∀ t < H,tag' (c+t)=tag t):
  ZiT (H:=H) (d:=d) (Zkc s v tag) s (2*v-(1-Yp.bit.val)) c=Zkc s v tag':=by
 apply Matrix.ext
 intro i j
 by_cases hi:i.val < c
 ·rw [ZiT,dif_pos hi,Zkc,hnew i.val hi]
  by_cases hv:v=0
  ·simp [hv,ZjX]
  ·have hR:((2*v-(1-Yp.bit.val):ℕ):ℤ)=scanR v:=by unfold scanR; omega
   have hm:((2*v-(1-Yp.bit.val)+i.val:ℕ):ℤ)=Zkb v v i.val:=by unfold Zkb; omega
   rw [if_neg hv,← hR,← hm,ZjY]
   simp only [ZiG]
   have:=j.isLt
   omega
 ·have hi':i.val-c < H:=by have:=i.isLt; omega
  obtain ⟨hl,hh⟩:=ht _ hi'
  have he:c+(i.val-c)=i.val:=by omega
  have htag:tag' i.val=tag (i.val-c):=by simpa only [he] using hold (i.val-c) hi'
  have hn:tag (i.val-c)≠ 0:=by omega
  let m:=Zkb v (tag (i.val-c)) (i.val-c)
  have hm:Zkb v (tag (i.val-c)) i.val=m+c:=by dsimp [m,Zkb]; omega
  rw [ZiT,dif_neg hi,Zkc,htag,if_neg hn,hm]
  by_cases hj:c≤ j.val
  ·rw [dif_pos hj,ZjZ _ _ c j hj,Zkc,if_neg hn]
  ·rw [dif_neg hj]
   symm
   rw [ZjY,ZjV]
   all_goals simp only [m,scanR,Zkb,ZiG,Nat.cast_add]; have:=i.isLt; omega
lemma Zkm {S:Type*} [CommMonoid S] {H c:ℕ} (f:Fin (H+c)→ S):
  (∏ i,f i)=(∏ i:Fin c,f ⟨i.val,by have:=i.isLt; omega⟩)*
   ∏ i:Fin H,f ⟨c+i.val,by have:=i.isLt; omega⟩:=by
 let E:Fin c ⊕ Fin H ≃ Fin (H+c):=finSumFinEquiv.trans (finCongr (Nat.add_comm c H))
 rw [← Equiv.prod_comp E,Fintype.prod_sum_type]
 rfl
lemma Zkn (H d s v c:ℕ) (tag tag':ℕ→ ℕ)
  (hnew:∀ t < c,tag' t=v) (hold:∀ t < H,tag' (c+t)=tag t):
  Zkf (H+c) d s v tag'=Zkf H d s v tag*(-1:Zao)^(c*(2*v-(1-Yp.bit.val)))*
   qInt s ((c:ℤ)*((d.choose 2:ℤ)-(2*v-(1-Yp.bit.val)).choose 2)):=by
 unfold Zkf
 rw [Zkm]
 simp only [hnew _ (Fin.isLt _),hold _ (Fin.isLt _),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
 rw [Zkh,mul_pow,← pow_mul,Zat,Nat.mul_comm (2*v-(1-Yp.bit.val)) c]
 ring
lemma Zko {n:ℕ} (k:Fin (n+1)→ ℕ):Monotone (ZjQ k):=by
 intro u v huv
 apply Finset.sum_le_sum_of_subset
 intro i hi
 simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
 exact hi.trans_le huv
def Zkp {n:ℕ} (k:Fin (n+1)→ ℕ) (p:Σ i:Fin (n+1),Fin (k i)):
  Fin (Zaa k):=⟨ZjQ k p.1.val+p.2.val,by
 have h₁:=ZjT k p.1
 have h₂:=ZjS k (p.1.val+1)
 have h₃:=p.2.isLt
 omega⟩
lemma Zkq {n:ℕ} (k:Fin (n+1)→ ℕ):Function.Injective (Zkp k):=by
 rintro ⟨i,a⟩ ⟨j,b⟩ he
 have h:=congrArg Fin.val he
 change ZjQ k i.val+a.val=ZjQ k j.val+b.val at h
 have hi:i=j:=by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·have hm:=Zko k (show i.val+1≤ j.val by omega)
   rw [ZjT] at hm
   have:=a.isLt
   omega
  ·have hm:=Zko k (show j.val+1≤ i.val by omega)
   rw [ZjT] at hm
   have:=b.isLt
   omega
 subst j
 exact congrArg (Sigma.mk i) (Fin.ext (by omega))
def Zkr {n:ℕ} (k:Fin (n+1)→ ℕ):
  (Σ i:Fin (n+1),Fin (k i)) ≃ Fin (Zaa k):=
 Equiv.ofBijective (Zkp k) ((Fintype.bijective_iff_injective_and_card _).mpr
  ⟨Zkq k,by
   calc
    Fintype.card (Σ i:Fin (n+1),Fin (k i))=∑ i,k i:=by simp only [Fintype.card_sigma,Fintype.card_fin]
    _=Fintype.card (Fin (Zaa k)):=(Fintype.card_fin _).symm⟩)
def rowTag {n:ℕ} (k:Fin (n+1)→ ℕ) (p:ℕ):ℕ:=
 if hp:p < Zaa k then ((Zkr k).symm ⟨p,hp⟩).1.val else 0
lemma Zks {n:ℕ} (k:Fin (n+1)→ ℕ) (p:ℕ) (hp:p < Zaa k):
  rowTag k p≤ n∧ ZjQ k (rowTag k p)≤ p∧ p < ZjQ k (rowTag k p+1):=by
 let z:=(Zkr k).symm ⟨p,hp⟩
 have h:=congrArg Fin.val ((Zkr k).apply_symm_apply ⟨p,hp⟩)
 change ZjQ k z.1.val+z.2.val=p at h
 rw [rowTag,dif_pos hp]
 change z.1.val≤ n∧ ZjQ k z.1.val≤ p∧ p < ZjQ k (z.1.val+1)
 rw [ZjT]
 have h₁:=z.1.isLt
 have h₂:=z.2.isLt
 omega
lemma Zkt {n:ℕ} (k:Fin (n+1)→ ℕ) (i:Fin (n+1)) (p:ℕ)
  (hl:ZjQ k i.val≤ p) (hh:p < ZjQ k i.val+k i):rowTag k p=i.val:=by
 have hp:p < Zaa k:=by have:=ZjS k (i.val+1); rw [ZjT] at this; omega
 let j:Fin (k i):=⟨p-ZjQ k i.val,by omega⟩
 have he:Zkr k ⟨i,j⟩=⟨p,hp⟩:=by
  apply Fin.ext
  change ZjQ k i.val+(p-ZjQ k i.val)=p
  omega
 rw [rowTag,dif_pos hp,← he,Equiv.symm_apply_apply]
abbrev Zku {n:ℕ} (k:Fin (n+1)→ ℕ) (u t:ℕ):ℕ:=rowTag k (ZjQ k u+t)
lemma Zkv {n:ℕ} (k:Fin (n+1)→ ℕ) (u t:ℕ) (ht:t < ZjR k u):
  u≤ Zku k u t∧ Zku k u t≤ n:=by
 let p:=ZjQ k u+t
 have hp:p < Zaa k:=by dsimp [p]; have:=ZjS k u; omega
 obtain ⟨hu,_,hi⟩:=Zks k p hp
 change u≤ rowTag k p∧ rowTag k p≤ n
 refine ⟨?_,hu⟩
 by_contra! h
 have hm:=Zko k (show rowTag k p+1≤ u by omega)
 have hp':ZjQ k u≤ p:=Nat.le_add_right _ _
 exact (not_lt_of_ge (hm.trans hp')) hi
lemma Zkw {n:ℕ} (k:Fin (n+1)→ ℕ) (v:Fin (n+1)) (t:ℕ) (ht:t < k v):
  Zku k v.val t=v.val:=Zkt k v _ (by omega) (by omega)
lemma Zkx {n:ℕ} (k:Fin (n+1)→ ℕ) (v:Fin (n+1)) (t:ℕ):
  Zku k v.val (k v+t)=Zku k (v.val+1) t:=by
 simp only [Zku,ZjT,add_assoc]
def Zky {n:ℕ} (kind:Family) (s:ℕ) (k:Fin (n+1)→ ℕ):
  Matrix (Fin (Zaa k)) (Fin (Zaa k+rowGap kind n)) Zao:=
 Zkc s 0 (Zku k 0)
def Zkz {n:ℕ} (d s:ℕ) (k:Fin (n+1)→ ℕ):Zao:=
 (-1:Zao)^(∑ i:Fin (n+1),(i.val-(1-Yp.bit.val))*k i)*
  qInt s ((Zaa k:ℤ)*d.choose 2 -
   ∑ i:Fin (n+1),((i.val-(1-Yp.bit.val)).choose 2:ℤ)*k i)
def ZkA (kind:Family) (n:ℕ):Prop:=
 if kind=.typeA then 1≤ n else 2≤ n
lemma ZkB {n:ℕ} (k:Fin (n+1)→ ℕ):ZjQ k 0=0:=by simp [ZjQ]
lemma ZkC {n:ℕ} (k:Fin (n+1)→ ℕ):ZjR k 0=Zaa k:=by
 simp [ZjR,Zaa]
lemma ZkD {n d s:ℕ} (k:Fin (n+1)→ ℕ):
  Zkf (Zaa k) d s 0 (Zku k 0)=Zkz d s k:=by
 have htag (i:Fin (n+1)) (j:Fin (k i)):Zku k 0 ((Zkr k ⟨i,j⟩).val)=i.val:=by
  change rowTag k (ZjQ k 0+(ZjQ k i.val+j.val))=i.val
  rw [ZkB,zero_add]
  exact Zkt k i _ (by omega) (by have:=j.isLt; omega)
 have hp (i:Fin (n+1)):Zke d s 0 i.val^k i=
   (-1:Zao)^((i.val-(1-Yp.bit.val))*k i)*qInt s (((d.choose 2:ℤ)-(i.val-(1-Yp.bit.val)).choose 2)*k i):=by
  rw [Zke,Zkd,show (0:ℕ).choose 2=0 by decide]
  simp only [Nat.add_zero,Nat.cast_zero,zero_mul,sub_zero,mul_pow,← pow_mul,Zat]
 unfold Zkf
 rw [← Equiv.prod_comp (Zkr k),Fintype.prod_sigma]
 simp only [Function.comp_apply,htag,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hp]
 rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Zde,Zkz]
 congr 2
 simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,Zaa]
 ring
section TypeABoundary
def ZkE {n:ℕ} (i:Fin (n+1)):Zgk (rowGap .typeA n):=
 (⟨i.val,by simp [rowGap]; omega⟩,⟨2*i.val-(1-Yp.bit.val),by simp [rowGap]; omega⟩)
abbrev ZkF {n:ℕ} (i:Fin (n+1)):=Zgl (ZkE i)
lemma ZkG {n:ℕ} (i:Fin (n+1)):
  (ZkF i).1=-(i.val:ℤ)-1:=rfl
lemma ZkH {n:ℕ} (i:Fin (n+1)):
  Zae (ZkF i)=-(i.val:ℤ)+(2*i.val-(1-Yp.bit.val):ℕ)-1:=by
 change -(i.val:ℤ)-1+(2*i.val-(1-Yp.bit.val):ℕ)=_
 omega
lemma ZkI {n:ℕ}:Function.Injective (@ZkF _ n):=by
 intro i j he
 have h:=congrArg Prod.fst he
 rw [ZkG,ZkG] at h
 exact Fin.ext (by omega)
lemma ZkJ {n u:ℕ} (i:Fin (n+1)):
  ZkF i∈ ZjA (rowGap .typeA n) u↔ u≤ i.val:=by
 have hd:rowGap .typeA n=2*n-(1-Yp.bit.val):=rfl
 rw [ZjB,ZkG]
 omega
lemma ZkK {n:ℕ} (i:Fin (n+1)):
  -1≤ (cellOf (ZkF i)).2∧ (cellOf (ZkF i)).2≤ 0:=by
 simp only [cellOf,ZkG,ZkH]
 omega
lemma ZkL {n K:ℕ} (k:Fin (n+1)→ ℕ)
  (f:Zjz K (rowGap .typeA n)) (i:Fin (n+1)):
  Zhh (ZjM .typeA k) f (ZkF i)=k i:=by
 have h:=ZkK i
 change Zhh _ f (Zhe _ (ZkE i))=_
 rw [Zhi]
 unfold Zgm
 rw [if_neg (not_lt.mpr h.2),if_pos h.1]
 have hr:(ZkE i).2.val=2*i.val-(1-Yp.bit.val):=rfl
 rw [ZjM]
 split_ifs
 ·exact congrArg k (Fin.ext (by dsimp; omega))
 ·omega
lemma ZkM {n:ℕ} {i j:Fin (n+1)} (h:i≤ j):
  within (ZkF i) (ZkF j):=by
 change i.val≤ j.val at h
 simp only [within,ZkG,ZkH]
 omega
lemma ZkN {n K u:ℕ} (k:Fin (n+1)→ ℕ)
  (f:Zjz K (rowGap .typeA n)) (S:Finset (Zab (rowGap .typeA n))) (b:ℤ)
  (hs:∀ i:Fin (n+1),u≤ i.val→ ZkF i∈ S∧ b≤ Zae (ZkF i)):
  ZjR k u≤ Zgt S (Zhh (ZjM .typeA k) f) b:=by
 let E:Fin (n+1) ↪ Zab (rowGap .typeA n):=⟨ZkF,ZkI⟩
 let C:=(Finset.univ.filter fun i:Fin (n+1)=> u≤ i.val).map E
 have hm (p:Zab (rowGap .typeA n)) (hp:p∈ C):p∈ S∧ b≤ Zae p:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hp
  exact hs i (Finset.mem_filter.mp hi).2
 have hc:C∈ Zgr S b:=by
  refine (Zgs S b C).mpr ⟨fun p hp=> (hm p hp).1,?_,fun p hp=> (hm p hp).2⟩
  intro p hp q hq
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hp
  obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hq
  exact (le_total i j).imp (ZkM) (ZkM)
 have hh:=Finset.le_sup (f:=fun A=> ∑ p∈ A,Zhh (ZjM .typeA k) f p) hc
 simpa only [C,Finset.sum_map,show ∀ i,E i=ZkF i from fun _=> rfl,
  ZkL,ZjR,Zgt] using hh
abbrev ZkO {n:ℕ} (s:ℕ) (k:Fin (n+1)→ ℕ) (u:ℕ):=
 negVec (K:=Zaa k) s (ZjR k u) u (ZjM .typeA k)
abbrev aMid {n:ℕ} (s H:ℕ) (k:Fin (n+1)→ ℕ) (v:Fin (n+1)):=
 negMid (K:=Zaa k) s H v.val (ZjM .typeA k) (ZkF v)
lemma ZkP {n s:ℕ} (k:Fin (n+1)→ ℕ) (v:Fin (n+1))
  (hv:v.val < n):
  Matrix.vecMul (ZkO s k (v.val+1)) (Zbk s (qInt s (-(2*(v.val:ℤ))-Yp.bit.val)))=
   aMid s (ZjR k (v.val+1)) k v:=by
 have hd:rowGap .typeA n=2*n-(1-Yp.bit.val):=rfl
 have hk:ZjR k (v.val+1)≤ Zaa k:=by have:=ZjS k (v.val+1); omega
 apply ZjK hk (by omega) _ _ (ZkG v) (ZkK v).2
 ·intro c hc hne hl hh
  rw [ZjD] at hl hh
  have h:c.2.val≠ 2*v.val-(1-Yp.bit.val):=by
   intro he
   exact hne (congrArg Zgl (Prod.ext (Fin.ext hc) (Fin.ext he)))
  rw [ZjM,dif_neg (by omega)]
 ·intro f _ hb r hr
  rw [ZaP,dif_pos (by omega)]
  change Zgt _ _ _=_
  apply le_antisymm (ZgA hb _)
  apply ZkN k
  intro i hi
  refine ⟨(ZkJ i).mpr hi,?_⟩
  rw [ZkH]
  dsimp only
  omega
lemma ZkQ {n H s:ℕ} (k:Fin (n+1)→ ℕ) (v:Fin (n+1)):
  ZiR (aMid s H k v) (2*v.val-(1-Yp.bit.val)) (k v)=
   negVec (K:=Zaa k) s (H+k v) v.val (ZjM .typeA k):=by
 apply ZjL _ _ ((ZkJ v).mpr le_rfl) (ZkH v)
 intro f _
 refine ⟨ZkL k f v,?_⟩
 intro p hp he
 have hm:=Finset.mem_of_mem_erase hp
 have h:=((ZjB p).mp hm).2
 have hl:-1≤ (cellOf p).2:=by
  obtain ⟨c,_,rfl⟩:=Finset.mem_map.mp (Finset.mem_filter.mp hm).1
  change -1≤ (cellOf (Zgl c)).2
  by_contra hn
  rw [Zhi] at he
  simp [Zgm,hn,show ¬ 0 < (cellOf (Zgl c)).2 by omega] at he
 change -1≤ p.1+Zae p+(2-Yp.bit.val) at hl
 rw [within,ZkG,ZkH]
 unfold Zae at hl ⊢
 omega
lemma ZkR {n s:ℕ} (k:Fin (n+1)→ ℕ) (v:Fin (n+1))
  (h:State (ZjR k (v.val+1)) (rowGap .typeA n))
  (hh:aMid s (ZjR k (v.val+1)) k v h≠ 0)
  (r:Fin (rowGap .typeA n)) (hr:r.val < 2*v.val-(1-Yp.bit.val)):ZaP h r.val=ZjR k (v.val+1):=by
 unfold aMid negMid at hh
 obtain ⟨f,_,hb,rfl⟩:=Zjv _ _ _ _ _ _ hh
 rw [ZgS]
 apply le_antisymm (ZgA hb _)
 apply ZkN k
 intro i hi
 refine ⟨Finset.mem_erase.mpr ⟨fun he=> ?_,(ZkJ i).mpr (by omega)⟩,?_⟩
 ·have he':=congrArg Fin.val (ZkI he)
  omega
 ·rw [ZkH]
  omega
lemma ZkS {n s:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ)
  (g:State 0 (rowGap .typeA n)):aMid s 0 k (Fin.last n) g=1:=by
 let d:=rowGap .typeA n
 let S:=(ZjA d n).erase (ZkF (Fin.last n))
 let e:=@Zhh _ (Zaa k) d (ZjM .typeA k)
 have hd:d=2*n-(1-Yp.bit.val):=rfl
 have hb:Zgz S (e 0) 0:=by
  intro C hC _
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hne,hm⟩:=Finset.mem_erase.mp (hC hp)
  obtain ⟨c,_,rfl⟩:=Finset.mem_map.mp (Finset.mem_filter.mp hm).1
  have hc:=((ZjB _).mp hm).2
  change -(c.1.val:ℤ)-1 < -(n:ℤ) at hc
  have hl:(cellOf (Zgl c)).2 < -1:=by
   rw [ZjD]
   have hr:=c.2.isLt
   by_contra hh
   apply hne
   apply congrArg Zgl
   exact Prod.ext (Fin.ext (show c.1.val=n by omega)) (Fin.ext (show c.2.val=2*n-(1-Yp.bit.val) by omega))
  unfold e
  rw [Zhi]
  simp [Zgm,not_le.mpr hl]
 change Zjp s 0 S (-(n:ℤ)) e _ (ZjE n) g=_
 rw [Zjp,Finset.sum_eq_single 0]
 ·have hz:ZjE n (0:Zjz (Zaa k) d):=by simp [ZjE,Zhn]
  have he:ZgR S (e 0) (-(n:ℤ)) hb=g:=ZaO fun i=> by
   have h:=(g.val i).isLt
   have h':=((ZgR S (e 0) (-(n:ℤ)) hb).val i).isLt
   omega
  unfold Zjo
  rw [dif_pos ⟨hz,hb⟩,if_pos he]
  simp [Zho,Zap]
 ·intro f _ hf
  apply dif_neg
  intro h
  apply hf
  funext c
  apply Fin.ext
  change (f c).val=0
  by_cases hc:c.1.val < n
  ·exact h.1.2 c hc
  ·apply h.1.1
   rw [ZjD]
   have:=c.2.isLt
   omega
 ·simp
lemma ZkT {n s:ℕ} (hn:1≤ n) (hs:0 < s) (k:Fin (n+1)→ ℕ)
  (tag:ℕ→ ℕ):
  Matrix.vecMul (aMid s 0 k (Fin.last n)) (ZbO s)⁻¹=
   Zkf 0 (rowGap .typeA n) s n tag • ZiS (Zkc s n tag):=by
 let F:=Zkc (H:=0) (d:=rowGap .typeA n) s n tag
 have h:aMid s 0 k (Fin.last n)=Matrix.vecMul (ZiS F) (ZbO s):=by
  funext g
  rw [ZkS hn,ZiZ]
  simp [Zap]
 rw [h,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ (Zdu hs),Matrix.vecMul_one]
 simp [Zkf,F]
def ZkU {n:ℕ} (s:ℕ) (k:Fin (n+1)→ ℕ) (u:ℕ):Prop:=
 Matrix.vecMul (ZkO s k u) (ZbO s)⁻¹=
  Zkf (ZjR k u) (rowGap .typeA n) s u (Zku k u) • ZiS (Zkc s u (Zku k u))
lemma ZkV {n s:ℕ} (hn:1≤ n) (hs:0 < s) (k:Fin (n+1)→ ℕ)
  (v:Fin (n+1)) (ih:v.val < n→ ZkU s k (v.val+1)):
  ZkU s k v.val:=by
 let H:=ZjR k (v.val+1)
 let d:=rowGap .typeA n
 let c:=k v
 let tag:=Zku k (v.val+1)
 let tag':=Zku k v.val
 have hd:d=2*n-(1-Yp.bit.val):=rfl
 have ht (t:ℕ) (hh:t < H):v.val+1≤ tag t∧ tag t+v.val≤ d:=by
  obtain ⟨h₁,h₂⟩:=Zkv k (v.val+1) t hh
  exact ⟨h₁,by dsimp [tag]; omega⟩
 have h:Matrix.vecMul (aMid s H k v) (ZbO s)⁻¹=
   Zkf H d s v.val tag • ZiS (Zkc s v.val tag):=by
  by_cases hv:v.val < n
  ·have hb:=Zjm hs (qInt s (-(2*(v.val:ℤ))-Yp.bit.val))
    (Zkf H d s (v.val+1) tag) (ZkO s k (v.val+1)) (Zkc s (v.val+1) tag) (ih hv)
   rw [ZkP k v hv,Zki hs v.val tag (by omega) ht,Zka,
    smul_smul,Zkj H d s v.val tag (fun t hh=> by have:=(ht t hh).1; omega)] at hb
   exact hb
  ·have hH:H=0:=by
    by_contra! h
    obtain ⟨h₁,h₂⟩:=Zkv k (v.val+1) 0 (Nat.pos_of_ne_zero h)
    omega
   rw [hH,show v=Fin.last n from Fin.ext (by simp; omega)]
   exact ZkT hn hs k tag
 have ht' (t:ℕ) (hh:t < H):v.val+1≤ tag t∧ tag t+v.val≤ d+1:=
  ⟨(ht t hh).1,(ht t hh).2.trans (Nat.le_succ _)⟩
 have hnew:∀ t < c,tag' t=v.val:=Zkw k v
 have hold:∀ t < H,tag' (c+t)=tag t:=fun t _=> Zkx k v t
 have hi:=Zjk hs (2*v.val-(1-Yp.bit.val)) c (show 2*v.val-(1-Yp.bit.val)≤ d by omega)
  (aMid s H k v) (Zkc s v.val tag) (Zkf H d s v.val tag)
  (ZkR k v) (Zkk ht') h
 rw [ZkQ k v,← Zkn H d s v.val c tag tag' hnew hold,
  Zkl tag tag' ht' hnew hold] at hi
 have hL:H+c=ZjR k v.val:=ZjU k v
 rw [hL] at hi
 exact hi
lemma ZkW {n s:ℕ} (hn:1≤ n) (hs:0 < s) (k:Fin (n+1)→ ℕ):
  Matrix.vecMul (ZjO .typeA k s) (ZbO s)⁻¹=
   Zkz (rowGap .typeA n) s k • ZiS (Zky .typeA s k):=by
 have h (u:ℕ) (hu:u≤ n):ZkU s k u:=by
  induction hu using Nat.decreasingInduction with
  | self=> exact ZkV hn hs k (Fin.last n) (fun h=> (lt_irrefl n h).elim)
  | of_succ u hu ih=> exact ZkV hn hs k ⟨u,by omega⟩ (fun _=> ih)
 have h₀:=h 0 (Nat.zero_le _)
 unfold ZkU ZkO at h₀
 rw [ZkC,ZjF,ZkD] at h₀
 exact h₀
end TypeABoundary
set_option maxHeartbeats 400000 in
lemma ZkX {n:ℕ} (kind:Family) (k:Fin (n+1)→ ℕ)
  (hd:0 < rowGap kind n)
  (hframe:let s:=scale (rowGap kind n)
   Matrix.vecMul (ZjO kind k s) (ZbO s)⁻¹=
    Zkz (rowGap kind n) s k • ZiS (Zky kind s k)):
  let d:=rowGap kind n
  let s:=scale d
  ZaJ s (ZjN kind k)=
   Zkz d s k*ZeN d s (2*0+(2-Yp.bit.val))*
    (stack (Zky kind s k) (Zea (Zaa k) d s (2*0+(2-Yp.bit.val)) hd (by
     unfold s scale
     omega) (by omega))).det:=by
 dsimp only at hframe ⊢
 let d:=rowGap kind n
 let s:=scale d
 have hs:0 < s:=by unfold s scale; omega
 let F:=Zky kind s k
 let M:=Zea (Zaa k) d s (2*0+(2-Yp.bit.val)) hd hs (by omega)
 let β:=ZjO kind k s
 let γ:=Zkz d s k
 let δ:=ZeN d s (2*0+(2-Yp.bit.val))
 change ZaJ s (ZjN kind k)=γ*δ*(stack F M).det
 rw [ZjP kind hd k s hs]
 change dotProduct β (tail s 0)=_
 rw [Zgj hd hs,Matrix.dotProduct_mulVec,hframe]
 change dotProduct (γ • ZiS F) (δ • Zfe M)=_
 rw [smul_dotProduct,dotProduct_smul]
 change γ*(δ*(∑ h,(F.submatrix id (Zba h).val).det*Zfe M h))=_
 rw [← Zfg F M,mul_assoc]
def ZkY {n:ℕ} (k:Fin (n+1)→ ℕ) (i:Fin n):ℕ:=
 (∑ j:Fin (n+1),if i.val < j.val then k j else 0)+(n-i.val)
def ZkZ {n:ℕ} (kind:Family) (k:Fin (n+1)→ ℕ) (i:Fin n):ℚ:=
 (ZkY k i:ℚ)-if kind=.typeD then 1/2 else 0
def Zla {n:ℕ} {S:Type} [CommMonoid S] (f:Fin n→ Fin n→ S):S:=
 ∏ i:Fin n,∏ j∈ Finset.univ.filter (i < ·),f i j
lemma Zlb (r:ℤ):0≤ r*(r-1)/2:=by
 apply Int.ediv_nonneg _ (by decide)
 by_cases h:r≤ 0
 ·exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
 ·exact mul_nonneg (by omega) (by omega)
def Zlc (d:ℕ) {n:ℕ} (j:Fin n) (r:ℤ):ℤ:=
 (d:ℤ)*r+j.val+1-n
section TypeAGauss
abbrev Zld (ι:Type*):=HahnSeries.SummableFamily ℤ ℚ ι
lemma Zle (A B z:ℤ) (hA:1≤ A):
  |z| - (|B|+1)^2≤ A*z^2+B*z:=by
 have h:=neg_abs_le (B*z)
 rw [abs_mul] at h
 have h₁:=mul_nonneg (abs_nonneg z) (show 0≤ |B|+1 by positivity)
 have h₂:=sq_nonneg (|z| - (|B|+1))
 have h₃:=sq_abs z
 have h₄:=mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg z)
 nlinarith only [h,h₁,h₂,h₃,h₄]
def Zlf {ι:Type*} (A B:ℤ) (hA:1≤ A) (p:ι ↪ ℤ):Zld ι:=by
 let f (i:ι):=qInt 1 (A*(p i)^2+B*p i)
 let C:=(|B|+1)^2
 have hl {i:ι} {z:ℤ} (hz:(f i).coeff z≠ 0):|p i| - C≤ z:=by
  have h:=HahnSeries.orderTop_le_of_coeff_ne_zero hz
  change (qInt 1 (A*(p i)^2+B*p i)).orderTop≤ z at h
  rw [Zar,Nat.cast_one,one_mul] at h
  exact (Zle A B (p i) hA).trans (WithTop.coe_le_coe.mp h)
 refine ⟨f,(BddBelow.isWF ⟨-C,?_⟩).isPWO,?_⟩
 ·intro z hz
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
  simpa only [zero_sub] using (sub_le_sub_right (abs_nonneg (p i)) C).trans (hl hi)
 ·intro z
  refine ((Set.finite_Icc (-(z+C)) (z+C)).preimage p.injective.injOn).subset ?_
  intro i hi
  exact abs_le.mp (by have h:=hl hi; omega)
lemma Zlg (c:Zao) (F:HahnSeries.SummableFamily ℤ ℚ ℕ) (l:ℕ):(c • F) l=c*F l:=
 HahnSeries.of_symm_smul_of_eq_mul
end TypeAGauss
section TypeAReduction
lemma Zlh {H d:ℕ} (F:Matrix (Fin H) (Fin (H+d)) Zao)
  (G:Matrix (Fin d) (Fin (H+d)) Zao) (i j:Fin (H+d)):
  stack F G i j=if h:i.val < H then F ⟨i,h⟩ j else G ⟨i-H,by omega⟩ j:=by
 induction i using Fin.addCases with
 | left i=> simp [stack,finSumFinEquiv_symm_apply_castAdd,i.isLt]
 | right i=> simp [stack,finSumFinEquiv_symm_apply_natAdd]
def Zli (s:ℕ) (d M σ τ:ℤ):Zao:=
 (if τ=σ then 1 else 0) -
  qInt s (d*(M-τ))*(if τ=2*M-σ then 1 else 0)
def foldA (s:ℕ) (d M:ℤ) (f:ℤ→ Zao) (τ:ℤ):Zao:=
 if τ < M then f τ else f τ+qInt s (d*(M-τ))*f (2*M-τ)
lemma Zlj {m:ℕ} (s:ℕ) (d:ℤ) (M:ℕ) (hl:M < m) (hm:m≤ 2*M+1)
  (B:Fin m→ ℤ→ Zao):
  (Matrix.of fun i (j:Fin m)=> foldA s d M (B i) j.val).det=
   2*(Matrix.of fun i (j:Fin m)=> B i j.val).det:=by
 let p:Fin m→ Fin m:=fun j=>
  if h:j.val < M then j else ⟨2*M-j.val,by omega⟩
 let c:Fin m→ Zao:=fun j=>
  if j.val < M then 0 else qInt s (d*((M:ℤ)-j.val))
 let C:Matrix (Fin m) (Fin m) Zao:=
  1+Matrix.of fun i j=> if i=p j then c j else 0
 have hp (j:Fin m):p j≤ j:=by
  simp only [p,Fin.le_def]
  split_ifs
  ·exact le_rfl
  ·change 2*M-j.val≤ j.val
   omega
 have h:C.IsUpperTriangular:=by
  intro i j hji
  change j < i at hji
  simp [C,hji.ne',((hp j).trans_lt hji).ne']
 have diag (i:Fin m):C i i=if i=⟨M,hl⟩ then 2 else 1:=by
  by_cases hi:i.val < M
  ·simp [C,c,hi,Fin.ext_iff,hi.ne]
  by_cases he:i.val=M
  ·simp [C,c,p,Fin.ext_iff,he,Zap,show 2*M-M=M by omega,one_add_one_eq_two]
  have hh:i≠ p i:=by
   intro hh
   have hval:=congrArg Fin.val hh
   simp only [p,dif_neg hi] at hval
   omega
  simp [C,hh,show i≠ ⟨M,hl⟩ from fun h=> he (congrArg Fin.val h)]
 let A:=Matrix.of fun i (j:Fin m)=> B i j.val
 have eq:(Matrix.of fun i (j:Fin m)=> foldA s d M (B i) j.val)=A*C:=by
  unfold C
  rw [Matrix.mul_add,Matrix.mul_one]
  ext i j:1
  by_cases hj:j.val < M
  ·simp [foldA,c,hj,A,Matrix.mul_apply]
  ·have he:((p j).val:ℤ)=2*M-(j.val:ℤ):=by simp only [p,dif_neg hj]; omega
   simp [foldA,c,hj,A,Matrix.mul_apply,mul_ite,he,mul_comm]
 rw [eq,Matrix.det_mul,Matrix.det_of_isUpperTriangular h,mul_comm]
 simp [diag,A]
lemma Zlk (s:ℕ) (d M σ τ:ℤ) (hσ:σ < M) (a:Zao):
  foldA s d M (fun t=> a*Zli s d M σ t) τ=if τ=σ then a else 0:=by
 unfold foldA
 split
 ·simp [Zli,show τ≠ 2*M-σ by omega,mul_ite]
 ·have e:2*M-τ=σ↔ τ=2*M-σ:=by omega
  simp only [Zli,if_neg (by omega:τ≠ σ),if_neg (by omega:2*M-τ≠ 2*M-σ),e,mul_zero,sub_zero]
  ring
def Zll {n:ℕ} (k:Fin (n+1)→ ℕ) (m:ℕ):State (Zaa k) m:=
 ⟨fun j=> ⟨ZjR k (j.val+1),by have:=ZjS k (j.val+1); omega⟩,
  fun i j hij=> by
   change ZjR k (j.val+1)≤ ZjR k (i.val+1)
   have:=Zko k (show i.val+1≤ j.val+1 by omega)
   have:=ZjS k (i.val+1)
   have:=ZjS k (j.val+1)
   omega⟩
lemma Zlm {n m:ℕ} (k:Fin (n+1)→ ℕ) (hm:n≤ m)
  (i:Fin (Zaa k)):ZaU (Zll k m) i.rev=rowTag k i.val:=by
 obtain ⟨h,hl,hr⟩:=Zks k i.val i.isLt
 apply ZaY (ZaV _ _) (h.trans hm)
 intro j
 rw [ZaZ,Fin.val_rev]
 change Zaa k-(i.val+1) < ZjR k (j.val+1)↔ _
 have:=ZjS k (j.val+1)
 constructor
 ·intro hj
  by_contra! he
  have:=Zko k (show rowTag k i.val+1≤ j.val+1 by omega)
  omega
 ·intro hj
  have:=Zko k (show j.val+1≤ rowTag k i.val from hj)
  omega
def dOmit {n:ℕ} (k:Fin (n+1)→ ℕ) (j:ℕ):=j+ZjQ k (j+1)
lemma Zln {n:ℕ} (k:Fin (n+1)→ ℕ) (j:Fin n):
  dOmit k j.val+ZkY k j=Zaa k+n:=by
 have h:=ZjS k (j.val+1)
 unfold ZjR at h
 rw [Finset.sum_filter] at h
 unfold dOmit ZkY
 simp only [Nat.succ_le_iff] at h
 omega
lemma Zlo {n:ℕ} (k:Fin (n+1)→ ℕ) (j:ℕ) (hj:n≤ j):
  dOmit k j=Zaa k+j:=by
 have h:ZjQ k (j+1)=Zaa k:=by
  unfold ZjQ Zaa
  rw [Finset.filter_true_of_mem (fun i _=> by omega)]
 rw [dOmit,h,add_comm]
lemma Zlp {H d:ℕ} (P:Matrix (Fin H) (Fin H) Zao)
  (F:Matrix (Fin H) (Fin (H+d)) Zao) (G:Matrix (Fin d) (Fin (H+d)) Zao):
  (stack (P*F) G).det=P.det*(stack F G).det:=by
 rw [Zfg,Zfg,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [show (P*F).submatrix id (Zba i).val=
  P*F.submatrix id (Zba i).val by rfl,Matrix.det_mul,mul_assoc]
lemma Zlq {n m:ℕ} (k:Fin (n+1)→ ℕ) (hm:n≤ m)
  (a:ℕ→ Zao) (B:Fin m→ ℕ→ Zao):
  (stack (fun i j=> if j.val=rowTag k i.val+i.val then a i.val else 0)
   (fun i j=> B i j.val) (H:=Zaa k)).det=
   (∏ i:Fin (Zaa k),a i.val)*
    ((-1)^(∑ i:Fin (Zaa k),rowTag k i.val)*
     (Matrix.of fun i j:Fin m=> B i (dOmit k j.val)).det):=by
 let h:=Zll k m
 have hs:Zfd h=(-1)^(∑ i:Fin (Zaa k),rowTag k i.val):=by
  rw [Zfd,← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply,h,Zlm k hm]
 have hc (j:Fin m):(Zbg (Zba h) j).val=dOmit k j.val:=by
  rw [ZiP]
  change j.val+(Zaa k-ZjR k (j.val+1))=j.val+ZjQ k (j.val+1)
  have:=ZjS k (j.val+1)
  omega
 let F:Matrix (Fin (Zaa k)) (Fin (Zaa k+m)) Zao:=
  fun i j=> if j.val=rowTag k i.val+i.val then a i.val else 0
 let P:=Matrix.diagonal (fun i:Fin (Zaa k)=> a i.val)
 have he:F=P*ZeR (Zba h).val:=by
  apply Matrix.ext
  intro i j
  simp [P,Matrix.diagonal_mul,F,ZeR,h,Zba,Fin.ext_iff,Zlm k hm,mul_ite,eq_comm]
 let G:Matrix (Fin m) (Fin (Zaa k+m)) Zao:=fun i j=> B i j.val
 change (stack F G).det=_
 rw [he,Zlp,Zff,Zfe,hs]
 simp only [P,Matrix.det_diagonal]
 congr 3
 ext i j:1
 exact congrArg (B i) (hc j)
def dPivot {n:ℕ} (k:Fin (n+1)→ ℕ) (i:ℕ):ℤ:=(rowTag k i:ℤ)+i
lemma Zlr {n:ℕ} (k:Fin (n+1)→ ℕ):
  (∑ i:Fin (Zaa k),rowTag k i.val)=∑ i:Fin (n+1),i.val*k i:=by
 have ht (i:Fin (n+1)) (j:Fin (k i)):rowTag k (Zkr k ⟨i,j⟩).val=i.val:=by
  change rowTag k (ZjQ k i.val+j.val)=i.val
  exact Zkt k i _ (by omega) (by have:=j.isLt; omega)
 rw [← Equiv.sum_comp (Zkr k),Fintype.sum_sigma]
 simp [ht,mul_comm]
end TypeAReduction
section TypeATop
lemma Zls (f:Zld ℤ) (g h:Zld ℕ)
  (hg:∀ l:ℕ,f l=g l) (hh:∀ l:ℕ,f (Int.negSucc l)=h l):
  f.hsum=g.hsum+h.hsum:=by
 let p:ℕ ↪ ℤ:=⟨Int.ofNat,Int.ofNat_injective⟩
 let q:ℕ ↪ ℤ:=⟨Int.negSucc,fun _ _ he=> Int.negSucc.inj he⟩
 have he:f=g.embDomain p+h.embDomain q:=by
  apply HahnSeries.SummableFamily.ext
  intro r
  rw [HahnSeries.SummableFamily.add_apply]
  cases r with
  | ofNat l=>
   change f l=g.embDomain p (p l)+h.embDomain q (p l)
   rw [HahnSeries.SummableFamily.embDomain_image,
    HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ (by rintro ⟨_,h⟩; cases h),add_zero,hg]
  | negSucc l=>
   change f (Int.negSucc l)=g.embDomain p (q l)+h.embDomain q (q l)
   rw [HahnSeries.SummableFamily.embDomain_image,
    HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ (by rintro ⟨_,h⟩; cases h),zero_add,hh]
 rw [he,HahnSeries.SummableFamily.hsum_add,HahnSeries.SummableFamily.hsum_embDomain,
  HahnSeries.SummableFamily.hsum_embDomain]
end TypeATop
section TypeABottom
open Polynomial
def aLead (j:ℕ):Zao:=if j=0 then 2 else 1
def aPoly (s:ℕ):ℕ→ Polynomial Zao
 | 0=> 1
 | 1=> X
 | j+2=> X*aPoly s (j+1)-C (qInt s 1*aLead j)*aPoly s j
lemma Zlt (s j:ℕ):(aPoly s j).Monic∧ (aPoly s j).natDegree=j:=by
 induction j using Nat.twoStepInduction with
 | zero=> simp [aPoly]
 | one=> simp [aPoly]
 | more j h g=>
  rw [aPoly]
  have hm:=monic_X.mul g.1
  have he:(X*aPoly s (j+1)).natDegree=j+2:=by
   rw [natDegree_mul monic_X.ne_zero g.1.ne_zero,natDegree_X,g.2]
   omega
  have hl:(C (qInt s 1*aLead j)*aPoly s j).natDegree < (X*aPoly s (j+1)).natDegree:=
   (natDegree_C_mul_le _ _).trans_lt (by rw [he,h.2]; omega)
  exact ⟨hm.sub_of_left (degree_lt_degree hl),(natDegree_sub_eq_left_of_natDegree_lt hl).trans he⟩
lemma Zlu (s j:ℕ) (x y:Zao) (h:x*y=qInt s 1):
  aLead j*(aPoly s j).eval (x+y)=x^j+y^j:=by
 induction j using Nat.twoStepInduction with
 | zero=> simp [aPoly,aLead,one_add_one_eq_two]
 | one=> simp [aPoly,aLead]
 | more j f g=>
  have hl (k:ℕ):aLead (k+1)=1:=if_neg (by omega)
  rw [hl,one_mul] at g
  rw [hl,one_mul,aPoly,eval_sub,eval_mul,eval_mul,eval_X,eval_C,g,mul_assoc (qInt s 1),
   f,← h]
  ring
def aV (s n:ℕ):=ZeF (fun i:Fin n=> point s 1 i.val)
end TypeABottom
section TypeAFactors
def dPack (s a m:ℕ):=∏ i∈ Finset.range m,ZbX s 1 (a+1+2*i)
def dUnit (s a i:ℕ):=
 ZbX s (1+i) a*(1-qInt s (a+1+2*(i:ℤ)))
lemma Zlv (s a m:ℕ):
  (∏ i:Fin m,dUnit s a i.val)*ZeF (fun i:Fin m=> point s (a+1) i.val)=
  qInt s (∑ i:Fin m,-(i.val:ℤ)*i.val)*dPack s a m:=by
 induction m with
 | zero=> simp [ZeF,dPack,Zap]
 | succ m ih=>
  have he:dUnit s a m*(ZbX s 1 m*ZbX s (a+1+m:ℕ) m)=
    ZbX s 1 (a+1+2*m):=by
   rw [show a+1+2*m=m+a+m+1 by omega,ZbY,Zca,
    Zca,dUnit,show (1:ℤ)+(m+a:ℕ)=(a+1+m:ℕ) by omega,
    show (1:ℤ)+(m+a+m:ℕ)=a+1+2*(m:ℤ) by omega]
   ring
  rw [Fin.prod_univ_castSucc,ZeH,Fin.sum_univ_castSucc,Zaq]
  simp only [Fin.val_castSucc,Fin.val_last,ZeQ]
  rw [show dPack s a (m+1)=dPack s a m*ZbX s 1 (a+1+2*m) from Finset.prod_range_succ _ _,
   ← he]
  rw [mul_mul_mul_comm,ih]
  ring
lemma Zlw {R:Type*} [CommMonoid R] (f:ℕ→ R) (m:ℕ):
  (∏ j∈ Finset.range (2*m),f j)=∏ i∈ Finset.range m,(f (2*i)*f (2*i+1)):=by
 induction m with
 | zero=> simp
 | succ m ih=>
  rw [Nat.mul_succ,Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ,ih,mul_assoc]
lemma Zlx {s:ℕ} (hs:0 < s) (m:ℕ):
  ZbX s 1 m*ZaC s (1+m) 1=ZaC s 1 1:=by
 induction m with
 | zero=> simp [ZbX]
 | succ m ih=>
  rw [ZbY,mul_assoc,← ih]
  congr 1
  rw [ZaG (a:=1+m) hs (by decide)]
  simp [add_assoc]
end TypeAFactors
section TypeAFinish
def aSq (m:ℕ):ℤ:=∑ i:Fin m,-(i.val:ℤ)*i.val
lemma Zly (m:ℕ):6*aSq m=-(m:ℤ)*(m-1)*(2*m-1):=by
 induction m with
 | zero=> simp [aSq]
 | succ m ih=>
  unfold aSq at*
  rw [Fin.sum_univ_castSucc,mul_add,Fin.val_last]
  simp only [Fin.val_castSucc,ih]
  push_cast
  ring
lemma Zlz {n:ℕ} (k:Fin (n+1)→ ℕ):
  (∑ i:Fin n,(ZkY k i:ℤ)*i.val)+(∑ i:Fin n,-(n:ℤ)*i.val)=
   (∑ j:Fin (n+1),(j.val.choose 2:ℤ)*k j)+aSq n:=by
 have h (j:Fin (n+1)):(∑ i:Fin n,if i.val < j.val then i.val else 0)=j.val.choose 2:=by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=> if i < j.val then i else 0),← Finset.sum_filter]
  have hr:(Finset.range n).filter (fun i=> i < j.val)=Finset.range j.val:=by
   ext i
   simp only [Finset.mem_filter,Finset.mem_range]
   omega
  rw [hr,Finset.sum_range_id,Nat.choose_two_right]
 have he (i:Fin n):(ZkY k i:ℤ)*i.val+-(n:ℤ)*i.val=
   (∑ j:Fin (n+1),((if i.val < j.val then i.val else 0:ℕ):ℤ)*k j)+-(i.val:ℤ)*i.val:=by
  simp only [ZkY,Nat.cast_add,Nat.cast_sub i.isLt.le,add_mul,Nat.cast_sum,Finset.sum_mul]
  have hx (j:Fin (n+1)):
    ((if i.val < j.val then k j else 0:ℕ):ℤ)*i.val=
    ((if i.val < j.val then i.val else 0:ℕ):ℤ)*k j:=by split <;> simp [mul_comm]
  simp_rw [hx]
  ring
 rw [← Finset.sum_add_distrib]
 simp_rw [he]
 rw [Finset.sum_add_distrib,Finset.sum_comm]
 simp only [← Finset.sum_mul,← Nat.cast_sum,h,aSq]
end TypeAFinish
section TypeACoefficients
open PowerSeries (coeff expand X invOfUnit)
def ZlA (d:ℕ):=Ideal.Quotient.mk (Ideal.span {(X:PowerSeries ℚ)^(d+1)})
lemma ZlB {d:ℕ} {f g:PowerSeries ℚ}:
  ZlA d f=ZlA d g↔ ∀ i≤ d,coeff i f=coeff i g:=by
 simp only [ZlA,Ideal.Quotient.eq,Ideal.mem_span_singleton,
  PowerSeries.X_pow_dvd_iff,Nat.lt_succ_iff,map_sub,sub_eq_zero]
end TypeACoefficients
abbrev ZlC (n:ℕ):=AddMonoidAlgebra ℚ (Fin n→ ℤ)
instance laurentCoeff_isDomain (n:ℕ):IsDomain (ZlC n):=by
 unfold ZlC
 infer_instance
def ZlD {n:ℕ} (e:Fin n→ ℤ):ZlC n:=AddMonoidAlgebra.single e 1
lemma ZlE (n:ℕ):ZlD (0:Fin n→ ℤ)=1:=rfl
lemma ZlF {n:ℕ} (e f:Fin n→ ℤ):
  ZlD (e+f)=ZlD e*ZlD f:=by
 simp [ZlD]
def ZlG {n:ℕ} (i:Fin n) (v:Fin n→ ℤ):(Fin n→ ℤ)→+(Fin n→ ℤ) where
 toFun e:=e-e i • v
 map_zero':=by simp
 map_add' e f:=by
  funext j
  simp [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]
  ring
def ZlH {n:ℕ} (i:Fin n) (v:Fin n→ ℤ):ZlC n→ₐ[ℚ] ZlC n:=
 AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (ZlG i v)
lemma ZlI {n:ℕ} (i:Fin n) (v e:Fin n→ ℤ) (c:ℚ):
  ZlH i v (AddMonoidAlgebra.single e c)=
   AddMonoidAlgebra.single (ZlG i v e) c:=by
 simp [ZlH,AddMonoidAlgebra.mapDomainAlgHom_apply]
lemma ZlJ {n:ℕ} (v:Fin n→ ℤ) (m:ℤ):
  ZlD v-1∣ ZlD (m • v)-1:=by
 have step (a b:Fin n→ ℤ) (ha:ZlD v-1∣ ZlD a-1)
   (hb:ZlD v-1∣ ZlD b-1):
   ZlD v-1∣ ZlD (a+b)-1:=by
  rw [ZlF,show ZlD a*ZlD b-1=
    (ZlD a-1)*ZlD b+(ZlD b-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) hb
 have hneg:ZlD v-1∣ ZlD (-v)-1:=by
  refine ⟨-ZlD (-v),?_⟩
  have hprod:ZlD v*ZlD (-v)=1:=by
   rw [← ZlF,add_neg_cancel,ZlE]
  rw [mul_neg,sub_mul,hprod,one_mul,neg_sub]
 induction m using Int.induction_on with
 | zero=> simp [ZlE]
 | succ i ih=>
  simp only [add_zsmul,one_zsmul]
  exact step _ _ ih dvd_rfl
 | pred i ih=>
  rw [show (-(i:ℤ)-1) • v=(-(i:ℤ)) • v+-v by rw [sub_zsmul,one_zsmul]]
  exact step _ _ ih hneg
lemma ZlK {n:ℕ} (i:Fin n) (v:Fin n→ ℤ)
  (f:ZlC n) (hf:ZlH i v f=0):1-ZlD v∣ f:=by
 suffices h:ZlD v-1∣ f-ZlH i v f from by
  rw [hf,sub_zero] at h
  simpa only [neg_sub] using h.neg_left
 clear hf
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=> simp
 | add f g hf hg=>
  rw [map_add,add_sub_add_comm]
  exact dvd_add hf hg
 | single e c=>
  rw [ZlI]
  have he:ZlG i v e+e i • v=e:=sub_add_cancel _ _
  rw [← show AddMonoidAlgebra.single (ZlG i v e) c*(ZlD (e i • v)-1)=
    AddMonoidAlgebra.single e c-AddMonoidAlgebra.single (ZlG i v e) c by
   rw [mul_sub,mul_one,ZlD,AddMonoidAlgebra.single_mul_single,he,mul_one]]
  exact dvd_mul_of_dvd_right (ZlJ v (e i)) _
lemma ZlL (n:ℕ):
  Function.Injective (@ZlD n):=AddMonoidAlgebra.of_injective
lemma ZlM {n:ℕ} (i:Fin n) (v w:Fin n→ ℤ)
  (h:ZlG i v w≠ 0):ZlH i v (1-ZlD w)≠ 0:=by
 rw [map_sub,map_one,ZlD,ZlI]
 change 1-ZlD (ZlG i v w)≠ 0
 intro he
 exact h (ZlL n ((sub_eq_zero.mp he).symm))
lemma ZlN {n:ℕ} {ι:Type} (S:Finset ι)
  (i:ι→ Fin n) (v:ι→ Fin n→ ℤ) (f:ZlC n)
  (hf:∀ a∈ S,ZlH (i a) (v a) f=0)
  (hsep:∀ a∈ S,∀ b∈ S,a≠ b→ ZlG (i a) (v a) (v b)≠ 0):
  (∏ a∈ S,(1-ZlD (v a)))∣ f:=by
 induction S using Finset.induction_on generalizing f with
 | empty=> simp
 | @insert a S ha ih=>
  obtain ⟨g,hg⟩:=ZlK (i a) (v a) f (hf a (Finset.mem_insert_self _ _))
  have hgzero (b:ι) (hb:b∈ S):ZlH (i b) (v b) g=0:=by
   have hzero:=hf b (Finset.mem_insert_of_mem hb)
   rw [hg,map_mul] at hzero
   exact (mul_eq_zero.mp hzero).resolve_left (ZlM _ _ _
    (hsep b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _)
     (fun h=> ha (h ▸ hb))))
  obtain ⟨p,hp⟩:=ih g hgzero
   (fun b hb c hc=> hsep b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
  exact ⟨p,by rw [Finset.prod_insert ha,hg,hp,mul_assoc]⟩
lemma ZlO {R:Type} [CommRing R] (c:R) (f:PowerSeries R)
  (hf:∀ i,c∣ PowerSeries.coeff i f):PowerSeries.C c∣ f:=by
 classical
 refine ⟨PowerSeries.mk fun i=> (hf i).choose,?_⟩
 ext i
 rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
 exact (hf i).choose_spec
def xPower {n:ℕ} (i:Fin n) (e:ℤ):ZlC n:=ZlD (Pi.single i e)
section GradedEval
abbrev Ex (n:ℕ):=Fin n→ ℤ
abbrev PS (n:ℕ):=PowerSeries (ZlC n)
abbrev LS (n:ℕ):=LaurentSeries (ZlC n)
def grade {n:ℕ} (w:Ex n→+ℤ):ZlC n→+*LS n:=
 AddMonoidAlgebra.liftNCRingHom (HahnSeries.C.comp AddMonoidAlgebra.singleZeroRingHom) {
  toFun e:=HahnSeries.single (w e.toAdd) (ZlD e.toAdd)
  map_one':=by change HahnSeries.single (w 0) (ZlD 0)=1; simp [ZlE]
  map_mul' e f:=by
   change HahnSeries.single (w (e.toAdd+f.toAdd)) (ZlD (e.toAdd+f.toAdd))=_
   rw [map_add,ZlF,HahnSeries.single_mul_single] } (fun _ _=> Commute.all _ _)
lemma ZlP {n:ℕ} (w:Ex n→+ℤ) (e:Ex n) (c:ℚ):
  grade w (AddMonoidAlgebra.single e c)=HahnSeries.single (w e) (AddMonoidAlgebra.single e c):=by
 rw [grade,AddMonoidAlgebra.liftNCRingHom_single]
 change HahnSeries.single (0:ℤ) (AddMonoidAlgebra.single 0 c)*
  HahnSeries.single (w e) (AddMonoidAlgebra.single e 1)=_
 rw [HahnSeries.single_mul_single,zero_add,AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
lemma ZlQ {n:ℕ} (w:Ex n→+ℤ) (f:ZlC n) (u:ℤ) (e:Ex n):
  ((grade w f).coeff u).coeff e=if u=w e then f.coeff e else 0:=by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero=> simp
 | add f g hf hg=>
  rw [map_add,HahnSeries.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hf,hg]
  split_ifs <;> simp
 | single d c=>
  rw [ZlP]
  by_cases h:d=e
  ·subst d
   by_cases he:u=w e <;> simp [he,HahnSeries.coeff_single,AddMonoidAlgebra.coeff_single]
  ·by_cases he:u=w d <;> simp [he,h,HahnSeries.coeff_single,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
def tmono {n:ℕ} (u:ℤ):LS n:=HahnSeries.single u 1
def ZlR {n:ℕ} (m:ℤ) (w:Ex n→+ℤ) (f:PS n) (a:ℕ):LS n:=
 tmono (m*a)*grade w (PowerSeries.coeff a f)
lemma ZlS {n:ℕ} (m:ℤ) (w:Ex n→+ℤ)
  (f:PS n) (a:ℕ) (u:ℤ) (e:Ex n):
  ((ZlR m w f a).coeff u).coeff e=
   if u=m*a+w e then (PowerSeries.coeff a f).coeff e else 0:=by
 rw [ZlR,tmono,HahnSeries.coeff_single_mul,one_mul,ZlQ]
 simp only [sub_eq_iff_eq_add,add_comm (w e)]
def ZlT {n:ℕ} (m:ℤ) (w:Ex n→+ℤ) (f:PS n) (B:ℤ):Prop:=
 ∀ a:ℕ,(((a:ℤ)-B:ℤ):WithTop ℤ)≤ (ZlR m w f a).orderTop
lemma ZlU {n:ℕ} (m:ℤ) (w:Ex n→+ℤ) (f:PS n) (B:ℤ):
  ZlT m w f B↔ ∀ a e,(PowerSeries.coeff a f).coeff e≠ 0→
   (a:ℤ)-B≤ m*a+w e:=by
 simp only [ZlT,HahnSeries.le_orderTop_iff_forall,WithTop.coe_lt_coe]
 constructor
 ·intro h a e he
  by_contra! hlt
  have hh:=congrArg (fun z:ZlC n=> z.coeff e) (h a _ hlt)
  rw [ZlS,if_pos rfl] at hh
  exact he hh
 ·intro h a u hu
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  change ((ZlR m w f a).coeff u).coeff e=0
  rw [ZlS]
  split_ifs with he
  ·by_contra hne
   exact (not_le_of_gt hu) (he ▸ h a e hne)
  ·rfl
def ZlV {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f:PS n} {B:ℤ}
  (h:ZlT m w f B):HahnSeries.SummableFamily ℤ (ZlC n) ℕ where
 toFun:=ZlR m w f
 isPWO_iUnion_support':=by
  refine BddBelow.isWF ⟨-B,fun u hu=> ?_⟩ |>.isPWO
  obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hu
  have hh:=(h a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha)
  have hh':(a:ℤ)-B≤ u:=WithTop.coe_le_coe.mp hh
  omega
 finite_co_support' u:=by
  apply Set.Finite.to_subtype
  apply (Set.finite_Iic (u+B).toNat).subset
  intro a ha
  have hh:=(h a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha)
  have hh':(a:ℤ)-B≤ u:=WithTop.coe_le_coe.mp hh
  change a≤ (u+B).toNat
  omega
def ZlW {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f:PS n} {B:ℤ}
  (h:ZlT m w f B):LS n:=(ZlV h).hsum
def ZlX {n:ℕ} (e:Ex n):ZlC n→+ℚ where
 toFun f:=f.coeff e
 map_zero':=rfl
 map_add' _ _:=by simp
lemma ZlY {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f:PS n} {B:ℤ}
  (h:ZlT m w f B) (a:ℤ) (e:Ex n) (hm:m≠ 0):
  ((ZlW h).coeff (m*a+w e)).coeff e=
   if a < 0 then 0 else (PowerSeries.coeff a.toNat f).coeff e:=by
 let u:=m*a+w e
 let S:=insert a.toNat ((ZlV h).finite_co_support u).toFinset
 have hS:{b:ℕ | (ZlV h b).coeff u≠ 0} ⊆ ↑S:=by
  intro b hb
  apply Finset.mem_insert_of_mem
  exact ((ZlV h).finite_co_support u).mem_toFinset.mpr hb
 change ZlX e ((ZlV h).hsum.coeff u)=_
 rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS,map_sum]
 change (∑ b∈ S,((ZlR m w f b).coeff u).coeff e)=_
 simp_rw [ZlS]
 have hb (b:ℕ):u=m*b+w e↔ a=b:=by
  simp only [u,add_left_inj]
  exact ⟨mul_left_cancel₀ hm,congrArg (m*·)⟩
 simp_rw [hb]
 split_ifs with ha
 ·apply Finset.sum_eq_zero
  intro b _
  exact if_neg (by omega)
 ·rw [Finset.sum_eq_single a.toNat,if_pos (Int.toNat_of_nonneg (by omega)).symm]
  ·intro b _ hb
   exact if_neg fun he=> hb (by omega)
  ·intro hs
   exact (hs (Finset.mem_insert_self _ _)).elim
lemma ZlZ {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {B C:ℤ}
  (hf:ZlT m w f B) (hg:ZlT m w g C)
  (hm:m≠ 0) (h:ZlW hf=ZlW hg):f=g:=by
 apply PowerSeries.ext
 intro a
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro e
 have hh:=congrArg (fun z:LS n=> (z.coeff (m*(a:ℤ)+w e)).coeff e) h
 simpa only [ZlY _ _ _ hm,if_neg (not_lt_of_ge (Int.natCast_nonneg a)),
  Int.toNat_natCast] using hh
lemma Zma {n:ℕ} (m:ℤ) (w:Ex n→+ℤ) (f g:PS n) (a:ℕ):
  ZlR m w (f*g) a=∑ p∈ Finset.HasAntidiagonal.antidiagonal a,
   ZlR m w f p.1*ZlR m w g p.2:=by
 simp only [ZlR,PowerSeries.coeff_mul,map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro p hp
 have he:p.1+p.2=a:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 have ht:tmono (n:=n) (m*a)=tmono (m*p.1)*tmono (m*p.2):=by
  rw [tmono,tmono,tmono,HahnSeries.single_mul_single,one_mul,← mul_add,← Nat.cast_add,he]
 rw [ht,map_mul]
 ring
lemma Zmb {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {B C:ℤ}
  (hf:ZlT m w f B) (hg:ZlT m w g C) (a b:ℕ):
  ((((a:ℤ)+b-(B+C)):ℤ):WithTop ℤ)≤
   (ZlR m w f a*ZlR m w g b).orderTop:=by
 rw [show (a:ℤ)+b-(B+C)=((a:ℤ)-B)+((b:ℤ)-C) by ring,WithTop.coe_add]
 exact (add_le_add (hf a) (hg b)).trans HahnSeries.orderTop_add_le_mul
lemma Zmc {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {B C:ℤ}
  (hf:ZlT m w f B) (hg:ZlT m w g C):
  ZlT m w (f*g) (B+C):=by
 intro a
 rw [HahnSeries.le_orderTop_iff_forall,Zma]
 intro u hu
 rw [HahnSeries.coeff_sum]
 apply Finset.sum_eq_zero
 intro p hp
 apply HahnSeries.coeff_eq_zero_of_lt_orderTop
 have he:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 have hh:=Zmb hf hg p.1 p.2
 rw [← Nat.cast_add,he] at hh
 exact hu.trans_le hh
lemma Zmd {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {B C D:ℤ}
  (hf:ZlT m w f B) (hg:ZlT m w g C)
  (hh:ZlT m w (f*g) D):ZlW hh=ZlW hf*ZlW hg:=by
 have he:ZlW hh=ZlW (Zmc hf hg):=rfl
 rw [he]
 unfold ZlW
 rw [← HahnSeries.SummableFamily.hsum_mul]
 apply HahnSeries.ext
 funext u
 let M:=(u+B+C).toNat+1
 let R:=Finset.range M
 let S:=(R ×ˢ R).filter (fun p=> p.1+p.2 < M)
 have hcut (a:ℕ) (ha:(((a:ℤ)-(B+C):ℤ):WithTop ℤ)≤ u):a∈ R:=by
  have ha':=WithTop.coe_le_coe.mp ha
  apply Finset.mem_range.mpr
  change a < (u+B+C).toNat+1
  omega
 have hR:{a | ((ZlV (Zmc hf hg)) a).coeff u≠ 0} ⊆ ↑R:=by
  intro a ha
  exact hcut a ((Zmc hf hg a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha))
 have hS:{a | (((ZlV hf).mul (ZlV hg)) a).coeff u≠ 0} ⊆ ↑S:=by
  intro p hp
  have ho:=(Zmb hf hg p.1 p.2).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hp)
  have hp':=hcut (p.1+p.2) (by simpa only [Nat.cast_add] using ho)
  have hz:p.1+p.2 < M:=Finset.mem_range.mp hp'
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
   ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,hz⟩
 rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hR,
  HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS]
 change (∑ a∈ R,(ZlR m w (f*g) a).coeff u)=
  ∑ p∈ S,(ZlR m w f p.1*ZlR m w g p.2).coeff u
 simp_rw [Zma,HahnSeries.coeff_sum]
 rw [← Finset.sum_fiberwise_of_maps_to (s:=S) (t:=R) (g:=fun p=> p.1+p.2)
  (fun p hp=> Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
 apply Finset.sum_congr rfl
 intro a ha
 congr 1
 ext p
 simp only [S,Finset.mem_filter,Finset.mem_product,Finset.HasAntidiagonal.mem_antidiagonal,R,Finset.mem_range] at ha ⊢
 omega
lemma Zme {n:ℕ} (m:ℤ) (w:Ex n→+ℤ) (f g:PS n) (a:ℕ):
  ZlR m w (f+g) a=ZlR m w f a+ZlR m w g a:=by
 simp [ZlR,mul_add]
lemma Zmf {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {B C:ℤ}
  (hf:ZlT m w f B) (hg:ZlT m w g C):
  ZlT m w (f+g) (max B C):=by
 intro a
 rw [Zme]
 apply le_trans _ HahnSeries.min_orderTop_le_orderTop_add
 refine le_min ((WithTop.coe_le_coe.mpr ?_).trans (hf a)) ((WithTop.coe_le_coe.mpr ?_).trans (hg a))
 ·omega
 ·omega
lemma Zmg {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f:PS n} {B:ℤ}
  (hf:ZlT m w f B):ZlT m w (-f) B:=by
 intro a
 simpa [ZlR] using hf a
lemma Zmh {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {B C D:ℤ}
  (hf:ZlT m w f B) (hg:ZlT m w g C) (hh:ZlT m w (f+g) D):
  ZlW hh=ZlW hf+ZlW hg:=by
 unfold ZlW
 rw [← HahnSeries.SummableFamily.hsum_add]
 congr 1
 exact HahnSeries.SummableFamily.ext fun a=> Zme m w f g a
lemma Zmi {n:ℕ} (m:ℤ) (w:Ex n→+ℤ) (a:ℕ) (c:ZlC n):
  ∃ B,ZlT m w (PowerSeries.monomial a c) B:=by
 let x:=tmono (n:=n) (m*a)*grade w c
 by_cases h:x=0
 ·refine ⟨0,fun b=> ?_⟩
  by_cases hb:b=a
  ·subst b; simp [ZlR,show tmono (m*↑a)*grade w c=0 from h]
  ·simp [ZlR,PowerSeries.coeff_monomial,hb]
 ·obtain ⟨v,hv⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h)
  refine ⟨(a:ℤ)-v,fun b=> ?_⟩
  by_cases hb:b=a
  ·subst b
   simpa only [ZlR,PowerSeries.coeff_monomial_same,sub_sub_cancel] using hv.le
  ·simp [ZlR,PowerSeries.coeff_monomial,hb]
lemma Zmj {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {a:ℕ} {c:ZlC n}
  {B:ℤ} (h:ZlT m w (PowerSeries.monomial a c) B):
  ZlW h=tmono (m*a)*grade w c:=by
 unfold ZlW
 rw [← HahnSeries.SummableFamily.hsum_single a (tmono (m*a)*grade w c)]
 congr 1
 apply HahnSeries.SummableFamily.ext
 intro b
 change ZlR m w (PowerSeries.monomial a c) b=
  Pi.single (M:=fun _:ℕ=> LS n) a (tmono (m*a)*grade w c) b
 by_cases hb:b=a
 ·subst b; simp [ZlR]
 ·simp [ZlR,PowerSeries.coeff_monomial,hb]
lemma Zmk {n:ℕ} (w:Ex n→+ℤ):Function.Injective (grade w):=by
 intro f g h
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro e
 have he:=congrArg (fun z:LS n=> (z.coeff (w e)).coeff e) h
 simpa only [ZlQ,if_true] using he
lemma Zml {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f:PS n} {B:ℤ}
  (c:ZlC n) (hc:c≠ 0) (h:ZlT m w (PowerSeries.C c*f) B):
  ∃ D,ZlT m w f D:=by
 have hgc:grade w c≠ 0:=by
  rw [← map_zero (grade w)]
  exact (Zmk w).ne hc
 obtain ⟨k,hk⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hgc)
 refine ⟨B+k,fun a=> ?_⟩
 let v:=ZlR m w f a
 by_cases hv:v=0
 ·change _≤ v.orderTop
  simp [hv]
 ·obtain ⟨u,hu⟩:=WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hv)
  have he:ZlR m w (PowerSeries.C c*f) a=grade w c*v:=by
   simp only [ZlR,PowerSeries.coeff_C_mul,map_mul,v]
   ring
  have hh:=h a
  rw [he,HahnSeries.orderTop_mul,← hk,← hu,← WithTop.coe_add,WithTop.coe_le_coe] at hh
  change _≤ v.orderTop
  rw [← hu,WithTop.coe_le_coe]
  omega
lemma Zmm {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {U f:PS n} {B:ℤ}
  (hU:ZlT m w U 0) (hU0:PowerSeries.coeff 0 U=1)
  (h:ZlT m w (U*f) B):ZlT m w f B:=by
 intro a
 induction a using Nat.strong_induction_on with
 | h a ih=>
  rw [HahnSeries.le_orderTop_iff_forall]
  intro u hu
  have hz:=HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le (h a))
  rw [Zma,HahnSeries.coeff_sum] at hz
  let S:=Finset.HasAntidiagonal.antidiagonal a
  have hm:(0,a)∈ S:=Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)
  have ht:ZlR m w U 0=1:=by simp [ZlR,hU0,tmono]
  have hsum:(∑ p∈ S.erase (0,a),(ZlR m w U p.1*ZlR m w f p.2).coeff u)=0:=by
   apply Finset.sum_eq_zero
   intro p hp
   obtain ⟨hn,hs⟩:=Finset.mem_erase.mp hp
   have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hs
   have hb:p.2 < a:=by
    by_contra! hb
    apply hn
    ext <;> omega
   have hl:=add_le_add (hU p.1) (ih p.2 hb)
   simp only [sub_zero,← WithTop.coe_add] at hl
   rw [show (p.1:ℤ)+((p.2:ℤ)-B)=(a:ℤ)-B by
    rw [← add_sub_assoc,← Nat.cast_add,hsum]] at hl
   exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le (hl.trans HahnSeries.orderTop_add_le_mul))
  rw [← Finset.sum_erase_add _ _ hm,hsum,zero_add,ht,one_mul] at hz
  exact hz
end GradedEval
section RootsA
open Finset
abbrev AIndex (n:ℕ):=Σ _:Fin n,Option (Fin n × Bool)
def rootsA (n:ℕ):Finset (AIndex n):=
 univ.sigma fun i=> insertNone ((univ.filter (i < ·)) ×ˢ univ)
variable {n:ℕ}
def rootA (a:AIndex n):Fin n→ ℤ:=
 Pi.single a.1 1+a.2.elim 0 (fun p=> Pi.single p.1 (if p.2 then -1 else 1))
lemma Zmn {R:Type} [CommMonoid R] (f:(Fin n→ ℤ)→ R):
  (∏ a∈ rootsA n,f (rootA a))=
  (∏ i:Fin n,f (Pi.single i 1))*Zla (fun i j=>
   f (Pi.single i 1+Pi.single j (-1))*f (Pi.single i 1+Pi.single j 1)):=by
 simp only [rootsA,prod_sigma,prod_insertNone,prod_product,Fintype.prod_bool,
  rootA,Option.elim_none,Option.elim_some,if_true,Bool.false_eq_true,if_false,
  add_zero,Zla,prod_mul_distrib]
lemma Zmo (a:AIndex n) (ha:a∈ rootsA n) (i:Fin n) (hi:i≤ a.1):
  rootA a i=if i=a.1 then 1 else 0:=by
 rcases a with ⟨j,_ | ⟨k,b⟩⟩
 ·simp [rootA,Pi.single_apply]
 ·have hj:j < k:=by simpa [rootsA] using ha
  have h:i≠ k:=(lt_of_le_of_lt hi hj).ne
  simp [rootA,Pi.single_apply,h]
lemma Zmp (i:Fin n) (u v:Option (Fin n × Bool))
  (h:rootA ⟨i,u⟩=rootA ⟨i,v⟩):u=v:=by
 simp only [rootA,add_right_inj] at h
 rcases u with _ | ⟨j,b⟩ <;> rcases v with _ | ⟨k,c⟩
 ·rfl
 ·have:=congrFun h k
  cases c <;> simp at this
 ·have:=congrFun h j
  cases b <;> simp at this
 ·have t:=congrFun h j
  by_cases e:j=k
  ·subst k
   cases b <;> cases c <;> simp_all
  ·cases b <;> simp [e] at t
lemma Zmq (a:AIndex n) (ha:a∈ rootsA n) (b:AIndex n)
  (hb:b∈ rootsA n) (hne:a≠ b):ZlG a.1 (rootA a) (rootA b)≠ 0:=by
 intro he
 have h:rootA b=rootA b a.1 • rootA a:=sub_eq_zero.mp he
 have ht:=congrFun h b.1
 rw [Zmo b hb _ le_rfl,if_pos rfl,Pi.smul_apply] at ht
 rcases lt_trichotomy a.1 b.1 with e|e|e
 ·rw [Zmo b hb _ e.le,if_neg e.ne,zero_smul] at ht
  contradiction
 ·rw [e,Zmo b hb _ le_rfl,if_pos rfl,one_smul] at h
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  change i=j at e
  subst j
  exact hne (congrArg (Sigma.mk i) (Zmp i u v h.symm))
 ·rw [Zmo a ha _ e.le,if_neg e.ne,smul_zero] at ht
  contradiction
def denomA (n:ℕ):=∏ a∈ rootsA n,(1-ZlD (rootA a))
lemma Zmr (n:ℕ):denomA n≠ 0:=by
 apply prod_ne_zero_iff.mpr
 intro a ha he
 have hv:rootA a=0:=ZlL n (sub_eq_zero.mp he).symm
 have h:=Zmo a ha _ le_rfl
 simp [hv] at h
end RootsA
section ProjectA
variable {n:ℕ}
lemma Zms (j:Fin n) (a b:ℤ):xPower j (a+b)=xPower j a*xPower j b:=by
 unfold xPower
 rw [Pi.single_add,ZlF]
lemma Zmt (i j:Fin n) (hij:i < j) (b:Bool):
  let v:=rootA ⟨i,some (j,b)⟩
  ∃ c:ZlC n,∀ e,ZlH i v (xPower i e-xPower i (1-e))=
   c*ZlH i v (xPower j e-xPower j (1-e)):=by
 intro v
 have hj (e:ℤ):ZlH i v (xPower j e)=xPower j e:=by
  simp [xPower,ZlD,ZlI,ZlG,hij.ne]
 have hi (e:ℤ):ZlH i v (xPower i e)=xPower j (if b then e else -e):=by
  simp only [xPower,ZlD,ZlI]
  suffices he:ZlG i v (Pi.single i e)=Pi.single j (if b then e else -e) by rw [he]
  funext u
  by_cases hu:u=i
  ·subst u
   simp [ZlG,v,rootA,hij.ne]
  ·cases b <;> by_cases h:u=j <;>
    simp [ZlG,v,rootA,hu,h,hij.ne']
 refine ⟨if b then 1 else -xPower j (-1),fun e=> ?_⟩
 rw [map_sub,map_sub,hi,hi,hj,hj]
 cases b
 ·simp only [Bool.false_eq_true,if_false,neg_mul,mul_sub,← Zms]
  rw [show -1+e=-(1-e) by omega,show -1+(1-e)=-e by omega]
  ring
 ·simp
end ProjectA
section TailA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ}
def eFacA (v:Ex n) (k:ℕ):PS n:=1-C (ZlD v)*X^k
variable {m:ℤ} {w:Ex n→+ℤ}
lemma Zmu (m:ℤ) (w:Ex n→+ℤ):ZlT m w 1 0:=by
 intro a
 by_cases ha:a=0
 ·subst a; simp [ZlR,tmono]
 ·simp [ZlR,PowerSeries.coeff_one,ha]
lemma Zmv {ι:Type} (s:Finset ι) (f:ι→ PS n)
  (h:∀ i∈ s,ZlT m w (f i) 0):ZlT m w (∏ i∈ s,f i) 0:=by
 induction s using Finset.induction_on with
 | empty=> rw [prod_empty]; exact Zmu m w
 | @insert i s hi ih=>
  rw [prod_insert hi]
  exact Zmc (h i (mem_insert_self _ _)) (ih fun j hj=> h j (mem_insert_of_mem hj))
lemma Zmw (v:Ex n) (k:ℕ) (h:(k:ℤ)≤ m*k+w v):
  ZlT m w (eFacA v k) 0:=by
 have hg:ZlT m w (C (ZlD v)*X^k) 0:=by
  intro a
  by_cases ha:a=k
  ·subst a
   simp only [ZlR,PowerSeries.coeff_C_mul_X_pow,if_true,ZlD,ZlP,
    tmono,HahnSeries.single_mul_single,one_mul,sub_zero]
   exact (WithTop.coe_le_coe.mpr h).trans HahnSeries.orderTop_single_le
  ·simp [ZlR,ha]
 rw [eFacA,sub_eq_add_neg]
 exact Zmf (Zmu m w) (Zmg hg)
end TailA
section ImagesA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {x y:LS n}
def gImg (m:ℤ) (w:Ex n→+ℤ) (f:PS n) (x:LS n):Prop:=
 ∃ B,∃ h:ZlT m w f B,ZlW h=x
lemma Zmx (hx:gImg m w f x) (hy:gImg m w f y):x=y:=by
 obtain ⟨_,_,rfl⟩:=hx
 obtain ⟨_,_,rfl⟩:=hy
 rfl
lemma Zmy (hx:gImg m w f x) (hy:gImg m w g y):gImg m w (f*g) (x*y):=by
 obtain ⟨_,hf,rfl⟩:=hx
 obtain ⟨_,hg,rfl⟩:=hy
 exact ⟨_,Zmc hf hg,Zmd hf hg _⟩
lemma Zmz (hx:gImg m w f x) (hy:gImg m w g y):gImg m w (f+g) (x+y):=by
 obtain ⟨_,hf,rfl⟩:=hx
 obtain ⟨_,hg,rfl⟩:=hy
 exact ⟨_,Zmf hf hg,Zmh hf hg _⟩
lemma gImg_C (m:ℤ) (w:Ex n→+ℤ) (c:ZlC n):gImg m w (C c) (grade w c):=by
 rw [← PowerSeries.monomial_zero_eq_C_apply]
 obtain ⟨B,h⟩:=Zmi m w 0 c
 exact ⟨B,h,by rw [Zmj]; simp [tmono]⟩
lemma ZmA (m:ℤ) (w:Ex n→+ℤ):gImg m w 1 1:=by
 simpa using gImg_C m w 1
lemma ZmB {ι:Type} (S:Finset ι) (p:ι→ PS n) (z:ι→ LS n)
  (h:∀ i∈ S,gImg m w (p i) (z i)):gImg m w (∏ i∈ S,p i) (∏ i∈ S,z i):=by
 induction S using Finset.induction_on with
 | empty=> simpa using ZmA m w
 | @insert i S hi ih=>
  rw [prod_insert hi,prod_insert hi]
  exact Zmy (h i (mem_insert_self _ _)) (ih fun j hj=> h j (mem_insert_of_mem hj))
def axM (a:ℤ) (v:Ex n):LS n:=HahnSeries.single a (ZlD v)
lemma ZmC (a b:ℤ) (v z:Ex n):axM a v*axM b z=axM (a+b) (v+z):=by
 rw [axM,axM,axM,HahnSeries.single_mul_single,ZlF]
lemma ZmD (n:ℕ):axM (n:=n) 0 0=1:=rfl
lemma ZmE (x y:LS n):-x*y=-(x*y):=neg_mul x y
lemma ZmF (x y:LS n):-x*-y=x*y:=neg_mul_neg x y
lemma ZmG (m:ℤ) (w:Ex n→+ℤ) (v:Ex n) (k:ℕ):
  gImg m w (eFacA v k) (1-axM (m*k+w v) v):=by
 have he:C (ZlD v)*X^k=PowerSeries.monomial k (ZlD v):=by
  ext a
  rw [PowerSeries.coeff_C_mul_X_pow,PowerSeries.coeff_monomial]
 obtain ⟨B,h⟩:=Zmi m w k (ZlD v)
 have hh:gImg m w (PowerSeries.monomial k (ZlD v)) (axM (m*k+w v) v):=
  ⟨B,h,by rw [Zmj,tmono,ZlD,ZlP,
   HahnSeries.single_mul_single,one_mul]; rfl⟩
 rw [eFacA,he,sub_eq_add_neg,sub_eq_add_neg (1:LS n)]
 apply Zmz (ZmA m w)
 have hneg:=Zmy (gImg_C m w (-1)) hh
 rw [map_neg,map_one,neg_one_mul,map_neg,map_one,ZmE,one_mul] at hneg
 exact hneg
lemma ZmH (hf:ZlT m w f 0) (u:ℤ):
  (ZlW hf).coeff u=
   ∑ a∈ range (u.toNat+1),(ZlR m w f a).coeff u:=by
 unfold ZlW
 apply HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset
 intro a ha
 have h:=(hf a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha)
 have hh:=WithTop.coe_le_coe.mp h
 exact mem_range.mpr (by omega)
end ImagesA
section ShiftThetaA
open PowerSeries (C)
variable {n:ℕ} {l r:Ex n→+ℤ} {v:Ex n}
def gShift (l r:Ex n→+ℤ) (f:PS n) (k:LS n):Prop:=
 ∃ z,gImg 2 l f z∧ gImg 2 r f (k*z)
lemma ZmI (w:Ex n→+ℤ) (v:Ex n):
  gImg 2 w (C (1-ZlD v)) (1-axM (w v) v):=by
 have h:=gImg_C 2 w (1-ZlD v)
 rw [map_sub (grade w),map_one,ZlD,ZlP] at h
 exact h
end ShiftThetaA
section WeylA
open Finset
variable {n:ℕ} {l r:Ex n→+ℤ} {f g:PS n} {x y:LS n}
lemma ZmJ (hf:gShift l r f x) (hg:gShift l r g y):gShift l r (f*g) (x*y):=by
 obtain ⟨a,fa,fb⟩:=hf
 obtain ⟨b,ga,gb⟩:=hg
 exact ⟨_,Zmy fa ga,by rw [mul_mul_mul_comm x]; exact Zmy fb gb⟩
lemma ZmK {ι:Type} (s:Finset ι) (p:ι→ PS n) (z:ι→ LS n)
  (h:∀ i∈ s,gShift l r (p i) (z i)):gShift l r (∏ i∈ s,p i) (∏ i∈ s,z i):=by
 induction s using Finset.induction_on with
 | empty=>
  rw [prod_empty,prod_empty]
  exact ⟨1,ZmA _ _,by rw [one_mul]; exact ZmA _ _⟩
 | @insert i s hi ih=>
  rw [prod_insert hi,prod_insert hi]
  exact ZmJ (h i (mem_insert_self _ _)) (ih fun j hj=> h j (mem_insert_of_mem hj))
def axisA (i:Fin n) (a b:ℤ):=axM a (Pi.single i b)
lemma ZmL (i:Fin n) (a b c d:ℤ):
  axisA i a b*axisA i c d=axisA i (a+c) (b+d):=by
 rw [axisA,axisA,axisA,ZmC,Pi.single_add]
lemma ZmM (i:Fin n) (a b:ℤ) (j:ℕ):
  axisA i a b^j=axisA i (j*a) (j*b):=by
 induction j with
 | zero=> simp [axisA,ZmD]
 | succ j ih=> rw [pow_succ,ih,ZmL]; simp [add_mul]
end WeylA
section SideA
open Finset
variable {n:ℕ}
def expA (j:Fin n) (b:Bool) (r:ℤ):=
 let e:=Zlc (rowGap .typeA n) j r
 if b then e else 1-e
lemma ZmN (w:Ex n→+ℤ) (i:Fin n) (e:ℤ):
  w (Pi.single i e)=e*w (Pi.single i 1):=by
 have h:Pi.single i e=e • (Pi.single i 1:Ex n):=by
  funext u
  by_cases he:u=i <;> simp [he]
 rw [h,map_zsmul,zsmul_eq_mul,Int.cast_id]
end SideA
section RowShiftA
variable {n:ℕ}
lemma ZmO {m:ℤ} {w:Ex n→+ℤ} {f:PS n} {x:LS n}
  (h:gImg m w f x):gImg m w (-f) (-x):=by
 have he:=Zmy (gImg_C m w (-1)) h
 rw [map_neg,map_one,neg_one_mul,map_neg,map_one,ZmE,one_mul] at he
 exact he
end RowShiftA
section FactorizationA
open Finset
variable {n:ℕ} {m:ℤ} {w:Ex n→+ℤ}
lemma ZmP {ι:Type} (s:Finset ι) (p:ι→ PS n) (z:ι→ LS n)
  (h:∀ i∈ s,gImg m w (p i) (z i)):gImg m w (∑ i∈ s,p i) (∑ i∈ s,z i):=by
 induction s using Finset.induction_on with
 | empty=> simpa using gImg_C m w 0
 | @insert i s hi ih=>
  rw [sum_insert hi,sum_insert hi]
  exact Zmz (h i (mem_insert_self _ _)) (ih fun j hj=> h j (mem_insert_of_mem hj))
lemma ZmQ (M:Matrix (Fin n) (Fin n) (PS n)) (N:Matrix (Fin n) (Fin n) (LS n))
  (h:∀ i j,gImg m w (M i j) (N i j)):gImg m w M.det N.det:=by
 rw [Matrix.det_apply',Matrix.det_apply']
 apply ZmP
 intro σ _
 apply Zmy
 ·simpa only [map_intCast] using gImg_C m w (↑(Equiv.Perm.sign σ:ℤ))
 ·exact ZmB _ _ _ (fun i _=> h _ _)
lemma ZmR (m:ℤ) (w:Ex n→+ℤ) (p:Fin n) (e:ℤ):
  gImg m w (PowerSeries.C (xPower p e)) (axisA p (w (Pi.single p e)) e):=by
 have h:=gImg_C m w (xPower p e)
 rw [xPower,ZlD,ZlP] at h
 exact h
end FactorizationA
section SpecA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ}
def ZmS (n:ℕ):ZlC n→+*ℚ:=
 AddMonoidAlgebra.liftNCRingHom (RingHom.id ℚ) 1 (fun _ _=> Commute.all _ _)
lemma ZmT (v:Ex n) (c:ℚ):
  ZmS n (AddMonoidAlgebra.single v c)=c:=by
 simp [ZmS,AddMonoidAlgebra.liftNCRingHom_single]
def ZmU (n:ℕ):LS n→+*Zao where
 toFun z:=z.map (ZmS n)
 map_zero':=HahnSeries.map_zero (ZmS n).toMonoidWithZeroHom.toZeroHom
 map_one':=HahnSeries.map_one (ZmS n).toMonoidWithZeroHom
 map_mul' _ _:=HahnSeries.map_mul (ZmS n).toNonUnitalRingHom
 map_add' _ _:=HahnSeries.map_add (ZmS n).toAddMonoidHom
lemma ZmV (z:LS n) (u:ℤ):
  (ZmU n z).coeff u=ZmS n (z.coeff u):=rfl
lemma ZmW (u:ℤ) (v:Ex n) (c:ℚ):
  ZmU n (HahnSeries.single u (AddMonoidAlgebra.single v c))=HahnSeries.single u c:=by
 apply HahnSeries.ext
 funext a
 rw [ZmV,HahnSeries.coeff_single,HahnSeries.coeff_single]
 split <;> simp [ZmT]
def specA (m:ℤ) (w:Ex n→+ℤ) (f:PS n) (x:Zao):Prop:=
 ∃ z,gImg m w f z∧ ZmU n z=x
variable {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {x y:Zao}
lemma ZmX (hx:specA m w f x) (hy:specA m w f y):x=y:=by
 obtain ⟨_,h,rfl⟩:=hx
 obtain ⟨_,h',rfl⟩:=hy
 rw [Zmx h h']
lemma ZmY (hx:specA m w f x) (hy:specA m w g y):specA m w (f*g) (x*y):=by
 obtain ⟨_,h,rfl⟩:=hx
 obtain ⟨_,h',rfl⟩:=hy
 exact ⟨_,Zmy h h',map_mul _ _ _⟩
lemma ZmZ {ι:Type} (s:Finset ι) (p:ι→ PS n) (z:ι→ Zao)
  (h:∀ i∈ s,specA m w (p i) (z i)):specA m w (∏ i∈ s,p i) (∏ i∈ s,z i):=by
 induction s using Finset.induction_on with
 | empty=> rw [prod_empty,prod_empty]; exact ⟨_,ZmA _ _,map_one _⟩
 | @insert i s hi ih=>
  rw [prod_insert hi,prod_insert hi]
  exact ZmY (h i (mem_insert_self _ _)) (ih fun j hj=> h j (mem_insert_of_mem hj))
lemma Zna (P:Matrix (Fin n) (Fin n) (PS n)) (Q:Matrix (Fin n) (Fin n) Zao)
  (h:∀ i j,specA m w (P i j) (Q i j)):specA m w P.det Q.det:=by
 unfold specA at h
 choose Z hZ hE using h
 refine ⟨_,ZmQ _ (Matrix.of Z) hZ,?_⟩
 rw [RingHom.map_det]
 congr 1
 exact Matrix.ext fun i j=> hE i j
lemma Znb (p:PowerSeries ℚ) (u:ℤ) (hu:u < 0):
  (HahnSeries.ofPowerSeries ℤ ℚ p).coeff u=0:=by
 rw [HahnSeries.ofPowerSeries_apply]
 apply HahnSeries.embDomain_of_notMem_range
 rintro ⟨N,h⟩
 change (N:ℤ)=u at h
 omega
lemma Znc (a:ℕ):
  HahnSeries.ofPowerSeries ℤ ℚ (X^a)=HahnSeries.single (a:ℤ) 1:=by
 apply HahnSeries.ext
 funext u
 by_cases hu:u < 0
 ·rw [Znb _ _ hu,HahnSeries.coeff_single,if_neg (by omega)]
 ·obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_X_pow,HahnSeries.coeff_single]
  simp [eq_comm]
end SpecA
section WeightsA
variable {n:ℕ}
def wtA (s:ℕ) (k:Fin (n+1)→ ℕ):Ex n→+ℤ where
 toFun v:=∑ i,(s:ℤ)*ZkY k i*v i
 map_add' v u:=by simp [mul_add,Finset.sum_add_distrib]
 map_zero':=by simp
lemma Znd (s:ℕ) (k:Fin (n+1)→ ℕ) (i:Fin n) (e:ℤ):
  wtA s k (Pi.single i e)=(s:ℤ)*ZkY k i*e:=by
 simp [wtA,Pi.single_apply,mul_ite]
lemma Zne (k:Fin (n+1)→ ℕ) (i j:Fin n) (h:i < j):
  ZkY k j < ZkY k i:=by
 have he:(∑ a:Fin (n+1),if j.val < a.val then k a else 0)≤
   ∑ a:Fin (n+1),if i.val < a.val then k a else 0:=by
  apply Finset.sum_le_sum
  intro a _
  split_ifs <;> omega
 unfold ZkY
 omega
end WeightsA
section EvalDetA
variable {n:ℕ}
lemma Znf (s h:ℕ) (e:ℤ):
  qRat s ((h:ℚ)*e)=HahnSeries.single ((s:ℤ)*h*e) 1:=by
 have he:(s:ℚ)*((h:ℚ)*e)=(((s:ℤ)*h*e:ℤ):ℚ):=by push_cast; ring
 rw [qRat,he,Int.floor_intCast]
end EvalDetA
section ScalarA
open PowerSeries (coeff expand)
open Finset
variable {n M:ℕ}
def dilA (M:ℕ) (hp:0 < M):PowerSeries ℚ→+*Zao:=
 (HahnSeries.ofPowerSeries ℤ ℚ).comp (expand M hp.ne').toRingHom
lemma Zng (hp:0 < M):Function.Injective (dilA M hp):=by
 intro f g he
 have h:=HahnSeries.ofPowerSeries_injective (Γ:=ℤ) he
 apply PowerSeries.ext
 intro a
 change expand M hp.ne' f=expand M hp.ne' g at h
 simpa only [PowerSeries.coeff_expand_mul] using congrArg (coeff (M*a)) h
lemma Znh (w:Ex n→+ℤ) (p:PowerSeries ℚ) (a:ℕ):
  ZlR M w (PowerSeries.map (algebraMap ℚ (ZlC n)) p) a=
   HahnSeries.single (↑M*↑a:ℤ) (AddMonoidAlgebra.single 0 (coeff a p)):=by
 rw [ZlR,PowerSeries.coeff_map]
 change tmono _*grade w (AddMonoidAlgebra.single 0 (coeff a p))=_
 rw [ZlP,map_zero,tmono,HahnSeries.single_mul_single,add_zero,one_mul]
lemma Zni (hp:0 < M) (w:Ex n→+ℤ) (p:PowerSeries ℚ):
  specA M w (PowerSeries.map (algebraMap ℚ (ZlC n)) p) (dilA M hp p):=by
 let f:=PowerSeries.map (algebraMap ℚ (ZlC n)) p
 have hb:ZlT M w f 0:=by
  intro a
  unfold f
  rw [Znh,sub_zero]
  exact (WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_mul_of_pos_left a hp:
   (a:ℤ)≤ (M:ℤ)*a)).trans HahnSeries.orderTop_single_le
 refine ⟨_,⟨_,hb,rfl⟩,?_⟩
 apply HahnSeries.ext
 funext u
 rw [ZmV,ZmH,map_sum]
 simp only [Znh,← ZmV,ZmW]
 change _=(HahnSeries.ofPowerSeries ℤ ℚ (expand M hp.ne' p)).coeff u
 by_cases hu:u < 0
 ·rw [Znb _ _ hu]
  apply sum_eq_zero
  intro a _
  have h:(0:ℤ)≤ M*(a:ℤ):=by positivity
  rw [HahnSeries.coeff_single,if_neg (by omega)]
 obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
 rw [HahnSeries.ofPowerSeries_apply_coeff,Int.toNat_natCast]
 by_cases hk:M∣ k
 ·obtain ⟨b,rfl⟩:=hk
  rw [PowerSeries.coeff_expand_mul,sum_eq_single b]
  ·rw [Nat.cast_mul,HahnSeries.coeff_single_same]
  ·intro a _ ha
   rw [HahnSeries.coeff_single,if_neg]
   intro h
   apply ha
   exact Nat.eq_of_mul_eq_mul_left hp (by exact_mod_cast h.symm)
  ·exact fun h=> (h (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left b hp)))).elim
 rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hk]
 apply sum_eq_zero
 intro a _
 rw [HahnSeries.coeff_single,if_neg]
 exact fun he=> hk ⟨a,by exact_mod_cast he⟩
end ScalarA
section EmptyA
lemma Znj (d N:ℕ):
  Nat.card (ArrOf 0 d N (fun _=> 0))=if N=0 then 1 else 0:=by
 by_cases h:N=0
 ·subst N
  let:Unique (ArrOf 0 d 0 (fun _=> 0)):=
   ⟨⟨⟨fun _ j=> Fin.elim0 j,by
    refine ⟨by simp [weight],fun _ j=> Fin.elim0 j,?_⟩
    intro p _
    simp [Zam]⟩⟩,
    fun _=> Subtype.ext (funext fun _=> funext fun j=> Fin.elim0 j)⟩
  simp
 ·have he:IsEmpty (ArrOf 0 d N (fun _=> 0)):=by
   constructor
   intro f
   have hz (r:Fin (d+1)) (j:Fin N):(f.val r j).val=0:=by
    by_cases hp:ZhG (r,j)
    ·exact Nat.eq_zero_of_le_zero (ZhZ f (r,j) hp)
    ·exact f.prop.2.1 r j hp
   apply h
   rw [← f.prop.1]
   simp [weight,hz]
  simp [h]
lemma Znk {s:ℕ} (hs:0 < s) (n:ℕ):
  ZaJ s (ZjN .typeA (fun _:Fin (n+1)=> 0))=1:=by
 have he:ZjM .typeA (fun _:Fin (n+1)=> 0)=fun _=> 0:=by
  funext i
  simp [ZjM]
 unfold ZaJ ZjN
 rw [he,show Zaa (fun _:Fin (n+1)=> 0)=0 by simp [Zaa]]
 conv_rhs=> rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_one]
 congr 1
 apply PowerSeries.ext
 intro a
 rw [PowerSeries.coeff_mk,PowerSeries.coeff_one]
 by_cases ha:s∣ a
 ·obtain ⟨b,rfl⟩:=ha
  rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hs,Znj]
  simp [hs.ne']
 ·have h:a≠ 0:=by rintro rfl; exact ha (dvd_zero _)
  rw [if_neg ha,if_neg h]
end EmptyA
section Triangle
open OMA.S_arxiv_2106_06262
open Finset
def tH {n:ℕ} (u:Fin n→ ℕ) (i:Fin n):=∑ j,if i≤ j then u j else 0
lemma tHz {n:ℕ} (u:Fin (n+1)→ ℕ):tH u 0=∑ j,u j:=by simp [tH]
lemma tHs {n:ℕ} (u:Fin (n+1)→ ℕ) (i:Fin n):
  tH u i.succ=tH (fun j=> u j.succ) i:=by
 simp [tH,Fin.sum_univ_succ]
lemma tSum (t:List ℕ) (s:ℕ):t.foldl (·+·) s=s+t.sum:=by
 induction t generalizing s with
 | nil=> simp
 | cons x t ih=> simp [ih,add_assoc]
lemma tRow {n:ℕ} (u:Fin n→ ℕ) (s:ℕ) (g:ℕ→ ℕ):
  let z:=s+∑ j,u j
  ((congruenceRow (s::List.ofFn u)).map g).sum=
   g z+∑ i,(g (z-tH u i)+g (z+tH u i)):=by
 induction n generalizing s with
 | zero=> simp [congruenceRow]
 | succ n ih=>
  have aux (t:List ℕ) (a:ℕ):congruenceRow (s::a::t)=
    s::(congruenceRow ((s+a)::t)++[s+(a+t.sum)+(a+t.sum)]):=by
   simp only [congruenceRow,List.reverse_cons,List.cons_append,List.scanl_cons,← List.append_assoc]
   rw [List.scanl_append,tSum]
   simp only [List.sum_append,List.sum_reverse,List.scanl_cons,List.scanl_nil,List.tail_cons]
   congr 3 <;> omega
  dsimp only
  rw [List.ofFn_succ,aux,List.map_cons,List.map_append,List.sum_cons,List.sum_append,ih,
   Fin.sum_univ_succ (fun i=> g _+g _)]
  simp only [List.map_singleton,List.sum_singleton,List.sum_ofFn,tHz,tHs,Fin.sum_univ_succ u,
   Nat.add_sub_cancel,add_assoc]
  ac_rfl
lemma Znl {n:ℕ} (u:Fin n→ ℕ) (g:ℕ→ ℕ):
  ((congruenceTriangle (List.ofFn u)).map g).sum=
   (∑ i,g (tH u i))+∑ i,∑ j∈ univ.filter (i < ·),
    (g (tH u i-tH u j)+g (tH u i+tH u j)):=by
 induction n with
 | zero=> simp [congruenceTriangle]
 | succ n ih=>
  rw [List.ofFn_succ,congruenceTriangle,List.map_append,List.sum_append,tRow,ih]
  simp only [sum_filter,Fin.sum_univ_succ,tHz,tHs,Fin.succ_lt_succ_iff,
   Fin.succ_pos,Fin.not_lt_zero,if_false,if_true,zero_add]
  ac_rfl
lemma Znm {n:ℕ} (k:Fin (n+1)→ ℕ) (i:Fin n):
  tH (fun j:Fin n=> k j.succ+1) i=ZkY k i:=by
 unfold tH ZkY
 rw [Fin.sum_univ_succ (fun j:Fin (n+1)=> if i.val < j.val then k j else 0)]
 simp only [Fin.val_zero,Nat.not_lt_zero,if_false,zero_add,Fin.val_succ,Nat.lt_succ_iff,
  ← Fin.le_def,ite_add_zero,sum_add_distrib]
 simp [← sum_filter,show univ.filter (i≤ ·)=Ici i by ext; simp]
end Triangle
section ThetaCounts
open OMA.S_arxiv_2106_06262
open Finset
def mult (m a j:ℕ):=(if j%m=a%m then 1 else 0:ℕ)+
 if (j+a)%m=0 then 1 else 0
lemma common_eq {n:ℕ} (k:Fin (n+1)→ ℕ) (m j:ℕ):
  commonMultiplicity k m j=(if j%m=0 then n else 0)+
   ((∑ i,mult m (ZkY k i) j)+∑ i,∑ l∈ univ.filter (i < ·),
    (mult m (ZkY k i-ZkY k l) j+mult m (ZkY k i+ZkY k l) j)):=by
 have h (t:List ℕ):
   (t.filter (fun a=> j%m==a%m)).length+(t.filter (fun a=> (j+a)%m==0)).length=
   (t.map (fun a=> mult m a j)).sum:=by
  induction t with
  | nil=> simp
  | cons a t ih=>
   simp only [List.filter_cons,beq_iff_eq,List.map_cons,List.sum_cons]
   rw [← ih,mult]
   split_ifs <;> simp <;> omega
 simp only [commonMultiplicity,add_assoc,h,shifted,List.ofFn_succ,List.tail_cons,Znl,Znm]
lemma extra_eq {n:ℕ} (k:Fin (n+1)→ ℕ) (g:ℕ→ ℕ):
  let M:=Zaa k+n+1
  ((congruenceRow (shifted k)).map g).sum=
   g M+∑ i,(g (M-ZkY k i)+g (M+ZkY k i)):=by
 have h:k 0+1+(∑ i:Fin n,(k i.succ+1))=Zaa k+n+1:=by
  simp [Zaa,Fin.sum_univ_succ,sum_add_distrib]; omega
 simp only [shifted,List.ofFn_succ,tRow,Znm,h]
end ThetaCounts
section DBridge
open Finset
open PowerSeries (coeff X expand)
open OMA.S_arxiv_2106_06262 (factors generatingSection partitionCount)

lemma Znn {s m:ℕ} (hs:0 < s) (hm:0 < m) (a:ℕ):
  expand s hs.ne' (ZaB 1 a m)=ZaB s a m:=by
 apply PowerSeries.ext
 intro i
 have h:ZaA s a m (i+1)=expand s hs.ne' (ZaA 1 a m (i+1)):=by
  simp only [ZaA,map_prod,map_sub,map_one,map_pow,PowerSeries.expand_X,pow_mul,one_mul]
 rw [← ZaE hs hm (le_refl (i+1)),h,PowerSeries.coeff_expand,PowerSeries.coeff_expand,
  ZaE one_pos hm (Nat.succ_le_succ (Nat.div_le_self i s))]

def dEuler (N:ℕ) (f:ℕ→ ℕ):PowerSeries ℚ:=
 ∏ d∈ Icc 1 N,(1-X^d)^f d

lemma Zno (N:ℕ) (f g:ℕ→ ℕ):
  dEuler N (fun d=> f d+g d)=dEuler N f*dEuler N g:=by
 simp only [dEuler,pow_add,prod_mul_distrib]

lemma dAP (N:ℕ) {a m:ℕ} (ha:0 < a) (ham:a≤ m):
  ZlA N (ZaB 1 a m)=
   ZlA N (dEuler N (fun d=> if d%m=a%m then 1 else 0)):=by
 let Q:=ZlA N
 have h:Q (ZaB 1 a m)=Q (ZaA 1 a m (N+1)):=
  ZlB.mpr fun i hi=> (ZaE one_pos (ha.trans_le ham) (Nat.succ_le_succ hi)).symm
 rw [h,ZaA,dEuler,map_prod,map_prod]
 simp only [one_mul,pow_ite,pow_zero,pow_one,apply_ite (ZlA N),map_one]
 rw [← prod_filter,← prod_subset (filter_subset (fun j=> a+m*j≤ N) (range (N+1))) (f:=fun j=> Q (1-X^(a+m*j))) ?_]
 ·refine prod_bij (fun j _=> a+m*j) ?_ ?_ ?_ (by intros; rfl)
  ·intro j hj
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_filter.mp hj).2⟩,by simp⟩
  ·intro j _ l _ e
   exact Nat.eq_of_mul_eq_mul_left (by omega:0 < m) (Nat.add_left_cancel e)
  ·intro d hd
   obtain ⟨hd,he⟩:=mem_filter.mp hd
   rw [mem_Icc] at hd
   have hm:0 < m:=by omega
   have hr:=Nat.mod_add_div d m
   obtain ⟨j,hj⟩:∃ j,a+m*j=d:=by
    rcases ham.eq_or_lt with e|e
    ·subst a
     rw [Nat.mod_self] at he
     rw [he,zero_add] at hr
     cases h:d/m with
     | zero=> rw [h,mul_zero] at hr; omega
     | succ j=> exact ⟨j,by rw [h,Nat.mul_succ,add_comm] at hr; exact hr⟩
    ·rw [Nat.mod_eq_of_lt e] at he
     exact ⟨d/m,by rwa [he] at hr⟩
   exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by have:=Nat.le_mul_of_pos_left j hm; omega),by omega⟩,hj⟩
 ·intro j hj he
  have hu:N < a+m*j:=lt_of_not_ge fun h=> he (mem_filter.mpr ⟨hj,h⟩)
  rw [← map_one Q]
  apply ZlB.mpr
  intro i hi
  rw [map_sub,PowerSeries.coeff_X_pow,if_neg (by omega),sub_zero]

lemma Znp {ι:Type} (N:ℕ) (s:Finset ι) (f:ι→ ℕ→ ℕ):
  dEuler N (fun d=> ∑ a∈ s,f a d)=∏ a∈ s,dEuler N (f a):=by
 simp only [dEuler]
 rw [prod_comm]; simp [Finset.prod_pow_eq_pow_sum]

lemma Znq (N m n:ℕ):
  dEuler N (fun d=> if d%m=0 then n else 0)=
   dEuler N (fun d=> if d%m=0 then 1 else 0)^n:=by
 rw [dEuler,dEuler,← prod_pow]
 apply prod_congr rfl
 intro d _
 split <;> simp

def dCast:Polynomial ℤ→+*PowerSeries ℚ:=
 (PowerSeries.map (Int.castRingHom ℚ)).comp Polynomial.coeToPowerSeries.ringHom

lemma Znr (p:Polynomial ℤ) (i:ℕ):
  coeff i (dCast p)=(p.coeff i:ℚ):=by
 simp [dCast,Polynomial.coeff_coe]

lemma Zns (N:ℕ) (f:ℕ→ ℕ):dCast (factors N f)=dEuler N f:=by
 have h:dCast Polynomial.X=X:=by simp [dCast]
 simp only [factors,dEuler,map_prod,map_pow,map_sub,map_one,h]

open OMA.S_arxiv_2106_06262 (commonMultiplicity evenWidthIdentity)
def cNumer {n:ℕ} (k:Fin (n+1)→ ℕ) (m:ℕ):=
 let P:=fun a=> ZaB 1 a m
 let T:=fun a=> P a*P (m-a)
 P m^n*((∏ i,T (ZkY k i))*Zla (fun i j=>
  T (ZkY k i-ZkY k j)*T (ZkY k i+ZkY k j)))
def countP (f:ℕ→ ℕ):=PowerSeries.mk (fun i=> (f i:ℚ))
lemma Znt {n w:ℕ} (k:Fin (n+1)→ ℕ) (N:ℕ):
  ZlA N (dCast (generatingSection w k N))=ZlA N (countP (partitionCount w k)):=by
 apply ZlB.mpr
 intro i hi
 rw [Znr,countP,PowerSeries.coeff_mk,generatingSection,Polynomial.finsetSum_coeff]
 simp only [Polynomial.coeff_monomial,sum_ite_eq',mem_range,Nat.lt_succ_iff,if_pos hi,Int.cast_natCast]
end DBridge
end
namespace A
local instance phaseA:Phase:=⟨0⟩
lemma bitP:Phase.bit.val=0:=rfl
lemma gapP (k:Family) (n:ℕ):rowGap k n=2*n-1:=rfl
def ZrE {n:ℕ} (kind:Family) (k:Fin (n+1)→ ℕ):ℕ:=
 2*n+2*Zaa k+if kind=.typeA then 1 else 0
def Znv {n:ℕ} (kind:Family) (s:ℕ) (k:Fin (n+1)→ ℕ):Zao:=
 let m:=ZrE kind k
 ZaC s m m^n*
  (if kind=.typeA then ∏ i:Fin n,ZaI s (ZkY k i) m else 1)*
  Zla (fun i j=> ZaI s (ZkY k i-ZkY k j) m*
   ZaI s (ZkY k i+ZkY k j-if kind=.typeD then 1 else 0) m)
def Znw (kind:Family) (s n:ℕ):Zao:=
 if kind=.typeA then ZaC s 1 1^n
 else ZaC s 2 2*ZaC s 1 1^(n-1)
def ZqF (d:ℕ) {n:ℕ} (j:Fin n) (r:ℤ):ℤ:=
 (d:ℤ)*(r*(r-1)/2)+j.val*r
lemma Zny {d n:ℕ} (j:Fin n) (hj:j.val≤ d) (r:ℤ):
  0≤ ZqF d j r:=by
 unfold ZqF
 by_cases hr:0≤ r
 ·exact add_nonneg (mul_nonneg (by positivity) (Zlb r))
   (mul_nonneg (by positivity) hr)
 ·have hr':r≤ -1:=by omega
  have hc:-r≤ r*(r-1)/2:=by
   apply (Int.le_ediv_iff_mul_le (by decide:(0:ℤ) < 2)).mpr
   nlinarith [mul_nonneg_of_nonpos_of_nonpos (show r≤ 0 by omega) (show r+1≤ 0 by omega)]
  have hJ:(j.val:ℤ)≤ d:=by exact_mod_cast hj
  calc
   (0:ℤ)≤ ((d:ℤ)-j.val)*(-r):=mul_nonneg (sub_nonneg.mpr hJ) (by omega)
   _=(d:ℤ)*(-r)+j.val*r:=by ring
   _≤ _:=add_le_add (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg d)) le_rfl
lemma Znz {d n:ℕ} (hd:0 < d) (j:Fin n) (r T:ℤ):
  (2*T+1)*|r|≤ 2*ZqF d j r+(T+j.val+1)^2+1:=by
 have hd':(1:ℤ)≤ d:=by exact_mod_cast hd
 have hq:=Zlb r
 have hdiv:=Int.mul_ediv_add_emod (r*(r-1)) 2
 have hrem:=Int.emod_lt_of_pos (r*(r-1)) (by decide:(0:ℤ) < 2)
 have hmod:(r*(r-1)) % 2≤ 1:=by omega
 have hmul:r*(r-1)/2≤ (d:ℤ)*(r*(r-1)/2):=
  le_mul_of_one_le_left hq hd'
 have hJ:0≤ (j.val:ℤ)*(r+|r|):=mul_nonneg (by positivity) (by linarith [neg_abs_le r])
 have hm:=le_abs_self r
 have hs:=sq_nonneg (|r| - (T+j.val+1))
 have hsq:|r|^2=r^2:=sq_abs r
 unfold ZqF
 nlinarith only [hdiv,hmod,hmul,hm,hJ,hs,hsq]
lemma ZrF {s m d n:ℕ} (hs:0 < s) (hm:0 < m) (hd:0 < d)
  (j:Fin n) (hj:j.val≤ d) (x:ℚ):
  ∃ C:ℤ,∀ r w:ℤ,|w|≤ (d:ℤ)*|r|+|(j.val:ℤ)+1-n|+1→
   |r| - C≤ (s:ℤ)*((m:ℤ)*ZqF d j r)+⌊(s:ℚ)*(x*w)⌋:=by
 let A:=⌈|(s:ℚ)*x|⌉
 let B:=|(j.val:ℤ)+1-n|+1
 let T:=A*d+1
 let C:=(T+j.val+1)^2+1+A*B
 refine ⟨C,fun r w hw=> ?_⟩
 have ha:|(s:ℚ)*x|≤ (A:ℚ):=Int.le_ceil _
 have hA:(0:ℚ)≤ A:=(abs_nonneg _).trans ha
 have hw':|w|≤ (d:ℤ)*|r|+B:=by unfold B; linarith
 have hb:|(w:ℚ)|≤ (↑((d:ℤ)*|r|+B):ℚ):=by exact_mod_cast hw'
 have hprod:|((s:ℚ)*x)*w|≤ (A:ℚ)*(↑((d:ℤ)*|r|+B):ℚ):=by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) hA
 have hf:-(A*((d:ℤ)*|r|+B))≤ ⌊(s:ℚ)*(x*w)⌋:=by
  apply Int.le_floor.mpr
  push_cast
  rw [← mul_assoc]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_natCast] using
   (neg_le_neg hprod).trans (neg_abs_le _)
 have hg:=Znz hd j r T
 have hdg:=Zny j hj r
 have hm':(1:ℤ)≤ m:=by exact_mod_cast hm
 have hs':(1:ℤ)≤ s:=by exact_mod_cast hs
 have hscale:ZqF d j r≤ (s:ℤ)*((m:ℤ)*ZqF d j r):=
  (le_mul_of_one_le_left hdg hm').trans (le_mul_of_one_le_left (mul_nonneg (by positivity) hdg) hs')
 change (2*(A*d+1)+1)*|r|≤
  2*ZqF d j r+(T+j.val+1)^2+1 at hg
 dsimp only [C]
 nlinarith only [hg,hscale,hf,abs_nonneg r,sq_nonneg (T+j.val+1)]
def ZqH (kind:Family) (r:ℤ):ℚ:=
 if kind=.typeA∧ r % 2=1 then -1 else 1
def ZrG {n:ℕ} (kind:Family) (s:ℕ) (k:Fin (n+1)→ ℕ) (i j:Fin n)
  (r:ℤ):Zao:=
 let d:=rowGap kind n
 let e:=Zlc d j r
 let x:=ZkZ kind k i
 HahnSeries.C (ZqH kind r)*qInt s ((ZrE kind k:ℤ)*ZqF d j r)*
  (qRat s (x*e)+if kind=.typeA then -qRat s (x*(1-e:ℤ)) else qRat s (x*(-e)))
lemma ZrH {n s:ℕ} (kind:Family) (hn:ZkA kind n) (hs:0 < s)
  (k:Fin (n+1)→ ℕ) (i j:Fin n):
  Set.IsPWO (⋃ r:ℤ,(ZrG kind s k i j r).support)∧
   ∀ e,{r:ℤ | (ZrG kind s k i j r).coeff e≠ 0}.Finite:=by
 let d:=rowGap kind n
 let m:=ZrE kind k
 let x:=ZkZ kind k i
 let e:=Zlc d j
 let e' (r:ℤ):=if kind=.typeA then 1-e r else -e r
 let E (u:ℤ→ ℤ) (r:ℤ):=(s:ℤ)*((m:ℤ)*ZqF d j r)+⌊(s:ℚ)*(x*u r)⌋
 have hn':0 < n:=by cases kind <;> simp [ZkA] at hn <;> omega
 have hd:0 < d:=by cases kind <;> simp [d,gapP,ZkA] at hn ⊢ <;> omega
 have hm:0 < m:=by unfold m ZrE; omega
 have hj:j.val≤ d:=by
  have:=j.isLt
  cases kind <;> simp [d,gapP,ZkA] at hn ⊢ <;> omega
 obtain ⟨C,hC⟩:=ZrF hs hm hd j hj x
 have he (r:ℤ):|e r|≤ (d:ℤ)*|r|+|(j.val:ℤ)+1-n|:=by
  rw [show e r=(d:ℤ)*r+((j.val:ℤ)+1-n) by dsimp [e,Zlc]; ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d)])
 have he' (r:ℤ):|e' r|≤ (d:ℤ)*|r|+|(j.val:ℤ)+1-n|+1:=by
  by_cases hk:kind=.typeA
  ·simp only [e',if_pos hk]
   have h:=abs_add_le (1:ℤ) (-e r)
   rw [abs_one,abs_neg,← sub_eq_add_neg] at h
   linarith only [h,he r]
  ·simp only [e',if_neg hk,abs_neg]
   linarith [he r]
 have hsplit (r:ℤ):ZrG kind s k i j r=
   HahnSeries.single (E e r) (ZqH kind r)+
    HahnSeries.single (E e' r) (if kind=.typeA then -ZqH kind r else ZqH kind r):=by
  by_cases hk:kind=.typeA <;>
   simp only [ZrG,qInt,qRat,HahnSeries.C_apply,hk,if_true,if_false,E,e',e,d,m,x,
    mul_add,HahnSeries.single_mul_single,Int.cast_neg,mul_neg,HahnSeries.single_neg,zero_add,mul_one]
 have hlow (r z:ℤ) (hz:(ZrG kind s k i j r).coeff z≠ 0):|r| - C≤ z:=by
  by_contra! h
  have h₁:|r| - C≤ E e r:=hC r (e r) (by linarith [he r])
  have h₂:|r| - C≤ E e' r:=hC r (e' r) (he' r)
  apply hz
  rw [hsplit,HahnSeries.coeff_add,HahnSeries.coeff_single_of_ne (ne_of_lt (h.trans_le h₁)),
   HahnSeries.coeff_single_of_ne (ne_of_lt (h.trans_le h₂)),add_zero]
 refine ⟨BddBelow.isWF ⟨-C,?_⟩ |>.isPWO,?_⟩
 ·intro z hz
  obtain ⟨r,hr⟩:=Set.mem_iUnion.mp hz
  have h:=hlow r z hr
  linarith [abs_nonneg r]
 ·intro z
  apply (Set.finite_Icc (-(z+C)) (z+C)).subset
  intro r hr
  exact abs_le.mp (by have h:=hlow r z hr; linarith)
def ZrI {n s:ℕ} (kind:Family) (hn:ZkA kind n) (hs:0 < s)
  (k:Fin (n+1)→ ℕ):Zao:=
 (∏ i:Fin n,qRat s (ZkZ kind k i*(n-i.val-1:ℕ)))*
  (Matrix.of fun i j:Fin n=> ZbW (ZrG kind s k i j)
   (ZrH kind hn hs k i j).1 (ZrH kind hn hs k i j).2).det
def ZnF (kind:Family):Zao:=if kind=.typeA then 2 else 4
section TypeAGauss
def ZnG (d b:ℕ) (hd:0 < d):ℤ ↪ ℤ where
 toFun:=fun l=> (b:ℤ)+d*l
 inj':=fun l m h=> mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hd):(d:ℤ)≠ 0)
  (add_left_cancel h)
def ZnH (d b:ℕ) (hd:0 < d):ℕ ↪ ℤ where
 toFun:=fun l=> ZnG d b hd l
 inj':=fun _ _ h=> Int.ofNat_inj.mp ((ZnG d b hd).injective h)
def ZnI (A B:ℤ) (hA:1≤ A) (p:ℕ ↪ ℤ):Zld ℕ:=
 HahnSeries.SummableFamily.smulFamily (fun l:ℕ=> (-1:ℚ)^l) (Zlf A B hA p)
lemma ZnJ (A B:ℤ) (hA:1≤ A) (p:ℕ ↪ ℤ) (l:ℕ):
  ZnI A B hA p l=(-1:Zao)^l*qInt 1 (A*(p l)^2+B*p l):=by
 change ((-1:ℚ)^l) • qInt 1 (A*(p l)^2+B*p l)=_
 rcases Nat.even_or_odd l with h|h
 ·rw [h.neg_one_pow,h.neg_one_pow,one_smul,one_mul]
 ·rw [h.neg_one_pow,h.neg_one_pow,neg_smul,one_smul,neg_one_mul]
def gaussA (d M:ℕ) (h z:ℤ):Zao:=
 qInt 1 (12*(2*(M:ℤ)+1)*z^2-12*(d:ℤ)*h*z)+qInt 1 (12*(2*(M:ℤ)+1)*z^2+12*(d:ℤ)*h*z)
def ZnK (d M:ℕ) (h:ℤ) (hM:0 < M) (p:ℕ ↪ ℤ):Zld ℕ:=
 ZnI (12*(2*(M:ℤ)+1)) (-(12*(d:ℤ)*h)) (by omega) p+
  ZnI (12*(2*(M:ℤ)+1)) (12*(d:ℤ)*h) (by omega) p
lemma ZnL (d M:ℕ) (h:ℤ) (hM:0 < M) (p:ℕ ↪ ℤ) (i:ℕ):
  ZnK d M h hM p i=(-1:Zao)^i*gaussA d M h (p i):=by
 simp only [ZnK,HahnSeries.SummableFamily.add_apply,ZnJ,gaussA,neg_mul,← sub_eq_add_neg,mul_add]
def ZnM (d M b:ℕ) (h:ℤ) (hd:0 < d) (hM:0 < M):Zao:=
 (ZnK d M h hM (ZnH d b hd)).hsum-if b=d then 1 else 0
def ZnN (d M b:ℕ):Zao:=
 qInt 1 (36*(d:ℤ)*b-12*(2*(M:ℤ)+1)*(b:ℤ)^2)/
  ((1-qInt (scale d) b)*(1-qInt (scale d) (2*(b:ℤ))))
lemma ZnO {s l:ℕ} {a:ℤ} (hs:0 < s) (ha:0 < a):
  ZbX s (a+1) l/ZbX s a l=(1-qInt s (a+l))/(1-qInt s a):=by
 apply (div_eq_div_iff (Zcd hs ha _) (Zav hs ha)).mpr
 rw [Zcb,mul_comm]
lemma ZnP {H d s a r l:ℕ} (hs:0 < s) (hd:Odd d):
  let j:=a+d*l
  ZdT H d s 2 a r l=
   (-1:Zao)^l*qInt s (ZdH H d 2 a l)*(1-qInt s (j+1:ℕ))*
    (qInt s (-(r:ℤ)*j)-qInt s ((r+1:ℤ)*2+(r+2:ℤ)*j))/
    ((1-qInt s (a+1:ℕ))*(1-qInt s (2+2*a:ℕ))):=by
 dsimp only
 let b:ℤ:=(a+1:ℕ)
 let j:=a+d*l
 have hb:0 < b:=by dsimp [b]; omega
 have hQ:=ZnO (a:=b) (l:=d*l) hs hb
 have h₁:b+1=((2+a:ℕ):ℤ):=by dsimp [b]; omega
 have h₂:b+(d*l:ℕ)=(j+1:ℕ):=by dsimp [b,j]; omega
 rw [h₁,h₂] at hQ
 rw [ZdT,ZdI,pow_mul,hd.neg_one_pow,hQ,
  ZdC hs (show 0 < 2 by decide)]
 let y:=1-qInt s (2+2*j:ℕ)
 have hy:y≠ 0:=Zav hs (by omega)
 have he (x p v u w:Zao):x*(y/p)*(v/u)*(w/y)=x*v*w/(u*p):=by
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
   _=(y*y⁻¹)*(x*v*w*(p⁻¹*u⁻¹)):=by ring
   _=_:=by rw [mul_inv_cancel₀ hy,one_mul]
 exact he _ _ _ _ _
lemma ZnQ {H d n a l:ℕ} (hd:d+1=2*n):
  let b:=(a:ℤ)+1
  let z:=b+(d:ℤ)*l
  (scale d:ℤ)*ZdH H d 2 a l=12*(2*(H+n:ℤ)+1)*(z^2-b^2)-36*(d:ℤ)*(z-b):=by
 dsimp only
 have hDn:(d:ℤ)=2*(n:ℤ)-1:=by omega
 have hc (x:ℕ):24*(d:ℤ)*(x.choose 2:ℤ)=12*(d:ℤ)*((x:ℤ)*(x-1)):=by
  rw [← ZdK]
  ring
 simp only [scale,ZdH,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,mul_add,mul_sub,hc]
 rw [hDn]
 ring
lemma ZnR (s:ℕ) (e:ℤ):qInt s e=qInt 1 ((s:ℤ)*e):=by simp [qInt]
lemma ZnS {u v x y c g₁ g₂ g₃ g₄:ℤ} (h₁:u+x=c+g₁) (h₂:u+v+y=c+g₂)
  (h₃:u+v+x=c+g₃) (h₄:u+y=c+g₄):
  qInt 1 u*(1-qInt 1 v)*(qInt 1 x-qInt 1 y)=
   qInt 1 c*((qInt 1 g₁+qInt 1 g₂)-(qInt 1 g₃+qInt 1 g₄)):=by
 have e (a b:ℤ):qInt 1 a*qInt 1 b=qInt 1 (a+b):=(Zaq 1 a b).symm
 have h:qInt 1 u*(1-qInt 1 v)*(qInt 1 x-qInt 1 y)=
   (qInt 1 u*qInt 1 x+qInt 1 u*qInt 1 v*qInt 1 y) -
    (qInt 1 u*qInt 1 v*qInt 1 x+qInt 1 u*qInt 1 y):=by ring
 rw [h]
 simp only [e]
 rw [h₁,h₂,h₃,h₄]
 simp only [Zaq]
 ring
lemma ZnT {n:ℕ} (hn:1≤ n):rowGap .typeA n+1=2*n:=by
 simp [gapP]
 omega
lemma ZnU {H n a r l:ℕ} (hn:1≤ n):
  let d:=rowGap .typeA n
  let M:=H+n
  let z:=(a:ℤ)+1+(d:ℤ)*l
  ZdT H d (scale d) 2 a r l=
   (-1:Zao)^l*((ZnN d M (a+1)*qInt (scale d) r)*
    (gaussA d M (2*(r:ℤ)+3) z-gaussA d M (2*(r:ℤ)+1) z)):=by
 let d:=rowGap .typeA n
 let s:=scale d
 let M:=H+n
 let j:=a+d*l
 let b:ℤ:=(a:ℤ)+1
 let z:=b+(d:ℤ)*l
 have hd:=ZnT hn
 have hs:0 < s:=by dsimp [s,scale,d]; omega
 have he:Odd d:=⟨n-1,by dsimp [d]; omega⟩
 let C:=(1-qInt s b)*(1-qInt s (2*b))
 change ZdT H d s 2 a r l=(-1:Zao)^l*_
 rw [ZnP hs he]
 unfold ZnN
 have hb:((a+1:ℕ):ℤ)=b:=by simp [b]
 have hz:((j+1:ℕ):ℤ)=z:=by simp [j,z,b]; ring
 have hbb:((2+2*a:ℕ):ℤ)=2*b:=by dsimp [b]; omega
 have hj:(j:ℤ)=z-1:=by omega
 simp only [hb,hbb]
 change ((-1:Zao)^l*qInt s (ZdH H d 2 a l)*(1-qInt s (j+1:ℕ))*_)/C=
  (-1:Zao)^l*((qInt 1 (36*(d:ℤ)*b-12*(2*(M:ℤ)+1)*b^2)/C*qInt s r)*_)
 rw [mul_assoc ((-1:Zao)^l),mul_assoc ((-1:Zao)^l),mul_div_assoc]
 apply congrArg ((-1:Zao)^l*·)
 rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
 congr 1
 have hr:=ZnQ (H:=H) (a:=a) (l:=l) hd
 change (s:ℤ)*ZdH H d 2 a l=12*(2*(M:ℤ)+1)*(z^2-b^2)-36*(d:ℤ)*(z-b) at hr
 have hS:(s:ℤ)=24*(d:ℤ):=by simp [s,scale]
 rw [ZnR s,ZnR s,ZnR s,ZnR s,ZnR s,hr,hz,
  ← Zaq,gaussA,gaussA]
 apply ZnS <;> rw [hj,hS] <;> ring
lemma ZnV {H n a r:ℕ} (hn:1≤ n) (hd:0 < rowGap .typeA n):
  let d:=rowGap .typeA n
  let M:=H+n
  let s:=scale d
  moment H d s 2 a r hd (by unfold s scale; omega) (by decide)=
   (ZnN d M (a+1)*qInt s r)*
    (ZnM d M (a+1) (2*(r:ℤ)+3) hd (by omega)-ZnM d M (a+1) (2*(r:ℤ)+1) hd (by omega)):=by
 dsimp only
 let d:=rowGap .typeA n
 let M:=H+n
 let s:=scale d
 let b:=a+1
 let p:=ZnH d b hd
 let C:=ZnN d M b*qInt s r
 let F:=ZnK d M (2*(r:ℤ)+3) (by dsimp [M]; omega) p
 let G:=ZnK d M (2*(r:ℤ)+1) (by dsimp [M]; omega) p
 have hs:0 < s:=by dsimp [s,scale]; omega
 have hf:ZdZ H d s 2 a r hd hs (by decide)=C • (F-G):=by
  apply HahnSeries.SummableFamily.ext
  intro l
  have he:(C • (F-G)) l=C*(F l-G l):=HahnSeries.of_symm_smul_of_eq_mul
  rw [he]
  change ZdT H d s 2 a r l=_
  simp only [F,G,ZnL]
  rw [← mul_sub,mul_left_comm C]
  simpa [C,p,ZnH,ZnG,b,Nat.cast_add,Nat.cast_one] using
   (ZnU (H:=H) (a:=a) (r:=r) (l:=l) hn)
 change (ZdZ H d s 2 a r hd hs (by decide)).hsum=
  C*((F.hsum-if b=d then 1 else 0)-(G.hsum-if b=d then 1 else 0))
 rw [hf,HahnSeries.SummableFamily.hsum_smul,HahnSeries.SummableFamily.hsum_sub]
 ring
def ZnW (d M:ℕ) (h z:ℤ):Zao:=qInt 1 (12*(2*(M:ℤ)+1)*z^2-12*(d:ℤ)*h*z)
lemma ZnX {d M b:ℕ} (h:ℤ) (hd:0 < d) (hM:0 < M) (hb:b≤ d):
  ZnM d M b h hd hM+qInt 1 (12*(d:ℤ)^2*(2*M+1-h))*ZnM d M b (4*M+2-h) hd hM=
   if b < d then ZnW d M h b+ZnW d M h ((d:ℤ)-b) else 0:=by
 let c:=qInt 1 (12*(d:ℤ)^2*(2*M+1-h))
 let p:=ZnH d b hd
 let G (B:ℤ):=ZnI (12*(2*(M:ℤ)+1)) B (by omega) p
 have hp (l:ℕ):(p l:ℤ)=b+d*l:=rfl
 have hneg (F:Zld ℕ):(-F).hsum=-F.hsum:=by
  rw [← zero_sub F,HahnSeries.SummableFamily.hsum_sub,HahnSeries.SummableFamily.hsum_zero,zero_sub]
 have e1:c*(G (-(12*(d:ℤ)*(4*M+2-h)))).hsum=
   ZnW d M h ((d:ℤ)-b)-(G (12*(d:ℤ)*h)).hsum:=by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  refine Zep (f:=-G (12*(d:ℤ)*h)) (fun l=> ?_) |>.trans ?_
  ·rw [Zlg]
   simp only [HahnSeries.SummableFamily.neg_apply,G,ZnJ,hp,c,pow_succ,
    mul_neg,mul_one,neg_mul,← Zaq,mul_left_comm (qInt _ _) ((-1:Zao)^l)]
   congr 3
   push_cast
   ring
  ·rw [Zlg,hneg,sub_eq_add_neg (ZnW _ _ _ _)]
   congr 1
   simp only [G,ZnJ,hp,c,ZnW,pow_zero,one_mul,← Zaq]
   congr 1
   push_cast
   ring
 have e2:(G (-(12*(d:ℤ)*h))).hsum=
   ZnW d M h b-c*(G (12*(d:ℤ)*(4*M+2-h))).hsum:=by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  refine Zep (f:=-(c • G (12*(d:ℤ)*(4*M+2-h)))) (fun l=> ?_) |>.trans ?_
  ·rw [HahnSeries.SummableFamily.neg_apply,Zlg]
   simp only [G,ZnJ,hp,c,pow_succ,mul_neg,mul_one,neg_mul,← Zaq,
    mul_left_comm (qInt _ _) ((-1:Zao)^l)]
   congr 3
   push_cast
   ring
  ·rw [hneg,sub_eq_add_neg (ZnW _ _ _ _)]
   simp only [G,ZnJ,hp,ZnW,pow_zero,one_mul]
   congr 2
   push_cast
   ring
 have hR (h':ℤ):ZnM d M b h' hd hM=(G (-(12*(d:ℤ)*h'))).hsum+(G (12*(d:ℤ)*h')).hsum -
   if b=d then 1 else 0:=by
  simp only [ZnM,ZnK,HahnSeries.SummableFamily.hsum_add,G,p]
 rw [hR,hR,mul_sub,mul_add,e1,e2]
 by_cases h1:b=d
 ·have e3:ZnW d M h b=c:=by simp only [ZnW,h1,c]; congr 1; ring
  have e4:ZnW d M h ((d:ℤ)-b)=1:=by simp [ZnW,h1,Zap]
  rw [if_pos h1,if_neg (by omega:¬b < d),e3,e4]
  ring
 ·rw [if_neg h1,if_pos (by omega:b < d)]
  ring
end TypeAGauss
section TypeAReduction
lemma ZnY {m:ℕ} (K:ℕ) (hK:K≤ m) (f:ℕ→ ℕ→ Zao):
  (Matrix.of fun y τ:Fin (m+1)=> if y.val=K then 1 else f y τ).det=(-1)^K*
   (Matrix.of fun x r:Fin m=> f (if x.val < K then x else x+1) (r+1) -
    f (if x.val < K then x else x+1) r).det:=by
 set B:=Matrix.of fun y τ:Fin (m+1)=> if y.val=K then 1 else f y τ
 let B':Matrix (Fin (m+1)) (Fin (m+1)) Zao:=Matrix.of fun y τ=>
  Fin.cases (B y 0) (fun j=> B y j.succ-B y j.castSucc) τ
 have h1:B.det=B'.det:=Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _=> 1) (fun i=> rfl)
  (fun i j=> by simp [B'])
 rw [h1,Matrix.det_succ_row B' ⟨K,by omega⟩,Fin.sum_univ_succ,Finset.sum_eq_zero (fun j _=> by
  simp [B',B])]
 simp only [B',B,Fin.val_zero,Fin.cases_zero,Matrix.of_apply,if_true,mul_one,add_zero,
  Fin.succAbove_zero]
 congr 2
 ext x r:1
 simp only [Matrix.submatrix_apply,Matrix.of_apply,Fin.cases_succ,Fin.succAbove,Fin.lt_def,
  Fin.val_castSucc,Fin.val_succ]
 split_ifs <;> first | rfl | (exfalso; simp only [Fin.val_castSucc,Fin.val_succ] at*; omega)
lemma ZnZ {N:ℕ} (s:ℕ) (m:ℤ) (r:Fin N):
  qInt s (-(r.val:ℤ))*rowU s (-1) m r=
   qInt s (-m)*((if (r.val:ℤ)+1=m+1 then 1 else 0) -
    (if (r.val:ℤ)=m+1 then 1 else 0)):=by
 simp only [rowU,if_true,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Zip,
  add_left_inj,mul_sub]
 split_ifs with h h' <;> simp only [mul_zero,mul_one,← Zaq] <;>
  first | rfl | (exfalso; omega) | (congr 2; omega)
lemma Zoa {d n:ℕ} (hd:d+1=2*n)
  (K s:ℕ) (σ:ℤ) (r:Fin (K+d)):
  let M:ℤ:=K+(n:ℤ)
  qInt s (-(r.val:ℤ))*ZiM K d s (-1) (σ-1) r=
   qInt s (1-σ)*(Zli s d M σ (r.val+1)-Zli s d M σ r.val):=by
 intro M
 have hD:(d:ℤ)=2*n-1:=by omega
 have hα:rAlpha K d s (-1) (σ-1)=qInt s (((d:ℤ)-2)*(σ-M)):=by
  unfold rAlpha ZiG
  rw [(show Even ((d:ℤ) - -1).toNat from ⟨n,by omega⟩).neg_one_pow,one_mul]
  congr 1
  unfold M
  rw [show ((d:ℤ)+-1-1)*(2*(σ-1)-(2*K+d+-1))=
   ((d-2)*(σ-((K:ℤ)+n)))*2 by rw [hD]; ring,Int.mul_ediv_cancel _ (by decide:(2:ℤ)≠ 0)]
 have hC:ZiG K d (-1)-(σ-1)=2*M-σ-1:=by unfold ZiG M; omega
 have aux (τ:ℤ):
   qInt s (((d:ℤ)-2)*(σ-M))*qInt s (-(2*M-σ-1))*
     (if τ=2*M-σ then 1 else 0)=
    qInt s (1-σ)*(qInt s (d*(M-τ))*
     (if τ=2*M-σ then 1 else 0)):=by
  split
  ·subst τ
   rw [mul_one,mul_one,← Zaq,← Zaq]
   congr 1
   ring
  ·simp
 rw [ZiM,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hα,hC,mul_sub,
  mul_left_comm _ (qInt _ _),ZnZ,ZnZ]
 simp only [Zli,sub_add_cancel,neg_sub] at aux ⊢
 linear_combination aux r.val-aux (r.val+1)
lemma Zob {d M b:ℕ} (hd:0 < d) (hM:0 < M) (hb:b≤ d)
  (a:Zao) (τ:ℤ):
  foldA (scale d) d M (fun t=> a*ZnM d M b (2*t+1) hd hM) τ=
   a*(if τ < M then ZnM d M b (2*τ+1) hd hM else
    if b < d then ZnW d M (2*τ+1) b+ZnW d M (2*τ+1) ((d:ℤ)-b) else 0):=by
 unfold foldA
 split
 ·rfl
 ·rw [mul_left_comm _ a,← mul_add,ZnR,
   show (scale d:ℤ)*(d*((M:ℤ)-τ))=12*(d:ℤ)^2*(2*M+1-(2*τ+1)) by
    unfold scale
    push_cast
    ring,
   show 2*(2*(M:ℤ)-τ)+1=4*M+2-(2*τ+1) by ring,ZnX (2*τ+1) hd hM hb]
def aFrame {n:ℕ} (k:Fin (n+1)→ ℕ) (s:ℕ):
  Matrix (Fin (Zaa k)) (Fin (Zaa k+rowGap .typeA n)) Zao:=
 fun i=> ZiM (Zaa k) (rowGap .typeA n) s (-1) (dPivot k i.val-1)
lemma Zoc {n s:ℕ} (k:Fin (n+1)→ ℕ)
  (G:Matrix (Fin (rowGap .typeA n)) (Fin (Zaa k+rowGap .typeA n)) Zao):
  (stack (aFrame k s) G).det=
   (-qInt s 1)^k 0*(stack (Zky .typeA s k) G).det:=by
 let H:=Zaa k
 let F:=Zky .typeA s k
 let v (i:Fin H):Zao:=if i.val < k 0 then -qInt s 1 else 1
 let T:Matrix (Fin H) (Fin H) Zao:=Matrix.of fun i j=>
  if hi:0 < i.val∧ i.val < k 0 then
   if (⟨i.val-1,by omega⟩:Fin H)=j then 1 else 0 else 0
 let P:=Matrix.diagonal v+T
 have ht (i j:Fin H) (h:i≤ j):T i j=0:=by
  simp only [T,Matrix.of_apply,Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)
 have hp:P.IsLowerTriangular:=by
  intro i j hij
  change i < j at hij
  simp [P,hij.ne,ht i j hij.le]
 have hc:k 0≤ H:=Finset.single_le_sum (f:=k) (fun _ _=> Nat.zero_le _) (Finset.mem_univ 0)
 have hdet:P.det=(-qInt s 1)^k 0:=by
  rw [P.det_of_isLowerTriangular hp]
  have hcard:=ZcQ 0 _ hc
  simp only [zero_le,true_and,Nat.sub_zero] at hcard
  simp only [P,Matrix.add_apply,ht _ _ le_rfl,add_zero,Matrix.diagonal_apply_eq,v,
   Finset.prod_ite,Finset.prod_const,one_pow,mul_one,hcard]
 have hF (i:Fin H) (hi:i.val < k 0) (j:Fin (H+rowGap .typeA n)):
   F i j=Zip i.val j:=by
  have hc:=Zkt k 0 i.val (by simp [ZkB]) (by simpa [ZkB] using hi)
  simp [F,Zky,Zkc,Zku,ZkB,hc]
 have he:aFrame k s=P*F:=by
  apply Matrix.ext
  intro i j
  change _=((Matrix.diagonal v+T)*F) i j
  rw [Matrix.add_mul,Matrix.add_apply,Matrix.diagonal_mul]
  by_cases hi:i.val < k 0
  ·have h₀:=Zkt k 0 i.val (by simp [ZkB]) (by simpa [ZkB] using hi)
   have hv:dPivot k i.val=i.val:=by simp [dPivot,h₀]
   have hm:(T*F) i j=Zip ((i.val:ℤ)-1) j:=by
    by_cases h:0 < i.val
    ·let p:Fin H:=⟨i.val-1,by omega⟩
     have h':(p.val:ℤ)=i.val-(1:ℤ):=by dsimp [p]; omega
     rw [← h',← hF p (by dsimp [p]; omega)]
     simp [Matrix.mul_apply,T,hi,h,p]
    ·have hz:(j.val:ℤ)≠ (i.val:ℤ)-1:=by omega
     simp [Matrix.mul_apply,T,h,Zip,hz]
   unfold aFrame
   rw [hv,ZjY _ _ j (by unfold ZiG; omega),hm,hF i hi]
   simp [v,hi,rowU,sub_eq_add_neg,add_comm]
  ·have hn:rowTag k i.val≠ 0:=by
    intro h
    have hr:=(Zks k i.val i.isLt).2.2
    rw [h,show 0+1=(0:Fin (n+1)).val+1 by rfl,ZjT,Fin.val_zero,ZkB] at hr
    exact hi (by simpa using hr)
   have hm:(T*F) i j=0:=by simp [Matrix.mul_apply,T,hi]
   rw [hm,add_zero,show v i=1 from if_neg hi,one_mul]
   unfold F
   rw [Zky]
   simp [Zkc,Zku,ZkB,hn,scanR,Zkb,bitP,aFrame,dPivot,add_comm]
 rw [he,Zlp,hdet]
def Zod {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (y:ℕ) (τ:ℤ):Zao:=
 let d:=rowGap .typeA n
 let K:=Zaa k
 let M:=K+n
 let s:=scale d
 if y < K then qInt s (1-dPivot k y)*Zli s d M (dPivot k y) τ
 else ZnN d M (y-K)*ZnM d M (y-K) (2*τ+1)
  (by have:=ZnT hn; dsimp [d]; omega) (by dsimp [M]; omega)
def Zoe {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n):
  Matrix (Fin (Zaa k+rowGap .typeA n+1))
   (Fin (Zaa k+rowGap .typeA n+1)) Zao:=
 fun y τ=> if y.val=Zaa k then 1 else Zod k hn y.val τ.val
def dScale (K d:ℕ):Zao:=
 (-1)^K*(∏ r:Fin (K+d),qInt (scale d) (-(r.val:ℤ)))
lemma Zof {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  let d:=rowGap .typeA n
  let s:=scale d
  let K:=Zaa k
  (Zoe k hn).det=dScale K d*(-qInt s 1)^k 0*
   (stack (Zky .typeA s k) (Zea K d s 2 hd (by unfold s scale; omega) (by decide))).det:=by
 let d:=rowGap .typeA n
 let K:=Zaa k
 let s:=scale d
 let G:=Zea K d s 2 hd (by unfold s scale d; omega) (by decide)
 let C:=stack (aFrame k s) G
 let f (y τ:ℕ):=Zod k hn y τ
 let v (r:Fin (K+d)):=qInt s (-(r.val:ℤ))
 have he (x r:Fin (K+d)):
   f (if x.val < K then x.val else x.val+1) (r.val+1) -
    f (if x.val < K then x.val else x.val+1) r.val=v r*C x r:=by
  unfold C
  rw [Zlh]
  by_cases h:x.val < K
  ·unfold K at h
   simp only [K,h,if_true,dif_pos,f,Zod,Nat.cast_add,Nat.cast_one,← mul_sub]
   exact (Zoa (ZnT hn) K s (dPivot k x.val) r).symm
  ·have hh:¬ x.val+1 < K:=by omega
   have hsub:x.val+1-K=x.val-K+1:=by omega
   unfold K at h hh hsub
   simp only [K,if_neg h,dif_neg h,f,Zod,if_neg hh,hsub,Nat.cast_add,Nat.cast_one,
    show 2*((r.val:ℤ)+1)+1=2*r.val+3 by ring,G,Zea,s,d]
   rw [ZnV hn hd]
   have hv:v r*qInt s r.val=1:=by unfold v; rw [← Zaq,neg_add_cancel,Zap]
   rw [← mul_assoc (v r),← mul_assoc (v r),mul_right_comm (v r),hv,one_mul,mul_sub]
 refine (ZnY (m:=K+d) K (by omega) f).trans ?_
 simp_rw [he]
 rw [Matrix.det_mul_row]
 change (-1)^K*((∏ r,v r)*(stack (aFrame k s) G).det)=_
 rw [Zoc]
 simp only [dScale,v,K,d,s,G,mul_assoc]
def aEntry {d M:ℕ} (hd:0 < d) (hM:0 < M) (b τ:ℕ):Zao:=
 if b=0 then
  if τ < M then 1 else 1+qInt (scale d) (d*((M:ℤ)-τ))
 else if τ < M then ZnM d M b (2*(τ:ℤ)+1) hd hM
 else if b < d then ZnW d M (2*(τ:ℤ)+1) b+ZnW d M (2*(τ:ℤ)+1) ((d:ℤ)-b) else 0
def Zqv {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  Matrix (Fin (rowGap .typeA n+1)) (Fin (rowGap .typeA n+1)) Zao:=
 Matrix.of fun i j=> aEntry hd (show 0 < Zaa k+n by omega) i.val (dOmit k j.val)
def Zoh {n:ℕ} (k:Fin (n+1)→ ℕ) (d:ℕ):Zao:=
 (∏ i:Fin (Zaa k),qInt (scale d) (1-dPivot k i.val))*
  ((-1)^(∑ i:Fin (Zaa k),rowTag k i.val)*
   ∏ a:Fin d,ZnN d (Zaa k+n) (a.val+1))
lemma Zoi {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  2*(Zoe k hn).det=Zoh k (rowGap .typeA n)*(Zqv k hn hd).det:=by
 let K:=Zaa k
 let d:=rowGap .typeA n
 let M:=K+n
 let s:=scale d
 have hM:0 < M:=by dsimp [M]; omega
 have hdn:d+1=2*n:=ZnT hn
 let a (i:ℕ):=qInt s (1-dPivot k i)
 let g (i:Fin (d+1)):Zao:=if i.val=0 then 1 else ZnN d M i.val
 let B (i:Fin (d+1)) (τ:ℕ):=g i*aEntry hd hM i.val τ
 let A (i:Fin (K+d+1)) (τ:ℤ):=
  if i.val=K then (1:Zao) else Zod k hn i.val τ
 let F:Matrix (Fin K) (Fin (K+(d+1))) Zao:=
  fun i j=> if j.val=rowTag k i.val+i.val then a i.val else 0
 let G:Matrix (Fin (d+1)) (Fin (K+(d+1))) Zao:=fun i j=> B i j.val
 have hf:(Matrix.of fun i (j:Fin (K+d+1))=> foldA s d M (A i) j.val)=stack F G:=by
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply,Zlh]
  by_cases hi:i.val < K
  ·rw [dif_pos hi]
   have hp:dPivot k i.val < M:=by
    have:=(Zks k i.val hi).1
    unfold dPivot M K
    unfold K at hi
    omega
   have hA:A i=fun τ=> a i.val*Zli s d M (dPivot k i.val) τ:=by
    funext τ
    unfold A
    rw [if_neg hi.ne,Zod,if_pos hi]
   rw [hA,Zlk _ _ _ _ _ hp]
   simp only [F,dPivot,← Nat.cast_add,Nat.cast_inj]
  ·rw [dif_neg hi]
   let b:Fin (d+1):=⟨i.val-K,by omega⟩
   change _=B b j.val
   by_cases he:i.val=K
   ·have hb:b.val=0:=by dsimp [b]; omega
    simp only [A,he,if_true,foldA,B,g,hb,aEntry,s,Int.ofNat_lt,mul_one,one_mul]
    simp [d]
   ·have hb:b.val≠ 0:=by dsimp [b]; omega
    have hA:A i=fun τ=> ZnN d M b.val*ZnM d M b.val (2*τ+1) hd hM:=by
     funext τ
     unfold A
     rw [if_neg he,Zod,if_neg hi]
    rw [hA,Zob hd hM (show b.val≤ d by omega)]
    simp only [B,g,aEntry,if_neg hb,Int.ofNat_lt]
 have he:2*(Zoe k hn).det=(stack F G).det:=
  (Zlj s d M (by unfold M; omega) (by unfold M; omega) A).symm.trans (congrArg Matrix.det hf)
 refine he.trans ((Zlq k (m:=d+1) (by omega) a B).trans ?_)
 have hg:(∏ i,g i)=∏ a:Fin d,ZnN d M (a.val+1):=by
  rw [Fin.prod_univ_succ]
  simp [g]
 have hB:(Matrix.of fun i j:Fin (d+1)=> B i (dOmit k j.val)).det=
   (∏ i,g i)*(Zqv k hn hd).det:=Matrix.det_mul_column g (Zqv k hn hd)
 rw [hB,hg]
 simp only [Zoh,a,s,M,K,d,mul_assoc]
def Zoj {n:ℕ} (k:Fin (n+1)→ ℕ) (d:ℕ):ℤ:=
 ((Zaa k:ℤ)+1)*d.choose 2+(Zaa k:ℤ)*d -
  ∑ i:Fin (n+1),(i.val.choose 2:ℤ)*k i
lemma Zok {n:ℕ} (k:Fin (n+1)→ ℕ):
  (-1:Zao)^(∑ i:Fin (n+1),(i.val-1)*k i)*(-1)^(∑ i:Fin (n+1),i.val*k i)=
   (-1)^Zaa k*(-1)^k 0:=by
 have he:(∑ i:Fin (n+1),i.val*k i)=
   (∑ i:Fin (n+1),(i.val-1)*k i)+∑ i:Fin n,k i.succ:=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun i:Fin (n+1)=> (i.val-1)*k i)]
  simp [add_mul,Finset.sum_add_distrib]
 rw [he,pow_add,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
  Zaa,Fin.sum_univ_succ,pow_add,mul_right_comm,← mul_pow]
 simp
lemma Zol {n:ℕ} (k:Fin (n+1)→ ℕ) (d:ℕ):
  (Zaa k:ℤ)*d.choose 2-(∑ i:Fin (n+1),((i.val-1).choose 2:ℤ)*k i)+
   (∑ i:Fin (Zaa k),(1-dPivot k i.val))=
  (∑ r:Fin (Zaa k+d),-(r.val:ℤ))+1*k 0+Zoj k d:=by
 have hc (m:ℕ):(∑ i:Fin m,(i.val:ℤ))=m.choose 2:=by
  rw [← Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun i:ℕ=> i),Finset.sum_range_id,Nat.choose_two_right]
 have he:(∑ i:Fin (n+1),((i.val-1).choose 2:ℤ)*k i)+
   ((∑ i:Fin (n+1),i.val*k i:ℕ):ℤ)+k 0=
   (∑ i:Fin (n+1),(i.val.choose 2:ℤ)*k i)+Zaa k:=by
  unfold Zaa
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.add_sub_cancel,Nat.zero_sub,
   Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_succ,Nat.cast_add,Nat.cast_zero,
   Nat.cast_sum,Nat.cast_mul,zero_mul,add_mul,one_mul,Finset.sum_add_distrib]
  ring
 simp only [dPivot,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,nsmul_eq_mul,mul_one,Finset.sum_neg_distrib,hc,← Nat.cast_sum,Zlr,Zoj]
 have h:=ZdK (Zaa k+d)
 rw [Nat.cast_add] at h
 linarith only [he,h,ZdK (Zaa k),ZdK d]
lemma Zom {n:ℕ} (k:Fin (n+1)→ ℕ) (d:ℕ):
  let s:=scale d
  let K:=Zaa k
  Zkz d s k*Zoh k d=
   dScale K d*(-qInt s 1)^k 0*
    (qInt s (Zoj k d)*∏ a:Fin d,ZnN d (K+n) (a.val+1)):=by
 simp only [Zkz,bitP,Nat.sub_zero,Zoh,dScale]
 rw [Zde,Zde,Zlr,neg_eq_neg_one_mul (qInt _ _),mul_pow,Zat]
 have h:=congrArg (qInt (scale d)) (Zol k d)
 rw [Zaq,Zaq,Zaq] at h
 have hs:=congrArg₂ (·*·) (Zok k) h
 linear_combination (∏ a:Fin d,ZnN d (Zaa k+n) (a.val+1))*hs
lemma Zon {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  let K:=Zaa k
  let d:=rowGap .typeA n
  let s:=scale d
  2*ZaJ s (ZjN .typeA k)=
   qInt s (Zoj k d)*ZeN d s 2*
    (∏ a:Fin d,ZnN d (K+n) (a.val+1))*(Zqv k hn hd).det:=by
 let K:=Zaa k
 let d:=rowGap .typeA n
 let s:=scale d
 have hs:0 < s:=by unfold s scale d; omega
 have hz:dScale K d*(-qInt s 1)^k 0≠ 0:=by
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
   (Finset.prod_ne_zero_iff.mpr fun _ _=> Zas _ _)) (pow_ne_zero _ (neg_ne_zero.mpr (Zas _ _)))
 dsimp only
 rw [ZkX .typeA k hd (ZkW hn hs k)]
 simp only [bitP,Nat.sub_zero]
 apply mul_left_cancel₀ hz
 rw [mul_left_comm _ 2,mul_left_comm _ (Zkz _ _ _*_),
  ← Zof k hn hd,mul_left_comm 2,
  Zoi k hn hd,mul_mul_mul_comm,Zom]
 dsimp only [K,s,d]
 ring
end TypeAReduction
section TypeABlocks
def aMix {d:ℕ} (n:ℕ) (A:Matrix (Fin (d+1)) (Fin (d+1)) Zao):
  Matrix (Fin (d+1)) (Fin (d+1)) Zao:=
 fun i j=> A i j-if 0 < i.val∧ i.val < n then A ⟨d-i.val,by omega⟩ j else 0
lemma Zqu {d n:ℕ} (hd:d+1=2*n) (A:Matrix (Fin (d+1)) (Fin (d+1)) Zao):
  (aMix n A).det=A.det:=by
 let T:Matrix (Fin (d+1)) (Fin (d+1)) Zao:=Matrix.of fun i j=>
  if 0 < i.val∧ i.val < n then if (⟨d-i.val,by omega⟩:Fin (d+1))=j then 1 else 0 else 0
 have h (i j:Fin (d+1)) (hij:j≤ i):T i j=0:=by
  simp only [T,Matrix.of_apply,Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)
 have hu:(1-T).IsUpperTriangular:=by
  intro i j hij
  change j < i at hij
  simp [hij.ne',h _ _ hij.le]
 have he:aMix n A=(1-T)*A:=by
  rw [Matrix.sub_mul,Matrix.one_mul]
  ext i j:1
  by_cases hi:0 < i.val∧ i.val < n <;> simp only [aMix,Matrix.sub_apply,Matrix.mul_apply,
   T,Matrix.of_apply,hi,ite_false] <;> simp
 rw [he,Matrix.det_mul,Matrix.det_of_isUpperTriangular hu]
 simp [h _ _ le_rfl]
def aTop {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  Matrix (Fin n) (Fin n) Zao:=
 Matrix.of fun i j=>
  let d:=rowGap .typeA n
  let R (b:ℕ):=ZnM d (Zaa k+n) b (2*(dOmit k j.val:ℤ)+1) hd (by omega)
  R (if i.val=0 then d else i.val) -
   if 0 < i.val∧ i.val < n then R (d-i.val) else 0
def Zqw (n d M:ℕ):Matrix (Fin n) (Fin n) Zao:=
 Matrix.of fun i j=>
  let h:=2*((M:ℤ)+j.val)+1
  if n+i.val=d then 1+qInt (scale d) (d*((M:ℤ)-(M+j.val)))
  else ZnW d M h ((n:ℤ)+i.val)+ZnW d M h ((d:ℤ)-(n+i.val))
lemma Zoq {n d M:ℕ} (hd:0 < d) (hM:0 < M) (hdn:d+1=2*n)
  (b τ:ℕ) (hb:0 < b) (hb':b < n) (hτ:M≤ τ):
  aEntry hd hM b τ-(if 0 < b∧ b < n then aEntry hd hM (d-b) τ else 0)=0:=by
 have h₁:b < d:=by omega
 have h₂:d-b < d:=by omega
 have h₃:d-b≠ 0:=by omega
 simp only [aEntry,if_neg hb.ne',if_neg h₃,if_neg (not_lt.mpr hτ),if_pos h₁,if_pos h₂,
  Nat.cast_sub h₁.le,sub_sub_cancel,if_pos (And.intro hb hb')]
 ring
set_option maxHeartbeats 600000 in
lemma Zqx {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  (Zqv k hn hd).det=-((aTop k hn hd).det*
   (Zqw n (rowGap .typeA n) (Zaa k+n)).det):=by
 let d:=rowGap .typeA n
 let M:=Zaa k+n
 have hM:0 < M:=by unfold M; omega
 have hdn:d+1=2*n:=ZnT hn
 let σ:=Equiv.swap (0:Fin (d+1)) (Fin.last d)
 let A:=(aMix n (Zqv k hn hd)).submatrix σ id
 let e:Fin n ⊕ Fin n ≃ Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
 let L (i:Fin n):=e (Sum.inl i)
 let R (i:Fin n):=e (Sum.inr i)
 have hl (i:Fin n):(L i).val=i.val:=rfl
 have hr (i:Fin n):(R i).val=n+i.val:=rfl
 have hlo (i:Fin n):dOmit k (L i).val < M:=by
  rw [hl]
  have:=Zln k i
  unfold ZkY at this
  unfold M
  omega
 have hhi (j:Fin n):dOmit k (R j).val=M+j.val:=by
  rw [hr,Zlo k _ (by omega),← add_assoc]
 have hu (i:Fin n) (j:Fin (d+1)):
   A (L i) j=aEntry hd hM (if i.val=0 then d else i.val) (dOmit k j.val) -
    if 0 < i.val∧ i.val < n then aEntry hd hM (d-i.val) (dOmit k j.val) else 0:=by
  have hne:L i≠ Fin.last d:=by rw [Ne,Fin.ext_iff,hl,Fin.val_last]; omega
  have hz:L i=0↔ i.val=0:=by rw [Fin.ext_iff,hl,Fin.val_zero]
  simp only [A,Matrix.submatrix_apply,id_eq,σ,Equiv.swap_apply_def,hz,if_neg hne]
  by_cases hi:i.val=0
  ·simp only [hi,if_true,aMix,Zqv,Matrix.of_apply,Fin.val_last,
    if_neg (by omega:¬ (0 < d∧ d < n)),lt_self_iff_false,false_and,if_false]
  ·simp only [if_neg hi,aMix,Zqv,Matrix.of_apply,hl,d,M]
 have h11 (i j:Fin n):A (L i) (L j)=aTop k hn hd i j:=by
  rw [hu]
  have hp:(if i.val=0 then d else i.val)≠ 0:=by split <;> omega
  have hq:d-i.val≠ 0:=by omega
  simp only [aEntry,if_neg hp,if_neg hq,if_pos (hlo j)]
  simp only [hl,aTop,Matrix.of_apply,d,M]
 have h12 (i:Fin n) (j:Fin n):A (L i) (R j)=0:=by
  rw [hu,hhi]
  by_cases hi:i.val=0
  ·simp only [hi,if_true,aEntry,if_neg (show d≠ 0 by omega),
    if_neg (show ¬ M+j.val < M by omega),if_neg (show ¬ d < rowGap .typeA n by unfold d; omega),lt_self_iff_false,false_and,if_false,sub_zero]
  ·rw [if_neg hi]
   exact Zoq hd hM hdn _ _ (by omega) i.isLt (by omega)
 have h22 (i j:Fin n):A (R i) (R j)=Zqw n d M i j:=by
  have hz:R i≠ 0:=by rw [Ne,Fin.ext_iff,hr,Fin.val_zero]; omega
  have he:R i=Fin.last d↔ n+i.val=d:=by rw [Fin.ext_iff,hr,Fin.val_last]
  simp only [A,Matrix.submatrix_apply,id_eq,σ,Equiv.swap_apply_def,if_neg hz,he]
  by_cases hi:n+i.val=d
  ·simp only [if_pos hi,aMix,Zqv,Matrix.of_apply,Fin.val_zero,lt_self_iff_false,
    false_and,if_false,sub_zero,aEntry,if_true,Zqw,hhi,M,d,if_neg (show ¬ Zaa k+n+j.val < Zaa k+n by omega),
    Nat.cast_add]
  ·simp only [if_neg hi,aMix,Zqv,Matrix.of_apply,hr i,aEntry,Zqw,hhi,
    if_neg (by omega:¬ (0 < n+i.val∧ n+i.val < n)),sub_zero,
    if_neg (by omega:n+i.val≠ 0),if_neg (show ¬ M+j.val < Zaa k+n by unfold M; omega),
    if_pos (show n+i.val < rowGap .typeA n by unfold d at*; omega),Nat.cast_add]
   rfl
 have he:A.submatrix e e=
   Matrix.fromBlocks (aTop k hn hd) 0 (A.submatrix R L) (Zqw n d M):=by
  apply Matrix.ext
  intro i j
  cases i <;> cases j
  ·exact h11 _ _
  ·exact h12 _ _
  ·rfl
  ·exact h22 _ _
 have ha:A.det=- (Zqv k hn hd).det:=by
  unfold A σ
  rw [Matrix.det_permute,Zqu hdn,Equiv.Perm.sign_swap (by
   rw [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last]; omega)]
  simp
 rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks_zero₁₂] at ha
 exact (neg_eq_iff_eq_neg.mp ha.symm)
end TypeABlocks
section TypeATop
lemma Zos (d b:ℕ) (hd:0 < d) (l:ℕ):
  ZnH d b hd l=(b:ℤ)+d*l:=rfl
def aSign (r:ℤ):Zao:=HahnSeries.C (ZqH .typeA r)
lemma Zot (r:ℤ):aSign (r-1)=-aSign r:=by
 simp only [aSign,ZqH,true_and]
 split_ifs <;> first | omega | simp
lemma Zou (l:ℕ):aSign l=(-1:Zao)^l:=by
 induction l with
 | zero=> simp [aSign,ZqH]
 | succ l ih=>
  have h:=Zot (l+1)
  rw [add_sub_cancel_right,ih] at h
  rw [Nat.cast_succ,pow_succ,mul_neg_one,h,neg_neg]
lemma Zov (l:ℕ):aSign (Int.negSucc l)=-(-1:Zao)^l:=by
 rw [← Zou]
 simp only [aSign,ZqH,true_and,Int.negSucc_eq]
 split_ifs <;> first | omega | simp
def altZ (d M j:ℕ) (h:ℤ) (hd:0 < d):Zld ℤ:=
 HahnSeries.SummableFamily.smulFamily (ZqH .typeA)
  (Zlf (12*(2*(M:ℤ)+1)) (-(12*(d:ℤ)*h)) (by omega) (ZnG d j hd))
lemma Zow (d M j:ℕ) (h:ℤ) (hd:0 < d) (r:ℤ):
  altZ d M j h hd r=aSign r*ZnW d M h (j+d*r):=by
 change ZqH .typeA r • qInt 1 (12*(2*(M:ℤ)+1)*((j:ℤ)+d*r)^2+
  -(12*(d:ℤ)*h)*((j:ℤ)+d*r))=_
 simp only [aSign,ZqH,true_and,ZnW,neg_mul,← sub_eq_add_neg]
 split <;> simp
lemma Zox (F:Zld ℕ):(-F).hsum=-F.hsum:=by
 rw [← zero_sub F,HahnSeries.SummableFamily.hsum_sub,HahnSeries.SummableFamily.hsum_zero,zero_sub]
lemma Zoy {d M j:ℕ} (h:ℤ) (hd:0 < d) (hM:0 < M) (hj:j < d):
  (altZ d M j h hd+altZ d M j (-h) hd).hsum=
   if j=0 then -2*ZnM d M d h hd hM else
    ZnM d M j h hd hM-ZnM d M (d-j) h hd hM:=by
 let F (b:ℕ):=ZnK d M h hM (ZnH d b hd)
 have ha (r:ℤ):(altZ d M j h hd+altZ d M j (-h) hd) r=
   aSign r*gaussA d M h ((j:ℤ)+d*r):=by
  simp only [HahnSeries.SummableFamily.add_apply,Zow,gaussA,ZnW,mul_neg,neg_mul,
   sub_neg_eq_add,mul_add (aSign r)]
 rw [Zls _ (F j) (-(F (d-j))) (fun l=> by
  rw [ha,Zou]; simp only [F,ZnL,Zos])
  (fun l=> by
   rw [ha,Zov,HahnSeries.SummableFamily.neg_apply]
   have he:(j:ℤ)+d*Int.negSucc l=-ZnH d (d-j) hd l:=by
    simp [Zos,Nat.cast_sub hj.le,Int.negSucc_eq]
    ring
   simp only [F,ZnL,he,gaussA,neg_sq,mul_neg,neg_mul,sub_neg_eq_add,
    ← sub_eq_add_neg,add_comm]),Zox]
 by_cases hz:j=0
 ·subst j
  have he:(F 0).hsum=F 0 0+(-(F d)).hsum:=by
   apply Zep
   intro l
   have hidx:ZnH d 0 hd (l+1)=ZnH d d hd l:=by
    simp [Zos]
    ring
   simp [F,ZnL,hidx,pow_succ]
  have h0:F 0 0=2:=by
   simp [F,ZnL,Zos,gaussA,Zap]
   norm_num
  rw [he,h0,Nat.sub_zero,if_pos rfl,ZnM,if_pos rfl,Zox]
  unfold F
  ring
 ·simp [F,ZnM,hz,hj.ne,show d-j≠ d by omega,sub_eq_add_neg]
lemma Zoz {d M j:ℕ} (hd:0 < d) (h:ℤ) (F:Zld ℤ)
  (c:Zao) (he:∀ r,let z:=(j:ℤ)+d*r
   c*F r=aSign r*(ZnW d M h z-ZnW d M h (d-z))):
  c*F.hsum=(altZ d M j h hd+altZ d M j (-h) hd).hsum:=by
 let e:ℤ ≃ ℤ:=Equiv.addRight 1
 have hf:c • F=altZ d M j h hd+
   HahnSeries.SummableFamily.Equiv e (altZ d M j (-h) hd):=by
  apply HahnSeries.SummableFamily.ext
  intro r
  have hs:(c • F) r=c*F r:=HahnSeries.of_symm_smul_of_eq_mul
  rw [hs,he,HahnSeries.SummableFamily.add_apply]
  change _=altZ _ _ _ _ _ r+altZ _ _ _ _ _ (r-1)
  rw [Zow,Zow,Zot,neg_mul,← sub_eq_add_neg,mul_sub]
  congr 2
  unfold ZnW
  congr 1
  ring
 rw [← HahnSeries.SummableFamily.hsum_smul,hf,HahnSeries.SummableFamily.hsum_add,
  HahnSeries.SummableFamily.hsum_equiv,HahnSeries.SummableFamily.hsum_add]
lemma qRat_A (d H:ℕ) (z:ℤ):
  qRat (scale d) ((H:ℚ)*z)=qInt 1 (24*(d:ℤ)*H*z):=by
 have he:(scale d:ℚ)*((H:ℚ)*z)=((24*(d:ℤ)*H*z:ℤ):ℚ):=by
  unfold scale
  push_cast
  ring
 simp only [qRat,qInt,he,Int.floor_intCast,Nat.cast_one,one_mul]
def ZoA (d M j:ℕ):=qInt 1 (12*(2*(M:ℤ)+1)*((j:ℤ)^2-d*j))
def ZoB (d n H:ℕ):=qInt 1 (24*(d:ℤ)*H*(n-1))
lemma ZoC {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (i j:Fin n) (r:ℤ):
  let d:=rowGap .typeA n
  let M:=Zaa k+n
  let z:=(j.val:ℤ)+d*r
  let h:=2*(dOmit k i.val:ℤ)+1
  ZoA d M j.val*ZoB d n (ZkY k i)*ZrG .typeA (scale d) k i j r=
   aSign r*(ZnW d M h z-ZnW d M h (d-z)):=by
 let d:=rowGap .typeA n
 let M:=Zaa k+n
 have hm:ZrE .typeA k=2*M+1:=by simp [ZrE,M]; omega
 have hu:(dOmit k i.val:ℤ)=M-(ZkY k i:ℤ):=by
  have:=Zln k i
  unfold M
  omega
 have hd:(d:ℤ)=2*(n:ℤ)-1:=by have:=ZnT hn; unfold d; omega
 have hq:=Int.mul_ediv_cancel' (Int.even_mul_pred_self r).two_dvd
 dsimp only
 simp only [ZrG,ZkZ,show Family.typeA≠ .typeD by decide,if_false,if_true,
  sub_zero,hm,qRat_A,hu,ZoA,ZoB,aSign,ZnW,← sub_eq_add_neg,
  ← show d=rowGap .typeA n from rfl,← show M=Zaa k+n from rfl]
 rw [ZnR (scale d),mul_assoc (HahnSeries.C _),mul_left_comm _ (HahnSeries.C _)]
 apply congrArg (HahnSeries.C _*·)
 rw [← mul_assoc,mul_sub (_:Zao)]
 simp only [← Zaq,ZqF,Zlc,scale]
 congr 2 <;> push_cast <;> rw [hd] <;>
  linear_combination (12*(2*(n:ℤ)-1)^2*(2*(M:ℤ)+1))*hq
def aEnd {n:ℕ} (i:Fin n):Zao:=if i.val=0 then -2 else 1
lemma ZoD {n:ℕ} (hn:1≤ n):(∏ i:Fin n,aEnd i)=-2:=by
 let a:Fin n:=⟨0,by omega⟩
 have ha (i:Fin n):i.val=0↔ i=a:=by rw [Fin.ext_iff]
 simp [aEnd,ha]
lemma Zsa {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n)
  (i j:Fin n):
  let d:=rowGap .typeA n
  let M:=Zaa k+n
  let s:=scale d
  let h:=ZrH .typeA (by simpa [ZkA] using hn)
   (show 0 < s by unfold s scale d; omega) k i j
  aEnd j*aTop k hn hd j i=ZoA d M j.val*ZoB d n (ZkY k i)*
   ZbW (ZrG .typeA s k i j) h.1 h.2:=by
 let d:=rowGap .typeA n
 let M:=Zaa k+n
 have hdn:d+1=2*n:=ZnT hn
 have hj:j.val < d:=by omega
 let H:=2*(dOmit k i.val:ℤ)+1
 let h:=ZrH .typeA (by simpa [ZkA] using hn)
   (show 0 < scale d by unfold scale d; omega) k i j
 let F:Zld ℤ:=⟨ZrG .typeA (scale d) k i j,h.1,h.2⟩
 let c:=ZoA d M j.val*ZoB d n (ZkY k i)
 change _=c*F.hsum
 rw [Zoz (j:=j.val) hd H F c (ZoC k hn i j),
  Zoy _ hd (show 0 < M by unfold M; omega) hj]
 simp only [aTop,Matrix.of_apply,aEnd,H,M]
 by_cases h0:j.val=0
 ·simp [h0]
 ·simp [h0,Nat.pos_of_ne_zero h0,j.isLt]
def Zsb {n:ℕ} (k:Fin (n+1)→ ℕ) (d:ℕ) (i:Fin n):=
 qInt 1 (24*(d:ℤ)*ZkY k i*i.val)
lemma Zsc {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  let d:=rowGap .typeA n
  let s:=scale d
  (-2)*(aTop k hn hd).det=
   (∏ j:Fin n,ZoA d (Zaa k+n) j.val)*(∏ i:Fin n,Zsb k d i)*
   ZrI (s:=s) .typeA (by simpa [ZkA] using hn) (by unfold s scale; omega) k:=by
 let d:=rowGap .typeA n
 let s:=scale d
 have hr:ZkA .typeA n:=by simpa [ZkA] using hn
 have hs:0 < s:=by unfold s scale d; omega
 let A:=Matrix.of fun i j:Fin n=> ZbW (ZrG .typeA s k i j)
  (ZrH .typeA hr hs k i j).1 (ZrH .typeA hr hs k i j).2
 let v (j:Fin n):=ZoA d (Zaa k+n) j.val
 let w (i:Fin n):=ZoB d n (ZkY k i)
 let z (i:Fin n):=qRat s (ZkZ .typeA k i*(n-i.val-1:ℕ))
 have hw (i:Fin n):w i=Zsb k d i*z i:=by
  have he:((n-i.val-1:ℕ):ℤ)=(n:ℤ)-i.val-1:=by omega
  unfold w ZoB Zsb z s ZkZ
  rw [if_neg (show Family.typeA≠ .typeD by decide),sub_zero,show ((n-i.val-1:ℕ):ℚ)=(((n-i.val-1:ℕ):ℤ):ℚ) by simp,qRat_A,← Zaq,he]
  congr 1
  ring
 have he:(Matrix.of fun i j=> aEnd i*aTop k hn hd i j)=
   Matrix.of fun i j=> v i*(w j*A.transpose i j):=by
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply,Matrix.of_apply,← mul_assoc]
  exact Zsa k hn hd j i
 change _=(∏ j,v j)*(∏ i,Zsb k d i)*((∏ i,z i)*A.det)
 rw [← ZoD hn,← Matrix.det_mul_column,he]
 refine (Matrix.det_mul_column v (Matrix.of fun i j=> w j*A.transpose i j)).trans ?_
 rw [Matrix.det_mul_row,Matrix.det_transpose]
 simp_rw [hw]
 rw [Finset.prod_mul_distrib]
 ring
end TypeATop
section TypeABottom
open Polynomial
lemma Zqy {n d:ℕ} (hd:d+1=2*n) (M:ℕ) (i j:Fin n):
  let s:=scale d
  Zqw n d M i j=ZoA d M (n+i.val)*((qInt s (-(n:ℤ)*j.val)*aLead j.val)*
   (aPoly s j.val).eval (point s 1 i.val)):=by
 let s:=scale d
 let b:ℤ:=n+(i.val:ℤ)
 let h:ℤ:=2*((M:ℤ)+j.val)+1
 have hd':(d:ℤ)=2*n-1:=by omega
 have hp:qInt s (-(i.val:ℤ))*qInt s (1+i.val:ℕ)=qInt s 1:=by
  rw [← Zaq]; congr 1; omega
 have he:Zqw n d M i j=ZnW d M h b+ZnW d M h (d-b):=by
  rw [Zqw,Matrix.of_apply]
  dsimp only
  split
  ·have hb:b=d:=by unfold b; omega
   rw [hb,sub_self,show ZnW d M h 0=1 by simp [ZnW,Zap],add_comm,
    ZnR (scale d)]
   unfold ZnW h scale
   congr 2
   push_cast
   ring
  ·rfl
 dsimp only
 rw [he,point,mul_assoc (qInt _ _),Zlu s _ _ _ hp,Zat,Zat,
  mul_add (qInt _ _),mul_add (ZoA _ _ _)]
 simp only [ZoA,ZnW,← Zaq,s,ZnR (scale d),b,h]
 unfold scale
 congr 2 <;> push_cast <;> rw [hd'] <;> ring
lemma Zqz {n d:ℕ} (hn:1≤ n) (hd:d+1=2*n) (M:ℕ):
  let s:=scale d
  (Zqw n d M).det=(∏ i:Fin n,ZoA d M (n+i.val))*
   ((qInt s (∑ j:Fin n,-(n:ℤ)*j.val)*2)*aV s n):=by
 let s:=scale d
 let P (i:Fin n):=aPoly s i.val
 let v (i:Fin n):=point s 1 i.val
 let A:=Matrix.of fun i j=> (P j).eval (v i)
 let w (j:Fin n):=qInt s (-(n:ℤ)*j.val)*aLead j.val
 let r (i:Fin n):=ZoA d M (n+i.val)
 have ha:A.det=aV s n:=by
  rw [show A.det=(Matrix.vandermonde v).det from
   (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v P
    (fun i=> (Zlt s i.val).2) (fun i=> (Zlt s i.val).1)).symm,Matrix.det_vandermonde]
  have he (i:Fin n):Finset.Ioi i=Finset.univ.filter (i < ·):=by ext; simp
  simp only [he,aV,ZeF,v]
 have hw:(∏ j,w j)=qInt s (∑ j:Fin n,-(n:ℤ)*j.val)*2:=by
  have he (i:Fin n):i.val=0↔ i=⟨0,hn⟩:=by rw [Fin.ext_iff]
  simp only [w,Finset.prod_mul_distrib,Zde,aLead,he,Finset.prod_ite_eq',Finset.mem_univ,if_true]
 have he:Zqw n d M=Matrix.of fun i j=> r i*(w j*A i j):=
  Matrix.ext (Zqy hd M)
 rw [he]
 refine (Matrix.det_mul_column r (Matrix.of fun i j=> w j*A i j)).trans ?_
 rw [Matrix.det_mul_row,ha,hw]
end TypeABottom
section TypeAFactors
def dDen (s d:ℕ):=
 ∏ a:Fin d,((1-qInt s (a.val+1:ℕ))*(1-qInt s (2*((a.val+1:ℕ):ℤ))))
lemma ZoJ (s d:ℕ):
  dDen s d*ZeF (fun i:Fin d=> point s 2 i.val)=
   qInt s (∑ i:Fin d,-(i.val:ℤ)*i.val)*dPack s 1 d:=by
 rw [← Zlv]
 congr 1
 apply Finset.prod_congr rfl
 intro i _
 simp [dUnit,ZbX,add_comm,mul_add]
lemma ZoK {s:ℕ} (hs:0 < s) (a:ℕ):
  ZaC s a 2*ZaC s (a+1) 2=ZaC s a 1:=by
 have hp:ZaB s a 1=ZaB s a 2*ZaB s (a+1) 2:=by
  have h (m:ℕ):ZaA s a 1 (2*m)=
    ZaA s a 2 m*ZaA s (a+1) 2 m:=by
   unfold ZaA
   rw [Zlw,Finset.prod_mul_distrib]
   simp only [one_mul,show ∀ i,a+(2*i+1)=a+1+2*i by intro i; omega]
  apply PowerSeries.ext
  intro l
  rw [← ZaE hs (by decide) (show l+1≤ 2*(l+1) by omega),h,
   PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij=> ?_
  have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [ZaE hs (by decide) (by omega),ZaE hs (by decide) (by omega)]
 unfold ZaC
 rw [hp,map_mul]
lemma aV_eq (s m:ℕ):
  aV s (m+1)=qInt s (∑ i:Fin (m+1),-(i.val:ℤ)*i.val)*dPack s 1 m:=by
 induction m with
 | zero=>
  have he:(Finset.univ:Finset (Fin 1)).filter ((0:Fin 1) < ·)=∅:=by
   ext i
   simp [show i=0 by omega]
  rw [aV,ZeF,Fin.prod_univ_succ]
  simp [he,dPack,Zap]
 | succ m ih=>
  unfold aV at*
  rw [ZeH,Fin.sum_univ_castSucc,Zaq]
  simp only [Fin.val_castSucc,Fin.val_last,ZeQ]
  rw [ih,show dPack s 1 (m+1)=dPack s 1 m*ZbX s 1 (1+1+2*m) from Finset.prod_range_succ _ _,
   show 1+1+2*m=(m+1)+(m+1) by omega,Zca s 1 (m+1) (m+1),
   show (1:ℤ)+(m+1:ℕ)=(1+(m+1):ℕ) by omega]
  ring
lemma ZoL {s d n:ℕ} (hs:0 < s) (hd:d+1=2*n):
  dPack s 1 d=dPack s 1 (n-1)*ZaC s 1 1^n*ZeL d s 2:=by
 let f (a:ℕ):=ZaC s (2+d+a) 2
 have he:ZeL d s 2=(∏ a∈ Finset.range (2*n),f a)⁻¹:=by
  simp [ZeL,f,hd]
 have hz:(∏ a∈ Finset.range (2*n),f a)≠ 0:=
  Finset.prod_ne_zero_iff.mpr fun a _=> ZaH hs (by omega)
 have hx (i:ℕ):ZbX s 1 (1+1+2*((n-1)+i))*(f (2*i)*f (2*i+1))=ZaC s 1 1:=by
  unfold f
  rw [← Nat.add_assoc _ (2*i) 1,ZoK hs,
   show 2+d+2*i=1+(1+1+2*((n-1)+i)) by omega,Zlx hs]
 have hsplit:dPack s 1 d=dPack s 1 (n-1)*
   ∏ i∈ Finset.range n,ZbX s 1 (1+1+2*((n-1)+i)):=by
  unfold dPack
  rw [show d=(n-1)+n by omega,Finset.prod_range_add]
 rw [he,← div_eq_mul_inv,eq_div_iff hz,Zlw,hsplit,mul_assoc,← Finset.prod_mul_distrib]
 simp only [hx,Finset.prod_const,Finset.card_range]
end TypeAFactors
section TypeAFinish
lemma ZoM {n d:ℕ} (k:Fin (n+1)→ ℕ) (hd:d+1=2*n):
  Zoj k d+(∑ i:Fin n,(ZkY k i:ℤ)*i.val)+
   (1-((Zaa k+n:ℕ):ℤ))*((d.choose 2:ℤ)+d)+
   (∑ i:Fin n,-(n:ℤ)*i.val)+aSq n=aSq d:=by
 have hD:(d:ℤ)=2*n-1:=by omega
 have h:=ZdK d
 have e:=Zly d
 rw [hD] at h e
 unfold Zoj
 rw [Nat.cast_add,hD]
 apply mul_left_cancel₀ (by decide:(6:ℤ)≠ 0)
 linear_combination 6*(Zlz k)+3*(2-(n:ℤ))*h+2*Zly n-e
lemma ZoN {d n:ℕ} (hd:d+1=2*n) (M:ℕ):
  (∏ i:Fin d,ZnN d M (i.val+1))*
   ((∏ i:Fin n,ZoA d M i.val)*∏ i:Fin n,ZoA d M (n+i.val))=
   qInt (scale d) ((1-(M:ℤ))*((d.choose 2:ℤ)+d))/dDen (scale d) d:=by
 have he (m:ℕ) (hm:m=n+n):(∏ i:Fin m,ZoA d M i.val)=
   (∏ i:Fin n,ZoA d M i.val)*∏ i:Fin n,ZoA d M (n+i.val):=by
  subst m
  exact Zkm (fun i:Fin (n+n)=> ZoA d M i.val)
 rw [← he (d+1) (by omega),Fin.prod_univ_succ,Fin.val_zero,show ZoA d M 0=1 by simp [ZoA,Zap],
  one_mul,← Finset.prod_mul_distrib]
 have h (i:Fin d):ZnN d M (i.val+1)*ZoA d M i.succ.val=
   qInt (scale d) ((1-(M:ℤ))*(i.val+1:ℕ))/
    ((1-qInt (scale d) (i.val+1:ℕ))*(1-qInt (scale d) (2*((i.val+1:ℕ):ℤ)))):=by
  rw [ZnN,ZoA,Fin.val_succ,div_mul_eq_mul_div,← Zaq,
   ZnR (scale d) ((1-(M:ℤ))*(i.val+1:ℕ))]
  congr 2
  unfold scale
  push_cast
  ring
 simp_rw [h]
 rw [Finset.prod_div_distrib,Zde,← Finset.mul_sum]
 have hs:(∑ i:Fin d,((i.val+1:ℕ):ℤ))=(d.choose 2:ℤ)+d:=by
  rw [← Nat.cast_sum,Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i:ℕ=> i),
   Finset.sum_range_id,Nat.choose_two_right]
  simp
 rw [hs]
 rfl
lemma ZoO {d n:ℕ} (k:Fin (n+1)→ ℕ) (hd:d+1=2*n) (hs:0 < scale d):
  let M:=Zaa k+n
  let s:=scale d
  qInt s (Zoj k d)*(∏ i:Fin n,Zsb k d i)*
   ((∏ i:Fin d,ZnN d M (i.val+1))*
    ((∏ i:Fin n,ZoA d M i.val)*∏ i:Fin n,ZoA d M (n+i.val)))*
   qInt s (∑ j:Fin n,-(n:ℤ)*j.val)*aV s n*ZeN d s 2*ZaC s 1 1^n=1:=by
 intro M s
 let u:=∑ i:Fin n,(ZkY k i:ℤ)*i.val
 let v:=(1-(M:ℤ))*((d.choose 2:ℤ)+d)
 let w:=∑ j:Fin n,-(n:ℤ)*j.val
 let V:=ZeF (fun i:Fin d=> point s 2 i.val)
 have hu:(∏ i:Fin n,Zsb k d i)=qInt s u:=by
  rw [← Zde]
  apply Finset.prod_congr rfl
  intro i _
  unfold Zsb s
  rw [ZnR (scale d)]
  unfold scale
  congr 1
  push_cast
  ring
 have hv:aV s n=qInt s (aSq n)*dPack s 1 (n-1):=by
  cases n with
  | zero=> omega
  | succ m=> exact aV_eq s m
 have hz:dDen s d*V≠ 0:=by
  apply mul_ne_zero _ (ZeP hs (by decide))
  exact Finset.prod_ne_zero_iff.mpr fun i _=>
   mul_ne_zero (Zav hs (by omega)) (Zav hs (by omega))
 rw [ZoN hd M,hu,hv,ZeN]
 calc
  _=(qInt s (Zoj k d+u+v+w+aSq n)*
    (dPack s 1 (n-1)*ZaC s 1 1^n*ZeL d s 2))/(dDen s d*V):=by
   simp only [Zaq,div_eq_mul_inv,mul_inv_rev,u,v,w,V,s]
   ring
  _=1:=by
   apply (div_eq_iff hz).mpr
   rw [one_mul,← ZoL hs hd,ZoM k hd]
   exact (ZoJ s d).symm
lemma ZoP {n:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ) (hd:0 < rowGap .typeA n):
  let s:=scale (rowGap .typeA n)
  ZaJ s (ZjN .typeA k)*(ZnF .typeA*Znw .typeA s n)=
   ZrI (s:=s) .typeA (by simpa [ZkA] using hn) (by unfold s scale; omega) k:=by
 let d:=rowGap .typeA n
 let M:=Zaa k+n
 let s:=scale d
 have hdn:=ZnT hn
 have hs:0 < s:=by unfold s scale d; omega
 let A:=ZrI (s:=s) .typeA (by simpa [ZkA] using hn) hs k
 let T:=∏ i:Fin n,ZoA d M i.val
 let B:=∏ i:Fin n,ZoA d M (n+i.val)
 let U:=∏ i:Fin n,Zsb k d i
 let G:=∏ i:Fin d,ZnN d M (i.val+1)
 let W:=qInt s (∑ j:Fin n,-(n:ℤ)*j.val)
 let P:=ZaC s 1 1^n
 let Q:=qInt s (Zoj k d)
 change ZaJ s (ZjN .typeA k)*(2*P)=A
 rw [mul_left_comm,← mul_assoc,Zon k hn hd,Zqx k hn hd,Zqz hn hdn M]
 have ht:(-2)*(aTop k hn hd).det=T*U*A:=Zsc k hn hd
 have hc:Q*U*(G*(T*B))*W*aV s n*ZeN d s 2*P=1:=ZoO k hdn hs
 change Q*ZeN d s 2*G*(-((aTop k hn hd).det*(B*(W*2*aV s n))))*P=A
 linear_combination Q*ZeN d s 2*G*B*W*aV s n*P*ht+A*hc
end TypeAFinish
lemma ZqG {d n:ℕ} (hd:0 < d) (j:Fin n) (m:ℤ):
  {r:ℤ | ZqF d j r=m}.Finite:=by
 let B:=2*m+((j.val:ℤ)+1)^2+1
 apply (Set.finite_Icc (-B) B).subset
 intro r hr
 change ZqF d j r=m at hr
 apply abs_le.mp
 have hh:=Znz hd j r 0
 simpa only [B,zero_add,mul_zero,one_mul,hr] using hh
def ZqI {n:ℕ} (kind:Family):PowerSeries (ZlC n):=
 let d:=rowGap kind n
 let f:Matrix (Fin n) (Fin n) (PowerSeries (ZlC n)):=fun i j=>
  PowerSeries.mk fun N=> ∑ᶠ r:ℤ,if ZqF d j r=N then
   (algebraMap ℚ (ZlC n) (ZqH kind r))*
   (xPower i (Zlc d j r)+if kind=.typeA then -xPower i (1-Zlc d j r)
    else xPower i (-Zlc d j r)) else 0
 (∏ i:Fin n,PowerSeries.C (xPower i ((n:ℤ)-i.val-1)))*f.det
def ZoS {R:Type} [CommRing R] (x xinv:R):PowerSeries R:=
 Zaz (fun j=> 1-PowerSeries.C x*PowerSeries.X^j)*
 Zaz (fun j=> 1-PowerSeries.C xinv*PowerSeries.X^(j+1))
def ZoT (n:ℕ) (kind:Family):PowerSeries (ZlC n):=
 (if kind=.typeA then ∏ i:Fin n,ZoS (xPower i 1) (xPower i (-1)) else 1)*
  Zla (fun i j=>
   ZoS (xPower i 1*xPower j (-1)) (xPower i (-1)*xPower j 1)*
   ZoS (xPower i 1*xPower j 1) (xPower i (-1)*xPower j (-1)))
section GradedEval
def ZqJ {n:ℕ} (i:Fin n) (sgn:ℤ):Ex n→+ℤ where
 toFun e:=sgn*e i
 map_add' e f:=by simp only [Pi.add_apply,mul_add]
 map_zero':=mul_zero _
lemma ZqK {n:ℕ} (f:PS n)
  (h:∀ i:Fin n,∃ B C,∃ hm:ZlT 2 (ZqJ i (-1)) f B,
   ∃ hp:ZlT 2 (ZqJ i 1) f C,ZlW hm=ZlW hp):
  ∃ s:PowerSeries ℚ,f=PowerSeries.map (algebraMap ℚ (ZlC n)) s:=by
 have hz:∀ e:Ex n,e≠ 0→ ∀ a,(PowerSeries.coeff a f).coeff e=0:=by
  intro e he a
  by_contra ha
  have hex:∃ a,(PowerSeries.coeff a f).coeff e≠ 0:=⟨a,ha⟩
  let k:=Nat.find hex
  obtain ⟨i,hi⟩:∃ i,e i≠ 0:=by
   by_contra! hn
   exact he (funext hn)
  obtain ⟨B,C,hm,hp,hmp⟩:=h i
  let v (b:ℤ):=if b < 0 then 0 else (PowerSeries.coeff b.toNat f).coeff e
  have hv₀:v k≠ 0:=by simpa [v] using Nat.find_spec hex
  have hv_lt (b:ℤ) (hb:b < k):v b=0:=by
   unfold v
   split_ifs with hneg
   ·rfl
   ·by_contra hne
    have:=Nat.find_min' hex (m:=b.toNat) hne
    omega
  have hv (b:ℤ):v b=v (b-e i):=by
   have heq:=congrArg (fun z:LS n=> (z.coeff (2*b+ZqJ i (-1) e)).coeff e) hmp
   rw [ZlY hm b e (by decide)] at heq
   have hu:2*b+ZqJ i (-1) e=2*(b-e i)+ZqJ i 1 e:=by
    change 2*b+(-1)*e i=2*(b-e i)+1*e i
    ring
   rw [hu,ZlY hp _ _ (by decide)] at heq
   exact heq
  apply hv₀
  rcases lt_or_gt_of_ne hi with hi | hi
  ·have hstep:=hv ((k:ℤ)+e i)
   rw [add_sub_cancel_right] at hstep
   exact hstep.symm.trans (hv_lt _ (by omega))
  ·exact (hv k).trans (hv_lt _ (by omega))
 refine ⟨PowerSeries.mk fun a=> (PowerSeries.coeff a f).coeff 0,?_⟩
 apply PowerSeries.ext
 intro a
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro e
 rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
 change (PowerSeries.coeff a f).coeff e=
  (AddMonoidAlgebra.single 0 ((PowerSeries.coeff a f).coeff 0)).coeff e
 by_cases he:e=0
 ·subst e; simp
 ·simp [hz e he a,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,he,Ne.symm he]
lemma ZqL {n:ℕ} {F W U:PS n} {D:ZlC n}
  (hD:D≠ 0) (hF:PowerSeries.C D∣ F) (hW:W=PowerSeries.C D*U)
  (hU0:PowerSeries.coeff 0 U=1) (hW0:W≠ 0)
  (hU:∀ i:Fin n,ZlT 2 (ZqJ i (-1)) U 0∧
   ZlT 2 (ZqJ i 1) U 0)
  (hshift:∀ i:Fin n,∃ a b c d:ℤ,
   ∃ FL:ZlT 2 (ZqJ i (-1)) F a,
   ∃ FR:ZlT 2 (ZqJ i 1) F b,
   ∃ WL:ZlT 2 (ZqJ i (-1)) W c,
   ∃ WR:ZlT 2 (ZqJ i 1) W d,
   ∃ k:LS n,k≠ 0∧ ZlW FR=k*ZlW FL∧ ZlW WR=k*ZlW WL):
  ∃ scalar:PowerSeries ℚ,F=PowerSeries.map (algebraMap ℚ (ZlC n)) scalar*W:=by
 obtain ⟨G,hg⟩:=hF
 let f:=U.invOfUnit 1*G
 have hf:U*f=G:=by
  rw [show U*f=(U*U.invOfUnit 1)*G by simp [f,mul_assoc],
   PowerSeries.mul_invOfUnit _ _ (by simpa only [Units.val_one,PowerSeries.coeff_zero_eq_constantCoeff_apply] using hU0),one_mul]
 have hF':F=f*W:=by rw [hW,hg,← hf]; ring
 suffices hs:∃ s,f=PowerSeries.map (algebraMap ℚ (ZlC n)) s by
  obtain ⟨s,hs⟩:=hs
  exact ⟨s,hF'.trans (congrArg (·*W) hs)⟩
 apply ZqK
 intro i
 obtain ⟨a,b,c,d,FL,FR,WL,WR,k,hk,hFK,hWK⟩:=hshift i
 obtain ⟨B,hB⟩:=Zml D hD (hg ▸ FL)
 obtain ⟨C,hC⟩:=Zml D hD (hg ▸ FR)
 let fL:=Zmm (hU i).1 hU0 (hf.symm ▸ hB)
 let fR:=Zmm (hU i).2 hU0 (hf.symm ▸ hC)
 refine ⟨B,C,fL,fR,?_⟩
 have hFL:ZlW FL=ZlW fL*ZlW WL:=by
  cases hF'
  exact Zmd fL WL FL
 have hFR:ZlW FR=ZlW fR*ZlW WR:=by
  cases hF'
  exact Zmd fR WR FR
 have hWR:ZlW WR≠ 0:=by
  intro he
  have h0:ZlT 2 (ZqJ i 1) 0 0:=by intro a; simp [ZlR]
  have hE:ZlW h0=0:=by
   unfold ZlW
   rw [← HahnSeries.SummableFamily.hsum_zero]
   congr 1
   exact HahnSeries.SummableFamily.ext fun a=> by change ZlR _ _ 0 a=0; simp [ZlR]
  exact hW0 (ZlZ WR h0 (by decide) (he.trans hE.symm))
 apply mul_right_cancel₀ hWR
 rw [← hFR,hFK,hFL,hWK]
 ring
end GradedEval
section ZeroA
open Finset
lemma ZoX {s m:ℕ} (hs:0 < s) (hm:0 < m):
  (∏ a∈ range m,ZaC s (a+1) m)=ZaC s 1 1:=by
 have hf (N:ℕ):(∏ a∈ range m,ZaA s (a+1) m N)=
   ZaA s 1 1 (m*N):=by
  induction N with
  | zero=> simp [ZaA]
  | succ N ih=>
   unfold ZaA at*
   simp only [prod_range_succ _ N,prod_mul_distrib,ih,Nat.mul_succ m N,
    prod_range_add _ (m*N) m,one_mul]
   congr 1
   apply prod_congr rfl
   intro a _
   rw [show a+1+m*N=1+(m*N+a) by omega]
 unfold ZaC
 rw [← map_prod]
 congr 1
 apply PowerSeries.ext
 intro l
 suffices h:ZlA l (∏ a∈ range m,ZaB s (a+1) m)=
   ZlA l (ZaB s 1 1) from ZlB.mp h l le_rfl
 have he (a:ℕ):ZlA l (ZaB s (a+1) m)=
   ZlA l (ZaA s (a+1) m (l+1)):=
  ZlB.mpr fun _ hi=> (ZaE hs hm (Nat.succ_le_succ hi)).symm
 simp only [map_prod,he]
 rw [← map_prod,hf]
 exact ZlB.mpr fun _ hi=> ZaE hs one_pos
  ((Nat.succ_le_succ hi).trans (Nat.le_mul_of_pos_left _ hm))
lemma ZrU {n:ℕ} (f:ℕ→ Zao) (i:Fin n):
  f (n-i.val)*(∏ j∈ univ.filter (i < ·),
   f (n-i.val-(n-j.val))*f (n-i.val+(n-j.val)))=
  (∏ a∈ range (n-i.val-1),f (2*a+2))*(∏ a∈ range (n-i.val),f (2*a+1)):=by
 let h:=n-i.val-1
 have H:n-i.val=h+1:=by unfold h; omega
 have u:(∏ j∈ univ.filter (i < ·),f (n-i.val-(n-j.val)))=
   ∏ a∈ range h,f (a+1):=by
  refine prod_bij (fun j _=> j.val-i.val-1) ?_ ?_ ?_ ?_
  ·simp only [mem_filter,mem_univ,true_and,mem_range,Fin.lt_def]; omega
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; apply Fin.ext; omega
  ·intro a ha
   refine ⟨⟨i.val+1+a,by simp at ha; omega⟩,by simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; omega,by simp; omega⟩
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; congr 1; omega
 have v:(∏ j∈ univ.filter (i < ·),f (n-i.val+(n-j.val)))=
   ∏ a∈ range h,f (h+1+a+1):=by
  refine prod_bij (fun j _=> n-j.val-1) ?_ ?_ ?_ ?_
  ·simp only [mem_filter,mem_univ,true_and,mem_range,Fin.lt_def]; omega
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; apply Fin.ext; omega
  ·intro a ha
   simp at ha
   refine ⟨⟨n-a-1,by omega⟩,by simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; omega,by simp; omega⟩
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; congr 1; omega
 have p:=prod_range_add (fun a=> f (a+1)) (h+1) h
 rw [show h+1+h=2*h+1 by omega,prod_range_succ,Zlw,prod_mul_distrib,
  prod_range_succ _ h] at p
 rw [prod_mul_distrib,u,v,H,prod_range_succ (fun a=> f (2*a+1))]
 change f (h+1)*_=(∏ a∈ range h,f (2*a+2))*_
 convert p.symm using 1 <;> ring
lemma ZoZ {n:ℕ} (f:ℕ→ Zao) (i:Fin n)
  (hf:∀ a < n,f (2*a+1)=f (2*(n-1-a)+2)):
  (∏ a∈ range (n-i.val-1),f (2*a+2))*
   (∏ a∈ range (n-i.rev.val),f (2*a+1))=∏ a∈ range n,f (2*a+2):=by
 let h:=n-i.val-1
 have h1:n-i.rev.val=i.val+1:=by simp only [Fin.val_rev]; omega
 have h2:h+(i.val+1)=n:=by unfold h; omega
 have p:=prod_range_add (fun a=> f (2*a+2)) h (i.val+1)
 rw [h2] at p
 rw [h1,p,← prod_range_reflect (fun a=> f (2*a+1))]
 congr 1
 apply prod_congr rfl
 intro a ha
 simp only [mem_range] at ha
 rw [hf _ (by omega)]
 congr 1
 omega
lemma Zpa {s:ℕ} (hs:0 < s) (n:ℕ):
  ZaC s (2*n+1) (2*n+1)*
  (∏ a∈ range n,ZaI s (2*a+2) (2*n+1))=ZaC s 1 1:=by
 rw [← ZoX hs (show 0 < 2*n+1 by omega),prod_range_succ,Zlw,
  prod_mul_distrib,← prod_range_reflect (fun a=> ZaC s (2*a+1) (2*n+1)) n,
  mul_comm _ (ZaC s _ _)]
 congr 1
 rw [mul_comm (∏ _∈ _,_:Zao),← prod_mul_distrib]
 apply prod_congr rfl
 intro a ha
 simp only [mem_range] at ha
 rw [ZaI,show 2*n+1-(2*a+2)=2*(n-1-a)+1 by omega]
lemma Zpb {n s:ℕ} (hs:0 < s):
  Znv .typeA s (fun _:Fin (n+1)=> 0)=Znw .typeA s n:=by
 let f:=fun a=> ZaI s a (2*n+1)
 have hf (a:ℕ) (ha:a < n):f (2*a+1)=f (2*(n-1-a)+2):=by
  simp only [f,ZaI,show 2*n+1-(2*a+1)=2*(n-1-a)+2 by omega,
   show 2*n+1-(2*(n-1-a)+2)=2*a+1 by omega]
  exact mul_comm _ _
 simp only [Znv,Znw,Zla,if_true,
  show Family.typeA≠ .typeD by decide,if_false,Nat.sub_zero,ZkY,
  ite_self,sum_const_zero,zero_add,ZrE,Zaa,mul_zero,add_zero]
 rw [mul_assoc,← prod_mul_distrib]
 simp_rw [ZrU (fun a=> ZaI s a (2*n+1))]
 rw [prod_mul_distrib]
 rw [← Equiv.prod_comp Fin.revPerm (fun i:Fin n=> ∏ a∈ range (n-i.val),f (2*a+1)),
  ← prod_mul_distrib]
 simp only [Fin.revPerm_apply,f]
 simp_rw [fun i=> ZoZ (fun a=> ZaI s a (2*n+1)) i hf]
 simp only [prod_const,
  card_univ,Fintype.card_fin,← mul_pow,Zpa hs]
end ZeroA
section ProjectA
variable {n:ℕ}
def ZqM (i j:Fin n):PowerSeries (ZlC n):=
 let d:=rowGap .typeA n
 PowerSeries.mk fun N=> ∑ᶠ r:ℤ,if ZqF d j r=N then
  algebraMap ℚ (ZlC n) (ZqH .typeA r)*
   (xPower i (Zlc d j r)+-xPower i (1-Zlc d j r)) else 0
lemma ZqN (i j:Fin n) (N:ℕ) (hd:0 < rowGap .typeA n):
  let d:=rowGap .typeA n
  PowerSeries.coeff N (ZqM i j)=
  ∑ r∈ (ZqG hd j N).toFinset,
   algebraMap ℚ (ZlC n) (ZqH .typeA r)*
    (xPower i (Zlc d j r)-xPower i (1-Zlc d j r)):=by
 dsimp only [ZqM]
 rw [PowerSeries.coeff_mk]
 let S:=(ZqG hd j N).toFinset
 rw [finsum_eq_sum_of_support_subset _ (s:=S)]
 ·refine Finset.sum_congr rfl fun r hr=> ?_
  rw [if_pos (show ZqF _ j r=↑N from (ZqG hd j N).mem_toFinset.mp hr)]
  simp only [sub_eq_add_neg]
 ·intro r hr
  simp only [Function.mem_support,ne_eq] at hr
  exact (ZqG hd j N).mem_toFinset.mpr (by by_contra h; exact hr (if_neg h))
lemma ZqO (i j l:Fin n) (v:Fin n→ ℤ) (c:ZlC n)
  (h:∀ e,ZlH i v (xPower i e-xPower i (1-e))=
   c*ZlH i v (xPower j e-xPower j (1-e))):
  PowerSeries.map (ZlH i v) (ZqM i l)=
   PowerSeries.C c*PowerSeries.map (ZlH i v) (ZqM j l):=by
 have hd:0 < rowGap .typeA n:=by have:=i.isLt; simp [gapP]; omega
 apply PowerSeries.ext
 intro N
 rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_map,PowerSeries.coeff_map,
  ZqN _ _ _ hd,ZqN _ _ _ hd,map_sum,map_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun r _=> ?_
 rw [map_mul,map_mul,mul_left_comm c]
 exact congrArg (_*·) (h _)
lemma ZqP (a:AIndex n) (ha:a∈ rootsA n):
  PowerSeries.map (ZlH a.1 (rootA a)).toRingHom (ZqI (n:=n) .typeA)=0:=by
 let M:Matrix (Fin n) (Fin n) (PowerSeries (ZlC n)):=ZqM
 change PowerSeries.map _ ((∏ i:Fin n,PowerSeries.C (xPower i ((n:ℤ)-i.val-1)))*M.det)=_
 rw [map_mul,RingHom.map_det]
 apply mul_eq_zero_of_right
 rcases a with ⟨i,_ | ⟨j,b⟩⟩
 ·apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  have h (e:ℤ):ZlH i (rootA ⟨i,none⟩) (xPower i e)=1:=by
   have ho:ZlG i (rootA ⟨i,none⟩) (Pi.single i e)=0:=by
    funext u
    by_cases he:u=i <;> simp [ZlG,rootA,he]
   rw [xPower,ZlD,ZlI,ho]
   rfl
  exact (ZqO i i l (rootA ⟨i,none⟩) 0 (by intro e; rw [map_sub,h,h]; ring)).trans
   (by rw [map_zero,zero_mul])
 ·have hij:i < j:=by simpa [rootsA] using ha
  obtain ⟨c,hc⟩:=Zmt i j hij b
  let P:=M.map (PowerSeries.map (ZlH i (rootA ⟨i,some (j,b)⟩)).toRingHom)
  have he:P i=PowerSeries.C c • P j:=funext fun l=> ZqO i j l _ c hc
  change P.det=0
  calc
   _=(P.updateRow i (P i)).det:=by rw [Matrix.updateRow_eq_self]
   _=0:=by rw [he,Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero hij.ne',mul_zero]
lemma ZqQ (n:ℕ):
  PowerSeries.C (denomA n)∣ ZqI (n:=n) .typeA:=by
 apply ZlO
 intro N
 refine ZlN (rootsA n) Sigma.fst rootA _ ?_ Zmq
 intro a ha
 simpa only [PowerSeries.coeff_map,map_zero] using!
  congrArg (PowerSeries.coeff N) (ZqP a ha)
end ProjectA
section TailA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ}
def tailA (v:Ex n) (b:ℕ):=Zaz fun j=> eFacA v (j+b)
def ZqY (v:Ex n) (b l:ℕ):=∏ j∈ range l,eFacA v (j+b)
lemma ZqZ (v:Ex n) (b:ℕ) {a l:ℕ} (h:a < l):
  coeff a (ZqY v b l)=coeff a (tailA v b):=by
 induction l with
 | zero=> omega
 | succ l ih=>
  by_cases ha:a < l
  ·unfold ZqY at*
   rw [prod_range_succ,eFacA,mul_sub,mul_one,← mul_assoc,map_sub,
    PowerSeries.coeff_mul_X_pow',if_neg (by omega),sub_zero,ih ha]
  ·rw [show l=a by omega,tailA,Zaz,PowerSeries.coeff_mk]
   rfl
lemma Zra (v:Ex n) (b:ℕ):
  tailA v b=eFacA v b*tailA v (b+1):=by
 apply PowerSeries.ext
 intro a
 rw [← ZqZ v b (show a < a+1+1 by omega),ZqY,prod_range_succ',zero_add]
 simp only [show ∀ j,j+1+b=j+(b+1) by intro j; omega]
 rw [mul_comm,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
 refine sum_congr rfl fun p hp=> ?_
 have he:=HasAntidiagonal.mem_antidiagonal.mp hp
 rw [← ZqZ v (b+1) (show p.2 < a+1 by omega)]
 rfl
def Zrb (v:Ex n):=ZoS (ZlD v) (ZlD (-v))
def unitA (n:ℕ):=∏ a∈ rootsA n,(tailA (rootA a) 1*tailA (-rootA a) 1)
lemma Zrc (v:Ex n):
  Zrb v=C (1-ZlD v)*(tailA v 1*tailA (-v) 1):=by
 change tailA v 0*tailA (-v) 1=_
 rw [Zra v 0,eFacA,pow_zero,mul_one,map_sub,map_one,mul_assoc]
lemma Zpm (n:ℕ):
  ZoT n .typeA=∏ a∈ rootsA n,Zrb (rootA a):=by
 rw [Zmn]
 simp only [ZoT,if_true,Zrb,neg_add,← Pi.single_neg,
  neg_neg,ZlF,xPower]
lemma Zpn (n:ℕ):ZoT n .typeA=C (denomA n)*unitA n:=by
 simp only [Zpm,Zrc,prod_mul_distrib,denomA,map_prod,unitA]
lemma Zpo (n:ℕ):coeff 0 (unitA n)=1:=by
 have h (v:Ex n):PowerSeries.constantCoeff (tailA v 1)=1:=by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,tailA,Zaz,PowerSeries.coeff_mk]
  simp [eFacA]
 simp [unitA,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_prod,h]
lemma Zpp (n:ℕ):ZoT n .typeA≠ 0:=by
 rw [Zpn]
 apply mul_ne_zero
 ·exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr (Zmr n)
 ·intro he
  have h:=Zpo n
  rw [he,map_zero] at h
  exact zero_ne_one h
lemma Zpq (a:AIndex n) (ha:a∈ rootsA n) (i:Fin n):
  -1≤ rootA a i∧ rootA a i≤ 1:=by
 by_cases hi:i≤ a.1
 ·rw [Zmo a ha i hi]
  split <;> omega
 have he:i≠ a.1:=by omega
 rcases a with ⟨j,_ | ⟨k,b⟩⟩
 ·simp [rootA,show i≠ j from he]
 ·have hj:j < k:=by simpa [rootsA] using ha
  by_cases h:i=k <;> cases b <;> simp [rootA,show i≠ j from he,h,hj.ne']
variable {m:ℤ} {w:Ex n→+ℤ}
lemma Zrd (v:Ex n) (b l:ℕ) (hb:0 < b) (hm:2≤ m)
  (hv:1-m≤ w v):ZlT m w (ZqY v b l) 0:=by
 apply Zmv
 intro j _
 apply Zmw
 push_cast
 nlinarith [show (1:ℤ)≤ b by omega]
lemma Zre (v:Ex n) (b:ℕ) (hb:0 < b) (hm:2≤ m)
  (hv:1-m≤ w v):ZlT m w (tailA v b) 0:=by
 intro a
 have h:=Zrd v b (a+1) hb hm hv a
 unfold ZlR at*
 rw [ZqZ v b (lt_add_one a)] at h
 exact h
lemma Zpt (i:Fin n) (u:ℤ) (hu:u=-1∨ u=1):
  ZlT 2 (ZqJ i u) (unitA n) 0:=by
 apply Zmv
 intro a ha
 have hr:=Zpq a ha i
 apply Zmc (B:=0) (C:=0) <;> apply Zre _ _ one_pos (by decide) <;>
  rcases hu with rfl | rfl <;> simp [ZqJ] <;> omega
end TailA
section ImagesA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ} {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {x y:LS n}
lemma Zrf (m:ℤ) (w:Ex n→+ℤ) (v:Ex n) (b:ℕ)
  (hb:0 < b) (hm:2≤ m) (hv:1-m≤ w v) (u:ℤ):
  (ZlW (Zre v b hb hm hv)).coeff u=
   (∏ j∈ range (u.toNat+1),(1-axM (m*((j+b:ℕ):ℤ)+w v) v)).coeff u:=by
 have he:=Zmx (x:=ZlW (Zrd v b (u.toNat+1) hb hm hv))
  (f:=ZqY v b (u.toNat+1)) ⟨_,_,rfl⟩
  (ZmB _ _ _ (fun j _=> ZmG m w v (j+b)))
 rw [← he,ZmH,ZmH]
 apply sum_congr rfl
 intro a ha
 rw [ZlR,ZlR,ZqZ v b (mem_range.mp ha)]
end ImagesA
section ShiftThetaA
open PowerSeries (C)
variable {n:ℕ} {l r:Ex n→+ℤ} {v:Ex n}
lemma Zrg {a b:ℕ} (ha:0 < a) (hb:0 < b)
  (hl:-1≤ l v) (hr:-1≤ r v) (h:2*(a:ℤ)+l v=2*b+r v):
  ∃ z,gImg 2 l (tailA v a) z∧ gImg 2 r (tailA v b) z:=by
 have L:=Zre v a ha (show (2:ℤ)≤ 2 by decide) hl
 have R:=Zre v b hb (show (2:ℤ)≤ 2 by decide) hr
 refine ⟨ZlW L,⟨_,L,rfl⟩,_,R,?_⟩
 apply HahnSeries.ext
 funext u
 rw [Zrf 2 r v b hb le_rfl hr,Zrf 2 l v a ha le_rfl hl]
 have hh (j:ℕ):2*((j+b:ℕ):ℤ)+r v=2*((j+a:ℕ):ℤ)+l v:=by omega
 simp_rw [hh]
lemma Zrh (hl:l v=-1) (hr:r v=1):
  ∃ z,gImg 2 l (tailA v 1) ((1-axM 1 v)*z)∧ gImg 2 r (tailA v 1) z:=by
 obtain ⟨z,L,R⟩:=Zrg (v:=v) (l:=l) (r:=r) (a:=2) (b:=1)
  (by decide) one_pos (by omega) (by omega) (by omega)
 refine ⟨z,?_,R⟩
 rw [Zra]
 have h:=ZmG 2 l v 1
 rw [hl,show (2:ℤ)*↑(1:ℕ)+-1=1 by decide] at h
 exact Zmy h L
lemma Zri (hl:l v=-1) (hr:r v=1):
  gShift l r (Zrb v) (-axM 1 (-v)):=by
 obtain ⟨z,L,R⟩:=Zrh hl hr
 obtain ⟨y,R',L'⟩:=Zrh (l:=r) (r:=l) (v:=-v) (by rw [map_neg,hr])
  (by rw [map_neg,hl,neg_neg])
 have hl':=ZmI l v
 have hr':=ZmI r v
 rw [hl] at hl'
 rw [hr] at hr'
 rw [Zrc]
 refine ⟨_,Zmy hl' (Zmy L L'),?_⟩
 have hi:-axM 1 (-v)*(1-axM (-1) v)=1-axM 1 (-v):=by
  rw [ZmE,mul_sub,mul_one,ZmC,neg_add_cancel,add_neg_cancel,ZmD]
  rw [neg_sub]
 rw [← mul_assoc (-axM 1 (-v)),hi]
 convert Zmy hr' (Zmy R R') using 1
 ac_rfl
lemma Zrj (hl:l v=1) (hr:r v=-1):
  gShift l r (Zrb v) (-axM (-1) v):=by
 obtain ⟨z,R,L⟩:=Zri hr hl
 refine ⟨_,L,?_⟩
 rw [← mul_assoc,ZmF,ZmC,neg_add_cancel,add_neg_cancel,ZmD,one_mul]
 exact R
lemma Zrk (hl:l v=0) (hr:r v=0):
  gShift l r (Zrb v) 1:=by
 have h (u:Ex n) (hu:l u=0) (hu':r u=0):=
  Zrg (v:=u) (l:=l) (r:=r) one_pos one_pos (by omega) (by omega) (by omega)
 obtain ⟨x,L,R⟩:=h v hl hr
 obtain ⟨y,L',R'⟩:=h (-v) (by simp [hl]) (by simp [hr])
 rw [Zrc]
 refine ⟨_,Zmy (ZmI l v) (Zmy L L'),?_⟩
 rw [one_mul,hl,← hr]
 exact Zmy (ZmI r v) (Zmy R R')
end ShiftThetaA
section WeylA
open Finset
variable {n:ℕ} {l r:Ex n→+ℤ} {f g:PS n} {x y:LS n}
lemma ZpA {R:Type} [CommMonoid R] (i:Fin n) (x y:R):
  Zla (fun j k=> (if j=i then x else 1)*(if k=i then y else 1))=
   x^(n-1-i.val)*y^i.val:=by
 have he (j:Fin n):univ.filter (j < ·)=Ioi j:=by ext; simp
 have hh:univ.filter (·< i)=Iio i:=by ext; simp
 simp only [Zla,he,prod_mul_distrib,prod_const,Fin.card_Ioi,
  prod_ite_eq',mem_Ioi,ite_pow,one_pow]
 rw [if_pos (mem_univ _),← prod_filter,hh,prod_const,Fin.card_Iio]
lemma ZpB (i j k:Fin n) (h:j < k):
  gShift (ZqJ i (-1)) (ZqJ i 1)
   (Zrb (Pi.single j 1+Pi.single k (-1))*
    Zrb (Pi.single j 1+Pi.single k 1))
   ((if j=i then axisA i 2 (-2) else 1)*(if k=i then axisA i 0 (-2) else 1)):=by
 by_cases hj:j=i
 ·subst j
  rw [if_pos rfl,if_neg h.ne',mul_one]
  have he:axisA i 2 (-2)=
    -axM 1 (-(Pi.single i 1+Pi.single k (-1)))*-axM 1 (-(Pi.single i 1+Pi.single k 1)):=by
   rw [ZmF,ZmC]
   unfold axisA
   congr 1
   funext u
   by_cases hu:u=i <;> by_cases hv:u=k <;> simp [hu,hv,h.ne,h.ne']
  rw [he]
  apply ZmJ <;> apply Zri <;> simp [ZqJ,h.ne]
 by_cases hk:k=i
 ·subst k
  rw [if_pos rfl,if_neg hj,one_mul]
  have he:axisA i 0 (-2)=
    -axM (-1) (Pi.single j 1+Pi.single i (-1))*-axM 1 (-(Pi.single j 1+Pi.single i 1)):=by
   rw [ZmF,ZmC]
   unfold axisA
   congr 1
   funext u
   by_cases hu:u=i <;> by_cases hv:u=j <;> simp [hu,hv,h.ne,h.ne']
  rw [he]
  apply ZmJ
  ·apply Zrj <;> simp [ZqJ,h.ne']
  ·apply Zri <;> simp [ZqJ,h.ne']
 rw [if_neg hj,if_neg hk]
 apply ZmJ <;> apply Zrk <;> simp [ZqJ,Ne.symm hj,Ne.symm hk]
def ZpC (i:Fin n):=-axisA i ((rowGap .typeA n:ℤ)-2*i.val) (-(rowGap .typeA n:ℤ))
lemma ZpD (i:Fin n):
  gShift (ZqJ i (-1)) (ZqJ i 1) (ZoT n .typeA) (ZpC i):=by
 let a:=-axisA i 1 (-1)
 have eq:ZpC i=(∏ j,if j=i then a else 1)*
   Zla (fun j k=> (if j=i then axisA i 2 (-2) else 1)*(if k=i then axisA i 0 (-2) else 1)):=by
  rw [ZpA,prod_ite_eq',if_pos (mem_univ i),ZmM,ZmM,ZmL]
  unfold a ZpC
  rw [ZmE,ZmL]
  congr 2 <;> simp only [gapP,if_true] <;> omega
 rw [Zpm,Zmn,eq]
 apply ZmJ
 ·apply ZmK
  intro j _
  by_cases e:j=i
  ·subst j
   rw [if_pos rfl]
   unfold a axisA
   rw [Pi.single_neg]
   apply Zri <;> simp [ZqJ]
  ·rw [if_neg e]
   apply Zrk <;> simp [ZqJ,Ne.symm e]
 ·unfold Zla
  apply ZmK
  intro j _
  apply ZmK
  intro k hk
  exact ZpB i j k (mem_filter.mp hk).2
end WeylA
section SideA
open Finset
variable {n:ℕ}
def degA (j:Fin n) (r:ℤ):=ZqF (rowGap .typeA n) j r
lemma ZqR (j:Fin n):0 < rowGap .typeA n:=by
 have:=j.isLt
 simp [gapP]
 omega
lemma ZqS (j:Fin n) (r:ℤ):0≤ degA j r:=
 Zny j (by simp [gapP]; omega) r
def fiberA (j:Fin n) (a:ℕ):=(ZqG (ZqR j) j a).toFinset
lemma ZqT (j:Fin n) (r:ℤ) (a:ℕ):r∈ fiberA j a↔ degA j r=a:=
 (ZqG (ZqR j) j a).mem_toFinset
def sideA (i j:Fin n) (b:Bool):PS n:=
 PowerSeries.mk fun a=> ∑ r∈ fiberA j a,AddMonoidAlgebra.single
  (Pi.single i (expA j b r)) (ZqH .typeA r)
lemma ZqU (i j:Fin n):
  ZqM i j=sideA i j true-sideA i j false:=by
 apply PowerSeries.ext
 intro a
 rw [ZqN i j a (ZqR j),map_sub,sideA,sideA,PowerSeries.coeff_mk,
  PowerSeries.coeff_mk,← sum_sub_distrib]
 refine sum_congr rfl fun r _=> ?_
 change AddMonoidAlgebra.single 0 (ZqH .typeA r)*_=_
 simp only [expA,if_true,Bool.false_eq_true,if_false,mul_sub,xPower,ZlD,
  AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
def termA (m:ℤ) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool) (r:ℤ):LS n:=
 let v:=Pi.single i (expA j b r)
 HahnSeries.single (m*degA j r+w v) (AddMonoidAlgebra.single v (ZqH .typeA r))
lemma ZqV (m:ℤ) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool) (a:ℕ):
  ZlR m w (sideA i j b) a=∑ r∈ fiberA j a,termA m w i j b r:=by
 rw [ZlR,sideA,PowerSeries.coeff_mk,map_sum,Finset.mul_sum]
 refine sum_congr rfl fun r hr=> ?_
 rw [ZlP,tmono,HahnSeries.single_mul_single,one_mul,termA,
  (ZqT j r a).mp hr]
lemma ZqW {m:ℤ} (hm:2≤ m) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool):
  ∃ B:ℤ,∀ r,degA j r-B≤ m*degA j r+w (Pi.single i (expA j b r)):=by
 let d:ℤ:=rowGap .typeA n
 let c:=w (Pi.single i 1)
 let p:ℤ:=(j.val:ℤ)+1-n
 let T:=d*|c|
 refine ⟨(T+j.val+1)^2+1+(|p|+1)*|c|,fun r=> ?_⟩
 have hg:=Znz (ZqR j) j r T
 change (2*T+1)*|r|≤ 2*degA j r+(T+j.val+1)^2+1 at hg
 have hp:|expA j b r|≤ d*|r|+(|p|+1):=by
  have e:Zlc (rowGap .typeA n) j r=d*r+p:=by unfold Zlc d p; ring
  have h:=abs_add_le (d*r) p
  rw [abs_mul,abs_of_nonneg (show 0≤ d by unfold d; omega)] at h
  rw [expA,e]
  split
  ·omega
  ·have h':=abs_sub (1:ℤ) (d*r+p)
   rw [abs_one] at h'
   omega
 have ht:=mul_le_mul_of_nonneg_right hp (abs_nonneg c)
 rw [← abs_mul,add_mul,mul_right_comm d] at ht
 rw [ZmN]
 change degA j r-_≤ m*degA j r+expA j b r*c
 unfold T at*
 linarith [sq_nonneg (d*|c|+j.val+1),abs_nonneg r,neg_abs_le (expA j b r*c),mul_le_mul_of_nonneg_right hm (ZqS j r)]
lemma ZqX {m:ℤ} (hm:2≤ m) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool):
  ∃ z,gImg m w (sideA i j b) z∧
   ∀ u,z.coeff u=∑ᶠ r:ℤ,(termA m w i j b r).coeff u:=by
 obtain ⟨B,hB⟩:=ZqW hm w i j b
 have ht (r:ℤ):((degA j r-B:ℤ):WithTop ℤ)≤ (termA m w i j b r).orderTop:=
  (WithTop.coe_le_coe.mpr (hB r)).trans HahnSeries.orderTop_single_le
 have hb:ZlT m w (sideA i j b) B:=by
  intro a
  rw [ZqV,HahnSeries.le_orderTop_iff_forall]
  intro u hu
  rw [HahnSeries.coeff_sum]
  apply sum_eq_zero
  intro r hr
  have h:=ht r
  rw [(ZqT _ _ _).mp hr] at h
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le h)
 refine ⟨ZlW hb,⟨B,hb,rfl⟩,fun u=> ?_⟩
 let S:=range ((u+B).toNat+1)
 let V:=S.biUnion (fiberA j)
 have hmV (r:ℤ):r∈ V↔ (degA j r).toNat∈ S:=by
  simp only [V,mem_biUnion,ZqT]
  constructor
  ·rintro ⟨a,ha,e⟩
   simpa [e] using ha
  ·exact fun h=> ⟨_,h,(Int.toNat_of_nonneg (ZqS j r)).symm⟩
 have hS:{a:ℕ | (ZlV hb a).coeff u≠ 0} ⊆ ↑S:=by
  intro a ha
  have he:=WithTop.coe_le_coe.mp ((hb a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha))
  exact mem_range.mpr (by omega)
 have hV:Function.support (fun r=> (termA m w i j b r).coeff u) ⊆ ↑V:=by
  intro r hr
  have he:=WithTop.coe_le_coe.mp ((ht r).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hr))
  exact (hmV r).mpr (mem_range.mpr (by omega))
 unfold ZlW
 rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS,
  finsum_eq_sum_of_support_subset _ hV,← sum_fiberwise_of_maps_to
   (t:=S) (g:=fun r=> (degA j r).toNat) (fun r hr=> (hmV r).mp hr)]
 apply sum_congr rfl
 intro a ha
 have he:V.filter (fun r=> (degA j r).toNat=a)=fiberA j a:=by
  ext r
  rw [mem_filter,hmV,ZqT]
  have:=ZqS j r
  constructor
  ·intro h; omega
  ·intro h; simp [h,ha]
 change (ZlR m w (sideA i j b) a).coeff u=_
 rw [ZqV,HahnSeries.coeff_sum,he]
end SideA
section RowShiftA
variable {n:ℕ}
lemma ZpL (j:Fin n) (r:ℤ):
  degA j (r+1)=degA j r+(rowGap .typeA n:ℤ)*r+j.val:=by
 have h:(r+1)*(r+1-1)/2=r*(r-1)/2+r:=by
  rw [show (r+1)*(r+1-1)=r*(r-1)+r*2 by ring,Int.add_mul_ediv_right _ _ (by decide:(2:ℤ)≠ 0)]
 unfold degA ZqF
 rw [h]
 ring
def jumpA (b:Bool):ℤ:=if b then 1 else -1
lemma ZpM (j:Fin n) (b:Bool) (r:ℤ):
  -(rowGap .typeA n:ℤ)+expA j b (r+jumpA b)=expA j b r∧
  1+(2*degA j (r+jumpA b)-expA j b (r+jumpA b))=2*degA j r+expA j b r:=by
 have d:(rowGap .typeA n:ℤ)=2*n-1:=by have:=j.isLt; simp [gapP]; omega
 have h:=ZpL j (r+-1)
 rw [show r+-1+1=r by omega] at h
 cases b <;> simp only [jumpA,Bool.false_eq_true,if_false,if_true,expA,Zlc] <;>
  constructor <;> linarith [ZpL j r]
lemma ZpN (b:Bool) (r:ℤ):
  ZqH .typeA r=-ZqH .typeA (r+jumpA b):=by
 cases b <;> simp only [jumpA,ZqH,if_true,Bool.false_eq_true,if_false,true_and] <;>
  split_ifs <;> first | omega | norm_num
def ZpO (i:Fin n):=-axisA i 1 (-(rowGap .typeA n:ℤ))
lemma ZpP (i:Fin n):
  ZpO i=HahnSeries.single 1 (-xPower i (-(rowGap .typeA n:ℤ))):=by
 rw [HahnSeries.single_neg]
 rfl
lemma ZpQ (i j:Fin n) (b:Bool) (r:ℤ):
  termA 2 (ZqJ i 1) i j b r=
   ZpO i*termA 2 (ZqJ i (-1)) i j b (r+jumpA b):=by
 obtain ⟨he,hg⟩:=ZpM j b r
 rw [ZpP,termA,termA,HahnSeries.single_mul_single]
 have hu (a e:ℤ):ZqJ i a (Pi.single i e)=a*e:=by simp [ZqJ]
 simp only [hu,one_mul,neg_one_mul,← sub_eq_add_neg]
 rw [hg,xPower,ZlD,neg_mul,AddMonoidAlgebra.single_mul_single,
  ← Pi.single_add,he,one_mul,ZpN b r,AddMonoidAlgebra.single_neg]
lemma ZpR (i p j:Fin n) (b:Bool):
  gShift (ZqJ i (-1)) (ZqJ i 1) (sideA p j b)
   (if p=i then ZpO i else 1):=by
 obtain ⟨x,L,hx⟩:=ZqX (m:=2) le_rfl (ZqJ i (-1)) p j b
 obtain ⟨y,R,hy⟩:=ZqX (m:=2) le_rfl (ZqJ i 1) p j b
 refine ⟨x,L,?_⟩
 convert R using 1
 apply HahnSeries.ext
 funext u
 by_cases e:p=i
 ·subst p
  rw [if_pos rfl,ZpP,HahnSeries.coeff_single_mul,hx,hy,mul_finsum]
  rw [← finsum_comp_equiv (Equiv.addRight (jumpA b)) (f:=fun r=>
   -xPower i (-(rowGap .typeA n:ℤ))*(termA 2 (ZqJ i (-1)) i j b r).coeff (u-1))]
  apply congrArg finsum
  funext r
  rw [ZpQ,ZpP,HahnSeries.coeff_single_mul]
  rfl
 ·rw [if_neg e,one_mul,hx,hy]
  simp [termA,ZqJ,Ne.symm e]
lemma ZpS (i p j:Fin n):
  gShift (ZqJ i (-1)) (ZqJ i 1) (ZqM p j)
   (if p=i then ZpO i else 1):=by
 obtain ⟨x,L,R⟩:=ZpR i p j true
 obtain ⟨y,L',R'⟩:=ZpR i p j false
 rw [ZqU,sub_eq_add_neg]
 refine ⟨_,Zmz L (ZmO L'),?_⟩
 rw [mul_add]
 have h (x y:LS n):x*-y=-(x*y):=mul_neg x y
 rw [h]
 exact Zmz R (ZmO R')
end RowShiftA
section FactorizationA
open Finset
variable {n:ℕ} {m:ℤ} {w:Ex n→+ℤ}
lemma ZpT (i:Fin n):
  gShift (ZqJ i (-1)) (ZqJ i 1)
   (Matrix.of fun p j:Fin n=> ZqM p j).det (ZpO i):=by
 unfold gShift
 have h:=ZpS i
 unfold gShift at h
 choose A hA hB using h
 refine ⟨(Matrix.of A).det,ZmQ _ _ hA,?_⟩
 have e:=ZmQ (m:=2) (w:=ZqJ i 1) (Matrix.of fun p j=> ZqM p j)
  (Matrix.of fun p j=> (if p=i then ZpO i else 1)*Matrix.of A p j) hB
 rw [Matrix.det_mul_column (fun p=> if p=i then ZpO i else 1),prod_ite_eq',
  if_pos (mem_univ i)] at e
 exact e
lemma ZpU (i p:Fin n) (e:ℤ):
  gShift (ZqJ i (-1)) (ZqJ i 1) (PowerSeries.C (xPower p e))
   (if p=i then axisA i (2*e) 0 else 1):=by
 refine ⟨_,ZmR 2 (ZqJ i (-1)) p e,?_⟩
 have h:=ZmR 2 (ZqJ i 1) p e
 by_cases he:p=i
 ·subst p
  rw [if_pos rfl,ZmL,zero_add,
   show 2*e+ZqJ i (-1) (Pi.single i e)=ZqJ i 1 (Pi.single i e) by
    simp [ZqJ]; ring]
  exact h
 ·rw [if_neg he,one_mul,show ZqJ i (-1) (Pi.single p e)=ZqJ i 1 (Pi.single p e)
   by simp [ZqJ,Ne.symm he]]
  exact h
lemma ZpV (i:Fin n):
  gShift (ZqJ i (-1)) (ZqJ i 1) (ZqI (n:=n) .typeA)
   (ZpC i):=by
 have h:=ZmK (l:=ZqJ i (-1)) (r:=ZqJ i 1) univ
  (fun p:Fin n=> PowerSeries.C (xPower p ((n:ℤ)-p.val-1)))
  (fun p=> if p=i then axisA i (2*((n:ℤ)-p.val-1)) 0 else 1)
  (fun p _=> ZpU i p _)
 rw [prod_ite_eq',if_pos (mem_univ i)] at h
 have h':=ZmJ h (ZpT i)
 rw [ZpO,mul_comm _ (-axisA _ _ _),ZmE,ZmL,add_zero,
  show 1+2*((n:ℤ)-i.val-1)=(rowGap .typeA n:ℤ)-2*i.val by simp [gapP]; omega] at h'
 exact h'
lemma ZpW (n:ℕ):
  ∃ scalar:PowerSeries ℚ,ZqI (n:=n) .typeA=
   PowerSeries.map (algebraMap ℚ (ZlC n)) scalar*ZoT n .typeA:=by
 refine ZqL (Zmr n) (ZqQ n) (Zpn n) (Zpo n)
  (Zpp n) (fun i=> ⟨Zpt i _ (.inl rfl),Zpt i _ (.inr rfl)⟩) ?_
 intro i
 obtain ⟨x,⟨a,FL,hFL⟩,⟨b,FR,hFR⟩⟩:=ZpV i
 obtain ⟨y,⟨c,WL,hWL⟩,⟨d,WR,hWR⟩⟩:=ZpD i
 refine ⟨a,b,c,d,FL,FR,WL,WR,ZpC i,?_,by rw [hFL,hFR],by rw [hWL,hWR]⟩
 have h (a b:ℤ):axisA i a b≠ 0:=by
  intro he
  have hx:=ZmL i a b (-a) (-b)
  rw [he,zero_mul,add_neg_cancel,add_neg_cancel,axisA,Pi.single_zero,ZmD] at hx
  exact zero_ne_one hx
 exact neg_ne_zero.mpr (h _ _)
end FactorizationA
section SpecA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ}
variable {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {x y:Zao}
lemma ZrJ {s M a:ℕ} (hs:0 < s) (hM:2≤ M) (ha:0 < a)
  (v:Ex n) (hw:(s:ℤ)*M+w v=(s:ℤ)*a):
  specA ((s:ℤ)*M) w (tailA v 1) (ZaC s a M):=by
 have hm:(2:ℤ)≤ (s:ℤ)*M:=by exact_mod_cast (by nlinarith:2≤ s*M)
 have hv:1-(s:ℤ)*M≤ w v:=by
  have h:(0:ℤ) < (s:ℤ)*a:=by positivity
  omega
 have h:=Zre v 1 one_pos hm hv
 refine ⟨_,⟨0,h,rfl⟩,?_⟩
 apply HahnSeries.ext
 funext u
 rw [ZmV,Zrf _ w v 1 one_pos hm hv]
 rw [← ZmV,map_prod]
 have he (j:ℕ):ZmU n (1-axM ((s:ℤ)*M*((j+1:ℕ):ℤ)+w v) v)=
   HahnSeries.ofPowerSeries ℤ ℚ (1-X^(s*(a+M*j))):=by
  rw [map_sub,map_one,axM,ZlD,ZmW,map_sub,map_one (HahnSeries.ofPowerSeries ℤ ℚ),Znc]
  rw [show (s:ℤ)*M*((j+1:ℕ):ℤ)+w v=(↑(s*(a+M*j):ℕ):ℤ) by push_cast; linarith]
 simp_rw [he]
 rw [← map_prod]
 change (HahnSeries.ofPowerSeries ℤ ℚ (ZaA s a M (u.toNat+1))).coeff u=
  (HahnSeries.ofPowerSeries ℤ ℚ (ZaB s a M)).coeff u
 by_cases hu:u < 0
 ·rw [Znb _ _ hu,Znb _ _ hu]
 ·obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
   Int.toNat_natCast,ZaE hs (by omega) le_rfl]
lemma ZrK {s M a:ℕ} (hs:0 < s) (ha:0 < a) (hM:a < M)
  (v:Ex n) (hw:w v=(s:ℤ)*a):
  specA ((s:ℤ)*M) w (Zrb v) (ZaI s a M):=by
 have h1:=ZrJ (a:=a+M) (w:=w) (M:=M) hs (by omega) (by omega) v
  (by rw [hw]; push_cast; ring)
 have h2:=ZrJ (a:=M-a) (w:=w) (M:=M) hs (by omega) (by omega) (-v)
  (by rw [map_neg,hw,Nat.cast_sub hM.le]; ring)
 have h0:specA ((s:ℤ)*M) w (C (1-ZlD v)) (1-qInt s a):=by
  refine ⟨_,gImg_C _ w (1-ZlD v),?_⟩
  rw [map_sub (grade w),map_one,ZlD,ZlP,map_sub,map_one,ZmW,hw,qInt]
 rw [Zrc,ZaI,ZaG (a:=a) hs (by omega),mul_assoc]
 exact ZmY h0 (ZmY h1 h2)
end SpecA
section WeightsA
variable {n:ℕ}
lemma ZrL (k:Fin (n+1)→ ℕ) (i:Fin n):
  0 < ZkY k i∧ 2*ZkY k i < ZrE .typeA k:=by
 have h:(∑ j:Fin (n+1),if i.val < j.val then k j else 0)≤ Zaa k:=by
  apply Finset.sum_le_sum
  intro j _
  split <;> omega
 simp only [ZkY,ZrE,if_true]
 omega
def ZrM (s:ℕ) (k:Fin (n+1)→ ℕ):=
 let m:=ZrE .typeA k
 (∏ i,ZaI s (ZkY k i) m)*
  Zla (fun i j=> ZaI s (ZkY k i-ZkY k j) m*
   ZaI s (ZkY k i+ZkY k j) m)
lemma Zqb (s:ℕ) (k:Fin (n+1)→ ℕ):
  Znv .typeA s k=
   ZaC s (ZrE .typeA k) (ZrE .typeA k)^n*ZrM s k:=by
 simp only [Znv,ZrM,if_true,show Family.typeA≠ .typeD by decide,
  if_false,Nat.sub_zero,mul_assoc]
lemma ZrN {s:ℕ} (hs:0 < s) (k:Fin (n+1)→ ℕ):
  specA ((s:ℤ)*ZrE .typeA k) (wtA s k) (ZoT n .typeA) (ZrM s k):=by
 rw [Zpm,Zmn,ZrM]
 apply ZmY
 ·apply ZmZ
  intro i _
  have h:=ZrL k i
  exact ZrK hs h.1 (by omega) _ (by rw [Znd,mul_one])
 ·unfold Zla
  apply ZmZ
  intro i _
  apply ZmZ
  intro j hj
  have hi:=ZrL k i
  have he:=Zne k i j (Finset.mem_filter.mp hj).2
  apply ZmY
  ·apply ZrK hs (by omega) (by omega)
   rw [map_add,Znd,Znd,Nat.cast_sub he.le]
   ring
  ·apply ZrK hs (by omega) (by omega)
   rw [map_add,Znd,Znd,Nat.cast_add]
   ring
end WeightsA
section EvalDetA
variable {n:ℕ}
lemma ZrO {m:ℤ} (hm:2≤ m) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool) (u:ℤ):
  Function.HasFiniteSupport (fun r=> (termA m w i j b r).coeff u):=by
 obtain ⟨B,hB⟩:=ZqW hm w i j b
 apply ((Finset.range ((u+B).toNat+1)).biUnion (fiberA j)).finite_toSet.subset
 intro r hr
 have ht:((degA j r-B:ℤ):WithTop ℤ)≤ (termA m w i j b r).orderTop:=
  (WithTop.coe_le_coe.mpr (hB r)).trans HahnSeries.orderTop_single_le
 have he:=WithTop.coe_le_coe.mp (ht.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hr))
 exact Finset.mem_biUnion.mpr ⟨(degA j r).toNat,Finset.mem_range.mpr (by omega),
  (ZqT _ _ _).mpr (Int.toNat_of_nonneg (ZqS j r)).symm⟩
lemma ZrP (s:ℕ) (k:Fin (n+1)→ ℕ) (i j:Fin n) (b:Bool) (r:ℤ):
  ZmU n (termA ((s:ℤ)*ZrE .typeA k) (wtA s k) i j b r)=
   HahnSeries.C (ZqH .typeA r)*qInt s ((ZrE .typeA k:ℤ)*degA j r)*
    qRat s ((ZkY k i:ℚ)*(expA j b r:ℚ)):=by
 rw [termA,ZmW,Znd,Znf,qInt,HahnSeries.C_apply,
  HahnSeries.single_mul_single,HahnSeries.single_mul_single,mul_one,mul_one,zero_add,mul_assoc (s:ℤ) (ZrE .typeA k:ℤ)]
lemma ZrQ {s:ℕ} (hs:0 < s) (hn:ZkA .typeA n)
  (k:Fin (n+1)→ ℕ) (i j:Fin n):
  specA ((s:ℤ)*ZrE .typeA k) (wtA s k) (ZqM i j)
   (ZbW (ZrG .typeA s k i j) (ZrH .typeA hn hs k i j).1
    (ZrH .typeA hn hs k i j).2):=by
 let m:=(s:ℤ)*ZrE .typeA k
 have hm:2≤ m:=by
  have h:2≤ ZrE .typeA k:=by have:=i.isLt; simp [ZrE]; omega
  unfold m
  exact_mod_cast (show 2≤ s*ZrE .typeA k by nlinarith)
 obtain ⟨x,hx,ex⟩:=ZqX hm (wtA s k) i j true
 obtain ⟨y,hy,ey⟩:=ZqX hm (wtA s k) i j false
 rw [ZqU,sub_eq_add_neg]
 refine ⟨_,Zmz hx (ZmO hy),?_⟩
 apply HahnSeries.ext
 funext u
 have hf:=ZrO hm (wtA s k) i j true u
 have hg:=ZrO hm (wtA s k) i j false u
 have hsub:Function.HasFiniteSupport (fun r=> (termA m (wtA s k) i j true r).coeff u-(termA m (wtA s k) i j false r).coeff u):=hf.sub hg
 rw [ZmV,← sub_eq_add_neg,HahnSeries.coeff_sub,ex,ey,← finsum_sub_distrib hf hg,
  map_finsum (ZmS n) hsub,ZbW,HahnSeries.SummableFamily.coeff_hsum]
 apply congrArg finsum
 funext r
 change ZmS n ((termA m (wtA s k) i j true r).coeff u-(termA m (wtA s k) i j false r).coeff u)=(ZrG .typeA s k i j r).coeff u
 unfold m
 rw [map_sub,← ZmV,← ZmV,ZrP,ZrP,
  ← HahnSeries.coeff_sub,← mul_sub]
 simp only [ZrG,ZkZ,show Family.typeA≠ .typeD by decide,if_false,if_true,
  neg_zero,add_zero,expA,Bool.false_eq_true,degA,sub_eq_add_neg]
lemma ZrR {s:ℕ} (hs:0 < s) (hn:ZkA .typeA n) (k:Fin (n+1)→ ℕ):
  specA ((s:ℤ)*ZrE .typeA k) (wtA s k) (ZqI (n:=n) .typeA)
   (ZrI .typeA hn hs k):=by
 let D:Matrix (Fin n) (Fin n) (PS n):=ZqM
 change specA _ _ ((∏ i:Fin n,PowerSeries.C (xPower i ((n:ℤ)-i.val-1)))*D.det) _
 rw [ZrI]
 apply ZmY
 ·apply ZmZ
  intro i _
  refine ⟨_,ZmR _ _ i _,?_⟩
  rw [axisA,axM,ZlD,ZmW,Znd,ZkZ,
   if_neg (show Family.typeA≠ .typeD by decide),sub_zero,
   show ((n-i.val-1:ℕ):ℚ)=(((n:ℤ)-i.val-1:ℤ):ℚ) by
    rw [show (n:ℤ)-i.val-1=(↑(n-i.val-1:ℕ):ℤ) by omega]; simp,
   Znf]
 ·exact Zna _ _ (ZrQ hs hn k)
end EvalDetA
section ScalarA
open PowerSeries (coeff expand)
open Finset
variable {n M:ℕ}
lemma Zqh {s:ℕ} (hs:0 < s) (hm:0 < M):
  dilA (s*M) (Nat.mul_pos hs hm) (ZaB 1 1 1)=ZaC s M M:=by
 let h:=Nat.mul_pos hs hm
 suffices he:expand (s*M) h.ne' (ZaB 1 1 1)=ZaB s M M from
  congrArg (HahnSeries.ofPowerSeries ℤ ℚ) he
 apply PowerSeries.ext
 intro a
 have he:expand (s*M) h.ne' (ZaA 1 1 1 (a+1))=
   ZaA s M M (a+1):=by
  simp only [ZaA,map_prod,map_sub,map_one,map_pow,PowerSeries.expand_X,
   ← pow_mul,one_mul]
  apply prod_congr rfl
  intro j _
  rw [show s*M*(1+j)=s*(M+M*j) by ring]
 rw [← ZaE hs hm le_rfl,← he,PowerSeries.coeff_expand,
  PowerSeries.coeff_expand,ZaE one_pos one_pos
   (Nat.succ_le_succ (Nat.div_le_self a (s*M)))]
lemma ZrS {s:ℕ} (hs:0 < s) (hn:ZkA .typeA n)
  (k:Fin (n+1)→ ℕ) {p:PowerSeries ℚ}
  (hp:ZqI (n:=n) .typeA=
   PowerSeries.map (algebraMap ℚ (ZlC n)) p*ZoT n .typeA):
  ZrI .typeA hn hs k=
   dilA (s*ZrE .typeA k) (Nat.mul_pos hs (by simp [ZrE])) p*ZrM s k:=by
 have h:=ZrR hs hn k
 rw [hp,← Nat.cast_mul] at h
 refine ZmX h (ZmY (Zni _ _ _) ?_)
 rw [Nat.cast_mul]
 exact ZrN hs k
end ScalarA
section CalibrateA
lemma Zqj {n s:ℕ} (hs:0 < s) (hn:ZkA .typeA n)
  (h0:ZrI .typeA hn hs (fun _:Fin (n+1)=> 0)=
   ZnF .typeA*Znw .typeA s n)
  (k:Fin (n+1)→ ℕ):
  ZrI .typeA hn hs k=ZnF .typeA*Znv .typeA s k:=by
 let z:=fun _:Fin (n+1)=> 0
 obtain ⟨p,hp⟩:=ZpW n
 have hz:Znw .typeA s n≠ 0:=by
  rw [Znw,if_pos rfl]
  exact pow_ne_zero _ (ZaH hs one_pos)
 have he:Znw .typeA s n=
   ZaC s (ZrE .typeA z) (ZrE .typeA z)^n*ZrM s z:=
  (Zpb hs).symm.trans (Zqb s z)
 have ht:ZrM s z≠ 0:=by
  intro h
  exact hz (he.trans (by rw [h,mul_zero]))
 have hscl:p=2*ZaB 1 1 1^n:=by
  apply Zng (Nat.mul_pos hs (show 0 < ZrE .typeA z by simp [ZrE]))
  apply mul_right_cancel₀ ht
  rw [← ZrS hs hn z hp,map_mul,map_ofNat,map_pow,Zqh hs (show 0 < ZrE .typeA z by simp [ZrE]),
   mul_assoc,← he]
  exact h0
 rw [ZrS hs hn k hp,hscl,map_mul,map_ofNat,map_pow,Zqh hs (show 0 < ZrE .typeA k by simp [ZrE]),
  mul_assoc,← Zqb]
 rfl
end CalibrateA
lemma Zqk {n:ℕ} (hn:ZkA .typeA n) (k:Fin (n+1)→ ℕ)
  (hd:0 < rowGap .typeA n):
  let s:=scale (rowGap .typeA n)
  ZrI (s:=s) .typeA hn (by unfold s scale; omega) k=
   ZnF .typeA*Znv .typeA s k:=by
 intro s
 have hs:0 < s:=by unfold s scale; omega
 have h:=ZoP (n:=n) (by simpa [ZkA] using hn) (fun _=> 0) hd
 dsimp only at h
 rw [Znk hs,one_mul] at h
 exact Zqj hs hn h.symm k
section EvenRows
open OMA.S_arxiv_2106_06262 (entry admissible partitionCount boundary)
lemma rowsEven {n:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ) (N:ℕ):
  partitionCount (2*n) k N=ZjN .typeA k N:=by
 let d:=rowGap .typeA n
 have hd:d+1=2*n:=by simp [d,gapP]; omega
 let e:Fin (d+1) ≃ Fin (2*n):=Fin.revPerm.trans (finCongr hd)
 have ve (r:Fin (d+1)):(e r).val=d-r.val:=by
  change r.rev.val=_
  rw [Fin.val_rev]
  omega
 have vi (r:Fin (2*n)):(e.symm r).val=d-r.val:=by
  simpa only [Equiv.apply_symm_apply] using (show (e.symm r).val=d-(e (e.symm r)).val by rw [ve]; omega)
 have eb (r:Fin (d+1)):boundary k (e r)=ZjM .typeA k r:=by
  simp only [boundary,ZjM,bitP,ve,show Family.typeA≠ .typeD by decide,false_and,if_false]
  split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; simp; omega
 let fwd:=Equiv.arrowCongr e.symm (Equiv.refl (Fin N→ Fin (N+1)))
 unfold partitionCount ZjN
 rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
 apply Nat.card_congr
 apply Equiv.subtypeEquiv fwd
 intro f
 have ef (r:Fin (d+1)):fwd f r=f (e r):=rfl
 have ew:weight (fwd f)=∑ r,∑ c,(c.val+1)*(f r c).val:=
  e.sum_comp (fun r=> ∑ c,(c.val+1)*(f r c).val)
 have ec (r:Fin (d+1)) (x:ℕ) (z:ℤ) (hx:z=(x:ℤ)-1):
   entry k f (e r) x=Zam (ZjM .typeA k) (fwd f) (r,z):=by
  simp only [entry,Zam,ef,eb]
  split_ifs <;> first | rfl | omega | congr 3; omega
 rw [Zan,ew,admissible]
 simp only [bitP]
 apply and_congr_right
 intro _
 constructor
 ·rintro ⟨hz,hp⟩
  refine ⟨fun r c h=> hz (e r) c (by rw [ve]; omega),?_⟩
  intro p h
  let q (r:Fin (2*n)):=(p (e.symm r)+1).toNat
  have hq (r:Fin (2*n)):(r.val+q r)%2=0:=by
   have h':=h.1 (e.symm r)
   simp only [Zac,bitP,vi] at h'
   dsimp [q]; omega
  have hs (r s:Fin (2*n)) (hr:s.val=r.val+1):q s=q r+1∨ q r=q s+1:=by
   have hp':=h.2 (e.symm s) (e.symm r) (by rw [vi,vi]; omega)
   have hr':=(h.1 (e.symm r)).1
   have hs':=(h.1 (e.symm s)).1
   rw [abs_eq (by decide:(0:ℤ)≤ 1)] at hp'
   dsimp [q]; omega
  have ht:=hp q hq hs
  rw [← e.sum_comp] at ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _=> ?_)) ht
  apply Eq.symm
  apply ec
  have hb:=(h.1 r).1
  simp only [q,Equiv.symm_apply_apply]; omega
 ·rintro ⟨hz,hp⟩
  constructor
  ·intro r c h
   simpa only [ef,Equiv.apply_symm_apply] using hz (e.symm r) c (by rw [vi]; omega)
  intro q hq hs
  let p (r:Fin (d+1)):=(q (e r):ℤ)-1
  have h:path p:=by
   constructor
   ·intro r
    have hv:=hq (e r)
    rw [ve] at hv
    simp only [Zac,bitP,p]; omega
   ·intro r s h
    have hv:=hs (e s) (e r) (by rw [ve,ve]; omega)
    dsimp [p]; rw [abs_eq (by decide:(0:ℤ)≤ 1)]; omega
  rw [← e.sum_comp]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun r _=> ec r _ _ rfl)) (hp p h)
end EvenRows
section DBridge
open Finset
open PowerSeries (coeff X expand)
open OMA.S_arxiv_2106_06262 (factors generatingSection partitionCount)

open OMA.S_arxiv_2106_06262 (commonMultiplicity evenWidthIdentity)
lemma Zsj {n:ℕ} (k:Fin (n+1)→ ℕ) (m N:ℕ) (hl:ZrE .typeA k≤ m):
  ZlA N (cNumer k m)=ZlA N (dEuler N (commonMultiplicity k m)):=by
 let P:=fun a=> ZaB 1 a m
 let Q:=ZlA N
 have hm:0 < m:=by simp [ZrE] at hl; omega
 have ht (a:ℕ) (ha:0 < a) (hb:a < m):
   Q (P a)*Q (P (m-a))=Q (dEuler N (mult m a)):=by
  have he:mult m a=fun d=> (if d%m=a%m then 1 else 0)+(if d%m=(m-a)%m then 1 else 0):=by
   funext d
   have h:(d+a)%m=0↔ d%m=(m-a)%m:=by
    have hx:(m-a+a)%m=0:=by rw [Nat.sub_add_cancel hb.le,Nat.mod_self]
    rw [← hx]
    exact ⟨fun h=> Nat.ModEq.add_right_cancel' a h,fun h=> Nat.ModEq.add_right a h⟩
   simp only [mult,h]
  rw [he,Zno,map_mul]
  simp only [Q,P,dAP N ha hb.le,dAP N (show 0 < m-a by omega) (show m-a≤ m by omega)]
 have he:Q (P m)=Q (dEuler N (fun d=> if d%m=0 then 1 else 0)):=by
  simpa only [Nat.mod_self] using dAP N hm le_rfl
 rw [show commonMultiplicity k m=_ from funext (common_eq k m)]
 simp only [cNumer,Zla,Zno,Znp,map_mul,map_pow,map_prod]
 congr 1
 ·rw [Znq,map_pow]; exact congrArg (·^n) he
 congr 1
 ·apply prod_congr rfl
  intro i _
  have h:=ZrL k i
  exact ht _ h.1 (by omega)
 apply prod_congr rfl
 intro i _
 apply prod_congr rfl
 intro j hj
 have hi:=ZrL k i
 have hj':=Zne k i j (mem_filter.mp hj).2
 exact congrArg₂ (·*·) (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))
lemma aEvenBridge {n s:ℕ} (hn:1≤ n) (hs:0 < s) (k:Fin (n+1)→ ℕ)
  (h:ZaJ s (ZjN .typeA k)*Znw .typeA s n=
      Znv .typeA s k):evenWidthIdentity k:=by
 let m:=ZrE .typeA k
 have hm:0 < m:=by simp [m,ZrE]
 let φ:=HahnSeries.ofPowerSeries ℤ ℚ
 let E:=expand (R:=ℚ) s hs.ne'
 have hw:φ (E (countP (partitionCount (2*n) k)))=ZaJ s (ZjN .typeA k):=by
  congr 1
  apply PowerSeries.ext
  intro a
  simp only [E,countP,PowerSeries.coeff_expand,PowerSeries.coeff_mk,rowsEven hn]
 have he:countP (partitionCount (2*n) k)*ZaB 1 1 1^n=cNumer k m:=by
  suffices hu:φ (E (countP (partitionCount (2*n) k)*ZaB 1 1 1^n))=
    φ (E (cNumer k m)) by
   apply PowerSeries.ext
   intro i
   simpa only [E,PowerSeries.coeff_expand_mul] using congrArg (coeff (s*i)) (HahnSeries.ofPowerSeries_injective hu)
  simp only [E,cNumer,Zla,map_mul,map_prod,map_pow,Znn hs hm,Znn hs one_pos]
  rw [hw]
  simpa only [Znv,Znw,ZaI,Zla,ZaC,
   show Family.typeA≠ .typeD by decide,if_false,if_true,Nat.sub_zero,mul_assoc,m] using h
 intro N
 have hden:ZlA N (ZaB 1 1 1^n)=ZlA N (dEuler N (fun _=> n)):=by
  have hp:=Znq N 1 n
  have hq:=dAP N (a:=1) one_pos le_rfl
  simp only [Nat.mod_one,if_true] at hp hq
  rw [hp,map_pow,map_pow,hq]
 have hz:=congrArg (ZlA N) he
 rw [map_mul,hden,Zsj k m N le_rfl,← Znt,← Zns,← Zns,← map_mul,← map_mul] at hz
 have hc:=ZlB.mp hz N le_rfl
 rw [Znr,Znr] at hc
 change (generatingSection (2*n) k N*factors N (fun _=> n)).coeff N=
  (factors N (commonMultiplicity k m)).coeff N
 exact_mod_cast hc

end DBridge
lemma provedEven (n:ℕ) (k:Fin (n+1)→ ℕ) (hn:1≤ n):
  OMA.S_arxiv_2106_06262.evenWidthIdentity k:=by
 have hd:0 < rowGap .typeA n:=by have:=ZnT hn; omega
 apply aEvenBridge hn (show 0 < scale (rowGap .typeA n) by unfold scale; omega)
 have e:=(ZoP hn k hd).trans (Zqk (by simpa [ZkA] using hn) k hd)
 rw [mul_left_comm] at e
 have nz (x:ℚ) (h:x≠ 0):(HahnSeries.C x:Zao)≠ 0:=by
  intro hx
  apply h
  have hcoeff:=congrArg (fun f:Zao=> f.coeff 0) hx
  change (HahnSeries.single (0:ℤ) x).coeff 0=(0:Zao).coeff 0 at hcoeff
  simpa only [HahnSeries.coeff_single_same,HahnSeries.coeff_zero] using hcoeff
 have h2:ZnF .typeA≠ 0:=by simpa [ZnF] using nz 2 (by norm_num)
 exact mul_left_cancel₀ h2 e

lemma evenGoal:∀ (ℓ:ℕ) (k:Fin (ℓ+1)→ ℕ),1≤ ℓ→ 0 < ∑ i,k i→
  OMA.S_arxiv_2106_06262.evenWidthIdentity k:=fun n k hn _=> provedEven n k hn

end A
namespace C
local instance phaseC:Phase:=⟨1⟩
lemma bitP:Phase.bit.val=1:=rfl
lemma gapP (k:Family) (n:ℕ):rowGap k n=2*n:=rfl
section OddRows
open OMA.S_arxiv_2106_06262 (entry admissible partitionCount boundary)
lemma Zqm {n:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ) (N:ℕ):
  partitionCount (2*n+1) k N=ZjN .typeA k N:=by
 let d:=rowGap .typeA n
 have hd:d+1=2*n+1:=by rfl
 let e:Fin (d+1) ≃ Fin (2*n+1):=Fin.revPerm.trans (finCongr hd)
 have ve (r:Fin (d+1)):(e r).val=d-r.val:=by
  change r.rev.val=_
  rw [Fin.val_rev]
  omega
 have vi (r:Fin (2*n+1)):(e.symm r).val=d-r.val:=by
  simpa only [Equiv.apply_symm_apply] using (show (e.symm r).val=d-(e (e.symm r)).val by rw [ve]; omega)
 have eb (r:Fin (d+1)):boundary k (e r)=ZjM .typeA k r:=by
  simp only [boundary,ZjM,bitP,ve]
  split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; simp; omega
 let fwd:=Equiv.arrowCongr e.symm (Equiv.refl (Fin N→ Fin (N+1)))
 unfold partitionCount ZjN
 rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
 apply Nat.card_congr
 apply Equiv.subtypeEquiv fwd
 intro f
 have ef (r:Fin (d+1)):fwd f r=f (e r):=rfl
 have ew:weight (fwd f)=∑ r,∑ c,(c.val+1)*(f r c).val:=
  e.sum_comp (fun r=> ∑ c,(c.val+1)*(f r c).val)
 have ec (r:Fin (d+1)) (x:ℕ) (z:ℤ) (hx:z=(x:ℤ)-1):
   entry k f (e r) x=Zam (ZjM .typeA k) (fwd f) (r,z):=by
  simp only [entry,Zam,ef,eb]
  split_ifs <;> first | rfl | omega | congr 3; omega
 rw [Zan,ew,admissible]
 simp only [bitP]
 apply and_congr_right
 intro _
 constructor
 ·rintro ⟨hz,hp⟩
  refine ⟨fun r c h=> hz (e r) c (by rw [ve]; omega),?_⟩
  intro p h
  let q (r:Fin (2*n+1)):=(p (e.symm r)+1).toNat
  have hq (r:Fin (2*n+1)):(r.val+q r)%2=0:=by
   have h':=h.1 (e.symm r)
   simp only [Zac,bitP,vi] at h'
   dsimp [q]; omega
  have hs (r s:Fin (2*n+1)) (hr:s.val=r.val+1):q s=q r+1∨ q r=q s+1:=by
   have hp':=h.2 (e.symm s) (e.symm r) (by rw [vi,vi]; omega)
   have hr':=(h.1 (e.symm r)).1
   have hs':=(h.1 (e.symm s)).1
   rw [abs_eq (by decide:(0:ℤ)≤ 1)] at hp'
   dsimp [q]; omega
  have ht:=hp q hq hs
  rw [← e.sum_comp] at ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _=> ?_)) ht
  apply Eq.symm
  apply ec
  have hb:=(h.1 r).1
  simp only [q,Equiv.symm_apply_apply]; omega
 ·rintro ⟨hz,hp⟩
  constructor
  ·intro r c h
   simpa only [ef,Equiv.apply_symm_apply] using hz (e.symm r) c (by rw [vi]; omega)
  intro q hq hs
  let p (r:Fin (d+1)):=(q (e r):ℤ)-1
  have h:path p:=by
   constructor
   ·intro r
    have hv:=hq (e r)
    rw [ve] at hv
    simp only [Zac,bitP,p]; omega
   ·intro r s h
    have hv:=hs (e s) (e r) (by rw [ve,ve]; omega)
    dsimp [p]; rw [abs_eq (by decide:(0:ℤ)≤ 1)]; omega
  rw [← e.sum_comp]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun r _=> ec r _ _ rfl)) (hp p h)
end OddRows
open OMA.S_arxiv_2106_06262 (partitionCount)
lemma Zqn {n:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ):
  let d:=2*n
  let s:=scale d
  ZaJ s (partitionCount (2*n+1) k)=
   Zkz d s k*ZeN d s 1*
    (stack (Zky .typeA s k) (Zea (Zaa k) d s 1
     (by omega) (by unfold s scale d; omega) (by decide))).det:=by
 have hd:0 < rowGap .typeA n:=by rw [gapP]; omega
 rw [show partitionCount (2*n+1) k=_ from funext (Zqm hn k)]
 exact ZkX .typeA k hd (ZkW hn (by unfold scale; omega) k)
section TypeAGauss
def ts (d:ℕ):=12*d
lemma qt (d:ℕ) (e:ℤ):qInt (scale d) e=qInt (ts d) (2*e):=by
 unfold qInt scale ts
 push_cast
 congr 1
 ring
def E (d M a:ℕ) (h r:ℤ):=
 2*(M:ℤ)*(d*r^2+(2*a+1)*r)-h*(2*a+1+2*d*r)
def GF {ι:Type*} {d M:ℕ} (hd:0 < d) (hm:0 < M) (a:ℕ) (h:ℤ) (p:ι ↪ ℤ):Zld ι:=
 qInt (ts d) (-h*(2*a+1)) • Zlf (ts d*2*(M:ℤ)*d)
  (ts d*(2*(M:ℤ)*(2*a+1)-h*2*d)) (by
   unfold ts
   have h:0 < (↑(12*d):ℤ)*2*M*d:=by positivity
   omega) p
lemma Zqo {ι:Type*} {d M:ℕ} (hd:0 < d) (hm:0 < M) (a:ℕ) (h:ℤ) (p:ι ↪ ℤ) (l:ι):
  GF hd hm a h p l=qInt (ts d) (E d M a h (p l)):=by
 unfold GF
 rw [show ∀ (c:Zao) (F:Zld ι),(c • F) l=c*F l from
  fun _ _=> HahnSeries.of_symm_smul_of_eq_mul]
 change qInt _ _*qInt 1 _=_
 simp only [qInt,HahnSeries.single_mul_single,E,one_mul]
 congr 1
 ring
def natE:ℕ ↪ ℤ:=⟨Int.ofNat,Int.ofNat_injective⟩
def GR {d M:ℕ} (hd:0 < d) (hm:0 < M) (a:ℕ) (h:ℤ):=
 (GF hd hm a h natE).hsum-(GF hd hm a (-h) natE).hsum
def RF (d a:ℕ):=qInt (ts d) (2*a+1)/(1-qInt (scale d) (1+2*a))
lemma exC {d n:ℕ} (hd:d=2*n) (H a l:ℕ):
  2*ZdH H d 1 a l=2*(H+n+1:ℤ)*(d*l^2+(2*a+1)*l)-2*d*l:=by
 have ed:(d:ℤ)=2*n:=by omega
 unfold ZdH
 simp only [mul_add,mul_sub,ZdK]
 push_cast
 rw [ed]
 ring
lemma Zqp {H d n a r l:ℕ} (hd:d=2*n) (hs:0 < scale d):
  ZdT H d (scale d) 1 a r l=
  RF d a*qInt (ts d) r*(qInt (ts d) (E d (H+n+1) a (r+1) l) -
   qInt (ts d) (E d (H+n+1) a (-(r+1)) l)):=by
 let j:=a+d*l
 have he:(-1:Zao)^(d*l)=1:=by rw [pow_mul,show (-1:Zao)^d=1 from (show Even d from ⟨n,by omega⟩).neg_one_pow,one_pow]
 rw [ZdT,ZdI,he,one_mul,Nat.add_comm 1 a,div_self (Zcd hs (by omega) _),mul_one,
  ZdC hs one_pos]
 have hy:1-qInt (scale d) (1+2*j:ℕ)≠ 0:=Zav hs (by omega)
 have hl (u v w x y:Zao) (h:y≠ 0):
   u*(y/x)*((v-w)/y)=(u*v-u*w)/x:=by
  rw [mul_div_assoc' u y x,div_mul_div_comm,mul_comm u y,mul_assoc,mul_comm x y,
   mul_div_mul_left _ _ h,mul_sub]
 rw [hl _ _ _ _ _ hy,RF,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_sub]
 push_cast
 congr 1
 rw [qt,qt,qt,← Zaq,← Zaq,← Zaq,← Zaq,← Zaq,exC hd]
 unfold E
 push_cast
 congr 2 <;> ring
def FC (d M:ℕ) (h:ℤ):=qInt (ts d) (2*d*((M:ℤ)-h))
def PC (d M a:ℕ) (h:ℤ):=
 qInt (ts d) (-h*(2*a+1))+FC d M h*qInt (ts d) (-(2*M-h)*(2*a+1))
lemma Zqq {d M:ℕ} (hd:0 < d) (hm:0 < M) (a:ℕ) (h:ℤ):
  GR hd hm a h+FC d M h*GR hd hm a (2*M-h)=PC d M a h:=by
 let F (x:ℤ):=GF hd hm a x natE
 let c:=FC d M h
 have e1:(F h).hsum=qInt (ts d) (-h*(2*a+1))+c*(F (-(2*M-h))).hsum:=by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  refine (Zep (g:=F h) (f:=c • F (-(2*M-h))) (fun l=> ?_)).trans ?_
  ·simp only [Zlg,F,Zqo,c,FC,← Zaq,E,show ∀ i,natE i=(i:ℤ) from fun _=> rfl]
   push_cast
   congr 1
   ring
  ·simp [F,Zqo,E,show ∀ i,natE i=(i:ℤ) from fun _=> rfl]
 have e2:c*(F (2*M-h)).hsum=c*qInt (ts d) (-(2*M-h)*(2*a+1))+(F (-h)).hsum:=by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  refine (Zep (g:=c • F (2*M-h)) (f:=F (-h)) (fun l=> ?_)).trans ?_
  ·simp only [Zlg,F,Zqo,c,FC,← Zaq,E,show ∀ i,natE i=(i:ℤ) from fun _=> rfl]
   push_cast
   congr 1
   ring
  ·rw [Zlg]
   simp only [F,Zqo,E,show ∀ i,natE i=(i:ℤ) from fun _=> rfl,Nat.cast_zero,zero_pow (by decide:2≠ 0),mul_zero,add_zero,zero_sub,neg_mul]
 unfold GR PC
 rw [mul_sub,e1,e2]
 unfold c F
 ring
def CR (d M a:ℕ):=qInt (ts d) (-(M:ℤ)*(2*a+1))
def Zqr (d M a:ℕ):=qInt (ts d) (2*M*((d:ℤ)-(2*a+1)))
lemma Zqs {d a:ℕ} (ha:a < d) (M:ℕ) (h:ℤ):
  PC d M a h=Zqr d M a*PC d M (d-1-a) h:=by
 have H:((d-1-a:ℕ):ℤ)=(d:ℤ)-1-a:=by omega
 unfold PC Zqr FC
 rw [mul_add (qInt _ _),add_comm (qInt _ _)]
 simp only [← Zaq,H]
 congr 2 <;> ring
lemma Zqt {H d n a r:ℕ} (he:d=2*n) (hd:0 < d):
  moment H d (scale d) 1 a r hd (by unfold scale; omega) one_pos=
  RF d a*qInt (ts d) r*GR hd (show 0 < H+n+1 by omega) a (r+1):=by
 let hs:0 < scale d:=by unfold scale; omega
 let C:=RF d a*qInt (ts d) r
 let F:=GF hd (show 0 < H+n+1 by omega) a (r+1) natE
 let G:=GF hd (show 0 < H+n+1 by omega) a (-(r+1)) natE
 have hf:ZdZ H d (scale d) 1 a r hd hs one_pos=C • (F-G):=by
  apply HahnSeries.SummableFamily.ext
  intro l
  rw [Zlg,HahnSeries.SummableFamily.sub_apply]
  unfold F G
  rw [Zqo,Zqo]
  exact Zqp he hs
 unfold moment GR
 rw [hf,HahnSeries.SummableFamily.hsum_smul,HahnSeries.SummableFamily.hsum_sub]
end TypeAGauss
section TypeABlocks
def aMix {d:ℕ} (n M:ℕ) (A:Matrix (Fin d) (Fin d) Zao):
  Matrix (Fin d) (Fin d) Zao:=
 fun i j=> A i j-if i.val < n then Zqr d M i.val*A ⟨d-1-i.val,by omega⟩ j else 0
lemma Zqu {d n:ℕ} (M:ℕ) (hd:d=2*n) (A:Matrix (Fin d) (Fin d) Zao):
  (aMix n M A).det=A.det:=by
 let T:Matrix (Fin d) (Fin d) Zao:=Matrix.of fun i j=>
  if i.val < n then if (⟨d-1-i.val,by omega⟩:Fin d)=j then Zqr d M i.val else 0 else 0
 have h (i j:Fin d) (hij:j≤ i):T i j=0:=by
  simp only [T,Matrix.of_apply,Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)
 have hu:(1-T).IsUpperTriangular:=by
  intro i j hij
  change j < i at hij
  simp [hij.ne',h _ _ hij.le]
 have he:aMix n M A=(1-T)*A:=by
  rw [Matrix.sub_mul,Matrix.one_mul]
  ext i j:1
  by_cases hi:i.val < n <;> simp only [aMix,Matrix.sub_apply,Matrix.mul_apply,
   T,Matrix.of_apply,hi,ite_false] <;> simp [ite_mul]
 rw [he,Matrix.det_mul,Matrix.det_of_isUpperTriangular hu]
 simp [h _ _ le_rfl]
def aEntry {d M:ℕ} (hd:0 < d) (hm:0 < M) (a t:ℕ):=
 if t+1 < M then GR hd hm a (t+1) else PC d M a (t+1)
def Zqv {n:ℕ} (k:Fin (n+1)→ ℕ) (hd:0 < 2*n):
  Matrix (Fin (2*n)) (Fin (2*n)) Zao:=
 Matrix.of fun i j=> aEntry hd (show 0 < Zaa k+n+1 by omega) i.val (dOmit k j.val)
def aTop {n:ℕ} (k:Fin (n+1)→ ℕ) (hd:0 < 2*n):Matrix (Fin n) (Fin n) Zao:=
 Matrix.of fun i j=>
  let M:=Zaa k+n+1
  let R (a:ℕ):=GR hd (show 0 < M by unfold M;omega) a (M-(ZkY k j:ℤ))
  R i.val-Zqr (2*n) M i.val*R (2*n-1-i.val)
def Zqw (n d M:ℕ):Matrix (Fin n) (Fin n) Zao:=
 Matrix.of fun i j=> PC d M (n+i.val) (M+(j.val:ℤ))
lemma Zqx {n:ℕ} (k:Fin (n+1)→ ℕ) (hd:0 < 2*n):
  (Zqv k hd).det=(aTop k hd).det*(Zqw n (2*n) (Zaa k+n+1)).det:=by
 let M:=Zaa k+n+1
 let A:=aMix n M (Zqv k hd)
 let e:Fin n ⊕ Fin n ≃ Fin (2*n):=finSumFinEquiv.trans (finCongr (by omega))
 let L (i:Fin n):=e (Sum.inl i)
 let R (i:Fin n):=e (Sum.inr i)
 have hl (i:Fin n):(L i).val=i.val:=rfl
 have hr (i:Fin n):(R i).val=n+i.val:=rfl
 have ht (j:Fin n):dOmit k (R j).val+1=M+j.val:=by
  rw [hr,Zlo k _ (by omega)]
  unfold M; omega
 have he:A.submatrix e e=
   Matrix.fromBlocks (aTop k hd) 0 (A.submatrix R L) (Zqw n (2*n) M):=by
  apply Matrix.ext
  intro i j
  cases i with
  | inl i=>
   cases j with
   | inl j=>
    change A (L i) (L j)=aTop k hd i j
    have hh:=Zln k j
    have hj:dOmit k j.val+1 < Zaa k+n+1:=by unfold ZkY at hh; omega
    have hq:(dOmit k j.val:ℤ)+1=(M:ℤ)-ZkY k j:=by unfold M; omega
    simp only [A,aMix,hl,if_pos i.isLt,Zqv,Matrix.of_apply,aEntry,if_pos hj,hq,aTop]
    rfl
   | inr j=>
    change A (L i) (R j)=0
    have hj:¬ dOmit k (R j).val+1 < Zaa k+n+1:=by rw [ht];unfold M;omega
    simp only [A,aMix,hl,if_pos i.isLt,Zqv,Matrix.of_apply,aEntry,if_neg hj]
    exact sub_eq_zero.mpr (Zqs (by omega) _ _)
  | inr i=>
   cases j with
   | inl j=> rfl
   | inr j=>
    change A (R i) (R j)=Zqw n (2*n) M i j
    have hj:¬ dOmit k (R j).val+1 < Zaa k+n+1:=by rw [ht];unfold M;omega
    have hq:(dOmit k (R j).val:ℤ)+1=(M:ℤ)+j.val:=by have:=ht j;omega
    simp only [A,aMix,hr i,if_neg (by omega:¬ n+i.val < n),sub_zero,Zqv,Matrix.of_apply,
     aEntry,if_neg hj,hq,Zqw]
    rfl
 have ha:A.det=(Zqv k hd).det:=Zqu M rfl _
 rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks_zero₁₂] at ha
 exact ha.symm
end TypeABlocks
section TypeABottom
open Polynomial
lemma Zqy {n d:ℕ} (hd:d=2*n) (M:ℕ) (i j:Fin n):
  let s:=scale d
  Zqw n d M i j=CR d M (n+i.val)*((qInt (ts d) (-(2*n+1:ℤ)*j.val)*aLead j.val)*
   (aPoly s j.val).eval (point s 1 i.val)):=by
 let s:=scale d
 have hp:qInt s (-(i.val:ℤ))*qInt s (1+i.val:ℕ)=qInt s 1:=by
  rw [← Zaq]; congr 1; omega
 dsimp only
 rw [point,mul_assoc (qInt _ _),Zlu s _ _ _ hp,Zat,Zat,
  mul_add (qInt _ _),mul_add (CR _ _ _)]
 simp only [Zqw,Matrix.of_apply,CR,PC,FC,s,qt,← Zaq]
 subst d
 congr 2 <;> push_cast <;> ring
lemma Zqz {n d:ℕ} (hn:1≤ n) (hd:d=2*n) (M:ℕ):
  let s:=scale d
  (Zqw n d M).det=(∏ i:Fin n,CR d M (n+i.val))*
   ((qInt (ts d) (∑ j:Fin n,-(2*n+1:ℤ)*j.val)*2)*aV s n):=by
 let s:=scale d
 let P (i:Fin n):=aPoly s i.val
 let v (i:Fin n):=point s 1 i.val
 let A:=Matrix.of fun i j=> (P j).eval (v i)
 let w (j:Fin n):=qInt (ts d) (-(2*n+1:ℤ)*j.val)*aLead j.val
 let r (i:Fin n):=CR d M (n+i.val)
 have ha:A.det=aV s n:=by
  rw [show A.det=(Matrix.vandermonde v).det from
   (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v P
    (fun i=> (Zlt s i.val).2) (fun i=> (Zlt s i.val).1)).symm,Matrix.det_vandermonde]
  have he (i:Fin n):Finset.Ioi i=Finset.univ.filter (i < ·):=by ext; simp
  simp only [he,aV,ZeF,v]
 have hw:(∏ j,w j)=qInt (ts d) (∑ j:Fin n,-(2*n+1:ℤ)*j.val)*2:=by
  have he (i:Fin n):i.val=0↔ i=⟨0,hn⟩:=by rw [Fin.ext_iff]
  simp only [w,Finset.prod_mul_distrib,Zde,aLead,he,Finset.prod_ite_eq',Finset.mem_univ,if_true]
 have he:Zqw n d M=Matrix.of fun i j=> r i*(w j*A i j):=
  Matrix.ext (Zqy hd M)
 rw [he]
 refine (Matrix.det_mul_column r (Matrix.of fun i j=> w j*A i j)).trans ?_
 rw [Matrix.det_mul_row,ha,hw]
end TypeABottom
section TypeAReduction
lemma ZqA {n:ℕ} (k:Fin (n+1)→ ℕ)
  (i:Fin (Zaa k)) (r:Fin (Zaa k+2*n)):
  let d:=2*n
  let M:=Zaa k+n
  let b:=dPivot k i.val
  Zky .typeA (scale d) k i r=
   qInt (ts d) r.val*(qInt (ts d) (-b)*Zli (scale d) d M b r.val):=by
 intro d M b
 let K:=Zaa k
 let s:=scale d
 have hm:ZiG K d 0=2*M:=by unfold ZiG d M K;omega
 have he:Zky .typeA s k i r=ZiM K d s 0 b r:=by
  simp only [Zky,Zkc,Zku,ZkB,zero_add,scanR,bitP,Nat.sub_self,sub_zero,Nat.cast_zero,mul_zero,
   Zkb,add_zero,add_comm (i.val:ℤ)]
  split
  ·rename_i h
   have hb:b=i.val:=by simp [b,dPivot,h]
   rw [ZiM,Pi.sub_apply,Pi.smul_apply,ZjX,ZjX,hm,hb]
   have hne:(r.val:ℤ)≠ 2*M-i.val:=by unfold M;omega
   simp [Zip,hne]
  ·rfl
 have ha:rAlpha K d s 0 b=qInt s (((d:ℤ)-1)*(b-M)):=by
  unfold rAlpha
  rw [hm,sub_zero,Int.toNat_natCast,(show Even d from ⟨n,by unfold d;omega⟩).neg_one_pow,one_mul,add_zero,
   show ((d:ℤ)-1)*(2*b-2*M)=((d-1)*(b-M))*2 by ring,Int.mul_ediv_cancel _ (by decide:(2:ℤ)≠ 0)]
 rw [he,ZiM,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ZjX,ZjX,ha,hm]
 simp only [Zip,Zli,mul_sub]
 congr 1
 ·split
  ·rename_i h
   rw [mul_one,← Zaq,h,add_neg_cancel,Zap]
  ·simp
 ·split
  ·rename_i h
   rw [mul_one,mul_one,qt,qt,← Zaq,← Zaq,h]
   congr 1
   ring
  ·simp
def cpiv {n:ℕ} (k:Fin (n+1)→ ℕ) (t:ℕ):=qInt (ts (2*n)) (-dPivot k t)
def cbord {n:ℕ} (k:Fin (n+1)→ ℕ) (hd:0 < 2*n) (i:Fin (Zaa k+2*n)) (t:ℤ):=
 let K:=Zaa k
 let d:=2*n
 if i.val < K then cpiv k i.val*Zli (scale d) d (K+n:ℕ) (dPivot k i.val) t
 else RF d (i.val-K)*GR hd (show 0 < K+n+1 by omega) (i.val-K) (t+1)
lemma foldGR {d M:ℕ} (hd:0 < d) (a t:ℕ):
  foldA (scale d) d M (fun u=> RF d a*GR hd (Nat.succ_pos M) a (u+1)) t=
   RF d a*aEntry hd (Nat.succ_pos M) a t:=by
 unfold foldA aEntry
 by_cases ht:t < M
 ·rw [if_pos (by omega),if_pos (by omega)]
 rw [if_neg (by omega),if_neg (by omega),← Zqq hd (Nat.succ_pos M),qt]
 dsimp only [Nat.succ_eq_add_one]
 have he:(2:ℤ)*M-t+1=2*(↑(M+1:ℕ):ℤ)-(t+1):=by omega
 rw [he,show 2*((d:ℤ)*(M-t))=2*d*((↑(M+1:ℕ):ℤ)-(t+1)) by push_cast;ring]
 unfold FC
 ring
lemma frameC {n:ℕ} (k:Fin (n+1)→ ℕ) (hd:0 < 2*n):
  let d:=2*n
  let K:=Zaa k
  let s:=scale d
  2*ZaJ s (partitionCount (2*n+1) k)=
   Zkz d s k*ZeN d s 1*(∏ r:Fin (K+d),qInt (ts d) r.val)*
   (∏ i:Fin K,cpiv k i.val)*(-1)^(∑ i:Fin (n+1),i.val*k i)*
   (∏ a:Fin d,RF d a.val)*(Zqv k hd).det:=by
 intro d K s
 let M:=K+n
 let A:=cbord k hd
 let C:=Matrix.of fun i (j:Fin (K+d))=> A i j.val
 let v (r:Fin (K+d)):=qInt (ts d) r.val
 let G:=Zea K d s 1 hd (by unfold s scale d;omega) one_pos
 have hC:stack (Zky .typeA s k) G=Matrix.of fun i j=> v j*C i j:=by
  apply Matrix.ext
  intro i j
  erw [Zlh,Matrix.of_apply]
  change _=v j*cbord k hd i j.val
  by_cases h:i.val < Zaa k
  ·rw [dif_pos h]
   simp only [cbord,h,if_true]
   exact ZqA k ⟨i.val,h⟩ j
  ·rw [dif_neg h]
   simp only [cbord,h,if_false,G,Zea,s,d,K]
   rw [Zqt rfl]
   unfold v d
   ring
 let B (i:Fin d) (t:ℕ):=RF d i.val*aEntry hd (show 0 < M+1 by omega) i.val t
 let F:Matrix (Fin K) (Fin (K+d)) Zao:=
  fun i j=> if j.val=rowTag k i.val+i.val then cpiv k i.val else 0
 have hf:(Matrix.of fun i (j:Fin (K+d))=> foldA s d M (A i) j.val)=
   stack F (fun i j=> B i j.val):=by
  apply Matrix.ext
  intro i j
  erw [Matrix.of_apply,Zlh]
  by_cases h:i.val < K
  ·rw [dif_pos h]
   have hp:dPivot k i.val < M:=by
    have:=(Zks k i.val h).1
    unfold dPivot M
    omega
   have hA:A i=fun t=> cpiv k i.val*Zli s d M (dPivot k i.val) t:=by
    funext t
    exact if_pos h
   rw [hA,Zlk _ _ _ _ _ hp]
   simp only [F,dPivot,← Nat.cast_add,Nat.cast_inj]
  ·rw [dif_neg h]
   have hA:A i=fun t=> RF d (i.val-K)*GR hd (Nat.succ_pos M) (i.val-K) (t+1):=by
    funext t
    exact if_neg h
   rw [hA,foldGR]
 have hh:2*C.det=(stack F (fun i j=> B i j.val)).det:=
  (Zlj s d M (by unfold M K;omega) (by unfold M K;omega) A).symm.trans (congrArg Matrix.det hf)
 have hB:(Matrix.of fun i j:Fin d=> B i (dOmit k j.val)).det=
   (∏ i:Fin d,RF d i.val)*(Zqv k hd).det:=
  Matrix.det_mul_column (fun i:Fin d=> RF d i.val) (Zqv k hd)
 unfold F at hh
 rw [Zlq k (m:=d) (by unfold d;omega),hB,Zlr] at hh
 have h0:=Zqn (by omega:1≤ n) k
 change ZaJ s _=_*(stack (Zky .typeA s k) G).det at h0
 erw [hC,Matrix.det_mul_row v C] at h0
 rw [h0]
 unfold v at h0
 simp only [s,d,K] at h0 hh ⊢
 linear_combination Zkz (2*n) (scale (2*n)) k*ZeN (2*n) (scale (2*n)) 1*(∏ r:Fin (Zaa k+2*n),qInt (ts (2*n)) r.val)*hh
end TypeAReduction
def ZqB (d:ℕ) {n:ℕ} (j:Fin n) (r:ℤ):ℤ:=
 (d:ℤ)*(r*(r-1)/2)+j.val*r
lemma ZqC {d n:ℕ} (j:Fin n) (hj:j.val≤ d) (r:ℤ):
  0≤ ZqB d j r:=by
 unfold ZqB
 by_cases hr:0≤ r
 ·exact add_nonneg (mul_nonneg (by positivity) (Zlb r))
   (mul_nonneg (by positivity) hr)
 ·have hr':r≤ -1:=by omega
  have hc:-r≤ r*(r-1)/2:=by
   apply (Int.le_ediv_iff_mul_le (by decide:(0:ℤ) < 2)).mpr
   nlinarith [mul_nonneg_of_nonpos_of_nonpos (show r≤ 0 by omega) (show r+1≤ 0 by omega)]
  have hJ:(j.val:ℤ)≤ d:=by exact_mod_cast hj
  calc
   (0:ℤ)≤ ((d:ℤ)-j.val)*(-r):=mul_nonneg (sub_nonneg.mpr hJ) (by omega)
   _=(d:ℤ)*(-r)+j.val*r:=by ring
   _≤ _:=add_le_add (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg d)) le_rfl
lemma ZqD {d n:ℕ} (hd:0 < d) (j:Fin n) (r T:ℤ):
  (2*T+1)*|r|≤ 2*ZqB d j r+(T+j.val+1)^2+1:=by
 have hd':(1:ℤ)≤ d:=by exact_mod_cast hd
 have hq:=Zlb r
 have hdiv:=Int.mul_ediv_add_emod (r*(r-1)) 2
 have hrem:=Int.emod_lt_of_pos (r*(r-1)) (by decide:(0:ℤ) < 2)
 have hmod:(r*(r-1)) % 2≤ 1:=by omega
 have hmul:r*(r-1)/2≤ (d:ℤ)*(r*(r-1)/2):=
  le_mul_of_one_le_left hq hd'
 have hJ:0≤ (j.val:ℤ)*(r+|r|):=mul_nonneg (by positivity) (by linarith [neg_abs_le r])
 have hm:=le_abs_self r
 have hs:=sq_nonneg (|r| - (T+j.val+1))
 have hsq:|r|^2=r^2:=sq_abs r
 unfold ZqB
 nlinarith only [hdiv,hmod,hmul,hm,hJ,hs,hsq]
lemma ZqE {d n:ℕ} (hd:0 < d) (j:Fin n) (m:ℤ):
  {r:ℤ | ZqB d j r=m}.Finite:=by
 let B:=2*m+((j.val:ℤ)+1)^2+1
 apply (Set.finite_Icc (-B) B).subset
 intro r hr
 change ZqB d j r=m at hr
 apply abs_le.mp
 have hh:=ZqD hd j r 0
 simpa only [B,zero_add,mul_zero,one_mul,hr] using hh
def cj {n:ℕ} (j:Fin n):Fin (2*n):=⟨2*j.val+1,by omega⟩
def ZqF {n:ℕ} (d:ℕ) (j:Fin n):=ZqB (2*d) (cj j)
lemma ZqG {d n:ℕ} (hd:0 < d) (j:Fin n) (m:ℤ):
  {r:ℤ | ZqF d j r=m}.Finite:=ZqE (by omega:0 < 2*d) (cj j) m
def ZqH (_:Family) (_:ℤ):ℚ:=1
def ZqI {n:ℕ} (kind:Family):PowerSeries (ZlC n):=
 let d:=rowGap kind n
 let f:Matrix (Fin n) (Fin n) (PowerSeries (ZlC n)):=fun i j=>
  PowerSeries.mk fun N=> ∑ᶠ r:ℤ,if ZqF d j r=N then
   (algebraMap ℚ (ZlC n) (ZqH kind r))*
   (xPower i (Zlc d j r)+if kind=.typeA then -xPower i (1-Zlc d j r)
    else xPower i (-Zlc d j r)) else 0
 (∏ i:Fin n,PowerSeries.C (xPower i ((n:ℤ)-i.val-1)))*f.det
section GradedEval
def sgnC (b:Bool):ℤ:=if b then 1 else -1
def dotC {n:ℕ} (i:Fin n→ Bool):Ex n→+ℤ where
 toFun e:=∑ j,sgnC (i j)*e j
 map_add' e f:=by simp [mul_add,Finset.sum_add_distrib]
 map_zero':=by simp
lemma dotOne {n:ℕ} (i:Fin n→ Bool) (j:Fin n) (a:ℤ):
  dotC i (Pi.single j a)=sgnC (i j)*a:=by simp [dotC,Pi.single_apply,mul_ite]
def ZqJ {n:ℕ} (i:Fin n→ Bool) (u:ℤ):Ex n→+ℤ:=u • dotC i
lemma ZqK {n:ℕ} (f:PS n)
  (h:∀ i:Fin n→ Bool,∃ B C,∃ hm:ZlT 2 (ZqJ i (-1)) f B,
   ∃ hp:ZlT 2 (ZqJ i 1) f C,ZlW hm=ZlW hp):
  ∃ s:PowerSeries ℚ,f=PowerSeries.map (algebraMap ℚ (ZlC n)) s:=by
 have hz:∀ e:Ex n,e≠ 0→ ∀ a,(PowerSeries.coeff a f).coeff e=0:=by
  intro e he a
  by_contra ha
  have hex:∃ a,(PowerSeries.coeff a f).coeff e≠ 0:=⟨a,ha⟩
  let k:=Nat.find hex

  let i:Fin n→ Bool:=fun j=> decide (0≤ e j)
  have hi:dotC i e≠ 0:=by
   obtain ⟨j,hj⟩:∃ j,e j≠ 0:=by
    by_contra! hn
    exact he (funext hn)
   apply ne_of_gt
   change 0 < ∑ u,sgnC (i u)*e u
   apply Finset.sum_pos' (fun u _=> ?_) ⟨j,Finset.mem_univ _,?_⟩ <;>
    simp only [sgnC,i,decide_eq_true_eq] <;> split <;> simp <;> omega
  obtain ⟨B,C,hm,hp,hmp⟩:=h i
  let v (b:ℤ):=if b < 0 then 0 else (PowerSeries.coeff b.toNat f).coeff e
  have hv₀:v k≠ 0:=by simpa [v] using Nat.find_spec hex
  have hv_lt (b:ℤ) (hb:b < k):v b=0:=by
   unfold v
   split_ifs with hneg
   ·rfl
   ·by_contra hne
    have:=Nat.find_min' hex (m:=b.toNat) hne
    omega
  have hv (b:ℤ):v b=v (b-dotC i e):=by
   have heq:=congrArg (fun z:LS n=> (z.coeff (2*b+ZqJ i (-1) e)).coeff e) hmp
   rw [ZlY hm b e (by decide)] at heq
   have hu:2*b+ZqJ i (-1) e=2*(b-dotC i e)+ZqJ i 1 e:=by
    change 2*b+(-1)*dotC i e=2*(b-dotC i e)+1*dotC i e
    ring
   rw [hu,ZlY hp _ _ (by decide)] at heq
   exact heq
  apply hv₀
  rcases lt_or_gt_of_ne hi with hi | hi
  ·have hstep:=hv ((k:ℤ)+dotC i e)
   rw [add_sub_cancel_right] at hstep
   exact hstep.symm.trans (hv_lt _ (by omega))
  ·exact (hv k).trans (hv_lt _ (by omega))
 refine ⟨PowerSeries.mk fun a=> (PowerSeries.coeff a f).coeff 0,?_⟩
 apply PowerSeries.ext
 intro a
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro e
 rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
 change (PowerSeries.coeff a f).coeff e=
  (AddMonoidAlgebra.single 0 ((PowerSeries.coeff a f).coeff 0)).coeff e
 by_cases he:e=0
 ·subst e; simp
 ·simp [hz e he a,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,he,Ne.symm he]
lemma ZqL {n:ℕ} {F W U:PS n} {D:ZlC n}
  (hD:D≠ 0) (hF:PowerSeries.C D∣ F) (hW:W=PowerSeries.C D*U)
  (hU0:PowerSeries.coeff 0 U=1) (hW0:W≠ 0)
  (hU:∀ i:Fin n→ Bool,ZlT 2 (ZqJ i (-1)) U 0∧
   ZlT 2 (ZqJ i 1) U 0)
  (hshift:∀ i:Fin n→ Bool,∃ a b c d:ℤ,
   ∃ FL:ZlT 2 (ZqJ i (-1)) F a,
   ∃ FR:ZlT 2 (ZqJ i 1) F b,
   ∃ WL:ZlT 2 (ZqJ i (-1)) W c,
   ∃ WR:ZlT 2 (ZqJ i 1) W d,
   ∃ k:LS n,k≠ 0∧ ZlW FR=k*ZlW FL∧ ZlW WR=k*ZlW WL):
  ∃ scalar:PowerSeries ℚ,F=PowerSeries.map (algebraMap ℚ (ZlC n)) scalar*W:=by
 obtain ⟨G,hg⟩:=hF
 let f:=U.invOfUnit 1*G
 have hf:U*f=G:=by
  rw [show U*f=(U*U.invOfUnit 1)*G by simp [f,mul_assoc],
   PowerSeries.mul_invOfUnit _ _ (by simpa only [Units.val_one,PowerSeries.coeff_zero_eq_constantCoeff_apply] using hU0),one_mul]
 have hF':F=f*W:=by rw [hW,hg,← hf]; ring
 suffices hs:∃ s,f=PowerSeries.map (algebraMap ℚ (ZlC n)) s by
  obtain ⟨s,hs⟩:=hs
  exact ⟨s,hF'.trans (congrArg (·*W) hs)⟩
 apply ZqK
 intro i
 obtain ⟨a,b,c,d,FL,FR,WL,WR,k,hk,hFK,hWK⟩:=hshift i
 obtain ⟨B,hB⟩:=Zml D hD (hg ▸ FL)
 obtain ⟨C,hC⟩:=Zml D hD (hg ▸ FR)
 let fL:=Zmm (hU i).1 hU0 (hf.symm ▸ hB)
 let fR:=Zmm (hU i).2 hU0 (hf.symm ▸ hC)
 refine ⟨B,C,fL,fR,?_⟩
 have hFL:ZlW FL=ZlW fL*ZlW WL:=by
  cases hF'
  exact Zmd fL WL FL
 have hFR:ZlW FR=ZlW fR*ZlW WR:=by
  cases hF'
  exact Zmd fR WR FR
 have hWR:ZlW WR≠ 0:=by
  intro he
  have h0:ZlT 2 (ZqJ i 1) 0 0:=by intro a; simp [ZlR]
  have hE:ZlW h0=0:=by
   unfold ZlW
   rw [← HahnSeries.SummableFamily.hsum_zero]
   congr 1
   exact HahnSeries.SummableFamily.ext fun a=> by change ZlR _ _ 0 a=0; simp [ZlR]
  exact hW0 (ZlZ WR h0 (by decide) (he.trans hE.symm))
 apply mul_right_cancel₀ hWR
 rw [← hFR,hFK,hFL,hWK]
 ring
end GradedEval
section ProjectA
variable {n:ℕ}
def ZqM (i j:Fin n):PowerSeries (ZlC n):=
 let d:=rowGap .typeA n
 PowerSeries.mk fun N=> ∑ᶠ r:ℤ,if ZqF d j r=N then
  algebraMap ℚ (ZlC n) (ZqH .typeA r)*
   (xPower i (Zlc d j r)+-xPower i (1-Zlc d j r)) else 0
lemma ZqN (i j:Fin n) (N:ℕ) (hd:0 < rowGap .typeA n):
  let d:=rowGap .typeA n
  PowerSeries.coeff N (ZqM i j)=
  ∑ r∈ (ZqG hd j N).toFinset,
   algebraMap ℚ (ZlC n) (ZqH .typeA r)*
    (xPower i (Zlc d j r)-xPower i (1-Zlc d j r)):=by
 dsimp only [ZqM]
 rw [PowerSeries.coeff_mk]
 let S:=(ZqG hd j N).toFinset
 rw [finsum_eq_sum_of_support_subset _ (s:=S)]
 ·refine Finset.sum_congr rfl fun r hr=> ?_
  rw [if_pos (show ZqF _ j r=↑N from (ZqG hd j N).mem_toFinset.mp hr)]
  simp only [sub_eq_add_neg]
 ·intro r hr
  simp only [Function.mem_support,ne_eq] at hr
  exact (ZqG hd j N).mem_toFinset.mpr (by by_contra h; exact hr (if_neg h))
lemma ZqO (i j l:Fin n) (v:Fin n→ ℤ) (c:ZlC n)
  (h:∀ e,ZlH i v (xPower i e-xPower i (1-e))=
   c*ZlH i v (xPower j e-xPower j (1-e))):
  PowerSeries.map (ZlH i v) (ZqM i l)=
   PowerSeries.C c*PowerSeries.map (ZlH i v) (ZqM j l):=by
 have hd:0 < rowGap .typeA n:=by have:=i.isLt; simp [gapP]; omega
 apply PowerSeries.ext
 intro N
 rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_map,PowerSeries.coeff_map,
  ZqN _ _ _ hd,ZqN _ _ _ hd,map_sum,map_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun r _=> ?_
 rw [map_mul,map_mul,mul_left_comm c]
 exact congrArg (_*·) (h _)
lemma ZqP (a:AIndex n) (ha:a∈ rootsA n):
  PowerSeries.map (ZlH a.1 (rootA a)).toRingHom (ZqI (n:=n) .typeA)=0:=by
 let M:Matrix (Fin n) (Fin n) (PowerSeries (ZlC n)):=ZqM
 change PowerSeries.map _ ((∏ i:Fin n,PowerSeries.C (xPower i ((n:ℤ)-i.val-1)))*M.det)=_
 rw [map_mul,RingHom.map_det]
 apply mul_eq_zero_of_right
 rcases a with ⟨i,_ | ⟨j,b⟩⟩
 ·apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  have h (e:ℤ):ZlH i (rootA ⟨i,none⟩) (xPower i e)=1:=by
   have ho:ZlG i (rootA ⟨i,none⟩) (Pi.single i e)=0:=by
    funext u
    by_cases he:u=i <;> simp [ZlG,rootA,he]
   rw [xPower,ZlD,ZlI,ho]
   rfl
  exact (ZqO i i l (rootA ⟨i,none⟩) 0 (by intro e; rw [map_sub,h,h]; ring)).trans
   (by rw [map_zero,zero_mul])
 ·have hij:i < j:=by simpa [rootsA] using ha
  obtain ⟨c,hc⟩:=Zmt i j hij b
  let P:=M.map (PowerSeries.map (ZlH i (rootA ⟨i,some (j,b)⟩)).toRingHom)
  have he:P i=PowerSeries.C c • P j:=funext fun l=> ZqO i j l _ c hc
  change P.det=0
  calc
   _=(P.updateRow i (P i)).det:=by rw [Matrix.updateRow_eq_self]
   _=0:=by rw [he,Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero hij.ne',mul_zero]
lemma ZqQ (n:ℕ):
  PowerSeries.C (denomA n)∣ ZqI (n:=n) .typeA:=by
 apply ZlO
 intro N
 refine ZlN (rootsA n) Sigma.fst rootA _ ?_ Zmq
 intro a ha
 simpa only [PowerSeries.coeff_map,map_zero] using!
  congrArg (PowerSeries.coeff N) (ZqP a ha)
end ProjectA
section SideA
open Finset
variable {n:ℕ}
def degA (j:Fin n) (r:ℤ):=ZqF (rowGap .typeA n) j r
lemma ZqR (j:Fin n):0 < rowGap .typeA n:=by
 have:=j.isLt
 simp [gapP]
 <;> omega
lemma ZqS (j:Fin n) (r:ℤ):0≤ degA j r:=
 ZqC (cj j) (by simp [gapP,cj]; omega) r
def fiberA (j:Fin n) (a:ℕ):=(ZqG (ZqR j) j a).toFinset
lemma ZqT (j:Fin n) (r:ℤ) (a:ℕ):r∈ fiberA j a↔ degA j r=a:=
 (ZqG (ZqR j) j a).mem_toFinset
def sideA (i j:Fin n) (b:Bool):PS n:=
 PowerSeries.mk fun a=> ∑ r∈ fiberA j a,AddMonoidAlgebra.single
  (Pi.single i (expA j b r)) (ZqH .typeA r)
lemma ZqU (i j:Fin n):
  ZqM i j=sideA i j true-sideA i j false:=by
 apply PowerSeries.ext
 intro a
 rw [ZqN i j a (ZqR j),map_sub,sideA,sideA,PowerSeries.coeff_mk,
  PowerSeries.coeff_mk,← sum_sub_distrib]
 refine sum_congr rfl fun r _=> ?_
 change AddMonoidAlgebra.single 0 (ZqH .typeA r)*_=_
 simp only [expA,if_true,Bool.false_eq_true,if_false,mul_sub,xPower,ZlD,
  AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
def termA (m:ℤ) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool) (r:ℤ):LS n:=
 let v:=Pi.single i (expA j b r)
 HahnSeries.single (m*degA j r+w v) (AddMonoidAlgebra.single v (ZqH .typeA r))
lemma ZqV (m:ℤ) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool) (a:ℕ):
  ZlR m w (sideA i j b) a=∑ r∈ fiberA j a,termA m w i j b r:=by
 rw [ZlR,sideA,PowerSeries.coeff_mk,map_sum,Finset.mul_sum]
 refine sum_congr rfl fun r hr=> ?_
 rw [ZlP,tmono,HahnSeries.single_mul_single,one_mul,termA,
  (ZqT j r a).mp hr]
lemma ZqW {m:ℤ} (hm:2≤ m) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool):
  ∃ B:ℤ,∀ r,degA j r-B≤ m*degA j r+w (Pi.single i (expA j b r)):=by
 let d:ℤ:=rowGap .typeA n
 let c:=w (Pi.single i 1)
 let p:ℤ:=(j.val:ℤ)+1-n
 let T:=d*|c|
 refine ⟨(T+(cj j).val+1)^2+1+(|p|+1)*|c|,fun r=> ?_⟩
 have hg:=ZqD (by have:=ZqR j; omega:0 < 2*rowGap .typeA n) (cj j) r T
 change (2*T+1)*|r|≤ 2*degA j r+(T+(cj j).val+1)^2+1 at hg
 have hp:|expA j b r|≤ d*|r|+(|p|+1):=by
  have e:Zlc (rowGap .typeA n) j r=d*r+p:=by unfold Zlc d p; ring
  have h:=abs_add_le (d*r) p
  rw [abs_mul,abs_of_nonneg (show 0≤ d by unfold d; omega)] at h
  rw [expA,e]
  split
  ·omega
  ·have h':=abs_sub (1:ℤ) (d*r+p)
   rw [abs_one] at h'
   omega
 have ht:=mul_le_mul_of_nonneg_right hp (abs_nonneg c)
 rw [← abs_mul,add_mul,mul_right_comm d] at ht
 rw [ZmN]
 change degA j r-_≤ m*degA j r+expA j b r*c
 unfold T at*
 linarith [sq_nonneg (d*|c|+(cj j).val+1),abs_nonneg r,neg_abs_le (expA j b r*c),mul_le_mul_of_nonneg_right hm (ZqS j r)]
lemma ZqX {m:ℤ} (hm:2≤ m) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool):
  ∃ z,gImg m w (sideA i j b) z∧
   ∀ u,z.coeff u=∑ᶠ r:ℤ,(termA m w i j b r).coeff u:=by
 obtain ⟨B,hB⟩:=ZqW hm w i j b
 have ht (r:ℤ):((degA j r-B:ℤ):WithTop ℤ)≤ (termA m w i j b r).orderTop:=
  (WithTop.coe_le_coe.mpr (hB r)).trans HahnSeries.orderTop_single_le
 have hb:ZlT m w (sideA i j b) B:=by
  intro a
  rw [ZqV,HahnSeries.le_orderTop_iff_forall]
  intro u hu
  rw [HahnSeries.coeff_sum]
  apply sum_eq_zero
  intro r hr
  have h:=ht r
  rw [(ZqT _ _ _).mp hr] at h
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le h)
 refine ⟨ZlW hb,⟨B,hb,rfl⟩,fun u=> ?_⟩
 let S:=range ((u+B).toNat+1)
 let V:=S.biUnion (fiberA j)
 have hmV (r:ℤ):r∈ V↔ (degA j r).toNat∈ S:=by
  simp only [V,mem_biUnion,ZqT]
  constructor
  ·rintro ⟨a,ha,e⟩
   simpa [e] using ha
  ·exact fun h=> ⟨_,h,(Int.toNat_of_nonneg (ZqS j r)).symm⟩
 have hS:{a:ℕ | (ZlV hb a).coeff u≠ 0} ⊆ ↑S:=by
  intro a ha
  have he:=WithTop.coe_le_coe.mp ((hb a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha))
  exact mem_range.mpr (by omega)
 have hV:Function.support (fun r=> (termA m w i j b r).coeff u) ⊆ ↑V:=by
  intro r hr
  have he:=WithTop.coe_le_coe.mp ((ht r).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hr))
  exact (hmV r).mpr (mem_range.mpr (by omega))
 unfold ZlW
 rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS,
  finsum_eq_sum_of_support_subset _ hV,← sum_fiberwise_of_maps_to
   (t:=S) (g:=fun r=> (degA j r).toNat) (fun r hr=> (hmV r).mp hr)]
 apply sum_congr rfl
 intro a ha
 have he:V.filter (fun r=> (degA j r).toNat=a)=fiberA j a:=by
  ext r
  rw [mem_filter,hmV,ZqT]
  have:=ZqS j r
  constructor
  ·intro h; omega
  ·intro h; simp [h,ha]
 change (ZlR m w (sideA i j b) a).coeff u=_
 rw [ZqV,HahnSeries.coeff_sum,he]
end SideA
section TailC
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ} (c:ℕ) {m:ℤ} {w:Ex n→+ℤ}
def tailA (v:Ex n) (b:ℕ):=Zaz fun j=> eFacA v ((c+1)*(j+b))
def ZqY (v:Ex n) (b l:ℕ):=∏ j∈ range l,eFacA v ((c+1)*(j+b))
lemma ZqZ (v:Ex n) (b:ℕ) {a l:ℕ} (h:a < l):
  coeff a (ZqY c v b l)=coeff a (tailA c v b):=by
 induction l with
 | zero=> omega
 | succ l ih=>
  by_cases ha:a < l
  ·unfold ZqY at*
   rw [prod_range_succ,eFacA,mul_sub,mul_one,← mul_assoc,map_sub,
    PowerSeries.coeff_mul_X_pow',if_neg (by nlinarith),sub_zero,ih ha]
  ·rw [show l=a by omega,tailA,Zaz,PowerSeries.coeff_mk]
   rfl
lemma Zra (v:Ex n) (b:ℕ):
  tailA c v b=eFacA v ((c+1)*b)*tailA c v (b+1):=by
 apply PowerSeries.ext
 intro a
 rw [← ZqZ c v b (show a < a+1+1 by omega),ZqY,prod_range_succ',zero_add]
 simp only [show ∀ j,j+1+b=j+(b+1) by intro j; omega]
 rw [mul_comm,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
 refine sum_congr rfl fun p hp=> ?_
 have he:=HasAntidiagonal.mem_antidiagonal.mp hp
 rw [← ZqZ c v (b+1) (show p.2 < a+1 by omega)]
 rfl
def Zrb (v:Ex n):=tailA c v 0*tailA c (-v) 1
lemma Zrc (v:Ex n):
  Zrb c v=C (1-ZlD v)*(tailA c v 1*tailA c (-v) 1):=by
 change tailA c v 0*tailA c (-v) 1=_
 rw [Zra c v 0,eFacA,mul_zero,pow_zero,mul_one,map_sub,map_one,mul_assoc]
lemma Zrd (v:Ex n) (b l:ℕ) (hb:0 < b) (hm:2≤ m)
  (hv:(1-m)*(c+1)≤ w v):ZlT m w (ZqY c v b l) 0:=by
 apply Zmv
 intro j _
 apply Zmw
 push_cast
 have h:(c:ℤ)+1≤ ((c:ℤ)+1)*(j+b:ℤ):=le_mul_of_one_le_right (by omega) (by omega)
 nlinarith only [hv,mul_le_mul_of_nonneg_left h (by omega:0≤ m-1)]
lemma Zre (v:Ex n) (b:ℕ) (hb:0 < b) (hm:2≤ m)
  (hv:(1-m)*(c+1)≤ w v):ZlT m w (tailA c v b) 0:=by
 intro a
 have h:=Zrd c v b (a+1) hb hm hv a
 unfold ZlR at*
 rw [ZqZ c v b (lt_add_one a)] at h
 exact h
lemma Zrf (m:ℤ) (w:Ex n→+ℤ) (v:Ex n) (b:ℕ)
  (hb:0 < b) (hm:2≤ m) (hv:(1-m)*(c+1)≤ w v) (u:ℤ):
  (ZlW (Zre c v b hb hm hv)).coeff u=
   (∏ j∈ range (u.toNat+1),(1-axM (m*(((c+1)*(j+b):ℕ):ℤ)+w v) v)).coeff u:=by
 have he:=Zmx (x:=ZlW (Zrd c v b (u.toNat+1) hb hm hv))
  (f:=ZqY c v b (u.toNat+1)) ⟨_,_,rfl⟩
  (ZmB _ _ _ (fun j _=> ZmG m w v ((c+1)*(j+b))))
 rw [← he,ZmH,ZmH]
 apply sum_congr rfl
 intro a ha
 rw [ZlR,ZlR,ZqZ c v b (mem_range.mp ha)]
variable {l r:Ex n→+ℤ} {v:Ex n}
lemma Zrg {a b:ℕ} (ha:0 < a) (hb:0 < b)
  (hl:-((c:ℤ)+1)≤ l v) (hr:-((c:ℤ)+1)≤ r v) (h:2*((c:ℤ)+1)*a+l v=2*((c:ℤ)+1)*b+r v):
  ∃ z,gImg 2 l (tailA c v a) z∧ gImg 2 r (tailA c v b) z:=by
 have L:=Zre c v a ha (show (2:ℤ)≤ 2 by decide) (by simpa using hl)
 have R:=Zre c v b hb (show (2:ℤ)≤ 2 by decide) (by simpa using hr)
 refine ⟨ZlW L,⟨_,L,rfl⟩,_,R,?_⟩
 apply HahnSeries.ext
 funext u
 rw [Zrf c 2 r v b hb le_rfl (by simpa using hr),Zrf c 2 l v a ha le_rfl (by simpa using hl)]
 have hh (j:ℕ):2*(((c+1)*(j+b):ℕ):ℤ)+r v=2*(((c+1)*(j+a):ℕ):ℤ)+l v:=by push_cast; linarith
 simp_rw [hh]
lemma Zrh (hl:l v=-((c:ℤ)+1)) (hr:r v=(c:ℤ)+1):
  ∃ z,gImg 2 l (tailA c v 1) ((1-axM ((c:ℤ)+1) v)*z)∧ gImg 2 r (tailA c v 1) z:=by
 obtain ⟨z,L,R⟩:=Zrg c (v:=v) (l:=l) (r:=r) (a:=2) (b:=1)
  (by decide) one_pos (by omega) (by omega) (by omega)
 refine ⟨z,?_,R⟩
 rw [Zra]
 have h:=ZmG 2 l v ((c+1)*1)
 rw [hl,show (2:ℤ)*↑((c+1)*1)+-((c:ℤ)+1)=(c:ℤ)+1 by omega] at h
 exact Zmy h L
lemma Zri (hl:l v=-((c:ℤ)+1)) (hr:r v=(c:ℤ)+1):
  gShift l r (Zrb c v) (-axM ((c:ℤ)+1) (-v)):=by
 obtain ⟨z,L,R⟩:=Zrh c hl hr
 obtain ⟨y,R',L'⟩:=Zrh c (l:=r) (r:=l) (v:=-v) (by rw [map_neg,hr])
  (by rw [map_neg,hl,neg_neg])
 have hl':=ZmI l v
 have hr':=ZmI r v
 rw [hl] at hl'
 rw [hr] at hr'
 rw [Zrc]
 refine ⟨_,Zmy hl' (Zmy L L'),?_⟩
 have hi:-axM ((c:ℤ)+1) (-v)*(1-axM (-((c:ℤ)+1)) v)=1-axM ((c:ℤ)+1) (-v):=by
  rw [ZmE,mul_sub,mul_one,ZmC,neg_add_cancel,add_neg_cancel,ZmD]
  rw [neg_sub]
 rw [← mul_assoc (-axM ((c:ℤ)+1) (-v)),hi]
 convert Zmy hr' (Zmy R R') using 1
 ac_rfl
lemma Zrj (hl:l v=(c:ℤ)+1) (hr:r v=-((c:ℤ)+1)):
  gShift l r (Zrb c v) (-axM (-((c:ℤ)+1)) v):=by
 obtain ⟨z,R,L⟩:=Zri c hr hl
 refine ⟨_,L,?_⟩
 rw [← mul_assoc,ZmF,ZmC,neg_add_cancel,add_neg_cancel,ZmD,one_mul]
 exact R
lemma Zrk (hl:l v=0) (hr:r v=0):
  gShift l r (Zrb c v) 1:=by
 have h (u:Ex n) (hu:l u=0) (hu':r u=0):=
  Zrg c (v:=u) (l:=l) (r:=r) one_pos one_pos (by omega) (by omega) (by omega)
 obtain ⟨x,L,R⟩:=h v hl hr
 obtain ⟨y,L',R'⟩:=h (-v) (by simp [hl]) (by simp [hr])
 rw [Zrc]
 refine ⟨_,Zmy (ZmI l v) (Zmy L L'),?_⟩
 rw [one_mul,hl,← hr]
 exact Zmy (ZmI r v) (Zmy R R')
end TailC
section WeylC
open Finset
open PowerSeries (C coeff)
variable {n:ℕ}
def Zrl (a:AIndex n):=a.2.elim 0 (fun _=> 1:Fin n × Bool→ ℕ)
def weylC (n:ℕ):=∏ a∈ rootsA n,Zrb (Zrl a) (rootA a)
lemma Zrm (n:ℕ):weylC n=
  (∏ i:Fin n,Zrb 0 (Pi.single i 1))*
  Zla (fun i j=> Zrb 1 (Pi.single i 1+Pi.single j (-1))*
   Zrb 1 (Pi.single i 1+Pi.single j 1)):=by
 simp only [weylC,rootsA,prod_sigma,prod_insertNone,prod_product,Fintype.prod_bool,
  Zrl,rootA,Option.elim_none,Option.elim_some,if_true,Bool.false_eq_true,if_false,
  add_zero,Zla,prod_mul_distrib]
def unitC (n:ℕ):=∏ a∈ rootsA n,
 (tailA (Zrl a) (rootA a) 1*tailA (Zrl a) (-rootA a) 1)
lemma Zrn (n:ℕ):weylC n=C (denomA n)*unitC n:=by
 simp only [weylC,Zrc,prod_mul_distrib,denomA,map_prod,unitC]
lemma Zro (n:ℕ):coeff 0 (unitC n)=1:=by
 have h (v:Ex n) (c:ℕ):PowerSeries.constantCoeff (tailA c v 1)=1:=by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,tailA,Zaz,PowerSeries.coeff_mk]
  simp [eFacA]
 simp [unitC,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_prod,h]
lemma Zrp (n:ℕ):weylC n≠ 0:=by
 rw [Zrn]
 apply mul_ne_zero
 ·exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr (Zmr n)
 ·intro he
  have h:=Zro n
  rw [he,map_zero] at h
  exact zero_ne_one h
variable (u:Fin n→ Bool)
lemma coOne (a:ℤ) (i:Fin n) (e:ℤ):
  ZqJ u a (Pi.single i e)=a*(sgnC (u i)*e):=by
 change a*dotC u _=_
 rw [dotOne]
lemma Zrq (s:ℤ) (hs:s=-1∨ s=1):
  ZlT 2 (ZqJ u s) (unitC n) 0:=by
 apply Zmv
 intro a _
 apply Zmc (B:=0) (C:=0) <;> apply Zre _ _ _ one_pos (by decide) <;>
  rcases a with ⟨i,_|⟨j,b⟩⟩ <;> simp only [map_neg,rootA,Zrl,Option.elim_none,Option.elim_some,
   map_add,map_zero,coOne,sgnC] <;> rcases hs with rfl | rfl <;> split_ifs <;> norm_num
def linC (i:Fin n):=axisA i (sgnC (u i)) (-sgnC (u i))
def pairC (i j:Fin n):=
 -(axisA i (2*sgnC (u i)) (-sgnC (u i))*axisA j 0 (-sgnC (u j)))
def mulC:=(∏ i,-linC u i)*Zla (pairC u)
lemma Zrr (i j:Fin n):
  gShift (ZqJ u (-1)) (ZqJ u 1)
   (Zrb 1 (Pi.single i 1+Pi.single j (-1))*
    Zrb 1 (Pi.single i 1+Pi.single j 1)) (pairC u i j):=by
 have up (v:Ex n) (h:ZqJ u (-1) v=-2) (h':ZqJ u 1 v=2):
   gShift (ZqJ u (-1)) (ZqJ u 1) (Zrb 1 v) (-axM 2 (-v)):=
  Zri 1 h h'
 have dn (v:Ex n) (h:ZqJ u (-1) v=2) (h':ZqJ u 1 v=-2):
   gShift (ZqJ u (-1)) (ZqJ u 1) (Zrb 1 v) (-axM (-2) v):=
  Zrj 1 h h'
 have fl (v:Ex n) (h:ZqJ u (-1) v=0) (h':ZqJ u 1 v=0):
   gShift (ZqJ u (-1)) (ZqJ u 1) (Zrb 1 v) 1:=Zrk 1 h h'
 have negPair (a b:ℤ):
   -((Pi.single i a:Ex n)+Pi.single j b)=Pi.single i (-a)+Pi.single j (-b):=by
  rw [neg_add,Pi.single_neg,Pi.single_neg]
 unfold pairC axisA
 rw [ZmC]
 cases hi:u i <;> cases hj:u j
 ·rw [← one_mul (-axM _ _)]
  apply ZmJ
  ·apply fl <;> simp [coOne,hi,hj,sgnC]
  ·simpa [hi,hj,sgnC] using dn (Pi.single i 1+Pi.single j 1)
    (by simp [coOne,hi,hj,sgnC]) (by simp [coOne,hi,hj,sgnC])
 ·rw [← mul_one (-axM _ _)]
  apply ZmJ
  ·simpa [hi,hj,sgnC] using dn (Pi.single i 1+Pi.single j (-1))
    (by simp [coOne,hi,hj,sgnC]) (by simp [coOne,hi,hj,sgnC])
  ·apply fl <;> simp [coOne,hi,hj,sgnC]
 ·rw [← mul_one (-axM _ _)]
  apply ZmJ
  ·have hu:=up (Pi.single i 1+Pi.single j (-1))
    (by simp [coOne,hi,hj,sgnC]) (by simp [coOne,hi,hj,sgnC])
   rw [negPair] at hu
   simpa [hi,hj,sgnC] using hu
  ·apply fl <;> simp [coOne,hi,hj,sgnC]
 ·rw [← one_mul (-axM _ _)]
  apply ZmJ
  ·apply fl <;> simp [coOne,hi,hj,sgnC]
  ·have hu:=up (Pi.single i 1+Pi.single j 1)
    (by simp [coOne,hi,hj,sgnC]) (by simp [coOne,hi,hj,sgnC])
   rw [negPair] at hu
   simpa [hi,hj,sgnC] using hu
lemma Zrs:
  gShift (ZqJ u (-1)) (ZqJ u 1) (weylC n) (mulC u):=by
 rw [Zrm,mulC]
 apply ZmJ
 ·apply ZmK
  intro i _
  unfold linC axisA
  cases h:u i
  ·simpa [sgnC] using Zrj (l:=ZqJ u (-1)) (r:=ZqJ u 1)
    (v:=Pi.single i 1) 0 (by simp [coOne,h,sgnC]) (by simp [coOne,h,sgnC])
  ·simpa [sgnC,← Pi.single_neg] using Zri (l:=ZqJ u (-1)) (r:=ZqJ u 1)
    (v:=Pi.single i 1) 0 (by simp [coOne,h,sgnC]) (by simp [coOne,h,sgnC])
 ·exact ZmK _ _ _ fun i _=> ZmK _ _ _ fun j _=> Zrr u i j
end WeylC
section RowsC
open Finset
variable {n:ℕ} (u:Fin n→ Bool)
lemma Zrt (j:Fin n) (r:ℤ):
  degA j r=2*(n:ℤ)*r*(r-1)+(2*j.val+1)*r:=by
 have h:2*(r*(r-1)/2)=r*(r-1):=by
  have ht:r*(r-1)%2=0:=by
   rw [Int.mul_emod]; rcases Int.emod_two_eq_zero_or_one r with h|h <;>
    rw [h,show (r-1)%2=_ from (show (r-1)%2=1-r%2 by omega)] <;> omega
  omega
 simp only [degA,ZqF,ZqB,gapP,cj]
 push_cast
 linear_combination 2*(n:ℤ)*h
def jumpC (i:Fin n) (b:Bool):ℤ:=if b=u i then 0 else 1
def colC (j:Fin n):ℤ:=2*(j.val:ℤ)+1-n
def rowC (i:Fin n):=axisA i (sgnC (u i)) (-(n:ℤ)*sgnC (u i))
lemma Zru (i j:Fin n) (b:Bool) (r:ℤ):
  termA 2 (ZqJ u 1) i j b r=
   axisA i (colC j+sgnC (u i)) (-(n:ℤ)*sgnC (u i))*
    termA 2 (ZqJ u (-1)) i j.rev (!b) (jumpC u i b-r):=by
 have hr:(j.rev.val:ℤ)=n-1-j.val:=by rw [Fin.val_rev]; omega
 simp only [termA,axisA,axM,ZlD,HahnSeries.single_mul_single,
  AddMonoidAlgebra.single_mul_single,← Pi.single_add,coOne,Zrt,ZqH,one_mul]
 congr 1
 ·cases b <;> cases hi:u i <;>
   simp only [jumpC,hi,expA,Zlc,gapP,sgnC,colC,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,hr] <;> push_cast <;> ring
 ·congr 2
  cases b <;> cases hi:u i <;>
   simp only [jumpC,hi,expA,Zlc,gapP,sgnC,colC,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,hr] <;> push_cast <;> ring
lemma Zrv (i j:Fin n) (b:Bool):
  ∃ x,gImg 2 (ZqJ u (-1)) (sideA i j.rev (!b)) x∧
   gImg 2 (ZqJ u 1) (sideA i j b) ((axM (colC j) 0*rowC u i)*x):=by
 obtain ⟨x,L,hx⟩:=ZqX (m:=2) le_rfl (ZqJ u (-1)) i j.rev (!b)
 obtain ⟨y,R,hy⟩:=ZqX (m:=2) le_rfl (ZqJ u 1) i j b
 refine ⟨x,L,?_⟩
 convert R using 1
 apply HahnSeries.ext
 funext z
 rw [rowC,axisA,ZmC,zero_add]
 unfold axM
 rw [HahnSeries.coeff_single_mul,hx,hy,mul_finsum]
 rw [← finsum_comp_equiv (Equiv.subLeft (jumpC u i b)) (f:=fun r=>
  ZlD (Pi.single i (-(n:ℤ)*sgnC (u i)))*
   (termA 2 (ZqJ u (-1)) i j.rev (!b) r).coeff (z-(colC j+sgnC (u i))))]
 apply congrArg finsum
 funext r
 rw [Zru,axisA,axM,HahnSeries.coeff_single_mul]
 rfl
lemma Zrw (i j:Fin n):
  ∃ x,gImg 2 (ZqJ u (-1)) (ZqM i j.rev) x∧
   gImg 2 (ZqJ u 1) (ZqM i j) ((axM (colC j) 0*-rowC u i)*x):=by
 obtain ⟨x,L,R⟩:=Zrv u i j true
 obtain ⟨y,L',R'⟩:=Zrv u i j false
 rw [ZqU,ZqU,sub_eq_add_neg,sub_eq_add_neg]
 refine ⟨_,Zmz L' (ZmO L),?_⟩
 convert Zmz R (ZmO R') using 1
 ring
end RowsC
section FactorizationA
open Finset
variable {n:ℕ} {m:ℤ} {w:Ex n→+ℤ}
variable (u:Fin n→ Bool)
lemma revC:(↑(↑(Equiv.Perm.sign (Fin.revPerm:Equiv.Perm (Fin n))):ℤ):LS n)=
  Zla (fun (_ _:Fin n)=> (-1:LS n)):=by
 rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
 simp only [Units.coe_prod,Int.cast_prod,Zla]
 apply prod_congr rfl
 intro i _
 rw [show univ.filter (i < ·)=Ioi i by ext; simp]
 apply prod_congr rfl
 intro j hj
 simp [Fin.revPerm_apply,Fin.rev_lt_rev,not_lt.mpr (mem_Ioi.mp hj).le]
lemma Zrx:(∏ j:Fin n,axM (colC j) (0:Ex n))=1:=by
 have hp (s:Finset (Fin n)):(∏ j∈ s,axM (colC j) (0:Ex n))=
   axM (∑ j∈ s,colC j) 0:=by
  induction s using Finset.induction_on with
  | empty=> simp [ZmD]
  | @insert j s hj ih=> rw [prod_insert hj,sum_insert hj,ih,ZmC,zero_add]
 have hz:(∑ j:Fin n,colC j)=0:=by
  have h:=Equiv.sum_comp Fin.revPerm (@colC n)
  have ht:(∑ j:Fin n,(colC j.rev+colC j))=0:=by
   exact sum_eq_zero (by intro j _; unfold colC; rw [Fin.val_rev]; omega)
  rw [sum_add_distrib] at ht
  change (∑ j:Fin n,colC j.rev)=_ at h
  omega
 rw [hp,hz,ZmD]
def epsC (n:ℕ):LS n:=↑(↑(Equiv.Perm.sign (Fin.revPerm:Equiv.Perm (Fin n))):ℤ)
set_option maxHeartbeats 800000 in
lemma Zry:gShift (ZqJ u (-1)) (ZqJ u 1)
  (Matrix.of fun i j:Fin n=> ZqM i j).det ((∏ i,-rowC u i)*epsC n):=by
 choose A hA hB using Zrw u
 let B:Matrix (Fin n) (Fin n) (LS n):=Matrix.of fun i j=> A i j.rev
 have hL:=ZmQ (m:=2) (w:=ZqJ u (-1)) (Matrix.of fun i j=> ZqM i j) B
  (fun i j=> by simpa only [Fin.rev_rev,B,Matrix.of_apply] using hA i j.rev)
 refine ⟨_,hL,?_⟩
 let r:=fun i=> -rowC u i
 let z:=fun j:Fin n=> axM (colC j) (0:Ex n)
 have hR:=ZmQ (m:=2) (w:=ZqJ u 1) (Matrix.of fun i j=> ZqM i j)
  (Matrix.of fun i j=> z j*(Matrix.of fun i j=> r i*Matrix.of A i j) i j) (fun i j=> by
   simpa only [z,r,Matrix.of_apply,mul_assoc] using hB i j)
 have hh:Matrix.of A=B.submatrix id Fin.revPerm:=by
  ext i j:1
  simp [B]
 rw [Matrix.det_mul_row z (Matrix.of fun i j=> r i*Matrix.of A i j),Matrix.det_mul_column r,
  hh,Matrix.det_permute',show (∏ j,z j)=1 from Zrx,one_mul,← mul_assoc] at hR
 exact hR
def monoC (i:Fin n):=axisA i (2*sgnC (u i)*((n:ℤ)-i.val-1)) 0
lemma Zrz (i:Fin n):
  gShift (ZqJ u (-1)) (ZqJ u 1)
  (PowerSeries.C (xPower i ((n:ℤ)-i.val-1))) (monoC u i):=by
 refine ⟨_,ZmR 2 (ZqJ u (-1)) i _,?_⟩
 convert ZmR 2 (ZqJ u 1) i ((n:ℤ)-i.val-1) using 1
 rw [monoC,ZmL,zero_add,coOne,coOne]
 congr 1
 ring
lemma ZrA (i:Fin n):
  -linC u i*(axisA i (2*sgnC (u i)) (-sgnC (u i))^(n-1-i.val)*
    axisA i 0 (-sgnC (u i))^i.val)=monoC u i*-rowC u i:=by
 rw [ZmE,mul_comm (monoC u i),ZmE,mul_comm (rowC u i)]
 apply congrArg Neg.neg
 unfold linC monoC rowC
 rw [ZmM,ZmM,ZmL,ZmL,ZmL,
  Nat.cast_sub (show i.val≤ n-1 by omega),Nat.cast_sub (show 1≤ n by have:=i.isLt; omega)]
 apply congrArg₂ (axisA i) <;> push_cast <;> ring
set_option maxHeartbeats 400000 in
lemma ZrB:mulC u=(∏ i,monoC u i)*((∏ i,-rowC u i)*epsC n):=by
 let x (i:Fin n):=axisA i (2*sgnC (u i)) (-sgnC (u i))
 let y (i:Fin n):=axisA i 0 (-sgnC (u i))
 have h:(∏ i:Fin n,∏ j∈ univ.filter (i < ·),y j)=
   ∏ j:Fin n,y j^j.val:=by
  rw [prod_comm' (t':=univ) (s':=fun j=> Iio j) (by simp)]
  simp [Fin.card_Iio]
 have g:(∏ i:Fin n,∏ _j∈ univ.filter (i < ·),x i)=
   ∏ i:Fin n,x i^(n-1-i.val):=by
  have he (i:Fin n):univ.filter (i < ·)=Ioi i:=by ext; simp
  simp [he,Fin.card_Ioi]
 have e:Zla (pairC u)=epsC n*
   ((∏ i,x i^(n-1-i.val))*∏ j,y j^j.val):=by
  rw [epsC,revC,← h,← g]
  simp only [Zla,← prod_mul_distrib,pairC,x,y,ZmE,one_mul]
 rw [mulC,e,mul_left_comm _ (epsC n),mul_comm (epsC n),← mul_assoc (∏ i,monoC u i)]
 apply congrArg (·*epsC n)
 rw [← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
 apply prod_congr rfl
 intro i _
 exact ZrA u i
lemma ZrC:gShift (ZqJ u (-1)) (ZqJ u 1)
  (ZqI (n:=n) .typeA) (mulC u):=by
 rw [ZrB]
 exact ZmJ (ZmK _ _ _ fun i _=> Zrz u i) (Zry u)
lemma ZrD (n:ℕ):
  ∃ scalar:PowerSeries ℚ,ZqI (n:=n) .typeA=
   PowerSeries.map (algebraMap ℚ (ZlC n)) scalar*weylC n:=by
 refine ZqL (Zmr n) (ZqQ n) (Zrn n) (Zro n)
  (Zrp n) (fun i=> ⟨Zrq i _ (.inl rfl),Zrq i _ (.inr rfl)⟩) ?_
 intro i
 obtain ⟨x,⟨a,FL,hFL⟩,⟨b,FR,hFR⟩⟩:=ZrC i
 obtain ⟨y,⟨c,WL,hWL⟩,⟨d,WR,hWR⟩⟩:=Zrs i
 refine ⟨a,b,c,d,FL,FR,WL,WR,mulC i,?_,by rw [hFL,hFR],by rw [hWL,hWR]⟩
 have h (j:Fin n) (a b:ℤ):axisA j a b≠ 0:=by
  intro he
  have hx:=ZmL j a b (-a) (-b)
  rw [he,zero_mul,add_neg_cancel,add_neg_cancel,axisA,Pi.single_zero,ZmD] at hx
  exact zero_ne_one hx
 unfold mulC Zla pairC linC
 exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _=> neg_ne_zero.mpr (h j _ _))
  (prod_ne_zero_iff.mpr fun j _=> prod_ne_zero_iff.mpr fun k _=>
   neg_ne_zero.mpr (mul_ne_zero (h j _ _) (h k _ _)))
end FactorizationA
def ZrE {n:ℕ} (_:Family) (k:Fin (n+1)→ ℕ):=Zaa k+n+1
lemma ZrF {s m d n:ℕ} (hs:0 < s) (hm:0 < m) (hd:0 < d)
  (j:Fin n) (hj:j.val < d) (x:ℚ):
  ∃ C:ℤ,∀ r w:ℤ,|w|≤ (d:ℤ)*|r|+|(j.val:ℤ)+1-n|+1→
   |r| - C≤ (s:ℤ)*((m:ℤ)*ZqF d j r)+⌊(s:ℚ)*(x*w)⌋:=by
 let A:=⌈|(s:ℚ)*x|⌉
 let B:=|(j.val:ℤ)+1-n|+1
 let T:=A*d+1
 let C:=(T+(cj j).val+1)^2+1+A*B
 refine ⟨C,fun r w hw=> ?_⟩
 have ha:|(s:ℚ)*x|≤ (A:ℚ):=Int.le_ceil _
 have hA:(0:ℚ)≤ A:=(abs_nonneg _).trans ha
 have hw':|w|≤ (d:ℤ)*|r|+B:=by unfold B; linarith
 have hb:|(w:ℚ)|≤ (↑((d:ℤ)*|r|+B):ℚ):=by exact_mod_cast hw'
 have hprod:|((s:ℚ)*x)*w|≤ (A:ℚ)*(↑((d:ℤ)*|r|+B):ℚ):=by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) hA
 have hf:-(A*((d:ℤ)*|r|+B))≤ ⌊(s:ℚ)*(x*w)⌋:=by
  apply Int.le_floor.mpr
  push_cast
  rw [← mul_assoc]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_natCast] using
   (neg_le_neg hprod).trans (neg_abs_le _)
 have hg:=ZqD (by omega:0 < 2*d) (cj j) r T
 have hdg:=ZqC (cj j) (by simp only [cj]; omega:(cj j).val≤ 2*d) r
 have hm':(1:ℤ)≤ m:=by exact_mod_cast hm
 have hs':(1:ℤ)≤ s:=by exact_mod_cast hs
 have hscale:ZqF d j r≤ (s:ℤ)*((m:ℤ)*ZqF d j r):=
  (le_mul_of_one_le_left hdg hm').trans (le_mul_of_one_le_left (mul_nonneg (by positivity) hdg) hs')
 change (2*(A*d+1)+1)*|r|≤
  2*ZqF d j r+(T+(cj j).val+1)^2+1 at hg
 dsimp only [C]
 nlinarith only [hg,hscale,hf,abs_nonneg r,sq_nonneg (T+(cj j).val+1)]
def ZrG {n:ℕ} (kind:Family) (s:ℕ) (k:Fin (n+1)→ ℕ) (i j:Fin n)
  (r:ℤ):Zao:=
 let d:=rowGap kind n
 let e:=Zlc d j r
 let x:=ZkZ kind k i
 HahnSeries.C (ZqH kind r)*qInt s ((ZrE kind k:ℤ)*ZqF d j r)*
  (qRat s (x*e)+if kind=.typeA then -qRat s (x*(1-e:ℤ)) else qRat s (x*(-e)))
lemma ZrH {n s:ℕ} (kind:Family) (hn:ZkA kind n) (hs:0 < s)
  (k:Fin (n+1)→ ℕ) (i j:Fin n):
  Set.IsPWO (⋃ r:ℤ,(ZrG kind s k i j r).support)∧
   ∀ e,{r:ℤ | (ZrG kind s k i j r).coeff e≠ 0}.Finite:=by
 let d:=rowGap kind n
 let m:=ZrE kind k
 let x:=ZkZ kind k i
 let e:=Zlc d j
 let e' (r:ℤ):=if kind=.typeA then 1-e r else -e r
 let E (u:ℤ→ ℤ) (r:ℤ):=(s:ℤ)*((m:ℤ)*ZqF d j r)+⌊(s:ℚ)*(x*u r)⌋
 have hn':0 < n:=by cases kind <;> simp [ZkA] at hn <;> omega
 have hd:0 < d:=by cases kind <;> simp [d,gapP,ZkA] at hn ⊢ <;> omega
 have hm:0 < m:=by unfold m ZrE; omega
 have hj:j.val < d:=by
  have:=j.isLt
  cases kind <;> simp [d,gapP,ZkA] at hn ⊢ <;> omega
 obtain ⟨C,hC⟩:=ZrF hs hm hd j hj x
 have he (r:ℤ):|e r|≤ (d:ℤ)*|r|+|(j.val:ℤ)+1-n|:=by
  rw [show e r=(d:ℤ)*r+((j.val:ℤ)+1-n) by dsimp [e,Zlc]; ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d)])
 have he' (r:ℤ):|e' r|≤ (d:ℤ)*|r|+|(j.val:ℤ)+1-n|+1:=by
  by_cases hk:kind=.typeA
  ·simp only [e',if_pos hk]
   have h:=abs_add_le (1:ℤ) (-e r)
   rw [abs_one,abs_neg,← sub_eq_add_neg] at h
   linarith only [h,he r]
  ·simp only [e',if_neg hk,abs_neg]
   linarith [he r]
 have hsplit (r:ℤ):ZrG kind s k i j r=
   HahnSeries.single (E e r) (ZqH kind r)+
    HahnSeries.single (E e' r) (if kind=.typeA then -ZqH kind r else ZqH kind r):=by
  by_cases hk:kind=.typeA <;>
   simp only [ZrG,qInt,qRat,HahnSeries.C_apply,hk,if_true,if_false,E,e',e,d,m,x,
    mul_add,HahnSeries.single_mul_single,Int.cast_neg,mul_neg,HahnSeries.single_neg,zero_add,mul_one]
 have hlow (r z:ℤ) (hz:(ZrG kind s k i j r).coeff z≠ 0):|r| - C≤ z:=by
  by_contra! h
  have h₁:|r| - C≤ E e r:=hC r (e r) (by linarith [he r])
  have h₂:|r| - C≤ E e' r:=hC r (e' r) (he' r)
  apply hz
  rw [hsplit,HahnSeries.coeff_add,HahnSeries.coeff_single_of_ne (ne_of_lt (h.trans_le h₁)),
   HahnSeries.coeff_single_of_ne (ne_of_lt (h.trans_le h₂)),add_zero]
 refine ⟨BddBelow.isWF ⟨-C,?_⟩ |>.isPWO,?_⟩
 ·intro z hz
  obtain ⟨r,hr⟩:=Set.mem_iUnion.mp hz
  have h:=hlow r z hr
  linarith [abs_nonneg r]
 ·intro z
  apply (Set.finite_Icc (-(z+C)) (z+C)).subset
  intro r hr
  exact abs_le.mp (by have h:=hlow r z hr; linarith)
def ZrI {n s:ℕ} (kind:Family) (hn:ZkA kind n) (hs:0 < s)
  (k:Fin (n+1)→ ℕ):Zao:=
 (∏ i:Fin n,qRat s (ZkZ kind k i*(n-i.val-1:ℕ)))*
  (Matrix.of fun i j:Fin n=> ZbW (ZrG kind s k i j)
   (ZrH kind hn hs k i j).1 (ZrH kind hn hs k i j).2).det
section SpecA
open PowerSeries (coeff C X)
open Finset
variable {n:ℕ}
variable {m:ℤ} {w:Ex n→+ℤ} {f g:PS n} {x y:Zao}
lemma ZrJ (c:ℕ) {s M a P:ℕ} (hs:2≤ s) (hc:c≤ 1) (ha:0 < a)
  (hP:P=(c+1)*M) (hM:0 < M)
  (v:Ex n) (hw:(s:ℤ)*P+w v=(s:ℤ)*a):
  specA ((s:ℤ)*M) w (tailA c v 1) (ZaC s a P):=by
 have hm:(2:ℤ)≤ (s:ℤ)*M:=by exact_mod_cast (by nlinarith:2≤ s*M)
 have hv:(1-(s:ℤ)*M)*(c+1)≤ w v:=by
  have h:(2:ℤ)≤ (s:ℤ)*a:=by exact_mod_cast (by nlinarith:2≤ s*a)
  rw [hP] at hw
  push_cast at hw
  linarith
 have h:=Zre c v 1 one_pos hm hv
 refine ⟨_,⟨0,h,rfl⟩,?_⟩
 apply HahnSeries.ext
 funext u
 rw [ZmV,Zrf c _ w v 1 one_pos hm hv]
 rw [← ZmV,map_prod]
 have he (j:ℕ):ZmU n (1-axM ((s:ℤ)*M*(((c+1)*(j+1):ℕ):ℤ)+w v) v)=
   HahnSeries.ofPowerSeries ℤ ℚ (1-X^(s*(a+P*j))):=by
  rw [map_sub,map_one,axM,ZlD,ZmW,map_sub,map_one (HahnSeries.ofPowerSeries ℤ ℚ),Znc]
  rw [show (s:ℤ)*M*(((c+1)*(j+1):ℕ):ℤ)+w v=(↑(s*(a+P*j):ℕ):ℤ) by
   rw [hP] at hw ⊢; push_cast at hw ⊢; linarith]
 simp_rw [he]
 rw [← map_prod]
 change (HahnSeries.ofPowerSeries ℤ ℚ (ZaA s a P (u.toNat+1))).coeff u=
  (HahnSeries.ofPowerSeries ℤ ℚ (ZaB s a P)).coeff u
 by_cases hu:u < 0
 ·rw [Znb _ _ hu,Znb _ _ hu]
 ·obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
   Int.toNat_natCast,ZaE (by omega) (by rw [hP]; positivity) le_rfl]
lemma ZrK (c:ℕ) {s M a P:ℕ} (hs:2≤ s) (hc:c≤ 1) (ha:0 < a)
  (hP:P=(c+1)*M) (hM:a < P)
  (v:Ex n) (hw:w v=(s:ℤ)*a):
  specA ((s:ℤ)*M) w (Zrb c v) (ZaI s a P):=by
 have hm:0 < M:=by by_contra! h; simp [show M=0 by omega] at hP; omega
 have h1:=ZrJ c (a:=a+P) (w:=w) hs hc (by omega) hP hm v
  (by rw [hw]; push_cast; ring)
 have h2:=ZrJ c (a:=P-a) (w:=w) hs hc (by omega) hP hm (-v)
  (by rw [map_neg,hw,Nat.cast_sub hM.le]; ring)
 have h0:specA ((s:ℤ)*M) w (C (1-ZlD v)) (1-qInt s a):=by
  refine ⟨_,gImg_C _ w (1-ZlD v),?_⟩
  rw [map_sub (grade w),map_one,ZlD,ZlP,map_sub,map_one,ZmW,hw,qInt]
 rw [Zrc,ZaI,ZaG (a:=a) (by omega) (by omega),mul_assoc]
 exact ZmY h0 (ZmY h1 h2)
end SpecA
section WeightsA
variable {n:ℕ}
lemma ZrL (k:Fin (n+1)→ ℕ) (i:Fin n):
  0 < ZkY k i∧ ZkY k i < ZrE .typeA k:=by
 have h:(∑ j:Fin (n+1),if i.val < j.val then k j else 0)≤ Zaa k:=by
  apply Finset.sum_le_sum
  intro j _
  split <;> omega
 simp only [ZkY,ZrE,if_true]
 omega
def ZrM (s:ℕ) (k:Fin (n+1)→ ℕ):=
 let m:=ZrE .typeA k
 (∏ i,ZaI s (ZkY k i) m)*
  Zla (fun i j=> ZaI s (ZkY k i-ZkY k j) (2*m)*
   ZaI s (ZkY k i+ZkY k j) (2*m))
lemma ZrN {s:ℕ} (hs:2≤ s) (k:Fin (n+1)→ ℕ):
  specA ((s:ℤ)*ZrE .typeA k) (wtA s k) (weylC n) (ZrM s k):=by
 rw [Zrm,ZrM]
 apply ZmY
 ·apply ZmZ
  intro i _
  have h:=ZrL k i
  exact ZrK 0 hs (by omega) h.1 (by simp) h.2 _ (by rw [Znd,mul_one])
 ·unfold Zla
  apply ZmZ
  intro i _
  apply ZmZ
  intro j hj
  have hi:=ZrL k i
  have he:=Zne k i j (Finset.mem_filter.mp hj).2
  apply ZmY
  ·apply ZrK 1 hs (by omega) (by omega) (by simp) (by omega)
   rw [map_add,Znd,Znd,Nat.cast_sub he.le]
   ring
  ·apply ZrK 1 hs (by omega) (by omega) (by simp) (by omega)
   rw [map_add,Znd,Znd,Nat.cast_add]
   ring
end WeightsA
section EvalDetA
variable {n:ℕ}
lemma ZrO {m:ℤ} (hm:2≤ m) (w:Ex n→+ℤ) (i j:Fin n) (b:Bool) (u:ℤ):
  Function.HasFiniteSupport (fun r=> (termA m w i j b r).coeff u):=by
 obtain ⟨B,hB⟩:=ZqW hm w i j b
 apply ((Finset.range ((u+B).toNat+1)).biUnion (fiberA j)).finite_toSet.subset
 intro r hr
 have ht:((degA j r-B:ℤ):WithTop ℤ)≤ (termA m w i j b r).orderTop:=
  (WithTop.coe_le_coe.mpr (hB r)).trans HahnSeries.orderTop_single_le
 have he:=WithTop.coe_le_coe.mp (ht.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hr))
 exact Finset.mem_biUnion.mpr ⟨(degA j r).toNat,Finset.mem_range.mpr (by omega),
  (ZqT _ _ _).mpr (Int.toNat_of_nonneg (ZqS j r)).symm⟩
lemma ZrP (s:ℕ) (k:Fin (n+1)→ ℕ) (i j:Fin n) (b:Bool) (r:ℤ):
  ZmU n (termA ((s:ℤ)*ZrE .typeA k) (wtA s k) i j b r)=
   HahnSeries.C (ZqH .typeA r)*qInt s ((ZrE .typeA k:ℤ)*degA j r)*
    qRat s ((ZkY k i:ℚ)*(expA j b r:ℚ)):=by
 rw [termA,ZmW,Znd,Znf,qInt,HahnSeries.C_apply,
  HahnSeries.single_mul_single,HahnSeries.single_mul_single,mul_one,mul_one,zero_add,mul_assoc (s:ℤ) (ZrE .typeA k:ℤ)]
lemma ZrQ {s:ℕ} (hs:0 < s) (hn:ZkA .typeA n)
  (k:Fin (n+1)→ ℕ) (i j:Fin n):
  specA ((s:ℤ)*ZrE .typeA k) (wtA s k) (ZqM i j)
   (ZbW (ZrG .typeA s k i j) (ZrH .typeA hn hs k i j).1
    (ZrH .typeA hn hs k i j).2):=by
 let m:=(s:ℤ)*ZrE .typeA k
 have hm:2≤ m:=by
  have h:2≤ ZrE .typeA k:=by have:=i.isLt; simp [ZrE]; omega
  unfold m
  exact_mod_cast (show 2≤ s*ZrE .typeA k by nlinarith)
 obtain ⟨x,hx,ex⟩:=ZqX hm (wtA s k) i j true
 obtain ⟨y,hy,ey⟩:=ZqX hm (wtA s k) i j false
 rw [ZqU,sub_eq_add_neg]
 refine ⟨_,Zmz hx (ZmO hy),?_⟩
 apply HahnSeries.ext
 funext u
 have hf:=ZrO hm (wtA s k) i j true u
 have hg:=ZrO hm (wtA s k) i j false u
 have hsub:Function.HasFiniteSupport (fun r=> (termA m (wtA s k) i j true r).coeff u-(termA m (wtA s k) i j false r).coeff u):=hf.sub hg
 rw [ZmV,← sub_eq_add_neg,HahnSeries.coeff_sub,ex,ey,← finsum_sub_distrib hf hg,
  map_finsum (ZmS n) hsub,ZbW,HahnSeries.SummableFamily.coeff_hsum]
 apply congrArg finsum
 funext r
 change ZmS n ((termA m (wtA s k) i j true r).coeff u-(termA m (wtA s k) i j false r).coeff u)=(ZrG .typeA s k i j r).coeff u
 unfold m
 rw [map_sub,← ZmV,← ZmV,ZrP,ZrP,
  ← HahnSeries.coeff_sub,← mul_sub]
 simp only [ZrG,ZkZ,show Family.typeA≠ .typeD by decide,if_false,if_true,
  neg_zero,add_zero,expA,Bool.false_eq_true,degA,sub_eq_add_neg]
lemma ZrR {s:ℕ} (hs:0 < s) (hn:ZkA .typeA n) (k:Fin (n+1)→ ℕ):
  specA ((s:ℤ)*ZrE .typeA k) (wtA s k) (ZqI (n:=n) .typeA)
   (ZrI .typeA hn hs k):=by
 let D:Matrix (Fin n) (Fin n) (PS n):=ZqM
 change specA _ _ ((∏ i:Fin n,PowerSeries.C (xPower i ((n:ℤ)-i.val-1)))*D.det) _
 rw [ZrI]
 apply ZmY
 ·apply ZmZ
  intro i _
  refine ⟨_,ZmR _ _ i _,?_⟩
  rw [axisA,axM,ZlD,ZmW,Znd,ZkZ,
   if_neg (show Family.typeA≠ .typeD by decide),sub_zero,
   show ((n-i.val-1:ℕ):ℚ)=(((n:ℤ)-i.val-1:ℤ):ℚ) by
    rw [show (n:ℤ)-i.val-1=(↑(n-i.val-1:ℕ):ℤ) by omega]; simp,
   Znf]
 ·exact Zna _ _ (ZrQ hs hn k)
end EvalDetA
section ScalarA
open PowerSeries (coeff expand)
open Finset
variable {n M:ℕ}
lemma ZrS {s:ℕ} (hs:0 < s) (hs2:2≤ s) (hn:ZkA .typeA n)
  (k:Fin (n+1)→ ℕ) {p:PowerSeries ℚ}
  (hp:ZqI (n:=n) .typeA=
   PowerSeries.map (algebraMap ℚ (ZlC n)) p*weylC n):
  ZrI .typeA hn hs k=
   dilA (s*ZrE .typeA k) (Nat.mul_pos hs (by simp [ZrE])) p*ZrM s k:=by
 have h:=ZrR hs hn k
 rw [hp,← Nat.cast_mul] at h
 refine ZmX h (ZmY (Zni _ _ _) ?_)
 rw [Nat.cast_mul]
 exact ZrN hs2 k
end ScalarA
section ZeroC
open PowerSeries (coeff X)
open Finset
lemma ZrT {s m b:ℕ} (hs:0 < s) (hm:0 < m) (hb:0 < b):
  (∏ a∈ range m,ZaC s (b*a+1) (b*m))=ZaC s 1 b:=by
 have hf (N:ℕ):(∏ a∈ range m,ZaA s (b*a+1) (b*m) N)=
   ZaA s 1 b (m*N):=by
  induction N with
  | zero=> simp [ZaA]
  | succ N ih=>
   unfold ZaA at*
   simp only [prod_range_succ _ N,prod_mul_distrib,ih,Nat.mul_succ m N,
    prod_range_add _ (m*N) m]
   congr 1
   apply prod_congr rfl
   intro a _
   rw [show b*a+1+b*m*N=1+b*(m*N+a) by ring]
 unfold ZaC
 rw [← map_prod]
 congr 1
 apply PowerSeries.ext
 intro l
 suffices h:ZlA l (∏ a∈ range m,ZaB s (b*a+1) (b*m))=
   ZlA l (ZaB s 1 b) from ZlB.mp h l le_rfl
 have he (a:ℕ):ZlA l (ZaB s (b*a+1) (b*m))=
   ZlA l (ZaA s (b*a+1) (b*m) (l+1)):=
  ZlB.mpr fun _ hi=> (ZaE hs (Nat.mul_pos hb hm) (Nat.succ_le_succ hi)).symm
 simp only [map_prod,he]
 rw [← map_prod,hf]
 exact ZlB.mpr fun _ hi=> ZaE hs hb
  ((Nat.succ_le_succ hi).trans (Nat.le_mul_of_pos_left _ hm))

lemma ZrU {n:ℕ} (f:ℕ→ Zao) (i:Fin n):
  f (n-i.val)*(∏ j∈ univ.filter (i < ·),
   f (n-i.val-(n-j.val))*f (n-i.val+(n-j.val)))=
  ∏ a∈ range (2*(n-i.val-1)+1),f (a+1):=by
 let h:=n-i.val-1
 have H:n-i.val=h+1:=by unfold h; omega
 have u:(∏ j∈ univ.filter (i < ·),f (n-i.val-(n-j.val)))=
   ∏ a∈ range h,f (a+1):=by
  refine prod_bij (fun j _=> j.val-i.val-1) ?_ ?_ ?_ ?_
  ·simp only [mem_filter,mem_univ,true_and,mem_range,Fin.lt_def]; omega
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; apply Fin.ext; omega
  ·intro a ha
   refine ⟨⟨i.val+1+a,by simp at ha; omega⟩,by simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; omega,by simp; omega⟩
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; congr 1; omega
 have v:(∏ j∈ univ.filter (i < ·),f (n-i.val+(n-j.val)))=
   ∏ a∈ range h,f (h+1+a+1):=by
  refine prod_bij (fun j _=> n-j.val-1) ?_ ?_ ?_ ?_
  ·simp only [mem_filter,mem_univ,true_and,mem_range,Fin.lt_def]; omega
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; apply Fin.ext; omega
  ·intro a ha
   simp at ha
   refine ⟨⟨n-a-1,by omega⟩,by simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; omega,by simp; omega⟩
  ·simp only [mem_filter,mem_univ,true_and,Fin.lt_def]; intros; congr 1; omega
 have p:=prod_range_add (fun a=> f (a+1)) (h+1) h
 rw [show h+1+h=2*h+1 by omega,prod_range_succ _ h] at p
 rw [prod_mul_distrib,u,v,show f (n-i.val)=f (h+1) by rw [H]]
 exact (by rw [← show h=n-i.val-1 from rfl,p];ring)
variable {n:ℕ}
def ZrV (s:ℕ) (k:Fin (n+1)→ ℕ) (m:ℕ):=
 let T:=fun a=> ZaI s a m
 ZaC s m m^n*((∏ i,T (ZkY k i))*Zla (fun i j=>
  T (ZkY k i-ZkY k j)*T (ZkY k i+ZkY k j)))
def extraL (s:ℕ) (k:Fin (n+1)→ ℕ):=
 let M:=Zaa k+n+1
 let P:=fun a=> ZaC s a (2*M)
 P M*∏ i,(P (M-ZkY k i)*P (M+ZkY k i))
def numC (s:ℕ) (k:Fin (n+1)→ ℕ):=
 ZrV s k (2*(Zaa k+n+1))*extraL s k
def denC (s n:ℕ):=ZaC s 1 1^n*ZaC s 1 2
lemma splitP {s M:ℕ} (hs:0 < s) (hm:0 < M) (a:ℕ):
  ZaC s a (2*M)*ZaC s (a+M) (2*M)=ZaC s a M:=by
 have h2:0 < 2*M:=by omega
 have hp:ZaB s a M=ZaB s a (2*M)*ZaB s (a+M) (2*M):=by
  have h (m:ℕ):ZaA s a M (2*m)=
    ZaA s a (2*M) m*ZaA s (a+M) (2*M) m:=by
   unfold ZaA
   rw [Zlw,prod_mul_distrib]
   simp only [show ∀ i,a+M*(2*i+1)=a+M+2*M*i by intro i; ring,
    show ∀ i,a+M*(2*i)=a+2*M*i by intro i; ring]
  apply PowerSeries.ext
  intro l
  rw [← ZaE hs hm (show l+1≤ 2*(l+1) by omega),h,
   PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij=> ?_
  have he:=HasAntidiagonal.mem_antidiagonal.mp hij
  rw [ZaE hs h2 (by omega),ZaE hs h2 (by omega)]
 unfold ZaC
 rw [hp,map_mul]
lemma packC {s:ℕ} (hs:0 < s) (k:Fin (n+1)→ ℕ):
  let M:=ZrE .typeA k
  numC s k=(ZaC s (2*M) (2*M)^n*ZaC s M (2*M))*ZrM s k:=by
 intro M
 let P:=fun a=> ZaC s a (2*M)
 have e:(∏ i,ZaI s (ZkY k i) M)=
   (∏ i,ZaI s (ZkY k i) (2*M))*
    (∏ i,(P (M-ZkY k i)*P (M+ZkY k i))):=by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _=> ?_
  have h:ZkY k i < M:=(ZrL k i).2
  have hm:0 < M:=by omega
  rw [ZaI,← splitP hs hm,← splitP hs hm (M-ZkY k i),ZaI,
    show M-ZkY k i+M=2*M-ZkY k i by omega,add_comm (ZkY k i) M]
  unfold P
  ring
 unfold numC ZrV extraL ZrM
 dsimp only
 rw [e]
 unfold P M ZrE
 ring
lemma ZrW (P:ℕ→ Zao) (i:Fin n):
  P (2*(n+1))*((∏ a∈ range (2*(n-i.val-1)+1),P (a+1))*
   ∏ a∈ range (2*(n-i.rev.val-1)+1),P (2*(n+1)-(a+1)))*P (2*i.rev.val+2)=
   ∏ a∈ range (2*(n+1)),P (a+1):=by
 let h:=2*(n-i.val-1)+1
 have e:2*(n-i.rev.val-1)+1=2*i.val+1:=by simp only [Fin.val_rev]; omega
 rw [e,← prod_range_reflect (fun a=> P (2*(n+1)-(a+1))) (2*i.val+1)]
 have r:(∏ a∈ range (2*i.val+1),P (2*(n+1)-(2*i.val+1-1-a+1)))=
   ∏ a∈ range (2*i.val+1),P (h+1+a+1):=by
  apply prod_congr rfl
  intro a ha
  simp only [mem_range] at ha
  congr 1; unfold h; omega
 have t:=prod_range_add (fun a=> P (a+1)) (h+1) (2*i.val+1)
 rw [prod_range_succ _ h] at t
 have t':=prod_range_succ (fun a=> P (a+1)) (h+1+(2*i.val+1))
 rw [t,show h+1+(2*i.val+1)+1=2*(n+1) by unfold h; omega] at t'
 rw [r,t',show 2*i.rev.val+2=h+1 by simp only [Fin.val_rev]; unfold h; omega]
 unfold h
 ring
set_option maxHeartbeats 1200000 in
lemma zeroC {s:ℕ} (hs:0 < s):
  numC s (fun _:Fin (n+1)=> 0)=denC s n:=by
 let P:=fun a=> ZaC s a (2*(n+1))
 have hp:(∏ a∈ range (2*(n+1)),P (a+1))=ZaC s 1 1:=by
  simpa [P] using ZrT hs (show 0 < 2*(n+1) by omega) (show 0 < 1 by decide)
 have hx:=prod_congr (show (univ:Finset (Fin n))=univ from rfl) (fun i _=> ZrW P i)
 simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hp] at hx
 have he:extraL s (fun _:Fin (n+1)=> 0)=
   (∏ i:Fin n,P (2*i.rev.val+2))*ZaC s 1 2:=by
  have h:extraL s (fun _:Fin (n+1)=> 0)=∏ a∈ range (2*n+1),P (a+1):=by
   simp only [extraL,Zaa,ZkY,ite_self,sum_const_zero,zero_add,prod_mul_distrib]
   have h1 (i:Fin n):n+1-(n-i.val)=i.val+1:=by omega
   have h2 (i:Fin n):n+1+(n-i.val)=n+1+i.rev.val+1:=by simp only [Fin.val_rev]; omega
   simp_rw [h1,h2,← Fin.revPerm_apply]
   unfold P
   rw [Equiv.prod_comp Fin.revPerm (fun i:Fin n=> ZaC s (n+1+i.val+1) (2*(n+1))),
    Fin.prod_univ_eq_prod_range (fun a=> ZaC s (a+1) (2*(n+1))),
    Fin.prod_univ_eq_prod_range (fun a=> ZaC s (n+1+a+1) (2*(n+1))),
    show 2*n+1=n+1+n by omega,prod_range_add,prod_range_succ]
   ring
  have ho:ZaC s 1 2=∏ a∈ range (n+1),P (2*a+1):=
   (ZrT hs (Nat.succ_pos n) (by decide:0 < 2)).symm
  simp only [← Fin.revPerm_apply]
  rw [h,ho,Equiv.prod_comp Fin.revPerm (fun i:Fin n=> P (2*i.val+2)),
   Fin.prod_univ_eq_prod_range (fun a=> P (2*a+2)),prod_range_succ,Zlw,prod_mul_distrib,
   prod_range_succ]
  ring
 rw [numC,he,denC,← mul_assoc]
 congr 1
 simp only [ZrV,Zaa,ZkY,ite_self,sum_const_zero,zero_add,Zla]
 rw [← prod_mul_distrib]
 simp_rw [ZrU (fun a=> ZaI s a (2*(n+1)))]
 simp only [ZaI,prod_mul_distrib]
 rw [← Equiv.prod_comp Fin.revPerm (fun i:Fin n=> ∏ a∈ range (2*(n-i.val-1)+1),P (2*(n+1)-(a+1)))]
 exact hx
end ZeroC
section CalC
open PowerSeries Finset
variable {M:ℕ}
lemma dilPC {s:ℕ} (hs:0 < s) (hm:0 < M) (u:ℕ):
  dilA (s*M) (Nat.mul_pos hs hm) (ZaB 1 u 2)=ZaC s (u*M) (2*M):=by
 let h:=Nat.mul_pos hs hm
 suffices he:expand (s*M) h.ne' (ZaB 1 u 2)=ZaB s (u*M) (2*M) from
  congrArg (HahnSeries.ofPowerSeries ℤ ℚ) he
 apply PowerSeries.ext
 intro a
 have he:expand (s*M) h.ne' (ZaA 1 u 2 (a+1))=
   ZaA s (u*M) (2*M) (a+1):=by
  simp only [ZaA,map_prod,map_sub,map_one,map_pow,PowerSeries.expand_X,
   ← pow_mul,one_mul]
  apply prod_congr rfl
  intro j _
  rw [show s*M*(u+2*j)=s*(u*M+2*M*j) by ring]
 rw [← ZaE hs (by omega:0 < 2*M) le_rfl,← he,PowerSeries.coeff_expand,
  PowerSeries.coeff_expand,ZaE one_pos (by decide:0 < 2)
   (Nat.succ_le_succ (Nat.div_le_self a (s*M)))]
lemma ZrX {n s:ℕ} (hs:0 < s) (hs2:2≤ s) (hn:ZkA .typeA n)
  (h0:ZrI .typeA hn hs (fun _:Fin (n+1)=> 0)=denC s n)
  (k:Fin (n+1)→ ℕ):ZrI .typeA hn hs k=numC s k:=by
 let z:=fun _:Fin (n+1)=> 0
 obtain ⟨p,hp⟩:=ZrD n
 have hz:denC s n≠ 0:=
  mul_ne_zero (pow_ne_zero _ (ZaH hs one_pos)) (ZaH hs one_pos)
 have he:=(zeroC (n:=n) hs).symm.trans (packC hs z)
 have ht:ZrM s z≠ 0:=by
  intro h
  exact hz (he.trans (by rw [h,mul_zero]))
 have hscl:p=ZaB 1 2 2^n*ZaB 1 1 2:=by
  have hm:0 < ZrE .typeA z:=by simp [ZrE]
  apply Zng (Nat.mul_pos hs hm)
  apply mul_right_cancel₀ ht
  rw [← ZrS hs hs2 hn z hp,map_mul,map_pow,dilPC hs hm,dilPC hs hm,one_mul]
  exact h0.trans he
 have hm:0 < ZrE .typeA k:=by simp [ZrE]
 rw [ZrS hs hs2 hn k hp,hscl,map_mul,map_pow,dilPC hs hm,dilPC hs hm,one_mul]
 exact (packC hs k).symm
end CalC
section TypeATop
lemma ZrY {d M a:ℕ} (hd:0 < d) (hm:0 < M) (ha:a < d) (h:ℤ)
  (F:Zld ℤ) (c:Zao) (he:∀ r,c*F r=
   qInt (ts d) (E d M a h r)-qInt (ts d) (E d M a (-h) (r-1))):
  c*F.hsum=GR hd hm a h-Zqr d M a*GR hd hm (d-1-a) h:=by
 let G (x:ℤ):=GF hd hm a x (Function.Embedding.refl ℤ)
 let e:ℤ ≃ ℤ:=Equiv.addRight 1
 have hf:c • F=G h-HahnSeries.SummableFamily.Equiv e (G (-h)):=by
  apply HahnSeries.SummableFamily.ext
  intro r
  rw [show (c • F) r=c*F r from HahnSeries.of_symm_smul_of_eq_mul,he,HahnSeries.SummableFamily.sub_apply]
  change _=G h r-G (-h) (r-1)
  unfold G
  rw [Zqo,Zqo]
  rfl
 have hh (x:ℤ):(G x).hsum=
   (GF hd hm a x natE).hsum+Zqr d M a*(GF hd hm (d-1-a) (-x) natE).hsum:=by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  refine Zls _ _ _ (fun l=> ?_) (fun l=> ?_)
  ·unfold G; rw [Zqo,Zqo]; rfl
  ·unfold G
   rw [Zlg,Zqo,Zqo,Zqr,← Zaq]
   congr 1
   change E _ _ _ _ (Int.negSucc l)=_+E _ _ _ _ (l:ℤ)
   rw [show Int.negSucc l=-(l:ℤ)-1 by omega]
   unfold E
   rw [show ((d-1-a:ℕ):ℤ)=(d:ℤ)-1-a by omega]
   ring
 rw [← HahnSeries.SummableFamily.hsum_smul,hf,HahnSeries.SummableFamily.hsum_sub,
  HahnSeries.SummableFamily.hsum_equiv,hh,hh,neg_neg]
 unfold GR
 ring
lemma qRatC (d H:ℕ) (z:ℤ):
  qRat (scale d) ((H:ℚ)*z)=qInt (ts d) (2*H*z):=by
 rw [show 2*↑H*z=2*((H:ℤ)*z) by ring,← qt]
 have he:(scale d:ℚ)*((H:ℚ)*z)=(((scale d:ℤ)*(H*z):ℤ):ℚ):=by
  push_cast; ring
 simp only [qRat,qInt,he,Int.floor_intCast]
def CC (d n H:ℕ):=qInt (ts d) ((2*n-1:ℤ)*H)
lemma ZrZ {n:ℕ} (k:Fin (n+1)→ ℕ) (i j:Fin n) (r:ℤ):
  let d:=2*n
  let M:=Zaa k+n+1
  let h:=(M:ℤ)-ZkY k i
  CR d M j.val*CC d n (ZkY k i)*ZrG .typeA (scale d) k i j r=
   qInt (ts d) (E d M j.val h r)-qInt (ts d) (E d M j.val (-h) (r-1)):=by
 dsimp only
 have hg:=Zrt j r
 unfold degA at hg
 simp only [ZrG,ZkZ,show Family.typeA≠ .typeD by decide,if_false,if_true,
  sub_zero,qRatC,ZqH,map_one,one_mul,← sub_eq_add_neg,hg,CR,CC,qt]
 simp only [mul_sub (_:Zao),← Zaq,Zlc,gapP,ZrE,E]
 congr 2 <;> push_cast <;> ring
set_option maxHeartbeats 1000000 in
lemma Zsa {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < 2*n)
  (i j:Fin n):
  let d:=2*n
  let M:=Zaa k+n+1
  let s:=scale d
  let h:=ZrH .typeA (by simpa [ZkA] using hn)
   (show 0 < s by unfold s scale d; omega) k i j
  aTop k hd j i=CR d M j.val*CC d n (ZkY k i)*
   ZbW (ZrG .typeA s k i j) h.1 h.2:=by
 let h:=ZrH .typeA (by simpa [ZkA] using hn)
   (show 0 < scale (2*n) by unfold scale; omega) k i j
 let F:Zld ℤ:=⟨ZrG .typeA (scale (2*n)) k i j,h.1,h.2⟩
 exact (ZrY hd (show 0 < Zaa k+n+1 by omega) (by omega:j.val < 2*n)
  (↑(Zaa k+n+1)-ZkY k i) F (CR (2*n) (Zaa k+n+1) j.val*CC (2*n) n (ZkY k i)) (ZrZ k i j)).symm
def Zsb {n:ℕ} (k:Fin (n+1)→ ℕ) (d:ℕ) (i:Fin n):=
 qInt (ts d) ((2*i.val+1:ℤ)*ZkY k i)
lemma Zsc {n:ℕ} (k:Fin (n+1)→ ℕ) (hn:1≤ n) (hd:0 < rowGap .typeA n):
  let d:=rowGap .typeA n
  let s:=scale d
  (aTop k hd).det=
   (∏ j:Fin n,CR d (Zaa k+n+1) j.val)*(∏ i:Fin n,Zsb k d i)*
   ZrI (s:=s) .typeA (by simpa [ZkA] using hn) (by unfold s scale; omega) k:=by
 let d:=rowGap .typeA n
 let s:=scale d
 have hr:ZkA .typeA n:=by simpa [ZkA] using hn
 have hs:0 < s:=by unfold s scale d; omega
 let A:=Matrix.of fun i j:Fin n=> ZbW (ZrG .typeA s k i j)
  (ZrH .typeA hr hs k i j).1 (ZrH .typeA hr hs k i j).2
 let v (j:Fin n):=CR d (Zaa k+n+1) j.val
 let w (i:Fin n):=CC d n (ZkY k i)
 let z (i:Fin n):=qRat s (ZkZ .typeA k i*(n-i.val-1:ℕ))
 have hw (i:Fin n):w i=Zsb k d i*z i:=by
  have he:((n-i.val-1:ℕ):ℤ)=(n:ℤ)-i.val-1:=by omega
  unfold w CC Zsb z s ZkZ
  rw [if_neg (show Family.typeA≠ .typeD by decide),sub_zero,show ((n-i.val-1:ℕ):ℚ)=(((n-i.val-1:ℕ):ℤ):ℚ) by simp,qRatC,← Zaq,he]
  congr 1
  ring
 have he:aTop k hd=
   Matrix.of fun i j=> v i*(w j*A.transpose i j):=by
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply,← mul_assoc]
  exact Zsa k hn hd j i
 change _=(∏ j,v j)*(∏ i,Zsb k d i)*((∏ i,z i)*A.det)
 rw [he]
 refine (Matrix.det_mul_column v (Matrix.of fun i j=> w j*A.transpose i j)).trans ?_
 rw [Matrix.det_mul_row,Matrix.det_transpose]
 simp_rw [hw]
 rw [Finset.prod_mul_distrib]
 ring
end TypeATop
section TypeAFactors
def Od (s m:ℕ):=∏ i∈ Finset.range m,(1-qInt s (1+2*(i:ℤ)))
lemma Od_ne {s:ℕ} (hs:0 < s) (m:ℕ):Od s m≠ 0:=
 Finset.prod_ne_zero_iff.mpr fun i _=> Zav hs (by omega)
lemma Od_V (s m:ℕ):Od s m*aV s m=qInt s (aSq m)*dPack s 0 m:=by
 have h:=Zlv s 0 m
 simp only [dUnit,ZbX,Finset.range_zero,Finset.prod_empty,one_mul,Nat.cast_zero,zero_add] at h
 rw [Od,← Fin.prod_univ_eq_prod_range]
 exact h
lemma Zsd {s:ℕ} (hs:0 < s) (m:ℕ):
  Od s m*ZaC s (1+2*m) 2=ZaC s 1 2:=by
 induction m with
 | zero=> simp [Od]
 | succ m ih=>
  rw [← ih,ZaG (a:=1+2*m) hs (by decide),Od,Finset.prod_range_succ,
   show 1+2*(m+1)=1+2*m+2 by omega,mul_assoc]
  simp [Od]
lemma Zse {d n s:ℕ} (hs:0 < s) (hd:d=2*n):
  dPack s 0 d*Od s n=dPack s 0 n*denC s n*ZeL d s 1:=by
 let f (a:ℕ):=ZaC s (1+d+a) 2
 let u (i:ℕ):=ZbX s 1 (0+1+2*(n+i))
 let v (i:ℕ):=1-qInt s (1+2*((n+i:ℕ):ℤ))
 have he:ZeL d s 1=(∏ a∈ Finset.range (2*n+1),f a)⁻¹:=by
  simp [ZeL,f,hd]
 have hz:(∏ a∈ Finset.range (2*n+1),f a)≠ 0:=
  Finset.prod_ne_zero_iff.mpr fun a _=> ZaH hs (by omega)
 have hx (i:ℕ):u i*(f (2*i)*f (2*i+1))=ZaC s 1 1*v i:=by
  unfold u v f
  have hp:=splitP hs one_pos (1+d+2*i)
  rw [mul_one] at hp
  rw [← Nat.add_assoc _ (2*i) 1,hp,
   show 1+d+2*i=1+(2*(n+i)) by omega,show 0+1+2*(n+i)=2*(n+i)+1 by omega,
   ZbY,mul_right_comm,Nat.add_comm (2*(n+i)) 1,Zlx hs]
  simp
 have ho:Od s n*(∏ i∈ Finset.range n,v i)=Od s d:=by
  unfold Od
  rw [show d=n+n by omega,Finset.prod_range_add]
 have ht:(∏ i∈ Finset.range n,u i)*∏ i∈ Finset.range n,(f (2*i)*f (2*i+1))=
   ZaC s 1 1^n*∏ i∈ Finset.range n,v i:=by
  rw [← Finset.prod_mul_distrib]
  simp only [hx,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
 have hsplit:dPack s 0 d=dPack s 0 n*∏ i∈ Finset.range n,u i:=by
  unfold dPack
  rw [show d=n+n by omega,Finset.prod_range_add]
 rw [he,← div_eq_mul_inv,eq_div_iff hz,Finset.prod_range_succ,Zlw,hsplit]
 have hf:f (2*n)=ZaC s (1+2*d) 2:=by unfold f;rw [show 1+d+2*n=1+2*d by omega]
 rw [hf,denC,← Zsd hs d,← ho,← mul_assoc,mul_right_comm _ (Od s n),
   mul_assoc (dPack _ _ _),ht]
 ring
lemma sumOdd (d:ℕ):(∑ a:Fin d,(2*a.val+1:ℤ))=(d:ℤ)^2:=by
 induction d with
 | zero=> simp
 | succ d ih=>
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,ih]
  push_cast
  ring
lemma normC {d n:ℕ} (hd:d=2*n) (hs:0 < scale d):
  let s:=scale d
  ZeN d s 1*(∏ i:Fin d,RF d i.val)*aV s n*denC s n=
   qInt (ts d) ((d:ℤ)^2+2*(aSq n-aSq d)):=by
 intro s
 have hv:Od s d*aV s d≠ 0:=
  mul_ne_zero (Od_ne hs d) (ZeP hs one_pos)
 have he:(∏ i:Fin d,RF d i.val)=qInt (ts d) ((d:ℤ)^2)/Od s d:=by
  rw [Od,← Fin.prod_univ_eq_prod_range,← sumOdd,← Zde,← Finset.prod_div_distrib]
  rfl
 rw [he,ZeN]
 change _/aV s d*_*_*_=_
 apply mul_right_cancel₀ (Od_ne hs n)
 calc
  _=(qInt (ts d) ((d:ℤ)^2)*(Od s n*aV s n)*denC s n*ZeL d s 1)/(Od s d*aV s d):=by
   simp only [div_eq_mul_inv,mul_inv_rev]
   ring
  _=_:=by
   apply (div_eq_iff hv).mpr
   rw [Od_V,Od_V]
   have hq:qInt (ts d) ((d:ℤ)^2+2*(aSq n-aSq d))*qInt s (aSq d)=
     qInt (ts d) ((d:ℤ)^2)*qInt s (aSq n):=by
    unfold s
    rw [qt,qt,← Zaq,← Zaq]
    congr 1
    ring
   linear_combination qInt (ts d) ((d:ℤ)^2)*qInt s (aSq n)*(Zse hs hd).symm -
    Od s n*dPack s 0 d*hq
lemma Zsf (m:ℕ):(∑ i:Fin m,(i.val:ℤ))=m.choose 2:=by
 rw [← Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun i:ℕ=> i),Finset.sum_range_id,Nat.choose_two_right]
lemma Zsg {n:ℕ} (k:Fin (n+1)→ ℕ):
  (∑ i:Fin n,(ZkY k i:ℤ))=((∑ j:Fin (n+1),j.val*k j:ℕ):ℤ)+(n:ℤ)^2-n.choose 2:=by
 have he (j:Fin (n+1)):(∑ i:Fin n,if i.val < j.val then k j else 0)=j.val*k j:=by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=> if i < j.val then k j else 0),← Finset.sum_filter]
  have hr:(Finset.range n).filter (fun i=> i < j.val)=Finset.range j.val:=by
   ext i; simp only [Finset.mem_filter,Finset.mem_range]; omega
  rw [hr,Finset.sum_const,Finset.card_range,smul_eq_mul]
 simp only [ZkY,Nat.cast_add,Nat.cast_sub (Fin.isLt _).le,Finset.sum_add_distrib,
  Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Zsf]
 rw [← Nat.cast_sum,Finset.sum_comm]
 simp_rw [he]
 ring
lemma Zsh {n:ℕ} (k:Fin (n+1)→ ℕ):
  (∑ i:Fin n,(2*i.val+1:ℤ)*ZkY k i)+(∑ i:Fin n,-(2*n+1:ℤ)*i.val)=
   2*(∑ j:Fin (n+1),(j.val.choose 2:ℤ)*k j)+2*aSq n+
   ((∑ j:Fin (n+1),j.val*k j:ℕ):ℤ)+n:=by
 have h:=Zlz k
 rw [← Finset.mul_sum,Zsf] at h
 simp only [add_mul,one_mul,mul_assoc,mul_comm (↑(Fin.val _):ℤ) (↑(ZkY _ _):ℤ),
  Finset.sum_add_distrib,← Finset.mul_sum,Zsf,Zsg]
 linarith only [h,ZdK n]
lemma expC {n d:ℕ} (k:Fin (n+1)→ ℕ) (hd:d=2*n):
  let K:=Zaa k
  let M:=K+n+1
  2*((K:ℤ)*d.choose 2 - ∑ i:Fin (n+1),(i.val.choose 2:ℤ)*k i)+
   (∑ r:Fin (K+d),(r.val:ℤ))-(((∑ i:Fin (n+1),i.val*k i:ℕ):ℤ)+K.choose 2)+
   ((d:ℤ)^2+2*(aSq n-aSq d))+(-(M:ℤ)*(d:ℤ)^2)+
   (∑ i:Fin n,(2*i.val+1:ℤ)*ZkY k i)+(∑ i:Fin n,-(2*n+1:ℤ)*i.val)=0:=by
 intro K M
 rw [add_assoc _ (∑ i:Fin n,(2*i.val+1:ℤ)*ZkY k i),Zsh,Zsf]
 have h:=ZdK (K+d)
 have e:=ZdK d
 have u:=Zly d
 unfold M
 subst d
 push_cast at*
 apply mul_left_cancel₀ (by decide:(6:ℤ)≠ 0)
 rw [mul_zero]
 linear_combination (norm:=ring) 6*(K:ℤ)*e+3*h-3*(ZdK K)+4*(Zly n)-2*u
lemma Zsi {n d:ℕ} (hd:d=2*n) (M:ℕ):
  (∏ i:Fin n,CR d M i.val)*(∏ i:Fin n,CR d M (n+i.val))=
   qInt (ts d) (-(M:ℤ)*(d:ℤ)^2):=by
 have h:(∏ i:Fin d,CR d M i.val)=qInt (ts d) (-(M:ℤ)*(d:ℤ)^2):=by
  unfold CR
  rw [Zde,← Finset.mul_sum,sumOdd]
 rw [← h,Fin.prod_univ_eq_prod_range (CR d M),Fin.prod_univ_eq_prod_range (CR d M),
  Fin.prod_univ_eq_prod_range (fun i=> CR d M (n+i)),show d=n+n by omega,Finset.prod_range_add]
end TypeAFactors
section DBridge
open Finset
open PowerSeries (coeff X expand)
open OMA.S_arxiv_2106_06262 (factors generatingSection partitionCount)

open OMA.S_arxiv_2106_06262 (commonMultiplicity evenWidthIdentity)
lemma Zsj {n:ℕ} (k:Fin (n+1)→ ℕ) (m N:ℕ) (hl:(2*n+2*Zaa k+1)≤ m):
  ZlA N (cNumer k m)=ZlA N (dEuler N (commonMultiplicity k m)):=by
 let P:=fun a=> ZaB 1 a m
 let Q:=ZlA N
 have hm:0 < m:=by omega
 have ht (a:ℕ) (ha:0 < a) (hb:a < m):
   Q (P a)*Q (P (m-a))=Q (dEuler N (mult m a)):=by
  have he:mult m a=fun d=> (if d%m=a%m then 1 else 0)+(if d%m=(m-a)%m then 1 else 0):=by
   funext d
   have h:(d+a)%m=0↔ d%m=(m-a)%m:=by
    have hx:(m-a+a)%m=0:=by rw [Nat.sub_add_cancel hb.le,Nat.mod_self]
    rw [← hx]
    exact ⟨fun h=> Nat.ModEq.add_right_cancel' a h,fun h=> Nat.ModEq.add_right a h⟩
   simp only [mult,h]
  rw [he,Zno,map_mul]
  simp only [Q,P,dAP N ha hb.le,dAP N (show 0 < m-a by omega) (show m-a≤ m by omega)]
 have he:Q (P m)=Q (dEuler N (fun d=> if d%m=0 then 1 else 0)):=by
  simpa only [Nat.mod_self] using dAP N hm le_rfl
 rw [show commonMultiplicity k m=_ from funext (common_eq k m)]
 simp only [cNumer,Zla,Zno,Znp,map_mul,map_pow,map_prod]
 congr 1
 ·rw [Znq,map_pow]; exact congrArg (·^n) he
 congr 1
 ·apply prod_congr rfl
  intro i _
  have h:=ZrL k i
  unfold ZrE at h
  exact ht _ h.1 (by omega)
 apply prod_congr rfl
 intro i _
 apply prod_congr rfl
 intro j hj
 have hi:=ZrL k i
 unfold ZrE at hi
 have hj':=Zne k i j (mem_filter.mp hj).2
 exact congrArg₂ (·*·) (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))
variable {n:ℕ}
open OMA.S_arxiv_2106_06262 (oddWidthIdentity congruenceRow shifted)
def extra (k:Fin (n+1)→ ℕ) (j:ℕ):=
 ((congruenceRow (shifted k)).filter (fun a=> j % (2*(Zaa k+n+1))==a % (2*(Zaa k+n+1)))).length
def moreP (k:Fin (n+1)→ ℕ):=
 let M:=Zaa k+n+1
 let P:=fun a=> ZaB 1 a (2*M)
 P M*∏ i,(P (M-ZkY k i)*P (M+ZkY k i))
lemma moreQ (k:Fin (n+1)→ ℕ) (N:ℕ):
  ZlA N (moreP k)=ZlA N (dEuler N (extra k)):=by
 let M:=Zaa k+n+1
 let f (a j:ℕ):=if j%(2*M)=a%(2*M) then 1 else 0
 have e:extra k=fun j=> f M j+∑ i,(f (M-ZkY k i) j+f (M+ZkY k i) j):=by
  funext j
  have hl (t:List ℕ):
    (t.filter (fun a=> j % (2*M)==a % (2*M))).length=(t.map (fun a=> f a j)).sum:=by
   induction t with
   | nil=> rfl
   | cons a t ih=>
    simp only [List.filter_cons,beq_iff_eq,List.map_cons,List.sum_cons,← ih]
    unfold f
    split <;> simp [add_comm]
  exact (hl (congruenceRow (shifted k))).trans (extra_eq k (fun a=> f a j))
 rw [e]
 simp only [moreP,Zno,Znp,map_prod,map_mul]
 congr 1
 ·exact dAP N (show 0 < M by unfold M; omega) (by omega)
 apply prod_congr rfl
 intro i _
 have hi:=ZrL k i
 unfold ZrE at hi
 exact congrArg₂ (·*·) (dAP N (show 0 < M-ZkY k i by unfold M; omega)
  (show M-ZkY k i≤ 2*M by omega)) (dAP N (show 0 < M+ZkY k i by omega)
  (show M+ZkY k i≤ 2*M by unfold M; omega))
lemma Zsk {s:ℕ} (hs:0 < s) (k:Fin (n+1)→ ℕ)
  (h:ZaJ s (partitionCount (2*n+1) k)*denC s n=numC s k):oddWidthIdentity k:=by
 let m:=2*(Zaa k+n+1)
 have hm:0 < m:=by unfold m; omega
 let φ:=HahnSeries.ofPowerSeries ℤ ℚ
 let E:=expand (R:=ℚ) s hs.ne'
 have hw:φ (E (countP (partitionCount (2*n+1) k)))=ZaJ s (partitionCount (2*n+1) k):=by
  congr 1
  apply PowerSeries.ext
  intro a
  simp only [E,countP,PowerSeries.coeff_expand,PowerSeries.coeff_mk]
 have he:countP (partitionCount (2*n+1) k)*(ZaB 1 1 1^n*ZaB 1 1 2)=
   cNumer k m*moreP k:=by
  have hinj:Function.Injective (fun a=> φ (E a)):=by
   intro a b h
   apply PowerSeries.ext
   intro i
   simpa only [E,PowerSeries.coeff_expand_mul] using
    congrArg (coeff (s*i)) (HahnSeries.ofPowerSeries_injective (show φ (E a)=φ (E b) from h))
  apply hinj
  simp only [E,cNumer,moreP,Zla,map_mul,map_prod,map_pow,Znn hs hm,Znn hs (show 0 < 2*(Zaa k+n+1) from hm),
   Znn hs one_pos,Znn hs (by decide:0 < 2)]
  rw [hw]
  exact h
 intro N
 have hden:ZlA N (ZaB 1 1 1^n*ZaB 1 1 2)=
   ZlA N (dEuler N (fun j=> n+j%2)):=by
  have hp:=Znq N 1 n
  have hq:=dAP N (a:=1) one_pos le_rfl
  simp only [Nat.mod_one,if_true] at hp hq
  have ht:(fun j:ℕ=> n+j%2)=fun j=> n+(if j%2=1%2 then 1 else 0):=by
   funext j; split <;> omega
  rw [ht,Zno,hp,map_mul,map_mul,map_pow,map_pow,hq,dAP N one_pos (show 1≤ 2 by decide)]
 have hz:=congrArg (ZlA N) he
 have hl:(2*n+2*Zaa k+1)≤ m:=by unfold m; omega
 rw [map_mul,hden,map_mul,Zsj k m N hl,moreQ,← map_mul (ZlA N) (dEuler N (commonMultiplicity k m)),← Zno,← Znt,
  ← Zns,← Zns,← map_mul,← map_mul] at hz
 have hc:=ZlB.mp hz N le_rfl
 rw [Znr,Znr] at hc
 have hp:2*n+2*(∑ i,k i)+2=m:=by unfold m Zaa; omega
 try dsimp only
 rw [hp]
 change (generatingSection (2*n+1) k N*factors N (fun j=> n+j%2)).coeff N=
  (factors N (fun j=> commonMultiplicity k m j+extra k j)).coeff N
 exact_mod_cast hc

end DBridge
lemma pivC {n:ℕ} (k:Fin (n+1)→ ℕ):
  (∏ i:Fin (Zaa k),cpiv k i.val)=
   qInt (ts (2*n)) (-(((∑ i:Fin (n+1),i.val*k i:ℕ):ℤ)+(Zaa k).choose 2)):=by
 unfold cpiv dPivot
 rw [Zde,Finset.sum_neg_distrib,Finset.sum_add_distrib,Zsf,← Nat.cast_sum,Zlr]
set_option maxHeartbeats 1200000 in
lemma Zsl {n:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ):
  let s:=scale (2*n)
  ZaJ s (partitionCount (2*n+1) k)*denC s n=
   ZrI (s:=s) .typeA (by simpa [ZkA] using hn) (by unfold s scale;omega) k:=by
 intro s
 have hd:0 < 2*n:=by omega
 have hs:0 < s:=by unfold s scale;omega
 let K:=Zaa k
 let M:=K+n+1
 let d:=2*n
 let V:=aV s n
 let T:=ts d
 let Z:=ZrI .typeA (by simpa [ZkA] using hn) hs k
 let W:=ZaJ s (partitionCount (2*n+1) k)
 have he:Zkz d s k*(∏ r:Fin (K+d),qInt T r.val)*
   (∏ i:Fin K,cpiv k i.val)*(-1)^(∑ i:Fin (n+1),i.val*k i)*
   (ZeN d s 1*(∏ a:Fin d,RF d a.val)*V*denC s n)*
   ((∏ i:Fin n,CR d M i.val)*∏ i:Fin n,CR d M (n+i.val))*
   (∏ i:Fin n,Zsb k d i)*qInt T (∑ j:Fin n,-(2*n+1:ℤ)*j.val)=1:=by
  have hsign (x:ℕ) (a b c:Zao):
    (-1)^x*a*b*c*(-1)^x=a*b*c:=by
   rw [mul_comm _ ((-1:Zao)^x),← mul_assoc,← mul_assoc,← mul_assoc,← mul_pow]
   simp
  unfold Zkz Zsb V T s d M K
  simp only [bitP,Nat.sub_self,Nat.sub_zero]
  rw [hsign,qt,pivC k,normC rfl hs,Zsi rfl,Zde,Zde]
  simp only [← Zaq,← sub_eq_add_neg]
  rw [expC k rfl,Zap]
 have h:=frameC k hd
 rw [Zqx,Zsc k hn hd,Zqz hn rfl] at h
 change W*denC s n=Z
 have nz (x:ℚ) (h:x≠ 0):(HahnSeries.C x:Zao)≠ 0:=by
  intro hx
  apply h
  have hcoeff:=congrArg (fun f:Zao=> f.coeff 0) hx
  change (HahnSeries.single (0:ℤ) x).coeff 0=(0:Zao).coeff 0 at hcoeff
  simpa only [HahnSeries.coeff_single_same,HahnSeries.coeff_zero] using hcoeff
 have h2:(2:Zao)≠ 0:=by simpa using nz 2 (by norm_num)
 apply mul_left_cancel₀ h2
 rw [← mul_assoc]
 unfold W
 rw [h]
 unfold Z
 simp only [s,V,K,M,T,d,gapP] at he ⊢
 linear_combination 2*ZrI .typeA (by simpa [ZkA] using hn) hs k*he
lemma Zsm {n:ℕ} (hn:1≤ n) (k:Fin (n+1)→ ℕ):
  OMA.S_arxiv_2106_06262.oddWidthIdentity k:=by
 let z:=fun _:Fin (n+1)=> 0
 let s:=scale (2*n)
 have hs:0 < s:=by unfold s scale;omega
 have hz:ZaJ s (partitionCount (2*n+1) z)=1:=by
  rw [show partitionCount (2*n+1) z=_ from funext (Zqm hn z)]
  exact Znk hs n
 apply Zsk hs k
 refine (Zsl hn k).trans (ZrX hs (by unfold s scale;omega)
  (by simpa [ZkA] using hn) ?_ k)
 exact (Zsl hn z).symm.trans (by rw [hz,one_mul])
lemma oddGoal:∀ (ℓ:ℕ) (k:Fin (ℓ+1)→ ℕ),2≤ ℓ→ 0 < ∑ i,k i→
  OMA.S_arxiv_2106_06262.oddWidthIdentity k:=fun _ k hn _=> Zsm (by omega) k

end C

end
end OMA.CMPP
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06262.main := ⟨OMA.CMPP.C.oddGoal, OMA.CMPP.A.evenGoal⟩
