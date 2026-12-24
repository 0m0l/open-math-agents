import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Retain the exact overlap weight when combining the anchor and edge budgets. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (B D : Set V) (s t : ℚ),
 let k : ℚ := Fintype.card V
 let L : ℚ := (G.induce D).edgeSet.ncard
 let f : ℚ := (∑ x∈D.toFinset,#(B.toFinset.filter (G.Adj x)) : ℕ)
 G.IsIndepSet B → Disjoint B D → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
 k/2 ≤ s*D.ncard+t*B.ncard →
 (∀ w:V → ℚ,(∀ x,0≤w x∧w x≤1) → (↑(Fintype.card V/2):ℚ)≤∑ x,w x →
 k^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 k^2<50*(L*s^2+f*s*t)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (c:G.Coloring (Fin 3))(u v:V),
 let n:=Fintype.card V; let e:=G.edgeSet.ncard; let N:=G.neighborSet
 let d x:=(N x).ncard; let E (S:Set V):=(G.induce S).edgeSet.ncard
 let R:=Set.univ \ (N u∪N v)
 ∀ (g:Fin 5→R),
 let x i:=(g i).1; let z:=x 0; let A:=N v∪N z; let B:={x | c x=c v}; let b:=B.ncard
 let S a:=(B∪N a)ᶜ; let D:=(A∪B)ᶜ
 let F (X Y:Set V):=∑ x∈X.toFinset,#(Y.toFinset.filter (G.Adj x))
 let k:ℚ:=n; let j:=k^2
 let q:=k/2-b; let r:ℚ:=D.ncard; let t:ℚ:=A.ncard
 let m:=2*(b:ℚ)+t; let p a:=((b:ℚ)+d a-k/2)*d a
 G.CliqueFree 3→G.Adj u v→d u≤d v→3*n^2<25*e→8*e≤n^2→4*e≤n*(d u+d v)→
 (∀ x y,G.Adj x y→d x+d y≤d u+d v)→d u+d v+R.ncard=n→n≤2*R.ncard→
 n^2<50*E R→200*E R<9*n^2→(∀ x,10*d x<3*n)→
 (∀ i,4*n<13*{x|c x=i}.ncard)→(∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
 (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→(∀ i,G.Adj (x i) (x (i+1)))→
 Function.Injective g→(∀ y,#(univ.filter fun i=>G.Adj y (x i))≤2)→
 (∀ (y:R) i,G.Adj (x (i-1)) y.1→G.Adj (x (i+1)) y.1→d y.1≤d (x i))→
 (∀ i,4*d (x i)≤n)→c z=c v→c (x 1)=c u→c (x 3)=c u→
 c (x 2)=c (x 4)→c (x 2)≠c u→c (x 2)≠c v→
 (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
 j<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
 (∀ i,n<2*(d u+{x|c x=i}.ncard))→Disjoint (N v) (N z)→
 2*A.ncard<n→178*n<325*(b+d v)→n≤2*(b+d z)→
 (∀ a (X Y : Set V),a=v∨a=z→(X⊆B∧Y⊆N a∨Y⊆B∧X⊆N a)→
 n≤2*(X.ncard+Y.ncard)→j*Y.ncard<50*F X Y*(k/2-X.ncard))→
 (∀ a,a=v∨a=z→let s:=S a
 ∀ T,T=B∨T=N a→2*s.ncard≤n→n≤2*(s.ncard+T.ncard)→
 j*T.ncard<50*(E s*T.ncard+(k/2-s.ncard)*F s T))→
 (∀ a,a=v∨a=z→let s:=S a; let m:ℚ:=(b:ℚ)+d a
 (E s:ℚ)+F s B+F s (N a)+F B (N a)=e ∧
 j*m<50*(k/2*E s+(m-k/2)*((e:ℚ)-F B (N a))) ∧
 j*(m*(k/2-b)+(m-k/2)*d a)<50*(k/2-b)*(k/2*E s+(m-k/2)*e))→
 E (S v)+E (S z)+E A+F A B+F D B=e+E D→
 F A B=F B (N v)+F B (N z)→4*E D≤D.ncard^2→
 j*(b*(m*q+p v+p z)+k/2*(b*(q+r)+t*(b+t-k/2)))<50*b*q*((m-k/2)*e+k*r*(r+q)/8)→
 ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  have compare (k b t r e a f x s y q m P : ℚ)
      (hq : 0 < q) (hb : 0 ≤ b) (hk : 0 < k) (hbt : 0 ≤ b+t-k/2)
      (hr : 0 < r)
      (hcover : k^2*b < 50*(a*b+(k/2-t)*f))
      (hfloor : k^2*t < 50*q*f)
      (hoverlap : k^2*r < 50*q*((q/r)*s+x))
      (hcap : 4*s≤r^2)
      (hcount : y+a+f+x=e+s)
      (hlower : k^2*(m*q+P)<50*q*(k/2*y+(m-k)*e)) :
      k^2*(b*(m*q+P)+k/2*(b*(q+r)+t*(b+t-k/2)))<50*b*q*((m-k/2)*e+k*r*(r+q)/8) := by
    have hcover' := mul_lt_mul_of_pos_left hcover hq
    have hfloor' := mul_le_mul_of_nonneg_left hfloor.le hbt
    have hoverlap' := mul_le_mul_of_nonneg_left hoverlap.le hb
    have hratio : q/r*r=q := div_mul_cancel₀ q hr.ne'
    have hc : (1+q/r)*r^2=r*(r+q) := by linear_combination r*hratio
    have hcap' := mul_le_mul_of_nonneg_left hcap
      (show 0≤(1+q/r) by linarith only [div_nonneg hq.le hr.le])
    rw [hc] at hcap'
    have hcap'' := mul_le_mul_of_nonneg_left hcap'
      (show 0≤(25/2)*b*q from mul_nonneg (mul_nonneg (by norm_num) hb) hq.le)
    have hcount' := congrArg (fun z : ℚ => 50*b*q*z) hcount
    change 50*b*q*(y+a+f+x)=50*b*q*(e+s) at hcount'
    have hupper : k^2*(b*(q+r)+t*(b+t-k/2))<50*b*q*(e+r*(r+q)/4-y) := by
      linarith only [hcover', hfloor', hoverlap', hcap'', hcount']
    have hu := mul_lt_mul_of_pos_left hupper (show 0<k/2 by positivity)
    have hl := mul_le_mul_of_nonneg_left hlower.le hb
    linarith only [hu, hl]
  intro weighted residual V _ G _ c u v n e N d E R g cycleVertex z A B b S D F k j q r t m p
    ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi hdeg hclasses hind hpair
    hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v hcut hroom
    hdisj hsize hsmall hcase hfloors hpads hjoint hcount hcross hcap _
  classical
  have hB : G.IsIndepSet B :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hBV : Disjoint B (N v) :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hy hx.symm
  have hBZ : Disjoint B (N z) :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hy (hz.trans hx.symm)
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    ha.elim (Set.disjoint_left.mp hBV.symm · hb) (Set.disjoint_left.mp hBZ.symm · hb)
  have hBD : Disjoint B D :=
    (show Disjoint (A∪B) D from disjoint_compl_right).mono_left (fun _ h => Or.inr h)
  have hA : A.ncard = d v+d z := Set.ncard_union_eq hdisj
  have hmass : A.ncard+b+D.ncard=n := by
    change A.ncard + B.ncard + ((A∪B)ᶜ : Set V).ncard = Fintype.card V
    rw [← Set.ncard_union_eq hAB, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hB8 := hind B hB
  have hB8q : 8*(b:ℚ)<3*k := by
    change 8*(B.ncard:ℚ)<3*(n:ℚ)
    exact_mod_cast hB8
  have hb : 0≤(b:ℚ) := Nat.cast_nonneg _
  have hAq : t=(d v:ℚ)+d z := by
    dsimp only [t]
    exact_mod_cast hA
  have hsumq : t+b+r=k := by
    change (A.ncard:ℚ)+b+D.ncard=(n:ℚ)
    exact_mod_cast hmass
  have hsizeq : 2*t<k := by
    change 2*(A.ncard:ℚ)<(n:ℚ)
    exact_mod_cast hsize
  have hcaseq : k≤2*((b:ℚ)+d z) := by
    change (n:ℚ)≤2*((b:ℚ)+d z)
    exact_mod_cast hcase
  have hq : 0<q := by dsimp only [q]; linarith only [hb,hB8q]
  have hk : 0<k := by dsimp only [q] at hq; linarith only [hq,hb]
  have hqr : q≤r := by dsimp only [q]; linarith only [hsumq,hsizeq]
  have hbt : 0≤(b:ℚ)+t-k/2 := by
    have hdv : 0≤(d v:ℚ) := Nat.cast_nonneg _
    linarith only [hAq,hcaseq,hdv]
  have hvsize : n≤2*(b+d v) := by omega
  have hfV := hfloors v B (N v) (Or.inl rfl)
    (Or.inl ⟨fun _ h => h, fun _ h => h⟩) hvsize
  have hfZ := hfloors z B (N z) (Or.inr rfl)
    (Or.inl ⟨fun _ h => h, fun _ h => h⟩) hcase
  have hcrossq : (F A B:ℚ)=F B (N v)+F B (N z) := by exact_mod_cast hcross
  have hfloor : j*t<50*q*F A B := by
    change j*(d v:ℚ)<50*(F B (N v):ℚ)*q at hfV
    change j*(d z:ℚ)<50*(F B (N z):ℚ)*q at hfZ
    rw [hAq,hcrossq]
    nlinarith only [hfV,hfZ]
  have hv := (hjoint v (Or.inl rfl)).2.2
  have hz' := (hjoint z (Or.inr rfl)).2.2
  change j*(((b:ℚ)+d v)*q+p v)<50*q*(k/2*E (S v)+((b:ℚ)+d v-k/2)*e) at hv
  change j*(((b:ℚ)+d z)*q+p z)<50*q*(k/2*E (S z)+((b:ℚ)+d z-k/2)*e) at hz'
  have hlower : j*(m*q+(p v+p z))<
      50*q*(k/2*((E (S v):ℚ)+E (S z))+(m-k)*e) := by
    dsimp only [m]
    rw [hAq]
    nlinarith only [hv,hz']
  have hcountq : (E (S v):ℚ)+E (S z)+E A+F A B+F D B=(e:ℚ)+E D := by
    exact_mod_cast hcount
  have hcapq : 4*(E D:ℚ)≤r^2 := by
    dsimp only [r]
    exact_mod_cast hcap
  have hr : 0<r := hq.trans_le hqr
  have hbpos : 0<(b:ℚ) := by
    have hc := hclasses (c v)
    change 4*n<13*b at hc
    have hc' : 4*k<13*(b:ℚ) := by
      change (4:ℚ)*(n:ℚ)<13*(b:ℚ)
      exact_mod_cast hc
    linarith only [hc',hk]
  have hcoverq : j*(b:ℚ)<50*((E A:ℚ)*b+(k/2-t)*F A B) := by
    let s : ℚ := (k/2-t)/b
    have hs0 : 0 ≤ s := div_nonneg (by linarith only [hsizeq]) hb
    have hs1 : s ≤ 1 := (div_le_one hbpos).mpr (by linarith only [hbt])
    have hsb : s*b=k/2-t := div_mul_cancel₀ _ hbpos.ne'
    have hm : k/2≤1*(A.ncard:ℚ)+s*B.ncard := by
      change k/2≤1*t+s*b
      linarith only [hsb]
    have hw := weighted V G B A 1 s hB hAB.symm (by norm_num) le_rfl hs0 hs1 hm hcut
    change j<50*((E A:ℚ)*1^2+F A B*1*s) at hw
    have hw' := mul_lt_mul_of_pos_right hw hbpos
    linear_combination hw' + 50*(F A B:ℚ)*hsb
  have hoverlap : j*r<50*q*((q/r)*(E D:ℚ)+F D B) := by
    have hqr' : q/r*r=q := div_mul_cancel₀ _ hr.ne'
    have hm : k/2≤q/r*(D.ncard:ℚ)+1*B.ncard := by
      change k/2≤q/r*r+1*b
      rw [hqr']
      dsimp only [q]
      linarith only []
    have hw := weighted V G B D (q/r) 1 hB hBD (div_nonneg hq.le hr.le)
      ((div_le_one hr).mpr hqr) (by norm_num) le_rfl hm hcut
    change j<50*((E D:ℚ)*(q/r)^2+F D B*(q/r)*1) at hw
    have hw' := mul_lt_mul_of_pos_right hw hr
    linear_combination hw' + 50*((q/r)*(E D:ℚ)+F D B)*hqr'
  have hcmp := compare k b t r e (E A) (F A B) (F D B) (E D) ((E (S v):ℚ)+E (S z))
    q m (p v+p z) hq hb hk hbt hr hcoverq hfloor hoverlap hcapq hcountq hlower
  rw [← add_assoc] at hcmp
  exact residual V G c u v g ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v
    hcut hroom hdisj hsize hsmall hcase hfloors hpads hjoint hcount hcross hcap hcmp

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
