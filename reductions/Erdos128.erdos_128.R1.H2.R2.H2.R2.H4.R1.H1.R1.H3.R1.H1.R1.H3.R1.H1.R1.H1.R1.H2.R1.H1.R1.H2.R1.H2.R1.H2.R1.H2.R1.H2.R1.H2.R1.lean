import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Lower the overlap budget using opposite shifts on the two colors in the complement. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (B D : Set V) (s t : ℚ),
 let k : ℚ := Fintype.card V
 let L : ℚ := (G.induce D).edgeSet.ncard
 let f : ℚ := (∑ x∈D.toFinset,#(B.toFinset.filter (G.Adj x)) : ℕ)
 G.IsIndepSet B → Disjoint B D → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
 k/2 ≤ s*D.ncard+t*B.ncard →
 (∀ w:V → ℚ,(∀ x,0≤w x∧w x≤1) → (↑(Fintype.card V/2):ℚ)≤∑ x,w x →
 k^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 k^2<50*(L*s^2+f*s*t)) ∧
 (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (B C T D : Set V),
 let k:ℚ:=Fintype.card V; let r:ℚ:=D.ncard; let q:=k/2-B.ncard
 let s:=q/r; let l:ℚ:=C.ncard/r; let h:=s*(1-s)^2*l*(1-l)
 G.IsIndepSet B → G.IsIndepSet C → G.IsIndepSet T →
 Disjoint B C → Disjoint B T → Disjoint C T → C∪T=D → 0<q → q≤r →
 (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(Fintype.card V/2):ℚ)≤∑ x,w x→
 k^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 k^2*r<50*q*((s-h)*(G.induce D).edgeSet.ncard+
 (∑ x∈D.toFinset,#(B.toFinset.filter (G.Adj x)) : ℕ)))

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
 let s:=q/r; let l:ℚ:=(D∩{x|c x=c u}).ncard/r
 let h:=s*(1-s)^2*l*(1-l)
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
 n≤2*(b+d z)→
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
 0<h→0<E D→j*(b*(2*b*q+(d v:ℚ)^2+(d z:ℚ)^2)+k/2*(b*(q+r)+t*(b+t-k/2)))<50*b*q*((2*b+t-k/2)*e+k/2*(1+s-h)*E D)→
 ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ⟨weighted,shifted⟩ residual V _ G _ c u v n e N d E R g cycleVertex z A B b S D F k j q r t m p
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
  let C := D∩{x | c x=c u}
  let T := D\C
  have hCT : Disjoint C T := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hCD : C⊆D := Set.inter_subset_left
  have hTD : T⊆D := Set.sdiff_subset
  have hpart : C∪T=D := Set.union_sdiff_cancel hCD
  have hC : G.IsIndepSet C := by
    intro x hx y hy _ hxy
    exact c.valid hxy (hx.2.trans hy.2.symm)
  have hTcolor (x : V) (hx : x∈T) : c x=c (cycleVertex 2) := by
    have hxu : c x≠c u := fun heq => hx.2 ⟨hx.1,heq⟩
    have hxv : c x≠c v := fun heq => hx.1 (Or.inr heq)
    have huv' := c.valid huv
    by_contra hxc
    have neqVal (a b : Fin 3) (h : a≠b) : a.val≠b.val :=
      fun hv => h (Fin.ext hv)
    have a := neqVal _ _ hxu
    have b := neqVal _ _ hxv
    have d := neqVal _ _ hxc
    have e := neqVal _ _ huv'
    have f := neqVal _ _ hc2u
    have g := neqVal _ _ hc2v
    omega
  have hT : G.IsIndepSet T := by
    intro x hx y hy _ hxy
    exact c.valid hxy ((hTcolor x hx).trans (hTcolor y hy).symm)
  have hoverlap := shifted V G B C T D hB hC hT (hBD.mono_right hCD)
    (hBD.mono_right hTD) hCT hpart hq hqr hcut
  let s := q/r
  let l : ℚ := (C.ncard:ℚ)/r
  let h := s*(1-s)^2*l*(1-l)
  have h12 : G.Adj (cycleVertex 1) (cycleVertex 2) := hcycle 1
  have h23 : G.Adj (cycleVertex 2) (cycleVertex 3) := hcycle 2
  have h34 : G.Adj (cycleVertex 3) (cycleVertex 4) := hcycle 3
  have hz1 : G.Adj z (cycleVertex 1) := hcycle 0
  have hz4 : G.Adj z (cycleVertex 4) := (hcycle 4).symm
  have hDv (i : Fin 5) : cycleVertex i∉N v :=
    fun hx => (g i).2.2 (Or.inr hx)
  have hDz2 : cycleVertex 2∉N z := fun hx =>
    (G.isIndepSet_neighborSet_of_triangleFree ht z) hz1 hx h12.ne h12
  have hDz3 : cycleVertex 3∉N z := fun hx =>
    (G.isIndepSet_neighborSet_of_triangleFree ht z) hx hz4 h34.ne h34
  have hD2 : cycleVertex 2∈D := fun hx =>
    hx.elim (fun ha => ha.elim (hDv 2) hDz2) hc2v
  have hD3 : cycleVertex 3∈D := fun hx =>
    hx.elim (fun ha => ha.elim (hDv 3) hDz3) (fun hb => c.valid huv (hc3.symm.trans hb))
  have hC3 : cycleVertex 3∈C := ⟨hD3,hc3⟩
  have hT2 : cycleVertex 2∈T := ⟨hD2,fun hx => hc2u hx.2⟩
  have hCpos : 0<(C.ncard:ℚ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite C)).mpr ⟨cycleVertex 3,hC3⟩
  have hTpos : 0<(T.ncard:ℚ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite T)).mpr ⟨cycleVertex 2,hT2⟩
  have hcadd : (C.ncard:ℚ)+T.ncard=r := by
    have hc := Set.ncard_union_eq hCT
    rw [hpart] at hc
    dsimp only [r]
    exact_mod_cast hc.symm
  have hr : 0<r := hq.trans_le hqr
  have hs : 0<s := div_pos hq hr
  have hs1 : s<1 := (div_lt_one hr).mpr (by dsimp only [q]; linarith only [hsumq,hsizeq])
  have hl : 0<l := div_pos hCpos hr
  have hl1 : l<1 := (div_lt_one hr).mpr (by linarith only [hcadd,hTpos])
  have hshift : 0<h := by
    dsimp only [h]
    positivity
  have hEpos : 0<E D := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    refine ⟨s(⟨cycleVertex 2,hD2⟩,⟨cycleVertex 3,hD3⟩), ?_⟩
    simpa using h23
  change j*r<50*q*((s-h)*(E D:ℚ)+F D B) at hoverlap
  have hcover' := mul_lt_mul_of_pos_left hcoverq hq
  have hfloor' := mul_le_mul_of_nonneg_left hfloor.le hbt
  have hoverlap' := mul_le_mul_of_nonneg_left hoverlap.le hb
  have hcount' := congrArg (fun z : ℚ => 50*b*q*z) hcountq
  change 50*b*q*((E (S v):ℚ)+E (S z)+E A+F A B+F D B)=50*b*q*((e:ℚ)+E D) at hcount'
  have hupper : j*(b*(q+r)+t*(b+t-k/2))<
      50*b*q*(e+(1+s-h)*E D-((E (S v):ℚ)+E (S z))) := by
    linarith only [hcover',hfloor',hoverlap',hcount']
  have hu := mul_lt_mul_of_pos_left hupper (show 0<k/2 by positivity)
  have hl := mul_le_mul_of_nonneg_left hlower.le hb
  have hcmp : j*(b*(m*q+p v+p z)+k/2*(b*(q+r)+t*(b+t-k/2)))<
      50*b*q*((m-k/2)*e+k/2*(1+s-h)*E D) := by
    linarith only [hu,hl]
  have hp : m*q+p v+p z=2*(b:ℚ)*q+(d v:ℚ)^2+(d z:ℚ)^2 := by
    dsimp only [m,p,q]
    rw [hAq]
    ring
  rw [hp] at hcmp
  exact residual V G c u v g ht huv hdu he hhi h4 hmax hR hhalf hERlo hERhi
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow hz hc1 hc3 hc24 hc2u hc2v
    hcut hroom hdisj hcase hfloors hpads hjoint hcount hcross hcap hshift hEpos hcmp

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
