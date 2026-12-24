import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Project the anchor and complement cuts into the four-block edge budget. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (B P Q : Set V),
 let W := ((P∪Q)∪B)ᶜ; let S := (P∪B)ᶜ
 let E (X : Set V) := (G.induce X).edgeSet.ncard
 let F (X Y : Set V) := ∑ x∈X.toFinset, #(Y.toFinset.filter (G.Adj x))
 G.CliqueFree 3 → G.IsIndepSet B → G.IsIndepSet P → G.IsIndepSet Q →
 Disjoint B P → Disjoint B Q → Disjoint P Q →
 (∀ X Y, F X Y = F Y X) ∧ F B B = 0 ∧ F P P = 0 ∧ F Q Q = 0 ∧
 E (P∪Q) = F P Q ∧ F (P∪Q) B = F B P + F B Q ∧
 S.ncard = Q.ncard + W.ncard ∧ B.ncard + P.ncard + S.ncard = Fintype.card V ∧
 E S = E W + F Q W ∧ 4*E W ≤ W.ncard^2

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
 (c:G.Coloring (Fin 3)) (u v:V),
 let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet
 let d x:=(N x).ncard;let E X:=(G.induce X).edgeSet.ncard
 let R:=Set.univ \ (N u∪N v)
 ∀ g:Fin 5→R,let x i:=(g i).1;let z:=x 0
 let B i:={a | c a=i};let A:=N v∪N z
 let D:Fin 4→Set V:=![B (c v),N v,N z,(A∪B (c v))ᶜ]
 let M i j:ℚ:=((∑ a∈(D i).toFinset,#((D j).toFinset.filter (G.Adj a)) : ℕ) : ℚ)
 let k:ℚ:=n;let b:ℚ:=(D 0).ncard;let p:ℚ:=d v;let q:ℚ:=d z;let r:ℚ:=(D 3).ncard
 let l:=b+p-k/2;let t:=M 3 3/2+M 2 3
 G.CliqueFree 3 → G.Adj u v → d u≤d v → 3*n^2<25*e → 8*e≤n^2 → 4*e≤n*(d u+d v) →
 (∀ a y,G.Adj a y → d a+d y≤d u+d v) → d u+d v+R.ncard=n → n≤2*R.ncard →
 n^2<50*E R → 200*E R<9*n^2 → (∀ a,10*d a<3*n) → (∀ i,4*n<13*(B i).ncard) →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (∀ a y,¬G.Adj a y → 2*(N a∪N y).ncard<n) →
 (∀ i,G.Adj (x i) (x (i+1))) → Function.Injective g → (∀ a,#(univ.filter fun i=>G.Adj a (x i))≤2) →
 (∀ (a:R) i,G.Adj (x (i-1)) a.1 → G.Adj (x (i+1)) a.1 → d a.1≤d (x i)) →
 (∀ i,4*d (x i)≤n) → c z=c v → c (x 1)=c u → c (x 3)=c u →
 c (x 2)=c (x 4) → c (x 2)≠c u → c (x 2)≠c v →
 (∀ w:V→ℚ,(∀ a,0≤w a∧w a≤1) → (↑(n/2):ℚ)≤∑ a,w a →
 k^2<25*∑ a,∑ y,if G.Adj a y then w a*w y else 0) →
 (∀ i,n<2*(d u+(B i).ncard)) → Disjoint (N v) (N z) →
 2*(p+q)<k → 178*k<325*(b+p) → 2*(b+q)<k → 26*q<5*k →
 b+p+q+r=k → (∀ i j,M i j=M j i) → (∀ i:Fin 3,M i.castSucc i.castSucc=0) →
 2*M 3 3≤r^2 → M 3 3=2*(E (D 3):ℚ) →
 (∑ i,∑ j,M i j)=2*(e:ℚ) → (∑ j,M 1 j)≤(d u:ℚ)*p →
 (∀ i,10*(∑ j,M i j)≤3*k*(D i).ncard) →
 k^2*b<50*(M 1 2*b+(k/2-p-q)*(M 0 1+M 0 2)) →
 k^2<50*(t+l*(k/2-p)) →
 k^2*p<50*(t*p+l*((d u:ℚ)*p-M 0 1)) →
 k^2*(b+p)<50*(t*(b+p)+l*((e:ℚ)-t-M 0 1)) →
 (∀ w:Fin 4→ℚ,(∀ i,0≤w i∧w i≤1) → k/2≤∑ i,w i*(D i).ncard →
 k^2<25*∑ i,∑ j,M i j*w i*w j) →
 ∃ T:Set V,n≤2*T.ncard+1∧50*E T≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro count residual V _ G _ c u v n e N d E R g z A C B P S F k D M
    htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper hdeg hclasses hind
    hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v hcut hroom
    hdisj hAsize hAsmall hcoverage hanchor hshort hz hComplement hcore htotal hp hrows hcuts
  classical
  let Q := N z
  let W := D 3
  let b : ℚ := B.ncard
  let p : ℚ := d v
  let q : ℚ := d z
  let r : ℚ := W.ncard
  let l := b+p-k/2
  let t := M 3 3/2+M 2 3
  have hb : G.IsIndepSet B :=
    fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hbp : Disjoint B P :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hy hx.symm
  have hbq : Disjoint B Q :=
    Set.disjoint_left.mpr fun _ hx hy => c.valid hy (h0.trans hx.symm)
  obtain ⟨flip, zeroB, zeroP, zeroQ, edgeA, crossA, sizeS, sizeAll, edgeS, capW⟩ :=
    count V G B P Q htri hb (G.isIndepSet_neighborSet_of_triangleFree htri v)
      (G.isIndepSet_neighborSet_of_triangleFree htri z) hbp hbq hdisj
  have sym (i j : Fin 4) : M i j = M j i := by
    dsimp only [M]
    exact_mod_cast flip (D i) (D j)
  have zero0 : M 0 0 = 0 := by
    change (F B B : ℚ) = 0
    exact_mod_cast zeroB
  have zero1 : M 1 1 = 0 := by
    change (F P P : ℚ) = 0
    exact_mod_cast zeroP
  have zero2 : M 2 2 = 0 := by
    change (F Q Q : ℚ) = 0
    exact_mod_cast zeroQ
  have zeros (i : Fin 3) : M i.castSucc i.castSucc = 0 := by
    fin_cases i
    · exact zero0
    · exact zero1
    · exact zero2
  have hcap : 2*M 3 3 ≤ r^2 := by
    rw [hcore]
    change 2*(2*(E W:ℚ)) ≤ r^2
    change 4*E W ≤ W.ncard^2 at capW
    have hc : (4:ℚ)*E W ≤ r^2 := by
      dsimp only [r]
      exact_mod_cast capW
    linarith only [hc]
  have hs : (S.ncard:ℚ) = q+r := by
    change S.ncard = d z+W.ncard at sizeS
    dsimp only [q,r]
    exact_mod_cast sizeS
  have ha : (A.ncard:ℚ) = p+q := by
    dsimp only [p,q]
    exact_mod_cast hAsize
  have hmass : b+p+q+r=k := by
    change B.ncard+d v+S.ncard=n at sizeAll
    have h : b+p+(S.ncard:ℚ)=k := by
      dsimp only [b,p,k]
      exact_mod_cast sizeAll
    linarith only [h,hs]
  have hsmall : 2*(p+q)<k := by
    rw [← ha]
    dsimp only [k]
    exact_mod_cast hAsmall
  have hcover : 178*k<325*(b+p) := by
    dsimp only [k,b,p]
    exact_mod_cast hcoverage
  have hshort' : 2*(b+q)<k := by
    dsimp only [k,b,q]
    exact_mod_cast hshort
  have hq : 26*q<5*k := by
    dsimp only [q,k]
    exact_mod_cast hz
  have ea : (E A:ℚ) = M 1 2 := by
    change E A = F P Q at edgeA
    change (E A:ℚ) = F P Q
    exact_mod_cast edgeA
  have fa : (F A B:ℚ) = M 0 1+M 0 2 := by
    change F A B = F B P+F B Q at crossA
    change (F A B:ℚ) = (F B P:ℚ)+F B Q
    exact_mod_cast crossA
  have anchor : k^2*b<50*(M 1 2*b+(k/2-p-q)*(M 0 1+M 0 2)) := by
    simpa only [b, ea, fa, ha, sub_add_eq_sub_sub] using hanchor
  have et : (E S:ℚ) = t := by
    change E S = E W+F Q W at edgeS
    have h : (E S:ℚ) = (E W:ℚ)+M 2 3 := by
      change (E S:ℚ) = (E W:ℚ)+F Q W
      exact_mod_cast edgeS
    dsimp only [t]
    rw [h, hcore]
    change (E W:ℚ)+M 2 3 = 2*(E W:ℚ)/2+M 2 3
    ring
  have hl : 0 ≤ l := by
    have hk : 0 ≤ k := Nat.cast_nonneg _
    dsimp only [l]
    linarith only [hcover,hk]
  have hqp : 0 ≤ q := Nat.cast_nonneg _
  have hlp : l ≤ p := by
    dsimp only [l]
    linarith only [hshort',hqp]
  have hlmass : k/2-(S.ncard:ℚ)=l := by
    dsimp only [l]
    linarith only [hmass,hs]
  have comp : k^2<50*(t+l*(k/2-p)) := by
    simpa only [et,hlmass,p] using hComplement
  have hpp : 0 < p := by
    have h : 0 < d v := (Set.ncard_pos (s := P)).2 ⟨u,huv.symm⟩
    dsimp only [p]
    exact_mod_cast h
  let a := l/p
  have ha0 : 0 ≤ a := div_nonneg hl hpp.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hpp).mpr (by simpa only [one_mul] using hlp)
  have hap : a*p=l := div_mul_cancel₀ _ hpp.ne'
  let w : Fin 4 → ℚ := ![0,a,1,1]
  have hw (i : Fin 4) : 0≤w i ∧ w i≤1 := by
    fin_cases i <;> simp [w,ha0,ha1]
  have hwm : k/2 ≤ ∑ i,w i*(D i).ncard := by
    rw [Fin.sum_univ_four]
    change k/2 ≤ 0*b+a*p+1*q+1*r
    rw [hap]
    dsimp only [l]
    linarith only [hmass]
  have hqcut := hcuts w hw hwm
  have splitCut (f : Fin 4 → ℚ) :
      (∑ i,∑ j,M i j*f i*f j) =
        2*(M 0 1*f 0*f 1+M 0 2*f 0*f 2+M 0 3*f 0*f 3+
          M 1 2*f 1*f 2+M 1 3*f 1*f 3+M 2 3*f 2*f 3)+M 3 3*f 3*f 3 := by
    simp only [Fin.sum_univ_four,zero0,zero1,zero2,
      sym 1 0,sym 2 0,sym 3 0,sym 2 1,sym 3 1,sym 3 2]
    ring
  have hquad : (∑ i,∑ j,M i j*w i*w j) = 2*(t+a*(M 1 2+M 1 3)) := by
    rw [splitCut]
    change 2*(M 0 1*0*a+M 0 2*0*1+M 0 3*0*1+
      M 1 2*a*1+M 1 3*a*1+M 2 3*1*1)+M 3 3*1*1 = _
    dsimp only [t]
    ring
  rw [hquad] at hqcut
  have hrow : M 1 2+M 1 3 ≤ (d u:ℚ)*p-M 0 1 := by
    rw [Fin.sum_univ_four,zero1,sym 1 0] at hp
    linarith only [hp]
  have coupled : k^2*p < 50*(t*p+l*((d u:ℚ)*p-M 0 1)) := by
    have hstrict := mul_lt_mul_of_pos_right hqcut hpp
    have hweak := mul_le_mul_of_nonneg_left hrow hl
    calc
      _ < 25*(2*(t+a*(M 1 2+M 1 3)))*p := hstrict
      _ = 50*(t*p+l*(M 1 2+M 1 3)) := by
        rw [← hap]
        ring
      _ ≤ _ := by linarith only [hweak]
  have hbb : 0 < b := by
    have h : 4*n < 13*B.ncard := hclasses (c v)
    dsimp only [b]
    exact_mod_cast (show 0 < B.ncard by omega)
  have hlb : l ≤ b := by
    dsimp only [l]
    have hk : 0 ≤ k := Nat.cast_nonneg _
    linarith only [hsmall,hqp]
  let a' := l/b
  have ha'0 : 0 ≤ a' := div_nonneg hl hbb.le
  have ha'1 : a' ≤ 1 := (div_le_iff₀ hbb).mpr (by simpa only [one_mul] using hlb)
  have ha'b : a'*b=l := div_mul_cancel₀ _ hbb.ne'
  let w' : Fin 4 → ℚ := ![a',0,1,1]
  have hw' (i : Fin 4) : 0≤w' i ∧ w' i≤1 := by
    fin_cases i <;> simp [w',ha'0,ha'1]
  have hwm' : k/2 ≤ ∑ i,w' i*(D i).ncard := by
    rw [Fin.sum_univ_four]
    change k/2 ≤ a'*b+0*p+1*q+1*r
    rw [ha'b]
    dsimp only [l]
    linarith only [hmass]
  have hqcut' := hcuts w' hw' hwm'
  rw [splitCut] at hqcut'
  change k^2 < 25*(2*(M 0 1*a'*0+M 0 2*a'*1+M 0 3*a'*1+
    M 1 2*0*1+M 1 3*0*1+M 2 3*1*1)+M 3 3*1*1) at hqcut'
  have hbcut : k^2*b < 50*(t*b+l*(M 0 2+M 0 3)) := by
    rw [← ha'b]
    dsimp only [t]
    nlinarith only [mul_lt_mul_of_pos_right hqcut' hbb]
  have hpcut : k^2*p < 50*(t*p+l*(M 1 2+M 1 3)) := by
    rw [← hap]
    nlinarith only [mul_lt_mul_of_pos_right hqcut hpp]
  have sumBudget : (e:ℚ)-t-M 0 1 = M 0 2+M 0 3+M 1 2+M 1 3 := by
    have hf := splitCut (fun _ => 1)
    simp only [mul_one,htotal] at hf
    dsimp only [t]
    linarith only [hf]
  have budget : k^2*(b+p)<50*(t*(b+p)+l*((e:ℚ)-t-M 0 1)) := by
    rw [sumBudget]
    nlinarith only [hbcut,hpcut]
  exact residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hsmall hcover hshort' hq hmass sym zeros hcap hcore htotal hp hrows
    anchor comp coupled budget hcuts

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
