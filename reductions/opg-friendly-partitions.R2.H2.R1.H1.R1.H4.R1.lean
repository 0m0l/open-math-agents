import OMAReductions.R_opg_friendly_partitions_R2_H2_R1_H1_R1

/-! The Gaussian comparison and the three ranges of the coefficient ramp. -/
open MeasureTheory ProbabilityTheory Real
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
∀P:ℚ→ℚ→ℚ→ℚ→Prop,
(∀p q:ℚ,0≤p→p≤1→0≤q→(p≤1/5∧q≤4*p/5+9/100∧q≤2*p+1/250∨68/100≤p∧q≤319/1000)→P p q 0 0)→
(let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,P p q f g∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r))→
∃T:ℕ,∀(V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
[DecidableRel G.Adj],G.IsRegularOfDegree 7→
let d:=fun x (S:Finset V)=>(S.filter (G.Adj x)).card
let a:=fun (S:Finset V) R=>∑v∈S,d v R
∀A Y W:Finset V,Y⊆A→W⊆Aᶜ→∀t≥T,Y.card≤t→
let C:=fun (S:Finset V)=>2*(a S A:ℚ)-7*S.card-a S S+2*a S W
∀K⊆Y,(∀v∈K,2≤d v K)→(∀S⊆Y,(∀v∈S,2≤d v S)→S⊆K)→
let H:=K.filter fun v=>6≤d v K
let I:=K \ H
let E:=((a K K:ℚ)-2*K.card)/2
(∀v∈Y,4≤d v A+d v W)→
∃U:ℕ→Finset V,(U 0=∅∧∀i<Y.card,∃v∈Y,v∉U i∧U (i+1)=insert v (U i))∧
∀j≤Y.card,∃p q f g:ℚ,P p q f g∧
C (U j)≤p*C Y+q*E+f*(K.filter fun v=>0<d v (Y \ K)).card+
g*((a H H:ℚ)/2-7/2*H.card-69/100*∑v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+81*(t:ℚ)/100000

def H2 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,200≤n→n≤279→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def H3 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,280≤n→n≤520→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def H4 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,521≤n→n≤680→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

section

set_option maxHeartbeats 2500000 in
private theorem combineTransfer :
  (
    let T:=ℕ×ℕ×ℕ
    let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
    let d:=fun i:T=>(i.1:ℝ)
    let l:=fun i:T=>i.2.1
    let b:=fun i:T=>i.2.2
    let μ:=gaussianReal 0 1
    ∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
    let p:ℚ:=(n:ℚ)/1000
    let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
    |2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
    let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
    let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
    let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
    ∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d)∧
    ∃D:T→T→ℝ,
    (∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
     D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
    ∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
    let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
    (∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
     d i-max (k:ℝ) (∑r,let z:=d (j r);
     if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
     else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)
  ) →
  (
    ∀P:ℚ→ℚ→ℚ→ℚ→Prop,
    (∀p q:ℚ,0≤p→p≤1→0≤q→(p≤1/5∧q≤4*p/5+9/100∧q≤2*p+1/250∨68/100≤p∧q≤319/1000)→P p q 0 0)→
    (let T:=ℕ×ℕ×ℕ
    let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
    let d:=fun i:T=>(i.1:ℝ)
    let l:=fun i:T=>i.2.1
    let b:=fun i:T=>i.2.2
    let μ:=gaussianReal 0 1
    ∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
    let p:ℚ:=(n:ℚ)/1000
    let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
    |2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
    let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
    let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
    let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
    ∃q f g:ℚ,P p q f g∧
    ∃D:T→T→ℝ,
    (∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
     D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
    ∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
    let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
    (∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
     d i-max (k:ℝ) (∑r,let z:=d (j r);
     if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
     else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r))→
    ∃T:ℕ,∀(V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj],G.IsRegularOfDegree 7→
    let d:=fun x (S:Finset V)=>(S.filter (G.Adj x)).card
    let a:=fun (S:Finset V) R=>∑v∈S,d v R
    ∀A Y W:Finset V,Y⊆A→W⊆Aᶜ→∀t≥T,Y.card≤t→
    let C:=fun (S:Finset V)=>2*(a S A:ℚ)-7*S.card-a S S+2*a S W
    ∀K⊆Y,(∀v∈K,2≤d v K)→(∀S⊆Y,(∀v∈S,2≤d v S)→S⊆K)→
    let H:=K.filter fun v=>6≤d v K
    let I:=K \ H
    let E:=((a K K:ℚ)-2*K.card)/2
    (∀v∈Y,4≤d v A+d v W)→
    ∃U:ℕ→Finset V,(U 0=∅∧∀i<Y.card,∃v∈Y,v∉U i∧U (i+1)=insert v (U i))∧
    ∀j≤Y.card,∃p q f g:ℚ,P p q f g∧
    C (U j)≤p*C Y+q*E+f*(K.filter fun v=>0<d v (Y \ K)).card+
    g*((a H H:ℚ)/2-7/2*H.card-69/100*∑v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+81*(t:ℚ)/100000
  ) →
  (
     ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
     [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
     let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
     let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
     ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
     let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
     ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
     let H := K.filter fun v => 6≤d v K
     let I := K \ H
     let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
     let u := (t:ℚ)/1000000
     (∀ v∈Y, 4≤d v A+d v W) →
     ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
     ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
     C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
     g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
     ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
     (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
      (68/100≤p ∧ q≤319/1000))))
  ) := by
  intro nodes transfer
  let P := fun p q f g : ℚ => 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
    ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
 (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
  (68/100≤p ∧ q≤319/1000))))
  have tail : ∀p q:ℚ,0≤p→p≤1→0≤q→(p≤1/5∧q≤4*p/5+9/100∧q≤2*p+1/250∨68/100≤p∧q≤319/1000)→P p q 0 0 := by
    intro p q hp up hq h
    refine ⟨hp,hq,le_rfl,le_rfl,?_,Or.inr ⟨rfl,rfl,?_⟩⟩
    · rcases h with ⟨a,b,c⟩|⟨a,b⟩ <;> linarith
    · rcases h with ⟨a,b,c⟩|⟨a,b⟩
      · exact Or.inl ⟨a,by linarith,by linarith⟩
      · exact Or.inr ⟨a,b⟩
  have graph := transfer P tail
  specialize graph (by
    intro T K d l b μ n lo hi grid p a u s h
    obtain ⟨q,f,g,⟨hp,hq,hf,hg,bd,test⟩,stars⟩ := nodes n lo hi grid
    exact ⟨q,f,g,⟨hp,hq,hf,hg,bd,Or.inl test⟩,stars⟩)
  obtain ⟨T,order⟩ := graph
  refine ⟨T,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t big small C K ky deg closed H I E u positive
  obtain ⟨S,chain,control⟩ := order V G reg A Y W sub opp t big small K ky deg closed positive
  refine ⟨S,chain,?_⟩
  intro j hj
  obtain ⟨p,q,f,g,⟨hp,hq,hf,hg,bd,test⟩,upper⟩ := control j hj
  refine ⟨p,q,f,g,hp,hq,hf,hg,bd,?_,test⟩
  unfold C E u
  push_cast
  change 2*(a (S j) A:ℚ)-7*(S j).card-a (S j) (S j)+2*a (S j) W ≤
    p*(2*(a Y A:ℚ)-7*Y.card-a Y Y+2*a Y W)+q*(((a K K:ℚ)-2*K.card)/2)+
      f*(K.filter fun v=>0<d v (Y \ K)).card+
      g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+
      81*(t:ℚ)/100000 at upper
  linarith only [upper]

set_option maxHeartbeats 2500000 in
private theorem combineNodes :
  (
    let T:=ℕ×ℕ×ℕ
    let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
    let d:=fun i:T=>(i.1:ℝ)
    let l:=fun i:T=>i.2.1
    let b:=fun i:T=>i.2.2
    let μ:=gaussianReal 0 1
    ∀n:ℕ,200≤n→n≤279→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
    let p:ℚ:=(n:ℚ)/1000
    let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
    |2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
    let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
    let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
    let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
    ∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d)∧
    ∃D:T→T→ℝ,
    (∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
     D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
    ∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
    let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
    (∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
     d i-max (k:ℝ) (∑r,let z:=d (j r);
     if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
     else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)
  ) →
  (
    let T:=ℕ×ℕ×ℕ
    let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
    let d:=fun i:T=>(i.1:ℝ)
    let l:=fun i:T=>i.2.1
    let b:=fun i:T=>i.2.2
    let μ:=gaussianReal 0 1
    ∀n:ℕ,280≤n→n≤520→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
    let p:ℚ:=(n:ℚ)/1000
    let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
    |2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
    let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
    let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
    let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
    ∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d)∧
    ∃D:T→T→ℝ,
    (∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
     D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
    ∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
    let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
    (∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
     d i-max (k:ℝ) (∑r,let z:=d (j r);
     if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
     else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)
  ) →
  (
    let T:=ℕ×ℕ×ℕ
    let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
    let d:=fun i:T=>(i.1:ℝ)
    let l:=fun i:T=>i.2.1
    let b:=fun i:T=>i.2.2
    let μ:=gaussianReal 0 1
    ∀n:ℕ,521≤n→n≤680→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
    let p:ℚ:=(n:ℚ)/1000
    let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
    |2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
    let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
    let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
    let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
    ∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d)∧
    ∃D:T→T→ℝ,
    (∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
     D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
    ∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
    let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
    (∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
     d i-max (k:ℝ) (∑r,let z:=d (j r);
     if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
     else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)
  ) →
  (
    let T:=ℕ×ℕ×ℕ
    let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
    let d:=fun i:T=>(i.1:ℝ)
    let l:=fun i:T=>i.2.1
    let b:=fun i:T=>i.2.2
    let μ:=gaussianReal 0 1
    ∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
    let p:ℚ:=(n:ℚ)/1000
    let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
    |2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
    let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
    let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
    let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
    ∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
       let (a,b,c,d) := v
       10000*q+10*b*f≤10*a*p+10*c*g+d)∧
    ∃D:T→T→ℝ,
    (∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
     D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
    ∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
    let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
    (∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
     d i-max (k:ℝ) (∑r,let z:=d (j r);
     if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
     else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)
  ) := by
  intro h1 h2 h3 T K d l b μ n lo hi test
  by_cases upper1 : n ≤ 279
  · exact h1 n (by omega) upper1 lo hi test
  by_cases upper2 : n ≤ 520
  · exact h2 n (by omega) upper2 lo hi test
  exact h3 n (by omega) hi lo hi test
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H4 := by
  intro orders rising plateau falling
  exact combineTransfer (combineNodes rising plateau falling) orders
end
end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1
