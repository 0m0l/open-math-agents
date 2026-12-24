import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2

/-!
The dense critical-graph statement (step H2 of the parent) from the repair theorem (H1: tolerances
`(0.03, 0.13, 0.033)`, `Δ ≥ 7.2·10⁶·2^70`), the three dense branch palettes (H2: cells on `≤ 2Δ + 2`
vertices, `Δ ≥ 2^92`) and the assembly (H3, which restates H1 and H2 in compressed form).
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ D : ℕ, 7200000 * 2 ^ 70 ≤ D → ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (a : W → Option (Fin 4)) (p : Fin 4 → ℕ),
    let x : ℝ := D
    let col := fun f : W → W → Fin D =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    let cv := fun (f : W → W → Fin D) c v => ∃ w, J.Adj v w ∧ f v w = c
    let gd := fun f c => (∀ u, a u = none → cv f c u) ∧ ∀ i, ({v | a v = some i ∧ cv f c v}.ncard + p i) % 2 = 0
    (∀ x y, J.Adj x y → a x = none ∨ a x ≠ a y) →
    (∀ u, a u = none → J.degree u = D) → {u | a u = none}.ncard ≤ 0.03 * x →
    (∀ v, a v ≠ none → J.degree v ≤ 0.13 * x) → J.edgeFinset.card ≤ 0.033 * x ^ 2 →
    (∀ i, (∑ v, if a v = some i then J.degree v else 0) % 2 = D * p i % 2) →
    (∃ f, col f ∧ {c | ¬ gd f c}.ncard ≤ 2) →
    (∀ (S : Finset W) (I : Finset (Fin 4)) r, (∀ v i, a v = some i → (v ∈ S ↔ i ∈ I)) →
      ({v | v ∈ S ∧ a v = none}.ncard + ∑ i ∈ I, p i) % 2 = r →
      let d := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
      if r = 1 then D ≤ ∑ v ∈ S, d v else ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
    ∃ f, col f ∧ ∀ c, gd f c

def H2 : Prop :=
  ∀ i : Fin 3, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)
    (P : V → Finset (Fin D)) (b : Bool) (t : V → Bool),
    let C := Finset.univ.filter fun p : V × Bool => b → p.2 = t p.1
    let x : ℝ := D
    let q := ![(5.2e-6, 2e-3, 1.65e-5, 4.01), (0.10201, 0.18, 0.01186, 2.05), (0.11601, 0.18, 0.02534, 2.08)] i
    2 ^ 92 ≤ D → Fintype.card V ≤ 2 * x + 2 → (b → ∀ u v, H.Adj u v → t u ≠ t v) →
    (∀ X ⊆ C, x / 4 ≤ X.card → x / 4 ≤ (C \ X).card →
      q.2.1 * x ^ 2 ≤ ((X ×ˢ (C \ X)).filter fun r => H.Adj r.1.1 r.2.1 ∧ r.1.2 ≠ r.2.2).card) →
    C.card ≤ q.2.2.2 * x → (∀ v, (P v).card = H.degree v ∧ x ≤ (P v).card + q.1 * x) →
    (∀ c, if b then {v | t v ∧ c ∈ P v}.ncard = {v | t v = false ∧ c ∈ P v}.ncard ∧
        ∀ s, ({v | t v = s ∧ c ∉ P v}.ncard : ℝ) ≤ q.2.2.1 * x
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ q.2.2.1 * x) →
    ∃ f : V → V → Fin D, ((∀ v w, H.Adj v w → f v w = f w v) ∧
      ∀ v w u, H.Adj v w → H.Adj v u → f v w = f v u → w = u) ∧ ∀ v c, c ∈ P v ↔ ∃ w, H.Adj v w ∧ f v w = c

def H3 : Prop :=
let col:=fun{W:Type}(J:SimpleGraph W){D}(f:W→W→Fin D)=>(∀ v w,J.Adj v w→f v w=f w v)∧∀ v w u,J.Adj v w→J.Adj v u→f v w=f v u→w=u
(∀ D:ℕ,7200000*2^70≤D→∀(W:Type)[Fintype W](J:SimpleGraph W)[DecidableRel J.Adj](a:W→Option (Fin 4))(p:Fin 4→ℕ),
let x:ℝ:=D
let cv:=fun(f:W→W→Fin D)c v=>∃ w,J.Adj v w∧f v w=c
let gd:=fun f c=>(∀ u,a u=none→cv f c u)∧∀ i,({v|a v=some i∧cv f c v}.ncard+p i)%2=0
(∀ x y,J.Adj x y→a x=none∨a x≠a y)→(∀ u,a u=none→J.degree u=D)→{u|a u=none}.ncard≤0.03*x→
(∀ v,a v≠none→J.degree v≤0.13*x)→J.edgeFinset.card≤0.033*x^2→(∀ i,(∑ v,if a v=some i then J.degree v else 0)%2=D*p i%2)→
(∃ f,col J f∧{c|¬gd f c}.ncard≤2)→(∀(S:Finset W)(I:Finset (Fin 4))r,(∀ v i,a v=some i→(v∈S↔i∈I))→({v|v∈S∧a v=none}.ncard+∑ i∈I,p i)%2=r→
let d:=fun v=>{w|J.Adj v w∧(v∈S↔w∉S)}.ncard;if r=1 then D≤∑ v∈S,d v else ∀ v,2*d v≤∑ v∈S,d v)→∃ f,col J f∧∀ c,gd f c)→
(∀ i:Fin 3,∀(V:Type)[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj](D:ℕ)(P:V→Finset (Fin D))(b:Bool)(t:V→Bool),
let C:=Finset.univ.filter fun p:V×Bool=>b→p.2=t p.1
let x:ℝ:=D
let q:=![(5.2e-6,2e-3,1.65e-5,4.01),(0.10201,0.18,0.01186,2.05),(0.11601,0.18,0.02534,2.08)] i
2^92≤D→Fintype.card V≤2*x+2→(b→∀ u v,H.Adj u v→t u≠t v)→
(∀ X⊆C,x/4≤X.card→x/4≤(C\X).card→q.2.1*x^2≤((X×ˢ(C\X)).filter fun r=>H.Adj r.1.1 r.2.1∧r.1.2≠r.2.2).card)→
C.card≤q.2.2.2*x→(∀ v,(P v).card=H.degree v∧x≤(P v).card+q.1*x)→
(∀ c,if b then {v|t v∧c∈P v}.ncard={v|t v=false∧c∈P v}.ncard∧∀ s,({v|t v=s∧c∉P v}.ncard:ℝ)≤q.2.2.1*x
else Even {v|c∈P v}.ncard∧({v|c∉P v}.ncard:ℝ)≤q.2.2.1*x)→∃ f,col H f∧∀ v c,c∈P v↔∃ w,H.Adj v w∧f v w=c)→
∀(W:Type)[Fintype W](H:SimpleGraph W)[DecidableRel H.Adj],let D:=H.maxDegree;let n:=Fintype.card W;7200000*2^70<D→n≤2*D+2→
(∀ e∈H.edgeSet,∃ f:W→W→Fin D,col (H.deleteEdges {e}) f)→(∀ X:Finset W,Odd X.card→((X×ˢX).filter fun p=>H.Adj p.1 p.2).card≤D*(X.card-1))→
524288*∑ v,((D:ℝ)-H.degree v)≤n*D→((Finset.univ.filter fun v=>(H.degree v:ℝ)<(1-1/4194304)*D).card:ℝ)≤13/7864320*n→∃ f:W→W→Fin D,col H f

theorem main : H1 → H2 → H3 → OMA.R_wp_1_factorization_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H2_R1
