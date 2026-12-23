import OMAReductions.R_wp_overfull_conjecture_R3_H1_R1

/-!
The critical-graph statement (step H2 of the parent) from the repair theorem (H1), the four branch
palettes (H2) and the assembly (H3, which restates H1 and H2 as hypotheses in compressed form).
-/

namespace OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1

/-- The repair theorem with tolerances `(9/250, 151/1000, 9/250)` for `Δ ≥ 3·2^94`. -/
def H1 : Prop :=
  ∀ D : ℕ, 3 * 2 ^ 94 ≤ D → ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (a : W → Option (Fin 4)) (p : Fin 4 → ℕ),
    let x : ℝ := D
    let col := fun f : W → W → Fin D =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    let cv := fun (f : W → W → Fin D) c v => ∃ w, J.Adj v w ∧ f v w = c
    let gd := fun f c => (∀ u, a u = none → cv f c u) ∧ ∀ i, ({v | a v = some i ∧ cv f c v}.ncard + p i) % 2 = 0
    (∀ x y, J.Adj x y → a x = none ∨ a x ≠ a y) →
    (∀ u, a u = none → J.degree u = D) → {u | a u = none}.ncard ≤ 0.036 * x →
    (∀ v, a v ≠ none → J.degree v ≤ 0.151 * x) → J.edgeFinset.card ≤ 0.036 * x ^ 2 →
    (∀ i, (∑ v, if a v = some i then J.degree v else 0) % 2 = D * p i % 2) →
    (∃ f, col f ∧ {c | ¬ gd f c}.ncard ≤ 2) →
    (∀ (S : Finset W) (I : Finset (Fin 4)) r, (∀ v i, a v = some i → (v ∈ S ↔ i ∈ I)) →
      ({v | v ∈ S ∧ a v = none}.ncard + ∑ i ∈ I, p i) % 2 = r →
      let d := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
      if r = 1 then D ≤ ∑ v ∈ S, d v else ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
    ∃ f, col f ∧ ∀ c, gd f c

/-- The palette theorem for the four branches `(δ, τ, γ, s)`, `Δ ≥ 2^97`. -/
def H2 : Prop :=
  ∀ i : Fin 4, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)
    (P : V → Finset (Fin D)) (b : Bool) (t : V → Bool),
    let C := Finset.univ.filter fun p : V × Bool => b → p.2 = t p.1
    let x : ℝ := D
    let q := ![(1.3e-6, 1.25e-4, 1.6e-6, 6), (0.1156, 7.72e-3, 5.48e-4, 4.002), (0.1162, 0.17, 1.1e-3, 4.003),
      (0.1506, 0.17, 0.0355, 2.168)] i
    2 ^ 97 ≤ D → Fintype.card V < 3 * x → (b → ∀ u v, H.Adj u v → t u ≠ t v) →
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
(∀ D:ℕ,3*2^94≤D→∀(W:Type)[Fintype W](J:SimpleGraph W)[DecidableRel J.Adj](a:W→Option (Fin 4))(p:Fin 4→ℕ),
let x:ℝ:=D
let cv:=fun(f:W→W→Fin D)c v=>∃ w,J.Adj v w∧f v w=c
let gd:=fun f c=>(∀ u,a u=none→cv f c u)∧∀ i,({v|a v=some i∧cv f c v}.ncard+p i)%2=0
(∀ x y,J.Adj x y→a x=none∨a x≠a y)→(∀ u,a u=none→J.degree u=D)→{u|a u=none}.ncard≤0.036*x→
(∀ v,a v≠none→J.degree v≤0.151*x)→J.edgeFinset.card≤0.036*x^2→(∀ i,(∑ v,if a v=some i then J.degree v else 0)%2=D*p i%2)→
(∃ f,col J f∧{c|¬gd f c}.ncard≤2)→(∀(S:Finset W)(I:Finset (Fin 4))r,(∀ v i,a v=some i→(v∈S↔i∈I))→({v|v∈S∧a v=none}.ncard+∑ i∈I,p i)%2=r→
let d:=fun v=>{w|J.Adj v w∧(v∈S↔w∉S)}.ncard;if r=1 then D≤∑ v∈S,d v else ∀ v,2*d v≤∑ v∈S,d v)→∃ f,col J f∧∀ c,gd f c)→
(∀ i:Fin 4,∀(V:Type)[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj](D:ℕ)(P:V→Finset (Fin D))(b:Bool)(t:V→Bool),
let C:=Finset.univ.filter fun p:V×Bool=>b→p.2=t p.1
let x:ℝ:=D
let q:=![(1.3e-6,1.25e-4,1.6e-6,6),(0.1156,7.72e-3,5.48e-4,4.002),(0.1162,0.17,1.1e-3,4.003),(0.1506,0.17,0.0355,2.168)] i
2^97≤D→Fintype.card V<3*x→(b→∀ u v,H.Adj u v→t u≠t v)→
(∀ X⊆C,x/4≤X.card→x/4≤(C\X).card→q.2.1*x^2≤((X×ˢ(C\X)).filter fun r=>H.Adj r.1.1 r.2.1∧r.1.2≠r.2.2).card)→
C.card≤q.2.2.2*x→(∀ v,(P v).card=H.degree v∧x≤(P v).card+q.1*x)→
(∀ c,if b then {v|t v∧c∈P v}.ncard={v|t v=false∧c∈P v}.ncard∧∀ s,({v|t v=s∧c∉P v}.ncard:ℝ)≤q.2.2.1*x
else Even {v|c∈P v}.ncard∧({v|c∉P v}.ncard:ℝ)≤q.2.2.1*x)→∃ f,col H f∧∀ v c,c∈P v↔∃ w,H.Adj v w∧f v w=c)→
∀(W:Type)[Fintype W](H:SimpleGraph W)[DecidableRel H.Adj],let D:=H.maxDegree;let n:=Fintype.card W;2^97≤D→n<3*D→
(∀ e∈H.edgeSet,∃ f:W→W→Fin D,col (H.deleteEdges {e}) f)→(∀ X:Finset W,Odd X.card→((X×ˢX).filter fun p=>H.Adj p.1 p.2).card≤D*(X.card-1))→
2100000*∑ v,((D:ℝ)-H.degree v)≤n*D→((Finset.univ.filter fun v=>(H.degree v:ℝ)<(1-1/16800000)*D).card:ℝ)≤13/31500000*n→∃ f:W→W→Fin D,col H f

theorem main : H1 → H2 → H3 → OMA.R_wp_overfull_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1
