import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Bound the sum of two padded cuts by the degree budget of part 3. -/

open Set (Icc univ)
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : V → ℕ) (D : ℕ) (h Q : ℚ),
    let s := fun i => ({x | p x=i} : Set V).ncard
    let B := fun i j => ∑ x, ∑ y, if p x=i ∧ p y=j ∧ G.Adj x y then (1:ℚ) else 0
    let t := fun i => h-s i-s 2
    (∀ y, p y=3 → (G.neighborSet y).ncard ≤ D) →
    0 ≤ max (t 0) (t 1) →
    (∀ i<2, Q*s 3 < 50*(B i 2*s 3+t i*(B i 3+B 2 3))) →
    Q*s 3 < 25*((B 0 2+B 1 2+max (t 0) (t 1)*D)*s 3+min (t 0) (t 1)*B 2 3)

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) (c:G.Coloring (Fin 3)) (u v:V),
  let n:=Fintype.card V
  let h:=n/2
  let Q:=n^2
  let e:=G.edgeSet.ncard
  let A:=G.Adj
  let N:=G.neighborSet
  let d:=fun x=>(N x).ncard
  let E:=fun S=>(G.induce S).edgeSet.ncard
  let R:=univ \ (N u ∪ N v)
  let K:=(G.induce R).Coloring (Fin 2)
  let m:=fun q:K=>max ({x:R | q x=0}:Set R).ncard ({x:R | q x=1}:Set R).ncard
  ∀ q:K,
  let p:=fun x=>if hx:x ∈ R then (q ⟨x,hx⟩).val else if x ∈ N u then 2 else 3
  let s:=fun i=>({x | p x=i}:Set V).ncard
  let B:=fun i j=>∑ x, ∑ y, if p x=i ∧ p y=j ∧ A x y then (1:ℚ) else 0
  let t:=fun i=>(h:ℚ)-s i-s 2
  let M:=∑ x,d x^2
  G.CliqueFree 3→36≤n→(∀ i, n<4*({x | c x=i}:Set V).ncard)→
  3*Q<25*e→8*e≤Q→
  2*M≤n*e→
  11240*M+931*n^3<14163*n*e→
  (∀ I:Set V, G.IsIndepSet I→8*I.ncard<3*n)→
  (¬∃ f:V→Fin 5, ∀ x y, A x y→f x+1=f y ∨ f y+1=f x)→
  (∀ x y,¬A x y→2*(N x ∪ N y).ncard<n)→
  (∃ a b k, let S:=N a ∪ N b ∪ N k
  a≠b ∧ a≠k ∧ b≠k ∧¬A a b ∧¬A a k ∧¬A b k ∧
  n≤2*S.ncard ∧ Q<50*E S)→
  10*n*e<6*M+n^3→
  3*n*M+8*e^2<2*Q*e+6*(∑ x, d x^3)→
  (∀ x, 4*E (univ \ N x)<(n - 1 - d x)*(n - 2*d x))→
  (∀ x, 10*d x<3*n)→(∃ x, 4*d x≤n)→
  A u v→d u≤d v→41*n<250*d u→4*e≤n*(d u+d v)→
  (∀ x y, A x y→d x+d y≤d u+d v)→
  d u+d v+R.ncard=n→n≤2*R.ncard→Q<50*E R→
  25*R.ncard<13*n→200*E R<9*Q→2*Q<125*E (N u ∪ N v)→
  (∃ a b k l, a≠k ∧ b≠l ∧ A a b ∧ A b k ∧ A k l ∧ A l a)→
  (∀ r:K, d u+m r<h)→
  s 2=d u→s 3=d v→s 0+s 1=R.ncard→
  s 2+max (s 0) (s 1)<h→n-h<s 3+min (s 0) (s 1)→
  B 0 1+B 0 2+B 0 3+B 1 2+B 1 3+B 2 3=(e:ℚ)→
  (∀ a b β δ:ℚ, a∈Icc 0 1→b∈Icc 0 1→β∈Icc 0 1→δ∈Icc 0 1→
  (h:ℚ)≤ s 0*a+s 1*b+s 2*β+s 3*δ→
  (Q:ℚ)<50*(B 0 1*a*b+B 0 2*a*β+B 0 3*a*δ+B 1 2*b*β+B 1 3*b*δ+B 2 3*β*δ))→
  (Q:ℚ)*s 3<25*((B 0 2+B 1 2+max (t 0) (t 1)*s 2)*s 3+min (t 0) (t 1)*B 2 3)→
  (∀ a b (T:Set V) (w:V→ℚ), G.IsIndepSet T→
  (∀ x y,(c x,p x,A a x,A b x,x∈T)=(c y,p y,A a y,A b y,y∈T)→w x=w y)→
  (∀ x, 0≤w x ∧ w x≤1)→(h:ℚ)≤ ∑ x, w x→
  (Q:ℚ)<25*(∑ x, ∑ y, if A x y then w x*w y else 0))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget residual V _ G c u v n h Q e A N d E R K m q p s B M hTF hn hcolors hlo hhi hD hMom hInd
    hC5 hPair hTriple hQuad hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo
    hRsize hRhi hUV hC4 hsize hs2 hs3 hs01 hshort hlarge hsum hmatrix hshortCuts hcut
  classical
  have degreeCap (y : V) (hy : p y = 3) : d y ≤ s 2 := by
    have hvy : A v y := by
      change (if hx : y ∈ R then (q ⟨y,hx⟩).val else if y ∈ N u then 2 else 3) = 3 at hy
      by_cases hr : y ∈ R
      · rw [dif_pos hr] at hy
        have hh := (q ⟨y,hr⟩).isLt
        omega
      · rw [dif_neg hr] at hy
        have hnu : y ∉ N u := by
          intro hm
          simp [hm] at hy
        simpa [R, hnu, N, SimpleGraph.mem_neighborSet] using hr
    have hh := hmax v y hvy
    omega
  have slack : 0 ≤ max ((h:ℚ)-s 0-s 2) ((h:ℚ)-s 1-s 2) := by
    have hm := le_max_left (s 0) (s 1)
    have h0 : s 0+s 2 ≤ h := by omega
    have hh : (s 0:ℚ)+s 2 ≤ h := by exact_mod_cast h0
    exact (by linarith : 0 ≤ (h:ℚ)-s 0-s 2).trans (le_max_left _ _)
  have bound := budget V G p (s 2) (h:ℚ) (Q:ℚ) degreeCap slack hshortCuts
  exact residual V G c u v q hTF hn hcolors hlo hhi hD hMom hInd hC5 hPair hTriple hQuad
    hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo hRsize hRhi hUV hC4 hsize
    hs2 hs3 hs01 hshort hlarge hsum hmatrix bound hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
