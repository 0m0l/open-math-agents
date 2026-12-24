import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Combine the cuts on the long pairs with the short-pair degree budget. -/

open Set (Icc univ)
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (s : ℕ → ℚ) (B : ℕ → ℕ → ℚ) (h Q : ℚ),
    (∀ i<2, s i ≤ h ∧ h ≤ s i+s 3) → 0 < s 3 →
    (∀ a b β δ:ℚ, a∈Icc 0 1→b∈Icc 0 1→β∈Icc 0 1→δ∈Icc 0 1→
      h ≤ s 0*a+s 1*b+s 2*β+s 3*δ→
      Q<50*(B 0 1*a*b+B 0 2*a*β+B 0 3*a*δ+B 1 2*b*β+B 1 3*b*δ+B 2 3*β*δ))→
    Q/25 < ((h-s 0)*B 0 3+(h-s 1)*B 1 3)/s 3

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) (c:G.Coloring (Fin 3)) (u v:V),
  let n:=Fintype.card V; let h:=n/2; let Q:=n^2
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
  let B:=fun i j=>∑ x, ∑ y, if p x=i∧p y=j∧A x y then (1:ℚ) else 0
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
  a≠b∧a≠k∧b≠k∧¬A a b∧¬A a k∧¬A b k∧n≤2*S.ncard∧Q<50*E S)→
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
  s 2+max (s 0) (s 1)<h→
  B 0 1+B 0 2+B 0 3+B 1 2+B 1 3+B 2 3=↑e→
  (∀ a b β δ:ℚ, a∈Icc 0 1→b∈Icc 0 1→β∈Icc 0 1→δ∈Icc 0 1→
  ↑h≤ s 0*a+s 1*b+s 2*β+s 3*δ→
  ↑Q<50*(B 0 1*a*b+B 0 2*a*β+B 0 3*a*δ+B 1 2*b*β+B 1 3*b*δ+B 2 3*β*δ))→
  (↑Q/25:ℚ)< min ((((h:ℚ)-s 0)*B 0 3+(↑h-s 1)*B 1 3)/s 3) (B 0 2+B 1 2+max (t 0) (t 1)*s 2+min (t 0) (t 1)*B 2 3/s 3)→
  (∀ a b (T:Set V) (w:V→ℚ), G.IsIndepSet T→
  (∀ x y,(c x,p x,A a x,A b x,x∈T)=(c y,p y,A a y,A b y,y∈T)→w x=w y)→
  (∀ x, 0≤w x ∧ w x≤1)→↑h≤ ∑ x, w x→
  ↑Q<25*(∑ x, ∑ y, if A x y then w x*w y else 0))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro longCuts residual V _ G c u v n h Q e A N d E R K m q p s B t M hTF hn hcolors hlo hhi hD hMom hInd
    hC5 hPair hTriple hQuad hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo
    hRsize hRhi hUV hC4 hsize hs2 hs3 hs01 hshort hlarge hsum hmatrix hbudget hcut
  classical
  have long (i : ℕ) (hi : i < 2) : (h : ℚ) ≤ s i + s 3 := by
    have hm : min (s 0) (s 1) ≤ s i := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact_mod_cast (show h ≤ s i + s 3 by omega)
  have pos3 : (0:ℚ) < s 3 := by
    exact_mod_cast (show 0 < s 3 by omega)
  have geometry (i : ℕ) (hi : i < 2) : (s i : ℚ) ≤ h ∧ (h : ℚ) ≤ s i+s 3 := by
    refine ⟨?_, long i hi⟩
    have hm : s i ≤ max (s 0) (s 1) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact_mod_cast (show s i ≤ h by omega)
  have wide := longCuts (fun i => (s i : ℚ)) B (h:ℚ) (Q:ℚ) geometry pos3 hmatrix
  have short : (Q:ℚ)/25 <
      B 0 2+B 1 2+max (t 0) (t 1)*s 2+min (t 0) (t 1)*B 2 3/s 3 := by
    have hb : (Q:ℚ)*s 3/25 <
        (B 0 2+B 1 2+max (t 0) (t 1)*s 2)*s 3+min (t 0) (t 1)*B 2 3 := by
      linarith only [hbudget]
    have hterm : (min (t 0) (t 1)*B 2 3/s 3)*s 3 = min (t 0) (t 1)*B 2 3 :=
      div_mul_cancel₀ _ pos3.ne'
    apply lt_of_mul_lt_mul_right _ pos3.le
    nlinarith only [hb, hterm]
  have bound := lt_min wide short
  exact residual V G c u v q hTF hn hcolors hlo hhi hD hMom hInd hC5 hPair hTriple hQuad
    hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo hRsize hRhi hUV hC4 hsize
    hs2 hs3 hs01 hshort hsum hmatrix bound hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
