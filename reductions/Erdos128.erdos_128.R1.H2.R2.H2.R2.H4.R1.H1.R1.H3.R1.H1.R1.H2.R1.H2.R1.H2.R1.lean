import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-! Multiply the two short-pair cut inequalities by the size of the larger neighborhood. -/

open Set (Icc)
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (s : ℕ → ℚ) (B : ℕ → ℕ → ℚ) (h Q : ℚ),
    0 < s 3 → (∀ i < 2, s i+s 2 ≤ h ∧ h ≤ s i+s 2+s 3) →
    (∀ a b c d : ℚ, a∈Icc 0 1 → b∈Icc 0 1 → c∈Icc 0 1 → d∈Icc 0 1 →
      h ≤ s 0*a+s 1*b+s 2*c+s 3*d →
      Q < 50*(B 0 1*a*b+B 0 2*a*c+B 0 3*a*d+B 1 2*b*c+B 1 3*b*d+B 2 3*c*d)) →
    ∀ i < 2, Q*s 3 < 50*(B i 2*s 3+(h-s i-s 2)*(B i 3+B 2 3))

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
  let R:=Set.univ \ (N u ∪ N v)
  let K:=(G.induce R).Coloring (Fin 2)
  let m:=fun q:K=>max ({x:R | q x=0}:Set R).ncard ({x:R | q x=1}:Set R).ncard
  ∀ q:K,
  let p:=fun x=>if hx:x ∈ R then (q ⟨x,hx⟩).val else if x ∈ N u then 2 else 3
  let s:=fun i=>({x | p x=i}:Set V).ncard
  let B:=fun i j=>∑ x, ∑ y, if p x=i ∧ p y=j ∧ A x y then (1:ℚ) else 0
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
  (∀ x, 4*E (Set.univ \ N x)<(n - 1 - d x)*(n - 2*d x))→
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
  (∀ i<2,(Q:ℚ)*s 3<50*(B i 2*s 3+((h:ℚ)-s i-s 2)*(B i 3+B 2 3)))→
  (∀ a b (T:Set V) (w:V→ℚ), G.IsIndepSet T→
  (∀ x y,(c x,p x,A a x,A b x,x∈T)=(c y,p y,A a y,A b y,y∈T)→w x=w y)→
  (∀ x, 0≤w x ∧ w x≤1)→(h:ℚ)≤ ∑ x, w x→
  (Q:ℚ)<25*(∑ x, ∑ y, if A x y then w x*w y else 0))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro padded residual V _ G c u v n e A N d E R K m q p s B M hTF hn hcolors hlo hhi hD hMom hInd
    hC5 hPair hTriple hQuad hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo
    hRsize hRhi hUV hC4 hsize hs2 hs3 hs01 hshort hlarge hsum hmatrix hcut
  classical
  have short0 : s 0 + s 2 ≤ n/2 := by
    have h := le_max_left (s 0) (s 1)
    omega
  have short1 : s 1 + s 2 ≤ n/2 := by
    have h := le_max_right (s 0) (s 1)
    omega
  have long0 : n/2 ≤ s 0 + s 2 + s 3 := by
    have h := min_le_left (s 0) (s 1)
    omega
  have long1 : n/2 ≤ s 1 + s 2 + s 3 := by
    have h := min_le_right (s 0) (s 1)
    omega
  have pos3 : 0 < s 3 := by omega
  have pos : (0:ℚ) < s 3 := by exact_mod_cast pos3
  have sizes (i : ℕ) (hi : i < 2) :
      (s i:ℚ)+s 2 ≤ (↑(n/2:ℕ):ℚ) ∧
        (↑(n/2:ℕ):ℚ) ≤ (s i:ℚ)+s 2+s 3 := by
    interval_cases i
    · exact ⟨by exact_mod_cast short0, by exact_mod_cast long0⟩
    · exact ⟨by exact_mod_cast short1, by exact_mod_cast long1⟩
  have cuts := padded (fun i => (s i:ℚ)) B (↑(n/2:ℕ):ℚ) ((n:ℚ)^2) pos sizes hmatrix
  have hc (i : ℕ) (hi : i < 2) :
      (↑(n^2:ℕ):ℚ)*s 3 < 50*(B i 2*s 3+((↑(n/2:ℕ):ℚ)-s i-s 2)*(B i 3+B 2 3)) := by
    simpa only [Nat.cast_pow] using cuts i hi
  refine residual V G c u v q hTF hn hcolors hlo hhi hD hMom hInd hC5 hPair hTriple hQuad
    hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo hRsize hRhi hUV hC4 hsize
    hs2 hs3 hs01 hshort hlarge hsum ?_ hc hcut
  simpa only [Nat.cast_pow] using hmatrix

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
