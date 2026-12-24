import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-!
Write every cut with weights constant on the four independent parts as a six-term cost.
When the smaller neighborhood falls short with either remainder side, the larger
neighborhood exceeds the rounded half with either side.
-/

open Set (Icc)
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : V → ℕ),
    let n := Fintype.card V
    let s := fun i => ({x | p x = i} : Set V).ncard
    let B := fun i j => ∑ x, ∑ y, if p x = i ∧ p y = j ∧ G.Adj x y then (1:ℚ) else 0
    (∀ x, p x < 4) → (∀ x y, G.Adj x y → p x ≠ p y) →
    (∀ w : ℕ → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ x, w (p x) →
      (n:ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    B 0 1+B 0 2+B 0 3+B 1 2+B 1 3+B 2 3 = (G.edgeSet.ncard:ℚ) ∧
    ∀ a b c d : ℚ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → c ∈ Set.Icc 0 1 → d ∈ Set.Icc 0 1 →
      ((n/2:ℕ):ℚ) ≤ s 0*a+s 1*b+s 2*c+s 3*d →
      (n:ℚ)^2 < 50*(B 0 1*a*b+B 0 2*a*c+B 0 3*a*d+B 1 2*b*c+B 1 3*b*d+B 2 3*c*d)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V),
  let n :=Fintype.card V
  let e :=G.edgeSet.ncard
  let A :=G.Adj
  let N :=G.neighborSet
  let d :=fun x=>(N x).ncard
  let E :=fun S=>(G.induce S).edgeSet.ncard
  let R :=Set.univ \ (N u ∪ N v)
  let K :=(G.induce R).Coloring (Fin 2)
  let m :=fun q : K=>max ({x : R | q x=0} : Set R).ncard ({x : R | q x=1} : Set R).ncard
  ∀ q : K,
  let p : V→ℕ :=fun x=>if hx : x ∈ R then (q ⟨x,hx⟩).val else if x ∈ N u then 2 else 3
  let s :=fun i=>({x | p x=i} : Set V).ncard
  let B :=fun i j=>∑ x, ∑ y, if p x=i ∧ p y=j ∧ A x y then (1:ℚ) else 0
  let M:=∑ x,d x^2
  G.CliqueFree 3→36≤n→(∀ i, n<4*({x | c x=i} : Set V).ncard)→
  3*n^2<25*e→8*e≤n^2→
  2*M≤n*e→
  11240*M+931*n^3<14163*n*e→
  (∀ I : Set V, G.IsIndepSet I→8*I.ncard<3*n)→
  (¬ ∃ f : V→Fin 5, ∀ x y, A x y→f x+1=f y ∨ f y+1=f x)→
  (∀ x y, ¬ A x y→2*(N x ∪ N y).ncard<n)→
  (∃ a b k, let S :=N a ∪ N b ∪ N k
  a≠b ∧ a≠k ∧ b≠k ∧ ¬ A a b ∧ ¬ A a k ∧ ¬ A b k ∧
  n≤2*S.ncard ∧ n^2<50*E S)→
  10*n*e<6*M+n^3→
  3*n*M+8*e^2<2*n^2*e+6*(∑ x, d x^3)→
  (∀ x, 4*E (Set.univ \ N x)<(n - 1 - d x)*(n - 2*d x))→
  (∀ x, 10*d x<3*n)→(∃ x, 4*d x≤n)→
  A u v→d u≤d v→41*n<250*d u→4*e≤n*(d u+d v)→
  (∀ x y, A x y→d x+d y≤d u+d v)→
  d u+d v+R.ncard=n→n≤2*R.ncard→n^2<50*E R→
  25*R.ncard<13*n→200*E R<9*n^2→2*n^2<125*E (N u ∪ N v)→
  (∃ a b k l, a≠k ∧ b≠l ∧ A a b ∧ A b k ∧ A k l ∧ A l a)→
  (∀ r : K, d u+m r<n / 2)→
  s 2=d u→s 3=d v→s 0+s 1=R.ncard→
  s 2+max (s 0) (s 1)<n/2→n-n/2<s 3+min (s 0) (s 1)→
  B 0 1+B 0 2+B 0 3+B 1 2+B 1 3+B 2 3=(e:ℚ)→
  (∀ a b c' d' : ℚ, a∈Icc 0 1→b∈Icc 0 1→c'∈Icc 0 1→d'∈Icc 0 1→
  ((n/2:ℕ):ℚ)≤ s 0*a+s 1*b+s 2*c'+s 3*d'→
  (n:ℚ)^2<50*(B 0 1*a*b+B 0 2*a*c'+B 0 3*a*d'+B 1 2*b*c'+B 1 3*b*d'+B 2 3*c'*d'))→
  (∀ a b (T : Set V) (w : V→ℚ), G.IsIndepSet T→
  (∀ x y,(c x,p x,A a x,A b x,x∈T)=(c y,p y,A a y,A b y,y∈T)→w x=w y)→
  (∀ x, 0≤w x ∧ w x≤1)→((n/2:ℕ):ℚ)≤∑ x, w x→
  (n : ℚ)^2<25*(∑ x, ∑ y, if A x y then w x*w y else 0))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro fourCut residual V _ G c u v n e A N d E R K m q p hTF hn hcolors hlo hhi hD hMom hInd
    hC5 hPair hTriple hQuad hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo
    hRsize hRhi hUV hC4 hsize hcut
  classical
  let s := fun i => ({x | p x = i} : Set V).ncard
  have hp (x y : V) (hxy : A x y) : p x ≠ p y := by
    intro h
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · have hq : q ⟨x,hx⟩ = q ⟨y,hy⟩ := Fin.ext (by simpa [p, hx, hy] using h)
      exact q.valid (show (G.induce R).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy) hq
    · have hlt : p x < 2 := by simpa [p, hx] using (q ⟨x,hx⟩).isLt
      have hge : 2 ≤ p y := by
        by_cases hyu : y ∈ N u <;> simp [p, hy, hyu]
      omega
    · have hlt : p y < 2 := by simpa [p, hy] using (q ⟨y,hy⟩).isLt
      have hge : 2 ≤ p x := by
        by_cases hxu : x ∈ N u <;> simp [p, hx, hxu]
      omega
    · by_cases hxu : x ∈ N u <;> by_cases hyu : y ∈ N u
      · exact (G.isIndepSet_neighborSet_of_triangleFree hTF u) hxu hyu hxy.ne hxy
      · simp [p, hx, hy, hxu, hyu] at h
      · simp [p, hx, hy, hxu, hyu] at h
      · have hxv : x ∈ N v := by simpa [R, hxu] using hx
        have hyv : y ∈ N v := by simpa [R, hyu] using hy
        exact (G.isIndepSet_neighborSet_of_triangleFree hTF v) hxv hyv hxy.ne hxy
  have hs (i : Fin 2) : s i.val = ({x : R | q x = i} : Set R).ncard := by
    let S : Set R := {x | q x = i}
    have himg : Subtype.val '' S = {x | p x = i.val} := by
      ext x
      constructor
      · rintro ⟨y, hq, rfl⟩
        simpa [p, y.property] using congrArg Fin.val hq
      · intro h
        by_cases hx : x ∈ R
        · exact ⟨⟨x,hx⟩, Fin.ext (by simpa [p, hx] using h), rfl⟩
        · change p x = i.val at h
          simp only [p, hx, ↓reduceDIte] at h
          have hil := i.isLt
          split at h <;> omega
    calc
      s i.val = (Subtype.val '' S).ncard := congrArg Set.ncard himg.symm
      _ = S.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hparts : s 0+s 1 = R.ncard := by
    let S₀ : Set R := {x | q x = 0}
    let S₁ : Set R := {x | q x = 1}
    have hdisj : Disjoint S₀ S₁ := by
      rw [Set.disjoint_left]
      intro x h0 h1
      exact Fin.zero_ne_one (h0.symm.trans h1)
    have hunion : S₀ ∪ S₁ = Set.univ := by
      ext x
      change (q x = 0 ∨ q x = 1) ↔ True
      have hval : (q x).val = 0 ∨ (q x).val = 1 := by
        have := (q x).isLt
        omega
      exact ⟨fun _ => trivial, fun _ => hval.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
    have htotal := Set.ncard_union_eq hdisj
    rw [hunion, Set.ncard_univ] at htotal
    change R.ncard = S₀.ncard + S₁.ncard at htotal
    have h0 : s 0 = S₀.ncard := hs (0 : Fin 2)
    have h1 : s 1 = S₁.ncard := hs (1 : Fin 2)
    rw [h0, h1, ← htotal]
  have hdis : Disjoint (N u) (N v) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF x)
      (G.adj_symm hx) (G.adj_symm hy) huv.ne huv
  have hpu (x : V) : p x = 2 ↔ A u x := by
    by_cases hx : x ∈ R
    · have hlt := (q ⟨x,hx⟩).isLt
      have hnot : ¬ A u x := fun h => hx.2 (Or.inl h)
      simp [p, hx, hnot, show (q ⟨x,hx⟩).val ≠ 2 by omega]
    · change p x = 2 ↔ x ∈ N u
      by_cases hxu : x ∈ N u <;> simp [p, hx, hxu]
  have hpv (x : V) : p x = 3 ↔ A v x := by
    by_cases hx : x ∈ R
    · have hlt := (q ⟨x,hx⟩).isLt
      have hnot : ¬ A v x := fun h => hx.2 (Or.inr h)
      simp [p, hx, hnot, show (q ⟨x,hx⟩).val ≠ 3 by omega]
    · by_cases hxu : x ∈ N u
      · have hnot : ¬ A v x := fun h => Set.disjoint_left.mp hdis hxu h
        simp [p, hx, hxu, hnot]
      · have hxv : x ∈ N v := by simpa [R, hxu] using hx
        change p x = 3 ↔ x ∈ N v
        simp [p, hx, hxu, hxv]
  have h2s : s 2 = d u := congrArg Set.ncard (Set.ext hpu)
  have h3s : s 3 = d v := congrArg Set.ncard (Set.ext hpv)
  have h4 (x : V) : p x < 4 := by
    by_cases hx : x ∈ R
    · have hlt := (q ⟨x,hx⟩).isLt
      simp only [p, hx, dite_true]
      omega
    · by_cases hxu : x ∈ N u <;> simp [p, hx, hxu]
  have hshort : s 2 + max (s 0) (s 1) < n/2 := by
    simpa only [h2s, m, ← hs (0 : Fin 2), ← hs (1 : Fin 2), Fin.val_zero, Fin.val_one]
      using hsize q
  have htotal : s 0 + s 1 + s 2 + s 3 = n := by omega
  have hlarge : n - n/2 < s 3 + min (s 0) (s 1) := by
    have hbal := max_add_min (s 0) (s 1)
    omega
  obtain ⟨hsum, hmatrix⟩ := fourCut V G p h4 hp (by
    intro w hw hm
    exact hcut u v ∅ (fun x => w (p x)) (by simp)
      (fun _ _ _ h _ _ _ => congrArg w h) (fun x => hw (p x)) hm)
  refine residual V G c u v q hTF hn hcolors hlo hhi hD hMom hInd hC5 hPair hTriple hQuad
    hCube hComp hDeg hMin huv hduv hu he hmax hcard hhalf hRlo hRsize hRhi hUV hC4 hsize
    h2s h3s hparts hshort hlarge hsum hmatrix ?_
  intro a b T w hT hwpart hw hm
  apply hcut a b T w hT _ hw hm
  intro x y hc hp' ha hb hmem
  apply hwpart x y
  change (c x, p x, A a x, A b x, x ∈ T) = (c y, p y, A a y, A b y, y ∈ T)
  rw [hc, hp', propext ha, propext hb, propext hmem]

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
