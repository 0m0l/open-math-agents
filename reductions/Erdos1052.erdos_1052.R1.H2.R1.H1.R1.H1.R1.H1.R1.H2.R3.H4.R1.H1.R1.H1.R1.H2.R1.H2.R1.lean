import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-!
# Four explicit witness branches of the finite prime-43 case

TheBarLab supplied the registered parent reduction in #94062. W43 and W36
developed the original trace, and W114 encoded the exact rational witnesses.
The root's six successors are 47, 61, 71, 103, 113 and 127. The last two
successors close at the next level. The four displayed hypotheses preserve
the parent witness formula and its original depth and scale.
-/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- The exact level-45 witness at 47. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 45 47 1 268435456 {13,19,31,43,47} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-45 witness at 61. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 45 61 2 33554432 {13,19,43,61} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-45 witness at 71. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 45 71 0 134217728 {13,19,31,43,71} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The exact level-45 witness at 103. -/
def H4 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 45 103 2 134217728 {19,31,43,103} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
    have fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
        (P : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (P k j U))
        (empty : ((((Finset.univ : Finset (Fin m)).product
          (Finset.univ : Finset (Fin n))).product S).filter
            (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
        ∀ k j U, U ∈ S → P k j U := by
      intro k j U member
      letI : Decidable (P k j U) := d k j U
      by_cases good : P k j U
      · exact good
      · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
        have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
            (Finset.univ : Finset (Fin n))).product S).filter
              (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
        exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)
    let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
    let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
    let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
      let K := 3^(c+1)*(∏f∈X,f)
      2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
      2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
      (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
      (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
      (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
       1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
      (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
       1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
       2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
      (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
       ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
      ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
       1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
       W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
    let valid (W : Family) : Prop :=
      (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
    change (∃ W : Family, W 45 47 1 268435456 {13,19,31,43,47} ∧ valid W) →
      (∃ W : Family, W 45 61 2 33554432 {13,19,43,61} ∧ valid W) →
      (∃ W : Family, W 45 71 0 134217728 {13,19,31,43,71} ∧ valid W) →
      (∃ W : Family, W 45 103 2 134217728 {19,31,43,103} ∧ valid W) →
      (∃ W : Family, W 46 43 2 16777216 {13,19,31,43} ∧ valid W)
    rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩ ⟨C,hc,zc,sc⟩ ⟨E,he,ze,se⟩
    have step43 (W : Family)
        (h47 : W 45 47 1 268435456 {13,19,31,43,47})
        (h61 : W 45 61 2 33554432 {13,19,43,61})
        (h71 : W 45 71 0 134217728 {13,19,31,43,71})
        (h103 : W 45 103 2 134217728 {19,31,43,103})
        (h113 : W 45 113 1 33554432 {13,31,43,113})
        (h127 : W 45 127 2 2147483648 {13,19,31,43,127}) :
        step W 45 43 2 16777216 {13,19,31,43} := by
      refine Or.inr ⟨128,512,13,
        (fun f => if f=19 then (223697/16777216 : ℚ) else (65665/16777216 : ℚ)),
        (176603/16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      have hmem : (2^k.val*3^j.val*(∏f∈U,f)-1=47 ∧ (2-j.val)=1 ∧ (16777216*2^k.val)=268435456 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,31,43} \ U)={13,19,31,43,47}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=61 ∧ (2-j.val)=2 ∧ (16777216*2^k.val)=33554432 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,31,43} \ U)={13,19,43,61}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=71 ∧ (2-j.val)=0 ∧ (16777216*2^k.val)=134217728 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,31,43} \ U)={13,19,31,43,71}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=103 ∧ (2-j.val)=2 ∧ (16777216*2^k.val)=134217728 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,31,43} \ U)={19,31,43,103}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=113 ∧ (2-j.val)=1 ∧ (16777216*2^k.val)=33554432 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,31,43} \ U)={13,31,43,113}) ∨
        (2^k.val*3^j.val*(∏f∈U,f)-1=127 ∧ (2-j.val)=2 ∧ (16777216*2^k.val)=2147483648 ∧
          insert (2^k.val*3^j.val*(∏f∈U,f)-1) ({13,19,31,43} \ U)={13,19,31,43,127}) := by
        revert k j U hU hk hlo hhi hy hn
        refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      rcases hmem with ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩ | ⟨hy,hc,hD,hX⟩
      · rw [hX,hy,hc,hD]
        exact h47
      · rw [hX,hy,hc,hD]
        exact h61
      · rw [hX,hy,hc,hD]
        exact h71
      · rw [hX,hy,hc,hD]
        exact h103
      · rw [hX,hy,hc,hD]
        exact h113
      · rw [hX,hy,hc,hD]
        exact h127

    have step113 (W : Family) : step W 44 113 1 33554432 {13,31,43,113} := by
      refine Or.inr ⟨114,912,7,(fun _ => (36833/16777216 : ℚ)),(176603/16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    have step127 (W : Family) : step W 44 127 2 2147483648 {13,19,31,43,127} := by
      refine Or.inr ⟨128,1024,13,
        (fun f => if f=19 then (223697/16777216 : ℚ)
          else if f=31 then (33894/16777216 : ℚ) else (32801/16777216 : ℚ)),
        (176603/16777216 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      intro k j U hU
      dsimp only [v]
      intro hk hlo hhi hy hn
      omega
    let Finite : Family := fun l b c D X =>
      (l=46 ∧ b=43 ∧ c=2 ∧ D=16777216 ∧ X={13,19,31,43}) ∨
      (l=45 ∧ b=113 ∧ c=1 ∧ D=33554432 ∧ X={13,31,43,113}) ∨
      (l=45 ∧ b=127 ∧ c=2 ∧ D=2147483648 ∧ X={13,19,31,43,127})
    let V : Family := fun l b c D X =>
      Finite l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X ∨ E l b c D X
    have liftStep (W : Family) (hin : ∀ l b c D X, W l b c D X → V l b c D X)
        (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
      rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
      · exact Or.inl h
      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
        intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hy hn
        exact hin _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
    refine ⟨V, Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩), ?_, ?_⟩
    · intro b c D X h
      rcases h with h | h | h | h | h
      · simp [Finite] at h
      · exact za _ _ _ _ h
      · exact zb _ _ _ _ h
      · exact zc _ _ _ _ h
      · exact ze _ _ _ _ h
    · intro l b c D X h
      rcases h with h | h | h | h | h
      · dsimp only [Finite] at h
        rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
        · obtain rfl : l=45 := by omega
          exact step43 V
            (Or.inr (Or.inl ha))
            (Or.inr (Or.inr (Or.inl hb)))
            (Or.inr (Or.inr (Or.inr (Or.inl hc))))
            (Or.inr (Or.inr (Or.inr (Or.inr he))))
            (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)))
            (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)))
        · obtain rfl : l=44 := by omega
          exact step113 V
        · obtain rfl : l=44 := by omega
          exact step127 V
      · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl h)) _ _ _ _ _ (sa _ _ _ _ _ h)
      · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inl h))) _ _ _ _ _ (sb _ _ _ _ _ h)
      · exact liftStep C (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) _ _ _ _ _ (sc _ _ _ _ _ h)
      · exact liftStep E (fun _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))) _ _ _ _ _ (se _ _ _ _ _ h)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
