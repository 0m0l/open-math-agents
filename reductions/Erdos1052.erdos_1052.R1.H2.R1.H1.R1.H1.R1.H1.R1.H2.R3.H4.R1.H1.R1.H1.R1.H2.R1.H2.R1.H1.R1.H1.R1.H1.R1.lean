import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! Four original frontier states suffice for the prime-103 child. TheBarLab
provided the registered recurrence, W43 and W36 developed the search, and W114
encoded the exact price rows. The 218 local states below use explicit proper factors
to certify every disallowed composite. The retained states preserve fuel,
multiplicity of three, scale and the full set of prime factors. -/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- The exact level-42 witness at 127. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 42 127 1 549755813888 {19,43,47,61,103,127} ∧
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

/-- The exact level-42 witness at 151. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 42 151 1 34359738368 {43,47,61,103,151} ∧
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

/-- The exact level-42 witness at 113. -/
def H3 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 42 113 0 8589934592 {43,47,61,103,113} ∧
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

/-- The exact level-42 witness at 191. -/
def H4 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 42 191 0 274877906944 {19,43,47,61,103,191} ∧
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

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
    have fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
        (P : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (P k j U))
        (empty : ((((Finset.univ : Finset (Fin m)).product
          (Finset.univ : Finset (Fin n))).product S).filter
            (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
        ∀ k j U, U ∈ S → P k j U := by
      intro k j U member
      haveI : Decidable (P k j U) := d k j U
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
    let has : Family := fun l b c D X => ∃ W : Family, W l b c D X ∧ valid W
    have transport {A B : Family}
        (inside : ∀ l b c D X, A l b c D X → B l b c D X)
        {l b c D : ℕ} {X : Finset ℕ} (h : step A l b c D X) : step B l b c D X := by
      rcases h with ht | ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,edges⟩
      · exact Or.inl ht
      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,?_⟩
        intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hprime hx
        exact inside _ _ _ _ _ (edges k j U hU hk hlo hhi hprime hx)
    have unfoldWitness {l b c D : ℕ} {X : Finset ℕ}
        (h : has (l+1) b c D X) : step has l b c D X := by
      obtain ⟨W, hw, hclosed⟩ := h
      exact transport (fun _ _ _ _ _ ht => ⟨W, ht, hclosed⟩) (hclosed.2 l b c D X hw)
    have extend {l b c D : ℕ} {X : Finset ℕ} (row : step has l b c D X) :
        has (l+1) b c D X := by
      let W : Family := fun t p j n S =>
        (t=l+1 ∧ p=b ∧ j=c ∧ n=D ∧ S=X) ∨ has t p j n S
      have includeOld : ∀ t p j n S, has t p j n S → W t p j n S :=
        fun _ _ _ _ _ h => Or.inr h
      refine ⟨W, Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
      · intro p j n S h
        rcases h with ⟨h,_,_,_,_⟩ | ⟨Q,hq,hz,_⟩
        · omega
        · exact hz p j n S hq
      · intro t p j n S h
        rcases h with ⟨ht,rfl,rfl,rfl,rfl⟩ | h
        · obtain rfl : t=l := by omega
          exact transport includeOld row
        · exact transport includeOld (unfoldWitness h)
    let composite (ds : List ℕ) (q : ℕ) : Bool :=
      ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
    have soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
      change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
      obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
      obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
      intro prime
      have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
      rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega
    have checked (l b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ)
        (rate : ℚ) (ds : List ℕ) (cs : Finset (ℕ × ℕ × ℕ × Finset ℕ))
        (scalars :
          2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1 ∧
          2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
          (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
            ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
        (mersenne : ∀ k : Fin e, let q := 2^k.val-1
          q < z ∨ q∈({23,137,547}:Finset ℕ) ∨ composite ds q = true)
        (special : ∀ _ : Fin 1, ∀ j : Fin (c+2), ∀ U∈X.powerset, let q := v 1 j U
          1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152≠1)
        (prices : ∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
          let q := v k j U
          1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
          2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,cost f ∨ composite ds q = true)
        (edges : ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
          let y := v k j U
          1 ≤ k.val → b < y → y < z → y∉({23,137,547}:Finset ℕ) →
          (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ cs ∨ composite ds y = true)
        (sub : ∀ t∈cs, has l t.1 t.2.1 t.2.2.1 t.2.2.2) :
        has (l+1) b c D X := by
      apply extend
      obtain ⟨he,hH,hD,hr,hc,hb⟩ := scalars
      refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,?_,?_,?_,hb,?_⟩
      · intro k
        rcases mersenne k with small | exc | bad
        · exact Or.inl small
        · exact Or.inr (Or.inr exc)
        · exact Or.inr (Or.inl (soundFactor bad))
      · intro j U hU
        dsimp only [v]
        intro hj hlo hhi eq1
        exact False.elim (special (0:Fin 1) j U hU hj hlo hhi eq1)
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi prime used
        rcases prices k j U hU hk hlo hhi used with paid | bad
        · exact paid
        · exact False.elim (soundFactor bad prime)
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi prime exc
        rcases edges k j U hU hk hlo hhi exc with member | bad
        · exact sub _ member
        · exact False.elim (soundFactor bad prime)
    change has 42 127 1 549755813888 {19,43,47,61,103,127} →
      has 42 151 1 34359738368 {43,47,61,103,151} →
      has 42 113 0 8589934592 {43,47,61,103,113} →
      has 42 191 0 274877906944 {19,43,47,61,103,191} →
      has 43 103 1 4294967296 {19,43,47,61,103}
    intro h1 h2 h3 h4
    have n176283 : has 41 751 1 2199023255552 {43,61,103,607,751} := by
      refine checked 40 751 1 2199023255552 {43,61,103,607,751} 752 3194 13
        (fun f => ((if f=61 then 135 else if f=103 then 319 else if f=607 then 217 else if f=751 then 83 else 128) : ℚ)/131072) (128/131072 : ℚ)
        [3,5,13,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176282 : has 41 617 0 274877906944 {43,47,61,607,617} := by
      refine checked 40 617 0 274877906944 {43,47,61,607,617} 618 2049 13
        (fun f => ((if f=47 then 44 else if f=61 then 17 else if f=607 then 28 else 16) : ℚ)/16384) (16/16384 : ℚ)
        [3,5,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176281 : has 42 607 1 137438953472 {43,47,61,103,607} := by
      refine checked 41 607 1 137438953472 {43,47,61,103,607} 752 1718 13
        (fun f => ((if f=103 then 10 else if f=607 then 7 else 5) : ℚ)/4096) (5/4096 : ℚ)
        [3,5,7,13,17,23,31,53] {(617,0,274877906944,{43,47,61,607,617}),(751,1,2199023255552,{43,61,103,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176282
        · exact n176283
    have n176280 : has 42 563 0 17179869184 {19,43,61,103,563} := by
      refine checked 41 563 0 17179869184 {19,43,61,103,563} 564 2010 13
        (fun f => ((if f=19 then 109 else if f=61 then 34 else if f=103 then 80 else 33) : ℚ)/32768) (33/32768 : ℚ)
        [3,5,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176279 : has 39 823 1 140737488355328 {43,487,607,751,823} := by
      refine checked 38 823 1 140737488355328 {43,487,607,751,823} 824 7776 13
        (fun f => ((if f=43 then 64 else if f=607 then 109 else if f=751 then 22 else 17) : ℚ)/65536) (64/65536 : ℚ)
        [3,5,7,19,23,29] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176278 : has 40 751 1 17592186044416 {43,103,487,607,751} := by
      refine checked 39 751 1 17592186044416 {43,103,487,607,751} 824 3055 13
        (fun f => ((if f=43 then 16 else if f=607 then 28 else 11) : ℚ)/16384) (16/16384 : ℚ)
        [3,5,7,13,19,23] {(823,1,140737488355328,{43,487,607,751,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176279
    have n176277 : has 39 751 0 35184372088832 {43,487,607,617,751} := by
      refine checked 38 751 0 35184372088832 {43,487,607,617,751} 752 3968 13
        (fun f => ((if f=607 then 55 else if f=617 then 27 else 17) : ℚ)/32768) (17/32768 : ℚ)
        [3,5,7,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176276 : has 40 617 0 2199023255552 {43,47,487,607,617} := by
      refine checked 39 617 0 2199023255552 {43,47,487,607,617} 752 2272 13
        (fun f => ((if f=607 then 28 else 15) : ℚ)/16384) (15/16384 : ℚ)
        [3,5,7,17,23,31,53] {(751,0,35184372088832,{43,487,607,617,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176277
    have n176275 : has 41 607 1 1099511627776 {43,47,103,487,607} := by
      refine checked 40 607 1 1099511627776 {43,47,103,487,607} 752 4355 13
        (fun f => ((if f=43 then 128 else if f=103 then 319 else if f=607 then 217 else 61) : ℚ)/131072) (128/131072 : ℚ)
        [3,5,7,13,17,23,31,53] {(617,0,2199023255552,{43,47,487,607,617}),(751,1,17592186044416,{43,103,487,607,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176276
        · exact n176278
    have n176274 : has 39 823 0 35184372088832 {43,487,563,607,823} := by
      refine checked 38 823 0 35184372088832 {43,487,563,607,823} 824 4278 13
        (fun f => ((if f=563 then 59 else if f=607 then 109 else 31) : ℚ)/65536) (31/65536 : ℚ)
        [3,5,7,23,29] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176273 : has 40 607 0 4398046511104 {43,103,487,563,607} := by
      refine checked 39 607 0 4398046511104 {43,103,487,563,607} 824 2370 13
        (fun f => ((if f=563 then 15 else if f=607 then 28 else 14) : ℚ)/16384) (14/16384 : ℚ)
        [3,5,7,23] {(823,0,35184372088832,{43,487,563,607,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176274
    have n176272 : has 41 563 0 137438953472 {19,43,103,487,563} := by
      refine checked 40 563 0 137438953472 {19,43,103,487,563} 608 1915 13
        (fun f => ((if f=103 then 20 else 9) : ℚ)/8192) (9/8192 : ℚ)
        [3,5,7,11,23,71,167] {(607,0,4398046511104,{43,103,487,563,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176273
    have n176271 : has 42 487 1 34359738368 {19,43,47,103,487} := by
      refine checked 41 487 1 34359738368 {19,43,47,103,487} 608 3930 13
        (fun f => ((if f=47 then 88 else if f=103 then 80 else 17) : ℚ)/32768) (63/32768 : ℚ)
        [3,5,7,11,13,23] {(563,0,137438953472,{19,43,103,487,563}),(607,1,1099511627776,{43,47,103,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176272
        · exact n176275
    have n176270 : has 40 823 0 140737488355328 {43,47,61,383,607,823} := by
      refine checked 39 823 0 140737488355328 {43,47,61,383,607,823} 824 5066 13
        (fun f => ((if f=61 then 34 else if f=383 then 43 else if f=607 then 55 else 13) : ℚ)/32768) (13/32768 : ℚ)
        [3,5,7,17,23,29,31,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176269 : has 38 1213 0 4503599627370496 {43,61,383,751,823,1213} := by
      refine checked 37 1213 0 4503599627370496 {43,61,383,751,823,1213} 1214 62940 13
        (fun f => ((if f=43 then 382 else if f=61 then 1076 else if f=383 then 1371 else if f=751 then 350 else 34) : ℚ)/1048576) (34/1048576 : ℚ)
        [3,5,7,19,23,29,31,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176268 : has 39 823 0 2251799813685248 {43,61,383,607,751,823} := by
      refine checked 38 823 0 2251799813685248 {43,61,383,607,751,823} 1214 5364 13
        (fun f => ((if f=61 then 68 else if f=383 then 86 else 25) : ℚ)/65536) (25/65536 : ℚ)
        [3,5,7,19,23,29] {(1213,0,4503599627370496,{43,61,383,751,823,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176269
    have n176267 : has 40 751 0 281474976710656 {43,61,103,383,607,751} := by
      refine checked 39 751 0 281474976710656 {43,61,103,383,607,751} 824 5578 13
        (fun f => ((if f=61 then 68 else if f=383 then 86 else if f=607 then 109 else 24) : ℚ)/65536) (24/65536 : ℚ)
        [3,5,19,23] {(823,0,2251799813685248,{43,61,383,607,751,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176268
    have n176266 : has 41 607 0 17592186044416 {43,47,61,103,383,607} := by
      refine checked 40 607 0 17592186044416 {43,47,61,103,383,607} 824 2587 13
        (fun f => ((if f=61 then 34 else if f=383 then 43 else if f=607 then 55 else 26) : ℚ)/32768) (26/32768 : ℚ)
        [3,5,17,23,31,53] {(751,0,281474976710656,{43,61,103,383,607,751}),(823,0,140737488355328,{43,47,61,383,607,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176267
        · exact n176270
    have n176265 : has 40 751 0 70368744177664 {19,43,103,383,487,751} := by
      refine checked 39 751 0 70368744177664 {19,43,103,383,487,751} 752 14843 13
        (fun f => ((if f=43 then 48 else if f=103 then 319 else if f=383 then 172 else if f=751 then 44 else 18) : ℚ)/131072) (18/131072 : ℚ)
        [3,5,7,11,19,23,71,167,317] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176264 : has 38 1213 0 2251799813685248 {43,47,383,487,823,1213} := by
      refine checked 37 1213 0 2251799813685248 {43,47,383,487,823,1213} 1214 12011 13
        (fun f => ((if f=43 then 24 else if f=383 then 86 else 11) : ℚ)/65536) (11/65536 : ℚ)
        [3,5,7,11,17,23,29,31,53,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176263 : has 39 823 0 1125899906842624 {43,47,383,487,607,823} := by
      refine checked 38 823 0 1125899906842624 {43,47,383,487,607,823} 1214 5615 13
        (fun f => ((if f=383 then 11 else 3) : ℚ)/8192) (3/8192 : ℚ)
        [3,5,7,11,17,23,29,31,53] {(1213,0,2251799813685248,{43,47,383,487,823,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176264
    have n176262 : has 35 5503 0 4611686018427387904 {103,487,751,1213,3061,5503} := by
      refine checked 34 5503 0 4611686018427387904 {103,487,751,1213,3061,5503} 5504 25981 13
        (fun f => ((if f=103 then 80 else if f=487 then 68 else if f=751 then 175 else if f=3061 then 172 else 41) : ℚ)/524288) (41/524288 : ℚ)
        [3,5,7,31,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176261 : has 36 3061 0 36028797018963968 {43,103,487,751,1213,3061} := by
      refine checked 35 3061 0 36028797018963968 {43,103,487,751,1213,3061} 5504 13600 13
        (fun f => ((if f=751 then 11 else if f=3061 then 11 else 5) : ℚ)/32768) (5/32768 : ℚ)
        [3,5,17,31,73,83,139] {(5503,0,4611686018427387904,{103,487,751,1213,3061,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176262
    have n176260 : has 37 1531 0 18014398509481984 {43,103,487,751,1213,1531} := by
      refine checked 36 1531 0 18014398509481984 {43,103,487,751,1213,1531} 3062 9296 13
        (fun f => ((if f=43 then 48 else if f=751 then 44 else 29) : ℚ)/131072) (29/131072 : ℚ)
        [3,5,23,31,37,139] {(3061,0,36028797018963968,{43,103,487,751,1213,3061})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176261
    have n176259 : has 38 1213 0 4503599627370496 {43,103,383,487,751,1213} := by
      refine checked 37 1213 0 4503599627370496 {43,103,383,487,751,1213} 1532 5637 13
        (fun _ => (3/8192 : ℚ)) (3/8192 : ℚ)
        [3,5,11,19,23,31,127,139] {(1531,0,18014398509481984,{43,103,487,751,1213,1531})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176260
    have n176258 : has 35 6007 0 1152921504606846976 {43,487,607,823,3061,6007} := by
      refine checked 34 6007 0 1152921504606846976 {43,487,607,823,3061,6007} 6008 37330 13
        (fun f => ((if f=487 then 68 else if f=607 then 54 else if f=3061 then 172 else 29) : ℚ)/524288) (29/524288 : ℚ)
        [3,5,7,19,29,41,83] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176257 : has 32 8191 0 2417851639229258349412352 {487,607,823,5503,6007,6121,8191} := by
      refine checked 31 8191 0 2417851639229258349412352 {487,607,823,5503,6007,6121,8191} 8192 126045 17
        (fun f => ((if f=487 then 270 else if f=607 then 216 else if f=6121 then 343 else if f=8191 then 257 else 34) : ℚ)/2097152) (34/2097152 : ℚ)
        [3,5,7,19,41,43] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176256 : has 33 6121 0 295147905179352825856 {487,607,823,5503,6007,6121} := by
      refine checked 32 6121 0 295147905179352825856 {487,607,823,5503,6007,6121} 8192 21635 17
        (fun f => ((if f=487 then 34 else if f=607 then 27 else if f=6121 then 43 else 25) : ℚ)/262144) (25/262144 : ℚ)
        [3,5,7,19,29,41,43] {(8191,0,2417851639229258349412352,{487,607,823,5503,6007,6121,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176257
    have n176255 : has 34 6007 0 147573952589676412928 {487,607,823,3061,5503,6007} := by
      refine checked 33 6007 0 147573952589676412928 {487,607,823,3061,5503,6007} 6122 26896 13
        (fun f => ((if f=487 then 17 else if f=607 then 14 else 10) : ℚ)/131072) (10/131072 : ℚ)
        [3,5,7,13,19,29,41,43,47] {(6121,0,295147905179352825856,{487,607,823,5503,6007,6121})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176256
    have n176254 : has 35 5503 0 18446744073709551616 {487,607,751,823,3061,5503} := by
      refine checked 34 5503 0 18446744073709551616 {487,607,751,823,3061,5503} 6008 40984 13
        (fun f => ((if f=487 then 34 else if f=607 then 27 else if f=3061 then 86 else 13) : ℚ)/262144) (13/262144 : ℚ)
        [3,5,7,29,43,97] {(6007,0,147573952589676412928,{487,607,823,3061,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176255
    have n176253 : has 36 3061 0 144115188075855872 {43,487,607,751,823,3061} := by
      refine checked 35 3061 0 144115188075855872 {43,487,607,751,823,3061} 6008 19318 13
        (fun f => ((if f=487 then 17 else if f=3061 then 43 else 14) : ℚ)/131072) (14/131072 : ℚ)
        [3,5,7,19,29,83,97] {(5503,0,18446744073709551616,{487,607,751,823,3061,5503}),(6007,0,1152921504606846976,{43,487,607,823,3061,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176254
        · exact n176258
    have n176252 : has 37 1531 0 72057594037927936 {43,487,607,751,823,1531} := by
      refine checked 36 1531 0 72057594037927936 {43,487,607,751,823,1531} 3062 16196 13
        (fun f => ((if f=43 then 48 else if f=751 then 44 else 17) : ℚ)/131072) (17/131072 : ℚ)
        [3,5,7,23,29,37] {(3061,0,144115188075855872,{43,487,607,751,823,3061})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176253
    have n176251 : has 35 6007 0 1152921504606846976 {43,487,823,1213,1531,6007} := by
      refine checked 34 6007 0 1152921504606846976 {43,487,823,1213,1531,6007} 6008 135560 13
        (fun f => ((if f=487 then 135 else if f=1531 then 43 else 16) : ℚ)/1048576) (16/1048576 : ℚ)
        [3,5,7,19,29,31,37,41,73,83,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176250 : has 32 15583 0 38685626227668133590597632 {823,1213,1531,5503,6007,8191,15583} := by
      refine checked 31 15583 0 38685626227668133590597632 {823,1213,1531,5503,6007,8191,15583} 15584 1660496 17
        (fun f => ((if f=1531 then 685 else if f=8191 then 2049 else 21) : ℚ)/16777216) (21/16777216 : ℚ)
        [3,5,7,19,43,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176249 : has 33 8191 0 1208925819614629174706176 {487,823,1213,1531,5503,6007,8191} := by
      refine checked 32 8191 0 1208925819614629174706176 {487,823,1213,1531,5503,6007,8191} 15584 150593 17
        (fun f => ((if f=1531 then 22 else if f=8191 then 65 else 7) : ℚ)/524288) (7/524288 : ℚ)
        [3,5,7,17,19,23,31,37,41,43,139] {(15583,0,38685626227668133590597632,{823,1213,1531,5503,6007,8191,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176250
    have n176248 : has 34 6007 0 147573952589676412928 {487,823,1213,1531,5503,6007} := by
      refine checked 33 6007 0 147573952589676412928 {487,823,1213,1531,5503,6007} 8192 46773 17
        (fun f => ((if f=487 then 68 else 23) : ℚ)/524288) (23/524288 : ℚ)
        [3,5,7,19,29,31,37,41,43,139] {(8191,0,1208925819614629174706176,{487,823,1213,1531,5503,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176249
    have n176247 : has 35 5503 0 18446744073709551616 {487,751,823,1213,1531,5503} := by
      refine checked 34 5503 0 18446744073709551616 {487,751,823,1213,1531,5503} 6008 179069 13
        (fun f => ((if f=487 then 135 else if f=1531 then 43 else 12) : ℚ)/1048576) (12/1048576 : ℚ)
        [3,5,7,29,31,37,43,97,139] {(6007,0,147573952589676412928,{487,823,1213,1531,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176248
    have n176246 : has 33 15583 0 75557863725914323419136 {43,751,823,1213,3061,8191,15583} := by
      refine checked 32 15583 0 75557863725914323419136 {43,751,823,1213,3061,8191,15583} 15584 185475 17
        (fun f => ((if f=8191 then 257 else 23) : ℚ)/2097152) (23/2097152 : ℚ)
        [3,5,7,13,19,29,47,73,83,97,139,661] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176245 : has 34 8191 0 2361183241434822606848 {43,487,751,823,1213,3061,8191} := by
      refine checked 33 8191 0 2361183241434822606848 {43,487,751,823,1213,3061,8191} 15584 95940 17
        (fun f => ((if f=8191 then 65 else 11) : ℚ)/524288) (11/524288 : ℚ)
        [3,5,7,13,19,23,29,31,43,47,73,83,97,139,233,661] {(15583,0,75557863725914323419136,{43,751,823,1213,3061,8191,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176246
    have n176244 : has 31 24481 0 73786976294838206464 {43,751,823,1213,15583,24481} := by
      refine checked 30 24481 0 73786976294838206464 {43,751,823,1213,15583,24481} 24482 471404 17
        (fun _ => (9/2097152 : ℚ)) (9/2097152 : ℚ)
        [3,5,7,11,19,29,37,73,83,97,139,151] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176243 : has 32 15583 0 36893488147419103232 {43,751,823,1213,12241,15583} := by
      refine checked 31 15583 0 36893488147419103232 {43,751,823,1213,12241,15583} 24482 223837 17
        (fun f => ((if f=12241 then 43 else 19) : ℚ)/2097152) (19/2097152 : ℚ)
        [3,5,7,19,29,73,83,97,139] {(24481,0,73786976294838206464,{43,751,823,1213,15583,24481})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176244
    have n176242 : has 33 12241 0 1152921504606846976 {43,487,751,823,1213,12241} := by
      refine checked 32 12241 0 1152921504606846976 {43,487,751,823,1213,12241} 15584 211005 17
        (fun f => ((if f=12241 then 43 else 5) : ℚ)/524288) (5/524288 : ℚ)
        [3,5,7,19,23,29,43,73,83,97,139,233] {(15583,0,36893488147419103232,{43,751,823,1213,12241,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176243
    have n176241 : has 32 16381 0 9444732965739290427392 {43,487,751,823,1213,6121,16381} := by
      refine checked 31 16381 0 9444732965739290427392 {43,487,751,823,1213,6121,16381} 16382 485614 17
        (fun _ => (9/2097152 : ℚ)) (9/2097152 : ℚ)
        [3,5,7,13,19,23,29,43,73,83,97,139,181,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176240 : has 31 16381 0 302231454903657293676544 {43,751,823,1213,6121,15583,16381} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176239 : has 32 15583 0 151115727451828646838272 {43,751,823,1213,6121,8191,15583} := by
      refine checked 31 15583 0 151115727451828646838272 {43,751,823,1213,6121,8191,15583} 16382 663501 17
        (fun f => ((if f=43 then 15 else if f=823 then 15 else if f=8191 then 33 else 13) : ℚ)/4194304) (13/4194304 : ℚ)
        [3,5,7,13,19,23,29,73,83,97,139] {(16381,0,302231454903657293676544,{43,751,823,1213,6121,15583,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176240
    have n176238 : has 28 417271 0 10141204801825835211973625643008 {487,751,823,131071,262111,391711,417271} := by
      refine checked 27 417271 0 10141204801825835211973625643008 {487,751,823,131071,262111,391711,417271} 417272 7408569 19
        (fun f => ((if f=751 then 88 else if f=823 then 319 else if f=131071 then 129 else if f=262111 then 1025 else if f=391711 then 686 else 73) : ℚ)/268435456) (73/268435456 : ℚ)
        [3,5,7,11,13,17,37,43,47,61] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176237 : has 29 391711 0 1267650600228229401496703205376 {43,487,751,823,1213,131071,262111,391711} := by
      refine checked 28 391711 0 1267650600228229401496703205376 {43,487,751,823,1213,131071,262111,391711} 417272 3552907 19
        (fun f => ((if f=43 then 60 else if f=751 then 38 else if f=823 then 80 else if f=131071 then 38 else if f=262111 then 257 else if f=391711 then 172 else 57) : ℚ)/67108864) (38/67108864 : ℚ)
        [3,5,7,13,17,43] {(417271,0,10141204801825835211973625643008,{487,751,823,131071,262111,391711,417271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176238
    have n176236 : has 27 524221 0 20282409603651670423947251286016 {487,751,1213,131071,283111,391711,524221} := by
      refine checked 26 524221 0 20282409603651670423947251286016 {487,751,1213,131071,283111,391711,524221} 524222 5116416 19
        (fun f => ((if f=487 then 57 else if f=1213 then 57 else if f=131071 then 33 else if f=391711 then 172 else 27) : ℚ)/67108864) (27/67108864 : ℚ)
        [3,5,7,13,17,29,41,43,137,179,1447] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176235 : has 28 391711 0 10141204801825835211973625643008 {487,751,1213,131071,262111,283111,391711} := by
      refine checked 27 391711 0 10141204801825835211973625643008 {487,751,1213,131071,262111,283111,391711} 524222 2448525 19
        (fun f => ((if f=487 then 15 else if f=1213 then 15 else if f=391711 then 43 else 14) : ℚ)/16777216) (14/16777216 : ℚ)
        [3,5,7,13,43,137,179,761] {(524221,0,20282409603651670423947251286016,{487,751,1213,131071,283111,391711,524221})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176236
    have n176234 : has 29 283111 0 316912650057057350374175801344 {487,751,1213,12241,131071,262111,283111} := by
      refine checked 28 283111 0 316912650057057350374175801344 {487,751,1213,12241,131071,262111,283111} 391712 2051779 19
        (fun f => ((if f=12241 then 22 else if f=262111 then 65 else 17) : ℚ)/16777216) (17/16777216 : ℚ)
        [3,5,7,13,29,43,137,179] {(391711,0,10141204801825835211973625643008,{487,751,1213,131071,262111,283111,391711})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176235
    have n176233 : has 30 262111 0 39614081257132168796771975168 {43,487,751,823,1213,12241,131071,262111} := by
      refine checked 29 262111 0 39614081257132168796771975168 {43,487,751,823,1213,12241,131071,262111} 391712 2318610 19
        (fun f => ((if f=43 then 81 else if f=823 then 40 else if f=1213 then 81 else if f=12241 then 43 else if f=262111 then 129 else 29) : ℚ)/33554432) (29/33554432 : ℚ)
        [3,5,7,11,13,17,29,43] {(283111,0,316912650057057350374175801344,{487,751,1213,12241,131071,262111,283111}),(391711,0,1267650600228229401496703205376,{43,487,751,823,1213,131071,262111,391711})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176234
        · exact n176237
    have n176232 : has 31 131071 0 1237940039285380274899124224 {43,487,751,823,1213,8191,12241,131071} := by
      refine checked 30 131071 0 1237940039285380274899124224 {43,487,751,823,1213,8191,12241,131071} 262112 6380257 19
        (fun f => ((if f=487 then 85 else if f=751 then 88 else if f=1213 then 644 else if f=8191 then 513 else if f=12241 then 1371 else if f=131071 then 129 else 949) : ℚ)/268435456) (85/268435456 : ℚ)
        [3,5,7,11,13,19,23,29,43,139,233] {(262111,0,39614081257132168796771975168,{43,487,751,823,1213,12241,131071,262111})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176233
    have n176231 : has 29 283111 0 19342813113834066795298816 {487,751,1213,97927,262111,283111} := by
      refine checked 28 283111 0 19342813113834066795298816 {487,751,1213,97927,262111,283111} 283112 2924450 19
        (fun f => ((if f=487 then 29 else if f=1213 then 29 else if f=262111 then 129 else 23) : ℚ)/33554432) (23/33554432 : ℚ)
        [3,5,7,13,29,43,137,179] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176230 : has 30 262111 0 2417851639229258349412352 {43,487,751,823,1213,97927,262111} := by
      refine checked 29 262111 0 2417851639229258349412352 {43,487,751,823,1213,97927,262111} 283112 4473086 19
        (fun f => ((if f=43 then 161 else if f=823 then 80 else if f=1213 then 161 else if f=262111 then 257 else 31) : ℚ)/67108864) (31/67108864 : ℚ)
        [3,5,7,13,17,29,43] {(283111,0,19342813113834066795298816,{487,751,1213,97927,262111,283111})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176231
    have n176229 : has 29 417271 0 79228162514264337593543950336 {487,751,823,8191,97927,131071,417271} := by
      refine checked 28 417271 0 79228162514264337593543950336 {487,751,823,8191,97927,131071,417271} 417272 5607802 19
        (fun f => ((if f=823 then 40 else if f=8191 then 65 else if f=131071 then 17 else 12) : ℚ)/33554432) (12/33554432 : ℚ)
        [3,5,7,11,13,17,37,43,47,61] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176228 : has 28 524287 0 41538374868278621028243970633760768 {487,751,1213,8191,97927,131071,283111,524287} := by
      refine checked 27 524287 0 41538374868278621028243970633760768 {487,751,1213,8191,97927,131071,283111,524287} 524288 5200900 31
        (fun f => ((if f=487 then 57 else if f=1213 then 57 else if f=8191 then 129 else if f=131071 then 33 else if f=524287 then 129 else 26) : ℚ)/67108864) (26/67108864 : ℚ)
        [3,5,7,13,31,43,47,137,179,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176227 : has 29 283111 0 79228162514264337593543950336 {487,751,1213,8191,97927,131071,283111} := by
      refine checked 28 283111 0 79228162514264337593543950336 {487,751,1213,8191,97927,131071,283111} 524288 1808215 31
        (fun f => ((if f=8191 then 33 else 19) : ℚ)/16777216) (19/16777216 : ℚ)
        [3,5,7,13,29,31,43,47,137,179,233] {(524287,0,41538374868278621028243970633760768,{487,751,1213,8191,97927,131071,283111,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176228
    have n176226 : has 28 524287 0 166153499473114484112975882535043072 {43,487,751,823,1213,97927,131071,262111,524287} := by
      refine checked 27 524287 0 166153499473114484112975882535043072 {43,487,751,823,1213,97927,131071,262111,524287} 524288 9327903 31
        (fun f => ((if f=43 then 238 else if f=751 then 88 else if f=823 then 319 else if f=97927 then 58 else if f=131071 then 129 else if f=262111 then 58 else if f=524287 then 513 else 228) : ℚ)/268435456) (58/268435456 : ℚ)
        [3,5,7,13,17,31,41,43,47,137,233,761] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176225 : has 25 1132447 0 21267647932558653966460912964485513216 {487,751,1213,97927,131071,524221,1048573,1132447} := by
      refine checked 24 1132447 0 21267647932558653966460912964485513216 {487,751,1213,97927,131071,524221,1048573,1132447} 1132448 9894752 31
        (fun f => ((if f=487 then 57 else if f=751 then 22 else if f=1213 then 57 else if f=131071 then 33 else 14) : ℚ)/67108864) (14/67108864 : ℚ)
        [3,5,7,13,17,29,31,41,47,233,1447] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176224 : has 26 1048573 0 664613997892457936451903530140172288 {43,487,751,823,1213,97927,131071,524221,1048573} := by
      refine checked 25 1048573 0 664613997892457936451903530140172288 {43,487,751,823,1213,97927,131071,524221,1048573} 1132448 15301799 31
        (fun f => ((if f=487 then 228 else if f=751 then 88 else if f=823 then 319 else if f=1213 then 228 else if f=131071 then 129 else 36) : ℚ)/268435456) (36/268435456 : ℚ)
        [3,5,7,11,13,17,29,31,41,47,113,233,1447] {(1132447,0,21267647932558653966460912964485513216,{487,751,1213,97927,131071,524221,1048573,1132447})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176225
    have n176223 : has 27 524287 0 332306998946228968225951765070086144 {43,487,751,823,1213,97927,131071,524221,524287} := by
      refine checked 26 524287 0 332306998946228968225951765070086144 {43,487,751,823,1213,97927,131071,524221,524287} 1048574 10376898 31
        (fun f => ((if f=43 then 119 else if f=487 then 114 else if f=751 then 44 else if f=823 then 160 else if f=1213 then 114 else if f=131071 then 65 else 26) : ℚ)/134217728) (26/134217728 : ℚ)
        [3,5,7,13,17,29,31,41,43,47,233,1447] {(1048573,0,664613997892457936451903530140172288,{43,487,751,823,1213,97927,131071,524221,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176224
    have n176222 : has 28 524221 0 633825300114114700748351602688 {43,487,751,823,1213,97927,131071,524221} := by
      refine checked 27 524221 0 633825300114114700748351602688 {43,487,751,823,1213,97927,131071,524221} 524288 2745828 31
        (fun f => ((if f=43 then 30 else if f=487 then 29 else if f=823 then 40 else if f=1213 then 29 else 25) : ℚ)/33554432) (25/33554432 : ℚ)
        [3,5,7,13,17,29,31,41,43,47,233,1447] {(524287,0,332306998946228968225951765070086144,{43,487,751,823,1213,97927,131071,524221,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176223
    have n176221 : has 27 524287 0 1329227995784915872903807060280344576 {487,751,823,97927,131071,262111,417271,524287} := by
      refine checked 26 524287 0 1329227995784915872903807060280344576 {487,751,823,97927,131071,262111,417271,524287} 524288 13386209 31
        (fun f => ((if f=751 then 88 else if f=823 then 319 else if f=131071 then 129 else if f=524287 then 513 else 41) : ℚ)/268435456) (41/268435456 : ℚ)
        [3,5,7,11,13,17,31,37,41,43,47,61,137,233,761] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176220 : has 24 1685503 0 10889035741470030830827987437816582766592 {487,751,97927,131071,417271,524221,1048573,1685503} := by
      refine checked 23 1685503 0 10889035741470030830827987437816582766592 {487,751,97927,131071,417271,524221,1048573,1685503} 1685504 25841785 31
        (fun f => ((if f=751 then 88 else if f=131071 then 129 else 21) : ℚ)/268435456) (21/268435456 : ℚ)
        [3,5,7,11,13,17,29,31,37,41,47,101,233,1447] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176219 : has 25 1048573 0 5316911983139663491615228241121378304 {487,751,823,97927,131071,417271,524221,1048573} := by
      refine checked 24 1048573 0 5316911983139663491615228241121378304 {487,751,823,97927,131071,417271,524221,1048573} 1685504 11732984 31
        (fun f => ((if f=751 then 44 else if f=131071 then 65 else 23) : ℚ)/134217728) (23/134217728 : ℚ)
        [3,5,7,11,13,17,19,23,29,31,37,41,47,233,643,1447] {(1685503,0,10889035741470030830827987437816582766592,{487,751,97927,131071,417271,524221,1048573,1685503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176220
    have n176218 : has 26 524287 0 2658455991569831745807614120560689152 {487,751,823,97927,131071,417271,524221,524287} := by
      refine checked 25 524287 0 2658455991569831745807614120560689152 {487,751,823,97927,131071,417271,524221,524287} 1048574 13386670 31
        (fun f => ((if f=751 then 88 else if f=823 then 319 else if f=131071 then 129 else 41) : ℚ)/268435456) (41/268435456 : ℚ)
        [3,5,7,11,13,17,29,31,37,41,43,47,61,233,1447] {(1048573,0,5316911983139663491615228241121378304,{487,751,823,97927,131071,417271,524221,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176219
    have n176217 : has 27 524221 0 5070602400912917605986812821504 {487,751,823,97927,131071,417271,524221} := by
      refine checked 26 524221 0 5070602400912917605986812821504 {487,751,823,97927,131071,417271,524221} 524288 3812772 31
        (fun f => ((if f=823 then 20 else 9) : ℚ)/16777216) (9/16777216 : ℚ)
        [3,5,7,11,13,17,29,31,37,41,43,47,61,233,1447] {(524287,0,2658455991569831745807614120560689152,{487,751,823,97927,131071,417271,524221,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176218
    have n176216 : has 28 417271 0 2535301200456458802993406410752 {487,751,823,97927,131071,262111,417271} := by
      refine checked 27 417271 0 2535301200456458802993406410752 {487,751,823,97927,131071,262111,417271} 524288 2480028 31
        (fun f => ((if f=823 then 10 else 7) : ℚ)/8388608) (7/8388608 : ℚ)
        [3,5,7,11,13,17,31,37,41,43,47,61,137,233,761] {(524221,0,5070602400912917605986812821504,{487,751,823,97927,131071,417271,524221}),(524287,0,1329227995784915872903807060280344576,{487,751,823,97927,131071,262111,417271,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176217
        · exact n176221
    have n176215 : has 25 1181461 0 5316911983139663491615228241121378304 {751,97927,131071,262111,283111,1048573,1181461} := by
      refine checked 24 1181461 0 5316911983139663491615228241121378304 {751,97927,131071,262111,283111,1048573,1181461} 1181462 11344556 31
        (fun f => ((if f=751 then 22 else if f=131071 then 33 else if f=283111 then 15 else 12) : ℚ)/67108864) (12/67108864 : ℚ)
        [3,5,7,11,13,19,31,41,47,137,179,233,761,1907] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176214 : has 26 1048573 0 2658455991569831745807614120560689152 {487,751,1213,97927,131071,262111,283111,1048573} := by
      refine checked 25 1048573 0 2658455991569831745807614120560689152 {487,751,1213,97927,131071,262111,283111,1048573} 1181462 7056215 31
        (fun f => ((if f=751 then 22 else if f=131071 then 33 else 20) : ℚ)/67108864) (20/67108864 : ℚ)
        [3,5,7,13,31,37,41,47,137,179,233,599,761] {(1181461,0,5316911983139663491615228241121378304,{751,97927,131071,262111,283111,1048573,1181461})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176215
    have n176213 : has 27 524287 0 1329227995784915872903807060280344576 {487,751,1213,97927,131071,262111,283111,524287} := by
      refine checked 26 524287 0 1329227995784915872903807060280344576 {487,751,1213,97927,131071,262111,283111,524287} 1048574 8023394 31
        (fun f => ((if f=487 then 57 else if f=751 then 22 else if f=1213 then 57 else if f=131071 then 33 else 17) : ℚ)/67108864) (17/67108864 : ℚ)
        [3,5,7,13,31,41,43,47,137,179,233,761] {(1048573,0,2658455991569831745807614120560689152,{487,751,1213,97927,131071,262111,283111,1048573})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176214
    have n176212 : has 23 6152191 0 1393796574908163946345982392040522594123776 {97927,283111,524221,524287,1181461,4194271,6152191} := by
      refine checked 22 6152191 0 1393796574908163946345982392040522594123776 {97927,283111,524221,524287,1181461,4194271,6152191} 6152192 83417523 31
        (fun f => ((if f=97927 then 86 else if f=283111 then 475 else if f=524287 then 257 else if f=4194271 then 129 else if f=6152191 then 88 else 52) : ℚ)/2147483648) (52/2147483648 : ℚ)
        [3,5,7,17,19,29,31,43,47,233,1447,1907] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176211 : has 24 4194271 0 170141183460469231731687303715884105728 {751,97927,283111,524221,524287,1181461,4194271} := by
      refine checked 23 4194271 0 170141183460469231731687303715884105728 {751,97927,283111,524221,524287,1181461,4194271} 6152192 30698971 31
        (fun f => ((if f=283111 then 30 else if f=524287 then 17 else 9) : ℚ)/134217728) (9/134217728 : ℚ)
        [3,5,7,17,19,29,31,43,47,89,233,1447,1907] {(6152191,0,1393796574908163946345982392040522594123776,{97927,283111,524221,524287,1181461,4194271,6152191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176212
    have n176210 : has 25 1181461 0 5316911983139663491615228241121378304 {751,97927,131071,283111,524221,524287,1181461} := by
      refine checked 24 1181461 0 5316911983139663491615228241121378304 {751,97927,131071,283111,524221,524287,1181461} 4194272 33423872 31
        (fun f => ((if f=751 then 175 else if f=283111 then 119 else if f=524287 then 65 else 33) : ℚ)/536870912) (33/536870912 : ℚ)
        [3,5,7,11,13,17,19,29,31,41,47,71,179,233,1447,1907] {(4194271,0,170141183460469231731687303715884105728,{751,97927,283111,524221,524287,1181461,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176211
    have n176209 : has 23 7287703 0 1361129467683753853853498429727072845824 {487,97927,283111,524221,1048573,4194271,7287703} := by
      refine checked 22 7287703 0 1361129467683753853853498429727072845824 {487,97927,283111,524221,1048573,4194271,7287703} 7287704 63874197 31
        (fun f => ((if f=97927 then 22 else if f=283111 then 119 else if f=4194271 then 33 else 17) : ℚ)/536870912) (17/536870912 : ℚ)
        [3,5,7,13,17,29,31,47,233,887,1447,12553] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176208 : has 23 6152191 0 1393796574908163946345982392040522594123776 {487,1213,97927,283111,524221,1048573,4194271,6152191} := by
      refine checked 22 6152191 0 1393796574908163946345982392040522594123776 {487,1213,97927,283111,524221,1048573,4194271,6152191} 6152192 135154496 31
        (fun f => ((if f=97927 then 43 else if f=283111 then 238 else if f=4194271 then 65 else if f=6152191 then 44 else 16) : ℚ)/1073741824) (16/1073741824 : ℚ)
        [3,5,7,13,17,19,29,31,37,47,233,599,1447] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176207 : has 24 4194271 0 170141183460469231731687303715884105728 {487,751,1213,97927,283111,524221,1048573,4194271} := by
      refine checked 23 4194271 0 170141183460469231731687303715884105728 {487,751,1213,97927,283111,524221,1048573,4194271} 7287704 41472686 31
        (fun f => ((if f=283111 then 60 else if f=4194271 then 17 else 13) : ℚ)/268435456) (13/268435456 : ℚ)
        [3,5,7,13,17,19,29,31,37,47,89,233,599,647,1447] {(6152191,0,1393796574908163946345982392040522594123776,{487,1213,97927,283111,524221,1048573,4194271,6152191}),(7287703,0,1361129467683753853853498429727072845824,{487,97927,283111,524221,1048573,4194271,7287703})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176208
        · exact n176209
    have n176206 : has 23 579811327 0 21778071482940061661655974875633165533184 {751,97927,131071,524221,1048573,1181461,579811327} := by
      refine checked 22 579811327 0 21778071482940061661655974875633165533184 {751,97927,131071,524221,1048573,1181461,579811327} 579811328 8743279756 31
        (fun f => ((if f=751 then 44 else if f=1048573 then 33 else 8) : ℚ)/34359738368) (8/34359738368 : ℚ)
        [3,5,7,11,13,17,37,41,43,61,73,101,7001,8941] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176205 : has 23 67108351 0 5444517870735015415413993718908291383296 {751,97927,283111,524221,1048573,1181461,67108351} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176204 : has 23 50138623 0 5444517870735015415413993718908291383296 {751,131071,283111,524221,1048573,1181461,50138623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176203 : has 23 9059551 0 340282366920938463463374607431768211456 {751,97927,131071,524221,1048573,1181461,9059551} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176202 : has 23 6152191 0 87112285931760246646623899502532662132736 {97927,131071,283111,524221,1048573,1181461,6152191} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176201 : has 23 4194271 0 340282366920938463463374607431768211456 {751,97927,283111,524221,1048573,1181461,4194271} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176200 : has 24 1181461 0 10633823966279326983230456482242756608 {751,97927,131071,283111,524221,1048573,1181461} := by
      refine checked 23 1181461 0 10633823966279326983230456482242756608 {751,97927,131071,283111,524221,1048573,1181461} 579811328 3621372048 31
        (fun f => ((if f=751 then 44 else if f=1048573 then 33 else 19) : ℚ)/34359738368) (19/34359738368 : ℚ)
        [3,5,7,11,13,17,19,23,29,31,37,41,43,47,61,71,73,89,101,179,233,331,479,1447,1907,2129,5351,8941] {(4194271,0,340282366920938463463374607431768211456,{751,97927,283111,524221,1048573,1181461,4194271}),(6152191,0,87112285931760246646623899502532662132736,{97927,131071,283111,524221,1048573,1181461,6152191}),(9059551,0,340282366920938463463374607431768211456,{751,97927,131071,524221,1048573,1181461,9059551}),(50138623,0,5444517870735015415413993718908291383296,{751,131071,283111,524221,1048573,1181461,50138623}),(67108351,0,5444517870735015415413993718908291383296,{751,97927,283111,524221,1048573,1181461,67108351}),(579811327,0,21778071482940061661655974875633165533184,{751,97927,131071,524221,1048573,1181461,579811327})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl
        · exact n176201
        · exact n176202
        · exact n176203
        · exact n176204
        · exact n176205
        · exact n176206
    have n176199 : has 25 1048573 0 5316911983139663491615228241121378304 {487,751,1213,97927,131071,283111,524221,1048573} := by
      refine checked 24 1048573 0 5316911983139663491615228241121378304 {487,751,1213,97927,131071,283111,524221,1048573} 4194272 47887034 31
        (fun f => ((if f=751 then 175 else if f=283111 then 119 else 23) : ℚ)/536870912) (23/536870912 : ℚ)
        [3,5,7,13,17,29,31,37,41,47,71,179,233,599,1447] {(1181461,0,10633823966279326983230456482242756608,{751,97927,131071,283111,524221,1048573,1181461}),(4194271,0,170141183460469231731687303715884105728,{487,751,1213,97927,283111,524221,1048573,4194271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176200
        · exact n176207
    have n176198 : has 26 524287 0 2658455991569831745807614120560689152 {487,751,1213,97927,131071,283111,524221,524287} := by
      refine checked 25 524287 0 2658455991569831745807614120560689152 {487,751,1213,97927,131071,283111,524221,524287} 1181462 16556183 31
        (fun f => ((if f=751 then 88 else if f=131071 then 129 else if f=283111 then 60 else 33) : ℚ)/268435456) (33/268435456 : ℚ)
        [3,5,7,13,17,29,31,37,41,43,47,137,179,233,599,1447] {(1048573,0,5316911983139663491615228241121378304,{487,751,1213,97927,131071,283111,524221,1048573}),(1181461,0,5316911983139663491615228241121378304,{751,97927,131071,283111,524221,524287,1181461})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176199
        · exact n176210
    have n176197 : has 27 524221 0 5070602400912917605986812821504 {487,751,1213,97927,131071,283111,524221} := by
      refine checked 26 524221 0 5070602400912917605986812821504 {487,751,1213,97927,131071,283111,524221} 524288 7081633 31
        (fun f => ((if f=487 then 57 else if f=751 then 22 else if f=1213 then 57 else if f=131071 then 33 else 19) : ℚ)/67108864) (19/67108864 : ℚ)
        [3,5,7,13,17,29,31,41,43,47,137,179,233,1447] {(524287,0,2658455991569831745807614120560689152,{487,751,1213,97927,131071,283111,524221,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176198
    have n176196 : has 28 283111 0 2535301200456458802993406410752 {487,751,1213,97927,131071,262111,283111} := by
      refine checked 27 283111 0 2535301200456458802993406410752 {487,751,1213,97927,131071,262111,283111} 524288 2975724 31
        (fun f => ((if f=487 then 29 else if f=1213 then 29 else 23) : ℚ)/33554432) (23/33554432 : ℚ)
        [3,5,7,13,29,31,41,43,47,137,179,233,761] {(524221,0,5070602400912917605986812821504,{487,751,1213,97927,131071,283111,524221}),(524287,0,1329227995784915872903807060280344576,{487,751,1213,97927,131071,262111,283111,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176197
        · exact n176213
    have n176195 : has 29 262111 0 316912650057057350374175801344 {43,487,751,823,1213,97927,131071,262111} := by
      refine checked 28 262111 0 316912650057057350374175801344 {43,487,751,823,1213,97927,131071,262111} 524288 1986204 31
        (fun f => ((if f=823 then 20 else 17) : ℚ)/16777216) (17/16777216 : ℚ)
        [3,5,7,11,13,17,29,31,43,47,137,233,761] {(283111,0,2535301200456458802993406410752,{487,751,1213,97927,131071,262111,283111}),(417271,0,2535301200456458802993406410752,{487,751,823,97927,131071,262111,417271}),(524221,0,633825300114114700748351602688,{43,487,751,823,1213,97927,131071,524221}),(524287,0,166153499473114484112975882535043072,{43,487,751,823,1213,97927,131071,262111,524287})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n176196
        · exact n176216
        · exact n176222
        · exact n176226
    have n176194 : has 30 131071 0 9903520314283042199192993792 {43,487,751,823,1213,8191,97927,131071} := by
      refine checked 29 131071 0 9903520314283042199192993792 {43,487,751,823,1213,8191,97927,131071} 417272 3515858 19
        (fun f => ((if f=43 then 60 else if f=487 then 57 else if f=823 then 80 else if f=1213 then 57 else if f=8191 then 129 else 39) : ℚ)/67108864) (39/67108864 : ℚ)
        [3,5,7,11,13,17,19,23,29,43,139,233] {(262111,0,316912650057057350374175801344,{43,487,751,823,1213,97927,131071,262111}),(283111,0,79228162514264337593543950336,{487,751,1213,8191,97927,131071,283111}),(417271,0,79228162514264337593543950336,{487,751,823,8191,97927,131071,417271})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176195
        · exact n176227
        · exact n176229
    have n176193 : has 31 97927 0 75557863725914323419136 {43,487,751,823,1213,8191,97927} := by
      refine checked 30 97927 0 75557863725914323419136 {43,487,751,823,1213,8191,97927} 262112 1738661 19
        (fun f => ((if f=43 then 119 else if f=823 then 119 else if f=1213 then 81 else if f=8191 then 65 else 39) : ℚ)/33554432) (39/33554432 : ℚ)
        [3,5,7,13,19,23,29,43,73,139,233] {(131071,0,9903520314283042199192993792,{43,487,751,823,1213,8191,97927,131071}),(262111,0,2417851639229258349412352,{43,487,751,823,1213,97927,262111})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176194
        · exact n176230
    have n176192 : has 31 24481 0 18889465931478580854784 {43,487,751,823,1213,8191,24481} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176191 : has 31 16381 0 18889465931478580854784 {43,487,751,823,1213,12241,16381} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176190 : has 31 15583 0 302231454903657293676544 {43,751,823,1213,8191,12241,15583} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176189 : has 32 12241 0 9444732965739290427392 {43,487,751,823,1213,8191,12241} := by
      refine checked 31 12241 0 9444732965739290427392 {43,487,751,823,1213,8191,12241} 131072 1393733 19
        (fun f => ((if f=487 then 49 else if f=751 then 49 else if f=1213 then 81 else if f=8191 then 257 else if f=12241 then 172 else 119) : ℚ)/33554432) (49/33554432 : ℚ)
        [3,5,7,19,23,29,43,73,83,97,139,233] {(15583,0,302231454903657293676544,{43,751,823,1213,8191,12241,15583}),(16381,0,18889465931478580854784,{43,487,751,823,1213,12241,16381}),(24481,0,18889465931478580854784,{43,487,751,823,1213,8191,24481}),(97927,0,75557863725914323419136,{43,487,751,823,1213,8191,97927}),(131071,0,1237940039285380274899124224,{43,487,751,823,1213,8191,12241,131071})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact n176190
        · exact n176191
        · exact n176192
        · exact n176193
        · exact n176232
    have n176188 : has 33 8191 0 4722366482869645213696 {43,487,751,823,1213,6121,8191} := by
      refine checked 32 8191 0 4722366482869645213696 {43,487,751,823,1213,6121,8191} 16382 162267 17
        (fun _ => (13/1048576 : ℚ)) (13/1048576 : ℚ)
        [3,5,7,13,19,23,29,31,43,73,83,97,139,233] {(12241,0,9444732965739290427392,{43,487,751,823,1213,8191,12241}),(15583,0,151115727451828646838272,{43,751,823,1213,6121,8191,15583}),(16381,0,9444732965739290427392,{43,487,751,823,1213,6121,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176189
        · exact n176239
        · exact n176241
    have n176187 : has 34 6121 0 576460752303423488 {43,487,751,823,1213,6121} := by
      refine checked 33 6121 0 576460752303423488 {43,487,751,823,1213,6121} 12242 124453 17
        (fun f => ((if f=487 then 135 else 17) : ℚ)/1048576) (17/1048576 : ℚ)
        [3,5,7,13,19,23,29,31,73,83,97,139] {(8191,0,4722366482869645213696,{43,487,751,823,1213,6121,8191}),(12241,0,1152921504606846976,{43,487,751,823,1213,12241})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176188
        · exact n176242
    have n176186 : has 32 16381 0 37778931862957161709568 {43,487,823,1213,3061,6007,16381} := by
      refine checked 31 16381 0 37778931862957161709568 {43,487,823,1213,3061,6007,16381} 16382 540288 17
        (fun _ => (1/262144 : ℚ)) (1/262144 : ℚ)
        [3,5,7,13,19,23,47,73,83,139,181,233,359,661,769] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176185 : has 31 16381 0 1208925819614629174706176 {43,823,1213,3061,6007,15583,16381} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176184 : has 32 15583 0 604462909807314587353088 {43,823,1213,3061,6007,8191,15583} := by
      refine checked 31 15583 0 604462909807314587353088 {43,823,1213,3061,6007,8191,15583} 16382 875293 17
        (fun f => ((if f=43 then 60 else if f=823 then 60 else if f=1213 then 41 else if f=8191 then 129 else 39) : ℚ)/16777216) (39/16777216 : ℚ)
        [3,5,7,13,19,47,73,83,139,359,661] {(16381,0,1208925819614629174706176,{43,823,1213,3061,6007,15583,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176185
    have n176183 : has 33 8191 0 18889465931478580854784 {43,487,823,1213,3061,6007,8191} := by
      refine checked 32 8191 0 18889465931478580854784 {43,487,823,1213,3061,6007,8191} 16382 167945 17
        (fun _ => (13/1048576 : ℚ)) (13/1048576 : ℚ)
        [3,5,7,13,19,23,31,41,47,73,83,139,233,359,661,769] {(15583,0,604462909807314587353088,{43,823,1213,3061,6007,8191,15583}),(16381,0,37778931862957161709568,{43,487,823,1213,3061,6007,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176184
        · exact n176186
    have n176182 : has 30 1132447 0 604462909807314587353088 {1213,6007,15583,783487,1132447} := by
      refine checked 29 1132447 0 604462909807314587353088 {1213,6007,15583,783487,1132447} 1132448 13329743 31
        (fun f => ((if f=15583 then 135 else 21) : ℚ)/134217728) (21/134217728 : ℚ)
        [3,5,7,17,19,31,37,47,97,233,373] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176181 : has 31 783487 0 18889465931478580854784 {43,823,1213,6007,15583,783487} := by
      refine checked 30 783487 0 18889465931478580854784 {43,823,1213,6007,15583,783487} 1132448 25439743 31
        (fun f => ((if f=823 then 319 else if f=15583 then 270 else 22) : ℚ)/268435456) (22/268435456 : ℚ)
        [3,5,7,11,17,19,31,37,41,47,151,233,373,571,4703] {(1132447,0,604462909807314587353088,{1213,6007,15583,783487,1132447})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176182
    have n176180 : has 30 1685503 0 158456325028528675187087900672 {43,1213,6007,6121,15583,524287,1685503} := by
      refine checked 29 1685503 0 158456325028528675187087900672 {43,1213,6007,6121,15583,524287,1685503} 1685504 251865546 31
        (fun f => ((if f=6007 then 175 else if f=6121 then 686 else if f=15583 then 4307 else if f=524287 then 513 else 35) : ℚ)/4294967296) (35/4294967296 : ℚ)
        [3,5,7,11,13,19,31,37,41,47,101,151,233,379] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176179 : has 29 1994623 0 316912650057057350374175801344 {1213,6007,6121,524287,1132447,1994623} := by
      refine checked 28 1994623 0 316912650057057350374175801344 {1213,6007,6121,524287,1132447,1994623} 1994624 29022190 31
        (fun f => ((if f=6121 then 43 else if f=524287 then 33 else 19) : ℚ)/268435456) (19/268435456 : ℚ)
        [3,5,7,17,19,31,37,47,233,379] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176178 : has 30 1132447 0 2475880078570760549798248448 {1213,6007,6121,15583,524287,1132447} := by
      refine checked 29 1132447 0 2475880078570760549798248448 {1213,6007,6121,15583,524287,1132447} 1994624 11942983 31
        (fun _ => (23/134217728 : ℚ)) (23/134217728 : ℚ)
        [3,5,7,17,19,31,37,47,139,233,379] {(1994623,0,316912650057057350374175801344,{1213,6007,6121,524287,1132447,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176179
    have n176177 : has 29 1994623 0 19807040628566084398385987584 {43,823,1213,6007,6121,1048573,1994623} := by
      refine checked 28 1994623 0 19807040628566084398385987584 {43,823,1213,6007,6121,1048573,1994623} 1994624 37340156 31
        (fun f => ((if f=6121 then 43 else 15) : ℚ)/268435456) (15/268435456 : ℚ)
        [3,5,7,11,13,17,19,23,31,37,41,47,97,103,113,139,151,233,379,643,887,11779] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176176 : has 28 1994623 0 40564819207303340847894502572032 {43,1213,6007,6121,1048573,1685503,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176175 : has 29 1685503 0 316912650057057350374175801344 {43,1213,6007,6121,15583,1048573,1685503} := by
      refine checked 28 1685503 0 316912650057057350374175801344 {43,1213,6007,6121,15583,1048573,1685503} 1994624 51100441 31
        (fun f => ((if f=6121 then 43 else 11) : ℚ)/268435456) (11/268435456 : ℚ)
        [3,5,7,11,13,17,19,31,37,41,47,101,113,139,151,233,379,911] {(1994623,0,40564819207303340847894502572032,{43,1213,6007,6121,1048573,1685503,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176176
    have n176174 : has 28 12535807 0 10141204801825835211973625643008 {1213,6007,15583,1048573,1132447,12535807} := by
      refine checked 27 12535807 0 10141204801825835211973625643008 {1213,6007,15583,1048573,1132447,12535807} 12535808 608812905 31
        (fun f => ((if f=6007 then 350 else if f=1132447 then 475 else 29) : ℚ)/8589934592) (29/8589934592 : ℚ)
        [3,5,7,13,17,19,31,37,139,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176173 : has 28 1994623 0 633825300114114700748351602688 {1213,6007,6121,1048573,1132447,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176172 : has 29 1132447 0 4951760157141521099596496896 {1213,6007,6121,15583,1048573,1132447} := by
      refine checked 28 1132447 0 4951760157141521099596496896 {1213,6007,6121,15583,1048573,1132447} 12535808 90683022 31
        (fun f => ((if f=6007 then 11 else if f=1132447 then 15 else 6) : ℚ)/268435456) (6/268435456 : ℚ)
        [3,5,7,13,17,19,31,37,41,47,139,233,379,11813] {(1994623,0,633825300114114700748351602688,{1213,6007,6121,1048573,1132447,1994623}),(12535807,0,10141204801825835211973625643008,{1213,6007,15583,1048573,1132447,12535807})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176173
        · exact n176174
    have n176171 : has 30 1048573 0 154742504910672534362390528 {43,823,1213,6007,6121,15583,1048573} := by
      refine checked 29 1048573 0 154742504910672534362390528 {43,823,1213,6007,6121,15583,1048573} 1994624 15128107 31
        (fun f => ((if f=6121 then 11 else 9) : ℚ)/67108864) (9/67108864 : ℚ)
        [3,5,7,11,13,17,19,23,31,37,41,47,97,103,113,139,151,233,379,571,643,911] {(1132447,0,4951760157141521099596496896,{1213,6007,6121,15583,1048573,1132447}),(1685503,0,316912650057057350374175801344,{43,1213,6007,6121,15583,1048573,1685503}),(1994623,0,19807040628566084398385987584,{43,823,1213,6007,6121,1048573,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176172
        · exact n176175
        · exact n176177
    have n176170 : has 29 1994623 0 1267650600228229401496703205376 {43,823,1213,6007,524287,783487,1994623} := by
      refine checked 28 1994623 0 1267650600228229401496703205376 {43,823,1213,6007,524287,783487,1994623} 1994624 849999327 31
        (fun f => ((if f=1213 then 55 else if f=6007 then 699 else if f=524287 then 2049 else if f=1994623 then 135 else 41) : ℚ)/17179869184) (41/17179869184 : ℚ)
        [3,5,7,11,17,19,23,31,37,41,47,97,103,113,139,151,233,347,643,887,1201,4703,11779] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176169 : has 28 16777183 0 649037107316853453566312041152512 {43,1213,6007,15583,783487,1685503,16777183} := by
      refine checked 27 16777183 0 649037107316853453566312041152512 {43,1213,6007,15583,783487,1685503,16777183} 16777184 213352103 31
        (fun f => ((if f=6007 then 88 else 21) : ℚ)/2147483648) (21/2147483648 : ℚ)
        [3,5,7,17,19,31,37,41,89,97,101,139,151,233,911,4703] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176168 : has 28 1994623 0 2596148429267413814265248164610048 {43,1213,6007,524287,783487,1685503,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176167 : has 29 1685503 0 20282409603651670423947251286016 {43,1213,6007,15583,524287,783487,1685503} := by
      refine checked 28 1685503 0 20282409603651670423947251286016 {43,1213,6007,15583,524287,783487,1685503} 16777184 106825879 31
        (fun f => ((if f=6007 then 44 else 21) : ℚ)/1073741824) (21/1073741824 : ℚ)
        [3,5,7,11,17,19,31,37,41,47,59,97,101,139,151,233,911,4703] {(1994623,0,2596148429267413814265248164610048,{43,1213,6007,524287,783487,1685503,1994623}),(16777183,0,649037107316853453566312041152512,{43,1213,6007,15583,783487,1685503,16777183})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176168
        · exact n176169
    have n176166 : has 29 1132447 0 316912650057057350374175801344 {1213,6007,15583,524287,783487,1132447} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176165 : has 29 1048573 0 19807040628566084398385987584 {43,823,1213,6007,15583,783487,1048573} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176164 : has 30 783487 0 9903520314283042199192993792 {43,823,1213,6007,15583,524287,783487} := by
      refine checked 29 783487 0 9903520314283042199192993792 {43,823,1213,6007,15583,524287,783487} 1994624 22748827 31
        (fun f => ((if f=524287 then 9 else 6) : ℚ)/67108864) (6/67108864 : ℚ)
        [3,5,7,11,17,19,23,31,37,41,47,97,103,113,139,151,233,373,571,643,887,911,4703] {(1048573,0,19807040628566084398385987584,{43,823,1213,6007,15583,783487,1048573}),(1132447,0,316912650057057350374175801344,{1213,6007,15583,524287,783487,1132447}),(1685503,0,20282409603651670423947251286016,{43,1213,6007,15583,524287,783487,1685503}),(1994623,0,1267650600228229401496703205376,{43,823,1213,6007,524287,783487,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n176165
        · exact n176166
        · exact n176167
        · exact n176170
    have n176163 : has 31 524287 0 77371252455336267181195264 {43,823,1213,6007,6121,15583,524287} := by
      refine checked 30 524287 0 77371252455336267181195264 {43,823,1213,6007,6121,15583,524287} 1685504 13648797 31
        (fun f => ((if f=6121 then 6 else if f=15583 then 34 else 5) : ℚ)/33554432) (5/33554432 : ℚ)
        [3,5,7,11,13,17,19,23,31,37,41,47,97,103,113,139,151,233,379,571,643] {(783487,0,9903520314283042199192993792,{43,823,1213,6007,15583,524287,783487}),(1048573,0,154742504910672534362390528,{43,823,1213,6007,6121,15583,1048573}),(1132447,0,2475880078570760549798248448,{1213,6007,6121,15583,524287,1132447}),(1685503,0,158456325028528675187087900672,{43,1213,6007,6121,15583,524287,1685503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n176164
        · exact n176171
        · exact n176178
        · exact n176180
    have n176162 : has 29 1994623 0 309485009821345068724781056 {6007,6121,417271,1685503,1994623} := by
      refine checked 28 1994623 0 309485009821345068724781056 {6007,6121,417271,1685503,1994623} 1994624 39968606 31
        (fun f => ((if f=6121 then 43 else 14) : ℚ)/268435456) (14/268435456 : ℚ)
        [3,5,7,11,31,37,47,101,233,379,677] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176161 : has 30 1685503 0 2417851639229258349412352 {6007,6121,15583,417271,1685503} := by
      refine checked 29 1685503 0 2417851639229258349412352 {6007,6121,15583,417271,1685503} 1994624 12211178 31
        (fun _ => (11/67108864 : ℚ)) (11/67108864 : ℚ)
        [3,5,7,11,31,37,47,101,139,233,379] {(1994623,0,309485009821345068724781056,{6007,6121,417271,1685503,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176162
    have n176160 : has 29 1994623 0 19342813113834066795298816 {823,6007,417271,783487,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176159 : has 29 1685503 0 309485009821345068724781056 {6007,15583,417271,783487,1685503} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176158 : has 30 783487 0 151115727451828646838272 {823,6007,15583,417271,783487} := by
      refine checked 29 783487 0 151115727451828646838272 {823,6007,15583,417271,783487} 1994624 56717735 31
        (fun f => ((if f=6007 then 11 else 10) : ℚ)/268435456) (10/268435456 : ℚ)
        [3,5,7,11,17,23,31,37,47,61,97,139,233,373,643,677] {(1685503,0,309485009821345068724781056,{6007,15583,417271,783487,1685503}),(1994623,0,19342813113834066795298816,{823,6007,417271,783487,1994623})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176159
        · exact n176160
    have n176157 : has 30 524287 0 618970019642690137449562112 {823,6007,6121,15583,417271,524287} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176156 : has 31 417271 0 1180591620717411303424 {823,6007,6121,15583,417271} := by
      refine checked 30 417271 0 1180591620717411303424 {823,6007,6121,15583,417271} 1685504 22036926 31
        (fun f => ((if f=6121 then 43 else if f=15583 then 270 else 25) : ℚ)/268435456) (25/268435456 : ℚ)
        [3,5,7,11,23,31,37,47,61,233,379,643] {(524287,0,618970019642690137449562112,{823,6007,6121,15583,417271,524287}),(783487,0,151115727451828646838272,{823,6007,15583,417271,783487}),(1685503,0,2417851639229258349412352,{6007,6121,15583,417271,1685503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176157
        · exact n176158
        · exact n176161
    have n176155 : has 30 9059551 0 37778931862957161709568 {1213,6007,6121,15583,9059551} := by
      refine checked 29 9059551 0 37778931862957161709568 {1213,6007,6121,15583,9059551} 9059552 74308605 31
        (fun f => ((if f=6007 then 22 else if f=6121 then 86 else 15) : ℚ)/536870912) (15/536870912 : ℚ)
        [3,5,7,17,19,31,37,139,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176154 : has 30 1994623 0 151115727451828646838272 {1213,6007,6121,283111,1994623} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176153 : has 30 783487 0 151115727451828646838272 {1213,6007,15583,283111,783487} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176152 : has 30 524287 0 618970019642690137449562112 {1213,6007,6121,15583,283111,524287} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176151 : has 31 283111 0 1180591620717411303424 {1213,6007,6121,15583,283111} := by
      refine checked 30 283111 0 1180591620717411303424 {1213,6007,6121,15583,283111} 9059552 37468994 31
        (fun f => ((if f=6121 then 43 else 15) : ℚ)/268435456) (15/268435456 : ℚ)
        [3,5,7,17,19,23,31,37,47,137,139,179,233,379] {(524287,0,618970019642690137449562112,{1213,6007,6121,15583,283111,524287}),(783487,0,151115727451828646838272,{1213,6007,15583,283111,783487}),(1994623,0,151115727451828646838272,{1213,6007,6121,283111,1994623}),(9059551,0,37778931862957161709568,{1213,6007,6121,15583,9059551})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n176152
        · exact n176153
        · exact n176154
        · exact n176155
    have n176150 : has 31 131071 0 19342813113834066795298816 {43,823,1213,6007,6121,15583,131071} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176149 : has 32 15583 0 147573952589676412928 {43,823,1213,6007,6121,15583} := by
      refine checked 31 15583 0 147573952589676412928 {43,823,1213,6007,6121,15583} 783488 9631838 31
        (fun f => ((if f=43 then 30 else if f=823 then 40 else if f=15583 then 34 else 7) : ℚ)/33554432) (7/33554432 : ℚ)
        [3,5,7,13,19,23,31,37,47,73,83,139,233,359,379] {(131071,0,19342813113834066795298816,{43,823,1213,6007,6121,15583,131071}),(283111,0,1180591620717411303424,{1213,6007,6121,15583,283111}),(417271,0,1180591620717411303424,{823,6007,6121,15583,417271}),(524287,0,77371252455336267181195264,{43,823,1213,6007,6121,15583,524287}),(783487,0,18889465931478580854784,{43,823,1213,6007,15583,783487})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact n176150
        · exact n176151
        · exact n176156
        · exact n176163
        · exact n176181
    have n176148 : has 32 12241 0 9223372036854775808 {43,487,823,1213,6007,12241} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176147 : has 32 8191 0 37778931862957161709568 {43,487,823,1213,6007,6121,8191} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176146 : has 33 6121 0 4611686018427387904 {43,487,823,1213,6007,6121} := by
      refine checked 32 6121 0 4611686018427387904 {43,487,823,1213,6007,6121} 15584 269591 17
        (fun _ => (1/131072 : ℚ)) (1/131072 : ℚ)
        [3,5,7,13,19,23,29,31,41,73,83,139,233,359] {(8191,0,37778931862957161709568,{43,487,823,1213,6007,6121,8191}),(12241,0,9223372036854775808,{43,487,823,1213,6007,12241}),(15583,0,147573952589676412928,{43,823,1213,6007,6121,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176147
        · exact n176148
        · exact n176149
    have n176145 : has 34 6007 0 2305843009213693952 {43,487,823,1213,3061,6007} := by
      refine checked 33 6007 0 2305843009213693952 {43,487,823,1213,3061,6007} 8192 129141 17
        (fun f => ((if f=487 then 135 else 17) : ℚ)/1048576) (17/1048576 : ℚ)
        [3,5,7,13,19,29,31,41,47,73,83,139,661] {(6121,0,4611686018427387904,{43,487,823,1213,6007,6121}),(8191,0,18889465931478580854784,{43,487,823,1213,3061,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176146
        · exact n176183
    have n176144 : has 32 16381 0 604462909807314587353088 {487,751,823,1213,3061,5503,16381} := by
      refine checked 31 16381 0 604462909807314587353088 {487,751,823,1213,3061,5503,16381} 16382 1210500 17
        (fun _ => (7/4194304 : ℚ)) (7/4194304 : ℚ)
        [3,5,7,13,17,19,23,29,31,43,47,83,97,139,181,233,661] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176143 : has 31 131071 0 1267650600228229401496703205376 {751,823,1213,3061,5503,8191,15583,131071} := by
      refine checked 30 131071 0 1267650600228229401496703205376 {751,823,1213,3061,5503,8191,15583,131071} 131072 1623571 19
        (fun f => ((if f=8191 then 129 else 21) : ℚ)/16777216) (21/16777216 : ℚ)
        [3,5,7,11,13,29,31,37,43,61,83,139,661] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176142 : has 31 16381 0 19342813113834066795298816 {751,823,1213,3061,5503,15583,16381} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176141 : has 32 15583 0 9671406556917033397649408 {751,823,1213,3061,5503,8191,15583} := by
      refine checked 31 15583 0 9671406556917033397649408 {751,823,1213,3061,5503,8191,15583} 131072 759330 19
        (fun f => ((if f=8191 then 65 else 23) : ℚ)/8388608) (23/8388608 : ℚ)
        [3,5,7,13,29,31,43,47,61,83,97,139,661] {(16381,0,19342813113834066795298816,{751,823,1213,3061,5503,15583,16381}),(131071,0,1267650600228229401496703205376,{751,823,1213,3061,5503,8191,15583,131071})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176142
        · exact n176143
    have n176140 : has 33 8191 0 302231454903657293676544 {487,751,823,1213,3061,5503,8191} := by
      refine checked 32 8191 0 302231454903657293676544 {487,751,823,1213,3061,5503,8191} 16382 202854 17
        (fun _ => (21/2097152 : ℚ)) (21/2097152 : ℚ)
        [3,5,7,13,17,23,29,31,43,47,97,139,661] {(15583,0,9671406556917033397649408,{751,823,1213,3061,5503,8191,15583}),(16381,0,604462909807314587353088,{487,751,823,1213,3061,5503,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176141
        · exact n176144
    have n176139 : has 32 15583 0 2361183241434822606848 {751,823,1213,5503,6121,15583} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176138 : has 32 12241 0 147573952589676412928 {487,751,823,1213,5503,12241} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176137 : has 32 8191 0 604462909807314587353088 {487,751,823,1213,5503,6121,8191} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176136 : has 33 6121 0 73786976294838206464 {487,751,823,1213,5503,6121} := by
      refine checked 32 6121 0 73786976294838206464 {487,751,823,1213,5503,6121} 15584 397804 17
        (fun _ => (11/2097152 : ℚ)) (11/2097152 : ℚ)
        [3,5,7,13,17,23,29,31,43,97,139] {(8191,0,604462909807314587353088,{487,751,823,1213,5503,6121,8191}),(12241,0,147573952589676412928,{487,751,823,1213,5503,12241}),(15583,0,2361183241434822606848,{751,823,1213,5503,6121,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176137
        · exact n176138
        · exact n176139
    have n176135 : has 32 15583 0 9444732965739290427392 {823,1213,3061,5503,6007,15583} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176134 : has 32 8191 0 2417851639229258349412352 {487,823,1213,3061,5503,6007,8191} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176133 : has 32 6121 0 590295810358705651712 {487,823,1213,5503,6007,6121} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176132 : has 33 6007 0 295147905179352825856 {487,823,1213,3061,5503,6007} := by
      refine checked 32 6007 0 295147905179352825856 {487,823,1213,3061,5503,6007} 15584 440396 17
        (fun _ => (5/1048576 : ℚ)) (5/1048576 : ℚ)
        [3,5,7,13,17,19,23,29,31,41,43,47,139,661] {(6121,0,590295810358705651712,{487,823,1213,5503,6007,6121}),(8191,0,2417851639229258349412352,{487,823,1213,3061,5503,6007,8191}),(15583,0,9444732965739290427392,{823,1213,3061,5503,6007,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176133
        · exact n176134
        · exact n176135
    have n176131 : has 34 5503 0 36893488147419103232 {487,751,823,1213,3061,5503} := by
      refine checked 33 5503 0 36893488147419103232 {487,751,823,1213,3061,5503} 8192 158501 17
        (fun f => ((if f=487 then 270 else 27) : ℚ)/2097152) (27/2097152 : ℚ)
        [3,5,7,13,29,31,43,47,97,139,661] {(6007,0,295147905179352825856,{487,823,1213,3061,5503,6007}),(6121,0,73786976294838206464,{487,751,823,1213,5503,6121}),(8191,0,302231454903657293676544,{487,751,823,1213,3061,5503,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176132
        · exact n176136
        · exact n176140
    have n176130 : has 35 3061 0 288230376151711744 {43,487,751,823,1213,3061} := by
      refine checked 34 3061 0 288230376151711744 {43,487,751,823,1213,3061} 8192 42727 17
        (fun f => ((if f=487 then 68 else 25) : ℚ)/524288) (25/524288 : ℚ)
        [3,5,7,13,19,29,31,47,73,83,97,139,661] {(5503,0,36893488147419103232,{487,751,823,1213,3061,5503}),(6007,0,2305843009213693952,{43,487,823,1213,3061,6007}),(6121,0,576460752303423488,{43,487,751,823,1213,6121}),(8191,0,2361183241434822606848,{43,487,751,823,1213,3061,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact n176131
        · exact n176145
        · exact n176187
        · exact n176245
    have n176129 : has 36 1531 0 144115188075855872 {43,487,751,823,1213,1531} := by
      refine checked 35 1531 0 144115188075855872 {43,487,751,823,1213,1531} 6008 39370 13
        (fun f => ((if f=487 then 17 else 7) : ℚ)/131072) (7/131072 : ℚ)
        [3,5,7,19,23,29,31,37,73,83,97,139] {(3061,0,288230376151711744,{43,487,751,823,1213,3061}),(5503,0,18446744073709551616,{487,751,823,1213,1531,5503}),(6007,0,1152921504606846976,{43,487,823,1213,1531,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176130
        · exact n176247
        · exact n176251
    have n176128 : has 37 1213 0 36028797018963968 {43,383,487,751,823,1213} := by
      refine checked 36 1213 0 36028797018963968 {43,383,487,751,823,1213} 1532 28254 13
        (fun f => ((if f=43 then 96 else if f=487 then 34 else if f=751 then 88 else 19) : ℚ)/262144) (19/262144 : ℚ)
        [3,5,7,11,19,23,29,31,127,139] {(1531,0,144115188075855872,{43,487,751,823,1213,1531})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176129
    have n176127 : has 38 823 0 18014398509481984 {43,383,487,607,751,823} := by
      refine checked 37 823 0 18014398509481984 {43,383,487,607,751,823} 1532 7226 13
        (fun f => ((if f=43 then 24 else if f=751 then 22 else 19) : ℚ)/65536) (19/65536 : ℚ)
        [3,5,7,11,19,23,29,127] {(1213,0,36028797018963968,{43,383,487,751,823,1213}),(1531,0,72057594037927936,{43,487,607,751,823,1531})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176128
        · exact n176252
    have n176126 : has 39 751 0 2251799813685248 {43,103,383,487,607,751} := by
      refine checked 38 751 0 2251799813685248 {43,103,383,487,607,751} 1214 6015 13
        (fun f => ((if f=43 then 12 else if f=383 then 43 else 11) : ℚ)/32768) (11/32768 : ℚ)
        [3,5,7,19,23] {(823,0,18014398509481984,{43,383,487,607,751,823}),(1213,0,4503599627370496,{43,103,383,487,751,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176127
        · exact n176259
    have n176125 : has 40 607 0 140737488355328 {43,47,103,383,487,607} := by
      refine checked 39 607 0 140737488355328 {43,47,103,383,487,607} 824 5858 13
        (fun f => ((if f=43 then 24 else if f=383 then 86 else if f=607 then 109 else 23) : ℚ)/65536) (23/65536 : ℚ)
        [3,5,7,17,23,31,53] {(751,0,2251799813685248,{43,103,383,487,607,751}),(823,0,1125899906842624,{43,47,383,487,607,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176126
        · exact n176263
    have n176124 : has 41 487 0 4398046511104 {19,43,47,103,383,487} := by
      refine checked 40 487 0 4398046511104 {19,43,47,103,383,487} 752 3687 13
        (fun f => ((if f=103 then 40 else if f=383 then 22 else 9) : ℚ)/16384) (9/16384 : ℚ)
        [3,5,7,11,23,31] {(607,0,140737488355328,{43,47,103,383,487,607}),(751,0,70368744177664,{19,43,103,383,487,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176125
        · exact n176265
    have n176123 : has 42 383 0 549755813888 {19,43,47,61,103,383} := by
      refine checked 41 383 0 549755813888 {19,43,47,61,103,383} 608 7425 13
        (fun f => ((if f=43 then 96 else if f=47 then 700 else if f=61 then 269 else if f=103 then 638 else if f=383 then 343 else 71) : ℚ)/262144) (71/262144 : ℚ)
        [3,5,7,11,23,71,167] {(487,0,4398046511104,{19,43,47,103,383,487}),(607,0,17592186044416,{43,47,61,103,383,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176124
        · exact n176266
    have n176122 : has 39 1123 0 8796093022208 {43,61,607,823,1123} := by
      refine checked 38 1123 0 8796093022208 {43,61,607,823,1123} 1124 11297 13
        (fun f => ((if f=43 then 96 else if f=61 then 269 else if f=607 then 433 else 47) : ℚ)/262144) (47/262144 : ℚ)
        [3,5,7,13,23,29] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176121 : has 40 823 0 2199023255552 {43,61,281,607,823} := by
      refine checked 39 823 0 2199023255552 {43,61,281,607,823} 1124 3921 13
        (fun f => ((if f=61 then 34 else if f=607 then 55 else 17) : ℚ)/32768) (17/32768 : ℚ)
        [3,5,7,23,29] {(1123,0,8796093022208,{43,61,607,823,1123})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176122
    have n176120 : has 41 607 0 274877906944 {43,61,103,281,607} := by
      refine checked 40 607 0 274877906944 {43,61,103,281,607} 824 4042 13
        (fun f => ((if f=61 then 68 else if f=281 then 117 else if f=607 then 109 else 33) : ℚ)/65536) (33/65536 : ℚ)
        [3,5,23] {(823,0,2199023255552,{43,61,281,607,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176121
    have n176119 : has 39 1123 0 8796093022208 {43,103,487,607,1123} := by
      refine checked 38 1123 0 8796093022208 {43,103,487,607,1123} 1124 11231 13
        (fun f => ((if f=43 then 24 else if f=607 then 109 else 12) : ℚ)/65536) (12/65536 : ℚ)
        [3,5,13,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176118 : has 37 1213 0 140737488355328 {43,487,823,1123,1213} := by
      refine checked 36 1213 0 140737488355328 {43,487,823,1123,1213} 1214 115974 13
        (fun f => ((if f=43 then 763 else if f=487 then 270 else 37) : ℚ)/2097152) (37/2097152 : ℚ)
        [3,5,7,13,23,29,31,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176117 : has 38 1123 0 70368744177664 {43,487,607,823,1123} := by
      refine checked 37 1123 0 70368744177664 {43,487,607,823,1123} 1214 8447 13
        (fun f => ((if f=43 then 3 else 2) : ℚ)/8192) (2/8192 : ℚ)
        [3,5,7,13,23,29] {(1213,0,140737488355328,{43,487,823,1123,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176118
    have n176116 : has 39 823 0 17592186044416 {43,281,487,607,823} := by
      refine checked 38 823 0 17592186044416 {43,281,487,607,823} 1124 36645 13
        (fun f => ((if f=43 then 191 else if f=487 then 68 else if f=607 then 866 else 29) : ℚ)/524288) (29/524288 : ℚ)
        [3,5,7,23,29,59] {(1123,0,70368744177664,{43,487,607,823,1123})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176117
    have n176115 : has 40 607 0 2199023255552 {43,103,281,487,607} := by
      refine checked 39 607 0 2199023255552 {43,103,281,487,607} 1124 4676 13
        (fun f => ((if f=607 then 109 else 29) : ℚ)/65536) (29/65536 : ℚ)
        [3,5,7,23] {(823,0,17592186044416,{43,281,487,607,823}),(1123,0,8796093022208,{43,103,487,607,1123})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176116
        · exact n176119
    have n176114 : has 41 487 0 68719476736 {19,43,103,281,487} := by
      refine checked 40 487 0 68719476736 {19,43,103,281,487} 608 8053 13
        (fun f => ((if f=43 then 48 else if f=103 then 319 else if f=281 then 234 else 33) : ℚ)/131072) (33/131072 : ℚ)
        [3,5,7,11,23,71,167] {(607,0,2199023255552,{43,103,281,487,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176115
    have n176113 : has 42 281 0 8589934592 {19,43,61,103,281} := by
      refine checked 41 281 0 8589934592 {19,43,61,103,281} 608 2234 13
        (fun f => ((if f=61 then 17 else if f=103 then 40 else if f=281 then 30 else 15) : ℚ)/16384) (15/16384 : ℚ)
        [3,5,7,11,23,71,167] {(487,0,68719476736,{19,43,103,281,487}),(607,0,274877906944,{43,61,103,281,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176114
        · exact n176120
    have n176112 : has 40 823 0 2199023255552 {47,61,257,607,823} := by
      refine checked 39 823 0 2199023255552 {47,61,257,607,823} 824 5249 13
        (fun f => ((if f=61 then 68 else if f=257 then 32 else if f=607 then 109 else 25) : ℚ)/65536) (25/65536 : ℚ)
        [3,5,7,13,17,23,29,31,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176111 : has 37 1951 0 2251799813685248 {257,751,823,1213,1951} := by
      refine checked 36 1951 0 2251799813685248 {257,751,823,1213,1951} 1952 12922 13
        (fun f => ((if f=257 then 64 else if f=751 then 44 else 21) : ℚ)/131072) (21/131072 : ℚ)
        [3,5,7,23,29,31,47,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176110 : has 38 1213 0 70368744177664 {61,257,751,823,1213} := by
      refine checked 37 1213 0 70368744177664 {61,257,751,823,1213} 1952 6354 13
        (fun f => ((if f=257 then 32 else if f=751 then 22 else 21) : ℚ)/65536) (21/65536 : ℚ)
        [3,5,7,19,23,29,31,37,139] {(1951,0,2251799813685248,{257,751,823,1213,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176111
    have n176109 : has 39 823 0 35184372088832 {61,257,607,751,823} := by
      refine checked 38 823 0 35184372088832 {61,257,607,751,823} 1214 5622 13
        (fun f => ((if f=61 then 17 else if f=257 then 8 else 6) : ℚ)/16384) (6/16384 : ℚ)
        [3,5,7,13,19,23,29] {(1213,0,70368744177664,{61,257,751,823,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176110
    have n176108 : has 40 751 0 4398046511104 {61,103,257,607,751} := by
      refine checked 39 751 0 4398046511104 {61,103,257,607,751} 824 6125 13
        (fun f => ((if f=103 then 43 else if f=257 then 64 else if f=607 then 217 else if f=751 then 44 else 135) : ℚ)/131072) (43/131072 : ℚ)
        [3,5,13,19,23] {(823,0,35184372088832,{61,257,607,751,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176109
    have n176107 : has 41 607 0 274877906944 {47,61,103,257,607} := by
      refine checked 40 607 0 274877906944 {47,61,103,257,607} 824 2546 13
        (fun f => ((if f=61 then 17 else if f=607 then 28 else 13) : ℚ)/16384) (13/16384 : ℚ)
        [3,5,13,17,23,31,53] {(751,0,4398046511104,{61,103,257,607,751}),(823,0,2199023255552,{47,61,257,607,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176108
        · exact n176112
    have n176106 : has 40 751 0 1099511627776 {19,103,257,487,751} := by
      refine checked 39 751 0 1099511627776 {19,103,257,487,751} 752 29607 13
        (fun f => ((if f=103 then 2552 else if f=257 then 511 else if f=487 then 135 else if f=751 then 350 else 71) : ℚ)/1048576) (71/1048576 : ℚ)
        [3,5,7,11,13,19,23,71,167,317] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176105 : has 38 1213 0 35184372088832 {47,257,487,823,1213} := by
      refine checked 37 1213 0 35184372088832 {47,257,487,823,1213} 1214 13743 13
        (fun f => ((if f=257 then 16 else 5) : ℚ)/32768) (5/32768 : ℚ)
        [3,5,7,11,17,23,29,31,53,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176104 : has 39 823 0 17592186044416 {47,257,487,607,823} := by
      refine checked 38 823 0 17592186044416 {47,257,487,607,823} 1214 5900 13
        (fun f => ((if f=257 then 32 else 23) : ℚ)/65536) (23/65536 : ℚ)
        [3,5,7,11,13,17,23,29,31,53] {(1213,0,35184372088832,{47,257,487,823,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176105
    have n176103 : has 36 6007 0 9007199254740992 {103,487,1213,4111,6007} := by
      refine checked 35 6007 0 9007199254740992 {103,487,1213,4111,6007} 6008 75397 13
        (fun f => ((if f=103 then 160 else if f=487 then 135 else if f=4111 then 256 else 28) : ℚ)/1048576) (28/1048576 : ℚ)
        [3,5,19,31,41,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176102 : has 37 4111 0 1125899906842624 {103,487,751,1213,4111} := by
      refine checked 36 4111 0 1125899906842624 {103,487,751,1213,4111} 6008 19088 13
        (fun f => ((if f=103 then 20 else if f=487 then 17 else if f=4111 then 32 else 14) : ℚ)/131072) (14/131072 : ℚ)
        [3,5,7,29,31,97,139] {(6007,0,9007199254740992,{103,487,1213,4111,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176103
    have n176101 : has 38 1213 0 70368744177664 {103,257,487,751,1213} := by
      refine checked 37 1213 0 70368744177664 {103,257,487,751,1213} 4112 12959 13
        (fun f => ((if f=751 then 44 else 21) : ℚ)/131072) (21/131072 : ℚ)
        [3,5,19,23,31,139] {(4111,0,1125899906842624,{103,487,751,1213,4111})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176102
    have n176100 : has 37 6007 0 2251799813685248 {257,487,607,823,6007} := by
      refine checked 36 6007 0 2251799813685248 {257,487,607,823,6007} 6008 53199 13
        (fun f => ((if f=257 then 32 else if f=487 then 34 else if f=607 then 27 else 10) : ℚ)/262144) (10/262144 : ℚ)
        [3,5,7,19,29,41] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176099 : has 35 8221 0 73786976294838206464 {487,607,751,823,8191,8221} := by
      refine checked 34 8221 0 73786976294838206464 {487,607,751,823,8191,8221} 8222 99029 17
        (fun f => ((if f=487 then 135 else if f=607 then 108 else if f=8191 then 129 else 22) : ℚ)/1048576) (22/1048576 : ℚ)
        [3,5,7,13,29,41,97] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176098 : has 36 8191 0 36893488147419103232 {487,607,751,823,4111,8191} := by
      refine checked 35 8191 0 36893488147419103232 {487,607,751,823,4111,8191} 8222 34285 17
        (fun f => ((if f=487 then 68 else if f=607 then 54 else if f=4111 then 32 else if f=8191 then 65 else 31) : ℚ)/524288) (31/524288 : ℚ)
        [3,5,7,29,97] {(8221,0,73786976294838206464,{487,607,751,823,8191,8221})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176099
    have n176097 : has 34 15583 0 9444732965739290427392 {607,823,4111,6007,8191,15583} := by
      refine checked 33 15583 0 9444732965739290427392 {607,823,4111,6007,8191,15583} 15584 277684 17
        (fun f => ((if f=607 then 432 else if f=4111 then 256 else if f=8191 then 513 else 31) : ℚ)/4194304) (31/4194304 : ℚ)
        [3,5,7,19] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176096 : has 32 16381 0 37778931862957161709568 {607,823,6007,8221,15583,16381} := by
      refine checked 31 16381 0 37778931862957161709568 {607,823,6007,8221,15583,16381} 16382 543534 17
        (fun f => ((if f=607 then 27 else if f=8221 then 2 else 1) : ℚ)/262144) (1/262144 : ℚ)
        [3,5,7,13,19,41,181,233] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176095 : has 33 15583 0 18889465931478580854784 {607,823,6007,8191,8221,15583} := by
      refine checked 32 15583 0 18889465931478580854784 {607,823,6007,8191,8221,15583} 16382 126077 17
        (fun f => ((if f=607 then 108 else 17) : ℚ)/1048576) (17/1048576 : ℚ)
        [3,5,7,13,19,41] {(16381,0,37778931862957161709568,{607,823,6007,8221,15583,16381})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176096
    have n176094 : has 34 8221 0 590295810358705651712 {487,607,823,6007,8191,8221} := by
      refine checked 33 8221 0 590295810358705651712 {487,607,823,6007,8191,8221} 15584 340420 17
        (fun f => ((if f=607 then 432 else if f=8191 then 513 else if f=8221 then 32 else 25) : ℚ)/4194304) (25/4194304 : ℚ)
        [3,5,7,13,17,19,23,41] {(15583,0,18889465931478580854784,{607,823,6007,8191,8221,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176095
    have n176093 : has 35 8191 0 295147905179352825856 {487,607,823,4111,6007,8191} := by
      refine checked 34 8191 0 295147905179352825856 {487,607,823,4111,6007,8191} 15584 73189 17
        (fun f => ((if f=607 then 108 else if f=4111 then 64 else if f=8191 then 129 else 29) : ℚ)/1048576) (29/1048576 : ℚ)
        [3,5,7,17,19,23,41] {(8221,0,590295810358705651712,{487,607,823,6007,8191,8221}),(15583,0,9444732965739290427392,{607,823,4111,6007,8191,15583})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176094
        · exact n176097
    have n176092 : has 36 6007 0 36028797018963968 {487,607,823,4111,6007} := by
      refine checked 35 6007 0 36028797018963968 {487,607,823,4111,6007} 8192 208526 17
        (fun f => ((if f=487 then 539 else if f=607 then 432 else if f=4111 then 1021 else 41) : ℚ)/4194304) (41/4194304 : ℚ)
        [3,5,7,19,29,41] {(8191,0,295147905179352825856,{487,607,823,4111,6007,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176093
    have n176091 : has 37 4111 0 4503599627370496 {487,607,751,823,4111} := by
      refine checked 36 4111 0 4503599627370496 {487,607,751,823,4111} 8192 22760 17
        (fun f => ((if f=487 then 34 else if f=607 then 27 else if f=4111 then 64 else 24) : ℚ)/262144) (24/262144 : ℚ)
        [3,5,7,29,97] {(6007,0,36028797018963968,{487,607,823,4111,6007}),(8191,0,36893488147419103232,{487,607,751,823,4111,8191})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176092
        · exact n176098
    have n176090 : has 36 16447 0 36028797018963968 {487,751,823,1213,16447} := by
      refine checked 35 16447 0 36028797018963968 {487,751,823,1213,16447} 16448 532087 17
        (fun _ => (1/262144 : ℚ)) (1/262144 : ℚ)
        [3,5,7,11,17,23,29,43,97,139] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176089 : has 35 16447 0 1152921504606846976 {751,823,1213,15583,16447} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176088 : has 36 15583 0 18014398509481984 {257,751,823,1213,15583} := by
      refine checked 35 15583 0 18014398509481984 {257,751,823,1213,15583} 16448 944650 17
        (fun f => ((if f=257 then 32 else 9) : ℚ)/4194304) (9/4194304 : ℚ)
        [3,5,7,11,29,97,139] {(16447,0,1152921504606846976,{751,823,1213,15583,16447})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176089
    have n176087 : has 36 8191 0 4611686018427387904 {257,487,751,823,1213,8191} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176086 : has 36 6007 0 4503599627370496 {257,487,823,1213,6007} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176085 : has 36 4111 0 9007199254740992 {487,751,823,1213,4111} := by
      apply extend
      exact Or.inl (by decide +kernel)
    have n176084 : has 37 1213 0 562949953421312 {257,487,751,823,1213} := by
      refine checked 36 1213 0 562949953421312 {257,487,751,823,1213} 16448 131557 17
        (fun _ => (1/65536 : ℚ)) (1/65536 : ℚ)
        [3,5,7,11,17,19,23,29,31,43,97,139] {(4111,0,9007199254740992,{487,751,823,1213,4111}),(6007,0,4503599627370496,{257,487,823,1213,6007}),(8191,0,4611686018427387904,{257,487,751,823,1213,8191}),(15583,0,18014398509481984,{257,751,823,1213,15583}),(16447,0,36028797018963968,{487,751,823,1213,16447})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl
        · exact n176085
        · exact n176086
        · exact n176087
        · exact n176088
        · exact n176090
    have n176083 : has 38 823 0 281474976710656 {257,487,607,751,823} := by
      refine checked 37 823 0 281474976710656 {257,487,607,751,823} 6008 18258 13
        (fun f => ((if f=257 then 16 else if f=487 then 17 else 15) : ℚ)/131072) (15/131072 : ℚ)
        [3,5,7,13,19,23,29,97] {(1213,0,562949953421312,{257,487,751,823,1213}),(4111,0,4503599627370496,{487,607,751,823,4111}),(6007,0,2251799813685248,{257,487,607,823,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl
        · exact n176084
        · exact n176091
        · exact n176100
    have n176082 : has 39 751 0 35184372088832 {103,257,487,607,751} := by
      refine checked 38 751 0 35184372088832 {103,257,487,607,751} 1214 6428 13
        (fun f => ((if f=257 then 32 else if f=751 then 22 else 21) : ℚ)/65536) (21/65536 : ℚ)
        [3,5,7,13,19,23] {(823,0,281474976710656,{257,487,607,751,823}),(1213,0,70368744177664,{103,257,487,751,1213})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176083
        · exact n176101
    have n176081 : has 40 607 0 2199023255552 {47,103,257,487,607} := by
      refine checked 39 607 0 2199023255552 {47,103,257,487,607} 824 6365 13
        (fun f => ((if f=257 then 32 else if f=607 then 109 else 21) : ℚ)/65536) (21/65536 : ℚ)
        [3,5,7,11,13,17,23,31,53] {(751,0,35184372088832,{103,257,487,607,751}),(823,0,17592186044416,{47,257,487,607,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176082
        · exact n176104
    have n176080 : has 41 487 0 68719476736 {19,47,103,257,487} := by
      refine checked 40 487 0 68719476736 {19,47,103,257,487} 752 3627 13
        (fun f => ((if f=103 then 80 else 19) : ℚ)/32768) (19/32768 : ℚ)
        [3,5,7,11,13,23,31] {(607,0,2199023255552,{47,103,257,487,607}),(751,0,1099511627776,{19,103,257,487,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176081
        · exact n176106
    have n176079 : has 42 257 0 8589934592 {19,47,61,103,257} := by
      refine checked 41 257 0 8589934592 {19,47,61,103,257} 608 10402 13
        (fun f => ((if f=47 then 700 else if f=61 then 269 else if f=103 then 638 else if f=257 then 128 else 51) : ℚ)/262144) (51/262144 : ℚ)
        [3,7,11,13,23,71,167] {(487,0,68719476736,{19,47,103,257,487}),(607,0,274877906944,{47,61,103,257,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176080
        · exact n176107
    have n176078 : has 39 907 0 8796093022208 {43,61,751,823,907} := by
      refine checked 38 907 0 8796093022208 {43,61,751,823,907} 908 5144 13
        (fun f => ((if f=61 then 34 else 13) : ℚ)/32768) (13/32768 : ℚ)
        [3,5,7,19,23,29] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176077 : has 40 823 0 2199023255552 {43,61,227,751,823} := by
      refine checked 39 823 0 2199023255552 {43,61,227,751,823} 908 3091 13
        (fun f => ((if f=61 then 17 else 11) : ℚ)/16384) (11/16384 : ℚ)
        [3,5,7,19,23,29] {(907,0,8796093022208,{43,61,751,823,907})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176078
    have n176076 : has 41 751 0 274877906944 {43,61,103,227,751} := by
      refine checked 40 751 0 274877906944 {43,61,103,227,751} 824 3640 13
        (fun f => ((if f=61 then 68 else if f=227 then 145 else 37) : ℚ)/65536) (37/65536 : ℚ)
        [3,5,19,23] {(823,0,2199023255552,{43,61,227,751,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176077
    have n176075 : has 40 823 0 1099511627776 {43,47,227,487,823} := by
      refine checked 39 823 0 1099511627776 {43,47,227,487,823} 824 13079 13
        (fun f => ((if f=43 then 96 else if f=227 then 579 else 41) : ℚ)/262144) (41/262144 : ℚ)
        [3,5,7,11,17,23,29,31,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176074 : has 39 907 0 8796093022208 {43,103,487,751,907} := by
      refine checked 38 907 0 8796093022208 {43,103,487,751,907} 908 5765 13
        (fun _ => (3/8192 : ℚ)) (3/8192 : ℚ)
        [3,5,7,19,23] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176073 : has 36 6007 0 72057594037927936 {487,823,907,5503,6007} := by
      refine checked 35 6007 0 72057594037927936 {487,823,907,5503,6007} 6008 74116 13
        (fun f => ((if f=487 then 135 else if f=907 then 73 else 29) : ℚ)/1048576) (29/1048576 : ℚ)
        [3,5,7,19,29,41,43] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n176072 : has 37 5503 0 9007199254740992 {487,751,823,907,5503} := by
      refine checked 36 5503 0 9007199254740992 {487,751,823,907,5503} 6008 26459 13
        (fun f => ((if f=487 then 9 else 5) : ℚ)/65536) (5/65536 : ℚ)
        [3,5,7,29,43,97] {(6007,0,72057594037927936,{487,823,907,5503,6007})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176073
    have n176071 : has 38 907 0 70368744177664 {43,487,751,823,907} := by
      refine checked 37 907 0 70368744177664 {43,487,751,823,907} 5504 42121 13
        (fun f => ((if f=487 then 68 else if f=751 then 175 else if f=907 then 37 else 25) : ℚ)/524288) (25/524288 : ℚ)
        [3,5,7,19,23,29,83] {(5503,0,9007199254740992,{487,751,823,907,5503})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176072
    have n176070 : has 39 823 0 17592186044416 {43,227,487,751,823} := by
      refine checked 38 823 0 17592186044416 {43,227,487,751,823} 908 8783 13
        (fun f => ((if f=43 then 24 else if f=227 then 37 else if f=751 then 22 else 15) : ℚ)/65536) (15/65536 : ℚ)
        [3,5,7,19,23,29] {(907,0,70368744177664,{43,487,751,823,907})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n176071
    have n176069 : has 40 751 0 2199023255552 {43,103,227,487,751} := by
      refine checked 39 751 0 2199023255552 {43,103,227,487,751} 908 3612 13
        (fun _ => (19/32768 : ℚ)) (19/32768 : ℚ)
        [3,5,7,19,23] {(823,0,17592186044416,{43,227,487,751,823}),(907,0,8796093022208,{43,103,487,751,907})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176070
        · exact n176074
    have n176068 : has 41 487 0 137438953472 {43,47,103,227,487} := by
      refine checked 40 487 0 137438953472 {43,47,103,227,487} 824 4126 13
        (fun f => ((if f=227 then 37 else 8) : ℚ)/16384) (8/16384 : ℚ)
        [3,5,7,17,23,31,53] {(751,0,2199023255552,{43,103,227,487,751}),(823,0,1099511627776,{43,47,227,487,823})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176069
        · exact n176075
    have n176067 : has 42 227 0 17179869184 {43,47,61,103,227} := by
      refine checked 41 227 0 17179869184 {43,47,61,103,227} 752 7645 13
        (fun f => ((if f=47 then 69 else if f=61 then 269 else if f=103 then 638 else if f=227 then 579 else 96) : ℚ)/262144) (69/262144 : ℚ)
        [3,5,7,17,23,31,53] {(487,0,137438953472,{43,47,103,227,487}),(751,0,274877906944,{43,61,103,227,751})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n176068
        · exact n176076
    have n2 : has 43 103 1 4294967296 {19,43,47,61,103} := by
      refine checked 42 103 1 4294967296 {19,43,47,61,103} 608 1619 13
        (fun f => ((if f=47 then 44 else if f=103 then 40 else 21) : ℚ)/16384) (27/16384 : ℚ)
        [3,5,7,11,13,17,23] {(113,0,8589934592,{43,47,61,103,113}),(127,1,549755813888,{19,43,47,61,103,127}),(151,1,34359738368,{43,47,61,103,151}),(191,0,274877906944,{19,43,47,61,103,191}),(227,0,17179869184,{43,47,61,103,227}),(257,0,8589934592,{19,47,61,103,257}),(281,0,8589934592,{19,43,61,103,281}),(383,0,549755813888,{19,43,47,61,103,383}),(487,1,34359738368,{19,43,47,103,487}),(563,0,17179869184,{19,43,61,103,563}),(607,1,137438953472,{43,47,61,103,607})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3
        · exact h1
        · exact h2
        · exact h4
        · exact n176067
        · exact n176079
        · exact n176113
        · exact n176123
        · exact n176271
        · exact n176280
        · exact n176281
    exact n2

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
