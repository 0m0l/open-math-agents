import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1

/-!
Separate the seven-cycle from longer shortest residual odd cycles. A residual
path of length two or three restricts the cyclic distance between its cycle
endpoints, since otherwise it closes a shorter odd walk.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*(∑ x,d x^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*(∑ x,d x^2)+n^3 →
 3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 ∀ k : ℕ, k=7 → k+d u+d v≤n → ∀ f : ℕ→R,
 let A := (G.induce R).Adj
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f (Set.Iio k) →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j,i<j → j<k → ∀ x,A (f i) x → A x (f j) → j-i=2 ∨ j-i=k-2) →
 (∀ i j,i<j → j<k → ∀ x y,A (f i) x → A x y → A y (f j) →
   j-i=1 ∨ j-i=3 ∨ j-i=k-1 ∨ j-i=k-3) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*(∑ x,d x^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*(∑ x,d x^2)+n^3 →
 3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 ∀ k : ℕ, 9≤k → Odd k → k+d u+d v≤n → ∀ f : ℕ→R,
 let A := (G.induce R).Adj
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f (Set.Iio k) →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j,i<j → j<k → ∀ x,A (f i) x → A x (f j) → j-i=2 ∨ j-i=k-2) →
 (∀ i j,i<j → j<k → ∀ x y,A (f i) x → A x y → A y (f j) →
   j-i=1 ∨ j-i=3 ∨ j-i=k-1 ∨ j-i=k-3) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

section Helpers

private lemma forbiddenArc {W : Type} (J : SimpleGraph W) {k : ℕ} {f : ℕ → W}
    (hk : 0 < k) (hc : f k = f 0) (he : ∀ i < k, J.Adj (f i) (f (i+1)))
    (hm : ∀ l < k, Odd l → ¬ ∃ g : ℕ → W, g l = g 0 ∧ ∀ i < l, J.Adj (g i) (g (i+1)))
    (a m l : ℕ) (hl : 0 < l) (hlt : m+l < k) (ho : Odd (m+l))
    (g : ℕ → W) (h0 : g 0 = f ((a+m)%k)) (h1 : g l = f (a%k))
    (hg : ∀ i < l, J.Adj (g i) (g (i+1))) : False := by
  have periodic (t : ℕ) : J.Adj (f (t%k)) (f ((t+1)%k)) := by
    have hmod := Nat.mod_lt t hk
    have hstep : (t+1)%k = (t%k+1)%k := by
      conv_lhs => rw [Nat.add_mod]
      conv_rhs => rw [Nat.add_mod]
      rw [Nat.mod_mod]
    rw [hstep]
    by_cases h : t%k+1 < k
    · rw [Nat.mod_eq_of_lt h]
      exact he _ hmod
    · have hlast : t%k+1 = k := by omega
      rw [hlast, Nat.mod_self]
      simpa only [hlast, hc] using he _ hmod
  apply hm _ hlt ho
  refine ⟨fun i => if i ≤ m then f ((a+i)%k) else g (i-m), ?_, ?_⟩
  · dsimp only
    rw [if_neg (by omega), if_pos (by omega), show m+l-m=l by omega, add_zero, h1]
  · intro i hi
    dsimp only
    by_cases hbefore : i+1 ≤ m
    · rw [if_pos (by omega), if_pos hbefore, ← Nat.add_assoc]
      exact periodic (a+i)
    · by_cases hmid : i ≤ m
      · have hEq : i = m := by omega
        subst i
        rw [if_pos (le_refl _), if_neg (by omega), show m+1-m=1 by omega, ← h0]
        exact hg 0 hl
      · rw [if_neg hmid, if_neg hbefore, show i+1-m=i-m+1 by omega]
        exact hg _ (by omega)

private lemma cyclePaths {W : Type} (J : SimpleGraph W) {k : ℕ} {f : ℕ → W}
    (hk : 7 ≤ k) (hodd : Odd k) (hc : f k = f 0)
    (he : ∀ i < k, J.Adj (f i) (f (i+1)))
    (hm : ∀ l < k, Odd l → ¬ ∃ g : ℕ → W, g l = g 0 ∧ ∀ i < l, J.Adj (g i) (g (i+1))) :
    (∀ i j, i < j → j < k → ∀ x, J.Adj (f i) x → J.Adj x (f j) →
      j-i=2 ∨ j-i=k-2) ∧
    (∀ i j, i < j → j < k → ∀ x y, J.Adj (f i) x → J.Adj x y → J.Adj y (f j) →
      j-i=1 ∨ j-i=3 ∨ j-i=k-1 ∨ j-i=k-3) := by
  have restrict (i j l : ℕ) (hij : i < j) (hj : j < k) (hl : 0 < l)
      (p q : ℕ → W) (hp0 : p 0 = f i) (hp1 : p l = f j) (hq0 : q 0 = f j)
      (hq1 : q l = f i) (hp : ∀ t < l, J.Adj (p t) (p (t+1)))
      (hq : ∀ t < l, J.Adj (q t) (q (t+1))) :
      (Odd (j-i+l) → k ≤ j-i+l) ∧ (Odd (k-(j-i)+l) → k ≤ k-(j-i)+l) := by
    constructor
    · intro ho
      by_contra! hlt
      apply forbiddenArc J (by omega) hc he hm i (j-i) l hl hlt ho q _ _ hq
      · rwa [show i + (j-i) = j by omega, Nat.mod_eq_of_lt hj]
      · rwa [Nat.mod_eq_of_lt (by omega)]
    · intro ho
      by_contra! hlt
      apply forbiddenArc J (by omega) hc he hm j (k-(j-i)) l hl hlt ho p _ _ hp
      · rwa [show j + (k-(j-i)) = i+k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rwa [Nat.mod_eq_of_lt hj]
  constructor
  · intro i j hij hj x hx hy
    let p (t : ℕ) := if t=0 then f i else if t=1 then x else f j
    let q (t : ℕ) := if t=0 then f j else if t=1 then x else f i
    have h := restrict i j 2 hij hj (by omega) p q
      (by simp [p]) (by simp [p]) (by simp [q]) (by simp [q])
      (by intro t ht; interval_cases t <;> simp_all [p])
      (by intro t ht; interval_cases t <;> simp_all [q, hx.symm, hy.symm])
    have hord : Odd (j-i+2) ∨ Odd (k-(j-i)+2) := by
      obtain ⟨b, hb⟩ := hodd
      by_cases t : Odd (j-i+2)
      · exact Or.inl t
      · obtain ⟨c, hc'⟩ := Nat.not_odd_iff_even.mp t
        exact Or.inr ⟨b+2-c, by omega⟩
    rcases hord with hforward | hwrap
    · have := h.1 hforward
      obtain ⟨a, ha⟩ := hforward
      obtain ⟨b, hb⟩ := hodd
      omega
    · have := h.2 hwrap
      obtain ⟨a, ha⟩ := hwrap
      obtain ⟨b, hb⟩ := hodd
      omega
  · intro i j hij hj x y hx hy hz
    let p (t : ℕ) := if t=0 then f i else if t=1 then x else if t=2 then y else f j
    let q (t : ℕ) := if t=0 then f j else if t=1 then y else if t=2 then x else f i
    have h := restrict i j 3 hij hj (by omega) p q
      (by simp [p]) (by simp [p]) (by simp [q]) (by simp [q])
      (by intro t ht; interval_cases t <;> simp_all [p])
      (by intro t ht; interval_cases t <;> simp_all [q, hx.symm, hy.symm, hz.symm])
    have hord : Odd (j-i+3) ∨ Odd (k-(j-i)+3) := by
      obtain ⟨b, hb⟩ := hodd
      by_cases t : Odd (j-i+3)
      · exact Or.inl t
      · obtain ⟨c, hc'⟩ := Nat.not_odd_iff_even.mp t
        exact Or.inr ⟨b+3-c, by omega⟩
    rcases hord with hforward | hwrap
    · have := h.1 hforward
      obtain ⟨a, ha⟩ := hforward
      obtain ⟨b, hb⟩ := hodd
      omega
    · have := h.2 hwrap
      obtain ⟨a, ha⟩ := hwrap
      obtain ⟨b, hb⟩ := hodd
      omega

private lemma sumResidualDegrees {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Set V} (k : ℕ) (f : ℕ → R)
    (h : ∀ x : R, ((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2) :
    (∑ i ∈ range k, (G.neighborSet (f i).1 ∩ R).ncard) ≤ 2*R.ncard := by
  classical
  let T := R.toFinset
  have hdegree (i : ℕ) : (G.neighborSet (f i).1 ∩ R).ncard =
      (T.filter (G.Adj (f i).1)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp [T, SimpleGraph.mem_neighborSet, and_comm]
  calc
    _ = ∑ i ∈ range k, ∑ x ∈ T, if G.Adj (f i).1 x then 1 else 0 := by
      simp only [hdegree, Finset.card_filter]
    _ = ∑ x ∈ T, ((range k).filter fun i => G.Adj x (f i).1).card := by
      rw [Finset.sum_comm]
      simp only [Finset.card_filter, G.adj_comm]
    _ ≤ ∑ _x ∈ T, 2 := by
      apply Finset.sum_le_sum
      intro x hx
      exact h ⟨x, Set.mem_toFinset.mp hx⟩
    _ = _ := by simp [T, Set.ncard_eq_toFinset_card', Nat.mul_comm]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge huv huvle hcut hu
    hmax hER hlow htriple hfour hcomps hnonbip hres k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hweights
  let R := Set.univ \ (G.neighborSet u∪G.neighborSet v)
  have hinj' : Set.InjOn f (Set.Iio k) := by
    intro i hi j hj he
    have hil : i < k := hi
    have hjl : j < k := hj
    rcases lt_trichotomy i j with hij | h | hji
    · exact False.elim (hinj i j hij hjl he)
    · exact h
    · exact False.elim (hinj j i hji hil he.symm)
  obtain ⟨hpath2, hpath3⟩ := cyclePaths (G.induce R) hk hodd hclosed hadj hmin
  have hdegrees := sumResidualDegrees G k f htwo
  by_cases h7 : k = 7
  · exact h1 V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres k h7 hsize f
      hclosed hadj hinj' hchord hmin htwo hdegrees hpath2 hpath3 hweights
  · have h9 : 9 ≤ k := by obtain ⟨a, ha⟩ := hodd; omega
    exact h2 V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres k h9 hodd hsize f
      hclosed hadj hinj' hchord hmin htwo hdegrees hpath2 hpath3 hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
