import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1

/-!
Split the residual odd cycle into length seven and length at least nine.
The shortest odd cycle fixes the possible gaps between anchors joined
by residual walks of length two or three.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1


def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 12 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2) + n^3 →
  3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  (∀ x y, G.Adj x y → 8*(d x+d y) < 5*n) →
  G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 → ¬ (G.induce R).Colorable 2 →
  (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (26 ≤ n → ∃ a b c t, a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
  let k := 7
  ∀ f : ℕ → R, f k = f 0 → (∀ i < k, G.Adj (f i).1 (f (i+1)).1) →
  (∀ i j, i < j → j < k → f i ≠ f j) →
  (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, g l = g 0 ∧ ∀ i < l, G.Adj (g i).1 (g (i+1)).1) →
  (∀ x : R, ((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2) →
  let a i (x : R) := G.Adj (f i).1 x.1
  (∀ i j x, i<j → j<k → a i x → a j x → j-i=2 ∨ j-i=k-2) →
  (∀ i j x y, i≤j → j<k → a i x → G.Adj x.1 y.1 → a j y →
    j-i=1 ∨ j-i=3 ∨ j-i=k-3 ∨ j-i=k-1) →
  let p := fun x => (decide (G.Adj u x), decide (G.Adj v x), fun i : Fin k => decide (G.Adj (f i).1 x))
  (∀ w : Bool × Bool × (Fin k → Bool) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 12 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2) + n^3 →
  3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  (∀ x y, G.Adj x y → 8*(d x+d y) < 5*n) →
  G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 → ¬ (G.induce R).Colorable 2 →
  (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (26 ≤ n → ∃ a b c t, a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
  ∀ k : ℕ, 9 ≤ k → Odd k →
  ∀ f : ℕ → R, f k = f 0 → (∀ i < k, G.Adj (f i).1 (f (i+1)).1) →
  (∀ i j, i < j → j < k → f i ≠ f j) →
  (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, g l = g 0 ∧ ∀ i < l, G.Adj (g i).1 (g (i+1)).1) →
  (∀ x : R, ((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2) →
  let a i (x : R) := G.Adj (f i).1 x.1
  (∀ i j x, i<j → j<k → a i x → a j x → j-i=2 ∨ j-i=k-2) →
  (∀ i j x y, i≤j → j<k → a i x → G.Adj x.1 y.1 → a j y →
    j-i=1 ∨ j-i=3 ∨ j-i=k-3 ∨ j-i=k-1) →
  let p := fun x => (decide (G.Adj u x), decide (G.Adj v x), fun i : Fin k => decide (G.Adj (f i).1 x))
  (∀ w : Bool × Bool × (Fin k → Bool) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

section Helpers

private lemma join_segments {W : Type} {J : SimpleGraph W}
    {p q : ℕ} {g h : ℕ → W} (hg : ∀ i < p, J.Adj (g i) (g (i+1)))
    (hh : ∀ i < q, J.Adj (h i) (h (i+1)))
    (hgh : g p = h 0) (hhg : h q = g 0) (hp : 0 < p) :
    ∃ w : ℕ → W, w (p+q) = w 0 ∧ ∀ i < p+q, J.Adj (w i) (w (i+1)) := by
  let w (i : ℕ) := if i < p then g i else h (i-p)
  refine ⟨w, ?_, ?_⟩
  · simpa [w, if_neg (show ¬ p+q < p by omega), if_pos hp] using hhg
  · intro i hi
    by_cases hnext : i+1 < p
    · simpa [w, if_pos (show i < p by omega), if_pos hnext] using hg i (by omega)
    · by_cases hcur : i < p
      · simpa [w, if_pos hcur, if_neg hnext, show i+1-p=0 by omega,
          show i+1=p by omega, hgh] using hg i hcur
      · simpa [w, if_neg hcur, if_neg hnext, show i+1-p=i-p+1 by omega]
          using hh (i-p) (by omega)

private lemma allowed_gap {W : Type} {J : SimpleGraph W} {k : ℕ}
    {f : ℕ → W} (hf : f k = f 0)
    (he : ∀ i < k, J.Adj (f i) (f (i+1)))
    (hmin : ∀ l < k, Odd l → ¬ ∃ g : ℕ → W, g l = g 0 ∧ ∀ i < l, J.Adj (g i) (g (i+1)))
    {i j m : ℕ} (hij : i ≤ j) (hj : j < k)
    {p : ℕ → W} (hp : ∀ t < m, J.Adj (p t) (p (t+1)))
    (hpi : p 0 = f i) (hpj : p m = f j) :
    (Odd (m + (j-i)) → k ≤ m + (j-i)) ∧
    (Odd (m + (k-(j-i))) → k ≤ m + (k-(j-i))) := by
  constructor
  · intro hodd
    by_contra! hlt
    let g (t : ℕ) := p (m-t)
    have hg : ∀ t < m, J.Adj (g t) (g (t+1)) := by
      intro t ht
      simpa [g, show m-(t+1)+1=m-t by omega] using (hp (m-(t+1)) (by omega)).symm
    by_cases hm : m = 0
    · have hret : f j = f i := by simpa [hm, hpi] using hpj.symm
      apply hmin (j-i) (by omega) (by simpa [hm] using hodd)
      refine ⟨fun t => f (i+t), ?_, ?_⟩
      · simpa [show i+(j-i)=j by omega] using hret
      · intro t ht
        simpa [Nat.add_assoc] using he (i+t) (by omega)
    · apply hmin (m+(j-i)) hlt hodd
      exact join_segments hg (h := fun t => f (i+t))
        (fun t ht => by simpa [Nat.add_assoc] using he (i+t) (by omega))
        (by simpa [g] using hpi)
        (by simpa [g, show i+(j-i)=j by omega] using hpj.symm)
        (by omega)
  · intro hodd
    by_contra! hlt
    let g (t : ℕ) := if t < k-j then f (j+t) else f (t-(k-j))
    have hg : ∀ t < k-(j-i), J.Adj (g t) (g (t+1)) := by
      intro t ht
      by_cases hn : t+1 < k-j
      · simpa [g, if_pos hn, if_pos (show t < k-j by omega), Nat.add_assoc]
          using he (j+t) (by omega)
      · by_cases hc : t < k-j
        · simpa [g, if_neg hn, if_pos hc, show t+1-(k-j)=0 by omega,
            show j+t+1=k by omega, hf] using he (j+t) (by omega)
        · simpa [g, if_neg hn, if_neg hc, show t+1-(k-j)=t-(k-j)+1 by omega]
            using he (t-(k-j)) (by omega)
    have hlen : 0 < k-(j-i) := by omega
    have hodd' : Odd (k-(j-i)+m) := by rwa [Nat.add_comm]
    apply hmin (k-(j-i)+m) (by omega) hodd'
    exact join_segments hg hp
      (by simpa [g, if_neg (show ¬ k-(j-i) < k-j by omega),
        show k-(j-i)-(k-j)=i by omega] using hpi.symm)
      (by simpa [g, if_pos (show 0 < k-j by omega)] using hpj) hlen

private lemma gap_two {W : Type} {J : SimpleGraph W} {k : ℕ}
    (hk : Odd k) {f : ℕ → W} (hf : f k = f 0)
    (he : ∀ i < k, J.Adj (f i) (f (i+1)))
    (hmin : ∀ l < k, Odd l → ¬ ∃ g : ℕ → W, g l = g 0 ∧ ∀ i < l, J.Adj (g i) (g (i+1)))
    {i j : ℕ} (hij : i < j) (hj : j < k) {x : W}
    (hi : J.Adj (f i) x) (hjx : J.Adj (f j) x) :
    j-i=2 ∨ j-i=k-2 := by
  let p (t : ℕ) := if t=0 then f i else if t=1 then x else f j
  have hp : ∀ t < 2, J.Adj (p t) (p (t+1)) := by
    intro t ht
    interval_cases t
    · simpa [p] using hi
    · simpa [p] using hjx.symm
  obtain ⟨h, h'⟩ := allowed_gap hf he hmin hij.le hj hp (by simp [p]) (by simp [p])
  simp only [Nat.odd_iff] at hk h h'
  omega

private lemma gap_three {W : Type} {J : SimpleGraph W} {k : ℕ}
    (hk : Odd k) {f : ℕ → W} (hf : f k = f 0)
    (he : ∀ i < k, J.Adj (f i) (f (i+1)))
    (hmin : ∀ l < k, Odd l → ¬ ∃ g : ℕ → W, g l = g 0 ∧ ∀ i < l, J.Adj (g i) (g (i+1)))
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) {x y : W}
    (hi : J.Adj (f i) x) (hxy : J.Adj x y) (hjy : J.Adj (f j) y) :
    j-i=1 ∨ j-i=3 ∨ j-i=k-3 ∨ j-i=k-1 := by
  let p (t : ℕ) := if t=0 then f i else if t=1 then x else if t=2 then y else f j
  have hp : ∀ t < 3, J.Adj (p t) (p (t+1)) := by
    intro t ht
    interval_cases t
    · simpa [p] using hi
    · simpa [p] using hxy
    · simpa [p] using hjy.symm
  obtain ⟨h, h'⟩ := allowed_gap hf he hmin hij hj hp (by simp [p]) (by simp [p])
  simp only [Nat.odd_iff] at hk h h'
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1.H2 := by
  intro hseven hlong V _ G _ u v
  dsimp only
  intro htf hn hlo hhi hcol hm2 hi hc5 hpair hmlo hm3 hcomp hdeg hlow hsum
    huv hord hheavy hdu hmax hRlo hRhi hRcol hedge htriple hc4
    k hk ho f hf he hinj _ hmin htwo hcut
  have h2 := @gap_two _ (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)))
    k ho f hf he hmin
  have h3 := @gap_three _ (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)))
    k ho f hf he hmin
  by_cases h7 : k = 7
  · subst k
    exact hseven V G u v htf hn hlo hhi hcol hm2 hi hc5 hpair hmlo hm3 hcomp hdeg hlow hsum
      huv hord hheavy hdu hmax hRlo hRhi hRcol hedge htriple hc4 f hf he hinj hmin htwo
      (fun _ _ _ hab hbk ha hb => h2 hab hbk ha hb)
      (fun _ _ _ _ hab hbk ha hxy hb => h3 hab hbk ha hxy hb) hcut
  · have hkmod := Nat.odd_iff.mp ho
    exact hlong V G u v htf hn hlo hhi hcol hm2 hi hc5 hpair hmlo hm3 hcomp hdeg hlow hsum
      huv hord hheavy hdu hmax hRlo hRhi hRcol hedge htriple hc4 k (by omega) ho
      f hf he hinj hmin htwo (fun _ _ _ hab hbk ha hb => h2 hab hbk ha hb)
      (fun _ _ _ _ hab hbk ha hxy hb => h3 hab hbk ha hxy hb) hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1
