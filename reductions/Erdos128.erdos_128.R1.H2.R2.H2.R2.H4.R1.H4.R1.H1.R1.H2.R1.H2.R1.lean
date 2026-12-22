import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1

/-!
Separate the shortest residual odd cycle of length nine from longer cycles.
A walk of at most four edges bounds the arc whose parity it matches.
Double counting bounds the total residual degree of the cycle.
Fractional rounding lets the density hypothesis use all vertex weights.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let D := ∑ x, d x^2
  G.CliqueFree 3 → 12 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*D + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, A x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ A x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*D + n^3 →
  3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  (∀ x y, A x y → 8*(d x+d y) < 5*n) →
  A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, A x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 → ¬ (G.induce R).Colorable 2 →
  (∃ x y, A x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ A x y ∧ ¬ A x z ∧ ¬ A y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (26 ≤ n → ∃ a b c t, a ≠ c ∧ b ≠ t ∧ A a b ∧ A b c ∧ A c t ∧ A t a) →
  let k := 9
  2*k < n → k + d u + d v ≤ n → R.ncard + d u + d v = n →
  ∀ f : ℕ → R, f k = f 0 → (∀ i < k, A (f i).1 (f (i+1)).1) →
  (∀ i j, i < j → j < k → f i ≠ f j) →
  (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, g l = g 0 ∧ ∀ i < l, A (g i).1 (g (i+1)).1) →
  (∀ x : R, ((range k).filter fun i => A x.1 (f i).1).card ≤ 2) →
  (∑ i ∈ range k, (N (f i).1 ∩ R).ncard) ≤ 2*R.ncard →
  (∀ i j m (g : ℕ → R), i ≤ j → j < k → m ≤ 4 → g 0 = f i → g m = f j →
    (∀ t < m, A (g t).1 (g (t+1)).1) →
    if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) →
  False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let D := ∑ x, d x^2
  G.CliqueFree 3 → 12 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*D + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, A x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ A x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*D + n^3 →
  3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  (∀ x y, A x y → 8*(d x+d y) < 5*n) →
  A u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, A x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 → ¬ (G.induce R).Colorable 2 →
  (∃ x y, A x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ A x y ∧ ¬ A x z ∧ ¬ A y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (26 ≤ n → ∃ a b c t, a ≠ c ∧ b ≠ t ∧ A a b ∧ A b c ∧ A c t ∧ A t a) →
  ∀ k : ℕ, 11 ≤ k → Odd k →
  2*k < n → k + d u + d v ≤ n → R.ncard + d u + d v = n →
  ∀ f : ℕ → R, f k = f 0 → (∀ i < k, A (f i).1 (f (i+1)).1) →
  (∀ i j, i < j → j < k → f i ≠ f j) →
  (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, g l = g 0 ∧ ∀ i < l, A (g i).1 (g (i+1)).1) →
  (∀ x : R, ((range k).filter fun i => A x.1 (f i).1).card ≤ 2) →
  (∑ i ∈ range k, (N (f i).1 ∩ R).ncard) ≤ 2*R.ncard →
  (∀ i j m (g : ℕ → R), i ≤ j → j < k → m ≤ 4 → g 0 = f i → g m = f j →
    (∀ t < m, A (g t).1 (g (t+1)).1) →
    if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25*∑ x, ∑ y, if A x y then w x*w y else 0) →
  False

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

private lemma cycle_degree_sum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Set V) (k : ℕ) (f : ℕ → R)
    (hdeg : ∀ x : R, ((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2) :
    (∑ i ∈ range k, (G.neighborSet (f i).1 ∩ R).ncard) ≤ 2*R.ncard := by
  classical
  have count (i : ℕ) : (G.neighborSet (f i).1 ∩ R).ncard =
      ∑ x ∈ R.toFinset, if G.Adj x (f i).1 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [SimpleGraph.adj_comm, and_comm]
  simp_rw [count]
  rw [Finset.sum_comm]
  calc
    (∑ x ∈ R.toFinset, ∑ i ∈ range k, if G.Adj x (f i).1 then 1 else 0) ≤
        ∑ _x ∈ R.toFinset, 2 := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [← Finset.sum_filter] using hdeg ⟨x, Set.mem_toFinset.mp hx⟩
    _ = 2*R.ncard := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Set.ncard_eq_toFinset_card', Nat.mul_comm]


end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h9 hlong V _ G _ u v
  dsimp only
  intro htf hn hlo hhi hcol hm2 hi hc5 hpair hmlo hm3 hcomp hdeg hlow hsum
    huv hord hheavy hdu hmax hRlo hRhi hRcol hedge htriple hc4
    k hk ho f hf he hinj hmin htwo _ _ _
  by_contra hno
  have hdense (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (Fintype.card V : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0 := by
    classical
    by_contra! hcost
    exact hno (fractional_sparse_half G w hw hm hcost)
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let d (x : V) := (G.neighborSet x).ncard
  have hcard : R.ncard + d u + d v = Fintype.card V := by
    have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) := by
      rw [Set.disjoint_left]
      intro z huz hvz
      exact not_adj_of_cliqueFree_three htf huv hvz huz
    have h := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet v)
    rw [Set.ncard_union_eq hdisj, Nat.card_eq_fintype_card] at h
    have htotal : d u + d v + R.ncard = Fintype.card V := by
      simpa only [R, d, Set.compl_eq_univ_sdiff] using h
    omega
  have hfit : k + d u + d v ≤ Fintype.card V := by
    have hinjective : Function.Injective (fun i : Fin k => f i.val) := by
      intro i j hij
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (hinj _ _ h j.isLt hij).elim
      · exact h
      · exact (hinj _ _ h i.isLt hij.symm).elim
    have hkR : k ≤ R.ncard := by
      simpa using Nat.card_le_card_of_injective (fun i : Fin k => f i.val) hinjective
    omega
  have hsize : 2*k < Fintype.card V := by
    change Fintype.card V < 2*(d u+d v) at hheavy
    omega
  have htot := cycle_degree_sum G R k f htwo
  have hgap (i j m : ℕ) (g : ℕ → R) (hij : i ≤ j) (hj : j < k) (_hm : m ≤ 4)
      (hgi : g 0 = f i) (hgj : g m = f j)
      (hg : ∀ t < m, G.Adj (g t).1 (g (t+1)).1) :
      if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m := by
    have ⟨hdir, hwrap⟩ := @allowed_gap _ (G.induce R) k f hf he hmin i j m
      hij hj g hg hgi hgj
    split
    · exact hdir ‹_›
    · rename_i heven
      have hodd : Odd (m+(k-(j-i))) := by
        simp only [Nat.odd_iff] at *
        omega
      have := hwrap hodd
      omega
  by_cases h : k = 9
  · subst k
    exact h9 V G u v htf hn hlo hhi hcol hm2 hi hc5 hpair hmlo hm3 hcomp hdeg hlow hsum
      huv hord hheavy hdu hmax hRlo hRhi hRcol hedge htriple hc4
      hsize hfit hcard f hf he hinj hmin htwo htot hgap hdense
  · have hk' : 11 ≤ k := by
      have := Nat.odd_iff.mp ho
      omega
    exact hlong V G u v htf hn hlo hhi hcol hm2 hi hc5 hpair hmlo hm3 hcomp hdeg hlow hsum
      huv hord hheavy hdu hmax hRlo hRhi hRcol hedge htriple hc4 k hk' ho
      hsize hfit hcard f hf he hinj hmin htwo htot hgap hdense

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
