import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1

/-!
Orders 21 through 23 reduce to the four color classes and their edge counts.
At higher orders, a counterexample must defeat every cut on the common
refinement of the coloring by two vertex neighborhoods, with the endpoints
available as separate classes.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n e : ℕ) (s : Fin 2 ⊕ Fin 2 → ℕ) (m : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℕ),
    let a := s (.inl 0)
    let b := s (.inl 1)
    let r := s (.inr 0) + s (.inr 1)
    21 ≤ n → n < 24 → (∑ i, s i) = n → 41*n < 250*a → a ≤ b →
    1000*b < 312*n → n ≤ 2*r → 9*r < 5*n → (∀ i, 8*s (.inr i) < 3*n) →
    n^2 < 9*e → 8*e ≤ n^2 → 4*e ≤ n*(a+b) →
    (∀ i, m i i = 0) → (∀ i j, m i j = m j i ∧ m i j ≤ s i * s j) →
    (∑ j, m (.inl 0) j) ≤ a*b → (∑ j, m (.inl 1) j) ≤ a*b →
    (∑ i, ∑ j, m i j) = 2*e →
    ∃ w : Fin 2 ⊕ Fin 2 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ((n/2 : ℕ) : ℚ) ≤ ∑ i, s i * w i ∧
      25 * (∑ i, ∑ j, m i j * w i * w j) ≤ (n : ℚ)^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : V → Fin 2 ⊕ Fin 2),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let D := ∑ x, d x ^ 2
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    24 ≤ n → G.CliqueFree 3 → ¬G.Colorable 3 →
    n^2 < 9*e → 8*e ≤ n^2 → 2*D ≤ n*e →
    11240*D + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      n ≤ 2*S.ncard ∧ n^2 < 50*E S) →
    (∀ x y, G.Adj x y → 2*(d x+d y) ≤ n) →
    10*n*e < 6*D + n^3 →
    3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, 1000*d x < 312*n) → (∃ x, 4*d x ≤ n) →
    G.Adj u v → d u ≤ d v → 41*n < 250*d u → 4*e ≤ n*(d u+d v) →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    d u+d v+R.ncard = n → n ≤ 2*R.ncard → 9*R.ncard < 5*n →
    n^2 < 50*E R → 1000*E R < 47*n^2 →
    (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
    (∀ x y, G.Adj x y → p x ≠ p y) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ z t (w : V → ℚ),
      (∀ x y, x ∉ ({u,v} : Set V) → y ∉ ({u,v} : Set V) → p x = p y →
        (G.Adj z x ↔ G.Adj z y) → (G.Adj t x ↔ G.Adj t y) → w x = w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x*w y else 0) → False

section Helpers

private def fiber {V K : Type} [Fintype V] [DecidableEq K] (p : V → K) (i : K) : Finset V :=
  Finset.univ.filter (fun x => p x = i)

/-- The entry counts ordered adjacent pairs from block `i` to block `j`. -/
private def blockEdges {V K : Type} [Fintype V] [DecidableEq K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → K) (i j : K) : ℕ :=
  ∑ x ∈ fiber p i, ((fiber p j).filter (G.Adj x)).card

private lemma sum_blocks {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (p : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ fiber p i, f x :=
  (Finset.sum_fiberwise_of_maps_to (g := p) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma blockEdges_weighted {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (p x) * w (p y) else 0) =
      ∑ i : K, ∑ j : K, blockEdges G p i j * w i * w j := by
  rw [sum_blocks p (fun x => ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [sum_blocks p (fun y => if G.Adj _ y then w (p _) * w (p y) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockEdges, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxi : p x = i := (Finset.mem_filter.mp hx).2
  have hyj (y : V) (hy : y ∈ fiber p j) : p y = j := (Finset.mem_filter.mp hy).2
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _y ∈ (fiber p j).filter (G.Adj x), w i * w j := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hxi, hyj y (Finset.mem_filter.mp hy).1]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma row_sum {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i : K) :
    ∑ j, blockEdges G p i j = ∑ x ∈ fiber p i, (G.neighborSet x).ncard := by
  classical
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact (sum_blocks p (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm

private lemma fiber_isIndep {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) (p : V → K) (hp : ∀ x y, G.Adj x y → p x ≠ p y) (i : K) :
    G.IsIndepSet (fiber p i : Set V) := by
  intro x hx y hy _
  exact fun hxy => hp x y hxy
    ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)

private lemma blockEdges_symm {V K : Type} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K) (i j : K) :
    blockEdges G p i j = blockEdges G p j i := by
  simp only [blockEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have hs : ¬ G.Adj y x := fun hyx => h hyx.symm
    simp [h, hs]

private lemma blockEdges_diag {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) (i : K) :
    blockEdges G p i i = 0 := by
  unfold blockEdges
  refine Finset.sum_eq_zero fun x hx => ?_
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hp x y (Finset.mem_filter.mp hy).2
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.symm)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro small large V _ _ G _ u v p
  dsimp only
  intro hn hTF h3 he9 he8 hD hmom hind h5 hpair htriple hsum hquad hcub hcomp
    hdeg hmin huv huvord hdu he4 hmax hR hrlo hrhi hRlo hRhi hp hproper h4 _
  classical
  by_cases hlarge : 24 ≤ Fintype.card V
  · by_contra hno
    apply large V G u v p hlarge hTF h3 he9 he8 hD hmom hind h5 hpair htriple
      hsum hquad hcub hcomp hdeg hmin huv huvord hdu he4 hmax hR hrlo hrhi
      hRlo hRhi hp hproper h4
    intro _ _ w _ hw hmass
    by_contra! hedge
    exact hno (fractional_sparse_half G w hw hmass hedge)
  · let s := fun i => (fiber p i).card
    let m := blockEdges G p
    have hu : fiber p (.inl 0) = Finset.univ.filter (G.Adj u) := by
      ext x
      simpa [fiber] using (hp x).1
    have hv : fiber p (.inl 1) = Finset.univ.filter (G.Adj v) := by
      ext x
      simpa [fiber] using (hp x).2
    have hsu : s (.inl 0) = (G.neighborSet u).ncard := by
      rw [ncard_neighborSet_eq_card_filter]; exact congrArg Finset.card hu
    have hsv : s (.inl 1) = (G.neighborSet v).ncard := by
      rw [ncard_neighborSet_eq_card_filter]; exact congrArg Finset.card hv
    have hs : (∑ i, s i) = Fintype.card V := by
      simpa [s] using (sum_blocks p (fun _ => (1 : ℕ))).symm
    have hr : s (.inr 0) + s (.inr 1) =
        (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two, hsu, hsv] at hs
      omega
    have hcard (i : Fin 2) : 8 * s (.inr i) < 3 * Fintype.card V := by
      simpa only [s, Set.ncard_coe_finset] using
        hind _ (fiber_isIndep G p hproper (.inr i))
    have hcapacity (i j : Fin 2 ⊕ Fin 2) : m i j ≤ s i * s j := by
      calc
        m i j ≤ ∑ _x ∈ fiber p i, s j :=
          Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
        _ = s i * s j := by simp [s]
    have hrowu : (∑ j, m (.inl 0) j) ≤ s (.inl 0) * s (.inl 1) := by
      dsimp [m]
      rw [row_sum]
      calc
        _ ≤ ∑ _x ∈ fiber p (.inl 0), s (.inl 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hux := (hp x).1.mp (Finset.mem_filter.mp hx).2
          rw [hsv]
          exact Nat.le_of_add_le_add_left (hmax u x hux)
        _ = _ := by simp [s]
    have hrowv : (∑ j, m (.inl 1) j) ≤ s (.inl 0) * s (.inl 1) := by
      dsimp [m]
      rw [row_sum]
      calc
        _ ≤ ∑ _x ∈ fiber p (.inl 1), s (.inl 0) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hvx := (hp x).2.mp (Finset.mem_filter.mp hx).2
          rw [hsu]
          exact Nat.le_of_add_le_add_right (hmax x v hvx.symm)
        _ = _ := by simp [s, Nat.mul_comm]
    have htotal : (∑ i, ∑ j, m i j) = 2 * G.edgeSet.ncard := by
      dsimp [m]
      simp_rw [row_sum]
      rw [two_mul_edgeSet_ncard]
      exact (sum_blocks p (fun x => (G.neighborSet x).ncard)).symm
    obtain ⟨w, hw, hmass, hedge⟩ := small _ _ s m hn (Nat.lt_of_not_ge hlarge)
      hs (by rwa [hsu]) (by rwa [hsu, hsv]) (by rw [hsv]; exact hdeg v)
      (by rwa [hr]) (by rwa [hr]) hcard he9 he8 (by rwa [hsu, hsv])
      (blockEdges_diag G p hproper) (fun i j => ⟨blockEdges_symm G p i j, hcapacity i j⟩)
      hrowu hrowv htotal
    apply fractional_sparse_half G (fun x => w (p x)) (fun x => hw (p x))
    · refine hmass.trans (le_of_eq ?_)
      rw [sum_blocks p (fun x => w (p x))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2.symm
    · rwa [blockEdges_weighted G p w]

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
