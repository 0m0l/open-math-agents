import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1

/-!
Split the maximal edge's remainder by whether its shortest odd cycle has length five.
Each branch receives the cycle explicitly, a residual degree bound, and a fractional half-set test.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 → ¬ G.Colorable 4 →
    11240*(∑ x,d x^2)+931*n^3 < 14163*n*e →
    (∀ I,G.IsIndepSet I → 5*I.ncard < 2*n) → ¬ G.Colorable 3 →
    (¬ ∃ c : V → Fin 5,∀ x y,G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
    (∀ x y,¬ G.Adj x y → 2*(N x∪N y).ncard < n) →
    10*n*e < 6*(∑ x,d x^2)+n^3 →
    3*n*(∑ x,d x^2)+8*e^2 < 2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x,4*d x < n) → (∀ x y,G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 26*n < 125*d u →
    (∀ x y,G.Adj x y → d x+d y ≤ d u+d v) → 1000*E R < 43*n^2 →
    (∃ x y,G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z,¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x∪N y∪N z).ncard) →
    (16 ≤ n → ∃ a b c t,a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
    (∀ x y,¬ G.Adj x y →
      let U := N x∪N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x y,¬ (G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
    (∀ x ∈ R,d x+(N x∩R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    let k := 5
    k+d u+d v ≤ n → ∀ f : ℕ → R,f k = f 0 →
    (∀ i < k,G.Adj (f i).1 (f (i+1)).1) → (∀ i j,i < j → j < k → f i ≠ f j) →
    (∀ i j,i+2 ≤ j → j < k → j-i ≤ k-2 → ¬ G.Adj (f i).1 (f j).1) →
    (∀ x : V,((range k).filter fun i => G.Adj x (f i).1).card ≤ 2) →
    (∀ w : V → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,w x →
      (n : ℚ)^2 < 25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    ∃ S : Set V,n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 → ¬ G.Colorable 4 →
    11240*(∑ x,d x^2)+931*n^3 < 14163*n*e →
    (∀ I,G.IsIndepSet I → 5*I.ncard < 2*n) → ¬ G.Colorable 3 →
    (¬ ∃ c : V → Fin 5,∀ x y,G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
    (∀ x y,¬ G.Adj x y → 2*(N x∪N y).ncard < n) →
    10*n*e < 6*(∑ x,d x^2)+n^3 →
    3*n*(∑ x,d x^2)+8*e^2 < 2*n^2*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x,4*d x < n) → (∀ x y,G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 26*n < 125*d u →
    (∀ x y,G.Adj x y → d x+d y ≤ d u+d v) → 1000*E R < 43*n^2 →
    (∃ x y,G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z,¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x∪N y∪N z).ncard) →
    (16 ≤ n → ∃ a b c t,a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
    (∀ x y,¬ G.Adj x y →
      let U := N x∪N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x y,¬ (G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
    (∀ x ∈ R,d x+(N x∩R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    ∀ k : ℕ,7 ≤ k → Odd k →
    k+d u+d v ≤ n → ∀ f : ℕ → R,f k = f 0 →
    (∀ i < k,G.Adj (f i).1 (f (i+1)).1) → (∀ i j,i < j → j < k → f i ≠ f j) →
    (∀ i j,i+2 ≤ j → j < k → j-i ≤ k-2 → ¬ G.Adj (f i).1 (f j).1) →
    (∀ l < k,Odd l → ¬ ∃ g : ℕ → R,g l = g 0 ∧ ∀ i < l,G.Adj (g i).1 (g (i+1)).1) →
    (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2) →
    (∀ w : V → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,w x →
      (n : ℚ)^2 < 25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    ∃ S : Set V,n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

section Helpers

private lemma extend_residual_coloring {V : Type} {G : SimpleGraph V} {k : ℕ}
    (ht : G.CliqueFree 3) (u v : V)
    (h : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable k) :
    G.Colorable (k + 2) := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hu : G.Adj u x then ⟨k, by omega⟩
      else if hv : G.Adj v x then ⟨k + 1, by omega⟩
      else (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩).castAdd 2) ?_⟩
  intro x y hxy he
  by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
  · exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
      ht hux.symm huy hxy
  · by_cases hvy : G.Adj v y
    · simp [hux, huy, hvy, Fin.ext_iff] at he
    · simp [hux, huy, hvy, Fin.ext_iff] at he
      exact (c ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩).isLt.ne' he
  · by_cases hvx : G.Adj v x
    · simp [hux, huy, hvx, Fin.ext_iff] at he
    · simp [hux, huy, hvx, Fin.ext_iff] at he
      exact (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩).isLt.ne he
  · by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
    · exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
        ht hvx.symm hvy hxy
    · simp [hux, huy, hvx, hvy, Fin.ext_iff] at he
      have := (c ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩).isLt
      omega
    · simp [hux, huy, hvx, hvy, Fin.ext_iff] at he
      have := (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩).isLt
      omega
    · let xR : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V) :=
        ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩
      let yR : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V) :=
        ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩
      apply c.valid (v := xR) (w := yR) hxy
      apply Fin.ext
      simpa [hux, huy, hvx, hvy] using congrArg Fin.val he


private lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, Nat.not_even_iff_odd.mp hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := Nat.find hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    Nat.find_spec hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => Nat.find_min hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩


private lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((Finset.range L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((Finset.range L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := Finset.mem_filter.mp (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := Finset.mem_range.mp ha.1
    have hbL := Finset.mem_range.mp hb.1
    have hcL := Finset.mem_range.mp hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp ho1
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm


private lemma no_short_odd_walk {V : Type} (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    {k : ℕ} (hk : k < 5) (ho : Odd k) :
    ¬ ∃ f : ℕ → V, f k = f 0 ∧ ∀ i < k, G.Adj (f i) (f (i+1)) := by
  rintro ⟨f, hloop, hf⟩
  obtain ⟨t, ht⟩ := ho
  have hk' : k = 1 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl
  · have h := hf 0 (by decide)
    change G.Adj (f 0) (f 1) at h
    rw [hloop] at h
    exact G.loopless.irrefl _ h
  · have h := hf 2 (by decide)
    rw [show 2+1 = 3 by decide, hloop] at h
    exact not_adj_of_cliqueFree_three hTF (hf 0 (by decide)) (hf 1 (by decide)) h.symm

private lemma dense_half_weights {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2*S.ncard+1 ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2) :
    ∀ w : V → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((Fintype.card V/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0 := by
  intro w hw hm
  by_contra! hcost
  exact hno (fractional_sparse_half G (fun x => w x) (fun x => hw x) hm hcost)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1.H2 := by
  classical
  intro h1 h2 V _ G u v n e d R hTF hn hlo hhi hmom hα hnot3 hnotC5 hpair hquad hcub hcompl
    hδ hdsum hheavy hlight htriple hC4 hpairR hnot4 _
  obtain ⟨huv, huvdeg, hsum, hdu, hmax, hRhi⟩ := hheavy
  let N := G.neighborSet
  have hnot2 (x y : V) : ¬ (G.induce (Set.univ \ (G.neighborSet x ∪ G.neighborSet y))).Colorable 2 :=
    fun hc => hnot4 (extend_residual_coloring hTF x y hc)
  have hRtf : (G.induce R).CliqueFree 3 := by
    intro t ht
    apply hTF (t.map ⟨Subtype.val, Subtype.val_injective⟩)
    refine ⟨?_, by simp [ht.2]⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact ht.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
  obtain ⟨k, hk, h5, hmin, f, hloop, hf, hinj, hchord⟩ :=
    exists_shortest_odd_walk_of_nonbip (G.induce R) hRtf (hnot2 u v)
  have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) := by
    rw [Set.disjoint_left]
    intro z huz hvz
    exact not_adj_of_cliqueFree_three hTF huv hvz huz
  have hfit : k + d u + d v ≤ n := by
    have hi : Function.Injective (fun i : Fin k => f i.val) := by
      intro i j hij
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (hinj _ _ h j.isLt hij).elim
      · exact h
      · exact (hinj _ _ h i.isLt hij.symm).elim
    have hkR : k ≤ R.ncard := by
      simpa using Nat.card_le_card_of_injective (fun i : Fin k => f i.val) hi
    have hcard := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet v)
    rw [Set.ncard_union_eq hdisj, Nat.card_eq_fintype_card] at hcard
    have htotal : d u + d v + R.ncard = n := by
      simpa only [Set.compl_eq_univ_sdiff] using hcard
    omega
  have hres (x : V) (hx : x ∈ Set.univ \ (N u ∪ N v)) :
      d x + (N x ∩ (Set.univ \ (N u ∪ N v))).ncard + d u + d v ≤
        2 * ((n - 1) / 2) := by
    have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
    have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
    have hU := hpair x u hxu
    have hV := hpair x v hxv
    have hcountU := Set.ncard_union_add_ncard_inter (N x) (N u)
    have hcountV := Set.ncard_union_add_ncard_inter (N x) (N v)
    have hsplit : (N x ∩ N u).ncard + (N x ∩ N v).ncard +
        (N x ∩ (Set.univ \ (N u ∪ N v))).ncard = (N x).ncard := by
      have hsplit' := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N x) (N u ∪ N v)
      rw [Set.inter_union_distrib_left, Set.ncard_union_eq
          (hdisj.mono Set.inter_subset_right Set.inter_subset_right)] at hsplit'
      have hset : N x ∩ (Set.univ \ (N u ∪ N v)) = N x \ (N u ∪ N v) := by
        ext y
        simp
      rwa [hset]
    change 2 * (N x ∪ N u).ncard < n at hU
    change 2 * (N x ∪ N v).ncard < n at hV
    change (N x).ncard + _ + (N u).ncard + (N v).ncard ≤ _
    omega

  by_contra hno
  have hweights := dense_half_weights G hno
  by_cases h : k = 5
  · subst k
    have hdeg : ∀ x : V, ((range 5).filter fun i => G.Adj x (f i).1).card ≤ 2 := by
      intro x
      exact shortest_odd_walk_deg_le_two G hTF hk h5 (fun l hl ho => no_short_odd_walk G hTF hl ho)
        (congrArg Subtype.val hloop) hf x
    exact hno (h1 V G u v hTF hn hlo hhi hnot4 hmom hα hnot3 hnotC5 hpair hquad hcub hcompl
      hδ hdsum huv huvdeg hsum hdu hmax hRhi hlight htriple hC4 hpairR hnot2 hres
      hfit f hloop hf hinj hchord hdeg hweights)
  · have h7 : 7 ≤ k := by obtain ⟨t, ht⟩ := hk; omega
    have hdeg : ∀ x : R, ((range k).filter fun i => G.Adj x.1 (f i).1).card ≤ 2 :=
      shortest_odd_walk_deg_le_two (G.induce R) hRtf hk h5 hmin hloop hf
    exact hno (h2 V G u v hTF hn hlo hhi hnot4 hmom hα hnot3 hnotC5 hpair hquad hcub hcompl
      hδ hdsum huv huvdeg hsum hdu hmax hRhi hlight htriple hC4 hpairR hnot2 hres
      k h7 hk hfit f hloop hf hinj hchord hmin hdeg hweights)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1
