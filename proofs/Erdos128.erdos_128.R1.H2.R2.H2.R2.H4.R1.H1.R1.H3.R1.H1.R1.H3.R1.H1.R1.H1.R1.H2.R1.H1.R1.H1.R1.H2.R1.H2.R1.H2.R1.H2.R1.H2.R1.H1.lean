import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the weighted edges after transferring mass from the anchor to a vertex with no anchor-neighborhood edges. -/

open Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ B v z k P Q D b p m hB hP hBP hv hz hzv hdisj hcap0 hcapb hcut hfloor
  classical
  let _ (X : Set V) : DecidablePred (· ∈ X) := Classical.decPred _
  have hb : 0 < b := by
    have hn := (Set.ncard_pos (s := B)).2 (show B.Nonempty from ⟨v, hv⟩)
    exact Nat.cast_pos.mpr hn
  -- Start with unit weight on P and constant weight a on B.
  let a := (k/2-p)/b
  let s := min a (1-a)
  have ha0 : 0 ≤ a := div_nonneg hcap0 hb.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hb).2 (by simpa only [one_mul] using hcapb)
  have hs0 : 0 ≤ s := le_min ha0 (sub_nonneg.mpr ha1)
  have hsa : s ≤ a := min_le_left _ _
  have hsa' : s ≤ 1-a := min_le_right _ _
  -- Transfer s from v to z. The bounds on s keep both weights in [0, 1].
  let f (x : V) := a + (if x = z then s else 0) - (if x = v then s else 0)
  let F (x : V) : ℚ := if x ∈ B then f x else 0
  let C (x : V) : ℚ := if x ∈ P then 1 else 0
  let w (x : V) := F x + C x
  have bounds (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ B
    · have hxp : x ∉ P := fun hp => Set.disjoint_left.mp hBP hx hp
      simp only [w, F, C, if_pos hx, if_neg hxp, add_zero, f]
      by_cases hxz : x = z
      · have hxv : x ≠ v := fun h => hzv (hxz.symm.trans h)
        simp only [if_pos hxz, if_neg hxv, sub_zero]
        constructor <;> linarith only [ha0, hs0, hsa']
      · by_cases hxv : x = v
        · simp only [if_neg hxz, if_pos hxv, add_zero]
          constructor <;> linarith only [ha1, hs0, hsa]
        · simpa only [if_neg hxz, if_neg hxv, add_zero, sub_zero] using And.intro ha0 ha1
    · by_cases hxp : x ∈ P <;> simp [w, F, C, hx, hxp]
  have restrict (X : Set V) (g : V → ℚ) :
      (∑ x : V, if x ∈ X then g x else 0) = ∑ x∈X.toFinset, g x := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  have hv' := Set.mem_toFinset.mpr hv
  have hz' := Set.mem_toFinset.mpr hz
  have hab : a*b = k/2-p := div_mul_cancel₀ _ hb.ne'
  have cpSum : (∑ x, C x) = p := by
    change (∑ x : V, if x ∈ P then (1:ℚ) else 0) = p
    calc
      _ = ∑ x∈P.toFinset, (1:ℚ) := restrict P (fun _ => 1)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, p,
        Set.ncard_eq_toFinset_card']
  have mass : (∑ x, w x) = k/2 := by
    simp only [w, Finset.sum_add_distrib, cpSum, F, restrict, f, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', hv', hz', if_true, ← Set.ncard_eq_toFinset_card']
    change b*a+s-s+p = k/2
    linarith only [hab]
  let J (U W : V → ℚ) := ∑ x,∑ y,if G.Adj x y then U x*W y else 0
  have sym (U W : V → ℚ) : J U W = J W U := by
    dsimp only [J]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [G.adj_comm y x, mul_comm (U y) (W x)]
  have split : J w w = J F F + J F C + J C F + J C C := by
    have point (x y : V) :
        (if G.Adj x y then w x*w y else 0) =
          (if G.Adj x y then F x*F y else 0) + (if G.Adj x y then F x*C y else 0) +
          (if G.Adj x y then C x*F y else 0) + (if G.Adj x y then C x*C y else 0) := by
      split <;> simp_all only [w] <;> ring
    simp only [J, point, Finset.sum_add_distrib]
  have zero (X : Set V) (hX : G.IsIndepSet X) (g : V → ℚ) :
      J (fun x => if x ∈ X then g x else 0) (fun x => if x ∈ X then g x else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · have hxy : ¬G.Adj x y := fun ha => hX hx hy ha.ne ha
        simp [hxy]
      · by_cases ha : G.Adj x y <;> simp [ha, hy]
    · by_cases ha : G.Adj x y <;> simp [ha, hx]
  have zeroC : J C C = 0 := zero P hP (fun _ => 1)
  rw [zero B hB f, zeroC, sym C F, zero_add, add_zero] at split
  let j (x : V) : ℚ := #(P.toFinset.filter (G.Adj x))
  have cross : J F C = ∑ x∈B.toFinset, f x*j x := by
    have inner (x : V) :
        (∑ y : V, if G.Adj x y then F x*C y else 0) = F x*j x := by
      have count : (∑ y : V, if G.Adj x y then C y else 0) = j x := by
        simp only [C, j]
        rw [Finset.card_filter, Nat.cast_sum]
        have one (y : V) :
            (if G.Adj x y then (if y ∈ P then (1:ℚ) else 0) else 0) =
              (if y ∈ P then (↑(if G.Adj x y then (1:ℕ) else 0):ℚ) else 0) := by
          by_cases ha : G.Adj x y <;> by_cases hy : y ∈ P <;> simp [ha,hy]
        simp only [one]
        exact restrict P (fun y => ((if G.Adj x y then 1 else 0 : ℕ) : ℚ))
      rw [← count, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases ha : G.Adj x y <;> simp [ha]
    dsimp only [J]
    simp only [inner]
    simpa only [F, ite_mul, zero_mul] using restrict B (fun x => f x*j x)
  have jv : j v = p := by
    have heq : P.toFinset.filter (G.Adj v) = P.toFinset := by
      apply Finset.filter_eq_self.mpr
      intro y hy
      exact Set.mem_toFinset.mp hy
    simp only [j, heq, p, Set.ncard_eq_toFinset_card']
  have jz : j z = 0 := by
    have heq : P.toFinset.filter (G.Adj z) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y hy hadj
      exact Set.disjoint_left.mp hdisj (Set.mem_toFinset.mp hy) hadj
    simp only [j, heq, Finset.card_empty, Nat.cast_zero]
  have jm : (∑ x∈B.toFinset, j x) = m := by
    simp only [j, m, Nat.cast_sum, D, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Finset.sum_congr
    · ext x
      trans x ∈ B
      · apply @Set.mem_toFinset
      · symm
        apply @Set.mem_toFinset
    · intro x _
      congr 2
  rw [cross] at split
  have sumCross : (∑ x∈B.toFinset, f x*j x) = a*m-s*p := by
    simp only [f, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq', hv', hz', if_true, jm, jv, jz]
    ring
  rw [sumCross] at split
  have hsB : s*b = min (k/2-p) (b+p-k/2) := by
    dsimp only [s]
    rw [min_mul_of_nonneg _ _ hb.le, hab]
    congr 1
    rw [sub_mul, one_mul, hab]
    ring
  have cut := hcut w bounds (by rw [mass]; exact hfloor)
  change k^2 < 25*J w w at cut
  rw [split] at cut
  have scaled := mul_lt_mul_of_pos_right cut hb
  calc
    _ < 25*((a*m-s*p)+(a*m-s*p))*b := scaled
    _ = 50*((a*b)*m-(s*b)*p) := by ring
    _ = _ := by rw [hab, hsB]
