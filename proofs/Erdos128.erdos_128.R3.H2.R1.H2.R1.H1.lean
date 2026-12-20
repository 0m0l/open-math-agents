import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H2_R1

/-!
# Quantitative rounding of a balanced blowup

Move fiber weights to endpoints without increasing the edge sum. When the
order is odd, retain the one half-full fiber only for the edge comparison.
The unscaled rounding argument is due to @iskamag in merged R2.
-/

namespace Erdos128BlowupRounding
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

theorem round_blowup {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (U₀ : Finset (V × Fin (2*m))) (hU₀_card : #U₀ = m * Fintype.card V) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      (2*m)^2 * (G.induce S).edgeSet.ncard ≤
        ((G.comap Prod.fst).induce (↑U₀ : Set (V × Fin (2*m)))).edgeSet.ncard := by
  classical
  let n := Fintype.card V
  let H : SimpleGraph (V × Fin (2*m)) := G.comap Prod.fst
  let a₀ : V → ℕ := fun v => #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀))
  have ha₀_le : ∀ v, a₀ v ≤ 2 * m := fun v =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have ha₀_sum : ∑ v : V, a₀ v = m * n := by
    rw [← hU₀_card]
    have hbij : #U₀ = ∑ v : V, #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀)) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
        (fun _ _ => Finset.mem_univ _)
      rw [this]
      apply Finset.sum_congr rfl; intro v _
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hp' := Finset.mem_filter.mp hp; simpa [← hp'.2] using hp'.1⟩
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
      · intro i hi
        exact ⟨(v, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
    exact hbij.symm
  have hQ₀_eq : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
      ∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
    rw [two_mul_induce_edgeSet_ncard]
    have h1 : ∀ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀),
        #(U₀.filter (H.Adj (u, i))) = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
      intro u
      have hdeg : ∀ i : Fin (2 * m), #(U₀.filter (H.Adj (u, i))) =
          ∑ v : V, if G.Adj u v then a₀ v else 0 := by
        intro i
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (s := U₀.filter (H.Adj (u, i))) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        apply Finset.sum_congr rfl; intro v _
        by_cases huv : G.Adj u v
        · rw [if_pos huv]
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp1 := (Finset.mem_filter.mp hp'.1).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp1⟩
          · intro p1 hp1 p2 hp2 heq
            exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
          · intro j hj
            exact ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, huv⟩, rfl⟩, rfl⟩
        · rw [if_neg huv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp heq
          have hadj : G.Adj u p.1 := (Finset.mem_filter.mp hp).2
          rw [heq] at hadj; exact huv hadj
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i)))
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), ∑ v : V, if G.Adj u v then a₀ v else 0 :=
            Finset.sum_congr rfl (fun i _ => hdeg i)
        _ = a₀ u * ∑ v : V, if G.Adj u v then a₀ v else 0 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    have hfibU : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) =
        ∑ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i))) := by
      have hpart := Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
        (fun _ _ => Finset.mem_univ _) (fun p => #(U₀.filter (H.Adj p)))
      rw [← hpart]
      apply Finset.sum_congr rfl; intro u _
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp'.1⟩
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
      · intro i hi
        exact ⟨(u, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        cases p with | mk v j => dsimp at hp'; subst hp'; rfl
    rw [hfibU]
    exact Finset.sum_congr rfl (fun u _ => h1 u)
  let valid : Finset (V → Fin (2 * m + 1)) :=
    Finset.univ.filter (fun f => ∑ v : V, (f v).val = m * n)
  let f₀ : V → Fin (2 * m + 1) := fun v => ⟨a₀ v, Nat.lt_succ_of_le (ha₀_le v)⟩
  have hf₀_mem : f₀ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_sum⟩
  let Q : (V → Fin (2 * m + 1)) → ℕ :=
    fun f => ∑ x : V, ∑ y : V, if G.Adj x y then (f x).val * (f y).val else 0
  let frac : (V → Fin (2 * m + 1)) → ℕ :=
    fun f => #(Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m))
  let score : (V → Fin (2 * m + 1)) → ℕ := fun f => (n + 1) * Q f + frac f
  obtain ⟨f, hf_mem, hf_min⟩ := Finset.exists_min_image valid score ⟨f₀, hf₀_mem⟩
  have hf_sum : ∑ v : V, (f v).val = m * n := (Finset.mem_filter.mp hf_mem).2
  have hQf_le : Q f ≤ Q f₀ := by
    have hsc := hf_min f₀ hf₀_mem
    dsimp only [score] at hsc
    have hfrac_le : frac f₀ ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [n])
    have h1 : (n + 1) * Q f ≤ (n + 1) * Q f₀ + n := by omega
    by_contra hgt
    have : Q f₀ + 1 ≤ Q f := by omega
    have : (n + 1) * (Q f₀ + 1) ≤ (n + 1) * Q f := Nat.mul_le_mul_left (n + 1) this
    have : (n + 1) * (Q f₀ + 1) = (n + 1) * Q f₀ + n + 1 := by ring
    omega
  have hfrac_le1 : frac f ≤ 1 := by
    by_contra hgt
    dsimp only [frac] at hgt
    obtain ⟨u0, hu0, w0, hw0, hne0⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m)))
    have hu0' := (Finset.mem_filter.mp hu0).2
    have hw0' := (Finset.mem_filter.mp hw0).2
    have hpair : ∃ u w : V, u ≠ w ∧ 0 < (f u).val ∧ (f u).val < 2 * m ∧ 0 < (f w).val ∧ (f w).val < 2 * m ∧
        (∑ x : V, if G.Adj u x then (f x).val else 0) ≤ ∑ x : V, if G.Adj w x then (f x).val else 0 := by
      by_cases hle_s : (∑ x : V, if G.Adj u0 x then (f x).val else 0) ≤ ∑ x : V, if G.Adj w0 x then (f x).val else 0
      · exact ⟨u0, w0, hne0, hu0'.1, hu0'.2, hw0'.1, hw0'.2, hle_s⟩
      · exact ⟨w0, u0, hne0.symm, hw0'.1, hw0'.2, hu0'.1, hu0'.2, by omega⟩
    obtain ⟨u, w, huw, hu_lo, hu_hi, hw_lo, hw_hi, hs_le⟩ := hpair
    set δ := min (2 * m - (f u).val) (f w).val
    have hδ_pos : 1 ≤ δ := by omega
    have hδ_u : (f u).val + δ ≤ 2 * m := by omega
    have hδ_w : δ ≤ (f w).val := Nat.min_le_right _ _
    let g : V → Fin (2 * m + 1) := fun x =>
      if x = u then ⟨(f u).val + δ, by omega⟩
      else if x = w then ⟨(f w).val - δ, by omega⟩
      else f x
    have hg_val : ∀ x : V, (g x).val = if x = u then (f u).val + δ else if x = w then (f w).val - δ else (f x).val := by
      intro x; by_cases hxu : x = u
      · subst hxu; simp [g]
      · by_cases hxw : x = w
        · subst hxw; simp [g, hxu]
        · simp [g, hxu, hxw]
    have hg_mem : g ∈ valid := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      have hsum_g : ∑ x : V, (g x).val = ∑ x : V, (f x).val := by
        have hsub : ∀ x : V, (g x).val + (if x = w then δ else 0) = (f x).val + (if x = u then δ else 0) := by
          intro x; rw [hg_val]
          by_cases hxu : x = u
          · subst hxu; simp [huw]
          · by_cases hxw : x = w
            · subst hxw; simp [hxu]; omega
            · simp [hxu, hxw]
        have h1 := Finset.sum_congr rfl (fun x (_ : x ∈ (Finset.univ : Finset V)) => hsub x)
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
        omega
      omega
    have hQg_le : Q g ≤ Q f := by
      have hsh := shift_quad_le G (fun x => (f x).val) huw hδ_w hs_le
      have hEq : Q g = ∑ x : V, ∑ y : V, if G.Adj x y then
          (if x = u then (f u).val + δ else if x = w then (f w).val - δ else (f x).val) *
          (if y = u then (f u).val + δ else if y = w then (f w).val - δ else (f y).val) else 0 := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [hg_val x, hg_val y]
      rw [hEq]; exact hsh
    have hfrac_lt : frac g < frac f := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        rw [hg_val] at hx'
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hxu : x = u
        · subst hxu; exact ⟨hu_lo, hu_hi⟩
        · by_cases hxw : x = w
          · subst hxw; exact ⟨hw_lo, hw_hi⟩
          · simp [hxu, hxw] at hx'; exact hx'
      · intro heq
        by_cases hhit : (f u).val + δ = 2 * m
        · have hu_in : u ∈ Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lo, hu_hi⟩
          rw [← heq] at hu_in
          have := (Finset.mem_filter.mp hu_in).2
          rw [hg_val] at this; simp [hhit] at this
        · have hw_zero : (f w).val - δ = 0 := by omega
          have hw_in : w ∈ Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lo, hw_hi⟩
          rw [← heq] at hw_in
          have := (Finset.mem_filter.mp hw_in).2
          rw [hg_val] at this; simp [huw.symm, hw_zero] at this
    have hsc_lt : score g < score f := by
      dsimp only [score]
      have : (n + 1) * Q g ≤ (n + 1) * Q f := Nat.mul_le_mul_left (n + 1) hQg_le
      omega
    have := hf_min g hg_mem
    omega
  let S : Finset V := Finset.univ.filter (fun v => (f v).val = 2 * m)
  have hS_card : 2 * #S + 1 ≥ n := by
    let F : Finset V := Finset.univ.filter (fun v => 0 < (f v).val ∧ (f v).val < 2 * m)
    have hsum_le : ∑ v : V, (f v).val ≤ 2 * m * #S + (2 * m - 1) * #F := by
      have hsplit : ∀ v : V, (f v).val ≤ (if v ∈ S then 2 * m else 0) + (if v ∈ F then 2 * m - 1 else 0) := by
        intro v
        by_cases hvS : (f v).val = 2 * m
        · have : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
          simp [this, hvS]
        · by_cases hv0 : (f v).val = 0
          · omega
          · have hvF : v ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by have := (f v).isLt; omega⟩
            simp [hvF]; have := (f v).isLt; omega
      calc ∑ v : V, (f v).val
          ≤ ∑ v : V, ((if v ∈ S then 2 * m else 0) + (if v ∈ F then 2 * m - 1 else 0)) :=
            Finset.sum_le_sum (fun v _ => hsplit v)
        _ = (∑ v : V, if v ∈ S then 2 * m else 0) + (∑ v : V, if v ∈ F then 2 * m - 1 else 0) :=
            Finset.sum_add_distrib
        _ = 2 * m * #S + (2 * m - 1) * #F := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
            ring
    have hF1 : #F ≤ 1 := hfrac_le1
    have hbound_n : m * n ≤ 2 * m * #S + (2 * m - 1) := by
      have : (2 * m - 1) * #F ≤ 2 * m - 1 := by
        calc (2 * m - 1) * #F ≤ (2 * m - 1) * 1 := Nat.mul_le_mul_left _ hF1
          _ = 2 * m - 1 := mul_one _
      omega
    have : m * n < m * (2 * #S + 2) := by
      have : m * (2 * #S + 2) = 2 * m * #S + 2 * m := by ring
      omega
    have : n < 2 * #S + 2 := Nat.lt_of_mul_lt_mul_left this
    omega
  have hQS : (2 * m) ^ 2 * (2 * (G.induce (S : Set V)).edgeSet.ncard) ≤ Q f := by
    rw [two_mul_induce_edgeSet_ncard]
    have h1 : (2 * m) ^ 2 * ∑ u ∈ S, #(S.filter (G.Adj u)) =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (2 * m) * (2 * m) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> ring
    rw [h1]
    calc (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (2 * m) * (2 * m) else 0)
        = (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (f u).val * (f v).val else 0) := by
          apply Finset.sum_congr rfl; intro u hu
          apply Finset.sum_congr rfl; intro v hv
          rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      _ ≤ (∑ u ∈ S, ∑ v : V, if G.Adj u v then (f u).val * (f v).val else 0) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      _ ≤ Q f := Finset.sum_le_sum_of_subset (Finset.subset_univ S)

  refine ⟨S,by simpa only [Set.ncard_coe_finset] using hS_card,?_⟩
  have he : Q f₀ = 2 * (H.induce (↑U₀ : Set (V × Fin (2*m)))).edgeSet.ncard := hQ₀_eq.symm
  have hh := hQS.trans (hQf_le.trans_eq he)
  change (2*m)^2 * (G.induce (↑S : Set V)).edgeSet.ncard ≤ _
  rw [show (2*m)^2 * (2*(G.induce (↑S : Set V)).edgeSet.ncard) =
    2*((2*m)^2*(G.induce (↑S : Set V)).edgeSet.ncard) by ring] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)

end Erdos128BlowupRounding

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R1_H2_R1.H1 := by
  intro V _ G m hm U hc
  exact Erdos128BlowupRounding.round_blowup G m hm U hc
