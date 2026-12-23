import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H2.R1.H2

Let `K` be a 3-colorable triangle-free graph on `Fin 23` with minimum degree at least 8.
Permute the 3 color classes so that color class `2` has size at most 7 (since `3 * 8 > 23`).
Orient every edge of `K` cyclically along `0 -> 1 -> 2 -> 0` to obtain a directed relation `DAdj`.

1. Acyclicity: any closed directed walk of positive length `L` has `L = 3 * t` (`t >= 1`).
   Partitioning the `3 * t` positions into `t` blocks of 3 consecutive vertices shifted to align
   with any vertex `x`'s color class shows that `x` has no edge to the same-color position and
   at most one edge to the remaining adjacent pair (since `K` is triangle-free). Summing over
   all 23 vertices gives `24 * t <= sum deg <= 23 * t`, contradiction.
2. Homomorphism to Andrasfai `And(8)`: define `h(v)` to be the number of color-2 vertices
   strictly preceding `v` in the transitive closure of `DAdj`. Acyclicity yields `h(v) <= 7`
   everywhere, `h(v) <= 6` for `col v = 2`, `h(u) <= h(v)` on every directed edge `u -> v`,
   and `h(u) + 1 <= h(v)` when `col u = 2`. Setting `f(v) = 8 * (col v).val + h(v)` gives
   a homomorphism into `And(8)` with cyclic edge gaps in `[8, 15]`.
-/

namespace Erdos23Order23H2Proof

open SimpleGraph Finset

private lemma closed_walk_of_transGen_self {α : Type*} {R : α → α → Prop} {a : α}
    (h : Relation.TransGen R a a) :
    ∃ (L : ℕ) (hL : 0 < L) (w : Fin L → α),
      ∀ i : Fin L, R (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) := by
  have hpath : ∀ {b : α}, Relation.TransGen R a b →
      ∃ (L : ℕ) (_ : 0 < L) (w : Fin (L + 1) → α),
        w 0 = a ∧ w (Fin.last L) = b ∧ ∀ i : Fin L, R (w i.castSucc) (w i.succ) := by
    intro b hab
    induction hab with
    | @single b' h1 =>
      refine ⟨1, Nat.zero_lt_one, fun i : Fin (1 + 1) => if i.val = 0 then a else b', by simp, by simp, ?_⟩
      intro i
      have hi : i.val = 0 := by omega
      have h0 : i.castSucc.val = 0 := by simp [hi]
      have h1' : i.succ.val = 1 := by simp [hi]
      simp [h0, h1', h1]
    | @tail b' c' _ hstep ih =>
      obtain ⟨L, hL, w, h0, hlast, hw⟩ := ih
      let w' : Fin (L + 2) → α := Fin.lastCases c' w
      refine ⟨L + 1, Nat.succ_pos L, w', ?_, by dsimp only [w']; rw [Fin.lastCases_last], ?_⟩
      · have h0eq : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc := by
          apply Fin.ext
          simp
        rw [h0eq]
        dsimp only [w']
        rw [Fin.lastCases_castSucc]
        exact h0
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.succ_last]
          dsimp only [w']
          rw [Fin.lastCases_castSucc, Fin.lastCases_last, hlast]
          exact hstep
        · rw [Fin.succ_castSucc]
          dsimp only [w']
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact hw j
  obtain ⟨L, hL, w, h0, hlast, hw⟩ := hpath h
  refine ⟨L, hL, fun i => w i.castSucc, ?_⟩
  intro i
  dsimp only
  by_cases hlt : i.val + 1 < L
  · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
    have heq : (⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L).castSucc = i.succ := by
      apply Fin.ext
      simp [hmod]
    rw [heq]
    exact hw i
  · have hEqL : i.val + 1 = L := by omega
    have hmod : (i.val + 1) % L = 0 := by rw [hEqL, Nat.mod_self]
    have heq1 : (⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L).castSucc = 0 := by
      apply Fin.ext
      simp [hmod]
    have heq2 : i.succ = Fin.last L := by
      apply Fin.ext
      simp [hEqL]
    rw [heq1, h0, ← hlast, ← heq2]
    exact hw i

private lemma triangle_not_both {V : Type*} {K : SimpleGraph V} (hfree : K.CliqueFree 3)
    {x u v : V} (huv : K.Adj u v) (hxu : K.Adj x u) (hxv : K.Adj x v) : False := by
  classical
  exact hfree {x, u, v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxu, hxv, huv⟩)

private lemma gap_symm (a b : Fin 23)
    (h : 8 ≤ (b.val + 23 - a.val) % 23 ∧ (b.val + 23 - a.val) % 23 < 16) :
    8 ≤ (a.val + 23 - b.val) % 23 ∧ (a.val + 23 - b.val) % 23 < 16 := by
  have ha := a.isLt
  have hb := b.isLt
  omega

end Erdos23Order23H2Proof

open SimpleGraph Finset Erdos23Order23H2Proof in
theorem OMA.solution :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro K hfree hdeg hcol
  obtain ⟨c0⟩ := hcol
  have hc_sum :
      (Finset.univ.filter fun v : Fin 23 => c0 v = 0).card +
      (Finset.univ.filter fun v : Fin 23 => c0 v = 1).card +
      (Finset.univ.filter fun v : Fin 23 => c0 v = 2).card = 23 := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∀ v : Fin 23,
        (if c0 v = 0 then 1 else 0) + (if c0 v = 1 then 1 else 0) +
          (if c0 v = 2 then 1 else 0) = 1 := by
      intro v
      generalize c0 v = x
      fin_cases x <;> decide
    simp [h1]
  obtain ⟨cmin, hcmin⟩ : ∃ c : Fin 3, (Finset.univ.filter fun v : Fin 23 => c0 v = c).card ≤ 7 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    omega
  let col : Fin 23 → Fin 3 := fun v => c0 v + (2 - cmin)
  have hcol_valid : ∀ {u v : Fin 23}, K.Adj u v → col u ≠ col v := by
    intro u v huv hEq
    exact c0.valid huv (add_right_cancel hEq)
  have hC_card : (Finset.univ.filter fun v : Fin 23 => col v = 2).card ≤ 7 := by
    have heq : (Finset.univ.filter fun v : Fin 23 => col v = 2) =
        (Finset.univ.filter fun v : Fin 23 => c0 v = cmin) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, col]
      constructor
      · intro h
        have h' : c0 v + (2 - cmin) = cmin + (2 - cmin) := by
          simpa [add_sub_cancel] using h
        exact add_right_cancel h'
      · intro h
        rw [h, add_sub_cancel]
    rw [heq]
    exact hcmin
  let DAdj : Fin 23 → Fin 23 → Prop := fun u v =>
    K.Adj u v ∧ (col v).val = ((col u).val + 1) % 3
  have hD_cover : ∀ u v : Fin 23, K.Adj u v → DAdj u v ∨ DAdj v u := by
    intro u v huv
    have hne : (col u).val ≠ (col v).val := fun h => hcol_valid huv (Fin.ext h)
    have hu := (col u).isLt
    have hv := (col v).isLt
    by_cases h1 : (col v).val = ((col u).val + 1) % 3
    · exact Or.inl ⟨huv, h1⟩
    · exact Or.inr ⟨huv.symm, by omega⟩
  have hacyc : ∀ v : Fin 23, ¬ Relation.TransGen DAdj v v := by
    intro v hcycle
    obtain ⟨L, hL, w, hw⟩ := closed_walk_of_transGen_self hcycle
    have hcol_walk : ∀ k : ℕ,
        (col (w ⟨k % L, Nat.mod_lt _ hL⟩)).val = ((col (w ⟨0, hL⟩)).val + k) % 3 := by
      intro k
      induction k with
      | zero =>
        simp [Nat.mod_eq_of_lt (col _).isLt]
      | succ k ih =>
        have hstep := (hw ⟨k % L, Nat.mod_lt _ hL⟩).2
        have hmod : (k % L + 1) % L = (k + 1) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hfin : (⟨(k % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
            ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ := Fin.ext hmod
        rw [hfin] at hstep
        rw [hstep, ih]
        omega
    have hL3 : 3 ∣ L := by
      have hL0 := hcol_walk L
      have h0eq : (⟨L % L, Nat.mod_lt L hL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext (Nat.mod_self L)
      rw [h0eq] at hL0
      have hlt := (col (w ⟨0, hL⟩)).isLt
      exact Nat.dvd_of_mod_eq_zero (by omega)
    let t := L / 3
    have htL : 3 * t = L := Nat.mul_div_cancel' hL3
    have ht_pos : 0 < t := by omega
    have hrow_le : ∀ x : Fin 23,
        ∑ i : Fin L, (if K.Adj x (w i) then (1 : ℕ) else 0) ≤ t := by
      intro x
      let r : ℕ := ((col x).val + 3 - (col (w ⟨0, hL⟩)).val) % 3
      have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
      have hrL : r < L := by omega
      let eR : Fin t × Fin 3 ≃ Fin L :=
        { toFun := fun kj =>
            ⟨(3 * kj.1.val + kj.2.val + r) % L, Nat.mod_lt _ hL⟩
          invFun := fun i =>
            let s := (i.val + L - r) % L
            (⟨s / 3, by
                have hs : s < L := Nat.mod_lt _ hL
                omega⟩,
             ⟨s % 3, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨k, j⟩ => by
            have hk := k.isLt
            have hj := j.isLt
            have hsum_lt : 3 * k.val + j.val < L := by omega
            have hs : ((3 * k.val + j.val + r) % L + L - r) % L = 3 * k.val + j.val := by
              by_cases hwrap : 3 * k.val + j.val + r < L
              · rw [Nat.mod_eq_of_lt hwrap]
                have h1 : 3 * k.val + j.val + r + L - r = (3 * k.val + j.val) + L := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsum_lt]
              · have hlt2 : 3 * k.val + j.val + r < 2 * L := by omega
                have hmod1 : (3 * k.val + j.val + r) % L = 3 * k.val + j.val + r - L := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hmod1]
                have h1 : 3 * k.val + j.val + r - L + L - r = 3 * k.val + j.val := by omega
                rw [h1, Nat.mod_eq_of_lt hsum_lt]
            apply Prod.ext
            · apply Fin.ext; dsimp only; rw [hs]; omega
            · apply Fin.ext; dsimp only; rw [hs]; omega
          right_inv := fun i => by
            have hi := i.isLt
            apply Fin.ext
            dsimp only
            have h3 : 3 * ((i.val + L - r) % L / 3) + (i.val + L - r) % L % 3 =
                (i.val + L - r) % L := Nat.div_add_mod _ 3
            rw [h3]
            by_cases hir : r ≤ i.val
            · have h1 : i.val + L - r = (i.val - r) + L := by omega
              have hlt_sub : i.val - r < L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
              have h2 : i.val - r + r = i.val := by omega
              rw [h2, Nat.mod_eq_of_lt hi]
            · have h1 : i.val + L - r < L := by omega
              rw [Nat.mod_eq_of_lt h1]
              have h2 : i.val + L - r + r = i.val + L := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
      rw [← Fintype.sum_equiv eR (fun kj => if K.Adj x (w (eR kj)) then (1 : ℕ) else 0)
        (fun i => if K.Adj x (w i) then (1 : ℕ) else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      calc ∑ k : Fin t, ∑ j : Fin 3, (if K.Adj x (w (eR (k, j))) then (1 : ℕ) else 0)
          ≤ ∑ _k : Fin t, (1 : ℕ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Fin.sum_univ_three]
            have h0_col : (col (w (eR (k, 0)))).val = (col x).val := by
              change (col (w ⟨(3 * k.val + 0 + r) % L, _⟩)).val = (col x).val
              rw [hcol_walk]
              have hx := (col x).isLt
              have h0 := (col (w ⟨0, hL⟩)).isLt
              dsimp only [r]
              omega
            have hnot0 : ¬ K.Adj x (w (eR (k, 0))) := fun hadj =>
              hcol_valid hadj (Fin.ext h0_col).symm
            have hadj12 : K.Adj (w (eR (k, 1))) (w (eR (k, 2))) := by
              have hstep := (hw (eR (k, 1))).1
              have hnext : (⟨((eR (k, 1)).val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = eR (k, 2) := by
                apply Fin.ext
                change ((3 * k.val + 1 + r) % L + 1) % L = (3 * k.val + 2 + r) % L
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1
                omega
              rwa [hnext] at hstep
            have hnot12 : ¬ (K.Adj x (w (eR (k, 1))) ∧ K.Adj x (w (eR (k, 2)))) :=
              fun ⟨h1, h2⟩ => triangle_not_both hfree hadj12 h1 h2
            rw [if_neg hnot0]
            by_cases h1 : K.Adj x (w (eR (k, 1)))
            · have h2 : ¬ K.Adj x (w (eR (k, 2))) := fun h2 => hnot12 ⟨h1, h2⟩
              simp [h1, h2]
            · by_cases h2 : K.Adj x (w (eR (k, 2))) <;> simp [h1, h2]
        _ = t := by simp
    have hupper : ∑ i : Fin L, ∑ x : Fin 23, (if K.Adj x (w i) then (1 : ℕ) else 0) ≤ 23 * t := by
      rw [Finset.sum_comm]
      calc ∑ x : Fin 23, ∑ i : Fin L, (if K.Adj x (w i) then (1 : ℕ) else 0)
          ≤ ∑ _x : Fin 23, t := Finset.sum_le_sum fun x _ => hrow_le x
        _ = 23 * t := by simp
    have hlower : 24 * t ≤ ∑ i : Fin L, ∑ x : Fin 23, (if K.Adj x (w i) then (1 : ℕ) else 0) := by
      have hdeg_eq : ∀ i : Fin L,
          ∑ x : Fin 23, (if K.Adj x (w i) then (1 : ℕ) else 0) = K.degree (w i) := by
        intro i
        rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [K.adj_comm]
      rw [Finset.sum_congr rfl fun i _ => hdeg_eq i]
      calc 24 * t = ∑ _i : Fin L, (8 : ℕ) := by simp [← htL]; omega
        _ ≤ ∑ i : Fin L, K.degree (w i) := Finset.sum_le_sum fun i _ => hdeg (w i)
    omega
  let h : Fin 23 → ℕ := fun v =>
    (Finset.univ.filter fun u : Fin 23 => col u = 2 ∧ Relation.TransGen DAdj u v).card
  have hh_le7 : ∀ v : Fin 23, h v ≤ 7 := fun v =>
    (Finset.card_le_card fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.1).trans hC_card
  have hh_le6 : ∀ v : Fin 23, col v = 2 → h v ≤ 6 := by
    intro v hv
    have hsub : (Finset.univ.filter fun u : Fin 23 => col u = 2 ∧ Relation.TransGen DAdj u v) ⊆
        (Finset.univ.filter fun u : Fin 23 => col u = 2).erase v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hu ⊢
      refine ⟨?_, hu.1⟩
      rintro rfl
      exact hacyc u hu.2
    have hmem : v ∈ Finset.univ.filter fun u : Fin 23 => col u = 2 := by simp [hv]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hmem
    dsimp only [h]
    omega
  have hh_mono : ∀ {u v : Fin 23}, DAdj u v → h u ≤ h v := by
    intro u v huv
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, Relation.TransGen.tail hw.2 huv⟩
  have hh_strict : ∀ {u v : Fin 23}, DAdj u v → col u = 2 → h u + 1 ≤ h v := by
    intro u v huv hu2
    have hnot : u ∉ Finset.univ.filter fun w : Fin 23 => col w = 2 ∧ Relation.TransGen DAdj w u := by
      simp [hacyc u]
    have hsub : insert u (Finset.univ.filter fun w : Fin 23 => col w = 2 ∧ Relation.TransGen DAdj w u) ⊆
        (Finset.univ.filter fun w : Fin 23 => col w = 2 ∧ Relation.TransGen DAdj w v) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨hw2, hwu⟩
      · exact ⟨hu2, Relation.TransGen.single huv⟩
      · exact ⟨hw2, Relation.TransGen.tail hwu huv⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at h1
    exact h1
  let f : Fin 23 → Fin 23 := fun v =>
    ⟨8 * (col v).val + h v, by
      have hc := (col v).isLt
      have h7 := hh_le7 v
      by_cases hv2 : col v = 2
      · have h6 := hh_le6 v hv2
        have hcv : (col v).val = 2 := by rw [hv2]; rfl
        omega
      · have hcv : (col v).val ≠ 2 := fun h0 => hv2 (Fin.ext h0)
        omega⟩
  have hD_gap : ∀ {u v : Fin 23}, DAdj u v →
      8 ≤ ((f v).val + 23 - (f u).val) % 23 ∧ ((f v).val + 23 - (f u).val) % 23 < 16 := by
    intro u v huv
    have hmono := hh_mono huv
    have hu7 := hh_le7 u
    have hv7 := hh_le7 v
    have hcu := (col u).isLt
    have hcv := (col v).isLt
    have hstep : (col v).val = ((col u).val + 1) % 3 := huv.2
    change 8 ≤ (8 * (col v).val + h v + 23 - (8 * (col u).val + h u)) % 23 ∧
      (8 * (col v).val + h v + 23 - (8 * (col u).val + h u)) % 23 < 16
    by_cases hu2 : col u = 2
    · have hstr := hh_strict huv hu2
      have hu6 := hh_le6 u hu2
      have hcu2 : (col u).val = 2 := by rw [hu2]; rfl
      omega
    · have hcu_ne : (col u).val ≠ 2 := fun h0 => hu2 (Fin.ext h0)
      by_cases hv2 : col v = 2
      · have hv6 := hh_le6 v hv2
        have hcv2 : (col v).val = 2 := by rw [hv2]; rfl
        omega
      · have hcv_ne : (col v).val ≠ 2 := fun h0 => hv2 (Fin.ext h0)
        omega
  refine ⟨f, ?_⟩
  intro i j hij
  rcases hD_cover i j hij with h1 | h2
  · exact hD_gap h1
  · exact gap_symm (f j) (f i) (hD_gap h2)
