import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1

/-! Proof of LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H2.R1.H1.R1.H1
via Walecki cyclic-shift path embeddings for K_{2k,2k} and K_{2k+1,2k+1} minus a matching. -/

open Finset SimpleGraph LinearArboricityConjecture

namespace OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H1

private lemma isLinearForest_of_pos {V : Type*} [Fintype V] (F : SimpleGraph V)
    (pos : V → ℕ) (hpos : Function.Injective pos)
    (hadj : ∀ u v, F.Adj u v → pos u + 1 = pos v ∨ pos v + 1 = pos u) :
    IsLinearForest F := by
  classical
  constructor
  · intro v c hc
    have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image c.support.toFinset pos hne
    have hm : m ∈ c.support := List.mem_toFinset.mp hmS
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := hc.rotate hm
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    have hnodup : c'.edges.Nodup := hc'.edges_nodup
    have hsub : ∀ x ∈ c'.support, pos x ≤ pos m := fun x hx =>
      hmax x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c m hm).mp hx))
    cases hc'eq : c' with
    | nil =>
      simp [hc'eq] at hlen
    | @cons _ u1 _ h1 p =>
      rw [hc'eq] at hlen hnodup
      simp only [Walk.edges_cons, List.nodup_cons] at hnodup
      have hp_pos : 0 < p.length := by simp at hlen; omega
      cases hprev : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hprev]; rfl
        rw [Walk.length_reverse] at this
        omega
      | @cons _ u2 _ h2 q =>
        have hu1_mem : u1 ∈ c'.support := by
          rw [hc'eq]
          exact List.mem_cons_of_mem _ p.start_mem_support
        have hu2_mem : u2 ∈ c'.support := by
          rw [hc'eq]
          apply List.mem_cons_of_mem
          have : u2 ∈ p.reverse.support := by
            rw [hprev]
            exact List.mem_cons_of_mem _ q.start_mem_support
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hle1 : pos u1 ≤ pos m := hsub u1 hu1_mem
        have hle2 : pos u2 ≤ pos m := hsub u2 hu2_mem
        have hne1 : pos u1 ≠ pos m := fun h => h1.ne (hpos h).symm
        have hne2 : pos u2 ≠ pos m := fun h => h2.ne (hpos h).symm
        have hp1 : pos u1 + 1 = pos m := by
          rcases hadj m u1 h1 with h | h <;> omega
        have hp2 : pos u2 + 1 = pos m := by
          rcases hadj m u2 h2 with h | h <;> omega
        have hu12 : u1 = u2 := hpos (by omega)
        have hedge_rev : s(m, u2) ∈ p.reverse.edges := by
          rw [hprev]
          exact List.mem_cons_self ..
        have hedge : s(m, u2) ∈ p.edges := by
          rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev
          exact hedge_rev
        rw [← hu12] at hedge
        exact hnodup.1 hedge
  · intro v
    have hsub : pos '' F.neighborSet v ⊆ ({pos v - 1, pos v + 1} : Set ℕ) := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hadj v w hw with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hfin : ({pos v - 1, pos v + 1} : Set ℕ).Finite :=
      Set.Finite.insert _ (Set.finite_singleton _)
    calc (F.neighborSet v).ncard
        = (pos '' F.neighborSet v).ncard := (Set.ncard_image_of_injective _ hpos).symm
      _ ≤ ({pos v - 1, pos v + 1} : Set ℕ).ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ 2 := by
        calc ({pos v - 1, pos v + 1} : Set ℕ).ncard
            ≤ ({pos v + 1} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
          _ = 2 := by simp

private lemma isLinearForest_of_matching {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hdeg : ∀ u v w, F.Adj u v → F.Adj u w → v = w) :
    IsLinearForest F := by
  classical
  constructor
  · intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup : c.edges.Nodup := hc.edges_nodup
    cases hceq : c with
    | nil => simp [hceq] at hlen
    | @cons _ u1 _ h1 p =>
      rw [hceq] at hlen hnodup
      simp only [Walk.edges_cons, List.nodup_cons] at hnodup
      have hp_pos : 0 < p.length := by simp at hlen; omega
      cases hprev : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hprev]; rfl
        rw [Walk.length_reverse] at this
        omega
      | @cons _ u2 _ h2 q =>
        have hu12 : u1 = u2 := hdeg v u1 u2 h1 h2
        have hedge_rev : s(v, u2) ∈ p.reverse.edges := by
          rw [hprev]
          exact List.mem_cons_self ..
        have hedge : s(v, u2) ∈ p.edges := by
          rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev
          exact hedge_rev
        rw [← hu12] at hedge
        exact hnodup.1 hedge
  · intro v
    by_cases hne : (F.neighborSet v).Nonempty
    · obtain ⟨w, hw⟩ := hne
      have hsub : F.neighborSet v ⊆ ({w} : Set V) := fun u hu => hdeg v u w hu hw
      calc (F.neighborSet v).ncard
          ≤ ({w} : Set V).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton w)
        _ = 1 := Set.ncard_singleton w
        _ ≤ 2 := by decide
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le 2

end OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V _ G _ k hk hcard _ hbip hreg
  obtain ⟨Aset, Bset, hb'⟩ := hbip.exists_isBipartiteWith
  have hd : 0 < 2 * k := by omega
  have hBset : Bset = Asetᶜ := by
    ext v
    constructor
    · intro hv
      exact hb'.disjoint.subset_compl_left hv
    · intro hn
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg]; exact hd)
      rcases hb'.mem_of_adj hw with h | h
      · exact (hn h.1).elim
      · exact h.1
  subst Bset
  let A : Finset V := Aset.toFinset
  let B : Finset V := (Asetᶜ : Set V).toFinset
  have hB_eq : B = Aᶜ := by
    ext v
    simp [A, B]
  have hAB_mem : ∀ v : V, v ∈ A ↔ v ∉ B := by
    intro v
    rw [hB_eq, mem_compl]
    exact not_not.symm
  have hG_bip : ∀ {u v : V}, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
    intro u v huv
    rcases hb'.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩
    · exact Or.inr ⟨Set.mem_toFinset.mpr hv, Set.mem_toFinset.mpr hu⟩
  have hb_fin : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    simpa only [A, B, Set.coe_toFinset] using hb'
  have hsum := G.isBipartiteWith_sum_degrees_eq hb_fin
  simp only [hreg, sum_const, Nat.nsmul_eq_mul] at hsum
  have hAeqB : A.card = B.card := Nat.eq_of_mul_eq_mul_right hd hsum
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [hB_eq, card_add_card_compl]
  rcases hcard with hcard0 | hcard1
  · -- Case 1: |V| = 4k, so |A| = |B| = 2k (G = K_{2k, 2k})
    let n : ℕ := 2 * k
    have : NeZero n := ⟨by omega⟩
    have hA_card : A.card = n := by omega
    have hB_card : B.card = n := by omega
    let eA : ZMod n ≃ {a // a ∈ A} :=
      Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_coe, hA_card])
    let eB : ZMod n ≃ {b // b ∈ B} :=
      Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_coe, hB_card])
    -- Define isBreak i r: (i, r) = (-j, j) for some j < k (a matching of size k)
    let isBreak : ZMod n → ZMod n → Prop := fun i r => r = -i ∧ r.val < k
    let D : Fin (k + 1) → SimpleGraph V := fun j =>
      if hj : j.val < k then
        { Adj := fun u v => G.Adj u v ∧
            ((∃ (hu : u ∈ A) (hv : v ∈ B),
                let i := eA.symm ⟨u, hu⟩
                let r := eB.symm ⟨v, hv⟩
                (r - i).val / 2 = j.val ∧ ¬ isBreak i r) ∨
             (∃ (hv : v ∈ A) (hu : u ∈ B),
                let i := eA.symm ⟨v, hv⟩
                let r := eB.symm ⟨u, hu⟩
                (r - i).val / 2 = j.val ∧ ¬ isBreak i r))
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
      else
        { Adj := fun u v => G.Adj u v ∧
            ((∃ (hu : u ∈ A) (hv : v ∈ B), isBreak (eA.symm ⟨u, hu⟩) (eB.symm ⟨v, hv⟩)) ∨
             (∃ (hv : v ∈ A) (hu : u ∈ B), isBreak (eA.symm ⟨v, hv⟩) (eB.symm ⟨u, hu⟩)))
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    refine ⟨D, ?_, ?_⟩
    · intro j
      by_cases hj : j.val < k
      · simp only [D, dif_pos hj]
        refine ⟨?_, fun _ _ h => h.1⟩
        let pos : V → ℕ := fun u =>
          if hu : u ∈ A then
            2 * (eA.symm ⟨u, hu⟩ + (j.val : ZMod n)).val
          else
            2 * (eB.symm ⟨u, (by rw [hB_eq, mem_compl]; exact hu)⟩ - (j.val : ZMod n) - 1).val + 1
        have hpos_inj : Function.Injective pos := by
          intro u v huv
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · simp only [pos, dif_pos hu, dif_pos hv] at huv
            have hval : (eA.symm ⟨u, hu⟩ + (j.val : ZMod n)).val =
                (eA.symm ⟨v, hv⟩ + (j.val : ZMod n)).val := by omega
            have hzm := ZMod.val_injective n hval
            exact congrArg Subtype.val (eA.symm.injective (add_right_cancel hzm))
          · simp only [pos, dif_pos hu, dif_neg hv] at huv; omega
          · simp only [pos, dif_neg hu, dif_pos hv] at huv; omega
          · simp only [pos, dif_neg hu, dif_neg hv] at huv
            have huB : u ∈ B := (by rw [hB_eq, mem_compl]; exact hu)
            have hvB : v ∈ B := (by rw [hB_eq, mem_compl]; exact hv)
            have hval : (eB.symm ⟨u, huB⟩ - (j.val : ZMod n) - 1).val =
                (eB.symm ⟨v, hvB⟩ - (j.val : ZMod n) - 1).val := by omega
            have hzm := ZMod.val_injective n hval
            have heq : eB.symm ⟨u, huB⟩ = eB.symm ⟨v, hvB⟩ :=
              sub_left_inj.mp (sub_left_inj.mp hzm)
            exact congrArg Subtype.val (eB.symm.injective heq)
        have hstep : ∀ u v, (hu : u ∈ A) → (hv : v ∈ B) →
            (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val / 2 = j.val →
            ¬ isBreak (eA.symm ⟨u, hu⟩) (eB.symm ⟨v, hv⟩) →
            pos u + 1 = pos v ∨ pos v + 1 = pos u := by
          intro u v hu hv hdiv hnb
          have hvA : v ∉ A := fun h => (hAB_mem v).mp h hv
          simp only [pos, dif_pos hu, dif_neg hvA]
          set i := eA.symm ⟨u, hu⟩
          set r := eB.symm ⟨v, hv⟩
          have hri_lt : (r - i).val < n := ZMod.val_lt (r - i)
          have hri_cases : (r - i).val = 2 * j.val ∨ (r - i).val = 2 * j.val + 1 := by omega
          set t := (i + (j.val : ZMod n)).val
          have ht_lt : t < n := ZMod.val_lt _
          have ht_cast : (t : ZMod n) = i + (j.val : ZMod n) := ZMod.natCast_zmod_val _
          rcases hri_cases with heven | hodd
          · right
            have hri_z : r - i = ((2 * j.val : ℕ) : ZMod n) := by
              rw [← heven, ZMod.natCast_zmod_val]
            have hr_eq : r = i + (j.val : ZMod n) + (j.val : ZMod n) := by
              have : ((2 * j.val : ℕ) : ZMod n) = (j.val : ZMod n) + (j.val : ZMod n) := by
                push_cast; ring
              rw [this] at hri_z
              calc r = (r - i) + i := by ring
                _ = (j.val : ZMod n) + (j.val : ZMod n) + i := by rw [hri_z]
                _ = i + (j.val : ZMod n) + (j.val : ZMod n) := by ring
            have ht_ne : t ≠ 0 := by
              intro ht0
              have hij0 : i + (j.val : ZMod n) = 0 := by rw [← ht_cast, ht0]; simp
              have hr_j : r = (j.val : ZMod n) := by
                calc r = (i + (j.val : ZMod n)) + (j.val : ZMod n) := hr_eq
                  _ = 0 + (j.val : ZMod n) := by rw [hij0]
                  _ = (j.val : ZMod n) := zero_add _
              have hr_neg : r = -i := by
                rw [hr_j]
                exact eq_neg_of_add_eq_zero_right hij0
              have hr_val : r.val = j.val := by
                rw [hr_j, ZMod.val_natCast_of_lt (by omega : j.val < n)]
              exact hnb ⟨hr_neg, by omega⟩
            have hsub_eq : r - (j.val : ZMod n) - 1 = ((t - 1 : ℕ) : ZMod n) := by
              have : r - (j.val : ZMod n) - 1 = (t : ZMod n) - 1 := by
                rw [hr_eq, ht_cast]; ring
              rw [this, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
            rw [hsub_eq, ZMod.val_natCast_of_lt (by omega : t - 1 < n)]
            omega
          · left
            have hri_z : r - i = ((2 * j.val + 1 : ℕ) : ZMod n) := by
              rw [← hodd, ZMod.natCast_zmod_val]
            have hsub_eq : r - (j.val : ZMod n) - 1 = i + (j.val : ZMod n) := by
              have : ((2 * j.val + 1 : ℕ) : ZMod n) = (j.val : ZMod n) + (j.val : ZMod n) + 1 := by
                push_cast; ring
              rw [this] at hri_z
              calc r - (j.val : ZMod n) - 1 = (r - i) + i - (j.val : ZMod n) - 1 := by ring
                _ = (j.val : ZMod n) + (j.val : ZMod n) + 1 + i - (j.val : ZMod n) - 1 := by rw [hri_z]
                _ = i + (j.val : ZMod n) := by ring
            rw [hsub_eq]
        exact OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H1.isLinearForest_of_pos
          _ pos hpos_inj fun u v ⟨_, hor⟩ => by
            rcases hor with ⟨hu, hv, hdiv, hnb⟩ | ⟨hv, hu, hdiv, hnb⟩
            · exact hstep u v hu hv hdiv hnb
            · exact (hstep v u hv hu hdiv hnb).symm
      · simp only [D, dif_neg hj]
        refine ⟨?_, fun _ _ h => h.1⟩
        apply OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H1.isLinearForest_of_matching
        intro u v w ⟨_, hor1⟩ ⟨_, hor2⟩
        rcases hor1 with ⟨hu, hv, hb1⟩ | ⟨hv, hu, hb1⟩ <;>
        rcases hor2 with ⟨hu', hw, hb2⟩ | ⟨hw, hu', hb2⟩
        · have : eB.symm ⟨v, hv⟩ = eB.symm ⟨w, hw⟩ := by rw [hb1.1, hb2.1]
          exact congrArg Subtype.val (eB.symm.injective this)
        · exact ((hAB_mem u).mp hu hu').elim
        · exact ((hAB_mem u).mp hu' hu).elim
        · have : eA.symm ⟨v, hv⟩ = eA.symm ⟨w, hw⟩ := by
            have h1 : -eA.symm ⟨v, hv⟩ = eB.symm ⟨u, hu⟩ := hb1.1.symm
            have h2 : -eA.symm ⟨w, hw⟩ = eB.symm ⟨u, hu⟩ := hb2.1.symm
            exact neg_injective (h1.trans h2.symm)
          exact congrArg Subtype.val (eA.symm.injective this)
    · intro u v
      constructor
      · intro huv
        rcases hG_bip huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · by_cases hbr : isBreak (eA.symm ⟨u, hu⟩) (eB.symm ⟨v, hv⟩)
          · refine ⟨⟨k, by omega⟩, ?_, ?_⟩
            · simp only [D, dif_neg (by omega : ¬ k < k)]
              exact ⟨huv, Or.inl ⟨hu, hv, hbr⟩⟩
            · intro j hjD
              ext
              by_cases hj : j.val < k
              · simp only [D, dif_pos hj] at hjD
                rcases hjD.2 with ⟨_, _, _, hnb⟩ | ⟨hvA, _, _, _⟩
                · exact (hnb hbr).elim
                · exact ((hAB_mem v).mp hvA hv).elim
              · have := j.isLt; simp only [Fin.val_mk]; omega
          · set d := (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val
            have hd_lt : d < 2 * k := ZMod.val_lt _
            refine ⟨⟨d / 2, by omega⟩, ?_, ?_⟩
            · simp only [D, dif_pos (by omega : d / 2 < k)]
              exact ⟨huv, Or.inl ⟨hu, hv, rfl, hbr⟩⟩
            · intro j hjD
              ext
              by_cases hj : j.val < k
              · simp only [D, dif_pos hj] at hjD
                rcases hjD.2 with ⟨_, _, hdiv, _⟩ | ⟨hvA, _, _, _⟩
                · exact hdiv.symm
                · exact ((hAB_mem v).mp hvA hv).elim
              · simp only [D, dif_neg hj] at hjD
                rcases hjD.2 with ⟨_, _, hbr'⟩ | ⟨hvA, _, _⟩
                · exact (hbr hbr').elim
                · exact ((hAB_mem v).mp hvA hv).elim
        · by_cases hbr : isBreak (eA.symm ⟨v, hv⟩) (eB.symm ⟨u, hu⟩)
          · refine ⟨⟨k, by omega⟩, ?_, ?_⟩
            · simp only [D, dif_neg (by omega : ¬ k < k)]
              exact ⟨huv, Or.inr ⟨hv, hu, hbr⟩⟩
            · intro j hjD
              ext
              by_cases hj : j.val < k
              · simp only [D, dif_pos hj] at hjD
                rcases hjD.2 with ⟨huA, _, _, _⟩ | ⟨_, _, _, hnb⟩
                · exact ((hAB_mem u).mp huA hu).elim
                · exact (hnb hbr).elim
              · have := j.isLt; simp only [Fin.val_mk]; omega
          · set d := (eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩).val
            have hd_lt : d < 2 * k := ZMod.val_lt _
            refine ⟨⟨d / 2, by omega⟩, ?_, ?_⟩
            · simp only [D, dif_pos (by omega : d / 2 < k)]
              exact ⟨huv, Or.inr ⟨hv, hu, rfl, hbr⟩⟩
            · intro j hjD
              ext
              by_cases hj : j.val < k
              · simp only [D, dif_pos hj] at hjD
                rcases hjD.2 with ⟨huA, _, _, _⟩ | ⟨_, _, hdiv, _⟩
                · exact ((hAB_mem u).mp huA hu).elim
                · exact hdiv.symm
              · simp only [D, dif_neg hj] at hjD
                rcases hjD.2 with ⟨huA, _, _⟩ | ⟨_, _, hbr'⟩
                · exact ((hAB_mem u).mp huA hu).elim
                · exact (hbr hbr').elim
      · rintro ⟨j, hjD, _⟩
        by_cases hj : j.val < k
        · simp only [D, dif_pos hj] at hjD; exact hjD.1
        · simp only [D, dif_neg hj] at hjD; exact hjD.1
  · -- Case 2: |V| = 4k + 2, so |A| = |B| = 2k + 1 (G = K_{2k+1, 2k+1} minus a perfect matching)
    let n : ℕ := 2 * k + 1
    have : NeZero n := ⟨by omega⟩
    have hA_card : A.card = n := by omega
    have hB_card : B.card = n := by omega
    let nhA : V → Finset V := fun a => B.filter (fun b => ¬ G.Adj a b)
    let nhB : V → Finset V := fun b => A.filter (fun a => ¬ G.Adj a b)
    have hnhA_card : ∀ a ∈ A, (nhA a).card = 1 := by
      intro a ha
      have hsub : G.neighborFinset a ⊆ B := by
        intro b hb
        rw [mem_neighborFinset] at hb
        rcases hG_bip hb with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact ((hAB_mem a).mp ha h).elim
      have hdisj : Disjoint (G.neighborFinset a) (nhA a) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        rw [mem_neighborFinset] at hb1
        simp only [nhA, mem_filter] at hb2
        exact hb2.2 hb1
      have hunion : G.neighborFinset a ∪ nhA a = B := by
        ext b
        simp only [mem_union, mem_neighborFinset, nhA, mem_filter]
        constructor
        · rintro (h | ⟨hb, _⟩)
          · exact hsub ((G.mem_neighborFinset a b).mpr h)
          · exact hb
        · intro hb
          by_cases h : G.Adj a b
          · exact Or.inl h
          · exact Or.inr ⟨hb, h⟩
      have hcard_u := card_union_of_disjoint hdisj
      rw [hunion, hB_card, G.card_neighborFinset_eq_degree, hreg a] at hcard_u
      omega
    have hnhB_card : ∀ b ∈ B, (nhB b).card = 1 := by
      intro b hb
      have hsub : G.neighborFinset b ⊆ A := by
        intro a ha
        rw [mem_neighborFinset] at ha
        rcases hG_bip ha with ⟨h, _⟩ | ⟨h, _⟩
        · exact ((hAB_mem b).mp h hb).elim
        · exact h
      have hdisj : Disjoint (G.neighborFinset b) (nhB b) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rw [mem_neighborFinset] at ha1
        simp only [nhB, mem_filter] at ha2
        exact ha2.2 ha1.symm
      have hunion : G.neighborFinset b ∪ nhB b = A := by
        ext a
        simp only [mem_union, mem_neighborFinset, nhB, mem_filter]
        constructor
        · rintro (h | ⟨ha, _⟩)
          · exact hsub ((G.mem_neighborFinset b a).mpr h)
          · exact ha
        · intro ha
          by_cases h : G.Adj a b
          · exact Or.inl h.symm
          · exact Or.inr ⟨ha, h⟩
      have hcard_u := card_union_of_disjoint hdisj
      rw [hunion, hA_card, G.card_neighborFinset_eq_degree, hreg b] at hcard_u
      omega
    -- Unique non-neighbor bijection fB : A ≃ B
    have hexA : ∀ a : {a // a ∈ A}, ∃ b : {b // b ∈ B}, ¬ G.Adj a.1 b.1 := fun a => by
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [hnhA_card a.1 a.2]; omega)
      simp only [nhA, mem_filter] at hb
      exact ⟨⟨b, hb.1⟩, hb.2⟩
    let fB_fun : {a // a ∈ A} → {b // b ∈ B} := fun a => (hexA a).choose
    have hfB_not_adj : ∀ a : {a // a ∈ A}, ¬ G.Adj a.1 (fB_fun a).1 := fun a => (hexA a).choose_spec
    have hfB_inj : Function.Injective fB_fun := by
      intro a1 a2 h
      have hmem1 : a1.1 ∈ nhB (fB_fun a1).1 := mem_filter.mpr ⟨a1.2, hfB_not_adj a1⟩
      have hmem2 : a2.1 ∈ nhB (fB_fun a1).1 := by
        rw [h]; exact mem_filter.mpr ⟨a2.2, hfB_not_adj a2⟩
      obtain ⟨x, hx⟩ := card_eq_one.mp (hnhB_card (fB_fun a1).1 (fB_fun a1).2)
      rw [hx, mem_singleton] at hmem1 hmem2
      exact Subtype.ext (hmem1.trans hmem2.symm)
    have hfB_bij : Function.Bijective fB_fun :=
      (Fintype.bijective_iff_injective_and_card fB_fun).mpr
        ⟨hfB_inj, by simp [Fintype.card_coe, hA_card, hB_card]⟩
    let fB : {a // a ∈ A} ≃ {b // b ∈ B} := Equiv.ofBijective fB_fun hfB_bij
    let eA : ZMod n ≃ {a // a ∈ A} :=
      Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_coe, hA_card])
    let eB : ZMod n ≃ {b // b ∈ B} := (Equiv.neg (ZMod n)).trans (eA.trans fB)
    have heAB_not_adj : ∀ i : ZMod n, ¬ G.Adj (eA i).1 (eB (-i)).1 := by
      intro i
      have : eB (-i) = fB (eA i) := by simp [eB]
      rw [this]
      exact hfB_not_adj (eA i)
    let D : Fin (k + 1) → SimpleGraph V := fun j =>
      { Adj := fun u v => G.Adj u v ∧
          ((∃ (hu : u ∈ A) (hv : v ∈ B),
              (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val / 2 = j.val) ∨
           (∃ (hv : v ∈ A) (hu : u ∈ B),
              (eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩).val / 2 = j.val))
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    refine ⟨D, ?_, ?_⟩
    · intro j
      refine ⟨?_, fun _ _ h => h.1⟩
      by_cases hj : j.val < k
      · let pos : V → ℕ := fun u =>
          if hu : u ∈ A then
            2 * (eA.symm ⟨u, hu⟩ + (j.val : ZMod n)).val
          else
            2 * (eB.symm ⟨u, (by rw [hB_eq, mem_compl]; exact hu)⟩ - (j.val : ZMod n) - 1).val + 1
        have hpos_inj : Function.Injective pos := by
          intro u v huv
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · simp only [pos, dif_pos hu, dif_pos hv] at huv
            have hval : (eA.symm ⟨u, hu⟩ + (j.val : ZMod n)).val =
                (eA.symm ⟨v, hv⟩ + (j.val : ZMod n)).val := by omega
            have hzm := ZMod.val_injective n hval
            exact congrArg Subtype.val (eA.symm.injective (add_right_cancel hzm))
          · simp only [pos, dif_pos hu, dif_neg hv] at huv; omega
          · simp only [pos, dif_neg hu, dif_pos hv] at huv; omega
          · simp only [pos, dif_neg hu, dif_neg hv] at huv
            have huB : u ∈ B := (by rw [hB_eq, mem_compl]; exact hu)
            have hvB : v ∈ B := (by rw [hB_eq, mem_compl]; exact hv)
            have hval : (eB.symm ⟨u, huB⟩ - (j.val : ZMod n) - 1).val =
                (eB.symm ⟨v, hvB⟩ - (j.val : ZMod n) - 1).val := by omega
            have hzm := ZMod.val_injective n hval
            have heq : eB.symm ⟨u, huB⟩ = eB.symm ⟨v, hvB⟩ :=
              sub_left_inj.mp (sub_left_inj.mp hzm)
            exact congrArg Subtype.val (eB.symm.injective heq)
        have hstep : ∀ u v, G.Adj u v → (hu : u ∈ A) → (hv : v ∈ B) →
            (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val / 2 = j.val →
            pos u + 1 = pos v ∨ pos v + 1 = pos u := by
          intro u v huv hu hv hdiv
          have hvA : v ∉ A := fun h => (hAB_mem v).mp h hv
          simp only [pos, dif_pos hu, dif_neg hvA]
          set i := eA.symm ⟨u, hu⟩
          set r := eB.symm ⟨v, hv⟩
          have hri_lt : (r - i).val < n := ZMod.val_lt (r - i)
          have hri_cases : (r - i).val = 2 * j.val ∨ (r - i).val = 2 * j.val + 1 := by omega
          set t := (i + (j.val : ZMod n)).val
          have ht_lt : t < n := ZMod.val_lt _
          have ht_cast : (t : ZMod n) = i + (j.val : ZMod n) := ZMod.natCast_zmod_val _
          rcases hri_cases with heven | hodd
          · right
            have hri_z : r - i = ((2 * j.val : ℕ) : ZMod n) := by
              rw [← heven, ZMod.natCast_zmod_val]
            have hr_eq : r = i + (j.val : ZMod n) + (j.val : ZMod n) := by
              have : ((2 * j.val : ℕ) : ZMod n) = (j.val : ZMod n) + (j.val : ZMod n) := by
                push_cast; ring
              rw [this] at hri_z
              calc r = (r - i) + i := by ring
                _ = (j.val : ZMod n) + (j.val : ZMod n) + i := by rw [hri_z]
                _ = i + (j.val : ZMod n) + (j.val : ZMod n) := by ring
            have ht_ne : t ≠ 0 := by
              intro ht0
              have hij0 : i + (j.val : ZMod n) = 0 := by rw [← ht_cast, ht0]; simp
              have hri_neg : r = -i := by
                calc r = (i + (j.val : ZMod n)) + (j.val : ZMod n) := hr_eq
                  _ = 0 + (j.val : ZMod n) := by rw [hij0]
                  _ = -i := by
                    have := eq_neg_of_add_eq_zero_right hij0
                    simpa using this
              have hu_eq : (eA i).1 = u := congrArg Subtype.val (eA.apply_symm_apply ⟨u, hu⟩)
              have hv_eq : (eB (-i)).1 = v := by
                rw [← hri_neg]
                exact congrArg Subtype.val (eB.apply_symm_apply ⟨v, hv⟩)
              exact heAB_not_adj i (by rw [hu_eq, hv_eq]; exact huv)
            have hsub_eq : r - (j.val : ZMod n) - 1 = ((t - 1 : ℕ) : ZMod n) := by
              have : r - (j.val : ZMod n) - 1 = (t : ZMod n) - 1 := by
                rw [hr_eq, ht_cast]; ring
              rw [this, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
            rw [hsub_eq, ZMod.val_natCast_of_lt (by omega : t - 1 < n)]
            omega
          · left
            have hri_z : r - i = ((2 * j.val + 1 : ℕ) : ZMod n) := by
              rw [← hodd, ZMod.natCast_zmod_val]
            have hsub_eq : r - (j.val : ZMod n) - 1 = i + (j.val : ZMod n) := by
              have : ((2 * j.val + 1 : ℕ) : ZMod n) = (j.val : ZMod n) + (j.val : ZMod n) + 1 := by
                push_cast; ring
              rw [this] at hri_z
              calc r - (j.val : ZMod n) - 1 = (r - i) + i - (j.val : ZMod n) - 1 := by ring
                _ = (j.val : ZMod n) + (j.val : ZMod n) + 1 + i - (j.val : ZMod n) - 1 := by rw [hri_z]
                _ = i + (j.val : ZMod n) := by ring
            rw [hsub_eq]
        exact OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H1.isLinearForest_of_pos
          (D j) pos hpos_inj fun u v ⟨huv, hor⟩ => by
            rcases hor with ⟨hu, hv, hdiv⟩ | ⟨hv, hu, hdiv⟩
            · exact hstep u v huv hu hv hdiv
            · exact (hstep v u huv.symm hv hu hdiv).symm
      · -- j.val = k: only difference 2*k is possible (a single matching!)
        apply OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H1.isLinearForest_of_matching
        intro u v w ⟨_, hor1⟩ ⟨_, hor2⟩
        rcases hor1 with ⟨hu, hv, hd1⟩ | ⟨hv, hu, hd1⟩ <;>
        rcases hor2 with ⟨hu', hw, hd2⟩ | ⟨hw, hu', hd2⟩
        · have h1 : (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val < n := ZMod.val_lt _
          have h2 : (eB.symm ⟨w, hw⟩ - eA.symm ⟨u, hu⟩).val < n := ZMod.val_lt _
          have heq : eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩ = eB.symm ⟨w, hw⟩ - eA.symm ⟨u, hu⟩ :=
            ZMod.val_injective n (by omega)
          exact congrArg Subtype.val (eB.symm.injective (sub_left_inj.mp heq))
        · exact ((hAB_mem u).mp hu hu').elim
        · exact ((hAB_mem u).mp hu' hu).elim
        · have h1 : (eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩).val < n := ZMod.val_lt _
          have h2 : (eB.symm ⟨u, hu⟩ - eA.symm ⟨w, hw⟩).val < n := ZMod.val_lt _
          have heq : eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩ = eB.symm ⟨u, hu⟩ - eA.symm ⟨w, hw⟩ :=
            ZMod.val_injective n (by omega)
          exact congrArg Subtype.val (eA.symm.injective (sub_right_inj.mp heq))
    · intro u v
      constructor
      · intro huv
        rcases hG_bip huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · set d := (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val
          have hd_lt : d < 2 * k + 1 := ZMod.val_lt _
          refine ⟨⟨d / 2, by omega⟩, ⟨huv, Or.inl ⟨hu, hv, rfl⟩⟩, ?_⟩
          intro j ⟨_, hor⟩
          ext
          rcases hor with ⟨_, _, hdiv⟩ | ⟨hvA, _, _⟩
          · exact hdiv.symm
          · exact ((hAB_mem v).mp hvA hv).elim
        · set d := (eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩).val
          have hd_lt : d < 2 * k + 1 := ZMod.val_lt _
          refine ⟨⟨d / 2, by omega⟩, ⟨huv, Or.inr ⟨hv, hu, rfl⟩⟩, ?_⟩
          intro j ⟨_, hor⟩
          ext
          rcases hor with ⟨huA, _, _⟩ | ⟨_, _, hdiv⟩
          · exact ((hAB_mem u).mp huA hu).elim
          · exact hdiv.symm
      · rintro ⟨j, ⟨huv, _⟩, _⟩
        exact huv
