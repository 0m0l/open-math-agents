import OMAStatements.S_mo_365706

open OMA.S_mo_365706
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_365706.main := by
  classical
  intro n m hn hm edges d e hr hc hz
  constructor
  · intro hd
    have hcount : n * d = m * e := by
      calc
        n * d = ∑ x : Fin n, ∑ y : Fin n, (edges x y).card := by simp [hr]
        _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin m, if z ∈ edges x y then 1 else 0 := by
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro y _
          exact card_eq_sum_ite (subset_univ (edges x y))
        _ = ∑ x : Fin n, ∑ z : Fin m, ∑ y : Fin n, if z ∈ edges x y then 1 else 0 := by
          apply sum_congr rfl
          intro x _
          exact sum_comm
        _ = ∑ z : Fin m, ∑ x : Fin n, ∑ y : Fin n, if z ∈ edges x y then 1 else 0 := sum_comm
        _ = m * e := by change (∑ z : Fin m, thirdDegree edges z) = _; simp [hz]
    have he : 0 < e := by
      by_contra h
      have he0 : e = 0 := by omega
      rw [he0, Nat.mul_zero] at hcount
      exact (Nat.ne_of_gt (Nat.mul_pos hn hd)) hcount
    have hmd : m ≤ n * d := by
      rw [hcount]
      calc
        m = m * 1 := by simp
        _ ≤ m * e := Nat.mul_le_mul_left _ he
    have hbig : n ^ 3 < d := by
      by_contra h
      have h' : d ≤ n ^ 3 := by omega
      have hh := Nat.mul_le_mul_left n h'
      have hpow : n * n ^ 3 = n ^ 4 := by ring
      rw [hpow] at hh
      omega
    obtain ⟨v, hv, hvn⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun x : Fin n => univ.filter (fun y => n ≤ (edges x y).card))).mp (by
          intro s
          let t : Finset (Fin n) := s.biUnion (fun x => univ.filter (fun y => n ≤ (edges x y).card))
          change s.card ≤ t.card
          by_contra h
          have hst : t.card + 1 ≤ s.card := by omega
          have hsn : s.card ≤ n := by
            simpa using card_le_card (subset_univ s)
          have htotal : (∑ y : Fin n, ∑ x ∈ s, (edges x y).card) = s.card * d := by
            rw [sum_comm]
            simp [hr]
          have hmain : (∑ y ∈ t, ∑ x ∈ s, (edges x y).card) ≤ t.card * d := by
            calc
              _ ≤ ∑ y ∈ t, d := by
                apply sum_le_sum
                intro y _
                rw [← hc y]
                exact sum_le_sum_of_subset (subset_univ s)
              _ = t.card * d := by simp
          let u : Finset (Fin n) := univ \ t
          have hun : u.card ≤ n := by
            simpa using card_le_card (subset_univ u)
          have hsmall : (∑ y ∈ u, ∑ x ∈ s, (edges x y).card) ≤ n ^ 3 := by
            calc
              _ ≤ ∑ y ∈ u, s.card * n := by
                apply sum_le_sum
                intro y hy
                have hyt : y ∉ t := (mem_sdiff.mp hy).2
                calc
                  _ ≤ ∑ x ∈ s, n := by
                    apply sum_le_sum
                    intro x hx
                    by_contra hc'
                    apply hyt
                    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
                  _ = s.card * n := by simp
              _ = u.card * (s.card * n) := by simp
              _ ≤ n * (n * n) := Nat.mul_le_mul hun (Nat.mul_le_mul_right n hsn)
              _ = n ^ 3 := by ring
          have hsplit :
              (∑ y ∈ u, ∑ x ∈ s, (edges x y).card) +
              (∑ y ∈ t, ∑ x ∈ s, (edges x y).card) =
              ∑ y : Fin n, ∑ x ∈ s, (edges x y).card :=
            sum_sdiff (subset_univ t)
          have hbound : s.card * d ≤ n ^ 3 + t.card * d := by omega
          have hmul := Nat.mul_le_mul_right d hst
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega)
    obtain ⟨w, hw, hwm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x => edges x (v x))).mp (by
          intro s
          by_cases hs : s.Nonempty
          · obtain ⟨x, hx⟩ := hs
            have hsn : s.card ≤ n := by simpa using card_le_card (subset_univ s)
            exact hsn.trans ((mem_filter.mp (hvn x)).2.trans (card_le_card (subset_biUnion_of_mem (fun x => edges x (v x)) hx)))
          · have hzero : s = ∅ := by simpa using hs
            simp [hzero])
    exact ⟨v, w, hv, hw, hwm⟩
  · rintro ⟨v, w, hv, hw, hwm⟩
    let x : Fin n := ⟨0, hn⟩
    have hpos : 0 < (edges x (v x)).card := card_pos.mpr ⟨w x, hwm x⟩
    have hle : (edges x (v x)).card ≤ ∑ y : Fin n, (edges x y).card :=
      single_le_sum (f := fun y => (edges x y).card) (fun _ _ => Nat.zero_le _) (mem_univ (v x))
    rw [hr] at hle
    omega
