import OMAStatements.S_mo_70357
import Mathlib

namespace OMA.W258

lemma nec {n m : ℕ} (A B : Finset (Fin n)) (S : Fin m → Finset (Fin n)) (r : ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ B, r ≤ ((Finset.univ.filter (fun i => x ∈ S i)) ∪
      (Finset.univ.filter (fun i => y ∈ S i))).card) :
    min A.card B.card * r ≤ ∑ i, (S i).card := by
  classical
  set f : Fin n → ℕ := fun x => (Finset.univ.filter (fun i => x ∈ S i)).card with hf
  have hsum : ∑ i, (S i).card = ∑ x, f x := by
    have e1 : ∀ i, (S i).card = ∑ x, if x ∈ S i then 1 else 0 := by
      intro i
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [e1, hf, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum]
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  rcases B.eq_empty_or_nonempty with hB | hB
  · simp [hB]
  obtain ⟨x0, hx0, hx0m⟩ := A.exists_min_image f hA
  obtain ⟨y0, hy0, hy0m⟩ := B.exists_min_image f hB
  have hab : r ≤ f x0 + f y0 := (h x0 hx0 y0 hy0).trans (Finset.card_union_le _ _)
  have hint : ∀ x ∈ A ∩ B, r ≤ f x := by
    intro x hx
    have := h x (Finset.mem_inter.mp hx).1 x (Finset.mem_inter.mp hx).2
    rwa [Finset.union_self] at this
  have s1 : (A \ B).card * f x0 ≤ ∑ x ∈ A \ B, f x := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun x hx => hx0m x (Finset.mem_sdiff.mp hx).1)
  have s2 : (B \ A).card * f y0 ≤ ∑ x ∈ B \ A, f x := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun x hx => hy0m x (Finset.mem_sdiff.mp hx).1)
  have s3 : (A ∩ B).card * r ≤ ∑ x ∈ A ∩ B, f x := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hint
  have split : ∑ x ∈ A \ B, f x + ∑ x ∈ B \ A, f x + ∑ x ∈ A ∩ B, f x ≤ ∑ x, f x := by
    have d1 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have d2 : Disjoint ((A \ B) ∪ (B \ A)) (A ∩ B) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases Finset.mem_union.mp hx with h1 | h1 <;> simp_all
    rw [← Finset.sum_union d1, ← Finset.sum_union d2]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have cA := Finset.card_sdiff_add_card_inter A B
  have cB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at cB
  set α := (A \ B).card
  set β := (B \ A).card
  set k := (A ∩ B).card
  rw [← cA, ← cB]
  rcases le_total α β with hle | hle
  · rw [min_eq_left (by omega)]
    have : α * f y0 ≤ β * f y0 := Nat.mul_le_mul_right _ hle
    nlinarith
  · rw [min_eq_right (by omega)]
    have : β * f x0 ≤ α * f x0 := Nat.mul_le_mul_right _ hle
    nlinarith

lemma build {n m s : ℕ} (C : Finset (Fin n)) (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hcs : C.card * r ≤ m * s) :
    ∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), m < I.card + r → C ⊆ I.biUnion S := by
  classical
  set c := C.card
  have hm : 0 < m := by omega
  let e : Fin c ≃ {x // x ∈ C} := C.equivFin.symm
  have hdiv : ∀ u : Fin (c * r), u.val / r < c := fun u =>
    (Nat.div_lt_iff_lt_mul (by omega)).mpr u.isLt
  refine ⟨fun i => (Finset.univ.filter (fun u : Fin (c * r) => u.val % m = i.val)).image
    (fun u => (e ⟨u.val / r, hdiv u⟩).val), ?_, ?_⟩
  · intro i
    refine (Finset.card_image_le).trans ?_
    have := Finset.card_le_card_of_injOn (fun u : Fin (c * r) => u.val / m)
      (s := Finset.univ.filter (fun u : Fin (c * r) => u.val % m = i.val)) (t := Finset.range s)
      (by
        intro u _
        simp only [Finset.coe_range, Set.mem_Iio]
        rw [Nat.div_lt_iff_lt_mul hm]
        have := u.isLt
        nlinarith)
      (by
        intro u hu v hv huv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hv
        apply Fin.ext
        simp only at huv
        rw [← Nat.div_add_mod u.val m, ← Nat.div_add_mod v.val m, huv, hu, hv])
    simpa using this
  · intro I hI x hx
    set k := (e.symm ⟨x, hx⟩).val with hk
    have hkc : k < c := (e.symm ⟨x, hx⟩).isLt
    let g : ℕ → Fin m := fun j => ⟨(k * r + j) % m, Nat.mod_lt _ hm⟩
    set R := (Finset.range r).image g
    have hR : R.card = r := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro j hj j' hj' hjj
        simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
        have h1 : (k * r + j) % m = (k * r + j') % m := congrArg Fin.val hjj
        have h2 : j % m = j' % m := Nat.ModEq.add_left_cancel' (k * r) h1
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    have hne : (I ∩ R).Nonempty := by
      apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ I)
        (Finset.subset_univ R)
      rw [Finset.card_univ, Fintype.card_fin, hR]; exact hI
    obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_inter] at hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi.2
    rw [Finset.mem_range] at hj
    rw [Finset.mem_biUnion]
    refine ⟨g j, hi.1, ?_⟩
    rw [Finset.mem_image]
    have hu : k * r + j < c * r := by nlinarith
    refine ⟨⟨k * r + j, hu⟩, by simp [g], ?_⟩
    have hq : (k * r + j) / r = k := by
      rw [mul_comm k r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
    simp only [hq]
    have : (⟨k, hkc⟩ : Fin c) = e.symm ⟨x, hx⟩ := Fin.ext rfl
    rw [this, Equiv.apply_symm_apply]

end OMA.W258

theorem OMA.solution : type_of% @OMA.S_mo_70357.main := by
  intro n m hn hm ε hε0 hε1 A B s t
  have htm : t ≤ m := by
    apply Nat.ceil_le.mpr
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have hI : ∀ I : Finset (Fin m), ε * (m : ℝ) ≤ (I.card : ℝ) ↔ t ≤ I.card := fun I =>
    Nat.ceil_le.symm
  constructor
  · rintro ⟨S, hS, hcov⟩
    refine ⟨fun ht0 => ?_, ?_⟩
    · have h0 : ε * (m : ℝ) ≤ ((∅ : Finset (Fin m)).card : ℝ) := by
        rw [hI]; simp [ht0]
      rcases hcov ∅ h0 with h | h
      · left; simpa using h
      · right; simpa using h
    · refine le_trans ?_ (le_trans (Finset.sum_le_sum (fun i _ => hS i))
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
      apply OMA.W258.nec A B S
      intro x hx y hy
      by_contra hlt
      rw [not_le] at hlt
      set U := (Finset.univ.filter (fun i => x ∈ S i)) ∪ (Finset.univ.filter (fun i => y ∈ S i))
      have hUc : (Finset.univ \ U).card = m - U.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
      have hUm : U.card ≤ m := by
        simpa using Finset.card_le_univ U
      have ht : t ≤ (Finset.univ \ U).card := by omega
      rcases hcov (Finset.univ \ U) ((hI _).mpr ht) with h | h
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (h hx)
        simp [U, hxi] at hi
      · obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp (h hy)
        simp [U, hyi] at hi
  · rintro ⟨h0, hineq⟩
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rcases h0 ht0 with h | h
      · exact ⟨fun _ => ∅, by simp, fun I _ => Or.inl (by simp [h])⟩
      · exact ⟨fun _ => ∅, by simp, fun I _ => Or.inr (by simp [h])⟩
    · rcases le_total A.card B.card with hab | hab
      · rw [min_eq_left hab] at hineq
        obtain ⟨S, hS, hc⟩ := OMA.W258.build (s := s) A (m - t + 1) (by omega) (by omega) hineq
        refine ⟨S, hS, fun I hIc => Or.inl (hc I ?_)⟩
        have := (hI I).mp hIc
        omega
      · rw [min_eq_right hab] at hineq
        obtain ⟨S, hS, hc⟩ := OMA.W258.build (s := s) B (m - t + 1) (by omega) (by omega) hineq
        refine ⟨S, hS, fun I hIc => Or.inr (hc I ?_)⟩
        have := (hI I).mp hIc
        omega

