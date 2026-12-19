import OMAStatements.S_mo_437015

open OMA.S_mo_437015 Set

namespace OMA.P_mo_437015

lemma centre_eq {d s : ℕ} (e : Fin s → Character d) (P : AddSubmonoid (Character d))
    (hP : P = AddSubmonoid.closure (range e)) (w : Weight d) (hw : w ∈ cone P) :
    ∀ a, a ∈ centre P w ↔ ∃ i, 0 < w (e i) ∧ ∃ p ∈ P, a = e i + p := by
  have he (i : Fin s) : e i ∈ P := by
    rw [hP]
    exact AddSubmonoid.subset_closure ⟨i, rfl⟩
  intro a
  constructor
  · rintro ⟨ha, hwa⟩
    have ha' : a ∈ AddSubmonoid.closure (range e) := hP ▸ ha
    revert hwa
    refine AddSubmonoid.closure_induction
      (motive := fun x _ => 0 < w x → ∃ i, 0 < w (e i) ∧ ∃ p ∈ P, x = e i + p)
      ?_ ?_ ?_ ha'
    · rintro x ⟨i, rfl⟩ hi
      exact ⟨i, hi, 0, P.zero_mem, by simp⟩
    · simp
    · intro x y hx hy ihx ihy hxy
      have hx' : x ∈ P := hP.symm ▸ hx
      have hy' : y ∈ P := hP.symm ▸ hy
      rw [map_add] at hxy
      by_cases hxw : 0 < w x
      · obtain ⟨i, hi, p, hp, rfl⟩ := ihx hxw
        exact ⟨i, hi, p + y, P.add_mem hp hy', by abel⟩
      · have hyw : 0 < w y := by linarith
        obtain ⟨i, hi, p, hp, rfl⟩ := ihy hyw
        exact ⟨i, hi, x + p, P.add_mem hx' hp, by abel⟩
  · rintro ⟨i, hi, p, hp, rfl⟩
    refine ⟨P.add_mem (he i) hp, ?_⟩
    have hpw := hw p hp
    rw [map_add]
    linarith

lemma chart_eq {d s : ℕ} (e : Fin s → Character d) (P : AddSubmonoid (Character d))
    (hP : P = AddSubmonoid.closure (range e)) (w : Weight d) (hw : w ∈ cone P)
    (i : Fin s) (hi : 0 < w (e i)) :
    chartCone P w (e i) = {v ∈ cone P | ∀ j, 0 < w (e j) → v (e i) ≤ v (e j)} := by
  have he (j : Fin s) : e j ∈ P := by
    rw [hP]
    exact AddSubmonoid.subset_closure ⟨j, rfl⟩
  ext v
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro p hp
      apply hv
      refine ⟨0, ?_⟩
      simp only [zero_nsmul, add_zero, Nat.cast_zero]
      exact AddSubmonoid.subset_closure (Or.inl ⟨p, hp, rfl⟩)
    · intro j hj
      have hd : e j - e i ∈ chart P w (e i) := by
        refine ⟨1, ?_⟩
        simp only [one_nsmul, sub_add_cancel, Nat.cast_one]
        exact AddSubmonoid.subset_closure (Or.inr ⟨e j, ⟨he j, hj⟩, rfl⟩)
      have h := hv _ hd
      rw [map_sub] at h
      linarith
  · rintro ⟨hv, hmin⟩ m ⟨n, hn⟩
    have hC (p : Character d) (hp : p ∈ centre P w) : v (e i) ≤ v p := by
      obtain ⟨j, hj, q, hq, rfl⟩ := (centre_eq e P hP w hw p).mp hp
      have hh := hmin j hj
      have hqv := hv q hq
      rw [map_add]
      linarith
    have hR (x : Character d × ℤ) (hx : x ∈ rees P w) :
        (x.2 : ℝ) * v (e i) ≤ v x.1 := by
      unfold rees at hx
      refine AddSubmonoid.closure_induction
        (motive := fun y _ => (y.2 : ℝ) * v (e i) ≤ v y.1)
        ?_ ?_ ?_ hx
      · intro y hy
        rcases hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · simpa using hv p hp
        · simpa using hC p hp
      · simp
      · intro a b ha hb hA hB
        change ((a.2 + b.2 : ℤ) : ℝ) * v (e i) ≤ v (a.1 + b.1)
        push_cast
        rw [map_add, add_mul]
        exact add_le_add hA hB
    have h := hR _ hn
    change ((n : ℤ) : ℝ) * v (e i) ≤ v (m + n • e i) at h
    push_cast at h
    rw [map_add, map_nsmul] at h
    simp only [nsmul_eq_mul] at h
    linarith

end OMA.P_mo_437015

open OMA.P_mo_437015

theorem OMA.solution : type_of% @OMA.S_mo_437015.main := by
  intro d s e P hP _ w hw hex
  classical
  refine ⟨centre_eq e P hP w hw, chart_eq e P hP w hw, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      let t := Finset.univ.filter (fun i => 0 < w (e i))
      have ht : t.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simp [t, hi]⟩
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t (fun j => v (e j)) ht
      have hi' : 0 < w (e i) := (Finset.mem_filter.mp hi).2
      apply mem_iUnion.mpr
      refine ⟨i, mem_iUnion.mpr ⟨hi', ?_⟩⟩
      rw [chart_eq e P hP w hw i hi']
      exact ⟨hv, fun j hj => hmin j (by simp [t, hj])⟩
    · intro hv
      obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      obtain ⟨hi', hv'⟩ := mem_iUnion.mp hi
      rw [chart_eq e P hP w hw i hi'] at hv'
      exact hv'.1
  · intro i j hi hj
    rw [chart_eq e P hP w hw i hi, chart_eq e P hP w hw j hj]
    ext v
    constructor
    · rintro ⟨hvi, hvj⟩
      refine ⟨hvi, ?_⟩
      change v (e j - e i) = 0
      rw [map_sub]
      have h1 := hvi.2 j hj
      have h2 := hvj.2 i hi
      linarith
    · rintro ⟨hvi, hvd⟩
      change v (e j - e i) = 0 at hvd
      rw [map_sub] at hvd
      refine ⟨hvi, hvi.1, ?_⟩
      intro k hk
      have hh := hvi.2 k hk
      linarith
