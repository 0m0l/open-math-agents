import OMAStatements.S_mo_176798
import Mathlib

-- Problem: mo-176798
-- Upstream: https://mathoverflow.net/questions/176798
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_176798

private def shift (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨Nat.succ, Nat.succ_injective⟩

private lemma mem_shift {s : Finset ℕ} {i : ℕ} :
    i ∈ shift s ↔ ∃ j ∈ s, j + 1 = i := by
  simp [shift, Finset.mem_map, Nat.succ_eq_add_one]

private lemma zero_not_mem_shift (s : Finset ℕ) : 0 ∉ shift s := by
  intro h
  obtain ⟨j, _, hj⟩ := mem_shift.mp h
  omega

private def value {R : Type*} [Ring R] (x : R) (s : Finset ℕ) : R :=
  ∑ i ∈ s, x ^ i

private lemma value_shift {R : Type*} [Ring R] (x : R) (s : Finset ℕ) :
    value x (shift s) = value x s * x := by
  simp [value, shift, Finset.sum_map, pow_succ, Finset.sum_mul]

private lemma value_insert_zero {R : Type*} [Ring R] (x : R) (s : Finset ℕ) :
    value x (insert 0 (shift s)) = 1 + value x s * x := by
  rw [value, Finset.sum_insert (zero_not_mem_shift s), pow_zero]
  change 1 + value x (shift s) = _
  rw [value_shift]

private lemma split_digits (s : Finset ℕ) :
    ∃ t : Finset ℕ, shift t = s.erase 0 ∧ ∀ j ∈ t, j + 1 ∈ s := by
  refine ⟨(s.erase 0).image Nat.pred, ?_, ?_⟩
  · ext i
    rw [mem_shift]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hk0 := (Finset.mem_erase.mp hk).1
      change k.pred.succ ∈ s.erase 0
      rwa [Nat.succ_pred_eq_of_ne_zero hk0]
    · intro hi
      have hi0 := (Finset.mem_erase.mp hi).1
      exact ⟨i.pred, Finset.mem_image_of_mem _ hi, Nat.succ_pred_eq_of_ne_zero hi0⟩
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    change k.pred.succ ∈ s
    rw [Nat.succ_pred_eq_of_ne_zero (Finset.mem_erase.mp hk).1]
    exact (Finset.mem_erase.mp hk).2

private lemma negabinary_injective : Function.Injective (value (-2 : ℤ)) := by
  have bounded (n : ℕ) (s t : Finset ℕ)
      (hs : ∀ i ∈ s, i < n) (ht : ∀ i ∈ t, i < n)
      (h : value (-2 : ℤ) s = value (-2 : ℤ) t) : s = t := by
    induction n generalizing s t with
    | zero =>
      have hs' : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hs)
      have ht' : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using ht)
      exact hs'.trans ht'.symm
    | succ n ih =>
      obtain ⟨s', hss, hs'⟩ := split_digits s
      obtain ⟨t', htt, ht'⟩ := split_digits t
      have hbs : ∀ i ∈ s', i < n := fun i hi => by
        have := hs (i + 1) (hs' i hi)
        omega
      have hbt : ∀ i ∈ t', i < n := fun i hi => by
        have := ht (i + 1) (ht' i hi)
        omega
      by_cases h0s : 0 ∈ s
      · have es : s = insert 0 (shift s') := by rw [hss, Finset.insert_erase h0s]
        rw [es, value_insert_zero] at h
        by_cases h0t : 0 ∈ t
        · have et : t = insert 0 (shift t') := by rw [htt, Finset.insert_erase h0t]
          rw [et, value_insert_zero] at h
          rw [es, et, ih s' t' hbs hbt (by omega)]
        · have et : t = shift t' := by rw [htt, Finset.erase_eq_of_notMem h0t]
          rw [et, value_shift] at h
          omega
      · have es : s = shift s' := by rw [hss, Finset.erase_eq_of_notMem h0s]
        rw [es, value_shift] at h
        by_cases h0t : 0 ∈ t
        · have et : t = insert 0 (shift t') := by rw [htt, Finset.insert_erase h0t]
          rw [et, value_insert_zero] at h
          omega
        · have et : t = shift t' := by rw [htt, Finset.erase_eq_of_notMem h0t]
          rw [et, value_shift] at h
          rw [es, et, ih s' t' hbs hbt (by omega)]
  intro s t h
  let n := (s ∪ t).sup id + 1
  apply bounded n s t _ _ h
  · intro i hi
    have := Finset.le_sup (f := id) (Finset.mem_union_left t hi)
    exact Nat.lt_succ_of_le this
  · intro i hi
    have := Finset.le_sup (f := id) (Finset.mem_union_right s hi)
    exact Nat.lt_succ_of_le this

private lemma negabinary_surjective : Function.Surjective (value (-2 : ℤ)) := by
  intro z
  induction z using (measure Int.natAbs).wf.induction with
  | h z ih =>
    by_cases hz : z = 0
    · exact ⟨∅, by simp [value, hz]⟩
    by_cases hp : z = 1
    · exact ⟨{0}, by simp [value, hp]⟩
    by_cases hn : z = -1
    · exact ⟨{0, 1}, by norm_num [value, hn, Finset.sum_insert]⟩
    let q := -(z / 2)
    have hq : q.natAbs < z.natAbs := by
      change (-(z / 2)).natAbs < z.natAbs
      omega
    obtain ⟨s, hs⟩ := ih q hq
    have hzq : z = z % 2 + q * (-2) := by dsimp [q]; omega
    by_cases hr : z % 2 = 0
    · exact ⟨shift s, by rw [value_shift, hs]; omega⟩
    · exact ⟨insert 0 (shift s), by rw [value_insert_zero, hs]; omega⟩

private lemma fixed_eq_zero {R : Type*} [Ring R] {x : R}
    (hx : Function.Bijective (value x)) {y : R} (hy : y * x = y) : y = 0 := by
  obtain ⟨s, rfl⟩ := hx.2 y
  have h : shift s = s := hx.1 ((value_shift x s).trans hy)
  have hsum : ∑ i ∈ shift s, i = (∑ i ∈ s, i) + s.card := by
    simp [shift, Finset.sum_map, Nat.succ_eq_add_one, Finset.sum_add_distrib]
  rw [h] at hsum
  have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [hs, value]

lemma integer_generator : OMA.S_mo_176798.IsSGenerator (-2 : ℤ) :=
  ⟨negabinary_injective, negabinary_surjective⟩

lemma generator_equiv {R : Type*} [Ring R] (x : R)
    (hx : OMA.S_mo_176798.IsSGenerator x) (hcarry : 1 + 1 = x + x ^ 2) :
    ∃ e : ℤ ≃+* R, e (-2) = x := by
  have hfixed : (x + (1 + 1)) * x = x + (1 + 1) := by
    rw [add_mul, add_mul, one_mul, ← pow_two]
    rw [hcarry]
    noncomm_ring
  have hxneg : x = (-2 : R) := by
    have hzero := fixed_eq_zero hx hfixed
    have heq : x = -(1 + 1) := eq_neg_of_add_eq_zero_left hzero
    simpa [one_add_one_eq_two] using heq
  let f : ℤ →+* R := Int.castRingHom R
  have hf : f (-2) = x := by rw [hxneg]; simp [f]
  have hmap (s : Finset ℕ) : f (value (-2 : ℤ) s) = value x s := by
    simp [value, map_sum, map_pow, hf]
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨s, rfl⟩ := negabinary_surjective a
      obtain ⟨t, rfl⟩ := negabinary_surjective b
      rw [hmap, hmap] at hab
      have hst : s = t := hx.1 hab
      rw [hst]
    · intro y
      obtain ⟨s, rfl⟩ := hx.2 y
      exact ⟨value (-2 : ℤ) s, hmap s⟩
  exact ⟨RingEquiv.ofBijective f hbij, hf⟩

end OMA.Aux_mo_176798

theorem OMA.solution : type_of% @OMA.S_mo_176798.main := by
  refine ⟨OMA.Aux_mo_176798.integer_generator, by norm_num, ?_⟩
  intro R _ x hx hcarry
  exact OMA.Aux_mo_176798.generator_equiv x hx hcarry
