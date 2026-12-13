import OMAStatements.S_mo_222859

namespace OMA.P_mo_222859

open OMA.S_mo_222859
noncomputable section

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [StarRing A]
  {n : ℕ} {q : K} {T : Idx n → Idx n → A}

omit [StarRing A] in
theorem row_commute (h : RTT q T) (i j : Idx n) (hij : i < j) :
    row T i * row T j = q • (row T j * row T i) := by
  simpa [row, hij.ne', not_lt.mpr hij.le] using
    (h (Fin.last (n + 1)) (Fin.last (n + 1)) j i).symm

/- The last-row component of RTT, with the column diagonal
normalized to coefficient one. -/
omit [StarRing A] in
theorem normalized (hq : q ≠ 0) (h : RTT q T) (r i j : Idx n) :
    (if i = j then (1 : K) else q) • (T r i * row T j) =
      (if r = Fin.last (n + 1) then (1 : K) else q) • (row T j * T r i) +
      (if i < j then (q ^ 2 - 1) • (T r j * row T i) else 0) := by
  by_cases hr : r = Fin.last (n + 1)
  · subst r
    change (if i = j then (1 : K) else q) • (row T i * row T j) =
      (if _ then (1 : K) else q) • (row T j * row T i) +
        (if i < j then (q ^ 2 - 1) • (row T j * row T i) else 0)
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [row_commute h i j lt]
      simp [lt.ne, lt, smul_smul, sub_smul, sq]
    · simp
    · rw [row_commute h j i gt]
      simp [gt.ne', not_lt.mpr gt.le]
  · have eq := h r (Fin.last (n + 1)) i j
    have low : ¬Fin.last (n + 1) < r := not_lt.mpr (Fin.le_last r)
    simp only [if_neg hr, if_neg low, one_smul, add_zero] at eq
    unfold row
    rw [if_neg hr]
    rcases lt_trichotomy i j with lt | rfl | gt
    · have sw := h r (Fin.last (n + 1)) j i
      simp only [if_neg hr, if_neg low, if_neg lt.ne', if_neg (not_lt.mpr lt.le),
        one_smul, add_zero] at sw
      rw [if_neg lt.ne, if_pos lt, eq, if_neg lt.ne, one_smul, if_pos lt, ← sw,
        smul_add, smul_smul]
      have he : q * (q - q⁻¹) = q ^ 2 - 1 := by rw [mul_sub, mul_inv_cancel₀ hq, sq]
      rw [he]
    · simpa using eq
    · simp only [if_neg gt.ne', if_neg (not_lt.mpr gt.le), one_smul, add_zero] at eq ⊢
      rw [eq]

def lower (z : Idx n → A) (j : Idx n) :=
  ∑ i, if i < j then z i * star (z i) else 0

def expected (q : K) (z : Idx n → A) (i j : Idx n) :=
  (if i = j then (1 : K) else q) • (z j * star (z i)) +
    if i = j then (1 - q ^ 2) • lower z j else 0

theorem term (hq : q ≠ 0) (h : RTT q T) (r i j : Idx n) :
    T r i * ((if i = j then (1 : K) else q) • (row T j * star (row T i))) =
    (if r = Fin.last (n + 1) then (1 : K) else q) •
      (row T j * (T r i * star (row T i))) +
    (if i < j then (q ^ 2 - 1) • (T r j * (row T i * star (row T i))) else 0) := by
  rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, normalized hq h]
  simp [add_mul, ite_mul, mul_assoc]

theorem expected_sum (hq : q ≠ 0) (h : QuantumUnitary q T) (r j : Idx n) :
    ∑ i, T r i * expected q (row T) i j =
    if r = Fin.last (n + 1) then row T j else 0 := by
  have rows : ∑ i, T r i * star (row T i) =
      if r = Fin.last (n + 1) then 1 else 0 := h.2.1 r _
  have correction :
      ∑ i, (if i < j then (q ^ 2 - 1) • (T r j * (row T i * star (row T i))) else 0) =
      (q ^ 2 - 1) • (T r j * lower (row T) j) := by
    simp [lower, Finset.mul_sum, Finset.smul_sum, mul_ite, smul_ite]
  simp only [expected, mul_add, term hq h.1, Finset.sum_add_distrib, correction,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.smul_sum, ← Finset.mul_sum, rows, mul_smul_comm, add_assoc,
    ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
  split <;> simp

/-- Multiply by T* to recover a column from its product with T. -/
theorem recover (h : QuantumUnitary q T) (v : Idx n → A) (i : Idx n) :
    ∑ r, star (T r i) * (∑ k, T r k * v k) = v i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, h.2.2, ite_mul]

theorem mixed (hq : q ≠ 0) (h : QuantumUnitary q T) (i j : Idx n) :
    star (row T i) * row T j = expected q (row T) i j := by
  have eq := recover h (fun k => expected q (row T) k j) i
  simp only [expected_sum hq h] at eq
  simpa [mul_ite, row] using eq

theorem row_norm (h : QuantumUnitary q T) :
    ∑ i, row T i * star (row T i) = 1 := by
  simpa [row] using h.2.1 (Fin.last (n + 1)) (Fin.last (n + 1))

theorem zero_index (z : Idx n → A) : lower z 0 = 0 := by
  simp [lower]

theorem one_index (z : Idx n → A) : lower z 1 = z 0 * star (z 0) := by
  have hi (i : Idx n) : i < 1 ↔ i = 0 := by
    show i.val < (1 : Fin (n + 2)).val ↔ _
    rw [Fin.val_one, Nat.lt_one_iff, ← Fin.val_zero (n := n + 2), Fin.val_inj]
  simp [lower, hi]

theorem at_first {z : Idx n → A} {c d : A} (h : Sphere q z c d) :
    star (z 0) * z 0 = z 0 * star (z 0) - (1 - q ^ 2) • (q⁻¹ ^ 2 • d) := by
  have ht := h.2.2.2.2.2.1 0
  change _ = _ + (1 - q ^ 2) • (lower z 0 - _) at ht
  simpa [zero_index, sub_eq_add_neg] using ht

variable [Star K] [TrivialStar K] [StarModule K A]

theorem row_sphere (hq : q ≠ 0) (h : QuantumUnitary q T) :
    Sphere q (row T) 1 0 := by
  refine ⟨star_one _, star_zero _, row_commute h.1, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have he := congrArg star (row_commute h.1 i j hij)
    simpa [star_smul] using he.symm
  · intro i j hij
    simpa [expected, hij] using mixed hq h i j
  · intro j
    simpa [expected, lower] using mixed hq h j j
  · simpa using row_norm h

theorem unique_row (hq : q ≠ 0) (hq' : q ^ 2 ≠ 1) (h : QuantumUnitary q T)
    (c d : A) : Sphere q (row T) c d ↔ c = 1 ∧ d = 0 := by
  constructor
  · intro hs
    have hh := at_first hs
    rw [at_first (row_sphere hq h), smul_zero, smul_zero, sub_zero] at hh
    have d0 : d = 0 := by
      apply smul_right_injective A (pow_ne_zero 2 (inv_ne_zero hq))
      apply smul_right_injective A (sub_ne_zero.mpr hq'.symm)
      simp only [smul_zero]
      exact (sub_eq_self.mp hh.symm)
    have hr := hs.2.2.2.2.2.2
    rw [row_norm h, d0, smul_zero, add_zero] at hr
    exact ⟨hr.symm,d0⟩
  · rintro ⟨rfl,rfl⟩
    exact row_sphere hq h

end
noncomputable section
variable {K A : Type} [Field K] [Ring A] [Algebra K A] [StarRing A]
  {n : ℕ} {q : K} {T : Idx n → Idx n → A}


/-! ### The second parameter cannot be a nonzero scalar -/

variable {z : Idx n → A} {c d : A}

/-- Both degree-two products in the second coordinate commute with the first. -/
theorem second (hq : q ≠ 0) (h : Sphere q z c d) :
    z 1 * star (z 1) * z 0 = z 0 * (z 1 * star (z 1)) ∧
    star (z 1) * z 1 * z 0 = z 0 * (star (z 1) * z 1) := by
  have h01 : (0 : Idx n) < 1 := Fin.zero_lt_one
  have p := h.2.2.1 0 1 h01
  have s := h.2.2.2.2.1 1 0 h01.ne'
  constructor
  · rw [mul_assoc, s, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← p, mul_assoc]
  · apply smul_right_injective A hq
    change q • (_ * z 0) = q • (z 0 * _)
    rw [mul_assoc, ← mul_smul_comm, ← p, ← mul_assoc, s, smul_mul_assoc, mul_assoc]

theorem first_commutes (hq : q ≠ 0) (hq' : q ^ 2 ≠ 1)
    (h : Sphere q z c d) (hd : d * z 0 = z 0 * d) :
    z 0 * star (z 0) * z 0 = z 0 * (z 0 * star (z 0)) := by
  obtain ⟨ha,hb⟩ := second hq h
  have ht := h.2.2.2.2.2.1 1
  change _ = _ + (1 - q ^ 2) • (lower z 1 - _) at ht
  rw [one_index] at ht
  rw [ht, add_mul, mul_add, ha, smul_mul_assoc, mul_smul_comm] at hb
  have h1 := smul_right_injective A (sub_ne_zero.mpr hq'.symm) (add_left_cancel hb)
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hd] at h1
  exact sub_left_inj.mp h1

theorem central_square (hq : q ≠ 0) (hq' : q ^ 2 ≠ 1)
    (h : Sphere q z c d) (hd : d * z 0 = z 0 * d) : d ^ 2 = 0 := by
  have hc := first_commutes hq hq' h hd
  rw [mul_assoc, at_first h, mul_sub, mul_smul_comm, mul_smul_comm] at hc
  have cancel {v : A} (hv : (1 - q ^ 2) • (q⁻¹ ^ 2 • v) = 0) : v = 0 := by
    apply smul_right_injective A (pow_ne_zero 2 (inv_ne_zero hq))
    apply smul_right_injective A (sub_ne_zero.mpr hq'.symm)
    simpa only [smul_zero] using hv
  have hz : z 0 * d = 0 := cancel (sub_eq_self.mp hc)
  have hw : star (z 0) * d = 0 := by
    simpa [star_mul, h.2.1] using congrArg star (hd.trans hz)
  have hr := congrArg (fun a => a * d) (at_first h)
  change star (z 0) * z 0 * d = (_ - _) * d at hr
  rw [mul_assoc, hz, mul_zero, sub_mul, mul_assoc, hw, mul_zero, smul_mul_assoc,
    smul_mul_assoc, zero_sub] at hr
  rw [sq]
  exact cancel (neg_eq_zero.mp hr.symm)

theorem scalar_zero (hq : q ≠ 0) (hq' : q ^ 2 ≠ 1) (t : K)
    (h : Sphere q z c (t • (1 : A))) : t • (1 : A) = 0 := by
  by_cases ht : t = 0
  · simp [ht]
  have hs := central_square hq hq' h (by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  rw [sq, smul_mul_assoc, one_mul] at hs
  exact smul_right_injective A ht (hs.trans (smul_zero t).symm)

end
end OMA.P_mo_222859

open OMA.P_mo_222859

theorem OMA.solution : type_of% @OMA.S_mo_222859.main := by
  intro F B _ _ _ _ _ _ _ q hq hq' n
  exact ⟨fun _ h => unique_row hq hq' h,
    fun _ _ _ h => central_square hq hq' h, fun _ _ t h => scalar_zero hq hq' t h⟩
