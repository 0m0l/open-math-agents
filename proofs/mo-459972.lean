import OMAStatements.S_mo_459972

/-!
# mo-459972 is false: no size-independent bound exists

Take the DVR of 2-adic integers with uniformizer 2 and, for each m, the module
M = A[x, y] / (x, y)^(m+1) with basis the monomials x^a y^b, a + b ≤ m, padded to the
index set (m+1) × (m+1). Let X act as multiplication by x + p and Y as multiplication by y.
These commute. The pair (Xᵀ, Yᵀ) satisfies the hypothesis with d = 1: Yᵀ hits every basis
vector below the top degree, and Xᵀ sends a top basis vector e to p e plus a lower one.
But Im X + Im Y misses p^m times the constant basis vector: the functional
w ↦ ∑ₐ (-p)^a w(a, 0) maps Im X into p^(m+1) A (the sum telescopes) and kills Im Y,
while it sends p^m e₀₀ to p^m. So f(1) ≥ m + 1 for every m, which is impossible.
-/

open Matrix

namespace OMA.Helpers

/-- Index set of the counterexample: pairs of exponents below `m + 1`. -/
abbrev Mo459972Idx (m : ℕ) := Fin (m + 1) × Fin (m + 1)

/-- Transpose of multiplication by `x' + p` on the truncated monomial module. -/
def mo459972P {A : Type} [CommRing A] (p : A) (m : ℕ) :
    Matrix (Mo459972Idx m) (Mo459972Idx m) A :=
  Matrix.of fun i j => (if i = j then p else 0) +
    (if j.1.val = i.1.val + 1 ∧ j.2 = i.2 ∧ j.1.val + j.2.val < m + 1 then 1 else 0)

/-- Transpose of multiplication by `y` on the truncated monomial module. -/
def mo459972Q {A : Type} [CommRing A] (m : ℕ) :
    Matrix (Mo459972Idx m) (Mo459972Idx m) A :=
  Matrix.of fun i j =>
    if j.1 = i.1 ∧ j.2.val = i.2.val + 1 ∧ j.1.val + j.2.val < m + 1 then 1 else 0

theorem mo459972P_mulVec {A : Type} [CommRing A] (p : A) (m : ℕ)
    (v : Mo459972Idx m → A) (i : Mo459972Idx m) :
    (mo459972P p m *ᵥ v) i = p * v i +
      (if h : i.1.val + 1 + i.2.val < m + 1 then v (⟨i.1.val + 1, by omega⟩, i.2) else 0) := by
  simp only [Matrix.mulVec, dotProduct, mo459972P, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · simp
  · split_ifs with h
    · rw [Fintype.sum_eq_single (⟨i.1.val + 1, by omega⟩, i.2)]
      · rw [if_pos]
        exact ⟨rfl, rfl, by simp only [Fin.val_mk]; omega⟩
      · intro j hj
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        apply hj
        exact Prod.ext (Fin.ext h1) h2
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      apply h
      have : j.2.val = i.2.val := by rw [h2]
      omega

theorem mo459972Q_mulVec {A : Type} [CommRing A] (m : ℕ)
    (v : Mo459972Idx m → A) (i : Mo459972Idx m) :
    (mo459972Q m *ᵥ v) i =
      (if h : i.1.val + i.2.val + 1 < m + 1 then v (i.1, ⟨i.2.val + 1, by omega⟩) else 0) := by
  simp only [Matrix.mulVec, dotProduct, mo459972Q, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Fintype.sum_eq_single (i.1, ⟨i.2.val + 1, by omega⟩)]
    · rw [if_pos]
      exact ⟨rfl, rfl, by simp only [Fin.val_mk]; omega⟩
    · intro j hj
      rw [if_neg]
      rintro ⟨h1, h2, _⟩
      apply hj
      exact Prod.ext h1 (Fin.ext h2)
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply h
    have : j.1.val = i.1.val := by rw [h1]
    omega

theorem mo459972PT_mulVec {A : Type} [CommRing A] (p : A) (m : ℕ)
    (v : Mo459972Idx m → A) (i : Mo459972Idx m) :
    ((mo459972P p m).transpose *ᵥ v) i = p * v i +
      (if h : 1 ≤ i.1.val ∧ i.1.val + i.2.val < m + 1 then
        v (⟨i.1.val - 1, by omega⟩, i.2) else 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mo459972P, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · simp
  · split_ifs with h
    · rw [Fintype.sum_eq_single (⟨i.1.val - 1, by omega⟩, i.2)]
      · rw [if_pos]
        exact ⟨by simp only [Fin.val_mk]; omega, rfl, h.2⟩
      · intro j hj
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        apply hj
        exact Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) h2.symm
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      exact h ⟨by omega, h3⟩

theorem mo459972QT_mulVec {A : Type} [CommRing A] (m : ℕ)
    (v : Mo459972Idx m → A) (i : Mo459972Idx m) :
    ((mo459972Q m).transpose *ᵥ v) i =
      (if h : 1 ≤ i.2.val ∧ i.1.val + i.2.val < m + 1 then
        v (i.1, ⟨i.2.val - 1, by omega⟩) else 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mo459972Q, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Fintype.sum_eq_single (i.1, ⟨i.2.val - 1, by omega⟩)]
    · rw [if_pos]
      exact ⟨rfl, by simp only [Fin.val_mk]; omega, h.2⟩
    · intro j hj
      rw [if_neg]
      rintro ⟨h1, h2, _⟩
      apply hj
      exact Prod.ext h1.symm (Fin.ext (by simp only [Fin.val_mk]; omega))
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨by omega, h3⟩

end OMA.Helpers

namespace OMA.Helpers

theorem mo459972_telescope {A : Type} [CommRing A] (p : A) (g : ℕ → A) (m : ℕ) :
    ∑ x ∈ Finset.range (m + 1), (-p) ^ x * (p * g x + (if x = 0 then 0 else g (x - 1)))
      = p * (-p) ^ m * g m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    ring

theorem mo459972_commute {A : Type} [CommRing A] (p : A) (m : ℕ) :
    Commute (mo459972P p m) (mo459972Q m) := by
  have key : ∀ v : Mo459972Idx m → A,
      mo459972P p m *ᵥ (mo459972Q m *ᵥ v) = mo459972Q m *ᵥ (mo459972P p m *ᵥ v) := by
    intro v
    funext i
    simp only [mo459972P_mulVec, mo459972Q_mulVec]
    split_ifs <;> first | ring1 | omega
  have h : ∀ v : Mo459972Idx m → A,
      (mo459972P p m * mo459972Q m) *ᵥ v = (mo459972Q m * mo459972P p m) *ᵥ v := by
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact key v
  show mo459972P p m * mo459972Q m = mo459972Q m * mo459972P p m
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa [Matrix.toLin'_apply] using h v)

theorem mo459972_hyp {A : Type} [CommRing A] (p : A) (m : ℕ) (v : Mo459972Idx m → A) :
    ∃ a b : Mo459972Idx m → A, p ^ 1 • v = mo459972P p m *ᵥ a + mo459972Q m *ᵥ b := by
  let a : Mo459972Idx m → A := fun i => if i.1.val + i.2.val + 1 < m + 1 then 0 else v i
  let c : Mo459972Idx m → A := fun i => p * v i - (mo459972P p m *ᵥ a) i
  let b : Mo459972Idx m → A := fun j =>
    if h : 1 ≤ j.2.val then c (j.1, ⟨j.2.val - 1, by omega⟩) else 0
  have hb : ∀ i : Mo459972Idx m, ∀ h : i.2.val + 1 < m + 1,
      b (i.1, ⟨i.2.val + 1, h⟩) = c i := by
    intro i h
    have e : ((i.1, ⟨i.2.val + 1 - 1, by omega⟩) : Mo459972Idx m) = i :=
      Prod.ext rfl (Fin.ext (by simp))
    simp only [b, dif_pos (show 1 ≤ i.2.val + 1 by omega), e]
  refine ⟨a, b, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one]
  rw [mo459972Q_mulVec]
  split_ifs with h
  · rw [hb i (by omega)]
    simp only [c]
    ring
  · have h' : ¬ (i.1.val + 1 + i.2.val < m + 1) := by omega
    rw [mo459972P_mulVec, dif_neg h']
    have ha : a i = v i := if_neg h
    rw [ha]
    ring

theorem mo459972PT_at {A : Type} [CommRing A] (p : A) (m : ℕ)
    (v : Mo459972Idx m → A) (x : Fin (m + 1)) :
    ((mo459972P p m).transpose *ᵥ v) (x, 0) =
      p * v (x, 0) + (if h : 1 ≤ x.val then v (⟨x.val - 1, by omega⟩, 0) else 0) := by
  rw [mo459972PT_mulVec]
  congr 1
  by_cases hx : 1 ≤ x.val
  · have hc : 1 ≤ (x, (0 : Fin (m + 1))).1.val ∧
        (x, (0 : Fin (m + 1))).1.val + (x, (0 : Fin (m + 1))).2.val < m + 1 :=
      ⟨hx, by show x.val + (0 : Fin (m + 1)).val < m + 1; rw [Fin.val_zero]; exact x.isLt⟩
    rw [dif_pos hc, dif_pos hx]
  · have hc : ¬ (1 ≤ (x, (0 : Fin (m + 1))).1.val ∧
        (x, (0 : Fin (m + 1))).1.val + (x, (0 : Fin (m + 1))).2.val < m + 1) :=
      fun h => hx h.1
    rw [dif_neg hc, dif_neg hx]

theorem mo459972QT_at {A : Type} [CommRing A] (m : ℕ)
    (v : Mo459972Idx m → A) (x : Fin (m + 1)) :
    ((mo459972Q m).transpose *ᵥ v) (x, 0) = 0 := by
  rw [mo459972QT_mulVec]
  have hc : ¬ (1 ≤ (x, (0 : Fin (m + 1))).2.val ∧
      (x, (0 : Fin (m + 1))).1.val + (x, (0 : Fin (m + 1))).2.val < m + 1) := by
    intro h
    have h' : 1 ≤ (0 : Fin (m + 1)).val := h.1
    rw [Fin.val_zero] at h'
    omega
  rw [dif_neg hc]

theorem mo459972_concl {A : Type} [CommRing A] [IsDomain A] (p : A) (hp0 : p ≠ 0)
    (hpu : ¬ IsUnit p) (m : ℕ) :
    ¬ ∃ a b : Mo459972Idx m → A,
      p ^ m • (Pi.single ((0 : Fin (m + 1)), (0 : Fin (m + 1))) 1 : Mo459972Idx m → A)
        = (mo459972P p m).transpose *ᵥ a + (mo459972Q m).transpose *ᵥ b := by
  rintro ⟨a, b, hab⟩
  let S : (Mo459972Idx m → A) → A := fun w => ∑ x : Fin (m + 1), (-p) ^ x.val * w (x, 0)
  let g : ℕ → A := fun y => if h : y < m + 1 then a (⟨y, h⟩, 0) else 0
  have h1 : S (p ^ m • (Pi.single ((0 : Fin (m + 1)), (0 : Fin (m + 1))) 1 :
      Mo459972Idx m → A)) = p ^ m := by
    simp [S, Pi.single_apply, Prod.ext_iff]
  have hg0 : ∀ x : Fin (m + 1), g x.val = a (x, 0) := by
    intro x
    simp only [g, dif_pos x.isLt]
  have hg1 : ∀ x : Fin (m + 1), ∀ hx : 1 ≤ x.val,
      g (x.val - 1) = a (⟨x.val - 1, by omega⟩, 0) := by
    intro x hx
    simp only [g, dif_pos (show x.val - 1 < m + 1 by omega)]
  have h2 : S ((mo459972P p m).transpose *ᵥ a + (mo459972Q m).transpose *ᵥ b)
      = p * (-p) ^ m * g m := by
    rw [← mo459972_telescope p g m, ← Fin.sum_univ_eq_sum_range]
    simp only [S]
    apply Finset.sum_congr rfl
    intro x _
    rw [Pi.add_apply, mo459972PT_at, mo459972QT_at, add_zero]
    congr 1
    by_cases hx0 : x.val = 0
    · rw [dif_neg (by omega : ¬ 1 ≤ x.val), if_pos hx0, hg0]
    · rw [dif_pos (by omega : 1 ≤ x.val), if_neg hx0, hg0, hg1 x (by omega)]
  have h3 : p ^ m = p * (-p) ^ m * g m := h1.symm.trans ((congrArg S hab).trans h2)
  have h4 : p ^ m * 1 = p ^ m * (p * ((-1) ^ m * g m)) := by
    calc p ^ m * 1 = p * (-p) ^ m * g m := by rw [mul_one]; exact h3
      _ = p ^ m * (p * ((-1) ^ m * g m)) := by rw [neg_pow]; ring
  have h5 := mul_left_cancel₀ (pow_ne_zero m hp0) h4
  exact hpu (IsUnit.of_mul_eq_one _ h5.symm)

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  have hirr : Irreducible ((2 : ℕ) : ℤ_[2]) := PadicInt.irreducible_p
  obtain ⟨f, hf⟩ := h ℤ_[2] ((2 : ℕ) : ℤ_[2]) hirr
  have hc := hf 1 (OMA.Helpers.Mo459972Idx (f 1))
    (OMA.Helpers.mo459972P ((2 : ℕ) : ℤ_[2]) (f 1)) (OMA.Helpers.mo459972Q (f 1))
    (OMA.Helpers.mo459972_commute _ _) (fun v => OMA.Helpers.mo459972_hyp _ _ v)
    (Pi.single ((0 : Fin (f 1 + 1)), (0 : Fin (f 1 + 1))) 1)
  exact OMA.Helpers.mo459972_concl ((2 : ℕ) : ℤ_[2]) hirr.ne_zero hirr.not_isUnit (f 1) hc
