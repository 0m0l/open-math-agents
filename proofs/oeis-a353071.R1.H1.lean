import OMAReductions.R_oeis_a353071_R1

-- Step oeis-a353071.R1.H1: hypothesis H1 of reduction oeis-a353071.R1
-- Credit: @Yukinoa111

namespace OMA.P_oeis_a353071_R1_H1

open Polynomial Matrix OMA.S_oeis_a353071

abbrev Poly := Polynomial (ZMod 2)

/-! ### Characteristic 2 polynomial helpers -/

private lemma poly_add_self (p : Poly) : p + p = 0 := CharTwo.add_self_eq_zero p

private lemma poly_neg_eq (p : Poly) : -p = p := CharTwo.neg_eq p

private lemma poly_sub_eq_add (p q : Poly) : p - q = p + q := CharTwo.sub_eq_add p q

private lemma poly_add_sq (p q : Poly) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  rw [add_sq, show (2 : Poly) = 0 from by
    simpa using (CharP.cast_eq_zero Poly 2), zero_mul, zero_mul, add_zero]

private lemma poly_deriv_sq (p : Poly) : Polynomial.derivative (p ^ 2) = 0 := by
  rw [Polynomial.derivative_pow]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [Nat.cast_ofNat, h2, map_zero, zero_mul, zero_mul]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma natDegree_X_add_one : (X + 1 : Poly).natDegree = 1 := by
  simpa using Polynomial.natDegree_X_add_C (1 : ZMod 2)

private lemma natDegree_sum_lt {ι : Type*} (s : Finset ι) (f : ι → Poly) {m : ℕ}
    (hm : 0 < m) (h : ∀ i ∈ s, (f i).natDegree < m) : (∑ i ∈ s, f i).natDegree < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma poly_monic_of_ne_zero {p : Poly} (hp : p ≠ 0) : p.Monic := by
  rw [Polynomial.Monic]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact this _ hlc

private lemma poly_eq_of_associated {p q : Poly} (h : Associated p q) : p = q := by
  obtain ⟨u, rfl⟩ := h
  have hu : (u : Poly) = 1 := by
    have hd : (u : Poly).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hne : (u : Poly) ≠ 0 := u.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    have h0 : (u : Poly).coeff 0 ≠ 0 := by
      intro hc
      apply hne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_zero]
    have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    rw [h1 _ h0, map_one]
  rw [hu, mul_one]

/-! ### Shift involution `p ↦ p(X + 1)` -/

private noncomputable def shift (p : Poly) : Poly :=
  p.comp (X + 1)

private lemma shift_add (p q : Poly) : shift (p + q) = shift p + shift q :=
  Polynomial.add_comp

private lemma shift_mul (p q : Poly) : shift (p * q) = shift p * shift q :=
  Polynomial.mul_comp p q (X + 1)

private lemma shift_pow (p : Poly) (k : ℕ) : shift (p ^ k) = (shift p) ^ k :=
  Polynomial.pow_comp p (X + 1) k

private lemma shift_zero : shift 0 = 0 := Polynomial.zero_comp
private lemma shift_one : shift 1 = 1 := Polynomial.one_comp
private lemma shift_C (c : ZMod 2) : shift (C c) = C c := Polynomial.C_comp

private lemma shift_X : shift X = X + 1 := Polynomial.X_comp

private lemma shift_X_add_one : shift (X + 1) = X := by
  rw [shift_add, shift_X, shift_one, add_assoc, poly_add_self, add_zero]

private lemma shift_shift (p : Poly) : shift (shift p) = p := by
  unfold shift
  rw [Polynomial.comp_assoc, show (X + 1 : Poly).comp (X + 1) = X from shift_X_add_one,
    Polynomial.comp_X]

private lemma shift_eval (p : Poly) (a : ZMod 2) : (shift p).eval a = p.eval (a + 1) := by
  unfold shift
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma shift_natDegree (p : Poly) : (shift p).natDegree = p.natDegree := by
  unfold shift
  rw [Polynomial.natDegree_comp]
  have hd : (X + 1 : Poly).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  rw [hd, mul_one]

private lemma shift_dvd_shift {p q : Poly} (h : p ∣ q) : shift p ∣ shift q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨shift r, shift_mul p r⟩

private lemma shift_dvd_iff {p q : Poly} : shift p ∣ shift q ↔ p ∣ q :=
  ⟨fun h => by simpa [shift_shift] using shift_dvd_shift h, shift_dvd_shift⟩

/-! ### Chebyshev and Fibonacci polynomials over `ZMod 2` -/

private noncomputable def chebPoly : ℕ → Poly
  | 0 => 0
  | 1 => 1
  | m + 2 => X * chebPoly (m + 1) + chebPoly m

private noncomputable def fibPoly (m : ℕ) : Poly :=
  shift (chebPoly m)

private lemma fibPoly_zero : fibPoly 0 = 0 := shift_zero
private lemma fibPoly_one : fibPoly 1 = 1 := shift_one

private lemma fibPoly_add_two (m : ℕ) :
    fibPoly (m + 2) = (X + 1) * fibPoly (m + 1) + fibPoly m := by
  unfold fibPoly
  rw [chebPoly, shift_add, shift_mul, shift_X]

private lemma chebPoly_natDegree : ∀ m : ℕ, (chebPoly (m + 1)).natDegree = m
  | 0 => by simp [chebPoly]
  | 1 => by simp [chebPoly]
  | m + 2 => by
    rw [chebPoly]
    have h1 : (X * chebPoly (m + 2)).natDegree = m + 2 := by
      have hne : chebPoly (m + 2) ≠ 0 := by
        intro h0
        have := chebPoly_natDegree (m + 1)
        rw [h0, natDegree_zero] at this
        omega
      rw [Polynomial.natDegree_X_mul hne, chebPoly_natDegree (m + 1)]
    have h2 : (chebPoly (m + 1)).natDegree < (X * chebPoly (m + 2)).natDegree := by
      rw [h1, chebPoly_natDegree m]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma chebPoly_ne_zero (m : ℕ) : chebPoly (m + 1) ≠ 0 := by
  cases m with
  | zero => simp [chebPoly]
  | succ m =>
    intro h
    have := chebPoly_natDegree (m + 1)
    rw [h, natDegree_zero] at this
    omega

private lemma chebPoly_monic (m : ℕ) : (chebPoly (m + 1)).Monic :=
  poly_monic_of_ne_zero (chebPoly_ne_zero m)

/-! ### Stage 1: Linear algebra reduction `nullity n = (gcd (fibPoly (n+1)) (chebPoly (n+1))).natDegree` -/

private def pathMat (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if Nat.dist i.val j.val = 1 then 1 else 0

private lemma toggleMatrix_eq_decomp (n : ℕ) (r c r' c' : Fin n) :
    toggleMatrix n (r, c) (r', c') =
      (if r' = r then (pathMat n + 1) c c' else 0) +
      (if r'.val + 1 = r.val ∧ c' = c then 1 else 0) +
      (if r.val + 1 = r'.val ∧ c' = c then 1 else 0) := by
  simp only [Matrix.add_apply, Matrix.one_apply]
  unfold toggleMatrix pathMat
  have hd_r : Nat.dist r.val r'.val = if r.val ≤ r'.val then r'.val - r.val else r.val - r'.val := by
    unfold Nat.dist; split_ifs <;> omega
  have hd_c : Nat.dist c.val c'.val = if c.val ≤ c'.val then c'.val - c.val else c.val - c'.val := by
    unfold Nat.dist; split_ifs <;> omega
  by_cases hrr : r' = r
  · subst hrr
    have h1 : ¬ (r'.val + 1 = r'.val ∧ c' = c) := by omega
    rw [if_pos rfl, if_neg h1, add_zero, add_zero]
    have hdist0 : Nat.dist r'.val r'.val = 0 := Nat.dist_self _
    rw [hdist0, zero_add]
    by_cases hcc : c = c'
    · subst hcc
      simp [Nat.dist_self]
    · have hcc_val : c.val ≠ c'.val := fun h => hcc (Fin.ext h)
      rw [if_neg hcc, add_zero]
      have : Nat.dist c.val c'.val ≤ 1 ↔ Nat.dist c.val c'.val = 1 := by
        rw [hd_c]; split_ifs <;> omega
      simp [this]
  · rw [if_neg hrr, zero_add]
    have hrv : r'.val ≠ r.val := fun h => hrr (Fin.ext h)
    by_cases h1 : r'.val + 1 = r.val
    · have h2 : ¬ (r.val + 1 = r'.val ∧ c' = c) := by omega
      rw [if_neg h2, add_zero]
      have hdist1 : Nat.dist r.val r'.val = 1 := by rw [hd_r]; split_ifs <;> omega
      rw [hdist1]
      by_cases hcc : c' = c
      · subst hcc
        simp [h1, Nat.dist_self]
      · have hdistc : 1 ≤ Nat.dist c.val c'.val := by
          have : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
          rw [hd_c]; split_ifs <;> omega
        have h1' : ¬ (r'.val + 1 = r.val ∧ c' = c) := fun h => hcc h.2
        have hle : ¬ (1 + Nat.dist c.val c'.val ≤ 1) := by omega
        rw [if_neg hle, if_neg h1']
    · have h1' : ¬ (r'.val + 1 = r.val ∧ c' = c) := fun h => h1 h.1
      rw [if_neg h1', zero_add]
      by_cases h2 : r.val + 1 = r'.val
      · have hdist1 : Nat.dist r.val r'.val = 1 := by rw [hd_r]; split_ifs <;> omega
        rw [hdist1]
        by_cases hcc : c' = c
        · subst hcc
          simp [h2, Nat.dist_self]
        · have hdistc : 1 ≤ Nat.dist c.val c'.val := by
            have : c'.val ≠ c.val := fun h => hcc (Fin.ext h)
            rw [hd_c]; split_ifs <;> omega
          have h2' : ¬ (r.val + 1 = r'.val ∧ c' = c) := fun h => hcc h.2
          have hle : ¬ (1 + Nat.dist c.val c'.val ≤ 1) := by omega
          rw [if_neg hle, if_neg h2']
      · have h2' : ¬ (r.val + 1 = r'.val ∧ c' = c) := fun h => h2 h.1
        have hdist2 : 2 ≤ Nat.dist r.val r'.val := by rw [hd_r]; split_ifs <;> omega
        have hle : ¬ (Nat.dist r.val r'.val + Nat.dist c.val c'.val ≤ 1) := by omega
        rw [if_neg hle, if_neg h2']

private def rowOf {n : ℕ} (v : Cell n → ZMod 2) (r : Fin n) : Fin n → ZMod 2 :=
  fun c => v (r, c)

private lemma toggleMatrix_mulVec_apply {n : ℕ} (v : Cell n → ZMod 2) (r c : Fin n) :
    (toggleMatrix n).mulVec v (r, c) =
      ((pathMat n + 1).mulVec (rowOf v r)) c +
      (if h : 0 < r.val then v (⟨r.val - 1, by omega⟩, c) else 0) +
      (if h : r.val + 1 < n then v (⟨r.val + 1, by omega⟩, c) else 0) := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  have hterm : ∀ r' c' : Fin n,
      toggleMatrix n (r, c) (r', c') * v (r', c') =
      (if r' = r then (pathMat n + 1) c c' * v (r', c') else 0) +
      (if r'.val + 1 = r.val ∧ c' = c then v (r', c') else 0) +
      (if r.val + 1 = r'.val ∧ c' = c then v (r', c') else 0) := by
    intro r' c'
    rw [toggleMatrix_eq_decomp]
    simp only [add_mul, ite_mul, zero_mul, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single r]
      · simp [rowOf]
      · intro r' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    · split_ifs with hlt
      · let r0 : Fin n := ⟨r.val - 1, by omega⟩
        rw [Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single c]
          · simp [r0, show r.val - 1 + 1 = r.val by omega]
          · intro c' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro r' _ hne
          apply Finset.sum_eq_zero
          intro c' _
          have : r'.val + 1 ≠ r.val := by
            intro heq; apply hne; ext; simp [r0]; omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · apply Finset.sum_eq_zero; intro r' _
        apply Finset.sum_eq_zero; intro c' _
        have : r'.val + 1 ≠ r.val := by omega
        simp [this]
  · split_ifs with hlt
    · let r1 : Fin n := ⟨r.val + 1, hlt⟩
      rw [Finset.sum_eq_single r1]
      · rw [Finset.sum_eq_single c]
        · simp [r1]
        · intro c' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro r' _ hne
        apply Finset.sum_eq_zero
        intro c' _
        have : r.val + 1 ≠ r'.val := by
          intro heq; apply hne; ext; simp [r1]; omega
        simp [this]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · apply Finset.sum_eq_zero; intro r' _
      apply Finset.sum_eq_zero; intro c' _
      have : r.val + 1 ≠ r'.val := by omega
      simp [this]

private lemma pathMat_mulVec_apply {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) :
    (pathMat n).mulVec u i =
      (if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < n then u ⟨i.val + 1, by omega⟩ else 0) := by
  unfold Matrix.mulVec dotProduct pathMat
  have hterm : ∀ j : Fin n,
      (if Nat.dist i.val j.val = 1 then (1 : ZMod 2) else 0) * u j =
      (if j.val + 1 = i.val then u j else 0) +
      (if i.val + 1 = j.val then u j else 0) := by
    intro j
    have hd : Nat.dist i.val j.val = 1 ↔ j.val + 1 = i.val ∨ i.val + 1 = j.val := by
      unfold Nat.dist; omega
    by_cases h1 : j.val + 1 = i.val
    · have h2 : i.val + 1 ≠ j.val := by omega
      simp [hd.mpr (Or.inl h1), h1, h2]
    · by_cases h2 : i.val + 1 = j.val
      · simp [hd.mpr (Or.inr h2), h1, h2]
      · have h0 : Nat.dist i.val j.val ≠ 1 := fun h => by rw [hd] at h; tauto
        simp [h0, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hlt
    · let j0 : Fin n := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · simp [j0, show i.val - 1 + 1 = i.val by omega]
      · intro j _ hne
        have : j.val + 1 ≠ i.val := fun heq => hne (by ext; simp [j0]; omega)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · apply Finset.sum_eq_zero; intro j _; simp [show j.val + 1 ≠ i.val by omega]
  · split_ifs with hlt
    · let j1 : Fin n := ⟨i.val + 1, hlt⟩
      rw [Finset.sum_eq_single j1]
      · simp [j1]
      · intro j _ hne
        have : i.val + 1 ≠ j.val := fun heq => hne (by ext; simp [j1]; omega)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j1) h
    · apply Finset.sum_eq_zero; intro j _; simp [show i.val + 1 ≠ j.val by omega]

private lemma aeval_pathMat_fibPoly_recurrence (n m : ℕ) (w : Fin n → ZMod 2) :
    (aeval (pathMat n) (fibPoly (m + 2))).mulVec w =
      (pathMat n + 1).mulVec ((aeval (pathMat n) (fibPoly (m + 1))).mulVec w) +
      (aeval (pathMat n) (fibPoly m)).mulVec w := by
  rw [fibPoly_add_two, map_add, map_mul, map_add, aeval_X, map_one,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]

private noncomputable def extRows (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Cell n → ZMod 2) where
  toFun w p := (aeval (pathMat n) (fibPoly (p.1.val + 1))).mulVec w p.2
  map_add' w1 w2 := by ext ⟨r, c⟩; simp [Matrix.mulVec_add]
  map_smul' a w := by ext ⟨r, c⟩; simp [Matrix.mulVec_smul]

private lemma rowOf_ker_toggle {n : ℕ} (hn : 0 < n) {v : Cell n → ZMod 2}
    (hv : (toggleMatrix n).mulVec v = 0) :
    ∀ k (hk : k < n), rowOf v ⟨k, hk⟩ =
      (aeval (pathMat n) (fibPoly (k + 1))).mulVec (rowOf v ⟨0, hn⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => simp [fibPoly_one]
    | 1 =>
      ext c
      have h0 := congrFun hv (⟨0, hn⟩, c)
      rw [toggleMatrix_mulVec_apply] at h0
      simp only [Pi.zero_apply, lt_self_iff_false, ↓reduceDIte, add_zero, dif_pos hk] at h0
      have hfib2 : fibPoly 2 = X + 1 := by
        simpa [fibPoly_one, fibPoly_zero] using fibPoly_add_two 0
      rw [hfib2, map_add, aeval_X, map_one]
      have heq : v (⟨1, hk⟩, c) = (pathMat n + 1).mulVec (rowOf v ⟨0, hn⟩) c := by
        have := congrArg (· + v (⟨1, hk⟩, c)) h0
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        exact this.symm
      exact heq
    | m + 2 =>
      ext c
      have hm1 : m + 1 < n := by omega
      have hm0 : m < n := by omega
      have hrow := congrFun hv (⟨m + 1, hm1⟩, c)
      rw [toggleMatrix_mulVec_apply] at hrow
      simp only [Pi.zero_apply, dif_pos (show 0 < m + 1 by omega), dif_pos hk,
        Nat.add_sub_cancel] at hrow
      have ih1 := ih (m + 1) (by omega) hm1
      have ih0 := ih m (by omega) hm0
      have hstep := congrFun (aeval_pathMat_fibPoly_recurrence n (m + 1) (rowOf v ⟨0, hn⟩)) c
      rw [Pi.add_apply, ← ih1, ← ih0] at hstep
      have hv_eq : v (⟨m + 2, hk⟩, c) =
          (pathMat n + 1).mulVec (rowOf v ⟨m + 1, hm1⟩) c + rowOf v ⟨m, hm0⟩ c := by
        have := congrArg (· + v (⟨m + 2, hk⟩, c)) hrow
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        exact this.symm
      simpa [rowOf] using hv_eq.trans hstep.symm

private lemma ker_toggle_top_row_mem {n : ℕ} (hn : 0 < n) {v : Cell n → ZMod 2}
    (hv : (toggleMatrix n).mulVec v = 0) :
    (aeval (pathMat n) (fibPoly (n + 1))).mulVec (rowOf v ⟨0, hn⟩) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      ext c
      have h0 := congrFun hv (⟨0, hn⟩, c)
      rw [toggleMatrix_mulVec_apply] at h0
      simp only [Pi.zero_apply, lt_self_iff_false, ↓reduceDIte, add_zero] at h0
      have hfib2 : fibPoly 2 = X + 1 := by
        simpa [fibPoly_one, fibPoly_zero] using fibPoly_add_two 0
      rw [hfib2, map_add, aeval_X, map_one]
      exact h0
    | succ m =>
      ext c
      have hlast := congrFun hv (⟨m + 1, by omega⟩, c)
      rw [toggleMatrix_mulVec_apply] at hlast
      simp only [Pi.zero_apply, dif_pos (show 0 < m + 1 by omega),
        dif_neg (show ¬ (m + 1 + 1 < m + 2) by omega), add_zero, Nat.add_sub_cancel] at hlast
      have hstep := congrFun (aeval_pathMat_fibPoly_recurrence (m + 2) (m + 1) (rowOf v ⟨0, hn⟩)) c
      rw [Pi.add_apply, ← rowOf_ker_toggle hn hv (m + 1) (by omega),
        ← rowOf_ker_toggle hn hv m (by omega)] at hstep
      rw [hstep]
      exact hlast

private lemma extRows_mem_ker {n : ℕ} {w : Fin n → ZMod 2}
    (hw : (aeval (pathMat n) (fibPoly (n + 1))).mulVec w = 0) :
    (toggleMatrix n).mulVec (extRows n w) = 0 := by
  ext ⟨r, c⟩
  rw [toggleMatrix_mulVec_apply, Pi.zero_apply]
  have hrow : rowOf (extRows n w) r = (aeval (pathMat n) (fibPoly (r.val + 1))).mulVec w := by
    ext c'; rfl
  rw [hrow]
  by_cases hr0 : 0 < r.val
  · rw [dif_pos hr0]
    have hprev : extRows n w (⟨r.val - 1, by omega⟩, c) =
        (aeval (pathMat n) (fibPoly r.val)).mulVec w c := by
      simp [extRows, Nat.sub_add_cancel hr0]
    rw [hprev]
    have hrec := congrFun (aeval_pathMat_fibPoly_recurrence n r.val w) c
    rw [Pi.add_apply] at hrec
    rw [← hrec]
    by_cases hr1 : r.val + 1 < n
    · rw [dif_pos hr1]
      change (aeval (pathMat n) (fibPoly (r.val + 2))).mulVec w c +
        (aeval (pathMat n) (fibPoly (r.val + 2))).mulVec w c = 0
      exact CharTwo.add_self_eq_zero _
    · rw [dif_neg hr1, add_zero]
      have heq : r.val + 2 = n + 1 := by omega
      rw [heq, hw, Pi.zero_apply]
  · rw [dif_neg hr0, add_zero]
    have hr_eq : r.val = 0 := by omega
    rw [hr_eq, zero_add, fibPoly_one, map_one, Matrix.one_mulVec]
    by_cases hr1 : 1 < n
    · rw [dif_pos (by omega)]
      have hfib2 : fibPoly 2 = X + 1 := by
        simpa [fibPoly_one, fibPoly_zero] using fibPoly_add_two 0
      change (pathMat n + 1).mulVec w c +
        (aeval (pathMat n) (fibPoly (1 + 1))).mulVec w c = 0
      rw [hfib2, map_add, aeval_X, map_one]
      exact CharTwo.add_self_eq_zero _
    · rw [dif_neg (by omega), add_zero]
      have hn1 : n = 1 := by omega
      have hfib2 : fibPoly (n + 1) = X + 1 := by
        rw [hn1]; simpa [fibPoly_one, fibPoly_zero] using fibPoly_add_two 0
      rw [hfib2, map_add, aeval_X, map_one] at hw
      exact congrFun hw c

private noncomputable def kerToggleEquiv {n : ℕ} (hn : 0 < n) :
    LinearMap.ker (toggleMatrix n).toLin' ≃ₗ[ZMod 2]
      LinearMap.ker (aeval (pathMat n) (fibPoly (n + 1))).toLin' where
  toFun v := ⟨rowOf v.1 ⟨0, hn⟩, ker_toggle_top_row_mem hn v.2⟩
  invFun w := ⟨extRows n w.1, extRows_mem_ker w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext ⟨r, c⟩
    exact (congrFun (rowOf_ker_toggle hn v.2 r.val r.isLt) c).symm
  right_inv w := by
    ext c
    simp [rowOf, extRows, fibPoly_one]

/-! ### Cyclic basis for `pathMat n` and exact kernel dimension formula -/

private def stdBasis {n : ℕ} (k : Fin n) : Fin n → ZMod 2 :=
  fun i => if i = k then 1 else 0

private lemma aeval_pathMat_chebPoly_e0 {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, (aeval (pathMat n) (chebPoly (k + 1))).mulVec (stdBasis ⟨0, hn⟩) =
      if h : k < n then stdBasis ⟨k, h⟩ else
        if k = n then 0 else (aeval (pathMat n) (chebPoly (k + 1))).mulVec (stdBasis ⟨0, hn⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hkn : k < n
    · rw [dif_pos hkn]
      match k with
      | 0 => simp [chebPoly]
      | 1 =>
        ext i
        have hcheb2 : chebPoly 2 = X := by simp [chebPoly]
        rw [hcheb2, aeval_X, pathMat_mulVec_apply]
        by_cases hi1 : i.val = 1
        · have hi_eq : i = ⟨1, hkn⟩ := Fin.ext hi1
          simp [hi_eq, stdBasis]
        · have hne : i ≠ ⟨1, hkn⟩ := fun h => hi1 (congrArg Fin.val h)
          rw [show stdBasis ⟨1, hkn⟩ i = 0 by simp [stdBasis, hne]]
          split_ifs with h1 h2
          · simp [stdBasis, Fin.ext_iff]; omega
          · simp [stdBasis, Fin.ext_iff]; omega
          · simp [stdBasis, Fin.ext_iff]
          · simp
      | m + 2 =>
        have hcheb : chebPoly (m + 3) = X * chebPoly (m + 2) + chebPoly (m + 1) := rfl
        rw [hcheb, map_add, map_mul, aeval_X, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        have hm1 := ih (m + 1) (by omega)
        have hm0 := ih m (by omega)
        rw [dif_pos (by omega)] at hm1 hm0
        rw [hm1, hm0]
        ext i
        rw [Pi.add_apply, pathMat_mulVec_apply]
        by_cases hi : i.val = m + 2
        · have hi_eq : i = ⟨m + 2, hkn⟩ := Fin.ext hi
          subst hi_eq
          simp [stdBasis, Fin.ext_iff]
        · have hne : i ≠ ⟨m + 2, hkn⟩ := fun h => hi (congrArg Fin.val h)
          rw [show stdBasis ⟨m + 2, hkn⟩ i = 0 by simp [stdBasis, hne]]
          by_cases him : i.val = m
          · have hm_lt : m < n := by omega
            have hi_eq : i = ⟨m, hm_lt⟩ := Fin.ext him
            subst hi_eq
            have hlt : m + 1 < n := by omega
            simp only [stdBasis, dif_pos hlt, ite_true, Fin.ext_iff]
            split_ifs <;> first | omega | decide
          · have hm_lt : m < n := by omega
            have hne_m : i ≠ ⟨m, hm_lt⟩ := fun h => him (congrArg Fin.val h)
            rw [show stdBasis ⟨m, hm_lt⟩ i = 0 by simp [stdBasis, hne_m], add_zero]
            split_ifs with h1 h2 h3
            · have hne1 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨i.val + 1, h2⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [stdBasis, hne1, hne2]
            · have hne1 : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [stdBasis, hne1]
            · have hne2 : (⟨i.val + 1, h3⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [stdBasis, hne2]
            · simp
    · rw [dif_neg hkn]
      by_cases heq : k = n
      · rw [if_pos heq]
        subst heq
        cases k with
        | zero => omega
        | succ m =>
          cases m with
          | zero =>
            ext i
            have hcheb2 : chebPoly 2 = X := by simp [chebPoly]
            rw [hcheb2, aeval_X, pathMat_mulVec_apply]
            simp
          | succ m =>
            have hcheb : chebPoly (m + 3) = X * chebPoly (m + 2) + chebPoly (m + 1) := rfl
            rw [hcheb, map_add, map_mul, aeval_X, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
            have hm1 := ih (m + 1) (by omega)
            have hm0 := ih m (by omega)
            rw [dif_pos (by omega)] at hm1 hm0
            rw [hm1, hm0]
            ext i
            rw [Pi.add_apply, Pi.zero_apply, pathMat_mulVec_apply]
            by_cases him : i.val = m
            · have hm_lt : m < m + 2 := by omega
              have hi_eq : i = ⟨m, hm_lt⟩ := Fin.ext him
              subst hi_eq
              have hlt : m + 1 < m + 2 := by omega
              simp only [stdBasis, dif_pos hlt, ite_true, Fin.ext_iff]
              split_ifs <;> first | omega | decide
            · have hm_lt : m < m + 2 := by omega
              have hne_m : i ≠ ⟨m, hm_lt⟩ := fun h => him (congrArg Fin.val h)
              rw [show stdBasis ⟨m, hm_lt⟩ i = 0 by simp [stdBasis, hne_m], add_zero]
              split_ifs with h1 h2 h3
              · have hne1 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hne2 : (⟨i.val + 1, h2⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp [stdBasis, hne1, hne2]
              · have hne1 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp [stdBasis, hne1]
              · have hne2 : (⟨i.val + 1, h3⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp [stdBasis, hne2]
              · simp
      · rw [if_neg heq]

private lemma aeval_pathMat_chebPoly_lt {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (aeval (pathMat n) (chebPoly (k.val + 1))).mulVec (stdBasis ⟨0, hn⟩) = stdBasis k := by
  have h := aeval_pathMat_chebPoly_e0 hn k.val
  rw [dif_pos k.isLt] at h
  exact h

private lemma aeval_pathMat_chebPoly_eq_zero {n : ℕ} (hn : 0 < n) :
    (aeval (pathMat n) (chebPoly (n + 1))).mulVec (stdBasis ⟨0, hn⟩) = 0 := by
  have h := aeval_pathMat_chebPoly_e0 hn n
  rw [dif_neg (lt_irrefl n), if_pos rfl] at h
  exact h

private lemma aeval_pathMat_X_pow_e0 {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k < n),
      ((aeval (pathMat n) (X ^ k : Poly)).mulVec (stdBasis ⟨0, hn⟩) ⟨k, hk⟩ = 1 ∧
        ∀ j : Fin n, k < j.val →
          (aeval (pathMat n) (X ^ k : Poly)).mulVec (stdBasis ⟨0, hn⟩) j = 0) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by simp [stdBasis], fun j hj => ?_⟩
    have hne : j ≠ ⟨0, hn⟩ := fun h => by subst h; simp at hj
    simp [stdBasis, hne]
  | succ k ih =>
    intro hk
    obtain ⟨ih_eq, ih_gt⟩ := ih (by omega)
    have hpow : (aeval (pathMat n) (X ^ (k + 1) : Poly)).mulVec (stdBasis ⟨0, hn⟩) =
        (pathMat n).mulVec ((aeval (pathMat n) (X ^ k : Poly)).mulVec (stdBasis ⟨0, hn⟩)) := by
      rw [pow_succ', map_mul, aeval_X, Matrix.mulVec_mulVec]
    constructor
    · rw [hpow, pathMat_mulVec_apply, dif_pos (Nat.succ_pos k)]
      simp only [Nat.add_sub_cancel, ih_eq]
      split_ifs with hlt
      · rw [ih_gt ⟨k + 2, hlt⟩ (show k < k + 2 by omega), add_zero]
      · simp
    · intro j hj
      rw [hpow, pathMat_mulVec_apply]
      split_ifs with h1 h2
      · rw [ih_gt ⟨j.val - 1, by omega⟩ (show k < j.val - 1 by omega),
          ih_gt ⟨j.val + 1, h2⟩ (show k < j.val + 1 by omega), add_zero]
      · rw [ih_gt ⟨j.val - 1, by omega⟩ (show k < j.val - 1 by omega), add_zero]
      · omega
      · omega

private lemma aeval_pathMat_eq_zero_of_natDegree_lt {n : ℕ} (hn : 0 < n) {r : Poly}
    (hdeg : r.natDegree < n)
    (h0 : (aeval (pathMat n) r).mulVec (stdBasis ⟨0, hn⟩) = 0) : r = 0 := by
  by_contra hne
  set k := r.natDegree
  have hk : k < n := hdeg
  have hsum : r = ∑ i ∈ Finset.range (k + 1), C (r.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow r
  have heval := congrFun h0 ⟨k, hk⟩
  rw [Pi.zero_apply] at heval
  rw [hsum, map_sum, Matrix.sum_mulVec] at heval
  simp only [Finset.sum_apply, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at heval
  -- Split off i = k
  rw [Finset.sum_range_succ] at heval
  have hlow : ∀ i ∈ Finset.range k,
      r.coeff i * (aeval (pathMat n) (X ^ i : Poly)).mulVec (stdBasis ⟨0, hn⟩) ⟨k, hk⟩ = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [(aeval_pathMat_X_pow_e0 hn i (by omega)).2 ⟨k, hk⟩ hi, mul_zero]
  rw [Finset.sum_eq_zero hlow, zero_add] at heval
  rw [(aeval_pathMat_X_pow_e0 hn k hk).1, mul_one] at heval
  have hlc : r.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  exact hlc heval

private lemma aeval_pathMat_surj {n : ℕ} (hn : 0 < n) (w : Fin n → ZMod 2) :
    ∃ r : Poly, r.natDegree < n ∧
      (aeval (pathMat n) r).mulVec (stdBasis ⟨0, hn⟩) = w := by
  let r : Poly := ∑ k : Fin n, C (w k) * chebPoly (k.val + 1)
  refine ⟨r, ?_, ?_⟩
  · refine natDegree_sum_lt Finset.univ _ hn fun k _ => ?_
    by_cases hwk : w k = 0
    · simp [hwk, hn]
    · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, chebPoly_natDegree]
      exact k.isLt
  · simp only [r, map_sum, Matrix.sum_mulVec]
    ext i
    simp only [Finset.sum_apply, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      aeval_pathMat_chebPoly_lt hn]
    rw [Finset.sum_eq_single i]
    · simp [stdBasis]
    · intro k _ hne; simp [stdBasis, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ i) h

private lemma finrank_ker_aeval_pathMat {n : ℕ} (hn : 0 < n) {f D F Q : Poly} {d : ℕ}
    (hD_ne : D ≠ 0) (hQ_ne : Q ≠ 0) (hF : f = D * F) (hQ : chebPoly (n + 1) = D * Q)
    (hQ_deg : d + Q.natDegree = n) (hcop : IsCoprime F Q) :
    Module.finrank (ZMod 2) (LinearMap.ker (aeval (pathMat n) f).toLin') = d := by
  have hg_ne : chebPoly (n + 1) ≠ 0 := chebPoly_ne_zero n
  have hg_deg : (chebPoly (n + 1)).natDegree = n := chebPoly_natDegree n
  let polyOf : (Fin d → ZMod 2) →ₗ[ZMod 2] Poly :=
    { toFun := fun c => ∑ i : Fin d, C (c i) * X ^ i.val
      map_add' := fun c1 c2 => by simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun a c => by
        simp [Finset.mul_sum, Polynomial.smul_eq_C_mul, mul_assoc] }
  have hpolyOf_deg : ∀ c : Fin d → ZMod 2, polyOf c ≠ 0 → (polyOf c).natDegree < d := by
    intro c hc
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      apply hc
      simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    change (∑ i : Fin d, C (c i) * X ^ i.val).natDegree < d
    refine natDegree_sum_lt Finset.univ (fun i : Fin d => C (c i) * X ^ i.val) hd_pos fun i _ => ?_
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    exact i.isLt
  have hpolyOf_coeff : ∀ (c : Fin d → ZMod 2) (i : Fin d), (polyOf c).coeff i.val = c i := by
    intro c i
    simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  let toKer : (Fin d → ZMod 2) →ₗ[ZMod 2] LinearMap.ker (aeval (pathMat n) f).toLin' :=
    { toFun := fun c =>
        ⟨(aeval (pathMat n) (Q * polyOf c)).mulVec (stdBasis ⟨0, hn⟩), by
          change (aeval (pathMat n) f).mulVec
            ((aeval (pathMat n) (Q * polyOf c)).mulVec (stdBasis ⟨0, hn⟩)) = 0
          rw [Matrix.mulVec_mulVec, ← map_mul]
          have heq : f * (Q * polyOf c) = (F * polyOf c) * chebPoly (n + 1) := by
            rw [hF, hQ]; ring
          rw [heq, map_mul, ← Matrix.mulVec_mulVec, aeval_pathMat_chebPoly_eq_zero hn,
            Matrix.mulVec_zero]⟩
      map_add' := fun c1 c2 => by
        ext j; simp [mul_add, Matrix.add_mulVec]
      map_smul' := fun a c => by
        ext j
        simp [map_smul, Matrix.smul_mulVec] }
  have hinj : Function.Injective toKer := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hv : (aeval (pathMat n) (Q * polyOf c)).mulVec (stdBasis ⟨0, hn⟩) = 0 :=
      congrArg Subtype.val hc
    have hQp0 : Q * polyOf c = 0 := by
      by_cases hp : polyOf c = 0
      · rw [hp, mul_zero]
      · have hdeg : (Q * polyOf c).natDegree < n := by
          rw [Polynomial.natDegree_mul hQ_ne hp]
          have := hpolyOf_deg c hp
          omega
        exact aeval_pathMat_eq_zero_of_natDegree_lt hn hdeg hv
    have hp0 : polyOf c = 0 := (mul_eq_zero.mp hQp0).resolve_left hQ_ne
    ext i
    rw [← hpolyOf_coeff c i, hp0, Polynomial.coeff_zero, Pi.zero_apply]
  have hsurj : Function.Surjective toKer := by
    rintro ⟨w, hw⟩
    obtain ⟨r, hr_deg, rfl⟩ := aeval_pathMat_surj hn w
    change (aeval (pathMat n) f).mulVec
      ((aeval (pathMat n) r).mulVec (stdBasis ⟨0, hn⟩)) = 0 at hw
    rw [Matrix.mulVec_mulVec, ← map_mul] at hw
    have hg_dvd : chebPoly (n + 1) ∣ f * r := by
      have hdiv := Polynomial.modByMonic_add_div (f * r) (chebPoly (n + 1))
      set rem := (f * r) %ₘ chebPoly (n + 1)
      have hrem_zero : (aeval (pathMat n) rem).mulVec (stdBasis ⟨0, hn⟩) = 0 := by
        have h1 : (aeval (pathMat n) (rem + ((f * r) /ₘ chebPoly (n + 1)) * chebPoly (n + 1))).mulVec
            (stdBasis ⟨0, hn⟩) = 0 := by
          rw [mul_comm ((f * r) /ₘ chebPoly (n + 1)) (chebPoly (n + 1)), hdiv]; exact hw
        rw [map_add, Matrix.add_mulVec, map_mul, ← Matrix.mulVec_mulVec,
          aeval_pathMat_chebPoly_eq_zero hn, Matrix.mulVec_zero, add_zero] at h1
        exact h1
      have hrem_eq0 : rem = 0 := by
        by_cases hne : rem = 0
        · exact hne
        · have hdeg : rem.natDegree < n := by
            rw [← hg_deg]
            have hlt := Polynomial.degree_modByMonic_lt (f * r) (chebPoly_monic n)
            rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hg_ne] at hlt
            exact WithBot.coe_lt_coe.mp hlt
          exact aeval_pathMat_eq_zero_of_natDegree_lt hn hdeg hrem_zero
      exact ⟨(f * r) /ₘ chebPoly (n + 1), by rw [hrem_eq0, zero_add] at hdiv; exact hdiv.symm⟩
    have hQ_dvd : Q ∣ r := by
      have hQF : Q ∣ F * r := by
        obtain ⟨t, ht⟩ := hg_dvd
        refine ⟨t, ?_⟩
        apply mul_left_cancel₀ hD_ne
        calc
          D * (F * r) = (D * F) * r := by ring
          _ = f * r := by rw [← hF]
          _ = chebPoly (n + 1) * t := ht
          _ = D * (Q * t) := by rw [hQ]; ring
      exact hcop.symm.dvd_of_dvd_mul_left hQF
    obtain ⟨p, rfl⟩ := hQ_dvd
    have hp_eq : p = polyOf (fun i : Fin d => p.coeff i.val) := by
      by_cases hp0 : p = 0
      · subst hp0
        simp [polyOf]
      · have hp_deg : p.natDegree < d := by
          rw [Polynomial.natDegree_mul hQ_ne hp0] at hr_deg
          omega
        have hsum := Polynomial.as_sum_range_C_mul_X_pow' p (n := d) hp_deg
        conv_lhs => rw [hsum]
        exact (Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) d).symm
    refine ⟨fun i : Fin d => p.coeff i.val, ?_⟩
    apply Subtype.ext
    change (aeval (pathMat n) (Q * polyOf (fun i : Fin d => p.coeff i.val))).mulVec
      (stdBasis ⟨0, hn⟩) = (aeval (pathMat n) (Q * p)).mulVec (stdBasis ⟨0, hn⟩)
    rw [← hp_eq]
  have heq := LinearEquiv.ofBijective toKer ⟨hinj, hsurj⟩
  rw [← LinearEquiv.finrank_eq heq, Module.finrank_fin_fun]

private lemma nullity_eq_gcd_natDegree {n : ℕ} (hn : 0 < n) :
    nullity n = (EuclideanDomain.gcd (fibPoly (n + 1)) (chebPoly (n + 1))).natDegree := by
  unfold nullity
  rw [LinearEquiv.finrank_eq (kerToggleEquiv hn)]
  set f := fibPoly (n + 1)
  set g := chebPoly (n + 1)
  set D := EuclideanDomain.gcd f g
  have hg_ne : g ≠ 0 := chebPoly_ne_zero n
  have hg_deg : g.natDegree = n := chebPoly_natDegree n
  have hDf : D ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hDg : D ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hD_ne : D ≠ 0 := fun h0 => hg_ne (by rw [h0, zero_dvd_iff] at hDg; exact hDg)
  obtain ⟨F, hF⟩ := hDf
  obtain ⟨Q, hQ⟩ := hDg
  have hQ_ne : Q ≠ 0 := fun h0 => hg_ne (by rw [hQ, h0, mul_zero])
  have hQ_deg : D.natDegree + Q.natDegree = n := by
    have := Polynomial.natDegree_mul hD_ne hQ_ne
    rw [← hQ, hg_deg] at this
    exact this.symm
  have hcop : IsCoprime F Q := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    apply mul_left_cancel₀ hD_ne
    calc
      D * (EuclideanDomain.gcdA f g * F + EuclideanDomain.gcdB f g * Q)
          = EuclideanDomain.gcdA f g * (D * F) + EuclideanDomain.gcdB f g * (D * Q) := by ring
      _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by
            rw [← hF, ← hQ]; ring
      _ = D := hbez.symm
      _ = D * 1 := (mul_one D).symm
  exact finrank_ker_aeval_pathMat hn hD_ne hQ_ne hF hQ hQ_deg hcop

/-! ### Stage 2: Algebraic identities for `chebPoly` over `ZMod 2` -/

private lemma chebPoly_add (a : ℕ) : ∀ b : ℕ, 1 ≤ b →
    chebPoly (a + b) = chebPoly (a + 1) * chebPoly b + chebPoly a * chebPoly (b - 1) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    match b with
    | 0 => omega
    | 1 => simp [chebPoly]
    | 2 =>
      have h2 : chebPoly 2 = X := by simp [chebPoly]
      have h1 : chebPoly (2 - 1) = 1 := rfl
      rw [h2, h1, chebPoly, mul_comm X, mul_one]
    | m + 3 =>
      have hrec : chebPoly (a + (m + 3)) =
          X * chebPoly (a + (m + 2)) + chebPoly (a + (m + 1)) := by
        rw [show a + (m + 3) = (a + m + 1) + 2 by omega, chebPoly,
          show a + m + 1 + 1 = a + (m + 2) by omega,
          show a + m + 1 = a + (m + 1) by omega]
      rw [hrec, ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      rw [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 1 - 1 = m by omega]
      have h1 : chebPoly (m + 3) = X * chebPoly (m + 2) + chebPoly (m + 1) := rfl
      have h2 : chebPoly (m + 2) = X * chebPoly (m + 1) + chebPoly m := rfl
      rw [h1, h2]
      ring

private lemma chebPoly_two_mul (m : ℕ) : chebPoly (2 * m) = X * (chebPoly m) ^ 2 := by
  cases m with
  | zero => simp [chebPoly]
  | succ m =>
    have h := chebPoly_add (m + 1) (m + 1) (by omega)
    rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, Nat.add_sub_cancel] at h
    rw [h]
    have hrec : chebPoly (m + 2) + chebPoly m = X * chebPoly (m + 1) := by
      have : chebPoly (m + 2) = X * chebPoly (m + 1) + chebPoly m := rfl
      rw [this, add_assoc, poly_add_self, add_zero]
    calc
      chebPoly (m + 2) * chebPoly (m + 1) + chebPoly (m + 1) * chebPoly m
          = (chebPoly (m + 2) + chebPoly m) * chebPoly (m + 1) := by ring
      _ = X * chebPoly (m + 1) * chebPoly (m + 1) := by rw [hrec]
      _ = X * (chebPoly (m + 1)) ^ 2 := by ring

private lemma chebPoly_two_pow_mul (a b : ℕ) :
    chebPoly (2 ^ a * b) = X ^ (2 ^ a - 1) * (chebPoly b) ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, chebPoly_two_mul, ih, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    rw [← pow_succ', show (2 ^ a - 1) * 2 + 1 = 2 * 2 ^ a - 1 by omega,
      show 2 ^ a * 2 = 2 * 2 ^ a by ring]

private noncomputable def hPoly (k : ℕ) : Poly :=
  chebPoly (k + 1) + chebPoly k

private lemma chebPoly_two_mul_add_one (k : ℕ) :
    chebPoly (2 * k + 1) = (hPoly k) ^ 2 := by
  have h := chebPoly_add k (k + 1) (by omega)
  rw [show k + (k + 1) = 2 * k + 1 by omega, Nat.add_sub_cancel] at h
  rw [h, hPoly, poly_add_sq]
  ring

private lemma isCoprime_chebPoly_succ (m : ℕ) :
    IsCoprime (chebPoly (m + 1)) (chebPoly m) := by
  induction m with
  | zero =>
    refine ⟨1, 0, by simp [chebPoly]⟩
  | succ m ih =>
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨v, u + v * X, ?_⟩
    have hrec : chebPoly (m + 2) = X * chebPoly (m + 1) + chebPoly m := rfl
    rw [hrec]
    calc
      v * (X * chebPoly (m + 1) + chebPoly m) + (u + v * X) * chebPoly (m + 1)
          = (v * X * chebPoly (m + 1) + v * X * chebPoly (m + 1)) +
            (u * chebPoly (m + 1) + v * chebPoly m) := by ring
      _ = 1 := by rw [poly_add_self, zero_add, huv]

private lemma deriv_chebPoly_even (k : ℕ) :
    Polynomial.derivative (chebPoly (2 * k)) = (chebPoly k) ^ 2 := by
  rw [chebPoly_two_mul, Polynomial.derivative_mul, Polynomial.derivative_X,
    one_mul, poly_deriv_sq, mul_zero, add_zero]

private lemma deriv_chebPoly_odd (k : ℕ) :
    Polynomial.derivative (chebPoly (2 * k + 1)) = 0 := by
  rw [chebPoly_two_mul_add_one, poly_deriv_sq]

private lemma isCoprime_hPoly_deriv (k : ℕ) :
    IsCoprime (hPoly k) (Polynomial.derivative (hPoly k)) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2j : j + j = 2 * j := by ring
    rw [h2j]
    have hd : Polynomial.derivative (hPoly (2 * j)) = (chebPoly j) ^ 2 := by
      rw [hPoly, map_add, deriv_chebPoly_odd, deriv_chebPoly_even, zero_add]
    have hh : hPoly (2 * j) = (chebPoly (j + 1)) ^ 2 + (X + 1) * (chebPoly j) ^ 2 := by
      rw [hPoly, chebPoly_two_mul_add_one, hPoly, poly_add_sq, chebPoly_two_mul]
      ring
    rw [hd, hh]
    have hcop : IsCoprime ((chebPoly (j + 1)) ^ 2) ((chebPoly j) ^ 2) :=
      (isCoprime_chebPoly_succ j).pow
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨u, v - u * (X + 1), by rw [← huv]; ring⟩
  · have hd : Polynomial.derivative (hPoly (2 * j + 1)) = (chebPoly (j + 1)) ^ 2 := by
      rw [hPoly, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, map_add,
        deriv_chebPoly_even, deriv_chebPoly_odd, add_zero]
    have hh : hPoly (2 * j + 1) = (chebPoly j) ^ 2 + (X + 1) * (chebPoly (j + 1)) ^ 2 := by
      rw [hPoly, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, chebPoly_two_mul,
        chebPoly_two_mul_add_one, hPoly, poly_add_sq]
      ring
    rw [hd, hh]
    have hcop : IsCoprime ((chebPoly j) ^ 2) ((chebPoly (j + 1)) ^ 2) :=
      (isCoprime_chebPoly_succ j).symm.pow
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨u, v - u * (X + 1), by rw [← huv]; ring⟩

private lemma squarefree_hPoly (k : ℕ) : Squarefree (hPoly k) := by
  intro q hq
  obtain ⟨r, hr⟩ := hq
  have hqd : q ∣ hPoly k := ⟨q * r, by rw [hr]; ring⟩
  have hqderiv : q ∣ Polynomial.derivative (hPoly k) := by
    rw [hr, ← sq, Polynomial.derivative_mul, poly_deriv_sq, zero_mul, zero_add]
    exact ⟨q * Polynomial.derivative r, by ring⟩
  exact (isCoprime_hPoly_deriv k).isUnit_of_dvd' hqd hqderiv

private lemma chebPoly_eval_zero (m : ℕ) :
    (chebPoly m).eval 0 = if m % 2 = 0 then 0 else 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebPoly]
    | 1 => simp [chebPoly]
    | m + 2 =>
      rw [chebPoly, eval_add, eval_mul, eval_X, zero_mul, zero_add, ih m (by omega)]
      simp [show (m + 2) % 2 = m % 2 by omega]

private lemma chebPoly_eval_one (m : ℕ) :
    (chebPoly m).eval 1 = if m % 3 = 0 then 0 else 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebPoly]
    | 1 => simp [chebPoly]
    | 2 => simp [chebPoly]
    | m + 3 =>
      have h1 : (chebPoly (m + 3)).eval 1 = (chebPoly (m + 2)).eval 1 + (chebPoly (m + 1)).eval 1 := by
        simp [chebPoly]
      have h2 : (chebPoly (m + 2)).eval 1 = (chebPoly (m + 1)).eval 1 + (chebPoly m).eval 1 := by
        simp [chebPoly]
      rw [h1, h2, add_right_comm, CharTwo.add_self_eq_zero, zero_add, ih m (by omega)]
      simp [show (m + 3) % 3 = m % 3 by omega]

private lemma hPoly_eval_zero (k : ℕ) : (hPoly k).eval 0 = 1 := by
  have hsq : ((hPoly k).eval 0) ^ 2 = 1 := by
    rw [← eval_pow, ← chebPoly_two_mul_add_one, chebPoly_eval_zero]
    simp
  have : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
  exact this _ hsq

private lemma hPoly_eval_one_eq_zero_iff (k : ℕ) :
    (hPoly k).eval 1 = 0 ↔ 3 ∣ (2 * k + 1) := by
  have hsq : ((hPoly k).eval 1) ^ 2 = if (2 * k + 1) % 3 = 0 then 0 else 1 := by
    rw [← eval_pow, ← chebPoly_two_mul_add_one, chebPoly_eval_one]
  constructor
  · intro h0
    rw [h0] at hsq
    norm_num at hsq
    exact Nat.dvd_of_mod_eq_zero hsq
  · intro hd
    have hm : (2 * k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [if_pos hm] at hsq
    have : ∀ x : ZMod 2, x ^ 2 = 0 → x = 0 := by decide
    exact this _ hsq

/-! ### Stage 3: Exact formula for `nullity n` via `D = gcd h0 (shift h0)` -/

private lemma isCoprime_X_of_eval_zero {p : Poly} (h : p.eval 0 = 1) :
    IsCoprime (X : Poly) p := by
  have hdiv : p - C (p.eval 0) = X * (p /ₘ X) := by
    have := Polynomial.modByMonic_add_div p X
    rw [Polynomial.modByMonic_X] at this
    calc
      p - C (p.eval 0) = (C (p.eval 0) + X * (p /ₘ X)) - C (p.eval 0) := by rw [this]
      _ = X * (p /ₘ X) := by ring
  refine ⟨-(p /ₘ X), 1, ?_⟩
  rw [one_mul, neg_mul, mul_comm (p /ₘ X) X, add_comm, ← sub_eq_add_neg, ← hdiv, h, map_one]
  ring

private lemma isCoprime_X_add_one_of_eval_one {p : Poly} (h : p.eval 1 = 1) :
    IsCoprime (X + 1 : Poly) p := by
  have h0 : (shift p).eval 0 = 1 := by rw [shift_eval, zero_add]; exact h
  obtain ⟨u, v, huv⟩ := isCoprime_X_of_eval_zero h0
  refine ⟨shift u, shift v, ?_⟩
  have := congrArg shift huv
  rw [shift_add, shift_mul, shift_mul, shift_X, shift_shift, shift_one] at this
  exact this

private lemma isCoprime_X_X_add_one : IsCoprime (X : Poly) (X + 1 : Poly) :=
  ⟨1, 1, by rw [one_mul, one_mul, ← add_assoc, poly_add_self, zero_add]⟩

private lemma gcd_natDegree_mul_coprime {A B C D : Poly}
    (hAD : IsCoprime A D) (hBC : IsCoprime B C)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (EuclideanDomain.gcd (A * B) (C * D)).natDegree =
      (EuclideanDomain.gcd A C).natDegree + (EuclideanDomain.gcd B D).natDegree := by
  have hg1 : EuclideanDomain.gcd A C ≠ 0 := fun h => hA (by
    have := EuclideanDomain.gcd_dvd_left A C; rw [h, zero_dvd_iff] at this; exact this)
  have hg2 : EuclideanDomain.gcd B D ≠ 0 := fun h => hB (by
    have := EuclideanDomain.gcd_dvd_left B D; rw [h, zero_dvd_iff] at this; exact this)
  have hassoc : Associated (EuclideanDomain.gcd (A * B) (C * D))
      (EuclideanDomain.gcd A C * EuclideanDomain.gcd B D) := by
    apply associated_of_dvd_dvd
    · -- gcd(AB, CD) ∣ gcd(A,C) * gcd(B,D)
      have h1 : EuclideanDomain.gcd (A * B) (C * D) ∣ A * B := EuclideanDomain.gcd_dvd_left _ _
      have h2 : EuclideanDomain.gcd (A * B) (C * D) ∣ C * D := EuclideanDomain.gcd_dvd_right _ _
      have hAC := EuclideanDomain.gcd_eq_gcd_ab A C
      have hBD := EuclideanDomain.gcd_eq_gcd_ab B D
      obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left A C
      obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_right A C
      obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_left B D
      obtain ⟨d, hd⟩ := EuclideanDomain.gcd_dvd_right B D
      have hcop_ac : IsCoprime a c := by
        refine ⟨EuclideanDomain.gcdA A C, EuclideanDomain.gcdB A C, ?_⟩
        apply mul_left_cancel₀ hg1
        calc
          EuclideanDomain.gcd A C * (EuclideanDomain.gcdA A C * a + EuclideanDomain.gcdB A C * c)
              = (EuclideanDomain.gcd A C * a) * EuclideanDomain.gcdA A C +
                (EuclideanDomain.gcd A C * c) * EuclideanDomain.gcdB A C := by ring
          _ = A * EuclideanDomain.gcdA A C + C * EuclideanDomain.gcdB A C := by rw [← ha, ← hc]
          _ = EuclideanDomain.gcd A C * 1 := by rw [← hAC, mul_one]
      have hcop_bd : IsCoprime b d := by
        refine ⟨EuclideanDomain.gcdA B D, EuclideanDomain.gcdB B D, ?_⟩
        apply mul_left_cancel₀ hg2
        calc
          EuclideanDomain.gcd B D * (EuclideanDomain.gcdA B D * b + EuclideanDomain.gcdB B D * d)
              = (EuclideanDomain.gcd B D * b) * EuclideanDomain.gcdA B D +
                (EuclideanDomain.gcd B D * d) * EuclideanDomain.gcdB B D := by ring
          _ = B * EuclideanDomain.gcdA B D + D * EuclideanDomain.gcdB B D := by rw [← hb, ← hd]
          _ = EuclideanDomain.gcd B D * 1 := by rw [← hBD, mul_one]
      have hcop_ad : IsCoprime a d :=
        (hd ▸ (ha ▸ hAD).of_mul_left_right).of_mul_right_right
      have hcop_bc : IsCoprime b c :=
        (hc ▸ (hb ▸ hBC).of_mul_left_right).of_mul_right_right
      have hcop_abcd : IsCoprime (a * b) (c * d) :=
        (hcop_ac.mul_right hcop_ad).mul_left (hcop_bc.mul_right hcop_bd)
      obtain ⟨x, y, hxy⟩ := hcop_abcd
      have hG12 : EuclideanDomain.gcd A C * EuclideanDomain.gcd B D =
          (A * B) * x + (C * D) * y := by
        calc
          EuclideanDomain.gcd A C * EuclideanDomain.gcd B D
              = EuclideanDomain.gcd A C * EuclideanDomain.gcd B D * (x * (a * b) + y * (c * d)) := by
                rw [hxy, mul_one]
          _ = ((EuclideanDomain.gcd A C * a) * (EuclideanDomain.gcd B D * b)) * x +
              ((EuclideanDomain.gcd A C * c) * (EuclideanDomain.gcd B D * d)) * y := by ring
          _ = (A * B) * x + (C * D) * y := by rw [← ha, ← hb, ← hc, ← hd]
      rw [hG12]
      exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
    · exact EuclideanDomain.dvd_gcd
        (mul_dvd_mul (EuclideanDomain.gcd_dvd_left A C) (EuclideanDomain.gcd_dvd_left B D))
        (mul_dvd_mul (EuclideanDomain.gcd_dvd_right A C) (EuclideanDomain.gcd_dvd_right B D))
  rw [poly_eq_of_associated hassoc, Polynomial.natDegree_mul hg1 hg2]

private lemma gcd_pow_eq (p q : Poly) (e : ℕ) (hp : p ≠ 0) :
    (EuclideanDomain.gcd (p ^ e) (q ^ e)).natDegree = e * (EuclideanDomain.gcd p q).natDegree := by
  set G := EuclideanDomain.gcd p q
  have hG_dvd_p : G ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hG_dvd_q : G ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hG_ne : G ≠ 0 := fun h => hp (by rw [h, zero_dvd_iff] at hG_dvd_p; exact hG_dvd_p)
  obtain ⟨a, ha⟩ := hG_dvd_p
  obtain ⟨b, hb⟩ := hG_dvd_q
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hG_ne
    calc
      G * (EuclideanDomain.gcdA p q * a + EuclideanDomain.gcdB p q * b)
          = (G * a) * EuclideanDomain.gcdA p q + (G * b) * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← ha, ← hb]
      _ = G * 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab p q, mul_one]
  have hcop_e : IsCoprime (a ^ e) (b ^ e) := hcop.pow
  obtain ⟨x, y, hxy⟩ := hcop_e
  have hassoc : Associated (EuclideanDomain.gcd (p ^ e) (q ^ e)) (G ^ e) := by
    apply associated_of_dvd_dvd
    · have hGe : G ^ e = p ^ e * x + q ^ e * y := by
        calc
          G ^ e = G ^ e * (x * a ^ e + y * b ^ e) := by rw [hxy, mul_one]
          _ = (G * a) ^ e * x + (G * b) ^ e * y := by rw [mul_pow, mul_pow]; ring
          _ = p ^ e * x + q ^ e * y := by rw [← ha, ← hb]
      rw [hGe]
      exact dvd_add
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) x)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) y)
    · exact EuclideanDomain.dvd_gcd
        (pow_dvd_pow_of_dvd (EuclideanDomain.gcd_dvd_left p q) e)
        (pow_dvd_pow_of_dvd (EuclideanDomain.gcd_dvd_right p q) e)
  rw [poly_eq_of_associated hassoc, Polynomial.natDegree_pow]

private lemma gcd_pow_min {p : Poly} {r s : ℕ} (hrs : r ≤ s) :
    (EuclideanDomain.gcd (p ^ r) (p ^ s)).natDegree = r * p.natDegree := by
  have hassoc : Associated (EuclideanDomain.gcd (p ^ r) (p ^ s)) (p ^ r) :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.dvd_gcd dvd_rfl (pow_dvd_pow p hrs))
  rw [poly_eq_of_associated hassoc, Polynomial.natDegree_pow]

private lemma gcd_pow_min_symm {p : Poly} {r s : ℕ} (hrs : r ≤ s) :
    (EuclideanDomain.gcd (p ^ s) (p ^ r)).natDegree = r * p.natDegree := by
  have hassoc : Associated (EuclideanDomain.gcd (p ^ s) (p ^ r)) (p ^ r) :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ _)
      (EuclideanDomain.dvd_gcd (pow_dvd_pow p hrs) dvd_rfl)
  rw [poly_eq_of_associated hassoc, Polynomial.natDegree_pow]

/-! ### Stage 4: Classification of shift-invariant squarefree polynomials of degree ≤ 5 and periodicity -/

private lemma shift_invariant_classify {D : Poly}
    (hD_deg : D.natDegree ≤ 5) (hD_sf : Squarefree D)
    (hD_0 : D.eval 0 = 1) (hD_1 : D.eval 1 = 1) (hD_sh : shift D = D) :
    D = 1 ∨ D = X ^ 2 + X + 1 ∨ D = X ^ 4 + X + 1 := by
  have hsum : D = C (D.coeff 0) + C (D.coeff 1) * X + C (D.coeff 2) * X ^ 2 +
      C (D.coeff 3) * X ^ 3 + C (D.coeff 4) * X ^ 4 + C (D.coeff 5) * X ^ 5 := by
    have h := Polynomial.as_sum_range_C_mul_X_pow' D (n := 6) (by omega)
    rw [h]
    simp [Finset.sum_range_succ]
  set c0 := D.coeff 0
  set c1 := D.coeff 1
  set c2 := D.coeff 2
  set c3 := D.coeff 3
  set c4 := D.coeff 4
  set c5 := D.coeff 5
  have hc0 : c0 = 1 := by
    rw [show c0 = D.coeff 0 from rfl, Polynomial.coeff_zero_eq_eval_zero, hD_0]
  have hshift_exp : shift D =
      C (c0 + c1 + c2 + c3 + c4 + c5) +
      C (c1 + c3 + c5) * X +
      C (c2 + c3) * X ^ 2 +
      C c3 * X ^ 3 +
      C (c4 + c5) * X ^ 4 +
      C c5 * X ^ 5 := by
    conv_lhs => rw [hsum]
    simp only [shift_add, shift_mul, shift_pow, shift_C, shift_X]
    -- Expand (X+1)^k in ZMod 2
    have h2 : (X + 1 : Poly) ^ 2 = X ^ 2 + 1 := by rw [poly_add_sq, one_pow]
    have h3 : (X + 1 : Poly) ^ 3 = X ^ 3 + X ^ 2 + X + 1 := by
      rw [pow_succ, h2]; ring
    have h4 : (X + 1 : Poly) ^ 4 = X ^ 4 + 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, poly_add_sq, one_pow]; ring
    have h5 : (X + 1 : Poly) ^ 5 = X ^ 5 + X ^ 4 + X + 1 := by
      rw [pow_succ, h4]; ring
    rw [h2, h3, h4, h5]
    simp only [map_add]
    ring
  have hcoeff4 : (shift D).coeff 4 = D.coeff 4 := congrArg (fun p : Poly => p.coeff 4) hD_sh
  rw [hshift_exp] at hcoeff4
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff4
  norm_num at hcoeff4
  have hc5 : c5 = 0 := by
    have : c4 + c5 = c4 := hcoeff4
    have h := congrArg (c4 + ·) this
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  have hcoeff2 : (shift D).coeff 2 = D.coeff 2 := congrArg (fun p : Poly => p.coeff 2) hD_sh
  rw [hshift_exp] at hcoeff2
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff2
  norm_num at hcoeff2
  have hc3 : c3 = 0 := by
    have : c2 + c3 = c2 := hcoeff2
    have h := congrArg (c2 + ·) this
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  have heval1 : c0 + c1 + c2 + c3 + c4 + c5 = 1 := by
    have h := hD_1
    conv_lhs at h => rw [hsum]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_pow, mul_one] at h
    exact h
  rw [hc0, hc3, hc5] at hsum heval1
  simp only [map_zero, map_one, zero_mul, add_zero] at hsum heval1
  rcases zmod2_cases c1 with hc1 | hc1 <;>
    rcases zmod2_cases c2 with hc2 | hc2 <;>
    rcases zmod2_cases c4 with hc4 | hc4
  · -- c1=0, c2=0, c4=0 -> D = 1
    left; rw [hc1, hc2, hc4] at hsum; simpa using hsum
  · -- c1=0, c2=0, c4=1 -> eval 1 = 0
    exfalso; rw [hc1, hc2, hc4] at heval1; revert heval1; decide
  · -- c1=0, c2=1, c4=0 -> eval 1 = 0
    exfalso; rw [hc1, hc2, hc4] at heval1; revert heval1; decide
  · -- c1=0, c2=1, c4=1 -> D = 1 + X^2 + X^4 = (X^2 + X + 1)^2, not squarefree!
    exfalso
    have hsq : D = (X ^ 2 + X + 1 : Poly) * (X ^ 2 + X + 1) := by
      rw [hc1, hc2, hc4] at hsum
      rw [hsum, ← sq, poly_add_sq, poly_add_sq]
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      ring
    have hu : IsUnit (X ^ 2 + X + 1 : Poly) := hD_sf _ ⟨1, by rw [hsq, mul_one]⟩
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hd2 : (X ^ 2 + X + 1 : Poly).natDegree = 2 := by
      have h1 : (X + 1 : Poly).natDegree < (X ^ 2 : Poly).natDegree := by
        rw [natDegree_X_add_one, Polynomial.natDegree_X_pow]; decide
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1,
        Polynomial.natDegree_X_pow]
    omega
  · -- c1=1, c2=0, c4=0 -> eval 1 = 0
    exfalso; rw [hc1, hc2, hc4] at heval1; revert heval1; decide
  · -- c1=1, c2=0, c4=1 -> D = X^4 + X + 1
    right; right
    rw [hc1, hc2, hc4] at hsum
    rw [hsum]; simp only [map_zero, map_one, zero_mul, one_mul, add_zero]; ring
  · -- c1=1, c2=1, c4=0 -> D = X^2 + X + 1
    right; left
    rw [hc1, hc2, hc4] at hsum
    rw [hsum]; simp only [map_zero, map_one, zero_mul, one_mul, add_zero]; ring
  · -- c1=1, c2=1, c4=1 -> eval 1 = 0
    exfalso; rw [hc1, hc2, hc4] at heval1; revert heval1; decide

private noncomputable def p5 : Poly := X ^ 2 + X + 1
private noncomputable def p17 : Poly := X ^ 4 + X + 1

private lemma p5_natDegree : p5.natDegree = 2 := by
  unfold p5
  have h1 : (X + 1 : Poly).natDegree < (X ^ 2 : Poly).natDegree := by
    rw [natDegree_X_add_one, Polynomial.natDegree_X_pow]; decide
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

private lemma p17_natDegree : p17.natDegree = 4 := by
  unfold p17
  have h1 : (X + 1 : Poly).natDegree < (X ^ 4 : Poly).natDegree := by
    rw [natDegree_X_add_one, Polynomial.natDegree_X_pow]; decide
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

private lemma p5_ne_zero : p5 ≠ 0 := by
  intro h; have := p5_natDegree; rw [h, natDegree_zero] at this; omega

private lemma p17_ne_zero : p17 ≠ 0 := by
  intro h; have := p17_natDegree; rw [h, natDegree_zero] at this; omega

private lemma p17_shift : shift p17 = p17 := by
  unfold p17
  rw [shift_add, shift_add, shift_pow, shift_X, shift_one]
  have h4 : (X + 1 : Poly) ^ 4 = X ^ 4 + 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, poly_add_sq, one_pow, poly_add_sq, one_pow]; ring
  rw [h4]
  calc
    X ^ 4 + 1 + (X + 1) + 1 = X ^ 4 + X + (1 + 1) + 1 := by ring
    _ = X ^ 4 + X + 1 := by rw [poly_add_self, add_zero]

private lemma p17_eval_one : p17.eval 1 = 1 := by
  unfold p17; simp; decide

private lemma p17_eval_zero : p17.eval 0 = 1 := by
  unfold p17; simp

private lemma p17_irreducible : Irreducible p17 := by
  refine ⟨fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [p17_natDegree] at this; omega, ?_⟩
  intro a b hab
  have ha_ne : a ≠ 0 := fun h => p17_ne_zero (by rw [hab, h, zero_mul])
  have hb_ne : b ≠ 0 := fun h => p17_ne_zero (by rw [hab, h, mul_zero])
  have hdeg : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, p17_natDegree]
  by_cases ha0 : a.natDegree = 0
  · left
    have hmon := poly_monic_of_ne_zero ha_ne
    rw [Polynomial.eq_one_of_monic_natDegree_zero hmon ha0]
    exact isUnit_one
  · by_cases hb0 : b.natDegree = 0
    · right
      have hmon := poly_monic_of_ne_zero hb_ne
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hb0]
      exact isUnit_one
    · exfalso
      -- Either a or b has natDegree 1 or 2
      have hno1 : ∀ q : Poly, q ∣ p17 → q.natDegree ≠ 1 := by
        intro q hq hqd
        have hq_ne : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hqd; omega
        have hsum : q = C (q.coeff 0) + C (q.coeff 1) * X := by
          have := Polynomial.as_sum_range_C_mul_X_pow' q (n := 2) (by omega)
          rw [this]; simp [Finset.sum_range_succ]
        have hq1 : q.coeff 1 = 1 := by
          have := poly_monic_of_ne_zero hq_ne
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hqd] at this
          exact this
        rcases zmod2_cases (q.coeff 0) with hc0 | hc0
        · have hqX : q = X := by rw [hsum, hc0, hq1]; simp
          rw [hqX] at hq
          obtain ⟨t, ht⟩ := hq
          have h := congrArg (Polynomial.eval 0) ht
          rw [p17_eval_zero, eval_mul, eval_X, zero_mul] at h
          exact absurd h (by decide)
        · have hqX : q = X + 1 := by rw [hsum, hc0, hq1]; simp [add_comm]
          rw [hqX] at hq
          obtain ⟨t, ht⟩ := hq
          have h := congrArg (Polynomial.eval 1) ht
          rw [p17_eval_one, eval_mul, eval_add, eval_X, eval_one,
            CharTwo.add_self_eq_zero, zero_mul] at h
          exact absurd h (by decide)
      have ha2 : a.natDegree = 2 := by
        have h1 := hno1 a ⟨b, hab⟩
        have h2 := hno1 b ⟨a, by rw [hab, mul_comm]⟩
        omega
      -- Only degree-2 monic poly with eval 0 = 1 and eval 1 = 1 is p5 = X^2 + X + 1
      have ha_ev0 : a.eval 0 = 1 := by
        have h := congrArg (Polynomial.eval 0) hab
        rw [p17_eval_zero, eval_mul] at h
        have hmul : ∀ x y : ZMod 2, 1 = x * y → x = 1 := by decide
        exact hmul _ _ h
      have ha_ev1 : a.eval 1 = 1 := by
        have h := congrArg (Polynomial.eval 1) hab
        rw [p17_eval_one, eval_mul] at h
        have hmul : ∀ x y : ZMod 2, 1 = x * y → x = 1 := by decide
        exact hmul _ _ h
      have ha_eq : a = p5 := by
        have hsum : a = C (a.coeff 0) + C (a.coeff 1) * X + C (a.coeff 2) * X ^ 2 := by
          have := Polynomial.as_sum_range_C_mul_X_pow' a (n := 3) (by omega)
          rw [this]; simp [Finset.sum_range_succ]
        have hc2 : a.coeff 2 = 1 := by
          have := poly_monic_of_ne_zero ha_ne
          rw [Polynomial.Monic, Polynomial.leadingCoeff, ha2] at this
          exact this
        have hc0 : a.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, ha_ev0]
        have hc1 : a.coeff 1 = 1 := by
          rw [hsum, hc0, hc2] at ha_ev1
          simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_pow, mul_one] at ha_ev1
          rcases zmod2_cases (a.coeff 1) with hc | hc
          · rw [hc] at ha_ev1; exact absurd ha_ev1 (by decide)
          · exact hc
        rw [hsum, hc0, hc1, hc2]; unfold p5; simp; ring
      -- Similarly b = p5, so p17 = p5 * p5 = X^4 + X^2 + 1 ≠ X^4 + X + 1
      have hb2 : b.natDegree = 2 := by omega
      have hb_ev0 : b.eval 0 = 1 := by
        have h := congrArg (Polynomial.eval 0) hab
        rw [p17_eval_zero, eval_mul] at h
        have hmul : ∀ x y : ZMod 2, 1 = x * y → y = 1 := by decide
        exact hmul _ _ h
      have hb_ev1 : b.eval 1 = 1 := by
        have h := congrArg (Polynomial.eval 1) hab
        rw [p17_eval_one, eval_mul] at h
        have hmul : ∀ x y : ZMod 2, 1 = x * y → y = 1 := by decide
        exact hmul _ _ h
      have hb_eq : b = p5 := by
        have hsum : b = C (b.coeff 0) + C (b.coeff 1) * X + C (b.coeff 2) * X ^ 2 := by
          have := Polynomial.as_sum_range_C_mul_X_pow' b (n := 3) (by omega)
          rw [this]; simp [Finset.sum_range_succ]
        have hc2 : b.coeff 2 = 1 := by
          have := poly_monic_of_ne_zero hb_ne
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hb2] at this
          exact this
        have hc0 : b.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hb_ev0]
        have hc1 : b.coeff 1 = 1 := by
          rw [hsum, hc0, hc2] at hb_ev1
          simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_pow, mul_one] at hb_ev1
          rcases zmod2_cases (b.coeff 1) with hc | hc
          · rw [hc] at hb_ev1; exact absurd hb_ev1 (by decide)
          · exact hc
        rw [hsum, hc0, hc1, hc2]; unfold p5; simp; ring
      rw [ha_eq, hb_eq] at hab
      have hc1_eq := congrArg (fun p : Poly => p.coeff 1) hab
      have hpp : p5 * p5 = X ^ 4 + X ^ 2 + 1 := by
        unfold p5; rw [← sq, poly_add_sq, poly_add_sq]; ring
      rw [hpp] at hc1_eq
      unfold p17 at hc1_eq
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one] at hc1_eq
      norm_num at hc1_eq

/-! ### Periodicity of `chebPoly m` modulo `p5` and `p17` -/

private noncomputable def rem5 : ℕ → Poly
  | 0 => 0
  | 1 => 1
  | 2 => X
  | 3 => X
  | 4 => 1
  | _ => 0

private noncomputable def quot5 : ℕ → Poly
  | 1 => 1
  | 2 => 1
  | _ => 0

private lemma p5_dvd_chebPoly_add_rem5 (m : ℕ) :
    p5 ∣ chebPoly m + rem5 (m % 5) := by
  have htwo : (2 : Poly) = 0 := by simpa using (CharP.cast_eq_zero Poly 2)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebPoly, rem5]
    | 1 => simp [chebPoly, rem5, poly_add_self]
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hstep : p5 ∣ X * rem5 ((m + 1) % 5) + rem5 (m % 5) + rem5 ((m + 2) % 5) := by
        have hr : m % 5 < 5 := Nat.mod_lt m (by decide)
        have h1 : (m + 1) % 5 = (m % 5 + 1) % 5 := by omega
        have h2 : (m + 2) % 5 = (m % 5 + 2) % 5 := by omega
        set r := m % 5
        rw [h1, h2]
        refine ⟨quot5 r, ?_⟩
        unfold p5
        interval_cases r <;> (simp only [rem5, quot5]; ring_nf <;> simp [htwo])
      have hcomb := dvd_add (dvd_add (dvd_mul_of_dvd_right ih1 X) ih0) hstep
      have heq : X * (chebPoly (m + 1) + rem5 ((m + 1) % 5)) +
          (chebPoly m + rem5 (m % 5)) +
          (X * rem5 ((m + 1) % 5) + rem5 (m % 5) + rem5 ((m + 2) % 5)) =
          chebPoly (m + 2) + rem5 ((m + 2) % 5) := by
        rw [chebPoly]
        ring_nf
        simp [htwo]
      rwa [heq] at hcomb

private lemma p5_dvd_chebPoly_iff (m : ℕ) : p5 ∣ chebPoly m ↔ 5 ∣ m := by
  have h := p5_dvd_chebPoly_add_rem5 m
  have hiff : p5 ∣ chebPoly m ↔ p5 ∣ rem5 (m % 5) := by
    constructor
    · intro hd
      have := dvd_add h hd
      have heq : chebPoly m + rem5 (m % 5) + chebPoly m = rem5 (m % 5) := by
        rw [add_comm (chebPoly m), add_assoc, poly_add_self, add_zero]
      rwa [heq] at this
    · intro hd
      have := dvd_add h hd
      rw [add_assoc, poly_add_self, add_zero] at this
      exact this
  rw [hiff, Nat.dvd_iff_mod_eq_zero]
  have hr : m % 5 < 5 := Nat.mod_lt m (by decide)
  set r := m % 5
  interval_cases r
  · simp [rem5]
  · simp only [rem5, show (1 : ℕ) ≠ 0 by decide, iff_false]
    intro hd; have := Polynomial.natDegree_le_of_dvd hd one_ne_zero
    rw [p5_natDegree, natDegree_one] at this; omega
  · simp only [rem5, show (2 : ℕ) ≠ 0 by decide, iff_false]
    intro hd; have := Polynomial.natDegree_le_of_dvd hd X_ne_zero
    rw [p5_natDegree, natDegree_X] at this; omega
  · simp only [rem5, show (3 : ℕ) ≠ 0 by decide, iff_false]
    intro hd; have := Polynomial.natDegree_le_of_dvd hd X_ne_zero
    rw [p5_natDegree, natDegree_X] at this; omega
  · simp only [rem5, show (4 : ℕ) ≠ 0 by decide, iff_false]
    intro hd; have := Polynomial.natDegree_le_of_dvd hd one_ne_zero
    rw [p5_natDegree, natDegree_one] at this; omega

private noncomputable def rem17 : ℕ → Poly
  | 0 => 0
  | 1 => 1
  | 2 => X
  | 3 => X ^ 2 + 1
  | 4 => X ^ 3
  | 5 => X ^ 2 + X
  | 6 => X ^ 2
  | 7 => X ^ 3 + X ^ 2 + X
  | 8 => X ^ 3 + X + 1
  | 9 => X ^ 3 + X + 1
  | 10 => X ^ 3 + X ^ 2 + X
  | 11 => X ^ 2
  | 12 => X ^ 2 + X
  | 13 => X ^ 3
  | 14 => X ^ 2 + 1
  | 15 => X
  | 16 => 1
  | _ => 0

private noncomputable def quot17 : ℕ → Poly
  | 3 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 12 => 1
  | _ => 0

private lemma p17_dvd_chebPoly_add_rem17 (m : ℕ) :
    p17 ∣ chebPoly m + rem17 (m % 17) := by
  have htwo : (2 : Poly) = 0 := by simpa using (CharP.cast_eq_zero Poly 2)
  have hthree : (3 : Poly) = 1 := by
    rw [show (3 : Poly) = 2 + 1 by norm_num, htwo, zero_add]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebPoly, rem17]
    | 1 => simp [chebPoly, rem17, poly_add_self]
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hstep : p17 ∣ X * rem17 ((m + 1) % 17) + rem17 (m % 17) + rem17 ((m + 2) % 17) := by
        have hr : m % 17 < 17 := Nat.mod_lt m (by decide)
        have h1 : (m + 1) % 17 = (m % 17 + 1) % 17 := by omega
        have h2 : (m + 2) % 17 = (m % 17 + 2) % 17 := by omega
        set r := m % 17
        rw [h1, h2]
        refine ⟨quot17 r, ?_⟩
        unfold p17
        interval_cases r <;> (simp only [rem17, quot17]; ring_nf; simp [htwo, hthree])
      have hcomb := dvd_add (dvd_add (dvd_mul_of_dvd_right ih1 X) ih0) hstep
      have heq : X * (chebPoly (m + 1) + rem17 ((m + 1) % 17)) +
          (chebPoly m + rem17 (m % 17)) +
          (X * rem17 ((m + 1) % 17) + rem17 (m % 17) + rem17 ((m + 2) % 17)) =
          chebPoly (m + 2) + rem17 ((m + 2) % 17) := by
        rw [chebPoly]
        ring_nf
        simp [htwo]
      rwa [heq] at hcomb

private lemma rem17_ne_zero_of_pos (r : ℕ) (hr_lt : r < 17) (hr : r ≠ 0) :
    rem17 r ≠ 0 ∧ (rem17 r).natDegree < 4 := by
  interval_cases r
  · exact absurd rfl hr
  · exact ⟨one_ne_zero, by simp [rem17]⟩
  · exact ⟨X_ne_zero, by simp [rem17]⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 0) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 3) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 1) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 2) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 1) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 0) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 0) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 1) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 2) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 1) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 3) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · refine ⟨fun h => by
      have := congrArg (fun p : Poly => p.coeff 0) h; simp [rem17] at this,
      Nat.lt_succ_of_le (by simp only [rem17]; compute_degree!)⟩
  · exact ⟨X_ne_zero, by simp [rem17]⟩
  · exact ⟨one_ne_zero, by simp [rem17]⟩

private lemma p17_dvd_chebPoly_iff (m : ℕ) : p17 ∣ chebPoly m ↔ 17 ∣ m := by
  have h := p17_dvd_chebPoly_add_rem17 m
  have hiff : p17 ∣ chebPoly m ↔ p17 ∣ rem17 (m % 17) := by
    constructor
    · intro hd
      have := dvd_add h hd
      have heq : chebPoly m + rem17 (m % 17) + chebPoly m = rem17 (m % 17) := by
        rw [add_comm (chebPoly m), add_assoc, poly_add_self, add_zero]
      rwa [heq] at this
    · intro hd
      have := dvd_add h hd
      rw [add_assoc, poly_add_self, add_zero] at this
      exact this
  rw [hiff, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hd
    by_contra hne
    obtain ⟨hr_ne, hr_deg⟩ := rem17_ne_zero_of_pos (m % 17) (Nat.mod_lt m (by decide)) hne
    have hle := Polynomial.natDegree_le_of_dvd hd hr_ne
    rw [p17_natDegree] at hle
    omega
  · intro hm0
    rw [hm0, rem17]
    exact dvd_zero p17

/-! ### Main assembly -/

private theorem h1_proof : OMA.R_oeis_a353071_R1.H1 := by
  intro n hn
  have hm_ne : n + 1 ≠ 0 := by omega
  obtain ⟨a, b, hb_odd, hdecomp⟩ := Nat.exists_eq_two_pow_mul_odd hm_ne
  obtain ⟨k, rfl⟩ := hb_odd
  set b := 2 * k + 1
  have hcheb_m : chebPoly (n + 1) = X ^ (2 ^ a - 1) * (hPoly k) ^ (2 ^ (a + 1)) := by
    rw [hdecomp, chebPoly_two_pow_mul, chebPoly_two_mul_add_one, ← pow_mul, ← pow_succ']
  have hfib_m : fibPoly (n + 1) = (X + 1) ^ (2 ^ a - 1) * (shift (hPoly k)) ^ (2 ^ (a + 1)) := by
    unfold fibPoly
    rw [hcheb_m, shift_mul, shift_pow, shift_pow, shift_X]
  -- Factor out (X + 1) from hPoly k when 3 ∣ b
  have hX1_dvd : (X + 1 : Poly) ∣ hPoly k ↔ 3 ∣ b := by
    rw [show (X + 1 : Poly) = X - C (1 : ZMod 2) by
      rw [map_one, poly_sub_eq_add], Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
      hPoly_eval_one_eq_zero_iff]
  have hh_sf : Squarefree (hPoly k) := squarefree_hPoly k
  have hh_ne : hPoly k ≠ 0 := fun h0 => by
    have := hPoly_eval_zero k; rw [h0, eval_zero] at this; exact absurd this (by decide)
  -- Define h0 and e3 (indicator of 3 ∣ b)
  obtain ⟨h0, hh_eq, hh0_ev0, hh0_ev1, hh0_sf⟩ :
      ∃ h0 : Poly,
        hPoly k = (if 3 ∣ b then X + 1 else 1) * h0 ∧
        h0.eval 0 = 1 ∧ h0.eval 1 = 1 ∧ Squarefree h0 := by
    by_cases h3 : 3 ∣ b
    · obtain ⟨h0, hh0⟩ := hX1_dvd.mpr h3
      have hh0_sf : Squarefree h0 := (hh0 ▸ hh_sf).of_mul_right
      have hh0_ev0 : h0.eval 0 = 1 := by
        have := congrArg (Polynomial.eval 0) hh0
        rw [hPoly_eval_zero, eval_mul, eval_add, eval_X, eval_one, zero_add, one_mul] at this
        exact this.symm
      have hh0_ev1 : h0.eval 1 = 1 := by
        by_contra hne
        have h01 : h0.eval 1 = 0 := (zmod2_cases (h0.eval 1)).resolve_right hne
        have hdvd : (X + 1 : Poly) ∣ h0 := by
          rw [show (X + 1 : Poly) = X - C (1 : ZMod 2) by rw [map_one, poly_sub_eq_add],
            Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          exact h01
        obtain ⟨r, hr⟩ := hdvd
        have hu : IsUnit (X + 1 : Poly) := hh_sf _ ⟨r, by rw [hh0, hr]; ring⟩
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [natDegree_X_add_one] at this; omega
      exact ⟨h0, by rw [if_pos h3]; exact hh0, hh0_ev0, hh0_ev1, hh0_sf⟩
    · have hh_ev1 : (hPoly k).eval 1 = 1 := by
        have hne : (hPoly k).eval 1 ≠ 0 := fun h0 => h3 ((hPoly_eval_one_eq_zero_iff k).mp h0)
        exact (zmod2_cases ((hPoly k).eval 1)).resolve_left hne
      exact ⟨hPoly k, by rw [if_neg h3, one_mul], hPoly_eval_zero k, hh_ev1, hh_sf⟩
  have hh0_ne : h0 ≠ 0 := fun h => by
    rw [h, eval_zero] at hh0_ev0; exact absurd hh0_ev0 (by decide)
  have hsh0_ne : shift h0 ≠ 0 := fun h => hh0_ne (by rw [← shift_shift h0, h, shift_zero])
  have hsh0_ev0 : (shift h0).eval 0 = 1 := by rw [shift_eval, zero_add]; exact hh0_ev1
  have hsh0_ev1 : (shift h0).eval 1 = 1 := by
    rw [shift_eval, CharTwo.add_self_eq_zero]; exact hh0_ev0
  set D := EuclideanDomain.gcd h0 (shift h0)
  have hD_dvd_h0 : D ∣ h0 := EuclideanDomain.gcd_dvd_left h0 (shift h0)
  have hD_dvd_sh0 : D ∣ shift h0 := EuclideanDomain.gcd_dvd_right h0 (shift h0)
  have hD_ne : D ≠ 0 := fun h => hh0_ne (by rw [h, zero_dvd_iff] at hD_dvd_h0; exact hD_dvd_h0)
  have hD_sf : Squarefree D := by
    obtain ⟨r, hr⟩ := hD_dvd_h0
    exact (hr ▸ hh0_sf).of_mul_left
  have hD_ev0 : D.eval 0 = 1 := by
    obtain ⟨r, hr⟩ := hD_dvd_h0
    have h := congrArg (Polynomial.eval 0) hr
    rw [hh0_ev0, eval_mul] at h
    have hmul : ∀ x y : ZMod 2, 1 = x * y → x = 1 := by decide
    exact hmul _ _ h
  have hD_ev1 : D.eval 1 = 1 := by
    obtain ⟨r, hr⟩ := hD_dvd_h0
    have h := congrArg (Polynomial.eval 1) hr
    rw [hh0_ev1, eval_mul] at h
    have hmul : ∀ x y : ZMod 2, 1 = x * y → x = 1 := by decide
    exact hmul _ _ h
  have hD_shift : shift D = D := by
    have hd1 : shift D ∣ D := EuclideanDomain.dvd_gcd
      (by simpa [shift_shift] using shift_dvd_shift hD_dvd_sh0)
      (shift_dvd_shift hD_dvd_h0)
    have hd2 : D ∣ shift D := by simpa [shift_shift] using shift_dvd_shift hd1
    exact poly_eq_of_associated (associated_of_dvd_dvd hd1 hd2)
  -- Compute exact nullity n
  have hnull : nullity n =
      (if 3 ∣ b then 2 * (2 ^ a - 1) else 0) + 2 ^ (a + 1) * D.natDegree := by
    rw [nullity_eq_gcd_natDegree hn, hfib_m, hcheb_m]
    have hX_ne : (X : Poly) ≠ 0 := X_ne_zero
    have hX1_ne : (X + 1 : Poly) ≠ 0 := by
      intro h; have := natDegree_X_add_one; rw [h, natDegree_zero] at this; omega
    have hpow_le : 2 ^ a - 1 ≤ 2 ^ (a + 1) := by
      have : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hcop_X_h0 : IsCoprime (X : Poly) h0 := isCoprime_X_of_eval_zero hh0_ev0
    have hcop_X1_h0 : IsCoprime (X + 1 : Poly) h0 := isCoprime_X_add_one_of_eval_one hh0_ev1
    have hcop_X_sh0 : IsCoprime (X : Poly) (shift h0) := isCoprime_X_of_eval_zero hsh0_ev0
    have hcop_X1_sh0 : IsCoprime (X + 1 : Poly) (shift h0) :=
      isCoprime_X_add_one_of_eval_one hsh0_ev1
    have hsh_eq : shift (hPoly k) = (if 3 ∣ b then X else 1) * shift h0 := by
      rw [hh_eq, shift_mul]
      split_ifs <;> simp [shift_X_add_one, shift_one]
    rw [hsh_eq, hh_eq]
    by_cases h3 : 3 ∣ b
    · rw [if_pos h3, if_pos h3, if_pos h3, mul_pow, mul_pow]
      have hL : (X + 1 : Poly) ^ (2 ^ a - 1) * (X ^ (2 ^ (a + 1)) * (shift h0) ^ (2 ^ (a + 1))) =
          (X ^ (2 ^ (a + 1)) * (X + 1) ^ (2 ^ a - 1)) * (shift h0) ^ (2 ^ (a + 1)) := by ring
      have hR : (X : Poly) ^ (2 ^ a - 1) * ((X + 1) ^ (2 ^ (a + 1)) * h0 ^ (2 ^ (a + 1))) =
          (X ^ (2 ^ a - 1) * (X + 1) ^ (2 ^ (a + 1))) * h0 ^ (2 ^ (a + 1)) := by ring
      rw [hL, hR]
      rw [gcd_natDegree_mul_coprime
        ((hcop_X_h0.pow.mul_left hcop_X1_h0.pow))
        ((hcop_X_sh0.symm.pow.mul_right hcop_X1_sh0.symm.pow))
        (mul_ne_zero (pow_ne_zero _ hX_ne) (pow_ne_zero _ hX1_ne))
        (pow_ne_zero _ hsh0_ne)]
      rw [gcd_natDegree_mul_coprime
        isCoprime_X_X_add_one.pow
        isCoprime_X_X_add_one.symm.pow
        (pow_ne_zero _ hX_ne) (pow_ne_zero _ hX1_ne)]
      rw [gcd_pow_min_symm hpow_le, gcd_pow_min hpow_le,
        Polynomial.natDegree_X, natDegree_X_add_one, mul_one]
      have hswap : (EuclideanDomain.gcd ((shift h0) ^ (2 ^ (a + 1))) (h0 ^ (2 ^ (a + 1)))).natDegree =
          2 ^ (a + 1) * D.natDegree := by
        rw [gcd_pow_eq (shift h0) h0 _ hsh0_ne]
        congr 1
        have hassoc : Associated (EuclideanDomain.gcd (shift h0) h0) D :=
          associated_of_dvd_dvd
            (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _)
              (EuclideanDomain.gcd_dvd_left _ _))
            (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _)
              (EuclideanDomain.gcd_dvd_left _ _))
        rw [poly_eq_of_associated hassoc]
      rw [hswap]; omega
    · rw [if_neg h3, if_neg h3, if_neg h3, one_mul, one_mul]
      rw [gcd_natDegree_mul_coprime
        hcop_X1_h0.pow hcop_X_sh0.symm.pow
        (pow_ne_zero _ hX1_ne) (pow_ne_zero _ hsh0_ne)]
      have hcop_pow : IsCoprime ((X + 1 : Poly) ^ (2 ^ a - 1)) ((X : Poly) ^ (2 ^ a - 1)) :=
        isCoprime_X_X_add_one.symm.pow
      have hgcd1 : EuclideanDomain.gcd ((X + 1 : Poly) ^ (2 ^ a - 1)) (X ^ (2 ^ a - 1)) = 1 := by
        apply poly_eq_of_associated
        exact associated_one_iff_isUnit.mpr (hcop_pow.isUnit_of_dvd'
          (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      rw [hgcd1, natDegree_one, zero_add, zero_add, gcd_pow_eq (shift h0) h0 _ hsh0_ne]
      congr 1
      have hassoc : Associated (EuclideanDomain.gcd (shift h0) h0) D :=
        associated_of_dvd_dvd
          (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _)
            (EuclideanDomain.gcd_dvd_left _ _))
          (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _)
            (EuclideanDomain.gcd_dvd_left _ _))
      rw [poly_eq_of_associated hassoc]
  -- Helper: when nullity n ≤ 10, classify D
  have hD_class : nullity n ≤ 10 → D = 1 ∨ D = p5 ∨ D = p17 := by
    intro hle
    have hdeg5 : D.natDegree ≤ 5 := by
      have h2 : 2 ≤ 2 ^ (a + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.pos_of_ne_zero (by positivity))
      have : 2 * D.natDegree ≤ 10 := by
        have h1 : 2 ^ (a + 1) * D.natDegree ≤ 10 := by omega
        exact le_trans (Nat.mul_le_mul_right _ h2) h1
      omega
    exact shift_invariant_classify hdeg5 hD_sf hD_ev0 hD_ev1 hD_shift
  have hD_dvd_cheb : D ∣ chebPoly b := by
    dsimp only [b]
    rw [chebPoly_two_mul_add_one]
    have h1 : D ∣ hPoly k := by rw [hh_eq]; exact dvd_mul_of_dvd_right hD_dvd_h0 _
    exact dvd_trans h1 (dvd_pow_self _ (by decide))
  have h17_imp_p17_dvd_D : 17 ∣ b → p17 ∣ D := by
    intro h17
    have h1 : p17 ∣ chebPoly b := (p17_dvd_chebPoly_iff b).mpr h17
    dsimp only [b] at h1
    rw [chebPoly_two_mul_add_one] at h1
    have hprime : Prime p17 := UniqueFactorizationMonoid.irreducible_iff_prime.mp p17_irreducible
    have h2 : p17 ∣ hPoly k := hprime.dvd_of_dvd_pow h1
    rw [hh_eq] at h2
    have h3 : p17 ∣ h0 := by
      by_cases h3b : 3 ∣ b
      · rw [if_pos h3b] at h2
        have hcop : IsCoprime p17 (X + 1) := (isCoprime_X_add_one_of_eval_one p17_eval_one).symm
        exact hcop.dvd_of_dvd_mul_left h2
      · rw [if_neg h3b, one_mul] at h2; exact h2
    have h4 : p17 ∣ shift h0 := by rw [← p17_shift]; exact shift_dvd_shift h3
    exact EuclideanDomain.dvd_gcd h3 h4
  -- Now dispatch all 5 cases!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- nullity n = 2
    intro h2
    have hcl := hD_class (by omega)
    rcases hcl with hD1 | hDp5 | hDp17
    · rw [hD1, natDegree_one, mul_zero, add_zero] at hnull
      split_ifs at hnull with h3
      · have h2a : 2 ^ a = 2 := by omega
        have ha1 : a = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : a = 0 := by omega
            subst this; norm_num at h2a
          · have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
        obtain ⟨k', hk'⟩ := h3
        have hk'_odd : Odd k' := by
          have : Odd (3 * k') := by rw [← hk']; exact ⟨k, rfl⟩
          exact (Nat.odd_mul.mp this).2
        refine ⟨k', hk'_odd, ?_⟩
        rw [hdecomp, ha1, hk']; ring
      · omega
    · rw [hDp5, p5_natDegree] at hnull
      have : 4 ≤ 2 ^ (a + 1) * 2 := by
        have := Nat.one_le_pow a 2 (by decide)
        rw [pow_succ]; omega
      omega
    · rw [hDp17, p17_natDegree] at hnull
      have : 8 ≤ 2 ^ (a + 1) * 4 := by
        have := Nat.one_le_pow a 2 (by decide)
        rw [pow_succ]; omega
      omega
  · -- nullity n = 4
    intro h4
    have hcl := hD_class (by omega)
    rcases hcl with hD1 | hDp5 | hDp17
    · rw [hD1, natDegree_one, mul_zero, add_zero] at hnull
      split_ifs at hnull with h3
      · have h2a : 2 ^ a = 3 := by omega
        have : a ≤ 1 ∨ 2 ≤ a := by omega
        rcases this with hle | hge
        · interval_cases a <;> norm_num at h2a
        · have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
          omega
      · omega
    · rw [hDp5, p5_natDegree] at hnull
      have ha0 : a = 0 := by
        by_contra hne
        have hge : 1 ≤ a := by omega
        have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have : 8 ≤ 2 ^ (a + 1) * 2 := by omega
        omega
      have h5 : 5 ∣ b := (p5_dvd_chebPoly_iff b).mp (by rw [← hDp5]; exact hD_dvd_cheb)
      obtain ⟨k', hk'⟩ := h5
      have hk'_odd : Odd k' := by
        have : Odd (5 * k') := by rw [← hk']; exact ⟨k, rfl⟩
        exact (Nat.odd_mul.mp this).2
      refine ⟨k', hk'_odd, ?_⟩
      rw [hdecomp, ha0, hk']; ring
    · rw [hDp17, p17_natDegree] at hnull
      have : 8 ≤ 2 ^ (a + 1) * 4 := by
        have := Nat.one_le_pow a 2 (by decide)
        rw [pow_succ]; omega
      omega
  · -- nullity n = 6
    intro h6
    have hcl := hD_class (by omega)
    rcases hcl with hD1 | hDp5 | hDp17
    · rw [hD1, natDegree_one, mul_zero, add_zero] at hnull
      split_ifs at hnull with h3
      · have h2a : 2 ^ a = 4 := by omega
        have ha2 : a = 2 := by
          have : a ≤ 2 ∨ 3 ≤ a := by omega
          rcases this with hle | hge
          · interval_cases a <;> norm_num at h2a; rfl
          · have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
            omega
        obtain ⟨k', hk'⟩ := h3
        have hk'_odd : Odd k' := by
          have : Odd (3 * k') := by rw [← hk']; exact ⟨k, rfl⟩
          exact (Nat.odd_mul.mp this).2
        refine ⟨k', hk'_odd, ?_⟩
        rw [hdecomp, ha2, hk']; ring
      · omega
    · rw [hDp5, p5_natDegree] at hnull
      have : a = 0 ∨ 1 ≤ a := by omega
      rcases this with rfl | hge
      · norm_num at hnull; omega
      · have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
    · rw [hDp17, p17_natDegree] at hnull
      have : 8 ≤ 2 ^ (a + 1) * 4 := by
        have := Nat.one_le_pow a 2 (by decide)
        rw [pow_succ]; omega
      omega
  · -- nullity n = 8
    intro h8
    have hcl := hD_class (by omega)
    rcases hcl with hD1 | hDp5 | hDp17
    · rw [hD1, natDegree_one, mul_zero, add_zero] at hnull
      split_ifs at hnull with h3
      · have h2a : 2 ^ a = 5 := by omega
        have : a ≤ 2 ∨ 3 ≤ a := by omega
        rcases this with hle | hge
        · interval_cases a <;> norm_num at h2a
        · have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
          omega
      · omega
    · -- D = p5 => a = 1, 5 ∣ b, ¬ 17 ∣ n + 1
      left
      rw [hDp5, p5_natDegree] at hnull
      have ha1 : a = 1 := by
        have : a ≤ 1 ∨ 2 ≤ a := by omega
        rcases this with hle | hge
        · interval_cases a
          · norm_num at hnull; omega
          · rfl
        · have : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
      have h5 : 5 ∣ b := (p5_dvd_chebPoly_iff b).mp (by rw [← hDp5]; exact hD_dvd_cheb)
      obtain ⟨k', hk'⟩ := h5
      have hk'_odd : Odd k' := by
        have : Odd (5 * k') := by rw [← hk']; exact ⟨k, rfl⟩
        exact (Nat.odd_mul.mp this).2
      refine ⟨k', hk'_odd, by rw [hdecomp, ha1, hk']; ring, ?_⟩
      intro h17m
      rw [hdecomp, ha1] at h17m
      have h17b : 17 ∣ b := (Nat.Coprime.dvd_of_dvd_mul_left (by decide) h17m)
      have hdvd := h17_imp_p17_dvd_D h17b
      rw [hDp5] at hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd p5_ne_zero
      rw [p17_natDegree, p5_natDegree] at hle
      omega
    · -- D = p17 => a = 0, 17 ∣ b, ¬ 10 ∣ n + 1
      right
      rw [hDp17, p17_natDegree] at hnull
      have ha0 : a = 0 := by
        by_contra hne
        have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have h17 : 17 ∣ b := (p17_dvd_chebPoly_iff b).mp (by rw [← hDp17]; exact hD_dvd_cheb)
      obtain ⟨k', hk'⟩ := h17
      have hk'_odd : Odd k' := by
        have : Odd (17 * k') := by rw [← hk']; exact ⟨k, rfl⟩
        exact (Nat.odd_mul.mp this).2
      refine ⟨k', hk'_odd, by rw [hdecomp, ha0, hk']; ring, ?_⟩
      intro h10m
      rw [hdecomp, ha0, pow_zero, one_mul] at h10m
      obtain ⟨t, ht⟩ := h10m
      omega
  · -- nullity n = 10
    intro h10
    have hcl := hD_class (by omega)
    rcases hcl with hD1 | hDp5 | hDp17
    · rw [hD1, natDegree_one, mul_zero, add_zero] at hnull
      split_ifs at hnull with h3
      · have h2a : 2 ^ a = 6 := by omega
        have : a ≤ 2 ∨ 3 ≤ a := by omega
        rcases this with hle | hge
        · interval_cases a <;> norm_num at h2a
        · have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
          omega
      · omega
    · rw [hDp5, p5_natDegree] at hnull
      have ha1 : a = 1 := by
        have : a ≤ 1 ∨ 2 ≤ a := by omega
        rcases this with hle | hge
        · interval_cases a
          · norm_num at hnull; omega
          · rfl
        · have : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
      rw [ha1] at hnull
      norm_num at hnull
      have h3 : 3 ∣ b := by
        by_contra h3n; rw [if_neg h3n] at hnull; omega
      have h5 : 5 ∣ b := (p5_dvd_chebPoly_iff b).mp (by rw [← hDp5]; exact hD_dvd_cheb)
      have h15 : 15 ∣ b := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5
      obtain ⟨k', hk'⟩ := h15
      have hk'_odd : Odd k' := by
        have : Odd (15 * k') := by rw [← hk']; exact ⟨k, rfl⟩
        exact (Nat.odd_mul.mp this).2
      refine ⟨k', hk'_odd, ?_⟩
      rw [hdecomp, ha1, hk']; ring
    · rw [hDp17, p17_natDegree] at hnull
      have : a = 0 ∨ 1 ≤ a := by omega
      rcases this with rfl | hge
      · norm_num at hnull; omega
      · have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega

end OMA.P_oeis_a353071_R1_H1

theorem OMA.solution : OMA.R_oeis_a353071_R1.H1 := OMA.P_oeis_a353071_R1_H1.h1_proof
