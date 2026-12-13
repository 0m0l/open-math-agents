import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-! # Perturbed conic square core with `2a - 1` independent normal lines

Perturbing a single entry `y (0, inr 0) (some 1) := 1` of the `LastSliceTwo` conic construction
yields `2a - 1` marked points with pairwise non-collinear row factors and linearly independent
normal lines for every `a ≥ 4`.
-/

namespace OMA.PerturbedConicH3

/-- A real lacunary polynomial with strictly increasing exponents that vanishes at
`n` strictly increasing positive real numbers must have all coefficients zero. -/
lemma q1 :
    ∀ (n : ℕ) (d : Fin n → ℕ) (_hd : StrictMono d)
      (xs : Fin n → ℝ) (_hxs : StrictMono xs) (_hpos : ∀ i, 0 < xs i)
      (c : Fin n → ℝ),
      (∀ i : Fin n, (∑ j : Fin n, c j * (xs i) ^ (d j)) = 0) →
      c = 0
  | 0, _, _, _, _, _, _, _ => by
      funext j; exact j.elim0
  | n + 1, d, hd, xs, hxs, hpos, c, hvan => by
      let f : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), c j * t ^ (d j - d 0)
      have hf_zero : ∀ i : Fin (n + 1), f (xs i) = 0 := by
        intro i
        have hmul : (xs i) ^ (d 0) * f (xs i) = 0 := by
          dsimp only [f]
          rw [Finset.mul_sum]
          have hterm : ∀ j : Fin (n + 1),
              (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) = c j * (xs i) ^ (d j) := by
            intro j
            have hle : d 0 ≤ d j := hd.monotone (Fin.zero_le j)
            rw [show (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) =
              c j * ((xs i) ^ (d 0) * (xs i) ^ (d j - d 0)) by ring, ← pow_add,
              Nat.add_sub_of_le hle]
          simp_rw [hterm]
          exact hvan i
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (ne_of_gt (hpos i)))
      let df : ℝ → ℝ := fun t =>
        ∑ k : Fin n, ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ * t ^ (d k.succ - d 0 - 1)
      have hderiv : ∀ t : ℝ, HasDerivAt f (df t) t := by
        intro t
        have hsum : HasDerivAt f
            (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) t := by
          dsimp only [f]
          simpa using HasDerivAt.fun_sum (u := Finset.univ)
            (fun j _ => (hasDerivAt_pow (d j - d 0) t).const_mul (c j))
        have hEq : (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) = df t := by
          rw [Fin.sum_univ_succ]
          grind
        grind
      have hrolle : ∀ i : Fin n, ∃ y : ℝ, xs i.castSucc < y ∧ y < xs i.succ ∧ df y = 0 := by
        intro i
        have hlt : xs i.castSucc < xs i.succ := hxs Fin.castSucc_lt_succ
        have hcont : ContinuousOn f (Set.Icc (xs i.castSucc) (xs i.succ)) :=
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        have hd_open : ∀ t ∈ Set.Ioo (xs i.castSucc) (xs i.succ), HasDerivAt f (df t) t :=
          fun t _ => hderiv t
        obtain ⟨y, hy_mem, hy_zero⟩ :=
          exists_hasDerivAt_eq_zero hlt hcont ((hf_zero i.castSucc).trans (hf_zero i.succ).symm) hd_open
        grind
      choose ys hys_lo hys_hi hys_zero using hrolle
      let d' : Fin n → ℕ := fun k => d k.succ - d 0 - 1
      have hd' : StrictMono d' := by
        intro a b hab
        dsimp only [d']
        have h0a : d 0 < d a.succ := hd (Fin.succ_pos a)
        have hab' : d a.succ < d b.succ := hd (Fin.succ_lt_succ_iff.mpr hab)
        omega
      have hys_mono : StrictMono ys := by
        intro a b hab
        have hle : xs a.succ ≤ xs b.castSucc :=
          hxs.monotone (Fin.succ_le_castSucc_iff.mpr hab)
        grind
      have hys_pos : ∀ i : Fin n, 0 < ys i := fun i => lt_trans (hpos i.castSucc) (hys_lo i)
      let c' : Fin n → ℝ := fun k => ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ
      have hc' : c' = 0 := q1 n d' hd' ys hys_mono hys_pos c' hys_zero
      have hsucc : ∀ k : Fin n, c k.succ = 0 := by
        intro k
        have hk := congrFun hc' k
        dsimp only [c', Pi.zero_apply] at hk
        have hpos_d : (0 : ℝ) < ((d k.succ - d 0 : ℕ) : ℝ) := by aesop
        grind
      have hc0 : c 0 = 0 := by
        have h0 := hf_zero 0
        dsimp only [f] at h0
        rw [Fin.sum_univ_succ] at h0
        simp only [Nat.sub_self, pow_zero, mul_one, hsucc, zero_mul, Finset.sum_const_zero,
          add_zero] at h0
        omega
      funext j
      refine Fin.cases hc0 hsucc j

/-- Column-space version over `ℂ` for any real generalized Vandermonde matrix with
strictly increasing exponents and strictly increasing positive real nodes. -/
lemma q2 {n : ℕ} (d : Fin n → ℕ) (hd : StrictMono d)
    (xs : Fin n → ℝ) (hxs : StrictMono xs) (hpos : ∀ i, 0 < xs i)
    (q : Fin n → ℂ)
    (hvan : ∀ r : Fin n, (∑ k : Fin n, q k * (xs k : ℂ) ^ (d r)) = 0) :
    q = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun r k => (xs k) ^ (d r))
  have hker : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    apply q1 n d hd xs hxs hpos c
    intro i
    have hi := congrFun hc i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, M, Pi.zero_apply] at hi
    grind
  have hdet_t : M.transpose.det ≠ 0 := by
    intro h0
    have hnot : ¬ LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
      intro hbot
      have hinj : Function.Injective (Matrix.mulVecLin M.transpose) :=
        LinearMap.ker_eq_bot.mp hbot
      have hunit : IsUnit M.transpose := Matrix.mulVec_injective_iff_isUnit.mp hinj
      exact (Matrix.isUnit_iff_isUnit_det M.transpose).mp hunit |>.ne_zero h0
    grind
  have hdet : M.det ≠ 0 := by simp_all
  let MC : Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix M
  have hdetC : MC.det ≠ 0 := by
    dsimp only [MC]
    rw [← RingHom.map_det Complex.ofRealHom M]
    exact Complex.ofReal_ne_zero.mpr hdet
  have hmul : MC.mulVec q = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, MC, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_pow, Pi.zero_apply]
    simpa only [mul_comm] using hvan r
  have hunitC : IsUnit MC := (Matrix.isUnit_iff_isUnit_det MC).mpr (isUnit_iff_ne_zero.mpr hdetC)
  have hinjC : Function.Injective MC.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunitC
  exact hinjC (hmul.trans (Matrix.mulVec_zero MC).symm)

section Model

abbrev q3 (A : ℕ) : ℕ := A + 2
abbrev q4 (A : ℕ) := Fin 3 ⊕ Fin A
abbrev q5 (A : ℕ) := Option (Fin (q3 A))
abbrev q6 (A : ℕ) := Fin (q3 A) × (Fin 2 ⊕ Fin A)
abbrev q7 (A : ℕ) := Fin (q3 A) ⊕ Fin (q3 A) ⊕ Unit

def q8 (A : ℕ) : Fin (q3 A) := ⟨0, by unfold q3; omega⟩
def q9 (A : ℕ) : Fin (q3 A) := ⟨1, by unfold q3; omega⟩
def q10 {A : ℕ} (hA : 1 ≤ A) : Fin A := ⟨0, by omega⟩

def q11 (A : ℕ) : Fin 2 ⊕ Fin A → ℂ :=
  Sum.elim (fun v => if v = 0 then 1 else 0) (fun _ => 2)

def q12 (A : ℕ) (p : q6 A) : q4 A → ℂ :=
  match p.2 with
  | .inl v => Sum.elim (if v = 0 then ![1, (p.1.val : ℂ), (p.1.val : ℂ) ^ 2] else ![0, 1, 2 * (p.1.val : ℂ)]) 0
  | .inr l => Sum.elim ![0, 0, -((p.1.val : ℂ) ^ (l.val + 3))] (fun u => if u = l then 1 else 0)

def q13 {A : ℕ} (hA : 1 ≤ A) (p : q6 A) : q5 A → ℂ
  | none => q11 A p.2
  | some j =>
      if j = p.1 then 1
      else if p = (q8 A, .inr (q10 hA)) ∧ j = q9 A then 1
      else 0

def q14 {A : ℕ} (hA : 1 ≤ A) : q7 A ↪ q6 A where
  toFun
    | .inl i => (i, .inl 0)
    | .inr (.inl i) => (i, .inl 1)
    | .inr (.inr ()) => (q8 A, .inr (q10 hA))
  inj' := by
    rintro (i | i | u) (j | j | v) h
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · cases u; cases v; rfl

lemma q15 {A : ℕ} (hA : 1 ≤ A) (p : q6 A)
    (hp : p ≠ (q8 A, .inr (q10 hA))) (w : q5 A → ℂ) :
    (∑ k, q13 hA p k * w k) = q11 A p.2 * w none + w (some p.1) := by
  rw [Fintype.sum_option]
  simp only [q13, hp, false_and, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma q16 {A : ℕ} (hA : 1 ≤ A) (w : q5 A → ℂ) :
    (∑ k, q13 hA (q8 A, .inr (q10 hA)) k * w k) =
      2 * w none + w (some (q8 A)) + w (some (q9 A)) := by
  rw [Fintype.sum_option]
  have hne : q9 A ≠ q8 A := by
    intro h; have := congrArg Fin.val h; simp [q9, q8] at this
  have hsum : (∑ j : Fin (q3 A), q13 hA (q8 A, .inr (q10 hA)) (some j) * w (some j)) =
      w (some (q8 A)) + w (some (q9 A)) := by
    have hsplit : ∀ j : Fin (q3 A),
        q13 hA (q8 A, .inr (q10 hA)) (some j) * w (some j) =
          (if j = q8 A then w (some j) else 0) + (if j = q9 A then w (some j) else 0) := by
      intro j
      dsimp only [q13]
      by_cases h0 : j = q8 A
      · subst h0; simp [hne.symm]
      · grind
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib]
  rw [hsum]
  simp only [q13, q11, Sum.elim_inr]
  ring

lemma q17 {A : ℕ} (hA : 1 ≤ A) (p : q6 A)
    (hp : p ≠ (q8 A, .inr (q10 hA))) (H : q4 A × q5 A → ℂ) :
    (∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij) =
      ∑ u, q12 A p u * (q11 A p.2 * H (u, none) + H (u, some p.1)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← q15 hA p hp (fun k => H (u, k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma q18 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ) :
    (∑ ij, (q12 A (q8 A, .inr (q10 hA)) ij.1 *
        q13 hA (q8 A, .inr (q10 hA)) ij.2) * H ij) =
      2 * H (.inr (q10 hA), none) + H (.inr (q10 hA), some (q8 A)) +
        H (.inr (q10 hA), some (q9 A)) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : q4 A,
      (∑ k, (q12 A (q8 A, .inr (q10 hA)) u *
          q13 hA (q8 A, .inr (q10 hA)) k) * H (u, k)) =
        q12 A (q8 A, .inr (q10 hA)) u *
          (2 * H (u, none) + H (u, some (q8 A)) + H (u, some (q9 A))) := by
    intro u
    rw [← q16 hA (fun k => H (u, k)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hinner]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ k : Fin 3, q12 A (q8 A, .inr (q10 hA)) (.inl k) *
      (2 * H (.inl k, none) + H (.inl k, some (q8 A)) + H (.inl k, some (q9 A)))) = 0 := by
    simp [Fin.sum_univ_three, q12, q8]
  have hright : (∑ u : Fin A, q12 A (q8 A, .inr (q10 hA)) (.inr u) *
      (2 * H (.inr u, none) + H (.inr u, some (q8 A)) + H (.inr u, some (q9 A)))) =
      2 * H (.inr (q10 hA), none) + H (.inr (q10 hA), some (q8 A)) +
        H (.inr (q10 hA), some (q9 A)) := by
    simp [q12, ite_mul]
  rw [hleft, zero_add, hright]

lemma q19 {A : ℕ} (j : Fin (q3 A)) (w : q4 A → ℂ) :
    (∑ u, q12 A (j, .inl 0) u * w u) =
      w (.inl 0) + (j.val : ℂ) * w (.inl 1) + (j.val : ℂ) ^ 2 * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, q12, Matrix.cons_val_two]

lemma q20 {A : ℕ} (j : Fin (q3 A)) (w : q4 A → ℂ) :
    (∑ u, q12 A (j, .inl 1) u * w u) =
      w (.inl 1) + 2 * (j.val : ℂ) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, q12, Matrix.cons_val_two]

lemma q21 {A : ℕ} (j : Fin (q3 A)) (l : Fin A) (w : q4 A → ℂ) :
    (∑ u, q12 A (j, .inr l) u * w u) =
      w (.inr l) - (j.val : ℂ) ^ (l.val + 3) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, q12, Matrix.cons_val_two, ite_mul,
    Finset.sum_ite_eq']
  ring

lemma q22 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0) (j : Fin (q3 A)) :
    (H (.inl 0, none) + H (.inl 0, some j)) +
      (j.val : ℂ) * (H (.inl 1, none) + H (.inl 1, some j)) +
      (j.val : ℂ) ^ 2 * (H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (q8 A, .inr (q10 hA)) := by simp
  apply (q19 j (fun u => H (u, none) + H (u, some j))).symm.trans
  simpa only [q11, Sum.elim_inl, if_true, one_mul] using
    (q17 hA (j, .inl 0) hp H).symm.trans (prod (j, .inl 0))

lemma q23 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0) (j : Fin (q3 A)) :
    H (.inl 1, some j) + 2 * (j.val : ℂ) * H (.inl 2, some j) = 0 := by
  have hp : (j, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (q8 A, .inr (q10 hA)) := by simp
  apply (q20 j (fun u => H (u, some j))).symm.trans
  simpa [q11] using (q17 hA (j, .inl 1) hp H).symm.trans (prod (j, .inl 1))

lemma q24 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0)
    (j : Fin (q3 A)) (l : Fin A) (hne : ¬(j = q8 A ∧ l = q10 hA)) :
    (2 * H (.inr l, none) + H (.inr l, some j)) -
      (j.val : ℂ) ^ (l.val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inr l : Fin 2 ⊕ Fin A)) ≠ (q8 A, .inr (q10 hA)) := by grind
  apply (q21 j l (fun u => 2 * H (u, none) + H (u, some j))).symm.trans
  simpa only [q11, Sum.elim_inr] using
    (q17 hA (j, .inr l) hp H).symm.trans (prod (j, .inr l))

lemma q25 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0) :
    2 * H (.inr (q10 hA), none) + H (.inr (q10 hA), some (q8 A)) +
      H (.inr (q10 hA), some (q9 A)) = 0 :=
  (q18 hA H).symm.trans (prod (q8 A, .inr (q10 hA)))

lemma q26 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0)
    (hnone : ∀ u, H (u, none) = 0) (htwo : ∀ j, H (.inl 2, some j) = 0) :
    H = 0 := by
  have h1 (j : Fin (q3 A)) : H (.inl 1, some j) = 0 := by
    have hs := q23 hA H prod j
    grind
  have h0 (j : Fin (q3 A)) : H (.inl 0, some j) = 0 := by
    have ha := q22 hA H prod j
    grind
  have hne10 : q9 A ≠ q8 A := by
    intro h; have := congrArg Fin.val h; simp [q9, q8] at this
  have hrinr (j : Fin (q3 A)) (l : Fin A) (hne : ¬(j = q8 A ∧ l = q10 hA)) :
      H (.inr l, some j) = 0 := by
    have he := q24 hA H prod j l hne
    rw [hnone (.inr l), hnone (.inl 2), htwo j] at he
    linear_combination he
  have h00 : H (.inr (q10 hA), some (q8 A)) = 0 := by
    have he := q25 hA H prod
    grind
  funext ⟨u, k⟩
  cases k with
  | none => exact hnone u
  | some j =>
      rcases u with r | l
      · fin_cases r
        · exact h0 j
        · exact h1 j
        · exact htwo j
      · by_cases hjl : j = q8 A ∧ l = q10 hA
        · aesop
        · exact hrinr j l hjl

lemma q27 {A : ℕ} (hA : 1 ≤ A) (i : Fin (q3 A)) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q13 hA (i, .inl 0) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q12 A (i, .inl 0) u * H (u, k) = 0) :
    let s := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = if i = j then -s else s) ∧ (s = 0 → H = 0) := by
  intro s
  let I : ℂ := i.val
  have hp : (i, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (q8 A, .inr (q10 hA)) := by simp
  have selected (u : q4 A) : H (u, none) + H (u, some i) = 0 := by
    have h := (q15 hA (i, .inl 0) hp (fun k => H (u, k))).symm.trans (row u)
    simpa only [q11, Sum.elim_inl, if_true, one_mul] using h
  have Xarm (k : q5 A) : H (.inl 0, k) + I * H (.inl 1, k) + I ^ 2 * H (.inl 2, k) = 0 :=
    (q19 i (fun u => H (u, k))).symm.trans (col k)
  have lastSlope : H (.inl 1, none) + 2 * I * s = 0 := by
    linear_combination selected (.inl 1) + 2 * I * selected (.inl 2) - q23 hA H prod i
  have last₁ : H (.inl 1, none) = -2 * I * s := by grind
  have last₀ : H (.inl 0, none) = I ^ 2 * s := by grind
  have old₁ (j : Fin (q3 A)) : H (.inl 1, some j) = -2 * (j.val : ℂ) * H (.inl 2, some j) := by
    linear_combination q23 hA H prod j
  have old₀ (j : Fin (q3 A)) : H (.inl 0, some j) = (j.val : ℂ) ^ 2 * H (.inl 2, some j) -
      (H (.inl 0, none) + (j.val : ℂ) * H (.inl 1, none) + (j.val : ℂ) ^ 2 * s) := by
    linear_combination q22 hA H prod j - (j.val : ℂ) * q23 hA H prod j
  have signs (j : Fin (q3 A)) : H (.inl 2, some j) = if i = j then -s else s := by
    by_cases h : i = j
    · grind
    · rw [if_neg h]
      have diff : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have fact : ((j.val : ℂ) - I) ^ 2 * (s - H (.inl 2, some j)) = 0 := by grind
      exact (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left
        (pow_ne_zero _ (sub_ne_zero.mpr diff)))).symm
  refine ⟨signs, fun hs => ?_⟩
  apply q26 hA H prod
  · intro u
    rcases u with r | l
    · fin_cases r
      · grind
      · grind
      · exact hs
    · by_cases hil : i = q8 A ∧ l = q10 hA
      · rcases hil with ⟨rfl, rfl⟩
        have hne10 : q9 A ≠ q8 A := by
          intro h; have := congrArg Fin.val h; simp [q9, q8] at this
        have hsel := selected (.inr (q10 hA))
        have he1 := q24 hA H prod (q9 A) (q10 hA) (fun h => hne10 h.1)
        have he0 := q25 hA H prod
        have hs1 : H (.inl 2, some (q9 A)) = 0 := by grind
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs', hs1] at he1
        linear_combination he1 - he0 + hsel
      · have he := q24 hA H prod i l hil
        have hsel_l := selected (.inr l)
        have hsel_2 := selected (.inl 2)
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs'] at he hsel_2
        linear_combination he - hsel_l + (i.val : ℂ) ^ (l.val + 3) * hsel_2
  · grind

lemma q28 {A : ℕ} (hA : 1 ≤ A) (i : Fin (q3 A)) (hi : i ≠ q8 A)
    (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q13 hA (i, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q12 A (i, .inl 1) u * H (u, k) = 0) :
    let q := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (H (.inl 1, none) = -2 * (i.val : ℂ) * q) ∧
    (H (.inl 2, none) = q) ∧
    (∀ l : Fin A, H (.inr l, none) = (i.val : ℂ) ^ (l.val + 3) * q) ∧
    (q = 0 → H = 0) := by
  intro q
  let I : ℂ := i.val
  have hp : (i, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (q8 A, .inr (q10 hA)) := by simp
  have selected (u : q4 A) : H (u, some i) = 0 := by
    have h := (q15 hA (i, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [q11] using h
  have Darm (k : q5 A) : H (.inl 1, k) + 2 * I * H (.inl 2, k) = 0 :=
    (q20 i (fun u => H (u, k))).symm.trans (col k)
  have last₁ : H (.inl 1, none) = -2 * I * q := by grind
  have last₀ : H (.inl 0, none) = I ^ 2 * q := by
    have ha := q22 hA H prod i
    grind
  have signs (j : Fin (q3 A)) : H (.inl 2, some j) = 0 := by
    by_cases h : i = j
    · grind
    · have diff : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have fact : (2 * (I - (j.val : ℂ))) * H (.inl 2, some j) = 0 := by
        linear_combination Darm (some j) - q23 hA H prod j
      exact (mul_eq_zero.mp fact).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm diff)))
  have lastExtra (l : Fin A) : H (.inr l, none) = I ^ (l.val + 3) * q := by
    have he := q24 hA H prod i l (fun h => hi h.1)
    grind
  refine ⟨signs, last₁, rfl, lastExtra, fun hq => ?_⟩
  apply q26 hA H prod _ signs
  intro u
  rcases u with r | l
  · fin_cases r
    · change H (.inl (0 : Fin 3), none) = 0; rw [last₀, hq, mul_zero]
    · change H (.inl (1 : Fin 3), none) = 0; rw [last₁, hq, mul_zero]
    · exact hq
  · rw [lastExtra l, hq, mul_zero]

lemma q29 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q13 hA (q8 A, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q12 A (q8 A, .inl 1) u * H (u, k) = 0) :
    let q0 := H (.inr (q10 hA), none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : q4 A, H (u, none) = if u = .inr (q10 hA) then q0 else 0) ∧
    (q0 = 0 → H = 0) := by
  intro q0
  have hp : (q8 A, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (q8 A, .inr (q10 hA)) := by simp
  have selected (u : q4 A) : H (u, some (q8 A)) = 0 := by
    have h := (q15 hA (q8 A, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [q11] using h
  have Darm (k : q5 A) : H (.inl 1, k) = 0 := by
    have h := (q20 (q8 A) (fun u => H (u, k))).symm.trans (col k)
    simpa [q8] using h
  have signs (j : Fin (q3 A)) : H (.inl 2, some j) = 0 := by
    by_cases h : j = q8 A
    · grind
    · have hne : (j.val : ℂ) ≠ 0 := by
        intro eq; apply h; apply Fin.ext
        have : j.val = 0 := by exact_mod_cast eq
        simpa [q8] using this
      have hs := q23 hA H prod j
      rw [Darm (some j), zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) hne)
  have h2none : H (.inl 2, none) = 0 := by
    have hne10 : q9 A ≠ q8 A := by
      intro h; have := congrArg Fin.val h; simp [q9, q8] at this
    have he1 := q24 hA H prod (q9 A) (q10 hA) (fun h => hne10 h.1)
    have he0 := q25 hA H prod
    rw [selected (.inr (q10 hA))] at he0
    rw [signs (q9 A)] at he1
    have h1v : ((q9 A).val : ℂ) = 1 := by simp [q9]
    rw [h1v, one_pow, one_mul, add_zero] at he1
    grind
  have h0none : H (.inl 0, none) = 0 := by
    have ha := q22 hA H prod (q8 A)
    grind
  have hnone (u : q4 A) : H (u, none) = if u = .inr (q10 hA) then q0 else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [h0none]
      · simp [Darm none]
      · simp [h2none]
    · by_cases hl : l = q10 hA
      · subst hl; simp [q0]
      · rw [if_neg (by intro h; exact hl (Sum.inr.inj h))]
        have he := q24 hA H prod (q8 A) l (fun h => hl h.2)
        rw [selected (.inr l), h2none, signs (q8 A)] at he
        linear_combination he / 2
  refine ⟨signs, hnone, fun hq => ?_⟩
  apply q26 hA H prod _ signs
  intro u; rw [hnone u, hq, ite_self]

lemma q30 {A : ℕ} (hA : 1 ≤ A) (H : q4 A × q5 A → ℂ)
    (prod : ∀ p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q13 hA (q8 A, .inr (q10 hA)) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q12 A (q8 A, .inr (q10 hA)) u * H (u, k) = 0) :
    let c := H (.inl 0, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : q4 A, H (u, none) = if u = .inl 0 then c else 0) ∧
    (c = 0 → H = 0) := by
  intro c
  have hne10 : q9 A ≠ q8 A := by
    intro h; have := congrArg Fin.val h; simp [q9, q8] at this
  have hrow (u : q4 A) :
      2 * H (u, none) + H (u, some (q8 A)) + H (u, some (q9 A)) = 0 :=
    (q16 hA (fun k => H (u, k))).symm.trans (row u)
  have hcol (k : q5 A) : H (.inr (q10 hA), k) = 0 := by
    have h := (q21 (q8 A) (q10 hA) (fun u => H (u, k))).symm.trans (col k)
    simpa [q8] using h
  have h2ne (j : Fin (q3 A)) (hj : j ≠ q8 A) : H (.inl 2, some j) = -2 * H (.inl 2, none) := by
    have he := q24 hA H prod j (q10 hA) (fun h => hj h.1)
    rw [hcol none, hcol (some j)] at he
    have hj_ne : (j.val : ℂ) ≠ 0 := by aesop
    have hfact : (j.val : ℂ) ^ ((q10 hA).val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by grind
    have hsum := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero _ hj_ne)
    grind
  have h1_0 : H (.inl 1, some (q8 A)) = 0 := by
    have hs := q23 hA H prod (q8 A)
    grind
  have h0v : ((q8 A).val : ℂ) = 0 := by simp [q8]
  have h1v : ((q9 A).val : ℂ) = 1 := by simp [q9]
  have h1_1 : H (.inl 1, some (q9 A)) = 4 * H (.inl 2, none) := by
    have hs := q23 hA H prod (q9 A)
    grind
  have h1_none : H (.inl 1, none) = -2 * H (.inl 2, none) := by grind
  have h0_0 : H (.inl 0, some (q8 A)) = -H (.inl 0, none) := by
    have ha := q22 hA H prod (q8 A)
    grind
  have h0_1 : H (.inl 0, some (q9 A)) = -H (.inl 0, none) - H (.inl 2, none) := by
    have ha := q22 hA H prod (q9 A)
    grind
  have h2_none : H (.inl 2, none) = 0 := by grind
  have signs (j : Fin (q3 A)) : H (.inl 2, some j) = 0 := by grind
  have hnone (u : q4 A) : H (u, none) = if u = .inl 0 then c else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [c]
      · simp [h1_none, h2_none]
      · simp [h2_none]
    · rw [if_neg (by intro h; exact Sum.inr_ne_inl h)]
      by_cases hl : l = q10 hA
      · subst hl; exact hcol none
      · have hr := hrow (.inr l)
        have he0 := q24 hA H prod (q8 A) l (fun h => hl h.2)
        have he1 := q24 hA H prod (q9 A) l (fun h => hne10 h.1)
        rw [h2_none, signs (q8 A)] at he0
        rw [h2_none, signs (q9 A)] at he1
        linear_combination (he0 + he1 - hr) / 2
  refine ⟨signs, hnone, fun hc => ?_⟩
  apply q26 hA H prod _ signs
  intro u; rw [hnone u, hc, ite_self]

lemma q31 {n : ℕ} (hn : n ≠ 2) (s : Fin n → ℂ)
    (h : ∀ j : Fin n, (∑ i : Fin n, if i = j then -s i else s i) = 0) :
    s = 0 := by
  have hrew (j : Fin n) : (∑ i : Fin n, s i) - 2 * s j = 0 := by
    have hj := h j
    have hpt (i : Fin n) : (if i = j then -s i else s i) = s i - (if i = j then 2 * s i else 0) := by grind
    simp_rw [hpt] at hj
    simp [Finset.sum_sub_distrib] at hj
    omega
  have htot : ((n : ℂ) - 2) * (∑ i : Fin n, s i) = 0 := by
    have hsum : (∑ j : Fin n, ((∑ i : Fin n, s i) - 2 * s j)) = 0 :=
      Finset.sum_eq_zero fun j _ => hrew j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    grind
  have hne : ((n : ℂ) - 2) ≠ 0 := by
    intro eq
    have : (n : ℂ) = 2 := sub_eq_zero.mp eq
    exact hn (by exact_mod_cast this)
  have hS : (∑ i : Fin n, s i) = 0 := (mul_eq_zero.mp htot).resolve_left hne
  funext j
  have hj := hrew j
  rw [hS] at hj
  change s j = 0
  linear_combination -hj / 2

theorem q32 {A : ℕ} (hA : 1 ≤ A) :
    (∀ H : q7 A → q4 A × q5 A → ℂ,
      (∀ t p, ∑ ij, (q12 A p ij.1 * q13 hA p ij.2) * H t ij = 0) →
      (∀ t u, ∑ k, q13 hA (q14 hA t) k * H t (u, k) = 0) →
      (∀ t k, ∑ u, q12 A (q14 hA t) u * H t (u, k) = 0) →
      (∑ t, H t) = 0 → H = 0) ∧
    (∀ t, q12 A (q14 hA t) ≠ 0) ∧
    (∀ s t, s ≠ t → q12 A (q14 hA s) ∉ Submodule.span ℂ {q12 A (q14 hA t)}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H outer rows cols total
    let s : Fin (q3 A) → ℂ := fun i => H (.inl i) (.inl 2, none)
    have h0 (i : Fin (q3 A)) :=
      q27 hA i (H (.inl i)) (outer (.inl i)) (rows (.inl i)) (cols (.inl i))
    have h1ne (i : Fin (q3 A)) (hi : i ≠ q8 A) :=
      q28 hA i hi (H (.inr (.inl i))) (outer (.inr (.inl i)))
        (rows (.inr (.inl i))) (cols (.inr (.inl i)))
    have h1z :=
      q29 hA (H (.inr (.inl (q8 A)))) (outer (.inr (.inl (q8 A))))
        (rows (.inr (.inl (q8 A)))) (cols (.inr (.inl (q8 A))))
    have hst :=
      q30 hA (H (.inr (.inr ()))) (outer (.inr (.inr ())))
        (rows (.inr (.inr ()))) (cols (.inr (.inr ())))
    have h1_signs (i : Fin (q3 A)) (j : Fin (q3 A)) : H (.inr (.inl i)) (.inl 2, some j) = 0 := by grind
    have hsigned : ∀ j : Fin (q3 A), (∑ i : Fin (q3 A), if i = j then -s i else s i) = 0 := by
      intro j
      have he := congrFun total (.inl 2, some j)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique] at he
      have hL : ∀ i : Fin (q3 A), H (.inl i) (.inl 2, some j) = if i = j then -s i else s i :=
        fun i => (h0 i).1 j
      simp only [hL, h1_signs, hst.1, Finset.sum_const_zero, add_zero] at he
      omega
    have hs0 : s = 0 := q31 (by unfold q3; omega) s hsigned
    have hH0 (i : Fin (q3 A)) : H (.inl i) = 0 := (h0 i).2 (congrFun hs0 i)
    -- Now solve for q_k (k : Fin (A + 1)), corresponding to i = k.succ != q8 A!
    let q : Fin (A + 1) → ℂ := fun k => H (.inr (.inl k.succ)) (.inl 2, none)
    have hsucc_ne (k : Fin (A + 1)) : (k.succ : Fin (q3 A)) ≠ q8 A := by
      intro h; have := congrArg Fin.val h; simp [q8] at this
    have htotal_none (u : q4 A) :
        H (.inr (.inl (q8 A))) (u, none) +
          (∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none)) +
          H (.inr (.inr ())) (u, none) = 0 := by
      have he := congrFun total (u, none)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        hH0, Finset.sum_const_zero, zero_add] at he
      have hsplit : (∑ i : Fin (q3 A), H (.inr (.inl i)) (u, none)) =
          H (.inr (.inl (q8 A))) (u, none) +
            ∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none) := by
        simpa [q3, q8] using Fin.sum_univ_succ (fun i : Fin (A + 2) => H (.inr (.inl i)) (u, none))
      rw [hsplit] at he
      exact he
    let d : Fin (A + 1) → ℕ := fun r =>
      if r.val = 0 then 0 else if r.val = 1 then 1 else r.val + 2
    have hd : StrictMono d := by
      intro r1 r2 hlt
      grind
    let xs : Fin (A + 1) → ℝ := fun k => (k.val + 1 : ℝ)
    have hxs : StrictMono xs := by
      intro k1 k2 hlt; dsimp only [xs]; exact_mod_cast (show k1.val + 1 < k2.val + 1 by omega)
    have hpos : ∀ k : Fin (A + 1), 0 < xs k := by grind
    have hq_zero : q = 0 := by
      apply q2 d hd xs hxs hpos q
      intro r
      by_cases hr0 : r.val = 0
      · have hdr : d r = 0 := by dsimp only [d]; rw [if_pos hr0]
        rw [hdr]
        have he := htotal_none (.inl 2)
        have hz : H (.inr (.inl (q8 A))) (.inl 2, none) = 0 := by grind
        have hstz : H (.inr (.inr ())) (.inl 2, none) = 0 := by grind
        rw [hz, hstz, zero_add, add_zero] at he
        simpa [q] using he
      · by_cases hr1 : r.val = 1
        · have hdr : d r = 1 := by dsimp only [d]; rw [if_neg hr0, if_pos hr1]
          rw [hdr]
          have he := htotal_none (.inl 1)
          have hz : H (.inr (.inl (q8 A))) (.inl 1, none) = 0 := by grind
          have hstz : H (.inr (.inr ())) (.inl 1, none) = 0 := by grind
          rw [hz, hstz, zero_add, add_zero] at he
          have hterm : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inl 1, none) =
                (-2 : ℂ) * (q k * (xs k : ℂ) ^ 1) := by
            intro k
            rw [(h1ne k.succ (hsucc_ne k)).2.1]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simp_rw [hterm, ← Finset.mul_sum] at he
          exact (mul_eq_zero.mp he).resolve_left (by norm_num)
        · have hdr : d r = r.val + 2 := by dsimp only [d]; rw [if_neg hr0, if_neg hr1]
          rw [hdr]
          have hrl : r.val - 1 < A := by omega
          let l : Fin A := ⟨r.val - 1, hrl⟩
          have hl_ne : l ≠ q10 hA := by
            intro h; have := congrArg Fin.val h; simp [l, q10] at this; omega
          have he := htotal_none (.inr l)
          have hz : H (.inr (.inl (q8 A))) (.inr l, none) = 0 := by grind
          have hstz : H (.inr (.inr ())) (.inr l, none) = 0 := by grind
          rw [hz, hstz, zero_add, add_zero] at he
          have hterm : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inr l, none) = q k * (xs k : ℂ) ^ (r.val + 2) := by
            intro k
            rw [(h1ne k.succ (hsucc_ne k)).2.2.2.1 l]
            have hexp : l.val + 3 = r.val + 2 := by grind
            rw [hexp]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simpa only [hterm] using he
    have hH1ne (k : Fin (A + 1)) : H (.inr (.inl k.succ)) = 0 :=
      (h1ne k.succ (hsucc_ne k)).2.2.2.2 (congrFun hq_zero k)
    have hq0_zero : H (.inr (.inl (q8 A))) (.inr (q10 hA), none) = 0 := by
      have he := htotal_none (.inr (q10 hA))
      have hstz : H (.inr (.inr ())) (.inr (q10 hA), none) = 0 := by grind
      simp only [hH1ne, Pi.zero_apply, Finset.sum_const_zero, add_zero, hstz] at he
      omega
    have hH1z : H (.inr (.inl (q8 A))) = 0 := h1z.2.2 hq0_zero
    have hc_zero : H (.inr (.inr ())) (.inl 0, none) = 0 := by grind
    have hHst : H (.inr (.inr ())) = 0 := hst.2.2 hc_zero
    funext t
    rcases t with i | i | u
    · exact hH0 i
    · refine Fin.cases hH1z hH1ne i
    · cases u; exact hHst
  · rintro (i | i | u) he
    · exact one_ne_zero (congrFun he (.inl (0 : Fin 3)))
    · exact one_ne_zero (congrFun he (.inl (1 : Fin 3)))
    · cases u
      have h := congrFun he (.inr (q10 hA))
      change (if q10 hA = q10 hA then (1 : ℂ) else 0) = 0 at h
      simp at h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- hc : c • q12 A (q14 hA t) = q12 A (q14 hA s)
    have he : q12 A (q14 hA s) = c • q12 A (q14 hA t) := hc.symm
    rcases s with i | i | u <;> rcases t with j | j | v
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 1 at h0
      change (i.val : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, one_mul] at h1
      exact hne (congrArg Sum.inl (Fin.ext (by exact_mod_cast h1)))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · cases v
      have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (0 : ℂ) = c * 1 at h0
      change (1 : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, zero_mul] at h1
      exact one_ne_zero h1
    · have h1 := congrFun he (.inl (1 : Fin 3))
      have h2 := congrFun he (.inl (2 : Fin 3))
      change (1 : ℂ) = c * 1 at h1
      change 2 * (i.val : ℂ) = c * (2 * (j.val : ℂ)) at h2
      rw [mul_one] at h1; rw [← h1, one_mul] at h2
      have h : (i.val : ℂ) = (j.val : ℂ) := by grind
      exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) (Fin.ext (by exact_mod_cast h)))
    · cases v
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 0 at h1
      exact one_ne_zero (h1.trans (mul_zero c))
    · cases u
      have h := congrFun he (.inr (q10 hA))
      change (if q10 hA = q10 hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · cases u
      have h := congrFun he (.inr (q10 hA))
      change (if q10 hA = q10 hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · grind

end Model

end OMA.PerturbedConicH3

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro a ha
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 3 := ⟨a - 3, by omega⟩
  have hA : 1 ≤ A := by omega
  let ea : OMA.PerturbedConicH3.q4 A ≃ Fin (A + 3) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 3 A))
  let eb : OMA.PerturbedConicH3.q5 A ≃ Fin (A + 3) :=
    (finSuccEquiv (A + 2)).symm
  have hP : Fintype.card (OMA.PerturbedConicH3.q6 A) = (A + 3 - 1) * (A + 3 - 1) := by
    simp [OMA.PerturbedConicH3.q6, OMA.PerturbedConicH3.q3]; omega
  have hQ : Fintype.card (OMA.PerturbedConicH3.q7 A) = 2 * (A + 3) - 1 := by
    simp [OMA.PerturbedConicH3.q7, OMA.PerturbedConicH3.q3]; omega
  let ep : OMA.PerturbedConicH3.q6 A ≃ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (Fintype.equivFin _).trans (finCongr hP)
  let eq : OMA.PerturbedConicH3.q7 A ≃ Fin (2 * (A + 3) - 1) :=
    (Fintype.equivFin _).trans (finCongr hQ)
  obtain ⟨hdirect, hnz, hsep⟩ := OMA.PerturbedConicH3.q32 hA
  let mark : Fin (2 * (A + 3) - 1) ↪ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (eq.symm.toEmbedding.trans (OMA.PerturbedConicH3.q14 hA)).trans ep.toEmbedding
  let X (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (i : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.q12 A (ep.symm s) (ea.symm i)
  let Y (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (j : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.q13 hA (ep.symm s) (eb.symm j)
  refine ⟨mark, X, Y, ?_, ?_, ?_⟩
  · intro t he
    apply hnz (eq.symm t)
    funext u
    have h := congrFun he (ea u)
    simpa [X, mark] using h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    apply hsep (eq.symm s) (eq.symm t) (fun h => hne (eq.symm.injective h))
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    funext u
    have h := congrFun hc (ea u)
    simpa [X, mark] using h
  · intro F prods rows cols total
    let G (t : OMA.PerturbedConicH3.q7 A)
        (ij : OMA.PerturbedConicH3.q4 A × OMA.PerturbedConicH3.q5 A) : ℂ :=
      F (eq t) (ea ij.1, eb ij.2)
    have hprod (t : OMA.PerturbedConicH3.q7 A) (p : OMA.PerturbedConicH3.q6 A) :
        ∑ ij, (OMA.PerturbedConicH3.q12 A p ij.1 * OMA.PerturbedConicH3.q13 hA p ij.2) * G t ij = 0 := by
      have h := prods (eq t) (ep p)
      rw [← (ea.prodCongr eb).sum_comp] at h
      simpa [X, Y, G, Equiv.prodCongr_apply, Prod.map] using h
    have hrows (t : OMA.PerturbedConicH3.q7 A) (u : OMA.PerturbedConicH3.q4 A) :
        ∑ k, OMA.PerturbedConicH3.q13 hA (OMA.PerturbedConicH3.q14 hA t) k * G t (u, k) = 0 := by
      have h := rows (eq t) (ea u)
      rw [← eb.sum_comp] at h
      simpa [mark, Y, G] using h
    have hcols (t : OMA.PerturbedConicH3.q7 A) (k : OMA.PerturbedConicH3.q5 A) :
        ∑ u, OMA.PerturbedConicH3.q12 A (OMA.PerturbedConicH3.q14 hA t) u * G t (u, k) = 0 := by
      have h := cols (eq t) (eb k)
      rw [← ea.sum_comp] at h
      simpa [mark, X, G] using h
    have htotal : (∑ t, G t) = 0 := by
      rw [← eq.sum_comp] at total
      funext ij
      simpa [G, Finset.sum_apply] using congrFun total (ea ij.1, eb ij.2)
    have hz := hdirect G hprod hrows hcols htotal
    funext t ij
    simpa [G] using congrFun (congrFun hz (eq.symm t)) (ea.symm ij.1, eb.symm ij.2)
