import OMAStatements.S_mo_416732

-- Problem: Perturbation of Neumann Laplacian
-- Upstream: formal-conjectures statements/mo-416732.lean:0 (declaration OMA.S_mo_416732.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_416732

private noncomputable def edgeWeightR {m : ℕ} (a : ℝ) (i j : Fin m) : ℝ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
  else if i.val + 2 = j.val ∨ j.val + 2 = i.val then a
  else 0

private lemma edgeWeight_eq_ofReal {m : ℕ} (a : ℝ) (i j : Fin m) :
    edgeWeight a i j = (edgeWeightR a i j : ℂ) := by
  unfold edgeWeight edgeWeightR
  split_ifs <;> simp

private lemma edgeWeightR_symm {m : ℕ} (a : ℝ) (i j : Fin m) :
    edgeWeightR a i j = edgeWeightR a j i := by
  unfold edgeWeightR
  simp only [or_comm]

private lemma edgeWeightR_nonneg {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (i j : Fin m) :
    0 ≤ edgeWeightR a i j := by
  unfold edgeWeightR
  split_ifs <;> linarith

private lemma edgeWeight_self {m : ℕ} (a : ℝ) (i : Fin m) :
    edgeWeight a i i = 0 := by
  unfold edgeWeight
  rw [if_neg (by omega), if_neg (by omega)]

private lemma sum_edgeWeight_mul (n : ℕ) (a : ℝ) (i : Fin (n + 1)) (f : Fin (n + 1) → ℂ) :
    ∑ j : Fin (n + 1), edgeWeight a i j * f j =
      (if h : i.val + 2 ≤ n then (a : ℂ) * f ⟨i.val + 2, by omega⟩ else 0) +
      (if h : i.val + 1 ≤ n then f ⟨i.val + 1, by omega⟩ else 0) +
      (if h : 1 ≤ i.val then f ⟨i.val - 1, by omega⟩ else 0) +
      (if h : 2 ≤ i.val then (a : ℂ) * f ⟨i.val - 2, by omega⟩ else 0) := by
  have hpt : ∀ j : Fin (n + 1), edgeWeight a i j * f j =
      (if j.val = i.val + 2 then (a : ℂ) * f j else 0) +
      (if j.val = i.val + 1 then f j else 0) +
      (if j.val + 1 = i.val then f j else 0) +
      (if j.val + 2 = i.val then (a : ℂ) * f j else 0) := by
    intro j
    unfold edgeWeight
    split_ifs <;> first | omega | ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin (n + 1), (if j.val = i.val + 2 then (a : ℂ) * f j else 0) =
      if h : i.val + 2 ≤ n then (a : ℂ) * f ⟨i.val + 2, by omega⟩ else 0 := by
    split_ifs with h
    · have hiff : ∀ j : Fin (n + 1), j.val = i.val + 2 ↔ j = ⟨i.val + 2, by omega⟩ := by
        intro j; simp [Fin.ext_iff]
      simp_rw [hiff]
      simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      omega
  have s2 : ∑ j : Fin (n + 1), (if j.val = i.val + 1 then f j else 0) =
      if h : i.val + 1 ≤ n then f ⟨i.val + 1, by omega⟩ else 0 := by
    split_ifs with h
    · have hiff : ∀ j : Fin (n + 1), j.val = i.val + 1 ↔ j = ⟨i.val + 1, by omega⟩ := by
        intro j; simp [Fin.ext_iff]
      simp_rw [hiff]
      simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      omega
  have s3 : ∑ j : Fin (n + 1), (if j.val + 1 = i.val then f j else 0) =
      if h : 1 ≤ i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
    split_ifs with h
    · have hiff : ∀ j : Fin (n + 1), j.val + 1 = i.val ↔ j = ⟨i.val - 1, by omega⟩ := by
        intro j; simp [Fin.ext_iff]; omega
      simp_rw [hiff]
      simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      omega
  have s4 : ∑ j : Fin (n + 1), (if j.val + 2 = i.val then (a : ℂ) * f j else 0) =
      if h : 2 ≤ i.val then (a : ℂ) * f ⟨i.val - 2, by omega⟩ else 0 := by
    split_ifs with h
    · have hiff : ∀ j : Fin (n + 1), j.val + 2 = i.val ↔ j = ⟨i.val - 2, by omega⟩ := by
        intro j; simp [Fin.ext_iff]; omega
      simp_rw [hiff]
      simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      omega
  rw [s1, s2, s3, s4]

private lemma sum_edgeWeightR_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), edgeWeightR a i j ≤ 2 + 2 * a := by
  have h := congr_arg Complex.re (sum_edgeWeight_mul n a i (fun _ => 1))
  have hL : (∑ j : Fin (n + 1), edgeWeight a i j * 1).re =
      ∑ j : Fin (n + 1), edgeWeightR a i j := by
    simp [edgeWeight_eq_ofReal]
  rw [hL] at h
  rw [h]
  simp only [mul_one, Complex.add_re]
  have t1 : (if h : i.val + 2 ≤ n then (a : ℂ) else 0).re ≤ a := by
    split_ifs <;> simp [ha]
  have t2 : (if h : i.val + 1 ≤ n then (1 : ℂ) else 0).re ≤ 1 := by
    split_ifs <;> simp
  have t3 : (if h : 1 ≤ i.val then (1 : ℂ) else 0).re ≤ 1 := by
    split_ifs <;> simp
  have t4 : (if h : 2 ≤ i.val then (a : ℂ) else 0).re ≤ a := by
    split_ifs <;> simp [ha]
  linarith

private lemma mulVec_eq_sum_diff (n : ℕ) (a : ℝ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (A n a).mulVec v i = ∑ j : Fin (n + 1), edgeWeight a i j * (v i - v j) := by
  simp only [Matrix.mulVec, dotProduct, A]
  have h1 : ∀ j : Fin (n + 1),
      (if i = j then ∑ k : Fin (n + 1), edgeWeight a i k else -edgeWeight a i j) * v j =
      (if i = j then (∑ k : Fin (n + 1), edgeWeight a i k) * v j else 0) +
      (-(edgeWeight a i j * v j)) := by
    intro j
    split_ifs with hij
    · subst hij; rw [edgeWeight_self]; ring
    · ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

private lemma eigenvalue_bounds (n : ℕ) {a : ℝ} (ha : 0 < a) (μ : ℂ) (v : Fin (n + 1) → ℂ)
    (hv : v ≠ 0) (heig : (A n a).mulVec v = μ • v) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 4 + 4 * a := by
  let S : ℝ := ∑ i : Fin (n + 1), ((v i).re ^ 2 + (v i).im ^ 2)
  let R : ℝ := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    edgeWeightR a i j * ((v i - v j).re ^ 2 + (v i - v j).im ^ 2)
  have hS_pos : 0 < S := by
    have hex : ∃ i₀, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hi₀_pos : 0 < (v i₀).re ^ 2 + (v i₀).im ^ 2 := by
      by_contra hle
      have h0 : (v i₀).re ^ 2 + (v i₀).im ^ 2 = 0 := by
        nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      have hre : (v i₀).re = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      have him : (v i₀).im = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      exact hi₀ (Complex.ext hre him)
    have hle : (v i₀).re ^ 2 + (v i₀).im ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun i => (v i).re ^ 2 + (v i).im ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i₀)
    linarith
  have hQ1 : ∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i = μ * (S : ℂ) := by
    have hmul : ∀ i : Fin (n + 1),
        star (v i) * (A n a).mulVec v i = μ * (((v i).re ^ 2 + (v i).im ^ 2 : ℝ) : ℂ) := by
      intro i
      have hi := congr_fun heig i
      rw [hi]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hstar : star (v i) * v i = (((v i).re ^ 2 + (v i).im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]; simp; ring
        · rw [Complex.ofReal_im]; simp; ring
      rw [← mul_assoc, mul_comm (star (v i)) μ, mul_assoc, hstar]
    simp_rw [hmul, ← Finset.mul_sum, S, Complex.ofReal_sum]
  have hQ2 : (2 : ℂ) * ∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i = (R : ℂ) := by
    have hform : ∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (edgeWeightR a i j : ℂ) * (star (v i) * (v i - v j)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mulVec_eq_sum_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [edgeWeight_eq_ofReal]
      ring
    have hswap : ∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (edgeWeightR a i j : ℂ) * (star (v j) * (v j - v i)) := by
      rw [hform, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [edgeWeightR_symm]
    calc
      (2 : ℂ) * ∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i
          = (∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i) +
            (∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i) := by ring
      _ = (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (edgeWeightR a i j : ℂ) * (star (v i) * (v i - v j))) +
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (edgeWeightR a i j : ℂ) * (star (v j) * (v j - v i))) := by
            conv_lhs => lhs; rw [hform]
            conv_lhs => rhs; rw [hswap]
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ((edgeWeightR a i j * ((v i - v j).re ^ 2 + (v i - v j).im ^ 2) : ℝ) : ℂ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro j _
            have hdiff : star (v i) * (v i - v j) + star (v j) * (v j - v i) =
                (((v i - v j).re ^ 2 + (v i - v j).im ^ 2 : ℝ) : ℂ) := by
              apply Complex.ext
              · rw [Complex.ofReal_re]; simp; ring
              · rw [Complex.ofReal_im]; simp; ring
            rw [← mul_add, hdiff, ← Complex.ofReal_mul]
      _ = (R : ℂ) := by
            simp only [R, Complex.ofReal_sum]
  have hQR : ((2 * S : ℝ) : ℂ) * μ = (R : ℂ) := by
    calc
      ((2 * S : ℝ) : ℂ) * μ = (2 : ℂ) * (μ * (S : ℂ)) := by push_cast; ring
      _ = (2 : ℂ) * ∑ i : Fin (n + 1), star (v i) * (A n a).mulVec v i := by rw [hQ1]
      _ = (R : ℂ) := hQ2
  have him : 2 * S * μ.im = 0 := by
    have h := congr_arg Complex.im hQR
    simpa using h
  have hre : 2 * S * μ.re = R := by
    have h := congr_arg Complex.re hQR
    simpa using h
  have hμ_im : μ.im = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · linarith
    · exact h0
  have hR_nonneg : 0 ≤ R := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact mul_nonneg (edgeWeightR_nonneg ha.le i j) (by positivity)
  have hμ_nonneg : 0 ≤ μ.re := by nlinarith
  have hR_le : R ≤ 2 * (4 + 4 * a) * S := by
    have hpt : ∀ i j : Fin (n + 1),
        edgeWeightR a i j * ((v i - v j).re ^ 2 + (v i - v j).im ^ 2) ≤
        2 * (edgeWeightR a i j * ((v i).re ^ 2 + (v i).im ^ 2)) +
        2 * (edgeWeightR a i j * ((v j).re ^ 2 + (v j).im ^ 2)) := by
      intro i j
      have hw := edgeWeightR_nonneg ha.le i j
      have hsq : (v i - v j).re ^ 2 + (v i - v j).im ^ 2 ≤
          2 * ((v i).re ^ 2 + (v i).im ^ 2) + 2 * ((v j).re ^ 2 + (v j).im ^ 2) := by
        simp only [Complex.sub_re, Complex.sub_im]
        nlinarith [sq_nonneg ((v i).re + (v j).re), sq_nonneg ((v i).im + (v j).im)]
      nlinarith
    have hsum1 : R ≤
        2 * (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), edgeWeightR a i j) *
            ((v i).re ^ 2 + (v i).im ^ 2)) +
        2 * (∑ j : Fin (n + 1), (∑ i : Fin (n + 1), edgeWeightR a i j) *
            ((v j).re ^ 2 + (v j).im ^ 2)) := by
      have hA : R ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (2 * (edgeWeightR a i j * ((v i).re ^ 2 + (v i).im ^ 2)) +
           2 * (edgeWeightR a i j * ((v j).re ^ 2 + (v j).im ^ 2))) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
      have hB : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (2 * (edgeWeightR a i j * ((v i).re ^ 2 + (v i).im ^ 2)) +
           2 * (edgeWeightR a i j * ((v j).re ^ 2 + (v j).im ^ 2)))) =
          2 * (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), edgeWeightR a i j) *
              ((v i).re ^ 2 + (v i).im ^ 2)) +
          2 * (∑ j : Fin (n + 1), (∑ i : Fin (n + 1), edgeWeightR a i j) *
              ((v j).re ^ 2 + (v j).im ^ 2)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.sum_mul]
        · rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [← Finset.sum_mul]
      linarith
    have hb1 : ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), edgeWeightR a i j) *
        ((v i).re ^ 2 + (v i).im ^ 2) ≤ (2 + 2 * a) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_right (sum_edgeWeightR_le n ha.le i) (by positivity)
    have hb2 : ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), edgeWeightR a i j) *
        ((v j).re ^ 2 + (v j).im ^ 2) ≤ (2 + 2 * a) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j _
      have hsym : ∑ i : Fin (n + 1), edgeWeightR a i j = ∑ i : Fin (n + 1), edgeWeightR a j i :=
        Finset.sum_congr rfl (fun i _ => edgeWeightR_symm a i j)
      rw [hsym]
      exact mul_le_mul_of_nonneg_right (sum_edgeWeightR_le n ha.le j) (by positivity)
    linarith
  have hμ_le : μ.re ≤ 4 + 4 * a := by nlinarith
  exact ⟨hμ_im, hμ_nonneg, hμ_le⟩

private lemma head_ne_zero (n : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 16)
    (μ : ℂ) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (heig : (A n a).mulVec v = μ • v) :
    v 0 ≠ 0 := by
  intro hv0
  have ⟨hμ_im, hμ_nonneg, hμ_le⟩ := eigenvalue_bounds n ha0 μ v hv heig
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hμ_im])
  let V : ℕ → ℂ := fun k => if hk : k ≤ n then v ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hV0 : V 0 = 0 := by
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
    simp only [V, Nat.zero_le, ↓reduceDIte, h0, hv0]
  have hV_eq : ∀ k (hk : k ≤ n), V k = v ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => dif_pos hk
  have row_eq : ∀ k (hk : k ≤ n),
      μ * V k =
        (if k + 2 ≤ n then (a : ℂ) * (V k - V (k + 2)) else 0) +
        (if k + 1 ≤ n then V k - V (k + 1) else 0) +
        (if 1 ≤ k then V k - V (k - 1) else 0) +
        (if 2 ≤ k then (a : ℂ) * (V k - V (k - 2)) else 0) := by
    intro k hk
    let ik : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hi := congr_fun heig ik
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [mulVec_eq_sum_diff, sum_edgeWeight_mul] at hi
    dsimp only [ik] at hi
    have t1 : (if h : k + 2 ≤ n then (a : ℂ) * (v ik - v ⟨k + 2, by omega⟩) else 0) =
        if k + 2 ≤ n then (a : ℂ) * (V k - V (k + 2)) else 0 := by
      split_ifs with h
      · simp only [ik, hV_eq k hk, hV_eq (k + 2) h]
      · rfl
    have t2 : (if h : k + 1 ≤ n then v ik - v ⟨k + 1, by omega⟩ else 0) =
        if k + 1 ≤ n then V k - V (k + 1) else 0 := by
      split_ifs with h
      · simp only [ik, hV_eq k hk, hV_eq (k + 1) h]
      · rfl
    have t3 : (if h : 1 ≤ k then v ik - v ⟨k - 1, by omega⟩ else 0) =
        if 1 ≤ k then V k - V (k - 1) else 0 := by
      split_ifs with h
      · simp only [ik, hV_eq k hk, hV_eq (k - 1) (by omega)]
      · rfl
    have t4 : (if h : 2 ≤ k then (a : ℂ) * (v ik - v ⟨k - 2, by omega⟩) else 0) =
        if 2 ≤ k then (a : ℂ) * (V k - V (k - 2)) else 0 := by
      split_ifs with h
      · simp only [ik, hV_eq k hk, hV_eq (k - 2) (by omega)]
      · rfl
    rw [t1, t2, t3, t4] at hi
    rw [hi, hV_eq k hk]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    apply hv
    ext i
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    exact hv0
  · have hr0 := row_eq 0 (by omega)
    simp only [Nat.zero_add, Nat.reduceLeDiff, ↓reduceIte, add_zero, hV0, mul_zero,
      zero_sub] at hr0
    have hV1 : V 1 = 0 := by linear_combination hr0
    apply hv
    funext i
    fin_cases i
    · exact hv0
    · simpa [V] using hV1
  · have hrow0 := row_eq 0 (by omega)
    have h02 : 0 + 2 ≤ n := by omega
    have h01 : 0 + 1 ≤ n := by omega
    rw [if_pos h02, if_pos h01, if_neg (by omega), if_neg (by omega), hV0] at hrow0
    have haV2 : (a : ℂ) * V 2 = -V 1 := by linear_combination hrow0
    have hV1_ne : V 1 ≠ 0 := by
      intro hV1
      have hVall : ∀ k ≤ n, V k = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
          · have : k = 0 := by omega
            subst this; exact hV0
          · exact hV1
          · have hr := row_eq (k - 2) (by omega)
            have h1 : k - 2 + 2 ≤ n := by omega
            have h2 : k - 2 + 1 ≤ n := by omega
            rw [if_pos h1, if_pos h2] at hr
            have hm2 : V (k - 2) = 0 := ih (k - 2) (by omega) (by omega)
            have hm1 : V (k - 1) = 0 := ih (k - 1) (by omega) (by omega)
            have hk_eq : k - 2 + 2 = k := by omega
            have hk1_eq : k - 2 + 1 = k - 1 := by omega
            rw [hk_eq, hk1_eq, hm2, hm1] at hr
            have hs1 : (if 1 ≤ k - 2 then (0 : ℂ) - V (k - 2 - 1) else 0) = 0 := by
              split_ifs with h
              · rw [ih (k - 2 - 1) (by omega) (by omega), sub_zero]
              · rfl
            have hs2 : (if 2 ≤ k - 2 then (a : ℂ) * ((0 : ℂ) - V (k - 2 - 2)) else 0) = 0 := by
              split_ifs with h
              · rw [ih (k - 2 - 2) (by omega) (by omega), sub_zero, mul_zero]
              · rfl
            rw [hs1, hs2] at hr
            have haV : (a : ℂ) * V k = 0 := by linear_combination hr
            have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
            exact (mul_eq_zero.mp haV).resolve_left ha_ne
      apply hv
      funext i
      simpa [V, Nat.le_of_lt_succ i.isLt] using hVall i.val (Nat.le_of_lt_succ i.isLt)
    have hV1_norm_pos : 0 < ‖V 1‖ := norm_pos_iff.mpr hV1_ne
    by_cases hn_eq : n = 2
    · subst hn_eq
      have hr1 := row_eq 1 (by omega)
      simp only [Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, le_refl, add_zero, tsub_self, hV0,
        sub_zero] at hr1
      have hmul : (a : ℂ) * μ * V 1 = ((2 * a + 1 : ℝ) : ℂ) * V 1 := by
        calc
          (a : ℂ) * μ * V 1 = (a : ℂ) * (μ * V 1) := by ring
          _ = (a : ℂ) * ((V 1 - V 2) + V 1) := by rw [hr1]; ring
          _ = 2 * (a : ℂ) * V 1 - (a : ℂ) * V 2 := by ring
          _ = 2 * (a : ℂ) * V 1 - (-V 1) := by rw [haV2]
          _ = ((2 * a + 1 : ℝ) : ℂ) * V 1 := by push_cast; ring
      have hcancel : (a : ℂ) * μ = ((2 * a + 1 : ℝ) : ℂ) :=
        mul_right_cancel₀ hV1_ne hmul
      have hre := congr_arg Complex.re hcancel
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      nlinarith
    · have hn3 : 3 ≤ n := by omega
      have hgrowth : ∀ m ≤ n - 1, ∀ j ≤ m, 4 * ‖V j‖ ≤ ‖V (j + 1)‖ := by
        intro m
        induction m with
        | zero =>
          intro _ j hj
          have hj0 : j = 0 := by omega
          subst hj0
          rw [hV0, norm_zero, mul_zero]
          exact norm_nonneg _
        | succ m ihm =>
          intro hm j hj
          rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
          · exact ihm (by omega) j (by omega)
          · by_cases hm0 : m = 0
            · subst hm0
              have hn_aV2 : a * ‖V 2‖ = ‖V 1‖ := by
                calc
                  a * ‖V 2‖ = ‖(a : ℂ)‖ * ‖V 2‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
                  _ = ‖(a : ℂ) * V 2‖ := (norm_mul _ _).symm
                  _ = ‖-V 1‖ := by rw [haV2]
                  _ = ‖V 1‖ := norm_neg _
              nlinarith
            · have hm1 : 1 ≤ m := by omega
              have hrm := row_eq m (by omega)
              have hm2_le : m + 2 ≤ n := by omega
              have hm1_le : m + 1 ≤ n := by omega
              rw [if_pos hm2_le, if_pos hm1_le, if_pos hm1] at hrm
              have ih_m := ihm (by omega) m (le_refl m)
              have ih_m1 := ihm (by omega) (m - 1) (by omega)
              have hsplit : V (m + 1) =
                  (((2 + a + (if 2 ≤ m then a else 0) - μ.re : ℝ) : ℂ) * V m) -
                  V (m - 1) - (if 2 ≤ m then (a : ℂ) * V (m - 2) else 0) - (a : ℂ) * V (m + 2) := by
                rw [hμ_eq] at hrm
                by_cases h2m : 2 ≤ m <;> simp only [h2m, ↓reduceIte] at hrm ⊢ <;>
                  push_cast at hrm ⊢ <;> linear_combination hrm
              have htri : ‖V (m + 1)‖ ≤
                  |2 + a + (if 2 ≤ m then a else 0) - μ.re| * ‖V m‖ + ‖V (m - 1)‖ +
                  (if 2 ≤ m then a * ‖V (m - 2)‖ else 0) + a * ‖V (m + 2)‖ := by
                rw [hsplit]
                have h1 := norm_sub_le
                  ((((2 + a + (if 2 ≤ m then a else 0) - μ.re : ℝ) : ℂ) * V m) - V (m - 1) -
                    (if 2 ≤ m then (a : ℂ) * V (m - 2) else 0))
                  ((a : ℂ) * V (m + 2))
                have h2 := norm_sub_le
                  ((((2 + a + (if 2 ≤ m then a else 0) - μ.re : ℝ) : ℂ) * V m) - V (m - 1))
                  (if 2 ≤ m then (a : ℂ) * V (m - 2) else 0)
                have h3 := norm_sub_le
                  (((2 + a + (if 2 ≤ m then a else 0) - μ.re : ℝ) : ℂ) * V m)
                  (V (m - 1))
                have hc : ‖((2 + a + (if 2 ≤ m then a else 0) - μ.re : ℝ) : ℂ) * V m‖ =
                    |2 + a + (if 2 ≤ m then a else 0) - μ.re| * ‖V m‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have ha2 : ‖(a : ℂ) * V (m + 2)‖ = a * ‖V (m + 2)‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
                have ham2 : ‖if 2 ≤ m then (a : ℂ) * V (m - 2) else 0‖ =
                    if 2 ≤ m then a * ‖V (m - 2)‖ else 0 := by
                  split_ifs
                  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
                  · simp
                linarith
              have h_coeff : |2 + a + (if 2 ≤ m then a else 0) - μ.re| ≤ 2 + 3 * a := by
                split_ifs <;> rw [abs_le] <;> constructor <;> linarith
              have h_m1_eq : m - 1 + 1 = m := by omega
              rw [h_m1_eq] at ih_m1
              have h_m2_bound : (if 2 ≤ m then a * ‖V (m - 2)‖ else 0) ≤ a * ‖V (m - 1)‖ := by
                split_ifs with h2m
                · have ih_m2 := ihm (by omega) (m - 2) (by omega)
                  have h_m2_eq : m - 2 + 1 = m - 1 := by omega
                  rw [h_m2_eq] at ih_m2
                  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (V (m - 2))]) ha0.le
                · positivity
              have h_c_bound : |2 + a + (if 2 ≤ m then a else 0) - μ.re| * ‖V m‖ ≤
                  (2 + 3 * a) * ‖V m‖ :=
                mul_le_mul_of_nonneg_right h_coeff (norm_nonneg _)
              have h_main : 4 * a * ‖V (m + 1)‖ ≤ a * ‖V (m + 2)‖ := by
                have h_sum_le : ‖V (m + 1)‖ ≤
                    (2 + 3 * a) * ‖V m‖ + ‖V (m - 1)‖ + a * ‖V (m - 1)‖ + a * ‖V (m + 2)‖ := by
                  linarith
                have h_vm : 4 * ‖V m‖ ≤ ‖V (m + 1)‖ := ih_m
                have h_vm1 : 16 * ‖V (m - 1)‖ ≤ ‖V (m + 1)‖ := by linarith
                have h_am : a * ‖V m‖ ≤ (1 / 4) * a * ‖V (m + 1)‖ := by nlinarith
                have h_am1 : a * ‖V (m - 1)‖ ≤ (1 / 16) * a * ‖V (m + 1)‖ := by nlinarith
                have h_step1 : ‖V (m + 1)‖ ≤
                    (9 / 16 : ℝ) * ‖V (m + 1)‖ + (13 / 16 : ℝ) * a * ‖V (m + 1)‖ +
                      a * ‖V (m + 2)‖ := by
                  linarith
                have h_step2 : (13 / 16 : ℝ) * a * ‖V (m + 1)‖ ≤ (1 / 16 : ℝ) * ‖V (m + 1)‖ := by
                  nlinarith [norm_nonneg (V (m + 1))]
                have h_step3 : 4 * a * ‖V (m + 1)‖ ≤ (3 / 8 : ℝ) * ‖V (m + 1)‖ := by
                  nlinarith [norm_nonneg (V (m + 1))]
                linarith
              have h_cancel : 4 * ‖V (m + 1)‖ ≤ ‖V (m + 2)‖ := by nlinarith
              exact h_cancel
      have hpos_all : ∀ j, 1 ≤ j → j ≤ n → 0 < ‖V j‖ := by
        intro j hj1
        induction j with
        | zero => omega
        | succ j ihj =>
          intro hj_le
          by_cases hj0 : j = 0
          · subst hj0; exact hV1_norm_pos
          · have h1 := ihj (by omega) (by omega)
            have h2 := hgrowth (n - 1) (le_refl _) j (by omega)
            linarith
      have h_last_ge := hgrowth (n - 1) (le_refl _) (n - 1) (le_refl _)
      have h_n_eq : n - 1 + 1 = n := by omega
      rw [h_n_eq] at h_last_ge
      have h_prev_ge := hgrowth (n - 1) (le_refl _) (n - 2) (by omega)
      have h_n1_eq : n - 2 + 1 = n - 1 := by omega
      rw [h_n1_eq] at h_prev_ge
      have h_prev2_ge := hgrowth (n - 1) (le_refl _) (n - 3) (by omega)
      have h_n2_eq : n - 3 + 1 = n - 2 := by omega
      rw [h_n2_eq] at h_prev2_ge
      have h_nm1_pos : 0 < ‖V (n - 1)‖ := hpos_all (n - 1) (by omega) (by omega)
      have hrn1 := row_eq (n - 1) (by omega)
      have hn1_not : ¬ (n - 1 + 2 ≤ n) := by omega
      have hn1_1 : n - 1 + 1 ≤ n := by omega
      have hn1_m1 : 1 ≤ n - 1 := by omega
      have hn1_m2 : 2 ≤ n - 1 := by omega
      have h_nm2 : n - 1 - 1 = n - 2 := by omega
      have h_nm3 : n - 1 - 2 = n - 3 := by omega
      rw [if_neg hn1_not, if_pos hn1_1, if_pos hn1_m1, if_pos hn1_m2, h_n_eq, h_nm2, h_nm3] at hrn1
      have hsplit_n : V n =
          ((2 + a - μ.re : ℝ) : ℂ) * V (n - 1) - V (n - 2) - (a : ℂ) * V (n - 3) := by
        rw [hμ_eq] at hrn1
        push_cast at hrn1 ⊢
        linear_combination hrn1
      have htri_n : ‖V n‖ ≤ |2 + a - μ.re| * ‖V (n - 1)‖ + ‖V (n - 2)‖ + a * ‖V (n - 3)‖ := by
        rw [hsplit_n]
        have h1 := norm_sub_le (((2 + a - μ.re : ℝ) : ℂ) * V (n - 1) - V (n - 2)) ((a : ℂ) * V (n - 3))
        have h2 := norm_sub_le (((2 + a - μ.re : ℝ) : ℂ) * V (n - 1)) (V (n - 2))
        have hc : ‖((2 + a - μ.re : ℝ) : ℂ) * V (n - 1)‖ = |2 + a - μ.re| * ‖V (n - 1)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have ha3 : ‖(a : ℂ) * V (n - 3)‖ = a * ‖V (n - 3)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
        linarith
      have h_coeff_n : |2 + a - μ.re| ≤ 2 + 3 * a := by
        rw [abs_le]
        constructor <;> linarith
      have h_c_n : |2 + a - μ.re| * ‖V (n - 1)‖ ≤ (2 + 3 * a) * ‖V (n - 1)‖ :=
        mul_le_mul_of_nonneg_right h_coeff_n (norm_nonneg _)
      have h_vnm3_le : 16 * ‖V (n - 3)‖ ≤ ‖V (n - 1)‖ := by linarith
      have h_avnm3 : a * ‖V (n - 3)‖ ≤ (1 / 16) * a * ‖V (n - 1)‖ := by nlinarith
      have h_anm1 : (3 + 1 / 16 : ℝ) * a * ‖V (n - 1)‖ < (1 / 4 : ℝ) * ‖V (n - 1)‖ := by nlinarith
      linarith

end OMA.S_mo_416732

section
open OMA.S_mo_416732

theorem OMA.solution : type_of% @OMA.S_mo_416732.main := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro n a ha0 ha1 μ v hv heig
  have hv0 : v 0 ≠ 0 := head_ne_zero n ha0 ha1 μ v hv heig
  refine ⟨hv0, ?_⟩
  let w : Fin (n + 1) → ℂ := fun i => v (Fin.rev i)
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hv
    funext i
    have hi := congr_fun hw (Fin.rev i)
    simpa [w, Fin.rev_rev] using hi
  have hA_rev : ∀ i j : Fin (n + 1), A n a (Fin.rev i) (Fin.rev j) = A n a i j := by
    intro i j
    have hew : ∀ x y : Fin (n + 1), edgeWeight a (Fin.rev x) (Fin.rev y) = edgeWeight a x y := by
      intro x y
      have hx := x.isLt
      have hy := y.isLt
      unfold edgeWeight
      simp only [Fin.val_rev]
      split_ifs <;> first | rfl | omega
    unfold A
    simp only [Fin.rev_inj]
    split_ifs with hij
    · rw [← Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_bijective)]
      refine Finset.sum_congr rfl ?_
      intro k _
      exact hew i k
    · rw [hew i j]
  have hw_eig : (A n a).mulVec w = μ • w := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w]
    have hsum : ∑ j : Fin (n + 1), A n a i j * v (Fin.rev j) =
        ∑ j : Fin (n + 1), A n a (Fin.rev i) (Fin.rev j) * v (Fin.rev j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hA_rev]
    have hcomp : ∑ j : Fin (n + 1), A n a (Fin.rev i) (Fin.rev j) * v (Fin.rev j) =
        ∑ k : Fin (n + 1), A n a (Fin.rev i) k * v k :=
      Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_bijective)
        (fun j => A n a (Fin.rev i) (Fin.rev j) * v (Fin.rev j))
        (fun k => A n a (Fin.rev i) k * v k) (fun _ => rfl)
    rw [hsum, hcomp]
    have hi := congr_fun heig (Fin.rev i)
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hi
  have hw0 : w 0 ≠ 0 := head_ne_zero n ha0 ha1 μ w hw_ne hw_eig
  simpa [w, Fin.rev_zero] using hw0

end
