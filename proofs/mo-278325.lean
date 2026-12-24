import OMAStatements.S_mo_278325

open scoped Manifold ContDiff Topology

namespace MO278325Proof

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mkE3 (u v s : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u, v, s]

@[simp] lemma mkE3_zero (u v s : ℝ) : (mkE3 u v s) 0 = u := rfl
@[simp] lemma mkE3_one (u v s : ℝ) : (mkE3 u v s) 1 = v := rfl
@[simp] lemma mkE3_two (u v s : ℝ) : (mkE3 u v s) 2 = s := rfl

lemma eq_mkE3 (p : E3) : p = mkE3 (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> rfl

lemma dist_coord_le (p q : E3) (i : Fin 3) : |p i - q i| ≤ dist p q := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le p q i

lemma dist_le_sum_abs (p q : E3) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| + |p 2 - q 2| := by
  rw [EuclideanSpace.dist_eq]
  have h0 : 0 ≤ |p 0 - q 0| := abs_nonneg _
  have h1 : 0 ≤ |p 1 - q 1| := abs_nonneg _
  have h2 : 0 ≤ |p 2 - q 2| := abs_nonneg _
  have hsum : ∑ i : Fin 3, dist (p i) (q i) ^ 2 =
      |p 0 - q 0| ^ 2 + |p 1 - q 1| ^ 2 + |p 2 - q 2| ^ 2 := by
    simp [Fin.sum_univ_three, Real.dist_eq]
  rw [hsum]
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith

/-- Golden ratio `phiG = (1 + √5) / 2`. -/
noncomputable def phiG : ℝ := (1 + Real.sqrt 5) / 2

/-- Unstable eigenvalue `lamG = phiG² = (3 + √5) / 2` of Arnold's cat map `[[2,1],[1,1]]`. -/
noncomputable def lamG : ℝ := phiG ^ 2

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

lemma phiG_sq : phiG ^ 2 = phiG + 1 := by
  unfold phiG; nlinarith [sqrt5_sq]

lemma phiG_gt_one : 1 < phiG := by
  unfold phiG; linarith [sqrt5_gt_two]

lemma phiG_lt_two : phiG < 2 := by
  unfold phiG; linarith [sqrt5_lt_three]

lemma lamG_eq : lamG = (3 + Real.sqrt 5) / 2 := by
  unfold lamG; rw [phiG_sq]; unfold phiG; ring

lemma lamG_gt_two : 2 < lamG := by
  rw [lamG_eq]; linarith [sqrt5_gt_two]

lemma lamG_lt_three : lamG < 3 := by
  rw [lamG_eq]; linarith [sqrt5_lt_three]

lemma lamG_pos : 0 < lamG := by linarith [lamG_gt_two]

lemma lamG_ne_zero : lamG ≠ 0 := ne_of_gt lamG_pos

lemma lamG_inv_eq : lamG⁻¹ = (3 - Real.sqrt 5) / 2 := by
  have h : lamG * ((3 - Real.sqrt 5) / 2) = 1 := by
    rw [lamG_eq]; nlinarith [sqrt5_sq]
  exact inv_eq_of_mul_eq_one_right h

lemma lamG_inv_eq_sub : lamG⁻¹ = 2 - phiG := by
  rw [lamG_inv_eq]; unfold phiG; ring

lemma lamG_mul_phiG : lamG * phiG = 2 * phiG + 1 := by
  unfold lamG; nlinarith [phiG_sq]

lemma lamG_inv_mul_phiG : lamG⁻¹ * phiG = phiG - 1 := by
  rw [lamG_inv_eq_sub]; nlinarith [phiG_sq]

noncomputable def coordA (u v : ℝ) : ℝ := (u * phiG + v) / (phiG ^ 2 + 1)
noncomputable def coordB (u v : ℝ) : ℝ := (u - v * phiG) / (phiG ^ 2 + 1)
noncomputable def latU (m n : ℤ) : ℝ := (m : ℝ) * phiG + (n : ℝ)
noncomputable def latV (m n : ℤ) : ℝ := (m : ℝ) - (n : ℝ) * phiG

lemma lat_norm_sq (m n : ℤ) :
    latU m n ^ 2 + latV m n ^ 2 = (phiG ^ 2 + 1) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
  unfold latU latV; ring

lemma coordA_add_lat (u v : ℝ) (m n : ℤ) :
    coordA (u + latU m n) (v + latV m n) = coordA u v + (m : ℝ) := by
  unfold coordA latU latV
  have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
  field_simp [hden]; ring

lemma coordB_add_lat (u v : ℝ) (m n : ℤ) :
    coordB (u + latU m n) (v + latV m n) = coordB u v + (n : ℝ) := by
  unfold coordB latU latV
  have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
  field_simp [hden]; ring

lemma latU_cat (m n : ℤ) : lamG * latU m n = latU (2 * m + n) (m + n) := by
  unfold latU; push_cast
  have h1 := lamG_mul_phiG
  have h2 : lamG = phiG + 1 := by unfold lamG; exact phiG_sq
  calc lamG * ((m : ℝ) * phiG + (n : ℝ))
      = (m : ℝ) * (lamG * phiG) + (n : ℝ) * lamG := by ring
    _ = (m : ℝ) * (2 * phiG + 1) + (n : ℝ) * (phiG + 1) := by rw [h1, h2]
    _ = (2 * (m : ℝ) + (n : ℝ)) * phiG + ((m : ℝ) + (n : ℝ)) := by ring

lemma latV_cat (m n : ℤ) : lamG⁻¹ * latV m n = latV (2 * m + n) (m + n) := by
  unfold latV; push_cast
  have h1 := lamG_inv_mul_phiG
  have h2 := lamG_inv_eq_sub
  calc lamG⁻¹ * ((m : ℝ) - (n : ℝ) * phiG)
      = (m : ℝ) * lamG⁻¹ - (n : ℝ) * (lamG⁻¹ * phiG) := by ring
    _ = (m : ℝ) * (2 - phiG) - (n : ℝ) * (phiG - 1) := by rw [h1, h2]
    _ = (2 * (m : ℝ) + (n : ℝ)) - ((m : ℝ) + (n : ℝ)) * phiG := by ring

lemma latU_cat_inv (m n : ℤ) : lamG⁻¹ * latU m n = latU (m - n) (-m + 2 * n) := by
  have h := latU_cat (m - n) (-m + 2 * n)
  have hm : 2 * (m - n) + (-m + 2 * n) = m := by ring
  have hn : (m - n) + (-m + 2 * n) = n := by ring
  rw [hm, hn] at h
  calc lamG⁻¹ * latU m n = lamG⁻¹ * (lamG * latU (m - n) (-m + 2 * n)) := by rw [h]
    _ = latU (m - n) (-m + 2 * n) := by field_simp [lamG_ne_zero]

lemma latV_cat_inv (m n : ℤ) : lamG * latV m n = latV (m - n) (-m + 2 * n) := by
  have h := latV_cat (m - n) (-m + 2 * n)
  have hm : 2 * (m - n) + (-m + 2 * n) = m := by ring
  have hn : (m - n) + (-m + 2 * n) = n := by ring
  rw [hm, hn] at h
  calc lamG * latV m n = lamG * (lamG⁻¹ * latV (m - n) (-m + 2 * n)) := by rw [h]
    _ = latV (m - n) (-m + 2 * n) := by field_simp [lamG_ne_zero]

noncomputable def roof (u v : ℝ) : ℝ :=
  1 + (Real.sqrt 2 / 100) * (1 - Real.cos (2 * Real.pi * coordA u v))

lemma roof_ge_one (u v : ℝ) : 1 ≤ roof u v := by
  unfold roof
  have h1 : Real.cos (2 * Real.pi * coordA u v) ≤ 1 := Real.cos_le_one _
  nlinarith [Real.sqrt_nonneg 2]

lemma roof_le (u v : ℝ) : roof u v ≤ 103 / 100 := by
  unfold roof
  have h1 : -1 ≤ Real.cos (2 * Real.pi * coordA u v) := Real.neg_one_le_cos _
  have h2 : Real.sqrt 2 < 3 / 2 := by
    have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [Real.sqrt_nonneg 2]

lemma roof_zero : roof 0 0 = 1 := by
  unfold roof coordA; simp

lemma roof_periodic (u v : ℝ) (m n : ℤ) :
    roof (u + latU m n) (v + latV m n) = roof u v := by
  unfold roof
  rw [coordA_add_lat]
  have : 2 * Real.pi * (coordA u v + (m : ℝ)) =
      2 * Real.pi * coordA u v + (m : ℤ) * (2 * Real.pi) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

noncomputable def tauFun (p : E3) : E3 :=
  mkE3 (lamG * p 0) (lamG⁻¹ * p 1) (p 2 - roof (p 0) (p 1))

noncomputable def tauInvFun (p : E3) : E3 :=
  mkE3 (lamG⁻¹ * p 0) (lamG * p 1) (p 2 + roof (lamG⁻¹ * p 0) (lamG * p 1))

noncomputable def tauEquiv : Equiv.Perm E3 where
  toFun := tauFun
  invFun := tauInvFun
  left_inv p := by
    ext i; fin_cases i <;> simp [tauFun, tauInvFun, lamG_ne_zero]
  right_inv p := by
    ext i; fin_cases i <;> simp [tauFun, tauInvFun, lamG_ne_zero]

noncomputable def tauPow (k : ℤ) : Equiv.Perm E3 := tauEquiv ^ k

noncomputable def transFun (m n : ℤ) (p : E3) : E3 :=
  mkE3 (p 0 + latU m n) (p 1 + latV m n) (p 2)

def catZ (m n : ℤ) : ℤ × ℤ := (2 * m + n, m + n)
def catZInv (m n : ℤ) : ℤ × ℤ := (m - n, -m + 2 * n)

def catZEquiv : Equiv.Perm (ℤ × ℤ) where
  toFun p := catZ p.1 p.2
  invFun p := catZInv p.1 p.2
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp only [catZ, catZInv, Prod.mk.injEq]
    constructor <;> ring
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp only [catZ, catZInv, Prod.mk.injEq]
    constructor <;> ring

noncomputable def deckAct (m n k : ℤ) (p : E3) : E3 :=
  transFun m n (tauPow k p)

lemma tauPow_zero_coord (k : ℤ) (p : E3) :
    (tauPow k p) 0 = lamG ^ k * p 0 := by
  induction k using Int.induction_on with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow, zpow_add, zpow_one]
    change (tauEquiv (tauPow i p)) 0 = _
    simp only [tauEquiv, Equiv.coe_fn_mk, tauFun, mkE3_zero, ih]
    rw [zpow_add₀ lamG_ne_zero, zpow_one]; ring
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + (-(i : ℤ)) by ring, tauPow, zpow_add, zpow_neg_one]
    change (tauEquiv.symm (tauPow (-(i : ℤ)) p)) 0 = _
    simp only [tauEquiv, Equiv.coe_fn_symm_mk, tauInvFun, mkE3_zero, ih]
    rw [zpow_add₀ lamG_ne_zero, zpow_neg_one]; ring

lemma tauPow_one_coord (k : ℤ) (p : E3) :
    (tauPow k p) 1 = lamG ^ (-k) * p 1 := by
  induction k using Int.induction_on with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow, zpow_add, zpow_one]
    change (tauEquiv (tauPow i p)) 1 = _
    simp only [tauEquiv, Equiv.coe_fn_mk, tauFun, mkE3_one, ih]
    rw [show -(1 + (i : ℤ)) = (-1 : ℤ) + (-(i : ℤ)) by ring,
        zpow_add₀ lamG_ne_zero, zpow_neg_one]; ring
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + (-(i : ℤ)) by ring, tauPow, zpow_add, zpow_neg_one]
    change (tauEquiv.symm (tauPow (-(i : ℤ)) p)) 1 = _
    simp only [tauEquiv, Equiv.coe_fn_symm_mk, tauInvFun, mkE3_one, ih]
    rw [show -((-1 : ℤ) + -(i : ℤ)) = (1 : ℤ) + (i : ℤ) by ring,
        zpow_add₀ lamG_ne_zero, zpow_one]; ring

lemma tauPow_two_le_nat (k : ℕ) (p : E3) :
    (tauPow (k : ℤ) p) 2 ≤ p 2 - (k : ℝ) := by
  induction k with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show ((i + 1 : ℕ) : ℤ) = 1 + (i : ℤ) by omega, tauPow, zpow_add, zpow_one]
    change (tauEquiv (tauPow i p)) 2 ≤ _
    simp only [tauEquiv, Equiv.coe_fn_mk, tauFun, mkE3_two]
    have hr := roof_ge_one ((tauPow i p) 0) ((tauPow i p) 1)
    push_cast; linarith

lemma tauPow_two_ge_nat (k : ℕ) (p : E3) :
    p 2 - (k : ℝ) * (103 / 100) ≤ (tauPow (k : ℤ) p) 2 := by
  induction k with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show ((i + 1 : ℕ) : ℤ) = 1 + (i : ℤ) by omega, tauPow, zpow_add, zpow_one]
    change _ ≤ (tauEquiv (tauPow i p)) 2
    simp only [tauEquiv, Equiv.coe_fn_mk, tauFun, mkE3_two]
    have hr := roof_le ((tauPow i p) 0) ((tauPow i p) 1)
    push_cast; linarith

lemma tauPow_two_ge_neg_nat (k : ℕ) (p : E3) :
    p 2 + (k : ℝ) ≤ (tauPow (-(k : ℤ)) p) 2 := by
  induction k with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show -((i + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(i : ℤ)) by omega, tauPow, zpow_add, zpow_neg_one]
    change _ ≤ (tauEquiv.symm (tauPow (-(i : ℤ)) p)) 2
    simp only [tauEquiv, Equiv.coe_fn_symm_mk, tauInvFun, mkE3_two]
    have hr := roof_ge_one (lamG⁻¹ * (tauPow (-(i : ℤ)) p) 0) (lamG * (tauPow (-(i : ℤ)) p) 1)
    push_cast; linarith

lemma tauPow_two_le_neg_nat (k : ℕ) (p : E3) :
    (tauPow (-(k : ℤ)) p) 2 ≤ p 2 + (k : ℝ) * (103 / 100) := by
  induction k with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show -((i + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(i : ℤ)) by omega, tauPow, zpow_add, zpow_neg_one]
    change (tauEquiv.symm (tauPow (-(i : ℤ)) p)) 2 ≤ _
    simp only [tauEquiv, Equiv.coe_fn_symm_mk, tauInvFun, mkE3_two]
    have hr := roof_le (lamG⁻¹ * (tauPow (-(i : ℤ)) p) 0) (lamG * (tauPow (-(i : ℤ)) p) 1)
    push_cast; linarith

lemma tauFun_transFun (m n : ℤ) (p : E3) :
    tauFun (transFun m n p) = transFun (2 * m + n) (m + n) (tauFun p) := by
  ext i; fin_cases i
  · simp [tauFun, transFun, mul_add, latU_cat]
  · simp [tauFun, transFun, mul_add, latV_cat]
  · simp [tauFun, transFun, roof_periodic]

lemma tauInvFun_transFun (m n : ℤ) (p : E3) :
    tauInvFun (transFun m n p) = transFun (m - n) (-m + 2 * n) (tauInvFun p) := by
  ext i; fin_cases i
  · simp [tauInvFun, transFun, mul_add, latU_cat_inv]
  · simp [tauInvFun, transFun, mul_add, latV_cat_inv]
  · simp only [tauInvFun, transFun, mkE3_zero, mkE3_one, mkE3_two, mul_add,
      latU_cat_inv, latV_cat_inv, roof_periodic]

lemma tauPow_transFun (k m n : ℤ) (p : E3) :
    tauPow k (transFun m n p) =
      transFun ((catZEquiv ^ k) (m, n)).1 ((catZEquiv ^ k) (m, n)).2 (tauPow k p) := by
  induction k using Int.induction_on with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow, zpow_add, zpow_one, zpow_add, zpow_one]
    change tauFun (tauPow i (transFun m n p)) = _
    rw [ih, tauFun_transFun]; rfl
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + (-(i : ℤ)) by ring, tauPow, zpow_add, zpow_neg_one,
      zpow_add, zpow_neg_one]
    change tauInvFun (tauPow (-(i : ℤ)) (transFun m n p)) = _
    rw [ih, tauInvFun_transFun]; rfl

lemma transFun_transFun (m₁ n₁ m₂ n₂ : ℤ) (p : E3) :
    transFun m₁ n₁ (transFun m₂ n₂ p) = transFun (m₁ + m₂) (n₁ + n₂) p := by
  ext i; fin_cases i
  · simp [transFun, latU]; ring
  · simp [transFun, latV]; ring
  · simp [transFun]

lemma catZEquiv_zpow_neg (j a b : ℤ) :
    (catZEquiv ^ j) (-a, -b) = (-((catZEquiv ^ j) (a, b)).1, -((catZEquiv ^ j) (a, b)).2) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ r ihr =>
    rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one]
    change catZ ((catZEquiv ^ (r : ℤ)) (-a, -b)).1 ((catZEquiv ^ (r : ℤ)) (-a, -b)).2 =
      (-(catZ ((catZEquiv ^ (r : ℤ)) (a, b)).1 ((catZEquiv ^ (r : ℤ)) (a, b)).2).1,
       -(catZ ((catZEquiv ^ (r : ℤ)) (a, b)).1 ((catZEquiv ^ (r : ℤ)) (a, b)).2).2)
    rw [ihr]; simp only [catZ, Prod.mk.injEq]; constructor <;> ring
  | pred r ihr =>
    rw [show -(r : ℤ) - 1 = (-1 : ℤ) + (-(r : ℤ)) by ring, zpow_add, zpow_neg_one]
    change catZInv ((catZEquiv ^ (-(r : ℤ))) (-a, -b)).1 ((catZEquiv ^ (-(r : ℤ))) (-a, -b)).2 =
      (-(catZInv ((catZEquiv ^ (-(r : ℤ))) (a, b)).1 ((catZEquiv ^ (-(r : ℤ))) (a, b)).2).1,
       -(catZInv ((catZEquiv ^ (-(r : ℤ))) (a, b)).1 ((catZEquiv ^ (-(r : ℤ))) (a, b)).2).2)
    rw [ihr]; simp only [catZInv, Prod.mk.injEq]; constructor <;> ring

lemma deckAct_zero (p : E3) : deckAct 0 0 0 p = p := by
  ext i; fin_cases i <;> simp [deckAct, transFun, tauPow, latU, latV]

lemma deckAct_comp (m₁ n₁ k₁ m₂ n₂ k₂ : ℤ) (p : E3) :
    deckAct m₂ n₂ k₂ (deckAct m₁ n₁ k₁ p) =
      deckAct (m₂ + ((catZEquiv ^ k₂) (m₁, n₁)).1)
              (n₂ + ((catZEquiv ^ k₂) (m₁, n₁)).2) (k₂ + k₁) p := by
  unfold deckAct
  rw [tauPow_transFun, transFun_transFun]
  have htau : tauPow k₂ (tauPow k₁ p) = tauPow (k₂ + k₁) p := by
    simp [tauPow, ← Equiv.Perm.mul_apply, ← zpow_add]
  rw [htau]

lemma deckAct_inv (m n k : ℤ) (p : E3) :
    deckAct ((catZEquiv ^ (-k)) (-m, -n)).1 ((catZEquiv ^ (-k)) (-m, -n)).2 (-k)
      (deckAct m n k p) = p := by
  rw [deckAct_comp, catZEquiv_zpow_neg]
  have h1 : -((catZEquiv ^ (-k)) (m, n)).1 + ((catZEquiv ^ (-k)) (m, n)).1 = 0 := by ring
  have h2 : -((catZEquiv ^ (-k)) (m, n)).2 + ((catZEquiv ^ (-k)) (m, n)).2 = 0 := by ring
  have h3 : -k + k = 0 := by ring
  rw [h1, h2, h3, deckAct_zero]

def deckRel (p q : E3) : Prop :=
  ∃ m n k : ℤ, q = deckAct m n k p

lemma deckRel_refl (p : E3) : deckRel p p := ⟨0, 0, 0, (deckAct_zero p).symm⟩

lemma deckRel_symm {p q : E3} (h : deckRel p q) : deckRel q p := by
  rcases h with ⟨m, n, k, rfl⟩
  exact ⟨_, _, -k, (deckAct_inv m n k p).symm⟩

lemma deckRel_trans {p q r : E3} (h1 : deckRel p q) (h2 : deckRel q r) : deckRel p r := by
  rcases h1 with ⟨m₁, n₁, k₁, rfl⟩
  rcases h2 with ⟨m₂, n₂, k₂, rfl⟩
  exact ⟨_, _, _, deckAct_comp m₁ n₁ k₁ m₂ n₂ k₂ p⟩

instance deckSetoid : Setoid E3 where
  r := deckRel
  iseqv := ⟨deckRel_refl, deckRel_symm, deckRel_trans⟩

def Mr : Type := Quotient deckSetoid

instance : TopologicalSpace Mr := instTopologicalSpaceQuotient

def proj : E3 → Mr := Quotient.mk deckSetoid

lemma proj_deckAct (m n k : ℤ) (p : E3) : proj (deckAct m n k p) = proj p :=
  Quotient.sound (deckRel_symm ⟨m, n, k, rfl⟩)

lemma deckAct_eq_zero_of_dist_lt {p : E3} {m n k : ℤ}
    (h : dist p (deckAct m n k p) < 1 / 4) : m = 0 ∧ n = 0 ∧ k = 0 := by
  have hcoord : ∀ i : Fin 3, |p i - (deckAct m n k p) i| < 1 / 4 :=
    fun i => lt_of_le_of_lt (dist_coord_le p (deckAct m n k p) i) h
  have hk : k = 0 := by
    have h2 := hcoord 2
    simp only [deckAct, transFun, mkE3_two] at h2
    by_cases hkpos : (0 : ℤ) < k
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hkpos)
      have hj1 : 1 ≤ j := by omega
      have hle := tauPow_two_le_nat j p
      rw [← hj] at hle
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have : (1 : ℝ) ≤ p 2 - (tauPow k p) 2 := by linarith
      rw [abs_of_nonneg (by linarith)] at h2; linarith
    · by_cases hkneg : k < 0
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hj1 : 1 ≤ j := by omega
        have hk_eq : k = -(j : ℤ) := by omega
        have hge := tauPow_two_ge_neg_nat j p
        rw [← hk_eq] at hge
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have : (1 : ℝ) ≤ (tauPow k p) 2 - p 2 := by linarith
        rw [abs_of_neg (by linarith)] at h2; linarith
      · omega
  subst hk
  have h0 := hcoord 0
  have h1 := hcoord 1
  simp only [deckAct, transFun, tauPow, zpow_zero, Equiv.Perm.coe_one, id_eq,
    mkE3_zero, mkE3_one] at h0 h1
  have hsq : latU m n ^ 2 + latV m n ^ 2 < 1 / 8 := by
    have h0' : |latU m n| < 1 / 4 := by
      have : p 0 - (p 0 + latU m n) = -latU m n := by ring
      rw [this, abs_neg] at h0; exact h0
    have h1' : |latV m n| < 1 / 4 := by
      have : p 1 - (p 1 + latV m n) = -latV m n := by ring
      rw [this, abs_neg] at h1; exact h1
    nlinarith [sq_abs (latU m n), sq_abs (latV m n), abs_nonneg (latU m n), abs_nonneg (latV m n)]
  rw [lat_norm_sq] at hsq
  have hφ : (2 : ℝ) < phiG ^ 2 + 1 := by nlinarith [phiG_gt_one]
  have hmn : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < 1 := by nlinarith
  have hm : m = 0 := by
    by_contra hm0
    have h1z : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm0 with hlt | hgt <;> nlinarith
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h1z
    nlinarith
  have hn : n = 0 := by
    by_contra hn0
    have h1z : (1 : ℤ) ≤ n ^ 2 := by rcases lt_or_gt_of_ne hn0 with hlt | hgt <;> nlinarith
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h1z
    nlinarith
  exact ⟨hm, hn, rfl⟩

/-! ### Smoothness of `roof`, `tauFun`, `tauPow`, `deckAct` -/

lemma contDiff_mkE3 {f₀ f₁ f₂ : E3 → ℝ}
    (h0 : ContDiff ℝ (⊤ : ℕ∞) f₀) (h1 : ContDiff ℝ (⊤ : ℕ∞) f₁)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) f₂) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => mkE3 (f₀ p) (f₁ p) (f₂ p)) := by
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => ![f₀ p, f₁ p, f₂ p]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff).comp hpi

lemma contDiff_coord_apply (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_roof_E3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => roof (p 0) (p 1)) := by
  unfold roof coordA
  have h0 := contDiff_coord_apply 0
  have h1 := contDiff_coord_apply 1
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => (p 0 * phiG + p 1) / (phiG ^ 2 + 1)) :=
    ((h0.mul contDiff_const).add h1).div_const _
  exact contDiff_const.add
    (contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul hA))))

lemma contDiff_tauFun : ContDiff ℝ (⊤ : ℕ∞) tauFun := by
  unfold tauFun
  exact contDiff_mkE3
    (contDiff_const.mul (contDiff_coord_apply 0))
    (contDiff_const.mul (contDiff_coord_apply 1))
    ((contDiff_coord_apply 2).sub contDiff_roof_E3)

lemma contDiff_tauInvFun : ContDiff ℝ (⊤ : ℕ∞) tauInvFun := by
  unfold tauInvFun
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => mkE3 (lamG⁻¹ * p 0) (lamG * p 1) 0) :=
    contDiff_mkE3
      (contDiff_const.mul (contDiff_coord_apply 0))
      (contDiff_const.mul (contDiff_coord_apply 1))
      contDiff_const
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => roof (lamG⁻¹ * p 0) (lamG * p 1)) := by
    have hcomp := contDiff_roof_E3.comp hL
    have heq : ((fun p : E3 => roof (p 0) (p 1)) ∘
        fun p : E3 => mkE3 (lamG⁻¹ * p 0) (lamG * p 1) 0) =
        (fun p : E3 => roof (lamG⁻¹ * p 0) (lamG * p 1)) := by
      funext p; rfl
    rwa [heq] at hcomp
  exact contDiff_mkE3
    (contDiff_const.mul (contDiff_coord_apply 0))
    (contDiff_const.mul (contDiff_coord_apply 1))
    ((contDiff_coord_apply 2).add hr)

lemma contDiff_tauPow (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (tauPow k : E3 → E3) := by
  induction k using Int.induction_on with
  | zero =>
    simpa [tauPow] using (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (id : E3 → E3))
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow, zpow_add, zpow_one]
    exact contDiff_tauFun.comp ih
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + (-(i : ℤ)) by ring, tauPow, zpow_add, zpow_neg_one]
    exact contDiff_tauInvFun.comp ih

lemma contDiff_transFun (m n : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (transFun m n) :=
  contDiff_mkE3
    ((contDiff_coord_apply 0).add contDiff_const)
    ((contDiff_coord_apply 1).add contDiff_const)
    (contDiff_coord_apply 2)

lemma contDiff_deckAct (m n k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (deckAct m n k) :=
  (contDiff_transFun m n).comp (contDiff_tauPow k)

lemma continuous_deckAct (m n k : ℤ) : Continuous (deckAct m n k) :=
  (contDiff_deckAct m n k).continuous

/-! ### Topological properties of `Mr`: Open map, Connected, Compact, SecondCountable, T2 -/

lemma isOpenMap_proj : IsOpenMap proj := by
  intro U hU
  change IsOpen (proj ⁻¹' (proj '' U))
  have hpre : proj ⁻¹' (proj '' U) = ⋃ (g : ℤ × ℤ × ℤ), (deckAct g.1 g.2.1 g.2.2) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hqU, hqp⟩
      obtain ⟨m, n, k, hq⟩ := Quotient.exact hqp.symm
      exact ⟨(m, n, k), by rwa [← hq]⟩
    · rintro ⟨⟨m, n, k⟩, hmem⟩
      exact ⟨deckAct m n k p, hmem, proj_deckAct m n k p⟩
  rw [hpre]
  exact isOpen_iUnion fun g => hU.preimage (continuous_deckAct g.1 g.2.1 g.2.2)

lemma continuous_proj : Continuous proj := continuous_quot_mk

lemma surjective_proj : Function.Surjective proj := Quotient.mk_surjective

instance : ConnectedSpace Mr :=
  connectedSpace_iff_univ.mpr <| by
    rw [← Set.range_eq_univ.mpr surjective_proj, ← Set.image_univ]
    exact isConnected_univ.image proj continuous_proj.continuousOn

/-- Every point `p : E3` is `Γ`-equivalent to a point in `[-4,4] × [-4,4] × [0, 1.03]`. -/
lemma exists_fund_rep (p : E3) :
    ∃ q : E3, proj q = proj p ∧ |q 0| ≤ 4 ∧ |q 1| ≤ 4 ∧ 0 ≤ q 2 ∧ q 2 ≤ 103 / 100 := by
  -- First shift the 3rd coordinate into `[0, roof]` by iterating `tauEquiv`.
  have hstep : ∃ k : ℤ, 0 ≤ (tauPow k p) 2 ∧ (tauPow k p) 2 ≤ 103 / 100 := by
    -- Existence of `k₁` with `(tauPow k₁ p) 2 ≥ 0` and `k₂` with `(tauPow k₂ p) 2 < 0`
    let S : Set ℤ := {k : ℤ | 0 ≤ (tauPow k p) 2}
    have hne : S.Nonempty := by
      let N : ℕ := Int.toNat (⌈max 0 (-p 2)⌉ + 1)
      refine ⟨-(N : ℤ), ?_⟩
      have hge := tauPow_two_ge_neg_nat N p
      have hN : max 0 (-p 2) ≤ (N : ℝ) := by
        have h1 : (⌈max 0 (-p 2)⌉ : ℝ) ≤ (N : ℝ) := by
          have : ⌈max 0 (-p 2)⌉ ≤ (N : ℤ) := by
            have : (0 : ℤ) ≤ ⌈max 0 (-p 2)⌉ + 1 := by
              have : (0 : ℝ) ≤ max 0 (-p 2) := le_max_left _ _
              have : (0 : ℤ) ≤ ⌈max 0 (-p 2)⌉ := Int.ceil_nonneg this
              omega
            dsimp [N]; omega
          exact_mod_cast this
        linarith [Int.le_ceil (max 0 (-p 2))]
      have hmr : -p 2 ≤ max 0 (-p 2) := le_max_right _ _
      show 0 ≤ (tauPow (-(N : ℤ)) p) 2
      linarith
    have hbdd : BddAbove S := by
      let M : ℕ := Int.toNat (⌈max 0 (p 2)⌉ + 1)
      refine ⟨(M : ℤ), fun k hk => ?_⟩
      by_contra hlt
      push Not at hlt
      have hkpos : 0 ≤ k := by omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hkpos
      have hle := tauPow_two_le_nat j p
      rw [← hj] at hle
      have hMj : (M : ℝ) < (j : ℝ) := by exact_mod_cast (show (M : ℤ) < (j : ℤ) by omega)
      have hM : max 0 (p 2) ≤ (M : ℝ) := by
        have : ⌈max 0 (p 2)⌉ ≤ (M : ℤ) := by
          have : (0 : ℤ) ≤ ⌈max 0 (p 2)⌉ := Int.ceil_nonneg (le_max_left _ _)
          dsimp [M]; omega
        linarith [Int.le_ceil (max 0 (p 2)),
          (show (⌈max 0 (p 2)⌉ : ℝ) ≤ (M : ℝ) by exact_mod_cast this)]
      have : p 2 < (j : ℝ) := lt_of_le_of_lt (le_trans (le_max_right 0 (p 2)) hM) hMj
      have hk0 : 0 ≤ (tauPow k p) 2 := hk
      linarith
    obtain ⟨k₀, hk₀S, hk₀max⟩ := Int.exists_greatest_of_bdd hbdd hne
    refine ⟨k₀, hk₀S, ?_⟩
    have hnot : ¬ (0 ≤ (tauPow (k₀ + 1) p) 2) := fun h => by
      have := hk₀max (k₀ + 1) h; omega
    have hsucc : (tauPow (k₀ + 1) p) 2 =
        (tauPow k₀ p) 2 - roof ((tauPow k₀ p) 0) ((tauPow k₀ p) 1) := by
      rw [show k₀ + 1 = 1 + k₀ by ring, tauPow, zpow_add, zpow_one]
      rfl
    have hle := roof_le ((tauPow k₀ p) 0) ((tauPow k₀ p) 1)
    linarith
  obtain ⟨k, hk0, hk1⟩ := hstep
  let p₁ := tauPow k p
  let m : ℤ := -⌊coordA (p₁ 0) (p₁ 1)⌋
  let n : ℤ := -⌊coordB (p₁ 0) (p₁ 1)⌋
  refine ⟨deckAct m n k p, proj_deckAct m n k p, ?_, ?_, hk0, hk1⟩
  · -- `|u| ≤ 4`
    change |p₁ 0 + latU m n| ≤ 4
    have hA : coordA (p₁ 0 + latU m n) (p₁ 1 + latV m n) ∈ Set.Ico (0 : ℝ) 1 := by
      rw [coordA_add_lat]
      simp only [m, Int.cast_neg, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (coordA (p₁ 0) (p₁ 1))],
             by linarith [Int.lt_floor_add_one (coordA (p₁ 0) (p₁ 1))]⟩
    have hB : coordB (p₁ 0 + latU m n) (p₁ 1 + latV m n) ∈ Set.Ico (0 : ℝ) 1 := by
      rw [coordB_add_lat]
      simp only [n, Int.cast_neg, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (coordB (p₁ 0) (p₁ 1))],
             by linarith [Int.lt_floor_add_one (coordB (p₁ 0) (p₁ 1))]⟩
    have hrec : p₁ 0 + latU m n =
        coordA (p₁ 0 + latU m n) (p₁ 1 + latV m n) * phiG +
        coordB (p₁ 0 + latU m n) (p₁ 1 + latV m n) := by
      unfold coordA coordB
      have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
      field_simp [hden]; ring
    rw [hrec, abs_le]
    constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2, phiG_gt_one, phiG_lt_two]
  · -- `|v| ≤ 4`
    change |p₁ 1 + latV m n| ≤ 4
    have hA : coordA (p₁ 0 + latU m n) (p₁ 1 + latV m n) ∈ Set.Ico (0 : ℝ) 1 := by
      rw [coordA_add_lat]
      simp only [m, Int.cast_neg, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (coordA (p₁ 0) (p₁ 1))],
             by linarith [Int.lt_floor_add_one (coordA (p₁ 0) (p₁ 1))]⟩
    have hB : coordB (p₁ 0 + latU m n) (p₁ 1 + latV m n) ∈ Set.Ico (0 : ℝ) 1 := by
      rw [coordB_add_lat]
      simp only [n, Int.cast_neg, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (coordB (p₁ 0) (p₁ 1))],
             by linarith [Int.lt_floor_add_one (coordB (p₁ 0) (p₁ 1))]⟩
    have hrec : p₁ 1 + latV m n =
        coordA (p₁ 0 + latU m n) (p₁ 1 + latV m n) -
        coordB (p₁ 0 + latU m n) (p₁ 1 + latV m n) * phiG := by
      unfold coordA coordB
      have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
      field_simp [hden]; ring
    rw [hrec, abs_le]
    constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2, phiG_gt_one, phiG_lt_two]

instance : CompactSpace Mr := by
  let K : Set E3 := {q | |q 0| ≤ 4 ∧ |q 1| ≤ 4 ∧ 0 ≤ q 2 ∧ q 2 ≤ 103 / 100}
  have hK_compact : IsCompact K := by
    have hK_eq : K = (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
        Set.pi Set.univ (fun i : Fin 3 =>
          match i with
          | 0 => Set.Icc (-4 : ℝ) 4
          | 1 => Set.Icc (-4 : ℝ) 4
          | 2 => Set.Icc (0 : ℝ) (103 / 100)) := by
      ext q
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, h1, h2a, h2b⟩
        refine ⟨fun i => q i, ?_, by ext i; rfl⟩
        intro i; fin_cases i
        · exact abs_le.mp h0
        · exact abs_le.mp h1
        · exact ⟨h2a, h2b⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨abs_le.mpr (hv 0), abs_le.mpr (hv 1), (hv 2).1, (hv 2).2⟩
    rw [hK_eq]
    refine (isCompact_univ_pi fun i => ?_).image
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.continuous
    fin_cases i <;> exact isCompact_Icc
  have hsurj : proj '' K = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨p, rfl⟩ := surjective_proj x
    obtain ⟨q, hqp, hq0, hq1, hq2a, hq2b⟩ := exists_fund_rep p
    exact ⟨q, ⟨hq0, hq1, hq2a, hq2b⟩, hqp⟩
  exact ⟨by rw [← hsurj]; exact hK_compact.image continuous_proj⟩

instance : SecondCountableTopology Mr := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis E3
  refine ⟨⟨(fun U => proj '' U) '' B, hBcount.image _, ?_⟩⟩
  have htb : TopologicalSpace.IsTopologicalBasis ((fun U => proj '' U) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact isOpenMap_proj U (hBbasis.isOpen hU)
    · intro x W hxW hWopen
      obtain ⟨p, rfl⟩ := surjective_proj x
      obtain ⟨U, hUB, hpU, hUsub⟩ :=
        hBbasis.isOpen_iff.mp (hWopen.preimage continuous_proj) p hxW
      exact ⟨proj '' U, ⟨U, hUB, rfl⟩, ⟨p, hpU, rfl⟩, Set.image_subset_iff.mpr hUsub⟩
  exact htb.eq_generateFrom

instance : T2Space Mr := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨p, rfl⟩ := surjective_proj x
  obtain ⟨q, rfl⟩ := surjective_proj y
  -- Only finitely many `k : ℤ` can bring `(tauPow k p) 2` within `1/2` of `q 2`.
  -- In fact, at most 2 integers `k` satisfy `|(tauPow k p) 2 - q 2| < 1/2`!
  -- For any `k`, the lattice translates `transFun m n (tauPow k p)` are separated by `≥ 1`,
  -- so `Metric.ball q (1/4)` contains at most one point of `{deckAct m n k p | m n k}`!
  -- Even simpler: find `δ ∈ (0, 1/8]` such that `∀ m n k, dist (deckAct m n k p) q ≥ δ`,
  -- and then `B(p, ε)` maps into `B(deckAct m n k p, δ/2)` for all `k` near `q 2`!
  have hdiscr : ∃ δ > 0, δ ≤ 1 / 8 ∧ ∀ m n k : ℤ, δ ≤ dist (deckAct m n k p) q := by
    by_cases hex : ∃ m n k : ℤ, dist (deckAct m n k p) q < 1 / 8
    · rcases hex with ⟨m₀, n₀, k₀, h₀⟩
      have hpos : 0 < dist (deckAct m₀ n₀ k₀ p) q := by
        rw [dist_pos]
        intro heq
        apply hxy
        rw [← heq, proj_deckAct]
      refine ⟨dist (deckAct m₀ n₀ k₀ p) q, hpos, le_of_lt h₀, fun m n k => ?_⟩
      by_contra hlt
      push Not at hlt
      have hdist : dist (deckAct m₀ n₀ k₀ p) (deckAct m n k p) < 1 / 4 := by
        calc dist (deckAct m₀ n₀ k₀ p) (deckAct m n k p)
            ≤ dist (deckAct m₀ n₀ k₀ p) q + dist q (deckAct m n k p) := dist_triangle _ _ _
          _ = dist (deckAct m₀ n₀ k₀ p) q + dist (deckAct m n k p) q := by rw [dist_comm q]
          _ < 1 / 8 + 1 / 8 := by linarith
          _ = 1 / 4 := by norm_num
      have hrel : deckRel (deckAct m₀ n₀ k₀ p) (deckAct m n k p) :=
        deckRel_trans (deckRel_symm ⟨m₀, n₀, k₀, rfl⟩) ⟨m, n, k, rfl⟩
      rcases hrel with ⟨dm, dn, dk, heq⟩
      rw [heq] at hdist
      obtain ⟨rfl, rfl, rfl⟩ := deckAct_eq_zero_of_dist_lt hdist
      rw [deckAct_zero] at heq
      rw [heq] at hlt
      linarith
    · push Not at hex
      exact ⟨1 / 8, by norm_num, le_rfl, hex⟩
  obtain ⟨δ, hδpos, hδle, hδ⟩ := hdiscr
  -- Only `k : ℤ` with `|(tauPow k p) 2 - q 2| ≤ 1/4` can matter; there are at most 2 such `k`,
  -- Pick a single `k` bound `K : ℕ` so any `k` with `|(tauPow k p) 2 - q 2| < 1/2` has `|k| ≤ K`.
  let K : ℕ := Int.toNat (⌈|p 2 - q 2|⌉ + 2)
  have hK_bound : ∀ k : ℤ, |(tauPow k p) 2 - q 2| < 1 / 2 → k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc]
    have hK_ge : |p 2 - q 2| + 1 ≤ (K : ℝ) := by
      have h0 : (0 : ℤ) ≤ ⌈|p 2 - q 2|⌉ := Int.ceil_nonneg (abs_nonneg _)
      have h1 : ⌈|p 2 - q 2|⌉ + 2 = (K : ℤ) := by dsimp [K]; omega
      have h2 : (⌈|p 2 - q 2|⌉ : ℝ) + 2 = (K : ℝ) := by exact_mod_cast h1
      linarith [Int.le_ceil |p 2 - q 2|]
    constructor
    · by_contra hlt; push Not at hlt
      have : 0 ≤ -k := by omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le this
      have hk_eq : k = -(j : ℤ) := by omega
      have hge := tauPow_two_ge_neg_nat j p
      rw [← hk_eq] at hge
      have hjK : (K : ℝ) < (j : ℝ) := by exact_mod_cast (show (K : ℤ) < (j : ℤ) by omega)
      have h1 : (tauPow k p) 2 - q 2 > 1 / 2 := by
        have := neg_abs_le (p 2 - q 2); linarith
      linarith [le_abs_self ((tauPow k p) 2 - q 2)]
    · by_contra hlt; push Not at hlt
      have : 0 ≤ k := by omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le this
      have hle := tauPow_two_le_nat j p
      rw [← hj] at hle
      have hjK : (K : ℝ) < (j : ℝ) := by exact_mod_cast (show (K : ℤ) < (j : ℤ) by omega)
      have h1 : q 2 - (tauPow k p) 2 > 1 / 2 := by
        have := le_abs_self (p 2 - q 2); linarith
      linarith [neg_le_abs ((tauPow k p) 2 - q 2)]
  -- For each `k ∈ Icc (-K) K`, `tauPow k` is continuous at `p`; pick `ε > 0` working for all `k`.
  have heps : ∃ ε > 0, ε ≤ δ / 2 ∧ ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ∀ z ∈ Metric.ball p ε, dist (tauPow k z) (tauPow k p) < δ / 2 := by
    have hcont : ∀ k : ℤ, ∃ ε_k > 0, ∀ z ∈ Metric.ball p ε_k,
        dist (tauPow k z) (tauPow k p) < δ / 2 := by
      intro k
      have hc := (contDiff_tauPow k).continuous.continuousAt (x := p)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨e, he, h⟩ := hc (δ / 2) (by linarith)
      exact ⟨e, he, fun z hz => h hz⟩
    choose ε_f hε_pos hε_spec using hcont
    let S := (Finset.Icc (-(K : ℤ)) (K : ℤ)).image ε_f
    let ε := min (δ / 2) (if hS : S.Nonempty then S.min' hS else 1)
    have hεp : 0 < ε := by
      refine lt_min (by linarith) ?_
      split_ifs with hS
      · rw [Finset.lt_min'_iff]
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
        exact hε_pos k
      · norm_num
    refine ⟨ε, hεp, min_le_left _ _, fun k hk z hz => ?_⟩
    apply hε_spec k z
    have hS : S.Nonempty := ⟨ε_f k, Finset.mem_image_of_mem _ hk⟩
    have hle : ε ≤ ε_f k := by
      calc ε ≤ (if hS : S.Nonempty then S.min' hS else 1) := min_le_right _ _
        _ = S.min' hS := dif_pos hS
        _ ≤ ε_f k := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
    exact Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) hle)
  obtain ⟨ε, hεpos, hεle, hε⟩ := heps
  -- Also ensure `∀ z ∈ B(p, ε'), |(tauPow k z) 2 - (tauPow k p) 2|` stays small? No:
  -- Wait: for `k ∉ Icc (-K) K`, `|(tauPow k z) 2 - q 2| ≥ 1/2` if `|z 2 - p 2| < 1/8`?
  -- Check: for `k > K`, `(tauPow k z) 2 ≤ z 2 - k < p 2 + 1/8 - (K + 1) < q 2 - 1/2`!
  -- Let's make sure `ε ≤ 1/8` (already true since `ε ≤ δ/2 ≤ 1/16`) and `δ/2 ≤ 1/16`!
  refine ⟨proj '' Metric.ball p ε, proj '' Metric.ball q (δ / 2),
    isOpenMap_proj _ Metric.isOpen_ball, isOpenMap_proj _ Metric.isOpen_ball,
    ⟨p, Metric.mem_ball_self hεpos, rfl⟩,
    ⟨q, Metric.mem_ball_self (by linarith), rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  obtain ⟨m, n, k, heq⟩ := Quotient.exact hzw.symm
  -- `w = deckAct m n k z`
  have hz2 : |z 2 - p 2| < 1 / 16 :=
    lt_of_le_of_lt (dist_coord_le z p 2) (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by linarith))
  have hw2 : |w 2 - q 2| < 1 / 16 :=
    lt_of_le_of_lt (dist_coord_le w q 2) (lt_of_lt_of_le (Metric.mem_ball.mp hw) (by linarith))
  have hw2_eq : w 2 = (tauPow k z) 2 := by
    rw [heq]; simp [deckAct, transFun]
  have hk_in : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    rw [Finset.mem_Icc]
    have hK_ge : |p 2 - q 2| + 1 ≤ (K : ℝ) := by
      have h0 : (0 : ℤ) ≤ ⌈|p 2 - q 2|⌉ := Int.ceil_nonneg (abs_nonneg _)
      have h1 : ⌈|p 2 - q 2|⌉ + 2 = (K : ℤ) := by dsimp [K]; omega
      have h2 : (⌈|p 2 - q 2|⌉ : ℝ) + 2 = (K : ℝ) := by exact_mod_cast h1
      linarith [Int.le_ceil |p 2 - q 2|]
    constructor
    · by_contra hlt; push Not at hlt
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have hk_eq : k = -(j : ℤ) := by omega
      have hge := tauPow_two_ge_neg_nat j z
      rw [← hk_eq, ← hw2_eq] at hge
      have hjK : (K : ℝ) < (j : ℝ) := by exact_mod_cast (show (K : ℤ) < (j : ℤ) by omega)
      have hzp := (abs_lt.mp hz2).1
      have hwq := (abs_lt.mp hw2).2
      have hpq := neg_abs_le (p 2 - q 2)
      linarith
    · by_contra hlt; push Not at hlt
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
      have hle := tauPow_two_le_nat j z
      rw [← hj, ← hw2_eq] at hle
      have hjK : (K : ℝ) < (j : ℝ) := by exact_mod_cast (show (K : ℤ) < (j : ℤ) by omega)
      have hzp := (abs_lt.mp hz2).2
      have hwq := (abs_lt.mp hw2).1
      have hpq := le_abs_self (p 2 - q 2)
      linarith
  have hdist1 : dist (deckAct m n k z) (deckAct m n k p) < δ / 2 := by
    have htrans_iso : ∀ a b : E3, dist (transFun m n a) (transFun m n b) = dist a b := by
      intro a b
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1; apply Finset.sum_congr rfl; intro i _
      fin_cases i <;> simp [transFun, Real.dist_eq]
    unfold deckAct
    rw [htrans_iso]
    exact hε k hk_in z hz
  have hdist2 : dist (deckAct m n k z) q < δ / 2 := by
    rw [← heq]; exact Metric.mem_ball.mp hw
  have htri : dist (deckAct m n k p) q < δ := by
    calc dist (deckAct m n k p) q
        ≤ dist (deckAct m n k p) (deckAct m n k z) + dist (deckAct m n k z) q := dist_triangle _ _ _
      _ = dist (deckAct m n k z) (deckAct m n k p) + dist (deckAct m n k z) q := by rw [dist_comm]
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := by ring
  linarith [hδ m n k]

/-! ### Smooth Manifold Structure `ChartedSpace E3 Mr` and `IsManifold (𝓡 3) ∞ Mr` -/

lemma proj_injOn_ball (p₀ : E3) : Set.InjOn proj (Metric.ball p₀ (1 / 8)) := by
  intro q₁ hq₁ q₂ hq₂ heq
  obtain ⟨m, n, k, hrel⟩ := Quotient.exact heq
  have hdist : dist q₁ (deckAct m n k q₁) < 1 / 4 := by
    rw [← hrel]
    calc dist q₁ q₂ ≤ dist q₁ p₀ + dist p₀ q₂ := dist_triangle _ _ _
      _ = dist q₁ p₀ + dist q₂ p₀ := by rw [dist_comm p₀ q₂]
      _ < 1 / 8 + 1 / 8 := add_lt_add (Metric.mem_ball.mp hq₁) (Metric.mem_ball.mp hq₂)
      _ = 1 / 4 := by norm_num
  obtain ⟨rfl, rfl, rfl⟩ := deckAct_eq_zero_of_dist_lt hdist
  rw [hrel, deckAct_zero]

open Classical in
noncomputable def localChart (p₀ : E3) : OpenPartialHomeomorph Mr E3 where
  toFun y := if h : ∃ q ∈ Metric.ball p₀ (1 / 8), proj q = y then Classical.choose h else p₀
  invFun := proj
  source := proj '' Metric.ball p₀ (1 / 8)
  target := Metric.ball p₀ (1 / 8)
  map_source' := by
    rintro y ⟨q, hq, rfl⟩
    have hex : ∃ q' ∈ Metric.ball p₀ (1 / 8), proj q' = proj q := ⟨q, hq, rfl⟩
    simp only [dif_pos hex]
    exact (Classical.choose_spec hex).1
  map_target' := fun q hq => ⟨q, hq, rfl⟩
  left_inv' := by
    rintro y ⟨q, hq, rfl⟩
    have hex : ∃ q' ∈ Metric.ball p₀ (1 / 8), proj q' = proj q := ⟨q, hq, rfl⟩
    simp only [dif_pos hex]
    exact (Classical.choose_spec hex).2
  right_inv' := by
    intro q hq
    have hex : ∃ q' ∈ Metric.ball p₀ (1 / 8), proj q' = proj q := ⟨q, hq, rfl⟩
    simp only [dif_pos hex]
    exact proj_injOn_ball p₀ (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2
  open_source := isOpenMap_proj _ Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpenMap_proj _ Metric.isOpen_ball)]
    intro W hW
    have hpre : (proj '' Metric.ball p₀ (1 / 8)) ∩
        (fun y =>
          if h : ∃ q ∈ Metric.ball p₀ (1 / 8), proj q = y then Classical.choose h else p₀) ⁻¹' W =
        proj '' (Metric.ball p₀ (1 / 8) ∩ W) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hW'⟩
        have hex : ∃ q' ∈ Metric.ball p₀ (1 / 8), proj q' = proj q := ⟨q, hq, rfl⟩
        rw [dif_pos hex] at hW'
        have heq :=
          proj_injOn_ball p₀ (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2
        rw [heq] at hW'
        exact ⟨q, ⟨hq, hW'⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hWq⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, ?_⟩
        have hex : ∃ q' ∈ Metric.ball p₀ (1 / 8), proj q' = proj q := ⟨q, hq, rfl⟩
        rw [dif_pos hex]
        have heq :=
          proj_injOn_ball p₀ (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2
        rwa [heq]
    rw [hpre]
    exact isOpenMap_proj _ (Metric.isOpen_ball.inter hW)
  continuousOn_invFun := continuous_proj.continuousOn

lemma localChart_apply_proj {p₀ q : E3} (hq : q ∈ Metric.ball p₀ (1 / 8)) :
    localChart p₀ (proj q) = q :=
  (localChart p₀).right_inv hq

lemma localChart_symm_apply (p₀ q : E3) : (localChart p₀).symm q = proj q := rfl

noncomputable def rep (x : Mr) : E3 := Quotient.out x

lemma proj_rep (x : Mr) : proj (rep x) = x := Quotient.out_eq x

noncomputable instance : ChartedSpace E3 Mr where
  atlas := Set.range localChart
  chartAt x := localChart (rep x)
  mem_chart_source x := ⟨rep x, Metric.mem_ball_self (by norm_num), proj_rep x⟩
  chart_mem_atlas x := ⟨rep x, rfl⟩

lemma localChart_source (p₀ : E3) : (localChart p₀).source = proj '' Metric.ball p₀ (1 / 8) := rfl
lemma localChart_target (p₀ : E3) : (localChart p₀).target = Metric.ball p₀ (1 / 8) := rfl

lemma localChart_trans_eventuallyEq {p₁ p₂ y : E3}
    (hy : y ∈ ((localChart p₁).symm.trans (localChart p₂)).source) :
    ∃ m n k : ℤ, (fun w : E3 => localChart p₂ (proj w)) =ᶠ[𝓝 y] deckAct m n k := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      localChart_target, localChart_source] at hy
  have hy1 : y ∈ Metric.ball p₁ (1 / 8) := hy.1
  have hy2 : proj y ∈ proj '' Metric.ball p₂ (1 / 8) := hy.2
  rcases hy2 with ⟨z, hz2, hzy⟩
  obtain ⟨m, n, k, hzk⟩ := Quotient.exact hzy.symm
  have hopen : IsOpen (Metric.ball p₁ (1 / 8) ∩ (deckAct m n k) ⁻¹' Metric.ball p₂ (1 / 8)) :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_deckAct m n k))
  have hmem : y ∈ Metric.ball p₁ (1 / 8) ∩ (deckAct m n k) ⁻¹' Metric.ball p₂ (1 / 8) :=
    ⟨hy1, by simpa [← hzk] using hz2⟩
  refine ⟨m, n, k, Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩⟩
  dsimp only
  have hw2 : deckAct m n k w ∈ Metric.ball p₂ (1 / 8) := hw.2
  rw [← proj_deckAct m n k w, localChart_apply_proj hw2]

instance : HasGroupoid Mr (contDiffGroupoid ∞ (𝓡 3)) := by
  refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
  rcases he₁ with ⟨p₁, rfl⟩
  rcases he₂ with ⟨p₂, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have haux : ∀ a b : E3, ContDiffOn ℝ ∞ (fun w : E3 => localChart b (proj w))
      ((localChart a).symm.trans (localChart b)).source := by
    intro a b y hy
    obtain ⟨m, n, k, hev⟩ := localChart_trans_eventuallyEq hy
    exact ((contDiff_deckAct m n k).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  dsimp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp]
  rw [Set.range_id, Set.inter_univ, Set.inter_univ]
  exact ⟨haux p₁ p₂, haux p₂ p₁⟩

instance : IsManifold (𝓡 3) ∞ Mr := ⟨⟩

/-! ### Stage 2: Smooth Flow, Smooth `Γ`-Invariant Riemannian Metric, and Anosov Splitting -/

/-- Exact `mfderiv` of `(localChart p₀).symm` at `y ∈ B(p₀, 1/8)`. -/
lemma mfderiv_localChart_symm_apply {p₀ y : E3}
    {m n k : ℤ} (hrep : rep (proj y) = deckAct m n k y) (v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (localChart p₀).symm y v : E3) = fderiv ℝ (deckAct m n k) y v := by
  have hev : (fun w : E3 => localChart (rep (proj y)) (proj w)) =ᶠ[𝓝 y] deckAct m n k := by
    have hopen : IsOpen ((deckAct m n k) ⁻¹' Metric.ball (rep (proj y)) (1 / 8)) :=
      Metric.isOpen_ball.preimage (continuous_deckAct m n k)
    have hmem : y ∈ (deckAct m n k) ⁻¹' Metric.ball (rep (proj y)) (1 / 8) := by
      simp only [Set.mem_preimage, ← hrep]
      exact Metric.mem_ball_self (by norm_num)
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
    dsimp only
    have hw' : deckAct m n k w ∈ Metric.ball (rep (proj y)) (1 / 8) := hw
    rw [← proj_deckAct m n k w, localChart_apply_proj hw']
  have hfd : HasFDerivAt (fun w : E3 => localChart (rep (proj y)) (proj w))
      (fderiv ℝ (deckAct m n k) y) y :=
    ((contDiff_deckAct m n k).differentiable (by simp) y).hasFDerivAt.congr_of_eventuallyEq hev
  have hmd : HasMFDerivAt (𝓡 3) (𝓡 3) (localChart p₀).symm y
      (fderiv ℝ (deckAct m n k) y : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) (proj y)) := by
    refine ⟨continuous_proj.continuousAt, ?_⟩
    exact hfd.hasFDerivWithinAt
  exact congr_arg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) (proj y) => (L v : E3))
    hmd.mfderiv

/-- Exact `mfderiv` of `localChart p₀` at `proj y` (`y ∈ B(p₀, 1/8)`). -/
lemma mfderiv_localChart_apply {p₀ y : E3} (hy : y ∈ Metric.ball p₀ (1 / 8))
    {m' n' k' : ℤ} (hrep : y = deckAct m' n' k' (rep (proj y))) (v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (localChart p₀) (proj y) v : E3) =
      fderiv ℝ (deckAct m' n' k') (rep (proj y)) v := by
  have hev : (fun w : E3 => localChart p₀ (proj w)) =ᶠ[𝓝 (rep (proj y))] deckAct m' n' k' := by
    have hopen : IsOpen ((deckAct m' n' k') ⁻¹' Metric.ball p₀ (1 / 8)) :=
      Metric.isOpen_ball.preimage (continuous_deckAct m' n' k')
    have hmem : rep (proj y) ∈ (deckAct m' n' k') ⁻¹' Metric.ball p₀ (1 / 8) := by
      simp only [Set.mem_preimage, ← hrep]
      exact hy
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
    dsimp only
    have hw' : deckAct m' n' k' w ∈ Metric.ball p₀ (1 / 8) := hw
    rw [← proj_deckAct m' n' k' w, localChart_apply_proj hw']
  have hfd : HasFDerivAt (fun w : E3 => localChart p₀ (proj w))
      (fderiv ℝ (deckAct m' n' k') (rep (proj y))) (rep (proj y)) :=
    ((contDiff_deckAct m' n' k').differentiable (by simp) _).hasFDerivAt.congr_of_eventuallyEq hev
  have hcont : ContinuousAt (localChart p₀) (proj y) :=
    (localChart p₀).continuousAt (by rw [localChart_source]; exact ⟨y, hy, rfl⟩)
  have hmd : HasMFDerivAt (𝓡 3) (𝓡 3) (localChart p₀) (proj y)
      (fderiv ℝ (deckAct m' n' k') (rep (proj y)) :
        TangentSpace (𝓡 3) (proj y) →L[ℝ] TangentSpace (𝓡 3) (localChart p₀ (proj y))) := by
    refine ⟨hcont, ?_⟩
    have h0 : localChart (rep (proj y)) (proj y) = rep (proj y) := by
      have h := localChart_apply_proj (p₀ := rep (proj y))
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
      rwa [proj_rep] at h
    have h1 : extChartAt (𝓡 3) (proj y) (proj y) = rep (proj y) := h0
    rw [h1]
    exact hfd.hasFDerivWithinAt
  exact congr_arg
    (fun L : TangentSpace (𝓡 3) (proj y) →L[ℝ] TangentSpace (𝓡 3) (localChart p₀ (proj y)) =>
      (L v : E3)) hmd.mfderiv

/-- Smooth suspension flow `f^t([u, v, s]) = [u, v, s + t]` on `Mr`. -/
noncomputable def flowShift (t : ℝ) (p : E3) : E3 :=
  mkE3 (p 0) (p 1) (p 2 + t)

lemma tauFun_flowShift (t : ℝ) (p : E3) :
    tauFun (flowShift t p) = flowShift t (tauFun p) := by
  ext i; fin_cases i
  · simp [tauFun, flowShift]
  · simp [tauFun, flowShift]
  · simp [tauFun, flowShift]; ring

lemma tauInvFun_flowShift (t : ℝ) (p : E3) :
    tauInvFun (flowShift t p) = flowShift t (tauInvFun p) := by
  ext i; fin_cases i
  · simp [tauInvFun, flowShift]
  · simp [tauInvFun, flowShift]
  · simp [tauInvFun, flowShift]; ring

lemma tauPow_flowShift (k : ℤ) (t : ℝ) (p : E3) :
    tauPow k (flowShift t p) = flowShift t (tauPow k p) := by
  induction k using Int.induction_on with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow, zpow_add, zpow_one]
    change tauFun (tauPow i (flowShift t p)) = _
    rw [ih, tauFun_flowShift]; rfl
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + (-(i : ℤ)) by ring, tauPow, zpow_add, zpow_neg_one]
    change tauInvFun (tauPow (-(i : ℤ)) (flowShift t p)) = _
    rw [ih, tauInvFun_flowShift]; rfl

lemma deckAct_flowShift (m n k : ℤ) (t : ℝ) (p : E3) :
    deckAct m n k (flowShift t p) = flowShift t (deckAct m n k p) := by
  unfold deckAct
  rw [tauPow_flowShift]
  ext i; fin_cases i <;> simp [transFun, flowShift]

noncomputable def mrFlow (t : ℝ) : Mr → Mr :=
  Quotient.lift (fun p => proj (flowShift t p)) fun p q h => by
    rcases h with ⟨m, n, k, rfl⟩
    rw [← deckAct_flowShift, proj_deckAct]

lemma mrFlow_proj (t : ℝ) (p : E3) : mrFlow t (proj p) = proj (flowShift t p) := rfl

lemma mrFlow_zero (x : Mr) : mrFlow 0 x = x := by
  obtain ⟨p, rfl⟩ := surjective_proj x
  rw [mrFlow_proj]
  congr 1; ext i; fin_cases i <;> simp [flowShift]

lemma mrFlow_add (s t : ℝ) (x : Mr) : mrFlow (s + t) x = mrFlow s (mrFlow t x) := by
  obtain ⟨p, rfl⟩ := surjective_proj x
  simp only [mrFlow_proj]
  congr 1; ext i; fin_cases i
  · simp [flowShift]
  · simp [flowShift]
  · simp [flowShift]; ring

lemma contDiff_flowShift_prod :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => flowShift z.1 z.2) := by
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E3 => ![z.2 0, z.2 1, z.2 2 + z.1]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact (contDiff_coord_apply 0).comp contDiff_snd
    · exact (contDiff_coord_apply 1).comp contDiff_snd
    · exact ((contDiff_coord_apply 2).comp contDiff_snd).add contDiff_fst
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff).comp hpi

lemma continuous_mrFlow_prod : Continuous (fun p : ℝ × Mr => mrFlow p.1 p.2) := by
  have hq : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) proj) :=
    IsOpenMap.isQuotientMap (IsOpenMap.id.prodMap isOpenMap_proj)
      (continuous_id.prodMap continuous_proj) (Function.surjective_id.prodMap surjective_proj)
  rw [hq.continuous_iff]
  exact continuous_proj.comp contDiff_flowShift_prod.continuous

lemma isSmoothFlow_mrFlow : OMA.S_mo_278325.IsSmoothFlow 3 mrFlow := by
  refine ⟨mrFlow_zero, mrFlow_add, ?_⟩
  intro ⟨t₀, x₀⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_mrFlow_prod.continuousAt, ?_⟩
  let p₀ := rep x₀
  let q₀ := rep (mrFlow t₀ x₀)
  have hrel : deckRel (flowShift t₀ p₀) q₀ :=
    Quotient.exact (show proj (flowShift t₀ p₀) = proj q₀ by rw [proj_rep, ← mrFlow_proj, proj_rep])
  rcases hrel with ⟨m, n, k, hq⟩
  have hcont : Continuous (fun z : ℝ × E3 => deckAct m n k (flowShift z.1 z.2)) :=
    (continuous_deckAct m n k).comp contDiff_flowShift_prod.continuous
  have hopen : IsOpen ((fun z : ℝ × E3 => deckAct m n k (flowShift z.1 z.2)) ⁻¹'
      Metric.ball q₀ (1 / 8)) := Metric.isOpen_ball.preimage hcont
  have hmem : (t₀, p₀) ∈ (fun z : ℝ × E3 => deckAct m n k (flowShift z.1 z.2)) ⁻¹'
      Metric.ball q₀ (1 / 8) := by
    simp only [Set.mem_preimage, ← hq]
    exact Metric.mem_ball_self (by norm_num)
  have hev : (fun z : ℝ × E3 => localChart q₀ (mrFlow z.1 (proj z.2))) =ᶠ[𝓝 (t₀, p₀)]
      (fun z : ℝ × E3 => deckAct m n k (flowShift z.1 z.2)) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun z hz => ?_⟩
    dsimp only
    have hz' : deckAct m n k (flowShift z.1 z.2) ∈ Metric.ball q₀ (1 / 8) := hz
    rw [mrFlow_proj, ← proj_deckAct m n k (flowShift z.1 z.2), localChart_apply_proj hz']
  have hcd : ContDiffAt ℝ ∞ (fun z : ℝ × E3 => localChart q₀ (mrFlow z.1 (proj z.2))) (t₀, p₀) :=
    ((contDiff_deckAct m n k).comp contDiff_flowShift_prod).contDiffAt.congr_of_eventuallyEq hev
  have h0 : localChart p₀ x₀ = p₀ := by
    rw [← proj_rep x₀]
    exact localChart_apply_proj (Metric.mem_ball_self (by norm_num))
  change ContDiffWithinAt ℝ ∞ (fun z : ℝ × E3 => localChart q₀ (mrFlow z.1 (proj z.2)))
    (Set.range (𝓘(ℝ, ℝ).prod (𝓡 3))) (t₀, localChart p₀ x₀)
  rw [h0]
  exact hcd.contDiffWithinAt

lemma mfderiv_mrFlow_apply (t : ℝ) (x : Mr) {m n k : ℤ}
    (hrep : rep (mrFlow t x) = deckAct m n k (flowShift t (rep x))) (v : E3) :
    (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x v : E3) =
      fderiv ℝ (deckAct m n k) (flowShift t (rep x)) v := by
  let p₀ := rep x
  let q₀ := rep (mrFlow t x)
  have hshift_eq : flowShift t = fun w : E3 => w + mkE3 0 0 t := by
    funext w; ext i; fin_cases i <;> simp [flowShift]
  have hev : (fun w : E3 => localChart q₀ (mrFlow t (proj w))) =ᶠ[𝓝 p₀]
      (fun w : E3 => deckAct m n k (flowShift t w)) := by
    have hcont : Continuous (fun w : E3 => deckAct m n k (flowShift t w)) :=
      (continuous_deckAct m n k).comp (contDiff_flowShift_prod.continuous.comp
        (continuous_const.prodMk continuous_id))
    have hopen : IsOpen ((fun w : E3 => deckAct m n k (flowShift t w)) ⁻¹'
        Metric.ball q₀ (1 / 8)) := Metric.isOpen_ball.preimage hcont
    have hmem : p₀ ∈ (fun w : E3 => deckAct m n k (flowShift t w)) ⁻¹' Metric.ball q₀ (1 / 8) := by
      show deckAct m n k (flowShift t (rep x)) ∈ Metric.ball (rep (mrFlow t x)) (1 / 8)
      rw [← hrep]
      exact Metric.mem_ball_self (by norm_num)
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
    dsimp only
    have hw' : deckAct m n k (flowShift t w) ∈ Metric.ball q₀ (1 / 8) := hw
    rw [mrFlow_proj, ← proj_deckAct m n k (flowShift t w), localChart_apply_proj hw']
  have hfd0 : HasFDerivAt (fun w : E3 => deckAct m n k (flowShift t w))
      (fderiv ℝ (deckAct m n k) (flowShift t p₀)) p₀ := by
    have h1 := ((contDiff_deckAct m n k).differentiable (by simp) (flowShift t p₀)).hasFDerivAt
    have h2 : HasFDerivAt (flowShift t) (ContinuousLinearMap.id ℝ E3) p₀ := by
      rw [hshift_eq]; exact (hasFDerivAt_id p₀).add_const (mkE3 0 0 t)
    have hc := h1.comp p₀ h2
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc
  have hfd : HasFDerivAt (fun w : E3 => localChart q₀ (mrFlow t (proj w)))
      (fderiv ℝ (deckAct m n k) (flowShift t p₀)) p₀ :=
    hfd0.congr_of_eventuallyEq hev
  have hcont_f : ContinuousAt (mrFlow t) x :=
    (continuous_mrFlow_prod.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hmd : HasMFDerivAt (𝓡 3) (𝓡 3) (mrFlow t) x
      (fderiv ℝ (deckAct m n k) (flowShift t p₀) :
        TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) (mrFlow t x)) := by
    refine ⟨hcont_f, ?_⟩
    have h0 : localChart p₀ x = p₀ := by
      have h := localChart_apply_proj (p₀ := p₀)
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
      rwa [proj_rep] at h
    have h1 : extChartAt (𝓡 3) x x = p₀ := h0
    rw [h1]
    exact hfd.hasFDerivWithinAt
  exact congr_arg
    (fun L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) (mrFlow t x) => (L v : E3))
    hmd.mfderiv

lemma flowVec_mrFlow (x : Mr) : (OMA.S_mo_278325.flowVec 3 mrFlow x : E3) = mkE3 0 0 1 := by
  let p₀ := rep x
  have hev : (fun t : ℝ => localChart p₀ (mrFlow t x)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => p₀ + t • mkE3 0 0 1) := by
    have hopen : IsOpen (Metric.ball (0 : ℝ) (1 / 8)) := Metric.isOpen_ball
    have hmem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 8) := Metric.mem_ball_self (by norm_num)
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun t ht => ?_⟩
    dsimp only
    have hpt : flowShift t p₀ = p₀ + t • mkE3 0 0 1 := by
      ext i; fin_cases i <;> simp [flowShift]
    have hball : flowShift t p₀ ∈ Metric.ball p₀ (1 / 8) := by
      rw [Metric.mem_ball]
      have hd : dist (flowShift t p₀) p₀ ≤ |t| := by
        calc dist (flowShift t p₀) p₀
            ≤ |(flowShift t p₀) 0 - p₀ 0| + |(flowShift t p₀) 1 - p₀ 1| +
              |(flowShift t p₀) 2 - p₀ 2| := dist_le_sum_abs _ _
          _ = |t| := by simp [flowShift]
      exact lt_of_le_of_lt hd (by simpa [Real.dist_eq] using Metric.mem_ball.mp ht)
    rw [← proj_rep x, mrFlow_proj, localChart_apply_proj hball, hpt]
  have hd : HasDerivAt (fun t : ℝ => p₀ + t • mkE3 0 0 1) (mkE3 0 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (mkE3 0 0 1)).const_add p₀
  have hfd : HasFDerivAt (fun t : ℝ => localChart p₀ (mrFlow t x))
      (ContinuousLinearMap.toSpanSingleton ℝ (mkE3 0 0 1)) 0 :=
    hd.hasFDerivAt.congr_of_eventuallyEq hev
  have hcont : ContinuousAt (fun t : ℝ => mrFlow t x) 0 :=
    (continuous_mrFlow_prod.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hmd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => mrFlow t x) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (mkE3 0 0 1) :
        TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace (𝓡 3) (mrFlow 0 x)) := by
    refine ⟨hcont, ?_⟩
    have hfz : rep (mrFlow 0 x) = p₀ := by rw [mrFlow_zero]
    change HasFDerivWithinAt (fun t : ℝ => localChart (rep (mrFlow 0 x)) (mrFlow t x))
      (ContinuousLinearMap.toSpanSingleton ℝ (mkE3 0 0 1)) (Set.range 𝓘(ℝ, ℝ)) (0 : ℝ)
    rw [hfz]
    exact hfd.hasFDerivWithinAt
  have hm := congr_arg
    (fun L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace (𝓡 3) (mrFlow 0 x) => (L (1 : ℝ) : E3))
    hmd.mfderiv
  change (OMA.S_mo_278325.flowVec 3 mrFlow x : E3) = (1 : ℝ) • mkE3 0 0 1 at hm
  simpa using hm

/-! ### Derivatives of `tauFun`, `tauPow`, `deckAct` and `Γ`-Invariant Smooth Metric `G` -/

lemma fderiv_transFun (m n : ℤ) (p : E3) :
    fderiv ℝ (transFun m n) p = ContinuousLinearMap.id ℝ E3 := by
  have heq : transFun m n = fun w : E3 => w + mkE3 (latU m n) (latV m n) 0 := by
    funext w; ext i; fin_cases i <;> simp [transFun]
  rw [heq]
  exact ((hasFDerivAt_id p).add_const (mkE3 (latU m n) (latV m n) 0)).fderiv

lemma fderiv_deckAct (m n k : ℤ) (p : E3) :
    fderiv ℝ (deckAct m n k) p = fderiv ℝ (tauPow k : E3 → E3) p := by
  change fderiv ℝ ((transFun m n) ∘ (tauPow k : E3 → E3)) p = _
  rw [fderiv_comp p ((contDiff_transFun m n).differentiable (by simp) _)
    ((contDiff_tauPow k).differentiable (by simp) _), fderiv_transFun,
    ContinuousLinearMap.id_comp]

lemma fderiv_tauPow_transFun (k m n : ℤ) (p : E3) :
    fderiv ℝ (tauPow k : E3 → E3) (transFun m n p) = fderiv ℝ (tauPow k : E3 → E3) p := by
  have h1 : (tauPow k : E3 → E3) ∘ transFun m n =
      transFun ((catZEquiv ^ k) (m, n)).1 ((catZEquiv ^ k) (m, n)).2 ∘ (tauPow k : E3 → E3) := by
    funext w; exact tauPow_transFun k m n w
  have hL := fderiv_comp p ((contDiff_tauPow k).differentiable (by simp) _)
    ((contDiff_transFun m n).differentiable (by simp) _)
  rw [fderiv_transFun, ContinuousLinearMap.comp_id] at hL
  have hR := fderiv_comp p
    ((contDiff_transFun ((catZEquiv ^ k) (m, n)).1 ((catZEquiv ^ k) (m, n)).2).differentiable
      (by simp) _)
    ((contDiff_tauPow k).differentiable (by simp) _)
  rw [fderiv_transFun, ContinuousLinearMap.id_comp] at hR
  rw [← hL, h1, hR]

lemma fderiv_tauPow_comp (j k : ℤ) (p : E3) :
    (fderiv ℝ (tauPow j : E3 → E3) (tauPow k p)).comp (fderiv ℝ (tauPow k : E3 → E3) p) =
      fderiv ℝ (tauPow (j + k) : E3 → E3) p := by
  have hcomp : ((tauPow j : E3 → E3) ∘ (tauPow k : E3 → E3)) = (tauPow (j + k) : E3 → E3) := by
    funext w
    change (tauPow j) ((tauPow k) w) = (tauPow (j + k)) w
    rw [tauPow, tauPow, tauPow, ← Equiv.Perm.mul_apply, ← zpow_add]
  rw [← fderiv_comp p ((contDiff_tauPow j).differentiable (by simp) _)
    ((contDiff_tauPow k).differentiable (by simp) _), hcomp]

lemma fderiv_tauPow_flowShift (k : ℤ) (t : ℝ) (p : E3) :
    fderiv ℝ (tauPow k : E3 → E3) (flowShift t p) = fderiv ℝ (tauPow k : E3 → E3) p := by
  have h1 : (tauPow k : E3 → E3) ∘ flowShift t = flowShift t ∘ (tauPow k : E3 → E3) := by
    funext w; exact tauPow_flowShift k t w
  have hfs : ∀ q : E3, fderiv ℝ (flowShift t) q = ContinuousLinearMap.id ℝ E3 := by
    intro q
    have : flowShift t = fun w : E3 => w + mkE3 0 0 t := by
      funext w; ext i; fin_cases i <;> simp [flowShift]
    rw [this]
    exact ((hasFDerivAt_id q).add_const _).fderiv
  have hcd_fs : ContDiff ℝ (⊤ : ℕ∞) (flowShift t) :=
    contDiff_flowShift_prod.comp (contDiff_const.prodMk contDiff_id)
  have hL := fderiv_comp p ((contDiff_tauPow k).differentiable (by simp) _)
    (hcd_fs.differentiable (by simp) _)
  rw [hfs p, ContinuousLinearMap.comp_id] at hL
  have hR := fderiv_comp p (hcd_fs.differentiable (by simp) _)
    ((contDiff_tauPow k).differentiable (by simp) _)
  rw [hfs _, ContinuousLinearMap.id_comp] at hR
  rw [← hL, h1, hR]

lemma fderiv_tauPow_zero (p : E3) :
    fderiv ℝ (tauPow 0 : E3 → E3) p = ContinuousLinearMap.id ℝ E3 := by
  have : (tauPow 0 : E3 → E3) = id := by funext w; simp [tauPow]
  rw [this, fderiv_id]

lemma fderiv_tauPow_injective (k : ℤ) (p : E3) {w : E3}
    (hw : fderiv ℝ (tauPow k : E3 → E3) p w = 0) : w = 0 := by
  have hcomp := fderiv_tauPow_comp (-k) k p
  have h0 : (-k) + k = 0 := by ring
  rw [h0, fderiv_tauPow_zero] at hcomp
  have := congr_arg (fun L : E3 →L[ℝ] E3 => L w) hcomp
  simpa [ContinuousLinearMap.comp_apply, hw] using this.symm

/-- Smooth 1D bump equal to `1` on `[0, 11/10]` and `0` outside `(-3/10, 7/5)`. -/
noncomputable def etaBump : ContDiffBump (11 / 20 : ℝ) where
  rIn := 11 / 20
  rOut := 17 / 20
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma etaBump_one_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 11 / 10) : etaBump t = 1 := by
  apply etaBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp [etaBump]; constructor <;> linarith

lemma etaBump_zero_of_le {t : ℝ} (ht : t ≤ -3 / 10) : etaBump t = 0 := by
  apply etaBump.zero_of_le_dist
  rw [Real.dist_eq]
  dsimp [etaBump]
  have : 17 / 20 ≤ 11 / 20 - t := by linarith
  exact le_trans this (by rw [← abs_neg]; simpa using le_abs_self (11 / 20 - t))

lemma etaBump_zero_of_ge {t : ℝ} (ht : 7 / 5 ≤ t) : etaBump t = 0 := by
  apply etaBump.zero_of_le_dist
  rw [Real.dist_eq]
  dsimp [etaBump]
  have : 17 / 20 ≤ t - 11 / 20 := by linarith
  exact le_trans this (le_abs_self (t - 11 / 20))

lemma etaBump_nonneg (t : ℝ) : 0 ≤ etaBump t := etaBump.nonneg

lemma etaBump_le_one (t : ℝ) : etaBump t ≤ 1 := etaBump.le_one

/-- `Γ`-invariant smooth Riemannian inner product `G` on `E3`. -/
noncomputable def gTerm (k : ℤ) (p w₁ w₂ : E3) : ℝ :=
  etaBump ((tauPow k p) 2) *
    @inner ℝ E3 _ (fderiv ℝ (tauPow k : E3 → E3) p w₁) (fderiv ℝ (tauPow k : E3 → E3) p w₂)

noncomputable def gInnerE3 (p w₁ w₂ : E3) : ℝ :=
  ∑' k : ℤ, gTerm k p w₁ w₂

lemma tauPow_add_apply (j k : ℤ) (p : E3) :
    tauPow (j + k) p = tauPow j (tauPow k p) := by
  rw [tauPow, tauPow, tauPow, zpow_add, Equiv.Perm.mul_apply]

lemma gTerm_local_support (p₀ : E3) :
    ∃ (k₀ : ℤ) (U : Set E3), IsOpen U ∧ p₀ ∈ U ∧
      (∀ q ∈ U, 0 ≤ (tauPow k₀ q) 2 + 1 / 10 ∧ (tauPow k₀ q) 2 ≤ 113 / 100) ∧
      (∀ q ∈ U, ∀ k : ℤ, k ∉ ({k₀ - 1, k₀, k₀ + 1} : Finset ℤ) → ∀ w₁ w₂, gTerm k q w₁ w₂ = 0) := by
  obtain ⟨q₀, hqp, _, _, hq2a, hq2b⟩ := exists_fund_rep p₀
  obtain ⟨m, n, k₀, hqeq⟩ := Quotient.exact hqp.symm
  have hk2 : (tauPow k₀ p₀) 2 = q₀ 2 := by
    rw [hqeq]; simp [deckAct, transFun]
  have hcont : Continuous (fun q : E3 => (tauPow k₀ q) 2) :=
    (contDiff_coord_apply 2).continuous.comp (contDiff_tauPow k₀).continuous
  let U : Set E3 := (fun q : E3 => (tauPow k₀ q) 2) ⁻¹' Set.Ioo (-1 / 10) (113 / 100)
  have hUopen : IsOpen U := isOpen_Ioo.preimage hcont
  have hpU : p₀ ∈ U := by
    simp only [U, Set.mem_preimage, Set.mem_Ioo, hk2]
    constructor <;> linarith
  refine ⟨k₀, U, hUopen, hpU, fun q hq => ⟨by linarith [hq.1], le_of_lt hq.2⟩,
    fun q hq k hk w₁ w₂ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hzero : etaBump ((tauPow k q) 2) = 0 := by
    by_cases hgt : k₀ + 2 ≤ k
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - k₀ by omega)
      have hj2 : 2 ≤ j := by omega
      have hk_eq : k = (j : ℤ) + k₀ := by omega
      have htau : tauPow k q = tauPow (j : ℤ) (tauPow k₀ q) := by
        rw [hk_eq, tauPow_add_apply]
      have hle := tauPow_two_le_nat j (tauPow k₀ q)
      rw [← htau] at hle
      have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      exact etaBump_zero_of_le (by linarith [hq.2])
    · have hlt : k ≤ k₀ - 2 := by omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k₀ - k by omega)
      have hj2 : 2 ≤ j := by omega
      have hk_eq : k = -(j : ℤ) + k₀ := by omega
      have htau : tauPow k q = tauPow (-(j : ℤ)) (tauPow k₀ q) := by
        rw [hk_eq, tauPow_add_apply]
      have hge := tauPow_two_ge_neg_nat j (tauPow k₀ q)
      rw [← htau] at hge
      have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      exact etaBump_zero_of_ge (by linarith [hq.1])
  simp [gTerm, hzero]

lemma gInnerE3_eq_finset_sum (p₀ : E3) :
    ∃ (k₀ : ℤ) (U : Set E3), IsOpen U ∧ p₀ ∈ U ∧
      ∀ q ∈ U, ∀ w₁ w₂ : E3,
        gInnerE3 q w₁ w₂ = ∑ k ∈ ({k₀ - 1, k₀, k₀ + 1} : Finset ℤ), gTerm k q w₁ w₂ := by
  obtain ⟨k₀, U, hUopen, hpU, _, hsupp⟩ := gTerm_local_support p₀
  refine ⟨k₀, U, hUopen, hpU, fun q hq w₁ w₂ => ?_⟩
  exact tsum_eq_sum fun k hk => hsupp q hq k hk w₁ w₂

lemma gInnerE3_summable (p w₁ w₂ : E3) : Summable (fun k : ℤ => gTerm k p w₁ w₂) := by
  obtain ⟨k₀, U, _, hpU, _, hsupp⟩ := gTerm_local_support p
  exact summable_of_ne_finset_zero (s := ({k₀ - 1, k₀, k₀ + 1} : Finset ℤ))
    fun k hk => hsupp p hpU k hk w₁ w₂

lemma gInnerE3_symm (p w₁ w₂ : E3) : gInnerE3 p w₁ w₂ = gInnerE3 p w₂ w₁ := by
  unfold gInnerE3 gTerm
  congr 1; funext k; rw [real_inner_comm]

lemma gInnerE3_pos_def (p w : E3) (hw : w ≠ 0) : 0 < gInnerE3 p w w := by
  obtain ⟨q₀, hqp, _, _, hq2a, hq2b⟩ := exists_fund_rep p
  obtain ⟨m, n, k₀, hqeq⟩ := Quotient.exact hqp.symm
  have hk2 : (tauPow k₀ p) 2 = q₀ 2 := by rw [hqeq]; simp [deckAct, transFun]
  have hterm_pos : 0 < gTerm k₀ p w w := by
    unfold gTerm
    have heta : etaBump ((tauPow k₀ p) 2) = 1 := by
      rw [hk2]; exact etaBump_one_of_mem hq2a (by linarith)
    rw [heta, one_mul]
    have hne : fderiv ℝ (tauPow k₀ : E3 → E3) p w ≠ 0 :=
      fun h0 => hw (fderiv_tauPow_injective k₀ p h0)
    exact real_inner_self_pos.mpr hne
  have hnonneg : ∀ k : ℤ, 0 ≤ gTerm k p w w := fun k =>
    mul_nonneg (etaBump_nonneg _) real_inner_self_nonneg
  exact lt_of_lt_of_le hterm_pos ((gInnerE3_summable p w w).le_tsum k₀ fun k _ => hnonneg k)

lemma gInnerE3_deckAct_inv (m n k : ℤ) (p w₁ w₂ : E3) :
    gInnerE3 (deckAct m n k p)
      (fderiv ℝ (deckAct m n k) p w₁) (fderiv ℝ (deckAct m n k) p w₂) =
      gInnerE3 p w₁ w₂ := by
  rw [fderiv_deckAct]
  unfold gInnerE3
  have hstep : ∀ j : ℤ,
      gTerm j (deckAct m n k p) (fderiv ℝ (tauPow k : E3 → E3) p w₁)
        (fderiv ℝ (tauPow k : E3 → E3) p w₂) =
      gTerm (j + k) p w₁ w₂ := by
    intro j
    unfold gTerm deckAct
    have h2 : (tauPow j (transFun m n (tauPow k p))) 2 = (tauPow (j + k) p) 2 := by
      rw [tauPow_transFun, ← tauPow_add_apply]
      simp [transFun]
    rw [h2, fderiv_tauPow_transFun]
    have hc := fderiv_tauPow_comp j k p
    have hw1 : fderiv ℝ (tauPow j : E3 → E3) (tauPow k p)
        (fderiv ℝ (tauPow k : E3 → E3) p w₁) = fderiv ℝ (tauPow (j + k) : E3 → E3) p w₁ :=
      congr_arg (fun L : E3 →L[ℝ] E3 => L w₁) hc
    have hw2 : fderiv ℝ (tauPow j : E3 → E3) (tauPow k p)
        (fderiv ℝ (tauPow k : E3 → E3) p w₂) = fderiv ℝ (tauPow (j + k) : E3 → E3) p w₂ :=
      congr_arg (fun L : E3 →L[ℝ] E3 => L w₂) hc
    rw [hw1, hw2]
  simp_rw [hstep]
  exact (Equiv.addRight k).tsum_eq (fun j : ℤ => gTerm j p w₁ w₂)

lemma contDiff_gInnerE3 (w₁ w₂ : E3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => gInnerE3 p w₁ w₂) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨k₀, U, hUopen, hpU, hsum⟩ := gInnerE3_eq_finset_sum p₀
  have hev : (fun q : E3 => gInnerE3 q w₁ w₂) =ᶠ[𝓝 p₀]
      (fun q : E3 => ∑ k ∈ ({k₀ - 1, k₀, k₀ + 1} : Finset ℤ), gTerm k q w₁ w₂) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUopen.mem_nhds hpU, fun q hq => hsum q hq w₁ w₂⟩
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContDiffAt.sum fun k _ => ?_
  unfold gTerm
  have heta : ContDiff ℝ (⊤ : ℕ∞) (fun q : E3 => etaBump ((tauPow k q) 2)) :=
    (etaBump.contDiff).comp ((contDiff_coord_apply 2).comp (contDiff_tauPow k))
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (fun q : E3 => fderiv ℝ (tauPow k : E3 → E3) q) :=
    (contDiff_tauPow k).fderiv_right (by simp)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : E3 => fderiv ℝ (tauPow k : E3 → E3) q w₁) :=
    (ContinuousLinearMap.apply ℝ E3 w₁).contDiff.comp hdf
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : E3 => fderiv ℝ (tauPow k : E3 → E3) q w₂) :=
    (ContinuousLinearMap.apply ℝ E3 w₂).contDiff.comp hdf
  exact (heta.mul (h1.inner ℝ h2)).contDiffAt

noncomputable def gInnerLin (p : E3) : E3 →ₗ[ℝ] E3 →ₗ[ℝ] ℝ where
  toFun w₁ :=
    { toFun := fun w₂ => gInnerE3 p w₁ w₂
      map_add' := fun a b => by
        unfold gInnerE3
        have h : ∀ k : ℤ, gTerm k p w₁ (a + b) = gTerm k p w₁ a + gTerm k p w₁ b := fun k => by
          unfold gTerm; rw [map_add, inner_add_right, mul_add]
        simp_rw [h]
        exact (gInnerE3_summable p w₁ a).tsum_add (gInnerE3_summable p w₁ b)
      map_smul' := fun c a => by
        unfold gInnerE3
        have h : ∀ k : ℤ, gTerm k p w₁ (c • a) = c * gTerm k p w₁ a := fun k => by
          unfold gTerm; rw [map_smul, real_inner_smul_right]; ring
        simp_rw [h]
        simpa [smul_eq_mul] using tsum_mul_left }
  map_add' := fun a b => by
    ext w₂
    change gInnerE3 p (a + b) w₂ = gInnerE3 p a w₂ + gInnerE3 p b w₂
    unfold gInnerE3
    have h : ∀ k : ℤ, gTerm k p (a + b) w₂ = gTerm k p a w₂ + gTerm k p b w₂ := fun k => by
      unfold gTerm; rw [map_add, inner_add_left, mul_add]
    simp_rw [h]
    exact (gInnerE3_summable p a w₂).tsum_add (gInnerE3_summable p b w₂)
  map_smul' := fun c a => by
    ext w₂
    change gInnerE3 p (c • a) w₂ = c * gInnerE3 p a w₂
    unfold gInnerE3
    have h : ∀ k : ℤ, gTerm k p (c • a) w₂ = c * gTerm k p a w₂ := fun k => by
      unfold gTerm; rw [map_smul, real_inner_smul_left]; ring
    simp_rw [h]
    exact tsum_mul_left

noncomputable def mrMetric : OMA.S_mo_278325.SmoothRiemannianMetric 3 Mr where
  inner x := gInnerLin (rep x)
  symm x u v := gInnerE3_symm (rep x) u v
  pos_def x u hu := gInnerE3_pos_def (rep x) u hu
  smooth_in_charts x₀ u v := by
    have heq : ∀ y ∈ (chartAt E3 x₀).target,
        gInnerLin (rep ((chartAt E3 x₀).symm y))
          (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 x₀).symm y u)
          (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 x₀).symm y v) =
        gInnerE3 y u v := by
      intro y hy
      have hy' : y ∈ Metric.ball (rep x₀) (1 / 8) := hy
      have hrel : deckRel y (rep (proj y)) := Quotient.exact (proj_rep (proj y)).symm
      rcases hrel with ⟨m, n, k, hrep⟩
      have hu := mfderiv_localChart_symm_apply (p₀ := rep x₀) hrep u
      have hv := mfderiv_localChart_symm_apply (p₀ := rep x₀) hrep v
      change gInnerE3 (rep (proj y))
        (mfderiv (𝓡 3) (𝓡 3) (localChart (rep x₀)).symm y u : E3)
        (mfderiv (𝓡 3) (𝓡 3) (localChart (rep x₀)).symm y v : E3) = gInnerE3 y u v
      rw [hu, hv, hrep, gInnerE3_deckAct_inv]
    exact (contDiff_gInnerE3 u v).contDiffOn.congr heq

/-! ### Stage 2B: Explicit Anosov Splitting `alphaU, alphaS` and Proof of `IsAnosovFlow` -/

noncomputable def dRoofU (u v : ℝ) : ℝ :=
  (Real.sqrt 2 / 100) * (2 * Real.pi * phiG / (phiG ^ 2 + 1)) *
    Real.sin (2 * Real.pi * coordA u v)

noncomputable def dRoofV (u v : ℝ) : ℝ :=
  (Real.sqrt 2 / 100) * (2 * Real.pi / (phiG ^ 2 + 1)) *
    Real.sin (2 * Real.pi * coordA u v)

lemma dRoofU_periodic (u v : ℝ) (m n : ℤ) :
    dRoofU (u + latU m n) (v + latV m n) = dRoofU u v := by
  unfold dRoofU
  rw [coordA_add_lat]
  have : 2 * Real.pi * (coordA u v + (m : ℝ)) =
      2 * Real.pi * coordA u v + (m : ℤ) * (2 * Real.pi) := by ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma dRoofV_periodic (u v : ℝ) (m n : ℤ) :
    dRoofV (u + latU m n) (v + latV m n) = dRoofV u v := by
  unfold dRoofV
  rw [coordA_add_lat]
  have : 2 * Real.pi * (coordA u v + (m : ℝ)) =
      2 * Real.pi * coordA u v + (m : ℤ) * (2 * Real.pi) := by ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma abs_dRoofU_le (u v : ℝ) : |dRoofU u v| ≤ 1 / 10 := by
  unfold dRoofU
  have hpi : 0 < Real.pi ∧ Real.pi < 4 := ⟨Real.pi_pos, Real.pi_lt_four⟩
  have hsq2 : 0 ≤ Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
    refine ⟨Real.sqrt_nonneg 2, ?_⟩
    have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hden : (2 : ℝ) < phiG ^ 2 + 1 := by nlinarith [phiG_gt_one]
  have hphi_pos : 0 < phiG := by linarith [phiG_gt_one]
  have hcoeff_pos : 0 ≤ (Real.sqrt 2 / 100) * (2 * Real.pi * phiG / (phiG ^ 2 + 1)) := by
    positivity
  have hfrac : 2 * Real.pi * phiG / (phiG ^ 2 + 1) ≤ 6 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [phiG_gt_one, phiG_lt_two, hpi.2]
  rw [abs_mul, abs_of_nonneg hcoeff_pos]
  calc (Real.sqrt 2 / 100) * (2 * Real.pi * phiG / (phiG ^ 2 + 1)) *
        |Real.sin (2 * Real.pi * coordA u v)|
      ≤ (Real.sqrt 2 / 100) * (2 * Real.pi * phiG / (phiG ^ 2 + 1)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcoeff_pos
    _ ≤ (3 / 200) * 6 * 1 := by nlinarith [hsq2.1, hsq2.2, hfrac]
    _ ≤ 1 / 10 := by norm_num

lemma abs_dRoofV_le (u v : ℝ) : |dRoofV u v| ≤ 1 / 10 := by
  unfold dRoofV
  have hpi : 0 < Real.pi ∧ Real.pi < 4 := ⟨Real.pi_pos, Real.pi_lt_four⟩
  have hsq2 : 0 ≤ Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
    refine ⟨Real.sqrt_nonneg 2, ?_⟩
    have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hden : (2 : ℝ) < phiG ^ 2 + 1 := by nlinarith [phiG_gt_one]
  have hcoeff_pos : 0 ≤ (Real.sqrt 2 / 100) * (2 * Real.pi / (phiG ^ 2 + 1)) := by positivity
  have hfrac : 2 * Real.pi / (phiG ^ 2 + 1) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith [hpi.2]
  rw [abs_mul, abs_of_nonneg hcoeff_pos]
  calc (Real.sqrt 2 / 100) * (2 * Real.pi / (phiG ^ 2 + 1)) *
        |Real.sin (2 * Real.pi * coordA u v)|
      ≤ (Real.sqrt 2 / 100) * (2 * Real.pi / (phiG ^ 2 + 1)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hcoeff_pos
    _ ≤ (3 / 200) * 4 * 1 := by nlinarith [hsq2.1, hsq2.2, hfrac]
    _ ≤ 1 / 10 := by norm_num

lemma hasFDerivAt_roof_E3 (p : E3) :
    HasFDerivAt (fun q : E3 => roof (q 0) (q 1))
      (dRoofU (p 0) (p 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
       dRoofV (p 0) (p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
  let L0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let L1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  have hA : HasFDerivAt (fun q : E3 => 2 * Real.pi * coordA (q 0) (q 1))
      ((2 * Real.pi * phiG / (phiG ^ 2 + 1)) • L0 +
       (2 * Real.pi / (phiG ^ 2 + 1)) • L1) p := by
    have hfun : (fun q : E3 => 2 * Real.pi * coordA (q 0) (q 1)) =
        fun q : E3 => ((2 * Real.pi * phiG / (phiG ^ 2 + 1)) • L0 +
          (2 * Real.pi / (phiG ^ 2 + 1)) • L1) q := by
      funext q
      simp [L0, L1, coordA]
      ring
    rw [hfun]
    exact ContinuousLinearMap.hasFDerivAt _
  have hcos : HasFDerivAt (fun q : E3 => Real.cos (2 * Real.pi * coordA (q 0) (q 1)))
      ((-Real.sin (2 * Real.pi * coordA (p 0) (p 1))) •
        ((2 * Real.pi * phiG / (phiG ^ 2 + 1)) • L0 +
         (2 * Real.pi / (phiG ^ 2 + 1)) • L1)) p :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt p hA
  have hroof := (((hasFDerivAt_const (1 : ℝ) p).sub hcos).const_mul (Real.sqrt 2 / 100)).const_add 1
  have hdeq : (dRoofU (p 0) (p 1) • L0 + dRoofV (p 0) (p 1) • L1) =
      (Real.sqrt 2 / 100) • (0 - (-Real.sin (2 * Real.pi * coordA (p 0) (p 1))) •
        ((2 * Real.pi * phiG / (phiG ^ 2 + 1)) • L0 +
         (2 * Real.pi / (phiG ^ 2 + 1)) • L1)) := by
    ext w
    simp [dRoofU, dRoofV, L0, L1]
    ring
  change HasFDerivAt (fun q : E3 => roof (q 0) (q 1))
    (dRoofU (p 0) (p 1) • L0 + dRoofV (p 0) (p 1) • L1) p
  rw [hdeq]
  exact hroof

lemma fderiv_tauFun_apply (p w : E3) :
    fderiv ℝ tauFun p w =
      mkE3 (lamG * w 0) (lamG⁻¹ * w 1)
        (w 2 - dRoofU (p 0) (p 1) * w 0 - dRoofV (p 0) (p 1) * w 1) := by
  let L0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let L1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let L2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let M : E3 →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      match i with
      | 0 => lamG • L0
      | 1 => lamG⁻¹ • L1
      | 2 => L2 - (dRoofU (p 0) (p 1) • L0 + dRoofV (p 0) (p 1) • L1)
  have hpi : HasFDerivAt
      (fun q : E3 => ![lamG * q 0, lamG⁻¹ * q 1, q 2 - roof (q 0) (q 1)]) M p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [M, L0] using L0.hasFDerivAt.const_mul lamG
    · simpa [M, L1] using L1.hasFDerivAt.const_mul lamG⁻¹
    · exact L2.hasFDerivAt.sub (hasFDerivAt_roof_E3 p)
  have htau : HasFDerivAt tauFun
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        M) p :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp p hpi
  rw [htau.fderiv]
  ext i; fin_cases i
  · simp [M, L0, mkE3]
  · simp [M, L1, mkE3]
  · simp [M, L0, L1, L2, mkE3]; ring

lemma fderiv_tauPow_one_eq (p : E3) :
    fderiv ℝ (tauPow 1 : E3 → E3) p = fderiv ℝ tauFun p := by
  have : (tauPow 1 : E3 → E3) = tauFun := by funext q; simp [tauPow, tauEquiv]
  rw [this]

lemma fderiv_tauPow_neg_one_apply (p w : E3) :
    fderiv ℝ (tauPow (-1) : E3 → E3) p w =
      mkE3 (lamG⁻¹ * w 0) (lamG * w 1)
        (w 2 + dRoofU (lamG⁻¹ * p 0) (lamG * p 1) * (lamG⁻¹ * w 0) +
          dRoofV (lamG⁻¹ * p 0) (lamG * p 1) * (lamG * w 1)) := by
  let q := tauPow (-1) p
  let z := fderiv ℝ (tauPow (-1) : E3 → E3) p w
  have hcomp := fderiv_tauPow_comp 1 (-1) p
  have h0 : (1 : ℤ) + (-1 : ℤ) = 0 := by ring
  rw [h0, fderiv_tauPow_zero] at hcomp
  have hz : fderiv ℝ tauFun q z = w := by
    have := congr_arg (fun L : E3 →L[ℝ] E3 => L w) hcomp
    rw [ContinuousLinearMap.comp_apply, fderiv_tauPow_one_eq] at this
    exact this
  rw [fderiv_tauFun_apply] at hz
  have hq0 : q 0 = lamG⁻¹ * p 0 := by simp [q, tauPow, tauEquiv, tauInvFun]
  have hq1 : q 1 = lamG * p 1 := by simp [q, tauPow, tauEquiv, tauInvFun]
  have hz0 : z 0 = lamG⁻¹ * w 0 := by
    have := congr_arg (fun a : E3 => a 0) hz
    simp only [mkE3_zero] at this
    field_simp [lamG_ne_zero] at this ⊢
    linarith
  have hz1 : z 1 = lamG * w 1 := by
    have := congr_arg (fun a : E3 => a 1) hz
    simp only [mkE3_one] at this
    have : lamG * (lamG⁻¹ * z 1) = lamG * w 1 := congr_arg (lamG * ·) this
    field_simp [lamG_ne_zero] at this
    exact this
  have hz2 : z 2 = w 2 + dRoofU (lamG⁻¹ * p 0) (lamG * p 1) * (lamG⁻¹ * w 0) +
      dRoofV (lamG⁻¹ * p 0) (lamG * p 1) * (lamG * w 1) := by
    have := congr_arg (fun a : E3 => a 2) hz
    simp only [mkE3_two, hq0, hq1, hz0, hz1] at this
    linarith
  ext i; fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2

/-- Unstable and stable tilt slopes `alphaU, alphaS` for the invariant Anosov splitting. -/
noncomputable def alphaU (u v : ℝ) : ℝ :=
  - ∑' k : ℕ, (lamG⁻¹) ^ (k + 1) * dRoofU ((lamG⁻¹) ^ (k + 1) * u) (lamG ^ (k + 1) * v)

noncomputable def alphaS (u v : ℝ) : ℝ :=
  ∑' k : ℕ, (lamG⁻¹) ^ k * dRoofV (lamG ^ k * u) ((lamG⁻¹) ^ k * v)

lemma lamG_inv_pos : 0 < lamG⁻¹ := inv_pos.mpr lamG_pos

lemma lamG_inv_lt_half : lamG⁻¹ < 1 / 2 := by
  have h : 1 < lamG * (1 / 2) := by linarith [lamG_gt_two]
  have := mul_lt_mul_of_pos_left h lamG_inv_pos
  rw [← mul_assoc, inv_mul_cancel₀ lamG_ne_zero, one_mul, mul_one] at this
  exact this

lemma summable_half_geom : Summable (fun k : ℕ => (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 10)

lemma summable_alphaU_terms (u v : ℝ) :
    Summable (fun k : ℕ => (lamG⁻¹) ^ (k + 1) *
      dRoofU ((lamG⁻¹) ^ (k + 1) * u) (lamG ^ (k + 1) * v)) := by
  refine Summable.of_norm_bounded summable_half_geom fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt lamG_inv_pos) _)]
  have h1 : (lamG⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    calc (lamG⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
      _ = (1 / 2 : ℝ) ^ k * (1 / 2) := by rw [pow_succ]
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (1 / 2 : ℝ) ^ k := mul_one _
  calc (lamG⁻¹) ^ (k + 1) * |dRoofU ((lamG⁻¹) ^ (k + 1) * u) (lamG ^ (k + 1) * v)|
      ≤ (1 / 2 : ℝ) ^ k * (1 / 10) :=
        mul_le_mul h1 (abs_dRoofU_le _ _) (abs_nonneg _) (by positivity)
    _ = (1 / 10) * (1 / 2 : ℝ) ^ k := by ring

lemma summable_alphaS_terms (u v : ℝ) :
    Summable (fun k : ℕ => (lamG⁻¹) ^ k * dRoofV (lamG ^ k * u) ((lamG⁻¹) ^ k * v)) := by
  refine Summable.of_norm_bounded summable_half_geom fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt lamG_inv_pos) _)]
  have h1 : (lamG⁻¹) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
  calc (lamG⁻¹) ^ k * |dRoofV (lamG ^ k * u) ((lamG⁻¹) ^ k * v)|
      ≤ (1 / 2 : ℝ) ^ k * (1 / 10) :=
        mul_le_mul h1 (abs_dRoofV_le _ _) (abs_nonneg _) (by positivity)
    _ = (1 / 10) * (1 / 2 : ℝ) ^ k := by ring

lemma abs_alphaU_le (u v : ℝ) : |alphaU u v| ≤ 1 / 5 := by
  unfold alphaU
  rw [abs_neg]
  have hts : ∑' k : ℕ, (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / 5 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc |∑' k : ℕ, (lamG⁻¹) ^ (k + 1) * dRoofU ((lamG⁻¹) ^ (k + 1) * u) (lamG ^ (k + 1) * v)|
      ≤ ∑' k : ℕ, |(lamG⁻¹) ^ (k + 1) * dRoofU ((lamG⁻¹) ^ (k + 1) * u) (lamG ^ (k + 1) * v)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_alphaU_terms u v).norm
    _ ≤ ∑' k : ℕ, (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_)
          (summable_alphaU_terms u v).abs summable_half_geom
        rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt lamG_inv_pos) _)]
        have h1 : (lamG⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
          calc (lamG⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
                pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
            _ = (1 / 2 : ℝ) ^ k * (1 / 2) := by rw [pow_succ]
            _ ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
            _ = (1 / 2 : ℝ) ^ k := mul_one _
        calc (lamG⁻¹) ^ (k + 1) * |dRoofU _ _|
            ≤ (1 / 2 : ℝ) ^ k * (1 / 10) :=
              mul_le_mul h1 (abs_dRoofU_le _ _) (abs_nonneg _) (by positivity)
          _ = (1 / 10) * (1 / 2 : ℝ) ^ k := by ring
    _ = 1 / 5 := hts

lemma abs_alphaS_le (u v : ℝ) : |alphaS u v| ≤ 1 / 5 := by
  unfold alphaS
  have hts : ∑' k : ℕ, (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / 5 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc |∑' k : ℕ, (lamG⁻¹) ^ k * dRoofV (lamG ^ k * u) ((lamG⁻¹) ^ k * v)|
      ≤ ∑' k : ℕ, |(lamG⁻¹) ^ k * dRoofV (lamG ^ k * u) ((lamG⁻¹) ^ k * v)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_alphaS_terms u v).norm
    _ ≤ ∑' k : ℕ, (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_)
          (summable_alphaS_terms u v).abs summable_half_geom
        rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt lamG_inv_pos) _)]
        have h1 : (lamG⁻¹) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
        calc (lamG⁻¹) ^ k * |dRoofV _ _|
            ≤ (1 / 2 : ℝ) ^ k * (1 / 10) :=
              mul_le_mul h1 (abs_dRoofV_le _ _) (abs_nonneg _) (by positivity)
          _ = (1 / 10) * (1 / 2 : ℝ) ^ k := by ring
    _ = 1 / 5 := hts

lemma continuous_alphaU_E3 : Continuous (fun p : E3 => alphaU (p 0) (p 1)) := by
  unfold alphaU
  refine Continuous.neg (continuous_tsum (fun k => ?_) summable_half_geom fun k p => ?_)
  · unfold dRoofU coordA
    exact continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul ((((continuous_const.mul (contDiff_coord_apply 0).continuous).mul
        continuous_const).add
          (continuous_const.mul (contDiff_coord_apply 1).continuous)).div_const _))))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt lamG_inv_pos) _)]
    have h1 : (lamG⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
      calc (lamG⁻¹) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
            pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
        _ = (1 / 2 : ℝ) ^ k * (1 / 2) := by rw [pow_succ]
        _ ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = (1 / 2 : ℝ) ^ k := mul_one _
    calc (lamG⁻¹) ^ (k + 1) * |dRoofU _ _|
        ≤ (1 / 2 : ℝ) ^ k * (1 / 10) :=
          mul_le_mul h1 (abs_dRoofU_le _ _) (abs_nonneg _) (by positivity)
      _ = (1 / 10) * (1 / 2 : ℝ) ^ k := by ring

lemma continuous_alphaS_E3 : Continuous (fun p : E3 => alphaS (p 0) (p 1)) := by
  unfold alphaS
  refine continuous_tsum (fun k => ?_) summable_half_geom fun k p => ?_
  · unfold dRoofV coordA
    exact continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul ((((continuous_const.mul (contDiff_coord_apply 0).continuous).mul
        continuous_const).add
          (continuous_const.mul (contDiff_coord_apply 1).continuous)).div_const _))))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt lamG_inv_pos) _)]
    have h1 : (lamG⁻¹) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
    calc (lamG⁻¹) ^ k * |dRoofV _ _|
        ≤ (1 / 2 : ℝ) ^ k * (1 / 10) :=
          mul_le_mul h1 (abs_dRoofV_le _ _) (abs_nonneg _) (by positivity)
      _ = (1 / 10) * (1 / 2 : ℝ) ^ k := by ring

lemma lat_pow_cat (k : ℕ) (m n : ℤ) :
    ∃ m' n' : ℤ, lamG ^ k * latU m n = latU m' n' ∧ (lamG⁻¹) ^ k * latV m n = latV m' n' := by
  induction k with
  | zero => exact ⟨m, n, by simp, by simp⟩
  | succ i ih =>
    rcases ih with ⟨m', n', h1, h2⟩
    refine ⟨2 * m' + n', m' + n', ?_, ?_⟩
    · rw [pow_succ', mul_assoc, h1, latU_cat]
    · rw [pow_succ', mul_assoc, h2, latV_cat]

lemma lat_pow_cat_inv (k : ℕ) (m n : ℤ) :
    ∃ m' n' : ℤ, (lamG⁻¹) ^ k * latU m n = latU m' n' ∧ lamG ^ k * latV m n = latV m' n' := by
  induction k with
  | zero => exact ⟨m, n, by simp, by simp⟩
  | succ i ih =>
    rcases ih with ⟨m', n', h1, h2⟩
    refine ⟨m' - n', -m' + 2 * n', ?_, ?_⟩
    · rw [pow_succ', mul_assoc, h1, latU_cat_inv]
    · rw [pow_succ', mul_assoc, h2, latV_cat_inv]

lemma alphaU_periodic (u v : ℝ) (m n : ℤ) :
    alphaU (u + latU m n) (v + latV m n) = alphaU u v := by
  unfold alphaU
  congr 1; congr 1; funext k
  obtain ⟨m', n', h1, h2⟩ := lat_pow_cat_inv (k + 1) m n
  rw [mul_add, mul_add, h1, h2, dRoofU_periodic]

lemma alphaS_periodic (u v : ℝ) (m n : ℤ) :
    alphaS (u + latU m n) (v + latV m n) = alphaS u v := by
  unfold alphaS
  congr 1; funext k
  obtain ⟨m', n', h1, h2⟩ := lat_pow_cat k m n
  rw [mul_add, mul_add, h1, h2, dRoofV_periodic]

lemma alphaU_tau_eq (u v : ℝ) :
    alphaU u v - dRoofU u v = lamG * alphaU (lamG * u) (lamG⁻¹ * v) := by
  unfold alphaU
  have hshift := (summable_alphaU_terms (lamG * u) (lamG⁻¹ * v)).tsum_eq_zero_add
  have hterm0 : (lamG⁻¹) ^ 1 * dRoofU ((lamG⁻¹) ^ 1 * (lamG * u)) (lamG ^ 1 * (lamG⁻¹ * v)) =
      lamG⁻¹ * dRoofU u v := by
    simp [lamG_ne_zero]
  have htermk : ∀ k : ℕ,
      (lamG⁻¹) ^ (k + 1 + 1) * dRoofU ((lamG⁻¹) ^ (k + 1 + 1) * (lamG * u))
        (lamG ^ (k + 1 + 1) * (lamG⁻¹ * v)) =
      lamG⁻¹ * ((lamG⁻¹) ^ (k + 1) * dRoofU ((lamG⁻¹) ^ (k + 1) * u) (lamG ^ (k + 1) * v)) := by
    intro k
    have ha : (lamG⁻¹) ^ (k + 1 + 1) * (lamG * u) = (lamG⁻¹) ^ (k + 1) * u := by
      rw [pow_succ, mul_assoc, ← mul_assoc lamG⁻¹ lamG u, inv_mul_cancel₀ lamG_ne_zero, one_mul]
    have hb : lamG ^ (k + 1 + 1) * (lamG⁻¹ * v) = lamG ^ (k + 1) * v := by
      rw [pow_succ, mul_assoc, ← mul_assoc lamG lamG⁻¹ v, mul_inv_cancel₀ lamG_ne_zero, one_mul]
    rw [ha, hb, pow_succ']; ring
  rw [hshift, hterm0]
  simp_rw [htermk]
  rw [tsum_mul_left]
  field_simp [lamG_ne_zero]
  ring

lemma alphaS_tau_eq (u v : ℝ) :
    alphaS u v - dRoofV u v = lamG⁻¹ * alphaS (lamG * u) (lamG⁻¹ * v) := by
  unfold alphaS
  have hshift := (summable_alphaS_terms u v).tsum_eq_zero_add
  have hterm0 : (lamG⁻¹) ^ 0 * dRoofV (lamG ^ 0 * u) ((lamG⁻¹) ^ 0 * v) = dRoofV u v := by simp
  have htermk : ∀ k : ℕ,
      (lamG⁻¹) ^ (k + 1) * dRoofV (lamG ^ (k + 1) * u) ((lamG⁻¹) ^ (k + 1) * v) =
      lamG⁻¹ * ((lamG⁻¹) ^ k * dRoofV (lamG ^ k * (lamG * u)) ((lamG⁻¹) ^ k * (lamG⁻¹ * v))) := by
    intro k
    have ha : lamG ^ (k + 1) * u = lamG ^ k * (lamG * u) := by rw [pow_succ, mul_assoc]
    have hb : (lamG⁻¹) ^ (k + 1) * v = (lamG⁻¹) ^ k * (lamG⁻¹ * v) := by rw [pow_succ, mul_assoc]
    rw [ha, hb, pow_succ']; ring
  rw [hshift, hterm0]
  simp_rw [htermk]
  rw [tsum_mul_left]
  ring

/-- Canonical unstable and stable basis vectors in `E3` at `p`. -/
noncomputable def eU (p : E3) : E3 := mkE3 1 0 (alphaU (p 0) (p 1))
noncomputable def eS (p : E3) : E3 := mkE3 0 1 (alphaS (p 0) (p 1))

lemma eU_transFun (m n : ℤ) (p : E3) : eU (transFun m n p) = eU p := by
  simp [eU, transFun, alphaU_periodic]

lemma eS_transFun (m n : ℤ) (p : E3) : eS (transFun m n p) = eS p := by
  simp [eS, transFun, alphaS_periodic]

lemma eU_flowShift (t : ℝ) (p : E3) : eU (flowShift t p) = eU p := rfl
lemma eS_flowShift (t : ℝ) (p : E3) : eS (flowShift t p) = eS p := rfl

lemma fderiv_tauFun_eU (p : E3) :
    fderiv ℝ tauFun p (eU p) = lamG • eU (tauFun p) := by
  rw [fderiv_tauFun_apply]
  ext i; fin_cases i
  · simp [eU, tauFun]
  · simp [eU, tauFun]
  · simp only [eU, tauFun, mkE3_zero, mkE3_one, mkE3_two, mul_one, mul_zero, sub_zero,
      PiLp.smul_apply, smul_eq_mul]
    exact alphaU_tau_eq (p 0) (p 1)

lemma fderiv_tauFun_eS (p : E3) :
    fderiv ℝ tauFun p (eS p) = lamG⁻¹ • eS (tauFun p) := by
  rw [fderiv_tauFun_apply]
  ext i; fin_cases i
  · simp [eS, tauFun]
  · simp [eS, tauFun]
  · simp only [eS, tauFun, mkE3_zero, mkE3_one, mkE3_two, mul_one, mul_zero, sub_zero,
      PiLp.smul_apply, smul_eq_mul]
    exact alphaS_tau_eq (p 0) (p 1)

lemma fderiv_tauFun_e0 (p : E3) :
    fderiv ℝ tauFun p (mkE3 0 0 1) = mkE3 0 0 1 := by
  rw [fderiv_tauFun_apply]
  ext i; fin_cases i <;> simp

lemma fderiv_tauPow_eU (k : ℤ) (p : E3) :
    fderiv ℝ (tauPow k : E3 → E3) p (eU p) = lamG ^ k • eU (tauPow k p) := by
  induction k using Int.induction_on with
  | zero => simp only [fderiv_tauPow_zero, ContinuousLinearMap.id_apply, zpow_zero, one_smul]; rfl
  | succ i ih =>
    have hc := fderiv_tauPow_comp 1 (i : ℤ) p
    have h1 := congr_arg (fun L : E3 →L[ℝ] E3 => L (eU p)) hc
    rw [ContinuousLinearMap.comp_apply, ih, map_smul, fderiv_tauPow_one_eq,
      fderiv_tauFun_eU, smul_smul, show (1 : ℤ) + (i : ℤ) = (i : ℤ) + 1 by ring] at h1
    rw [← h1, zpow_add₀ lamG_ne_zero, zpow_one, mul_comm]
    congr 1
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow_add_apply]
    rfl
  | pred i ih =>
    have hc := fderiv_tauPow_comp 1 (-(i : ℤ) - 1) p
    have hsum : (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) := by ring
    rw [hsum] at hc
    have h1 := congr_arg (fun L : E3 →L[ℝ] E3 => L (eU p)) hc
    rw [ContinuousLinearMap.comp_apply, ih, fderiv_tauPow_one_eq] at h1
    have h2 : fderiv ℝ tauFun (tauPow (-(i : ℤ) - 1) p)
        (lamG ^ (-(i : ℤ) - 1) • eU (tauPow (-(i : ℤ) - 1) p)) =
        lamG ^ (-(i : ℤ)) • eU (tauPow (-(i : ℤ)) p) := by
      rw [map_smul, fderiv_tauFun_eU, smul_smul]
      have heq : tauFun (tauPow (-(i : ℤ) - 1) p) = tauPow (-(i : ℤ)) p := by
        have := tauPow_add_apply 1 (-(i : ℤ) - 1) p
        rw [hsum] at this; exact this.symm
      rw [heq]
      congr 1
      rw [zpow_sub₀ lamG_ne_zero, zpow_one]; field_simp [lamG_ne_zero]
    have hsub : fderiv ℝ tauFun (tauPow (-(i : ℤ) - 1) p)
        (fderiv ℝ (tauPow (-(i : ℤ) - 1) : E3 → E3) p (eU p) -
          lamG ^ (-(i : ℤ) - 1) • eU (tauPow (-(i : ℤ) - 1) p)) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    rw [← fderiv_tauPow_one_eq] at hsub
    exact sub_eq_zero.mp (fderiv_tauPow_injective 1 _ hsub)

lemma fderiv_tauPow_eS (k : ℤ) (p : E3) :
    fderiv ℝ (tauPow k : E3 → E3) p (eS p) = lamG ^ (-k) • eS (tauPow k p) := by
  induction k using Int.induction_on with
  | zero => simp only [fderiv_tauPow_zero, ContinuousLinearMap.id_apply, neg_zero, zpow_zero,
      one_smul]; rfl
  | succ i ih =>
    have hc := fderiv_tauPow_comp 1 (i : ℤ) p
    have h1 := congr_arg (fun L : E3 →L[ℝ] E3 => L (eS p)) hc
    rw [ContinuousLinearMap.comp_apply, ih, map_smul, fderiv_tauPow_one_eq,
      fderiv_tauFun_eS, smul_smul, show (1 : ℤ) + (i : ℤ) = (i : ℤ) + 1 by ring] at h1
    rw [← h1, show -((i : ℤ) + 1) = (-(i : ℤ)) + (-1 : ℤ) by ring,
      zpow_add₀ lamG_ne_zero, zpow_neg_one]
    congr 1
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow_add_apply]
    rfl
  | pred i ih =>
    have hc := fderiv_tauPow_comp 1 (-(i : ℤ) - 1) p
    have hsum : (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) := by ring
    rw [hsum] at hc
    have h1 := congr_arg (fun L : E3 →L[ℝ] E3 => L (eS p)) hc
    rw [ContinuousLinearMap.comp_apply, ih, fderiv_tauPow_one_eq] at h1
    have h2 : fderiv ℝ tauFun (tauPow (-(i : ℤ) - 1) p)
        (lamG ^ (-(-(i : ℤ) - 1)) • eS (tauPow (-(i : ℤ) - 1) p)) =
        lamG ^ (-(-(i : ℤ))) • eS (tauPow (-(i : ℤ)) p) := by
      rw [map_smul, fderiv_tauFun_eS, smul_smul]
      have heq : tauFun (tauPow (-(i : ℤ) - 1) p) = tauPow (-(i : ℤ)) p := by
        have := tauPow_add_apply 1 (-(i : ℤ) - 1) p
        rw [hsum] at this; exact this.symm
      rw [heq]
      congr 1
      rw [show -(-(i : ℤ) - 1) = (i : ℤ) + 1 by ring, show -(-(i : ℤ)) = (i : ℤ) by ring,
        zpow_add₀ lamG_ne_zero, zpow_one]
      field_simp [lamG_ne_zero]
    have hsub : fderiv ℝ tauFun (tauPow (-(i : ℤ) - 1) p)
        (fderiv ℝ (tauPow (-(i : ℤ) - 1) : E3 → E3) p (eS p) -
          lamG ^ (-(-(i : ℤ) - 1)) • eS (tauPow (-(i : ℤ) - 1) p)) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    rw [← fderiv_tauPow_one_eq] at hsub
    exact sub_eq_zero.mp (fderiv_tauPow_injective 1 _ hsub)

lemma fderiv_tauPow_e0 (k : ℤ) (p : E3) :
    fderiv ℝ (tauPow k : E3 → E3) p (mkE3 0 0 1) = mkE3 0 0 1 := by
  induction k using Int.induction_on with
  | zero => simp [fderiv_tauPow_zero]
  | succ i ih =>
    have hc := fderiv_tauPow_comp 1 (i : ℤ) p
    have h1 := congr_arg (fun L : E3 →L[ℝ] E3 => L (mkE3 0 0 1)) hc
    rw [ContinuousLinearMap.comp_apply, ih, fderiv_tauPow_one_eq, fderiv_tauFun_e0,
      show (1 : ℤ) + (i : ℤ) = (i : ℤ) + 1 by ring] at h1
    exact h1.symm
  | pred i ih =>
    have hc := fderiv_tauPow_comp 1 (-(i : ℤ) - 1) p
    have hsum : (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) := by ring
    rw [hsum] at hc
    have h1 := congr_arg (fun L : E3 →L[ℝ] E3 => L (mkE3 0 0 1)) hc
    rw [ContinuousLinearMap.comp_apply, ih, fderiv_tauPow_one_eq] at h1
    have hsub : fderiv ℝ tauFun (tauPow (-(i : ℤ) - 1) p)
        (fderiv ℝ (tauPow (-(i : ℤ) - 1) : E3 → E3) p (mkE3 0 0 1) - mkE3 0 0 1) = 0 := by
      rw [map_sub, h1, fderiv_tauFun_e0, sub_self]
    rw [← fderiv_tauPow_one_eq] at hsub
    exact sub_eq_zero.mp (fderiv_tauPow_injective 1 _ hsub)

/-- Uniform metric equivalence on the fundamental domain `0 ≤ p 2 ≤ 103 / 100`. -/
lemma norm_sq_le_gInnerE3 {p : E3} (hp0 : 0 ≤ p 2) (hp1 : p 2 ≤ 103 / 100) (w : E3) :
    ‖w‖ ^ 2 ≤ gInnerE3 p w w := by
  have hnonneg : ∀ k : ℤ, 0 ≤ gTerm k p w w := fun k =>
    mul_nonneg (etaBump_nonneg _) real_inner_self_nonneg
  have hle := (gInnerE3_summable p w w).le_tsum (0 : ℤ) fun k _ => hnonneg k
  have h0 : gTerm 0 p w w = ‖w‖ ^ 2 := by
    unfold gTerm
    have heta : etaBump ((tauPow 0 p) 2) = 1 := by
      simpa [tauPow] using etaBump_one_of_mem hp0 (by linarith)
    rw [heta, one_mul, fderiv_tauPow_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  unfold gInnerE3
  linarith

lemma norm_sq_E3 (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_three]

lemma gInnerE3_le_hundred_norm_sq {p : E3} (hp0 : 0 ≤ p 2) (hp1 : p 2 ≤ 103 / 100) (w : E3) :
    gInnerE3 p w w ≤ 100 * ‖w‖ ^ 2 := by
  have hsupp : ∀ k : ℤ, k ∉ ({-1, 0, 1} : Finset ℤ) → gTerm k p w w = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hzero : etaBump ((tauPow k p) 2) = 0 := by
      by_cases hgt : (2 : ℤ) ≤ k
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
        have hle := tauPow_two_le_nat j p
        rw [← hj] at hle
        have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
        exact etaBump_zero_of_le (by linarith)
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hk_eq : k = -(j : ℤ) := by omega
        have hge := tauPow_two_ge_neg_nat j p
        rw [← hk_eq] at hge
        have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
        exact etaBump_zero_of_ge (by linarith)
    simp [gTerm, hzero]
  have hsum : gInnerE3 p w w = gTerm (-1) p w w + gTerm 0 p w w + gTerm 1 p w w := by
    unfold gInnerE3
    rw [tsum_eq_sum hsupp]
    simp [add_assoc]
  have ht0 : gTerm 0 p w w ≤ ‖w‖ ^ 2 := by
    unfold gTerm
    rw [fderiv_tauPow_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    nlinarith [etaBump_le_one ((tauPow 0 p) 2), sq_nonneg ‖w‖]
  have ht1 : gTerm 1 p w w ≤ 30 * ‖w‖ ^ 2 := by
    unfold gTerm
    rw [fderiv_tauPow_one_eq, real_inner_self_eq_norm_sq, fderiv_tauFun_apply, norm_sq_E3,
      norm_sq_E3]
    simp only [mkE3_zero, mkE3_one, mkE3_two]
    have hdu := abs_le.mp (abs_dRoofU_le (p 0) (p 1))
    have hdv := abs_le.mp (abs_dRoofV_le (p 0) (p 1))
    have hlam := lamG_lt_three
    have hlami := lamG_inv_lt_half
    have hlamp := lamG_pos
    have hlamip := lamG_inv_pos
    have hbd : (lamG * w 0) ^ 2 + (lamG⁻¹ * w 1) ^ 2 +
        (w 2 - dRoofU (p 0) (p 1) * w 0 - dRoofV (p 0) (p 1) * w 1) ^ 2 ≤
        30 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      have hsq3 : (w 2 - dRoofU (p 0) (p 1) * w 0 - dRoofV (p 0) (p 1) * w 1) ^ 2 ≤
          3 * (w 2 ^ 2 + (dRoofU (p 0) (p 1) * w 0) ^ 2 + (dRoofV (p 0) (p 1) * w 1) ^ 2) := by
        nlinarith [sq_nonneg (w 2 + dRoofU (p 0) (p 1) * w 0),
          sq_nonneg (w 2 + dRoofV (p 0) (p 1) * w 1),
          sq_nonneg (dRoofU (p 0) (p 1) * w 0 - dRoofV (p 0) (p 1) * w 1)]
      have hlam2 : lamG ^ 2 ≤ 9 := by nlinarith only [hlam, hlamp]
      have hlami2 : (lamG⁻¹) ^ 2 ≤ 1 := by nlinarith only [hlami, hlamip]
      have hdu2 : dRoofU (p 0) (p 1) ^ 2 ≤ 1 := by nlinarith only [hdu.1, hdu.2]
      have hdv2 : dRoofV (p 0) (p 1) ^ 2 ≤ 1 := by nlinarith only [hdv.1, hdv.2]
      have h1 : (lamG * w 0) ^ 2 ≤ 9 * w 0 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hlam2 (sq_nonneg _)
      have h2 : (lamG⁻¹ * w 1) ^ 2 ≤ w 1 ^ 2 := by
        rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right hlami2 (sq_nonneg (w 1))
      have h3 : (dRoofU (p 0) (p 1) * w 0) ^ 2 ≤ w 0 ^ 2 := by
        rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right hdu2 (sq_nonneg (w 0))
      have h4 : (dRoofV (p 0) (p 1) * w 1) ^ 2 ≤ w 1 ^ 2 := by
        rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right hdv2 (sq_nonneg (w 1))
      linarith only [hsq3, h1, h2, h3, h4, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hpos : 0 ≤ (lamG * w 0) ^ 2 + (lamG⁻¹ * w 1) ^ 2 +
        (w 2 - dRoofU (p 0) (p 1) * w 0 - dRoofV (p 0) (p 1) * w 1) ^ 2 := by positivity
    nlinarith only [hbd, hpos, etaBump_le_one ((tauPow 1 p) 2), etaBump_nonneg ((tauPow 1 p) 2)]
  have htm1 : gTerm (-1) p w w ≤ 30 * ‖w‖ ^ 2 := by
    unfold gTerm
    rw [real_inner_self_eq_norm_sq, fderiv_tauPow_neg_one_apply, norm_sq_E3, norm_sq_E3]
    simp only [mkE3_zero, mkE3_one, mkE3_two]
    have hdu := abs_le.mp (abs_dRoofU_le (lamG⁻¹ * p 0) (lamG * p 1))
    have hdv := abs_le.mp (abs_dRoofV_le (lamG⁻¹ * p 0) (lamG * p 1))
    have hlam := lamG_lt_three
    have hlami := lamG_inv_lt_half
    have hlamp := lamG_pos
    have hlamip := lamG_inv_pos
    have hbd : (lamG⁻¹ * w 0) ^ 2 + (lamG * w 1) ^ 2 +
        (w 2 + dRoofU (lamG⁻¹ * p 0) (lamG * p 1) * (lamG⁻¹ * w 0) +
          dRoofV (lamG⁻¹ * p 0) (lamG * p 1) * (lamG * w 1)) ^ 2 ≤
        30 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      set a := dRoofU (lamG⁻¹ * p 0) (lamG * p 1) * (lamG⁻¹ * w 0)
      set b := dRoofV (lamG⁻¹ * p 0) (lamG * p 1) * (lamG * w 1)
      have hsq3 : (w 2 + a + b) ^ 2 ≤ 3 * (w 2 ^ 2 + a ^ 2 + b ^ 2) := by
        nlinarith only [sq_nonneg (w 2 - a), sq_nonneg (w 2 - b), sq_nonneg (a - b)]
      have hlam2 : lamG ^ 2 ≤ 9 := by nlinarith only [hlam, hlamp]
      have hlami2 : (lamG⁻¹) ^ 2 ≤ 1 := by nlinarith only [hlami, hlamip]
      have hdu2 : dRoofU (lamG⁻¹ * p 0) (lamG * p 1) ^ 2 ≤ 1 / 100 := by
        nlinarith only [hdu.1, hdu.2]
      have hdv2 : dRoofV (lamG⁻¹ * p 0) (lamG * p 1) ^ 2 ≤ 1 / 100 := by
        nlinarith only [hdv.1, hdv.2]
      have h1 : (lamG⁻¹ * w 0) ^ 2 ≤ w 0 ^ 2 := by
        rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right hlami2 (sq_nonneg (w 0))
      have h2 : (lamG * w 1) ^ 2 ≤ 9 * w 1 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hlam2 (sq_nonneg (w 1))
      have ha2 : a ^ 2 ≤ w 0 ^ 2 := by
        dsimp only [a]; rw [mul_pow]
        have := mul_le_mul_of_nonneg_right hdu2 (sq_nonneg (lamG⁻¹ * w 0))
        linarith only [this, h1, sq_nonneg (lamG⁻¹ * w 0)]
      have hb2 : b ^ 2 ≤ w 1 ^ 2 := by
        dsimp only [b]; rw [mul_pow]
        have := mul_le_mul_of_nonneg_right hdv2 (sq_nonneg (lamG * w 1))
        linarith only [this, h2, sq_nonneg (lamG * w 1)]
      linarith only [hsq3, h1, h2, ha2, hb2, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hpos : 0 ≤ (lamG⁻¹ * w 0) ^ 2 + (lamG * w 1) ^ 2 +
        (w 2 + dRoofU (lamG⁻¹ * p 0) (lamG * p 1) * (lamG⁻¹ * w 0) +
          dRoofV (lamG⁻¹ * p 0) (lamG * p 1) * (lamG * w 1)) ^ 2 := by positivity
    nlinarith only [hbd, hpos, etaBump_le_one ((tauPow (-1) p) 2),
      etaBump_nonneg ((tauPow (-1) p) 2)]
  linarith only [hsum, ht0, ht1, htm1, sq_nonneg ‖w‖]

/-- Stable and unstable linear projections on `E3` at `p`. -/
noncomputable def psLin (p : E3) : E3 →ₗ[ℝ] E3 where
  toFun w := (w 1) • eS p
  map_add' a b := by simp [add_smul]
  map_smul' c a := by simp [mul_smul]

noncomputable def puLin (p : E3) : E3 →ₗ[ℝ] E3 where
  toFun w := (w 0) • eU p
  map_add' a b := by simp [add_smul]
  map_smul' c a := by simp [mul_smul]

lemma fderiv_tauPow_coord0 (k : ℤ) (p w : E3) :
    (fderiv ℝ (tauPow k : E3 → E3) p w) 0 = lamG ^ k * w 0 := by
  have hfun : (fun q : E3 => (tauPow k q) 0) = fun q : E3 => lamG ^ k * q 0 := by
    funext q; exact tauPow_zero_coord k q
  have h1 : HasFDerivAt (fun q : E3 => (tauPow k q) 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ (tauPow k : E3 → E3) p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p
      ((contDiff_tauPow k).differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun q : E3 => lamG ^ k * q 0)
      (lamG ^ k • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (lamG ^ k)
  rw [hfun] at h1
  have heq := h1.unique h2
  have := congr_arg (fun L : E3 →L[ℝ] ℝ => L w) heq
  simpa using this

lemma fderiv_tauPow_coord1 (k : ℤ) (p w : E3) :
    (fderiv ℝ (tauPow k : E3 → E3) p w) 1 = lamG ^ (-k) * w 1 := by
  have hfun : (fun q : E3 => (tauPow k q) 1) = fun q : E3 => lamG ^ (-k) * q 1 := by
    funext q; exact tauPow_one_coord k q
  have h1 : HasFDerivAt (fun q : E3 => (tauPow k q) 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ (tauPow k : E3 → E3) p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p
      ((contDiff_tauPow k).differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun q : E3 => lamG ^ (-k) * q 1)
      (lamG ^ (-k) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul (lamG ^ (-k))
  rw [hfun] at h1
  have heq := h1.unique h2
  have := congr_arg (fun L : E3 →L[ℝ] ℝ => L w) heq
  simpa using this

lemma psLin_deckAct_equiv (m n k : ℤ) (p w : E3) :
    psLin (deckAct m n k p) (fderiv ℝ (deckAct m n k) p w) =
      fderiv ℝ (deckAct m n k) p (psLin p w) := by
  rw [fderiv_deckAct]
  simp only [psLin, LinearMap.coe_mk, AddHom.coe_mk, fderiv_tauPow_coord1, map_smul,
    fderiv_tauPow_eS, deckAct, eS_transFun, smul_smul, mul_comm]

lemma puLin_deckAct_equiv (m n k : ℤ) (p w : E3) :
    puLin (deckAct m n k p) (fderiv ℝ (deckAct m n k) p w) =
      fderiv ℝ (deckAct m n k) p (puLin p w) := by
  rw [fderiv_deckAct]
  simp only [puLin, LinearMap.coe_mk, AddHom.coe_mk, fderiv_tauPow_coord0, map_smul,
    fderiv_tauPow_eU, deckAct, eU_transFun, smul_smul, mul_comm]

lemma mr_Es_contract (t : ℝ) (ht : 0 ≤ t) (x : Mr) (c : ℝ) :
    OMA.S_mo_278325.gNorm mrMetric (mrFlow t x)
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • (eS (rep x) : TangentSpace (𝓡 3) x))) ≤
    200 * Real.exp (-(Real.log lamG / 2) * t) *
      OMA.S_mo_278325.gNorm mrMetric x (c • (eS (rep x) : TangentSpace (𝓡 3) x)) := by
  have hrel : deckRel (flowShift t (rep x)) (rep (mrFlow t x)) :=
    Quotient.exact (show proj (flowShift t (rep x)) = proj (rep (mrFlow t x)) by
      rw [proj_rep, ← mrFlow_proj, proj_rep])
  rcases hrel with ⟨m, n, k, hrep⟩
  obtain ⟨q₀, hq₀p, _, _, hq₀a, hq₀b⟩ := exists_fund_rep (rep x)
  obtain ⟨m₀, n₀, k₀, hq₀⟩ := Quotient.exact hq₀p.symm
  obtain ⟨q₁, hq₁p, _, _, hq₁a, hq₁b⟩ := exists_fund_rep (flowShift t (rep x))
  obtain ⟨m₁, n₁, k₁, hq₁⟩ := Quotient.exact hq₁p.symm
  have hg0 : gInnerE3 (rep x) (c • eS (rep x)) (c • eS (rep x)) =
      gInnerE3 q₀ ((c * lamG ^ (-k₀)) • eS q₀) ((c * lamG ^ (-k₀)) • eS q₀) := by
    rw [← gInnerE3_deckAct_inv m₀ n₀ k₀ (rep x), ← hq₀, fderiv_deckAct, map_smul,
      fderiv_tauPow_eS, smul_smul, hq₀, deckAct, eS_transFun]
  have hg1 : gInnerE3 (rep (mrFlow t x))
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • eS (rep x)) : E3)
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • eS (rep x)) : E3) =
      gInnerE3 q₁ ((c * lamG ^ (-k₁)) • eS q₁) ((c * lamG ^ (-k₁)) • eS q₁) := by
    rw [mfderiv_mrFlow_apply t x hrep, hrep, gInnerE3_deckAct_inv,
      ← gInnerE3_deckAct_inv m₁ n₁ k₁ (flowShift t (rep x)), ← hq₁, fderiv_deckAct, map_smul,
      ← eS_flowShift t (rep x), fderiv_tauPow_eS, smul_smul, hq₁, deckAct, eS_transFun]
  have hq1_2 : q₁ 2 = (tauPow (k₁ - k₀) q₀) 2 + t := by
    have hb : q₁ 2 = (tauPow k₁ (flowShift t (rep x))) 2 := by rw [hq₁]; simp [deckAct, transFun]
    rw [hb, tauPow_flowShift]
    conv_lhs => rw [show k₁ = (k₁ - k₀) + k₀ by ring, tauPow_add_apply]
    have hc : tauPow (k₁ - k₀) (transFun m₀ n₀ (tauPow k₀ (rep x))) =
        transFun _ _ (tauPow (k₁ - k₀) (tauPow k₀ (rep x))) := tauPow_transFun _ _ _ _
    have hd : (tauPow (k₁ - k₀) q₀) 2 = (tauPow (k₁ - k₀) (tauPow k₀ (rep x))) 2 := by
      rw [hq₀, deckAct, hc]; simp [transFun]
    rw [hd]; simp [flowShift]
  have hkdiff : t / 2 - 2 ≤ ((k₁ - k₀ : ℤ) : ℝ) := by
    by_cases hnn : 0 ≤ k₁ - k₀
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hnn
      have hge := tauPow_two_ge_nat j q₀
      rw [← hj] at hge
      have hcast : ((k₁ - k₀ : ℤ) : ℝ) = (j : ℝ) := by exact_mod_cast hj
      linarith
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(k₁ - k₀) by omega)
      have hkj : k₁ - k₀ = -(j : ℤ) := by omega
      have hge := tauPow_two_ge_neg_nat j q₀
      rw [← hkj] at hge
      have hjR : (j : ℝ) ≤ 103 / 100 := by linarith
      have ht_le : t ≤ 103 / 100 := by
        have : (0 : ℝ) ≤ (j : ℝ) := by positivity
        linarith
      have hcast : ((k₁ - k₀ : ℤ) : ℝ) = -(j : ℝ) := by rw [hkj]; push_cast; rfl
      linarith
  have hlow : |c * lamG ^ (-k₀)| ≤ Real.sqrt (gInnerE3 q₀ ((c * lamG ^ (-k₀)) • eS q₀)
      ((c * lamG ^ (-k₀)) • eS q₀)) := by
    have h1 := norm_sq_le_gInnerE3 hq₀a hq₀b ((c * lamG ^ (-k₀)) • eS q₀)
    have h2 : 1 ≤ ‖eS q₀‖ ^ 2 := by rw [norm_sq_E3]; simp [eS]; positivity
    have h3 : (c * lamG ^ (-k₀)) ^ 2 ≤ ‖(c * lamG ^ (-k₀)) • eS q₀‖ ^ 2 := by
      calc (c * lamG ^ (-k₀)) ^ 2 = (c * lamG ^ (-k₀)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (c * lamG ^ (-k₀)) ^ 2 * ‖eS q₀‖ ^ 2 := by gcongr
        _ = ‖(c * lamG ^ (-k₀)) • eS q₀‖ ^ 2 := by
            conv_rhs => rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_trans h3 h1)
  have hhigh : Real.sqrt (gInnerE3 q₁ ((c * lamG ^ (-k₁)) • eS q₁)
      ((c * lamG ^ (-k₁)) • eS q₁)) ≤ 20 * |c * lamG ^ (-k₁)| := by
    have h1 := gInnerE3_le_hundred_norm_sq hq₁a hq₁b ((c * lamG ^ (-k₁)) • eS q₁)
    have h2 : ‖eS q₁‖ ^ 2 ≤ 4 := by
      rw [norm_sq_E3]; simp only [eS, mkE3_zero, mkE3_one, mkE3_two]
      have := abs_le.mp (abs_alphaS_le (q₁ 0) (q₁ 1))
      nlinarith only [this.1, this.2]
    have h3 : 100 * ‖(c * lamG ^ (-k₁)) • eS q₁‖ ^ 2 ≤ (20 * |c * lamG ^ (-k₁)|) ^ 2 := by
      calc 100 * ‖(c * lamG ^ (-k₁)) • eS q₁‖ ^ 2
          = 100 * ((c * lamG ^ (-k₁)) ^ 2 * ‖eS q₁‖ ^ 2) := by
              conv_lhs => rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        _ ≤ 100 * ((c * lamG ^ (-k₁)) ^ 2 * 4) := by gcongr
        _ = (20 * |c * lamG ^ (-k₁)|) ^ 2 := by
            conv_rhs => rw [mul_pow, sq_abs]
            ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_trans h1 h3⟩
  have hpow : lamG ^ (-(k₁ - k₀)) ≤ 9 * Real.exp (-(Real.log lamG / 2) * t) := by
    have h1 : lamG ^ (-(k₁ - k₀)) = Real.exp (((-(k₁ - k₀) : ℤ) : ℝ) * Real.log lamG) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos lamG_pos]; ring_nf
    rw [h1]
    have hlog : 0 < Real.log lamG := Real.log_pos (by linarith [lamG_gt_two])
    have hexp : (((-(k₁ - k₀) : ℤ) : ℝ)) * Real.log lamG ≤
        2 * Real.log lamG + (-(Real.log lamG / 2) * t) := by
      have : (((-(k₁ - k₀) : ℤ) : ℝ)) ≤ 2 - t / 2 := by
        have : (((-(k₁ - k₀) : ℤ) : ℝ)) = -((k₁ - k₀ : ℤ) : ℝ) := by push_cast; ring
        linarith
      nlinarith only [this, hlog]
    calc Real.exp (((-(k₁ - k₀) : ℤ) : ℝ) * Real.log lamG)
        ≤ Real.exp (2 * Real.log lamG + (-(Real.log lamG / 2) * t)) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (2 * Real.log lamG) * Real.exp (-(Real.log lamG / 2) * t) := Real.exp_add _ _
      _ = lamG ^ 2 * Real.exp (-(Real.log lamG / 2) * t) := by
          rw [show 2 * Real.log lamG = Real.log (lamG ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (pow_pos lamG_pos 2)]
      _ ≤ 9 * Real.exp (-(Real.log lamG / 2) * t) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [lamG_pos, lamG_lt_three])
            (Real.exp_nonneg _)
  change Real.sqrt (gInnerE3 (rep (mrFlow t x))
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • eS (rep x)) : E3)
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • eS (rep x)) : E3)) ≤
    200 * Real.exp (-(Real.log lamG / 2) * t) *
      Real.sqrt (gInnerE3 (rep x) (c • eS (rep x)) (c • eS (rep x)))
  rw [hg0, hg1]
  have hratio : |c * lamG ^ (-k₁)| = lamG ^ (-(k₁ - k₀)) * |c * lamG ^ (-k₀)| := by
    rw [abs_mul, abs_mul, abs_of_pos (zpow_pos lamG_pos _), abs_of_pos (zpow_pos lamG_pos _),
      show -k₁ = -(k₁ - k₀) + (-k₀) by ring, zpow_add₀ lamG_ne_zero]
    ring
  calc Real.sqrt (gInnerE3 q₁ ((c * lamG ^ (-k₁)) • eS q₁) ((c * lamG ^ (-k₁)) • eS q₁))
      ≤ 20 * |c * lamG ^ (-k₁)| := hhigh
    _ = 20 * lamG ^ (-(k₁ - k₀)) * |c * lamG ^ (-k₀)| := by rw [hratio]; ring
    _ ≤ 20 * (9 * Real.exp (-(Real.log lamG / 2) * t)) * |c * lamG ^ (-k₀)| := by gcongr
    _ ≤ 200 * Real.exp (-(Real.log lamG / 2) * t) * |c * lamG ^ (-k₀)| := by
        nlinarith only [Real.exp_nonneg (-(Real.log lamG / 2) * t), abs_nonneg (c * lamG ^ (-k₀))]
    _ ≤ 200 * Real.exp (-(Real.log lamG / 2) * t) *
        Real.sqrt (gInnerE3 q₀ ((c * lamG ^ (-k₀)) • eS q₀) ((c * lamG ^ (-k₀)) • eS q₀)) := by
        gcongr

lemma mr_Eu_contract (t : ℝ) (ht : 0 ≤ t) (x : Mr) (c : ℝ) :
    OMA.S_mo_278325.gNorm mrMetric (mrFlow (-t) x)
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow (-t)) x (c • (eU (rep x) : TangentSpace (𝓡 3) x))) ≤
    200 * Real.exp (-(Real.log lamG / 2) * t) *
      OMA.S_mo_278325.gNorm mrMetric x (c • (eU (rep x) : TangentSpace (𝓡 3) x)) := by
  have hrel : deckRel (flowShift (-t) (rep x)) (rep (mrFlow (-t) x)) :=
    Quotient.exact (show proj (flowShift (-t) (rep x)) = proj (rep (mrFlow (-t) x)) by
      rw [proj_rep, ← mrFlow_proj, proj_rep])
  rcases hrel with ⟨m, n, k, hrep⟩
  obtain ⟨q₀, hq₀p, _, _, hq₀a, hq₀b⟩ := exists_fund_rep (rep x)
  obtain ⟨m₀, n₀, k₀, hq₀⟩ := Quotient.exact hq₀p.symm
  obtain ⟨q₁, hq₁p, _, _, hq₁a, hq₁b⟩ := exists_fund_rep (flowShift (-t) (rep x))
  obtain ⟨m₁, n₁, k₁, hq₁⟩ := Quotient.exact hq₁p.symm
  have hg0 : gInnerE3 (rep x) (c • eU (rep x)) (c • eU (rep x)) =
      gInnerE3 q₀ ((c * lamG ^ k₀) • eU q₀) ((c * lamG ^ k₀) • eU q₀) := by
    rw [← gInnerE3_deckAct_inv m₀ n₀ k₀ (rep x), ← hq₀, fderiv_deckAct, map_smul,
      fderiv_tauPow_eU, smul_smul, hq₀, deckAct, eU_transFun]
  have hg1 : gInnerE3 (rep (mrFlow (-t) x))
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow (-t)) x (c • eU (rep x)) : E3)
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow (-t)) x (c • eU (rep x)) : E3) =
      gInnerE3 q₁ ((c * lamG ^ k₁) • eU q₁) ((c * lamG ^ k₁) • eU q₁) := by
    rw [mfderiv_mrFlow_apply (-t) x hrep, hrep, gInnerE3_deckAct_inv,
      ← gInnerE3_deckAct_inv m₁ n₁ k₁ (flowShift (-t) (rep x)), ← hq₁, fderiv_deckAct, map_smul,
      ← eU_flowShift (-t) (rep x), fderiv_tauPow_eU, smul_smul, hq₁, deckAct, eU_transFun]
  have hq1_2 : q₁ 2 = (tauPow (k₁ - k₀) q₀) 2 - t := by
    have hb : q₁ 2 = (tauPow k₁ (flowShift (-t) (rep x))) 2 := by rw [hq₁]; simp [deckAct, transFun]
    rw [hb, tauPow_flowShift]
    conv_lhs => rw [show k₁ = (k₁ - k₀) + k₀ by ring, tauPow_add_apply]
    have hc : tauPow (k₁ - k₀) (transFun m₀ n₀ (tauPow k₀ (rep x))) =
        transFun _ _ (tauPow (k₁ - k₀) (tauPow k₀ (rep x))) := tauPow_transFun _ _ _ _
    have hd : (tauPow (k₁ - k₀) q₀) 2 = (tauPow (k₁ - k₀) (tauPow k₀ (rep x))) 2 := by
      rw [hq₀, deckAct, hc]; simp [transFun]
    rw [hd]; simp [flowShift]; ring
  have hkdiff : t / 2 - 2 ≤ ((k₀ - k₁ : ℤ) : ℝ) := by
    by_cases hnn : 0 ≤ k₀ - k₁
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hnn
      have hkj : k₁ - k₀ = -(j : ℤ) := by omega
      have hle := tauPow_two_le_neg_nat j q₀
      rw [← hkj] at hle
      have hcast : ((k₀ - k₁ : ℤ) : ℝ) = (j : ℝ) := by exact_mod_cast hj
      linarith
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k₁ - k₀ by omega)
      have hle := tauPow_two_le_nat j q₀
      rw [← hj] at hle
      have hjR : (j : ℝ) ≤ 103 / 100 := by linarith
      have ht_le : t ≤ 103 / 100 := by
        have : (0 : ℝ) ≤ (j : ℝ) := by positivity
        linarith
      have hcast : ((k₀ - k₁ : ℤ) : ℝ) = -(j : ℝ) := by
        have : k₀ - k₁ = -(j : ℤ) := by omega
        rw [this]; push_cast; rfl
      linarith
  have hlow : |c * lamG ^ k₀| ≤ Real.sqrt (gInnerE3 q₀ ((c * lamG ^ k₀) • eU q₀)
      ((c * lamG ^ k₀) • eU q₀)) := by
    have h1 := norm_sq_le_gInnerE3 hq₀a hq₀b ((c * lamG ^ k₀) • eU q₀)
    have h2 : 1 ≤ ‖eU q₀‖ ^ 2 := by rw [norm_sq_E3]; simp [eU]; positivity
    have h3 : (c * lamG ^ k₀) ^ 2 ≤ ‖(c * lamG ^ k₀) • eU q₀‖ ^ 2 := by
      calc (c * lamG ^ k₀) ^ 2 = (c * lamG ^ k₀) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (c * lamG ^ k₀) ^ 2 * ‖eU q₀‖ ^ 2 := by gcongr
        _ = ‖(c * lamG ^ k₀) • eU q₀‖ ^ 2 := by
            conv_rhs => rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_trans h3 h1)
  have hhigh : Real.sqrt (gInnerE3 q₁ ((c * lamG ^ k₁) • eU q₁)
      ((c * lamG ^ k₁) • eU q₁)) ≤ 20 * |c * lamG ^ k₁| := by
    have h1 := gInnerE3_le_hundred_norm_sq hq₁a hq₁b ((c * lamG ^ k₁) • eU q₁)
    have h2 : ‖eU q₁‖ ^ 2 ≤ 4 := by
      rw [norm_sq_E3]; simp only [eU, mkE3_zero, mkE3_one, mkE3_two]
      have := abs_le.mp (abs_alphaU_le (q₁ 0) (q₁ 1))
      nlinarith only [this.1, this.2]
    have h3 : 100 * ‖(c * lamG ^ k₁) • eU q₁‖ ^ 2 ≤ (20 * |c * lamG ^ k₁|) ^ 2 := by
      calc 100 * ‖(c * lamG ^ k₁) • eU q₁‖ ^ 2
          = 100 * ((c * lamG ^ k₁) ^ 2 * ‖eU q₁‖ ^ 2) := by
              conv_lhs => rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        _ ≤ 100 * ((c * lamG ^ k₁) ^ 2 * 4) := by gcongr
        _ = (20 * |c * lamG ^ k₁|) ^ 2 := by
            conv_rhs => rw [mul_pow, sq_abs]
            ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_trans h1 h3⟩
  have hpow : lamG ^ (k₁ - k₀) ≤ 9 * Real.exp (-(Real.log lamG / 2) * t) := by
    have h1 : lamG ^ (k₁ - k₀) = Real.exp (((k₁ - k₀ : ℤ) : ℝ) * Real.log lamG) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos lamG_pos]; ring_nf
    rw [h1]
    have hlog : 0 < Real.log lamG := Real.log_pos (by linarith [lamG_gt_two])
    have hexp : ((k₁ - k₀ : ℤ) : ℝ) * Real.log lamG ≤
        2 * Real.log lamG + (-(Real.log lamG / 2) * t) := by
      have : ((k₁ - k₀ : ℤ) : ℝ) ≤ 2 - t / 2 := by
        have : ((k₁ - k₀ : ℤ) : ℝ) = -((k₀ - k₁ : ℤ) : ℝ) := by push_cast; ring
        linarith
      nlinarith only [this, hlog]
    calc Real.exp (((k₁ - k₀ : ℤ) : ℝ) * Real.log lamG)
        ≤ Real.exp (2 * Real.log lamG + (-(Real.log lamG / 2) * t)) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (2 * Real.log lamG) * Real.exp (-(Real.log lamG / 2) * t) := Real.exp_add _ _
      _ = lamG ^ 2 * Real.exp (-(Real.log lamG / 2) * t) := by
          rw [show 2 * Real.log lamG = Real.log (lamG ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (pow_pos lamG_pos 2)]
      _ ≤ 9 * Real.exp (-(Real.log lamG / 2) * t) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [lamG_pos, lamG_lt_three])
            (Real.exp_nonneg _)
  change Real.sqrt (gInnerE3 (rep (mrFlow (-t) x))
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow (-t)) x (c • eU (rep x)) : E3)
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow (-t)) x (c • eU (rep x)) : E3)) ≤
    200 * Real.exp (-(Real.log lamG / 2) * t) *
      Real.sqrt (gInnerE3 (rep x) (c • eU (rep x)) (c • eU (rep x)))
  rw [hg0, hg1]
  have hratio : |c * lamG ^ k₁| = lamG ^ (k₁ - k₀) * |c * lamG ^ k₀| := by
    rw [abs_mul, abs_mul, abs_of_pos (zpow_pos lamG_pos _), abs_of_pos (zpow_pos lamG_pos _),
      show k₁ = (k₁ - k₀) + k₀ by ring, zpow_add₀ lamG_ne_zero]
    ring
  calc Real.sqrt (gInnerE3 q₁ ((c * lamG ^ k₁) • eU q₁) ((c * lamG ^ k₁) • eU q₁))
      ≤ 20 * |c * lamG ^ k₁| := hhigh
    _ = 20 * lamG ^ (k₁ - k₀) * |c * lamG ^ k₀| := by rw [hratio]; ring
    _ ≤ 20 * (9 * Real.exp (-(Real.log lamG / 2) * t)) * |c * lamG ^ k₀| := by gcongr
    _ ≤ 200 * Real.exp (-(Real.log lamG / 2) * t) * |c * lamG ^ k₀| := by
        nlinarith only [Real.exp_nonneg (-(Real.log lamG / 2) * t), abs_nonneg (c * lamG ^ k₀)]
    _ ≤ 200 * Real.exp (-(Real.log lamG / 2) * t) *
        Real.sqrt (gInnerE3 q₀ ((c * lamG ^ k₀) • eU q₀) ((c * lamG ^ k₀) • eU q₀)) := by
        gcongr

lemma isAnosovFlow_mrFlow : OMA.S_mo_278325.IsAnosovFlow mrMetric mrFlow := by
  refine ⟨isSmoothFlow_mrFlow, fun x => ?_, ?_⟩
  · intro h0
    have hfv : (0 : E3) = mkE3 0 0 1 := by
      have h := flowVec_mrFlow x
      rw [h0] at h
      exact h
    have : (0 : ℝ) = 1 := by
      simpa using congr_arg (fun a : E3 => a 2) hfv
    norm_num at this
  let Es : ∀ x : Mr, Submodule ℝ (TangentSpace (𝓡 3) x) :=
    fun x => Submodule.span ℝ {(eS (rep x) : TangentSpace (𝓡 3) x)}
  let Eu : ∀ x : Mr, Submodule ℝ (TangentSpace (𝓡 3) x) :=
    fun x => Submodule.span ℝ {(eU (rep x) : TangentSpace (𝓡 3) x)}
  let Ps : ∀ x : Mr, TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x :=
    fun x => psLin (rep x)
  let Pu : ∀ x : Mr, TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x :=
    fun x => puLin (rep x)
  refine ⟨Es, Eu, Ps, Pu, 200, Real.log lamG / 2, by norm_num,
    by exact div_pos (Real.log_pos (by linarith [lamG_gt_two])) (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nontriviality of `Es x` and `Eu x`
    intro x
    constructor
    · intro hbot
      have hmem : (eS (rep x) : TangentSpace (𝓡 3) x) ∈ Es x :=
        Submodule.subset_span (Set.mem_singleton _)
      rw [hbot] at hmem
      have h0 : eS (rep x) = 0 := (Submodule.mem_bot ℝ).mp hmem
      have : (1 : ℝ) = 0 := by simpa [eS] using congr_arg (fun a : E3 => a 1) h0
      norm_num at this
    · intro hbot
      have hmem : (eU (rep x) : TangentSpace (𝓡 3) x) ∈ Eu x :=
        Submodule.subset_span (Set.mem_singleton _)
      rw [hbot] at hmem
      have h0 : eU (rep x) = 0 := (Submodule.mem_bot ℝ).mp hmem
      have : (1 : ℝ) = 0 := by simpa [eU] using congr_arg (fun a : E3 => a 0) h0
      norm_num at this
  · -- `Ps x v ∈ Es x ∧ Pu x v ∈ Eu x`
    intro x v
    exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
           Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
  · -- Unique decomposition `v = Ps x v + Pu x v + c • flowVec`
    intro x v
    let p := rep x
    let vE : E3 := v
    let fv : E3 := OMA.S_mo_278325.flowVec 3 mrFlow x
    refine ⟨vE 2 - vE 1 * alphaS (p 0) (p 1) - vE 0 * alphaU (p 0) (p 1), ?_, ?_⟩
    · change vE = psLin p vE + puLin p vE +
        (vE 2 - vE 1 * alphaS (p 0) (p 1) - vE 0 * alphaU (p 0) (p 1)) • fv
      have hfv : fv = mkE3 0 0 1 := flowVec_mrFlow x
      rw [hfv]
      ext i; fin_cases i
      · simp [psLin, puLin, eS, eU]
      · simp [psLin, puLin, eS, eU]
      · simp [psLin, puLin, eS, eU]
    · intro c hc
      have hc' : vE = psLin p vE + puLin p vE + c • mkE3 0 0 1 := by
        rw [← flowVec_mrFlow x]; exact hc
      have h2 := congr_arg (fun a : E3 => a 2) hc'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, psLin, puLin,
        LinearMap.coe_mk, AddHom.coe_mk, eS, eU, mkE3_two, mul_one] at h2
      linarith
  · -- On `Es x`: `Ps x v = v ∧ Pu x v = 0`
    intro x v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    constructor
    · change psLin (rep x) (c • eS (rep x)) = c • eS (rep x)
      simp [psLin, eS]
    · change puLin (rep x) (c • eS (rep x)) = 0
      simp [puLin, eS]
  · -- On `Eu x`: `Pu x v = v ∧ Ps x v = 0`
    intro x v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    constructor
    · change puLin (rep x) (c • eU (rep x)) = c • eU (rep x)
      simp [puLin, eU]
    · change psLin (rep x) (c • eU (rep x)) = 0
      simp [psLin, eU]
  · -- On `flowVec`: `Ps = 0 ∧ Pu = 0`
    intro x
    constructor
    · change psLin (rep x) (OMA.S_mo_278325.flowVec 3 mrFlow x : E3) = 0
      rw [flowVec_mrFlow]; simp [psLin]
    · change puLin (rep x) (OMA.S_mo_278325.flowVec 3 mrFlow x : E3) = 0
      rw [flowVec_mrFlow]; simp [puLin]
  · -- Continuity of `Ps, Pu` in every chart
    intro x₀ v
    constructor
    · have heq : ∀ y ∈ (chartAt E3 x₀).target,
          (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 x₀) ((chartAt E3 x₀).symm y)
            (Ps ((chartAt E3 x₀).symm y)
              (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 x₀).symm y v)) : E3) = psLin y v := by
        intro y hy
        have hy' : y ∈ Metric.ball (rep x₀) (1 / 8) := hy
        have hrel : deckRel y (rep (proj y)) := Quotient.exact (proj_rep (proj y)).symm
        rcases hrel with ⟨m, n, k, hrep⟩
        let invG := (catZEquiv ^ (-k)) (-m, -n)
        have hrep' : y = deckAct invG.1 invG.2 (-k) (rep (proj y)) := by
          rw [hrep]; exact (deckAct_inv m n k y).symm
        have h1 := mfderiv_localChart_symm_apply (p₀ := rep x₀) hrep v
        have h2 := mfderiv_localChart_apply hy' hrep'
          (psLin (rep (proj y)) (fderiv ℝ (deckAct m n k) y v))
        change (mfderiv (𝓡 3) (𝓡 3) (localChart (rep x₀)) (proj y)
          (psLin (rep (proj y))
            (mfderiv (𝓡 3) (𝓡 3) (localChart (rep x₀)).symm y v : E3)) : E3) = psLin y v
        rw [h1, h2, hrep, psLin_deckAct_equiv, fderiv_deckAct, fderiv_deckAct]
        have hcomp := fderiv_tauPow_comp (-k) k y
        have hsum : (-k) + k = 0 := by ring
        rw [hsum, fderiv_tauPow_zero] at hcomp
        have hcomp' := congr_arg (fun L : E3 →L[ℝ] E3 => L (psLin y v)) hcomp
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp'
        rw [deckAct, fderiv_tauPow_transFun]
        exact hcomp'
      have hcont : Continuous (fun y : E3 => psLin y v) := by
        have hpi : Continuous (fun y : E3 => ![0, v 1, v 1 * alphaS (y 0) (y 1)]) := by
          refine continuous_pi fun i => ?_; fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const.mul continuous_alphaS_E3
        have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.continuous.comp hpi
        convert h using 1
        funext y; ext i; fin_cases i <;> simp [psLin, eS, mkE3]
      exact hcont.continuousOn.congr heq
    · have heq : ∀ y ∈ (chartAt E3 x₀).target,
          (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 x₀) ((chartAt E3 x₀).symm y)
            (Pu ((chartAt E3 x₀).symm y)
              (mfderiv (𝓡 3) (𝓡 3) (chartAt E3 x₀).symm y v)) : E3) = puLin y v := by
        intro y hy
        have hy' : y ∈ Metric.ball (rep x₀) (1 / 8) := hy
        have hrel : deckRel y (rep (proj y)) := Quotient.exact (proj_rep (proj y)).symm
        rcases hrel with ⟨m, n, k, hrep⟩
        let invG := (catZEquiv ^ (-k)) (-m, -n)
        have hrep' : y = deckAct invG.1 invG.2 (-k) (rep (proj y)) := by
          rw [hrep]; exact (deckAct_inv m n k y).symm
        have h1 := mfderiv_localChart_symm_apply (p₀ := rep x₀) hrep v
        have h2 := mfderiv_localChart_apply hy' hrep'
          (puLin (rep (proj y)) (fderiv ℝ (deckAct m n k) y v))
        change (mfderiv (𝓡 3) (𝓡 3) (localChart (rep x₀)) (proj y)
          (puLin (rep (proj y))
            (mfderiv (𝓡 3) (𝓡 3) (localChart (rep x₀)).symm y v : E3)) : E3) = puLin y v
        rw [h1, h2, hrep, puLin_deckAct_equiv, fderiv_deckAct, fderiv_deckAct]
        have hcomp := fderiv_tauPow_comp (-k) k y
        have hsum : (-k) + k = 0 := by ring
        rw [hsum, fderiv_tauPow_zero] at hcomp
        have hcomp' := congr_arg (fun L : E3 →L[ℝ] E3 => L (puLin y v)) hcomp
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp'
        rw [deckAct, fderiv_tauPow_transFun]
        exact hcomp'
      have hcont : Continuous (fun y : E3 => puLin y v) := by
        have hpi : Continuous (fun y : E3 => ![v 0, 0, v 0 * alphaU (y 0) (y 1)]) := by
          refine continuous_pi fun i => ?_; fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const.mul continuous_alphaU_E3
        have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.continuous.comp hpi
        convert h using 1
        funext y; ext i; fin_cases i <;> simp [puLin, eU, mkE3]
      exact hcont.continuousOn.congr heq
  · -- `df^t`-invariance of `Es`
    intro t x v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have hrel : deckRel (flowShift t (rep x)) (rep (mrFlow t x)) :=
      Quotient.exact (show proj (flowShift t (rep x)) = proj (rep (mrFlow t x)) by
        rw [proj_rep, ← mrFlow_proj, proj_rep])
    rcases hrel with ⟨m, n, k, hrep⟩
    refine Submodule.mem_span_singleton.mpr ⟨c * lamG ^ (-k), ?_⟩
    change ((c * lamG ^ (-k)) • eS (rep (mrFlow t x))) =
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • eS (rep x)) : E3)
    rw [mfderiv_mrFlow_apply t x hrep, fderiv_deckAct, map_smul, ← eS_flowShift t (rep x),
      fderiv_tauPow_eS, smul_smul, hrep, deckAct, eS_transFun]
  · -- `df^t`-invariance of `Eu`
    intro t x v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have hrel : deckRel (flowShift t (rep x)) (rep (mrFlow t x)) :=
      Quotient.exact (show proj (flowShift t (rep x)) = proj (rep (mrFlow t x)) by
        rw [proj_rep, ← mrFlow_proj, proj_rep])
    rcases hrel with ⟨m, n, k, hrep⟩
    refine Submodule.mem_span_singleton.mpr ⟨c * lamG ^ k, ?_⟩
    change ((c * lamG ^ k) • eU (rep (mrFlow t x))) =
      (mfderiv (𝓡 3) (𝓡 3) (mrFlow t) x (c • eU (rep x)) : E3)
    rw [mfderiv_mrFlow_apply t x hrep, fderiv_deckAct, map_smul, ← eU_flowShift t (rep x),
      fderiv_tauPow_eU, smul_smul, hrep, deckAct, eU_transFun]
  · -- Uniform exponential contraction on `Es` for `t ≥ 0`
    intro t ht x v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    exact mr_Es_contract t ht x c
  · -- Uniform exponential contraction on `Eu` for `f (-t)`, `t ≥ 0`
    intro t ht x v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    exact mr_Eu_contract t ht x c

/-! ### Stage 3: Topological Mixing of `mrFlow` -/

lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hle : ∀ x y : ℝ, x ≤ y → |Real.cos y - Real.cos x| ≤ y - x := by
    intro x y hxy
    have hftc : ∫ t in x..y, (-Real.sin t) = Real.cos y - Real.cos x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Real.hasDerivAt_cos t)
        (Real.continuous_sin.neg.intervalIntegrable x y)
    rw [← hftc]
    calc |∫ t in x..y, (-Real.sin t)|
        ≤ ∫ t in x..y, |-Real.sin t| :=
          intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ _t in x..y, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hxy
            (Real.continuous_sin.neg.abs.intervalIntegrable x y)
            (continuous_const.intervalIntegrable x y) fun t _ => ?_
          rw [abs_neg]; exact Real.abs_sin_le_one t
      _ = y - x := by simp
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hab)]
    simpa using hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle b a hba

lemma roof_lipschitz (u₁ v₁ u₂ v₂ : ℝ) :
    |roof u₁ v₁ - roof u₂ v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  unfold roof coordA
  have hden : 3 < phiG ^ 2 + 1 := by nlinarith [phiG_gt_one, phiG_sq]
  have hden_pos : 0 < phiG ^ 2 + 1 := by linarith
  have hsqrt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  set A₁ : ℝ := 2 * Real.pi * ((u₁ * phiG + v₁) / (phiG ^ 2 + 1))
  set A₂ : ℝ := 2 * Real.pi * ((u₂ * phiG + v₂) / (phiG ^ 2 + 1))
  have hdiff : (1 + Real.sqrt 2 / 100 * (1 - Real.cos A₁)) -
      (1 + Real.sqrt 2 / 100 * (1 - Real.cos A₂)) =
      Real.sqrt 2 / 100 * (Real.cos A₂ - Real.cos A₁) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hcos : |Real.cos A₂ - Real.cos A₁| ≤ |A₂ - A₁| := abs_cos_sub_cos_le A₂ A₁
  have harg : |A₂ - A₁| ≤ 8 * (2 * |u₁ - u₂| + |v₁ - v₂|) := by
    have heq : A₂ - A₁ = (2 * Real.pi / (phiG ^ 2 + 1)) * ((u₂ - u₁) * phiG + (v₂ - v₁)) := by
      dsimp only [A₁, A₂]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have hcoeff : 2 * Real.pi / (phiG ^ 2 + 1) ≤ 8 := by
      rw [div_le_iff₀ hden_pos]; linarith [Real.pi_pos]
    have hphi_pos : 0 < phiG := by linarith [phiG_gt_one]
    have htri : |(u₂ - u₁) * phiG + (v₂ - v₁)| ≤ 2 * |u₁ - u₂| + |v₁ - v₂| := by
      calc |(u₂ - u₁) * phiG + (v₂ - v₁)|
          ≤ |(u₂ - u₁) * phiG| + |v₂ - v₁| := abs_add_le _ _
        _ = |u₂ - u₁| * |phiG| + |v₂ - v₁| := by rw [abs_mul]
        _ = |u₁ - u₂| * phiG + |v₁ - v₂| := by
            rw [abs_of_pos hphi_pos, abs_sub_comm u₂ u₁, abs_sub_comm v₂ v₁]
        _ ≤ |u₁ - u₂| * 2 + |v₁ - v₂| := by gcongr; exact le_of_lt phiG_lt_two
        _ = 2 * |u₁ - u₂| + |v₁ - v₂| := by ring
    exact mul_le_mul hcoeff htri (abs_nonneg _) (by norm_num)
  calc Real.sqrt 2 / 100 * |Real.cos A₂ - Real.cos A₁|
      ≤ (2 / 100) * (8 * (2 * |u₁ - u₂| + |v₁ - v₂|)) :=
        mul_le_mul (by linarith) (le_trans hcos harg) (abs_nonneg _) (by norm_num)
    _ ≤ |u₁ - u₂| + |v₁ - v₂| := by nlinarith [abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)]

/-- Period-3 orbit basepoint `q₀ = (phiG / 2, 1 / 2)` of Arnold's cat map. -/
noncomputable def q0U : ℝ := phiG / 2
noncomputable def q0V : ℝ := 1 / 2

lemma q0_cat3 :
    lamG ^ 3 * q0U = q0U + latU 6 4 ∧ (lamG⁻¹) ^ 3 * q0V = q0V + latV 6 4 := by
  have hphi2 : phiG ^ 2 = phiG + 1 := phiG_sq
  have hlam : lamG = phiG + 1 := by unfold lamG; exact hphi2
  have hlami : lamG⁻¹ = 2 - phiG := lamG_inv_eq_sub
  constructor
  · unfold q0U latU; rw [hlam]; push_cast; nlinarith [hphi2]
  · unfold q0V latV; rw [hlami]; push_cast; nlinarith [hphi2]

lemma q0_cat_3k (k : ℕ) :
    ∃ m n : ℤ, lamG ^ (3 * k) * q0U = q0U + latU m n ∧
      (lamG⁻¹) ^ (3 * k) * q0V = q0V + latV m n := by
  induction k with
  | zero => exact ⟨0, 0, by simp [latU], by simp [latV]⟩
  | succ i ih =>
    rcases ih with ⟨m, n, h1, h2⟩
    obtain ⟨m', n', hc1, hc2⟩ := lat_pow_cat 3 m n
    refine ⟨6 + m', 4 + n', ?_, ?_⟩
    · have hpow : lamG ^ (3 * (i + 1)) = lamG ^ 3 * lamG ^ (3 * i) := by
        rw [show 3 * (i + 1) = 3 + 3 * i by omega, pow_add]
      rw [hpow, mul_assoc, h1, mul_add, q0_cat3.1, hc1]
      unfold latU; push_cast; ring
    · have hpow : (lamG⁻¹) ^ (3 * (i + 1)) = (lamG⁻¹) ^ 3 * (lamG⁻¹) ^ (3 * i) := by
        rw [show 3 * (i + 1) = 3 + 3 * i by omega, pow_add]
      rw [hpow, mul_assoc, h2, mul_add, q0_cat3.2, hc2]
      unfold latV; push_cast; ring

lemma roof_q0_0 : roof q0U q0V = 1 + Real.sqrt 2 / 50 := by
  unfold roof coordA q0U q0V
  have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
  have hA : (phiG / 2 * phiG + 1 / 2) / (phiG ^ 2 + 1) = 1 / 2 := by
    field_simp [hden]
  rw [hA, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  ring

lemma roof_q0_1 : roof (lamG * q0U) (lamG⁻¹ * q0V) = 1 := by
  unfold roof coordA q0U q0V
  have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
  have hA : (lamG * (phiG / 2) * phiG + lamG⁻¹ * (1 / 2)) / (phiG ^ 2 + 1) = 1 := by
    have hlam : lamG = phiG + 1 := by unfold lamG; exact phiG_sq
    have hlami : lamG⁻¹ = 2 - phiG := lamG_inv_eq_sub
    rw [hlami, hlam]
    field_simp [hden]; nlinarith [phiG_sq]
  rw [hA, mul_one, Real.cos_two_pi]
  ring

lemma roof_q0_2 : roof (lamG ^ 2 * q0U) ((lamG⁻¹) ^ 2 * q0V) = 1 + Real.sqrt 2 / 50 := by
  unfold roof coordA q0U q0V
  have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
  have hA : (lamG ^ 2 * (phiG / 2) * phiG + (lamG⁻¹) ^ 2 * (1 / 2)) / (phiG ^ 2 + 1) = 5 / 2 := by
    have hlam : lamG = phiG + 1 := by unfold lamG; exact phiG_sq
    have hlami : lamG⁻¹ = 2 - phiG := lamG_inv_eq_sub
    rw [hlami, hlam]
    field_simp [hden]; nlinarith [phiG_sq]
  rw [hA, show 2 * Real.pi * (5 / 2 : ℝ) = Real.pi + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi]
  ring

/-- Finite-step Birkhoff sum of `roof` along the forward cat-map orbit. -/
noncomputable def birkhoffRoof (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, roof (lamG ^ j * u) ((lamG⁻¹) ^ j * v)

lemma tauPow_two_nat (N : ℕ) (p : E3) :
    (tauPow (N : ℤ) p) 2 = p 2 - birkhoffRoof N (p 0) (p 1) := by
  induction N with
  | zero => simp [tauPow, birkhoffRoof]
  | succ i ih =>
    rw [show ((i + 1 : ℕ) : ℤ) = 1 + (i : ℤ) by omega, tauPow_add_apply]
    change (tauFun (tauPow (i : ℤ) p)) 2 = _
    simp only [tauFun, mkE3_two, ih, tauPow_zero_coord, tauPow_one_coord, zpow_natCast,
      zpow_neg, inv_pow, birkhoffRoof, Finset.sum_range_succ]
    ring

lemma birkhoffRoof_add (N₁ N₂ : ℕ) (u v : ℝ) :
    birkhoffRoof (N₁ + N₂) u v =
      birkhoffRoof N₁ u v + birkhoffRoof N₂ (lamG ^ N₁ * u) ((lamG⁻¹) ^ N₁ * v) := by
  unfold birkhoffRoof
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_add]
  congr 1 <;> ring

lemma birkhoffRoof_periodic (N : ℕ) (u v : ℝ) (m n : ℤ) :
    birkhoffRoof N (u + latU m n) (v + latV m n) = birkhoffRoof N u v := by
  unfold birkhoffRoof
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨m', n', h1, h2⟩ := lat_pow_cat j m n
  rw [mul_add, mul_add, h1, h2, roof_periodic]

lemma birkhoffRoof_zero_pt (m : ℕ) : birkhoffRoof m 0 0 = (m : ℝ) := by
  unfold birkhoffRoof
  simp [roof_zero]

lemma birkhoffRoof_q0_three : birkhoffRoof 3 q0U q0V = 3 + Real.sqrt 2 / 25 := by
  unfold birkhoffRoof
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, pow_zero, one_mul, pow_one, roof_q0_0, roof_q0_1, roof_q0_2]
  ring

lemma birkhoffRoof_q0 (k : ℕ) :
    birkhoffRoof (3 * k) q0U q0V = (k : ℝ) * (3 + Real.sqrt 2 / 25) := by
  induction k with
  | zero => simp [birkhoffRoof]
  | succ i ih =>
    rw [show 3 * (i + 1) = 3 * i + 3 by omega, birkhoffRoof_add, ih]
    obtain ⟨m, n, h1, h2⟩ := q0_cat_3k i
    rw [h1, h2, birkhoffRoof_periodic, birkhoffRoof_q0_three]
    push_cast; ring

lemma sum_half_pow_le_two (N : ℕ) : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ i ih =>
    have hsum : ∑ j ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ j =
        2 - (1 / 2 : ℝ) ^ i := by
      clear ih
      induction i with
      | zero => norm_num
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk, pow_succ]
        ring
    rw [hsum]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
    linarith

lemma sum_rev_lamG_inv_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, (lamG⁻¹) ^ (N - j) ≤ 1 := by
  have h1 : ∑ j ∈ Finset.range N, (lamG⁻¹) ^ (N - j) ≤
      ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - j) :=
    Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) _
  have h2 : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - j) ≤ 1 := by
    induction N with
    | zero => norm_num
    | succ i _ =>
      have hsub : ∑ j ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ (i + 1 - j) =
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ (i - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show i + 1 - j = (i - j) + 1 by omega, pow_succ']
      have hrev : ∑ j ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ (i - j) =
          ∑ j ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ j := by
        have := Finset.sum_range_reflect (fun k : ℕ => (1 / 2 : ℝ) ^ k) (i + 1)
        simpa [Nat.succ_sub_succ_eq_sub] using this
      rw [hsub, hrev]
      linarith [sum_half_pow_le_two (i + 1)]
  exact le_trans h1 h2

/-- Lipschitz comparison of `birkhoffRoof` along two orbits of length `L` separated in `(u, v)`
by `|u₁ - u₂| ≤ lamG⁻¹^L * du` and `|v₁ - v₂| ≤ dv`. -/
lemma birkhoffRoof_sub_le (L : ℕ) (u₁ v₁ u₂ v₂ du dv : ℝ)
    (hdu : |u₁ - u₂| ≤ (lamG⁻¹) ^ L * du) (hdv : |v₁ - v₂| ≤ dv)
    (hdu0 : 0 ≤ du) (hdv0 : 0 ≤ dv) :
    |birkhoffRoof L u₁ v₁ - birkhoffRoof L u₂ v₂| ≤ du + 2 * dv := by
  unfold birkhoffRoof
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range L, (roof (lamG ^ j * u₁) ((lamG⁻¹) ^ j * v₁) -
          roof (lamG ^ j * u₂) ((lamG⁻¹) ^ j * v₂))|
      ≤ ∑ j ∈ Finset.range L, |roof (lamG ^ j * u₁) ((lamG⁻¹) ^ j * v₁) -
          roof (lamG ^ j * u₂) ((lamG⁻¹) ^ j * v₂)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range L, ((lamG⁻¹) ^ (L - j) * du + (1 / 2 : ℝ) ^ j * dv) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjL : j ≤ L := le_of_lt (Finset.mem_range.mp hj)
        have hlip := roof_lipschitz (lamG ^ j * u₁) ((lamG⁻¹) ^ j * v₁)
          (lamG ^ j * u₂) ((lamG⁻¹) ^ j * v₂)
        have hu : |lamG ^ j * u₁ - lamG ^ j * u₂| ≤ (lamG⁻¹) ^ (L - j) * du := by
          rw [← mul_sub, abs_mul, abs_of_pos (pow_pos lamG_pos j)]
          calc lamG ^ j * |u₁ - u₂|
              ≤ lamG ^ j * ((lamG⁻¹) ^ L * du) :=
                mul_le_mul_of_nonneg_left hdu (le_of_lt (pow_pos lamG_pos j))
            _ = (lamG⁻¹) ^ (L - j) * du := by
                have hpow : lamG ^ j * (lamG⁻¹) ^ L = (lamG⁻¹) ^ (L - j) := by
                  conv_lhs => rw [show L = j + (L - j) by omega]
                  rw [pow_add, ← mul_assoc, ← mul_pow,
                    mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
                rw [← mul_assoc, hpow]
        have hv : |(lamG⁻¹) ^ j * v₁ - (lamG⁻¹) ^ j * v₂| ≤ (1 / 2 : ℝ) ^ j * dv := by
          rw [← mul_sub, abs_mul, abs_of_pos (pow_pos lamG_inv_pos j)]
          exact mul_le_mul
            (pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) j)
            hdv (abs_nonneg _) (by positivity)
        linarith
    _ = (∑ j ∈ Finset.range L, (lamG⁻¹) ^ (L - j)) * du +
        (∑ j ∈ Finset.range L, (1 / 2 : ℝ) ^ j) * dv := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ 1 * du + 2 * dv := by
        gcongr
        · exact sum_rev_lamG_inv_le_one L
        · exact sum_half_pow_le_two L
    _ = du + 2 * dv := by ring

lemma irrational_rho : Irrational (Real.sqrt 2 / 25) := by
  intro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨25 * q, ?_⟩
  push_cast
  linarith

/-- Elementary pigeonhole Kronecker approximation modulo `1` for `3 + √2 / 25`. -/
lemma exists_mod_one_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ y : ℝ, ∃ k : ℕ, k ≤ K ∧ ∃ z : ℤ,
      |y - (k : ℝ) * (3 + Real.sqrt 2 / 25) - (z : ℝ)| < ε := by
  set rho : ℝ := Real.sqrt 2 / 25
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hinv_lt : (1 : ℝ) / (M + 1 : ℕ) < ε := by
    rw [div_lt_iff₀ hM1_pos]
    have : 1 / ε < (M + 1 : ℕ) := by push_cast; linarith
    exact (div_lt_iff₀ hε).mp this |>.trans_eq (mul_comm _ _)
  let bucket : Fin (M + 2) → Fin (M + 1) := fun i =>
    ⟨Int.toNat ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho)⌋, by
      have h0 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho) :=
        mul_nonneg (le_of_lt hM1_pos) (Int.fract_nonneg _)
      have h1 : ((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho) < ((M + 1 : ℕ) : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((i : ℝ) * rho)) hM1_pos
      have hfl : ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho)⌋ < ((M + 1 : ℕ) : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast h1)
      have hfl0 : 0 ≤ ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho)⌋ :=
        Int.floor_nonneg.mpr h0
      omega⟩
  have hcard : Fintype.card (Fin (M + 1)) < Fintype.card (Fin (M + 2)) := by simp
  obtain ⟨i₁, i₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ i j : Fin (M + 2), (i : ℕ) < (j : ℕ) ∧ bucket i = bucket j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i₁, i₂, hlt, hbeq⟩
    · exact ⟨i₂, i₁, hgt, hbeq.symm⟩
  rcases hpair with ⟨i, j, hij, hbij⟩
  let d : ℕ := (j : ℕ) - (i : ℕ)
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hij
  let a : ℝ := Int.fract ((j : ℝ) * rho) - Int.fract ((i : ℝ) * rho)
  let cZ : ℤ := ⌊(j : ℝ) * rho⌋ - ⌊(i : ℝ) * rho⌋
  have ha_eq : a = (d : ℝ) * rho - (cZ : ℝ) := by
    have hdR : (d : ℝ) = (j : ℝ) - (i : ℝ) := by
      exact_mod_cast (Nat.cast_sub (le_of_lt hij) : ((d : ℕ) : ℝ) = (j : ℝ) - (i : ℝ))
    simp only [a, cZ, Int.fract, hdR]
    push_cast; ring
  have ha_ne : a ≠ 0 := by
    intro h0
    apply irrational_rho
    refine ⟨(cZ : ℚ) / (d : ℚ), ?_⟩
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    push_cast
    rw [div_eq_iff hd_ne]
    change (cZ : ℝ) = rho * (d : ℝ)
    linarith [ha_eq, h0]
  have ha_lt : |a| < ε := by
    have hfl_eq : ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho)⌋ =
        ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((j : ℝ) * rho)⌋ := by
      have hv := congr_arg Fin.val hbij
      dsimp only [bucket] at hv
      have hi0 : 0 ≤ ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hM1_pos) (Int.fract_nonneg _))
      have hj0 : 0 ≤ ⌊((M + 1 : ℕ) : ℝ) * Int.fract ((j : ℝ) * rho)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hM1_pos) (Int.fract_nonneg _))
      omega
    have hi_lo := Int.floor_le (((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho))
    have hi_hi := Int.lt_floor_add_one (((M + 1 : ℕ) : ℝ) * Int.fract ((i : ℝ) * rho))
    have hj_lo := Int.floor_le (((M + 1 : ℕ) : ℝ) * Int.fract ((j : ℝ) * rho))
    have hj_hi := Int.lt_floor_add_one (((M + 1 : ℕ) : ℝ) * Int.fract ((j : ℝ) * rho))
    rw [← hfl_eq] at hj_lo hj_hi
    have hmul : ((M + 1 : ℕ) : ℝ) * |a| < 1 := by
      rw [show ((M + 1 : ℕ) : ℝ) * |a| = |((M + 1 : ℕ) : ℝ) * a| by
        rw [abs_mul, abs_of_pos hM1_pos]]
      rw [abs_lt]
      constructor <;> (dsimp only [a]; rw [mul_sub]; linarith)
    have : |a| < 1 / ((M + 1 : ℕ) : ℝ) := (lt_div_iff₀' hM1_pos).mpr hmul
    exact lt_trans this hinv_lt
  let nStep : ℕ := ⌈1 / |a|⌉₊ + 1
  refine ⟨d * nStep, fun y => ?_⟩
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · let b : ℝ := -a
    have hb_pos : 0 < b := neg_pos.mpr ha_neg
    have hb_eq : b = |a| := (abs_of_neg ha_neg).symm
    let r : ℕ := ⌊(1 - Int.fract y) / b⌋₊
    have hr_le : r ≤ nStep := by
      have hle1 : (1 - Int.fract y) / b ≤ 1 / |a| := by
        rw [← hb_eq]
        exact div_le_div_of_nonneg_right (by linarith [Int.fract_nonneg y]) (le_of_lt hb_pos)
      have : r ≤ ⌈1 / |a|⌉₊ := Nat.floor_le_of_le (le_trans hle1 (Nat.le_ceil _))
      omega
    have hr_lo : (r : ℝ) ≤ (1 - Int.fract y) / b :=
      Nat.floor_le (div_nonneg (by linarith [Int.fract_lt_one y]) (le_of_lt hb_pos))
    have hr_hi : (1 - Int.fract y) / b < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hrb_lo : 0 ≤ (1 - Int.fract y) - (r : ℝ) * b := by
      have := (le_div_iff₀ hb_pos).mp hr_lo; linarith
    have hrb_hi : (1 - Int.fract y) - (r : ℝ) * b < b := by
      have := (div_lt_iff₀ hb_pos).mp hr_hi; linarith
    refine ⟨d * r, Nat.mul_le_mul_left d hr_le, ⌊y⌋ + 1 - (r : ℤ) * cZ - 3 * ((d * r : ℕ) : ℤ), ?_⟩
    have hval : y - ((d * r : ℕ) : ℝ) * (3 + rho) -
        ((⌊y⌋ + 1 - (r : ℤ) * cZ - 3 * ((d * r : ℕ) : ℤ) : ℤ) : ℝ) =
        -((1 - Int.fract y) - (r : ℝ) * b) := by
      push_cast
      have hfy : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
      have hba : b = -(d : ℝ) * rho + (cZ : ℝ) := by dsimp only [b]; linarith [ha_eq]
      rw [hfy, hba]; ring
    rw [hval, abs_neg, abs_of_nonneg hrb_lo]
    exact lt_trans hrb_hi (by rw [hb_eq]; exact ha_lt)
  · have ha_abs : a = |a| := (abs_of_pos ha_pos).symm
    let r : ℕ := ⌊Int.fract y / a⌋₊
    have hr_le : r ≤ nStep := by
      have hle1 : Int.fract y / a ≤ 1 / |a| := by
        rw [← ha_abs]
        exact div_le_div_of_nonneg_right (le_of_lt (Int.fract_lt_one y)) (le_of_lt ha_pos)
      have : r ≤ ⌈1 / |a|⌉₊ := Nat.floor_le_of_le (le_trans hle1 (Nat.le_ceil _))
      omega
    have hr_lo : (r : ℝ) ≤ Int.fract y / a :=
      Nat.floor_le (div_nonneg (Int.fract_nonneg y) (le_of_lt ha_pos))
    have hr_hi : Int.fract y / a < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hra_lo : 0 ≤ Int.fract y - (r : ℝ) * a := by
      have := (le_div_iff₀ ha_pos).mp hr_lo; linarith
    have hra_hi : Int.fract y - (r : ℝ) * a < a := by
      have := (div_lt_iff₀ ha_pos).mp hr_hi; linarith
    refine ⟨d * r, Nat.mul_le_mul_left d hr_le, ⌊y⌋ - (r : ℤ) * cZ - 3 * ((d * r : ℕ) : ℤ), ?_⟩
    have hval : y - ((d * r : ℕ) : ℝ) * (3 + rho) -
        ((⌊y⌋ - (r : ℤ) * cZ - 3 * ((d * r : ℕ) : ℤ) : ℤ) : ℝ) =
        Int.fract y - (r : ℝ) * a := by
      push_cast
      have hfy : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
      rw [hfy, ha_eq]; ring
    rw [hval, abs_of_nonneg hra_lo]
    exact lt_trans hra_hi (by rw [ha_abs]; exact ha_lt)

/-- Every `(cu, cv) ∈ ℝ²` lies within `≤ 3` in each eigen-coordinate of a lattice point in `Λ`. -/
lemma exists_lat_near (cu cv : ℝ) :
    ∃ m n : ℤ, |cu - latU m n| ≤ 3 ∧ |cv - latV m n| ≤ 3 := by
  let m : ℤ := ⌊coordA cu cv⌋
  let n : ℤ := ⌊coordB cu cv⌋
  have hden : phiG ^ 2 + 1 ≠ 0 := by nlinarith [phiG_gt_one]
  have hcu : cu = coordA cu cv * phiG + coordB cu cv := by
    unfold coordA coordB; field_simp [hden]; ring
  have hcv : cv = coordA cu cv - coordB cu cv * phiG := by
    unfold coordA coordB; field_simp [hden]; ring
  have hm0 : 0 ≤ coordA cu cv - (m : ℝ) := sub_nonneg.mpr (Int.floor_le _)
  have hm1 : coordA cu cv - (m : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hn0 : 0 ≤ coordB cu cv - (n : ℝ) := sub_nonneg.mpr (Int.floor_le _)
  have hn1 : coordB cu cv - (n : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  refine ⟨m, n, ?_, ?_⟩
  · have : cu - latU m n = (coordA cu cv - (m : ℝ)) * phiG + (coordB cu cv - (n : ℝ)) := by
      conv_lhs => rw [hcu]
      unfold latU; ring
    rw [this, abs_le]
    constructor <;> nlinarith [phiG_gt_one, phiG_lt_two]
  · have : cv - latV m n = (coordA cu cv - (m : ℝ)) - (coordB cu cv - (n : ℝ)) * phiG := by
      conv_lhs => rw [hcv]
      unfold latV; ring
    rw [this, abs_le]
    constructor <;> nlinarith [phiG_gt_one, phiG_lt_two]

lemma mixing_birkhoff_bound (pU pV : E3) (r mS kS : ℕ) (m₁ n₁ m₂ n₂ m₃ n₃ : ℤ)
    (P : ℝ) (hP1 : 1 ≤ P) (hpu1 : |pU 1| ≤ P) (hpv0 : |pV 0| ≤ P)
    (hl1v' : |latV m₁ n₁| ≤ 3) (hl2u' : |latU m₂ n₂| ≤ 3)
    (hl2v : |-(lamG ^ r * q0V) - latV m₂ n₂| ≤ 3)
    (hl3u : |lamG ^ r * q0U - latU m₃ n₃| ≤ 3) :
    let du2 := (lamG⁻¹) ^ (2 * r) * q0U + (lamG⁻¹) ^ r * latU m₂ n₂
    let du3 := (lamG⁻¹) ^ (2 * r) * pV 0 + (lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U)
    let uS := (lamG⁻¹) ^ r * latU m₁ n₁ + (lamG⁻¹) ^ (2 * r + mS) * du2 +
      (lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3
    let Bconst := birkhoffRoof (2 * r) ((lamG⁻¹) ^ r * latU m₁ n₁) (pU 1) +
      birkhoffRoof (2 * r) du2 0 + birkhoffRoof (2 * r) (q0U + du3) q0V
    |birkhoffRoof (6 * r + mS + 3 * kS) uS (pU 1) -
      (Bconst + (mS : ℝ) + (kS : ℝ) * (3 + Real.sqrt 2 / 25))| ≤ 68 * P * (1 / 2 : ℝ) ^ r := by
  intro du2 du3 uS Bconst
  set N : ℕ := 6 * r + mS + 3 * kS
  have hPpos : 0 < P := by linarith
  have hpow_le_one : ∀ a : ℕ, (lamG⁻¹) ^ a ≤ 1 := fun a =>
    pow_le_one₀ (le_of_lt lamG_inv_pos) (le_of_lt (lt_trans lamG_inv_lt_half (by norm_num)))
  have hlam_r : (lamG⁻¹) ^ r ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) r
  have hlam_2r : (lamG⁻¹) ^ (2 * r) ≤ (1 / 2 : ℝ) ^ r := by
    calc (lamG⁻¹) ^ (2 * r) = (lamG⁻¹) ^ r * (lamG⁻¹) ^ r := by rw [two_mul, pow_add]
      _ ≤ (lamG⁻¹) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (hpow_le_one r) (pow_nonneg (le_of_lt lamG_inv_pos) r)
      _ = (lamG⁻¹) ^ r := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ r := hlam_r
  have hq0U_abs : |q0U| ≤ 1 := by
    rw [abs_of_pos (by unfold q0U; linarith [phiG_gt_one])]; unfold q0U; linarith [phiG_lt_two]
  have hdu2_le : |du2| ≤ 4 * (1 / 2 : ℝ) ^ r := by
    calc |du2|
        ≤ |(lamG⁻¹) ^ (2 * r) * q0U| + |(lamG⁻¹) ^ r * latU m₂ n₂| := abs_add_le _ _
      _ = (lamG⁻¹) ^ (2 * r) * |q0U| + (lamG⁻¹) ^ r * |latU m₂ n₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _),
            abs_of_pos (pow_pos lamG_inv_pos _)]
      _ ≤ (1 / 2 : ℝ) ^ r * 1 + (1 / 2 : ℝ) ^ r * 3 := by gcongr
      _ = 4 * (1 / 2 : ℝ) ^ r := by ring
  have hdu3_le : |du3| ≤ 4 * P * (1 / 2 : ℝ) ^ r := by
    have hl3u' : |latU m₃ n₃ - lamG ^ r * q0U| ≤ 3 := by rw [abs_sub_comm]; exact hl3u
    calc |du3|
        ≤ |(lamG⁻¹) ^ (2 * r) * pV 0| +
            |(lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U)| := abs_add_le _ _
      _ = (lamG⁻¹) ^ (2 * r) * |pV 0| +
            (lamG⁻¹) ^ r * |latU m₃ n₃ - lamG ^ r * q0U| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _),
            abs_of_pos (pow_pos lamG_inv_pos _)]
      _ ≤ (1 / 2 : ℝ) ^ r * P + (1 / 2 : ℝ) ^ r * 3 := by gcongr
      _ ≤ 4 * P * (1 / 2 : ℝ) ^ r := by
          nlinarith only [hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  have hdu23 : |du2| + |du3| ≤ 8 * P * (1 / 2 : ℝ) ^ r := by
    nlinarith only [hdu2_le, hdu3_le, hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  have hsplitN : birkhoffRoof N uS (pU 1) =
      birkhoffRoof (2 * r) uS (pU 1) +
      birkhoffRoof mS (lamG ^ (2 * r) * uS) ((lamG⁻¹) ^ (2 * r) * pU 1) +
      birkhoffRoof (2 * r) (lamG ^ (2 * r + mS) * uS) ((lamG⁻¹) ^ (2 * r + mS) * pU 1) +
      birkhoffRoof (3 * kS) (lamG ^ (4 * r + mS) * uS) ((lamG⁻¹) ^ (4 * r + mS) * pU 1) +
      birkhoffRoof (2 * r) (lamG ^ (4 * r + mS + 3 * kS) * uS)
        ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1) := by
    have h1 : N = (4 * r + mS + 3 * kS) + 2 * r := by omega
    have h2 : 4 * r + mS + 3 * kS = (4 * r + mS) + 3 * kS := by omega
    have h3 : 4 * r + mS = (2 * r + mS) + 2 * r := by omega
    have h4 : 2 * r + mS = 2 * r + mS := rfl
    rw [h1, birkhoffRoof_add, h2, birkhoffRoof_add, h3, birkhoffRoof_add, h4, birkhoffRoof_add]
  have hv1_bd : (lamG⁻¹) ^ (2 * r) * |pU 1| + (lamG⁻¹) ^ r * |latV m₁ n₁| ≤
      4 * P * (1 / 2 : ℝ) ^ r := by
    have ha := mul_le_mul hlam_2r hpu1 (abs_nonneg _) (by positivity)
    have hb := mul_le_mul hlam_r hl1v' (abs_nonneg _) (by positivity)
    nlinarith only [ha, hb, hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  have hv1_sub : |(lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁| ≤
      4 * P * (1 / 2 : ℝ) ^ r := by
    calc |(lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁|
        ≤ |(lamG⁻¹) ^ (2 * r) * pU 1| + |(lamG⁻¹) ^ r * latV m₁ n₁| := abs_sub _ _
      _ = (lamG⁻¹) ^ (2 * r) * |pU 1| + (lamG⁻¹) ^ r * |latV m₁ n₁| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _),
            abs_of_pos (pow_pos lamG_inv_pos _)]
      _ ≤ 4 * P * (1 / 2 : ℝ) ^ r := hv1_bd
  -- Segment 1 error: `≤ 8 * P * (1/2)^r`
  have hS1 : |birkhoffRoof (2 * r) uS (pU 1) -
      birkhoffRoof (2 * r) ((lamG⁻¹) ^ r * latU m₁ n₁) (pU 1)| ≤ 8 * P * (1 / 2 : ℝ) ^ r := by
    have h := birkhoffRoof_sub_le (2 * r) uS (pU 1) ((lamG⁻¹) ^ r * latU m₁ n₁) (pU 1)
      (|du2| + |du3|) 0 ?_ (by simp) (by positivity) le_rfl
    · linarith
    · have heq : uS - (lamG⁻¹) ^ r * latU m₁ n₁ =
          (lamG⁻¹) ^ (2 * r) * ((lamG⁻¹) ^ mS * du2 +
            (lamG⁻¹) ^ (2 * r + mS + 3 * kS) * du3) := by
        dsimp only [uS]
        rw [show 4 * r + mS + 3 * kS = 2 * r + (2 * r + mS + 3 * kS) by omega, pow_add, pow_add]
        ring
      rw [heq, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt lamG_inv_pos) _)
      calc |(lamG⁻¹) ^ mS * du2 + (lamG⁻¹) ^ (2 * r + mS + 3 * kS) * du3|
          ≤ |(lamG⁻¹) ^ mS * du2| + |(lamG⁻¹) ^ (2 * r + mS + 3 * kS) * du3| := abs_add_le _ _
        _ = (lamG⁻¹) ^ mS * |du2| + (lamG⁻¹) ^ (2 * r + mS + 3 * kS) * |du3| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _),
              abs_of_pos (pow_pos lamG_inv_pos _)]
        _ ≤ 1 * |du2| + 1 * |du3| := by gcongr <;> exact hpow_le_one _
        _ = |du2| + |du3| := by ring
  -- Segment 2 error: `≤ 16 * P * (1/2)^r`
  have hS2 : |birkhoffRoof mS (lamG ^ (2 * r) * uS) ((lamG⁻¹) ^ (2 * r) * pU 1) - (mS : ℝ)| ≤
      16 * P * (1 / 2 : ℝ) ^ r := by
    obtain ⟨m1r, n1r, h1ru, h1rv⟩ := lat_pow_cat r m₁ n₁
    have hper : birkhoffRoof mS (lamG ^ (2 * r) * uS) ((lamG⁻¹) ^ (2 * r) * pU 1) =
        birkhoffRoof mS (lamG ^ (2 * r) * uS - lamG ^ r * latU m₁ n₁)
          ((lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁) := by
      conv_rhs => rw [← birkhoffRoof_periodic mS _ _ m1r n1r, ← h1ru, ← h1rv]
      congr 1 <;> ring
    rw [hper, ← birkhoffRoof_zero_pt mS]
    have h := birkhoffRoof_sub_le mS
      (lamG ^ (2 * r) * uS - lamG ^ r * latU m₁ n₁)
      ((lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁) 0 0
      (|du2| + |du3|) (4 * P * (1 / 2 : ℝ) ^ r) ?_ (by simpa using hv1_sub)
      (by positivity) (by positivity)
    · linarith
    · have heq : lamG ^ (2 * r) * uS - lamG ^ r * latU m₁ n₁ - 0 =
          (lamG⁻¹) ^ mS * (du2 + (lamG⁻¹) ^ (2 * r + 3 * kS) * du3) := by
        dsimp only [uS]
        have ha : lamG ^ (2 * r) * ((lamG⁻¹) ^ r * latU m₁ n₁) = lamG ^ r * latU m₁ n₁ := by
          rw [two_mul, pow_add, mul_assoc, ← mul_assoc (lamG ^ r) ((lamG⁻¹) ^ r),
            ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hb : lamG ^ (2 * r) * ((lamG⁻¹) ^ (2 * r + mS) * du2) = (lamG⁻¹) ^ mS * du2 := by
          conv_lhs => arg 2; rw [pow_add]
          rw [← mul_assoc, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hc : lamG ^ (2 * r) * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3) =
            (lamG⁻¹) ^ mS * ((lamG⁻¹) ^ (2 * r + 3 * kS) * du3) := by
          conv_lhs =>
            arg 2
            rw [show 4 * r + mS + 3 * kS = 2 * r + (mS + (2 * r + 3 * kS)) by omega, pow_add]
          rw [← mul_assoc, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul, pow_add, mul_assoc]
        rw [mul_add, mul_add, ha, hb, hc]; ring
      rw [heq, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt lamG_inv_pos) _)
      calc |du2 + (lamG⁻¹) ^ (2 * r + 3 * kS) * du3|
          ≤ |du2| + |(lamG⁻¹) ^ (2 * r + 3 * kS) * du3| := abs_add_le _ _
        _ = |du2| + (lamG⁻¹) ^ (2 * r + 3 * kS) * |du3| := by
            rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        _ ≤ |du2| + 1 * |du3| := by gcongr; exact hpow_le_one _
        _ = |du2| + |du3| := by ring
  -- Segment 3 error: `≤ 12 * P * (1/2)^r`
  have hS3 : |birkhoffRoof (2 * r) (lamG ^ (2 * r + mS) * uS)
      ((lamG⁻¹) ^ (2 * r + mS) * pU 1) - birkhoffRoof (2 * r) du2 0| ≤
      12 * P * (1 / 2 : ℝ) ^ r := by
    obtain ⟨m1s, n1s, h1su, h1sv⟩ := lat_pow_cat (r + mS) m₁ n₁
    have hper : birkhoffRoof (2 * r) (lamG ^ (2 * r + mS) * uS)
        ((lamG⁻¹) ^ (2 * r + mS) * pU 1) =
        birkhoffRoof (2 * r) (lamG ^ (2 * r + mS) * uS - lamG ^ (r + mS) * latU m₁ n₁)
          ((lamG⁻¹) ^ (2 * r + mS) * pU 1 - (lamG⁻¹) ^ (r + mS) * latV m₁ n₁) := by
      conv_rhs => rw [← birkhoffRoof_periodic (2 * r) _ _ m1s n1s, ← h1su, ← h1sv]
      congr 1 <;> ring
    rw [hper]
    have h := birkhoffRoof_sub_le (2 * r)
      (lamG ^ (2 * r + mS) * uS - lamG ^ (r + mS) * latU m₁ n₁)
      ((lamG⁻¹) ^ (2 * r + mS) * pU 1 - (lamG⁻¹) ^ (r + mS) * latV m₁ n₁) du2 0
      (|du3|) (4 * P * (1 / 2 : ℝ) ^ r) ?_ ?_ (by positivity) (by positivity)
    · linarith
    · have heq : lamG ^ (2 * r + mS) * uS - lamG ^ (r + mS) * latU m₁ n₁ - du2 =
          (lamG⁻¹) ^ (2 * r) * ((lamG⁻¹) ^ (3 * kS) * du3) := by
        dsimp only [uS]
        have ha : lamG ^ (2 * r + mS) * ((lamG⁻¹) ^ r * latU m₁ n₁) =
            lamG ^ (r + mS) * latU m₁ n₁ := by
          rw [show 2 * r + mS = (r + mS) + r by omega, pow_add, mul_assoc,
            ← mul_assoc (lamG ^ r) ((lamG⁻¹) ^ r), ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hb : lamG ^ (2 * r + mS) * ((lamG⁻¹) ^ (2 * r + mS) * du2) = du2 := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hc : lamG ^ (2 * r + mS) * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3) =
            (lamG⁻¹) ^ (2 * r) * ((lamG⁻¹) ^ (3 * kS) * du3) := by
          conv_lhs =>
            arg 2
            rw [show 4 * r + mS + 3 * kS = (2 * r + mS) + (2 * r + 3 * kS) by omega, pow_add]
          rw [← mul_assoc, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul, pow_add, mul_assoc]
        rw [mul_add, mul_add, ha, hb, hc]; ring
      rw [heq, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _), abs_mul,
        abs_of_pos (pow_pos lamG_inv_pos _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right (hpow_le_one (3 * kS)) (abs_nonneg du3))
        (pow_nonneg (le_of_lt lamG_inv_pos) _)
    · have hv3 : (lamG⁻¹) ^ (2 * r + mS) * pU 1 - (lamG⁻¹) ^ (r + mS) * latV m₁ n₁ =
          (lamG⁻¹) ^ mS * ((lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁) := by
        rw [pow_add, pow_add]; ring
      rw [sub_zero, hv3, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      calc (lamG⁻¹) ^ mS * |(lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁|
          ≤ 1 * (4 * P * (1 / 2 : ℝ) ^ r) :=
            mul_le_mul (hpow_le_one mS) hv1_sub (abs_nonneg _) (by positivity)
        _ = 4 * P * (1 / 2 : ℝ) ^ r := one_mul _
  -- Common `v`-error bound at start of Segment 4: `≤ 7 * P * (1/2)^r`.
  have hv4_bd : |(lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁ -
      (lamG⁻¹) ^ r * latV m₂ n₂ - q0V| ≤ 7 * P * (1 / 2 : ℝ) ^ r := by
    have hl2v' : |(lamG⁻¹) ^ r * latV m₂ n₂ + q0V| ≤ 3 * (1 / 2 : ℝ) ^ r := by
      have : (lamG⁻¹) ^ r * latV m₂ n₂ + q0V =
          (lamG⁻¹) ^ r * (latV m₂ n₂ + lamG ^ r * q0V) := by
        rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ lamG_ne_zero, one_pow, one_mul]
      rw [this, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      have : |latV m₂ n₂ + lamG ^ r * q0V| ≤ 3 := by
        have := hl2v; rw [show -(lamG ^ r * q0V) - latV m₂ n₂ = -(latV m₂ n₂ + lamG ^ r * q0V)
          by ring, abs_neg] at this; exact this
      simpa [mul_comm] using mul_le_mul hlam_r this (abs_nonneg _) (by positivity)
    have h1 : |(lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁| ≤
        4 * P * (1 / 2 : ℝ) ^ r := by
      have heq : (lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁ =
          (lamG⁻¹) ^ (2 * r + mS) *
            ((lamG⁻¹) ^ (2 * r) * pU 1 - (lamG⁻¹) ^ r * latV m₁ n₁) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
          show 2 * r + mS + 2 * r = 4 * r + mS by omega,
          show 2 * r + mS + r = 3 * r + mS by omega]
      rw [heq, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      calc (lamG⁻¹) ^ (2 * r + mS) * _ ≤ 1 * (4 * P * (1 / 2 : ℝ) ^ r) :=
            mul_le_mul (hpow_le_one _) hv1_sub (abs_nonneg _) (by positivity)
        _ = 4 * P * (1 / 2 : ℝ) ^ r := one_mul _
    have hsplit : (lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁ -
        (lamG⁻¹) ^ r * latV m₂ n₂ - q0V =
        ((lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁) -
        ((lamG⁻¹) ^ r * latV m₂ n₂ + q0V) := by ring
    rw [hsplit]
    have htri := le_trans (abs_sub _ _) (add_le_add h1 hl2v')
    nlinarith only [htri, hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  -- Segment 4 error: `≤ 18 * P * (1/2)^r`
  have hS4 : |birkhoffRoof (3 * kS) (lamG ^ (4 * r + mS) * uS)
      ((lamG⁻¹) ^ (4 * r + mS) * pU 1) - (kS : ℝ) * (3 + Real.sqrt 2 / 25)| ≤
      18 * P * (1 / 2 : ℝ) ^ r := by
    obtain ⟨m1t, n1t, h1tu, h1tv⟩ := lat_pow_cat (3 * r + mS) m₁ n₁
    obtain ⟨m2r, n2r, h2ru, h2rv⟩ := lat_pow_cat r m₂ n₂
    have hper : birkhoffRoof (3 * kS) (lamG ^ (4 * r + mS) * uS)
        ((lamG⁻¹) ^ (4 * r + mS) * pU 1) =
        birkhoffRoof (3 * kS)
          (lamG ^ (4 * r + mS) * uS - lamG ^ (3 * r + mS) * latU m₁ n₁ - lamG ^ r * latU m₂ n₂)
          ((lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁ -
            (lamG⁻¹) ^ r * latV m₂ n₂) := by
      have haddU : latU (m1t + m2r) (n1t + n2r) = latU m1t n1t + latU m2r n2r := by
        unfold latU; push_cast; ring
      have haddV : latV (m1t + m2r) (n1t + n2r) = latV m1t n1t + latV m2r n2r := by
        unfold latV; push_cast; ring
      conv_rhs =>
        rw [← birkhoffRoof_periodic (3 * kS) _ _ (m1t + m2r) (n1t + n2r),
          haddU, haddV, ← h1tu, ← h2ru, ← h1tv, ← h2rv]
      congr 1 <;> ring
    rw [hper, ← birkhoffRoof_q0 kS]
    have h := birkhoffRoof_sub_le (3 * kS)
      (lamG ^ (4 * r + mS) * uS - lamG ^ (3 * r + mS) * latU m₁ n₁ - lamG ^ r * latU m₂ n₂)
      ((lamG⁻¹) ^ (4 * r + mS) * pU 1 - (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁ -
        (lamG⁻¹) ^ r * latV m₂ n₂) q0U q0V
      (|du3|) (7 * P * (1 / 2 : ℝ) ^ r) ?_ hv4_bd (by positivity) (by positivity)
    · linarith
    · have heq : lamG ^ (4 * r + mS) * uS - lamG ^ (3 * r + mS) * latU m₁ n₁ -
          lamG ^ r * latU m₂ n₂ - q0U = (lamG⁻¹) ^ (3 * kS) * du3 := by
        dsimp only [uS, du2]
        have ha : lamG ^ (4 * r + mS) * ((lamG⁻¹) ^ r * latU m₁ n₁) =
            lamG ^ (3 * r + mS) * latU m₁ n₁ := by
          rw [show 4 * r + mS = (3 * r + mS) + r by omega, pow_add, mul_assoc,
            ← mul_assoc (lamG ^ r) ((lamG⁻¹) ^ r), ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hb : lamG ^ (4 * r + mS) * ((lamG⁻¹) ^ (2 * r + mS) *
            ((lamG⁻¹) ^ (2 * r) * q0U + (lamG⁻¹) ^ r * latU m₂ n₂)) =
            q0U + lamG ^ r * latU m₂ n₂ := by
          have hb0 : lamG ^ (4 * r + mS) * (lamG⁻¹) ^ (2 * r + mS) = lamG ^ (2 * r) := by
            rw [show 4 * r + mS = 2 * r + (2 * r + mS) by omega, pow_add, mul_assoc,
              ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, mul_one]
          rw [← mul_assoc, hb0, mul_add, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul, two_mul, pow_add, mul_assoc,
            ← mul_assoc (lamG ^ r) ((lamG⁻¹) ^ r), ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hc : lamG ^ (4 * r + mS) * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3) =
            (lamG⁻¹) ^ (3 * kS) * du3 := by
          conv_lhs => arg 2; rw [pow_add]
          rw [← mul_assoc, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        rw [mul_add, mul_add, ha, hb, hc]; ring
      rw [heq, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
  -- Segment 5 error: `≤ 14 * P * (1/2)^r`
  have hS5 : |birkhoffRoof (2 * r) (lamG ^ (4 * r + mS + 3 * kS) * uS)
      ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1) -
      birkhoffRoof (2 * r) (q0U + du3) q0V| ≤ 14 * P * (1 / 2 : ℝ) ^ r := by
    obtain ⟨m1q, n1q, h1qu, h1qv⟩ := lat_pow_cat (3 * r + mS + 3 * kS) m₁ n₁
    obtain ⟨m2q, n2q, h2qu, h2qv⟩ := lat_pow_cat (r + 3 * kS) m₂ n₂
    obtain ⟨mq, nq, hqu, hqv⟩ := q0_cat_3k kS
    set u5 := lamG ^ (4 * r + mS + 3 * kS) * uS - lamG ^ (3 * r + mS + 3 * kS) * latU m₁ n₁ -
      lamG ^ (r + 3 * kS) * latU m₂ n₂ - latU mq nq
    set v5 := (lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1 -
      (lamG⁻¹) ^ (3 * r + mS + 3 * kS) * latV m₁ n₁ -
      (lamG⁻¹) ^ (r + 3 * kS) * latV m₂ n₂ - latV mq nq
    have hper : birkhoffRoof (2 * r) (lamG ^ (4 * r + mS + 3 * kS) * uS)
        ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1) = birkhoffRoof (2 * r) u5 v5 := by
      have haddU : latU (m1q + m2q + mq) (n1q + n2q + nq) =
          latU m1q n1q + latU m2q n2q + latU mq nq := by unfold latU; push_cast; ring
      have haddV : latV (m1q + m2q + mq) (n1q + n2q + nq) =
          latV m1q n1q + latV m2q n2q + latV mq nq := by unfold latV; push_cast; ring
      conv_rhs =>
        rw [← birkhoffRoof_periodic (2 * r) _ _ (m1q + m2q + mq) (n1q + n2q + nq),
          haddU, haddV, ← h1qu, ← h2qu, ← h1qv, ← h2qv]
      dsimp only [u5, v5]
      congr 1 <;> ring
    rw [hper]
    have hu5_eq : u5 = q0U + du3 := by
      dsimp only [u5, uS, du2]
      have ha : lamG ^ (4 * r + mS + 3 * kS) * ((lamG⁻¹) ^ r * latU m₁ n₁) =
          lamG ^ (3 * r + mS + 3 * kS) * latU m₁ n₁ := by
        rw [show 4 * r + mS + 3 * kS = (3 * r + mS + 3 * kS) + r by omega, pow_add, mul_assoc,
          ← mul_assoc (lamG ^ r) ((lamG⁻¹) ^ r), ← mul_pow,
          mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
      have hb : lamG ^ (4 * r + mS + 3 * kS) * ((lamG⁻¹) ^ (2 * r + mS) *
          ((lamG⁻¹) ^ (2 * r) * q0U + (lamG⁻¹) ^ r * latU m₂ n₂)) =
          lamG ^ (3 * kS) * q0U + lamG ^ (r + 3 * kS) * latU m₂ n₂ := by
        have hb0 : lamG ^ (4 * r + mS + 3 * kS) * (lamG⁻¹) ^ (2 * r + mS) =
            lamG ^ (2 * r + 3 * kS) := by
          rw [show 4 * r + mS + 3 * kS = (2 * r + 3 * kS) + (2 * r + mS) by omega,
            pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, mul_one]
        rw [← mul_assoc, hb0, mul_add]
        have hb1 : lamG ^ (2 * r + 3 * kS) * ((lamG⁻¹) ^ (2 * r) * q0U) =
            lamG ^ (3 * kS) * q0U := by
          rw [show 2 * r + 3 * kS = 3 * kS + 2 * r by omega, pow_add, mul_assoc,
            ← mul_assoc (lamG ^ (2 * r)), ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        have hb2 : lamG ^ (2 * r + 3 * kS) * ((lamG⁻¹) ^ r * latU m₂ n₂) =
            lamG ^ (r + 3 * kS) * latU m₂ n₂ := by
          rw [show 2 * r + 3 * kS = (r + 3 * kS) + r by omega, pow_add, mul_assoc,
            ← mul_assoc (lamG ^ r), ← mul_pow,
            mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
        rw [hb1, hb2]
      have hc : lamG ^ (4 * r + mS + 3 * kS) * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3) = du3 := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
      rw [mul_add, mul_add, ha, hb, hc, hqu]; ring
    have hv5_bd : |v5 - q0V| ≤ 7 * P * (1 / 2 : ℝ) ^ r := by
      have heq : v5 - q0V =
          (lamG⁻¹) ^ (3 * kS) * ((lamG⁻¹) ^ (4 * r + mS) * pU 1 -
            (lamG⁻¹) ^ (3 * r + mS) * latV m₁ n₁ - (lamG⁻¹) ^ r * latV m₂ n₂ - q0V) := by
        dsimp only [v5]
        have hlat : latV mq nq = (lamG⁻¹) ^ (3 * kS) * q0V - q0V := by linarith [hqv]
        rw [hlat, pow_add, pow_add, pow_add]; ring
      rw [heq, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      calc (lamG⁻¹) ^ (3 * kS) * _ ≤ 1 * (7 * P * (1 / 2 : ℝ) ^ r) :=
            mul_le_mul (hpow_le_one _) hv4_bd (abs_nonneg _) (by positivity)
        _ = 7 * P * (1 / 2 : ℝ) ^ r := one_mul _
    have h := birkhoffRoof_sub_le (2 * r) u5 v5 (q0U + du3) q0V 0 (7 * P * (1 / 2 : ℝ) ^ r)
      (by rw [hu5_eq, sub_self, abs_zero]; simp) hv5_bd le_rfl (by positivity)
    linarith
  have htotal : birkhoffRoof N uS (pU 1) -
      (Bconst + (mS : ℝ) + (kS : ℝ) * (3 + Real.sqrt 2 / 25)) =
      (birkhoffRoof (2 * r) uS (pU 1) -
        birkhoffRoof (2 * r) ((lamG⁻¹) ^ r * latU m₁ n₁) (pU 1)) +
      (birkhoffRoof mS (lamG ^ (2 * r) * uS) ((lamG⁻¹) ^ (2 * r) * pU 1) - (mS : ℝ)) +
      (birkhoffRoof (2 * r) (lamG ^ (2 * r + mS) * uS) ((lamG⁻¹) ^ (2 * r + mS) * pU 1) -
        birkhoffRoof (2 * r) du2 0) +
      (birkhoffRoof (3 * kS) (lamG ^ (4 * r + mS) * uS) ((lamG⁻¹) ^ (4 * r + mS) * pU 1) -
        (kS : ℝ) * (3 + Real.sqrt 2 / 25)) +
      (birkhoffRoof (2 * r) (lamG ^ (4 * r + mS + 3 * kS) * uS)
        ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1) -
        birkhoffRoof (2 * r) (q0U + du3) q0V) := by
    rw [hsplitN]; dsimp only [Bconst]; ring
  rw [htotal]
  have htri := le_trans (abs_add_le _ _)
    (add_le_add (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
      (add_le_add (le_trans (abs_add_le _ _) (add_le_add hS1 hS2)) hS3)) hS4)) hS5)
  linarith only [htri]

lemma mixing_end_bounds (pU pV : E3) (r mS kS : ℕ) (m₁ n₁ m₂ n₂ m₃ n₃ : ℤ)
    (P t : ℝ) (hP1 : 1 ≤ P) (hpu1 : |pU 1| ≤ P)
    (hl1v' : |latV m₁ n₁| ≤ 3) (hl2v : |-(lamG ^ r * q0V) - latV m₂ n₂| ≤ 3)
    (hl3v : |-(lamG ^ r * pV 1) - latV m₃ n₃| ≤ 3) :
    let du2 := (lamG⁻¹) ^ (2 * r) * q0U + (lamG⁻¹) ^ r * latU m₂ n₂
    let du3 := (lamG⁻¹) ^ (2 * r) * pV 0 + (lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U)
    let uS := (lamG⁻¹) ^ r * latU m₁ n₁ + (lamG⁻¹) ^ (2 * r + mS) * du2 +
      (lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3
    let p := mkE3 uS (pU 1) (pU 2)
    let N := 6 * r + mS + 3 * kS
    ∃ mTot nTot : ℤ,
      (deckAct mTot nTot (N : ℤ) (flowShift t p)) 0 = pV 0 ∧
      |(deckAct mTot nTot (N : ℤ) (flowShift t p)) 1 - pV 1| ≤ 13 * P * (1 / 2 : ℝ) ^ r := by
  intro du2 du3 uS p N
  have hPpos : 0 < P := by linarith
  have hpow_le_one : ∀ a : ℕ, (lamG⁻¹) ^ a ≤ 1 := fun a =>
    pow_le_one₀ (le_of_lt lamG_inv_pos) (le_of_lt (lt_trans lamG_inv_lt_half (by norm_num)))
  have hlam_r : (lamG⁻¹) ^ r ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) r
  have hlam_2r : (lamG⁻¹) ^ (2 * r) ≤ (1 / 2 : ℝ) ^ r := by
    calc (lamG⁻¹) ^ (2 * r) = (lamG⁻¹) ^ r * (lamG⁻¹) ^ r := by rw [two_mul, pow_add]
      _ ≤ (lamG⁻¹) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (hpow_le_one r) (pow_nonneg (le_of_lt lamG_inv_pos) r)
      _ = (lamG⁻¹) ^ r := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ r := hlam_r
  have hq0V_abs : |q0V| ≤ 1 := by unfold q0V; norm_num
  obtain ⟨m1e, n1e, h1eu, h1ev⟩ := lat_pow_cat (5 * r + mS + 3 * kS) m₁ n₁
  obtain ⟨m2e, n2e, h2eu, h2ev⟩ := lat_pow_cat (3 * r + 3 * kS) m₂ n₂
  obtain ⟨mq, nq, hqu, hqv⟩ := q0_cat_3k kS
  obtain ⟨mqe, nqe, hqeu, hqev⟩ := lat_pow_cat (2 * r) mq nq
  obtain ⟨m3e, n3e, h3eu, h3ev⟩ := lat_pow_cat r m₃ n₃
  refine ⟨-(m1e + m2e + mqe + m3e), -(n1e + n2e + nqe + n3e), ?_, ?_⟩
  · have hlatU_tot : latU (-(m1e + m2e + mqe + m3e)) (-(n1e + n2e + nqe + n3e)) =
        -(lamG ^ (5 * r + mS + 3 * kS) * latU m₁ n₁ + lamG ^ (3 * r + 3 * kS) * latU m₂ n₂ +
          lamG ^ (2 * r) * latU mq nq + lamG ^ r * latU m₃ n₃) := by
      have : latU (-(m1e + m2e + mqe + m3e)) (-(n1e + n2e + nqe + n3e)) =
          -(latU m1e n1e + latU m2e n2e + latU mqe nqe + latU m3e n3e) := by
        unfold latU; push_cast; ring
      rw [this, ← h1eu, ← h2eu, ← hqeu, ← h3eu]
    dsimp only [deckAct, transFun, mkE3_zero]
    rw [tauPow_zero_coord, zpow_natCast, hlatU_tot]
    simp only [flowShift, p, mkE3_zero]
    dsimp only [uS, du2, du3]
    have ha : lamG ^ N * ((lamG⁻¹) ^ r * latU m₁ n₁) =
        lamG ^ (5 * r + mS + 3 * kS) * latU m₁ n₁ := by
      rw [show N = (5 * r + mS + 3 * kS) + r by omega, pow_add, mul_assoc,
        ← mul_assoc (lamG ^ r), ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
    have hb : lamG ^ N * ((lamG⁻¹) ^ (2 * r + mS) *
        ((lamG⁻¹) ^ (2 * r) * q0U + (lamG⁻¹) ^ r * latU m₂ n₂)) =
        lamG ^ (2 * r) * (q0U + latU mq nq) + lamG ^ (3 * r + 3 * kS) * latU m₂ n₂ := by
      have hb0 : lamG ^ N * (lamG⁻¹) ^ (2 * r + mS) = lamG ^ (4 * r + 3 * kS) := by
        rw [show N = (4 * r + 3 * kS) + (2 * r + mS) by omega, pow_add, mul_assoc,
          ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, mul_one]
      rw [← mul_assoc, hb0, mul_add]
      have hb1 : lamG ^ (4 * r + 3 * kS) * ((lamG⁻¹) ^ (2 * r) * q0U) =
          lamG ^ (2 * r) * (q0U + latU mq nq) := by
        rw [show 4 * r + 3 * kS = (2 * r + 3 * kS) + 2 * r by omega, pow_add, mul_assoc,
          ← mul_assoc (lamG ^ (2 * r)), ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul,
          pow_add, mul_assoc, hqu]
      have hb2 : lamG ^ (4 * r + 3 * kS) * ((lamG⁻¹) ^ r * latU m₂ n₂) =
          lamG ^ (3 * r + 3 * kS) * latU m₂ n₂ := by
        rw [show 4 * r + 3 * kS = (3 * r + 3 * kS) + r by omega, pow_add, mul_assoc,
          ← mul_assoc (lamG ^ r), ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
      rw [hb1, hb2]
    have hc : lamG ^ N * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) *
        ((lamG⁻¹) ^ (2 * r) * pV 0 + (lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U))) =
        pV 0 + lamG ^ r * latU m₃ n₃ - lamG ^ (2 * r) * q0U := by
      have hc0 : lamG ^ N * (lamG⁻¹) ^ (4 * r + mS + 3 * kS) = lamG ^ (2 * r) := by
        rw [show N = 2 * r + (4 * r + mS + 3 * kS) by omega, pow_add, mul_assoc,
          ← mul_pow, mul_inv_cancel₀ lamG_ne_zero, one_pow, mul_one]
      rw [← mul_assoc, hc0, mul_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul]
      have hc2 : lamG ^ (2 * r) * ((lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U)) =
          lamG ^ r * latU m₃ n₃ - lamG ^ (2 * r) * q0U := by
        rw [two_mul, pow_add, mul_assoc, ← mul_assoc (lamG ^ r) ((lamG⁻¹) ^ r), ← mul_pow,
          mul_inv_cancel₀ lamG_ne_zero, one_pow, one_mul, mul_sub, ← mul_assoc, ← pow_add,
          ← two_mul]
      rw [hc2]; ring
    rw [mul_add, mul_add, ha, hb, hc]; ring
  · have hlatV_tot : latV (-(m1e + m2e + mqe + m3e)) (-(n1e + n2e + nqe + n3e)) =
        -((lamG⁻¹) ^ (5 * r + mS + 3 * kS) * latV m₁ n₁ +
          (lamG⁻¹) ^ (3 * r + 3 * kS) * latV m₂ n₂ +
          (lamG⁻¹) ^ (2 * r) * latV mq nq + (lamG⁻¹) ^ r * latV m₃ n₃) := by
      have : latV (-(m1e + m2e + mqe + m3e)) (-(n1e + n2e + nqe + n3e)) =
          -(latV m1e n1e + latV m2e n2e + latV mqe nqe + latV m3e n3e) := by
        unfold latV; push_cast; ring
      rw [this, ← h1ev, ← h2ev, ← hqev, ← h3ev]
    dsimp only [deckAct, transFun, mkE3_one]
    rw [tauPow_one_coord, zpow_neg, zpow_natCast, ← inv_pow, hlatV_tot]
    simp only [flowShift, p, mkE3_one]
    have hl2v_abs : |(lamG⁻¹) ^ r * latV m₂ n₂| ≤ 4 := by
      have h1 : |(lamG⁻¹) ^ r * latV m₂ n₂ + q0V| ≤ 3 := by
        have : (lamG⁻¹) ^ r * latV m₂ n₂ + q0V =
            (lamG⁻¹) ^ r * (latV m₂ n₂ + lamG ^ r * q0V) := by
          rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ lamG_ne_zero, one_pow, one_mul]
        rw [this, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        have h2 : |latV m₂ n₂ + lamG ^ r * q0V| ≤ 3 := by
          have := hl2v; rw [show -(lamG ^ r * q0V) - latV m₂ n₂ = -(latV m₂ n₂ + lamG ^ r * q0V)
            by ring, abs_neg] at this; exact this
        calc (lamG⁻¹) ^ r * |latV m₂ n₂ + lamG ^ r * q0V| ≤ 1 * 3 :=
              mul_le_mul (hpow_le_one r) h2 (abs_nonneg _) (by norm_num)
          _ = 3 := one_mul _
      have := abs_add_le ((lamG⁻¹) ^ r * latV m₂ n₂ + q0V) (-q0V)
      rw [add_neg_cancel_right, abs_neg] at this
      linarith [h1, hq0V_abs]
    have hl3v_err : |(lamG⁻¹) ^ r * latV m₃ n₃ + pV 1| ≤ 3 * (1 / 2 : ℝ) ^ r := by
      have : (lamG⁻¹) ^ r * latV m₃ n₃ + pV 1 =
          (lamG⁻¹) ^ r * (latV m₃ n₃ + lamG ^ r * pV 1) := by
        rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ lamG_ne_zero, one_pow, one_mul]
      rw [this, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      have h2 : |latV m₃ n₃ + lamG ^ r * pV 1| ≤ 3 := by
        have := hl3v; rw [show -(lamG ^ r * pV 1) - latV m₃ n₃ = -(latV m₃ n₃ + lamG ^ r * pV 1)
          by ring, abs_neg] at this; exact this
      simpa [mul_comm] using mul_le_mul hlam_r h2 (abs_nonneg _) (by positivity)
    have hq1_split : (lamG⁻¹) ^ N * pU 1 +
        -((lamG⁻¹) ^ (5 * r + mS + 3 * kS) * latV m₁ n₁ +
          (lamG⁻¹) ^ (3 * r + 3 * kS) * latV m₂ n₂ +
          (lamG⁻¹) ^ (2 * r) * latV mq nq + (lamG⁻¹) ^ r * latV m₃ n₃) - pV 1 =
        (lamG⁻¹) ^ (2 * r) * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1 -
          (lamG⁻¹) ^ (3 * r + mS + 3 * kS) * latV m₁ n₁ -
          (lamG⁻¹) ^ (3 * kS) * ((lamG⁻¹) ^ r * latV m₂ n₂) - latV mq nq) -
        ((lamG⁻¹) ^ r * latV m₃ n₃ + pV 1) := by
      have hN : N = 2 * r + (4 * r + mS + 3 * kS) := by omega
      have h5 : 5 * r + mS + 3 * kS = 2 * r + (3 * r + mS + 3 * kS) := by omega
      have h3 : 3 * r + 3 * kS = 2 * r + (3 * kS + r) := by omega
      rw [hN, h5, h3, pow_add, pow_add, pow_add, pow_add]; ring
    rw [hq1_split]
    have hlatmq : |latV mq nq| ≤ 2 := by
      have : latV mq nq = (lamG⁻¹) ^ (3 * kS) * q0V - q0V := by linarith [hqv]
      rw [this]
      calc |(lamG⁻¹) ^ (3 * kS) * q0V - q0V|
          ≤ |(lamG⁻¹) ^ (3 * kS) * q0V| + |q0V| := abs_sub _ _
        _ = (lamG⁻¹) ^ (3 * kS) * |q0V| + |q0V| := by
            rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        _ ≤ 1 * 1 + 1 := by gcongr; exact hpow_le_one _
        _ = 2 := by norm_num
    have hinner : |(lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1 -
        (lamG⁻¹) ^ (3 * r + mS + 3 * kS) * latV m₁ n₁ -
        (lamG⁻¹) ^ (3 * kS) * ((lamG⁻¹) ^ r * latV m₂ n₂) - latV mq nq| ≤ 10 * P := by
      have t1 : |(lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1| ≤ P := by
        rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        calc _ ≤ 1 * P := mul_le_mul (hpow_le_one _) hpu1 (abs_nonneg _) (by positivity)
          _ = P := one_mul _
      have t2 : |(lamG⁻¹) ^ (3 * r + mS + 3 * kS) * latV m₁ n₁| ≤ 3 := by
        rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        calc _ ≤ 1 * 3 := mul_le_mul (hpow_le_one _) hl1v' (abs_nonneg _) (by norm_num)
          _ = 3 := one_mul _
      have t3 : |(lamG⁻¹) ^ (3 * kS) * ((lamG⁻¹) ^ r * latV m₂ n₂)| ≤ 4 := by
        rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        calc _ ≤ 1 * 4 := mul_le_mul (hpow_le_one _) hl2v_abs (abs_nonneg _) (by norm_num)
          _ = 4 := one_mul _
      have htri := le_trans (abs_sub _ _)
        (add_le_add (le_trans (abs_sub _ _) (add_le_add (le_trans (abs_sub _ _)
          (add_le_add t1 t2)) t3)) hlatmq)
      linarith only [htri, hP1]
    have hfront : |(lamG⁻¹) ^ (2 * r) * ((lamG⁻¹) ^ (4 * r + mS + 3 * kS) * pU 1 -
        (lamG⁻¹) ^ (3 * r + mS + 3 * kS) * latV m₁ n₁ -
        (lamG⁻¹) ^ (3 * kS) * ((lamG⁻¹) ^ r * latV m₂ n₂) - latV mq nq)| ≤
        10 * P * (1 / 2 : ℝ) ^ r := by
      rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
      calc _ ≤ (1 / 2 : ℝ) ^ r * (10 * P) :=
            mul_le_mul hlam_2r hinner (abs_nonneg _) (by positivity)
        _ = 10 * P * (1 / 2 : ℝ) ^ r := by ring
    have htri := le_trans (abs_sub _ _) (add_le_add hfront hl3v_err)
    nlinarith only [htri, hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]

lemma isTopologicallyMixing_mrFlow : OMA.S_mo_278325.IsTopologicallyMixing mrFlow := by
  intro U V hU hUne hV hVne
  rcases hUne with ⟨xU, hxU⟩
  rcases hVne with ⟨xV, hxV⟩
  obtain ⟨pU, rfl⟩ := surjective_proj xU
  obtain ⟨pV, rfl⟩ := surjective_proj xV
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_proj) pU hxU
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.isOpen_iff.mp (hV.preimage continuous_proj) pV hxV
  set δ : ℝ := min (min δ₁ δ₂) (1 / 16)
  have hδpos : 0 < δ := lt_min (lt_min hδ₁pos hδ₂pos) (by norm_num)
  have hδle16 : δ ≤ 1 / 16 := min_le_right _ _
  have hUball : ∀ p ∈ Metric.ball pU δ, proj p ∈ U := fun p hp =>
    hδ₁ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hp)
  have hVball : ∀ q ∈ Metric.ball pV δ, proj q ∈ V := fun q hq =>
    hδ₂ (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hq)
  set P : ℝ := |pU 0| + |pU 1| + |pV 0| + |pV 1| + 1
  have hPpos : 0 < P := by positivity
  have hP1 : 1 ≤ P := by
    dsimp only [P]
    linarith [abs_nonneg (pU 0), abs_nonneg (pU 1), abs_nonneg (pV 0), abs_nonneg (pV 1)]
  have hpu1 : |pU 1| ≤ P := by
    dsimp only [P]; linarith [abs_nonneg (pU 0), abs_nonneg (pV 0), abs_nonneg (pV 1)]
  have hpv0 : |pV 0| ≤ P := by
    dsimp only [P]; linarith [abs_nonneg (pU 0), abs_nonneg (pU 1), abs_nonneg (pV 1)]
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / (400 * P) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hr_err : 100 * P * (1 / 2 : ℝ) ^ r < δ / 4 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 400 * P by positivity)).mp hr; linarith
  have hpow_le_one : ∀ a : ℕ, (lamG⁻¹) ^ a ≤ 1 := fun a =>
    pow_le_one₀ (le_of_lt lamG_inv_pos) (le_of_lt (lt_trans lamG_inv_lt_half (by norm_num)))
  have hlam_r : (lamG⁻¹) ^ r ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_left₀ (le_of_lt lamG_inv_pos) (le_of_lt lamG_inv_lt_half) r
  have hlam_2r : (lamG⁻¹) ^ (2 * r) ≤ (1 / 2 : ℝ) ^ r := by
    calc (lamG⁻¹) ^ (2 * r) = (lamG⁻¹) ^ r * (lamG⁻¹) ^ r := by rw [two_mul, pow_add]
      _ ≤ (lamG⁻¹) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (hpow_le_one r) (pow_nonneg (le_of_lt lamG_inv_pos) r)
      _ = (lamG⁻¹) ^ r := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ r := hlam_r
  obtain ⟨m₁, n₁, hl1u, hl1v⟩ := exists_lat_near (lamG ^ r * pU 0) 0
  obtain ⟨m₂, n₂, hl2u, hl2v⟩ := exists_lat_near 0 (-(lamG ^ r * q0V))
  obtain ⟨m₃, n₃, hl3u, hl3v⟩ := exists_lat_near (lamG ^ r * q0U) (-(lamG ^ r * pV 1))
  have hl1v' : |latV m₁ n₁| ≤ 3 := by simpa [abs_neg] using hl1v
  have hl2u' : |latU m₂ n₂| ≤ 3 := by simpa [abs_neg] using hl2u
  set du2 : ℝ := (lamG⁻¹) ^ (2 * r) * q0U + (lamG⁻¹) ^ r * latU m₂ n₂
  set du3 : ℝ := (lamG⁻¹) ^ (2 * r) * pV 0 + (lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U)
  have hq0U_abs : |q0U| ≤ 1 := by
    rw [abs_of_pos (by unfold q0U; linarith [phiG_gt_one])]; unfold q0U; linarith [phiG_lt_two]
  have hdu2_le : |du2| ≤ 4 * (1 / 2 : ℝ) ^ r := by
    calc |du2|
        ≤ |(lamG⁻¹) ^ (2 * r) * q0U| + |(lamG⁻¹) ^ r * latU m₂ n₂| := abs_add_le _ _
      _ = (lamG⁻¹) ^ (2 * r) * |q0U| + (lamG⁻¹) ^ r * |latU m₂ n₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _),
            abs_of_pos (pow_pos lamG_inv_pos _)]
      _ ≤ (1 / 2 : ℝ) ^ r * 1 + (1 / 2 : ℝ) ^ r * 3 := by gcongr
      _ = 4 * (1 / 2 : ℝ) ^ r := by ring
  have hdu3_le : |du3| ≤ 4 * P * (1 / 2 : ℝ) ^ r := by
    have hl3u' : |latU m₃ n₃ - lamG ^ r * q0U| ≤ 3 := by rw [abs_sub_comm]; exact hl3u
    calc |du3|
        ≤ |(lamG⁻¹) ^ (2 * r) * pV 0| +
            |(lamG⁻¹) ^ r * (latU m₃ n₃ - lamG ^ r * q0U)| := abs_add_le _ _
      _ = (lamG⁻¹) ^ (2 * r) * |pV 0| +
            (lamG⁻¹) ^ r * |latU m₃ n₃ - lamG ^ r * q0U| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _),
            abs_of_pos (pow_pos lamG_inv_pos _)]
      _ ≤ (1 / 2 : ℝ) ^ r * P + (1 / 2 : ℝ) ^ r * 3 := by gcongr
      _ ≤ 4 * P * (1 / 2 : ℝ) ^ r := by
          nlinarith only [hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  have hdu23 : |du2| + |du3| ≤ 8 * P * (1 / 2 : ℝ) ^ r := by
    nlinarith only [hdu2_le, hdu3_le, hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  set Bconst : ℝ :=
    birkhoffRoof (2 * r) ((lamG⁻¹) ^ r * latU m₁ n₁) (pU 1) +
    birkhoffRoof (2 * r) du2 0 +
    birkhoffRoof (2 * r) (q0U + du3) q0V
  obtain ⟨K, hK⟩ := exists_mod_one_approx (δ / 4) (by linarith)
  refine ⟨Bconst + pV 2 - pU 2 + (K : ℝ) * (3 + Real.sqrt 2 / 25) + 10, fun t ht => ?_⟩
  set y : ℝ := t + pU 2 - pV 2 - Bconst
  obtain ⟨kS, hkS_le, zS, hzS⟩ := hK y
  have hzS_nn : 0 ≤ zS := by
    have h1 : (K : ℝ) * (3 + Real.sqrt 2 / 25) + 10 ≤ y := by dsimp only [y]; linarith
    have h2 : (kS : ℝ) * (3 + Real.sqrt 2 / 25) ≤ (K : ℝ) * (3 + Real.sqrt 2 / 25) := by gcongr
    have h3 : (0 : ℝ) < (zS : ℝ) := by linarith [(abs_lt.mp hzS).2]
    exact_mod_cast le_of_lt h3
  obtain ⟨mS, hmS⟩ := Int.eq_ofNat_of_zero_le hzS_nn
  have hmS_R : (zS : ℝ) = (mS : ℝ) := by exact_mod_cast hmS
  set N : ℕ := 6 * r + mS + 3 * kS
  set uS : ℝ := (lamG⁻¹) ^ r * latU m₁ n₁ + (lamG⁻¹) ^ (2 * r + mS) * du2 +
    (lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3
  set p : E3 := mkE3 uS (pU 1) (pU 2)
  have hp_ball : p ∈ Metric.ball pU δ := by
    rw [Metric.mem_ball]
    have hu_diff : |uS - pU 0| ≤ 11 * P * (1 / 2 : ℝ) ^ r := by
      have h1 : |(lamG⁻¹) ^ r * latU m₁ n₁ - pU 0| ≤ 3 * (1 / 2 : ℝ) ^ r := by
        have : (lamG⁻¹) ^ r * latU m₁ n₁ - pU 0 =
            (lamG⁻¹) ^ r * (latU m₁ n₁ - lamG ^ r * pU 0) := by
          rw [mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ lamG_ne_zero, one_pow, one_mul]
        rw [this, abs_mul, abs_of_pos (pow_pos lamG_inv_pos _), abs_sub_comm]
        simpa [mul_comm] using mul_le_mul hlam_r hl1u (abs_nonneg _) (by positivity)
      have h2 : |(lamG⁻¹) ^ (2 * r + mS) * du2| ≤ |du2| := by
        rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        calc (lamG⁻¹) ^ (2 * r + mS) * |du2| ≤ 1 * |du2| :=
              mul_le_mul_of_nonneg_right (hpow_le_one _) (abs_nonneg _)
          _ = |du2| := one_mul _
      have h3 : |(lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3| ≤ |du3| := by
        rw [abs_mul, abs_of_pos (pow_pos lamG_inv_pos _)]
        calc (lamG⁻¹) ^ (4 * r + mS + 3 * kS) * |du3| ≤ 1 * |du3| :=
              mul_le_mul_of_nonneg_right (hpow_le_one _) (abs_nonneg _)
          _ = |du3| := one_mul _
      have hsplit : uS - pU 0 = ((lamG⁻¹) ^ r * latU m₁ n₁ - pU 0) +
          ((lamG⁻¹) ^ (2 * r + mS) * du2 + (lamG⁻¹) ^ (4 * r + mS + 3 * kS) * du3) := by
        dsimp only [uS]; ring
      rw [hsplit]
      have htri := le_trans (abs_add_le _ _)
        (add_le_add h1 (le_trans (abs_add_le _ _) (add_le_add h2 h3)))
      nlinarith only [htri, hdu23, hP1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
    calc dist p pU ≤ |p 0 - pU 0| + |p 1 - pU 1| + |p 2 - pU 2| := dist_le_sum_abs _ _
      _ = |uS - pU 0| := by simp [p]
      _ ≤ 11 * P * (1 / 2 : ℝ) ^ r := hu_diff
      _ < δ := by nlinarith only [hr_err, hPpos, hδpos,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  have hBirk_le := mixing_birkhoff_bound pU pV r mS kS m₁ n₁ m₂ n₂ m₃ n₃ P hP1 hpu1 hpv0
    hl1v' hl2u' hl2v hl3u
  have hBirk : |birkhoffRoof N uS (pU 1) -
      (Bconst + (mS : ℝ) + (kS : ℝ) * (3 + Real.sqrt 2 / 25))| < δ / 4 := by
    nlinarith only [hBirk_le, hr_err, hPpos, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  obtain ⟨mTot, nTot, hq0, hq1_le⟩ := mixing_end_bounds pU pV r mS kS m₁ n₁ m₂ n₂ m₃ n₃ P t
    hP1 hpu1 hl1v' hl2v hl3v
  set q : E3 := deckAct mTot nTot (N : ℤ) (flowShift t p)
  have hq1 : |q 1 - pV 1| < δ / 4 := by
    nlinarith only [hq1_le, hr_err, hPpos, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
  have hq2 : |q 2 - pV 2| < δ / 2 := by
    dsimp only [q, deckAct, transFun, mkE3_two]
    rw [tauPow_two_nat]
    simp only [flowShift, p, mkE3_zero, mkE3_one, mkE3_two]
    have heq : pU 2 + t - birkhoffRoof N uS (pU 1) - pV 2 =
        (y - (kS : ℝ) * (3 + Real.sqrt 2 / 25) - (zS : ℝ)) -
        (birkhoffRoof N uS (pU 1) -
          (Bconst + (mS : ℝ) + (kS : ℝ) * (3 + Real.sqrt 2 / 25))) := by
      dsimp only [y]; rw [hmS_R]; ring
    rw [heq]
    have := abs_sub (y - (kS : ℝ) * (3 + Real.sqrt 2 / 25) - (zS : ℝ))
      (birkhoffRoof N uS (pU 1) - (Bconst + (mS : ℝ) + (kS : ℝ) * (3 + Real.sqrt 2 / 25)))
    linarith only [this, hzS, hBirk]
  have hq_ball : q ∈ Metric.ball pV δ := by
    rw [Metric.mem_ball]
    calc dist q pV ≤ |q 0 - pV 0| + |q 1 - pV 1| + |q 2 - pV 2| := dist_le_sum_abs _ _
      _ = |q 1 - pV 1| + |q 2 - pV 2| := by rw [hq0, sub_self, abs_zero, zero_add]
      _ < δ / 4 + δ / 2 := add_lt_add hq1 hq2
      _ < δ := by linarith
  refine ⟨proj q, ⟨proj p, hUball p hp_ball, ?_⟩, hVball q hq_ball⟩
  rw [mrFlow_proj]
  exact (proj_deckAct mTot nTot (N : ℤ) (flowShift t p)).symm

/-! ### Stage 4: Smooth Bump Potential `φ`, Hölder Continuity, and final contradiction -/

/-- Center `pBump = (0, 0, 1/4)` strictly inside `[0, 103/100]` along the `0`-fiber. -/
noncomputable def pBump : E3 := mkE3 0 0 (1 / 4)

noncomputable def bumpE3 : ContDiffBump pBump where
  rIn := 1 / 32
  rOut := 1 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth potential `phiMr : Mr → ℝ` supported inside `proj '' B(pBump, 1/16)`. -/
noncomputable def phiMr (x : Mr) : ℝ := by
  classical
  exact if h : ∃ p ∈ Metric.ball pBump (1 / 8), proj p = x then bumpE3 (Classical.choose h) else 0

lemma phiMr_proj_of_mem_ball {p : E3} (hp : p ∈ Metric.ball pBump (1 / 8)) :
    phiMr (proj p) = bumpE3 p := by
  have hex : ∃ q ∈ Metric.ball pBump (1 / 8), proj q = proj p := ⟨p, hp, rfl⟩
  unfold phiMr
  rw [dif_pos hex]
  have hq := Classical.choose_spec hex
  rw [proj_injOn_ball pBump hq.1 hp hq.2]

lemma phiMr_eq_zero_of_not_mem {x : Mr} (hx : x ∉ proj '' Metric.closedBall pBump (1 / 16)) :
    phiMr x = 0 := by
  by_cases hex : ∃ p ∈ Metric.ball pBump (1 / 8), proj p = x
  · unfold phiMr
    rw [dif_pos hex]
    have hq := Classical.choose_spec hex
    have hnot : Classical.choose hex ∉ Metric.closedBall pBump (1 / 16) :=
      fun hm => hx ⟨Classical.choose hex, hm, hq.2⟩
    have hgt : (1 / 16 : ℝ) < dist (Classical.choose hex) pBump :=
      not_le.mp (fun hle => hnot (Metric.mem_closedBall.mpr hle))
    exact bumpE3.zero_of_le_dist (show bumpE3.rOut ≤ dist (Classical.choose hex) pBump from
      le_of_lt hgt)
  · unfold phiMr
    rw [dif_neg hex]

lemma localChart_rep_apply (x : Mr) : localChart (rep x) x = rep x := by
  have h := localChart_apply_proj (p₀ := rep x)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
  rwa [proj_rep] at h

lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by simp

lemma contDiffAt_of_contMDiffAt_R_E3 {f : ℝ → E3} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 f t) : ContDiffAt ℝ 1 f t := by
  have h := (contMDiffAt_iff.mp hf).2
  change ContDiffWithinAt ℝ 1 f (Set.range (id : ℝ → ℝ)) t at h
  rw [Set.range_id, contDiffWithinAt_univ] at h
  exact h

lemma contDiffAt_of_contMDiffAt_R_R {f : ℝ → ℝ} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f t) : ContDiffAt ℝ 1 f t := by
  have h := (contMDiffAt_iff.mp hf).2
  change ContDiffWithinAt ℝ 1 f (Set.range (id : ℝ → ℝ)) t at h
  rw [Set.range_id, contDiffWithinAt_univ] at h
  exact h

lemma isClosed_support_phiMr : IsClosed (proj '' Metric.closedBall pBump (1 / 16)) :=
  ((isCompact_closedBall pBump (1 / 16)).image continuous_proj).isClosed

lemma contMDiff_phiMr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ phiMr := by
  intro x₀
  rw [contMDiffAt_iff]
  by_cases hx : x₀ ∈ proj '' Metric.ball pBump (1 / 8)
  · rcases hx with ⟨q, hq, rfl⟩
    have hrel : deckRel (rep (proj q)) q := Quotient.exact (proj_rep (proj q))
    rcases hrel with ⟨m, n, k, hq_eq⟩
    have hopen : IsOpen ((deckAct m n k) ⁻¹' Metric.ball pBump (1 / 8)) :=
      Metric.isOpen_ball.preimage (continuous_deckAct m n k)
    have hmem : rep (proj q) ∈ (deckAct m n k) ⁻¹' Metric.ball pBump (1 / 8) := by
      rw [Set.mem_preimage, ← hq_eq]; exact hq
    have hev : (fun w : E3 => phiMr (proj w)) =ᶠ[𝓝 (rep (proj q))]
        (fun w : E3 => bumpE3 (deckAct m n k w)) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
      dsimp only
      have hw' : deckAct m n k w ∈ Metric.ball pBump (1 / 8) := hw
      rw [← proj_deckAct m n k w, phiMr_proj_of_mem_ball hw']
    have hcd : ContDiffAt ℝ ∞ (fun w : E3 => phiMr (proj w)) (rep (proj q)) :=
      (bumpE3.contDiff.comp (contDiff_deckAct m n k)).contDiffAt.congr_of_eventuallyEq hev
    have hcont : ContinuousAt phiMr (proj q) := by
      have hopen_img : IsOpen (proj '' Metric.ball pBump (1 / 8)) :=
        isOpenMap_proj _ Metric.isOpen_ball
      have hcont_c : ContinuousAt (fun x => bumpE3 (localChart pBump x)) (proj q) :=
        (bumpE3.contDiff (n := (⊤ : ℕ∞))).continuous.continuousAt.comp
          ((localChart pBump).continuousAt (by rw [localChart_source]; exact ⟨q, hq, rfl⟩))
      refine hcont_c.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, hopen_img.mem_nhds ⟨q, hq, rfl⟩, fun x hx' => ?_⟩)
      rcases hx' with ⟨p, hp, rfl⟩
      dsimp only
      rw [localChart_apply_proj hp, phiMr_proj_of_mem_ball hp]
    refine ⟨hcont, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun w : E3 => phiMr (proj w)) (Set.range (𝓡 3))
      (localChart (rep (proj q)) (proj q))
    rw [localChart_rep_apply]
    exact hcd.contDiffWithinAt
  · have hnot : x₀ ∉ proj '' Metric.closedBall pBump (1 / 16) := fun ⟨q, hq, hqx⟩ =>
      hx ⟨q, Metric.closedBall_subset_ball (by norm_num) hq, hqx⟩
    have hopenU : IsOpen (proj '' Metric.closedBall pBump (1 / 16))ᶜ :=
      isClosed_support_phiMr.isOpen_compl
    have hevM : phiMr =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, hopenU.mem_nhds hnot, fun x hx' => phiMr_eq_zero_of_not_mem hx'⟩
    have hcont : ContinuousAt phiMr x₀ := continuousAt_const.congr hevM.symm
    have hevE : (fun w : E3 => phiMr (proj w)) =ᶠ[𝓝 (rep x₀)] fun _ => (0 : ℝ) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, (hopenU.preimage continuous_proj).mem_nhds (by simpa [proj_rep] using hnot),
          fun w hw => phiMr_eq_zero_of_not_mem hw⟩
    have hcd : ContDiffAt ℝ ∞ (fun w : E3 => phiMr (proj w)) (rep x₀) :=
      contDiffAt_const.congr_of_eventuallyEq hevE
    refine ⟨hcont, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun w : E3 => phiMr (proj w)) (Set.range (𝓡 3))
      (localChart (rep x₀) x₀)
    rw [localChart_rep_apply]
    exact hcd.contDiffWithinAt

lemma contMDiff_proj : ContMDiff (𝓡 3) (𝓡 3) ∞ proj := by
  intro p₀
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  have hrel : deckRel p₀ (rep (proj p₀)) := Quotient.exact (proj_rep (proj p₀)).symm
  rcases hrel with ⟨m, n, k, hrep⟩
  have hopen : IsOpen ((deckAct m n k) ⁻¹' Metric.ball (rep (proj p₀)) (1 / 8)) :=
    Metric.isOpen_ball.preimage (continuous_deckAct m n k)
  have hmem : p₀ ∈ (deckAct m n k) ⁻¹' Metric.ball (rep (proj p₀)) (1 / 8) := by
    simp only [Set.mem_preimage, ← hrep]; exact Metric.mem_ball_self (by norm_num)
  have hev : (fun w : E3 => localChart (rep (proj p₀)) (proj w)) =ᶠ[𝓝 p₀] deckAct m n k := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
    dsimp only
    have hw' : deckAct m n k w ∈ Metric.ball (rep (proj p₀)) (1 / 8) := hw
    rw [← proj_deckAct m n k w, localChart_apply_proj hw']
  have hcd := (contDiff_deckAct m n k).contDiffAt.congr_of_eventuallyEq hev
  exact hcd.contDiffWithinAt

lemma contMDiffAt_localChart (p₀ : E3) {y : E3} (hy : y ∈ Metric.ball p₀ (1 / 8)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (localChart p₀) (proj y) := by
  rw [contMDiffAt_iff]
  have hcont : ContinuousAt (localChart p₀) (proj y) :=
    (localChart p₀).continuousAt (by rw [localChart_source]; exact ⟨y, hy, rfl⟩)
  refine ⟨hcont, ?_⟩
  have hrel : deckRel (rep (proj y)) y := Quotient.exact (proj_rep (proj y))
  rcases hrel with ⟨m, n, k, hrep⟩
  have hopen : IsOpen ((deckAct m n k) ⁻¹' Metric.ball p₀ (1 / 8)) :=
    Metric.isOpen_ball.preimage (continuous_deckAct m n k)
  have hmem : rep (proj y) ∈ (deckAct m n k) ⁻¹' Metric.ball p₀ (1 / 8) := by
    rw [Set.mem_preimage, ← hrep]; exact hy
  have hev : (fun w : E3 => localChart p₀ (proj w)) =ᶠ[𝓝 (rep (proj y))] deckAct m n k := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
    dsimp only
    have hw' : deckAct m n k w ∈ Metric.ball p₀ (1 / 8) := hw
    rw [← proj_deckAct m n k w, localChart_apply_proj hw']
  have hcd := (contDiff_deckAct m n k).contDiffAt.congr_of_eventuallyEq hev
  change ContDiffWithinAt ℝ ∞ (fun w : E3 => localChart p₀ (proj w)) (Set.range (𝓡 3))
    (localChart (rep (proj y)) (proj y))
  rw [localChart_rep_apply]
  exact hcd.contDiffWithinAt

lemma gInnerE3_add_left (p u₁ u₂ v : E3) :
    gInnerE3 p (u₁ + u₂) v = gInnerE3 p u₁ v + gInnerE3 p u₂ v := by
  unfold gInnerE3
  have hterm : ∀ k : ℤ, gTerm k p (u₁ + u₂) v = gTerm k p u₁ v + gTerm k p u₂ v := fun k => by
    unfold gTerm; rw [map_add, inner_add_left, mul_add]
  simp_rw [hterm]
  exact (gInnerE3_summable p u₁ v).tsum_add (gInnerE3_summable p u₂ v)

lemma gInnerE3_smul_left (p : E3) (c : ℝ) (u v : E3) :
    gInnerE3 p (c • u) v = c * gInnerE3 p u v := by
  unfold gInnerE3
  have hterm : ∀ k : ℤ, gTerm k p (c • u) v = c * gTerm k p u v := fun k => by
    unfold gTerm; rw [map_smul, real_inner_smul_left]; ring
  simp_rw [hterm]
  exact tsum_mul_left

lemma gInnerE3_add_right (p u v₁ v₂ : E3) :
    gInnerE3 p u (v₁ + v₂) = gInnerE3 p u v₁ + gInnerE3 p u v₂ := by
  rw [gInnerE3_symm, gInnerE3_add_left, gInnerE3_symm p v₁ u, gInnerE3_symm p v₂ u]

lemma gInnerE3_smul_right (p : E3) (c : ℝ) (u v : E3) :
    gInnerE3 p u (c • v) = c * gInnerE3 p u v := by
  rw [gInnerE3_symm, gInnerE3_smul_left, gInnerE3_symm]

lemma gNorm_mrMetric (x : Mr) (v : TangentSpace (𝓡 3) x) :
    OMA.S_mo_278325.gNorm mrMetric x v = Real.sqrt (gInnerE3 (rep x) v v) := rfl

lemma continuous_gInnerE3_diag : Continuous (fun z : E3 × E3 => gInnerE3 z.1 z.2 z.2) := by
  let b0 : E3 := mkE3 1 0 0
  let b1 : E3 := mkE3 0 1 0
  let b2 : E3 := mkE3 0 0 1
  have hdecomp : ∀ w : E3, w = w 0 • b0 + w 1 • b1 + w 2 • b2 := by
    intro w; ext i; fin_cases i <;> simp [b0, b1, b2]
  have heq : (fun z : E3 × E3 => gInnerE3 z.1 z.2 z.2) = fun z : E3 × E3 =>
      z.2 0 * z.2 0 * gInnerE3 z.1 b0 b0 + z.2 0 * z.2 1 * gInnerE3 z.1 b0 b1 +
      z.2 0 * z.2 2 * gInnerE3 z.1 b0 b2 + z.2 1 * z.2 0 * gInnerE3 z.1 b1 b0 +
      z.2 1 * z.2 1 * gInnerE3 z.1 b1 b1 + z.2 1 * z.2 2 * gInnerE3 z.1 b1 b2 +
      z.2 2 * z.2 0 * gInnerE3 z.1 b2 b0 + z.2 2 * z.2 1 * gInnerE3 z.1 b2 b1 +
      z.2 2 * z.2 2 * gInnerE3 z.1 b2 b2 := by
    funext ⟨p, w⟩
    conv_lhs => rw [hdecomp w]
    simp only [gInnerE3_add_left, gInnerE3_smul_left, gInnerE3_add_right, gInnerE3_smul_right]
    ring
  rw [heq]
  have hc0 : Continuous (fun z : E3 × E3 => z.2 0) :=
    (contDiff_coord_apply 0).continuous.comp continuous_snd
  have hc1 : Continuous (fun z : E3 × E3 => z.2 1) :=
    (contDiff_coord_apply 1).continuous.comp continuous_snd
  have hc2 : Continuous (fun z : E3 × E3 => z.2 2) :=
    (contDiff_coord_apply 2).continuous.comp continuous_snd
  have hG : ∀ u v : E3, Continuous (fun z : E3 × E3 => gInnerE3 z.1 u v) :=
    fun u v => (contDiff_gInnerE3 u v).continuous.comp continuous_fst
  fun_prop

/-- For any `C¹` curve `γ : ℝ → Mr` and local chart `(localChart q)` containing `γ t`,
`gNorm` of `γ'(t)` equals `√(gInnerE3 (η t) (deriv η t) (deriv η t))` for `η = localChart q ∘ γ`. -/
lemma gInnerE3_mfderiv_curve_eq {γ : ℝ → Mr} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    {q : E3} {t : ℝ} (ht : γ t ∈ (localChart q).source) :
    gInnerE3 (rep (γ t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 : E3)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 : E3) =
    gInnerE3 (localChart q (γ t)) (deriv (localChart q ∘ γ) t) (deriv (localChart q ∘ γ) t) := by
  let η : ℝ → E3 := localChart q ∘ γ
  have hmem_ball : η t ∈ Metric.ball q (1 / 8) := by
    have := (localChart q).mapsTo ht
    simpa [η, localChart_target] using this
  have hη_md : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 η t := by
    have hlc := (contMDiffAt_localChart q hmem_ball).of_le one_le_infty
    have hpeq : proj (η t) = γ t := (localChart q).left_inv ht
    rw [hpeq] at hlc
    exact hlc.comp t (hγ t)
  have hη_cd : ContDiffAt ℝ 1 η t := contDiffAt_of_contMDiffAt_R_E3 hη_md
  have hη_deriv : HasDerivAt η (deriv η t) t :=
    (hη_cd.differentiableAt (by simp)).hasDerivAt
  have hη_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) η t
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv η t) :
        TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 3) (η t)) :=
    ⟨hη_cd.continuousAt, hη_deriv.hasFDerivAt.hasFDerivWithinAt⟩
  have hrel : deckRel (η t) (rep (proj (η t))) := Quotient.exact (proj_rep (proj (η t))).symm
  rcases hrel with ⟨m, n, k, hrep⟩
  have hsymm_mfd : HasMFDerivAt (𝓡 3) (𝓡 3) (localChart q).symm (η t)
      (fderiv ℝ (deckAct m n k) (η t) :
        TangentSpace (𝓡 3) (η t) →L[ℝ] TangentSpace (𝓡 3) (proj (η t))) := by
    have hev : (fun w : E3 => localChart (rep (proj (η t))) (proj w)) =ᶠ[𝓝 (η t)]
        deckAct m n k := by
      have hopen : IsOpen ((deckAct m n k) ⁻¹' Metric.ball (rep (proj (η t))) (1 / 8)) :=
        Metric.isOpen_ball.preimage (continuous_deckAct m n k)
      have hmem : η t ∈ (deckAct m n k) ⁻¹' Metric.ball (rep (proj (η t))) (1 / 8) := by
        simp only [Set.mem_preimage, ← hrep]; exact Metric.mem_ball_self (by norm_num)
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun w hw => ?_⟩
      dsimp only
      have hw' : deckAct m n k w ∈ Metric.ball (rep (proj (η t))) (1 / 8) := hw
      rw [← proj_deckAct m n k w, localChart_apply_proj hw']
    exact ⟨continuous_proj.continuousAt,
      (((contDiff_deckAct m n k).differentiable (by simp) _).hasFDerivAt.congr_of_eventuallyEq
        hev).hasFDerivWithinAt⟩
  have hcomp_mfd := hsymm_mfd.comp t hη_mfd
  have hev_γ : γ =ᶠ[𝓝 t] (localChart q).symm ∘ η := by
    have hopen : IsOpen (γ ⁻¹' (localChart q).source) :=
      (localChart q).open_source.preimage hγ.continuous
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds ht, fun s hs => ?_⟩
    exact ((localChart q).left_inv hs).symm
  have hγ_mfd := hcomp_mfd.congr_of_eventuallyEq hev_γ
  have hproj_eq : proj (η t) = γ t := (localChart q).left_inv ht
  have hm := congr_arg
    (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 3) (γ t) => (L (1 : ℝ) : E3))
    hγ_mfd.mfderiv
  have hvec : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 : E3) = fderiv ℝ (deckAct m n k) (η t) (deriv η t) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 : E3) =
      fderiv ℝ (deckAct m n k) (η t) ((1 : ℝ) • deriv η t) at hm
    simpa using hm
  rw [hvec, ← hproj_eq, hrep, gInnerE3_deckAct_inv, localChart_apply_proj hmem_ball]

lemma continuousAt_deriv_of_contDiffAt {f : ℝ → E3} {t₀ : ℝ} (hf : ContDiffAt ℝ 1 f t₀) :
    ContinuousAt (deriv f) t₀ := by
  have hfd := hf.continuousAt_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have hdeq : deriv f = fun t => fderiv ℝ f t 1 := by
    funext t
    by_cases hd : DifferentiableAt ℝ f t
    · have h1 := hd.hasDerivAt.hasFDerivAt.fderiv
      rw [h1, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    · simp [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]
  rw [hdeq]
  exact (ContinuousLinearMap.apply ℝ E3 (1 : ℝ)).continuous.continuousAt.comp hfd

lemma continuousAt_gNorm_rhs {η : ℝ → E3} {t₀ : ℝ} (hη : ContDiffAt ℝ 1 η t₀) :
    ContinuousAt (fun t => Real.sqrt (gInnerE3 (η t) (deriv η t) (deriv η t))) t₀ := by
  have h1 : ContinuousAt (fun t => (η t, deriv η t)) t₀ :=
    hη.continuousAt.prodMk (continuousAt_deriv_of_contDiffAt hη)
  have h2 : ContinuousAt (fun z : E3 × E3 => Real.sqrt (gInnerE3 z.1 z.2 z.2))
      (η t₀, deriv η t₀) :=
    (Real.continuous_sqrt.comp continuous_gInnerE3_diag).continuousAt
  exact ContinuousAt.comp (f := fun t => (η t, deriv η t)) h2 h1

lemma contDiffAt_chart_comp_curve {γ : ℝ → Mr} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (q : E3) (t₀ : ℝ) (hqt : proj q = γ t₀) :
    ContDiffAt ℝ 1 (localChart q ∘ γ) t₀ := by
  have hlc : ContMDiffAt (𝓡 3) (𝓡 3) 1 (localChart q) (γ t₀) := by
    have h := (contMDiffAt_localChart q
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))).of_le one_le_infty
    rwa [hqt] at h
  exact contDiffAt_of_contMDiffAt_R_E3 (hlc.comp t₀ (hγ t₀))

lemma eventuallyEq_gNorm_curve {γ : ℝ → Mr} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (q : E3) (t₀ : ℝ) (hqt : proj q = γ t₀) :
    (fun t => Real.sqrt (gInnerE3 ((localChart q ∘ γ) t)
      (deriv (localChart q ∘ γ) t) (deriv (localChart q ∘ γ) t))) =ᶠ[𝓝 t₀]
    (fun t => OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) := by
  have hopen : IsOpen (γ ⁻¹' (localChart q).source) :=
    (localChart q).open_source.preimage hγ.continuous
  have ht₀ : t₀ ∈ γ ⁻¹' (localChart q).source := by
    rw [Set.mem_preimage, localChart_source]; exact ⟨q, Metric.mem_ball_self (by norm_num), hqt⟩
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds ht₀, fun t ht => ?_⟩
  have ht' : γ t ∈ (localChart q).source := ht
  dsimp only
  symm
  rw [gNorm_mrMetric, gInnerE3_mfderiv_curve_eq hγ ht']
  rfl

lemma continuousAt_gNorm_curve_at {γ : ℝ → Mr} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (q : E3) (t₀ : ℝ) (hqt : proj q = γ t₀) :
    ContinuousAt (fun t : ℝ =>
      OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) t₀ :=
  (continuousAt_gNorm_rhs (contDiffAt_chart_comp_curve hγ q t₀ hqt)).congr
    (eventuallyEq_gNorm_curve hγ q t₀ hqt)

lemma continuous_gNorm_curve {γ : ℝ → Mr} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) :
    Continuous (fun t : ℝ =>
      OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) :=
  continuous_iff_continuousAt.mpr fun t₀ =>
    continuousAt_gNorm_curve_at hγ (rep (γ t₀)) t₀ (proj_rep (γ t₀))

lemma riemannianDist_nonneg (x y : Mr) : 0 ≤ OMA.S_mo_278325.riemannianDist mrMetric x y := by
  unfold OMA.S_mo_278325.riemannianDist
  refine Real.sInf_nonneg fun L hL => ?_
  rcases hL with ⟨γ, _, _, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _

lemma exists_c1_curve_mr (x y : Mr) :
    ∃ γ : ℝ → Mr, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ ∧ γ 0 = x ∧ γ 1 = y := by
  refine ⟨fun t => proj ((1 - t) • rep x + t • rep y), ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ ∞ (fun t : ℝ => (1 - t) • rep x + t • rep y) :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    exact (contMDiff_proj.comp hlin.contMDiff).of_le one_le_infty
  · simp [proj_rep]
  · simp [proj_rep]

lemma isHolder_phiMr : OMA.S_mo_278325.IsHolder mrMetric phiMr := by
  have hcont_fd : Continuous (fderiv ℝ bumpE3) :=
    (bumpE3.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall pBump (1 / 16)).exists_bound_of_continuousOn
    hcont_fd.continuousOn
  set C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCbd : ∀ q ∈ Metric.closedBall pBump (1 / 16), ‖fderiv ℝ bumpE3 q‖ ≤ C :=
    fun q hq => le_trans (hC₀ q hq) (le_max_left _ _)
  refine ⟨1, C, by norm_num, le_rfl, hC0, fun x y => ?_⟩
  rw [Real.rpow_one]
  set S : Set ℝ := { L : ℝ | ∃ γ : ℝ → Mr,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
    L = ∫ t in (0 : ℝ)..1,
      OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) }
  have hSne : S.Nonempty := by
    obtain ⟨γ, hγ, h0, h1⟩ := exists_c1_curve_mr x y
    exact ⟨_, γ, hγ, h0, h1, rfl⟩
  have hSbd : ∀ L ∈ S, |phiMr x - phiMr y| ≤ C * L := by
    intro L hL
    rcases hL with ⟨γ, hγ, hγ0, hγ1, rfl⟩
    let g : ℝ → ℝ := phiMr ∘ γ
    have hg_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g :=
      (contMDiff_phiMr.of_le one_le_infty).comp hγ
    have hg_cd : ContDiff ℝ 1 g :=
      contDiff_iff_contDiffAt.mpr fun t => contDiffAt_of_contMDiffAt_R_R (hg_md t)
    have hftc : ∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hg_cd.differentiable (by simp) t).hasDerivAt)
        ((hg_cd.continuous_deriv le_rfl).intervalIntegrable 0 1)
    have hpt : ∀ t : ℝ, |deriv g t| ≤
        C * OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) := by
      intro t
      by_cases hsupp : γ t ∈ proj '' Metric.closedBall pBump (1 / 16)
      · rcases hsupp with ⟨q, hq, hqt⟩
        have hq_ball : q ∈ Metric.ball pBump (1 / 8) :=
          Metric.closedBall_subset_ball (by norm_num) hq
        have ht_src : γ t ∈ (localChart q).source := by
          rw [localChart_source]; exact ⟨q, Metric.mem_ball_self (by norm_num), hqt⟩
        let η : ℝ → E3 := localChart q ∘ γ
        have hηt : η t = q := by
          dsimp only [η, Function.comp_def]; rw [← hqt]
          exact localChart_apply_proj (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
        have hη_md : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 η t := by
          have hlc := (contMDiffAt_localChart q
            (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))).of_le one_le_infty
          rw [hqt] at hlc
          exact hlc.comp t (hγ t)
        have hη_cd : ContDiffAt ℝ 1 η t := contDiffAt_of_contMDiffAt_R_E3 hη_md
        have hη_deriv : HasDerivAt η (deriv η t) t :=
          (hη_cd.differentiableAt (by simp)).hasDerivAt
        have hev_g : g =ᶠ[𝓝 t] bumpE3 ∘ η := by
          have hm1 : γ ⁻¹' (localChart q).source ∈ 𝓝 t :=
            ((localChart q).open_source.preimage hγ.continuous).mem_nhds ht_src
          have hm2 : η ⁻¹' Metric.ball pBump (1 / 8) ∈ 𝓝 t :=
            hη_cd.continuousAt.preimage_mem_nhds
              (Metric.isOpen_ball.mem_nhds (by rw [hηt]; exact hq_ball))
          refine Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨_, Filter.inter_mem hm1 hm2, fun s hs => ?_⟩
          have hs1 : γ s = proj (η s) := ((localChart q).left_inv hs.1).symm
          dsimp only [g, Function.comp_def]
          rw [hs1, phiMr_proj_of_mem_ball hs.2]
        have hg_deriv : HasDerivAt g (fderiv ℝ bumpE3 q (deriv η t)) t := by
          have hbf : HasFDerivAt bumpE3 (fderiv ℝ bumpE3 (η t)) (η t) :=
            ((bumpE3.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (η t)).hasFDerivAt
          have hc : HasDerivAt (bumpE3 ∘ η) (fderiv ℝ bumpE3 q (deriv η t)) t := by
            have := hbf.comp_hasDerivAt t hη_deriv
            rwa [hηt] at this
          exact hc.congr_of_eventuallyEq hev_g
        have hdg : |deriv g t| ≤ C * ‖deriv η t‖ := by
          rw [hg_deriv.deriv]
          calc |fderiv ℝ bumpE3 q (deriv η t)|
              = ‖fderiv ℝ bumpE3 q (deriv η t)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ bumpE3 q‖ * ‖deriv η t‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ C * ‖deriv η t‖ := mul_le_mul_of_nonneg_right (hCbd q hq) (norm_nonneg _)
        have hq2_a : 0 ≤ q 2 := by
          have := dist_coord_le q pBump 2
          have hdist : dist q pBump ≤ 1 / 16 := Metric.mem_closedBall.mp hq
          have : |q 2 - 1 / 4| ≤ 1 / 16 := by simpa [pBump] using le_trans this hdist
          linarith [(abs_le.mp this).1]
        have hq2_b : q 2 ≤ 103 / 100 := by
          have := dist_coord_le q pBump 2
          have hdist : dist q pBump ≤ 1 / 16 := Metric.mem_closedBall.mp hq
          have : |q 2 - 1 / 4| ≤ 1 / 16 := by simpa [pBump] using le_trans this hdist
          linarith [(abs_le.mp this).2]
        have hgnorm : ‖deriv η t‖ ≤
            OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) := by
          rw [gNorm_mrMetric, gInnerE3_mfderiv_curve_eq hγ ht_src]
          change ‖deriv η t‖ ≤ Real.sqrt (gInnerE3 (η t) (deriv η t) (deriv η t))
          rw [hηt, ← Real.sqrt_sq (norm_nonneg (deriv η t))]
          exact Real.sqrt_le_sqrt (norm_sq_le_gInnerE3 hq2_a hq2_b (deriv η t))
        exact le_trans hdg (mul_le_mul_of_nonneg_left hgnorm hC0)
      · have hev0 : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          have hopen : IsOpen (γ ⁻¹' (proj '' Metric.closedBall pBump (1 / 16))ᶜ) :=
            isClosed_support_phiMr.isOpen_compl.preimage hγ.continuous
          refine Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨_, hopen.mem_nhds hsupp, fun s hs => phiMr_eq_zero_of_not_mem hs⟩
        have hdg0 : deriv g t = 0 := by
          rw [hev0.deriv_eq, deriv_const]
        rw [hdg0, abs_zero]
        exact mul_nonneg hC0 (Real.sqrt_nonneg _)
    calc |phiMr x - phiMr y| = |g 1 - g 0| := by
          dsimp only [g, Function.comp_def]; rw [hγ0, hγ1, abs_sub_comm]
      _ = |∫ t in (0 : ℝ)..1, deriv g t| := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..1, |deriv g t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1,
            C * OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hg_cd.continuous_deriv le_rfl).abs.intervalIntegrable 0 1)
            ((continuous_const.mul (continuous_gNorm_curve hγ)).intervalIntegrable 0 1)
            fun t _ => hpt t
      _ = C * ∫ t in (0 : ℝ)..1,
            OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) :=
          intervalIntegral.integral_const_mul C _
  by_cases hCpos : 0 < C
  · have : |phiMr x - phiMr y| / C ≤ sInf S :=
      le_csInf hSne fun L hL => (div_le_iff₀' hCpos).mpr (hSbd L hL)
    exact (div_le_iff₀' hCpos).mp this
  · have hCeq : C = 0 := le_antisymm (not_lt.mp hCpos) hC0
    rcases hSne with ⟨L, hL⟩
    have := hSbd L hL
    rw [hCeq, zero_mul] at this ⊢
    exact this

/-- Any `IsHolder mrMetric ζ` function is continuous on `Mr`. -/
lemma continuous_of_isHolder {ζ : Mr → ℝ} (hζ : OMA.S_mo_278325.IsHolder mrMetric ζ) :
    Continuous ζ := by
  rcases hζ with ⟨α, C, hα0, _, hC0, hbd⟩
  have hqm : Topology.IsQuotientMap proj :=
    IsOpenMap.isQuotientMap isOpenMap_proj continuous_proj surjective_proj
  rw [hqm.continuous_iff, continuous_iff_continuousAt]
  intro p₀
  -- Bound `gInnerE3 q w w ≤ M * ‖w‖^2` on the compact ball `closedBall p₀ (1/16)`.
  let b0 : E3 := mkE3 1 0 0
  let b1 : E3 := mkE3 0 1 0
  let b2 : E3 := mkE3 0 0 1
  have hbd_basis : ∀ u v : E3, ∃ B : ℝ, ∀ q ∈ Metric.closedBall p₀ (1 / 16),
      |gInnerE3 q u v| ≤ B := fun u v => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall p₀ (1 / 16)).exists_bound_of_continuousOn
      (contDiff_gInnerE3 u v).continuous.continuousOn
    exact ⟨B, fun q hq => by simpa [Real.norm_eq_abs] using hB q hq⟩
  obtain ⟨B00, hB00⟩ := hbd_basis b0 b0
  obtain ⟨B01, hB01⟩ := hbd_basis b0 b1
  obtain ⟨B02, hB02⟩ := hbd_basis b0 b2
  obtain ⟨B11, hB11⟩ := hbd_basis b1 b1
  obtain ⟨B12, hB12⟩ := hbd_basis b1 b2
  obtain ⟨B22, hB22⟩ := hbd_basis b2 b2
  set B : ℝ := max (max (max B00 B01) (max B02 B11)) (max (max B12 B22) 1)
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hBge : ∀ q ∈ Metric.closedBall p₀ (1 / 16), ∀ w : E3,
      gInnerE3 q w w ≤ 9 * B * ‖w‖ ^ 2 := by
    intro q hq w
    have hdecomp : w = w 0 • b0 + w 1 • b1 + w 2 • b2 := by
      ext i; fin_cases i <;> simp [b0, b1, b2]
    have hexp : gInnerE3 q w w =
        w 0 * w 0 * gInnerE3 q b0 b0 + 2 * (w 0 * w 1) * gInnerE3 q b0 b1 +
        2 * (w 0 * w 2) * gInnerE3 q b0 b2 + w 1 * w 1 * gInnerE3 q b1 b1 +
        2 * (w 1 * w 2) * gInnerE3 q b1 b2 + w 2 * w 2 * gInnerE3 q b2 b2 := by
      conv_lhs => rw [hdecomp]
      simp only [gInnerE3_add_left, gInnerE3_smul_left, gInnerE3_add_right, gInnerE3_smul_right]
      rw [gInnerE3_symm q b1 b0, gInnerE3_symm q b2 b0, gInnerE3_symm q b2 b1]
      ring
    have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.dist_eq] using dist_coord_le w 0 0
    have hw1 : |w 1| ≤ ‖w‖ := by simpa [Real.dist_eq] using dist_coord_le w 0 1
    have hw2 : |w 2| ≤ ‖w‖ := by simpa [Real.dist_eq] using dist_coord_le w 0 2
    have hterm : ∀ (a b g : ℝ), |a| ≤ ‖w‖ → |b| ≤ ‖w‖ → |g| ≤ B → a * b * g ≤ B * ‖w‖ ^ 2 := by
      intro a b g ha hb hg
      calc a * b * g ≤ |a * b * g| := le_abs_self _
        _ = |a| * |b| * |g| := by rw [abs_mul, abs_mul]
        _ ≤ ‖w‖ * ‖w‖ * B := by
            have hab : |a| * |b| ≤ ‖w‖ * ‖w‖ := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
            exact mul_le_mul hab hg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = B * ‖w‖ ^ 2 := by ring
    have h00 : |gInnerE3 q b0 b0| ≤ B := le_trans (hB00 q hq)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    have h01 : |gInnerE3 q b0 b1| ≤ B := le_trans (hB01 q hq)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    have h02 : |gInnerE3 q b0 b2| ≤ B := le_trans (hB02 q hq)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have h11 : |gInnerE3 q b1 b1| ≤ B := le_trans (hB11 q hq)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    have h12 : |gInnerE3 q b1 b2| ≤ B := le_trans (hB12 q hq)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    have h22 : |gInnerE3 q b2 b2| ≤ B := le_trans (hB22 q hq)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rw [hexp]
    have t00 := hterm (w 0) (w 0) _ hw0 hw0 h00
    have t01 := hterm (w 0) (w 1) _ hw0 hw1 h01
    have t02 := hterm (w 0) (w 2) _ hw0 hw2 h02
    have t11 := hterm (w 1) (w 1) _ hw1 hw1 h11
    have t12 := hterm (w 1) (w 2) _ hw1 hw2 h12
    have t22 := hterm (w 2) (w 2) _ hw2 hw2 h22
    linarith
  -- Bound `riemannianDist mrMetric (proj p₀) (proj q) ≤ Real.sqrt (9 * B) * dist p₀ q` near `p₀`.
  have hdist_le : ∀ q ∈ Metric.closedBall p₀ (1 / 16),
      OMA.S_mo_278325.riemannianDist mrMetric (proj p₀) (proj q) ≤
        Real.sqrt (9 * B) * dist p₀ q := by
    intro q hq
    let seg : ℝ → E3 := fun t => (1 - t) • p₀ + t • q
    let γ : ℝ → Mr := fun t => proj (seg t)
    have hseg_cd : ContDiff ℝ ∞ seg :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ :=
      (contMDiff_proj.comp hseg_cd.contMDiff).of_le one_le_infty
    have hmemS : (∫ t in (0 : ℝ)..1,
        OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) ∈
        { L : ℝ | ∃ γ' : ℝ → Mr, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ' ∧
          γ' 0 = proj p₀ ∧ γ' 1 = proj q ∧
          L = ∫ t in (0 : ℝ)..1,
            OMA.S_mo_278325.gNorm mrMetric (γ' t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' t 1) } :=
      ⟨γ, hγ, by simp [γ, seg], by simp [γ, seg], rfl⟩
    have hbdd : BddBelow { L : ℝ | ∃ γ' : ℝ → Mr, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ' ∧
        γ' 0 = proj p₀ ∧ γ' 1 = proj q ∧
        L = ∫ t in (0 : ℝ)..1,
          OMA.S_mo_278325.gNorm mrMetric (γ' t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' t 1) } :=
      ⟨0, fun L ⟨γ', _, _, _, hL⟩ => hL ▸
        intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _⟩
    refine le_trans (csInf_le hbdd hmemS) ?_
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) ≤
          Real.sqrt (9 * B) * dist p₀ q := by
      intro t ht
      have hseg_cb : seg t ∈ Metric.closedBall p₀ (1 / 16) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have heq : seg t - p₀ = t • (q - p₀) := by dsimp only [seg]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖q - p₀‖ ≤ 1 * (1 / 16) :=
              mul_le_mul ht.2 (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hq)
                (norm_nonneg _) zero_le_one
          _ = 1 / 16 := one_mul _
      have hseg_ball : seg t ∈ Metric.ball p₀ (1 / 8) :=
        Metric.closedBall_subset_ball (by norm_num) hseg_cb
      have ht_src : γ t ∈ (localChart p₀).source := by
        rw [localChart_source]; exact ⟨seg t, hseg_ball, rfl⟩
      have hev_η : (localChart p₀ ∘ γ) =ᶠ[𝓝 t] seg := by
        have hopen : IsOpen (seg ⁻¹' Metric.ball p₀ (1 / 8)) :=
          Metric.isOpen_ball.preimage hseg_cd.continuous
        refine Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨_, hopen.mem_nhds hseg_ball, fun s hs => localChart_apply_proj hs⟩
      have hderiv_seg : deriv (localChart p₀ ∘ γ) t = q - p₀ := by
        rw [hev_η.deriv_eq]
        have hd : HasDerivAt seg (q - p₀) t := by
          have : seg = fun s => p₀ + s • (q - p₀) := by
            funext s; dsimp only [seg]; module
          rw [this]
          simpa using ((hasDerivAt_id t).smul_const (q - p₀)).const_add p₀
        exact hd.deriv
      rw [gNorm_mrMetric, gInnerE3_mfderiv_curve_eq hγ ht_src,
        localChart_apply_proj hseg_ball, hderiv_seg]
      calc Real.sqrt (gInnerE3 (seg t) (q - p₀) (q - p₀))
          ≤ Real.sqrt (9 * B * ‖q - p₀‖ ^ 2) := Real.sqrt_le_sqrt (hBge (seg t) hseg_cb (q - p₀))
        _ = Real.sqrt (9 * B) * ‖q - p₀‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
        _ = Real.sqrt (9 * B) * dist p₀ q := by rw [dist_comm, dist_eq_norm]
    calc ∫ t in (0 : ℝ)..1, OMA.S_mo_278325.gNorm mrMetric (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
        ≤ ∫ _t in (0 : ℝ)..1, Real.sqrt (9 * B) * dist p₀ q :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_gNorm_curve hγ).intervalIntegrable 0 1)
            (continuous_const.intervalIntegrable 0 1) hpt
      _ = Real.sqrt (9 * B) * dist p₀ q := by simp
  -- Conclude `ContinuousAt (ζ ∘ proj) p₀` via `Metric.continuousAt_iff`.
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := Real.sqrt (9 * B)
  have hMpos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  let δ : ℝ := min (1 / 16) (((ε / (2 * (C + 1))) ^ (1 / α)) / M)
  have hδpos : 0 < δ :=
    lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos (by positivity) _) hMpos)
  refine ⟨δ, hδpos, fun q hq => ?_⟩
  have hq_cb : q ∈ Metric.closedBall p₀ (1 / 16) := by
    rw [Metric.mem_closedBall]
    exact le_of_lt (lt_of_lt_of_le hq (min_le_left _ _))
  have hd_le : OMA.S_mo_278325.riemannianDist mrMetric (proj p₀) (proj q) ≤ M * dist p₀ q :=
    hdist_le q hq_cb
  have hMd_lt : M * dist p₀ q < (ε / (2 * (C + 1))) ^ (1 / α) := by
    have : dist p₀ q < ((ε / (2 * (C + 1))) ^ (1 / α)) / M := by
      rw [dist_comm]; exact lt_of_lt_of_le hq (min_le_right _ _)
    exact (lt_div_iff₀' hMpos).mp this
  rw [Real.dist_eq, abs_sub_comm]
  calc |ζ (proj p₀) - ζ (proj q)|
      ≤ C * (OMA.S_mo_278325.riemannianDist mrMetric (proj p₀) (proj q)) ^ α := hbd _ _
    _ ≤ C * (M * dist p₀ q) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (riemannianDist_nonneg _ _) hd_le (le_of_lt hα0)) hC0
    _ ≤ C * ((ε / (2 * (C + 1))) ^ (1 / α)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (le_of_lt hMpos) dist_nonneg)
            (le_of_lt hMd_lt) (le_of_lt hα0)) hC0
    _ = C * (ε / (2 * (C + 1))) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
    _ < ε := by
        have hlt : C / (2 * (C + 1)) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        calc C * (ε / (2 * (C + 1))) = (C / (2 * (C + 1))) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right hlt hε
          _ = ε := one_mul _

lemma tauPow_zero_uv (k : ℤ) (s : ℝ) : tauPow k (mkE3 0 0 s) = mkE3 0 0 (s - (k : ℝ)) := by
  induction k using Int.induction_on with
  | zero => simp [tauPow]
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by ring, tauPow_add_apply, ih, tauPow, zpow_one]
    change tauFun (mkE3 0 0 (s - (i : ℝ))) = _
    ext j; fin_cases j <;> simp [tauFun, roof_zero]; ring
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + (-(i : ℤ)) by ring, tauPow_add_apply, ih,
      tauPow, zpow_neg_one, Equiv.Perm.inv_def]
    ext j; fin_cases j <;> simp [tauEquiv, tauInvFun, roof_zero]; ring

private def MainStmt : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : OMA.S_mo_278325.SmoothRiemannianMetric n M) (f : ℝ → M → M),
    0 < n → OMA.S_mo_278325.IsAnosovFlow g f → OMA.S_mo_278325.IsTopologicallyMixing f →
    ∀ φ : M → ℝ, OMA.S_mo_278325.IsHolder g φ → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ →
      ∃ ζ : M → ℝ, OMA.S_mo_278325.IsHolder g ζ ∧
        OMA.S_mo_278325.IsCohomologous f φ (fun x => ∫ s in (0 : ℝ)..1, ζ (f s x))

lemma not_mainStmt : ¬ MainStmt := by
  intro hMain
  obtain ⟨ζ, hζ_holder, u, c, hcoh⟩ :=
    hMain 3 Mr mrMetric mrFlow (by norm_num) isAnosovFlow_mrFlow isTopologicallyMixing_mrFlow
      phiMr isHolder_phiMr contMDiff_phiMr
  let x₀ : Mr := proj (mkE3 0 0 (1 / 4))
  let x₁ : Mr := proj (mkE3 0 0 (3 / 4))
  have hx₀_fix : mrFlow 1 x₀ = x₀ := by
    dsimp only [x₀]
    rw [mrFlow_proj, ← proj_deckAct 0 0 1 (flowShift 1 (mkE3 0 0 (1 / 4)))]
    congr 1
    have hfl : flowShift 1 (mkE3 0 0 (1 / 4)) = mkE3 0 0 (5 / 4) := by
      ext i; fin_cases i <;> simp [flowShift]; norm_num
    rw [hfl, deckAct, tauPow_zero_uv]
    ext i; fin_cases i <;> simp [transFun, latU, latV]; norm_num
  have hx₁_eq : mrFlow (1 / 2) x₀ = x₁ := by
    dsimp only [x₀, x₁]
    rw [mrFlow_proj]
    congr 1; ext i; fin_cases i <;> simp [flowShift]; norm_num
  have hx₁_fix : mrFlow 1 x₁ = x₁ := by
    rw [← hx₁_eq, ← mrFlow_add, add_comm, mrFlow_add, hx₀_fix]
  have hphi₀ : phiMr x₀ = 1 := by
    dsimp only [x₀]
    change phiMr (proj pBump) = 1
    rw [phiMr_proj_of_mem_ball (Metric.mem_ball_self (by norm_num))]
    exact bumpE3.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 32))
  have hphi₁ : phiMr x₁ = 0 := by
    refine phiMr_eq_zero_of_not_mem ?_
    rintro ⟨q, hq, hqx⟩
    have hrel : deckRel (mkE3 0 0 (3 / 4)) q := Quotient.exact hqx.symm
    rcases hrel with ⟨m, n, k, hq_eq⟩
    rw [deckAct, tauPow_zero_uv] at hq_eq
    have hdist : dist q pBump ≤ 1 / 16 := Metric.mem_closedBall.mp hq
    have hmn : m = 0 ∧ n = 0 := by
      by_contra hne
      have hmn_nz : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≥ 1 := by
        have h1 : m ≠ 0 ∨ n ≠ 0 := by tauto
        rcases h1 with hm | hn
        · have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
            exact_mod_cast this
          nlinarith [sq_nonneg (n : ℝ)]
        · have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ n ^ 2 := by rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
            exact_mod_cast this
          nlinarith [sq_nonneg (m : ℝ)]
      have hlat : latU m n ^ 2 + latV m n ^ 2 ≥ 3 := by
        rw [lat_norm_sq]; nlinarith [phiG_gt_one, phiG_sq]
      have hq0 : |q 0| ≤ 1 / 16 := by
        simpa [pBump] using le_trans (dist_coord_le q pBump 0) hdist
      have hq1 : |q 1| ≤ 1 / 16 := by
        simpa [pBump] using le_trans (dist_coord_le q pBump 1) hdist
      have hq0' : q 0 = latU m n := by rw [hq_eq]; simp [transFun]
      have hq1' : q 1 = latV m n := by rw [hq_eq]; simp [transFun]
      rw [hq0'] at hq0; rw [hq1'] at hq1
      have := abs_le.mp hq0; have := abs_le.mp hq1
      nlinarith
    have hq2 : q 2 = 3 / 4 - (k : ℝ) := by rw [hq_eq]; simp [transFun]
    have h2bd : |q 2 - 1 / 4| ≤ 1 / 16 := by
      simpa [pBump] using le_trans (dist_coord_le q pBump 2) hdist
    rw [hq2] at h2bd
    have hdiff : |(1 / 2 : ℝ) - (k : ℝ)| ≤ 1 / 16 := by
      rwa [show (3 / 4 : ℝ) - (k : ℝ) - 1 / 4 = 1 / 2 - (k : ℝ) by ring] at h2bd
    have hk_bounds := abs_le.mp hdiff
    have hk0 : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : k < (1 : ℤ) := by
      have : (k : ℝ) < (1 : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- By continuity of `ζ` and `1`-periodicity of `s ↦ ζ (mrFlow s x₀)`, the two integrals agree!
  let h : ℝ → ℝ := fun s => ζ (mrFlow s x₀)
  have hh_cont : Continuous h :=
    (continuous_of_isHolder hζ_holder).comp
      (continuous_mrFlow_prod.comp (continuous_id.prodMk (continuous_const (y := x₀))))
  have hh_per : ∀ s : ℝ, h (s + 1) = h s := fun s => by
    dsimp only [h]; rw [mrFlow_add, hx₀_fix]
  have hint_eq : (∫ s in (0 : ℝ)..1, ζ (mrFlow s x₁)) = ∫ s in (0 : ℝ)..1, ζ (mrFlow s x₀) := by
    have h1 : (∫ s in (0 : ℝ)..1, ζ (mrFlow s x₁)) = ∫ s in (0 : ℝ)..1, h (s + 1 / 2) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [h]; rw [← hx₁_eq, ← mrFlow_add]
    have h2 : (∫ s in (0 : ℝ)..1, h (s + 1 / 2)) = ∫ s in (1 / 2 : ℝ)..(3 / 2), h s := by
      have heq := intervalIntegral.integral_comp_add_right h (1 / 2 : ℝ) (a := 0) (b := 1)
      rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num,
          show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at heq
      exact heq
    have h3 : (∫ s in (1 : ℝ)..(3 / 2), h s) = ∫ s in (0 : ℝ)..(1 / 2), h s := by
      have heq := intervalIntegral.integral_comp_add_right h (1 : ℝ) (a := 0) (b := 1 / 2)
      rw [show (0 : ℝ) + 1 = 1 by norm_num,
          show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at heq
      rw [← heq]
      exact intervalIntegral.integral_congr fun s _ => hh_per s
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) 1)
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 (3 / 2))
    have h5 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) 1)
    rw [h1, h2, ← h4, h3, add_comm, h5]
  have heq0 := hcoh x₀
  have heq1 := hcoh x₁
  dsimp only at heq0 heq1
  rw [hx₀_fix, hphi₀] at heq0
  rw [hx₁_fix, hphi₁, hint_eq] at heq1
  linarith

end MO278325Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278325.main) := MO278325Proof.not_mainStmt
