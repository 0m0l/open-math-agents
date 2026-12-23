import OMAStatements.S_mo_309159

open OMA.S_mo_309159
open Matrix

namespace OMA.P_mo_309159

variable {k : ℕ}

def lift (v : Pairs k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if h : i < j then v ⟨(i,j),h⟩ else if h : j < i then -v ⟨(j,i),h⟩ else 0

def proj (A : Matrix (Fin k) (Fin k) ℝ) : Pairs k → ℝ := fun x => A x.1.1 x.1.2

lemma proj_lift (v : Pairs k → ℝ) : proj (lift v) = v := by
  funext x
  rcases x with ⟨⟨i,j⟩,h⟩
  simp [proj, lift, h]

lemma lift_skew (v : Pairs k → ℝ) : (lift v)ᵀ = -lift v := by
  ext i j
  change lift v j i = -lift v i j
  rcases lt_trichotomy i j with h | h | h
  · simp [lift, h, not_lt_of_ge h.le]
  · subst j; simp [lift]
  · simp [lift, h, not_lt_of_ge h.le]

lemma lift_proj (A : Matrix (Fin k) (Fin k) ℝ) (hA : Aᵀ = -A) :
    lift (proj A) = A := by
  have hh (i j : Fin k) : A j i = -A i j := congrFun (congrFun hA i) j
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [lift, proj, h]
  · subst j
    simp [lift]
    linarith [hh i i]
  · simp [lift, proj, h, not_lt_of_ge h.le, hh i j]

lemma lift_add (v w : Pairs k → ℝ) : lift (v + w) = lift v + lift w := by
  ext i j
  by_cases h : i < j <;> by_cases h' : j < i <;> simp [lift, h, h', neg_add, add_comm]

lemma lift_smul (r : ℝ) (v : Pairs k → ℝ) : lift (r • v) = r • lift v := by
  ext i j
  by_cases h : i < j <;> by_cases h' : j < i <;> simp [lift, h, h', smul_neg]

def act (Y : Matrix (Fin k) (Fin k) ℝ) : (Pairs k → ℝ) →ₗ[ℝ] (Pairs k → ℝ) where
  toFun v := proj (Y * lift v + lift v * Y)
  map_add' v w := by
    rw [lift_add, Matrix.mul_add, Matrix.add_mul]
    funext x
    simp [proj]
    ring
  map_smul' r v := by
    rw [lift_smul, Matrix.mul_smul, Matrix.smul_mul]
    funext x
    simp [proj, smul_add, mul_add]

def conj (Q : Matrix (Fin k) (Fin k) ℝ) : (Pairs k → ℝ) →ₗ[ℝ] (Pairs k → ℝ) where
  toFun v := proj (Q * lift v * Qᵀ)
  map_add' v w := by
    rw [lift_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' r v := by
    rw [lift_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

lemma lift_act (Y : Matrix (Fin k) (Fin k) ℝ) (hY : Yᵀ = Y) (v : Pairs k → ℝ) :
    lift (act Y v) = Y * lift v + lift v * Y := by
  change lift (proj (Y * lift v + lift v * Y)) = _
  apply lift_proj
  simp [transpose_add, transpose_mul, hY, lift_skew, Matrix.neg_mul, Matrix.mul_neg, neg_add, add_comm]

lemma lift_conj (Q : Matrix (Fin k) (Fin k) ℝ) (v : Pairs k → ℝ) :
    lift (conj Q v) = Q * lift v * Qᵀ := by
  change lift (proj (Q * lift v * Qᵀ)) = _
  apply lift_proj
  simp [transpose_mul, lift_skew, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

lemma lift_single (j b : Fin k) (h : j < b) :
    lift (Pi.single (⟨(j,b),h⟩ : Pairs k) 1) = Matrix.single j b 1 - Matrix.single b j 1 := by
  ext i a
  by_cases h₁ : i < a <;> by_cases h₂ : a < i <;>
    simp [lift, h₁, h₂, Pi.single_apply, Subtype.ext_iff, Matrix.single_apply, eq_comm] <;>
    split_ifs <;> norm_num <;> omega

lemma act_matrix (Y : Matrix (Fin k) (Fin k) ℝ) (hY : Yᵀ = Y) :
    LinearMap.toMatrix' (act Y) = M k Y := by
  have hs (i j : Fin k) : Y j i = Y i j := congrFun (congrFun hY i) j
  ext x y
  rcases x with ⟨⟨i,a⟩,hia⟩
  rcases y with ⟨⟨j,b⟩,hjb⟩
  change i < a at hia
  change j < b at hjb
  rw [LinearMap.toMatrix'_apply]
  change (Y * lift (Pi.single ⟨(j,b),hjb⟩ 1) + lift (Pi.single ⟨(j,b),hjb⟩ 1) * Y) i a =
    M k Y ⟨(i,a),hia⟩ ⟨(j,b),hjb⟩
  rw [lift_single, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.add_apply, Matrix.sub_apply, M, lowerBlock]
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · subst b; simp [ne_of_gt hia, ne_of_lt hia, hs]
    · simp [hab, ne_of_gt hia, ne_of_lt hjb, ne_of_lt hia, hs, add_comm]
  · by_cases hji : j < i
    · have haj : a ≠ j := by omega
      by_cases hbi : b < i
      · have hab : a ≠ b := by omega
        have hib : i ≠ b := by omega
        simp [hij, hji, hbi, hab, haj, hib]
      · by_cases hbi' : b = i
        · subst b
          simp [hij, hji, haj, ne_of_gt hia, hs]
        · by_cases hab : a = b <;> simp [hij, hji, hbi, hbi', hab, haj, Ne.symm hbi', hs, ne_of_gt hjb, ne_of_lt hjb]
    · have hij' : i < j := by omega
      have hib : i ≠ b := by omega
      by_cases haj : a < j
      · have hab : a ≠ b := by omega
        simp [hij, hji, haj, hib, hab, ne_of_lt haj]
      · by_cases haj' : a = j
        · subst a
          simp [hij, hji, hib, ne_of_lt hjb, hs]
        · by_cases hab : a = b <;> simp [hij, hji, haj, haj', hib, hab, eq_comm, hs, ne_of_gt hjb, ne_of_lt hjb, not_lt_of_ge hjb.le]

lemma diag_matrix (d : Fin k → ℝ) :
    LinearMap.toMatrix' (act (diagonal d)) = diagonal (fun x : Pairs k => d x.1.1 + d x.1.2) := by
  ext x y
  rw [LinearMap.toMatrix'_apply]
  change (diagonal d * lift (Pi.single y 1) + lift (Pi.single y 1) * diagonal d) x.1.1 x.1.2 = _
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, lift, x.2, Pi.single_apply, Matrix.diagonal_apply, eq_comm]
  split_ifs <;> ring

lemma intertwine (Y D Q : Matrix (Fin k) (Fin k) ℝ) (hD : Dᵀ = D)
    (hY : Yᵀ = Y) (hQ : Qᵀ * Q = 1) (h : Y = Q * D * Qᵀ) :
    (act Y).comp (conj Q) = (conj Q).comp (act D) := by
  apply LinearMap.ext
  intro v
  funext x
  change proj (Y * lift (conj Q v) + lift (conj Q v) * Y) x = proj (Q * lift (act D v) * Qᵀ) x
  rw [lift_conj, lift_act D hD, h, Matrix.mul_add, Matrix.add_mul]
  have hh (A B : Matrix (Fin k) (Fin k) ℝ) :
      (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  rw [hh D, hh (lift v)]

lemma conj_inverse (Q : Matrix (Fin k) (Fin k) ℝ) (h : Qᵀ * Q = 1) :
    (conj Qᵀ).comp (conj Q) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext x
  change proj (Qᵀ * lift (conj Q v) * Qᵀᵀ) x = v x
  rw [lift_conj, transpose_transpose]
  have he : Qᵀ * (Q * lift v * Qᵀ) * Q = lift v := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, h, Matrix.one_mul, Matrix.mul_one]
  rw [he, proj_lift]

end OMA.P_mo_309159

open OMA.P_mo_309159

theorem OMA.solution : type_of% @OMA.S_mo_309159.main := by
  intro k Y hY
  classical
  let Q : Matrix (Fin k) (Fin k) ℝ := hY.eigenvectorUnitary
  let D := diagonal hY.eigenvalues
  have hY' : Yᵀ = Y := by simpa using hY.eq
  have hD : Dᵀ = D := by simp [D]
  have hQ : Qᵀ * Q = 1 := by
    simpa only [Q, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have h : Y = Q * D * Qᵀ := by
    simpa [Q, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hY.spectral_theorem
  have hi := congrArg LinearMap.toMatrix' (intertwine Y D Q hD hY' hQ h)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, act_matrix Y hY', diag_matrix] at hi
  have hinv := congrArg LinearMap.toMatrix' (conj_inverse Q hQ)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at hinv
  have hc : (LinearMap.toMatrix' (conj Q)).det ≠ 0 := by
    have hd := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    intro hz
    rw [hz, mul_zero] at hd
    norm_num at hd
  have hd := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
  exact mul_right_cancel₀ hc (hd.trans (mul_comm _ _))
