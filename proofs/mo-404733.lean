import OMAStatements.S_mo_404733
import Mathlib

open scoped BigOperators
open Equiv Equiv.Perm Finset OMA.S_mo_404733

namespace OMA.P_mo_404733

private def coord {n : ℕ} (i : Fin n) : ℤ := i.val

private theorem coord_nonneg {n : ℕ} (i : Fin n) : 0 ≤ coord i := Int.natCast_nonneg _
private theorem coord_lt {n : ℕ} (i : Fin n) : coord i < n := by
  unfold coord
  exact_mod_cast i.isLt

private theorem coord_injective {n : ℕ} : Function.Injective (@coord n) := by
  intro i j h
  exact Fin.ext (Int.ofNat.inj h)

private theorem gcd_cast_unit {n : ℕ} (a : ℤ) (ha : a.gcd (n : ℤ) = 1) :
    IsUnit (a : ZMod n) := by
  have h := Int.gcd_eq_gcd_ab a (n : ℤ)
  rw [ha] at h
  have h' := congrArg (fun z : ℤ => (z : ZMod n)) h
  simp at h'
  exact isUnit_iff_exists_inv.mpr ⟨_, h'.symm⟩

private noncomputable def affine {n : ℕ} [NeZero n] (a b : ℤ)
    (ha : a.gcd (n : ℤ) = 1) : Equiv.Perm (Fin n) :=
  let u := (gcd_cast_unit a ha).unit
  (ZMod.finEquiv n).symm.toEquiv.permCongr
    ((MulAction.toPerm (β := ZMod n) u).trans (Equiv.addRight (b : ZMod n)))

private theorem finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

private theorem finEquiv_cast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (coord i : ZMod n) := by
  unfold coord
  rw [Int.cast_natCast, ← finEquiv_val i, ZMod.natCast_zmod_val]

private theorem affine_cast {n : ℕ} [NeZero n] {a b : ℤ} {ha : a.gcd (n : ℤ) = 1} (i : Fin n) :
    (coord (affine a b ha i) : ZMod n) = (a : ZMod n) * (coord i : ZMod n) + (b : ZMod n) := by
  simp [affine, ← finEquiv_cast, Units.smul_def, IsUnit.unit_spec]

private theorem affine_val {n : ℕ} [NeZero n] {a b : ℤ} {ha : a.gcd (n : ℤ) = 1} (i : Fin n) :
    coord (affine a b ha i) = (a * coord i + b) % n := by
  have h := affine_cast (b := b) (ha := ha) i
  rw [← Int.cast_mul, ← Int.cast_add, ZMod.intCast_eq_intCast_iff'] at h
  rwa [Int.emod_eq_of_lt (coord_nonneg _) (coord_lt _)] at h

private theorem affine_eq_of_sub {n : ℕ} [NeZero n] {a b : ℤ} {ha : a.gcd (n : ℤ) = 1}
    (i j : Fin n) (h : ∃ t : ℤ, a * coord i + b = coord j + (n : ℤ) * t) :
    affine a b ha i = j := by
  obtain ⟨t, ht⟩ := h
  apply coord_injective
  rw [affine_val, ht, mul_comm (n : ℤ) t, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (coord_nonneg _) (coord_lt _)]

private theorem sum_val (n : ℕ) : ∑ i : Fin n, i.val = n * (n - 1) / 2 := by
  simpa only [Finset.sum_range_id] using (Fin.sum_univ_eq_sum_range (fun i => i) n)

/-- The Vandermonde product over a prime field gives the sign by Euler’s criterion. -/
private theorem affine_sign_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) (a b : ℤ)
    (ha : a.gcd (p : ℤ) = 1) :
    let : NeZero p := ⟨hp.ne_zero⟩
    (Equiv.Perm.sign (affine a b ha) : ℤ) = jacobiSym a p := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let σ := affine a b ha
  change (Equiv.Perm.sign σ : ℤ) = _
  let f (i j : Fin p) : ZMod p := (coord j : ZMod p) - (coord i : ZMod p)
  have hf (i j : Fin p) : f i j = -f j i := by dsimp [f]; ring
  have hfa (i j : Fin p) : f (σ i) (σ j) = (a : ZMod p) * f i j := by
    dsimp [f, σ]
    rw [affine_cast, affine_cast]
    ring
  have hnz : (∏ j, ∏ i ∈ Iio j, f i j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [mem_Iio] at hi
    have hc : Function.Injective (ZMod.finEquiv p) := (ZMod.finEquiv p).injective
    simpa [f, ← finEquiv_cast, sub_ne_zero, hc.eq_iff] using hi.ne'
  have hv := σ.prod_Iio_comp_eq_sign_mul_prod hf
  simp_rw [hfa, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio] at hv
  have hs : (∑ i : Fin p, i.val) = p * (p / 2) := by
    rw [sum_val]
    obtain ⟨k, hk⟩ := ho
    have h₁ : p - 1 = 2 * k := by omega
    have h₂ : p / 2 = k := by omega
    rw [h₁, h₂, show p * (2 * k) = p * k * 2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [Finset.prod_pow_eq_pow_sum, hs, pow_mul, ZMod.pow_card] at hv
  have hcast : ((Equiv.Perm.sign σ : ℤ) : ZMod p) = (jacobiSym a p : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p, legendreSym.eq_pow]
    exact (mul_right_cancel₀ hnz hv).symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : (p : ℤ) ∣ (2 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h)
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) h'
    have hpp := hp.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rcases jacobiSym.eq_one_or_neg_one ha with hj | hj <;>
    rw [h, hj] at hcast ⊢ <;> norm_num at hcast ⊢
  · exfalso
    exact h2 (by linear_combination hcast)
  · exfalso
    exact h2 (by linear_combination -hcast)

/-- In a mixed-radix expansion the lower digit determines the carry into the upper digit. -/
private theorem affine_sign_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hm : Odd m) (hn : Odd n) (a b : ℤ) (ha : a.gcd ((m * n : ℕ) : ℤ) = 1)
    (ihm : ∀ b : ℤ, (Equiv.Perm.sign
      (affine a b (Int.gcd_eq_one_of_gcd_mul_right_eq_one_left ha)) : ℤ) = jacobiSym a m)
    (ihn : ∀ b : ℤ, (Equiv.Perm.sign
      (affine a b (Int.gcd_eq_one_of_gcd_mul_right_eq_one_right ha)) : ℤ) = jacobiSym a n) :
    (Equiv.Perm.sign (affine a b ha) : ℤ) = jacobiSym a (m * n) := by
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let carry (j : Fin n) : ℤ := (a * coord j + b) / n
  let σ₁ (j : Fin n) : Equiv.Perm (Fin m) :=
    affine a (carry j) (Int.gcd_eq_one_of_gcd_mul_right_eq_one_left ha)
  let σ₂ : Equiv.Perm (Fin n) :=
    affine a b (Int.gcd_eq_one_of_gcd_mul_right_eq_one_right ha)
  let τ₁ : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongrLeft σ₁
  let τ₂ : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongrRight (fun _ => σ₂)
  have he (i : Fin m) (j : Fin n) : coord (e (i, j)) = coord j + (n : ℤ) * coord i := by
    simp [e, coord]
  have hc : Equiv.Perm.sign (τ₁.trans τ₂) = Equiv.Perm.sign (affine a b ha) := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ e
    rintro ⟨i, j⟩
    symm
    change affine a b ha (e (i, j)) = e (σ₁ j i, σ₂ j)
    apply affine_eq_of_sub
    refine ⟨(a * coord i + carry j) / m, ?_⟩
    rw [he, he]
    have h₁ := Int.emod_add_mul_ediv (a * coord i + carry j) (m : ℤ)
    have h₂ := Int.emod_add_mul_ediv (a * coord j + b) (n : ℤ)
    change (a * coord i + carry j) % m + (m : ℤ) * ((a * coord i + carry j) / m) =
      a * coord i + carry j at h₁
    change (a * coord j + b) % n + (n : ℤ) * carry j = a * coord j + b at h₂
    simp only [σ₁, σ₂, affine_val, Nat.cast_mul]
    linear_combination -(n : ℤ) * h₁ - h₂
  rw [← hc, Equiv.Perm.sign_trans, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Units.val_mul, Units.coe_prod, Units.coe_prod]
  simp only [σ₁, σ₂, ihm, ihn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    jacobiSym.mul_right]
  have odd_pow (s : ℤ) (h : s = 1 ∨ s = -1) {k : ℕ} (hk : Odd k) : s ^ k = s := by
    rcases h with rfl | rfl
    · simp
    · exact hk.neg_one_pow
  rw [odd_pow _ (jacobiSym.eq_one_or_neg_one (Int.gcd_eq_one_of_gcd_mul_right_eq_one_right ha)) hm,
    odd_pow _ (jacobiSym.eq_one_or_neg_one (Int.gcd_eq_one_of_gcd_mul_right_eq_one_left ha)) hn,
    mul_comm]

/-- Zolotarev’s lemma for affine permutations modulo an odd integer. -/
private theorem affine_sign {n : ℕ} (hn : Odd n) (a b : ℤ)
    (ha : a.gcd (n : ℤ) = 1) :
    letI : NeZero n := ⟨hn.pos.ne'⟩
    (Equiv.Perm.sign (affine a b ha) : ℤ) = jacobiSym a n := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      simp [Subsingleton.elim (affine a b ha) (1 : Equiv.Perm (Fin 1))]
    by_cases hp : n.Prime
    · exact affine_sign_prime hp hn a b ha
    obtain ⟨p, hpp, ⟨m, rfl⟩⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨hop, hom⟩ := Nat.odd_mul.mp hn
    have hm : 1 < m := by
      have := hom.pos
      by_contra! h
      have : m = 1 := by omega
      exact hp (by simpa [this] using hpp)
    have hpn := show p < p * m by nlinarith [hpp.two_le]
    have hmn := show m < p * m by nlinarith [hpp.two_le]
    let : NeZero p := ⟨hpp.ne_zero⟩
    let : NeZero m := ⟨by omega⟩
    exact affine_sign_mul hop hom a b ha
      (fun c => ih p hpn hop c _) (fun c => ih m hmn hom c _)

open Matrix

private def step {m : ℕ} (t : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => if i < j then t else 1

private def difference {m : ℕ} (t : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  1 - Matrix.of fun i j => if j = (finRotate (m + 1)).symm i then
    (if i = 0 then t else 1) else 0

private theorem rotate_castSucc {m : ℕ} (i : Fin m) :
    finRotate (m + 1) i.castSucc = i.succ := by
  exact finRotate_of_lt i.isLt

private theorem prev_succ {m : ℕ} (i : Fin m) :
    (finRotate (m + 1)).symm i.succ = i.castSucc :=
  (finRotate (m + 1)).symm_apply_eq.mpr (rotate_castSucc i).symm

private theorem prev_zero (m : ℕ) :
    (finRotate (m + 1)).symm 0 = Fin.last m :=
  (finRotate (m + 1)).symm_apply_eq.mpr (finRotate_last (n := m)).symm

private theorem difference_mulVec {m : ℕ} (t : ℝ) (u : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    (difference t *ᵥ u) i =
      u i - (if i = 0 then t else 1) * u ((finRotate (m + 1)).symm i) := by
  unfold difference
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']

/-- Consecutive row differences give a diagonal matrix with a weighted wrap at row zero. -/
private theorem difference_step {m : ℕ} (t : ℝ) :
    difference t * step t = (1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  ext i j
  change (difference t *ᵥ fun k => step t k j) i = _
  rw [difference_mulVec]
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [prev_zero]
    by_cases hj : j = 0
    · subst j
      simp [step, Matrix.one_apply_eq, smul_eq_mul]
    · have hlt : 0 < j := bot_lt_iff_ne_bot.mpr hj
      simp [step, hlt, not_lt_of_ge (Fin.le_last j), Ne.symm hj, smul_eq_mul]
  · rw [prev_succ]
    have h₁ : k.castSucc < j ↔ k.succ ≤ j := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega
    by_cases hj : k.succ = j
    · subst j
      simp [step, h₁, Matrix.one_apply_eq, smul_eq_mul]
    · by_cases hlt : k.succ < j
      · simp [step, hlt, hj, h₁, hlt.le, smul_eq_mul]
      · have hle : ¬ k.succ ≤ j := fun h => hj (le_antisymm h (le_of_not_gt hlt))
        simp [step, hlt, hj, h₁, hle, smul_eq_mul]

private theorem det_step {m : ℕ} (t : ℝ) : (step (m := m) t).det = (1 - t) ^ m := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j => if i = 0 then step t i j else (1 - t) * (1 : Matrix _ _ ℝ) i j
  have heq : (step (m := m) t).det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => ?_) (fun i j => ?_)
    · simp [B]
    · have h := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => M i.succ j)
        (difference_step (m := m) t)
      change (difference t *ᵥ fun k => step t k j) i.succ = _ at h
      rw [difference_mulVec, prev_succ] at h
      simpa [B, Fin.succ_ne_zero, sub_eq_iff_eq_add', smul_eq_mul, add_comm] using h
  rw [heq, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [B, step, Matrix.one_apply_eq, Fin.succ_ne_zero]
  · intro i j h
    change j < i at h
    have hi : i ≠ 0 := (Fin.zero_le j).trans_lt h |>.ne'
    simp [B, hi, Matrix.one_apply, h.ne']

/-- The inverse of the step matrix evaluates its rank-one determinant correction. -/
private theorem det_step_perturbed {m : ℕ} (t : ℝ) (ht : t ≠ 1)
    (u v : Fin (m + 1) → ℝ) :
    (Matrix.vecMulVec u v - step t).det =
      (-1 : ℝ) ^ (m + 1) * (1 - t) ^ m *
        (1 - (∑ i, v i * (u i - (if i = 0 then t else 1) *
          u ((finRotate (m + 1)).symm i))) / (1 - t)) := by
  let T := step (m := m) t
  have hc : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hi : T⁻¹ = (1 - t)⁻¹ • difference t := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, difference_step, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hA : IsUnit T.det := by
    dsimp [T]
    rw [det_step]
    exact (isUnit_iff_ne_zero.mpr hc).pow _
  have heq : Matrix.vecMulVec u v - T =
      -(T + Matrix.replicateCol Unit (-u) * Matrix.replicateRow Unit v) := by
    rw [← Matrix.vecMulVec_eq, neg_add]
    ext i j
    simp [Matrix.vecMulVec, sub_eq_add_neg, add_comm]
  change (Matrix.vecMulVec u v - T).det = _
  rw [heq, Matrix.det_neg, Matrix.det_add_replicateCol_mul_replicateRow hA, hi]
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol]
  simp only [Matrix.det_unique, Fintype.card_fin, Matrix.smul_mulVec, Matrix.mulVec_neg]
  change (-1 : ℝ) ^ (m + 1) * (T.det * (1 + v ⬝ᵥ -((1 - t)⁻¹ • (difference t *ᵥ u)))) = _
  have hs : v ⬝ᵥ -((1 - t)⁻¹ • (difference t *ᵥ u)) =
      -((∑ i, v i * (u i - (if i = 0 then t else 1) *
        u ((finRotate (m + 1)).symm i))) / (1 - t)) := by
    simp only [dotProduct, Pi.smul_apply, Pi.neg_apply, difference_mulVec, smul_eq_mul,
      div_eq_mul_inv]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [show T.det = (1 - t) ^ m from det_step t, hs, ← mul_assoc, ← sub_eq_add_neg]

private def weightedIndex {n : ℕ} (a : ℤ) (i : Fin n) : ℤ := a * (coord i + 1)

private noncomputable def residue {n : ℕ} [NeZero n] {a : ℤ} (ha : a.gcd (n : ℤ) = 1) :
    Equiv.Perm (Fin n) := affine a a ha

private theorem residue_val {n : ℕ} [NeZero n] {a : ℤ} (ha : a.gcd (n : ℤ) = 1) (i : Fin n) :
    coord (residue ha i) = weightedIndex a i % n := by
  rw [residue, affine_val, weightedIndex, mul_add, mul_one]

private theorem residue_last {m : ℕ} {a : ℤ} (ha : a.gcd ((m + 1 : ℕ) : ℤ) = 1) :
    residue ha (Fin.last m) = 0 := by
  apply affine_eq_of_sub
  refine ⟨a, ?_⟩
  simp [coord]
  ring

private theorem sorted_index {n : ℕ} [NeZero n] {a : ℤ} (ha : a.gcd (n : ℤ) = 1) (i : Fin n) :
    weightedIndex a ((residue ha).symm i) =
      coord i + (n : ℤ) * (weightedIndex a ((residue ha).symm i) / n) := by
  have h := residue_val ha ((residue ha).symm i)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Int.emod_add_mul_ediv]

private theorem rotate_index {m : ℕ} (a : ℤ) (i : Fin (m + 1)) :
    weightedIndex a (finRotate (m + 1) i) =
      weightedIndex a i + a - (if i = Fin.last m then (m + 1 : ℕ) * a else 0) := by
  unfold weightedIndex coord
  rw [coe_finRotate]
  by_cases hi : i = Fin.last m
  · subst i
    simp
    ring
  · simp [hi]
    ring

private theorem coord_prev {m : ℕ} (i : Fin (m + 1)) :
    coord i - coord ((finRotate (m + 1)).symm i) =
      1 - (if i = 0 then ((m + 1 : ℕ) : ℤ) else 0) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [prev_zero]
    simp [coord]
  · rw [prev_succ]
    simp [coord, Fin.succ_ne_zero]

private theorem ediv_sub_of_residues {n : ℕ} {x y : ℤ} {i j : Fin n}
    (hx : x = coord i + (n : ℤ) * (x / n))
    (hy : y = coord j + (n : ℤ) * (y / n)) :
    (x - y) / n = x / n - y / n - (if i < j then 1 else 0) := by
  have hn : (n : ℤ) ≠ 0 := ne_of_gt ((coord_nonneg i).trans_lt (coord_lt i))
  have hs : x - y = (coord i - coord j) + (x / n - y / n) * (n : ℤ) := by
    linear_combination hx - hy
  rw [hs, Int.add_mul_ediv_right _ _ hn]
  have hi := coord_nonneg i
  have hj := coord_nonneg j
  have hi' := coord_lt i
  have hj' := coord_lt j
  by_cases h : i < j
  · have h' : coord i < coord j := by
      unfold coord
      exact_mod_cast h
    rw [if_pos h, Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)]
    ring
  · have h' : coord j ≤ coord i := by
      unfold coord
      exact_mod_cast (le_of_not_gt h)
    rw [if_neg h, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, sub_zero]

/-- Rotating both original indices shifts the difference of the numerators by one,
with a correction of the modulus when both indices wrap. -/
private theorem correction_sum {m : ℕ} (a : ℤ) (q : ℝ) (hq : q ≠ 0)
    (ha : a.gcd ((m + 1 : ℕ) : ℤ) = 1)
    (hb : (a + 1).gcd ((m + 1 : ℕ) : ℤ) = 1) :
    let A (i : Fin (m + 1)) := weightedIndex a ((residue ha).symm i) / (m + 1 : ℕ)
    let B (i : Fin (m + 1)) := weightedIndex (a + 1) ((residue hb).symm i) / (m + 1 : ℕ)
    (∑ i, q ^ B i * (q ^ (- A i) - (if i = 0 then q⁻¹ else 1) *
      q ^ (- A ((finRotate (m + 1)).symm i)))) = q - 1 := by
  intro A B
  let n : ℕ := m + 1
  let r : Equiv.Perm (Fin n) := residue ha
  let s : Equiv.Perm (Fin n) := residue hb
  let τ : Equiv.Perm (Fin n) := s.symm.trans ((finRotate n).trans s)
  let x (i : Fin n) := weightedIndex a (r.symm i)
  let y (i : Fin n) := weightedIndex (a + 1) (s.symm i)
  have hx (i : Fin n) : x i = coord i + (n : ℤ) * A i := sorted_index ha i
  have hy (i : Fin n) : y i = coord i + (n : ℤ) * B i := sorted_index hb i
  have hwr (i : Fin n) : r.symm i = Fin.last m ↔ i = 0 := by
    rw [Equiv.symm_apply_eq]
    rw [show r (Fin.last m) = 0 from residue_last ha]
  have hws (i : Fin n) : s.symm i = Fin.last m ↔ i = 0 := by
    rw [Equiv.symm_apply_eq]
    rw [show s (Fin.last m) = 0 from residue_last hb]
  have hrot (i : Fin n) :
      y (τ i) - weightedIndex a (finRotate n (r.symm i)) =
        y i - x i + 1 - (if i = 0 then (n : ℤ) else 0) := by
    have he : s.symm (τ i) = finRotate n (s.symm i) := s.symm_apply_apply _
    change weightedIndex (a + 1) (s.symm (τ i)) - weightedIndex a _ = _
    rw [he, rotate_index, rotate_index]
    simp only [hwr, hws]
    change _ = weightedIndex (a + 1) (s.symm i) - weightedIndex a (r.symm i) + 1 - _
    dsimp [n]
    split <;> ring
  have hmatch (i : Fin n) : r (finRotate n (r.symm i)) = (finRotate n).symm (τ i) := by
    let j := r (finRotate n (r.symm i))
    have hj : x j = weightedIndex a (finRotate n (r.symm i)) := by simp [x, j]
    have h := hrot i
    rw [← hj, hy, hx, hy, hx] at h
    have hc : coord (τ i) - coord ((finRotate n).symm (τ i)) =
        1 - (if τ i = 0 then (n : ℤ) else 0) := coord_prev (τ i)
    have he : (coord j : ZMod n) = (coord ((finRotate n).symm (τ i)) : ZMod n) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod n)) h
      have hh' := congrArg (fun z : ℤ => (z : ZMod n)) hc
      have castN : ((n : ℤ) : ZMod n) = 0 := by simp
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, castN, zero_mul,
        add_zero, Int.cast_ite, Int.cast_zero, ite_self, sub_zero] at hh hh'
      linear_combination hh' - hh
    rw [← finEquiv_cast, ← finEquiv_cast] at he
    exact (ZMod.finEquiv n).injective he
  let E (i : Fin n) := B i - A ((finRotate n).symm i) - (if i = 0 then (1 : ℤ) else 0)
  have hE (i : Fin n) : E (τ i) = B i - A i - (if i = 0 then (1 : ℤ) else 0) := by
    have h := hrot i
    have hj : x ((finRotate n).symm (τ i)) = weightedIndex a (finRotate n (r.symm i)) := by
      rw [← hmatch]
      simp [x]
    rw [← hj, hy, hx, hy, hx] at h
    have hc : coord (τ i) - coord ((finRotate n).symm (τ i)) =
        1 - (if τ i = 0 then (n : ℤ) else 0) := coord_prev (τ i)
    have hn : (n : ℤ) ≠ 0 := by dsimp [n]; positivity
    apply mul_left_cancel₀ hn
    dsimp [E]
    have hif (j : Fin n) : (n : ℤ) * (if j = 0 then (1 : ℤ) else 0) =
        if j = 0 then (n : ℤ) else 0 := by split <;> simp
    simp only [mul_sub, hif]
    linear_combination h - hc
  have hx0 : A 0 = a := by
    change weightedIndex a (r.symm 0) / (n : ℤ) = a
    rw [(hwr 0).mpr rfl]
    have hn : (n : ℤ) ≠ 0 := by dsimp [n]; positivity
    change (a * ((m : ℤ) + 1)) / (n : ℤ) = a
    rw [show (m : ℤ) + 1 = (n : ℤ) by simp [n], Int.mul_ediv_cancel _ hn]
  have hy0 : B 0 = a + 1 := by
    change weightedIndex (a + 1) (s.symm 0) / (n : ℤ) = a + 1
    rw [(hws 0).mpr rfl]
    have hn : (n : ℤ) ≠ 0 := by dsimp [n]; positivity
    change ((a + 1) * ((m : ℤ) + 1)) / (n : ℤ) = a + 1
    rw [show (m : ℤ) + 1 = (n : ℤ) by simp [n], Int.mul_ediv_cancel _ hn]
  have hprod (i : Fin n) : q ^ B i * ((if i = 0 then q⁻¹ else 1) *
      q ^ (-A ((finRotate n).symm i))) = q ^ E i := by
    by_cases hi : i = 0
    · simp only [E, hi, if_pos, ← zpow_neg_one q]
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1
      ring
    · simp [E, hi, zpow_sub₀ hq, _root_.zpow_neg, div_eq_mul_inv]
  have hsum : (∑ i : Fin n, q ^ B i * (q ^ (- A i) - (if i = 0 then q⁻¹ else 1) *
      q ^ (- A ((finRotate n).symm i)))) =
      (∑ i : Fin n, q ^ (B i - A i)) - ∑ i : Fin n, q ^ E i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_sub, hprod, sub_eq_add_neg (B i), zpow_add₀ hq]
  change (∑ i : Fin n, q ^ B i * (q ^ (- A i) - (if i = 0 then q⁻¹ else 1) *
      q ^ (- A ((finRotate n).symm i)))) = _
  rw [hsum, ← Equiv.sum_comp τ (fun i => q ^ E i)]
  simp_rw [hE]
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  simp [hx0, hy0, Fin.succ_ne_zero]

private theorem sum_one_based_indices {n : ℕ} (hn : Odd n) :
    (∑ i : Fin n, (coord i + 1)) = (n : ℤ) * (((n : ℤ) + 1) / 2) := by
  obtain ⟨k, hk⟩ := hn
  have hd : n - 1 = k * 2 := by omega
  have hdiv : ((n : ℤ) + 1) / 2 = (k : ℤ) + 1 := by omega
  have hs : (∑ i : Fin n, coord i) = (n : ℤ) * (k : ℤ) := by
    unfold coord
    rw [← Nat.cast_sum, sum_val, hd, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.cast_mul]
  rw [Finset.sum_add_distrib, hs, hdiv]
  simp
  ring

private theorem sum_sorted_quotients {n : ℕ} [NeZero n] (hn : Odd n) (a : ℤ)
    (ha : a.gcd (n : ℤ) = 1) (hb : (a + 1).gcd (n : ℤ) = 1) :
    (∑ i, weightedIndex a ((residue ha).symm i) / (n : ℤ)) -
      (∑ i, weightedIndex (a + 1) ((residue hb).symm i) / (n : ℤ)) = -(((n : ℤ) + 1) / 2) := by
  have H (c : ℤ) (hc : c.gcd (n : ℤ) = 1) :
      c * ((n : ℤ) * (((n : ℤ) + 1) / 2)) =
        (∑ i : Fin n, coord i) + (n : ℤ) * ∑ i, weightedIndex c ((residue hc).symm i) / (n : ℤ) := by
    have h := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ)
      (fun i _ => sorted_index hc i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, (residue hc).symm.sum_comp (weightedIndex c)] at h
    simpa only [weightedIndex, ← Finset.mul_sum, sum_one_based_indices hn] using h
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.pos.ne'
  apply mul_left_cancel₀ hnz
  linear_combination H (a + 1) hb - H a ha

private theorem prod_zpowers {ι : Type*} (q : ℝ) (hq : q ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, q ^ f i) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]

private theorem floor_coprime {m : ℕ} (hn : Odd (m + 1)) (a : ℤ) (q : ℝ)
    (hq : q ≠ 0) (hq1 : q ≠ 1)
    (ha : a.gcd ((m + 1 : ℕ) : ℤ) = 1) (hb : (a + 1).gcd ((m + 1 : ℕ) : ℤ) = 1) :
    (Matrix.of fun i j : Fin (m + 1) =>
      qint q ((weightedIndex a i - weightedIndex (a + 1) j) / ((m + 1 : ℕ) : ℤ))).det =
      -(jacobiSym (a * (a + 1)) (m + 1) : ℝ) * q ^ ((1 - 3 * ((m + 1 : ℕ) : ℤ)) / 2) := by
  let n : ℕ := m + 1
  let r : Equiv.Perm (Fin n) := residue ha
  let s : Equiv.Perm (Fin n) := residue hb
  let A (i : Fin n) := weightedIndex a (r.symm i) / (n : ℤ)
  let B (i : Fin n) := weightedIndex (a + 1) (s.symm i) / (n : ℤ)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    qint q ((weightedIndex a i - weightedIndex (a + 1) j) / (n : ℤ))
  let N : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.vecMulVec (fun i => q ^ (-A i)) (fun j => q ^ B j) - step q⁻¹
  -- Rescaling the residue-ordered matrix separates its step and rank-one terms.
  have he : M = (M.submatrix r.symm s.symm).submatrix r s := by ext i j; simp
  have hp : (M.submatrix r.symm s.symm).det =
      ((1 - q)⁻¹) ^ n * ((∏ i, q ^ A i) * ((∏ j, q ^ (-B j)) * N.det)) := by
    have hM : M.submatrix r.symm s.symm =
        (1 - q)⁻¹ • (Matrix.of fun i j => q ^ A i * q ^ (-B j) * N i j) := by
      ext i j
      have hd := ediv_sub_of_residues (sorted_index ha i) (sorted_index hb j)
      change qint q ((weightedIndex a (r.symm i) - weightedIndex (a + 1) (s.symm j)) / (n : ℤ)) = _
      rw [hd]
      change qint q (A i - B j - (if i < j then 1 else 0)) = _
      simp only [qint, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, N, step,
        Matrix.sub_apply, Matrix.vecMulVec_apply]
      have hscale : q ^ (A i - B j) = q ^ A i * q ^ (-B j) := by
        rw [sub_eq_add_neg, zpow_add₀ hq]
      have hone : (q ^ A i * q ^ (-B j)) * (q ^ (-A i) * q ^ B j) = 1 := by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
        rw [show A i + -B j + (-A i + B j) = 0 by ring, zpow_zero]
      rw [sub_eq_add_neg (A i - B j), zpow_add₀ hq, hscale, div_eq_mul_inv, mul_sub, hone]
      have ht : q ^ (-(if i < j then (1 : ℤ) else 0)) = if i < j then q⁻¹ else 1 := by
        split <;> simp
      rw [ht]
      ring
    rw [hM, Matrix.det_smul, Fintype.card_fin]
    congr 1
    have hm : (Matrix.of fun i j => q ^ A i * q ^ (- B j) * N i j) =
        Matrix.of (fun i j => q ^ A i * (Matrix.of fun i j => q ^ (-B j) * N i j) i j) := by
      ext i j
      simp only [Matrix.of_apply]
      ring
    rw [hm, Matrix.det_mul_column, Matrix.det_mul_row]
  have hi : q⁻¹ ≠ 1 := by simpa using hq1
  have hdet : N.det = -(1 - q⁻¹) ^ m * (1 - q) := by
    dsimp [N]
    rw [det_step_perturbed q⁻¹ hi, correction_sum a q hq ha hb, hn.neg_one_pow]
    have hc : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr hi.symm
    have hfrac : 1 - (q - 1) / (1 - q⁻¹) = 1 - q := by
      field_simp [hc, hq]
    rw [hfrac, neg_one_mul]
  have hS : (∏ i, q ^ A i) * (∏ j, q ^ (-B j)) = q ^ (-(((n : ℤ) + 1) / 2)) := by
    rw [prod_zpowers q hq, prod_zpowers q hq, ← zpow_add₀ hq, Finset.sum_neg_distrib,
      ← sub_eq_add_neg]
    congr 1
    exact sum_sorted_quotients hn a ha hb
  have hsign (c : ℤ) (hc : c.gcd (n : ℤ) = 1) :
      ((Equiv.Perm.sign (residue hc) : ℤ) : ℝ) = (jacobiSym c n : ℝ) :=
    congrArg (fun z : ℤ => (z : ℝ)) (affine_sign hn c c hc)
  have hscale : (1 - q)⁻¹ ^ n * ((1 - q⁻¹) ^ m * (1 - q)) = q ^ (-(m : ℤ)) := by
    have hc : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have ht : (1 - q)⁻¹ * (1 - q⁻¹) = -q⁻¹ := by
      field_simp [hc, hq]
      ring
    have hm : Even m := by
      obtain ⟨k, hk⟩ := hn
      exact ⟨k, by omega⟩
    change (1 - q)⁻¹ ^ (m + 1) * ((1 - q⁻¹) ^ m * (1 - q)) = _
    rw [pow_succ, show (1 - q)⁻¹ ^ m * (1 - q)⁻¹ * ((1 - q⁻¹) ^ m * (1 - q)) =
        ((1 - q)⁻¹ * (1 - q⁻¹)) ^ m * ((1 - q)⁻¹ * (1 - q)) by rw [mul_pow]; ring,
      ht, inv_mul_cancel₀ hc, mul_one, hm.neg_pow, _root_.zpow_neg, zpow_natCast, inv_pow]
  have hexp : -(((n : ℤ) + 1) / 2) + -(m : ℤ) = (1 - 3 * (n : ℤ)) / 2 := by
    obtain ⟨k, hk⟩ := hn
    dsimp [n]
    omega
  change M.det = _
  calc
    M.det = ((Equiv.Perm.sign r : ℤ) : ℝ) * ((Equiv.Perm.sign s : ℤ) : ℝ) *
        (M.submatrix r.symm s.symm).det := by
      nth_rw 1 [he]
      rw [show (M.submatrix r.symm s.symm).submatrix r s =
        ((M.submatrix r.symm s.symm).submatrix id s).submatrix r id by ext; rfl,
        Matrix.det_permute, Matrix.det_permute']
      ring
    _ = -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
      rw [hsign a ha, hsign (a + 1) hb, hp, ← mul_assoc (∏ i, q ^ A i), hS, hdet,
        jacobiSym.mul_left, Int.cast_mul, ← hexp, zpow_add₀ hq, ← hscale]
      ring

private theorem det_zero_of_three_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Fin n → ℝ) (v w : Fin n → ℝ)
    (hi : M i = v + u i • w) (hj : M j = v + u j • w) (hk : M k = v + u k • w) :
    M.det = 0 := by
  by_cases h : u j = u k
  · exact Matrix.det_zero_of_row_eq hjk (by rw [hj, hk, h])
  let c := (u i - u k) / (u j - u k)
  have hc : c * (u j - u k) = u i - u k :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hr : M i = c • M j + (1 - c) • M k := by
    rw [hi, hj, hk]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(w l) * hc
  calc
    M.det = (M.updateRow i (c • M j + (1 - c) • M k)).det := by
      rw [← hr, Matrix.updateRow_eq_self]
    _ = 0 := by
      rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_eq_zero hij.symm, Matrix.det_updateRow_eq_zero hik.symm]
      simp

/-- A nontrivial common divisor supplies three rows in the span of two vectors. -/
private theorem floor_singular_rows {n : ℕ} (hn : Odd n) (a : ℤ)
    (ha : a.gcd (n : ℤ) ≠ 1) (y : Fin n → ℤ) (q : ℝ) (hq : q ≠ 0) :
    (Matrix.of fun i j : Fin n => qint q ((weightedIndex a i + y j) / (n : ℤ))).det = 0 := by
  let d := a.gcd (n : ℤ)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, a = (d : ℤ) * c := Int.gcd_dvd_left a (n : ℤ)
  have hd : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a (n : ℤ))
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn.pos
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    exact hn.pos.ne' (by simp [ht, hz])
  have hdodd : Odd d := (Nat.odd_mul.mp (ht ▸ hn)).1
  have hdn : d ≠ 1 := ha
  have hd3 : 3 ≤ d := by
    obtain ⟨k, hk⟩ := hdodd
    omega
  have hbound : 3 * t ≤ n := ht ▸ Nat.mul_le_mul_right t hd3
  let i : Fin n := ⟨t - 1, by omega⟩
  let j : Fin n := ⟨2 * t - 1, by omega⟩
  let k : Fin n := ⟨3 * t - 1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change t - 1 = 2 * t - 1 at hh
    omega
  have hik : i ≠ k := by
    intro h
    have hh := congrArg Fin.val h
    change t - 1 = 3 * t - 1 at hh
    omega
  have hjk : j ≠ k := by
    intro h
    have hh := congrArg Fin.val h
    change 2 * t - 1 = 3 * t - 1 at hh
    omega
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => qint q ((weightedIndex a i + y j) / (n : ℤ))
  let u (i : Fin n) : ℝ := q ^ (weightedIndex a i / (n : ℤ))
  let v (_ : Fin n) : ℝ := (1 - q)⁻¹
  let w (j : Fin n) : ℝ := -q ^ (y j / (n : ℤ)) / (1 - q)
  have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.pos.ne'
  have hrow (i' : Fin n) (l : ℤ) (hl : coord i' + 1 = l * (t : ℤ)) : M i' = v + u i' • w := by
    have hpos : weightedIndex a i' = (c * l) * (n : ℤ) := by
      rw [weightedIndex, hl]
      have htc : (n : ℤ) = (d : ℤ) * (t : ℤ) := by exact_mod_cast ht
      linear_combination (l * (t : ℤ)) * hc - (c * l) * htc
    funext j'
    change qint q ((weightedIndex a i' + y j') / (n : ℤ)) =
      (1 - q)⁻¹ + q ^ (weightedIndex a i' / (n : ℤ)) * (-q ^ (y j' / (n : ℤ)) / (1 - q))
    rw [hpos, add_comm, Int.add_mul_ediv_right _ _ hz, Int.mul_ediv_cancel _ hz,
      qint, zpow_add₀ hq, div_eq_mul_inv, div_eq_mul_inv]
    ring
  exact det_zero_of_three_rows M hij hik hjk u v w
    (hrow i 1 (by dsimp [i, coord]; omega))
    (hrow j 2 (by dsimp [j, coord]; omega))
    (hrow k 3 (by dsimp [k, coord]; omega))

private theorem floor_det (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun i j : Fin n => qint q ((weightedIndex a i - weightedIndex (a + 1) j) / (n : ℤ))).det =
      -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  by_cases ha : a.gcd (n : ℤ) = 1
  · by_cases hb : (a + 1).gcd (n : ℤ) = 1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.pos.ne'
      exact floor_coprime hn a q hq hq1 ha hb
    · have hJ : jacobiSym (a + 1) n = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr hb
      rw [jacobiSym.mul_left, hJ]
      simp only [mul_zero, Int.cast_zero, neg_zero, zero_mul]
      rw [← Matrix.det_transpose]
      have hM : (Matrix.of fun i j : Fin n =>
          qint q ((weightedIndex a i - weightedIndex (a + 1) j) / (n : ℤ))).transpose =
          Matrix.of (fun i j : Fin n => qint q ((weightedIndex (-(a + 1)) i + weightedIndex a j) / (n : ℤ))) := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply, weightedIndex, neg_mul, sub_eq_add_neg]
        rw [add_comm]
      rw [hM]
      exact floor_singular_rows hn (-(a + 1)) (by simpa only [Int.gcd_def, Int.natAbs_neg] using hb) (weightedIndex a) q hq
  · have hJ : jacobiSym a n = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr ha
    rw [jacobiSym.mul_left, hJ]
    simp only [zero_mul, Int.cast_zero, neg_zero]
    simpa only [sub_eq_add_neg] using floor_singular_rows hn a ha (fun j => -weightedIndex (a + 1) j) q hq

private theorem qint_neg (q : ℝ) (hq : q ≠ 0) (hq1 : q ≠ 1) (e : ℤ) :
    qint q (-e) = (-q⁻¹) * qint q⁻¹ e := by
  have hi : q⁻¹ ≠ 1 := by simpa using hq1
  have hc : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr hi.symm
  have hc' : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h : (1 - q⁻¹) = (-q⁻¹) * (1 - q) := by
    field_simp
    ring
  rw [qint, qint, _root_.inv_zpow', h]
  field_simp

/-- Negating the floor exponents transposes the matrix and replaces the parameter by its inverse. -/
private theorem ceil_det (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun i j : Fin n => qint q (-((-(weightedIndex (a + 1) i - weightedIndex a j)) / (n : ℤ)))).det =
      (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    qint q⁻¹ ((weightedIndex a i - weightedIndex (a + 1) j) / (n : ℤ))
  have hM : (Matrix.of fun i j : Fin n =>
      qint q (-((-(weightedIndex (a + 1) i - weightedIndex a j)) / (n : ℤ)))) = (-q⁻¹) • M.transpose := by
    ext i j
    simp [qint_neg q hq hq1, M, smul_eq_mul]
  have hi : q⁻¹ ≠ 1 := by simpa using hq1
  have hdet := floor_det a n hn q⁻¹ (inv_ne_zero hq) hi
  change M.det = _ at hdet
  have he : -(n : ℤ) + -((1 - 3 * (n : ℤ)) / 2) = ((n : ℤ) - 1) / 2 := by
    obtain ⟨k, hk⟩ := hn
    omega
  rw [hM, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, hdet, hn.neg_pow,
    ← zpow_natCast, _root_.inv_zpow', _root_.inv_zpow', ← he, zpow_add₀ hq]
  ring

end OMA.P_mo_404733

theorem OMA.solution : type_of% @OMA.S_mo_404733.main := by
  intro a n hn q hq hq1
  exact ⟨OMA.P_mo_404733.floor_det a n hn q hq hq1, OMA.P_mo_404733.ceil_det a n hn q hq hq1⟩
