import OMAStatements.S_mo_419199
import Mathlib

-- Credit: @pankajarm


namespace X322C
open OMA.S_mo_419199

theorem cr_add_zero (R : CommRingR) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem cr_mul_one (R : CommRingR) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem cr_right_distrib (R : CommRingR) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem cr_mul_zero (R : CommRingR) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h1 : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

theorem cr_zero_mul (R : CommRingR) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm]; exact cr_mul_zero R x

instance crR (R : CommRingR) : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := cr_add_zero R
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := cr_mul_one R
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := cr_right_distrib R
  zero_mul := cr_zero_mul R
  mul_zero := cr_mul_zero R
  nsmul := @nsmulRec R.Carrier ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec R.Carrier ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec R.Carrier ⟨R.zero⟩ ⟨R.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  npow := @npowRec R.Carrier ⟨R.one⟩ ⟨R.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

theorem rA (R : CommRingR) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem rM (R : CommRingR) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem rN (R : CommRingR) (a : R.Carrier) : R.neg a = -a := rfl
theorem rZ (R : CommRingR) : R.zero = 0 := rfl
theorem rO (R : CommRingR) : R.one = 1 := rfl

theorem ringSum_eq (R : CommRingR) (l : List R.Carrier) : ringSum R l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [ringSum, ih, List.sum_cons]; rfl

theorem ringPow_eq (R : CommRingR) (a : R.Carrier) (n : ℕ) : ringPow R a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ringPow, ih, pow_succ']; rfl

theorem intListSum_eq (l : List ℤ) : intListSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [intListSum, ih, List.sum_cons]

theorem foldr_eq (R : CommRingR) (l : List R.Carrier) : l.foldr R.mul R.one = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, List.prod_cons]; rfl

def mkU (R : CommRingR) (u ui : R.Carrier) (h : R.mul u ui = R.one) : R.Carrierˣ :=
  ⟨u, ui, h, by rw [mul_comm]; exact h⟩

theorem ringZPow_eq (R : CommRingR) (u ui : R.Carrier) (h : R.mul u ui = R.one) (z : ℤ) :
    ringZPow R u ui z = ((mkU R u ui h ^ z : R.Carrierˣ) : R.Carrier) := by
  cases z with
  | ofNat m => rw [ringZPow, ringPow_eq, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  | negSucc m =>
    rw [ringZPow, ringPow_eq, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; rfl

theorem twoRho_eq {n : ℕ} (mu : Weight n) :
    twoRhoPair mu = ∑ i : Fin n, (((n : ℤ) - 1) - 2 * (i : ℤ)) * mu i := by
  rw [twoRhoPair, intListSum_eq, Fin.sum_univ_def]; rfl

theorem twoRho_add {n : ℕ} (a b : Weight n) : twoRhoPair (a + b) = twoRhoPair a + twoRhoPair b := by
  simp only [twoRho_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem weightEqBool_iff {n : ℕ} (a b : Weight n) : weightEqBool a b = true ↔ a = b := by
  unfold weightEqBool
  rw [List.all_eq_true]
  constructor
  · intro h; funext i; exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i _; subst h; exact decide_eq_true rfl

open AddMonoidAlgebra in
noncomputable def toA {R : CommRingR} {n : ℕ} (p : LaurentPoly R n) : AddMonoidAlgebra R.Carrier (Weight n) :=
  .ofCoeff (Finsupp.onFinset p.supp.toFinset p.coeff
    (fun mu h => List.mem_toFinset.mpr (p.supp_spec mu h)))

theorem toA_coeff {R : CommRingR} {n : ℕ} (p : LaurentPoly R n) (mu : Weight n) :
    (toA p).coeff mu = p.coeff mu := rfl

theorem lpEq_iff {R : CommRingR} {n : ℕ} (p q : LaurentPoly R n) : lpEq p q ↔ toA p = toA q := by
  constructor
  · intro h; apply AddMonoidAlgebra.ext; ext mu; exact h mu
  · intro h mu; rw [← toA_coeff, h, toA_coeff]

theorem listSum_toA {R : CommRingR} {n : ℕ} (p : LaurentPoly R n) (F : Weight n → R.Carrier → R.Carrier)
    (hF : ∀ mu, F mu 0 = 0) : (p.supp.map (fun mu => F mu (p.coeff mu))).sum = (toA p).coeff.sum F := by
  rw [← List.sum_toFinset _ p.supp_nodup]
  rw [Finsupp.sum_of_support_subset (toA p).coeff (s := p.supp.toFinset)]
  · rfl
  · intro mu hmu
    rw [Finsupp.mem_support_iff] at hmu
    exact List.mem_toFinset.mpr (p.supp_spec mu hmu)
  · intro mu _; exact hF mu

theorem toA_add {R : CommRingR} {n : ℕ} (p q : LaurentPoly R n) : toA (lpAdd p q) = toA p + toA q := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, toA_coeff, toA_coeff, toA_coeff]; rfl

theorem toA_mul {R : CommRingR} {n : ℕ} (p q : LaurentPoly R n) : toA (lpMul p q) = toA p * toA q := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [AddMonoidAlgebra.coeff_mul_apply_left, toA_coeff]
  show ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub mu a))) = _
  rw [ringSum_eq]
  rw [← listSum_toA p (fun a r => r * (toA q).coeff (-a + mu)) (fun _ => zero_mul _)]
  congr 1; apply List.map_congr_left; intro a _
  rw [toA_coeff, neg_add_eq_sub]; rfl

theorem toA_const {R : CommRingR} {n : ℕ} (c : R.Carrier) :
    toA (lpConst R n c) = AddMonoidAlgebra.single 0 c := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [toA_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  show (if weightEqBool mu (weightZero n) then c else R.zero) = _
  by_cases h : mu = 0
  · subst h; rw [if_pos ((weightEqBool_iff (0 : Weight n) (weightZero n)).mpr rfl), if_pos rfl]
  · rw [if_neg (by rw [weightEqBool_iff]; exact h), if_neg (Ne.symm h)]; rfl

section chars
variable (R : CommRingR) (qh qhi : R.Carrier)

theorem delta_eq (hq : R.mul qh qhi = R.one) {n : ℕ} (mu : Weight n) :
    deltaBHalf R qh qhi mu = ((mkU R qh qhi hq ^ (-twoRhoPair mu) : R.Carrierˣ) : R.Carrier) := by
  unfold deltaBHalf; rw [ringZPow_eq R qh qhi hq]

theorem delta_add (hq : R.mul qh qhi = R.one) {n : ℕ} (a b : Weight n) :
    deltaBHalf R qh qhi (a + b) = deltaBHalf R qh qhi a * deltaBHalf R qh qhi b := by
  rw [delta_eq R qh qhi hq, delta_eq R qh qhi hq, delta_eq R qh qhi hq, twoRho_add, neg_add, zpow_add,
    Units.val_mul]

theorem delta_zero (hq : R.mul qh qhi = R.one) {n : ℕ} : deltaBHalf R qh qhi (0 : Weight n) = 1 := by
  rw [delta_eq R qh qhi hq]
  have : twoRhoPair (0 : Weight n) = 0 := by simp [twoRho_eq]
  rw [this]; simp

theorem evalW_eq {n : ℕ} (chi : UnramChar R n) (mu : Weight n) :
    evalWeight chi mu = ∏ i, ((mkU R (chi.val i) (chi.inv i) (chi.mul_inv i) ^ (mu i) : R.Carrierˣ) : R.Carrier) := by
  unfold evalWeight
  rw [foldr_eq, Fin.prod_univ_def]
  congr 1; apply List.map_congr_left; intro i _
  rw [ringZPow_eq R _ _ (chi.mul_inv i)]

theorem evalW_add {n : ℕ} (chi : UnramChar R n) (a b : Weight n) :
    evalWeight chi (a + b) = evalWeight chi a * evalWeight chi b := by
  rw [evalW_eq, evalW_eq, evalW_eq, ← Finset.prod_mul_distrib]
  congr 1; funext i
  rw [Pi.add_apply, zpow_add, Units.val_mul]

theorem evalW_zero {n : ℕ} (chi : UnramChar R n) : evalWeight chi (0 : Weight n) = 1 := by
  rw [evalW_eq]; simp

noncomputable def wHom (hq : R.mul qh qhi = R.one) {n : ℕ} (chi : UnramChar R n) : Multiplicative (Weight n) →* R.Carrier where
  toFun m := deltaBHalf R qh qhi m.toAdd * evalWeight chi m.toAdd
  map_one' := by
    show deltaBHalf R qh qhi (0 : Weight n) * evalWeight chi 0 = 1
    rw [delta_zero R qh qhi hq, evalW_zero, mul_one]
  map_mul' := by
    intro x y
    show deltaBHalf R qh qhi (x.toAdd + y.toAdd) * evalWeight chi (x.toAdd + y.toAdd) = _
    rw [delta_add R qh qhi hq x.toAdd y.toAdd, evalW_add]
    ring

noncomputable def Lam (hq : R.mul qh qhi = R.one) {n : ℕ} (chi : UnramChar R n) : AddMonoidAlgebra R.Carrier (Weight n) →+* R.Carrier :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _) (wHom R qh qhi hq chi) (fun _ _ => Commute.all _ _)

theorem Lam_apply (hq : R.mul qh qhi = R.one) {n : ℕ} (chi : UnramChar R n) (x : AddMonoidAlgebra R.Carrier (Weight n)) :
    Lam R qh qhi hq chi x = x.coeff.sum (fun mu c => c * (deltaBHalf R qh qhi mu * evalWeight chi mu)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [map_finsuppSum]
  unfold Lam
  simp only [AddMonoidAlgebra.liftNCRingHom_single, RingHom.id_apply]
  rfl

theorem hecke_Lam (hq : R.mul qh qhi = R.one) {n : ℕ} (f : LaurentPoly R n) (chi : UnramChar R n) :
    heckeEigenval R qh qhi f chi = Lam R qh qhi hq chi (toA f) := by
  rw [Lam_apply R qh qhi hq, heckeEigenval, ringSum_eq]
  rw [← listSum_toA f (fun mu c => c * (deltaBHalf R qh qhi mu * evalWeight chi mu)) (fun _ => zero_mul _)]
  rfl

theorem part1 (hq : R.mul qh qhi = R.one) (n : ℕ) (f1 f2 : LaurentPoly R n) (chi : UnramChar R n) :
    heckeEigenval R qh qhi f1 chi = lpEval (satakeTransform R qh qhi f1) chi ∧
    lpEq (satakeTransform R qh qhi (lpMul f1 f2))
      (lpMul (satakeTransform R qh qhi f1) (satakeTransform R qh qhi f2)) ∧
    heckeEigenval R qh qhi (lpMul f1 f2) chi =
      R.mul (heckeEigenval R qh qhi f1 chi) (heckeEigenval R qh qhi f2 chi) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold heckeEigenval lpEval
    rw [ringSum_eq, ringSum_eq]
    congr 1; apply List.map_congr_left; intro mu _
    show f1.coeff mu * (deltaBHalf R qh qhi mu * evalWeight chi mu) =
      (deltaBHalf R qh qhi mu * f1.coeff mu) * evalWeight chi mu
    ring
  · intro mu
    show deltaBHalf R qh qhi mu * ringSum R (f1.supp.map fun a => R.mul (f1.coeff a) (f2.coeff (weightSub mu a))) =
      ringSum R (f1.supp.map fun a => R.mul (deltaBHalf R qh qhi a * f1.coeff a)
        (deltaBHalf R qh qhi (weightSub mu a) * f2.coeff (weightSub mu a)))
    rw [ringSum_eq, ringSum_eq, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro a _
    have : mu = a + weightSub mu a := by funext i; simp [weightSub]
    conv_lhs => rw [this, delta_add R qh qhi hq]
    rw [← this]
    show _ = (deltaBHalf R qh qhi a * f1.coeff a) * (deltaBHalf R qh qhi (weightSub mu a) * f2.coeff (weightSub mu a))
    rw [rM]; ring
  · rw [hecke_Lam R qh qhi hq, hecke_Lam R qh qhi hq, hecke_Lam R qh qhi hq, toA_mul, map_mul]; rfl

end chars

theorem len_filter {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = (l.map (fun i => if p i = true then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [List.length_cons, ih]; omega
    · rw [ih]; omega

theorem ones_eq {n : ℕ} (mu : Weight n) :
    weightOnesCount mu = ∑ i : Fin n, if mu i = 1 then 1 else 0 := by
  rw [weightOnesCount, len_filter, Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro i _; simp

theorem zo_iff {n : ℕ} (mu : Weight n) : isZeroOneWeight mu = true ↔ ∀ i, mu i = 0 ∨ mu i = 1 := by
  unfold isZeroOneWeight
  rw [List.all_eq_true]
  constructor
  · intro h i; exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i _; exact decide_eq_true (h i)

def Hm {n : ℕ} (mu : Weight n) : ℕ :=
  ∑ r : Fin n, if mu r = 1 then (∑ c : Fin n, if r < c ∧ mu c = 0 then 1 else 0) else 0

theorem foldr_nat (l : List ℕ) : l.foldr Nat.add 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, List.sum_cons]; rfl

theorem herm_eq {n : ℕ} (mu : Weight n) : hermiteFreeParams mu = Hm mu := by
  rw [hermiteFreeParams, foldr_nat, Hm, Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro r _
  by_cases h : mu r = 1
  · simp only [h, decide_true, if_true]
    rw [len_filter, Fin.sum_univ_def]
    congr 1; apply List.map_congr_left; intro c _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.lt_def]
  · simp [h]

def Tm {n : ℕ} (mu : Weight n) : ℤ := ∑ i : Fin n, (((n : ℤ) - 1) - 2 * (i : ℤ)) * mu i

theorem key_comb : ∀ (n : ℕ) (mu : Weight n), (∀ i, mu i = 0 ∨ mu i = 1) →
    2 * (Hm mu : ℤ) - Tm mu =
      ((∑ i : Fin n, if mu i = 1 then 1 else 0 : ℕ) : ℤ) * ((n : ℤ) - (∑ i : Fin n, if mu i = 1 then 1 else 0 : ℕ)) := by
  intro n
  induction n with
  | zero => intro mu _; simp [Hm, Tm]
  | succ n ih =>
    intro mu hmu
    have ih' := ih (fun i => mu i.succ) (fun i => hmu i.succ)
    have hH : (Hm mu : ℤ) = (if mu 0 = 1 then ((n : ℤ) - ((∑ i : Fin n, if mu i.succ = 1 then 1 else 0 : ℕ) : ℤ)) else 0)
        + (Hm (fun i => mu i.succ) : ℤ) := by
      have h1 : Hm mu = (if mu 0 = 1 then (∑ c : Fin n, if mu c.succ = 0 then 1 else 0) else 0)
          + Hm (fun i => mu i.succ) := by
        unfold Hm
        rw [Fin.sum_univ_succ]
        congr 1
        · simp only [Fin.sum_univ_succ, lt_self_iff_false, false_and, if_false, zero_add, Fin.succ_pos,
            true_and]
        · apply Finset.sum_congr rfl; intro r _
          simp only [Fin.sum_univ_succ, Fin.not_lt_zero, false_and, if_false, zero_add,
            Fin.succ_lt_succ_iff]
      have h2 : (∑ c : Fin n, if mu c.succ = 0 then 1 else 0 : ℕ) + (∑ c : Fin n, if mu c.succ = 1 then 1 else 0 : ℕ) = n := by
        rw [← Finset.sum_add_distrib]
        refine Eq.trans ?_ (show ∑ c : Fin n, (1 : ℕ) = n by simp)
        apply Finset.sum_congr rfl; intro c _
        rcases hmu c.succ with h | h <;> simp [h]
      rw [h1]; push_cast
      split_ifs
      · have : ((∑ c : Fin n, if mu c.succ = 0 then 1 else 0 : ℕ) : ℤ) = n - ((∑ c : Fin n, if mu c.succ = 1 then 1 else 0 : ℕ) : ℤ) := by
          have h3 := congrArg (fun x : ℕ => (x : ℤ)) h2
          push_cast at h3 ⊢; linarith
        push_cast at this ⊢; linarith
      · ring
    have hT : Tm mu = (n : ℤ) * mu 0 + Tm (fun i => mu i.succ) -
        ((∑ i : Fin n, if mu i.succ = 1 then 1 else 0 : ℕ) : ℤ) := by
      unfold Tm
      rw [Fin.sum_univ_succ]
      have e1 : ∀ i : Fin n, ((((n + 1 : ℕ) : ℤ) - 1) - 2 * ((i.succ : ℕ) : ℤ)) * mu i.succ =
          (((n : ℤ) - 1) - 2 * (i : ℤ)) * mu i.succ - ((if mu i.succ = 1 then 1 else 0 : ℕ) : ℤ) := by
        intro i
        rcases hmu i.succ with h | h <;> simp [h] <;> ring
      rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, Nat.cast_sum]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    have hK : (∑ i : Fin (n + 1), if mu i = 1 then 1 else 0 : ℕ) =
        (if mu 0 = 1 then 1 else 0) + (∑ i : Fin n, if mu i.succ = 1 then 1 else 0 : ℕ) := by
      rw [Fin.sum_univ_succ]
    rw [hH, hT, hK]
    rcases hmu 0 with h | h
    · simp only [h, if_neg (show (0 : ℤ) ≠ 1 by norm_num), zero_add]
      push_cast at ih' ⊢
      linear_combination ih'
    · simp only [h, if_true]
      push_cast at ih' ⊢
      linear_combination ih'

theorem ones_le {n : ℕ} (mu : Weight n) : (∑ i : Fin n, if mu i = 1 then 1 else 0 : ℕ) ≤ n := by
  calc (∑ i : Fin n, if mu i = 1 then 1 else 0 : ℕ) ≤ ∑ i : Fin n, 1 :=
        Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = n := by simp

theorem STk_coeff (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) (n k : ℕ) (mu : Weight n) :
    (satakeTransform R qh qhi (fundamentalHeckeTk R qh n k)).coeff mu =
      if (isZeroOneWeight mu && decide (weightOnesCount mu = k)) = true then qh ^ (k * (n - k)) else 0 := by
  show deltaBHalf R qh qhi mu * (if (isZeroOneWeight mu && decide (weightOnesCount mu = k)) = true then
      ringPow R (R.mul qh qh) (hermiteFreeParams mu) else R.zero) = _
  split_ifs with hc
  · rw [Bool.and_eq_true, zo_iff, decide_eq_true_eq, ones_eq] at hc
    obtain ⟨hzo, hk⟩ := hc
    have hkey := key_comb n mu hzo
    rw [hk] at hkey
    have hkn : k ≤ n := hk ▸ ones_le mu
    rw [delta_eq R qh qhi hq, ringPow_eq, herm_eq]
    have e1 : (R.mul qh qh) ^ Hm mu = ((mkU R qh qhi hq ^ ((2 * Hm mu : ℕ) : ℤ) : R.Carrierˣ) : R.Carrier) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, rM, sq]; rfl
    rw [e1, ← Units.val_mul, ← zpow_add]
    have e2 : -twoRhoPair mu + ((2 * Hm mu : ℕ) : ℤ) = ((k * (n - k) : ℕ) : ℤ) := by
      rw [twoRho_eq]
      push_cast [Nat.cast_sub hkn]
      unfold Tm at hkey
      linarith
    rw [e2, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · exact mul_zero _

theorem elemSym_coeff (R : CommRingR) (n k : ℕ) (mu : Weight n) :
    (elemSym R n k).coeff mu =
      if (isZeroOneWeight mu && decide (weightOnesCount mu = k)) = true then 1 else 0 := rfl

theorem zo_perm {n : ℕ} (w : WeylPerm n) (mu : Weight n) :
    isZeroOneWeight (weylAct w mu) = isZeroOneWeight mu := by
  rw [Bool.eq_iff_iff, zo_iff, zo_iff]
  constructor
  · intro h i; have := h (w.toFun i); simp only [weylAct, w.left_inv] at this; exact this
  · intro h i; exact h _

def permEquiv {n : ℕ} (w : WeylPerm n) : Fin n ≃ Fin n :=
  ⟨w.invFun, w.toFun, fun x => w.right_inv x, fun x => w.left_inv x⟩

theorem ones_perm {n : ℕ} (w : WeylPerm n) (mu : Weight n) :
    weightOnesCount (weylAct w mu) = weightOnesCount mu := by
  rw [ones_eq, ones_eq]
  exact Equiv.sum_comp (permEquiv w) (fun i => if mu i = 1 then 1 else 0)

theorem sum_rho_zero (n : ℕ) : ∑ i : Fin n, (((n : ℤ) - 1) - 2 * (i : ℤ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((n : ℤ) - 1) - 2 * (i : ℤ)) n]
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 * (i : ℤ) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_range]
  simp

theorem SdetInv_toA (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) (n : ℕ) :
    toA (satakeTransform R qh qhi (detInv R n)) = AddMonoidAlgebra.single (fun _ => -1) 1 := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [toA_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  show deltaBHalf R qh qhi mu * (if weightEqBool mu (fun _ => -1) then R.one else R.zero) = _
  by_cases h : mu = fun _ => -1
  · rw [if_pos ((weightEqBool_iff _ _).mpr h), if_pos h.symm, h, delta_eq R qh qhi hq, twoRho_eq]
    have : ∑ i : Fin n, (((n : ℤ) - 1) - 2 * (i : ℤ)) * (-1) = 0 := by
      rw [← Finset.sum_mul, sum_rho_zero, zero_mul]
    rw [this]; simp; rfl
  · rw [if_neg (by rw [weightEqBool_iff]; exact h), if_neg (Ne.symm h)]
    exact mul_zero _

theorem STn_toA (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) (n : ℕ) :
    toA (satakeTransform R qh qhi (fundamentalHeckeTk R qh n n)) = AddMonoidAlgebra.single (fun _ => 1) 1 := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [toA_coeff, STk_coeff R qh qhi hq, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (isZeroOneWeight mu && decide (weightOnesCount mu = n)) = true ↔ (fun _ => (1 : ℤ)) = mu := by
    rw [Bool.and_eq_true, zo_iff, decide_eq_true_eq, ones_eq]
    constructor
    · rintro ⟨_, h2⟩
      have h3 : ∀ i ∈ Finset.univ, (if mu i = 1 then 1 else 0 : ℕ) ≤ 1 := fun i _ => by split_ifs <;> omega
      have h4 := (Finset.sum_eq_sum_iff_of_le h3).mp (by rw [h2]; simp)
      funext i
      have := h4 i (Finset.mem_univ _)
      split_ifs at this with h5
      exact h5.symm
    · intro h; subst h; simp
  by_cases h : (fun _ => (1 : ℤ)) = mu
  · rw [if_pos (hiff.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem part2 (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) (n k : ℕ) (_hk : k ≤ n) :
    lpEq (satakeTransform R qh qhi (fundamentalHeckeTk R qh n k))
      (lpMul (lpConst R n (ringPow R qh (k * (n - k)))) (elemSym R n k)) ∧
    IsWeylInv (satakeTransform R qh qhi (fundamentalHeckeTk R qh n k)) ∧
    IsWeylInv (satakeTransform R qh qhi (detInv R n)) ∧
    lpEq (lpMul (satakeTransform R qh qhi (fundamentalHeckeTk R qh n n))
          (satakeTransform R qh qhi (detInv R n)))
      (lpConst R n R.one) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mu
    rw [STk_coeff R qh qhi hq, ← toA_coeff (lpMul _ _), toA_mul, toA_const,
      AddMonoidAlgebra.coeff_single_zero_mul, toA_coeff, elemSym_coeff, ringPow_eq]
    split_ifs <;> simp
  · intro w mu
    rw [STk_coeff R qh qhi hq, STk_coeff R qh qhi hq, zo_perm, ones_perm]
  · intro w mu
    show deltaBHalf R qh qhi (weylAct w mu) * (if weightEqBool (weylAct w mu) (fun _ => -1) then R.one else R.zero) =
      deltaBHalf R qh qhi mu * (if weightEqBool mu (fun _ => -1) then R.one else R.zero)
    by_cases h : mu = fun _ => -1
    · have h' : weylAct w mu = fun _ => -1 := by funext i; simp [weylAct, h]
      rw [h', h]
    · have h' : weylAct w mu ≠ fun _ => -1 := by
        intro h2; apply h; funext i
        have := congrFun h2 (w.toFun i); simp only [weylAct, w.left_inv] at this; exact this
      rw [if_neg (by rw [weightEqBool_iff]; exact h'), if_neg (by rw [weightEqBool_iff]; exact h)]
      rw [rZ, mul_zero, mul_zero]
  · rw [lpEq_iff, toA_mul, STn_toA R qh qhi hq, SdetInv_toA R qh qhi hq, toA_const,
      AddMonoidAlgebra.single_mul_single]
    congr 1
    exact mul_one _

def w20 : Weight 2 := fun i => if i.val = 0 then 2 else 0
def w11 : Weight 2 := fun _ => 1
def w02 : Weight 2 := fun i => if i.val = 0 then 0 else 2
def w10 : Weight 2 := fun i => if i.val = 0 then 1 else 0
def w01 : Weight 2 := fun i => if i.val = 0 then 0 else 1

theorem wext {a b : Weight 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i; fin_cases i
  · exact h0
  · exact h1

theorem ST1_toA (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) :
    toA (satakeTransform R qh qhi (fundamentalHeckeTk R qh 2 1)) =
      AddMonoidAlgebra.single w10 qh + AddMonoidAlgebra.single w01 qh := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [toA_coeff, STk_coeff R qh qhi hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  have hc : (isZeroOneWeight mu && decide (weightOnesCount mu = 1)) = true ↔ (mu = w10 ∨ mu = w01) := by
    rw [Bool.and_eq_true, zo_iff, decide_eq_true_eq, ones_eq, Fin.forall_fin_two, Fin.sum_univ_two]
    constructor
    · rintro ⟨⟨h0 | h0, h1 | h1⟩, h⟩ <;> simp [h0, h1] at h
      · right; exact wext (by simp [w01, h0]) (by simp [w01, h1])
      · left; exact wext (by simp [w10, h0]) (by simp [w10, h1])
    · rintro (h | h) <;> subst h <;> simp [w10, w01]
  have hd : w10 ≠ w01 := fun h => by have := congrFun h 0; simp [w10, w01] at this
  by_cases h1 : mu = w10
  · subst h1; rw [if_pos (hc.mpr (Or.inl rfl)), if_pos rfl, if_neg hd.symm]; simp
  · by_cases h2 : mu = w01
    · subst h2; rw [if_pos (hc.mpr (Or.inr rfl)), if_pos rfl, if_neg hd]; simp
    · rw [if_neg (fun h => by rcases hc.mp h with h | h <;> contradiction), if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
      simp

theorem ucalc1 {K : Type} [CommRing K] (u : Kˣ) : (↑u⁻¹ : K) ^ 2 * (↑u * ↑u * (↑u * ↑u)) = ↑u * ↑u := by
  have h : (↑u⁻¹ : K) * ↑u = 1 := u.inv_mul
  linear_combination ((↑u : K) ^ 2 * ((↑u⁻¹ : K) * ↑u + 1)) * h

theorem T20_toA (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) :
    toA (satakeTransform R qh qhi (gl2HeckeT20 R qh)) =
      AddMonoidAlgebra.single w20 (qh * qh) + AddMonoidAlgebra.single w11 (qh * qh - 1) +
        AddMonoidAlgebra.single w02 (qh * qh) := by
  apply AddMonoidAlgebra.ext; ext mu
  rw [toA_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  show deltaBHalf R qh qhi mu * (if weightEqBool mu w20 then R.mul (R.mul qh qh) (R.mul qh qh)
    else if weightEqBool mu w11 then R.add (R.mul qh qh) (R.neg R.one)
    else if weightEqBool mu w02 then R.one else R.zero) = _
  have U1 : ((mkU R qh qhi hq : R.Carrierˣ) : R.Carrier) = qh := rfl
  have d12 : w20 ≠ w11 := fun h => by have := congrFun h 0; simp [w20, w11] at this
  have d13 : w20 ≠ w02 := fun h => by have := congrFun h 0; simp [w20, w02] at this
  have d23 : w11 ≠ w02 := fun h => by have := congrFun h 0; simp [w11, w02] at this
  by_cases h1 : mu = w20
  · subst h1
    rw [if_pos ((weightEqBool_iff _ _).mpr rfl), if_pos rfl, if_neg (Ne.symm d12), if_neg (Ne.symm d13)]
    rw [delta_eq R qh qhi hq, twoRho_eq]
    simp only [Fin.sum_univ_two, w20, rM]
    norm_num
    exact ucalc1 _
  · by_cases h2 : mu = w11
    · subst h2
      rw [if_neg (by rw [weightEqBool_iff]; exact Ne.symm d12), if_pos ((weightEqBool_iff _ _).mpr rfl),
        if_neg d12, if_pos rfl, if_neg d23.symm]
      rw [delta_eq R qh qhi hq, twoRho_eq]
      simp only [Fin.sum_univ_two, w11, rM, rA, rN, rO]
      norm_num
      ring
    · by_cases h3 : mu = w02
      · subst h3
        rw [if_neg (by rw [weightEqBool_iff]; exact Ne.symm d13), if_neg (by rw [weightEqBool_iff]; exact Ne.symm d23),
          if_pos ((weightEqBool_iff _ _).mpr rfl), if_neg d13, if_neg d23, if_pos rfl]
        rw [delta_eq R qh qhi hq, twoRho_eq]
        simp only [Fin.sum_univ_two, w02, rO]
        norm_num
        rw [sq]; rfl
      · rw [if_neg (by rw [weightEqBool_iff]; exact h1), if_neg (by rw [weightEqBool_iff]; exact h2),
          if_neg (by rw [weightEqBool_iff]; exact h3), if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3)]
        rw [rZ]; simp

theorem gl2 (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one) :
    lpEq (satakeTransform R qh qhi (gl2HeckeT20 R qh))
        (lpAdd
          (lpMul (satakeTransform R qh qhi (fundamentalHeckeTk R qh 2 1))
                 (satakeTransform R qh qhi (fundamentalHeckeTk R qh 2 1)))
          (lpMul (lpConst R 2 (R.neg (R.add (R.mul qh qh) R.one)))
                 (satakeTransform R qh qhi (fundamentalHeckeTk R qh 2 2)))) := by
  rw [lpEq_iff, toA_add, toA_mul, toA_mul, toA_const, T20_toA R qh qhi hq, ST1_toA R qh qhi hq,
    STn_toA R qh qhi hq]
  have e1 : w10 + w10 = w20 := wext (by simp [w10, w20]) (by simp [w10, w20])
  have e2 : w10 + w01 = w11 := wext (by simp [w10, w01, w11]) (by simp [w10, w01, w11])
  have e3 : w01 + w10 = w11 := wext (by simp [w10, w01, w11]) (by simp [w10, w01, w11])
  have e4 : w01 + w01 = w02 := wext (by simp [w01, w02]) (by simp [w01, w02])
  have e5 : (0 : Weight 2) + (fun _ => 1) = w11 := by funext i; simp [w11]
  rw [add_mul, mul_add, mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    e1, e2, e3, e4, e5]
  have e6 : R.neg (R.add (R.mul qh qh) R.one) * 1 = -(qh * qh + 1) := by rw [mul_one]; rfl
  rw [e6]
  calc AddMonoidAlgebra.single w20 (qh * qh) + AddMonoidAlgebra.single w11 (qh * qh - 1) +
        AddMonoidAlgebra.single w02 (qh * qh)
      = AddMonoidAlgebra.single w20 (qh * qh) + (AddMonoidAlgebra.single w11 (qh * qh) +
          AddMonoidAlgebra.single w11 (qh * qh) + AddMonoidAlgebra.single w11 (-(qh * qh + 1))) +
          AddMonoidAlgebra.single w02 (qh * qh) := by
        rw [← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]; congr 3; ring
    _ = _ := by abel

theorem prefix_eq {n : ℕ} (mu : Weight n) (r : ℕ) :
    prefixSum mu r = ∑ i : Fin n, if i.val < r then mu i else 0 := by
  rw [prefixSum, intListSum_eq, Fin.sum_univ_def]

theorem mu_prefix {n : ℕ} (mu : Weight n) (i : Fin n) :
    mu i = prefixSum mu (i.val + 1) - prefixSum mu i.val := by
  rw [prefix_eq, prefix_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    have : b.val ≠ i.val := fun h => hb (Fin.ext h)
    by_cases h1 : b.val < i.val
    · rw [if_pos (by omega), if_pos h1, sub_self]
    · rw [if_neg (by omega), if_neg h1, sub_self]
  · simp

def Phi {n : ℕ} (mu : Weight n) : ℤ := ∑ r ∈ Finset.range (n + 1), prefixSum mu r

theorem phi_le {n : ℕ} (mu lam : Weight n) (h : DomLe mu lam) : Phi mu ≤ Phi lam :=
  Finset.sum_le_sum (fun r hr => h.1 r (by simp at hr; omega))

theorem phi_eq {n : ℕ} (mu lam : Weight n) (h : DomLe mu lam) (he : Phi lam ≤ Phi mu) : mu = lam := by
  have h2 := (Finset.sum_eq_sum_iff_of_le (fun r hr => h.1 r (by simp at hr; omega))).mp
    (le_antisymm (phi_le mu lam h) he)
  funext i
  rw [mu_prefix mu i, mu_prefix lam i, h2 _ (by simp), h2 _ (by simp)]

theorem lcs_coeff (R : CommRingR) (qh qhi : R.Carrier) {n : ℕ} (B : Weight n → LaurentPoly R n)
    (terms : List (Weight n × R.Carrier)) (mu : Weight n) :
    (toA (linearCombSatake R qh qhi B terms)).coeff mu =
      (terms.map (fun tc => tc.2 * (satakeTransform R qh qhi (B tc.1)).coeff mu)).sum := by
  induction terms with
  | nil =>
    show (toA (lpConst R n R.zero)).coeff mu = 0
    rw [toA_const, rZ]; simp
  | cons tc rest ih =>
    show (toA (lpAdd (lpMul (lpConst R n tc.2) (satakeTransform R qh qhi (B tc.1)))
      (linearCombSatake R qh qhi B rest))).coeff mu = _
    rw [toA_add, toA_mul, toA_const, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single_zero_mul, ih, List.map_cons, List.sum_cons, toA_coeff]

open Classical in
theorem part4a (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one)
    (n : ℕ) (B : Weight n → LaurentPoly R n) (hB : IsDominanceTriangular R qh qhi B)
    (terms : List (Weight n × R.Carrier)) (hnd : (terms.map Prod.fst).Nodup)
    (hdom : ∀ tc ∈ terms, IsDom tc.1)
    (hz : lpEq (linearCombSatake R qh qhi B terms) (lpConst R n R.zero)) :
    ∀ tc ∈ terms, tc.2 = R.zero := by
  intro tc htc
  by_contra hne
  set S := terms.toFinset.filter (fun tc => tc.2 ≠ 0) with hS
  have hSne : S.Nonempty := ⟨tc, by rw [hS, Finset.mem_filter, List.mem_toFinset]; exact ⟨htc, hne⟩⟩
  obtain ⟨ts, hts, hmax⟩ := Finset.exists_max_image S (fun tc => Phi tc.1) hSne
  rw [hS, Finset.mem_filter, List.mem_toFinset] at hts
  have hnd' : terms.Nodup := List.Nodup.of_map _ hnd
  have hc := hz ts.1
  rw [← toA_coeff, lcs_coeff, ← toA_coeff, toA_const] at hc
  rw [rZ] at hc
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_zero, Finsupp.zero_apply] at hc
  rw [← List.sum_toFinset _ hnd'] at hc
  rw [Finset.sum_eq_single ts] at hc
  · have hlead := (hB ts.1 (hdom ts hts.1)).2
    rw [hlead, ringZPow_eq R qh qhi hq] at hc
    apply hts.2
    have := congrArg (fun x : R.Carrier => x * (((mkU R qh qhi hq ^ twoRhoPair ts.1)⁻¹ : R.Carrierˣ) : R.Carrier)) hc
    simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
    exact this
  · intro b hb hbne
    rw [List.mem_toFinset] at hb
    by_cases hb2 : b.2 = 0
    · rw [hb2, zero_mul]
    · by_cases hb3 : (satakeTransform R qh qhi (B b.1)).coeff ts.1 = 0
      · rw [hb3, mul_zero]
      · exfalso
        have hdl := (hB b.1 (hdom b hb)).1 ts.1 hb3
        have hbS : b ∈ S := by rw [hS, Finset.mem_filter, List.mem_toFinset]; exact ⟨hb, hb2⟩
        have heq := phi_eq ts.1 b.1 hdl (hmax b hbS)
        exact hbne (List.inj_on_of_nodup_map hnd hb hts.1 heq.symm)
  · intro h; exact absurd (List.mem_toFinset.mpr hts.1) h

noncomputable def ofA {R : CommRingR} {n : ℕ} (x : AddMonoidAlgebra R.Carrier (Weight n)) : LaurentPoly R n where
  coeff := x.coeff
  supp := x.coeff.support.toList
  supp_nodup := Finset.nodup_toList _
  supp_spec := fun mu h => Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr h)

theorem toA_ofA {R : CommRingR} {n : ℕ} (x : AddMonoidAlgebra R.Carrier (Weight n)) : toA (ofA x) = x := by
  apply AddMonoidAlgebra.ext; ext mu; rfl

theorem insub_of_mem (R : CommRingR) (n : ℕ) (gens : List (LaurentPoly R n))
    (x : AddMonoidAlgebra R.Carrier (Weight n))
    (hx : x ∈ Algebra.adjoin R.Carrier (toA '' {g | g ∈ gens})) :
    ∀ p : LaurentPoly R n, toA p = x → InSubalg R n gens p := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨g, hg, rfl⟩ := hy
    intro p hp
    exact InSubalg.gen g hg p ((lpEq_iff _ _).mpr hp)
  | algebraMap r =>
    intro p hp
    refine InSubalg.const r p ((lpEq_iff _ _).mpr ?_)
    rw [hp, toA_const]; rfl
  | add y z _ _ hy hz =>
    intro p hp
    refine InSubalg.add (hy (ofA y) (toA_ofA y)) (hz (ofA z) (toA_ofA z)) ((lpEq_iff _ _).mpr ?_)
    rw [hp, toA_add, toA_ofA, toA_ofA]
  | mul y z _ _ hy hz =>
    intro p hp
    refine InSubalg.mul (hy (ofA y) (toA_ofA y)) (hz (ofA z) (toA_ofA z)) ((lpEq_iff _ _).mpr ?_)
    rw [hp, toA_mul, toA_ofA, toA_ofA]

section sym
variable (K : Type) [CommRing K] (n : ℕ)

def iota : (Fin n →₀ ℕ) →+ (Fin n → ℤ) where
  toFun d i := (d i : ℤ)
  map_zero' := by funext i; simp
  map_add' := by intro a b; funext i; simp

theorem iota_inj : Function.Injective (iota n) := by
  intro a b h
  ext i
  have := congrFun h i
  simp only [iota, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  exact_mod_cast this

noncomputable def phiR : MvPolynomial (Fin n) K →+* AddMonoidAlgebra K (Fin n → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K (iota n)

noncomputable def phi : MvPolynomial (Fin n) K →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  { phiR K n with
    commutes' := by
      intro r
      show AddMonoidAlgebra.mapDomain (iota n) (MvPolynomial.C r) = _
      rw [MvPolynomial.C_apply, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.mapDomain_single,
        map_zero]
      rfl }

theorem phi_monomial (d : Fin n →₀ ℕ) (c : K) :
    phi K n (MvPolynomial.monomial d c) = AddMonoidAlgebra.single (iota n d) c := by
  show AddMonoidAlgebra.mapDomain (iota n) (MvPolynomial.monomial d c) = _
  rw [← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.mapDomain_single]

theorem phi_inj : Function.Injective (phi K n) := by
  show Function.Injective (AddMonoidAlgebra.mapDomain (R := K) (iota n))
  exact AddMonoidAlgebra.mapDomain_injective (iota_inj n)

def eS (σ : Equiv.Perm (Fin n)) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun mu i := mu (σ.symm i)
  map_zero' := rfl
  map_add' := fun _ _ => rfl

noncomputable def Ps (σ : Equiv.Perm (Fin n)) : AddMonoidAlgebra K (Fin n → ℤ) →+* AddMonoidAlgebra K (Fin n → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K (eS n σ)

theorem eS_inj (σ : Equiv.Perm (Fin n)) : Function.Injective (eS n σ) := by
  intro a b h; funext i
  have := congrFun h (σ i)
  simpa [eS] using this

theorem phi_rename (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) K) :
    phi K n (MvPolynomial.rename σ P) = Ps K n σ (phi K n P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.rename_monomial, phi_monomial, phi_monomial]
    show _ = AddMonoidAlgebra.mapDomain (eS n σ) _
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext i
    simp only [iota, eS, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    conv_lhs => rw [show i = σ (σ.symm i) by simp]
    exact Finsupp.mapDomain_apply σ.injective d (σ.symm i)
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem Ps_sym (σ : Equiv.Perm (Fin n)) (x : AddMonoidAlgebra K (Fin n → ℤ))
    (hx : ∀ τ : Equiv.Perm (Fin n), ∀ mu, x.coeff (eS n τ mu) = x.coeff mu) : Ps K n σ x = x := by
  apply AddMonoidAlgebra.ext; ext mu
  show (Finsupp.mapDomain (eS n σ) x.coeff) mu = _
  have h1 : mu = eS n σ (eS n σ⁻¹ mu) := by funext i; simp [eS, Equiv.Perm.inv_def]
  rw [h1, Finsupp.mapDomain_apply (eS_inj n σ), ← h1, hx]

def ind (t : Finset (Fin n)) : Fin n → ℤ := fun j => if j ∈ t then 1 else 0

theorem iota_sum (t : Finset (Fin n)) : iota n (∑ i ∈ t, Finsupp.single i 1) = ind n t := by
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply, iota, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ind]
  simp [Finsupp.single_apply]

theorem phi_esymm_coeff (k : ℕ) (mu : Fin n → ℤ) :
    (phi K n (MvPolynomial.esymm (Fin n) K k)).coeff mu =
      if (isZeroOneWeight mu && decide (weightOnesCount mu = k)) = true then 1 else 0 := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial, map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [phi_monomial, iota_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hcard : ∀ t : Finset (Fin n), ind n t = mu → weightOnesCount mu = t.card := by
    intro t ht
    rw [ones_eq, ← ht, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext j; simp [ind]
  split_ifs with hc
  · rw [Bool.and_eq_true, zo_iff, decide_eq_true_eq] at hc
    obtain ⟨hzo, hk⟩ := hc
    set t0 := Finset.univ.filter (fun j => mu j = 1) with ht0
    have hind : ind n t0 = mu := by
      funext j; simp only [ind, ht0, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hzo j with h | h <;> simp [h]
    have ht0k : t0 ∈ Finset.powersetCard k Finset.univ := by
      rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
      rw [← hk, hcard t0 hind]
    rw [Finset.sum_eq_single t0]
    · rw [if_pos hind]
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb
      ext j
      have h1 := congrFun h j
      have h2 := congrFun hind j
      simp only [ind] at h1 h2
      constructor
      · intro hj; rw [if_pos hj] at h1; rw [← h1] at h2; by_contra h3; rw [if_neg h3] at h2; omega
      · intro hj; rw [if_pos hj] at h2; rw [← h2] at h1; by_contra h3; rw [if_neg h3] at h1; omega
    · intro h; exact absurd ht0k h
  · apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    intro h
    apply hc
    rw [Bool.and_eq_true, zo_iff, decide_eq_true_eq]
    refine ⟨fun j => ?_, ?_⟩
    · rw [← h]; simp only [ind]; split_ifs <;> simp
    · rw [hcard t h]; exact (Finset.mem_powersetCard.mp ht).2

theorem exists_poly (x : AddMonoidAlgebra K (Fin n → ℤ)) : ∃ (m : ℕ) (P : MvPolynomial (Fin n) K),
    phi K n P = x * AddMonoidAlgebra.single (fun _ => (m : ℤ)) 1 := by
  classical
  set m : ℕ := ∑ mu ∈ x.coeff.support, ∑ i, (mu i).natAbs with hm
  have hle : ∀ mu ∈ x.coeff.support, ∀ i, 0 ≤ mu i + m := by
    intro mu hmu i
    have h1 : (mu i).natAbs ≤ ∑ i, (mu i).natAbs :=
      Finset.single_le_sum (f := fun i => (mu i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ i, (mu i).natAbs ≤ m :=
      Finset.single_le_sum (f := fun mu : Fin n → ℤ => ∑ i, (mu i).natAbs) (fun _ _ => Nat.zero_le _) hmu
    have h3 : -(mu i) ≤ ((mu i).natAbs : ℤ) := by omega
    omega
  refine ⟨m, ∑ mu ∈ x.coeff.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (mu i + m).toNat)) (x.coeff mu), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro mu hmu
  rw [phi_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  simp only [iota, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply]
  exact Int.toNat_of_nonneg (hle mu hmu i)

theorem sym_mem (x : AddMonoidAlgebra K (Fin n → ℤ))
    (hx : ∀ τ : Equiv.Perm (Fin n), ∀ mu, x.coeff (eS n τ mu) = x.coeff mu)
    (S : Subalgebra K (AddMonoidAlgebra K (Fin n → ℤ)))
    (hE : ∀ i : Fin n, phi K n (MvPolynomial.esymm (Fin n) K (i + 1)) ∈ S)
    (hD : AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (1 : K) ∈ S) : x ∈ S := by
  obtain ⟨m, P, hP⟩ := exists_poly K n x
  have hDm : ∀ σ, Ps K n σ (AddMonoidAlgebra.single (fun _ => (m : ℤ)) (1 : K)) =
      AddMonoidAlgebra.single (fun _ => (m : ℤ)) 1 := by
    intro σ
    show AddMonoidAlgebra.mapDomain (eS n σ) _ = _
    rw [AddMonoidAlgebra.mapDomain_single]; rfl
  have hsym : P ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    apply phi_inj K n
    rw [phi_rename, hP, map_mul, hDm, Ps_sym K n σ x hx]
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := K) (n := n) (by simp) ⟨P, hsym⟩
  have hPQ : P = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) K (i + 1)) Q := by
    rw [← MvPolynomial.esymmAlgHom_apply, hQ]
  have hphiP : phi K n P ∈ S := by
    rw [hPQ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have h1 : (MvPolynomial.aeval fun i : Fin n => phi K n (MvPolynomial.esymm (Fin n) K (i + 1))) Q ∈
        Algebra.adjoin K (Set.range fun i : Fin n => phi K n (MvPolynomial.esymm (Fin n) K (i + 1))) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
    exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hE i) h1
  have hx' : x = phi K n P * AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (1 : K) ^ m := by
    rw [hP, mul_assoc, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    have : ((fun _ => (m : ℤ)) + m • (fun _ => (-1 : ℤ)) : Fin n → ℤ) = 0 := by
      funext i; simp
    rw [this, ← AddMonoidAlgebra.one_def, mul_one]
  rw [hx']
  exact S.mul_mem hphiP (S.pow_mem hD m)

end sym

theorem part3 (R : CommRingR) (qh qhi : R.Carrier) (hq : R.mul qh qhi = R.one)
    (n : ℕ) (p : LaurentPoly R n) (hp : IsWeylInv p) :
    InSubalg R n (fundamentalSatakeGens R qh qhi n) p := by
  apply insub_of_mem R n _ (toA p) _ p rfl
  set S := Algebra.adjoin R.Carrier (toA '' {g | g ∈ fundamentalSatakeGens R qh qhi n}) with hS
  have hgen : ∀ g ∈ fundamentalSatakeGens R qh qhi n, toA g ∈ S :=
    fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  apply sym_mem R.Carrier n (toA p)
  · intro τ mu
    rw [toA_coeff, toA_coeff]
    exact hp ⟨τ, τ.symm, τ.symm_apply_apply, τ.apply_symm_apply⟩ mu
  · intro i
    have hk : (i : ℕ) + 1 ≤ n := i.2
    have he : phi R.Carrier n (MvPolynomial.esymm (Fin n) R.Carrier ((i : ℕ) + 1)) =
        toA (elemSym R n ((i : ℕ) + 1)) := by
      apply AddMonoidAlgebra.ext; ext mu
      rw [phi_esymm_coeff, toA_coeff, elemSym_coeff]
    rw [he]
    have h2 := ((lpEq_iff _ _).mp (part2 R qh qhi hq n ((i : ℕ) + 1) hk).1)
    rw [toA_mul, toA_const] at h2
    set N := ((i : ℕ) + 1) * (n - ((i : ℕ) + 1))
    have h3 : toA (elemSym R n ((i : ℕ) + 1)) = AddMonoidAlgebra.single 0 (qhi ^ N) *
        toA (satakeTransform R qh qhi (fundamentalHeckeTk R qh n ((i : ℕ) + 1))) := by
      rw [h2, ← mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero, ringPow_eq, ← mul_pow,
        mul_comm qhi qh]
      have : qh * qhi = 1 := hq
      rw [this, one_pow, ← AddMonoidAlgebra.one_def, one_mul]
    rw [h3]
    refine S.mul_mem ?_ (hgen _ ?_)
    · exact S.algebraMap_mem (qhi ^ N)
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · rw [← SdetInv_toA R qh qhi hq n]
    exact hgen _ List.mem_cons_self

end X322C

theorem OMA.solution : type_of% @OMA.S_mo_419199.main :=
  ⟨fun R qh qhi hq n f1 f2 chi => X322C.part1 R qh qhi hq n f1 f2 chi,
   fun R qh qhi hq n k hk => X322C.part2 R qh qhi hq n k hk,
   fun R qh qhi hq n p hp => X322C.part3 R qh qhi hq n p hp,
   ⟨fun R qh qhi hq n B hB terms hnd hdom hz => X322C.part4a R qh qhi hq n B hB terms hnd hdom hz,
    fun R qh qhi hq => X322C.gl2 R qh qhi hq⟩⟩
