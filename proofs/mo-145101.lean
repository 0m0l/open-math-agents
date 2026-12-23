import OMAStatements.S_mo_145101
import Mathlib

namespace OMA.Mo145101
open S_mo_145101 LaurentPolynomial
abbrev R := LaurentPolynomial ℚ
noncomputable section

abbrev t (j : ℤ) : R := T j
def d : R := t 1 - t (-1)
theorem t_add (a b : ℤ) : t (a+b) = t a * t b := T_add a b
@[simp] theorem t_zero : t 0 = 1 := T_zero

theorem coeff_t (a b : ℤ) : (t a).coeff b = if a = b then 1 else 0 := by
  classical
  simp only [t, T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem d_ne : d ≠ 0 := by
  intro h
  have hc := congrArg (fun p : R => p.coeff 1) h
  change (t 1).coeff 1 - (t (-1)).coeff 1 = 0 at hc
  norm_num [coeff_t] at hc

@[simp] theorem q_zero : qInt 0 = 0 := by simp [qInt]

theorem q_succ (m : ℕ) : qInt (m+1) = t m + t (-1) * qInt m := by
  simp only [qInt, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    Int.ofNat_zero, mul_zero, sub_zero, add_sub_cancel_right,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← T_add]
  change T ((m : ℤ) - 2 * ((j.val + 1 : ℕ) : ℤ)) =
    T (-1 + ((m : ℤ) - 1 - 2 * (j.val : ℤ)))
  congr 1
  omega

theorem dq (m : ℕ) : d * qInt m = t m - t (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [q_succ]
    calc
      _ = d * t m + t (-1) * (d * qInt m) := by ring
      _ = _ := by
        rw [ih]
        simp only [d, Nat.cast_succ, mul_sub, sub_mul, ← t_add]
        have h₁ : (1 : ℤ) + m = (m : ℤ)+1 := by omega
        have h₂ : (-1 : ℤ) + -(m : ℤ) = -((m : ℤ)+1) := by omega
        rw [h₁, h₂]
        ring

theorem q_comm (a b : ℕ) :
    d * (qInt a * qInt (b+1) - qInt b * qInt (a+1)) =
      t ((a : ℤ)-b) - t ((b : ℤ)-a) := by
  apply mul_left_cancel₀ d_ne
  calc
    _ = (d * qInt a) * (d * qInt (b+1)) -
        (d * qInt b) * (d * qInt (a+1)) := by ring
    _ = _ := by
      rw [dq a, dq (b+1), dq b, dq (a+1)]
      simp only [Nat.cast_add, Nat.cast_one, d, neg_add_rev]
      rw [show (-(1 : ℤ)) + -(a : ℤ) = -(a : ℤ) + -1 by omega,
          show (-(1 : ℤ)) + -(b : ℤ) = -(b : ℤ) + -1 by omega,
          sub_eq_add_neg (a : ℤ) b, sub_eq_add_neg (b : ℤ) a]
      simp only [t_add]
      ring

theorem q_three : qInt 3 = t 2 + 1 + t (-2) := by
  unfold qInt
  norm_num [Fin.sum_univ_succ, t, add_assoc]

def ep (n : ℕ) : EvalMod n →ₗ[R] EvalMod n where
  toFun := evalE1 n
  map_add' v w := by ext k; simp only [evalE1, Pi.add_apply]; split <;> simp [mul_add]
  map_smul' c v := by
    ext k
    simp only [evalE1, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> simp [mul_left_comm]

def fp (n : ℕ) : EvalMod n →ₗ[R] EvalMod n where
  toFun := evalF1 n
  map_add' v w := by ext k; simp only [evalF1, Pi.add_apply]; split <;> simp [mul_add]
  map_smul' c v := by
    ext k
    simp only [evalF1, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> simp [mul_left_comm]

def wt (n : ℕ) (k : Fin (n+1)) : ℤ := n - 2 * (k.val : ℤ)

def kp (n : ℕ) (s : ℤ) : EvalMod n →ₗ[R] EvalMod n where
  toFun v k := t (s * wt n k) * v k
  map_add' v w := by ext; simp [mul_add]
  map_smul' c v := by ext; simp [smul_eq_mul, mul_left_comm]

theorem kp_one (n : ℕ) (v : EvalMod n) : kp n 1 v = evalT1 n v := by
  funext k
  change t (1 * wt n k) * v k = _
  simp [wt, evalT1]

theorem kp_neg (n : ℕ) (v : EvalMod n) : kp n (-1) v = evalT0 n v := by
  funext k
  change t ((-1) * wt n k) * v k = _
  rw [show (-1 : ℤ) * wt n k = 2 * (k.val : ℤ) - n by unfold wt; omega]
  rfl

theorem kp_inv (n : ℕ) (s : ℤ) (v : EvalMod n) : kp n (-s) (kp n s v) = v := by
  funext k
  change t (-s * wt n k) * (t (s * wt n k) * v k) = v k
  rw [← mul_assoc, ← T_add, neg_mul, neg_add_cancel, T_zero, one_mul]

theorem kep (n : ℕ) (s : ℤ) : kp n s * ep n = t (2*s) • (ep n * kp n s) := by
  apply LinearMap.ext
  intro v
  funext k
  change t (s * wt n k) * evalE1 n v k =
    t (2*s) * evalE1 n (kp n s v) k
  unfold evalE1
  split
  · rename_i h
    change t (s * wt n k) * (qInt (n-k.val) * v _) =
      t (2*s) * (qInt (n-k.val) * (t (s * wt n ⟨k.val+1,h⟩) * v _))
    rw [show s * wt n k = 2*s + s * wt n ⟨k.val+1,h⟩ by
      simp only [wt, Nat.cast_add, Nat.cast_one]; ring, t_add]
    ring
  · simp

theorem kfp (n : ℕ) (s : ℤ) : kp n s * fp n = t (-2*s) • (fp n * kp n s) := by
  apply LinearMap.ext
  intro v
  funext k
  change t (s * wt n k) * evalF1 n v k =
    t (-2*s) * evalF1 n (kp n s v) k
  unfold evalF1
  split
  · rename_i h
    let j : Fin (n+1) := ⟨k.val-1, Nat.lt_of_le_of_lt (Nat.sub_le ..) k.isLt⟩
    change t (s * wt n k) * (qInt k.val * v j) =
      t (-2*s) * (qInt k.val * (t (s * wt n j) * v j))
    have hj : (j.val : ℤ) = (k.val : ℤ) - 1 := by dsimp [j]; omega
    rw [show s * wt n k = -2*s + s * wt n j by simp only [wt, hj]; ring, t_add]
    ring
  · simp

theorem ef_at (n : ℕ) (v : EvalMod n) (k : Fin (n+1)) :
    evalE1 n (evalF1 n v) k = qInt (n-k.val) * qInt (k.val+1) * v k := by
  by_cases h : k.val+1 < n+1
  · simp [evalE1, evalF1, h, mul_assoc]
  · have hh : n-k.val = 0 := by have := k.isLt; omega
    simp [evalE1, h, hh]

theorem fe_at (n : ℕ) (v : EvalMod n) (k : Fin (n+1)) :
    evalF1 n (evalE1 n v) k = qInt k.val * qInt (n-k.val+1) * v k := by
  by_cases h : 0 < k.val
  · have hk := k.isLt
    have h₂ : n-(k.val-1) = n-k.val+1 := by omega
    have h₃ : k.val-1+1 = k.val := by omega
    simp [evalF1, evalE1, h, h₂, h₃, show k.val ≤ n by omega, mul_assoc]
  · have hh : k.val = 0 := by omega
    simp [evalF1, hh]

theorem ef_comm (n : ℕ) : d • (ep n * fp n - fp n * ep n) = kp n 1 - kp n (-1) := by
  apply LinearMap.ext
  intro v
  funext k
  change d * (evalE1 n (evalF1 n v) k - evalF1 n (evalE1 n v) k) =
    t (1 * wt n k) * v k - t ((-1) * wt n k) * v k
  rw [ef_at, fe_at, ← sub_mul, ← mul_assoc, q_comm, ← sub_mul]
  have hk := k.isLt
  have ha : ((n-k.val : ℕ) : ℤ) - (k.val : ℤ) = 1 * wt n k := by unfold wt; omega
  have hb : (k.val : ℤ) - ((n-k.val : ℕ) : ℤ) = (-1) * wt n k := by unfold wt; omega
  rw [ha, hb]

theorem serre_scalar (a : ℤ) (h : a = 2 ∨ a = -2) :
    (1 : R) + (1-qInt 3) * t a + t a * t a = 0 := by
  have hh : t (-2) * t 2 = 1 := by rw [← T_add]; norm_num
  rcases h with rfl | rfl
  · rw [q_three]; linear_combination -hh
  · rw [q_three]; linear_combination -hh

theorem serre_end {M : Type*} [AddCommGroup M] [Module R M]
    (e f k l : Module.End R M) (a b : ℤ)
    (ha : a = 2 ∨ a = -2) (hb : b = 2 ∨ b = -2)
    (hk : k*e = t a • (e*k)) (hl : l*e = t b • (e*l))
    (hc : d • (e*f-f*e) = k-l) :
    d • (e*e*e*f - qInt 3 • (e*e*f*e) + qInt 3 • (e*f*e*e) - f*e*e*e) = 0 := by
  let c := d • (e*f-f*e)
  have he (u : Module.End R M) (j : ℤ) (hj : u*e = t j • (e*u))
      (hs : 1 + (1-qInt 3) * t j + t j * t j = 0) :
      e*e*u + (1-qInt 3) • (e*u*e) + u*e*e = 0 := by
    have hu : e*u*e = t j • (e*e*u) := by
      rw [mul_assoc, hj, mul_smul_comm, ← mul_assoc]
    rw [hu, hj, smul_mul_assoc, hu, smul_smul, smul_smul]
    calc
      _ = (1 + (1-qInt 3) * t j + t j * t j) • (e*e*u) := by
        simp only [add_smul, one_smul]
      _ = 0 := by rw [hs, zero_smul]
  calc
    _ = e*e*c + (1-qInt 3) • (e*c*e) + c*e*e := by
      dsimp [c]
      simp only [mul_sub, sub_mul, smul_sub, smul_add, smul_smul, sub_smul,
        mul_smul_comm, smul_mul_assoc, mul_assoc]
      module
    _ = _ := by
      change e*e*(d • (e*f-f*e)) + (1-qInt 3) • (e*(d • (e*f-f*e))*e) +
        (d • (e*f-f*e))*e*e = 0
      rw [hc]
      simp only [mul_sub, sub_mul, smul_sub]
      have h₁ := he k a hk (serre_scalar a ha)
      have h₂ := he l b hl (serre_scalar b hb)
      calc
        _ = (e*e*k + (1-qInt 3) • (e*k*e) + k*e*e) -
            (e*e*l + (1-qInt 3) • (e*l*e) + l*e*e) := by abel
        _ = 0 := by rw [h₁, h₂, sub_zero]

theorem reg_one : IsRegularAtZero (1 : R) := by
  intro k hk
  rw [← t_zero, coeff_t, if_neg (by omega)]

theorem reg_zero : IsRegularAtZero (0 : R) := by intro k hk; rfl

@[simp] theorem eval_zero_one : evalZero (1 : R) = 1 := by
  unfold evalZero
  rw [← t_zero, coeff_t, if_pos rfl]

@[simp] theorem eval_zero_zero : evalZero (0 : R) = 0 := rfl

theorem eval_kash_e (n : ℕ) (k : Fin (n+1)) :
    evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
      (evalCrystalE n true k).elim 0 (evalCrystalBasis n) := by
  funext j
  unfold evalCrystalE evalModQ evalKashiwaraE1
  simp only [if_true]
  split <;> split <;>
    simp only [evalBasis, evalCrystalBasis, Option.elim, Pi.zero_apply] <;>
    (try split_ifs) <;> simp_all only [eval_zero_one, eval_zero_zero, Fin.ext_iff] <;> omega

theorem eval_kash_f (n : ℕ) (k : Fin (n+1)) :
    evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
      (evalCrystalF n true k).elim 0 (evalCrystalBasis n) := by
  funext j
  unfold evalCrystalF evalModQ evalKashiwaraF1
  simp only [if_true]
  split <;> split <;>
    simp only [evalBasis, evalCrystalBasis, Option.elim, Pi.zero_apply] <;>
    (try split_ifs) <;> simp_all only [eval_zero_one, eval_zero_zero, Fin.ext_iff] <;>
    have := j.isLt <;> have := k.isLt <;> omega

theorem eval_inverse (n : ℕ) (i : Bool) (p r : Fin (n+1)) :
    evalCrystalF n i p = some r ↔ evalCrystalE n i r = some p := by
  cases i <;> simp only [evalCrystalF, evalCrystalE, Bool.false_eq_true, if_false, if_true] <;>
    split <;> split <;> simp only [Option.some.injEq, reduceCtorEq, Fin.ext_iff] <;>
    have := p.isLt <;> have := r.isLt <;> (try constructor) <;> (try intro) <;> first | contradiction | omega

theorem aff_inverse (n : ℕ) (i : Bool) (p r : Fin (n+1) × ℤ) :
    affCrystalF n i p = some r ↔ affCrystalE n i r = some p := by
  rcases p with ⟨p,m⟩
  rcases r with ⟨r,j⟩
  cases i <;> simp only [affCrystalF, affCrystalE, Bool.false_eq_true, if_false, if_true] <;>
    split <;> split <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq,
      Fin.ext_iff] <;>
    have := p.isLt <;> have := r.isLt <;> (try constructor) <;> (try intro) <;> first | contradiction | omega

def push {α β : Type*} (f : α → Option β) (w : α → R) (v : α →₀ R) : β →₀ R :=
  v.sum fun p c => (f p).elim 0 fun r => Finsupp.single r (w p * c)

theorem push_at {α β : Type*} (f : α → Option β) (g : β → Option α)
    (w : α → R) (v : α →₀ R) (r : β)
    (hi : ∀ p r, f p = some r ↔ g r = some p) :
    push f w v r = (g r).elim 0 (fun p => w p * v p) := by
  classical
  unfold push Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  cases hg : g r with
  | none =>
    apply Finset.sum_eq_zero
    intro p hp
    cases hf : f p with
    | none => simp only [hf, Option.elim, Finsupp.zero_apply]
    | some a =>
      have h : a ≠ r := by
        intro he
        subst a
        have := (hi p r).mp hf
        simp [hg] at this
      simp only [hf, Option.elim, Finsupp.single_apply, if_neg h]
  | some p =>
    change _ = w p * v p
    have hf := (hi p r).mpr hg
    rw [Finset.sum_eq_single p]
    · simp [hf]
    · intro a _ ha
      cases hfa : f a with
      | none => simp only [hfa, Option.elim, Finsupp.zero_apply]
      | some b =>
        have h : b ≠ r := by
          intro he
          subst b
          have hh := (hi a r).mp hfa
          exact ha ((Option.some.inj (hg.symm.trans hh)).symm)
        simp only [hfa, Option.elim, Finsupp.single_apply, if_neg h]
    · intro hp
      have hv : v p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hf, hv]

theorem push_basis {α β : Type*} (f : α → Option β) (p : α) :
    push f (fun _ => 1) (Finsupp.single p 1) =
      (f p).elim 0 (fun r => Finsupp.single r 1) := by
  unfold push
  rw [Finsupp.sum_single_index]
  · simp
  · cases f p <;> simp

def slice {n : ℕ} (v : AffMod n) (m : ℤ) : EvalMod n :=
  fun k => v (k,m)

theorem diag_at {α : Type*} (w : α → R) (v : α →₀ R) (r : α) :
    (v.sum fun p c => Finsupp.single p (w p * c)) r = w r * v r := by
  exact push_at some some w v r (fun _ _ => by simp [eq_comm])

theorem t1_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affT1 n v) m = evalT1 n (slice v m) := by
  funext k
  exact diag_at _ v (k,m)

theorem t0_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affT0 n v) m = evalT0 n (slice v m) := by
  funext k
  exact diag_at _ v (k,m)

theorem d_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affD n v) m = t m • slice v m := by
  funext k
  exact diag_at _ v (k,m)

theorem push_e_at (n : ℕ) (i : Bool) (w : (Fin (n+1) × ℤ) → R) (v : AffMod n)
    (p : Fin (n+1) × ℤ) :
    push (affCrystalE n i) w v p = (affCrystalF n i p).elim 0 (fun r => w r * v r) :=
  push_at _ _ _ _ _ (fun r p => (aff_inverse n i p r).symm)

theorem push_f_at (n : ℕ) (i : Bool) (w : (Fin (n+1) × ℤ) → R) (v : AffMod n)
    (p : Fin (n+1) × ℤ) :
    push (affCrystalF n i) w v p = (affCrystalE n i p).elim 0 (fun r => w r * v r) :=
  push_at _ _ _ _ _ (aff_inverse n i)

theorem e1_push (n : ℕ) (v : AffMod n) :
    affE1 n v = push (affCrystalE n true) (fun p => qInt (n+1-p.1.val)) v := by
  unfold affE1 push
  congr 1
  funext p c
  simp only [affCrystalE, if_true]
  split <;> rfl

theorem f1_push (n : ℕ) (v : AffMod n) :
    affF1 n v = push (affCrystalF n true) (fun p => qInt (p.1.val+1)) v := by
  unfold affF1 push
  congr 1
  funext p c
  simp only [affCrystalF, if_true]
  split <;> rfl

theorem e0_push (n : ℕ) (v : AffMod n) :
    affE0 n v = push (affCrystalE n false) (fun p => qInt (p.1.val+1)) v := by
  unfold affE0 push
  congr 1
  funext p c
  simp only [affCrystalE, Bool.false_eq_true, if_false]
  split <;> rfl

theorem f0_push (n : ℕ) (v : AffMod n) :
    affF0 n v = push (affCrystalF n false) (fun p => qInt (n+1-p.1.val)) v := by
  unfold affF0 push
  congr 1
  funext p c
  simp only [affCrystalF, Bool.false_eq_true, if_false]
  split <;> rfl

theorem e1_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affE1 n v) m = evalE1 n (slice v m) := by
  funext k
  change affE1 n v (k,m) = _
  rw [e1_push, push_e_at]
  simp only [affCrystalF, if_true, evalE1]
  split <;> simp [slice]

theorem f1_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affF1 n v) m = evalF1 n (slice v m) := by
  funext k
  change affF1 n v (k,m) = _
  rw [f1_push, push_f_at]
  simp only [affCrystalE, if_true, evalF1]
  split
  · rename_i h
    simp [slice, Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
  · rfl

theorem e0_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affE0 n v) m = evalF1 n (slice v (m-1)) := by
  funext k
  change affE0 n v (k,m) = _
  rw [e0_push, push_e_at]
  simp only [affCrystalF, Bool.false_eq_true, if_false, evalF1]
  split
  · rename_i h
    simp [slice, Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
  · rfl

theorem f0_slice (n : ℕ) (v : AffMod n) (m : ℤ) :
    slice (affF0 n v) m = evalE1 n (slice v (m+1)) := by
  funext k
  change affF0 n v (k,m) = _
  rw [f0_push, push_f_at]
  simp only [affCrystalE, Bool.false_eq_true, if_false, evalE1]
  split <;> simp [slice]

theorem t_inj {a b : ℤ} (h : t a = t b) : a = b := by
  by_contra hab
  have hh := congrArg (fun p : R => p.coeff b) h
  simp only [coeff_t, if_neg hab] at hh
  exact zero_ne_one hh

theorem aff_infinite (n : ℕ) (S : Finset (AffMod n)) :
    ∃ w : AffMod n, ∀ c : S → R, ∑ s : S, c s • (s : AffMod n) ≠ w := by
  classical
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset (S.biUnion Finsupp.support)
  refine ⟨Finsupp.single p 1, fun c h => ?_⟩
  have he := congrArg (fun v : AffMod n => v p) h
  rw [Finsupp.finsetSum_apply, Finsupp.single_eq_same] at he
  have hz : (∑ s : S, (c s • (s : AffMod n)) p) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hs : p ∉ (s : AffMod n).support := by
      intro hh
      exact hp (Finset.mem_biUnion.mpr ⟨s, s.property, hh⟩)
    simp [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hs]
  exact zero_ne_one (hz.symm.trans he)

theorem aff_weight (n : ℕ) (μ m : ℤ) (v : AffMod n)
    (ht : affT1 n v = t μ • v) (hd : affD n v = t m • v) :
    (∃ k : Fin (n+1), (n : ℤ)-2*(k.val : ℤ) = μ ∧
      v = v (k,m) • affBasis n k m) ∨ v = 0 := by
  classical
  have labels (p : Fin (n+1) × ℤ) (hp : v p ≠ 0) : wt n p.1 = μ ∧ p.2 = m := by
    rcases p with ⟨k,j⟩
    have h₁ := congrFun (congrArg (fun w : AffMod n => slice w j) ht) k
    have h₂ := congrFun (congrArg (fun w : AffMod n => slice w j) hd) k
    rw [t1_slice] at h₁
    rw [d_slice] at h₂
    change t (wt n k) * v (k,j) = t μ * v (k,j) at h₁
    change t j * v (k,j) = t m * v (k,j) at h₂
    exact ⟨t_inj (mul_right_cancel₀ hp h₁), t_inj (mul_right_cancel₀ hp h₂)⟩
  by_cases hv : ∀ p, v p = 0
  · right
    apply Finsupp.ext
    exact hv
  · push Not at hv
    obtain ⟨⟨k,j⟩,hk⟩ := hv
    obtain ⟨hw,hm⟩ := labels (k,j) hk
    left
    refine ⟨k, hw, ?_⟩
    apply Finsupp.ext
    intro p
    by_cases h : p = (k,m)
    · subst p
      simp [affBasis, smul_eq_mul]
    · have hzero : v p = 0 := by
        by_contra hn
        obtain ⟨hw',hm'⟩ := labels p hn
        have hfirst : p.1 = k := by
          apply Fin.ext
          change wt n k = μ at hw
          unfold wt at hw hw'
          omega
        exact h (Prod.ext hfirst hm')
      simp [affBasis, Ne.symm h, hzero]

theorem adj_symm {n : ℕ} {p r : Fin (n+1) × ℤ} (h : AffCrystalAdj n p r) :
    AffCrystalAdj n r p := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.symm⟩

theorem path_symm {n : ℕ} {p r : Fin (n+1) × ℤ}
    (h : Relation.ReflTransGen (AffCrystalAdj n) p r) :
    Relation.ReflTransGen (AffCrystalAdj n) r p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (adj_symm h)

theorem connected (n : ℕ) :
    (∀ p r : Fin (n+1) × ℤ, Relation.ReflTransGen (AffCrystalAdj n) p r) ↔ 1 ≤ n := by
  let z : Fin (n+1) := ⟨0, by omega⟩
  constructor
  · intro h
    by_contra! hn
    have hz : n = 0 := by omega
    subst n
    have ha (p r : Fin 1 × ℤ) : ¬ AffCrystalAdj 0 p r := by
      have hp : p.1.val = 0 := by have := p.1.isLt; omega
      have hr : r.1.val = 0 := by have := r.1.isLt; omega
      rintro ⟨i,hi⟩
      cases i <;> simp [affCrystalF, hp] at hi
    have hd := (Relation.reflTransGen_iff_eq (ha (z,0))).mp (h (z,0) (z,1))
    exact one_ne_zero (congrArg Prod.snd hd)
  · intro hn
    let j : Fin (n+1) := ⟨1, by omega⟩
    have fstep (k : ℕ) (hk : k+1 < n+1) (m : ℤ) :
        AffCrystalAdj n (⟨k, by omega⟩,m) (⟨k+1,hk⟩,m) := by
      exact ⟨true, Or.inl (by simp [affCrystalF, hk])⟩
    have layer (k : ℕ) (hk : k < n+1) (m : ℤ) :
        Relation.ReflTransGen (AffCrystalAdj n) (z,m) (⟨k,hk⟩,m) := by
      induction k with
      | zero => exact .refl
      | succ k ih => exact (ih (by omega)).tail (fstep k hk m)
    have step (m : ℤ) : Relation.ReflTransGen (AffCrystalAdj n) (z,m) (z,m+1) := by
      have hd : AffCrystalAdj n (z,m) (j,m+1) := by
        refine ⟨false, Or.inr ?_⟩
        simp [affCrystalF, j, z]
      exact (Relation.ReflTransGen.single hd).tail
        (adj_symm (fstep 0 (by omega) (m+1)))
    have col (m : ℤ) : Relation.ReflTransGen (AffCrystalAdj n) (z,0) (z,m) := by
      induction m using Int.induction_on with
      | zero => exact .refl
      | succ m ih => exact ih.trans (step m)
      | pred m ih =>
        exact ih.trans (path_symm (by simpa using step (-(m : ℤ)-1)))
    rintro ⟨p,m⟩ ⟨r,l⟩
    exact (path_symm (layer p.val p.isLt m)).trans
      ((path_symm (col m)).trans ((col l).trans (layer r.val r.isLt l)))

theorem cancel_end {n : ℕ} (a : Module.End R (EvalMod n)) (h : d • a = 0) : a = 0 := by
  apply LinearMap.ext
  intro v
  funext k
  have hh := congrFun (LinearMap.congr_fun h v) k
  change d * (a v k) = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_left d_ne

theorem eval_comm (n : ℕ) (v : EvalMod n) :
    d • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) = evalT1 n v - evalT0 n v := by
  have h := LinearMap.congr_fun (ef_comm n) v
  change d • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) = kp n 1 v - kp n (-1) v at h
  rwa [kp_one, kp_neg] at h

theorem eval_comm_rev (n : ℕ) (v : EvalMod n) :
    d • (evalF1 n (evalE1 n v) - evalE1 n (evalF1 n v)) = evalT0 n v - evalT1 n v := by
  rw [← neg_sub (evalE1 n (evalF1 n v)) (evalF1 n (evalE1 n v)), smul_neg, eval_comm, neg_sub]

theorem e_smul (n : ℕ) (s : R) (v : EvalMod n) :
    evalE1 n (s • v) = s • evalE1 n v := (ep n).map_smul s v

theorem f_smul (n : ℕ) (s : R) (v : EvalMod n) :
    evalF1 n (s • v) = s • evalF1 n v := (fp n).map_smul s v

theorem slice_ext {n : ℕ} {v w : AffMod n} (h : ∀ m, slice v m = slice w m) : v = w := by
  apply Finsupp.ext
  rintro ⟨k,m⟩
  exact congrFun (h m) k

@[simp] theorem slice_smul {n : ℕ} (c : R) (v : AffMod n) (m : ℤ) :
    slice (c • v) m = c • slice v m := rfl
@[simp] theorem slice_sub {n : ℕ} (v w : AffMod n) (m : ℤ) :
    slice (v-w) m = slice v m - slice w m := rfl
@[simp] theorem slice_add {n : ℕ} (v w : AffMod n) (m : ℤ) :
    slice (v+w) m = slice v m + slice w m := rfl
@[simp] theorem slice_zero (n : ℕ) (m : ℤ) : slice (0 : AffMod n) m = 0 := rfl

theorem reg_push {n : ℕ} {v : AffMod n} (hv : InAffLattice n v)
    (f g : (Fin (n+1) × ℤ) → Option (Fin (n+1) × ℤ))
    (hi : ∀ p r, f p = some r ↔ g r = some p) :
    InAffLattice n (push f (fun _ => 1) v) := by
  intro p
  rw [push_at f g _ _ _ hi]
  cases g p
  · exact reg_zero
  · simpa only [Option.elim, one_mul] using hv _

theorem aff_basis_reg (n : ℕ) (p : Fin (n+1) × ℤ) : InAffLattice n (affBasis n p.1 p.2) := by
  intro r
  rw [affBasis, Finsupp.single_apply, Prod.eta]
  split <;> first | exact reg_one | exact reg_zero

theorem aff_basis_q (n : ℕ) (p : Fin (n+1) × ℤ) :
    affModQ n (affBasis n p.1 p.2) = affCrystalBasis n p := by
  funext r
  simp [affModQ, affBasis, Finsupp.single_apply, affCrystalBasis, eq_comm (a := p)]
  split <;> simp_all

theorem push_basis_q (n : ℕ) (f : (Fin (n+1) × ℤ) → Option (Fin (n+1) × ℤ)) (p : Fin (n+1) × ℤ) :
    affModQ n (push f (fun _ => 1) (affBasis n p.1 p.2)) = (f p).elim 0 (affCrystalBasis n) := by
  rw [show affBasis n p.1 p.2 = Finsupp.single p 1 by cases p; rfl, push_basis]
  cases h : f p with
  | none => funext r; exact eval_zero_zero
  | some r => exact aff_basis_q n r

theorem ke1_push (n : ℕ) (v : AffMod n) :
    affKashiwaraE1 n v = push (affCrystalE n true) (fun _ => 1) v := by
  unfold affKashiwaraE1 push
  congr 1
  funext p c
  simp only [affCrystalE, if_true]
  split <;> simp

theorem kf1_push (n : ℕ) (v : AffMod n) :
    affKashiwaraF1 n v = push (affCrystalF n true) (fun _ => 1) v := by
  unfold affKashiwaraF1 push
  congr 1
  funext p c
  simp only [affCrystalF, if_true]
  split <;> simp

theorem ke0_push (n : ℕ) (v : AffMod n) :
    affKashiwaraE0 n v = push (affCrystalE n false) (fun _ => 1) v := by
  unfold affKashiwaraE0 push
  congr 1
  funext p c
  simp only [affCrystalE, Bool.false_eq_true, if_false]
  split <;> simp

theorem kf0_push (n : ℕ) (v : AffMod n) :
    affKashiwaraF0 n v = push (affCrystalF n false) (fun _ => 1) v := by
  unfold affKashiwaraF0 push
  congr 1
  funext p c
  simp only [affCrystalF, Bool.false_eq_true, if_false]
  split <;> simp

theorem serre_ep (n : ℕ) (v : EvalMod n) :
    evalE1 n (evalE1 n (evalE1 n (evalF1 n v)))
      - qInt 3 • evalE1 n (evalE1 n (evalF1 n (evalE1 n v)))
      + qInt 3 • evalE1 n (evalF1 n (evalE1 n (evalE1 n v)))
      - evalF1 n (evalE1 n (evalE1 n (evalE1 n v))) = 0 := by
  have hc : d • (ep n * fp n - fp n * ep n) = kp n (1) - kp n (-1) := by
    exact ef_comm n
  have h := serre_end (ep n) (fp n) (kp n (1)) (kp n (-1)) 2 (-2)
    (Or.inl rfl) (Or.inr rfl) (kep n (1)) (kep n (-1)) hc
  exact LinearMap.congr_fun (cancel_end _ h) v

theorem serre_fp (n : ℕ) (v : EvalMod n) :
    evalF1 n (evalF1 n (evalF1 n (evalE1 n v)))
      - qInt 3 • evalF1 n (evalF1 n (evalE1 n (evalF1 n v)))
      + qInt 3 • evalF1 n (evalE1 n (evalF1 n (evalF1 n v)))
      - evalE1 n (evalF1 n (evalF1 n (evalF1 n v))) = 0 := by
  have hc : d • (fp n * ep n - ep n * fp n) = kp n (-1) - kp n (1) := by
    rw [← neg_sub (ep n * fp n) (fp n * ep n), smul_neg, ef_comm, neg_sub]
  have h := serre_end (fp n) (ep n) (kp n (-1)) (kp n (1)) 2 (-2)
    (Or.inl rfl) (Or.inr rfl) (kfp n (-1)) (kfp n (1)) hc
  exact LinearMap.congr_fun (cancel_end _ h) v

end
end OMA.Mo145101

open OMA.S_mo_145101 OMA.Mo145101 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_145101.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, eval_comm n v, eval_comm_rev n v, rfl, rfl,
      serre_ep n v, serre_fp n v⟩
    · simpa only [kp_one, kp_neg] using kp_inv n 1 v
    · simpa only [neg_neg, kp_one, kp_neg] using kp_inv n (-1) v
    · have h := LinearMap.congr_fun (kep n (1)) v
      change kp n (1) (evalE1 n v) = t (2) • evalE1 n (kp n (1) v) at h
      simpa only [kp_one] using h
    · have h := LinearMap.congr_fun (kfp n (1)) v
      change kp n (1) (evalF1 n v) = t (-2) • evalF1 n (kp n (1) v) at h
      simpa only [kp_one] using h
    · have h := LinearMap.congr_fun (kfp n (-1)) v
      change kp n (-1) (evalF1 n v) = t (2) • evalF1 n (kp n (-1) v) at h
      simpa only [kp_neg, evalE0, evalF0] using h
    · have h := LinearMap.congr_fun (kep n (-1)) v
      change kp n (-1) (evalE1 n v) = t (-2) • evalE1 n (kp n (-1) v) at h
      simpa only [kp_neg, evalE0, evalF0] using h
  · intro n
    refine ⟨?_, ?_, eval_inverse n, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have he : InEvalLattice n (evalKashiwaraE1 n v) := by
        intro k
        unfold evalKashiwaraE1
        split
        · exact hv _
        · exact reg_zero
      have hf : InEvalLattice n (evalKashiwaraF1 n v) := by
        intro k
        unfold evalKashiwaraF1
        split
        · exact hv _
        · exact reg_zero
      exact ⟨he, hf, hf, he⟩
    · intro k
      refine ⟨?_, ?_, eval_kash_e n k, eval_kash_f n k, eval_kash_f n k, eval_kash_e n k⟩
      · intro j
        unfold evalBasis
        split <;> first | exact reg_one | exact reg_zero
      · funext j
        simp only [evalModQ, evalBasis, evalCrystalBasis]
        split <;> simp
    · intro b b'
      exact (eval_inverse n true b' b).symm
    · intro i b
      have := b.isLt
      cases i <;> simp only [evalPhi, evalEps, evalWt, Bool.false_eq_true, if_false, if_true] <;> omega
    · intro b
      have := b.isLt
      simp only [evalPhi, evalEps, Bool.false_eq_true, if_false, if_true]
      omega
    · intro a
      exact ⟨a, ⟨rfl,rfl⟩, fun b h => Fin.ext h.2⟩
  · intro n
    refine ⟨?_, aff_infinite n, aff_weight n⟩
    intro v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals apply slice_ext; intro m
    · simp only [t0_slice, t1_slice]
      simpa only [kp_one, kp_neg] using kp_inv n 1 (slice v m)
    · simp only [t0_slice, t1_slice]
      simpa only [neg_neg, kp_one, kp_neg] using kp_inv n (-1) (slice v m)
    · simp only [d_slice, e1_slice, e_smul]
    · simp only [d_slice, f1_slice, f_smul]
    · simp only [d_slice, e0_slice, f_smul, slice_smul, smul_smul]
      rw [← t_add, show 1 + (m - 1) = m by omega]
    · simp only [d_slice, f0_slice, e_smul, slice_smul, smul_smul]
      rw [← t_add, show -1 + (m + 1) = m by omega]
    · simpa only [d, t, slice_smul, slice_sub, e1_slice, f1_slice, t1_slice, t0_slice] using eval_comm n (slice v m)
    · simpa only [d, t, slice_smul, slice_sub, e0_slice, f0_slice, t1_slice, t0_slice,
        sub_add_cancel, add_sub_cancel_right] using eval_comm_rev n (slice v m)
    · simp only [e0_slice, f1_slice]
    · simp only [f0_slice, e1_slice]
    · simpa only [slice_smul, slice_sub, slice_add, slice_zero, e1_slice, e0_slice] using serre_ep n (slice v (m-1))
    · simpa only [slice_smul, slice_sub, slice_add, slice_zero, e1_slice, e0_slice] using
        serre_fp n (slice v (m-1-1-1))
  · intro n
    refine ⟨?_, ?_, aff_inverse n, ?_, ?_, ?_, connected n⟩
    · intro v hv
      simp only [ke1_push, kf1_push, ke0_push, kf0_push]
      exact ⟨reg_push hv _ _ (fun p r => (aff_inverse n true r p).symm),
        reg_push hv _ _ (aff_inverse n true),
        reg_push hv _ _ (fun p r => (aff_inverse n false r p).symm),
        reg_push hv _ _ (aff_inverse n false)⟩
    · intro p
      simp only [ke1_push, kf1_push, ke0_push, kf0_push]
      exact ⟨aff_basis_reg n p, aff_basis_q n p, push_basis_q n _ p,
        push_basis_q n _ p, push_basis_q n _ p, push_basis_q n _ p⟩
    · rintro ⟨p,m⟩ r h
      simp only [affCrystalF, if_true] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst r
        simp [affWt, Nat.cast_add]
        <;> omega
      · contradiction
    · rintro ⟨p,m⟩ r h
      simp only [affCrystalF, Bool.false_eq_true, if_false] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst r
        simp [affWt]
        <;> omega
      · contradiction
    · intro i p
      cases i <;>
        simp only [affCrystalF, affCrystalE, evalCrystalF, evalCrystalE, Bool.false_eq_true, if_false, if_true] <;>
        constructor <;> split <;> rfl
