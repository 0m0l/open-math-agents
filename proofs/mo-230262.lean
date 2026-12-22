import OMAStatements.S_mo_230262
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_230262

namespace OMA.X230262

theorem ov_assoc (m n l : Int) :
    dOverlap (m + n) l + dOverlap m n = dOverlap m (n + l) + dOverlap n l := by
  unfold dOverlap; omega

theorem ov_neg (m n : Int) : dOverlap (-n) (-m) = dOverlap m n := by
  unfold dOverlap; omega

theorem ov_zero_left (n : Int) : dOverlap 0 n = 0 := by unfold dOverlap; omega
theorem ov_zero_right (n : Int) : dOverlap n 0 = 0 := by unfold dOverlap; omega

theorem part1 (R : Type) [CommRing R] (p : Nat) (hp : 1 ≤ p) (a : R) (γ : Nat → R) :
    (∀ n, curveFrobenius p (curveVerschiebung p γ) n = (p : R) * γ n) ∧
    (∀ n, curveFrobenius p (curveHomothety a γ) n =
      curveHomothety (a ^ p) (curveFrobenius p γ) n) ∧
    (∀ n, curveHomothety a (curveVerschiebung p γ) n =
      curveVerschiebung p (curveHomothety (a ^ p) γ) n) := by
  have h1 : ∀ n : Nat, p * (n + 1) - 1 + 1 = p * (n + 1) := by
    intro n
    have : 1 ≤ p * (n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · simp only [curveFrobenius, curveVerschiebung, h1, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left _ (by omega : 0 < p), Nat.add_sub_cancel]
  · simp only [curveFrobenius, curveHomothety, h1, ← pow_mul]
    ring
  · simp only [curveHomothety, curveVerschiebung]
    split_ifs with h
    · obtain ⟨c, hc⟩ := h
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; omega
        · exact h0
      rw [hc, Nat.mul_div_cancel_left _ (by omega : 0 < p), Nat.sub_add_cancel hc1, ← pow_mul]
    · simp

section P2
variable {W : Type} [CommRing W]

def mulT (σ σInv : W → W) (p : W) (t₁ t₂ : Int × W) : Int × W :=
  (t₁.1 + t₂.1, p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2)

def tauT (σ σInv : W → W) (t : Int × W) : Int × W := (-t.1, iterAut σ σInv (-t.1) t.2)

theorem dMul_eq (σ σInv : W → W) (p : W) (x y : RawD W) :
    dMul σ σInv p x y = x.flatMap (fun t => y.map (mulT σ σInv p t)) := rfl

theorem dTau_eq (σ σInv : W → W) (x : RawD W) : dTau σ σInv x = x.map (tauT σ σInv) := rfl

theorem dMul_cons (σ σInv : W → W) (p : W) (t : Int × W) (x y : RawD W) :
    dMul σ σInv p (t :: x) y = y.map (mulT σ σInv p t) ++ dMul σ σInv p x y := by
  simp [dMul_eq]

theorem dMul_append_left (σ σInv : W → W) (p : W) (x y z : RawD W) :
    dMul σ σInv p (x ++ y) z = dMul σ σInv p x z ++ dMul σ σInv p y z := by
  simp [dMul_eq, List.flatMap_append]

theorem dMul_single_right (σ σInv : W → W) (p : W) (x : RawD W) (s : Int × W) :
    dMul σ σInv p x [s] = x.map (fun t => mulT σ σInv p t s) := by
  induction x with
  | nil => rfl
  | cons t x ih => rw [dMul_cons, ih]; rfl

theorem dMul_nil_right (σ σInv : W → W) (p : W) (x : RawD W) :
    dMul σ σInv p x [] = [] := by
  induction x with
  | nil => rfl
  | cons t x ih => rw [dMul_cons, ih]; rfl

theorem dCoeff_append (x y : RawD W) (k : Int) :
    dCoeff (x ++ y) k = dCoeff x k + dCoeff y k := by
  induction x with
  | nil => simp [dCoeff]
  | cons t x ih =>
    obtain ⟨n, a⟩ := t
    simp only [List.cons_append, dCoeff, ih]; ring

theorem dCoeff_dMul_append_right (σ σInv : W → W) (p : W) (x y z : RawD W) (k : Int) :
    dCoeff (dMul σ σInv p x (y ++ z)) k =
      dCoeff (dMul σ σInv p x y) k + dCoeff (dMul σ σInv p x z) k := by
  induction x with
  | nil => simp [dMul_eq, dCoeff]
  | cons t x ih =>
    rw [dMul_cons, dMul_cons, dMul_cons, List.map_append, dCoeff_append, dCoeff_append,
      dCoeff_append, dCoeff_append, ih]; ring

theorem repeat_eq' {X : Type} (f : X → X) (k : Nat) (x : X) : Nat.repeat f k x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem repeat_eq (f : W → W) (k : Nat) (x : W) : Nat.repeat f k x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem pow_apply_eq (e : RingAut W) (k : Nat) (x : W) : (e ^ k) x = (⇑e)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, RingAut.mul_apply, ih, Function.iterate_succ_apply]

theorem iterAut_eq (e : RingAut W) (n : Int) (x : W) :
    iterAut (⇑e) (⇑e.symm) n x = (e ^ n) x := by
  cases n with
  | ofNat k =>
    simp only [iterAut, repeat_eq]
    rw [Int.ofNat_eq_natCast, zpow_natCast, pow_apply_eq]
  | negSucc k =>
    simp only [iterAut, repeat_eq]
    rw [zpow_negSucc, ← inv_pow, pow_apply_eq]; rfl

theorem zpow_fix (e : RingAut W) (p : W) (hp : e p = p) (n : Int) : (e ^ n) p = p := by
  have hinv : e⁻¹ p = p := by
    rw [RingAut.inv_apply]; conv_lhs => rw [← hp]
    exact e.symm_apply_apply p
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, RingAut.mul_apply, hp, ih]
  | pred k ih => rw [zpow_sub_one, RingAut.mul_apply, hinv, ih]

theorem zpow_comp (e : RingAut W) (m n : Int) (x : W) : (e ^ m) ((e ^ n) x) = (e ^ (m + n)) x := by
  rw [← RingAut.mul_apply, ← zpow_add]

theorem mulT_assoc (e : RingAut W) (p : W) (hp : e p = p) (t₁ t₂ t₃ : Int × W) :
    mulT e e.symm p (mulT e e.symm p t₁ t₂) t₃ = mulT e e.symm p t₁ (mulT e e.symm p t₂ t₃) := by
  obtain ⟨m, a⟩ := t₁; obtain ⟨n, b⟩ := t₂; obtain ⟨l, c⟩ := t₃
  simp only [mulT, iterAut_eq, map_mul, map_pow, zpow_fix e p hp, zpow_comp]
  refine Prod.ext (by simp only; ring) ?_
  simp only
  have := ov_assoc m n l
  calc p ^ dOverlap (m + n) l * (p ^ dOverlap m n * a * (e ^ m) b) * (e ^ (m + n)) c
      = p ^ (dOverlap (m + n) l + dOverlap m n) * a * (e ^ m) b * (e ^ (m + n)) c := by ring
    _ = _ := by rw [this]; ring

theorem dMul_assoc (e : RingAut W) (p : W) (hp : e p = p) (x y z : RawD W) :
    dMul e e.symm p (dMul e e.symm p x y) z = dMul e e.symm p x (dMul e e.symm p y z) := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    rw [dMul_cons, dMul_append_left, ih, dMul_cons]
    congr 1
    simp only [dMul_eq, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    congr 1; funext a; congr 1; funext b; exact mulT_assoc e p hp t a b

theorem tauT_mulT (e : RingAut W) (p : W) (hp : e p = p) (t u : Int × W) :
    tauT e e.symm (mulT e e.symm p t u) = mulT e e.symm p (tauT e e.symm u) (tauT e e.symm t) := by
  obtain ⟨m, a⟩ := t; obtain ⟨n, b⟩ := u
  simp only [mulT, tauT, iterAut_eq, map_mul, map_pow, zpow_fix e p hp, zpow_comp]
  refine Prod.ext (by simp only; ring) ?_
  simp only
  rw [show -(m + n) + m = -n by ring, show -n + -m = -(m + n) by ring, ov_neg]
  ring


theorem e_symm_fix (e : RingAut W) (p : W) (hp : e p = p) : e.symm p = p := by
  conv_lhs => rw [← hp]
  exact e.symm_apply_apply p

theorem part2a (e : RingAut W) (p : W) (hp : e p = p) :
      (∀ x y z, DEq (dMul e e.symm p (dMul e e.symm p x y) z) (dMul e e.symm p x (dMul e e.symm p y z))) ∧
      (∀ x, DEq (dMul e e.symm p (dOne W) x) x ∧ DEq (dMul e e.symm p x (dOne W)) x) ∧
      (∀ x y z, DEq (dMul e e.symm p x (dAdd y z)) (dAdd (dMul e e.symm p x y) (dMul e e.symm p x z))) ∧
      (∀ x y z, DEq (dMul e e.symm p (dAdd x y) z) (dAdd (dMul e e.symm p x z) (dMul e e.symm p y z))) ∧
      (∀ a, DEq (dMul e e.symm p (dF W) (dScalar a)) (dMul e e.symm p (dScalar (e a)) (dF W))) ∧
      (∀ a, DEq (dMul e e.symm p (dScalar a) (dV W)) (dMul e e.symm p (dV W) (dScalar (e a)))) ∧
      DEq (dMul e e.symm p (dF W) (dV W)) (dScalar p) ∧
      DEq (dMul e e.symm p (dV W) (dF W)) (dScalar p) ∧
      (∀ x, DEq (dTau e e.symm (dTau e e.symm x)) x) ∧
      (∀ x y, DEq (dTau e e.symm (dAdd x y)) (dAdd (dTau e e.symm x) (dTau e e.symm y))) ∧
      (∀ x y, DEq (dTau e e.symm (dMul e e.symm p x y))
        (dMul e e.symm p (dTau e e.symm y) (dTau e e.symm x))) ∧
      (∀ a, DEq (dTau e e.symm (dScalar a)) (dScalar a)) ∧
      DEq (dTau e e.symm (dF W)) (dV W) ∧
      DEq (dTau e e.symm (dV W)) (dF W) := by
  have hps := e_symm_fix e p hp
  refine ⟨fun x y z k => by rw [dMul_assoc e p hp], fun x => ⟨fun k => ?_, fun k => ?_⟩,
    fun x y z k => ?_, fun x y z k => ?_, fun a k => ?_, fun a k => ?_, fun k => ?_, fun k => ?_,
    fun x k => ?_, fun x y k => ?_, fun x y k => ?_, fun a k => ?_, fun k => ?_, fun k => ?_⟩
  · congr 1
    rw [dOne, dMul_cons, show dMul (⇑e) (⇑e.symm) p [] x = [] from rfl, List.append_nil]
    conv_rhs => rw [← List.map_id x]
    congr 1; funext t
    simp [mulT, iterAut_eq, ov_zero_left]
  · congr 1
    induction x with
    | nil => rfl
    | cons t x ih =>
      rw [dMul_cons, ih]
      simp [dOne, mulT, iterAut_eq, ov_zero_right]
  · simp only [dAdd]; rw [dCoeff_dMul_append_right, dCoeff_append]
  · simp only [dAdd]; rw [dMul_append_left]
  · simp [dMul, dF, dScalar, dCoeff, mulT, iterAut_eq, dOverlap]
  · simp [dMul, dV, dScalar, dCoeff, mulT, iterAut_eq, dOverlap]
  · simp [dMul, dV, dF, dScalar, dCoeff, mulT, iterAut_eq, dOverlap]
  · simp [dMul, dV, dF, dScalar, dCoeff, mulT, iterAut_eq, dOverlap]
  · congr 1
    simp only [dTau_eq, List.map_map]
    conv_rhs => rw [← List.map_id x]
    congr 1; funext t
    simp [tauT, iterAut_eq, zpow_comp]
  · simp [dTau_eq, dAdd]
  · induction x with
    | nil => simp [dTau_eq, dMul_nil_right, dCoeff]; rfl
    | cons t x ih =>
      have hl : List.map (tauT e e.symm) (y.map (mulT e e.symm p t)) =
          (y.map (tauT e e.symm)).map (fun u => mulT e e.symm p u (tauT e e.symm t)) := by
        simp only [List.map_map]; congr 1; funext u; exact tauT_mulT e p hp t u
      rw [dMul_cons]
      simp only [dTau_eq, List.map_append, List.map_cons] at ih ⊢
      rw [dCoeff_append, ih, show (tauT e e.symm t :: List.map (tauT e e.symm) x)
        = [tauT e e.symm t] ++ List.map (tauT e e.symm) x from rfl, dCoeff_dMul_append_right,
        dMul_single_right, hl, add_comm]
  · simp [dTau_eq, dScalar, tauT, iterAut_eq]
  · simp [dTau_eq, dF, dV, tauT, iterAut_eq]
  · simp [dTau_eq, dF, dV, tauT, iterAut_eq]

end P2

section P3
open Matrix
variable {W : Type} [CommRing W]

theorem finSum_eq (n : Nat) (g : Nat → W) : finSum n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih, Finset.sum_range_succ]

theorem finSum_fin {h : Nat} (g : Fin h → W) :
    finSum h (fun j => if hj : j < h then g ⟨j, hj⟩ else 0) = ∑ j, g j := by
  rw [finSum_eq, Finset.sum_range (fun j => if hj : j < h then g ⟨j, hj⟩ else 0)]
  simp

theorem applySemi_eq {h : Nat} (τ : W → W) (M : Matrix (Fin h) (Fin h) W) (v : Fin h → W) :
    applySemi τ M v = Matrix.mulVec M (τ ∘ v) := by
  funext i; exact finSum_fin (fun j => M i j * τ (v j))

theorem applySemi_eqf {h : Nat} (τ : W → W) (M : Fin h → Fin h → W) (v : Fin h → W) :
    applySemi τ M v = Matrix.mulVec M (τ ∘ v) := by
  funext i; exact finSum_fin (fun j => M i j * τ (v j))

theorem stdPairing_eq {h : Nat} (u v : Fin h → W) : stdPairing u v = u ⬝ᵥ v := by
  exact finSum_fin (fun j => u j * v j)

theorem twist (f : W ≃+* W) {h : Nat} (M : Matrix (Fin h) (Fin h) W) (w : Fin h → W) :
    (⇑f) ∘ (M *ᵥ w) = M.map f *ᵥ (⇑f ∘ w) :=
  funext fun i => RingHom.map_mulVec f.toRingHom M w i

theorem mdot (f : W ≃+* W) {h : Nat} (u w : Fin h → W) : f (u ⬝ᵥ w) = (⇑f ∘ u) ⬝ᵥ (⇑f ∘ w) :=
  RingHom.map_dotProduct f.toRingHom u w

theorem mat_of_mulVec {h : Nat} (A : Matrix (Fin h) (Fin h) W) (p : W)
    (H : ∀ v, A *ᵥ v = fun i => p * v i) : A = p • (1 : Matrix (Fin h) (Fin h) W) := by
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at this
  rw [Matrix.col_apply] at this
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply]

theorem psmul_mulVec {h : Nat} (p : W) (v : Fin h → W) :
    (p • (1 : Matrix (Fin h) (Fin h) W)) *ᵥ v = fun i => p * v i := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

theorem dual_dieu (e : RingAut W) (p : W) {h : Nat} (Fm Vm : Matrix (Fin h) (Fin h) W)
    (H : IsDieudonneMat e e.symm p Fm Vm) :
    IsDieudonneMat e e.symm p (dualFMat e Vm) (dualVMat e.symm Fm) := by
  obtain ⟨H1, H2⟩ := H
  have hc : ∀ v : Fin h → W, ⇑e ∘ (⇑e.symm ∘ v) = v := fun v => funext fun i => e.apply_symm_apply _
  have hc' : ∀ v : Fin h → W, ⇑e.symm ∘ (⇑e ∘ v) = v :=
    fun v => funext fun i => e.symm_apply_apply _
  have A1 : Fm * Matrix.map Vm e = p • 1 :=
    mat_of_mulVec _ _ (fun v => by
      have := H1 v
      rw [applySemi_eq, applySemi_eq, twist, hc, Matrix.mulVec_mulVec] at this
      exact this)
  have A2 : Vm * Matrix.map Fm e.symm = p • 1 :=
    mat_of_mulVec _ _ (fun v => by
      have := H2 v
      rw [applySemi_eq, applySemi_eq, twist, hc', Matrix.mulVec_mulVec] at this
      exact this)
  have T1 : (Matrix.transpose (Matrix.map Fm e.symm)).map e = Matrix.transpose Fm := by
    ext i j; simp
  have T2 : (Matrix.transpose (Matrix.map Vm e)).map e.symm = Matrix.transpose Vm := by
    ext i j; simp
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [show dualFMat e Vm = (Matrix.map Vm e).transpose from rfl,
      show dualVMat e.symm Fm = (Matrix.map Fm e.symm).transpose from rfl,
      applySemi_eq, applySemi_eq, twist, hc, T1,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A1]
    simp only [Matrix.transpose_smul, Matrix.transpose_one]
    exact psmul_mulVec p v
  · rw [show dualFMat e Vm = (Matrix.map Vm e).transpose from rfl,
      show dualVMat e.symm Fm = (Matrix.map Fm e.symm).transpose from rfl,
      applySemi_eq, applySemi_eq, twist, hc', T2,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A2]
    simp only [Matrix.transpose_smul, Matrix.transpose_one]
    exact psmul_mulVec p v

theorem adj1 (e : RingAut W) {h : Nat} (Vm : Matrix (Fin h) (Fin h) W) (u v : Fin h → W) :
    stdPairing (applySemi e (dualFMat e Vm) u) v = e (stdPairing u (applySemi e.symm Vm v)) := by
  have hc : ∀ v : Fin h → W, ⇑e ∘ (⇑e.symm ∘ v) = v := fun v => funext fun i => e.apply_symm_apply _
  rw [show dualFMat e Vm = (Matrix.map Vm e).transpose from rfl,
    stdPairing_eq, stdPairing_eq, applySemi_eq, applySemi_eq, mdot, twist, hc, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

theorem adj2 (e : RingAut W) {h : Nat} (Fm : Matrix (Fin h) (Fin h) W) (u v : Fin h → W) :
    stdPairing (applySemi e.symm (dualVMat e.symm Fm) u) v =
      e.symm (stdPairing u (applySemi e Fm v)) := by
  have hc' : ∀ v : Fin h → W, ⇑e.symm ∘ (⇑e ∘ v) = v :=
    fun v => funext fun i => e.symm_apply_apply _
  rw [show dualVMat e.symm Fm = (Matrix.map Fm e.symm).transpose from rfl,
    stdPairing_eq, stdPairing_eq, applySemi_eq, applySemi_eq, mdot, twist, hc', Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

end P3

section P3b
open Matrix
variable {W : Type} [CommRing W]

theorem iter_smul {M : Type} [AddCommGroup M] [Module W M] (A : M → M) (f : W → W)
    (hA : ∀ (c : W) (x : M), A (c • x) = f c • A x) (k : Nat) :
    ∀ (c : W) (x : M), A^[k] (c • x) = f^[k] c • A^[k] x := by
  induction k with
  | zero => intro c x; rfl
  | succ k ih => intro c x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, hA, ih]

theorem iter_add {M : Type} [AddCommGroup M] (A : M → M)
    (hA : ∀ x y : M, A (x + y) = A x + A y) (k : Nat) :
    ∀ x y : M, A^[k] (x + y) = A^[k] x + A^[k] y := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro x y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, hA, ih]

theorem iter_cancel {M : Type} [AddCommGroup M] [Module W M] (p : W) (A B : M → M)
    (hAB : ∀ x, A (B x) = p • x) (hA : ∀ x, A (p • x) = p • A x) (k : Nat) :
    ∀ a c x, A^[a + k] (B^[c + k] x) = p ^ k • A^[a] (B^[c] x) := by
  have hAi : ∀ j x, A^[j] (p • x) = p • A^[j] x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hA, ih]
  induction k with
  | zero => intro a c x; simp
  | succ k ih =>
    intro a c x
    rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply,
      Function.iterate_succ_apply' B, hAB, hAi, ih, smul_smul, pow_succ']

theorem iterAut_ite (σ σInv : W → W) (m : Int) (c : W) :
    iterAut σ σInv m c = if 0 ≤ m then σ^[m.toNat] c else σInv^[(-m).toNat] c := by
  cases m with
  | ofNat k => simp [iterAut, repeat_eq]
  | negSucc k =>
    simp only [iterAut, repeat_eq]
    rw [if_neg (by omega)]
    congr 1

theorem iterOp_ite {h : Nat} (σ σInv : W → W) (Fm Vm : Fin h → Fin h → W) (m : Int)
    (v : Fin h → W) :
    iterOp σ σInv Fm Vm m v = if 0 ≤ m then (applySemi σ Fm)^[m.toNat] v
      else (applySemi σInv Vm)^[(-m).toNat] v := by
  cases m with
  | ofNat k =>
    simp only [iterOp]
    rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega)]
    rw [repeat_eq']
    congr 1
  | negSucc k =>
    simp only [iterOp]
    rw [if_neg (by omega), repeat_eq']
    congr 1

end P3b

section P3c
open Matrix
variable {W : Type} [CommRing W]

theorem semi_smul (f : W ≃+* W) {h : Nat} (M : Fin h → Fin h → W) (c : W) (x : Fin h → W) :
    applySemi f M (c • x) = f c • applySemi f M x := by
  rw [applySemi_eqf, applySemi_eqf, show ⇑f ∘ (c • x) = f c • (⇑f ∘ x) from funext fun i => by simp]
  exact Matrix.mulVec_smul (M := M) (f c) (⇑f ∘ x)

theorem semi_add (f : W ≃+* W) {h : Nat} (M : Fin h → Fin h → W) (x y : Fin h → W) :
    applySemi f M (x + y) = applySemi f M x + applySemi f M y := by
  rw [applySemi_eqf, applySemi_eqf, applySemi_eqf,
    show ⇑f ∘ (x + y) = ⇑f ∘ x + ⇑f ∘ y from funext fun i => by simp]
  exact Matrix.mulVec_add (A := M) _ _

theorem iterOp_smul (e : RingAut W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (m : Int)
    (c : W) (w : Fin h → W) :
    iterOp e e.symm Fm Vm m (c • w) = iterAut e e.symm m c • iterOp e e.symm Fm Vm m w := by
  rw [iterOp_ite, iterOp_ite, iterAut_ite]
  split_ifs
  · exact iter_smul _ _ (semi_smul e Fm) _ _ _
  · exact iter_smul _ _ (semi_smul e.symm Vm) _ _ _

theorem iterOp_add (e : RingAut W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (m : Int)
    (x y : Fin h → W) :
    iterOp e e.symm Fm Vm m (x + y) = iterOp e e.symm Fm Vm m x + iterOp e e.symm Fm Vm m y := by
  rw [iterOp_ite, iterOp_ite, iterOp_ite]
  split_ifs
  · exact iter_add _ (semi_add e Fm) _ _ _
  · exact iter_add _ (semi_add e.symm Vm) _ _ _

theorem iterOp_zero (e : RingAut W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (m : Int) :
    iterOp e e.symm Fm Vm m 0 = 0 := by
  have := iterOp_add e Fm Vm m 0 0
  rw [add_zero] at this
  exact (left_eq_add.mp this)

theorem iterOp_comp (e : RingAut W) (p : W) (hp : e p = p) {h : Nat}
    (Fm Vm : Fin h → Fin h → W) (H : IsDieudonneMat e e.symm p Fm Vm) (m n : Int)
    (v : Fin h → W) :
    iterOp e e.symm Fm Vm m (iterOp e e.symm Fm Vm n v) =
      p ^ dOverlap m n • iterOp e e.symm Fm Vm (m + n) v := by
  obtain ⟨H1, H2⟩ := H
  have hAB : ∀ x, applySemi (⇑e) Fm (applySemi (⇑e.symm) Vm x) = p • x := H1
  have hBA : ∀ x, applySemi (⇑e.symm) Vm (applySemi (⇑e) Fm x) = p • x := H2
  have hA : ∀ x, applySemi (⇑e) Fm (p • x) = p • applySemi (⇑e) Fm x := fun x => by
    rw [semi_smul, hp]
  have hB : ∀ x, applySemi (⇑e.symm) Vm (p • x) = p • applySemi (⇑e.symm) Vm x := fun x => by
    rw [semi_smul, e_symm_fix e p hp]
  rw [iterOp_ite, iterOp_ite, iterOp_ite]
  rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn <;>
    rcases le_or_gt 0 (m + n) with hmn | hmn
  · rw [if_pos hm, if_pos hn, if_pos hmn, ← Function.iterate_add_apply,
      show dOverlap m n = 0 by unfold dOverlap; omega, pow_zero, one_smul]
    congr 2; omega
  · exfalso; omega
  · rw [if_pos hm, if_neg (by omega), if_pos hmn]
    have := iter_cancel p _ _ hAB hA ((-n).toNat) ((m + n).toNat) 0 v
    rw [show (m + n).toNat + (-n).toNat = m.toNat by omega, zero_add] at this
    rw [this, show dOverlap m n = (-n).toNat by unfold dOverlap; omega]; rfl
  · rw [if_pos hm, if_neg (by omega), if_neg (by omega)]
    have := iter_cancel p _ _ hAB hA (m.toNat) 0 ((-(m + n)).toNat) v
    rw [show (-(m + n)).toNat + m.toNat = (-n).toNat by omega, zero_add] at this
    rw [this, show dOverlap m n = m.toNat by unfold dOverlap; omega]; rfl
  · rw [if_neg (by omega), if_pos hn, if_pos hmn]
    have := iter_cancel p _ _ hBA hB ((-m).toNat) 0 ((m + n).toNat) v
    rw [show (m + n).toNat + (-m).toNat = n.toNat by omega, zero_add] at this
    rw [this, show dOverlap m n = (-m).toNat by unfold dOverlap; omega]; rfl
  · rw [if_neg (by omega), if_pos hn, if_neg (by omega)]
    have := iter_cancel p _ _ hBA hB (n.toNat) ((-(m + n)).toNat) 0 v
    rw [show (-(m + n)).toNat + n.toNat = (-m).toNat by omega, zero_add] at this
    rw [this, show dOverlap m n = n.toNat by unfold dOverlap; omega]; rfl
  · exfalso; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ← Function.iterate_add_apply,
      show dOverlap m n = 0 by unfold dOverlap; omega, pow_zero, one_smul]
    congr 2; omega

theorem dAct_cons (σ σInv : W → W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (k : Int) (a : W)
    (rest : RawD W) (v : Fin h → W) :
    dAct σ σInv Fm Vm ((k, a) :: rest) v = a • iterOp σ σInv Fm Vm k v + dAct σ σInv Fm Vm rest v :=
  rfl

theorem dAct_nil (σ σInv : W → W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (v : Fin h → W) :
    dAct σ σInv Fm Vm [] v = 0 := rfl

theorem dAct_append (σ σInv : W → W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (x y : RawD W)
    (v : Fin h → W) :
    dAct σ σInv Fm Vm (x ++ y) v = dAct σ σInv Fm Vm x v + dAct σ σInv Fm Vm y v := by
  induction x with
  | nil => rw [List.nil_append, dAct_nil, zero_add]
  | cons t x ih =>
    obtain ⟨k, a⟩ := t
    rw [List.cons_append, dAct_cons, dAct_cons, ih, add_assoc]

theorem dAct_map (e : RingAut W) (p : W) (hp : e p = p) {h : Nat}
    (Fm Vm : Fin h → Fin h → W) (H : IsDieudonneMat e e.symm p Fm Vm) (m : Int) (a : W)
    (y : RawD W) (v : Fin h → W) :
    dAct e e.symm Fm Vm (y.map (mulT e e.symm p (m, a))) v =
      a • iterOp e e.symm Fm Vm m (dAct e e.symm Fm Vm y v) := by
  induction y with
  | nil => rw [List.map_nil, dAct_nil, iterOp_zero, smul_zero]
  | cons t y ih =>
    obtain ⟨n, b⟩ := t
    rw [List.map_cons, show mulT e e.symm p (m, a) (n, b) =
      (m + n, p ^ dOverlap m n * a * iterAut e e.symm m b) from rfl, dAct_cons, dAct_cons, ih,
      iterOp_add, iterOp_smul, iterOp_comp e p hp Fm Vm H, smul_add, smul_smul, smul_smul]
    congr 2
    ring

theorem dAct_mul (e : RingAut W) (p : W) (hp : e p = p) {h : Nat}
    (Fm Vm : Fin h → Fin h → W) (H : IsDieudonneMat e e.symm p Fm Vm) (x y : RawD W)
    (v : Fin h → W) :
    dAct e e.symm Fm Vm (dMul e e.symm p x y) v =
      dAct e e.symm Fm Vm x (dAct e e.symm Fm Vm y v) := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    obtain ⟨m, a⟩ := t
    rw [dMul_cons, dAct_append, dAct_map e p hp Fm Vm H, ih, dAct_cons]

theorem dAct_sum (σ σInv : W → W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (l : RawD W)
    (S : Finset Int) (hS : ∀ t ∈ l, t.1 ∈ S) (v : Fin h → W) :
    dAct σ σInv Fm Vm l v = ∑ k ∈ S, dCoeff l k • iterOp σ σInv Fm Vm k v := by
  induction l with
  | nil => simp [dAct_nil, dCoeff]
  | cons t l ih =>
    obtain ⟨n, a⟩ := t
    rw [dAct_cons, ih (fun t ht => hS t (List.mem_cons_of_mem _ ht))]
    simp only [dCoeff, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      if_pos (hS (n, a) List.mem_cons_self)]

theorem dAct_respect (σ σInv : W → W) {h : Nat} (Fm Vm : Fin h → Fin h → W) (x y : RawD W)
    (hxy : DEq x y) (v : Fin h → W) : dAct σ σInv Fm Vm x v = dAct σ σInv Fm Vm y v := by
  rw [dAct_sum σ σInv Fm Vm x ((x.map Prod.fst).toFinset ∪ (y.map Prod.fst).toFinset)
      (fun t ht => Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht))),
    dAct_sum σ σInv Fm Vm y ((x.map Prod.fst).toFinset ∪ (y.map Prod.fst).toFinset)
      (fun t ht => Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht)))]
  exact Finset.sum_congr rfl (fun k _ => by rw [hxy k])

theorem part3 (e : RingAut W) (p : W) (hp : e p = p) {h : Nat}
    (Fm Vm : Fin h → Fin h → W) (H : IsDieudonneMat e e.symm p Fm Vm) :
    IsDieudonneMat e e.symm p (dualFMat e Vm) (dualVMat e.symm Fm) ∧
    dualFMat e (dualVMat e.symm Fm) = Fm ∧
    dualVMat e.symm (dualFMat e Vm) = Vm ∧
    (∀ u v, stdPairing (applySemi e (dualFMat e Vm) u) v = e (stdPairing u (applySemi e.symm Vm v))) ∧
    (∀ u v, stdPairing (applySemi e.symm (dualVMat e.symm Fm) u) v =
      e.symm (stdPairing u (applySemi e Fm v))) ∧
    (∀ x y, DEq x y → ∀ v, dAct e e.symm Fm Vm x v = dAct e e.symm Fm Vm y v) ∧
    (∀ v, dAct e e.symm Fm Vm (dZero W) v = fun _ => 0) ∧
    (∀ v, dAct e e.symm Fm Vm (dOne W) v = v) ∧
    (∀ x y v, dAct e e.symm Fm Vm (dMul e e.symm p x y) v =
      dAct e e.symm Fm Vm x (dAct e e.symm Fm Vm y v)) := by
  refine ⟨dual_dieu e p Fm Vm H, ?_, ?_, fun u v => adj1 e Vm u v, fun u v => adj2 e Fm u v,
    fun x y hxy v => dAct_respect _ _ Fm Vm x y hxy v, fun v => rfl, fun v => ?_,
    fun x y v => dAct_mul e p hp Fm Vm H x y v⟩
  · funext i j; simp [dualFMat, dualVMat]
  · funext i j; simp [dualFMat, dualVMat]
  · funext i
    show 1 * iterOp e e.symm Fm Vm 0 v i + 0 = v i
    rw [one_mul, add_zero]; rfl

end P3c

section P4
open Matrix
variable {W : Type} [CommRing W]

theorem hF0 {h : Nat} (p : W) (w : Fin h → W) (i j : Fin h) (hi : i.val = 0) (hj : j.val + 1 = h) :
    Matrix.mulVec (hondaFMat p h) w i = p * w j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [hondaFMat, hi, hj]
  · intro k _ hk
    have : k.val ≠ j.val := fun h' => hk (Fin.ext h')
    simp only [hondaFMat]
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ j) h'

theorem hFs {h : Nat} (p : W) (w : Fin h → W) (i j : Fin h) (hj : j.val + 1 = i.val) :
    Matrix.mulVec (hondaFMat p h) w i = w j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp only [hondaFMat]; rw [if_neg (by omega), if_pos hj, one_mul]
  · intro k _ hk
    have : k.val ≠ j.val := fun h' => hk (Fin.ext h')
    simp only [hondaFMat]
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ j) h'

theorem hVl {h : Nat} (p : W) (w : Fin h → W) (i j : Fin h) (hi : i.val + 1 = h) (hj : j.val = 0) :
    Matrix.mulVec (hondaVMat p h) w i = w j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp only [hondaVMat]; rw [if_pos ⟨hi, hj⟩, one_mul]
  · intro k _ hk
    have : k.val ≠ j.val := fun h' => hk (Fin.ext h')
    have := k.isLt
    simp only [hondaVMat]
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ j) h'

theorem hVs {h : Nat} (p : W) (w : Fin h → W) (i j : Fin h) (hi : i.val + 1 ≠ h)
    (hj : j.val = i.val + 1) :
    Matrix.mulVec (hondaVMat p h) w i = p * w j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp only [hondaVMat]; rw [if_neg (by omega), if_pos (by omega)]
  · intro k _ hk
    have : k.val ≠ j.val := fun h' => hk (Fin.ext h')
    simp only [hondaVMat]
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ j) h'

theorem honda (e : RingAut W) (p : W) (hp : e p = p) (h : Nat) (hh : 1 ≤ h) :
    IsDieudonneMat e e.symm p (hondaFMat p h) (hondaVMat p h) := by
  have hps := e_symm_fix e p hp
  refine ⟨fun v => ?_, fun v => ?_⟩
  · funext i
    rw [applySemi_eqf, applySemi_eqf]
    have hi' := i.isLt
    by_cases hi : i.val = 0
    · rw [hF0 p _ i ⟨h - 1, by omega⟩ hi (by simp; omega), Function.comp_apply,
        hVl p _ ⟨h - 1, by omega⟩ i (by simp; omega) hi]
      simp
    · rw [hFs p _ i ⟨i.val - 1, by omega⟩ (by simp; omega), Function.comp_apply,
        hVs p _ ⟨i.val - 1, by omega⟩ i (by simp; omega) (by simp; omega)]
      simp [hp]
  · funext i
    rw [applySemi_eqf, applySemi_eqf]
    have hi' := i.isLt
    by_cases hi : i.val + 1 = h
    · rw [hVl p _ i ⟨0, by omega⟩ hi rfl, Function.comp_apply,
        hF0 p _ ⟨0, by omega⟩ i rfl hi]
      simp [hps]
    · rw [hVs p _ i ⟨i.val + 1, by omega⟩ hi rfl, Function.comp_apply,
        hFs p _ ⟨i.val + 1, by omega⟩ i rfl]
      simp

theorem selfdual (σ σInv : W → W) (p : W) (h0 : σ 0 = 0) (h1 : σ 1 = 1) (hp : σ p = p)
    (i0 : σInv 0 = 0) (i1 : σInv 1 = 1) (ip : σInv p = p) :
    ∃ Φ : (Fin 2 → W) → (Fin 2 → W),
        (∀ u, Φ (Φ u) = u) ∧
        (∀ a u v i, Φ (fun j => a * u j + v j) i = a * Φ u i + Φ v i) ∧
        (∀ u, Φ (applySemi σ (dualFMat σ (hondaVMat p 2)) u) =
          applySemi σ (hondaFMat p 2) (Φ u)) ∧
        (∀ u, Φ (applySemi σInv (dualVMat σInv (hondaFMat p 2)) u) =
          applySemi σInv (hondaVMat p 2) (Φ u)) := by
  refine ⟨fun u i => u (Fin.rev i), fun u => ?_, fun a u v i => rfl, fun u => ?_, fun u => ?_⟩
  · funext i; simp
  · funext i; fin_cases i <;>
      simp [applySemi, finSum, dualFMat, dualVMat, hondaFMat, hondaVMat, h0, h1, hp, i0, i1, ip]
  · funext i; fin_cases i <;>
      simp [applySemi, finSum, dualFMat, dualVMat, hondaFMat, hondaVMat, h0, h1, hp, i0, i1, ip]

end P4

section P4b
variable {W : Type} [CommRing W]

theorem sep (σ σInv : W → W) (p : W) (h1 : σ 1 = 1) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hnu : ¬ ∃ q : W, p * q = 1) :
    ¬ ∃ Φ Ψ : (Fin 1 → W) → (Fin 1 → W),
      (∀ u, Φ (Ψ u) = u) ∧
      (∀ a u i, Φ (fun j => a * u j) i = a * Φ u i) ∧
      (∀ u, Φ (applySemi σ (hondaFMat p 1) u) =
        applySemi σ (dualFMat σ (hondaVMat p 1)) (Φ u)) := by
  rintro ⟨Φ, Ψ, hΦΨ, hlin, hcomm⟩
  have hform : ∀ u, Φ u 0 = u 0 * Φ (fun _ => 1) 0 := by
    intro u
    have := hlin (u 0) (fun _ => 1) 0
    have hu : (fun j : Fin 1 => u 0 * (fun _ => (1 : W)) j) = u := by
      funext j; fin_cases j; simp
    rw [hu] at this; exact this
  have hd : Ψ (fun _ => 1) 0 * Φ (fun _ => 1) 0 = 1 := by
    rw [← hform, hΦΨ]
  have hF : applySemi σ (hondaFMat p 1) (fun _ => 1) = fun j => p * (fun _ => (1 : W)) j := by
    funext j; fin_cases j; simp [applySemi, finSum, hondaFMat, h1]
  have hc := congrFun (hcomm (fun _ => 1)) 0
  rw [hF, hlin] at hc
  simp [applySemi, finSum, dualFMat, hondaVMat, h1] at hc
  apply hnu
  refine ⟨Φ (fun _ => 1) 0 * σ (Ψ (fun _ => 1) 0), ?_⟩
  rw [← mul_assoc, hc, ← hmul, mul_comm, hd, h1]

end P4b

theorem part4c : ∃ (W : Type) (_ : CommRing W) (σ σInv : W → W) (p a : W),
      σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      (∀ x, σ (σInv x) = x) ∧ (∀ x, σInv (σ x) = x) ∧ σ p = p ∧
      (¬ ∃ q : W, p * q = 1) ∧
      ¬ DEq (dMul σ σInv p (dF W) (dScalar a)) (dMul σ σInv p (dScalar a) (dF W)) := by
  refine ⟨ℤ × ℤ, inferInstance, Prod.swap, Prod.swap, 0, (1, 0), rfl, rfl, fun x y => rfl,
    fun x y => rfl, fun x => rfl, fun x => rfl, rfl, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    simp at hq
  · intro h
    have := h 1
    simp [dMul, dF, dScalar, dCoeff, dOverlap, iterAut, Nat.repeat] at this

end OMA.X230262

open OMA.X230262 in
theorem OMA.solution : type_of% @OMA.S_mo_230262.main := by
  refine ⟨fun R _ p hp a γ => part1 R p hp a γ, ?_, part4c⟩
  intro W _ σ σInv p h0 h1 hadd hmul hsi his hp
  let e : RingAut W :=
    { toFun := σ, invFun := σInv, left_inv := his, right_inv := hsi, map_mul' := hmul,
      map_add' := hadd }
  have hp' : e p = p := hp
  have i0 : σInv 0 = 0 := by have := his 0; rwa [h0] at this
  have i1 : σInv 1 = 1 := by have := his 1; rwa [h1] at this
  have ip : σInv p = p := by have := his p; rwa [hp] at this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := part2a e p hp'
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    fun h Fm Vm H => part3 e p hp' Fm Vm H, fun h hh => honda e p hp' h hh,
    selfdual σ σInv p h0 h1 hp i0 i1 ip, sep σ σInv p h1 hmul⟩
