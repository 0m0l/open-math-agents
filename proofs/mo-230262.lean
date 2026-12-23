import OMAStatements.S_mo_230262
import Mathlib

-- Problem: mo-230262
-- Upstream: https://mathoverflow.net/questions/230262
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_230262

open OMA.S_mo_230262
open Function
open scoped BigOperators

theorem reps {A : Type} (f : A → A) (n : Nat) (x : A) :
    Nat.repeat f n x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat, ih, Function.iterate_succ_apply']

theorem part1 (R : Type) [CommRing R] (p : Nat) (hp : 1 ≤ p)
    (a : R) (γ : Nat → R) :
    (∀ n, curveFrobenius p (curveVerschiebung p γ) n = (p : R) * γ n) ∧
    (∀ n, curveFrobenius p (curveHomothety a γ) n =
      curveHomothety (a ^ p) (curveFrobenius p γ) n) ∧
    (∀ n, curveHomothety a (curveVerschiebung p γ) n =
      curveVerschiebung p (curveHomothety (a ^ p) γ) n) := by
  have hp' : 0 < p := hp
  have hpos (n : Nat) : 0 < p * (n + 1) := Nat.mul_pos hp' (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have he : p * (n + 1) - 1 + 1 = p * (n + 1) := by have := hpos n; omega
    simp [curveFrobenius, curveVerschiebung, he, Nat.mul_div_cancel_left _ hp']
  · intro n
    have he : p * (n + 1) - 1 + 1 = p * (n + 1) := by have := hpos n; omega
    simp [curveFrobenius, curveHomothety, he, pow_mul]
    ring
  · intro n
    by_cases hd : p ∣ n + 1
    · have hq : 0 < (n + 1) / p := by
        have he := Nat.div_mul_cancel hd
        by_contra hh
        have hz : (n+1)/p = 0 := Nat.eq_zero_of_not_pos hh
        rw [hz, zero_mul] at he
        omega
      have he : p * ((n + 1) / p - 1 + 1) = n + 1 := by
        rw [Nat.sub_add_cancel hq, mul_comm, Nat.div_mul_cancel hd]
      simp [curveHomothety, curveVerschiebung, hd, ← pow_mul, he]
    · simp [curveHomothety, curveVerschiebung, hd]

variable {W : Type} [CommRing W]

def auto (σ σInv : W → W)
    (_h1 : σ 1 = 1) (ha : ∀ a b, σ (a+b) = σ a + σ b)
    (hm : ∀ a b, σ (a*b) = σ a * σ b)
    (hr : ∀ a, σ (σInv a) = a) (hl : ∀ a, σInv (σ a) = a) : W ≃+* W :=
  { toFun := σ, invFun := σInv, left_inv := hl, right_inv := hr,
    map_mul' := hm, map_add' := ha }

theorem iter_eq (s : W ≃+* W) (n : Int) (a : W) :
    iterAut s s.symm n a = (s ^ n) a := by
  cases n with
  | ofNat k =>
    change Nat.repeat s k a = (s ^ (k : Int)) a
    rw [reps, zpow_natCast]
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Function.iterate_succ_apply, ih]
      rfl
  | negSucc k =>
    change Nat.repeat s.symm (k+1) a = (s ^ (Int.negSucc k)) a
    rw [reps, zpow_negSucc, ← inv_pow]
    have h : (s⁻¹ : W ≃+* W) = s.symm := rfl
    rw [h]
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Function.iterate_succ_apply, ih]
      rfl

theorem aut_add (s : W ≃+* W) (m n : Int) (x : W) :
    (s ^ (m+n)) x = (s^m) ((s^n) x) := by
  rw [zpow_add]
  rfl

theorem aut_fix (s : W ≃+* W) (p : W) (hp : s p = p) (n : Int) :
    (s ^ n) p = p := by
  rw [← iter_eq]
  have hs : s.symm p = p := by
    apply s.injective
    simpa using hp.symm
  cases n with
  | ofNat k =>
    simp only [iterAut, reps]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hp, ih]
  | negSucc k =>
    simp only [iterAut, reps]
    induction k with
    | zero => simpa using hs
    | succ k ih => rw [Function.iterate_succ_apply, hs, ih]

theorem overlap_twice (m n : Int) :
    2 * dOverlap m n + (m+n).natAbs = m.natAbs + n.natAbs := by
  have hh := Int.natAbs_add_le m n
  have H (x : Int) : (x.natAbs : Int) = x ∨ (x.natAbs : Int) = -x := by
    by_cases hx : 0 ≤ x
    · exact Or.inl (Int.natAbs_of_nonneg hx)
    · right
      simpa using (Int.natAbs_of_nonneg (a := -x) (by omega))
  rcases H m with h|h <;> rcases H n with j|j <;> rcases H (m+n) with k|k <;>
    unfold dOverlap <;> omega

theorem overlap_assoc (m n k : Int) :
    dOverlap m n + dOverlap (m+n) k = dOverlap n k + dOverlap m (n+k) := by
  have a := overlap_twice m n
  have b := overlap_twice (m+n) k
  have c := overlap_twice n k
  have d := overlap_twice m (n+k)
  rw [add_assoc] at b
  omega

theorem overlap_sym (m n : Int) : dOverlap m n = dOverlap n m := by
  unfold dOverlap
  rw [add_comm m n, add_comm m.natAbs n.natAbs]

theorem overlap_neg (m n : Int) : dOverlap (-m) (-n) = dOverlap m n := by
  unfold dOverlap
  rw [← neg_add, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg]


def mulT (s : W ≃+* W) (p : W) (x y : Int × W) : Int × W :=
  (x.1+y.1, p ^ dOverlap x.1 y.1 * x.2 * (s ^ x.1) y.2)

def tauT (s : W ≃+* W) (x : Int × W) : Int × W :=
  (-x.1, (s ^ (-x.1)) x.2)

theorem mulT_assoc (s : W ≃+* W) (p : W) (hp : s p = p)
    (x y z : Int × W) : mulT s p (mulT s p x y) z = mulT s p x (mulT s p y z) := by
  apply Prod.ext
  · exact add_assoc _ _ _
  · simp only [mulT, map_mul, map_pow, aut_fix s p hp, aut_add]
    have he := congrArg (fun n : Nat => p ^ n) (overlap_assoc x.1 y.1 z.1)
    simp only [pow_add] at he
    calc
      _ = (p ^ dOverlap x.1 y.1 * p ^ dOverlap (x.1+y.1) z.1) *
          (x.2 * (s^x.1) y.2 * (s^x.1) ((s^y.1) z.2)) := by ring
      _ = _ := by rw [he]; ring

theorem tauT_twice (s : W ≃+* W) (x : Int × W) : tauT s (tauT s x) = x := by
  apply Prod.ext
  · simp [tauT]
  · simp only [tauT, neg_neg, ← aut_add, add_neg_cancel, zpow_zero]
    rfl

theorem tauT_mul (s : W ≃+* W) (p : W) (hp : s p = p) (x y : Int × W) :
    tauT s (mulT s p x y) = mulT s p (tauT s y) (tauT s x) := by
  apply Prod.ext
  · simp [tauT, mulT, neg_add_rev]
  · simp only [tauT, mulT, map_mul, map_pow, aut_fix s p hp, overlap_neg,
      overlap_sym y.1 x.1, ← aut_add]
    rw [show -(x.1+y.1)+x.1 = -y.1 by omega,
      show -y.1 + -x.1 = -(x.1+y.1) by omega]
    ring

theorem dMul_eq (s : W ≃+* W) (p : W) (x y : RawD W) :
    dMul s s.symm p x y = x.flatMap (fun a => y.map (mulT s p a)) := by
  simp only [dMul, iter_eq]
  rfl

theorem dTau_eq (s : W ≃+* W) (x : RawD W) :
    dTau s s.symm x = x.map (tauT s) := by simp [dTau, tauT, iter_eq]

theorem dCoeff_eq (x : RawD W) (k : Int) :
    dCoeff x k = (x.map (fun t => if t.1 = k then t.2 else 0)).sum := by
  induction x with
  | nil => rfl
  | cons a x ih => obtain ⟨n,b⟩ := a; simp [dCoeff, ih]

theorem list_double_sum {A B C : Type} [AddCommMonoid C] (x : List A) (y : List B)
    (f : A → B → C) :
    (x.map (fun a => (y.map (f a)).sum)).sum =
      (y.map (fun b => (x.map (fun a => f a b)).sum)).sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add, ih]

theorem sum_flat {A B C : Type} [AddMonoid C] (x : List A) (g : A → List B) (f : B → C) :
    ((x.flatMap g).map f).sum = (x.map (fun a => ((g a).map f).sum)).sum := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem ring_assoc (s : W ≃+* W) (p : W) (hp : s p = p) (x y z : RawD W) :
    dMul s s.symm p (dMul s s.symm p x y) z =
    dMul s s.symm p x (dMul s s.symm p y z) := by
  simp only [dMul_eq, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map]
  congr 1
  funext a
  congr 1
  funext b
  apply List.map_congr_left
  intro c _
  exact mulT_assoc s p hp a b c

theorem ring_tau_mul (s : W ≃+* W) (p : W) (hp : s p = p) (x y : RawD W) :
    DEq (dTau s s.symm (dMul s s.symm p x y))
      (dMul s s.symm p (dTau s s.symm y) (dTau s s.symm x)) := by
  intro k
  simp only [dTau_eq, dMul_eq, dCoeff_eq, List.flatMap_map, sum_flat,
    List.map_map, Function.comp_def, tauT_mul s p hp]
  exact list_double_sum x y _

theorem ring_left_distrib (s : W ≃+* W) (p : W) (x y z : RawD W) :
    DEq (dMul s s.symm p x (dAdd y z)) (dAdd (dMul s s.symm p x y) (dMul s s.symm p x z)) := by
  intro k
  simp only [dMul_eq, dAdd, dCoeff_eq, sum_flat, List.map_append, List.map_map,
    List.sum_append, Function.comp_def]
  exact List.sum_map_add

theorem ring_tau_twice (s : W ≃+* W) (x : RawD W) :
    dTau s s.symm (dTau s s.symm x) = x := by
  simp only [dTau_eq, List.map_map, Function.comp_def, tauT_twice]
  simp


theorem overlap_zero_l (n : Int) : dOverlap 0 n = 0 := by simp [dOverlap]
theorem overlap_zero_r (n : Int) : dOverlap n 0 = 0 := by simp [dOverlap]

theorem ring_one (s : W ≃+* W) (p : W) (x : RawD W) :
    DEq (dMul s s.symm p (dOne W) x) x ∧ DEq (dMul s s.symm p x (dOne W)) x := by
  have l (a : Int × W) : mulT s p (0,1) a = a := by
    simp [mulT, overlap_zero_l]
  have r (a : Int × W) : mulT s p a (0,1) = a := by
    simp [mulT, overlap_zero_r]
  constructor <;> intro k
  · have e : mulT s p (0,1) = id := funext l
    simp [dMul_eq, dOne, e]
  · simp only [dMul_eq, dOne, List.map_cons, List.map_nil, r]
    simp

theorem fsum_eq (n : Nat) (f : Nat → W) :
    finSum n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Finset.sum_range_succ, ih]

theorem semi_eq {h : Nat} (τ : W → W) (M : Fin h → Fin h → W) (v : Fin h → W) (i : Fin h) :
    applySemi τ M v i = ∑ j : Fin h, M i j * τ (v j) := by
  rw [applySemi, fsum_eq, ← Fin.sum_univ_eq_sum_range]
  simp

theorem pair_eq {h : Nat} (u v : Fin h → W) :
    stdPairing u v = ∑ j : Fin h, u j * v j := by
  rw [stdPairing, fsum_eq, ← Fin.sum_univ_eq_sum_range]
  simp

theorem adj {h : Nat} (s : W ≃+* W) (M : Fin h → Fin h → W) (u v : Fin h → W) :
    stdPairing (applySemi s (dualFMat s M) u) v =
      s (stdPairing u (applySemi s.symm M v)) := by
  simp only [pair_eq, semi_eq, dualFMat, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul,
    RingEquiv.apply_symm_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pair_ext {h : Nat} (a b : Fin h → W)
    (H : ∀ v, stdPairing a v = stdPairing b v) : a = b := by
  classical
  funext i
  specialize H (fun j => if j = i then 1 else 0)
  simpa [pair_eq, mul_ite, Finset.sum_ite_eq'] using H

theorem dual_is {h : Nat} (s : W ≃+* W) (p : W) (hp : s p = p)
    (F V : Fin h → Fin h → W) (H : IsDieudonneMat s s.symm p F V) :
    IsDieudonneMat s s.symm p (dualFMat s V) (dualVMat s.symm F) := by
  have hi : s.symm p = p := by apply s.injective; simpa using hp.symm
  constructor
  · intro u
    apply pair_ext
    intro v
    rw [adj, show stdPairing (applySemi s.symm (dualVMat s.symm F) u) (applySemi s.symm V v) =
      s.symm (stdPairing u (applySemi s F (applySemi s.symm V v))) from
      adj s.symm F u (applySemi s.symm V v)]
    rw [s.apply_symm_apply, H.1]
    simp only [pair_eq]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro u
    apply pair_ext
    intro v
    change stdPairing (applySemi s.symm (dualFMat s.symm F) (applySemi s (dualFMat s V) u)) v = _
    rw [adj s.symm, adj s, s.symm_apply_apply, RingEquiv.symm_symm, H.2]
    simp only [pair_eq]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem semi_add {h : Nat} (s : W ≃+* W) (M : Fin h → Fin h → W) (u v : Fin h → W) :
    applySemi s M (fun i => u i + v i) = fun i => applySemi s M u i + applySemi s M v i := by
  funext i
  simp [semi_eq, map_add, mul_add, Finset.sum_add_distrib]

theorem semi_smul {h : Nat} (s : W ≃+* W) (M : Fin h → Fin h → W) (a : W) (u : Fin h → W) :
    applySemi s M (fun i => a * u i) = fun i => s a * applySemi s M u i := by
  funext i
  simp only [semi_eq, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem semi_zero {h : Nat} (s : W ≃+* W) (M : Fin h → Fin h → W) :
    applySemi s M (fun _ => 0) = fun _ => 0 := by
  funext i
  simp [semi_eq]


theorem iterate_additive {A : Type} [Add A] (f : A → A)
    (hf : ∀ a b, f (a+b) = f a + f b) (n : Nat) (a b : A) :
    f^[n] (a+b) = f^[n] a + f^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hf]

theorem iterate_zero {A : Type} [Zero A] (f : A → A) (hf : f 0 = 0) (n : Nat) :
    f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hf]

theorem iterate_semi {h : Nat} (s : W ≃+* W) (M : Fin h → Fin h → W)
    (n : Nat) (a : W) (u : Fin h → W) :
    (applySemi s M)^[n] (fun i => a * u i) =
      fun i => s^[n] a * (applySemi s M)^[n] u i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, semi_smul]

theorem op_add {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W) (n : Int)
    (u v : Fin h → W) :
    iterOp s s.symm F V n (fun i => u i + v i) =
      fun i => iterOp s s.symm F V n u i + iterOp s s.symm F V n v i := by
  cases n <;> simp only [iterOp, reps]
  · exact iterate_additive (applySemi s F) (semi_add s F) _ u v
  · exact iterate_additive (applySemi s.symm V) (semi_add s.symm V) _ u v

theorem op_zero {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W) (n : Int) :
    iterOp s s.symm F V n (fun _ => 0) = fun _ => 0 := by
  cases n <;> simp only [iterOp, reps]
  · exact iterate_zero (applySemi s F) (semi_zero s F) _
  · exact iterate_zero (applySemi s.symm V) (semi_zero s.symm V) _

theorem op_smul {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W) (n : Int)
    (a : W) (v : Fin h → W) :
    iterOp s s.symm F V n (fun i => a * v i) =
      fun i => (s^n) a * iterOp s s.symm F V n v i := by
  rw [← iter_eq]
  cases n <;> simp only [iterOp, iterAut, reps]
  · exact iterate_semi s F _ a v
  · exact iterate_semi s.symm V _ a v

theorem op_normal {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W) (n : Int)
    (u : Fin h → W) :
    iterOp s s.symm F V n u =
      (applySemi s F)^[n.toNat] ((applySemi s.symm V)^[(-n).toNat] u) := by
  cases n with
  | ofNat k => simp [iterOp, reps]
  | negSucc k =>
    simp [iterOp, reps]

theorem cancel_pow {h : Nat} (s : W ≃+* W) (p : W) (hp : s p = p)
    (F V : Fin h → Fin h → W) (H : IsDieudonneMat s s.symm p F V)
    (a b : Nat) (u : Fin h → W) :
    (applySemi s F)^[a] ((applySemi s.symm V)^[b] u) =
    fun i => p ^ min a b * iterOp s s.symm F V ((a : Int) - b) u i := by
  have he (k : Nat) : s^[k] p = p := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hp, ih]
  induction a generalizing b u with
  | zero =>
    rw [op_normal]
    simp
  | succ a ih =>
    cases b with
    | zero =>
      rw [op_normal]
      simp only [Nat.cast_zero, sub_zero, Int.toNat_natCast, Nat.min_zero, pow_zero, one_mul, Int.toNat_eq_zero.mpr (by omega : -(a.succ : Int) ≤ 0), Function.iterate_zero, id_eq]
    | succ b =>
      have hc : (a.succ : Int) - (b.succ : Int) = (a : Int) - b := by omega
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', H.1,
        iterate_semi]
      have hm : min a.succ b.succ = min a b + 1 := by omega
      rw [he, ih, hc, hm, pow_succ]
      funext i
      ring

theorem overlap_normal (m n : Int) :
    min (m.toNat + n.toNat) ((-m).toNat + (-n).toNat) = dOverlap m n := by
  have h := overlap_twice m n
  have abs_eq (x : Int) : x.natAbs = x.toNat + (-x).toNat := by omega
  rw [abs_eq m, abs_eq n, abs_eq (m+n)] at h
  omega

theorem op_comp {h : Nat} (s : W ≃+* W) (p : W)
    (hp : s p = p) (F V : Fin h → Fin h → W) (H : IsDieudonneMat s s.symm p F V)
    (m n : Int) (u : Fin h → W) :
    iterOp s s.symm F V m (iterOp s s.symm F V n u) =
      fun i => p ^ dOverlap m n * iterOp s s.symm F V (m+n) u i := by
  have hc : Function.Commute (applySemi s F) (applySemi s.symm V) := by
    intro v
    rw [H.1, H.2]
  rw [op_normal, op_normal (n := n)]
  rw [(hc.symm.iterate_iterate (-m).toNat n.toNat) _,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    cancel_pow s p hp F V H, overlap_normal]
  have he : ((m.toNat+n.toNat : Nat) : Int) - ((-m).toNat+(-n).toNat : Nat) = m+n := by omega
  rw [he]


theorem act_eq {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W)
    (x : RawD W) (u : Fin h → W) (i : Fin h) :
    dAct s s.symm F V x u i =
      (x.map (fun t => t.2 * iterOp s s.symm F V t.1 u i)).sum := by
  induction x with
  | nil => rfl
  | cons a x ih => obtain ⟨n,b⟩ := a; simp [dAct, ih]

theorem sum_coeff (x : RawD W) (S : Finset Int) (f : Int → W)
    (H : ∀ t ∈ x, t.1 ∈ S) :
    (x.map (fun t => t.2 * f t.1)).sum = ∑ k ∈ S, dCoeff x k * f k := by
  induction x with
  | nil => simp [dCoeff]
  | cons a x ih =>
    obtain ⟨n,b⟩ := a
    have hn := H (n,b) (by simp)
    have hx : ∀ t ∈ x, t.1 ∈ S := fun t ht => H t (by simp [ht])
    simp only [List.map_cons, List.sum_cons, dCoeff, add_mul, Finset.sum_add_distrib]
    rw [ih hx]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq, hn]

theorem act_respects {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W)
    (x y : RawD W) (H : DEq x y) (u : Fin h → W) :
    dAct s s.symm F V x u = dAct s s.symm F V y u := by
  classical
  let S := (x.map Prod.fst).toFinset ∪ (y.map Prod.fst).toFinset
  funext i
  rw [act_eq, act_eq, sum_coeff x S (fun k => iterOp s s.symm F V k u i), sum_coeff y S (fun k => iterOp s s.symm F V k u i)]
  · exact Finset.sum_congr rfl (fun k _ => congrArg (fun a => a * iterOp s s.symm F V k u i) (H k))
  · intro t ht
    exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map_of_mem ht)))
  · intro t ht
    exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr (List.mem_map_of_mem ht)))

theorem act_add_input {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W)
    (x : RawD W) (u v : Fin h → W) :
    dAct s s.symm F V x (fun i => u i + v i) =
      fun i => dAct s s.symm F V x u i + dAct s s.symm F V x v i := by
  funext i
  simp only [act_eq, op_add, mul_add, List.sum_map_add]

theorem act_op {h : Nat} (s : W ≃+* W) (F V : Fin h → Fin h → W)
    (x : RawD W) (m : Int) (u : Fin h → W) (i : Fin h) :
    iterOp s s.symm F V m (dAct s s.symm F V x u) i =
      (x.map (fun t => (s^m) t.2 * iterOp s s.symm F V m (iterOp s s.symm F V t.1 u) i)).sum := by
  induction x with
  | nil => simp [dAct, op_zero]
  | cons a x ih => obtain ⟨n,b⟩ := a; simp [dAct, op_add, op_smul, ih]

theorem act_mul {h : Nat} (s : W ≃+* W) (p : W) (hp : s p = p)
    (F V : Fin h → Fin h → W) (H : IsDieudonneMat s s.symm p F V)
    (x y : RawD W) (u : Fin h → W) :
    dAct s s.symm F V (dMul s s.symm p x y) u =
      dAct s s.symm F V x (dAct s s.symm F V y u) := by
  funext i
  simp only [dMul_eq, act_eq, sum_flat, List.map_map, Function.comp_def, act_op,
    op_comp s p hp F V H, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [mulT]
  ring


theorem hondaF_zero {h : Nat} (p : W) (s : W ≃+* W) (u : Fin h → W)
    (i : Fin h) (hi : i.val = 0) :
    applySemi s (hondaFMat p h) u i = p * s (u ⟨h-1, by omega⟩) := by
  rw [semi_eq]
  let j : Fin h := ⟨h-1, by omega⟩
  rw [Finset.sum_eq_single j]
  · simp [hondaFMat, hi, j, show h-1+1=h by omega]
  · intro k _ hk
    have hn : k.val + 1 ≠ h := by
      intro he
      apply hk
      apply Fin.ext
      dsimp [j]
      omega
    simp [hondaFMat, hi, hn]
  · simp

theorem hondaF_nonzero {h : Nat} (p : W) (s : W ≃+* W) (u : Fin h → W)
    (i : Fin h) (hi : i.val ≠ 0) :
    applySemi s (hondaFMat p h) u i = s (u ⟨i.val-1, by omega⟩) := by
  rw [semi_eq]
  let j : Fin h := ⟨i.val-1, by omega⟩
  rw [Finset.sum_eq_single j]
  · simp [hondaFMat, hi, j, show i.val-1+1=i.val by omega]
  · intro k _ hk
    have hn : k.val + 1 ≠ i.val := by
      intro he
      apply hk
      apply Fin.ext
      dsimp [j]
      omega
    simp [hondaFMat, hi, hn]
  · simp

theorem hondaV_last {h : Nat} (p : W) (s : W ≃+* W) (u : Fin h → W)
    (i : Fin h) (hi : i.val + 1 = h) :
    applySemi s (hondaVMat p h) u i = s (u ⟨0, by omega⟩) := by
  rw [semi_eq]
  let j : Fin h := ⟨0, by omega⟩
  rw [Finset.sum_eq_single j]
  · simp [hondaVMat, hi, j]
  · intro k _ hk
    have hn : k.val ≠ 0 := by
      intro he
      apply hk
      exact Fin.ext he
    have hn' : h ≠ k.val := by omega
    simp [hondaVMat, hi, hn, hn']
  · simp

theorem hondaV_nonlast {h : Nat} (p : W) (s : W ≃+* W) (u : Fin h → W)
    (i : Fin h) (hi : i.val + 1 ≠ h) :
    applySemi s (hondaVMat p h) u i = p * s (u ⟨i.val+1, by omega⟩) := by
  rw [semi_eq]
  let j : Fin h := ⟨i.val+1, by omega⟩
  rw [Finset.sum_eq_single j]
  · simp [hondaVMat, hi, j]
  · intro k _ hk
    have hn : i.val + 1 ≠ k.val := by
      intro he
      apply hk
      exact Fin.ext he.symm
    simp [hondaVMat, hi, hn]
  · simp

theorem honda_is (s : W ≃+* W) (p : W) (hp : s p = p) (h : Nat) :
    IsDieudonneMat s s.symm p (hondaFMat p h) (hondaVMat p h) := by
  have hp' : s.symm p = p := by apply s.injective; simpa using hp.symm
  constructor <;> intro u <;> funext i
  · by_cases hi : i.val = 0
    · rw [hondaF_zero p s _ i hi, hondaV_last p s.symm _ _ (by simp; omega),
        s.apply_symm_apply]
      congr 2
      exact Fin.ext hi.symm
    · rw [hondaF_nonzero p s _ i hi, hondaV_nonlast p s.symm _ _ (by simp; omega),
        map_mul, hp, s.apply_symm_apply]
      congr 2
      apply Fin.ext
      simp
      omega
  · by_cases hi : i.val+1 = h
    · rw [hondaV_last p s.symm _ i hi, hondaF_zero p s _ _ rfl,
        map_mul, hp', s.symm_apply_apply]
      congr 2
      apply Fin.ext
      simp
      omega
    · rw [hondaV_nonlast p s.symm _ i hi, hondaF_nonzero p s _ _ (by simp),
        s.symm_apply_apply]
      congr 2

theorem honda_two (s : W ≃+* W) (p : W) (hp : s p = p) :
    ∃ Φ : (Fin 2 → W) → (Fin 2 → W),
      (∀ u, Φ (Φ u) = u) ∧
      (∀ a u v i, Φ (fun j => a * u j + v j) i = a * Φ u i + Φ v i) ∧
      (∀ u, Φ (applySemi s (dualFMat s (hondaVMat p 2)) u) =
        applySemi s (hondaFMat p 2) (Φ u)) ∧
      (∀ u, Φ (applySemi s.symm (dualVMat s.symm (hondaFMat p 2)) u) =
        applySemi s.symm (hondaVMat p 2) (Φ u)) := by
  have hp' : s.symm p = p := by apply s.injective; simpa using hp.symm
  refine ⟨fun u i => u (1-i), ?_, ?_, ?_, ?_⟩
  · intro u
    funext i
    fin_cases i <;> rfl
  · intros
    rfl
  · intro u
    funext i
    fin_cases i <;> simp [semi_eq, Fin.sum_univ_two, dualFMat, hondaVMat, hondaFMat, hp]
  · intro u
    funext i
    fin_cases i <;> simp [semi_eq, Fin.sum_univ_two, dualVMat, hondaVMat, hondaFMat, hp']

theorem honda_one (s : W ≃+* W) (p : W)
    (H : ¬ ∃ q : W, p*q=1) :
    ¬ ∃ Φ Ψ : (Fin 1 → W) → (Fin 1 → W),
      (∀ u, Φ (Ψ u) = u) ∧
      (∀ a u i, Φ (fun j => a * u j) i = a * Φ u i) ∧
      (∀ u, Φ (applySemi s (hondaFMat p 1) u) =
        applySemi s (dualFMat s (hondaVMat p 1)) (Φ u)) := by
  rintro ⟨Φ, Ψ, hsurj, hlin, heq⟩
  let u := Ψ (fun _ => 1)
  have hu : Φ u = fun _ => 1 := hsurj _
  have hf : applySemi s (hondaFMat p 1) u = fun i => p * s (u i) := by
    funext i
    fin_cases i
    simp [semi_eq, hondaFMat]
  have he := congrFun (heq u) 0
  rw [hf, hlin, hu] at he
  simp [semi_eq, dualFMat, hondaVMat] at he
  exact H ⟨_, he⟩

end OMA.Aux_mo_230262

theorem OMA.solution : type_of% @OMA.S_mo_230262.main := by
  classical
  open OMA.S_mo_230262 OMA.Aux_mo_230262 in
  refine ⟨part1, ?_, ?_⟩
  · intro W _ σ σInv p _ h1 ha hm hr hl hp
    let s := auto σ σInv h1 ha hm hr hl
    have hs : (s : W → W) = σ := rfl
    have hsi : (s.symm : W → W) = σInv := rfl
    have hsp : s p = p := hp
    rw [← hs, ← hsi]
    refine ⟨?_, ring_one s p, ring_left_distrib s p, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ring_tau_mul s p hsp, ?_, ?_, ?_, ?_, ?_, honda_two s p hsp, honda_one s p⟩
    · intro x y z
      rw [ring_assoc s p hsp]
      intro k
      rfl
    · intro x y z
      rw [dMul_eq, dMul_eq, dAdd, List.flatMap_append, ← dMul_eq, ← dMul_eq]
      intro k
      rfl
    · intro a k
      simp [dF, dScalar, dMul, dCoeff, iterAut, Nat.repeat, dOverlap]
    · intro a k
      simp [dScalar, dV, dMul, dCoeff, iter_eq, dOverlap]
    · intro k
      simp [dF, dV, dScalar, dMul, dCoeff, iterAut, Nat.repeat, dOverlap]
    · intro k
      simp [dF, dV, dScalar, dMul, dCoeff, iter_eq, dOverlap]
    · intro x k
      rw [ring_tau_twice]
    · intro x y k
      simp [dTau, dAdd, List.map_append]
    · intro a k
      simp [dTau, dScalar, dCoeff, iterAut, Nat.repeat]
    · intro k
      simp [dTau, dF, dV, dCoeff, iter_eq]
    · intro k
      simp [dTau, dF, dV, dCoeff, iterAut, Nat.repeat]
    · intro h F V H
      refine ⟨dual_is s p hsp F V H, ?_, ?_, adj s V, adj s.symm F,
        act_respects s F V, ?_, ?_, act_mul s p hsp F V H⟩
      · funext i j
        exact s.apply_symm_apply _
      · funext i j
        exact s.symm_apply_apply _
      · intro v
        rfl
      · intro v
        funext i
        simp [dOne, dAct, iterOp, Nat.repeat]
    · intro h _
      exact honda_is s p hsp h
  · let σ : ℤ × ℤ → ℤ × ℤ := fun x => (x.2,x.1)
    refine ⟨ℤ × ℤ, inferInstance, σ, σ, 0, (1,0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro x y
      rfl
    · intro x y
      rfl
    · intro x
      rfl
    · intro x
      rfl
    · rfl
    · rintro ⟨q,hq⟩
      have he := congrArg Prod.fst hq
      norm_num at he
    · intro H
      have he := congrArg Prod.fst (H 1)
      norm_num [dMul, dF, dScalar, dCoeff, iterAut, Nat.repeat, dOverlap, σ] at he
