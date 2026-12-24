import OMAStatements.S_mo_347448
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_347448

open Finset

section Basics
variable {K : Type*} [CommRing K]

theorem finSum_eq : ∀ {d : Nat} (f : Fin d → K), finSum f = ∑ i, f i
  | 0, _ => by simp [finSum]
  | d + 1, f => by
    rw [finSum, finSum_eq, Fin.sum_univ_castSucc]

abbrev toM {d : Nat} (A : Mat d K) : Matrix (Fin d) (Fin d) K := Matrix.of A

theorem toM_matMul {d : Nat} (A B : Mat d K) : toM (matMul A B) = toM A * toM B := by
  ext i j; simp [matMul, finSum_eq, Matrix.mul_apply]

theorem toM_matPow {d : Nat} (A : Mat d K) (k : Nat) : toM (matPow A k) = (toM A) ^ k := by
  induction k with
  | zero => ext i j; simp [matPow, matOne, Matrix.one_apply]
  | succ k ih => rw [matPow, toM_matMul, ih, pow_succ]

theorem toM_matZero {d : Nat} : toM (matZero : Mat d K) = 0 := by
  ext i j; simp [matZero]

theorem toM_inj {d : Nat} {A B : Mat d K} (h : toM A = toM B) : A = B := by
  funext i j; exact congrFun (congrFun h i) j

/-- matrices of generators -/
abbrev Em (n : Nat) : Matrix (Fin (n+1)) (Fin (n+1)) K := toM (repE n K)
abbrev Hm (n : Nat) : Matrix (Fin (n+1)) (Fin (n+1)) K := toM (repH n K)
abbrev Fm (n : Nat) : Matrix (Fin (n+1)) (Fin (n+1)) K := toM (repF n K)

def evM (n : Nat) (x : UExpr K) : Matrix (Fin (n+1)) (Fin (n+1)) K := toM (evalRep n x)

theorem evM_const (n : Nat) (c : K) : evM n (.const c) = c • (1 : Matrix _ _ K) := by
  ext i j; simp [evM, evalRep, matSmul, matOne, Matrix.one_apply]
theorem evM_genE (n : Nat) : evM n (.genE : UExpr K) = Em n := rfl
theorem evM_genH (n : Nat) : evM n (.genH : UExpr K) = Hm n := rfl
theorem evM_genF (n : Nat) : evM n (.genF : UExpr K) = Fm n := rfl
theorem evM_add (n : Nat) (x y : UExpr K) : evM n (.add x y) = evM n x + evM n y := by
  ext i j; simp [evM, evalRep, matAdd]
theorem evM_neg (n : Nat) (x : UExpr K) : evM n (.neg x) = - evM n x := by
  ext i j; simp [evM, evalRep, matNeg]
theorem evM_mul (n : Nat) (x y : UExpr K) : evM n (.mul x y) = evM n x * evM n y := by
  simp only [evM, evalRep, toM_matMul]

theorem isNil_iff (x : UExpr K) : IsNilpotent x ↔ ∀ n, _root_.IsNilpotent (evM n x) := by
  unfold IsNilpotent
  constructor
  · intro h n
    obtain ⟨k, hk⟩ := h n
    exact ⟨k, by rw [evM, ← toM_matPow, hk, toM_matZero]⟩
  · intro h n
    obtain ⟨k, hk⟩ := h n
    exact ⟨k, toM_inj (by rw [toM_matPow, toM_matZero]; exact hk)⟩

/-- basis vectors -/
def bv (n k : Nat) : Fin (n+1) → K := fun r => if r.val = k then 1 else 0

theorem sum_fin_val {n : Nat} (g : Nat → K) : ∑ r : Fin (n+1), g r.val = ∑ r ∈ range (n+1), g r :=
  Fin.sum_univ_eq_sum_range g (n+1)

theorem Em_bv (n k : Nat) : (Em n).mulVec (bv n k) = ((k * (n + 1 - k) : Nat) : K) • bv (K := K) n (k - 1) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, repE, bv, Pi.smul_apply, smul_eq_mul]
  rw [sum_fin_val (fun s => (if r.val + 1 = s then (((s * (n + 1 - s) : Nat)) : K) else 0) * (if s = k then 1 else 0))]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (range (n+1)) k]
  by_cases hk : k ∈ range (n+1)
  · rw [if_pos hk]
    by_cases h1 : r.val + 1 = k
    · subst h1; simp
    · rw [if_neg h1]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · have : ¬ r.val = k - 1 := by omega
        simp [this]
  · rw [if_neg hk]
    have : n + 1 - k = 0 := by simp at hk; omega
    simp [this]

theorem Hm_bv (n k : Nat) : (Hm n).mulVec (bv n k) = ((n : K) - 2 * (k : K)) • bv (K := K) n k := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, repH, bv, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · by_cases h : r.val = k
    · simp [h]
    · simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem Fm_bv (n k : Nat) : (Fm n).mulVec (bv n k) = bv (K := K) n (k + 1) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, repF, bv]
  rw [sum_fin_val (fun s => (if r.val = s + 1 then (1:K) else 0) * (if s = k then 1 else 0))]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (range (n+1)) k]
  by_cases hk : k ∈ range (n+1)
  · rw [if_pos hk]
  · rw [if_neg hk]; simp at hk
    have : ¬ r.val = k + 1 := by omega
    simp [this]

theorem bv_val (n : Nat) (r : Fin (n+1)) : bv (K := K) n r.val = Pi.single r 1 := by
  funext s; simp [bv, Pi.single_apply, Fin.ext_iff]

theorem ext_bv {n : Nat} {A B : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (h : ∀ k, k ≤ n → A.mulVec (bv n k) = B.mulVec (bv n k)) : A = B := by
  ext i j
  have := congrFun (h j.val (by omega)) i
  rw [bv_val] at this
  simpa [Matrix.mulVec_single_one] using this

end Basics
end OMA.S_mo_347448
namespace OMA.S_mo_347448
open Finset

section Rel
variable {K : Type*} [CommRing K]

theorem cast_ck (n k : Nat) (hk : k ≤ n + 1) : (((k * (n + 1 - k)) : Nat) : K) = (k : K) * ((n : K) + 1 - k) := by
  push_cast [Nat.cast_sub hk]; ring

theorem std_he (n : Nat) : Hm n * Em n = Em n * Hm n + (2 : Matrix (Fin (n+1)) (Fin (n+1)) K) * Em n := by
  apply ext_bv; intro k hk
  rw [two_mul]
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Em_bv, Hm_bv, Matrix.mulVec_smul, smul_smul, ← add_smul]
  congr 1
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring

theorem std_fh (n : Nat) : Fm n * Hm n = Hm n * Fm n + (2 : Matrix (Fin (n+1)) (Fin (n+1)) K) * Fm n := by
  apply ext_bv; intro k hk
  rw [two_mul]
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Fm_bv, Hm_bv, Matrix.mulVec_smul]
  rw [← two_smul K (bv n (k+1)), ← add_smul]; congr 1; push_cast; ring

theorem std_fe (n : Nat) : Fm n * Em n = Em n * Fm n - (Hm n : Matrix (Fin (n+1)) (Fin (n+1)) K) := by
  apply ext_bv; intro k hk
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Em_bv, Matrix.mulVec_smul, Fm_bv, Fm_bv, Em_bv, Hm_bv]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    simp only [zero_mul, Nat.cast_zero, zero_smul, zero_add, Nat.sub_self, Nat.add_sub_cancel]
    rw [← sub_smul]; simp
  · rw [show k - 1 + 1 = k by omega, show k + 1 - 1 = k by omega, ← sub_smul]
    congr 1
    rw [cast_ck n k (by omega), cast_ck n (k+1) (by omega)]; push_cast; ring

end Rel

section Trip
variable {K : Type*} [CommRing K]

structure Trip (R : Type*) [Ring R] where
  e : R
  h : R
  f : R
  he : h * e = e * h + 2 * e
  fe : f * e = e * f - h
  fh : f * h = h * f + 2 * f

def stdTrip (K : Type*) [CommRing K] (n : Nat) : Trip (Matrix (Fin (n+1)) (Fin (n+1)) K) :=
  ⟨Em n, Hm n, Fm n, std_he n, std_fe n, std_fh n⟩

variable {R : Type*} [Ring R] [Algebra K R]

def evalAt (T : Trip R) : UExpr K → R
  | .const c => algebraMap K R c
  | .genE => T.e
  | .genH => T.h
  | .genF => T.f
  | .add x y => evalAt T x + evalAt T y
  | .neg x => - evalAt T x
  | .mul x y => evalAt T x * evalAt T y

theorem evM_eq_evalAt (n : Nat) (x : UExpr K) : evM n x = evalAt (stdTrip K n) x := by
  induction x with
  | const c => rw [evM_const]; simp [evalAt, Algebra.algebraMap_eq_smul_one]
  | genE => rfl
  | genH => rfl
  | genF => rfl
  | add x y ihx ihy => rw [evM_add, ihx, ihy]; rfl
  | neg x ihx => rw [evM_neg, ihx]; rfl
  | mul x y ihx ihy => rw [evM_mul, ihx, ihy]; rfl

def mon (T : Trip R) (i m j : Nat) : R := T.e ^ i * T.h ^ m * T.f ^ j

def evalList (T : Trip R) (l : List (K × Nat × Nat × Nat)) : R :=
  (l.map (fun t => t.1 • mon T t.2.1 t.2.2.1 t.2.2.2)).sum

theorem evalList_nil (T : Trip R) : evalList T ([] : List (K × Nat × Nat × Nat)) = 0 := by
  simp [evalList]
theorem evalList_cons (T : Trip R) (a : K × Nat × Nat × Nat) (l : List (K × Nat × Nat × Nat)) :
    evalList T (a :: l) = a.1 • mon T a.2.1 a.2.2.1 a.2.2.2 + evalList T l := by
  simp [evalList]
theorem evalList_append (T : Trip R) (l1 l2 : List (K × Nat × Nat × Nat)) :
    evalList T (l1 ++ l2) = evalList T l1 + evalList T l2 := by
  simp [evalList]

theorem evalList_flatMap (T : Trip R) (l : List (K × Nat × Nat × Nat))
    (g : K × Nat × Nat × Nat → List (K × Nat × Nat × Nat)) :
    evalList T (l.flatMap g) = (l.map (fun a => evalList T (g a))).sum := by
  induction l with
  | nil => simp [evalList]
  | cons a l ih => rw [List.flatMap_cons, evalList_append, ih]; simp

theorem evalList_scale (T : Trip R) (s : K) (l : List (K × Nat × Nat × Nat)) :
    evalList T (scalePBW s l) = s • evalList T l := by
  induction l with
  | nil => simp [scalePBW, evalList]
  | cons a l ih =>
    have : scalePBW s (a :: l) = (s * a.1, a.2.1, a.2.2.1, a.2.2.2) :: scalePBW s l := rfl
    rw [this, evalList_cons, evalList_cons, ih, smul_add, smul_smul]

theorem evalList_E (T : Trip R) (l : List (K × Nat × Nat × Nat)) :
    evalList T (mulPBWByE l) = T.e * evalList T l := by
  induction l with
  | nil => simp [mulPBWByE, evalList]
  | cons a l ih =>
    have : mulPBWByE (a :: l) = (a.1, a.2.1 + 1, a.2.2.1, a.2.2.2) :: mulPBWByE l := rfl
    rw [this, evalList_cons, evalList_cons, ih, mul_add, mul_smul_comm]
    simp only [mon, pow_succ', mul_assoc]

theorem h_epow (T : Trip R) (i : Nat) : T.h * T.e ^ i = T.e ^ i * T.h + 2 * (i : R) * T.e ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, T.he]
    push_cast
    have hc : ∀ x : R, (i : R) * x = x * (i : R) := fun x => (Nat.cast_commute i x).eq
    noncomm_ring

theorem evalList_H (T : Trip R) (l : List (K × Nat × Nat × Nat)) :
    evalList T (mulPBWByH l) = T.h * evalList T l := by
  induction l with
  | nil => simp [mulPBWByH, evalList]
  | cons a l ih =>
    have : mulPBWByH (a :: l) = (a.1, a.2.1, a.2.2.1 + 1, a.2.2.2) ::
        (2 * (a.2.1 : K) * a.1, a.2.1, a.2.2.1, a.2.2.2) :: mulPBWByH l := rfl
    rw [this, evalList_cons, evalList_cons, evalList_cons, ih, mul_add, mul_smul_comm, ← add_assoc]
    congr 1
    simp only [mon]
    rw [← mul_assoc, ← mul_assoc, h_epow, add_mul, add_mul, smul_add]
    congr 1
    · rw [pow_succ']; simp only [mul_assoc]
    · rw [show (2 * (a.2.1 : R) * T.e ^ a.2.1) = ((2 * (a.2.1:K)) • T.e ^ a.2.1) by
        rw [Algebra.smul_def]; simp [map_ofNat]]
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul, mul_comm]

end Trip
end OMA.S_mo_347448
namespace OMA.S_mo_347448
open Finset

section PBW
variable {K : Type*} [CommRing K] {R : Type*} [Ring R] [Algebra K R]

theorem f_epow (T : Trip R) (k : Nat) : T.f * T.e ^ (k+1) =
    T.e ^ (k+1) * T.f - (k+1) • (T.e ^ k * T.h) - ((k+1)*k) • T.e ^ k := by
  induction k with
  | zero => simp [T.fe]
  | succ k ih =>
    calc T.f * T.e ^ (k+1+1) = (T.f * T.e ^ (k+1)) * T.e := by rw [pow_succ _ (k+1), mul_assoc]
      _ = T.e ^ (k+1) * (T.f * T.e) - (k+1) • (T.e ^ k * (T.h * T.e)) - ((k+1)*k) • (T.e ^ k * T.e) := by
        rw [ih]; noncomm_ring
      _ = _ := by
        rw [T.fe, T.he, pow_succ _ (k+1), pow_succ _ k]
        simp only [mul_sub, mul_add, smul_add, two_mul, mul_assoc]
        module

theorem f_hpow (T : Trip R) (m : Nat) : T.f * T.h ^ m = (T.h + 2) ^ m * T.f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, T.fh, pow_succ, mul_assoc]; noncomm_ring

def hp (T : Trip R) (l : List (K × Nat × Nat × Nat)) : R :=
  (l.map (fun a => a.1 • T.h ^ a.2.2.1)).sum

theorem Fh_shape (c : K) (i : Nat) : ∀ (m j : Nat), ∀ a ∈ mulPBWFh c i m j, a.2.1 = i ∧ a.2.2.2 = j + 1
  | 0, j => by intro a ha; simp [mulPBWFh] at ha; subst ha; simp
  | m + 1, j => by
    intro a ha
    simp only [mulPBWFh, List.mem_flatMap] at ha
    obtain ⟨b, hb, hab⟩ := ha
    have := Fh_shape c i m j b hb
    obtain ⟨c', i', m', j'⟩ := b
    simp at hab this
    rcases hab with h | h <;> subst h <;> simp [this]

theorem evalList_shape (T : Trip R) (i j : Nat) : ∀ (l : List (K × Nat × Nat × Nat)),
    (∀ a ∈ l, a.2.1 = i ∧ a.2.2.2 = j) → evalList T l = T.e ^ i * hp T l * T.f ^ j
  | [], _ => by simp [evalList, hp]
  | a :: l, h => by
    rw [evalList_cons, evalList_shape T i j l (fun b hb => h b (List.mem_cons_of_mem a hb))]
    obtain ⟨h1, h2⟩ := h a List.mem_cons_self
    simp only [hp, List.map_cons, List.sum_cons, mon, h1, h2]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

theorem hp_flat (T : Trip R) : ∀ (l : List (K × Nat × Nat × Nat)),
    hp T (l.flatMap (fun (x : K × Nat × Nat × Nat) => match x with
      | (c', i', m', j') => [(c', i', m' + 1, j'), (2 * c', i', m', j')])) = hp T l * (T.h + 2)
  | [] => by simp [hp]
  | a :: l => by
    rw [List.flatMap_cons]
    have ih := hp_flat T l
    simp only [hp] at ih ⊢
    rw [List.map_append, List.sum_append, ih]
    obtain ⟨c', i', m', j'⟩ := a
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [add_mul, mul_add, smul_mul_assoc, pow_succ, ← smul_smul]
    congr 1; rw [mul_add, mul_two, smul_add, smul_add, two_smul]

theorem hp_Fh (T : Trip R) (c : K) (i j : Nat) : ∀ m, hp T (mulPBWFh c i m j) = c • (T.h + 2) ^ m
  | 0 => by simp [mulPBWFh, hp]
  | m + 1 => by
    rw [mulPBWFh, hp_flat, hp_Fh T c i j m, pow_succ, smul_mul_assoc]

theorem evalList_Fh (T : Trip R) (c : K) (i m j : Nat) :
    evalList T (mulPBWFh c i m j) = c • (T.e ^ i * (T.f * T.h ^ m) * T.f ^ j) := by
  rw [evalList_shape T i (j+1) _ (Fh_shape c i m j), hp_Fh, f_hpow, pow_succ']
  rw [mul_smul_comm, smul_mul_assoc]; congr 1; simp only [mul_assoc]

theorem nsmul_eq_ksmul (k : Nat) (x : R) : k • x = ((k : Nat) : K) • x := by
  rw [Nat.cast_smul_eq_nsmul]

theorem evalList_F (T : Trip R) (l : List (K × Nat × Nat × Nat)) :
    evalList T (mulPBWByF l) = T.f * evalList T l := by
  induction l with
  | nil => simp [mulPBWByF, evalList]
  | cons a l ih =>
    rw [mulPBWByF, List.flatMap_cons, evalList_append, ← mulPBWByF, ih, evalList_cons, mul_add]
    congr 1
    obtain ⟨c, i, m, j⟩ := a
    rcases i with _ | i
    · simp only [evalList_Fh, mon, pow_zero, one_mul, mul_smul_comm]
      simp only [mul_assoc]
    · simp only [evalList_append, evalList_Fh, evalList_cons, evalList_nil, add_zero, mon]
      rw [mul_smul_comm, show T.f * (T.e^(i+1) * T.h^m * T.f^j) = (T.f * T.e^(i+1)) * T.h^m * T.f^j by
        simp only [mul_assoc], f_epow]
      rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K]
      simp only [sub_mul, smul_mul_assoc, mul_assoc, pow_succ']
      module

theorem evalList_iter (T : Trip R) (step : List (K × Nat × Nat × Nat) → List (K × Nat × Nat × Nat))
    (x : R) (hs : ∀ l, evalList T (step l) = x * evalList T l) :
    ∀ k l, evalList T (iterPBW step k l) = x ^ k * evalList T l
  | 0, l => by simp [iterPBW]
  | k + 1, l => by rw [iterPBW, hs, evalList_iter T step x hs k l, pow_succ', mul_assoc]

theorem evalList_mulPBW (T : Trip R) (u v : List (K × Nat × Nat × Nat)) :
    evalList T (mulPBW u v) = evalList T u * evalList T v := by
  induction u with
  | nil => simp [mulPBW, evalList]
  | cons a u ih =>
    rw [mulPBW, List.flatMap_cons, evalList_append, ← mulPBW, ih, evalList_cons, add_mul]
    congr 1
    obtain ⟨c, i, m, j⟩ := a
    simp only
    rw [evalList_scale, evalList_iter T _ _ (evalList_E T), evalList_iter T _ _ (evalList_H T),
      evalList_iter T _ _ (evalList_F T), mon, smul_mul_assoc]
    simp only [mul_assoc]

theorem evalList_toPBW (T : Trip R) (x : UExpr K) : evalList T (toPBW x) = evalAt T x := by
  induction x with
  | const c => simp [toPBW, evalList, mon, evalAt, Algebra.algebraMap_eq_smul_one]
  | genE => simp [toPBW, evalList, mon, evalAt]
  | genH => simp [toPBW, evalList, mon, evalAt]
  | genF => simp [toPBW, evalList, mon, evalAt]
  | add x y ihx ihy => rw [toPBW, evalList_append, ihx, ihy]; rfl
  | neg x ihx => rw [toPBW, evalList_scale, ihx]; simp [evalAt]
  | mul x y ihx ihy => rw [toPBW, evalList_mulPBW, ihx, ihy]; rfl

end PBW
end OMA.S_mo_347448
namespace OMA.S_mo_347448
open Finset

section Box
variable {K : Type*} [CommRing K] {R : Type*} [Ring R] [Algebra K R]

def box (b : Nat) : Finset (Nat × Nat × Nat) := range b ×ˢ (range b ×ˢ range b)

def boxSum (T : Trip R) (c : Nat → Nat → Nat → K) (b : Nat) : R :=
  ∑ t ∈ box b, c t.1 t.2.1 t.2.2 • mon T t.1 t.2.1 t.2.2

theorem coeffOfPBW_cons (a : K × Nat × Nat × Nat) (l : List (K × Nat × Nat × Nat)) (i m j : Nat) :
    coeffOfPBW (a :: l) i m j =
      (if (a.2.1, a.2.2.1, a.2.2.2) = (i, m, j) then a.1 else 0) + coeffOfPBW l i m j := by
  obtain ⟨c, i', m', j'⟩ := a
  simp only [coeffOfPBW, List.foldr_cons, Prod.mk.injEq]
  split_ifs <;> simp

theorem coeffOfPBW_nil (i m j : Nat) : coeffOfPBW ([] : List (K × Nat × Nat × Nat)) i m j = 0 := rfl

def InB (b : Nat) (l : List (K × Nat × Nat × Nat)) : Prop :=
  ∀ a ∈ l, a.2.1 < b ∧ a.2.2.1 < b ∧ a.2.2.2 < b

theorem exists_InB : ∀ (l : List (K × Nat × Nat × Nat)), ∃ b, InB b l
  | [] => ⟨0, by simp [InB]⟩
  | a :: l => by
    obtain ⟨b, hb⟩ := exists_InB l
    refine ⟨max b (a.2.1 + a.2.2.1 + a.2.2.2 + 1), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst h; omega
    · have := hb x h; omega

theorem InB_mono {b b' : Nat} (hb : b ≤ b') {l : List (K × Nat × Nat × Nat)} (h : InB b l) : InB b' l :=
  fun a ha => by have := h a ha; omega

theorem coeff_out (b : Nat) : ∀ (l : List (K × Nat × Nat × Nat)), InB b l →
    ∀ i m j, ¬ (i < b ∧ m < b ∧ j < b) → coeffOfPBW l i m j = 0
  | [], _, _, _, _, _ => rfl
  | a :: l, h, i, m, j, hn => by
    rw [coeffOfPBW_cons, coeff_out b l (fun x hx => h x (List.mem_cons_of_mem a hx)) i m j hn]
    have := h a List.mem_cons_self
    rw [if_neg]; · simp
    intro he; simp only [Prod.mk.injEq] at he; omega

theorem evalList_box (T : Trip R) (b : Nat) : ∀ (l : List (K × Nat × Nat × Nat)), InB b l →
    evalList T l = boxSum T (coeffOfPBW l) b
  | [], _ => by simp [evalList, boxSum, coeffOfPBW_nil]
  | a :: l, h => by
    rw [evalList_cons, evalList_box T b l (fun x hx => h x (List.mem_cons_of_mem a hx))]
    simp only [boxSum, coeffOfPBW_cons, add_smul, sum_add_distrib]
    congr 1
    have ha := h a List.mem_cons_self
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq (box b) (a.2.1, a.2.2.1, a.2.2.2)]
    rw [if_pos (by simp [box]; omega)]

/-- PBW representation of evaluations -/
theorem evalAt_box (T : Trip R) (x : UExpr K) (b : Nat) (hb : InB b (toPBW x)) :
    evalAt T x = boxSum T (pbwCoeff x) b := by
  rw [← evalList_toPBW, evalList_box T b _ hb]; rfl

theorem boxSum_mono (T : Trip R) (c : Nat → Nat → Nat → K) {b b' : Nat} (hb : b ≤ b')
    (hc : ∀ i m j, ¬ (i < b ∧ m < b ∧ j < b) → c i m j = 0) :
    boxSum T c b = boxSum T c b' := by
  unfold boxSum
  apply Finset.sum_subset
  · intro t ht; simp [box] at ht ⊢; omega
  · intro t _ ht
    rw [hc, zero_smul]
    simpa [box] using ht

theorem boxSum_sub (T : Trip R) (c d : Nat → Nat → Nat → K) (b : Nat) :
    boxSum T c b - boxSum T d b = boxSum T (fun i m j => c i m j - d i m j) b := by
  simp only [boxSum, ← sum_sub_distrib, sub_smul]

end Box

section Faithful
variable {K : Type*} [Field K] [CharZero K]

def Pc (n k i : Nat) : Nat := ∏ l ∈ range i, ((k - l) * (n + 1 - (k - l)))

theorem Fpow_bv (n : Nat) : ∀ (j k : Nat), ((Fm n) ^ j).mulVec (bv (K := K) n k) = bv n (k + j)
  | 0, k => by simp
  | j + 1, k => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, Fm_bv, Fpow_bv n j (k+1)]; congr 1; omega

theorem Hpow_bv (n : Nat) : ∀ (m k : Nat), ((Hm n) ^ m).mulVec (bv (K := K) n k) =
    ((n : K) - 2 * (k : K)) ^ m • bv n k
  | 0, k => by simp
  | m + 1, k => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, Hm_bv, Matrix.mulVec_smul, Hpow_bv n m k, smul_smul, pow_succ,
      mul_comm]

theorem Epow_bv (n : Nat) : ∀ (i k : Nat), ((Em n) ^ i).mulVec (bv (K := K) n k) =
    ((Pc n k i : Nat) : K) • bv n (k - i)
  | 0, k => by simp [Pc]
  | i + 1, k => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, Em_bv, Matrix.mulVec_smul, Epow_bv n i (k-1), smul_smul]
    congr 1
    · rw [← Nat.cast_mul]; congr 1
      simp only [Pc]; rw [prod_range_succ', mul_comm]
      congr 1
      · apply prod_congr rfl; intro l _; rw [show k - (l + 1) = k - 1 - l by omega]
    · congr 1; omega

theorem Pc_zero_of_lt (n k i : Nat) (h : k < i) : Pc n k i = 0 := by
  unfold Pc
  apply prod_eq_zero (mem_range.mpr h)
  simp

theorem Pc_zero_of_big (n k i : Nat) (hi : 0 < i) (h : n < k) : Pc n k i = 0 := by
  unfold Pc
  apply prod_eq_zero (mem_range.mpr hi)
  simp; omega

theorem Pc_ne_zero (n i : Nat) (h : i ≤ n) : Pc n n i ≠ 0 := by
  unfold Pc
  rw [prod_ne_zero_iff]
  intro l hl
  simp at hl
  apply Nat.mul_ne_zero <;> omega

theorem mon_bv (n i m j s : Nat) : (mon (stdTrip K n) i m j).mulVec (bv n s) =
    (((Pc n (s + j) i : Nat) : K) * ((n : K) - 2 * ((s + j : Nat) : K)) ^ m) • bv n (s + j - i) := by
  simp only [mon, stdTrip]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Fpow_bv, Hpow_bv, Matrix.mulVec_smul, Epow_bv,
    smul_smul, mul_comm]

theorem poly_vanish (a : Nat → K) (b s0 j0 : Nat)
    (h : ∀ s, s0 ≤ s → ∑ m ∈ range b, a m * (-(((s + j0 : Nat)) : K)) ^ m = 0) :
    ∀ m, m < b → a m = 0 := by
  let p : Polynomial K := ∑ m ∈ range b, Polynomial.C (a m) * Polynomial.X ^ m
  have hroot : ∀ s, s0 ≤ s → p.IsRoot (-(((s + j0 : Nat)) : K)) := by
    intro s hs
    simp only [p, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact h s hs
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun s : {s : Nat // s0 ≤ s} => -(((s.1 + j0 : Nat)) : K))
    · intro x y hxy
      simp only [neg_inj, Nat.cast_inj] at hxy
      exact Subtype.ext (by omega)
    · intro x; exact hroot x.1 x.2
  intro m hm
  have := congrArg (fun q => Polynomial.coeff q m) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single m] at this
  · simpa using this
  · intro k _ hk; simp [Ne.symm hk]
  · intro hm'; exact absurd (mem_range.mpr hm) hm'

theorem bv_apply (n k : Nat) (r : Fin (n+1)) : bv (K := K) n k r = if r.val = k then 1 else 0 := rfl

theorem comp_formula (n s r : Nat) (hr : r < n + 1) (i m j : Nat) :
    ((mon (stdTrip K n) i m j).mulVec (bv n s)) ⟨r, hr⟩ =
      ((Pc n (s + j) i : Nat) : K) * ((n : K) - 2 * ((s + j : Nat) : K)) ^ m *
        (if r = s + j - i then 1 else 0) := by
  rw [mon_bv, Pi.smul_apply, bv_apply, smul_eq_mul]

theorem boxSum_comp (c : Nat → Nat → Nat → K) (b n s r : Nat) (hr : r < n + 1) :
    ((boxSum (stdTrip K n) c b).mulVec (bv n s)) ⟨r, hr⟩ =
      ∑ i ∈ range b, ∑ m ∈ range b, ∑ j ∈ range b, c i m j *
        (((Pc n (s + j) i : Nat) : K) * ((n : K) - 2 * ((s + j : Nat) : K)) ^ m *
          (if r = s + j - i then 1 else 0)) := by
  simp only [boxSum, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    comp_formula]
  simp only [box, Finset.sum_product]

theorem faithful (c : Nat → Nat → Nat → K) (b : Nat)
    (h : ∀ n, boxSum (stdTrip K n) c b = 0) :
    ∀ i m j, i < b → m < b → j < b → c i m j = 0 := by
  intro i0 m0 j0
  induction j0 using Nat.strong_induction_on generalizing i0 m0 with
  | _ j0 ih =>
  intro hi0 hm0 hj0
  revert m0
  apply poly_vanish (fun m => c i0 m j0) b i0 j0 _
  intro s hs
  have hv := congrArg (fun M => (M.mulVec (bv (s + j0) s)) ⟨s + j0 - i0, by omega⟩) (h (s + j0))
  simp only [Matrix.zero_mulVec, Pi.zero_apply] at hv
  rw [boxSum_comp] at hv
  rw [Finset.sum_eq_single i0] at hv
  · have key : ∀ m ∈ range b, ∑ j ∈ range b, c i0 m j * (((Pc (s + j0) (s + j) i0 : Nat) : K) *
        (((s + j0 : Nat) : K) - 2 * (((s + j : Nat)) : K)) ^ m *
        (if s + j0 - i0 = s + j - i0 then (1 : K) else 0)) =
        c i0 m j0 * (((Pc (s + j0) (s + j0) i0 : Nat) : K)) * (-(((s + j0 : Nat)) : K)) ^ m := by
      intro m hm
      rw [Finset.sum_eq_single j0]
      · rw [if_pos rfl]; push_cast; ring
      · intro j hj hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ih j hlt i0 m hi0 (by simpa using hm) (by simpa using hj)]; ring
        · rcases Nat.eq_zero_or_pos i0 with hz | hz
          · subst hz; rw [if_neg (by omega)]; ring
          · rw [Pc_zero_of_big _ _ _ hz (by omega)]; push_cast; ring
      · intro hj; exact absurd (mem_range.mpr hj0) hj
    rw [Finset.sum_congr rfl key] at hv
    have hP : ((Pc (s + j0) (s + j0) i0 : Nat) : K) ≠ 0 := by
      exact_mod_cast Pc_ne_zero _ _ (by omega)
    have : (∑ m ∈ range b, c i0 m j0 * (-(((s + j0 : Nat)) : K)) ^ m) *
        ((Pc (s + j0) (s + j0) i0 : Nat) : K) = 0 := by
      rw [sum_mul, ← hv]; apply sum_congr rfl; intro m _; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 hP
  · intro i hi hne
    apply Finset.sum_eq_zero; intro m hm
    apply Finset.sum_eq_zero; intro j hj
    by_cases hr : s + j0 - i0 = s + j - i
    · rcases lt_trichotomy j j0 with hlt | heq | hgt
      · rw [ih j hlt i m (by simpa using hi) (by simpa using hm) (by simpa using hj)]; ring
      · by_cases hle : i ≤ s + j
        · exact absurd (by omega) hne
        · rw [Pc_zero_of_lt _ _ _ (by omega)]; push_cast; ring
      · rcases Nat.eq_zero_or_pos i with hz | hz
        · omega
        · rw [Pc_zero_of_big _ _ _ hz (by omega)]; push_cast; ring
    · rw [if_neg hr]; ring
  · intro hi; exact absurd (mem_range.mpr hi0) hi

end Faithful
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section ExpS
variable (K : Type*) [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]

theorem powX_formula (Q X Y Z : R) (hY : Q * X = X * Q + Y) (hZ : Q * Y = Y * Q + Z)
    (hQZ : Q * Z = Z * Q) : ∀ k : Nat, Q ^ (k+2) * X = X * Q ^ (k+2) + ((k:K) + 2) • (Y * Q ^ (k+1)) +
      (((k:K)+2)*((k:K)+1)/2) • (Z * Q ^ k)
  | 0 => by
    have : Q ^ (0+2) * X = X * Q ^ 2 + (2:K) • (Y * Q ^ 1) + (1:K) • (Z * Q ^ 0) := by
      rw [show Q ^ (0+2) * X = Q * (Q * X) by rw [zero_add, sq, mul_assoc], hY, mul_add, ← mul_assoc, hY,
        hZ, two_smul, one_smul, sq, pow_one, pow_zero, mul_one, add_mul, mul_assoc]
      abel
    rw [this]; norm_num
  | k + 1 => by
    have ih := powX_formula Q X Y Z hY hZ hQZ k
    rw [show Q ^ (k+1+2) * X = Q * (Q ^ (k+2) * X) by rw [← mul_assoc, ← pow_succ']]
    rw [ih, mul_add, mul_add, ← mul_assoc, hY, mul_smul_comm, mul_smul_comm, ← mul_assoc, hZ,
      ← mul_assoc, hQZ]
    simp only [add_mul, mul_assoc, ← pow_succ']
    push_cast
    rw [show k + 2 + 1 = k + 1 + 2 by ring, show k + 1 + 1 = k + 2 by ring]
    module

def expS (Q : R) (M : Nat) : R := ∑ k ∈ range M, ((k.factorial : K)⁻¹) • Q ^ k

theorem fact_id1 (k : Nat) : ((((k+2).factorial : Nat) : K)⁻¹) * ((k:K) + 2) = (((k+1).factorial : Nat) : K)⁻¹ := by
  have h2 : ((k:K) + 2) ≠ 0 := by norm_cast
  have : (((k+2).factorial : Nat) : K) = ((k:K)+2) * (((k+1).factorial : Nat) : K) := by
    rw [Nat.factorial_succ (k+1)]; push_cast; ring
  rw [this, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

theorem fact_id2 (k : Nat) : ((((k+2).factorial : Nat) : K)⁻¹) * (((k:K)+2)*((k:K)+1)/2) =
    (1/2 : K) * ((k.factorial : Nat) : K)⁻¹ := by
  have h1 : ((k.factorial : Nat) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((k:K) + 2) ≠ 0 := by norm_cast
  have h3 : ((k:K) + 1) ≠ 0 := by norm_cast
  have : (((k+2).factorial : Nat) : K) = ((k:K)+2) * ((k:K)+1) * ((k.factorial : Nat) : K) := by
    rw [Nat.factorial_succ (k+1), Nat.factorial_succ k]; push_cast; ring
  rw [this]; field_simp

theorem expS_conj (Q X Y Z : R) (m : Nat) (hQ : Q ^ m = 0) (hY : Q * X = X * Q + Y)
    (hZ : Q * Y = Y * Q + Z) (hQZ : Q * Z = Z * Q) :
    expS K Q (m+2) * X = (X + Y + (1/2 : K) • Z) * expS K Q (m+2) := by
  have hQ1 : Q ^ (m+1) = 0 := by rw [pow_succ, hQ, zero_mul]
  unfold expS
  rw [sum_mul, add_mul, add_mul, mul_sum, mul_sum, smul_mul_assoc, mul_sum]
  -- LHS
  rw [sum_range_succ', sum_range_succ']
  simp only [smul_mul_assoc, powX_formula K Q X Y Z hY hZ hQZ]
  -- RHS pieces
  rw [sum_range_succ' _ (m+1), sum_range_succ' _ m]
  rw [sum_range_succ _ (m+1), sum_range_succ' _ m]
  rw [sum_range_succ _ (m+1), sum_range_succ _ m]
  simp only [hQ, hQ1, mul_zero, smul_zero, add_zero, mul_smul_comm, pow_zero, pow_one, mul_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_mul, zero_add]
  rw [hY]
  have key : ∀ k ∈ range m, ((((k+1+1).factorial : Nat) : K)⁻¹) • (X * Q ^ (k+2) + ((k:K) + 2) • (Y * Q ^ (k+1)) +
      (((k:K)+2)*((k:K)+1)/2) • (Z * Q ^ k)) =
      ((((k+1+1).factorial : Nat) : K)⁻¹) • (X * Q ^ (k+1+1)) +
      ((((k+1).factorial : Nat) : K)⁻¹) • (Y * Q ^ (k+1)) +
      (1/2 : K) • ((((k.factorial : Nat) : K)⁻¹) • (Z * Q ^ k)) := by
    intro k _
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, fact_id1, fact_id2]
  rw [sum_congr rfl key, sum_add_distrib, sum_add_distrib, smul_sum]
  abel

theorem expS_unit (Q : R) (m : Nat) (hQ : Q ^ m = 0) : IsUnit (expS K Q (m+2)) := by
  unfold expS
  rw [sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  have : (∑ k ∈ range (m+1), ((((k+1).factorial : Nat) : K)⁻¹) • Q ^ (k+1)) =
      Q * ∑ k ∈ range (m+1), ((((k+1).factorial : Nat) : K)⁻¹) • Q ^ k := by
    rw [mul_sum]; apply sum_congr rfl; intro k _; rw [mul_smul_comm, pow_succ']
  rw [this]
  apply IsNilpotent.isUnit_add_one
  apply Commute.isNilpotent_mul_right
  · apply Commute.sum_right; intro k _; exact (Commute.pow_right (Commute.refl Q) k).smul_right _
  · exact ⟨m, hQ⟩

end ExpS
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Conj2
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]

def evalR (e h f : R) : UExpr K → R
  | .const c => algebraMap K R c
  | .genE => e
  | .genH => h
  | .genF => f
  | .add x y => evalR e h f x + evalR e h f y
  | .neg x => - evalR e h f x
  | .mul x y => evalR e h f x * evalR e h f y

theorem evalAt_eq_evalR (T : Trip R) (x : UExpr K) : evalAt T x = evalR T.e T.h T.f x := by
  induction x <;> simp_all [evalAt, evalR]

variable (K) in
def Le (a b c d : K) (e h f : R) : R :=
  algebraMap K R (a*a) * e + algebraMap K R (-(a*c)) * h + algebraMap K R (-(c*c)) * f
variable (K) in
def Lh (a b c d : K) (e h f : R) : R :=
  algebraMap K R (-(2*a*b)) * e + algebraMap K R (a*d+b*c) * h + algebraMap K R (2*c*d) * f
variable (K) in
def Lf (a b c d : K) (e h f : R) : R :=
  algebraMap K R (-(b*b)) * e + algebraMap K R (b*d) * h + algebraMap K R (d*d) * f

theorem evalR_act (g : SL2 K) (e h f : R) (x : UExpr K) :
    evalR e h f (sl2Act g x) = evalR (Le K g.a g.b g.c g.d e h f) (Lh K g.a g.b g.c g.d e h f)
      (Lf K g.a g.b g.c g.d e h f) x := by
  induction x <;> simp_all [sl2Act, evalR, Le, Lh, Lf]

def ConjP (P e h f e' h' f' : R) : Prop := P * e = e' * P ∧ P * h = h' * P ∧ P * f = f' * P

theorem conj_evalR {P e h f e' h' f' : R} (hc : ConjP P e h f e' h' f') (x : UExpr K) :
    P * evalR e h f x = evalR e' h' f' x * P := by
  induction x with
  | const c => exact (Algebra.commutes c P).symm
  | genE => exact hc.1
  | genH => exact hc.2.1
  | genF => exact hc.2.2
  | add x y ihx ihy => simp only [evalR, mul_add, add_mul, ihx, ihy]
  | neg x ihx => simp only [evalR, mul_neg, neg_mul, ihx]
  | mul x y ihx ihy => simp only [evalR]; rw [← mul_assoc, ihx, mul_assoc, ihy, mul_assoc]

theorem conj_sm {P u u' : R} (hP : P * u = u' * P) (α : K) :
    P * (algebraMap K R α * u) = (algebraMap K R α * u') * P := by
  rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hP, ← mul_assoc]

theorem conj_lin {P u v w u' v' w' : R} (h1 : P*u = u'*P) (h2 : P*v = v'*P) (h3 : P*w = w'*P) (α β γ : K) :
    P * (algebraMap K R α * u + algebraMap K R β * v + algebraMap K R γ * w) =
      (algebraMap K R α * u' + algebraMap K R β * v' + algebraMap K R γ * w') * P := by
  rw [mul_add, mul_add, conj_sm h1, conj_sm h2, conj_sm h3, add_mul, add_mul]

theorem conj_L {P e h f e' h' f' : R} (hc : ConjP P e h f e' h' f') (a b c d : K) :
    ConjP P (Le K a b c d e h f) (Lh K a b c d e h f) (Lf K a b c d e h f)
      (Le K a b c d e' h' f') (Lh K a b c d e' h' f') (Lf K a b c d e' h' f') :=
  ⟨conj_lin hc.1 hc.2.1 hc.2.2 _ _ _, conj_lin hc.1 hc.2.1 hc.2.2 _ _ _, conj_lin hc.1 hc.2.1 hc.2.2 _ _ _⟩

theorem conj_trans {P Q e h f e1 h1 f1 e2 h2 f2 : R} (hP : ConjP P e h f e1 h1 f1)
    (hQ : ConjP Q e1 h1 f1 e2 h2 f2) : ConjP (Q * P) e h f e2 h2 f2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, hP.1, ← mul_assoc, hQ.1, mul_assoc]
  · rw [mul_assoc, hP.2.1, ← mul_assoc, hQ.2.1, mul_assoc]
  · rw [mul_assoc, hP.2.2, ← mul_assoc, hQ.2.2, mul_assoc]

theorem L_comp (a1 b1 c1 d1 a2 b2 c2 d2 : K) (e h f : R) :
    Le K a1 b1 c1 d1 (Le K a2 b2 c2 d2 e h f) (Lh K a2 b2 c2 d2 e h f) (Lf K a2 b2 c2 d2 e h f) =
      Le K (a2*a1+b2*c1) (a2*b1+b2*d1) (c2*a1+d2*c1) (c2*b1+d2*d1) e h f ∧
    Lh K a1 b1 c1 d1 (Le K a2 b2 c2 d2 e h f) (Lh K a2 b2 c2 d2 e h f) (Lf K a2 b2 c2 d2 e h f) =
      Lh K (a2*a1+b2*c1) (a2*b1+b2*d1) (c2*a1+d2*c1) (c2*b1+d2*d1) e h f ∧
    Lf K a1 b1 c1 d1 (Le K a2 b2 c2 d2 e h f) (Lh K a2 b2 c2 d2 e h f) (Lf K a2 b2 c2 d2 e h f) =
      Lf K (a2*a1+b2*c1) (a2*b1+b2*d1) (c2*a1+d2*c1) (c2*b1+d2*d1) e h f := by
  simp only [Le, Lh, Lf, ← Algebra.smul_def]
  refine ⟨?_, ?_, ?_⟩ <;> module

end Conj2
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Conj3
variable {K : Type*} [Field K] [CharZero K]

abbrev MK (K : Type*) [Field K] (n : Nat) := Matrix (Fin (n+1)) (Fin (n+1)) K

theorem Em_pow_zero (n : Nat) : (Em n : MK K n) ^ (n+1) = 0 := by
  apply ext_bv; intro k hk
  rw [Epow_bv, Pc_zero_of_lt _ _ _ (by omega)]; simp

theorem Fm_pow_zero (n : Nat) : (Fm n : MK K n) ^ (n+1) = 0 := by
  apply ext_bv; intro k hk
  rw [Fpow_bv]; simp only [Matrix.zero_mulVec]
  funext r; simp only [bv, Pi.zero_apply]; rw [if_neg (by omega)]

theorem he' (n : Nat) : (Hm n : MK K n) * Em n = Em n * Hm n + (2:K) • Em n := by
  rw [std_he, two_smul, two_mul]
theorem fh' (n : Nat) : (Fm n : MK K n) * Hm n = Hm n * Fm n + (2:K) • Fm n := by
  rw [std_fh, two_smul, two_mul]
theorem fe' (n : Nat) : (Fm n : MK K n) * Em n = Em n * Fm n - Hm n := std_fe n

def ConjStd (n : Nat) (a b c d : K) : Prop :=
  ∃ P : MK K n, IsUnit P ∧ ConjP P (Em n) (Hm n) (Fm n)
    (Le K a b c d (Em n) (Hm n) (Fm n)) (Lh K a b c d (Em n) (Hm n) (Fm n)) (Lf K a b c d (Em n) (Hm n) (Fm n))

theorem ConjStd_comp (n : Nat) {a1 b1 c1 d1 a2 b2 c2 d2 : K} (h1 : ConjStd n a1 b1 c1 d1)
    (h2 : ConjStd n a2 b2 c2 d2) :
    ConjStd n (a2*a1+b2*c1) (a2*b1+b2*d1) (c2*a1+d2*c1) (c2*b1+d2*d1) := by
  obtain ⟨P, hPu, hP⟩ := h1
  obtain ⟨Q, hQu, hQ⟩ := h2
  refine ⟨Q * P, hQu.mul hPu, ?_⟩
  have := conj_trans hP (conj_L hQ a1 b1 c1 d1)
  obtain ⟨e1, e2, e3⟩ := L_comp a1 b1 c1 d1 a2 b2 c2 d2 (Em n : MK K n) (Hm n) (Fm n)
  rw [e1, e2, e3] at this
  exact this

theorem ConjStd_u (n : Nat) (t : K) : ConjStd n 1 t 0 1 := by
  set Q : MK K n := t • Em n
  have hQ : Q ^ (n+1) = 0 := by simp only [Q, smul_pow, Em_pow_zero, smul_zero]
  refine ⟨expS K Q (n+1+2), expS_unit K Q (n+1) hQ, ?_, ?_, ?_⟩
  · rw [expS_conj K Q (Em n) 0 0 (n+1) hQ (by simp only [Q, smul_mul_assoc, mul_smul_comm, add_zero]) (by simp) (by simp)]
    congr 1; simp only [Le, ← Algebra.smul_def]; module
  · rw [expS_conj K Q (Hm n) ((-2*t) • Em n) 0 (n+1) hQ ?_ ?_ (by simp)]
    · congr 1; simp only [Lh, ← Algebra.smul_def]; module
    · simp only [Q, smul_mul_assoc, mul_smul_comm, he', mul_add, smul_add]; module
    · simp only [Q, smul_mul_smul_comm, add_zero]; congr 1; ring
  · rw [expS_conj K Q (Fm n) (t • Hm n) ((-2*t*t) • Em n) (n+1) hQ ?_ ?_ ?_]
    · congr 1; simp only [Lf, ← Algebra.smul_def]; module
    · simp only [Q, smul_mul_assoc, mul_smul_comm]
      rw [show Em n * Fm n = Fm n * Em n + (Hm n : MK K n) by rw [fe']; abel]; module
    · simp only [Q, smul_mul_assoc, mul_smul_comm, he']; module
    · simp only [Q, smul_mul_smul_comm, mul_comm t]

theorem ConjStd_l (n : Nat) (t : K) : ConjStd n 1 0 t 1 := by
  set Q : MK K n := t • Fm n
  have hQ : Q ^ (n+1) = 0 := by simp only [Q, smul_pow, Fm_pow_zero, smul_zero]
  refine ⟨expS K Q (n+1+2), expS_unit K Q (n+1) hQ, ?_, ?_, ?_⟩
  · rw [expS_conj K Q (Em n) ((-t) • Hm n) ((-2*t*t) • Fm n) (n+1) hQ ?_ ?_ ?_]
    · congr 1; simp only [Le, ← Algebra.smul_def]; module
    · simp only [Q, smul_mul_assoc, mul_smul_comm, fe']; module
    · simp only [Q, smul_mul_assoc, mul_smul_comm, fh']; module
    · simp only [Q, smul_mul_smul_comm, mul_comm t]
  · rw [expS_conj K Q (Hm n) ((2*t) • Fm n) 0 (n+1) hQ ?_ ?_ (by simp)]
    · congr 1; simp only [Lh, ← Algebra.smul_def]; module
    · simp only [Q, smul_mul_assoc, mul_smul_comm, fh']; module
    · simp only [Q, smul_mul_smul_comm, add_zero]; congr 1; ring
  · rw [expS_conj K Q (Fm n) 0 0 (n+1) hQ (by simp only [Q, smul_mul_assoc, mul_smul_comm, add_zero]) (by simp) (by simp)]
    congr 1; simp only [Lf, ← Algebra.smul_def]; module

theorem ConjStd_cne (n : Nat) (a b c d : K) (hdet : a * d - b * c = 1) (hc : c ≠ 0) :
    ConjStd n a b c d := by
  have h1 := ConjStd_comp n (ConjStd_u n ((d-1)/c)) (ConjStd_l n c)
  have h2 := ConjStd_comp n h1 (ConjStd_u n ((a-1)/c))
  convert h2 using 1 <;> field_simp <;>
    first | ring1 | linear_combination hdet | linear_combination (-1)*hdet | linear_combination (-2)*hdet | linear_combination 2*hdet

theorem ConjStd_all (n : Nat) (a b c d : K) (hdet : a * d - b * c = 1) : ConjStd n a b c d := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by rintro rfl; simp [hc] at hdet
    have h1 := ConjStd_cne n (a+b) b (c+d) d (by linear_combination hdet) (by rw [hc]; simpa using hd)
    have h2 := ConjStd_comp n (ConjStd_l n (-1)) h1
    convert h2 using 1 <;> ring
  · exact ConjStd_cne n a b c d hdet hc

theorem evM_eq_evalR (n : Nat) (x : UExpr K) : evM n x = evalR (Em n) (Hm n) (Fm n) x := by
  rw [evM_eq_evalAt, evalAt_eq_evalR]; rfl

theorem evM_conj (g : SL2 K) (n : Nat) :
    ∃ P : MK K n, IsUnit P ∧ ∀ x : UExpr K, P * evM n x = evM n (sl2Act g x) * P := by
  obtain ⟨P, hPu, hP⟩ := ConjStd_all n g.a g.b g.c g.d g.det_eq
  refine ⟨P, hPu, fun x => ?_⟩
  rw [evM_eq_evalR, evM_eq_evalR, evalR_act]
  exact conj_evalR hP x

theorem nil_conj_iff {n : Nat} {P A B : MK K n} (hP : IsUnit P) (h : P * A = B * P) :
    _root_.IsNilpotent A ↔ _root_.IsNilpotent B := by
  have hk : ∀ k : Nat, P * A ^ k = B ^ k * P := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
  constructor
  · rintro ⟨k, hk0⟩; refine ⟨k, ?_⟩
    have := hk k; rw [hk0, mul_zero] at this
    exact (hP.mul_left_eq_zero).mp this.symm
  · rintro ⟨k, hk0⟩; refine ⟨k, ?_⟩
    have := hk k; rw [hk0, zero_mul] at this
    exact (hP.mul_right_eq_zero).mp this

theorem nil_act_iff (g : SL2 K) (x : UExpr K) : IsNilpotent x ↔ IsNilpotent (sl2Act g x) := by
  rw [isNil_iff, isNil_iff]
  apply forall_congr'; intro n
  obtain ⟨P, hPu, hP⟩ := evM_conj g n
  exact nil_conj_iff hPu (hP x)

end Conj3
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Part1
variable {K : Type*} [Field K] [CharZero K]

theorem entry_eq {n : Nat} (M : MK K n) (r s : Fin (n+1)) : M r s = (M.mulVec (bv n s.val)) r := by
  rw [bv_val]; simp [Matrix.mulVec_single_one]

theorem lowtri_pow {n : Nat} (M : MK K n) (hM : ∀ r s : Fin (n+1), r.val ≤ s.val → M r s = 0) :
    ∀ k : Nat, ∀ r s : Fin (n+1), r.val < s.val + k → (M ^ k) r s = 0 := by
  intro k; induction k with
  | zero => intro r s hrs; simp [Matrix.one_apply]; intro h; subst h; omega
  | succ k ih =>
    intro r s hrs
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro t _
    by_cases hts : t.val ≤ s.val
    · rw [hM t s hts, mul_zero]
    · rw [ih r t (by omega), zero_mul]

theorem lowtri_nil {n : Nat} (M : MK K n) (hM : ∀ r s : Fin (n+1), r.val ≤ s.val → M r s = 0) :
    _root_.IsNilpotent M :=
  ⟨n+1, by ext r s; rw [lowtri_pow M hM (n+1) r s (by omega)]; rfl⟩

theorem negweight_nil (y : UExpr K) (hy : InNegWeightSubspace y) (n : Nat) :
    _root_.IsNilpotent (evM n y) := by
  obtain ⟨b, hb⟩ := exists_InB (toPBW y)
  apply lowtri_nil
  intro r s hrs
  rw [entry_eq (evM n y) r s, evM_eq_evalAt, evalAt_box _ y b hb]
  rw [show r = ⟨r.val, r.isLt⟩ from rfl, boxSum_comp]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro m _
  apply Finset.sum_eq_zero; intro j _
  by_cases hji : j > i
  · rw [if_neg (by omega)]; ring
  · rw [hy i m j hji]; ring

theorem part1 (x : UExpr K) (hx : IsUnstable x) : IsNilpotent x := by
  obtain ⟨g, hg⟩ := hx
  rw [nil_act_iff g, isNil_iff]
  exact negweight_nil _ hg

end Part1

section Part3
variable {K : Type*} [Field K] [CharZero K]

theorem u3_filt : InFiltration 3 (u3Counterexample (K := K)) := by
  intro i m j hijm
  have h1 : ¬ (1 = i ∧ 0 = m ∧ 0 = j) := by omega
  have h2 : ¬ (0 = i ∧ 1 = m ∧ 1 = j) := by omega
  have h3 : ¬ (0 = i ∧ 0 = m ∧ 1 = j) := by omega
  have h4 : ¬ (0 = i ∧ 0 = m ∧ 3 = j) := by omega
  simp [pbwCoeff, u3Counterexample, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF,
    mulPBWFh, scalePBW, coeffOfPBW, h1, h2, h3, h4]

theorem u3_coeff3 (g : SL2 K) : pbwCoeff (sl2Act g (u3Counterexample (K := K))) 3 0 0 = 4 * g.b ^ 6 := by
  simp [pbwCoeff, sl2Act, u3Counterexample, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF,
    mulPBWFh, scalePBW, coeffOfPBW]
  ring_nf

theorem u3_coeff1 (g : SL2 K) (hb : g.b = 0) :
    pbwCoeff (sl2Act g (u3Counterexample (K := K))) 1 0 0 = g.a ^ 2 := by
  simp [pbwCoeff, sl2Act, u3Counterexample, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF,
    mulPBWFh, scalePBW, coeffOfPBW, hb]
  ring

theorem u3_not_unstable : ¬ IsUnstable (u3Counterexample (K := K)) := by
  rintro ⟨g, hg⟩
  have h3 := hg 3 0 0 (by omega)
  rw [u3_coeff3] at h3
  have hb : g.b = 0 := by
    have : g.b ^ 6 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · norm_num at h
      · exact h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have h1 := hg 1 0 0 (by omega)
  rw [u3_coeff1 g hb] at h1
  have ha : g.a = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
  have := g.det_eq
  rw [ha, hb] at this; simp at this

theorem u3_nil : IsNilpotent (u3Counterexample (K := K)) := by
  rw [isNil_iff]; intro n
  set F : MK K n := Fm n
  set E : MK K n := Em n
  set H : MK K n := Hm n
  have hfe : F * E = E * F - H := fe' n
  have hhf : H * F = F * H - (2:K) • F := by rw [fh' n]; abel
  set Q : MK K n := F * F
  have hQ : Q ^ (n+1) = 0 := by
    simp only [Q, ← sq, ← pow_mul]
    rw [show 2 * (n+1) = (n+1) + (n+1) by ring, pow_add, Fm_pow_zero, zero_mul]
  set Y : MK K n := (-2:K) • (F * H) + (2:K) • F
  set Z : MK K n := (-8:K) • (F * (F * F))
  have hY : Q * E = E * Q + Y := by
    have : Q * E = E * F * F - H * F - F * H := by
      simp only [Q]; rw [mul_assoc, hfe, mul_sub, ← mul_assoc, hfe, sub_mul]
    rw [this, hhf]; simp only [Y, Q, mul_assoc]; module
  have hZ : Q * Y = Y * Q + Z := by
    have k1 : F * (H * F) = F * (F * H) - (2:K) • (F * F) := by rw [hhf, mul_sub, mul_smul_comm]
    have k2 : F * (H * (F * F)) = F * (F * (F * H)) - (4:K) • (F * (F * F)) := by
      rw [← mul_assoc H, hhf, sub_mul, smul_mul_assoc, mul_assoc, k1]
      simp only [mul_sub, mul_smul_comm, mul_assoc]; module
    simp only [Y, Z, Q, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, k2]
    module
  have hQZ : Q * Z = Z * Q := by simp only [Q, Z, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hc := expS_conj K Q E Y Z (n+1) hQ hY hZ hQZ
  have hu : evM n (u3Counterexample (K := K)) = E + Y + (1/2 : K) • Z := by
    rw [evM_eq_evalR]
    simp only [u3Counterexample, evalR, ← Algebra.smul_def, Y, Z, E, F, H]
    module
  rw [← hu] at hc
  rw [← nil_conj_iff (expS_unit K Q (n+1) hQ) hc]
  exact ⟨n+1, Em_pow_zero n⟩

end Part3
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Deg
variable {K : Type*} [CommRing K]

def DegL (d : Nat) (l : List (K × Nat × Nat × Nat)) : Prop := ∀ a ∈ l, a.2.1 + a.2.2.1 + a.2.2.2 ≤ d

theorem DegL_mono {d d' : Nat} (h : d ≤ d') {l : List (K × Nat × Nat × Nat)} (hl : DegL d l) : DegL d' l :=
  fun a ha => (hl a ha).trans h

theorem DegL_append {d : Nat} {l1 l2 : List (K × Nat × Nat × Nat)} (h1 : DegL d l1) (h2 : DegL d l2) :
    DegL d (l1 ++ l2) := by
  intro a ha; rcases List.mem_append.mp ha with h | h
  · exact h1 a h
  · exact h2 a h

theorem DegL_E {d : Nat} {l : List (K × Nat × Nat × Nat)} (h : DegL d l) : DegL (d+1) (mulPBWByE l) := by
  intro a ha; simp only [mulPBWByE, List.mem_map] at ha
  obtain ⟨⟨c, i, m, j⟩, hb, rfl⟩ := ha
  have := h _ hb; simp at this ⊢; omega

theorem DegL_H {d : Nat} {l : List (K × Nat × Nat × Nat)} (h : DegL d l) : DegL (d+1) (mulPBWByH l) := by
  intro a ha; simp only [mulPBWByH, List.mem_flatMap] at ha
  obtain ⟨⟨c, i, m, j⟩, hb, hab⟩ := ha
  have := h _ hb; simp at this hab
  rcases hab with rfl | rfl <;> simp <;> omega

theorem Fh_deg (c : K) (i : Nat) : ∀ (m j : Nat), ∀ a ∈ mulPBWFh c i m j,
    a.2.1 = i ∧ a.2.2.1 ≤ m ∧ a.2.2.2 = j + 1
  | 0, j => by intro a ha; simp [mulPBWFh] at ha; subst ha; simp
  | m + 1, j => by
    intro a ha
    simp only [mulPBWFh, List.mem_flatMap] at ha
    obtain ⟨b, hb, hab⟩ := ha
    have := Fh_deg c i m j b hb
    obtain ⟨c', i', m', j'⟩ := b
    simp at hab this
    rcases hab with h | h <;> subst h <;> simp <;> omega

theorem DegL_F {d : Nat} {l : List (K × Nat × Nat × Nat)} (h : DegL d l) : DegL (d+1) (mulPBWByF l) := by
  intro a ha; simp only [mulPBWByF, List.mem_flatMap] at ha
  obtain ⟨⟨c, i, m, j⟩, hb, hab⟩ := ha
  have := h _ hb; simp at this
  rcases i with _ | i
  · have := Fh_deg c 0 m j a hab; omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with hab | rfl | rfl
    · have := Fh_deg c (i+1) m j a hab; omega
    · simp; omega
    · simp; omega

theorem DegL_iter (step : List (K × Nat × Nat × Nat) → List (K × Nat × Nat × Nat))
    (hs : ∀ d l, DegL d l → DegL (d+1) (step l)) : ∀ k d l, DegL d l → DegL (d+k) (iterPBW step k l)
  | 0, d, l, h => h
  | k + 1, d, l, h => by
    rw [iterPBW, ← add_assoc]; exact hs _ _ (DegL_iter step hs k d l h)

theorem DegL_scale {d : Nat} (s : K) {l : List (K × Nat × Nat × Nat)} (h : DegL d l) : DegL d (scalePBW s l) := by
  intro a ha; simp only [scalePBW, List.mem_map] at ha
  obtain ⟨⟨c, i, m, j⟩, hb, rfl⟩ := ha
  have := h _ hb; simpa using this

theorem DegL_mul {d1 d2 : Nat} {u v : List (K × Nat × Nat × Nat)} (hu : DegL d1 u) (hv : DegL d2 v) :
    DegL (d1 + d2) (mulPBW u v) := by
  intro a ha; simp only [mulPBW, List.mem_flatMap] at ha
  obtain ⟨⟨c, i, m, j⟩, hb, hab⟩ := ha
  have h1 := hu _ hb; simp at h1
  have := DegL_scale c (DegL_iter _ (fun d l h => DegL_E h) i _ _ (DegL_iter _ (fun d l h => DegL_H h) m _ _
    (DegL_iter _ (fun d l h => DegL_F h) j _ _ hv))) a hab
  omega

def sdeg : UExpr K → Nat
  | .const _ => 0
  | .genE => 1
  | .genH => 1
  | .genF => 1
  | .add x y => max (sdeg x) (sdeg y)
  | .neg x => sdeg x
  | .mul x y => sdeg x + sdeg y

theorem DegL_toPBW (x : UExpr K) : DegL (sdeg x) (toPBW x) := by
  induction x with
  | const c => intro a ha; simp [toPBW] at ha; subst ha; simp [sdeg]
  | genE => intro a ha; simp [toPBW] at ha; subst ha; simp [sdeg]
  | genH => intro a ha; simp [toPBW] at ha; subst ha; simp [sdeg]
  | genF => intro a ha; simp [toPBW] at ha; subst ha; simp [sdeg]
  | add x y ihx ihy =>
    exact DegL_append (DegL_mono (le_max_left _ _) ihx) (DegL_mono (le_max_right _ _) ihy)
  | neg x ihx => exact DegL_scale _ ihx
  | mul x y ihx ihy => exact DegL_mul ihx ihy

theorem sdeg_act (g : SL2 K) (x : UExpr K) : sdeg (sl2Act g x) = sdeg x := by
  induction x <;> simp_all [sl2Act, sdeg]

theorem coeff_deg {d : Nat} : ∀ (l : List (K × Nat × Nat × Nat)), DegL d l →
    ∀ i m j, i + m + j > d → coeffOfPBW l i m j = 0
  | [], _, _, _, _, _ => rfl
  | a :: l, h, i, m, j, hn => by
    rw [coeffOfPBW_cons, coeff_deg l (fun x hx => h x (List.mem_cons_of_mem a hx)) i m j hn]
    have := h a List.mem_cons_self
    rw [if_neg]; · simp
    intro he; simp only [Prod.mk.injEq] at he; omega

theorem pbwCoeff_deg (x : UExpr K) (i m j : Nat) (h : i + m + j > sdeg x) : pbwCoeff x i m j = 0 :=
  coeff_deg _ (DegL_toPBW x) i m j h

def q2 (A B C D E F G H I J : K) : UExpr K :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.const A) (.mul (.const B) .genE))
    (.mul (.const C) .genH)) (.mul (.const D) .genF)) (.mul (.const E) (.mul .genE .genE)))
    (.mul (.const F) (.mul .genE .genH))) (.mul (.const G) (.mul .genE .genF)))
    (.mul (.const H) (.mul .genH .genH))) (.mul (.const I) (.mul .genH .genF))) (.mul (.const J) (.mul .genF .genF))

theorem sdeg_q2 (A B C D E F G H I J : K) : sdeg (q2 A B C D E F G H I J) = 2 := by
  simp [q2, sdeg]

theorem q2_c000 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 0 0 0 = A := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c100 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 1 0 0 = B := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c010 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 0 1 0 = C := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c001 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 0 0 1 = D := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c200 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 2 0 0 = E := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c110 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 1 1 0 = F := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c101 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 1 0 1 = G := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c020 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 0 2 0 = H := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c011 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 0 1 1 = I := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]

theorem q2_c002 (A B C D E F G H I J : K) : pbwCoeff (q2 A B C D E F G H I J) 0 0 2 = J := by
  simp [pbwCoeff, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW]


def x0 (x : UExpr K) : UExpr K := q2 (pbwCoeff x 0 0 0) (pbwCoeff x 1 0 0) (pbwCoeff x 0 1 0) (pbwCoeff x 0 0 1) (pbwCoeff x 2 0 0) (pbwCoeff x 1 1 0) (pbwCoeff x 1 0 1) (pbwCoeff x 0 2 0) (pbwCoeff x 0 1 1) (pbwCoeff x 0 0 2)

theorem x0_coeff (x : UExpr K) (hx : InFiltration 2 x) : ∀ i m j, pbwCoeff x i m j = pbwCoeff (x0 x) i m j := by
  intro i m j
  by_cases hd : i + m + j > 2
  · rw [hx i m j hd, pbwCoeff_deg (x0 x) i m j (by rw [x0, sdeg_q2]; exact hd)]
  · have hi : i ≤ 2 := by omega
    have hm : m ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases m <;> interval_cases j <;> simp only [x0, q2_c000, q2_c100, q2_c010, q2_c001, q2_c200, q2_c110, q2_c101, q2_c020, q2_c011, q2_c002] <;> omega

end Deg
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Transfer
variable {K : Type*} [Field K] [CharZero K]

theorem evM_eq_of_coeff (y z : UExpr K) (h : ∀ i m j, pbwCoeff y i m j = pbwCoeff z i m j) (n : Nat) :
    evM n y = evM n z := by
  obtain ⟨b1, hb1⟩ := exists_InB (toPBW y)
  obtain ⟨b2, hb2⟩ := exists_InB (toPBW z)
  rw [evM_eq_evalAt, evM_eq_evalAt, evalAt_box _ y (max b1 b2) (InB_mono (le_max_left _ _) hb1),
    evalAt_box _ z (max b1 b2) (InB_mono (le_max_right _ _) hb2)]
  congr 1; funext i m j; exact h i m j

theorem coeff_eq_of_evM (y z : UExpr K) (h : ∀ n, evM n y = evM n z) :
    ∀ i m j, pbwCoeff y i m j = pbwCoeff z i m j := by
  obtain ⟨b1, hb1⟩ := exists_InB (toPBW y)
  obtain ⟨b2, hb2⟩ := exists_InB (toPBW z)
  set B := max b1 b2
  have hy := InB_mono (le_max_left b1 b2) hb1
  have hz := InB_mono (le_max_right b1 b2) hb2
  have hs : ∀ n, boxSum (stdTrip K n) (fun i m j => pbwCoeff y i m j - pbwCoeff z i m j) B = 0 := by
    intro n
    rw [← boxSum_sub, ← evalAt_box _ y B hy, ← evalAt_box _ z B hz, ← evM_eq_evalAt, ← evM_eq_evalAt, h n,
      sub_self]
  intro i m j
  by_cases hin : i < B ∧ m < B ∧ j < B
  · exact sub_eq_zero.mp (faithful _ B hs i m j hin.1 hin.2.1 hin.2.2)
  · rw [pbwCoeff, coeff_out B _ hy i m j hin, pbwCoeff, coeff_out B _ hz i m j hin]

theorem act_coeff_eq (g : SL2 K) (x z : UExpr K) (h : ∀ n, evM n x = evM n z) :
    ∀ i m j, pbwCoeff (sl2Act g x) i m j = pbwCoeff (sl2Act g z) i m j := by
  apply coeff_eq_of_evM; intro n
  obtain ⟨P, hP, hc⟩ := evM_conj g n
  have h1 := hc x
  have h2 := hc z
  rw [h n, h2] at h1
  exact (hP.mul_left_inj).mp h1.symm

theorem evM_x0 (x : UExpr K) (hx : InFiltration 2 x) (n : Nat) : evM n x = evM n (x0 x) :=
  evM_eq_of_coeff x (x0 x) (x0_coeff x hx) n

theorem act_x0 (g : SL2 K) (x : UExpr K) (hx : InFiltration 2 x) :
    ∀ i m j, pbwCoeff (sl2Act g x) i m j = pbwCoeff (sl2Act g (x0 x)) i m j :=
  act_coeff_eq g x (x0 x) (evM_x0 x hx)

theorem act_filt (g : SL2 K) (x : UExpr K) (hx : InFiltration 2 x) : InFiltration 2 (sl2Act g x) := by
  intro i m j h
  rw [act_x0 g x hx, pbwCoeff_deg _ i m j (by rw [sdeg_act, x0, sdeg_q2]; exact h)]

theorem nil_x0 (x : UExpr K) (hx : InFiltration 2 x) : IsNilpotent x ↔ IsNilpotent (x0 x) := by
  rw [isNil_iff, isNil_iff]
  apply forall_congr'; intro n; rw [evM_x0 x hx]

end Transfer

section Inv
variable {K : Type*} [Field K] [CharZero K]

theorem evM_q2 (n : Nat) (A B C D E F G H I J : K) : evM n (q2 A B C D E F G H I J) = A • (1 : MK K n) + B • Em n + C • Hm n + D • Fm n +
    E • (Em n * Em n) + F • (Em n * Hm n) + G • (Em n * Fm n) + H • (Hm n * Hm n) + I • (Hm n * Fm n) +
    J • (Fm n * Fm n) := by
  rw [evM_eq_evalR]
  simp only [q2, evalR, Algebra.smul_def, mul_one]

theorem mat_tr_nil {n : Nat} {M : MK K n} (hM : _root_.IsNilpotent M) (k : Nat) :
    Matrix.trace (M ^ (k+1)) = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent (hM.pow_succ k)).eq_zero

theorem mat_det_nil {n : Nat} {M : MK K n} (hM : _root_.IsNilpotent M) : Matrix.det M = 0 := by
  obtain ⟨k, hk⟩ := hM
  exact (show _root_.IsNilpotent (Matrix.det M) from ⟨k, by rw [← Matrix.det_pow, hk]; simp⟩).eq_zero

theorem gens0 : (Em 0 : MK K 0) = !![0] ∧ (Hm 0 : MK K 0) = !![0] ∧ (Fm 0 : MK K 0) = !![0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [repE, repH, repF] <;> norm_num

theorem M0_eq (A B C D E F G H I J : K) : evM 0 (q2 A B C D E F G H I J) = !![A] := by
  obtain ⟨h1, h2, h3⟩ := (gens0 : _ ∧ _ ∧ (Fm 0 : MK K 0) = _)
  rw [evM_q2, h1, h2, h3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem gens1 : (Em 1 : MK K 1) = !![0, 1; 0, 0] ∧ (Hm 1 : MK K 1) = !![1, 0; 0, -1] ∧ (Fm 1 : MK K 1) = !![0, 0; 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [repE, repH, repF] <;> norm_num

theorem M1_eq (A B C D E F G H I J : K) : evM 1 (q2 A B C D E F G H I J) = !![A + C + G + H, B - F; D - I, A - C + H] := by
  obtain ⟨h1, h2, h3⟩ := (gens1 : _ ∧ _ ∧ (Fm 1 : MK K 1) = _)
  rw [evM_q2, h1, h2, h3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem gens2 : (Em 2 : MK K 2) = !![0, 2, 0; 0, 0, 2; 0, 0, 0] ∧ (Hm 2 : MK K 2) = !![2, 0, 0; 0, 0, 0; 0, 0, -2] ∧ (Fm 2 : MK K 2) = !![0, 0, 0; 1, 0, 0; 0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [repE, repH, repF] <;> norm_num

theorem M2_eq (A B C D E F G H I J : K) : evM 2 (q2 A B C D E F G H I J) = !![A + 2*C + 2*G + 4*H, 2*B, 4*E; D, A + 2*G, 2*B - 4*F; J, D - 2*I, A - 2*C + 4*H] := by
  obtain ⟨h1, h2, h3⟩ := (gens2 : _ ∧ _ ∧ (Fm 2 : MK K 2) = _)
  rw [evM_q2, h1, h2, h3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem gens3 : (Em 3 : MK K 3) = !![0, 3, 0, 0; 0, 0, 4, 0; 0, 0, 0, 3; 0, 0, 0, 0] ∧ (Hm 3 : MK K 3) = !![3, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -3] ∧ (Fm 3 : MK K 3) = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [repE, repH, repF] <;> norm_num

theorem M3_eq (A B C D E F G H I J : K) : evM 3 (q2 A B C D E F G H I J) = !![A + 3*C + 3*G + 9*H, 3*B + 3*F, 12*E, 0; D + I, A + C + 4*G + H, 4*B - 4*F, 12*E; J, D - I, A - C + 3*G + H, 3*B - 9*F; 0, J, D - 3*I, A - 3*C + 9*H] := by
  obtain ⟨h1, h2, h3⟩ := (gens3 : _ ∧ _ ∧ (Fm 3 : MK K 3) = _)
  rw [evM_q2, h1, h2, h3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem i0d (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : A = 0 := by
  have := mat_det_nil (h 0)
  rw [M0_eq] at this
  rw [← this]; simp

set_option maxHeartbeats 2000000 in
theorem i1t (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : 2*A + G + 2*H = 0 := by
  have := mat_tr_nil (h 1) 0
  rw [M1_eq] at this
  rw [← this]; simp [Matrix.trace, Fin.sum_univ_succ]; ring

set_option maxHeartbeats 2000000 in
theorem i1d (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : A^2 + A*G + 2*A*H - B*D + B*I - C^2 - C*G + D*F - F*I + G*H + H^2 = 0 := by
  have := mat_det_nil (h 1)
  rw [M1_eq] at this
  rw [← this]; simp [Matrix.det_fin_two]; ring

set_option maxHeartbeats 2000000 in
theorem i2t (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : 3*A^2 + 8*A*G + 16*A*H + 8*B*D - 8*B*I + 8*C^2 + 8*C*G - 8*D*F + 8*E*J + 16*F*I + 8*G^2 + 16*G*H + 32*H^2 = 0 := by
  have := mat_tr_nil (h 2) 1
  rw [M2_eq] at this
  rw [← this]; simp [Matrix.trace, Fin.sum_univ_succ, pow_succ, Matrix.mul_apply]; ring

set_option maxHeartbeats 2000000 in
theorem i2d (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : A^3 + 4*A^2*G + 8*A^2*H - 4*A*B*D + 4*A*B*I - 4*A*C^2 - 4*A*C*G + 4*A*D*F - 4*A*E*J - 8*A*F*I + 4*A*G^2 + 24*A*G*H + 16*A*H^2 + 4*B^2*J + 8*B*C*I - 4*B*D*G - 16*B*D*H - 8*B*F*J + 8*B*G*I + 16*B*H*I - 8*C^2*G + 8*C*D*F - 16*C*F*I - 8*C*G^2 + 4*D^2*E - 8*D*E*I + 8*D*F*G + 16*D*F*H - 8*E*G*J - 16*F*G*I - 32*F*H*I + 16*G^2*H + 32*G*H^2 = 0 := by
  have := mat_det_nil (h 2)
  rw [M2_eq] at this
  rw [← this]; simp [Matrix.det_fin_three]; ring

set_option maxHeartbeats 2000000 in
theorem i3t (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : 4*A^3 + 30*A^2*G + 60*A^2*H + 60*A*B*D - 60*A*B*I + 60*A*C^2 + 60*A*C*G - 60*A*D*F + 144*A*E*J + 204*A*F*I + 102*A*G^2 + 204*A*G*H + 492*A*H^2 + 72*B^2*J + 144*B*C*I + 174*B*D*G + 204*B*D*H - 144*B*F*J - 102*B*G*I - 204*B*H*I + 102*C^2*G + 492*C^2*H + 144*C*D*F - 288*C*F*I + 102*C*G^2 + 492*C*G*H + 72*D^2*E - 144*D*E*I - 102*D*F*G - 204*D*F*H + 360*E*G*J + 720*E*H*J + 72*E*I^2 + 72*F^2*J + 390*F*G*I + 924*F*H*I + 118*G^3 + 318*G^2*H + 750*G*H^2 + 1460*H^3 = 0 := by
  have := mat_tr_nil (h 3) 2
  rw [M3_eq] at this
  rw [← this]; simp [Matrix.trace, Fin.sum_univ_succ, pow_succ, Matrix.mul_apply]; ring

set_option maxHeartbeats 2000000 in
theorem i3d (A B C D E F G H I J : K) (h : ∀ n, _root_.IsNilpotent (evM n (q2 A B C D E F G H I J))) : A^4 + 10*A^3*G + 20*A^3*H - 10*A^2*B*D + 10*A^2*B*I - 10*A^2*C^2 - 10*A^2*C*G + 10*A^2*D*F - 24*A^2*E*J - 34*A^2*F*I + 33*A^2*G^2 + 166*A^2*G*H + 118*A^2*H^2 + 24*A*B^2*J + 48*A*B*C*I - 42*A*B*D*G - 132*A*B*D*H - 48*A*B*F*J + 66*A*B*G*I + 132*A*B*H*I - 66*A*C^2*G - 36*A*C^2*H + 48*A*C*D*F - 96*A*C*F*I - 66*A*C*G^2 - 36*A*C*G*H + 24*A*D^2*E - 48*A*D*E*I + 66*A*D*F*G + 132*A*D*F*H - 120*A*E*G*J - 240*A*E*H*J + 24*A*E*I^2 + 24*A*F^2*J - 210*A*F*G*I - 372*A*F*H*I + 36*A*G^3 + 426*A*G^2*H + 750*A*G*H^2 + 180*A*H^3 + 9*B^2*D^2 - 18*B^2*D*I + 36*B^2*G*J + 216*B^2*H*J - 27*B^2*I^2 + 18*B*C^2*D - 18*B*C^2*I + 18*B*C*D*G - 144*B*C*F*J + 126*B*C*G*I + 144*B*C*H*I - 18*B*D^2*F - 72*B*D*E*J + 36*B*D*F*I - 36*B*D*G^2 - 306*B*D*G*H - 378*B*D*H^2 + 72*B*E*I*J - 144*B*F*G*J - 432*B*F*H*J + 54*B*F*I^2 + 108*B*G^2*I + 378*B*G*H*I + 378*B*H^2*I + 9*C^4 + 18*C^3*G - 18*C^2*D*F + 72*C^2*E*J - 54*C^2*F*I - 99*C^2*G^2 - 90*C^2*G*H - 90*C^2*H^2 - 144*C*D*E*I + 126*C*D*F*G + 144*C*D*F*H + 72*C*E*G*J + 144*C*E*I^2 + 144*C*F^2*J - 342*C*F*G*I - 288*C*F*H*I - 108*C*G^3 - 90*C*G^2*H - 90*C*G*H^2 + 36*D^2*E*G + 216*D^2*E*H - 27*D^2*F^2 + 72*D*E*F*J - 144*D*E*G*I - 432*D*E*H*I + 54*D*F^2*I + 108*D*F*G^2 + 378*D*F*G*H + 378*D*F*H^2 + 144*E^2*J^2 + 216*E*F*I*J - 108*E*G^2*J - 792*E*G*H*J + 108*E*G*I^2 - 216*E*H^2*J + 216*E*H*I^2 + 108*F^2*G*J + 216*F^2*H*J + 81*F^2*I^2 - 324*F*G^2*I - 1242*F*G*H*I - 594*F*H^2*I + 324*G^3*H + 1161*G^2*H^2 + 594*G*H^3 + 81*H^4 = 0 := by
  have := mat_det_nil (h 3)
  rw [M3_eq] at this
  rw [← this, Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_succ, Matrix.det_fin_three]; simp [Fin.succAbove]; ring

end Inv
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Formulas
variable {K : Type*} [Field K] [CharZero K]

def ub (b : K) : SL2 K := ⟨1, b, 0, 1, by ring⟩
def wg : SL2 K := ⟨0, -1, 1, 0, by ring⟩

theorem ub_000 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 0 0 0 = A := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_100 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 1 0 0 = B - 2*J*b^3 - (D + 2*I)*b^2 - (2*C + 4*H)*b := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_010 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 0 1 0 = C + D*b + J*b^2 := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_001 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 0 0 1 = D + 2*J*b := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_200 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 2 0 0 = E - 2*F*b + 2*I*b^3 + J*b^4 + (4*H - G)*b^2 := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_110 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 1 1 0 = F - 3*I*b^2 - 2*J*b^3 + (G - 4*H)*b := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_101 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 1 0 1 = G - 2*I*b - 2*J*b^2 := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_020 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 0 2 0 = H + I*b + J*b^2 := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_011 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 0 1 1 = I + 2*J*b := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem ub_002 (A B C D E F G H I J : K) (b : K) : pbwCoeff (sl2Act (ub b) (q2 A B C D E F G H I J)) 0 0 2 = J := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, ub] <;> ring

theorem wg_000 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 0 0 0 = A := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_100 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 1 0 0 = -D + 2*I := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_010 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 0 1 0 = -C - G := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_001 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 0 0 1 = -B + 2*F := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_200 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 2 0 0 = J := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_110 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 1 1 0 = I := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_101 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 1 0 1 = G := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_020 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 0 2 0 = H := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_011 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 0 1 1 = F := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

theorem wg_002 (A B C D E F G H I J : K) : pbwCoeff (sl2Act wg (q2 A B C D E F G H I J)) 0 0 2 = E := by
  simp [pbwCoeff, sl2Act, q2, toPBW, mulPBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, scalePBW, coeffOfPBW, wg] <;> ring

end Formulas
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Pure
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1000000 in
theorem normA (A B C D E F G H I J : K) (h0 : A = 0) (h1t : 2*A + G + 2*H = 0) (h1d : A^2 + A*G + 2*A*H - B*D + B*I - C^2 - C*G + D*F - F*I + G*H + H^2 = 0) (h2t : 3*A^2 + 8*A*G + 16*A*H + 8*B*D - 8*B*I + 8*C^2 + 8*C*G - 8*D*F + 8*E*J + 16*F*I + 8*G^2 + 16*G*H + 32*H^2 = 0) (h2d : A^3 + 4*A^2*G + 8*A^2*H - 4*A*B*D + 4*A*B*I - 4*A*C^2 - 4*A*C*G + 4*A*D*F - 4*A*E*J - 8*A*F*I + 4*A*G^2 + 24*A*G*H + 16*A*H^2 + 4*B^2*J + 8*B*C*I - 4*B*D*G - 16*B*D*H - 8*B*F*J + 8*B*G*I + 16*B*H*I - 8*C^2*G + 8*C*D*F - 16*C*F*I - 8*C*G^2 + 4*D^2*E - 8*D*E*I + 8*D*F*G + 16*D*F*H - 8*E*G*J - 16*F*G*I - 32*F*H*I + 16*G^2*H + 32*G*H^2 = 0) (h3t : 4*A^3 + 30*A^2*G + 60*A^2*H + 60*A*B*D - 60*A*B*I + 60*A*C^2 + 60*A*C*G - 60*A*D*F + 144*A*E*J + 204*A*F*I + 102*A*G^2 + 204*A*G*H + 492*A*H^2 + 72*B^2*J + 144*B*C*I + 174*B*D*G + 204*B*D*H - 144*B*F*J - 102*B*G*I - 204*B*H*I + 102*C^2*G + 492*C^2*H + 144*C*D*F - 288*C*F*I + 102*C*G^2 + 492*C*G*H + 72*D^2*E - 144*D*E*I - 102*D*F*G - 204*D*F*H + 360*E*G*J + 720*E*H*J + 72*E*I^2 + 72*F^2*J + 390*F*G*I + 924*F*H*I + 118*G^3 + 318*G^2*H + 750*G*H^2 + 1460*H^3 = 0) (h3d : A^4 + 10*A^3*G + 20*A^3*H - 10*A^2*B*D + 10*A^2*B*I - 10*A^2*C^2 - 10*A^2*C*G + 10*A^2*D*F - 24*A^2*E*J - 34*A^2*F*I + 33*A^2*G^2 + 166*A^2*G*H + 118*A^2*H^2 + 24*A*B^2*J + 48*A*B*C*I - 42*A*B*D*G - 132*A*B*D*H - 48*A*B*F*J + 66*A*B*G*I + 132*A*B*H*I - 66*A*C^2*G - 36*A*C^2*H + 48*A*C*D*F - 96*A*C*F*I - 66*A*C*G^2 - 36*A*C*G*H + 24*A*D^2*E - 48*A*D*E*I + 66*A*D*F*G + 132*A*D*F*H - 120*A*E*G*J - 240*A*E*H*J + 24*A*E*I^2 + 24*A*F^2*J - 210*A*F*G*I - 372*A*F*H*I + 36*A*G^3 + 426*A*G^2*H + 750*A*G*H^2 + 180*A*H^3 + 9*B^2*D^2 - 18*B^2*D*I + 36*B^2*G*J + 216*B^2*H*J - 27*B^2*I^2 + 18*B*C^2*D - 18*B*C^2*I + 18*B*C*D*G - 144*B*C*F*J + 126*B*C*G*I + 144*B*C*H*I - 18*B*D^2*F - 72*B*D*E*J + 36*B*D*F*I - 36*B*D*G^2 - 306*B*D*G*H - 378*B*D*H^2 + 72*B*E*I*J - 144*B*F*G*J - 432*B*F*H*J + 54*B*F*I^2 + 108*B*G^2*I + 378*B*G*H*I + 378*B*H^2*I + 9*C^4 + 18*C^3*G - 18*C^2*D*F + 72*C^2*E*J - 54*C^2*F*I - 99*C^2*G^2 - 90*C^2*G*H - 90*C^2*H^2 - 144*C*D*E*I + 126*C*D*F*G + 144*C*D*F*H + 72*C*E*G*J + 144*C*E*I^2 + 144*C*F^2*J - 342*C*F*G*I - 288*C*F*H*I - 108*C*G^3 - 90*C*G^2*H - 90*C*G*H^2 + 36*D^2*E*G + 216*D^2*E*H - 27*D^2*F^2 + 72*D*E*F*J - 144*D*E*G*I - 432*D*E*H*I + 54*D*F^2*I + 108*D*F*G^2 + 378*D*F*G*H + 378*D*F*H^2 + 144*E^2*J^2 + 216*E*F*I*J - 108*E*G^2*J - 792*E*G*H*J + 108*E*G*I^2 - 216*E*H^2*J + 216*E*H*I^2 + 108*F^2*G*J + 216*F^2*H*J + 81*F^2*I^2 - 324*F*G^2*I - 1242*F*G*H*I - 594*F*H^2*I + 324*G^3*H + 1161*G^2*H^2 + 594*G*H^3 + 81*H^4 = 0) (hC : C = H) (hDI : D ≠ I) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ E = 0 ∧ F = 0 ∧ G = 0 ∧ H = 0 := by
  have hG : G = -2*H := by rw [h0] at h1t; linear_combination h1t
  rw [h0, hG, hC] at h1d h2t h3t h3d
  have hDI' : D - I ≠ 0 := sub_ne_zero.mpr hDI
  have hB : B = F := by
    have : (B - F) * (D - I) = 0 := by linear_combination -h1d
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hDI')
  rw [hB] at h2t h3t h3d
  have hE : E = 0 := by
    have : E * (D - I)^2 = 0 := by linear_combination (1/72) * h3t
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hDI')
  rw [hE] at h2t h3d
  have hF : F = 0 := by
    have : F^2 * (D - I)^2 = 0 := by linear_combination (-1/36) * h3d + ((F*I + 3*H^2)/2) * h2t
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hDI'))
  rw [hF] at h2t
  have hH : H = 0 := by
    have : H^2 = 0 := by linear_combination (1/24) * h2t
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨h0, by rw [hB, hF], by rw [hC, hH], hE, hF, by rw [hG, hH]; ring, hH⟩

set_option maxHeartbeats 4000000 in
theorem normB (A B C D E F G H I J : K) (h0 : A = 0) (h1t : 2*A + G + 2*H = 0) (h1d : A^2 + A*G + 2*A*H - B*D + B*I - C^2 - C*G + D*F - F*I + G*H + H^2 = 0) (h2t : 3*A^2 + 8*A*G + 16*A*H + 8*B*D - 8*B*I + 8*C^2 + 8*C*G - 8*D*F + 8*E*J + 16*F*I + 8*G^2 + 16*G*H + 32*H^2 = 0) (h2d : A^3 + 4*A^2*G + 8*A^2*H - 4*A*B*D + 4*A*B*I - 4*A*C^2 - 4*A*C*G + 4*A*D*F - 4*A*E*J - 8*A*F*I + 4*A*G^2 + 24*A*G*H + 16*A*H^2 + 4*B^2*J + 8*B*C*I - 4*B*D*G - 16*B*D*H - 8*B*F*J + 8*B*G*I + 16*B*H*I - 8*C^2*G + 8*C*D*F - 16*C*F*I - 8*C*G^2 + 4*D^2*E - 8*D*E*I + 8*D*F*G + 16*D*F*H - 8*E*G*J - 16*F*G*I - 32*F*H*I + 16*G^2*H + 32*G*H^2 = 0) (h3t : 4*A^3 + 30*A^2*G + 60*A^2*H + 60*A*B*D - 60*A*B*I + 60*A*C^2 + 60*A*C*G - 60*A*D*F + 144*A*E*J + 204*A*F*I + 102*A*G^2 + 204*A*G*H + 492*A*H^2 + 72*B^2*J + 144*B*C*I + 174*B*D*G + 204*B*D*H - 144*B*F*J - 102*B*G*I - 204*B*H*I + 102*C^2*G + 492*C^2*H + 144*C*D*F - 288*C*F*I + 102*C*G^2 + 492*C*G*H + 72*D^2*E - 144*D*E*I - 102*D*F*G - 204*D*F*H + 360*E*G*J + 720*E*H*J + 72*E*I^2 + 72*F^2*J + 390*F*G*I + 924*F*H*I + 118*G^3 + 318*G^2*H + 750*G*H^2 + 1460*H^3 = 0) (h3d : A^4 + 10*A^3*G + 20*A^3*H - 10*A^2*B*D + 10*A^2*B*I - 10*A^2*C^2 - 10*A^2*C*G + 10*A^2*D*F - 24*A^2*E*J - 34*A^2*F*I + 33*A^2*G^2 + 166*A^2*G*H + 118*A^2*H^2 + 24*A*B^2*J + 48*A*B*C*I - 42*A*B*D*G - 132*A*B*D*H - 48*A*B*F*J + 66*A*B*G*I + 132*A*B*H*I - 66*A*C^2*G - 36*A*C^2*H + 48*A*C*D*F - 96*A*C*F*I - 66*A*C*G^2 - 36*A*C*G*H + 24*A*D^2*E - 48*A*D*E*I + 66*A*D*F*G + 132*A*D*F*H - 120*A*E*G*J - 240*A*E*H*J + 24*A*E*I^2 + 24*A*F^2*J - 210*A*F*G*I - 372*A*F*H*I + 36*A*G^3 + 426*A*G^2*H + 750*A*G*H^2 + 180*A*H^3 + 9*B^2*D^2 - 18*B^2*D*I + 36*B^2*G*J + 216*B^2*H*J - 27*B^2*I^2 + 18*B*C^2*D - 18*B*C^2*I + 18*B*C*D*G - 144*B*C*F*J + 126*B*C*G*I + 144*B*C*H*I - 18*B*D^2*F - 72*B*D*E*J + 36*B*D*F*I - 36*B*D*G^2 - 306*B*D*G*H - 378*B*D*H^2 + 72*B*E*I*J - 144*B*F*G*J - 432*B*F*H*J + 54*B*F*I^2 + 108*B*G^2*I + 378*B*G*H*I + 378*B*H^2*I + 9*C^4 + 18*C^3*G - 18*C^2*D*F + 72*C^2*E*J - 54*C^2*F*I - 99*C^2*G^2 - 90*C^2*G*H - 90*C^2*H^2 - 144*C*D*E*I + 126*C*D*F*G + 144*C*D*F*H + 72*C*E*G*J + 144*C*E*I^2 + 144*C*F^2*J - 342*C*F*G*I - 288*C*F*H*I - 108*C*G^3 - 90*C*G^2*H - 90*C*G*H^2 + 36*D^2*E*G + 216*D^2*E*H - 27*D^2*F^2 + 72*D*E*F*J - 144*D*E*G*I - 432*D*E*H*I + 54*D*F^2*I + 108*D*F*G^2 + 378*D*F*G*H + 378*D*F*H^2 + 144*E^2*J^2 + 216*E*F*I*J - 108*E*G^2*J - 792*E*G*H*J + 108*E*G*I^2 - 216*E*H^2*J + 216*E*H*I^2 + 108*F^2*G*J + 216*F^2*H*J + 81*F^2*I^2 - 324*F*G^2*I - 1242*F*G*H*I - 594*F*H^2*I + 324*G^3*H + 1161*G^2*H^2 + 594*G*H^3 + 81*H^4 = 0) (hDI : D = I) (hBF : B = F) :
    (∃ b : K, A = 0 ∧ B - 2*J*b^3 - (D + 2*I)*b^2 - (2*C + 4*H)*b = 0 ∧ C + D*b + J*b^2 = 0 ∧
      E - 2*F*b + 2*I*b^3 + J*b^4 + (4*H - G)*b^2 = 0 ∧ F - 3*I*b^2 - 2*J*b^3 + (G - 4*H)*b = 0 ∧
      G - 2*I*b - 2*J*b^2 = 0 ∧ H + I*b + J*b^2 = 0) ∨
    (A = 0 ∧ -D + 2*I = 0 ∧ -C - G = 0 ∧ J = 0 ∧ I = 0 ∧ G = 0 ∧ H = 0) := by
  have hG : G = -2*H := by rw [h0] at h1t; linear_combination h1t
  rw [h0, hG, hDI, hBF] at h1d h2t h2d
  have hCH : C = H := by
    have : (C - H)^2 = 0 := by linear_combination -h1d
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  rw [hCH] at h2t h2d
  have hI2 : E*J + F*I + 3*H^2 = 0 := by linear_combination h2t/8
  have hI3 : 4*H^3 - 4*H*E*J + 2*H*F*I + E*I^2 + F^2*J = 0 := by linear_combination (-1/4) * h2d
  rw [h0, hG, hDI, hBF, hCH]
  -- reduce to R2 R3 R4
  have key : ∀ b : K, J*b^2 + I*b + H = 0 → 2*J*b^3 + 3*I*b^2 + 6*H*b - F = 0 →
      J*b^4 + 2*I*b^3 + 6*H*b^2 - 2*F*b + E = 0 →
      (∃ b : K, (0:K) = 0 ∧ F - 2*J*b^3 - (I + 2*I)*b^2 - (2*H + 4*H)*b = 0 ∧ H + I*b + J*b^2 = 0 ∧
      E - 2*F*b + 2*I*b^3 + J*b^4 + (4*H - -2*H)*b^2 = 0 ∧ F - 3*I*b^2 - 2*J*b^3 + (-2*H - 4*H)*b = 0 ∧
      -2*H - 2*I*b - 2*J*b^2 = 0 ∧ H + I*b + J*b^2 = 0) := by
    intro b r2 r3 r4
    exact ⟨b, rfl, by linear_combination -r3, by linear_combination r2, by linear_combination r4,
      by linear_combination -r3, by linear_combination -2*r2, by linear_combination r2⟩
  by_cases hJ : J = 0
  · by_cases hI : I = 0
    · right
      have hH : H = 0 := by
        have : H^2 = 0 := by rw [hJ, hI] at hI2; linear_combination hI2/3
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨rfl, by rw [hI]; ring, by rw [hH]; ring, hJ, hI, by rw [hH]; ring, hH⟩
    · left
      apply key (-H/I)
      · rw [hJ]; field_simp; ring
      · have : (2*J*(-H/I)^3 + 3*I*(-H/I)^2 + 6*H*(-H/I) - F) * I = -(E*J + F*I + 3*H^2) := by
          rw [hJ]; field_simp; ring
        rw [hI2, neg_zero] at this
        exact (mul_eq_zero.mp this).resolve_right hI
      · have : (J*(-H/I)^4 + 2*I*(-H/I)^3 + 6*H*(-H/I)^2 - 2*F*(-H/I) + E) * I^2 =
            4*H^3 - 4*H*E*J + 2*H*F*I + E*I^2 + F^2*J := by
          rw [hJ]; field_simp; ring
        rw [hI3] at this
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hI)
  · left
    by_cases hD : 4*H*J - I^2 = 0
    · have hq : 4*F*J^2 + I^3 = 0 := by
        have : (4*F*J^2 + I^3)^2 = 0 := by
          linear_combination (-16*J^2*(4*H*J - I^2)/3) * hI2 + (16*J^3) * hI3 +
            ((64*E*J^3 - 8*F*I*J^2 - 12*H*I^2*J - 3*I^4)/3) * hD
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      apply key (-I/(2*J))
      · have : (J*(-I/(2*J))^2 + I*(-I/(2*J)) + H) * (4*J) = 4*H*J - I^2 := by field_simp; ring
        rw [hD] at this
        exact (mul_eq_zero.mp this).resolve_right (by simpa using hJ)
      · have : (2*J*(-I/(2*J))^3 + 3*I*(-I/(2*J))^2 + 6*H*(-I/(2*J)) - F) * (2*J^2) =
            -((4*F*J^2 + I^3)/2 + (3/2)*I*(4*H*J - I^2)) := by field_simp; ring
        rw [hq, hD] at this
        have h2 : (2*J^2) ≠ 0 := by simpa using hJ
        exact (mul_eq_zero.mp (by rw [this]; ring)).resolve_right h2
      · have : (J*(-I/(2*J))^4 + 2*I*(-I/(2*J))^3 + 6*H*(-I/(2*J))^2 - 2*F*(-I/(2*J)) + E) * (16*J^3) =
            16*J^2*(E*J + F*I + 3*H^2) - 3*(4*H*J - I^2)^2 := by field_simp; ring
        rw [hI2, hD] at this
        have h2 : (16*J^3) ≠ 0 := by simpa using hJ
        exact (mul_eq_zero.mp (by rw [this]; ring)).resolve_right h2
    · obtain ⟨b, hb⟩ : ∃ b : K, b = (I*H + F*J)/(4*H*J - I^2) := ⟨_, rfl⟩
      have hbD : b * (4*H*J - I^2) = I*H + F*J := by rw [hb, div_mul_cancel₀ _ hD]
      apply key b
      · have : (J*b^2 + I*b + H) * (4*H*J - I^2)^2 = J*(4*H*J - I^2)*(E*J + F*I + 3*H^2) + J^2*(4*H^3 - 4*H*E*J + 2*H*F*I + E*I^2 + F^2*J) := by
          have e : (J*b^2 + I*b + H) * (4*H*J - I^2)^2 = J*(b*(4*H*J - I^2))^2 + I*(b*(4*H*J - I^2))*(4*H*J - I^2) + H*(4*H*J - I^2)^2 := by ring
          rw [e, hbD]; ring
        rw [hI2, hI3] at this
        exact (mul_eq_zero.mp (by rw [this]; ring)).resolve_right (pow_ne_zero 2 hD)
      · have : (2*J*b^3 + 3*I*b^2 + 6*H*b - F) * (4*H*J - I^2)^3 = (4*H*J - I^2)*(2*F*J^2 + 6*H*I*J - I^3)*(E*J + F*I + 3*H^2) + J*(2*F*J^2 + 6*H*I*J - I^3)*(4*H^3 - 4*H*E*J + 2*H*F*I + E*I^2 + F^2*J) := by
          have e : (2*J*b^3 + 3*I*b^2 + 6*H*b - F) * (4*H*J - I^2)^3 = 2*J*(b*(4*H*J - I^2))^3 + 3*I*(b*(4*H*J - I^2))^2*(4*H*J - I^2) + 6*H*(b*(4*H*J - I^2))*(4*H*J - I^2)^2 - F*(4*H*J - I^2)^3 := by ring
          rw [e, hbD]; ring
        rw [hI2, hI3] at this
        exact (mul_eq_zero.mp (by rw [this]; ring)).resolve_right (pow_ne_zero 3 hD)
      · have : (J*b^4 + 2*I*b^3 + 6*H*b^2 - 2*F*b + E) * (4*H*J - I^2)^4 = J*(64*E*H^2*J^3 - 76*E*H*I^2*J^2 + 15*E*I^4*J - 12*F^2*H*J^3 + 14*F^2*I^2*J^2 - 8*F*H^2*I*J^2 + 20*F*H*I^3*J + F*I^5 + 32*H^3*I^2*J + 3*H^2*I^4)*(E*J + F*I + 3*H^2) + (16*E*H*J^4 - 15*E*I^2*J^3 + F^2*J^4 + 22*F*H*I*J^3 - 16*F*I^3*J^2 - 12*H*I^4*J + I^6)*(4*H^3 - 4*H*E*J + 2*H*F*I + E*I^2 + F^2*J) := by
          have e : (J*b^4 + 2*I*b^3 + 6*H*b^2 - 2*F*b + E) * (4*H*J - I^2)^4 = J*(b*(4*H*J - I^2))^4 + 2*I*(b*(4*H*J - I^2))^3*(4*H*J - I^2) + 6*H*(b*(4*H*J - I^2))^2*(4*H*J - I^2)^2 - 2*F*(b*(4*H*J - I^2))*(4*H*J - I^2)^3 + E*(4*H*J - I^2)^4 := by ring
          rw [e, hbD]; ring
        rw [hI2, hI3] at this
        exact (mul_eq_zero.mp (by rw [this]; ring)).resolve_right (pow_ne_zero 4 hD)

end Pure
end OMA.S_mo_347448

namespace OMA.S_mo_347448
open Finset

section Part2
variable {K : Type*} [Field K] [CharZero K]

theorem negw_of (y : UExpr K) (hy : InFiltration 2 y) (h000 : pbwCoeff y 0 0 0 = 0)
    (h100 : pbwCoeff y 1 0 0 = 0) (h010 : pbwCoeff y 0 1 0 = 0) (h200 : pbwCoeff y 2 0 0 = 0)
    (h110 : pbwCoeff y 1 1 0 = 0) (h101 : pbwCoeff y 1 0 1 = 0) (h020 : pbwCoeff y 0 2 0 = 0) :
    InNegWeightSubspace y := by
  intro i m j hji
  by_cases hd : i + m + j > 2
  · exact hy i m j hd
  · have hi : i ≤ 2 := by omega
    have hm : m ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases m <;> interval_cases j <;> first | omega | assumption

theorem act_comp (g1 g2 : SL2 K) (x : UExpr K) : ∃ g3 : SL2 K,
    ∀ i m j, pbwCoeff (sl2Act g1 (sl2Act g2 x)) i m j = pbwCoeff (sl2Act g3 x) i m j := by
  refine ⟨⟨g1.a*g2.a+g1.b*g2.c, g1.a*g2.b+g1.b*g2.d, g1.c*g2.a+g1.d*g2.c, g1.c*g2.b+g1.d*g2.d,
    by linear_combination (g1.a*g1.d - g1.b*g1.c) * g2.det_eq + g1.det_eq⟩, ?_⟩
  apply coeff_eq_of_evM; intro n
  rw [evM_eq_evalR, evM_eq_evalR]
  simp only [evalR_act]
  obtain ⟨h1, h2, h3⟩ := L_comp (K := K) (R := MK K n) g2.a g2.b g2.c g2.d g1.a g1.b g1.c g1.d (Em n) (Hm n) (Fm n)
  rw [h1, h2, h3]

theorem unst_of_coeff (y z : UExpr K) (h : ∀ i m j, pbwCoeff y i m j = pbwCoeff z i m j)
    (hz : InNegWeightSubspace z) : InNegWeightSubspace y := by
  intro i m j hji; rw [h]; exact hz i m j hji

set_option maxHeartbeats 1000000 in
theorem caseA_core (y : UExpr K) (hy : InFiltration 2 y) (hn : IsNilpotent y)
    (hC : pbwCoeff y 0 1 0 = pbwCoeff y 0 2 0) (hDI : pbwCoeff y 0 0 1 ≠ pbwCoeff y 0 1 1) :
    InNegWeightSubspace y := by
  have h := (nil_x0 y hy).mp hn
  rw [isNil_iff] at h
  unfold x0 at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := normA _ _ _ _ _ _ _ _ _ _ (i0d _ _ _ _ _ _ _ _ _ _ h)
    (i1t _ _ _ _ _ _ _ _ _ _ h) (i1d _ _ _ _ _ _ _ _ _ _ h) (i2t _ _ _ _ _ _ _ _ _ _ h)
    (i2d _ _ _ _ _ _ _ _ _ _ h) (i3t _ _ _ _ _ _ _ _ _ _ h) (i3d _ _ _ _ _ _ _ _ _ _ h) hC hDI
  exact negw_of y hy h0 h1 h2 h3 h4 h5 h6

theorem caseA (y : UExpr K) (hy : InFiltration 2 y) (hn : IsNilpotent y)
    (hDI : pbwCoeff y 0 0 1 ≠ pbwCoeff y 0 1 1) : IsUnstable y := by
  have hDI' : pbwCoeff y 0 0 1 - pbwCoeff y 0 1 1 ≠ 0 := sub_ne_zero.mpr hDI
  refine ⟨ub ((pbwCoeff y 0 2 0 - pbwCoeff y 0 1 0) / (pbwCoeff y 0 0 1 - pbwCoeff y 0 1 1)),
    caseA_core _ (act_filt _ y hy) ((nil_act_iff _ y).mp hn) ?_ ?_⟩
  · rw [act_x0 _ y hy, act_x0 _ y hy]; unfold x0; rw [ub_010, ub_020]
    field_simp; ring
  · rw [act_x0 _ y hy, act_x0 _ y hy]; unfold x0; rw [ub_001, ub_011]
    intro h; apply hDI; linear_combination h

theorem caseB (y : UExpr K) (hy : InFiltration 2 y) (hn : IsNilpotent y)
    (hBF : pbwCoeff y 1 0 0 ≠ pbwCoeff y 1 1 0) : IsUnstable y := by
  obtain ⟨g', hg'⟩ := caseA (sl2Act wg y) (act_filt _ y hy) ((nil_act_iff _ y).mp hn) (by
    rw [act_x0 _ y hy, act_x0 _ y hy]; unfold x0; rw [wg_001, wg_011]
    intro h; apply hBF; linear_combination -h)
  obtain ⟨g3, hg3⟩ := act_comp g' wg y
  exact ⟨g3, unst_of_coeff _ _ (fun i m j => (hg3 i m j).symm) hg'⟩

set_option maxHeartbeats 1000000 in
theorem caseC (y : UExpr K) (hy : InFiltration 2 y) (hn : IsNilpotent y)
    (hDI : pbwCoeff y 0 0 1 = pbwCoeff y 0 1 1) (hBF : pbwCoeff y 1 0 0 = pbwCoeff y 1 1 0) :
    IsUnstable y := by
  have h := (nil_x0 y hy).mp hn
  rw [isNil_iff] at h
  unfold x0 at h
  rcases normB _ _ _ _ _ _ _ _ _ _ (i0d _ _ _ _ _ _ _ _ _ _ h)
    (i1t _ _ _ _ _ _ _ _ _ _ h) (i1d _ _ _ _ _ _ _ _ _ _ h) (i2t _ _ _ _ _ _ _ _ _ _ h)
    (i2d _ _ _ _ _ _ _ _ _ _ h) (i3t _ _ _ _ _ _ _ _ _ _ h) (i3d _ _ _ _ _ _ _ _ _ _ h) hDI hBF with
    ⟨b, h0, h1, h2, h3, h4, h5, h6⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨ub b, negw_of _ (act_filt _ y hy) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> rw [act_x0 _ y hy] <;> unfold x0
    · rw [ub_000]; exact h0
    · rw [ub_100]; exact h1
    · rw [ub_010]; exact h2
    · rw [ub_200]; exact h3
    · rw [ub_110]; exact h4
    · rw [ub_101]; exact h5
    · rw [ub_020]; exact h6
  · refine ⟨wg, negw_of _ (act_filt _ y hy) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> rw [act_x0 _ y hy] <;> unfold x0
    · rw [wg_000]; exact h0
    · rw [wg_100]; exact h1
    · rw [wg_010]; exact h2
    · rw [wg_200]; exact h3
    · rw [wg_110]; exact h4
    · rw [wg_101]; exact h5
    · rw [wg_020]; exact h6

theorem part2_fwd (y : UExpr K) (hy : InFiltration 2 y) (hn : IsNilpotent y) : IsUnstable y := by
  by_cases hDI : pbwCoeff y 0 0 1 = pbwCoeff y 0 1 1
  · by_cases hBF : pbwCoeff y 1 0 0 = pbwCoeff y 1 1 0
    · exact caseC y hy hn hDI hBF
    · exact caseB y hy hn hBF
  · exact caseA y hy hn hDI

end Part2
end OMA.S_mo_347448

theorem OMA.solution : type_of% @OMA.S_mo_347448.main := by
  intro K _ _
  exact ⟨fun x hx => OMA.S_mo_347448.part1 x hx,
    fun x hx => ⟨OMA.S_mo_347448.part2_fwd x hx, OMA.S_mo_347448.part1 x⟩,
    OMA.S_mo_347448.u3_filt, OMA.S_mo_347448.u3_nil, OMA.S_mo_347448.u3_not_unstable⟩
