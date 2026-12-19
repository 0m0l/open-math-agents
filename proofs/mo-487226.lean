import OMAStatements.S_mo_487226

/-!
# Explicit Chain Map for Coproduct in Cyclic Homology (MO-487226)

Constructs the Hood-Jones / Bauval explicit quasi-isomorphism `Φ : Tot(B(A ⊗ A')) → Tot(B(A) ⊗ B(A'))`
extending the Alexander-Whitney map via the Homological Perturbation Lemma applied to the
Eilenberg-Zilber strong deformation retract `(EZ, AW, SHI)` on normalized Hochschild chains.
-/

open scoped TensorProduct
open OMA.S_mo_487226
open PiTensorProduct (tprod)
open TensorProduct (map_tmul tmul_smul add_tmul tmul_add)
open Finset (mem_univ mem_filter sum_congr)
open Nat (mod_eq_of_lt add_sub_cancel add_mod_right)
namespace OMA.P_mo_487226
universe u
section HPL
variable {k : Type u} [CommRing k]
lemma z150 {obj : ℕ → Type u} [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {n : ℕ} (x : obj n) : gradedCast k (obj := obj) (rfl : n = n) x = x := rfl
lemma z140 {obj : ℕ → Type u} [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : obj a) :
    gradedCast k (obj := obj) h2 (gradedCast k (obj := obj) h1 x) = gradedCast k (obj := obj) (h1.trans h2) x := by
  subst h1; subst h2; rfl
lemma z121 {obj1 obj2 : ℕ → Type u}
    [∀ n, AddCommGroup (obj1 n)] [∀ n, Module k (obj1 n)]
    [∀ n, AddCommGroup (obj2 n)] [∀ n, Module k (obj2 n)]
    (f : ∀ n, obj1 n →ₗ[k] obj2 n) {a b : ℕ} (h : a = b) (x : obj1 a) :
    f b (gradedCast k (obj := obj1) h x) = gradedCast k (obj := obj2) h (f a x) := by
  subst h; rfl
lemma z73 {obj1 obj2 : ℕ → Type u}
    [∀ n, AddCommGroup (obj1 n)] [∀ n, Module k (obj1 n)]
    [∀ n, AddCommGroup (obj2 n)] [∀ n, Module k (obj2 n)]
    (f : ∀ n, obj1 (n + 1) →ₗ[k] obj2 n) {a b : ℕ} (h : a = b) (x : obj1 (a + 1)) :
    f b (gradedCast k (obj := obj1) (congrArg (· + 1) h) x) = gradedCast k (obj := obj2) h (f a x) := by
  subst h; rfl
lemma z83 {obj1 obj2 : ℕ → Type u}
    [∀ n, AddCommGroup (obj1 n)] [∀ n, Module k (obj1 n)]
    [∀ n, AddCommGroup (obj2 n)] [∀ n, Module k (obj2 n)]
    (f : ∀ n, obj1 n →ₗ[k] obj2 (n + 1)) {a b : ℕ} (h : a = b) (x : obj1 a) :
    f b (gradedCast k (obj := obj1) h x) = gradedCast k (obj := obj2) (congrArg (· + 1) h) (f a x) := by
  subst h; rfl
structure z171 (L R : PreMixedComplex k) where
  i : ∀ n, L.obj n →ₗ[k] R.obj n
  p : ∀ n, R.obj n →ₗ[k] L.obj n
  h : ∀ n, R.obj n →ₗ[k] R.obj (n + 1)
  b_sq_R : ∀ n, (R.b n).comp (R.b (n + 1)) = 0
  B_sq_R : ∀ n, (R.B (n + 1)).comp (R.B n) = 0
  bB_zero_R : (R.b 0).comp (R.B 0) = 0
  bB_anti_R : ∀ n, (R.b (n + 1)).comp (R.B (n + 1)) + (R.B n).comp (R.b n) = 0
  i_chain : ∀ n, (R.b n).comp (i (n + 1)) = (i n).comp (L.b n)
  p_chain : ∀ n, (L.b n).comp (p (n + 1)) = (p n).comp (R.b n)
  p_i : ∀ n, (p n).comp (i n) = LinearMap.id
  homotopy_zero : LinearMap.id - (i 0).comp (p 0) = (R.b 0).comp (h 0)
  homotopy_succ : ∀ n, LinearMap.id - (i (n + 1)).comp (p (n + 1)) = (R.b (n + 1)).comp (h (n + 1)) + (h n).comp (R.b n)
  p_h : ∀ n, (p (n + 1)).comp (h n) = 0
  h_i : ∀ n, (h n).comp (i n) = 0
  h_h : ∀ n, (h (n + 1)).comp (h n) = 0
  p_B_i : ∀ n, (p (n + 1)).comp ((R.B n).comp (i n)) = L.B n
  B_h_B_i : ∀ n, (R.B (n + 2)).comp ((h (n + 1)).comp ((R.B n).comp (i n))) = 0
namespace z171
variable {L R : PreMixedComplex k} (S : z171 L R)
def BhStep (d : ℕ) : R.obj d →ₗ[k] R.obj (d + 2) :=
  (R.B (d + 1)).comp (S.h d)
def BhPow (S : z171 L R) : ∀ (j d : ℕ), R.obj d →ₗ[k] R.obj (d + 2 * j)
  | 0, _ => LinearMap.id
  | j + 1, d =>
    (gradedCast k (obj := R.obj) (by omega : d + 2 * j + 2 = d + 2 * (j + 1))).comp ((S.BhStep (d + 2 * j)).comp (S.BhPow j d))
lemma BhPow_succ_left (j d : ℕ) (x : R.obj d) :
    S.BhPow (j + 1) d x = gradedCast k (obj := R.obj) (by omega : d + 2 + 2 * j = d + 2 * (j + 1)) (S.BhPow j (d + 2) (S.BhStep d x)) := by
  induction j with
  | zero =>
    simp only [BhPow, LinearMap.comp_apply, LinearMap.id_apply]
    rfl
  | succ m ih =>
    conv_lhs => rw [BhPow]; simp only [LinearMap.comp_apply]
    rw [ih]
    have hstep : ∀ {a b : ℕ} (hab : a = b) (y : R.obj a), S.BhStep b (gradedCast k (obj := R.obj) hab y) = gradedCast k (obj := R.obj) (by omega : a + 2 = b + 2) (S.BhStep a y) := by
      intro a b hab y; subst hab; rfl
    rw [hstep, z140]
    conv_rhs => rw [BhPow]; simp only [LinearMap.comp_apply]
    rw [z140]
lemma B_comp_BhPow (j d : ℕ) (hj : 0 < j) (x : R.obj d) :
    R.B (d + 2 * j) (S.BhPow j d x) = 0 := by
  cases j with
  | zero => omega
  | succ m =>
    simp only [BhPow, BhStep, LinearMap.comp_apply]
    rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B (by omega : d + 2 * m + 2 = d + 2 * (m + 1))]
    have h0 : R.B (d + 2 * m + 2) (R.B (d + 2 * m + 1) (S.h (d + 2 * m) (S.BhPow m d x))) = 0 := by
      have := LinearMap.congr_fun (S.B_sq_R (d + 2 * m + 1)) (S.h (d + 2 * m) (S.BhPow m d x))
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
    rw [h0, map_zero]
lemma BhStep_comp_B_i (d : ℕ) (y : L.obj d) :
    S.BhStep (d + 1) (R.B d (S.i d y)) = 0 := by
  have := LinearMap.congr_fun (S.B_h_B_i d) y
  simpa only [BhStep, LinearMap.comp_apply, LinearMap.zero_apply] using this
lemma b_comp_BhStep_zero (x : R.obj 0) :
    R.b 1 (S.BhStep 0 x) = - R.B 0 x + R.B 0 (S.i 0 (S.p 0 x)) := by
  simp only [BhStep, LinearMap.comp_apply]
  have hanti := LinearMap.congr_fun (S.bB_anti_R 0) (S.h 0 x)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
  have h1 : R.b 1 (R.B 1 (S.h 0 x)) = - R.B 0 (R.b 0 (S.h 0 x)) := eq_neg_of_add_eq_zero_left hanti
  rw [h1]
  have hhom := LinearMap.congr_fun S.homotopy_zero x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at hhom
  rw [← hhom, map_sub, neg_sub]
  abel
lemma b_comp_BhStep_succ (d : ℕ) (x : R.obj (d + 1)) :
    R.b (d + 2) (S.BhStep (d + 1) x) =
      - R.B (d + 1) x + R.B (d + 1) (S.i (d + 1) (S.p (d + 1) x)) + S.BhStep d (R.b d x) := by
  simp only [BhStep, LinearMap.comp_apply]
  have hanti := LinearMap.congr_fun (S.bB_anti_R (d + 1)) (S.h (d + 1) x)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
  have h1 : R.b (d + 2) (R.B (d + 2) (S.h (d + 1) x)) =
      - R.B (d + 1) (R.b (d + 1) (S.h (d + 1) x)) := eq_neg_of_add_eq_zero_left hanti
  rw [h1]
  have hhom := LinearMap.congr_fun (S.homotopy_succ d) x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply] at hhom
  have hbh : R.b (d + 1) (S.h (d + 1) x) =
      x - S.i (d + 1) (S.p (d + 1) x) - S.h d (R.b d x) := eq_sub_of_add_eq hhom.symm
  rw [hbh, map_sub, map_sub]
  abel
lemma z168 {a b : ℕ} (hab : a = b) (y : R.obj (b + 1)) :
    R.b b y = gradedCast k (obj := R.obj) hab (R.b a (gradedCast k (obj := R.obj) (congrArg (· + 1) hab.symm) y)) := by
  subst hab; rfl
lemma b_comp_BhPow_zero (j : ℕ) (x : R.obj 0) :
    R.b (2 * j + 1) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (j + 1) = 2 * j + 2) (S.BhPow (j + 1) 0 x)) =
      - gradedCast k (obj := R.obj) (by omega : 1 + 2 * j = 2 * j + 1) (S.BhPow j 1 (R.B 0 x)) + gradedCast k (obj := R.obj) (by omega : 0 + 2 * j + 1 = 2 * j + 1) (R.B (0 + 2 * j) (S.i (0 + 2 * j) (S.p (0 + 2 * j) (S.BhPow j 0 x)))) := by
  induction j with
  | zero =>
    simp only [BhPow, LinearMap.comp_apply, LinearMap.id_apply, z150, Nat.mul_zero]
    exact S.b_comp_BhStep_zero x
  | succ m ih =>
    have hcast : gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1 + 1) = 2 * (m + 1) + 2) (S.BhPow (m + 1 + 1) 0 x) =
        S.BhStep (2 * m + 2) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x)) := by
      simp only [BhPow, LinearMap.comp_apply]
      have hstep : ∀ {a b : ℕ} (hab : a = b) (y : R.obj a), gradedCast k (obj := R.obj) (by omega : a + 2 = b + 2) (S.BhStep a y) =
            S.BhStep b (gradedCast k (obj := R.obj) hab y) := by
        intro a b hab y; subst hab; rfl
      rw [z140, hstep (by omega : 0 + 2 * (m + 1) = 2 * m + 2)]
    rw [hcast, z168 (R := R) (by omega : (2 * m + 1) + 2 = 2 * (m + 1) + 1)]
    have hcast_rfl : gradedCast k (obj := R.obj) (congrArg (· + 1) (by omega : (2 * m + 1) + 2 = 2 * (m + 1) + 1).symm) (S.BhStep (2 * m + 2) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x))) =
        S.BhStep (2 * m + 2) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x)) := rfl
    rw [hcast_rfl, S.b_comp_BhStep_succ (2 * m + 1), ih, map_add, map_add, map_neg]
    have hB0 : R.B (2 * m + 2) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x)) = 0 := by
      rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B (by omega : 0 + 2 * (m + 1) = 2 * m + 2)]
      rw [S.B_comp_BhPow (m + 1) 0 (Nat.succ_pos m), map_zero]
    rw [hB0, map_zero, neg_zero, zero_add]
    have hBi0 : gradedCast k (obj := R.obj) (by omega : (2 * m + 1) + 2 = 2 * (m + 1) + 1) (S.BhStep (2 * m + 1) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * m + 1 = 2 * m + 1) (R.B (0 + 2 * m) (S.i (0 + 2 * m) (S.p (0 + 2 * m) (S.BhPow m 0 x)))))) = 0 := by
      have hstep : ∀ {a b : ℕ} (hab : a = b) (y : R.obj a), S.BhStep b (gradedCast k (obj := R.obj) hab y) = gradedCast k (obj := R.obj) (by omega : a + 2 = b + 2) (S.BhStep a y) := by
        intro a b hab y; subst hab; rfl
      rw [hstep, S.BhStep_comp_B_i, map_zero, map_zero]
    simp only [map_add, map_neg]
    rw [hBi0, add_zero]
    have hterm1 : gradedCast k (obj := R.obj) (by omega : (2 * m + 1) + 2 = 2 * (m + 1) + 1) (R.B (2 * m + 1 + 1) (S.i (2 * m + 1 + 1) (S.p (2 * m + 1 + 1) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x))))) = gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) + 1 = 2 * (m + 1) + 1) (R.B (0 + 2 * (m + 1)) (S.i (0 + 2 * (m + 1)) (S.p (0 + 2 * (m + 1)) (S.BhPow (m + 1) 0 x)))) := by
      rw [z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z140]
    have hterm2 : gradedCast k (obj := R.obj) (by omega : (2 * m + 1) + 2 = 2 * (m + 1) + 1) (S.BhStep (2 * m + 1) (gradedCast k (obj := R.obj) (by omega : 1 + 2 * m = 2 * m + 1) (S.BhPow m 1 (R.B 0 x)))) = gradedCast k (obj := R.obj) (by omega : 1 + 2 * (m + 1) = 2 * (m + 1) + 1) (S.BhPow (m + 1) 1 (R.B 0 x)) := by
      conv_rhs => rw [BhPow]; simp only [LinearMap.comp_apply]
      have hstep : ∀ {a b : ℕ} (hab : a = b) (y : R.obj a), S.BhStep b (gradedCast k (obj := R.obj) hab y) = gradedCast k (obj := R.obj) (by omega : a + 2 = b + 2) (S.BhStep a y) := by
        intro a b hab y; subst hab; rfl
      rw [hstep, z140, z140]
    rw [hterm1, hterm2]
    abel
lemma b_comp_BhPow_succ (j d : ℕ) (x : R.obj (d + 1)) :
    R.b (d + 2 * j + 2) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (j + 1) = d + 2 * j + 3) (S.BhPow (j + 1) (d + 1) x)) =
      - gradedCast k (obj := R.obj) (by omega : d + 2 + 2 * j = d + 2 * j + 2) (S.BhPow j (d + 2) (R.B (d + 1) x)) + gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * j + 1 = d + 2 * j + 2) (R.B (d + 1 + 2 * j) (S.i (d + 1 + 2 * j) (S.p (d + 1 + 2 * j) (S.BhPow j (d + 1) x)))) + gradedCast k (obj := R.obj) (by omega : d + 2 * (j + 1) = d + 2 * j + 2) (S.BhPow (j + 1) d (R.b d x)) := by
  induction j with
  | zero =>
    simp only [BhPow, LinearMap.comp_apply, LinearMap.id_apply, z150, Nat.add_zero, Nat.mul_zero]
    exact S.b_comp_BhStep_succ d x
  | succ m ih =>
    have hcast : gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1 + 1) = d + 2 * (m + 1) + 3) (S.BhPow (m + 1 + 1) (d + 1) x) =
        S.BhStep (d + 2 * m + 3) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x)) := by
      simp only [BhPow, LinearMap.comp_apply]
      have hstep : ∀ {a b : ℕ} (hab : a = b) (y : R.obj a), gradedCast k (obj := R.obj) (by omega : a + 2 = b + 2) (S.BhStep a y) =
            S.BhStep b (gradedCast k (obj := R.obj) hab y) := by
        intro a b hab y; subst hab; rfl
      rw [z140, hstep (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3)]
    rw [hcast, z168 (R := R) (by omega : (d + 2 * m + 2) + 2 = d + 2 * (m + 1) + 2)]
    have hcast_rfl : gradedCast k (obj := R.obj) (congrArg (· + 1) (by omega : (d + 2 * m + 2) + 2 = d + 2 * (m + 1) + 2).symm) (S.BhStep (d + 2 * m + 3) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x))) =
        S.BhStep (d + 2 * m + 3) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x)) := rfl
    rw [hcast_rfl, S.b_comp_BhStep_succ (d + 2 * m + 2), ih, map_add, map_add, map_add, map_neg]
    have hB0 : R.B (d + 2 * m + 3) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x)) = 0 := by
      rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3)]
      rw [S.B_comp_BhPow (m + 1) (d + 1) (Nat.succ_pos m), map_zero]
    rw [hB0, map_zero, neg_zero, zero_add]
    have hstep : ∀ {a b : ℕ} (hab : a = b) (y : R.obj a), S.BhStep b (gradedCast k (obj := R.obj) hab y) = gradedCast k (obj := R.obj) (by omega : a + 2 = b + 2) (S.BhStep a y) := by
      intro a b hab y; subst hab; rfl
    have hBi0 : gradedCast k (obj := R.obj) (by omega : (d + 2 * m + 2) + 2 = d + 2 * (m + 1) + 2) (S.BhStep (d + 2 * m + 2) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * m + 1 = d + 2 * m + 2) (R.B (d + 1 + 2 * m) (S.i (d + 1 + 2 * m) (S.p (d + 1 + 2 * m) (S.BhPow m (d + 1) x)))))) = 0 := by
      rw [hstep, S.BhStep_comp_B_i, map_zero, map_zero]
    simp only [map_add, map_neg]
    rw [hBi0, add_zero]
    have hterm1 : gradedCast k (obj := R.obj) (by omega : d + 2 * m + 2 + 2 = d + 2 * (m + 1) + 2) (R.B (d + 2 * m + 2 + 1) (S.i (d + 2 * m + 2 + 1) (S.p (d + 2 * m + 2 + 1) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x))))) = gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) + 1 = d + 2 * (m + 1) + 2) (R.B (d + 1 + 2 * (m + 1)) (S.i (d + 1 + 2 * (m + 1)) (S.p (d + 1 + 2 * (m + 1)) (S.BhPow (m + 1) (d + 1) x)))) := by
      rw [z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z140]
    have hterm2 : gradedCast k (obj := R.obj) (by omega : d + 2 * m + 2 + 2 = d + 2 * (m + 1) + 2) (S.BhStep (d + 2 * m + 2) (gradedCast k (obj := R.obj) (by omega : d + 2 + 2 * m = d + 2 * m + 2) (S.BhPow m (d + 2) (R.B (d + 1) x)))) = gradedCast k (obj := R.obj) (by omega : d + 2 + 2 * (m + 1) = d + 2 * (m + 1) + 2) (S.BhPow (m + 1) (d + 2) (R.B (d + 1) x)) := by
      conv_rhs => rw [BhPow]; simp only [LinearMap.comp_apply]
      rw [hstep, z140, z140]
    have hterm3 : gradedCast k (obj := R.obj) (by omega : d + 2 * m + 2 + 2 = d + 2 * (m + 1) + 2) (S.BhStep (d + 2 * m + 2) (gradedCast k (obj := R.obj) (by omega : d + 2 * (m + 1) = d + 2 * m + 2) (S.BhPow (m + 1) d (R.b d x)))) = gradedCast k (obj := R.obj) (by omega : d + 2 * (m + 1 + 1) = d + 2 * (m + 1) + 2) (S.BhPow (m + 1 + 1) d (R.b d x)) := by
      conv_rhs => rw [BhPow]; simp only [LinearMap.comp_apply]
      rw [hstep, z140]
    rw [hterm1, hterm2, hterm3]
    abel
lemma B_i_B_L (d : ℕ) (y : L.obj d) :
    R.B (d + 1) (S.i (d + 1) (L.B d y)) = 0 := by
  have hL : L.B d y = S.p (d + 1) (R.B d (S.i d y)) := by
    have := LinearMap.congr_fun (S.p_B_i d) y
    simpa only [LinearMap.comp_apply] using this.symm
  rw [hL]
  have hhom := LinearMap.congr_fun (S.homotopy_succ d) (R.B d (S.i d y))
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply] at hhom
  have hip : S.i (d + 1) (S.p (d + 1) (R.B d (S.i d y))) =
      R.B d (S.i d y) - R.b (d + 1) (S.h (d + 1) (R.B d (S.i d y))) - S.h d (R.b d (R.B d (S.i d y))) := by
    have h1 := eq_sub_of_add_eq (sub_eq_iff_eq_add.mp hhom).symm
    calc S.i (d + 1) (S.p (d + 1) (R.B d (S.i d y)))
        = R.B d (S.i d y) - (R.B d (S.i d y) - S.i (d + 1) (S.p (d + 1) (R.B d (S.i d y)))) := by abel
      _ = R.B d (S.i d y) - (R.b (d + 1) (S.h (d + 1) (R.B d (S.i d y))) + S.h d (R.b d (R.B d (S.i d y)))) := by rw [hhom]
      _ = _ := by abel
  rw [hip, map_sub, map_sub]
  have t1 : R.B (d + 1) (R.B d (S.i d y)) = 0 := by
    have := LinearMap.congr_fun (S.B_sq_R d) (S.i d y)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
  have t2 : R.B (d + 1) (R.b (d + 1) (S.h (d + 1) (R.B d (S.i d y)))) = 0 := by
    have hanti := LinearMap.congr_fun (S.bB_anti_R (d + 1)) (S.h (d + 1) (R.B d (S.i d y)))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
    have hBh := LinearMap.congr_fun (S.B_h_B_i d) y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hBh
    rw [hBh, map_zero, zero_add] at hanti
    exact hanti
  have t3 : R.B (d + 1) (S.h d (R.b d (R.B d (S.i d y)))) = 0 := by
    cases d with
    | zero =>
      have h0 := LinearMap.congr_fun S.bB_zero_R (S.i 0 y)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      rw [h0, map_zero, map_zero]
    | succ m =>
      have hanti := LinearMap.congr_fun (S.bB_anti_R m) (S.i (m + 1) y)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
      have hrb : R.b (m + 1) (R.B (m + 1) (S.i (m + 1) y)) = - R.B m (R.b m (S.i (m + 1) y)) :=
        eq_neg_of_add_eq_zero_left hanti
      have hi_c := LinearMap.congr_fun (S.i_chain m) y
      simp only [LinearMap.comp_apply] at hi_c
      rw [hrb, hi_c, map_neg, map_neg]
      have hBh := LinearMap.congr_fun (S.B_h_B_i m) (L.b m y)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hBh
      rw [hBh, neg_zero]
  rw [t1, t2, t3, sub_zero, sub_zero]
def phiMap (n : ℕ) : (totB k R).obj n →ₗ[k] (totB k L).obj n where
  toFun x r :=
    ∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))
  map_add' x y := by
    funext r
    have hadd : ∀ (a b : (totB k R).obj n) i, (a + b) i = a i + b i := fun _ _ _ => rfl
    erw [Pi.add_apply]
    simp only [hadd, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext r
    have hsmul : ∀ (a : (totB k R).obj n) i, (c • a) i = c • a i := fun _ _ => rfl
    erw [Pi.smul_apply]
    simp only [RingHom.id_apply, hsmul, map_smul, smul_comm c, Finset.smul_sum]
def psiMap (n : ℕ) : (totB k L).obj n →ₗ[k] (totB k R).obj n where
  toFun y r :=
    S.i (n - 2 * r.1) (y r) -
      if h : r.1 + 1 < n / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + 1) + 1 + 1 = n - 2 * r.1) (S.h (n - 2 * (r.1 + 1) + 1) (R.B (n - 2 * (r.1 + 1)) (S.i (n - 2 * (r.1 + 1)) (y ⟨r.1 + 1, h⟩))))
      else 0
  map_add' y1 y2 := by
    funext r
    have hadd : ∀ (a b : (totB k L).obj n) i, (a + b) i = a i + b i := fun _ _ _ => rfl
    change S.i (n - 2 * r.1) ((y1 + y2) r) - _ = (S.i (n - 2 * r.1) (y1 r) - _) + (S.i (n - 2 * r.1) (y2 r) - _)
    by_cases h : r.1 + 1 < n / 2 + 1
    · simp only [h, dite_true, hadd, map_add]; abel
    · simp only [h, dite_false, hadd, map_add]; abel
  map_smul' c y := by
    funext r
    have hsmul : ∀ (a : (totB k L).obj n) i, (c • a) i = c • a i := fun _ _ => rfl
    change S.i (n - 2 * r.1) ((c • y) r) - _ =
      c • (S.i (n - 2 * r.1) (y r) - _)
    by_cases h : r.1 + 1 < n / 2 + 1
    · simp only [h, dite_true, hsmul, map_smul, smul_sub]
    · simp only [h, dite_false, hsmul, map_smul, smul_sub, smul_zero]
def hTilde (n : ℕ) : (totB k R).obj n →ₗ[k] (totB k R).obj (n + 1) where
  toFun x r :=
    if hr : r.1 < n / 2 + 1 then
      ∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))
    else 0
  map_add' x y := by
    funext r
    have hadd : ∀ (a b : (totB k R).obj n) i, (a + b) i = a i + b i := fun _ _ _ => rfl
    erw [Pi.add_apply]
    by_cases hr : r.1 < n / 2 + 1
    · simp only [hr, dite_true, hadd, map_add, smul_add, Finset.sum_add_distrib]
    · simp only [hr, dite_false, add_zero]
  map_smul' c x := by
    funext r
    have hsmul : ∀ (a : (totB k R).obj n) i, (c • a) i = c • a i := fun _ _ => rfl
    erw [Pi.smul_apply]
    by_cases hr : r.1 < n / 2 + 1
    · simp only [hr, dite_true, RingHom.id_apply, hsmul, map_smul, smul_comm c, Finset.smul_sum]
    · simp only [hr, dite_false, RingHom.id_apply, smul_zero]
lemma z163 (C : PreMixedComplex k) (n : ℕ) (x : (totB k C).obj (n + 1)) (r : Fin (n / 2 + 1)) : (totB k C).d n x r =
      C.b (n - 2 * r.1) (gradedCast k (obj := C.obj) (by omega : n + 1 - 2 * r.1 = n - 2 * r.1 + 1) (x ⟨r.1, by omega⟩)) +
        if h : r.1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := C.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (C.B (n + 1 - 2 * (r.1 + 1)) (x ⟨r.1 + 1, h⟩))
        else 0 := rfl
lemma z156 (n : ℕ) (x : (totB k R).obj n) (r : Fin (n / 2 + 1)) :
    S.phiMap n x r =
      ∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))) := rfl
lemma z160 (n : ℕ) (y : (totB k L).obj n) (r : Fin (n / 2 + 1)) :
    S.psiMap n y r =
      S.i (n - 2 * r.1) (y r) -
        if h : r.1 + 1 < n / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + 1) + 1 + 1 = n - 2 * r.1) (S.h (n - 2 * (r.1 + 1) + 1) (R.B (n - 2 * (r.1 + 1)) (S.i (n - 2 * (r.1 + 1)) (y ⟨r.1 + 1, h⟩))))
        else 0 := rfl
lemma z161 (n : ℕ) (x : (totB k R).obj n) (r : Fin ((n + 1) / 2 + 1)) :
    S.hTilde n x r =
      if hr : r.1 < n / 2 + 1 then
        ∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))
      else 0 := rfl
lemma phiMap_comm (n : ℕ) : ((totB k L).d n).comp (S.phiMap (n + 1)) = (S.phiMap n).comp ((totB k R).d n) := by
  apply LinearMap.ext; intro x
  funext r
  simp only [LinearMap.comp_apply, z163, z156]
  have hsum_b :
      L.b (n - 2 * r.1) (gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * r.1 = n - 2 * r.1 + 1) (∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n + 1 - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) =
      ∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (R.b (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1 + 1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))) := by
    rw [map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    congr 1
    rw [← z121 (obj1 := R.obj) (obj2 := L.obj) S.p (by omega : n + 1 - 2 * r.1 = n - 2 * r.1 + 1), z140]
    have hpc := LinearMap.congr_fun (S.p_chain (n - 2 * r.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1 + 1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))
    simpa only [LinearMap.comp_apply] using hpc
  rw [hsum_b]
  let K : ℕ := (n + 1) / 2 + 1 - r.1
  have hKpos : 0 < K := by dsimp [K]; omega
  have hKeq : K = (K - 1) + 1 := by omega
  have hRHS_split : (∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)) +
                  if h : r.1 + j.1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1 + 1) + 1 = n - 2 * (r.1 + j.1)) (R.B (n + 1 - 2 * (r.1 + j.1 + 1)) (x ⟨r.1 + j.1 + 1, h⟩))
                  else 0)))) =
      (∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)))))) + (∑ j : Fin (n / 2 + 1 - r.1),
        if h : r.1 + j.1 + 1 < (n + 1) / 2 + 1 then ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1 + 1) + 1 = n - 2 * (r.1 + j.1)) (R.B (n + 1 - 2 * (r.1 + j.1 + 1)) (x ⟨r.1 + j.1 + 1, h⟩)))))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, map_add, smul_add]
    congr 1
    split_ifs
    · rfl
    · simp only [map_zero, smul_zero]
  rw [hRHS_split]
  have hterm_eval : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (R.b (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1 + 1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))) = (if hj : r.1 + j.1 < n / 2 + 1 then ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)))))
      else 0) + (if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) = n - 2 * r.1) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))
      else 0) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have hjlt : r.1 < n / 2 + 1 := by omega
      simp only [Nat.add_zero, hjlt, dite_true, lt_irrefl, dite_false, add_zero, pow_zero, one_smul, BhPow, LinearMap.id_apply, z150]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hj_eq : j = ⟨m + 1, by omega⟩ := Fin.ext hm
      rw [hj_eq]
      have hpos : 0 < m + 1 := Nat.succ_pos m
      simp only [Fin.val_mk, hpos, dite_true, add_sub_cancel]
      have hpow_neg : (-1 : k) ^ (m + 1) = - ((-1 : k) ^ m) := by rw [pow_succ, mul_neg_one]
      by_cases hjlt : r.1 + (m + 1) < n / 2 + 1
      · simp only [hjlt, dite_true]
        let d : ℕ := n - 2 * (r.1 + (m + 1))
        have hd : n + 1 - 2 * (r.1 + (m + 1)) = d + 1 := by dsimp [d]; omega
        have hdm : n - 2 * r.1 = d + 2 * m + 2 := by dsimp [d]; omega
        have hBhCast : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), S.BhPow (m + 1) b (gradedCast k (obj := R.obj) hab u) = gradedCast k (obj := R.obj) (by omega : a + 2 * (m + 1) = b + 2 * (m + 1)) (S.BhPow (m + 1) a u) := by
          intro a b hab u; subst hab; rfl
        have hBhCastM : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), S.BhPow m b (gradedCast k (obj := R.obj) hab u) = gradedCast k (obj := R.obj) (by omega : a + 2 * m = b + 2 * m) (S.BhPow m a u) := by
          intro a b hab u; subst hab; rfl
        let x' : R.obj (d + 1) := gradedCast k (obj := R.obj) hd (x ⟨r.1 + (m + 1), by omega⟩)
        have hmain := S.b_comp_BhPow_succ m d x'
        have hlhs_eq :
            R.b (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 2 * (m + 1) = n - 2 * r.1 + 1) (S.BhPow (m + 1) (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))) =
            gradedCast k (obj := R.obj) hdm.symm (R.b (d + 2 * m + 2) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x'))) := by
          have hcast_b : ∀ {a b : ℕ} (hab : a = b) (c : ℕ) (hc1 : c = a + 1) (hc2 : c = b + 1) (y : R.obj c), R.b b (gradedCast k (obj := R.obj) hc2 y) = gradedCast k (obj := R.obj) hab (R.b a (gradedCast k (obj := R.obj) hc1 y)) := by
            intro a b hab c hc1 hc2 y; subst hab; rfl
          rw [hcast_b hdm.symm _ (by omega) (by omega)]
          congr 1
          dsimp [x']
          rw [hBhCast hd, z140]
        rw [hlhs_eq, hmain]; simp only [map_add, map_neg, smul_add, smul_neg]
        have ht1 :
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : d + 2 + 2 * m = d + 2 * m + 2) (S.BhPow m (d + 2) (R.B (d + 1) x')))) =
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + m) + 2 * m = n - 2 * r.1) (S.BhPow m (n - 2 * (r.1 + m)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + m)) (R.B (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
          congr 1
          dsimp [x']
          rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B hd, hBhCastM, hBhCastM, z140, z140, z140]
        have ht2 :
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * m + 1 = d + 2 * m + 2) (R.B (d + 1 + 2 * m) (S.i (d + 1 + 2 * m) (S.p (d + 1 + 2 * m) (S.BhPow m (d + 1) x')))))) =
            gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 2 * m = n + 1 - 2 * (r.1 + 1)) (S.BhPow m (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
          rw [z140, z121 (obj1 := R.obj) (obj2 := L.obj) S.p]
          have hpBi := LinearMap.congr_fun (S.p_B_i (d + 1 + 2 * m)) (S.p (d + 1 + 2 * m) (S.BhPow m (d + 1) x'))
          simp only [LinearMap.comp_apply] at hpBi
          rw [hpBi]
          dsimp [x']
          rw [hBhCastM hd, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z83 (obj1 := L.obj) (obj2 := L.obj) L.B, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z83 (obj1 := L.obj) (obj2 := L.obj) L.B, z140, z140]
        have ht3 :
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : d + 2 * (m + 1) = d + 2 * m + 2) (S.BhPow (m + 1) d (R.b d x')))) =
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (m + 1)) + 2 * (m + 1) = n - 2 * r.1) (S.BhPow (m + 1) (n - 2 * (r.1 + (m + 1))) (R.b (n - 2 * (r.1 + (m + 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) = n - 2 * (r.1 + (m + 1)) + 1) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
          congr 1
        rw [ht1, ht2, ht3, hpow_neg, neg_smul, neg_smul, neg_neg]
        have hm1 : ∀ {a b : ℕ} (hab : a = b) (hc1 : n - 2 * (r.1 + a) + 2 * a = n - 2 * r.1) (hc2 : n - 2 * (r.1 + b) + 2 * b = n - 2 * r.1) (hd1 : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + a)) (hd2 : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + b)) (y : R.obj (n + 1 - 2 * (r.1 + (m + 1)) + 1)), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n - 2 * (r.1 + a)) (gradedCast k (obj := R.obj) hd1 y)) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n - 2 * (r.1 + b)) (gradedCast k (obj := R.obj) hd2 y)) := by
          intro a b hab _ _ _ _ y; subst hab; rfl
        have hm2 : ∀ {a b : ℕ} (hab : a = b) (hc1 : n + 1 - 2 * (r.1 + (m + 1)) + 2 * a = n + 1 - 2 * (r.1 + 1)) (hc2 : n + 1 - 2 * (r.1 + (m + 1)) + 2 * b = n + 1 - 2 * (r.1 + 1)) (y : R.obj (n + 1 - 2 * (r.1 + (m + 1)))), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n + 1 - 2 * (r.1 + (m + 1))) y) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n + 1 - 2 * (r.1 + (m + 1))) y) := by
          intro a b hab _ _ y; subst hab; rfl
        rw [hm1 (add_sub_cancel m 1).symm (by omega) (by omega) (by omega) (by omega), hm2 (add_sub_cancel m 1).symm (by omega) (by omega)]
        abel
      · simp only [hjlt, dite_false, zero_add]
        have hd0 : n + 1 - 2 * (r.1 + (m + 1)) = 0 := by omega
        have hdm : n - 2 * r.1 = 2 * m + 1 := by omega
        have hBhCast : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), S.BhPow (m + 1) b (gradedCast k (obj := R.obj) hab u) = gradedCast k (obj := R.obj) (by omega : a + 2 * (m + 1) = b + 2 * (m + 1)) (S.BhPow (m + 1) a u) := by
          intro a b hab u; subst hab; rfl
        have hBhCastM : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), S.BhPow m b (gradedCast k (obj := R.obj) hab u) = gradedCast k (obj := R.obj) (by omega : a + 2 * m = b + 2 * m) (S.BhPow m a u) := by
          intro a b hab u; subst hab; rfl
        let x' : R.obj 0 := gradedCast k (obj := R.obj) hd0 (x ⟨r.1 + (m + 1), by omega⟩)
        have hmain := S.b_comp_BhPow_zero m x'
        have hlhs_eq :
            R.b (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 2 * (m + 1) = n - 2 * r.1 + 1) (S.BhPow (m + 1) (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))) =
            gradedCast k (obj := R.obj) hdm.symm (R.b (2 * m + 1) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x'))) := by
          have hcast_b : ∀ {a b : ℕ} (hab : a = b) (c : ℕ) (hc1 : c = a + 1) (hc2 : c = b + 1) (y : R.obj c), R.b b (gradedCast k (obj := R.obj) hc2 y) = gradedCast k (obj := R.obj) hab (R.b a (gradedCast k (obj := R.obj) hc1 y)) := by
            intro a b hab c hc1 hc2 y; subst hab; rfl
          rw [hcast_b hdm.symm _ (by omega) (by omega)]
          congr 1
          dsimp [x']
          rw [hBhCast hd0, z140]
        rw [hlhs_eq, hmain]; simp only [map_add, map_neg, smul_add, smul_neg]
        have ht1 :
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : 1 + 2 * m = 2 * m + 1) (S.BhPow m 1 (R.B 0 x')))) =
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + m) + 2 * m = n - 2 * r.1) (S.BhPow m (n - 2 * (r.1 + m)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + m)) (R.B (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
          congr 1
          dsimp [x']
          rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B hd0, hBhCastM, hBhCastM, z140, z140, z140]
        have ht2 :
            S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : 0 + 2 * m + 1 = 2 * m + 1) (R.B (0 + 2 * m) (S.i (0 + 2 * m) (S.p (0 + 2 * m) (S.BhPow m 0 x')))))) =
            gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 2 * m = n + 1 - 2 * (r.1 + 1)) (S.BhPow m (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
          rw [z140, z121 (obj1 := R.obj) (obj2 := L.obj) S.p]
          have hpBi := LinearMap.congr_fun (S.p_B_i (0 + 2 * m)) (S.p (0 + 2 * m) (S.BhPow m 0 x'))
          simp only [LinearMap.comp_apply] at hpBi
          rw [hpBi]
          dsimp [x']
          rw [hBhCastM hd0, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z83 (obj1 := L.obj) (obj2 := L.obj) L.B, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z83 (obj1 := L.obj) (obj2 := L.obj) L.B, z140, z140]
        rw [ht1, ht2, hpow_neg, neg_smul, neg_smul, neg_neg]
        abel
  simp_rw [hterm_eval, Finset.sum_add_distrib]
  have hSumA : (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj : r.1 + j.1 < n / 2 + 1 then ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)))))
        else 0) =
      ∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩))))) := by
    refine (Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_).symm
    · intro j _ _; exact mem_univ _
    · intro j1 _ _ j2 _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _ hne
      by_cases hj : r.1 + j.1 < n / 2 + 1
      · exact ⟨⟨j.1, by omega⟩, mem_univ _, by simpa [hj] using hne, Fin.ext rfl⟩
      · simp [hj] at hne
    · intro j _ _
      have hj : r.1 + j.1 < n / 2 + 1 := by omega
      simp [hj]
  have hSumB : (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) = n - 2 * r.1) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))
        else 0) + (if h : r.1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (∑ j : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ j.1) • S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                      n + 1 - 2 * (r.1 + 1 + j.1) + 2 * j.1 = n + 1 - 2 * (r.1 + 1)) (S.BhPow j.1 (n + 1 - 2 * (r.1 + 1 + j.1)) (x ⟨r.1 + 1 + j.1, by omega⟩)))))
      else 0) =
      ∑ j : Fin (n / 2 + 1 - r.1),
        if h : r.1 + j.1 + 1 < (n + 1) / 2 + 1 then ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1 + 1) + 1 = n - 2 * (r.1 + j.1)) (R.B (n + 1 - 2 * (r.1 + j.1 + 1)) (x ⟨r.1 + j.1 + 1, h⟩)))))
        else 0 := by
    by_cases hr1 : r.1 + 1 < (n + 1) / 2 + 1
    · simp only [hr1, dite_true, map_sum, map_smul]
      have hsub : (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
            if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) = n - 2 * r.1) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                          n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))
            else 0) =
          ∑ m : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), (((-1 : k) ^ m.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + m.1) + 2 * m.1 = n - 2 * r.1) (S.BhPow m.1 (n - 2 * (r.1 + m.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + m.1 + 1) + 1 = n - 2 * (r.1 + m.1)) (R.B (n + 1 - 2 * (r.1 + m.1 + 1)) (x ⟨r.1 + m.1 + 1, by omega⟩))))) - ((-1 : k) ^ m.1) • gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 = n - 2 * r.1) (L.B (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                        n + 1 - 2 * (r.1 + 1 + m.1) + 2 * m.1 = n + 1 - 2 * (r.1 + 1)) (S.BhPow m.1 (n + 1 - 2 * (r.1 + 1 + m.1)) (x ⟨r.1 + 1 + m.1, by omega⟩)))))) := by
        refine (Finset.sum_bij_ne_zero (fun m _ _ => ⟨m.1 + 1, by omega⟩) ?_ ?_ ?_ ?_).symm
        · intro m _ _; exact mem_univ _
        · intro m1 _ _ m2 _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j _ hne
          by_cases hj0 : 0 < j.1
          · refine ⟨⟨j.1 - 1, by omega⟩, mem_univ _, ?_, Fin.ext (by dsimp; omega)⟩
            intro hz; apply hne
            simp only [hj0, dite_true]
            have ht1 : ∀ {a b : ℕ} (hab : a = b) (hpa : a < (n + 1) / 2 + 1) (hpb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 1 = n - 2 * (r.1 + (j.1 - 1))) (hcb : n + 1 - 2 * b + 1 = n - 2 * (r.1 + (j.1 - 1))), gradedCast k (obj := R.obj) hca (R.B (n + 1 - 2 * a) (x ⟨a, hpa⟩)) = gradedCast k (obj := R.obj) hcb (R.B (n + 1 - 2 * b) (x ⟨b, hpb⟩)) := by
              intro a b hab hpa hpb hca hcb; subst hab; rfl
            have ht2 : ∀ {a b : ℕ} (hab : a = b) (hpa : a < (n + 1) / 2 + 1) (hpb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (hcb : n + 1 - 2 * b + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)), gradedCast k (obj := R.obj) hca (S.BhPow (j.1 - 1) (n + 1 - 2 * a) (x ⟨a, hpa⟩)) = gradedCast k (obj := R.obj) hcb (S.BhPow (j.1 - 1) (n + 1 - 2 * b) (x ⟨b, hpb⟩)) := by
              intro a b hab hpa hpb hca hcb; subst hab; rfl
            dsimp only at hz
            rw [ht1 (by omega : r.1 + (j.1 - 1) + 1 = r.1 + j.1) _ (by omega) _ (by omega), ht2 (by omega : r.1 + 1 + (j.1 - 1) = r.1 + j.1) _ (by omega) _ (by omega)] at hz
            exact hz
          · simp [hj0] at hne
        · intro m _ _
          dsimp only
          simp only [Nat.succ_pos, dite_true, add_sub_cancel]
          have hm1 : ∀ {a b : ℕ} (hab : a = b) (hc1 : n - 2 * (r.1 + a) + 2 * a = n - 2 * r.1) (hc2 : n - 2 * (r.1 + b) + 2 * b = n - 2 * r.1) (hd1 : n + 1 - 2 * (r.1 + m.1 + 1) + 1 = n - 2 * (r.1 + a)) (hd2 : n + 1 - 2 * (r.1 + m.1 + 1) + 1 = n - 2 * (r.1 + b)) (y : R.obj (n + 1 - 2 * (r.1 + m.1 + 1) + 1)), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n - 2 * (r.1 + a)) (gradedCast k (obj := R.obj) hd1 y)) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n - 2 * (r.1 + b)) (gradedCast k (obj := R.obj) hd2 y)) := by
            intro a b hab _ _ _ _ y; subst hab; rfl
          have hm2 : ∀ {a b : ℕ} (hab : a = b) (hc1 : n + 1 - 2 * (r.1 + (m.1 + 1)) + 2 * a = n + 1 - 2 * (r.1 + 1)) (hc2 : n + 1 - 2 * (r.1 + (m.1 + 1)) + 2 * b = n + 1 - 2 * (r.1 + 1)) (y : R.obj (n + 1 - 2 * (r.1 + (m.1 + 1)))), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n + 1 - 2 * (r.1 + (m.1 + 1))) y) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n + 1 - 2 * (r.1 + (m.1 + 1))) y) := by
            intro a b hab _ _ y; subst hab; rfl
          have ht2 : ∀ {a b : ℕ} (hab : a = b) (hpa : a < (n + 1) / 2 + 1) (hpb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 2 * m.1 = n + 1 - 2 * (r.1 + 1)) (hcb : n + 1 - 2 * b + 2 * m.1 = n + 1 - 2 * (r.1 + 1)), gradedCast k (obj := R.obj) hca (S.BhPow m.1 (n + 1 - 2 * a) (x ⟨a, hpa⟩)) = gradedCast k (obj := R.obj) hcb (S.BhPow m.1 (n + 1 - 2 * b) (x ⟨b, hpb⟩)) := by
            intro a b hab hpa hpb hca hcb; subst hab; rfl
          have hm1' : ∀ {a b : ℕ} (hab : a = b) (hc1 : n - 2 * (r.1 + a) + 2 * a = n - 2 * r.1) (hc2 : n - 2 * (r.1 + b) + 2 * b = n - 2 * r.1) (hd1 : n + 1 - 2 * (r.1 + (m.1 + 1)) + 1 = n - 2 * (r.1 + a)) (hd2 : n + 1 - 2 * (r.1 + (m.1 + 1)) + 1 = n - 2 * (r.1 + b)) (y : R.obj (n + 1 - 2 * (r.1 + (m.1 + 1)) + 1)), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n - 2 * (r.1 + a)) (gradedCast k (obj := R.obj) hd1 y)) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n - 2 * (r.1 + b)) (gradedCast k (obj := R.obj) hd2 y)) := by
            intro a b hab _ _ _ _ y; subst hab; rfl
          have ht1 : ∀ {a b : ℕ} (hab : a = b) (hpa : a < (n + 1) / 2 + 1) (hpb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 1 = n - 2 * (r.1 + m.1)) (hcb : n + 1 - 2 * b + 1 = n - 2 * (r.1 + m.1)), gradedCast k (obj := R.obj) hca (R.B (n + 1 - 2 * a) (x ⟨a, hpa⟩)) = gradedCast k (obj := R.obj) hcb (R.B (n + 1 - 2 * b) (x ⟨b, hpb⟩)) := by
            intro a b hab hpa hpb hca hcb; subst hab; rfl
          rw [ht1 (by omega : r.1 + m.1 + 1 = r.1 + (m.1 + 1)) _ (by omega) (by omega) (by omega)]
          rw [hm1' (add_sub_cancel m.1 1).symm (by omega) (by omega) (by omega) (by omega)]
          rw [ht2 (by omega : r.1 + 1 + m.1 = r.1 + (m.1 + 1)) _ (by omega) (by omega) (by omega), hm2 (add_sub_cancel m.1 1).symm (by omega) (by omega)]
      rw [hsub, Finset.sum_sub_distrib, sub_add_cancel]
      refine (Finset.sum_bij_ne_zero (fun m _ _ => ⟨m.1, by omega⟩) ?_ ?_ ?_ ?_)
      · intro m _ _; exact mem_univ _
      · intro m1 _ _ m2 _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _ hne
        by_cases hj : r.1 + j.1 + 1 < (n + 1) / 2 + 1
        · exact ⟨⟨j.1, by omega⟩, mem_univ _, by simpa [hj] using hne, Fin.ext rfl⟩
        · simp [hj] at hne
      · intro m _ _
        have hm : r.1 + m.1 + 1 < (n + 1) / 2 + 1 := by omega
        simp [hm]
    · simp only [hr1, dite_false, add_zero]
      have hL0 : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), ¬ (0 < j.1) := fun j => by omega
      have hR0 : ∀ j : Fin (n / 2 + 1 - r.1), ¬ (r.1 + j.1 + 1 < (n + 1) / 2 + 1) :=
        fun j => by omega
      simp [hL0, hR0]
  rw [add_assoc, hSumB, hSumA]
def phiChainMap : ChainMap k (totB k R) (totB k L) where
  f := S.phiMap
  comm := S.phiMap_comm
lemma psiMap_comm (n : ℕ) : ((totB k R).d n).comp (S.psiMap (n + 1)) = (S.psiMap n).comp ((totB k L).d n) := by
  apply LinearMap.ext; intro y
  funext r
  simp only [LinearMap.comp_apply, z163, z160]
  rw [map_sub, map_sub]
  have t1 :
      R.b (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * r.1 = n - 2 * r.1 + 1) (S.i (n + 1 - 2 * r.1) (y ⟨r.1, by omega⟩))) =
      S.i (n - 2 * r.1) (L.b (n - 2 * r.1) (gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * r.1 = n - 2 * r.1 + 1) (y ⟨r.1, by omega⟩))) := by
    rw [← z121 (obj1 := L.obj) (obj2 := R.obj) S.i]
    exact LinearMap.congr_fun (S.i_chain (n - 2 * r.1)) _
  rw [t1]
  by_cases hr1 : r.1 + 1 < (n + 1) / 2 + 1
  · simp only [hr1, dite_true]
    have hB_vanish :
        R.B (n + 1 - 2 * (r.1 + 1)) (if h : r.1 + 1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1 + 1) + 1 + 1 = n + 1 - 2 * (r.1 + 1)) (S.h (n + 1 - 2 * (r.1 + 1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1 + 1)) (y ⟨r.1 + 1 + 1, h⟩))))
          else 0) = 0 := by
      split_ifs with hr2
      · rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B]
        have h0 := LinearMap.congr_fun (S.B_h_B_i (n + 1 - 2 * (r.1 + 1 + 1))) (y ⟨r.1 + 1 + 1, hr2⟩)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        rw [h0, map_zero]
      · exact map_zero _
    rw [map_sub, hB_vanish, sub_zero]
    let d1 : ℕ := n + 1 - 2 * (r.1 + 1)
    have hd1 : d1 + 1 = n - 2 * r.1 := by dsimp [d1]; omega
    have hrb_h :
        R.b (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * r.1 = n - 2 * r.1 + 1) (gradedCast k (obj := R.obj) (by omega : d1 + 1 + 1 = n + 1 - 2 * r.1) (S.h (d1 + 1) (R.B d1 (S.i d1 (y ⟨r.1 + 1, hr1⟩)))))) =
        gradedCast k (obj := R.obj) hd1 (R.B d1 (S.i d1 (y ⟨r.1 + 1, hr1⟩)) - S.i (d1 + 1) (L.B d1 (y ⟨r.1 + 1, hr1⟩)) - S.h d1 (R.b d1 (R.B d1 (S.i d1 (y ⟨r.1 + 1, hr1⟩))))) := by
      rw [z140, z73 (obj1 := R.obj) (obj2 := R.obj) R.b hd1]
      congr 1
      have hhom := LinearMap.congr_fun (S.homotopy_succ d1) (R.B d1 (S.i d1 (y ⟨r.1 + 1, hr1⟩)))
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply] at hhom
      have hpBi := LinearMap.congr_fun (S.p_B_i d1) (y ⟨r.1 + 1, hr1⟩)
      simp only [LinearMap.comp_apply] at hpBi
      rw [hpBi] at hhom
      exact eq_sub_of_add_eq hhom.symm
    rw [hrb_h, map_sub, map_sub, map_add, ← z121 (obj1 := L.obj) (obj2 := R.obj) S.i hd1]
    by_cases hr1' : r.1 + 1 < n / 2 + 1
    · simp only [hr1', dite_true]
      let d1' : ℕ := n - 2 * (r.1 + 1)
      have hd1' : d1 = d1' + 1 := by dsimp [d1, d1']; omega
      have hRHS_B :
          R.B d1' (S.i d1' (L.b d1' (gradedCast k (obj := L.obj) (by omega : d1 = d1' + 1) (y ⟨r.1 + 1, hr1⟩)) +
                if h : r.1 + 1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1 + 1) + 1 = d1') (L.B (n + 1 - 2 * (r.1 + 1 + 1)) (y ⟨r.1 + 1 + 1, h⟩))
                else 0)) =
          R.B d1' (S.i d1' (L.b d1' (gradedCast k (obj := L.obj) (by omega : d1 = d1' + 1) (y ⟨r.1 + 1, hr1⟩)))) := by
        rw [map_add, map_add]
        suffices h0 : R.B d1' (S.i d1' (if h : r.1 + 1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := L.obj) (by omega : n + 1 - 2 * (r.1 + 1 + 1) + 1 = d1') (L.B (n + 1 - 2 * (r.1 + 1 + 1)) (y ⟨r.1 + 1 + 1, h⟩))
            else 0)) = 0 by rw [h0, add_zero]
        split_ifs with hr2
        · rw [z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, S.B_i_B_L, map_zero]
        · rw [map_zero, map_zero]
      rw [hRHS_B]
      have hanti_eq : gradedCast k (obj := R.obj) hd1 (S.h d1 (R.b d1 (R.B d1 (S.i d1 (y ⟨r.1 + 1, hr1⟩))))) =
          - gradedCast k (obj := R.obj) (by omega : d1' + 1 + 1 = n - 2 * r.1) (S.h (d1' + 1) (R.B d1' (S.i d1' (L.b d1' (gradedCast k (obj := L.obj) hd1' (y ⟨r.1 + 1, hr1⟩)))))) := by
        have h1 : ∀ {a b : ℕ} (hab : a = b) (ha : a + 1 = n - 2 * r.1) (hb : b + 1 = n - 2 * r.1) (u : L.obj a), gradedCast k (obj := R.obj) ha (S.h a (R.b a (R.B a (S.i a u)))) = gradedCast k (obj := R.obj) hb (S.h b (R.b b (R.B b (S.i b (gradedCast k (obj := L.obj) hab u))))) := by
          intro a b hab ha hb u; subst hab; rfl
        rw [h1 hd1' hd1 (by omega)]
        have hanti := LinearMap.congr_fun (S.bB_anti_R d1') (S.i (d1' + 1) (gradedCast k (obj := L.obj) hd1' (y ⟨r.1 + 1, hr1⟩)))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
        have hrb := eq_neg_of_add_eq_zero_left hanti
        have hic := LinearMap.congr_fun (S.i_chain d1') (gradedCast k (obj := L.obj) hd1' (y ⟨r.1 + 1, hr1⟩))
        simp only [LinearMap.comp_apply] at hic
        rw [hrb, hic, map_neg, map_neg]
      rw [hanti_eq]
      abel
    · simp only [hr1', dite_false, sub_zero]
      have hd1_zero : d1 = 0 := by dsimp [d1]; omega
      have h0 : S.h d1 (R.b d1 (R.B d1 (S.i d1 (y ⟨r.1 + 1, hr1⟩)))) = 0 := by
        have hstep : ∀ {a : ℕ} (ha : a = 0) (u : L.obj a), S.h a (R.b a (R.B a (S.i a u))) = 0 := by
          intro a ha u; subst ha
          have hbB := LinearMap.congr_fun S.bB_zero_R (S.i 0 u)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbB
          rw [hbB, map_zero]
        exact hstep hd1_zero _
      rw [h0, map_zero, sub_zero]
      abel
  · have hr1' : ¬ (r.1 + 1 < n / 2 + 1) := by omega
    simp only [hr1, hr1', dite_false, map_zero, sub_zero, add_zero]
def psiChainMap : ChainMap k (totB k L) (totB k R) where
  f := S.psiMap
  comm := S.psiMap_comm
lemma phi_comp_psi (n : ℕ) (y : (totB k L).obj n) :
    S.phiMap n (S.psiMap n y) = y := by
  funext r
  simp only [z156, z160]
  have hzero : ∀ j : Fin (n / 2 + 1 - r.1), j.1 ≠ 0 → ((-1 : k) ^ j.1) • S.p (n - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 = n - 2 * r.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (S.i (n - 2 * (r.1 + j.1)) (y ⟨r.1 + j.1, by omega⟩) -
                if h : r.1 + j.1 + 1 < n / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1 + 1) + 1 + 1 = n - 2 * (r.1 + j.1)) (S.h (n - 2 * (r.1 + j.1 + 1) + 1) (R.B (n - 2 * (r.1 + j.1 + 1)) (S.i (n - 2 * (r.1 + j.1 + 1)) (y ⟨r.1 + j.1 + 1, h⟩))))
                else 0))) = 0 := by
    intro j hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hj_eq : j = ⟨m + 1, by omega⟩ := Fin.ext hm
    rw [hj_eq]
    suffices hBh : S.BhPow (m + 1) (n - 2 * (r.1 + (m + 1))) (S.i (n - 2 * (r.1 + (m + 1))) (y ⟨r.1 + (m + 1), by omega⟩) -
            if h : r.1 + (m + 1) + 1 < n / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (m + 1) + 1) + 1 + 1 = n - 2 * (r.1 + (m + 1))) (S.h (n - 2 * (r.1 + (m + 1) + 1) + 1) (R.B (n - 2 * (r.1 + (m + 1) + 1)) (S.i (n - 2 * (r.1 + (m + 1) + 1)) (y ⟨r.1 + (m + 1) + 1, h⟩))))
            else 0) = 0 by
      rw [hBh, map_zero, map_zero, smul_zero]
    · rw [S.BhPow_succ_left]
      suffices hstep : S.BhStep (n - 2 * (r.1 + (m + 1))) (S.i (n - 2 * (r.1 + (m + 1))) (y ⟨r.1 + (m + 1), by omega⟩) -
            if h : r.1 + (m + 1) + 1 < n / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (m + 1) + 1) + 1 + 1 = n - 2 * (r.1 + (m + 1))) (S.h (n - 2 * (r.1 + (m + 1) + 1) + 1) (R.B (n - 2 * (r.1 + (m + 1) + 1)) (S.i (n - 2 * (r.1 + (m + 1) + 1)) (y ⟨r.1 + (m + 1) + 1, h⟩))))
            else 0) = 0 by
        rw [hstep, map_zero, map_zero]
      simp only [BhStep, LinearMap.comp_apply, map_sub]
      have hhi := LinearMap.congr_fun (S.h_i (n - 2 * (r.1 + (m + 1)))) (y ⟨r.1 + (m + 1), by omega⟩)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hhi
      rw [hhi, map_zero, zero_sub]
      split_ifs with h2
      · rw [z83 (obj1 := R.obj) (obj2 := R.obj) S.h]
        have hhh := LinearMap.congr_fun (S.h_h (n - 2 * (r.1 + (m + 1) + 1) + 1)) (R.B (n - 2 * (r.1 + (m + 1) + 1)) (S.i (n - 2 * (r.1 + (m + 1) + 1)) (y ⟨r.1 + (m + 1) + 1, h2⟩)))
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hhh
        rw [hhh, map_zero, map_zero, neg_zero]
      · simp only [map_zero, neg_zero]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp only [pow_zero, one_smul, BhPow, LinearMap.id_apply, Nat.add_zero, Nat.mul_zero, z150, map_sub]
    have hpi := LinearMap.congr_fun (S.p_i (n - 2 * r.1)) (y r)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hpi
    rw [hpi]
    suffices h0 : S.p (n - 2 * r.1) (if h : r.1 + 1 < n / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + 1) + 1 + 1 = n - 2 * r.1) (S.h (n - 2 * (r.1 + 1) + 1) (R.B (n - 2 * (r.1 + 1)) (S.i (n - 2 * (r.1 + 1)) (y ⟨r.1 + 1, h⟩))))
        else 0) = 0 by rw [h0, sub_zero]
    split_ifs with hr1
    · rw [z121 (obj1 := R.obj) (obj2 := L.obj) S.p]
      have hph := LinearMap.congr_fun (S.p_h (n - 2 * (r.1 + 1) + 1)) (R.B (n - 2 * (r.1 + 1)) (S.i (n - 2 * (r.1 + 1)) (y ⟨r.1 + 1, hr1⟩)))
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hph
      rw [hph, map_zero]
    · exact map_zero _
  · intro j _ hjne
    exact hzero j (fun h => hjne (Fin.ext h))
  · intro h; exact absurd (mem_univ _) h
lemma id_sub_psi_phi_zero (x : (totB k R).obj 0) :
    x - S.psiMap 0 (S.phiMap 0 x) = (totB k R).d 0 (S.hTilde 0 x) := by
  funext r
  have hr : r.1 = 0 := by omega
  have hr_eq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr
  subst hr_eq
  have hsub : ∀ (a b : (totB k R).obj 0) i, (a - b) i = a i - b i := fun _ _ _ => rfl
  simp only [hsub, z163, z160, z156, z161, Nat.zero_div, Nat.zero_add, Nat.sub_zero, Nat.mul_zero, lt_irrefl, dite_false, sub_zero, Nat.zero_lt_one, dite_true, add_zero]
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, BhPow, LinearMap.id_apply, z150]
  exact LinearMap.congr_fun S.homotopy_zero (x ⟨0, Nat.zero_lt_one⟩)
set_option maxHeartbeats 800000 in
lemma id_sub_psi_phi_succ (n : ℕ) (x : (totB k R).obj (n + 1)) :
    x - S.psiMap (n + 1) (S.phiMap (n + 1) x) = (totB k R).d (n + 1) (S.hTilde (n + 1) x) + S.hTilde n ((totB k R).d n x) := by
  funext r
  have hsub : ∀ (a b : (totB k R).obj (n + 1)) i, (a - b) i = a i - b i := fun _ _ _ => rfl
  have hadd : ∀ (a b : (totB k R).obj (n + 1)) i, (a + b) i = a i + b i := fun _ _ _ => rfl
  simp only [hsub, hadd, z163, z160, z156, z161]
  have hrr : r.1 < (n + 1) / 2 + 1 := r.2
  simp only [hrr, dite_true, map_sum, map_smul]
  have hterm : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • R.b (n + 1 - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 + 1 - 2 * r.1 = n + 1 - 2 * r.1 + 1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) = ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)) - ((-1 : k) ^ j.1) • S.i (n + 1 - 2 * r.1) (S.p (n + 1 - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))) - (if hj : r.1 + j.1 < n / 2 + 1 then ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)))))
      else 0) - (if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1)) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                        n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))))
      else 0) := by
    intro j
    rw [z140]
    have hcast_b : ∀ {a b : ℕ} (hab : a = b) (c : ℕ) (hc1 : c = a + 1) (hc2 : c = b + 1) (y : R.obj c), R.b b (gradedCast k (obj := R.obj) hc2 y) = gradedCast k (obj := R.obj) hab (R.b a (gradedCast k (obj := R.obj) hc1 y)) := by
      intro a b hab c hc1 hc2 y; subst hab; rfl
    rw [hcast_b (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) _ (by omega) (by omega)]
    by_cases htop : n + 1 - 2 * r.1 = 0
    · have hj0 : j.1 = 0 := by omega
      have hjlt : ¬ (r.1 < n / 2 + 1) := by omega
      simp only [hj0, Nat.add_zero, lt_irrefl, dite_false, hjlt, sub_zero, pow_zero, one_smul]
      have h0 : ∀ {a : ℕ} (ha : a = 0) (u : R.obj a), R.b a (gradedCast k (obj := R.obj) (by omega : a + 1 = a + 1) (S.h a u)) =
            u - S.i a (S.p a u) := by
        intro a ha u; subst ha
        simpa only [z150, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] using (LinearMap.congr_fun S.homotopy_zero u).symm
      have h_all : ∀ {a b : ℕ} (hab : a = b) (ha1 : a + 1 = a + 1) (u : R.obj a), gradedCast k (obj := R.obj) hab (R.b a (gradedCast k (obj := R.obj) ha1 (S.h a u))) =
            R.b b (S.h b (gradedCast k (obj := R.obj) hab u)) := by
        intro a b hab _ u; subst hab; rfl
      rw [h_all (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1)]
      have := h0 htop (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))
      simpa only [z150] using this
    ·
      let d0 : ℕ := n - 2 * r.1
      have hd0 : n + 1 - 2 * r.1 = d0 + 1 := by dsimp [d0]; omega
      have hbh_succ : gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (R.b (n + 1 - 2 * (r.1 + j.1) + 2 * j.1) (S.h (n + 1 - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))) = gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)) - S.i (n + 1 - 2 * r.1) (S.p (n + 1 - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))) - gradedCast k (obj := R.obj) hd0.symm (S.h d0 (R.b d0 (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = d0 + 1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) := by
        have h_all : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), gradedCast k (obj := R.obj) hab (R.b a (S.h a u)) =
              R.b b (S.h b (gradedCast k (obj := R.obj) hab u)) := by
          intro a b hab u; subst hab; rfl
        rw [h_all (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1)]
        have hstep : ∀ {a b : ℕ} (hab : a = b + 1) (u : R.obj a), R.b a (S.h a u) =
              u - S.i a (S.p a u) - gradedCast k (obj := R.obj) hab.symm (S.h b (R.b b (gradedCast k (obj := R.obj) hab u))) := by
          intro a b hab u; subst hab
          have hhom := LinearMap.congr_fun (S.homotopy_succ b) u
          simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply] at hhom
          simpa only [z150] using eq_sub_of_add_eq hhom.symm
        have hs := hstep hd0 (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))
        rw [z140] at hs
        exact hs
      have h_rfl : ∀ {a : ℕ} (ha : a = a) (y : R.obj a), gradedCast k (obj := R.obj) ha y = y := fun _ _ => rfl
      rw [h_rfl, hbh_succ, smul_sub, smul_sub]
      clear hbh_succ h_rfl
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]
        have hjlt : r.1 + 0 < n / 2 + 1 := by omega
        simp only [hjlt, dite_true, lt_irrefl, dite_false, sub_zero, pow_zero, one_smul, BhPow, LinearMap.id_apply]
        congr 2
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hj_eq : j = ⟨m + 1, by omega⟩ := Fin.ext hm
        rw [hj_eq]
        have hpos : 0 < m + 1 := Nat.succ_pos m
        simp only [hpos, dite_true, add_sub_cancel]
        have hpow_neg : (-1 : k) ^ (m + 1) = - ((-1 : k) ^ m) := by rw [pow_succ, mul_neg_one]
        have hsub_m : ∀ {a b : ℕ} (hab : a = b) (hc1 : n - 2 * (r.1 + a) + 2 * a + 1 = n + 1 - 2 * r.1) (hc2 : n - 2 * (r.1 + b) + 2 * b + 1 = n + 1 - 2 * r.1) (hd1 : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + a)) (hd2 : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + b)) (y : R.obj (n + 1 - 2 * (r.1 + (m + 1)) + 1)), gradedCast k (obj := R.obj) hc1 (S.h (n - 2 * (r.1 + a) + 2 * a) (S.BhPow a (n - 2 * (r.1 + a)) (gradedCast k (obj := R.obj) hd1 y))) = gradedCast k (obj := R.obj) hc2 (S.h (n - 2 * (r.1 + b) + 2 * b) (S.BhPow b (n - 2 * (r.1 + b)) (gradedCast k (obj := R.obj) hd2 y))) := by
          intro a b hab _ _ _ _ y; subst hab; rfl
        have hsub_m2 : ∀ {a b : ℕ} (hab : a = b) (hc1 : n + 1 - 2 * (r.1 + (m + 1)) + 2 * a = n + 1 - 2 * (r.1 + 1)) (hc2 : n + 1 - 2 * (r.1 + (m + 1)) + 2 * b = n + 1 - 2 * (r.1 + 1)) (y : R.obj (n + 1 - 2 * (r.1 + (m + 1)))), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n + 1 - 2 * (r.1 + (m + 1))) y) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n + 1 - 2 * (r.1 + (m + 1))) y) := by
          intro a b hab _ _ y; subst hab; rfl
        rw [hsub_m (add_sub_cancel m 1) (by omega) (by omega) (by omega) (by omega), hsub_m2 (add_sub_cancel m 1) (by omega) (by omega)]
        have hBhCast : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), S.BhPow (m + 1) b (gradedCast k (obj := R.obj) hab u) = gradedCast k (obj := R.obj) (by omega : a + 2 * (m + 1) = b + 2 * (m + 1)) (S.BhPow (m + 1) a u) := by
          intro a b hab u; subst hab; rfl
        have hBhCastM : ∀ {a b : ℕ} (hab : a = b) (u : R.obj a), S.BhPow m b (gradedCast k (obj := R.obj) hab u) = gradedCast k (obj := R.obj) (by omega : a + 2 * m = b + 2 * m) (S.BhPow m a u) := by
          intro a b hab u; subst hab; rfl
        by_cases hjlt : r.1 + (m + 1) < n / 2 + 1
        · simp only [hjlt, dite_true]
          let d : ℕ := n - 2 * (r.1 + (m + 1))
          have hd : n + 1 - 2 * (r.1 + (m + 1)) = d + 1 := by dsimp [d]; omega
          have hdm : d0 = d + 2 * m + 2 := by dsimp [d, d0]; omega
          let x' : R.obj (d + 1) := gradedCast k (obj := R.obj) hd (x ⟨r.1 + (m + 1), by omega⟩)
          have hmain := S.b_comp_BhPow_succ m d x'
          have hrb_eq :
              R.b d0 (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 2 * (m + 1) = d0 + 1) (S.BhPow (m + 1) (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))) =
              gradedCast k (obj := R.obj) hdm.symm (R.b (d + 2 * m + 2) (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * (m + 1) = d + 2 * m + 3) (S.BhPow (m + 1) (d + 1) x'))) := by
            rw [hcast_b hdm.symm (n + 1 - 2 * (r.1 + (m + 1)) + 2 * (m + 1)) (by omega) (by omega)]
            congr 1; dsimp [x']; rw [hBhCast hd, z140]
          rw [hrb_eq, hmain]
          simp only [map_add, map_neg, smul_add, smul_neg]
          have ht1 : gradedCast k (obj := R.obj) hd0.symm (S.h d0 (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : d + 2 + 2 * m = d + 2 * m + 2) (S.BhPow m (d + 2) (R.B (d + 1) x'))))) = gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + m) + 2 * m + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + m) + 2 * m) (S.BhPow m (n - 2 * (r.1 + m)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + m)) (R.B (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
            dsimp [x']
            rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B hd, hBhCastM, hBhCastM, z140, z140, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z83 (obj1 := R.obj) (obj2 := R.obj) S.h]
            simp only [z140]
          have ht2 : gradedCast k (obj := R.obj) hd0.symm (S.h d0 (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : d + 1 + 2 * m + 1 = d + 2 * m + 2) (R.B (d + 1 + 2 * m) (S.i (d + 1 + 2 * m) (S.p (d + 1 + 2 * m) (S.BhPow m (d + 1) x'))))))) = gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                            n + 1 - 2 * (r.1 + (m + 1)) + 2 * m = n + 1 - 2 * (r.1 + 1)) (S.BhPow m (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))))) := by
            dsimp [x']
            rw [hBhCastM hd, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z140, z140, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z140, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z140]
          have ht3 : gradedCast k (obj := R.obj) hd0.symm (S.h d0 (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : d + 2 * (m + 1) = d + 2 * m + 2) (S.BhPow (m + 1) d (R.b d x'))))) = gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (m + 1)) + 2 * (m + 1) + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + (m + 1)) + 2 * (m + 1)) (S.BhPow (m + 1) (n - 2 * (r.1 + (m + 1))) (R.b (n - 2 * (r.1 + (m + 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) = n - 2 * (r.1 + (m + 1)) + 1) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
            rw [z140, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z140]
          rw [ht1, ht2, ht3, hpow_neg]
          simp only [neg_smul, neg_neg]
          abel
        · simp only [hjlt, dite_false, sub_zero]
          have hd0' : n + 1 - 2 * (r.1 + (m + 1)) = 0 := by omega
          have hdm : d0 = 2 * m + 1 := by dsimp [d0]; omega
          let x' : R.obj 0 := gradedCast k (obj := R.obj) hd0' (x ⟨r.1 + (m + 1), by omega⟩)
          have hmain := S.b_comp_BhPow_zero m x'
          have hrb_eq :
              R.b d0 (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 2 * (m + 1) = d0 + 1) (S.BhPow (m + 1) (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))) =
              gradedCast k (obj := R.obj) hdm.symm (R.b (2 * m + 1) (gradedCast k (obj := R.obj) (by omega : 0 + 2 * (m + 1) = 2 * m + 2) (S.BhPow (m + 1) 0 x'))) := by
            rw [hcast_b hdm.symm (n + 1 - 2 * (r.1 + (m + 1)) + 2 * (m + 1)) (by omega) (by omega)]
            congr 1; dsimp [x']; rw [hBhCast hd0', z140]
          rw [hrb_eq, hmain]
          simp only [map_add, map_neg, smul_add, smul_neg]
          have ht1 : gradedCast k (obj := R.obj) hd0.symm (S.h d0 (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : 1 + 2 * m = 2 * m + 1) (S.BhPow m 1 (R.B 0 x'))))) = gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + m) + 2 * m + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + m) + 2 * m) (S.BhPow m (n - 2 * (r.1 + m)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + (m + 1)) + 1 = n - 2 * (r.1 + m)) (R.B (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))) := by
            dsimp [x']
            rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B hd0', hBhCastM, hBhCastM, z140, z140, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z83 (obj1 := R.obj) (obj2 := R.obj) S.h]
            simp only [z140]
          have ht2 : gradedCast k (obj := R.obj) hd0.symm (S.h d0 (gradedCast k (obj := R.obj) hdm.symm (gradedCast k (obj := R.obj) (by omega : 0 + 2 * m + 1 = 2 * m + 1) (R.B (0 + 2 * m) (S.i (0 + 2 * m) (S.p (0 + 2 * m) (S.BhPow m 0 x'))))))) = gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                            n + 1 - 2 * (r.1 + (m + 1)) + 2 * m = n + 1 - 2 * (r.1 + 1)) (S.BhPow m (n + 1 - 2 * (r.1 + (m + 1))) (x ⟨r.1 + (m + 1), by omega⟩))))))) := by
            dsimp [x']
            rw [hBhCastM hd0', z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z140, z140, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z140, z121 (obj1 := R.obj) (obj2 := L.obj) S.p, z121 (obj1 := L.obj) (obj2 := R.obj) S.i, z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z83 (obj1 := R.obj) (obj2 := R.obj) S.h, z140]
          rw [ht1, ht2, hpow_neg]
          simp only [neg_smul, neg_neg]
          abel
  simp_rw [hterm, Finset.sum_sub_distrib]
  have htele : (∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))) + (if h : r.1 + 1 < (n + 1 + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 + 1 - 2 * (r.1 + 1) + 1 = n + 1 - 2 * r.1) (R.B (n + 1 + 1 - 2 * (r.1 + 1)) (if hr' : r.1 + 1 < (n + 1) / 2 + 1 then ∑ j : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega :
                      n + 1 - 2 * (r.1 + 1 + j.1) + 2 * j.1 + 1 = n + 1 + 1 - 2 * (r.1 + 1)) (S.h (n + 1 - 2 * (r.1 + 1 + j.1) + 2 * j.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + 1 + j.1)) (x ⟨r.1 + 1 + j.1, by omega⟩)))
            else 0))
      else 0) = x r := by
    by_cases hr1 : r.1 + 1 < (n + 1) / 2 + 1
    · have hr1' : r.1 + 1 < (n + 1 + 1) / 2 + 1 := by omega
      simp only [hr1', hr1, dite_true, map_sum, map_smul]
      have hsplit0 : (∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))) =
          x r + ∑ m : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ (m.1 + 1)) • gradedCast k (obj := R.obj) (by omega :
                  n + 1 - 2 * (r.1 + 1 + m.1) + 2 * (m.1 + 1) = n + 1 - 2 * r.1)
                (S.BhPow (m.1 + 1) (n + 1 - 2 * (r.1 + 1 + m.1)) (x ⟨r.1 + 1 + m.1, by omega⟩)) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin ((n + 1) / 2 + 1 - r.1)))]
        congr 1
        · simp only [pow_zero, one_smul, BhPow, LinearMap.id_apply, Nat.add_zero, Nat.mul_zero, z150]
        · refine (Finset.sum_bij (fun m _ => ⟨m.1 + 1, by omega⟩) ?_ ?_ ?_ ?_).symm
          · intro m _
            simp only [Finset.mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff]
            omega
          · intro m1 _ m2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro j hj
            simp only [Finset.mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff] at hj
            exact ⟨⟨j.1 - 1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro m _
            have h1 : r.1 + (m.1 + 1) = r.1 + 1 + m.1 := by omega
            have heq : ∀ {a b : ℕ} (hab : a = b) (ha : a < (n + 1) / 2 + 1) (hb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 2 * (m.1 + 1) = n + 1 - 2 * r.1) (hcb : n + 1 - 2 * b + 2 * (m.1 + 1) = n + 1 - 2 * r.1), gradedCast k (obj := R.obj) hca (S.BhPow (m.1 + 1) (n + 1 - 2 * a) (x ⟨a, ha⟩)) = gradedCast k (obj := R.obj) hcb (S.BhPow (m.1 + 1) (n + 1 - 2 * b) (x ⟨b, hb⟩)) := by
              intro a b hab _ _ _ _; subst hab; rfl
            rw [heq h1 _ (by omega) _ (by omega)]
      rw [hsplit0, add_assoc]
      suffices hcancel : (∑ m : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ (m.1 + 1)) • gradedCast k (obj := R.obj) (by omega :
                  n + 1 - 2 * (r.1 + 1 + m.1) + 2 * (m.1 + 1) = n + 1 - 2 * r.1) (S.BhPow (m.1 + 1) (n + 1 - 2 * (r.1 + 1 + m.1)) (x ⟨r.1 + 1 + m.1, by omega⟩))) + (∑ m : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ m.1) • gradedCast k (obj := R.obj) (by omega : n + 1 + 1 - 2 * (r.1 + 1) + 1 = n + 1 - 2 * r.1) (R.B (n + 1 + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                      n + 1 - 2 * (r.1 + 1 + m.1) + 2 * m.1 + 1 = n + 1 + 1 - 2 * (r.1 + 1)) (S.h (n + 1 - 2 * (r.1 + 1 + m.1) + 2 * m.1) (S.BhPow m.1 (n + 1 - 2 * (r.1 + 1 + m.1)) (x ⟨r.1 + 1 + m.1, by omega⟩)))))) = 0 by
        rw [hcancel, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [z83 (obj1 := R.obj) (obj2 := R.obj) R.B, z140]
      simp only [BhPow, BhStep, LinearMap.comp_apply, z140]
      rw [pow_succ, mul_smul, neg_one_smul, smul_neg, neg_add_cancel]
    · have h1 : (n + 1) / 2 + 1 - r.1 = 1 := by omega
      have h0 : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), j = ⟨0, by omega⟩ := fun j =>
        Fin.ext (by omega)
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [pow_zero, one_smul, BhPow, LinearMap.id_apply, Nat.add_zero, Nat.mul_zero, z150, hr1, dite_false]
        split_ifs <;> simp only [map_zero, add_zero]
      · intro j _ hj; exact absurd (h0 j) hj
      · intro h; exact absurd (mem_univ _) h
  have hHdx : (if hr : r.1 < n / 2 + 1 then ∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)) +
                    if h : r.1 + j.1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1 + 1) + 1 = n - 2 * (r.1 + j.1)) (R.B (n + 1 - 2 * (r.1 + j.1 + 1)) (x ⟨r.1 + j.1 + 1, h⟩))
                    else 0)))
      else 0) =
      (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj : r.1 + j.1 < n / 2 + 1 then ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)))))
        else 0) + (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1)) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))
        else 0) := by
    by_cases hr : r.1 < n / 2 + 1
    · simp only [hr, dite_true]
      have hsplit : (∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)) +
                      if h : r.1 + j.1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1 + 1) + 1 = n - 2 * (r.1 + j.1)) (R.B (n + 1 - 2 * (r.1 + j.1 + 1)) (x ⟨r.1 + j.1 + 1, h⟩))
                      else 0)))) =
          (∑ j : Fin (n / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (R.b (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) = n - 2 * (r.1 + j.1) + 1) (x ⟨r.1 + j.1, by omega⟩)))))) + (∑ j : Fin (n / 2 + 1 - r.1),
            if h : r.1 + j.1 + 1 < (n + 1) / 2 + 1 then ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + j.1) + 2 * j.1 + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + j.1) + 2 * j.1) (S.BhPow j.1 (n - 2 * (r.1 + j.1)) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1 + 1) + 1 = n - 2 * (r.1 + j.1)) (R.B (n + 1 - 2 * (r.1 + j.1 + 1)) (x ⟨r.1 + j.1 + 1, h⟩)))))
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [map_add, map_add, map_add, smul_add]
        congr 1
        split_ifs
        · rfl
        · simp only [map_zero, smul_zero]
      rw [hsplit]
      congr 1
      · refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
        · intro j _ _; exact mem_univ _
        · intro j1 _ _ j2 _ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j _ hne
          by_cases hj : r.1 + j.1 < n / 2 + 1
          · exact ⟨⟨j.1, by omega⟩, mem_univ _, by simpa [hj] using hne, Fin.ext rfl⟩
          · simp [hj] at hne
        · intro j _ _; have hj2 := j.2; simp [show r.1 + j.1 < n / 2 + 1 by omega]
      · refine Finset.sum_bij_ne_zero (fun j _ hne => ⟨j.1 + 1, by by_contra hc; simp [show ¬ (r.1 + j.1 + 1 < (n + 1) / 2 + 1) by omega] at hne⟩) ?_ ?_ ?_ ?_
        · intro j _ _; exact mem_univ _
        · intro j1 _ _ j2 _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j _ hne
          by_cases hj0 : 0 < j.1
          · refine ⟨⟨j.1 - 1, by omega⟩, mem_univ _, ?_, Fin.ext (by dsimp; omega)⟩
            intro hz; apply hne
            simp only [hj0, dite_true]
            have h1 : r.1 + (j.1 - 1) + 1 = r.1 + j.1 := by omega
            have hlt : r.1 + (j.1 - 1) + 1 < (n + 1) / 2 + 1 := by omega
            simp only [hlt, dite_true] at hz
            have heq : ∀ {a b : ℕ} (hab : a = b) (ha : a < (n + 1) / 2 + 1) (hb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 1 = n - 2 * (r.1 + (j.1 - 1))) (hcb : n + 1 - 2 * b + 1 = n - 2 * (r.1 + (j.1 - 1))), gradedCast k (obj := R.obj) hca (R.B (n + 1 - 2 * a) (x ⟨a, ha⟩)) = gradedCast k (obj := R.obj) hcb (R.B (n + 1 - 2 * b) (x ⟨b, hb⟩)) := by
              intro a b hab _ _ _ _; subst hab; rfl
            rw [heq h1 _ (by omega) _ (by omega)] at hz
            exact hz
          · simp [hj0] at hne
        · intro j _ hne
          have hlt : r.1 + j.1 + 1 < (n + 1) / 2 + 1 := by
            by_contra hc; simp [hc] at hne
          simp only [hlt, dite_true, Nat.succ_pos, add_sub_cancel]
          have h1 : r.1 + (j.1 + 1) = r.1 + j.1 + 1 := by omega
          have heq : ∀ {a b : ℕ} (hab : a = b) (ha : a < (n + 1) / 2 + 1) (hb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 1 = n - 2 * (r.1 + j.1)) (hcb : n + 1 - 2 * b + 1 = n - 2 * (r.1 + j.1)), gradedCast k (obj := R.obj) hca (R.B (n + 1 - 2 * a) (x ⟨a, ha⟩)) = gradedCast k (obj := R.obj) hcb (R.B (n + 1 - 2 * b) (x ⟨b, hb⟩)) := by
            intro a b hab _ _ _ _; subst hab; rfl
          rw [heq h1.symm _ (by omega) _ (by omega)]
          have hm_h : ∀ {a b : ℕ} (hab : a = b) (hc1 : n - 2 * (r.1 + a) + 2 * a + 1 = n + 1 - 2 * r.1) (hc2 : n - 2 * (r.1 + b) + 2 * b + 1 = n + 1 - 2 * r.1) (hd1 : n + 1 - 2 * (r.1 + (j.1 + 1)) + 1 = n - 2 * (r.1 + a)) (hd2 : n + 1 - 2 * (r.1 + (j.1 + 1)) + 1 = n - 2 * (r.1 + b)) (y : R.obj (n + 1 - 2 * (r.1 + (j.1 + 1)) + 1)), gradedCast k (obj := R.obj) hc1 (S.h (n - 2 * (r.1 + a) + 2 * a) (S.BhPow a (n - 2 * (r.1 + a)) (gradedCast k (obj := R.obj) hd1 y))) = gradedCast k (obj := R.obj) hc2 (S.h (n - 2 * (r.1 + b) + 2 * b) (S.BhPow b (n - 2 * (r.1 + b)) (gradedCast k (obj := R.obj) hd2 y))) := by
            intro a b hab _ _ _ _ y; subst hab; rfl
          rw [hm_h (add_sub_cancel j.1 1).symm (by omega) (by omega) (by omega) (by omega)]
    · simp only [hr, dite_false]
      have h1 : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), ¬ (r.1 + j.1 < n / 2 + 1) := fun j => by omega
      have h2 : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), ¬ (0 < j.1) := fun j => by omega
      simp [h1, h2]
  have hPsi2 : (if h : r.1 + 1 < (n + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (∑ j : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ j.1) • S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                          n + 1 - 2 * (r.1 + 1 + j.1) + 2 * j.1 = n + 1 - 2 * (r.1 + 1)) (S.BhPow j.1 (n + 1 - 2 * (r.1 + 1 + j.1)) (x ⟨r.1 + 1 + j.1, by omega⟩)))))))
      else 0) =
      ∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                          n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))))
        else 0 := by
    by_cases hr1 : r.1 + 1 < (n + 1) / 2 + 1
    · simp only [hr1, dite_true, map_sum, map_smul]
      refine Finset.sum_bij_ne_zero (fun m _ _ => ⟨m.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro m _ _; exact mem_univ _
      · intro m1 _ _ m2 _ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j _ hne
        by_cases hj0 : 0 < j.1
        · refine ⟨⟨j.1 - 1, by omega⟩, mem_univ _, ?_, Fin.ext (by dsimp; omega)⟩
          intro hz; apply hne
          simp only [hj0, dite_true]
          dsimp only at hz
          have h1 : r.1 + 1 + (j.1 - 1) = r.1 + j.1 := by omega
          have heq : ∀ {a b : ℕ} (hab : a = b) (ha : a < (n + 1) / 2 + 1) (hb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (hcb : n + 1 - 2 * b + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)), gradedCast k (obj := R.obj) hca (S.BhPow (j.1 - 1) (n + 1 - 2 * a) (x ⟨a, ha⟩)) = gradedCast k (obj := R.obj) hcb (S.BhPow (j.1 - 1) (n + 1 - 2 * b) (x ⟨b, hb⟩)) := by
            intro a b hab _ _ _ _; subst hab; rfl
          rw [heq h1 _ (by omega) _ (by omega)] at hz
          exact hz
        · simp [hj0] at hne
      · intro m _ _
        dsimp only
        simp only [Nat.succ_pos, dite_true, add_sub_cancel]
        have h1 : r.1 + 1 + m.1 = r.1 + (m.1 + 1) := by omega
        have heq : ∀ {a b : ℕ} (hab : a = b) (ha : a < (n + 1) / 2 + 1) (hb : b < (n + 1) / 2 + 1) (hca : n + 1 - 2 * a + 2 * m.1 = n + 1 - 2 * (r.1 + 1)) (hcb : n + 1 - 2 * b + 2 * m.1 = n + 1 - 2 * (r.1 + 1)), gradedCast k (obj := R.obj) hca (S.BhPow m.1 (n + 1 - 2 * a) (x ⟨a, ha⟩)) = gradedCast k (obj := R.obj) hcb (S.BhPow m.1 (n + 1 - 2 * b) (x ⟨b, hb⟩)) := by
          intro a b hab _ _ _ _; subst hab; rfl
        rw [heq h1 _ (by omega) _ (by omega)]
        have hm2 : ∀ {a b : ℕ} (hab : a = b) (hc1 : n + 1 - 2 * (r.1 + (m.1 + 1)) + 2 * a = n + 1 - 2 * (r.1 + 1)) (hc2 : n + 1 - 2 * (r.1 + (m.1 + 1)) + 2 * b = n + 1 - 2 * (r.1 + 1)) (y : R.obj (n + 1 - 2 * (r.1 + (m.1 + 1)))), gradedCast k (obj := R.obj) hc1 (S.BhPow a (n + 1 - 2 * (r.1 + (m.1 + 1))) y) = gradedCast k (obj := R.obj) hc2 (S.BhPow b (n + 1 - 2 * (r.1 + (m.1 + 1))) y) := by
          intro a b hab _ _ y; subst hab; rfl
        rw [hm2 (add_sub_cancel m.1 1).symm (by omega) (by omega)]
    · simp only [hr1, dite_false]
      have h0 : ∀ j : Fin ((n + 1) / 2 + 1 - r.1), ¬ (0 < j.1) := fun j => by omega
      simp [h0]
  have hdiff_split : (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1)) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                          n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))))
        else 0) =
      (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1) + 1 = n + 1 - 2 * r.1) (S.h (n - 2 * (r.1 + (j.1 - 1)) + 2 * (j.1 - 1)) (S.BhPow (j.1 - 1) (n - 2 * (r.1 + (j.1 - 1))) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 1 = n - 2 * (r.1 + (j.1 - 1))) (R.B (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))
        else 0) - (∑ j : Fin ((n + 1) / 2 + 1 - r.1),
        if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                          n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))))
        else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp only [sub_zero]
  simp only [map_sum, map_smul] at hPsi2
  rw [hdiff_split, hHdx, hPsi2]
  calc x r -
        ((∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.i (n + 1 - 2 * r.1) (S.p (n + 1 - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ∑ j : Fin ((n + 1) / 2 + 1 - r.1),
            if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                              n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))))
            else 0)
      = ((∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))) + (if h : r.1 + 1 < (n + 1 + 1) / 2 + 1 then gradedCast k (obj := R.obj) (by omega : n + 1 + 1 - 2 * (r.1 + 1) + 1 = n + 1 - 2 * r.1) (R.B (n + 1 + 1 - 2 * (r.1 + 1)) (if hr' : r.1 + 1 < (n + 1) / 2 + 1 then ∑ j : Fin ((n + 1) / 2 + 1 - (r.1 + 1)), ((-1 : k) ^ j.1) • gradedCast k (obj := R.obj) (by omega :
                          n + 1 - 2 * (r.1 + 1 + j.1) + 2 * j.1 + 1 = n + 1 + 1 - 2 * (r.1 + 1)) (S.h (n + 1 - 2 * (r.1 + 1 + j.1) + 2 * j.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + 1 + j.1)) (x ⟨r.1 + 1 + j.1, by omega⟩)))
                else 0))
          else 0)) - ((∑ j : Fin ((n + 1) / 2 + 1 - r.1), ((-1 : k) ^ j.1) • S.i (n + 1 - 2 * r.1) (S.p (n + 1 - 2 * r.1) (gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + j.1) + 2 * j.1 = n + 1 - 2 * r.1) (S.BhPow j.1 (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩))))) - ∑ j : Fin ((n + 1) / 2 + 1 - r.1),
            if hj0 : 0 < j.1 then ((-1 : k) ^ (j.1 - 1)) • gradedCast k (obj := R.obj) (by omega : n + 1 - 2 * (r.1 + 1) + 1 + 1 = n + 1 - 2 * r.1) (S.h (n + 1 - 2 * (r.1 + 1) + 1) (R.B (n + 1 - 2 * (r.1 + 1)) (S.i (n + 1 - 2 * (r.1 + 1)) (S.p (n + 1 - 2 * (r.1 + 1)) (gradedCast k (obj := R.obj) (by omega :
                              n + 1 - 2 * (r.1 + j.1) + 2 * (j.1 - 1) = n + 1 - 2 * (r.1 + 1)) (S.BhPow (j.1 - 1) (n + 1 - 2 * (r.1 + j.1)) (x ⟨r.1 + j.1, by omega⟩)))))))
            else 0) := by rw [htele]
    _ = _ := by abel
lemma phiChainMap_isQuasiIso : S.phiChainMap.IsQuasiIso k := by
  intro n
  refine ⟨?_, ?_⟩
  ·
    intro q1 q2 hq
    refine Quotient.inductionOn q1 (fun z1 hq => ?_) hq
    refine Quotient.inductionOn q2 (fun z2 hq => ?_) hq
    have hpsi : S.psiChainMap.inducedHomology k n (S.phiChainMap.inducedHomology k n (Submodule.Quotient.mk z1)) =
      S.psiChainMap.inducedHomology k n (S.phiChainMap.inducedHomology k n (Submodule.Quotient.mk z2)) :=
      congrArg (S.psiChainMap.inducedHomology k n) hq
    have hinv : ∀ z : cycles k (totB k R) n, S.psiChainMap.inducedHomology k n (S.phiChainMap.inducedHomology k n (Submodule.Quotient.mk z)) = Submodule.Quotient.mk z := by
      intro z
      change Submodule.Quotient.mk (⟨S.psiMap n (S.phiMap n z.1), _⟩ : cycles k (totB k R) n) = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      cases n with
      | zero =>
        refine ⟨- S.hTilde 0 z.1, ?_⟩
        change (totB k R).d 0 (- S.hTilde 0 z.1) = S.psiMap 0 (S.phiMap 0 z.1) - z.1
        rw [map_neg, ← S.id_sub_psi_phi_zero z.1, neg_sub]
      | succ m =>
        have hz : (totB k R).d m z.1 = 0 := z.2
        refine ⟨- S.hTilde (m + 1) z.1, ?_⟩
        change (totB k R).d (m + 1) (- S.hTilde (m + 1) z.1) =
          S.psiMap (m + 1) (S.phiMap (m + 1) z.1) - z.1
        have h := S.id_sub_psi_phi_succ m z.1
        rw [hz, map_zero, add_zero] at h
        rw [map_neg, ← h, neg_sub]
    rw [hinv z1, hinv z2] at hpsi
    exact hpsi
  ·
    intro q
    refine Quotient.inductionOn q (fun z => ?_)
    refine ⟨S.psiChainMap.inducedHomology k n (Submodule.Quotient.mk z), ?_⟩
    change Submodule.Quotient.mk (⟨S.phiMap n (S.psiMap n z.1), _⟩ : cycles k (totB k L) n) = Submodule.Quotient.mk z
    congr 1
    exact Subtype.ext (S.phi_comp_psi n z.1)
lemma z144 (C : PreMixedComplex k) (n : ℕ) (x : C.obj n) (r : Fin (n / 2 + 1)) :
    totBIncl0 k C n x r =
      if h : r.1 = 0 then gradedCast k (obj := C.obj) (by omega) x else 0 := rfl
lemma phiChainMap_incl0 (n : ℕ) (x : R.obj n) :
    S.phiChainMap.f n (totBIncl0 k R n x) ⟨0, Nat.zero_lt_succ _⟩ = S.p n x := by
  simp only [phiChainMap, z156, z144, Nat.zero_add, Nat.sub_zero, Nat.mul_zero]
  rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
  · simp only [pow_zero, one_smul, BhPow, LinearMap.id_apply, Nat.add_zero, Nat.mul_zero, dite_true, z150]
  · intro j _ hj
    have hjne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp only [hjne, dite_false, map_zero, smul_zero]
  · intro h; exact absurd (mem_univ _) h
end z171
end HPL
section SimplicialEZ
variable (k : Type u) [CommRing k]
structure z132 where
  obj : ℕ → Type u
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module k (obj n)]
  d : ∀ n, Fin (n + 2) → obj (n + 1) →ₗ[k] obj n
  s : ∀ n, Fin (n + 1) → obj n →ₗ[k] obj (n + 1)
  d_d : ∀ n (i j : Fin (n + 2)), i.1 ≤ j.1 → (d n i).comp (d (n + 1) j.succ) = (d n j).comp (d (n + 1) ⟨i.1, by omega⟩)
  s_s : ∀ n (i j : Fin (n + 1)), i.1 ≤ j.1 → (s (n + 1) j.succ).comp (s n i) = (s (n + 1) ⟨i.1, by omega⟩).comp (s n j)
  d_s_lt : ∀ n (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.1 < j.1), (d (n + 1) i).comp (s (n + 1) j) = (s n ⟨j.1 - 1, by omega⟩).comp (d n ⟨i.1, by omega⟩)
  d_s_eq : ∀ n (i : Fin (n + 2)) (j : Fin (n + 1)), i.1 = j.1 ∨ i.1 = j.1 + 1 → (d n i).comp (s n j) = LinearMap.id
  d_s_gt : ∀ n (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : j.1 + 1 < i.1), (d (n + 1) i).comp (s (n + 1) j) = (s n ⟨j.1, by omega⟩).comp (d n ⟨i.1 - 1, by omega⟩)
instance (M : z132 k) (n : ℕ) : AddCommGroup (M.obj n) := M.addCommGroup n
instance (M : z132 k) (n : ℕ) : Module k (M.obj n) := M.module n
def z133 (M : z132 k) (r : ℕ) :
    ∀ n : ℕ, Submodule k (M.obj (n + r))
  | 0 => ⊥
  | n + 1 =>
    ⨆ i : Fin (n + 1), LinearMap.range ((gradedCast k (obj := M.obj) (by omega : n + r + 1 = n + 1 + r)).comp (M.s (n + r) ⟨i.1 + r, by omega⟩))
lemma z118 {obj : ℕ → Type u} [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : obj a) :
    gradedCast k (obj := obj) h2 (gradedCast k (obj := obj) h1 x) = gradedCast k (obj := obj) (h1.trans h2) x := by
  subst h1; subst h2; rfl
lemma z124 {obj : ℕ → Type u} [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {a : ℕ} (h : a = a) (x : obj a) :
    gradedCast k (obj := obj) h x = x := rfl
lemma z103 (M N : z132 k) {a b : ℕ} (hab : a = b) (x : M.obj a) (y : N.obj a) : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) hab (x ⊗ₜ[k] y) = gradedCast k (obj := M.obj) hab x ⊗ₜ[k] gradedCast k (obj := N.obj) hab y := by
  subst hab; rfl
lemma z159 (M : z132 k) {a b : ℕ} (hab : a = b) (i : Fin (a + 2)) (j : Fin (b + 2)) (hij : i.1 = j.1) (x : M.obj (a + 1)) : M.d b j (gradedCast k (obj := M.obj) (by omega : a + 1 = b + 1) x) = gradedCast k (obj := M.obj) hab (M.d a i x) := by
  subst hab
  have : i = j := Fin.ext hij; subst this; rfl
lemma z155 (M : z132 k) {a b : ℕ} (hab : a = b) (i : Fin (a + 1)) (j : Fin (b + 1)) (hij : i.1 = j.1) (x : M.obj a) : M.s b j (gradedCast k (obj := M.obj) hab x) = gradedCast k (obj := M.obj) (by omega : a + 1 = b + 1) (M.s a i x) := by
  subst hab
  have : i = j := Fin.ext hij; subst this; rfl
lemma z123 (M N : z132 k) {a b : ℕ} (hab : a = b) (i : Fin (a + 2)) (j : Fin (b + 2)) (hij : i.1 = j.1) (z : M.obj (a + 1) ⊗[k] N.obj (a + 1)) : TensorProduct.map (M.d b j) (N.d b j) (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : a + 1 = b + 1) z) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) hab (TensorProduct.map (M.d a i) (N.d a i) z) := by
  subst hab
  have : i = j := Fin.ext hij; subst this; rfl
lemma z125 (M N : z132 k) {a b : ℕ} (hab : a = b) (i : Fin (a + 1)) (j : Fin (b + 1)) (hij : i.1 = j.1) (z : M.obj a ⊗[k] N.obj a) : TensorProduct.map (M.s b j) (N.s b j) (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) hab z) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : a + 1 = b + 1) (TensorProduct.map (M.s a i) (N.s a i) z) := by
  subst hab
  have : i = j := Fin.ext hij; subst this; rfl
def z169 (M : z132 k) (r n : ℕ) : M.obj (n + r + 1) →ₗ[k] M.obj (n + r) :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ i.1) • M.d (n + r) ⟨i.1 + r, by omega⟩
abbrev bRaw (M : z132 k) (n : ℕ) : M.obj (n + 1) →ₗ[k] M.obj n :=
  z169 k M 0 n
noncomputable def z154 (M N : z132 k) (r n : ℕ) : M.obj (n + r + 1) ⊗[k] N.obj (n + r + 1) →ₗ[k] M.obj (n + r) ⊗[k] N.obj (n + r) :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ i.1) • TensorProduct.map (M.d (n + r) ⟨i.1 + r, by omega⟩) (N.d (n + r) ⟨i.1 + r, by omega⟩)
lemma z115 (M N : z132 k) (r n : ℕ) (x : M.obj (n + r + 2) ⊗[k] N.obj (n + r + 2)) : z154 k M N r (n + 1) (gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + r + 2 = n + 1 + r + 1) x) = gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + r + 1 = n + 1 + r) (TensorProduct.map (M.d (n + r + 1) ⟨r, by omega⟩) (N.d (n + r + 1) ⟨r, by omega⟩) x - z154 k M N (r + 1) n x) := by
  simp only [z154, LinearMap.sum_apply, LinearMap.smul_apply, map_sub, map_sum, map_smul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)
  · exact z123 k M N (by omega : n + r + 1 = n + 1 + r) ⟨r, by omega⟩ ⟨0 + r, by omega⟩ (by simp) x
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    exact z123 k M N (by omega : n + r + 1 = n + 1 + r) ⟨i.1 + (r + 1), by omega⟩ ⟨i.1 + 1 + r, by omega⟩ (by dsimp; omega) x
lemma z158 (M : z132 k) (n : ℕ) : (bRaw k M n).comp (bRaw k M (n + 1)) = 0 := by
  ext x
  simp only [bRaw, z169, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_sum, map_smul, Finset.smul_sum, Nat.add_zero]
  have hsplit : (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), ((-1 : k) ^ j.1) • (((-1 : k) ^ i.1) • M.d n i (M.d (n + 1) j x))) = (∑ p : Fin (n + 2) × Fin (n + 3),
        if p.1.1 < p.2.1 then ((-1 : k) ^ (p.1.1 + p.2.1)) • M.d n p.1 (M.d (n + 1) p.2 x)
        else 0) + (∑ p : Fin (n + 2) × Fin (n + 3),
        if p.1.1 < p.2.1 then 0
        else ((-1 : k) ^ (p.1.1 + p.2.1)) • M.d n p.1 (M.d (n + 1) p.2 x)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun p _ => ?_
    rw [smul_smul, ← pow_add, add_comm p.2.1 p.1.1]
    split_ifs <;> simp
  rw [hsplit]
  have hbij : (∑ p : Fin (n + 2) × Fin (n + 3),
        if p.1.1 < p.2.1 then ((-1 : k) ^ (p.1.1 + p.2.1)) • M.d n p.1 (M.d (n + 1) p.2 x)
        else 0) =
      - (∑ p : Fin (n + 2) × Fin (n + 3),
        if p.1.1 < p.2.1 then 0
        else ((-1 : k) ^ (p.1.1 + p.2.1)) • M.d n p.1 (M.d (n + 1) p.2 x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun p _ hp =>
        have hlt : p.1.1 < p.2.1 := by by_contra hc; simp [hc] at hp
        (⟨p.2.1 - 1, by omega⟩, ⟨p.1.1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _ _; exact mem_univ _
    · intro p1 _ hp1 p2 _ hp2 heq
      have hlt1 : p1.1.1 < p1.2.1 := by by_contra hc; simp [hc] at hp1
      have hlt2 : p2.1.1 < p2.2.1 := by by_contra hc; simp [hc] at hp2
      have hfst := congrArg (fun q : Fin (n + 2) × Fin (n + 3) => q.1.1) heq
      have hsnd := congrArg (fun q : Fin (n + 2) × Fin (n + 3) => q.2.1) heq
      dsimp at hfst hsnd
      exact Prod.ext (Fin.ext hsnd) (Fin.ext (by omega))
    · intro q _ hq
      have hge : ¬ (q.1.1 < q.2.1) := by by_contra hc; simp [hc] at hq
      refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 + 1, by omega⟩), mem_univ _, ?_, ?_⟩
      · intro hz; apply hq
        have hlt : q.2.1 < q.1.1 + 1 := by omega
        simp only [hlt, ite_true] at hz
        simp only [hge, ite_false]
        have hle : (⟨q.2.1, by omega⟩ : Fin (n + 2)).1 ≤ q.1.1 := by dsimp; omega
        have hdd := LinearMap.congr_fun (M.d_d n ⟨q.2.1, by omega⟩ q.1 hle) x
        simp only [LinearMap.comp_apply] at hdd
        have hq2 : (⟨q.2.1, by omega⟩ : Fin (n + 3)) = q.2 := Fin.ext rfl
        have hq1 : q.1.succ = (⟨q.1.1 + 1, by omega⟩ : Fin (n + 3)) := Fin.ext rfl
        rw [hq1, hq2] at hdd
        rw [hdd] at hz
        have hpow : (-1 : k) ^ (q.2.1 + (q.1.1 + 1)) = - ((-1 : k) ^ (q.1.1 + q.2.1)) := by
          rw [show q.2.1 + (q.1.1 + 1) = (q.1.1 + q.2.1) + 1 by omega, pow_succ, mul_neg_one]
        rw [hpow, neg_smul] at hz
        exact hz
      · exact Prod.ext (Fin.ext (by simp)) (Fin.ext rfl)
    · intro p _ hp
      have hlt : p.1.1 < p.2.1 := by by_contra hc; simp [hc] at hp
      have hge : ¬ (p.2.1 - 1 < p.1.1) := by omega
      simp only [hlt, ite_true, hge, ite_false]
      have hle : p.1.1 ≤ (⟨p.2.1 - 1, by omega⟩ : Fin (n + 2)).1 := by dsimp; omega
      have hdd := LinearMap.congr_fun (M.d_d n p.1 ⟨p.2.1 - 1, by omega⟩ hle) x
      simp only [LinearMap.comp_apply] at hdd
      have hp2 : (⟨p.2.1 - 1, by omega⟩ : Fin (n + 2)).succ = p.2 := Fin.ext (by dsimp; omega)
      rw [hp2] at hdd
      have hpow : (-1 : k) ^ (p.1.1 + p.2.1) = - ((-1 : k) ^ (p.2.1 - 1 + p.1.1)) := by
        rw [show p.1.1 + p.2.1 = (p.2.1 - 1 + p.1.1) + 1 by omega, pow_succ, mul_neg_one]
      have hfin : ((-1 : k) ^ (p.1.1 + p.2.1)) • M.d n p.1 (M.d (n + 1) p.2 x) =
          - (((-1 : k) ^ (p.2.1 - 1 + p.1.1)) • M.d n ⟨p.2.1 - 1, by omega⟩ (M.d (n + 1) ⟨p.1.1, by omega⟩ x)) := by
        rw [hpow, neg_smul, hdd]
      exact hfin
  rw [hbij, neg_add_cancel]
def z127 (M : z132 k) (r : ℕ) :
    ∀ (n p : ℕ), p ≤ n → M.obj (n + r) →ₗ[k] M.obj (p + r)
  | 0, 0, _ => LinearMap.id
  | 0, _ + 1, h => absurd h (by omega)
  | m + 1, p, h =>
    if heq : p = m + 1 then gradedCast k (obj := M.obj) (by omega : m + 1 + r = p + r)
    else (z127 M r m p (by omega)).comp ((M.d (m + r) ⟨m + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + r + 1)))
def z120 (N : z132 k) (r : ℕ) :
    ∀ (n p : ℕ), p ≤ n → N.obj (n + r) →ₗ[k] N.obj (n - p + r)
  | _, 0, _ => LinearMap.id
  | 0, _ + 1, h => absurd h (by omega)
  | m + 1, p + 1, h =>
    (gradedCast k (obj := N.obj) (by omega : m - p + r = m + 1 - (p + 1) + r)).comp ((z120 N r m p (by omega)).comp ((N.d (m + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1))))
noncomputable def z148 (M N : z132 k) (r n : ℕ) (p : Fin (n + 1)) : M.obj (n + r) ⊗[k] N.obj (n + r) →ₗ[k] M.obj (p.1 + r) ⊗[k] N.obj (n - p.1 + r) :=
  TensorProduct.map (z127 k M r n p.1 (by omega)) (z120 k N r n p.1 (by omega))
noncomputable def z166 (M N : z132 k) :
    ∀ (r p q : ℕ), M.obj (p + r) ⊗[k] N.obj (q + r) →ₗ[k] M.obj (p + q + r) ⊗[k] N.obj (p + q + r)
  | _, 0, 0 => LinearMap.id
  | r, p + 1, 0 =>
    (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 0 + (r + 1) = (p + 1) + 0 + r)).comp ((z166 M N (r + 1) p 0).comp (TensorProduct.map (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1))) (N.s (0 + r) ⟨r, by omega⟩)))
  | r, 0, q + 1 =>
    (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : 0 + q + (r + 1) = 0 + (q + 1) + r)).comp ((z166 M N (r + 1) 0 q).comp (TensorProduct.map (M.s (0 + r) ⟨r, by omega⟩) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)))))
  | r, p + 1, q + 1 =>
    (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + (q + 1) + (r + 1) = (p + 1) + (q + 1) + r)).comp ((z166 M N (r + 1) p (q + 1)).comp (TensorProduct.map (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1))) (N.s (q + 1 + r) ⟨r, by omega⟩))) + ((-1 : k) ^ (p + 1)) • ((gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : (p + 1) + q + (r + 1) = (p + 1) + (q + 1) + r)).comp ((z166 M N (r + 1) (p + 1) q).comp (TensorProduct.map (M.s (p + 1 + r) ⟨r, by omega⟩) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1))))))
noncomputable def z164 (M N : z132 k) :
    ∀ (r n : ℕ), M.obj (n + r) ⊗[k] N.obj (n + r) →ₗ[k] M.obj (n + 1 + r) ⊗[k] N.obj (n + 1 + r)
  | _, 0 => 0
  | r, m + 1 =>
    - ((gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + 1 + (r + 1) = m + 1 + 1 + r)).comp ((z164 M N (r + 1) m).comp (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + 1 + r = m + (r + 1))))) - ∑ p : Fin (m + 1), (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : (p.1 + 1) + (m - p.1) + (r + 1) = m + 1 + 1 + r)).comp ((z166 k M N (r + 1) (p.1 + 1) (m - p.1)).comp ((TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1))).comp (M.s (p.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id).comp ((z148 k M N (r + 1) m p).comp (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + 1 + r = m + (r + 1))))))
lemma z109 (M N : z132 k) :
    ∀ (s r t p q : ℕ) (_ : p + q = s) (ht : t ≤ r), ∀ z : M.obj (p + (r + 1)) ⊗[k] N.obj (q + (r + 1)), TensorProduct.map (M.d (p + q + r) ⟨t, by omega⟩) (N.d (p + q + r) ⟨t, by omega⟩) (z166 k M N (r + 1) p q z) = z166 k M N r p q (TensorProduct.map (M.d (p + r) ⟨t, by omega⟩) (N.d (q + r) ⟨t, by omega⟩) z) := by
  intro s
  induction s with
  | zero =>
    intro r t p q hsum ht z
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq; simp [z166]
  | succ m ih =>
    intro r t p q hsum ht z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        simp only [z166, LinearMap.comp_apply, map_tmul]
        rw [z123 k M N (by omega : 0 + q + (r + 1) = 0 + (q + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
        rw [ih (r + 1) t 0 q (by omega) (by omega)]
        simp only [map_tmul]
        congr 2
        refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
        · have hds := LinearMap.congr_fun (M.d_s_lt (0 + r) ⟨t, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp; omega)) a
          simp only [LinearMap.comp_apply] at hds
          have hfin : (⟨r + 1 - 1, by omega⟩ : Fin (0 + r + 1)) = ⟨r, by omega⟩ := Fin.ext (by simp)
          rw [hfin] at hds
          exact hds
        · exact z159 k N (by omega : q + 1 + r = q + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl b
    | succ p =>
      cases q with
      | zero =>
        simp only [z166, LinearMap.comp_apply, map_tmul]
        rw [z123 k M N (by omega : p + 0 + (r + 1) = p + 1 + 0 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
        rw [ih (r + 1) t p 0 (by omega) (by omega)]
        simp only [map_tmul]
        congr 2
        refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
        · exact z159 k M (by omega : p + 1 + r = p + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl a
        · have hds := LinearMap.congr_fun (N.d_s_lt (0 + r) ⟨t, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp; omega)) b
          simp only [LinearMap.comp_apply] at hds
          have hfin : (⟨r + 1 - 1, by omega⟩ : Fin (0 + r + 1)) = ⟨r, by omega⟩ := Fin.ext (by simp)
          rw [hfin] at hds
          exact hds
      | succ q =>
        simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [z123 k M N (by omega : p + (q + 1) + (r + 1) = p + 1 + (q + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
          rw [ih (r + 1) t p (q + 1) (by omega) (by omega)]
          simp only [map_tmul]
          congr 2
          refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
          · exact z159 k M (by omega : p + 1 + r = p + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl a
          · have hds := LinearMap.congr_fun (N.d_s_lt (q + 1 + r) ⟨t, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp; omega)) b
            simp only [LinearMap.comp_apply] at hds
            have hfin : (⟨r + 1 - 1, by omega⟩ : Fin (q + 1 + r + 1)) = ⟨r, by omega⟩ := Fin.ext (by simp)
            rw [hfin] at hds
            exact hds
        · congr 1
          rw [z123 k M N (by omega : p + 1 + q + (r + 1) = p + 1 + (q + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
          rw [ih (r + 1) t (p + 1) q (by omega) (by omega)]
          simp only [map_tmul]
          congr 2
          refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
          · have hds := LinearMap.congr_fun (M.d_s_lt (p + 1 + r) ⟨t, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp; omega)) a
            simp only [LinearMap.comp_apply] at hds
            have hfin : (⟨r + 1 - 1, by omega⟩ : Fin (p + 1 + r + 1)) = ⟨r, by omega⟩ := Fin.ext (by simp)
            rw [hfin] at hds
            exact hds
          · exact z159 k N (by omega : q + 1 + r = q + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl b
lemma z105 (M N : z132 k) :
    ∀ (s r t p q : ℕ) (_ : p + q = s) (ht : t ≤ r), ∀ z : M.obj (p + r) ⊗[k] N.obj (q + r), TensorProduct.map (M.s (p + q + r) ⟨t, by omega⟩) (N.s (p + q + r) ⟨t, by omega⟩) (z166 k M N r p q z) = z166 k M N (r + 1) p q (TensorProduct.map (M.s (p + r) ⟨t, by omega⟩) (N.s (q + r) ⟨t, by omega⟩) z) := by
  intro s
  induction s with
  | zero =>
    intro r t p q hsum ht z
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq; simp [z166]
  | succ m ih =>
    intro r t p q hsum ht z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        simp only [z166, LinearMap.comp_apply, map_tmul]
        rw [z125 k M N (by omega : 0 + q + (r + 1) = 0 + (q + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
        rw [ih (r + 1) t 0 q (by omega) (by omega)]
        simp only [map_tmul]
        congr 2
        refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
        · exact (LinearMap.congr_fun (M.s_s (0 + r) ⟨t, by omega⟩ ⟨r, by omega⟩ ht) a).symm
        · exact z155 k N (by omega : q + 1 + r = q + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl b
    | succ p =>
      cases q with
      | zero =>
        simp only [z166, LinearMap.comp_apply, map_tmul]
        rw [z125 k M N (by omega : p + 0 + (r + 1) = p + 1 + 0 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
        rw [ih (r + 1) t p 0 (by omega) (by omega)]
        simp only [map_tmul]
        congr 2
        refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
        · exact z155 k M (by omega : p + 1 + r = p + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl a
        · exact (LinearMap.congr_fun (N.s_s (0 + r) ⟨t, by omega⟩ ⟨r, by omega⟩ ht) b).symm
      | succ q =>
        simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [z125 k M N (by omega : p + (q + 1) + (r + 1) = p + 1 + (q + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
          rw [ih (r + 1) t p (q + 1) (by omega) (by omega)]
          simp only [map_tmul]
          congr 2
          refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
          · exact z155 k M (by omega : p + 1 + r = p + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl a
          · exact (LinearMap.congr_fun (N.s_s (q + 1 + r) ⟨t, by omega⟩ ⟨r, by omega⟩ ht) b).symm
        · congr 1
          rw [z125 k M N (by omega : p + 1 + q + (r + 1) = p + 1 + (q + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
          rw [ih (r + 1) t (p + 1) q (by omega) (by omega)]
          simp only [map_tmul]
          congr 2
          refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
          · exact (LinearMap.congr_fun (M.s_s (p + 1 + r) ⟨t, by omega⟩ ⟨r, by omega⟩ ht) a).symm
          · exact z155 k N (by omega : q + 1 + r = q + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl b
def z165 (M : z132 k) (r p : ℕ) : M.obj (p + 1 + r) →ₗ[k] M.obj (p + r) :=
  ∑ j : Fin (p + 1), ((-1 : k) ^ j.1) • ((M.d (p + r) ⟨j.1 + (r + 1), by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1)))
lemma z30 (M : z132 k) (r p : ℕ) (x : M.obj (p + 1 + r)) : z169 k M r p (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) x) = M.d (p + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) x) - z165 k M r p x := by
  simp only [z169, z165, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)
  · exact congrArg (fun idx => M.d (p + r) idx _) (Fin.ext (by dsimp; omega))
  · refine sum_congr rfl fun j _ => ?_
    exact congrArg (fun idx => ((-1 : k) ^ j.1) • M.d (p + r) idx _) (Fin.ext (by dsimp; omega))
lemma z142 (M : z132 k) (r p : ℕ) (x : M.obj (p + 1 + 1 + r)) : z165 k M r (p + 1) x = gradedCast k (obj := M.obj) (by omega : p + (r + 1) = p + 1 + r) (z169 k M (r + 1) p (gradedCast k (obj := M.obj) (by omega : p + 1 + 1 + r = p + (r + 1) + 1) x)) := by
  simp only [z165, z169, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [← z159 k M (by omega : p + (r + 1) = p + 1 + r) ⟨j.1 + (r + 1), by omega⟩ ⟨j.1 + (r + 1), by omega⟩ rfl, z118]
lemma z116 (M : z132 k) (r p : ℕ) (x : M.obj (p + 1 + r)) : z169 k M (r + 1) p (gradedCast k (obj := M.obj) (by omega : p + 1 + r + 1 = p + (r + 1) + 1) (M.s (p + 1 + r) ⟨r, by omega⟩ x)) = gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) x - gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p x)) := by
  simp only [z169, z165, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)
  · rw [z159 k M (by omega : p + 1 + r = p + (r + 1)) ⟨r + 1, by omega⟩ ⟨0 + (r + 1), by omega⟩ (by simp)]
    have h1 := LinearMap.congr_fun (M.d_s_eq (p + 1 + r) ⟨r + 1, by omega⟩ ⟨r, by omega⟩ (Or.inr rfl)) x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [z159 k M (by omega : p + 1 + r = p + (r + 1)) ⟨j.1 + 1 + (r + 1), by omega⟩ ⟨j.1 + 1 + (r + 1), by omega⟩ rfl]
    have hgt := LinearMap.congr_fun (M.d_s_gt (p + r) ⟨j.1 + 1 + (r + 1), by omega⟩ ⟨r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) x)
    simp only [LinearMap.comp_apply] at hgt
    have hs := z155 k M (by omega : p + r + 1 = p + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) x)
    rw [z118, z124] at hs
    rw [hs, z159 k M (by omega : p + r + 1 = p + 1 + r) ⟨j.1 + 1 + (r + 1), by omega⟩ ⟨j.1 + 1 + (r + 1), by omega⟩ rfl, z118, hgt]
    congr 2; exact congrArg (fun idx => M.d (p + r) idx _) (Fin.ext (by dsimp; omega))
private lemma z101 (M N : z132 k) (m r p q : ℕ) (hsum : p + (q + 1) = m + 1) (a : M.obj (p + 1 + r)) (b : N.obj (q + 1 + r)) : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + (q + 1) + r = m + 1 + r) (z166 k M N r p (q + 1) (z165 k M r p a ⊗ₜ[k] b)) = (if hp : 0 < p then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p - 1 + (q + 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p - 1) (q + 1) (z169 k M (r + 1) (p - 1) (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p - 1 + (r + 1) + 1) a) ⊗ₜ[k] N.s (q + 1 + r) ⟨r, by omega⟩ b))
    else 0) + ((-1 : k) ^ p) • gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) := by
  cases p with
  | zero =>
    simp only [lt_irrefl, dite_false, zero_add, pow_zero, one_smul, z166, LinearMap.comp_apply, map_tmul, z118, z124]
  | succ p' =>
    simp only [Nat.succ_pos, dite_true, z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul, z118]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [z142]
    have hraw_eq : ∀ u (hu : u = p'), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p' + (q + 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p' (q + 1) (z169 k M (r + 1) p' (gradedCast k (obj := M.obj) (by omega : p' + 1 + 1 + r = p' + (r + 1) + 1) a) ⊗ₜ[k] N.s (q + 1 + r) ⟨r, by omega⟩ b)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : u + (q + 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) u (q + 1) (z169 k M (r + 1) u (gradedCast k (obj := M.obj) (by omega : p' + 1 + 1 + r = u + (r + 1) + 1) a) ⊗ₜ[k] N.s (q + 1 + r) ⟨r, by omega⟩ b)) := by
      rintro u rfl; rfl
    simpa only [z118, z124] using hraw_eq (p' + 1 - 1) (add_sub_cancel p' 1)
private lemma z92 (M N : z132 k) (m r p q : ℕ) (hsum : p + 1 + q = m + 1) (a : M.obj (p + 1 + r)) (b : N.obj (q + 1 + r)) : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + q + r = m + 1 + r) (z166 k M N r (p + 1) q (a ⊗ₜ[k] z165 k N r q b)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ (z165 k N r q b)))) + ((-1 : k) ^ (p + 1)) • (if hq : 0 < q then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + (q - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1) (q - 1) (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] z169 k N (r + 1) (q - 1) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q - 1 + (r + 1) + 1) b)))
      else 0) := by
  cases q with
  | zero =>
    simp only [lt_irrefl, dite_false, smul_zero, add_zero, z166, LinearMap.comp_apply, map_tmul, z118, z124]
  | succ q'' =>
    simp only [Nat.succ_pos, dite_true, z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul, z118]
    refine congrArg₂ (· + ·) rfl ?_
    congr 1
    rw [z142]
    have hraw_eq : ∀ u (hu : u = q''), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + q'' + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1) q'' (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] z169 k N (r + 1) q'' (gradedCast k (obj := N.obj) (by omega : q'' + 1 + 1 + r = q'' + (r + 1) + 1) b))) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + u + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1) u (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] z169 k N (r + 1) u (gradedCast k (obj := N.obj) (by omega : q'' + 1 + 1 + r = u + (r + 1) + 1) b))) := by
      rintro u rfl; rfl
    simpa only [z118, z124] using hraw_eq (q'' + 1 - 1) (add_sub_cancel q'' 1)
lemma z67 (M N : z132 k) :
    ∀ (s r p q : ℕ) (_ : p + q = s + 1), ∀ (a : M.obj (p + r)) (b : N.obj (q + r)), z154 k M N r s (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + r = s + r + 1) (z166 k M N r p q (a ⊗ₜ[k] b))) = (if hp : 0 < p then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : (p - 1) + q + r = s + r) (z166 k M N r (p - 1) q (z169 k M r (p - 1) (gradedCast k (obj := M.obj) (by omega : p + r = p - 1 + r + 1) a) ⊗ₜ[k] b))
        else 0) + (if hq : 0 < q then ((-1 : k) ^ p) • gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + (q - 1) + r = s + r) (z166 k M N r p (q - 1) (a ⊗ₜ[k] z169 k N r (q - 1) (gradedCast k (obj := N.obj) (by omega : q + r = q - 1 + r + 1) b)))
        else 0) := by
  intro s
  induction s with
  | zero =>
    intro r p q hsum a b
    have hcases : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.zero_lt_one, dite_true, lt_irrefl, dite_false, add_zero, z166, LinearMap.comp_apply, map_tmul, LinearMap.id_apply, z118, z154, z169, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, add_tmul, TensorProduct.neg_tmul, map_add, map_neg]
      rw [z123 k M N (by omega : 0 + r = 0 + r) ⟨0 + r, by omega⟩ ⟨0 + r, by omega⟩ rfl, z123 k M N (by omega : 0 + r = 0 + r) ⟨1 + r, by omega⟩ ⟨1 + r, by omega⟩ rfl]
      simp only [z124, map_tmul]
      have h0 := LinearMap.congr_fun (N.d_s_eq (0 + r) ⟨0 + r, by omega⟩ ⟨r, by omega⟩ (Or.inl (by dsimp; omega))) b
      have h1 := LinearMap.congr_fun (N.d_s_eq (0 + r) ⟨1 + r, by omega⟩ ⟨r, by omega⟩ (Or.inr (by dsimp; omega))) b
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
      rw [h0, h1]
      change _ = z166 k M N r 0 0 _ + -z166 k M N r 0 0 _
      simp only [z166, LinearMap.id_apply]
    · simp only [Nat.zero_lt_one, dite_true, lt_irrefl, dite_false, zero_add, pow_zero, one_smul, z166, LinearMap.comp_apply, map_tmul, LinearMap.id_apply, z118, z154, z169, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, tmul_add, TensorProduct.tmul_neg, map_add, map_neg]
      rw [z123 k M N (by omega : 0 + r = 0 + r) ⟨0 + r, by omega⟩ ⟨0 + r, by omega⟩ rfl, z123 k M N (by omega : 0 + r = 0 + r) ⟨1 + r, by omega⟩ ⟨1 + r, by omega⟩ rfl]
      simp only [z124, map_tmul]
      have h0 := LinearMap.congr_fun (M.d_s_eq (0 + r) ⟨0 + r, by omega⟩ ⟨r, by omega⟩ (Or.inl (by dsimp; omega))) a
      have h1 := LinearMap.congr_fun (M.d_s_eq (0 + r) ⟨1 + r, by omega⟩ ⟨r, by omega⟩ (Or.inr (by dsimp; omega))) a
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
      rw [h0, h1]
      change _ = z166 k M N r 0 0 _ + -z166 k M N r 0 0 _
      simp only [z166, LinearMap.id_apply]
  | succ m ih =>
    intro r p q hsum a b
    have hcast_ez : ∀ {p1 q1 : ℕ} (hpq : p1 + q1 = m + 1) (u : M.obj (p1 + (r + 1))) (v : N.obj (q1 + (r + 1))), z154 k M N r (m + 1) (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + (r + 1) = m + 1 + r + 1) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v))) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + r = m + 1 + r) (z166 k M N r p1 q1 (M.d (p1 + r) ⟨r, by omega⟩ u ⊗ₜ[k] N.d (q1 + r) ⟨r, by omega⟩ v)) - (if hp1 : 0 < p1 then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 - 1 + q1 + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p1 - 1) q1 (z169 k M (r + 1) (p1 - 1) (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) = p1 - 1 + (r + 1) + 1) u) ⊗ₜ[k] v))
        else 0) - (if hq1 : 0 < q1 then ((-1 : k) ^ p1) • gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + (q1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p1 (q1 - 1) (u ⊗ₜ[k] z169 k N (r + 1) (q1 - 1) (gradedCast k (obj := N.obj) (by omega : q1 + (r + 1) = q1 - 1 + (r + 1) + 1) v)))
        else 0) := by
      intro p1 q1 hpq u v
      have h1 : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + (r + 1) = m + 1 + r + 1) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + r + 2 = m + 1 + r + 1) (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + (r + 1) = m + r + 2) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v))) := by
        rw [z118]
      rw [h1, z115 k M N r m, map_sub]
      have hd_eq : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.d (m + r + 1) ⟨r, by omega⟩) (N.d (m + r + 1) ⟨r, by omega⟩) (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + (r + 1) = m + r + 2) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v)))) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + r = m + 1 + r) (z166 k M N r p1 q1 (M.d (p1 + r) ⟨r, by omega⟩ u ⊗ₜ[k] N.d (q1 + r) ⟨r, by omega⟩ v)) := by
        change gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.d (m + r + 1) ⟨r, by omega⟩) (N.d (m + r + 1) ⟨r, by omega⟩) (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + (r + 1) = m + r + 2) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v)))) = _
        rw [z123 k M N (by omega : p1 + q1 + r = m + r + 1) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118, z109 k M N (m + 1) r r p1 q1 hpq le_rfl]
        rfl
      have hb_eq : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : m + r + 1 = m + 1 + r) (z154 k M N (r + 1) m (gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + q1 + (r + 1) = m + r + 2) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v)))) = (if hp1 : 0 < p1 then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 - 1 + q1 + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p1 - 1) q1 (z169 k M (r + 1) (p1 - 1) (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) = p1 - 1 + (r + 1) + 1) u) ⊗ₜ[k] v))
          else 0) + (if hq1 : 0 < q1 then ((-1 : k) ^ p1) • gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p1 + (q1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p1 (q1 - 1) (u ⊗ₜ[k] z169 k N (r + 1) (q1 - 1) (gradedCast k (obj := N.obj) (by omega : q1 + (r + 1) = q1 - 1 + (r + 1) + 1) v)))
          else 0) := by
        have hih := ih (r + 1) p1 q1 hpq u v
        rw [hih, map_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · split_ifs
          · rw [z118]
          · simp
        · split_ifs
          · rw [map_smul, z118]
          · simp
      rw [hd_eq, hb_eq, sub_add_eq_sub_sub]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        have hqpos : 0 < q := by omega
        simp only [lt_irrefl, dite_false, Nat.succ_pos, dite_true, zero_add, pow_zero, one_smul, z166, LinearMap.comp_apply, map_tmul, z118]
        rw [hcast_ez (by omega : 0 + q = m + 1)]
        simp only [lt_irrefl, dite_false, hqpos, dite_true, sub_zero, pow_zero, one_smul]
        have hds := LinearMap.congr_fun (M.d_s_eq (0 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) a
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hds
        rw [hds, z30, TensorProduct.tmul_sub, map_sub, map_sub]
        refine congrArg₂ (· - ·) ?_ ?_
        · congr 2
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨c, rfl⟩
          simp only [Nat.succ_sub_one]
          rw [z142]
          simp only [z166, LinearMap.comp_apply, map_tmul, z118, z124]
    | succ p =>
      cases q with
      | zero =>
        have hppos : 0 < p := by omega
        simp only [Nat.succ_pos, dite_true, lt_irrefl, dite_false, add_zero, z166, LinearMap.comp_apply, map_tmul, z118]
        rw [hcast_ez (by omega : p + 0 = m + 1)]
        simp only [hppos, dite_true, lt_irrefl, dite_false, sub_zero]
        have hds := LinearMap.congr_fun (N.d_s_eq (0 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) b
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hds
        rw [hds, z30, TensorProduct.sub_tmul, map_sub, map_sub]
        refine congrArg₂ (· - ·) ?_ ?_
        · congr 2
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨c, rfl⟩
          simp only [Nat.succ_sub_one]
          rw [z142]
          simp only [z166, LinearMap.comp_apply, map_tmul, z118, z124]
      | succ q =>
        simp only [Nat.succ_pos, dite_true, z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul, z118]
        rw [hcast_ez (by omega : p + (q + 1) = m + 1), hcast_ez (by omega : p + 1 + q = m + 1)]
        have hdsN := LinearMap.congr_fun (N.d_s_eq (q + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) b
        have hdsM := LinearMap.congr_fun (M.d_s_eq (p + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) a
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hdsN hdsM
        rw [hdsN, hdsM]
        simp only [Nat.succ_pos, dite_true]
        have hN_sr : ∀ q' (hq : q' = q), z169 k N (r + 1) q' (gradedCast k (obj := N.obj) (by omega : q + 1 + (r + 1) = q' + (r + 1) + 1) (N.s (q + 1 + r) ⟨r, by omega⟩ b)) = gradedCast k (obj := N.obj) (by omega : q + 1 + r = q' + (r + 1)) b - gradedCast k (obj := N.obj) (by omega : q + r + 1 = q' + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ (z165 k N r q b)) := by
          intro q' hq; subst q'; exact z116 k N r q b
        have hM_sr : ∀ p' (hp : p' = p), z169 k M (r + 1) p' (gradedCast k (obj := M.obj) (by omega : p + 1 + (r + 1) = p' + (r + 1) + 1) (M.s (p + 1 + r) ⟨r, by omega⟩ a)) = gradedCast k (obj := M.obj) (by omega : p + 1 + r = p' + (r + 1)) a - gradedCast k (obj := M.obj) (by omega : p + r + 1 = p' + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p a)) := by
          intro p' hp; subst p'; exact z116 k M r p a
        have hM_b : ∀ p' (hp : p' = p), z169 k M r p' (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p' + r + 1) a) = gradedCast k (obj := M.obj) (by omega : p + r = p' + r) (M.d (p + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) a) - z165 k M r p a) := by
          intro p' hp; subst p'; rw [z124]; exact z30 k M r p a
        have hN_b : ∀ q' (hq : q' = q), z169 k N r q' (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q' + r + 1) b) = gradedCast k (obj := N.obj) (by omega : q + r = q' + r) (N.d (q + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + r + 1) b) - z165 k N r q b) := by
          intro q' hq; subst q'; rw [z124]; exact z30 k N r q b
        rw [hN_sr (q + 1 - 1) (add_sub_cancel q 1), hM_sr (p + 1 - 1) (add_sub_cancel p 1), hM_b (p + 1 - 1) (add_sub_cancel p 1), hN_b (q + 1 - 1) (add_sub_cancel q 1)]
        simp only [TensorProduct.tmul_sub, TensorProduct.sub_tmul, map_sub, smul_sub]
        have hM_tail' : ∀ u (hu : u = p), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : u + (q + 1) + r = m + 1 + r) (z166 k M N r u (q + 1) (gradedCast k (obj := M.obj) (by omega : p + r = u + r) (z165 k M r p a) ⊗ₜ[k] b)) = (if hp : 0 < p then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p - 1 + (q + 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p - 1) (q + 1) (z169 k M (r + 1) (p - 1) (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p - 1 + (r + 1) + 1) a) ⊗ₜ[k] N.s (q + 1 + r) ⟨r, by omega⟩ b))
            else 0) + ((-1 : k) ^ p) • gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) := by
          intro u hu; subst u; rw [z124]; exact z101 k M N m r p q (by omega) a b
        have hN_tail' : ∀ u (hu : u = q), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + u + r = m + 1 + r) (z166 k M N r (p + 1) u (a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r = u + r) (z165 k N r q b))) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ (z165 k N r q b)))) + ((-1 : k) ^ (p + 1)) • (if hq : 0 < q then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + (q - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1) (q - 1) (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] z169 k N (r + 1) (q - 1) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q - 1 + (r + 1) + 1) b)))
              else 0) := by
          intro u hu; subst u; rw [z124]; exact z92 k M N m r p q (by omega) a b
        have hM_d' : ∀ u (hu : u = p), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : u + (q + 1) + r = m + 1 + r) (z166 k M N r u (q + 1) (gradedCast k (obj := M.obj) (by omega : p + r = u + r) (M.d (p + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) a)) ⊗ₜ[k] b)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + (q + 1) + r = m + 1 + r) (z166 k M N r p (q + 1) (M.d (p + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) a) ⊗ₜ[k] b)) := by
          intro u hu; subst u; rw [z124]
        have hN_d' : ∀ u (hu : u = q), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + u + r = m + 1 + r) (z166 k M N r (p + 1) u (a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r = u + r) (N.d (q + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + r + 1) b)))) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + q + r = m + 1 + r) (z166 k M N r (p + 1) q (a ⊗ₜ[k] N.d (q + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + r + 1) b))) := by
          intro u hu; subst u; rw [z124]
        rw [hM_tail' (p + 1 - 1) (add_sub_cancel p 1), hN_tail' (q + 1 - 1) (add_sub_cancel q 1), hM_d' (p + 1 - 1) (add_sub_cancel p 1), hN_d' (q + 1 - 1) (add_sub_cancel q 1)]
        simp only [z118]
        have hsign : ((-1 : k) ^ (p + 1)) = - ((-1 : k) ^ p) := by rw [pow_succ, mul_neg_one]
        have hsign2 : ((-1 : k) ^ (p + 1)) * ((-1 : k) ^ (p + 1)) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hEZ_q : ∀ u (hu : u = q) (x : M.obj (p + (r + 1))) (y : N.obj (q + (r + 1))), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + u + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p u (x ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + (r + 1) = u + (r + 1)) y)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (x ⊗ₜ[k] y)) := by
          intro u hu x y; subst u; rw [z124]
        have hEZ_p : ∀ u (hu : u = p) (x : M.obj (p + (r + 1))) (y : N.obj (q + (r + 1))), gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : u + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) u q (gradedCast k (obj := M.obj) (by omega : p + (r + 1) = u + (r + 1)) x ⊗ₜ[k] y)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (x ⊗ₜ[k] y)) := by
          intro u hu x y; subst u; rw [z124]
        have hG : ((-1 : k) ^ p) • (if h : 0 < q then -((-1 : k) ^ p • gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + (q - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1) (q - 1) (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] z169 k N (r + 1) (q - 1) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q - 1 + (r + 1) + 1) b))))
            else 0) =
            -(if hq : 0 < q then gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 + (q - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1) (q - 1) (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] z169 k N (r + 1) (q - 1) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q - 1 + (r + 1) + 1) b)))
            else 0) := by
          by_cases hq : 0 < q
          · simp only [hq, dite_true, smul_neg, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
          · simp only [hq, dite_false, smul_zero, neg_zero]
        simp only [smul_add, smul_smul, hsign2, one_smul]
        rw [hsign]
        simp only [neg_smul, sub_eq_add_neg, neg_add, neg_neg]
        rw [hG]
        have hq_cast1 : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + (q + 1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p (q + 1 - 1) (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + 1 - 1 + (r + 1)) b)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) := by
          have h := hEZ_q (q + 1 - 1) (add_sub_cancel q 1) (gradedCast k (obj := M.obj) (by omega) a) (gradedCast k (obj := N.obj) (by omega) b)
          rw [z118] at h; exact h
        have hq_cast2 : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + (q + 1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p (q + 1 - 1) (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 - 1 + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ (z165 k N r q b)))) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ (z165 k N r q b)))) := by
          have h := hEZ_q (q + 1 - 1) (add_sub_cancel q 1) (gradedCast k (obj := M.obj) (by omega) a) (gradedCast k (obj := N.obj) (by omega) (N.s (q + r) ⟨r, by omega⟩ (z165 k N r q b)))
          rw [z118] at h; exact h
        have hp_cast1 : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 - 1 + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1 - 1) q (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + 1 - 1 + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) := by
          have h := hEZ_p (p + 1 - 1) (add_sub_cancel p 1) (gradedCast k (obj := M.obj) (by omega) a) (gradedCast k (obj := N.obj) (by omega) b)
          rw [z118] at h; exact h
        have hp_cast2 : gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + 1 - 1 + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p + 1 - 1) q (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 - 1 + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) = gradedCast k (obj := fun n => M.obj n ⊗[k] N.obj n) (by omega : p + q + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p q (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)) := by
          have h := hEZ_p (p + 1 - 1) (add_sub_cancel p 1) (gradedCast k (obj := M.obj) (by omega) (M.s (p + r) ⟨r, by omega⟩ (z165 k M r p a))) (gradedCast k (obj := N.obj) (by omega) b)
          rw [z118] at h; exact h
        rw [hq_cast1, hq_cast2, hp_cast1, hp_cast2]
        have h7 : ∀ {V : Type u} [AddCommGroup V] (A B C D E F G : V), (A + -B + (-C + D)) + (-E + (C + -F) + -G) = (A + (-B + -F)) + (-E + (D + -G)) := by
          intro _ _ A B C D E F G; abel
        apply h7
noncomputable def z108 (M N : z132 k) (r : ℕ) :
    ∀ n : ℕ, Submodule k (M.obj (n + r) ⊗[k] N.obj (n + r))
  | 0 => ⊥
  | n + 1 =>
    ⨆ i : Fin (n + 1), LinearMap.range ((gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + r + 1 = n + 1 + r)).comp (TensorProduct.map (M.s (n + r) ⟨i.1 + r, by omega⟩) (N.s (n + r) ⟨i.1 + r, by omega⟩)))
lemma z31 (M N : z132 k) (r : ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂) {z : M.obj (n₁ + r) ⊗[k] N.obj (n₁ + r)} (hz : z ∈ z108 k M N r n₁) : gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : n₁ + r = n₂ + r) z ∈ z108 k M N r n₂ := by
  subst h; simpa [gradedCast] using hz
lemma z69 (M : z132 k) (r : ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂) {x : M.obj (n₁ + r)} (hx : x ∈ z133 k M r n₁) : gradedCast k (obj := M.obj) (by omega : n₁ + r = n₂ + r) x ∈ z133 k M r n₂ := by
  subst h; simpa [gradedCast] using hx
lemma z13 (M N : z132 k) (r n : ℕ)
    {z : M.obj (n + (r + 1)) ⊗[k] N.obj (n + (r + 1))}
    (hz : z ∈ z108 k M N (r + 1) n) :
    gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + (r + 1) = n + 1 + r) z ∈ z108 k M N r (n + 1) := by
  cases n with
  | zero =>
    simp only [z108, Submodule.mem_bot] at hz
    subst hz; simp
  | succ m =>
    have hle : (z108 k M N (r + 1) (m + 1)).map (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + (r + 1) = m + 1 + 1 + r)) ≤ z108 k M N r (m + 1 + 1) := by
      rw [z108, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rw [← LinearMap.range_comp]
      refine le_trans ?_ (le_iSup (fun j : Fin (m + 1 + 1) =>
        LinearMap.range ((gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r + 1 = m + 1 + 1 + r)).comp (TensorProduct.map (M.s (m + 1 + r) ⟨j.1 + r, by omega⟩) (N.s (m + 1 + r) ⟨j.1 + r, by omega⟩)))) ⟨i.1 + 1, by omega⟩)
      rintro _ ⟨w, rfl⟩
      refine ⟨gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) w, ?_⟩
      simp only [LinearMap.comp_apply, z118]
      rw [z125 k M N (by omega : m + (r + 1) = m + 1 + r) ⟨i.1 + (r + 1), by omega⟩ ⟨i.1 + 1 + r, by omega⟩ (by dsimp; omega), z118]
    exact hle ⟨z, hz, rfl⟩
lemma z28 (M N : z132 k) (r n : ℕ) (w : M.obj (n + r) ⊗[k] N.obj (n + r)) : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : n + r + 1 = n + 1 + r) (TensorProduct.map (M.s (n + r) ⟨r, by omega⟩) (N.s (n + r) ⟨r, by omega⟩) w) ∈ z108 k M N r (n + 1) := by
  refine Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos n⟩ ?_
  refine ⟨w, ?_⟩
  simp only [LinearMap.comp_apply]
  congr 1
  have hfin : (⟨0 + r, by omega⟩ : Fin (n + r + 1)) = ⟨r, by omega⟩ := Fin.ext (by simp)
  rw [hfin]
lemma z57 (M N : z132 k) :
    ∀ (s r p q : ℕ) (_ : p + q = s) (i : Fin p) (a : M.obj (p - 1 + r)) (b : N.obj (q + r)), z166 k M N r p q (gradedCast k (obj := M.obj) (by have := i.pos; omega : p - 1 + r + 1 = p + r) (M.s (p - 1 + r) ⟨i.1 + r, by have := i.2; omega⟩ a) ⊗ₜ[k] b) ∈ z108 k M N r (p + q) := by
  intro s
  induction s with
  | zero =>
    intro r p q hsum i
    have hp : p = 0 := by omega
    subst hp; exact Fin.elim0 i
  | succ m ih =>
    intro r p q hsum i a b
    cases p with
    | zero => exact Fin.elim0 i
    | succ p =>
      change z166 k M N r (p + 1) q (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 + r) (M.s (p + r) ⟨i.1 + r, by omega⟩ a) ⊗ₜ[k] b) ∈ z108 k M N r (p + 1 + q)
      cases q with
      | zero =>
        simp only [z166, LinearMap.comp_apply, map_tmul]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · dsimp only [Fin.val_zero]
          have hs : gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 + r) (M.s (p + r) ⟨0 + r, by omega⟩ a)) = M.s (p + r) ⟨r, by omega⟩ a := by
            rw [z118, z124]
            exact congrArg (fun idx => M.s (p + r) idx a) (Fin.ext (by simp))
          rw [hs]
          have hcomm := (z105 k M N p r r p 0 (by omega) le_rfl (a ⊗ₜ[k] b)).symm
          simp only [map_tmul] at hcomm
          rw [hcomm]
          exact z28 k M N r (p + 0) _
        · have hs :
              gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 + r) (M.s (p + r) ⟨j.succ.1 + r, by omega⟩ a)) =
              gradedCast k (obj := M.obj) (by have := j.pos; omega : p - 1 + (r + 1) + 1 = p + (r + 1)) (M.s (p - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩ (gradedCast k (obj := M.obj) (by have := j.pos; omega : p + r = p - 1 + (r + 1)) a)) := by
            rw [z118, z155 k M (by have := j.pos; omega : p + r = p - 1 + (r + 1)) ⟨j.succ.1 + r, by have := j.2; omega⟩ ⟨j.1 + (r + 1), by have := j.2; omega⟩ (by simp; omega), z118]
          rw [hs]
          have hmem := ih (r + 1) p 0 (by omega) j (gradedCast k (obj := M.obj) (by have := j.pos; omega : p + r = p - 1 + (r + 1)) a) (N.s (0 + r) ⟨r, by omega⟩ b)
          exact z13 k M N r (p + 0) hmem
      | succ q =>
        simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · dsimp only [Fin.val_zero]
            have hs : gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 + r) (M.s (p + r) ⟨0 + r, by omega⟩ a)) = M.s (p + r) ⟨r, by omega⟩ a := by
              rw [z118, z124]
              exact congrArg (fun idx => M.s (p + r) idx a) (Fin.ext (by simp))
            rw [hs]
            have hcomm := (z105 k M N (p + (q + 1)) r r p (q + 1) rfl le_rfl (a ⊗ₜ[k] b)).symm
            simp only [map_tmul] at hcomm
            rw [hcomm]
            have hmem := z28 k M N r (p + (q + 1)) (z166 k M N r p (q + 1) (a ⊗ₜ[k] b))
            simpa only [z118] using z31 k M N r (by omega : p + (q + 1) + 1 = p + 1 + (q + 1)) hmem
          · have hs :
                gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 + r) (M.s (p + r) ⟨j.succ.1 + r, by omega⟩ a)) =
                gradedCast k (obj := M.obj) (by have := j.pos; omega : p - 1 + (r + 1) + 1 = p + (r + 1)) (M.s (p - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩ (gradedCast k (obj := M.obj) (by have := j.pos; omega : p + r = p - 1 + (r + 1)) a)) := by
              rw [z118, z155 k M (by have := j.pos; omega : p + r = p - 1 + (r + 1)) ⟨j.succ.1 + r, by have := j.2; omega⟩ ⟨j.1 + (r + 1), by have := j.2; omega⟩ (by simp; omega), z118]
            rw [hs]
            have hmem := ih (r + 1) p (q + 1) (by omega) j (gradedCast k (obj := M.obj) (by have := j.pos; omega : p + r = p - 1 + (r + 1)) a) (N.s (q + 1 + r) ⟨r, by omega⟩ b)
            simpa only [z118] using z31 k M N r (by omega : p + (q + 1) + 1 = p + 1 + (q + 1)) (z13 k M N r (p + (q + 1)) hmem)
        · have hss := LinearMap.congr_fun
            (M.s_s (p + r) ⟨r, by omega⟩ ⟨i.1 + r, by omega⟩ (by dsimp; omega)) a
          simp only [LinearMap.comp_apply] at hss
          have hs : M.s (p + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 + r) (M.s (p + r) ⟨i.1 + r, by omega⟩ a)) = gradedCast k (obj := M.obj) (by omega : (p + 1 - 1) + (r + 1) + 1 = p + 1 + (r + 1)) (M.s (p + 1 - 1 + (r + 1)) ⟨i.1 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 - 1 + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ a))) := by
            rw [z155 k M (by omega : p + r + 1 = p + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, ← hss, z155 k M (by omega : p + r + 1 = p + 1 - 1 + (r + 1)) ⟨(⟨i.1 + r, by omega⟩ : Fin (p + r + 1)).succ.1, by omega⟩ ⟨i.1 + (r + 1), by omega⟩ (by dsimp; omega)]
            rfl
          rw [hs]
          have hmem := ih (r + 1) (p + 1) q (by omega) ⟨i.1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + 1 - 1 + (r + 1)) (M.s (p + r) ⟨r, by omega⟩ a)) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)
          have hcast := z13 k M N r (p + 1 + q) hmem
          simpa only [z118] using z31 k M N r (by omega : p + 1 + q + 1 = p + 1 + (q + 1)) hcast
lemma z46 (M N : z132 k) :
    ∀ (s r p q : ℕ) (_ : p + q = s) (i : Fin q) (a : M.obj (p + r)) (b : N.obj (q - 1 + r)), z166 k M N r p q (a ⊗ₜ[k] gradedCast k (obj := N.obj) (by have := i.pos; omega : q - 1 + r + 1 = q + r) (N.s (q - 1 + r) ⟨i.1 + r, by have := i.2; omega⟩ b)) ∈ z108 k M N r (p + q) := by
  intro s
  induction s with
  | zero =>
    intro r p q hsum i
    have hq : q = 0 := by omega
    subst hq; exact Fin.elim0 i
  | succ m ih =>
    intro r p q hsum i a b
    cases q with
    | zero => exact Fin.elim0 i
    | succ q =>
      change z166 k M N r p (q + 1) (a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 + r) (N.s (q + r) ⟨i.1 + r, by omega⟩ b)) ∈ z108 k M N r (p + (q + 1))
      cases p with
      | zero =>
        simp only [z166, LinearMap.comp_apply, map_tmul]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · dsimp only [Fin.val_zero]
          have hs : gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 + r) (N.s (q + r) ⟨0 + r, by omega⟩ b)) = N.s (q + r) ⟨r, by omega⟩ b := by
            rw [z118, z124]
            exact congrArg (fun idx => N.s (q + r) idx b) (Fin.ext (by simp))
          rw [hs]
          have hcomm := (z105 k M N q r r 0 q (by omega) le_rfl (a ⊗ₜ[k] b)).symm
          simp only [map_tmul] at hcomm
          rw [hcomm]
          exact z28 k M N r (0 + q) _
        · have hs :
              gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 + r) (N.s (q + r) ⟨j.succ.1 + r, by omega⟩ b)) =
              gradedCast k (obj := N.obj) (by have := j.pos; omega : q - 1 + (r + 1) + 1 = q + (r + 1)) (N.s (q - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩ (gradedCast k (obj := N.obj) (by have := j.pos; omega : q + r = q - 1 + (r + 1)) b)) := by
            rw [z118, z155 k N (by have := j.pos; omega : q + r = q - 1 + (r + 1)) ⟨j.succ.1 + r, by have := j.2; omega⟩ ⟨j.1 + (r + 1), by have := j.2; omega⟩ (by simp; omega), z118]
          rw [hs]
          have hmem := ih (r + 1) 0 q (by omega) j (M.s (0 + r) ⟨r, by omega⟩ a) (gradedCast k (obj := N.obj) (by have := j.pos; omega : q + r = q - 1 + (r + 1)) b)
          exact z13 k M N r (0 + q) hmem
      | succ p =>
        simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
        · have hss := LinearMap.congr_fun
            (N.s_s (q + r) ⟨r, by omega⟩ ⟨i.1 + r, by omega⟩ (by dsimp; omega)) b
          simp only [LinearMap.comp_apply] at hss
          have hs : N.s (q + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 + r) (N.s (q + r) ⟨i.1 + r, by omega⟩ b)) = gradedCast k (obj := N.obj) (by omega : (q + 1 - 1) + (r + 1) + 1 = q + 1 + (r + 1)) (N.s (q + 1 - 1 + (r + 1)) ⟨i.1 + (r + 1), by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 - 1 + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ b))) := by
            rw [z155 k N (by omega : q + r + 1 = q + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, ← hss, z155 k N (by omega : q + r + 1 = q + 1 - 1 + (r + 1)) ⟨(⟨i.1 + r, by omega⟩ : Fin (q + r + 1)).succ.1, by omega⟩ ⟨i.1 + (r + 1), by omega⟩ (by dsimp; omega)]
            rfl
          rw [hs]
          have hmem := ih (r + 1) p (q + 1) (by omega) ⟨i.1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a) (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 - 1 + (r + 1)) (N.s (q + r) ⟨r, by omega⟩ b))
          simpa only [z118] using z31 k M N r (by omega : p + (q + 1) + 1 = p + 1 + (q + 1)) (z13 k M N r (p + (q + 1)) hmem)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · dsimp only [Fin.val_zero]
            have hs : gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 + r) (N.s (q + r) ⟨0 + r, by omega⟩ b)) = N.s (q + r) ⟨r, by omega⟩ b := by
              rw [z118, z124]
              exact congrArg (fun idx => N.s (q + r) idx b) (Fin.ext (by simp))
            rw [hs]
            have hcomm := (z105 k M N (p + 1 + q) r r (p + 1) q rfl le_rfl (a ⊗ₜ[k] b)).symm
            simp only [map_tmul] at hcomm
            rw [hcomm]
            have hmem := z28 k M N r (p + 1 + q) (z166 k M N r (p + 1) q (a ⊗ₜ[k] b))
            simpa only [z118] using z31 k M N r (by omega : p + 1 + q + 1 = p + 1 + (q + 1)) hmem
          · have hs :
                gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) (gradedCast k (obj := N.obj) (by omega : q + r + 1 = q + 1 + r) (N.s (q + r) ⟨j.succ.1 + r, by omega⟩ b)) =
                gradedCast k (obj := N.obj) (by have := j.pos; omega : q - 1 + (r + 1) + 1 = q + (r + 1)) (N.s (q - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩ (gradedCast k (obj := N.obj) (by have := j.pos; omega : q + r = q - 1 + (r + 1)) b)) := by
              rw [z118, z155 k N (by have := j.pos; omega : q + r = q - 1 + (r + 1)) ⟨j.succ.1 + r, by have := j.2; omega⟩ ⟨j.1 + (r + 1), by have := j.2; omega⟩ (by simp; omega), z118]
            rw [hs]
            have hmem := ih (r + 1) (p + 1) q (by omega) j (M.s (p + 1 + r) ⟨r, by omega⟩ a) (gradedCast k (obj := N.obj) (by have := j.pos; omega : q + r = q - 1 + (r + 1)) b)
            have hcast := z13 k M N r (p + 1 + q) hmem
            simpa only [z118] using z31 k M N r (by omega : p + 1 + q + 1 = p + 1 + (q + 1)) hcast
lemma z44 (M : z132 k) :
    ∀ (n p r t : ℕ) (hp : p ≤ n) (ht : t ≤ r) (x : M.obj (n + (r + 1))), M.d (p + r) ⟨t, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + (r + 1) = p + r + 1) (z127 k M (r + 1) n p hp x)) = z127 k M r n p hp (M.d (n + r) ⟨t, by omega⟩ (gradedCast k (obj := M.obj) (by omega : n + (r + 1) = n + r + 1) x)) := by
  intro n
  induction n with
  | zero =>
    intro p r t hp ht x
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [z127, LinearMap.id_apply]
  | succ m ih =>
    intro p r t hp ht x
    simp only [z127]
    by_cases heq : p = m + 1
    · subst heq
      simp only [dite_true]
      rw [z118]
      exact z159 k M (by omega : m + 1 + r = m + 1 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl _
    · simp only [heq, dite_false, LinearMap.comp_apply]
      rw [ih p r t (by omega) ht]
      congr 1
      have hdd := LinearMap.congr_fun (M.d_d (m + r) ⟨t, by omega⟩ ⟨m + 1 + r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : m + 1 + (r + 1) = m + r + 2) x)
      simp only [LinearMap.comp_apply] at hdd
      have h1 : M.d (m + r) ⟨t, by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + (r + 1) = m + r + 1) (M.d (m + (r + 1)) ⟨m + 1 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + 1 + (r + 1) = m + (r + 1) + 1) x))) = M.d (m + r) ⟨t, by omega⟩ (M.d (m + r + 1) (⟨m + 1 + r, by omega⟩ : Fin (m + r + 2)).succ (gradedCast k (obj := M.obj) (by omega : m + 1 + (r + 1) = m + r + 2) x)) := by
        congr 1
      rw [h1, hdd]
      congr 1
      rw [z159 k M (by omega : m + 1 + r = m + r + 1) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z124]
lemma z37 (N : z132 k) :
    ∀ (p n r t : ℕ) (hp : p ≤ n) (ht : t ≤ r) (x : N.obj (n + (r + 1))), N.d (n - p + r) ⟨t, by omega⟩ (gradedCast k (obj := N.obj) (by omega : n - p + (r + 1) = n - p + r + 1) (z120 k N (r + 1) n p hp x)) = z120 k N r n p hp (N.d (n + r) ⟨t, by omega⟩ (gradedCast k (obj := N.obj) (by omega : n + (r + 1) = n + r + 1) x)) := by
  intro p
  induction p with
  | zero =>
    intro n r t hp ht x
    simp only [z120, LinearMap.id_apply, Nat.sub_zero]
  | succ p ih =>
    intro n r t hp ht x
    cases n with
    | zero => omega
    | succ m =>
      simp only [z120, LinearMap.comp_apply]
      rw [z118, z159 k N (by omega : m - p + r = m + 1 - (p + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
      congr 1
      have hih := ih m r t (by omega) ht (N.d (m + (r + 1)) ⟨r + 1, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + (r + 1) = m + (r + 1) + 1) x))
      rw [z124] at hih
      rw [hih]
      congr 1
      have hdd := LinearMap.congr_fun (N.d_d (m + r) ⟨t, by omega⟩ ⟨r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := N.obj) (by omega : m + 1 + (r + 1) = m + r + 2) x)
      simp only [LinearMap.comp_apply] at hdd
      have h1 : N.d (m + r) ⟨t, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + (r + 1) = m + r + 1) (N.d (m + (r + 1)) ⟨r + 1, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + (r + 1) = m + (r + 1) + 1) x))) = N.d (m + r) ⟨t, by omega⟩ (N.d (m + r + 1) (⟨r, by omega⟩ : Fin (m + r + 2)).succ (gradedCast k (obj := N.obj) (by omega : m + 1 + (r + 1) = m + r + 2) x)) := by
        congr 1
      rw [h1, hdd]
      congr 1
      rw [z159 k N (by omega : m + 1 + r = m + r + 1) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z124]
lemma z41 (M : z132 k) :
    ∀ (n p r t : ℕ) (hp : p ≤ n) (ht : t ≤ r) (x : M.obj (n + r)), gradedCast k (obj := M.obj) (by omega : p + r + 1 = p + (r + 1)) (M.s (p + r) ⟨t, by omega⟩ (z127 k M r n p hp x)) = z127 k M (r + 1) n p hp (gradedCast k (obj := M.obj) (by omega : n + r + 1 = n + (r + 1)) (M.s (n + r) ⟨t, by omega⟩ x)) := by
  intro n
  induction n with
  | zero =>
    intro p r t hp ht x
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [z127, LinearMap.id_apply]
  | succ m ih =>
    intro p r t hp ht x
    simp only [z127]
    by_cases heq : p = m + 1
    · subst heq
      simp only [dite_true]
      rw [z155 k M (by omega : m + 1 + r = m + 1 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z118, z124]
    · simp only [heq, dite_false, LinearMap.comp_apply]
      rw [ih p r t (by omega) ht]
      congr 1
      have hgt := LinearMap.congr_fun (M.d_s_gt (m + r) ⟨m + 1 + (r + 1), by omega⟩ ⟨t, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + r + 1) x)
      simp only [LinearMap.comp_apply] at hgt
      have hds := z159 k M (by omega : m + r + 1 = m + (r + 1)) ⟨m + 1 + (r + 1), by omega⟩ ⟨m + 1 + (r + 1), by omega⟩ rfl (M.s (m + r + 1) ⟨t, by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + r + 1) x))
      have hs := z155 k M (by omega : m + 1 + r = m + r + 1) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl x
      rw [hs, z118] at hds
      rw [z118, hds, ← hs, hgt]
      congr 2
lemma z34 (N : z132 k) :
    ∀ (p n r t : ℕ) (hp : p ≤ n) (ht : t < r) (x : N.obj (n + r)), gradedCast k (obj := N.obj) (by omega : n - p + r + 1 = n - p + (r + 1)) (N.s (n - p + r) ⟨t, by omega⟩ (z120 k N r n p hp x)) = z120 k N (r + 1) n p hp (gradedCast k (obj := N.obj) (by omega : n + r + 1 = n + (r + 1)) (N.s (n + r) ⟨t, by omega⟩ x)) := by
  intro p
  induction p with
  | zero =>
    intro n r t hp ht x
    simp only [z120, LinearMap.id_apply, Nat.sub_zero]
  | succ p ih =>
    intro n r t hp ht x
    cases n with
    | zero => omega
    | succ m =>
      simp only [z120, LinearMap.comp_apply]
      rw [z155 k N (by omega : m - p + r = m + 1 - (p + 1) + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z118]
      have hcast : gradedCast k (obj := N.obj) (by omega : m - p + r + 1 = m + 1 - (p + 1) + (r + 1)) (N.s (m - p + r) ⟨t, by omega⟩ (z120 k N r m p (by omega) (N.d (m + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) x)))) = gradedCast k (obj := N.obj) (by omega : m - p + (r + 1) = m + 1 - (p + 1) + (r + 1)) (gradedCast k (obj := N.obj) (by omega : m - p + r + 1 = m - p + (r + 1)) (N.s (m - p + r) ⟨t, by omega⟩ (z120 k N r m p (by omega) (N.d (m + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) x))))) := by
        rw [z118]
      rw [hcast, ih m r t (by omega) ht]
      congr 2
      have hgt := LinearMap.congr_fun (N.d_s_gt (m + r) ⟨r + 1, by omega⟩ ⟨t, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) x)
      simp only [LinearMap.comp_apply] at hgt
      have hds := z159 k N (by omega : m + r + 1 = m + (r + 1)) ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ rfl (N.s (m + r + 1) ⟨t, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) x))
      have hs := z155 k N (by omega : m + 1 + r = m + r + 1) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl x
      rw [hs, z118] at hds
      rw [z118, hds, ← hs, hgt]
      congr 2
lemma z100 (M N : z132 k) :
    ∀ (n r t : ℕ) (ht : t ≤ r) (z : M.obj (n + (r + 1)) ⊗[k] N.obj (n + (r + 1))), TensorProduct.map (M.d (n + 1 + r) ⟨t, by omega⟩) (N.d (n + 1 + r) ⟨t, by omega⟩) (gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + 1 + (r + 1) = n + 1 + r + 1) (z164 k M N (r + 1) n z)) = z164 k M N r n (TensorProduct.map (M.d (n + r) ⟨t, by omega⟩) (N.d (n + r) ⟨t, by omega⟩) (gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + (r + 1) = n + r + 1) z)) := by
  intro n
  induction n with
  | zero =>
    intro r t ht z
    simp [z164]
  | succ m ih =>
    intro r t ht z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
    simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_neg, map_sum]
    refine congrArg₂ (· - ·) (congrArg Neg.neg ?_) ?_
    · rw [z118, z123 k M N (by omega : m + 1 + (r + 1) = m + 1 + 1 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
      congr 1
      have hih := ih (r + 1) t (by omega) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + (r + 1) = m + (r + 1 + 1)) (a ⊗ₜ[k] b))
      rw [z118] at hih
      rw [z124] at hih
      rw [hih]
      congr 1
      rw [z123 k M N (by omega : m + 1 + r = m + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z124]
    · refine sum_congr rfl fun p _ => ?_
      rw [z118, z123 k M N (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + 1 + 1 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl]
      congr 1
      have hcomm := z109 k M N (m + 1) (r + 1) t (p.1 + 1) (m - p.1) (by omega) (by omega)
      rw [hcomm]
      simp only [z148, z103, map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
      congr 1
      refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
      · have hlt := LinearMap.congr_fun
          (M.d_s_lt (p.1 + (r + 1)) ⟨t, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp; omega))
          (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1 + 1) = p.1 + (r + 1) + 1) (z127 k M (r + 1 + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + (r + 1) = m + (r + 1 + 1)) a)))
        simp only [LinearMap.comp_apply] at hlt
        rw [z159 k M (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z155 k M (by omega : p.1 + (r + 1 + 1) = p.1 + (r + 1) + 1) ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ rfl] at *
        rw [z124] at hlt
        rw [hlt, z44 k M m p.1 (r + 1) t (by omega) (by omega)]
        congr 3
        rw [z118, z159 k M (by omega : m + 1 + r = m + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z124]
      · have hfr := z37 k N p.1 m (r + 1) t (by omega) (by omega)
          (gradedCast k (obj := N.obj) (by omega : m + 1 + (r + 1) = m + (r + 1 + 1)) b)
        simpa only [z124, z118, z159 k N (by omega : m + 1 + r = m + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl] using hfr
lemma z97 (M N : z132 k) :
    ∀ (n r t : ℕ) (ht : t ≤ r) (z : M.obj (n + r) ⊗[k] N.obj (n + r)), gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + 1 + r + 1 = n + 1 + (r + 1)) (TensorProduct.map (M.s (n + 1 + r) ⟨t, by omega⟩) (N.s (n + 1 + r) ⟨t, by omega⟩) (z164 k M N r n z)) = z164 k M N (r + 1) n (gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + r + 1 = n + (r + 1)) (TensorProduct.map (M.s (n + r) ⟨t, by omega⟩) (N.s (n + r) ⟨t, by omega⟩) z)) := by
  intro n
  induction n with
  | zero =>
    intro r t ht z
    simp [z164]
  | succ m ih =>
    intro r t ht z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
    simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_neg, map_sum]
    refine congrArg₂ (· - ·) (congrArg Neg.neg ?_) ?_
    · rw [z125 k M N (by omega : m + 1 + (r + 1) = m + 1 + 1 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z118]
      have hcast : gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + (r + 1) + 1 = m + 1 + 1 + (r + 1)) (TensorProduct.map (M.s (m + 1 + (r + 1)) ⟨t, by omega⟩) (N.s (m + 1 + (r + 1)) ⟨t, by omega⟩) (z164 k M N (r + 1) m (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) (a ⊗ₜ[k] b)))) = gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + (r + 1 + 1) = m + 1 + 1 + (r + 1)) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + (r + 1) + 1 = m + 1 + (r + 1 + 1)) (TensorProduct.map (M.s (m + 1 + (r + 1)) ⟨t, by omega⟩) (N.s (m + 1 + (r + 1)) ⟨t, by omega⟩) (z164 k M N (r + 1) m (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) (a ⊗ₜ[k] b))))) := by
        rw [z118]
      rw [hcast, ih (r + 1) t (by omega)]
      congr 2
      rw [z125 k M N (by omega : m + 1 + r = m + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z118, z118]
    · refine sum_congr rfl fun p _ => ?_
      rw [z125 k M N (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + 1 + 1 + r) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z118]
      rw [z105 k M N (m + 1) (r + 1) t (p.1 + 1) (m - p.1) (by omega) (by omega)]
      simp only [z148, z103, map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
      congr 2
      refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
      · have hss := LinearMap.congr_fun
          (M.s_s (p.1 + (r + 1)) ⟨t, by omega⟩ ⟨r, by omega⟩ (by dsimp; omega))
          (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a))
        simp only [LinearMap.comp_apply] at hss
        rw [z155 k M (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, ← hss]
        have hstep : gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 + 1 = p.1 + 1 + (r + 1 + 1)) (M.s (p.1 + (r + 1) + 1) (⟨r, by omega⟩ : Fin (p.1 + (r + 1) + 1)).succ (M.s (p.1 + (r + 1)) ⟨t, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))) = gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1 + 1) + 1 = p.1 + 1 + (r + 1 + 1)) (M.s (p.1 + (r + 1 + 1)) ⟨r + 1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + (r + 1 + 1)) (M.s (p.1 + (r + 1)) ⟨t, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a))))) := by
          rw [z155 k M (by omega : p.1 + (r + 1) + 1 = p.1 + (r + 1 + 1)) ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ rfl, z118]
          rfl
        rw [hstep, z41 k M m p.1 (r + 1) t (by omega) (by omega)]
        congr 3
        rw [z155 k M (by omega : m + 1 + r = m + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl, z118, z118]
      · have := z34 k N p.1 m (r + 1) t (by omega) (by omega)
          (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b)
        simpa only [z124, z118, z155 k N (by omega : m + 1 + r = m + (r + 1)) ⟨t, by omega⟩ ⟨t, by omega⟩ rfl] using this
lemma z96 (M : z132 k) :
    ∀ (n p r j : ℕ) (hp : p ≤ n) (hj : j < p) (x : M.obj (n - 1 + r)), z127 k M r n p hp (gradedCast k (obj := M.obj) (by omega : n - 1 + r + 1 = n + r) (M.s (n - 1 + r) ⟨j + r, by omega⟩ x)) = gradedCast k (obj := M.obj) (by omega : p - 1 + r + 1 = p + r) (M.s (p - 1 + r) ⟨j + r, by omega⟩ (z127 k M r (n - 1) (p - 1) (by omega) x)) := by
  intro n
  induction n with
  | zero => intro p r j hp hj; omega
  | succ m ih =>
    intro p r j hp hj x
    change z127 k M r (m + 1) p hp (gradedCast k (obj := M.obj) (by omega : m + r + 1 = m + 1 + r) (M.s (m + r) ⟨j + r, by omega⟩ x)) = gradedCast k (obj := M.obj) (by omega : p - 1 + r + 1 = p + r) (M.s (p - 1 + r) ⟨j + r, by omega⟩ (z127 k M r m (p - 1) (by omega) x))
    simp only [z127]
    by_cases heq : p = m + 1
    · subst heq
      simp only [dite_true, z118]
      cases m with
      | zero => rfl
      | succ m' =>
        change gradedCast k (obj := M.obj) (by omega : m' + 1 + r + 1 = m' + 1 + 1 + r) (M.s (m' + 1 + r) ⟨j + r, by omega⟩ x) = gradedCast k (obj := M.obj) (by omega : m' + 1 + r + 1 = m' + 1 + 1 + r) (M.s (m' + 1 + r) ⟨j + r, by omega⟩ (z127 k M r (m' + 1) (m' + 1) (by omega) x))
        simp only [z127, dite_true, z124]
    · simp only [heq, dite_false, LinearMap.comp_apply, z118, z124]
      have hgt := LinearMap.congr_fun (M.d_s_gt (m - 1 + r) ⟨m + 1 + r, by omega⟩ ⟨j + r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + r + 1) x)
      simp only [LinearMap.comp_apply] at hgt
      have hd : M.d (m + r) ⟨m + 1 + r, by omega⟩ (M.s (m + r) ⟨j + r, by omega⟩ x) = gradedCast k (obj := M.obj) (by omega : m - 1 + r + 1 = m + r) (M.s (m - 1 + r) ⟨j + r, by omega⟩ (M.d (m - 1 + r) ⟨m + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + r + 1) x))) := by
        have hs := z155 k M (by omega : m - 1 + r + 1 = m + r) ⟨j + r, by omega⟩ ⟨j + r, by omega⟩ rfl (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + r + 1) x)
        rw [z118, z124] at hs
        rw [hs, z159 k M (by omega : m - 1 + r + 1 = m + r) ⟨m + 1 + r, by omega⟩ ⟨m + 1 + r, by omega⟩ rfl, hgt]
        congr 2; exact congrArg (fun idx => M.d (m - 1 + r) idx _) (Fin.ext (by dsimp; omega))
      rw [hd, ih p r j (by omega) hj]
      congr 2
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      have hne : ¬ (p - 1 = m' + 1) := by omega
      simp only [z127, hne, dite_false, LinearMap.comp_apply]
      rfl
lemma z81 (N : z132 k) :
    ∀ (p n r j : ℕ) (hp : p ≤ n) (hj : p ≤ j) (hjn : j < n) (x : N.obj (n - 1 + r)), z120 k N r n p hp (gradedCast k (obj := N.obj) (by omega : n - 1 + r + 1 = n + r) (N.s (n - 1 + r) ⟨j + r, by omega⟩ x)) = gradedCast k (obj := N.obj) (by omega : n - p - 1 + r + 1 = n - p + r) (N.s (n - p - 1 + r) ⟨(j - p) + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : n - 1 - p + r = n - p - 1 + r) (z120 k N r (n - 1) p (by omega) x))) := by
  intro p
  induction p with
  | zero =>
    intro n r j hp hj hjn x
    simp only [z120, LinearMap.id_apply, Nat.sub_zero, z124]
  | succ p ih =>
    intro n r j hp hj hjn x
    cases n with
    | zero => omega
    | succ m =>
      change z120 k N r (m + 1) (p + 1) hp (gradedCast k (obj := N.obj) (by omega : m + r + 1 = m + 1 + r) (N.s (m + r) ⟨j + r, by omega⟩ x)) = gradedCast k (obj := N.obj) (by omega : m + 1 - (p + 1) - 1 + r + 1 = m + 1 - (p + 1) + r) (N.s (m + 1 - (p + 1) - 1 + r) ⟨(j - (p + 1)) + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m - (p + 1) + r = m + 1 - (p + 1) - 1 + r) (z120 k N r m (p + 1) (by omega) x)))
      simp only [z120, LinearMap.comp_apply, z118, z124]
      have hlt := LinearMap.congr_fun (N.d_s_lt (m - 1 + r) ⟨r, by omega⟩ ⟨j + r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := N.obj) (by omega : m + r = m - 1 + r + 1) x)
      simp only [LinearMap.comp_apply] at hlt
      have hd : N.d (m + r) ⟨r, by omega⟩ (N.s (m + r) ⟨j + r, by omega⟩ x) = gradedCast k (obj := N.obj) (by omega : m - 1 + r + 1 = m + r) (N.s (m - 1 + r) ⟨j - 1 + r, by omega⟩ (N.d (m - 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + r = m - 1 + r + 1) x))) := by
        have hs := z155 k N (by omega : m - 1 + r + 1 = m + r) ⟨j + r, by omega⟩ ⟨j + r, by omega⟩ rfl (gradedCast k (obj := N.obj) (by omega : m + r = m - 1 + r + 1) x)
        rw [z118, z124] at hs
        rw [hs, z159 k N (by omega : m - 1 + r + 1 = m + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, hlt]
        congr 1; exact congrArg (fun idx => N.s (m - 1 + r) idx _) (Fin.ext (by dsimp; omega))
      rw [hd, ih m r (j - 1) (by omega) (by omega) (by omega), z118]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      simp only [Nat.succ_eq_add_one, z120, LinearMap.comp_apply, z118]
      have hsr := z155 k N (by omega : m' + 1 - p - 1 + r = m' + 1 + 1 - (p + 1) - 1 + r) ⟨j - 1 - p + r, by omega⟩ ⟨j - (p + 1) + r, by omega⟩ (by dsimp; omega) (gradedCast k (obj := N.obj) (by omega : m' + 1 - 1 - p + r = m' + 1 - p - 1 + r) (z120 k N r (m' + 1 - 1) p (by omega) (N.d (m' + 1 - 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m' + 1 + r = m' + 1 - 1 + r + 1) x))))
      have hcast_eq : gradedCast k (obj := N.obj) (by omega : m' + 1 - p - 1 + r + 1 = m' + 1 + 1 - (p + 1) + r) (N.s (m' + 1 - p - 1 + r) ⟨j - 1 - p + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m' + 1 - 1 - p + r = m' + 1 - p - 1 + r) (z120 k N r (m' + 1 - 1) p (by omega) (N.d (m' + 1 - 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m' + 1 + r = m' + 1 - 1 + r + 1) x))))) = gradedCast k (obj := N.obj) (by omega : m' + 1 + 1 - (p + 1) - 1 + r + 1 = m' + 1 + 1 - (p + 1) + r) (gradedCast k (obj := N.obj) (by omega : m' + 1 - p - 1 + r + 1 = m' + 1 + 1 - (p + 1) - 1 + r + 1) (N.s (m' + 1 - p - 1 + r) ⟨j - 1 - p + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m' + 1 - 1 - p + r = m' + 1 - p - 1 + r) (z120 k N r (m' + 1 - 1) p (by omega) (N.d (m' + 1 - 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m' + 1 + r = m' + 1 - 1 + r + 1) x)))))) :=
        (z118 k (obj := N.obj) _ _ _).symm
      rw [hcast_eq, ← hsr, z118]
      refine congrArg (gradedCast k _) (congrArg (N.s _ _) ?_)
      have hsf : ∀ (a b : ℕ) (ha : a = m') (hab : a = b) (hp1 : p ≤ a) (hp2 : p ≤ b) (y : N.obj (a + r)) (z : N.obj (b + r)), z = gradedCast k (obj := N.obj) (by omega) y → gradedCast k (obj := N.obj) (by omega : a - p + r = m' + 1 + 1 - (p + 1) - 1 + r) (z120 k N r a p hp1 y) = gradedCast k (obj := N.obj) (by omega : b - p + r = m' + 1 + 1 - (p + 1) - 1 + r) (z120 k N r b p hp2 z) := by
        rintro a _ ha rfl hp1 hp2 y z rfl; rfl
      refine hsf (m' + 1 - 1) m' (add_sub_cancel m' 1) (add_sub_cancel m' 1) (by omega) (by omega) _ _ ?_
      have hd := z159 k N (by omega : m' + 1 - 1 + r = m' + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (gradedCast k (obj := N.obj) (by omega : m' + 1 + r = m' + 1 - 1 + r + 1) x)
      simpa only [z118] using hd
lemma z95 (M N : z132 k) :
    ∀ (n r : ℕ) (i : Fin n) (z : M.obj (n - 1 + r) ⊗[k] N.obj (n - 1 + r)), z164 k M N r n (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by have := i.pos; omega : n - 1 + r + 1 = n + r) (TensorProduct.map (M.s (n - 1 + r) ⟨i.1 + r, by omega⟩) (N.s (n - 1 + r) ⟨i.1 + r, by omega⟩) z)) ∈ z108 k M N r (n + 1) := by
  intro n
  induction n with
  | zero => intro r i; exact Fin.elim0 i
  | succ m ih =>
    intro r i z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
    change z164 k M N r (m + 1) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.s (m + r) ⟨i.1 + r, by omega⟩) (N.s (m + r) ⟨i.1 + r, by omega⟩) (a ⊗ₜ[k] b))) ∈ z108 k M N r (m + 1 + 1)
    simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ => ?_)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [Fin.val_zero, zero_add]
        rw [z118, ← z97 k M N m r r le_rfl (a ⊗ₜ[k] b), z118]
        exact z28 k M N r (m + 1) _
      · have hs :
            gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.s (m + r) ⟨j.succ.1 + r, by omega⟩) (N.s (m + r) ⟨j.succ.1 + r, by omega⟩) (a ⊗ₜ[k] b))) =
            gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by have := j.pos; omega : m - 1 + (r + 1) + 1 = m + (r + 1)) (TensorProduct.map (M.s (m - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩) (N.s (m - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by have := j.pos; omega : m + r = m - 1 + (r + 1)) (a ⊗ₜ[k] b))) := by
          rw [z118, z125 k M N (by have := j.pos; omega : m + r = m - 1 + (r + 1)) ⟨j.succ.1 + r, by have := j.2; omega⟩ ⟨j.1 + (r + 1), by have := j.2; omega⟩ (by simp; omega), z118]
        rw [hs]
        exact z13 k M N r (m + 1) (ih (r + 1) j _)
    · simp only [z148, z118, z103, map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [Fin.val_zero, zero_add]
        rw [← z41 k M m p.1 r r (by omega) le_rfl a]
        have hss := LinearMap.congr_fun (M.s_s (p.1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ le_rfl) (z127 k M r m p.1 (by omega) a)
        simp only [LinearMap.comp_apply] at hss
        have hleft : gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + r + 1 = p.1 + (r + 1)) (M.s (p.1 + r) ⟨r, by omega⟩ (z127 k M r m p.1 (by omega) a)))) = gradedCast k (obj := M.obj) (by omega : p.1 + 1 - 1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + 1 - 1 + (r + 1)) ⟨0 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + r + 1 = p.1 + 1 - 1 + (r + 1)) (M.s (p.1 + r) ⟨r, by omega⟩ (z127 k M r m p.1 (by omega) a)))) := by
          rw [z155 k M (by omega : p.1 + r + 1 = p.1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, ← hss, z155 k M (by omega : p.1 + r + 1 = p.1 + 1 - 1 + (r + 1)) ⟨(⟨r, by omega⟩ : Fin (p.1 + r + 1)).succ.1, by omega⟩ ⟨0 + (r + 1), by omega⟩ (by dsimp; omega), z118]
        rw [hleft]
        simpa only [z118] using z31 k M N r (by omega : p.1 + 1 + (m - p.1) + 1 = m + 1 + 1) (z13 k M N r (p.1 + 1 + (m - p.1)) (z57 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) ⟨0, Nat.succ_pos _⟩ _ _))
      · by_cases hjp : j.1 < p.1
        · have hsM :
              gradedCast k (obj := M.obj) (by omega : m + r + 1 = m + (r + 1)) (M.s (m + r) ⟨j.succ.1 + r, by omega⟩ a) =
              gradedCast k (obj := M.obj) (by omega : m - 1 + (r + 1) + 1 = m + (r + 1)) (M.s (m - 1 + (r + 1)) ⟨j.1 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + (r + 1)) a)) := by
            rw [z155 k M (by omega : m + r = m - 1 + (r + 1)) ⟨j.succ.1 + r, by omega⟩ ⟨j.1 + (r + 1), by omega⟩ (by simp; omega), z118]
          rw [hsM, z96 k M m p.1 (r + 1) j.1 (by omega) hjp]
          have hss := LinearMap.congr_fun (M.s_s (p.1 - 1 + (r + 1)) ⟨r, by omega⟩ ⟨j.1 + (r + 1), by omega⟩ (by dsimp; omega)) (z127 k M (r + 1) (m - 1) (p.1 - 1) (by omega) (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + (r + 1)) a))
          simp only [LinearMap.comp_apply] at hss
          have hleft : gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 - 1 + (r + 1) + 1 = p.1 + (r + 1)) (M.s (p.1 - 1 + (r + 1)) ⟨j.1 + (r + 1), by omega⟩ (z127 k M (r + 1) (m - 1) (p.1 - 1) (by omega) (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + (r + 1)) a))))) = gradedCast k (obj := M.obj) (by omega : p.1 + 1 - 1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + 1 - 1 + (r + 1)) ⟨(j.1 + 1) + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 - 1 + (r + 1) + 1 = p.1 + 1 - 1 + (r + 1)) (M.s (p.1 - 1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) (m - 1) (p.1 - 1) (by omega) (gradedCast k (obj := M.obj) (by omega : m + r = m - 1 + (r + 1)) a))))) := by
            rw [z155 k M (by omega : p.1 - 1 + (r + 1) + 1 = p.1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, ← hss, z155 k M (by omega : p.1 - 1 + (r + 1) + 1 = p.1 + 1 - 1 + (r + 1)) ⟨(⟨j.1 + (r + 1), by omega⟩ : Fin (p.1 - 1 + (r + 1) + 1)).succ.1, by omega⟩ ⟨j.1 + 1 + (r + 1), by omega⟩ (by dsimp; omega), z118]
          rw [hleft]
          simpa only [z118] using z31 k M N r (by omega : p.1 + 1 + (m - p.1) + 1 = m + 1 + 1) (z13 k M N r (p.1 + 1 + (m - p.1)) (z57 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) ⟨j.1 + 1, by omega⟩ _ _))
        · have hsN :
              gradedCast k (obj := N.obj) (by omega : m + r + 1 = m + (r + 1)) (N.s (m + r) ⟨j.succ.1 + r, by omega⟩ b) =
              gradedCast k (obj := N.obj) (by have := j.pos; omega : m - 1 + (r + 1) + 1 = m + (r + 1)) (N.s (m - 1 + (r + 1)) ⟨j.1 + (r + 1), by have := j.2; omega⟩ (gradedCast k (obj := N.obj) (by have := j.pos; omega : m + r = m - 1 + (r + 1)) b)) := by
            rw [z155 k N (by have := j.pos; omega : m + r = m - 1 + (r + 1)) ⟨j.succ.1 + r, by have := j.2; omega⟩ ⟨j.1 + (r + 1), by have := j.2; omega⟩ (by simp; omega), z118]
          rw [hsN, z81 k N p.1 m (r + 1) j.1 (by omega) (by omega) j.2]
          simpa only [z118] using z31 k M N r (by omega : p.1 + 1 + (m - p.1) + 1 = m + 1 + 1) (z13 k M N r (p.1 + 1 + (m - p.1)) (z46 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) ⟨j.1 - p.1, by omega⟩ _ _))
lemma z87 (M : z132 k) :
    ∀ (n p r i : ℕ) (hp : p ≤ n) (hi : i ≤ p) (x : M.obj (n + 1 + r)), z127 k M r n p hp (M.d (n + r) ⟨i + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : n + 1 + r = n + r + 1) x)) = M.d (p + r) ⟨i + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + r + 1) (z127 k M r (n + 1) (p + 1) (by omega) x)) := by
  intro n
  induction n with
  | zero =>
    intro p r i hp hi x
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [z127, dite_true, LinearMap.id_apply, z118]
  | succ m ih =>
    intro p r i hp hi x
    by_cases heq : p = m + 1
    · subst heq
      simp only [z127, dite_true, z124]
    · have hne2 : ¬ (p + 1 = m + 1 + 1) := by omega
      rw [show z127 k M r (m + 1) p hp = (z127 k M r m p (by omega)).comp ((M.d (m + r) ⟨m + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + r + 1))) by
            simp only [z127, heq, dite_false],
          show z127 k M r (m + 1 + 1) (p + 1) (by omega) = (z127 k M r (m + 1) (p + 1) (by omega)).comp ((M.d (m + 1 + r) ⟨m + 1 + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1))) by
            simp only [z127, hne2, dite_false]]
      simp only [LinearMap.comp_apply]
      rw [← ih p r i (by omega) hi]
      congr 1
      have hdd := LinearMap.congr_fun (M.d_d (m + r) ⟨i + r, by omega⟩ ⟨m + 1 + r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : m + 1 + 1 + r = m + r + 2) x)
      simp only [LinearMap.comp_apply] at hdd
      rw [← z159 k M (by omega : m + 1 + r = m + r + 1) ⟨i + r, by omega⟩ ⟨i + r, by omega⟩ rfl, z118, ← hdd]
      congr 1
      rw [← z159 k M (by omega : m + 1 + r = m + r + 1) ⟨m + 1 + 1 + r, by omega⟩ (⟨m + 1 + r, by omega⟩ : Fin (m + r + 2)).succ (by dsimp; omega), z118]
lemma z86 (M : z132 k) :
    ∀ (n p r i : ℕ) (hp : p ≤ n) (_hi : p < i) (hin : i ≤ n + 1) (x : M.obj (n + 1 + r)), z127 k M r n p hp (M.d (n + r) ⟨i + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : n + 1 + r = n + r + 1) x)) = z127 k M r (n + 1) p (by omega) x := by
  intro n
  induction n with
  | zero =>
    intro p r i hp hi hin x
    have hp0 : p = 0 := by omega
    have hi1 : i = 1 := by omega
    subst hp0; subst hi1
    have hne : ¬ (0 = 0 + 1) := by omega
    simp only [z127, hne, dite_false, LinearMap.comp_apply, LinearMap.id_apply]
  | succ m ih =>
    intro p r i hp hi hin x
    have hne2 : ¬ (p = m + 1 + 1) := by omega
    by_cases heq : p = m + 1
    · subst heq
      have him : i = m + 1 + 1 := by omega
      subst him
      simp only [z127, dite_true, hne2, dite_false, LinearMap.comp_apply, z124]
    · rw [show z127 k M r (m + 1) p hp = (z127 k M r m p (by omega)).comp ((M.d (m + r) ⟨m + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + r + 1))) by
            simp only [z127, heq, dite_false],
          show z127 k M r (m + 1 + 1) p (by omega) = (z127 k M r (m + 1) p (by omega)).comp ((M.d (m + 1 + r) ⟨m + 1 + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1))) by
            simp only [z127, hne2, dite_false]]
      simp only [LinearMap.comp_apply]
      by_cases him : i = m + 1 + 1
      · subst him
        rw [show z127 k M r (m + 1) p (by omega) = (z127 k M r m p (by omega)).comp ((M.d (m + r) ⟨m + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + r + 1))) by
              simp only [z127, heq, dite_false]]
        rfl
      · rw [← ih p r i (by omega) hi (by omega)]
        congr 1
        have hdd := LinearMap.congr_fun (M.d_d (m + r) ⟨i + r, by omega⟩ ⟨m + 1 + r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : m + 1 + 1 + r = m + r + 2) x)
        simp only [LinearMap.comp_apply] at hdd
        rw [← z159 k M (by omega : m + 1 + r = m + r + 1) ⟨i + r, by omega⟩ ⟨i + r, by omega⟩ rfl, z118, ← hdd]
        congr 1
        rw [← z159 k M (by omega : m + 1 + r = m + r + 1) ⟨m + 1 + 1 + r, by omega⟩ (⟨m + 1 + r, by omega⟩ : Fin (m + r + 2)).succ (by dsimp; omega), z118]
private lemma z139 (M : z132 k) (r : ℕ) (x : M.obj (0 + 1 + r)) : z165 k M r 0 x = M.d (0 + r) ⟨0 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + 1 + r = 0 + r + 1) x) := by
  simp only [z165, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, LinearMap.comp_apply]
lemma z79 (N : z132 k) :
    ∀ (p n r i : ℕ) (hp : p ≤ n) (hi : i ≤ p) (x : N.obj (n + 1 + r)), z120 k N r n p hp (N.d (n + r) ⟨i + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : n + 1 + r = n + r + 1) x)) = gradedCast k (obj := N.obj) (by omega : n + 1 - (p + 1) + r = n - p + r) (z120 k N r (n + 1) (p + 1) (by omega) x) := by
  intro p
  induction p with
  | zero =>
    intro n r i hp hi x
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [z120, LinearMap.comp_apply, LinearMap.id_apply, Nat.sub_zero, z124, zero_add]
  | succ p ih =>
    intro n r i hp hi x
    cases n with
    | zero => omega
    | succ m =>
      simp only [z120, LinearMap.comp_apply]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [z118, zero_add]
      · have hdd := LinearMap.congr_fun
          (N.d_d (m + r) ⟨r, by omega⟩ ⟨i - 1 + r, by omega⟩ (by dsimp; omega))
          (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + r + 2) x)
        simp only [LinearMap.comp_apply] at hdd
        have hcomm : N.d (m + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) (N.d (m + 1 + r) ⟨i + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x))) = N.d (m + r) ⟨i - 1 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) (N.d (m + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x))) := by
          have h1 := z159 k N (by omega : m + 1 + r = m + r + 1) ⟨i + r, by omega⟩ ⟨(⟨i - 1 + r, by omega⟩ : Fin (m + r + 2)).succ.1, by omega⟩ (by dsimp; omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x)
          have h2 := z159 k N (by omega : m + 1 + r = m + r + 1) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x)
          rw [z118] at h1 h2
          rw [← h1, ← h2]
          exact hdd
        rw [hcomm, ih m r (i - 1) (by omega) (by omega)]
        simp only [z120, LinearMap.comp_apply, z118, z124]
lemma z82 (N : z132 k) :
    ∀ (p n r i : ℕ) (hp : p ≤ n) (hi : p < i) (hin : i ≤ n + 1) (x : N.obj (n + 1 + r)), z120 k N r n p hp (N.d (n + r) ⟨i + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : n + 1 + r = n + r + 1) x)) = N.d (n - p + r) ⟨(i - p) + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : n + 1 - p + r = n - p + r + 1) (z120 k N r (n + 1) p (by omega) x)) := by
  intro p
  induction p with
  | zero =>
    intro n r i hp hi hin x
    simp only [z120, LinearMap.id_apply, Nat.sub_zero]
  | succ p ih =>
    intro n r i hp hi hin x
    cases n with
    | zero => omega
    | succ m =>
      simp only [z120, LinearMap.comp_apply]
      have hdd := LinearMap.congr_fun (N.d_d (m + r) ⟨r, by omega⟩ ⟨i - 1 + r, by omega⟩ (by dsimp; omega)) (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + r + 2) x)
      simp only [LinearMap.comp_apply] at hdd
      have hcomm : N.d (m + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) (N.d (m + 1 + r) ⟨i + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x))) = N.d (m + r) ⟨i - 1 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + r + 1) (N.d (m + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x))) := by
        have h1 := z159 k N (by omega : m + 1 + r = m + r + 1) ⟨i + r, by omega⟩ ⟨(⟨i - 1 + r, by omega⟩ : Fin (m + r + 2)).succ.1, by omega⟩ (by dsimp; omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x)
        have h2 := z159 k N (by omega : m + 1 + r = m + r + 1) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (gradedCast k (obj := N.obj) (by omega : m + 1 + 1 + r = m + 1 + r + 1) x)
        rw [z118] at h1 h2
        rw [← h1, ← h2]
        exact hdd
      rw [hcomm, ih m r (i - 1) (by omega) (by omega) (by omega), ← z159 k N (by omega : m - p + r = m + 1 - (p + 1) + r) ⟨i - 1 - p + r, by omega⟩ ⟨i - (p + 1) + r, by omega⟩ (by dsimp; omega)]
      simp only [z118]
lemma z80 (M N : z132 k) (r n : ℕ) (p : Fin (n + 1)) (z : M.obj (n + 1 + r) ⊗[k] N.obj (n + 1 + r)) : z148 k M N r n p (z154 k M N r n (gradedCast k (obj := fun m => M.obj m ⊗[k] N.obj m) (by omega : n + 1 + r = n + r + 1) z)) = TensorProduct.map ((z169 k M r p.1).comp (gradedCast k (obj := M.obj) (by omega : p.1 + 1 + r = p.1 + r + 1))) (gradedCast k (obj := N.obj) (by omega : n + 1 - (p.1 + 1) + r = n - p.1 + r)) (z148 k M N r (n + 1) ⟨p.1 + 1, by omega⟩ z) + ((-1 : k) ^ p.1) • TensorProduct.map LinearMap.id ((z169 k N r (n - p.1)).comp (gradedCast k (obj := N.obj) (by omega : n + 1 - p.1 + r = n - p.1 + r + 1))) (z148 k M N r (n + 1) ⟨p.1, by omega⟩ z) := by
  refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp only [map_add, smul_add, hu, hv]; abel)
  simp only [z148, z154, z169, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, z103, map_tmul, map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', tmul_smul, Finset.smul_sum]
  have hsplit_lhs : (∑ i : Fin (n + 2), ((-1 : k) ^ i.1) • (z127 k M r n p.1 (by omega) (M.d (n + r) ⟨i.1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega) a)) ⊗ₜ[k] z120 k N r n p.1 (by omega) (N.d (n + r) ⟨i.1 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) b)))) = (∑ i : Fin (p.1 + 1), ((-1 : k) ^ i.1) • (M.d (p.1 + r) ⟨i.1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega) (z127 k M r (n + 1) (p.1 + 1) (by omega) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : n + 1 - (p.1 + 1) + r = n - p.1 + r) (z120 k N r (n + 1) (p.1 + 1) (by omega) b))) + (∑ j : Fin (n + 1 - p.1), ((-1 : k) ^ (p.1 + (j.1 + 1))) • (z127 k M r (n + 1) p.1 (by omega) a ⊗ₜ[k] N.d (n - p.1 + r) ⟨(j.1 + 1) + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) (z120 k N r (n + 1) p.1 (by omega) b)))) := by
    have hfin : n + 2 = (p.1 + 1) + (n + 1 - p.1) := by omega
    rw [← (finCongr hfin).symm.sum_comp, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun j _ => ?_)
    · simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [z87 k M n p.1 r i.1 (by omega) (by omega) a, z79 k N p.1 n r i.1 (by omega) (by omega) b]
    · simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      rw [z86 k M n p.1 r (p.1 + 1 + j.1) (by omega) (by omega) (by omega) a, z82 k N p.1 n r (p.1 + 1 + j.1) (by omega) (by omega) (by omega) b]
      have hidx : p.1 + 1 + j.1 = p.1 + (j.1 + 1) := by omega
      congr 1
      · rw [hidx]
      · congr 1; congr 1; exact congrArg (N.d (n - p.1 + r)) (Fin.ext (by dsimp; omega))
  rw [hsplit_lhs]
  conv_rhs =>
    arg 1
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2
    rw [Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul]
  have hseam : ((-1 : k) ^ (p.1 + 1)) • (M.d (p.1 + r) ⟨p.1 + 1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega) (z127 k M r (n + 1) (p.1 + 1) (by omega) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : n + 1 - (p.1 + 1) + r = n - p.1 + r) (z120 k N r (n + 1) (p.1 + 1) (by omega) b)) + ((-1 : k) ^ p.1) • (z127 k M r (n + 1) p.1 (by omega) a ⊗ₜ[k] N.d (n - p.1 + r) ⟨0 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) (z120 k N r (n + 1) p.1 (by omega) b))) = 0 := by
    have hback_seam : M.d (p.1 + r) ⟨p.1 + 1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega) (z127 k M r (n + 1) (p.1 + 1) (by omega) a)) = z127 k M r (n + 1) p.1 (by omega) a := by
      have haux : ∀ (m q : ℕ) (hq : q ≤ m) (x : M.obj (m + 1 + r)), M.d (q + r) ⟨q + 1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : q + 1 + r = q + r + 1) (z127 k M r (m + 1) (q + 1) (by omega) x)) = z127 k M r (m + 1) q (by omega) x := by
        intro m
        induction m with
        | zero =>
          intro q hq x
          have hq0 : q = 0 := by omega
          subst hq0
          have hne : ¬ (0 = 0 + 1) := by omega
          simp only [z127, hne, dite_false, dite_true, LinearMap.comp_apply, LinearMap.id_apply, z124]
        | succ m ih =>
          intro q hq x
          by_cases heq : q = m + 1
          · subst heq
            have hne : ¬ (m + 1 = m + 1 + 1) := by omega
            simp only [z127, hne, dite_false, dite_true, LinearMap.comp_apply, z124]
          · have hne1 : ¬ (q = m + 1 + 1) := by omega
            have hne2 : ¬ (q + 1 = m + 1 + 1) := by omega
            simp only [z127, hne1, hne2, dite_false, LinearMap.comp_apply]
            exact ih q (by omega) (M.d (m + 1 + r) ⟨m + 1 + 1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega) x))
      exact haux n p.1 (by omega) a
    have hfront_seam : N.d (n - p.1 + r) ⟨0 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) (z120 k N r (n + 1) p.1 (by omega) b)) = gradedCast k (obj := N.obj) (by omega : n + 1 - (p.1 + 1) + r = n - p.1 + r) (z120 k N r (n + 1) (p.1 + 1) (by omega) b) := by
      have hcomm : ∀ (q m : ℕ) (hq : q ≤ m) (y : N.obj (m + 1 + r)), N.d (m - q + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m + 1 - q + r = m - q + r + 1) (z120 k N r (m + 1) q (by omega) y)) = gradedCast k (obj := N.obj) (by omega : m + 1 - (q + 1) + r = m - q + r) (z120 k N r (m + 1) (q + 1) (by omega) y) := by
        intro q
        induction q with
        | zero =>
          intro m hq y
          simp only [z120, LinearMap.comp_apply, LinearMap.id_apply, Nat.sub_zero, z124]
        | succ q ihq =>
          intro m hq y
          cases m with
          | zero => omega
          | succ m' =>
            simp only [z120, LinearMap.comp_apply, z118]
            have hd := z159 k N (by omega : m' - q + r = m' + 1 - (q + 1) + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (gradedCast k (obj := N.obj) (by omega : m' + 1 - q + r = m' - q + r + 1) (z120 k N r (m' + 1) q (by omega) (N.d (m' + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) y))))
            simp only [z118] at hd
            rw [hd, ihq m' (by omega), z118]
            simp only [z120, LinearMap.comp_apply, z118]
      have h0 : (⟨0 + r, by omega⟩ : Fin (n - p.1 + r + 2)) = ⟨r, by omega⟩ := Fin.ext (by simp)
      rw [h0]
      exact hcomm p.1 n (by omega) b
    rw [hback_seam, hfront_seam, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  have hsum2 : (∑ j : Fin (n - p.1 + 1), ((-1 : k) ^ p.1) • (((-1 : k) ^ (j.1 + 1)) • (z127 k M r (n + 1) p.1 (by omega) a ⊗ₜ[k] N.d (n - p.1 + r) ⟨j.1 + 1 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) (z120 k N r (n + 1) p.1 (by omega) b))))) = (∑ j : Fin (n + 1 - p.1), ((-1 : k) ^ (p.1 + (j.1 + 1))) • (z127 k M r (n + 1) p.1 (by omega) a ⊗ₜ[k] N.d (n - p.1 + r) ⟨j.1 + 1 + r, by omega⟩ (gradedCast k (obj := N.obj) (by omega) (z120 k N r (n + 1) p.1 (by omega) b)))) := by
    have hfin' : n - p.1 + 1 = n + 1 - p.1 := by omega
    rw [← (finCongr hfin').sum_comp]
    refine sum_congr rfl fun j _ => ?_
    simp only [finCongr_apply, Fin.val_cast, smul_smul, ← pow_add]
  rw [hsum2]
  have hclean : ∀ {V : Type u} [AddCommGroup V] (S1 S2 T1 T2 : V), T1 + T2 = 0 → S1 + S2 = (S1 + T1) + (T2 + S2) := by
    intro _ _ S1 S2 T1 T2 h
    calc S1 + S2 = S1 + (T1 + T2) + S2 := by rw [h, add_zero]
      _ = (S1 + T1) + (T2 + S2) := by abel
  exact hclean _ _ _ _ hseam
lemma z45 (M : z132 k) :
    ∀ (m p r : ℕ) (hp : p ≤ m) (x : M.obj (m + 1 + r)), z127 k M r (m + 1) (p + 1) (by omega) x = gradedCast k (obj := M.obj) (by omega : p + (r + 1) = p + 1 + r) (z127 k M (r + 1) m p hp (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) x)) := by
  intro m
  induction m with
  | zero =>
    intro p r hp x
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [z127, dite_true, LinearMap.id_apply, z118]
  | succ m' ih =>
    intro p r hp x
    by_cases heq : p = m' + 1
    · subst heq
      simp only [z127, dite_true, z118]
    · have hne1 : ¬ (p + 1 = m' + 1 + 1) := by omega
      rw [show z127 k M r (m' + 1 + 1) (p + 1) (by omega) = (z127 k M r (m' + 1) (p + 1) (by omega)).comp ((M.d (m' + 1 + r) ⟨m' + 1 + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m' + 1 + 1 + r = m' + 1 + r + 1))) by
            simp only [z127, hne1, dite_false],
          show z127 k M (r + 1) (m' + 1) p hp = (z127 k M (r + 1) m' p (by omega)).comp ((M.d (m' + (r + 1)) ⟨m' + 1 + (r + 1), by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m' + 1 + (r + 1) = m' + (r + 1) + 1))) by
            simp only [z127, heq, dite_false]]
      simp only [LinearMap.comp_apply]
      rw [ih p r (by omega)]
      congr 2
      rw [z159 k M (by omega : m' + 1 + r = m' + (r + 1)) ⟨m' + 1 + 1 + r, by omega⟩ ⟨m' + 1 + (r + 1), by omega⟩ (by dsimp; omega)]
lemma z49 (M : z132 k) (r m : ℕ) (x : M.obj (m + 1 + r)) : z127 k M r (m + 1) 0 (Nat.zero_le _) x = M.d (0 + r) ⟨r + 1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1) (z127 k M (r + 1) m 0 (Nat.zero_le _) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) x))) := by
  induction m with
  | zero =>
    have hne : ¬ (0 = 0 + 1) := by omega
    simp only [z127, hne, dite_false, LinearMap.comp_apply, LinearMap.id_apply, z124]
    exact congrArg (fun idx => M.d (0 + r) idx _) (Fin.ext (by dsimp; omega))
  | succ m' ih =>
    have hne : ¬ (0 = m' + 1 + 1) := by omega
    have hne2 : ¬ (0 = m' + 1) := by omega
    rw [show z127 k M r (m' + 1 + 1) 0 (Nat.zero_le _) = (z127 k M r (m' + 1) 0 (Nat.zero_le _)).comp ((M.d (m' + 1 + r) ⟨m' + 1 + 1 + r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m' + 1 + 1 + r = m' + 1 + r + 1))) by
          simp only [z127, hne, dite_false],
        show z127 k M (r + 1) (m' + 1) 0 (Nat.zero_le _) = (z127 k M (r + 1) m' 0 (Nat.zero_le _)).comp ((M.d (m' + (r + 1)) ⟨m' + 1 + (r + 1), by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m' + 1 + (r + 1) = m' + (r + 1) + 1))) by
          simp only [z127, hne2, dite_false]]
    simp only [LinearMap.comp_apply]
    rw [ih]
    congr 3
    rw [z159 k M (by omega : m' + 1 + r = m' + (r + 1)) ⟨m' + 1 + 1 + r, by omega⟩ ⟨m' + 1 + (r + 1), by omega⟩ (by dsimp; omega)]
lemma z39 (N : z132 k) (r m p : ℕ) (hp : p ≤ m) (x : N.obj (m + 1 + r)) : z120 k N r (m + 1) (p + 1) (by omega) x = gradedCast k (obj := N.obj) (by omega : m - p + r = m + 1 - (p + 1) + r) (N.d (m - p + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m - p + (r + 1) = m - p + r + 1) (z120 k N (r + 1) m p hp (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) x)))) := by
  simp only [z120, LinearMap.comp_apply]
  congr 1
  rw [z37 k N p m r r hp le_rfl, z118]
lemma z94 (M N : z132 k) :
    ∀ (m r : ℕ) (z : M.obj (m + 1 + r) ⊗[k] N.obj (m + 1 + r)), z - ∑ q : Fin (m + 2), gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : q.1 + (m + 1 - q.1) + r = m + 1 + r) (z166 k M N r q.1 (m + 1 - q.1) (z148 k M N r (m + 1) q z)) = z154 k M N r (m + 1) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + 1 + r = m + 1 + r + 1) (z164 k M N r (m + 1) z)) + z164 k M N r m (z154 k M N r m (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + r + 1) z)) := by
  intro m
  induction m with
  | zero =>
    intro r z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by
        have hadd := congrArg₂ (· + ·) hu hv
        simp only [map_add, Finset.sum_add_distrib]
        rw [show u + v - (∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (0 + 1 - x.1) + r = 0 + 1 + r)) ((z166 k M N r x.1 (0 + 1 - x.1)) ((z148 k M N r (0 + 1) x) u)) + ∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (0 + 1 - x.1) + r = 0 + 1 + r)) ((z166 k M N r x.1 (0 + 1 - x.1)) ((z148 k M N r (0 + 1) x) v))) = (u - ∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (0 + 1 - x.1) + r = 0 + 1 + r)) ((z166 k M N r x.1 (0 + 1 - x.1)) ((z148 k M N r (0 + 1) x) u))) + (v - ∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (0 + 1 - x.1) + r = 0 + 1 + r)) ((z166 k M N r x.1 (0 + 1 - x.1)) ((z148 k M N r (0 + 1) x) v))) by abel, hadd]; abel)
    have hne01 : ¬ (0 = 0 + 1) := by omega
    simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply, add_zero]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, z148, z103, map_tmul, LinearMap.comp_apply, LinearMap.id_apply, z127, z120, dite_true, hne01, dite_false, z124, map_zero, neg_zero, zero_sub, map_neg]
    have hb0 := z115 k M N r 0 (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : 0 + 1 + 0 + (r + 1) = 0 + r + 2) (z166 k M N (r + 1) (0 + 1) 0 (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 0 + 1 + (r + 1)) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + 1 + r = 0 + (r + 1)) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 0 + 1 + r = 0 + (r + 1)) b)))
    rw [z118] at hb0
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.sub_zero, z127, z120, LinearMap.id_apply, z118]
    rw [hb0]
    simp only [map_sub]
    have h1 := z109 k M N 1 r r 1 0 rfl le_rfl (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 1 + (r + 1)) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b)
    have h2 := z67 k M N 0 (r + 1) 1 0 rfl (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 1 + (r + 1)) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a))) (gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b)
    rw [z123 k M N (by omega : 1 + 0 + r = 0 + r + 1) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, h1]
    simp only [map_tmul]
    have hds : M.d (1 + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 1 + (r + 1)) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a))) = a := by
      rw [z155 k M (by omega : 1 + r = 0 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118, z124]
      have := LinearMap.congr_fun (M.d_s_eq (1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) a
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
    rw [hds]
    have hbr := z116 k M r 0 a
    simp only [Nat.zero_lt_one, dite_true, lt_irrefl, dite_false, add_zero] at h2
    have h2' : z154 k M N (r + 1) 0 (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : 1 + 0 + (r + 1) = 0 + (r + 1) + 1) (z166 k M N (r + 1) 1 0 (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 1 + (r + 1)) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b))) = gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : 0 + 0 + (r + 1) = 0 + (r + 1)) (z166 k M N (r + 1) 0 0 (z169 k M (r + 1) 0 (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 0 + (r + 1) + 1) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a))) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b)) := by
      simpa only [z118] using h2
    have hcast2 : z154 k M N (r + 1) 0 (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : 1 + 0 + (r + 1) = 0 + r + 2) (z166 k M N (r + 1) 1 0 (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) + 1 = 1 + (r + 1)) (M.s (0 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b))) = gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : 0 + (r + 1) = 0 + r + 1) (z169 k M (r + 1) 0 (gradedCast k (obj := M.obj) (by omega : 1 + r + 1 = 0 + (r + 1) + 1) (M.s (1 + r) ⟨r, by omega⟩ a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b) := by
      have hs := z155 k M (by omega : 1 + r = 0 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl a
      simpa only [hs, z166, LinearMap.id_apply, z118, z124] using h2'
    rw [hcast2, hbr, TensorProduct.sub_tmul, map_sub, z118, z103, z118, z118, z124]
    have hez10 : z166 k M N r (0 + 1) 0 (a ⊗ₜ[k] N.d (0 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + (r + 1)) b)) =
        a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 0 + r + 1 = 1 + r) (N.s (0 + r) ⟨r, by omega⟩ (N.d (0 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : 1 + r = 0 + r + 1) b))) := by
      simp only [z166, LinearMap.comp_apply, map_tmul, LinearMap.id_apply, z103, z118, z124]
    have hez01 : z166 k M N r 0 (0 + 1) (M.d (0 + r) ⟨1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + r + 1) a) ⊗ₜ[k] b) = gradedCast k (obj := M.obj) (by omega : 0 + r + 1 = 1 + r) (M.s (0 + r) ⟨r, by omega⟩ (M.d (0 + r) ⟨1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + r + 1) a))) ⊗ₜ[k] b := by
      simp only [z166, LinearMap.comp_apply, map_tmul, LinearMap.id_apply, z103, z118, z124]
    simp only [z139, map_sub, z103, z118, z124]
    rw [hez10, hez01]
    have hdM : M.d (0 + r) ⟨0 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + r + 1) a) = M.d (0 + r) ⟨1 + r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + r + 1) a) :=
      congrArg (fun idx => M.d (0 + r) idx _) (Fin.ext (by dsimp; omega))
    rw [hdM]
    abel
  | succ m' ih =>
    intro r z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by
        have hadd := congrArg₂ (· + ·) hu hv
        simp only [map_add, Finset.sum_add_distrib]
        rw [show u + v - (∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (m' + 1 + 1 - x.1) + r = m' + 1 + 1 + r)) ((z166 k M N r x.1 (m' + 1 + 1 - x.1)) ((z148 k M N r (m' + 1 + 1) x) u)) + ∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (m' + 1 + 1 - x.1) + r = m' + 1 + 1 + r)) ((z166 k M N r x.1 (m' + 1 + 1 - x.1)) ((z148 k M N r (m' + 1 + 1) x) v))) = (u - ∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (m' + 1 + 1 - x.1) + r = m' + 1 + 1 + r)) ((z166 k M N r x.1 (m' + 1 + 1 - x.1)) ((z148 k M N r (m' + 1 + 1) x) u))) + (v - ∑ x, (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : x.1 + (m' + 1 + 1 - x.1) + r = m' + 1 + 1 + r)) ((z166 k M N r x.1 (m' + 1 + 1 - x.1)) ((z148 k M N r (m' + 1 + 1) x) v))) by abel, hadd]; abel)
    let m : ℕ := m' + 1
    let a' : M.obj (m + (r + 1)) :=
      gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a
    let b' : N.obj (m + (r + 1)) :=
      gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b
    let u : ∀ p : Fin (m + 1), M.obj (p.1 + (r + 1)) := fun p => z127 k M (r + 1) m p.1 (by omega) a'
    let v : ∀ p : Fin (m + 1), N.obj (m - p.1 + (r + 1)) := fun p => z120 k N (r + 1) m p.1 (by omega) b'
    have h1 : z154 k M N r (m + 1) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + r = m + 1 + r + 1) (z164 k M N r (m + 1) (a ⊗ₜ[k] b))) =
        - z164 k M N r m (TensorProduct.map (M.d (m + r) ⟨r, by omega⟩) (N.d (m + r) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + r + 1) (a ⊗ₜ[k] b))) - (∑ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m + 1 - (p.1 + 1)) + r = m + 1 + r) (z166 k M N r (p.1 + 1) (m + 1 - (p.1 + 1)) (z148 k M N r (m + 1) p.succ (a ⊗ₜ[k] b)))) + gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (z154 k M N (r + 1) m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + (r + 1) = m + (r + 1) + 1) (z164 k M N (r + 1) m (a' ⊗ₜ[k] b')))) + (∑ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (z154 k M N (r + 1) m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + (r + 1) + 1) (z166 k M N (r + 1) (p.1 + 1) (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] v p))))) := by
      have hb := z115 k M N r m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + r = m + r + 2) (z164 k M N r (m + 1) (a ⊗ₜ[k] b)))
      rw [z118] at hb
      rw [hb]
      simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_neg, map_sum, z148, z103, map_tmul, LinearMap.id_apply, z118]
      have hd_shi : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.d (m + r + 1) ⟨r, by omega⟩) (N.d (m + r + 1) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + (r + 1) = m + r + 2) (z164 k M N (r + 1) m (a' ⊗ₜ[k] b')))) = z164 k M N r m (TensorProduct.map (M.d (m + r) ⟨r, by omega⟩) (N.d (m + r) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + r + 1) (a ⊗ₜ[k] b))) := by
        have hds := z100 k M N m r r le_rfl (a' ⊗ₜ[k] b')
        rw [z124] at hds
        rw [z123 k M N (by omega : m + 1 + r = m + r + 1) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118, z124, hds]
        simp only [a', b', z103, z118]
      have hd_ez : ∀ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.d (m + r + 1) ⟨r, by omega⟩) (N.d (m + r + 1) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + r + 2) (z166 k M N (r + 1) (p.1 + 1) (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] v p)))) = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m + 1 - (p.1 + 1)) + r = m + 1 + r) (z166 k M N r (p.1 + 1) (m + 1 - (p.1 + 1)) (z127 k M r (m + 1) (p.1 + 1) (by omega) a ⊗ₜ[k] z120 k N r (m + 1) (p.1 + 1) (by omega) b)) := by
        intro p
        rw [z123 k M N (by omega : p.1 + 1 + (m - p.1) + r = m + r + 1) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118, z109 k M N (m + 1) r r (p.1 + 1) (m - p.1) (by omega) le_rfl]
        simp only [map_tmul]
        have hdsM : M.d (p.1 + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p))) = z127 k M r (m + 1) (p.1 + 1) (by omega) a := by
          rw [z45 k M m p.1 r (by omega) a]
          have hs1 := z155 k M (by omega : p.1 + (r + 1) = p.1 + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (u p)
          rw [← hs1]
          have := LinearMap.congr_fun (M.d_s_eq (p.1 + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p))
          simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
        have hdsN : N.d (m - p.1 + r) ⟨r, by omega⟩ (v p) = gradedCast k (obj := N.obj) (by omega : m + 1 - (p.1 + 1) + r = m - p.1 + r) (z120 k N r (m + 1) (p.1 + 1) (by omega) b) := by
          rw [z39 k N r m p.1 (by omega) b, z118, z124]
          rfl
        rw [hdsM, hdsN]
        have hraw : ∀ (q1 q2 : ℕ) (hq : q1 = q2) (h1 : p.1 + 1 + q1 = m + 1) (x : M.obj (p.1 + 1 + r)) (y1 : N.obj (q1 + r)) (y2 : N.obj (q2 + r)), y1 = gradedCast k (obj := N.obj) (by omega) y2 → gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + q1 + r = m + 1 + r) (z166 k M N r (p.1 + 1) q1 (x ⊗ₜ[k] y1)) = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + q2 + r = m + 1 + r) (z166 k M N r (p.1 + 1) q2 (x ⊗ₜ[k] y2)) := by
          rintro q1 _ rfl _ x y1 y2 rfl; rfl
        exact hraw (m - p.1) (m + 1 - (p.1 + 1)) (by omega) (by omega) _ _ _ rfl
      rw [hd_shi]
      have hsum_ez : (∑ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + r + 1 = m + 1 + r) (TensorProduct.map (M.d (m + r + 1) ⟨r, by omega⟩) (N.d (m + r + 1) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + r + 2) (z166 k M N (r + 1) (p.1 + 1) (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] v p))))) = (∑ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m + 1 - (p.1 + 1)) + r = m + 1 + r) (z166 k M N r (p.1 + 1) (m + 1 - (p.1 + 1)) (z127 k M r (m + 1) (p.1 + 1) (by omega) a ⊗ₜ[k] z120 k N r (m + 1) (p.1 + 1) (by omega) b))) :=
        sum_congr rfl fun p _ => hd_ez p
      dsimp only [u, v, a', b'] at hsum_ez
      rw [hsum_ez]
      simp only [a', b', Fin.val_succ, z103, map_tmul]
      abel
    have h2 : (∑ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (z154 k M N (r + 1) m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + (r + 1) + 1) (z166 k M N (r + 1) (p.1 + 1) (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] v p))))) = (∑ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + (m - p.1) + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) p.1 (m - p.1) (u p ⊗ₜ[k] v p)))) - gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : 0 + (m + 1 - 0) + r = m + 1 + r) (z166 k M N r 0 (m + 1 - 0) (z148 k M N r (m + 1) ⟨0, Nat.succ_pos _⟩ (a ⊗ₜ[k] b))) - (∑ q : Fin m, gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + (m' - q.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) (m' - q.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : q.1 + (r + 1) + 1 = q.1 + 1 + (r + 1))).comp (M.s (q.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (z148 k M N (r + 1) m' q (z154 k M N (r + 1) m' (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m' + (r + 1) + 1) (a' ⊗ₜ[k] b'))))))) := by
      have hterm : ∀ p : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (z154 k M N (r + 1) m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + (r + 1) + 1) (z166 k M N (r + 1) (p.1 + 1) (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] v p)))) = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + (m - p.1) + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) p.1 (m - p.1) (u p ⊗ₜ[k] v p))) - gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + (m - p.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p.1 (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + r + 1 = p.1 + (r + 1)) (M.s (p.1 + r) ⟨r, by omega⟩ (z165 k M r p.1 (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p)))) ⊗ₜ[k] v p)) + (if hp : 0 < m - p.1 then ((-1 : k) ^ (p.1 + 1)) • gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p.1 + 1) (m - p.1 - 1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] z169 k N (r + 1) (m - p.1 - 1) (gradedCast k (obj := N.obj) (by omega : m - p.1 + (r + 1) = m - p.1 - 1 + (r + 1) + 1) (v p))))
          else 0) := by
        intro p
        rw [z67 k M N m (r + 1) (p.1 + 1) (m - p.1) (by omega)]
        simp only [Nat.succ_pos, dite_true, map_add]
        have hbr := z116 k M r p.1 (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p))
        have hcast_s : gradedCast k (obj := M.obj) (by omega : p.1 + 1 + (r + 1) = p.1 + (r + 1) + 1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p))) = gradedCast k (obj := M.obj) (by omega : p.1 + 1 + r + 1 = p.1 + (r + 1) + 1) (M.s (p.1 + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p))) := by
          have hs1 := z155 k M (by omega : p.1 + (r + 1) = p.1 + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (u p)
          rw [← hs1]
        have hbr' : ∀ q' (hq : q' = p.1), z169 k M (r + 1) q' (gradedCast k (obj := M.obj) (by omega : p.1 + 1 + r + 1 = q' + (r + 1) + 1) (M.s (p.1 + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p)))) = gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = q' + (r + 1)) (u p) - gradedCast k (obj := M.obj) (by omega : p.1 + r + 1 = q' + (r + 1)) (M.s (p.1 + r) ⟨r, by omega⟩ (z165 k M r p.1 (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p)))) := by
          rintro _ rfl; simpa only [z118] using hbr
        rw [hcast_s, hbr' (p.1 + 1 - 1) (add_sub_cancel p.1 1), TensorProduct.sub_tmul, map_sub, map_sub, map_sub]
        refine congrArg₂ (· + ·) ?_ ?_
        · have hez_eq : ∀ q' (hq : q' = p.1) (x : M.obj (p.1 + (r + 1))), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q' + (m - p.1) + (r + 1) = m + 1 + r)
                (z166 k M N (r + 1) q' (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = q' + (r + 1)) x ⊗ₜ[k] v p)) =
              gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + (m - p.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p.1 (m - p.1) (x ⊗ₜ[k] v p)) := by
            rintro _ rfl x; rw [z124]
          simp only [z118]
          rw [hez_eq (p.1 + 1 - 1) (add_sub_cancel p.1 1), hez_eq (p.1 + 1 - 1) (add_sub_cancel p.1 1)]
          simp only [z124]
        · split_ifs
          · rw [map_smul, z118]
          · simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Fin.sum_univ_succ (f := fun p : Fin (m + 1) =>
            gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + (m - p.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p.1 (m - p.1) (gradedCast k (obj := M.obj) (by omega : p.1 + r + 1 = p.1 + (r + 1)) (M.s (p.1 + r) ⟨r, by omega⟩ (z165 k M r p.1 (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (u p)))) ⊗ₜ[k] v p)))]
      rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
            if hp : 0 < m - p.1 then ((-1 : k) ^ (p.1 + 1)) • gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (p.1 + 1) (m - p.1 - 1) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (u p)) ⊗ₜ[k] z169 k N (r + 1) (m - p.1 - 1) (gradedCast k (obj := N.obj) (by omega : m - p.1 + (r + 1) = m - p.1 - 1 + (r + 1) + 1) (v p))))
            else 0)]
      have hlast : ¬ (0 < m - (Fin.last m).1) := by simp
      simp only [hlast, dite_false, add_zero]
      have hp0 : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : (0 : Fin (m + 1)).1 + (m - (0 : Fin (m + 1)).1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (0 : Fin (m + 1)).1 (m - (0 : Fin (m + 1)).1) (gradedCast k (obj := M.obj) (by omega : (0 : Fin (m + 1)).1 + r + 1 = (0 : Fin (m + 1)).1 + (r + 1)) (M.s ((0 : Fin (m + 1)).1 + r) ⟨r, by omega⟩ (z165 k M r (0 : Fin (m + 1)).1 (gradedCast k (obj := M.obj) (by omega : (0 : Fin (m + 1)).1 + (r + 1) = (0 : Fin (m + 1)).1 + 1 + r) (u 0)))) ⊗ₜ[k] v 0)) = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : 0 + (m + 1 - 0) + r = m + 1 + r) (z166 k M N r 0 (m + 1 - 0) (z148 k M N r (m + 1) ⟨0, Nat.succ_pos _⟩ (a ⊗ₜ[k] b))) := by
        simp only [Nat.sub_zero, z148, z166, LinearMap.comp_apply, map_tmul, z120, LinearMap.id_apply, z118]
        congr 2; refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
        · simp only [Fin.val_zero, z49 k M r m a, u, a']
          simp only [z165]
          rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, pow_zero, one_smul]
          change M.s (0 + r) ⟨r, by omega⟩ (M.d (0 + r) ⟨0 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + 1 + r = 0 + r + 1) (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + 1 + r) _))) = M.s (0 + r) ⟨r, by omega⟩ (M.d (0 + r) ⟨r + 1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1) _))
          rw [z118]
          exact congrArg (fun idx => M.s (0 + r) ⟨r, by omega⟩ (M.d (0 + r) idx _)) (Fin.ext (by dsimp; omega))
        · dsimp only [v, b']
          simp only [Fin.val_zero]
          rfl
      have hcomb_q : (∑ q : Fin m, gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + (m' - q.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) (m' - q.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : q.1 + (r + 1) + 1 = q.1 + 1 + (r + 1))).comp (M.s (q.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (z148 k M N (r + 1) m' q (z154 k M N (r + 1) m' (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m' + (r + 1) + 1) (a' ⊗ₜ[k] b'))))))) = (∑ q : Fin m, gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.succ.1 + (m - q.succ.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) q.succ.1 (m - q.succ.1) (gradedCast k (obj := M.obj) (by omega : q.succ.1 + r + 1 = q.succ.1 + (r + 1)) (M.s (q.succ.1 + r) ⟨r, by omega⟩ (z165 k M r q.succ.1 (gradedCast k (obj := M.obj) (by omega : q.succ.1 + (r + 1) = q.succ.1 + 1 + r) (u q.succ)))) ⊗ₜ[k] v q.succ))) - (∑ q : Fin m,
            if hp : 0 < m - q.castSucc.1 then ((-1 : k) ^ (q.castSucc.1 + 1)) • gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.castSucc.1 + 1 + (m - q.castSucc.1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.castSucc.1 + 1) (m - q.castSucc.1 - 1) (gradedCast k (obj := M.obj) (by omega : q.castSucc.1 + (r + 1) + 1 = q.castSucc.1 + 1 + (r + 1)) (M.s (q.castSucc.1 + (r + 1)) ⟨r, by omega⟩ (u q.castSucc)) ⊗ₜ[k] z169 k N (r + 1) (m - q.castSucc.1 - 1) (gradedCast k (obj := N.obj) (by omega : m - q.castSucc.1 + (r + 1) = m - q.castSucc.1 - 1 + (r + 1) + 1) (v q.castSucc))))
            else 0) := by
        clear h1 ih hp0
        rw [← Finset.sum_sub_distrib]
        refine sum_congr rfl fun q _ => ?_
        have hqpos : 0 < m - q.castSucc.1 := by dsimp [m]; omega
        rw [dif_pos hqpos]
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [z80 k M N (r + 1) m' q (a' ⊗ₜ[k] b')]
        simp only [z148, map_tmul, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [z142]
          rw [z155 k M (by omega : q.1 + (r + 1) = q.1 + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118]
          have hraw_eq : ∀ u' (hu' : u' = m' - q.1) (x : M.obj (q.1 + 1 + (r + 1))) (y : N.obj (m' - q.1 + (r + 1))), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + (m' - q.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) (m' - q.1) (x ⊗ₜ[k] y)) = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + u' + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) u' (x ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega) y)) := by
            rintro _ rfl x y; rw [z124]
          have h1' := hraw_eq (m - (q.1 + 1)) (by dsimp [m]; omega) (gradedCast k (obj := M.obj) (by omega : q.1 + (r + 1) + 1 = q.1 + 1 + (r + 1)) (M.s (q.1 + (r + 1)) ⟨r, by omega⟩ (z169 k M (r + 1) q.1 (gradedCast k (obj := M.obj) (by omega : q.1 + 1 + (r + 1) = q.1 + (r + 1) + 1) (z127 k M (r + 1) (m' + 1) (q.1 + 1) (by omega) a'))))) (gradedCast k (obj := N.obj) (by omega : m' + 1 - (q.1 + 1) + (r + 1) = m' - q.1 + (r + 1)) (z120 k N (r + 1) (m' + 1) (q.1 + 1) (by omega) b'))
          dsimp only [m, u, v] at h1' ⊢
          simp only [z118, z124] at h1' ⊢
          exact h1'
        · have hsub : m - q.1 - 1 = m' - q.1 := by dsimp [m]; omega
          have hbr_eq : ∀ u' (hu' : u' = m' - q.1) (x : M.obj (q.1 + 1 + (r + 1))) (y : N.obj (m' - q.1 + (r + 1) + 1)), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + (m' - q.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) (m' - q.1) (x ⊗ₜ[k] z169 k N (r + 1) (m' - q.1) y)) = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + u' + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) u' (x ⊗ₜ[k] z169 k N (r + 1) u' (gradedCast k (obj := N.obj) (by omega) y))) := by
            rintro _ rfl x y; rw [z124]
          congr 1
          have h2' := hbr_eq (m - q.1 - 1) hsub (gradedCast k (obj := M.obj) (by omega : q.1 + (r + 1) + 1 = q.1 + 1 + (r + 1)) (M.s (q.1 + (r + 1)) ⟨r, by omega⟩ (u q.castSucc))) (gradedCast k (obj := N.obj) (by omega : m' + 1 - q.1 + (r + 1) = m' - q.1 + (r + 1) + 1) (z120 k N (r + 1) (m' + 1) q.1 (by omega) b'))
          dsimp only [m, u, v] at h2' ⊢
          simp only [z118] at h2' ⊢
          exact h2'
      rw [hp0]
      have hcomb_q' : (∑ i : Fin m, gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : i.succ.1 + (m - i.succ.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) i.succ.1 (m - i.succ.1) (gradedCast k (obj := M.obj) (by omega : i.succ.1 + r + 1 = i.succ.1 + (r + 1)) (M.s (i.succ.1 + r) ⟨r, by omega⟩ (z165 k M r i.succ.1 (gradedCast k (obj := M.obj) (by omega : i.succ.1 + (r + 1) = i.succ.1 + 1 + r) (u i.succ)))) ⊗ₜ[k] v i.succ))) = (∑ q : Fin m, gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + (m' - q.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) (m' - q.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : q.1 + (r + 1) + 1 = q.1 + 1 + (r + 1))).comp (M.s (q.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (z148 k M N (r + 1) m' q (z154 k M N (r + 1) m' (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m' + (r + 1) + 1) (a' ⊗ₜ[k] b'))))))) + (∑ q : Fin m,
            if hp : 0 < m - q.castSucc.1 then ((-1 : k) ^ (q.castSucc.1 + 1)) • gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.castSucc.1 + 1 + (m - q.castSucc.1 - 1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.castSucc.1 + 1) (m - q.castSucc.1 - 1) (gradedCast k (obj := M.obj) (by omega : q.castSucc.1 + (r + 1) + 1 = q.castSucc.1 + 1 + (r + 1)) (M.s (q.castSucc.1 + (r + 1)) ⟨r, by omega⟩ (u q.castSucc)) ⊗ₜ[k] z169 k N (r + 1) (m - q.castSucc.1 - 1) (gradedCast k (obj := N.obj) (by omega : m - q.castSucc.1 + (r + 1) = m - q.castSucc.1 - 1 + (r + 1) + 1) (v q.castSucc))))
            else 0) := by
        rw [hcomb_q]; abel
      rw [hcomb_q']
      abel
    have h3 : z164 k M N r m (z154 k M N r m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + r + 1) (a ⊗ₜ[k] b))) = z164 k M N r m (TensorProduct.map (M.d (m + r) ⟨r, by omega⟩) (N.d (m + r) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + r + 1) (a ⊗ₜ[k] b))) + gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r) (z164 k M N (r + 1) m' (z154 k M N (r + 1) m' (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m' + (r + 1) + 1) (a' ⊗ₜ[k] b')))) + (∑ q : Fin m, gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + 1 + (m' - q.1) + (r + 1) = m + 1 + r) (z166 k M N (r + 1) (q.1 + 1) (m' - q.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : q.1 + (r + 1) + 1 = q.1 + 1 + (r + 1))).comp (M.s (q.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (z148 k M N (r + 1) m' q (z154 k M N (r + 1) m' (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m' + (r + 1) + 1) (a' ⊗ₜ[k] b'))))))) := by
      have hb := z115 k M N r m' (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m' + r + 2) (a ⊗ₜ[k] b))
      rw [z118] at hb
      rw [hb, map_sub, map_sub]
      have hd_eq : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m' + r + 1 = m + r) (TensorProduct.map (M.d (m' + r + 1) ⟨r, by omega⟩) (N.d (m' + r + 1) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m' + r + 2) (a ⊗ₜ[k] b))) = TensorProduct.map (M.d (m + r) ⟨r, by omega⟩) (N.d (m + r) ⟨r, by omega⟩) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + r + 1) (a ⊗ₜ[k] b)) := by
        rw [← z123 k M N (by omega : m' + r + 1 = m + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118]
      rw [hd_eq]
      dsimp only [m]
      simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, z118]
      have ha'b' : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m' + 1 + (r + 1) = m' + (r + 1) + 1) (a' ⊗ₜ[k] b') = gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m' + 1 + 1 + r = m' + r + 2) (a ⊗ₜ[k] b) := by
        simp only [a', b', z103, z118]
      rw [ha'b']
      abel
    have hih := congrArg (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + (r + 1) = m + 1 + r)) (ih (r + 1) (a' ⊗ₜ[k] b'))
    simp only [map_sub, map_add, map_sum, z103, z118, z124, a', b'] at hih
    rw [h1, h2, h3]
    rw [Fin.sum_univ_succ (f := fun q : Fin (m + 2) =>
          gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : q.1 + (m + 1 - q.1) + r = m + 1 + r) (z166 k M N r q.1 (m + 1 - q.1) (z148 k M N r (m + 1) q (a ⊗ₜ[k] b))))]
    have h4 : ∀ {V : Type u} [AddCommGroup V] (Z S0 S1 T_dr T_bshi T_shib T_ezaw T_q : V), Z - T_ezaw = T_bshi + T_shib →
        Z - (S0 + S1) = (-T_dr - S1 + T_bshi + (T_ezaw - S0 - T_q)) + (T_dr + T_shib + T_q) := by
      intro _ _ Z S0 S1 T_dr T_bshi T_shib T_ezaw T_q h
      calc Z - (S0 + S1) = (Z - T_ezaw) + T_ezaw - S0 - S1 := by abel
        _ = (T_bshi + T_shib) + T_ezaw - S0 - S1 := by rw [h]
        _ = (-T_dr - S1 + T_bshi + (T_ezaw - S0 - T_q)) + (T_dr + T_shib + T_q) := by abel
    simp only [m, u, v, a', b', Fin.val_zero, Fin.val_succ, z148, z103, map_tmul, z118] at hih ⊢
    exact h4 _ _ _ _ _ _ _ _ hih
noncomputable def z134 (M N : z132 k) (r p q : ℕ) :
    Submodule k (M.obj (p + r) ⊗[k] N.obj (q + r)) :=
  LinearMap.range (TensorProduct.map (z133 k M r p).subtype LinearMap.id) ⊔
  LinearMap.range (TensorProduct.map LinearMap.id (z133 k N r q).subtype)
lemma z70 (M N : z132 k) (r p q : ℕ)
    {a : M.obj (p + r)} (ha : a ∈ z133 k M r p) (b : N.obj (q + r)) :
    a ⊗ₜ[k] b ∈ z134 k M N r p q :=
  Submodule.mem_sup_left ⟨⟨a, ha⟩ ⊗ₜ[k] b, rfl⟩
lemma z51 (M N : z132 k) (r p q : ℕ) (a : M.obj (p + r)) {b : N.obj (q + r)} (hb : b ∈ z133 k N r q) :
    a ⊗ₜ[k] b ∈ z134 k M N r p q :=
  Submodule.mem_sup_right ⟨a ⊗ₜ[k] ⟨b, hb⟩, rfl⟩
lemma z26 (M : z132 k) (r n : ℕ)
    {x : M.obj (n + (r + 1))} (hx : x ∈ z133 k M (r + 1) n) :
    gradedCast k (obj := M.obj) (by omega : n + (r + 1) = n + 1 + r) x ∈ z133 k M r (n + 1) := by
  cases n with
  | zero =>
    simp only [z133, Submodule.mem_bot] at hx
    subst hx; simp
  | succ m =>
    have hle : (z133 k M (r + 1) (m + 1)).map (gradedCast k (obj := M.obj) (by omega : m + 1 + (r + 1) = m + 1 + 1 + r)) ≤ z133 k M r (m + 1 + 1) := by
      rw [z133, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rw [← LinearMap.range_comp]
      refine le_trans ?_ (le_iSup (fun j : Fin (m + 1 + 1) =>
        LinearMap.range ((gradedCast k (obj := M.obj) (by omega : m + 1 + r + 1 = m + 1 + 1 + r)).comp (M.s (m + 1 + r) ⟨j.1 + r, by omega⟩))) ⟨i.1 + 1, by omega⟩)
      rintro _ ⟨w, rfl⟩
      refine ⟨gradedCast k (obj := M.obj) (by omega : m + (r + 1) = m + 1 + r) w, ?_⟩
      simp only [LinearMap.comp_apply, z118]
      rw [z155 k M (by omega : m + (r + 1) = m + 1 + r) ⟨i.1 + (r + 1), by omega⟩ ⟨i.1 + 1 + r, by omega⟩ (by dsimp; omega), z118]
    exact hle ⟨x, hx, rfl⟩
lemma z78 (M : z132 k) (r n : ℕ)
    {x : M.obj (n + (r + 1))} (hx : x ∈ z133 k M (r + 1) n) :
    M.d (n + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : n + (r + 1) = n + r + 1) x) ∈ z133 k M r n := by
  cases n with
  | zero =>
    simp only [z133, Submodule.mem_bot] at hx
    subst hx; simp
  | succ m =>
    have hle : (z133 k M (r + 1) (m + 1)).map ((M.d (m + 1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : m + 1 + (r + 1) = m + 1 + r + 1))) ≤ z133 k M r (m + 1) := by
      rw [z133, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rw [← LinearMap.range_comp]
      refine le_trans ?_ (le_iSup (fun j : Fin (m + 1) =>
        LinearMap.range ((gradedCast k (obj := M.obj) (by omega : m + r + 1 = m + 1 + r)).comp (M.s (m + r) ⟨j.1 + r, by omega⟩))) i)
      rintro _ ⟨w, rfl⟩
      refine ⟨M.d (m + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + (r + 1) = m + r + 1) w), ?_⟩
      simp only [LinearMap.comp_apply, z118]
      have hlt := LinearMap.congr_fun (M.d_s_lt (m + r) ⟨r, by omega⟩ ⟨i.1 + (r + 1), by omega⟩ (by dsimp; omega)) (gradedCast k (obj := M.obj) (by omega : m + (r + 1) = m + r + 1) w)
      simp only [LinearMap.comp_apply] at hlt
      have hs := z155 k M (by omega : m + (r + 1) = m + r + 1) ⟨i.1 + (r + 1), by omega⟩ ⟨i.1 + (r + 1), by omega⟩ rfl w
      have hd := z159 k M (by omega : m + r + 1 = m + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (M.s (m + r + 1) ⟨i.1 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : m + (r + 1) = m + r + 1) w))
      rw [hs, z118] at hd
      rw [hd, ← hs, hlt]
      congr 1
    exact hle ⟨x, hx, rfl⟩
lemma z75 (M N : z132 k) (r m : ℕ) (z : M.obj (m + 1 + r) ⊗[k] N.obj (m + 1 + r)) : z148 k M N r (m + 1) 0 z = TensorProduct.map ((M.d (0 + r) ⟨r + 1, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1))) (gradedCast k (obj := N.obj) (by omega : m - 0 + (r + 1) = m + 1 - 0 + r)) (z148 k M N (r + 1) m 0 (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) z)) := by
  change (z148 k M N r (m + 1) ⟨0, Nat.succ_pos _⟩) z = TensorProduct.map _ _ ((z148 k M N (r + 1) m ⟨0, Nat.succ_pos _⟩) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) z))
  refine TensorProduct.induction_on z (by rw [map_zero, map_zero, map_zero, map_zero]) (fun a b => ?_) (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, hu, hv])
  simp only [z148, z103, map_tmul, LinearMap.comp_apply]
  refine congrArg₂ (· ⊗ₜ[k] ·) (z49 k M r m a) ?_
  simp only [z120, LinearMap.id_apply, z118, z124]
lemma z77 (M N : z132 k) (r m : ℕ) (p : Fin (m + 1)) (z : M.obj (m + 1 + r) ⊗[k] N.obj (m + 1 + r)) : z148 k M N r (m + 1) p.succ z = TensorProduct.map (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - p.1 + r = m + 1 - (p.1 + 1) + r)).comp ((N.d (m - p.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - p.1 + (r + 1) = m - p.1 + r + 1)))) (z148 k M N (r + 1) m p (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) z)) := by
  refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
  simp only [z148, z103, map_tmul, LinearMap.comp_apply]
  refine congrArg₂ (· ⊗ₜ[k] ·) (z45 k M m p.1 r (by omega) a) (z39 k N r m p.1 (by omega) b)
lemma z19 (M N : z132 k) (r p q : ℕ)
    {w : M.obj (p + r) ⊗[k] N.obj (q + r)} (hw : w ∈ z134 k M N r p q) :
    z166 k M N r p q w ∈ z108 k M N r (p + q) := by
  have hle : (z134 k M N r p q).map (z166 k M N r p q) ≤ z108 k M N r (p + q) := by
    rw [z134, Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply]
      cases p with
      | zero =>
        have ha := a.2; simp only [z133, Submodule.mem_bot] at ha
        rw [ha, TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _
      | succ p' =>
        have hmem : a.1 ∈ z133 k M r (p' + 1) := a.2
        have hmap : (z133 k M r (p' + 1)).map ((z166 k M N r (p' + 1) q).comp (TensorProduct.mk k _ _ |>.flip b)) ≤ z108 k M N r (p' + 1 + q) := by
          rw [z133, Submodule.map_iSup]
          refine iSup_le fun i => ?_
          rintro _ ⟨_, ⟨a', rfl⟩, rfl⟩
          exact z57 k M N (p' + 1 + q) r (p' + 1) q rfl i a' b
        exact hmap ⟨a.1, hmem, rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply]
      cases q with
      | zero =>
        have hb := b.2; simp only [z133, Submodule.mem_bot] at hb
        rw [hb, TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _
      | succ q' =>
        have hmem : b.1 ∈ z133 k N r (q' + 1) := b.2
        have hmap : (z133 k N r (q' + 1)).map ((z166 k M N r p (q' + 1)).comp (TensorProduct.mk k _ _ a)) ≤ z108 k M N r (p + (q' + 1)) := by
          rw [z133, Submodule.map_iSup]
          refine iSup_le fun i => ?_
          rintro _ ⟨_, ⟨b', rfl⟩, rfl⟩
          exact z46 k M N (p + (q' + 1)) r p (q' + 1) rfl i a b'
        exact hmap ⟨b.1, hmem, rfl⟩
  exact hle ⟨w, hw, rfl⟩
lemma z29 (M N : z132 k) :
    ∀ (n r p q : ℕ) (hpq : p + q = n) (j : Fin (n + 1)) (a : M.obj (p + r)) (b : N.obj (q + r)), z148 k M N r n j (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + q + r = n + r) (z166 k M N r p q (a ⊗ₜ[k] b))) - (if hjp : j.1 = p then gradedCast k (obj := M.obj) (by omega : p + r = j.1 + r) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r = n - j.1 + r) b
      else 0) ∈ z134 k M N r j.1 (n - j.1) := by
  intro n
  induction n with
  | zero =>
    intro r p q hpq j a b
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hp0; subst hq0; subst hj0
    simp only [Fin.val_zero, dite_true, z166, z148, z127, z120, LinearMap.id_apply, map_tmul, Nat.sub_zero, z124, sub_self]
    exact Submodule.zero_mem (z134 k M N r 0 0)
  | succ m ih =>
    intro r p q hpq j a b
    have hmap0 : ∀ {w : M.obj (0 + (r + 1)) ⊗[k] N.obj (m - 0 + (r + 1))}, w ∈ z134 k M N (r + 1) 0 (m - 0) → TensorProduct.map ((M.d (0 + r) ⟨r + 1, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1))) (gradedCast k (obj := N.obj) (by omega : m - 0 + (r + 1) = m + 1 - 0 + r)) w ∈ z134 k M N r 0 (m + 1 - 0) := by
      intro w hw
      have hle : (z134 k M N (r + 1) 0 (m - 0)).map (TensorProduct.map ((M.d (0 + r) ⟨r + 1, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1))) (gradedCast k (obj := N.obj) (by omega : m - 0 + (r + 1) = m + 1 - 0 + r))) ≤ z134 k M N r 0 (m + 1 - 0) := by
        rw [z134, Submodule.map_sup]
        refine sup_le ?_ ?_
        · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
          refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
          have hx := x.2; simp only [z133, Submodule.mem_bot] at hx
          simp [hx]
        · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
          refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
          simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply, Nat.sub_zero]
          exact z51 k M N r 0 (m + 1) _ (z26 k N r m y.2)
      exact hle ⟨w, hw, rfl⟩
    have hmapS : ∀ (j' : Fin (m + 1)) {w : M.obj (j'.1 + (r + 1)) ⊗[k] N.obj (m - j'.1 + (r + 1))}, w ∈ z134 k M N (r + 1) j'.1 (m - j'.1) → TensorProduct.map (gradedCast k (obj := M.obj) (by omega : j'.1 + (r + 1) = j'.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r)).comp ((N.d (m - j'.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - j'.1 + (r + 1) = m - j'.1 + r + 1)))) w ∈ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
      intro j' w hw
      have hle : (z134 k M N (r + 1) j'.1 (m - j'.1)).map (TensorProduct.map (gradedCast k (obj := M.obj) (by omega : j'.1 + (r + 1) = j'.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r)).comp ((N.d (m - j'.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - j'.1 + (r + 1) = m - j'.1 + r + 1))))) ≤ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
        rw [z134, Submodule.map_sup]
        refine sup_le ?_ ?_
        · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
          refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
          simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply]
          exact z70 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) (z26 k M r j'.1 x.2) _
        · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
          refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
          simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply, LinearMap.comp_apply]
          have hmem := z78 k N r (m - j'.1) y.2
          exact z51 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) _ (z69 k N r (by omega : m - j'.1 = m + 1 - (j'.1 + 1)) hmem)
      exact hle ⟨w, hw, rfl⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · change (z148 k M N r (m + 1) ⟨0, Nat.succ_pos _⟩ (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + q + r = m + 1 + r) (z166 k M N r p q (a ⊗ₜ[k] b))) -
          if hjp : (0 : ℕ) = p then gradedCast k (obj := M.obj) (by omega : p + r = 0 + r) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + r = m + 1 - 0 + r) b
          else 0) ∈ z134 k M N r 0 (m + 1 - 0)
      have haw0 : z148 k M N r (m + 1) ⟨0, Nat.succ_pos _⟩ (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + q + r = m + 1 + r) (z166 k M N r p q (a ⊗ₜ[k] b))) = TensorProduct.map ((M.d (0 + r) ⟨r + 1, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1))) (gradedCast k (obj := N.obj) (by omega : m - 0 + (r + 1) = m + 1 - 0 + r)) (z148 k M N (r + 1) m ⟨0, Nat.succ_pos _⟩ (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : m + 1 + r = m + (r + 1)) (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + q + r = m + 1 + r) (z166 k M N r p q (a ⊗ₜ[k] b))))) :=
        z75 k M N r m _
      rw [haw0]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          simp only [dite_true, z166, LinearMap.comp_apply, map_tmul, z118, z124, Nat.sub_zero]
          have hih := ih (r + 1) 0 q (by omega) ⟨0, Nat.succ_pos _⟩ (M.s (0 + r) ⟨r, by omega⟩ a) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)
          simp only [dite_true, Nat.sub_zero, z124] at hih
          have hstep := hmap0 hih
          rw [map_sub] at hstep
          simp only [map_tmul, LinearMap.comp_apply, z118, z124, Nat.sub_zero] at hstep
          have hds := LinearMap.congr_fun (M.d_s_eq (0 + r) ⟨r + 1, by omega⟩ ⟨r, by omega⟩ (Or.inr rfl)) a
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at hds
          rw [hds] at hstep
          exact hstep
      | succ p =>
        have hjp_ne : ¬ ((0 : ℕ) = p + 1) := by omega
        rw [dif_neg hjp_ne, sub_zero]
        cases q with
        | zero =>
          simp only [z166, LinearMap.comp_apply, map_tmul, z118]
          have hih := ih (r + 1) p 0 (by omega) ⟨0, Nat.succ_pos _⟩ (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a) (N.s (0 + r) ⟨r, by omega⟩ b)
          have hstep := hmap0 hih
          rw [map_sub] at hstep
          by_cases hp0 : p = 0
          · subst hp0
            simp only [dite_true, map_tmul, LinearMap.comp_apply, z118, z124] at hstep
            have hdeg : M.d (0 + r) ⟨r + 1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1) (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + (r + 1)) a)) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : 0 + (r + 1) = m + 1 - 0 + r) (N.s (0 + r) ⟨r, by omega⟩ b) ∈ z134 k M N r 0 (m + 1 - 0) := by
              refine z51 k M N r 0 (m + 1 - 0) _ ?_
              have hm0 : m = 0 := by omega
              subst hm0
              refine Submodule.mem_iSup_of_mem ⟨0, Nat.zero_lt_one⟩ ⟨b, ?_⟩
              simp only [LinearMap.comp_apply]
              congr 1; exact congrArg (fun idx => N.s (0 + r) idx b) (Fin.ext (by simp))
            simpa only [Fin.zero_eta, Fin.val_zero, Nat.sub_zero, z118, sub_add_cancel] using Submodule.add_mem _ hstep hdeg
          · have hne0 : ¬ (0 = p) := by omega
            simp only [hne0, dite_false, map_zero, sub_zero] at hstep
            simpa only [Fin.zero_eta, Fin.val_zero, Nat.sub_zero] using hstep
        | succ q =>
          simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul, z118]
          refine Submodule.add_mem (z134 k M N r 0 (m + 1 - 0)) ?_ (Submodule.smul_mem (z134 k M N r 0 (m + 1 - 0)) _ ?_)
          · have hih := ih (r + 1) p (q + 1) (by omega) ⟨0, Nat.succ_pos _⟩
              (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a)
              (N.s (q + 1 + r) ⟨r, by omega⟩ b)
            have hstep := hmap0 hih
            rw [map_sub] at hstep
            by_cases hp0 : p = 0
            · subst hp0
              simp only [dite_true, map_tmul, LinearMap.comp_apply, z118, z124] at hstep
              have hdeg : M.d (0 + r) ⟨r + 1, by omega⟩ (gradedCast k (obj := M.obj) (by omega : 1 + r = 0 + r + 1) a) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + (r + 1) = m + 1 - 0 + r) (N.s (q + 1 + r) ⟨r, by omega⟩ b) ∈ z134 k M N r 0 (m + 1 - 0) := by
                refine z51 k M N r 0 (m + 1 - 0) _ ?_
                have hmq : q + 1 + 1 = m + 1 - 0 := by omega
                have hmem : gradedCast k (obj := N.obj) (by omega : q + 1 + r + 1 = q + 1 + 1 + r) (N.s (q + 1 + r) ⟨r, by omega⟩ b) ∈ z133 k N r (q + 1 + 1) := by
                  refine Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩ ⟨b, ?_⟩
                  simp only [LinearMap.comp_apply]
                  congr 1; exact congrArg (fun idx => N.s (q + 1 + r) idx b) (Fin.ext (by simp))
                simpa only [z118] using z69 k N r hmq hmem
              simpa only [sub_add_cancel] using Submodule.add_mem _ hstep hdeg
            · have hne0 : ¬ ((0 : ℕ) = p) := by omega
              rw [dif_neg hne0, map_zero, sub_zero] at hstep
              exact hstep
          · have hih := ih (r + 1) (p + 1) q (by omega) ⟨0, Nat.succ_pos _⟩
              (M.s (p + 1 + r) ⟨r, by omega⟩ a)
              (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)
            have hne0 : ¬ ((0 : ℕ) = p + 1) := by omega
            rw [dif_neg hne0, sub_zero] at hih
            exact hmap0 hih
    · rw [z77]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          have hne : ¬ (j'.succ.1 = 0) := by simp
          simp only [hne, dite_false, sub_zero, z166, LinearMap.comp_apply, map_tmul, z118]
          have hih := ih (r + 1) 0 q (by omega) j' (M.s (0 + r) ⟨r, by omega⟩ a) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)
          have hstep := hmapS j' hih
          rw [map_sub] at hstep
          by_cases hj0 : j'.1 = 0
          · simp only [hj0, dite_true, map_tmul, LinearMap.comp_apply, z118] at hstep
            have hdeg : gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = j'.1 + 1 + r) (M.s (0 + r) ⟨r, by omega⟩ a) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r) (N.d (m - j'.1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + 1 + r = m - j'.1 + r + 1) b)) ∈ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
              refine z70 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) ?_ _
              have hmem : gradedCast k (obj := M.obj) (by omega : 0 + r + 1 = 1 + r) (M.s (0 + r) ⟨r, by omega⟩ a) ∈ z133 k M r 1 := by
                refine Submodule.mem_iSup_of_mem ⟨0, Nat.zero_lt_one⟩ ⟨a, ?_⟩
                simp only [LinearMap.comp_apply]
                congr 1; exact congrArg (fun idx => M.s (0 + r) idx a) (Fin.ext (by simp))
              simpa only [z118] using z69 k M r (by omega : 1 = j'.1 + 1) hmem
            simpa only [Fin.val_succ, sub_add_cancel] using Submodule.add_mem _ hstep hdeg
          · simp only [hj0, dite_false, map_zero, sub_zero] at hstep
            exact hstep
      | succ p =>
        cases q with
        | zero =>
          simp only [z166, LinearMap.comp_apply, map_tmul, z118]
          have hih := ih (r + 1) p 0 (by omega) j' (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a) (N.s (0 + r) ⟨r, by omega⟩ b)
          have hstep := hmapS j' hih
          rw [map_sub] at hstep
          by_cases hjp : j'.1 = p
          · have hjp' : j'.succ.1 = p + 1 := by dsimp; omega
            simp only [hjp, hjp', dite_true, map_tmul, LinearMap.comp_apply, z118] at hstep ⊢
            have hds : N.d (m - j'.1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : 0 + (r + 1) = m - j'.1 + r + 1) (N.s (0 + r) ⟨r, by omega⟩ b)) = gradedCast k (obj := N.obj) (by omega : 0 + r = m - j'.1 + r) b := by
              rw [z159 k N (by omega : 0 + r = m - j'.1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl]
              have := LinearMap.congr_fun (N.d_s_eq (0 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) b
              simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
                congrArg (gradedCast k (obj := N.obj) (by omega : 0 + r = m - j'.1 + r)) this
            simpa only [Fin.val_succ, hds, z118] using hstep
          · have hjp' : ¬ (j'.succ.1 = p + 1) := by dsimp; omega
            simp only [hjp, hjp', dite_false, map_zero, sub_zero] at hstep ⊢
            exact hstep
        | succ q =>
          simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul, z118]
          have hih1 := ih (r + 1) p (q + 1) (by omega) j' (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a) (N.s (q + 1 + r) ⟨r, by omega⟩ b)
          have hih2 := ih (r + 1) (p + 1) q (by omega) j' (M.s (p + 1 + r) ⟨r, by omega⟩ a) (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)
          have hstep1 := hmapS j' hih1
          have hstep2 := hmapS j' hih2
          rw [map_sub] at hstep1 hstep2
          have hterm2 : TensorProduct.map (gradedCast k (obj := M.obj) (by omega : j'.1 + (r + 1) = j'.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r)).comp ((N.d (m - j'.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - j'.1 + (r + 1) = m - j'.1 + r + 1)))) (z148 k M N (r + 1) m j' (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + 1 + q + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) (p + 1) q (M.s (p + 1 + r) ⟨r, by omega⟩ a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)))) ∈ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
            by_cases hj : j'.1 = p + 1
            · simp only [hj, dite_true, map_tmul, LinearMap.comp_apply, z118] at hstep2
              have hdeg : gradedCast k (obj := M.obj) (by omega : p + 1 + (r + 1) = j'.1 + 1 + r) (M.s (p + 1 + r) ⟨r, by omega⟩ a) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r) (N.d (m - j'.1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + 1 + r = m - j'.1 + r + 1) b)) ∈ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
                refine z70 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) ?_ _
                have hmem : gradedCast k (obj := M.obj) (by omega : p + 1 + r + 1 = p + 1 + 1 + r) (M.s (p + 1 + r) ⟨r, by omega⟩ a) ∈ z133 k M r (p + 1 + 1) := by
                  refine Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩ ⟨a, ?_⟩
                  simp only [LinearMap.comp_apply]
                  congr 1; exact congrArg (fun idx => M.s (p + 1 + r) idx a) (Fin.ext (by simp))
                simpa only [z118] using z69 k M r (by omega : p + 1 + 1 = j'.1 + 1) hmem
              simpa only [sub_add_cancel] using Submodule.add_mem _ hstep2 hdeg
            · simp only [hj, dite_false, map_zero, sub_zero] at hstep2
              exact hstep2
          have hterm1 : TensorProduct.map (gradedCast k (obj := M.obj) (by omega : j'.1 + (r + 1) = j'.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r)).comp ((N.d (m - j'.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - j'.1 + (r + 1) = m - j'.1 + r + 1)))) (z148 k M N (r + 1) m j' (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + (q + 1) + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) p (q + 1) (gradedCast k (obj := M.obj) (by omega : p + 1 + r = p + (r + 1)) a ⊗ₜ[k] N.s (q + 1 + r) ⟨r, by omega⟩ b)))) - (if hjp : j'.1 + 1 = p + 1 then gradedCast k (obj := M.obj) (by omega : p + 1 + r = j'.1 + 1 + r) a ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q + 1 + r = m + 1 - (j'.1 + 1) + r) b
              else 0) ∈ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
            by_cases hjp : j'.1 = p
            · simp only [hjp, dite_true, map_tmul, LinearMap.comp_apply, z118] at hstep1 ⊢
              have hds : N.d (m - j'.1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : q + 1 + (r + 1) = m - j'.1 + r + 1) (N.s (q + 1 + r) ⟨r, by omega⟩ b)) = gradedCast k (obj := N.obj) (by omega : q + 1 + r = m - j'.1 + r) b := by
                rw [z159 k N (by omega : q + 1 + r = m - j'.1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl]
                have := LinearMap.congr_fun (N.d_s_eq (q + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ (Or.inl rfl)) b
                simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
                  congrArg (gradedCast k (obj := N.obj) (by omega : q + 1 + r = m - j'.1 + r)) this
              simpa only [hds, z118] using hstep1
            · have hjp' : ¬ (j'.1 + 1 = p + 1) := by omega
              simp only [hjp, hjp', dite_false, map_zero, sub_zero] at hstep1 ⊢
              exact hstep1
          simpa only [Fin.val_succ, add_sub_right_comm] using Submodule.add_mem _ hterm1 (Submodule.smul_mem _ _ hterm2)
lemma z62 (M N : z132 k) (r m : ℕ)
    {w : M.obj (0 + (r + 1)) ⊗[k] N.obj (m - 0 + (r + 1))}
    (hw : w ∈ z134 k M N (r + 1) 0 (m - 0)) :
    TensorProduct.map ((M.d (0 + r) ⟨r + 1, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1))) (gradedCast k (obj := N.obj) (by omega : m - 0 + (r + 1) = m + 1 - 0 + r)) w ∈ z134 k M N r 0 (m + 1 - 0) := by
  have hle : (z134 k M N (r + 1) 0 (m - 0)).map (TensorProduct.map ((M.d (0 + r) ⟨r + 1, by omega⟩).comp (gradedCast k (obj := M.obj) (by omega : 0 + (r + 1) = 0 + r + 1))) (gradedCast k (obj := N.obj) (by omega : m - 0 + (r + 1) = m + 1 - 0 + r))) ≤ z134 k M N r 0 (m + 1 - 0) := by
    rw [z134, Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      have hx := x.2; simp only [z133, Submodule.mem_bot] at hx
      simp [hx]
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply, Nat.sub_zero]
      exact z51 k M N r 0 (m + 1) _ (z26 k N r m y.2)
  exact hle ⟨w, hw, rfl⟩
lemma z71 (M N : z132 k) (r m : ℕ) (j' : Fin (m + 1))
    {w : M.obj (j'.1 + (r + 1)) ⊗[k] N.obj (m - j'.1 + (r + 1))}
    (hw : w ∈ z134 k M N (r + 1) j'.1 (m - j'.1)) :
    TensorProduct.map (gradedCast k (obj := M.obj) (by omega : j'.1 + (r + 1) = j'.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r)).comp ((N.d (m - j'.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - j'.1 + (r + 1) = m - j'.1 + r + 1)))) w ∈ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
  have hle : (z134 k M N (r + 1) j'.1 (m - j'.1)).map (TensorProduct.map (gradedCast k (obj := M.obj) (by omega : j'.1 + (r + 1) = j'.1 + 1 + r)) ((gradedCast k (obj := N.obj) (by omega : m - j'.1 + r = m + 1 - (j'.1 + 1) + r)).comp ((N.d (m - j'.1 + r) ⟨r, by omega⟩).comp (gradedCast k (obj := N.obj) (by omega : m - j'.1 + (r + 1) = m - j'.1 + r + 1))))) ≤ z134 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) := by
    rw [z134, Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply]
      exact z70 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) (z26 k M r j'.1 x.2) _
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply, LinearMap.comp_apply]
      have hmem := z78 k N r (m - j'.1) y.2
      exact z51 k M N r (j'.1 + 1) (m + 1 - (j'.1 + 1)) _ (z69 k N r (by omega : m - j'.1 = m + 1 - (j'.1 + 1)) hmem)
  exact hle ⟨w, hw, rfl⟩
lemma z3 (M N : z132 k) (r p q : ℕ)
    {w : M.obj (p + (r + 1)) ⊗[k] N.obj (q + (r + 1))}
    (hw : w ∈ z134 k M N (r + 1) p q) :
    TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : p + (r + 1) + 1 = p + 1 + (r + 1))).comp (M.s (p + (r + 1)) ⟨r, by omega⟩)) LinearMap.id w ∈ z134 k M N (r + 1) (p + 1) q := by
  have hle : (z134 k M N (r + 1) p q).map (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : p + (r + 1) + 1 = p + 1 + (r + 1))).comp (M.s (p + (r + 1)) ⟨r, by omega⟩)) LinearMap.id) ≤ z134 k M N (r + 1) (p + 1) q := by
    rw [z134, Submodule.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply, LinearMap.comp_apply]
      refine z70 k M N (r + 1) (p + 1) q ?_ y
      cases p with
      | zero =>
        have hx := x.2; simp only [z133, Submodule.mem_bot] at hx
        rw [hx, map_zero, map_zero]; exact Submodule.zero_mem _
      | succ p' =>
        have hmap : (z133 k M (r + 1) (p' + 1)).map ((gradedCast k (obj := M.obj) (by omega : p' + 1 + (r + 1) + 1 = p' + 1 + 1 + (r + 1))).comp (M.s (p' + 1 + (r + 1)) ⟨r, by omega⟩)) ≤ z133 k M (r + 1) (p' + 1 + 1) := by
          rw [z133, Submodule.map_iSup]
          refine iSup_le fun i => ?_
          rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
          refine Submodule.mem_iSup_of_mem ⟨i.1 + 1, by omega⟩ ⟨gradedCast k (obj := M.obj) (by omega : p' + (r + 1) + 1 = p' + 1 + (r + 1)) (M.s (p' + (r + 1)) ⟨r, by omega⟩ u), ?_⟩
          simp only [LinearMap.comp_apply]
          have hss := LinearMap.congr_fun (M.s_s (p' + (r + 1)) ⟨r, by omega⟩ ⟨i.1 + (r + 1), by omega⟩ (by dsimp; omega)) u
          simp only [LinearMap.comp_apply] at hss
          rw [z155 k M (by omega : p' + (r + 1) + 1 = p' + 1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, ← hss, z155 k M (by omega : p' + (r + 1) + 1 = p' + 1 + (r + 1)) ⟨(⟨i.1 + (r + 1), by omega⟩ : Fin (p' + (r + 1) + 1)).succ.1, by omega⟩ ⟨i.1 + 1 + (r + 1), by omega⟩ (by dsimp; omega)]
        exact hmap ⟨x.1, x.2, rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
      simp only [map_tmul, Submodule.coe_subtype, LinearMap.id_apply]
      exact z51 k M N (r + 1) (p + 1) q _ y.2
  exact hle ⟨w, hw, rfl⟩
lemma z25 (M N : z132 k) :
    ∀ (n r : ℕ) (j : Fin (n + 2)) (z : M.obj (n + r) ⊗[k] N.obj (n + r)), z148 k M N r (n + 1) j (z164 k M N r n z) ∈ z134 k M N r j.1 (n + 1 - j.1) := by
  intro n
  induction n with
  | zero =>
    intro r j z
    simp [z164]
  | succ m ih =>
    intro r j z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
    simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_neg, map_sum]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ => ?_)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [z75, z118, z124]
        exact z62 k M N r (m + 1) (ih (r + 1) ⟨0, Nat.succ_pos _⟩ _)
      · rw [z77, z118, z124]
        exact z71 k M N r (m + 1) j' (ih (r + 1) j' _)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [z75, z118]
        simp only [z148, z103, map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
        have hez := z29 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) ⟨0, Nat.succ_pos _⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))) (z120 k N (r + 1) m p.1 (by omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b))
        simp only [Nat.zero_ne_add_one, dite_false, sub_zero] at hez
        exact z62 k M N r (m + 1) hez
      · rw [z77, z118]
        simp only [z148, z103, map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
        have hez := z29 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) j' (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))) (z120 k N (r + 1) m p.1 (by omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b))
        have hstep := z71 k M N r (m + 1) j' hez
        rw [map_sub] at hstep
        by_cases hj : j'.1 = p.1 + 1
        · simp only [hj, dite_true, map_tmul, LinearMap.comp_apply, z118] at hstep
          have hdeg : gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = j'.1 + 1 + r) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a))) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : m + 1 - j'.1 + r = m + 1 + 1 - (j'.1 + 1) + r) (N.d (m + 1 - j'.1 + r) ⟨r, by omega⟩ (gradedCast k (obj := N.obj) (by omega : m - p.1 + (r + 1) = m + 1 - j'.1 + r + 1) (z120 k N (r + 1) m p.1 (by omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b)))) ∈ z134 k M N r (j'.1 + 1) (m + 1 + 1 - (j'.1 + 1)) := by
            refine z70 k M N r (j'.1 + 1) (m + 1 + 1 - (j'.1 + 1)) ?_ _
            have hj1 : j'.1 + 1 = p.1 + 1 + 1 := by omega
            have hmem : gradedCast k (obj := M.obj) (by omega : p.1 + 1 + r + 1 = p.1 + 1 + 1 + r) (M.s (p.1 + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))) ∈ z133 k M r (p.1 + 1 + 1) := by
              refine Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos _⟩ ⟨gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)), ?_⟩
              simp only [LinearMap.comp_apply]
              congr 1; exact congrArg (fun idx => M.s (p.1 + 1 + r) idx _) (Fin.ext (by simp))
            rw [z155 k M (by omega : p.1 + (r + 1) = p.1 + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118] at hmem
            have hmem' := z69 k M r hj1.symm hmem
            simpa only [z118] using hmem'
          simpa only [z148, Fin.val_succ, sub_add_cancel] using Submodule.add_mem (z134 k M N r (j'.1 + 1) (m + 1 + 1 - (j'.1 + 1))) hstep hdeg
        · simp only [hj, dite_false, map_zero, sub_zero] at hstep
          simpa only [z148, Fin.val_succ] using hstep
lemma z42 (M N : z132 k) :
    ∀ (n r p q : ℕ) (hpq : p + q = n) (a : M.obj (p + r)) (b : N.obj (q + r)), z164 k M N r n (gradedCast k (obj := fun u => M.obj u ⊗[k] N.obj u) (by omega : p + q + r = n + r) (z166 k M N r p q (a ⊗ₜ[k] b))) ∈ z108 k M N r (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro r p q hpq a b
    simp [z164]
  | succ m ih =>
    intro r p q hpq a b
    have hstep : ∀ {p1 q1 : ℕ} (hpq1 : p1 + q1 = m) (u : M.obj (p1 + (r + 1))) (v : N.obj (q1 + (r + 1))), z164 k M N r (m + 1) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + q1 + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v))) + gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + 1 + q1 + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (p1 + 1) q1 (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + (r + 1)) ⟨r, by omega⟩ u) ⊗ₜ[k] v)) ∈ z108 k M N r (m + 1 + 1) := by
      intro p1 q1 hpq1 u v
      simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, z118]
      have h1 : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + (r + 1) = m + 1 + 1 + r) (z164 k M N (r + 1) m (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + q1 + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v)))) ∈ z108 k M N r (m + 1 + 1) :=
        z13 k M N r (m + 1) (ih (r + 1) p1 q1 hpq1 u v)
      have h2 : (∑ j : Fin (m + 1), gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : j.1 + 1 + (m - j.1) + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (j.1 + 1) (m - j.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : j.1 + (r + 1) + 1 = j.1 + 1 + (r + 1))).comp (M.s (j.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (z148 k M N (r + 1) m j (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + q1 + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v))))))) - gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + 1 + q1 + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (p1 + 1) q1 (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + (r + 1)) ⟨r, by omega⟩ u) ⊗ₜ[k] v)) ∈ z108 k M N r (m + 1 + 1) := by
        have hsingle : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + 1 + q1 + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (p1 + 1) q1 (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + (r + 1)) ⟨r, by omega⟩ u) ⊗ₜ[k] v)) =
            ∑ j : Fin (m + 1),
              if hjp : j.1 = p1 then gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : j.1 + 1 + (m - j.1) + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (j.1 + 1) (m - j.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : j.1 + (r + 1) + 1 = j.1 + 1 + (r + 1))).comp (M.s (j.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) = j.1 + (r + 1)) u ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q1 + (r + 1) = m - j.1 + (r + 1)) v)))
              else 0 := by
          rw [Finset.sum_eq_single ⟨p1, by omega⟩]
          · have hq1 : m - p1 = q1 := by omega
            simp only [dite_true, map_tmul, LinearMap.comp_apply, LinearMap.id_apply, z124]
            subst hq1; rfl
          · intro j _ hj
            have hne : j.1 ≠ p1 := fun h => hj (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (mem_univ _) h
        rw [hsingle, ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun j _ => ?_
        have hez := z29 k M N m (r + 1) p1 q1 hpq1 j u v
        have hsr := z3 k M N r j.1 (m - j.1) hez
        have hmem := z19 k M N (r + 1) (j.1 + 1) (m - j.1) hsr
        have hcast := z13 k M N r (j.1 + 1 + (m - j.1)) hmem
        have heq : j.1 + 1 + (m - j.1) + 1 = m + 1 + 1 := by omega
        have hfin : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : j.1 + 1 + (m - j.1) + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (j.1 + 1) (m - j.1) (TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : j.1 + (r + 1) + 1 = j.1 + 1 + (r + 1))).comp (M.s (j.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id (z148 k M N (r + 1) m j (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + q1 + (r + 1) = m + (r + 1)) (z166 k M N (r + 1) p1 q1 (u ⊗ₜ[k] v))) - (if hjp : j.1 = p1 then gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) = j.1 + (r + 1)) u ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : q1 + (r + 1) = m - j.1 + (r + 1)) v
                    else 0)))) ∈
            z108 k M N r (m + 1 + 1) := by
          simpa only [z118] using z31 k M N r heq hcast
        rw [map_sub, map_sub, map_sub] at hfin
        by_cases hjp : j.1 = p1
        · simpa only [hjp, dite_true] using hfin
        · simpa only [hjp, dite_false, map_zero, sub_zero] using hfin
      have hcomb : ∀ {V : Type u} [AddCommGroup V] (x y z : V), (-x - y) + z = -x - (y - z) := by
        intro _ _ x y z; abel
      rw [hcomb]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ h1) h2
    have hterm1 : ∀ {p1 q1 : ℕ} (hpq1 : p1 + q1 = m) (a1 : M.obj (p1 + 1 + r)) (b1 : N.obj (q1 + r)), z164 k M N r (m + 1) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + q1 + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p1 q1 (gradedCast k (obj := M.obj) (by omega : p1 + 1 + r = p1 + (r + 1)) a1 ⊗ₜ[k] N.s (q1 + r) ⟨r, by omega⟩ b1))) ∈ z108 k M N r (m + 1 + 1) := by
      intro p1 q1 hpq1 a1 b1
      have hs := hstep hpq1 (gradedCast k (obj := M.obj) (by omega : p1 + 1 + r = p1 + (r + 1)) a1) (N.s (q1 + r) ⟨r, by omega⟩ b1)
      have hdeg : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + 1 + q1 + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (p1 + 1) q1 (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p1 + 1 + r = p1 + (r + 1)) a1)) ⊗ₜ[k] N.s (q1 + r) ⟨r, by omega⟩ b1)) ∈ z108 k M N r (m + 1 + 1) := by
        rw [z155 k M (by omega : p1 + 1 + r = p1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, z118, z124]
        have hcomm := (z105 k M N (p1 + 1 + q1) r r (p1 + 1) q1 rfl le_rfl (a1 ⊗ₜ[k] b1)).symm
        simp only [map_tmul] at hcomm
        rw [hcomm]
        have hmem := z28 k M N r (p1 + 1 + q1) (z166 k M N r (p1 + 1) q1 (a1 ⊗ₜ[k] b1))
        simpa only [z118] using z31 k M N r (by omega : p1 + 1 + q1 + 1 = m + 1 + 1) hmem
      simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hs hdeg
    have hterm2 : ∀ {p1 q1 : ℕ} (hpq1 : p1 + q1 = m) (a1 : M.obj (p1 + r)) (b1 : N.obj (q1 + (r + 1))), z164 k M N r (m + 1) (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + q1 + (r + 1) = m + 1 + r) (z166 k M N (r + 1) p1 q1 (M.s (p1 + r) ⟨r, by omega⟩ a1 ⊗ₜ[k] b1))) ∈ z108 k M N r (m + 1 + 1) := by
      intro p1 q1 hpq1 a1 b1
      have hs := hstep hpq1 (M.s (p1 + r) ⟨r, by omega⟩ a1) b1
      have hss := LinearMap.congr_fun (M.s_s (p1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ le_rfl) a1
      simp only [LinearMap.comp_apply] at hss
      have hdeg : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p1 + 1 + q1 + (r + 1) = m + 1 + 1 + r) (z166 k M N (r + 1) (p1 + 1) q1 (gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + (r + 1)) ⟨r, by omega⟩ (M.s (p1 + r) ⟨r, by omega⟩ a1)) ⊗ₜ[k] b1)) ∈ z108 k M N r (m + 1 + 1) := by
        have hleft : gradedCast k (obj := M.obj) (by omega : p1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + (r + 1)) ⟨r, by omega⟩ (M.s (p1 + r) ⟨r, by omega⟩ a1)) = gradedCast k (obj := M.obj) (by omega : p1 + 1 - 1 + (r + 1) + 1 = p1 + 1 + (r + 1)) (M.s (p1 + 1 - 1 + (r + 1)) ⟨0 + (r + 1), by omega⟩ (gradedCast k (obj := M.obj) (by omega : p1 + r + 1 = p1 + 1 - 1 + (r + 1)) (M.s (p1 + r) ⟨r, by omega⟩ a1))) := by
          have hs1 := z155 k M (by omega : p1 + r + 1 = p1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl (M.s (p1 + r) ⟨r, by omega⟩ a1)
          rw [z124] at hs1
          rw [hs1, ← hss, z155 k M (by omega : p1 + r + 1 = p1 + 1 - 1 + (r + 1)) ⟨(⟨r, by omega⟩ : Fin (p1 + r + 1)).succ.1, by omega⟩ ⟨0 + (r + 1), by omega⟩ (by dsimp; omega), z118]
        rw [hleft]
        simpa only [z118] using z31 k M N r (by omega : p1 + 1 + q1 + 1 = m + 1 + 1) (z13 k M N r (p1 + 1 + q1) (z57 k M N (m + 1) (r + 1) (p1 + 1) q1 (by omega) ⟨0, Nat.succ_pos _⟩ _ b1))
      simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hs hdeg
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        simp only [z166, LinearMap.comp_apply, map_tmul, z118]
        exact hterm2 (by omega) a (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)
    | succ p =>
      cases q with
      | zero =>
        simp only [z166, LinearMap.comp_apply, map_tmul, z118]
        exact hterm1 (by omega) a b
      | succ q =>
        simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_tmul, map_add, map_smul, z118]
        exact Submodule.add_mem _ (hterm1 (by omega) a b) (Submodule.smul_mem _ _ (hterm2 (by omega) a (gradedCast k (obj := N.obj) (by omega : q + 1 + r = q + (r + 1)) b)))
lemma z35 (M N : z132 k) :
    ∀ (n r : ℕ) (z : M.obj (n + r) ⊗[k] N.obj (n + r)), z164 k M N r (n + 1) (z164 k M N r n z) ∈ z108 k M N r (n + 2) := by
  intro n
  induction n with
  | zero =>
    intro r z; simp [z164]
  | succ m ih =>
    intro r z
    refine TensorProduct.induction_on z (by simp) (fun a b => ?_) (fun u v hu hv => by simp only [map_add]; exact Submodule.add_mem _ hu hv)
    rw [show z164 k M N r (m + 1) = -(gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + (r + 1) = m + 2 + r)).comp ((z164 k M N (r + 1) m).comp (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + (r + 1)))) - ∑ p : Fin (m + 1), (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + 2 + r)).comp ((z166 k M N (r + 1) (p.1 + 1) (m - p.1)).comp ((TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1))).comp (M.s (p.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id).comp ((z148 k M N (r + 1) m p).comp (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + (r + 1)))))) by rfl]
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub, map_neg, map_sum]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ => ?_)
    ·
      rw [show z164 k M N r (m + 1 + 1) = -(gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + (r + 1) = m + 1 + 2 + r)).comp ((z164 k M N (r + 1) (m + 1)).comp (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + r = m + 1 + (r + 1)))) - ∑ j : Fin (m + 2), (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : j.1 + 1 + (m + 1 - j.1) + (r + 1) = m + 1 + 2 + r)).comp ((z166 k M N (r + 1) (j.1 + 1) (m + 1 - j.1)).comp ((TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : j.1 + (r + 1) + 1 = j.1 + 1 + (r + 1))).comp (M.s (j.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id).comp ((z148 k M N (r + 1) (m + 1) j).comp (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + r = m + 1 + (r + 1)))))) by rfl]
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, z118, z124]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun j _ => ?_)
      · exact z13 k M N r (m + 2) (ih (r + 1) _)
      · have haw := z25 k M N m (r + 1) j
          (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + r = m + (r + 1)) (a ⊗ₜ[k] b))
        have hsr := z3 k M N r j.1 (m + 1 - j.1) haw
        have hmem := z19 k M N (r + 1) (j.1 + 1) (m + 1 - j.1) hsr
        have hcast := z13 k M N r (j.1 + 1 + (m + 1 - j.1)) hmem
        simpa only [z118] using z31 k M N r (by omega : j.1 + 1 + (m + 1 - j.1) + 1 = m + 1 + 2) hcast
    ·
      rw [show z164 k M N r (m + 1 + 1) = -(gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + (r + 1) = m + 1 + 2 + r)).comp ((z164 k M N (r + 1) (m + 1)).comp (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + r = m + 1 + (r + 1)))) - ∑ j : Fin (m + 2), (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : j.1 + 1 + (m + 1 - j.1) + (r + 1) = m + 1 + 2 + r)).comp ((z166 k M N (r + 1) (j.1 + 1) (m + 1 - j.1)).comp ((TensorProduct.map ((gradedCast k (obj := M.obj) (by omega : j.1 + (r + 1) + 1 = j.1 + 1 + (r + 1))).comp (M.s (j.1 + (r + 1)) ⟨r, by omega⟩)) LinearMap.id).comp ((z148 k M N (r + 1) (m + 1) j).comp (gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : m + 1 + 1 + r = m + 1 + (r + 1)))))) by rfl]
      simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, z118, z148, z103, map_tmul, LinearMap.id_apply]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_
      · exact z13 k M N r (m + 2)
          (z42 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) _ _)
      ·
        refine Submodule.sum_mem _ fun j _ => ?_
        have hez := z29 k M N (m + 1) (r + 1) (p.1 + 1) (m - p.1) (by omega) j (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))) (z120 k N (r + 1) m p.1 (by omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b))
        have hsr := z3 k M N r j.1 (m + 1 - j.1) hez
        have hmem := z19 k M N (r + 1) (j.1 + 1) (m + 1 - j.1) hsr
        have hcast := z13 k M N r (j.1 + 1 + (m + 1 - j.1)) hmem
        have heq : j.1 + 1 + (m + 1 - j.1) + 1 = m + 1 + 2 := by omega
        have hfin := z31 k M N r heq hcast
        rw [map_sub, map_sub, map_sub, map_sub] at hfin
        by_cases hj : j.1 = p.1 + 1
        · simp only [hj, dite_true, map_tmul, LinearMap.comp_apply, LinearMap.id_apply, z118] at hfin
          have hss := LinearMap.congr_fun (M.s_s (p.1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ le_rfl) (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a))
          simp only [LinearMap.comp_apply] at hss
          have hdeg : gradedCast k (obj := fun t => M.obj t ⊗[k] N.obj t) (by omega : j.1 + 1 + (m + 1 - j.1) + (r + 1) = m + 1 + 2 + r) (z166 k M N (r + 1) (j.1 + 1) (m + 1 - j.1) (gradedCast k (obj := M.obj) (by omega : j.1 + (r + 1) + 1 = j.1 + 1 + (r + 1)) (M.s (j.1 + (r + 1)) ⟨r, by omega⟩ (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 = j.1 + (r + 1)) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a))))) ⊗ₜ[k] gradedCast k (obj := N.obj) (by omega : m - p.1 + (r + 1) = m + 1 - j.1 + (r + 1)) (z120 k N (r + 1) m p.1 (by omega) (gradedCast k (obj := N.obj) (by omega : m + 1 + r = m + (r + 1)) b)))) ∈ z108 k M N r (m + 1 + 2) := by
            rw [z155 k M (by omega : p.1 + (r + 1) + 1 = j.1 + (r + 1)) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl, ← hss, z118]
            have hs2 := z155 k M (by omega : p.1 + (r + 1) + 1 = j.1 + 1 - 1 + (r + 1)) ⟨(⟨r, by omega⟩ : Fin (p.1 + (r + 1) + 1)).succ.1, by omega⟩ ⟨0 + (r + 1), by omega⟩ (by dsimp; omega) (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))
            have hsplit : gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 + 1 = j.1 + 1 + (r + 1)) (M.s (p.1 + (r + 1) + 1) ⟨(⟨r, by omega⟩ : Fin (p.1 + (r + 1) + 1)).succ.1, by omega⟩ (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a)))) = gradedCast k (obj := M.obj) (by omega : j.1 + 1 - 1 + (r + 1) + 1 = j.1 + 1 + (r + 1)) (gradedCast k (obj := M.obj) (by omega : p.1 + (r + 1) + 1 + 1 = j.1 + 1 - 1 + (r + 1) + 1) (M.s (p.1 + (r + 1) + 1) ⟨(⟨r, by omega⟩ : Fin (p.1 + (r + 1) + 1)).succ.1, by omega⟩ (M.s (p.1 + (r + 1)) ⟨r, by omega⟩ (z127 k M (r + 1) m p.1 (by omega) (gradedCast k (obj := M.obj) (by omega : m + 1 + r = m + (r + 1)) a))))) :=
              (z118 k (obj := M.obj) _ _ _).symm
            rw [hsplit, ← hs2]
            simpa only [z118] using z31 k M N r heq (z13 k M N r (j.1 + 1 + (m + 1 - j.1)) (z57 k M N (m + 2) (r + 1) (j.1 + 1) (m + 1 - j.1) (by omega) ⟨0, Nat.succ_pos _⟩ _ _))
          simpa only [z148, z118, sub_add_cancel] using Submodule.add_mem _ hfin hdeg
        · simpa only [z148, hj, dite_false, map_zero, sub_zero, z118] using hfin
end SimplicialEZ
section HochschildConnes
variable (k : Type u) [CommRing k]
lemma z74 {A : Type u} [Ring A] [Algebra k A]
    {n : ℕ} (a : Fin (n + 2) → A) (r : Fin (n + 1)) (hr : a ⟨r.1 + 1, by omega⟩ = 1) :
    tprod k a ∈ degenSubmodule k A (n + 1) := by
  refine Submodule.mem_iSup_of_mem r ?_
  refine ⟨tprod k fun j : Fin (n + 1) =>
    if j.1 ≤ r.1 then a ⟨j.1, by omega⟩ else a ⟨j.1 + 1, by omega⟩, ?_⟩
  simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  congr 1; funext j
  by_cases h1 : j.1 ≤ r.1
  · simp [h1]
  · by_cases h2 : j.1 = r.1 + 1
    · rw [dif_neg h1, if_pos h2]
      have hfin : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext h2.symm
      rw [← hfin, hr]
    · have h3 : ¬ (j.1 - 1 ≤ r.1) := by omega
      have h4 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
      rw [dif_neg h1, if_neg h2, if_neg h3, h4]
noncomputable def z147 (A : Type u) [Ring A] [Algebra k A] : z132 k where
  obj := HochschildChain k A
  d := hochschildFace k A
  s := hochschildDegen k A
  d_d n i j hij := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1; funext t
    by_cases hj : j.1 < n + 1
    · have hi : i.1 < n + 1 := by omega
      have hi2 : i.1 < n + 2 := by omega
      have hj2 : j.succ.1 < n + 2 := by dsimp; omega
      simp only [hi, hj, hi2, hj2, dite_true]
      by_cases ht1 : t.1 < i.1
      · simp only [ht1, show t.1 < j.1 by omega, show t.1 < j.succ.1 by dsimp; omega, ite_true]
      · by_cases ht2 : t.1 = i.1
        · by_cases hij_eq : i.1 = j.1
          · rw [if_neg ht1, if_pos ht2, if_pos (show i.1 < j.succ.1 by dsimp; omega), if_neg (show ¬ (i.1 + 1 < j.succ.1) by dsimp; omega), if_pos (show i.1 + 1 = j.succ.1 by dsimp; omega), if_neg (show ¬ (t.1 < j.1) by omega), if_pos (show t.1 = j.1 by omega), if_neg (show ¬ (j.1 < i.1) by omega), if_pos hij_eq.symm, if_neg (show ¬ (j.1 + 1 < i.1) by omega), if_neg (show ¬ (j.1 + 1 = i.1) by omega), mul_assoc]
            refine congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg a (Fin.ext (by dsimp; try omega))))
          · rw [if_neg ht1, if_pos ht2, if_pos (show i.1 < j.succ.1 by dsimp; omega), if_pos (show i.1 + 1 < j.succ.1 by dsimp; omega), if_pos (show t.1 < j.1 by omega), if_neg ht1, if_pos ht2]
        · by_cases ht3 : t.1 < j.1
          · rw [if_neg ht1, if_neg ht2, if_pos (show t.1 + 1 < j.succ.1 by dsimp; omega), if_pos ht3, if_neg ht1, if_neg ht2]
          · by_cases ht4 : t.1 = j.1
            · rw [if_neg ht1, if_neg ht2, if_neg (show ¬ (t.1 + 1 < j.succ.1) by dsimp; omega), if_pos (show t.1 + 1 = j.succ.1 by dsimp; omega), if_neg ht3, if_pos ht4, if_neg (show ¬ (j.1 < i.1) by omega), if_neg (show ¬ (j.1 = i.1) by omega), if_neg (show ¬ (j.1 + 1 < i.1) by omega), if_neg (show ¬ (j.1 + 1 = i.1) by omega)]
              exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg a (Fin.ext (by dsimp; try omega)))
            · rw [if_neg ht1, if_neg ht2, if_neg (show ¬ (t.1 + 1 < j.succ.1) by dsimp; omega), if_neg (show ¬ (t.1 + 1 = j.succ.1) by dsimp; omega), if_neg ht3, if_neg ht4, if_neg (show ¬ (t.1 + 1 < i.1) by omega), if_neg (show ¬ (t.1 + 1 = i.1) by omega)]
    · have hjs : ¬ (j.succ.1 < n + 2) := by dsimp; omega
      simp only [hj, hjs, dite_false]
      by_cases hi : i.1 < n + 1
      · have hi2 : i.1 < n + 2 := by omega
        simp only [hi, hi2, dite_true]
        by_cases ht0 : t.1 = 0
        · by_cases hi0 : i.1 = 0
          · rw [if_neg (show ¬ (t.1 < i.1) by omega), if_pos (show t.1 = i.1 by omega), if_pos hi0, if_neg (show ¬ (i.1 + 1 = 0) by omega), if_pos ht0, if_neg (show ¬ (n + 1 < i.1) by omega), if_neg (show ¬ (n + 1 = i.1) by omega), if_neg (show ¬ (0 < i.1) by omega), if_pos hi0.symm, mul_assoc]
            refine congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg a (Fin.ext (by dsimp; try omega))))
          · rw [if_pos (show t.1 < i.1 by omega), if_pos ht0, if_neg (show ¬ (n + 1 < i.1) by omega), if_neg (show ¬ (n + 1 = i.1) by omega), if_pos (show 0 < i.1 by omega), if_pos ht0]
        · by_cases ht1 : t.1 < i.1
          · rw [if_pos ht1, if_neg ht0, if_pos ht1, if_neg ht0]
          · by_cases ht2 : t.1 = i.1
            · rw [if_neg ht1, if_pos ht2, if_neg (show ¬ (i.1 = 0) by omega), if_neg (show ¬ (i.1 + 1 = 0) by omega), if_neg ht0, if_neg ht1, if_pos ht2]
            · rw [if_neg ht1, if_neg ht2, if_neg (show ¬ (t.1 + 1 = 0) by omega), if_neg ht0, if_neg ht1, if_neg ht2]
      · have hi2 : i.1 < n + 2 := by omega
        simp only [hi, hi2, dite_true, dite_false]
        by_cases ht0 : t.1 = 0
        · rw [if_pos ht0, if_neg (show ¬ (n + 1 < i.1) by omega), if_pos (show n + 1 = i.1 by omega), if_pos (show 0 < i.1 by omega), if_neg (show ¬ (n + 1 = 0) by omega), if_true, if_pos ht0, mul_assoc]
          refine congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; try omega))) (congrArg a (Fin.ext (by dsimp; try omega))))
        · rw [if_neg ht0, if_pos (show t.1 < i.1 by omega), if_neg ht0, if_neg ht0]
  s_s n i j hij := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1; funext t
    by_cases h1 : t.1 ≤ i.1
    · have h2 : t.1 ≤ j.succ.1 := by dsimp; omega
      have h3 : t.1 ≤ j.1 := by omega
      rw [dif_pos h2, dif_pos h1, dif_pos h1, dif_pos h3]
    · by_cases h2 : t.1 = i.1 + 1
      · have h3 : t.1 ≤ j.succ.1 := by dsimp; omega
        rw [dif_pos h3, dif_neg h1, if_pos h2, dif_neg h1, if_pos h2]
      · by_cases h3 : t.1 ≤ j.succ.1
        · have h4 : t.1 - 1 ≤ j.1 := by dsimp at h3; omega
          rw [dif_pos h3, dif_neg h1, if_neg h2, dif_neg h1, if_neg h2, dif_pos h4]
        · by_cases h4 : t.1 = j.succ.1 + 1
          · have h5 : ¬ (t.1 - 1 ≤ j.1) := by dsimp at h4; omega
            have h6 : t.1 - 1 = j.1 + 1 := by dsimp at h4; omega
            rw [dif_neg h3, if_pos h4, dif_neg h1, if_neg h2, dif_neg h5, if_pos h6]
          · have h5 : ¬ (t.1 - 1 ≤ j.1) := by dsimp at h3; omega
            have h6 : ¬ (t.1 - 1 = j.1 + 1) := by dsimp at h4; omega
            have h7 : ¬ (t.1 - 1 ≤ i.1) := by omega
            have h8 : ¬ (t.1 - 1 = i.1 + 1) := by omega
            rw [dif_neg h3, if_neg h4, dif_neg h7, if_neg h8, dif_neg h1, if_neg h2, dif_neg h5, if_neg h6]
  d_s_lt n i j hij := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hochschildFace, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1; funext t
    simp only [show i.1 < n + 2 by omega, show i.1 < n + 1 by omega, dite_true]
    by_cases ht1 : t.1 < i.1
    · rw [if_pos ht1, dif_pos (by omega : t.1 ≤ j.1), dif_pos (by omega : t.1 ≤ j.1 - 1), if_pos ht1]
    · by_cases ht2 : t.1 = i.1
      · rw [if_neg ht1, if_pos ht2, dif_pos (by omega : i.1 ≤ j.1), dif_pos (by omega : i.1 + 1 ≤ j.1), dif_pos (by omega : t.1 ≤ j.1 - 1), if_neg ht1, if_pos ht2]
      · by_cases ht3 : t.1 + 1 ≤ j.1
        · rw [if_neg ht1, if_neg ht2, dif_pos ht3, dif_pos (by omega : t.1 ≤ j.1 - 1), if_neg ht1, if_neg ht2]
        · by_cases ht4 : t.1 = j.1
          · rw [if_neg ht1, if_neg ht2, dif_neg ht3, if_pos (by omega : t.1 + 1 = j.1 + 1), dif_neg (by omega : ¬ (t.1 ≤ j.1 - 1)), if_pos (by omega : t.1 = j.1 - 1 + 1)]
          · rw [if_neg ht1, if_neg ht2, dif_neg ht3, if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1)), dif_neg (by omega : ¬ (t.1 ≤ j.1 - 1)), if_neg (by omega : ¬ (t.1 = j.1 - 1 + 1)), if_neg (by omega : ¬ (t.1 - 1 < i.1)), if_neg (by omega : ¬ (t.1 - 1 = i.1))]
            congr 1; ext; dsimp; omega
  d_s_eq n i j hij := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply, hochschildFace, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1; funext t
    rcases hij with h2 | h2
    · rw [dif_pos (by omega : i.1 < n + 1)]
      by_cases ht1 : t.1 < i.1
      · rw [if_pos ht1, dif_pos (by omega : t.1 ≤ j.1)]
      · by_cases ht2 : t.1 = i.1
        · rw [if_neg ht1, if_pos ht2, dif_pos (by omega : i.1 ≤ j.1), dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)), if_pos (by omega : i.1 + 1 = j.1 + 1), mul_one]
          congr 1; ext; dsimp; omega
        · rw [if_neg ht1, if_neg ht2, dif_neg (by omega : ¬ (t.1 + 1 ≤ j.1)), if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1))]
          congr 1
    · by_cases hi_lt : i.1 < n + 1
      · rw [dif_pos hi_lt]
        by_cases ht1 : t.1 < i.1
        · rw [if_pos ht1, dif_pos (by omega : t.1 ≤ j.1)]
        · by_cases ht2 : t.1 = i.1
          · rw [if_neg ht1, if_pos ht2, dif_neg (by omega : ¬ (i.1 ≤ j.1)), if_pos h2, dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)), if_neg (by omega : ¬ (i.1 + 1 = j.1 + 1)), one_mul]
            congr 1; ext; dsimp; omega
          · rw [if_neg ht1, if_neg ht2, dif_neg (by omega : ¬ (t.1 + 1 ≤ j.1)), if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1))]
            congr 1
      · rw [dif_neg hi_lt]
        by_cases ht0 : t.1 = 0
        · rw [if_pos ht0, dif_neg (by omega : ¬ (n + 1 ≤ j.1)), if_pos (by omega : n + 1 = j.1 + 1), dif_pos (by omega : (0 : ℕ) ≤ j.1), one_mul]
          congr 1; ext; dsimp; omega
        · rw [if_neg ht0, dif_pos (by omega : t.1 ≤ j.1)]
  d_s_gt n i j hij := by
    apply PiTensorProduct.ext; ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hochschildFace, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1; funext t
    by_cases hi_lt : i.1 < n + 2
    · simp only [hi_lt, show i.1 - 1 < n + 1 by omega, dite_true]
      by_cases ht1 : t.1 ≤ j.1
      · rw [if_pos (by omega : t.1 < i.1), dif_pos ht1, dif_pos ht1, if_pos (by omega : t.1 < i.1 - 1)]
      · by_cases ht2 : t.1 = j.1 + 1
        · rw [if_pos (by omega : t.1 < i.1), dif_neg ht1, if_pos ht2, dif_neg ht1, if_pos ht2]
        · by_cases ht3 : t.1 < i.1
          · rw [if_pos ht3, dif_neg ht1, if_neg ht2, dif_neg ht1, if_neg ht2, if_pos (by omega : t.1 - 1 < i.1 - 1)]
          · by_cases ht4 : t.1 = i.1
            · rw [if_neg ht3, if_pos ht4, dif_neg (by omega : ¬ (i.1 ≤ j.1)), if_neg (by omega : ¬ (i.1 = j.1 + 1)), dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)), if_neg (by omega : ¬ (i.1 + 1 = j.1 + 1)), dif_neg ht1, if_neg ht2, if_neg (by omega : ¬ (t.1 - 1 < i.1 - 1)), if_pos (by omega : t.1 - 1 = i.1 - 1)]
              congr 1; congr 1; ext; dsimp; omega
            · rw [if_neg ht3, if_neg ht4, dif_neg (by omega : ¬ (t.1 + 1 ≤ j.1)), if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1)), dif_neg ht1, if_neg ht2, if_neg (by omega : ¬ (t.1 - 1 < i.1 - 1)), if_neg (by omega : ¬ (t.1 - 1 = i.1 - 1))]
              congr 1; ext; dsimp; omega
    · simp only [hi_lt, show ¬ (i.1 - 1 < n + 1) by omega, dite_false]
      by_cases ht0 : t.1 = 0
      · rw [if_pos ht0, dif_neg (by omega : ¬ (n + 2 ≤ j.1)), if_neg (by omega : ¬ (n + 2 = j.1 + 1)), dif_pos (by omega : (0 : ℕ) ≤ j.1), dif_pos (by omega : t.1 ≤ j.1), if_pos ht0]
        congr 1
      · by_cases ht1 : t.1 ≤ j.1
        · rw [if_neg ht0, dif_pos ht1, dif_pos ht1, if_neg ht0]
        · by_cases ht2 : t.1 = j.1 + 1
          · rw [if_neg ht0, dif_neg ht1, if_pos ht2, dif_neg ht1, if_pos ht2]
          · rw [if_neg ht0, dif_neg ht1, if_neg ht2, dif_neg ht1, if_neg ht2, if_neg (by omega : ¬ (t.1 - 1 = 0))]
noncomputable def z152 (A A' : Type u) [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (q : ℕ) :
    PiTensorProduct k (fun _ : Fin q => A) ⊗[k] PiTensorProduct k (fun _ : Fin q => A') →ₗ[k] PiTensorProduct k (fun _ : Fin q => A ⊗[k] A') :=
  TensorProduct.lift (PiTensorProduct.lift {
        toFun := fun a =>
          PiTensorProduct.lift {
              toFun := fun b => tprod k (fun i => a i ⊗ₜ[k] b i)
              map_update_add' := fun b i x y => by
                have h : (fun j => a j ⊗ₜ[k] Function.update b i (x + y) j) = Function.update (fun j => a j ⊗ₜ[k] b j) i (a i ⊗ₜ[k] x + a i ⊗ₜ[k] y) := by
                  funext j; by_cases hj : j = i
                  · subst hj; simp [tmul_add]
                  · simp [hj]
                rw [h, (tprod k).map_update_add]
                congr 1 <;> (congr 1; funext j; rcases eq_or_ne j i with rfl | hj; { simp }; { simp [hj] })
              map_update_smul' := fun b i c x => by
                have h : (fun j => a j ⊗ₜ[k] Function.update b i (c • x) j) = Function.update (fun j => a j ⊗ₜ[k] b j) i (c • (a i ⊗ₜ[k] x)) := by
                  funext j; by_cases hj : j = i
                  · subst hj; simp [tmul_smul]
                  · simp [hj]
                rw [h, (tprod k).map_update_smul]
                congr 2; funext j; rcases eq_or_ne j i with rfl | hj; { simp }; { simp [hj] } }
        map_update_add' := fun a i x y => by
          apply PiTensorProduct.ext; ext b
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          have h : (fun j => Function.update a i (x + y) j ⊗ₜ[k] b j) = Function.update (fun j => a j ⊗ₜ[k] b j) i (x ⊗ₜ[k] b i + y ⊗ₜ[k] b i) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [add_tmul]
            · simp [hj]
          rw [h, (tprod k).map_update_add]
          congr 1 <;> (congr 1; funext j; rcases eq_or_ne j i with rfl | hj; { simp }; { simp [hj] })
        map_update_smul' := fun a i c x => by
          apply PiTensorProduct.ext; ext b
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          have h : (fun j => Function.update a i (c • x) j ⊗ₜ[k] b j) = Function.update (fun j => a j ⊗ₜ[k] b j) i (c • (x ⊗ₜ[k] b i)) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [TensorProduct.smul_tmul']
            · simp [hj]
          rw [h, (tprod k).map_update_smul]
          congr 2; funext j; rcases eq_or_ne j i with rfl | hj; { simp }; { simp [hj] } })
noncomputable abbrev z141 (A A' : Type u) [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) : HochschildChain k A n ⊗[k] HochschildChain k A' n →ₗ[k] HochschildChain k (A ⊗[k] A') n :=
  z152 k A A' (n + 1)
lemma z112 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    {q : ℕ} (a : Fin q → A) (b : Fin q → A') :
    z152 k A A' q (tprod k a ⊗ₜ[k] tprod k b) =
      tprod k (fun i => a i ⊗ₜ[k] b i) := by
  simp only [z152, TensorProduct.lift.tmul, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
lemma z58 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) : (hochschildSplit k A A' n).comp (z141 k A A' n) = LinearMap.id := by
  have hgen : ∀ (q : ℕ) (a : Fin q → A) (b : Fin q → A'), piTensorSplitMultilinear k A A' q (fun i => a i ⊗ₜ[k] b i) =
        tprod k a ⊗ₜ[k] tprod k b := by
    intro q
    induction q with
    | zero =>
      intro a b
      simp only [piTensorSplitMultilinear, MultilinearMap.coe_mk]
      congr 1 <;> (congr 1; funext i; exact Fin.elim0 i)
    | succ q ih =>
      intro a b
      simp only [piTensorSplitMultilinear, MultilinearMap.coe_mk]
      have hfn : ((fun i => a i ⊗ₜ[k] b i) ∘ Fin.succ) = fun i => (a ∘ Fin.succ) i ⊗ₜ[k] (b ∘ Fin.succ) i := rfl
      rw [hfn, ih (a ∘ Fin.succ) (b ∘ Fin.succ)]
      simp only [piTensorSplitStep, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, map_tmul, piTensorCons, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 1 <;> (congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i)
  apply TensorProduct.ext'; intro ta tb
  induction ta using PiTensorProduct.induction_on with
  | add t1 t2 ht1 ht2 => simp [add_tmul, map_add, ht1, ht2]
  | smul_tprod c1 a =>
    induction tb using PiTensorProduct.induction_on with
    | add t1 t2 ht1 ht2 => simp [tmul_add, map_add, ht1, ht2]
    | smul_tprod c2 b =>
      simp only [← TensorProduct.smul_tmul', tmul_smul, map_smul, LinearMap.comp_apply, LinearMap.id_apply, z141, z112, hochschildSplit, PiTensorProduct.lift.tprod]
      rw [hgen]
lemma z55 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) : (z141 k A A' n).comp (hochschildSplit k A A' n) = LinearMap.id := by
  have hgen : ∀ (q : ℕ) (u : Fin q → A ⊗[k] A'), z152 k A A' q (piTensorSplitMultilinear k A A' q u) =
        tprod k u := by
    intro q
    induction q with
    | zero =>
      intro u
      simp only [piTensorSplitMultilinear, MultilinearMap.coe_mk, z112]
      congr 1; funext i; exact Fin.elim0 i
    | succ q ih =>
      intro u
      simp only [piTensorSplitMultilinear, MultilinearMap.coe_mk]
      have hstep : ∀ (x : A ⊗[k] A') (w : PiTensorProduct k (fun _ : Fin q => A) ⊗[k] PiTensorProduct k (fun _ : Fin q => A')), z152 k A A' (q + 1) (piTensorSplitStep k A A' q x w) =
            piTensorCons k (A ⊗[k] A') q x (z152 k A A' q w) := by
        intro x w
        refine TensorProduct.induction_on x (by simp) (fun a0 b0 => ?_) (fun x1 x2 hx1 hx2 => by simp [map_add, LinearMap.add_apply, hx1, hx2])
        refine TensorProduct.induction_on w (by simp) (fun ta tb => ?_) (fun w1 w2 hw1 hw2 => by simp [map_add, hw1, hw2])
        induction ta using PiTensorProduct.induction_on with
        | add t1 t2 ht1 ht2 => simp [add_tmul, map_add, ht1, ht2]
        | smul_tprod c1 a =>
          induction tb using PiTensorProduct.induction_on with
          | add t1 t2 ht1 ht2 => simp [tmul_add, map_add, ht1, ht2]
          | smul_tprod c2 b =>
            simp only [← TensorProduct.smul_tmul', tmul_smul, map_smul, piTensorSplitStep, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, map_tmul, piTensorCons, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, z112]
            congr 2; congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hstep, ih (u ∘ Fin.succ)]
      simp only [piTensorCons, LinearMap.coe_mk, AddHom.coe_mk, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i
  apply PiTensorProduct.ext; ext u
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply, z141, hochschildSplit, PiTensorProduct.lift.tprod]
  exact hgen (n + 1) u
lemma z131 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) (i : Fin (n + 2)) : (hochschildFace k (A ⊗[k] A') n i).comp (z141 k A A' (n + 1)) = (z141 k A A' n).comp (TensorProduct.map (hochschildFace k A n i) (hochschildFace k A' n i)) := by
  apply TensorProduct.ext'; intro ta tb
  induction ta using PiTensorProduct.induction_on with
  | add t1 t2 ht1 ht2 => simp [add_tmul, map_add, ht1, ht2]
  | smul_tprod c1 a =>
    induction tb using PiTensorProduct.induction_on with
    | add t1 t2 ht1 ht2 => simp [tmul_add, map_add, ht1, ht2]
    | smul_tprod c2 b =>
      simp only [← TensorProduct.smul_tmul', tmul_smul, map_smul, LinearMap.comp_apply, map_tmul, z141, z112, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 2; congr 1; funext j
      by_cases hi : i.1 < n + 1
      · simp only [hi, dite_true]
        by_cases h1 : j.1 < i.1
        · simp [h1]
        · by_cases h2 : j.1 = i.1
          · simp [h2, Algebra.TensorProduct.tmul_mul_tmul]
          · simp [h1, h2]
      · simp only [hi, dite_false]
        by_cases h0 : j.1 = 0
        · simp [h0, Algebra.TensorProduct.tmul_mul_tmul]
        · simp [h0]
lemma z129 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) (i : Fin (n + 1)) : (hochschildDegen k (A ⊗[k] A') n i).comp (z141 k A A' n) = (z141 k A A' (n + 1)).comp (TensorProduct.map (hochschildDegen k A n i) (hochschildDegen k A' n i)) := by
  apply TensorProduct.ext'; intro ta tb
  induction ta using PiTensorProduct.induction_on with
  | add t1 t2 ht1 ht2 => simp [add_tmul, map_add, ht1, ht2]
  | smul_tprod c1 a =>
    induction tb using PiTensorProduct.induction_on with
    | add t1 t2 ht1 ht2 => simp [tmul_add, map_add, ht1, ht2]
    | smul_tprod c2 b =>
      simp only [← TensorProduct.smul_tmul', tmul_smul, map_smul, LinearMap.comp_apply, map_tmul, z141, z112, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 2; congr 1; funext j
      by_cases h1 : j.1 ≤ i.1
      · simp [h1]
      · by_cases h2 : j.1 = i.1 + 1
        · simp [h2]; rfl
        · simp [h1, h2]
lemma z130 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) (i : Fin (n + 2)) : (hochschildSplit k A A' n).comp (hochschildFace k (A ⊗[k] A') n i) = (TensorProduct.map (hochschildFace k A n i) (hochschildFace k A' n i)).comp (hochschildSplit k A A' (n + 1)) := by
  have h1 := z131 (A := A) (A' := A') k n i
  have h2 := congrArg (fun f => (hochschildSplit k A A' n).comp (f.comp (hochschildSplit k A A' (n + 1)))) h1
  simp only [LinearMap.comp_assoc, z55, LinearMap.comp_id] at h2
  rw [← LinearMap.comp_assoc, z58, LinearMap.id_comp] at h2
  exact h2
lemma z126 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) (i : Fin (n + 1)) : (hochschildSplit k A A' (n + 1)).comp (hochschildDegen k (A ⊗[k] A') n i) = (TensorProduct.map (hochschildDegen k A n i) (hochschildDegen k A' n i)).comp (hochschildSplit k A A' n) := by
  have h1 := z129 (A := A) (A' := A') k n i
  have h2 := congrArg (fun f => (hochschildSplit k A A' (n + 1)).comp (f.comp (hochschildSplit k A A' n))) h1
  simp only [LinearMap.comp_assoc, z55, LinearMap.comp_id] at h2
  rw [← LinearMap.comp_assoc, z58, LinearMap.id_comp] at h2
  exact h2
lemma z64 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) {z : HochschildChain k A n ⊗[k] HochschildChain k A' n} (hz : z ∈ z108 k (z147 k A) (z147 k A') 0 n) : z141 k A A' n z ∈ degenSubmodule k (A ⊗[k] A') n := by
  cases n with
  | zero =>
    have hz0 : z = 0 := (Submodule.mem_bot k).mp hz
    rw [hz0, map_zero]; exact Submodule.zero_mem _
  | succ m =>
    have hle : z108 k (z147 k A) (z147 k A') 0 (m + 1) ≤ (degenSubmodule k (A ⊗[k] A') (m + 1)).comap (z141 k A A' (m + 1)) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨w, rfl⟩
      refine Submodule.mem_iSup_of_mem ⟨i.1, by omega⟩ ?_
      refine ⟨z141 k A A' m w, ?_⟩
      have h := LinearMap.congr_fun (z129 k m ⟨i.1, by omega⟩) w
      exact h
    exact hle hz
lemma z66 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] (n : ℕ) {x : HochschildChain k (A ⊗[k] A') n} (hx : x ∈ degenSubmodule k (A ⊗[k] A') n) :
    hochschildSplit k A A' n x ∈ z108 k (z147 k A) (z147 k A') 0 n := by
  cases n with
  | zero =>
    have hx0 : x = 0 := by simpa [degenSubmodule] using hx
    rw [hx0, map_zero]; exact Submodule.zero_mem _
  | succ m =>
    have hle : degenSubmodule k (A ⊗[k] A') (m + 1) ≤ (z108 k (z147 k A) (z147 k A') 0 (m + 1)).comap (hochschildSplit k A A' (m + 1)) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨w, rfl⟩
      refine Submodule.mem_iSup_of_mem i ?_
      refine ⟨hochschildSplit k A A' m w, ?_⟩
      have h := LinearMap.congr_fun (z126 (A := A) (A' := A') k m i) w
      exact h.symm
    exact hle hx
lemma z72 {A : Type u} [Ring A] [Algebra k A] (n : ℕ) : z133 k (z147 k A) 0 n = degenSubmodule k A n := by
  cases n with
  | zero => rfl
  | succ m =>
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      refine le_trans ?_ (le_iSup (fun j : Fin (m + 1) => LinearMap.range (hochschildDegen k A m j)) i)
      rintro _ ⟨w, rfl⟩
      exact ⟨w, rfl⟩
    · refine iSup_le fun i => ?_
      refine le_trans ?_ (le_iSup (fun j : Fin (m + 1) =>
        LinearMap.range ((gradedCast k (obj := (z147 k A).obj) (by omega : m + 0 + 1 = m + 1 + 0)).comp ((z147 k A).s (m + 0) ⟨j.1 + 0, by omega⟩))) i)
      rintro _ ⟨w, rfl⟩
      exact ⟨w, rfl⟩
lemma z65 {A : Type u} [Ring A] [Algebra k A] (n p : ℕ) (hp : p ≤ n) : z127 k (z147 k A) 0 n p hp = backFace k A n p hp := by
  induction n with
  | zero =>
    cases p with
    | zero => rfl
    | succ _ => omega
  | succ m ih =>
    by_cases heq : p = m + 1
    · subst heq; refine LinearMap.ext fun x => ?_; simp [z127, backFace]; rfl
    · simp only [z127, backFace, heq, dite_false]
      rw [ih (by omega)]; rfl
lemma z53 {A' : Type u} [Ring A'] [Algebra k A'] (n p : ℕ) (hp : p ≤ n) : z120 k (z147 k A') 0 n p hp = frontFace k A' n p hp := by
  induction p generalizing n with
  | zero => refine LinearMap.ext fun x => ?_; simp [z120, frontFace]; rfl
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [z120, frontFace]
      rw [ih m (by omega)]; rfl
lemma z15 {A : Type u} [Ring A] [Algebra k A] (n : ℕ) :
    hochschildBoundaryRaw k A n = z169 k (z147 k A) 0 n := by
  rfl
lemma z114 {A : Type u} [Ring A] [Algebra k A] (n : ℕ) : (normHochschild_b k A n).comp (normHochschild_b k A (n + 1)) = 0 := by
  apply Submodule.linearMap_qext (degenSubmodule k A (n + 2))
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, normHochschild_b, Submodule.mapQ_apply, Submodule.mkQ_apply]
  have h0 : (hochschildBoundaryRaw k A n) (hochschildBoundaryRaw k A (n + 1) x) = 0 := by
    have hsq := z158 k (z147 k A) n
    have h1 := LinearMap.congr_fun hsq x
    exact h1
  rw [h0, Submodule.Quotient.mk_zero]
lemma z110 {A : Type u} [Ring A] [Algebra k A] (n : ℕ) : (normHochschild_B k A (n + 1)).comp (normHochschild_B k A n) = 0 := by
  apply Submodule.linearMap_qext (degenSubmodule k A n)
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply, normHochschild_B, Submodule.mapQ_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  simp only [connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  refine z74 k _ j ?_
  have hmod : (j.1 + (n + 2 - j.1)) % (n + 2) = 0 := by
    have h1 : j.1 + (n + 2 - j.1) = n + 2 := by omega
    rw [h1, Nat.mod_self]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel, hmod, ite_true]
lemma z89 {A : Type u} [Ring A] [Algebra k A] : (normHochschild_b k A 0).comp (normHochschild_B k A 0) = 0 := by
  apply Submodule.linearMap_qext (degenSubmodule k A 0)
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply, normHochschild_b, normHochschild_B, Submodule.mapQ_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [connesBoundaryRaw, hochschildBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, pow_zero, one_smul, pow_one, neg_smul, connesTermRaw, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  have hzero : ∀ (f g : Fin 1 → A), f 0 = a 0 → g 0 = a 0 →
      tprod k f + - (tprod k g) = 0 := by
    intro f g hf hg
    have hfg : f = g := funext fun j => by rw [Subsingleton.elim j 0, hf, hg]
    rw [hfg, add_neg_cancel]
  rw [hzero _ _ (by simp) (by simp)]
  exact Submodule.zero_mem _
lemma z4 {A : Type u} [Ring A] [Algebra k A] (n : ℕ) : (hochschildBoundaryRaw k A (n + 1)).comp (connesBoundaryRaw k A (n + 1)) + (connesBoundaryRaw k A n).comp (hochschildBoundaryRaw k A n) = 0 := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, hochschildBoundaryRaw, connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsplit_inner : ∀ i : Fin (n + 2), (∑ j : Fin (n + 3), ((-1 : k) ^ j.1 * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) j (connesTermRaw k A (n + 1) i (tprod k a))) = ((-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) 0 (connesTermRaw k A (n + 1) i (tprod k a)) + ((-1 : k) ^ (n + 2) * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) (Fin.last (n + 2)) (connesTermRaw k A (n + 1) i (tprod k a)) + ∑ r : Fin (n + 1), ((-1 : k) ^ (r.1 + 1) * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) ⟨r.1 + 1, by omega⟩ (connesTermRaw k A (n + 1) i (tprod k a)) := by
    intro i
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hcs : ∀ x : Fin (n + 1), x.castSucc.succ = ⟨x.1 + 1, by omega⟩ := fun _ => Fin.ext rfl
    have hls : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last, hcs, hls]
    abel
  have hcomm : ∀ i : Fin (n + 2), (∑ j : Fin (n + 3), ((-1 : k) ^ ((n + 1) * i.1) * (-1 : k) ^ j.1) • hochschildFace k A (n + 1) j (connesTermRaw k A (n + 1) i (tprod k a))) = ((-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) 0 (connesTermRaw k A (n + 1) i (tprod k a)) + ((-1 : k) ^ (n + 2) * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) (Fin.last (n + 2)) (connesTermRaw k A (n + 1) i (tprod k a)) + ∑ r : Fin (n + 1), ((-1 : k) ^ (r.1 + 1) * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) ⟨r.1 + 1, by omega⟩ (connesTermRaw k A (n + 1) i (tprod k a)) := by
    intro i
    simp_rw [mul_comm ((-1 : k) ^ ((n + 1) * i.1))]
    exact hsplit_inner i
  rw [sum_congr rfl (fun i _ => hcomm i), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h0_last : (∑ i : Fin (n + 2), ((-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) 0 (connesTermRaw k A (n + 1) i (tprod k a))) + (∑ i : Fin (n + 2), ((-1 : k) ^ (n + 2) * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) (Fin.last (n + 2)) (connesTermRaw k A (n + 1) i (tprod k a))) = 0 := by
    let rot : Fin (n + 2) ≃ Fin (n + 2) :=
      { toFun := fun i => ⟨(i.1 + n + 1) % (n + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
        invFun := fun i => ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
        left_inv := fun i => by
          ext; dsimp
          rw [Nat.mod_add_mod]
          have h1 : i.1 + n + 1 + 1 = i.1 + (n + 2) := by omega
          rw [h1, add_mod_right, mod_eq_of_lt i.2]
        right_inv := fun i => by
          ext; dsimp
          rw [show (i.1 + 1) % (n + 2) + n + 1 = (i.1 + 1) % (n + 2) + (n + 1) by omega, Nat.mod_add_mod]
          have h1 : i.1 + 1 + (n + 1) = i.1 + (n + 2) := by omega
          rw [h1, add_mod_right, mod_eq_of_lt i.2] }
    have hrot : (∑ i : Fin (n + 2), ((-1 : k) ^ (n + 2) * (-1 : k) ^ ((n + 1) * i.1)) • hochschildFace k A (n + 1) (Fin.last (n + 2)) (connesTermRaw k A (n + 1) i (tprod k a))) =
        ∑ i : Fin (n + 2), ((-1 : k) ^ (n + 2) * (-1 : k) ^ ((n + 1) * (rot i).1)) • hochschildFace k A (n + 1) (Fin.last (n + 2)) (connesTermRaw k A (n + 1) (rot i) (tprod k a)) :=
      (Fintype.sum_equiv rot _ _ (fun _ => rfl)).symm
    rw [hrot, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hval : hochschildFace k A (n + 1) (Fin.last (n + 2)) (connesTermRaw k A (n + 1) (rot i) (tprod k a)) =
        hochschildFace k A (n + 1) 0 (connesTermRaw k A (n + 1) i (tprod k a)) := by
      simp only [hochschildFace, connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 1; funext t
      have hlt0 : (0 : ℕ) < n + 2 := Nat.succ_pos _
      have hnlt : ¬ (n + 2 < n + 2) := lt_irrefl _
      simp only [Fin.val_last, Fin.val_zero, hlt0, hnlt, dite_true, dite_false]
      have hmod_rot : ∀ m : ℕ, (m + (n + 2 - (rot i).1)) % (n + 2) = (m + 1 + (n + 2 - i.1)) % (n + 2) := by
        intro m
        dsimp [rot]
        by_cases hi0 : i.1 = 0
        · rw [hi0]; simp only [zero_add, Nat.sub_zero]
          have hlt : n + 1 < n + 2 := by omega
          rw [mod_eq_of_lt hlt]
          have h1 : m + (n + 2 - (n + 1)) = m + 1 := by omega
          rw [h1, add_mod_right]
        · have hlt : i.1 - 1 < n + 2 := by omega
          have hmod1 : (i.1 + n + 1) % (n + 2) = i.1 - 1 := by
            have h1 : i.1 + n + 1 = (i.1 - 1) + (n + 2) := by omega
            rw [h1, add_mod_right, mod_eq_of_lt hlt]
          rw [hmod1]
          congr 1; omega
      by_cases ht0 : t.1 = 0
      · simp only [ht0, lt_irrefl, ite_true, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, one_mul, mul_one]
        congr 1; ext; dsimp
        have h1 := hmod_rot (n + 1)
        have h2 : n + 1 + 1 + (n + 2 - i.1) = (n + 2 - i.1) + (n + 2) := by omega
        rw [h1, h2, add_mod_right, zero_add]
      · simp only [ht0, Nat.not_lt_zero, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        congr 1; ext; dsimp
        have h1 := hmod_rot (t.1 - 1)
        have h2 : t.1 - 1 + 1 = t.1 := by omega
        rw [h1, h2]
    rw [hval, ← add_smul]
    have hsign : (-1 : k) ^ ((n + 1) * i.1) + (-1 : k) ^ (n + 2) * (-1 : k) ^ ((n + 1) * (rot i).1) = 0 := by
      rw [← pow_add]
      dsimp [rot]
      by_cases hi0 : i.1 = 0
      · rw [hi0]
        have hmod1 : (0 + n + 1) % (n + 2) = n + 1 := by rw [zero_add]; exact mod_eq_of_lt (by omega)
        rw [hmod1, mul_zero, pow_zero]
        have hodd : Odd (n + 2 + (n + 1) * (n + 1)) := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨2 * m * m + 3 * m + 1, by ring⟩
          · exact ⟨2 * m * m + 5 * m + 3, by ring⟩
        rw [hodd.neg_one_pow, add_neg_cancel]
      · have hmod1 : (i.1 + n + 1) % (n + 2) = i.1 - 1 := by
          have h1 : i.1 + n + 1 = (i.1 - 1) + (n + 2) := by omega
          rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
        rw [hmod1]
        have hexp : n + 2 + (n + 1) * (i.1 - 1) = (n + 1) * i.1 + 1 := by
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨i', hi'⟩
          rw [hi', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
        rw [hexp, pow_succ, mul_neg_one, add_neg_cancel]
    rw [hsign, zero_smul]
  rw [h0_last, zero_add]
  have hswap : (∑ x : Fin (n + 2), ∑ y : Fin (n + 1), ((-1 : k) ^ x.1 * (-1 : k) ^ (n * y.1)) • connesTermRaw k A n y (hochschildFace k A n x (tprod k a))) =
      ∑ q : Fin (n + 1) × Fin (n + 2), ((-1 : k) ^ q.2.1 * (-1 : k) ^ (n * q.1.1)) • connesTermRaw k A n q.1 (hochschildFace k A n q.2 (tprod k a)) := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type', hswap]
  let bij : (Fin (n + 2) × Fin (n + 1)) ≃ (Fin (n + 1) × Fin (n + 2)) :=
    { toFun := fun p =>
        let i := p.1; let r := p.2
        if h1 : r.1 + 1 < i.1 then (⟨i.1 - 1, by omega⟩, ⟨r.1 + (n + 2 - i.1), by omega⟩)
        else if h2 : r.1 + 1 = i.1 then (⟨i.1 - 1, by omega⟩, ⟨n + 1, by omega⟩)
        else (⟨i.1, by omega⟩, ⟨r.1 - i.1, by omega⟩)
      invFun := fun q =>
        let i' := q.1; let t := q.2
        if h1 : t.1 < n + 1 - i'.1 then (⟨i'.1, by omega⟩, ⟨t.1 + i'.1, by omega⟩)
        else if h2 : t.1 = n + 1 then (⟨i'.1 + 1, by omega⟩, ⟨i'.1, by omega⟩)
        else (⟨i'.1 + 1, by omega⟩, ⟨t.1 + i'.1 - (n + 1), by omega⟩)
      left_inv := fun ⟨i, r⟩ => by
        dsimp only
        by_cases h1 : r.1 + 1 < i.1
        · simp only [h1, dite_true]
          have ha : ¬ (r.1 + (n + 2 - i.1) < n + 1 - (i.1 - 1)) := by omega
          have hb : ¬ (r.1 + (n + 2 - i.1) = n + 1) := by omega
          simp only [ha, hb, dite_false]
          ext <;> dsimp <;> omega
        · by_cases h2 : r.1 + 1 = i.1
          · simp only [h1, dite_false, dif_pos h2]
            have ha : ¬ (n + 1 < n + 1 - (i.1 - 1)) := by omega
            rw [dif_neg ha, dif_pos trivial]
            ext <;> dsimp <;> omega
          · simp only [h1, h2, dite_false]
            have ha : r.1 - i.1 < n + 1 - i.1 := by omega
            simp only [ha, dite_true]
            ext <;> dsimp; omega
      right_inv := fun ⟨i', t⟩ => by
        dsimp only
        by_cases h1 : t.1 < n + 1 - i'.1
        · simp only [h1, dite_true]
          have ha : ¬ (t.1 + i'.1 + 1 < i'.1) := by omega
          have hb : ¬ (t.1 + i'.1 + 1 = i'.1) := by omega
          simp only [ha, hb, dite_false]
          ext <;> dsimp; omega
        · by_cases h2 : t.1 = n + 1
          · simp only [h1, dite_false, dif_pos h2]
            have ha : ¬ (i'.1 + 1 < i'.1 + 1) := lt_irrefl _
            rw [dif_neg ha, dif_pos trivial]
            ext <;> dsimp; omega
          · simp only [h1, h2, dite_false]
            have ha : t.1 + i'.1 - (n + 1) + 1 < i'.1 + 1 := by omega
            simp only [ha, dite_true]
            ext <;> dsimp; omega }
  have hbij : (∑ q : Fin (n + 1) × Fin (n + 2), ((-1 : k) ^ q.2.1 * (-1 : k) ^ (n * q.1.1)) • connesTermRaw k A n q.1 (hochschildFace k A n q.2 (tprod k a))) =
      ∑ p : Fin (n + 2) × Fin (n + 1), ((-1 : k) ^ (bij p).2.1 * (-1 : k) ^ (n * (bij p).1.1)) • connesTermRaw k A n (bij p).1 (hochschildFace k A n (bij p).2 (tprod k a)) :=
    (Fintype.sum_equiv bij _ _ (fun _ => rfl)).symm
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨i, r⟩ _ => ?_
  dsimp only [bij, Equiv.coe_fn_mk]
  have hface_match :
      hochschildFace k A (n + 1) ⟨r.1 + 1, by omega⟩ (connesTermRaw k A (n + 1) i (tprod k a)) =
      connesTermRaw k A n (if h1 : r.1 + 1 < i.1 then ⟨i.1 - 1, by omega⟩
         else if h2 : r.1 + 1 = i.1 then ⟨i.1 - 1, by omega⟩
         else ⟨i.1, by omega⟩)
        (hochschildFace k A n (if h1 : r.1 + 1 < i.1 then ⟨r.1 + (n + 2 - i.1), by omega⟩
           else if h2 : r.1 + 1 = i.1 then ⟨n + 1, by omega⟩
           else ⟨r.1 - i.1, by omega⟩) (tprod k a)) := by
    by_cases h1 : r.1 + 1 < i.1
    · simp only [h1, dite_true, hochschildFace, connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 1; funext j
      have hlt_r : r.1 + 1 < n + 2 := by omega
      have hlt_t : r.1 + (n + 2 - i.1) < n + 1 := by omega
      simp only [hlt_r, hlt_t, dite_true]
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · simp only [hj0, ite_false]
        by_cases hj1 : j.1 < r.1 + 1
        · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = j.1 - 1 + (n + 2 - i.1) := by
            rw [mod_eq_of_lt (by omega)]; omega
          have hmod2 : (j.1 - 1 + (n + 2 - i.1)) % (n + 2) = j.1 - 1 + (n + 2 - i.1) := by
            apply mod_eq_of_lt; omega
          simp only [hj1, ite_true, hmod, show j.1 - 1 + (n + 2 - i.1) < r.1 + (n + 2 - i.1) by omega]
          exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
        · by_cases hj2 : j.1 = r.1 + 1
          · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = r.1 + (n + 2 - i.1) := by
              have h := mod_eq_of_lt (show j.1 - 1 + (n + 1 - (i.1 - 1)) < n + 1 by omega)
              rw [h]; omega
            have hmodA : (r.1 + 1 - 1 + (n + 2 - i.1)) % (n + 2) = r.1 + (n + 2 - i.1) := by
              apply mod_eq_of_lt; omega
            have hmodB : (r.1 + 1 + 1 - 1 + (n + 2 - i.1)) % (n + 2) = r.1 + (n + 2 - i.1) + 1 := by
              rw [mod_eq_of_lt (by omega)]; omega
            simp only [hmod]
            simp only [hj2, ite_false, ite_true, lt_irrefl, Nat.add_eq_zero_iff, one_ne_zero, and_false]
            exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; exact hmodA))) (congrArg a (Fin.ext (by dsimp; exact hmodB)))
          · simp only [hj1, hj2, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
            by_cases hj3 : j.1 < i.1
            · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = j.1 - 1 + (n + 2 - i.1) := by
                rw [mod_eq_of_lt (by omega)]; omega
              have hmod2 : (j.1 + (n + 2 - i.1)) % (n + 2) = j.1 - 1 + (n + 2 - i.1) + 1 := by
                have h := mod_eq_of_lt (show j.1 + (n + 2 - i.1) < n + 2 by omega)
                rw [h]; omega
              simp only [hmod, show ¬ (j.1 - 1 + (n + 2 - i.1) < r.1 + (n + 2 - i.1)) by omega,
                show ¬ (j.1 - 1 + (n + 2 - i.1) = r.1 + (n + 2 - i.1)) by omega, ite_false]
              exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
            · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = j.1 - i.1 := by
                have h1' : j.1 - 1 + (n + 1 - (i.1 - 1)) = (j.1 - i.1) + (n + 1) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              have hmod2 : (j.1 + (n + 2 - i.1)) % (n + 2) = j.1 - i.1 := by
                have h1' : j.1 + (n + 2 - i.1) = (j.1 - i.1) + (n + 2) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              simp only [hmod, show j.1 - i.1 < r.1 + (n + 2 - i.1) by omega, ite_true]
              exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
    · by_cases h2 : r.1 + 1 = i.1
      · simp only [h1, dite_false, dif_pos h2, hochschildFace, connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        congr 1; funext j
        have hlt_r : r.1 + 1 < n + 2 := by omega
        have hnlt_t : ¬ (n + 1 < n + 1) := lt_irrefl _
        simp only [hlt_r, hnlt_t, dite_true, dite_false]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ite_false]
          by_cases hj1 : j.1 < r.1 + 1
          · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = j.1 - 1 + (n + 2 - i.1) := by
              rw [mod_eq_of_lt (by omega)]; omega
            have hmod2 : (j.1 - 1 + (n + 2 - i.1)) % (n + 2) = j.1 - 1 + (n + 2 - i.1) := by
              apply mod_eq_of_lt; omega
            simp only [hj1, ite_true, hmod, show ¬ (j.1 - 1 + (n + 2 - i.1) = 0) by omega, ite_false]
            exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
          · by_cases hj2 : j.1 = r.1 + 1
            · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = 0 := by
                have h1' : j.1 - 1 + (n + 1 - (i.1 - 1)) = n + 1 := by omega
                rw [h1', Nat.mod_self]
              have hmodA : (r.1 + 1 - 1 + (n + 2 - i.1)) % (n + 2) = n + 1 := by
                have h1' : r.1 + 1 - 1 + (n + 2 - i.1) = n + 1 := by omega
                rw [h1', mod_eq_of_lt (by omega)]
              have hmodB : (r.1 + 1 + 1 - 1 + (n + 2 - i.1)) % (n + 2) = 0 := by
                have h1' : r.1 + 1 + 1 - 1 + (n + 2 - i.1) = n + 2 := by omega
                rw [h1', Nat.mod_self]
              simp only [hmod]
              simp only [hj2, ite_false, ite_true, lt_irrefl, Nat.add_eq_zero_iff, one_ne_zero, and_false]
              exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; exact hmodA))) (congrArg a (Fin.ext (by dsimp; exact hmodB)))
            · have hmod : (j.1 - 1 + (n + 1 - (i.1 - 1))) % (n + 1) = j.1 - i.1 := by
                have h1' : j.1 - 1 + (n + 1 - (i.1 - 1)) = (j.1 - i.1) + (n + 1) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              have hmod2 : (j.1 + (n + 2 - i.1)) % (n + 2) = j.1 - i.1 := by
                have h1' : j.1 + (n + 2 - i.1) = (j.1 - i.1) + (n + 2) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              simp only [hj1, hj2, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, hmod, show ¬ (j.1 - i.1 = 0) by omega]
              exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
      · simp only [h1, h2, dite_false, hochschildFace, connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        congr 1; funext j
        have hlt_r : r.1 + 1 < n + 2 := by omega
        have hlt_t : r.1 - i.1 < n + 1 := by omega
        simp only [hlt_r, hlt_t, dite_true]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ite_false]
          by_cases hj1 : j.1 < r.1 + 1
          · simp only [hj1, ite_true]
            by_cases hji : j.1 - 1 < i.1
            · have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 + (n + 1 - i.1) := by
                apply mod_eq_of_lt; omega
              have hmod2 : (j.1 - 1 + (n + 2 - i.1)) % (n + 2) = j.1 - 1 + (n + 1 - i.1) + 1 := by
                have h := mod_eq_of_lt (show j.1 - 1 + (n + 2 - i.1) < n + 2 by omega)
                rw [h]; omega
              simp only [hmod, show ¬ (j.1 - 1 + (n + 1 - i.1) < r.1 - i.1) by omega,
                show ¬ (j.1 - 1 + (n + 1 - i.1) = r.1 - i.1) by omega, ite_false]
              exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
            · have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 - i.1 := by
                have h1' : j.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i.1) + (n + 1) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              have hmod2 : (j.1 - 1 + (n + 2 - i.1)) % (n + 2) = j.1 - 1 - i.1 := by
                have h1' : j.1 - 1 + (n + 2 - i.1) = (j.1 - 1 - i.1) + (n + 2) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              simp only [hmod, show j.1 - 1 - i.1 < r.1 - i.1 by omega, ite_true]
              exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
          · by_cases hj2 : j.1 = r.1 + 1
            · have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = r.1 - i.1 := by
                have h1' : j.1 - 1 + (n + 1 - i.1) = (r.1 - i.1) + (n + 1) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              have hmodA : (r.1 + 1 - 1 + (n + 2 - i.1)) % (n + 2) = r.1 - i.1 := by
                have h1' : r.1 + 1 - 1 + (n + 2 - i.1) = (r.1 - i.1) + (n + 2) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              have hmodB : (r.1 + 1 + 1 - 1 + (n + 2 - i.1)) % (n + 2) = r.1 - i.1 + 1 := by
                have h1' : r.1 + 1 + 1 - 1 + (n + 2 - i.1) = (r.1 - i.1 + 1) + (n + 2) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              simp only [hmod]
              simp only [hj2, ite_false, ite_true, lt_irrefl, Nat.add_eq_zero_iff, one_ne_zero, and_false]
              exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp; exact hmodA))) (congrArg a (Fin.ext (by dsimp; exact hmodB)))
            · have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 - i.1 := by
                have h1' : j.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i.1) + (n + 1) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              have hmod2 : (j.1 + (n + 2 - i.1)) % (n + 2) = j.1 - 1 - i.1 + 1 := by
                have h1' : j.1 + (n + 2 - i.1) = (j.1 - 1 - i.1 + 1) + (n + 2) := by omega
                rw [h1', add_mod_right, mod_eq_of_lt (by omega)]
              simp only [hj1, hj2, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, hmod, show ¬ (j.1 - 1 - i.1 < r.1 - i.1) by omega,
                show ¬ (j.1 - 1 - i.1 = r.1 - i.1) by omega]
              exact congrArg a (Fin.ext (by dsimp; rw [hmod2]; try omega))
  have hsign_cancel : (-1 : k) ^ (r.1 + 1) * (-1 : k) ^ ((n + 1) * i.1) + (-1 : k) ^ (n * (if h1 : r.1 + 1 < i.1 then (⟨i.1 - 1, by omega⟩ : Fin (n + 1))
                         else if h2 : r.1 + 1 = i.1 then ⟨i.1 - 1, by omega⟩
                         else ⟨i.1, by omega⟩).1) * (-1 : k) ^ (if h1 : r.1 + 1 < i.1 then (⟨r.1 + (n + 2 - i.1), by omega⟩ : Fin (n + 2))
                    else if h2 : r.1 + 1 = i.1 then ⟨n + 1, by omega⟩
                    else ⟨r.1 - i.1, by omega⟩).1 = 0 := by
    rw [← pow_add, ← pow_add]
    by_cases h1 : r.1 + 1 < i.1
    · simp only [h1, dite_true]
      have hdiff : r.1 + 1 + (n + 1) * i.1 + (n * (i.1 - 1) + (r.1 + (n + 2 - i.1))) =
          2 * (r.1 + n * i.1 + 1) + 1 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0) with ⟨i', hi'⟩
        have hni : n + 2 - i.1 + i.1 = n + 2 := Nat.sub_add_cancel (by omega)
        set d := n + 2 - i.1
        rw [hi'] at hni ⊢
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hni ⊢
        have hmul : (n + 1) * (i' + 1) = n * i' + n + i' + 1 := by ring
        have hmul2 : n * (i' + 1) = n * i' + n := by ring
        omega
      have hodd : Odd (r.1 + 1 + (n + 1) * i.1 + (n * (i.1 - 1) + (r.1 + (n + 2 - i.1)))) :=
        ⟨r.1 + n * i.1 + 1, hdiff⟩
      have hmul : (-1 : k) ^ (r.1 + 1 + (n + 1) * i.1) * (-1 : k) ^ (n * (i.1 - 1) + (r.1 + (n + 2 - i.1))) = -1 := by
        rw [← pow_add]; exact hodd.neg_one_pow
      have hsq : ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have heq : (-1 : k) ^ (n * (i.1 - 1) + (r.1 + (n + 2 - i.1))) =
          - ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) := by
        calc (-1 : k) ^ (n * (i.1 - 1) + (r.1 + (n + 2 - i.1)))
            = 1 * (-1 : k) ^ (n * (i.1 - 1) + (r.1 + (n + 2 - i.1))) := (one_mul _).symm
          _ = ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) *
                ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1) * (-1 : k) ^ (n * (i.1 - 1) + (r.1 + (n + 2 - i.1)))) := by
              rw [← mul_assoc, ← sq, hsq]
          _ = - ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) := by rw [hmul, mul_neg_one]
      rw [heq, add_neg_cancel]
    · by_cases h2 : r.1 + 1 = i.1
      · simp only [h1, dite_false, dif_pos h2]
        have hodd : Odd (r.1 + 1 + (n + 1) * i.1 + (n * (i.1 - 1) + (n + 1))) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0) with ⟨j, hj⟩
          refine ⟨(n + 1) * i.1, ?_⟩
          rw [h2, hj, Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
        have hmul : (-1 : k) ^ (r.1 + 1 + (n + 1) * i.1) * (-1 : k) ^ (n * (i.1 - 1) + (n + 1)) = -1 := by
          rw [← pow_add]; exact hodd.neg_one_pow
        have hsq : ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have heq : (-1 : k) ^ (n * (i.1 - 1) + (n + 1)) =
            - ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) := by
          calc (-1 : k) ^ (n * (i.1 - 1) + (n + 1))
              = 1 * (-1 : k) ^ (n * (i.1 - 1) + (n + 1)) := (one_mul _).symm
            _ = ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) *
                  ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1) * (-1 : k) ^ (n * (i.1 - 1) + (n + 1))) := by
                rw [← mul_assoc, ← sq, hsq]
            _ = - ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) := by rw [hmul, mul_neg_one]
        rw [heq, add_neg_cancel]
      · simp only [h1, h2, dite_false]
        have hodd : Odd (r.1 + 1 + (n + 1) * i.1 + (n * i.1 + (r.1 - i.1))) := by
          rcases Nat.exists_eq_add_of_le (show i.1 ≤ r.1 by omega) with ⟨d, hd⟩
          refine ⟨r.1 + n * i.1, ?_⟩
          rw [hd, Nat.add_sub_cancel_left]; ring
        have hmul : (-1 : k) ^ (r.1 + 1 + (n + 1) * i.1) * (-1 : k) ^ (n * i.1 + (r.1 - i.1)) = -1 := by
          rw [← pow_add]; exact hodd.neg_one_pow
        have hsq : ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have heq : (-1 : k) ^ (n * i.1 + (r.1 - i.1)) =
            - ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) := by
          calc (-1 : k) ^ (n * i.1 + (r.1 - i.1))
              = 1 * (-1 : k) ^ (n * i.1 + (r.1 - i.1)) := (one_mul _).symm
            _ = ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) *
                  ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1) * (-1 : k) ^ (n * i.1 + (r.1 - i.1))) := by
                rw [← mul_assoc, ← sq, hsq]
            _ = - ((-1 : k) ^ (r.1 + 1 + (n + 1) * i.1)) := by rw [hmul, mul_neg_one]
        rw [heq, add_neg_cancel]
  have hfst : (if h1 : r.1 + 1 < i.1 then ((⟨i.1 - 1, by omega⟩ : Fin (n + 1)), (⟨r.1 + (n + 2 - i.1), by omega⟩ : Fin (n + 2)))
      else if h2 : r.1 + 1 = i.1 then (⟨i.1 - 1, by omega⟩, ⟨n + 1, by omega⟩)
      else (⟨i.1, by omega⟩, ⟨r.1 - i.1, by omega⟩)).1 =
      (if h1 : r.1 + 1 < i.1 then ⟨i.1 - 1, by omega⟩
       else if h2 : r.1 + 1 = i.1 then ⟨i.1 - 1, by omega⟩
       else ⟨i.1, by omega⟩) := by split_ifs <;> rfl
  have hsnd : (if h1 : r.1 + 1 < i.1 then ((⟨i.1 - 1, by omega⟩ : Fin (n + 1)), (⟨r.1 + (n + 2 - i.1), by omega⟩ : Fin (n + 2)))
      else if h2 : r.1 + 1 = i.1 then (⟨i.1 - 1, by omega⟩, ⟨n + 1, by omega⟩)
      else (⟨i.1, by omega⟩, ⟨r.1 - i.1, by omega⟩)).2 =
      (if h1 : r.1 + 1 < i.1 then ⟨r.1 + (n + 2 - i.1), by omega⟩
       else if h2 : r.1 + 1 = i.1 then ⟨n + 1, by omega⟩
       else ⟨r.1 - i.1, by omega⟩) := by split_ifs <;> rfl
  rw [hfst, hsnd, hface_match, ← add_smul]
  have hsc : (-1 : k) ^ (r.1 + 1) * (-1 : k) ^ ((n + 1) * i.1) + (-1 : k) ^ (if h1 : r.1 + 1 < i.1 then (⟨r.1 + (n + 2 - i.1), by omega⟩ : Fin (n + 2))
                    else if h2 : r.1 + 1 = i.1 then ⟨n + 1, by omega⟩
                    else ⟨r.1 - i.1, by omega⟩).1 * (-1 : k) ^ (n * (if h1 : r.1 + 1 < i.1 then (⟨i.1 - 1, by omega⟩ : Fin (n + 1))
                         else if h2 : r.1 + 1 = i.1 then ⟨i.1 - 1, by omega⟩
                         else ⟨i.1, by omega⟩).1) = 0 := by
    rw [mul_comm ((-1 : k) ^ (if h1 : r.1 + 1 < i.1 then (⟨r.1 + (n + 2 - i.1), by omega⟩ : Fin (n + 2))
                    else if h2 : r.1 + 1 = i.1 then ⟨n + 1, by omega⟩
                    else ⟨r.1 - i.1, by omega⟩).1)]
    exact hsign_cancel
  rw [hsc, zero_smul]
lemma z91 {A : Type u} [Ring A] [Algebra k A] (n : ℕ) : (normHochschild_b k A (n + 1)).comp (normHochschild_B k A (n + 1)) + (normHochschild_B k A n).comp (normHochschild_b k A n) = 0 := by
  apply Submodule.linearMap_qext (degenSubmodule k A (n + 1))
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, normHochschild_b, normHochschild_B, Submodule.mapQ_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_add]
  have h := LinearMap.congr_fun (z4 k (A := A) n) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [h, Submodule.Quotient.mk_zero]
end HochschildConnes
section ShuffleAndConnesCompat
variable (k : Type u) [CommRing k]
lemma z43 {B : Type u} [Ring B] [Algebra k B] {n1 n2 : ℕ} (h : n1 = n2) (f : Fin (n1 + 1) → B) : gradedCast k (obj := HochschildChain k B) h (tprod k f) =
      tprod k (fun j : Fin (n2 + 1) => f ⟨j.1, by omega⟩) := by
  subst h; rfl
lemma z27 {B : Type u} [Ring B] [Algebra k B] {n1 n2 : ℕ} (h : n1 = n2) (f : Fin (n1 + 1) → B) : gradedCast k (obj := (z147 k B).obj) h (tprod k f) =
      tprod k (fun j : Fin (n2 + 1) => f ⟨j.1, by omega⟩) := by
  subst h; rfl
lemma z20 {A A' : Type u} [Ring A] [Algebra k A]
    [Ring A'] [Algebra k A'] {n1 n2 : ℕ} (h : n1 = n2)
    (f : Fin (n1 + 1) → A) (g : Fin (n1 + 1) → A') :
    gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) h (tprod k f ⊗ₜ[k] tprod k g) =
      tprod k (fun j : Fin (n2 + 1) => f ⟨j.1, by omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (n2 + 1) => g ⟨j.1, by omega⟩) := by
  subst h; rfl
abbrev Shuf (p q : ℕ) : Type :=
  { w : Fin (p + q) → Bool // (Finset.univ.filter (fun i : Fin (p + q) => w i = false)).card = p }
def z173 {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ∑ i : Fin n,
    if w i = true then (Finset.univ.filter (fun j : Fin n => i.1 < j.1 ∧ w j = false)).card
    else 0
def z137 {n : ℕ} (w : Fin n → Bool) (m : Fin n) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => t.1 < m.1 ∧ w t = false)).card
def z145 {n : ℕ} (w : Fin n → Bool) (m : Fin n) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => t.1 < m.1 ∧ w t = true)).card
lemma z111 {p q : ℕ} (w : Shuf p q) (m : Fin (p + q)) (hm : w.1 m = false) : z137 w.1 m < p := by
  calc z137 w.1 m
      < (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = false)).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset (fun t ht => by
          simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht.2)]
        exact ⟨m, by simp [hm], by simp⟩
    _ = p := w.2
lemma z146 {p q : ℕ} (w : Shuf p q) : (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = true)).card = q := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = false)) (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
  have hunion : (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = false)) ∪ (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = true)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases w.1 i <;> simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, w.2] at hcard
  omega
lemma z117 {p q : ℕ} (w : Shuf p q) (m : Fin (p + q)) (hm : w.1 m = true) : z145 w.1 m < q := by
  calc z145 w.1 m
      < (Finset.univ.filter (fun i : Fin (p + q) => w.1 i = true)).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset (fun t ht => by
          simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht.2)]
        exact ⟨m, by simp [hm], by simp⟩
    _ = q := z146 w
def z172 {A : Type u} [One A] {r p q : ℕ} (w : Shuf p q) (a : Fin (p + r + 1) → A) : Fin (p + q + r + 1) → A := fun j =>
  if h : j.1 ≤ r then a ⟨j.1, by omega⟩
  else
    let m : Fin (p + q) := ⟨j.1 - (r + 1), by omega⟩
    if hm : w.1 m = false then
      a ⟨r + 1 + z137 w.1 m, by have := z111 w m hm; omega⟩
    else 1
def z167 {A' : Type u} [One A'] {r p q : ℕ} (w : Shuf p q) (b : Fin (q + r + 1) → A') : Fin (p + q + r + 1) → A' := fun j =>
  if h : j.1 ≤ r then b ⟨j.1, by omega⟩
  else
    let m : Fin (p + q) := ⟨j.1 - (r + 1), by omega⟩
    if hm : w.1 m = true then
      b ⟨r + 1 + z145 w.1 m, by have := z117 w m hm; omega⟩
    else 1
def z170 {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => w i.succ
lemma z99 {n : ℕ} (w : Fin (n + 1) → Bool) (m : Fin n) : z137 w m.succ = (if w 0 = false then 1 else 0) + z137 (z170 w) m := by
  simp only [z137, z170]
  have hsplit : (Finset.univ.filter (fun t : Fin (n + 1) => t.1 < m.succ.1 ∧ w t = false)) = (if w 0 = false then ({(0 : Fin (n + 1))} : Finset (Fin (n + 1))) else ∅) ∪ (Finset.univ.filter (fun t : Fin n => t.1 < m.1 ∧ w t.succ = false)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext t
    refine Fin.cases ?_ ?_ t
    · simp only [mem_filter, mem_univ, true_and, Fin.val_zero, Fin.val_succ, Nat.succ_pos, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    · intro i
      simp only [mem_filter, mem_univ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
      split_ifs <;> simp [Fin.succ_ne_zero]
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_map]
    split_ifs <;> simp
  · split_ifs
    · simp [Fin.succ_ne_zero]
    · simp
lemma z106 {n : ℕ} (w : Fin (n + 1) → Bool) (m : Fin n) : z145 w m.succ = (if w 0 = true then 1 else 0) + z145 (z170 w) m := by
  simp only [z145, z170]
  have hsplit : (Finset.univ.filter (fun t : Fin (n + 1) => t.1 < m.succ.1 ∧ w t = true)) = (if w 0 = true then ({(0 : Fin (n + 1))} : Finset (Fin (n + 1))) else ∅) ∪ (Finset.univ.filter (fun t : Fin n => t.1 < m.1 ∧ w t.succ = true)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext t
    refine Fin.cases ?_ ?_ t
    · simp only [mem_filter, mem_univ, true_and, Fin.val_zero, Fin.val_succ, Nat.succ_pos, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    · intro i
      simp only [mem_filter, mem_univ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
      split_ifs <;> simp [Fin.succ_ne_zero]
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_map]
    split_ifs <;> simp
  · split_ifs
    · simp [Fin.succ_ne_zero]
    · simp
lemma z157 {n : ℕ} (w : Fin (n + 1) → Bool) : z173 w = (if w 0 = true then (Finset.univ.filter (fun j : Fin n => w j.succ = false)).card
      else 0) + z173 (z170 w) := by
  simp only [z173, z170, Fin.sum_univ_succ]
  congr 1
  · by_cases h0 : w 0 = true
    · simp only [h0, ite_true]
      refine Finset.card_bij (fun j hj => j.pred (by
        rcases mem_filter.mp hj with ⟨_, hlt, _⟩
        intro h; subst h; simp at hlt)) ?_ ?_ ?_
      · intro j hj
        rcases mem_filter.mp hj with ⟨_, _, hwf⟩
        simp only [mem_filter, mem_univ, true_and, Fin.succ_pred]
        exact hwf
      · intro j1 hj1 j2 hj2 heq
        simpa [Fin.succ_pred] using congrArg Fin.succ heq
      · intro j hj
        rcases mem_filter.mp hj with ⟨_, hwf⟩
        exact ⟨j.succ, by simp [hwf], by simp⟩
    · simp [h0]
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i.succ = true
    · simp only [hi, ite_true]
      refine Finset.card_bij (fun j hj => j.pred (by
        rcases mem_filter.mp hj with ⟨_, hlt, _⟩
        intro h; subst h; simp at hlt)) ?_ ?_ ?_
      · intro j hj
        rcases mem_filter.mp hj with ⟨_, hlt, hwf⟩
        have hjne : j ≠ 0 := fun h => by subst h; simp at hlt
        change (j.pred hjne) ∈ Finset.univ.filter (fun j => i.1 < j.1 ∧ w j.succ = false)
        simp only [mem_filter, mem_univ, true_and, Fin.succ_pred]
        refine ⟨?_, hwf⟩
        have : j.1 = (j.pred hjne).1 + 1 := by simpa using (Fin.val_succ (j.pred hjne))
        have : i.succ.1 = i.1 + 1 := Fin.val_succ i
        omega
      · intro j1 hj1 j2 hj2 heq
        simpa [Fin.succ_pred] using congrArg Fin.succ heq
      · intro j hj
        rcases mem_filter.mp hj with ⟨_, hlt, hwf⟩
        exact ⟨j.succ, by simp [hlt, hwf], by simp⟩
    · simp [hi]
lemma z48 {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] :
    ∀ (s r p q : ℕ) (_ : p + q = s) (a : Fin (p + r + 1) → A) (b : Fin (q + r + 1) → A'), z166 k (z147 k A) (z147 k A') r p q (tprod k a ⊗ₜ[k] tprod k b) =
      ∑ w : Shuf p q, ((-1 : k) ^ z173 w.1) • (tprod k (z172 w a) ⊗ₜ[k] tprod k (z167 w b)) := by
  intro s
  induction s with
  | zero =>
    intro r p q hsum a b
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    have huniq : ∀ w : Shuf 0 0, w = ⟨Fin.elim0, by simp⟩ := fun w => by
      ext i; exact Fin.elim0 i
    have hcard : (Finset.univ : Finset (Shuf 0 0)) = {⟨Fin.elim0, by simp⟩} := by
      ext w; simp [huniq w]
    rw [hcard, Finset.sum_singleton]
    simp only [z166, LinearMap.id_apply, z173]
    have h0 : (∑ x : Fin (0 + 0), if x.elim0 = true then (Finset.univ.filter fun x_1 : Fin (0 + 0) => x.1 < x_1.1 ∧ x_1.elim0 = false).card else 0) = 0 :=
      Finset.sum_eq_zero (fun x _ => Fin.elim0 x)
    rw [h0, pow_zero, one_smul]
    refine congrArg₂ (· ⊗ₜ[k] ·) (congrArg (tprod k) (funext fun j => ?_)) (congrArg (tprod k) (funext fun j => ?_))
    · simp [z172, show j.1 ≤ r by omega]
    · simp [z167, show j.1 ≤ r by omega]
  | succ m ih =>
    intro r p q hsum a b
    have hcast_tprod : ∀ {B : Type u} [Ring B] [Algebra k B] {n1 n2 : ℕ} (h : n1 = n2) (f : Fin (n1 + 1) → B), gradedCast k (obj := HochschildChain k B) h (tprod k f) =
          tprod k (fun j : Fin (n2 + 1) => f ⟨j.1, by omega⟩) := by
      intro B _ _ n1 n2 h f; subst h; rfl
    have hcast_diag : ∀ {n1 n2 : ℕ} (h : n1 = n2) (f : Fin (n1 + 1) → A) (g : Fin (n1 + 1) → A'), gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) h (tprod k f ⊗ₜ[k] tprod k g) =
          tprod k (fun j : Fin (n2 + 1) => f ⟨j.1, by omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (n2 + 1) => g ⟨j.1, by omega⟩) := by
      intro n1 n2 h f g; subst h; rfl
    let consFalse : ∀ {p' q' : ℕ}, Shuf p' q' → Shuf (p' + 1) q' := fun {p' q'} w =>
      ⟨fun i => Fin.cases false (fun j => w.1 j) (i.cast (by omega : p' + 1 + q' = p' + q' + 1)),
       by
         let emb : Fin (p' + q') ↪ Fin (p' + 1 + q') :=
           ⟨fun j => ⟨j.1 + 1, by omega⟩, fun j1 j2 h => Fin.ext (by
             have := congrArg Fin.val h; exact Nat.succ.inj this)⟩
         have hfilt : (Finset.univ.filter (fun i : Fin (p' + 1 + q') =>
               (Fin.cases false (fun j => w.1 j) (i.cast (by omega : p' + 1 + q' = p' + q' + 1)) : Bool) = false)) = ({⟨0, by omega⟩} : Finset (Fin (p' + 1 + q'))) ∪ (Finset.univ.filter (fun j : Fin (p' + q') => w.1 j = false)).map emb := by
           ext i
           simp only [mem_filter, mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Finset.mem_map]
           rcases Fin.eq_zero_or_eq_succ (i.cast (by omega : p' + 1 + q' = p' + q' + 1)) with h0 | ⟨j, hj⟩
           · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := congrArg Fin.val h0; simpa using this)
             rw [h0]; simp [hi0]
           · have hij : i.1 = j.1 + 1 := by have := congrArg Fin.val hj; simpa using this
             rw [hj]; simp only [Fin.cases_succ]
             constructor
             · intro hw; right; exact ⟨j, hw, Fin.ext (by change j.1 + 1 = i.1; omega)⟩
             · rintro (h0 | ⟨j', hw', heq⟩)
               · have := congrArg Fin.val h0; dsimp at this; omega
               · have hjj' : j' = j := Fin.ext (by have : j'.1 + 1 = i.1 := congrArg Fin.val heq; omega)
                 subst hjj'; exact hw'
         rw [hfilt, Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_map, w.2, add_comm]
         rw [Finset.disjoint_singleton_left]; intro h; rcases Finset.mem_map.mp h with ⟨j, _, heq⟩
         have : j.1 + 1 = 0 := congrArg Fin.val heq; omega⟩
    let consTrue : ∀ {p' q' : ℕ}, Shuf p' q' → Shuf p' (q' + 1) := fun {p' q'} w =>
      ⟨fun i => Fin.cases true (fun j => w.1 j) (i.cast (by omega : p' + (q' + 1) = p' + q' + 1)),
       by
         let emb : Fin (p' + q') ↪ Fin (p' + (q' + 1)) :=
           ⟨fun j => ⟨j.1 + 1, by omega⟩, fun j1 j2 h => Fin.ext (by
             have := congrArg Fin.val h; exact Nat.succ.inj this)⟩
         have hfilt : (Finset.univ.filter (fun i : Fin (p' + (q' + 1)) =>
               (Fin.cases true (fun j => w.1 j) (i.cast (by omega : p' + (q' + 1) = p' + q' + 1)) : Bool) = false)) = (Finset.univ.filter (fun j : Fin (p' + q') => w.1 j = false)).map emb := by
           ext i
           simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
           rcases Fin.eq_zero_or_eq_succ (i.cast (by omega : p' + (q' + 1) = p' + q' + 1)) with h0 | ⟨j, hj⟩
           · rw [h0]; simp only [Fin.cases_zero, Bool.true_eq_false, false_iff, not_exists, not_and]
             intro j _ heq
             have h1 : j.1 + 1 = i.1 := congrArg Fin.val heq
             have h2 : i.1 = 0 := congrArg Fin.val h0
             omega
           · have hij : i.1 = j.1 + 1 := by have := congrArg Fin.val hj; simpa using this
             rw [hj]; simp only [Fin.cases_succ]
             constructor
             · intro hw; exact ⟨j, hw, Fin.ext (by change j.1 + 1 = i.1; omega)⟩
             · rintro ⟨j', hw', heq⟩
               have hjj' : j' = j := Fin.ext (by have : j'.1 + 1 = i.1 := congrArg Fin.val heq; omega)
               subst hjj'; exact hw'
         rw [hfilt, Finset.card_map, w.2]⟩
    have hconsF_term : ∀ {p' q' : ℕ} (w : Shuf p' q') (a' : Fin (p' + 1 + r + 1) → A) (b' : Fin (q' + r + 1) → A'), gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) (by omega : p' + q' + (r + 1) = p' + 1 + q' + r) (tprod k (z172 (r := r + 1) w (fun j : Fin (p' + (r + 1) + 1) => a' ⟨j.1, by omega⟩)) ⊗ₜ[k] tprod k (z167 (r := r + 1) w (fun j : Fin (q' + (r + 1) + 1) =>
             if h : j.1 ≤ r then b' ⟨j.1, by omega⟩ else if j.1 = r + 1 then 1 else b' ⟨j.1 - 1, by omega⟩))) =
        tprod k (z172 (r := r) (consFalse w) a') ⊗ₜ[k] tprod k (z167 (r := r) (consFalse w) b') := by
      intro p' q' w a' b'
      rw [hcast_diag]
      congr 1
      · congr 1; funext j
        simp only [z172, consFalse]
        by_cases h1 : j.1 ≤ r
        · simp [h1, show j.1 ≤ r + 1 by omega]
        · by_cases h2 : j.1 = r + 1
          · have hle : j.1 ≤ r + 1 := by omega
            have h0 : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + 1 + q')).cast (by omega : p' + 1 + q' = p' + q' + 1)) = 0 := by
              ext; dsimp; omega
            have hcf0 : z137 (consFalse w).1 ⟨j.1 - (r + 1), by omega⟩ = 0 := by
              simp only [z137]
              convert Finset.card_empty
              ext t; simp [show j.1 - (r + 1) = 0 by omega]
            simp only [hle, dite_true, h1, dite_false, h0, Fin.cases_zero]
            congr 1; ext; dsimp [consFalse] at hcf0 ⊢; rw [hcf0]; omega
          · have hle : ¬ (j.1 ≤ r + 1) := by omega
            let m' : Fin (p' + q') := ⟨j.1 - (r + 2), by omega⟩
            have hm_cast : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + 1 + q')).cast (by omega : p' + 1 + q' = p' + q' + 1)) = m'.succ := by
              ext; dsimp [m']; omega
            have hcf : z137 (consFalse w).1 ⟨j.1 - (r + 1), by omega⟩ =
                1 + z137 w.1 m' := by
              let w1 : Fin (p' + q' + 1) → Bool := fun i => (consFalse w).1 (i.cast (by omega))
              have h1' : z137 (consFalse w).1 ⟨j.1 - (r + 1), by omega⟩ = z137 w1 m'.succ := by
                simp only [z137, w1]
                refine Finset.card_bij (fun t _ => t.cast (by omega)) ?_ ?_ ?_
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht ⊢
                  exact ⟨by dsimp [m']; omega, by simpa using ht.2⟩
                · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht
                  refine ⟨t.cast (by omega), ?_, by ext; rfl⟩
                  simp only [mem_filter, mem_univ, true_and, Fin.val_cast]
                  exact ⟨by dsimp [m'] at ht; omega, by simpa only [Fin.cast_cast, Fin.cast_refl] using ht.2⟩
              rw [h1', z99]
              have hw10 : w1 0 = false := by simp [w1, consFalse]
              have htail : z170 w1 = w.1 := by funext i; simp [z170, w1, consFalse]
              rw [hw10, if_pos rfl, htail]
            have hm_eq : (⟨j.1 - (r + 1 + 1), by omega⟩ : Fin (p' + q')) = m' := rfl
            simp only [hle, h1, dite_false, hm_cast, Fin.cases_succ, hm_eq]
            by_cases hwm : w.1 m' = false
            · simp only [hwm, dite_true]; exact congrArg a' (Fin.ext (by dsimp only [m'] at hcf ⊢; rw [hcf]; omega))
            · simp [hwm]
      · congr 1; funext j
        simp only [z167, consFalse]
        by_cases h1 : j.1 ≤ r
        · simp [h1, show j.1 ≤ r + 1 by omega]
        · by_cases h2 : j.1 = r + 1
          · have hle : j.1 ≤ r + 1 := by omega
            have h0 : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + 1 + q')).cast (by omega : p' + 1 + q' = p' + q' + 1)) = 0 := by
              ext; dsimp; omega
            simp [h2, Fin.cases_zero]
          · have hle : ¬ (j.1 ≤ r + 1) := by omega
            let m' : Fin (p' + q') := ⟨j.1 - (r + 2), by omega⟩
            have hm_cast : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + 1 + q')).cast (by omega : p' + 1 + q' = p' + q' + 1)) = m'.succ := by
              ext; dsimp [m']; omega
            have hct : z145 (consFalse w).1 ⟨j.1 - (r + 1), by omega⟩ = z145 w.1 m' := by
              let w1 : Fin (p' + q' + 1) → Bool := fun i => (consFalse w).1 (i.cast (by omega))
              have h1' : z145 (consFalse w).1 ⟨j.1 - (r + 1), by omega⟩ = z145 w1 m'.succ := by
                simp only [z145, w1]
                refine Finset.card_bij (fun t _ => t.cast (by omega)) ?_ ?_ ?_
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht ⊢
                  exact ⟨by dsimp [m']; omega, by simpa using ht.2⟩
                · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht
                  refine ⟨t.cast (by omega), ?_, by ext; rfl⟩
                  simp only [mem_filter, mem_univ, true_and, Fin.val_cast]
                  exact ⟨by dsimp [m'] at ht; omega, by simpa only [Fin.cast_cast, Fin.cast_refl] using ht.2⟩
              rw [h1', z106]
              have hw10 : w1 0 = false := by simp [w1, consFalse]
              have htail : z170 w1 = w.1 := by funext i; simp [z170, w1, consFalse]
              rw [hw10, if_neg Bool.false_ne_true, zero_add, htail]
            have hm_eq : (⟨j.1 - (r + 1 + 1), by omega⟩ : Fin (p' + q')) = m' := rfl
            simp only [hle, h1, dite_false, hm_cast, Fin.cases_succ, hm_eq]
            by_cases hwm : w.1 m' = true
            · have hgt : ¬ (r + 1 + 1 + z145 w.1 m' ≤ r) := by omega
              have hne : ¬ (r + 1 + 1 + z145 w.1 m' = r + 1) := by omega
              simp only [hwm, dite_true, hgt, dite_false, hne, ite_false]
              exact congrArg b' (Fin.ext (by dsimp only [m', consFalse] at hct ⊢; rw [hct]; omega))
            · simp [hwm]
    have hconsT_term : ∀ {p' q' : ℕ} (w : Shuf p' q') (a' : Fin (p' + r + 1) → A) (b' : Fin (q' + 1 + r + 1) → A'), gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) (by omega : p' + q' + (r + 1) = p' + (q' + 1) + r) (tprod k (z172 (r := r + 1) w (fun j : Fin (p' + (r + 1) + 1) =>
             if h : j.1 ≤ r then a' ⟨j.1, by omega⟩ else if j.1 = r + 1 then 1 else a' ⟨j.1 - 1, by omega⟩)) ⊗ₜ[k] tprod k (z167 (r := r + 1) w (fun j : Fin (q' + (r + 1) + 1) => b' ⟨j.1, by omega⟩))) =
        tprod k (z172 (r := r) (consTrue w) a') ⊗ₜ[k] tprod k (z167 (r := r) (consTrue w) b') := by
      intro p' q' w a' b'
      rw [hcast_diag]
      congr 1
      · congr 1; funext j
        simp only [z172, consTrue]
        by_cases h1 : j.1 ≤ r
        · simp [h1, show j.1 ≤ r + 1 by omega]
        · by_cases h2 : j.1 = r + 1
          · have hle : j.1 ≤ r + 1 := by omega
            have h0 : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + (q' + 1))).cast (by omega : p' + (q' + 1) = p' + q' + 1)) = 0 := by
              ext; dsimp; omega
            simp [h2, Fin.cases_zero]
          · have hle : ¬ (j.1 ≤ r + 1) := by omega
            let m' : Fin (p' + q') := ⟨j.1 - (r + 2), by omega⟩
            have hm_cast : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + (q' + 1))).cast (by omega : p' + (q' + 1) = p' + q' + 1)) = m'.succ := by
              ext; dsimp [m']; omega
            have hcf : z137 (consTrue w).1 ⟨j.1 - (r + 1), by omega⟩ = z137 w.1 m' := by
              let w1 : Fin (p' + q' + 1) → Bool := fun i => (consTrue w).1 (i.cast (by omega))
              have h1' : z137 (consTrue w).1 ⟨j.1 - (r + 1), by omega⟩ = z137 w1 m'.succ := by
                simp only [z137, w1]
                refine Finset.card_bij (fun t _ => t.cast (by omega)) ?_ ?_ ?_
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht ⊢
                  exact ⟨by dsimp [m']; omega, by simpa using ht.2⟩
                · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht
                  refine ⟨t.cast (by omega), ?_, by ext; rfl⟩
                  simp only [mem_filter, mem_univ, true_and, Fin.val_cast]
                  exact ⟨by dsimp [m'] at ht; omega, by simpa only [Fin.cast_cast, Fin.cast_refl] using ht.2⟩
              rw [h1', z99]
              have hw10 : w1 0 = true := by simp [w1, consTrue]
              have htail : z170 w1 = w.1 := by funext i; simp [z170, w1, consTrue]
              rw [hw10, if_neg (by decide : (true : Bool) ≠ false), zero_add, htail]
            have hm_eq : (⟨j.1 - (r + 1 + 1), by omega⟩ : Fin (p' + q')) = m' := rfl
            simp only [hle, h1, dite_false, hm_cast, Fin.cases_succ, hm_eq]
            by_cases hwm : w.1 m' = false
            · have hgt : ¬ (r + 1 + 1 + z137 w.1 m' ≤ r) := by omega
              have hne : ¬ (r + 1 + 1 + z137 w.1 m' = r + 1) := by omega
              simp only [hwm, dite_true, hgt, dite_false, hne, ite_false]
              exact congrArg a' (Fin.ext (by dsimp only [m', consTrue] at hcf ⊢; rw [hcf]; omega))
            · simp [hwm]
      · congr 1; funext j
        simp only [z167, consTrue]
        by_cases h1 : j.1 ≤ r
        · simp [h1, show j.1 ≤ r + 1 by omega]
        · by_cases h2 : j.1 = r + 1
          · have hle : j.1 ≤ r + 1 := by omega
            have h0 : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + (q' + 1))).cast (by omega : p' + (q' + 1) = p' + q' + 1)) = 0 := by
              ext; dsimp; omega
            have hct0 : z145 (consTrue w).1 ⟨j.1 - (r + 1), by omega⟩ = 0 := by
              simp only [z145]
              convert Finset.card_empty
              ext t; simp [show j.1 - (r + 1) = 0 by omega]
            simp only [hle, dite_true, h1, dite_false, h0, Fin.cases_zero]
            congr 1; ext; dsimp [consTrue] at hct0 ⊢; rw [hct0]; omega
          · have hle : ¬ (j.1 ≤ r + 1) := by omega
            let m' : Fin (p' + q') := ⟨j.1 - (r + 2), by omega⟩
            have hm_cast : ((⟨j.1 - (r + 1), by omega⟩ : Fin (p' + (q' + 1))).cast (by omega : p' + (q' + 1) = p' + q' + 1)) = m'.succ := by
              ext; dsimp [m']; omega
            have hct : z145 (consTrue w).1 ⟨j.1 - (r + 1), by omega⟩ =
                1 + z145 w.1 m' := by
              let w1 : Fin (p' + q' + 1) → Bool := fun i => (consTrue w).1 (i.cast (by omega))
              have h1' : z145 (consTrue w).1 ⟨j.1 - (r + 1), by omega⟩ = z145 w1 m'.succ := by
                simp only [z145, w1]
                refine Finset.card_bij (fun t _ => t.cast (by omega)) ?_ ?_ ?_
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht ⊢
                  exact ⟨by dsimp [m']; omega, by simpa using ht.2⟩
                · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
                · intro t ht
                  simp only [mem_filter, mem_univ, true_and] at ht
                  refine ⟨t.cast (by omega), ?_, by ext; rfl⟩
                  simp only [mem_filter, mem_univ, true_and, Fin.val_cast]
                  exact ⟨by dsimp [m'] at ht; omega, by simpa only [Fin.cast_cast, Fin.cast_refl] using ht.2⟩
              rw [h1', z106]
              have hw10 : w1 0 = true := by simp [w1, consTrue]
              have htail : z170 w1 = w.1 := by funext i; simp [z170, w1, consTrue]
              rw [hw10, if_pos rfl, htail]
            have hm_eq : (⟨j.1 - (r + 1 + 1), by omega⟩ : Fin (p' + q')) = m' := rfl
            simp only [hle, h1, dite_false, hm_cast, Fin.cases_succ, hm_eq]
            by_cases hwm : w.1 m' = true
            · simp only [hwm, dite_true]; exact congrArg b' (Fin.ext (by dsimp only [m'] at hct ⊢; rw [hct]; omega))
            · simp [hwm]
    have hinvF : ∀ {p' q' : ℕ} (w : Shuf p' q'), z173 (consFalse w).1 = z173 w.1 := by
      intro p' q' w
      let w1 : Fin (p' + q' + 1) → Bool := fun i => (consFalse w).1 (i.cast (by omega))
      have heq : z173 (consFalse w).1 = z173 w1 := by
        simp only [z173, w1]
        refine Fintype.sum_equiv (finCongr (by omega : p' + 1 + q' = p' + q' + 1)) _ _ fun i => ?_
        have hci : ((consFalse w).1 i = true) ↔ ((consFalse w).1 ((finCongr (by omega : p' + 1 + q' = p' + q' + 1) i).cast (by omega)) = true) := by
          simp only [finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
        by_cases hi : (consFalse w).1 i = true
        · rw [if_pos hi, if_pos (hci.mp hi)]
          refine Finset.card_bij (fun j _ => j.cast (by omega)) ?_ ?_ ?_
          · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact ⟨hj.1, by simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hj.2⟩
          · intro j1 _ j2 _ h; ext; have := congrArg Fin.val h; simpa using this
          · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
            refine ⟨j.cast (by omega), ?_, by ext; rfl⟩
            simp only [mem_filter, mem_univ, true_and, Fin.val_cast]
            exact ⟨hj.1, by simpa only [Fin.cast_cast, Fin.cast_refl] using hj.2⟩
        · rw [if_neg hi, if_neg (mt hci.mpr hi)]
      rw [heq, z157]
      have hw10 : w1 0 = false := by simp [w1, consFalse]
      have htail : z170 w1 = w.1 := by funext i; simp [z170, w1, consFalse]
      rw [hw10, if_neg Bool.false_ne_true, zero_add, htail]
    have hinvT : ∀ {p' q' : ℕ} (w : Shuf p' q'), z173 (consTrue w).1 = p' + z173 w.1 := by
      intro p' q' w
      let w1 : Fin (p' + q' + 1) → Bool := fun i => (consTrue w).1 (i.cast (by omega))
      have heq : z173 (consTrue w).1 = z173 w1 := by
        simp only [z173, w1]
        refine Fintype.sum_equiv (finCongr (by omega : p' + (q' + 1) = p' + q' + 1)) _ _ fun i => ?_
        have hci : ((consTrue w).1 i = true) ↔ ((consTrue w).1 ((finCongr (by omega : p' + (q' + 1) = p' + q' + 1) i).cast (by omega)) = true) := by
          simp only [finCongr_apply, Fin.cast_refl, id_eq]
        by_cases hi : (consTrue w).1 i = true
        · rw [if_pos hi, if_pos (hci.mp hi)]
          refine Finset.card_bij (fun j _ => j.cast (by omega)) ?_ ?_ ?_
          · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact ⟨hj.1, by simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hj.2⟩
          · intro j1 _ j2 _ h; ext; have := congrArg Fin.val h; simpa using this
          · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
            refine ⟨j.cast (by omega), ?_, by ext; rfl⟩
            simp only [mem_filter, mem_univ, true_and, Fin.val_cast]
            exact ⟨hj.1, by simpa only [Fin.cast_cast, Fin.cast_refl] using hj.2⟩
        · rw [if_neg hi, if_neg (mt hci.mpr hi)]
      rw [heq, z157]
      have hw10 : w1 0 = true := by simp [w1, consTrue]
      have htail : z170 w1 = w.1 := by funext i; simp [z170, w1, consTrue]
      rw [hw10, if_pos rfl, htail]
      have hcard : (Finset.univ.filter (fun j : Fin (p' + q') => w1 j.succ = false)).card = p' := by
        change (Finset.univ.filter (fun j : Fin (p' + q') => z170 w1 j = false)).card = p'
        rw [htail]; exact w.2
      rw [hcard]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        simp only [z166, LinearMap.comp_apply]
        erw [map_tmul]
        rw [z27 k (by omega : q + 1 + r = q + (r + 1)) b]
        change gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) _ (z166 k (z147 k A) (z147 k A') (r + 1) 0 q (hochschildDegen k A (0 + r) ⟨r, by omega⟩ (tprod k a) ⊗ₜ[k] tprod k fun j : Fin (q + (r + 1) + 1) => b ⟨j.1, by omega⟩)) = _
        simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        rw [ih (r + 1) 0 q (by omega), map_sum]
        simp only [map_smul]
        let e : Shuf 0 q ≃ Shuf 0 (q + 1) :=
          { toFun := consTrue
            invFun := fun w => ⟨fun i => w.1 ⟨i.1 + 1, by omega⟩, by
              have h0 : w.1 ⟨0, by omega⟩ = true := by
                by_contra hc
                have hf : w.1 ⟨0, by omega⟩ = false := by cases h : w.1 ⟨0, by omega⟩ <;> simp_all
                have hpos : 0 < (Finset.univ.filter (fun i : Fin (0 + (q + 1)) => w.1 i = false)).card :=
                  Finset.card_pos.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
                omega
              have hcard := w.2
              have hsub : (Finset.univ.filter (fun i : Fin (0 + q) => w.1 ⟨i.1 + 1, by omega⟩ = false)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro i _ hi
                have hpos : 0 < (Finset.univ.filter (fun j : Fin (0 + (q + 1)) => w.1 j = false)).card :=
                  Finset.card_pos.mpr ⟨⟨i.1 + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
                omega
              exact hsub⟩
            left_inv := fun w => by ext i; simp [consTrue]
            right_inv := fun w => by
              ext i
              have h0 : w.1 ⟨0, by omega⟩ = true := by
                by_contra hc
                have hf : w.1 ⟨0, by omega⟩ = false := by cases h : w.1 ⟨0, by omega⟩ <;> simp_all
                have hpos : 0 < (Finset.univ.filter (fun i : Fin (0 + (q + 1)) => w.1 i = false)).card :=
                  Finset.card_pos.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
                omega
              rcases Fin.eq_zero_or_eq_succ (i.cast (by omega : 0 + (q + 1) = 0 + q + 1)) with hz | ⟨j, hj⟩
              · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := congrArg Fin.val hz; simpa using this)
                rw [hi0]; dsimp only [consTrue]
                rw [show (⟨0, by omega⟩ : Fin (0 + (q + 1))).cast (by omega : 0 + (q + 1) = 0 + q + 1) = 0 from rfl, Fin.cases_zero, h0]
              · dsimp only [consTrue]; rw [hj, Fin.cases_succ]
                exact congrArg w.1 (Fin.ext (by have := congrArg Fin.val hj; simpa using this.symm)) }
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        refine sum_congr rfl fun w _ => ?_
        dsimp [e]
        rw [hinvT, show 0 + z173 w.1 = z173 w.1 from Nat.zero_add _]
        erw [hconsT_term]
    | succ p =>
      cases q with
      | zero =>
        simp only [z166, LinearMap.comp_apply]
        erw [map_tmul]
        rw [z27 k (by omega : p + 1 + r = p + (r + 1)) a]
        change gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) _ (z166 k (z147 k A) (z147 k A') (r + 1) p 0 (tprod k (fun j : Fin (p + (r + 1) + 1) => a ⟨j.1, by omega⟩) ⊗ₜ[k] hochschildDegen k A' (0 + r) ⟨r, by omega⟩ (tprod k b))) = _
        simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        rw [ih (r + 1) p 0 (by omega), map_sum]
        simp only [map_smul]
        let e : Shuf p 0 ≃ Shuf (p + 1) 0 :=
          { toFun := consFalse
            invFun := fun w => ⟨fun i => w.1 ⟨i.1 + 1, by omega⟩, by
              have hall : ∀ j : Fin (p + 1 + 0), w.1 j = false := by
                have htc := z146 w
                intro j; by_contra hc
                have ht : w.1 j = true := by cases h : w.1 j; exact absurd h hc; rfl
                have hpos : 0 < (Finset.univ.filter (fun i : Fin (p + 1 + 0) => w.1 i = true)).card :=
                  Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
                omega
              have hfilt : (Finset.univ.filter (fun i : Fin (p + 0) => w.1 ⟨i.1 + 1, by omega⟩ = false)) = Finset.univ := by
                ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact hall _
              rw [hfilt, Finset.card_univ, Fintype.card_fin]; omega⟩
            left_inv := fun w => by ext i; simp [consFalse]
            right_inv := fun w => by
              ext i
              have hall : ∀ j : Fin (p + 1 + 0), w.1 j = false := by
                have htc := z146 w
                intro j; by_contra hc
                have ht : w.1 j = true := by cases h : w.1 j; exact absurd h hc; rfl
                have hpos : 0 < (Finset.univ.filter (fun i : Fin (p + 1 + 0) => w.1 i = true)).card :=
                  Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
                omega
              rcases Fin.eq_zero_or_eq_succ (i.cast (by omega : p + 1 + 0 = p + 0 + 1)) with hz | ⟨j, hj⟩
              · dsimp only [consFalse]; rw [hz, Fin.cases_zero, hall]
              · dsimp only [consFalse]; rw [hj, Fin.cases_succ, hall, hall] }
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        refine sum_congr rfl fun w _ => ?_
        dsimp only [e, Equiv.coe_fn_mk]
        rw [hinvF]; congr 1; exact hconsF_term w a b
      | succ q =>
        simp only [z166, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
        erw [map_tmul, map_tmul]
        rw [z27 k (by omega : p + 1 + r = p + (r + 1)) a, z27 k (by omega : q + 1 + r = q + (r + 1)) b]
        change gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) _ (z166 k (z147 k A) (z147 k A') (r + 1) p (q + 1) (tprod k (fun j : Fin (p + (r + 1) + 1) => a ⟨j.1, by omega⟩) ⊗ₜ[k] hochschildDegen k A' (q + 1 + r) ⟨r, by omega⟩ (tprod k b))) + (-1 : k) ^ (p + 1) • gradedCast k (obj := fun n => HochschildChain k A n ⊗[k] HochschildChain k A' n) _ (z166 k (z147 k A) (z147 k A') (r + 1) (p + 1) q (hochschildDegen k A (p + 1 + r) ⟨r, by omega⟩ (tprod k a) ⊗ₜ[k] tprod k (fun j : Fin (q + (r + 1) + 1) => b ⟨j.1, by omega⟩))) = _
        simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        rw [ih (r + 1) p (q + 1) (by omega), ih (r + 1) (p + 1) q (by omega), map_sum, map_sum, Finset.smul_sum]
        simp only [map_smul, smul_smul]
        let eSum : Shuf p (q + 1) ⊕ Shuf (p + 1) q ≃ Shuf (p + 1) (q + 1) :=
          { toFun := Sum.elim consFalse consTrue
            invFun := fun w =>
              if h0 : w.1 ⟨0, by omega⟩ = false then
                Sum.inl ⟨fun i => w.1 ⟨i.1 + 1, by omega⟩, by
                  let emb : Fin (p + (q + 1)) ↪ Fin (p + 1 + (q + 1)) :=
                    ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i1 i2 h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
                  have hfilt : (Finset.univ.filter (fun j : Fin (p + 1 + (q + 1)) => w.1 j = false)) = ({⟨0, by omega⟩} : Finset (Fin (p + 1 + (q + 1)))) ∪ (Finset.univ.filter (fun i : Fin (p + (q + 1)) => w.1 ⟨i.1 + 1, by omega⟩ = false)).map emb := by
                    ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Finset.mem_map]
                    by_cases hj0 : j.1 = 0
                    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
                      exact ⟨fun _ => Or.inl rfl, fun _ => h0⟩
                    · constructor
                      · intro hw; right; exact ⟨⟨j.1 - 1, by omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using hw, Fin.ext (by change j.1 - 1 + 1 = j.1; omega)⟩
                      · rintro (hz | ⟨i, hi, heq⟩)
                        · have := congrArg Fin.val hz; dsimp at this; omega
                        · rw [← heq]; exact hi
                  have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin (p + 1 + (q + 1)))) ((Finset.univ.filter (fun i : Fin (p + (q + 1)) => w.1 ⟨i.1 + 1, by omega⟩ = false)).map emb) := by
                    rw [Finset.disjoint_singleton_left]; intro h; rcases Finset.mem_map.mp h with ⟨j, _, heq⟩
                    have : j.1 + 1 = 0 := congrArg Fin.val heq; omega
                  have hc := congrArg Finset.card hfilt
                  rw [w.2, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_map] at hc
                  dsimp only at hc ⊢; omega⟩
              else
                Sum.inr ⟨fun i => w.1 ⟨i.1 + 1, by omega⟩, by
                  let emb : Fin (p + 1 + q) ↪ Fin (p + 1 + (q + 1)) :=
                    ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i1 i2 h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
                  have hfilt : (Finset.univ.filter (fun j : Fin (p + 1 + (q + 1)) => w.1 j = false)) = (Finset.univ.filter (fun i : Fin (p + 1 + q) => w.1 ⟨i.1 + 1, by omega⟩ = false)).map emb := by
                    ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
                    by_cases hj0 : j.1 = 0
                    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
                      exact ⟨fun h => absurd h h0, fun ⟨i, _, heq⟩ => by
                        have : i.1 + 1 = 0 := congrArg Fin.val heq; omega⟩
                    · constructor
                      · intro hw; exact ⟨⟨j.1 - 1, by omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using hw, Fin.ext (by change j.1 - 1 + 1 = j.1; omega)⟩
                      · rintro ⟨i, hi, heq⟩; rw [← heq]; exact hi
                  have hc := congrArg Finset.card hfilt
                  rw [w.2, Finset.card_map] at hc; exact hc.symm⟩
            left_inv := fun s => by
              rcases s with w | w
              · dsimp only [Sum.elim_inl]
                have h0 : (consFalse w).1 ⟨0, by omega⟩ = false := by simp [consFalse]
                rw [dif_pos h0]; congr 1
              · dsimp only [Sum.elim_inr]
                have h0 : (consTrue w).1 ⟨0, by omega⟩ ≠ false := by simp [consTrue]
                rw [dif_neg h0]; congr 1
            right_inv := fun w => by
              by_cases h0 : w.1 ⟨0, by omega⟩ = false
              · simp only [h0, dite_true, Sum.elim_inl]
                ext i
                rcases Fin.eq_zero_or_eq_succ (i.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1)) with hz | ⟨j, hj⟩
                · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := congrArg Fin.val hz; simpa using this)
                  rw [hi0]; dsimp only [consFalse]
                  rw [show (⟨0, by omega⟩ : Fin _).cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1) = 0 from rfl, Fin.cases_zero, h0]
                · dsimp only [consFalse]; rw [hj, Fin.cases_succ]
                  exact congrArg w.1 (Fin.ext (by have := congrArg Fin.val hj; simpa using this.symm))
              · dsimp only; rw [dif_neg h0]; dsimp only [Sum.elim_inr]
                have ht : w.1 ⟨0, by omega⟩ = true := by cases h : w.1 ⟨0, by omega⟩; exact absurd h h0; rfl
                ext i
                rcases Fin.eq_zero_or_eq_succ (i.cast (by omega : p + 1 + (q + 1) = p + 1 + q + 1)) with hz | ⟨j, hj⟩
                · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := congrArg Fin.val hz; simpa using this)
                  rw [hi0]; dsimp only [consTrue]
                  rw [show (⟨0, by omega⟩ : Fin _).cast (by omega : p + 1 + (q + 1) = p + 1 + q + 1) = 0 from rfl, Fin.cases_zero, ht]
                · dsimp only [consTrue]; rw [hj, Fin.cases_succ]
                  exact congrArg w.1 (Fin.ext (by have := congrArg Fin.val hj; simpa using this.symm)) }
        rw [← Fintype.sum_equiv eSum _ _ (fun _ => rfl), Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine sum_congr rfl fun w _ => ?_
          dsimp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl]
          rw [hinvF]; congr 1; exact hconsF_term w a b
        · refine sum_congr rfl fun w _ => ?_
          dsimp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr]
          rw [hinvT, ← pow_add]; congr 1; exact hconsT_term w a b
lemma z14 {A : Type u} [Ring A] [Algebra k A]
    {n : ℕ} (a : Fin (n + 1) → A) (ha0 : a 0 = 1) :
    connesBoundaryRaw k A n (tprod k a) ∈ degenSubmodule k A (n + 1) := by
  simp only [connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  simp only [connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  refine z74 k _ ⟨(0 + i.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ ?_
  have hmod : ((0 + i.1) % (n + 1) + (n + 1 - i.1)) % (n + 1) = 0 := by
    rw [Nat.mod_add_mod]
    have h1 : 0 + i.1 + (n + 1 - i.1) = n + 1 := by omega
    rw [h1, Nat.mod_self]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel, hmod]
  exact ha0
lemma z47 {A : Type u} [Ring A] [Algebra k A]
    {n : ℕ} {x : HochschildChain k A n} (hx : x ∈ degenSubmodule k A n) :
    connesBoundaryRaw k A n x ∈ degenSubmodule k A (n + 1) := by
  have h0 : normHochschild_B k A n ((degenSubmodule k A n).mkQ x) = 0 := by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  simpa only [normHochschild_B, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h0
lemma z36 (M N : z132 k) (r n : ℕ) : z108 k M N r n ≤ z108 k M N 0 (n + r) := by
  cases r with
  | zero => exact le_rfl
  | succ r' =>
    cases n with
    | zero => exact bot_le
    | succ m =>
      simp only [z108]
      refine iSup_le fun i => ?_
      rintro _ ⟨w, rfl⟩
      have hsub : ∀ (d1 d2 d3 : ℕ) (h12 : d1 = d2) (h13 : d1 + 1 = d3) (h23 : d2 + 1 = d3) (j : Fin (d1 + 1)) (z : M.obj d1 ⊗[k] N.obj d1), (gradedCast k (obj := fun d => M.obj d ⊗[k] N.obj d) h23 ∘ₗ TensorProduct.map (M.s d2 ⟨j.1, by omega⟩) (N.s d2 ⟨j.1, by omega⟩)) (gradedCast k (obj := fun d => M.obj d ⊗[k] N.obj d) h12 z) = (gradedCast k (obj := fun d => M.obj d ⊗[k] N.obj d) h13 ∘ₗ TensorProduct.map (M.s d1 j) (N.s d1 j)) z := by
        rintro d1 _ _ rfl rfl _ j z; rfl
      refine Submodule.mem_iSup_of_mem (⟨i.1 + (r' + 1), by omega⟩ : Fin (m + 1 + r' + 1)) ?_
      exact ⟨gradedCast k (obj := fun d => M.obj d ⊗[k] N.obj d) (by omega : m + (r' + 1) = m + 1 + r') w, hsub (m + (r' + 1)) (m + 1 + r') (m + 1 + r' + 1) (by omega) (by omega) rfl ⟨i.1 + (r' + 1), by omega⟩ w⟩
lemma z16 {A : Type u} [Ring A] [Algebra k A] (r : ℕ) :
    ∀ (n p : ℕ) (hp : p ≤ n) (u : Fin (n + r + 1) → A), ∃ u' : Fin (p + r + 1) → A, z127 k (z147 k A) r n p hp (tprod k u) =
          tprod k u' ∧
        (∀ j : Fin (p + r + 1), 0 < j.1 → u' j = u ⟨j.1, by omega⟩) ∧
        ((∀ j : Fin (n + r + 1), p + r < j.1 → u j = 1) → u' 0 = u 0) := by
  intro n
  induction n with
  | zero =>
    intro p hp u
    have hp0 : p = 0 := by omega
    subst hp0
    exact ⟨u, rfl, fun j _ => rfl, fun _ => rfl⟩
  | succ m ih =>
    intro p hp u
    by_cases heq : p = m + 1
    · subst heq
      refine ⟨u, ?_, fun j _ => rfl, fun _ => rfl⟩
      simp [z127]; rfl
    · simp only [z127, heq, dite_false]
      change ∃ u', z127 k (z147 k A) r m p (by omega) ((z147 k A).d (m + r) ⟨m + 1 + r, by omega⟩ (gradedCast k (obj := (z147 k A).obj) (by omega : m + 1 + r = m + r + 1) (tprod k u))) =
        tprod k u' ∧ _
      rw [z27 k (by omega : m + 1 + r = m + r + 1) u]
      change ∃ u', z127 k (z147 k A) r m p (by omega) (hochschildFace k A (m + r) ⟨m + 1 + r, by omega⟩ (tprod k fun j : Fin (m + r + 2) => u ⟨j.1, by omega⟩)) =
        tprod k u' ∧ _
      simp only [hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      obtain ⟨u', hu'eq, hu'pos, hu'0⟩ := ih p (by omega) _
      refine ⟨u', hu'eq, fun j hj => ?_, fun hall => ?_⟩
      · rw [hu'pos j hj]
        have hnlt : ¬ (m + 1 + r < m + r + 1) := by omega
        have hne0 : ¬ (j.1 = 0) := by omega
        simp [hnlt, hne0]
      · rw [hu'0 (fun j hj => by
          have hnlt : ¬ (m + 1 + r < m + r + 1) := by omega
          have hne0 : ¬ (j.1 = 0) := by omega
          simp only [hnlt, dite_false, hne0, ite_false]
          exact hall ⟨j.1, by omega⟩ hj)]
        have hnlt : ¬ (m + 1 + r < m + r + 1) := by omega
        simp only [hnlt, dite_false, Fin.val_zero, ite_true]
        rw [hall ⟨m + r + 1, by omega⟩ (by dsimp only; omega), one_mul]
        rfl
lemma z12 {A' : Type u} [Ring A'] [Algebra k A'] (r : ℕ) :
    ∀ (p n : ℕ) (hp : p ≤ n) (v : Fin (n + r + 1) → A'), ∃ v' : Fin (n - p + r + 1) → A', z120 k (z147 k A') r n p hp (tprod k v) =
          tprod k v' ∧
        (∀ j : Fin (n - p + r + 1), j.1 < r → v' j = v ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (n - p + r + 1), r < j.1 → v' j = v ⟨j.1 + p, by omega⟩) ∧
        ((∀ j : Fin (n + r + 1), r ≤ j.1 → j.1 ≤ r + p → v j = 1) → v' ⟨r, by omega⟩ = 1) := by
  intro p
  induction p with
  | zero =>
    intro n hp v
    refine ⟨v, by simp [z120]; rfl, fun j _ => rfl, fun j _ => by simp, fun hall => hall ⟨r, by omega⟩ le_rfl (by simp)⟩
  | succ q ih =>
    intro n hp v
    cases n with
    | zero => omega
    | succ m =>
      simp only [z120]
      change ∃ v', gradedCast k (obj := (z147 k A').obj) (by omega : m - q + r = m + 1 - (q + 1) + r) (z120 k (z147 k A') r m q (by omega) ((z147 k A').d (m + r) ⟨r, by omega⟩ (gradedCast k (obj := (z147 k A').obj) (by omega : m + 1 + r = m + r + 1) (tprod k v)))) =
        tprod k v' ∧ _
      rw [z27 k (by omega : m + 1 + r = m + r + 1) v]
      change ∃ v', gradedCast k (obj := HochschildChain k A') (by omega : m - q + r = m + 1 - (q + 1) + r) (z120 k (z147 k A') r m q (by omega) (hochschildFace k A' (m + r) ⟨r, by omega⟩ (tprod k fun j : Fin (m + r + 2) => v ⟨j.1, by omega⟩))) =
        tprod k v' ∧ _
      simp only [hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      obtain ⟨v1, hv1eq, hv1lt, hv1gt, hv1r⟩ := ih m (by omega) _
      rw [hv1eq]
      have hcast2 : gradedCast k (obj := HochschildChain k A') (by omega : m - q + r = m + 1 - (q + 1) + r) (tprod k v1) =
          tprod k (fun j : Fin (m + 1 - (q + 1) + r + 1) => v1 ⟨j.1, by omega⟩) :=
        z43 k (by omega) v1
      refine ⟨fun j => v1 ⟨j.1, by omega⟩, hcast2, fun j hj => ?_, fun j hj => ?_, fun hall => ?_⟩
      · dsimp only; rw [hv1lt ⟨j.1, by omega⟩ hj]
        simp [show r < m + r + 1 by omega, hj]
      · dsimp only; rw [hv1gt ⟨j.1, by omega⟩ hj]
        have h1 : ¬ (j.1 + q < r) := by omega
        have h2 : ¬ (j.1 + q = r) := by omega
        simp only [show r < m + r + 1 by omega, dite_true, h1, h2, ite_false]
        congr 1
      · refine hv1r fun j hj1 hj2 => ?_
        simp only [show r < m + r + 1 by omega, dite_true]
        by_cases hjr : j.1 = r
        · simp only [hjr, lt_irrefl, ite_false, ite_true]
          rw [hall ⟨r, by omega⟩ le_rfl (by dsimp only; omega), hall ⟨r + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), one_mul]
        · have h1 : ¬ (j.1 < r) := by omega
          simp only [h1, hjr, ite_false]
          exact hall ⟨j.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
private lemma z5
    {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (m r : ℕ) (u : Fin (m + 1 + r + 1) → A) (v : Fin (m + 1 + r + 1) → A')
    (k0 : Fin (m + 1 + r + 1)) (hk0 : ∀ j : Fin (m + 1 + r + 1), j ≠ k0 → u j = 1 ∨ v j = 1)
    (p : Fin (m + 1))
    (ub : Fin (p.1 + (r + 1) + 1) → A)
    (hub_pos : ∀ j : Fin (p.1 + (r + 1) + 1), 0 < j.1 → ub j = u ⟨j.1, by omega⟩)
    (vf : Fin (m - p.1 + (r + 1) + 1) → A')
    (hvf_r : (∀ j : Fin (m + (r + 1) + 1), r + 1 ≤ j.1 → j.1 ≤ r + 1 + p.1 → v ⟨j.1, by omega⟩ = 1) → vf ⟨r + 1, by omega⟩ = 1)
    (j0 : Fin (m + (r + 1) + 1)) (hj0_gt : p.1 + (r + 1) < j0.1)
    (hjk : (⟨j0.1, by omega⟩ : Fin (m + 1 + r + 1)) = k0) :
    z166 k (z147 k A) (z147 k A') (r + 1) (p.1 + 1) (m - p.1) ((gradedCast k (obj := (z147 k A).obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub))) ⊗ₜ[k] tprod k vf) ∈ z108 k (z147 k A) (z147 k A') 0 (p.1 + 1 + (m - p.1) + (r + 1)) := by
  by_cases hu_one : ∃ j : Fin (m + 1 + r + 1), r + 1 ≤ j.1 ∧ j.1 ≤ r + 1 + p.1 ∧ u j = 1
  · obtain ⟨j1, hj1_ge, hj1_le, huj1⟩ := hu_one
    have hubj1 : ub ⟨j1.1, by omega⟩ = 1 := by
      rw [hub_pos ⟨j1.1, by omega⟩ (by dsimp; omega)]; exact huj1
    let idx : Fin (p.1 + 1) := ⟨j1.1 - (r + 1), by omega⟩
    have hu_s : gradedCast k (obj := HochschildChain k A) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub)) = gradedCast k (obj := HochschildChain k A) (by omega : p.1 + 1 - 1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + 1 - 1 + (r + 1)) ⟨idx.1 + (r + 1), by have := idx.2; omega⟩ (tprod k fun t : Fin (p.1 + 1 - 1 + (r + 1) + 1) =>
              if t.1 ≤ r then ub ⟨t.1, by omega⟩
              else if t.1 = r + 1 then 1
              else if t.1 ≤ idx.1 + (r + 1) then ub ⟨t.1 - 1, by omega⟩
              else ub ⟨t.1, by omega⟩)) := by
      have h1 : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1) := by omega
      have h2 : p.1 + 1 - 1 + (r + 1) = p.1 + (r + 1) := by omega
      have hdeg : ∀ (n' : ℕ) (hn : n' = p.1 + (r + 1)) (i' : Fin (n' + 1)) (hi' : i'.1 = j1.1), hochschildDegen k A (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub) = gradedCast k (obj := HochschildChain k A) (by omega : n' + 1 = p.1 + (r + 1) + 1) (hochschildDegen k A n' i' (tprod k fun t : Fin (n' + 1) =>
                if t.1 ≤ r then ub ⟨t.1, by omega⟩
                else if t.1 = r + 1 then 1
                else if t.1 ≤ i'.1 then ub ⟨t.1 - 1, by omega⟩
                else ub ⟨t.1, by omega⟩)) := by
        intro n' hn i' hi'; subst hn
        simp only [gradedCast, LinearMap.id_apply, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        congr 1; funext t
        by_cases ht1 : t.1 ≤ r
        · simp [ht1, show t.1 ≤ i'.1 by omega]
        · by_cases ht2 : t.1 = r + 1
          · rw [dif_neg ht1, if_pos ht2, dif_pos (by omega : t.1 ≤ i'.1), if_neg ht1, if_pos ht2]
          · by_cases ht3 : t.1 ≤ i'.1
            · simp [ht1, ht2, ht3]
            · by_cases ht4 : t.1 = i'.1 + 1
              · rw [dif_neg ht1, if_neg ht2, dif_neg ht3, if_pos ht4]
                have hfin : (⟨t.1 - 1, by omega⟩ : Fin (p.1 + (r + 1) + 1)) = ⟨j1.1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin, hubj1]
              · rw [dif_neg ht1, if_neg ht2, dif_neg ht3, if_neg ht4, if_neg (by omega : ¬ (t.1 - 1 ≤ r)), if_neg (by omega : ¬ (t.1 - 1 = r + 1)), if_neg (by omega : ¬ (t.1 - 1 ≤ i'.1))]
      have hres := congrArg (gradedCast k (obj := HochschildChain k A) h1) (hdeg (p.1 + 1 - 1 + (r + 1)) h2 ⟨idx.1 + (r + 1), by have := idx.2; omega⟩ (by dsimp [idx]; omega))
      rw [← LinearMap.comp_apply, z118] at hres
      exact hres
    refine z36 k (z147 k A) (z147 k A') (r + 1) (p.1 + 1 + (m - p.1)) ?_
    erw [hu_s]
    exact z57 k (z147 k A) (z147 k A') (p.1 + 1 + (m - p.1)) (r + 1) (p.1 + 1) (m - p.1) rfl idx _ _
  · push Not at hu_one
    have hvf_r1 : vf ⟨r + 1, by omega⟩ = 1 := by
      refine hvf_r fun j hj1 hj2 => ?_
      have hjne : (⟨j.1, by omega⟩ : Fin (m + 1 + r + 1)) ≠ k0 := by
        rw [← hjk]; intro hc; have := congrArg Fin.val hc; dsimp at this; omega
      exact (hk0 ⟨j.1, by omega⟩ hjne).resolve_left (hu_one ⟨j.1, by omega⟩ hj1 (by omega))
    have hvf_sr : tprod k vf = (z147 k A').s (m - p.1 + r) ⟨r, by omega⟩ (tprod k fun t : Fin (m - p.1 + r + 1) =>
            if t.1 ≤ r then vf ⟨t.1, by omega⟩ else vf ⟨t.1 + 1, by omega⟩) := by
      simp only [z147, hochschildDegen, mkTprodLinear]
      erw [PiTensorProduct.lift.tprod]
      dsimp only [MultilinearMap.coe_mk]
      congr 1; funext t
      by_cases h1 : t.1 ≤ r
      · simp [h1]
      · by_cases h2 : t.1 = r + 1
        · rw [dif_neg h1, if_pos h2]
          have hfin : (⟨r + 1, by omega⟩ : Fin (m - p.1 + (r + 1) + 1)) = t := Fin.ext h2.symm
          rw [← hfin, hvf_r1]
        · rw [dif_neg h1, if_neg h2, if_neg (by omega : ¬ (t.1 - 1 ≤ r))]
          congr 1; ext; dsimp; omega
    have hub_sr : gradedCast k (obj := HochschildChain k A) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub)) = (z147 k A).s (p.1 + 1 + r) ⟨r, by omega⟩ (gradedCast k (obj := HochschildChain k A) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (tprod k ub)) := by
      exact (z155 k (z147 k A) (by omega : p.1 + (r + 1) = p.1 + 1 + r) ⟨r, by omega⟩ ⟨r, by omega⟩ rfl _).symm
    erw [hub_sr, hvf_sr]
    have hcomm := (z105 k (z147 k A) (z147 k A') (p.1 + 1 + (m - p.1)) r r (p.1 + 1) (m - p.1) rfl le_rfl (gradedCast k (obj := HochschildChain k A) (by omega : p.1 + (r + 1) = p.1 + 1 + r) (tprod k ub) ⊗ₜ[k] tprod k fun t : Fin (m - p.1 + r + 1) =>
         if t.1 ≤ r then vf ⟨t.1, by omega⟩ else vf ⟨t.1 + 1, by omega⟩)).symm
    erw [map_tmul] at hcomm
    erw [hcomm]
    refine Submodule.mem_iSup_of_mem ⟨r, Nat.lt_succ_of_le (Nat.le_add_left r _)⟩ ?_
    exact LinearMap.mem_range_self _ _
private lemma z11
    {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (m r : ℕ) (p : Fin (m + 1))
    (ub : Fin (p.1 + (r + 1) + 1) → A) (vf : Fin (m - p.1 + (r + 1) + 1) → A')
    (hub0 : ub 0 = 1) (hvf0 : vf 0 = 1) :
    connesBoundaryRaw k (A ⊗[k] A') (m + 1 + 1 + r) (z141 k A A' (m + 1 + 1 + r) (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + 1 + 1 + r) (z166 k (z147 k A) (z147 k A') (r + 1) (p.1 + 1) (m - p.1) ((gradedCast k (obj := (z147 k A).obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub))) ⊗ₜ[k] tprod k vf)))) ∈ degenSubmodule k (A ⊗[k] A') (m + 1 + 1 + r + 1) := by
  have hs_ub : (z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub) =
      tprod k (fun j : Fin (p.1 + (r + 1) + 2) =>
        if hj : j.1 ≤ r then ub ⟨j.1, by omega⟩ else if j.1 = r + 1 then 1 else ub ⟨j.1 - 1, by omega⟩) := by
    simp only [z147, hochschildDegen, mkTprodLinear]
    erw [PiTensorProduct.lift.tprod]; rfl
  erw [hs_ub, z27 k (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1))]
  erw [z48 k (p.1 + 1 + (m - p.1)) (r + 1) (p.1 + 1) (m - p.1) rfl]
  erw [map_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  erw [map_smul, map_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  erw [z20 k (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + 1 + 1 + r)]
  rw [z141, z112]
  refine z14 k _ ?_
  simp only [z172, z167, Fin.val_zero, Nat.zero_le]
  exact congrArg₂ (· ⊗ₜ[k] ·) hub0 hvf0
private lemma z9 {A A' : Type u} [Ring A] [Algebra k A]
    [Ring A'] [Algebra k A'] (m r : ℕ) (p : Fin (m + 1))
    (z : HochschildChain k A (p.1 + 1 + (m - p.1) + (r + 1)) ⊗[k] HochschildChain k A' (p.1 + 1 + (m - p.1) + (r + 1)))
    (hz : z ∈ z108 k (z147 k A) (z147 k A') 0 (p.1 + 1 + (m - p.1) + (r + 1))) :
    connesBoundaryRaw k (A ⊗[k] A') (m + 1 + 1 + r) (z141 k A A' (m + 1 + 1 + r) (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + 1 + (m - p.1) + (r + 1) = m + 1 + 1 + r) z)) ∈ degenSubmodule k (A ⊗[k] A') (m + 1 + 1 + r + 1) := by
  refine z47 k (z64 k (m + 1 + 1 + r) ?_)
  have hcast_mem : ∀ {d1 d2 : ℕ} (hd : d1 = d2) (w : HochschildChain k A d1 ⊗[k] HochschildChain k A' d1), w ∈ z108 k (z147 k A) (z147 k A') 0 d1 → gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) hd w ∈ z108 k (z147 k A) (z147 k A') 0 d2 := by
    rintro d1 _ rfl w hw; exact hw
  exact hcast_mem (by omega) z hz
private lemma z6 {A A' : Type u} [Ring A] [Algebra k A]
    [Ring A'] [Algebra k A'] (m r : ℕ)
    (v : Fin (m + 1 + r + 1) → A') (p : Fin (m + 1))
    (ub : Fin (p.1 + (r + 1) + 1) → A)
    (vf : Fin (m - p.1 + (r + 1) + 1) → A')
    (hvf_gt : ∀ j : Fin (m - p.1 + (r + 1) + 1), r + 1 < j.1 → vf j = v ⟨j.1 + p.1, by omega⟩)
    (j0 : Fin (m + (r + 1) + 1)) (hj0_gt : p.1 + (r + 1) < j0.1)
    (hvj0 : v ⟨j0.1, by omega⟩ = 1) :
    z166 k (z147 k A) (z147 k A') (r + 1) (p.1 + 1) (m - p.1) ((gradedCast k (obj := (z147 k A).obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub))) ⊗ₜ[k] tprod k vf) ∈ z108 k (z147 k A) (z147 k A') 0 (p.1 + 1 + (m - p.1) + (r + 1)) := by
  have hv1 : vf ⟨j0.1 - p.1, by omega⟩ = 1 := by
    rw [hvf_gt ⟨j0.1 - p.1, by omega⟩ (by dsimp; omega)]
    have hfin : (⟨j0.1 - p.1 + p.1, by omega⟩ : Fin (m + 1 + r + 1)) = ⟨j0.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]; exact hvj0
  let idx : Fin (m - p.1) := ⟨j0.1 - p.1 - (r + 2), by omega⟩
  have hv_s : tprod k vf = gradedCast k (obj := HochschildChain k A') (by have := idx.pos; omega : m - p.1 - 1 + (r + 1) + 1 = m - p.1 + (r + 1)) ((z147 k A').s (m - p.1 - 1 + (r + 1)) ⟨idx.1 + (r + 1), by have := idx.2; omega⟩ (tprod k fun t : Fin (m - p.1 - 1 + (r + 1) + 1) =>
            if t.1 ≤ idx.1 + (r + 1) then vf ⟨t.1, by omega⟩ else vf ⟨t.1 + 1, by omega⟩)) := by
    have h : m - p.1 - 1 + (r + 1) + 1 = m - p.1 + (r + 1) := by have := idx.pos; omega
    have hdeg : ∀ (n' d : ℕ) (hn : n' + 1 = d) (vf' : Fin (d + 1) → A') (i' : Fin (n' + 1)) (hvf1 : vf' ⟨i'.1 + 1, by omega⟩ = 1), gradedCast k (obj := HochschildChain k A') hn (hochschildDegen k A' n' i' (tprod k fun t : Fin (n' + 1) =>
            if t.1 ≤ i'.1 then vf' ⟨t.1, by omega⟩ else vf' ⟨t.1 + 1, by omega⟩)) =
          tprod k vf' := by
      rintro n' _ rfl vf' i' hvf1
      simp only [gradedCast, LinearMap.id_apply, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      congr 1; funext t
      by_cases h1 : t.1 ≤ i'.1
      · simp [h1]
      · by_cases h2 : t.1 = i'.1 + 1
        · rw [dif_neg h1, if_pos h2]
          have hfin : (⟨i'.1 + 1, by omega⟩ : Fin (n' + 2)) = t := Fin.ext h2.symm
          rw [← hfin, hvf1]
        · rw [dif_neg h1, if_neg h2, if_neg (by omega : ¬ (t.1 - 1 ≤ i'.1))]
          congr 1; ext; dsimp; omega
    have hvf1 : vf ⟨idx.1 + (r + 1) + 1, by have := idx.2; omega⟩ = 1 := by
      convert hv1 using 2; ext; dsimp [idx]; omega
    exact (hdeg (m - p.1 - 1 + (r + 1)) (m - p.1 + (r + 1)) h vf ⟨idx.1 + (r + 1), by have := idx.2; omega⟩ hvf1).symm
  refine z36 k (z147 k A) (z147 k A') (r + 1) (p.1 + 1 + (m - p.1)) ?_
  rw [hv_s]
  exact z46 k (z147 k A) (z147 k A') (p.1 + 1 + (m - p.1)) (r + 1) (p.1 + 1) (m - p.1) rfl idx _ _
lemma z8 {A A' : Type u} [Ring A] [Algebra k A]
    [Ring A'] [Algebra k A'] :
    ∀ (n r : ℕ) (u : Fin (n + r + 1) → A) (v : Fin (n + r + 1) → A'), u 0 = 1 → v 0 = 1 → (∃ k0 : Fin (n + r + 1), ∀ j : Fin (n + r + 1), j ≠ k0 → u j = 1 ∨ v j = 1) →
      connesBoundaryRaw k (A ⊗[k] A') (n + 1 + r) (z141 k A A' (n + 1 + r) (z164 k (z147 k A) (z147 k A') r n (tprod k u ⊗ₜ[k] tprod k v))) ∈ degenSubmodule k (A ⊗[k] A') (n + 1 + r + 1) := by
  intro n
  induction n with
  | zero =>
    intro r u v _ _ _
    change connesBoundaryRaw k (A ⊗[k] A') (0 + 1 + r) (z141 k A A' (0 + 1 + r) 0) ∈ _
    simp only [map_zero]; exact Submodule.zero_mem _
  | succ m ih =>
    intro r u v hu0 hv0 ⟨k0, hk0⟩
    simp only [z164, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    erw [map_sub, map_sub, map_neg, map_neg, map_sum, map_sum]
    refine Submodule.sub_mem (degenSubmodule k (A ⊗[k] A') (m + 1 + 1 + r + 1)) (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ => ?_)
    ·
      have hcast1 : gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : m + 1 + r = m + (r + 1)) (tprod k u ⊗ₜ[k] tprod k v) =
          tprod k (fun j : Fin (m + (r + 1) + 1) => u ⟨j.1, by omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (m + (r + 1) + 1) => v ⟨j.1, by omega⟩) :=
        z20 k (by omega) u v
      erw [hcast1]
      have hih := ih (r + 1) (fun j => u ⟨j.1, by omega⟩) (fun j => v ⟨j.1, by omega⟩)
        hu0 hv0 ⟨⟨k0.1, by omega⟩, fun j hj => hk0 ⟨j.1, by omega⟩ (fun hc => hj (Fin.ext (by simpa using congrArg Fin.val hc)))⟩
      have hcomm : ∀ {d1 d2 : ℕ} (hd : d1 = d2) (z : HochschildChain k A d1 ⊗[k] HochschildChain k A' d1), connesBoundaryRaw k (A ⊗[k] A') d1 (z141 k A A' d1 z) ∈ degenSubmodule k (A ⊗[k] A') (d1 + 1) →
          connesBoundaryRaw k (A ⊗[k] A') d2 (z141 k A A' d2 (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) hd z)) ∈ degenSubmodule k (A ⊗[k] A') (d2 + 1) := by
        rintro d1 d2 rfl z hz; exact hz
      exact hcomm (by omega : m + 1 + (r + 1) = m + 1 + 1 + r) _ hih
    ·
      have hcast1 : gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : m + 1 + r = m + (r + 1)) (tprod k u ⊗ₜ[k] tprod k v) =
          tprod k (fun j : Fin (m + (r + 1) + 1) => u ⟨j.1, by omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (m + (r + 1) + 1) => v ⟨j.1, by omega⟩) :=
        z20 k (by omega) u v
      erw [hcast1]
      obtain ⟨ub, hub_eq, hub_pos, hub_0⟩ :=
        z16 k (r + 1) m p.1 (by omega) (fun j => u ⟨j.1, by omega⟩)
      obtain ⟨vf, hvf_eq, hvf_lt, hvf_gt, hvf_r⟩ :=
        z12 k (r + 1) p.1 m (by omega) (fun j => v ⟨j.1, by omega⟩)
      have hmap1 : z148 k (z147 k A) (z147 k A') (r + 1) m p (tprod k (fun j : Fin (m + (r + 1) + 1) => u ⟨j.1, by omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (m + (r + 1) + 1) => v ⟨j.1, by omega⟩)) =
          tprod k ub ⊗ₜ[k] tprod k vf := by
        simp only [z148]
        trans (z127 k (z147 k A) (r + 1) m p.1 (by omega) (tprod k fun j : Fin (m + (r + 1) + 1) => u ⟨j.1, by omega⟩)) ⊗ₜ[k] (z120 k (z147 k A') (r + 1) m p.1 (by omega) (tprod k fun j : Fin (m + (r + 1) + 1) => v ⟨j.1, by omega⟩))
        · exact map_tmul _ _ _ _
        · rw [hub_eq, hvf_eq]; rfl
      have hmap2 : TensorProduct.map (gradedCast k (obj := (z147 k A).obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ∘ₗ (z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩) (LinearMap.id : (z147 k A').obj (m - p.1 + (r + 1)) →ₗ[k] _) (tprod k ub ⊗ₜ[k] tprod k vf) = (gradedCast k (obj := (z147 k A).obj) (by omega : p.1 + (r + 1) + 1 = p.1 + 1 + (r + 1)) ((z147 k A).s (p.1 + (r + 1)) ⟨r, by omega⟩ (tprod k ub))) ⊗ₜ[k] tprod k vf :=
        map_tmul _ _ _ _
      erw [hmap1, hmap2]
      by_cases htail : ∀ j : Fin (m + (r + 1) + 1), p.1 + (r + 1) < j.1 → u ⟨j.1, by omega⟩ = 1
      · have hub0 : ub 0 = 1 := by rw [hub_0 htail]; exact hu0
        have hvf0 : vf 0 = 1 := by rw [hvf_lt 0 (Nat.succ_pos r)]; exact hv0
        exact z11 k m r p ub vf hub0 hvf0
      · push Not at htail
        obtain ⟨j0, hj0_gt, hj0_ne⟩ := htail
        by_cases hjk : (⟨j0.1, by omega⟩ : Fin (m + 1 + r + 1)) ≠ k0
        · have hvj0 : v ⟨j0.1, by omega⟩ = 1 := (hk0 ⟨j0.1, by omega⟩ hjk).resolve_left hj0_ne
          exact z9 k m r p _ (z6 k m r v p ub vf hvf_gt j0 hj0_gt hvj0)
        · push Not at hjk
          exact z9 k m r p _ (z5 k m r u v k0 hk0 p ub hub_pos vf hvf_r j0 hj0_gt hjk)
lemma z0
    {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (n : ℕ) (p : Fin (n + 1))
    (a : Fin (p.1 + 1) → A) (b : Fin (n - p.1 + 1) → A') :
    connesBoundaryRaw k (A ⊗[k] A') (n + 2) (z141 k A A' (n + 2) (z164 k (z147 k A) (z147 k A') 0 (n + 1) (hochschildSplit k A A' (n + 1) (connesBoundaryRaw k (A ⊗[k] A') n (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (tprod k a ⊗ₜ[k] tprod k b)))))))) ∈ degenSubmodule k (A ⊗[k] A') (n + 3) := by
  let G : HochschildChain k (A ⊗[k] A') (n + 1) →ₗ[k] HochschildChain k (A ⊗[k] A') (n + 3) :=
    (connesBoundaryRaw k (A ⊗[k] A') (n + 2)).comp ((z141 k A A' (n + 2)).comp ((z164 k (z147 k A) (z147 k A') 0 (n + 1)).comp (hochschildSplit k A A' (n + 1))))
  let F : HochschildChain k A (p.1 + (n - p.1) + 0) ⊗[k] HochschildChain k A' (p.1 + (n - p.1) + 0) →ₗ[k] HochschildChain k (A ⊗[k] A') (n + 3) :=
    G.comp ((connesBoundaryRaw k (A ⊗[k] A') n).comp ((z141 k A A' n).comp (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n))))
  change F (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (tprod k a ⊗ₜ[k] tprod k b)) ∈ _
  rw [z48 k (p.1 + (n - p.1)) 0 p.1 (n - p.1) rfl a b, map_sum]
  refine Submodule.sum_mem (degenSubmodule k (A ⊗[k] A') (n + 3)) fun w _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  change G (connesBoundaryRaw k (A ⊗[k] A') n (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (tprod k (z172 (r := 0) w a) ⊗ₜ[k] tprod k (z167 (r := 0) w b))))) ∈ _
  rw [z20 k (by omega) (z172 (r := 0) w a) (z167 (r := 0) w b), z141, z112]
  rw [connesBoundaryRaw, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  simp only [connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  have hsplit_eq :
      hochschildSplit k A A' (n + 1) (tprod k fun j : Fin (n + 2) =>
          if j.1 = 0 then (1 : A ⊗[k] A')
          else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ ⊗ₜ[k] z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
      tprod k (fun j : Fin (n + 2) =>
          if j.1 = 0 then (1 : A)
          else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (n + 2) =>
          if j.1 = 0 then (1 : A')
          else z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) := by
    have hmerge : (tprod k fun j : Fin (n + 2) =>
          if j.1 = 0 then (1 : A ⊗[k] A')
          else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ ⊗ₜ[k] z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
        z141 k A A' (n + 1) (tprod k (fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A)
              else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                    have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A')
              else z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                    have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩)) := by
      rw [z141, z112]
      congr 1; funext j; split_ifs <;> rfl
    rw [hmerge]
    simpa [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun (z58 k (A := A) (A' := A') (n + 1)) _
  change connesBoundaryRaw k (A ⊗[k] A') (n + 2) (z141 k A A' (n + 2) (z164 k (z147 k A) (z147 k A') 0 (n + 1) (hochschildSplit k A A' (n + 1) _))) ∈ _
  erw [hsplit_eq]
  refine z8 k (n + 1) 0 _ _ (by simp) (by simp) ⟨⟨i.1 + 1, by omega⟩, fun j hj => ?_⟩
  by_cases hj0 : j.1 = 0
  · left; simp [hj0]
  · simp only [hj0, ite_false]
    have hmod_ne : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) ≠ 0 := by
      intro h0
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      rcases q with _ | _ | q'
      · simp at hq; omega
      · simp at hq; exact hj (Fin.ext (by dsimp; omega))
      · have hge : (n + 1) * 2 ≤ (n + 1) * (q' + 2) := Nat.mul_le_mul_left (n + 1) (by omega)
        rw [← hq] at hge; omega
    simp only [z172, z167, show ¬ ((j.1 - 1 + (n + 1 - i.1)) % (n + 1) ≤ 0) by omega, dite_false]
    by_cases hw : w.1 ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1) - (0 + 1), by
      have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false
    · right; rw [dif_neg (by rw [hw]; decide)]
    · left; rw [dif_neg hw]
lemma z63 {A : Type u} [Ring A] [Algebra k A] (n r : ℕ) (hr : r ≤ n) (a : Fin (n + 1) → A) (j : Fin r) (hj : a ⟨j.1 + 1, by omega⟩ = 1) :
    backFace k A n r hr (tprod k a) ∈ degenSubmodule k A r := by
  induction n with
  | zero => exact Fin.elim0 (j.cast (by omega))
  | succ m ih =>
    simp only [backFace]
    by_cases heq : r = m + 1
    · subst heq
      simp only [dite_true, gradedCast, LinearMap.id_apply]
      exact z74 k a j hj
    · simp only [heq, dite_false, LinearMap.comp_apply, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      refine ih (by omega) _ ?_
      have hlt : ¬ (m + 1 < m + 1) := lt_irrefl _
      simp only [hlt, dite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      exact hj
lemma z60 {A' : Type u} [Ring A'] [Algebra k A'] (n r : ℕ) (hr : r ≤ n) (b : Fin (n + 1) → A') (j : Fin (n - r)) (hj : b ⟨r + j.1 + 1, by omega⟩ = 1) :
    frontFace k A' n r hr (tprod k b) ∈ degenSubmodule k A' (n - r) := by
  induction r generalizing n with
  | zero =>
    simp only [frontFace, LinearMap.id_apply, Nat.sub_zero]
    cases n with
    | zero => exact Fin.elim0 j
    | succ m => exact z74 k b j (by simpa using hj)
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [frontFace, LinearMap.comp_apply]
      have hgcast : ∀ {d1 d2 : ℕ} (h : d1 = d2) (x : HochschildChain k A' d1), x ∈ degenSubmodule k A' d1 → gradedCast k (obj := HochschildChain k A') h x ∈ degenSubmodule k A' d2 := by
        rintro d1 d2 rfl x hx; exact hx
      refine hgcast (by omega) _ ?_
      simp only [hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      refine ih m (by omega) _ ⟨j.1, by omega⟩ ?_
      have hlt : (0 : ℕ) < m + 1 := Nat.succ_pos m
      have h1 : ¬ (q + j.1 + 1 < 0) := Nat.not_lt_zero _
      have h2 : ¬ (q + j.1 + 1 = 0) := Nat.succ_ne_zero _
      simp only [hlt, dite_true, h1, h2, ite_false]
      have hfin : (⟨q + j.1 + 1 + 1, by omega⟩ : Fin (m + 2)) = ⟨q + 1 + j.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]; exact hj
lemma z32 {A : Type u} [Ring A] [Algebra k A] (n r : ℕ) (hr : r ≤ n) (a : Fin (n + 1) → A) (htail : ∀ j : Fin (n + 1), r < j.1 → a j = 1) :
    backFace k A n r hr (tprod k a) =
      tprod k (fun j : Fin (r + 1) => a ⟨j.1, by omega⟩) := by
  induction n with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ m ih =>
    simp only [backFace]
    by_cases heq : r = m + 1
    · subst heq; simp [gradedCast]
    · simp only [heq, dite_false, LinearMap.comp_apply, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      rw [ih (by omega) _ (fun j hj => by
        have hnlt : ¬ (m + 1 < m + 1) := lt_irrefl _
        have hne0 : ¬ (j.1 = 0) := by omega
        simp only [hnlt, dite_false, hne0, ite_false]
        exact htail ⟨j.1, by omega⟩ hj)]
      congr 1; funext j
      have hnlt : ¬ (m + 1 < m + 1) := lt_irrefl _
      simp only [hnlt, dite_false]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ite_true]
        rw [htail ⟨m + 1, by omega⟩ (by dsimp; omega), one_mul]
      · simp [hj0]
lemma z23 {A : Type u} [Ring A] [Algebra k A] (n r : ℕ) (hr : r ≤ n) (a : Fin (n + 1) → A) (j0 : Fin (n + 1)) (hj0_gt : r < j0.1) (ha0 : a 0 = 1) (htail : ∀ j : Fin (n + 1), r < j.1 → j ≠ j0 → a j = 1) :
    backFace k A n r hr (tprod k a) =
      tprod k (fun j : Fin (r + 1) => if j.1 = 0 then a j0 else a ⟨j.1, by omega⟩) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [backFace]
    by_cases heq : r = m + 1
    · omega
    · simp only [heq, dite_false, LinearMap.comp_apply, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      have hnlt : ¬ (m + 1 < m + 1) := lt_irrefl _
      by_cases hj0_last : j0.1 = m + 1
      · rw [z32 k m r (by omega) _ (fun j hj => by
          have hne0 : ¬ (j.1 = 0) := by omega
          simp only [hnlt, dite_false, hne0, ite_false]
          exact htail ⟨j.1, by omega⟩ hj (fun hc => by have := congrArg Fin.val hc; dsimp at this; omega))]
        congr 1; funext j
        simp only [hnlt, dite_false]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true]
          change a ⟨m + 1, by omega⟩ * a 0 = a j0
          rw [ha0, mul_one]
          exact congrArg a (Fin.ext hj0_last.symm)
        · simp [hj0]
      · rw [ih (by omega) _ ⟨j0.1, by omega⟩ hj0_gt (by
              simp only [hnlt, dite_false, Fin.val_zero, ite_true]
              change a ⟨m + 1, by omega⟩ * a 0 = 1
              rw [ha0, mul_one]
              exact htail ⟨m + 1, by omega⟩ (by dsimp; omega) (fun hc => hj0_last (congrArg Fin.val hc).symm)) (fun j hj hjne => by
            have hne0 : ¬ (j.1 = 0) := by omega
            simp only [hnlt, dite_false, hne0, ite_false]
            exact htail ⟨j.1, by omega⟩ hj (fun hc => hjne (Fin.ext (by simpa using congrArg Fin.val hc))))]
        congr 1; funext j
        simp only [hnlt, dite_false]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true, show ¬ (j0.1 = 0) by omega, ite_false]
        · simp [hj0]
lemma z21 {A' : Type u} [Ring A'] [Algebra k A'] (n r : ℕ) (hr : r ≤ n) (b : Fin (n + 1) → A') (hpref : ∀ j : Fin (n + 1), j.1 ≤ r → b j = 1) :
    frontFace k A' n r hr (tprod k b) =
      tprod k (fun j : Fin (n - r + 1) => if j.1 = 0 then 1 else b ⟨j.1 + r, by omega⟩) := by
  induction r generalizing n with
  | zero =>
    simp only [frontFace, LinearMap.id_apply]
    congr 1; funext j
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ite_true]
      have h0 : j = 0 := Fin.ext hj0; subst h0; exact hpref 0 le_rfl
    · simp only [hj0, ite_false]; exact congrArg b (Fin.ext (by dsimp))
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [frontFace, LinearMap.comp_apply, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      rw [ih m (by omega) _ (fun j hj => by
        have hlt : (0 : ℕ) < m + 1 := Nat.succ_pos m
        simp only [hlt, dite_true, Nat.not_lt_zero, ite_false]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true]
          rw [hpref ⟨0, by omega⟩ (by dsimp only; omega), hpref ⟨1, by omega⟩ (by dsimp only; omega), one_mul]
        · simp only [hj0, ite_false]
          exact hpref ⟨j.1 + 1, by omega⟩ (by dsimp; omega))]
      have hcast : ∀ {d1 d2 : ℕ} (h : d1 = d2) (f : Fin (d1 + 1) → A'), gradedCast k (obj := HochschildChain k A') h (tprod k f) =
            tprod k (fun j : Fin (d2 + 1) => f ⟨j.1, by omega⟩) := by
        rintro d1 d2 rfl f; rfl
      rw [hcast]
      congr 1; funext j
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · simp only [hj0, ite_false, show (0 : ℕ) < m + 1 by omega, dite_true, Nat.not_lt_zero, show ¬ (j.1 + q = 0) by omega, ite_false]
        exact congrArg b (Fin.ext (by dsimp; omega))
lemma z10 {A' : Type u} [Ring A'] [Algebra k A'] (n r : ℕ) (hr : r ≤ n) (b : Fin (n + 1) → A') (j0 : Fin (n + 1)) (hj0_le : j0.1 ≤ r) (hpref : ∀ j : Fin (n + 1), j.1 ≤ r → j ≠ j0 → b j = 1) :
    frontFace k A' n r hr (tprod k b) =
      tprod k (fun j : Fin (n - r + 1) => if j.1 = 0 then b j0 else b ⟨j.1 + r, by omega⟩) := by
  induction r generalizing n j0 with
  | zero =>
    simp only [frontFace, LinearMap.id_apply]
    congr 1; funext j
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ite_true]
      exact congrArg b (Fin.ext (by omega))
    · simp only [hj0, ite_false]; exact congrArg b (Fin.ext (by dsimp))
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [frontFace, LinearMap.comp_apply, hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      have hlt : (0 : ℕ) < m + 1 := Nat.succ_pos m
      have hcast : ∀ {d1 d2 : ℕ} (h : d1 = d2) (f : Fin (d1 + 1) → A'), gradedCast k (obj := HochschildChain k A') h (tprod k f) =
            tprod k (fun j : Fin (d2 + 1) => f ⟨j.1, by omega⟩) := by
        rintro d1 d2 rfl f; rfl
      by_cases hj0_le1 : j0.1 ≤ 1
      · rw [ih m (by omega) _ ⟨0, by omega⟩ (Nat.zero_le q) (fun j hj hjne => by
          have hne0 : ¬ (j.1 = 0) := fun h => hjne (Fin.ext h)
          simp only [hlt, dite_true, Nat.not_lt_zero, hne0, ite_false]
          exact hpref ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (fun hc => by
            have := congrArg Fin.val hc; dsimp at this; omega))]
        rw [hcast]
        congr 1; funext j
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true, hlt, dite_true, Nat.not_lt_zero, ite_false]
          by_cases h0 : j0.1 = 0
          · have h1 : b ⟨1, by omega⟩ = 1 :=
              hpref ⟨1, by omega⟩ (by dsimp only; omega) (fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega)
            rw [h1, mul_one]; exact congrArg b (Fin.ext (by dsimp only; omega))
          · have h0' : b ⟨0, by omega⟩ = 1 :=
              hpref ⟨0, by omega⟩ (by dsimp only; omega) (fun hc => h0 (congrArg Fin.val hc).symm)
            rw [h0', one_mul]; exact congrArg b (Fin.ext (by dsimp only; omega))
        · simp only [hj0, ite_false, hlt, dite_true, Nat.not_lt_zero, show ¬ (j.1 + q = 0) by omega, ite_false]
          exact congrArg b (Fin.ext (by dsimp only; omega))
      · rw [ih m (by omega) _ ⟨j0.1 - 1, by omega⟩ (by dsimp only; omega) (fun j hj hjne => by
          simp only [hlt, dite_true, Nat.not_lt_zero, ite_false]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ite_true]
            rw [hpref ⟨0, by omega⟩ (by dsimp only; omega) (fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega), hpref ⟨1, by omega⟩ (by dsimp only; omega) (fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega), one_mul]
          · simp only [hj0, ite_false]
            exact hpref ⟨j.1 + 1, by omega⟩ (by dsimp only; omega) (fun hc => hjne (Fin.ext (by
              have h1 : j.1 + 1 = j0.1 := congrArg Fin.val hc; change j.1 = j0.1 - 1; omega))))]
        rw [hcast]
        congr 1; funext j
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true, hlt, dite_true, Nat.not_lt_zero,
            show ¬ (j0.1 - 1 = 0) by omega, ite_false]
          exact congrArg b (Fin.ext (by dsimp; omega))
        · simp only [hj0, ite_false, hlt, dite_true, Nat.not_lt_zero,
            show ¬ (j.1 + q = 0) by omega, ite_false]
          exact congrArg b (Fin.ext (by dsimp; omega))
def z153 (p q : ℕ) (i : Fin (p + 1)) : Shuf p q :=
  ⟨fun m => decide (p - i.1 ≤ m.1 ∧ m.1 < p - i.1 + q), by
    have hfilt : (Finset.univ.filter (fun m : Fin (p + q) =>
          decide (p - i.1 ≤ m.1 ∧ m.1 < p - i.1 + q) = false)) = (Finset.univ.filter (fun m : Fin (p + q) => m.1 < p - i.1)) ∪ (Finset.univ.filter (fun m : Fin (p + q) => p - i.1 + q ≤ m.1)) := by
      ext m; simp only [mem_filter, mem_univ, true_and, Finset.mem_union, decide_eq_false_iff_not, not_and_or, not_le, not_lt]
    rw [hfilt, Finset.card_union_of_disjoint]
    · have h1 : (Finset.univ.filter (fun m : Fin (p + q) => m.1 < p - i.1)).card = p - i.1 := by
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (p - i.1)))) (fun m hm => (⟨m.1, by
          simp only [mem_filter, mem_univ, true_and] at hm; omega⟩ : Fin (p - i.1))) ?_ ?_ ?_).trans (Finset.card_fin _)
        · intro m _; exact mem_univ _
        · intro m1 _ m2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro t _; exact ⟨⟨t.1, by omega⟩, by simp [t.2], by ext; rfl⟩
      have h2 : (Finset.univ.filter (fun m : Fin (p + q) => p - i.1 + q ≤ m.1)).card = i.1 := by
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin i.1))) (fun m hm => (⟨m.1 - (p - i.1 + q), by
          simp only [mem_filter, mem_univ, true_and] at hm; omega⟩ : Fin i.1)) ?_ ?_ ?_).trans (Finset.card_fin _)
        · intro m _; exact mem_univ _
        · intro m1 hm1 m2 hm2 h
          simp only [mem_filter, mem_univ, true_and] at hm1 hm2
          have := congrArg Fin.val h; dsimp at this; ext; omega
        · intro t _
          exact ⟨⟨t.1 + (p - i.1 + q), by omega⟩, by simp, by ext; dsimp; omega⟩
      rw [h1, h2]; omega
    · rw [Finset.disjoint_filter]; intro m _ h1 h2; omega⟩
def z149 (p q : ℕ) (i' : Fin (q + 1)) : Shuf p q :=
  ⟨fun m => !decide (q - i'.1 ≤ m.1 ∧ m.1 < q - i'.1 + p), by
    have hfilt : (Finset.univ.filter (fun m : Fin (p + q) =>
          (!decide (q - i'.1 ≤ m.1 ∧ m.1 < q - i'.1 + p)) = false)) = Finset.univ.filter (fun m : Fin (p + q) => q - i'.1 ≤ m.1 ∧ m.1 < q - i'.1 + p) := by
      ext m; simp
    rw [hfilt]
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin p))) (fun m hm => (⟨m.1 - (q - i'.1), by
      simp only [mem_filter, mem_univ, true_and] at hm; omega⟩ : Fin p)) ?_ ?_ ?_).trans (Finset.card_fin _)
    · intro m _; exact mem_univ _
    · intro m1 hm1 m2 hm2 h
      simp only [mem_filter, mem_univ, true_and] at hm1 hm2
      have := congrArg Fin.val h; dsimp at this; ext; omega
    · intro t _
      exact ⟨⟨t.1 + (q - i'.1), by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, by ext; dsimp; omega⟩⟩
lemma z102 (p q : ℕ) (i : Fin (p + 1)) : z173 (z153 p q i).1 = q * i.1 := by
  simp only [z173, z153]
  have hterm : ∀ m : Fin (p + q), (if decide (p - i.1 ≤ m.1 ∧ m.1 < p - i.1 + q) = true then (Finset.univ.filter (fun j : Fin (p + q) =>
          m.1 < j.1 ∧ decide (p - i.1 ≤ j.1 ∧ j.1 < p - i.1 + q) = false)).card
      else 0) =
      if p - i.1 ≤ m.1 ∧ m.1 < p - i.1 + q then i.1 else 0 := by
    intro m
    by_cases hm : p - i.1 ≤ m.1 ∧ m.1 < p - i.1 + q
    · simp only [hm, and_self, decide_true, ite_true]
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin i.1))) (fun j hj => (⟨j.1 - (p - i.1 + q), by
        simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not] at hj; omega⟩ : Fin i.1)) ?_ ?_ ?_).trans (Finset.card_fin _)
      · intro j _; exact mem_univ _
      · intro j1 hj1 j2 hj2 h
        simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not] at hj1 hj2
        have h1 : p - i.1 + q ≤ j1.1 := by omega
        have h2 : p - i.1 + q ≤ j2.1 := by omega
        have := congrArg Fin.val h; dsimp at this; ext; omega
      · intro t _
        exact ⟨⟨t.1 + (p - i.1 + q), by omega⟩,
          by simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not]; omega,
          by ext; dsimp; omega⟩
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
  trans (∑ m : Fin (p + q), if p - i.1 ≤ m.1 ∧ m.1 < p - i.1 + q then i.1 else 0)
  · exact sum_congr rfl (fun m _ => hterm m)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin q))) (fun m hm => (⟨m.1 - (p - i.1), by
    simp only [mem_filter, mem_univ, true_and] at hm; omega⟩ : Fin q)) ?_ ?_ ?_).trans (Finset.card_fin _)
  · intro m _; exact mem_univ _
  · intro m1 hm1 m2 hm2 h
    simp only [mem_filter, mem_univ, true_and] at hm1 hm2
    have := congrArg Fin.val h; dsimp at this; ext; omega
  · intro t _
    exact ⟨⟨t.1 + (p - i.1), by omega⟩,
      by simp only [mem_filter, mem_univ, true_and]; omega, by ext; dsimp; omega⟩
lemma z84 (p q : ℕ) (i' : Fin (q + 1)) : z173 (z149 p q i').1 = (q - i'.1) * p := by
  simp only [z173, z149]
  have hterm : ∀ m : Fin (p + q), (if (!decide (q - i'.1 ≤ m.1 ∧ m.1 < q - i'.1 + p)) = true then (Finset.univ.filter (fun j : Fin (p + q) =>
          m.1 < j.1 ∧ (!decide (q - i'.1 ≤ j.1 ∧ j.1 < q - i'.1 + p)) = false)).card
      else 0) =
      if m.1 < q - i'.1 then p else 0 := by
    intro m
    by_cases hm1 : m.1 < q - i'.1
    · have hnot : ¬ (q - i'.1 ≤ m.1 ∧ m.1 < q - i'.1 + p) := by omega
      simp only [hm1, hnot, decide_false, Bool.not_false, ite_true]
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin p))) (fun j hj => (⟨j.1 - (q - i'.1), by
        simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false', decide_eq_true_eq] at hj; omega⟩ : Fin p)) ?_ ?_ ?_).trans (Finset.card_fin _)
      · intro j _; exact mem_univ _
      · intro j1 hj1 j2 hj2 h
        simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false', decide_eq_true_eq] at hj1 hj2
        have := congrArg Fin.val h; dsimp at this; ext; omega
      · intro t _
        exact ⟨⟨t.1 + (q - i'.1), by omega⟩,
          by simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false', decide_eq_true_eq]; omega,
          by ext; dsimp; omega⟩
    · simp only [hm1, ite_false]
      split_ifs with h2
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and_or, not_le, not_lt] at h2
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hj
        omega
      · rfl
  trans (∑ m : Fin (p + q), if m.1 < q - i'.1 then p else 0)
  · exact sum_congr rfl (fun m _ => hterm m)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (q - i'.1)))) (fun m hm => (⟨m.1, by
    simp only [mem_filter, mem_univ, true_and] at hm; omega⟩ : Fin (q - i'.1))) ?_ ?_ ?_).trans (Finset.card_fin _)
  · intro m _; exact mem_univ _
  · intro m1 _ m2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro t _; exact ⟨⟨t.1, by omega⟩, by simp [t.2], by ext; rfl⟩
private lemma z7
    {A' : Type u} [Ring A'] [Algebra k A']
    (n : ℕ) (p : Fin (n + 1)) (r : Fin (n + 2)) (hr0 : r.1 = p.1)
    (b : Fin (n - p.1 + 1) → A') (i : Fin (n + 1)) (hi_ge : p.1 ≤ i.1) :
    let i' : Fin (n - p.1 + 1) := ⟨i.1 - p.1, by omega⟩
    let w0 : Shuf p.1 (n - p.1) := z149 p.1 (n - p.1) i'
    frontFace k A' (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
        if j.1 = 0 then (1 : A')
        else z167 (r := 0) w0 b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
          have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
    gradedCast k (obj := HochschildChain k A') (by omega : n - p.1 + 1 = n + 1 - r.1) (connesTermRaw k A' (n - p.1) i' (tprod k b)) := by
  intro i' w0
  have hp2 := p.2; have hi2 := i.2
  rw [z21 k (n + 1) r.1 (by omega) _ (fun j hj => by
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · simp only [hj0, ite_false]
      have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 + (n + 1 - i.1) :=
        mod_eq_of_lt (by omega)
      simp only [z167, hmod, show ¬ (j.1 - 1 + (n + 1 - i.1) ≤ 0) by omega, dite_false]
      have hwf : w0.1 ⟨j.1 - 1 + (n + 1 - i.1) - 1, by omega⟩ = false := by
        simp only [w0, z149, i', Bool.not_eq_false', decide_eq_true_eq]; omega
      simp [hwf])]
  have hcast : gradedCast k (obj := HochschildChain k A') (by omega : n - p.1 + 1 = n + 1 - r.1) (connesTermRaw k A' (n - p.1) i' (tprod k b)) =
      tprod k (fun j : Fin (n + 1 - r.1 + 1) =>
        if j.1 = 0 then (1 : A')
        else b ⟨(j.1 - 1 + (n - p.1 + 1 - i'.1)) % (n - p.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
    simp only [connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    exact z27 k (by omega : n - p.1 + 1 = n + 1 - r.1) _
  rw [hcast]
  congr 1; funext j
  have hj2 := j.2
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · simp only [hj0, ite_false, show ¬ (j.1 + r.1 = 0) by omega]
    by_cases hji : j.1 = i'.1 + 1
    · have hmod1 : (j.1 + r.1 - 1 + (n + 1 - i.1)) % (n + 1) = 0 := by
        rw [show j.1 + r.1 - 1 + (n + 1 - i.1) = n + 1 by dsimp [i'] at hji; omega, Nat.mod_self]
      have hmod2 : (j.1 - 1 + (n - p.1 + 1 - i'.1)) % (n - p.1 + 1) = 0 := by
        rw [show j.1 - 1 + (n - p.1 + 1 - i'.1) = n - p.1 + 1 by omega, Nat.mod_self]
      simp only [z167, hmod1, le_rfl, dite_true]
      congr 1; ext; dsimp; exact hmod2.symm
    · by_cases hlt : j.1 ≤ i'.1
      · have hmod1 : (j.1 + r.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 + r.1 - 1 + (n + 1 - i.1) :=
          mod_eq_of_lt (by dsimp [i'] at hlt; omega)
        have hmod2 : (j.1 - 1 + (n - p.1 + 1 - i'.1)) % (n - p.1 + 1) =
            j.1 - 1 + (n - p.1 + 1 - i'.1) := mod_eq_of_lt (by omega)
        simp only [z167, hmod1, show ¬ (j.1 + r.1 - 1 + (n + 1 - i.1) ≤ 0) by omega, dite_false]
        let m : Fin (p.1 + (n - p.1)) := ⟨j.1 + r.1 - 1 + (n + 1 - i.1) - 1, by dsimp [i'] at hlt; omega⟩
        have hwt : w0.1 m = true := by
          simp only [w0, z149, m, i', Bool.not_eq_true', decide_eq_false_iff_not]
          dsimp only [i'] at hlt hji; omega
        have hct : z145 w0.1 m = j.1 - 1 + ((n - p.1) - i'.1) := by
          simp only [z145, w0, z149]
          have hfilt : (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                t.1 < m.1 ∧ (!decide ((n - p.1) - i'.1 ≤ t.1 ∧ t.1 < (n - p.1) - i'.1 + p.1)) = true)) =
              (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) => t.1 < (n - p.1) - i'.1)) ∪
              (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                (n - p.1) - i'.1 + p.1 ≤ t.1 ∧ t.1 < m.1)) := by
            ext t; simp only [mem_filter, mem_univ, true_and, Finset.mem_union, Bool.not_eq_true', decide_eq_false_iff_not, m, i']; omega
          rw [hfilt, Finset.card_union_of_disjoint]
          · have h1 : (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                t.1 < (n - p.1) - i'.1)).card = (n - p.1) - i'.1 := by
              refine (Finset.card_bij (t := (Finset.univ : Finset (Fin ((n - p.1) - i'.1)))) (fun t ht => (⟨t.1, (mem_filter.mp ht).2⟩ : Fin ((n - p.1) - i'.1))) ?_ ?_ ?_).trans (Finset.card_fin _)
              · intro t _; exact mem_univ _
              · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
              · intro u _; exact ⟨⟨u.1, by omega⟩, by simp [u.2], by ext; rfl⟩
            have h2 : (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                (n - p.1) - i'.1 + p.1 ≤ t.1 ∧ t.1 < m.1)).card = j.1 - 1 := by
              refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (j.1 - 1)))) (fun t ht => (⟨t.1 - ((n - p.1) - i'.1 + p.1), by
                  have ht' := (mem_filter.mp ht).2; dsimp [m, i'] at ht' ⊢; omega⟩ : Fin (j.1 - 1))) ?_ ?_ ?_).trans (Finset.card_fin _)
              · intro t _; exact mem_univ _
              · intro t1 ht1 t2 ht2 h
                simp only [mem_filter, mem_univ, true_and] at ht1 ht2
                have := congrArg Fin.val h; dsimp at this; ext; omega
              · intro u _
                have hu2 := u.2
                exact ⟨⟨u.1 + ((n - p.1) - i'.1 + p.1), by dsimp only [i'] at hlt hji ⊢; omega⟩, by
                  simp only [mem_filter, mem_univ, true_and, m, i']; omega,
                  by ext; dsimp; omega⟩
            rw [h1, h2]; omega
          · rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
        dsimp only [m] at hwt
        simp only [hwt, dite_true]
        congr 1; ext; dsimp only; rw [hmod2]; dsimp [m, i'] at hct hlt hji ⊢; rw [hct]; omega
      · have hmod1 : (j.1 + r.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 - i'.1 := by
          have h1 : j.1 + r.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i'.1) + (n + 1) := by dsimp [i'] at *; omega
          rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
        have hmod2 : (j.1 - 1 + (n - p.1 + 1 - i'.1)) % (n - p.1 + 1) = j.1 - 1 - i'.1 := by
          have h1 : j.1 - 1 + (n - p.1 + 1 - i'.1) = (j.1 - 1 - i'.1) + (n - p.1 + 1) := by omega
          rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
        simp only [z167, hmod1, show ¬ (j.1 - 1 - i'.1 ≤ 0) by omega, dite_false]
        let m : Fin (p.1 + (n - p.1)) := ⟨j.1 - 1 - i'.1 - 1, by omega⟩
        have hwt : w0.1 m = true := by
          simp only [w0, z149, m, i', Bool.not_eq_true', decide_eq_false_iff_not]
          dsimp only [i'] at hlt hji; omega
        have hct : z145 w0.1 m = m.1 := by
          simp only [z145, w0, z149]
          refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m.1))) (fun t ht => (⟨t.1, (mem_filter.mp ht).2.1⟩ : Fin m.1)) ?_ ?_ ?_).trans (Finset.card_fin _)
          · intro t _; exact mem_univ _
          · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
          · intro u _
            have hu : u.1 < m.1 := u.2; dsimp only [m, i'] at hu
            exact ⟨⟨u.1, by omega⟩, by
              dsimp only [i'] at hlt hji
              simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true', decide_eq_false_iff_not, m, i']; omega, by ext; rfl⟩
        dsimp only [m] at hwt
        simp only [hwt, dite_true]
        congr 1; ext; dsimp [m] at hct ⊢; rw [hct, hmod2]; omega
lemma z38
    {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (n : ℕ) (p : Fin (n + 1)) (r : Fin (n + 2))
    (a : Fin (p.1 + 1) → A) (b : Fin (n - p.1 + 1) → A') :
    hochschildAWRaw k A A' (n + 1) r (connesBoundaryRaw k (A ⊗[k] A') n (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (tprod k a ⊗ₜ[k] tprod k b))))) =
    (if h : r.1 = p.1 + 1 then TensorProduct.map (gradedCast k (obj := NormHochschild k A) h.symm) (gradedCast k (obj := NormHochschild k A') (by omega : n - p.1 = n + 1 - r.1)) (normHochschild_B k A p.1 ((degenSubmodule k A p.1).mkQ (tprod k a)) ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ (tprod k b))
    else 0) + (if h : r.1 = p.1 then ((-1 : k) ^ p.1) • TensorProduct.map (gradedCast k (obj := NormHochschild k A) h.symm) (gradedCast k (obj := NormHochschild k A') (by omega : n - p.1 + 1 = n + 1 - r.1)) ((degenSubmodule k A p.1).mkQ (tprod k a) ⊗ₜ[k] normHochschild_B k A' (n - p.1) ((degenSubmodule k A' (n - p.1)).mkQ (tprod k b)))
    else 0) := by
  let q : ℕ := n - p.1
  have hnq : p.1 + q = n := by omega
  rw [z48 k (p.1 + (n - p.1)) 0 p.1 (n - p.1) rfl a b]
  simp only [map_sum, map_smul, connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  have hterm_eq : ∀ (w : Shuf p.1 (n - p.1)) (i : Fin (n + 1)), hochschildAWRaw k A A' (n + 1) r (connesTermRaw k (A ⊗[k] A') n i (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (tprod k (z172 (r := 0) w a) ⊗ₜ[k] tprod k (z167 (r := 0) w b))))) = ((degenSubmodule k A r.1).mkQ (backFace k A (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A)
              else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩))) ⊗ₜ[k] ((degenSubmodule k A' (n + 1 - r.1)).mkQ (frontFace k A' (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A')
              else z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩))) := by
    intro w i
    have hcast : gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (tprod k (z172 (r := 0) w a) ⊗ₜ[k] tprod k (z167 (r := 0) w b)) =
        tprod k (fun j : Fin (n + 1) => z172 (r := 0) w a ⟨j.1, by omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (n + 1) => z167 (r := 0) w b ⟨j.1, by omega⟩) :=
      z20 k (by omega) (z172 (r := 0) w a) (z167 (r := 0) w b)
    rw [hcast, z141, z112]
    simp only [hochschildAWRaw, LinearMap.comp_apply, connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    have hmerge : (tprod k fun j : Fin (n + 2) =>
          if j.1 = 0 then (1 : A ⊗[k] A')
          else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ ⊗ₜ[k] z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
        z141 k A A' (n + 1) (tprod k (fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A)
              else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                    have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) ⊗ₜ[k] tprod k (fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A')
              else z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                    have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩)) := by
      rw [z141, z112]
      congr 1; funext j; split_ifs <;> rfl
    rw [hmerge]
    rw [show hochschildSplit k A A' (n + 1) (z141 k A A' (n + 1) _) = _ from LinearMap.congr_fun (z58 k (A := A) (A' := A') (n + 1)) _, LinearMap.id_apply, map_tmul, LinearMap.comp_apply, LinearMap.comp_apply]
  simp_rw [hterm_eq]
  rw [Finset.sum_comm]
  have hvanish : ∀ (i : Fin (n + 1)) (w : Shuf p.1 (n - p.1)), ((∃ j : Fin r.1, ∃ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
            have := p.2; have := j.2; have := r.2; have := i.2
            have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) ∨ (∃ j : Fin (n + 1 - r.1), ∃ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
            have := p.2; have := j.2; have := r.2; have := i.2
            have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false)) →
      ((degenSubmodule k A r.1).mkQ (backFace k A (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A)
              else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩))) ⊗ₜ[k] ((degenSubmodule k A' (n + 1 - r.1)).mkQ (frontFace k A' (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
              if j.1 = 0 then (1 : A')
              else z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩))) = 0 := by
    intro i w hcond
    rcases hcond with ⟨j, hjne, hwt⟩ | ⟨j, hjne, hwf⟩
    · have hmod_ne : (j.1 + (n + 1 - i.1)) % (n + 1) ≠ 0 := by
        intro h0
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
        rcases c with _ | _ | c
        · simp at hc; omega
        · simp at hc; omega
        · have : (n + 1) * (c + 1 + 1) ≥ 2 * (n + 1) := by calc (n + 1) * (c + 1 + 1) ≥ (n + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (n + 1) := by ring
          have := j.2; have := r.2; have := i.2; omega
      have hmem : backFace k A (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
            if j.1 = 0 then (1 : A)
            else z172 (r := 0) w a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
              have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) ∈
          degenSubmodule k A r.1 := by
        refine z63 k (n + 1) r.1 (by omega) _ j ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel, z172, show ¬ ((j.1 + (n + 1 - i.1)) % (n + 1) ≤ 0) by omega, dite_false]
        simp [hwt]
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, TensorProduct.zero_tmul]
    · have hmod_ne : (r.1 + j.1 + (n + 1 - i.1)) % (n + 1) ≠ 0 := by
        intro h0
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
        rcases c with _ | _ | c
        · simp at hc; omega
        · simp at hc; omega
        · have : (n + 1) * (c + 1 + 1) ≥ 2 * (n + 1) := by calc (n + 1) * (c + 1 + 1) ≥ (n + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (n + 1) := by ring
          have := j.2; have := r.2; have := i.2; omega
      have hmem : frontFace k A' (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
            if j.1 = 0 then (1 : A')
            else z167 (r := 0) w b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
              have := p.2; have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) ∈
          degenSubmodule k A' (n + 1 - r.1) := by
        refine z60 k (n + 1) r.1 (by omega) _ j ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel, z167, show ¬ ((r.1 + j.1 + (n + 1 - i.1)) % (n + 1) ≤ 0) by omega, dite_false]
        simp [hwf]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, TensorProduct.tmul_zero]
  have hchar : ∀ (i : Fin (n + 1)) (w : Shuf p.1 (n - p.1)), (∀ j : Fin r.1, ∀ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
          have := p.2; have := j.2; have := r.2; have := i.2
          have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false) →
      (∀ j : Fin (n + 1 - r.1), ∀ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
          have := p.2; have := j.2; have := r.2; have := i.2
          have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) →
      (∃ hr1 : r.1 = p.1 + 1, ∃ hi : i.1 < p.1 + 1, w = z153 p.1 (n - p.1) ⟨i.1, hi⟩) ∨
      (∃ hr0 : r.1 = p.1, ∃ hi : p.1 ≤ i.1, w = z149 p.1 (n - p.1) ⟨i.1 - p.1, by omega⟩) := by
    intro i w hL hR
    have hcard_false : (Finset.univ.filter (fun m : Fin (p.1 + (n - p.1)) => w.1 m = false)).card = (Finset.univ.filter (fun j : Fin r.1 => j.1 ≠ i.1)).card := by
      refine Finset.card_bij (fun m hm => ⟨(m.1 + 1 + i.1) % (n + 1), by
          by_contra hc
          have hge : r.1 ≤ (m.1 + 1 + i.1) % (n + 1) := by omega
          have hlt := Nat.mod_lt (m.1 + 1 + i.1) (by omega : 0 < n + 1)
          let j : Fin (n + 1 - r.1) := ⟨(m.1 + 1 + i.1) % (n + 1) - r.1, by omega⟩
          have hjne : r.1 + j.1 ≠ i.1 := by
            intro heq
            have hmod : (m.1 + 1 + i.1) % (n + 1) = i.1 := by dsimp [j] at heq; omega
            have h1 : (m.1 + 1) % (n + 1) = 0 := by
              have := congrArg (fun x => (x + (n + 1 - i.1)) % (n + 1)) hmod
              rw [Nat.mod_add_mod, show m.1 + 1 + i.1 + (n + 1 - i.1) = m.1 + 1 + (n + 1) by omega, add_mod_right, show i.1 + (n + 1 - i.1) = n + 1 by omega, Nat.mod_self] at this
              exact this
            rw [mod_eq_of_lt (by omega)] at h1; omega
          have hwt := hR j hjne
          have hidx : (r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1 = m.1 := by
            have h1 : r.1 + j.1 = (m.1 + 1 + i.1) % (n + 1) := by dsimp [j]; omega
            rw [h1, Nat.mod_add_mod, show m.1 + 1 + i.1 + (n + 1 - i.1) = m.1 + 1 + (n + 1) by omega, add_mod_right, mod_eq_of_lt (by omega)]; omega
          have hfin : (⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by omega⟩ : Fin (p.1 + (n - p.1))) = m :=
            Fin.ext hidx
          rw [hfin] at hwt
          simp only [mem_filter, mem_univ, true_and] at hm
          rw [hwt] at hm; cases hm⟩) ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, mem_univ, true_and] at hm ⊢
        intro heq
        have h1 : (m.1 + 1) % (n + 1) = 0 := by
          have := congrArg (fun x => (x + (n + 1 - i.1)) % (n + 1)) heq
          rw [Nat.mod_add_mod, show m.1 + 1 + i.1 + (n + 1 - i.1) = m.1 + 1 + (n + 1) by omega, add_mod_right, show i.1 + (n + 1 - i.1) = n + 1 by omega, Nat.mod_self] at this
          exact this
        rw [mod_eq_of_lt (by omega)] at h1; omega
      · intro m1 _ m2 _ heq
        have hval := congrArg Fin.val heq; dsimp at hval
        have h1 := congrArg (fun x => (x + (n + 1 - i.1)) % (n + 1)) hval
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show m1.1 + 1 + i.1 + (n + 1 - i.1) = m1.1 + 1 + (n + 1) by omega,
          show m2.1 + 1 + i.1 + (n + 1 - i.1) = m2.1 + 1 + (n + 1) by omega, add_mod_right, add_mod_right, mod_eq_of_lt (by omega), mod_eq_of_lt (by omega)] at h1
        ext; omega
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        have hmod_ne : (j.1 + (n + 1 - i.1)) % (n + 1) ≠ 0 := by
          intro h0
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
          rcases c with _ | _ | c
          · simp at hc; omega
          · simp at hc; omega
          · have : (n + 1) * 2 ≤ (n + 1) * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
            have := j.2; have := r.2; have := i.2; omega
        refine ⟨⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
          have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]; exact hL j hj
        · ext; dsimp
          rw [show (j.1 + (n + 1 - i.1)) % (n + 1) - 1 + 1 = (j.1 + (n + 1 - i.1)) % (n + 1) by omega, Nat.mod_add_mod, show j.1 + (n + 1 - i.1) + i.1 = j.1 + (n + 1) by omega, add_mod_right, mod_eq_of_lt (by omega)]
    rw [w.2] at hcard_false
    by_cases hir : i.1 < r.1
    · left
      have hcard_r : (Finset.univ.filter (fun j : Fin r.1 => j.1 ≠ i.1)).card = r.1 - 1 := by
        have : Finset.univ.filter (fun j : Fin r.1 => j.1 ≠ i.1) = Finset.univ.erase ⟨i.1, hir⟩ := by
          ext j; simp [Fin.ext_iff]
        rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hr1 : r.1 = p.1 + 1 := by omega
      have hi : i.1 < p.1 + 1 := by omega
      refine ⟨hr1, hi, ?_⟩
      ext m
      simp only [z153]
      by_cases hm : p.1 - i.1 ≤ m.1 ∧ m.1 < p.1 - i.1 + (n - p.1)
      · simp only [hm, and_self, decide_true]
        let j : Fin (n + 1 - r.1) := ⟨m.1 - (p.1 - i.1), by omega⟩
        have hjne : r.1 + j.1 ≠ i.1 := by dsimp [j]; omega
        have hwt := hR j hjne
        have hidx : (r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1 = m.1 := by
          have h1 : r.1 + j.1 + (n + 1 - i.1) = (m.1 + 1) + (n + 1) := by dsimp [j]; omega
          rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; omega
        have hfin : (⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by omega⟩ : Fin (p.1 + (n - p.1))) = m :=
          Fin.ext hidx
        rw [← hfin]; exact hwt
      · simp only [hm, decide_false]
        let j : Fin r.1 := ⟨(m.1 + 1 + i.1) % (n + 1), by
          by_cases hm1 : m.1 < p.1 - i.1
          · rw [mod_eq_of_lt (by omega)]; omega
          · have h1 : m.1 + 1 + i.1 = (m.1 + 1 + i.1 - (n + 1)) + (n + 1) := by omega
            rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; omega⟩
        have hjne : j.1 ≠ i.1 := by
          dsimp [j]
          by_cases hm1 : m.1 < p.1 - i.1
          · rw [mod_eq_of_lt (by omega)]; omega
          · have h1 : m.1 + 1 + i.1 = (m.1 + 1 + i.1 - (n + 1)) + (n + 1) := by omega
            rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; omega
        have hwf := hL j hjne
        have hidx : (j.1 + (n + 1 - i.1)) % (n + 1) - 1 = m.1 := by
          dsimp [j]
          rw [Nat.mod_add_mod, show m.1 + 1 + i.1 + (n + 1 - i.1) = m.1 + 1 + (n + 1) by omega, add_mod_right, mod_eq_of_lt (by omega)]; omega
        have hfin : (⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by omega⟩ : Fin (p.1 + (n - p.1))) = m :=
          Fin.ext hidx
        rw [← hfin]; exact hwf
    · right
      have hcard_r : (Finset.univ.filter (fun j : Fin r.1 => j.1 ≠ i.1)).card = r.1 := by
        have : Finset.univ.filter (fun j : Fin r.1 => j.1 ≠ i.1) = Finset.univ := by
          ext j; simp [show j.1 ≠ i.1 by omega]
        rw [this, Finset.card_univ, Fintype.card_fin]
      have hr0 : r.1 = p.1 := by omega
      have hi : p.1 ≤ i.1 := by omega
      refine ⟨hr0, hi, ?_⟩
      ext m
      simp only [z149]
      let i' : ℕ := i.1 - p.1
      by_cases hm : (n - p.1) - i' ≤ m.1 ∧ m.1 < (n - p.1) - i' + p.1
      · dsimp only [i'] at hm
        simp only [hm, and_self, decide_true, Bool.not_true]
        let j : Fin r.1 := ⟨m.1 - ((n - p.1) - i'), by omega⟩
        have hjne : j.1 ≠ i.1 := by dsimp [j]; omega
        have hwf := hL j hjne
        have hidx : (j.1 + (n + 1 - i.1)) % (n + 1) - 1 = m.1 := by
          have h1 : j.1 + (n + 1 - i.1) = m.1 + 1 := by dsimp [j, i']; omega
          rw [h1, mod_eq_of_lt (by omega)]; omega
        have hfin : (⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by omega⟩ : Fin (p.1 + (n - p.1))) = m :=
          Fin.ext hidx
        rw [← hfin]; exact hwf
      · dsimp only [i'] at hm
        simp only [hm, decide_false, Bool.not_false]
        let j : Fin (n + 1 - r.1) := ⟨(m.1 + 1 + i.1) % (n + 1) - r.1, by
          have := Nat.mod_lt (m.1 + 1 + i.1) (by omega : 0 < n + 1); omega⟩
        have hrj : r.1 + j.1 = (m.1 + 1 + i.1) % (n + 1) := by
          dsimp [j]
          by_cases hm1 : m.1 < (n - p.1) - i'
          · rw [mod_eq_of_lt (by omega)]; omega
          · have h1 : m.1 + 1 + i.1 = (m.1 + 1 + i.1 - (n + 1)) + (n + 1) := by omega
            rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; omega
        have hjne : r.1 + j.1 ≠ i.1 := by
          rw [hrj]
          by_cases hm1 : m.1 < (n - p.1) - i'
          · rw [mod_eq_of_lt (by omega)]; omega
          · have h1 : m.1 + 1 + i.1 = (m.1 + 1 + i.1 - (n + 1)) + (n + 1) := by omega
            rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; omega
        have hwt := hR j hjne
        have hidx : (r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1 = m.1 := by
          rw [hrj, Nat.mod_add_mod, show m.1 + 1 + i.1 + (n + 1 - i.1) = m.1 + 1 + (n + 1) by omega, add_mod_right, mod_eq_of_lt (by omega)]; omega
        have hfin : (⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by omega⟩ : Fin (p.1 + (n - p.1))) = m :=
          Fin.ext hidx
        rw [← hfin]; exact hwt
  have hB_mkQ : ∀ {B : Type u} [Ring B] [Algebra k B] (d : ℕ) (x : HochschildChain k B d), normHochschild_B k B d ((degenSubmodule k B d).mkQ x) = (degenSubmodule k B (d + 1)).mkQ (connesBoundaryRaw k B d x) := fun _ _ => rfl
  by_cases hr1 : r.1 = p.1 + 1
  · have hr0 : ¬ (r.1 = p.1) := by omega
    conv_rhs =>
      rw [dif_pos hr1, dif_neg hr0, add_zero, hB_mkQ]
      simp only [connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin (n + 1) => i.1 < p.1 + 1)) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun (i : Fin (n + 1)) hi => (⟨i.1, (mem_filter.mp hi).2⟩ : Fin (p.1 + 1))) ?_ ?_ ?_ ?_
      · intro i _; exact mem_univ _
      · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _; exact ⟨⟨i.1, by omega⟩, by simp [i.2], by ext; rfl⟩
      · intro i hi
        have hi_lt : i.1 < p.1 + 1 := (mem_filter.mp hi).2
        let w0 : Shuf p.1 (n - p.1) := z153 p.1 (n - p.1) ⟨i.1, hi_lt⟩
        rw [Finset.sum_eq_single w0]
        ·
          have hsign : (-1 : k) ^ z173 w0.1 * (-1 : k) ^ (n * i.1) = (-1 : k) ^ (p.1 * i.1) := by
            rw [mul_comm, ← pow_add, z102]
            have hexp : n * i.1 + (n - p.1) * i.1 = p.1 * i.1 + 2 * ((n - p.1) * i.1) := by
              let iv := i.1; let pv := p.1
              have hle : pv ≤ n := by omega
              change n * iv + (n - pv) * iv = pv * iv + 2 * ((n - pv) * iv)
              rcases Nat.exists_eq_add_of_le hle with ⟨d, hnd⟩
              rw [hnd, Nat.add_sub_cancel_left]; ring
            rw [hexp, pow_add, pow_mul (-1 : k) 2, neg_one_sq, one_pow, mul_one]
          rw [hsign, map_tmul, map_smul, TensorProduct.smul_tmul']
          have hback_val :
              backFace k A (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
                  if j.1 = 0 then (1 : A)
                  else z172 (r := 0) w0 a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                    have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
              gradedCast k (obj := HochschildChain k A) hr1.symm (connesTermRaw k A p.1 ⟨i.1, hi_lt⟩ (tprod k a)) := by
            rw [z32 k (n + 1) r.1 (by omega) _ (fun j hj => by
              simp only [show ¬ (j.1 = 0) by omega, ite_false]
              have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 - i.1 := by
                have h1 : j.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i.1) + (n + 1) := by omega
                rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
              simp only [z172, hmod, show ¬ (j.1 - 1 - i.1 ≤ 0) by omega, dite_false]
              have hwt : w0.1 ⟨j.1 - 1 - i.1 - 1, by omega⟩ = true := by
                simp only [w0, z153, decide_eq_true_eq]; omega
              simp [hwt])]
            have hcast : gradedCast k (obj := HochschildChain k A) hr1.symm (connesTermRaw k A p.1 ⟨i.1, hi_lt⟩ (tprod k a)) =
                tprod k (fun j : Fin (r.1 + 1) =>
                  if j.1 = 0 then (1 : A)
                  else a ⟨(j.1 - 1 + (p.1 + 1 - i.1)) % (p.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
              simp only [connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
              exact z27 k hr1.symm _
            rw [hcast]
            congr 1; funext j
            by_cases hj0 : j.1 = 0
            · simp [hj0]
            · simp only [hj0, ite_false]
              by_cases hji : j.1 = i.1 + 1
              · have hmod1 : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = 0 := by
                  rw [show j.1 - 1 + (n + 1 - i.1) = n + 1 by omega, Nat.mod_self]
                have hmod2 : (j.1 - 1 + (p.1 + 1 - i.1)) % (p.1 + 1) = 0 := by
                  rw [show j.1 - 1 + (p.1 + 1 - i.1) = p.1 + 1 by omega, Nat.mod_self]
                simp only [z172, hmod1, le_rfl, dite_true]
                congr 1; ext; dsimp; exact hmod2.symm
              · by_cases hlt : j.1 ≤ i.1
                · have hmod1 : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 + (n + 1 - i.1) :=
                    mod_eq_of_lt (by omega)
                  have hmod2 : (j.1 - 1 + (p.1 + 1 - i.1)) % (p.1 + 1) = j.1 - 1 + (p.1 + 1 - i.1) :=
                    mod_eq_of_lt (by omega)
                  simp only [z172, hmod1, show ¬ (j.1 - 1 + (n + 1 - i.1) ≤ 0) by omega, dite_false]
                  let m : Fin (p.1 + (n - p.1)) := ⟨j.1 - 1 + (n + 1 - i.1) - 1, by omega⟩
                  have hwf : w0.1 m = false := by
                    simp only [w0, z153, m, decide_eq_false_iff_not]; omega
                  have hcf : z137 w0.1 m = j.1 - 1 + (p.1 - i.1) := by
                    simp only [z137, w0, z153]
                    have hfilt : (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                          t.1 < m.1 ∧ decide (p.1 - i.1 ≤ t.1 ∧ t.1 < p.1 - i.1 + (n - p.1)) = false)) =
                        (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) => t.1 < p.1 - i.1)) ∪
                        (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                          p.1 - i.1 + (n - p.1) ≤ t.1 ∧ t.1 < m.1)) := by
                      ext t; simp only [mem_filter, mem_univ, true_and, Finset.mem_union, decide_eq_false_iff_not, m]; omega
                    rw [hfilt, Finset.card_union_of_disjoint]
                    · have h1 : (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) => t.1 < p.1 - i.1)).card = p.1 - i.1 := by
                        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (p.1 - i.1)))) (fun t ht => (⟨t.1, (mem_filter.mp ht).2⟩ : Fin (p.1 - i.1))) ?_ ?_ ?_).trans (Finset.card_fin _)
                        · intro t _; exact mem_univ _
                        · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
                        · intro u _; exact ⟨⟨u.1, by omega⟩, by simp [u.2], by ext; rfl⟩
                      have h2 : (Finset.univ.filter (fun t : Fin (p.1 + (n - p.1)) =>
                          p.1 - i.1 + (n - p.1) ≤ t.1 ∧ t.1 < m.1)).card = j.1 - 1 := by
                        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (j.1 - 1)))) (fun t ht => (⟨t.1 - (p.1 - i.1 + (n - p.1)), by
                            have ht' := (mem_filter.mp ht).2; dsimp [m] at ht'; omega⟩ : Fin (j.1 - 1))) ?_ ?_ ?_).trans (Finset.card_fin _)
                        · intro t _; exact mem_univ _
                        · intro t1 ht1 t2 ht2 h
                          simp only [mem_filter, mem_univ, true_and] at ht1 ht2
                          have := congrArg Fin.val h; dsimp at this; ext; omega
                        · intro u _
                          exact ⟨⟨u.1 + (p.1 - i.1 + (n - p.1)), by omega⟩, by simp [m, show u.1 + (p.1 - i.1 + (n - p.1)) < j.1 - 1 + (n + 1 - i.1) - 1 by omega], by ext; dsimp; omega⟩
                      rw [h1, h2]; omega
                    · rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
                  dsimp only [m] at hwf
                  simp only [hwf, dite_true]
                  congr 1; ext; dsimp [m] at hcf ⊢; rw [hcf, hmod2]; omega
                · have hmod1 : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 - i.1 := by
                    have h1 : j.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i.1) + (n + 1) := by omega
                    rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
                  have hmod2 : (j.1 - 1 + (p.1 + 1 - i.1)) % (p.1 + 1) = j.1 - 1 - i.1 := by
                    have h1 : j.1 - 1 + (p.1 + 1 - i.1) = (j.1 - 1 - i.1) + (p.1 + 1) := by omega
                    rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
                  simp only [z172, hmod1, show ¬ (j.1 - 1 - i.1 ≤ 0) by omega, dite_false]
                  let m : Fin (p.1 + (n - p.1)) := ⟨j.1 - 1 - i.1 - 1, by omega⟩
                  have hwf : w0.1 m = false := by
                    simp only [w0, z153, m, decide_eq_false_iff_not]; omega
                  have hcf : z137 w0.1 m = m.1 := by
                    simp only [z137, w0, z153]
                    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m.1))) (fun t ht => (⟨t.1, (mem_filter.mp ht).2.1⟩ : Fin m.1)) ?_ ?_ ?_).trans (Finset.card_fin _)
                    · intro t _; exact mem_univ _
                    · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; simpa using this
                    · intro u _
                      have hu : u.1 < m.1 := u.2; dsimp only [m] at hu
                      exact ⟨⟨u.1, by omega⟩, by
                        simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, m]
                        omega, by ext; rfl⟩
                  dsimp only [m] at hwf
                  simp only [hwf, dite_true]
                  congr 1; ext; dsimp [m] at hcf ⊢; rw [hcf, hmod2]; omega
          have hfront_val :
              frontFace k A' (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
                  if j.1 = 0 then (1 : A')
                  else z167 (r := 0) w0 b ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                    have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
              gradedCast k (obj := HochschildChain k A') (by omega : n - p.1 = n + 1 - r.1) (tprod k b) := by
            rw [z10 k (n + 1) r.1 (by omega) _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (fun j hj hjne => by
                by_cases hj0 : j.1 = 0
                · simp [hj0]
                · simp only [hj0, ite_false]
                  have hne : j.1 ≠ i.1 + 1 := fun h => hjne (Fin.ext h)
                  have hmod_ne : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) ≠ 0 := by
                    intro h0; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
                    rcases c with _ | _ | c
                    · simp at hc; omega
                    · simp at hc; omega
                    · have hge : 2 * (n + 1) ≤ (n + 1) * (c + 1 + 1) := by
                        rw [mul_comm 2]; exact Nat.mul_le_mul_left (n + 1) (by omega)
                      rw [← hc] at hge
                      have hj2 := j.2; have hi2 := i.2
                      omega
                  simp only [z167, show ¬ ((j.1 - 1 + (n + 1 - i.1)) % (n + 1) ≤ 0) by omega, dite_false]
                  have hwf : w0.1 ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1) - 1, by
                      have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false := by
                    simp only [w0, z153, decide_eq_false_iff_not]
                    by_cases hlt : j.1 ≤ i.1
                    · rw [mod_eq_of_lt (by omega)]; omega
                    · have h1 : j.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i.1) + (n + 1) := by omega
                      rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; omega
                  simp [hwf])]
            have hcast : gradedCast k (obj := HochschildChain k A') (by omega : n - p.1 = n + 1 - r.1) (tprod k b) =
                tprod k (fun j : Fin (n + 1 - r.1 + 1) => b ⟨j.1, by omega⟩) := by
              exact z27 k (by omega : n - p.1 = n + 1 - r.1) b
            rw [hcast]
            congr 1; funext j
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel]
              have hmod : (i.1 + (n + 1 - i.1)) % (n + 1) = 0 := by
                rw [show i.1 + (n + 1 - i.1) = n + 1 by omega, Nat.mod_self]
              simp only [z167, hmod, le_rfl, dite_true]
            · simp only [hj0, ite_false, show ¬ (j.1 + r.1 = 0) by omega]
              have hmod : (j.1 + r.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 + p.1 - i.1 := by
                have h1 : j.1 + r.1 - 1 + (n + 1 - i.1) = (j.1 + p.1 - i.1) + (n + 1) := by omega
                rw [h1, add_mod_right, mod_eq_of_lt (by omega)]
              simp only [z167, hmod, show ¬ (j.1 + p.1 - i.1 ≤ 0) by omega, dite_false]
              let m : Fin (p.1 + (n - p.1)) := ⟨j.1 + p.1 - i.1 - 1, by omega⟩
              have hwt : w0.1 m = true := by
                simp only [w0, z153, m, decide_eq_true_eq]; omega
              have hct : z145 w0.1 m = j.1 - 1 := by
                simp only [z145, w0, z153]
                refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (j.1 - 1)))) (fun t ht => (⟨t.1 - (p.1 - i.1), by
                    have ht' := (mem_filter.mp ht).2
                    simp only [decide_eq_true_eq, m] at ht'; omega⟩ : Fin (j.1 - 1))) ?_ ?_ ?_).trans (Finset.card_fin _)
                · intro t _; exact mem_univ _
                · intro t1 ht1 t2 ht2 h
                  simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at ht1 ht2
                  have := congrArg Fin.val h; dsimp at this; ext; omega
                · intro u _
                  exact ⟨⟨u.1 + (p.1 - i.1), by omega⟩, by
                    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, m]
                    omega, by ext; dsimp; omega⟩
              dsimp only [m] at hwt
              simp only [hwt, dite_true]
              congr 1; ext; dsimp [m] at hct ⊢; rw [hct]; omega
          rw [hback_val, hfront_val]
          have hmkQ_cast : ∀ {B : Type u} [Ring B] [Algebra k B] {d1 d2 : ℕ} (h : d1 = d2) (x : HochschildChain k B d1), (degenSubmodule k B d2).mkQ (gradedCast k (obj := HochschildChain k B) h x) = gradedCast k (obj := NormHochschild k B) h ((degenSubmodule k B d1).mkQ x) := by
            rintro B _ _ d1 d2 rfl x; rfl
          rw [hmkQ_cast, hmkQ_cast]
        · intro w _ hwne
          by_cases hcond : (∃ j : Fin r.1, ∃ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
                  have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) ∨
              (∃ j : Fin (n + 1 - r.1), ∃ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
                  have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false)
          · rw [hvanish i w hcond, smul_zero]
          · push Not at hcond
            rcases hchar i w (fun j hj => by have h1 := hcond.1 j hj; cases h : w.1 _ <;> simp [h] at h1 ⊢) (fun j hj => by have h2 := hcond.2 j hj; cases h : w.1 _ <;> simp [h] at h2 ⊢) with ⟨_, _, hw⟩ | ⟨hr0', _, _⟩
            · exact absurd hw hwne
            · omega
        · intro h; exact absurd (mem_univ w0) h
    · intro i _ hi
      simp only [mem_filter, mem_univ, true_and, not_lt] at hi
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hcond : (∃ j : Fin r.1, ∃ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
              have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) ∨
          (∃ j : Fin (n + 1 - r.1), ∃ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
              have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false)
      · rw [hvanish i w hcond, smul_zero]
      · push Not at hcond
        rcases hchar i w (fun j hj => by have h1 := hcond.1 j hj; cases h : w.1 _ <;> simp [h] at h1 ⊢) (fun j hj => by have h2 := hcond.2 j hj; cases h : w.1 _ <;> simp [h] at h2 ⊢) with ⟨_, hi', _⟩ | ⟨hr0', _, _⟩
        · omega
        · omega
  · by_cases hr0 : r.1 = p.1
    · conv_rhs =>
        rw [dif_neg hr1, dif_pos hr0, zero_add, hB_mkQ]
        simp only [connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, TensorProduct.tmul_sum, tmul_smul, Finset.smul_sum, smul_smul]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin (n + 1) => p.1 ≤ i.1)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun (i : Fin (n + 1)) hi => (⟨i.1 - p.1, by omega⟩ : Fin (n - p.1 + 1))) ?_ ?_ ?_ ?_
        · intro i _; exact mem_univ _
        · intro i1 hi1 i2 hi2 h
          have h1 := (mem_filter.mp hi1).2
          have h2 := (mem_filter.mp hi2).2
          have := congrArg Fin.val h; dsimp at this; ext; omega
        · intro i' _; exact ⟨⟨p.1 + i'.1, by omega⟩,
            by simp only [mem_filter, mem_univ, true_and]; omega, by ext; dsimp; omega⟩
        · intro i hi
          have hi_ge : p.1 ≤ i.1 := (mem_filter.mp hi).2
          let i' : Fin (n - p.1 + 1) := ⟨i.1 - p.1, by omega⟩
          let w0 : Shuf p.1 (n - p.1) := z149 p.1 (n - p.1) i'
          rw [Finset.sum_eq_single w0]
          ·
            have hsign : (-1 : k) ^ z173 w0.1 * (-1 : k) ^ (n * i.1) = (-1 : k) ^ p.1 * (-1 : k) ^ ((n - p.1) * i'.1) := by
              rw [mul_comm, ← pow_add, ← pow_add, z84]
              have hi_eq : i.1 = p.1 + i'.1 := by dsimp only [i']; omega
              have heven : Even (n * i.1 + ((n - p.1) - i'.1) * p.1 + (p.1 + (n - p.1) * i'.1)) := by
                have hid : n * i.1 + ((n - p.1) - i'.1) * p.1 + (p.1 + (n - p.1) * i'.1) =
                    p.1 * (p.1 + 1) + 2 * ((n - p.1) * p.1 + (n - p.1) * i'.1) := by
                  let pv := p.1; let q := n - pv; let iv := i.1; let i'v := i'.1
                  have hnq : n = pv + q := by omega
                  have hiv : iv = pv + i'v := hi_eq
                  have hi'_le : i'v ≤ q := by omega
                  rcases Nat.exists_eq_add_of_le hi'_le with ⟨d, hd⟩
                  have hsub : q - i'v = d := by omega
                  change n * iv + (q - i'v) * pv + (pv + q * i'v) =
                    pv * (pv + 1) + 2 * (q * pv + q * i'v)
                  rw [hnq, hiv, hsub, hd]; ring
                rw [hid]
                exact (Nat.even_mul_succ_self p.1).add (even_two_mul _)
              have hmul : (-1 : k) ^ (n * i.1 + ((n - p.1) - i'.1) * p.1) * (-1 : k) ^ (p.1 + (n - p.1) * i'.1) = 1 := by
                rw [← pow_add]; exact heven.neg_one_pow
              have hsq : ((-1 : k) ^ (p.1 + (n - p.1) * i'.1)) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
              calc (-1 : k) ^ (n * i.1 + ((n - p.1) - i'.1) * p.1)
                  = (-1 : k) ^ (n * i.1 + ((n - p.1) - i'.1) * p.1) * (((-1 : k) ^ (p.1 + (n - p.1) * i'.1)) * ((-1 : k) ^ (p.1 + (n - p.1) * i'.1))) := by
                    rw [← sq, hsq, mul_one]
                _ = ((-1 : k) ^ (n * i.1 + ((n - p.1) - i'.1) * p.1) * (-1 : k) ^ (p.1 + (n - p.1) * i'.1)) *
                    (-1 : k) ^ (p.1 + (n - p.1) * i'.1) := by rw [mul_assoc]
                _ = (-1 : k) ^ (p.1 + (n - p.1) * i'.1) := by rw [hmul, one_mul]
            rw [hsign, map_tmul]
            congr 1
            have hback_val :
                backFace k A (n + 1) r.1 (by omega) (tprod k fun j : Fin (n + 2) =>
                    if j.1 = 0 then (1 : A)
                    else z172 (r := 0) w0 a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), by
                      have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩) =
                gradedCast k (obj := HochschildChain k A) hr0.symm (tprod k a) := by
              rw [z23 k (n + 1) r.1 (by omega) _ ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by simp) (fun j hj hjne => by
                  simp only [show ¬ (j.1 = 0) by omega, ite_false]
                  have hne : j.1 ≠ i.1 + 1 := fun h => hjne (Fin.ext h)
                  have hmod_ne : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) ≠ 0 := by
                    intro h0; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
                    rcases c with _ | _ | c
                    · simp at hc; omega
                    · simp at hc; omega
                    · have hge : 2 * (n + 1) ≤ (n + 1) * (c + 1 + 1) := by
                        rw [mul_comm 2]; exact Nat.mul_le_mul_left (n + 1) (by omega)
                      rw [← hc] at hge
                      have hj2 := j.2; have hi2 := i.2
                      omega
                  simp only [z172, show ¬ ((j.1 - 1 + (n + 1 - i.1)) % (n + 1) ≤ 0) by omega, dite_false]
                  have hwt : w0.1 ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1) - 1, by
                      have := Nat.mod_lt (j.1 - 1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true := by
                    simp only [w0, z149, Bool.not_eq_true', decide_eq_false_iff_not]
                    by_cases hlt : j.1 ≤ i.1
                    · rw [mod_eq_of_lt (by omega)]; dsimp [i']; omega
                    · have h1 : j.1 - 1 + (n + 1 - i.1) = (j.1 - 1 - i.1) + (n + 1) := by omega
                      rw [h1, add_mod_right, mod_eq_of_lt (by omega)]; dsimp [i']; omega
                  simp [hwt])]
              have hcast : gradedCast k (obj := HochschildChain k A) hr0.symm (tprod k a) =
                  tprod k (fun j : Fin (r.1 + 1) => a ⟨j.1, by omega⟩) :=
                z27 k hr0.symm a
              rw [hcast]
              congr 1; funext j
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_sub_cancel]
                have hmod : (i.1 + (n + 1 - i.1)) % (n + 1) = 0 := by
                  rw [show i.1 + (n + 1 - i.1) = n + 1 by omega, Nat.mod_self]
                simp only [z172, hmod, le_rfl, dite_true]
              · simp only [hj0, ite_false]
                have hmod : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = j.1 - 1 + (n + 1 - i.1) :=
                  mod_eq_of_lt (by omega)
                simp only [z172, hmod, show ¬ (j.1 - 1 + (n + 1 - i.1) ≤ 0) by omega, dite_false]
                let m : Fin (p.1 + (n - p.1)) := ⟨j.1 - 1 + (n + 1 - i.1) - 1, by omega⟩
                have hwf : w0.1 m = false := by
                  simp only [w0, z149, m, i', Bool.not_eq_false', decide_eq_true_eq]; omega
                have hcf : z137 w0.1 m = j.1 - 1 := by
                  simp only [z137, w0, z149]
                  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (j.1 - 1)))) (fun t ht => (⟨t.1 - ((n - p.1) - i'.1), by
                      have ht' := (mem_filter.mp ht).2
                      simp only [Bool.not_eq_false', decide_eq_true_eq, m, i'] at ht'
                      dsimp only [i']; omega⟩ : Fin (j.1 - 1))) ?_ ?_ ?_).trans (Finset.card_fin _)
                  · intro t _; exact mem_univ _
                  · intro t1 ht1 t2 ht2 h
                    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false', decide_eq_true_eq] at ht1 ht2
                    have := congrArg Fin.val h; dsimp at this; ext; omega
                  · intro u _
                    exact ⟨⟨u.1 + ((n - p.1) - i'.1), by omega⟩, by
                      simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false', decide_eq_true_eq, m, i']; omega,
                      by ext; dsimp; omega⟩
                dsimp only [m] at hwf
                simp only [hwf, dite_true]
                congr 1; ext; dsimp [m] at hcf ⊢; rw [hcf]; omega
            have hfront_val := z7 k n p r hr0 b i hi_ge
            rw [hback_val, hfront_val]
            have hmkQ_cast : ∀ {B : Type u} [Ring B] [Algebra k B] {d1 d2 : ℕ} (h : d1 = d2) (x : HochschildChain k B d1), (degenSubmodule k B d2).mkQ (gradedCast k (obj := HochschildChain k B) h x) = gradedCast k (obj := NormHochschild k B) h ((degenSubmodule k B d1).mkQ x) := by
              rintro B _ _ d1 d2 rfl x; rfl
            rw [hmkQ_cast, hmkQ_cast]
          · intro w _ hwne
            by_cases hcond : (∃ j : Fin r.1, ∃ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
                    have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) ∨
                (∃ j : Fin (n + 1 - r.1), ∃ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
                    have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false)
            · rw [hvanish i w hcond, smul_zero]
            · push Not at hcond
              rcases hchar i w (fun j hj => by have h1 := hcond.1 j hj; cases h : w.1 _ <;> simp [h] at h1 ⊢) (fun j hj => by have h2 := hcond.2 j hj; cases h : w.1 _ <;> simp [h] at h2 ⊢) with ⟨hr1', _, _⟩ | ⟨_, _, hw⟩
              · omega
              · exact absurd hw hwne
          · intro h; exact absurd (mem_univ w0) h
      · intro i _ hi
        simp only [mem_filter, mem_univ, true_and, not_le] at hi
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hcond : (∃ j : Fin r.1, ∃ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
                have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) ∨
            (∃ j : Fin (n + 1 - r.1), ∃ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
                have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false)
        · rw [hvanish i w hcond, smul_zero]
        · push Not at hcond
          rcases hchar i w (fun j hj => Bool.eq_false_iff.mpr (hcond.1 j hj)) (fun j hj => by cases h : w.1 _ with | true => rfl | false => exact absurd h (hcond.2 j hj)) with ⟨hr1', _, _⟩ | ⟨_, hi', _⟩
          · omega
          · omega
    · simp only [hr1, hr0, dite_false, add_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases hcond : (∃ j : Fin r.1, ∃ hjne : j.1 ≠ i.1, w.1 ⟨(j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
              have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = true) ∨
          (∃ j : Fin (n + 1 - r.1), ∃ hjne : r.1 + j.1 ≠ i.1, w.1 ⟨(r.1 + j.1 + (n + 1 - i.1)) % (n + 1) - 1, by
              have := p.2; have := j.2; have := r.2; have := i.2; have := Nat.mod_lt (r.1 + j.1 + (n + 1 - i.1)) (by omega : 0 < n + 1); omega⟩ = false)
      · exact (congrArg _ (hvanish i w hcond)).trans (smul_zero _)
      · push Not at hcond
        rcases hchar i w (fun j hj => Bool.eq_false_iff.mpr (hcond.1 j hj)) (fun j hj => by cases h : w.1 _ with | true => rfl | false => exact absurd h (hcond.2 j hj)) with ⟨hr1', _, _⟩ | ⟨hr0', _, _⟩
        · exact absurd hr1' hr1
        · exact absurd hr0' hr0
end ShuffleAndConnesCompat
section HochschildMixedSDR
variable (k : Type u) [CommRing k]
variable (A : Type u) [Ring A] [Algebra k A]
variable (A' : Type u) [Ring A'] [Algebra k A']
noncomputable def z135 (n : ℕ) (p : Fin (n + 1)) : NormHochschild k A p.1 ⊗[k] NormHochschild k A' (n - p.1) →ₗ[k] NormHochschild k (A ⊗[k] A') n :=
  let raw : HochschildChain k A p.1 ⊗[k] HochschildChain k A' (n - p.1) →ₗ[k] NormHochschild k (A ⊗[k] A') n :=
    ((degenSubmodule k (A ⊗[k] A') n).mkQ.comp (z141 k A A' n)).comp ((gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n)).comp (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1)))
  TensorProduct.lift (Submodule.liftQ (degenSubmodule k A p.1) {
        toFun := fun x =>
          Submodule.liftQ (degenSubmodule k A' (n - p.1)) {
              toFun := fun y => raw (x ⊗ₜ[k] y)
              map_add' := fun y1 y2 => by simp [tmul_add, map_add]
              map_smul' := fun c y => by simp [tmul_smul, map_smul] } (by
              intro y hy
              change raw (x ⊗ₜ[k] y) = 0
              have hy' : y ∈ z133 k (z147 k A') 0 (n - p.1) := by
                rwa [z72]
              have hmem : z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (x ⊗ₜ[k] y) ∈ z108 k (z147 k A) (z147 k A') 0 (p.1 + (n - p.1)) :=
                z19 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (z51 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) x hy')
              dsimp only [raw]
              simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              refine z64 k n ?_
              have hcast_mem : ∀ {d1 d2 : ℕ} (hd : d1 = d2) (z : (z147 k A).obj d1 ⊗[k] (z147 k A').obj d1), z ∈ z108 k (z147 k A) (z147 k A') 0 d1 → gradedCast k (obj := fun d => (z147 k A).obj d ⊗[k] (z147 k A').obj d) hd z ∈ z108 k (z147 k A) (z147 k A') 0 d2 := by
                rintro d1 _ rfl z hz; exact hz
              exact hcast_mem (by omega : p.1 + (n - p.1) + 0 = n) _ hmem)
        map_add' := fun x1 x2 => by
          apply Submodule.linearMap_qext (degenSubmodule k A' (n - p.1))
          apply LinearMap.ext; intro y; simp [add_tmul, map_add]
        map_smul' := fun c x => by
          apply Submodule.linearMap_qext (degenSubmodule k A' (n - p.1))
          apply LinearMap.ext; intro y; change raw ((c • x) ⊗ₜ[k] y) = c • raw (x ⊗ₜ[k] y); rw [← TensorProduct.smul_tmul', map_smul] } (by
        intro x hx
        apply Submodule.linearMap_qext (degenSubmodule k A' (n - p.1))
        apply LinearMap.ext; intro y
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.liftQ_apply, Submodule.mkQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hx' : x ∈ z133 k (z147 k A) 0 p.1 := by
          rwa [z72]
        have hmem : z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (x ⊗ₜ[k] y) ∈ z108 k (z147 k A) (z147 k A') 0 (p.1 + (n - p.1)) :=
          z19 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (z70 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) hx' y)
        dsimp only [raw]
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine z64 k n ?_
        have hcast_mem : ∀ {d1 d2 : ℕ} (hd : d1 = d2) (z : (z147 k A).obj d1 ⊗[k] (z147 k A').obj d1), z ∈ z108 k (z147 k A) (z147 k A') 0 d1 → gradedCast k (obj := fun d => (z147 k A).obj d ⊗[k] (z147 k A').obj d) hd z ∈ z108 k (z147 k A) (z147 k A') 0 d2 := by
          rintro d1 _ rfl z hz; exact hz
        exact hcast_mem (by omega : p.1 + (n - p.1) + 0 = n) _ hmem))
lemma z107 (n : ℕ) (p : Fin (n + 1)) (x : HochschildChain k A p.1) (y : HochschildChain k A' (n - p.1)) : z135 k A A' n p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y) = (degenSubmodule k (A ⊗[k] A') n).mkQ (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (x ⊗ₜ[k] y)))) := rfl
noncomputable def z162 (n : ℕ) : (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).obj n →ₗ[k] NormHochschild k (A ⊗[k] A') n where
  toFun x := ∑ p : Fin (n + 1), z135 k A A' n p (x p)
  map_add' x y := by
    change ∑ p : Fin (n + 1), z135 k A A' n p (x p + y p) = _
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun p _ => map_add _ _ _
  map_smul' c x := by
    change ∑ p : Fin (n + 1), z135 k A A' n p (c • x p) = _
    rw [Finset.smul_sum]
    exact sum_congr rfl fun p _ => map_smul _ _ _
lemma z119 (n : ℕ) (x : (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).obj n) : z162 k A A' n x = ∑ p : Fin (n + 1), z135 k A A' n p (x p) := rfl
noncomputable def z151 (n : ℕ) : NormHochschild k (A ⊗[k] A') n →ₗ[k] NormHochschild k (A ⊗[k] A') (n + 1) :=
  Submodule.mapQ (degenSubmodule k (A ⊗[k] A') n) (degenSubmodule k (A ⊗[k] A') (n + 1)) ((z141 k A A' (n + 1)).comp ((z164 k (z147 k A) (z147 k A') 0 n).comp (hochschildSplit k A A' n))) (by
      intro x hx
      refine z64 k (n + 1) ?_
      have hsp := z66 k n hx
      have hle : z108 k (z147 k A) (z147 k A') 0 n ≤ Submodule.comap (z164 k (z147 k A) (z147 k A') 0 n) (z108 k (z147 k A) (z147 k A') 0 (n + 1)) := by
        cases n with
        | zero => simp [z108]
        | succ m =>
          refine iSup_le fun i => ?_
          rintro _ ⟨z, rfl⟩
          exact z95 k (z147 k A) (z147 k A') (m + 1) 0 i z
      exact hle hsp)
lemma z122 (n : ℕ) (x : HochschildChain k (A ⊗[k] A') n) : z151 k A A' n ((degenSubmodule k (A ⊗[k] A') n).mkQ x) = (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ (z141 k A A' (n + 1) (z164 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' n x))) := rfl
lemma z138 (n : ℕ) (x : HochschildChain k (A ⊗[k] A') n) (p : Fin (n + 1)) :
    hochschildAW k A A' n ((degenSubmodule k (A ⊗[k] A') n).mkQ x) p =
      hochschildAWRaw k A A' n p x := rfl
lemma z104 {B : Type u} [Ring B] [Algebra k B] (n : ℕ) (x : HochschildChain k B (n + 1)) :
    normHochschild_b k B n ((degenSubmodule k B (n + 1)).mkQ x) = (degenSubmodule k B n).mkQ (hochschildBoundaryRaw k B n x) := rfl
lemma z17 (p q : ℕ)
    {z : HochschildChain k A p ⊗[k] HochschildChain k A' q}
    (hz : z ∈ z134 k (z147 k A) (z147 k A') 0 p q) :
    TensorProduct.map (degenSubmodule k A p).mkQ (degenSubmodule k A' q).mkQ z = 0 := by
  have hle : z134 k (z147 k A) (z147 k A') 0 p q ≤ LinearMap.ker (TensorProduct.map (degenSubmodule k A p).mkQ (degenSubmodule k A' q).mkQ) := by
    simp only [z134]
    refine sup_le ?_ ?_
    · rintro _ ⟨w, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul x y =>
        let x' : HochschildChain k A p := x.1
        let y' : HochschildChain k A' q := y
        have hx : x' ∈ degenSubmodule k A p := by
          rw [← z72]; exact x.2
        change (degenSubmodule k A p).mkQ x' ⊗ₜ[k] (degenSubmodule k A' q).mkQ y' = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, TensorProduct.zero_tmul]
      | add w1 w2 h1 h2 =>
        rw [map_add]
        exact Submodule.add_mem _ h1 h2
    · rintro _ ⟨w, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul x y =>
        let x' : HochschildChain k A p := x
        let y' : HochschildChain k A' q := y.1
        have hy : y' ∈ degenSubmodule k A' q := by
          rw [← z72]; exact y.2
        change (degenSubmodule k A p).mkQ x' ⊗ₜ[k] (degenSubmodule k A' q).mkQ y' = 0
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hy, TensorProduct.tmul_zero]
      | add w1 w2 h1 h2 =>
        rw [map_add]
        exact Submodule.add_mem _ h1 h2
  exact hle hz
lemma z18 (n : ℕ) (p : Fin (n + 1)) (x : HochschildChain k (A ⊗[k] A') n) :
    hochschildAWRaw k A A' n p x = TensorProduct.map (degenSubmodule k A p.1).mkQ (degenSubmodule k A' (n - p.1)).mkQ (z148 k (z147 k A) (z147 k A') 0 n p (hochschildSplit k A A' n x)) := by
  simp only [hochschildAWRaw, z148, LinearMap.comp_apply, z65, z53]
  generalize hochschildSplit k A A' n x = z
  induction z using TensorProduct.induction_on with
  | zero => erw [map_zero]
  | tmul u v => rfl
  | add z1 z2 h1 h2 => erw [map_add, map_add, map_add, h1, h2]
lemma z40 (n : ℕ) (z : HochschildChain k A (n + 1) ⊗[k] HochschildChain k A' (n + 1)) :
    hochschildBoundaryRaw k (A ⊗[k] A') n (z141 k A A' (n + 1) z) = z141 k A A' n (z154 k (z147 k A) (z147 k A') 0 n z) := by
  rw [hochschildBoundaryRaw, z154, LinearMap.sum_apply]; erw [LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply]; erw [LinearMap.smul_apply, map_smul]
  congr 1
  exact LinearMap.congr_fun (z131 k (A := A) (A' := A') n i) z
lemma z50 (n : ℕ) (x : HochschildChain k (A ⊗[k] A') (n + 1)) :
    hochschildSplit k A A' n (hochschildBoundaryRaw k (A ⊗[k] A') n x) = z154 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' (n + 1) x) := by
  rw [hochschildBoundaryRaw, z154, LinearMap.sum_apply]; erw [LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply]; erw [LinearMap.smul_apply, map_smul]
  congr 1
  exact LinearMap.congr_fun (z130 k (A := A) (A' := A') n i) x
lemma z61 {B : Type u} [Ring B] [Algebra k B] {d1 d2 : ℕ} (h : d1 = d2) (x : HochschildChain k B d1) : (degenSubmodule k B d2).mkQ (gradedCast k (obj := HochschildChain k B) h x) = gradedCast k (obj := NormHochschild k B) h ((degenSubmodule k B d1).mkQ x) := by
  subst h; rfl
noncomputable def z128 (M N : PreMixedComplex k) (n : ℕ) (p : Fin (n + 1)) : M.obj p.1 ⊗[k] N.obj (n - p.1) →ₗ[k] (tensorMixed k M N).obj n where
  toFun z r :=
    if hr : r = p then TensorProduct.map (gradedCast k (obj := M.obj) (congrArg Fin.val hr.symm)) (gradedCast k (obj := N.obj) (by rw [hr])) z
    else 0
  map_add' z1 z2 := by
    funext r
    show (if hr : r = p then _ else (0 : M.obj r.1 ⊗[k] N.obj (n - r.1))) = (if hr : r = p then _ else (0 : M.obj r.1 ⊗[k] N.obj (n - r.1))) + (if hr : r = p then _ else (0 : M.obj r.1 ⊗[k] N.obj (n - r.1)))
    split_ifs <;> simp [map_add]
  map_smul' c z := by
    funext r
    show (if hr : r = p then _ else (0 : M.obj r.1 ⊗[k] N.obj (n - r.1))) =
      c • (if hr : r = p then _ else (0 : M.obj r.1 ⊗[k] N.obj (n - r.1)))
    split_ifs <;> simp [map_smul]
lemma z143 {M N : PreMixedComplex k} {P : Type u} [AddCommGroup P] [Module k P]
    {n : ℕ} (f g : (tensorMixed k M N).obj n →ₗ[k] P)
    (h : ∀ (p : Fin (n + 1)) (x : M.obj p.1) (y : N.obj (n - p.1)), f (z128 k M N n p (x ⊗ₜ[k] y)) = g (z128 k M N n p (x ⊗ₜ[k] y))) :
    f = g := by
  apply LinearMap.ext; intro v
  have hv : v = ∑ p : Fin (n + 1), z128 k M N n p (v p) := by
    funext r
    erw [Finset.sum_apply]
    rw [Finset.sum_eq_single r]
    · change v r = if hr : r = r then
        TensorProduct.map (gradedCast k (obj := M.obj) (congrArg Fin.val hr.symm)) (gradedCast k (obj := N.obj) (by rw [hr])) (v r)
        else 0
      simp [gradedCast]
    · intro p _ hpr
      change (if hr : r = p then _ else (0 : M.obj r.1 ⊗[k] N.obj (n - r.1))) = 0
      rw [dif_neg (Ne.symm hpr)]
    · intro hr; exact absurd (mem_univ r) hr
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun p _ => ?_
  have hfg : f.comp (z128 k M N n p) = g.comp (z128 k M N n p) :=
    TensorProduct.ext' (h p)
  exact LinearMap.congr_fun hfg (v p)
lemma z113 (n : ℕ) (p : Fin (n + 1)) (z : (normHochschildMixed k A).obj p.1 ⊗[k] (normHochschildMixed k A').obj (n - p.1)) : z162 k A A' n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') n p z) = z135 k A A' n p z := by
  rw [z119, Finset.sum_eq_single p]
  · have h : (if hr : p = p then TensorProduct.map (gradedCast k (obj := (normHochschildMixed k A).obj) (congrArg Fin.val hr.symm)) (gradedCast k (obj := (normHochschildMixed k A').obj) (by rw [hr])) z else 0) = z := by
      rw [dif_pos rfl]; simp only [gradedCast, TensorProduct.map_id, LinearMap.id_apply]
    exact congrArg (z135 k A A' n p) h
  · intro q _ hq
    change z135 k A A' n q (if hr : q = p then _ else (0 : NormHochschild k A q.1 ⊗[k] NormHochschild k A' (n - q.1))) = 0
    erw [dif_neg hq, map_zero]
  · intro hp; exact absurd (mem_univ p) hp
private lemma z136 {B : Type u} [Ring B] [Algebra k B] {d1 d2 d3 : ℕ} (h1 : d1 = d2) (h2 : d2 + 1 = d3) (h3 : d1 + 1 = d3) (x : NormHochschild k B d1) : gradedCast k (obj := NormHochschild k B) h2 (normHochschild_B k B d2 (gradedCast k (obj := NormHochschild k B) h1 x)) = gradedCast k (obj := NormHochschild k B) h3 (normHochschild_B k B d1 x) := by
  subst h1; rfl
private lemma z33 (n : ℕ) (p : Fin (n + 1)) (r : Fin (n + 2)) (x : HochschildChain k A p.1) (y : HochschildChain k A' (n - p.1)) : (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).B n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') n p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y)) r = (if h : r.1 = p.1 + 1 then TensorProduct.map (gradedCast k (obj := NormHochschild k A) h.symm) (gradedCast k (obj := NormHochschild k A') (by omega : n - p.1 = n + 1 - r.1)) (normHochschild_B k A p.1 ((degenSubmodule k A p.1).mkQ x) ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y)
    else 0) + (if h : r.1 = p.1 then ((-1 : k) ^ p.1) • TensorProduct.map (gradedCast k (obj := NormHochschild k A) h.symm) (gradedCast k (obj := NormHochschild k A') (by omega : n - p.1 + 1 = n + 1 - r.1)) ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] normHochschild_B k A' (n - p.1) ((degenSubmodule k A' (n - p.1)).mkQ y))
    else 0) := by
  dsimp only [tensorMixed, LinearMap.coe_mk, AddHom.coe_mk, normHochschildMixed]
  refine congrArg₂ (fun u v : NormHochschild k A r.1 ⊗[k] NormHochschild k A' (n + 1 - r.1) => u + v) ?_ ?_
  · by_cases h : r.1 = p.1 + 1
    · have hpos : 0 < r.1 := by omega
      have heq : (⟨r.1 - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by dsimp; omega)
      rw [dif_pos hpos, dif_pos h]
      change (TensorProduct.map _ _) (if hr : (⟨r.1 - 1, _⟩ : Fin (n + 1)) = p then _ else 0) = _
      rw [dif_pos heq]
      erw [map_tmul, map_tmul, LinearMap.comp_apply]
      congr 1
      · exact z136 k (by omega : p.1 = r.1 - 1) (by omega : r.1 - 1 + 1 = r.1) h.symm _
      · exact z118 k (by omega : n - p.1 = n - (r.1 - 1)) (by omega : n - (r.1 - 1) = n + 1 - r.1) _
    · by_cases hpos : 0 < r.1
      · have hne : (⟨r.1 - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun hc =>
          h (by have := congrArg Fin.val hc; dsimp at this; omega)
        rw [dif_pos hpos, dif_neg h]
        change (TensorProduct.map _ _) (if hr : (⟨r.1 - 1, _⟩ : Fin (n + 1)) = p then _ else 0) = 0
        rw [dif_neg hne, map_zero]
      · rw [dif_neg hpos, dif_neg h]
  · by_cases h : r.1 = p.1
    · have hlt : r.1 < n + 1 := by omega
      have heq : (⟨r.1, by omega⟩ : Fin (n + 1)) = p := Fin.ext h
      rw [dif_pos hlt, dif_pos h]
      change ((-1 : k) ^ r.1) • (TensorProduct.map _ _) (if hr : (⟨r.1, _⟩ : Fin (n + 1)) = p then _ else 0) = _
      rw [dif_pos heq]
      erw [map_tmul, map_tmul]
      change ((-1 : k) ^ r.1) • (gradedCast k (obj := NormHochschild k A) (by omega : p.1 = r.1) ((degenSubmodule k A p.1).mkQ x) ⊗ₜ[k] gradedCast k (obj := NormHochschild k A') (by omega : n - r.1 + 1 = n + 1 - r.1) (normHochschild_B k A' (n - r.1) (gradedCast k (obj := NormHochschild k A') (by omega : n - p.1 = n - r.1) ((degenSubmodule k A' (n - p.1)).mkQ y)))) = _
      have hsign : (-1 : k) ^ r.1 = (-1 : k) ^ p.1 := by rw [h]
      rw [hsign]
      congr 1; congr 1
      exact z136 k (by omega : n - p.1 = n - r.1) (by omega : n - r.1 + 1 = n + 1 - r.1) (by omega : n - p.1 + 1 = n + 1 - r.1) _
    · by_cases hlt : r.1 < n + 1
      · have hne : (⟨r.1, by omega⟩ : Fin (n + 1)) ≠ p := fun hc => h (congrArg Fin.val hc)
        rw [dif_pos hlt, dif_neg h]
        change ((-1 : k) ^ r.1) • (TensorProduct.map _ _) (if hr : (⟨r.1, _⟩ : Fin (n + 1)) = p then _ else 0) = 0
        rw [dif_neg hne, map_zero, smul_zero]
      · rw [dif_neg hlt, dif_neg h]
private lemma z76 (n : ℕ) : (hochschildAW k A A' (n + 1)).comp ((normHochschildMixed k (A ⊗[k] A')).B n |>.comp (z162 k A A' n)) = (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).B n := by
  refine z143 k _ _ fun p xbar ybar => ?_
  obtain ⟨x, rfl⟩ := (degenSubmodule k A p.1).mkQ_surjective xbar
  obtain ⟨y, rfl⟩ := (degenSubmodule k A' (n - p.1)).mkQ_surjective ybar
  funext r
  change hochschildAW k A A' (n + 1) ((normHochschildMixed k (A ⊗[k] A')).B n (z162 k A A' n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') n p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y)))) r = _
  erw [z113, z107, z33]
  let F : HochschildChain k A p.1 ⊗[k] HochschildChain k A' (n - p.1) →ₗ[k] NormHochschild k A r.1 ⊗[k] NormHochschild k A' (n + 1 - r.1) :=
    (hochschildAWRaw k A A' (n + 1) r).comp ((connesBoundaryRaw k (A ⊗[k] A') n).comp ((z141 k A A' n).comp ((gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n)).comp (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1)))))
  change F (x ⊗ₜ[k] y) = _
  induction x using PiTensorProduct.induction_on with
  | add x1 x2 hx1 hx2 =>
    rw [add_tmul, map_add, hx1, hx2]
    by_cases h1 : r.1 = p.1 + 1 <;> by_cases h2 : r.1 = p.1
    · omega
    · simp [h1, map_add, add_tmul]
    · simp [h2, map_add, add_tmul, smul_add]
    · simp [h1, h2]
  | smul_tprod c1 a =>
    induction y using PiTensorProduct.induction_on with
    | add y1 y2 hy1 hy2 =>
      rw [tmul_add, map_add, hy1, hy2]
      by_cases h1 : r.1 = p.1 + 1 <;> by_cases h2 : r.1 = p.1
      · omega
      · simp [h1, map_add, tmul_add]
      · simp [h2, map_add, tmul_add, smul_add]
      · simp [h1, h2]
    | smul_tprod c2 b =>
      rw [← TensorProduct.smul_tmul', tmul_smul, map_smul, map_smul]
      change c1 • c2 • hochschildAWRaw k A A' (n + 1) r (connesBoundaryRaw k (A ⊗[k] A') n (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (tprod k a ⊗ₜ[k] tprod k b))))) = _
      rw [z38 k n p r a b]
      by_cases h1 : r.1 = p.1 + 1 <;> by_cases h2 : r.1 = p.1
      · omega
      · rw [dif_pos h1, dif_neg h2, dif_pos h1, dif_neg h2, add_zero, add_zero]
        simp only [map_smul, TensorProduct.smul_tmul', tmul_smul, map_tmul, smul_smul]
        rw [mul_comm c1 c2]
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, zero_add, zero_add]
        simp only [map_smul, TensorProduct.smul_tmul', tmul_smul, map_tmul, smul_smul]
        congr 1; ac_rfl
      · simp [h1, h2]
private lemma z52 (n : ℕ) : ((normHochschildMixed k (A ⊗[k] A')).B (n + 2)).comp ((z151 k A A' (n + 1)).comp (((normHochschildMixed k (A ⊗[k] A')).B n).comp (z162 k A A' n))) = 0 := by
  refine z143 k _ _ fun p xbar ybar => ?_
  obtain ⟨x, rfl⟩ := (degenSubmodule k A p.1).mkQ_surjective xbar
  obtain ⟨y, rfl⟩ := (degenSubmodule k A' (n - p.1)).mkQ_surjective ybar
  change (normHochschildMixed k (A ⊗[k] A')).B (n + 2) (z151 k A A' (n + 1) ((normHochschildMixed k (A ⊗[k] A')).B n (z162 k A A' n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') n p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y))))) = 0
  erw [z113, z107]
  let G : HochschildChain k A p.1 ⊗[k] HochschildChain k A' (n - p.1) →ₗ[k] HochschildChain k (A ⊗[k] A') (n + 2 + 1) :=
    (connesBoundaryRaw k (A ⊗[k] A') (n + 2)).comp ((z141 k A A' (n + 1 + 1)).comp ((z164 k (z147 k A) (z147 k A') 0 (n + 1)).comp ((hochschildSplit k A A' (n + 1)).comp ((connesBoundaryRaw k (A ⊗[k] A') n).comp ((z141 k A A' n).comp ((gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n)).comp (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1))))))))
  change (degenSubmodule k (A ⊗[k] A') (n + 2 + 1)).mkQ (G (x ⊗ₜ[k] y)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  induction x using PiTensorProduct.induction_on with
  | add x1 x2 hx1 hx2 =>
    rw [add_tmul, map_add]
    exact Submodule.add_mem _ hx1 hx2
  | smul_tprod c1 a =>
    induction y using PiTensorProduct.induction_on with
    | add y1 y2 hy1 hy2 =>
      rw [tmul_add, map_add]
      exact Submodule.add_mem _ hy1 hy2
    | smul_tprod c2 b =>
      rw [← TensorProduct.smul_tmul', tmul_smul, map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (z0 k n p a b))
private lemma z68 (n : ℕ) (p : Fin (n + 1)) (z : HochschildChain k A p.1 ⊗[k] HochschildChain k A' (n - p.1)) : z135 k A A' n p (TensorProduct.map (degenSubmodule k A p.1).mkQ (degenSubmodule k A' (n - p.1)).mkQ z) = (degenSubmodule k (A ⊗[k] A') n).mkQ (z141 k A A' n (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) z))) := by
  have hlin : (z135 k A A' n p).comp (TensorProduct.map (degenSubmodule k A p.1).mkQ (degenSubmodule k A' (n - p.1)).mkQ) = ((degenSubmodule k (A ⊗[k] A') n).mkQ.comp (z141 k A A' n)).comp ((gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n)).comp (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1))) :=
    TensorProduct.ext' (z107 k A A' n p)
  exact LinearMap.congr_fun hlin z
private lemma z24 (n : ℕ) : (LinearMap.id : NormHochschild k (A ⊗[k] A') (n + 1) →ₗ[k] NormHochschild k (A ⊗[k] A') (n + 1)) - (z162 k A A' (n + 1)).comp (hochschildAW k A A' (n + 1)) = (normHochschild_b k (A ⊗[k] A') (n + 1)).comp (z151 k A A' (n + 1)) + (z151 k A A' n).comp (normHochschild_b k (A ⊗[k] A') n) := by
  apply Submodule.linearMap_qext (degenSubmodule k (A ⊗[k] A') (n + 1))
  apply LinearMap.ext; intro x
  change (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x - z162 k A A' (n + 1) (hochschildAW k A A' (n + 1) ((degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x)) =
    normHochschild_b k (A ⊗[k] A') (n + 1) (z151 k A A' (n + 1) ((degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x)) + z151 k A A' n (normHochschild_b k (A ⊗[k] A') n ((degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x))
  have hr1 : normHochschild_b k (A ⊗[k] A') (n + 1) (z151 k A A' (n + 1) ((degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x)) = (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ (z141 k A A' (n + 1) (z154 k (z147 k A) (z147 k A') 0 (n + 1) (z164 k (z147 k A) (z147 k A') 0 (n + 1) (hochschildSplit k A A' (n + 1) x)))) := by
    rw [z122, z104]
    exact congrArg (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ (z40 k A A' (n + 1) _)
  have hr2 : z151 k A A' n (normHochschild_b k (A ⊗[k] A') n ((degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x)) = (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ (z141 k A A' (n + 1) (z164 k (z147 k A) (z147 k A') 0 n (z154 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' (n + 1) x)))) := by
    rw [z104, z122]
    exact congrArg (fun z => (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ (z141 k A A' (n + 1) (z164 k (z147 k A) (z147 k A') 0 n z))) (z50 k A A' n x)
  have hlhs : z162 k A A' (n + 1) (hochschildAW k A A' (n + 1) ((degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ x)) = (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ (z141 k A A' (n + 1) (∑ p : Fin (n + 2), gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n + 1 - p.1) + 0 = n + 1) (z166 k (z147 k A) (z147 k A') 0 p.1 (n + 1 - p.1) (z148 k (z147 k A) (z147 k A') 0 (n + 1) p (hochschildSplit k A A' (n + 1) x))))) := by
    rw [z119, map_sum, map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [z138, z18]
    exact z68 k A A' (n + 1) p _
  rw [hlhs, hr1, hr2, ← map_sub, ← map_add]
  apply congrArg (degenSubmodule k (A ⊗[k] A') (n + 1)).mkQ
  have hhm : x = z141 k A A' (n + 1) (hochschildSplit k A A' (n + 1) x) :=
    (LinearMap.congr_fun (z55 k (A := A) (A' := A') (n + 1)) x).symm
  let z : (z147 k A).obj (n + 1 + 0) ⊗[k] (z147 k A').obj (n + 1 + 0) :=
    hochschildSplit k A A' (n + 1) x
  have hht := z94 k (z147 k A) (z147 k A') n 0 z
  rw [z124, z124] at hht
  calc
    x - z141 k A A' (n + 1) _ = z141 k A A' (n + 1) (hochschildSplit k A A' (n + 1) x) - z141 k A A' (n + 1) _ := by rw [← hhm]; rfl
    _ = z141 k A A' (n + 1) (_ - _) := (map_sub _ _ _).symm
    _ = z141 k A A' (n + 1) (_ + _) := congrArg (z141 k A A' (n + 1)) hht
    _ = _ := map_add _ _ _
private lemma z98 {p q1 q2 n : ℕ} (hq : q1 = q2) (hn1 : p + q1 + 0 = n) (hn2 : p + q2 + 0 = n) (x : HochschildChain k A p) (y : HochschildChain k A' q1) : gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) hn2 (z166 k (z147 k A) (z147 k A') 0 p q2 (x ⊗ₜ[k] gradedCast k (obj := HochschildChain k A') hq y)) = gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) hn1 (z166 k (z147 k A) (z147 k A') 0 p q1 (x ⊗ₜ[k] y)) := by
  subst hq; rfl
private lemma z54 {p q1 q2 r n : ℕ} (hq : q1 = q2) (hr1 : r = q1 + 1) (hr2 : r = q2 + 1) (hn1 : p + q1 + 0 = n) (hn2 : p + q2 + 0 = n) (x : HochschildChain k A p) (y : HochschildChain k A' r) : gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) hn2 (z166 k (z147 k A) (z147 k A') 0 p q2 (x ⊗ₜ[k] z169 k (z147 k A') 0 q2 (gradedCast k (obj := HochschildChain k A') hr2 y))) = gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) hn1 (z166 k (z147 k A) (z147 k A') 0 p q1 (x ⊗ₜ[k] z169 k (z147 k A') 0 q1 (gradedCast k (obj := HochschildChain k A') hr1 y))) := by
  subst hq; rfl
private lemma z59 (n : ℕ) : ((normHochschildMixed k (A ⊗[k] A')).b n).comp (z162 k A A' (n + 1)) = (z162 k A A' n).comp ((tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).b n) := by
  refine z143 k _ _ fun p xbar ybar => ?_
  obtain ⟨x, rfl⟩ := (degenSubmodule k A p.1).mkQ_surjective xbar
  obtain ⟨y, rfl⟩ := (degenSubmodule k A' (n + 1 - p.1)).mkQ_surjective ybar
  change normHochschild_b k (A ⊗[k] A') n (z162 k A A' (n + 1) (z128 k (normHochschildMixed k A) (normHochschildMixed k A') (n + 1) p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n + 1 - p.1)).mkQ y))) = z162 k A A' n ((tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).b n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') (n + 1) p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n + 1 - p.1)).mkQ y)))
  erw [z113, z107, z104, z40]
  have hbd := z67 k (z147 k A) (z147 k A') n 0 p.1 (n + 1 - p.1) (by omega) x y
  erw [hbd]
  rw [z119]
  have hsplit_rhs : (∑ r : Fin (n + 1), z135 k A A' n r (((tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).b n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') (n + 1) p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n + 1 - p.1)).mkQ y))) r)) = (if hp : 0 < p.1 then z135 k A A' n ⟨p.1 - 1, by omega⟩ (normHochschild_b k A (p.1 - 1) (gradedCast k (obj := NormHochschild k A) (by omega : p.1 = p.1 - 1 + 1) ((degenSubmodule k A p.1).mkQ x)) ⊗ₜ[k] gradedCast k (obj := NormHochschild k A') (by omega : n + 1 - p.1 = n - (p.1 - 1)) ((degenSubmodule k A' (n + 1 - p.1)).mkQ y))
      else 0) + (if hq : 0 < n + 1 - p.1 then ((-1 : k) ^ p.1) • z135 k A A' n ⟨p.1, by omega⟩ ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] normHochschild_b k A' (n - p.1) (gradedCast k (obj := NormHochschild k A') (by omega) ((degenSubmodule k A' (n + 1 - p.1)).mkQ y)))
      else 0) := by
    have hterm : ∀ r : Fin (n + 1), ((tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).b n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') (n + 1) p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n + 1 - p.1)).mkQ y))) r = (TensorProduct.map (normHochschild_b k A r.1) (gradedCast k (obj := NormHochschild k A') (by omega : n + 1 - (r.1 + 1) = n - r.1))) (if hr : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) = p then TensorProduct.map (gradedCast k (obj := NormHochschild k A) (congrArg Fin.val hr.symm)) (gradedCast k (obj := NormHochschild k A') (by have := congrArg Fin.val hr; dsimp at this; omega)) ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n + 1 - p.1)).mkQ y)
          else 0) + ((-1 : k) ^ r.1) • (TensorProduct.map LinearMap.id ((normHochschild_b k A' (n - r.1)).comp (gradedCast k (obj := NormHochschild k A') (by omega : n + 1 - r.1 = n - r.1 + 1))))
          (if hr : (⟨r.1, by omega⟩ : Fin (n + 2)) = p then TensorProduct.map (gradedCast k (obj := NormHochschild k A) (congrArg Fin.val hr.symm)) (gradedCast k (obj := NormHochschild k A') (by have := congrArg Fin.val hr; dsimp at this; omega)) ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n + 1 - p.1)).mkQ y)
          else 0) := fun _ => rfl
    simp_rw [hterm, map_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hp : 0 < p.1
      · simp only [hp, dite_true]
        rw [Finset.sum_eq_single ⟨p.1 - 1, by omega⟩]
        · have hpeq : (⟨(⟨p.1 - 1, by omega⟩ : Fin (n + 1)).1 + 1, by omega⟩ : Fin (n + 2)) = p :=
            Fin.ext (by dsimp; omega)
          simp only [hpeq, dite_true, map_tmul]
          congr 1; congr 1
          exact z118 k (by omega : n + 1 - p.1 = n + 1 - (p.1 - 1 + 1)) (by omega : n + 1 - (p.1 - 1 + 1) = n - (p.1 - 1)) _
        · intro r _ hr
          have hne : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun hc =>
            hr (Fin.ext (by have := congrArg Fin.val hc; dsimp at this ⊢; omega))
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      · simp only [hp, dite_false]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun hc => by
          have := congrArg Fin.val hc; dsimp at this; omega
        simp [hne]
    · by_cases hq : 0 < n + 1 - p.1
      · simp only [hq, dite_true]
        rw [Finset.sum_eq_single ⟨p.1, by omega⟩]
        · have hpeq : (⟨(⟨p.1, by omega⟩ : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) = p :=
            Fin.ext rfl
          simp only [hpeq, dite_true, map_smul, map_tmul, LinearMap.id_apply, LinearMap.comp_apply, z124]
        · intro r _ hr
          have hne : (⟨r.1, by omega⟩ : Fin (n + 2)) ≠ p := fun hc =>
            hr (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      · simp only [hq, dite_false]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : (⟨r.1, by omega⟩ : Fin (n + 2)) ≠ p := fun hc => by
          have := congrArg Fin.val hc; dsimp at this; omega
        simp [hne]
  rw [hsplit_rhs]
  erw [map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hp : 0 < p.1
    · rw [dif_pos hp, dif_pos hp, ← z61, ← z61, z104, z107, z15]
      exact congrArg (fun z => (degenSubmodule k (A ⊗[k] A') n).mkQ (z141 k A A' n z)) (z98 k A A' (by omega : n + 1 - p.1 = n - (p.1 - 1)) (by omega) (by omega) _ y).symm
    · rw [dif_neg hp, dif_neg hp]
      change (degenSubmodule k (A ⊗[k] A') n).mkQ (z141 k A A' n 0) = 0
      rw [map_zero, map_zero]
  · by_cases hq : 0 < n + 1 - p.1
    · rw [dif_pos hq, dif_pos hq, ← z61, z104, z107, z15]
      erw [map_smul, ← Submodule.mkQ_apply, map_smul]
      exact congrArg (fun z => ((-1 : k) ^ p.1) • (degenSubmodule k (A ⊗[k] A') n).mkQ (z141 k A A' n z)) (z54 k A A' (by omega : n + 1 - p.1 - 1 = n - p.1) (by omega) (by omega) (by omega) (by omega) x y).symm
    · rw [dif_neg hq, dif_neg hq]
      change (degenSubmodule k (A ⊗[k] A') n).mkQ (z141 k A A' n 0) = 0
      rw [map_zero, map_zero]
private lemma z56 (n : ℕ) : ((tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).b n).comp (hochschildAW k A A' (n + 1)) = (hochschildAW k A A' n).comp ((normHochschildMixed k (A ⊗[k] A')).b n) := by
  apply Submodule.linearMap_qext (degenSubmodule k (A ⊗[k] A') (n + 1))
  apply LinearMap.ext; intro x
  funext p
  change TensorProduct.map (normHochschild_b k A p.1) (gradedCast k (obj := NormHochschild k A') (by omega : n + 1 - (p.1 + 1) = n - p.1)) (hochschildAWRaw k A A' (n + 1) ⟨p.1 + 1, by omega⟩ x) + ((-1 : k) ^ p.1) • TensorProduct.map LinearMap.id ((normHochschild_b k A' (n - p.1)).comp (gradedCast k (obj := NormHochschild k A') (by omega : n + 1 - p.1 = n - p.1 + 1))) (hochschildAWRaw k A A' (n + 1) ⟨p.1, by omega⟩ x) =
    hochschildAWRaw k A A' n p (hochschildBoundaryRaw k (A ⊗[k] A') n x)
  simp only [z18, z50]
  have hlaw := z80 k (z147 k A) (z147 k A') 0 n p (hochschildSplit k A A' (n + 1) x)
  have hlaw_mkQ := congrArg (TensorProduct.map (degenSubmodule k A p.1).mkQ (degenSubmodule k A' (n - p.1)).mkQ) hlaw
  erw [map_add, map_smul] at hlaw_mkQ
  erw [hlaw_mkQ]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [z18]
    generalize z148 k (z147 k A) (z147 k A') 0 (n + 1) ⟨p.1 + 1, by omega⟩ (hochschildSplit k A A' (n + 1) x) = z
    induction z using TensorProduct.induction_on with
    | zero => repeat erw [map_zero]
    | tmul u v =>
      erw [map_tmul, map_tmul, LinearMap.comp_apply, z104, ← z61, z15]
      rfl
    | add z1 z2 h1 h2 =>
      repeat erw [map_add]
      rw [h1, h2]
  · congr 1
    generalize z148 k (z147 k A) (z147 k A') 0 (n + 1) ⟨p.1, by omega⟩ (hochschildSplit k A A' (n + 1) x) = z
    induction z using TensorProduct.induction_on with
    | zero => repeat erw [map_zero]
    | tmul u v =>
      erw [map_tmul, map_tmul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, z104, ← z61, z15]
      rfl
    | add z1 z2 h1 h2 =>
      repeat erw [map_add]
      rw [h1, h2]
private lemma z90 (n : ℕ) : (hochschildAW k A A' n).comp (z162 k A A' n) = LinearMap.id := by
  refine z143 k _ _ fun p xbar ybar => ?_
  obtain ⟨x, rfl⟩ := (degenSubmodule k A p.1).mkQ_surjective xbar
  obtain ⟨y, rfl⟩ := (degenSubmodule k A' (n - p.1)).mkQ_surjective ybar
  funext r
  change hochschildAW k A A' n (z162 k A A' n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') n p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y))) r = _
  erw [z113, z107, z138, z18]
  have hsp := LinearMap.congr_fun (z58 k (A := A) (A' := A') n) (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (x ⊗ₜ[k] y)))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsp
  rw [hsp]
  have hrel := z29 k (z147 k A) (z147 k A') n 0 p.1 (n - p.1) (by omega) r x y
  have hzero := z17 k A A' r.1 (n - r.1) hrel
  erw [map_sub, sub_eq_zero] at hzero
  erw [hzero]
  by_cases hrp : r = p
  · subst hrp
    erw [dif_pos rfl, map_tmul]
    change _ = if hr : r = r then TensorProduct.map (gradedCast k (obj := (normHochschildMixed k A).obj) (congrArg Fin.val hr.symm)) (gradedCast k (obj := (normHochschildMixed k A').obj) (by rw [hr])) ((degenSubmodule k A r.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - r.1)).mkQ y)
      else 0
    rw [dif_pos rfl]
    simp only [gradedCast, TensorProduct.map_id, LinearMap.id_apply]; rfl
  · have hne : r.1 ≠ p.1 := fun h => hrp (Fin.ext h)
    erw [dif_neg hne, map_zero]
    change 0 = if hr : r = p then _ else (0 : (normHochschildMixed k A).obj r.1 ⊗[k] (normHochschildMixed k A').obj (n - r.1))
    rw [dif_neg hrp]
private lemma z22 : (LinearMap.id : NormHochschild k (A ⊗[k] A') 0 →ₗ[k] NormHochschild k (A ⊗[k] A') 0) - (z162 k A A' 0).comp (hochschildAW k A A' 0) = (normHochschild_b k (A ⊗[k] A') 0).comp (z151 k A A' 0) := by
  apply Submodule.linearMap_qext (degenSubmodule k (A ⊗[k] A') 0)
  apply LinearMap.ext; intro x
  change (degenSubmodule k (A ⊗[k] A') 0).mkQ x - z162 k A A' 0 (hochschildAW k A A' 0 ((degenSubmodule k (A ⊗[k] A') 0).mkQ x)) =
    normHochschild_b k (A ⊗[k] A') 0 (z151 k A A' 0 ((degenSubmodule k (A ⊗[k] A') 0).mkQ x))
  rw [z119, Fin.sum_univ_one]
  change (degenSubmodule k (A ⊗[k] A') 0).mkQ x - z135 k A A' 0 0 (hochschildAWRaw k A A' 0 0 x) =
    normHochschild_b k (A ⊗[k] A') 0 (z151 k A A' 0 ((degenSubmodule k (A ⊗[k] A') 0).mkQ x))
  rw [z18]
  have haw0 : z148 k (z147 k A) (z147 k A') 0 0 0 (hochschildSplit k A A' 0 x) = hochschildSplit k A A' 0 x := by
    simp only [z148, z127, z120, TensorProduct.map_id]; rfl
  rw [haw0]
  have hsp : z135 k A A' 0 0 (TensorProduct.map (degenSubmodule k A 0).mkQ (degenSubmodule k A' 0).mkQ (hochschildSplit k A A' 0 x)) = (degenSubmodule k (A ⊗[k] A') 0).mkQ x := by
    have hgen : ∀ z : HochschildChain k A 0 ⊗[k] HochschildChain k A' 0, z135 k A A' 0 0 (TensorProduct.map (degenSubmodule k A 0).mkQ (degenSubmodule k A' 0).mkQ z) = (degenSubmodule k (A ⊗[k] A') 0).mkQ (z141 k A A' 0 z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        rw [map_tmul]
        change z135 k A A' 0 0 ((degenSubmodule k A (0 : Fin 1).1).mkQ u ⊗ₜ[k] (degenSubmodule k A' (0 - (0 : Fin 1).1)).mkQ v) = _
        rw [z107]
        change (degenSubmodule k (A ⊗[k] A') 0).mkQ (z141 k A A' 0 (z166 k (z147 k A) (z147 k A') 0 0 0 (u ⊗ₜ[k] v))) = _
        simp only [z166, LinearMap.id_apply]; rfl
      | add z1 z2 h1 h2 => simp [map_add, h1, h2]
    rw [hgen]
    have hm := LinearMap.congr_fun (z55 k (A := A) (A' := A') 0) x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hm
    rw [hm]
  change (degenSubmodule k (A ⊗[k] A') 0).mkQ x - z135 k A A' 0 0 (TensorProduct.map (degenSubmodule k A 0).mkQ (degenSubmodule k A' 0).mkQ (hochschildSplit k A A' 0 x)) = _
  rw [hsp, sub_self, z122, z164]
  erw [LinearMap.zero_apply, map_zero]
private lemma z93 (n : ℕ) : (hochschildAW k A A' (n + 1)).comp (z151 k A A' n) = 0 := by
  apply Submodule.linearMap_qext (degenSubmodule k (A ⊗[k] A') n)
  apply LinearMap.ext; intro x
  funext p
  change hochschildAWRaw k A A' (n + 1) p (z141 k A A' (n + 1) (z164 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' n x))) = 0
  rw [z18]
  have hsp : hochschildSplit k A A' (n + 1) (z141 k A A' (n + 1) (z164 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' n x))) = z164 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' n x) :=
    LinearMap.congr_fun (z58 k (A := A) (A' := A') (n + 1)) _
  rw [hsp]
  have hmem := z25 k (z147 k A) (z147 k A') n 0 p (hochschildSplit k A A' n x)
  exact z17 k A A' p.1 (n + 1 - p.1) hmem
private lemma z85 (n : ℕ) : (z151 k A A' n).comp (z162 k A A' n) = 0 := by
  refine z143 k _ _ fun p xbar ybar => ?_
  obtain ⟨x, rfl⟩ := (degenSubmodule k A p.1).mkQ_surjective xbar
  obtain ⟨y, rfl⟩ := (degenSubmodule k A' (n - p.1)).mkQ_surjective ybar
  change z151 k A A' n (z162 k A A' n (z128 k (normHochschildMixed k A) (normHochschildMixed k A') n p ((degenSubmodule k A p.1).mkQ x ⊗ₜ[k] (degenSubmodule k A' (n - p.1)).mkQ y))) = 0
  erw [z113, z107, z122, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsp := LinearMap.congr_fun (z58 k (A := A) (A' := A') n) (gradedCast k (obj := fun d => HochschildChain k A d ⊗[k] HochschildChain k A' d) (by omega : p.1 + (n - p.1) + 0 = n) (z166 k (z147 k A) (z147 k A') 0 p.1 (n - p.1) (x ⊗ₜ[k] y)))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsp
  rw [hsp]
  refine z64 k (n + 1) ?_
  exact z42 k (z147 k A) (z147 k A') n 0 p.1 (n - p.1) (by omega) x y
private lemma z88 (n : ℕ) : (z151 k A A' (n + 1)).comp (z151 k A A' n) = 0 := by
  apply Submodule.linearMap_qext (degenSubmodule k (A ⊗[k] A') n)
  apply LinearMap.ext; intro x
  change z151 k A A' (n + 1) (z151 k A A' n ((degenSubmodule k (A ⊗[k] A') n).mkQ x)) = 0
  rw [z122, z122, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsp : hochschildSplit k A A' (n + 1) (z141 k A A' (n + 1) (z164 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' n x))) = z164 k (z147 k A) (z147 k A') 0 n (hochschildSplit k A A' n x) :=
    LinearMap.congr_fun (z58 k (A := A) (A' := A') (n + 1)) _
  rw [hsp]
  refine z64 k (n + 2) ?_
  exact z35 k (z147 k A) (z147 k A') n 0 (hochschildSplit k A A' n x)
noncomputable def hochschildMixedSDR : z171 (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')) (normHochschildMixed k (A ⊗[k] A')) where
  i := z162 k A A'
  p := hochschildAW k A A'
  h := z151 k A A'
  b_sq_R := z114 k
  B_sq_R := z110 k
  bB_zero_R := z89 k
  bB_anti_R := z91 k
  i_chain := z59 k A A'
  p_chain := z56 k A A'
  p_i := z90 k A A'
  homotopy_zero := z22 k A A'
  homotopy_succ := z24 k A A'
  p_h := z93 k A A'
  h_i := z85 k A A'
  h_h := z88 k A A'
  p_B_i := z76 k A A'
  B_h_B_i := z52 k A A'
end HochschildMixedSDR
end OMA.P_mo_487226
theorem OMA.solution : type_of% @OMA.S_mo_487226.main := by
  intro k _ A _ _ A' _ _
  let S := OMA.P_mo_487226.hochschildMixedSDR k A A'
  exact ⟨S.phiChainMap, S.phiChainMap_isQuasiIso, fun n x => S.phiChainMap_incl0 n x⟩
