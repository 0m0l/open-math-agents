import OMAStatements.S_mo_449132
import Mathlib

open OMA.S_mo_449132
namespace Quantum

lemma fold {B : Type} [AddCommMonoid B] {r : ℕ} (f : Fin r → B) :
    (List.finRange r).foldl (fun a i => a + f i) 0 = ∑ i, f i := by
  rw [← List.sum_ofFn, List.sum_eq_foldl,
    show List.ofFn f = (List.finRange r).map f by
      simp [List.finRange, List.map_ofFn, Function.comp_def]]
  rw [List.foldl_map]

variable {r n : ℕ} {D : RootDatum r n} {v : ℚ} {A : Type}

lemma zp (a : ℚ) (m : ℤ) : ratZPow a m = a ^ m := by
  have p (k : ℕ) : ratNPow a k = a ^ k := by
    induction k with
    | zero => simp [ratNPow]
    | succ k ih => rw [ratNPow, ih, pow_succ']
  cases m <;> simp [ratZPow, p, zpow_negSucc]

lemma pair (D : RootDatum r n) (i j : Fin n) :
    cPair (ssCoroot D i) (D.simpleRoot j) = D.d i * cartanEntry D i j := by
  simp only [ssCoroot, cSmul, cartanEntry, cPair, fold, Finset.mul_sum, mul_assoc]

variable (Q : ReductiveQGAlg D v A)

lemma invK (m : Cochar r) :
    Q.mul (Q.K (cNeg m)) (Q.K m) = Q.one ∧
    Q.mul (Q.K m) (Q.K (cNeg m)) = Q.one := by
  constructor <;> rw [Q.K_add, ← Q.K_zero] <;> congr 1 <;> funext i <;>
    simp [cAdd, cNeg, cZero]

lemma move (m : Cochar r) (x : A) (a : ℚ)
    (h : Q.mul (Q.mul (Q.K m) x) (Q.K (cNeg m)) = Q.smul a x) :
    Q.mul (Q.K m) x = Q.smul a (Q.mul x (Q.K m)) ∧
    Q.mul x (Q.K (cNeg m)) = Q.smul a (Q.mul (Q.K (cNeg m)) x) := by
  constructor
  · rw [← Q.smul_mul_left, ← h, Q.mul_assoc _ (Q.K (cNeg m)), (invK Q m).1, Q.mul_one]
  · rw [← Q.smul_mul_right, ← h, ← Q.mul_assoc, ← Q.mul_assoc, (invK Q m).1, Q.one_mul]

lemma gap (hv : v ≠ 0) (hh : v * v ≠ 1) : v - v⁻¹ ≠ 0 := by
  intro h
  exact hh (by nth_rw 1 [sub_eq_zero.mp h]; exact inv_mul_cancel₀ hv)

section
variable {B : Type} [Ring B] [Module ℚ B] [IsScalarTower ℚ B B] [SMulCommClass ℚ B B]

def cas (v : ℚ) (e f k l : B) :=
  f * e + ((v - v⁻¹) * (v - v⁻¹))⁻¹ • (v • k + v⁻¹ • l)

set_option maxHeartbeats 1000000 in
lemma casEF (hv : v ≠ 0) (hh : v * v ≠ 1) (e f k l : B)
    (comm : e * f + -(f * e) = (v - v⁻¹)⁻¹ • (k + -l))
    (ek : e * k = (v ^ (-2 : ℤ)) • (k * e))
    (el : e * l = (v ^ (2 : ℤ)) • (l * e))
    (kf : k * f = (v ^ (-2 : ℤ)) • (f * k))
    (lf : l * f = (v ^ (2 : ℤ)) • (f * l)) :
    cas v e f k l * e = e * cas v e f k l ∧
    cas v e f k l * f = f * cas v e f k l := by
  have hd := gap hv hh
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at comm
  unfold cas
  constructor
  · rw [add_mul, mul_add e, ← mul_assoc e f, comm, add_mul, smul_mul_assoc _ (k + -l),
        add_mul, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, ek, el]
    match_scalars <;> norm_num <;> field_simp <;> ring
  · rw [add_mul, mul_assoc f e, comm, mul_add, mul_smul_comm, mul_add, mul_neg,
        smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc, kf, lf,
        mul_add f (f * e), mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm]
    match_scalars <;> norm_num <;> field_simp <;> ring

lemma casK (hv : v ≠ 0) (e f k l t : B) (m : ℤ)
    (te : t * e = (v ^ m) • (e * t)) (tf : t * f = (v ^ (-m)) • (f * t))
    (tk : t * k = k * t) (tl : t * l = l * t) :
    cas v e f k l * t = t * cas v e f k l := by
  unfold cas
  rw [add_mul, mul_add, ← mul_assoc t f, tf, smul_mul_assoc _ (f * t), mul_assoc f t, te,
      mul_smul_comm, smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv), one_smul,
      mul_assoc f e, smul_mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, tk, tl]

end

def two : RootDatum 2 1 where
  simpleCoroot _ := vec2 1 (-1)
  simpleRoot _ := vec2 1 (-1)
  d _ := 1
  d_pos _ := by decide
  cartan_diag _ := by decide
  cartan_off_nonpos i j h := (h (Subsingleton.elim i j)).elim
  symm _ _ := rfl

def three : RootDatum 3 2 where
  simpleCoroot i := if i = 0 then vec3 1 (-1) 0 else vec3 0 1 (-1)
  simpleRoot i := if i = 0 then vec3 1 (-1) 0 else vec3 0 1 (-1)
  d _ := 1
  d_pos _ := by decide
  cartan_diag := by decide
  cartan_off_nonpos := by decide
  symm := by decide

lemma kk (m u : Cochar r) : Q.mul (Q.K m) (Q.K u) = Q.mul (Q.K u) (Q.K m) := by
  rw [Q.K_add, Q.K_add]
  congr 1
  funext i
  exact add_comm _ _

set_option maxHeartbeats 1000000 in
lemma center (P : ReductiveQGAlg two v A) (hv : v ≠ 0) (hh : v * v ≠ 1) :
    CommutesWithAllGens P (gl2Casimir P) := by
  let : Add A := ⟨P.add⟩
  let : Mul A := ⟨P.mul⟩
  let : Neg A := ⟨P.neg⟩
  let : Zero A := ⟨P.zero⟩
  let : One A := ⟨P.one⟩
  let : Ring A := Ring.ofMinimalAxioms P.add_assoc P.zero_add
    (fun x => (P.add_comm _ _).trans (P.add_neg x)) P.mul_assoc P.one_mul P.mul_one
    P.left_distrib P.right_distrib
  let : SMul ℚ A := ⟨P.smul⟩
  let : Module ℚ A := Module.ofMinimalAxioms P.smul_add P.add_smul
    (fun a b x => (P.smul_smul a b x).symm) P.one_smul
  let : IsScalarTower ℚ A A := ⟨P.smul_mul_left⟩
  let : SMulCommClass ℚ A A := ⟨fun a x y => (P.smul_mul_right a x y).symm⟩
  let m := ssCoroot two 0
  have em (u : Cochar 2) := move P u _ _ (P.K_E_conj u 0)
  have fm (u : Cochar 2) := move P u _ _ (P.K_F_conj u 0)
  simp only [zp] at em fm
  constructor
  · intro u
    exact casK hv (P.E 0) (P.F 0) (P.K m) (P.K (cNeg m)) (P.K u)
      _ (em u).1 (fm u).1 (kk P _ _) (kk P _ _)
  have h := P.E_F_comm 0 0
  rw [if_pos rfl, zp, zp, show two.d 0 = 1 from rfl, zpow_one, zpow_neg, zpow_one] at h
  have hn := em (cNeg m)
  rw [show cNeg (cNeg m) = m by funext i; simp [cNeg]] at hn
  have he := casEF hv hh (P.E 0) (P.F 0) (P.K m) (P.K (cNeg m))
    h hn.2 (em m).2 (fm m).1 (fm (cNeg m)).1
  constructor <;> intro i <;> fin_cases i
  · exact he.1
  · exact he.2

abbrev M (r : ℕ) := Matrix (Fin r) (Fin r) ℚ

def diag (v : ℚ) (u : Cochar r) : M r := Matrix.diagonal fun i => v ^ u i
def unitM (a b : Fin r) : M r := Matrix.single a b 1

lemma conjM (hv : v ≠ 0) (u : Cochar r) (a b : Fin r) :
    diag v u * unitM a b * diag v (cNeg u) =
    (v ^ (u a - u b)) • unitM a b := by
  ext i j
  simp only [diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, unitM, Matrix.single_apply, cNeg]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; simp [sub_eq_add_neg, zpow_add₀ hv]
  · simp

lemma dataComm (hv : v ≠ 0) (hh : v * v ≠ 1) (a b : Fin r) (hab : a ≠ b)
    (u : Cochar r) (hu : ∀ i, u i = if i = a then 1 else if i = b then -1 else 0) :
    unitM a b * unitM b a + -(unitM b a * unitM a b) =
      (v - v⁻¹)⁻¹ • (diag v u + -diag v (cNeg u)) := by
  have hd := gap hv hh
  unfold unitM
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [diag, Matrix.single_apply, cNeg, hu]
    by_cases ha : i = a
    · subst i; simp [hab.symm, inv_mul_cancel₀ hd, ← sub_eq_add_neg]
    by_cases hb : i = b
    · subst i
      simp [ha, hab, ← sub_eq_add_neg]
      rw [← neg_sub v v⁻¹, mul_neg, inv_mul_cancel₀ hd]
    simp [ha, hb, Ne.symm ha, Ne.symm hb]
  · simp [diag, Matrix.diagonal_apply_ne _ hij, Matrix.single_apply]
    grind

structure Frame (D : RootDatum r n) where
  a : Fin n → Fin r
  b : Fin n → Fin r
  ai : Function.Injective a
  bi : Function.Injective b
  ne : ∀ i, a i ≠ b i
  d : ∀ i, D.d i = 1
  root : ∀ u i, cPair u (D.simpleRoot i) = u (a i) - u (b i)
  co : ∀ i j, ssCoroot D i j = if j = a i then 1 else if j = b i then -1 else 0

def model (s : Frame D) (hv : v ≠ 0) (hh : v * v ≠ 1) : ReductiveQGAlg D v (M r) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_zero := smul_zero
  smul_add := smul_add
  smul_mul_left := smul_mul_assoc
  smul_mul_right := mul_smul_comm
  smul_smul := smul_smul
  add_smul := add_smul
  one_smul := one_smul ℚ
  K := diag v
  E i := unitM (s.a i) (s.b i)
  F i := unitM (s.b i) (s.a i)
  K_zero := by simp [diag, cZero]
  K_add := by intros; simp [diag, Matrix.diagonal_mul_diagonal, cAdd, zpow_add₀ hv]
  K_E_conj := by intros; rw [zp, s.root]; exact conjM hv _ _ _
  K_F_conj := by intros; rw [zp, s.root, neg_sub]; exact conjM hv _ _ _
  E_F_comm := by
    intro i j
    split
    · next h =>
        subst j
        rw [zp, zp, s.d, zpow_one, zpow_neg, zpow_one]
        exact dataComm hv hh _ _ (s.ne i) _ (s.co i)
    · next h =>
        have hb := s.bi.ne h
        have ha := s.ai.ne (Ne.symm h)
        simp [unitM, Matrix.single_mul_single_of_ne _ _ _ _ hb,
          Matrix.single_mul_single_of_ne _ _ _ _ ha]

def fr2 : Frame two where
  a _ := 0
  b _ := 1
  ai _ _ _ := Subsingleton.elim _ _
  bi _ _ _ := Subsingleton.elim _ _
  ne _ := by decide
  d _ := rfl
  root u i := by
    change 0 + u 0 * 1 + u 1 * (-1) = u 0 - u 1
    ring
  co := by decide

def fr3 : Frame three where
  a := Fin.castSucc
  b := Fin.succ
  ai := Fin.castSucc_injective _
  bi := Fin.succ_injective _
  ne := by decide
  d _ := rfl
  root u i := by
    fin_cases i
    · change 0 + u 0 * 1 + u 1 * (-1) + u 2 * 0 = u 0 - u 1
      ring
    · change 0 + u 0 * 0 + u 1 * 1 + u 2 * (-1) = u 1 - u 2
      ring
  co := by decide

lemma mm : (fun x y : M r => x * y) = @matMul r := by
  funext x y i j
  exact (fold (fun k => x i k * y k j)).symm

lemma serre (s : Frame D) (hv : v ≠ 0) (hh : v * v ≠ 1)
    (a b c d : Fin r) (hab : b ≠ a) (h : b ≠ c ∨ d ≠ a) :
    qSerreExpr (model s hv hh) (unitM a b) (unitM c d) = (0 : M r) := by
  have sq : unitM a b * unitM a b = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hab 1
  have tri : unitM a b * unitM c d * unitM a b = 0 := by
    rcases h with h | h
    · rw [show unitM a b * unitM c d = 0 from
        Matrix.single_mul_single_of_ne _ _ _ _ h 1, zero_mul]
    · rw [mul_assoc, show unitM c d * unitM a b = 0 from
        Matrix.single_mul_single_of_ne _ _ _ _ h 1, mul_zero]
  simp [qSerreExpr, model, sq, tri]

end Quantum
open Quantum

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_449132.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r n D v A Q hv
    constructor
    · intro u hu
      refine ⟨kk Q u, ?_, ?_⟩
      · intro i
        have h := (move Q u _ _ (Q.K_E_conj u i)).1
        rwa [hu i, zp, zpow_zero, Q.one_smul] at h
      · intro i
        have h := (move Q u _ _ (Q.K_F_conj u i)).1
        rwa [hu i, neg_zero, zp, zpow_zero, Q.one_smul] at h
    · intro i j
      rw [Q.K_E_conj, Q.K_F_conj, pair]
      exact ⟨rfl, rfl⟩
  · intro r n D v A Q hv
    refine ⟨invK Q, ?_, ?_⟩
    · intro i
      rw [Q.mul_one, Q.one_mul, Q.add_comm (Q.neg _), Q.add_neg, Q.add_neg]
      exact ⟨rfl, rfl⟩
    · intro i j
      refine ⟨?_, ?_, ?_⟩
      · rw [← pair]
        exact (move Q _ _ _ (Q.K_F_conj _ _)).1
      · rw [← pair]
        exact (move Q _ _ _ (Q.K_E_conj _ _)).2
      · unfold cartanEntry
        rw [D.symm i j, zp, zp, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv)]
  · refine ⟨two, rfl, rfl, rfl, ?_, fun _ _ P => center P, ?_⟩
    · intro i
      decide +revert
    · intro v hv hh
      refine ⟨model fr2 hv hh, mm, ?_, ?_, ?_, ?_, ?_⟩
      · intro u
        exact (Matrix.diagonal_apply_eq _ _).trans (zp v (u 0)).symm
      · intro u
        exact (Matrix.diagonal_apply_eq _ _).trans (zp v (u 1)).symm
      · change diag v (vec2 1 1) 0 0 = v
        simp [diag, vec2]
      · change diag v (vec2 1 1) 1 1 = v
        simp [diag, vec2]
      · change diag v (vec2 1 0) 0 0 ≠ diag v (vec2 1 0) 1 1
        have h : v ≠ 1 := by intro e; exact hh (by rw [e, one_mul])
        simpa [diag, vec2] using h
  · refine ⟨three, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · unfold IsCentralCochar
      decide
    · intro v hv hh
      refine ⟨model fr3 hv hh, mm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change diag v (vec3 1 1 1) 0 0 = v
        simp [diag, vec3]
      · change diag v (vec3 1 1 1) 1 1 = v
        simp [diag, vec3]
      · change diag v (vec3 1 1 1) 2 2 = v
        simp [diag, vec3]
      · exact serre fr3 hv hh 0 1 1 2 (by decide) (by decide)
      · exact serre fr3 hv hh 1 2 0 1 (by decide) (by decide)
      · exact serre fr3 hv hh 1 0 2 1 (by decide) (by decide)
      · exact serre fr3 hv hh 2 1 1 0 (by decide) (by decide)
