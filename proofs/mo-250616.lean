import OMAStatements.S_mo_250616
import Mathlib

-- Problem: mo-250616
-- Upstream: https://mathoverflow.net/questions/250616
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_250616
namespace OMA.Aux_mo_250616

variable {R : CommRingData} {G : GroupData}

local instance cr (A : CommRingData) : CommRing A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : One A.carrier := ⟨A.one⟩
  CommRing.ofMinimalAxioms A.add_assoc A.zero_add
    (fun x => (A.add_comm _ _).trans (A.add_neg_cancel x))
    A.mul_assoc A.mul_comm A.one_mul A.left_distrib

lemma ra (x y : R.carrier) : R.add x y = x + y := rfl
lemma rm (x y : R.carrier) : R.mul x y = x * y := rfl
lemma rn (x : R.carrier) : R.neg x = -x := rfl
lemma rz (A : CommRingData) : A.zero = (0 : A.carrier) := rfl
lemma ro (A : CommRingData) : A.one = (1 : A.carrier) := rfl

lemma dm (X Y : Mat2 R) :
    Mat2.det R (Mat2.mul R X Y) = R.mul (Mat2.det R X) (Mat2.det R Y) := by
  simp only [Mat2.det, Mat2.mul, ra, rm, rn]
  ring

lemma d1 (A : CommRingData) : Mat2.det A (Mat2.one A) = A.one := by
  simp [Mat2.det, Mat2.one, ra, rm, rn, rz, ro]

lemma sandwich (A X B : Mat2 R) (h : Mat2.mul R B A = Mat2.one R) :
    Mat2.det R (Mat2.mul R (Mat2.mul R A X) B) = Mat2.det R X := by
  rw [dm, dm, R.mul_comm _ (Mat2.det R B), ← R.mul_assoc, ← dm, h, d1, R.one_mul]

lemma cyclic (A X B : Mat2 R) (h : Mat2.mul R B A = Mat2.one R) :
    Mat2.tr R (Mat2.mul R (Mat2.mul R A X) B) = Mat2.tr R X := by
  have e : Mat2.tr R (Mat2.mul R (Mat2.mul R A X) B) =
      Mat2.tr R (Mat2.mul R (Mat2.mul R B A) X) := by
    simp only [Mat2.tr, Mat2.mul, ra, rm]
    ring
  rw [e, h]
  simp [Mat2.tr, Mat2.mul, Mat2.one, ra, rm, rz, ro]

lemma dn (f : RingEndo R) (x : R.carrier) :
    f.toFun (R.neg x) = R.neg (f.toFun x) := by
  have z := f.map_add R.zero R.zero
  rw [R.zero_add, ra] at z
  have hz : f.toFun R.zero = 0 := by
    exact add_left_cancel ((add_zero _).trans z).symm
  have e := f.map_add x (R.neg x)
  rw [R.add_neg_cancel, hz, ra] at e
  exact add_left_cancel (e.symm.trans (add_neg_cancel _).symm)

lemma transport (f : RingEndo R) (h : GL2 R) (X Y : Mat2 R)
    (e : Mat2.map f X = Mat2.mul R (Mat2.mul R (GL2.invElem h).mat Y) h.mat) :
    f.toFun (Mat2.det R X) = Mat2.det R Y := by
  have t : f.toFun (Mat2.det R X) = Mat2.det R (Mat2.map f X) := by
    simp only [Mat2.det, Mat2.map, f.map_add, dn, f.map_mul]
  rw [t, e]
  exact sandwich _ _ _ h.mul_inv

lemma dp (ρ : GL2Rep G R) (x : G.carrier) (n : ℕ) :
    Mat2.det R (ρ.toFun (gpow G x n)).mat = rpow R (Mat2.det R (ρ.toFun x).mat) n := by
  induction n with
  | zero => rw [gpow, ρ.map_one, d1, rpow]
  | succ n ih => rw [gpow, ρ.map_mul, dm, ih, rpow]

lemma rp (x y : R.carrier) (n : ℕ) :
    rpow R (R.mul x y) n = R.mul (rpow R x n) (rpow R y n) := by
  induction n with
  | zero => simp [rpow, R.one_mul]
  | succ n ih =>
    rw [rpow, ih, rpow, rpow]
    simp only [rm]
    ring

lemma fp (f : RingEndo R) (x : R.carrier) (n : ℕ) :
    f.toFun (rpow R x n) = rpow R (f.toFun x) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih => rw [rpow, f.map_mul, ih, rpow]

end OMA.Aux_mo_250616
namespace OMA.Aux_mo_250616

def F : CommRingData where
  carrier := ℕ → ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add

abbrev U : GroupData where
  carrier := ℚˣ
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_inv_cancel := mul_inv_cancel
  inv_mul_cancel := inv_mul_cancel

def diag (x : ℚˣ) : Mat2 F := ⟨fun n => (x : ℚ)^n, F.zero, F.zero, F.one⟩

lemma diagOne : diag 1 = Mat2.one F := by
  unfold diag Mat2.one
  congr 1
  funext n
  change ((↑(1 : ℚˣ) : ℚ)^n) = 1
  simp

lemma diagMul (x y : ℚˣ) : diag (x*y) = Mat2.mul F (diag x) (diag y) := by
  simp [diag, Mat2.mul, F, mul_pow]
  rfl

def rep : GL2Rep U F where
  toFun := fun (x : ℚˣ) => ⟨diag x, diag x⁻¹,
    by rw [← diagMul, mul_inv_cancel, diagOne],
    by rw [← diagMul, inv_mul_cancel, diagOne]⟩
  map_one := diagOne
  map_mul := diagMul

def shift (p : ℕ) : RingEndo F where
  toFun := fun (f : ℕ → ℚ) n => f (p*n)
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

lemma equivariance (p : ℕ) (g : ℚˣ) :
    Mat2.map (shift p) (rep.toFun g).mat = (rep.toFun (gpow U g p)).mat := by
  change Mat2.map (shift p) (diag g) = diag (gpow U g p)
  have e : gpow U g p = (g : ℚˣ)^p := by
    induction p with
    | zero => rw [gpow, pow_zero]
    | succ p ih => rw [gpow, ih, pow_succ]
  rw [e]
  unfold Mat2.map diag
  congr 1
  funext n
  change (g : ℚˣ).val ^ (p*n) = ((g : ℚˣ)^p).val ^ n
  simp [pow_mul]

def two : ℚˣ := Units.mk0 2 (by norm_num)

lemma value : Mat2.det F (rep.toFun two).mat = (fun n : ℕ => (2 : ℚ)^n) := by
  change Mat2.det F (diag two) = _
  simp [Mat2.det, diag, F, two]

end OMA.Aux_mo_250616

open OMA.Aux_mo_250616

theorem OMA.solution : type_of% @OMA.S_mo_250616.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R I p τ w c ρ h f hc hw he
    have d := transport f h _ _ (he τ)
    rw [hc, ρ.map_mul, dm, hw, R.mul_one, dp] at d
    refine ⟨d, ?_, ?_⟩
    · rintro ζ S hs ⟨y, hy⟩ hf hp
      rw [hs, f.map_mul, hf, rp, hp] at d
      have t := congrArg (R.mul y) d
      rwa [← R.mul_assoc, ← R.mul_assoc, R.mul_comm y, hy, R.one_mul, R.one_mul] at t
    · intro ew
      rw [ew, I.mul_one] at hc
      have m : ∀ n, (ρ.toFun (gpow I τ n)).mat = Mat2.pow R (ρ.toFun τ).mat n := by
        intro n
        induction n with
        | zero => exact ρ.map_one
        | succ n ih => rw [gpow, ρ.map_mul, ih, Mat2.pow]
      have t := he τ
      rw [hc, m] at t
      have a : ∀ X : Mat2 R, f.toFun (Mat2.tr R X) = Mat2.tr R (Mat2.map f X) :=
        fun X => f.map_add X.a X.d
      rw [a, t]
      exact cyclic _ _ _ h.mul_inv
  · intro k G p s τ w ρ hc hw
    have t := congrArg (fun x => Mat2.det k (ρ.toFun x).mat) hc.symm
    rw [ρ.map_mul, dm, hw, k.mul_one, dp, ρ.map_mul, ρ.map_mul] at t
    refine t.trans (sandwich _ _ _ ?_)
    rw [← ρ.map_mul, G.inv_mul_cancel, ρ.map_one]
  · intro R I p τ c ρ h f hc he
    have t := transport f h _ _ (he (gpow I τ p))
    rwa [hc, dp, fp] at t
  · intro p hp
    refine ⟨F, U, two, fun g => gpow U g p, rep, shift p, rfl, equivariance p, ?_, ?_⟩
    · have a : ∀ (R : CommRingData) (f : RingEndo R) (X : Mat2 R),
          f.toFun (Mat2.det R X) = Mat2.det R (Mat2.map f X) := by
        intros
        simp only [Mat2.det, Mat2.map, RingEndo.map_add, dn, RingEndo.map_mul]
      rw [a, equivariance]
      exact dp rep two p
    · rw [value]
      intro e
      have t := congrFun (show (fun n : ℕ => (2 : ℚ)^(p*n)) = (fun n : ℕ => (2 : ℚ)^n) from e) 1
      rw [Nat.mul_one] at t
      exact (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (show 1 < p from hp)).ne t.symm
