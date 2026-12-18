import OMAStatements.S_mo_187139

open Matrix Module
open scoped BigOperators
namespace OMA.CommutingExample

abbrev N := Fin 8
abbrev Mat (R : Type*) := Matrix N N R
instance {R : Type*} [CommRing R] : LieRing (Mat R) := LieRing.ofAssociativeRing
instance {R : Type*} [CommRing R] : LieAlgebra R (Mat R) := LieAlgebra.ofAssociativeAlgebra

def p : N → N := ![4,5,6,7,0,1,2,3]
def up (i : N) : Prop := i.val < 4
def side (i : N) : Prop := i.val % 4 = 3
instance (i : N) : Decidable (up i) := inferInstanceAs (Decidable (i.val < 4))
instance (i : N) : Decidable (side i) := inferInstanceAs (Decidable (i.val % 4 = 3))
def sg {R : Type*} [Ring R] (i : N) : R := if up i then 1 else -1
@[simp] lemma p_inv (i : N) : p (p i) = i := by fin_cases i <;> rfl
lemma p_inj : Function.Injective p := fun i j h => by simpa using congrArg p h
@[simp] lemma p_eq (i j : N) : p i = p j ↔ i = j := p_inj.eq_iff
@[simp] lemma side_pair (i : N) : side (p i) ↔ side i := by fin_cases i <;> decide
@[simp] lemma sg_sq {R : Type*} [Ring R] (i : N) : sg i * sg i = (1 : R) := by
  unfold sg
  split <;> simp
@[simp] lemma sg_pair {R : Type*} [Ring R] (i : N) : sg (p i) = -(sg i : R) := by
  unfold sg
  fin_cases i <;> first | rfl | exact (neg_neg _).symm

def J (R : Type*) [Ring R] : Mat R := fun i j => if p i = j then sg i else 0
abbrev S (R : Type*) [CommRing R] := skewAdjointMatricesLieSubalgebra (J R)
abbrev L := ↥(S ℂ)
def sym {R : Type*} [Ring R] (X : Mat R) : Prop := ∀ i j, X (p j) (p i) = -sg i * sg j * X i j
def odd {R : Type*} [Zero R] (X : Mat R) : Prop := ∀ i j, (side i ↔ side j) → X i j = 0

lemma mem_S {R : Type*} [CommRing R] (X : Mat R) : X ∈ S R ↔ sym X := by
  have h (i j : N) : (X.transpose * J R) j (p i) = X i j * sg i := by
    simp [J, Matrix.mul_apply, mul_ite]
  have h' (i j : N) : (J R * -X) j (p i) = -sg j * X (p j) (p i) := by
    simp [J, Matrix.mul_apply, ite_mul]
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change X.transpose * J R = J R * -X ↔ _
  constructor
  · intro H i j
    have H' := congrArg (fun M : Mat R => M j (p i)) H
    change (X.transpose * J R) j (p i) = (J R * -X) j (p i) at H'
    rw [h, h'] at H'
    calc
      X (p j) (p i) = (-sg j) * ((-sg j) * X (p j) (p i)) := by rw [← mul_assoc, neg_mul_neg, sg_sq, one_mul]
      _ = -sg i * sg j * X i j := by rw [← H']; ring
  · intro H
    apply Matrix.ext
    intro j k
    obtain ⟨i, rfl⟩ : ∃ i, p i = k := ⟨p k, p_inv k⟩
    rw [h, h', H i j]
    calc
      X i j * sg i = (sg j * sg j) * (X i j * sg i) := by rw [sg_sq, one_mul]
      _ = _ := by ring

abbrev W := N → ℂ

def rankOne (v : W) : L := ⟨fun i j => v i * sg j * v (p j), (mem_S _).2 (by
  intro i j
  simp only [sg_pair, p_inv]
  calc
    _ = -(sg i : ℂ) * v i * v (p j) := by ring
    _ = -(sg i : ℂ) * v i * v (p j) * (sg j * sg j) := by rw [sg_sq, mul_one]
    _ = _ := by ring)⟩

lemma rankOne_action (v w : W) : ⁅rankOne v, w⁆ = (∑ j, sg j * v (p j) * w j) • v := by
  ext i
  change (∑ j, v i * sg j * v (p j) * w j) = (∑ j, sg j * v (p j) * w j) * v i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def e (i : N) : W := Pi.single i 1
lemma coeff_e (i : N) (w : W) : (∑ j, sg j * e (p i) (p j) * w j) = sg i * w i := by
  simp [e, Pi.single_apply, p_eq, mul_ite, ite_mul, eq_comm]
lemma sg_ne (i : N) : (sg i : ℂ) ≠ 0 := by unfold sg; split <;> simp

lemma irreducible : LieModule.IsIrreducible ℂ L W := by
  constructor
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  have h : ∃ w ∈ I, w ≠ 0 := by
    by_contra! H
    exact hI ((LieSubmodule.eq_bot_iff _).2 H)
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! H
    exact hw' (funext H)
  have aux (v z : W) (hz : z ∈ I) (hh : (∑ j, sg j * v (p j) * z j) ≠ 0) : v ∈ I := by
    have H := I.lie_mem (x := rankOne v) hz
    rw [rankOne_action] at H
    simpa [smul_smul, hh] using I.smul_mem (∑ j, sg j * v (p j) * z j)⁻¹ H
  have h₁ : e (p j) ∈ I := aux _ _ hw (by rw [coeff_e]; exact mul_ne_zero (sg_ne _) hj)
  have h₂ : e j ∈ I := aux _ _ h₁ (by rw [← p_inv j, coeff_e, p_inv]; simpa [e] using sg_ne (p j))
  have h₃ (k : N) : e k ∈ I := by
    by_cases hk : k = j
    · simpa [hk] using h₂
    have he : e j + e k ∈ I := aux _ _ h₁ (by
      simpa [e, Pi.single_apply, mul_ite, ite_mul, hk, eq_comm] using sg_ne (p j))
    simpa [add_comm] using I.sub_mem he h₂
  apply top_unique
  intro v _
  have hv : (∑ i, v i • e i) = v := by
    ext j
    simp [e, Pi.single_apply, mul_ite]
  rw [← hv]
  exact I.toSubmodule.sum_mem fun i _ => I.smul_mem (v i) (h₃ i)

lemma central : LieAlgebra.HasCentralRadical ℂ L := by
  let := irreducible
  let : LieModule.IsFaithful ℂ L W := ⟨by
    intro X Y H
    apply Subtype.ext
    apply (LieModule.IsFaithful.injective_toEnd (R := ℂ) (L := Mat ℂ) (M := W))
    apply LinearMap.ext
    intro z
    exact congrArg (fun f : Module.End ℂ W => f z) H⟩
  exact (LieAlgebra.hasCentralRadical_and_of_isIrreducible_of_isFaithful ℂ L W).1

def sgSide {R : Type*} [Ring R] (i : N) : R := if side i then -1 else 1
@[simp] lemma side_sq {R : Type*} [Ring R] (i : N) : sgSide i * sgSide i = (1 : R) := by
  unfold sgSide
  split <;> simp
@[simp] lemma sgSide_pair {R : Type*} [Ring R] (i : N) : sgSide (p i) = (sgSide i : R) := by
  simp [sgSide]
def flip {R : Type*} [CommRing R] (X : Mat R) : Mat R := fun i j => sgSide i * sgSide j * X i j
lemma flip_mem {R : Type*} [CommRing R] {X : Mat R} (h : X ∈ S R) : flip X ∈ S R := by
  rw [mem_S] at h ⊢
  intro i j
  simp only [flip, sgSide_pair, h i j]
  ring
lemma flip_flip {R : Type*} [CommRing R] (X : Mat R) : flip (flip X) = X := by
  apply Matrix.ext
  intro i j
  simp only [flip]
  calc
    _ = (sgSide i * sgSide i) * (sgSide j * sgSide j) * X i j := by ring
    _ = _ := by simp
lemma flip_mul {R : Type*} [CommRing R] (X Y : Mat R) : flip (X * Y) = flip X * flip Y := by
  apply Matrix.ext
  intro i j
  simp only [flip, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = _ * (sgSide k * sgSide k) := by rw [side_sq, mul_one]
    _ = _ := by ring

def theta : LieEquiv ℂ L L where
  toFun X := ⟨flip X.val, flip_mem X.property⟩
  invFun X := ⟨flip X.val, flip_mem X.property⟩
  left_inv X := Subtype.ext (flip_flip X.val)
  right_inv X := Subtype.ext (flip_flip X.val)
  map_add' X Y := Subtype.ext (by ext i j; exact mul_add ..)
  map_smul' t X := Subtype.ext (by ext i j; change _ * (t * X.val i j) = t * (_ * X.val i j); ring)
  map_lie' {X Y} := Subtype.ext (by
    change flip (X.val * Y.val - Y.val * X.val) = flip X.val * flip Y.val - flip Y.val * flip X.val
    rw [← flip_mul, ← flip_mul]
    ext i j
    exact mul_sub ..)

abbrev V := Module.End.eigenspace theta.toLinearEquiv.toLinearMap (-1)
lemma odd_zero (X : V) : odd X.val.val := by
  intro i j h
  have H := Module.End.mem_eigenspace_iff.mp X.property
  have K := congrArg (fun x : L => x.val i j) H
  change sgSide i * sgSide j * X.val.val i j = (-1 : ℂ) * X.val.val i j at K
  have E : (sgSide i : ℂ) = sgSide j := by simp [sgSide, h]
  rw [E, side_sq, one_mul] at K
  linear_combination K / 2

def row (i : Fin 3) : N := ⟨i.val, by omega⟩
lemma row_side (i : Fin 3) : ¬ side (row i) := by fin_cases i <;> decide
lemma row_sg {R : Type*} [Ring R] (i : Fin 3) : sg (row i) = (1 : R) := by fin_cases i <;> rfl

lemma sum8 {R : Type*} [AddCommMonoid R] (f : N → R) :
    (∑ k, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

lemma gram {R : Type*} [CommRing R] (X Y : Mat R) (hx : sym X) (hy : sym Y)
    (hxo : odd X) (hyo : odd Y) (H : X * Y - Y * X = 0) (i j : Fin 3) :
    X (row i) 3 * Y (row j) 7 + Y (row i) 7 * X (row j) 3 -
    X (row i) 7 * Y (row j) 3 - Y (row i) 3 * X (row j) 7 = 0 := by
  have Z (X : Mat R) (h : odd X) (k : N) (hk : ¬side k) : X (row i) k = 0 :=
    h _ _ ⟨fun a => (row_side i a).elim, fun a => (hk a).elim⟩
  have s3 : sg (3 : N) = (1 : R) := rfl
  have s7 : sg (7 : N) = (-1 : R) := rfl
  have a3 (M : Mat R) (hm : sym M) : M 3 (p (row j)) = M (row j) 7 := by
    rw [show M 3 (p (row j)) = M (p 7) (p (row j)) from rfl, hm (row j) 7, row_sg, s7]; ring
  have a7 (M : Mat R) (hm : sym M) : M 7 (p (row j)) = - M (row j) 3 := by
    rw [show M 7 (p (row j)) = M (p 3) (p (row j)) from rfl, hm (row j) 3, row_sg, s3]; ring
  have calcSum (X Y : Mat R) (h : odd X) :
      (∑ k : N, X (row i) k * Y k (p (row j))) =
      X (row i) 3 * Y 3 (p (row j)) + X (row i) 7 * Y 7 (p (row j)) := by
    rw [sum8]
    simp only [Z X h 0 (by decide), Z X h 1 (by decide), Z X h 2 (by decide),
      Z X h 4 (by decide), Z X h 5 (by decide), Z X h 6 (by decide), zero_mul, zero_add, add_zero]
  have C := congrArg (fun M : Mat R => M (row i) (p (row j))) H
  change (∑ k : N, X (row i) k * Y k (p (row j))) -
    (∑ k : N, Y (row i) k * X k (p (row j))) = 0 at C
  rw [calcSum X Y hxo, calcSum Y X hyo, a3 X hx, a7 X hx, a3 Y hy, a7 Y hy] at C
  linear_combination C

def minor {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)
lemma minor_sq {R : Type*} [CommRing R] (a b c d : Fin 3 → R)
    (h : ∀ i j, a i * d j + d i * a j - b i * c j - c i * b j = 0) : minor a b c ^ 2 = 0 := by
  let f : Fin 3 → R := ![c 1 * a 2 - c 2 * a 1, c 2 * a 0 - c 0 * a 2, c 0 * a 1 - c 1 * a 0]
  let g : Fin 3 → R := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have H : (∑ i, ∑ j, f i * g j * (a i * d j + d i * a j - b i * c j - c i * b j)) = 0 := by simp [h]
  rw [← (neg_zero : -(0 : R) = 0), ← H]
  simp [f, g, minor, Fin.sum_univ_succ]
  ring

def el {R : Type*} [CommRing R] (i j : N) : Mat R := fun a b =>
  Matrix.single i j (1 : R) a b + (-sg a * sg b * Matrix.single i j (1 : R) (p b) (p a))
lemma el_sym {R : Type*} [CommRing R] (i j : N) : sym (el (R := R) i j) := by
  intro a b
  simp only [el, p_inv, sg_pair]
  calc
    _ = Matrix.single i j (1 : R) (p b) (p a) + -sg a * sg b * Matrix.single i j (1 : R) a b := by ring
    _ = -sg a * sg b * Matrix.single i j (1 : R) a b +
      (sg a * sg a) * (sg b * sg b) * Matrix.single i j (1 : R) (p b) (p a) := by simp [add_comm]
    _ = _ := by ring
lemma el_odd {R : Type*} [CommRing R] (i j : N) (h : ¬(side i ↔ side j)) : odd (el (R := R) i j) := by
  intro a b hab
  have h₁ : ¬(i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact h hab
  have h₂ : ¬(i = p b ∧ j = p a) := by
    rintro ⟨h₃,h₄⟩
    apply h
    rw [h₃, h₄, side_pair, side_pair]
    exact hab.symm
  simp [el, h₁, h₂]

def elV (i j : N) (h : ¬(side i ↔ side j)) : V := ⟨⟨el i j, (mem_S _).2 (el_sym i j)⟩,
  Module.End.mem_eigenspace_iff.mpr (Subtype.ext (by
    apply Matrix.ext
    intro a b
    change sgSide a * sgSide b * el i j a b = (-1 : ℂ) * el i j a b
    by_cases ha : side a <;> by_cases hb : side b
    · simp [el_odd i j h a b (by simp [ha, hb])]
    · simp [sgSide, ha, hb]
    · simp [sgSide, ha, hb]
    · simp [el_odd i j h a b (by simp [ha, hb])]))⟩

abbrev D := TrivSqZeroExt ℂ ℂ
abbrev T := TrivSqZeroExt D D
noncomputable def u : T := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)
noncomputable def v : T := TrivSqZeroExt.inr 1
@[simp] lemma uu : u * u = 0 := by
  change TrivSqZeroExt.inl (R := D) (M := D) _ * TrivSqZeroExt.inl _ = _
  rw [TrivSqZeroExt.inl_mul_inl]
  simp
@[simp] lemma vv : v * v = 0 := by simp [v]
lemma uv_ne : u * (-v) - v * u ≠ 0 := by
  intro h
  have H := congrArg (fun x : T => x.snd.snd) h
  norm_num [u, v, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_neg] at H

noncomputable def xT : Mat T := el 0 3 + u • el 1 7 + v • el 2 7
noncomputable def yT : Mat T := u • el 1 3 - v • el 2 3

set_option maxHeartbeats 1800000 in
lemma commT : xT * yT - yT * xT = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, sum8]
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [xT, yT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, el, Matrix.single_apply, mul_zero, zero_mul, add_zero, zero_add,
      sg, mul_one, sub_zero, zero_sub, neg_mul, mul_neg, neg_neg, neg_zero, uu, vv, sub_self,
      if_pos, if_neg]

lemma minorT : minor (fun i => xT (row i) 3) (fun i => xT (row i) 7) (fun i => yT (row i) 3) ≠ 0 := by
  have h : minor (fun i => xT (row i) 3) (fun i => xT (row i) 7) (fun i => yT (row i) 3) = u * (-v) - v * u := by
    simp (disch := decide) only [minor, xT, yT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, el, Matrix.single_apply, mul_zero, zero_mul, add_zero, zero_add,
      sg, one_mul, mul_one, sub_zero, zero_sub, mul_neg, neg_neg, neg_zero, if_pos, if_neg]
  rw [h]
  exact uv_ne

noncomputable def liftM {R : Type*} [CommRing R] [Algebra ℂ R] (M : Mat ℂ) : Mat R :=
  M.map (algebraMap ℂ R)

noncomputable def comb {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (e : ι → Mat ℂ) (x : ι → R) : Mat R := ∑ i, x i • liftM (e i)

lemma comb_entry {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (e : ι → Mat ℂ) (x : ι → R) (i j : N) : comb e x i j = ∑ k, x k * algebraMap ℂ R (e k i j) := by
  simp [comb, liftM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

lemma lift_repr {R : Type*} [CommRing R] [Algebra ℂ R] {U ι : Type*}
    [AddCommGroup U] [Module ℂ U] [Fintype ι] (e : Basis ι ℂ U)
    (f : U →ₗ[ℂ] Mat ℂ) (w : U) :
    comb (fun i => f (e i)) (fun i => algebraMap ℂ R (e.coord i w)) = liftM (f w) := by
  ext i j
  rw [comb_entry]
  have H := congrArg (fun u => f u i j) (e.sum_repr w)
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at H
  change _ = algebraMap ℂ R (f w i j)
  rw [← H]
  simp [Basis.coord_apply, map_sum, map_mul]

lemma comb_bracket {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (e : ι → Mat ℂ) (x y : ι → R) :
    comb e x * comb e y - comb e y * comb e x =
      ∑ i, ∑ j, (x i * y j) • liftM (e i * e j - e j * e i) := by
  simp only [comb, Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm (f := fun j i => (x i • liftM (e i)) * (y j • liftM (e j)))]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (y j), ← smul_sub]
  congr 1
  apply Matrix.ext
  intro a b
  simp [liftM, Matrix.mul_apply, map_sub, map_sum, map_mul]

lemma coeff_of_zero {R : Type*} [CommRing R] [Algebra ℂ R] {U ι : Type*}
    [AddCommGroup U] [Module ℂ U] [Fintype ι] (e : Basis ι ℂ U)
    (f : U →ₗ[ℂ] Mat ℂ) (hf : Function.Injective f) (x : ι → R) (hx : comb (fun i => f (e i)) x = 0)
    (k : ι) : x k = 0 := by
  classical
  let g := (e.coord k).comp f.leftInverse
  have hg (w : U) : g (f w) = e.coord k w := by
    simp [g, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf)]
  have expM (M : Mat ℂ) : (∑ i : N, ∑ j : N, M i j • Matrix.single i j (1 : ℂ)) = M := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single, mul_ite, ite_and, eq_comm]
  have expG (M : Mat ℂ) : (∑ i : N, ∑ j : N, M i j * g (Matrix.single i j 1)) = g M := by
    calc
      _ = g (∑ i : N, ∑ j : N, M i j • Matrix.single i j (1 : ℂ)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by rw [expM]
  have H (a b : N) := congrArg (fun M : Mat R => M a b) hx
  simp only [comb_entry, Matrix.zero_apply] at H
  let z (i : ι) (a b : N) := x i * algebraMap ℂ R (f (e i) a b * g (Matrix.single a b 1))
  have HH : (∑ a : N, ∑ b : N, ∑ i, z i a b) = 0 := by
    simp only [z, map_mul, ← mul_assoc, ← Finset.sum_mul, H, zero_mul, Finset.sum_const_zero]
  have swap : (∑ a : N, ∑ b : N, ∑ i, z i a b) = ∑ i, ∑ a : N, ∑ b : N, z i a b := by
    simp_rw [Finset.sum_comm (f := fun b i => z i _ b)]
    rw [Finset.sum_comm]
  rw [swap] at HH
  rw [← HH]
  simp only [z, ← Finset.mul_sum, ← map_sum, expG, hg]
  have delta (i : ι) : (algebraMap ℂ R) ((e.coord k) (e i)) = if i = k then 1 else 0 := by
    by_cases h : i = k <;> simp [Basis.coord_apply, h]
  simp only [delta, mul_ite, mul_one, mul_zero]
  simp

lemma comb_add {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (e : ι → Mat ℂ) (x y : ι → R) :
    comb e (fun i => x i + y i) = comb e x + comb e y := by
  simp only [comb, add_smul, Finset.sum_add_distrib]
lemma comb_sub {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (e : ι → Mat ℂ) (x y : ι → R) :
    comb e (fun i => x i - y i) = comb e x - comb e y := by
  simp only [comb, sub_smul, Finset.sum_sub_distrib]
lemma comb_mul {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (e : ι → Mat ℂ) (a : R) (x : ι → R) : comb e (fun i => a * x i) = a • comb e x := by
  simp only [comb, Finset.smul_sum, smul_smul]
lemma comb_map {R R' : Type*} [CommRing R] [CommRing R'] [Algebra ℂ R] [Algebra ℂ R']
    {ι : Type*} [Fintype ι] (e : ι → Mat ℂ) (x : ι → R) (f : R →ₐ[ℂ] R') :
    (comb e x).map f = comb e (fun i => f (x i)) := by
  apply Matrix.ext
  intro i j
  simp [comb_entry, map_sum, map_mul]

abbrev incl : L →ₗ[ℂ] Mat ℂ := (S ℂ).toSubmodule.subtype
abbrev inclV : V →ₗ[ℂ] Mat ℂ := incl.comp V.subtype
abbrev P (m : ℕ) := MvPolynomial (Fin m ⊕ Fin m) ℂ

section
variable {m n : ℕ} (b : Basis (Fin m) ℂ V) (c : Basis (Fin n) ℂ L)

noncomputable def polyGen (k : Fin n) : P m :=
  ∑ i, ∑ j, MvPolynomial.C (c.coord k ⁅(b i).val, (b j).val⁆) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)

lemma bridge {R : Type*} [CommRing R] [Algebra ℂ R] (f : P m →ₐ[ℂ] R) :
    let X := comb (fun i => inclV (b i)) (fun i => f (MvPolynomial.X (Sum.inl i)))
    let Y := comb (fun i => inclV (b i)) (fun i => f (MvPolynomial.X (Sum.inr i)))
    X * Y - Y * X = comb (fun k => incl (c k)) (fun k => f (polyGen b c k)) := by
  dsimp only
  rw [comb_bracket]
  have h (i j : Fin m) : inclV (b i) * inclV (b j) - inclV (b j) * inclV (b i) = incl ⁅(b i).val, (b j).val⁆ := rfl
  have hC (z : ℂ) : f (MvPolynomial.C z) = algebraMap ℂ R z := f.commutes z
  simp_rw [h, ← lift_repr c incl]
  simp only [comb, Finset.smul_sum, smul_smul, polyGen, map_sum, map_mul, hC, Finset.sum_smul]
  let g (i j : Fin m) (k : Fin n) : Mat R :=
    (f (MvPolynomial.X (Sum.inl i)) * f (MvPolynomial.X (Sum.inr j)) * algebraMap ℂ R (c.coord k ⁅(b i).val, (b j).val⁆)) • liftM (incl (c k))
  calc
    _ = ∑ i, ∑ j, ∑ k, g i j k := rfl
    _ = ∑ k, ∑ i, ∑ j, g i j k := by
      simp_rw [Finset.sum_comm (f := fun j k => g _ j k)]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [g]
      congr 1
      ring

lemma comb_sym {R : Type*} [CommRing R] [Algebra ℂ R] (x : Fin m → R) : sym (comb (fun i => inclV (b i)) x) := by
  intro i j
  rw [comb_entry, comb_entry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change x k * algebraMap ℂ R ((b k).val.val (p j) (p i)) =
    -sg i * sg j * (x k * algebraMap ℂ R ((b k).val.val i j))
  rw [(mem_S _).mp (b k).val.property i j]
  have hs (a : N) : algebraMap ℂ R (sg a) = sg a := by unfold sg; split <;> simp
  rw [map_mul, map_mul, map_neg, hs, hs]
  ring

lemma comb_odd {R : Type*} [CommRing R] [Algebra ℂ R] (x : Fin m → R) : odd (comb (fun i => inclV (b i)) x) := by
  intro i j h
  rw [comb_entry]
  have H (k : Fin m) : inclV (b k) i j = 0 := odd_zero (b k) i j h
  simp [H]

lemma lift_el {R : Type*} [CommRing R] [Algebra ℂ R] (i j : N) (h : ¬(side i ↔ side j)) :
    liftM (inclV (elV i j h)) = (el i j : Mat R) := by
  apply Matrix.ext
  intro a b
  change algebraMap ℂ R (el i j a b) = el i j a b
  have hs (a : N) : algebraMap ℂ R (sg a) = sg a := by unfold sg; split <;> simp
  simp only [el, map_add, map_mul, map_neg, hs, Matrix.single_apply]
  split <;> split <;> simp_all

noncomputable def point : Fin m ⊕ Fin m → T :=
  let A (w : V) (k : Fin m) := algebraMap ℂ T (b.coord k w)
  Sum.elim (fun k => A (elV 0 3 (by decide)) k + u * A (elV 1 7 (by decide)) k + v * A (elV 2 7 (by decide)) k)
    (fun k => u * A (elV 1 3 (by decide)) k - v * A (elV 2 3 (by decide)) k)

lemma pointX : comb (fun i => inclV (b i)) (fun i => point b (Sum.inl i)) = xT := by
  dsimp only [point, Sum.elim_inl]
  rw [comb_add, comb_add, comb_mul, comb_mul]
  simp only [lift_repr, lift_el, xT]

lemma pointY : comb (fun i => inclV (b i)) (fun i => point b (Sum.inr i)) = yT := by
  dsimp only [point, Sum.elim_inr]
  rw [comb_sub, comb_mul, comb_mul]
  simp only [lift_repr, lift_el, yT]

noncomputable def witness : P m :=
  let X : Mat (P m) := comb (fun i => inclV (b i)) (fun i => MvPolynomial.X (Sum.inl i))
  let Y : Mat (P m) := comb (fun i => inclV (b i)) (fun i => MvPolynomial.X (Sum.inr i))
  minor (fun i => X (row i) 3) (fun i => X (row i) 7) (fun i => Y (row i) 3)

lemma image_witness {R : Type*} [CommRing R] [Algebra ℂ R] (f : P m →ₐ[ℂ] R) :
    let X := comb (fun i => inclV (b i)) (fun i => f (MvPolynomial.X (Sum.inl i)))
    let Y := comb (fun i => inclV (b i)) (fun i => f (MvPolynomial.X (Sum.inr i)))
    f (witness b) = minor (fun i => X (row i) 3) (fun i => X (row i) 7) (fun i => Y (row i) 3) := by
  dsimp only [witness, minor]
  simp only [map_add, map_sub, map_mul]
  have XX (i j : N) := congrArg (fun M : Mat R => M i j)
    (comb_map (fun i => inclV (b i)) (fun i => MvPolynomial.X (Sum.inl i)) f)
  have YY (i j : N) := congrArg (fun M : Mat R => M i j)
    (comb_map (fun i => inclV (b i)) (fun i => MvPolynomial.X (Sum.inr i)) f)
  simp only [Matrix.map_apply] at XX YY
  simp only [XX, YY]

lemma not_radical : (OMA.S_mo_187139.commutingIdeal theta b c).radical ≠ OMA.S_mo_187139.commutingIdeal theta b c := by
  let I := OMA.S_mo_187139.commutingIdeal theta b c
  change I.radical ≠ I
  have hI : I = Ideal.span (Set.range (polyGen b c)) := rfl
  let f := Ideal.Quotient.mkₐ ℂ I
  have hzero (k : Fin n) : f (polyGen b c k) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hI]
    exact Ideal.subset_span (Set.mem_range_self k)
  have H := bridge b c f
  dsimp only at H
  rw [show (fun k => f (polyGen b c k)) = 0 from funext hzero] at H
  have q0 : comb (fun k => incl (c k)) (0 : Fin n → P m ⧸ I) = 0 := by
    apply Matrix.ext
    intro i j
    rw [comb_entry]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Matrix.zero_apply]
  rw [q0] at H
  have hrad : witness b ∈ I.radical := by
    refine ⟨2, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change f (witness b ^ 2) = 0
    rw [map_pow, image_witness]
    apply minor_sq _ _ _ _ (gram _ _ (comb_sym b _) (comb_sym b _) (comb_odd b _) (comb_odd b _) H)
  let g : P m →ₐ[ℂ] T := MvPolynomial.aeval (point b)
  have Hg := bridge b c (R := T) g
  dsimp only at Hg
  have gX (k : Fin m ⊕ Fin m) : g (MvPolynomial.X k) = point b k := MvPolynomial.aeval_X _ _
  simp only [gX, pointX, pointY, commT] at Hg
  have gzero (k : Fin n) : g (polyGen b c k) = 0 := coeff_of_zero c incl Subtype.val_injective _ Hg.symm k
  have hker : I ≤ RingHom.ker g.toRingHom := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact gzero k
  intro heq
  have hh : g (witness b) = 0 := hker (heq ▸ hrad)
  rw [image_witness (R := T)] at hh
  simp only [gX, pointX, pointY] at hh
  exact minorT hh

end
end OMA.CommutingExample

theorem OMA.solution : type_of% @OMA.S_mo_187139.main := by
  open OMA.CommutingExample in
  exact ⟨L, inferInstance, inferInstance, central, theta,
    fun x => theta.left_inv x, finrank ℂ V, finrank ℂ L, finBasis ℂ V, finBasis ℂ L,
    not_radical (finBasis ℂ V) (finBasis ℂ L)⟩
