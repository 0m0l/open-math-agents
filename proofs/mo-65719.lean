import OMAStatements.S_mo_65719
import Mathlib

open OMA.S_mo_65719

namespace ConvProof

section
variable {V : Type} {H : V → V → Type} {e : ∀ x, H x x}
  {c : ∀ {x y z}, H x y → H y z → H x z}
  {i : ∀ {x y}, H x y → H y x}
  (p : IsGroupoid H e @c @i)
include p

lemma cancel {x y z} (a : H x y) (b : H y z) : c (i a) (c a b) = b := by
  rw [← p.2.2.1, p.2.2.2.1, p.1]

lemma undo {x y z} (a : H x y) (b : H x z) : c a (c (i a) b) = b := by
  rw [← p.2.2.1, p.2.2.2.2, p.1]

lemma twice {x y} (a : H x y) : i (i a) = a := by
  simpa only [p.2.2.2.1, p.2.1] using cancel p (i a) a

lemma rev {x y z} (a : H x y) (b : H y z) : i (c a b) = c (i b) (i a) := by
  have t := cancel p (c a b) (c (i b) (i a))
  rwa [p.2.2.1 a b, undo p, p.2.2.2.2, p.2.1] at t

def shift {x y} (a : H x y) (z : V) : H y z ≃ H x z where
  toFun := c a
  invFun := c (i a)
  left_inv := cancel p a
  right_inv := undo p a

end

section
variable {R G A : Type} [CommRing R] [Group G] [Fintype G] [DecidableEq G]
  [Ring A] [Algebra R A]

def delta (a x : G) : R := if x = a then 1 else 0

lemma delta_mul (a b : G) :
    groupConvMul (delta a) (delta b) = (delta (a * b) : G → R) := by
  funext x
  unfold groupConvMul
  rw [Fintype.sum_eq_single a]
  · simp [delta, inv_mul_eq_iff_eq_mul]
  · intro y hy
    simp [delta, hy]

def restrict (φ : {f // IsGroupConvAlgHom R G A f}) : G →* A where
  toFun := fun a => φ.val (delta a)
  map_one' := φ.property.2.2.2
  map_mul' := fun a b => by rw [← delta_mul, φ.property.2.2.1]

def extend (u : G →* Aˣ) (f : G → R) : A := ∑ x, f x • (u x : A)

lemma extendsHom (u : G →* Aˣ) : IsGroupConvAlgHom R G A (extend u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    simp [extend, add_smul, Finset.sum_add_distrib]
  · intro r f
    simp [extend, Finset.smul_sum, mul_smul]
  · intro f g
    simp only [extend, groupConvMul, Finset.sum_smul, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ ?_
    intro z
    rw [smul_mul_assoc, mul_smul_comm]
    simp [mul_smul]
  · simp [extend, groupConvOne, ite_smul]

lemma recover (φ : {f // IsGroupConvAlgHom R G A f}) (f : G → R) :
    extend (restrict φ).toHomUnits f = φ.val f := by
  have hz : φ.val 0 = 0 := by
    have t : φ.val ((0 : G → R) + 0) = φ.val 0 + φ.val 0 := φ.property.1 _ _
    exact add_left_cancel (by rw [← t, add_zero, add_zero])
  let L : (G → R) →+ A := ⟨⟨φ.val, hz⟩, φ.property.1⟩
  have dec : ∑ x, f x • (delta x : G → R) = f := by
    funext y
    simp [Finset.sum_apply, delta]
  calc
    _ = ∑ x, L (f x • (delta x : G → R)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (φ.property.2.1 (f x) (delta x)).symm
    _ = L f := by rw [← map_sum, dec]
    _ = _ := rfl

end

end ConvProof

open ConvProof

theorem OMA.solution : type_of% @OMA.S_mo_65719.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V fv dv H fh dh e c i p R rr st s f g h
    have ie (x : V) : i (e x) = e x := by
      simpa only [p.2.1] using p.2.2.2.1 (e x)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext x z a
      simp only [gconvMul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => enter [2, w]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      conv_lhs => enter [2, w]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro w _
      symm
      refine Fintype.sum_equiv (shift p b w) _ _ ?_
      intro d
      simp only [shift, Equiv.coe_fn_mk, cancel p, rev p, p.2.2.1, mul_assoc]
    · funext x z a
      unfold gconvMul
      rw [Fintype.sum_eq_single x]
      · simp [gconvOne, ie, p.1]
      · intro y hy
        simp [gconvOne, Ne.symm hy]
    · funext x z a
      unfold gconvMul
      rw [Fintype.sum_eq_single z]
      · have key (b : H x z) : c (i b) a = e z ↔ b = a := by
          constructor
          · intro t
            simpa only [t, p.2.1] using undo p b a
          · rintro rfl
            exact p.2.2.2.1 _
        simp [gconvOne, key]
      · intro y hy
        simp [gconvOne, hy]
    · funext x y a
      simp only [gconvStar, s.1, twice p]
    · have h0 : st 0 = 0 := by
        simpa using (add_left_cancel (show st 0 + st 0 = st 0 + 0 by rw [← s.2.1, add_zero, add_zero]))
      let S : R →+ R := ⟨⟨st, h0⟩, s.2.1⟩
      funext x z a
      change S _ = _
      simp only [gconvMul, map_sum, gconvStar]
      apply Finset.sum_congr rfl
      intro y _
      refine Fintype.sum_equiv (shift p a y) _ _ ?_
      intro b
      change st (_ * _) = _
      simp only [shift, Equiv.coe_fn_mk, s.2.2, rev p, p.2.2.1, p.2.2.2.1, p.2.1, twice p]
  · intro n R rr st
    let E : (Fin n → Fin n → Unit → R) ≃ Matrix (Fin n) (Fin n) R :=
      { toFun := fun f => Matrix.of fun i j => f i j ()
        invFun := fun M i j _ => M i j
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have ev (f : Fin n → Fin n → Unit → R) (i j) : E f i j = f i j () := rfl
    refine ⟨E, ?_, ?_, fun _ _ _ => rfl⟩
    · intro f g
      ext i j
      simp [ev, Matrix.mul_apply, gconvMul]
    · ext i j
      by_cases h : i = j <;> simp [ev, Matrix.one_apply, gconvOne, h]
  · intro G gg fg dg R rr f g x
    simp [gconvMul, groupConvMul, gconvOne, groupConvOne]
  · intro R rr nr
    constructor
    intro φ
    let E (i j : Fin 2) := Matrix.single i j (1 : R)
    have off (i j : Fin 2) (h : j ≠ i) : φ (E i j) = 0 := by
      calc
        _ = φ (E i i * E i j) := by simp [E]
        _ = φ (E i j * E i i) := by rw [map_mul, mul_comm, ← map_mul]
        _ = 0 := by simp [E, Matrix.single_mul_single_of_ne, h]
    have diag (i j : Fin 2) (h : j ≠ i) : φ (E i i) = 0 := by
      calc
        _ = φ (E i j * E j i) := by simp [E]
        _ = 0 := by rw [map_mul, off i j h, zero_mul]
    have t : E 0 0 + E 1 1 = 1 := by
      simpa [Fin.sum_univ_two, E] using (Matrix.sum_single_one (m := Fin 2) (α := R))
    apply one_ne_zero (α := R)
    rw [← map_one φ, ← t, map_add, diag 0 1 (by decide), diag 1 0 (by decide), zero_add]
  · intro R A X rr ra ar
    exact ⟨{ toFun := fun f x => (Pi.evalAlgHom R (fun _ : X => R) x).comp f
             invFun := fun g => AlgHom.pi g
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }⟩
  · intro R G A rr gg fg dg ra ar
    refine ⟨{ toFun := fun φ => (restrict φ).toHomUnits
              invFun := fun u => ⟨extend u, extendsHom u⟩
              left_inv := fun φ => Subtype.ext (funext (recover φ))
              right_inv := ?_ }⟩
    intro u
    apply MonoidHom.ext
    intro x
    apply Units.ext
    change extend u (delta x : G → R) = (u x : A)
    simp [extend, delta, ite_smul]
