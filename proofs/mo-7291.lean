import OMAStatements.S_mo_7291
import Mathlib

-- Problem: mo-7291
-- Upstream: https://mathoverflow.net/questions/7291
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix
namespace OMA.Aux_mo_7291
noncomputable section
abbrev G (n : ℕ) (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin n) R
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
variable {n m : ℕ} {R S : Type} [CommRing R] [CommRing S]

def cut (h : n ≤ m) : Fin m ≃ Fin n ⊕ Fin (m-n) where
  toFun i := if hi : i.val < n then .inl ⟨i.val,hi⟩ else .inr ⟨i.val-n,by omega⟩
  invFun := Sum.elim (fun i => ⟨i.val,by omega⟩) (fun i => ⟨i.val+n,by omega⟩)
  left_inv i := by dsimp only; split <;> apply Fin.ext <;> simp; omega
  right_inv i := by
    cases i with
    | inl i => simp
    | inr i => simp

lemma valEq {A B : G n R} (e : (A : M n R) = (B : M n R)) : A = B := Subtype.ext e

def joinG (h : n ≤ m) (f : G n R →* G (m-n) R) : G n R →* G m R where
  toFun A := ⟨(fromBlocks (A : M n R) 0 0 (f A : M (m-n) R)).submatrix (cut h) (cut h),
    by rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, A.property, (f A).property, one_mul]⟩
  map_one' := by
    apply valEq
    simp [fromBlocks_one, submatrix_one_equiv]
  map_mul' A B := by
    apply valEq
    refine Eq.trans ?_ (Matrix.SpecialLinearGroup.coe_mul _ _).symm
    simp [submatrix_mul_equiv, fromBlocks_multiply]

lemma entry (h : n ≤ m) (f : G n R →* G (m-n) R) (A : G n R) (i j : Fin m) :
    (joinG h f A : M m R) i j =
      if hi : i.val < n then
        if hj : j.val < n then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
      else if hj : j.val < n then 0 else
        f A ⟨i.val-n,by omega⟩ ⟨j.val-n,by omega⟩ := by
  change fromBlocks (A : M n R) 0 0 (f A : M (m-n) R) (cut h i) (cut h j) = _
  simp only [cut, Equiv.coe_fn_mk]
  split <;> split <;> rfl

lemma inj (h : n ≤ m) (f : G n R →* G (m-n) R) : Function.Injective (joinG h f) := by
  intro A B e
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have t := congrArg (fun X : G m R => (X : M m R) ⟨i.val,by omega⟩ ⟨j.val,by omega⟩) e
  simpa only [entry, dif_pos i.isLt, dif_pos j.isLt] using t

lemma tr (h : n ≤ m) (f : G n R →* G (m-n) R) (A : G n R) :
    trace (joinG h f A : M m R) = trace (A : M n R) + trace (f A : M (m-n) R) := by
  let D := fromBlocks (A : M n R) 0 0 (f A : M (m-n) R)
  change (∑ i, D (cut h i) (cut h i)) = _
  rw [Equiv.sum_comp (cut h) (fun i => D i i), Fintype.sum_sum_type]
  rfl

abbrev liftG (h : n ≤ m) : G n R →* G m R := joinG h 1

lemma upper (h : n ≤ m) (A : G n R) (i j : Fin m) :
    (liftG h A : M m R) i j =
      if hi : i.val < n then
        if hj : j.val < n then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
      else if i = j then 1 else 0 := by
  rw [liftG, entry]
  simp only [MonoidHom.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

abbrev base (r : R →+* S) : G n R →* G n S := Matrix.SpecialLinearGroup.map r

lemma compat (r : R →+* S) (h : n ≤ m) (f : G n R →* G (m-n) R)
    (g : G n S →* G (m-n) S) (A : G n R) (e : g (base r A) = base r (f A)) :
    joinG h g (base r A) = base r (joinG h f A) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (joinG h g (base r A) : M m S) i j = r ((joinG h f A : M m R) i j)
  rw [entry, entry, e]
  split <;> split <;> first | rfl | exact (map_zero r).symm

lemma lift_base (r : R →+* S) (h : n ≤ m) (A : G n R) :
    liftG h (base r A) = base r (liftG h A) :=
  compat r h 1 1 A (map_one (base r)).symm

def contr : G n R →* G n R where
  toFun A := (A⁻¹).transpose
  map_one' := by rw [inv_one]; apply valEq; simp
  map_mul' A B := by rw [_root_.mul_inv_rev]; apply valEq; simp [transpose_mul]

lemma contr_inj : Function.Injective (contr : G n R →* G n R) := by
  intro A B e
  apply inv_injective
  apply Matrix.SpecialLinearGroup.ext
  exact fun i j => congrArg (fun X : G n R => X j i) e

lemma contr_base (r : R →+* S) (A : G n R) :
    contr (base r A) = base r (contr A) := by
  change Matrix.SpecialLinearGroup.transpose ((base r A)⁻¹) = _
  rw [← map_inv]
  rfl

lemma tr_conj (g : (M n R)ˣ) (A : M n R) :
    trace ((g : M n R) * A * (↑g⁻¹ : M n R)) = trace A := by
  rw [trace_mul_cycle, Units.inv_mul, one_mul]

def rot : G 2 ℤ := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩

lemma rot_contr (r : ℤ →+* R) (A : G 2 R) :
    base r rot * A * (base r rot)⁻¹ = contr A := by
  apply valEq
  change _ = (↑(A⁻¹) : M 2 R)ᵀ
  have E : (base r rot : M 2 R) = !![0,-1;1,0] := by
    ext i j
    change r ((!![0,-1;1,0] : M 2 ℤ) i j) = _
    fin_cases i <;> fin_cases j <;> simp
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, E,
    adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

lemma distinguish [Nontrivial R] (hn : 3 ≤ n) :
    ∃ A : G n R, trace (A : M n R) ≠ trace (contr A : M n R) := by
  let B : G 3 R := ⟨!![0,0,1;1,0,0;0,1,1], by simp [det_fin_three]⟩
  let C : G 3 R := ⟨!![0,1,0;-1,0,1;1,0,0], by simp [det_fin_three]⟩
  have invB : B⁻¹ = C := by
    apply inv_eq_of_mul_eq_one_right
    apply valEq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,C,Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨liftG hn B, ?_⟩
  change _ ≠ trace ((↑((liftG hn B)⁻¹) : M n R)ᵀ)
  rw [trace_transpose, ← map_inv, invB, liftG, tr, tr, MonoidHom.one_apply,
    MonoidHom.one_apply, ne_eq, add_left_inj]
  simp [B,C,trace,Fin.sum_univ_succ]

lemma different [CharZero R] (hn : 2 ≤ n) :
    ∃ A : G n R, trace (A : M n R) ≠ (n : R) := by
  let B : G 2 R := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩
  refine ⟨liftG hn B, ?_⟩
  rw [liftG, tr, MonoidHom.one_apply, Matrix.SpecialLinearGroup.coe_one, trace_one,
    Fintype.card_fin]
  have z : trace (B : M 2 R) = 0 := by simp [B,trace,Fin.sum_univ_two]
  rw [z, zero_add, ne_eq, Nat.cast_inj]
  omega

def conjug (g : (M n R)ˣ) : G n R →* G n R where
  toFun A := ⟨↑g * (A : M n R) * ↑g⁻¹, by
    rw [det_mul, det_mul, A.property, mul_one, ← det_mul, Units.mul_inv, det_one]⟩
  map_one' := by apply valEq; simp
  map_mul' A B := by
    apply valEq
    refine Eq.trans ?_ (Matrix.SpecialLinearGroup.coe_mul _ _).symm
    simp [mul_assoc]

lemma conjug_inj (g : (M n R)ˣ) : Function.Injective (conjug g) := by
  intro A B e
  apply valEq
  have t := congrArg (fun X : G n R => (↑g⁻¹ : M n R) * (X : M n R) * (g : M n R)) e
  change (↑g⁻¹ : M n R) * ((g : M n R) * (A : M n R) * (↑g⁻¹ : M n R)) * (g : M n R) =
    (↑g⁻¹ : M n R) * ((g : M n R) * (B : M n R) * (↑g⁻¹ : M n R)) * (g : M n R) at t
  simpa [mul_assoc] using t

lemma double_entry (h : n ≤ m) (k : n ≤ m-n) (A : G n R) (i j : Fin m) :
    (joinG h (liftG k) A : M m R) i j =
      if hi1 : i.val < n then
        if hj1 : j.val < n then A ⟨i.val,hi1⟩ ⟨j.val,hj1⟩ else 0
      else if hi2 : i.val < 2*n then
        if hj2 : n ≤ j.val ∧ j.val < 2*n then
          A ⟨i.val-n,by omega⟩ ⟨j.val-n,by omega⟩
        else 0
      else if i = j then 1 else 0 := by
  rw [entry]
  split
  · rfl
  split
  · split_ifs <;> first | rfl | omega
  rw [upper]
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | omega

end
end OMA.Aux_mo_7291
open OMA.Aux_mo_7291

theorem OMA.solution : type_of% @OMA.S_mo_7291.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp n
    exact Matrix.SpecialLinearGroup.map_intCast_injective
  · intro p hp n m lt
    let r := Int.castRingHom ℤ_[p]
    have h := lt.le
    refine ⟨liftG h, (liftG h).comp contr, inj h 1, (inj h 1).comp contr_inj,
      upper h, fun A => upper h (contr A), ⟨liftG h, inj h 1, lift_base r h⟩,
      ⟨(liftG h).comp contr, (inj h 1).comp contr_inj, ?_⟩, ?_, ?_⟩
    · intro A
      change liftG h (contr (base r A)) = base r (liftG h (contr A))
      rw [contr_base, lift_base]
    · intro hn
      rintro ⟨g,e⟩
      obtain ⟨A,ha⟩ := distinguish (R := ℤ_[p]) hn
      have t := congrArg trace (e A)
      rw [tr_conj, MonoidHom.comp_apply, liftG, tr, tr, MonoidHom.one_apply,
        MonoidHom.one_apply] at t
      exact ha (add_right_cancel t)
    · intro hn
      subst n
      refine ⟨liftG h rot, fun A => ?_⟩
      change base r (liftG h rot) * liftG h A * (base r (liftG h rot))⁻¹ = liftG h (contr A)
      rw [← lift_base, ← map_inv, ← map_mul, ← map_mul, rot_contr]
  · intro p hp n m φ hi
    constructor
    · intro g
      exact ⟨(conjug g).comp φ, (conjug_inj g).comp hi, fun _ => rfl⟩
    · intro f e g
      let r := Int.castRingHom ℤ_[p]
      refine ⟨(MulAut.conj (base r g)).toMonoidHom.comp φ,
        (MulAut.conj g).toMonoidHom.comp f, (MulAut.conj _).injective.comp hi,
        fun _ => rfl, ?_⟩
      intro A
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        e, map_mul, map_inv, base, r]
  · intro p hp n m hn hm
    have h : n ≤ m := by omega
    have k : n ≤ m-n := by omega
    let r := Int.castRingHom ℤ_[p]
    refine ⟨liftG h, joinG h (liftG k), inj h 1, inj h _, upper h, double_entry h k,
      ⟨joinG h (liftG k), inj h _, fun A => compat r h _ _ A (lift_base r k A)⟩, ?_⟩
    rintro ⟨g,e⟩
    obtain ⟨A,ha⟩ := different (R := ℤ_[p]) hn
    have t := congrArg trace (e A)
    rw [tr_conj, liftG, liftG, tr, tr, tr, MonoidHom.one_apply, MonoidHom.one_apply,
      Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_one, trace_one,
      trace_one, Fintype.card_fin, Fintype.card_fin] at t
    have u := add_left_cancel t
    rw [Nat.cast_sub k] at u
    exact ha (by linear_combination -u)
