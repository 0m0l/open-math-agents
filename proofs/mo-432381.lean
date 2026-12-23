import OMAStatements.S_mo_432381
import Mathlib

open scoped BigOperators
open OMA.S_mo_432381

namespace OMA.SchoofProof

variable {R : Type*} [CommRing R] {m : ℕ} (h : 0 < m)

private def z : Fin m := ⟨0, h⟩
private def ix (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt _ h⟩
private def plus (a b : Fin m) : Fin m := ix h (a.val + b.val)
private def carry (a b : Fin m) : ℕ := (a.val + b.val) / m
private def neg (a : Fin m) : Fin m := ix h (m - a.val)
private def w (e : Rˣ) (n : ℤ) : R := ↑(e ^ n)

private lemma w_nat (e : Rˣ) (n : ℕ) : w e n = (e : R) ^ n := by
  simp [w, zpow_natCast]
private lemma w_neg (e : Rˣ) (n : ℕ) : w e (- (n : ℤ)) = (↑e⁻¹ : R) ^ n := by
  simp [w, zpow_neg, zpow_natCast, ← inv_pow]
private lemma w_add (e : Rˣ) (a b : ℤ) : w e (a+b) = w e a * w e b := by
  simp [w, zpow_add]
private lemma w_zero (e : Rˣ) : w e 0 = 1 := by simp [w]

private lemma decomp (a b : Fin m) :
    (plus h a b).val + m * carry a b = a.val + b.val :=
  Nat.mod_add_div _ _
private lemma idecomp (a b : Fin m) :
    ((plus h a b).val : ℤ) + (m : ℤ) * (carry a b : ℤ) = a.val + b.val := by
  exact_mod_cast decomp h a b

private lemma plus_comm (a b : Fin m) : plus h a b = plus h b a := by
  simp [plus, Nat.add_comm]
private lemma carry_comm (a b : Fin m) : carry a b = carry b a := by
  simp [carry, Nat.add_comm]
private lemma plus_z (a : Fin m) : plus h (z h) a = a := by
  apply Fin.ext
  simp [plus, z, ix, Nat.mod_eq_of_lt a.isLt]
private lemma carry_z (a : Fin m) : carry (z h) a = 0 := by
  simp [carry, z, Nat.div_eq_of_lt a.isLt]
private lemma plus_assoc (a b c : Fin m) :
    plus h (plus h a b) c = plus h a (plus h b c) := by
  apply Fin.ext
  change (((a.val + b.val) % m) + c.val) % m =
    (a.val + (b.val + c.val) % m) % m
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
private lemma carry_assoc (a b c : Fin m) :
    (carry a b : ℤ) + carry (plus h a b) c =
      (carry b c : ℤ) + carry a (plus h b c) := by
  have H := idecomp h a b
  have I := idecomp h b c
  have J := idecomp h (plus h a b) c
  have K := idecomp h a (plus h b c)
  rw [plus_assoc] at J
  have E : (m : ℤ) * ((carry a b : ℤ) + carry (plus h a b) c) =
      (m : ℤ) * ((carry b c : ℤ) + carry a (plus h b c)) := by
    rw [mul_add, mul_add]
    linarith
  exact mul_left_cancel₀ (by exact_mod_cast h.ne') E

private lemma gate_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → R) :
    (∑ b, if b = a then f b else 0) = f a := by simp

private lemma mul_form (e : Rˣ) (a b : SchoofAlg R m) (i r : Fin m) :
    schoofMul e a b i r =
      ∑ j : Fin m, ∑ k : Fin m,
        if plus h j k = r then w e ((i.val : ℤ) * carry j k) * (a i j * b i k)
        else 0 := by
  simp only [schoofMul, Fin.ext_iff, plus, ix, carry, ← Nat.cast_mul, w_nat]

private lemma comul_form (e : Rˣ) (a : SchoofAlg R m) (i j k l : Fin m) :
    schoofComul h e a i j k l =
      if j = l then w e (-((j.val : ℤ) * carry i k)) * a (plus h i k) j
      else 0 := by
  simp only [schoofComul, plus, ix, carry, ← Nat.cast_mul, w_neg]

private lemma gate_dist {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (f : ι → R) :
    (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := by
  split <;> simp_all

private lemma gate_nested {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    (p : ι → Prop) [DecidablePred p] (f : ι → R) :
    (∑ x, if p x then if a = x then f x else 0 else 0) =
      if p a then f a else 0 := by
  rw [← gate_sum a (fun x => if p x then f x else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases H : x = a
  · subst x
    simp
  · simp [H, Ne.symm H]

private lemma rotate_sum {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → R) :
    (∑ x, ∑ a, ∑ b, ∑ c, f x a b c) = ∑ a, ∑ b, ∑ c, ∑ x, f x a b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]

include h in
private lemma mult_assoc (e : Rˣ) (a b c : SchoofAlg R m) :
    schoofMul e (schoofMul e a b) c = schoofMul e a (schoofMul e b c) := by
  funext i r
  simp only [mul_form h, Finset.mul_sum, Finset.sum_mul, ite_mul, mul_ite, zero_mul,
    mul_zero, gate_dist]
  conv_lhs => rw [rotate_sum]
  conv_rhs =>
    rw [← rotate_sum (fun k j y l =>
      if plus h j y = r then
        if plus h l k = y then
          w e ((i.val : ℤ) * carry j y) * (a i j *
            (w e ((i.val : ℤ) * carry l k) * (b i l * c i k)))
        else 0
      else 0)]
    enter [2, k, 2, j]
    rw [Finset.sum_comm]
  simp only [gate_nested, plus_assoc]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  split
  · calc
      _ = w e ((i.val : ℤ) * carry j l + (i.val : ℤ) * carry (plus h j l) k) *
          (a i j * b i l * c i k) := by rw [w_add]; ring
      _ = w e ((i.val : ℤ) * carry l k + (i.val : ℤ) * carry j (plus h l k)) *
          (a i j * b i l * c i k) := by rw [← mul_add, carry_assoc h, mul_add]
      _ = _ := by rw [w_add]; ring
  · rfl

private lemma zero_iff (i : Fin m) : i.val = 0 ↔ i = z h := by
  simp [Fin.ext_iff, z]

include h in
private lemma mult_comm (e : Rˣ) (a b : SchoofAlg R m) :
    schoofMul e a b = schoofMul e b a := by
  funext i r
  simp only [mul_form h]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [plus_comm h k j, carry_comm k j, mul_comm (b i k)]

include h in
private lemma mult_one (e : Rˣ) (a : SchoofAlg R m) :
    schoofMul e schoofOne a = a := by
  funext i r
  simp only [mul_form h, schoofOne, zero_iff h]
  rw [Finset.sum_eq_single (z h)]
  · simp [plus_z, carry_z, w_zero]
  · intro j hj H
    simp [H]
  · simp

private lemma comul_assoc (e : Rˣ) (a : SchoofAlg R m) :
    comulLeft h e (schoofComul h e a) = comulRight h e (schoofComul h e a) := by
  funext i j k l b c
  change (if j = l then (↑e⁻¹ : R) ^ (j.val * carry i k) *
      schoofComul h e a (plus h i k) j b c else 0) =
    (if l = c then (↑e⁻¹ : R) ^ (l.val * carry k b) *
      schoofComul h e a i j (plus h k b) l else 0)
  simp only [← w_neg, Nat.cast_mul, comul_form h]
  by_cases H : j = l <;> by_cases I : l = c
  · subst l
    subst c
    simp only [if_true, ← mul_assoc (w e _) (w e _), ← w_add, plus_assoc]
    congr 2
    rw [← neg_add, ← neg_add, ← mul_add, ← mul_add, carry_assoc h]
  · subst l
    simp [I]
  · subst c
    simp [H]
  · simp [H, I]

private lemma c_left (e : Rˣ) (a : SchoofAlg R m) :
    counitLeft (schoofComul h e a) = a := by
  funext k l
  simp only [counitLeft, zero_iff h, comul_form h]
  rw [Finset.sum_eq_single (z h)]
  · simp [carry_z, w_zero, plus_z]
  · intro x hx E
    simp [E]
  · simp

private lemma c_right (e : Rˣ) (a : SchoofAlg R m) :
    counitRight (schoofComul h e a) = a := by
  funext i j
  simp only [counitRight, zero_iff h, comul_form h]
  rw [Finset.sum_eq_single (z h)]
  · simp [carry_comm i (z h), plus_comm h i (z h), carry_z, w_zero, plus_z]
  · intro x hx E
    simp [E]
  · simp

private lemma tensor_mul_form (e : Rˣ) (a b : SchoofAlg R m) (i r k s : Fin m) :
    schoofTensorMul e (schoofComul h e a) (schoofComul h e b) i r k s =
      ∑ j : Fin m, ∑ l : Fin m,
        if plus h j l = r ∧ plus h j l = s then
          w e (((i.val : ℤ) + k.val) * carry j l) *
            ((w e (-((j.val : ℤ) * carry i k)) * a (plus h i k) j) *
              (w e (-((l.val : ℤ) * carry i k)) * b (plus h i k) l))
        else 0 := by
  simp only [schoofTensorMul, comul_form h]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single l]
    · simp only [if_true, Fin.ext_iff, plus, ix, carry, ← Nat.cast_add, ← Nat.cast_mul, w_nat]
      rw [add_mul]
    · intro v hv H
      simp [Ne.symm H]
    · simp
  · intro v hv H
    simp [Ne.symm H]
  · simp

private lemma comul_mul (e : Rˣ) (a b : SchoofAlg R m) :
    schoofComul h e (schoofMul e a b) =
      schoofTensorMul e (schoofComul h e a) (schoofComul h e b) := by
  funext i r k s
  rw [comul_form h, tensor_mul_form h]
  by_cases H : r = s
  · subst s
    simp only [if_true, and_self, mul_form h, Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    split
    next E =>
      calc
        _ = w e (-((r.val : ℤ) * carry i k) + ((plus h i k).val : ℤ) * carry j l) *
            (a (plus h i k) j * b (plus h i k) l) := by rw [w_add]; ring
        _ = w e (((i.val : ℤ) + k.val) * carry j l +
            (-((j.val : ℤ) * carry i k) + -((l.val : ℤ) * carry i k))) *
            (a (plus h i k) j * b (plus h i k) l) := by
          congr 2
          have A := idecomp h i k
          have B := idecomp h j l
          rw [E] at B
          rw [← A, ← neg_add, ← add_mul, ← B]
          ring
        _ = _ := by simp only [w_add]; ring
    next => rfl
  · simp only [if_neg H]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro l hl
    exact if_neg (fun E => H (E.1.symm.trans E.2))

private lemma comul_one (e : Rˣ) :
    schoofComul h e schoofOne =
      fun _ j _ l => if j.val = 0 ∧ l.val = 0 then 1 else 0 := by
  funext i j k l
  rw [comul_form h]
  by_cases H : j = l
  · subst l
    by_cases J : j.val = 0 <;> simp [schoofOne, J, w_zero]
  · simp only [if_neg H]
    exact (if_neg (fun E => H ((zero_iff h j).1 E.1 |>.trans ((zero_iff h l).1 E.2).symm))).symm

private lemma counit_form (a : SchoofAlg R m) :
    schoofCounit a = ∑ j, a (z h) j := by
  simp only [schoofCounit, zero_iff h, gate_sum]

include h in
private lemma c_mul (e : Rˣ) (a b : SchoofAlg R m) :
    schoofCounit (schoofMul e a b) = schoofCounit a * schoofCounit b := by
  simp only [counit_form h]
  rw [Finset.sum_mul]
  simp only [mul_form h, z, Nat.cast_zero, zero_mul, w_zero, one_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  simp [eq_comm]

include h in
private lemma c_one : schoofCounit (schoofOne (R := R) (m := m)) = 1 := by
  simp [counit_form h, schoofOne, zero_iff h]

private def weighted (C : Fin m → Fin m → R) (I J : Fin m → Fin m)
    (a : SchoofAlg R m) : SchoofAlg R m := fun i j => C i j * a (I i) (J j)

private lemma tensor_weighted (C D : Fin m → Fin m → R) (I J K L : Fin m → Fin m)
    (t : SchoofTensor R m) (i j k l : Fin m) :
    tensorMap (weighted C I J) (weighted D K L) t i j k l =
      t (I i) (J j) (K k) (L l) * (C i j * D k l) := by
  unfold tensorMap
  rw [Finset.sum_eq_single (I i)]
  · rw [Finset.sum_eq_single (J j)]
    · rw [Finset.sum_eq_single (K k)]
      · rw [Finset.sum_eq_single (L l)]
        · simp [weighted, schoofBasis]
        · intro x hx E
          simp [weighted, schoofBasis, Ne.symm E]
        · simp
      · intro x hx E
        simp [weighted, schoofBasis, Ne.symm E]
      · simp
    · intro x hx E
      simp [weighted, schoofBasis, Ne.symm E]
    · simp
  · intro x hx E
    simp [weighted, schoofBasis, Ne.symm E]
  · simp

private lemma id_weighted :
    (id : SchoofAlg R m → _) = weighted (fun _ _ => 1) id id := by
  funext a i j
  simp [weighted]

private lemma neg_of_zero (a : Fin m) (H : a.val = 0) : neg h a = z h := by
  apply Fin.ext
  simp [neg, ix, z, H]

private lemma neg_val_of_pos (a : Fin m) (H : a.val ≠ 0) :
    (neg h a).val = m - a.val := by
  exact Nat.mod_eq_of_lt (by omega)

private lemma plus_neg (a : Fin m) : plus h a (neg h a) = z h := by
  apply Fin.ext
  change (a.val + (neg h a).val) % m = 0
  by_cases H : a.val = 0
  · simp [H, neg_of_zero h a H, z]
  · rw [neg_val_of_pos h a H, Nat.add_sub_of_le a.isLt.le, Nat.mod_self]

private lemma carry_neg (a : Fin m) :
    carry a (neg h a) = if a.val = 0 then 0 else 1 := by
  by_cases H : a.val = 0
  · simp [carry, H, neg_of_zero h a H, z]
  · simp [carry, neg_val_of_pos h a H, Nat.add_sub_of_le a.isLt.le, H, Nat.div_self h]

private def antWeight (e : Rˣ) (i j : Fin m) : R :=
  w e (((neg h j).val : ℤ) * carry i (neg h i) - (i.val : ℤ) * carry j (neg h j))

private lemma ant_form (e : Rˣ) :
    schoofAntipode h e = weighted (antWeight h e) (neg h) (neg h) := by
  funext a i j
  change (if j.val = 0 then a (neg h i) (neg h j)
    else (e : R) ^ ((neg h j).val * carry i (neg h i)) *
      (↑e⁻¹ : R) ^ i.val * a (neg h i) (neg h j)) = _
  by_cases H : j.val = 0
  · rw [if_pos H]
    unfold weighted antWeight
    rw [carry_neg h j, if_pos H, neg_of_zero h j H]
    simp [z, w_zero]
  · simp only [H, if_false, weighted, antWeight, carry_neg, Nat.cast_one, mul_one]
    rw [sub_eq_add_neg, w_add, w_neg, ← Nat.cast_mul, w_nat]

private lemma conv_left_coeff (e : Rˣ) (a : SchoofAlg R m) (i j : Fin m) :
    w e ((i.val : ℤ) * carry j (neg h j)) *
        (w e (-(((neg h j).val : ℤ) * carry i (neg h i))) * a (z h) (neg h j) *
          antWeight h e i j) = a (z h) (neg h j) := by
  unfold antWeight
  rw [show ∀ x y v s : R, x * (y * v * s) = (x * y * s) * v by intros; ring]
  rw [← w_add, ← w_add, show ∀ x y : ℤ, x + -y + (y - x) = 0 by intros; ring]
  rw [w_zero, one_mul]

private lemma neg_invol (a : Fin m) : neg h (neg h a) = a := by
  by_cases H : a.val = 0
  · have E := (zero_iff h a).1 H
    subst a
    simp only [neg_of_zero h (z h) rfl]
  · have E := neg_val_of_pos h a H
    have H' : (neg h a).val ≠ 0 := by omega
    apply Fin.ext
    rw [neg_val_of_pos h (neg h a) H', E]
    omega

private lemma neg_sum (f : Fin m → R) : ∑ j, f (neg h j) = ∑ j, f j :=
  Equiv.sum_comp (⟨neg h, neg h, neg_invol h, neg_invol h⟩ : Fin m ≃ Fin m) f

private lemma conv_l (e : Rˣ) (a : SchoofAlg R m) :
    schoofConv h e (schoofAntipode h e) id a = schoofSmul (schoofCounit a) schoofOne := by
  funext i r
  have E (j l : Fin m) : (j.val + l.val) % m = r.val ↔ plus h j l = r := by
    change (plus h j l).val = r.val ↔ _
    exact Fin.ext_iff.symm
  simp only [schoofConv, ant_form h, id_weighted (R := R) (m := m), tensor_weighted,
    id_eq, mul_one, comul_form h, schoofSmul, schoofOne, ← w_nat, Nat.cast_mul, E]
  change (∑ j : Fin m, ∑ l : Fin m,
    if plus h j l = r then w e ((i.val : ℤ) * carry j l) *
      ((if neg h j = l then
        w e (-(((neg h j).val : ℤ) * carry (neg h i) i)) *
          a (plus h (neg h i) i) (neg h j) else 0) * antWeight h e i j) else 0) = _
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, gate_nested,
    plus_comm h (neg h i) i, carry_comm (neg h i) i, plus_neg,
    conv_left_coeff h, counit_form h, zero_iff h]
  by_cases H : z h = r
  · subst r
    simp [z, neg_sum h]
  · simp [H, Ne.symm H]

private lemma conv_r (e : Rˣ) (a : SchoofAlg R m) :
    schoofConv h e id (schoofAntipode h e) a = schoofSmul (schoofCounit a) schoofOne := by
  funext i r
  have E (j l : Fin m) : (j.val + l.val) % m = r.val ↔ plus h j l = r := by
    change (plus h j l).val = r.val ↔ _
    exact Fin.ext_iff.symm
  simp only [schoofConv, ant_form h, id_weighted (R := R) (m := m), tensor_weighted,
    id_eq, one_mul, comul_form h, schoofSmul, schoofOne, ← w_nat, Nat.cast_mul, E]
  rw [Finset.sum_comm]
  change (∑ l : Fin m, ∑ j : Fin m,
    if plus h j l = r then w e ((i.val : ℤ) * carry j l) *
      ((if j = neg h l then
        w e (-((j.val : ℤ) * carry i (neg h i))) *
          a (plus h i (neg h i)) j else 0) * antWeight h e i l) else 0) = _
  have swap (j l : Fin m) : j = neg h l ↔ neg h l = j := eq_comm
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, swap, gate_nested,
    plus_comm h (neg h _) _, carry_comm (neg h _) _, plus_neg,
    conv_left_coeff h, counit_form h, zero_iff h]
  by_cases H : z h = r
  · subst r
    simp [z, neg_sum h]
  · simp [H, Ne.symm H]

private lemma tensor_project (f : SchoofAlg R m → SchoofAlg R m)
    (F : ∀ a j, f a (z h) j = a (z h) j)
    (t : SchoofTensor R m) (i j l : Fin m) :
    tensorMap f f t i j (z h) l =
      ∑ k : Fin m, ∑ s : Fin m, t k s (z h) l * f (schoofBasis k s) i j := by
  simp only [tensorMap, F, schoofBasis, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_eq_single (z h)]
  · simp
  · intro x hx E
    simp [Ne.symm E]
  · simp

private lemma diag (e e' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m)
    (F : IsExtHopfHom h e e' f) (i j k l : Fin m) (H : l ≠ j) :
    f (schoofBasis i j) k l = 0 := by
  have E := congrFun (congrFun (congrFun (congrFun (F.2.2.2.2.2.1 (schoofBasis i j))
    k) l) (z h)) l
  simp only [tensor_project h f F.2.2.2.2.2.2.2, comul_form h, if_true,
    plus_comm h _ (z h), carry_comm _ (z h), plus_z, carry_z, Int.ofNat_zero,
    mul_zero, neg_zero, w_zero, one_mul, schoofBasis, mul_ite, ite_mul, zero_mul,
    gate_sum] at E
  simpa [H] using E

private lemma row_mul (e : Rˣ) (a b : SchoofAlg R m) (i j k r : Fin m) (x y : R)
    (A : ∀ l, a i l = if l = j then x else 0)
    (B : ∀ l, b i l = if l = k then y else 0) :
    schoofMul e a b i r =
      if plus h j k = r then w e ((i.val : ℤ) * carry j k) * (x * y) else 0 := by
  rw [mul_form h, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp [A, B]
    · intro l hl H
      simp [B, H]
    · simp
  · intro l hl H
    simp [A, H]
  · simp

private lemma basis_mul (e : Rˣ) (i j k : Fin m) :
    schoofMul e (schoofBasis i j) (schoofBasis i k) =
      schoofSmul (w e ((i.val : ℤ) * carry j k)) (schoofBasis i (plus h j k)) := by
  funext p r
  by_cases H : p = i
  · subst p
    have B (s l : Fin m) : (schoofBasis (R := R) i s) i l = if l = s then 1 else 0 := by
      simp [schoofBasis]
    rw [row_mul h e _ _ i j k r 1 1 (B j) (B k)]
    simp [schoofSmul, schoofBasis, eq_comm]
  · simp [schoofMul, schoofBasis, schoofSmul, H]

private lemma coeff_mul (e e' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m)
    (F : IsExtHopfHom h e e' f) (i j k : Fin m) :
    w e ((i.val : ℤ) * carry j k) * f (schoofBasis i (plus h j k)) i (plus h j k) =
      w e' ((i.val : ℤ) * carry j k) *
        (f (schoofBasis i j) i j * f (schoofBasis i k) i k) := by
  have E := congrFun (congrFun (F.2.2.2.1 (schoofBasis i j) (schoofBasis i k)) i) (plus h j k)
  rw [basis_mul h, F.2.1] at E
  have B (s l : Fin m) :
      f (schoofBasis i s) i l = if l = s then f (schoofBasis i s) i s else 0 := by
    split
    next H => rw [H]
    next H => exact diag h e e' f F i s i l H
  rw [row_mul h e' _ _ i j k _ _ _ (B j) (B k), if_pos rfl] at E
  exact E

private lemma classification_forward (hm : 2 ≤ m) (e e' : Rˣ)
    (f : SchoofAlg R m → SchoofAlg R m) (F : IsExtHopfHom h e e' f) :
    ∃ u : Rˣ, e' = e * u ^ m := by
  let i : Fin m := ⟨1, by omega⟩
  let c (j : Fin m) := f (schoofBasis i j) i j
  have step (j : Fin m) :
      w e (carry j i : ℤ) * c (plus h j i) =
        w e' (carry j i : ℤ) * (c j * c i) := by
    simpa [i, c] using coeff_mul h e e' f F i j i
  have zero : c (z h) = 1 := by
    change f (schoofBasis i ⟨0, h⟩) i ⟨0, h⟩ = 1
    rw [F.2.2.2.2.2.2.1 i]
    simp [schoofBasis]
  have powers (n : ℕ) (hn : n < m) : c ⟨n, hn⟩ = (c i) ^ n := by
    induction n with
    | zero => simpa [z] using zero
    | succ n ih =>
      have hn' : n < m := by omega
      let j : Fin m := ⟨n, hn'⟩
      have P : plus h j i = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      have C : carry j i = 0 := Nat.div_eq_of_lt hn
      have I : c j = (c i) ^ n := ih hn'
      simpa only [P, C, Nat.cast_zero, w_zero, one_mul, I, pow_succ] using step j
  let j : Fin m := ⟨m - 1, by omega⟩
  have A : j.val + i.val = m := by simp [i, j, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have C : carry j i = 1 := by simp [carry, A, Nat.div_self h]
  have P : plus h j i = z h := by
    apply Fin.ext
    change (j.val + i.val) % m = 0
    simp [A]
  have E : (e : R) = (e' : R) * (c i) ^ m := by
    have T := step j
    rw [C, P, zero, mul_one, powers (m - 1) j.isLt, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ m)] at T
    simpa only [w_nat e 1, w_nat e' 1, pow_one] using T
  have U : IsUnit ((c i) ^ m) := isUnit_of_mul_isUnit_right (E ▸ e.isUnit)
  obtain ⟨u, hu⟩ := (isUnit_pow_iff h.ne').1 U
  have V : e = e' * u ^ m := by
    apply Units.ext
    simpa [hu] using E
  refine ⟨u⁻¹, ?_⟩
  rw [V, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]

private lemma w_change (e u : Rˣ) (n : ℤ) :
    w (e * u ^ m) n = w e n * w u ((m : ℤ) * n) := by
  simp [w, mul_zpow, zpow_mul, zpow_natCast]

private def scale (u : Rˣ) : SchoofAlg R m → SchoofAlg R m :=
  weighted (fun i j => w u ((i.val : ℤ) * j.val)) id id

private lemma scale_hom (e u : Rˣ) :
    IsExtHopfHom h (e * u ^ m) e (scale u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    funext i j
    simp [scale, weighted, schoofAdd, mul_add]
  · intro r a
    funext i j
    simp [scale, weighted, schoofSmul, mul_left_comm]
  · funext i j
    by_cases H : j.val = 0 <;> simp [scale, weighted, schoofOne, H, w_zero]
  · intro a b
    funext i r
    simp only [scale, weighted, id_eq, mul_form h, Finset.mul_sum, mul_ite, mul_zero,
      w_change]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    split
    next H =>
      have E :
          (i.val : ℤ) * r.val + (m : ℤ) * ((i.val : ℤ) * carry j k) =
            (i.val : ℤ) * j.val + (i.val : ℤ) * k.val := by
        have A := idecomp h j k
        rw [H] at A
        linear_combination (i.val : ℤ) * A
      calc
        _ = w e ((i.val : ℤ) * carry j k) *
            (w u ((i.val : ℤ) * r.val + (m : ℤ) * ((i.val : ℤ) * carry j k)) *
              (a i j * b i k)) := by rw [w_add]; ring
        _ = _ := by rw [E, w_add]; ring
    next => rfl
  · intro a
    simp [counit_form h, scale, weighted, z, w_zero]
  · intro a
    funext i j k l
    simp only [scale, tensor_weighted, id_eq, comul_form h, weighted, w_change, ite_mul, zero_mul]
    by_cases H : j = l
    · subst l
      simp only [if_true]
      have E :
          ((plus h i k).val : ℤ) * j.val =
            (m : ℤ) * (-((j.val : ℤ) * carry i k)) +
              ((i.val : ℤ) * j.val + (k.val : ℤ) * j.val) := by
        linear_combination (j.val : ℤ) * idecomp h i k
      rw [E, w_add, w_add]
      ring
    · simp [H]
  · intro i
    funext k l
    by_cases H : l = z h
    · subst l
      simp [scale, weighted, z, w_zero]
    · change l ≠ (⟨0, h⟩ : Fin m) at H
      simp [scale, weighted, schoofBasis, H]
  · intro a j
    simp [scale, weighted, w_zero]

private lemma scale_inverse (u : Rˣ) (a : SchoofAlg R m) :
    scale u (scale u⁻¹ a) = a := by
  funext i j
  simp only [scale, weighted, id_eq]
  rw [← mul_assoc, show ∀ n : ℤ, w u⁻¹ n = w u (-n) by simp [w, inv_zpow']]
  rw [← w_add, add_neg_cancel, w_zero, one_mul]

private lemma classification (hm : 2 ≤ m) (e e' : Rˣ) :
    (∃ f, IsExtHopfIso (R := R) (Nat.lt_of_lt_of_le (by decide) hm) e e' f) ↔
      ∃ u : Rˣ, e' = e * u ^ m := by
  let h : 0 < m := by omega
  constructor
  · rintro ⟨f, H⟩
    exact classification_forward h hm e e' f H.1
  · rintro ⟨u, rfl⟩
    have H : (e * u ^ m) * (u⁻¹) ^ m = e := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    refine ⟨scale u⁻¹, ?_, scale u, scale_hom h e u, ?_, ?_⟩
    · simpa only [H] using scale_hom h (e * u ^ m) u⁻¹
    · exact scale_inverse u
    · intro a
      simpa only [inv_inv] using scale_inverse u⁻¹ a

private lemma split_iff (hm : 2 ≤ m) (e : Rˣ) :
    (∃ f, IsExtHopfIso (R := R) (Nat.lt_of_lt_of_le (by decide) hm) e 1 f) ↔
      ∃ u : Rˣ, e = u ^ m := by
  rw [classification hm]
  constructor
  · rintro ⟨u, H⟩
    refine ⟨u⁻¹, ?_⟩
    rw [inv_pow]
    calc
      e = (e * u ^ m) * (u ^ m)⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = (u ^ m)⁻¹ := by rw [← H, one_mul]
  · rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, by rw [← mul_pow, mul_inv_cancel, one_pow]⟩

private lemma field_split {k : Type} [Field k] {p : ℕ} (hp : Nat.Prime p)
    (F : ∀ y : k, ∃ x : k, x ^ p = y) (e : kˣ) :
    ∃ f, IsExtHopfIso hp.pos e 1 f := by
  obtain ⟨x, hx⟩ := F e
  have H : x ≠ 0 := by
    intro E
    rw [E, zero_pow hp.ne_zero] at hx
    exact e.ne_zero hx.symm
  apply (split_iff hp.two_le e).2
  exact ⟨Units.mk0 x H, Units.ext hx.symm⟩

private lemma first_order {p : ℕ} (hp : Nat.Prime p)
    (N : ∀ x : R, (p : R) * x = 0 → x = 0)
    (D : ∀ x : R, (p : R) ∣ x ^ p → (p : R) ∣ x)
    (a : R) (q : Rˣ) (H : (q : R) = 1 + (p : R) * a)
    (S : ∃ f, IsExtHopfIso hp.pos q 1 f) : (p : R) ∣ a := by
  by_cases U : (p : R) ∣ 1
  · exact U.trans (one_dvd a)
  obtain ⟨u, hu⟩ := (split_iff hp.two_le q).1 S
  have E : (u : R) ^ p = 1 + (p : R) * a := by simpa [hu] using H
  let I : Ideal R := Ideal.span {(p : R)}
  have Iproper : I ≠ ⊤ := by
    intro T
    exact U (Ideal.mem_span_singleton.1 (show (1 : R) ∈ I by rw [T]; trivial))
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 Iproper
  let φ : R →+* R ⧸ I := Ideal.Quotient.mk I
  have P : φ (p : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have C : (p : R ⧸ I) = 0 := by simpa only [map_natCast] using P
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 C
  have V : φ (u : R) ^ p = 1 := by
    simpa only [map_pow, map_add, map_one, map_mul, P, zero_mul, add_zero] using congrArg φ E
  have W : φ (((u : R) - 1) ^ p) = 0 := by
    rw [map_pow, map_sub, map_one, sub_pow_char, V, one_pow, sub_self]
  obtain ⟨b, hb⟩ := D ((u : R) - 1)
    (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 W))
  have F : (u : R) = 1 + (p : R) * b := by linear_combination hb
  obtain ⟨d, hd⟩ := sq_dvd_add_pow_sub_sub ((p : R) * b) (1 : R) p
  rw [← F, E, one_pow, one_mul, one_pow] at hd
  refine ⟨b + b ^ 2 * d, sub_eq_zero.1 (N _ ?_)⟩
  linear_combination hd

end OMA.SchoofProof

open OMA.SchoofProof

theorem OMA.solution : type_of% @OMA.S_mo_432381.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ m h e
    exact ⟨mult_assoc h e, mult_comm h e, mult_one h e, comul_assoc h e, c_left h e,
      c_right h e, comul_mul h e, comul_one h e, c_mul h e, c_one h, conv_l h e, conv_r h e⟩
  · intro R _ m hm e e'
    exact classification hm e e'
  · intro R _ m hm e
    exact split_iff hm e
  · intro k _ p hp F e
    exact field_split hp F e
  · intro R _ p hp N D
    refine ⟨first_order hp N D, ?_⟩
    intro U q H S
    apply U
    exact first_order hp N D 1 q (by simpa only [mul_one] using H) S
