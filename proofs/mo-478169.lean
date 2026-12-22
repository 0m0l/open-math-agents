import OMAStatements.S_mo_478169

/- A counterexample on the free F₂-algebra in two generators. Word length becomes the
   Frobenius degree of an additive polynomial acting on an algebraically closed valued
   field modulo its valuation ring. A Schur complement then gives the dual-number map.
   Credit: @pmaster. -/

namespace WehrungSchur

def pick {D : Type*} [Zero D] (b : Bool) (x : D) : D := if b then x else 0

/-- Ordered cancellation in the product of two Schur complements. `t'` and `u'`
need only one-sided inverses. In particular this lemma works for ordinary matrices. -/
theorem schur_mul {D : Type*} [Ring D] (p q : Bool) (h j a b c d t u t' u' : D)
    (ht : t' * t = 1) (hu : u * u' = 1) :
    (pick q h + pick p j + a * d) -
      (pick p c + a * u) * (u' * t') * (pick q b + t * d) =
      pick q (h - a * t' * b) + pick p (j - c * u' * d) -
      pick p (pick q (c * u' * t' * b)) := by
  have h₁ : a * u * (u' * t') * (t * d) = a * d := by
    calc
      _ = a * (u * u') * (t' * t) * d := by noncomm_ring
      _ = _ := by simp [ht, hu]
  have h₂ : c * (u' * t') * (t * d) = c * u' * d := by
    calc
      _ = c * u' * (t' * t) * d := by noncomm_ring
      _ = _ := by simp [ht]
  have h₃ : a * u * (u' * t') * b = a * t' * b := by
    calc
      _ = a * (u * u') * t' * b := by noncomm_ring
      _ = _ := by simp [hu]
  cases p <;> cases q <;> simp [pick, add_mul, mul_add, h₁, h₂, h₃]
  all_goals noncomm_ring

/-- The change in the inverse after adjoining one, in multiplication order. -/
theorem successor_resolvent {D : Type*} [Ring D] (t i j : D)
    (ht : i * t = 1) (hj : (1 + t) * j = 1) : i - j = i * j := by
  calc
    i - j = i * ((1 + t) * j) - (i * t) * j := by rw [ht, hj, mul_one, one_mul]
    _ = i * j := by noncomm_ring

/-- The commutator witness is nonzero already over an arbitrary division ring. -/
theorem witness_ne_zero {D : Type*} [DivisionRing D] (x z : D)
    (hx : x ≠ 0) (hz : z ≠ 0) :
    1 - z * (x * z + z * x)⁻¹ * x ≠ 0 := by
  intro h
  have he := (sub_eq_zero.mp h).symm
  have hi : (x * z + z * x)⁻¹ = z⁻¹ * x⁻¹ := by
    calc
      _ = (z⁻¹ * z) * (x * z + z * x)⁻¹ * (x * x⁻¹) := by simp [hx, hz]
      _ = z⁻¹ * (z * (x * z + z * x)⁻¹ * x) * x⁻¹ := by noncomm_ring
      _ = _ := by rw [he, mul_one]
  have hw : x * z + z * x = x * z := by simpa [mul_inv_rev] using congrArg Inv.inv hi
  have hw' : x * z + z * x = x * z + 0 := by simpa using hw
  exact (mul_ne_zero hz hx) (add_left_cancel hw')

/-- The dual-number endpoint of the construction. -/
theorem counterexample_of_derivative {R : Type} [Ring R] (aug : R →+* ZMod 2)
    (d : R → ZMod 2) (hm : ∀ a b, d (a * b) = aug a * d b + d a * aug b)
    (hs : ∀ a, d (1 + a) = d a) (x z : R) (hx : aug x = 0) (hz : aug z = 0)
    (hc : d (x * z + z * x) ≠ 0) :
    ¬ (∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ a b, f (a * b) = f a * f b) → (∀ a, f (1 + a) = 1 + f a) →
      ∀ a b, f (a + b) = f a + f b) := by
  intro hall
  let f (a : R) : TrivSqZeroExt (ZMod 2) (ZMod 2) := ⟨aug a, d a⟩
  have hfm (a b : R) : f (a * b) = f a * f b := by
    apply TrivSqZeroExt.ext
    · exact aug.map_mul a b
    · change d (a * b) = aug a * d b + d a * aug b
      exact hm a b
  have hfs (a : R) : f (1 + a) = 1 + f a := by
    apply TrivSqZeroExt.ext
    · change aug (1 + a) = 1 + aug a
      simp
    · change d (1 + a) = 0 + d a
      rw [hs, zero_add]
  have hadd := congrArg TrivSqZeroExt.snd
    (hall R (TrivSqZeroExt (ZMod 2) (ZMod 2)) f hfm hfs (x * z) (z * x))
  change d (x * z + z * x) = d (x * z) + d (z * x) at hadd
  exact hc (by simpa [hm, hx, hz] using hadd)

open scoped Ring

/-- The two normalized off-diagonal entries lie in the ring of strictly negative
degree series. Keeping that ring abstract also applies to ordinary Laurent matrices. -/
structure Model (R D : Type*) [Ring R] [Ring D] where
  aug : R →+* ZMod 2
  T : R →+* D
  diagonal_unit : ∀ a ≠ 0, IsUnit (T a)
  A : R →+ D
  B : R →+ D
  h : R →+ D
  A_one : A 1 = 0
  B_one : B 1 = 0
  h_one : h 1 = 0
  A_mul : ∀ a b, A (a*b) = pick (decide (aug a = 1)) (A b) + A a * T b
  B_mul : ∀ a b, B (a*b) = pick (decide (aug b = 1)) (B a) + T a * B b
  h_mul : ∀ a b, h (a*b) = pick (decide (aug b = 1)) (h a) + pick (decide (aug a = 1)) (h b) + A a * B b
  negDegree : NonUnitalSubring D
  left_small : ∀ a, A a * (T a)⁻¹ʳ ∈ negDegree
  right_small : ∀ a, (T a)⁻¹ʳ * B a ∈ negDegree

namespace Model

variable {R D : Type*} [Ring R] [Ring D] (M : Model R D)

noncomputable def E (a : R) : D := M.h a - M.A a * (M.T a)⁻¹ʳ * M.B a

private theorem pick_map (k : D →+ ZMod 2) (p : ZMod 2) (v : D) :
    k (pick (decide (p = 1)) v) = p * k v := by
  have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain rfl | rfl := binary p <;> simp [pick]

theorem E_mul (k : D →+ ZMod 2) (kill : ∀ v ∈ M.negDegree, k v = 0) (a b : R) :
    k (M.E (a*b)) = M.aug a * k (M.E b) + k (M.E a) * M.aug b := by
  by_cases ha : a = 0
  · simp [ha, E]
  by_cases hb : b = 0
  · simp [hb, E]
  have hTa := M.diagonal_unit a ha
  have hTb := M.diagonal_unit b hb
  have eqn := schur_mul (decide (M.aug a = 1)) (decide (M.aug b = 1))
    (M.h a) (M.h b) (M.A a) (M.B a) (M.A b) (M.B b) (M.T a) (M.T b)
    (M.T a)⁻¹ʳ (M.T b)⁻¹ʳ (Ring.inverse_mul_cancel _ hTa) (Ring.mul_inverse_cancel _ hTb)
  have small := M.negDegree.mul_mem (M.left_small b) (M.right_small a)
  have vanish : k (M.A b * (M.T b)⁻¹ʳ * (M.T a)⁻¹ʳ * M.B a) = 0 := by
    apply kill
    simpa only [mul_assoc] using small
  simp only [E, M.h_mul, M.A_mul, M.B_mul, map_mul, Ring.inverse_mul (Or.inl hTa), eqn, map_sub, map_add,
    pick_map, vanish, mul_zero, sub_zero]
  ring

theorem E_succ (k : D →+ ZMod 2) (kill : ∀ v ∈ M.negDegree, k v = 0) (a : R) :
    k (M.E (1+a)) = k (M.E a) := by
  by_cases ha : a = 0
  · simp [ha, E, M.A_one, M.h_one]
  by_cases hs : 1 + a = 0
  · have hA : M.A a = 0 := by simpa [M.A_one] using congrArg M.A hs
    simp [E, M.A_one, M.h_one, M.B_one, hA]
  have hTa := M.diagonal_unit a ha
  have hTs : IsUnit (1 + M.T a) := by simpa using M.diagonal_unit (1+a) hs
  have eqn := successor_resolvent (M.T a) (M.T a)⁻¹ʳ (1 + M.T a)⁻¹ʳ
    (Ring.inverse_mul_cancel _ hTa) (Ring.mul_inverse_cancel _ hTs)
  have small := M.negDegree.mul_mem (M.left_small a) (M.right_small (1+a))
  have vanish : k (M.A a * ((M.T a)⁻¹ʳ * (1 + M.T a)⁻¹ʳ) * M.B a) = 0 := by
    apply kill
    simpa [M.B_one, mul_assoc] using small
  have diff : M.E (1+a) - M.E a = M.A a * ((M.T a)⁻¹ʳ * (1+M.T a)⁻¹ʳ) * M.B a := by
    simp only [E, map_add, map_one, M.A_one, M.B_one, M.h_one, zero_add, ← eqn]
    noncomm_ring
  apply sub_eq_zero.mp
  rw [← map_sub, diff, vanish]

end Model

end WehrungSchur

namespace WehrungPaths

abbrev F := ZMod 2
abbrev P := FreeAlgebra F Bool

noncomputable section

variable {D : Type*} [Ring D] [Algebra F D]

abbrev Dual (D : Type*) := TrivSqZeroExt D D
abbrev Mat (D : Type*) := Matrix (Fin 2) (Fin 2) (Dual D)

def aug : P →ₐ[F] F := FreeAlgebra.lift F (fun _ => 0)
def T (x z : D) : P →ₐ[F] D := FreeAlgebra.lift F (fun b => if b then z else x)

def GX (x : D) : Mat D := !![0, 1; 0, TrivSqZeroExt.inl x]
def GZ (z : D) : Mat D := !![0, 0; TrivSqZeroExt.inr 1, TrivSqZeroExt.inl z]
def ev (x z : D) : P →ₐ[F] Mat D := FreeAlgebra.lift F (fun b => if b then GZ z else GX x)

private theorem binary (v : F) : v = 0 ∨ v = 1 := by revert v; decide

theorem diagonals (x z : D) (a : P) :
    ((ev x z a) 0 0).fst = algebraMap F D (aug a) ∧ ((ev x z a) 1 0).fst = 0 ∧
    ((ev x z a) 1 1).fst = T x z a := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    obtain rfl | rfl := binary r <;> simp
  | grade1 v =>
    cases v <;> simp [ev, T, aug, GX, GZ, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb =>
    obtain ⟨ha₁, ha₂, ha₃⟩ := ha
    obtain ⟨hb₁, hb₂, hb₃⟩ := hb
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃]
  | add a b ha hb =>
    obtain ⟨ha₁, ha₂, ha₃⟩ := ha
    obtain ⟨hb₁, hb₂, hb₃⟩ := hb
    simp [map_add, Matrix.add_apply, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃]

def A (x z : D) : P →+ D where
  toFun a := ((ev x z a) 0 1).fst
  map_zero' := by simp
  map_add' a b := by simp

def B (x z : D) : P →+ D where
  toFun a := ((ev x z a) 1 0).snd
  map_zero' := by simp
  map_add' a b := by simp

def h (x z : D) : P →+ D where
  toFun a := ((ev x z a) 0 0).snd
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem A_one (x z : D) : A x z 1 = 0 := by simp [A]
@[simp] theorem B_one (x z : D) : B x z 1 = 0 := by simp [B]
@[simp] theorem h_one (x z : D) : h x z 1 = 0 := by simp [h]

theorem A_mul (x z : D) (a b : P) : A x z (a*b) =
    algebraMap F D (aug a) * A x z b + A x z a * T x z b := by
  simp [A, Matrix.mul_apply, Fin.sum_univ_two, (diagonals x z a).1, (diagonals x z b).2.2]

theorem B_mul (x z : D) (a b : P) : B x z (a*b) =
    B x z a * algebraMap F D (aug b) + T x z a * B x z b := by
  change (((ev x z) (a*b)) 1 0).snd = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.snd_add]
  change (((ev x z) a 1 0).fst * ((ev x z) b 0 0).snd +
    ((ev x z) a 1 0).snd * ((ev x z) b 0 0).fst) +
    (((ev x z) a 1 1).fst * ((ev x z) b 1 0).snd +
    ((ev x z) a 1 1).snd * ((ev x z) b 1 0).fst) = _
  simp [B, (diagonals x z a).2.1, (diagonals x z b).1,
    (diagonals x z a).2.2, (diagonals x z b).2.1]

theorem h_mul (x z : D) (a b : P) : h x z (a*b) =
    h x z a * algebraMap F D (aug b) + algebraMap F D (aug a) * h x z b + A x z a * B x z b := by
  change (((ev x z) (a*b)) 0 0).snd = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.snd_add]
  change (((ev x z) a 0 0).fst * ((ev x z) b 0 0).snd +
    ((ev x z) a 0 0).snd * ((ev x z) b 0 0).fst) +
    (((ev x z) a 0 1).fst * ((ev x z) b 1 0).snd +
    ((ev x z) a 0 1).snd * ((ev x z) b 1 0).fst) = _
  simp [A, B, h, (diagonals x z a).1, (diagonals x z b).1,
    (diagonals x z b).2.1, add_comm]

def X : P := FreeAlgebra.ι F false
def Z : P := FreeAlgebra.ι F true
def C : P := X * Z + Z * X

theorem witness (x z : D) :
    h x z C = 1 ∧ A x z C = z ∧ B x z C = x ∧ T x z C = x*z + z*x := by
  simp [C, X, Z, map_add, A, B, h, T, ev,
    FreeAlgebra.lift_ι_apply, GX, GZ]

end
end WehrungPaths

namespace WehrungPaths

open WehrungSchur
open scoped Ring

noncomputable section

variable {D : Type*} [Ring D] [Algebra F D]

private theorem pick_left (u : F) (v : D) : algebraMap F D u * v = pick (decide (u=1)) v := by
  have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases binary u with rfl | rfl <;> simp [pick]

private theorem pick_right (u : F) (v : D) : v * algebraMap F D u = pick (decide (u=1)) v := by
  have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases binary u with rfl | rfl <;> simp [pick]

/-- Suffices to construct the evaluated free algebra with the two degree estimates
and a linear functional separating the explicitly evaluated degree-zero witness. -/
theorem counterexample_of_embedding (x z : D) (I : NonUnitalSubring D)
    (unit_diag : ∀ a : P, a ≠ 0 → IsUnit (T x z a))
    (left_bound : ∀ a : P, A x z a * (T x z a)⁻¹ʳ ∈ I)
    (right_bound : ∀ a : P, (T x z a)⁻¹ʳ * B x z a ∈ I)
    (k : D →+ F) (kill : ∀ v ∈ I, k v = 0)
    (nonzero : k (1 - z * (x*z+z*x)⁻¹ʳ * x) ≠ 0) :
    ¬ (∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ a b, f (a * b) = f a * f b) → (∀ a, f (1 + a) = 1 + f a) →
      ∀ a b, f (a + b) = f a + f b) := by
  have aa (a : P) : aug.toRingHom a = aug a := rfl
  have tt (a : P) : (T x z).toRingHom a = T x z a := rfl
  let M : Model P D := {
    aug := aug.toRingHom, T := (T x z).toRingHom, diagonal_unit := unit_diag,
    A := A x z, B := B x z, h := h x z,
    A_one := A_one x z, B_one := B_one x z, h_one := h_one x z,
    A_mul := fun a b => by rw [aa, tt]; simpa only [pick_left] using (A_mul x z a b),
    B_mul := fun a b => by rw [aa, tt]; simpa only [pick_right] using (B_mul x z a b),
    h_mul := fun a b => by rw [aa, aa]; simpa only [pick_left, pick_right] using (h_mul x z a b),
    negDegree := I, left_small := left_bound, right_small := right_bound }
  apply counterexample_of_derivative aug.toRingHom (fun a => k (M.E a)) (M.E_mul k kill)
    (M.E_succ k kill) X Z
  · simp [aug, X, FreeAlgebra.lift_ι_apply]
  · simp [aug, Z, FreeAlgebra.lift_ι_apply]
  · change k (h x z C - A x z C * (T x z C)⁻¹ʳ * B x z C) ≠ 0
    obtain ⟨hh, ha, hb, ht⟩ := witness x z
    simpa only [hh, ha, hb, ht] using nonzero

end
end WehrungPaths

namespace WehrungValued

noncomputable section

abbrev F := ZMod 2
variable {L G : Type*} [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero G]
variable (v : Valuation L G)

def integral : Submodule F L where
  carrier := {x | v x ≤ 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (v.map_add x y).trans (max_le hx hy)
  smul_mem' r x hx := by
    have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
    obtain rfl | rfl := binary r
    · simp
    · simpa using hx

abbrev V := L ⧸ integral v
abbrev End := Module.End F (V v)

private theorem compare {a b : L} (hab : (integral v).mkQ a = (integral v).mkQ b) :
    v a ≤ max 1 (v b) := by
  have h : v (a-b) ≤ 1 := (Submodule.Quotient.eq (integral v)).mp hab
  simpa only [sub_add_cancel] using (v.map_add (a-b) b).trans (max_le_max_right (v b) h)

def height (a : V v) : G := max 1 (v ((integral v).mkQ_surjective a).choose)

@[simp] theorem height_mk (a : L) : height v ((integral v).mkQ a) = max 1 (v a) := by
  let r := ((integral v).mkQ_surjective ((integral v).mkQ a)).choose
  have hr : (integral v).mkQ r = (integral v).mkQ a :=
    ((integral v).mkQ_surjective ((integral v).mkQ a)).choose_spec
  change max 1 (v r) = max 1 (v a)
  exact le_antisymm (max_le (le_max_left ..) (compare v hr))
    (max_le (le_max_left ..) (compare v hr.symm))

@[simp] theorem height_zero : height v 0 = 1 := by
  simpa only [map_zero, max_eq_left zero_le_one] using height_mk v 0

theorem height_gt {a : V v} (h : a ≠ 0) : 1 < height v a := by
  obtain ⟨x, rfl⟩ := (integral v).mkQ_surjective a
  rw [height_mk, lt_max_iff]
  apply Or.inr
  by_contra! contra
  exact h ((Submodule.Quotient.mk_eq_zero _).mpr contra)

theorem height_add (a b : V v) : height v (a+b) ≤ max (height v a) (height v b) := by
  obtain ⟨x, rfl⟩ := (integral v).mkQ_surjective a
  obtain ⟨y, rfl⟩ := (integral v).mkQ_surjective b
  rw [← map_add, height_mk, height_mk, height_mk]
  exact max_le ((le_max_left ..).trans (le_max_left ..)) <|
    (v.map_add x y).trans (max_le_max (le_max_right ..) (le_max_right ..))

@[simp] theorem height_neg (a : V v) : height v (-a) = height v a := by
  obtain ⟨x, rfl⟩ := (integral v).mkQ_surjective a
  rw [← map_neg, height_mk, height_mk, v.map_neg]

def small : NonUnitalSubring (End v) where
  carrier := {f | ∀ w ≠ 0, height v (f w) < height v w}
  zero_mem' := fun w hw => by simpa using height_gt v hw
  add_mem' {f g} hf hg w hw := (height_add v _ _).trans_lt (max_lt (hf w hw) (hg w hw))
  neg_mem' {f} hf w hw := by simpa using hf w hw
  mul_mem' {f g} hf hg w hw := by
    change height v (f (g w)) < height v w
    by_cases h : g w = 0
    · simpa [h] using height_gt v hw
    · exact (hf (g w) h).trans (hg w hw)

/-- Separate one operator from the additive subspace of strictly lowering operators. -/
theorem separate (e : End v) (he : e ∉ small v) :
    ∃ k : End v →+ F, (∀ a ∈ small v, k a = 0) ∧ k e ≠ 0 := by
  let W : Submodule F (End v) := {
    carrier := small v, zero_mem' := (small v).zero_mem, add_mem' := (small v).add_mem,
    smul_mem' := fun r f hf => by
      have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
      obtain rfl | rfl := binary r <;> simp [hf] }
  have h : W.mkQ e ≠ 0 := fun h => he ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨k, hk⟩ := Module.Projective.exists_dual_ne_zero F h
  refine ⟨(k.comp W.mkQ).toAddMonoidHom, ?_, hk⟩
  intro a ha
  change k (W.mkQ a) = 0
  rw [show W.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero W).mpr ha, map_zero]

end
end WehrungValued

namespace WehrungPaths

noncomputable section

def word (w : List Bool) : P := (w.map (FreeAlgebra.ι F)).prod

@[simp] theorem word_nil : word [] = 1 := rfl
@[simp] theorem word_cons (b : Bool) (w : List Bool) : word (b::w) = FreeAlgebra.ι F b * word w := rfl
@[simp] theorem word_append (w s : List Bool) : word (w++s) = word w * word s := by simp [word]

theorem A_word_cons {D : Type*} [Ring D] [Algebra F D] (x z : D) (b : Bool) (w : List Bool) :
    A x z (word (b::w)) = if b then 0 else T x z (word w) := by
  rw [word_cons, A_mul]
  cases b <;> simp [aug, A, ev, GX, GZ, FreeAlgebra.lift_ι_apply]

theorem B_word_snoc {D : Type*} [Ring D] [Algebra F D] (x z : D) (b : Bool) (w : List Bool) :
    B x z (word (w++[b])) = if b then T x z (word w) else 0 := by
  rw [word_append, B_mul]
  cases b <;> simp [aug, B, ev, GX, GZ, FreeAlgebra.lift_ι_apply]

theorem words (a : P) : ∃ S : Finset (List Bool), a = ∑ w ∈ S, word w := by
  classical
  let e : P ≃ₐ[F] MonoidAlgebra F (FreeMonoid Bool) := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  let p := e a
  use p.coeff.support
  have hinv := e.symm_apply_apply a
  change MonoidAlgebra.lift F P (FreeMonoid Bool) (FreeMonoid.lift (FreeAlgebra.ι F)) p = a at hinv
  rw [← hinv, MonoidAlgebra.lift_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hn : p.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rw [(binary _).resolve_left hn, one_smul]
  rw [FreeMonoid.lift_apply]
  rfl

def bits : List Bool → ℕ
  | [] => 0
  | b::w => b.toNat + 2 * bits w

theorem bits_injective {a b : List Bool} (hl : a.length = b.length) (hb : bits a = bits b) : a = b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons c a ih =>
    cases b with
    | nil => simp at hl
    | cons d b =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases c <;> cases d <;> simp [bits] at hb ⊢ <;> first | exact ih hl (by omega) | omega

open Polynomial

def wordPoly (S : Finset (List Bool)) : Polynomial (Polynomial F) :=
  ∑ w ∈ S, monomial (2^w.length) (Polynomial.X ^ bits w : Polynomial F)

theorem wordPoly_tag {S : Finset (List Bool)} {w : List Bool} (hw : w ∈ S) :
    ((wordPoly S).coeff (2^w.length)).coeff (bits w) = 1 := by
  classical
  simp only [wordPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single w]
  · simp
  · intro j hj hn
    by_cases h : 2 ^ j.length = 2 ^ w.length
    · have hlen : j.length = w.length := (Nat.pow_right_injective (by decide : 2 ≤ 2)) h
      have hbits : bits j ≠ bits w := fun hb => hn (bits_injective hlen hb)
      simp [h, coeff_X_pow, Ne.symm hbits]
    · simp [h]
  · simp [hw]

theorem wordPoly_degree {S : Finset (List Bool)} {w : List Bool} (hw : w ∈ S)
    (hm : ∀ j ∈ S, j.length ≤ w.length) : (wordPoly S).natDegree = 2 ^ w.length := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [wordPoly, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have h : 2 ^ j.length < n := (Nat.pow_le_pow_right (by decide : 0 < 2) (hm j hj)).trans_lt hn
    simp [coeff_monomial, h.ne]
  · apply le_natDegree_of_ne_zero
    intro h
    have := wordPoly_tag hw
    simp [h] at this

end
end WehrungPaths

namespace WehrungValued

open WehrungPaths Polynomial
noncomputable section

variable {L G : Type*} [Field L] [Algebra F L] [CharP L 2] [LinearOrderedCommGroupWithZero G]
variable (v : Valuation L G)

def scaledSquare (u : L) : L →ₗ[F] L where
  toFun y := u * y ^ 2
  map_add' a b := by rw [add_pow_char, mul_add]
  map_smul' r a := by
    have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases binary r with rfl | rfl <;> simp

def op (u : L) (hu : v u ≤ 1) : End v :=
  (integral v).mapQ (integral v) (scaledSquare u) fun y hy => by
    change v (u * y^2) ≤ 1
    rw [map_mul, map_pow]
    exact mul_le_one₀ hu zero_le (pow_le_one₀ zero_le hy)

@[simp] theorem op_mk (u : L) (hu : v u ≤ 1) (y : L) :
    op v u hu ((integral v).mkQ y) = (integral v).mkQ (u*y^2) := rfl

def xx : End v := op v 1 (by simp)
def zz (u : L) (hu : v u = 1) : End v := op v u hu.le

variable {u : L} (hu : v u = 1)

theorem T_word (w : List Bool) (y : L) :
    T (xx v) (zz v u hu) (word w) ((integral v).mkQ y) =
    (integral v).mkQ (u ^ bits w * y ^ (2 ^ w.length)) := by
  induction w with
  | nil => simp [bits]
  | cons b w ih =>
    rw [word_cons, map_mul, Module.End.mul_apply, ih]
    have h : 2 * bits w = bits w * 2 := Nat.mul_comm ..
    cases b <;> simp only [T, FreeAlgebra.lift_ι_apply, Bool.false_eq_true, if_false, if_true,
      xx, zz, op_mk, bits, Bool.toNat_false, Bool.toNat_true, zero_add, h, pow_add,
      List.length_cons, pow_mul, mul_pow, one_mul, pow_one]
    all_goals congr 1
    all_goals ring

theorem height_T_word (w : List Bool) (q : V v) :
    height v (T (xx v) (zz v u hu) (word w) q) = height v q ^ (2 ^ w.length) := by
  obtain ⟨y, rfl⟩ := (integral v).mkQ_surjective q
  rw [T_word, height_mk, height_mk, map_mul, map_pow, map_pow, hu, one_pow, one_mul]
  by_cases hy : v y ≤ 1
  · simp [max_eq_left hy, max_eq_left (pow_le_one₀ zero_le hy)]
  · simp [max_eq_right (le_of_not_ge hy), max_eq_right (one_le_pow₀ (le_of_not_ge hy))]

theorem apply_wordPoly (c : Polynomial F →+* L) (hcu : c Polynomial.X = u)
    (S : Finset (List Bool)) (y : L) :
    T (xx v) (zz v u hu) (∑ w ∈ S, word w) ((integral v).mkQ y) =
    (integral v).mkQ (((wordPoly S).map c).eval y) := by
  classical
  simp only [map_sum, LinearMap.sum_apply, T_word, wordPoly, Polynomial.map_sum,
    Polynomial.eval_finsetSum, Polynomial.map_monomial, Polynomial.eval_monomial, map_pow, hcu]

omit [Algebra F L] [CharP L 2] in
theorem valuation_polynomial (p : Polynomial L) (hp : p ≠ 0)
    (hc : ∀ n ∈ p.support, v (p.coeff n) = 1) {y : L} (hy : 1 < v y) :
    v (p.eval y) = v y ^ p.natDegree := by
  classical
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hm := Polynomial.natDegree_mem_support_of_nonzero hp
  calc
    _ = v (p.coeff p.natDegree * y ^ p.natDegree) := by
      apply v.map_sum_eq_of_lt hm
      intro i hi
      obtain ⟨his, hne⟩ := Finset.mem_sdiff.mp hi
      have hlt : i < p.natDegree := lt_of_le_of_ne (p.le_natDegree_of_mem_supp i his) (by simpa using hne)
      simpa only [map_mul, map_pow, hc i his, hc _ hm, one_mul] using pow_lt_pow_right₀ hy hlt
    _ = _ := by rw [map_mul, map_pow, hc _ hm, one_mul]

end
end WehrungValued

namespace WehrungValued

open WehrungPaths Polynomial
open scoped Ring
noncomputable section

variable {L G : Type*} [Field L] [Algebra F L] [CharP L 2] [IsAlgClosed L]
  [LinearOrderedCommGroupWithZero G] (v : Valuation L G)
variable (c : Polynomial F →+* L) (ci : Function.Injective c)
  (cv : ∀ p ≠ 0, v (c p) = 1)

def Zop : End v := zz v (c Polynomial.X) (cv _ Polynomial.X_ne_zero)

omit [CharP L 2] [IsAlgClosed L] in
private theorem sum_lt {ι : Type*} (S : Finset ι) (f : ι → V v) (g : G) (hg : 1 < g)
    (h : ∀ j ∈ S, height v (f j) < g) : height v (∑ j ∈ S, f j) < g := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hg
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (height_add v _ _).trans_lt (max_lt (h j (by simp))
      (ih fun i hi => h i (by simp [hi])))

omit [IsAlgClosed L] in
private theorem path_bounds (w : List Bool) (q : V v) (hq : q ≠ 0) :
    height v (A (xx v) (Zop v c cv) (word w) q) < height v q ^ (2^w.length) ∧
    height v (B (xx v) (Zop v c cv) (word w) q) < height v q ^ (2^w.length) := by
  have hq' := height_gt v hq
  have hzero (n : ℕ) : height v 0 < height v q ^ (2^n) := by
    rw [height_zero]
    exact one_lt_pow₀ hq' (by positivity)
  have hpow (n : ℕ) : height v q ^ (2^n) < height v q ^ (2^(n+1)) :=
    pow_lt_pow_right₀ hq' (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  constructor
  · cases w with
    | nil => simpa using hzero 0
    | cons b w =>
      rw [A_word_cons]
      cases b
      · simpa only [Bool.false_eq_true, if_false, Zop, height_T_word, List.length_cons] using hpow w.length
      · simpa using hzero (w.length+1)
  · induction w using List.reverseRecOn with
    | nil => simpa using hzero 0
    | append_singleton w b ih =>
      rw [B_word_snoc]
      cases b
      · simpa using hzero (w.length+1)
      · simpa [Zop, height_T_word] using hpow w.length

include ci in
theorem growth (a : P) (ha : a ≠ 0) : ∃ n : ℕ, 0 < n ∧
    IsUnit (T (xx v) (Zop v c cv) a) ∧
    (∀ q : V v, height v (T (xx v) (Zop v c cv) a q) = height v q ^ n) ∧
    (∀ q : V v, q ≠ 0 → height v (A (xx v) (Zop v c cv) a q) < height v q ^ n) ∧
    (∀ q : V v, q ≠ 0 → height v (B (xx v) (Zop v c cv) a q) < height v q ^ n) := by
  classical
  obtain ⟨S, rfl⟩ := words a
  have hS : S.Nonempty := by by_contra! h; simp [h] at ha
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image List.length hS
  let d := 2 ^ w.length
  have hd : 0 < d := by dsimp [d]; positivity
  let p := (wordPoly S).map c
  have hpdeg : p.natDegree = d := (natDegree_map_eq_of_injective ci _).trans (wordPoly_degree hw hmax)
  have hp : p ≠ 0 := fun h => hd.ne' (by simpa [h] using hpdeg.symm)
  have hcoeff (n : ℕ) (hn : n ∈ p.support) : v (p.coeff n) = 1 := by
    rw [show p.coeff n = c ((wordPoly S).coeff n) by simp [p]]
    apply cv
    intro h
    exact (mem_support_iff.mp hn) (by simp [p, h])
  let f := T (xx v) (Zop v c cv) (∑ i ∈ S, word i)
  have run (y : L) : f ((integral v).mkQ y) = (integral v).mkQ (p.eval y) :=
    apply_wordPoly v (cv _ X_ne_zero) c rfl S y
  have exact_height (q : V v) : height v (f q) = height v q ^ d := by
    by_cases hq : q = 0
    · simp [hq]
    obtain ⟨y, rfl⟩ := (integral v).mkQ_surjective q
    have hy : 1 < v y := lt_of_not_ge (fun h => hq ((Submodule.Quotient.mk_eq_zero _).mpr h))
    rw [run, height_mk, height_mk, valuation_polynomial v p hp hcoeff hy, hpdeg,
      max_eq_right (one_le_pow₀ hy.le), max_eq_right hy.le]
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro q hq
      by_contra hn
      have h := exact_height q
      rw [hq, height_zero] at h
      exact (one_lt_pow₀ (height_gt v hn) hd.ne').ne h
    · intro q
      obtain ⟨y, rfl⟩ := (integral v).mkQ_surjective q
      obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective (p := p) (hpdeg.trans_ne hd.ne') y
      exact ⟨(integral v).mkQ z, (run z).trans (congrArg _ hz)⟩
  refine ⟨d,hd,(Module.End.isUnit_iff f).mpr bij,exact_height,?_,?_⟩
  all_goals
    intro q hq
    rw [map_sum, LinearMap.sum_apply]
    apply sum_lt v S _ _ (one_lt_pow₀ (height_gt v hq) hd.ne')
    intro j hj
    have hjd : 2^j.length ≤ d := Nat.pow_le_pow_right (by decide) (hmax j hj)
    have hl := pow_le_pow_right₀ (height_gt v hq).le hjd
    first | exact (path_bounds v c cv j q hq).1.trans_le hl | exact (path_bounds v c cv j q hq).2.trans_le hl

include ci in
theorem normalized (a : P) :
    A (xx v) (Zop v c cv) a * (T (xx v) (Zop v c cv) a)⁻¹ʳ ∈ small v ∧
    (T (xx v) (Zop v c cv) a)⁻¹ʳ * B (xx v) (Zop v c cv) a ∈ small v := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨n, hn, hunit, ht, hA, hB⟩ := growth v c ci cv a ha
  let f := T (xx v) (Zop v c cv) a
  have h_inv (q : V v) : f (f⁻¹ʳ q) = q := by
    change (f * f⁻¹ʳ) q = q
    rw [Ring.mul_inverse_cancel _ hunit]; rfl
  constructor
  · intro q hq
    have hn' : f⁻¹ʳ q ≠ 0 := by intro h; have := h_inv q; simp [h, hq.symm] at this
    change height v (A (xx v) (Zop v c cv) a (f⁻¹ʳ q)) < height v q
    exact (hA _ hn').trans_eq ((ht _).symm.trans (congrArg (height v) (h_inv q)))
  · intro q hq
    let b := B (xx v) (Zop v c cv) a q
    change height v (f⁻¹ʳ b) < height v q
    apply lt_of_not_ge
    intro h
    have le := pow_le_pow_left₀ (show 0 ≤ height v q from zero_le) h n
    have hx : height v b = height v (f⁻¹ʳ b)^n := (congrArg (height v) (h_inv b)).symm.trans (ht _)
    exact (hB q hq).not_ge (le.trans_eq hx.symm)

end
end WehrungValued

namespace WehrungField

noncomputable section

/-- Extend a valuation subring up a field embedding; integrality of old elements is preserved. -/
theorem extension {K L : Type*} [Field K] [Field L] (j : K →+* L) (A : ValuationSubring K) :
    ∃ B : ValuationSubring L, ∀ x : K, j x ∈ B ↔ x ∈ A := by
  let f := j.comp A.subtype
  obtain ⟨B, hB, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict B.toSubring hB
  let : IsLocalHom g := hlocal
  refine ⟨B, fun x => ⟨?_, fun hx => hB ⟨x,hx⟩⟩⟩
  intro hx
  by_contra hn
  have hx0 : x ≠ 0 := fun h => hn (h ▸ A.zero_mem)
  let a : A := ⟨x⁻¹,(A.mem_or_inv_mem x).resolve_left hn⟩
  have hu : IsUnit (g a) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨j x,hx⟩,Subtype.ext ?_⟩
    change j x⁻¹ * j x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map g a hu)
  have hb' : x⁻¹ * (b : K) = 1 := congrArg Subtype.val hb
  have hbx : (b : K) = x := by
    calc
      _ = x * (x⁻¹ * (b : K)) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
      _ = _ := by rw [hb', mul_one]
  exact hn (hbx ▸ b.property)

abbrev F := ZMod 2
abbrev K := RatFunc F
abbrev Kt := RatFunc K
abbrev L := AlgebraicClosure Kt

theorem field_data : ∃ (B : ValuationSubring L) (c : Polynomial F →+* L),
    Function.Injective c ∧ (∀ p ≠ 0, B.valuation (c p) = 1) ∧ ∃ y : L, 1 < B.valuation y := by
  classical
  let v₀ := RatFunc.inftyValuation K
  let : v₀.IsNontrivial := inferInstanceAs (RatFunc.inftyValuation K).IsNontrivial
  let j := algebraMap Kt L
  obtain ⟨B, hB⟩ := extension j v₀.valuationSubring
  let fc : K →+* L := j.comp RatFunc.C
  let pK := algebraMap (Polynomial F) K
  let c := fc.comp pK
  have pc : Function.Injective pK := IsFractionRing.injective _ _
  have fc_bound (k : K) : B.valuation (fc k) ≤ 1 := by
    apply (B.valuation_le_one_iff _).mpr
    apply (hB _).mpr
    change RatFunc.inftyValuation K (RatFunc.C k) ≤ 1
    by_cases h : k = 0 <;> simp [h]
  have fcu (k : K) (hk : k ≠ 0) : B.valuation (fc k) = 1 := by
    apply le_antisymm (fc_bound k)
    apply (B.valuation.one_le_val_iff ((map_ne_zero fc).mpr hk)).mpr
    simpa only [map_inv₀] using fc_bound k⁻¹
  refine ⟨B,c,fc.injective.comp pc,fun p hp => fcu (pK p) (by simpa only [ne_eq, map_eq_zero_iff pK pc] using hp),?_⟩
  obtain ⟨x,hx⟩ := Valuation.IsNontrivial.exists_one_lt (v := v₀)
  use j x
  apply lt_of_not_ge
  intro h
  exact hx.not_ge ((hB x).mp ((B.valuation_le_one_iff _).mp h))

end
end WehrungField

namespace WehrungValued

open WehrungPaths
open scoped Ring
noncomputable section

variable {L G : Type*} [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero G]
  (v : Valuation L G)

/-- The two summands of the commutator have identical height on every vector.
The ultrametric triangle inequality then detects the Schur witness. -/
theorem outside (x z : End v) (hc : IsUnit (x*z+z*x))
    (hx : ∀ q, height v (x q) = height v q ^ 2)
    (hz : ∀ q, height v (z q) = height v q ^ 2) (q : V v) (hq : q ≠ 0) :
    1-z*(x*z+z*x)⁻¹ʳ*x ∉ small v := by
  let c := x*z+z*x
  let b := c⁻¹ʳ (x q)
  let e := 1-z*c⁻¹ʳ*x
  have cb : c b = x q := by
    change (c * c⁻¹ʳ) (x q) = x q
    rw [Ring.mul_inverse_cancel _ hc]; rfl
  have hrel : x * e = z*x*c⁻¹ʳ*x := by
    calc
      _ = (c*c⁻¹ʳ)*x - x*z*c⁻¹ʳ*x := by rw [Ring.mul_inverse_cancel _ hc]; simp [e, mul_sub, mul_assoc]
      _ = _ := by change ((x*z+z*x)*c⁻¹ʳ)*x - x*z*c⁻¹ʳ*x = _; noncomm_ring
  have heq : x (e q) = z (x b) := DFunLike.congr_fun hrel q
  have hle : height v (x q) ≤ height v (x (e q)) := by
    rw [← cb, heq]
    change height v (x (z b) + z (x b)) ≤ height v (z (x b))
    simpa only [hx,hz,max_self] using height_add v (x (z b)) (z (x b))
  intro hsmall
  have hlt : height v (e q) < height v q := hsmall q hq
  rw [hx,hx] at hle
  exact (pow_lt_pow_left₀ hlt zero_le (by decide : (2:ℕ)≠0)).not_ge hle

theorem disproof_of_field [CharP L 2] [IsAlgClosed L] (c : Polynomial F →+* L)
    (ci : Function.Injective c) (cv : ∀ p ≠ 0, v (c p) = 1) (y : L) (hy : 1 < v y) :
    ¬ (∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ a b, f (a * b) = f a * f b) → (∀ a, f (1 + a) = 1 + f a) →
      ∀ a b, f (a + b) = f a + f b) := by
  let x := xx v
  let z := Zop v c cv
  have hunit (a : P) (ha : a ≠ 0) : IsUnit (T x z a) := by
    obtain ⟨_,_,h,_⟩ := growth v c ci cv a ha
    exact h
  have hC : C ≠ 0 := by
    intro h0
    have h := (witness (0 : F) 0).1
    simp [h0] at h
  have hc : IsUnit (x*z+z*x) := (witness x z).2.2.2 ▸ hunit C hC
  have hx (q : V v) : height v (x q) = height v q ^ 2 := by
    simpa [word, T, FreeAlgebra.lift_ι_apply, x, z, Zop] using
      height_T_word v (cv _ Polynomial.X_ne_zero) [false] q
  have hz (q : V v) : height v (z q) = height v q ^ 2 := by
    simpa [word, T, FreeAlgebra.lift_ι_apply, x, z, Zop] using
      height_T_word v (cv _ Polynomial.X_ne_zero) [true] q
  have hq : (integral v).mkQ y ≠ 0 := fun h => hy.not_ge ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨k,hk,hout⟩ := separate v _ (outside v x z hc hx hz _ hq)
  exact counterexample_of_embedding x z (small v) hunit (fun a => (normalized v c ci cv a).1)
    (fun a => (normalized v c ci cv a).2) k hk hout

end
end WehrungValued

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478169.main) := by
  obtain ⟨B, c, ci, cv, y, hy⟩ := WehrungField.field_data
  exact WehrungValued.disproof_of_field B.valuation c ci cv y hy
