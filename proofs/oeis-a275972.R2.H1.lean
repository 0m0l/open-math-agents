import OMAReductions.R_oeis_a275972_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A275972

/-!
# A uniform parity comparison for strict knapsack partitions

Theorem StrictBags.neighbors compares the number of k-element sets at a
positive even total to both adjacent odd totals. The threshold is defined
by StrictBags.Wide. StrictBags.labelled_gap gives an explicit lower bound
for the difference with labels. No upper bound on k is imposed.

Source: https://oeis.org/A275972
Credit: @max-otc for the set formulation and @Value-DD for the earlier
signed-hyperplane approach and separation of the full support incidence
contribution in the Left to Solve notes for A275972.

The proof below controls the entire arrangement by ordering partial forms
and grouping integral obstructions, with no truncation by rank.
-/

/-! Integer matrices for level sets of signed forms. -/
namespace StrictBags
open Finset Matrix
noncomputable section

abbrev Vec (k : ℕ) := Fin k → ℤ
abbrev Mat (r k : ℕ) := Matrix (Fin r) (Fin k) ℤ
variable {r k : ℕ}

def pivot (A : Mat r k) (p : Fin r → Fin k) : Mat r r := A.submatrix id p

def Free (A : Mat r k) : Prop := ∃ p, (pivot A p).det ≠ 0

def extend (A : Mat r k) (a : Vec k) : Mat (r+1) k := Matrix.of (Fin.cons (α := fun _ => Vec k) a (fun i j => A i j))

def Small (A : Mat r k) : Prop := ∀ i j, |A i j| ≤ 1

def Regular (A : Mat r k) (e : Vec r) : Prop := ∃ x, A *ᵥ x = e

theorem pivot_inj {A : Mat r k} {p : Fin r → Fin k} (h : (pivot A p).det ≠ 0) :
    Function.Injective p := by
  intro i j hij
  apply (linearIndependent_cols_of_det_ne_zero h).injective
  ext l
  exact congrArg (A l) hij

theorem Free.le {A : Mat r k} (h : Free A) : r ≤ k := by
  obtain ⟨_, hp⟩ := h
  simpa using Fintype.card_le_of_injective _ (pivot_inj hp)

theorem det_small {C : Mat r r} (h : Small C) : |C.det| ≤ (r.factorial : ℤ) := by
  simpa using (Matrix.det_le (A := C) (abv := AbsoluteValue.abs) (x := (1 : ℤ)) h)

theorem Small.pivot {A : Mat r k} (h : Small A) (p : Fin r → Fin k) :
    Small (StrictBags.pivot A p) := fun i j => h i (p j)

theorem cramer_small {C : Mat r r} (h : Small C) {v : Vec r} (hv : ∀ i, |v i| ≤ 1)
    (j : Fin r) : |cramer C v j| ≤ (r.factorial : ℤ) := by
  rw [cramer_apply]
  apply det_small
  intro i l
  rw [updateCol_apply]
  split <;> [apply hv; apply h]

theorem vecSum (A : Mat r k) (x : Vec k) : A *ᵥ x = ∑ i, x i • A.col i := by
  ext j
  simp [mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]

@[simp] theorem extend_zero (A : Mat r k) (a x : Vec k) :
    (extend A a *ᵥ x) 0 = a ⬝ᵥ x := by simp [extend, mulVec]

@[simp] theorem extend_succ (A : Mat r k) (a x : Vec k) (i : Fin r) :
    (extend A a *ᵥ x) i.succ = (A *ᵥ x) i := by simp [extend, mulVec]

theorem extend_eq (A : Mat r k) (a x : Vec k) :
    extend A a *ᵥ x = Fin.cons (a ⬝ᵥ x) (A *ᵥ x) := by
  ext i
  cases i using Fin.cases <;> simp

/-- Adjoining a row nonzero on the integral kernel preserves full row rank. -/
theorem Free.extend {A : Mat r k} (h : Free A) (a v : Vec k)
    (hv : A *ᵥ v = 0) (ha : a ⬝ᵥ v ≠ 0) : Free (StrictBags.extend A a) := by
  classical
  obtain ⟨p,hp⟩ := h
  let B := StrictBags.extend A a
  obtain ⟨i0, _⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact ha (by simp [dotProduct, h])
  let C := pivot B (Fin.cons i0 p)
  have hc : cramer C (B *ᵥ v) 0 = (a ⬝ᵥ v) * (pivot A p).det := by
    rw [cramer_apply, det_succ_column_zero, sum_eq_single 0]
    · have hsub : (C.updateCol (0 : Fin (r+1)) (B *ᵥ v)).submatrix
            (0 : Fin (r+1)).succAbove Fin.succ = pivot A p := by
        ext i j
        simp [C, B, pivot, StrictBags.extend]
      rw [hsub]; simp [B]
    · intro i _ hi
      obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      simp [B, hv]
    · simp
  by_contra! hh
  unfold Free at hh
  push Not at hh
  have hc0 : cramer C (B *ᵥ v) 0 = 0 := by
    rw [vecSum, map_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    have hi : C.updateCol 0 (B.col i) = pivot B (Fin.cons i p) := by
      ext l j
      cases j using Fin.cases <;> simp [C, pivot, Matrix.col]
    rw [map_smul, Pi.smul_apply, cramer_apply, hi, hh, smul_zero]
  exact mul_ne_zero ha hp (hc.symm.trans hc0)

/-- Extend a vector indexed by pivot columns by zero. -/
def scatter (p : Fin r → Fin k) (v : Vec r) : Vec k := ∑ i, Pi.single (p i) (v i)

theorem scatter_pivot {p : Fin r → Fin k} (hp : Function.Injective p)
    (v : Vec r) (j : Fin r) : scatter p v (p j) = v j := by
  rw [scatter, Finset.sum_apply, sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hp.ne (Ne.symm hl)]
  · simp

theorem scatter_off {p : Fin r → Fin k} (v : Vec r) {i : Fin k} (hi : i ∉ Set.range p) :
    scatter p v i = 0 := by
  rw [scatter, Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  simp [show i ≠ p j from fun he => hi ⟨j, he.symm⟩]

theorem scatter_map (A : Mat r k) (p : Fin r → Fin k) (v : Vec r) :
    A *ᵥ scatter p v = pivot A p *ᵥ v := by
  rw [scatter, mulVec_sum, vecSum (pivot A p)]
  apply sum_congr rfl
  intro i _
  rw [mulVec_single]
  ext j
  change A j (p i) * v i = v i * A j (p i)
  exact mul_comm _ _

theorem pivot_unique {A : Mat r k} {p : Fin r → Fin k} (hp : (pivot A p).det ≠ 0)
    {x y : Vec k} (hxy : A *ᵥ x = A *ᵥ y)
    (hoff : ∀ i, i ∉ Set.range p → x i = y i) : x = y := by
  let z : Vec r := fun j => (x - y) (p j)
  have he : scatter p z = x - y := by
    ext i
    by_cases h : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := h
      exact scatter_pivot (pivot_inj hp) z j
    · rw [scatter_off z h, Pi.sub_apply, hoff i h, sub_self]
  have hz : pivot A p *ᵥ z = 0 := by
    rw [← scatter_map, he, mulVec_sub, hxy, sub_self]
  have h0 : z = 0 := by
    ext j
    by_contra hj
    exact hp (det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i := j)
      (mem_nonZeroDivisors_of_ne_zero hj))
  apply sub_eq_zero.mp
  rw [← he, h0]
  simp [scatter]

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
variable {r k : ℕ}

/-- If there is no integral solution, one nonzero minor supplies a congruence
obstruction which vanishes on every column, but not on the target. -/
theorem obstruction {A : Mat r k} (h : Free A) (hs : Small A)
    {e : Vec r} (hf : ¬ Regular A e) :
    ∃ (p : Fin r → Fin k) (d : ℕ), Function.Injective p ∧ d ∈ Icc 1 r.factorial ∧
      (∀ i l, (d : ℤ) ∣ cramer (pivot A p) (A.col i) l) ∧
      ¬ (∀ l, (d : ℤ) ∣ cramer (pivot A p) e l) := by
  classical
  let f := fun p => (pivot A p).det
  let S : Ideal ℤ := Ideal.span (Set.range f)
  let d := Submodule.IsPrincipal.generator S
  have hd (p) : d ∣ f p :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd S).mp (Ideal.subset_span (Set.mem_range_self p))
  obtain ⟨q,hq⟩ := h
  have hd0 : d ≠ 0 := by
    intro he
    exact hq (zero_dvd_iff.mp (he ▸ hd q : (0 : ℤ) ∣ f q))
  have hd1 : d.natAbs ∈ Icc 1 r.factorial := by
    rw [mem_Icc]
    refine ⟨Int.natAbs_pos.mpr hd0, ?_⟩
    have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (Int.natAbs_dvd_natAbs.mpr (hd q))
    apply hu.trans
    have ht := det_small (hs.pivot q)
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hw : ∃ p, f p ≠ 0 ∧ ¬ (∀ l, d ∣ cramer (pivot A p) e l) := by
    by_contra! hbad
    have hm : ∃ z, A *ᵥ (d • z) = d • e := by
      have hgen : d ∈ Submodule.span ℤ (Set.range f) := Submodule.IsPrincipal.generator_mem S
      suffices haux : ∀ u ∈ Submodule.span ℤ (Set.range f), ∃ z, A *ᵥ (d • z) = u • e from haux d hgen
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p,rfl⟩ := hx
        by_cases he : f p = 0
        · exact ⟨0, by simp [he]⟩
        have hdiv : ∀ l, ∃ t, cramer (pivot A p) e l = d * t := by
          intro l
          exact hbad p he l
        choose t ht using hdiv
        have hm : d • t = cramer (pivot A p) e := funext (fun l => (ht l).symm)
        refine ⟨scatter p t, ?_⟩
        rw [mulVec_smul, scatter_map, ← mulVec_smul, hm, mulVec_cramer]
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a,ha⟩ := hx
        obtain ⟨b,hb⟩ := hy
        exact ⟨a+b, by rw [smul_add, mulVec_add, ha, hb, add_smul]⟩
      | smul a x _ hx =>
        obtain ⟨b,hb⟩ := hx
        exact ⟨a • b, by rw [smul_comm d, mulVec_smul, hb, smul_assoc]⟩
    obtain ⟨z,hz⟩ := hm
    rw [mulVec_smul] at hz
    exact hf ⟨z, smul_right_injective _ hd0 hz⟩
  obtain ⟨p,hp,hbad⟩ := hw
  refine ⟨p, d.natAbs, pivot_inj hp, hd1, ?_, by simpa only [Int.natAbs_dvd] using hbad⟩
  intro i l
  have hu : (pivot A p).updateCol l (A.col i) = pivot A (Function.update p l i) := by
    ext a b
    by_cases h : b = l <;> simp [h, pivot, Matrix.col]
  rw [Int.natAbs_dvd, cramer_apply, hu]
  exact hd _

/-- A feasible integral right-hand side of height one has a small integral lift.
Take residues modulo a maximal-rank minor, then correct on its columns. -/
theorem Regular.bounded {A : Mat r k} (h : Free A) (hs : Small A)
    {e : Vec r} (he : ∀ i, |e i| ≤ 1) (hr : Regular A e) :
    ∃ x, A *ᵥ x = e ∧ ∀ i, |x i| ≤ ((k+2)*r.factorial : ℕ) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨t,ht⟩ := hr
  let C := pivot A p
  let D := C.det
  let w : Vec k := fun i => t i / D
  let v : Vec k := fun i => t i % D
  let z := cramer C (A *ᵥ w)
  have hc : Small C := hs.pivot p
  have hd0 : D ≠ 0 := hp
  have hd : 1 ≤ |D| := by have := abs_pos.mpr hd0; omega
  have hm : v + D • w = t := funext fun i => Int.emod_add_mul_ediv (t i) D
  have hw : D • (A *ᵥ w) = e - A *ᵥ v := by
    rw [← mulVec_smul, eq_sub_iff_add_eq, ← mulVec_add, add_comm, hm, ht]
  have hv (i) : |v i| ≤ |D| :=
    (abs_of_nonneg (Int.emod_nonneg (t i) hd0)).le.trans (Int.emod_lt_abs _ hd0).le
  have hz (l) : |z l| ≤ ((k:ℤ)+1) * (r.factorial : ℤ) := by
    have hh : D • z = cramer C e - ∑ i, v i • cramer C (A.col i) := by
      unfold z
      rw [← map_smul, hw, map_sub, vecSum, map_sum]
      simp_rw [map_smul]
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hd0)
    rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, hh, Pi.sub_apply, Finset.sum_apply]
    apply (abs_sub _ _).trans
    have he' : |cramer C e l| ≤ |D| * (r.factorial : ℤ) :=
      (cramer_small hc he l).trans (le_mul_of_one_le_left (by positivity) hd)
    apply (add_le_add he' (Finset.abs_sum_le_sum_abs _ _)).trans
    have hsum : ∑ i, |(v i • cramer C (A.col i)) l| ≤
        ∑ _i : Fin k, |D| * (r.factorial : ℤ) := by
      apply sum_le_sum
      intro i _
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul (hv i) (cramer_small hc (fun a => hs a i) l) (abs_nonneg _) (abs_nonneg _)
    apply (add_le_add le_rfl hsum).trans
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨v + scatter p z, ?_, ?_⟩
  · rw [mulVec_add, scatter_map, show pivot A p *ᵥ z = D • (A *ᵥ w) from mulVec_cramer C _,
        hw, add_sub_cancel]
  intro i
  have hu : |scatter p z i| ≤ ((k:ℤ)+1) * (r.factorial : ℤ) := by
    by_cases hi : i ∈ Set.range p
    · obtain ⟨l,rfl⟩ := hi
      rw [scatter_pivot (pivot_inj hp)]
      apply hz
    rw [scatter_off z hi, abs_zero]
    positivity
  rw [Pi.add_apply]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((hv i).trans (det_small hc)) hu).trans
  push_cast
  exact le_of_eq (by ring)

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section

abbrev Word (k : ℕ) := Fin k → Fin 3
def val (z : Fin 3) : ℤ := (z.val : ℤ) - 1
def form {k} (a : Word k) : Vec k := fun i => val (a i)
def column {j} (w : Word j) : Vec (j+1) := Fin.snoc (α := fun _ => ℤ) (form w) 1
def target (j : ℕ) : Vec (j+1) := Fin.snoc (α := fun _ => ℤ) 0 1

/-- All signed forms with at least one zero. The identically zero form is
allowed in the index set, but will not be imposed as a restriction. -/
abbrev PartialWord (k : ℕ) := {w : Word k // ∃ i, w i = 1}
abbrev Rows (j k : ℕ) := Fin j → PartialWord k
variable {j k : ℕ}

def arr (a : Rows j k) (i : Fin k) : Word j := fun t => (a t).val i
def augmented (a : Rows j k) : Mat (j+1) k := Matrix.of fun t i => column (arr a i) t

@[simp] theorem column_last (w : Word j) : column w (Fin.last j) = 1 := by simp [column]
@[simp] theorem column_cast (w : Word j) (i : Fin j) :
    column w i.castSucc = val (w i) := by simp [column, form]

@[simp] theorem target_last : target j (Fin.last j) = 1 := by simp [target]
@[simp] theorem target_cast (i : Fin j) : target j i.castSucc = 0 := by simp [target]
@[simp] theorem val_one : val 1 = 0 := rfl
@[simp] theorem val_zero : val 0 = -1 := rfl
@[simp] theorem val_two : val 2 = 1 := rfl

theorem val_bound (z : Fin 3) : |val z| ≤ 1 := by fin_cases z <;> decide
theorem target_bound (i : Fin (j+1)) : |target j i| ≤ 1 := by
  cases i using Fin.lastCases <;> simp
theorem augmented_small (a : Rows j k) : Small (augmented a) := by
  intro t i
  cases t using Fin.lastCases <;> simp [augmented, val_bound]

@[simp] theorem aug_last (a : Rows j k) (i : Fin k) : augmented a (Fin.last j) i = 1 :=
  column_last _
@[simp] theorem aug_cast (a : Rows j k) (t : Fin j) (i : Fin k) :
    augmented a t.castSucc i = val ((a t).val i) := column_cast _ _

@[simp] theorem aug_sum (a : Rows j k) (x : Vec k) :
    (augmented a *ᵥ x) (Fin.last j) = ∑ i, x i := by simp [mulVec, dotProduct]
@[simp] theorem aug_dot (a : Rows j k) (x : Vec k) (t : Fin j) :
    (augmented a *ᵥ x) t.castSucc = form (a t).val ⬝ᵥ x := by simp [mulVec]; rfl

theorem aug_cons (a : Rows j k) (b : PartialWord k) :
    augmented (Fin.cons b a) = extend (augmented a) (form b.val) := by
  ext i l
  cases i using Fin.cases with
  | zero =>
    change augmented (Fin.cons b a) (0 : Fin (j+1)).castSucc l = _
    rw [aug_cast]; simp [extend, form]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [extend]
    | cast i => rw [Fin.succ_castSucc, aug_cast]; simp [extend]

theorem arr_injective : Function.Injective (arr (j := j) (k := k)) := by
  intro a b h
  funext t
  apply Subtype.ext
  funext i
  exact congrFun (congrFun h i) t

@[simp] theorem card_word (k : ℕ) : Fintype.card (Word k) = 3^k := by
  simp [Word]

theorem card_rows (j k : ℕ) : Fintype.card (Rows j k) ≤ (3^k)^j := by
  rw [Fintype.card_fun, Fintype.card_fin]
  gcongr
  simpa only [card_word] using
    Fintype.card_le_of_injective (fun a : PartialWord k => a.val) Subtype.val_injective

def constraint (C : Mat (j+1) (j+1)) (d : ℕ) : Submodule ℤ (Vec (j+1)) where
  carrier := {x | ∀ l, (d:ℤ) ∣ cramer C x l}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy l
    rw [map_add, Pi.add_apply]
    exact dvd_add (hx l) (hy l)
  smul_mem' := by
    intro t x hx l
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_right (hx l) _

def axis (i : Fin j) : Vec (j+1) := Pi.single i.castSucc 1

theorem column_eq (w : Word j) : column w = target j + ∑ i, val (w i) • axis i := by
  ext t
  cases t using Fin.lastCases with
  | last => simp [Finset.sum_apply, axis]
  | cast t =>
    rw [Pi.add_apply, Finset.sum_apply, sum_eq_single t]
    · simp [axis]
    · intro i _ hi
      simp [axis, Ne.symm hi]
    · simp

theorem column_diff (w : Word j) (i : Fin j) (x y : Fin 3) (h : val y = val x + 1) :
    column (Function.update w i y) - column (Function.update w i x) = axis i := by
  ext t
  cases t using Fin.lastCases with
  | last => simp [axis]
  | cast t =>
    by_cases he : t = i
    · simp [he, axis, h]
    simp [axis, he]

theorem active (V : Submodule ℤ (Vec (j+1))) (ht : target j ∉ V)
    (w : Word j) (hw : column w ∈ V) :
    ∃ i : Fin j, w i ≠ 1 ∧ axis i ∉ V := by
  by_contra! h
  have hs : ∑ i, val (w i) • axis i ∈ V := by
    apply Submodule.sum_mem
    intro i _
    by_cases hi : w i = 1
    · simp [hi]
    exact V.smul_mem _ (h i hi)
  rw [column_eq] at hw
  exact ht (by simpa using V.sub_mem hw hs)

theorem sum_update (i : Fin j) (f : Word j → ℕ) :
    ∑ w, ∑ x, f (Function.update w i x) = 3 * ∑ w, f w := by
  let t : Word j × Fin 3 → Word j × Fin 3 := fun p => (Function.update p.1 i p.2, p.1 i)
  have ht : Function.Involutive t := by
    rintro ⟨w,x⟩
    simp [t]
  let e : (Word j × Fin 3) ≃ (Word j × Fin 3) := ⟨t,t,ht,ht⟩
  have h := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at h
  exact h

/-- Each of the four disjoint edges on the perimeter of a 3×3 square
contributes at most one vertex, in addition to the center. -/
theorem nine (V : Submodule ℤ (Vec (j+1))) (u v : Fin j) (hu : axis u ∉ V)
    (hv : axis v ∉ V) (hne : u ≠ v) (w : Word j) :
    let f := fun z : Word j => by classical exact if column z ∈ V then (1:ℕ) else 0
    ∑ x, ∑ y, f (Function.update (Function.update w u x) v y) ≤ 5 := by
  classical
  intro f
  have edge (i : Fin j) (hi : axis i ∉ V) (z : Word j) (x y : Fin 3)
      (h : val y = val x + 1) : f (Function.update z i x) + f (Function.update z i y) ≤ 1 := by
    change (if column _ ∈ V then (1:ℕ) else 0) + (if column _ ∈ V then 1 else 0) ≤ 1
    split_ifs with hx hy
    · exact (hi (column_diff z i x y h ▸ V.sub_mem hy hx)).elim
    all_goals decide
  have e1 := edge v hv (Function.update w u 0) 0 1 rfl
  have e2 := edge v hv (Function.update w u 2) 1 2 rfl
  have e3 := edge u hu (Function.update w v 2) 0 1 rfl
  have e4 := edge u hu (Function.update w v 0) 1 2 rfl
  simp only [Function.update_comm (Ne.symm hne)] at e3 e4
  have e5 : f (Function.update (Function.update w u 1) v 1) ≤ 1 := by
    dsimp [f]
    split <;> decide
  simp only [Fin.sum_univ_three]
  omega

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {j k : ℕ}

def allowed (V : Submodule ℤ (Vec (j+1))) : Finset (Word j) :=
  univ.filter (fun z => column z ∈ V)

theorem allowed_bound (V : Submodule ℤ (Vec (j+1))) (ht : target j ∉ V)
    {a : Rows j k} (hk : 0 < k) (h : ∀ i, column (arr a i) ∈ V) :
    2 ≤ j ∧ 9 * (allowed V).card ≤ 5 * 3^j := by
  obtain ⟨u,_,hu⟩ := active V ht _ (h ⟨0,hk⟩)
  obtain ⟨i,hi⟩ := (a u).property
  obtain ⟨v,hv0,hv⟩ := active V ht _ (h i)
  have he : u ≠ v := by
    rintro rfl
    exact hv0 hi
  constructor
  · have := u.isLt
    have := v.isLt
    have hh := Fin.val_ne_of_ne he
    omega
  let f : Word j → ℕ := fun w => if column w ∈ V then 1 else 0
  have hcard : (allowed V).card = ∑ w, f w := Finset.card_filter _ _
  have ht' : ∑ w : Word j, ∑ x, ∑ y,
      f (Function.update (Function.update w u x) v y) ≤ ∑ _w : Word j, (5:ℕ) :=
    sum_le_sum fun w _ => nine V u v hu hv he w
  rw [sum_update u (fun z => ∑ y, f (Function.update z v y)), sum_update v f,
    sum_const, card_univ, card_word, smul_eq_mul] at ht'
  rw [hcard]
  omega

def Exceptional (a : Rows j k) : Prop :=
  Free (augmented a) ∧ ¬ Regular (augmented a) (target j)

def exceptions (j k : ℕ) : Finset (Rows j k) := univ.filter Exceptional

def frame (w : Fin (j+1) → Word j) : Mat (j+1) (j+1) :=
  Matrix.of fun t i => column (w i) t

def basket (p : Fin (j+1) → Fin k) (w : Fin (j+1) → Word j) (d : ℕ) : Finset (Rows j k) :=
  univ.filter fun a => Function.Injective p ∧ arr a ∘ p = w ∧
    target j ∉ constraint (frame w) d ∧ ∀ i, column (arr a i) ∈ constraint (frame w) d

theorem exception_min {a : Rows j k} (ha : Exceptional a) : 2 ≤ j ∧ j+1 ≤ k := by
  have hk := ha.1.le
  obtain ⟨p,d,_,_,hcol,ht⟩ := obstruction ha.1 (augmented_small a) ha.2
  exact ⟨(allowed_bound (constraint (pivot (augmented a) p) d) ht (a := a)
    (by omega) hcol).1, hk⟩

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {j k : ℕ}

theorem constraint_permute (C : Mat (j+1) (j+1)) (e : Equiv.Perm (Fin (j+1))) (d : ℕ) :
    constraint (C.submatrix (Equiv.refl _) e) d = constraint C d := by
  ext v
  change (∀ l, (d:ℤ) ∣ cramer _ v l) ↔ ∀ l, (d:ℤ) ∣ cramer _ v l
  have he (l) : |cramer (C.submatrix (Equiv.refl _) e) v l| = |cramer C v (e l)| := by
    rw [cramer_apply, updateCol_submatrix_equiv, abs_det_submatrix_equiv_equiv, cramer_apply]
    rfl
  have hd (l) : (d:ℤ) ∣ cramer (C.submatrix (Equiv.refl _) e) v l ↔
      (d:ℤ) ∣ cramer C v (e l) := by
    rw [← Int.dvd_natAbs, Int.natCast_natAbs, he, ← Int.natCast_natAbs, Int.dvd_natAbs]
  exact ⟨fun h l => by obtain ⟨i,rfl⟩ := e.surjective l; exact (hd i).mp (h i),
    fun h i => (hd i).mpr (h _)⟩

theorem reroute {p : Fin (j+1) → Fin k} (hp : Function.Injective p)
    {q : Fin (j+1) → Fin k} (hq : Function.Injective q) (hr : Set.range q = Set.range p)
    (a : Rows j k) (d : ℕ) :
    constraint (pivot (augmented a) q) d = constraint (pivot (augmented a) p) d := by
  let u := (Equiv.ofInjective q hq).trans (Equiv.setCongr hr)
  let v := Equiv.ofInjective p hp
  let e := u.trans v.symm
  have ht (i) : p (e i) = q i := by
    change (v (v.symm (u i))).val = q i
    rw [Equiv.apply_symm_apply]
    rfl
  have hs : pivot (augmented a) q = (pivot (augmented a) p).submatrix (Equiv.refl _) e := by
    ext l i
    exact congrArg (augmented a l) (ht i).symm
  rw [hs, constraint_permute]

abbrev Cols (j k : ℕ) := ↥(powersetCard (j+1) (univ : Finset (Fin k)))

def listing (P : Cols j k) : Fin (j+1) ↪o Fin k :=
  P.val.orderEmbOfFin (mem_powersetCard.mp P.property).2

theorem sorted_cover : exceptions j k ⊆
    (univ : Finset (Cols j k)).biUnion fun P =>
      (univ : Finset (Fin (j+1) → Word j)).biUnion fun w =>
        (Icc 1 (j+1).factorial).biUnion (basket (listing P) w) := by
  intro a ha
  obtain ⟨h,hf⟩ := (mem_filter.mp ha).2
  obtain ⟨p,d,hp,hd,hcol,ht⟩ := obstruction h (augmented_small a) hf
  let P : Cols j k := ⟨univ.image p, mem_powersetCard.mpr
    ⟨subset_univ _, by simp [card_image_of_injective _ hp]⟩⟩
  let q := listing P
  have hr : Set.range q = Set.range p := by
    rw [show Set.range q = ↑P.val from range_orderEmbOfFin _ _]
    simp [P]
  refine mem_biUnion.mpr ⟨P, mem_univ _, mem_biUnion.mpr ⟨arr a ∘ q, mem_univ _,
    mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨mem_univ _,q.injective,rfl,?_⟩⟩⟩⟩
  change target j ∉ constraint (pivot (augmented a) q) d ∧
    ∀ i, column (arr a i) ∈ constraint (pivot (augmented a) q) d
  rw [reroute hp q.injective hr a d]
  exact ⟨ht,hcol⟩

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {k j : ℕ}

def mask (s : Finset (Fin j)) : Submodule ℤ (Vec (j+1)) where
  carrier := {x | (2:ℤ) ∣ x (Fin.last j) + ∑ i ∈ s, x i.castSucc}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq,Pi.add_apply, sum_add_distrib]
    rw [add_add_add_comm]
    exact dvd_add hx hy
  smul_mem' := by
    intro z x hx
    simp only [Set.mem_ofPred_eq,Pi.smul_apply, smul_eq_mul, ← mul_sum, ← mul_add]
    exact dvd_mul_of_dvd_right hx _

theorem mask_target (s : Finset (Fin j)) : target j ∉ mask s := by
  change ¬ (2:ℤ) ∣ target j (Fin.last j) + ∑ i ∈ s, target j i.castSucc
  simp

def splits (V : Submodule ℤ (Vec (j+1))) : Prop :=
  ∃ i : Fin j, (2:ℤ) • axis i ∉ V

theorem thin_bound (V : Submodule ℤ (Vec (j+1))) (hv : splits V) :
    (allowed V).card ≤ 3^(j-1) := by
  obtain ⟨i,hi⟩ := hv
  have hj : 0 < j := Nat.zero_lt_of_lt i.isLt
  have haxis : axis i ∉ V := fun h => hi (V.smul_mem _ h)
  let f : Word j → ℕ := fun w => if column w ∈ V then 1 else 0
  have hcard : (allowed V).card = ∑ w, f w := Finset.card_filter _ _
  have hone (w : Word j) : ∑ x, f (Function.update w i x) ≤ 1 := by
    have h01 := column_diff w i 0 1 rfl
    have h12 := column_diff w i 1 2 rfl
    have h02 : column (Function.update w i 2) - column (Function.update w i 0) =
        (2:ℤ) • axis i := by
      rw [two_smul]; linear_combination (norm := abel) h12 + h01
    rw [Fin.sum_univ_three]
    dsimp [f]
    by_cases ha : column (Function.update w i 0) ∈ V <;>
      by_cases hb : column (Function.update w i 1) ∈ V <;>
      by_cases hc : column (Function.update w i 2) ∈ V
    all_goals first
      | exact (haxis (h01 ▸ V.sub_mem hb ha)).elim
      | exact (haxis (h12 ▸ V.sub_mem hc hb)).elim
      | exact (hi (h02 ▸ V.sub_mem hc ha)).elim
      | simp [ha,hb,hc]
  have hu := sum_le_sum (s := univ) (fun w _ => hone w)
  rw [sum_update i f, sum_const, card_univ, card_word, smul_eq_mul, mul_one, ← hcard] at hu
  have he : (3:ℕ)^j = 3 * 3^(j-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj,pow_succ']
  rw [he] at hu
  omega

theorem two_residue {d x t : ℤ} (hx : d ∣ 2*x) (ht : d ∣ 2*t)
    (hx' : ¬d ∣ x) (ht' : ¬d ∣ t) : d ∣ x-t := by
  have ho {y : ℤ} (hy : d ∣ 2*y) (hn : ¬d ∣ y) : ∃ a : ℤ, 2*y = d*(2*a+1) := by
    obtain ⟨a,ha⟩ := hy
    rcases Int.even_or_odd a with ⟨b,hb⟩|⟨b,hb⟩
    · have h : y = d*b := by rw [hb,mul_add] at ha; linarith
      exact (hn ⟨b,h⟩).elim
    exact ⟨b,by rwa [← hb]⟩
  obtain ⟨a,ha⟩ := ho hx hx'
  obtain ⟨b,hb⟩ := ho ht ht'
  exact ⟨a-b,by linarith⟩

theorem two_cancel {d t z : ℤ} (ht : d ∣ 2*t) (hn : ¬d ∣ t) (hz : d ∣ z*t) :
    2 ∣ z := by
  rcases Int.even_or_odd z with h|⟨a,ha⟩
  · exact even_iff_two_dvd.mp h
  rw [ha,show (2*a+1)*t = a*(2*t)+t by ring] at hz
  exact (hn ((dvd_add_right (dvd_mul_of_dvd_right ht a)).mp hz)).elim

theorem to_mask (C : Mat (j+1) (j+1)) (d : ℕ) {a : Rows j k} (hk : 0 < k)
    (ht : target j ∉ constraint C d) (hs : ¬ splits (constraint C d))
    (h : ∀ i, column (arr a i) ∈ constraint C d) :
    ∃ s : Finset (Fin j), ∀ i, column (arr a i) ∈ mask s := by
  let V := constraint C d
  have h2 (i : Fin j) : (2:ℤ) • axis i ∈ V := by_contra (fun he => hs ⟨i,he⟩)
  have he2 : (2:ℤ) • target j ∈ V := by
    let w := arr a ⟨0,hk⟩
    have hh : (2:ℤ) • column w ∈ V := V.smul_mem _ (h _)
    rw [column_eq, smul_add, smul_sum] at hh
    have hu : ∑ i, (2:ℤ) • (val (w i) • axis i) ∈ V := by
      apply V.sum_mem
      intro i _
      rw [smul_comm]
      exact V.smul_mem _ (h2 i)
    simpa using V.sub_mem hh hu
  change ¬(∀ l, (d:ℤ) ∣ cramer C (target j) l) at ht
  push Not at ht
  obtain ⟨l,hl⟩ := ht
  let t := cramer C (target j) l
  let g (i : Fin j) := cramer C (axis i) l
  let s := univ.filter (fun i => ¬(d:ℤ) ∣ g i)
  have hdt : (d:ℤ) ∣ 2*t := by
    have hu : (d:ℤ) ∣ cramer C ((2:ℤ) • target j) l := he2 l
    rwa [map_smul,Pi.smul_apply, smul_eq_mul] at hu
  have hdg (i : Fin j) : (d:ℤ) ∣ 2*g i := by
    have hu : (d:ℤ) ∣ cramer C ((2:ℤ) • axis i) l := h2 i l
    rwa [map_smul,Pi.smul_apply, smul_eq_mul] at hu
  refine ⟨s,?_⟩
  intro u
  let w := arr a u
  have hz : (d:ℤ) ∣ t + ∑ i, val (w i) * g i := by
    have hw : (d:ℤ) ∣ cramer C (column w) l := h u l
    simp only [column_eq, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hw
    exact hw
  change (2:ℤ) ∣ column w (Fin.last j) + ∑ i ∈ s, column w i.castSucc
  simp only [column_last, column_cast]
  apply two_cancel hdt hl
  have hu : (d:ℤ) ∣ ∑ i, (val (w i) * g i - if (¬ (d:ℤ) ∣ g i) then val (w i) * t else 0) := by
    apply dvd_sum
    intro i _
    by_cases hne : ¬ (d:ℤ) ∣ g i
    · rw [if_pos hne, ← mul_sub]
      exact dvd_mul_of_dvd_right (two_residue (hdg i) hdt hne hl) _
    rw [if_neg hne,sub_zero]
    exact dvd_mul_of_dvd_right (not_not.mp hne) _
  rw [sum_sub_distrib, ← sum_filter] at hu
  rw [add_mul,one_mul,sum_mul]
  have hh := dvd_sub hz hu
  rw [add_sub_assoc,sub_sub_cancel] at hh
  exact hh

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {k j : ℕ}

def confined (k : ℕ) (D : Finset (Word j)) : Finset (Rows j k) :=
  univ.filter (fun a => ∀ i, arr a i ∈ D)

theorem confined_bound (k : ℕ) (D : Finset (Word j)) :
    (confined k D).card ≤ D.card^k := by
  let f : ↥(confined k D) → Fin k → ↥D := fun a i =>
    ⟨arr a.val i, (mem_filter.mp a.property).2 i⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (arr_injective (funext fun i => congrArg Subtype.val (congrFun h i)))
  simpa only [Fintype.card_fun, Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

def parityClass (j k : ℕ) : Finset (Rows j k) :=
  (univ : Finset (Finset (Fin j))).biUnion fun s => confined k (allowed (mask s))

def thin (j k : ℕ) := exceptions j k \ parityClass j k

theorem parity_bound (j : ℕ) (hk : 0 < k) :
    (parityClass j k).card ≤ 2^j * (5*3^(j-2))^k := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s : Finset (Fin j), (5*3^(j-2))^k := by
      apply sum_le_sum
      intro s _
      by_cases hn : (confined k (allowed (mask s))).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
        exact Nat.zero_le _
      obtain ⟨a,ha⟩ := hn
      have hh := fun i => (mem_filter.mp ((mem_filter.mp ha).2 i)).2
      obtain ⟨hj,hu⟩ := allowed_bound (mask s) (mask_target s) hk (a := a) hh
      apply (confined_bound _ _).trans
      apply Nat.pow_le_pow_left
      apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 9 by decide)
      apply hu.trans
      have he : (3:ℕ)^j = 3^(j-2) * 9 := by
        simpa only [pow_add, show (3:ℕ)^2 = 9 by decide] using
          congrArg (fun t => (3:ℕ)^t) (Nat.sub_add_cancel hj).symm
      rw [he]
      exact le_of_eq (by ring)
    _ = _ := by simp

theorem thin_split {a : Rows j k} {C : Mat (j+1) (j+1)} {d : ℕ} (ha : a ∈ thin j k)
    (ht : target j ∉ constraint C d)
    (h : ∀ i, column (arr a i) ∈ constraint C d) : splits (constraint C d) := by
  obtain ⟨he,hp⟩ := mem_sdiff.mp ha
  have hk := (exception_min (mem_filter.mp he).2).2
  by_contra hn
  obtain ⟨s,hs⟩ := to_mask C d (a := a) (by omega) ht hn h
  exact hp (mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,fun i => mem_filter.mpr ⟨mem_univ _,hs i⟩⟩⟩)

theorem thin_two (k : ℕ) : (thin 2 k).card ≤ 56*3^k := by
  let z : Word 2 := fun _ => 1
  let U := (univ : Finset (Word 2)).erase z
  have hU : U.card = 8 := by
    rw [card_erase_of_mem (mem_univ z),card_univ,card_word]; decide
  have hc : thin 2 k ⊆ (U.powersetCard 3).biUnion (confined k) := by
    intro a ha
    obtain ⟨h,hf⟩ := (mem_filter.mp (mem_sdiff.mp ha).1).2
    obtain ⟨p,d,_,_,hcol,ht⟩ := obstruction h (augmented_small a) hf
    let V := constraint (pivot (augmented a) p) d
    have hh : splits V := thin_split ha ht hcol
    have hu : allowed V ⊆ U := by
      intro w hw
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      rintro rfl
      have hz : column z = target 2 := by rw [column_eq]; simp [z]
      have hv : column z ∈ V := (mem_filter.mp hw).2
      rw [hz] at hv
      exact ht hv
    have hb : (allowed V).card ≤ 3 := thin_bound V hh
    obtain ⟨D,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hu hb (by omega)
    exact mem_biUnion.mpr ⟨D,mem_powersetCard.mpr ⟨h₂,h₃⟩,mem_filter.mpr
      ⟨mem_univ _, fun i => h₁ (mem_filter.mpr ⟨mem_univ _,hcol i⟩)⟩⟩
  apply (card_le_card hc).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ U.powersetCard 3, 3^k := by
      apply sum_le_sum
      intro s hs
      simpa only [(mem_powersetCard.mp hs).2] using confined_bound k s
    _ = _ := by rw [sum_const,card_powersetCard,hU,smul_eq_mul]; rfl

theorem thin_basket (p : Fin (j+1) → Fin k) (w : Fin (j+1) → Word j) (d : ℕ) :
    (basket p w d ∩ thin j k).card ≤ (3^(j-1))^(k-(j+1)) := by
  by_cases hn : (basket p w d ∩ thin j k).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hp, _, ht, hw⟩ := (mem_filter.mp (mem_inter.mp ha).1).2
  let V := constraint (frame w) d
  have hc := thin_bound V (thin_split (mem_inter.mp ha).2 ht hw)
  let Q : Finset (Fin k) := (univ.image p)ᶜ
  have hQ : Q.card = k-(j+1) := by simp [Q, Finset.card_compl, card_image_of_injective _ hp]
  let g : ↥(basket p w d ∩ thin j k) → (↥Q → ↥(allowed V)) := fun b i =>
    ⟨arr b.val i.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp b.property).1).2.2.2.2 _⟩⟩
  have hg : Function.Injective g := by
    intro b c hbc
    apply Subtype.ext
    apply arr_injective
    ext1 i
    by_cases hi : i ∈ Q
    · exact congrArg Subtype.val (congrFun hbc ⟨i,hi⟩)
    have hi' : i ∈ univ.image p := by simpa [Q] using hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi'
    exact congrFun ((mem_filter.mp (mem_inter.mp b.property).1).2.2.1.trans
      (mem_filter.mp (mem_inter.mp c.property).1).2.2.1.symm) l
  have hbound := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hQ] at hbound
  exact hbound.trans (Nat.pow_le_pow_left hc _)

theorem thin_bound_all (j k : ℕ) :
    (thin j k).card ≤ k^(j+1) * (3^j)^(j+1) * (3^(j-1))^(k-(j+1)) := by
  have hc : thin j k ⊆ (univ : Finset (Cols j k)).biUnion fun P =>
      (univ : Finset (Fin (j+1) → Word j)).biUnion fun w =>
        (Icc 1 (j+1).factorial).biUnion (fun d => basket (listing P) w d ∩ thin j k) := by
    intro a ha
    obtain ⟨P,hP,h₁⟩ := mem_biUnion.mp (sorted_cover (mem_sdiff.mp ha).1)
    obtain ⟨w,hw,h₂⟩ := mem_biUnion.mp h₁
    obtain ⟨d,hd,h₃⟩ := mem_biUnion.mp h₂
    exact mem_biUnion.mpr ⟨P,hP,mem_biUnion.mpr ⟨w,hw,mem_biUnion.mpr
      ⟨d,hd,mem_inter.mpr ⟨h₃,ha⟩⟩⟩⟩
  apply (card_le_card hc).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p : Cols j k, ∑ _w : Fin (j+1) → Word j,
          ∑ _d ∈ Icc 1 (j+1).factorial, (3^(j-1))^(k-(j+1)) := by
      apply sum_le_sum
      intro p _
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro w _
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro d _
      exact thin_basket _ _ _
    _ = k.descFactorial (j+1) * (3^j)^(j+1) * (3^(j-1))^(k-(j+1)) := by
      simp only [sum_const, smul_eq_mul, card_univ, Cols, Fintype.card_coe,
        card_powersetCard, Fintype.card_fin, Fintype.card_fun, Nat.card_Icc,
        Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ _ := by gcongr; exact Nat.descFactorial_le_pow _ _

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {j k : ℕ}

def upPerm (e : Equiv.Perm (Fin j)) : Equiv.Perm (Fin (j+1)) where
  toFun := Fin.snoc (α := fun _ => Fin (j+1)) (fun i => (e i).castSucc) (Fin.last j)
  invFun := Fin.snoc (α := fun _ => Fin (j+1)) (fun i => (e.symm i).castSucc) (Fin.last j)
  left_inv := by intro i; cases i using Fin.lastCases <;> simp
  right_inv := by intro i; cases i using Fin.lastCases <;> simp

@[simp] theorem upPerm_cast (e : Equiv.Perm (Fin j)) (i : Fin j) :
    upPerm e i.castSucc = (e i).castSucc := by
  exact Fin.snoc_castSucc (α := fun _ => Fin (j+1)) (Fin.last j) (fun l => (e l).castSucc) i
@[simp] theorem upPerm_last (e : Equiv.Perm (Fin j)) :
    upPerm e (Fin.last j) = Fin.last j := by
  exact Fin.snoc_last (α := fun _ => Fin (j+1)) (Fin.last j) (fun l => (e l).castSucc)

theorem Exceptional.permute {a : Rows j k} (h : Exceptional a) (e : Equiv.Perm (Fin j)) :
    Exceptional (a ∘ e) := by
  obtain ⟨⟨p,hp⟩,hr⟩ := h
  constructor
  · have hs : pivot (augmented (a ∘ e)) (p ∘ upPerm e) =
        (pivot (augmented a) p).submatrix (upPerm e) (upPerm e) := by
      ext i l
      cases i using Fin.lastCases <;> simp [pivot]
    exact ⟨_, by rw [hs, det_submatrix_equiv_self]; exact hp⟩
  rintro ⟨x,hx⟩
  apply hr
  refine ⟨x,?_⟩
  ext i
  cases i using Fin.lastCases with
  | last => simpa using congrFun hx (Fin.last j)
  | cast i => simpa using congrFun hx (e.symm i).castSucc

/-- Count a family of arrangements by ordering the rows. -/
theorem ordered_count {α : Type} [LinearOrder α]
    (s : Finset (Fin j → α)) (hs : ∀ a ∈ s, ∀ e : Equiv.Perm (Fin j), (a ∘ e) ∈ s) :
    j.factorial * (s.filter StrictMono).card ≤ s.card := by
  let f : Equiv.Perm (Fin j) × ↥(s.filter StrictMono) → ↥s := fun p =>
    ⟨p.2.val ∘ p.1, hs _ (mem_filter.mp p.2.property).1 _⟩
  have hf : Function.Injective f := by
    rintro ⟨p,a⟩ ⟨q,b⟩ h
    have hab : a.val ∘ p = b.val ∘ q := congrArg Subtype.val h
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have ht : a = b := by
      apply Subtype.ext
      apply (ha.range_inj hb).mp
      simpa only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using
        congrArg Set.range hab
    subst b
    have he : p = q := Equiv.ext (fun i => ha.injective (congrFun hab i))
    rw [he]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin]
    using Fintype.card_le_of_injective f hf

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] {j k n r N : ℕ}

def comps (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℤ) :=
  (Icc (fun _ => 1) (fun _ => (n:ℤ))).filter (fun x => ∑ i, x i = n)

@[simp] theorem mem_comps {x : ι → ℤ} :
    x ∈ comps ι n ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = n := by
  rw [comps, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hl,_⟩,hs⟩
    exact ⟨fun i => hl i,hs⟩
  rintro ⟨hl,hs⟩
  refine ⟨⟨fun i => hl i, ?_⟩,hs⟩
  intro i
  exact (single_le_sum (f := x) (fun i _ => (hl i).le) (mem_univ i)).trans hs.le

theorem comps_min {x : ι → ℤ} (h : x ∈ comps ι n) : Fintype.card ι ≤ n := by
  obtain ⟨hl,hs⟩ := mem_comps.mp h
  have ht := sum_le_sum (s := univ) (f := fun _ => (1:ℤ)) (g := x) (fun i _ => hl i)
  simpa [hs] using ht

theorem comps_card (ι : Type) [Fintype ι] {n : ℕ} (hi : 0 < Fintype.card ι) (hn : 0 < n) :
    (comps ι n).card = (n-1).choose (Fintype.card ι - 1) := by
  by_cases hk : Fintype.card ι ≤ n
  swap
  · have hs : comps ι n = ∅ := eq_empty_of_forall_notMem (fun _ h => hk (comps_min h))
    rw [hs, card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  let b := n - Fintype.card ι
  have hb : (b:ℤ) + (Fintype.card ι:ℤ) = n := by unfold b; omega
  calc
    _ = ((univ : Finset ι).finsuppAntidiag b).card := by
      apply card_bij' (s := comps ι n) (t := (univ : Finset ι).finsuppAntidiag b) (fun x _ => Finsupp.equivFunOnFinite.symm (fun i => (x i - 1).toNat))
        (fun (y : ι →₀ ℕ) _ i => (y i:ℤ) + 1)
      · intro x hx
        obtain ⟨hl,hs⟩ := mem_comps.mp hx
        rw [mem_finsuppAntidiag]
        refine ⟨?_, subset_univ _⟩
        apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_sum]
        have hx1 (i) : ((x i - 1).toNat:ℤ) = x i - 1 := Int.toNat_of_nonneg (by have := hl i; omega)
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, hx1]
        rw [sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, mul_one]
        omega
      · intro y hy
        rw [mem_comps]
        refine ⟨fun i => by have := Nat.cast_nonneg (α := ℤ) (y i); omega,?_⟩
        rw [sum_add_distrib, ← Nat.cast_sum, (mem_finsuppAntidiag.mp hy).1]
        simpa using hb
      · intro x hx
        ext i
        have := (mem_comps.mp hx).1 i
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        omega
      · intro y _
        ext i
        simp
    _ = _ := by
      rw [card_finsuppAntidiag_nat_eq_choose, card_univ, show Fintype.card ι + b = n by omega]
      exact Nat.choose_symm_of_eq_add (by omega)

theorem part_lt {x : Vec k} (h : x ∈ comps (Fin k) n) (hk : 2 ≤ k) (i : Fin k) :
    x i < n := by
  obtain ⟨hl,hs⟩ := mem_comps.mp h
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨l,hne⟩ := exists_ne i
  rw [← hs]
  exact single_lt_sum hne (mem_univ _) (mem_univ _) (hl l) (fun a _ _ => (hl a).le)

/-- Positive points on an affine flat inject into compositions on the
nonpivot coordinates with one additional part for the slack. -/
theorem flat_bound {A : Mat r k} (hA : Free A) (hr : 0 < r)
    {T : Finset (Vec k)} (hc : T ⊆ comps (Fin k) n)
    (he : ∀ x ∈ T, ∀ y ∈ T, A *ᵥ x = A *ᵥ y) (hn : n ≤ N+1) :
    T.card ≤ N.choose (k-r) := by
  obtain ⟨p,hp⟩ := hA
  let P := univ.image p
  let Q : Finset (Fin k) := Pᶜ
  have hQ : Q.card = k-r := by simp [Q, P, Finset.card_compl, card_image_of_injective _ (pivot_inj hp)]
  let f : Vec k → Option ↥Q → ℤ := fun x o =>
    o.elim ((N:ℤ)+1 - ∑ i ∈ Q, x i) (fun i => x i.val)
  have hbound : T.card ≤ (comps (Option ↥Q) (N+1)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hl,hs⟩ := mem_comps.mp (hc hx)
      have hh : 0 < ∑ i ∈ P, x i := by
        apply sum_pos (fun i _ => hl i)
        exact ⟨_,mem_image_of_mem p (mem_univ ⟨0,hr⟩)⟩
      have hsum : ∑ i ∈ Q, x i + ∑ i ∈ P, x i = n := (sum_compl_add_sum P x).trans hs
      rw [Finset.mem_coe, mem_comps]
      constructor
      · rintro (_|i)
        · change 0 < (N:ℤ)+1 - ∑ i ∈ Q, x i
          omega
        exact hl _
      rw [Fintype.sum_option]
      change (N:ℤ)+1 - ∑ i ∈ Q, x i + ∑ i : ↥Q, x i.val = _
      rw [← Q.sum_subtype (p := fun i => i ∈ Q) (fun _ => Iff.rfl) x]
      push_cast
      ring
    · intro x hx y hy hxy
      apply pivot_unique hp (he x hx y hy)
      intro i hi
      have hi' : i ∈ Q := by simpa [Q, P, Set.mem_range] using hi
      exact congrFun hxy (some ⟨i,hi'⟩)
  rw [comps_card _ (by simp) (Nat.succ_pos _)] at hbound
  simpa [hQ] using hbound

def plate (a : Rows j k) (n : ℕ) : Finset (Vec k) :=
  (comps (Fin k) n).filter (fun x => augmented a *ᵥ x = (n:ℤ) • target j)

theorem plate_subset (a : Rows j k) (n : ℕ) : plate a n ⊆ comps (Fin k) n := filter_subset _ _

theorem plate_bound {a : Rows j k} (ha : Free (augmented a)) (hn : n ≤ N+1) :
    (plate a n).card ≤ N.choose (k-(j+1)) :=
  flat_bound ha (Nat.succ_pos _) (plate_subset a _)
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hn

theorem plate_mem {a : Rows j k} {x : Vec k} :
    x ∈ plate a n ↔ (∀ i, 0 < x i) ∧ augmented a *ᵥ x = (n:ℤ) • target j := by
  rw [plate, mem_filter, mem_comps]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hx,he⟩
  exact ⟨⟨hx,by simpa using congrFun he (Fin.last j)⟩,he⟩

theorem plate_word {a : Rows j k} {x : Vec k} :
    x ∈ plate a n ↔ x ∈ comps (Fin k) n ∧ ∀ t, form (a t).val ⬝ᵥ x = 0 := by
  rw [plate, mem_filter]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h, fun t => by simpa using congrFun hh t.castSucc⟩
  rintro ⟨h,hh⟩
  refine ⟨h, ?_⟩
  ext i
  cases i using Fin.lastCases <;> simp [hh,(mem_comps.mp h).2]

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {j k n m N : ℕ} {a : Rows j k}

theorem point_free (h : Free (augmented a)) (hr : Regular (augmented a) (target j))
    (hk : 2 ≤ k) {x : Vec k} (hx : x ∈ plate a n) (i : Fin k) :
    Free (extend (augmented a) (Pi.single i 1)) := by
  obtain ⟨t,ht⟩ := hr
  apply h.extend _ (x - (n:ℤ) • t)
  · rw [mulVec_sub, (plate_mem.mp hx).2, mulVec_smul, ht, sub_self]
  rw [single_dotProduct, one_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hx0 := (plate_mem.mp hx).1 i
  have hx1 := part_lt (plate_subset a _ hx) hk i
  by_cases hi : t i ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hi
    omega
  have := le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ t i by omega)
  omega

def stripBound (N k j : ℕ) :=
  if j+2 ≤ k then N.choose (k-(j+2)) else 0

theorem single_bound (h : Free (augmented a)) (hr : Regular (augmented a) (target j))
    (hk : 2 ≤ k) (hn : n ≤ N+1) (i : Fin k) (u : ℕ) :
    ((plate a n).filter (fun x => x i = (u:ℤ))).card ≤ stripBound N k j := by
  by_cases hh : (plate a n).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hh, filter_empty, card_empty]
    exact Nat.zero_le _
  obtain ⟨x,hx⟩ := hh
  have he := point_free h hr hk hx i
  rw [stripBound, if_pos he.le]
  apply flat_bound he (by omega) ((filter_subset _ _).trans (plate_subset a n)) _ hn
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  rw [extend_eq, extend_eq, single_dotProduct, single_dotProduct, hy', hz',
    (plate_mem.mp hy).2, (plate_mem.mp hz).2]

theorem edge_bound (h : Free (augmented a)) (hr : Regular (augmented a) (target j))
    (hk : 2 ≤ k) (hn : n ≤ N+1) (L : ℕ) :
    ((plate a n).filter (fun x => ¬ ∀ i, (L:ℤ) < x i)).card ≤
    k * (L * stripBound N k j) := by
  let T (i : Fin k) (u : ℕ) := (plate a n).filter fun x => x i = (u:ℤ)
  have ht : (plate a n).filter (fun x => ¬ ∀ i, (L:ℤ) < x i) ⊆
      univ.biUnion (fun i => (Icc 1 L).biUnion (T i)) := by
    intro x hx
    obtain ⟨h0,h1⟩ := mem_filter.mp hx
    push Not at h1
    obtain ⟨i,hi⟩ := h1
    have := (plate_mem.mp h0).1 i
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨(x i).toNat,mem_Icc.mpr
      (by omega),mem_filter.mpr ⟨h0, by omega⟩⟩⟩
  apply (card_le_card ht).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : Fin k, ∑ _u ∈ Icc 1 L, stripBound N k j := by
      apply sum_le_sum
      intro i _
      exact card_biUnion_le.trans (sum_le_sum (fun u _ => single_bound h hr hk hn i u))
    _ = _ := by simp [Nat.card_Icc]

def cost (N k j : ℕ) := k * (((k+2)*(j+1).factorial) * stripBound N k j)

theorem shift_bound (h : Free (augmented a)) (hr : Regular (augmented a) (target j))
    (hk : 2 ≤ k) (hn : n ≤ N+1) (hnear : |(m:ℤ)-n| ≤ 1) :
    (plate a n).card ≤ (plate a m).card + cost N k j := by
  let L := (k+2)*(j+1).factorial
  obtain ⟨t,ht,ht'⟩ := Regular.bounded h (augmented_small a) target_bound hr
  let v : Vec k := ((m:ℤ)-n) • t
  have hsmall : ((plate a n).filter (fun x => ∀ i, (L:ℤ) < x i)).card ≤ (plate a m).card := by
    apply card_le_card_of_injOn (fun x => x + v)
    · intro x hx
      obtain ⟨hx,hL⟩ := mem_filter.mp hx
      rw [Finset.mem_coe, plate_mem]
      constructor
      · intro i
        have hv : |v i| ≤ L := by
          rw [show v i = ((m:ℤ)-n)*t i from rfl, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hnear).trans (ht' i)
        change 0 < x i + v i
        have := hL i
        have hv1 := (abs_le.mp hv).1
        omega
      change augmented a *ᵥ (x + (((m:ℤ)-n) • t)) = _
      rw [mulVec_add, mulVec_smul, (plate_mem.mp hx).2, ht, ← add_smul, add_sub_cancel]
    · exact fun _ _ _ _ he => add_right_cancel he
  rw [← card_filter_add_card_filter_not (s := plate a n) (fun x => ∀ i, (L:ℤ) < x i)]
  exact Nat.add_le_add hsmall (edge_bound h hr hk hn L)

def jump (n m : ℕ) (a : Rows j k) : ℚ :=
  |((plate a n).card:ℚ) - (plate a m).card|

theorem jump_cost (h : Free (augmented a)) (hr : Regular (augmented a) (target j))
    (hk : 2 ≤ k) (hn : n ≤ N+1) (hm : m ≤ N+1) (hnear : |(m:ℤ)-n| ≤ 1) :
    jump n m a ≤ (cost N k j:ℚ) := by
  have hnm := shift_bound h hr hk hn hnear
  have hmn := shift_bound h hr hk hm (show |(n:ℤ)-m| ≤ 1 by rw [abs_sub_comm]; exact hnear)
  rw [jump, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast hmn
  rw [sub_le_iff_le_add]
  exact_mod_cast hnm.trans_eq (add_comm _ _)

theorem jump_crude (h : Free (augmented a)) (hn : n ≤ N+1) (hm : m ≤ N+1) :
    jump n m a ≤ (N.choose (k-(j+1)) : ℚ) := by
  have h₁ : ((plate a n).card:ℚ) ≤ N.choose (k-(j+1)) := by exact_mod_cast plate_bound h hn
  have h₂ : ((plate a m).card:ℚ) ≤ N.choose (k-(j+1)) := by exact_mod_cast plate_bound h hm
  have h₃ : (0:ℚ) ≤ (plate a n).card := by positivity
  have h₄ : (0:ℚ) ≤ (plate a m).card := by positivity
  rw [jump, abs_le]
  constructor <;> linarith

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {j k n m N : ℕ} {a : Rows j k}

def avoid (a : Rows j k) (T : Finset (PartialWord k)) (n : ℕ) :=
  (plate a n).filter fun x => ∀ b ∈ T, form b.val ⬝ᵥ x ≠ 0

def diff (a : Rows j k) (T : Finset (PartialWord k)) (n m : ℕ) : ℚ :=
  (avoid a T n).card - ((avoid a T m).card:ℚ)

theorem cons_plate (a : Rows j k) (b : PartialWord k) (x : Vec k) (n : ℕ) :
    x ∈ plate (Fin.cons b a) n ↔ x ∈ plate a n ∧ form b.val ⬝ᵥ x = 0 := by
  rw [plate_word, plate_word, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  tauto

theorem avoid_split (a : Rows j k) (b : PartialWord k) (T : Finset (PartialWord k)) (n : ℕ) :
    (avoid a (insert b T) n).card + (avoid (Fin.cons b a) T n).card = (avoid a T n).card := by
  have he : avoid a (insert b T) n =
      (avoid a T n).filter (fun x => form b.val ⬝ᵥ x ≠ 0) := by
    ext x
    simp [avoid, and_comm, and_left_comm]
  have he' : avoid (Fin.cons b a) T n =
      (avoid a T n).filter (fun x => ¬ form b.val ⬝ᵥ x ≠ 0) := by
    ext x
    simp only [avoid, mem_filter, cons_plate]
    tauto
  rw [he, he', card_filter_add_card_filter_not]

theorem diff_split (a : Rows j k) (b : PartialWord k) (T : Finset (PartialWord k)) (n m : ℕ) :
    diff a (insert b T) n m = diff a T n m - diff (Fin.cons b a) T n m := by
  have h (l : ℕ) : ((avoid a (insert b T) l).card:ℚ) + (avoid (Fin.cons b a) T l).card =
      (avoid a T l).card := by exact_mod_cast avoid_split a b T l
  unfold diff
  linarith only [h n,h m]

theorem free_child (h : Free (augmented a)) (b : PartialWord k)
    {x y : Vec k} (hx : x ∈ plate (Fin.cons b a) n) (hy : y ∈ plate a m)
    (hb : form b.val ⬝ᵥ y ≠ 0) (hn : 0 < n) :
    Free (augmented (Fin.cons b a)) := by
  obtain ⟨hx,h0⟩ := (cons_plate a b x n).mp hx
  rw [aug_cons]
  apply h.extend _ ((n:ℤ) • y - (m:ℤ) • x)
  · rw [mulVec_sub, mulVec_smul, mulVec_smul, (plate_mem.mp hy).2, (plate_mem.mp hx).2,
      smul_comm, sub_self]
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, h0, smul_zero, sub_zero, smul_eq_mul]
  exact mul_ne_zero (by positivity) hb


local instance (priority := high) wordOrder (k : ℕ) : LinearOrder (PartialWord k) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

local instance (priority := 2500) wordPre (k : ℕ) : Preorder (PartialWord k) :=
  (wordOrder k).toPartialOrder.toPreorder

local instance (priority := 2500) wordLT (k : ℕ) : LT (PartialWord k) := (wordPre k).toLT

def Earlier (a : Rows j k) (T : Finset (PartialWord k)) : Prop :=
  ∀ b ∈ T, ∀ i, b < a i

def spread (n m : ℕ) (a : Rows j k) : ℚ :=
  if Free (augmented a) ∧ StrictMono a then
    univ.sup' univ_nonempty (fun T => if Earlier a T then |diff a T n m| else 0)
  else 0

theorem diff_le_spread (h : Free (augmented a)) (ha : StrictMono a) (T) (ht : Earlier a T) :
    |diff a T n m| ≤ spread n m a := by
  rw [spread, if_pos ⟨h,ha⟩]
  have hu := le_sup' (s := univ) (fun S => if Earlier a S then |diff a S n m| else 0)
    (mem_univ T)
  rwa [if_pos ht] at hu

theorem spread_nn (a : Rows j k) (n m : ℕ) : 0 ≤ spread n m a := by
  by_cases h : Free (augmented a) ∧ StrictMono a
  · exact (abs_nonneg _).trans (diff_le_spread h.1 h.2 ∅ (by simp [Earlier]))
  simp [spread, h]

theorem diff_step (h : Free (augmented a)) (b : PartialWord k)
    (T : Finset (PartialWord k)) (hn : 0 < n) (hm : 0 < m)
    (ha : StrictMono (Fin.cons b a)) (ht : Earlier (Fin.cons b a) T) :
    |diff a (insert b T) n m| ≤ |diff a T n m| + spread n m (Fin.cons b a) := by
  by_cases hz : diff a (insert b T) n m = 0
  · rw [hz, abs_zero]
    exact add_nonneg (abs_nonneg _) (spread_nn _ _ _)
  rw [diff_split]
  apply (abs_sub _ _).trans
  apply add_le_add le_rfl
  by_cases hf : Free (augmented (Fin.cons b a))
  · exact diff_le_spread hf ha _ ht
  have hy : ∃ l y, y ∈ avoid a (insert b T) l := by
    by_contra! hnone
    have h0 (l) := Finset.eq_empty_of_forall_notMem (hnone l)
    exact hz (by simp [diff, h0])
  obtain ⟨l,y,hy⟩ := hy
  obtain ⟨hy,hby⟩ := mem_filter.mp hy
  have h0 (z : ℕ) (hz : 0 < z) : avoid (Fin.cons b a) T z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hf (free_child h b (mem_filter.mp hx).1 hy (hby b (mem_insert_self _ _)) hz)
  rw [diff, h0 n hn, h0 m hm, card_empty, sub_self, abs_zero]
  exact spread_nn _ _ _


theorem diff_bound (h : Free (augmented a)) (T : Finset (PartialWord k))
    (hn : 0 < n) (hm : 0 < m) (ha : StrictMono a) (ht : Earlier a T) :
    |diff a T n m| ≤ jump n m a + ∑ b ∈ T, spread n m (Fin.cons b a) := by
  induction T using Finset.induction_on_max with
  | empty => simp [diff, avoid, jump]
  | insert b T hb ih =>
    have hne : b ∉ T := fun hmem => lt_irrefl _ (hb _ hmem)
    have ht' : Earlier a T := fun x hx => ht _ (mem_insert_of_mem hx)
    have hac : StrictMono (Fin.cons b a) := Fin.strictMono_cons.mpr
      ⟨ht b (mem_insert_self _ _),ha⟩
    have hc : Earlier (Fin.cons b a) T := by
      intro c hct i
      cases i using Fin.cases
      · simpa using hb _ hct
      · simpa using ht' c hct _
    rw [sum_insert hne]
    apply (diff_step h b T hn hm hac hc).trans
    linarith only [ih ht']

def workAt (k n m j : ℕ) : ℚ := ∑ a : Rows j k, spread n m a
def charge (k n m j : ℕ) : ℚ :=
  ∑ a : Rows j k, if Free (augmented a) ∧ StrictMono a then jump n m a else 0

theorem workAt_step (k j : ℕ) (hn : 0 < n) (hm : 0 < m) :
    workAt k n m j ≤ charge k n m j + workAt k n m (j+1) := by
  have hs : workAt k n m (j+1) = ∑ a : Rows j k, ∑ b : PartialWord k,
      spread n m (Fin.cons b a) := by
    rw [workAt, ← Equiv.sum_comp (Fin.consEquiv (n := j) (fun _ => PartialWord k)),
      Fintype.sum_prod_type, sum_comm]
    rfl
  rw [hs, workAt, charge, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [spread]
  split_ifs with h
  · apply sup'_le
    intro T _
    split_ifs with ht
    · exact (diff_bound h.1 T hn hm h.2 ht).trans (add_le_add le_rfl
        (sum_le_univ_sum_of_nonneg fun _ => spread_nn _ _ _))
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => spread_nn _ _ _)
  exact add_nonneg le_rfl (sum_nonneg fun _ _ => spread_nn _ _ _)

theorem workAt_end (k n m : ℕ) : workAt k n m k = 0 := by
  apply sum_eq_zero
  intro a _
  have hn : ¬ Free (augmented a) := fun h => (Nat.not_succ_le_self k) h.le
  simp [spread, hn]

theorem workAt_total (k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    workAt k n m 0 ≤ ∑ j ∈ range k, charge k n m j := by
  have he : ∑ j ∈ range k, (workAt k n m j - workAt k n m (j+1)) = workAt k n m 0 := by
    rw [sum_range_sub', workAt_end, sub_zero]
  rw [← he]
  exact sum_le_sum fun j _ => sub_le_iff_le_add.mpr (workAt_step _ _ hn hm)


theorem charge_bound (hk : 2 ≤ k) (hn : n ≤ N+1) (hm : m ≤ N+1)
    (hnear : |(m:ℤ)-n| ≤ 1) (j : ℕ) :
    j.factorial * charge k n m j ≤ (3^k:ℚ)^j * cost N k j +
        (exceptions j k).card * (N.choose (k-(j+1)):ℚ) := by
  let U := (univ : Finset (Rows j k)).filter StrictMono
  let E := (exceptions j k).filter StrictMono
  have hc : charge k n m j ≤ U.card * (cost N k j : ℚ) +
      E.card * (N.choose (k-(j+1)):ℚ) := by
    calc
      _ ≤ ∑ a : Rows j k, ((if StrictMono a then (cost N k j:ℚ) else 0) +
          if Exceptional a ∧ StrictMono a then (N.choose (k-(j+1)):ℚ) else 0) := by
        apply sum_le_sum
        intro a _
        by_cases h : Free (augmented a) ∧ StrictMono a
        · rw [if_pos h, if_pos h.2]
          by_cases hr : Regular (augmented a) (target j)
          · exact (jump_cost h.1 hr hk hn hm hnear).trans
              (le_add_of_nonneg_right (by split <;> positivity))
          rw [if_pos (show Exceptional a ∧ StrictMono a from ⟨⟨h.1,hr⟩,h.2⟩)]
          exact (jump_crude h.1 hn hm).trans (le_add_of_nonneg_left (by positivity))
        rw [if_neg h]
        split_ifs <;> positivity
      _ = _ := by
        unfold U E exceptions
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, filter_filter,
          nsmul_eq_mul, nsmul_eq_mul]
  have hu : j.factorial * U.card ≤ (3^k)^j := by
    apply (ordered_count (univ : Finset (Rows j k)) (fun _ _ _ => mem_univ _)).trans
    rw [card_univ]
    exact card_rows _ _
  have he : j.factorial * E.card ≤ (exceptions j k).card := by
    apply ordered_count (exceptions j k)
    intro a ha e
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp ha).2).permute e⟩
  apply (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℚ) ≤ j.factorial)).trans
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hu
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast he

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
variable {k j n m N : ℕ}

def Wide (k N : ℕ) : Prop := 512*k*3^k ≤ N
def eps : ℚ := 1/500
def base (k N : ℕ) : ℚ := N.choose (k-2)
def gain (k : ℕ) : ℚ := (2:ℚ)^k / k

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem base_nn : 0 ≤ base k N := by unfold base; positivity
theorem gain_nn : 0 ≤ gain k := by unfold gain; positivity
theorem Wide.mult (h : Wide k N) : 512*k ≤ N :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^k)).trans h

theorem scale_one (h : Wide k N) (hj : j+1 ≤ k) :
    (3^k : ℚ) * N.choose j ≤ eps * N.choose (j+1) := by
  have hh : 500 * 3^k * (j+1) ≤ N-j := by
    have hu := Nat.mul_le_mul_left (500*3^k) hj
    have hv : k ≤ k*3^k := Nat.le_mul_of_pos_right _ (by positivity)
    unfold Wide at h
    have ht : 500 * 3^k * k + k ≤ N := by linarith only [hv,h]
    omega
  have ht := Nat.mul_le_mul_left (N.choose j) hh
  rw [← Nat.choose_succ_right_eq] at ht
  have hu : 500 * 3^k * N.choose j ≤ N.choose (j+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    convert ht using 1
    rw [Nat.succ_eq_add_one]; ring
  have hc : (500:ℚ) * 3^k * N.choose j ≤ N.choose (j+1) := by exact_mod_cast hu
  unfold eps
  linarith

theorem scale_down (h : Wide k N) (hj : j+2 ≤ k) :
    (3^k:ℚ)^j * N.choose (k-(j+2)) ≤ eps^j * base k N := by
  induction j with
  | zero => simp [base]
  | succ j ih =>
    let r := k-(j+1+2)
    have ht := scale_one h (show r+1 ≤ k by unfold r; omega)
    rw [show r+1 = k-(j+2) by unfold r; omega] at ht
    rw [pow_succ, mul_assoc]
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (3^k:ℚ)^j)).trans
    rw [mul_left_comm, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) eps_pos.le

theorem power_choose (k i : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    ((k:ℚ)*x)^i ≤ (i.factorial:ℚ) * (1+x)^(k+i) := by
  have hterm : x^i * ((k+i).choose i : ℚ) ≤ (1+x)^(k+i) := by
    rw [add_comm (1:ℚ) x, add_pow]
    simpa using single_le_sum (f := fun m => x^m * (1:ℚ)^(k+i-m) *
      ((k+i).choose m : ℚ)) (s := range (k+i+1)) (fun _ _ => by positivity)
      (mem_range.mpr (show i < k+i+1 by omega))
  have hv := Nat.pow_le_choose (α := ℚ) i (k+i)
  rw [show k+i+1-i=k+1 by omega, div_le_iff₀ (by positivity)] at hv
  have hw : (k:ℚ)^i ≤ ((k+i).choose i : ℚ) * i.factorial := by
    apply le_trans _ hv
    gcongr
    omega
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right hw (pow_nonneg hx i)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hterm (by positivity : (0:ℚ) ≤ i.factorial))
  exact le_of_eq (by ring)


theorem cube_two (k : ℕ) : (k:ℚ)^3 ≤ 4 * (2:ℚ)^k := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num
  have hh : 4 ≤ k := by omega
  clear hk
  induction k,hh using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    push_cast
    rw [pow_succ (2:ℚ)]
    calc
      _ ≤ ((5/4:ℚ)*k)^3 := by
        gcongr
        have h' : (4:ℚ) ≤ k := by exact_mod_cast h
        linarith
      _ ≤ _ := by
        rw [mul_pow]
        linarith only [ih,show (0:ℚ) ≤ 2^k by positivity]

theorem five_six (k : ℕ) : (k:ℚ)*(5/6:ℚ)^k ≤ 3 := by
  by_cases hk : k < 5
  · interval_cases k <;> norm_num
  have hh : 5 ≤ k := by omega
  clear hk
  induction k,hh using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h' : (5:ℚ) ≤ k := by exact_mod_cast h
    rw [pow_succ]
    push_cast
    rw [← mul_assoc, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith only [h'] : ((k:ℚ)+1)*(5/6) ≤ k)
      (by positivity)).trans ih

theorem fifth_exp (k : ℕ) : (k:ℚ)^5 * (16/15:ℚ)^k ≤ 256 * (2:ℚ)^k := by
  by_cases hk : k < 8
  · interval_cases k <;> norm_num
  have hh : 8 ≤ k := by omega
  clear hk
  induction k,hh using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h' : (8:ℚ) ≤ k := by exact_mod_cast h
    push_cast
    rw [pow_succ (16/15:ℚ),pow_succ (2:ℚ)]
    calc
      _ ≤ ((9/8:ℚ)*k)^5 * ((16/15:ℚ)^k * (16/15)) := by gcongr; linarith
      _ ≤ _ := by
        rw [mul_pow]
        linarith only [ih,show (0:ℚ) ≤ 2^k by positivity]

theorem two_linear (hk : 3 ≤ k) : 8*(k:ℚ) ≤ 3*(2:ℚ)^k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h' : (3:ℚ) ≤ k := by exact_mod_cast h
    push_cast
    rw [pow_succ]
    linarith only [h',ih]

theorem base_pos (hk : 3 ≤ k) (h : Wide k N) : 0 < base k N := by
  have := h.mult
  unfold base
  exact_mod_cast (Nat.choose_pos (show k-2 ≤ N by omega))

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k j n m N : ℕ}

theorem smooth_level (hk : 3 ≤ k) (h : Wide k N) (j : ℕ) :
    (3^k:ℚ)^(j+1) * cost N k (j+1) ≤
      ((j+1).factorial:ℚ) * (16 * eps * (1/16:ℚ)^j * gain k * base k N) := by
  have he := eps_pos
  have hb : 0 ≤ base k N := base_nn
  have hg : 0 ≤ gain k := gain_nn
  by_cases hj : (j+1)+2 ≤ k
  swap
  · rw [cost, stripBound, if_neg hj, mul_zero, mul_zero, Nat.cast_zero, mul_zero]
    positivity
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have h0 : (k:ℚ)*(k+2) ≤ 8 * gain k := by
    have hu : (k:ℚ)+2 ≤ 2*k := by exact_mod_cast (show k+2 ≤ 2*k by omega)
    rw [gain,← mul_div_assoc,le_div_iff₀ hk']
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hk'.le) hk'.le,
      cube_two k]
  have h1 : (j:ℚ)+2 ≤ 2 * 2^j := by
    have hj0 : j+2 ≤ 2*2^j := by have := Nat.lt_two_pow_self (n := j); omega
    exact_mod_cast hj0
  have hpp : (2*eps)^j ≤ (1/16:ℚ)^j := by gcongr; norm_num [eps]
  rw [cost,stripBound, if_pos hj, Nat.factorial_succ]
  push_cast
  let f := ((j+1).factorial:ℚ)
  have hf : 0 ≤ f := by unfold f; positivity
  calc
    _ = f * ((k:ℚ)*(k+2)*(j+2)) * ((3^k:ℚ)^(j+1)*N.choose (k-(j+1+2))) := by
      unfold f; ring
    _ ≤ f * ((8 * gain k) * (2 * 2^j)) * (eps^(j+1)*base k N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h0 h1 (by positivity) (by positivity)) hf)
        (scale_down h hj) (by positivity) (by positivity)
    _ = f * (16 * eps * (2*eps)^j * gain k * base k N) := by ring
    _ ≤ _ := by change _ ≤ f * _; gcongr

theorem parity_rate (hk : 3 ≤ k) (h : Wide k N) (j : ℕ) (hj : j+3 ≤ k) :
    (parityClass (j+2) k).card * (N.choose (k-(j+3)):ℚ) ≤
      ((j+2).factorial:ℚ) * (6 * eps * (1/16:ℚ)^j * gain k * base k N)
    := by
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : ((parityClass (j+2) k).card:ℚ) ≤ (2:ℚ)^(j+2) * (5*3^j:ℚ)^k := by
    have hh := parity_bound (j+2) (show 0 < k by omega)
    rw [Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  have hh : (5/3:ℚ)^k ≤ 3 * gain k := by
    rw [gain,← mul_div_assoc,le_div_iff₀ hk']
    have hv := mul_le_mul_of_nonneg_right (five_six k) (by positivity : 0 ≤ (2:ℚ)^k)
    rw [mul_comm _ (k:ℚ)]
    rwa [mul_assoc, ← mul_pow,show (5/6:ℚ)*2 = 5/3 by norm_num] at hv
  have hp0 : ((j+2).factorial:ℚ) ≥ 2 := by
    exact_mod_cast (show 2 ≤ (j+2).factorial from Nat.factorial_le (show 2 ≤ j+2 by omega))
  have he := eps_pos
  have hb : 0 ≤ base k N := base_nn
  have hg : 0 ≤ gain k := gain_nn
  have hpp : (2*eps)^j ≤ (1/16:ℚ)^j := by gcongr; norm_num [eps]
  calc
    _ ≤ (2:ℚ)^(j+2) * (5*3^j:ℚ)^k * (N.choose (k-(j+3)):ℚ) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2^(j+2)*(5/3:ℚ)^k * ((3^k:ℚ)^(j+1)*N.choose (k-(j+3))) := by
      rw [show (5*3^j:ℚ) = (5/3)*3^(j+1) by ring, mul_pow (5/3:ℚ),
        ← pow_mul, Nat.mul_comm (j+1), pow_mul]
      ring
    _ ≤ 2^(j+2) * (3 * gain k) * (eps^(j+1)*base k N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) (scale_down h hj)
        (by positivity) (by positivity)
    _ = 2 * (6 * eps * (2*eps)^j * gain k * base k N) := by ring
    _ ≤ _ := by gcongr

theorem thin_two_rate (hk : 3 ≤ k) (h : Wide k N) :
    (thin 2 k).card * (N.choose (k-3):ℚ) ≤
      ((2:ℕ).factorial:ℚ) * (11 * eps * gain k * base k N) := by
  have hu : ((thin 2 k).card:ℚ) ≤ 56*3^k := by exact_mod_cast thin_two k
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : 56 ≤ 22 * gain k := by
    rw [gain, ← mul_div_assoc, le_div_iff₀ hk']
    linarith only [two_linear hk,show (0:ℚ) ≤ 2^k by positivity]
  have he := eps_pos
  have hb : 0 ≤ base k N := base_nn
  have ht := scale_down h (j := 1) hk
  rw [pow_one,pow_one] at ht
  apply (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℚ) (N.choose (k-3)))).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℚ) ≤ 56)).trans
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ eps * base k N by positivity)).trans
  norm_num [Nat.factorial]
  exact le_of_eq (by ring)

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k j n m N : ℕ}

theorem thin_count (hj : j+4 ≤ k) :
    ((thin (j+3) k).card : ℚ) ≤ (3*k:ℚ)^(j+4) * (3^k:ℚ)^(j+2) := by
  have he := thin_bound_all (j+3) k
  have hv : ((thin (j+3) k).card : ℚ) ≤ (k:ℚ)^(j+4) * ((3:ℚ)^(j+3))^(j+4) *
      (3^(j+2):ℚ)^(k-(j+4)) := by exact_mod_cast he
  apply hv.trans
  apply le_of_eq
  rw [show (3:ℚ)^(j+3) = 3 * 3^(j+2) by ring,mul_pow 3,
    mul_assoc ((k:ℚ)^(j+4)), mul_assoc, ← pow_add, Nat.add_sub_of_le hj,
    ← pow_mul, Nat.mul_comm (j+2), pow_mul]
  ring

theorem factorial_six (j : ℕ) : 6 * (j.factorial:ℚ) ≤ (j+3).factorial := by
  have h : (6:ℚ) ≤ ((j:ℚ)+3) * ((j:ℚ)+2) * ((j:ℚ)+1) := by
    have := (show (0:ℚ) ≤ j by positivity)
    linarith only [this,show (0:ℚ) ≤ (j:ℚ)^2 by positivity,
      show (0:ℚ) ≤ (j:ℚ)^3 by positivity]
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) j.factorial)).trans
  exact le_of_eq (by ring)

theorem thin_decay (hk : 3 ≤ k) (hj : j ≤ k) :
    (3*k:ℚ)^4 * ((3*k:ℚ)*eps)^j ≤
      ((j+3).factorial:ℚ) * (3456 * (1/2:ℚ)^j * gain k) := by
  have he := eps_pos
  have hg : 0 ≤ gain k := gain_nn
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have he1 : ((3*k:ℚ)*eps)^j ≤ (1/2:ℚ)^j * (j.factorial * (16/15:ℚ)^k) := by
    rw [show (3*k:ℚ)*eps = 1/2 * ((k:ℚ)*(6*eps)) by ring,mul_pow (1/2:ℚ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (power_choose k j (show 0 ≤ 6*eps by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (pow_le_pow_right₀ (by linarith : 1 ≤ 1+6*eps) (by omega : k+j ≤ 2*k)).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num [eps]) _
  have he2 : (k:ℚ)^4 * (16/15:ℚ)^k ≤ 256 * gain k := by
    rw [gain,← mul_div_assoc,le_div_iff₀ hk',mul_right_comm, ← pow_succ]
    exact fifth_exp k
  calc
    _ ≤ (3*k:ℚ)^4 * ((1/2:ℚ)^j * (j.factorial * (16/15:ℚ)^k)) :=
      mul_le_mul_of_nonneg_left he1 (by positivity)
    _ = 81 * (j.factorial:ℚ) * (1/2:ℚ)^j * ((k:ℚ)^4 * (16/15:ℚ)^k) := by ring
    _ ≤ 81 * (j.factorial:ℚ) * (1/2:ℚ)^j * (256 * gain k) := by gcongr
    _ = 6 * (j.factorial:ℚ) * (3456 * (1/2:ℚ)^j * gain k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (factorial_six j) (by positivity)

theorem thin_high_rate (hk : 3 ≤ k) (h : Wide k N) (hj : j+4 ≤ k) :
    (thin (j+3) k).card * (N.choose (k-(j+4)):ℚ) ≤
      ((j+3).factorial:ℚ) * (3456 * eps^2 * (1/2:ℚ)^j * gain k * base k N) := by
  have he := eps_pos
  have hb : 0 ≤ base k N := base_nn
  calc
    _ ≤ ((3*k:ℚ)^(j+4)*(3^k:ℚ)^(j+2)) * (N.choose (k-(j+4)):ℚ) :=
      mul_le_mul_of_nonneg_right (thin_count hj) (by positivity)
    _ ≤ (3*k:ℚ)^(j+4)*(eps^(j+2)*base k N) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (scale_down h hj) (by positivity)
    _ = ((3*k:ℚ)^4 * ((3*k:ℚ)*eps)^j) * (eps^2*base k N) := by ring
    _ ≤ (((j+3).factorial:ℚ) * (3456 * (1/2:ℚ)^j * gain k)) * (eps^2*base k N) :=
      mul_le_mul_of_nonneg_right (thin_decay hk (by omega)) (by positivity)
    _ = _ := by ring

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k j n m N : ℕ}

theorem split_charge (hk : 3 ≤ k) (h : Wide k N) (hn : n ≤ N+1) (hm : m ≤ N+1)
    (hnear : |(m:ℤ)-n| ≤ 1) (j : ℕ) (hj : j+3 ≤ k) {t : ℚ}
    (ht : (thin (j+2) k).card * (N.choose (k-(j+3)):ℚ) ≤
      ((j+2).factorial:ℚ) * (t * gain k * base k N)) :
    charge k n m (j+2) ≤ (16*eps*(1/16:ℚ)^(j+1) + 6*eps*(1/16:ℚ)^j + t)
        * gain k * base k N := by
  have hc : ((exceptions (j+2) k).card:ℚ) ≤
      (parityClass (j+2) k).card + ((thin (j+2) k).card:ℚ) := by
    have hh := card_le_card (show exceptions (j+2) k ⊆ parityClass (j+2) k ∪ thin (j+2) k by
      intro a ha
      rw [mem_union]
      by_cases hp : a ∈ parityClass (j+2) k
      · exact Or.inl hp
      exact Or.inr (mem_sdiff.mpr ⟨ha,hp⟩))
    exact_mod_cast hh.trans (card_union_le _ _)
  have he := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℚ) (N.choose (k-(j+3))))
  rw [add_mul] at he
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (j+2).factorial by positivity)
  apply (charge_bound (by omega : 2 ≤ k) hn hm hnear (j+2)).trans
  apply (add_le_add (smooth_level hk h (j+1)) (he.trans (add_le_add (parity_rate hk h j hj) ht))).trans
  exact le_of_eq (by ring)

theorem charge_one (hk : 3 ≤ k) (h : Wide k N) (hn : n ≤ N+1) (hm : m ≤ N+1)
    (hnear : |(m:ℤ)-n| ≤ 1) :
    charge k n m 1 ≤ 32/1000 * gain k * base k N := by
  have he : exceptions 1 k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    have := (exception_min (mem_filter.mp ha).2).1
    omega
  have hu := charge_bound (by omega : 2 ≤ k) hn hm hnear 1
  rw [he,card_empty,Nat.cast_zero,zero_mul,add_zero] at hu
  have ht := hu.trans (smooth_level hk h 0)
  norm_num [eps,Nat.factorial] at ht ⊢
  exact ht

theorem charge_two (hk : 3 ≤ k) (h : Wide k N) (hn : n ≤ N+1) (hm : m ≤ N+1)
    (hnear : |(m:ℤ)-n| ≤ 1) :
    charge k n m 2 ≤ 36/1000 * gain k * base k N := by
  have ht := split_charge hk h hn hm hnear 0 hk (thin_two_rate hk h)
  norm_num [eps] at ht ⊢
  exact ht

theorem charge_high (hk : 3 ≤ k) (h : Wide k N) (hn : n ≤ N+1) (hm : m ≤ N+1)
    (hnear : |(m:ℤ)-n| ≤ 1) (j : ℕ) (hj : j+4 ≤ k) :
    charge k n m (j+3) ≤ (1/2:ℚ)^j * (15/1000 * gain k * base k N) := by
  have ht := split_charge hk h hn hm hnear (j+1) hj (thin_high_rate hk h hj)
  have hp : (1/16:ℚ)^j ≤ (1/2:ℚ)^j := by gcongr; norm_num
  have hg : 0 ≤ gain k := gain_nn
  have hb : 0 ≤ base k N := base_nn
  apply ht.trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  apply mul_le_mul_of_nonneg_right _ hg
  rw [pow_succ,pow_succ]
  unfold eps
  linarith only [hp,show (0:ℚ) ≤ (1/2:ℚ)^j by positivity]

theorem tail_bound (hk : 3 ≤ k) (h : Wide k N) (hn : n ≤ N+1) (hm : m ≤ N+1)
    (hnear : |(m:ℤ)-n| ≤ 1) :
    ∑ j ∈ range (k-1), charge k n m (j+1) ≤ gain k / 10 * base k N := by
  have hb : 0 ≤ base k N := base_nn
  have hg : 0 ≤ gain k := gain_nn
  have hp : ∑ j ∈ range (k-3), (1/2:ℚ)^j ≤ 2 := by
    have hu := geom_sum_mul (1/2:ℚ) (k-3)
    linarith only [hu, show (0:ℚ) ≤ (1/2:ℚ)^(k-3) by positivity]
  have hc : ∑ j ∈ range (k-3), charge k n m (j+3) ≤ 2*(15/1000 * gain k * base k N) := by
    apply (sum_le_sum (s := range (k-3)) (fun j hj => charge_high hk h hn hm hnear j
      (by have := mem_range.mp hj; omega))).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  rw [show k-1 = k-3+1+1 by omega, sum_range_succ', sum_range_succ']
  apply (add_le_add (add_le_add hc (charge_two hk h hn hm hnear)) (charge_one hk h hn hm hnear)).trans
  linarith only [mul_nonneg hg hb]

end
end StrictBags

namespace StrictBags
open Finset Matrix
noncomputable section
open scoped Classical
variable {k n m N : ℕ}

def nilRows (k : ℕ) : Rows 0 k := Fin.elim0
def nonzero (k : ℕ) : Finset (PartialWord k) := univ.filter (fun b => ∃ i, b.val i ≠ 1)
def almost (k n : ℕ) : Finset (Vec k) := avoid (nilRows k) (nonzero k) n

theorem nil_free (hk : 0 < k) : Free (augmented (nilRows k)) := by
  refine ⟨fun _ => ⟨0,hk⟩, ?_⟩
  have : Subsingleton (Fin (0+1)) := ⟨fun i j => by omega⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ (Fin.last 0)]
  change augmented (nilRows k) (Fin.last 0) ⟨0,hk⟩ ≠ 0
  rw [aug_last]; exact one_ne_zero

@[simp] theorem nil_plate (a : Rows 0 k) (n : ℕ) : plate a n = comps (Fin k) n := by
  ext x
  simp [plate_word]

theorem almost_mem {x : Vec k} :
    x ∈ almost k n ↔ x ∈ comps (Fin k) n ∧ ∀ b ∈ nonzero k, form b.val ⬝ᵥ x ≠ 0 := by
  rw [almost, avoid, nil_plate, mem_filter]

theorem bin_step (hk : 3 ≤ k) (hn : 0 < n) :
    n.choose (k-1) = (n-1).choose (k-1) + (n-1).choose (k-2) := by
  have he := Nat.choose_succ_right n (k-2) hn
  rw [show k-2+1 = k-1 by omega,add_comm] at he
  exact he

theorem jump_zero (hk : 3 ≤ k) (hn : 0 < N) (hm : 0 < m) (hnear : |(m:ℤ)-N| = 1) :
    charge k N m 0 ≤ base k N := by
  rw [charge, Fintype.sum_unique]
  split
  swap
  · exact base_nn
  rw [jump, nil_plate, nil_plate, comps_card _ (by simp; omega) hn, comps_card _ (by simp; omega) hm,
    Fintype.card_fin]
  unfold base
  have hor := abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp hnear
  rcases hor with hu|hu
  · have hh : m-1 = N := by omega
    rw [hh, bin_step hk hn, Nat.cast_add]
    have hv : ((N-1).choose (k-2):ℚ) ≤ N.choose (k-2) := by
      exact_mod_cast Nat.choose_le_choose (k-2) (Nat.sub_le N 1)
    rw [abs_sub_comm,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    exact hv
  · have hh : N-1 = m := by omega
    rw [hh, bin_step hk hm, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_choose (k-2) (show m-1 ≤ N by omega)

/-- All partial signed relations together give a small adjacent error. -/
theorem partial_bound (hk : 3 ≤ k) (h : Wide k N) (hm : 0 < m)
    (hnear : |(m:ℤ)-N| = 1) :
    |((almost k N).card : ℚ) - (almost k m).card| ≤
      (1 + gain k / 10) * base k N := by
  have hr := h.mult
  have hn : 0 < N := by omega
  have hu := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hnear
  have hu' : m ≤ N+1 := by omega
  have hd : |diff (nilRows k) (nonzero k) N m| ≤ workAt k N m 0 := by
    rw [workAt, Fintype.sum_unique, Subsingleton.elim (default : Rows 0 k) (nilRows k)]
    exact diff_le_spread (nil_free (by omega)) (fun {i} => Fin.elim0 i) _ (fun _ _ i => Fin.elim0 i)
  apply (hd.trans (workAt_total k hn hm)).trans
  have hs : ∑ j ∈ range k, charge k N m j =
      (∑ j ∈ range (k-1), charge k N m (j+1)) + charge k N m 0 := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      sum_range_succ' (charge k N m) (k-1)
  rw [hs, add_mul, one_mul, add_comm (base k N)]
  exact add_le_add (tail_bound hk h (Nat.le_succ N) hu' hnear.le) (jump_zero hk hn hm hnear)

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k n m N : ℕ}

def Distinct (x : Vec k) : Prop := ∀ S T : Finset (Fin k), S.sum x = T.sum x → S = T
def good (k n : ℕ) := (comps (Fin k) n).filter Distinct

theorem form_dot (b : Word k) (x : Vec k) :
    form b ⬝ᵥ x = ∑ i with b i = 2, x i - ∑ i with b i = 0, x i := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  unfold form
  generalize b i = z
  fin_cases z <;> simp

theorem good_subset : good k n ⊆ almost k n := by
  intro x hx
  obtain ⟨hc,hd⟩ := mem_filter.mp hx
  rw [almost_mem]
  refine ⟨hc,?_⟩
  intro b hb he
  rw [form_dot, sub_eq_zero] at he
  have ht := hd _ _ he
  obtain ⟨i,hi⟩ := (mem_filter.mp hb).2
  have huu := Finset.ext_iff.mp ht i
  simp at huu
  omega

def signBetween (S T : Finset (Fin k)) : Word k := fun i =>
  if i ∈ S then (if i ∈ T then 1 else 2) else (if i ∈ T then 0 else 1)

theorem between_dot (S T : Finset (Fin k)) (x : Vec k) :
    form (signBetween S T) ⬝ᵥ x = S.sum x - T.sum x := by
  have he (U : Finset (Fin k)) : U.sum x = ∑ i, if i ∈ U then x i else 0 := by
    simp
  rw [he S, he T, ← sum_sub_distrib]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [form,signBetween,hs,ht]

theorem only_compl {x : Vec k} (hx : x ∈ almost k n) (S T : Finset (Fin k))
    (he : S.sum x = T.sum x) : S = T ∨ S = Tᶜ := by
  by_contra! h
  have hnon : ∃ i, signBetween S T i ≠ 1 := by
    by_contra! hu
    apply h.1
    ext i
    have := hu i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [signBetween]
  have hzero : ∃ i, signBetween S T i = 1 := by
    by_contra! hu
    apply h.2
    ext i
    have := hu i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [signBetween]
  exact (almost_mem.mp hx).2 ⟨signBetween S T,hzero⟩ (mem_filter.mpr ⟨mem_univ _,hnon⟩)
    ((between_dot S T x).trans (sub_eq_zero.mpr he))

theorem odd_good (k : ℕ) (hn : Odd n) : good k n = almost k n := by
  apply Subset.antisymm good_subset
  intro x hx
  have hc := (almost_mem.mp hx).1
  apply mem_filter.mpr
  refine ⟨hc,?_⟩
  intro S T he
  rcases only_compl hx S T he with ht|ht
  · exact ht
  subst S
  have hs := (sum_compl_add_sum T x).trans (mem_comps.mp hc).2
  obtain ⟨a,ha⟩ := hn
  rw [ha] at hs
  push_cast at hs
  rw [he] at hs
  change T.sum x + T.sum x = 2*(a:ℤ)+1 at hs
  omega

def half (m : ℕ) (S : Finset (Fin k)) :=
  (comps (Fin k) (2*m)).filter (fun x => S.sum x = (m:ℤ))

def survivors (m : ℕ) (S : Finset (Fin k)) :=
  (half m S).filter (fun x => x ∈ almost k (2*m))

theorem half_compl (m : ℕ) (S : Finset (Fin k)) : half m Sᶜ = half m S := by
  ext x
  simp only [half, mem_filter]
  exact and_congr_right (fun hc => by
    have := (sum_compl_add_sum S x).trans (mem_comps.mp hc).2
    push_cast at this
    constructor <;> intro hy <;> linarith only [this, hy])

theorem good_no_half (hk : 0 < k) {x : Vec k} (hx : x ∈ good k (2*m))
    (S : Finset (Fin k)) : S.sum x ≠ (m:ℤ) := by
  intro he
  obtain ⟨hc,hd⟩ := mem_filter.mp hx
  have hs := (sum_compl_add_sum S x).trans (mem_comps.mp hc).2
  have ht := hd Sᶜ S (by push_cast at hs; linarith)
  have := Finset.ext_iff.mp ht ⟨0,hk⟩
  simp at this

theorem at_most_two (hk : 0 < k) (m : ℕ) (x : Vec k) :
    (univ.filter fun S : Finset (Fin k) => x ∈ survivors m S).card ≤
      if x ∈ almost k (2*m) \ good k (2*m) then 2 else 0 := by
  let T := univ.filter fun S : Finset (Fin k) => x ∈ survivors m S
  by_cases hn : T.Nonempty
  swap
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _
  obtain ⟨S,hS⟩ := hn
  obtain ⟨h'h,hx⟩ := mem_filter.mp (mem_filter.mp hS).2
  have he : S.sum x = (m:ℤ) := (mem_filter.mp h'h).2
  rw [if_pos (mem_sdiff.mpr ⟨hx,fun h => good_no_half hk h _ he⟩)]
  have hs : T ⊆ {S,Sᶜ} := by
    intro U hu
    have hU : U.sum x = (m:ℤ) := (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).2).1).2
    simpa using only_compl hx U S (hU.trans he.symm)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

set_option maxHeartbeats 900000 in
theorem survivors_bound (hk : 0 < k) (m : ℕ) :
    (∑ S : Finset (Fin k), (survivors m S).card) + 2 * (good k (2*m)).card ≤
        2 * (almost k (2*m)).card := by
  let C := comps (Fin k) (2*m)
  let T := almost k (2*m) \ good k (2*m)
  have hT : T ⊆ C := fun _ h => (almost_mem.mp (mem_sdiff.mp h).1).1
  have hcard (S : Finset (Fin k)) : (survivors m S).card = ∑ x ∈ C,
      if x ∈ survivors m S then 1 else 0 := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext x
    rw [mem_filter (s := C)]
    exact ⟨fun h => ⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩,fun h => h.2⟩
  have ht : ∑ S : Finset (Fin k), (survivors m S).card ≤ 2*T.card := by
    simp_rw [hcard]
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ C, if x ∈ T then 2 else 0 := by
        apply sum_le_sum
        intro x _
        rw [← card_filter]
        exact at_most_two hk m x
      _ = _ := by
        rw [sum_ite_mem, inter_eq_right.mpr hT, sum_const, smul_eq_mul, mul_comm]
  have htc : T.card + (good k (2*m)).card = (almost k (2*m)).card :=
    card_sdiff_add_card_eq_card good_subset
  omega

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k m : ℕ} {S : Finset (Fin k)}

def part (S : Finset (Fin k)) (x : Vec k) : ↥S → ℤ := fun i => x i.val

theorem part_mem (S : Finset (Fin k)) (x : Vec k) (m : ℕ) :
    part S x ∈ comps ↥S m ↔ (∀ i ∈ S, 0 < x i) ∧ S.sum x = (m:ℤ) := by
  rw [mem_comps]
  have hs : ∑ i, part S x i = S.sum x :=
    (S.sum_subtype (p := fun i => i ∈ S) (fun _ => Iff.rfl) x).symm
  rw [hs]
  exact and_congr_left' ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h _ i.property⟩

theorem halves {x : Vec k} :
    x ∈ half m S ↔ part S x ∈ comps ↥S m ∧ part Sᶜ x ∈ comps ↥(Sᶜ) m := by
  rw [half, mem_filter, mem_comps, part_mem, part_mem]
  have hs : Sᶜ.sum x + S.sum x = ∑ i, x i := sum_compl_add_sum S x
  push_cast
  constructor
  · rintro ⟨⟨hx,hh⟩,he⟩
    exact ⟨⟨fun i _ => hx i,he⟩,fun i _ => hx i,by linarith⟩
  rintro ⟨⟨hx,he⟩,hy,hf⟩
  exact ⟨⟨fun i => if h : i ∈ S then hx _ h else hy _ (mem_compl.mpr h),by linarith⟩,he⟩

theorem part_inject {x y : Vec k} (h : part S x = part S y) (hc : part Sᶜ x = part Sᶜ y) :
    x = y := by
  ext i
  by_cases hi : i ∈ S
  · exact congrFun h ⟨i,hi⟩
  exact congrFun hc ⟨i, mem_compl.mpr hi⟩

theorem half_product (S : Finset (Fin k)) (m : ℕ) :
    (half m S).card = (comps ↥S m).card * (comps ↥(Sᶜ) m).card := by
  rw [← card_product]
  apply card_bij (s := half m S) (t := (comps ↥S m) ×ˢ (comps ↥(Sᶜ) m))
    (fun x _ => (part S x,part Sᶜ x))
  · exact fun _ hx => mem_product.mpr (halves.mp hx)
  · exact fun _ _ _ _ he => part_inject (congrArg Prod.fst he) (congrArg Prod.snd he)
  rintro ⟨a,b⟩ hab
  let z : Vec k := fun i => if h : i ∈ S then a ⟨i,h⟩ else b ⟨i,mem_compl.mpr h⟩
  have ha : part S z = a := by
    ext i
    simp [part,z,i.property]
  have hb : part Sᶜ z = b := by
    ext i
    simp [part,z,mem_compl.mp i.property]
  refine ⟨z,halves.mpr ?_,by rw [ha,hb]⟩
  rw [ha,hb]
  exact mem_product.mp hab

theorem half_nonempty {x : Vec k} (h : x ∈ half m S) (hm : 0 < m) :
    S.Nonempty ∧ Sᶜ.Nonempty := by
  constructor
  · by_contra hn
    have := (mem_filter.mp h).2
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at this
    omega
  by_contra hn
  have h' : x ∈ half m Sᶜ := by rwa [half_compl]
  have := (mem_filter.mp h').2
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at this
  omega

theorem half_card (hs : 0 < S.card) (hu : S.card < k) (hm : 0 < m) :
    (half m S).card = (m-1).choose (S.card-1) * (m-1).choose (k-S.card-1) := by
  have ht : Sᶜ.card = k-S.card := by simp [Finset.card_compl]
  rw [half_product, comps_card _ (by rw [Fintype.card_coe]; exact hs) hm, comps_card _ (by rw [Fintype.card_coe, ht]; omega) hm]
  simp

def move (i l : Fin k) (x : Vec k) := x + Pi.single l (x i) - Pi.single i (x i)

theorem move_other {i l t : Fin k} (x : Vec k) (hi : t ≠ i) (hl : t ≠ l) :
    move i l x t = x t := by simp [move,hi,hl]

theorem move_sum {i l : Fin k} (x : Vec k) (hi : i ∈ S) (hl : l ∈ S) :
    S.sum (move i l x) = S.sum x := by
  simp only [move,Pi.sub_apply,Pi.add_apply, sum_sub_distrib,sum_add_distrib]
  have hz (t : Fin k) (ht : t ∈ S) : ∑ u ∈ S, (Pi.single t (x i) : Vec k) u = x i := by
    rw [sum_eq_single_of_mem t ht]
    · simp
    intro u _ hn
    simp [hn]
  rw [hz i hi,hz l hl,add_sub_cancel_right]

theorem move_part {i l : Fin k} {x : Vec k} (h : x ∈ half m S)
    (hi : i ∈ S) (hl : l ∈ S) (hne : i ≠ l) :
    part (S.erase i) (move i l x) ∈ comps ↥(S.erase i) m := by
  have hp := (mem_comps.mp (mem_filter.mp h).1).1
  rw [part_mem]
  constructor
  · intro t ht
    have ht' := (mem_erase.mp ht).1
    by_cases he : t = l
    · subst t
      simp only [move,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne ht',
        sub_zero]
      exact add_pos (hp _) (hp _)
    rw [move_other x ht' he]
    apply hp
  have hz : move i l x i = 0 := by simp [move,hne]
  have hu := add_sum_erase S (move i l x) hi
  rw [hz, zero_add, move_sum x hi hl, (mem_filter.mp h).2] at hu
  exact hu

theorem move_comp {i l : Fin k} (x : Vec k) (hi : i ∈ S) (hl : l ∈ S) :
    part Sᶜ (move i l x) = part Sᶜ x := by
  ext t
  have ht := mem_compl.mp t.property
  exact move_other x (by rintro he; exact ht (he.symm ▸ hi)) (by rintro he; exact ht (he.symm ▸ hl))

theorem move_unique {i l : Fin k} {x y : Vec k} {b : Vec k}
    (hi : i ∈ S) (hl : l ∈ S) (hb : b i ≠ b l) (hx : b ⬝ᵥ x = 0) (hy : b ⬝ᵥ y = 0)
    (h1 : part (S.erase i) (move i l x) = part (S.erase i) (move i l y))
    (h2 : part Sᶜ x = part Sᶜ y) : x = y := by
  have hne : i ≠ l := fun he => hb (he ▸ rfl)
  have he : move i l x = move i l y := by
    apply part_inject _ (by rw [move_comp x hi hl, move_comp y hi hl, h2])
    ext t
    by_cases ht : t.val = i
    · simp [part,ht,move,hne]
    exact congrFun h1 ⟨t.val, mem_erase.mpr ⟨ht,t.property⟩⟩
  have hu := congrArg (fun z => b ⬝ᵥ z) he
  simp only [move, dotProduct_sub, dotProduct_add, dotProduct_single,hx,hy,zero_add] at hu
  rw [← sub_mul, ← sub_mul] at hu
  have hv := mul_left_cancel₀ (sub_ne_zero.mpr hb.symm) hu
  unfold move at he
  rw [hv] at he
  exact add_right_cancel (sub_left_inj.mp he)

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k m : ℕ} {S : Finset (Fin k)}

def cut (m : ℕ) (S : Finset (Fin k)) (b : Vec k) :=
  (half m S).filter fun x => b ⬝ᵥ x = 0

def varies (b : Vec k) (S : Finset (Fin k)) : Prop :=
  ∃ i ∈ S, ∃ l ∈ S, b i ≠ b l

theorem flat_side {b : Vec k} (h : ¬ varies b S) {i : Fin k} (hi : i ∈ S) (x : Vec k) :
    ∑ t ∈ S, b t * x t = b i * S.sum x := by
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [show b l = b i from by_contra (fun he => h ⟨l,hl,i,hi,he⟩)]

theorem must_vary (hm : 0 < m) {b : PartialWord k} (hb : b ∈ nonzero k)
    {x : Vec k} (hx : x ∈ cut m S (form b.val)) : varies (form b.val) S ∨ varies (form b.val) Sᶜ := by
  by_contra! h
  obtain ⟨h0,h1⟩ := h
  obtain ⟨hc,he⟩ := mem_filter.mp hx
  obtain ⟨hs,ht⟩ := half_nonempty hc hm
  obtain ⟨i,hi⟩ := b.property
  obtain ⟨l,hl⟩ := (mem_filter.mp hb).2
  have ha : form b.val i = 0 := by simp [form,hi]
  have hb' : form b.val l ≠ 0 := by unfold form val; omega
  have hu (s : Fin k) (hs : s ∈ S) (t : Fin k) (ht : t ∈ Sᶜ) :
      form b.val t + form b.val s = 0 := by
    have hc' : x ∈ half m Sᶜ := by rwa [half_compl]
    rw [dotProduct, ← sum_compl_add_sum S,flat_side h1 ht,flat_side h0 hs,
      (mem_filter.mp hc).2,(mem_filter.mp hc').2,← add_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (by positivity)
  have heq (r : Fin k) : form b.val r = 0 := by
    by_cases hr : r ∈ S
    · obtain ⟨t,htt⟩ := ht
      by_cases hj : i ∈ S
      · linarith only [hu i hj t htt, hu r hr t htt,ha]
      linarith only [hu r hr i (mem_compl.mpr hj),ha]
    obtain ⟨s,hss⟩ := hs
    by_cases hj : i ∈ S
    · linarith only [hu i hj r (mem_compl.mpr hr),ha]
    linarith only [hu s hss i (mem_compl.mpr hj),hu s hss r (mem_compl.mpr hr),ha]
  exact hb' (heq l)

theorem one_ratio (hm : 2*k ≤ m) {a : ℕ} (h : a+1 ≤ k) :
    m * (m-1).choose a ≤ 2*k * (m-1).choose (a+1) := by
  calc
    _ ≤ 2 * (m-1-a) * (m-1).choose a :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((m-1).choose (a+1) * (a+1)) := by rw [Nat.choose_succ_right_eq]; ring
    _ ≤ 2 * ((m-1).choose (a+1) * k) := by gcongr
    _ = _ := by ring

theorem cut_side {b : Vec k} (hv : varies b S) (hm : 2*k ≤ m) :
    m * (cut m S b).card ≤ 2*k * (half m S).card := by
  obtain ⟨i,hi,l,hl,hb⟩ := hv
  have hne : i ≠ l := fun he => hb (he ▸ rfl)
  let U := S.erase i
  have hl' : l ∈ U := mem_erase.mpr ⟨hne.symm,hl⟩
  have hcard : S.card ≤ k := by simpa using S.card_le_univ
  have hU : U.card = S.card - 1 := card_erase_of_mem hi
  have hU' := card_pos.mpr (show U.Nonempty from ⟨l,hl'⟩)
  have he : (cut m S b).card ≤ (comps ↥U m).card * (comps ↥(Sᶜ) m).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun x => (part U (move i l x),part Sᶜ x))
    · intro x hx
      have hh := (mem_filter.mp hx).1
      exact mem_product.mpr ⟨move_part hh hi hl hne, (halves.mp hh).2⟩
    intro x hx y hy he
    exact move_unique hi hl hb (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  apply (Nat.mul_le_mul_left m he).trans
  rw [half_product, ← mul_assoc, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have hm' : 0 < m := by omega
  rw [comps_card _ (by rw [Fintype.card_coe];omega) hm',
      comps_card _ (by rw [Fintype.card_coe];omega) hm',
      Fintype.card_coe,Fintype.card_coe,← hU]
  have hr := one_ratio hm (show U.card-1+1 ≤ k by omega)
  rwa [Nat.sub_add_cancel hU'] at hr

theorem cut_bound (hm : 2*k ≤ m) (hm' : 0 < m) {b : PartialWord k} (hb : b ∈ nonzero k) :
    m * (cut m S (form b.val)).card ≤ 2*k * (half m S).card := by
  by_cases hn : (cut m S (form b.val)).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x,hx⟩ := hn
  rcases must_vary hm' hb hx with h|h
  · exact cut_side h hm
  have he := cut_side h hm
  simpa only [cut,half_compl] using he

theorem nonzero_card (k : ℕ) : (nonzero k).card ≤ 3^k := by
  apply (card_le_univ _).trans
  simpa only [card_word] using
    Fintype.card_le_of_injective (fun a : PartialWord k => a.val) Subtype.val_injective

theorem survivor_ratio (hk : 0 < k) (h : Wide k (2*m)) (S : Finset (Fin k)) :
    99 * (half m S).card ≤ 100 * (survivors m S).card := by
  have hh := h.mult
  have hm : 2*k ≤ m := by omega
  have hm' : 0 < m := by omega
  let T := half m S \ survivors m S
  have ht : T ⊆ (nonzero k).biUnion (fun b => cut m S (form b.val)) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    have h3 : x ∉ almost k (2*m) := fun hu => h2 (mem_filter.mpr ⟨h1,hu⟩)
    rw [almost_mem] at h3
    have h4 := not_and.mp h3 (mem_filter.mp h1).1
    push Not at h4
    obtain ⟨b,hb,he⟩ := h4
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨h1,he⟩⟩
  have h5 : m*T.card ≤ 2*k*3^k*(half m S).card := by
    apply (Nat.mul_le_mul_left m ((card_le_card ht).trans card_biUnion_le)).trans
    rw [mul_sum]
    apply (sum_le_sum (fun b hb => cut_bound (S := S) hm hm' hb)).trans
    rw [sum_const, smul_eq_mul, ← mul_assoc, mul_comm _ (2*k)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (nonzero_card k))
  have h6 : 100*(2*k*3^k) ≤ m := by
    unfold Wide at h
    linarith only [h, show 0 ≤ k*3^k by positivity]
  have h7 : 100*T.card ≤ (half m S).card := by
    apply Nat.le_of_mul_le_mul_left _ hm'
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left 100 h5).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h6
  have h8 : T.card + (survivors m S).card = (half m S).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k m a b d : ℕ}

theorem Wide.sq (h : Wide k (2*m)) : 20*k*k ≤ m := by
  have hk : k ≤ 3^k := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by decide) k)
  have he := Nat.mul_le_mul_left (512*k) hk
  unfold Wide at h
  nlinarith only [he,h,Nat.zero_le (k*k)]

theorem volume (hk : 0 < k) (h : Wide k (2*m)) (hd : d ≤ k) :
    (19/20:ℚ) * (↑(2*m:ℕ):ℚ)^d ≤ 2^d * (↑(m-k:ℕ):ℚ)^d := by
  have hm : k ≤ m := by have := h.mult; omega
  have hm' : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (20:ℚ)*k*k ≤ m := by exact_mod_cast h.sq
  have ht : (k:ℚ) / m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hm)
  have hd' : (d:ℚ) ≤ k := by exact_mod_cast hd
  have hu : (d:ℚ) * (k/m : ℚ) ≤ 1/20 := by
    rw [← mul_div_assoc, div_le_iff₀ hm']
    nlinarith only [hm2, mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (k:ℚ))]
  have hh := one_add_mul_le_pow (a := -(k/m:ℚ)) (by linarith only [ht]) d
  have h1 : (19/20:ℚ) ≤ (1 + -(k/m:ℚ))^d := by linarith only [hu,hh]
  rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2*m:ℚ)^d)).trans
  rw [← mul_pow, ← mul_pow]
  exact le_of_eq (by congr 1; field_simp; ring)

theorem low_choose (hm : 0 < m) (ha : a ≤ k) :
    (↑(m-k:ℕ):ℚ)^a / a.factorial ≤ (m-1).choose a := by
  apply le_trans _ (Nat.pow_le_choose (α := ℚ) a (m-1))
  gcongr
  omega

theorem product_lower (hk : 0 < k) (h : Wide k (2*m)) (hab : a+b = k-2) :
    (19/20:ℚ) * base k (2*m) * (Nat.choose (k-2) a : ℚ) ≤
      (2:ℚ)^(k-2) * ((m-1).choose a : ℚ) * ((m-1).choose b : ℚ) := by
  have hm : 0 < m := by have := h.mult;omega
  have hv := volume hk h (Nat.sub_le k 2)
  have hu := Nat.choose_le_pow_div (α := ℚ) (k-2) (2*m)
  have hf : (Nat.choose (k-2) a:ℚ) = ((k-2).factorial:ℚ) / (a.factorial * (b.factorial:ℚ)) := by
    rw [← hab]
    exact Nat.cast_add_choose ℚ
  have h1 := low_choose (k := k) (a := a) hm (by omega)
  have h2 := low_choose (k := k) (a := b) hm (by omega)
  unfold base
  calc
    _ ≤ (19/20:ℚ)*((↑(2*m:ℕ):ℚ)^(k-2) / ↑(k-2).factorial) * (Nat.choose (k-2) a:ℚ) := by gcongr
    _ = ((19/20:ℚ)*(↑(2*m:ℕ):ℚ)^(k-2))/(a.factorial*(b.factorial:ℚ)) := by
      rw [hf]
      field_simp
    _ ≤ ((2:ℚ)^(k-2)*(↑(m-k:ℕ):ℚ)^(k-2))/(a.factorial*(b.factorial:ℚ)) := by gcongr
    _ = (2:ℚ)^(k-2)*((↑(m-k:ℕ):ℚ)^a/a.factorial)*((↑(m-k:ℕ):ℚ)^b/b.factorial) := by
      rw [← hab,pow_add,pow_add]
      ring
    _ ≤ _ := by gcongr

def layer (k s : ℕ) := if s < k then (k-2).choose (k-1-s) else 0

theorem layer_sum (hk : 2 ≤ k) :
    ∑ S : Finset (Fin k), layer k S.card = Nat.centralBinom (k-1) := by
  have hu : (univ : Finset (Finset (Fin k))) = (univ : Finset (Fin k)).powerset := by ext; simp
  rw [hu, sum_powerset_apply_card (layer k), card_univ, Fintype.card_fin, sum_range_succ]
  rw [show layer k k = 0 by simp [layer],smul_zero,add_zero]
  rw [Nat.centralBinom_eq_two_mul_choose, show 2*(k-1) = k+(k-2) by omega,Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => k.choose i * (k-2).choose l),
    show (k-1).succ = k by omega]
  exact sum_congr rfl fun i hi => by rw [smul_eq_mul,layer,if_pos (mem_range.mp hi)]

theorem layer_bound (hk : 3 ≤ k) (h : Wide k (2*m)) (S : Finset (Fin k)) :
    (19/20:ℚ) * base k (2*m) * layer k S.card ≤
      (2:ℚ)^(k-2) * (half m S).card := by
  have hm : 0 < m := by have := h.mult; omega
  by_cases hu : S.card < k
  swap
  · rw [layer,if_neg hu,Nat.cast_zero,mul_zero]
    positivity
  rw [layer,if_pos hu]
  by_cases hs : 0 < S.card
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega : k-2 < k-1-S.card),Nat.cast_zero,mul_zero]
    positivity
  rw [half_card hs hu hm,Nat.cast_mul,mul_comm ((m-1).choose (S.card-1):ℚ),← mul_assoc]
  have h0 := product_lower (show 0 < k by omega) h (show k-1-S.card+(S.card-1)=k-2 by omega)
  rw [show k-1-S.card=k-S.card-1 by omega] at *
  exact h0

theorem total_incidence (hk : 3 ≤ k) (h : Wide k (2*m)) :
    (9/10:ℚ) * base k (2*m) * (Nat.centralBinom (k-1):ℚ) ≤
      (2:ℚ)^(k-2) * (∑ S : Finset (Fin k), (survivors m S).card:ℚ) := by
  rw [← layer_sum (show 2 ≤ k by omega), Nat.cast_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro S _
  have hu := layer_bound hk h S
  have hx : (99:ℚ) * (half m S).card ≤ 100 * (survivors m S).card := by
    exact_mod_cast survivor_ratio (show 0 < k by omega) h S
  have hz : (0:ℚ) ≤ 2^(k-2) * (half m S).card := by positivity
  linarith only [hu, hz, mul_le_mul_of_nonneg_left hx (by positivity : (0:ℚ) ≤ 2^(k-2))]

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k m n : ℕ}

theorem four_linear (hk : 5 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem central_gain (hk : 3 ≤ k) :
    (2:ℚ)^(k-2) * (2 + gain k / 4) ≤ 9/10 * (Nat.centralBinom (k-1):ℚ) := by
  by_cases hu : k ≤ 4
  · interval_cases k <;> norm_num [gain,Nat.centralBinom,Nat.choose]
  have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : 4 ≤ gain k := by
    rw [gain, le_div_iff₀ hk']
    exact_mod_cast four_linear (show 5 ≤ k by omega)
  have hc : (2:ℚ)^(k-2) * gain k ≤ (Nat.centralBinom (k-1):ℚ) := by
    rw [gain,← mul_div_assoc,div_le_iff₀ hk']
    have hv : 2^(k-2) * 2^k ≤ Nat.centralBinom (k-1) * k := by
      rw [← pow_add,show k-2+k=2*(k-1) by omega,pow_mul, mul_comm _ k]
      apply le_trans (Nat.four_pow_lt_mul_centralBinom (k-1) (by omega)).le
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact_mod_cast hv
  calc
    _ ≤ (2:ℚ)^(k-2) * (9/10 * gain k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hl]
    _ ≤ _ := by rw [mul_left_comm]; gcongr

theorem mid_gain (hk : 3 ≤ k) (h : Wide k (2*m)) :
    (2 + gain k / 4) * base k (2*m) ≤ (∑ S : Finset (Fin k), (survivors m S).card:ℚ) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℚ)^(k-2))
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (central_gain hk) base_nn).trans
  rw [mul_right_comm]
  exact total_incidence hk h

/-- An explicit uniform difference for ordered, positive, dissociated tuples. -/
theorem labelled_gap (hk : 3 ≤ k) (h : Wide k (2*m))
    (hn : Odd n) (hne : |(n:ℤ)-(2*m:ℕ)| = 1) :
    ((good k (2*m)).card:ℚ) + 1/40 * gain k * base k (2*m) ≤ (good k n).card := by
  have hn' : 0 < n := by obtain ⟨t,ht⟩ := hn; omega
  have h1 := (abs_le.mp (partial_bound (by omega) h hn' hne)).2
  have h2 := mid_gain hk h
  have h3 : (∑ S : Finset (Fin k), (survivors m S).card:ℚ) + 2 * (good k (2*m)).card ≤
      2 * ((almost k (2*m)).card:ℚ) := by
    exact_mod_cast survivors_bound (show 0 < k by omega) m
  rw [odd_good _ hn]
  linarith only [h1,h2,h3]

theorem labelled_lt (hk : 3 ≤ k) (h : Wide k (2*m))
    (hn : Odd n) (hne : |(n:ℤ)-(2*m:ℕ)| = 1) :
    (good k (2*m)).card < (good k n).card := by
  have ht := labelled_gap hk h hn hne
  have hp : (0:ℚ) < gain k := by
    have := show 0 < k by omega
    unfold gain
    positivity
  have hb : (0:ℚ) < base k (2*m) := by
    have := h.mult
    unfold base
    exact_mod_cast (Nat.choose_pos (show k-2 ≤ 2*m by omega))
  have hs : ((good k (2*m)).card:ℚ) < (good k n).card :=
    (lt_add_of_pos_right _ (show (0:ℚ) < 1/40 * gain k * base k (2*m) by positivity)).trans_le ht
  exact_mod_cast hs

end
end StrictBags

namespace StrictBags
open Finset
noncomputable section
open scoped Classical
variable {k n N : ℕ}

def uniqueSums (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

def parts (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun s => s.sum id = n ∧ uniqueSums s
def packs (k n : ℕ) := (parts n).filter (fun s => s.card = k)
def count (k n : ℕ) := (packs k n).card

def entry (x : Vec k) (i : Fin k) := (x i).toNat
def listed (x : Vec k) := univ.image (entry x)

theorem entry_inj {x : Vec k} (h : x ∈ good k n) : Function.Injective (entry x) := by
  obtain ⟨hc,hd⟩ := mem_filter.mp h
  have hp := (mem_comps.mp hc).1
  intro i l he
  have hv : x i = x l := by
    have := hp i
    have := hp l
    unfold entry at he
    omega
  have := hd {i} {l} (by simpa)
  simpa using this

theorem image_sum (x : Vec k) (hp : ∀ i, 0 < x i) (hi : Function.Injective (entry x))
    (S : Finset (Fin k)) : (((S.image (entry x)).sum id : ℕ):ℤ) = S.sum x := by
  rw [sum_image hi.injOn,Nat.cast_sum]
  exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hp i).le

theorem list_good {x : Vec k} (h : x ∈ good k n) : listed x ∈ packs k n := by
  have hi := entry_inj h
  obtain ⟨hc,hd⟩ := mem_filter.mp h
  obtain ⟨hp,hs⟩ := mem_comps.mp hc
  rw [packs,parts,mem_filter,mem_filter,mem_powerset]
  refine ⟨⟨?_,?_,?_⟩,by simp [listed,card_image_of_injective _ hi]⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    have hu := (single_le_sum (f := x) (fun i _ => (hp i).le) (mem_univ i)).trans hs.le
    have := hp i
    rw [mem_Icc,entry]
    omega
  · apply Nat.cast_injective (R := ℤ)
    exact (image_sum x hp hi univ).trans hs
  intro A ha B hb he
  obtain ⟨S,_,rfl⟩ := subset_image_iff.mp (mem_powerset.mp ha)
  obtain ⟨T,_,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hb)
  exact congrArg (Finset.image (entry x)) (hd S T (by
    rw [← image_sum x hp hi S,← image_sum x hp hi T,he]))

theorem good_list {x : Vec k} (hp : ∀ i, 0 < x i) (hi : Function.Injective (entry x))
    (hl : listed x ∈ parts n) : x ∈ good k n := by
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hl
  apply mem_filter.mpr
  refine ⟨mem_comps.mpr ⟨hp,?_⟩,?_⟩
  · rw [← image_sum x hp hi univ]
    exact congrArg Nat.cast hs
  intro S T he
  apply image_injective hi
  apply hd _ (mem_powerset.mpr (image_mono _ (subset_univ _))) _
    (mem_powerset.mpr (image_mono _ (subset_univ _)))
  apply Nat.cast_injective (R := ℤ)
  rw [image_sum x hp hi S,image_sum x hp hi T,he]

def reads {s : Finset ℕ} (e : Fin k ≃ ↥s) : Vec k := fun i => (e i).val

theorem list_reads {s : Finset ℕ} (e : Fin k ≃ ↥s) : listed (reads e) = s := by
  ext l
  simp only [listed,mem_image,mem_univ,true_and,reads,entry,Int.toNat_natCast]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro hl
  obtain ⟨i,hi⟩ := e.surjective ⟨l,hl⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem read_good {s : Finset ℕ} (hs : s ∈ parts n) (e : Fin k ≃ ↥s) :
    reads e ∈ good k n := by
  apply good_list
  · intro i
    have hi := (mem_powerset.mp (mem_filter.mp hs).1) (e i).property
    have := (mem_Icc.mp hi).1
    unfold reads
    omega
  · intro i l he
    simp [reads,entry] at he
    exact he
  rwa [list_reads]

theorem read_onto {s : Finset ℕ} {x : Vec k} (h : x ∈ good k n) (hl : listed x = s) :
    ∃ e : Fin k ≃ ↥s, reads e = x := by
  let f : Fin k → ↥s := fun i => ⟨entry x i, hl ▸ mem_image_of_mem _ (mem_univ _)⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ he => entry_inj h (congrArg Subtype.val he)
    intro l
    have hh : l.val ∈ listed x := hl.symm ▸ l.property
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  ext i
  exact Int.toNat_of_nonneg ((mem_comps.mp (mem_filter.mp h).1).1 i).le

theorem fibre_size {s : Finset ℕ} (hs : s ∈ packs k n) :
    ((good k n).filter (fun x => listed x = s)).card = k.factorial := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hs
  let e : Fin k ≃ ↥s := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hk])
  have he : (univ : Finset (Fin k ≃ ↥s)).card = k.factorial := by
    rw [card_univ,Fintype.card_equiv e,Fintype.card_fin]
  rw [← he]
  symm
  apply card_bij (fun b _ => reads b)
  · exact fun b _ => mem_filter.mpr ⟨read_good hs b,list_reads b⟩
  · intro b _ c _ h
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have hi := congrFun h i
    simpa [reads] using hi
  intro x hx
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  obtain ⟨b,hb⟩ := read_onto hx hl
  exact ⟨b,mem_univ _,hb⟩

theorem good_card (k n : ℕ) : (good k n).card = k.factorial * count k n := by
  rw [card_eq_sum_card_fiberwise (s := good k n) (t := packs k n) (f := listed)
      (fun _ hx => list_good hx)]
  exact (sum_congr rfl (fun s hs => fibre_size hs)).trans
    (by rw [sum_const, smul_eq_mul, mul_comm]; rfl)

/-- A positive, even total in the indicated range gives strictly fewer
dissociated sets than either odd neighbor, uniformly in the size k. -/
theorem neighbors (hk : 3 ≤ k) (h : Wide k N) (he : Even N) :
    count k N < count k (N-1) ∧ count k N < count k (N+1) := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  subst N
  have hm' := h.mult
  have h0 : 0 < m := by omega
  have hu (n : ℕ) (hn : Odd n) (hd : |(n:ℤ)-(2*m:ℕ)| = 1) :
      count k (2*m) < count k n := by
    have ht := labelled_lt hk h hn hd
    rw [good_card,good_card] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  exact ⟨hu _ ⟨m-1, by omega⟩ (by rw [abs_eq (by decide : (0:ℤ) ≤ 1)]; omega),
    hu _ ⟨m,rfl⟩ (by rw [abs_eq (by decide : (0:ℤ) ≤ 1)]; omega)⟩

end
end StrictBags

theorem OMA.solution : OMA.R_oeis_a275972_R2.H1 := by
  unfold OMA.R_oeis_a275972_R2.H1
  intro D k n hk he hn
  have hd (w : ℕ) : D k w = StrictBags.count k w := by
    apply congrArg Finset.card
    ext s
    simp only [StrictBags.packs,StrictBags.parts,Finset.mem_filter]
    rfl
  rw [hd,hd,hd]
  exact StrictBags.neighbors hk hn he
