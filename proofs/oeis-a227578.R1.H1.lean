import OMAReductions.R_oeis_a227578_R1
import Mathlib

/-!
For a weakly increasing point $p$, set $S=\sum_i X_i$ and take a matrix
with entries $X_i^{-j}u_i(p_j)$, where $u_i(0)=1$ and
$u_i(r+1)=S X_i^{-1}(1+S X_i^{-1})^r$. The constant Laurent coefficient
of its determinant times the Vandermonde determinant is $k!$ times
the path count. The jump sums telescope within each column.

Every monomial of this product has total degree zero, so integrating
the torus characters with the first angle fixed at zero selects
exactly its constant term. At a rectangular point, the factors
$u_i(n)$ can be taken out row by row to give the integrand in H1.
-/

open scoped BigOperators Pointwise
open Finset MeasureTheory Set
open OMA.S_oeis_a227578

namespace A227578

noncomputable section

/-- The Laurent variables and their inverses. -/
private abbrev L (k : ℕ) := AddMonoidAlgebra ℂ (Fin k → ℤ)

private def e {k : ℕ} (i : Fin k) : Fin k → ℤ := Pi.single i 1

private def X {k : ℕ} (i : Fin k) : L k := AddMonoidAlgebra.single (e i) 1

private def Y {k : ℕ} (i : Fin k) : L k := AddMonoidAlgebra.single (-e i) 1

private def S (k : ℕ) : L k := ∑ i, X i

private lemma XY {k : ℕ} (i : Fin k) : X i * Y i = 1 := by
  simp [X, Y, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

private lemma XYpow {k : ℕ} (i : Fin k) (j : ℕ) :
    X i * Y i ^ (j + 1) = Y i ^ j := by
  rw [pow_succ', ← mul_assoc, XY, one_mul]

private def ct {k : ℕ} : L k →+ ℂ :=
  (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private def V {k : ℕ} : L k := (Matrix.vandermonde X).det

private lemma S_ne (d : ℕ) : S (d + 1) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : L (d + 1) => f.coeff (e 0)) h
  simp only [S, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  rw [Finset.sum_eq_single 0] at hc
  · simp [X] at hc
  · intro j _ hj
    have hne : e j ≠ e 0 := by
      intro he
      have := congrFun he 0
      simp [e, Pi.single_eq_of_ne (Ne.symm hj)] at this
    simp [X, hne]
  · simp

private def t {k : ℕ} (i : Fin k) : L k := 1 + S k * Y i

private def u {k : ℕ} (i : Fin k) : ℕ → L k
  | 0 => 1
  | n + 1 => S k * Y i * t i ^ n

private def b {k : ℕ} (i : Fin k) : ℕ → L k
  | 0 => 0
  | n + 1 => t i ^ n

private lemma sum_u {k : ℕ} (i : Fin k) (m : ℕ) :
    ∑ r ∈ range m, u i r = b i m := by
  induction m with
  | zero => simp [b]
  | succ m ih =>
    rw [sum_range_succ, ih]
    cases m with
    | zero => simp [b, u]
    | succ m => simp only [b, u, t, pow_succ']; ring

private lemma sum_u_Ico {k : ℕ} (i : Fin k) {l m : ℕ} (h : l ≤ m) :
    ∑ r ∈ Ico l m, u i r = b i m - b i l := by
  rw [Finset.sum_Ico_eq_sub _ h, sum_u, sum_u]

private def M {k : ℕ} (p : Fin k → ℕ) : Matrix (Fin k) (Fin k) (L k) :=
  Matrix.of fun i j => Y i ^ j.val * u i (p j)

private def lower {d : ℕ} (p : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  if h : j.val = 0 then 0 else p ⟨j.val - 1, by omega⟩

private lemma lower_le {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p) (j) :
    lower p j ≤ p j := by
  unfold lower
  split
  · exact Nat.zero_le _
  · exact hp (by change j.val - 1 ≤ j.val; omega)

private lemma admissible {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p)
    {j : Fin (d + 1)} {r : ℕ} (hr : r < p j) :
    Monotone (Function.update p j r) ↔ lower p j ≤ r := by
  constructor
  · intro h
    unfold lower
    split
    · exact Nat.zero_le _
    · rename_i hj
      let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
      have haj : a < j := by change j.val - 1 < j.val; omega
      simpa [Function.update_of_ne haj.ne] using h haj.le
  · intro h a c hac
    by_cases hac' : a = c
    · subst c
      rfl
    by_cases hjc : c = j
    · subst c
      have haj : a < j := lt_of_le_of_ne hac hac'
      have hj : j.val ≠ 0 := by have := haj; change a.val < j.val at this; omega
      rw [Function.update_self, Function.update_of_ne haj.ne]
      rw [lower, dif_neg hj] at h
      exact (hp (show a.val ≤ j.val - 1 from by
        change a.val < j.val at haj
        omega)).trans h
    · rw [Function.update_of_ne hjc]
      by_cases haj : a = j
      · subst a
        rw [Function.update_self]
        exact hr.le.trans (hp hac)
      · rw [Function.update_of_ne haj]
        exact hp hac

private lemma M_update {k : ℕ} (p : Fin k → ℕ) (j : Fin k) (r : ℕ) :
    M (Function.update p j r) =
      (M p).updateCol j (fun i => Y i ^ j.val * u i r) := by
  ext i a
  by_cases h : a = j
  · subst a
    simp [M]
  · simp [M, Function.update_of_ne h, Matrix.updateCol_ne h]

private lemma det_update_sum {k : ℕ} {α : Type*} (F : Matrix (Fin k) (Fin k) (L k))
    (j : Fin k) (s : Finset α) (c : α → Fin k → L k) :
    (F.updateCol j (∑ r ∈ s, c r)).det = ∑ r ∈ s, (F.updateCol j (c r)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero (A := F.updateCol j 0) j (by simp)
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Matrix.det_updateCol_add, ih]

/-- Summing the determinants with each column multiplied entrywise by $X_i$
multiplies the original determinant by $S$. -/
private lemma det_shift {k : ℕ} (F : Matrix (Fin k) (Fin k) (L k)) :
    ∑ j, (F.updateCol j (fun i => X i * F i j)).det = S k * F.det := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ j,
        (↑(↑(Equiv.Perm.sign σ) : ℤ) : L k) * (X (σ j) * ∏ i, F (σ i) i) := by
      simp only [Matrix.det_apply']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← Finset.prod_erase_mul univ (fun i => F.updateCol j
          (fun i => X i * F i j) (σ i) i) (Finset.mem_univ j),
        ← Finset.prod_erase_mul univ (fun i => F (σ i) i) (Finset.mem_univ j)]
      have he : ∏ i ∈ univ.erase j, F.updateCol j (fun i => X i * F i j) (σ i) i =
          ∏ i ∈ univ.erase j, F (σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]
      rw [he, Matrix.updateCol_self]
      ring
    _ = _ := by
      rw [S, Matrix.det_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_sum, ← Finset.sum_mul, Equiv.sum_comp σ X]
      ring

private def boundary {d : ℕ} (p : Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (L (d + 1)) :=
  (M p).updateCol 0 X

private lemma det_step_col {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p)
    (j : Fin (d + 1)) :
    ((M p).updateCol j (fun i => X i * M p i j)).det =
      S (d + 1) * (∑ r ∈ Ico (lower p j) (p j), (M (Function.update p j r)).det) +
      (if j = 0 ∧ p j = 0 then (boundary p).det else 0) := by
  classical
  let c : Fin (d + 1) → L (d + 1) :=
    ∑ r ∈ Ico (lower p j) (p j), fun i => Y i ^ j.val * u i r
  have hc (i : Fin (d + 1)) :
      c i = Y i ^ j.val * (b i (p j) - b i (lower p j)) := by
    simp only [c, Finset.sum_apply, ← Finset.mul_sum, sum_u_Ico i (lower_le hp j)]
  simp_rw [M_update, ← det_update_sum]
  change _ = _ * ((M p).updateCol j c).det + _
  have split_col :
      (fun i => X i * M p i j) =
        S (d + 1) • c + fun i =>
          S (d + 1) * Y i ^ j.val * b i (lower p j) +
            if p j = 0 then X i * Y i ^ j.val else 0 := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, M, Matrix.of_apply]
    cases h : p j with
    | zero => simp [u, b]; ring
    | succ m =>
      simp only [u, b, Nat.succ_ne_zero, if_false, add_zero]
      have hxy := XY i
      linear_combination Y i ^ j.val * S (d + 1) * t i ^ m * hxy
  rw [split_col, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  congr 1
  by_cases hj : j = 0
  · subst j
    by_cases hz : p 0 = 0
    · simp [lower, b, hz, boundary]
    · simp [lower, b, hz, Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (d + 1))]
  · have hjv : j.val ≠ 0 := by
      intro hh
      exact hj (Fin.ext hh)
    let a : Fin (d + 1) := ⟨j.val - 1, by omega⟩
    have haj : a < j := by change j.val - 1 < j.val; omega
    have hja : j.val = a.val + 1 := by change j.val = j.val - 1 + 1; omega
    rw [if_neg (fun h => hj h.1)]
    have hl : lower p j = p a := dif_neg hjv
    by_cases hz : p a = 0 ∧ p j ≠ 0
    · have hcol : (fun i => S (d + 1) * Y i ^ j.val * b i (lower p j) +
              if p j = 0 then X i * Y i ^ j.val else 0) = 0 := by
        funext i
        simp [hl, hz.1, hz.2, b]
      rw [hcol]
      exact Matrix.det_eq_zero_of_column_eq_zero j (by simp)
    · have hcol : (fun i => S (d + 1) * Y i ^ j.val * b i (lower p j) +
              if p j = 0 then X i * Y i ^ j.val else 0) = fun i => M p i a := by
        funext i
        rw [hl, hja]
        cases ha : p a with
        | zero =>
          have h : p j = 0 := by by_contra hn; exact hz ⟨ha, hn⟩
          simp [M, u, b, ha, h, XYpow]
        | succ m =>
          have ha' : 0 < p a := by omega
          have h := (ha'.trans_le (hp haj.le)).ne'
          simp [M, u, b, ha, h, pow_succ]
          ring
      rw [hcol, Matrix.det_updateCol_eq_zero haj.ne]

private def Supported {k : ℕ} (P : (Fin k → ℤ) → Prop) (f : L k) : Prop :=
  ∀ a ∈ f.coeff.support, P a

private lemma supported_single {k : ℕ} {P : (Fin k → ℤ) → Prop} {a : Fin k → ℤ}
    (h : P a) (c : ℂ) : Supported P (AddMonoidAlgebra.single a c) := by
  intro b hb
  obtain rfl : b = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
  exact h

private lemma supported_one {k : ℕ} {P : (Fin k → ℤ) → Prop} (h : P 0) :
    Supported P (1 : L k) :=
  supported_single h 1

private lemma Supported.add {k : ℕ} {P : (Fin k → ℤ) → Prop} {f g : L k}
    (hf : Supported P f) (hg : Supported P g) : Supported P (f + g) := by
  classical
  intro a ha
  have hm := Finsupp.support_add (show a ∈ (f.coeff + g.coeff).support from ha)
  exact (Finset.mem_union.mp hm).elim (hf a) (hg a)

private lemma supported_sum {k : ℕ} {P : (Fin k → ℤ) → Prop} {α : Type*}
    (s : Finset α) (f : α → L k) (h : ∀ i ∈ s, Supported P (f i)) :
    Supported P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Supported]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma Supported.mul {k : ℕ} {P Q R : (Fin k → ℤ) → Prop} {f g : L k}
    (hf : Supported P f) (hg : Supported Q g) (h : ∀ a b, P a → Q b → R (a + b)) :
    Supported R (f * g) := by
  classical
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset f g hc)
  exact h a b (hf a ha) (hg b hb)

private lemma supported_prod {k : ℕ} {P : (Fin k → ℤ) → Prop} {α : Type*}
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (s : Finset α)
    (f : α → L k) (h : ∀ i ∈ s, Supported P (f i)) :
    Supported P (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_one h0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj)) ha

private lemma supported_pow {k : ℕ} {P : (Fin k → ℤ) → Prop}
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) {f : L k}
    (h : Supported P f) (n : ℕ) : Supported P (f ^ n) := by
  induction n with
  | zero => simpa using supported_one h0
  | succ n ih => rw [pow_succ]; exact ih.mul h ha

private def NonnegAt {k : ℕ} (i : Fin k) (f : L k) :=
  Supported (fun a => 0 ≤ a i) f

private lemma NonnegAt.mul {k : ℕ} {i : Fin k} {f g : L k}
    (hf : NonnegAt i f) (hg : NonnegAt i g) : NonnegAt i (f * g) :=
  Supported.mul hf hg (fun _ _ => add_nonneg)

private lemma NonnegAt.pow {k : ℕ} {i : Fin k} {f : L k}
    (hf : NonnegAt i f) (n : ℕ) : NonnegAt i (f ^ n) :=
  supported_pow (P := fun a => 0 ≤ a i) (le_refl 0) (fun _ _ => add_nonneg) hf n

private lemma nonneg_one {k : ℕ} (i : Fin k) : NonnegAt i 1 :=
  supported_one (le_refl 0)

private lemma nonneg_X {k : ℕ} (i j : Fin k) : NonnegAt i (X j) :=
  supported_single (by by_cases h : j = i <;> simp [e, h]) 1

private lemma nonneg_Y {k : ℕ} {i j : Fin k} (h : j ≠ i) : NonnegAt i (Y j) :=
  supported_single (by simp [e, h]) 1

private lemma nonneg_S {k : ℕ} (i : Fin k) : NonnegAt i (S k) :=
  supported_sum _ _ (fun j _ => nonneg_X i j)

private lemma nonneg_t {k : ℕ} {i j : Fin k} (h : j ≠ i) : NonnegAt i (t j) :=
  Supported.add (nonneg_one i) ((nonneg_S i).mul (nonneg_Y h))

private lemma nonneg_M {k : ℕ} (p : Fin k → ℕ) {i j : Fin k} (h : j ≠ i)
    (a : Fin k) : NonnegAt i (M p j a) := by
  unfold M
  refine ((nonneg_Y h).pow _).mul ?_
  cases p a with
  | zero => exact nonneg_one i
  | succ n => exact ((nonneg_S i).mul (nonneg_Y h)).mul ((nonneg_t h).pow n)

private lemma nonneg_cast {k : ℕ} (i : Fin k) (c : ℤ) : NonnegAt i (c : L k) := by
  rw [AddMonoidAlgebra.intCast_def]
  exact supported_single (P := fun a => 0 ≤ a i) (le_refl 0) _

private lemma nonneg_V {k : ℕ} (i : Fin k) : NonnegAt i (V : L k) := by
  unfold V
  rw [Matrix.det_apply']
  refine supported_sum _ _ fun σ _ => (nonneg_cast i _).mul ?_
  exact supported_prod (P := fun a => 0 ≤ a i) (le_refl 0) (fun _ _ => add_nonneg) _ _
    (fun j _ => (nonneg_X i (σ j)).pow j.val)

private lemma ct_mul_X {k : ℕ} {i : Fin k} {f : L k} (hf : NonnegAt i f) :
    ct (X i * f) = 0 := by
  have h : Supported (fun a => 1 ≤ a i) (X i * f) :=
    Supported.mul (supported_single (P := fun a => a i = 1) (by simp [e]) 1) hf
      (by intro a b ha hb; change 1 ≤ a i + b i; omega)
  apply Finsupp.notMem_support_iff.mp
  intro h0
  have := h 0 h0
  simp at this

/-- The extra determinant coming from a zero first coordinate has no constant
term after extracting a factor of $S$ from a positive coordinate. -/
private lemma boundary_factor {d : ℕ} {p : Fin (d + 1) → ℕ} {a : Fin (d + 1)}
    (ha : a ≠ 0) (m : ℕ) (hm : p a = m + 1) :
    ∃ B : L (d + 1), (boundary p).det = S (d + 1) * B ∧ ct (V * B) = 0 := by
  classical
  let c : Fin (d + 1) → L (d + 1) := fun i => Y i ^ a.val * (Y i * t i ^ m)
  let W := (boundary p).updateCol a c
  refine ⟨W.det, ?_, ?_⟩
  · rw [← Matrix.det_updateCol_smul]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hj : j = a
    · subst j
      simp [c, boundary, M, ha, hm, u, Matrix.updateCol_ne, mul_left_comm, mul_assoc]
    · simp [Matrix.updateCol_ne hj]
  · rw [Matrix.det_apply', Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro σ _
    have hW : ∏ j, W (σ j) j = (∏ j ∈ univ.erase 0, W (σ j) j) * X (σ 0) := by
      rw [← Finset.prod_erase_mul univ (fun j => W (σ j) j) (Finset.mem_univ 0)]
      simp [W, boundary, Matrix.updateCol_ne (Ne.symm ha)]
    rw [hW, show ∀ v s f x : L (d + 1), v * (s * (f * x)) = x * (v * (s * f)) by
      intros; ac_rfl]
    apply ct_mul_X
    refine (nonneg_V (σ 0)).mul ((nonneg_cast (σ 0) _).mul ?_)
    refine supported_prod (P := fun a => 0 ≤ a (σ 0)) (le_refl 0)
      (fun _ _ => add_nonneg) _ _ fun j hj => ?_
    have hj0 := (Finset.mem_erase.mp hj).1
    have hσ := σ.injective.ne hj0
    by_cases hja : j = a
    · subst j
      simp only [W, Matrix.updateCol_self, c]
      exact ((nonneg_Y hσ).pow _).mul ((nonneg_Y hσ).mul ((nonneg_t hσ).pow m))
    · rw [show W (σ j) j = M p (σ j) j by
        simp [W, boundary, Matrix.updateCol_ne hja, Matrix.updateCol_ne hj0]]
      exact nonneg_M p hσ j

private lemma count_step {d : ℕ} {p : Fin (d + 1) → ℕ} (hp : Monotone p)
    (hp0 : ¬ ∀ i, p i = 0) :
    ct (V * (M p).det) =
      ∑ j, ∑ r ∈ Ico (lower p j) (p j), ct (V * (M (Function.update p j r)).det) := by
  classical
  let C := ∑ j, ∑ r ∈ Ico (lower p j) (p j), (M (Function.update p j r)).det
  have h := det_shift (M p)
  simp_rw [det_step_col hp] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hsum : ∑ j : Fin (d + 1), (if j = 0 ∧ p j = 0 then (boundary p).det else 0) =
      if p 0 = 0 then (boundary p).det else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hsum] at h
  change S (d + 1) * C + _ = S (d + 1) * (M p).det at h
  have hC : ct (V * C) =
      ∑ j, ∑ r ∈ Ico (lower p j) (p j), ct (V * (M (Function.update p j r)).det) := by
    simp [C, Finset.mul_sum, map_sum]
  rw [← hC]
  by_cases h0 : p 0 = 0
  · obtain ⟨a, ha⟩ := not_forall.mp hp0
    have ha0 : a ≠ 0 := by rintro rfl; exact ha h0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha
    obtain ⟨B, hB, hct⟩ := boundary_factor ha0 m hm
    rw [if_pos h0, hB, ← mul_add] at h
    rw [← mul_left_cancel₀ (S_ne d) h, mul_add, map_add, hct, add_zero]
  · rw [if_neg h0, add_zero] at h
    rw [mul_left_cancel₀ (S_ne d) h]

private def exponent {k : ℕ} (σ : Equiv.Perm (Fin k)) : Fin k → ℤ :=
  fun i => (σ i).val

private lemma sum_e {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∑ i, (σ i).val • e i = exponent σ := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [e, exponent]
  · intro i _ hi
    simp [e, hi]
  · simp

private lemma prod_X_pow {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∏ i, X i ^ (σ i).val = (AddMonoidAlgebra.single (exponent σ) 1 : L k) := by
  simp only [X, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, sum_e]

private lemma prod_Y_pow {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∏ i, Y i ^ (σ i).val = (AddMonoidAlgebra.single (-exponent σ) 1 : L k) := by
  simp only [Y, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, smul_neg, Finset.sum_neg_distrib, sum_e]

private lemma ct_pair {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    ct (((↑(↑(Equiv.Perm.sign σ) : ℤ) : L k) * ∏ i, X i ^ (σ i).val) *
      ((↑(↑(Equiv.Perm.sign τ) : ℤ) : L k) * ∏ i, Y i ^ (τ i).val)) =
      if σ = τ then 1 else 0 := by
  classical
  rw [prod_X_pow, prod_Y_pow]
  by_cases h : σ = τ
  · subst τ
    rw [mul_mul_mul_comm, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    simp [ct, AddMonoidAlgebra.one_def]
  · have hh : exponent σ + -exponent τ ≠ 0 := by
      intro he
      apply h
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hi := congrFun he i
      change ((σ i).val : ℤ) + -((τ i).val : ℤ) = 0 at hi
      omega
    rw [mul_mul_mul_comm, AddMonoidAlgebra.single_mul_single, mul_one, if_neg h,
      ← Int.cast_mul, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]
    simp [ct, hh]

private lemma count_zero (k : ℕ) :
    ct (V * (M (fun _ : Fin k => 0)).det) = (k.factorial : ℂ) := by
  classical
  have hm : M (fun _ : Fin k => 0) = Matrix.vandermonde Y := by
    apply Matrix.ext
    simp [M, u]
  rw [V, hm, ← Matrix.det_transpose (Matrix.vandermonde X),
    ← Matrix.det_transpose (Matrix.vandermonde Y), Matrix.det_apply', Matrix.det_apply']
  simp_rw [Matrix.transpose_apply, Matrix.vandermonde_apply, Finset.sum_mul, Finset.mul_sum,
    map_sum, ct_pair]
  simp [Fintype.card_perm]

private lemma sum_update_lt {k : ℕ} (p : Fin k → ℕ) {j : Fin k} {r : ℕ} (hr : r < p j) :
    (∑ i, Function.update p j r i) < ∑ i, p i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _),
    ← Finset.sum_erase_add univ p (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

private lemma count_paths {d : ℕ} (f : ℕ) (p : Fin (d + 1) → ℕ) (hp : Monotone p)
    (hf : ∑ i, p i ≤ f) :
    ct (V * (M p).det) = ((d + 1).factorial : ℂ) * (pathsAux (d + 1) f p : ℂ) := by
  classical
  induction f generalizing p with
  | zero =>
    have hp0 (i : Fin (d + 1)) : p i = 0 := by
      have hi : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => Nat.zero_le (p j))
        (Finset.mem_univ i)
      omega
    have h : p = fun _ => 0 := funext hp0
    rw [h, count_zero]
    simp [pathsAux]
  | succ f ih =>
    by_cases hp0 : ∀ i, p i = 0
    · have h : p = fun _ => 0 := funext hp0
      rw [h, count_zero]
      simp [pathsAux]
    · rw [count_step hp hp0, pathsAux, if_neg hp0]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      have hsub : Finset.Ico (lower p j) (p j) ⊆ range (p j) := by
        intro r hr
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_Ico.mp hr
        have hmono := (admissible hp hr'.2).mpr hr'.1
        rw [ih _ hmono (by have := sum_update_lt p hr'.2; omega)]
        rw [if_pos (show ∀ a b : Fin (d + 1), a ≤ b →
          Function.update p j r a ≤ Function.update p j r b from hmono)]
      · intro r hr hnot
        have hnot' : ¬ Monotone (Function.update p j r) := by
          intro h
          exact hnot (Finset.mem_Ico.mpr
            ⟨(admissible hp (Finset.mem_range.mp hr)).mp h, Finset.mem_range.mp hr⟩)
        simp [show ¬ (∀ a b : Fin (d + 1), a ≤ b →
          Function.update p j r a ≤ Function.update p j r b) from hnot']

private lemma count_rectangle (d n : ℕ) :
    ct (V * (M (fun _ : Fin (d + 1) => n)).det) = ((d + 1).factorial : ℂ) * (A n (d + 1) : ℂ) :=
  count_paths _ _ (fun _ _ _ => le_rfl) (by simp)

private def degree {k : ℕ} (a : Fin k → ℤ) : ℤ := ∑ i, a i

private def Homogeneous {k : ℕ} (m : ℤ) (f : L k) :=
  Supported (fun a => degree a = m) f

private lemma degree_add {k : ℕ} (a b : Fin k → ℤ) :
    degree (a + b) = degree a + degree b := Finset.sum_add_distrib

private lemma degree_zero (k : ℕ) : degree (0 : Fin k → ℤ) = 0 := by simp [degree]

private lemma degree_e {k : ℕ} (i : Fin k) : degree (e i) = 1 := by
  classical
  unfold degree
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hj
    simp [e, hj.symm]
  · simp

private lemma Homogeneous.mul {k : ℕ} {a b : ℤ} {f g : L k}
    (hf : Homogeneous a f) (hg : Homogeneous b g) : Homogeneous (a + b) (f * g) :=
  Supported.mul hf hg (by intro x y hx hy; exact (degree_add x y).trans (congrArg₂ (· + ·) hx hy))

private lemma homogeneous_prod {k : ℕ} {α : Type*} (s : Finset α)
    (w : α → ℤ) (f : α → L k) (h : ∀ i ∈ s, Homogeneous (w i) (f i)) :
    Homogeneous (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact supported_one (degree_zero k)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma Homogeneous.pow {k : ℕ} {a : ℤ} {f : L k}
    (hf : Homogeneous a f) (n : ℕ) : Homogeneous ((n : ℤ) * a) (f ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact supported_one (degree_zero k)
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hf

private lemma homogeneous_X {k : ℕ} (i : Fin k) : Homogeneous 1 (X i) :=
  supported_single (degree_e i) 1

private lemma homogeneous_Y {k : ℕ} (i : Fin k) : Homogeneous (-1) (Y i) :=
  supported_single (by
    change (∑ j, -(e i j)) = -1
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (degree_e i)) 1

private lemma homogeneous_S (k : ℕ) : Homogeneous 1 (S k) :=
  supported_sum _ _ (fun i _ => homogeneous_X i)

private lemma homogeneous_SY {k : ℕ} (i : Fin k) : Homogeneous 0 (S k * Y i) := by
  simpa only [add_neg_cancel] using (homogeneous_S k).mul (homogeneous_Y i)

private lemma homogeneous_u {k : ℕ} (i : Fin k) (n : ℕ) : Homogeneous 0 (u i n) := by
  cases n with
  | zero => exact supported_one (degree_zero k)
  | succ n =>
    have ht : Homogeneous 0 (t i) :=
      Supported.add (supported_one (degree_zero k)) (homogeneous_SY i)
    simpa only [mul_zero, add_zero, u] using (homogeneous_SY i).mul (ht.pow n)

private lemma homogeneous_det {k : ℕ} (F : Matrix (Fin k) (Fin k) (L k)) (w : Fin k → ℤ)
    (h : ∀ i j, Homogeneous (w j) (F i j)) : Homogeneous (∑ j, w j) F.det := by
  rw [Matrix.det_apply']
  refine supported_sum _ _ fun σ _ => ?_
  have hsign : Homogeneous 0 (↑(↑(Equiv.Perm.sign σ) : ℤ) : L k) := by
    rw [AddMonoidAlgebra.intCast_def]
    exact supported_single (degree_zero k) _
  change Homogeneous (∑ j, w j) _
  simpa only [zero_add] using hsign.mul (homogeneous_prod univ w _ (fun j _ => h (σ j) j))

private lemma homogeneous_VM {k : ℕ} (p : Fin k → ℕ) :
    Homogeneous 0 (V * (M p).det) := by
  have hv : Homogeneous (∑ j : Fin k, (j.val : ℤ)) V :=
    homogeneous_det _ _ (fun i j => by simpa [Matrix.vandermonde_apply] using (homogeneous_X i).pow j.val)
  have hm : Homogeneous (∑ j : Fin k, -(j.val : ℤ)) (M p).det :=
    homogeneous_det _ _ (fun i j => by simpa [M] using ((homogeneous_Y i).pow j.val).mul (homogeneous_u i (p j)))
  simpa only [Finset.sum_neg_distrib, add_neg_cancel] using hv.mul hm

private def angle {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases 0 x

private def z {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ :=
  Complex.exp (Complex.I * angle x i)

private def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

private lemma compact_box (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private def wave (m : ℤ) (y : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * Complex.I * (y : ℂ))

private def character {d : ℕ} (x : Fin d → ℝ) : Multiplicative (Fin (d + 1) → ℤ) →* ℂ where
  toFun a := ∏ i, wave (a.toAdd i) (angle x i)
  map_one' := by simp [wave]
  map_mul' a b := by
    simp [wave, Int.cast_add, add_mul, Complex.exp_add, Finset.prod_mul_distrib]

private def ev {d : ℕ} (x : Fin d → ℝ) : L (d + 1) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (character x)

private lemma ev_single {d : ℕ} (x : Fin d → ℝ) (a : Fin (d + 1) → ℤ) (c : ℂ) :
    ev x (AddMonoidAlgebra.single a c) = c * ∏ i, wave (a i) (angle x i) := by
  rw [ev, AddMonoidAlgebra.lift_single]
  rfl

private lemma ev_X {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : ev x (X i) = z x i := by
  rw [X, ev_single, one_mul, Finset.prod_eq_single i]
  · simp [e, wave, z]
  · intro j _ hj
    simp [e, hj.symm, wave]
  · simp

private lemma z_ne {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : z x i ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ev_Y {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) : ev x (Y i) = (z x i)⁻¹ := by
  have h := congrArg (ev x) (XY i)
  simp only [map_mul, map_one, ev_X] at h
  exact eq_inv_of_mul_eq_one_right h

private lemma ev_decompose {d : ℕ} (f : L (d + 1)) (x : Fin d → ℝ) :
    ev x f = ∑ a ∈ f.coeff.support, f.coeff a * ∏ i, wave (a i) (angle x i) := by
  have he := congrArg (ev x) (AddMonoidAlgebra.sum_coeff_single f)
  simpa only [Finsupp.sum, map_sum, ev_single] using he.symm

private lemma continuous_wave (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

private lemma continuous_angle {d : ℕ} (i : Fin (d + 1)) :
    Continuous (fun x : Fin d → ℝ => angle x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

private lemma continuous_ev {d : ℕ} (f : L (d + 1)) : Continuous (fun x => ev x f) := by
  simp_rw [ev_decompose f]
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_wave (a i)).comp (continuous_angle i))

private lemma wave_integral (m : ℤ) :
    (∫ y in Set.Icc (-Real.pi) Real.pi, wave m y) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst m
    simp [wave, intervalIntegral.integral_const, two_mul]
  · simp only [wave]
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero), if_neg hm]
    have he : Complex.exp ((m : ℂ) * Complex.I * Real.pi) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      calc
        _ = Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I) +
                  (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
          push_cast
          congr 1
          ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [he, sub_self, zero_div]

private lemma wave_prod_integral {d : ℕ} {a : Fin (d + 1) → ℤ} (ha : degree a = 0) :
    (∫ x in box d, ∏ i, wave (a i) (angle x i)) =
      if a = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  simp only [Fin.prod_univ_succ, angle, Fin.cases_zero, Fin.cases_succ, wave, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]
  change (∫ x in box d, ∏ i : Fin d, wave (a i.succ) (x i)) = _
  rw [box, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp_rw [wave_integral]
  by_cases h : a = 0
  · simp [h]
  · have hi : ∃ i : Fin d, a i.succ ≠ 0 := by
      by_contra! h0
      apply h
      have hfirst : a 0 = 0 := by
        simpa [degree, Fin.sum_univ_succ, h0] using ha
      funext i
      exact Fin.cases hfirst h0 i
    obtain ⟨i, hi⟩ := hi
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Restricting one angle to zero keeps the constant coefficient of a
degree-zero Laurent polynomial. -/
private lemma integral_ev {d : ℕ} {f : L (d + 1)} (hf : Homogeneous 0 f) :
    (∫ x in box d, ev x f) = (2 * Real.pi : ℂ)^d * ct f := by
  classical
  simp_rw [ev_decompose f]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm (a) (ha : a ∈ f.coeff.support) :
        (∫ x in box d, ∏ i, wave (a i) (angle x i)) =
          if a = 0 then (2 * Real.pi : ℂ)^d else 0 :=
      wave_prod_integral (hf a ha)
    calc
      _ = ∑ a ∈ f.coeff.support, if a = 0 then f.coeff a * (2 * Real.pi : ℂ)^d else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hterm a ha]
        split <;> simp
      _ = _ := by
        rw [Finset.sum_eq_single 0]
        · simp [ct, mul_comm]
        · intro a _ ha; simp [ha]
        · intro h
          have h0 := Finsupp.notMem_support_iff.mp h
          simp [h0]
  · intro a _
    exact (continuous_const.mul (continuous_finsetProd _ (fun i _ =>
      (continuous_wave (a i)).comp (continuous_angle i)))).continuousOn.integrableOn_compact (compact_box d)

private def weight {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖

private def sumz {d : ℕ} (x : Fin d → ℝ) : ℂ := ∑ i, z x i

private def phase {d : ℕ} (x : Fin d → ℝ) : ℂ := ∏ i, z x i

private def B {d : ℕ} (x : Fin d → ℝ) : ℂ := (sumz x / (d + 1 : ℂ)) ^ (d + 1) / phase x

private def Q {d : ℕ} (x : Fin d → ℝ) : ℂ :=
  (∏ i, (sumz x + z x i) / (d + 2 : ℂ)) / phase x

private def scale (d m : ℕ) : ℝ :=
  ((d + 1 : ℝ) * (d + 2 : ℝ)^m)^(d + 1)

private lemma norm_vandermonde {k : ℕ} (v : Fin k → ℂ) :
    ‖(Matrix.vandermonde v).det‖ ^ 2 = ∏ i, ∏ j ∈ univ.erase i, ‖v i - v j‖ := by
  classical
  have hu (i : Fin k) : univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
  have hd (i : Fin k) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (Finset.mem_Iio.mp hj).not_gt (Finset.mem_Ioi.mp hj')
  have hlo (i : Fin k) : Finset.Iio i = univ.filter (· < i) := by ext; simp
  have hhi (i : Fin k) : Finset.Ioi i = univ.filter (i < ·) := by ext; simp
  have hswap : (∏ i, ∏ j ∈ Finset.Iio i, ‖v i - v j‖) =
      ∏ i, ∏ j ∈ Finset.Ioi i, ‖v j - v i‖ := by
    simp only [hlo, hhi, Finset.prod_filter]
    exact Finset.prod_comm
  simp only [Matrix.det_vandermonde, norm_prod, hu, Finset.prod_union (hd _),
    Finset.prod_mul_distrib, hswap, pow_two]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

private lemma vandermonde_circle {d : ℕ} (x : Fin d → ℝ) :
    (Matrix.vandermonde (z x)).det *
      (Matrix.vandermonde (fun i => (z x i)⁻¹)).det = (weight x : ℂ) := by
  have hn (i : Fin (d + 1)) : ‖z x i‖ = 1 := by
    unfold z
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hs (i : Fin (d + 1)) : (z x i)⁻¹ = (starRingEnd ℂ) (z x i) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn i]
    simp
  have hv : Matrix.vandermonde (fun i => (z x i)⁻¹) =
      (starRingEnd ℂ).mapMatrix (Matrix.vandermonde (z x)) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.vandermonde_apply, hs]
  rw [hv, ← RingHom.map_det, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_vandermonde, weight]

private lemma ev_V {d : ℕ} (x : Fin d → ℝ) :
    ev x (V : L (d + 1)) = (Matrix.vandermonde (z x)).det := by
  rw [V, AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [Matrix.vandermonde_apply, ev_X]

private lemma ev_M {d : ℕ} (x : Fin d → ℝ) (n : ℕ) :
    ev x (M (fun _ : Fin (d + 1) => n)).det =
      (∏ i, ev x (u i n)) * (Matrix.vandermonde (fun i => (z x i)⁻¹)).det := by
  rw [AlgHom.map_det, ← Matrix.det_mul_column]
  congr 1
  apply Matrix.ext
  intro i j
  simp [M, Matrix.vandermonde_apply, ev_Y, mul_comm]

private lemma ev_u {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) (m : ℕ) :
    ev x (u i (m + 1)) =
      ((d + 1 : ℂ) * (d + 2 : ℂ)^m) *
        (sumz x / (d + 1 : ℂ) / z x i *
          (((sumz x + z x i) / (d + 2 : ℂ)) / z x i)^m) := by
  have h1 : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have h2 : (d + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
  have heS : ev x (S (d + 1)) = sumz x := by simp [S, sumz, ev_X]
  have ht : ev x (t i) = (sumz x + z x i) / z x i := by
    simp only [t, map_add, map_one, map_mul, heS, ev_Y]
    rw [add_div, div_self (z_ne x i), div_eq_mul_inv, add_comm]
  rw [u, map_mul, map_mul, map_pow, ht, heS, ev_Y]
  have split (a c : ℂ) (hc : c ≠ 0) : c * (a / c / z x i) = a / z x i := by
    field_simp [hc, z_ne x i]
  rw [← div_eq_mul_inv, ← split (sumz x) _ h1, ← split (sumz x + z x i) _ h2, mul_pow]
  ring

private lemma ev_rectangle {d : ℕ} (x : Fin d → ℝ) (m : ℕ) :
    ev x (V * (M (fun _ : Fin (d + 1) => m + 1)).det) =
      (weight x : ℂ) * (B x * Q x ^ m) * (scale d m : ℂ) := by
  have hu : (∏ i, ev x (u i (m + 1))) = (scale d m : ℂ) * (B x * Q x ^ m) := by
    simp only [ev_u, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow, Finset.prod_div_distrib, B, Q, phase, scale,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat, mul_pow]
  rw [map_mul, ev_V, ev_M, hu]
  rw [show ∀ a b c e : ℂ, a * ((b * c) * e) = (a * e) * c * b by intros; ring,
    vandermonde_circle]

private lemma box_eq (d : ℕ) : box d = {x | ∀ i, |x i| ≤ Real.pi} := by
  ext x
  change (∀ i ∈ (Set.univ : Set (Fin d)), x i ∈ Set.Icc (-Real.pi) Real.pi) ↔ _
  simp only [Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]

private lemma unnormalized (d m : ℕ) :
    (2 * Real.pi)^d * ((d + 1).factorial : ℝ) * (A (m + 1) (d + 1) : ℝ) =
      scale d m * ∫ x in box d, weight x * (B x * Q x ^ m).re := by
  let f : L (d + 1) := V * (M (fun _ : Fin (d + 1) => m + 1)).det
  have hf : IntegrableOn (fun x => ev x f) (box d) :=
    (continuous_ev f).continuousOn.integrableOn_compact (compact_box d)
  have h := integral_ev (homogeneous_VM (fun _ : Fin (d + 1) => m + 1))
  rw [count_rectangle d (m + 1)] at h
  have hre := congrArg Complex.re h
  change (∫ x in box d, ev x f).re = _ at hre
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc] at hre
  have hpoint (x : Fin d → ℝ) : (ev x f).re =
      scale d m * (weight x * (B x * Q x ^ m).re) := by
    rw [show ev x f = _ from ev_rectangle x m]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    ring
  calc
    _ = (∫ x in box d, ev x f).re := hre.symm
    _ = ∫ x in box d, (ev x f).re := by
      simpa only [RCLike.re_eq_complex_re] using (integral_re hf).symm
    _ = _ := by simp_rw [hpoint, integral_const_mul]

private theorem h1 : OMA.R_oeis_a227578_R1.H1 := by
  classical
  unfold OMA.R_oeis_a227578_R1.H1
  dsimp only
  intro d n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (A (m + 1) (d + 1) : ℝ) / (d + 2 : ℝ)^((d + 1) * (m + 1)) =
    ((d + 1 : ℝ) / (d + 2 : ℝ))^(d + 1) /
      (((d + 1).factorial : ℝ) * (2 * Real.pi)^d) *
      ∫ x : Fin d → ℝ, {x | ∀ i, |x i| ≤ Real.pi}.indicator
        (fun y => weight y * (B y * Q y ^ m).re) x
  rw [← box_eq, integral_indicator (compact_box d).measurableSet]
  have h := unnormalized d m
  have hk : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hh : (0 : ℝ) < (2 * Real.pi)^d := by positivity
  have hq : (0 : ℝ) < (d + 2 : ℝ) := by positivity
  have hA : (A (m + 1) (d + 1) : ℝ) =
      (scale d m * ∫ x in box d, weight x * (B x * Q x ^ m).re) /
        ((2 * Real.pi)^d * ((d + 1).factorial : ℝ)) :=
    (eq_div_iff (mul_ne_zero hh.ne' hk.ne')).mpr (by rwa [mul_comm])
  have hs : scale d m = (d + 1 : ℝ)^(d + 1) * (d + 2 : ℝ)^((d + 1)*m) := by
    unfold scale
    rw [mul_pow (d + 1 : ℝ), ← pow_mul, Nat.mul_comm m]
  rw [hA, hs, Nat.mul_succ, pow_add, div_pow]
  field_simp [hh.ne', hk.ne', hq.ne']
  ring

end

end A227578

theorem OMA.solution : OMA.R_oeis_a227578_R1.H1 :=
  A227578.h1
