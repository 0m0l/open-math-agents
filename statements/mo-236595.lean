import Mathlib

/-!
# On the weakly sequential completeness of the dual of the James space J

Source: https://mathoverflow.net/questions/236595
Credit: @Andyi955

Let `1 ≤ p ≤ ∞`. In a real Banach space `X`:
* A sequence `(x_n)_n` is weakly `p`-summable if for every continuous linear functional
  `f ∈ X*`, the scalar sequence `(f(x_n))_n` lies in `ℓ_p` (for `p = 2`, `∑ |f(x_n)|^2 < ∞`).
* A sequence `(x_n)_n` is weakly `p`-convergent to `a ∈ X` if `(x_n - a)_n` is weakly
  `p`-summable in `X`.
* A sequence `(x_n)_n` is weakly `p`-Cauchy if for every pair of strictly increasing sequences
  `(k_n)_n` and `(j_n)_n` of indices, `(x_{k_n} - x_{j_n})_n` is weakly `p`-summable in `X`.
* `X` is weakly sequentially complete of order `p` if every weakly `p`-Cauchy sequence in `X`
  is weakly `p`-convergent.

The classical real James space `J` consists of all real sequences `(a_n)_n` converging to `0`
with finite 2-variation norm
`‖a‖_J = sup { (∑_{j=0}^{m-1} (a(p_j) - a(p_{j+1}))^2)^(1/2) : p_0 < p_1 < ... < p_m }`.

MathOverflow #236595 asks whether the continuous dual `J*` of the James space `J` is weakly
sequentially complete of order 2.
-/

namespace OMA.S_mo_236595

/-- The set of finite 2-variations of a real sequence `a : ℕ → ℝ` over strictly increasing
finite index tuples `p : Fin (m + 1) → ℕ`. -/
def jamesVarSet (a : ℕ → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → ℕ), StrictMono p ∧
      r = Real.sqrt (∑ j : Fin m, (a (p j.castSucc) - a (p j.succ)) ^ 2) }

/-- The classical real James space `J` as an `ℝ`-submodule of `ℕ → ℝ`: real sequences
tending to `0` with bounded 2-variation. -/
noncomputable def jamesSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier := { a : ℕ → ℝ | Filter.Tendsto a Filter.atTop (nhds 0) ∧ BddAbove (jamesVarSet a) }
  zero_mem' := by
    refine ⟨tendsto_const_nhds, ⟨0, ?_⟩⟩
    rintro r ⟨m, p, _, rfl⟩
    simp
  add_mem' {a b} ha hb := by
    refine ⟨?_, ⟨sSup (jamesVarSet a) + sSup (jamesVarSet b), ?_⟩⟩
    · change Filter.Tendsto (fun n => a n + b n) Filter.atTop (nhds 0)
      simpa using ha.1.add hb.1
    · rintro r ⟨m, p, hp, rfl⟩
      set u : Fin m → ℝ := fun j => a (p j.castSucc) - a (p j.succ)
      set v : Fin m → ℝ := fun j => b (p j.castSucc) - b (p j.succ)
      set A : ℝ := Real.sqrt (∑ j : Fin m, u j ^ 2)
      set B : ℝ := Real.sqrt (∑ j : Fin m, v j ^ 2)
      have hA_le : A ≤ sSup (jamesVarSet a) := le_csSup ha.2 ⟨m, p, hp, rfl⟩
      have hB_le : B ≤ sSup (jamesVarSet b) := le_csSup hb.2 ⟨m, p, hp, rfl⟩
      have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
      have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
      have hu_nonneg : 0 ≤ ∑ j : Fin m, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv_nonneg : 0 ≤ ∑ j : Fin m, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs : ∑ j : Fin m, u j * v j ≤ A * B := by
        have hsq : (∑ j : Fin m, u j * v j) ^ 2 ≤ (A * B) ^ 2 := by
          calc (∑ j : Fin m, u j * v j) ^ 2
              ≤ (∑ j : Fin m, u j ^ 2) * (∑ j : Fin m, v j ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
            _ = A ^ 2 * B ^ 2 := by rw [Real.sq_sqrt hu_nonneg, Real.sq_sqrt hv_nonneg]
            _ = (A * B) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (mul_nonneg hA_nonneg hB_nonneg)
      have hsum_le :
          ∑ j : Fin m, ((a + b) (p j.castSucc) - (a + b) (p j.succ)) ^ 2 ≤ (A + B) ^ 2 := by
        have heq :
            ∑ j : Fin m, ((a + b) (p j.castSucc) - (a + b) (p j.succ)) ^ 2 =
              (∑ j : Fin m, u j ^ 2) + 2 * (∑ j : Fin m, u j * v j) + (∑ j : Fin m, v j ^ 2) := by
          have hterm : ∀ j : Fin m,
              ((a + b) (p j.castSucc) - (a + b) (p j.succ)) ^ 2 =
                u j ^ 2 + 2 * (u j * v j) + v j ^ 2 := fun j => by
            simp only [Pi.add_apply, u, v]
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [heq, ← Real.sq_sqrt hu_nonneg, ← Real.sq_sqrt hv_nonneg]
        nlinarith
      have hsqrt :
          Real.sqrt (∑ j : Fin m, ((a + b) (p j.castSucc) - (a + b) (p j.succ)) ^ 2) ≤ A + B :=
        (Real.sqrt_le_left (add_nonneg hA_nonneg hB_nonneg)).2 hsum_le
      linarith
  smul_mem' c a ha := by
    refine ⟨?_, ?_⟩
    · change Filter.Tendsto (fun n => c * a n) Filter.atTop (nhds 0)
      simpa using ha.1.const_mul c
    · rcases ha.2 with ⟨M, hM⟩
      refine ⟨|c| * max M 0, ?_⟩
      rintro r ⟨m, p, hp, rfl⟩
      have hfactor :
          Real.sqrt (∑ j : Fin m, ((c • a) (p j.castSucc) - (c • a) (p j.succ)) ^ 2) =
            |c| * Real.sqrt (∑ j : Fin m, (a (p j.castSucc) - a (p j.succ)) ^ 2) := by
        have hsum :
            ∑ j : Fin m, ((c • a) (p j.castSucc) - (c • a) (p j.succ)) ^ 2 =
              c ^ 2 * ∑ j : Fin m, (a (p j.castSucc) - a (p j.succ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
      rw [hfactor]
      have hrM : Real.sqrt (∑ j : Fin m, (a (p j.castSucc) - a (p j.succ)) ^ 2) ≤ max M 0 :=
        le_trans (hM ⟨m, p, hp, rfl⟩) (le_max_left M 0)
      exact mul_le_mul_of_nonneg_left hrM (abs_nonneg c)

/-- The classical real James space `J`, wrapped as a structure so its topology is exclusively
the norm topology induced by the 2-variation norm. -/
structure JamesSpace where
  val : jamesSubmodule

noncomputable instance : Zero JamesSpace := ⟨⟨0⟩⟩
noncomputable instance : Add JamesSpace := ⟨fun x y => ⟨x.val + y.val⟩⟩
noncomputable instance : Neg JamesSpace := ⟨fun x => ⟨-x.val⟩⟩
noncomputable instance : Sub JamesSpace := ⟨fun x y => ⟨x.val - y.val⟩⟩
noncomputable instance : SMul ℕ JamesSpace := ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance : SMul ℤ JamesSpace := ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance : SMul ℝ JamesSpace := ⟨fun c x => ⟨c • x.val⟩⟩

noncomputable instance : AddCommGroup JamesSpace :=
  Function.Injective.addCommGroup JamesSpace.val
    (fun a b h => by cases a; cases b; cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable instance : Module ℝ JamesSpace :=
  Function.Injective.module ℝ
    { toFun := JamesSpace.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b h => by cases a; cases b; cases h; rfl)
    (fun _ _ => rfl)

noncomputable instance : Norm JamesSpace where
  norm x := sSup (jamesVarSet x.val.1)

noncomputable instance : NormedAddCommGroup JamesSpace :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun x =>
        le_csSup x.val.2.2 ⟨0, fun _ => 0, fun i j hij => by omega, by simp⟩
      norm_eq_zero_iff := fun x => by
        have h0_mem : ∀ a : ℕ → ℝ, (0 : ℝ) ∈ jamesVarSet a := fun a =>
          ⟨0, fun _ => 0, fun i j hij => by omega, by simp⟩
        constructor
        · intro hx
          cases x with
          | mk v =>
            congr 1
            apply Subtype.ext
            funext k
            have hev : ∀ n : ℕ, k + 1 ≤ n → v.1 n = v.1 k := by
              intro n hn
              let p : Fin 2 → ℕ := ![k, n]
              have hp : StrictMono p := by
                intro i j hij
                fin_cases i <;> fin_cases j
                · exact absurd hij (lt_irrefl _)
                · simpa [p] using Nat.lt_of_succ_le hn
                · exact absurd hij (by decide)
                · exact absurd hij (lt_irrefl _)
              have hmem : Real.sqrt (∑ j : Fin 1, (v.1 (p j.castSucc) - v.1 (p j.succ)) ^ 2) ∈
                  jamesVarSet v.1 := ⟨1, p, hp, rfl⟩
              have hle : Real.sqrt (∑ j : Fin 1, (v.1 (p j.castSucc) - v.1 (p j.succ)) ^ 2) ≤ 0 := by
                rw [← hx]
                exact le_csSup v.2.2 hmem
              have habs : |v.1 k - v.1 n| ≤ 0 := by
                simpa [p, Real.sqrt_sq_eq_abs] using hle
              have hsub : v.1 k - v.1 n = 0 := abs_nonpos_iff.mp habs
              linarith
            have ht1 : Filter.Tendsto v.1 Filter.atTop (nhds (v.1 k)) :=
              tendsto_atTop_of_eventually_const (i₀ := k + 1) hev
            exact tendsto_nhds_unique ht1 v.2.1
        · intro hx
          subst hx
          apply le_antisymm
          · refine csSup_le ⟨0, h0_mem _⟩ ?_
            rintro r ⟨m, p, _, rfl⟩
            have h0 : (0 : JamesSpace).val.1 = 0 := rfl
            rw [h0]
            simp
          · exact le_csSup (0 : JamesSpace).val.2.2 (h0_mem _)
      norm_smul := fun c x => by
        have h0_mem : ∀ a : ℕ → ℝ, (0 : ℝ) ∈ jamesVarSet a := fun a =>
          ⟨0, fun _ => 0, fun i j hij => by omega, by simp⟩
        have hfactor : ∀ (m : ℕ) (p : Fin (m + 1) → ℕ),
            Real.sqrt (∑ j : Fin m, ((c • x.val.1) (p j.castSucc) - (c • x.val.1) (p j.succ)) ^ 2) =
              |c| * Real.sqrt (∑ j : Fin m, (x.val.1 (p j.castSucc) - x.val.1 (p j.succ)) ^ 2) := by
          intro m p
          have hsum :
              ∑ j : Fin m, ((c • x.val.1) (p j.castSucc) - (c • x.val.1) (p j.succ)) ^ 2 =
                c ^ 2 * ∑ j : Fin m, (x.val.1 (p j.castSucc) - x.val.1 (p j.succ)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
        change sSup (jamesVarSet (c • x.val.1)) = |c| * sSup (jamesVarSet x.val.1)
        apply le_antisymm
        · refine csSup_le ⟨0, h0_mem _⟩ ?_
          rintro r ⟨m, p, hp, rfl⟩
          rw [hfactor m p]
          exact mul_le_mul_of_nonneg_left (le_csSup x.val.2.2 ⟨m, p, hp, rfl⟩) (abs_nonneg c)
        · by_cases hc : c = 0
          · subst hc
            simp only [abs_zero, zero_mul]
            exact le_csSup ((0 : ℝ) • x).val.2.2 (h0_mem _)
          · have hcpos : 0 < |c| := abs_pos.mpr hc
            rw [← le_div_iff₀' hcpos]
            refine csSup_le ⟨0, h0_mem _⟩ ?_
            rintro r ⟨m, p, hp, rfl⟩
            rw [le_div_iff₀' hcpos, ← hfactor m p]
            exact le_csSup (c • x).val.2.2 ⟨m, p, hp, rfl⟩
      norm_triangle := fun x y => by
        have h0_mem : ∀ a : ℕ → ℝ, (0 : ℝ) ∈ jamesVarSet a := fun a =>
          ⟨0, fun _ => 0, fun i j hij => by omega, by simp⟩
        change sSup (jamesVarSet (x.val.1 + y.val.1)) ≤
          sSup (jamesVarSet x.val.1) + sSup (jamesVarSet y.val.1)
        refine csSup_le ⟨0, h0_mem _⟩ ?_
        rintro r ⟨m, p, hp, rfl⟩
        set u : Fin m → ℝ := fun j => x.val.1 (p j.castSucc) - x.val.1 (p j.succ)
        set v : Fin m → ℝ := fun j => y.val.1 (p j.castSucc) - y.val.1 (p j.succ)
        set A : ℝ := Real.sqrt (∑ j : Fin m, u j ^ 2)
        set B : ℝ := Real.sqrt (∑ j : Fin m, v j ^ 2)
        have hA_le : A ≤ sSup (jamesVarSet x.val.1) := le_csSup x.val.2.2 ⟨m, p, hp, rfl⟩
        have hB_le : B ≤ sSup (jamesVarSet y.val.1) := le_csSup y.val.2.2 ⟨m, p, hp, rfl⟩
        have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
        have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
        have hu_nonneg : 0 ≤ ∑ j : Fin m, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hv_nonneg : 0 ≤ ∑ j : Fin m, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hcs : ∑ j : Fin m, u j * v j ≤ A * B := by
          have hsq : (∑ j : Fin m, u j * v j) ^ 2 ≤ (A * B) ^ 2 := by
            calc (∑ j : Fin m, u j * v j) ^ 2
                ≤ (∑ j : Fin m, u j ^ 2) * (∑ j : Fin m, v j ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
              _ = A ^ 2 * B ^ 2 := by rw [Real.sq_sqrt hu_nonneg, Real.sq_sqrt hv_nonneg]
              _ = (A * B) ^ 2 := by ring
          exact le_of_sq_le_sq hsq (mul_nonneg hA_nonneg hB_nonneg)
        have hsum_le :
            ∑ j : Fin m, ((x.val.1 + y.val.1) (p j.castSucc) - (x.val.1 + y.val.1) (p j.succ)) ^ 2 ≤
              (A + B) ^ 2 := by
          have heq :
              ∑ j : Fin m, ((x.val.1 + y.val.1) (p j.castSucc) - (x.val.1 + y.val.1) (p j.succ)) ^ 2 =
                (∑ j : Fin m, u j ^ 2) + 2 * (∑ j : Fin m, u j * v j) + (∑ j : Fin m, v j ^ 2) := by
            have hterm : ∀ j : Fin m,
                ((x.val.1 + y.val.1) (p j.castSucc) - (x.val.1 + y.val.1) (p j.succ)) ^ 2 =
                  u j ^ 2 + 2 * (u j * v j) + v j ^ 2 := fun j => by
              simp only [Pi.add_apply, u, v]
              ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [heq, ← Real.sq_sqrt hu_nonneg, ← Real.sq_sqrt hv_nonneg]
          nlinarith
        have hsqrt :
            Real.sqrt
                (∑ j : Fin m, ((x.val.1 + y.val.1) (p j.castSucc) - (x.val.1 + y.val.1) (p j.succ)) ^ 2) ≤
              A + B :=
          (Real.sqrt_le_left (add_nonneg hA_nonneg hB_nonneg)).2 hsum_le
        linarith }

noncomputable instance : NormedSpace ℝ JamesSpace where
  norm_smul_le c x := by
    have h0_mem : ∀ a : ℕ → ℝ, (0 : ℝ) ∈ jamesVarSet a := fun a =>
      ⟨0, fun _ => 0, fun i j hij => by omega, by simp⟩
    change sSup (jamesVarSet (c • x.val.1)) ≤ |c| * sSup (jamesVarSet x.val.1)
    refine csSup_le ⟨0, h0_mem _⟩ ?_
    rintro r ⟨m, p, hp, rfl⟩
    have hsum :
        ∑ j : Fin m, ((c • x.val.1) (p j.castSucc) - (c • x.val.1) (p j.succ)) ^ 2 =
          c ^ 2 * ∑ j : Fin m, (x.val.1 (p j.castSucc) - x.val.1 (p j.succ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_csSup x.val.2.2 ⟨m, p, hp, rfl⟩) (abs_nonneg c)

/-- A sequence `x : ℕ → X` in a real normed space `X` is weakly 2-summable if
`∑ n, |f (x n)|^2 < ∞` for every continuous linear functional `f : StrongDual ℝ X`. -/
def IsWeaklyTwoSummable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ℕ → X) : Prop :=
  ∀ f : StrongDual ℝ X, Summable (fun n => |f (x n)| ^ (2 : ℕ))

/-- A sequence `x : ℕ → X` is weakly 2-convergent to `a : X` if `(x n - a)_n` is
weakly 2-summable in `X`. -/
def IsWeaklyTwoConvergentTo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ℕ → X) (a : X) : Prop :=
  IsWeaklyTwoSummable (fun n => x n - a)

/-- A sequence `x : ℕ → X` is weakly 2-Cauchy if for every pair of strictly increasing
sequences `k, j : ℕ → ℕ`, `(x (k n) - x (j n))_n` is weakly 2-summable in `X`. -/
def IsWeaklyTwoCauchy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ℕ → X) : Prop :=
  ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
    IsWeaklyTwoSummable (fun n => x (k n) - x (j n))

/-- A real Banach space `X` is weakly sequentially complete of order 2 if every weakly 2-Cauchy
sequence in `X` is weakly 2-convergent to some element of `X`. -/
def IsWeaklyTwoSequentiallyComplete (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop :=
  ∀ x : ℕ → X, IsWeaklyTwoCauchy x → ∃ a : X, IsWeaklyTwoConvergentTo x a

/-- **MathOverflow #236595**: Is the dual `J*` of the classical James space `J` weakly
sequentially complete of order 2? -/
theorem main : IsWeaklyTwoSequentiallyComplete (StrongDual ℝ JamesSpace) := by
  sorry

end OMA.S_mo_236595
