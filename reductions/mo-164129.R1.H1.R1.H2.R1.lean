import OMAReductions.R_mo_164129_R1_H1_R1

-- Reduction mo-164129.R1.H1.R1.H2.R1 of step mo-164129.R1.H1.R1.H2
-- Credit: @MatthewTomas
-- Grand Unified Low-Half Arbitrary-Order Reduction for Pierce Orbits below a^(1/3):
--   1. Universal Arbitrary-Order-r Low-Half Divided-Difference Theorem (for ALL r >= 3):
--      For any r + 1 consecutive positive Pierce steps x_0 > x_1 > ... > x_r > 0 with
--      x_0^r <= a and drops h_j = x_j - x_(j+1) <= H (H >= 1):
--        x_r^(r+1) <= 2 * (r * H)^(r*(r+1)/2) * a.
--      Proof uses the exact Lagrange partial-fraction identity for 1/x, the exact
--      cancellation of h_j against |x_j - x_(j+1)| in the divided-difference error sum,
--      and 2^(r-1) < r! for all r >= 3 (giving zero gap at every crossover a^(1/r)).
--      This unconditionally pushes polynomial drop exclusion from a^(1/3) all the way down
--      to a^(1/R) for arbitrarily large R >= 4 (forcing h_k >= Omega(a^(2/(r^2*(r+1))))).
--   2. Universal Exact Constant-Drop Factorial-GCD Collapse Theorem (for ALL S >= 1):
--      For any S + 1 consecutive positive Pierce steps x_0, ..., x_S with equal drop h >= 1:
--        prod_{j=0}^S x_j  |  gcd(x_0, h)^S * S! * (a + h),
--      and hence x_S^(S+1) < gcd(x_0, h)^S * S! * (a + h).
--      Proof via Nat.factorization and Nat.choose_mul_factorial_mul_factorial.
--      Unconditionally collapses constant-drop plateaus across the ENTIRE range (L^2, a^(1/3)].
--   3. Arbitrary-(K, W) Window Tiny-Drop Collapse:
--      Upgrades the fixed (K = 1, W = 2) tiny-drop window to arbitrary (K, W).
-- Reduces mo-164129.R1.H1.R1.H2 into 2 strictly weaker hypotheses:
--   H1: changing-drop steps (h_(k+1) != h_k) satisfying ALL arbitrary-order-r divided-difference bounds
--   H2: constant-drop plateaus (h_(k+1) = h_k) satisfying the exact factorial-GCD collapse bound

namespace OMA.R_mo_164129_R1_H1_R1_H2_R1

/-- Changing-drop steps below a^(1/3) satisfying ALL arbitrary-order-r divided-difference bounds:
    there exist R >= 4, H >= 1, K >= 1, W >= 1 such that steps with L^2 < x <= a^(1/3),
    W consecutive tiny drops with factor K*L, H < h_k, h_(k+1) != h_k, and
    x^(r+1) < 2^(r+2) * (r * h_k)^(r*(r+1)/2) * a on every band 3 <= r < R occur O((log a)^2) times. -/
def H1 : Prop :=
  ∃ R : ℕ, 4 ≤ R ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x ∧ x ^ 3 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          H < h ∧ h_next ≠ h ∧
          (∀ r < R, 3 ≤ r →
            a < x ^ (r + 1) → x ^ r ≤ a →
            x ^ (r + 1) < 2 ^ (r + 2) * (r * h) ^ (r * (r + 1) / 2) * a))).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Constant-drop plateaus below a^(1/3) satisfying the exact factorial-GCD collapse bound:
    there exist S >= 1, H >= 1, K >= 1, W >= 1 such that steps with L^2 < x <= a^(1/3),
    W consecutive tiny drops with factor K*L, H < h_k, h_(k+1) = h_k, and
    x^(S+1) < 2^(S+1) * S! * gcd(x, h_k)^S * (a + h_k) occur O((log a)^2) times. -/
def H2 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x ∧ x ^ 3 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          H < h ∧ h_next = h ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd x h) ^ S * (a + h))).card ≤
      C * (Nat.log 2 a) ^ 2

open Finset

/-! ### Part 1: Basic Pierce Iteration Lemmas -/

lemma iter_antitone (a b : ℕ) :
    ∀ i j : ℕ, i ≤ j →
      ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
      ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · have hstep : ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) ≤
          ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
        rw [Function.iterate_succ_apply']
        set x := (fun y => if y = 0 then 0 else a % y)^[j] b
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          exact le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero hx))
      exact le_trans hstep (ih (by omega))

lemma iter_succ_of_pos (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) =
      a % ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  rw [Function.iterate_succ_apply']
  have hne : (fun y => if y = 0 then 0 else a % y)^[k] b ≠ 0 := by omega
  exact if_neg hne

lemma iter_add (a b k j : ℕ) :
    ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
      ((fun y => if y = 0 then 0 else a % y)^[j]
        (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma iter_strict_dec_of_pos (a b i j : ℕ) (hij : i < j)
    (hj : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) <
      ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  have hi1 : ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
      ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) :=
    iter_antitone a b (i + 1) j (by omega)
  have hi_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[i] b) :=
    lt_of_lt_of_le hj (iter_antitone a b i j (by omega))
  have hstep : ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
    rw [iter_succ_of_pos a b i hi_pos]
    exact Nat.mod_lt a hi_pos
  exact lt_of_le_of_lt hi1 hstep

/-! ### Part 2: Universal Arbitrary-Order-r Low-Half Divided-Difference Theorem -/

lemma lagrange_zero_sum : ∀ (n : ℕ) (y : Fin (n + 2) → ℚ),
    (∀ i j, i ≠ j → y i ≠ y j) →
    ∑ j : Fin (n + 2), (∏ i ∈ Finset.univ.erase j, (y j - y i))⁻¹ = 0 := by
  intro n
  induction n with
  | zero =>
    intro y hinj
    rw [Fin.sum_univ_two]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton]
    have hne : y 0 - y 1 ≠ 0 := sub_ne_zero.mpr (hinj 0 1 (by decide))
    have hne' : y 1 - y 0 ≠ 0 := sub_ne_zero.mpr (hinj 1 0 (by decide))
    field_simp
    ring
  | succ n ih =>
    intro y hinj
    set yA : Fin (n + 2) → ℚ := fun i => y i.castSucc
    set yB : Fin (n + 2) → ℚ := fun i => y i.succ
    have hinjA : ∀ i j, i ≠ j → yA i ≠ yA j := fun i j hij =>
      hinj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h))
    have hinjB : ∀ i j, i ≠ j → yB i ≠ yB j := fun i j hij =>
      hinj i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    have hA : ∑ j : Fin (n + 2), (∏ i ∈ Finset.univ.erase j, (yA j - yA i))⁻¹ = 0 := ih yA hinjA
    have hB : ∑ j : Fin (n + 2), (∏ i ∈ Finset.univ.erase j, (yB j - yB i))⁻¹ = 0 := ih yB hinjB
    set c : ℚ := y 0 - y (Fin.last (n + 2))
    have hc : c ≠ 0 := sub_ne_zero.mpr (hinj 0 (Fin.last (n + 2)) (by
      intro h; have := congrArg Fin.val h; simp at this))
    -- Express the LHS as c⁻¹ * (sum A - sum B)
    have hA_split : ∑ j : Fin (n + 2), (∏ i ∈ Finset.univ.erase j, (yA j - yA i))⁻¹ =
        (∏ i ∈ Finset.univ.erase (0 : Fin (n + 2)), (yA 0 - yA i))⁻¹ +
        ∑ k : Fin (n + 1), (∏ i ∈ Finset.univ.erase k.succ, (yA k.succ - yA i))⁻¹ := by
      rw [Fin.sum_univ_succ]
    have hB_split : ∑ j : Fin (n + 2), (∏ i ∈ Finset.univ.erase j, (yB j - yB i))⁻¹ =
        (∑ k : Fin (n + 1), (∏ i ∈ Finset.univ.erase k.castSucc, (yB k.castSucc - yB i))⁻¹) +
        (∏ i ∈ Finset.univ.erase (Fin.last (n + 1)), (yB (Fin.last (n + 1)) - yB i))⁻¹ := by
      rw [Fin.sum_univ_castSucc]
    have hY_split : ∑ j : Fin (n + 3), (∏ i ∈ Finset.univ.erase j, (y j - y i))⁻¹ =
        (∏ i ∈ Finset.univ.erase (0 : Fin (n + 3)), (y 0 - y i))⁻¹ +
        (∑ k : Fin (n + 1), (∏ i ∈ Finset.univ.erase k.succ.castSucc, (y k.succ.castSucc - y i))⁻¹) +
        (∏ i ∈ Finset.univ.erase (Fin.last (n + 2)), (y (Fin.last (n + 2)) - y i))⁻¹ := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    -- Term j = 0
    have hterm0 : (∏ i ∈ Finset.univ.erase (0 : Fin (n + 3)), (y 0 - y i))⁻¹ =
        c⁻¹ * (∏ i ∈ Finset.univ.erase (0 : Fin (n + 2)), (yA 0 - yA i))⁻¹ := by
      have hprod : ∏ i ∈ Finset.univ.erase (0 : Fin (n + 3)), (y 0 - y i) =
          c * ∏ i ∈ Finset.univ.erase (0 : Fin (n + 2)), (yA 0 - yA i) := by
        have hmem : Fin.last (n + 2) ∈ Finset.univ.erase (0 : Fin (n + 3)) := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; simp at this
        rw [← Finset.mul_prod_erase _ _ hmem]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          refine ⟨Fin.castSucc_ne_last i, ?_⟩
          intro h; exact hi (Fin.castSucc_injective _ (by simpa using h))
        · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective _ h
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          refine ⟨b.castPred hb.1, ?_, Fin.castSucc_castPred b hb.1⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; apply hb.2
          have := congrArg Fin.castSucc h
          simpa [Fin.castSucc_castPred] using this
        · intro i _; rfl
      rw [hprod, mul_inv]
    -- Term j = last
    have htermlast : (∏ i ∈ Finset.univ.erase (Fin.last (n + 2)), (y (Fin.last (n + 2)) - y i))⁻¹ =
        -(c⁻¹ * (∏ i ∈ Finset.univ.erase (Fin.last (n + 1)), (yB (Fin.last (n + 1)) - yB i))⁻¹) := by
      have hprod : ∏ i ∈ Finset.univ.erase (Fin.last (n + 2)), (y (Fin.last (n + 2)) - y i) =
          (-c) * ∏ i ∈ Finset.univ.erase (Fin.last (n + 1)), (yB (Fin.last (n + 1)) - yB i) := by
        have hmem : (0 : Fin (n + 3)) ∈ Finset.univ.erase (Fin.last (n + 2)) := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; simp at this
        rw [← Finset.mul_prod_erase _ _ hmem]
        have hneg : y (Fin.last (n + 2)) - y 0 = -c := by simp only [c]; ring
        rw [hneg]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          refine ⟨Fin.succ_ne_zero i, ?_⟩
          intro h; apply hi
          have := congrArg Fin.val h; simp at this
          exact Fin.ext this
        · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          refine ⟨b.pred hb.1, ?_, Fin.succ_pred b hb.1⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; apply hb.2
          have := congrArg Fin.succ h
          rw [Fin.succ_pred] at this
          exact this.trans (Fin.ext (by simp))
        · intro i _
          have hlast : yB (Fin.last (n + 1)) = y (Fin.last (n + 2)) := by
            simp only [yB]; congr 1
          rw [hlast]
      rw [hprod, mul_inv, inv_neg, neg_mul]
    -- Middle terms k : Fin (n + 1)
    have hmid : ∀ k : Fin (n + 1),
        (∏ i ∈ Finset.univ.erase k.succ.castSucc, (y k.succ.castSucc - y i))⁻¹ =
        c⁻¹ * (∏ i ∈ Finset.univ.erase k.succ, (yA k.succ - yA i))⁻¹ -
        c⁻¹ * (∏ i ∈ Finset.univ.erase k.castSucc, (yB k.castSucc - yB i))⁻¹ := by
      intro k
      set j := k.succ.castSucc
      set P : ℚ := ∏ i ∈ Finset.univ.erase k, (y j - y i.succ.castSucc)
      have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => by
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        refine sub_ne_zero.mpr (hinj j i.succ.castSucc ?_)
        intro h; apply hne
        have := congrArg Fin.val h; simp [j] at this; exact Fin.ext this.symm)
      have hPA : ∏ i ∈ Finset.univ.erase k.succ, (yA k.succ - yA i) = (y j - y 0) * P := by
        have hmem : (0 : Fin (n + 2)) ∈ Finset.univ.erase k.succ := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact (Fin.succ_ne_zero k).symm
        rw [← Finset.mul_prod_erase _ _ hmem]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          exact ⟨Fin.succ_ne_zero i, fun h => hi (Fin.succ_injective _ h)⟩
        · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          refine ⟨b.pred hb.1, ?_, Fin.succ_pred b hb.1⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; apply hb.2
          have := congrArg Fin.succ h; rwa [Fin.succ_pred] at this
        · intro i _; rfl
      have hPB : ∏ i ∈ Finset.univ.erase k.castSucc, (yB k.castSucc - yB i) =
          (y j - y (Fin.last (n + 2))) * P := by
        have hmem : Fin.last (n + 1) ∈ Finset.univ.erase k.castSucc := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact (Fin.castSucc_ne_last k).symm
        rw [← Finset.mul_prod_erase _ _ hmem]
        have hlast_eq : yB (Fin.last (n + 1)) = y (Fin.last (n + 2)) := by
          simp only [yB]; congr 1
        have hjk : yB k.castSucc = y j := by
          simp only [yB, j]; congr 1
        rw [hlast_eq, hjk]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          exact ⟨Fin.castSucc_ne_last i, fun h => hi (Fin.castSucc_injective _ h)⟩
        · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective _ h
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          refine ⟨b.castPred hb.1, ?_, Fin.castSucc_castPred b hb.1⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; apply hb.2
          have := congrArg Fin.castSucc h; rwa [Fin.castSucc_castPred] at this
        · intro i _
          simp only [yB]
          congr 2
      have hPY : ∏ i ∈ Finset.univ.erase j, (y j - y i) =
          (y j - y 0) * ((y j - y (Fin.last (n + 2))) * P) := by
        have hmem0 : (0 : Fin (n + 3)) ∈ Finset.univ.erase j := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; simp [j] at this
        rw [← Finset.mul_prod_erase _ _ hmem0]
        congr 1
        have hmemL : Fin.last (n + 2) ∈ (Finset.univ.erase j).erase 0 := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp at this
          · intro h; have := congrArg Fin.val h; simp [j] at this; omega
        rw [← Finset.mul_prod_erase _ _ hmemL]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.succ.castSucc) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
          refine ⟨?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp at this; omega
          · intro h; have := congrArg Fin.val h; simp at this
          · intro h; apply hi; have := congrArg Fin.val h; simp [j] at this; exact Fin.ext this
        · intro i₁ _ i₂ _ h
          have := congrArg Fin.val h; simp at this; exact Fin.ext this
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 => hb.2.1 (Fin.ext h0))
          have hb_lt : b.val < n + 2 := by
            by_contra hge; apply hb.1; exact Fin.ext (by simp; omega)
          refine ⟨⟨b.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; apply hb.2.2
          have := congrArg Fin.val h; simp at this
          exact Fin.ext (by simp [j]; omega)
        · intro i _; rfl
      have hd0 : y j - y 0 ≠ 0 := sub_ne_zero.mpr (hinj j 0 (by
        intro h; have := congrArg Fin.val h; simp [j] at this))
      have hdL : y j - y (Fin.last (n + 2)) ≠ 0 := sub_ne_zero.mpr (hinj j (Fin.last (n + 2)) (by
        intro h; have := congrArg Fin.val h; simp [j] at this; omega))
      rw [hPY, hPA, hPB]
      have hcdef : c = y 0 - y (Fin.last (n + 2)) := rfl
      field_simp
      rw [hcdef]
      ring
    rw [hY_split, hterm0, htermlast]
    simp_rw [hmid]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hA_split] at hA
    rw [hB_split] at hB
    linarith [mul_eq_zero_of_right c⁻¹ hA, mul_eq_zero_of_right c⁻¹ hB]

lemma lagrange_inv_sum (r : ℕ) (x : Fin (r + 1) → ℚ)
    (hx_pos : ∀ i, 0 < x i) (hx_inj : ∀ i j, i ≠ j → x i ≠ x j) :
    ∑ j : Fin (r + 1), (x j * ∏ i ∈ Finset.univ.erase j, (x j - x i))⁻¹ =
      (-1 : ℚ) ^ r / ∏ j : Fin (r + 1), x j := by
  let y : Fin (r + 2) → ℚ := Fin.cons 0 x
  have hy_inj : ∀ i j, i ≠ j → y i ≠ y j := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro hij; exact (hij rfl).elim
    · intro _; simp only [y, Fin.cons_zero, Fin.cons_succ]
      exact ne_of_lt (hx_pos j')
    · intro _; simp only [y, Fin.cons_zero, Fin.cons_succ]
      exact ne_of_gt (hx_pos i')
    · intro hij; simp only [y, Fin.cons_succ]
      exact hx_inj i' j' (fun h => hij (by rw [h]))
  have hzero := lagrange_zero_sum r y hy_inj
  rw [Fin.sum_univ_succ] at hzero
  have h0 : ∏ i ∈ Finset.univ.erase (0 : Fin (r + 2)), (y 0 - y i) =
      (-1 : ℚ) ^ (r + 1) * ∏ j : Fin (r + 1), x j := by
    have hbij : ∏ i ∈ Finset.univ.erase (0 : Fin (r + 2)), (y 0 - y i) =
        ∏ j : Fin (r + 1), (0 - x j) := by
      symm
      refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
        exact ⟨b.pred hb, Finset.mem_univ _, Fin.succ_pred b hb⟩
      · intro j _; simp [y]
    rw [hbij]
    have hneg : ∏ j : Fin (r + 1), (0 - x j) = ∏ j : Fin (r + 1), ((-1 : ℚ) * x j) := by
      refine Finset.prod_congr rfl (fun j _ => by ring)
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsucc : ∀ j : Fin (r + 1),
      ∏ i ∈ Finset.univ.erase j.succ, (y j.succ - y i) =
        x j * ∏ i ∈ Finset.univ.erase j, (x j - x i) := by
    intro j
    have hmem : (0 : Fin (r + 2)) ∈ Finset.univ.erase j.succ := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact (Fin.succ_ne_zero j).symm
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hyj0 : y j.succ - y 0 = x j := by simp [y]
    rw [hyj0]
    congr 1
    symm
    refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      exact ⟨Fin.succ_ne_zero i, fun h => hi (Fin.succ_injective _ h)⟩
    · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      refine ⟨b.pred hb.1, ?_, Fin.succ_pred b hb.1⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; apply hb.2
      have := congrArg Fin.succ h; rwa [Fin.succ_pred] at this
    · intro i _; simp [y]
  rw [h0] at hzero
  simp_rw [hsucc] at hzero
  have hsign : -(((-1 : ℚ) ^ (r + 1) * ∏ j : Fin (r + 1), x j)⁻¹) =
      (-1 : ℚ) ^ r / ∏ j : Fin (r + 1), x j := by
    rw [pow_succ, mul_inv]
    have hinv : ((-1 : ℚ) ^ r)⁻¹ = (-1 : ℚ) ^ r := by rw [← inv_pow, inv_neg, inv_one]
    rw [mul_inv, hinv, div_eq_mul_inv]
    ring
  linarith [hzero, hsign]

lemma strict_dec_sub_ge (r : ℕ) (x : Fin (r + 1) → ℕ)
    (hdec : ∀ i j : Fin (r + 1), i < j → x j < x i) :
    ∀ i j : Fin (r + 1), i ≤ j → j.val - i.val ≤ x i - x j := by
  intro i j hij
  have haux : ∀ d : ℕ, ∀ (a b : Fin (r + 1)), a.val + d = b.val → d ≤ x a - x b := by
    intro d
    induction d with
    | zero => intro a b hab; omega
    | succ d ih =>
      intro a b hab
      have hm_lt : a.val + d < r + 1 := by omega
      let m : Fin (r + 1) := ⟨a.val + d, hm_lt⟩
      have h1 : d ≤ x a - x m := ih a m rfl
      have h2 : x b < x m := hdec m b (Fin.mk_lt_mk.mpr (by omega))
      have h3 : x m ≤ x a := by
        by_cases hd0 : d = 0
        · have : m = a := Fin.ext (by simp [m, hd0])
          rw [this]
        · exact le_of_lt (hdec a m (Fin.mk_lt_mk.mpr (by omega)))
      omega
  exact haux (j.val - i.val) i j (by omega)

lemma prod_erase_abs_sign (r : ℕ) (x : Fin (r + 1) → ℕ)
    (hdec : ∀ i j : Fin (r + 1), i < j → x j < x i) (j : Fin (r + 1)) :
    ∏ i ∈ Finset.univ.erase j, ((x j : ℚ) - (x i : ℚ)) =
      (-1 : ℚ) ^ j.val *
        ((∏ i ∈ Finset.univ.erase j, (if i < j then x i - x j else x j - x i) : ℕ) : ℚ) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun i => i < j)]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun i => i < j)
    (f := fun i => if i < j then x i - x j else x j - x i)]
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  have hlt_card : ((Finset.univ.erase j).filter (fun i => i < j)).card = j.val := by
    have hbij : ((Finset.univ.erase j).filter (fun i => i < j)) =
        (Finset.range j.val).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨_, hij⟩
        exact ⟨i.val, hij, Fin.ext rfl⟩
      · rintro ⟨k, hkj, rfl⟩
        exact ⟨Fin.ne_of_lt hkj, hkj⟩
    rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro a b hab
    exact Subtype.ext (by simpa using congrArg Fin.val hab)
  have hpart1 : ∏ i ∈ (Finset.univ.erase j).filter (fun i => i < j), ((x j : ℚ) - (x i : ℚ)) =
      (-1 : ℚ) ^ j.val *
        ∏ i ∈ (Finset.univ.erase j).filter (fun i => i < j),
          ((if i < j then x i - x j else x j - x i : ℕ) : ℚ) := by
    have hcongr : ∏ i ∈ (Finset.univ.erase j).filter (fun i => i < j), ((x j : ℚ) - (x i : ℚ)) =
        ∏ i ∈ (Finset.univ.erase j).filter (fun i => i < j),
          ((-1 : ℚ) * ((if i < j then x i - x j else x j - x i : ℕ) : ℚ)) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hij : i < j := (Finset.mem_filter.mp hi).2
      simp only [hij, ↓reduceIte]
      have hle : x j ≤ x i := le_of_lt (hdec i j hij)
      rw [Nat.cast_sub hle]; ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, hlt_card]
  have hpart2 : ∏ i ∈ (Finset.univ.erase j).filter (fun i => ¬ i < j), ((x j : ℚ) - (x i : ℚ)) =
      ∏ i ∈ (Finset.univ.erase j).filter (fun i => ¬ i < j),
        ((if i < j then x i - x j else x j - x i : ℕ) : ℚ) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have h1 := Finset.mem_filter.mp hi
    have hne : i ≠ j := (Finset.mem_erase.mp h1.1).1
    have hnot : ¬ i < j := h1.2
    have hji : j < i := lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
    simp only [hnot, ↓reduceIte]
    have hle : x i ≤ x j := le_of_lt (hdec j i hji)
    rw [Nat.cast_sub hle]
  rw [hpart1, hpart2, mul_assoc]

lemma prod_avoid_succ_ge_factorial (r : ℕ) (x : Fin (r + 1) → ℕ)
    (hdec : ∀ i j : Fin (r + 1), i < j → x j < x i)
    (j : Fin (r + 1)) (hj : j.val < r) :
    Nat.factorial j.val * Nat.factorial (r - j.val) ≤
      ∏ i ∈ (Finset.univ.erase j).erase ⟨j.val + 1, by omega⟩,
        (if i < j then x i - x j else x j - x i) := by
  set j1 : Fin (r + 1) := ⟨j.val + 1, by omega⟩
  rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase j).erase j1) (fun i => i < j)]
  apply Nat.mul_le_mul
  · -- Left part: i < j gives product >= j!
    have hfac : Nat.factorial j.val = ∏ m ∈ Finset.range j.val, (m + 1) := by
      clear hdec j1 hj x
      induction j.val with
      | zero => simp
      | succ n ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]
    rw [hfac]
    have hbij : ∏ m ∈ Finset.range j.val, (m + 1) =
        ∏ i ∈ ((Finset.univ.erase j).erase j1).filter (fun i => i < j), (j.val - i.val) := by
      refine Finset.prod_bij (fun m hm => ⟨j.val - 1 - m, by have := Finset.mem_range.mp hm; omega⟩) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro h; have := congrArg Fin.val h; simp [j1] at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · exact Fin.mk_lt_mk.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 := Finset.mem_range.mp hm₁
        have h2 := Finset.mem_range.mp hm₂
        have := congrArg Fin.val h; simp at this; omega
      · intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        refine ⟨j.val - 1 - b.val, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        simp; omega
    rw [hbij]
    refine Finset.prod_le_prod' (fun i hi => ?_)
    have hij : i < j := (Finset.mem_filter.mp hi).2
    simp only [hij, ↓reduceIte]
    exact strict_dec_sub_ge r x hdec i j (le_of_lt hij)
  · -- Right part: i > j + 1 gives product >= (r - j)!
    have hfac : Nat.factorial (r - j.val) = ∏ m ∈ Finset.range (r - j.val - 1), (m + 2) := by
      have hpos : 1 ≤ r - j.val := by omega
      set d := r - j.val - 1
      have hdeq : r - j.val = d + 1 := by omega
      rw [hdeq]
      clear hdec j1 hj x hpos hdeq
      induction d with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]
    rw [hfac]
    have hbij : ∏ m ∈ Finset.range (r - j.val - 1), (m + 2) =
        ∏ i ∈ ((Finset.univ.erase j).erase j1).filter (fun i => ¬ i < j), (i.val - j.val) := by
      refine Finset.prod_bij (fun m hm => ⟨j.val + m + 2, by have := Finset.mem_range.mp hm; omega⟩) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro h; have := congrArg Fin.val h; simp [j1] at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have : j.val + m + 2 < j.val := h; omega
      · intro m₁ _ m₂ _ h
        have := congrArg Fin.val h; simp at this; omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
        have hne1 : b.val ≠ j.val + 1 := fun h => hb.1.1 (Fin.ext (by simp [j1, h]))
        have hne0 : b.val ≠ j.val := fun h => hb.1.2 (Fin.ext h)
        have hge : j.val ≤ b.val := by
          by_contra hlt; exact hb.2 (Fin.mk_lt_mk.mpr (by omega))
        refine ⟨b.val - j.val - 2, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
      · intro m _; simp; omega
    rw [hbij]
    refine Finset.prod_le_prod' (fun i hi => ?_)
    have hnot : ¬ i < j := (Finset.mem_filter.mp hi).2
    simp only [hnot, ↓reduceIte]
    exact strict_dec_sub_ge r x hdec j i (le_of_not_gt hnot)

lemma sum_odd_choose_le_pow (r : ℕ) (hr : 1 ≤ r) :
    (∑ j ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun j => j.val < r ∧ (r - j.val) % 2 = 1),
      Nat.choose r j.val) ≤ 2 ^ (r - 1) := by
  have hsub : (Finset.univ : Finset (Fin (r + 1))).filter (fun j => j.val < r ∧ (r - j.val) % 2 = 1) ⊆
      (Finset.univ : Finset (Fin (r + 1))).filter (fun j => (r - j.val) % 2 = 1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  have hle1 := Finset.sum_le_sum_of_subset (f := fun j : Fin (r + 1) => Nat.choose r j.val) hsub
  refine le_trans hle1 ?_
  -- Both even and odd sums of C(r, j) equal 2^(r - 1)
  set S_odd := ∑ j ∈ (Finset.range (r + 1)).filter (fun j => (r - j) % 2 = 1), Nat.choose r j
  set S_even := ∑ j ∈ (Finset.range (r + 1)).filter (fun j => (r - j) % 2 ≠ 1), Nat.choose r j
  have hsum : S_odd + S_even = 2 ^ r := by
    rw [Finset.sum_filter_add_sum_filter_not, Nat.sum_range_choose]
  have halt : (S_even : ℤ) - (S_odd : ℤ) = 0 := by
    have hpow : ∑ j ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) = 0 := by
      have h1 : (1 + (-1 : ℤ)) ^ r = 0 := by
        rw [add_neg_cancel, zero_pow (by omega)]
      rw [add_pow] at h1
      simpa [mul_comm, mul_assoc, mul_left_comm] using h1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun j => (r - j) % 2 = 1)] at hpow
    have h1 : ∑ j ∈ (Finset.range (r + 1)).filter (fun j => (r - j) % 2 = 1),
        ((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) = -(S_odd : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hmod : (r - j) % 2 = 1 := (Finset.mem_filter.mp hj).2
      have hneg : (-1 : ℤ) ^ (r - j) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hmod)
      rw [hneg]; ring
    have h2 : ∑ j ∈ (Finset.range (r + 1)).filter (fun j => (r - j) % 2 ≠ 1),
        ((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) = (S_even : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hmod : (r - j) % 2 = 0 := by
        have := (Finset.mem_filter.mp hj).2; omega
      have hpos : (-1 : ℤ) ^ (r - j) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hmod)
      rw [hpos]; ring
    rw [h1, h2] at hpow
    linarith
  have hSodd_eq : S_odd = 2 ^ (r - 1) := by
    have heq : S_odd = S_even := by omega
    have hpow2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have hbij : ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun j => (r - j.val) % 2 = 1),
      Nat.choose r j.val = S_odd := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      exact ⟨⟨b, Finset.mem_range.mp hb'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.2⟩, rfl⟩
    · intro j _; rfl
  rw [hbij, hSodd_eq]

lemma two_pow_pred_lt_factorial (r : ℕ) (hr : 3 ≤ r) :
    2 ^ (r - 1) < Nat.factorial r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; decide
    · have hk3 : 3 ≤ k := by omega
      have h1 := ih hk3
      have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      rw [show k + 1 - 1 = k by omega, h2, Nat.factorial_succ]
      nlinarith

lemma pair_card_lt (n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p => p.1 < p.2)).card =
      n * (n + 1) / 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    let S := (Finset.univ : Finset (Fin (k + 2) × Fin (k + 2))).filter (fun p => p.1 < p.2)
    let S1 := S.filter (fun p => p.2 ≠ Fin.last (k + 1))
    let S2 := S.filter (fun p => p.2 = Fin.last (k + 1))
    have hsplit : S.card = S1.card + S2.card := by
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2 ≠ Fin.last (k + 1))
      simpa [S1, S2] using this.symm
    have hS1 : S1.card = k * (k + 1) / 2 := by
      rw [← ih]
      symm
      refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hp', Fin.castSucc_ne_last p.2⟩
      · intro p₁ _ p₂ _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2)
      · intro q hq
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1_ne : q.1 ≠ Fin.last (k + 1) := by
          intro h; rw [h] at hq
          exact not_lt_of_ge (Fin.le_last q.2) hq.1
        refine ⟨(q.1.castPred hq1_ne, q.2.castPred hq.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hq.1)
        · exact Prod.ext (Fin.castSucc_castPred q.1 hq1_ne) (Fin.castSucc_castPred q.2 hq.2)
    have hS2 : S2.card = k + 1 := by
      have hbij : S2.card = (Finset.univ : Finset (Fin (k + 1))).card := by
        symm
        refine Finset.card_bij (fun i _ => (i.castSucc, Fin.last (k + 1))) ?_ ?_ ?_
        · intro i _
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact Fin.castSucc_lt_last i
        · intro i₁ _ i₂ _ h
          exact Fin.castSucc_injective _ (congrArg Prod.fst h)
        · intro q hq
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hq1_ne : q.1 ≠ Fin.last (k + 1) := by
            intro h; rw [h, hq.2] at hq; exact lt_irrefl _ hq.1
          exact ⟨q.1.castPred hq1_ne, Finset.mem_univ _,
            Prod.ext (Fin.castSucc_castPred q.1 hq1_ne) hq.2.symm⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hsplit, hS1, hS2]
    have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
    have h2' : 2 ∣ (k + 1) * (k + 2) := Nat.even_mul_succ_self (k + 1) |>.two_dvd
    have hmul : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
    rw [show k + 1 + 1 = k + 2 by omega]
    omega

lemma pierce_low_divdiff_x_pow_le (a x0 r H : ℕ)
    (hr : 3 ≤ r) (hH : 1 ≤ H) (hx0_pow : x0 ^ r ≤ a)
    (hx_pos : ∀ k, k ≤ r → 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0))
    (hh_le : ∀ k, k ≤ r →
      ((fun y => if y = 0 then 0 else a % y)^[k] x0) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k] x0) ≤ H) :
    ((fun y => if y = 0 then 0 else a % y)^[r] x0) ^ (r + 1) ≤
      2 * (r * H) ^ (r * (r + 1) / 2) * a := by
  let x : Fin (r + 1) → ℕ := fun i => (fun y => if y = 0 then 0 else a % y)^[i.val] x0
  let h : Fin (r + 1) → ℕ := fun i => x i - a % x i
  let q : Fin (r + 1) → ℕ := fun i => a / x i
  have hx_p : ∀ i : Fin (r + 1), 0 < x i := fun i => hx_pos i.val (by omega)
  have hh_b : ∀ i : Fin (r + 1), h i ≤ H := fun i => hh_le i.val (by omega)
  have hdec : ∀ i j : Fin (r + 1), i < j → x j < x i := fun i j hij =>
    iter_strict_dec_of_pos a x0 i.val j.val hij (hx_p j)
  have hx_le_x0 : ∀ i : Fin (r + 1), x i ≤ x0 := fun i =>
    iter_antitone a x0 0 i.val (Nat.zero_le _)
  have hxr_le : ∀ i : Fin (r + 1), x (Fin.last r) ≤ x i := fun i =>
    iter_antitone a x0 i.val r (by omega)
  have hh_eq_sub : ∀ (j : Fin (r + 1)) (hj : j.val < r),
      h j = x j - x ⟨j.val + 1, by omega⟩ := by
    intro j hj
    dsimp only [h, x]
    rw [← iter_succ_of_pos a x0 j.val (hx_p j)]
  have hq_eq : ∀ j : Fin (r + 1), ((q j + 1 : ℕ) : ℚ) =
      ((a : ℚ) + (h j : ℚ)) / (x j : ℚ) := by
    intro j
    have hmod_le : a % x j ≤ x j := le_of_lt (Nat.mod_lt a (hx_p j))
    have hdm : x j * q j + a % x j = a := Nat.div_add_mod a (x j)
    have hnat : (q j + 1) * x j = a + h j := by
      dsimp only [h]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q j) (x j)]
      omega
    have hne : (x j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hx_p j))
    rw [eq_div_iff hne]
    exact_mod_cast hnat
  -- Define unsigned products D j, W, P j
  let pairs : Finset (Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter (fun p => p.1 < p.2)
  let D : Fin (r + 1) → ℕ := fun j =>
    ∏ i ∈ Finset.univ.erase j, (if i < j then x i - x j else x j - x i)
  let P : Fin (r + 1) → ℕ := fun j =>
    ∏ p ∈ pairs.filter (fun p => p.1 ≠ j ∧ p.2 ≠ j), (x p.1 - x p.2)
  let W : ℕ := ∏ p ∈ pairs, (x p.1 - x p.2)
  have hD_pos : ∀ j, 0 < D j := fun j =>
    Finset.prod_pos (fun i hi => by
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      split_ifs with hij
      · have := hdec i j hij; omega
      · have := hdec j i (lt_of_le_of_ne (le_of_not_gt hij) hne.symm); omega)
  have hW_eq : ∀ j : Fin (r + 1), W = D j * P j := by
    intro j
    dsimp only [W, P]
    rw [← Finset.prod_filter_mul_prod_filter_not pairs (fun p => p.1 = j ∨ p.2 = j)]
    congr 1
    · refine Finset.prod_bij (fun p hp => if p.1 = j then p.2 else p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        split_ifs with h1
        · exact ne_of_gt (h1 ▸ hp.1)
        · exact ne_of_lt (hp.2.resolve_left h1 ▸ hp.1)
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        by_cases h1 : p₁.1 = j <;> by_cases h2 : p₂.1 = j
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext (h1.trans h2.symm) heq
        · simp only [h1, h2, ↓reduceIte] at heq
          have h2' : p₂.2 = j := hp₂.2.resolve_left h2
          have : j < p₂.1 := heq ▸ (h1 ▸ hp₁.1)
          have : p₂.1 < j := h2' ▸ hp₂.1
          exact (lt_asymm ‹j < p₂.1› ‹p₂.1 < j›).elim
        · simp only [h1, h2, ↓reduceIte] at heq
          have h1' : p₁.2 = j := hp₁.2.resolve_left h1
          have : p₁.1 < j := h1' ▸ hp₁.1
          have : j < p₁.1 := heq.symm ▸ (h2 ▸ hp₂.1)
          exact (lt_asymm ‹p₁.1 < j› ‹j < p₁.1›).elim
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext heq ((hp₁.2.resolve_left h1).trans (hp₂.2.resolve_left h2).symm)
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        rcases lt_or_gt_of_ne hi with hij | hji
        · refine ⟨(i, j), ?_, ?_⟩
          · simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, or_true, and_true]
            exact hij
          · simp [ne_of_lt hij]
        · refine ⟨(j, i), ?_, ?_⟩
          · simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, true_or, and_true]
            exact hji
          · simp
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_cases h1 : p.1 = j
        · have hlt : ¬ p.2 < j := not_lt_of_gt (h1 ▸ hp.1)
          simp only [h1, ↓reduceIte, hlt]
        · have h2 : p.2 = j := hp.2.resolve_left h1
          have hlt : p.1 < j := h2 ▸ hp.1
          simp only [h1, ↓reduceIte, hlt, h2]
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, not_or]
  have hW_pos : 0 < W := by
    rw [hW_eq 0]
    exact Nat.mul_pos (hD_pos 0) (Finset.prod_pos (fun p hp => by
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have := hdec p.1 p.2 hp'; omega))
  -- Exact Lagrange identity for 1/x with unsigned denominators D j
  have hlag : ∑ j : Fin (r + 1), ((-1 : ℚ) ^ (r - j.val)) / ((x j : ℚ) * (D j : ℚ)) =
      1 / (∏ j : Fin (r + 1), (x j : ℚ)) := by
    have hinjQ : ∀ i j : Fin (r + 1), i ≠ j → (x i : ℚ) ≠ (x j : ℚ) := by
      intro i j hij heq
      have hnat : x i = x j := by exact_mod_cast heq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (ne_of_lt (hdec i j hlt)) hnat.symm
      · exact (ne_of_lt (hdec j i hgt)) hnat
    have hposQ : ∀ i : Fin (r + 1), (0 : ℚ) < (x i : ℚ) := fun i => by exact_mod_cast hx_p i
    have hbase := lagrange_inv_sum r (fun i => (x i : ℚ)) hposQ hinjQ
    have hmul := congrArg (fun t => (-1 : ℚ) ^ r * t) hbase
    rw [Finset.mul_sum] at hmul
    have hrhs : (-1 : ℚ) ^ r * ((-1 : ℚ) ^ r / ∏ j : Fin (r + 1), (x j : ℚ)) =
        1 / ∏ j : Fin (r + 1), (x j : ℚ) := by
      rw [mul_div_assoc', ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hrhs] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [prod_erase_abs_sign r x hdec j]
    have hpow : (-1 : ℚ) ^ r * ((-1 : ℚ) ^ j.val)⁻¹ = (-1 : ℚ) ^ (r - j.val) := by
      have hj_le : j.val ≤ r := by omega
      have hinv : ((-1 : ℚ) ^ j.val)⁻¹ = (-1 : ℚ) ^ j.val := by rw [← inv_pow, inv_neg, inv_one]
      rw [hinv, ← pow_add]
      have h2 : r + j.val = (r - j.val) + 2 * j.val := by omega
      rw [h2, pow_add, pow_mul]
      norm_num
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
    calc (-1 : ℚ) ^ (r - j.val) * ((x j : ℚ)⁻¹ * (D j : ℚ)⁻¹)
        = ((-1 : ℚ) ^ r * ((-1 : ℚ) ^ j.val)⁻¹) * ((x j : ℚ)⁻¹ * (D j : ℚ)⁻¹) := by rw [hpow]
      _ = (-1 : ℚ) ^ r * ((x j : ℚ)⁻¹ * (((-1 : ℚ) ^ j.val)⁻¹ * (D j : ℚ)⁻¹)) := by ring
  -- Define I_r and integer Z = W * I_r
  let Ir : ℚ := ∑ j : Fin (r + 1), (-1 : ℚ) ^ (r - j.val) * ((q j + 1 : ℕ) : ℚ) / (D j : ℚ)
  let Z : ℤ := ∑ j : Fin (r + 1), (-1 : ℤ) ^ (r - j.val) * ((q j + 1 : ℕ) : ℤ) * (P j : ℤ)
  have hZ_eq : (Z : ℚ) = (W : ℚ) * Ir := by
    dsimp only [Z, Ir]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hDj : (D j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hD_pos j))
    have hWj : (W : ℚ) = (D j : ℚ) * (P j : ℚ) := by exact_mod_cast hW_eq j
    rw [hWj]; field_simp
  -- Decomposition: Ir = a / prod x + sum (-1)^(r-j) h_j / (x_j * D_j)
  have hIr_decomp : Ir = (a : ℚ) / (∏ j : Fin (r + 1), (x j : ℚ)) +
      ∑ j : Fin (r + 1), (-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) := by
    dsimp only [Ir]
    have hterm : ∀ j : Fin (r + 1),
        (-1 : ℚ) ^ (r - j.val) * ((q j + 1 : ℕ) : ℚ) / (D j : ℚ) =
        (a : ℚ) * ((-1 : ℚ) ^ (r - j.val) / ((x j : ℚ) * (D j : ℚ))) +
        (-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) := by
      intro j
      rw [hq_eq j]
      have hxj : (x j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hx_p j))
      have hDj : (D j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hD_pos j))
      field_simp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlag]
    ring
  -- Positivity: 0 < Ir
  have hIr_pos : (0 : ℚ) < Ir := by
    rw [hIr_decomp]
    -- Bound the error sum from below by keeping only negative terms (j < r and odd r - j)
    let negIdx := (Finset.univ : Finset (Fin (r + 1))).filter (fun j => j.val < r ∧ (r - j.val) % 2 = 1)
    have herr_ge : -(∑ j ∈ negIdx, (h j : ℚ) / ((x j : ℚ) * (D j : ℚ))) ≤
        ∑ j : Fin (r + 1), (-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (r + 1) => j.val < r ∧ (r - j.val) % 2 = 1)]
      have hneg_eq : ∑ j ∈ negIdx, (-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) =
          -(∑ j ∈ negIdx, (h j : ℚ) / ((x j : ℚ) * (D j : ℚ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hodd : (r - j.val) % 2 = 1 := (Finset.mem_filter.mp hj).2.2
        have hpow : (-1 : ℚ) ^ (r - j.val) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
        rw [hpow]; ring
      have hpos_nn : (0 : ℚ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => ¬ (j.val < r ∧ (r - j.val) % 2 = 1)),
          (-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) := by
        refine Finset.sum_nonneg (fun j hj => ?_)
        have hnot := (Finset.mem_filter.mp hj).2
        have heven : (r - j.val) % 2 = 0 := by
          by_cases hlt : j.val < r
          · have : (r - j.val) % 2 ≠ 1 := fun h1 => hnot ⟨hlt, h1⟩
            omega
          · have : j.val = r := by omega
            simp [this]
        have hpow : (-1 : ℚ) ^ (r - j.val) = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
        rw [hpow, one_mul]
        positivity
      rw [hneg_eq]; linarith
    -- Cancel h j against |x j - x (j+1)| in D j for each j ∈ negIdx
    have hneg_le : ∑ j ∈ negIdx, (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) ≤
        ((2 ^ (r - 1) : ℕ) : ℚ) / ((Nat.factorial r : ℕ) : ℚ) / (x (Fin.last r) : ℚ) := by
      have hterm_le : ∀ j ∈ negIdx,
          (h j : ℚ) / ((x j : ℚ) * (D j : ℚ)) ≤
          (Nat.choose r j.val : ℚ) / ((Nat.factorial r : ℕ) : ℚ) / (x (Fin.last r) : ℚ) := by
        intro j hj
        have hjlt : j.val < r := (Finset.mem_filter.mp hj).2.1
        let j1 : Fin (r + 1) := ⟨j.val + 1, by omega⟩
        have hj1_mem : j1 ∈ Finset.univ.erase j := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq; have := congrArg Fin.val heq; simp [j1] at this
        have hD_fac : D j = h j * ∏ i ∈ (Finset.univ.erase j).erase j1,
            (if i < j then x i - x j else x j - x i) := by
          dsimp only [D]
          rw [← Finset.mul_prod_erase _ _ hj1_mem]
          congr 1
          have hnot : ¬ j1 < j := by
            intro hc
            have : j1.val < j.val := hc
            dsimp only [j1] at this; omega
          simp only [hnot, ↓reduceIte]
          exact (hh_eq_sub j hjlt).symm
        have hhj_pos : 0 < h j := by
          rw [hh_eq_sub j hjlt]
          have := hdec j j1 (Fin.mk_lt_mk.mpr (by omega))
          dsimp only [j1] at this; omega
        set rest := ∏ i ∈ (Finset.univ.erase j).erase j1, (if i < j then x i - x j else x j - x i)
        have hrest_ge : Nat.factorial j.val * Nat.factorial (r - j.val) ≤ rest :=
          prod_avoid_succ_ge_factorial r x hdec j hjlt
        have hrest_pos : 0 < rest := lt_of_lt_of_le (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hrest_ge
        have hD_Q : (D j : ℚ) = (h j : ℚ) * (rest : ℚ) := by exact_mod_cast hD_fac
        rw [hD_Q]
        have hhj_ne : (h j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hhj_pos)
        have hcancel : (h j : ℚ) / ((x j : ℚ) * ((h j : ℚ) * (rest : ℚ))) =
            1 / ((x j : ℚ) * (rest : ℚ)) := by
          have hxj_ne : (x j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hx_p j))
          have hrest_ne : (rest : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hrest_pos)
          field_simp
        rw [hcancel]
        have hchoose_eq : (Nat.choose r j.val : ℚ) / ((Nat.factorial r : ℕ) : ℚ) =
            1 / ((Nat.factorial j.val * Nat.factorial (r - j.val) : ℕ) : ℚ) := by
          have hnat : Nat.choose r j.val * (Nat.factorial j.val * Nat.factorial (r - j.val)) =
              Nat.factorial r := by
            rw [← Nat.mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial (show j.val ≤ r by omega)
          have hQ : (Nat.choose r j.val : ℚ) * ((Nat.factorial j.val * Nat.factorial (r - j.val) : ℕ) : ℚ) =
              ((Nat.factorial r : ℕ) : ℚ) := by exact_mod_cast hnat
          have hf1 : ((Nat.factorial r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.factorial_pos r))
          have hf2 : ((Nat.factorial j.val * Nat.factorial (r - j.val) : ℕ) : ℚ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
          rw [div_eq_div_iff hf1 hf2, one_mul]; exact hQ
        rw [hchoose_eq, div_div, mul_comm ((Nat.factorial j.val * Nat.factorial (r - j.val) : ℕ) : ℚ)]
        have hdenom_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) *
            ((Nat.factorial j.val * Nat.factorial (r - j.val) : ℕ) : ℚ) :=
          mul_pos (by exact_mod_cast hx_p (Fin.last r))
            (by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        refine one_div_le_one_div_of_le hdenom_pos ?_
        have h1 : (x (Fin.last r) : ℚ) ≤ (x j : ℚ) := by exact_mod_cast hxr_le j
        have h2 : ((Nat.factorial j.val * Nat.factorial (r - j.val) : ℕ) : ℚ) ≤ (rest : ℚ) := by
          exact_mod_cast hrest_ge
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ∑ j ∈ negIdx, (h j : ℚ) / ((x j : ℚ) * (D j : ℚ))
          ≤ ∑ j ∈ negIdx, (Nat.choose r j.val : ℚ) / ((Nat.factorial r : ℕ) : ℚ) / (x (Fin.last r) : ℚ) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ negIdx, (Nat.choose r j.val : ℚ)) / ((Nat.factorial r : ℕ) : ℚ) / (x (Fin.last r) : ℚ) := by
            rw [← Finset.sum_div, ← Finset.sum_div]
        _ ≤ ((2 ^ (r - 1) : ℕ) : ℚ) / ((Nat.factorial r : ℕ) : ℚ) / (x (Fin.last r) : ℚ) := by
            gcongr
            exact_mod_cast sum_odd_choose_le_pow r (by omega)
    -- Main term >= 1 / x_r > (2^(r-1) / r!) / x_r
    have hmain_ge : 1 / (x (Fin.last r) : ℚ) ≤ (a : ℚ) / (∏ j : Fin (r + 1), (x j : ℚ)) := by
      have hprod_split : ∏ j : Fin (r + 1), (x j : ℚ) =
          (∏ j : Fin r, (x j.castSucc : ℚ)) * (x (Fin.last r) : ℚ) := Fin.prod_univ_castSucc _
      rw [hprod_split]
      have hprod_le : ∏ j : Fin r, (x j.castSucc : ℚ) ≤ (a : ℚ) := by
        have hnat : ∏ j : Fin r, x j.castSucc ≤ x0 ^ r := by
          calc ∏ j : Fin r, x j.castSucc
              ≤ ∏ _j : Fin r, x0 := Finset.prod_le_prod' (fun j _ => hx_le_x0 j.castSucc)
            _ = x0 ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast le_trans hnat hx0_pow
      have hprod_pos : (0 : ℚ) < ∏ j : Fin r, (x j.castSucc : ℚ) :=
        Finset.prod_pos (fun j _ => by exact_mod_cast hx_p j.castSucc)
      have hxr_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) := by exact_mod_cast hx_p (Fin.last r)
      rw [div_le_div_iff₀ hxr_pos (mul_pos hprod_pos hxr_pos)]
      nlinarith
    have hfrac_lt : ((2 ^ (r - 1) : ℕ) : ℚ) / ((Nat.factorial r : ℕ) : ℚ) / (x (Fin.last r) : ℚ) <
        1 / (x (Fin.last r) : ℚ) := by
      have hlt : ((2 ^ (r - 1) : ℕ) : ℚ) / ((Nat.factorial r : ℕ) : ℚ) < 1 := by
        rw [div_lt_one (by exact_mod_cast Nat.factorial_pos r)]
        exact_mod_cast two_pow_pred_lt_factorial r hr
      have hxr_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) := by exact_mod_cast hx_p (Fin.last r)
      exact div_lt_div_of_pos_right hlt hxr_pos
    linarith
  -- Since W > 0 and Ir > 0 and Z = W * Ir, we have Z >= 1!
  have hZ_ge1 : (1 : ℚ) ≤ (Z : ℚ) := by
    have hZ_pos : (0 : ℚ) < (Z : ℚ) := by
      rw [hZ_eq]; exact mul_pos (by exact_mod_cast hW_pos) hIr_pos
    have hZ_int : (0 : ℤ) < Z := by exact_mod_cast hZ_pos
    have : (1 : ℤ) ≤ Z := by omega
    exact_mod_cast this
  -- Upper bounds on pair differences, W, and P j
  have hpair_le : ∀ p ∈ pairs, x p.1 - x p.2 ≤ r * H := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have haux : ∀ d : ℕ, ∀ i : ℕ, i + d ≤ r →
        ((fun y => if y = 0 then 0 else a % y)^[i] x0) -
          ((fun y => if y = 0 then 0 else a % y)^[i + d] x0) ≤ d * H := by
      intro d
      induction d with
      | zero => intro i _; simp
      | succ d ih =>
        intro i hi
        have h1 := ih i (by omega)
        have hpos_id : 0 < ((fun y => if y = 0 then 0 else a % y)^[i + d] x0) :=
          hx_pos (i + d) (by omega)
        have hstep_eq : ((fun y => if y = 0 then 0 else a % y)^[i + (d + 1)] x0) =
            a % ((fun y => if y = 0 then 0 else a % y)^[i + d] x0) := by
          rw [show i + (d + 1) = (i + d) + 1 by omega]
          exact iter_succ_of_pos a x0 (i + d) hpos_id
        have h2 : ((fun y => if y = 0 then 0 else a % y)^[i + d] x0) -
            ((fun y => if y = 0 then 0 else a % y)^[i + (d + 1)] x0) ≤ H := by
          rw [hstep_eq]; exact hh_le (i + d) (by omega)
        have hanti1 := iter_antitone a x0 i (i + d) (by omega)
        have hanti2 := iter_antitone a x0 (i + d) (i + (d + 1)) (by omega)
        have hmul : (d + 1) * H = d * H + H := by ring
        omega
    have hsub := haux (p.2.val - p.1.val) p.1.val (by omega)
    rw [show p.1.val + (p.2.val - p.1.val) = p.2.val by omega] at hsub
    have hle : (p.2.val - p.1.val) * H ≤ r * H := Nat.mul_le_mul_right H (by omega)
    exact le_trans hsub hle
  have hW_le : W ≤ (r * H) ^ (r * (r + 1) / 2) := by
    calc W = ∏ p ∈ pairs, (x p.1 - x p.2) := rfl
      _ ≤ ∏ _p ∈ pairs, (r * H) := Finset.prod_le_prod' hpair_le
      _ = (r * H) ^ pairs.card := Finset.prod_const _
      _ = (r * H) ^ (r * (r + 1) / 2) := by rw [pair_card_lt r]
  have hP_le : ∀ j : Fin (r + 1), P j ≤ (r * H) ^ (r * (r - 1) / 2) := by
    intro j
    let S_j := pairs.filter (fun p => p.1 ≠ j ∧ p.2 ≠ j)
    have hcard_j : S_j.card = r * (r - 1) / 2 := by
      -- Biject S_j with pairs in Fin r × Fin r
      have hcard_fin : ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)).card =
          (r - 1) * r / 2 := by
        have hr1 : r = (r - 1) + 1 := by omega
        have := pair_card_lt (r - 1)
        rw [← hr1] at this
        exact this
      rw [Nat.mul_comm, ← hcard_fin]
      symm
      refine Finset.card_bij (fun p _ => (j.succAbove p.1, j.succAbove p.2)) ?_ ?_ ?_
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        simp only [S_j, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hlt, Fin.succAbove_ne j p.1, Fin.succAbove_ne j p.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst h))
          (Fin.succAbove_right_injective (congrArg Prod.snd h))
      · intro q hq
        simp only [S_j, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨a1, ha1⟩ := Fin.exists_succAbove_eq hq.2.1
        obtain ⟨a2, ha2⟩ := Fin.exists_succAbove_eq hq.2.2
        refine ⟨(a1, a2), ?_, Prod.ext ha1 ha2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.succAbove_lt_succAbove_iff.mp (by rw [ha1, ha2]; exact hq.1)
    calc P j = ∏ p ∈ S_j, (x p.1 - x p.2) := rfl
      _ ≤ ∏ _p ∈ S_j, (r * H) := Finset.prod_le_prod' (fun p hp => hpair_le p (Finset.mem_filter.mp hp).1)
      _ = (r * H) ^ S_j.card := Finset.prod_const _
      _ = (r * H) ^ (r * (r - 1) / 2) := by rw [hcard_j]
  -- Upper bound on Z = W * Ir
  have hZ_upper : (Z : ℚ) ≤
      (W : ℚ) * (a : ℚ) / ((x (Fin.last r) : ℚ) ^ (r + 1)) +
      ((r + 1 : ℕ) : ℚ) * (H : ℚ) * ((r * H) ^ (r * (r - 1) / 2) : ℚ) / (x (Fin.last r) : ℚ) := by
    rw [hZ_eq, hIr_decomp, mul_add, Finset.mul_sum]
    apply add_le_add
    · rw [mul_div_assoc']
      have hnat : (x (Fin.last r)) ^ (r + 1) ≤ ∏ j : Fin (r + 1), x j := by
        calc (x (Fin.last r)) ^ (r + 1)
            = ∏ _j : Fin (r + 1), x (Fin.last r) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin (r + 1), x j := Finset.prod_le_prod' (fun j _ => hxr_le j)
      have hxr_pow_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) ^ (r + 1) :=
        pow_pos (by exact_mod_cast hx_p (Fin.last r)) (r + 1)
      exact div_le_div_of_nonneg_left (by positivity) hxr_pow_pos (by exact_mod_cast hnat)
    · have hsum_le : ∑ j : Fin (r + 1),
          (W : ℚ) * ((-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ))) ≤
          ∑ _j : Fin (r + 1),
            (H : ℚ) * ((r * H) ^ (r * (r - 1) / 2) : ℚ) / (x (Fin.last r) : ℚ) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hWj : (W : ℚ) = (D j : ℚ) * (P j : ℚ) := by exact_mod_cast hW_eq j
        have hDj_ne : (D j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hD_pos j))
        have hxj_ne : (x j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hx_p j))
        have hsimp : (W : ℚ) * ((-1 : ℚ) ^ (r - j.val) * (h j : ℚ) / ((x j : ℚ) * (D j : ℚ))) =
            (-1 : ℚ) ^ (r - j.val) * ((h j : ℚ) * (P j : ℚ) / (x j : ℚ)) := by
          rw [hWj]; field_simp
        rw [hsimp]
        have hsign_le : (-1 : ℚ) ^ (r - j.val) * ((h j : ℚ) * (P j : ℚ) / (x j : ℚ)) ≤
            (h j : ℚ) * (P j : ℚ) / (x j : ℚ) := by
          have hnn : (0 : ℚ) ≤ (h j : ℚ) * (P j : ℚ) / (x j : ℚ) := by positivity
          rcases Nat.even_or_odd (r - j.val) with hev | hodd
          · rw [hev.neg_one_pow]; linarith
          · rw [hodd.neg_one_pow]; linarith
        refine le_trans hsign_le ?_
        have hhj_le : (h j : ℚ) ≤ (H : ℚ) := by exact_mod_cast hh_b j
        have hPj_le : (P j : ℚ) ≤ ((r * H) ^ (r * (r - 1) / 2) : ℚ) := by exact_mod_cast hP_le j
        have hxr_le_j : (x (Fin.last r) : ℚ) ≤ (x j : ℚ) := by exact_mod_cast hxr_le j
        have hxr_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) := by exact_mod_cast hx_p (Fin.last r)
        exact div_le_div₀ (by positivity) (mul_le_mul hhj_le hPj_le (by positivity) (by positivity))
          hxr_pos hxr_le_j
      refine le_trans hsum_le ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; exact le_rfl
  -- Combine 1 <= Z <= A + B: either A >= 1/2 or B >= 1/2
  set A_term : ℚ := (W : ℚ) * (a : ℚ) / ((x (Fin.last r) : ℚ) ^ (r + 1))
  set B_term : ℚ := ((r + 1 : ℕ) : ℚ) * (H : ℚ) * ((r * H) ^ (r * (r - 1) / 2) : ℚ) / (x (Fin.last r) : ℚ)
  have hAB : (1 : ℚ) ≤ A_term + B_term := le_trans hZ_ge1 hZ_upper
  have hcase : (1 : ℚ) / 2 ≤ A_term ∨ (1 : ℚ) / 2 ≤ B_term := by
    by_contra hc; push Not at hc; linarith
  rcases hcase with hA | hB
  · -- Case 1: x_r^(r+1) <= 2 * W * a <= 2 * (r*H)^(r*(r+1)/2) * a
    have hxr_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) ^ (r + 1) := by
      have : (0 : ℚ) < (x (Fin.last r) : ℚ) := by exact_mod_cast hx_p (Fin.last r)
      positivity
    have h1 : (x (Fin.last r) : ℚ) ^ (r + 1) ≤ 2 * (W : ℚ) * (a : ℚ) := by
      have := (le_div_iff₀ hxr_pos).mp hA
      linarith
    have hnat1 : (x (Fin.last r)) ^ (r + 1) ≤ 2 * W * a := by exact_mod_cast h1
    exact le_trans hnat1 (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 hW_le))
  · -- Case 2: x_r <= 2*(r+1)*H*(r*H)^(r*(r-1)/2) and x_r^r <= a -> same bound!
    have hxr_pos : (0 : ℚ) < (x (Fin.last r) : ℚ) := by exact_mod_cast hx_p (Fin.last r)
    have h1 : (x (Fin.last r) : ℚ) ≤
        2 * ((r + 1 : ℕ) : ℚ) * (H : ℚ) * ((r * H) ^ (r * (r - 1) / 2) : ℚ) := by
      have := (le_div_iff₀ hxr_pos).mp hB
      linarith
    have hnat1 : x (Fin.last r) ≤ 2 * (r + 1) * H * (r * H) ^ (r * (r - 1) / 2) := by
      exact_mod_cast h1
    have hxr_pow_a : (x (Fin.last r)) ^ r ≤ a :=
      le_trans (Nat.pow_le_pow_left (hx_le_x0 (Fin.last r)) r) hx0_pow
    -- Show (r + 1) * H * (r * H)^(r*(r-1)/2) <= (r * H)^(r*(r+1)/2)
    have hr_le_pow : r + 1 ≤ r ^ r := by
      have h1 : r + 1 ≤ r * r := by nlinarith
      have h2 : r ^ 2 ≤ r ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      calc r + 1 ≤ r * r := h1
        _ = r ^ 2 := (sq r).symm
        _ ≤ r ^ r := h2
    have hH_le_pow : H ≤ H ^ r := le_self_pow₀ hH (by omega)
    have hfac_le : (r + 1) * H ≤ (r * H) ^ r := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul hr_le_pow hH_le_pow
    have hexp_eq : r + r * (r - 1) / 2 = r * (r + 1) / 2 := by
      have h2 : 2 ∣ r * (r - 1) := by
        rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
      have h2' : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
      have hmul : 2 * r + r * (r - 1) = r * (r + 1) := by
        zify [show 1 ≤ r by omega]; ring
      omega
    have hbound : (r + 1) * H * (r * H) ^ (r * (r - 1) / 2) ≤ (r * H) ^ (r * (r + 1) / 2) := by
      calc (r + 1) * H * (r * H) ^ (r * (r - 1) / 2)
          ≤ (r * H) ^ r * (r * H) ^ (r * (r - 1) / 2) := Nat.mul_le_mul_right _ hfac_le
        _ = (r * H) ^ (r + r * (r - 1) / 2) := (pow_add _ _ _).symm
        _ = (r * H) ^ (r * (r + 1) / 2) := by rw [hexp_eq]
    calc (x (Fin.last r)) ^ (r + 1)
        = x (Fin.last r) * (x (Fin.last r)) ^ r := by rw [pow_succ, Nat.mul_comm]
      _ ≤ (2 * (r + 1) * H * (r * H) ^ (r * (r - 1) / 2)) * a := Nat.mul_le_mul hnat1 hxr_pow_a
      _ = 2 * ((r + 1) * H * (r * H) ^ (r * (r - 1) / 2)) * a := by ring
      _ ≤ 2 * (r * H) ^ (r * (r + 1) / 2) * a :=
          Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 hbound)

/-! ### Part 3: Universal Exact Constant-Drop Factorial-GCD Collapse Theorem -/

lemma sum_Icc_factorization_eq_factorial (n p : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k.factorization p) = (Nat.factorial n).factorization p := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (ne_of_gt (Nat.factorial_pos m)), Finsupp.add_apply]

lemma ap_prod_dvd_factorial_mul_of_dvd (u v S M : ℕ) (hcop : Nat.Coprime u v)
    (hpos : ∀ j ≤ S, 0 < u - j * v) (hM : 0 < M)
    (hdvd : ∀ j ≤ S, (u - j * v) ∣ M) :
    (∏ j ∈ Finset.range (S + 1), (u - j * v)) ∣ Nat.factorial S * M := by
  set A := ∏ j ∈ Finset.range (S + 1), (u - j * v)
  set B := Nat.factorial S * M
  have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj =>
    ne_of_gt (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  have hB_ne : B ≠ 0 := mul_ne_zero (ne_of_gt (Nat.factorial_pos S)) (ne_of_gt hM)
  rw [← Nat.factorization_le_iff_dvd hA_ne hB_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpv : p ∣ v
    · -- No term u - j*v is divisible by p
      have hA0 : A.factorization p = 0 := by
        rw [Nat.factorization_prod (fun j hj => ne_of_gt (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))),
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hnotdvd : ¬ p ∣ (u - j * v) := by
          intro hpu
          have hlt : j * v < u := by have := hpos j hjS; omega
          have hueq : u = (u - j * v) + j * v := by omega
          have hpu' : p ∣ u := by rw [hueq]; exact dvd_add hpu (dvd_mul_of_dvd_right hpv j)
          have hpg : p ∣ Nat.gcd u v := Nat.dvd_gcd hpu' hpv
          rw [hcop.gcd_eq_one] at hpg
          exact hp.not_dvd_one hpg
        exact Nat.factorization_eq_zero_of_not_dvd hnotdvd
      rw [hA0]; exact Nat.zero_le _
    · -- Pick j* maximizing (u - j*v).factorization p
      have hne_rng : (Finset.range (S + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
        Finset.exists_max_image (Finset.range (S + 1)) (fun j => (u - j * v).factorization p) hne_rng
      have hjstarS : jstar ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjstar_mem)
      rw [Nat.factorization_prod (fun j hj => ne_of_gt (hpos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))),
        Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ hjstar_mem]
      rw [Nat.factorization_mul (ne_of_gt (Nat.factorial_pos S)) (ne_of_gt hM), Finsupp.add_apply]
      -- First term: (u - jstar * v).factorization p <= M.factorization p
      have hfirst : (u - jstar * v).factorization p ≤ M.factorization p :=
        (Nat.factorization_le_iff_dvd (ne_of_gt (hpos jstar hjstarS)) (ne_of_gt hM)).mpr (hdvd jstar hjstarS) p
      -- Remaining terms: for each j ≠ jstar, (u - j*v).factorization p <= |j - jstar|.factorization p
      have hrest_le : ∀ j ∈ (Finset.range (S + 1)).erase jstar,
          (u - j * v).factorization p ≤ (if j < jstar then jstar - j else j - jstar).factorization p := by
        intro j hj
        have hne : j ≠ jstar := (Finset.mem_erase.mp hj).1
        have hj_mem : j ∈ Finset.range (S + 1) := (Finset.mem_erase.mp hj).2
        have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        set e := (u - j * v).factorization p
        have he_le : e ≤ (u - jstar * v).factorization p := hjstar_max j hj_mem
        have hd1 : p ^ e ∣ (u - j * v) := Nat.ordProj_dvd _ p
        have hd2 : p ^ e ∣ (u - jstar * v) :=
          dvd_trans (Nat.pow_dvd_pow p he_le) (Nat.ordProj_dvd _ p)
        set d := if j < jstar then jstar - j else j - jstar
        have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
        have hd_mul : p ^ e ∣ d * v := by
          have hj_lt : j * v < u := by have := hpos j hjS; omega
          have hjs_lt : jstar * v < u := by have := hpos jstar hjstarS; omega
          dsimp only [d]
          split_ifs with hlt
          · have heq : (u - j * v) = (u - jstar * v) + (jstar - j) * v := by
              have : j * v + (jstar - j) * v = jstar * v := by
                rw [← Nat.add_mul, show j + (jstar - j) = jstar by omega]
              omega
            exact (Nat.dvd_add_right hd2).mp (heq ▸ hd1)
          · have heq : (u - jstar * v) = (u - j * v) + (j - jstar) * v := by
              have : jstar * v + (j - jstar) * v = j * v := by
                rw [← Nat.add_mul, show jstar + (j - jstar) = j by omega]
              omega
            exact (Nat.dvd_add_right hd1).mp (heq ▸ hd2)
        have hcop_pe : Nat.Coprime (p ^ e) v :=
          (hp.coprime_iff_not_dvd.mpr hpv).pow_left e
        have hd_dvd : p ^ e ∣ d := hcop_pe.dvd_of_dvd_mul_right hd_mul
        exact (hp.pow_dvd_iff_le_factorization (ne_of_gt hd_pos)).mp hd_dvd
      -- Sum over j ≠ jstar <= (jstar !).factorization p + ((S - jstar) !).factorization p <= (S !).factorization p
      have hsecond : ∑ j ∈ (Finset.range (S + 1)).erase jstar, (u - j * v).factorization p ≤
          (Nat.factorial S).factorization p := by
        have hsum1 : ∑ j ∈ (Finset.range (S + 1)).erase jstar, (u - j * v).factorization p ≤
            ∑ j ∈ (Finset.range (S + 1)).erase jstar,
              (if j < jstar then jstar - j else j - jstar).factorization p :=
          Finset.sum_le_sum hrest_le
        refine le_trans hsum1 ?_
        rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (S + 1)).erase jstar) (fun j => j < jstar)]
        have hleft : ∑ j ∈ ((Finset.range (S + 1)).erase jstar).filter (fun j => j < jstar),
            (if j < jstar then jstar - j else j - jstar).factorization p =
            (Nat.factorial jstar).factorization p := by
          rw [← sum_Icc_factorization_eq_factorial jstar p]
          refine Finset.sum_bij (fun j _ => jstar - j) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            refine ⟨jstar - k, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
            omega
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            simp [hlt]
        have hright : ∑ j ∈ ((Finset.range (S + 1)).erase jstar).filter (fun j => ¬ j < jstar),
            (if j < jstar then jstar - j else j - jstar).factorization p =
            (Nat.factorial (S - jstar)).factorization p := by
          rw [← sum_Icc_factorization_eq_factorial (S - jstar) p]
          refine Finset.sum_bij (fun j _ => j - jstar) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hj
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hj₁ hj₂
            omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            refine ⟨jstar + k, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
            omega
          · intro j hj
            have hnot := (Finset.mem_filter.mp hj).2
            simp [hnot]
        rw [hleft, hright]
        have hdvd_fac : Nat.factorial jstar * Nat.factorial (S - jstar) ∣ Nat.factorial S :=
          ⟨Nat.choose S jstar, by
            rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hjstarS]⟩
        have hle_fac := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (ne_of_gt (Nat.factorial_pos jstar)) (ne_of_gt (Nat.factorial_pos (S - jstar))))
          (ne_of_gt (Nat.factorial_pos S))).mpr hdvd_fac p
        rw [Nat.factorization_mul (ne_of_gt (Nat.factorial_pos jstar))
          (ne_of_gt (Nat.factorial_pos (S - jstar))), Finsupp.add_apply] at hle_fac
        exact hle_fac
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime A hp]; exact Nat.zero_le _

lemma pierce_const_drop_x_pow_lt (a x0 h S : ℕ) (hS : 1 ≤ S) (hh : 1 ≤ h)
    (hx_pos : ∀ j, j ≤ S → 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x0))
    (hconst : ∀ j, j ≤ S →
      ((fun y => if y = 0 then 0 else a % y)^[j] x0) -
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) = h) :
    ((fun y => if y = 0 then 0 else a % y)^[S] x0) ^ (S + 1) <
      (Nat.gcd x0 h) ^ S * Nat.factorial S * (a + h) := by
  have hx_eq : ∀ j ≤ S, ((fun y => if y = 0 then 0 else a % y)^[j] x0) = x0 - j * h := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_pos := hx_pos j (by omega)
      have hprev := ih (by omega)
      have hsucc := iter_succ_of_pos a x0 j hj_pos
      have hdrop := hconst j (by omega)
      have hmod_lt := Nat.mod_lt a hj_pos
      rw [hsucc]
      have hsub1 : a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) =
          ((fun y => if y = 0 then 0 else a % y)^[j] x0) - h := by omega
      rw [hsub1, hprev, Nat.succ_mul]
      omega
  have hx_dvd : ∀ j ≤ S, (x0 - j * h) ∣ (a + h) := by
    intro j hj
    have hj_pos := hx_pos j hj
    have hxj := hx_eq j hj
    have hdrop := hconst j hj
    have hdm : ((fun y => if y = 0 then 0 else a % y)^[j] x0) *
        (a / ((fun y => if y = 0 then 0 else a % y)^[j] x0)) +
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) = a :=
      Nat.div_add_mod a _
    have hmod_le : a % ((fun y => if y = 0 then 0 else a % y)^[j] x0) ≤
        ((fun y => if y = 0 then 0 else a % y)^[j] x0) := le_of_lt (Nat.mod_lt a hj_pos)
    refine ⟨a / ((fun y => if y = 0 then 0 else a % y)^[j] x0) + 1, ?_⟩
    rw [← hxj, Nat.mul_add, Nat.mul_one]
    omega
  set g := Nat.gcd x0 h
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x0 hh
  set u := x0 / g
  set v := h / g
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgu : g * u = x0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x0 h)
  have hgv : g * v = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right x0 h)
  have hg_dvd_ah : g ∣ (a + h) := dvd_trans (Nat.gcd_dvd_left x0 h) (by simpa using hx_dvd 0 (Nat.zero_le S))
  set M := (a + h) / g
  have hgM : g * M = a + h := Nat.mul_div_cancel' hg_dvd_ah
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_ah) hg_pos
  have hxj_fac : ∀ j ≤ S, x0 - j * h = g * (u - j * v) := by
    intro j _
    rw [Nat.mul_sub_left_distrib, hgu, ← Nat.mul_assoc, Nat.mul_comm g j, Nat.mul_assoc, hgv]
  have hu_pos : ∀ j ≤ S, 0 < u - j * v := by
    intro j hj
    have h1 := hx_pos j hj
    rw [hx_eq j hj, hxj_fac j hj] at h1
    exact Nat.pos_of_mul_pos_left h1
  have hu_dvd : ∀ j ≤ S, (u - j * v) ∣ M := by
    intro j hj
    have h1 := hx_dvd j hj
    rw [hxj_fac j hj, ← hgM] at h1
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
  have hdvd_prod := ap_prod_dvd_factorial_mul_of_dvd u v S M hcop hu_pos hM_pos hu_dvd
  have hle_prod : (∏ j ∈ Finset.range (S + 1), (u - j * v)) ≤ Nat.factorial S * M :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos S) hM_pos) hdvd_prod
  have hprod_mul : ∏ j ∈ Finset.range (S + 1), (x0 - j * h) =
      g ^ (S + 1) * ∏ j ∈ Finset.range (S + 1), (u - j * v) := by
    calc ∏ j ∈ Finset.range (S + 1), (x0 - j * h)
        = ∏ j ∈ Finset.range (S + 1), (g * (u - j * v)) :=
          Finset.prod_congr rfl (fun j hj => hxj_fac j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = (∏ _j ∈ Finset.range (S + 1), g) * ∏ j ∈ Finset.range (S + 1), (u - j * v) :=
          Finset.prod_mul_distrib
      _ = g ^ (S + 1) * ∏ j ∈ Finset.range (S + 1), (u - j * v) := by
          rw [Finset.prod_const, Finset.card_range]
  have hprod_le : ∏ j ∈ Finset.range (S + 1), (x0 - j * h) ≤ g ^ S * Nat.factorial S * (a + h) := by
    calc ∏ j ∈ Finset.range (S + 1), (x0 - j * h)
        = g ^ (S + 1) * ∏ j ∈ Finset.range (S + 1), (u - j * v) := hprod_mul
      _ ≤ g ^ (S + 1) * (Nat.factorial S * M) := Nat.mul_le_mul_left _ hle_prod
      _ = g ^ S * Nat.factorial S * (g * M) := by rw [pow_succ]; ring
      _ = g ^ S * Nat.factorial S * (a + h) := by rw [hgM]
  -- Strict inequality: x_S^(S+1) < prod_{j=0}^S (x0 - j*h) because x_S < x_0 and S >= 1
  have hxS_lt_prod : (x0 - S * h) ^ (S + 1) < ∏ j ∈ Finset.range (S + 1), (x0 - j * h) := by
    have h0_mem : 0 ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ h0_mem, pow_succ']
    have hlt0 : x0 - S * h < x0 - 0 * h := by
      have hposS := hx_pos S (le_refl S)
      rw [hx_eq S (le_refl S)] at hposS
      have : 1 ≤ S * h := Nat.mul_pos hS hh
      omega
    have hrest_ge : (x0 - S * h) ^ S ≤ ∏ j ∈ (Finset.range (S + 1)).erase 0, (x0 - j * h) := by
      have hcard : ((Finset.range (S + 1)).erase 0).card = S := by
        rw [Finset.card_erase_of_mem h0_mem, Finset.card_range]; omega
      calc (x0 - S * h) ^ S
          = ∏ _j ∈ (Finset.range (S + 1)).erase 0, (x0 - S * h) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ (Finset.range (S + 1)).erase 0, (x0 - j * h) :=
            Finset.prod_le_prod' (fun j hj => by
              have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
              exact Nat.sub_le_sub_left (Nat.mul_le_mul_right h hjS) x0)
    have hrest_pos : 0 < ∏ j ∈ (Finset.range (S + 1)).erase 0, (x0 - j * h) :=
      Finset.prod_pos (fun j hj => by
        have hjS : j ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
        rw [← hx_eq j hjS]; exact hx_pos j hjS)
    have hpow_pos : 0 < (x0 - S * h) ^ S := by
      have := hx_pos S (le_refl S); rw [hx_eq S (le_refl S)] at this; positivity
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest_ge) (Nat.mul_lt_mul_of_pos_right hlt0 hrest_pos)
  rw [hx_eq S (le_refl S)]
  exact lt_of_lt_of_le hxS_lt_prod hprod_le

/-! ### Part 4: Arbitrary-(K, W) Window Tiny-Drop Collapse & Halving -/

lemma card_large_drop_K_le (a b K : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) (hK : 1 ≤ K) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
          (((fun y => if y = 0 then 0 else a % y)^[k] b) -
            a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (K * L))).card ≤
      2 * K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
        (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (K * L))
  change S.card ≤ 2 * K * L ^ 2
  by_cases hS0 : S.card = 0
  · omega
  · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    have hxm_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[m] b) :=
      (Finset.mem_filter.mp hm_mem).2.1
    set S' := S.erase m
    have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hm_mem
    have hS'_sub : S' ⊆ Finset.range m := by
      intro k hk
      rw [Finset.mem_erase] at hk
      have hle : k ≤ m := Finset.le_max' S k hk.2
      rw [Finset.mem_range]; omega
    have hKL_ge2 : 2 ≤ K * L := by
      have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2
      omega
    have hprod_le : ∀ n, n ≤ m →
        (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) ≤
          (b : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) ^ ((S' ∩ Finset.range n).card) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hxn_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
          lt_of_lt_of_le hxm_pos (iter_antitone a b n m (by omega))
        have hsucc_eq : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) =
            a % ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
          iter_succ_of_pos a b n hxn_pos
        have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * L)
        have hfac_nn : (0 : ℝ) ≤ 1 - 1 / ((K * L : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K * L)
          rw [sub_nonneg, div_le_one hKL_pos]; exact this
        by_cases hnS : n ∈ S'
        · have hinter : S' ∩ Finset.range (n + 1) = insert n (S' ∩ Finset.range n) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, hxn⟩
              by_cases hxe : x = n
              · exact Or.inl hxe
              · exact Or.inr ⟨hxS, by omega⟩
            · rintro (rfl | ⟨hxS, hxn⟩)
              · exact ⟨hnS, by omega⟩
              · exact ⟨hxS, by omega⟩
          have hnotmem : n ∉ S' ∩ Finset.range n := by simp
          rw [hinter, Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hdrop := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hnS)).2.2
          have hmod_le : a % ((fun y => if y = 0 then 0 else a % y)^[n] b) ≤
              ((fun y => if y = 0 then 0 else a % y)^[n] b) := le_of_lt (Nat.mod_lt a hxn_pos)
          have hdropR : (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) ≤
              ((((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) -
                ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ)) *
                ((K * L : ℕ) : ℝ) := by
            have hsub : ((((fun y => if y = 0 then 0 else a % y)^[n] b) -
                a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) =
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) -
                  ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) :=
              Nat.cast_sub hmod_le
            rw [← hsub]; exact_mod_cast hdrop
          have hstepR : (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ) ≤
              (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                (1 - 1 / ((K * L : ℕ) : ℝ)) := by
            rw [hsucc_eq]
            have h1 : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) *
                ((K * L : ℕ) : ℝ) ≤
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                  (((K * L : ℕ) : ℝ) - 1) := by linarith only [hdropR]
            have hKL_ne : ((K * L : ℕ) : ℝ) ≠ 0 := ne_of_gt hKL_pos
            have h2 : (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                (1 - 1 / ((K * L : ℕ) : ℝ)) =
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                  (((K * L : ℕ) : ℝ) - 1) / ((K * L : ℕ) : ℝ) := by field_simp
            rw [h2, le_div_iff₀ hKL_pos]; exact h1
          calc (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ)
              ≤ (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) *
                  (1 - 1 / ((K * L : ℕ) : ℝ)) := hstepR
            _ ≤ ((b : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) ^ (S' ∩ Finset.range n).card) *
                  (1 - 1 / ((K * L : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hprev hfac_nn
            _ = (b : ℝ) * ((1 - 1 / ((K * L : ℕ) : ℝ)) ^ (S' ∩ Finset.range n).card *
                  (1 - 1 / ((K * L : ℕ) : ℝ))) := by ring
        · have hinter : S' ∩ Finset.range (n + 1) = S' ∩ Finset.range n := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range]
            constructor
            · rintro ⟨hxS, hxn⟩
              have : x ≠ n := fun h => hnS (h ▸ hxS)
              exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxn⟩; exact ⟨hxS, by omega⟩
          rw [hinter]
          have hstepN : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) ≤
              ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
            iter_antitone a b n (n + 1) (by omega)
          exact le_trans (by exact_mod_cast hstepN) hprev
    have hm_bound := hprod_le m (le_refl m)
    rw [Finset.inter_eq_left.mpr hS'_sub] at hm_bound
    have hxm_ge1 : (1 : ℝ) ≤ (((fun y => if y = 0 then 0 else a % y)^[m] b) : ℝ) := by
      exact_mod_cast hxm_pos
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * L)
    have h1_le_exp : 1 - 1 / ((K * L : ℕ) : ℝ) ≤ Real.exp (-(1 / ((K * L : ℕ) : ℝ))) := by
      have h := Real.add_one_le_exp (-(1 / ((K * L : ℕ) : ℝ))); linarith only [h]
    have hfac_nn : (0 : ℝ) ≤ 1 - 1 / ((K * L : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K * L)
      rw [sub_nonneg, div_le_one hKL_pos]; exact this
    have hpow_exp : (1 - 1 / ((K * L : ℕ) : ℝ)) ^ S'.card ≤
        Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by
      calc (1 - 1 / ((K * L : ℕ) : ℝ)) ^ S'.card
          ≤ (Real.exp (-(1 / ((K * L : ℕ) : ℝ)))) ^ S'.card :=
            pow_le_pow_left₀ hfac_nn h1_le_exp S'.card
        _ = Real.exp ((S'.card : ℝ) * (-(1 / ((K * L : ℕ) : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by congr 1; ring
    have hb_lt_a : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have h1_lt : (1 : ℝ) < (a : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) :=
        le_trans hxm_ge1 (le_trans hm_bound (mul_le_mul_of_nonneg_left hpow_exp (le_of_lt hb_pos)))
      have h2 : (b : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) <
          (a : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right hb_lt_a (Real.exp_pos _)
      linarith only [h1, h2]
    have hlog_lt : (S'.card : ℝ) / ((K * L : ℕ) : ℝ) < Real.log (a : ℝ) := by
      have h3 : Real.exp ((S'.card : ℝ) / ((K * L : ℕ) : ℝ)) < (a : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right h1_lt (Real.exp_pos ((S'.card : ℝ) / ((K * L : ℕ) : ℝ)))
        rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
        have hzero : -(S'.card : ℝ) / ((K * L : ℕ) : ℝ) + (S'.card : ℝ) / ((K * L : ℕ) : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one] at hmul; exact hmul
      have h4 := Real.log_lt_log (Real.exp_pos _) h3
      rw [Real.log_exp] at h4; exact h4
    have ha_lt_pow : (a : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hloga_lt : Real.log (a : ℝ) < ((L + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) ha_lt_pow
    have hlog2_lt : Real.log (2 : ℝ) < (7 : ℝ) / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hloga_lt2 : Real.log (a : ℝ) < ((L : ℝ) + 1) * ((7 : ℝ) / 10) := by
      have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hlog2_lt hL1_pos
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hmul hloga_lt; linarith only [hloga_lt, hmul]
    have hS'_lt : (S'.card : ℝ) < ((K * L : ℕ) : ℝ) * (((L : ℝ) + 1) * ((7 : ℝ) / 10)) := by
      have h2 := (div_lt_iff₀ hKL_pos).mp (lt_trans hlog_lt hloga_lt2)
      linarith only [h2]
    have hfinalR : (S.card : ℝ) ≤ (2 * K * L ^ 2 : ℕ) := by
      have hS_eq : (S.card : ℝ) = (S'.card : ℝ) + 1 := by exact_mod_cast hS'_card.symm
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      push_cast at hS'_lt ⊢
      nlinarith
    exact_mod_cast hfinalR

lemma iter_pos_add_le_b (a b n : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[n] b) + n ≤ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
      lt_of_lt_of_le hpos (iter_antitone a b n (n + 1) (by omega))
    have hlt := iter_strict_dec_of_pos a b n (n + 1) (by omega) hpos
    have := ih hp
    omega

lemma card_bad_drop_W_le (a b K W : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) (hK : 1 ≤ K) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
          a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))).card ≤ 2 * W * K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL1 : 1 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2; omega
  let Sbad := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
        a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
  let Slarge := (Finset.range b).filter (fun e =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[e] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[e] b) ≤
        (((fun y => if y = 0 then 0 else a % y)^[e] b) -
          a % ((fun y => if y = 0 then 0 else a % y)^[e] b)) * (K * L))
  change Sbad.card ≤ 2 * W * K * L ^ 2
  have hsub : Sbad ⊆ (Finset.range W).biUnion (fun j => Slarge.image (fun e => e - j)) := by
    intro k hk
    simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxk_pos, hnot⟩
    push Not at hnot
    obtain ⟨j0, hj0W, hj0_fail⟩ := hnot
    have hex_good : ∃ j < W, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ≤
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
            a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) := by
      by_cases hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j0] b)
      · exact ⟨j0, hj0W, hpos, hj0_fail⟩
      · have hex_last : ∀ n, ((fun y => if y = 0 then 0 else a % y)^[k + n] b) = 0 →
            ∃ j < n, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
              ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) = 0 := by
          intro n
          induction n with
          | zero => intro h0; simp at h0; omega
          | succ n ihn =>
            intro h0
            by_cases hprev : ((fun y => if y = 0 then 0 else a % y)^[k + n] b) = 0
            · obtain ⟨j, hjn, hp, hz⟩ := ihn hprev; exact ⟨j, by omega, hp, hz⟩
            · exact ⟨n, by omega, by omega, h0⟩
        obtain ⟨j, hjj0, hjp, hjz⟩ := hex_last j0 (by omega)
        have hmod0 : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by
          rw [← iter_succ_of_pos a b (k + j) hjp]; exact hjz
        refine ⟨j, by omega, hjp, ?_⟩
        rw [hmod0, Nat.sub_zero]
        exact Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨j, hjW, hjp, hjfail⟩ := hex_good
    have hkj_lt_b : k + j < b := by have := iter_pos_add_le_b a b (k + j) hjp; omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hjW, Finset.mem_image.mpr ⟨k + j, ?_, by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj_lt_b, hjp, hjfail⟩
  calc Sbad.card
      ≤ ((Finset.range W).biUnion (fun j => Slarge.image (fun e => e - j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range W, (Slarge.image (fun e => e - j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range W, Slarge.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = W * Slarge.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ W * (2 * K * L ^ 2) := Nat.mul_le_mul_left W (card_large_drop_K_le a b K ha hb1 hba hK)
    _ = 2 * W * K * L ^ 2 := by ring

lemma pierce_window_x_lt_two (a b k N M : ℕ)
    (hMN : 2 * N ≤ M) (hM2 : 2 ≤ M)
    (hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (hwin : ∀ j < N, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
      a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M <
      ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :
    ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) <
        2 * ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
  have hind : ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
      (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M ≤
        j * ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      (1 ≤ j → (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M <
        j * ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by
    intro j
    induction j with
    | zero => intro _; simp [hxk_pos]
    | succ j ih =>
      intro hjN
      obtain ⟨hj_pos, hj_le, _⟩ := ih (by omega)
      have hstep := hwin j (by omega)
      have hmod_pos : 0 < a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        by_contra h0
        have heq0 : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
        rw [heq0, Nat.sub_zero] at hstep
        have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) * 1 ≤
            ((fun y => if y = 0 then 0 else a % y)^[k + j] b) * M :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hsucc : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) =
          a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]
        exact iter_succ_of_pos a b (k + j) hj_pos
      have hanti1 := iter_antitone a b k (k + j) (by omega)
      have hanti2 := iter_antitone a b (k + j) (k + (j + 1)) (by omega)
      have hlt_k : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M <
          ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        rw [hsucc]; exact lt_of_lt_of_le hstep hanti1
      have hsum_eq : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M =
          (((fun y => if y = 0 then 0 else a % y)^[k] b) -
            ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M +
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
            ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M := by
        rw [← Nat.add_mul]; congr 1; omega
      have hstrict : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b)) * M <
          (j + 1) * ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        rw [hsum_eq, Nat.succ_mul]; omega
      exact ⟨by rw [hsucc]; exact hmod_pos, le_of_lt hstrict, fun _ => hstrict⟩
  intro j hjN
  obtain ⟨hjp, _, hj_lt⟩ := hind j hjN
  refine ⟨hjp, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp; omega
  · have hlt := hj_lt (by omega)
    have hle1 : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (2 * N) ≤
        (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M :=
      Nat.mul_le_mul_left _ hMN
    have hle2 : j * ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
        N * ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
      Nat.mul_le_mul_right _ hjN
    have hltN : (2 * (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b))) * N <
        ((fun y => if y = 0 then 0 else a % y)^[k] b) * N := by
      have h1 : (((fun y => if y = 0 then 0 else a % y)^[k] b) -
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (2 * N) <
          N * ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt hle2)
      nlinarith
    have h2sub : 2 * (((fun y => if y = 0 then 0 else a % y)^[k] b) -
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) <
        ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
      Nat.lt_of_mul_lt_mul_right hltN
    have hanti := iter_antitone a b k (k + j) (by omega)
    omega

/-! ### Part 5: Crossing Bounds, Acyclic Exit-Charging, and Assembly -/

lemma card_cross_pow_le_one (a b p T : ℕ) :
    ((Finset.range b).filter (fun k =>
      T < ((fun y => if y = 0 then 0 else a % y)^[k] b) ^ p ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ^ p ≤ T)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
        ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) :=
      iter_antitone a b (i + 1) j (by omega)
    have hpow := Nat.pow_le_pow_left hle p
    omega
  · have hle : ((fun y => if y = 0 then 0 else a % y)^[i] b) ≤
        ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) :=
      iter_antitone a b (j + 1) i (by omega)
    have hpow := Nat.pow_le_pow_left hle p
    omega

lemma card_cross_val_le_one (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      V < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ≤ V)).card ≤ 1 := by
  have h := card_cross_pow_le_one a b 1 V
  simpa only [pow_one] using h

lemma exists_first_not_mem (S : Finset ℕ) (k N : ℕ) (hk : k ∈ S)
    (hnot : ∃ j ≤ N, k + j ∉ S) :
    ∃ j ≤ N, 1 ≤ j ∧ k + j ∉ S ∧ ∀ i < j, k + i ∈ S := by
  induction N with
  | zero =>
    obtain ⟨j, hj0, hjn⟩ := hnot
    have : j = 0 := by omega
    subst this; simp at hjn; exact (hjn hk).elim
  | succ N ih =>
    by_cases hprev : ∃ j ≤ N, k + j ∉ S
    · obtain ⟨j, hjN, hj1, hjn, hall⟩ := ih hprev
      exact ⟨j, by omega, hj1, hjn, hall⟩
    · push Not at hprev
      obtain ⟨j, hjS, hjn⟩ := hnot
      have hj_eq : j = N + 1 := by
        by_contra hne; exact hjn (hprev j (by omega))
      subst hj_eq
      exact ⟨N + 1, le_refl _, by omega, hjn, fun i hi => hprev i (by omega)⟩

lemma exists_cross_pow_in_window (a b k t p T : ℕ)
    (hhi : T < ((fun y => if y = 0 then 0 else a % y)^[k] b) ^ p)
    (hlo : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ^ p ≤ T) :
    ∃ i < t, T < ((fun y => if y = 0 then 0 else a % y)^[k + i] b) ^ p ∧
      ((fun y => if y = 0 then 0 else a % y)^[k + i + 1] b) ^ p ≤ T := by
  induction t with
  | zero => simp at hlo; omega
  | succ t ih =>
    by_cases hmid : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ^ p ≤ T
    · obtain ⟨i, hit, h1, h2⟩ := ih hmid
      exact ⟨i, by omega, h1, h2⟩
    · refine ⟨t, by omega, by omega, ?_⟩
      simpa [Nat.add_assoc] using hlo

lemma elim_plat_pass (a b R S H K W W0 : ℕ)
    (ha : 4 ≤ a) (hS : 1 ≤ S) (hH : 1 ≤ H) (_hK : 1 ≤ K)
    (hK_big : R + S + 4 ≤ K) (hW_big : W0 + R + S + 2 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    let passDiv := fun k => ∀ r < R, 3 ≤ r →
      a < (iter k) ^ (r + 1) → (iter k) ^ r ≤ a →
      (iter k) ^ (r + 1) < 2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a
    let GoodH1 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
        (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
        passDiv k)
    let BadPlatPass := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) = iter k - a % iter k ∧
        passDiv k ∧
        2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
          (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
    BadPlatPass.card ≤ S * GoodH1.card + S * (R + 1) := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL_ge : 2 * S ≤ K * L := by
    have : (R + S + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_big hL2
    omega
  have hKL2 : 2 ≤ K * L := by omega
  let passDiv : ℕ → Prop := fun k => ∀ r < R, 3 ≤ r →
    a < (iter k) ^ (r + 1) → (iter k) ^ r ≤ a →
    (iter k) ^ (r + 1) < 2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a
  let GoodH1 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      passDiv k)
  let BadPlatPass := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      passDiv k ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
        (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
  let CrossL := (Finset.range b).filter (fun c => L ^ 2 < iter c ∧ iter (c + 1) ≤ L ^ 2)
  let CrossBand : ℕ → Finset ℕ := fun r =>
    (Finset.range b).filter (fun c => a < (iter c) ^ r ∧ (iter (c + 1)) ^ r ≤ a)
  change BadPlatPass.card ≤ S * GoodH1.card + S * (R + 1)
  have hsub : BadPlatPass ⊆
      ((Finset.range S).biUnion (fun j => GoodH1.image (fun m => m - j))) ∪
      ((Finset.range S).biUnion (fun i => CrossL.image (fun c => c - i))) ∪
      ((Finset.range S).biUnion (fun i =>
        (Finset.range R).biUnion (fun r => (CrossBand r).image (fun c => c - i)))) := by
    intro k hk
    simp only [BadPlatPass, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hwin, hHlt, hceq, hpass, hfail_gcd⟩
    set h := iter k - a % iter k
    have hh1 : 1 ≤ h := by omega
    have hxk_pos : 0 < iter k := by omega
    have hwinS := pierce_window_x_lt_two a b k S (K * L) hKL_ge hKL2 hxk_pos
      (fun j hj => hwin j (by omega))
    -- Not all j <= S can have drop equal to h
    have hex_neq : ∃ t ≤ S, iter (k + t) - a % iter (k + t) ≠ h := by
      by_contra hall
      push Not at hall
      have hpos' : ∀ j ≤ S, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
        intro j hj
        rw [← iter_add a b k j]
        exact (hwinS j hj).1
      have hconst' : ∀ j ≤ S,
          ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) -
            a % ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) = h := by
        intro j hj
        rw [← iter_add a b k j]
        exact hall j hj
      have hbound := pierce_const_drop_x_pow_lt a (iter k) h S hS hh1 hpos' hconst'
      rw [← iter_add a b k S] at hbound
      have hhalf : iter k < 2 * iter (k + S) := (hwinS S (le_refl S)).2
      have hpow_lt : (iter k) ^ (S + 1) < (2 * iter (k + S)) ^ (S + 1) :=
        Nat.pow_lt_pow_left hhalf (by omega)
      rw [Nat.mul_pow] at hpow_lt
      have hmul_lt : 2 ^ (S + 1) * (iter (k + S)) ^ (S + 1) <
          2 ^ (S + 1) * ((Nat.gcd (iter k) h) ^ S * Nat.factorial S * (a + h)) :=
        Nat.mul_lt_mul_of_pos_left hbound (by positivity)
      have hfinal_lt : (iter k) ^ (S + 1) <
          2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) h) ^ S * (a + h) := by
        have hrew : 2 ^ (S + 1) * ((Nat.gcd (iter k) h) ^ S * Nat.factorial S * (a + h)) =
            2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) h) ^ S * (a + h) := by ring
        rw [← hrew]; exact lt_trans hpow_lt hmul_lt
      omega
    -- Take the first t <= S with drop != h
    let Ssame := (Finset.range (k + S + 1)).filter (fun n => iter n - a % iter n = h)
    have hk_in : k ∈ Ssame := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    have hnot_in : ∃ t ≤ S, k + t ∉ Ssame := by
      obtain ⟨t, htS, htne⟩ := hex_neq
      exact ⟨t, htS, fun hm => htne (Finset.mem_filter.mp hm).2⟩
    obtain ⟨t, htS, ht1, ht_not, hall_in⟩ := exists_first_not_mem Ssame k S hk_in hnot_in
    -- Note t >= 2 because k + 1 has drop = h
    have ht2 : 2 ≤ t := by
      by_contra hlt2
      have ht_eq1 : t = 1 := by omega
      subst ht_eq1
      apply ht_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : iter (k + 1) = a % iter k := iter_succ_of_pos a b k hxk_pos
      rw [h1]; exact hceq
    set j := t - 1
    have hjS : j < S := by omega
    set m := k + j
    have hm_pos : 0 < iter m := (hwinS j (by omega)).1
    have hm_lt_b : m < b := by have hle : iter m + m ≤ b := iter_pos_add_le_b a b m hm_pos; omega
    have hm_drop : iter m - a % iter m = h := (Finset.mem_filter.mp (hall_in j (by omega))).2
    have hm_next_ne : a % iter m - a % (a % iter m) ≠ iter m - a % iter m := by
      have hsucc : iter (m + 1) = a % iter m := iter_succ_of_pos a b m hm_pos
      have hm1_eq : m + 1 = k + t := by omega
      rw [hm_drop, ← hsucc, hm1_eq]
      intro heq
      exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
    -- Split into the 3 cases at m
    by_cases hmL : iter m ≤ L ^ 2
    · -- Case (i): crossed L^2 between k and m
      have hcr := exists_cross_pow_in_window a b k j 1 (L ^ 2) (by simpa using hxL) (by simpa using hmL)
      obtain ⟨i, hij, h1, h2⟩ := hcr
      simp only [pow_one] at h1 h2
      have hki_pos : 0 < iter (k + i) := (hwinS i (by omega)).1
      have hki_lt_b : k + i < b := by
        have hle : iter (k + i) + (k + i) ≤ b := iter_pos_add_le_b a b (k + i) hki_pos; omega
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + i, ?_, by omega⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki_lt_b, h1, h2⟩
    · push Not at hmL
      by_cases hmpass : passDiv m
      · -- Case (iii): m ∈ GoodH1!
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr hjS, Finset.mem_image.mpr ⟨m, ?_, by omega⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, ?_, ?_, ?_, hm_next_ne, hmpass⟩
        · exact le_trans (Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) 3) hx3
        · intro i hiW0
          have heq : m + i = k + (j + i) := by omega
          rw [heq]; exact hwin (j + i) (by omega)
        · rw [hm_drop]; exact hHlt
      · -- Case (ii): ¬ passDiv m -> must have crossed a^(1/r) between k and m!
        simp only [passDiv] at hmpass
        push Not at hmpass
        obtain ⟨r, hrR, hr3, hm_hi, hm_lo, hm_fail⟩ := hmpass
        have hk_gt_ar : a < (iter k) ^ r := by
          by_contra hkle
          push Not at hkle
          have hk_hi : a < (iter k) ^ (r + 1) :=
            lt_of_lt_of_le hm_hi (Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) (r + 1))
          have hk_pass := hpass r hrR hr3 hk_hi hkle
          rw [hm_drop] at hm_fail
          dsimp only [h] at hm_fail
          have hmk_pow : (iter m) ^ (r + 1) ≤ (iter k) ^ (r + 1) :=
            Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) (r + 1)
          omega
        obtain ⟨i, hij, h1, h2⟩ := exists_cross_pow_in_window a b k j r a hk_gt_ar hm_lo
        have hki_pos : 0 < iter (k + i) := (hwinS i (by omega)).1
        have hki_lt_b : k + i < b := by
          have hle : iter (k + i) + (k + i) ≤ b := iter_pos_add_le_b a b (k + i) hki_pos; omega
        refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrR, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨k + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hki_lt_b, h1, h2⟩, by omega⟩
  -- Sum cardinalities of the 3 unions
  have h1 : ((Finset.range S).biUnion (fun j => GoodH1.image (fun m => m - j))).card ≤ S * GoodH1.card := by
    calc ((Finset.range S).biUnion (fun j => GoodH1.image (fun m => m - j))).card
        ≤ ∑ j ∈ Finset.range S, (GoodH1.image (fun m => m - j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range S, GoodH1.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = S * GoodH1.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ((Finset.range S).biUnion (fun i => CrossL.image (fun c => c - i))).card ≤ S := by
    calc ((Finset.range S).biUnion (fun i => CrossL.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range S, (CrossL.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range S, CrossL.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range S, 1 := Finset.sum_le_sum (fun _ _ => card_cross_val_le_one a b (L ^ 2))
      _ = S := by simp
  have h3 : ((Finset.range S).biUnion (fun i =>
      (Finset.range R).biUnion (fun r => (CrossBand r).image (fun c => c - i)))).card ≤ S * R := by
    calc ((Finset.range S).biUnion (fun i =>
          (Finset.range R).biUnion (fun r => (CrossBand r).image (fun c => c - i)))).card
        ≤ ∑ i ∈ Finset.range S, ((Finset.range R).biUnion (fun r => (CrossBand r).image (fun c => c - i))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range S, R := Finset.sum_le_sum (fun i _ => by
          calc ((Finset.range R).biUnion (fun r => (CrossBand r).image (fun c => c - i))).card
              ≤ ∑ r ∈ Finset.range R, ((CrossBand r).image (fun c => c - i)).card := Finset.card_biUnion_le
            _ ≤ ∑ r ∈ Finset.range R, (CrossBand r).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _r ∈ Finset.range R, 1 := Finset.sum_le_sum (fun r _ => card_cross_pow_le_one a b r a)
            _ = R := by simp)
      _ = S * R := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have htot := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)) h3))
  linarith

lemma elim_band_divdiff (a b r R S H K W W0 : ℕ)
    (ha : 4 ≤ a) (hr3 : 3 ≤ r) (hrR : r < R) (_hS : 1 ≤ S) (hH : 1 ≤ H) (_hK : 1 ≤ K)
    (hK_big : R + S + 4 ≤ K) (hW_big : W0 + R + S + 2 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    let Tr := 2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) * a
    let passDiv := fun k => ∀ r' < R, 3 ≤ r' →
      a < (iter k) ^ (r' + 1) → (iter k) ^ r' ≤ a →
      (iter k) ^ (r' + 1) < 2 ^ (r' + 2) * (r' * (iter k - a % iter k)) ^ (r' * (r' + 1) / 2) * a
    let GoodH1 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
        (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
        passDiv k)
    let GoodH2 := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
        (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) = iter k - a % iter k ∧
        (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
          (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k)))
    let BadPlatPass := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) = iter k - a % iter k ∧
        passDiv k ∧
        2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
          (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
    let BadWin := (Finset.range b).filter (fun k =>
      0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
    let Br := (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧ Tr < (iter k) ^ (r + 1) ∧ (iter k) ^ r ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a ≤ (iter k) ^ (r + 1))
    Br.card ≤ r * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2) := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  set Tr := 2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) * a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL_ge : 2 * r ≤ K * L := by
    have : (R + S + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_big hL2
    omega
  have hKL2 : 2 ≤ K * L := by omega
  have ha_le_Tr : a ≤ Tr := by
    have h1 : 1 ≤ 2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc a = 1 * a := (one_mul a).symm
      _ ≤ 2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) * a := Nat.mul_le_mul_right a h1
  let passDiv : ℕ → Prop := fun k => ∀ r' < R, 3 ≤ r' →
    a < (iter k) ^ (r' + 1) → (iter k) ^ r' ≤ a →
    (iter k) ^ (r' + 1) < 2 ^ (r' + 2) * (r' * (iter k - a % iter k)) ^ (r' * (r' + 1) / 2) * a
  let GoodH1 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      passDiv k)
  let GoodH2 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
        (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k)))
  let BadPlatPass := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      passDiv k ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
        (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
  let BadWin := (Finset.range b).filter (fun k =>
    0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
  let Br := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ Tr < (iter k) ^ (r + 1) ∧ (iter k) ^ r ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a ≤ (iter k) ^ (r + 1))
  let CrossL := (Finset.range b).filter (fun c => L ^ 2 < iter c ∧ iter (c + 1) ≤ L ^ 2)
  let CrossT := (Finset.range b).filter (fun c => Tr < (iter c) ^ (r + 1) ∧ (iter (c + 1)) ^ (r + 1) ≤ Tr)
  let ExitSet := GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin
  change Br.card ≤ r * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2)
  have hsub : Br ⊆
      ((Finset.Icc 1 r).biUnion (fun j => ExitSet.image (fun m => m - j))) ∪
      ((Finset.range r).biUnion (fun i => CrossL.image (fun c => c - i))) ∪
      ((Finset.range r).biUnion (fun i => CrossT.image (fun c => c - i))) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    rcases hk'.2 with ⟨hxL, hxTr, hxr, hwin, hfail⟩
    have hxk_pos : 0 < iter k := by omega
    have hwinr := pierce_window_x_lt_two a b k r (K * L) hKL_ge hKL2 hxk_pos
      (fun j hj => hwin j (by omega))
    -- No r + 1 consecutive steps can all lie in Br!
    have hex_not : ∃ j ≤ r, k + j ∉ Br := by
      by_contra hall
      push Not at hall
      have hne_rng : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
        Finset.exists_max_image (Finset.range (r + 1)) (fun j => iter (k + j) - a % iter (k + j)) hne_rng
      have hjstar_le : jstar ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjstar_mem)
      set Hmax := iter (k + jstar) - a % iter (k + jstar)
      have hHmax_pos : 1 ≤ Hmax := by
        have hpos_js : 0 < iter (k + jstar) := (hwinr jstar hjstar_le).1
        have hmod_lt : a % iter (k + jstar) < iter (k + jstar) := Nat.mod_lt a hpos_js
        omega
      have hpos' : ∀ j ≤ r, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
        intro j hj; rw [← iter_add a b k j]; exact (hwinr j hj).1
      have hhle' : ∀ j ≤ r,
          ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) -
            a % ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) ≤ Hmax := by
        intro j hj; rw [← iter_add a b k j]
        exact hjstar_max j (Finset.mem_range.mpr (by omega))
      have hdivdiff_raw := pierce_low_divdiff_x_pow_le a (iter k) r Hmax hr3 hHmax_pos hxr hpos' hhle'
      have hdivdiff : (iter (k + r)) ^ (r + 1) ≤ 2 * (r * Hmax) ^ (r * (r + 1) / 2) * a := by
        have hiter_eq : ((fun y => if y = 0 then 0 else a % y)^[r] (iter k)) = iter (k + r) :=
          (iter_add a b k r).symm
        rw [hiter_eq] at hdivdiff_raw
        exact hdivdiff_raw
      have hhalf : iter k < 2 * iter (k + r) := (hwinr r (le_refl r)).2
      have hpow_lt : (iter k) ^ (r + 1) < (2 * iter (k + r)) ^ (r + 1) :=
        Nat.pow_lt_pow_left hhalf (by omega)
      rw [Nat.mul_pow] at hpow_lt
      have hmul_le : 2 ^ (r + 1) * (iter (k + r)) ^ (r + 1) ≤
          2 ^ (r + 2) * (r * Hmax) ^ (r * (r + 1) / 2) * a := by
        have h1 := Nat.mul_le_mul_left (2 ^ (r + 1)) hdivdiff
        have h2 : 2 ^ (r + 1) * (2 * (r * Hmax) ^ (r * (r + 1) / 2) * a) =
            2 ^ (r + 2) * (r * Hmax) ^ (r * (r + 1) / 2) * a := by
          rw [pow_succ]; ring
        omega
      have hjs_fail : 2 ^ (r + 2) * (r * Hmax) ^ (r * (r + 1) / 2) * a ≤ (iter (k + jstar)) ^ (r + 1) :=
        (Finset.mem_filter.mp (hall jstar hjstar_le)).2.2.2.2.2
      have hjs_le_k : (iter (k + jstar)) ^ (r + 1) ≤ (iter k) ^ (r + 1) :=
        Nat.pow_le_pow_left (iter_antitone a b k (k + jstar) (by omega)) (r + 1)
      omega
    obtain ⟨j, hjr, hj1, hm_not, hall_in⟩ := exists_first_not_mem Br k r hk hex_not
    set m := k + j
    have hm_pos : 0 < iter m := (hwinr j hjr).1
    have hm_lt_b : m < b := by have hle : iter m + m ≤ b := iter_pos_add_le_b a b m hm_pos; omega
    have hprev_in : k + (j - 1) ∈ Br := hall_in (j - 1) (by omega)
    have hprev_eq : (k + (j - 1)) + 1 = m := by omega
    have hprev' := Finset.mem_filter.mp hprev_in
    have hmr : (iter m) ^ r ≤ a :=
      le_trans (Nat.pow_le_pow_left (iter_antitone a b k m (by omega)) r) hxr
    -- Check why m ∉ Br
    by_cases hmL : iter m ≤ L ^ 2
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + (j - 1), ?_, by omega⟩⟩
      exact Finset.mem_filter.mpr ⟨hprev'.1, hprev'.2.1, hprev_eq ▸ hmL⟩
    · push Not at hmL
      by_cases hmTr : (iter m) ^ (r + 1) ≤ Tr
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨j - 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + (j - 1), ?_, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨hprev'.1, hprev'.2.2.1, hprev_eq ▸ hmTr⟩
      · push Not at hmTr
        by_cases hmWin : ∀ i < W, (iter (m + i) - a % iter (m + i)) * (K * L) < iter (m + i)
        · -- Then m MUST satisfy the divided-difference inequality!
          have hm_lt_div : (iter m) ^ (r + 1) <
              2 ^ (r + 2) * (r * (iter m - a % iter m)) ^ (r * (r + 1) / 2) * a := by
            by_contra hge
            push Not at hge
            exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hmTr, hmr, hmWin, hge⟩)
          -- This forces H < iter m - a % iter m!
          have hm_Hlt : H < iter m - a % iter m := by
            by_contra hle
            push Not at hle
            have hpow_le : (r * (iter m - a % iter m)) ^ (r * (r + 1) / 2) ≤
                (r * H) ^ (r * (r + 1) / 2) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left r hle) _
            have hT_ge : 2 ^ (r + 2) * (r * (iter m - a % iter m)) ^ (r * (r + 1) / 2) * a ≤ Tr :=
              Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ hpow_le)
            omega
          -- Also (iter m)^3 <= a and passDiv m holds!
          have hm3 : (iter m) ^ 3 ≤ a :=
            le_trans (Nat.pow_le_pow_right hm_pos hr3) hmr
          have hm_pass : passDiv m := by
            intro r' hr'R hr'3 hhi' hlo'
            have hr'_eq : r' = r := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (iter m) ^ (r' + 1) ≤ (iter m) ^ r := Nat.pow_le_pow_right hm_pos (by omega)
                omega
              · have : (iter m) ^ (r + 1) ≤ (iter m) ^ r' := Nat.pow_le_pow_right hm_pos (by omega)
                omega
            subst hr'_eq; exact hm_lt_div
          have hmWin0 : ∀ i < W0, (iter (m + i) - a % iter (m + i)) * (K * L) < iter (m + i) :=
            fun i hi => hmWin i (by omega)
          -- Thus m ∈ GoodH1 ∪ GoodH2 ∪ BadPlatPass ⊆ ExitSet
          have hm_exit : m ∈ ExitSet := by
            by_cases hneq : a % iter m - a % (a % iter m) ≠ iter m - a % iter m
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, hmWin0, hm_Hlt, hneq, hm_pass⟩)))
            · push Not at hneq
              by_cases hgcd : (iter m) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
                  (Nat.gcd (iter m) (iter m - a % iter m)) ^ S * (a + (iter m - a % iter m))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, hmWin0, hm_Hlt, hneq, hgcd⟩)))
              · push Not at hgcd
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hmL, hm3, hmWin, hm_Hlt, hneq, hm_pass, hgcd⟩))
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, Finset.mem_image.mpr ⟨m, hm_exit, by omega⟩⟩
        · -- m fails window -> m ∈ BadWin ⊆ ExitSet
          have hm_exit : m ∈ ExitSet :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hm_pos, hmWin⟩)
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, Finset.mem_image.mpr ⟨m, hm_exit, by omega⟩⟩
  have h1 : ((Finset.Icc 1 r).biUnion (fun j => ExitSet.image (fun m => m - j))).card ≤ r * ExitSet.card := by
    calc ((Finset.Icc 1 r).biUnion (fun j => ExitSet.image (fun m => m - j))).card
        ≤ ∑ j ∈ Finset.Icc 1 r, (ExitSet.image (fun m => m - j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc 1 r, ExitSet.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (Finset.Icc 1 r).card * ExitSet.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = r * ExitSet.card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hExit : ExitSet.card ≤ GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card := by
    dsimp only [ExitSet]
    have ha1 := Finset.card_union_le (GoodH1 ∪ GoodH2 ∪ BadPlatPass) BadWin
    have ha2 := Finset.card_union_le (GoodH1 ∪ GoodH2) BadPlatPass
    have ha3 := Finset.card_union_le GoodH1 GoodH2
    omega
  have h2 : ((Finset.range r).biUnion (fun i => CrossL.image (fun c => c - i))).card ≤ r := by
    calc ((Finset.range r).biUnion (fun i => CrossL.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range r, (CrossL.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range r, CrossL.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range r, 1 := Finset.sum_le_sum (fun _ _ => card_cross_val_le_one a b (L ^ 2))
      _ = r := by simp
  have h3 : ((Finset.range r).biUnion (fun i => CrossT.image (fun c => c - i))).card ≤ r := by
    calc ((Finset.range r).biUnion (fun i => CrossT.image (fun c => c - i))).card
        ≤ ∑ i ∈ Finset.range r, (CrossT.image (fun c => c - i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range r, CrossT.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _i ∈ Finset.range r, 1 := Finset.sum_le_sum (fun _ _ => card_cross_pow_le_one a b (r + 1) Tr)
      _ = r := by simp
  have htot := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)) h3))
  have h1' : r * ExitSet.card ≤ r * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card) :=
    Nat.mul_le_mul_left r hExit
  linarith

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H1_R1.H2 := by
  rintro ⟨R, hR4, H1_val, hH1, K1, hK1, W1, hW1, C1, hC1⟩
  rintro ⟨S, hS1, H2_val, hH2, K2, hK2, W2, hW2, C2, hC2⟩
  set H := max H1_val H2_val
  have hH_ge1 : 1 ≤ H := le_trans hH1 (le_max_left _ _)
  set W0 := max W1 W2
  set K := max (max K1 K2) (R + S + 4)
  have hK_ge1 : 1 ≤ K := le_trans hK1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hK_big : R + S + 4 ≤ K := le_max_right _ _
  set W := W0 + R + S + 2
  set C_plat := S * C1 + S * (R + 1)
  set C_win := 2 * W * K
  set C_band := R * (C1 + C2 + C_plat + C_win + 2)
  refine ⟨H, hH_ge1, C1 + C2 + C_plat + C_win + R * C_band, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq_ge1 : 1 ≤ L ^ 2 := by nlinarith
  let passDiv : ℕ → Prop := fun k => ∀ r < R, 3 ≤ r →
    a < (iter k) ^ (r + 1) → (iter k) ^ r ≤ a →
    (iter k) ^ (r + 1) < 2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a
  let Target := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧ (iter k - a % iter k) * L < iter k ∧
      (a % iter k - a % (a % iter k)) * L < a % iter k ∧ H < iter k - a % iter k)
  let GoodH1 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      passDiv k)
  let GoodH2 := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
        (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k)))
  let BadPlatPass := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) = iter k - a % iter k ∧
      passDiv k ∧
      2 ^ (S + 1) * Nat.factorial S * (Nat.gcd (iter k) (iter k - a % iter k)) ^ S *
        (a + (iter k - a % iter k)) ≤ (iter k) ^ (S + 1))
  let BadWin := (Finset.range b).filter (fun k =>
    0 < iter k ∧ ¬ (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)))
  let BandBad : ℕ → Finset ℕ := fun r =>
    (Finset.range b).filter (fun k =>
      L ^ 2 < iter k ∧
        2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) * a < (iter k) ^ (r + 1) ∧
        (iter k) ^ r ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a ≤ (iter k) ^ (r + 1))
  change Target.card ≤ (C1 + C2 + C_plat + C_win + R * C_band) * L ^ 2
  -- Monotonicity bounds for GoodH1 and GoodH2
  have hGoodH1_le : GoodH1.card ≤ C1 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
    intro k hk
    simp only [GoodH1, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hwin, hHlt, hne, hpass⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, ?_, ?_, hne, hpass⟩
    · intro j hjW1
      have h1 := hwin j (lt_of_lt_of_le hjW1 (le_max_left W1 W2))
      have hK1_le : K1 * L ≤ K * L :=
        Nat.mul_le_mul_right L (le_trans (le_max_left K1 K2) (le_max_left _ _))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hK1_le) h1
    · exact lt_of_le_of_lt (le_max_left H1_val H2_val) hHlt
  have hGoodH2_le : GoodH2.card ≤ C2 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
    intro k hk
    simp only [GoodH2, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hwin, hHlt, heq, hgcd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, ?_, ?_, heq, hgcd⟩
    · intro j hjW2
      have h1 := hwin j (lt_of_lt_of_le hjW2 (le_max_right W1 W2))
      have hK2_le : K2 * L ≤ K * L :=
        Nat.mul_le_mul_right L (le_trans (le_max_right K1 K2) (le_max_left _ _))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hK2_le) h1
    · exact lt_of_le_of_lt (le_max_right H1_val H2_val) hHlt
  have hBadWin_le : BadWin.card ≤ C_win * L ^ 2 := by
    have h := card_bad_drop_W_le a b K W ha hb1 hba hK_ge1
    simpa [BadWin, C_win, iter, L, Nat.mul_assoc] using h
  have hBadPlat_le : BadPlatPass.card ≤ C_plat * L ^ 2 := by
    have h1 := elim_plat_pass a b R S H K W W0 ha hS1 hH_ge1 hK_ge1 hK_big (le_refl W)
    have h2 : S * GoodH1.card ≤ S * (C1 * L ^ 2) := Nat.mul_le_mul_left S hGoodH1_le
    have h3 : S * (R + 1) ≤ S * (R + 1) * L ^ 2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc BadPlatPass.card
        ≤ S * GoodH1.card + S * (R + 1) := h1
      _ ≤ S * (C1 * L ^ 2) + S * (R + 1) * L ^ 2 := Nat.add_le_add h2 h3
      _ = C_plat * L ^ 2 := by dsimp only [C_plat]; ring
  have hBand_le : ∀ r ∈ Finset.Ico 3 R, (BandBad r).card ≤ C_band * L ^ 2 := by
    intro r hr
    have hr3 : 3 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrR : r < R := (Finset.mem_Ico.mp hr).2
    have h1 := elim_band_divdiff a b r R S H K W W0 ha hr3 hrR hS1 hH_ge1 hK_ge1 hK_big (le_refl W)
    have h2_le : 2 ≤ 2 * L ^ 2 := Nat.le_mul_of_pos_right 2 (by omega)
    have hsum : GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2 ≤
        (C1 + C2 + C_plat + C_win + 2) * L ^ 2 := by
      have : (C1 + C2 + C_plat + C_win + 2) * L ^ 2 =
          C1 * L ^ 2 + C2 * L ^ 2 + C_plat * L ^ 2 + C_win * L ^ 2 + 2 * L ^ 2 := by ring
      omega
    calc (BandBad r).card
        ≤ r * (GoodH1.card + GoodH2.card + BadPlatPass.card + BadWin.card + 2) := h1
      _ ≤ R * ((C1 + C2 + C_plat + C_win + 2) * L ^ 2) :=
          Nat.mul_le_mul (le_of_lt hrR) hsum
      _ = C_band * L ^ 2 := by dsimp only [C_band]; ring
  -- Cover Target by GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin ∪ ⋃_{3 <= r < R} BandBad r
  have hcover : Target ⊆
      GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin ∪ (Finset.Ico 3 R).biUnion BandBad := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, _, _, hHlt⟩
    have hxk_pos : 0 < iter k := by omega
    by_cases hwin : ∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)
    · have hwin0 : ∀ j < W0, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j) :=
        fun j hj => hwin j (by omega)
      by_cases hpass : passDiv k
      · by_cases hneq : a % iter k - a % (a % iter k) ≠ iter k - a % iter k
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hwin0, hHlt, hneq, hpass⟩))))
        · push Not at hneq
          by_cases hgcd : (iter k) ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S *
              (Nat.gcd (iter k) (iter k - a % iter k)) ^ S * (a + (iter k - a % iter k))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hwin0, hHlt, hneq, hgcd⟩))))
          · push Not at hgcd
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hx3, hwin, hHlt, hneq, hpass, hgcd⟩)))
      · simp only [passDiv] at hpass
        push Not at hpass
        obtain ⟨r, hrR, hr3, hhi, hlo, hfail⟩ := hpass
        have hTr_lt : 2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) * a < (iter k) ^ (r + 1) := by
          have hexp_pos : 0 < r * (r + 1) / 2 := by
            have : 6 ≤ r * (r + 1) := by nlinarith
            omega
          have hbase_lt : r * H < r * (iter k - a % iter k) := Nat.mul_lt_mul_of_pos_left hHlt (by omega)
          have hpow_lt : (r * H) ^ (r * (r + 1) / 2) <
              (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) :=
            Nat.pow_lt_pow_left hbase_lt (by omega)
          have hmul_lt : 2 ^ (r + 2) * (r * H) ^ (r * (r + 1) / 2) * a <
              2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpow_lt (by positivity)) (by omega)
          exact lt_of_lt_of_le hmul_lt hfail
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr3, hrR⟩, ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxL, hTr_lt, hlo, hwin, hfail⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hwin⟩))
  have hUnion_bands : ((Finset.Ico 3 R).biUnion BandBad).card ≤ R * (C_band * L ^ 2) := by
    calc ((Finset.Ico 3 R).biUnion BandBad).card
        ≤ ∑ r ∈ Finset.Ico 3 R, (BandBad r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.Ico 3 R, (C_band * L ^ 2) := Finset.sum_le_sum hBand_le
      _ = (Finset.Ico 3 R).card * (C_band * L ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ R * (C_band * L ^ 2) := Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
  have htot1 := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (GoodH1 ∪ GoodH2 ∪ BadPlatPass ∪ BadWin) ((Finset.Ico 3 R).biUnion BandBad)
  have hu2 := Finset.card_union_le (GoodH1 ∪ GoodH2 ∪ BadPlatPass) BadWin
  have hu3 := Finset.card_union_le (GoodH1 ∪ GoodH2) BadPlatPass
  have hu4 := Finset.card_union_le GoodH1 GoodH2
  have hrew : (C1 + C2 + C_plat + C_win + R * C_band) * L ^ 2 =
      C1 * L ^ 2 + C2 * L ^ 2 + C_plat * L ^ 2 + C_win * L ^ 2 + R * (C_band * L ^ 2) := by ring
  omega

end OMA.R_mo_164129_R1_H1_R1_H2_R1

