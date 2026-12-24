import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1
-- Credit: @NotoriousPyro
-- H2 := ∀ (L : ℕ) (xs : List Bool) (test : List Bool → Bool) (i : ℕ), xs.length = L → i < L →     let win := fun k (u : Fin L → Bool) => test (xs.take k ++ (List.ofFn u).drop k)     (𝔼 u : Fin L → Bool, if win (i+1) u then (1:ℚ) else 0) -     (𝔼 u : Fin L → Bool, if win i u then (1:ℚ) else 0) =     (𝔼 u : Fin L → Bool, if (win i u == ((List.ofFn u)[i]?.getD false == xs[i]?.getD false))       then (1:ℚ) else 0) - 1/2

open Finset
open scoped BigOperators

private lemma h2ExpectProd {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_univ, Fintype.card_prod, Fintype.sum_prod_type,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_mul, mul_inv,
    Finset.mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  push_cast
  ring

private lemma h2ExpectBool (f : Bool → ℚ) :
    (𝔼 b : Bool, f b) = (f false + f true) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  ring

private lemma h2BoolIdentity (f : Bool → Bool) (c : Bool) :
    (if f c then (1 : ℚ) else 0) -
      (𝔼 b : Bool, if f b then (1 : ℚ) else 0) =
    (𝔼 b : Bool, if (f b == (b == c)) then (1 : ℚ) else 0) - 1 / 2 := by
  rw [h2ExpectBool, h2ExpectBool]
  rcases Bool.eq_false_or_eq_true (f false) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (f true) with h1 | h1 <;>
    cases c <;> simp [h0, h1] <;> norm_num

private lemma h2OfFnUpdateDropSucc {L : ℕ} (u : Fin L → Bool) (j : Fin L) (b : Bool) :
    (List.ofFn (Function.update u j b)).drop (j.val + 1) =
      (List.ofFn u).drop (j.val + 1) := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_drop, List.getElem?_ofFn]
  by_cases h : j.val + 1 + k < L
  · simp only [h, dif_pos]
    congr 1
    apply Function.update_of_ne
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · simp [h]

private lemma h2OfFnUpdateDrop {L : ℕ} (u : Fin L → Bool) (j : Fin L) (b : Bool) :
    (List.ofFn (Function.update u j b)).drop j.val =
      b :: (List.ofFn u).drop (j.val + 1) := by
  conv_lhs => rw [List.drop_eq_getElem_cons (by simp [j.isLt])]
  rw [h2OfFnUpdateDropSucc]
  congr 1
  simp

private lemma h2OfFnUpdateGetElem? {L : ℕ} (u : Fin L → Bool) (j : Fin L) (b : Bool) :
    (List.ofFn (Function.update u j b))[j.val]? = some b := by
  simp [j.isLt]

private lemma h2OfFnInsertNthGetElem? {n : ℕ} (j : Fin (n + 1))
    (v : Fin n → Bool) (b : Bool) :
    (List.ofFn (Fin.insertNth j b v))[j.val]? = some b := by
  rw [← Fin.update_insertNth (α := fun _ => Bool) j false b v]
  exact h2OfFnUpdateGetElem? (Fin.insertNth j false v) j b

private lemma h2WinSuccUpdate {L : ℕ} (xs : List Bool) (test : List Bool → Bool)
    (j : Fin L) (hxs : xs.length = L) (u : Fin L → Bool) (b : Bool) :
    test (xs.take (j.val + 1) ++
      (List.ofFn (Function.update u j b)).drop (j.val + 1)) =
    test (xs.take j.val ++
      (List.ofFn (Function.update u j (xs[j.val]?.getD false))).drop j.val) := by
  have hj : j.val < xs.length := by rw [hxs]; exact j.isLt
  rw [List.take_succ_eq_append_getElem hj]
  rw [h2OfFnUpdateDropSucc]
  rw [h2OfFnUpdateDrop]
  simp only [List.getElem?_eq_getElem hj, Option.getD_some, List.append_assoc,
    List.singleton_append]

private lemma h2ExpectInsertNthSwap {n : ℕ} (j : Fin (n + 1))
    (F : (Fin (n + 1) → Bool) → ℚ) :
    (𝔼 u : Fin (n + 1) → Bool, F u) =
      𝔼 v : Fin n → Bool, 𝔼 b : Bool, F (Fin.insertNth j b v) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    Fin.insertNthEquiv (fun _ => Bool) j
  calc
    (𝔼 u : Fin (n + 1) → Bool, F u) =
        𝔼 p : Bool × (Fin n → Bool), F (e p) :=
      (Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl)).symm
    _ = 𝔼 b : Bool, 𝔼 v : Fin n → Bool, F (e (b, v)) := h2ExpectProd _
    _ = 𝔼 b : Bool, 𝔼 v : Fin n → Bool, F (Fin.insertNth j b v) := by
      refine expect_congr rfl (fun b _ => expect_congr rfl (fun v _ => ?_))
      change F (Fin.insertNth j b v) = F (Fin.insertNth j b v)
      rfl
    _ = 𝔼 v : Fin n → Bool, 𝔼 b : Bool, F (Fin.insertNth j b v) := by
      rw [Finset.expect_comm]

private lemma h2LiftStep {α : Type*} [Fintype α] [Nonempty α] (a b c : α → ℚ)
    (ok : ∀ x, a x - b x = c x - 1 / 2) :
    (𝔼 x, a x) - (𝔼 x, b x) = (𝔼 x, c x) - 1 / 2 := by
  rw [← expect_sub_distrib]
  simp_rw [ok, expect_sub_distrib, Fintype.expect_const]

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1.H2 := by
  classical
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1.H2
  intro L xs test i hxs hi
  dsimp only
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  let j : Fin (n + 1) := ⟨i, by omega⟩
  let c : Bool := xs[i]?.getD false
  let win : ℕ → (Fin (n + 1) → Bool) → Bool :=
    fun k u => test (xs.take k ++ (List.ofFn u).drop k)
  let A : (Fin (n + 1) → Bool) → ℚ := fun u => if win (i + 1) u then 1 else 0
  let B : (Fin (n + 1) → Bool) → ℚ := fun u => if win i u then 1 else 0
  let C : (Fin (n + 1) → Bool) → ℚ :=
    fun u => if (win i u == ((List.ofFn u)[i]?.getD false == c)) then 1 else 0
  let f : (Fin n → Bool) → Bool → Bool := fun v b => win i (Fin.insertNth j b v)
  change (𝔼 u : Fin (n + 1) → Bool, A u) - (𝔼 u : Fin (n + 1) → Bool, B u) =
    (𝔼 u : Fin (n + 1) → Bool, C u) - 1 / 2
  have hsucc (v : Fin n → Bool) (b : Bool) :
      win (i + 1) (Fin.insertNth j b v) = win i (Fin.insertNth j c v) := by
    dsimp only [win]
    simpa [j, c, Fin.update_insertNth] using
      (h2WinSuccUpdate xs test j hxs (Fin.insertNth j c v) b)
  have hlookup (v : Fin n → Bool) (b : Bool) :
      (List.ofFn (Fin.insertNth j b v))[i]?.getD false = b := by
    have h := congrArg (fun o : Option Bool => o.getD false)
      (h2OfFnInsertNthGetElem? j v b)
    simpa [j] using h
  have hA (v : Fin n → Bool) (b : Bool) :
      A (Fin.insertNth j b v) = if f v c then (1 : ℚ) else 0 := by
    dsimp only [A, f]
    rw [hsucc]
  have hB (v : Fin n → Bool) (b : Bool) :
      B (Fin.insertNth j b v) = if f v b then (1 : ℚ) else 0 := by
    dsimp only [B, f]
  have hC (v : Fin n → Bool) (b : Bool) :
      C (Fin.insertNth j b v) = if (f v b == (b == c)) then (1 : ℚ) else 0 := by
    dsimp only [C, f]
    rw [hlookup v b]
  rw [h2ExpectInsertNthSwap j A, h2ExpectInsertNthSwap j B,
    h2ExpectInsertNthSwap j C]
  refine h2LiftStep _ _ _ (fun v => ?_)
  simp only [hA, hB, hC, Fintype.expect_const]
  exact h2BoolIdentity (f v) c

