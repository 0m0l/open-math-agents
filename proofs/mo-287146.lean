import OMAStatements.S_mo_287146
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w1D

open OMA.S_mo_287146

theorem pair_right_add (S : SurfaceDivisorRing) (a b₁ b₂ : S.Div) :
    S.intPair a (S.add b₁ b₂) = S.intPair a b₁ + S.intPair a b₂ := by
  rw [S.int_symm, S.int_add_left, S.int_symm b₁, S.int_symm b₂]

theorem pair_right_smul (S : SurfaceDivisorRing) (k : Int) (a b : S.Div) :
    S.intPair a (S.smul k b) = k * S.intPair a b := by
  rw [S.int_symm, S.int_smul_left, S.int_symm b]

theorem part1 (S : SurfaceDivisorRing) (C : CanonicalTypeSetup S) :
    IsNef S (deltaDiv S C) ∧
      S.intPair (deltaDiv S C) (deltaDiv S C) = 0 ∧
      S.intPair (deltaDiv S C) C.D = 0 ∧
      S.intPair (deltaDiv S C) C.D' = 0 := by
  have hK := C.K_sq
  have hD := C.D_sq
  have hD' := C.D'_sq
  have hKD := C.K_D
  have hKD' := C.K_D'
  have hDD' := C.D_D'
  have sDK : S.intPair C.D C.K = 0 := by rw [S.int_symm]; exact hKD
  have sD'K : S.intPair C.D' C.K = 0 := by rw [S.int_symm]; exact hKD'
  have sD'D : S.intPair C.D' C.D = 0 := by rw [S.int_symm]; exact hDD'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    unfold deltaDiv
    rw [S.int_smul_left, S.int_add_left, S.int_add_left]
    have := C.K_nef c
    have := C.D_nef c
    have := C.D'_nef c
    omega
  · unfold deltaDiv
    rw [S.int_smul_left, S.int_add_left, S.int_add_left]
    simp only [pair_right_smul, pair_right_add]
    rw [hK, hD, hD', hKD, hKD', hDD', sDK, sD'K, sD'D]
    ring
  · unfold deltaDiv
    rw [S.int_smul_left, S.int_add_left, S.int_add_left, hKD, hD, sD'D]
    ring
  · unfold deltaDiv
    rw [S.int_smul_left, S.int_add_left, S.int_add_left, hKD', hDD', hD']
    ring

theorem sumSq_nonneg : ∀ l : List Nat, 0 ≤ sumSq l
  | [] => le_refl _
  | m :: ms => by
    rw [sumSq]
    have := sumSq_nonneg ms
    positivity

theorem sumSq_zero : ∀ l : List Nat, sumSq l = 0 → ∀ m ∈ l, m = 0
  | [] => by simp
  | m :: ms => by
    intro h k hk
    rw [sumSq] at h
    have h1 := sumSq_nonneg ms
    have h2 : (0 : Int) ≤ (m : Int) * (m : Int) := by positivity
    have hm : (m : Int) * (m : Int) = 0 := by omega
    have hs : sumSq ms = 0 := by omega
    rcases List.mem_cons.mp hk with rfl | hk
    · have : (k : Int) = 0 := by
        rcases mul_eq_zero.mp hm with h | h <;> exact h
      exact_mod_cast this
    · exact sumSq_zero ms hs k hk

theorem part2 (S : SurfaceDivisorRing) (Dmf : MovingFixedDecomp S) :
      S.intPair Dmf.M Dmf.M = 0 ∧
      S.intPair Dmf.Delta Dmf.Phi = 0 ∧
      S.intPair Dmf.M Dmf.Phi = 0 ∧
      S.intPair Dmf.Phi Dmf.Phi = 0 ∧
      (∀ m ∈ Dmf.mults, m = 0) ∧
      (∀ D : S.Div,
        S.intPair D Dmf.Delta = 0 →
        0 ≤ S.intPair D Dmf.M →
        0 ≤ S.intPair D Dmf.Phi →
        S.intPair D Dmf.M = 0) := by
  have e1 := Dmf.delta_eq Dmf.Delta
  have e2 := Dmf.delta_eq Dmf.M
  have e3 := Dmf.delta_eq Dmf.Phi
  have s1 : S.intPair Dmf.M Dmf.Delta = S.intPair Dmf.Delta Dmf.M := S.int_symm _ _
  have s2 : S.intPair Dmf.Phi Dmf.Delta = S.intPair Dmf.Delta Dmf.Phi := S.int_symm _ _
  have s3 : S.intPair Dmf.Phi Dmf.M = S.intPair Dmf.M Dmf.Phi := S.int_symm _ _
  have hdd := Dmf.delta_sq_zero
  have hn1 := Dmf.delta_nef_Phi
  have hn2 := Dmf.M_nef_Phi
  have hb := Dmf.blowup_formula
  have ht := Dmf.mtilde_sq_zero
  have hs := sumSq_nonneg Dmf.mults
  have hMM : S.intPair Dmf.M Dmf.M = 0 := by omega
  have hDP : S.intPair Dmf.Delta Dmf.Phi = 0 := by omega
  have hMP : S.intPair Dmf.M Dmf.Phi = 0 := by omega
  refine ⟨hMM, hDP, hMP, by omega, sumSq_zero _ (by omega), ?_⟩
  intro D h1 h2 h3
  have e4 := Dmf.delta_eq D
  rw [S.int_symm Dmf.Delta D, S.int_symm Dmf.M D, S.int_symm Dmf.Phi D] at e4
  omega

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by
    rw [finSum, finSum_eq, Fin.sum_univ_castSucc]

theorem finProd_eq : ∀ {n : Nat} (a : Fin n → Nat), finProd a = ∏ i, (a i : Int)
  | 0, a => by simp [finProd]
  | m + 1, a => by
    rw [finProd, finProd_eq, Fin.prod_univ_castSucc]

theorem prodExcept_mul : ∀ {n : Nat} (a : Fin n → Nat) (i : Fin n),
    prodExcept a i * (a i : Int) = finProd a
  | 0, _, i => i.elim0
  | m + 1, a, i => by
    rw [prodExcept]
    split_ifs with hi
    · have := prodExcept_mul (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩
      have hc : (Fin.castSucc (⟨i.val, hi⟩ : Fin m)) = i := Fin.ext rfl
      simp only [hc] at this
      rw [finProd, ← this]
      ring
    · have hc : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      rw [finProd, hc]

theorem part3 (n : Nat) (w : Fin n → Fin n → Int) (a : Fin n → Nat) (z : Fin n → Int)
    (hsym : ∀ i j, w i j = w j i) (hpos : ∀ i j, i ≠ j → 0 ≤ w i j)
    (ha : ∀ i, 0 < a i) (hfib : ∀ i, finSum (fun j => w i j * (a j : Int)) = 0) :
      2 * finProd a * finProd a * fibSelf w z = -(fibEnergy w a z) ∧
      fibSelf w z ≤ 0 ∧
      (fibSelf w z = 0 → ∀ i j, i ≠ j → 0 < w i j →
        (a j : Int) * z i = (a i : Int) * z j) := by
  set P := finProd a with hPdef
  have hp : ∀ i, prodExcept a i * (a i : Int) = P := fun i => prodExcept_mul a i
  have hPpos : 0 < P := by
    rw [hPdef, finProd_eq]
    exact Finset.prod_pos (fun i _ => by have := ha i; exact_mod_cast this)
  have hfib' : ∀ i, ∑ j, w i j * (a j : Int) = 0 := fun i => by rw [← finSum_eq]; exact hfib i
  set x : Fin n → Int := fun i => prodExcept a i * z i with hx
  have hE : fibEnergy w a z = ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) * (x i - x j) * (x i - x j) := by
    unfold fibEnergy
    rw [finSum_eq]
    simp only [finSum_eq]
    rfl
  have hF : fibSelf w z = ∑ i, ∑ j, w i j * z i * z j := by
    unfold fibSelf
    rw [finSum_eq]
    simp only [finSum_eq]
  have key : fibEnergy w a z + 2 * P * P * fibSelf w z =
      ∑ i, ∑ j, (w i j * (a j : Int) * ((a i : Int) * x i * x i) +
        w i j * (a i : Int) * ((a j : Int) * x j * x j)) := by
    rw [hE, hF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hi := hp i
    have hj := hp j
    simp only [hx]
    linear_combination (-2 * w i j * z i * z j * P) * hj + (-2 * w i j * z i * z j * prodExcept a j * (a j : Int)) * hi
  have zero1 : ∑ i, ∑ j, w i j * (a j : Int) * ((a i : Int) * x i * x i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_mul, hfib' i, zero_mul]
  have zero2 : ∑ i, ∑ j, w i j * (a i : Int) * ((a j : Int) * x j * x j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    have : ∑ i, w i j * (a i : Int) = 0 := by
      rw [← hfib' j]
      exact Finset.sum_congr rfl (fun i _ => by rw [hsym])
    rw [this, zero_mul]
  have hsum : fibEnergy w a z + 2 * P * P * fibSelf w z = 0 := by
    rw [key, Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
      zero1, zero2, add_zero]
  have term_nonneg : ∀ i j, 0 ≤ w i j * (a i : Int) * (a j : Int) * (x i - x j) * (x i - x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have := hpos i j hij
      have := ha i
      have := ha j
      have : 0 ≤ (x i - x j) * (x i - x j) := mul_self_nonneg _
      have h1 : 0 ≤ w i j * (a i : Int) * (a j : Int) := by positivity
      nlinarith
  have hEnn : 0 ≤ fibEnergy w a z := by
    rw [hE]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => term_nonneg i j))
  refine ⟨by linarith, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : 0 < 2 * P * P * fibSelf w z := by positivity
    linarith
  · intro h0 i j hij hw
    have hE0 : fibEnergy w a z = 0 := by rw [h0] at hsum; linarith
    rw [hE] at hE0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => term_nonneg i j))).mp hE0 i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg i j)).mp h1 j
      (Finset.mem_univ _)
    have hai : (0 : Int) < a i := by exact_mod_cast ha i
    have haj : (0 : Int) < a j := by exact_mod_cast ha j
    have hxx : x i = x j := by
      have hne : w i j * (a i : Int) * (a j : Int) ≠ 0 := by positivity
      have : (w i j * (a i : Int) * (a j : Int)) * ((x i - x j) * (x i - x j)) = 0 := by
        rw [← h2]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hne
      · have := mul_self_eq_zero.mp h
        linarith
    have hi := hp i
    have hj := hp j
    apply mul_left_cancel₀ (ne_of_gt hPpos)
    simp only [hx] at hxx
    linear_combination ((a i : Int) * (a j : Int)) * hxx - (a j * z i) * hi + (a i * z j) * hj

end OMA.X233w1D

open OMA.S_mo_287146 OMA.X233w1D in
theorem OMA.solution : type_of% @OMA.S_mo_287146.main :=
  ⟨part1, part2, fun n w a z hs hp ha hf => part3 n w a z hs hp ha hf⟩
