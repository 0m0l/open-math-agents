import OMAStatements.S_mo_300511
import Mathlib

open OMA.S_mo_300511 Finset Filter
open scoped Topology

namespace SchurEuler

private def weight (d j : ℕ) : ℤ := 2 * (j : ℤ) - d

private lemma one_row (x : Fin 1 → ℝ) (p : Fin 1 → ℕ) :
    tableauSchur 1 x p = x 0 ^ p 0 := by
  simp [tableauSchur, Extensions]

private lemma two_rows (p : Fin 2 → ℕ) (hp : Antitone p) (x : ℝ) (hx : x ≠ 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p =
      ∑ j : Fin (p 0 - p 1 + 1), x ^ weight (p 0 - p 1) j := by
  rw [tableauSchur]
  let e : Extensions p ≃ Fin (p 0 - p 1 + 1) := Equiv.piUnique _
  apply Fintype.sum_equiv e
  intro c
  rw [one_row]
  have hp' := hp (show (0 : Fin 2) ≤ 1 by decide)
  have hj := (c 0).isLt
  change (c 0).val < p 0 - p 1 + 1 at hj
  simp only [Fin.sum_univ_one]
  change x ^ (p 1 + (c 0).val) * x⁻¹ ^ (p 0 + p 1 - (p 1 + (c 0).val)) =
    x ^ weight (p 0 - p 1) (c 0).val
  rw [← zpow_natCast, ← zpow_natCast (x⁻¹), inv_zpow, ← zpow_neg, ← zpow_add₀ hx]
  congr 1
  unfold weight
  omega

private noncomputable def spectral (b : ℕ) (m : ℕ → ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ range (b+1), ∑ j : Fin (d+1),
    (m d : ℝ) * (weight d j : ℝ)^k * x ^ weight d j

/-- Branching into interlacing shapes counts how often each two-row character occurs. -/
private lemma expansion (r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p)
    (b : ℕ) (hb : p 0 ≤ b) (x : ℝ) (hx : x ≠ 0) :
    tableauSchur (r+2) (letters x x⁻¹ r) p = spectral b (fun d => multiplicity d r p) 0 x := by
  induction r generalizing b with
  | zero =>
    rw [two_rows p hp x hx]
    have hmem : p 0 - p 1 ∈ range (b+1) := mem_range.mpr (by omega)
    unfold spectral
    rw [sum_eq_single_of_mem (p 0 - p 1) hmem]
    · simp [OMA.S_mo_300511.multiplicity]
    · intro d _ h
      simp [OMA.S_mo_300511.multiplicity,Ne.symm h]
  | succ r ih =>
    rw [tableauSchur]
    simp only [letters, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    have hi (c : Extensions p) (i : Fin (r+2)) : child p c i ≤ p i.castSucc := by
      have h := (c i).isLt
      have h' := hp (Fin.castSucc_le_succ i)
      unfold child
      omega
    have hc (c : Extensions p) : Antitone (child p c) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hij
      · rfl
      · exact (hi c j).trans ((hp (show i.succ ≤ j.castSucc from hij)).trans (Nat.le_add_right _ _))
    simp_rw [fun c => ih (child p c) (hc c) b ((hi c 0).trans hb)]
    unfold spectral
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [OMA.S_mo_300511.multiplicity, sum_mul]

private lemma spectral_deriv (b : ℕ) (m : ℕ → ℕ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    euler (spectral b m k) x = spectral b m (k+1) x := by
  unfold euler spectral
  rw [(HasDerivAt.fun_sum (fun d _ => HasDerivAt.fun_sum (fun (j : Fin (d+1)) _ =>
    (hasDerivAt_zpow (weight d j) x (Or.inl hx)).const_mul
      ((m d : ℝ) * (weight d j : ℝ)^k)))).deriv]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro j _
  have he : x ^ (weight d j - 1) * x = x ^ weight d j := by
    rw [← zpow_add_one₀ hx]; simp
  rw [pow_succ]
  linear_combination ((m d : ℝ) * (weight d j : ℝ)^k * (weight d j : ℝ)) * he

private lemma moment (d : ℕ) :
    (∑ j : Fin (d+1), (weight d j : ℝ)^2) = 2 * ((d+2).choose 3 : ℕ) := by
  let T (a : ℕ) : ℝ := (a:ℝ) * (4*(a:ℝ)^2 - 6*(a:ℝ) + 2 -
    6*(d:ℝ)*((a:ℝ)-1) + 3*(d:ℝ)^2) / 3
  have h (a : ℕ) : (∑ j ∈ range a, (weight d j : ℝ)^2) = T a := by
    induction a with
    | zero => simp [T]
    | succ a ih => rw [sum_range_succ,ih]; push_cast [T,weight]; ring
  have h' := h (d+1)
  simp only [Finset.sum_range] at h'
  have hc := Nat.descFactorial_eq_factorial_mul_choose (d+2) 3
  norm_num [Nat.descFactorial_succ, Nat.factorial] at hc
  have hreal := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at hreal
  simp [T] at h'
  nlinarith

end SchurEuler

open SchurEuler in
theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  let F (x : ℝ) := tableauSchur (r+2) (letters x x⁻¹ r) p
  let W := spectral (p 0) (fun d => multiplicity d r p)
  have hnear {x : ℝ} (hx : x ≠ 0) : F =ᶠ[𝓝 x] W 0 :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hx) fun t ht => expansion r p hp _ le_rfl t ht
  have h1 {x : ℝ} (hx : x ≠ 0) : euler F x = W 1 x := by
    calc euler F x = euler (W 0) x := by unfold euler; rw [(hnear hx).deriv_eq]
         _ = _ := spectral_deriv _ _ 0 hx
  have near1 : euler F =ᶠ[𝓝 1] W 1 :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (one_ne_zero : (1:ℝ) ≠ 0)) fun _ ht => h1 ht
  change euler (euler F) 1 / 2 = _
  have h2 : euler (euler F) 1 = W 2 1 := by
    calc euler (euler F) 1 = euler (W 1) 1 := congrArg (fun v : ℝ => 1*v) near1.deriv_eq
         _ = _ := spectral_deriv _ _ 1 one_ne_zero
  rw [h2]
  simp only [W,spectral,one_zpow,mul_one,← mul_sum,moment,Nat.cast_sum,Nat.cast_mul]
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  ring
