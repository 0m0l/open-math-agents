import OMAStatements.S_mo_394854
import Mathlib

namespace OMA.R_mo_394854_R1

open OMA.S_mo_394854 OMA.S_mo_394854.CharacterCode Set Filter
open scoped Topology

/-- Batyrev–Hofscheier's simplex correspondence in character coordinates. -/
def H1 : Prop := ∀ v : ℕ, 0 < v → ∀ d : ℕ, Nonempty (↥(simplexLayer d v) ≃ CodeClass v (d+1))

/-- The asymptotic number of generating zero-sum character multisets up to relabeling. -/
def H2 : Prop := ∀ v : ℕ, 0 < v →
  Tendsto (fun d : ℕ => (codeCount v (d+1) : ℝ)/((d:ℝ)+1)^(v-1)) atTop
    (𝓝 ((lawCount v:ℝ) / (v.factorial:ℝ)^2))

/-- Encode everything outside the largest-volume simplex layer with finitely many
headers (depending only on v) and d+1 labels from at most v-1 character types.
The marked rows record exceptional barycentric coordinates of the extra vertices. -/
def H3 : Prop := ∀ v : ℕ, 0 < v → ∃ C : ℕ, ∀ d : ℕ,
    Nonempty (↥(classes d v \ simplexLayer d v) ↪ Fin C × Sym (Fin (v-1)) (d+1))

lemma linear_ratio (a : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+a)/((n:ℝ)+1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:=a-1)).div_atTop ht
  have g := h.const_add 1
  simp only [add_zero] at g
  apply g.congr
  intro n
  field_simp
  ring

lemma rising_limit (k t : ℕ) :
    Tendsto (fun n : ℕ => (((n+t+1).ascFactorial k : ℕ) : ℝ) / ((n:ℝ)+1)^k)
      atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (linear_ratio ((t:ℝ)+1+k)).mul ih
    simp only [one_mul] at h
    apply h.congr
    intro n
    rw [Nat.ascFactorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [hn]
    ring

lemma multi_limit (k t : ℕ) :
    Tendsto (fun n : ℕ => ((Nat.multichoose (k+1) (n+t) : ℕ) : ℝ) / ((n:ℝ)+1)^k)
      atTop (𝓝 (1 / (k.factorial:ℝ))) := by
  have h := (rising_limit k t).div_const (k.factorial:ℝ)
  apply h.congr
  intro n
  have e := Nat.ascFactorial_eq_factorial_mul_choose (n+t) k
  rw [Nat.multichoose_eq,show k+1+(n+t)-1=n+t+k by omega,Nat.choose_symm_add]
  rw [e,Nat.cast_mul]
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

/-- The group has q characters. Among d+1 coordinates the zero-sum constraint costs a factor q. -/
lemma lower_order_count (v C : ℕ) (hv : 0<v) (f : ℕ → ℕ)
    (bound : ∀ d, f d ≤ C * Nat.multichoose (v-1) (d+1)) :
    Tendsto (fun d : ℕ => (f d:ℝ)/((d:ℝ)+1)^(v-1)) atTop (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  simp only [Nat.succ_sub_one] at bound ⊢
  cases k with
  | zero =>
    have hf (d : ℕ) : f d=0 := by simpa using bound d
    simp [hf]
  | succ k =>
    have a := ((multi_limit k 1).const_mul (C:ℝ)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    simp only [mul_zero] at a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    · intro d; positivity
    · intro d
      have h : (f d:ℝ) ≤ ((C*Nat.multichoose (k+1) (d+1):ℕ):ℝ) := Nat.cast_le.mpr (bound d)
      push_cast at h
      calc
        (f d:ℝ)/((d:ℝ)+1)^(k+1) ≤ (C:ℝ)*(Nat.multichoose (k+1) (d+1):ℝ)/((d:ℝ)+1)^(k+1) :=
          div_le_div_of_nonneg_right h (by positivity)
        _ = _ := by
          change _ = (C:ℝ)*((Nat.multichoose (k+1) (d+1):ℝ)/((d:ℝ)+1)^k)*(1/((d:ℝ)+1))
          have hd : (d:ℝ)+1 ≠ 0 := by positivity
          rw [pow_succ]; field_simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_394854.main := by
  classical
  intro simplex chars sparse v hv
  obtain ⟨C,hC⟩ := sparse v hv
  let rem := fun d => classes d v \ simplexLayer d v
  have hs (d : ℕ) : (simplexLayer d v).Finite :=
    finite_coe_iff.mp (Finite.of_equiv _ (simplex v hv d).some.symm)
  have he (d : ℕ) : (rem d).Finite :=
    finite_coe_iff.mp (Finite.of_injective _ (hC d).some.injective)
  have sub (d : ℕ) : simplexLayer d v ⊆ classes d v := fun _ h => h.1
  have hall (d : ℕ) : (classes d v).Finite := by
    rw [← Set.sdiff_union_of_subset (sub d)]
    exact (he d).union (hs d)
  have count (d : ℕ) : (classes d v).ncard = (rem d).ncard + codeCount v (d+1) := by
    have h := Nat.card_congr (simplex v hv d).some
    rw [Nat.card_coe_set_eq] at h
    rw [← Set.ncard_sdiff_add_ncard_of_subset (sub d) (hall d),h]
    rfl
  have bound (d : ℕ) : (rem d).ncard ≤ C * Nat.multichoose (v-1) (d+1) := by
    have h := Nat.card_le_card_of_injective _ (hC d).some.injective
    simpa only [rem,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,
      Sym.card_sym_eq_multichoose] using h
  refine ⟨hall,?_⟩
  have h := (lower_order_count v C hv (fun d => (rem d).ncard) bound).add (chars v hv)
  simp only [zero_add] at h
  convert h using 1
  · ext d; rw [count,Nat.cast_add,add_div]

end OMA.R_mo_394854_R1
