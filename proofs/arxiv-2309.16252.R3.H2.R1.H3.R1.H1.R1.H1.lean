import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# `A_n` is two-generated for `n ≥ 5` (step `arxiv-2309.16252.R3.H2.R1.H3.R1.H1.R1.H1`)

Write `n = m + 5`, `P = m + 4`, `Q = m + 3`, `c = m + 2`, and `t j = swap P j * swap P Q`
(the 3-cycle `(P Q j)`). Take `a = t 0` and `b = cycleRange c` (an `(m+3)`-cycle on `0..c`
fixing `P, Q`) when `m` is even, `b = swap P Q * cycleRange c` when `m` is odd; both are even.
Conjugating `t j` by `b` gives `t (j+1)` or its inverse, so every `t j` lies in
`⟨a, b⟩`, hence every base-point product `swap P i * swap P j`. These generate `A_n`:
conjugation by a base-point swap preserves their closure, every swap is a base-point swap
times an element of it, so every product of two swaps lies in it.
-/

namespace OMA.P_arxiv_2309_16252_A2gen

open Equiv Equiv.Perm

section general

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The closure of the base-point products. -/
def baseClosure (P : α) : Subgroup (Perm α) :=
  Subgroup.closure {g | ∃ i j, i ≠ P ∧ j ≠ P ∧ g = swap P i * swap P j}

lemma gen_mem (P : α) {i j : α} (hi : i ≠ P) (hj : j ≠ P) :
    swap P i * swap P j ∈ baseClosure P :=
  Subgroup.subset_closure ⟨i, j, hi, hj, rfl⟩

lemma conj_mem (P : α) {k : α} (hk : k ≠ P) {h : Perm α} (hh : h ∈ baseClosure P) :
    swap P k * h * swap P k ∈ baseClosure P := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hi, hj, rfl⟩ := hx
    have e : swap P k * (swap P i * swap P j) * swap P k =
        (swap P k * swap P i) * (swap P j * swap P k) := by
      simp only [mul_assoc]
    rw [e]
    exact mul_mem (gen_mem P hk hi) (gen_mem P hj hk)
  | one => simp [swap_mul_self, one_mem]
  | mul x y _ _ hx hy =>
    have e : swap P k * (x * y) * swap P k =
        (swap P k * x * swap P k) * (swap P k * y * swap P k) := by
      have h1 : swap P k * swap P k = 1 := swap_mul_self P k
      calc swap P k * (x * y) * swap P k
          = swap P k * x * (swap P k * swap P k) * y * swap P k := by
            rw [h1, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : swap P k * x⁻¹ * swap P k = (swap P k * x * swap P k)⁻¹ := by
      simp only [mul_inv_rev, swap_inv, mul_assoc]
    rw [e]
    exact inv_mem hx

lemma swap_decomp (P : α) {τ : Perm α} (hτ : IsSwap τ) :
    ∃ k, k ≠ P ∧ ∃ h ∈ baseClosure P, τ = swap P k * h := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  by_cases hx : x = P
  · subst hx
    exact ⟨y, hxy.symm, 1, one_mem _, by rw [mul_one]⟩
  by_cases hy : y = P
  · subst hy
    exact ⟨x, hx, 1, one_mem _, by rw [mul_one, swap_comm]⟩
  refine ⟨y, hy, swap P x * swap P y, gen_mem P hx hy, ?_⟩
  have e := swap_mul_swap_mul_swap (x := x) (y := P) (z := y) hx hxy
  -- e : swap P y * swap x P * swap P y = swap y x
  rw [swap_comm x P] at e
  rw [swap_comm x y, ← e, mul_assoc]

lemma swap_mul_swap_mem (P : α) {τ₁ τ₂ : Perm α} (h₁ : IsSwap τ₁) (h₂ : IsSwap τ₂) :
    τ₁ * τ₂ ∈ baseClosure P := by
  obtain ⟨k₁, hk₁, g₁, hg₁, rfl⟩ := swap_decomp P h₁
  obtain ⟨k₂, hk₂, g₂, hg₂, rfl⟩ := swap_decomp P h₂
  have h1 : swap P k₁ * swap P k₁ = 1 := swap_mul_self P k₁
  have e : swap P k₁ * g₁ * (swap P k₂ * g₂) =
      (swap P k₁ * g₁ * swap P k₁) * (swap P k₁ * swap P k₂) * g₂ := by
    calc swap P k₁ * g₁ * (swap P k₂ * g₂)
        = swap P k₁ * g₁ * (swap P k₁ * swap P k₁) * swap P k₂ * g₂ := by
          rw [h1, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  exact mul_mem (mul_mem (conj_mem P hk₁ hg₁) (gen_mem P hk₁ hk₂)) hg₂

lemma alt_le (P : α) : alternatingGroup α ≤ baseClosure P := by
  intro σ hσ
  suffices hind : ∀ (n : ℕ) (l : List (Perm α)), (∀ g ∈ l, IsSwap g) → l.length = 2 * n →
      l.prod ∈ baseClosure P by
    obtain ⟨l, rfl, hl⟩ := truncSwapFactors σ
    obtain ⟨n, hn⟩ := (prod_list_swap_mem_alternatingGroup_iff_even_length hl).1 hσ
    rw [← two_mul] at hn
    exact hind n l hl hn
  intro n
  induction n with
  | zero =>
    intro l _ hn
    simp [List.length_eq_zero_iff.1 hn, one_mem]
  | succ n ih =>
    intro l hl hn
    rw [Nat.mul_succ] at hn
    obtain ⟨a, l, rfl⟩ := l.exists_of_length_succ hn
    rw [List.length_cons, Nat.succ_inj] at hn
    obtain ⟨b, l, rfl⟩ := l.exists_of_length_succ hn
    rw [List.prod_cons, List.prod_cons, ← mul_assoc]
    rw [List.length_cons, Nat.succ_inj] at hn
    refine mul_mem (swap_mul_swap_mem P (hl a (by simp)) (hl b (by simp))) ?_
    exact ih l (fun g hg => hl g (by simp [hg])) hn

/-- The 3-cycle identity used for the even case. -/
lemma swap_flip {P Q x : α} (hPQ : P ≠ Q) (hxP : x ≠ P) (hxQ : x ≠ Q) :
    swap Q x * swap Q P = (swap P x * swap P Q)⁻¹ := by
  rw [mul_inv_rev, swap_inv, swap_inv]
  ext y
  simp only [Perm.coe_mul, Function.comp_apply]
  by_cases h1 : y = P
  · rw [h1, swap_apply_right, swap_apply_left, swap_apply_left,
      swap_apply_of_ne_of_ne hxP hxQ]
  by_cases h2 : y = Q
  · rw [h2, swap_apply_left, swap_apply_of_ne_of_ne hPQ (Ne.symm hxP),
      swap_apply_of_ne_of_ne (Ne.symm hPQ) (Ne.symm hxQ), swap_apply_right]
  by_cases h3 : y = x
  · rw [h3, swap_apply_of_ne_of_ne hxQ hxP, swap_apply_right, swap_apply_right,
      swap_apply_left]
  rw [swap_apply_of_ne_of_ne h2 h1, swap_apply_of_ne_of_ne h2 h3,
    swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h1 h2]

end general

end OMA.P_arxiv_2309_16252_A2gen

open Equiv Equiv.Perm OMA.P_arxiv_2309_16252_A2gen in
theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  -- the points
  set P : Fin (m + 5) := ⟨m + 4, by omega⟩ with hP
  set Q : Fin (m + 5) := ⟨m + 3, by omega⟩ with hQ
  set c : Fin (m + 5) := ⟨m + 2, by omega⟩ with hc
  have hPQ : P ≠ Q := by simp [hP, hQ, Fin.ext_iff]
  have hP0 : P ≠ 0 := by simp [hP, Fin.ext_iff]
  let t : Fin (m + 5) → Perm (Fin (m + 5)) := fun j => swap P j * swap P Q
  let ρ : Perm (Fin (m + 5)) := Fin.cycleRange c
  let bp : Perm (Fin (m + 5)) := if Even m then ρ else swap P Q * ρ
  have ha : t 0 ∈ alternatingGroup (Fin (m + 5)) :=
    mul_mem_alternatingGroup_of_isSwap ⟨P, 0, hP0, rfl⟩ ⟨P, Q, hPQ, rfl⟩
  have hsρ : Perm.sign ρ = (-1) ^ m := by
    simp only [ρ, Fin.sign_cycleRange, hc]
    rw [pow_add, show ((-1 : ℤˣ) ^ 2) = 1 by decide, mul_one]
  have hb : bp ∈ alternatingGroup (Fin (m + 5)) := by
    rw [mem_alternatingGroup]
    by_cases hm : Even m
    · simp only [bp, if_pos hm, hsρ, hm.neg_one_pow]
    · simp only [bp, if_neg hm, map_mul, hsρ, sign_swap hPQ]
      rw [Nat.not_even_iff_odd] at hm
      rw [hm.neg_one_pow]
      decide
  let a : alternatingGroup (Fin (m + 5)) := ⟨t 0, ha⟩
  let b : alternatingGroup (Fin (m + 5)) := ⟨bp, hb⟩
  refine ⟨a, b, ?_⟩
  -- the closure inside `Perm`
  let H : Subgroup (Perm (Fin (m + 5))) := Subgroup.closure {t 0, bp}
  have haH : t 0 ∈ H := Subgroup.subset_closure (by simp)
  have hbH : bp ∈ H := Subgroup.subset_closure (by simp)
  -- the action of `ρ` and `bp` on the points
  have ρP : ρ P = P := Fin.cycleRange_of_gt (by simp [hP, hc, Fin.lt_def])
  have ρQ : ρ Q = Q := Fin.cycleRange_of_gt (by simp [hQ, hc, Fin.lt_def])
  have ρj : ∀ j : ℕ, (hj : j < m + 2) →
      ρ ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
    intro j hj
    rw [show ρ ⟨j, by omega⟩ = (⟨j, by omega⟩ : Fin (m + 5)) + 1 from
      Fin.cycleRange_of_lt (by simp [hc, Fin.lt_def]; omega)]
    ext
    rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
  -- every `t j` with `j ≤ c` is in `H`
  have step : ∀ j : ℕ, (hj : j ≤ m + 2) → t ⟨j, by omega⟩ ∈ H := by
    intro j
    induction j with
    | zero => intro _; exact haH
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      have hconj : bp * t ⟨j, by omega⟩ * bp⁻¹ ∈ H :=
        mul_mem (mul_mem hbH hj') (inv_mem hbH)
      have hcalc : bp * t ⟨j, by omega⟩ * bp⁻¹ =
          swap (bp P) (bp ⟨j, by omega⟩) * swap (bp P) (bp Q) := by
        simp only [t, swap_apply_apply]
        group
      rw [hcalc] at hconj
      have hjP : (⟨j + 1, by omega⟩ : Fin (m + 5)) ≠ P := by simp [hP, Fin.ext_iff]; omega
      have hjQ : (⟨j + 1, by omega⟩ : Fin (m + 5)) ≠ Q := by simp [hQ, Fin.ext_iff]; omega
      by_cases hm : Even m
      · have e1 : bp P = P := by simp only [bp, if_pos hm]; exact ρP
        have e2 : bp Q = Q := by simp only [bp, if_pos hm]; exact ρQ
        have e3 : bp ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
          simp only [bp, if_pos hm]; exact ρj j (by omega)
        rw [e1, e2, e3] at hconj
        exact hconj
      · have e1 : bp P = Q := by
          simp only [bp, if_neg hm, Perm.coe_mul, Function.comp_apply, ρP, swap_apply_left]
        have e2 : bp Q = P := by
          simp only [bp, if_neg hm, Perm.coe_mul, Function.comp_apply, ρQ, swap_apply_right]
        have e3 : bp ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
          simp only [bp, if_neg hm, Perm.coe_mul, Function.comp_apply, ρj j (by omega)]
          exact swap_apply_of_ne_of_ne hjP hjQ
        rw [e1, e2, e3, swap_flip hPQ hjP hjQ] at hconj
        exact inv_mem_iff.mp hconj
  have tmem : ∀ x : Fin (m + 5), x ≠ P → t x ∈ H := by
    intro x hx
    by_cases hxQ : x = Q
    · subst hxQ
      simp only [t, swap_mul_self]
      exact one_mem _
    · have hxv : x.val ≤ m + 2 := by
        have h1 : x.val ≠ m + 4 := fun h => hx (Fin.ext h)
        have h2 : x.val ≠ m + 3 := fun h => hxQ (Fin.ext h)
        have h3 := x.isLt
        omega
      have := step x.val hxv
      simpa using this
  have smem : ∀ i j : Fin (m + 5), i ≠ P → j ≠ P → swap P i * swap P j ∈ H := by
    intro i j hi hj
    have e : swap P i * swap P j = t i * (t j)⁻¹ := by
      simp only [t, mul_inv_rev, swap_inv, mul_assoc, swap_mul_self_mul]
    rw [e]
    exact mul_mem (tmem i hi) (inv_mem (tmem j hj))
  have hbase : baseClosure P ≤ H := by
    rw [baseClosure, Subgroup.closure_le]
    rintro g ⟨i, j, hi, hj, rfl⟩
    exact smem i j hi hj
  have halt : alternatingGroup (Fin (m + 5)) ≤ H := (alt_le P).trans hbase
  -- transfer to the closure inside the subtype
  rw [eq_top_iff]
  intro x _
  have hxH : (x : Perm (Fin (m + 5))) ∈ H := halt x.2
  have hmap : (Subgroup.closure ({a, b} : Set (alternatingGroup (Fin (m + 5))))).map
      (alternatingGroup (Fin (m + 5))).subtype = H := by
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  rw [← hmap] at hxH
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxH
  have : y = x := Subtype.ext hyx
  rw [← this]
  exact hy
