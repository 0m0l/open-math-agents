import OMAStatements.S_arxiv_2004_01679
import Mathlib

open OMA.S_arxiv_2004_01679

private lemma sum_mul_monotone_nonneg {K : ℕ} (a b : Fin K → ℝ)
    (ha : ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Finset.Ici k, a ℓ)
    (hb0 : ∀ k : Fin K, 0 ≤ b k) (hbm : Monotone b) :
    0 ≤ ∑ k : Fin K, a k * b k := by
  let Δ : Fin K → ℝ := fun i =>
    if h : i.val = 0 then b i else b i - b ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hΔ_nonneg : ∀ i : Fin K, 0 ≤ Δ i := by
    intro i
    dsimp [Δ]
    split_ifs with h
    · exact hb0 i
    · refine sub_nonneg.mpr (hbm ?_)
      change i.val - 1 ≤ i.val
      exact Nat.sub_le _ _
  have hb_eq : ∀ n (hn : n < K),
      b ⟨n, hn⟩ = ∑ i ∈ Finset.Iic (⟨n, hn⟩ : Fin K), Δ i := by
    intro n
    induction n with
    | zero =>
      intro h0
      have hset : Finset.Iic (⟨0, h0⟩ : Fin K) = {⟨0, h0⟩} := by
        ext j
        simp [Fin.ext_iff, Fin.le_def]
      rw [hset, Finset.sum_singleton]
      simp [Δ]
    | succ m ih =>
      intro hm1
      have hm : m < K := Nat.lt_of_succ_lt hm1
      have hset : Finset.Iic (⟨m + 1, hm1⟩ : Fin K) =
          insert ⟨m + 1, hm1⟩ (Finset.Iic (⟨m, hm⟩ : Fin K)) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
        omega
      have hnot : (⟨m + 1, hm1⟩ : Fin K) ∉ Finset.Iic (⟨m, hm⟩ : Fin K) := by
        simp [Fin.le_def]
      rw [hset, Finset.sum_insert hnot, ← ih hm]
      have hΔm : Δ ⟨m + 1, hm1⟩ = b ⟨m + 1, hm1⟩ - b ⟨m, hm⟩ := by
        simp [Δ]
      rw [hΔm]
      ring
  have hswap : ∑ ℓ : Fin K, a ℓ * b ℓ =
      ∑ i : Fin K, (∑ ℓ ∈ Finset.Ici i, a ℓ) * Δ i := by
    calc
      ∑ ℓ : Fin K, a ℓ * b ℓ
          = ∑ ℓ : Fin K, a ℓ * ∑ i ∈ Finset.Iic ℓ, Δ i := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← hb_eq ℓ.val ℓ.isLt]
      _ = ∑ ℓ : Fin K, ∑ i : Fin K, if i ≤ ℓ then a ℓ * Δ i else 0 := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun i _ => rfl
            ext i
            simp
      _ = ∑ i : Fin K, ∑ ℓ : Fin K, if i ≤ ℓ then a ℓ * Δ i else 0 := Finset.sum_comm
      _ = ∑ i : Fin K, (∑ ℓ ∈ Finset.Ici i, a ℓ) * Δ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun ℓ _ => rfl
            ext ℓ
            simp
  rw [hswap]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hΔ_nonneg i)

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01679.main := by
  intro K D
  constructor
  · ext x
    constructor
    · intro hx k d
      let v : Fin K → Fin D → ℝ := fun ℓ d' => if k ≤ ℓ ∧ d' = d then 1 else 0
      have hv : v ∈ Ubar K D := by
        refine ⟨fun ℓ d' => ?_, fun ℓ₁ ℓ₂ hℓ d' => ?_⟩
        · dsimp [v]
          split_ifs <;> norm_num
        · dsimp [v]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨le_trans h1.1 hℓ, h1.2⟩
          · norm_num
          · exact le_rfl
      have hdot : dot x v = ∑ ℓ ∈ Finset.Ici k, x ℓ d := by
        unfold dot
        calc
          ∑ ℓ : Fin K, ∑ d' : Fin D, x ℓ d' * v ℓ d'
              = ∑ ℓ : Fin K, if k ≤ ℓ then x ℓ d else 0 := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                by_cases hkℓ : k ≤ ℓ
                · simp [v, hkℓ]
                · simp [v, hkℓ]
          _ = ∑ ℓ ∈ Finset.Ici k, x ℓ d := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun ℓ _ => rfl
                ext ℓ
                simp
      have hle := hx v hv
      rw [hdot] at hle
      simpa using hle
    · intro hx v hv
      unfold dot
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun d _ => ?_
      refine sum_mul_monotone_nonneg (fun k => x k d) (fun k => v k d) ?_ ?_ ?_
      · intro k
        simpa using hx k d
      · intro k
        exact hv.1 k d
      · intro k₁ k₂ hk
        exact hv.2 hk d
  · ext v
    constructor
    · intro hv x hx
      exact hx v hv
    · intro hv
      refine ⟨fun k d => ?_, fun k₁ k₂ hk d => ?_⟩
      · let x : Fin K → Fin D → ℝ := fun ℓ d' => if ℓ = k then (if d' = d then 1 else 0) else 0
        have hdot_eval : ∀ w : Fin K → Fin D → ℝ, dot x w = w k d := by
          intro w
          unfold dot
          simp [x]
        have hx : x ∈ UbarDual K D := by
          intro w hw
          rw [hdot_eval w]
          exact hw.1 k d
        have hle := hv x hx
        rw [hdot_eval v] at hle
        exact hle
      · let x : Fin K → Fin D → ℝ := fun ℓ d' =>
          (if ℓ = k₂ then (if d' = d then 1 else 0) else 0) -
          (if ℓ = k₁ then (if d' = d then 1 else 0) else 0)
        have hdot_eval : ∀ w : Fin K → Fin D → ℝ, dot x w = w k₂ d - w k₁ d := by
          intro w
          unfold dot
          simp [x, sub_mul, Finset.sum_sub_distrib]
        have hx : x ∈ UbarDual K D := by
          intro w hw
          rw [hdot_eval w]
          exact sub_nonneg.mpr (hw.2 hk d)
        have hle := hv x hx
        rw [hdot_eval v] at hle
        exact sub_nonneg.mp hle
