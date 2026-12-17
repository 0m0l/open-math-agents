import OMAStatements.S_arxiv_2004_01679
import Mathlib

/-!
Proof of arxiv-2004.01679. Coordinatewise, `∑ x_ℓ v_ℓ ≥ 0` for every nondecreasing nonnegative
`v` iff all tail sums of `x` are nonnegative: the tail sum at `k` is the pairing with the
indicator of `{ℓ ≥ k}` in one coordinate, and conversely Abel summation (by induction on `K`,
peeling off `v₀ ∑ x` and recursing on `v_{ℓ+1} - v₀`) expresses the pairing through tail sums.
For the bidual, `e_{j,d}` and `e_{j,d} - e_{i,d}` (`i ≤ j`) have nonnegative tail sums, and
pairing with them gives `v_j d ≥ 0` and `v_i d ≤ v_j d`.
-/

open OMA.S_arxiv_2004_01679

namespace OMA.P_arxiv_2004_01679

/-- Abel summation, one coordinate. -/
theorem abel : ∀ (K : ℕ) (f g : Fin K → ℝ), Monotone g → (∀ k, 0 ≤ g k) →
    (∀ k, 0 ≤ ∑ ℓ, if k ≤ ℓ then f ℓ else 0) → 0 ≤ ∑ ℓ, f ℓ * g ℓ := by
  intro K
  induction K with
  | zero => intros; simp
  | succ K ih =>
    intro f g hg hg0 hf
    have htot : 0 ≤ ∑ ℓ, f ℓ := by
      have := hf 0
      simpa using this
    have hrest : 0 ≤ ∑ ℓ : Fin K, f ℓ.succ * (g ℓ.succ - g 0) := by
      apply ih (fun ℓ => f ℓ.succ) (fun ℓ => g ℓ.succ - g 0)
      · intro a b hab
        simp only
        linarith [hg (Fin.succ_le_succ_iff.2 hab)]
      · intro k
        linarith [hg (Fin.zero_le k.succ)]
      · intro k
        have := hf k.succ
        rw [Fin.sum_univ_succ] at this
        simp only [Fin.succ_le_succ_iff] at this
        have h0 : ¬ (k.succ ≤ (0 : Fin (K + 1))) := by
          simp
        rw [if_neg h0, zero_add] at this
        exact this
    have e : ∑ ℓ, f ℓ * g ℓ = g 0 * ∑ ℓ, f ℓ + ∑ ℓ : Fin K, f ℓ.succ * (g ℓ.succ - g 0) := by
      have h1 : ∑ ℓ : Fin K, f ℓ.succ * (g ℓ.succ - g 0) =
          ∑ ℓ : Fin K, f ℓ.succ * g ℓ.succ - g 0 * ∑ ℓ : Fin K, f ℓ.succ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
      ring
    rw [e]
    have := mul_nonneg (hg0 0) htot
    linarith

theorem tail_apply {K D : ℕ} (x : Fin K → Fin D → ℝ) (k : Fin K) (d : Fin D) :
    (∑ ℓ ∈ Finset.Ici k, x ℓ) d = ∑ ℓ, if k ≤ ℓ then x ℓ d else 0 := by
  rw [Finset.sum_apply, ← Finset.sum_filter]
  congr 1
  ext ℓ; simp

theorem dual_eq (K D : ℕ) :
    UbarDual K D = {x | ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Finset.Ici k, x ℓ} := by
  ext x
  simp only [UbarDual, Set.mem_setOf_eq]
  constructor
  · intro h k d
    let v : Fin K → Fin D → ℝ := fun ℓ e => if k ≤ ℓ ∧ e = d then 1 else 0
    have hv : v ∈ Ubar K D := by
      refine ⟨fun ℓ e => ?_, fun a b hab e => ?_⟩
      · simp only [v, Pi.zero_apply]; split_ifs <;> norm_num
      · simp only [v]
        by_cases h1 : k ≤ a ∧ e = d
        · rw [if_pos h1, if_pos ⟨h1.1.trans hab, h1.2⟩]
        · rw [if_neg h1]; split_ifs <;> norm_num
    have := h v hv
    simp only [dot, v] at this
    rw [Pi.zero_apply, tail_apply]
    convert this using 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_eq_single d]
    · by_cases hk : k ≤ ℓ <;> simp [hk]
    · intro e _ he; simp [he]
    · simp
  · intro h v hv
    simp only [dot]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro d _
    apply abel K (fun ℓ => x ℓ d) (fun ℓ => v ℓ d)
    · intro a b hab; exact hv.2 hab d
    · intro k; exact hv.1 k d
    · intro k
      have := h k d
      rwa [Pi.zero_apply, tail_apply] at this

theorem single_tail {K D : ℕ} (m j : Fin K) (e d : Fin D) :
    (∑ ℓ, if m ≤ ℓ then (if ℓ = j ∧ e = d then (1 : ℝ) else 0) else 0) =
      if m ≤ j ∧ e = d then 1 else 0 := by
  rw [Finset.sum_eq_single j]
  · by_cases h1 : m ≤ j <;> by_cases h2 : e = d <;> simp [h1, h2]
  · intro b _ hb; simp [hb]
  · simp

theorem single_dot {K D : ℕ} (j : Fin K) (d : Fin D) (w : Fin K → Fin D → ℝ) :
    (∑ ℓ, ∑ e, (if ℓ = j ∧ e = d then (1 : ℝ) else 0) * w ℓ e) = w j d := by
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

end OMA.P_arxiv_2004_01679

open OMA.P_arxiv_2004_01679 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01679.main := by
  intro K D
  refine ⟨dual_eq K D, ?_⟩
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hv x hx
    exact hx v hv
  · intro h
    -- the test vectors `e_{j,d} - c • e_{i,d}`
    have test : ∀ (i j : Fin K) (d : Fin D) (c : ℝ), (c = 0 ∨ (c = 1 ∧ i ≤ j)) →
        c * v i d ≤ v j d := by
      intro i j d c hc
      let x : Fin K → Fin D → ℝ := fun ℓ e =>
        (if ℓ = j ∧ e = d then 1 else 0) - c * (if ℓ = i ∧ e = d then 1 else 0)
      have hx : x ∈ UbarDual K D := by
        rw [dual_eq]
        intro m e
        rw [Pi.zero_apply, tail_apply]
        have hsplit : ∀ ℓ, (if m ≤ ℓ then x ℓ e else 0) =
            (if m ≤ ℓ then (if ℓ = j ∧ e = d then (1 : ℝ) else 0) else 0) -
              c * (if m ≤ ℓ then (if ℓ = i ∧ e = d then (1 : ℝ) else 0) else 0) := by
          intro ℓ; simp only [x]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun ℓ _ => hsplit ℓ, Finset.sum_sub_distrib, ← Finset.mul_sum,
          single_tail, single_tail]
        rcases hc with rfl | ⟨rfl, hij⟩
        · simp only [zero_mul, sub_zero]; split_ifs <;> norm_num
        · by_cases h1 : m ≤ i ∧ e = d
          · rw [if_pos h1, if_pos ⟨h1.1.trans hij, h1.2⟩]; norm_num
          · rw [if_neg h1]; split_ifs <;> norm_num
      have := h x hx
      have hdot : dot x v = v j d - c * v i d := by
        simp only [dot, x, sub_mul, Finset.sum_sub_distrib, mul_assoc]
        rw [single_dot]
        congr 1
        rw [← single_dot i d v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Finset.mul_sum]
      rw [hdot] at this
      linarith
    refine ⟨fun k d => ?_, fun a b hab d => ?_⟩
    · have := test k k d 0 (Or.inl rfl)
      simpa using this
    · have := test a b d 1 (Or.inr ⟨rfl, hab⟩)
      simpa using this
