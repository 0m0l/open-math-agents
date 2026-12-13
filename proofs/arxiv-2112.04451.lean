import OMAStatements.S_arxiv_2112_04451
import Mathlib

theorem OMA.avg_2112 (d : List Bool → ℝ) (hd : ∀ s, 2 * d s = d (s ++ [false]) + d (s ++ [true])) :
    ∀ (l : ℕ) (σ : List Bool), ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) = 2 ^ l * d σ := by
  intro l
  induction l with
  | zero => intro σ; simp
  | succ l ih =>
    intro σ
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have e : ∀ (b : Bool) (τ : Fin l → Bool),
        σ ++ List.ofFn ((Fin.consEquiv fun _ => Bool) (b, τ)) = (σ ++ [b]) ++ List.ofFn τ := by
      intro b τ
      simp [Fin.consEquiv, List.ofFn_succ]
    simp only [e, ih]
    rw [pow_succ]
    linear_combination (-(2 : ℝ) ^ l) * hd σ

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hd hσ
  classical
  set l := OMA.S_arxiv_2112_04451.len δ k with hl
  have hsum := OMA.avg_2112 d hd.2 l σ
  set S := Finset.univ.filter fun τ : Fin l → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  set T := Finset.univ.filter fun τ : Fin l → Bool => ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  have hST : (S.card : ℝ) + T.card = 2 ^ l := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin l → Bool))) (fun τ => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hT : (T.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ l * d σ := by
    rw [← hsum]
    calc (T.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ T, (δ : ℝ) * d σ := by simp
      _ ≤ ∑ τ ∈ T, d (σ ++ List.ofFn τ) := by
          apply Finset.sum_le_sum
          intro τ hτ
          simp only [T, Finset.mem_filter] at hτ
          linarith [hτ.2]
      _ ≤ ∑ τ, d (σ ++ List.ofFn τ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun τ => hd.1 _)
  have hδr : (1 : ℝ) < δ := by exact_mod_cast hδ
  have hT' : (T.card : ℝ) * δ ≤ 2 ^ l := by
    have := hT
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hσ
  have hlen : ((k : ℝ) + 1) / (1 - 1 / (δ : ℝ)) ≤ l := by
    have hq : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (l : ℚ) := by
      rw [hl]; exact Nat.le_ceil _
    have := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at this
    exact this
  have hpos : 0 < 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hδr
    linarith
  have hl2 : (l : ℝ) + 1 ≤ 2 ^ l := by
    have := Nat.lt_two_pow_self (n := l)
    have : (l : ℝ) < 2 ^ l := by exact_mod_cast this
    have h2 : ((l + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at h2; exact h2
  have hk1 : (k : ℝ) + 1 ≤ l * (1 - 1 / (δ : ℝ)) := by
    rwa [div_le_iff₀ hpos] at hlen
  have hS : (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) ≤ S.card := by
    have hTle : (T.card : ℝ) ≤ 2 ^ l / δ := by
      rw [le_div_iff₀ (by linarith)]; exact hT'
    have : (2 : ℝ) ^ l * (1 - 1 / (δ : ℝ)) = 2 ^ l - 2 ^ l / δ := by ring
    rw [this]
    linarith
  have : (k : ℝ) < S.card := by
    nlinarith
  exact_mod_cast this.le
