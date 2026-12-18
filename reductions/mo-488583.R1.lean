import OMAStatements.S_mo_488583

open OMA.S_mo_488583 Finset Filter MeasureTheory
open scoped Topology

namespace OMA.R_mo_488583_R1

private theorem characterization {M : Type*} [Dist M] {n k : ℕ} (x : Fin n → M) :
    HasCliqueComponent x k ↔
      ∃ S : Finset (Fin n), S.card = k + 1 ∧
        (∀ i ∈ S, ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
        ∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i := by
  classical
  constructor
  · rintro ⟨S, hS, _, isolated⟩
    refine ⟨S, hS, ?_, fun j hj i hi h => isolated i hi j hj (Or.inr h)⟩
    intro i hi j
    have inside {u} (h : chooses x k i u) : u ∈ S := by
      by_contra hu
      exact isolated i hi u hu (Or.inl h)
    refine ⟨fun h => ⟨inside h, h.1⟩, ?_⟩
    rintro ⟨hj, hij⟩
    by_contra missed
    let key (l : Fin n) : ℝ ×ₗ Fin n := toLex (dist (x i) (x l), l)
    let T := univ.filter fun l : Fin n => i ≠ l ∧ ¬ chooses x k i l
    have hjT : j ∈ T := by simpa [T] using And.intro hij missed
    obtain ⟨r, hr, least⟩ := T.exists_min_image key ⟨j, hjT⟩
    have hr' : i ≠ r ∧ ¬ chooses x k i r := (mem_filter.mp hr).2
    let U := univ.filter fun l : Fin n => l ≠ i ∧ key l < key r
    have before {l} (hl : l ∈ U) : chooses x k i l := by
      have hl' := (mem_filter.mp hl).2
      by_contra hn
      have hlT : l ∈ T := by simpa [T] using And.intro hl'.1.symm hn
      exact hl'.2.not_ge (least l hlT)
    have sub : U ⊆ (S.erase i).erase j := by
      intro l hl
      have ch := before hl
      exact mem_erase.mpr ⟨fun e => missed (e ▸ ch), mem_erase.mpr ⟨ch.1.symm, inside ch⟩⟩
    have hc := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi, hS] at hc
    apply hr'.2
    refine ⟨hr'.1, ?_⟩
    have kpos : 0 < k := by
      have := one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
      omega
    simpa [U, key, Prod.Lex.toLex_lt_toLex] using (show U.card < k by omega)
  · rintro ⟨S, hs, out, noIn⟩
    refine ⟨S, hs, fun i hi j hj hij => Or.inl ((out i hi j).mpr ⟨hj, hij⟩), ?_⟩
    intro i hi j hj h
    exact h.elim (fun h => hj ((out i hi j).mp h).1) (noIn j hj i hi)

private theorem uniform_probability (n : ℕ) : IsProbabilityMeasure (unitSamples n) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold unitSamples
  infer_instance

/-- In a block of 3(k+1) consecutive ordered samples, each short internal
gap is at most s and each gap separating two successive groups exceeds k*s. -/
def H1 : Prop := ∀ n k : ℕ, 0 < k → {x : Fin n → ℝ |
  ∃ (σ : Equiv.Perm (Fin n)) (b : ℕ) (s : ℝ),
    Monotone (x ∘ σ) ∧ b + 3 * (k + 1) ≤ n ∧ 0 < s ∧
    ∀ i j : Fin n, j.val = i.val + 1 → b ≤ i.val → j.val < b + 3 * (k + 1) →
      if j.val = b + k + 1 ∨ j.val = b + 2 * (k + 1) then
        (k : ℝ) * s < x (σ j) - x (σ i)
      else x (σ j) - x (σ i) ≤ s} ⊆ {x | HasCliqueComponent x k}

/-- Uniform order spacings give the isolated-block certificate with this probability. -/
def H2 : Prop := ∀ n k : ℕ, 0 < k →
  1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤
  ((unitSamples n) {x : Fin n → ℝ |
  ∃ (σ : Equiv.Perm (Fin n)) (b : ℕ) (s : ℝ),
    Monotone (x ∘ σ) ∧ b + 3 * (k + 1) ≤ n ∧ 0 < s ∧
    ∀ i j : Fin n, j.val = i.val + 1 → b ≤ i.val → j.val < b + 3 * (k + 1) →
      if j.val = b + k + 1 ∨ j.val = b + 2 * (k + 1) then
        (k : ℝ) * s < x (σ j) - x (σ i)
      else x (σ j) - x (σ i) ≤ s}).toReal

theorem main : H1 → H2 → type_of% @OMA.S_mo_488583.main := by
  intro geometry spacings
  refine ⟨fun _ _ _ _ x => characterization x, ?_⟩
  have lower (n k : ℕ) (hk : 0 < k) :
      1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k := by
    let := uniform_probability n
    apply (spacings n k hk).trans
    exact measureReal_mono (μ := unitSamples n) (geometry n k hk)
  refine ⟨lower, ?_⟩
  intro k hk
  have hbase : 0 < 1 - Real.exp (-1) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num
  have hpos : 0 < blockProbability k := by unfold blockProbability; positivity
  have hle : blockProbability k ≤ 1 := by
    unfold blockProbability
    apply mul_le_one₀ _ (Real.exp_pos _).le
    · rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
    · exact pow_le_one₀ hbase.le (by linarith [Real.exp_pos (-1)])
  have geom := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hle)
    (sub_lt_self 1 hpos)).comp (Nat.tendsto_div_const_atTop (n := 3 * (k + 1)) (by positivity))
  have lim : Tendsto (fun n : ℕ => 1 - (1 - blockProbability k) ^ (n / (3 * (k+1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub geom
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds (fun n => lower n k hk)
  intro n
  let := uniform_probability n
  exact measureReal_le_one

end OMA.R_mo_488583_R1
