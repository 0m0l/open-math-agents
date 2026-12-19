import OMAStatements.S_mo_513849

/-!
Credit: @bigdegenenergy.

Use `j = 3`. Every bipartite color class replaces a ternary coordinate by a binary
one in the injective vertex labeling. If at least half the classes are bipartite,
the resulting density bound decays exponentially. Only the case with fewer than
half the color classes bipartite is left as an assumption.
-/

namespace OMA.R_mo_513849_R2

open OMA.S_mo_513849 (F Good)

/-- Mixed-alphabet bound for a specified subset of bipartite classes.
Neither symmetry nor triangle-freeness is needed for this bound. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k) (s : Finset (Fin k)),
    (∀ i : Fin k, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b) →
    (∀ i ∈ s, ∃ f : Fin n → Fin 2, ∀ a b, a ≠ b → c a b = i → f a ≠ f b) →
    n ≤ 2 ^ s.card * 3 ^ (k - s.card)

/-- Open remainder: a uniform density bound for colorings with strictly fewer than
half of their classes bipartite. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    ∀ (k n : ℕ), K ≤ k → ∀ c : Fin n → Fin n → Fin k,
      (∀ a b, c a b = c b a) →
      (∀ (i : Fin k) (a b d : Fin n), a ≠ b → b ≠ d → a ≠ d →
        ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) →
      (∀ i : Fin k, ∃ f : Fin n → Fin 3, ∀ a b, a ≠ b → c a b = i → f a ≠ f b) →
      (¬ ∃ s : Finset (Fin k), k ≤ 2 * s.card ∧
        (∀ i ∈ s, ∃ f : Fin n → Fin 2, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)) →
      (n : ℝ) / (3 : ℝ) ^ k < ε

theorem mixed_alphabet_bound : H1 := by
  classical
  intro k n c s h₃ h₂
  have h₂' (i : ↥s) := h₂ i.val i.property
  choose f₂ hf₂ using h₂'
  choose f₃ hf₃ using h₃
  let label (a : Fin n) : (↥s → Fin 2) × (↥(sᶜ) → Fin 3) :=
    (fun i => f₂ i a, fun i => f₃ i.val a)
  have hinj : Function.Injective label := by
    intro a b hab
    by_contra hne
    by_cases hi : c a b ∈ s
    · let i : ↥s := ⟨c a b, hi⟩
      exact hf₂ i a b hne rfl (congrArg (fun x => x.1 i) hab)
    · let i : ↥(sᶜ) := ⟨c a b, Finset.mem_compl.mpr hi⟩
      exact hf₃ (c a b) a b hne rfl (congrArg (fun x => x.2 i) hab)
  have hc := Fintype.card_le_of_injective label hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_compl] using hc

private theorem good_at_sup (h₁ : H1) (k : ℕ) : Good 3 k (F 3 k) := by
  have hn : ({n | Good 3 k n} : Set ℕ).Nonempty := by
    refine ⟨0, ?_⟩
    change Good 3 k 0
    exact ⟨fun a _ => a.elim0, fun a => a.elim0, fun _ a => a.elim0,
      fun _ => ⟨Fin.elim0, fun a => a.elim0⟩⟩
  have hb : BddAbove ({n | Good 3 k n} : Set ℕ) := by
    refine ⟨3 ^ k, ?_⟩
    intro n hn'
    change Good 3 k n at hn'
    obtain ⟨c, _, _, h₃⟩ := hn'
    have hbip : ∀ i ∈ (∅ : Finset (Fin k)), ∃ f : Fin n → Fin 2,
        ∀ a b, a ≠ b → c a b = i → f a ≠ f b := by simp
    simpa using h₁ k n c ∅ h₃ hbip
  exact Nat.sSup_mem hn hb

theorem main : H1 → H2 → type_of% @OMA.S_mo_513849.main := by
  intro h₁ h₂
  refine ⟨3, by norm_num, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := h₂ ε hε
  have hp : Filter.Tendsto (fun m : ℕ => (2 / 3 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hp ε hε
  refine ⟨max K (2 * M), ?_⟩
  intro k hk
  have hKk : K ≤ k := (le_max_left _ _).trans hk
  have hMk : 2 * M ≤ k := (le_max_right _ _).trans hk
  change dist ((F 3 k : ℝ) / (3 : ℝ) ^ k) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  obtain ⟨c, hsym, htri, h₃⟩ := good_at_sup h₁ k
  by_cases h : ∃ s : Finset (Fin k), k ≤ 2 * s.card ∧
      (∀ i ∈ s, ∃ f : Fin (F 3 k) → Fin 2, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)
  · obtain ⟨s, hs, h₂s⟩ := h
    have hsle : s.card ≤ k := by simpa using Finset.card_le_univ s
    have hMs : M ≤ s.card := by omega
    have hb : (F 3 k : ℝ) ≤ (2 : ℝ) ^ s.card * (3 : ℝ) ^ (k - s.card) := by
      exact_mod_cast h₁ k (F 3 k) c s h₃ h₂s
    have hsplit : (3 : ℝ) ^ k = (3 : ℝ) ^ s.card * (3 : ℝ) ^ (k - s.card) := by
      rw [← pow_add, Nat.add_sub_of_le hsle]
    have hsmall := hM M le_rfl
    change dist ((2 / 3 : ℝ) ^ M) 0 < ε at hsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    calc
      (F 3 k : ℝ) / (3 : ℝ) ^ k ≤
          (2 : ℝ) ^ s.card * (3 : ℝ) ^ (k - s.card) / (3 : ℝ) ^ k := by
        exact div_le_div_of_nonneg_right hb (by positivity)
      _ = (2 / 3 : ℝ) ^ s.card := by
        rw [hsplit, div_pow, mul_div_mul_right _ _ (by positivity)]
      _ ≤ (2 / 3 : ℝ) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hMs
      _ < ε := hsmall
  · exact hK k (F 3 k) hKk c hsym htri h₃ h

end OMA.R_mo_513849_R2
