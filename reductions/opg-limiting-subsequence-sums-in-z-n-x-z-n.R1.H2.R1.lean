import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1

/-!
# Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R1.H2.R1

Step `R1.H2` of the Bollobás–Leader conjecture covers small `t` (`1 ≤ t ≤ 4`) for every
`n ≥ t + 1`. In the literature each value of `t` is treated separately:
* `t = 1` (bound `2n - 1`): Eggleton–Erdős / Olson / Gao–Leader; we settle `n = 2` and `n = 3`
  directly in this file and leave `n ≥ 4` as `H1`.
* `t = 2` (bound `3n - 1`): Gao, Li, Peng, Sun, *Electron. J. Combin.* 15 (2008), R117 (`H2`).
* `t = 3` (bound `4n - 1`): Yuan, *Electron. J. Combin.* 16 (2009), R97 (`H3`).
* `t = 4` (bound `5n - 1`): Peng, Qu, Li (`H4`).
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

private lemma mem_subseq {ℓ : ℕ} {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : Fin ℓ → G) (I : Finset (Fin ℓ)) (hI : I.Nonempty) :
    (∑ i ∈ I, a i) ∈ subseqSums a := by
  simp only [subseqSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨I, ⟨Finset.subset_univ _, hI⟩, rfl⟩

private lemma case_n2_t1 (a : Fin 2 → ZMod 2 × ZMod 2) (h0 : 0 ∉ subseqSums a) :
    3 ≤ (subseqSums a).card := by
  have ha0 : a 0 ∈ subseqSums a := by
    simpa using mem_subseq a {0} (Finset.singleton_nonempty 0)
  have ha1 : a 1 ∈ subseqSums a := by
    simpa using mem_subseq a {1} (Finset.singleton_nonempty 1)
  have ha01 : a 0 + a 1 ∈ subseqSums a := by
    have h := mem_subseq a ({0, 1} : Finset (Fin 2)) ⟨0, by simp⟩
    rwa [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h
  have hne0 : a 0 ≠ 0 := fun heq => h0 (heq ▸ ha0)
  have hne1 : a 1 ≠ 0 := fun heq => h0 (heq ▸ ha1)
  have hne01 : a 0 + a 1 ≠ 0 := fun heq => h0 (heq ▸ ha01)
  have h01 : a 0 ≠ a 1 := by
    intro heq
    apply hne01
    rw [heq]
    ext <;> simp [CharTwo.add_self_eq_zero]
  have h0_01 : a 0 ≠ a 0 + a 1 := fun heq => hne1 (by simpa using heq.symm)
  have h1_01 : a 1 ≠ a 0 + a 1 := fun heq => hne0 (by
    have := congrArg (fun x => x - a 1) heq; simpa using this.symm)
  have hsub : ({a 0, a 1, a 0 + a 1} : Finset (ZMod 2 × ZMod 2)) ⊆ subseqSums a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  calc 3 = ({a 0, a 1, a 0 + a 1} : Finset (ZMod 2 × ZMod 2)).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h1_01]
        · simp [h01, h0_01]
    _ ≤ (subseqSums a).card := Finset.card_le_card hsub

private lemma add_self_ne_zero_mod3 {x : ZMod 3 × ZMod 3} (hx : x ≠ 0) : x + x ≠ 0 := by
  intro h
  apply hx
  rcases x with ⟨u, v⟩
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at h ⊢
  revert u v h
  decide

private lemma three_add_eq_zero_mod3 (x : ZMod 3 × ZMod 3) : x + x + x = 0 := by
  rcases x with ⟨u, v⟩
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero]
  revert u v
  decide

private lemma case_n3_t1 (a : Fin 3 → ZMod 3 × ZMod 3) (h0 : 0 ∉ subseqSums a) :
    5 ≤ (subseqSums a).card := by
  have hm : ∀ (I : Finset (Fin 3)), I.Nonempty → (∑ i ∈ I, a i) ∈ subseqSums a :=
    fun I hI => mem_subseq a I hI
  have s0 : a 0 ∈ subseqSums a := by simpa using hm {0} ⟨0, by simp⟩
  have s1 : a 1 ∈ subseqSums a := by simpa using hm {1} ⟨1, by simp⟩
  have s2 : a 2 ∈ subseqSums a := by simpa using hm {2} ⟨2, by simp⟩
  have s01 : a 0 + a 1 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using hm {0, 1} ⟨0, by simp⟩
  have s02 : a 0 + a 2 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using hm {0, 2} ⟨0, by simp⟩
  have s12 : a 1 + a 2 ∈ subseqSums a := by
    simpa [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using hm {1, 2} ⟨1, by simp⟩
  have s012 : a 0 + a 1 + a 2 ∈ subseqSums a := by
    have h := hm ({0, 1, 2} : Finset (Fin 3)) ⟨0, by simp⟩
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), a i = a 0 + a 1 + a 2 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      abel
    rwa [hsum] at h
  have ne0 : a 0 ≠ 0 := fun e => h0 (e ▸ s0)
  have ne1 : a 1 ≠ 0 := fun e => h0 (e ▸ s1)
  have ne2 : a 2 ≠ 0 := fun e => h0 (e ▸ s2)
  have ne01 : a 0 + a 1 ≠ 0 := fun e => h0 (e ▸ s01)
  have ne02 : a 0 + a 2 ≠ 0 := fun e => h0 (e ▸ s02)
  have ne12 : a 1 + a 2 ≠ 0 := fun e => h0 (e ▸ s12)
  have ne012 : a 0 + a 1 + a 2 ≠ 0 := fun e => h0 (e ▸ s012)
  have check5 : ∀ x₁ x₂ x₃ x₄ x₅ : ZMod 3 × ZMod 3,
      x₁ ∈ subseqSums a → x₂ ∈ subseqSums a → x₃ ∈ subseqSums a →
      x₄ ∈ subseqSums a → x₅ ∈ subseqSums a →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₁ ≠ x₅ →
      x₂ ≠ x₃ → x₂ ≠ x₄ → x₂ ≠ x₅ →
      x₃ ≠ x₄ → x₃ ≠ x₅ → x₄ ≠ x₅ →
      5 ≤ (subseqSums a).card := by
    intro x₁ x₂ x₃ x₄ x₅ h₁ h₂ h₃ h₄ h₅ d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
    have hsub : ({x₁, x₂, x₃, x₄, x₅} : Finset (ZMod 3 × ZMod 3)) ⊆ subseqSums a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    calc 5 = ({x₁, x₂, x₃, x₄, x₅} : Finset (ZMod 3 × ZMod 3)).card := by
          simp [Finset.card_insert_of_notMem, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45]
      _ ≤ (subseqSums a).card := Finset.card_le_card hsub
  by_cases h01 : a 0 = a 1
  · have h2_ne_0 : a 2 ≠ a 0 := by
      intro e; apply ne012; rw [← h01, e]; exact three_add_eq_zero_mod3 (a 0)
    have h2_ne_01 : a 2 ≠ a 0 + a 1 := by
      intro e; apply ne02; rw [e, ← h01, ← add_assoc]; exact three_add_eq_zero_mod3 (a 0)
    apply check5 (a 0) (a 0 + a 1) (a 2) (a 0 + a 2) (a 0 + a 1 + a 2) s0 s01 s2 s02 s012
    · intro e; exact ne1 (by simpa using e.symm)
    · exact h2_ne_0.symm
    · intro e; exact ne2 (by simpa using e.symm)
    · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
        _ = 0 := by rw [← e]; abel
    · exact h2_ne_01.symm
    · intro e; apply h2_ne_0; rw [← h01] at e; exact (add_left_cancel e).symm
    · intro e; exact ne2 (by simpa using e.symm)
    · intro e; exact ne0 (by calc a 0 = (a 0 + a 2) - a 2 := by abel
        _ = 0 := by rw [← e]; abel)
    · intro e; apply ne01; calc a 0 + a 1 = (a 0 + a 1 + a 2) - a 2 := by abel
        _ = 0 := by rw [← e]; abel
    · intro e; apply ne1; calc a 1 = (a 0 + a 1 + a 2) - (a 0 + a 2) := by abel
        _ = 0 := by rw [← e]; abel
  · by_cases h02 : a 0 = a 2
    · have h1_ne_02 : a 1 ≠ a 0 + a 2 := by
        intro e; apply ne01; rw [e, ← h02, ← add_assoc]; exact three_add_eq_zero_mod3 (a 0)
      apply check5 (a 0) (a 0 + a 2) (a 1) (a 0 + a 1) (a 0 + a 1 + a 2) s0 s02 s1 s01 s012
      · intro e; exact ne2 (by simpa using e.symm)
      · exact h01
      · intro e; exact ne1 (by simpa using e.symm)
      · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
          _ = 0 := by rw [← e]; abel
      · exact h1_ne_02.symm
      · intro e; exact h01 (by rw [← h02] at e; exact add_left_cancel e)
      · intro e; apply ne1; calc a 1 = (a 0 + a 1 + a 2) - (a 0 + a 2) := by abel
          _ = 0 := by rw [← e]; abel
      · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
          _ = 0 := by rw [← e]; abel)
      · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
          _ = 0 := by rw [← e]; abel
      · intro e; exact ne2 (by simpa using e.symm)
    · by_cases h12 : a 1 = a 2
      · have h0_ne_12 : a 0 ≠ a 1 + a 2 := by
          intro e; apply ne01; rw [e, ← h12]; exact three_add_eq_zero_mod3 (a 1)
        apply check5 (a 1) (a 1 + a 2) (a 0) (a 0 + a 1) (a 0 + a 1 + a 2) s1 s12 s0 s01 s012
        · intro e; exact ne2 (by simpa using e.symm)
        · exact Ne.symm h01
        · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
            _ = 0 := by rw [← e]; abel)
        · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
            _ = 0 := by rw [← e]; abel
        · exact h0_ne_12.symm
        · intro e; exact h01 (by
            have h' : a 1 + a 1 = a 0 + a 1 := by rwa [← h12] at e
            exact (add_right_cancel h').symm)
        · intro e; apply ne0; calc a 0 = (a 0 + a 1 + a 2) - (a 1 + a 2) := by abel
            _ = 0 := by rw [← e]; abel
        · intro e; exact ne1 (by simpa using e.symm)
        · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
            _ = 0 := by rw [← e]; abel
        · intro e; exact ne2 (by simpa using e.symm)
      · by_cases h2_01 : a 2 = a 0 + a 1
        · have h0_ne_12 : a 0 ≠ a 1 + a 2 := by
            intro e; rw [h2_01] at e
            apply add_self_ne_zero_mod3 ne1
            calc a 1 + a 1 = (a 1 + (a 0 + a 1)) - a 0 := by abel
              _ = 0 := by rw [← e]; abel
          have h1_ne_02 : a 1 ≠ a 0 + a 2 := by
            intro e; rw [h2_01] at e
            apply add_self_ne_zero_mod3 ne0
            calc a 0 + a 0 = (a 0 + (a 0 + a 1)) - a 1 := by abel
              _ = 0 := by rw [← e]; abel
          have h02_ne_12 : a 0 + a 2 ≠ a 1 + a 2 := fun e => h01 (add_right_cancel e)
          apply check5 (a 0) (a 1) (a 0 + a 1) (a 0 + a 2) (a 1 + a 2) s0 s1 s01 s02 s12
          · exact h01
          · intro e; exact ne1 (by simpa using e.symm)
          · intro e; exact ne2 (by simpa using e.symm)
          · exact h0_ne_12
          · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
              _ = 0 := by rw [← e]; abel)
          · exact h1_ne_02
          · intro e; exact ne2 (by simpa using e.symm)
          · intro e; exact h12 (add_left_cancel e)
          · intro e; exact h02 (by
              have h' : a 0 + a 1 = a 2 + a 1 := by rw [add_comm (a 1) (a 2)] at e; exact e
              exact add_right_cancel h')
          · exact h02_ne_12
        · apply check5 (a 0) (a 1) (a 2) (a 0 + a 1) (a 0 + a 1 + a 2) s0 s1 s2 s01 s012
          · exact h01
          · exact h02
          · intro e; exact ne1 (by simpa using e.symm)
          · intro e; apply ne12; calc a 1 + a 2 = (a 0 + a 1 + a 2) - a 0 := by abel
              _ = 0 := by rw [← e]; abel
          · exact h12
          · intro e; exact ne0 (by calc a 0 = (a 0 + a 1) - a 1 := by abel
              _ = 0 := by rw [← e]; abel)
          · intro e; apply ne02; calc a 0 + a 2 = (a 0 + a 1 + a 2) - a 1 := by abel
              _ = 0 := by rw [← e]; abel
          · exact h2_01
          · intro e; apply ne01; calc a 0 + a 1 = (a 0 + a 1 + a 2) - a 2 := by abel
              _ = 0 := by rw [← e]; abel
          · intro e; exact ne2 (by simpa using e.symm)

/-- `t = 1` for `n ≥ 4`: every zero-free sequence of length `n` in `ℤ_n²` has at least
`2n - 1` distinct nonempty subsequence sums. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a : Fin (n - 1 + 1) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 2 - 1 ≤ (subseqSums a).card

/-- `t = 2` (Gao–Li–Peng–Sun 2008): every zero-free sequence of length `n + 1` in `ℤ_n²`
(`n ≥ 3`) has at least `3n - 1` distinct nonempty subsequence sums. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 3 - 1 ≤ (subseqSums a).card

/-- `t = 3` (Yuan 2009): every zero-free sequence of length `n + 2` in `ℤ_n²`
(`n ≥ 4`) has at least `4n - 1` distinct nonempty subsequence sums. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a : Fin (n - 1 + 3) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 4 - 1 ≤ (subseqSums a).card

/-- `t = 4`: every zero-free sequence of length `n + 3` in `ℤ_n²`
(`n ≥ 5`) has at least `5n - 1` distinct nonempty subsequence sums. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ a : Fin (n - 1 + 4) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 5 - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.H2 := by
  intro h1 h2 h3 h4 n t ht1 ht4 htn a h0
  have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hn2 : 2 ≤ n := by omega
    by_cases h2n : n = 2
    · subst h2n; exact case_n2_t1 a h0
    · by_cases h3n : n = 3
      · subst h3n; exact case_n3_t1 a h0
      · exact h1 n (by omega) a h0
  · exact h2 n (by omega) a h0
  · exact h3 n (by omega) a h0
  · exact h4 n (by omega) a h0

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1
