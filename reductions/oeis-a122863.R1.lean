import OMAStatements.S_oeis_a122863

-- Reduction oeis-a122863.R1 of A122863: Smallest integer not the sum of nonzero powers of previous terms.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a122863_R1

open OMA.S_oeis_a122863 Filter
open scoped Topology

/-- Coverage above twice the new term comes from the old attainable set and its translate. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, 2 * a n ≤ k → (k : ℝ) ≤ (1 - ε) * Real.exp (n : ℝ) →
      Rep (terms (n - 1)) k ∨ Rep (terms (n - 1)) (k - a n)

/-- A simultaneous gap of the two sets, below the next power of the new term. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, 0 < k ∧ k < a n ^ 2 ∧ (k : ℝ) < (1 + ε) * Real.exp (n : ℝ) ∧
      ¬ Rep (terms (n - 1)) k ∧ ¬ Rep (terms (n - 1)) (k - a n)

lemma rep_mono {S T : Finset ℕ} {k : ℕ} (hST : S ⊆ T) (h : Rep S k) :
    Rep T k := by
  obtain ⟨U, hU, e, he, heq⟩ := h
  exact ⟨U, hU.trans hST, e, he, heq⟩

private lemma rep_below {S : Finset ℕ} {k : ℕ} (hk : k < leastMissing S) :
    Rep S k := by
  by_cases hzero : k = 0
  · subst k
    exact ⟨∅, by simp, fun _ => 1, by simp, by simp⟩
  by_contra h
  exact (not_le_of_gt hk) (Nat.sInf_le (s := {m : ℕ | 0 < m ∧ ¬ Rep S m})
    ⟨Nat.pos_of_ne_zero hzero, h⟩)

private lemma rep_add_new {S : Finset ℕ} {b k : ℕ} (hb : b ∉ S) (h : Rep S k) :
    Rep (insert b S) (b + k) := by
  obtain ⟨T, hTS, e, he, rfl⟩ := h
  have hbt : b ∉ T := fun hmem => hb (hTS hmem)
  refine ⟨insert b T, ?_, Function.update e b 1, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hTS ht)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp
    · have hne : t ≠ b := fun h => hbt (h ▸ ht)
      rw [Function.update_of_ne hne]
      exact he t ht
  · rw [Finset.sum_insert hbt, Function.update_self, pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hne : t ≠ b := fun h => hbt (h ▸ ht)
    rw [Function.update_of_ne hne]

private lemma rep_old_or_shift {S : Finset ℕ} {b k : ℕ} (hb : 0 < b)
    (hk : k < b ^ 2) (h : Rep (insert b S) k) :
    Rep S k ∨ Rep S (k - b) := by
  obtain ⟨T, hTS, e, he, hsum⟩ := h
  by_cases hbt : b ∈ T
  · have hp : b ^ e b ≤ k := by
      rw [hsum]
      exact Finset.single_le_sum (fun t _ => Nat.zero_le (t ^ e t)) hbt
    have heq : e b = 1 := by
      have hl := he b hbt
      by_contra hne
      have hpow : b ^ 2 ≤ b ^ e b := pow_le_pow_right' (by omega) (by omega)
      omega
    refine Or.inr ⟨T.erase b, ?_, e, ?_, ?_⟩
    · intro t ht
      exact (Finset.mem_insert.mp (hTS (Finset.mem_of_mem_erase ht))).resolve_left
        (Finset.ne_of_mem_erase ht)
    · exact fun t ht => he t (Finset.mem_of_mem_erase ht)
    · have hsplit := Finset.sum_erase_add (f := fun t => t ^ e t) T hbt
      rw [heq, pow_one, ← hsum] at hsplit
      omega
  · refine Or.inl ⟨T, ?_, e, he, hsum⟩
    intro t ht
    exact (Finset.mem_insert.mp (hTS ht)).resolve_left (fun h => hbt (h ▸ ht))

private lemma terms_insert {n : ℕ} (hn : 1 ≤ n) :
    terms n = insert (a n) (terms (n - 1)) := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma bounds (h1 : H1) (h2 : H2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε < (a (n + 1) : ℝ) / Real.exp (n : ℝ) ∧
      (a (n + 1) : ℝ) / Real.exp (n : ℝ) < 1 + ε := by
  filter_upwards [h1 ε hε, h2 ε hε, eventually_ge_atTop (1 : ℕ)] with n hcover hgap hn
  obtain ⟨m, hmpos, hmsq, hmsize, hmold, hmshift⟩ := hgap
  have hold : 0 < a n ∧ ¬ Rep (terms (n - 1)) (a n) :=
    Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ¬ Rep (terms (n - 1)) k}) ⟨m, hmpos, hmold⟩
  have hnew : a n ∉ terms (n - 1) := by
    intro ha
    exact hold.2 ⟨{a n}, by simpa using ha, fun _ => 1, by simp, by simp⟩
  have hm : ¬ Rep (terms n) m := by
    rw [terms_insert hn]
    intro hr
    exact (rep_old_or_shift hold.1 hmsq hr).elim hmold hmshift
  have hnext : 0 < a (n + 1) ∧ ¬ Rep (terms n) (a (n + 1)) :=
    Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ¬ Rep (terms n) k}) ⟨m, hmpos, hm⟩
  have hle : a (n + 1) ≤ m :=
    Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ¬ Rep (terms n) k}) ⟨hmpos, hm⟩
  refine ⟨(lt_div_iff₀ (Real.exp_pos _)).2 ?_, (div_lt_iff₀ (Real.exp_pos _)).2 ?_⟩
  · by_contra! hsmall
    apply hnext.2
    rw [terms_insert hn]
    by_cases hlt : a (n + 1) < a n
    · exact rep_mono (Finset.subset_insert _ _) (rep_below hlt)
    have hchoice : Rep (terms (n - 1)) (a (n + 1)) ∨
        Rep (terms (n - 1)) (a (n + 1) - a n) := by
      by_cases hlt2 : a (n + 1) < 2 * a n
      · exact Or.inr (rep_below (show a (n + 1) - a n < a n by omega))
      exact hcover _ (by omega) hsmall
    rcases hchoice with hrep | hrep
    · exact rep_mono (Finset.subset_insert _ _) hrep
    · have heq : a n + (a (n + 1) - a n) = a (n + 1) := by omega
      simpa only [heq] using rep_add_new hnew hrep
  · exact lt_of_le_of_lt (by exact_mod_cast hle) hmsize

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122863.main := by
  intro h1 h2
  have hshift : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / Real.exp (n : ℝ))
      atTop (nhds 1) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro l hl
      filter_upwards [bounds h1 h2 (sub_pos.mpr hl)] with n hn
      linarith [hn.1]
    · intro u hu
      filter_upwards [bounds h1 h2 (sub_pos.mpr hu)] with n hn
      linarith [hn.2]
  have hnorm : Tendsto (fun n : ℕ => (a n : ℝ) / Real.exp ((n : ℝ) - 1))
      atTop (nhds 1) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hshift
  refine ⟨?_, hnorm⟩
  have hquot := hshift.div hnorm (one_ne_zero : (1 : ℝ) ≠ 0)
  have hratio := (tendsto_const_nhds (x := Real.exp 1)).mul hquot
  simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), mul_one] at hratio
  refine hratio.congr (fun n => ?_)
  dsimp
  rw [Real.exp_sub]
  by_cases hz : a n = 0
  · simp [hz]
  have hnz : (a n : ℝ) ≠ 0 := by exact_mod_cast hz
  field_simp [Real.exp_ne_zero]

end OMA.R_oeis_a122863_R1
