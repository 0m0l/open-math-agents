import OMAReductions.R_oeis_a306698_R1
import Mathlib

-- Reduction oeis-a306698.R1.H2.R2 of step oeis-a306698.R1.H2
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a306698_R1_H2_R2

-- The low-term descent in note #155115 (@rgoldman73-dev) and the longer
-- runs discussed by @joce motivate the use of the *last* visit below.
open OMA.S_oeis_a306698

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a306698.R1.H1.lean#L11-L23 (via LTS Wiki)
theorem invariant (n : ℕ) :
    (n % 3 = 0 ∧ sequence n % 3 = 0) ∨ (n % 3 = 1 ∧ sequence n % 3 = 1) ∨
      (n % 3 = 2 ∧ sequence n % 3 = 0) := by
  induction n with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hs : sequence (n + 1) = if 2 * (n + 1) < sequence n ∧ sequence n - 2 * (n + 1) ∉ (state n).2
        then sequence n - 2 * (n + 1) else sequence n + (n + 1) := rfl
    rw [hs]
    split_ifs with h
    · have := h.1
      omega
    · omega

lemma transition (n : ℕ) :
    sequence (n+1) =
      if 2*(n+1) < sequence n ∧ sequence n - 2*(n+1) ∉ (state n).2
      then sequence n - 2*(n+1) else sequence n + (n+1) := rfl

lemma seen (n z : ℕ) : z ∈ (state n).2 ↔ ∃ j ≤ n, sequence j = z := by
  induction n with
  | zero => simp [OMA.S_oeis_a306698.sequence, state, eq_comm]
  | succ n ih =>
    change z ∈ insert (sequence (n+1)) (state n).2 ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨j,hj,e⟩)
      · exact ⟨_, le_rfl, h.symm⟩
      · exact ⟨j, Nat.le_succ_of_le hj, e⟩
    · rintro ⟨j,hj,e⟩
      by_cases h : j = n+1
      · subst j
        exact Or.inl e.symm
      · exact Or.inr ⟨j, by omega, e⟩

/-- After time z a visit to z must be its first visit. -/
lemma fresh_small {n z : ℕ} (e : sequence (n+1) = z) (hz : z < n+1) :
    z ∉ (state n).2 := by
  rw [transition] at e
  split at e
  · rename_i h
    rw [← e]
    exact h.2
  · omega

/-- In fact the sequence tends to infinity. The same finite bound on first
visits works on all three index classes. -/
lemma escape (M : ℕ) : ∃ N, ∀ n ≥ N, M < sequence n := by
  classical
  let f := fun z => if h : z ∈ Set.range sequence then Nat.find h else 0
  let B := (Finset.range (M+1)).sup f
  refine ⟨B+M+1, ?_⟩
  rintro (_ | n) h
  · omega
  by_contra! small
  let z := sequence (n+1)
  have hz : z ∈ Set.range sequence := ⟨_, rfl⟩
  have hf : f z ≤ B := Finset.le_sup (f := f) (Finset.mem_range.mpr (by change sequence (n+1) < M+1; omega))
  have he : sequence (f z) = z := by
    simp only [f, dif_pos hz]
    exact Nat.find_spec hz
  exact fresh_small (z := z) (n := n) rfl (by dsimp [z]; omega)
    ((seen n z).mpr ⟨f z, by omega, he⟩)

lemma above {m : ℕ} (hm : m % 3 = 0 ∨ m % 3 = 1) :
    ∃ y, m < y ∧ y % 3 = m % 3 ∧ y ∈ Set.range sequence := by
  obtain ⟨N, hN⟩ := escape m
  let n := 3*N + m%3
  refine ⟨sequence n, hN n (by unfold n; omega), ?_, n, rfl⟩
  have h := invariant n
  unfold n at *
  omega

lemma last_visit {y : ℕ} (hy : y ∈ Set.range sequence) :
    ∃ t, sequence t = y ∧ ∀ j > t, sequence j ≠ y := by
  obtain ⟨N, hN⟩ := escape y
  let A := (Finset.range N).filter fun j => sequence j = y
  have ha : A.Nonempty := by
    obtain ⟨j,hj⟩ := hy
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hj⟩⟩
    exact lt_of_not_ge fun h => (ne_of_gt (hN j h)) hj
  refine ⟨A.max' ha, (Finset.mem_filter.mp (A.max'_mem ha)).2, ?_⟩
  intro j hj e
  have hlt : j < N := lt_of_not_ge fun h => (ne_of_gt (hN j h)) e
  exact (not_le.mpr hj) (Finset.le_max' A j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,e⟩))

lemma take_sub {n z : ℕ} (h : sequence n = z + 2*(n+1)) (hp : 0 < z)
    (hf : z ∉ (state n).2) : sequence (n+1) = z := by
  rw [transition, h, Nat.add_sub_cancel, if_pos ⟨by omega, hf⟩]

lemma no_approach {m : ℕ} (hp : 0 < m) (hm : m ∉ Set.range sequence) (n : ℕ) :
    sequence n ≠ m + 2*(n+1) := by
  intro h
  apply hm
  refine ⟨n+1, take_sub h hp ?_⟩
  intro he
  obtain ⟨j,_,hj⟩ := (seen n m).mp he
  exact hm ⟨j,hj⟩

lemma step_cases (n : ℕ) :
    (2*(n+1) < sequence n ∧ sequence (n+1) + 2*(n+1) = sequence n) ∨
    (sequence (n+1) = sequence n + (n+1) ∧
      (2*(n+1) < sequence n → sequence n - 2*(n+1) ∈ (state n).2)) := by
  rw [transition]
  split
  · rename_i h
    exact Or.inl ⟨h.1, Nat.sub_add_cancel h.1.le⟩
  · rename_i h
    exact Or.inr ⟨rfl, fun hlt => Classical.byContradiction fun hn => h ⟨hlt,hn⟩⟩

/-- If two additions follow y then the next subtraction would find y-3.
One addition and a subtraction followed by an addition revisit y. -/
lemma last_exit {t y : ℕ} (ht : sequence t = y) (hy : 3 < y)
    (hl : ∀ j > t, sequence j ≠ y) (hg : y-3 ∉ Set.range sequence) :
    (2*(t+1) < y ∧ sequence (t+1) + 2*(t+1) = y) ∨
    (3*t+9 < y ∧ y-2*(t+1) ∈ (state t).2 ∧
     sequence (t+2)+t+3 = y ∧ sequence (t+3)+3*t+9 = y) := by
  rcases step_cases t with ⟨a,b⟩ | ⟨a,b⟩
  · left; omega
  right
  have s := step_cases (t+1)
  rw [show t+1+1 = t+2 by omega] at s
  rcases s with ⟨c,d⟩ | ⟨c,_⟩
  · have s := step_cases (t+2)
    rw [show t+2+1 = t+3 by omega] at s
    rcases s with ⟨e,f⟩ | ⟨e,_⟩
    · have h : 3*t+9 < y := by omega
      rw [ht] at b
      exact ⟨h,b (by omega),by omega,by omega⟩
    · exact (hl (t+3) (by omega) (by omega)).elim
  · exact (no_approach (by omega) hg (t+2) (by omega)).elim

/-- The low-visit criterion does not require a first or last visit. -/
lemma cutoff {n : ℕ} (hp : 3 < sequence n) (hs : sequence n ≤ 2*(n+1)) :
    sequence n - 3 ∈ Set.range sequence := by
  by_contra hg
  obtain ⟨t,ht,hl⟩ := last_visit (show sequence n ∈ Set.range sequence from ⟨_,rfl⟩)
  have hn : n ≤ t := le_of_not_gt fun h => hl n h rfl
  rcases last_exit ht hp hl hg with h | h <;> omega

/-- A fresh intermediate value remains available one step later if the
newly inserted term is different. -/
lemma still_fresh {n z : ℕ} (h : z ∉ (state n).2) (e : z ≠ sequence (n+1)) :
    z ∉ (state (n+1)).2 := by
  change z ∉ insert (sequence (n+1)) (state n).2
  rw [Finset.mem_insert]
  exact fun he => he.elim e h

/-- The tests all refer to the same prefix of the trajectory. The three
lines correspond respectively to the words -+-, +-- and ---. -/
lemma line_hit {m n : ℕ} (hp : 0 < m) (hn : m ≤ n)
    (h : ((sequence n = m+3*n+6 ∧ m+n+4 ∉ (state n).2) ∨
      (sequence n = m+3*n+9 ∧ m+n+7 ∈ (state n).2 ∧ m+2*n+6 ∉ (state n).2) ∨
      (sequence n = m+6*n+12 ∧ m+4*n+10 ∉ (state n).2 ∧ m+2*n+6 ∉ (state n).2))) :
    m ∈ Set.range sequence := by
  by_contra hm
  apply no_approach hp hm (n+2)
  rcases h with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have e : sequence (n+1) = m+n+4 := take_sub (by omega) (by omega) b
    have s := step_cases (n+1)
    rw [show n+1+1 = n+2 by omega] at s
    omega
  · have e : sequence (n+1) = sequence n + (n+1) := by
      rw [transition, if_neg]
      intro hsub
      apply hsub.2
      rwa [show sequence n - 2*(n+1) = m+n+7 by omega]
    have f := still_fresh c (by omega)
    have g : sequence (n+2) = m+2*n+6 :=
      take_sub (n := n+1) (by omega) (by omega) f
    omega
  · have e : sequence (n+1) = m+4*n+10 := take_sub (by omega) (by omega) b
    have f := still_fresh c (by omega)
    have g : sequence (n+2) = m+2*n+6 :=
      take_sub (n := n+1) (by omega) (by omega) f
    omega

/-- An immediate downward exit from y, leaving the gap open at y+3.
Find a later intersection with one of the three indicated lines. -/
def H1 : Prop :=
  ∀ t y : ℕ, sequence t = y → 3 < y → 2*(t+1) < y →
    sequence (t+1) + 2*(t+1) = y →
    (∀ j, t < j → j ≤ y → sequence j ≠ y) →
    y-3 ∉ (state (y+3)).2 →
    let m := y-3
    ∃ n ≥ y, ((sequence n = m+3*n+6 ∧ m+n+4 ∉ (state n).2) ∨
      (sequence n = m+3*n+9 ∧ m+n+7 ∈ (state n).2 ∧ m+2*n+6 ∉ (state n).2) ∨
      (sequence n = m+6*n+12 ∧ m+4*n+10 ∉ (state n).2 ∧ m+2*n+6 ∉ (state n).2))

/-- A blocked first subtraction followed by two downward steps.
This exit requires the stronger bound 3t+9 < y. -/
def H2 : Prop :=
  ∀ t y : ℕ, sequence t = y → 3 < y → 3*t+9 < y →
    y-2*(t+1) ∈ (state t).2 → sequence (t+2)+t+3 = y →
    sequence (t+3)+3*t+9 = y →
    (∀ j, t < j → j ≤ y → sequence j ≠ y) →
    y-3 ∉ (state (y+3)).2 →
    let m := y-3
    ∃ n ≥ y, ((sequence n = m+3*n+6 ∧ m+n+4 ∉ (state n).2) ∨
      (sequence n = m+3*n+9 ∧ m+n+7 ∈ (state n).2 ∧ m+2*n+6 ∉ (state n).2) ∨
      (sequence n = m+6*n+12 ∧ m+4*n+10 ∉ (state n).2 ∧ m+2*n+6 ∉ (state n).2))

theorem main : H1 → H2 → OMA.R_oeis_a306698_R1.H2 := by
  classical
  intro h₁ h₂ m hm
  change m % 3 = 0 ∨ m % 3 = 1 at hm
  by_contra miss
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => miss ⟨0, by rw [e]; rfl⟩
  have ex := above hm
  let y := Nat.find ex
  obtain ⟨hlt,hmod,hy⟩ : m < y ∧ y % 3 = m % 3 ∧ y ∈ Set.range OMA.S_oeis_a306698.sequence :=
    Nat.find_spec ex
  have gap : m ≤ y-3 ∧ 3 < y := by omega
  have hg : y-3 ∉ Set.range OMA.S_oeis_a306698.sequence := by
    intro h
    have hne : y-3 ≠ m := fun he => miss (he ▸ h)
    have hle : y ≤ y-3 := Nat.find_min' ex ⟨by omega, by omega, h⟩
    omega
  have hf : y-3 ∉ (state (y+3)).2 := by
    intro h
    obtain ⟨j,_,e⟩ := (seen _ _).mp h
    exact hg ⟨_,e⟩
  obtain ⟨t, ht, hl⟩ := last_visit hy
  have hl' : ∀ j, t < j → j ≤ y → sequence j ≠ y := fun j hj _ => hl j hj
  rcases last_exit ht gap.2 hl hg with ⟨a,b⟩ | ⟨a,b,c,d⟩
  · obtain ⟨n,hn,h⟩ := h₁ t y ht gap.2 a b hl' hf
    exact hg (line_hit (by omega) (by omega) h)
  · obtain ⟨n,hn,h⟩ := h₂ t y ht gap.2 a b c d hl' hf
    exact hg (line_hit (by omega) (by omega) h)

end OMA.R_oeis_a306698_R1_H2_R2
