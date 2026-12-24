import OMAReductions.R_wp_szymanski_s_conjecture_R1

-- Reduction wp-szymanski-s-conjecture.R1.H2.R1
-- of step wp-szymanski-s-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# E-cube bit-flip routing, Hamming-`≤ 1` routing, and `n = 4` vs `n ≥ 5` split for Szymanski's conjecture

We unconditionally reduce `wp-szymanski-s-conjecture.R1.H2` (Szymanski's conjecture on the
doubly-directed `n`-dimensional hypercube for `4 ≤ n`) by proving two infinite families of
permutations routable in every dimension `n`, then separating the known `n = 4` case from the open
`n ≥ 5` core:
1. **Hamming-`≤ 1` permutations (`routable_of_hammingDist_le_one`):** if `∀ v, hammingDist v (σ v) ≤ 1`,
   routing each `v` by the empty walk when `σ v = v` and by the single dart `(v, σ v)` otherwise
   gives pairwise dart-disjoint walks (every dart has tail equal to its starting vertex `v`).
2. **All `2^n` bit-flip translations (`routable_of_bitflip`):** for every mask `c : Fin n → Bool`,
   the translation `σ v i = xor (v i) (c i)` (including the antipodal map `v ↦ !v` of Hamming
   distance `n`) is unconditionally routable via canonical e-cube (dimension-ordered) bit-fixing
   walks: at step `j`, the unique coordinate in which `d.fst` and `d.snd` differ recovers `j`, and
   `d.fst` uniquely recovers the source vertex `v`.
3. **Two-way split of the non-trivial core (`¬ ∀ v, hammingDist v (σ v) ≤ 1` and
   `¬ ∃ c, ∀ v i, σ v i = xor (v i) (c i)`):**
   - `H1`: `n = 4` (the known finite 16-vertex case);
   - `H2`: `5 ≤ n` (the open core of Szymanski's conjecture).
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R1

open OMA.S_wp_szymanski_s_conjecture

private theorem routable_of_hammingDist_le_one (n : ℕ) (σ : Equiv.Perm (Fin n → Bool))
    (hdist : ∀ v : Fin n → Bool, hammingDist v (σ v) ≤ 1) : IsRoutable n σ := by
  classical
  have hex : ∀ v : Fin n → Bool,
      ∃ p : (hypercube n).Walk v (σ v), ∀ d ∈ p.darts, d.fst = v := by
    intro v
    by_cases hfix : σ v = v
    · refine ⟨(SimpleGraph.Walk.nil : (hypercube n).Walk v v).copy rfl hfix.symm, ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      simp at hd
    · have hadj : (hypercube n).Adj v (σ v) := by
        change hammingDist v (σ v) = 1
        have hpos : 0 < hammingDist v (σ v) := hammingDist_pos.mpr (Ne.symm hfix)
        have hle := hdist v
        omega
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
      intro d hd
      simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd
      subst hd
      rfl
  choose P hP using hex
  refine ⟨P, fun u v huv => ?_⟩
  rw [List.disjoint_iff_ne]
  intro d₁ hd₁ d₂ hd₂ heq
  apply huv
  have h1 := hP u d₁ hd₁
  have h2 := hP v d₂ hd₂
  rw [← h1, heq, h2]

private theorem ecube_walk_prefix (n : ℕ) (c : Fin n → Bool) :
    ∀ (k : ℕ), k ≤ n → ∀ (v : Fin n → Bool),
      ∃ p : (hypercube n).Walk v (fun i => if i.val < k then xor (v i) (c i) else v i),
        ∀ d ∈ p.darts,
          ∃ j : Fin n, j.val < k ∧ c j = true ∧
            d.fst = (fun i => if i.val < j.val then xor (v i) (c i) else v i) ∧
            d.snd = (fun i => if i.val ≤ j.val then xor (v i) (c i) else v i) := by
  intro k
  induction k with
  | zero =>
    intro _ v
    have heq : v = (fun i : Fin n => if i.val < 0 then xor (v i) (c i) else v i) := by
      funext i; simp
    refine ⟨(SimpleGraph.Walk.nil : (hypercube n).Walk v v).copy rfl heq, ?_⟩
    intro d hd
    rw [SimpleGraph.Walk.darts_copy] at hd
    simp at hd
  | succ k ih =>
    intro hk v
    obtain ⟨p, hp⟩ := ih (by omega) v
    let j₀ : Fin n := ⟨k, hk⟩
    let u : Fin n → Bool := fun i => if i.val < k then xor (v i) (c i) else v i
    let u' : Fin n → Bool := fun i => if i.val < k + 1 then xor (v i) (c i) else v i
    by_cases hcj : c j₀ = false
    · have hu_eq : u = u' := by
        funext i
        simp only [u, u']
        by_cases h1 : i.val < k
        · have h2 : i.val < k + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : i.val < k + 1
          · have hik : i = j₀ := Fin.ext (show i.val = k by omega)
            simp [hik, hcj]
          · simp [h1, h2]
      refine ⟨p.copy rfl hu_eq, ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      obtain ⟨j, hjlt, hcj', hfst, hsnd⟩ := hp d hd
      exact ⟨j, by omega, hcj', hfst, hsnd⟩
    · have hcj_true : c j₀ = true := by
        cases h : c j₀
        · exact absurd h hcj
        · rfl
      have hadj : (hypercube n).Adj u u' := by
        change hammingDist u u' = 1
        unfold hammingDist
        have hfilt : (Finset.univ.filter fun i : Fin n => u i ≠ u' i) = {j₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u, u']
          constructor
          · intro hne
            by_contra hij
            have hval : i.val ≠ k := fun h => hij (Fin.ext h)
            have hiff : (i.val < k) ↔ (i.val < k + 1) := by omega
            by_cases h1 : i.val < k
            · have h2 : i.val < k + 1 := hiff.mp h1
              simp [h1, h2] at hne
            · have h2 : ¬ (i.val < k + 1) := fun h => h1 (hiff.mpr h)
              simp [h1, h2] at hne
          · rintro rfl
            have h1 : ¬ (j₀.val < k) := by simp [j₀]
            have h2 : j₀.val < k + 1 := by simp [j₀]
            simp [h1, h2, hcj_true]
        rw [hfilt, Finset.card_singleton]
      refine ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
      rcases hd with hdp | hd1
      · obtain ⟨j, hjlt, hcj', hfst, hsnd⟩ := hp d hdp
        exact ⟨j, by omega, hcj', hfst, hsnd⟩
      · simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd1
        subst hd1
        refine ⟨j₀, by simp [j₀], hcj_true, rfl, ?_⟩
        funext i
        change (if i.val < k + 1 then xor (v i) (c i) else v i) =
          (if i.val ≤ k then xor (v i) (c i) else v i)
        have hiff : (i.val < k + 1) ↔ (i.val ≤ k) := by omega
        simp [hiff]

private theorem routable_of_bitflip (n : ℕ) (c : Fin n → Bool) (σ : Equiv.Perm (Fin n → Bool))
    (hσ : ∀ v i, σ v i = xor (v i) (c i)) : IsRoutable n σ := by
  have hex : ∀ v : Fin n → Bool,
      ∃ p : (hypercube n).Walk v (σ v),
        ∀ d ∈ p.darts,
          ∃ j : Fin n, c j = true ∧
            d.fst = (fun i => if i.val < j.val then xor (v i) (c i) else v i) ∧
            d.snd = (fun i => if i.val ≤ j.val then xor (v i) (c i) else v i) := by
    intro v
    obtain ⟨p, hp⟩ := ecube_walk_prefix n c n le_rfl v
    have htarget : (fun i : Fin n => if i.val < n then xor (v i) (c i) else v i) = σ v := by
      funext i
      simp [i.isLt, hσ v i]
    refine ⟨p.copy rfl htarget, ?_⟩
    intro d hd
    rw [SimpleGraph.Walk.darts_copy] at hd
    obtain ⟨j, _, hcj, hfst, hsnd⟩ := hp d hd
    exact ⟨j, hcj, hfst, hsnd⟩
  choose P hP using hex
  refine ⟨P, fun u v huv => ?_⟩
  rw [List.disjoint_iff_ne]
  intro d₁ hd₁ d₂ hd₂ heq
  subst heq
  obtain ⟨j₁, hcj₁, hfst₁, hsnd₁⟩ := hP u d₁ hd₁
  obtain ⟨j₂, hcj₂, hfst₂, hsnd₂⟩ := hP v d₁ hd₂
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have hdiff₁ : d₁.fst j₁ ≠ d₁.snd j₁ := by
      rw [hfst₁, hsnd₁]
      simp [hcj₁]
    have hsame₂ : d₁.fst j₁ = d₁.snd j₁ := by
      rw [hfst₂, hsnd₂]
      have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      have hiff : (j₁.val < j₂.val) ↔ (j₁.val ≤ j₂.val) := by omega
      simp [hiff]
    exact hdiff₁ hsame₂
  subst hj_eq
  apply huv
  funext i
  have hcoord : (if i.val < j₁.val then xor (u i) (c i) else u i) =
      (if i.val < j₁.val then xor (v i) (c i) else v i) := by
    have := congrFun (hfst₁.symm.trans hfst₂) i
    exact this
  by_cases hi : i.val < j₁.val
  · simp only [hi, ↓reduceIte] at hcoord
    cases hu : u i <;> cases hv : v i <;> cases hc : c i <;> simp_all
  · simp only [hi, ↓reduceIte] at hcoord
    exact hcoord

/-- Known finite 16-vertex case (`n = 4`), excluding Hamming-`≤ 1` and bit-flip permutations. -/
def H1 : Prop :=
  ∀ σ : Equiv.Perm (Fin 4 → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin 4 → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable 4 σ

/-- Open core of Szymanski's conjecture (`5 ≤ n`), excluding Hamming-`≤ 1` and bit-flip permutations. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ σ : Equiv.Perm (Fin n → Bool),
    ¬ (∀ v, hammingDist v (σ v) ≤ 1) →
    ¬ (∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)) →
    IsRoutable n σ

theorem main : H1 → H2 → OMA.R_wp_szymanski_s_conjecture_R1.H2 := by
  intro h4 h5 n hn4 σ
  by_cases hdist : ∀ v, hammingDist v (σ v) ≤ 1
  · exact routable_of_hammingDist_le_one n σ hdist
  · by_cases hbf : ∃ c : Fin n → Bool, ∀ v i, σ v i = xor (v i) (c i)
    · obtain ⟨c, hc⟩ := hbf
      exact routable_of_bitflip n c σ hc
    · by_cases hn : n = 4
      · subst hn
        exact h4 σ hdist hbf
      · exact h5 n (by omega) σ hdist hbf

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R1
