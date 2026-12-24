import OMAStatements.S_oeis_a259899

-- Reduction oeis-a259899.R1 of A259899: a(n) is the minimal position at which the maximal value of row n appears in row n of triangle A080936.
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a259899_R1

open OMA.S_oeis_a259899

/-- Diagonalize the adjacency matrix of the path on heights zero through h.
Subtracting the two return counts selects a specified maximum height. -/
def H1 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (dyckHeightCount n (k+1) : ℝ) = F n (k+1) - F n k

/-- After the first weak descent, the height counts in the row never rise. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j < n →
    dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j

/-- Only the centered second differences at the two neighbors of the
predicted mode enter these finite trigonometric tests. A tie favors the
smaller height. -/
def H3 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (m : ℤ) = ⌊Real.sqrt (K^2*n+q) - 1⌋ ∧
      (∀ k : ℕ, k+2 = m → 2 * F n (k+1) < F n k + F n (k+2)) ∧
      (∀ k : ℕ, k+1 = m → m < n → F n k + F n (k+2) ≤ 2 * F n (k+1))

lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m := by
  have asc (i : ℕ) (hi : 1 ≤ i) (him : i < m) : g i < g (i+1) := by
    obtain ⟨t,ht⟩ : ∃ t, t+2 = m := ⟨m-2,by omega⟩
    have hl := left t ht
    by_cases he : i = t+1
    · simpa [he] using hl
    · by_contra! h
      exact (not_le_of_gt hl) (shape i (t+1) hi (by omega) (by omega) h)
  have desc (i : ℕ) (hi : m ≤ i) (hin : i < n) : g (i+1) ≤ g i := by
    obtain ⟨t,ht⟩ : ∃ t, t+1 = m := ⟨m-1,by omega⟩
    have hh : g (m+1) ≤ g m := by simpa [← ht] using right t ht (by omega)
    rcases eq_or_lt_of_le hi with rfl | lt
    · exact hh
    · exact shape _ _ hm lt hin hh
  have before (i : ℕ) (hi : 1 ≤ i) (him : i < m) : g i < g m := by
    have rising (j : ℕ) (hij : i < j) : j ≤ m → g i < g j := by
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => asc i hi him
      | succ j hj ih => exact fun h => (ih (by omega)).trans (asc j (by omega) (by omega))
    exact rising m him le_rfl
  have after (i : ℕ) (hi : m ≤ i) : i ≤ n → g i ≤ g m := by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih => exact fun h => (desc i hi (by omega)).trans (ih (by omega))
  let T := {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j}
  have mem : m ∈ T := by
    refine ⟨hm,hmn,?_⟩
    intro k hk hkn
    rcases lt_or_ge k m with hl|hr
    · exact (before k hk hl).le
    · exact after k hr hkn
  change sInf T = m
  apply le_antisymm (Nat.sInf_le mem)
  have hs := Nat.sInf_mem (show T.Nonempty from ⟨m,mem⟩)
  by_contra! h
  exact (not_le_of_gt (before _ hs.1 h)) (hs.2.2 m hm hmn)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a259899.main := by
  intro spectrum shape test
  obtain ⟨K,q,hK,hmax,hq,ht⟩ := test
  refine ⟨K,q,-1,hK,hmax,?_⟩
  intro n hn
  obtain ⟨m,hm,hmn,hfloor,hl,hr⟩ := ht n hn
  have eqm : modalHeight n = m := by
    apply least_peak hm hmn (shape n)
    · intro k hk
      have h := hl k hk
      have a := spectrum n hn k
      have b := spectrum n hn (k+1)
      exact_mod_cast (show (dyckHeightCount n (k+1):ℝ) < dyckHeightCount n (k+2) by linarith only [a,b,h])
    · intro k hk hmn'
      have h := hr k hk hmn'
      have a := spectrum n hn k
      have b := spectrum n hn (k+1)
      exact_mod_cast (show (dyckHeightCount n (k+2):ℝ) ≤ dyckHeightCount n (k+1) by linarith only [a,b,h])
  exact ⟨by positivity,by simpa [eqm,sub_eq_add_neg] using hfloor⟩

end OMA.R_oeis_a259899_R1
