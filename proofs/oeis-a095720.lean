import OMAStatements.S_oeis_a095720

/-!
In each set of three consecutive integers {3t-2, 3t-1, 3t}, the first is
chosen on an odd turn, and exactly one of the last two is chosen on an even
turn. Tracking which pairs already have an even term gives a uniform bound
of one on the difference between an even term and twice the preceding term.
-/

namespace LaymanRatio

open OMA.S_oeis_a095720 Filter Topology

noncomputable def mex (l : List ℕ) := sInf {m : ℕ | 1 ≤ m ∧ m ∉ l}

theorem mex_eq {l : List ℕ} {v : ℕ} (hv : 0 < v) (fr : v ∉ l)
    (used : ∀ x, 0 < x → x < v → x ∈ l) : mex l = v := by
  have mem : v ∈ {m : ℕ | 1 ≤ m ∧ m ∉ l} := ⟨hv, fr⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) mem)
  apply le_csInf ⟨v, mem⟩
  rintro x ⟨hx, hx'⟩
  exact le_of_not_gt (fun h => hx' (used x hx h))

/-- What has appeared after 4j turns. Every positive number through 3j has
appeared. Each remaining occupied pair {3i-1, 3i} contains just one entry. -/
structure Rd (j : ℕ) (l : List ℕ) : Prop where
  cv : ∀ x, 0 < x → x ≤ 3 * j → x ∈ l
  lc : ∀ x, x ∈ l → 3 * j < x →
    ∃ i, j < i ∧ i ≤ 2 * j ∧ 3 * i - 1 ≤ x ∧ x ≤ 3 * i
  pr : ∀ i, j < i → i ≤ 2 * j → (3 * i - 1 ∈ l ↔ 3 * i ∉ l)

theorem Rd.bound {j l} (h : Rd j l) {x} (hx : x ∈ l) : x ≤ 6 * j := by
  by_cases sm : x ≤ 3 * j
  · omega
  · obtain ⟨i, _, _, _, _⟩ := h.lc x hx (by omega)
    omega

theorem adv {j : ℕ} {l : List ℕ} (hj : 0 < j) (h : Rd j l) :
    ∃ s, (s = 3*j+2 ∨ s = 3*j+3) ∧
      mex l = 3*j+1 ∧ mex (l ++ [3*j+1, 6*j+2]) = s ∧
      Rd (j+1) (l ++ [3*j+1, 6*j+2, s, s+(3*j+3)]) := by
  have free : 3*j+1 ∉ l := by
    intro hx
    obtain ⟨i, _, _, _, _⟩ := h.lc _ hx (by omega)
    omega
  have pair := h.pr (j+1) (by omega) (by omega)
  rw [show 3*(j+1)-1 = 3*j+2 by omega, show 3*(j+1) = 3*j+3 by omega] at pair
  let s := if 3*j+2 ∈ l then 3*j+3 else 3*j+2
  have hs : s = 3*j+2 ∨ s = 3*j+3 := by unfold s; split <;> simp
  have fr : s ∉ l := by unfold s; split <;> tauto
  have fl (x : ℕ) (hp : 0 < x) (hi : x ≤ 3*j+3) : x ∈ l ∨ x = 3*j+1 ∨ x = s := by
    by_cases sm : x ≤ 3*j
    · exact .inl (h.cv x hp sm)
    obtain rfl | rfl | rfl : x = 3*j+1 ∨ x = 3*j+2 ∨ x = 3*j+3 := by omega
    · simp
    all_goals by_cases hc : 3*j+2 ∈ l <;> simp [s, hc] <;> tauto
  refine ⟨s, hs, mex_eq (by omega) free (fun x hp hl => h.cv x hp (by omega)), ?_, ?_⟩
  · apply mex_eq (by omega)
    · simp [fr]
      omega
    · intro x hp hx
      rcases fl x hp (by omega) with h | rfl | rfl <;> simp [*]
      omega
  · constructor
    · intro x hp hx
      rcases fl x hp (by omega) with h | rfl | rfl <;> simp [*]
    · intro x hx hl
      simp at hx
      rcases hx with old | e | e | e | e
      · obtain ⟨i, _, _, _, _⟩ := h.lc _ old (by omega)
        exact ⟨i, by omega, by omega, by omega, by omega⟩
      · omega
      · exact ⟨2*j+1, by omega, by omega, by omega, by omega⟩
      · omega
      · exact ⟨2*j+2, by omega, by omega, by omega, by omega⟩
    · intro i lo hi
      by_cases old : i ≤ 2*j
      · have un (x : ℕ) (a : 3*j+3 < x) (b : x < 6*j+2) :
            x ∈ l ++ [3*j+1, 6*j+2, s, s+(3*j+3)] ↔ x ∈ l := by
          simp [show x ≠ 3*j+1 by omega, show x ≠ 6*j+2 by omega,
            show x ≠ s by omega, show x ≠ s+(3*j+3) by omega]
        rw [un _ (by omega) (by omega), un _ (by omega) (by omega)]
        exact h.pr i (by omega) old
      · have xl : 3*i-1 ∉ l := fun hh => by have := h.bound hh; omega
        have xu : 3*i ∉ l := fun hh => by have := h.bound hh; omega
        simp [xl, xu]
        omega

theorem st {n : ℕ} (hn : 2 ≤ n) :
    prefixList n = prefixList (n-1) ++
      [if Even n then (prefixList (n-1)).getLastD 0 + 3*n/4 else mex (prefixList (n-1))] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  rfl

theorem first : Rd 1 (prefixList 4) := by
  have pre : prefixList 2 = [1, 2] := by rw [st (n := 2) (by decide)]; rfl
  have m : mex [1, 2] = 3 := mex_eq (by decide) (by decide) (by
    intro x hx hy
    interval_cases x <;> decide)
  have three : prefixList 3 = [1,2,3] := by
    rw [st (n := 3) (by decide), if_neg (by decide), pre, m]
    rfl
  have four : prefixList 4 = [1,2,3,6] := by
    rw [st (n := 4) (by decide), if_pos (by decide), three]
    rfl
  rw [four]
  constructor
  · intro x hp hx
    simp
    omega
  · intro x hx hl
    simp at hx
    exact ⟨2, by omega, by omega, by omega, by omega⟩
  · intro i lo hi
    have : i = 2 := by omega
    subst i
    decide

theorem ft {j : ℕ} (hj : 0 < j) (h : Rd j (prefixList (4*j))) :
    Rd (j+1) (prefixList (4*(j+1))) ∧
    a (4*j+1) = 3*j+1 ∧ a (4*j+2) = 6*j+2 ∧
    (a (4*j+3) = 3*j+2 ∨ a (4*j+3) = 3*j+3) ∧ a (4*j+4) = a (4*j+3)+(3*j+3) := by
  obtain ⟨s, hs, h₁, h₂, ready⟩ := adv hj h
  let l := prefixList (4*j)
  have p₁ : prefixList (4*j+1) = l ++ [3*j+1] := by
    rw [st (by omega), if_neg (by rw [Nat.even_iff]; omega), Nat.add_sub_cancel, h₁]
  have p₂ : prefixList (4*j+2) = l ++ [3*j+1,6*j+2] := by
    rw [st (by omega), if_pos (by rw [Nat.even_iff]; omega), show 4*j+2-1 = 4*j+1 by omega, p₁]
    simp
    omega
  have p₃ : prefixList (4*j+3) = l ++ [3*j+1,6*j+2,s] := by
    rw [st (by omega), if_neg (by rw [Nat.even_iff]; omega), show 4*j+3-1 = 4*j+2 by omega, p₂, h₂]
    simp
  have p₄ : prefixList (4*j+4) = l ++ [3*j+1,6*j+2,s,s+(3*j+3)] := by
    rw [st (by omega), if_pos (by rw [Nat.even_iff]; omega), show 4*j+4-1 = 4*j+3 by omega, p₃]
    simp
    omega
  rw [show 4*(j+1) = 4*j+4 by omega, p₄]
  refine ⟨ready, ?_⟩
  simpa [a, p₁, p₂, p₃, p₄] using hs

theorem bd (k : ℕ) (hk : 2 ≤ k) :
    k ≤ a (2*k+1) ∧ 2*a (2*k+1) ≤ a (2*k+2) ∧ a (2*k+2) ≤ 2*a (2*k+1)+1 := by
  have all : ∀ j, 1 ≤ j → Rd j (prefixList (4*j)) :=
    Nat.le_induction first fun j hj ih => (ft hj ih).1
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩ <;>
    obtain ⟨-, h₁, h₂, h₃, h₄⟩ := ft (by omega) (all j (by omega))
  · rw [show 2*(2*j)+1 = 4*j+1 by ring, show 2*(2*j)+2 = 4*j+2 by ring, h₁, h₂]
    omega
  · rw [show 2*(2*j+1)+1 = 4*j+3 by ring, show 2*(2*j+1)+2 = 4*j+4 by ring, h₄]
    omega

end LaymanRatio

open OMA.S_oeis_a095720 LaymanRatio Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a095720.main := by
  have H (k : ℕ) (hk : 2 ≤ k) :
      2 ≤ (a (2*k+2) : ℝ) / a (2*k+1) ∧ (a (2*k+2) : ℝ) / a (2*k+1) ≤ 2 + 1 / k := by
    obtain ⟨hu, hlo, hhi⟩ := bd k hk
    have hp : (0 : ℝ) < a (2*k+1) := by exact_mod_cast (by omega : 0 < a (2*k+1))
    have : (1 : ℝ) ≤ a (2*k+1) / k := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < k))]
      exact_mod_cast (by omega : 1 * k ≤ a (2*k+1))
    have : (a (2*k+2) : ℝ) ≤ 2 * a (2*k+1) + 1 := by exact_mod_cast hhi
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨by exact_mod_cast hlo, by linarith [show (2 + 1 / (k : ℝ)) * a (2*k+1) = 2 * a (2*k+1) + a (2*k+1) / k by ring]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
    ((eventually_ge_atTop 2).mono fun k hk => (H k hk).1) ((eventually_ge_atTop 2).mono fun k hk => (H k hk).2)
