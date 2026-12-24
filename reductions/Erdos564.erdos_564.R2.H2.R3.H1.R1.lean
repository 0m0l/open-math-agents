import OMAReductions.R_Erdos564_erdos_564_R2_H2_R3

/-!
# Color-stepping reduction and Erdos-Rado upper bound for Erdos Problem 564

Splits the 2-vs-4 color hypergraph Ramsey comparison (`R2.H2.R3.H1`) into two single-color-step
problems (`Fin 2 -> Fin 3` and `Fin 3 -> Fin 4`), while unconditionally proving the 1952
Erdos-Rado double-exponential upper bound for 4-color 3-uniform hypergraphs:
1. `graph_ramsey_four_aux`: 4-color graph Ramsey bound `R_2(a0,a1,a2,a3) <= 4^(a0+a1+a2+a3)`.
2. `erdos_rado_step_ind`: 4-color 3-uniform Erdos-Rado step-down lemma (`4^(M^2)` vertices
   yield an end-homogeneous sequence of length `M`).
3. `erdos_rado_four_color_bound`: on `N >= 4^((4^(4*k))^2)` vertices, every 4-coloring of
   triples has a monochromatic `k`-set.
4. `H2_of_three_color_tower`: any double-exponential 3-color lower bound discharges `H2`.
-/

-- Reduction Erdos564.erdos_564.R2.H2.R3.H1.R1
-- of step Erdos564.erdos_564.R2.H2.R3.H1
-- Credit: @emirhanbakir

namespace OMA.R_Erdos564_erdos_564_R2_H2_R3_H1_R1

open Filter Combinatorics Finset

/-- H1: Two colors versus three on hypergraphRamsey 3 n vertices.
There exists c > 0 such that eventually for all n, every 3-coloring of triples on
hypergraphRamsey 3 n vertices contains a monochromatic subset of size at least c * n. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, c * n ≤ k ∧
    ∀ g : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → g e = b

/-- H2: Three colors versus four (independent of 2-color Ramsey numbers).
There exists c > 0 such that eventually for all k, any N forcing a monochromatic k-set
in every 3-coloring of triples forces a monochromatic set of size at least c * k in
every 4-coloring of triples. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
    (∀ g : Finset (Fin N) → Fin 3,
      ∃ S : Finset (Fin N), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin N), e ⊆ S → e.card = 3 → g e = b) →
    ∃ m : ℕ, c * k ≤ m ∧
      ∀ f : Finset (Fin N) → Fin 4,
        ∃ T : Finset (Fin N), T.card = m ∧
          ∃ b : Fin 4, ∀ e : Finset (Fin N), e ⊆ T → e.card = 3 → f e = b

/-- Four-color graph Ramsey upper bound: R_2(a 0, a 1, a 2, a 3) <= 4 ^ (a 0 + a 1 + a 2 + a 3). -/
lemma graph_ramsey_four_aux {V : Type*} [DecidableEq V] (g : Finset V → Fin 4) :
    ∀ (s : ℕ) (a : Fin 4 → ℕ), a 0 + a 1 + a 2 + a 3 = s →
      ∀ U : Finset V, 4 ^ s ≤ U.card →
        ∃ b : Fin 4, ∃ S : Finset V, S ⊆ U ∧ S.card = a b ∧
          ∀ e : Finset V, e ⊆ S → e.card = 2 → g e = b := by
  intro s
  induction s with
  | zero =>
    intro a ha U _
    have h0 : a 0 = 0 := by omega
    refine ⟨0, ∅, Finset.empty_subset U, by simp [h0], fun e he h2 => ?_⟩
    have := Finset.subset_empty.mp he
    subst this
    simp at h2
  | succ s ih =>
    intro a ha U hU
    by_cases hzero : ∃ b : Fin 4, a b = 0
    · obtain ⟨b, hb⟩ := hzero
      refine ⟨b, ∅, Finset.empty_subset U, by simp [hb], fun e he h2 => ?_⟩
      have := Finset.subset_empty.mp he
      subst this
      simp at h2
    · push Not at hzero
      have hpos : ∀ b : Fin 4, 1 ≤ a b := fun b => Nat.pos_of_ne_zero (hzero b)
      have hU_pos : 0 < U.card := lt_of_lt_of_le (pow_pos (by decide : 0 < 4) _) hU
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hU_pos
      let U' : Finset V := U.erase v
      have hU'_card : 4 ^ (s + 1) - 1 ≤ U'.card := by
        dsimp [U']
        rw [Finset.card_erase_of_mem hv]
        omega
      let N : Fin 4 → Finset V := fun b => U'.filter (fun w => g {v, w} = b)
      have hsum_N : (N 0).card + (N 1).card + (N 2).card + (N 3).card = U'.card := by
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) N := by
          intro b1 _ b2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw1 hw2
          have h1 := (Finset.mem_filter.mp hw1).2
          have h2 := (Finset.mem_filter.mp hw2).2
          exact hne (h1.symm.trans h2)
        have hunion : (Finset.univ : Finset (Fin 4)).biUnion N = U' := by
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, N, Finset.mem_filter]
          exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨g {v, w}, hw, rfl⟩⟩
        have hc := Finset.card_biUnion hdisj
        rw [hunion] at hc
        rw [Fin.sum_univ_four] at hc
        exact hc.symm
      have hex_big : ∃ b0 : Fin 4, 4 ^ s ≤ (N b0).card := by
        by_contra hlt
        push Not at hlt
        have h0 := hlt 0
        have h1 := hlt 1
        have h2 := hlt 2
        have h3 := hlt 3
        have h4pow : 4 ^ (s + 1) = 4 * 4 ^ s := by rw [pow_succ']
        have h4pos : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
        omega
      obtain ⟨b0, hb0⟩ := hex_big
      let a' : Fin 4 → ℕ := Function.update a b0 (a b0 - 1)
      have ha'_sum : a' 0 + a' 1 + a' 2 + a' 3 = s := by
        have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
        fin_cases b0 <;> simp [a'] <;> omega
      obtain ⟨b, S, hSN, hScard, hSmono⟩ := ih a' ha'_sum (N b0) hb0
      have hSU' : S ⊆ U' := Finset.Subset.trans hSN (Finset.filter_subset _ _)
      have hSU : S ⊆ U := Finset.Subset.trans hSU' (Finset.erase_subset v U)
      by_cases hbb0 : b = b0
      · subst hbb0
        have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hSU' h)).1 rfl
        refine ⟨b, insert v S, Finset.insert_subset hv hSU, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hvS, hScard]
          have := hpos b
          simp only [a', Function.update_self]
          omega
        · intro e he he2
          by_cases hve : v ∈ e
          · have herase_card : (e.erase v).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he2]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase_card
            have hw_mem : w ∈ e.erase v := by rw [hw_eq]; exact Finset.mem_singleton_self w
            have hw_ne : w ≠ v := (Finset.mem_erase.mp hw_mem).1
            have hw_e : w ∈ e := (Finset.mem_erase.mp hw_mem).2
            have hwS : w ∈ S := (Finset.mem_insert.mp (he hw_e)).resolve_left hw_ne
            have he_eq : e = {v, w} := by
              rw [← Finset.insert_erase hve, hw_eq]
            rw [he_eq]
            exact (Finset.mem_filter.mp (hSN hwS)).2
          · have heS : e ⊆ S := by
              intro x hx
              exact (Finset.mem_insert.mp (he hx)).resolve_left (fun h => hve (h ▸ hx))
            exact hSmono e heS he2
      · refine ⟨b, S, hSU, ?_, hSmono⟩
        rw [hScard]
        simp [a', hbb0]

/-- Erdos-Rado (1952) 4-color 3-uniform step-down induction: from a host of size >= 4^(M^2),
extract an injective sequence v : Fin r -> V and pool W of size >= 4^(M^2 - r^2) such that
all triples {v i, v j, w} (i < j, w in W) and {v i, v j, v l} (i < j < l) depend only on (i, j). -/
lemma erdos_rado_step_ind {V : Type*} [DecidableEq V] (f : Finset V → Fin 4) (M : ℕ) :
    ∀ (r : ℕ), r ≤ M →
      ∀ (U : Finset V), 4 ^ (M * M) ≤ U.card →
        ∃ (v : Fin r → V) (W : Finset V),
          Function.Injective v ∧
          (∀ i : Fin r, v i ∈ U) ∧
          W ⊆ U ∧
          (∀ i : Fin r, v i ∉ W) ∧
          4 ^ (M * M - r * r) ≤ W.card ∧
          (∀ i j : Fin r, i < j → ∀ w1 ∈ W, ∀ w2 ∈ W, f {v i, v j, w1} = f {v i, v j, w2}) ∧
          (∀ i j l : Fin r, i < j → j < l → ∀ w ∈ W, f {v i, v j, v l} = f {v i, v j, w}) := by
  intro r
  induction r with
  | zero =>
    intro _ U hU
    refine ⟨Fin.elim0, U, fun i => i.elim0, fun i => i.elim0, subset_rfl,
      fun i => i.elim0, by simpa using hU, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    intro hrM U hU
    obtain ⟨v, W, hv_inj, hvU, hWU, hvW, hWcard, hW1, hW2⟩ := ih (by omega) U hU
    have hsq_le : (r + 1) * (r + 1) ≤ M * M := Nat.mul_le_mul hrM hrM
    have hrem : M * M - r * r = (M * M - (r + 1) * (r + 1)) + (2 * r + 1) := by
      have : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by ring
      omega
    have hW_big : 4 * 4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1)) ≤ W.card := by
      have hpow_le : 4 * 4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1)) ≤ 4 ^ (M * M - r * r) := by
        rw [hrem, pow_add]
        have h1 : 4 * 4 ^ r = 4 ^ (r + 1) := by rw [pow_succ']
        rw [h1, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact le_trans hpow_le hWcard
    have hW_pos : 0 < W.card := by
      have h1 : 0 < 4 * 4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1)) := by positivity
      omega
    obtain ⟨x, hxW⟩ := Finset.card_pos.mp hW_pos
    let W' : Finset V := W.erase x
    have hW'_card : 4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1)) ≤ W'.card := by
      dsimp [W']
      rw [Finset.card_erase_of_mem hxW]
      have h1 : 0 < 4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1)) := by positivity
      have hmul4 : 4 * 4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1)) =
          4 * (4 ^ r * 4 ^ (M * M - (r + 1) * (r + 1))) := by ring
      omega
    -- Partition W' by color vector (i : Fin r) -> f {v i, x, w} in Fin 4
    let col : V → (Fin r → Fin 4) := fun w i => f {v i, x, w}
    have hex_c : ∃ c : Fin r → Fin 4,
        4 ^ (M * M - (r + 1) * (r + 1)) ≤ (W'.filter (fun w => col w = c)).card := by
      by_contra hall
      push Not at hall
      let K : ℕ := 4 ^ (M * M - (r + 1) * (r + 1))
      have hK_pos : 0 < K := by dsimp [K]; positivity
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ : Finset (Fin r → Fin 4)) : Set (Fin r → Fin 4))
          (fun c => W'.filter (fun w => col w = c)) := by
        intro c1 _ c2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw1 hw2
        exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
      have hunion : (Finset.univ : Finset (Fin r → Fin 4)).biUnion
          (fun c => W'.filter (fun w => col w = c)) = W' := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨col w, hw, rfl⟩⟩
      have hsum_eq : ∑ c : Fin r → Fin 4, (W'.filter (fun w => col w = c)).card = W'.card := by
        rw [← Finset.card_biUnion hdisj, hunion]
      have hsum_lt : ∑ c : Fin r → Fin 4, (W'.filter (fun w => col w = c)).card ≤
          (Finset.univ : Finset (Fin r → Fin 4)).card * (K - 1) := by
        have hle : ∀ c ∈ (Finset.univ : Finset (Fin r → Fin 4)),
            (W'.filter (fun w => col w = c)).card ≤ K - 1 := fun c _ => by
          have := hall c
          dsimp [K]
          omega
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hle
      have hcard_fun : (Finset.univ : Finset (Fin r → Fin 4)).card = 4 ^ r := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [hsum_eq, hcard_fun] at hsum_lt
      have h4r_pos : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by decide)
      have hsub_mul : 4 ^ r * (K - 1) < 4 ^ r * K :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      dsimp [K] at hsum_lt hsub_mul
      omega
    obtain ⟨c, hc_card⟩ := hex_c
    let Wnext : Finset V := W'.filter (fun w => col w = c)
    have hWnext_W' : Wnext ⊆ W' := Finset.filter_subset _ _
    have hWnext_W : Wnext ⊆ W := Finset.Subset.trans hWnext_W' (Finset.erase_subset x W)
    let v' : Fin (r + 1) → V := Fin.snoc v x
    have hv'_inj : Function.Injective v' := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' hj => ?_) j
        simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at hj
        exact False.elim (hvW j' (hj ▸ hxW))
      · refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j
        · simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at hj
          exact False.elim (hvW i' (hj.symm ▸ hxW))
        · simp only [v', Fin.snoc_castSucc] at hj
          exact congrArg Fin.castSucc (hv_inj hj)
    have hv'U : ∀ i : Fin (r + 1), v' i ∈ U := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [v'] using hWU hxW
      · simpa [v'] using hvU i'
    have hv'Wnext : ∀ i : Fin (r + 1), v' i ∉ Wnext := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hi
        simp only [v', Fin.snoc_last] at hi
        exact (Finset.mem_erase.mp (hWnext_W' hi)).1 rfl
      · intro hi
        simp only [v', Fin.snoc_castSucc] at hi
        exact hvW i' (hWnext_W hi)
    refine ⟨v', Wnext, hv'_inj, hv'U, Finset.Subset.trans hWnext_W hWU, hv'Wnext, hc_card, ?_, ?_⟩
    · intro i j hij w1 hw1 w2 hw2
      refine Fin.lastCases ?_ (fun j' => ?_) j hij
      · intro hi_lt
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi_lt)
        simp only [v', Fin.snoc_castSucc, Fin.snoc_last]
        have h1 : col w1 i' = c i' := congrFun (Finset.mem_filter.mp hw1).2 i'
        have h2 : col w2 i' = c i' := congrFun (Finset.mem_filter.mp hw2).2 i'
        exact h1.trans h2.symm
      · intro hij'
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij' (Fin.castSucc_lt_last j')))
        have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij'
        simp only [v', Fin.snoc_castSucc]
        exact hW1 i' j' hi'j' w1 (hWnext_W hw1) w2 (hWnext_W hw2)
    · intro i j l hij hjl w hw
      refine Fin.lastCases ?_ (fun l' => ?_) l hjl
      · intro hj_lt
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj_lt)
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij hj_lt))
        have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
        simp only [v', Fin.snoc_castSucc, Fin.snoc_last]
        exact hW1 i' j' hi'j' x hxW w (hWnext_W hw)
      · intro hjl'
        have hj_lt : j < Fin.last r := lt_trans hjl' (Fin.castSucc_lt_last l')
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj_lt)
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij hj_lt))
        have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
        have hj'l' : j' < l' := Fin.castSucc_lt_castSucc_iff.mp hjl'
        simp only [v', Fin.snoc_castSucc]
        exact hW2 i' j' l' hi'j' hj'l' w (hWnext_W hw)

/-- Erdos-Rado (1952) double-exponential upper bound for 4-color 3-uniform hypergraphs:
whenever 4 ^ ((4 ^ (4 * k)) ^ 2) <= N, every 4-coloring of triples on Fin N has a
monochromatic k-set. -/
lemma erdos_rado_four_color_bound (k N : ℕ) (hN : 4 ^ (4 ^ (4 * k) * 4 ^ (4 * k)) ≤ N)
    (f : Finset (Fin N) → Fin 4) :
    ∃ T : Finset (Fin N), T.card = k ∧
      ∃ b : Fin 4, ∀ e : Finset (Fin N), e ⊆ T → e.card = 3 → f e = b := by
  let M : ℕ := 4 ^ (4 * k)
  have hU : 4 ^ (M * M) ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hN
  obtain ⟨v, W, hv_inj, _, _, _, hWcard, _, hW2⟩ :=
    erdos_rado_step_ind f M M le_rfl (Finset.univ : Finset (Fin N)) hU
  have hW_pos : 0 < W.card := by
    have : 4 ^ (M * M - M * M) = 1 := by simp
    omega
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hW_pos
  let g : Finset (Fin M) → Fin 4 := fun e => f (insert w0 (e.image v))
  have hMcard : 4 ^ (4 * k) ≤ (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨b, S0, _, hS0card, hS0mono⟩ :=
    graph_ramsey_four_aux g (4 * k) (fun _ => k) (by ring) (Finset.univ : Finset (Fin M)) hMcard
  refine ⟨S0.image v, by rw [Finset.card_image_of_injective S0 hv_inj, hS0card], b, ?_⟩
  intro e he he3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp he3
  have hx : x ∈ S0.image v := he (by simp)
  have hy : y ∈ S0.image v := he (by simp)
  have hz : z ∈ S0.image v := he (by simp)
  obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i3, hi3, rfl⟩ := Finset.mem_image.mp hz
  have hne12 : i1 ≠ i2 := fun h => hxy (congrArg v h)
  have hne13 : i1 ≠ i3 := fun h => hxz (congrArg v h)
  have hne23 : i2 ≠ i3 := fun h => hyz (congrArg v h)
  have hordered : ∀ a1 a2 a3 : Fin M, a1 ∈ S0 → a2 ∈ S0 → a3 ∈ S0 →
      a1 < a2 → a2 < a3 → f {v a1, v a2, v a3} = b := by
    intro a1 a2 a3 ha1 ha2 ha3 h12 h23
    rw [hW2 a1 a2 a3 h12 h23 w0 hw0]
    have hset : ({v a1, v a2, w0} : Finset (Fin N)) = insert w0 (({a1, a2} : Finset (Fin M)).image v) := by
      simp only [Finset.image_insert, Finset.image_singleton]
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    have hsub : ({a1, a2} : Finset (Fin M)) ⊆ S0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hcard2 : ({a1, a2} : Finset (Fin M)).card = 2 :=
      Finset.card_pair (ne_of_lt h12)
    exact hS0mono {a1, a2} hsub hcard2
  -- Sort the three distinct indices i1, i2, i3 in Fin M
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · rcases lt_or_gt_of_ne hne23 with h23 | h32
    · exact hordered i1 i2 i3 hi1 hi2 hi3 h12 h23
    · rcases lt_or_gt_of_ne hne13 with h13 | h31
      · have hEq : ({v i1, v i2, v i3} : Finset (Fin N)) = {v i1, v i3, v i2} := by
          ext u; simp; tauto
        rw [hEq]
        exact hordered i1 i3 i2 hi1 hi3 hi2 h13 h32
      · have hEq : ({v i1, v i2, v i3} : Finset (Fin N)) = {v i3, v i1, v i2} := by
          ext u; simp; tauto
        rw [hEq]
        exact hordered i3 i1 i2 hi3 hi1 hi2 h31 h12
  · rcases lt_or_gt_of_ne hne13 with h13 | h31
    · have hEq : ({v i1, v i2, v i3} : Finset (Fin N)) = {v i2, v i1, v i3} := by
        ext u; simp; tauto
      rw [hEq]
      exact hordered i2 i1 i3 hi2 hi1 hi3 h21 h13
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · have hEq : ({v i1, v i2, v i3} : Finset (Fin N)) = {v i2, v i3, v i1} := by
          ext u; simp; tauto
        rw [hEq]
        exact hordered i2 i3 i1 hi2 hi3 hi1 h23 h31
      · have hEq : ({v i1, v i2, v i3} : Finset (Fin N)) = {v i3, v i2, v i1} := by
          ext u; simp; tauto
        rw [hEq]
        exact hordered i3 i2 i1 hi3 hi2 hi1 h32 h21

/-- Unconditional bridge: any double-exponential lower bound for 3-color 3-uniform Ramsey
numbers discharges H2 via erdos_rado_four_color_bound. -/
lemma H2_of_three_color_tower
    (htower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      (∀ g : Finset (Fin N) → Fin 3,
        ∃ S : Finset (Fin N), S.card = k ∧
          ∃ b : Fin 3, ∀ e : Finset (Fin N), e ⊆ S → e.card = 3 → g e = b) →
      (2 : ℝ) ^ (2 : ℝ) ^ (a * k) ≤ N) :
    H2 := by
  obtain ⟨a, ha, hev⟩ := htower
  refine ⟨a / 32, by positivity, ?_⟩
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp hev
  obtain ⟨K2, hK2⟩ := exists_nat_gt (64 / a)
  rw [eventually_atTop]
  refine ⟨max K1 K2, fun k hk N h3 => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) hk
  have hNreal : (2 : ℝ) ^ (2 : ℝ) ^ (a * k) ≤ (N : ℝ) := hK1 k hk1 N h3
  let m : ℕ := ⌈(a / 32) * (k : ℝ)⌉₊
  have hm_ge : (a / 32) * (k : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hak : 64 < a * (k : ℝ) := by
    have h1 : 64 / a < (k : ℝ) := lt_of_lt_of_le hK2 (by exact_mod_cast hk2)
    have h2 := (div_lt_iff₀ ha).mp h1
    linarith
  have hm_le : (m : ℝ) ≤ (a / 32) * (k : ℝ) + 1 := by
    have h0 : 0 ≤ (a / 32) * (k : ℝ) := by positivity
    exact (Nat.ceil_lt_add_one h0).le
  have hexp_le : (16 * (m : ℝ) + 1) ≤ a * (k : ℝ) := by linarith
  have h4bound : (4 ^ (4 ^ (4 * m) * 4 ^ (4 * m)) : ℕ) ≤ N := by
    have hcast : ((4 ^ (4 ^ (4 * m) * 4 ^ (4 * m)) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hnat_eq : 4 ^ (4 ^ (4 * m) * 4 ^ (4 * m)) = 2 ^ (2 ^ (16 * m + 1)) := by
        have h1 : 4 ^ (4 * m) * 4 ^ (4 * m) = 2 ^ (16 * m) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
          congr 1
          ring
        rw [h1, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ']
      rw [hnat_eq]
      have hreal_eq : ((2 ^ (2 ^ (16 * m + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) ^ ((16 * m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), Nat.cast_pow,
          Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ)]
      rw [hreal_eq]
      have h1 : (2 : ℝ) ^ ((16 * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        exact hexp_le
      have h2 : (2 : ℝ) ^ (2 : ℝ) ^ ((16 * m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) ^ (a * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      exact le_trans h2 hNreal
    exact_mod_cast hcast
  exact ⟨m, hm_ge, fun f => erdos_rado_four_color_bound m N h4bound f⟩

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R3.H1 := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  apply OMA.R_Erdos564_erdos_564_R2_H2_R3.sparse_of_comparison
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp h2
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((K0 : ℝ) / c1)
  refine ⟨c2 * c1, mul_pos hc2 hc1, ?_⟩
  filter_upwards [h1, eventually_ge_atTop N0] with n hn hNn
  obtain ⟨k, hck, h3force⟩ := hn
  have hk_ge : K0 ≤ k := by
    have h1' : (K0 : ℝ) / c1 < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hNn)
    have h2' : (K0 : ℝ) < c1 * (n : ℝ) := by
      have := (div_lt_iff₀ hc1).mp h1'
      linarith
    have h3' : (K0 : ℝ) ≤ (k : ℝ) := le_trans h2'.le hck
    exact_mod_cast h3'
  obtain ⟨m, hcm, h4force⟩ := hK0 k hk_ge (hypergraphRamsey 3 n) h3force
  refine ⟨m, ?_, h4force⟩
  calc
    c2 * c1 * (n : ℝ) = c2 * (c1 * (n : ℝ)) := by ring
    _ ≤ c2 * (k : ℝ) := mul_le_mul_of_nonneg_left hck hc2.le
    _ ≤ (m : ℝ) := hcm

end OMA.R_Erdos564_erdos_564_R2_H2_R3_H1_R1
