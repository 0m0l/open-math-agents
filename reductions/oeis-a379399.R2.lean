import OMAStatements.S_oeis_a379399

/-!
# Reduce A379399 to an eight-cube representation theorem

Dickson proved that each positive integer other than 23 and 239 is a sum of eight
nonnegative cubes (Bull. Amer. Math. Soc. 45 (1939), 588–591,
https://doi.org/10.1090/S0002-9904-1939-07041-9). This is the analytic hypothesis `H1`.

For n ≥ 29³, subtract five different cubes exceeding n / 2. The five remainders
exceed 239, and appending each large cube gives a different partition of n.
Below the cutoff, `H2` asks for five partitions into at most nine cubes
on [456, 709] and into at most eight on [709, 3145]. Subtracting the greatest cube
at most n − 709 reduces the omitted intermediate values to the latter interval.
The finite hypothesis also includes the exact count at 455.
-/

namespace ResearchScout.CubePartitions

private def cubePartitions (k n : ℕ) : Set (n.Partition) :=
  {π | π.parts.card ≤ k ∧ ∀ x ∈ π.parts, ∃ j : ℕ, x = j ^ 3}

private noncomputable def ways (k n : ℕ) := (cubePartitions k n).ncard

/- Dickson, Bull. Amer. Math. Soc. 45 (1939), 588–591. -/
private def EightCubes : Prop :=
  ∀ n : ℕ, 239 < n → ∃ roots : List ℕ,
    roots.length ≤ 8 ∧ (roots.map (fun r => r ^ 3)).sum = n

private theorem eightCubePartitions (h : EightCubes) {n : ℕ} (hn : 239 < n) :
    (cubePartitions 8 n).Nonempty := by
  obtain ⟨roots, hlen, hsum⟩ := h n hn
  let cubes : Multiset ℕ := ↑(roots.map (fun r => r ^ 3))
  have hcs : cubes.sum = n := hsum
  refine ⟨Nat.Partition.ofSums n cubes hcs, ?_⟩
  change (cubes.filter (· ≠ 0)).card ≤ 8 ∧
    ∀ x ∈ cubes.filter (· ≠ 0), ∃ j : ℕ, x = j ^ 3
  constructor
  · refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    simpa [cubes] using hlen
  · intro x hx
    have hm := Multiset.mem_of_mem_filter hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (show x ∈ roots.map (fun r => r ^ 3) from hm)
    exact ⟨j, rfl⟩

private def addCube {k n c : ℕ} (hc : 0 < c) (hle : c ^ 3 ≤ n)
    (π : cubePartitions k (n - c ^ 3)) : cubePartitions (k + 1) n := by
  refine ⟨⟨c ^ 3 ::ₘ π.val.parts, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · positivity
    · exact π.val.parts_pos hx
  · rw [Multiset.sum_cons, π.val.parts_sum]
    exact Nat.add_sub_of_le hle
  · constructor
    · rw [Multiset.card_cons]
      exact Nat.succ_le_succ π.property.1
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨c, rfl⟩
      · exact π.property.2 x hx

private theorem ways_addCube {k n c : ℕ} (hc : 0 < c) (hle : c ^ 3 ≤ n) :
    ways k (n - c ^ 3) ≤ ways (k + 1) n := by
  change Nat.card (cubePartitions k (n - c ^ 3)) ≤ Nat.card (cubePartitions (k + 1) n)
  apply Nat.card_le_card_of_injective (addCube hc hle)
  intro x y hxy
  apply Subtype.ext
  apply Nat.Partition.ext
  exact (Multiset.cons_inj_right _).mp (congrArg (fun π => π.val.parts) hxy)

private theorem ways_at_least_five (dickson : EightCubes) {n : ℕ} (hn : 29 ^ 3 ≤ n) :
    5 ≤ ways 9 n := by
  classical
  let c := Nat.nthRoot 3 n
  have hc29 : 29 ≤ c := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hn
  have hc : c ^ 3 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hnext : n < (c + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) n
  let t := c - 29
  have ht : c = t + 29 := by omega
  let root (i : Fin 5) := t + 28 - i.val
  have root_lo (i) : t + 24 ≤ root i := by dsimp [root]; omega
  have root_hi (i) : root i ≤ t + 28 := Nat.sub_le ..
  have root_pos (i) : 0 < root i := by have := root_lo i; omega
  have cube_le (i) : root i ^ 3 ≤ n :=
    (Nat.pow_le_pow_left (show root i ≤ c from by rw [ht]; have := root_hi i; omega) 3).trans hc
  have large (i) : n < 2 * root i ^ 3 := by
    have hmono := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (root_lo i) 3)
    have hpoly : 2 * (t + 24) ^ 3 = (t + 30) ^ 3 + (t ^ 3 + 54 * t ^ 2 + 756 * t + 648) := by ring
    rw [ht, show t + 29 + 1 = t + 30 by omega] at hnext
    omega
  have remainder (i) : 239 < n - root i ^ 3 := by
    have hmono := Nat.pow_le_pow_left (root_hi i) 3
    have hpoly : (t + 29) ^ 3 = (t + 28) ^ 3 + (3 * t ^ 2 + 171 * t + 2437) := by ring
    rw [ht] at hc
    omega
  let residual (i : Fin 5) : cubePartitions 8 (n - root i ^ 3) :=
    Classical.choice ((eightCubePartitions dickson (remainder i)).to_subtype)
  let f (i : Fin 5) : cubePartitions 9 n := addCube (root_pos i) (cube_le i) (residual i)
  have hf : Function.Injective f := by
    intro i j hij
    have hp : root i ^ 3 ::ₘ (residual i).val.parts = root j ^ 3 ::ₘ (residual j).val.parts :=
      congrArg (fun π => π.val.parts) hij
    have hm : root i ^ 3 ∈ root j ^ 3 ::ₘ (residual j).val.parts :=
      hp ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hm with heq | hmem
    · have hroots := (Nat.pow_left_strictMono (show 3 ≠ 0 by decide)).injective heq
      apply Fin.ext
      dsimp [root] at hroots
      omega
    · have hle := Nat.Partition.le_of_mem_parts hmem
      have hi := large i
      have hj := large j
      have h' := cube_le j
      omega
  change 5 ≤ Nat.card (cubePartitions 9 n)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

private theorem main_of_finite_checks (dickson : EightCubes)
    (at455 : ways 9 455 = 4)
    (small : ∀ n : ℕ, 456 ≤ n → n ≤ 709 → 5 ≤ ways 9 n)
    (middle : ∀ n : ℕ, 709 ≤ n → n ≤ 3145 → 5 ≤ ways 8 n) :
    {n : ℕ | ways 9 n = 4}.Finite ∧ IsGreatest {n : ℕ | ways 9 n = 4} 455 := by
  have hlarge {n : ℕ} (hn : 455 < n) : 5 ≤ ways 9 n := by
    by_cases ht : 29 ^ 3 ≤ n
    · exact ways_at_least_five dickson ht
    by_cases hs : n ≤ 709
    · exact small n (by omega) hs
    let c := Nat.nthRoot 3 (n - 709)
    have hc : c ^ 3 ≤ n - 709 := Nat.pow_nthRoot_le (Or.inl (by decide))
    have hc1 : 1 ≤ c := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by omega)
    have hc28 : c ≤ 28 := by
      have hlt : c < 29 := (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr (by omega)
      omega
    have hnext : n - 709 < (c + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) _
    have hstep : (c + 1) ^ 3 = c ^ 3 + (3 * c ^ 2 + 3 * c + 1) := by ring
    have hsq : c ^ 2 ≤ 28 ^ 2 := Nat.pow_le_pow_left hc28 _
    have hr : n - c ^ 3 ≤ 3145 := by omega
    have hlow : 709 ≤ n - c ^ 3 := by omega
    exact (middle (n - c ^ 3) hlow hr).trans (ways_addCube hc1 (by omega))
  have hsubset : {n : ℕ | ways 9 n = 4} ⊆ Set.Iic 455 := by
    intro n hn
    change ways 9 n = 4 at hn
    change n ≤ 455
    by_contra! h
    have := hlarge h
    omega
  have hfin : (Set.Iic (455 : ℕ)).Finite := by
    apply (Finset.range 456).finite_toSet.subset
    intro m hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  exact ⟨hfin.subset hsubset, at455, hsubset⟩

end ResearchScout.CubePartitions

namespace OMA.R_oeis_a379399_R2

/-- Dickson's eight-cube theorem above its two exceptional values. -/
def H1 : Prop :=
  ∀ n : ℕ, 239 < n → ∃ roots : List ℕ,
    roots.length ≤ 8 ∧ (roots.map (fun r => r ^ 3)).sum = n

/-- The exact count at 455 and the finite ranges used before the tail bound. -/
def H2 : Prop :=
  OMA.S_oeis_a379399.ways 455 = 4 ∧
  (∀ n : ℕ, 456 ≤ n → n ≤ 709 → 5 ≤ OMA.S_oeis_a379399.ways n) ∧
  (∀ n : ℕ, 709 ≤ n → n ≤ 3145 →
    5 ≤ {π : n.Partition | π.parts.card ≤ 8 ∧ ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3}.ncard)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379399.main := by
  intro h ⟨at455, small, middle⟩
  exact ResearchScout.CubePartitions.main_of_finite_checks h at455 small middle

end OMA.R_oeis_a379399_R2
