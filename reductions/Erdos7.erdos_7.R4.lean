import FormalConjectures.ErdosProblems.«7»

/-!
# Multiplicity-2 coprime-to-6 unrolling for odd covering systems

Reduce Erdős Problem 7 to finding a finite multiplicity-2 covering system of `ℤ`
using odd moduli greater than `1` that are not divisible by `3`. Each modulus `d`
in the base set `S` may be used for two residue classes `a d` and `b d` modulo `d`.
The second hypothesis unrolls the entire second layer `b d (mod d)` into pairwise
distinct odd moduli greater than `1` divisible by `3`, which are automatically
disjoint from `S`.
-/

-- Credit: @chenyk2000

namespace OMA.R_Erdos7_erdos_7_R4

open scoped Pointwise

/-- A finite multiplicity-2 covering system of `ℤ` using odd moduli `> 1` not divisible by `3`. -/
def H1 : Prop :=
  ∃ (S : Finset ℕ) (a b : ℕ → ℤ),
    (∀ d ∈ S, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d) ∧
    ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - a d ∨ (d : ℤ) ∣ z - b d

/-- Any finite union of congruence classes with odd moduli `> 1` coprime to `3`
can be covered by distinct odd moduli `> 1` divisible by `3`. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ → ℤ),
    (∀ d ∈ S, 1 < d ∧ Odd d ∧ ¬ 3 ∣ d) →
    ∃ (T : Finset ℕ) (c : ℕ → ℤ),
      (∀ m ∈ T, 1 < m ∧ Odd m ∧ 3 ∣ m) ∧
      ∀ z : ℤ, (∃ d ∈ S, (d : ℤ) ∣ z - b d) → ∃ m ∈ T, (m : ℤ) ∣ z - c m

/-- Congruence classes with distinct odd positive moduli define a strict ideal
covering system avoiding `Ideal.span {2}`. -/
lemma integer_cover (S : Finset ℕ) (r : ℕ → ℤ)
    (valid : ∀ d ∈ S, 1 < d ∧ Odd d)
    (cover : ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - r d) :
    ∃ C : StrictCoveringSystem ℤ, ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  classical
  let I : S → Ideal ℤ := fun i => Ideal.span {(i.val : ℤ)}
  have gen (i : S) : (i.val : ℤ) ∈ I i := Ideal.subset_span (Set.mem_singleton _)
  have proper (i : S) : I i ≠ ⊤ := by
    intro heq
    have hmem : (1 : ℤ) ∈ I i := by rw [heq]; trivial
    have hInt : (i.val : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hmem
    have hNat : i.val ∣ 1 := by exact_mod_cast hInt
    exact (ne_of_gt (valid i i.property).1) (Nat.dvd_one.mp hNat)
  refine ⟨{
    ι := S
    residue := fun i => r i
    moduli := I
    unionCovers := ?_
    ne_bot := ?_
    ne_top := proper
    injective_moduli := ?_
  }, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨d, hd, hdiv⟩ := cover z
    refine Set.mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩
    refine ⟨r d, rfl, z - r d, Ideal.mem_span_singleton.mpr hdiv, ?_⟩
    change r d + (z - r d) = z
    omega
  · intro i heq
    have hmem := gen i
    rw [heq] at hmem
    have hz : (i.val : ℤ) = 0 := hmem
    have hn : i.val = 0 := by exact_mod_cast hz
    have := (valid i i.property).1
    omega
  · intro i j heq
    apply Subtype.ext
    have hi : (i.val : ℤ) ∈ I j := heq ▸ gen i
    have hj : (j.val : ℤ) ∈ I i := heq.symm ▸ gen j
    have hij : (i.val : ℤ) ∣ (j.val : ℤ) := Ideal.mem_span_singleton.mp hj
    have hji : (j.val : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp hi
    exact Nat.dvd_antisymm (by exact_mod_cast hij) (by exact_mod_cast hji)
  · intro i
    refine ⟨?_, proper i⟩
    intro hle
    have hInt : (2 : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp (hle (gen i))
    have hNat : 2 ∣ i.val := by exact_mod_cast hInt
    obtain ⟨k, hk⟩ := (valid i i.property).2
    obtain ⟨l, hl⟩ := hNat
    omega

theorem main : H1 → H2 → type_of% @Erdos7.erdos_7 := by
  classical
  rintro ⟨S, a, b, hS, hcov⟩ unroll
  obtain ⟨T, c, hT, hTcov⟩ := unroll S b hS
  have disjoint : ∀ m ∈ T, m ∉ S := by
    intro m hmT hmS
    exact (hS m hmS).2.2 (hT m hmT).2.2
  apply integer_cover (S ∪ T) (fun m => if m ∈ S then a m else c m)
  · intro m hm
    rcases Finset.mem_union.mp hm with hmS | hmT
    · exact ⟨(hS m hmS).1, (hS m hmS).2.1⟩
    · exact ⟨(hT m hmT).1, (hT m hmT).2.1⟩
  · intro z
    obtain ⟨d, hdS, hdz | hdb⟩ := hcov z
    · exact ⟨d, Finset.mem_union_left _ hdS, by simpa only [if_pos hdS] using hdz⟩
    · obtain ⟨m, hmT, hmz⟩ := hTcov z ⟨d, hdS, hdb⟩
      exact ⟨m, Finset.mem_union_right _ hmT, by simpa only [if_neg (disjoint m hmT)] using hmz⟩

end OMA.R_Erdos7_erdos_7_R4
