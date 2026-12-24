import OMAStatements.S_oeis_a394750

/-!
# Finite record comparisons for OEIS A394750

Credit: @darylmartis (AI-assisted).
The table includes the 22 published terms and Hugo Pfoertner's two candidates.
The public interval calculation and its independent check are at
https://github.com/darylmartis/palomar-sequence-proofs/tree/09451cd73c3018e24734d5bc2aecb6bf6ee4e7aa/A394750 .
This reduction proves the even case from the original Euler product, eliminates
comparisons against all earlier nonrecords, and recovers the two exact Nat.nth
indices. The two hypotheses are finite comparisons of the original real constants.
-/

namespace OMA.R_oeis_a394750_R2

open OMA.S_oeis_a394750 Filter
open scoped Topology

/-- The candidate constants are positive at the start and strictly increase on the table. -/
def H1 : Prop :=
  let candidates : Finset ℕ :=
    {1,43,73,109,283,619,2293,6163,7759,23929,42739,56269,82009,90073,153409,
     169933,211999,249439,321889,328063,349513,501229,752293,1354363}
  0 < hardyLittlewoodConst 1 ∧
  StrictMonoOn hardyLittlewoodConst (candidates : Set ℕ)

/-- Each unlisted odd challenger up to the endpoint stays at or below its incumbent.
Weak inequality is essential because distinct parameters can have the same constant. -/
def H2 : Prop :=
  let candidates : Finset ℕ :=
    {1,43,73,109,283,619,2293,6163,7759,23929,42739,56269,82009,90073,153409,
     169933,211999,249439,321889,328063,349513,501229,752293,1354363}
  ∀ k : ℕ, 1 ≤ k → k ≤ 1354363 → Odd k → k ∉ candidates →
  hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (· ≤ k)).sup id)

private theorem even_zero {k : ℕ} (hk : Even k) : hardyLittlewoodConst k = 0 := by
  obtain ⟨t, ht⟩ := hk
  have hz : (k : ZMod 2) = 0 := by
    rw [ht, Nat.cast_add]; exact CharTwo.add_self_eq_zero _
  have htwo : solCount k 2 = 2 := by
    change ((Finset.univ : Finset (ZMod 2)).filter
      (fun x => x ^ 2 + x - (k : ZMod 2) = 0)).card = 2
    rw [hz]
    decide
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  symm
  apply Finset.prod_eq_zero (i := 2)
  · simp [Nat.prime_two, hn]
  · rw [htwo]; norm_num

section

variable {candidates : Finset ℕ}

private theorem incumbent_spec (h1 : 1 ∈ candidates) {k : ℕ} (hk : 1 ≤ k) :
    (candidates.filter (· ≤ k)).sup id ∈ candidates ∧ (candidates.filter (· ≤ k)).sup id ≤ k := by
  have hne : (candidates.filter (· ≤ k)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨h1,hk⟩⟩
  have hmem := Finset.sup_mem_of_nonempty (f := id) hne
  simpa using hmem

private theorem candidate_pos (h : 0 ∉ candidates) {k : ℕ} (hk : k ∈ candidates) : 1 ≤ k := by
  by_contra! hn
  have : k = 0 := by omega
  exact h (this ▸ hk)

private theorem dominates (one : 1 ∈ candidates) (zero : 0 ∉ candidates)
    (h1 : 0 < hardyLittlewoodConst 1 ∧ StrictMonoOn hardyLittlewoodConst (candidates : Set ℕ))
    (h2 : ∀ k : ℕ, 1 ≤ k → k ≤ 1354363 → Odd k → k ∉ candidates →
      hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (· ≤ k)).sup id)) {k : ℕ} (hk : 1 ≤ k) (hb : k ≤ 1354363) :
    hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (· ≤ k)).sup id) := by
  have ⟨hm,hle⟩ := incumbent_spec one hk
  by_cases hc : k ∈ candidates
  · have hh : k ≤ (candidates.filter (· ≤ k)).sup id := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hc,le_rfl⟩)
    exact le_of_eq (congrArg hardyLittlewoodConst (le_antisymm hh hle))
  · rcases Nat.even_or_odd k with he | ho
    · rw [even_zero he]
      exact (h1.1.le.trans (h1.2.monotoneOn one hm (candidate_pos zero hm)))
    · exact h2 _ hk hb ho hc

private theorem record_iff (one : 1 ∈ candidates) (zero : 0 ∉ candidates)
    (h1 : 0 < hardyLittlewoodConst 1 ∧ StrictMonoOn hardyLittlewoodConst (candidates : Set ℕ))
    (h2 : ∀ k : ℕ, 1 ≤ k → k ≤ 1354363 → Odd k → k ∉ candidates →
      hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (· ≤ k)).sup id)) {n : ℕ} (hb : n ≤ 1354363) :
    IsRecord n ↔ n ∈ candidates := by
  constructor
  · intro hr
    have ⟨hm,hle⟩ := incumbent_spec one hr.1
    by_contra hc
    have hs : (candidates.filter (· ≤ n)).sup id < n := lt_of_le_of_ne hle (fun h => hc (h ▸ hm))
    exact (hr.2 _ (candidate_pos zero hm) hs).not_ge (dominates one zero h1 h2 hr.1 hb)
  · intro hc
    refine ⟨candidate_pos zero hc, ?_⟩
    intro j hj hjn
    have ⟨hm,hle⟩ := incumbent_spec one hj
    exact lt_of_le_of_lt (dominates one zero h1 h2 hj (by omega)) (h1.2 hm hc (by omega))

open Classical in
private theorem count_before (one : 1 ∈ candidates) (zero : 0 ∉ candidates)
    (h1 : 0 < hardyLittlewoodConst 1 ∧ StrictMonoOn hardyLittlewoodConst (candidates : Set ℕ))
    (h2 : ∀ k : ℕ, 1 ≤ k → k ≤ 1354363 → Odd k → k ∉ candidates →
      hardyLittlewoodConst k ≤ hardyLittlewoodConst ((candidates.filter (· ≤ k)).sup id)) {k : ℕ} (hk : k ≤ 1354363) :
    Nat.count IsRecord k = (candidates.filter (· < k)).card := by
  classical
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h,hr⟩ => ⟨(record_iff one zero h1 h2 (by omega)).mp hr,h⟩,
         fun ⟨hc,h⟩ => ⟨h,(record_iff one zero h1 h2 (by omega)).mpr hc⟩⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394750.main := by
  intro h1 h2
  classical
  let candidates : Finset ℕ :=
    {1,43,73,109,283,619,2293,6163,7759,23929,42739,56269,82009,90073,153409,
     169933,211999,249439,321889,328063,349513,501229,752293,1354363}
  have one : 1 ∈ candidates := by decide
  have zero : 0 ∉ candidates := by decide
  constructor
  · have hr : IsRecord 752293 := (record_iff one zero h1 h2 (by decide)).mpr (by decide)
    have hc := count_before one zero h1 h2 (k := 752293) (by decide)
    have hn : (candidates.filter (· < 752293)).card = 22 := by decide
    change Nat.nth IsRecord 22 = 752293
    rw [← hn, ← hc, Nat.nth_count hr]
  · have hr : IsRecord 1354363 := (record_iff one zero h1 h2 (by decide)).mpr (by decide)
    have hc := count_before one zero h1 h2 (k := 1354363) (by decide)
    have hn : (candidates.filter (· < 1354363)).card = 23 := by decide
    change Nat.nth IsRecord 23 = 1354363
    rw [← hn, ← hc, Nat.nth_count hr]

end OMA.R_oeis_a394750_R2
