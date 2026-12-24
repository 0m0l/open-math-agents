import OMAStatements.S_oeis_a255999
import Mathlib

-- Reduction oeis-a255999.R1 of A255999: Position of the n-th prime in A253279.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` builds the greedy spiral of the statement and then shows that a value which is eligible at
arbitrarily late cells must occur in it.

Construction. The five prefilled cells get their values and every other cell gets the least
eligible value. For that to be well defined the eligible set must be nonempty: if every filled
neighbour of the cell carries a value `≥ 2`, then a large multiple of the product of those values
is eligible. The one value below `2` is the `1` at the centre, and the centre's four axial
neighbours are exactly the prefilled cells `1, 3, 5, 7`, so no greedy cell ever touches it. That
geometric fact about the spiral of the statement is `H1`.

Occurrence. The entries are pairwise distinct, so only finitely many cells carry a value `≤ p`;
past that point a prime `p` that is eligible at some cell would beat the cell's own larger value,
contradicting minimality. Hence a prime `p > 5` that never occurs cannot be eligible arbitrarily
late, while `2, 3, 5` sit at the prefilled cells `1, 3, 7`. Eligibility of a prime at a cell says
exactly that every filled neighbour of that cell is a multiple of it (a prime shares a factor with
a value only by dividing it), which is `H2`: the appearance mechanism of A253279, stated for a
prime that never occurs, so it is vacuous as soon as the conjecture holds.
-/

namespace OMA.R_oeis_a255999_R1

open OMA.S_oeis_a255999

private theorem isSeed_iff {n : ℕ} :
    IsSeed n ↔ (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7) := Iff.rfl

/-- Geometry of the spiral: only the four prefilled axial cells touch the centre (`H1`). -/
private def Geo : Prop := ∀ n : ℕ, ¬ IsSeed n → ¬ Adjacent (position 0) (position n)

/-- The greedy rule of the statement. -/
private def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ a 3 = 3 ∧ a 5 = 4 ∧ a 7 = 5 ∧
    ∀ n : ℕ, ¬ IsSeed n → IsLeast {b : ℕ | Eligible a n b} (a n)

/-- The values of the centre and its four axial neighbours. -/
private def seedVal : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 3 => 3
  | 5 => 4
  | _ => 5

/-- The prefilled cells, before any greedy step. -/
private def base (j : ℕ) : ℕ :=
  if j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 then seedVal j else 0

/-- The value chosen at cell `n` from the values already known. -/
private noncomputable def nextVal (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 then seedVal n else sInf {v : ℕ | Eligible b n v}

/-- The first `n` greedy cells, on top of the prefilled ones. -/
private noncomputable def pre : ℕ → ℕ → ℕ
  | 0 => base
  | n + 1 => Function.update (pre n) n (nextVal (pre n) n)

/-- The sequence of the statement. -/
private noncomputable def term (n : ℕ) : ℕ := pre (n + 1) n

private theorem term_eq (n : ℕ) : term n = nextVal (pre n) n := by
  simp [term, pre]

private theorem term_seed {n : ℕ} (h : IsSeed n) : term n = seedVal n := by
  rw [term_eq, nextVal, if_pos (isSeed_iff.mp h)]

private theorem base_eq {j : ℕ} (h : IsSeed j) : base j = seedVal j := by
  rw [base, if_pos (isSeed_iff.mp h)]

/-- The values consulted at cell `n` are the final ones. -/
private theorem pre_eq : ∀ n j : ℕ, (j < n ∨ IsSeed j) → pre n j = term j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rcases hj with hj | hj
    · omega
    · rw [pre, base_eq hj, term_seed hj]
  | succ n ih =>
    intro j hj
    by_cases hjn : j = n
    · subst hjn
      rfl
    · rw [pre, Function.update_of_ne hjn]
      refine ih j ?_
      rcases hj with hj | hj
      · exact Or.inl (by omega)
      · exact Or.inr hj

private theorem eligible_congr {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j : ℕ, (j < n ∨ IsSeed j) → a j = b j) (v : ℕ) :
    Eligible a n v ↔ Eligible b n v := by
  unfold Eligible
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_, fun j hj hadj => ?_⟩
    · rw [← h j (Or.inl hj)]; exact h2 j hj
    · rw [← h j hj]; exact h3 j hj hadj
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_, fun j hj hadj => ?_⟩
    · rw [h j (Or.inl hj)]; exact h2 j hj
    · rw [h j hj]; exact h3 j hj hadj

private theorem term_big {n : ℕ} (h : ¬ IsSeed n) :
    term n = sInf {v : ℕ | Eligible term n v} := by
  rw [term_eq, nextVal, if_neg (fun hc => h (isSeed_iff.mpr hc))]
  congr 1
  ext v
  exact eligible_congr (fun j hj => pre_eq n j hj) v

/-! ### The greedy sequence exists -/

/-- A large multiple of the filled neighbours' values is eligible. -/
private theorem nonempty_elig {a : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ j : ℕ, (j < n ∨ IsSeed j) → 0 < a j)
    (hnb : ∀ j : ℕ, (j < n ∨ IsSeed j) → Adjacent (position j) (position n) → 2 ≤ a j) :
    {v : ℕ | Eligible a n v}.Nonempty := by
  classical
  set S : Finset ℕ := Finset.range n ∪ {0, 1, 3, 5, 7} with hSdef
  have hmem : ∀ j : ℕ, (j < n ∨ IsSeed j) → j ∈ S := by
    intro j hj
    rcases hj with hj | hj
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj)
    · refine Finset.mem_union_right _ ?_
      rcases isSeed_iff.mp hj with rfl | rfl | rfl | rfl | rfl <;> decide
  have hsub : ∀ j ∈ S, (j < n ∨ IsSeed j) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Or.inl (Finset.mem_range.mp hj)
    · right
      fin_cases hj <;> simp [IsSeed]
  have hPpos : 0 < ∏ j ∈ S, a j := Finset.prod_pos fun j hj => hpos j (hsub j hj)
  set P : ℕ := ∏ j ∈ S, a j with hPdef
  set M : ℕ := (Finset.range n).sup a with hMdef
  have hbig : M + 6 ≤ P * (M + 6) := Nat.le_mul_of_pos_left _ hPpos
  have hfive : 5 < P * (M + 6) := lt_of_lt_of_le (by omega) hbig
  refine ⟨P * (M + 6), hfive, ?_, ?_⟩
  · intro j hj
    have h1 : a j ≤ M := Finset.le_sup (Finset.mem_range.mpr hj)
    exact Nat.ne_of_lt (lt_of_le_of_lt h1 (lt_of_lt_of_le (by omega) hbig))
  · intro j hj hadj
    have hdvd : a j ∣ P * (M + 6) := (Finset.dvd_prod_of_mem a (hmem j hj)).mul_right _
    have h2 := hnb j hj hadj
    have hdg : a j ∣ Nat.gcd (P * (M + 6)) (a j) := Nat.dvd_gcd hdvd dvd_rfl
    have hgp : 0 < Nat.gcd (P * (M + 6)) (a j) := Nat.gcd_pos_of_pos_right _ (by omega)
    have hle := Nat.le_of_dvd hgp hdg
    omega

private theorem seedVal_pos {j : ℕ} (h : IsSeed j) : 0 < seedVal j := by
  rcases isSeed_iff.mp h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem seedVal_le {j : ℕ} (h : IsSeed j) : seedVal j ≤ 5 := by
  rcases isSeed_iff.mp h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem seedVal_two {j : ℕ} (h : IsSeed j) (h0 : j ≠ 0) : 2 ≤ seedVal j := by
  rcases isSeed_iff.mp h with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  all_goals decide

/-- The eligible set at a greedy cell is nonempty once the earlier values are known. -/
private theorem nonempty_below (hgeo : Geo) {n : ℕ} (hn : ¬ IsSeed n)
    (ih : ∀ j, j < n → 0 < term j ∧ (j ≠ 0 → 2 ≤ term j)) :
    {v : ℕ | Eligible term n v}.Nonempty := by
  refine nonempty_elig (fun j hj => ?_) (fun j hj hadj => ?_)
  · rcases hj with hj | hj
    · exact (ih j hj).1
    · rw [term_seed hj]; exact seedVal_pos hj
  · have hj0 : j ≠ 0 := by
      rintro rfl
      exact hgeo n hn hadj
    rcases hj with hj | hj
    · exact (ih j hj).2 hj0
    · rw [term_seed hj]; exact seedVal_two hj hj0

private theorem term_props (hgeo : Geo) :
    ∀ n : ℕ, 0 < term n ∧ (n ≠ 0 → 2 ≤ term n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : IsSeed n
    · rw [term_seed hs]
      exact ⟨seedVal_pos hs, fun h0 => seedVal_two hs h0⟩
    · have h5 : 5 < sInf {v : ℕ | Eligible term n v} :=
        (Nat.sInf_mem (nonempty_below hgeo hs (fun j hj => ih j hj))).1
      rw [term_big hs]
      exact ⟨by omega, fun _ => by omega⟩

private theorem greedy_term (hgeo : Geo) : Greedy term := by
  have h0 : term 0 = 1 := by rw [term_seed (isSeed_iff.mpr (by norm_num))]; rfl
  have h1 : term 1 = 2 := by rw [term_seed (isSeed_iff.mpr (by norm_num))]; rfl
  have h3 : term 3 = 3 := by rw [term_seed (isSeed_iff.mpr (by norm_num))]; rfl
  have h5 : term 5 = 4 := by rw [term_seed (isSeed_iff.mpr (by norm_num))]; rfl
  have h7 : term 7 = 5 := by rw [term_seed (isSeed_iff.mpr (by norm_num))]; rfl
  refine ⟨h0, h1, h3, h5, h7, fun n hn => ?_⟩
  have hne := nonempty_below hgeo hn (fun j _ => term_props hgeo j)
  rw [term_big hn]
  exact ⟨Nat.sInf_mem hne, fun v hv => Nat.sInf_le hv⟩

private theorem term_gt_five (hgeo : Geo) {n : ℕ} (hn : ¬ IsSeed n) : 5 < term n := by
  have hne := nonempty_below hgeo hn (fun j _ => term_props hgeo j)
  rw [term_big hn]
  exact (Nat.sInf_mem hne).1

/-! ### The entries are pairwise distinct -/

private theorem term_ne (hgeo : Geo) {i j : ℕ} (hij : i < j) : term i ≠ term j := by
  by_cases hi : IsSeed i <;> by_cases hj : IsSeed j
  · rw [term_seed hi, term_seed hj]
    rcases isSeed_iff.mp hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases isSeed_iff.mp hj with rfl | rfl | rfl | rfl | rfl <;>
        first
          | omega
          | decide
  · have hle : term i ≤ 5 := by rw [term_seed hi]; exact seedVal_le hi
    have := term_gt_five hgeo hj
    omega
  · have hle : term j ≤ 5 := by rw [term_seed hj]; exact seedVal_le hj
    have := term_gt_five hgeo hi
    omega
  · have he : Eligible term j (term j) := ((greedy_term hgeo).2.2.2.2.2 j hj).1
    exact fun h => he.2.1 i hij h

private theorem term_inj (hgeo : Geo) : Function.Injective term := by
  intro i j h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (term_ne hgeo hlt)
  · exact heq
  · exact absurd h.symm (term_ne hgeo hgt)

/-- Past some point every entry exceeds `m`. -/
private theorem big_after (hgeo : Geo) (m : ℕ) : ∃ T : ℕ, ∀ j, T ≤ j → m < term j := by
  have hf := (Set.finite_Iic m).preimage (term_inj hgeo).injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, fun j hj => ?_⟩
  by_contra hcon
  push_neg at hcon
  have e : j ≤ b := hb (show j ∈ term ⁻¹' Set.Iic m from hcon)
  omega

/-! ### The appearance mechanism -/

/-- Geometry of the spiral: only the four prefilled axial cells touch the centre. -/
def H1 : Prop := ∀ n : ℕ, ¬ IsSeed n → ¬ Adjacent (position 0) (position n)

/-- For a prime that never occurs, arbitrarily late cells have all their filled neighbours
divisible by it. This is how A253279 lets a prime in, and it is vacuous once the conjecture
holds. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ,
    (a 0 = 1 ∧ a 1 = 2 ∧ a 3 = 3 ∧ a 5 = 4 ∧ a 7 = 5 ∧
      ∀ n : ℕ, ¬ IsSeed n → IsLeast {b : ℕ | Eligible a n b} (a n)) →
    ∀ p : ℕ, p.Prime → 5 < p → (∀ n : ℕ, a n ≠ p) →
      ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
        ∀ j : ℕ, (j < n ∨ IsSeed j) → Adjacent (position j) (position n) → p ∣ a j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255999.main := by
  intro hgeo hmech
  obtain ⟨h0, h1, h3, h5, h7, hleast⟩ := greedy_term hgeo
  refine ⟨term, h0, h1, h3, h5, h7, hleast, fun p hp => ?_⟩
  by_cases hsmall : p ≤ 5
  · interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨1, h1⟩
    · exact ⟨3, h3⟩
    · exact absurd hp (by decide)
    · exact ⟨7, h7⟩
  · push_neg at hsmall
    by_contra hcon
    push_neg at hcon
    obtain ⟨T, hT⟩ := big_after hgeo p
    obtain ⟨n, hn, hdvd⟩ :=
      hmech term ⟨h0, h1, h3, h5, h7, hleast⟩ p hp hsmall hcon (T + 8)
    have hns : ¬ IsSeed n := by
      intro hs
      rcases isSeed_iff.mp hs with rfl | rfl | rfl | rfl | rfl <;> omega
    have helig : Eligible term n p := by
      refine ⟨hsmall, fun j _ => hcon j, fun j hj hadj => ?_⟩
      rw [Nat.gcd_eq_left (hdvd j hj hadj)]
      omega
    have hle : term n ≤ p := (hleast n hns).2 helig
    have hgt : p < term n := hT n (by omega)
    omega

end OMA.R_oeis_a255999_R1
