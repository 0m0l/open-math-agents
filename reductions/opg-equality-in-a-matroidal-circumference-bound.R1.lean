import OMAStatements.S_opg_equality_in_a_matroidal_circumference_bound

-- Reduction opg-equality-in-a-matroidal-circumference-bound.R1 of Equality in a matroidal circumference bound
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Equality in the matroidal circumference bound `2 |E(M)| = c(M) c(M✶)` for Tutte 3-connected finite
matroids, step R1: unconditional ground-set cardinality `|E| = 8` for `AG(3, 2)`, Tutte duality of
`k`-separations and 3-connectivity (`ThreeConnected M✶ ↔ ThreeConnected M`), circuit lower bounds
`3 ≤ c(M) ≤ |E|` and `3 ≤ c(M✶) ≤ |E|`, unconditional elimination of `|E| ∈ {4, 5, 7}` and of all
prime ground-set sizes `|E| = p`, and the ground-set size split between `|E| ∈ {6, 8, 9}` and
composite `10 ≤ |E|`.

What this file proves unconditionally:
1. Ground-Set Size of `AG(3, 2)` (`encard_eq_eight_of_isoAG32`, `not_isoAG32_of_encard_ne_eight`):
   Any bijection `Set.BijOn f M.E Set.univ` onto `Fin 3 → ZMod 2` forces `M.E.encard = 8`, so
   `¬ IsoAG32 M` holds whenever `M.E.encard ≠ 8` (in particular for all `10 ≤ M.E.encard`).
2. Self-Duality of Tutte `k`-Separations and 3-Connectivity (`hasSeparation_dual_iff`,
   `threeConnected_dual_iff`):
   From Tutte rank duality `M✶.eRk X + M.eRank = M.eRk (M.E \ X) + X.encard` on `[M.Finite]`,
   `HasSeparation M✶ k ↔ HasSeparation M k` for all `k : ℕ`, so `ThreeConnected M✶ ↔ ThreeConnected M`.
3. Circuit Lower Bounds and Elimination of `|E| = 4` and All Prime Cardinalities
   (`three_le_circuit_of_threeConnected`, `circumference_le_encard`,
   `three_le_circumference_of_threeConnected`, `equality_bounds_and_composite`):
   Every circuit `C` of a finite 3-connected matroid with `4 ≤ M.E.encard` has `3 ≤ C.encard` (a
   circuit of size `1` or `2` produces a `1`- or `2`-separation). Under equality
   `2 * M.E.encard = circumference M * circumference M✶`, both `M` and `M✶` have circumference in
   `[3, M.E.encard]`. Consequently `M.E.encard ≠ 4` (since `2 * 4 < 3 * 3`) and `M.E.encard` can
   never be a prime `p` (since `p ∣ c₁ * c₂` with `3 ≤ c₁, c₂ ≤ p` forces `{c₁, c₂} = {p, 2}`, a
   contradiction), unconditionally ruling out `|E| = 4, 5, 7, 11, 13, ...` and leaving only
   `6 ≤ M.E.encard` with composite ground-set cardinality.

Remaining two-way ground-set size split (`6 ≤ M.E.encard`, composite `M.E.encard`,
`ThreeConnected M`, `ThreeConnected M✶`, `3 ≤ circumference M`, `3 ≤ circumference M✶`):
* `H1`: Small matroids (`6 ≤ M.E.encard ≤ 9` with `M.E.encard ≠ 7`, i.e. `|E| ∈ {6, 8, 9}`) —
  reported verified up to `9` elements, where `AG(3, 2)` at `|E| = 8` attains `2 · 8 = 4 · 4`.
* `H2`: Large composite matroids (`10 ≤ M.E.encard` and `M.E.encard` non-prime) — strict
  non-equality `2 * M.E.encard ≠ circumference M * circumference M✶` (open problem).
-/

open OMA.S_opg_equality_in_a_matroidal_circumference_bound

namespace OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1

/-- Every matroid isomorphic to `AG(3, 2)` has ground-set size `8`. -/
private lemma encard_eq_eight_of_isoAG32 {α : Type} {M : Matroid α} (h : IsoAG32 M) :
    M.E.encard = 8 := by
  rcases h with ⟨f, hbij, _⟩
  rw [← hbij.injOn.encard_image, hbij.image_eq, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  decide

/-- No matroid with `M.E.encard ≠ 8` can be isomorphic to `AG(3, 2)`. -/
private lemma not_isoAG32_of_encard_ne_eight {α : Type} {M : Matroid α}
    (hne : M.E.encard ≠ 8) :
    ¬ IsoAG32 M :=
  fun hiso => hne (encard_eq_eight_of_isoAG32 hiso)

/-- Tutte `k`-separations are invariant under matroid duality on finite matroids. -/
private lemma hasSeparation_dual_iff {α : Type} (M : Matroid α) [M.Finite] (k : ℕ) :
    HasSeparation M✶ k ↔ HasSeparation M k := by
  have haux : ∀ (N : Matroid α) [N.Finite], HasSeparation N k → HasSeparation N✶ k := by
    intro N _ hsep
    rcases hsep with ⟨X, hX, hkX, hkXc, hrk⟩
    refine ⟨X, ?_, hkX, ?_, ?_⟩
    · simpa [Matroid.dual_ground] using hX
    · simpa [Matroid.dual_ground] using hkXc
    · rw [Matroid.dual_ground]
      have h1 : N✶.eRk X + N.eRank = N.eRk (N.E \ X) + X.encard :=
        Matroid.eRk_dual_add_eRank N X hX
      have hXsub : N.E \ X ⊆ N.E := Set.sdiff_subset
      have h2 : N✶.eRk (N.E \ X) + N.eRank = N.eRk (N.E \ (N.E \ X)) + (N.E \ X).encard :=
        Matroid.eRk_dual_add_eRank N (N.E \ X) hXsub
      rw [Set.sdiff_sdiff_cancel_left hX] at h2
      have htot : N✶.eRank + N.eRank = N.E.encard := by
        have h0 := Matroid.eRk_dual_add_eRank N N.E Set.Subset.rfl
        rw [← Matroid.dual_ground, Matroid.eRk_ground] at h0
        rw [Matroid.dual_ground, sdiff_self, Set.bot_eq_empty, Matroid.eRk_empty, zero_add] at h0
        exact h0
      have hpart : (N.E \ X).encard + X.encard = N.E.encard :=
        Set.encard_sdiff_add_encard_of_subset hX
      have hfinE : N.E.encard ≠ ⊤ := N.ground_finite.encard_lt_top.ne
      have hfinX : X.encard ≠ ⊤ := (N.ground_finite.subset hX).encard_lt_top.ne
      have hfinXc : (N.E \ X).encard ≠ ⊤ :=
        (N.ground_finite.subset Set.sdiff_subset).encard_lt_top.ne
      have hfinR : N.eRank ≠ ⊤ :=
        (N.eRank_le_encard_ground.trans_lt N.ground_finite.encard_lt_top).ne
      have hfinRd : N✶.eRank ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at htot
        exact hfinE htot.symm
      have hfinRkX : N.eRk X ≠ ⊤ :=
        ((Matroid.eRk_le_eRank N X).trans_lt (lt_top_iff_ne_top.mpr hfinR)).ne
      have hfinRkXc : N.eRk (N.E \ X) ≠ ⊤ :=
        ((Matroid.eRk_le_eRank N (N.E \ X)).trans_lt (lt_top_iff_ne_top.mpr hfinR)).ne
      have hfinRkdX : N✶.eRk X ≠ ⊤ :=
        ((Matroid.eRk_le_eRank N✶ X).trans_lt (lt_top_iff_ne_top.mpr hfinRd)).ne
      have hfinRkdXc : N✶.eRk (N.E \ X) ≠ ⊤ :=
        ((Matroid.eRk_le_eRank N✶ (N.E \ X)).trans_lt (lt_top_iff_ne_top.mpr hfinRd)).ne
      lift N.E.encard to ℕ using hfinE with nE
      lift X.encard to ℕ using hfinX with nX
      lift (N.E \ X).encard to ℕ using hfinXc with nXc
      lift N.eRank to ℕ using hfinR with rN
      lift N✶.eRank to ℕ using hfinRd with rNd
      lift N.eRk X to ℕ using hfinRkX with rX
      lift N.eRk (N.E \ X) to ℕ using hfinRkXc with rXc
      lift N✶.eRk X to ℕ using hfinRkdX with rdX
      lift N✶.eRk (N.E \ X) to ℕ using hfinRkdXc with rdXc
      norm_cast at h1 h2 htot hpart hrk ⊢
      omega
  constructor
  · intro h
    have hdd : HasSeparation M✶✶ k := haux M✶ h
    simpa [Matroid.dual_dual] using hdd
  · exact haux M

/-- Tutte 3-connectivity is invariant under matroid duality on finite matroids. -/
private lemma threeConnected_dual_iff {α : Type} (M : Matroid α) [M.Finite] :
    ThreeConnected M✶ ↔ ThreeConnected M := by
  simp only [ThreeConnected, hasSeparation_dual_iff]

/-- Every circuit of a finite 3-connected matroid with `4 ≤ M.E.encard` has size at least `3`. -/
private lemma three_le_circuit_of_threeConnected {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ M.E.encard) (h3c : ThreeConnected M) {C : Set α} (hC : M.IsCircuit C) :
    3 ≤ C.encard := by
  have hsub : C ⊆ M.E := hC.subset_ground
  have hne : 1 ≤ C.encard := Set.one_le_encard_iff_nonempty.mpr hC.nonempty
  have hrkC : M.eRk C + 1 = C.encard := hC.eRk_add_one_eq
  have hrkCompl : M.eRk (M.E \ C) ≤ M.eRank := Matroid.eRk_le_eRank M (M.E \ C)
  have hpart : (M.E \ C).encard + C.encard = M.E.encard :=
    Set.encard_sdiff_add_encard_of_subset hsub
  have hfinE : M.E.encard ≠ ⊤ := M.ground_finite.encard_lt_top.ne
  have hfinC : C.encard ≠ ⊤ := (M.ground_finite.subset hsub).encard_lt_top.ne
  have hfinCompl : (M.E \ C).encard ≠ ⊤ :=
    (M.ground_finite.subset Set.sdiff_subset).encard_lt_top.ne
  have hfinR : M.eRank ≠ ⊤ :=
    (M.eRank_le_encard_ground.trans_lt M.ground_finite.encard_lt_top).ne
  have hfinRkC : M.eRk C ≠ ⊤ :=
    ((Matroid.eRk_le_eRank M C).trans_lt (lt_top_iff_ne_top.mpr hfinR)).ne
  have hfinRkCompl : M.eRk (M.E \ C) ≠ ⊤ :=
    (hrkCompl.trans_lt (lt_top_iff_ne_top.mpr hfinR)).ne
  lift M.E.encard to ℕ using hfinE with nE
  lift C.encard to ℕ using hfinC with nC hnC
  lift (M.E \ C).encard to ℕ using hfinCompl with nCc hnCc
  lift M.eRank to ℕ using hfinR with rM hrM
  lift M.eRk C to ℕ using hfinRkC with rC hrC
  lift M.eRk (M.E \ C) to ℕ using hfinRkCompl with rCc hrCc
  norm_cast at h4 hne hrkC hrkCompl hpart ⊢
  by_contra hlt3
  have h12 : nC = 1 ∨ nC = 2 := by omega
  rcases h12 with hc1 | hc2
  · apply h3c.1
    refine ⟨C, hsub, ?_, ?_, ?_⟩
    · rw [← hnC, hc1]
    · rw [← hnCc]
      norm_cast
      omega
    · rw [← hrC, ← hrCc, ← hrM]
      norm_cast
      omega
  · apply h3c.2
    refine ⟨C, hsub, ?_, ?_, ?_⟩
    · rw [← hnC, hc2]
    · rw [← hnCc]
      norm_cast
      omega
    · rw [← hrC, ← hrCc, ← hrM]
      norm_cast
      omega

/-- The circumference of any matroid is bounded above by the cardinality of its ground set. -/
private lemma circumference_le_encard {α : Type} (M : Matroid α) :
    circumference M ≤ M.E.encard :=
  iSup₂_le (fun _ hC => Set.encard_le_encard hC.subset_ground)

/-- Nonzero circumference witnesses the existence of at least one circuit. -/
private lemma exists_circuit_of_circumference_ne_zero {α : Type} {M : Matroid α}
    (hne : circumference M ≠ 0) :
    ∃ C, M.IsCircuit C := by
  by_contra hno
  apply hne
  have hall : ∀ C : Set α, C ∉ {C : Set α | M.IsCircuit C} := fun C hC => hno ⟨C, hC⟩
  simp [circumference, hall]

/-- Every finite 3-connected matroid with `4 ≤ M.E.encard` and `circumference M ≠ 0` has
`3 ≤ circumference M`. -/
private lemma three_le_circumference_of_threeConnected {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ M.E.encard) (h3c : ThreeConnected M) (hne : circumference M ≠ 0) :
    3 ≤ circumference M := by
  rcases exists_circuit_of_circumference_ne_zero hne with ⟨C₀, hC₀⟩
  exact (three_le_circuit_of_threeConnected M h4 h3c hC₀).trans
    (le_iSup₂ (f := fun (C : Set α) (_ : C ∈ {C : Set α | M.IsCircuit C}) => C.encard) C₀ hC₀)

/-- Unconditional structural bounds under `2 * M.E.encard = circumference M * circumference M✶`:
dual 3-connectivity, `3 ≤ circumference M`, `3 ≤ circumference M✶`, `6 ≤ M.E.encard` (eliminating
`|E| ∈ {4, 5}`), and non-primality of `M.E.encard` (eliminating `|E| = 7, 11, 13, ...`). -/
private lemma equality_bounds_and_composite {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ M.E.encard) (h3c : ThreeConnected M)
    (heq : 2 * M.E.encard = circumference M * circumference M✶) :
    ThreeConnected M✶ ∧
    3 ≤ circumference M ∧
    3 ≤ circumference M✶ ∧
    6 ≤ M.E.encard ∧
    (∀ p : ℕ, Nat.Prime p → M.E.encard ≠ (p : ℕ∞)) ∧
    (M.E.encard ≤ 9 ∨ 10 ≤ M.E.encard) := by
  have h3cd : ThreeConnected M✶ := (threeConnected_dual_iff M).mpr h3c
  have h4d : 4 ≤ M✶.E.encard := by simpa [Matroid.dual_ground] using h4
  have hc_le : circumference M ≤ M.E.encard := circumference_le_encard M
  have hcd_le : circumference M✶ ≤ M.E.encard := by
    simpa [Matroid.dual_ground] using circumference_le_encard M✶
  have hfinE : M.E.encard ≠ ⊤ := M.ground_finite.encard_lt_top.ne
  have hfinC : circumference M ≠ ⊤ :=
    (hc_le.trans_lt M.ground_finite.encard_lt_top).ne
  have hfinCd : circumference M✶ ≠ ⊤ :=
    (hcd_le.trans_lt M.ground_finite.encard_lt_top).ne
  have hc_ne0 : circumference M ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heq
    lift M.E.encard to ℕ using hfinE with nE
    norm_cast at h4 heq
    omega
  have hcd_ne0 : circumference M✶ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    lift M.E.encard to ℕ using hfinE with nE
    norm_cast at h4 heq
    omega
  have hc_ge3 : 3 ≤ circumference M :=
    three_le_circumference_of_threeConnected M h4 h3c hc_ne0
  have hcd_ge3 : 3 ≤ circumference M✶ :=
    three_le_circumference_of_threeConnected M✶ h4d h3cd hcd_ne0
  lift M.E.encard to ℕ using hfinE with nE
  lift circumference M to ℕ using hfinC with c₁
  lift circumference M✶ to ℕ using hfinCd with c₂
  norm_cast at h4 hc_le hcd_le hc_ge3 hcd_ge3 heq
  have hnot_prime : ¬ Nat.Prime nE := by
    intro hp
    have hdvd : nE ∣ c₁ * c₂ := by
      rw [← heq]
      exact dvd_mul_left nE 2
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle : nE ≤ c₁ := Nat.le_of_dvd (by omega) h1
      have hc1_eq : c₁ = nE := by omega
      subst hc1_eq
      nlinarith
    · have hle : nE ≤ c₂ := Nat.le_of_dvd (by omega) h2
      have hc2_eq : c₂ = nE := by omega
      subst hc2_eq
      nlinarith
  have hne4 : nE ≠ 4 := by
    intro h4eq
    subst h4eq
    nlinarith
  have hne5 : nE ≠ 5 := by
    intro h5eq
    subst h5eq
    exact hnot_prime (by decide)
  have h6 : 6 ≤ nE := by omega
  refine ⟨h3cd, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hc_ge3
  · exact_mod_cast hcd_ge3
  · exact_mod_cast h6
  · intro p hp hpeq
    have hpn : nE = p := Nat.cast_injective hpeq
    subst hpn
    exact hnot_prime hp
  · by_cases h9 : nE ≤ 9
    · exact Or.inl (by exact_mod_cast h9)
    · have h10 : 10 ≤ nE := by omega
      exact Or.inr (by exact_mod_cast h10)

/-- Small composite matroids (`6 ≤ M.E.encard ≤ 9` with `M.E.encard ≠ 7`, i.e. `|E| ∈ {6, 8, 9}`):
reported verified up to `9` elements, where `AG(3, 2)` at `|E| = 8` attains equality `2 · 8 = 4 · 4`. -/
def H1 : Prop :=
  ∀ (α : Type) (M : Matroid α),
    M.Finite →
    6 ≤ M.E.encard →
    M.E.encard ≤ 9 →
    M.E.encard ≠ 7 →
    ThreeConnected M →
    ThreeConnected M✶ →
    3 ≤ circumference M →
    3 ≤ circumference M✶ →
    2 * M.E.encard = circumference M * circumference M✶ →
    IsoAG32 M

/-- Large composite matroids (`10 ≤ M.E.encard` and `M.E.encard` non-prime, where `¬ IsoAG32 M` holds
unconditionally since `|E(AG(3, 2))| = 8`): strict non-equality in the circumference bound. -/
def H2 : Prop :=
  ∀ (α : Type) (M : Matroid α),
    M.Finite →
    10 ≤ M.E.encard →
    (∀ p : ℕ, Nat.Prime p → M.E.encard ≠ (p : ℕ∞)) →
    ThreeConnected M →
    ThreeConnected M✶ →
    3 ≤ circumference M →
    3 ≤ circumference M✶ →
    2 * M.E.encard ≠ circumference M * circumference M✶

theorem main : H1 → H2 → type_of% @OMA.S_opg_equality_in_a_matroidal_circumference_bound.main := by
  intro h1 h2 α M hfin h4 h3c heq
  rcases @equality_bounds_and_composite α M hfin h4 h3c heq with
    ⟨h3cd, hc_ge3, hcd_ge3, h6, hcomp, hsplit⟩
  rcases hsplit with hle9 | hge10
  · have hne7 : M.E.encard ≠ 7 := hcomp 7 (by decide)
    exact h1 α M hfin h6 hle9 hne7 h3c h3cd hc_ge3 hcd_ge3 heq
  · have hne8 : M.E.encard ≠ 8 := by
      intro h8
      rw [h8] at hge10
      norm_num at hge10
    have _ : ¬ IsoAG32 M := not_isoAG32_of_encard_ne_eight hne8
    exact False.elim (h2 α M hfin hge10 hcomp h3c h3cd hc_ge3 hcd_ge3 heq)

end OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1
