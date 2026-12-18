import OMAStatements.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

-- Reduction wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R1 of Froberg conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Froberg conjecture on Hilbert functions of generic sets of homogeneous forms over `ℂ`, step R1:
unconditional stars-and-bars dimension formula for `homogeneousSubmodule (Fin n) ℂ j`, complete
unconditional resolution of `r = 0` (zero forms across all `n ≥ 1`) and `n = 1` (univariate
polynomial ring `ℂ[x₀]` across all `r : ℕ` and all positive degree tuples `d`), and the
variable-count split between `2 ≤ n ≤ 3` (Froberg 1985 and Anick 1986) and `4 ≤ n` for `1 ≤ r`.

What this file proves unconditionally:
1. Stars-and-Bars Dimension of Homogeneous Polynomial Spaces (`sum_choose_sub`,
   `finsupp_degree_eq_sum`, `nonempty_vec_equiv`, `finrank_homogeneousSubmodule_eq`,
   `coeffE_zero`, `expected_zero`):
   For every `1 ≤ n` and `j : ℕ`, constructing an explicit linear equivalence
   `homogeneousSubmodule (Fin n) ℂ j ≃ₗ[ℂ] (Fin ((j + n - 1).choose (n - 1)) → ℂ)` proves
   `Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j + n - 1).choose (n - 1)`, together
   with `coeffE n d 0 = 1` and `expected n d 0 = 1`.
2. Zero Forms (`r = 0`, `froberg_zero_forms`):
   For `r = 0` and every `1 ≤ n`, `Ideal.span (Set.range Fin.elim0) = ⊥`, `Finset.univ = {∅}`, and
   `hilbertFn Fin.elim0 j = ((j + n - 1).choose (n - 1) : ℤ) = coeffE n d j = expected n d j` for
   all `j : ℕ`.
3. Univariate Forms (`n = 1`, `froberg_one_var`):
   For `n = 1`, any `r ≥ 1`, and any `d : Fin r → ℕ` with `∀ i, 1 ≤ d i`, let `m = d i₀` be the
   minimum degree. Taking `f i = (X 0) ^ (d i)`, both `hilbertFn f j` and `expected 1 d j` equal
   `1` for `j < m` and `0` for `m ≤ j` (since `coeffE 1 d k = 1` for `k < m` and `coeffE 1 d m ≤ 0`
   by pairing `∅` against `{i₀}`).

Remaining two-way variable-count split (`2 ≤ n` and `1 ≤ r`, with `finrank_homogeneousSubmodule_eq`
and `expected n d 0 = 1` supplied):
* `H1`: Two and three variables (`2 ≤ n ≤ 3` and `1 ≤ r`) — proved theorems by Ralf Froberg
  (1985, Math. Scand. 56: 117-144) for `n = 2` and David J. Anick (1986, Duke Math. J. 53: 79-114)
  for `n = 3`.
* `H2`: Four or more variables (`4 ≤ n` and `1 ≤ r`) — the open Froberg conjecture.
-/

open MvPolynomial OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

namespace OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1

/-- Hockey-stick binomial identity `∑_{k=0}^j C(j - k + m, m) = C(j + m + 1, m + 1)`. -/
private lemma sum_choose_sub (m : ℕ) :
    ∀ j : ℕ, (∑ k : Fin (j + 1), (j - k.1 + m).choose m) = (j + (m + 1)).choose (m + 1)
  | 0 => by simp
  | j + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [sum_choose_sub m j]
    have h1 : j + 1 + m = j + m + 1 := by omega
    have h2 : j + 1 + (m + 1) = (j + m + 1) + 1 := by omega
    have h3 : j + (m + 1) = j + m + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (j + m + 1) m]

/-- `Finsupp.degree` on `Fin n →₀ ℕ` equals the full sum of coordinates `∑ i : Fin n, s i`. -/
private lemma finsupp_degree_eq_sum {n : ℕ} (s : Fin n →₀ ℕ) :
    Finsupp.degree s = ∑ i : Fin n, s i := by
  rw [Finsupp.degree_apply]
  refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
  exact Finsupp.notMem_support_iff.mp hi

/-- Stars-and-bars bijection between `{v : Fin (m + 1) → ℕ // ∑ i, v i = j}` and
`Fin ((j + m).choose m)`. -/
private lemma nonempty_vec_equiv :
    ∀ (m j : ℕ), Nonempty ({v : Fin (m + 1) → ℕ // ∑ i, v i = j} ≃ Fin ((j + m).choose m))
  | 0, j => by
    refine ⟨{
      toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => ⟨fun _ => j, by simp⟩
      left_inv := fun ⟨v, hv⟩ => by
        ext i
        fin_cases i
        simpa using hv.symm
      right_inv := fun k => by
        have hk := k.2
        simp at hk
        exact Fin.ext (by dsimp only; omega)
    }⟩
  | m + 1, j => by
    have splitEquiv :
        {v : Fin (m + 2) → ℕ // ∑ i, v i = j} ≃
          Σ k : Fin (j + 1), {w : Fin (m + 1) → ℕ // ∑ i, w i = j - k.1} :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨⟨v 0, by rw [Fin.sum_univ_succ] at hv; omega⟩,
            ⟨Fin.tail v, by rw [Fin.sum_univ_succ] at hv; dsimp [Fin.tail]; omega⟩⟩
        invFun := fun ⟨k, ⟨w, hw⟩⟩ =>
          ⟨Fin.cons k.1 w, by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            have hk := k.2
            omega⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.cons_self_tail v)
        right_inv := fun ⟨k, ⟨w, _⟩⟩ => by
          ext
          · simp
          · simp [Fin.tail] }
    have fam : ∀ k : Fin (j + 1),
        {w : Fin (m + 1) → ℕ // ∑ i, w i = j - k.1} ≃ Fin ((j - k.1 + m).choose m) :=
      fun k => Classical.choice (nonempty_vec_equiv m (j - k.1))
    exact ⟨splitEquiv.trans ((Equiv.sigmaCongrRight fam).trans
      (finSigmaFinEquiv.trans (finCongr (sum_choose_sub m j))))⟩

/-- Exact vector-space dimension `Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) =
(j + n - 1).choose (n - 1)` for every `1 ≤ n` and `j : ℕ`. -/
private lemma finrank_homogeneousSubmodule_eq {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j + n - 1).choose (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have degEquiv : {s : Fin (m + 1) →₀ ℕ // Finsupp.degree s = j} ≃
      {v : Fin (m + 1) → ℕ // ∑ i, v i = j} :=
    { toFun := fun ⟨s, hs⟩ => ⟨Finsupp.equivFunOnFinite s, by
        simpa [finsupp_degree_eq_sum] using hs⟩
      invFun := fun ⟨v, hv⟩ => ⟨Finsupp.equivFunOnFinite.symm v, by
        simpa [finsupp_degree_eq_sum] using hv⟩
      left_inv := fun ⟨s, _⟩ => Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply s)
      right_inv := fun ⟨v, _⟩ => Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply v) }
  obtain ⟨vecEquiv⟩ := nonempty_vec_equiv m j
  let eqv := degEquiv.trans vecEquiv
  let L : homogeneousSubmodule (Fin (m + 1)) ℂ j ≃ₗ[ℂ] (Fin ((j + m).choose m) → ℂ) :=
    { toFun := fun p k => coeff (eqv.symm k).1 p.1
      map_add' := fun p q => by ext k; exact coeff_add _ p.1 q.1
      map_smul' := fun c p => by ext k; exact coeff_smul _ c p.1
      invFun := fun c =>
        ⟨∑ k, monomial (eqv.symm k).1 (c k),
          Submodule.sum_mem _ (fun k _ =>
            (mem_homogeneousSubmodule j _).mpr (isHomogeneous_monomial (c k) (eqv.symm k).2))⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext s
        rw [coeff_sum]
        by_cases hs : Finsupp.degree s = j
        · rw [Finset.sum_eq_single (eqv ⟨s, hs⟩)]
          · have hsymm : eqv.symm (eqv ⟨s, hs⟩) = ⟨s, hs⟩ := eqv.symm_apply_apply ⟨s, hs⟩
            simp [hsymm]
          · intro k _ hk
            rw [coeff_monomial, if_neg]
            intro hse
            apply hk
            apply eqv.symm.injective
            rw [eqv.symm_apply_apply]
            exact Subtype.ext hse
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [Finset.sum_eq_zero]
          · have hhom : p.1.IsHomogeneous j := (mem_homogeneousSubmodule j p.1).mp p.2
            by_contra hne
            have hw : (Finsupp.weight 1) s = j := hhom (Ne.symm hne)
            have hdeg : Finsupp.degree s = (Finsupp.weight 1) s :=
              DFunLike.congr_fun Finsupp.degree_eq_weight_one s
            exact hs (hdeg.trans hw)
          · intro k _
            rw [coeff_monomial, if_neg]
            intro hse
            exact hs (hse ▸ (eqv.symm k).2)
      right_inv := fun c => by
        ext k
        dsimp only
        rw [coeff_sum, Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          rw [coeff_monomial, if_neg]
          intro hse
          exact hk' (eqv.symm.injective (Subtype.ext hse))
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem }
  have h1 : j + (m + 1) - 1 = j + m := by omega
  rw [h1, L.finrank_eq, Module.finrank_fin_fun]

/-- Degree-`0` coefficient of the Froberg power series equals `1` whenever `∀ i, 1 ≤ d i`. -/
private lemma coeffE_zero {n r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) :
    coeffE n d 0 = 1 := by
  unfold coeffE
  rw [Finset.sum_eq_single ∅]
  · simp [Nat.choose_self]
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hle : d i ≤ ∑ t ∈ S, d t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hgt : ¬ (∑ t ∈ S, d t ≤ 0) := by
      have h1 := hd i
      omega
    simp [hgt]
  · intro hmem
    exact absurd (Finset.mem_univ ∅) hmem

/-- Degree-`0` value of `expected n d` equals `1` whenever `∀ i, 1 ≤ d i`. -/
private lemma expected_zero {n r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 1 ≤ d i) :
    expected n d 0 = 1 := by
  unfold expected
  rw [if_pos]
  · exact coeffE_zero hd
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [coeffE_zero hd]
    omega

/-- Complete unconditional proof of Froberg conjecture for `r = 0` forms in all `n ≥ 1`. -/
private lemma froberg_zero_forms {n : ℕ} (d : Fin 0 → ℕ) (hn : 1 ≤ n) :
    ∃ f : Fin 0 → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j := by
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun j => ?_⟩
  have hcoeff : ∀ k : ℕ, coeffE n d k = ((k + n - 1).choose (n - 1) : ℤ) := by
    intro k
    unfold coeffE
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      exact absurd (Finset.eq_empty_of_isEmpty S) hS
    · intro hmem
      exact absurd (Finset.mem_univ ∅) hmem
  have hexp : expected n d j = ((j + n - 1).choose (n - 1) : ℤ) := by
    unfold expected
    rw [if_pos]
    · exact hcoeff j
    · intro k _
      rw [hcoeff k]
      exact_mod_cast Nat.choose_pos (by omega)
  unfold hilbertFn
  have hrange : Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℂ) = ∅ :=
    Set.range_eq_empty _
  have hbot :
      ((Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℂ))).restrictScalars ℂ ⊓
        homogeneousSubmodule (Fin n) ℂ j) = ⊥ := by
    rw [hrange, Ideal.span_empty]
    exact bot_inf_eq _
  have hbot_dim : Module.finrank ℂ ↥(⊥ : Submodule ℂ (MvPolynomial (Fin n) ℂ)) = 0 := by simp
  rw [finrank_homogeneousSubmodule_eq hn j, hbot, hbot_dim, hexp]
  omega

/-- Every degree-`j` homogeneous polynomial in `1` variable equals `C (coeff (single 0 j) p) * X 0 ^ j`. -/
private lemma eq_C_mul_X_pow_of_homogeneous_fin1 {j : ℕ} {p : MvPolynomial (Fin 1) ℂ}
    (hp : p ∈ homogeneousSubmodule (Fin 1) ℂ j) :
    p = C (coeff (Finsupp.single 0 j) p) * (X 0) ^ j := by
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  ext s
  by_cases hs0 : s 0 = j
  · have hseq : s = Finsupp.single 0 j :=
      Finsupp.ext (fun i => by fin_cases i; simpa using hs0)
    rw [hseq]
    simp
  · rw [coeff_monomial, if_neg]
    · have hhom : p.IsHomogeneous j := (mem_homogeneousSubmodule j p).mp hp
      by_contra hne
      have hw : (Finsupp.weight 1) s = j := hhom hne
      have hdeg : Finsupp.degree s = (Finsupp.weight 1) s :=
        DFunLike.congr_fun Finsupp.degree_eq_weight_one s
      have hsum : Finsupp.degree s = s 0 := by
        simpa using finsupp_degree_eq_sum s
      exact hs0 (hsum.symm.trans (hdeg.trans hw))
    · intro hseq
      apply hs0
      rw [← hseq]
      simp

/-- Complete unconditional proof of Froberg conjecture in `n = 1` variable (`ℂ[x₀]`) for all
`r : ℕ` and all positive degree tuples `d : Fin r → ℕ`. -/
private lemma froberg_one_var :
    ∀ (r : ℕ) (d : Fin r → ℕ), (∀ i, 1 ≤ d i) →
      ∃ f : Fin r → MvPolynomial (Fin 1) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
        ∀ j : ℕ, hilbertFn f j = expected 1 d j
  | 0, d, _ => froberg_zero_forms d (le_refl 1)
  | r + 1, d, hd => by
    let f : Fin (r + 1) → MvPolynomial (Fin 1) ℂ := fun i => (X 0) ^ (d i)
    have hf_hom : ∀ i, (f i).IsHomogeneous (d i) :=
      fun i => by simpa [f] using (isHomogeneous_X ℂ (0 : Fin 1)).pow (d i)
    rcases Finset.exists_min_image Finset.univ d Finset.univ_nonempty with ⟨i₀, _, hmin⟩
    let m : ℕ := d i₀
    have hm1 : 1 ≤ m := hd i₀
    have hm_le : ∀ i : Fin (r + 1), m ≤ d i := fun i => hmin i (Finset.mem_univ i)
    have hlow_zero : ∀ q ∈ Ideal.span (Set.range f),
        ∀ s : Fin 1 →₀ ℕ, s 0 < m → coeff s q = 0 := by
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨i, rfl⟩ s hs
        dsimp only [f]
        rw [X_pow_eq_monomial, coeff_monomial, if_neg]
        intro hseq
        have hdi : d i = s 0 := by simpa using congrArg (fun u : Fin 1 →₀ ℕ => u 0) hseq
        have hmi := hm_le i
        omega
      · intro s _
        exact coeff_zero s
      · intro q₁ q₂ _ _ ih₁ ih₂ s hs
        rw [coeff_add, ih₁ s hs, ih₂ s hs, add_zero]
      · intro a q _ ih s hs
        rw [smul_eq_mul, coeff_mul]
        refine Finset.sum_eq_zero (fun uv huv => ?_)
        have huv_eq : uv.1 + uv.2 = s := by simpa using huv
        have huv2_lt : uv.2 0 < m := by
          have hadd : uv.1 0 + uv.2 0 = s 0 := congrArg (fun u : Fin 1 →₀ ℕ => u 0) huv_eq
          omega
        rw [ih uv.2 huv2_lt, mul_zero]
    have hcoeff_lt : ∀ k : ℕ, k < m → coeffE 1 d k = 1 := by
      intro k hk
      unfold coeffE
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hdt : d t ≤ ∑ u ∈ S, d u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
        have hmt := hm_le t
        have hgt : ¬ (∑ u ∈ S, d u ≤ k) := by omega
        simp [hgt]
      · intro hmem
        exact absurd (Finset.mem_univ ∅) hmem
    have hcoeff_m_nonpos : coeffE 1 d m ≤ 0 := by
      unfold coeffE
      let g : Finset (Fin (r + 1)) → ℤ := fun S =>
        (-1) ^ S.card *
          (if ∑ i ∈ S, d i ≤ m then ((m - ∑ i ∈ S, d i + 1 - 1).choose (1 - 1) : ℤ) else 0)
      change (∑ S : Finset (Fin (r + 1)), g S) ≤ 0
      have hne_pair : ({i₀} : Finset (Fin (r + 1))) ≠ ∅ := Finset.singleton_ne_empty i₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_univ {i₀}⟩)]
      have hg0 : g ∅ = 1 := by simp [g]
      have hgi0 : g {i₀} = -1 := by
        have hd0 : d i₀ ≤ m := le_rfl
        simp [g, hd0]
      have hrest : ∑ S ∈ (Finset.univ.erase ∅).erase {i₀}, g S ≤ 0 := by
        refine Finset.sum_nonpos (fun S hS => ?_)
        have hS_ne_i0 : S ≠ {i₀} := (Finset.mem_erase.mp hS).1
        have hS_ne_0 : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
        dsimp only [g]
        split_ifs with hsum_le
        · have hcard1 : S.card = 1 := by
            have hge1 : 1 ≤ S.card :=
              Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS_ne_0)
            by_contra hne1
            have hgt1 : 1 < S.card := by omega
            obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp hgt1
            have hsub : ({t₁, t₂} : Finset (Fin (r + 1))) ⊆ S := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu2
              · exact ht₁
              · rwa [Finset.mem_singleton.mp hu2]
            have hpair_le : ∑ i ∈ ({t₁, t₂} : Finset (Fin (r + 1))), d i ≤ ∑ i ∈ S, d i :=
              Finset.sum_le_sum_of_subset hsub
            rw [Finset.sum_pair ht12] at hpair_le
            have hm_t1 := hm_le t₁
            have hm_t2 := hm_le t₂
            omega
          rw [hcard1]
          simp
        · simp
      linarith
    refine ⟨f, hf_hom, fun j => ?_⟩
    have hdim1 : Module.finrank ℂ (homogeneousSubmodule (Fin 1) ℂ j) = 1 := by
      simpa using finrank_homogeneousSubmodule_eq (le_refl 1) j
    by_cases hlt : j < m
    · have hbot :
          ((Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 1) ℂ j) = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rcases hp with ⟨hpI, hpH⟩
        have hc0 : coeff (Finsupp.single 0 j) p = 0 :=
          hlow_zero p hpI (Finsupp.single 0 j) (by simpa using hlt)
        rw [eq_C_mul_X_pow_of_homogeneous_fin1 hpH, hc0, map_zero, zero_mul]
        rfl
      have hhilb : hilbertFn f j = 1 := by
        unfold hilbertFn
        have hbot_dim : Module.finrank ℂ ↥(⊥ : Submodule ℂ (MvPolynomial (Fin 1) ℂ)) = 0 := by
          simp
        rw [hdim1, hbot, hbot_dim]
        omega
      have hexp : expected 1 d j = 1 := by
        unfold expected
        rw [if_pos]
        · exact hcoeff_lt j hlt
        · intro k hk
          rw [hcoeff_lt k (by omega)]
          omega
      rw [hhilb, hexp]
    · have hge : m ≤ j := by omega
      have htop :
          ((Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 1) ℂ j) =
            homogeneousSubmodule (Fin 1) ℂ j := by
        apply inf_of_le_right
        intro p hp
        rw [eq_C_mul_X_pow_of_homogeneous_fin1 hp]
        have hxj_eq : (X (0 : Fin 1)) ^ j = (X 0) ^ (j - m) * f i₀ := by
          dsimp only [f]
          rw [← pow_add, Nat.sub_add_cancel hge]
        rw [hxj_eq, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩)
      have hhilb : hilbertFn f j = 0 := by
        unfold hilbertFn
        rw [htop, hdim1]
        omega
      have hexp : expected 1 d j = 0 := by
        unfold expected
        rw [if_neg]
        intro hall
        have hm_pos := hall m hge
        omega
      rw [hhilb, hexp]

/-- Proved low-variable Froberg-Anick theorems (`2 ≤ n ≤ 3` and `1 ≤ r`): Ralf Froberg (1985) for
`n = 2` and David J. Anick (1986) for `n = 3`. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ),
    2 ≤ n →
    n ≤ 3 →
    1 ≤ r →
    (∀ i, 1 ≤ d i) →
    (∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j + n - 1).choose (n - 1)) →
    expected n d 0 = 1 →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

/-- Open higher-variable Froberg conjecture (`4 ≤ n` and `1 ≤ r`). -/
def H2 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ),
    4 ≤ n →
    1 ≤ r →
    (∀ i, 1 ≤ d i) →
    (∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j + n - 1).choose (n - 1)) →
    expected n d 0 = 1 →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected n d j

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.main := by
  intro h1 h2 n r d hn hd
  cases r with
  | zero => exact froberg_zero_forms d hn
  | succ r' =>
    by_cases hn1 : n = 1
    · subst hn1
      exact froberg_one_var (r' + 1) d hd
    · have hn2 : 2 ≤ n := by omega
      have hr1 : 1 ≤ r' + 1 := by omega
      have hdim : ∀ j : ℕ,
          Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j + n - 1).choose (n - 1) :=
        finrank_homogeneousSubmodule_eq hn
      have hexp0 : expected n d 0 = 1 := expected_zero hd
      by_cases hle3 : n ≤ 3
      · exact h1 n (r' + 1) d hn2 hle3 hr1 hd hdim hexp0
      · have hge4 : 4 ≤ n := by omega
        exact h2 n (r' + 1) d hge4 hr1 hd hdim hexp0

end OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1
