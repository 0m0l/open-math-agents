import OMAStatements.S_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement

/-!
Average diameter of a bounded cell of a simple arrangement — R1 Reduction

Source: https://www.openproblemgarden.org/op/average_diameter_of_a_bounded_cell_of_a_simple_arrangement
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction establishes unconditional geometric and combinatorial theorems discharging all
degenerate, underdetermined, and one-dimensional hyperplane arrangements, then splits the
Deza-Terlaky-Zinchenko conjecture along the proved Deza-Xie regime and the open general regime:
1. Complete unconditional proof for `d = 0` (`arrangement_dim_zero`): `E 0` is a subsingleton,
   forcing `A.cellDiam σ = 0` for every sign vector `σ`.
2. Complete unconditional vacuity of bounded cells for all `1 ≤ d` and `n ≤ d`:
   - `not_isBoundedCell_of_lt` (`n < d`): rank-nullity (`LinearMap.ker_ne_bot_of_finrank_lt`)
     produces a nonzero vector orthogonal to all `n` normals, giving an unbounded line inside any
     nonempty region `A.region σ`.
   - `not_isBoundedCell_of_eq` (`n = d`, `1 ≤ d`): simplicity at `Finset.univ` produces the unique
     common intersection point `p₀` of all `d` hyperplanes, and the open ray `{p₀ + t • (x₀ - p₀)}`
     (`0 < t`) stays inside `A.region σ` and is unbounded.
   - `filter_isBoundedCell_eq_empty_of_le` and `arrangement_le_dim`: zero bounded cells exist
     whenever `1 ≤ d` and `n ≤ d`, proving the conjecture unconditionally for all `n ≤ d`.
3. Complete unconditional proof for `d = 1` across all `n : ℕ` (`arrangement_dim_one`): in a
   simple `1`-dimensional arrangement, distinct cell vertices lie on disjoint hyperplane singletons,
   so `A.cellGraph σ = ⊤` (`cellGraph_dim_one_eq_top`) and `A.cellDiam σ ≤ 1`.
4. Two-way Deza-Xie split for `2 ≤ d` and `d + 1 ≤ n`:
   - `H1`: Proved planar and small-excess cases (`2 ≤ d ∧ d + 1 ≤ n ∧ (d = 2 ∨ n ≤ d + 2)`,
     Deza-Xie 2008/2012).
   - `H2`: Open higher-dimensional general simple arrangements (`3 ≤ d ∧ d + 3 ≤ n`).
-/

namespace OMA.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1

open OMA.S_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement
open scoped Classical

private lemma diam_top_le_one {α : Type} : (⊤ : SimpleGraph α).diam ≤ 1 := by
  by_cases hsub : Subsingleton α
  · rw [SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)]
    exact zero_le_one
  · have hnt : Nontrivial α := not_subsingleton_iff_nontrivial.mp hsub
    rw [@SimpleGraph.diam_top α hnt]

private lemma arrangement_dim_zero (n : ℕ) (A : Arrangement 0 n) :
    (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ≤
      0 * (Finset.univ.filter A.IsBoundedCell).card := by
  have hzero : ∀ σ : Fin n → Bool, A.cellDiam σ = 0 := by
    intro σ
    exact SimpleGraph.diam_eq_zero.mpr (Or.inr inferInstance)
  rw [Finset.sum_eq_zero (fun σ _ => hzero σ), zero_mul]

private lemma unbounded_ray_contradiction {d : ℕ} {S : Set (E d)}
    (hB : Bornology.IsBounded S) (p v : E d) (hv : v ≠ 0)
    (hray : ∀ t : ℝ, 0 < t → p + t • v ∈ S) : False := by
  rcases hB.exists_norm_le with ⟨R, hR⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + ‖p‖ + 1) / ‖v‖
  have ht_pos : 0 < t := by
    apply div_pos _ hv_pos
    have h1 : 0 ≤ max R 0 := le_max_right R 0
    have h2 : 0 ≤ ‖p‖ := norm_nonneg p
    linarith
  have hmem : p + t • v ∈ S := hray t ht_pos
  have hle_R : ‖p + t • v‖ ≤ R := hR (p + t • v) hmem
  have htv_norm : ‖t • v‖ = max R 0 + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ _ hv_pos.ne'
  have htri : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ :=
    calc ‖t • v‖ = ‖(p + t • v) - p‖ := congr_arg norm (by abel)
      _ ≤ ‖p + t • v‖ + ‖p‖ := norm_sub_le (p + t • v) p
  have hR_max : R ≤ max R 0 := le_max_left R 0
  linarith

private lemma not_isBoundedCell_of_lt {d n : ℕ} (hnd : n < d)
    (A : Arrangement d n) (σ : Fin n → Bool) :
    ¬ A.IsBoundedCell σ := by
  rintro ⟨⟨x₀, hx₀⟩, hB⟩
  let L : E d →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => inner ℝ (A.a i) x
      map_add' := fun x y => by
        ext i
        exact inner_add_right (A.a i) x y
      map_smul' := fun c x => by
        ext i
        simp [inner_smul_right] }
  have hfin_lt : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (E d) := by
    rw [Module.finrank_fin_fun ℝ, finrank_euclideanSpace_fin]
    exact hnd
  have hker_ne : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨v, hv_ker, hv_ne⟩
  have hv_orth : ∀ i : Fin n, inner ℝ (A.a i) v = 0 := by
    intro i
    exact congr_fun (LinearMap.mem_ker.mp hv_ker) i
  refine unbounded_ray_contradiction hB x₀ v hv_ne (fun t _ i => ?_)
  have hinner : inner ℝ (A.a i) (x₀ + t • v) = inner ℝ (A.a i) x₀ := by
    rw [inner_add_right, inner_smul_right, hv_orth i, mul_zero, add_zero]
  rw [hinner]
  exact hx₀ i

private lemma not_isBoundedCell_of_eq {d n : ℕ} (hd : 1 ≤ d) (hnd : n = d)
    {A : Arrangement d n} (hS : A.Simple) (σ : Fin n → Bool) :
    ¬ A.IsBoundedCell σ := by
  rintro ⟨⟨x₀, hx₀⟩, hB⟩
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = d := by
    rw [Finset.card_univ, Fintype.card_fin, hnd]
  rcases hS.1 Finset.univ hcard_univ with ⟨p₀, hp₀, _⟩
  have hp₀_eq : ∀ i : Fin n, inner ℝ (A.a i) p₀ = A.b i := by
    intro i
    have hmem : i ∈ A.through p₀ := hp₀ (Finset.mem_univ i)
    exact (Finset.mem_filter.mp hmem).2
  let i₀ : Fin n := ⟨0, by omega⟩
  have hv_ne : x₀ - p₀ ≠ 0 := by
    intro hsub
    have hx_eq : x₀ = p₀ := sub_eq_zero.mp hsub
    have hi₀ := hx₀ i₀
    rw [hx_eq, hp₀_eq i₀] at hi₀
    simp at hi₀
  refine unbounded_ray_contradiction hB p₀ (x₀ - p₀) hv_ne (fun t ht i => ?_)
  have hinner : inner ℝ (A.a i) (p₀ + t • (x₀ - p₀)) =
      A.b i + t * (inner ℝ (A.a i) x₀ - A.b i) := by
    rw [inner_add_right, inner_smul_right, inner_sub_right, hp₀_eq i]
  rw [hinner]
  have hxi : if σ i then A.b i < inner ℝ (A.a i) x₀ else inner ℝ (A.a i) x₀ < A.b i := hx₀ i
  cases hσ : σ i
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    have hneg : t * (inner ℝ (A.a i) x₀ - A.b i) < 0 :=
      mul_neg_of_pos_of_neg ht (sub_neg.mpr hxi)
    linarith
  · simp only [hσ, ↓reduceIte] at hxi ⊢
    have hpos : 0 < t * (inner ℝ (A.a i) x₀ - A.b i) :=
      mul_pos ht (sub_pos.mpr hxi)
    linarith

private lemma filter_isBoundedCell_eq_empty_of_le {d n : ℕ} (hd : 1 ≤ d) (hnd : n ≤ d)
    {A : Arrangement d n} (hS : A.Simple) :
    Finset.univ.filter A.IsBoundedCell = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro σ _
  rcases lt_or_eq_of_le hnd with hlt | heq
  · exact not_isBoundedCell_of_lt hlt A σ
  · exact not_isBoundedCell_of_eq hd heq hS σ

private lemma arrangement_le_dim {d n : ℕ} (hd : 1 ≤ d) (hnd : n ≤ d)
    {A : Arrangement d n} (hS : A.Simple) :
    (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ≤
      d * (Finset.univ.filter A.IsBoundedCell).card := by
  rw [filter_isBoundedCell_eq_empty_of_le hd hnd hS]
  simp

private lemma cellGraph_dim_one_eq_top {n : ℕ} {A : Arrangement 1 n}
    (hS : A.Simple) (σ : Fin n → Bool) :
    A.cellGraph σ = ⊤ := by
  ext u w
  simp only [SimpleGraph.top_adj]
  unfold Arrangement.cellGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.1, fun huw => ⟨huw, Or.inl ?_⟩⟩
  have hdisj : A.through u.1 ∩ A.through w.1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiu, hiw⟩
    rcases hS.1 {i} (Finset.card_singleton i) with ⟨p, _, hp_uniq⟩
    have hu_p : u.1 = p := hp_uniq u.1 (Finset.singleton_subset_iff.mpr hiu)
    have hw_p : w.1 = p := hp_uniq w.1 (Finset.singleton_subset_iff.mpr hiw)
    exact huw (Subtype.ext (hu_p.trans hw_p.symm))
  rw [hdisj, Finset.card_empty]

private lemma arrangement_dim_one (n : ℕ) {A : Arrangement 1 n} (hS : A.Simple) :
    (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ≤
      1 * (Finset.univ.filter A.IsBoundedCell).card := by
  have hle1 : ∀ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ ≤ 1 := by
    intro σ _
    unfold Arrangement.cellDiam
    rw [cellGraph_dim_one_eq_top hS σ]
    exact diam_top_le_one
  calc (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ)
      ≤ (Finset.univ.filter A.IsBoundedCell).card • 1 :=
        Finset.sum_le_card_nsmul _ _ 1 hle1
    _ = 1 * (Finset.univ.filter A.IsBoundedCell).card := by
        rw [smul_eq_mul, mul_one, one_mul]

/-- Proved planar and small-excess cases of the Deza-Terlaky-Zinchenko average diameter bound
(`d = 2` or `n ≤ d + 2`, Deza-Xie 2008/2012). -/
def H1 : Prop :=
  ∀ (d n : ℕ), 2 ≤ d → d + 1 ≤ n → (d = 2 ∨ n ≤ d + 2) →
    ∀ A : Arrangement d n, A.Simple →
      (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ≤
        d * (Finset.univ.filter A.IsBoundedCell).card

/-- Open higher-dimensional general simple arrangements (`3 ≤ d` and `d + 3 ≤ n`) of the
Deza-Terlaky-Zinchenko average diameter conjecture. -/
def H2 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → d + 3 ≤ n →
    ∀ A : Arrangement d n, A.Simple →
      (∑ σ ∈ Finset.univ.filter A.IsBoundedCell, A.cellDiam σ) ≤
        d * (Finset.univ.filter A.IsBoundedCell).card

theorem main :
    H1 → H2 →
      type_of% @OMA.S_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement.main := by
  intro h1 h2 d n A hS
  by_cases hd2 : 2 ≤ d
  · by_cases hn : d + 1 ≤ n
    · by_cases hlow : d = 2 ∨ n ≤ d + 2
      · exact h1 d n hd2 hn hlow A hS
      · have hd3 : 3 ≤ d := by omega
        have hn3 : d + 3 ≤ n := by omega
        exact h2 d n hd3 hn3 A hS
    · have hnd : n ≤ d := by omega
      have hd1 : 1 ≤ d := by omega
      exact arrangement_le_dim hd1 hnd hS
  · have hd_le : d ≤ 1 := by omega
    interval_cases d
    · exact arrangement_dim_zero n A
    · exact arrangement_dim_one n hS

end OMA.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1
