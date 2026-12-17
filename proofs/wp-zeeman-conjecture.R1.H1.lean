import OMAReductions.R_wp_zeeman_conjecture_R1

/-!
# Zeeman's 1964 Collapsibility Theorem for `K × I` (`wp-zeeman-conjecture.R1.H1`)

Proves that whenever a finite simplicial complex `K : Complex n` collapses to a single vertex
`{{v₀}}`, the prism `prism K = realization K × [0, 1]` admits a piecewise-affine triangulation
`L : Complex (2 * n)` collapsing to a single vertex.

The construction uses the standard staircase prism triangulation on `Fin (2 * n)`:
1. **Staircase complex (`prismComplex K`)**: vertices `bot i = i` (`t = 0`) and
   `top i = n + i` (`t = 1`). A nonempty `σ : Finset (Fin (2 * n))` is a face iff its
   projection `proj σ : Finset (Fin n)` lies in `K.faces` and every bottom vertex in `σ` is `≤`
   every top vertex in `σ` (`bot i ∈ σ → top j ∈ σ → i ≤ j`).
2. **Explicit piecewise-affine homeomorphism (`prismHomeo`)**:
   - Forward map `Φ : Coordinates (2 * n) → Coordinates n × ℝ` is the global linear map
     `w ↦ (fun i => w (bot i) + w (top i), ∑ i, w (top i))`.
   - Inverse map `Ψ : Coordinates n × ℝ → Coordinates (2 * n)` cuts the cumulative mass interval
     `[0, 1]` at `1 - t`: `w (bot i) = min (Q i) (1 - t) - min (P i) (1 - t)` and
     `w (top i) = x i - w (bot i)`, where `P i = ∑_{j < i} x j` and `Q i = ∑_{j ≤ i} x j`.
   - Both `Φ` and `Ψ` are continuous mutual inverses between `realization (prismComplex K)` and
     `prism K`. Moreover, on each simplex `σ ∈ (prismComplex K).faces`, at most one index `i₀`
     appears as both `bot i₀` and `top i₀`, giving an explicit affine inverse `invPiece σ`
     agreeing with `Ψ` on `convexHull ℝ (σ.image (Φ ∘ stdBasis))`.
3. **Collapsibility (`prism_collapsible`)**:
   - Each elementary collapse `K → L` removing `(s, t)` with `t = insert a s` induces a finite
     sequence of elementary collapses `prismComplex K →* prismComplex L` in three stages:
     (a) collapse all `(s.card + 1)`-vertex prism faces over `s` with their unique `t`-cofaces,
     (b) collapse all `s.card`-vertex faces over `s` other than the split face
         `σ* = {bot i | i ∈ s, i < a} ∪ {top j | j ∈ s, a < j}` with their unique `t`-cofaces,
     (c) collapse `(insert (top a) σ*, insert (bot a) (insert (top a) σ*))` and
         `(σ*, insert (bot a) σ*)`.
   - For a single-vertex complex `{{v₀}}`, `prismComplex` is the edge `{bot v₀, top v₀}`, which
     collapses to `{{bot v₀}}` in one step.
-/

namespace ZeemanPrism

open OMA.S_wp_zeeman_conjecture

/- ### Part 1: Staircase prism complex on `Fin (2 * n)` -/

private def bot {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.1, by omega⟩
private def top {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨n + i.1, by omega⟩

private def projVert {n : ℕ} (u : Fin (2 * n)) : Fin n :=
  if h : u.1 < n then ⟨u.1, h⟩ else ⟨u.1 - n, by omega⟩

private lemma projVert_bot {n : ℕ} (i : Fin n) : projVert (bot i) = i := by
  unfold projVert bot
  rw [dif_pos i.2]

private lemma projVert_top {n : ℕ} (i : Fin n) : projVert (top i) = i := by
  unfold projVert top
  dsimp only
  rw [dif_neg (by omega)]
  exact Fin.ext (by dsimp only; omega)

private lemma bot_inj {n : ℕ} : Function.Injective (@bot n) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [bot] at this; exact this)

private lemma top_inj {n : ℕ} : Function.Injective (@top n) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [top] at this; omega)

private lemma bot_ne_top {n : ℕ} (i j : Fin n) : bot i ≠ top j := fun h => by
  have := congrArg Fin.val h; dsimp [bot, top] at this; omega

private lemma eq_bot_or_top {n : ℕ} (u : Fin (2 * n)) :
    u = bot (projVert u) ∨ u = top (projVert u) := by
  by_cases h : u.1 < n
  · left; apply Fin.ext; simp [bot, projVert, h]
  · right; apply Fin.ext; simp [top, projVert, h]; omega

private def proj {n : ℕ} (σ : Finset (Fin (2 * n))) : Finset (Fin n) :=
  σ.image projVert

private lemma proj_insert {n : ℕ} (u : Fin (2 * n)) (σ : Finset (Fin (2 * n))) :
    proj (insert u σ) = insert (projVert u) (proj σ) :=
  Finset.image_insert projVert u σ

private def IsStaircase {n : ℕ} (σ : Finset (Fin (2 * n))) : Prop :=
  ∀ i j : Fin n, bot i ∈ σ → top j ∈ σ → i ≤ j

private def prismComplex {n : ℕ} (K : Complex n) : Complex (2 * n) where
  faces := {σ : Finset (Fin (2 * n)) | proj σ ∈ K.faces ∧ IsStaircase σ}
  isRelLowerSet_faces := by
    intro σ ⟨hproj, hst⟩
    have hσne : σ.Nonempty := by
      have hne := (K.isRelLowerSet_faces hproj).1
      rcases hne with ⟨i, hi⟩
      rcases Finset.mem_image.mp hi with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
    refine ⟨hσne, fun τ hτσ hτne => ?_⟩
    refine ⟨(K.isRelLowerSet_faces hproj).2 (Finset.image_subset_image hτσ) (hτne.image projVert),
      fun i j hi hj => hst i j (hτσ hi) (hτσ hj)⟩

private lemma staircase_unique_double {n : ℕ} {σ : Finset (Fin (2 * n))}
    (hst : IsStaircase σ) {i j : Fin n}
    (hi1 : bot i ∈ σ) (hi2 : top i ∈ σ) (hj1 : bot j ∈ σ) (hj2 : top j ∈ σ) : i = j :=
  le_antisymm (hst i j hi1 hj2) (hst j i hj1 hi2)

private lemma staircase_card_le {n : ℕ} {σ : Finset (Fin (2 * n))} (hst : IsStaircase σ) :
    σ.card ≤ (proj σ).card + 1 := by
  classical
  let D : Finset (Fin n) := (proj σ).filter fun i => bot i ∈ σ ∧ top i ∈ σ
  have hDcard : D.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    exact staircase_unique_double hst
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
      (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
  have hfib : ∀ i ∈ proj σ, (σ.filter fun u => projVert u = i).card = if i ∈ D then 2 else 1 := by
    intro i hi
    have hsub : (σ.filter fun u => projVert u = i) ⊆ {bot i, top i} := by
      intro u hu
      have hpi : projVert u = i := (Finset.mem_filter.mp hu).2
      rcases eq_bot_or_top u with h | h <;> rw [hpi] at h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    by_cases hiD : i ∈ D
    · rw [if_pos hiD]
      have hboth := (Finset.mem_filter.mp hiD).2
      have heq : (σ.filter fun u => projVert u = i) = {bot i, top i} := by
        refine Finset.Subset.antisymm hsub fun u hu => ?_
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨hboth.1, projVert_bot i⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨hboth.2, projVert_top i⟩
      rw [heq, Finset.card_pair (bot_ne_top i i)]
    · rw [if_neg hiD]
      rcases Finset.mem_image.mp hi with ⟨u, huσ, rfl⟩
      have hnotboth : ¬ (bot (projVert u) ∈ σ ∧ top (projVert u) ∈ σ) :=
        fun h => hiD (Finset.mem_filter.mpr ⟨hi, h⟩)
      have heq : (σ.filter fun v => projVert v = projVert u) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hvσ, hvp⟩
          rcases eq_bot_or_top u with hu' | hu' <;> rcases eq_bot_or_top v with hv' | hv'
          · rw [hu', hv', hvp]
          · rw [hvp] at hv'; exact absurd ⟨hu' ▸ huσ, hv' ▸ hvσ⟩ hnotboth
          · rw [hvp] at hv'; exact absurd ⟨hv' ▸ hvσ, hu' ▸ huσ⟩ hnotboth
          · rw [hu', hv', hvp]
        · rintro rfl; exact ⟨huσ, rfl⟩
      rw [heq, Finset.card_singleton]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := projVert) (s := σ) (t := proj σ)
    (fun u hu => Finset.mem_image_of_mem projVert hu)
  have hfib_sum : (∑ i ∈ proj σ, (σ.filter fun u => projVert u = i).card) =
      ∑ i ∈ proj σ, (if i ∈ D then 2 else 1) := Finset.sum_congr rfl hfib
  rw [hsum, hfib_sum]
  have hsplit : ∑ i ∈ proj σ, (if i ∈ D then 2 else 1) = (proj σ).card + D.card := by
    have h1 : ∀ i ∈ proj σ, (if i ∈ D then 2 else 1) = 1 + if i ∈ D then 1 else 0 := fun i _ => by
      split_ifs <;> omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id]
    congr 2
    ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hi; exact (Finset.mem_filter.mp hi).1
  omega

private lemma staircase_exists_double_of_card_succ {n : ℕ} {σ : Finset (Fin (2 * n))}
    (hst : IsStaircase σ) (hcard : σ.card = (proj σ).card + 1) :
    ∃ i ∈ proj σ, bot i ∈ σ ∧ top i ∈ σ := by
  classical
  by_contra hno
  have hinj : Set.InjOn projVert (σ : Set (Fin (2 * n))) := by
    intro u hu v hv huv
    rcases eq_bot_or_top u with hu' | hu' <;> rcases eq_bot_or_top v with hv' | hv'
    · rw [hu', hv', huv]
    · rw [huv] at hu'
      exact absurd ⟨projVert v, Finset.mem_image_of_mem projVert hv, hu' ▸ hu, hv' ▸ hv⟩ hno
    · rw [huv] at hu'
      exact absurd ⟨projVert v, Finset.mem_image_of_mem projVert hv, hv' ▸ hv, hu' ▸ hu⟩ hno
    · rw [hu', hv', huv]
  have hceq : (proj σ).card = σ.card := Finset.card_image_of_injOn hinj
  omega

/- ### Part 2: Forward map `Φ`, explicit inverse `Ψ`, and piecewise-affine homeomorphism -/

private def phiLin (n : ℕ) : Coordinates (2 * n) →ₗ[ℝ] (Coordinates n × ℝ) where
  toFun w := (fun i => w (bot i) + w (top i), ∑ i : Fin n, w (top i))
  map_add' w₁ w₂ := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Prod.fst_add, Pi.add_apply]; ring
    · simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c w := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

private lemma sum_fin_two_mul {n : ℕ} (w : Coordinates (2 * n)) :
    (∑ u : Fin (2 * n), w u) = (∑ i : Fin n, w (bot i)) + ∑ i : Fin n, w (top i) := by
  have h := Fin.sum_univ_add (a := n) (b := n) (fun u : Fin (n + n) => w ⟨u.1, by omega⟩)
  have h1 : (∑ u : Fin (2 * n), w u) = ∑ u : Fin (n + n), w ⟨u.1, by omega⟩ := by
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun u => ?_
    congr 1
  rw [h1, h]
  rfl

private lemma phiLin_mem_prism {n : ℕ} {K : Complex n} {w : Coordinates (2 * n)}
    (hw : w ∈ realization (prismComplex K)) :
    phiLin n w ∈ prism K := by
  rcases hw with ⟨⟨hw0, hw1⟩, σ, ⟨hσK, _⟩, hsupp⟩
  refine ⟨⟨⟨fun i => add_nonneg (hw0 (bot i)) (hw0 (top i)), ?_⟩, proj σ, hσK, ?_⟩, ?_, ?_⟩
  · dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_add_distrib, ← sum_fin_two_mul, hw1]
  · intro i hi
    dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hb : bot i ∉ σ := fun h => hi (Finset.mem_image.mpr ⟨bot i, h, projVert_bot i⟩)
    have ht : top i ∉ σ := fun h => hi (Finset.mem_image.mpr ⟨top i, h, projVert_top i⟩)
    rw [hsupp (bot i) hb, hsupp (top i) ht, add_zero]
  · dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_nonneg fun i _ => hw0 (top i)
  · dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum := sum_fin_two_mul w
    have hbot : 0 ≤ ∑ i : Fin n, w (bot i) := Finset.sum_nonneg fun i _ => hw0 (bot i)
    linarith

private def prefLt {n : ℕ} (x : Coordinates n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), x j

private def prefLe {n : ℕ} (x : Coordinates n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), x j

private lemma prefLe_eq_prefLt_add {n : ℕ} (x : Coordinates n) (i : Fin n) :
    prefLe x i = prefLt x i + x i := by
  unfold prefLe prefLt
  have hpart : (Finset.univ.filter fun j : Fin n => j ≤ i) =
      insert i (Finset.univ.filter fun j : Fin n => j < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot : i ∉ Finset.univ.filter (fun j : Fin n => j < i) := by simp
  rw [hpart, Finset.sum_insert hnot, add_comm]

private lemma prefLe_le_prefLt_of_lt {n : ℕ} {x : Coordinates n} (hx : ∀ i, 0 ≤ x i)
    {j i : Fin n} (hji : j < i) : prefLe x j ≤ prefLt x i := by
  unfold prefLe prefLt
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hx k)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hji⟩

private def psiMap (n : ℕ) (y : Coordinates n × ℝ) : Coordinates (2 * n) := fun u =>
  let x := y.1
  let s := 1 - y.2
  let i := projVert u
  if u.1 < n then min (prefLe x i) s - min (prefLt x i) s
  else x i - (min (prefLe x i) s - min (prefLt x i) s)

private lemma psiMap_bot {n : ℕ} (y : Coordinates n × ℝ) (i : Fin n) :
    psiMap n y (bot i) = min (prefLe y.1 i) (1 - y.2) - min (prefLt y.1 i) (1 - y.2) := by
  unfold psiMap
  have h : (bot i).1 < n := i.2
  simp only [h, ↓reduceIte, projVert_bot]

private lemma psiMap_top {n : ℕ} (y : Coordinates n × ℝ) (i : Fin n) :
    psiMap n y (top i) = y.1 i - (min (prefLe y.1 i) (1 - y.2) - min (prefLt y.1 i) (1 - y.2)) := by
  unfold psiMap
  have h : ¬ (top i).1 < n := by dsimp [top]; omega
  simp only [h, ↓reduceIte, projVert_top]

private lemma psiMap_continuous (n : ℕ) : Continuous (psiMap n) := by
  refine continuous_pi fun u => ?_
  unfold psiMap
  have hLt : Continuous fun y : Coordinates n × ℝ => prefLt y.1 (projVert u) := by
    unfold prefLt
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst
  have hLe : Continuous fun y : Coordinates n × ℝ => prefLe y.1 (projVert u) := by
    unfold prefLe
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst
  have hS : Continuous fun y : Coordinates n × ℝ => 1 - y.2 := continuous_const.sub continuous_snd
  split_ifs
  · exact (hLe.min hS).sub (hLt.min hS)
  · exact ((continuous_apply (projVert u)).comp continuous_fst).sub ((hLe.min hS).sub (hLt.min hS))

private lemma sum_psiMap_bot {n : ℕ} (hn : 0 < n) {x : Coordinates n}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i : Fin n, x i = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ i : Fin n, psiMap n (x, t) (bot i)) = 1 - t := by
  have hterm : ∀ i : Fin n,
      psiMap n (x, t) (bot i) = min (prefLe x i) (1 - t) - min (prefLt x i) (1 - t) :=
    fun i => psiMap_bot (x, t) i
  simp_rw [hterm]
  -- Telescope via partial sums `S k = ∑_{j < k} x j`
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), x j
  have hS0 : S 0 = 0 := by
    have : (Finset.univ.filter fun j : Fin n => j.1 < 0) = ∅ := by ext j; simp
    simp [S, this]
  have hSn : S n = 1 := by
    have : (Finset.univ.filter fun j : Fin n => j.1 < n) = Finset.univ := by
      ext j; simp [j.2]
    rw [← hx1]; simp [S, this]
  have hLt : ∀ i : Fin n, prefLt x i = S i.1 := fun i => rfl
  have hLe : ∀ i : Fin n, prefLe x i = S (i.1 + 1) := fun i => by
    unfold prefLe S
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_iff.symm
  have hsum_range : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, (min (S (j + 1)) (1 - t) - min (S j) (1 - t))) =
        min (S k) (1 - t) - min (S 0) (1 - t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hfin : (∑ i : Fin n, (min (prefLe x i) (1 - t) - min (prefLt x i) (1 - t))) =
      ∑ j ∈ Finset.range n, (min (S (j + 1)) (1 - t) - min (S j) (1 - t)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by rw [hLe i, hLt i]
  rw [hfin, hsum_range n, hSn, hS0, min_eq_right (by linarith), min_eq_left (by linarith),
    sub_zero]

private lemma psiMap_bounds {n : ℕ} {x : Coordinates n} (hx0 : ∀ i, 0 ≤ x i) (t : ℝ) (i : Fin n) :
    0 ≤ psiMap n (x, t) (bot i) ∧ 0 ≤ psiMap n (x, t) (top i) := by
  rw [psiMap_bot, psiMap_top, prefLe_eq_prefLt_add]
  have hxi := hx0 i
  constructor
  · have : min (prefLt x i) (1 - t) ≤ min (prefLt x i + x i) (1 - t) :=
      min_le_min_right (1 - t) (by linarith)
    linarith
  · have : min (prefLt x i + x i) (1 - t) - min (prefLt x i) (1 - t) ≤ x i := by
      rcases le_total (prefLt x i) (1 - t) with h1 | h1
      · rw [min_eq_left h1]
        have : min (prefLt x i + x i) (1 - t) ≤ prefLt x i + x i := min_le_left _ _
        linarith
      · rw [min_eq_right h1, min_eq_right (by linarith)]
        linarith
    linarith

private lemma psiMap_mem_realization {n : ℕ} (hn : 0 < n) {K : Complex n} {y : Coordinates n × ℝ}
    (hy : y ∈ prism K) :
    psiMap n y ∈ realization (prismComplex K) := by
  classical
  rcases y with ⟨x, t⟩
  rcases hy with ⟨⟨⟨hx0, hx1⟩, s, hsK, hsupp⟩, ht0, ht1⟩
  have hw0 : ∀ u : Fin (2 * n), 0 ≤ psiMap n (x, t) u := fun u => by
    rcases eq_bot_or_top u with h | h <;> rw [h]
    · exact (psiMap_bounds hx0 t (projVert u)).1
    · exact (psiMap_bounds hx0 t (projVert u)).2
  have hw1 : ∑ u : Fin (2 * n), psiMap n (x, t) u = 1 := by
    rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
    have hadd : ∀ i : Fin n, psiMap n (x, t) (bot i) + psiMap n (x, t) (top i) = x i := fun i => by
      rw [psiMap_bot, psiMap_top]; ring
    simp_rw [hadd]
    exact hx1
  -- Support of `psiMap n (x, t)`
  let σ : Finset (Fin (2 * n)) := Finset.univ.filter fun u => psiMap n (x, t) u ≠ 0
  have hσ_ne : σ.Nonempty := by
    by_contra hemp
    have h0 : ∀ u : Fin (2 * n), psiMap n (x, t) u = 0 := fun u => by
      by_contra hne
      exact hemp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩⟩
    have : ∑ u : Fin (2 * n), psiMap n (x, t) u = 0 := Finset.sum_eq_zero fun u _ => h0 u
    linarith
  have hproj_sub : proj σ ⊆ s := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
    have hune : psiMap n (x, t) u ≠ 0 := (Finset.mem_filter.mp hu).2
    by_contra hnot
    have hxi0 : x (projVert u) = 0 := hsupp (projVert u) hnot
    have hsum_eq : psiMap n (x, t) (bot (projVert u)) + psiMap n (x, t) (top (projVert u)) = 0 := by
      rw [psiMap_bot, psiMap_top]; dsimp only; rw [hxi0]; ring
    have hb0 := (psiMap_bounds hx0 t (projVert u)).1
    have ht0' := (psiMap_bounds hx0 t (projVert u)).2
    rcases eq_bot_or_top u with h | h
    · rw [h] at hune; exact hune (by linarith)
    · rw [h] at hune; exact hune (by linarith)
  have hproj_mem : proj σ ∈ K.faces :=
    (K.isRelLowerSet_faces hsK).2 hproj_sub (hσ_ne.image projVert)
  have hst : IsStaircase σ := by
    intro i j hi hj
    have hbi_pos : 0 < psiMap n (x, t) (bot i) :=
      lt_of_le_of_ne (psiMap_bounds hx0 t i).1 (Ne.symm (Finset.mem_filter.mp hi).2)
    have htj_pos : 0 < psiMap n (x, t) (top j) :=
      lt_of_le_of_ne (psiMap_bounds hx0 t j).2 (Ne.symm (Finset.mem_filter.mp hj).2)
    rw [psiMap_bot] at hbi_pos
    rw [psiMap_top, prefLe_eq_prefLt_add] at htj_pos
    have h1 : prefLt x i < 1 - t := by
      by_contra hge; push_neg at hge
      rw [min_eq_right hge, min_eq_right (le_trans hge (by rw [prefLe_eq_prefLt_add]; linarith [hx0 i]))] at hbi_pos
      linarith
    have h2 : 1 - t < prefLe x j := by
      rw [prefLe_eq_prefLt_add]
      by_contra hge; push_neg at hge
      rw [min_eq_left hge, min_eq_left (by linarith [hx0 j])] at htj_pos
      linarith
    by_contra hnotle
    have hji : j < i := lt_of_not_ge hnotle
    have hle := prefLe_le_prefLt_of_lt hx0 hji
    linarith
  refine ⟨⟨hw0, hw1⟩, σ, ⟨hproj_mem, hst⟩, fun u hu => ?_⟩
  by_contra hne
  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)

private lemma phi_psi_eq {n : ℕ} (hn : 0 < n) {K : Complex n} {y : Coordinates n × ℝ}
    (hy : y ∈ prism K) :
    phiLin n (psiMap n y) = y := by
  rcases y with ⟨x, t⟩
  rcases hy with ⟨⟨⟨hx0, hx1⟩, -⟩, ht0, ht1⟩
  refine Prod.ext (funext fun i => ?_) ?_
  · dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [psiMap_bot, psiMap_top]; ring
  · dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hadd : (∑ i : Fin n, psiMap n (x, t) (bot i)) +
        ∑ i : Fin n, psiMap n (x, t) (top i) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, psiMap n (x, t) (bot i) + psiMap n (x, t) (top i) = x i := fun i => by
        rw [psiMap_bot, psiMap_top]; ring
      simp_rw [h1]
      exact hx1
    rw [sum_psiMap_bot hn hx0 hx1 ht0 ht1] at hadd
    linarith

private lemma psi_phi_eq {n : ℕ} {K : Complex n} {w : Coordinates (2 * n)}
    (hw : w ∈ realization (prismComplex K)) :
    psiMap n (phiLin n w) = w := by
  rcases hw with ⟨⟨hw0, hw1⟩, σ, ⟨_, hst⟩, hsupp⟩
  let x : Coordinates n := (phiLin n w).1
  let t : ℝ := (phiLin n w).2
  have hs_eq : 1 - t = ∑ j : Fin n, w (bot j) := by
    have := sum_fin_two_mul w
    dsimp only [t, phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    linarith
  have hbot_eq : ∀ i : Fin n, psiMap n (phiLin n w) (bot i) = w (bot i) := by
    intro i
    rw [psiMap_bot]
    change min (prefLe x i) (1 - t) - min (prefLt x i) (1 - t) = w (bot i)
    -- Split `∑ j, w (bot j)` at `i`
    have hsplit_bot : (∑ j : Fin n, w (bot j)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), w (bot j)) +
        w (bot i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), w (bot j)) := by
      have h1 : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.filter fun j : Fin n => j < i) ∪
          ({i} ∪ Finset.univ.filter fun j : Fin n => i < j) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint (Finset.univ.filter fun j : Fin n => j < i)
          ({i} ∪ Finset.univ.filter fun j : Fin n => i < j) := by
        rw [Finset.disjoint_left]; intro j hj h2
        have hlt : j < i := (Finset.mem_filter.mp hj).2
        rcases Finset.mem_union.mp h2 with h3 | h3
        · exact absurd (Finset.mem_singleton.mp h3) (ne_of_lt hlt)
        · exact not_lt.mpr (le_of_lt hlt) (Finset.mem_filter.mp h3).2
      have hd2 : Disjoint ({i} : Finset (Fin n)) (Finset.univ.filter fun j : Fin n => i < j) := by
        rw [Finset.disjoint_singleton_left]; simp
      conv_lhs => rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      ring
    have hP : prefLt x i = (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), w (bot j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), w (top j)) := by
      unfold prefLt
      simp only [x, phiLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
    have hQ : prefLe x i = prefLt x i + w (bot i) + w (top i) := by
      rw [prefLe_eq_prefLt_add]
      dsimp only [x, phiLin, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    by_cases hbi : w (bot i) = 0
    · rw [hbi]
      by_cases hti : w (top i) = 0
      · rw [hQ, hbi, hti, add_zero, add_zero, sub_self]
      · have hti_mem : top i ∈ σ := by by_contra hnot; exact hti (hsupp (top i) hnot)
        have hgt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), w (bot j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => hsupp (bot j) fun hbj => ?_
          exact not_le_of_gt (Finset.mem_filter.mp hj).2 (hst j i hbj hti_mem)
        have htop_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), w (top j) :=
          Finset.sum_nonneg fun j _ => hw0 (top j)
        have hleP : 1 - t ≤ prefLt x i := by rw [hs_eq, hsplit_bot, hbi, hgt0, hP]; linarith
        have hleQ : 1 - t ≤ prefLe x i := by rw [hQ, hbi]; linarith [hw0 (top i)]
        rw [min_eq_right hleQ, min_eq_right hleP, sub_self]
    · have hbi_mem : bot i ∈ σ := by by_contra hnot; exact hbi (hsupp (bot i) hnot)
      have hlt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), w (top j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => hsupp (top j) fun htj => ?_
        exact not_le_of_gt (Finset.mem_filter.mp hj).2 (hst i j hbi_mem htj)
      have hPle : prefLt x i ≤ 1 - t := by
        rw [hP, hlt0, add_zero, hs_eq, hsplit_bot]
        have hnn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.filter fun j : Fin n => i < j) => hw0 (bot j)
        linarith [hw0 (bot i)]
      by_cases hti : w (top i) = 0
      · have hQle : prefLe x i ≤ 1 - t := by
          rw [hQ, hti, add_zero, hP, hlt0, add_zero, hs_eq, hsplit_bot]
          have hnn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.filter fun j : Fin n => i < j) => hw0 (bot j)
          linarith
        rw [min_eq_left hQle, min_eq_left hPle, hQ, hti]; ring
      · have hti_mem : top i ∈ σ := by by_contra hnot; exact hti (hsupp (top i) hnot)
        have hgt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), w (bot j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => hsupp (bot j) fun hbj => ?_
          exact not_le_of_gt (Finset.mem_filter.mp hj).2 (hst j i hbj hti_mem)
        have hleQ : 1 - t ≤ prefLe x i := by
          rw [hs_eq, hsplit_bot, hgt0, add_zero, hQ, hP, hlt0, add_zero]
          linarith [hw0 (top i)]
        rw [min_eq_right hleQ, min_eq_left hPle, hs_eq, hsplit_bot, hgt0, hP, hlt0]
        ring
  funext u
  rcases eq_bot_or_top u with h | h <;> rw [h]
  · exact hbot_eq (projVert u)
  · rw [psiMap_top]
    have hb := hbot_eq (projVert u)
    rw [psiMap_bot] at hb
    rw [hb]
    dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
    ring

/- ### Part 3: Piecewise-affine certificates for `Φ` and `Ψ` -/

private def stdVert {m : ℕ} (u : Fin m) : Coordinates m := fun v => if v = u then 1 else 0

private lemma stdVert_mem_simplex {m : ℕ} (u : Fin m) : stdVert u ∈ stdSimplex ℝ (Fin m) :=
  ⟨fun v => by dsimp only [stdVert]; split_ifs <;> norm_num,
   by dsimp only [stdVert]; simp⟩

private lemma convexHull_stdVert_eq {m : ℕ} (σ : Finset (Fin m)) :
    convexHull ℝ ((σ.image stdVert : Finset (Coordinates m)) : Set (Coordinates m)) =
      {w ∈ stdSimplex ℝ (Fin m) | ∀ u, u ∉ σ → w u = 0} := by
  classical
  ext w
  constructor
  · intro hw
    have hsub : ((σ.image stdVert : Finset (Coordinates m)) : Set (Coordinates m)) ⊆
        {w ∈ stdSimplex ℝ (Fin m) | ∀ u, u ∉ σ → w u = 0} := by
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨u, hu, rfl⟩
      refine ⟨stdVert_mem_simplex u, fun z hz => ?_⟩
      dsimp only [stdVert]
      rw [if_neg (fun h => by subst h; exact hz hu)]
    have hconv : Convex ℝ {w ∈ stdSimplex ℝ (Fin m) | ∀ u, u ∉ σ → w u = 0} := by
      intro x hx y hy a b ha hb hab
      refine ⟨convex_stdSimplex ℝ (Fin m) hx.1 hy.1 ha hb hab, fun u hu => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2 u hu, hy.2 u hu, mul_zero, add_zero]
    exact convexHull_min hsub hconv hw
  · rintro ⟨⟨hw0, hw1⟩, hsupp⟩
    have hsum_σ : ∑ u ∈ σ, w u = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ σ) fun u _ hu => hsupp u hu
    have hw_eq : w = σ.centerMass w stdVert := by
      rw [Finset.centerMass_eq_of_sum_1 σ stdVert hsum_σ]
      funext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdVert, mul_ite, mul_one, mul_zero]
      by_cases hv : v ∈ σ
      · rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; rw [if_neg (Ne.symm huv)]
        · intro hnot; exact absurd hv hnot
      · rw [hsupp v hv]
        symm
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [if_neg (fun h => by subst h; exact hv hu)]
    rw [hw_eq]
    refine Finset.centerMass_mem_convexHull _ (fun u _ => hw0 u) (by rw [hsum_σ]; norm_num) ?_
    intro u hu
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem stdVert hu)

private lemma piecewiseAffine_phi {n : ℕ} (K : Complex n) :
    PiecewiseAffine (realization (prismComplex K)) (fun x => phiLin n x.val) := by
  classical
  let F : Finset (Finset (Fin (2 * n))) := Finset.univ.filter fun σ => σ ∈ (prismComplex K).faces
  let eF : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine ⟨F.card, fun idx => (eF idx).1.image stdVert, fun _ => (phiLin n).toAffineMap, ?_, ?_⟩
  · ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨idx, hw⟩
      rw [convexHull_stdVert_eq] at hw
      exact ⟨hw.1, (eF idx).1, (Finset.mem_filter.mp (eF idx).2).2, hw.2⟩
    · rintro ⟨hw_simp, σ, hσ, hsupp⟩
      have hσF : σ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩
      refine ⟨eF.symm ⟨σ, hσF⟩, ?_⟩
      have heq : (eF (eF.symm ⟨σ, hσF⟩)).1 = σ := congrArg Subtype.val (eF.apply_symm_apply _)
      rw [heq, convexHull_stdVert_eq]
      exact ⟨hw_simp, hsupp⟩
  · intro _ _ _; rfl

private lemma piecewiseAffine_psi {n : ℕ} (hn : 0 < n) (K : Complex n) :
    PiecewiseAffine (prism K) (fun y => psiMap n y.val) := by
  classical
  let F : Finset (Finset (Fin (2 * n))) := Finset.univ.filter fun σ => σ ∈ (prismComplex K).faces
  let eF : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  -- Explicit affine inverse on each staircase simplex `σ`
  let invPiece : Finset (Fin (2 * n)) → (Coordinates n × ℝ) →ᵃ[ℝ] Coordinates (2 * n) := fun σ =>
    let lin : (Coordinates n × ℝ) →ₗ[ℝ] Coordinates (2 * n) :=
      { toFun := fun y u =>
          let i := projVert u
          if bot i ∈ σ ∧ top i ∈ σ then
            let t_i : ℝ := y.2 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i ∧ top j ∈ σ), y.1 j
            if u.1 < n then y.1 i - t_i else t_i
          else if u ∈ σ then y.1 i else 0
        map_add' := fun y₁ y₂ => by
          funext u
          dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          split_ifs
          · rw [Finset.sum_add_distrib]; ring
          · rw [Finset.sum_add_distrib]; ring
          · rfl
          · ring
        map_smul' := fun c y => by
          funext u
          dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs
          · rw [← Finset.mul_sum]; ring
          · rw [← Finset.mul_sum]; ring
          · rfl
          · ring }
    lin.toAffineMap
  have hinv_eq : ∀ σ ∈ (prismComplex K).faces,
      ∀ w ∈ convexHull ℝ ((σ.image stdVert : Finset (Coordinates (2 * n))) : Set (Coordinates (2 * n))),
        invPiece σ (phiLin n w) = w := by
    intro σ ⟨_, hst⟩ w hw
    rw [convexHull_stdVert_eq] at hw
    rcases hw with ⟨_, hsupp⟩
    funext u
    dsimp only [invPiece, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk]
    set i := projVert u
    by_cases hboth : bot i ∈ σ ∧ top i ∈ σ
    · rw [if_pos hboth]
      -- Every `j ≠ i` with `top j ∈ σ` has `bot j ∉ σ` (by `staircase_unique_double`)!
      have htop_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i ∧ top j ∈ σ), (phiLin n w).1 j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), w (top j) := by
        have hsub : (Finset.univ.filter fun j : Fin n => j ≠ i ∧ top j ∈ σ) ⊆
            Finset.univ.filter (fun j : Fin n => j ≠ i) :=
          fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i ∧ top j ∈ σ),
            (phiLin n w).1 j = w (top j) := by
          intro j hj
          have hjne : j ≠ i := (Finset.mem_filter.mp hj).2.1
          have hjt : top j ∈ σ := (Finset.mem_filter.mp hj).2.2
          have hjb : bot j ∉ σ := fun h => hjne (staircase_unique_double hst h hjt hboth.1 hboth.2)
          dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hsupp (bot j) hjb, zero_add]
        rw [Finset.sum_congr rfl hterm]
        refine Finset.sum_subset hsub fun j hj hnot => ?_
        have hjt_not : top j ∉ σ := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2, h⟩)
        exact hsupp (top j) hjt_not
      have hti : (phiLin n w).2 -
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i ∧ top j ∈ σ), (phiLin n w).1 j =
          w (top i) := by
        rw [htop_sum]
        dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => w (top j)) (Finset.mem_univ i)
        have her : Finset.univ.erase i = Finset.univ.filter (fun j : Fin n => j ≠ i) := by
          ext j; simp [Finset.mem_erase]
        rw [her] at hsplit
        linarith
      rw [hti]
      rcases eq_bot_or_top u with hu | hu
      · have hlt : u.1 < n := by rw [hu]; exact i.2
        rw [if_pos hlt]
        dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hu]; ring
      · have hnlt : ¬ u.1 < n := by rw [hu]; dsimp [top]; omega
        rw [if_neg hnlt, hu]
    · rw [if_neg hboth]
      by_cases huσ : u ∈ σ
      · rw [if_pos huσ]
        rcases eq_bot_or_top u with hu | hu
        · have hnot : top i ∉ σ := fun ht => hboth ⟨hu ▸ huσ, ht⟩
          dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hsupp (top i) hnot, add_zero, hu]
        · have hnot : bot i ∉ σ := fun hb => hboth ⟨hb, hu ▸ huσ⟩
          dsimp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hsupp (bot i) hnot, zero_add, hu]
      · rw [if_neg huσ]
        exact (hsupp u huσ).symm
  refine ⟨F.card, fun idx => ((eF idx).1.image stdVert).image (phiLin n),
    fun idx => invPiece (eF idx).1, ?_, ?_⟩
  · ext y
    simp only [Set.mem_iUnion]
    have himg : ∀ idx : Fin F.card,
        convexHull ℝ ((((eF idx).1.image stdVert).image (phiLin n) : Finset _) : Set _) =
        (phiLin n).toAffineMap '' convexHull ℝ (((eF idx).1.image stdVert : Finset _) : Set _) := by
      intro idx
      rw [Finset.coe_image]
      exact (AffineMap.image_convexHull (phiLin n).toAffineMap _).symm
    constructor
    · rintro ⟨idx, hy⟩
      rw [himg idx] at hy
      rcases hy with ⟨w, hw, rfl⟩
      rw [convexHull_stdVert_eq] at hw
      exact phiLin_mem_prism ⟨hw.1, (eF idx).1, (Finset.mem_filter.mp (eF idx).2).2, hw.2⟩
    · intro hy
      have hw_mem := psiMap_mem_realization hn hy
      rcases hw_mem with ⟨hw_simp, σ, hσ, hsupp⟩
      have hσF : σ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩
      refine ⟨eF.symm ⟨σ, hσF⟩, ?_⟩
      rw [himg]
      have heq : (eF (eF.symm ⟨σ, hσF⟩)).1 = σ := congrArg Subtype.val (eF.apply_symm_apply _)
      refine ⟨psiMap n y, ?_, phi_psi_eq hn hy⟩
      rw [heq, convexHull_stdVert_eq]
      exact ⟨hw_simp, hsupp⟩
  · intro idx y hy
    have himg : convexHull ℝ ((((eF idx).1.image stdVert).image (phiLin n) : Finset _) : Set _) =
        (phiLin n).toAffineMap '' convexHull ℝ (((eF idx).1.image stdVert : Finset _) : Set _) := by
      rw [Finset.coe_image]
      exact (AffineMap.image_convexHull (phiLin n).toAffineMap _).symm
    rw [himg] at hy
    rcases hy with ⟨w, hw, hwy⟩
    have hw_real : w ∈ realization (prismComplex K) := by
      rw [convexHull_stdVert_eq] at hw
      exact ⟨hw.1, (eF idx).1, (Finset.mem_filter.mp (eF idx).2).2, hw.2⟩
    dsimp only
    rw [← hwy]
    exact (psi_phi_eq hw_real).trans (hinv_eq (eF idx).1 (Finset.mem_filter.mp (eF idx).2).2 w hw).symm

/- ### Part 4: Collapsibility of `prismComplex K` -/

private lemma exists_collapse {m : ℕ} (C : Complex m) {s t : Finset (Fin m)}
    (hs : s ∈ C.faces) (ht : t ∈ C.faces) (hst : s ⊂ t) (hcard : t.card = s.card + 1)
    (huniq : ∀ u ∈ C.faces, s ⊂ u → u = t) :
    ∃ D : Complex m, ElementaryCollapse C D ∧ D.faces = C.faces \ {s, t} := by
  have hrel : IsRelLowerSet (C.faces \ {s, t}) Finset.Nonempty := by
    intro u ⟨huC, hnot⟩
    have hus : u ≠ s := fun h => hnot (h ▸ Set.mem_insert s {t})
    have hut : u ≠ t := fun h => hnot (by rw [h]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))
    refine ⟨(C.isRelLowerSet_faces huC).1, fun v hvu hvne => ?_⟩
    refine ⟨(C.isRelLowerSet_faces huC).2 hvu hvne, fun hv => ?_⟩
    rcases Set.mem_insert_iff.mp hv with rfl | hvt
    · exact hut (huniq u huC (lt_of_le_of_ne hvu hus.symm))
    · rw [Set.mem_singleton_iff.mp hvt] at hvu
      exact hut (huniq u huC (lt_of_lt_of_le hst hvu))
  exact ⟨⟨C.faces \ {s, t}, hrel⟩, ⟨s, hs, t, ht, hst, hcard, huniq, rfl⟩, rfl⟩

/-- Generic batch-collapse helper: peel a finite set `B` of faces one free pair at a time. -/
private lemma collapse_batch {m : ℕ} (pair : Finset (Fin m) → Finset (Fin m)) :
    ∀ (k : ℕ) (B : Finset (Finset (Fin m))) (C : Complex m), B.card = k →
      (∀ σ ∈ B, σ ∈ C.faces ∧ pair σ ∈ C.faces ∧ σ ⊂ pair σ ∧ (pair σ).card = σ.card + 1) →
      (∀ σ ∈ B, ∀ τ ∈ B, pair σ ≠ τ) →
      (∀ σ ∈ B, ∀ τ ∈ B, pair σ = pair τ → σ = τ) →
      (∀ σ ∈ B, ∀ u ∈ C.faces, σ ⊂ u → u = pair σ) →
      ∃ D : Complex m, Relation.ReflTransGen ElementaryCollapse C D ∧
        D.faces = C.faces \ ((B : Set _) ∪ (B.image pair : Set _)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro B C hB _ _ _ _
    have hBe : B = ∅ := Finset.card_eq_zero.mp hB
    subst hBe
    refine ⟨C, Relation.ReflTransGen.refl, ?_⟩
    simp
  | succ k ih =>
    intro B C hB hmem hdisj hinj huniq
    obtain ⟨σ, hσB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨hσC, hpC, hsub, hcard⟩ := hmem σ hσB
    obtain ⟨C₁, hstep, hC₁⟩ := exists_collapse C hσC hpC hsub hcard (huniq σ hσB)
    let B' := B.erase σ
    have hB'card : B'.card = k := by rw [Finset.card_erase_of_mem hσB, hB]; omega
    obtain ⟨D, hrest, hD⟩ := ih B' C₁ hB'card
      (fun τ hτ => by
        have hτB : τ ∈ B := Finset.mem_of_mem_erase hτ
        have hτne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
        obtain ⟨h1, h2, h3, h4⟩ := hmem τ hτB
        refine ⟨?_, ?_, h3, h4⟩
        · rw [hC₁]; refine ⟨h1, fun h => ?_⟩
          rcases Set.mem_insert_iff.mp h with rfl | h'
          · exact hτne rfl
          · exact hdisj σ hσB τ hτB (Set.mem_singleton_iff.mp h').symm
        · rw [hC₁]; refine ⟨h2, fun h => ?_⟩
          rcases Set.mem_insert_iff.mp h with h' | h'
          · exact hdisj τ hτB σ hσB h'
          · exact hτne (hinj τ hτB σ hσB (Set.mem_singleton_iff.mp h')) )
      (fun τ₁ h₁ τ₂ h₂ => hdisj τ₁ (Finset.mem_of_mem_erase h₁) τ₂ (Finset.mem_of_mem_erase h₂))
      (fun τ₁ h₁ τ₂ h₂ => hinj τ₁ (Finset.mem_of_mem_erase h₁) τ₂ (Finset.mem_of_mem_erase h₂))
      (fun τ hτ u hu hτu => huniq τ (Finset.mem_of_mem_erase hτ) u (hC₁ ▸ hu).1 hτu)
    refine ⟨D, Relation.ReflTransGen.head hstep hrest, ?_⟩
    rw [hD, hC₁]
    ext u
    simp only [Set.mem_diff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_image, B']
    constructor
    · rintro ⟨⟨huC, hnot1⟩, hnot2⟩
      refine ⟨huC, ?_⟩
      rintro (huB | ⟨τ, hτB, rfl⟩)
      · by_cases hEq : u = σ
        · exact hnot1 (Or.inl hEq)
        · exact hnot2 (Or.inl ⟨hEq, huB⟩)
      · by_cases hEq : τ = σ
        · subst hEq; exact hnot1 (Or.inr rfl)
        · exact hnot2 (Or.inr ⟨τ, ⟨hEq, hτB⟩, rfl⟩)
    · rintro ⟨huC, hnot⟩
      refine ⟨⟨huC, ?_⟩, ?_⟩
      · rintro (rfl | rfl)
        · exact hnot (Or.inl hσB)
        · exact hnot (Or.inr ⟨σ, hσB, rfl⟩)
      · rintro (⟨_, huB⟩ | ⟨τ, ⟨_, hτB⟩, rfl⟩)
        · exact hnot (Or.inl huB)
        · exact hnot (Or.inr ⟨τ, hτB, rfl⟩)

/-- Every elementary collapse `K → L` lifts to a sequence of collapses `prismComplex K →* prismComplex L`. -/
private lemma prism_collapse_step {n : ℕ} {K L : Complex n} (hKL : ElementaryCollapse K L) :
    Relation.ReflTransGen ElementaryCollapse (prismComplex K) (prismComplex L) := by
  classical
  rcases hKL with ⟨s, hsK, t, htK, hst, htcard, huniq_t, hLfaces⟩
  -- Extract the unique element `a ∈ t \ s`
  have hex_a : ∃ a ∈ t, a ∉ s := by
    by_contra hno
    have hts : t ⊆ s := fun x hx => by by_contra hnot; exact hno ⟨x, hx, hnot⟩
    exact absurd (Finset.Subset.antisymm hst.le hts) hst.ne
  obtain ⟨a, hat, hanots⟩ := hex_a
  have ht_eq : t = insert a s := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hat
      · exact hst.le hxs
    · rw [Finset.card_insert_of_notMem hanots, htcard]
  -- Helper: any `σ` with `proj σ = s` has neither `bot a` nor `top a`
  have hnot_a : ∀ σ : Finset (Fin (2 * n)), proj σ = s → bot a ∉ σ ∧ top a ∉ σ := fun σ hσ =>
    ⟨fun h => hanots (hσ ▸ Finset.mem_image.mpr ⟨bot a, h, projVert_bot a⟩),
     fun h => hanots (hσ ▸ Finset.mem_image.mpr ⟨top a, h, projVert_top a⟩)⟩
  -- Define the pairing map on faces `σ` over `s`:
  -- If `∃ v ∈ s, v < a ∧ top v ∈ σ` then add `top a`; else add `bot a`!
  let pair : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) := fun σ =>
    if ∃ v ∈ s, v < a ∧ top v ∈ σ then insert (top a) σ else insert (bot a) σ
  have hproj_pair : ∀ σ : Finset (Fin (2 * n)), proj σ = s → proj (pair σ) = t := by
    intro σ hσ
    dsimp only [pair]
    split_ifs <;> simp only [proj_insert, projVert_top, projVert_bot, hσ, ht_eq]
  have hpair_card : ∀ σ : Finset (Fin (2 * n)), proj σ = s → (pair σ).card = σ.card + 1 := by
    intro σ hσ
    obtain ⟨hb, ht'⟩ := hnot_a σ hσ
    dsimp only [pair]
    split_ifs
    · exact Finset.card_insert_of_notMem ht'
    · exact Finset.card_insert_of_notMem hb
  have hpair_ssub : ∀ σ : Finset (Fin (2 * n)), proj σ = s → σ ⊂ pair σ := by
    intro σ hσ
    obtain ⟨hb, ht'⟩ := hnot_a σ hσ
    dsimp only [pair]
    split_ifs
    · exact Finset.ssubset_insert ht'
    · exact Finset.ssubset_insert hb
  -- Helper: erasing `bot a` and `top a` from `pair σ` recovers `σ`
  have hpair_inj : ∀ σ τ : Finset (Fin (2 * n)), proj σ = s → proj τ = s → pair σ = pair τ → σ = τ := by
    intro σ τ hσ hτ heq
    have hs1 : (pair σ).filter (fun u => projVert u ≠ a) = σ := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hne⟩
        dsimp only [pair] at hu
        split_ifs at hu <;> rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd (projVert_top a) hne
        · exact hu'
        · exact absurd (projVert_bot a) hne
        · exact hu'
      · intro hu
        refine ⟨(hpair_ssub σ hσ).le hu, fun h => hanots (hσ ▸ Finset.mem_image.mpr ⟨u, hu, h⟩)⟩
    have hs2 : (pair τ).filter (fun u => projVert u ≠ a) = τ := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hne⟩
        dsimp only [pair] at hu
        split_ifs at hu <;> rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd (projVert_top a) hne
        · exact hu'
        · exact absurd (projVert_bot a) hne
        · exact hu'
      · intro hu
        refine ⟨(hpair_ssub τ hτ).le hu, fun h => hanots (hτ ▸ Finset.mem_image.mpr ⟨u, hu, h⟩)⟩
    rw [← hs1, heq, hs2]
  -- Stage 1: `B₁` = all faces `σ ∈ (prismComplex K).faces` with `proj σ = s` and `σ.card = s.card + 1`
  let B₁ : Finset (Finset (Fin (2 * n))) :=
    Finset.univ.filter fun σ => σ ∈ (prismComplex K).faces ∧ proj σ = s ∧ σ.card = s.card + 1
  have hB₁_stair : ∀ σ ∈ B₁, IsStaircase (pair σ) := by
    intro σ hσ
    obtain ⟨⟨_, hstσ⟩, hprojσ, hcardσ⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨v, hv, hbv, htv⟩ := staircase_exists_double_of_card_succ hstσ (hprojσ ▸ hcardσ)
    have hvs : v ∈ s := hprojσ ▸ hv
    have hvne : v ≠ a := fun h => hanots (h ▸ hvs)
    dsimp only [pair]
    split_ifs with hcond
    · -- Adding `top a`; need every `bot i ∈ σ` to satisfy `i ≤ a`
      rcases hcond with ⟨w, hws, hwa, htw⟩
      intro i j hi hj
      rcases Finset.mem_insert.mp hj with hja | hjσ
      · have hjeq : j = a := top_inj hja
        rw [hjeq]
        rcases Finset.mem_insert.mp hi with hia | hiσ
        · exact absurd hia (bot_ne_top i a)
        · exact le_of_lt (lt_of_le_of_lt (hstσ i w hiσ htw) hwa)
      · rcases Finset.mem_insert.mp hi with hia | hiσ
        · exact absurd hia (bot_ne_top i a)
        · exact hstσ i j hiσ hjσ
    · -- `¬ ∃ w ∈ s, w < a ∧ top w ∈ σ`, so `a < v` (since `top v ∈ σ`), adding `bot a`
      have hav : a < v := by
        by_contra hle; exact hcond ⟨v, hvs, lt_of_le_of_ne (not_lt.mp hle) hvne, htv⟩
      intro i j hi hj
      rcases Finset.mem_insert.mp hi with hia | hiσ
      · have hieq : i = a := bot_inj hia
        rw [hieq]
        rcases Finset.mem_insert.mp hj with hja | hjσ
        · exact absurd hja.symm (bot_ne_top a j)
        · exact le_of_lt (lt_of_lt_of_le hav (hstσ v j hbv hjσ))
      · rcases Finset.mem_insert.mp hj with hja | hjσ
        · exact absurd hja.symm (bot_ne_top a j)
        · exact hstσ i j hiσ hjσ
  have hB₁_uniq : ∀ σ ∈ B₁, ∀ u ∈ (prismComplex K).faces, σ ⊂ u → u = pair σ := by
    intro σ hσ u hu hσu
    obtain ⟨⟨_, hstσ⟩, hprojσ, hcardσ⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨huK, hstu⟩ := hu
    obtain ⟨v, hv, hbv, htv⟩ := staircase_exists_double_of_card_succ hstσ (hprojσ ▸ hcardσ)
    have hvs : v ∈ s := hprojσ ▸ hv
    have hvne : v ≠ a := fun h => hanots (h ▸ hvs)
    have hpu_sub : s ⊆ proj u := hprojσ ▸ Finset.image_subset_image hσu.le
    have hpu_ne : proj u ≠ s := fun heq => by
      have hle := staircase_card_le hstu
      rw [heq] at hle
      have hlt := Finset.card_lt_card hσu
      omega
    have hpu_eq : proj u = t := huniq_t (proj u) huK (lt_of_le_of_ne hpu_sub hpu_ne.symm)
    -- Every element of `u \ σ` projects to `a`, so `u ⊆ σ ∪ {bot a, top a}`
    have hu_sub : u ⊆ insert (bot a) (insert (top a) σ) := by
      intro z hz
      by_cases hzσ : z ∈ σ
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzσ)
      · have hzp : projVert z ∈ t := hpu_eq ▸ Finset.mem_image_of_mem projVert hz
        rw [ht_eq] at hzp
        rcases Finset.mem_insert.mp hzp with hza | hzs
        · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · -- `projVert z ∈ s`, so `z` would give a second double vertex or repeat `v`
          exfalso
          have hcard_ins : (insert z σ).card = σ.card + 1 := Finset.card_insert_of_notMem hzσ
          have hproj_ins : proj (insert z σ) = s := by
            simp only [proj_insert, hprojσ, Finset.insert_eq_of_mem hzs]
          have hst_ins : IsStaircase (insert z σ) := fun i j hi hj =>
            hstu i j (Finset.insert_subset hz hσu.le hi) (Finset.insert_subset hz hσu.le hj)
          have hle := staircase_card_le hst_ins
          rw [hcard_ins, hproj_ins, hcardσ] at hle
          omega
    -- Check which of `bot a`, `top a` can belong to `u`
    dsimp only [pair]
    split_ifs with hcond
    · rcases hcond with ⟨w, _, hwa, htw⟩
      have hba_not : bot a ∉ u := fun hba => not_le_of_gt hwa (hstu a w hba (hσu.le htw))
      have hta_in : top a ∈ u := by
        obtain ⟨z, hzu, hzσ⟩ := Finset.exists_of_ssubset hσu
        have hmem := hu_sub hzu
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact absurd hzu hba_not
        · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
          · exact hzu
          · exact absurd hmem'' hzσ
      refine Finset.Subset.antisymm (fun z hz => ?_) (Finset.insert_subset hta_in hσu.le)
      rcases Finset.mem_insert.mp (hu_sub hz) with rfl | h'
      · exact absurd hz hba_not
      · exact h'
    · have hav : a < v := by
        by_contra hle; exact hcond ⟨v, hvs, lt_of_le_of_ne (not_lt.mp hle) hvne, htv⟩
      have hta_not : top a ∉ u := fun hta => not_le_of_gt hav (hstu v a (hσu.le hbv) hta)
      have hba_in : bot a ∈ u := by
        obtain ⟨z, hzu, hzσ⟩ := Finset.exists_of_ssubset hσu
        have hmem := hu_sub hzu
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hzu
        · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
          · exact absurd hzu hta_not
          · exact absurd hmem'' hzσ
      refine Finset.Subset.antisymm (fun z hz => ?_) (Finset.insert_subset hba_in hσu.le)
      rcases Finset.mem_insert.mp (hu_sub hz) with rfl | h'
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact absurd hz hta_not
        · exact Finset.mem_insert_of_mem h''
  obtain ⟨C₁, hcol1, hC₁⟩ := collapse_batch pair B₁.card B₁ (prismComplex K) rfl
    (fun σ hσ => by
      have h := (Finset.mem_filter.mp hσ).2
      exact ⟨h.1, ⟨hproj_pair σ h.2.1 ▸ htK, hB₁_stair σ hσ⟩,
        hpair_ssub σ h.2.1, hpair_card σ h.2.1⟩)
    (fun σ hσ τ hτ heq => by
      have hp1 := hproj_pair σ (Finset.mem_filter.mp hσ).2.2.1
      have hp2 := (Finset.mem_filter.mp hτ).2.2.1
      rw [heq, hp2] at hp1
      exact hst.ne hp1)
    (fun σ hσ τ hτ => hpair_inj σ τ (Finset.mem_filter.mp hσ).2.2.1 (Finset.mem_filter.mp hτ).2.2.1)
    hB₁_uniq
  -- Define the unique split face `σstar` of `s` around `a`
  let σstar : Finset (Fin (2 * n)) :=
    (s.filter fun i => i < a).image bot ∪ (s.filter fun i => a < i).image top
  have hσstar_proj : proj σstar = s := by
    ext i
    simp only [proj, σstar, Finset.mem_image, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨u, (⟨j, ⟨hjs, _⟩, rfl⟩ | ⟨j, ⟨hjs, _⟩, rfl⟩), rfl⟩
      · rwa [projVert_bot]
      · rwa [projVert_top]
    · intro his
      have hine : i ≠ a := fun h => hanots (h ▸ his)
      rcases lt_or_gt_of_ne hine with hlt | hgt
      · exact ⟨bot i, Or.inl ⟨i, ⟨his, hlt⟩, rfl⟩, projVert_bot i⟩
      · exact ⟨top i, Or.inr ⟨i, ⟨his, hgt⟩, rfl⟩, projVert_top i⟩
  have hσstar_stair : IsStaircase σstar := by
    intro i j hi hj
    simp only [σstar, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hi hj
    rcases hi with ⟨i', ⟨_, hi'⟩, hi_eq⟩ | ⟨i', _, hi_eq⟩
    · have := bot_inj hi_eq; subst this
      rcases hj with ⟨j', _, hj_eq⟩ | ⟨j', ⟨_, hj'⟩, hj_eq⟩
      · exact absurd hj_eq (bot_ne_top j' j)
      · have := top_inj hj_eq; subst this; exact le_of_lt (lt_trans hi' hj')
    · exact absurd hi_eq.symm (bot_ne_top i i')
  have hσstar_card : σstar.card = s.card := by
    have hdisj : Disjoint ((s.filter fun i => i < a).image bot) ((s.filter fun i => a < i).image top) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨j, _, hj⟩
      exact bot_ne_top i j hj.symm
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ bot_inj, Finset.card_image_of_injective _ top_inj]
    have hpart : (s.filter fun i => i < a) ∪ (s.filter fun i => a < i) = s := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        rcases lt_or_gt_of_ne (fun (h : i = a) => hanots (h ▸ hi)) with hlt | hgt
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr ⟨hi, hgt⟩
    have hd2 : Disjoint (s.filter fun i => i < a) (s.filter fun i => a < i) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact not_lt.mpr (le_of_lt (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd2, hpart]
  -- Stage 2: `B₂` = all faces `σ ∈ C₁.faces` with `proj σ = s` and `σ ≠ σstar`
  let B₂ : Finset (Finset (Fin (2 * n))) :=
    Finset.univ.filter fun σ => σ ∈ C₁.faces ∧ proj σ = s ∧ σ ≠ σstar
  -- Every `σ ∈ B₂` has `σ.card = s.card` (since `B₁` was removed!)
  have hB₂_card : ∀ σ ∈ B₂, σ.card = s.card := by
    intro σ hσ
    obtain ⟨hσC1, hprojσ, _⟩ := (Finset.mem_filter.mp hσ).2
    have hσK : σ ∈ (prismComplex K).faces := (hC₁ ▸ hσC1).1
    have hle1 : s.card ≤ σ.card := by rw [← hprojσ]; exact Finset.card_image_le
    have hle2 : σ.card ≤ s.card + 1 := by rw [← hprojσ]; exact staircase_card_le hσK.2
    by_contra hne
    have heq : σ.card = s.card + 1 := by omega
    have hσB1 : σ ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσK, hprojσ, heq⟩
    exact (hC₁ ▸ hσC1).2 (Or.inl hσB1)
  -- For any `σ ∈ B₂`, either `∃ v ∈ s, v < a ∧ top v ∈ σ` or `∃ v ∈ s, a < v ∧ bot v ∈ σ`
  have hB₂_trich : ∀ σ ∈ B₂, (∃ v ∈ s, v < a ∧ top v ∈ σ) ∨ (∃ v ∈ s, a < v ∧ bot v ∈ σ) := by
    intro σ hσ
    obtain ⟨hσC1, hprojσ, hne⟩ := (Finset.mem_filter.mp hσ).2
    have hcard := hB₂_card σ hσ
    by_contra hno
    push Not at hno
    apply hne
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hcard, hσstar_card])
    have hus : projVert u ∈ s := hprojσ ▸ Finset.mem_image_of_mem projVert hu
    have hune : projVert u ≠ a := fun h => hanots (h ▸ hus)
    rcases eq_bot_or_top u with h | h
    · rw [h]
      have hlt : projVert u < a := by
        rcases lt_or_gt_of_ne hune with hlt | hgt
        · exact hlt
        · exact absurd (h ▸ hu) (hno.2 (projVert u) hus hgt)
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem bot (Finset.mem_filter.mpr ⟨hus, hlt⟩))
    · rw [h]
      have hgt : a < projVert u := by
        rcases lt_or_gt_of_ne hune with hlt | hgt
        · exact absurd (h ▸ hu) (hno.1 (projVert u) hus hlt)
        · exact hgt
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem top (Finset.mem_filter.mpr ⟨hus, hgt⟩))
  have hB₂_pair_C1 : ∀ σ ∈ B₂, pair σ ∈ C₁.faces := by
    intro σ hσ
    obtain ⟨hσC1, hprojσ, _⟩ := (Finset.mem_filter.mp hσ).2
    have hσK : σ ∈ (prismComplex K).faces := (hC₁ ▸ hσC1).1
    have hcard := hB₂_card σ hσ
    have hst_p : IsStaircase (pair σ) := by
      dsimp only [pair]
      split_ifs with hcond
      · rcases hcond with ⟨w, _, hwa, htw⟩
        intro i j hi hj
        rcases Finset.mem_insert.mp hj with hja | hjσ
        · have := top_inj hja.symm; subst this
          rcases Finset.mem_insert.mp hi with hia | hiσ
          · exact absurd hia (bot_ne_top i a)
          · exact le_of_lt (lt_of_le_of_lt (hσK.2 i w hiσ htw) hwa)
        · rcases Finset.mem_insert.mp hi with hia | hiσ
          · exact absurd hia (bot_ne_top i a)
          · exact hσK.2 i j hiσ hjσ
      · rcases hB₂_trich σ hσ with h | ⟨w, _, haw, hbw⟩
        · exact absurd h hcond
        · intro i j hi hj
          rcases Finset.mem_insert.mp hi with hia | hiσ
          · have := bot_inj hia.symm; subst this
            rcases Finset.mem_insert.mp hj with hja | hjσ
            · exact absurd hja.symm (bot_ne_top a j)
            · exact le_of_lt (lt_of_lt_of_le haw (hσK.2 w j hbw hjσ))
          · rcases Finset.mem_insert.mp hj with hja | hjσ
            · exact absurd hja.symm (bot_ne_top a j)
            · exact hσK.2 i j hiσ hjσ
    rw [hC₁]
    refine ⟨⟨hproj_pair σ hprojσ ▸ htK, hst_p⟩, ?_⟩
    rintro (hB1 | him)
    · have hp := (Finset.mem_filter.mp hB1).2.2.1
      rw [hproj_pair σ hprojσ] at hp
      exact hst.ne hp.symm
    · rcases Finset.mem_image.mp him with ⟨τ, hτB1, hτeq⟩
      have hτcard := (Finset.mem_filter.mp hτB1).2.2.2
      have hpc1 := hpair_card τ (Finset.mem_filter.mp hτB1).2.2.1
      have hpc2 := hpair_card σ hprojσ
      rw [hτeq] at hpc1
      omega
  have hB₂_uniq : ∀ σ ∈ B₂, ∀ u ∈ C₁.faces, σ ⊂ u → u = pair σ := by
    intro σ hσ u hu hσu
    obtain ⟨hσC1, hprojσ, _⟩ := (Finset.mem_filter.mp hσ).2
    have huK : u ∈ (prismComplex K).faces := (hC₁ ▸ hu).1
    have hcard := hB₂_card σ hσ
    have hpu_sub : s ⊆ proj u := hprojσ ▸ Finset.image_subset_image hσu.le
    have hpu_ne : proj u ≠ s := fun heq => by
      have hle := staircase_card_le huK.2
      rw [heq] at hle
      have hlt := Finset.card_lt_card hσu
      have hucard : u.card = s.card + 1 := by omega
      have huB1 : u ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huK, heq, hucard⟩
      exact (hC₁ ▸ hu).2 (Or.inl huB1)
    have hpu_eq : proj u = t := huniq_t (proj u) huK.1 (lt_of_le_of_ne hpu_sub hpu_ne.symm)
    -- `u` cannot have `u.card = t.card + 1` (because every `t`-face of card `t.card + 1` except
    -- `τ_p` is in `B₁.image pair`, and `τ_p = insert (bot a) (insert (top a) σstar)` only contains `σstar`!)
    have hucard_le : u.card ≤ s.card + 1 := by
      have hle := staircase_card_le huK.2
      rw [hpu_eq, htcard] at hle
      by_contra hgt
      have huc : u.card = t.card + 1 := by omega
      obtain ⟨v, hv, hbv, htv⟩ := staircase_exists_double_of_card_succ huK.2 (hpu_eq ▸ huc)
      have hvt : v ∈ t := hpu_eq ▸ hv
      rw [ht_eq] at hvt
      rcases Finset.mem_insert.mp hvt with hva_eq | hvs
      · -- `bot a ∈ u` AND `top a ∈ u`, so `σ` cannot have `top w` (`w < a`) or `bot w` (`a < w`)!
        rw [hva_eq] at hbv htv
        rcases hB₂_trich σ hσ with ⟨w, _, hwa, htw⟩ | ⟨w, _, haw, hbw⟩
        · exact not_le_of_gt hwa (huK.2 a w hbv (hσu.le htw))
        · exact not_le_of_gt haw (huK.2 w a (hσu.le hbw) htv)
      · -- `v ∈ s`, so erasing `bot a` or `top a` from `u` gives `τ ∈ B₁` with `pair τ = u`!
        have hvne : v ≠ a := fun h => hanots (h ▸ hvs)
        rcases lt_or_gt_of_ne hvne with hva | hav
        · have hba_not : bot a ∉ u := fun hba => not_le_of_gt hva (huK.2 a v hba htv)
          have hta_in : top a ∈ u := by
            rcases Finset.mem_image.mp (hpu_eq.symm ▸ hat) with ⟨z, hzu, hza⟩
            rcases eq_bot_or_top z with h | h <;> rw [hza] at h
            · exact absurd (h ▸ hzu) hba_not
            · exact h ▸ hzu
          let τ := u.erase (top a)
          have hτ_proj : proj τ = s := by
            ext i; simp only [proj, τ, Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨z, ⟨hzne, hzu⟩, rfl⟩
              have hzt : projVert z ∈ t := hpu_eq ▸ Finset.mem_image_of_mem projVert hzu
              rw [ht_eq] at hzt
              rcases Finset.mem_insert.mp hzt with hza | hzs
              · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
                · exact absurd (h ▸ hzu) hba_not
                · exact absurd h hzne
              · exact hzs
            · intro his
              rcases Finset.mem_image.mp (hpu_eq.symm ▸ hst.le his) with ⟨z, hzu, hzi⟩
              refine ⟨z, ⟨fun h => hanots (by rw [← projVert_top a, ← h, hzi]; exact his), hzu⟩, hzi⟩
          have hτ_card : τ.card = s.card + 1 := by
            rw [Finset.card_erase_of_mem hta_in, huc, htcard]; omega
          have hτ_B1 : τ ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ,
            ⟨hτ_proj ▸ hsK, fun i j hi hj => huK.2 i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)⟩,
            hτ_proj, hτ_card⟩
          have hτ_pair : pair τ = u := by
            have hcond : ∃ w ∈ s, w < a ∧ top w ∈ τ :=
              ⟨v, hvs, hva, Finset.mem_erase.mpr ⟨fun h => hvne (top_inj h), htv⟩⟩
            simp only [pair, if_pos hcond, τ, Finset.insert_erase hta_in]
          exact (hC₁ ▸ hu).2 (Or.inr (Finset.mem_image.mpr ⟨τ, hτ_B1, hτ_pair⟩))
        · have hta_not : top a ∉ u := fun hta => not_le_of_gt hav (huK.2 v a hbv hta)
          have hba_in : bot a ∈ u := by
            rcases Finset.mem_image.mp (hpu_eq.symm ▸ hat) with ⟨z, hzu, hza⟩
            rcases eq_bot_or_top z with h | h <;> rw [hza] at h
            · exact h ▸ hzu
            · exact absurd (h ▸ hzu) hta_not
          let τ := u.erase (bot a)
          have hτ_proj : proj τ = s := by
            ext i; simp only [proj, τ, Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨z, ⟨hzne, hzu⟩, rfl⟩
              have hzt : projVert z ∈ t := hpu_eq ▸ Finset.mem_image_of_mem projVert hzu
              rw [ht_eq] at hzt
              rcases Finset.mem_insert.mp hzt with hza | hzs
              · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
                · exact absurd h hzne
                · exact absurd (h ▸ hzu) hta_not
              · exact hzs
            · intro his
              rcases Finset.mem_image.mp (hpu_eq.symm ▸ hst.le his) with ⟨z, hzu, hzi⟩
              refine ⟨z, ⟨fun h => hanots (by rw [← projVert_bot a, ← h, hzi]; exact his), hzu⟩, hzi⟩
          have hτ_card : τ.card = s.card + 1 := by
            rw [Finset.card_erase_of_mem hba_in, huc, htcard]; omega
          have hτ_B1 : τ ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ,
            ⟨hτ_proj ▸ hsK, fun i j hi hj => huK.2 i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)⟩,
            hτ_proj, hτ_card⟩
          have hτ_pair : pair τ = u := by
            have hcond : ¬ ∃ w ∈ s, w < a ∧ top w ∈ τ := by
              rintro ⟨w, _, hwa, htw⟩
              exact not_le_of_gt (lt_trans hwa hav) (huK.2 v w hbv (Finset.mem_of_mem_erase htw))
            simp only [pair, if_neg hcond, τ, Finset.insert_erase hba_in]
          exact (hC₁ ▸ hu).2 (Or.inr (Finset.mem_image.mpr ⟨τ, hτ_B1, hτ_pair⟩))
    -- Now `u.card = s.card + 1 = σ.card + 1` and `proj u = insert a s`!
    have huc_eq : u.card = σ.card + 1 := by have := Finset.card_lt_card hσu; omega
    dsimp only [pair]
    split_ifs with hcond
    · rcases hcond with ⟨w, _, hwa, htw⟩
      have hba_not : bot a ∉ u := fun hba => not_le_of_gt hwa (huK.2 a w hba (hσu.le htw))
      have hta_in : top a ∈ u := by
        rcases Finset.mem_image.mp (hpu_eq.symm ▸ hat) with ⟨z, hzu, hza⟩
        rcases eq_bot_or_top z with h | h <;> rw [hza] at h
        · exact absurd (h ▸ hzu) hba_not
        · exact h ▸ hzu
      exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hta_in hσu.le)
        (by rw [Finset.card_insert_of_notMem (hnot_a σ hprojσ).2, huc_eq])).symm
    · rcases hB₂_trich σ hσ with h | ⟨w, _, haw, hbw⟩
      · exact absurd h hcond
      · have hta_not : top a ∉ u := fun hta => not_le_of_gt haw (huK.2 w a (hσu.le hbw) hta)
        have hba_in : bot a ∈ u := by
          rcases Finset.mem_image.mp (hpu_eq.symm ▸ hat) with ⟨z, hzu, hza⟩
          rcases eq_bot_or_top z with h | h <;> rw [hza] at h
          · exact h ▸ hzu
          · exact absurd (h ▸ hzu) hta_not
        exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hba_in hσu.le)
          (by rw [Finset.card_insert_of_notMem (hnot_a σ hprojσ).1, huc_eq])).symm
  obtain ⟨C₂, hcol2, hC₂⟩ := collapse_batch pair B₂.card B₂ C₁ rfl
    (fun σ hσ => by
      have h := (Finset.mem_filter.mp hσ).2
      exact ⟨h.1, hB₂_pair_C1 σ hσ, hpair_ssub σ h.2.1, hpair_card σ h.2.1⟩)
    (fun σ hσ τ hτ heq => by
      have hp1 := hproj_pair σ (Finset.mem_filter.mp hσ).2.2.1
      have hp2 := (Finset.mem_filter.mp hτ).2.2.1
      rw [heq, hp2] at hp1
      exact hst.ne hp1)
    (fun σ hσ τ hτ => hpair_inj σ τ (Finset.mem_filter.mp hσ).2.2.1 (Finset.mem_filter.mp hτ).2.2.1)
    hB₂_uniq
  -- Stage 3: Exactly 4 faces with `proj ∈ {s, t}` remain in `C₂`:
  -- `σstar`, `ηtop = insert (top a) σstar`, `ηbot = insert (bot a) σstar`, `τstar = insert (bot a) ηtop`
  let ηtop := insert (top a) σstar
  let ηbot := insert (bot a) σstar
  let τstar := insert (bot a) ηtop
  have hnot_star := hnot_a σstar hσstar_proj
  have hηtop_proj : proj ηtop = t := by
    simp only [ηtop, proj_insert, projVert_top, hσstar_proj, ht_eq]
  have hηbot_proj : proj ηbot = t := by
    simp only [ηbot, proj_insert, projVert_bot, hσstar_proj, ht_eq]
  have hτstar_proj : proj τstar = t := by
    simp only [τstar, proj_insert, projVert_bot, hηtop_proj, ht_eq, Finset.insert_idem]
  have hηtop_st : IsStaircase ηtop := by
    intro i j hi hj
    rcases Finset.mem_insert.mp hi with hia | hiσ
    · exact absurd hia (bot_ne_top i a)
    · rcases Finset.mem_insert.mp hj with hja | hjσ
      · have := top_inj hja.symm; subst this
        simp only [σstar, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hiσ
        rcases hiσ with ⟨i', ⟨_, hlt⟩, heq⟩ | ⟨i', _, heq⟩
        · exact le_of_lt ((bot_inj heq) ▸ hlt)
        · exact absurd heq.symm (bot_ne_top i i')
      · exact hσstar_stair i j hiσ hjσ
  have hηbot_st : IsStaircase ηbot := by
    intro i j hi hj
    rcases Finset.mem_insert.mp hj with hja | hjσ
    · exact absurd hja.symm (bot_ne_top a j)
    · rcases Finset.mem_insert.mp hi with hia | hiσ
      · have := bot_inj hia.symm; subst this
        simp only [σstar, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hjσ
        rcases hjσ with ⟨j', _, heq⟩ | ⟨j', ⟨_, hgt⟩, heq⟩
        · exact absurd heq (bot_ne_top j' j)
        · exact le_of_lt ((top_inj heq) ▸ hgt)
      · exact hσstar_stair i j hiσ hjσ
  have hτstar_st : IsStaircase τstar := by
    intro i j hi hj
    rcases Finset.mem_insert.mp hi with hia | hi1
    · have := bot_inj hia.symm; subst this
      rcases Finset.mem_insert.mp hj with hja | hj1
      · exact absurd hja.symm (bot_ne_top a j)
      · rcases Finset.mem_insert.mp hj1 with hja2 | hjσ
        · rw [top_inj hja2.symm]
        · exact hηbot_st a j (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hjσ)
    · rcases Finset.mem_insert.mp hj with hja | hj1
      · exact absurd hja.symm (bot_ne_top a j)
      · exact hηtop_st i j hi1 hj1
  -- Helper: characterize what `C₂.faces` contains among `proj ∈ {s, t}`
  have hrem_iff : ∀ u : Finset (Fin (2 * n)),
      u ∈ C₂.faces ↔ u ∈ (prismComplex L).faces ∨ u = σstar ∨ u = ηtop ∨ u = ηbot ∨ u = τstar := by
    intro u
    have hnot_in_B1_im : ∀ z, z ∈ ({σstar, ηtop, ηbot, τstar} : Set (Finset (Fin (2 * n)))) →
        z ∉ (B₁ : Set _) ∧ z ∉ (B₁.image pair : Set _) ∧
        z ∉ (B₂ : Set _) ∧ z ∉ (B₂.image pair : Set _) := by
      intro z hz
      have hproj_z : proj z = s ∨ proj z = t := by
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl hσstar_proj
        · exact Or.inr hηtop_proj
        · exact Or.inr hηbot_proj
        · exact Or.inr hτstar_proj
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have hc := (Finset.mem_filter.mp h).2.2.2
        have hp := (Finset.mem_filter.mp h).2.2.1
        rcases hz with rfl | rfl | rfl | rfl
        · omega
        · rw [hηtop_proj] at hp
          exact hst.ne hp.symm
        · rw [hηbot_proj] at hp
          exact hst.ne hp.symm
        · rw [hτstar_proj] at hp
          exact hst.ne hp.symm
      · intro h
        rcases Finset.mem_image.mp h with ⟨τ, hτB1, hτeq⟩
        have hτcard := (Finset.mem_filter.mp hτB1).2.2.2
        have hpc := hpair_card τ (Finset.mem_filter.mp hτB1).2.2.1
        rw [hτeq] at hpc
        rcases hz with rfl | rfl | rfl | rfl
        · omega
        · have : ηtop.card = s.card + 1 := by rw [Finset.card_insert_of_notMem hnot_star.2, hσstar_card]
          omega
        · have : ηbot.card = s.card + 1 := by rw [Finset.card_insert_of_notMem hnot_star.1, hσstar_card]
          omega
        · -- `pair τ = τstar` impossible since `τstar` has BOTH `bot a` and `top a`, while `τ` has neither!
          have hna := hnot_a τ (Finset.mem_filter.mp hτB1).2.2.1
          dsimp only [pair] at hτeq
          split_ifs at hτeq
          · have hba : bot a ∈ insert (top a) τ := hτeq ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hba with h' | h'
            · exact bot_ne_top a a h'
            · exact hna.1 h'
          · have hta : top a ∈ insert (bot a) τ :=
              hτeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            rcases Finset.mem_insert.mp hta with h' | h'
            · exact bot_ne_top a a h'.symm
            · exact hna.2 h'
      · intro h
        have hp := (Finset.mem_filter.mp h).2.2.1
        have hne := (Finset.mem_filter.mp h).2.2.2
        rcases hz with rfl | rfl | rfl | rfl
        · exact hne rfl
        · rw [hηtop_proj] at hp
          exact hst.ne hp.symm
        · rw [hηbot_proj] at hp
          exact hst.ne hp.symm
        · rw [hτstar_proj] at hp
          exact hst.ne hp.symm
      · intro h
        rcases Finset.mem_image.mp h with ⟨τ, hτB2, hτeq⟩
        have hτproj := (Finset.mem_filter.mp hτB2).2.2.1
        have hτne := (Finset.mem_filter.mp hτB2).2.2.2
        have hna := hnot_a τ hτproj
        rcases hz with rfl | rfl | rfl | rfl
        · have hp := hproj_pair τ hτproj; rw [hτeq, hσstar_proj] at hp; exact hst.ne hp
        · dsimp only [pair] at hτeq
          split_ifs at hτeq with hcond
          · have hEq : τ = σstar := by
              have h1 := congrArg (fun S => S.erase (top a)) hτeq
              simp only [ηtop, Finset.erase_insert hna.2, Finset.erase_insert hnot_star.2] at h1
              exact h1
            exact hτne hEq
          · have hba : bot a ∈ ηtop := hτeq ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hba with h' | h'
            · exact bot_ne_top a a h'
            · exact hnot_star.1 h'
        · dsimp only [pair] at hτeq
          split_ifs at hτeq with hcond
          · have hta : top a ∈ ηbot := hτeq ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hta with h' | h'
            · exact bot_ne_top a a h'.symm
            · exact hnot_star.2 h'
          · have hEq : τ = σstar := by
              have h1 := congrArg (fun S => S.erase (bot a)) hτeq
              simp only [ηbot, Finset.erase_insert hna.1, Finset.erase_insert hnot_star.1] at h1
              exact h1
            exact hτne hEq
        · have hpc := hpair_card τ hτproj
          have hτc := hB₂_card τ hτB2
          have hba_not : bot a ∉ ηtop := fun h => by
            rcases Finset.mem_insert.mp h with h' | h'
            · exact bot_ne_top a a h'
            · exact hnot_star.1 h'
          have hτsc : τstar.card = s.card + 2 := by
            rw [Finset.card_insert_of_notMem hba_not, Finset.card_insert_of_notMem hnot_star.2, hσstar_card]
          rw [hτeq, hτsc, hτc] at hpc; omega
    constructor
    · intro huC2
      have huC1 : u ∈ C₁.faces := (hC₂ ▸ huC2).1
      have huK : u ∈ (prismComplex K).faces := (hC₁ ▸ huC1).1
      by_cases hpu_s : proj u = s
      · by_cases hus : u = σstar
        · exact Or.inr (Or.inl hus)
        · exfalso
          exact (hC₂ ▸ huC2).2 (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huC1, hpu_s, hus⟩))
      · by_cases hpu_t : proj u = t
        · -- `proj u = t`; analyze `bot a ∈ u` and `top a ∈ u`
          have hmem_a : bot a ∈ u ∨ top a ∈ u := by
            rcases Finset.mem_image.mp (hpu_t.symm ▸ hat) with ⟨z, hzu, hza⟩
            rcases eq_bot_or_top z with h | h <;> rw [hza] at h
            · exact Or.inl (h ▸ hzu)
            · exact Or.inr (h ▸ hzu)
          by_cases hba : bot a ∈ u
          · by_cases hta : top a ∈ u
            · -- Both `bot a, top a ∈ u`, so `u = τstar`!
              right; right; right; right
              have hsub : u ⊆ τstar := by
                intro z hz
                by_cases hzb : z = bot a
                · rw [hzb]; exact Finset.mem_insert_self _ _
                by_cases hzt : z = top a
                · rw [hzt]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                have hzp : projVert z ∈ t := hpu_t ▸ Finset.mem_image_of_mem projVert hz
                rw [ht_eq] at hzp
                rcases Finset.mem_insert.mp hzp with hza | hzs
                · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
                  · exact absurd h hzb
                  · exact absurd h hzt
                · have hne : projVert z ≠ a := fun h => hanots (h ▸ hzs)
                  rcases eq_bot_or_top z with h | h
                  · have hlt : projVert z < a :=
                      lt_of_le_of_ne (huK.2 (projVert z) a (h ▸ hz) hta) hne
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_left _ (Finset.mem_image_of_mem bot
                        (Finset.mem_filter.mpr ⟨hzs, hlt⟩) |> fun hm => h ▸ hm)))
                  · have hgt : a < projVert z :=
                      lt_of_le_of_ne (huK.2 a (projVert z) hba (h ▸ hz)) hne.symm
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ (Finset.mem_image_of_mem top
                        (Finset.mem_filter.mpr ⟨hzs, hgt⟩) |> fun hm => h ▸ hm)))
              have hcard_u : s.card + 2 ≤ u.card := by
                have hcard_er : (u.erase (bot a)).card = u.card - 1 := Finset.card_erase_of_mem hba
                have hta_er : top a ∈ u.erase (bot a) := Finset.mem_erase.mpr ⟨(bot_ne_top a a).symm, hta⟩
                let τ := (u.erase (bot a)).erase (top a)
                have hτ_proj : proj τ = s := by
                  ext i; simp only [proj, τ, Finset.mem_image, Finset.mem_erase]
                  constructor
                  · rintro ⟨z, ⟨hzt, hzb, hzu⟩, rfl⟩
                    have hzp : projVert z ∈ t := hpu_t ▸ Finset.mem_image_of_mem projVert hzu
                    rw [ht_eq] at hzp
                    rcases Finset.mem_insert.mp hzp with hza | hzs
                    · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
                      · exact absurd h hzb
                      · exact absurd h hzt
                    · exact hzs
                  · intro his
                    rcases Finset.mem_image.mp (hpu_t.symm ▸ hst.le his) with ⟨z, hzu, hzi⟩
                    refine ⟨z, ⟨fun h => hanots (by rw [← projVert_top a, ← h, hzi]; exact his),
                      fun h => hanots (by rw [← projVert_bot a, ← h, hzi]; exact his), hzu⟩, hzi⟩
                have hle : s.card ≤ τ.card := hτ_proj ▸ Finset.card_image_le
                have hτc : τ.card = (u.erase (bot a)).card - 1 := Finset.card_erase_of_mem hta_er
                have hpos1 : 1 ≤ u.card := Finset.card_pos.mpr ⟨bot a, hba⟩
                have hpos2 : 1 ≤ (u.erase (bot a)).card := Finset.card_pos.mpr ⟨top a, hta_er⟩
                omega
              have hba_not : bot a ∉ ηtop := fun h => by
                rcases Finset.mem_insert.mp h with h' | h'
                · exact bot_ne_top a a h'
                · exact hnot_star.1 h'
              have hτsc : τstar.card = s.card + 2 := by
                rw [Finset.card_insert_of_notMem hba_not, Finset.card_insert_of_notMem hnot_star.2, hσstar_card]
              exact Finset.eq_of_subset_of_card_le hsub (by omega)
            · -- `bot a ∈ u`, `top a ∉ u`: let `τ = u.erase (bot a)` (`proj τ = s`)
              let τ := u.erase (bot a)
              have hτ_proj : proj τ = s := by
                ext i; simp only [proj, τ, Finset.mem_image, Finset.mem_erase]
                constructor
                · rintro ⟨z, ⟨hzne, hzu⟩, rfl⟩
                  have hzp : projVert z ∈ t := hpu_t ▸ Finset.mem_image_of_mem projVert hzu
                  rw [ht_eq] at hzp
                  rcases Finset.mem_insert.mp hzp with hza | hzs
                  · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
                    · exact absurd h hzne
                    · exact absurd (h ▸ hzu) hta
                  · exact hzs
                · intro his
                  rcases Finset.mem_image.mp (hpu_t.symm ▸ hst.le his) with ⟨z, hzu, hzi⟩
                  refine ⟨z, ⟨fun h => hanots (by rw [← projVert_bot a, ← h, hzi]; exact his), hzu⟩, hzi⟩
              have hτ_K : τ ∈ (prismComplex K).faces :=
                ⟨hτ_proj ▸ hsK, fun i j hi hj =>
                  huK.2 i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)⟩
              have hpair_τ : pair τ = u := by
                have hcond : ¬ ∃ w ∈ s, w < a ∧ top w ∈ τ := by
                  rintro ⟨w, _, hwa, htw⟩
                  exact not_le_of_gt hwa (huK.2 a w hba (Finset.mem_of_mem_erase htw))
                simp only [pair, if_neg hcond, τ, Finset.insert_erase hba]
              by_cases hτs : τ = σstar
              · right; right; right; left
                rw [← Finset.insert_erase hba, show u.erase (bot a) = τ from rfl, hτs]
              · exfalso
                by_cases hτc : τ.card = s.card + 1
                · have hτB1 : τ ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ_K, hτ_proj, hτc⟩
                  exact (hC₁ ▸ huC1).2 (Or.inr (Finset.mem_image.mpr ⟨τ, hτB1, hpair_τ⟩))
                · have hτC1 : τ ∈ C₁.faces := by
                    rw [hC₁]
                    refine ⟨hτ_K, ?_⟩
                    rintro (h1 | h2)
                    · exact hτc (Finset.mem_filter.mp h1).2.2.2
                    · rcases Finset.mem_image.mp h2 with ⟨τ', hτ'B1, hτ'eq⟩
                      have hp := hproj_pair τ' (Finset.mem_filter.mp hτ'B1).2.2.1
                      rw [hτ'eq, hτ_proj] at hp; exact hst.ne hp
                  have hτB2 : τ ∈ B₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτC1, hτ_proj, hτs⟩
                  exact (hC₂ ▸ huC2).2 (Or.inr (Finset.mem_image.mpr ⟨τ, hτB2, hpair_τ⟩))
          · -- `bot a ∉ u`, so `top a ∈ u`: symmetric with `τ = u.erase (top a)`
            have hta : top a ∈ u := hmem_a.resolve_left hba
            let τ := u.erase (top a)
            have hτ_proj : proj τ = s := by
              ext i; simp only [proj, τ, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨z, ⟨hzne, hzu⟩, rfl⟩
                have hzp : projVert z ∈ t := hpu_t ▸ Finset.mem_image_of_mem projVert hzu
                rw [ht_eq] at hzp
                rcases Finset.mem_insert.mp hzp with hza | hzs
                · rcases eq_bot_or_top z with h | h <;> rw [hza] at h
                  · exact absurd (h ▸ hzu) hba
                  · exact absurd h hzne
                · exact hzs
              · intro his
                rcases Finset.mem_image.mp (hpu_t.symm ▸ hst.le his) with ⟨z, hzu, hzi⟩
                refine ⟨z, ⟨fun h => hanots (by rw [← projVert_top a, ← h, hzi]; exact his), hzu⟩, hzi⟩
            have hτ_K : τ ∈ (prismComplex K).faces :=
              ⟨hτ_proj ▸ hsK, fun i j hi hj =>
                huK.2 i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)⟩
            by_cases hτs : τ = σstar
            · right; right; left
              rw [← Finset.insert_erase hta, show u.erase (top a) = τ from rfl, hτs]
            · exfalso
              -- Since `τ ≠ σstar` and every `bot w ∈ τ` satisfies `w < a` (because `top a ∈ u`),
              -- `τ` must contain `top w` for some `w < a`!
              have hcond : ∃ w ∈ s, w < a ∧ top w ∈ τ := by
                by_contra hno
                push_neg at hno
                have hsub : τ ⊆ σstar := by
                  intro z hz
                  have hzs : projVert z ∈ s := hτ_proj ▸ Finset.mem_image_of_mem projVert hz
                  have hzne : projVert z ≠ a := fun h => hanots (h ▸ hzs)
                  rcases eq_bot_or_top z with h | h
                  · have hlt : projVert z < a :=
                      lt_of_le_of_ne (huK.2 (projVert z) a (Finset.mem_of_mem_erase (h ▸ hz)) hta) hzne
                    exact Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem bot (Finset.mem_filter.mpr ⟨hzs, hlt⟩))
                  · have hgt : a < projVert z := by
                      rcases lt_or_gt_of_ne hzne with hlt | hgt
                      · exact absurd (h ▸ hz) (hno (projVert z) hzs hlt)
                      · exact hgt
                    exact Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem top (Finset.mem_filter.mpr ⟨hzs, hgt⟩))
                have hle : s.card ≤ τ.card := hτ_proj ▸ Finset.card_image_le
                exact hτs (Finset.eq_of_subset_of_card_le hsub (by rw [hσstar_card]; exact hle))
              have hpair_τ : pair τ = u := by
                simp only [pair, if_pos hcond, τ, Finset.insert_erase hta]
              by_cases hτc : τ.card = s.card + 1
              · have hτB1 : τ ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ_K, hτ_proj, hτc⟩
                exact (hC₁ ▸ huC1).2 (Or.inr (Finset.mem_image.mpr ⟨τ, hτB1, hpair_τ⟩))
              · have hτC1 : τ ∈ C₁.faces := by
                  rw [hC₁]
                  refine ⟨hτ_K, ?_⟩
                  rintro (h1 | h2)
                  · exact hτc (Finset.mem_filter.mp h1).2.2.2
                  · rcases Finset.mem_image.mp h2 with ⟨τ', hτ'B1, hτ'eq⟩
                    have hp := hproj_pair τ' (Finset.mem_filter.mp hτ'B1).2.2.1
                    rw [hτ'eq, hτ_proj] at hp; exact hst.ne hp
                have hτB2 : τ ∈ B₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτC1, hτ_proj, hτs⟩
                exact (hC₂ ▸ huC2).2 (Or.inr (Finset.mem_image.mpr ⟨τ, hτB2, hpair_τ⟩))
        · -- `proj u ∉ {s, t}`, so `u ∈ (prismComplex L).faces`!
          left
          refine ⟨?_, huK.2⟩
          rw [hLfaces]
          refine ⟨huK.1, fun h => ?_⟩
          rcases Set.mem_insert_iff.mp h with h' | h'
          · exact hpu_s h'
          · exact hpu_t (Set.mem_singleton_iff.mp h')
    · rintro (huL | rfl | rfl | rfl | rfl)
      · have hpuK : proj u ∈ K.faces := (hLfaces ▸ huL.1).1
        have hpu_not : proj u ≠ s ∧ proj u ≠ t := by
          have h := (hLfaces ▸ huL.1).2
          exact ⟨fun heq => h (heq ▸ Set.mem_insert s {t}),
            fun heq => h (by rw [heq]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))⟩
        rw [hC₂, hC₁]
        refine ⟨⟨⟨hpuK, huL.2⟩, ?_⟩, ?_⟩
        · rintro (h1 | h2)
          · exact hpu_not.1 (Finset.mem_filter.mp h1).2.2.1
          · rcases Finset.mem_image.mp h2 with ⟨τ, hτ, rfl⟩
            exact hpu_not.2 (hproj_pair τ (Finset.mem_filter.mp hτ).2.2.1)
        · rintro (h1 | h2)
          · exact hpu_not.1 (Finset.mem_filter.mp h1).2.2.1
          · rcases Finset.mem_image.mp h2 with ⟨τ, hτ, rfl⟩
            exact hpu_not.2 (hproj_pair τ (Finset.mem_filter.mp hτ).2.2.1)
      · have h := hnot_in_B1_im σstar (Or.inl rfl)
        rw [hC₂, hC₁]; exact ⟨⟨⟨hσstar_proj ▸ hsK, hσstar_stair⟩, fun hc => hc.elim h.1 h.2.1⟩, fun hc => hc.elim h.2.2.1 h.2.2.2⟩
      · have h := hnot_in_B1_im ηtop (Or.inr (Or.inl rfl))
        rw [hC₂, hC₁]; exact ⟨⟨⟨hηtop_proj ▸ htK, hηtop_st⟩, fun hc => hc.elim h.1 h.2.1⟩, fun hc => hc.elim h.2.2.1 h.2.2.2⟩
      · have h := hnot_in_B1_im ηbot (Or.inr (Or.inr (Or.inl rfl)))
        rw [hC₂, hC₁]; exact ⟨⟨⟨hηbot_proj ▸ htK, hηbot_st⟩, fun hc => hc.elim h.1 h.2.1⟩, fun hc => hc.elim h.2.2.1 h.2.2.2⟩
      · have h := hnot_in_B1_im τstar (Or.inr (Or.inr (Or.inr rfl)))
        rw [hC₂, hC₁]; exact ⟨⟨⟨hτstar_proj ▸ htK, hτstar_st⟩, fun hc => hc.elim h.1 h.2.1⟩, fun hc => hc.elim h.2.2.1 h.2.2.2⟩
  -- Collapse 3a: `(ηtop, τstar)` in `C₂`
  have hba_not_ηtop : bot a ∉ ηtop := fun h => by
    rcases Finset.mem_insert.mp h with h' | h'
    · exact bot_ne_top a a h'
    · exact hnot_star.1 h'
  have hηtop_uniq : ∀ u ∈ C₂.faces, ηtop ⊂ u → u = τstar := by
    intro u hu hsub
    rcases (hrem_iff u).mp hu with huL | rfl | rfl | rfl | rfl
    · exfalso
      have hpu_sub : t ⊆ proj u := by
        rw [← hηtop_proj]
        exact Finset.image_subset_image hsub.le
      have hpuK : proj u ∈ K.faces := (hLfaces ▸ huL.1).1
      have hpu_ne_t : proj u ≠ t := fun heq =>
        (hLfaces ▸ huL.1).2 (by rw [heq]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))
      exact hpu_ne_t (huniq_t (proj u) hpuK (lt_of_lt_of_le hst hpu_sub))
    · exact absurd (Finset.card_lt_card hsub) (by rw [Finset.card_insert_of_notMem hnot_star.2]; omega)
    · exact absurd rfl hsub.ne
    · have hta : top a ∈ ηbot := hsub.le (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hta with h' | h'
      · exact absurd h'.symm (bot_ne_top a a)
      · exact absurd h' hnot_star.2
    · rfl
  obtain ⟨C₃, hstep3, hC₃⟩ := exists_collapse C₂
    ((hrem_iff ηtop).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((hrem_iff τstar).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    (Finset.ssubset_insert hba_not_ηtop)
    (Finset.card_insert_of_notMem hba_not_ηtop)
    hηtop_uniq
  -- Collapse 3b: `(σstar, ηbot)` in `C₃`
  have hσstar_C3 : σstar ∈ C₃.faces := by
    rw [hC₃]
    refine ⟨(hrem_iff σstar).mpr (Or.inr (Or.inl rfl)), fun h => ?_⟩
    rcases Set.mem_insert_iff.mp h with h' | h'
    · exact absurd (h' ▸ Finset.mem_insert_self (top a) σstar) hnot_star.2
    · exact absurd ((Set.mem_singleton_iff.mp h') ▸ Finset.mem_insert_self (bot a) ηtop) hnot_star.1
  have hηbot_C3 : ηbot ∈ C₃.faces := by
    rw [hC₃]
    refine ⟨(hrem_iff ηbot).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun h => ?_⟩
    rcases Set.mem_insert_iff.mp h with h' | h'
    · have hba : bot a ∈ ηtop := h' ▸ Finset.mem_insert_self (bot a) σstar
      exact hba_not_ηtop hba
    · have hta : top a ∈ ηbot := (Set.mem_singleton_iff.mp h') ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hta with h'' | h''
      · exact bot_ne_top a a h''.symm
      · exact hnot_star.2 h''
  have hσstar_uniq : ∀ u ∈ C₃.faces, σstar ⊂ u → u = ηbot := by
    intro u hu hsub
    have huC2 : u ∈ C₂.faces := (hC₃ ▸ hu).1
    have hnot_3 : u ≠ ηtop ∧ u ≠ τstar := by
      have h := (hC₃ ▸ hu).2
      exact ⟨fun heq => h (heq ▸ Set.mem_insert ηtop {τstar}),
        fun heq => h (by rw [heq]; exact Set.mem_insert_of_mem ηtop (Set.mem_singleton τstar))⟩
    rcases (hrem_iff u).mp huC2 with huL | rfl | rfl | rfl | rfl
    · exfalso
      have hpu_sub : s ⊆ proj u := hσstar_proj ▸ Finset.image_subset_image hsub.le
      have hpuK : proj u ∈ K.faces := (hLfaces ▸ huL.1).1
      have hpu_ne_s : proj u ≠ s := fun heq => (hLfaces ▸ huL.1).2 (heq ▸ Set.mem_insert s {t})
      have hpu_ne_t : proj u ≠ t := fun heq =>
        (hLfaces ▸ huL.1).2 (by rw [heq]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))
      exact hpu_ne_t (huniq_t (proj u) hpuK (lt_of_le_of_ne hpu_sub hpu_ne_s.symm))
    · exact absurd rfl hsub.ne
    · exact absurd rfl hnot_3.1
    · rfl
    · exact absurd rfl hnot_3.2
  obtain ⟨C₄, hstep4, hC₄⟩ := exists_collapse C₃ hσstar_C3 hηbot_C3
    (Finset.ssubset_insert hnot_star.1)
    (Finset.card_insert_of_notMem hnot_star.1)
    hσstar_uniq
  -- Show `C₄ = prismComplex L`!
  have hC₄_eq : C₄ = prismComplex L := by
    cases C₄ with | mk faces4 hrel4 =>
    congr 1
    change faces4 = (prismComplex L).faces
    rw [show faces4 = C₃.faces \ {σstar, ηbot} from hC₄, hC₃]
    ext u
    simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, hrem_iff]
    constructor
    · rintro ⟨⟨huL | rfl | rfl | rfl | rfl, h1⟩, h2⟩
      · exact huL
      · exact absurd (Or.inl rfl) h2
      · exact absurd (Or.inl rfl) h1
      · exact absurd (Or.inr rfl) h2
      · exact absurd (Or.inr rfl) h1
    · intro huL
      have hpu_not : proj u ≠ s ∧ proj u ≠ t := by
        have h := (hLfaces ▸ huL.1).2
        exact ⟨fun heq => h (heq ▸ Set.mem_insert s {t}),
          fun heq => h (by rw [heq]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))⟩
      refine ⟨⟨Or.inl huL, ?_⟩, ?_⟩
      · rintro (rfl | rfl)
        · exact hpu_not.2 hηtop_proj
        · exact hpu_not.2 hτstar_proj
      · rintro (rfl | rfl)
        · exact hpu_not.1 hσstar_proj
        · exact hpu_not.2 hηbot_proj
  rw [← hC₄_eq]
  exact ((hcol1.trans hcol2).tail hstep3).tail hstep4

/-- Base case: `prismComplex` of a single vertex `{{v₀}}` collapses to `{{bot v₀}}` in one step. -/
private lemma prism_collapse_point {n : ℕ} (P₀ : Complex n) (v₀ : Fin n) (hP₀ : P₀.faces = {{v₀}}) :
    ∃ P : Complex (2 * n),
      Relation.ReflTransGen ElementaryCollapse (prismComplex P₀) P ∧ P.faces = {{bot v₀}} := by
  have hfaces : (prismComplex P₀).faces = {{bot v₀}, {top v₀}, {bot v₀, top v₀}} := by
    ext σ
    simp only [prismComplex, hP₀, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hproj, _⟩
      have hsub : σ ⊆ {bot v₀, top v₀} := fun u hu => by
        have hp : projVert u = v₀ := Finset.mem_singleton.mp (hproj ▸ Finset.mem_image_of_mem projVert hu)
        rcases eq_bot_or_top u with h | h <;> rw [hp] at h
        · rw [h]; exact Finset.mem_insert_self _ _
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      by_cases hb : bot v₀ ∈ σ <;> by_cases ht : top v₀ ∈ σ
      · right; right
        refine Finset.Subset.antisymm hsub (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr ht))
      · left
        refine Finset.Subset.antisymm (fun u hu => ?_) (Finset.singleton_subset_iff.mpr hb)
        rcases Finset.mem_insert.mp (hsub hu) with rfl | h'
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp h' ▸ hu) ht
      · right; left
        refine Finset.Subset.antisymm (fun u hu => ?_) (Finset.singleton_subset_iff.mpr ht)
        rcases Finset.mem_insert.mp (hsub hu) with rfl | h'
        · exact absurd hu hb
        · exact h'
      · exfalso
        have hne : ({v₀} : Finset (Fin n)).Nonempty := Finset.singleton_nonempty v₀
        rw [← hproj] at hne
        rcases hne with ⟨i, hi⟩
        rcases Finset.mem_image.mp hi with ⟨u, hu, _⟩
        rcases Finset.mem_insert.mp (hsub hu) with rfl | h'
        · exact hb hu
        · exact ht (Finset.mem_singleton.mp h' ▸ hu)
    · rintro (rfl | rfl | rfl)
      · refine ⟨by simp [proj, projVert_bot], fun i j hi hj => ?_⟩
        exact absurd (Finset.mem_singleton.mp hj).symm (bot_ne_top v₀ j)
      · refine ⟨by simp [proj, projVert_top], fun i j hi hj => ?_⟩
        exact absurd (Finset.mem_singleton.mp hi) (bot_ne_top i v₀)
      · refine ⟨by simp [proj, projVert_bot, projVert_top], fun i j hi hj => ?_⟩
        have hi' : i = v₀ := by
          rcases Finset.mem_insert.mp hi with h | h
          · exact bot_inj h
          · exact absurd (Finset.mem_singleton.mp h) (bot_ne_top i v₀)
        have hj' : j = v₀ := by
          rcases Finset.mem_insert.mp hj with h | h
          · exact absurd h.symm (bot_ne_top v₀ j)
          · exact top_inj (Finset.mem_singleton.mp h)
        rw [hi', hj']
  have hssub : ({top v₀} : Finset (Fin (2 * n))) ⊂ {bot v₀, top v₀} :=
    Finset.ssubset_insert (Finset.notMem_singleton.mpr (bot_ne_top v₀ v₀))
  have hcard : ({bot v₀, top v₀} : Finset (Fin (2 * n))).card = ({top v₀} : Finset _).card + 1 := by
    rw [Finset.card_pair (bot_ne_top v₀ v₀), Finset.card_singleton]
  have huniq : ∀ u ∈ (prismComplex P₀).faces, ({top v₀} : Finset (Fin (2 * n))) ⊂ u →
      u = {bot v₀, top v₀} := by
    intro u hu hsub
    rw [hfaces] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton.mp (hsub.le (Finset.mem_singleton_self _))).symm (bot_ne_top v₀ v₀)
    · exact absurd rfl hsub.ne
    · rfl
  obtain ⟨P, hstep, hPfaces⟩ := exists_collapse (prismComplex P₀)
    (hfaces ▸ Or.inr (Or.inl rfl)) (hfaces ▸ Or.inr (Or.inr rfl)) hssub hcard huniq
  refine ⟨P, Relation.ReflTransGen.single hstep, ?_⟩
  rw [hPfaces, hfaces]
  ext u
  simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hnot⟩
    · rfl
    · exact absurd (Or.inl rfl) hnot
    · exact absurd (Or.inr rfl) hnot
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro (h | h)
    · exact bot_ne_top v₀ v₀ (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self _))
    · have : top v₀ ∈ ({bot v₀} : Finset (Fin (2 * n))) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact bot_ne_top v₀ v₀ (Finset.mem_singleton.mp this).symm

end ZeemanPrism

theorem OMA.solution : OMA.R_wp_zeeman_conjecture_R1.H1 := by
  intro n K hn _ _ _ ⟨P₀, v₀, hcol, hP₀⟩
  have hn0 : 0 < n := by omega
  let L := ZeemanPrism.prismComplex K
  -- Build the homeomorphism `realization L ≃ₜ prism K`
  let e : ↥(OMA.S_wp_zeeman_conjecture.realization L) ≃ₜ ↥(OMA.S_wp_zeeman_conjecture.prism K) :=
    { toFun := fun x => ⟨ZeemanPrism.phiLin n x.1, ZeemanPrism.phiLin_mem_prism x.2⟩
      invFun := fun y => ⟨ZeemanPrism.psiMap n y.1, ZeemanPrism.psiMap_mem_realization hn0 y.2⟩
      left_inv := fun x => Subtype.ext (ZeemanPrism.psi_phi_eq x.2)
      right_inv := fun y => Subtype.ext (ZeemanPrism.phi_psi_eq hn0 y.2)
      continuous_toFun := ((ZeemanPrism.phiLin n).continuous_of_finiteDimensional.comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((ZeemanPrism.psiMap_continuous n).comp
        continuous_subtype_val).subtype_mk _ }
  -- Lift the collapse `K →* P₀` to `L →* P`
  have hlift_gen : ∀ {A B : OMA.S_wp_zeeman_conjecture.Complex n},
      Relation.ReflTransGen OMA.S_wp_zeeman_conjecture.ElementaryCollapse A B →
      Relation.ReflTransGen OMA.S_wp_zeeman_conjecture.ElementaryCollapse
        (ZeemanPrism.prismComplex A) (ZeemanPrism.prismComplex B) := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.trans (ZeemanPrism.prism_collapse_step hstep)
  have hlift := hlift_gen hcol
  obtain ⟨P, hPcol, hPfaces⟩ := ZeemanPrism.prism_collapse_point P₀ v₀ hP₀
  exact ⟨2 * n, L, P, e, ZeemanPrism.bot v₀,
    ZeemanPrism.piecewiseAffine_phi K,
    ZeemanPrism.piecewiseAffine_psi hn0 K,
    hlift.trans hPcol, hPfaces⟩
