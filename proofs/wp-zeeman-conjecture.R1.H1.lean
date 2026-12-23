import OMAReductions.R_wp_zeeman_conjecture_R1

-- Step wp-zeeman-conjecture.R1.H1: hypothesis H1 of reduction wp-zeeman-conjecture.R1
-- Credit: @rongou

/-!
Proof of Zeeman's 1964 theorem for collapsible simplicial complexes (wp-zeeman-conjecture.R1.H1):
if K is a finite simplicial complex collapsing to a single vertex, then the standard staircase
prism triangulation prismComplex K of |K| x [0, 1] is piecewise-affinely homeomorphic to prism K
and collapses to a single vertex.
-/

namespace OMA.ZeemanProof

open OMA.S_wp_zeeman_conjecture
open scoped Classical

/-! ### Part 1: Vertices of the prism triangulation and prismComplex -/

private abbrev bot {n : ℕ} (i : Fin n) : Fin (n + n) := Fin.castAdd n i
private abbrev top {n : ℕ} (i : Fin n) : Fin (n + n) := Fin.natAdd n i

private def proj {n : ℕ} (p : Fin (n + n)) : Fin n :=
  if h : p.val < n then ⟨p.val, h⟩ else ⟨p.val - n, by omega⟩

private lemma proj_bot {n : ℕ} (i : Fin n) : proj (bot i) = i := by
  ext
  simp [proj, bot, i.isLt]

private lemma proj_top {n : ℕ} (i : Fin n) : proj (top i) = i := by
  ext
  simp [proj, top]

private lemma bot_ne_top {n : ℕ} (i j : Fin n) : bot i ≠ top j := by
  intro h
  have hv := congrArg Fin.val h
  simp [bot, top] at hv
  omega

private lemma top_ne_bot {n : ℕ} (i j : Fin n) : top i ≠ bot j :=
  (bot_ne_top j i).symm

private lemma bot_inj {n : ℕ} : Function.Injective (@bot n) :=
  Fin.castAdd_injective n n

private lemma top_inj {n : ℕ} : Function.Injective (@top n) :=
  Fin.natAdd_injective n n

private lemma eq_bot_or_top {n : ℕ} (p : Fin (n + n)) :
    p = bot (proj p) ∨ p = top (proj p) := by
  by_cases h : p.val < n
  · left
    ext
    simp [bot, proj, h]
  · right
    ext
    simp [top, proj, h]
    omega

private lemma exists_bot_or_top {n : ℕ} (p : Fin (n + n)) :
    (∃ i : Fin n, p = bot i) ∨ (∃ i : Fin n, p = top i) := by
  rcases eq_bot_or_top p with h | h
  · exact Or.inl ⟨proj p, h⟩
  · exact Or.inr ⟨proj p, h⟩

/-- A subset of Fin n x {0, 1} is a chain in the product partial order iff no top vertex
strictly precedes a bottom vertex. -/
private def IsChain {n : ℕ} (τ : Finset (Fin (n + n))) : Prop :=
  ∀ i j : Fin n, top i ∈ τ → bot j ∈ τ → j ≤ i

private lemma isChain_subset {n : ℕ} {σ τ : Finset (Fin (n + n))}
    (hsub : σ ⊆ τ) (h : IsChain τ) : IsChain σ :=
  fun i j hi hj => h i j (hsub hi) (hsub hj)

/-- Standard staircase (product-order) triangulation of K x I on Fin (n + n). -/
private def prismComplex {n : ℕ} (K : Complex n) : Complex (n + n) where
  faces := {τ : Finset (Fin (n + n)) | τ.Nonempty ∧ IsChain τ ∧ τ.image proj ∈ K.faces}
  isRelLowerSet_faces := by
    intro τ hτ
    refine ⟨hτ.1, fun σ hστ hσne => ?_⟩
    refine ⟨hσne, isChain_subset hστ hτ.2.1, ?_⟩
    exact (K.isRelLowerSet_faces hτ.2.2).2 (Finset.image_subset_image hστ) (hσne.image proj)

/-! ### Part 2: Homeomorphism and PiecewiseAffine maps between realization L and prism K -/

/-- Global linear projection from Coordinates (n + n) to Coordinates n x R. -/
private def phiLin (n : ℕ) : Coordinates (n + n) →ₗ[ℝ] Coordinates n × ℝ where
  toFun x := (fun i => x (bot i) + x (top i), ∑ i : Fin n, x (top i))
  map_add' x y := by
    ext i
    · simp only [Pi.add_apply, Prod.fst_add]; ring
    · simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, RingHom.id_apply]; ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

private def phiAff (n : ℕ) : Coordinates (n + n) →ᵃ[ℝ] Coordinates n × ℝ :=
  (phiLin n).toAffineMap

private lemma continuous_phiLin (n : ℕ) : Continuous (phiLin n) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (continuous_apply (bot i)).add (continuous_apply (top i))
  · exact continuous_finsetSum _ fun i _ => continuous_apply (top i)

private def prefSum {n : ℕ} (m : ℕ) (y : Coordinates n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), y j

private lemma prefSum_zero {n : ℕ} (y : Coordinates n) : prefSum 0 y = 0 := by
  simp [prefSum]

private lemma prefSum_succ {n : ℕ} (i : Fin n) (y : Coordinates n) :
    prefSum (i.val + 1) y = prefSum i.val y + y i := by
  unfold prefSum
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
        omega
    · rintro (rfl | h) <;> omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private lemma prefSum_self {n : ℕ} (y : Coordinates n) : prefSum n y = ∑ j : Fin n, y j := by
  unfold prefSum
  congr 1
  ext j
  simp

private lemma prefSum_mono {n : ℕ} {y : Coordinates n} (hy : ∀ j, 0 ≤ y j)
    {a b : ℕ} (hab : a ≤ b) : prefSum a y ≤ prefSum b y := by
  unfold prefSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · intro j _ _
    exact hy j

private lemma continuous_prefSum {n : ℕ} (m : ℕ) : Continuous (@prefSum n m) :=
  continuous_finsetSum _ fun j _ => continuous_apply j

private lemma sum_diff_fin {n : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin n, (f (i.val + 1) - f i.val)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Explicit piecewise-linear inverse of phiLin on prism K. -/
private def psiFun {n : ℕ} (z : Coordinates n × ℝ) : Coordinates (n + n) :=
  fun p =>
    if p.val < n then
      min (prefSum (p.val + 1) z.1) (1 - z.2) - min (prefSum p.val z.1) (1 - z.2)
    else
      max (prefSum (p.val - n + 1) z.1) (1 - z.2) - max (prefSum (p.val - n) z.1) (1 - z.2)

private lemma psiFun_bot {n : ℕ} (z : Coordinates n × ℝ) (i : Fin n) :
    psiFun z (bot i) =
      min (prefSum (i.val + 1) z.1) (1 - z.2) - min (prefSum i.val z.1) (1 - z.2) := by
  simp [psiFun, bot, i.isLt]

private lemma psiFun_top {n : ℕ} (z : Coordinates n × ℝ) (i : Fin n) :
    psiFun z (top i) =
      max (prefSum (i.val + 1) z.1) (1 - z.2) - max (prefSum i.val z.1) (1 - z.2) := by
  simp [psiFun, top]

private lemma continuous_psiFun {n : ℕ} : Continuous (@psiFun n) := by
  apply continuous_pi
  intro p
  by_cases h : p.val < n
  · have heq : (fun z : Coordinates n × ℝ => psiFun z p) =
        fun z => min (prefSum (p.val + 1) z.1) (1 - z.2) - min (prefSum p.val z.1) (1 - z.2) := by
      funext z; simp [psiFun, h]
    rw [heq]
    exact ((continuous_prefSum (p.val + 1)).comp continuous_fst |>.min
      (continuous_const.sub continuous_snd)).sub
      ((continuous_prefSum p.val).comp continuous_fst |>.min
      (continuous_const.sub continuous_snd))
  · have heq : (fun z : Coordinates n × ℝ => psiFun z p) =
        fun z => max (prefSum (p.val - n + 1) z.1) (1 - z.2) -
          max (prefSum (p.val - n) z.1) (1 - z.2) := by
      funext z; simp [psiFun, h]
    rw [heq]
    exact ((continuous_prefSum (p.val - n + 1)).comp continuous_fst |>.max
      (continuous_const.sub continuous_snd)).sub
      ((continuous_prefSum (p.val - n)).comp continuous_fst |>.max
      (continuous_const.sub continuous_snd))

private lemma phiLin_mem_prism {n : ℕ} {K : Complex n} {x : Coordinates (n + n)}
    (hx : x ∈ realization (prismComplex K)) : phiLin n x ∈ prism K := by
  rcases hx with ⟨⟨hx_nonneg, hx_sum⟩, τ, hτ, hsupp⟩
  have hsum_add : (∑ i : Fin n, x (bot i)) + (∑ i : Fin n, x (top i)) = 1 := by
    rw [← Fin.sum_univ_add]
    exact hx_sum
  refine ⟨⟨⟨?_, ?_⟩, τ.image proj, hτ.2.2, ?_⟩, ?_, ?_⟩
  · intro i
    exact add_nonneg (hx_nonneg (bot i)) (hx_nonneg (top i))
  · change ∑ i : Fin n, (x (bot i) + x (top i)) = 1
    rw [Finset.sum_add_distrib]
    exact hsum_add
  · intro i hi
    have hbot : bot i ∉ τ := fun hb => hi (Finset.mem_image.mpr ⟨bot i, hb, proj_bot i⟩)
    have htop : top i ∉ τ := fun ht => hi (Finset.mem_image.mpr ⟨top i, ht, proj_top i⟩)
    change x (bot i) + x (top i) = 0
    rw [hsupp _ hbot, hsupp _ htop, add_zero]
  · change 0 ≤ ∑ i : Fin n, x (top i)
    exact Finset.sum_nonneg fun i _ => hx_nonneg (top i)
  · have hbot_nonneg : 0 ≤ ∑ i : Fin n, x (bot i) :=
      Finset.sum_nonneg fun i _ => hx_nonneg (bot i)
    change ∑ i : Fin n, x (top i) ≤ 1
    linarith

private lemma psiFun_bot_add_top {n : ℕ} (z : Coordinates n × ℝ) (i : Fin n) :
    psiFun z (bot i) + psiFun z (top i) = z.1 i := by
  rw [psiFun_bot, psiFun_top]
  have h1 := min_add_max (prefSum (i.val + 1) z.1) (1 - z.2)
  have h0 := min_add_max (prefSum i.val z.1) (1 - z.2)
  have hs := prefSum_succ i z.1
  linarith

private lemma psiFun_mem_realization {n : ℕ} {K : Complex n} {z : Coordinates n × ℝ}
    (hz : z ∈ prism K) : psiFun z ∈ realization (prismComplex K) := by
  rcases hz with ⟨⟨⟨hy_nonneg, hy_sum⟩, s, hsK, hsupp⟩, ht0, ht1⟩
  have hu0 : 0 ≤ 1 - z.2 := by linarith
  have hu1 : 1 - z.2 ≤ 1 := by linarith
  have hnonneg : ∀ p : Fin (n + n), 0 ≤ psiFun z p := by
    intro p
    rcases exists_bot_or_top p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [psiFun_bot]
      have hm : prefSum i.val z.1 ≤ prefSum (i.val + 1) z.1 :=
        prefSum_mono hy_nonneg (Nat.le_succ _)
      exact sub_nonneg.mpr (min_le_min_right (1 - z.2) hm)
    · rw [psiFun_top]
      have hm : prefSum i.val z.1 ≤ prefSum (i.val + 1) z.1 :=
        prefSum_mono hy_nonneg (Nat.le_succ _)
      exact sub_nonneg.mpr (max_le_max_right (1 - z.2) hm)
  have hsum_bot : ∑ i : Fin n, psiFun z (bot i) = 1 - z.2 := by
    have h1 : (∑ i : Fin n, psiFun z (bot i)) =
        ∑ i : Fin n, (min (prefSum (i.val + 1) z.1) (1 - z.2) - min (prefSum i.val z.1) (1 - z.2)) :=
      Finset.sum_congr rfl fun i _ => psiFun_bot z i
    rw [h1, sum_diff_fin (fun m => min (prefSum m z.1) (1 - z.2)),
      prefSum_self, hy_sum, prefSum_zero, min_eq_right hu1, min_eq_left hu0, sub_zero]
  have hsum_top : ∑ i : Fin n, psiFun z (top i) = z.2 := by
    have h1 : (∑ i : Fin n, psiFun z (top i)) =
        ∑ i : Fin n, (max (prefSum (i.val + 1) z.1) (1 - z.2) - max (prefSum i.val z.1) (1 - z.2)) :=
      Finset.sum_congr rfl fun i _ => psiFun_top z i
    rw [h1, sum_diff_fin (fun m => max (prefSum m z.1) (1 - z.2)),
      prefSum_self, hy_sum, prefSum_zero, max_eq_left hu1, max_eq_right hu0]
    ring
  have hsum : ∑ p : Fin (n + n), psiFun z p = 1 := by
    rw [Fin.sum_univ_add, hsum_bot, hsum_top]
    ring
  let τ : Finset (Fin (n + n)) := Finset.univ.filter (fun p => psiFun z p ≠ 0)
  have hτ_ne : τ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ p : Fin (n + n), psiFun z p = 0 := by
      intro p
      by_contra hne
      have hp : p ∈ τ := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
      rw [hemp] at hp
      exact Finset.notMem_empty p hp
    have : ∑ p : Fin (n + n), psiFun z p = 0 := Finset.sum_eq_zero fun p _ => hall0 p
    linarith
  have hτ_chain : IsChain τ := by
    intro i j hi hj
    have htop_pos : 0 < psiFun z (top i) :=
      lt_of_le_of_ne (hnonneg (top i)) (Ne.symm (Finset.mem_filter.mp hi).2)
    have hbot_pos : 0 < psiFun z (bot j) :=
      lt_of_le_of_ne (hnonneg (bot j)) (Ne.symm (Finset.mem_filter.mp hj).2)
    rw [psiFun_top] at htop_pos
    rw [psiFun_bot] at hbot_pos
    have hlt1 : 1 - z.2 < prefSum (i.val + 1) z.1 := by
      by_contra hle
      push Not at hle
      have hle0 : prefSum i.val z.1 ≤ 1 - z.2 :=
        (prefSum_mono hy_nonneg (Nat.le_succ _)).trans hle
      rw [max_eq_right hle, max_eq_right hle0, sub_self] at htop_pos
      exact lt_irrefl _ htop_pos
    have hlt2 : prefSum j.val z.1 < 1 - z.2 := by
      by_contra hle
      push Not at hle
      have hle1 : 1 - z.2 ≤ prefSum (j.val + 1) z.1 :=
        hle.trans (prefSum_mono hy_nonneg (Nat.le_succ _))
      rw [min_eq_right hle1, min_eq_right hle, sub_self] at hbot_pos
      exact lt_irrefl _ hbot_pos
    by_contra hnotle
    have hij : i.val + 1 ≤ j.val := by
      have : i < j := lt_of_not_ge hnotle
      exact this
    have hmono : prefSum (i.val + 1) z.1 ≤ prefSum j.val z.1 := prefSum_mono hy_nonneg hij
    linarith
  have hτ_proj_sub : τ.image proj ⊆ s := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨p, hpτ, rfl⟩
    have hp_ne : psiFun z p ≠ 0 := (Finset.mem_filter.mp hpτ).2
    by_contra hns
    have hy0 : z.1 (proj p) = 0 := hsupp (proj p) hns
    have hsum0 : psiFun z (bot (proj p)) + psiFun z (top (proj p)) = 0 := by
      rw [psiFun_bot_add_top, hy0]
    have hb0 : psiFun z (bot (proj p)) = 0 := by
      have := hnonneg (bot (proj p)); have := hnonneg (top (proj p)); linarith
    have ht0' : psiFun z (top (proj p)) = 0 := by
      have := hnonneg (bot (proj p)); have := hnonneg (top (proj p)); linarith
    rcases eq_bot_or_top p with hp | hp <;> rw [hp] at hp_ne
    · exact hp_ne hb0
    · exact hp_ne ht0'
  have hτ_face : τ ∈ (prismComplex K).faces :=
    ⟨hτ_ne, hτ_chain, (K.isRelLowerSet_faces hsK).2 hτ_proj_sub (hτ_ne.image proj)⟩
  refine ⟨⟨hnonneg, hsum⟩, τ, hτ_face, ?_⟩
  intro p hp
  by_contra hne
  exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)

private lemma phiLin_psiFun {n : ℕ} {K : Complex n} {z : Coordinates n × ℝ}
    (hz : z ∈ prism K) : phiLin n (psiFun z) = z := by
  rcases hz with ⟨⟨⟨_, hy_sum⟩, _, _, _⟩, ht0, ht1⟩
  have hu0 : 0 ≤ 1 - z.2 := by linarith
  have hu1 : 1 - z.2 ≤ 1 := by linarith
  ext i
  · exact psiFun_bot_add_top z i
  · change ∑ i : Fin n, psiFun z (top i) = z.2
    have h1 : (∑ i : Fin n, psiFun z (top i)) =
        ∑ i : Fin n, (max (prefSum (i.val + 1) z.1) (1 - z.2) - max (prefSum i.val z.1) (1 - z.2)) :=
      Finset.sum_congr rfl fun i _ => psiFun_top z i
    rw [h1, sum_diff_fin (fun m => max (prefSum m z.1) (1 - z.2)),
      prefSum_self, hy_sum, prefSum_zero, max_eq_left hu1, max_eq_right hu0]
    ring

private lemma min_prefSum_phiLin {n : ℕ} {K : Complex n} {x : Coordinates (n + n)}
    (hx : x ∈ realization (prismComplex K)) (m : ℕ) :
    min (prefSum m (phiLin n x).1) (1 - (phiLin n x).2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), x (bot j) := by
  rcases hx with ⟨⟨hx_nonneg, hx_sum⟩, τ, hτ, hsupp⟩
  have hu : 1 - (phiLin n x).2 = ∑ j : Fin n, x (bot j) := by
    have hsum_add : (∑ i : Fin n, x (bot i)) + (∑ i : Fin n, x (top i)) = 1 := by
      rw [← Fin.sum_univ_add]; exact hx_sum
    change 1 - ∑ i : Fin n, x (top i) = ∑ j : Fin n, x (bot j)
    linarith
  rw [hu]
  apply le_antisymm
  · by_cases hex : ∃ i : Fin n, i.val < m ∧ x (top i) ≠ 0
    · rcases hex with ⟨i, him, hxi⟩
      have htop_mem : top i ∈ τ := by
        by_contra hnt
        exact hxi (hsupp _ hnt)
      have hbot_eq : ∑ j : Fin n, x (bot j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), x (bot j) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hjnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
        have hbot_not : bot j ∉ τ := by
          intro hbj
          have hle : j ≤ i := hτ.2.1 i j htop_mem hbj
          have : j.val ≤ i.val := hle
          omega
        exact hsupp _ hbot_not
      rw [hbot_eq]
      exact min_le_right _ _
    · push Not at hex
      have hpref_eq : prefSum m (phiLin n x).1 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), x (bot j) := by
        unfold prefSum
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j.val < m := (Finset.mem_filter.mp hj).2
        change x (bot j) + x (top j) = x (bot j)
        rw [hex j hjm, add_zero]
      rw [hpref_eq]
      exact min_le_left _ _
  · apply le_min
    · unfold prefSum
      apply Finset.sum_le_sum
      intro j _
      change x (bot j) ≤ x (bot j) + x (top j)
      linarith [hx_nonneg (top j)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j _ _
      exact hx_nonneg (bot j)

private lemma psiFun_phiLin {n : ℕ} {K : Complex n} {x : Coordinates (n + n)}
    (hx : x ∈ realization (prismComplex K)) : psiFun (phiLin n x) = x := by
  funext p
  have hbot : ∀ i : Fin n, psiFun (phiLin n x) (bot i) = x (bot i) := by
    intro i
    rw [psiFun_bot, min_prefSum_phiLin hx (i.val + 1), min_prefSum_phiLin hx i.val]
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
          omega
      · rintro (rfl | h) <;> omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
    rw [hfilt, Finset.sum_insert hnotmem]
    ring
  rcases exists_bot_or_top p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hbot i
  · have hsum := psiFun_bot_add_top (phiLin n x) i
    have hb := hbot i
    have hphi : (phiLin n x).1 i = x (bot i) + x (top i) := rfl
    linarith

/-- Explicit homeomorphism between realization (prismComplex K) and prism K. -/
private def prismHomeomorph {n : ℕ} (K : Complex n) :
    ↥(realization (prismComplex K)) ≃ₜ ↥(prism K) where
  toFun x := ⟨phiLin n x.val, phiLin_mem_prism x.property⟩
  invFun z := ⟨psiFun z.val, psiFun_mem_realization z.property⟩
  left_inv x := Subtype.ext (psiFun_phiLin x.property)
  right_inv z := Subtype.ext (phiLin_psiFun z.property)
  continuous_toFun := ((continuous_phiLin n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_psiFun.comp continuous_subtype_val).subtype_mk _

/-! ### Part 2b: PiecewiseAffine in both directions -/

private def stdVert {m : ℕ} (p : Fin m) : Coordinates m := Pi.single p (1 : ℝ)

private lemma convexHull_face {m : ℕ} (τ : Finset (Fin m)) :
    convexHull ℝ ((τ.image stdVert : Finset (Coordinates m)) : Set (Coordinates m)) =
      {x ∈ stdSimplex ℝ (Fin m) | ∀ p, p ∉ τ → x p = 0} := by
  set S : Set (Coordinates m) := {x ∈ stdSimplex ℝ (Fin m) | ∀ p, p ∉ τ → x p = 0}
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨p, hpτ, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro q
        by_cases hqp : q = p <;> simp [stdVert, hqp]
      · simp [stdVert]
      · intro q hq
        have hne : q ≠ p := fun h => hq (h ▸ hpτ)
        simp [stdVert, hne]
    · intro x hx y hy a b ha hb hab
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro q
        exact add_nonneg (mul_nonneg ha (hx.1.1 q)) (mul_nonneg hb (hy.1.1 q))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.1.2, hy.1.2, mul_one, hab]
      · intro q hq
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2 q hq, hy.2 q hq,
          mul_zero, add_zero]
  · intro x hx
    rcases hx with ⟨⟨hx_nonneg, hx_sum⟩, hsupp⟩
    have hsumτ : ∑ p ∈ τ, x p = 1 := by
      rw [← hx_sum]
      exact Finset.sum_subset (Finset.subset_univ τ) fun p _ hp => hsupp p hp
    have hx_eq : x = ∑ p ∈ τ, x p • stdVert p := by
      funext q
      rw [Finset.sum_apply]
      by_cases hq : q ∈ τ
      · rw [Finset.sum_eq_single q]
        · simp [stdVert]
        · intro p _ hpq
          simp [stdVert, hpq.symm]
        · intro hq'; exact absurd hq hq'
      · rw [hsupp q hq]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        have hqp : q ≠ p := fun h => hq (h ▸ hp)
        simp [stdVert, hqp]
    rw [hx_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun p _ => hx_nonneg p) hsumτ fun p hp =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem stdVert hp))

private lemma piecewiseAffine_forward {n : ℕ} (K : Complex n) :
    PiecewiseAffine (realization (prismComplex K)) (fun x => (prismHomeomorph K x).val) := by
  let F := {τ : Finset (Fin (n + n)) // τ ∈ (prismComplex K).faces}
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  refine ⟨Fintype.card F, fun i => (eF.symm i).val.image stdVert, fun _ => phiAff n, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, convexHull_face]
    constructor
    · rintro ⟨i, hx_simp, hx_supp⟩
      exact ⟨hx_simp, (eF.symm i).val, (eF.symm i).property, hx_supp⟩
    · rintro ⟨hx_simp, τ, hτ, hx_supp⟩
      exact ⟨eF ⟨τ, hτ⟩, by simpa using hx_simp, by simpa using hx_supp⟩
  · intro _ _ _
    rfl

/-- Splitting index k_τ for a chain τ in Fin (n + n) when 0 < n. -/
private def splitIdx {n : ℕ} (hn : 0 < n) (τ : Finset (Fin (n + n))) : Fin n :=
  let B := Finset.univ.filter (fun i : Fin n => bot i ∈ τ)
  if hB : B.Nonempty then B.max' hB else ⟨0, hn⟩

private lemma splitIdx_ge_of_bot {n : ℕ} (hn : 0 < n) {τ : Finset (Fin (n + n))}
    {i : Fin n} (hi : bot i ∈ τ) : i ≤ splitIdx hn τ := by
  unfold splitIdx
  set B := Finset.univ.filter (fun j : Fin n => bot j ∈ τ)
  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hB : B.Nonempty := ⟨i, hiB⟩
  rw [dif_pos hB]
  exact Finset.le_max' B i hiB

private lemma splitIdx_le_of_top {n : ℕ} (hn : 0 < n) {τ : Finset (Fin (n + n))}
    (hchain : IsChain τ) {i : Fin n} (hi : top i ∈ τ) : splitIdx hn τ ≤ i := by
  unfold splitIdx
  set B := Finset.univ.filter (fun j : Fin n => bot j ∈ τ)
  by_cases hB : B.Nonempty
  · rw [dif_pos hB]
    have hmem : bot (B.max' hB) ∈ τ := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
    exact hchain i (B.max' hB) hi hmem
  · rw [dif_neg hB]
    exact Nat.zero_le i.val

/-- Explicit affine map inverting phiLin on the simplex associated with split index k. -/
private def pieceLin {n : ℕ} (k : Fin n) : Coordinates n × ℝ →ₗ[ℝ] Coordinates (n + n) where
  toFun z p :=
    if h : p.val < n then
      let i : Fin n := ⟨p.val, h⟩
      if i < k then z.1 i
      else if i = k then -z.2 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), z.1 j
      else 0
    else
      let i : Fin n := ⟨p.val - n, by omega⟩
      if i < k then 0
      else if i = k then (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), z.1 j) + z.2
      else z.1 i
  map_add' z w := by
    funext p
    by_cases h : p.val < n
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, h, dite_true]
      split_ifs
      · rfl
      · rw [Finset.sum_add_distrib]; ring
      · ring
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, h, dite_false]
      split_ifs
      · ring
      · rw [Finset.sum_add_distrib]; ring
      · rfl
  map_smul' c z := by
    funext p
    by_cases h : p.val < n
    · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
        h, dite_true]
      split_ifs
      · rfl
      · rw [← Finset.mul_sum]; ring
      · ring
    · simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
        h, dite_false]
      split_ifs
      · ring
      · rw [← Finset.mul_sum]; ring
      · rfl

private def pieceConst {n : ℕ} (k : Fin n) : Coordinates (n + n) :=
  fun p =>
    if h : p.val < n then
      if (⟨p.val, h⟩ : Fin n) = k then 1 else 0
    else
      if (⟨p.val - n, by omega⟩ : Fin n) = k then -1 else 0

private def pieceAff {n : ℕ} (k : Fin n) : Coordinates n × ℝ →ᵃ[ℝ] Coordinates (n + n) :=
  (pieceLin k).toAffineMap + AffineMap.const ℝ (Coordinates n × ℝ) (pieceConst k)

private lemma pieceAff_bot {n : ℕ} (k : Fin n) (z : Coordinates n × ℝ) (i : Fin n) :
    pieceAff k z (bot i) =
      if i < k then z.1 i
      else if i = k then 1 - z.2 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), z.1 j
      else 0 := by
  change pieceLin k z (bot i) + pieceConst k (bot i) = _
  simp only [pieceLin, LinearMap.coe_mk, AddHom.coe_mk, pieceConst, bot, Fin.val_castAdd,
    i.isLt, dite_true, Fin.eta]
  by_cases h1 : i < k
  · have hne : i ≠ k := ne_of_lt h1
    simp [h1, hne]
  · by_cases h2 : i = k
    · simp [h1, h2]; ring
    · simp [h2]

private lemma pieceAff_top {n : ℕ} (k : Fin n) (z : Coordinates n × ℝ) (i : Fin n) :
    pieceAff k z (top i) =
      if i < k then 0
      else if i = k then (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), z.1 j) - (1 - z.2)
      else z.1 i := by
  have hnot : ¬ (n + i.val < n) := by omega
  have hsub : (⟨n + i.val - n, by omega⟩ : Fin n) = i := by ext; simp
  change pieceLin k z (top i) + pieceConst k (top i) = _
  simp only [pieceLin, LinearMap.coe_mk, AddHom.coe_mk, pieceConst, top, Fin.val_natAdd,
    hnot, dite_false, hsub]
  by_cases h1 : i < k
  · have hne : i ≠ k := ne_of_lt h1
    simp [h1, hne]
  · by_cases h2 : i = k
    · simp [h1, h2]; ring
    · simp [h2]

private lemma pieceAff_phiLin_eq {n : ℕ} (hn : 0 < n) {τ : Finset (Fin (n + n))}
    (hchain : IsChain τ) {x : Coordinates (n + n)}
    (hx : x ∈ stdSimplex ℝ (Fin (n + n))) (hsupp : ∀ p, p ∉ τ → x p = 0) :
    pieceAff (splitIdx hn τ) (phiLin n x) = x := by
  set k := splitIdx hn τ
  have htop_zero : ∀ j : Fin n, j < k → x (top j) = 0 := by
    intro j hj
    apply hsupp (top j)
    intro hmem
    exact not_le_of_gt hj (splitIdx_le_of_top hn hchain hmem)
  have hbot_zero : ∀ j : Fin n, k < j → x (bot j) = 0 := by
    intro j hj
    apply hsupp (bot j)
    intro hmem
    exact not_le_of_gt hj (splitIdx_ge_of_bot hn hmem)
  have hsum_one : (∑ j : Fin n, x (bot j)) + (∑ j : Fin n, x (top j)) = 1 := by
    rw [← Fin.sum_univ_add]; exact hx.2
  have hsum_bot : ∑ j : Fin n, x (bot j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), x (bot j)) + x (bot k) := by
    have hsub : ∑ j : Fin n, x (bot j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), x (bot j) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hjnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
      exact hbot_zero j hjnot
    have hfilt : Finset.univ.filter (fun j : Fin n => j ≤ k) =
        insert k (Finset.univ.filter (fun j : Fin n => j < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hknot : k ∉ Finset.univ.filter (fun j : Fin n => j < k) := by simp
    rw [hsub, hfilt, Finset.sum_insert hknot, add_comm]
  have hsum_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), (phiLin n x).1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), x (bot j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := (Finset.mem_filter.mp hj).2
    change x (bot j) + x (top j) = x (bot j)
    rw [htop_zero j hjk, add_zero]
  have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), (phiLin n x).1 j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < k), x (bot j)) + x (bot k) + x (top k) := by
    have hfilt : Finset.univ.filter (fun j : Fin n => j ≤ k) =
        insert k (Finset.univ.filter (fun j : Fin n => j < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hknot : k ∉ Finset.univ.filter (fun j : Fin n => j < k) := by simp
    rw [hfilt, Finset.sum_insert hknot, hsum_lt]
    change x (bot k) + x (top k) + _ = _
    ring
  funext p
  rcases exists_bot_or_top p with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [pieceAff_bot]
    split_ifs with h1 h2
    · change x (bot i) + x (top i) = x (bot i)
      rw [htop_zero i h1, add_zero]
    · rw [h2, hsum_lt]
      change 1 - ∑ j : Fin n, x (top j) - _ = x (bot k)
      linarith
    · have hgt : k < i := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      exact (hbot_zero i hgt).symm
  · rw [pieceAff_top]
    split_ifs with h1 h2
    · exact (htop_zero i h1).symm
    · rw [h2, hsum_le]
      change _ - (1 - ∑ j : Fin n, x (top j)) = x (top k)
      linarith
    · have hgt : k < i := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      change x (bot i) + x (top i) = x (top i)
      rw [hbot_zero i hgt, zero_add]

private lemma piecewiseAffine_backward {n : ℕ} (hn : 0 < n) (K : Complex n) :
    PiecewiseAffine (prism K) (fun z => ((prismHomeomorph K).symm z).val) := by
  let F := {τ : Finset (Fin (n + n)) // τ ∈ (prismComplex K).faces}
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  refine ⟨Fintype.card F,
    fun i => ((eF.symm i).val.image stdVert).image (phiAff n),
    fun i => pieceAff (splitIdx hn (eF.symm i).val), ?_, ?_⟩
  · ext z
    simp only [Set.mem_iUnion]
    have himg : ∀ i : Fin (Fintype.card F),
        convexHull ℝ ((((eF.symm i).val.image stdVert).image (phiAff n) : Finset _) : Set _) =
          (phiAff n) '' convexHull ℝ (((eF.symm i).val.image stdVert : Finset _) : Set _) := by
      intro i
      rw [Finset.coe_image, AffineMap.image_convexHull]
    constructor
    · rintro ⟨i, hz⟩
      rw [himg i, convexHull_face] at hz
      rcases hz with ⟨x, ⟨hx_simp, hx_supp⟩, rfl⟩
      exact phiLin_mem_prism ⟨hx_simp, (eF.symm i).val, (eF.symm i).property, hx_supp⟩
    · intro hz
      have hx : psiFun z ∈ realization (prismComplex K) := psiFun_mem_realization hz
      rcases hx with ⟨hx_simp, τ, hτ, hx_supp⟩
      refine ⟨eF ⟨τ, hτ⟩, ?_⟩
      rw [himg, convexHull_face]
      refine ⟨psiFun z, ?_, phiLin_psiFun hz⟩
      simpa using And.intro hx_simp hx_supp
  · intro i z hz
    rw [Finset.coe_image, ← AffineMap.image_convexHull, convexHull_face] at hz
    rcases hz with ⟨x, ⟨hx_simp, hx_supp⟩, hxz⟩
    have hx_mem : x ∈ realization (prismComplex K) :=
      ⟨hx_simp, (eF.symm i).val, (eF.symm i).property, hx_supp⟩
    have hx_eq : ((prismHomeomorph K).symm z).val = x := by
      have h1 : prismHomeomorph K ⟨x, hx_mem⟩ = z := Subtype.ext hxz
      simpa using congrArg Subtype.val ((prismHomeomorph K).symm_apply_eq.mpr h1.symm)
    dsimp only
    rw [hx_eq, ← hxz]
    exact (pieceAff_phiLin_eq hn (eF.symm i).property.2.1 hx_simp hx_supp).symm

/-! ### Part 3: Combinatorial collapsing of prismComplex K -/

private lemma exists_elementaryCollapse {m : ℕ} (C : Complex m) {s t : Finset (Fin m)}
    (hs : s ∈ C.faces) (ht : t ∈ C.faces) (hst : s ⊂ t) (hcard : t.card = s.card + 1)
    (huniq : ∀ u ∈ C.faces, s ⊂ u → u = t) :
    ∃ C' : Complex m, ElementaryCollapse C C' ∧ C'.faces = C.faces \ {s, t} := by
  have hrel : IsRelLowerSet (C.faces \ {s, t}) Finset.Nonempty := by
    intro u hu
    obtain ⟨huC, hnot_st⟩ := hu
    have hus : u ≠ s := fun h => hnot_st (by rw [h]; exact Set.mem_insert s {t})
    have hut : u ≠ t :=
      fun h => hnot_st (by rw [h]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))
    refine ⟨(C.isRelLowerSet_faces huC).1, fun v hvu hv_ne => ?_⟩
    refine ⟨(C.isRelLowerSet_faces huC).2 hvu hv_ne, fun hv_st => ?_⟩
    rcases Set.mem_insert_iff.mp hv_st with rfl | hvt_sing
    · exact hut (huniq u huC (lt_of_le_of_ne hvu hus.symm))
    · rw [Set.mem_singleton_iff.mp hvt_sing] at hvu
      exact hut (huniq u huC (lt_of_lt_of_le hst hvu))
  refine ⟨⟨C.faces \ {s, t}, hrel⟩, ⟨s, hs, t, ht, hst, hcard, huniq, rfl⟩, rfl⟩

/-- Simultaneously removes a finite set of pairwise-disjoint free-face pairs (a i, b i) whose
unique strict coface property holds in the starting complex C. -/
private lemma collapse_pairs {m : ℕ} {α : Type*} (I : Finset α) (a b : α → Finset (Fin m)) :
    ∀ (C : Complex m),
      (∀ i ∈ I, a i ∈ C.faces) →
      (∀ i ∈ I, b i ∈ C.faces) →
      (∀ i ∈ I, a i ⊂ b i) →
      (∀ i ∈ I, (b i).card = (a i).card + 1) →
      (∀ i ∈ I, ∀ u ∈ C.faces, a i ⊂ u → u = b i) →
      (∀ i ∈ I, ∀ j ∈ I, a i = a j → i = j) →
      (∀ i ∈ I, ∀ j ∈ I, b i = b j → i = j) →
      (∀ i ∈ I, ∀ j ∈ I, a i ≠ b j) →
      ∃ C' : Complex m,
        Relation.ReflTransGen ElementaryCollapse C C' ∧
        C'.faces = C.faces \ {f | ∃ i ∈ I, f = a i ∨ f = b i} := by
  induction I using Finset.induction_on with
  | empty =>
    intro C _ _ _ _ _ _ _ _
    refine ⟨C, Relation.ReflTransGen.refl, ?_⟩
    ext f
    simp
  | @insert x I hx ih =>
    intro C ha hb hlt hcard huniq hainj hbinj hdisj
    have hxI : x ∈ insert x I := Finset.mem_insert_self x I
    obtain ⟨C₁, hstep, hC₁⟩ := exists_elementaryCollapse C
      (ha x hxI) (hb x hxI) (hlt x hxI) (hcard x hxI) (huniq x hxI)
    have hmem_I : ∀ i ∈ I, i ∈ insert x I := fun i hi => Finset.mem_insert_of_mem hi
    have hne_x : ∀ i ∈ I, i ≠ x := fun i hi h => hx (h ▸ hi)
    have ha₁ : ∀ i ∈ I, a i ∈ C₁.faces := by
      intro i hi
      rw [hC₁]
      refine ⟨ha i (hmem_I i hi), ?_⟩
      rintro (h | h)
      · exact hne_x i hi (hainj i (hmem_I i hi) x hxI h)
      · exact hdisj i (hmem_I i hi) x hxI (Set.mem_singleton_iff.mp h)
    have hb₁ : ∀ i ∈ I, b i ∈ C₁.faces := by
      intro i hi
      rw [hC₁]
      refine ⟨hb i (hmem_I i hi), ?_⟩
      rintro (h | h)
      · exact (hdisj x hxI i (hmem_I i hi)) h.symm
      · exact hne_x i hi (hbinj i (hmem_I i hi) x hxI (Set.mem_singleton_iff.mp h))
    have huniq₁ : ∀ i ∈ I, ∀ u ∈ C₁.faces, a i ⊂ u → u = b i := by
      intro i hi u hu hau
      rw [hC₁] at hu
      exact huniq i (hmem_I i hi) u hu.1 hau
    obtain ⟨C₂, hsteps, hC₂⟩ := ih C₁ ha₁ hb₁
      (fun i hi => hlt i (hmem_I i hi))
      (fun i hi => hcard i (hmem_I i hi))
      huniq₁
      (fun i hi j hj => hainj i (hmem_I i hi) j (hmem_I j hj))
      (fun i hi j hj => hbinj i (hmem_I i hi) j (hmem_I j hj))
      (fun i hi j hj => hdisj i (hmem_I i hi) j (hmem_I j hj))
    refine ⟨C₂, Relation.ReflTransGen.head hstep hsteps, ?_⟩
    rw [hC₂, hC₁]
    ext f
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨hfC, hnx⟩, hnI⟩
      refine ⟨hfC, ?_⟩
      rintro ⟨i, rfl | hiI, hf⟩
      · exact hnx hf
      · exact hnI ⟨i, hiI, hf⟩
    · rintro ⟨hfC, hnall⟩
      refine ⟨⟨hfC, fun h => hnall ⟨x, Or.inl rfl, h⟩⟩, ?_⟩
      rintro ⟨i, hiI, hf⟩
      exact hnall ⟨i, Or.inr hiI, hf⟩

/-- The maximal chain projecting onto A with vertical edge at r. -/
private def vertFace {n : ℕ} (A : Finset (Fin n)) (r : Fin n) : Finset (Fin (n + n)) :=
  (A.filter (· ≤ r)).image bot ∪ (A.filter (r ≤ ·)).image top

private lemma mem_vertFace_bot {n : ℕ} {A : Finset (Fin n)} {r x : Fin n} :
    bot x ∈ vertFace A r ↔ x ∈ A ∧ x ≤ r := by
  simp only [vertFace, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨y, ⟨hyA, hyr⟩, hy⟩ | ⟨y, _, hy⟩)
    · rcases bot_inj hy with rfl
      exact ⟨hyA, hyr⟩
    · exact absurd hy.symm (bot_ne_top x y)
  · rintro ⟨hxA, hxr⟩
    exact Or.inl ⟨x, ⟨hxA, hxr⟩, rfl⟩

private lemma mem_vertFace_top {n : ℕ} {A : Finset (Fin n)} {r x : Fin n} :
    top x ∈ vertFace A r ↔ x ∈ A ∧ r ≤ x := by
  simp only [vertFace, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨y, _, hy⟩ | ⟨y, ⟨hyA, hry⟩, hy⟩)
    · exact absurd hy (bot_ne_top y x)
    · rcases top_inj hy with rfl
      exact ⟨hyA, hry⟩
  · rintro ⟨hxA, hrx⟩
    exact Or.inr ⟨x, ⟨hxA, hrx⟩, rfl⟩

private lemma isChain_vertFace {n : ℕ} (A : Finset (Fin n)) (r : Fin n) :
    IsChain (vertFace A r) := by
  intro i j hi hj
  exact (mem_vertFace_bot.mp hj).2.trans (mem_vertFace_top.mp hi).2

private lemma image_proj_vertFace {n : ℕ} (A : Finset (Fin n)) (r : Fin n) :
    (vertFace A r).image proj = A := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases eq_bot_or_top p with h | h <;> rw [h] at hp
    · exact (mem_vertFace_bot.mp hp).1
    · exact (mem_vertFace_top.mp hp).1
  · intro hx
    rcases le_total x r with hxr | hrx
    · exact ⟨bot x, mem_vertFace_bot.mpr ⟨hx, hxr⟩, proj_bot x⟩
    · exact ⟨top x, mem_vertFace_top.mpr ⟨hx, hrx⟩, proj_top x⟩

private lemma card_vertFace {n : ℕ} {A : Finset (Fin n)} {r : Fin n} (hr : r ∈ A) :
    (vertFace A r).card = A.card + 1 := by
  unfold vertFace
  have hdisj : Disjoint ((A.filter (· ≤ r)).image bot) ((A.filter (r ≤ ·)).image top) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, hj⟩
    exact bot_ne_top i j hj.symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ bot_inj,
    Finset.card_image_of_injective _ top_inj]
  have hpart : (A.filter (· ≤ r)).card + (A.filter (r ≤ ·)).card =
      ((A.filter (· ≤ r)) ∪ (A.filter (r ≤ ·))).card +
      ((A.filter (· ≤ r)) ∩ (A.filter (r ≤ ·))).card :=
    (Finset.card_union_add_card_inter _ _).symm
  have hunion : (A.filter (· ≤ r)) ∪ (A.filter (r ≤ ·)) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => (le_total x r).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  have hinter : (A.filter (· ≤ r)) ∩ (A.filter (r ≤ ·)) = {r} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact le_antisymm h1 h2
    · rintro rfl; exact ⟨⟨hr, le_rfl⟩, ⟨hr, le_rfl⟩⟩
  rw [hpart, hunion, hinter, Finset.card_singleton]

private lemma vertFace_subset_of_subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) (r : Fin n) :
    vertFace A r ⊆ vertFace B r := by
  intro p hp
  rcases exists_bot_or_top p with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have h := mem_vertFace_bot.mp hp
    exact mem_vertFace_bot.mpr ⟨hAB h.1, h.2⟩
  · have h := mem_vertFace_top.mp hp
    exact mem_vertFace_top.mpr ⟨hAB h.1, h.2⟩

private lemma eq_vertFace_of_repeated {n : ℕ} {τ : Finset (Fin (n + n))} {A : Finset (Fin n)}
    {r : Fin n} (hchain : IsChain τ) (hproj : τ.image proj = A)
    (hbot : bot r ∈ τ) (htop : top r ∈ τ) : τ = vertFace A r := by
  ext p
  rcases exists_bot_or_top p with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [mem_vertFace_bot]
    constructor
    · intro hx
      refine ⟨?_, hchain r x htop hx⟩
      rw [← hproj]
      exact Finset.mem_image.mpr ⟨bot x, hx, proj_bot x⟩
    · rintro ⟨hxA, hxr⟩
      by_cases hxeq : x = r
      · exact hxeq ▸ hbot
      · have hlt : x < r := lt_of_le_of_ne hxr hxeq
        rw [← hproj] at hxA
        rcases Finset.mem_image.mp hxA with ⟨q, hqτ, hqp⟩
        rcases eq_bot_or_top q with hq | hq <;> rw [hq, hqp] at hqτ
        · exact hqτ
        · exact absurd (hchain x r hqτ hbot) (not_le_of_gt hlt)
  · rw [mem_vertFace_top]
    constructor
    · intro hx
      refine ⟨?_, hchain x r hx hbot⟩
      rw [← hproj]
      exact Finset.mem_image.mpr ⟨top x, hx, proj_top x⟩
    · rintro ⟨hxA, hrx⟩
      by_cases hxeq : x = r
      · exact hxeq ▸ htop
      · have hlt : r < x := lt_of_le_of_ne hrx (Ne.symm hxeq)
        rw [← hproj] at hxA
        rcases Finset.mem_image.mp hxA with ⟨q, hqτ, hqp⟩
        rcases eq_bot_or_top q with hq | hq <;> rw [hq, hqp] at hqτ
        · exact absurd (hchain r x htop hqτ) (not_le_of_gt hlt)
        · exact hqτ

private lemma chain_dichotomy {n : ℕ} {τ : Finset (Fin (n + n))} {A : Finset (Fin n)}
    (hchain : IsChain τ) (hproj : τ.image proj = A) :
    τ.card = A.card ∨ ∃ r ∈ A, τ = vertFace A r := by
  by_cases hrep : ∃ r : Fin n, bot r ∈ τ ∧ top r ∈ τ
  · rcases hrep with ⟨r, hb, ht⟩
    right
    have hrA : r ∈ A := by
      rw [← hproj]
      exact Finset.mem_image.mpr ⟨bot r, hb, proj_bot r⟩
    exact ⟨r, hrA, eq_vertFace_of_repeated hchain hproj hb ht⟩
  · push Not at hrep
    left
    rw [← hproj, Finset.card_image_of_injOn]
    intro p hp q hq hpq
    rcases eq_bot_or_top p with hp' | hp' <;> rcases eq_bot_or_top q with hq' | hq'
    · rw [hp', hq', hpq]
    · exfalso
      rw [hp'] at hp
      rw [hq', ← hpq] at hq
      exact hrep (proj p) hp hq
    · exfalso
      rw [hp'] at hp
      rw [hq', ← hpq] at hq
      exact hrep (proj p) hq hp
    · rw [hp', hq', hpq]

private lemma vertFace_inj {n : ℕ} {A : Finset (Fin n)} {r₁ r₂ : Fin n}
    (hr₁ : r₁ ∈ A) (heq : vertFace A r₁ = vertFace A r₂) : r₁ = r₂ := by
  have hb : bot r₁ ∈ vertFace A r₂ := heq ▸ mem_vertFace_bot.mpr ⟨hr₁, le_rfl⟩
  have ht : top r₁ ∈ vertFace A r₂ := heq ▸ mem_vertFace_top.mpr ⟨hr₁, le_rfl⟩
  exact le_antisymm (mem_vertFace_bot.mp hb).2 (mem_vertFace_top.mp ht).2

private def hStar {n : ℕ} (t : Finset (Fin n)) (w : Fin n) : Finset (Fin (n + n)) :=
  (vertFace t w).erase (bot w)

private lemma image_proj_hStar {n : ℕ} {t : Finset (Fin n)} {w : Fin n} (hw : w ∈ t) :
    (hStar t w).image proj = t := by
  ext x
  simp only [hStar, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨p, ⟨_, hp⟩, rfl⟩
    have : proj p ∈ (vertFace t w).image proj := Finset.mem_image_of_mem proj hp
    rwa [image_proj_vertFace] at this
  · intro hx
    by_cases hxw : x = w
    · subst hxw
      exact ⟨top x, ⟨top_ne_bot x x, mem_vertFace_top.mpr ⟨hx, le_rfl⟩⟩, proj_top x⟩
    · rcases le_total x w with hle | hle
      · refine ⟨bot x, ⟨?_, mem_vertFace_bot.mpr ⟨hx, hle⟩⟩, proj_bot x⟩
        exact fun h => hxw (bot_inj h)
      · exact ⟨top x, ⟨top_ne_bot x w, mem_vertFace_top.mpr ⟨hx, hle⟩⟩, proj_top x⟩

private lemma card_hStar {n : ℕ} {t : Finset (Fin n)} {w : Fin n} (hw : w ∈ t) :
    (hStar t w).card = t.card := by
  unfold hStar
  rw [Finset.card_erase_of_mem (mem_vertFace_bot.mpr ⟨hw, le_rfl⟩), card_vertFace hw]
  omega

/-- Every elementary collapse of K lifts to a sequence of elementary collapses of prismComplex K
to prismComplex K' in three stages. -/
private lemma prismComplex_elementaryCollapse {n : ℕ} {K K' : Complex n}
    (hcoll : ElementaryCollapse K K') :
    Relation.ReflTransGen ElementaryCollapse (prismComplex K) (prismComplex K') := by
  rcases hcoll with ⟨s, hsK, t, htK, hst, hcard_st, huniqK, hK'⟩
  have hs_ne : s.Nonempty := (K.isRelLowerSet_faces hsK).1
  have hst_sub : s ⊆ t := hst.le
  have hsdiff_card : (t \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset hst_sub]
    omega
  obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hw_mem_sdiff : w ∈ t \ s := hw_sdiff ▸ Finset.mem_singleton_self w
  have hw_t : w ∈ t := (Finset.mem_sdiff.mp hw_mem_sdiff).1
  have hw_ns : w ∉ s := (Finset.mem_sdiff.mp hw_mem_sdiff).2
  have ht_eq : t = insert w s := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxt
      by_cases hxs : x ∈ s
      · exact Or.inr hxs
      · left
        have hx_sd : x ∈ t \ s := Finset.mem_sdiff.mpr ⟨hxt, hxs⟩
        rw [hw_sdiff] at hx_sd
        exact Finset.mem_singleton.mp hx_sd
    · rintro (rfl | hxs)
      · exact hw_t
      · exact hst_sub hxs
  have ht_max : ∀ u ∈ K.faces, ¬ (t ⊂ u) := by
    intro u hu htu
    have hsu : s ⊂ u := lt_trans hst htu
    have hut : u = t := huniqK u hu hsu
    exact ne_of_lt htu hut.symm
  have hupper : ∀ τ u : Finset (Fin (n + n)),
      u ∈ (prismComplex K).faces → τ ⊂ u →
      (τ.image proj = s ∨ τ.image proj = t) →
      u.image proj = s ∨ u.image proj = t := by
    intro τ u hu hτu hτst
    have hsub : τ.image proj ⊆ u.image proj := Finset.image_subset_image hτu.le
    rcases hτst with hs' | ht'
    · rw [hs'] at hsub
      by_cases heq : u.image proj = s
      · exact Or.inl heq
      · exact Or.inr (huniqK (u.image proj) hu.2.2 (lt_of_le_of_ne hsub (Ne.symm heq)))
    · rw [ht'] at hsub
      by_cases heq : u.image proj = t
      · exact Or.inr heq
      · exact absurd (lt_of_le_of_ne hsub (Ne.symm heq)) (ht_max (u.image proj) hu.2.2)

  -- Stage 1: remove all pairs (vertFace s r, vertFace t r) for r ∈ s
  have hvert_face : ∀ {A : Finset (Fin n)} {r : Fin n},
      A ∈ K.faces → r ∈ A → vertFace A r ∈ (prismComplex K).faces := by
    intro A r hA hr
    refine ⟨⟨bot r, mem_vertFace_bot.mpr ⟨hr, le_rfl⟩⟩, isChain_vertFace A r, ?_⟩
    rw [image_proj_vertFace]
    exact hA
  obtain ⟨C₁, hsteps1, hC₁⟩ := collapse_pairs s (vertFace s) (vertFace t) (prismComplex K)
    (fun r hr => hvert_face hsK hr)
    (fun r hr => hvert_face htK (hst_sub hr))
    (fun r hr => by
      refine lt_of_le_of_ne (vertFace_subset_of_subset hst_sub r) ?_
      intro heq
      have hc := congrArg Finset.card heq
      rw [card_vertFace hr, card_vertFace (hst_sub hr)] at hc
      omega)
    (fun r hr => by rw [card_vertFace hr, card_vertFace (hst_sub hr), hcard_st])
    (fun r hr u hu hlt => by
      have hu_st := hupper (vertFace s r) u hu hlt (Or.inl (image_proj_vertFace s r))
      have hb : bot r ∈ u := hlt.le (mem_vertFace_bot.mpr ⟨hr, le_rfl⟩)
      have ht' : top r ∈ u := hlt.le (mem_vertFace_top.mpr ⟨hr, le_rfl⟩)
      rcases hu_st with hus | hut
      · exact absurd (eq_vertFace_of_repeated hu.2.1 hus hb ht') (ne_of_gt hlt)
      · exact eq_vertFace_of_repeated hu.2.1 hut hb ht')
    (fun r₁ hr₁ _ _ heq => vertFace_inj hr₁ heq)
    (fun r₁ hr₁ _ _ heq => vertFace_inj (hst_sub hr₁) heq)
    (fun r₁ hr₁ r₂ hr₂ heq => by
      have hc := congrArg Finset.card heq
      rw [card_vertFace hr₁, card_vertFace (hst_sub hr₂)] at hc
      omega)

  -- Stage 2: remove (hStar t w, vertFace t w) from C₁
  have hhStar_C₁ : hStar t w ∈ C₁.faces := by
    rw [hC₁]
    refine ⟨?_, ?_⟩
    · refine ⟨⟨top w, Finset.mem_erase.mpr ⟨top_ne_bot w w, mem_vertFace_top.mpr ⟨hw_t, le_rfl⟩⟩⟩,
        isChain_subset (Finset.erase_subset _ _) (isChain_vertFace t w), ?_⟩
      rw [image_proj_hStar hw_t]
      exact htK
    · rintro ⟨r, hr, h | h⟩
      · have hp := congrArg (Finset.image proj) h
        rw [image_proj_hStar hw_t, image_proj_vertFace] at hp
        exact ne_of_gt hst hp
      · have hc := congrArg Finset.card h
        rw [card_hStar hw_t, card_vertFace (hst_sub hr)] at hc
        omega
  have hTw_C₁ : vertFace t w ∈ C₁.faces := by
    rw [hC₁]
    refine ⟨hvert_face htK hw_t, ?_⟩
    rintro ⟨r, hr, h | h⟩
    · have hc := congrArg Finset.card h
      rw [card_vertFace hw_t, card_vertFace hr] at hc
      omega
    · have hw_eq : w = r := vertFace_inj hw_t h
      exact hw_ns (hw_eq ▸ hr)
  have hhStar_lt : hStar t w ⊂ vertFace t w := by
    refine lt_of_le_of_ne (Finset.erase_subset _ _) ?_
    intro heq
    have hc := congrArg Finset.card heq
    rw [card_hStar hw_t, card_vertFace hw_t] at hc
    omega
  have hhStar_card : (vertFace t w).card = (hStar t w).card + 1 := by
    rw [card_vertFace hw_t, card_hStar hw_t]
  have hhStar_uniq : ∀ u ∈ C₁.faces, hStar t w ⊂ u → u = vertFace t w := by
    intro u hu hlt
    rw [hC₁] at hu
    have hu_t : u.image proj = t := by
      have hsub : t ⊆ u.image proj := by
        rw [← image_proj_hStar hw_t]
        exact Finset.image_subset_image hlt.le
      by_contra hne
      exact ht_max (u.image proj) hu.1.2.2 (lt_of_le_of_ne hsub (Ne.symm hne))
    rcases chain_dichotomy hu.1.2.1 hu_t with hcard_eq | ⟨r, hrt, rfl⟩
    · have hgt : (hStar t w).card < u.card := Finset.card_lt_card hlt
      rw [card_hStar hw_t, hcard_eq] at hgt
      exact absurd hgt (lt_irrefl _)
    · by_cases hrs : r ∈ s
      · exfalso
        exact hu.2 ⟨r, hrs, Or.inr rfl⟩
      · have hrw : r = w := by
          have : r ∈ t \ s := Finset.mem_sdiff.mpr ⟨hrt, hrs⟩
          rw [hw_sdiff] at this
          exact Finset.mem_singleton.mp this
        rw [hrw]
  obtain ⟨C₂, hstep2, hC₂⟩ := exists_elementaryCollapse C₁
    hhStar_C₁ hTw_C₁ hhStar_lt hhStar_card hhStar_uniq

  -- Stage 3: remove all remaining Type-1 pairs (B, b3 B) from C₂
  let I₃ : Finset (Finset (Fin (n + n))) :=
    Finset.univ.filter (fun B => IsChain B ∧ B.image proj = s ∧ B.card = s.card)
  let b3 : Finset (Fin (n + n)) → Finset (Fin (n + n)) := fun B =>
    if ∃ x : Fin n, x < w ∧ top x ∈ B then insert (top w) B else insert (bot w) B
  have hnot_w_B : ∀ B ∈ I₃, bot w ∉ B ∧ top w ∉ B := by
    intro B hB
    have hprojB : B.image proj = s := (Finset.mem_filter.mp hB).2.2.1
    refine ⟨?_, ?_⟩
    · intro hb
      have : w ∈ B.image proj := Finset.mem_image.mpr ⟨bot w, hb, proj_bot w⟩
      rw [hprojB] at this
      exact hw_ns this
    · intro ht'
      have : w ∈ B.image proj := Finset.mem_image.mpr ⟨top w, ht', proj_top w⟩
      rw [hprojB] at this
      exact hw_ns this
  have hB_C₂ : ∀ B ∈ I₃, B ∈ C₂.faces := by
    intro B hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨hchainB, hprojB, hcardB⟩
    have hBne : B.Nonempty := by
      have : (B.image proj).Nonempty := hprojB.symm ▸ hs_ne
      exact Finset.Nonempty.of_image this
    rw [hC₂, hC₁]
    refine ⟨⟨⟨hBne, hchainB, hprojB.symm ▸ hsK⟩, ?_⟩, ?_⟩
    · rintro ⟨r, hr, h | h⟩
      · have hc := congrArg Finset.card h
        rw [hcardB, card_vertFace hr] at hc; omega
      · have hc := congrArg Finset.card h
        rw [hcardB, card_vertFace (hst_sub hr)] at hc; omega
    · rintro (h | h)
      · have hc := congrArg Finset.card h
        rw [hcardB, card_hStar hw_t] at hc; omega
      · have hc := congrArg Finset.card (Set.mem_singleton_iff.mp h)
        rw [hcardB, card_vertFace hw_t] at hc; omega
  have hb3_props : ∀ B ∈ I₃,
      b3 B ∈ C₂.faces ∧ B ⊂ b3 B ∧ (b3 B).card = B.card + 1 ∧
      (b3 B).image proj = t ∧ (b3 B).filter (fun p => proj p ≠ w) = B := by
    intro B hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨hchainB, hprojB, hcardB⟩
    obtain ⟨hnb, hnt⟩ := hnot_w_B B hB
    have hfilt_B : B.filter (fun p => proj p ≠ w) = B := by
      ext p
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp hpw
      have : w ∈ B.image proj := Finset.mem_image.mpr ⟨p, hp, hpw⟩
      rw [hprojB] at this
      exact hw_ns this
    by_cases hex : ∃ x : Fin n, x < w ∧ top x ∈ B
    · have hb3_eq : b3 B = insert (top w) B := if_pos hex
      rw [hb3_eq]
      have hlt : B ⊂ insert (top w) B := Finset.ssubset_insert hnt
      have hcard : (insert (top w) B).card = B.card + 1 := Finset.card_insert_of_notMem hnt
      have hproj' : (insert (top w) B).image proj = t := by
        rw [Finset.image_insert, proj_top, hprojB, ht_eq]
      have hchain' : IsChain (insert (top w) B) := by
        intro i j hi hj
        have hjb : bot j ∈ B := by
          rcases Finset.mem_insert.mp hj with h | h
          · exact absurd h.symm (top_ne_bot w j)
          · exact h
        rcases Finset.mem_insert.mp hi with hiw | hiB
        · rcases top_inj hiw with rfl
          rcases hex with ⟨x, hxw, hxB⟩
          exact (hchainB x j hxB hjb).trans (le_of_lt hxw)
        · exact hchainB i j hiB hjb
      have hne_hStar : insert (top w) B ≠ hStar t w := by
        intro heq
        rcases hex with ⟨x, hxw, hxB⟩
        have hmem : top x ∈ hStar t w := heq ▸ Finset.mem_insert_of_mem hxB
        have hle : w ≤ x := (mem_vertFace_top.mp (Finset.mem_of_mem_erase hmem)).2
        exact not_le_of_gt hxw hle
      have hC₂_mem : insert (top w) B ∈ C₂.faces := by
        rw [hC₂, hC₁]
        refine ⟨⟨⟨Finset.insert_nonempty _ _, hchain', hproj'.symm ▸ htK⟩, ?_⟩, ?_⟩
        · rintro ⟨r, hr, h | h⟩
          · have hp := congrArg (Finset.image proj) h
            rw [hproj', image_proj_vertFace] at hp
            exact ne_of_gt hst hp
          · have hc := congrArg Finset.card h
            rw [hcard, hcardB, card_vertFace (hst_sub hr)] at hc; omega
        · rintro (h | h)
          · exact hne_hStar h
          · have hc := congrArg Finset.card (Set.mem_singleton_iff.mp h)
            rw [hcard, hcardB, card_vertFace hw_t] at hc; omega
      have hfilt : (insert (top w) B).filter (fun p => proj p ≠ w) = B := by
        rw [Finset.filter_insert, if_neg (by rw [proj_top]; exact not_not.mpr rfl), hfilt_B]
      exact ⟨hC₂_mem, hlt, hcard, hproj', hfilt⟩
    · have hb3_eq : b3 B = insert (bot w) B := if_neg hex
      rw [hb3_eq]
      have hlt : B ⊂ insert (bot w) B := Finset.ssubset_insert hnb
      have hcard : (insert (bot w) B).card = B.card + 1 := Finset.card_insert_of_notMem hnb
      have hproj' : (insert (bot w) B).image proj = t := by
        rw [Finset.image_insert, proj_bot, hprojB, ht_eq]
      have hchain' : IsChain (insert (bot w) B) := by
        intro i j hi hj
        have hiB : top i ∈ B := by
          rcases Finset.mem_insert.mp hi with h | h
          · exact absurd h (top_ne_bot i w)
          · exact h
        rcases Finset.mem_insert.mp hj with hjw | hjB
        · rcases bot_inj hjw with rfl
          by_contra hnotle
          exact hex ⟨i, lt_of_not_ge hnotle, hiB⟩
        · exact hchainB i j hiB hjB
      have hne_hStar : insert (bot w) B ≠ hStar t w := by
        intro heq
        have hmem : bot w ∈ hStar t w := heq ▸ Finset.mem_insert_self _ _
        exact Finset.notMem_erase (bot w) (vertFace t w) hmem
      have hC₂_mem : insert (bot w) B ∈ C₂.faces := by
        rw [hC₂, hC₁]
        refine ⟨⟨⟨Finset.insert_nonempty _ _, hchain', hproj'.symm ▸ htK⟩, ?_⟩, ?_⟩
        · rintro ⟨r, hr, h | h⟩
          · have hp := congrArg (Finset.image proj) h
            rw [hproj', image_proj_vertFace] at hp
            exact ne_of_gt hst hp
          · have hc := congrArg Finset.card h
            rw [hcard, hcardB, card_vertFace (hst_sub hr)] at hc; omega
        · rintro (h | h)
          · exact hne_hStar h
          · have hc := congrArg Finset.card (Set.mem_singleton_iff.mp h)
            rw [hcard, hcardB, card_vertFace hw_t] at hc; omega
      have hfilt : (insert (bot w) B).filter (fun p => proj p ≠ w) = B := by
        rw [Finset.filter_insert, if_neg (by rw [proj_bot]; exact not_not.mpr rfl), hfilt_B]
      exact ⟨hC₂_mem, hlt, hcard, hproj', hfilt⟩
  have hb3_uniq : ∀ B ∈ I₃, ∀ u ∈ C₂.faces, B ⊂ u → u = b3 B := by
    intro B hB u hu hBu
    rcases (Finset.mem_filter.mp hB).2 with ⟨_, hprojB, hcardB⟩
    obtain ⟨hnb, hnt⟩ := hnot_w_B B hB
    rw [hC₂, hC₁] at hu
    have huK : u ∈ (prismComplex K).faces := hu.1.1
    have hu_st := hupper B u huK hBu (Or.inl hprojB)
    have hu_t : u.image proj = t := by
      rcases hu_st with hus | hut
      · exfalso
        rcases chain_dichotomy huK.2.1 hus with hc | ⟨r, hr, rfl⟩
        · have hlt := Finset.card_lt_card hBu
          omega
        · exact hu.1.2 ⟨r, hr, Or.inl rfl⟩
      · exact hut
    have hu_card : u.card = t.card := by
      rcases chain_dichotomy huK.2.1 hu_t with hc | ⟨r, hrt, rfl⟩
      · exact hc
      · exfalso
        by_cases hrs : r ∈ s
        · exact hu.1.2 ⟨r, hrs, Or.inr rfl⟩
        · have hrw : r = w := by
            have : r ∈ t \ s := Finset.mem_sdiff.mpr ⟨hrt, hrs⟩
            rw [hw_sdiff] at this
            exact Finset.mem_singleton.mp this
          rw [hrw] at hu
          exact hu.2 (Or.inr rfl)
    have hu_ne_hStar : u ≠ hStar t w := fun h => hu.2 (Or.inl h)
    have hsdiff_u : (u \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hBu.le, hu_card, hcardB]
      omega
    obtain ⟨p, hp_sd⟩ := Finset.card_eq_one.mp hsdiff_u
    have hp_mem : p ∈ u \ B := hp_sd ▸ Finset.mem_singleton_self p
    have hpu : p ∈ u := (Finset.mem_sdiff.mp hp_mem).1
    have hpB : p ∉ B := (Finset.mem_sdiff.mp hp_mem).2
    have hu_ins : u = insert p B := by
      ext q
      simp only [Finset.mem_insert]
      constructor
      · intro hqu
        by_cases hqB : q ∈ B
        · exact Or.inr hqB
        · left
          have : q ∈ u \ B := Finset.mem_sdiff.mpr ⟨hqu, hqB⟩
          rw [hp_sd] at this
          exact Finset.mem_singleton.mp this
      · rintro (rfl | hqB)
        · exact hpu
        · exact hBu.le hqB
    have hproj_p : proj p = w := by
      have hw_img : w ∈ (insert p B).image proj := by rw [← hu_ins, hu_t]; exact hw_t
      rw [Finset.image_insert, hprojB, Finset.mem_insert] at hw_img
      rcases hw_img with h | h
      · exact h.symm
      · exact absurd h hw_ns
    have hp_cases : p = bot w ∨ p = top w := by
      rcases eq_bot_or_top p with h | h <;> rw [hproj_p] at h
      · exact Or.inl h
      · exact Or.inr h
    by_cases hex : ∃ x : Fin n, x < w ∧ top x ∈ B
    · have hb3_eq : b3 B = insert (top w) B := if_pos hex
      rw [hb3_eq, hu_ins]
      rcases hp_cases with rfl | rfl
      · exfalso
        rcases hex with ⟨x, hxw, hxB⟩
        have hle : w ≤ x := huK.2.1 x w (hu_ins ▸ Finset.mem_insert_of_mem hxB)
          (hu_ins ▸ Finset.mem_insert_self _ _)
        exact not_le_of_gt hxw hle
      · rfl
    · have hb3_eq : b3 B = insert (bot w) B := if_neg hex
      rw [hb3_eq, hu_ins]
      rcases hp_cases with rfl | rfl
      · rfl
      · exfalso
        apply hu_ne_hStar
        apply Finset.eq_of_subset_of_card_le
        · intro q hqu
          have hq_ne : q ≠ bot w := by
            intro hqbw
            rw [hqbw, hu_ins, Finset.mem_insert] at hqu
            rcases hqu with h | h
            · exact bot_ne_top w w h
            · exact hnb h
          refine Finset.mem_erase.mpr ⟨hq_ne, ?_⟩
          have hqt : proj q ∈ t := by
            rw [← hu_t]; exact Finset.mem_image_of_mem proj hqu
          rcases exists_bot_or_top q with ⟨y, rfl⟩ | ⟨y, rfl⟩
          · rw [proj_bot] at hqt
            have hle : y ≤ w := huK.2.1 w y (hu_ins ▸ Finset.mem_insert_self _ _) hqu
            exact mem_vertFace_bot.mpr ⟨hqt, hle⟩
          · rw [proj_top] at hqt
            have hle : w ≤ y := by
              rw [hu_ins, Finset.mem_insert] at hqu
              rcases hqu with h | hyB
              · rcases top_inj h with rfl; exact le_rfl
              · by_contra hnotle
                exact hex ⟨y, lt_of_not_ge hnotle, hyB⟩
            exact mem_vertFace_top.mpr ⟨hqt, hle⟩
        · rw [hu_card, card_hStar hw_t]
  obtain ⟨C₃, hsteps3, hC₃⟩ := collapse_pairs I₃ id b3 C₂
    hB_C₂
    (fun B hB => (hb3_props B hB).1)
    (fun B hB => (hb3_props B hB).2.1)
    (fun B hB => (hb3_props B hB).2.2.1)
    hb3_uniq
    (fun _ _ _ _ h => h)
    (fun B₁ hB₁ B₂ hB₂ heq => by
      have hf := congrArg (Finset.filter (fun p => proj p ≠ w)) heq
      rw [(hb3_props B₁ hB₁).2.2.2.2, (hb3_props B₂ hB₂).2.2.2.2] at hf
      exact hf)
    (fun B₁ hB₁ B₂ hB₂ heq => by
      have hc := congrArg Finset.card heq
      have h1 : B₁.card = s.card := (Finset.mem_filter.mp hB₁).2.2.2
      have h2 : B₂.card = s.card := (Finset.mem_filter.mp hB₂).2.2.2
      have h3 : (b3 B₂).card = B₂.card + 1 := (hb3_props B₂ hB₂).2.2.1
      change B₁.card = (b3 B₂).card at hc
      omega)

  -- Verify C₃ = prismComplex K'
  have hC₃_eq : C₃ = prismComplex K' := by
    have hfaces : C₃.faces = (prismComplex K').faces := by
      ext τ
      constructor
      · intro hτ
        rw [hC₃, hC₂, hC₁] at hτ
        rcases hτ with ⟨⟨⟨hτK, hnot1⟩, hnot2⟩, hnot3⟩
        refine ⟨hτK.1, hτK.2.1, ?_⟩
        rw [hK']
        refine ⟨hτK.2.2, ?_⟩
        rintro (hs_eq | ht_eq')
        · rcases chain_dichotomy hτK.2.1 hs_eq with hcard | ⟨r, hr, rfl⟩
          · have hτI : τ ∈ I₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτK.2.1, hs_eq, hcard⟩
            exact hnot3 ⟨τ, hτI, Or.inl rfl⟩
          · exact hnot1 ⟨r, hr, Or.inl rfl⟩
        · have ht_eq'' : τ.image proj = t := Set.mem_singleton_iff.mp ht_eq'
          rcases chain_dichotomy hτK.2.1 ht_eq'' with hcard | ⟨r, hrt, rfl⟩
          · have hτ_C₂ : τ ∈ C₂.faces := by
              rw [hC₂, hC₁]; exact ⟨⟨hτK, hnot1⟩, hnot2⟩
            let B := τ.filter (fun p => proj p ≠ w)
            have hB_sub : B ⊆ τ := Finset.filter_subset _ _
            have hB_chain : IsChain B := isChain_subset hB_sub hτK.2.1
            have hB_proj : B.image proj = s := by
              ext x
              simp only [B, Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨p, ⟨hpτ, hpw⟩, rfl⟩
                have hxt : proj p ∈ t := ht_eq'' ▸ Finset.mem_image_of_mem proj hpτ
                rw [ht_eq, Finset.mem_insert] at hxt
                exact hxt.resolve_left hpw
              · intro hxs
                have hxt : x ∈ τ.image proj := ht_eq'' ▸ hst_sub hxs
                rcases Finset.mem_image.mp hxt with ⟨p, hpτ, rfl⟩
                exact ⟨p, ⟨hpτ, fun h => hw_ns (h ▸ hxs)⟩, rfl⟩
            have hB_card : B.card = s.card := by
              have hle1 : s.card ≤ B.card := by
                rw [← hB_proj]; exact Finset.card_image_le
              have hlt : B ⊂ τ := by
                refine lt_of_le_of_ne hB_sub ?_
                intro hBeq
                have hp := congrArg (Finset.image proj) hBeq
                rw [hB_proj, ht_eq''] at hp
                exact ne_of_lt hst hp
              have hltc : B.card < τ.card := Finset.card_lt_card hlt
              omega
            have hBI : B ∈ I₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB_chain, hB_proj, hB_card⟩
            have hB_lt : B ⊂ τ := by
              refine lt_of_le_of_ne hB_sub ?_
              intro hBeq
              have hc := congrArg Finset.card hBeq
              omega
            have hτ_eq : τ = b3 B := hb3_uniq B hBI τ hτ_C₂ hB_lt
            exact hnot3 ⟨B, hBI, Or.inr hτ_eq⟩
          · by_cases hrs : r ∈ s
            · exact hnot1 ⟨r, hrs, Or.inr rfl⟩
            · have hrw : r = w := by
                have : r ∈ t \ s := Finset.mem_sdiff.mpr ⟨hrt, hrs⟩
                rw [hw_sdiff] at this
                exact Finset.mem_singleton.mp this
              exact hnot2 (Or.inr (Set.mem_singleton_iff.mpr (congrArg (vertFace t) hrw)))
      · intro hτ
        have hτK' : τ.image proj ∈ K'.faces := hτ.2.2
        rw [hK'] at hτK'
        have hns : τ.image proj ≠ s := fun h => hτK'.2 (Or.inl h)
        have hnt : τ.image proj ≠ t := fun h => hτK'.2 (Or.inr (Set.mem_singleton_iff.mpr h))
        rw [hC₃, hC₂, hC₁]
        refine ⟨⟨⟨⟨hτ.1, hτ.2.1, hτK'.1⟩, ?_⟩, ?_⟩, ?_⟩
        · rintro ⟨r, _, rfl | rfl⟩
          · exact hns (image_proj_vertFace s r)
          · exact hnt (image_proj_vertFace t r)
        · rintro (rfl | h)
          · exact hnt (image_proj_hStar hw_t)
          · rw [Set.mem_singleton_iff.mp h] at hnt
            exact hnt (image_proj_vertFace t w)
        · rintro ⟨B, hB, rfl | rfl⟩
          · exact hns (Finset.mem_filter.mp hB).2.2.1
          · exact hnt (hb3_props B hB).2.2.2.1
    cases C₃
    simp only [prismComplex] at hfaces ⊢
    congr
  rw [← hC₃_eq]
  exact hsteps1.trans (Relation.ReflTransGen.head hstep2 hsteps3)

private lemma prismComplex_collapses {n : ℕ} {K P₀ : Complex n}
    (h : Relation.ReflTransGen ElementaryCollapse K P₀) :
    Relation.ReflTransGen ElementaryCollapse (prismComplex K) (prismComplex P₀) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (prismComplex_elementaryCollapse hstep)

private lemma prismComplex_singleton_collapse {n : ℕ} (P₀ : Complex n) (v₀ : Fin n)
    (hP₀ : P₀.faces = {{v₀}}) :
    ∃ P : Complex (n + n),
      ElementaryCollapse (prismComplex P₀) P ∧ P.faces = {{bot v₀}} := by
  have hmem_iff : ∀ τ : Finset (Fin (n + n)),
      τ ∈ (prismComplex P₀).faces ↔
        τ = {bot v₀} ∨ τ = {top v₀} ∨ τ = {bot v₀, top v₀} := by
    intro τ
    constructor
    · rintro ⟨hne, _, hproj⟩
      rw [hP₀, Set.mem_singleton_iff] at hproj
      have hsub : τ ⊆ {bot v₀, top v₀} := by
        intro p hp
        have hpv : proj p = v₀ := by
          have : proj p ∈ τ.image proj := Finset.mem_image_of_mem proj hp
          rw [hproj] at this
          exact Finset.mem_singleton.mp this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_bot_or_top p with h | h <;> rw [hpv] at h
        · exact Or.inl h
        · exact Or.inr h
      by_cases hb : bot v₀ ∈ τ <;> by_cases ht : top v₀ ∈ τ
      · right; right
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hp => by simpa using hsub hp, fun h => h.elim (· ▸ hb) (· ▸ ht)⟩
      · left
        ext p
        simp only [Finset.mem_singleton]
        constructor
        · intro hp
          rcases Finset.mem_insert.mp (hsub hp) with h | h
          · exact h
          · exact absurd (Finset.mem_singleton.mp h ▸ hp) ht
        · rintro rfl; exact hb
      · right; left
        ext p
        simp only [Finset.mem_singleton]
        constructor
        · intro hp
          rcases Finset.mem_insert.mp (hsub hp) with h | h
          · exact absurd (h ▸ hp) hb
          · exact Finset.mem_singleton.mp h
        · rintro rfl; exact ht
      · exfalso
        rcases hne with ⟨p, hp⟩
        rcases Finset.mem_insert.mp (hsub hp) with h | h
        · exact hb (h ▸ hp)
        · exact ht (Finset.mem_singleton.mp h ▸ hp)
    · rintro (rfl | rfl | rfl)
      · refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
        · intro i j hi _
          exact absurd (Finset.mem_singleton.mp hi) (top_ne_bot i v₀)
        · rw [hP₀, Set.mem_singleton_iff, Finset.image_singleton, proj_bot]
      · refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
        · intro i j _ hj
          exact absurd (Finset.mem_singleton.mp hj) (bot_ne_top j v₀)
        · rw [hP₀, Set.mem_singleton_iff, Finset.image_singleton, proj_top]
      · refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro i j hi hj
          have hi' : i = v₀ := by
            rcases Finset.mem_insert.mp hi with h | h
            · exact absurd h (top_ne_bot i v₀)
            · exact top_inj (Finset.mem_singleton.mp h)
          have hj' : j = v₀ := by
            rcases Finset.mem_insert.mp hj with h | h
            · exact bot_inj h
            · exact absurd (Finset.mem_singleton.mp h) (bot_ne_top j v₀)
          rw [hi', hj']
        · rw [hP₀, Set.mem_singleton_iff, Finset.image_insert, Finset.image_singleton,
            proj_bot, proj_top, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  have hs_mem : ({top v₀} : Finset (Fin (n + n))) ∈ (prismComplex P₀).faces :=
    (hmem_iff _).mpr (Or.inr (Or.inl rfl))
  have ht_mem : ({bot v₀, top v₀} : Finset (Fin (n + n))) ∈ (prismComplex P₀).faces :=
    (hmem_iff _).mpr (Or.inr (Or.inr rfl))
  have hst : ({top v₀} : Finset (Fin (n + n))) ⊂ {bot v₀, top v₀} := by
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro heq
      have : bot v₀ ∈ ({top v₀} : Finset (Fin (n + n))) := heq ▸ Finset.mem_insert_self _ _
      exact bot_ne_top v₀ v₀ (Finset.mem_singleton.mp this)
  have hcard : ({bot v₀, top v₀} : Finset (Fin (n + n))).card =
      ({top v₀} : Finset (Fin (n + n))).card + 1 := by
    rw [Finset.card_pair (bot_ne_top v₀ v₀), Finset.card_singleton]
  have huniq : ∀ u ∈ (prismComplex P₀).faces,
      ({top v₀} : Finset (Fin (n + n))) ⊂ u → u = {bot v₀, top v₀} := by
    intro u hu hlt
    rcases (hmem_iff u).mp hu with rfl | rfl | rfl
    · exfalso
      have : top v₀ ∈ ({bot v₀} : Finset (Fin (n + n))) := hlt.le (Finset.mem_singleton_self _)
      exact top_ne_bot v₀ v₀ (Finset.mem_singleton.mp this)
    · exact absurd hlt (lt_irrefl _)
    · rfl
  obtain ⟨P, hstep, hP⟩ := exists_elementaryCollapse (prismComplex P₀) hs_mem ht_mem hst hcard huniq
  refine ⟨P, hstep, ?_⟩
  rw [hP]
  ext τ
  simp only [Set.mem_sdiff, hmem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hnot⟩
    · rfl
    · exact absurd (Or.inl rfl) hnot
    · exact absurd (Or.inr rfl) hnot
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro (h | h)
    · have : bot v₀ ∈ ({top v₀} : Finset (Fin (n + n))) := h ▸ Finset.mem_singleton_self _
      exact bot_ne_top v₀ v₀ (Finset.mem_singleton.mp this)
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (bot_ne_top v₀ v₀)] at hc
      omega

end OMA.ZeemanProof

theorem OMA.solution : OMA.R_wp_zeeman_conjecture_R1.H1 := by
  intro n K hn3 _ _ _ ⟨P₀, v₀, hcoll, hP₀⟩
  have hn0 : 0 < n := by omega
  obtain ⟨P, hstep, hP⟩ := OMA.ZeemanProof.prismComplex_singleton_collapse P₀ v₀ hP₀
  refine ⟨n + n, OMA.ZeemanProof.prismComplex K, P,
    OMA.ZeemanProof.prismHomeomorph K, OMA.ZeemanProof.bot v₀,
    OMA.ZeemanProof.piecewiseAffine_forward K,
    OMA.ZeemanProof.piecewiseAffine_backward hn0 K,
    (OMA.ZeemanProof.prismComplex_collapses hcoll).tail hstep, hP⟩
