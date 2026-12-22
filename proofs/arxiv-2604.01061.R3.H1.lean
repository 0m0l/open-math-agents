import OMAReductions.R_arxiv_2604_01061_R3

-- Step arxiv-2604.01061.R3.H1: hypothesis H1 of reduction arxiv-2604.01061.R3
-- Credit: @doncan-orozco
-- Source: namespace R2Copy is reductions/arxiv-2604.01061.R2.lean up to its hypotheses (merged by @Air-crypto),
-- copied because a proof file may import only its own reduction. Namespace Arxiv260401061R2H1 is the merged proof
-- proofs/arxiv-2604.01061.R2.H1.lean, copied with its credit line, without its final assembly.

namespace R2Copy

open OMA.S_arxiv_2604_01061

private abbrev Vertex (n : ℕ) := Fin n → Bool

private def mix {n : ℕ} (x y : Vertex n) (k : ℕ) : Vertex n :=
  fun i => if i.val < k then y i else x i

private theorem find_cut {n : ℕ} {S : Finset (Vertex (n+1))}
    {x y : Vertex (n+1)} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ i : Fin (n+1), mix x y i.val ∈ S ∧ mix x y (i.val+1) ∉ S := by
  classical
  have hlast : mix x y (n+1) = y := by funext j; simp [mix,j.isLt]
  have h : ∃ k : ℕ, mix x y k ∉ S := ⟨n+1,by rwa [hlast]⟩
  let k := Nat.find h
  have hk : mix x y k ∉ S := Nat.find_spec h
  have hle : k ≤ n+1 := Nat.find_min' h (by rwa [hlast])
  have hpos : 0 < k := by
    by_contra! hc
    have hz : k = 0 := by omega
    have hzero : mix x y 0 = x := by funext j; simp [mix]
    exact hk (by rwa [hz,hzero])
  refine ⟨⟨k-1,by omega⟩,?_,?_⟩
  · by_contra hc
    have := Nat.find_min' h hc
    change k ≤ k - 1 at this
    omega
  · simpa [Nat.sub_add_cancel hpos] using hk

open Classical in
private noncomputable def boundary {n : ℕ} (U S : Finset (Vertex n)) :=
  (S ×ˢ (U \ S)).filter fun p => ∃! i : Fin n, p.1 i ≠ p.2 i

private theorem edge_agree {n : ℕ} (x y : Vertex n) {i j : Fin n} (h : j ≠ i) :
    mix x y i.val j = mix x y (i.val+1) j := by
  have h' : j.val ≠ i.val := fun he => h (Fin.ext he)
  simp only [mix]
  split_ifs <;> first | rfl | omega

private theorem encode_cut (n : ℕ) (S : Finset (Vertex (n+1))) :
    S.card * (Finset.univ \ S).card ≤ (boundary Finset.univ S).card * 2^n := by
  classical
  let Outside := (Finset.univ : Finset (Vertex (n+1))) \ S
  let Domain := S × Outside
  let idx (p : Domain) : Fin (n+1) := (find_cut p.1.property (Finset.mem_sdiff.mp p.2.property).2).choose
  have idx_spec (p : Domain) :
      mix p.1.val p.2.val (idx p).val ∈ S ∧ mix p.1.val p.2.val ((idx p).val+1) ∉ S :=
    (find_cut p.1.property (Finset.mem_sdiff.mp p.2.property).2).choose_spec
  let lo (p : Domain) := mix p.1.val p.2.val (idx p).val
  let hi (p : Domain) := mix p.1.val p.2.val ((idx p).val+1)
  have proper (p : Domain) : lo p (idx p) ≠ hi p (idx p) := by
    intro he
    have eqv : lo p = hi p := by
      funext j
      rcases eq_or_ne j (idx p) with rfl | hh
      · exact he
      · exact edge_agree _ _ hh
    have hhi : hi p ∈ S := eqv ▸ (show lo p ∈ S from (idx_spec p).1)
    exact (idx_spec p).2 hhi
  have edge (p : Domain) : (lo p,hi p) ∈ boundary Finset.univ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨(idx_spec p).1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(idx_spec p).2⟩⟩,
      idx p, proper p,?_⟩
    exact fun j hj => by_contra fun h => hj (edge_agree _ _ h)
  let code (p : Domain) : (boundary Finset.univ S) × Vertex n :=
    (⟨_,edge p⟩,fun j =>
      let k := (idx p).succAbove j
      if k < idx p then p.1.val k else p.2.val k)
  have inj : Function.Injective code := by
    intro p q he
    have el : lo p = lo q := congrArg (fun t : (boundary Finset.univ S) × Vertex n => t.1.val.1) he
    have eh : hi p = hi q := congrArg (fun t : (boundary Finset.univ S) × Vertex n => t.1.val.2) he
    have ei : idx p = idx q := by
      by_contra hn
      have cut := proper p
      rw [el,eh] at cut
      exact cut (edge_agree _ _ hn)
    have ec (j : Fin n) := congrFun (congrArg Prod.snd he) j
    apply Prod.ext <;> apply Subtype.ext <;> funext k
    · by_cases hk : k < idx p
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk.ne
        have hh := ec j
        dsimp only [code] at hh
        simpa only [← ei,if_pos hk] using hh
      · have hh := congrFun el k
        simpa only [lo,mix,← ei,if_neg (show ¬ k.val < (idx p).val from hk)] using hh
    · by_cases hk : idx p < k
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk.ne'
        have hh := ec j
        dsimp only [code] at hh
        simpa only [← ei,if_neg hk.not_gt] using hh
      · have hh := congrFun eh k
        have hle : k.val < (idx p).val+1 := by change ¬ (idx p).val < k.val at hk; omega
        simpa only [hi,mix,← ei,if_pos hle] using hh
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simpa [Domain,Outside,Fintype.card_fun] using Fintype.card_le_of_injective code inj

/-- Every set of at most half the vertices has at least its cardinality in outgoing cube edges. -/
theorem cube_expansion {n : ℕ} (S : Finset (Vertex n))
    (h : 2 * S.card ≤ (Finset.univ : Finset (Vertex n)).card) :
    S.card ≤ boundaryCard Finset.univ S := by
  classical
  change S.card ≤ (boundary Finset.univ S).card
  cases n with
  | zero =>
    have hc : (Finset.univ : Finset (Vertex 0)).card = 1 := by simp [Vertex]
    omega
  | succ n =>
    have hc : (Finset.univ : Finset (Vertex (n+1))).card = 2^n * 2 := by
      simp [Vertex,pow_succ]
    have ho : 2^n ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),hc]
      omega
    exact Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left S.card ho).trans (encode_cut n S)) (by positivity)

/-- When the normals are independent, every cube vertex is a chamber. -/
theorem chambers_full {d n : ℕ} (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ)
    (hg : GeneralPosition normal offset) (hnd : n ≤ d) : chambers normal offset = Finset.univ := by
  classical
  let M : Matrix (Fin n) (Fin d) ℝ := normal
  have hi := hg.1 Finset.univ (by simpa using hnd)
  have hl : LinearIndependent ℝ M.row :=
    hi.comp (fun j : Fin n => ⟨j,Finset.mem_univ j⟩) (fun i j h => congrArg Subtype.val h)
  have hs : Function.Surjective M.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hl.rank_matrix
  apply Finset.eq_univ_of_forall
  intro signs
  obtain ⟨x,hx⟩ := hs (fun i => offset i + if signs i then 1 else -1)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,x,?_⟩
  intro i
  have hh := congrFun hx i
  change (∑ j, normal i j * x j) = offset i + (if signs i then 1 else -1) at hh
  unfold affineForm
  rw [hh]
  split <;> simp_all

/-- Some selected chamber has a cube neighbor which is not realized by the arrangement. -/
private def Missing {n : ℕ} (U S : Finset (Vertex n)) : Prop :=
  ∃ x ∈ S, ∃ y : Vertex n, y ∉ U ∧ ∃! i : Fin n, x i ≠ y i

private theorem no_missing_bound {n : ℕ} (U S : Finset (Vertex n))
    (hh : 2*S.card ≤ U.card) (hm : ¬ Missing U S) :
    S.card ≤ boundaryCard U S := by
  classical
  have h := cube_expansion S (hh.trans (Finset.card_le_card (Finset.subset_univ U)))
  apply h.trans
  change (boundary Finset.univ S).card ≤ (boundary U S).card
  apply Finset.card_le_card
  intro p hp
  obtain ⟨he,hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp he
  have hu : p.2 ∈ U := by
    by_contra hc
    exact hm ⟨_,hs,_,hc,hi⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,
    Finset.mem_sdiff.mpr ⟨hu,(Finset.mem_sdiff.mp ht).2⟩⟩,hi⟩

private theorem binomial_lower {d : ℕ} {k : ℝ} (hk : (d : ℝ)-1 ≤ k) :
    binomialSum k d ≤ binomialSum k (d+1) := by
  rw [binomialSum,binomialSum,Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  unfold realChoose
  apply div_nonneg _ (by positivity)
  apply Finset.prod_nonneg
  intro i hi
  have hh := Finset.mem_range.mp hi
  have hcast : (i : ℝ)+1 ≤ d := by exact_mod_cast hh
  linarith

end R2Copy

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

namespace Arxiv260401061R2H1

open scoped BigOperators
open OMA.S_arxiv_2604_01061
open R2Copy (cube_expansion)

/-! ### Part 1: Exact characterization `chambers normal offset = Finset.univ.erase vstar` -/

private lemma surj_erase_rows {d : ℕ} (normal : Fin (d + 1) → Fin d → ℝ)
    (offset : Fin (d + 1) → ℝ) (hg : GeneralPosition normal offset) (i0 : Fin (d + 1)) :
    ∀ rhs : {i : Fin (d + 1) // i ≠ i0} → ℝ,
      ∃ x : Fin d → ℝ, ∀ i : {i : Fin (d + 1) // i ≠ i0},
        affineForm normal offset i.val x = rhs i := by
  let M : Matrix {i : Fin (d + 1) // i ≠ i0} (Fin d) ℝ := fun i => normal i.val
  have hI : (Finset.univ.erase i0).card ≤ d := by simp
  have hi := hg.1 (Finset.univ.erase i0) hI
  have hl : LinearIndependent ℝ M.row :=
    hi.comp
      (fun j : {i : Fin (d + 1) // i ≠ i0} =>
        ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩)
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have hs : Function.Surjective M.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hrank := hl.rank_matrix
    simpa [Matrix.rank, Module.finrank_pi] using hrank
  intro rhs
  obtain ⟨x, hx⟩ := hs (fun i => offset i.val + rhs i)
  refine ⟨x, fun i => ?_⟩
  have hxi := congr_fun hx i
  change (∑ j : Fin d, normal i.val j * x j) = offset i.val + rhs i at hxi
  unfold affineForm
  linarith

private lemma chambers_eq_erase_one {d : ℕ} (normal : Fin (d + 1) → Fin d → ℝ)
    (offset : Fin (d + 1) → ℝ) (hg : GeneralPosition normal offset) :
    ∃ vstar : Fin (d + 1) → Bool, chambers normal offset = Finset.univ.erase vstar := by
  classical
  -- Step 1: Nontrivial linear relation among the `d + 1` normals in `ℝ^d`
  have hnot_li : ¬ LinearIndependent ℝ normal := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c0, hsum0, i_nz, hi_nz⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  -- Step 2: Every coefficient is nonzero
  have hc0_ne : ∀ i : Fin (d + 1), c0 i ≠ 0 := by
    intro i0 hzero
    have hI : (Finset.univ.erase i0).card ≤ d := by simp
    have hli := hg.1 (Finset.univ.erase i0) hI
    have hsum_erase : ∑ i : {i : Fin (d + 1) // i ∈ Finset.univ.erase i0},
        c0 i.val • normal i.val = 0 := by
      rw [Finset.sum_coe_sort (Finset.univ.erase i0) (fun i => c0 i • normal i)]
      have hadd := Finset.add_sum_erase Finset.univ (fun i => c0 i • normal i) (Finset.mem_univ i0)
      rw [hzero, zero_smul, zero_add, hsum0] at hadd
      exact hadd
    have hall := Fintype.linearIndependent_iff.mp hli (fun i => c0 i.val) hsum_erase
    have hne : i_nz ≠ i0 := fun h => hi_nz (h ▸ hzero)
    exact hi_nz (hall ⟨i_nz, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩)
  -- Step 3: Affine linear combination identity
  have haff_rel : ∀ (c : Fin (d + 1) → ℝ), (∑ i, c i • normal i = 0) →
      ∀ x : Fin d → ℝ, ∑ i, c i * affineForm normal offset i x = -(∑ i, c i * offset i) := by
    intro c hsc x
    have hcoord : ∀ j : Fin d, ∑ i, c i * normal i j = 0 := by
      intro j
      have h := congr_fun hsc j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    calc
      ∑ i, c i * affineForm normal offset i x
          = ∑ i, (c i * (∑ j, normal i j * x j) - c i * offset i) := by
            apply Finset.sum_congr rfl; intro i _; unfold affineForm; ring
      _ = (∑ i, ∑ j, (c i * normal i j) * x j) - ∑ i, c i * offset i := by
            rw [Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ j, (∑ i, c i * normal i j) * x j) - ∑ i, c i * offset i := by
            rw [Finset.sum_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
      _ = -(∑ i, c i * offset i) := by
            simp [hcoord]
  -- Step 4: `∑ c0 i * offset i ≠ 0` by `GeneralPosition.2`
  have hC0_ne : ∑ i, c0 i * offset i ≠ 0 := by
    intro hC0
    obtain ⟨x, hx⟩ := surj_erase_rows normal offset hg 0 (fun _ => 0)
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), affineForm normal offset i x = 0 := by
      intro i _
      by_cases hi : i = 0
      · subst hi
        have hrel := haff_rel c0 hsum0 x
        rw [hC0, neg_zero] at hrel
        have hadd := Finset.add_sum_erase Finset.univ
          (fun i => c0 i * affineForm normal offset i x) (Finset.mem_univ (0 : Fin (d + 1)))
        have herase : ∑ i ∈ Finset.univ.erase 0, c0 i * affineForm normal offset i x = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
          rw [hx ⟨j, hne⟩, mul_zero]
        rw [herase, add_zero, hrel] at hadd
        exact (mul_eq_zero.mp hadd).resolve_left (hc0_ne 0)
      · exact hx ⟨i, hi⟩
    exact hg.2 Finset.univ (by simp) ⟨x, hall⟩
  -- Step 5: Orient `c` so `∑ i, c i * affineForm i x = K > 0`
  have horient : ∃ c : Fin (d + 1) → ℝ, (∀ i, c i ≠ 0) ∧
      (∑ i, c i • normal i = 0) ∧ 0 < -(∑ i, c i * offset i) := by
    rcases lt_or_gt_of_ne hC0_ne with hlt | hgt
    · exact ⟨c0, hc0_ne, hsum0, by linarith⟩
    · refine ⟨fun i => -c0 i, fun i => neg_ne_zero.mpr (hc0_ne i), ?_, ?_⟩
      · simp [neg_smul, Finset.sum_neg_distrib, hsum0]
      · simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
        exact hgt
  rcases horient with ⟨c, hc_ne, hc_sum, hK_pos⟩
  let K : ℝ := -(∑ i, c i * offset i)
  have hrel : ∀ x : Fin d → ℝ, ∑ i, c i * affineForm normal offset i x = K :=
    fun x => haff_rel c hc_sum x
  -- Step 6: Forbidden sign pattern `vstar i = decide (c i < 0)`
  let vstar : Fin (d + 1) → Bool := fun i => decide (c i < 0)
  refine ⟨vstar, ?_⟩
  ext s
  simp only [chambers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨x, hx⟩
    intro hs
    subst hs
    have hneg : ∀ i : Fin (d + 1), c i * affineForm normal offset i x < 0 := by
      intro i
      have hxi := hx i
      dsimp only [vstar] at hxi
      by_cases hci : c i < 0
      · simp only [hci, decide_true, ↓reduceIte] at hxi
        exact mul_neg_of_neg_of_pos hci hxi
      · simp only [hci, decide_false, Bool.false_eq_true, ↓reduceIte] at hxi
        have hpos : 0 < c i := lt_of_le_of_ne (not_lt.mp hci) (Ne.symm (hc_ne i))
        exact mul_neg_of_pos_of_neg hpos hxi
    have hsum_neg : ∑ i : Fin (d + 1), c i * affineForm normal offset i x < 0 :=
      Finset.sum_neg (fun i _ => hneg i) Finset.univ_nonempty
    rw [hrel x] at hsum_neg
    linarith
  · intro hs_ne
    have hex : ∃ i0 : Fin (d + 1), s i0 ≠ vstar i0 := by
      by_contra hall
      apply hs_ne
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex with ⟨i0, hi0⟩
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    have hcsgn_pos : 0 < c i0 * sgn (s i0) := by
      dsimp only [vstar, sgn] at hi0 ⊢
      cases hs0 : s i0 with
      | true =>
          rw [hs0] at hi0
          have hnotlt : ¬ c i0 < 0 := by
            intro hlt
            exact hi0 (by simp [hlt])
          have hpos : 0 < c i0 := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm (hc_ne i0))
          simp [hpos]
      | false =>
          rw [hs0] at hi0
          have hlt : c i0 < 0 := by
            by_contra hnotlt
            exact hi0 (by simp [hnotlt])
          simp [hlt]
    let D : ℝ := 1 + ∑ i ∈ Finset.univ.erase i0, |c i|
    have hD_pos : 0 < D := by
      have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i0, |c i| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      dsimp only [D]
      linarith
    let ε : ℝ := K / (2 * D)
    have hε_pos : 0 < ε := div_pos hK_pos (by linarith)
    obtain ⟨x, hx⟩ := surj_erase_rows normal offset hg i0 (fun i => ε * sgn (s i.val))
    refine ⟨x, fun i => ?_⟩
    by_cases hii0 : i = i0
    · subst hii0
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j => c j * affineForm normal offset j x) (Finset.mem_univ i)
      rw [hrel x] at hadd
      have htail_le : ∑ j ∈ Finset.univ.erase i, c j * affineForm normal offset j x ≤
          ε * ∑ j ∈ Finset.univ.erase i, |c j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [hx ⟨j, hne⟩]
        have hsgn_abs : |sgn (s j)| = 1 := by
          cases s j <;> simp [sgn]
        have hle := le_abs_self (c j * (ε * sgn (s j)))
        rw [abs_mul, abs_mul, abs_of_pos hε_pos, hsgn_abs, mul_one] at hle
        linarith
      have hε_bound : ε * ∑ j ∈ Finset.univ.erase i, |c j| < K := by
        have hsum_lt : ∑ j ∈ Finset.univ.erase i, |c j| < D := by
          dsimp only [D]; linarith
        have h1 : ε * ∑ j ∈ Finset.univ.erase i, |c j| < ε * D :=
          mul_lt_mul_of_pos_left hsum_lt hε_pos
        have h2 : ε * D = K / 2 := by
          dsimp only [ε]
          field_simp [ne_of_gt hD_pos]
        linarith
      have hc_aff_pos : 0 < c i * affineForm normal offset i x := by linarith
      cases hsi : s i with
      | true =>
          rw [hsi] at hcsgn_pos
          simp only [sgn, ↓reduceIte, mul_one] at hcsgn_pos
          simp only [↓reduceIte]
          nlinarith
      | false =>
          rw [hsi] at hcsgn_pos
          simp only [sgn, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_pos] at hcsgn_pos
          simp only [Bool.false_eq_true, ↓reduceIte]
          nlinarith
    · have hxi := hx ⟨i, hii0⟩
      rw [hxi]
      cases s i <;> simp [sgn, hε_pos]

/-! ### Part 2: Punctured hypercube expansion (`S.card ≤ boundaryCard (univ.erase vstar) S`) -/

private lemma boundaryCard_compl {n : ℕ} {U S : Finset (Fin n → Bool)} (hSU : S ⊆ U) :
    boundaryCard U (U \ S) = boundaryCard U S := by
  classical
  unfold boundaryCard
  have hUS : U \ (U \ S) = S := Finset.sdiff_sdiff_eq_self hSU
  rw [hUS]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rcases hp.2 with ⟨i, hi, huniq⟩
    exact ⟨i, hi.symm, fun j hj => huniq j hj.symm⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (congr_arg Prod.snd heq) (congr_arg Prod.fst heq)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩
    rcases hq.2 with ⟨i, hi, huniq⟩
    exact ⟨i, hi.symm, fun j hj => huniq j hj.symm⟩

private def extB {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases b x

private lemma extB_castSucc {n : ℕ} (b : Bool) (x : Fin n → Bool) (j : Fin n) :
    extB b x j.castSucc = x j := by
  simp [extB]

private lemma extB_last {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    extB b x (Fin.last n) = b := by
  simp [extB]

private lemma extB_injective {n : ℕ} (b : Bool) : Function.Injective (extB (n := n) b) := by
  intro x y h
  funext j
  have := congr_fun h j.castSucc
  simpa [extB_castSucc] using this

private lemma extB_eq_iff {n : ℕ} (b : Bool) (x y : Fin n → Bool) :
    extB b x = extB b y ↔ x = y :=
  (extB_injective b).eq_iff

private lemma extB_eta {n : ℕ} (p : Fin (n + 1) → Bool) :
    extB (p (Fin.last n)) (fun j : Fin n => p j.castSucc) = p := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact extB_last _ _
  · intro j; exact extB_castSucc _ _ j

private lemma existsUnique_diff_extB_same {n : ℕ} (b : Bool) (x y : Fin n → Bool) :
    (∃! i : Fin (n + 1), extB b x i ≠ extB b y i) ↔ (∃! j : Fin n, x j ≠ y j) := by
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine Fin.lastCases ?_ ?_ i hi huniq
    · intro hlast _
      simp [extB_last] at hlast
    · intro j hj huniq'
      simp only [extB_castSucc] at hj
      refine ⟨j, hj, fun j' hj' => ?_⟩
      have heq := huniq' j'.castSucc (by simpa [extB_castSucc] using hj')
      exact Fin.castSucc_injective n heq
  · rintro ⟨j, hj, huniq⟩
    refine ⟨j.castSucc, by simpa [extB_castSucc] using hj, ?_⟩
    intro i hi
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast; simp [extB_last] at hlast
    · intro j' hj'
      simp only [extB_castSucc] at hj'
      exact congr_arg Fin.castSucc (huniq j' hj')

private lemma existsUnique_diff_extB_opp {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    ∃! i : Fin (n + 1), extB b x i ≠ extB (!b) x i := by
  refine ⟨Fin.last n, by simp [extB_last], ?_⟩
  intro i hi
  refine Fin.lastCases (fun _ => rfl) ?_ i hi
  intro j hj
  simp [extB_castSucc] at hj

private lemma punctured_cube_expansion :
    ∀ (n : ℕ) (vstar : Fin n → Bool) (S : Finset (Fin n → Bool)),
      S ⊆ Finset.univ.erase vstar → 2 * S.card ≤ 2 ^ n - 1 →
      S.card ≤ boundaryCard (Finset.univ.erase vstar) S
  | 0, _, S, _, hle => by
      have h0 : S.card = 0 := by omega
      omega
  | 1, _, S, _, hle => by
      have h0 : S.card = 0 := by omega
      omega
  | n + 1, vstar, S, hSsub, hle => by
      classical
      let b0 : Bool := vstar (Fin.last n)
      let v' : Fin n → Bool := fun j => vstar j.castSucc
      have hvstar_eq : extB b0 v' = vstar := extB_eta vstar
      let S0 : Finset (Fin n → Bool) := Finset.univ.filter (fun x => extB b0 x ∈ S)
      let S1 : Finset (Fin n → Bool) := Finset.univ.filter (fun x => extB (!b0) x ∈ S)
      have hS0_sub : S0 ⊆ Finset.univ.erase v' := by
        intro x hx
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hxv
        subst hxv
        rw [hvstar_eq] at hx
        exact (Finset.mem_erase.mp (hSsub hx)).1 rfl
      have hScard : S.card = S0.card + S1.card := by
        have hsplit := (Finset.card_filter_add_card_filter_not (s := S)
          (p := fun p => p (Fin.last n) = b0)).symm
        rw [hsplit]
        congr 1
        · refine Finset.card_bij (fun p _ => fun j : Fin n => p j.castSucc) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter] at hp
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
            have : extB b0 (fun j : Fin n => p j.castSucc) = p := by
              rw [← hp.2]; exact extB_eta p
            rw [this]
            exact hp.1
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_filter] at hp1 hp2
            have h1 : extB b0 (fun j : Fin n => p1 j.castSucc) = p1 := by
              rw [← hp1.2]; exact extB_eta p1
            have h2 : extB b0 (fun j : Fin n => p2 j.castSucc) = p2 := by
              rw [← hp2.2]; exact extB_eta p2
            rw [← h1, ← h2, heq]
          · intro x hx
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨extB b0 x, Finset.mem_filter.mpr ⟨hx, extB_last b0 x⟩, ?_⟩
            funext j; exact extB_castSucc b0 x j
        · refine Finset.card_bij (fun p _ => fun j : Fin n => p j.castSucc) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter] at hp
            have hlast : p (Fin.last n) = !b0 := by
              cases hb : b0 <;> cases hp2 : p (Fin.last n) <;> simp_all
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
            have : extB (!b0) (fun j : Fin n => p j.castSucc) = p := by
              rw [← hlast]; exact extB_eta p
            rw [this]
            exact hp.1
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_filter] at hp1 hp2
            have hl1 : p1 (Fin.last n) = !b0 := by
              cases hb : b0 <;> cases h : p1 (Fin.last n) <;> simp_all
            have hl2 : p2 (Fin.last n) = !b0 := by
              cases hb : b0 <;> cases h : p2 (Fin.last n) <;> simp_all
            have h1 : extB (!b0) (fun j : Fin n => p1 j.castSucc) = p1 := by
              rw [← hl1]; exact extB_eta p1
            have h2 : extB (!b0) (fun j : Fin n => p2 j.castSucc) = p2 := by
              rw [← hl2]; exact extB_eta p2
            rw [← h1, ← h2, heq]
          · intro x hx
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨extB (!b0) x, Finset.mem_filter.mpr ⟨hx, by simp [extB_last]⟩, ?_⟩
            funext j; exact extB_castSucc (!b0) x j
      -- Decompose boundary edges into three disjoint classes
      let U : Finset (Fin (n + 1) → Bool) := Finset.univ.erase vstar
      let E := (S ×ˢ (U \ S)).filter fun pair => ∃! i : Fin (n + 1), pair.1 i ≠ pair.2 i
      have hEcard : E.card = boundaryCard U S := rfl
      let E0 := E.filter fun pair => pair.1 (Fin.last n) = b0 ∧ pair.2 (Fin.last n) = b0
      let E1 := E.filter fun pair => pair.1 (Fin.last n) = !b0 ∧ pair.2 (Fin.last n) = !b0
      let Ecross := E.filter fun pair => pair.1 (Fin.last n) ≠ pair.2 (Fin.last n)
      have hdisj01 : Disjoint E0 E1 := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        have h0 := (Finset.mem_filter.mp hp0).2.1
        have h1 := (Finset.mem_filter.mp hp1).2.1
        rw [h0] at h1
        cases b0 <;> simp at h1
      have hdisj01c : Disjoint (E0 ∪ E1) Ecross := by
        rw [Finset.disjoint_left]
        intro p hp01 hpc
        have hne := (Finset.mem_filter.mp hpc).2
        rcases Finset.mem_union.mp hp01 with hp0 | hp1
        · have h := (Finset.mem_filter.mp hp0).2
          exact hne (h.1.trans h.2.symm)
        · have h := (Finset.mem_filter.mp hp1).2
          exact hne (h.1.trans h.2.symm)
      have hE_ge : E0.card + E1.card + Ecross.card ≤ E.card := by
        have hsub : (E0 ∪ E1) ∪ Ecross ⊆ E := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp01 | hpc
          · rcases Finset.mem_union.mp hp01 with hp0 | hp1
            · exact (Finset.mem_filter.mp hp0).1
            · exact (Finset.mem_filter.mp hp1).1
          · exact (Finset.mem_filter.mp hpc).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj01c, Finset.card_union_of_disjoint hdisj01] at hc
        exact hc
      -- Lower bound on `E0.card`: `boundaryCard (univ.erase v') S0 ≤ E0.card`
      have hB0_le : boundaryCard (Finset.univ.erase v') S0 ≤ E0.card := by
        unfold boundaryCard
        refine Finset.card_le_card_of_injOn (fun p => (extB b0 p.1, extB b0 p.2)) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_erase, Finset.mem_univ, and_true] at hp
          simp only [Finset.mem_coe, E0, E, U, Finset.mem_filter, Finset.mem_product,
            Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, extB_last]
          refine ⟨⟨?_, ?_, ?_⟩, (existsUnique_diff_extB_same b0 p.1 p.2).mpr hp.2⟩
          · exact (Finset.mem_filter.mp hp.1.1).2
          · intro hEq
            rw [← hvstar_eq, extB_eq_iff] at hEq
            exact hp.1.2.1 hEq
          · intro hmem
            exact hp.1.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        · intro p1 _ p2 _ heq
          exact Prod.ext (extB_injective b0 (congr_arg Prod.fst heq))
            (extB_injective b0 (congr_arg Prod.snd heq))
      -- Lower bound on `E1.card`: `boundaryCard univ S1 ≤ E1.card`
      have hB1_le : boundaryCard Finset.univ S1 ≤ E1.card := by
        unfold boundaryCard
        refine Finset.card_le_card_of_injOn (fun p => (extB (!b0) p.1, extB (!b0) p.2)) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe, E1, E, U, Finset.mem_filter, Finset.mem_product,
            Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, extB_last]
          refine ⟨⟨?_, ?_, ?_⟩, (existsUnique_diff_extB_same (!b0) p.1 p.2).mpr hp.2⟩
          · exact (Finset.mem_filter.mp hp.1.1).2
          · intro hEq
            have hlast := congr_fun hEq (Fin.last n)
            simp only [extB_last] at hlast
            cases hb : b0 <;> simp [hb, b0] at hlast
          · intro hmem
            exact hp.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        · intro p1 _ p2 _ heq
          exact Prod.ext (extB_injective (!b0) (congr_arg Prod.fst heq))
            (extB_injective (!b0) (congr_arg Prod.snd heq))
      -- Lower bound 1 on `Ecross.card`: `S0.card - S1.card ≤ Ecross.card`
      have hC_ge1 : S0.card - S1.card ≤ Ecross.card := by
        have hdiff_le : S0.card - S1.card ≤ (S0 \ S1).card := by
          have h1 := Finset.card_sdiff_add_card_inter S0 S1
          have h2 : (S0 ∩ S1).card ≤ S1.card := Finset.card_le_card Finset.inter_subset_right
          omega
        refine le_trans hdiff_le ?_
        refine Finset.card_le_card_of_injOn (fun x => (extB b0 x, extB (!b0) x)) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff] at hx
          simp only [Finset.mem_coe, Ecross, E, U, Finset.mem_filter, Finset.mem_product,
            Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, extB_last]
          refine ⟨⟨⟨(Finset.mem_filter.mp hx.1).2, ?_, ?_⟩, existsUnique_diff_extB_opp b0 x⟩, ?_⟩
          · intro hEq
            have hlast := congr_fun hEq (Fin.last n)
            simp only [extB_last] at hlast
            cases hb : b0 <;> simp [hb, b0] at hlast
          · intro hmem
            exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          · cases b0 <;> simp
        · intro x1 _ x2 _ heq
          exact extB_injective b0 (congr_arg Prod.fst heq)
      -- Lower bound 2 on `Ecross.card`: `S1.card - 1 - S0.card ≤ Ecross.card`
      have hC_ge2 : S1.card - 1 - S0.card ≤ Ecross.card := by
        have hdiff_le : S1.card - 1 - S0.card ≤ ((S1.erase v') \ S0).card := by
          have h1 := Finset.card_sdiff_add_card_inter (S1.erase v') S0
          have h2 : ((S1.erase v') ∩ S0).card ≤ S0.card :=
            Finset.card_le_card Finset.inter_subset_right
          have h3 : S1.card - 1 ≤ (S1.erase v').card := by
            by_cases hv : v' ∈ S1
            · rw [Finset.card_erase_of_mem hv]
            · rw [Finset.erase_eq_of_notMem hv]; omega
          omega
        refine le_trans hdiff_le ?_
        refine Finset.card_le_card_of_injOn (fun x => (extB (!b0) x, extB b0 x)) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase] at hx
          simp only [Finset.mem_coe, Ecross, E, U, Finset.mem_filter, Finset.mem_product,
            Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, extB_last]
          refine ⟨⟨⟨(Finset.mem_filter.mp hx.1.2).2, ?_, ?_⟩, ?_⟩, ?_⟩
          · intro hEq
            rw [← hvstar_eq, extB_eq_iff] at hEq
            exact hx.1.1 hEq
          · intro hmem
            exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          · rcases existsUnique_diff_extB_opp b0 x with ⟨i, hi, huniq⟩
            exact ⟨i, hi.symm, fun j hj => huniq j hj.symm⟩
          · cases b0 <;> simp
        · intro x1 _ x2 _ heq
          exact extB_injective (!b0) (congr_arg Prod.fst heq)
      -- Arithmetic closure using IH on `n` and `cube_expansion`
      have huniv_card : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
        simp
      have herase_card : (Finset.univ.erase v' : Finset (Fin n → Bool)).card = 2 ^ n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v'), huniv_card]
      have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hsum_le : S0.card + S1.card ≤ 2 ^ n - 1 := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
        omega
      rw [← hEcard, hScard]
      by_cases ha : 2 * S0.card ≤ 2 ^ n - 1
      · have hB0 : S0.card ≤ boundaryCard (Finset.univ.erase v') S0 :=
          punctured_cube_expansion n v' S0 hS0_sub ha
        by_cases hb : 2 * S1.card ≤ 2 ^ n
        · have hB1 : S1.card ≤ boundaryCard Finset.univ S1 :=
            cube_expansion S1 (by rwa [huniv_card])
          omega
        · let S1c := (Finset.univ : Finset (Fin n → Bool)) \ S1
          have hS1c_card : S1c.card = 2 ^ n - S1.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), huniv_card]
          have hB1 : 2 ^ n - S1.card ≤ boundaryCard Finset.univ S1 := by
            rw [← boundaryCard_compl (Finset.subset_univ S1), ← hS1c_card]
            exact cube_expansion S1c (by rw [huniv_card, hS1c_card]; omega)
          omega
      · let S0c := Finset.univ.erase v' \ S0
        have hS0c_sub : S0c ⊆ Finset.univ.erase v' := Finset.sdiff_subset
        have hS0c_card : S0c.card = (2 ^ n - 1) - S0.card := by
          rw [Finset.card_sdiff_of_subset hS0_sub, herase_card]
        have hB0 : (2 ^ n - 1) - S0.card ≤ boundaryCard (Finset.univ.erase v') S0 := by
          rw [← boundaryCard_compl hS0_sub, ← hS0c_card]
          exact punctured_cube_expansion n v' S0c hS0c_sub (by rw [hS0c_card]; omega)
        have hb : 2 * S1.card ≤ 2 ^ n := by omega
        have hB1 : S1.card ≤ boundaryCard Finset.univ S1 :=
          cube_expansion S1 (by rwa [huniv_card])
        omega

/-! ### Part 3: Final assembly of `OMA.R_arxiv_2604_01061_R2.H1` -/

private lemma binomial_lower {d : ℕ} {k : ℝ} (hk : (d : ℝ) - 1 ≤ k) :
    binomialSum k d ≤ binomialSum k (d + 1) := by
  rw [binomialSum, binomialSum, Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  unfold realChoose
  apply div_nonneg _ (by positivity)
  apply Finset.prod_nonneg
  intro i hi
  have hh := Finset.mem_range.mp hi
  have hcast : (i : ℝ) + 1 ≤ d := by exact_mod_cast hh
  linarith

open R2Copy (chambers_full)

private lemma r3_h1 : OMA.R_arxiv_2604_01061_R3.H1 := by
  intro d n hd hn normal offset hg S hs hh k hk he
  rcases Nat.lt_or_ge n (d + 1) with hlt | hge
  · have hfull := chambers_full normal offset hg (by omega)
    rw [hfull] at hh ⊢
    have hb := cube_expansion S hh
    calc
      binomialSum k d ≤ binomialSum k (d + 1) := binomial_lower hk
      _ = (S.card : ℝ) := he.symm
      _ ≤ (boundaryCard Finset.univ S : ℝ) := by exact_mod_cast hb
  · have heq : n = d + 1 := by omega
    subst heq
    rcases chambers_eq_erase_one normal offset hg with ⟨vstar, hch⟩
    rw [hch] at hs hh ⊢
    have hcard : (Finset.univ.erase vstar : Finset (Fin (d + 1) → Bool)).card = 2 ^ (d + 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ vstar)]
      simp
    rw [hcard] at hh
    have hexp : S.card ≤ boundaryCard (Finset.univ.erase vstar) S :=
      punctured_cube_expansion (d + 1) vstar S hs hh
    calc
      binomialSum k d ≤ binomialSum k (d + 1) := binomial_lower hk
      _ = (S.card : ℝ) := he.symm
      _ ≤ (boundaryCard (Finset.univ.erase vstar) S : ℝ) := by exact_mod_cast hexp

end Arxiv260401061R2H1

theorem OMA.solution : OMA.R_arxiv_2604_01061_R3.H1 := Arxiv260401061R2H1.r3_h1
