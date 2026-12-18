import OMAStatements.S_arxiv_2410_16660
import Mathlib

-- Credit: @para1lel
-- The sparsification principle is inspired by Bennett, Hhan, Li and
-- Stephens-Davidowitz, arXiv:2610.14380, §3. Here the shell is centred at zero.
namespace OMA.R_arxiv_2410_16660_R1

open OMA.S_arxiv_2410_16660

/-- Find a shell with exponentially more points than the open ball it bounds.
The radius can be anywhere in the spectrum. The ball includes the origin. -/
def H1 : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (r : ℝ)
      (B G : Finset (EuclideanSpace ℝ (Fin n))),
      DiscreteTopology L ∧ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n))) = ⊤ ∧ 0 < r ∧
      (∀ x, x ∈ B ↔ x ∈ L ∧ ‖x‖ < r) ∧
      (∀ x ∈ G, x ∈ L ∧ ‖x‖ = r) ∧
      9 * b ^ n * B.card ≤ (G.card : ℝ)

/-- Finite modular selection. No forbidden nonzero point is a multiple of
any marked point modulo qL. A random linear form on L/qL kills each marked
point with probability at least 1/q. Conditional on this, the union bound
for the forbidden points costs at most half the mass. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (B G : Finset (EuclideanSpace ℝ (Fin n))) (q : ℕ),
    DiscreteTopology L → q.Prime → 2 * B.card < q → G.Nonempty →
    (∀ x ∈ B, x ∈ L) → (∀ x ∈ G, x ∈ L) →
    (∀ x ∈ B, x ≠ 0 → ∀ g ∈ G, ∀ a : ℤ, ∀ z ∈ L, (q : ℤ) • z ≠ x + a • g) →
    ∃ (K : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (S : Finset (EuclideanSpace ℝ (Fin n))),
      K ≤ L ∧ (∀ x ∈ L, (q : ℤ) • x ∈ K) ∧ (∀ x ∈ B, x ∈ K → x = 0) ∧
      S ⊆ G ∧ (∀ x ∈ S, x ∈ K) ∧ G.card ≤ 2 * q * S.card

variable {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
  {r : ℝ} {B : Finset (EuclideanSpace ℝ (Fin n))}

/-- An unmarked direction on the sphere cannot lie on any line through a
short lattice point. Both signs of that point belong to the open ball. -/
private lemma off_line (hB : ∀ x, x ∈ B ↔ x ∈ L ∧ ‖x‖ < r)
    {g : EuclideanSpace ℝ (Fin n)} (hg : ‖g‖ = r)
    (hout : ∀ x ∈ B, (r / ‖x‖) • x ≠ g)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B) (hx0 : x ≠ 0) (a : ℝ) : a • x ≠ g := by
  intro he
  have hr : r = |a| * ‖x‖ := by rw [← hg, ← he, norm_smul, Real.norm_eq_abs]
  have hd : r / ‖x‖ = |a| := by rw [hr, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx0)]
  rcases le_total 0 a with h | h
  · exact hout x hx (by rw [hd, abs_of_nonneg h, he])
  · have hn : -x ∈ B := (hB _).2 ⟨L.neg_mem ((hB x).1 hx).1, by
      rw [norm_neg]; exact ((hB x).1 hx).2⟩
    exact hout (-x) hn (by rw [norm_neg, hd, abs_of_nonpos h, neg_smul, smul_neg, neg_neg, he])

/-- If x and g became collinear mod q, rounding the g-component of the
first |B|+1 multiples of (x + a g)/q would give |B|+1 distinct points of B. -/
private lemma separate (hB : ∀ x, x ∈ B ↔ x ∈ L ∧ ‖x‖ < r)
    {q : ℕ} (hq : 2 * B.card < q) {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ B) (hx0 : x ≠ 0) (hg : g ∈ L) (hgr : ‖g‖ = r)
    (hoff : ∀ t : ℝ, t • x ≠ g) (a : ℤ) (z : EuclideanSpace ℝ (Fin n))
    (hz : z ∈ L) : (q : ℤ) • z ≠ x + a • g := by
  intro he
  have hq' : (2 : ℝ) * B.card < q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hq'
  have hx' := ((hB x).1 hx).2
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hx'
  let c := (q : ℝ)⁻¹ * (a : ℝ)
  have hz' : z = (q : ℝ)⁻¹ • x + c • g := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ a, Int.cast_natCast] at he
    rw [← inv_smul_smul₀ hqp.ne' z, he, smul_add, smul_smul]
  let f (i : ℕ) := (i : ℤ) • z - round ((i : ℝ) * c) • g
  let d (i : ℕ) := (i : ℝ) * c - (round ((i : ℝ) * c) : ℝ)
  have hf (i : ℕ) : f i = ((i : ℝ) / q) • x + d i • g := by
    dsimp [f, d]
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ (round _),
      Int.cast_natCast, hz', smul_add, smul_smul, smul_smul, sub_smul, div_eq_mul_inv, add_sub_assoc]
  have hm : Set.MapsTo f (↑(Finset.range (B.card + 1)) : Set ℕ) ↑B := by
    intro i hi
    have hi' : i ≤ B.card := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hi'' : (i : ℝ) / q < 1 / 2 := (div_lt_iff₀ hqp).mpr (by
      linarith [show (i : ℝ) ≤ B.card by exact_mod_cast hi'])
    apply (hB _).2
    refine ⟨L.sub_mem (L.smul_mem _ hz) (L.smul_mem _ hg), ?_⟩
    rw [hf]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (i : ℝ) / q),
      Real.norm_eq_abs, hgr]
    have hd : |d i| ≤ 1 / 2 := abs_sub_round _
    linarith [mul_le_mul_of_nonneg_left hx'.le (by positivity : 0 ≤ (i : ℝ) / q),
      mul_lt_mul_of_pos_right hi'' hr, mul_le_mul_of_nonneg_right hd hr.le]
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  rw [hf, hf] at heq
  let u := (i : ℝ) / q - (j : ℝ) / q
  let v := d j - d i
  have huv : u • x = v • g := by
    dsimp [u, v]
    rw [sub_smul, sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
  have hu : u ≠ 0 := sub_ne_zero.mpr (fun h => hij (Nat.cast_injective (R := ℝ)
    ((div_left_inj' hqp.ne').mp h)))
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, zero_smul] at huv
    exact (smul_ne_zero hu hx0) huv
  apply hoff (v⁻¹ * u)
  rw [← smul_smul, huv, inv_smul_smul₀ hv]

/-- A full-rank discrete subgroup has a real independent integer basis.
Finiteness of its shortest shell is needed because `Set.ncard` vanishes
on infinite sets. -/
private lemma recover (K : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology K]
    [IsZLattice ℝ K] (S : Finset (EuclideanSpace ℝ (Fin n))) (hr : 0 < r)
    (hs : ∀ x ∈ S, x ∈ K ∧ ‖x‖ = r)
    (hmin : ∀ x ∈ K, x ≠ 0 → r ≤ ‖x‖) :
    ∃ (k : ℕ) (A : Fin k → EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ A ∧
      S.card ≤ kissingNumber (Submodule.span ℤ (Set.range A)) := by
  have hfinite := ZLattice.module_finite ℝ K
  have hfree := ZLattice.module_free ℝ K
  let e := Module.finBasis ℤ K
  refine ⟨_, e.ofZLatticeBasis ℝ K, (e.ofZLatticeBasis ℝ K).linearIndependent, ?_⟩
  have hspan : Submodule.span ℤ (Set.range ⇑(e.ofZLatticeBasis ℝ K)) = K := by
    have h := congrArg (Submodule.map K.subtype) e.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h
    rw [show ⇑(e.ofZLatticeBasis ℝ K) = K.subtype ∘ e from
      funext fun i => Module.Basis.ofZLatticeBasis_apply ℝ K e i]
    exact h
  rw [hspan]
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy⟩ := hne
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp ((hs y hy).2.trans_ne hr.ne')
    have hclosed : IsClosed (K : Set (EuclideanSpace ℝ (Fin n))) :=
      AddSubgroup.isClosed_of_discrete (H := K.toAddSubgroup)
    have hdisc : IsDiscrete (K : Set (EuclideanSpace ℝ (Fin n))) :=
      isDiscrete_iff_discreteTopology.mpr inferInstance
    have hfin := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).inter_left hclosed).finite
      (hdisc.mono Set.inter_subset_left)
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (hfin.subset ?_)
    · intro x hx
      obtain ⟨hxK, hxr⟩ := hs x hx
      exact ⟨hxK, norm_ne_zero_iff.mp (hxr.trans_ne hr.ne'), fun w hw hw0 =>
        hxr.le.trans (hmin w hw hw0)⟩
    · intro x hx
      refine ⟨hx.1, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm ((hx.2.2 y (hs y hy).1 hy0).trans (hs y hy).2.le) (hmin x hx.1 hx.2.1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private lemma count {b : ℝ} (hb : 1 < b) (n m t p q s : ℕ) (hm : 0 < m)
    (hG : 9 * b ^ n * m ≤ (t : ℝ)) (hp : t ≤ p + m)
    (hq : q ≤ 2 * (2 * m)) (hs : p ≤ 2 * q * s) : b ^ n ≤ (s : ℝ) := by
  have hp' : (t : ℝ) ≤ p + (m : ℝ) := by exact_mod_cast hp
  have hs' : (p : ℝ) ≤ 2 * (2 * (2 * (m : ℝ))) * s := by
    exact_mod_cast hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ hm'
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n) hb.le) hm'.le]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_16660.main := by
  classical
  rintro ⟨b, hb, h⟩ cut
  refine ⟨b, hb, fun N => ?_⟩
  obtain ⟨n, hn, L, r, B, G, hdisc, hspan, hr, hB, hG, hsize⟩ := h N
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨0, (hB 0).mpr ⟨L.zero_mem, by simpa using hr⟩⟩
  let D := B.image fun x => (r / ‖x‖) • x
  let P := G \ D
  have hcount : G.card ≤ P.card + B.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hp : P.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hle : (G.card : ℝ) ≤ B.card := by exact_mod_cast (show G.card ≤ B.card by omega)
    have hm : 0 < (B.card : ℝ) := by exact_mod_cast hpos
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n) hb.le) hm.le]
  obtain ⟨q, hprime, hq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * B.card) (by omega)
  have hP : ∀ x ∈ P, x ∈ L ∧ ‖x‖ = r := fun x hx => hG x (Finset.mem_sdiff.mp hx).1
  have hsep : ∀ x ∈ B, x ≠ 0 → ∀ g ∈ P, ∀ a : ℤ, ∀ z ∈ L, (q : ℤ) • z ≠ x + a • g := by
    intro x hx hx0 g hg
    apply separate hB hq hx hx0 (hP g hg).1 (hP g hg).2
    apply off_line hB (hP g hg).2 _ hx hx0
    exact fun y hy he => (Finset.mem_sdiff.mp hg).2 (Finset.mem_image.mpr ⟨y, hy, he⟩)
  obtain ⟨K, S, hKL, hqL, havoid, hSP, hSK, hs⟩ := cut n L B P q hdisc hprime hq hp
    (fun x hx => ((hB x).mp hx).1) (fun x hx => (hP x hx).1) hsep
  have hdL : DiscreteTopology L := hdisc
  have hdK : DiscreteTopology K := DiscreteTopology.of_continuous_injective
    (f := Set.inclusion (show (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ L from hKL))
    (by fun_prop) (Set.inclusion_injective _)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have htK : IsZLattice ℝ K := by
    constructor
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro x hx
    apply (Submodule.smul_mem_iff_of_isUnit _ (isUnit_iff_ne_zero.mpr hq0)).mp
    apply Submodule.subset_span
    change (q : ℝ) • x ∈ K
    rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul]
    exact hqL x hx
  have hmin : ∀ x ∈ K, x ≠ 0 → r ≤ ‖x‖ := by
    intro x hx hx0
    exact le_of_not_gt fun hlt => hx0 (havoid x ((hB x).mpr ⟨hKL hx, hlt⟩) hx)
  obtain ⟨k, A, hA, hkiss⟩ := recover K S hr
    (fun x hx => ⟨hSK x hx, (hP x (hSP hx)).2⟩) hmin
  refine ⟨n, hn, k, A, hA, (count hb n _ _ _ _ _ hpos hsize hcount hq' hs).trans ?_⟩
  exact_mod_cast hkiss

end OMA.R_arxiv_2410_16660_R1
