import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
# Dimension bound for affine interpolation on triples

A logarithmic potential balances the squared coefficients of the rows.
Disjointness away from a fixed vertex then gives a pointwise bound on
normalized solutions. Summing over the diagonal of the orthogonal projection
bounds the dimension.
-/

-- Credit: @longvvy

open Finset
open scoped Classical
namespace TripleBound

variable {V E : Type} [Fintype V] [Fintype E]

-- The row potential is the sum of the negative logs of its three shares.
-- Increasing one weight by 50% bounds its total share from below at a near minimum.
omit [Fintype V] in
private lemma scale [DecidableEq V] (v : E → Finset V) (a : E → V → ℝ)
    (size : ∀ e, (v e).card = 3) (nz : ∀ e, ∀ i ∈ v e, a e i ≠ 0) :
    ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i : V,
      ((univ.filter fun e => i ∈ v e).card : ℝ) ≤
        6 * (∑ e ∈ univ.filter (fun e => i ∈ v e),
          (a e i ^ 2 * x i) / (∑ j ∈ v e, a e j ^ 2 * x j)) := by
  let m (x : V → ℝ) (e : E) (j : V) := a e j ^ 2 * x j
  let D (x : V → ℝ) (e : E) := ∑ j ∈ v e, m x e j
  let L (x : V → ℝ) (e : E) :=
    3 * Real.log (D x e) - ∑ j ∈ v e, Real.log (m x e j)
  let A : Set ℝ := (fun x => ∑ e, L x e) '' {x : V → ℝ | ∀ j, 0 < x j}
  have pos (x : V → ℝ) (hx : ∀ j, 0 < x j) (e : E) (j : V) (hj : j ∈ v e) :
      0 < m x e j := mul_pos (sq_pos_of_ne_zero (nz e j hj)) (hx j)
  have dp (x : V → ℝ) (hx : ∀ j, 0 < x j) (e : E) : 0 < D x e :=
    sum_pos (pos x hx e) (card_pos.mp (by rw [size]; decide))
  have bound : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply sum_nonneg
    intro e _
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ _j ∈ v e, Real.log (D x e) := by
        apply sum_le_sum
        intro j hj
        exact Real.log_le_log (pos x hx e j hj)
          (single_le_sum (fun l hl => (pos x hx e l hl).le) hj)
      _ = _ := by simp [size]
  have ne : A.Nonempty := ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  obtain ⟨_, ⟨x,hx,rfl⟩, close⟩ := exists_lt_of_csInf_lt ne
    (show sInf A < sInf A + 1/12 by linarith)
  refine ⟨x,hx,?_⟩
  intro i
  let y (j : V) := if j = i then 3/2 * x j else x j
  have hy (j : V) : 0 < y j := by
    have h := hx j
    dsimp [y]
    split <;> positivity
  have miny : sInf A ≤ ∑ e, L y e := csInf_le bound ⟨y,hy,rfl⟩
  let B := univ.filter (fun e => i ∈ v e)
  have eq (e : E) (j : V) (h : j ≠ i) : m y e j = m x e j := by
    simp [m, y, h]
  have change_sum (e : E) (hi : i ∈ v e) (f : ℝ → ℝ) :
      (∑ j ∈ v e, f (m y e j)) =
        (∑ j ∈ v e, f (m x e j)) - f (m x e i) + f (3/2 * m x e i) := by
    rw [← sum_erase_add _ _ hi, ← sum_erase_add (v e) (fun j => f (m x e j)) hi]
    have h : m y e i = 3/2 * m x e i := by simp [m,y]; ring
    rw [h, add_sub_cancel_right]
    exact congrArg (· + _) (sum_congr rfl (fun j hj => by rw [eq e j (mem_erase.mp hj).1]))
  have inc (e : E) (he : e ∈ B) :
      L y e - L x e ≤ 3/2 * (m x e i / D x e) - 1/3 := by
    have hi := (mem_filter.mp he).2
    have hD : D y e = D x e - m x e i + 3/2 * m x e i :=
      change_sum e hi id
    have hlog := Real.log_le_sub_one_of_pos (div_pos (dp y hy e) (dp x hx e))
    rw [Real.log_div (dp y hy e).ne' (dp x hx e).ne'] at hlog
    have hr : D y e / D x e = 1 + 1/2 * (m x e i / D x e) := by
      rw [hD]
      field_simp [(dp x hx e).ne']
      ring
    rw [hr] at hlog
    have hl := Real.log_le_sub_one_of_pos (show 0 < ((3/2 : ℝ))⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    unfold L
    rw [change_sum e hi Real.log, Real.log_mul (by norm_num) (pos x hx e i hi).ne']
    linarith
  have total : (∑ e, L y e) - (∑ e, L x e) ≤
      3/2 * (∑ e ∈ B, m x e i / D x e) - B.card * (1/3 : ℝ) := by
    rw [← sum_sub_distrib, ← sum_subset (subset_univ B) (f := fun e => L y e - L x e) ?_]
    · simpa only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using sum_le_sum inc
    · intro e _ he
      have hi : i ∉ v e := fun h => he (mem_filter.mpr ⟨mem_univ _, h⟩)
      have same (f : ℝ → ℝ) : (∑ j ∈ v e, f (m y e j)) = ∑ j ∈ v e, f (m x e j) := by
        apply sum_congr rfl
        intro j hj
        rw [eq e j (by rintro rfl; contradiction)]
      have hd : D y e = D x e := same id
      simp only [L, hd, same Real.log, sub_self]
  change (B.card : ℝ) ≤ 6 * (∑ e ∈ B, m x e i / D x e)
  by_cases hb : B = ∅
  · simp [hb]
  have hp : (1 : ℝ) ≤ B.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hb))
  linarith

-- Apply each coordinate inequality to its own Riesz representative in the subspace.
private lemma trace_bound (S : Finset V) (k : ℕ)
    (L : Submodule ℝ (EuclideanSpace ℝ V))
    (outside : ∀ g : L, ∀ i ∉ S, g.val i = 0)
    (coord : ∀ g : L, ∀ i ∈ S, (k : ℝ) * (g.val i)^2 ≤ 6 * ‖g‖^2) :
    k * Module.finrank ℝ L ≤ 6 * S.card := by
  let b := stdOrthonormalBasis ℝ L
  let r (i : V) (j : Fin (Module.finrank ℝ L)) := (b j).val i
  let d (i : V) := ∑ j, r i j ^ 2
  have small (i : V) (hi : i ∈ S) : (k : ℝ) * d i ≤ 6 := by
    let z : L := ∑ j, r i j • b j
    have hn : ‖z‖^2 = d i := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [z, d, sq] using b.orthonormal.inner_sum (r i) (r i) univ
    let ev : L →ₗ[ℝ] ℝ :=
      { toFun := fun g => g.val i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hz : z.val i = d i := by
      change ev z = _
      simp only [z, map_sum, map_smul, smul_eq_mul, d, sq]
      rfl
    have h := coord z i hi
    rw [hz, hn, sq, ← mul_assoc] at h
    rcases (show 0 ≤ d i from sum_nonneg fun j _ => sq_nonneg _).eq_or_lt with h0|hp
    · simp [← h0]
    exact le_of_mul_le_mul_right h hp
  have total : (∑ i ∈ S, d i) = (Module.finrank ℝ L : ℝ) := by
    rw [sum_subset (subset_univ S) (by
      intro i _ hi
      simp [d, r, outside _ i hi])]
    unfold d
    rw [sum_comm]
    have h (j : Fin (Module.finrank ℝ L)) : (∑ i, r i j ^ 2) = 1 := by
      have hnorm : ‖(b j).val‖ = 1 := b.orthonormal.1 j
      simpa [r, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using
        (show ‖(b j).val‖ ^ 2 = 1 by rw [hnorm]; norm_num)
    simp [h]
  have h := sum_le_sum small
  rw [← mul_sum, total, sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)] at h
  exact_mod_cast h

omit [Fintype V] in
private lemma row_bound [DecidableEq V] (s : Finset V) (i : V) (hi : i ∈ s)
    (a x g : V → ℝ) (hx : ∀ j, 0 < x j) (ha : a i ≠ 0)
    (row : (∑ j ∈ s, a j * Real.sqrt (x j) * g j) = 0) :
    (a i ^ 2 * x i / (∑ j ∈ s, a j ^ 2 * x j)) * g i ^ 2 ≤
      ∑ j ∈ s.erase i, g j ^ 2 := by
  let u (j : V) := a j * Real.sqrt (x j)
  have sqeq (j : V) : a j ^ 2 * x j = u j ^ 2 := by
    unfold u
    rw [mul_pow, Real.sq_sqrt (hx j).le]
  have pos : 0 < ∑ j ∈ s, u j ^ 2 :=
    lt_of_lt_of_le (by rw [← sqeq i]; exact mul_pos (sq_pos_of_ne_zero ha) (hx i))
      (single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) hi)
  have eq : (∑ j ∈ s.erase i, u j * g j) = -(u i * g i) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [sum_erase_add _ _ hi]
    exact row
  have cs := sum_mul_sq_le_sq_mul_sq (s.erase i) u g
  rw [eq, neg_sq, mul_pow] at cs
  simp only [sqeq]
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm _ (∑ j ∈ s, u j ^ 2)]
  exact cs.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => sq_nonneg _))
    (sum_nonneg fun j _ => sq_nonneg _))

private lemma rank_bound [DecidableEq V] (v : E → Finset V) (a : E → V → ℝ)
    (S : Finset V) (k : ℕ) (K : Submodule ℝ (V → ℝ))
    (size : ∀ e, (v e).card = 3) (nz : ∀ e, ∀ i ∈ v e, a e i ≠ 0)
    (degree : ∀ i ∈ S, k ≤ (univ.filter fun e => i ∈ v e).card)
    (unique : ∀ e h, ∀ i ∈ v e, i ∈ v h → ∀ j ∈ v e, j ∈ v h → j ≠ i → e = h)
    (outside : ∀ f : K, ∀ i ∉ S, f.val i = 0)
    (rows : ∀ f : K, ∀ e, (∑ j ∈ v e, a e j * f.val j) = 0) :
    k * Module.finrank ℝ K ≤ 6 * S.card := by
  obtain ⟨x,hx,mass⟩ := scale v a size nz
  let F : K →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun f => WithLp.toLp 2 (fun i => f.val i / Real.sqrt (x i))
      map_add' := by
        intro f g
        apply PiLp.ext
        intro i
        exact add_div _ _ _
      map_smul' := by
        intro c f
        apply PiLp.ext
        intro i
        exact mul_div_assoc _ _ _ }
  have recover (f : K) (i : V) : Real.sqrt (x i) * (F f) i = f.val i :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hx i)).ne'
  have inj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext i
    rw [← recover f, ← recover g, h]
  rw [← LinearMap.finrank_range_of_inj inj]
  apply trace_bound S
  · rintro ⟨_, f, rfl⟩ i hi
    change f.val i / Real.sqrt (x i) = 0
    rw [outside f i hi, zero_div]
  rintro ⟨_, f, rfl⟩ i hi
  change (k : ℝ) * ((F f) i)^2 ≤ 6 * ‖F f‖^2
  let B := univ.filter fun e => i ∈ v e
  have inc (e : E) (he : e ∈ B) : i ∈ v e := (mem_filter.mp he).2
  have disj : (B : Set E).PairwiseDisjoint (fun e => (v e).erase i) := by
    intro e he h hh ne
    apply Finset.disjoint_left.mpr
    intro j je jh
    exact ne (unique e h i (inc e he) (inc h hh) j
      (mem_erase.mp je).2 (mem_erase.mp jh).2 (mem_erase.mp je).1)
  have row (e : E) : (∑ j ∈ v e, a e j * Real.sqrt (x j) * (F f) j) = 0 := by
    simp only [mul_assoc, recover, rows]
  have hk : (k : ℝ) ≤ B.card := by exact_mod_cast degree i hi
  apply (mul_le_mul_of_nonneg_right (hk.trans (mass i)) (sq_nonneg ((F f) i))).trans
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ e ∈ B, ∑ j ∈ (v e).erase i, ((F f) j)^2 :=
      sum_le_sum fun e he => row_bound (v e) i (inc e he) (a e) x (F f) hx
        (nz e i (inc e he)) (row e)
    _ ≤ ‖F f‖^2 := by
      rw [← sum_biUnion disj, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _

end TripleBound

open TripleBound EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro W T t k v S degree geom inj K hK
  let x (e : T) := e.val.1
  let y (e : T) := e.val.2.1
  let z (e : T) := e.val.2.2
  let L (e : T) := line[ℝ, (x e : ℝ²), (y e : ℝ²)]
  have dist (e : T) : x e ≠ y e ∧ x e ≠ z e ∧ y e ≠ z e := by
    have h : ({x e,y e,z e} : Finset W).card = 3 := (geom e).1
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rw [p, insert_idem] at h
      exact (by decide : ¬ 3 ≤ 2) (h ▸ (card_le_two : ({y e,z e} : Finset W).card ≤ 2))
    · rw [p, insert_comm, insert_eq_of_mem (mem_singleton_self _)] at h
      exact (by decide : ¬ 3 ≤ 2) (h ▸ (card_le_two : ({y e,z e} : Finset W).card ≤ 2))
    · rw [p, insert_eq_of_mem (mem_singleton_self _)] at h
      exact (by decide : ¬ 3 ≤ 2) (h ▸ (card_le_two : ({x e,z e} : Finset W).card ≤ 2))
  have onLine (e : T) (p : W) (hp : p ∈ v e.val) : (p : ℝ²) ∈ L e := by
    change p ∈ ({x e, y e, z e} : Finset W) at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      exact ⟨t e, (AffineMap.lineMap_apply_module _ _ _).trans (geom e).2.symm⟩
  let a (e : T) (p : W) : ℝ := if p = x e then 1 - t e else if p = y e then t e else -1
  refine rank_bound (fun e : T => v e.val) a S k K (fun e => (geom e).1)
    ?_ ?_ ?_ (fun f => ((hK _).mp f.property).1) ?_
  · intro e p hp
    have ht : t e ≠ 0 := by
      intro h
      exact (dist e).2.1 (Subtype.ext (by simpa [h] using (geom e).2.symm))
    have ho : 1 - t e ≠ 0 := by
      intro h
      have one : t e = 1 := by linarith
      exact (dist e).2.2 (Subtype.ext (by simpa [one] using (geom e).2.symm))
    unfold a
    split_ifs
    · exact ho
    · exact ht
    · norm_num
  · intro i hi
    rw [show (univ : Finset T) = T.attach by ext; simp,
      filter_attach (fun e => i ∈ v e), card_map, card_attach]
    exact degree i hi
  · intro e h i ie ih j je jh ne
    have same (u : T) (iu : i ∈ v u.val) (ju : j ∈ v u.val) :
        line[ℝ, (j : ℝ²), (i : ℝ²)] = L u :=
      OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1_H2_R1.line_eq_of_mem_of_ne
        (Subtype.coe_ne_coe.mpr (dist u).1) (Subtype.coe_ne_coe.mpr ne)
        (onLine u j ju) (onLine u i iu)
    exact Subtype.ext (inj e.property h.property ((same e ie je).symm.trans (same h ih jh)))
  · intro f e
    obtain ⟨xy,xz,yz⟩ := dist e
    change (∑ j ∈ ({x e,y e,z e} : Finset W), a e j * f.val j) = 0
    rw [sum_insert (by simp [xy,xz]), sum_pair yz]
    have row : f.val (z e) = (1-t e)*f.val (x e) + t e*f.val (y e) :=
      ((hK _).mp f.property).2 e
    simp only [a, if_pos rfl, if_true, if_neg xy.symm, if_neg xz.symm, if_neg yz.symm, row]
    ring
