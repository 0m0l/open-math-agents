import FormalConjectures.ErdosProblems.«633»

/-!
An arithmetic classification by squared side lengths. It is infinitary. For each nonsquare
and each integer bound one needs a finite system of strict tests on the squared lengths.
The tests are generated independently of the input triangle. Only squared side lengths
appear as real inputs. For fixed n, B, m and S the integer entries to check lie between
-B(m+1) and B(m+1). Thus each certificate uses finitely many comparisons, linear in the
squared lengths since they are nonnegative. This gives a countable intersection of
effectively specified open sets, without asserting a finite decision procedure.

The proof uses barycentric change of basis, quantitative rounding, and compactness.
-/

open Affine Matrix EuclideanGeometry Filter Topology
open scoped Congruent
noncomputable section
namespace ShapeTests

abbrev J := Fin 3
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Tri := Triangle ℝ Plane
abbrev Mat := Matrix J J ℝ
abbrev Idx (n : ℕ) := Bool × Fin n × J × J
abbrev Data (n : ℕ) := Idx n → ℝ

variable {n : ℕ}

def mat (X : Data n) (b : Bool) (i : Fin n) : Mat :=
  Matrix.of fun r s => X (b,i,r,s)

def lengths (T : Tri) : Mat :=
  Matrix.of fun r s => dist (T.points r) (T.points s) * dist (T.points r) (T.points s)

def form (D A : Mat) (r s : J) : ℝ :=
  ∑ a, ∑ b, (A r a - A s a) * (A r b - A s b) * D a b

def total (v : J → ℝ) := ∑ i, max 0 (v i)

def probe (v : J → ℝ) (j : J) : ℝ :=
  (max 0 (v j) + (max 1 (total v) - total v) / 3) / max 1 (total v)

def fits (e : ℝ) (v : J → ℝ) : Prop := ∀ k, -e ≤ v k ∧ v k ≤ 1 + e

def edge (e : ℝ) (v : J → ℝ) : Prop := ∃ k, v k ≤ e ∨ 1 - e ≤ v k

def test (D : Mat) (X : Data n) (e : ℝ) (v : J → ℝ) : Prop :=
  (∀ i r, |(∑ k, mat X false i r k) - 1| ≤ e) ∧
  (∀ i r, fits e (mat X false i r)) ∧
  (∀ i r s, |(mat X false i * mat X true i) r s - (1 : Mat) r s| ≤ e) ∧
  (∀ i j r s, |form D (mat X false i) r s - form D (mat X false j) r s| ≤ e) ∧
  (∃ i, fits e (probe v ᵥ* mat X true i)) ∧
  (∀ i j, i ≠ j → edge e (probe v ᵥ* mat X true i) ∨ edge e (probe v ᵥ* mat X true j))

def mass (D : Mat) : ℝ := ∑ i, ∑ j, |D i j|

def scale (D : Mat) (B : ℕ) : ℝ := 3 + 6 * (B : ℝ) + 16 * B * mass D

def mesh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

def grid (m : ℕ) (Z : Idx n → ℤ) : Data n := fun k => (Z k : ℝ) / ((m : ℝ) + 1)

def liftQ (q : J → ℚ) : J → ℝ := fun j => q j

def excludes (D : Mat) (n B : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Finset (J → ℚ)), ∀ Z : Idx n → ℤ,
    (∀ k, |grid m Z k| ≤ (B : ℝ)) →
    ∃ q ∈ S, ¬ test D (grid m Z) (scale D B * mesh m) (liftQ q)

lemma probe_mem (v : J → ℝ) : (∑ j, probe v j) = 1 ∧ ∀ j, probe v j ∈ Set.Icc 0 1 := by
  have hd : 0 < max 1 (total v) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs : (∑ j, probe v j) = 1 := by
    simp only [probe, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, J, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_one_iff_eq hd.ne']
    change total v + (↑(3 : ℕ) : ℝ) * _ / 3 = _
    push_cast
    ring
  have hp : ∀ j, 0 ≤ probe v j := fun j => div_nonneg
    (add_nonneg (le_max_left _ _) (div_nonneg (sub_nonneg.mpr (le_max_right _ _))
      (by norm_num))) hd.le
  exact ⟨hs, fun j => ⟨hp j, hs ▸ (Finset.single_le_sum
    (f := probe v) (fun k _ => hp k) (Finset.mem_univ j))⟩⟩

lemma probe_fixed {v : J → ℝ} (hs : (∑ j, v j) = 1) (hp : ∀ j, v j ∈ Set.Icc 0 1) :
    probe v = v := by
  have h : total v = 1 := by simpa [total, fun j => max_eq_right (hp j).1] using hs
  ext j
  simp [probe, h, max_eq_right (hp j).1]

def basis (T : Tri) : AffineBasis J ℝ Plane :=
  ⟨T.points, T.independent, T.span_eq_top (by simp [Plane])⟩

lemma coords_combo (T : Tri) (v : J → ℝ) (hv : ∑ j, v j = 1) :
    (basis T).coords (Finset.univ.affineCombination ℝ T.points v) = v := by
  ext j
  exact (basis T).coord_apply_combination_of_mem (Finset.mem_univ j) hv

lemma membership (T : Tri) (x : Plane) (I : Set ℝ) :
    x ∈ T.setInterior I ↔ ∀ j, (basis T).coords x j ∈ I := by
  constructor
  · rintro ⟨v, hv, hp, rfl⟩
    rw [coords_combo T v hv]
    exact hp
  · intro hp
    exact ⟨(basis T).coords x, (basis T).sum_coord_apply_eq_one x, hp,
      (basis T).affineCombination_coord_eq_self x⟩

def pack (T : Tri) (U : Fin n → Tri) : Data n :=
  fun p => if p.1 then (basis (U p.2.1)).toMatrix (basis T) p.2.2.1 p.2.2.2
    else (basis T).toMatrix (basis (U p.2.1)) p.2.2.1 p.2.2.2

lemma shape (T U : Tri) (r s : J) :
    form (lengths T) ((basis T).toMatrix (basis U)) r s =
    -2 * (dist (U.points r) (U.points s) * dist (U.points r) (U.points s)) := by
  have h := dist_affineCombination (basis T) ((basis T).sum_coord_apply_eq_one (U.points r))
    ((basis T).sum_coord_apply_eq_one (U.points s))
  dsimp only at h
  rw [AffineBasis.affineCombination_coord_eq_self, AffineBasis.affineCombination_coord_eq_self] at h
  change _ = -form (lengths T) ((basis T).toMatrix (basis U)) r s / 2 at h
  linarith

lemma closed_iff (T : Tri) (x : Plane) :
    x ∈ T.closedInterior ↔ fits 0 ((basis T).coords x) := by
  simpa only [Simplex.closedInterior, fits, neg_zero, add_zero, Set.mem_Icc] using membership T x (Set.Icc 0 1)

lemma outside_iff (T : Tri) (x : Plane) :
    x ∉ T.interior ↔ edge 0 ((basis T).coords x) := by
  change ¬ x ∈ T.setInterior (Set.Ioo 0 1) ↔ _
  rw [membership]
  simp only [Set.mem_Ioo, edge, sub_zero, not_forall, not_and_or, not_lt]

lemma child_subset (T U : Tri) (h : ∀ r, U.points r ∈ T.closedInterior) :
    U.closedInterior ⊆ T.closedInterior := by
  rintro _ ⟨w, hw, hp, rfl⟩
  apply (membership T _ (Set.Icc 0 1)).mpr
  intro j
  change (basis T).coord j _ ∈ _
  rw [Finset.map_affineCombination _ _ _ hw, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  have hc (r : J) := (membership T _ _).mp (h r) j
  constructor
  · exact Finset.sum_nonneg fun r _ => mul_nonneg (hp r).1 (hc r).1
  · exact (Finset.sum_le_sum (g := w) fun r _ =>
      mul_le_of_le_one_right (hp r).1 (hc r).2).trans hw.le

lemma from_cut {T : Tri} (hc : Erdos633.IsCuttable n T) :
    ∃ X : Data n, ∀ v, test (lengths T) X 0 v := by
  obtain ⟨U, hsim, hd, hu⟩ := hc
  refine ⟨pack T U, fun v => ?_⟩
  have hA (i : Fin n) : mat (pack T U) false i = (basis T).toMatrix (basis (U i)) := rfl
  have hB (i : Fin n) : mat (pack T U) true i = (basis (U i)).toMatrix (basis T) := rfl
  let x := Finset.univ.affineCombination ℝ T.points (probe v)
  have hx : x ∈ T.closedInterior := ⟨_, (probe_mem v).1, (probe_mem v).2, rfl⟩
  have hv (i : Fin n) : probe v ᵥ* mat (pack T U) true i = (basis (U i)).coords x := by
    rw [hB, ← (basis (U i)).toMatrix_vecMul_coords (basis T) x]
    rw [show (basis T).coords x = probe v from coords_combo T _ (probe_mem v).1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r
    rw [hA, AffineBasis.toMatrix_row_sum_one, sub_self, abs_zero]
  · intro i r
    apply (closed_iff T ((U i).points r)).mp
    rw [← hu]
    exact Set.mem_iUnion.mpr ⟨i, (U i).point_mem_closedInterior r⟩
  · intro i r s
    rw [hA, hB, AffineBasis.toMatrix_mul_toMatrix, sub_self, abs_zero]
  · intro i j r s
    rw [hA, hA, shape, shape, congruent_iff_dist_eq.mp (hsim i j) r s, sub_self, abs_zero]
  · rw [← hu] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, by rw [hv]; exact (closed_iff _ _).mp hi⟩
  · intro i j hij
    rw [hv, hv, ← outside_iff, ← outside_iff]
    exact or_iff_not_imp_left.mpr fun hi => Set.disjoint_left.mp (hd hij) (not_not.mp hi)

lemma to_cut {T : Tri} {X : Data n} (h : ∀ v, test (lengths T) X 0 v) :
    Erdos633.IsCuttable n T := by
  obtain ⟨hs, hf, hm, he, -, -⟩ := h 0
  have realise (i : Fin n) : ∃ U : Tri,
      (basis T).toMatrix (basis U) = mat X false i ∧
      (basis U).toMatrix (basis T) = mat X true i := by
    let p : J → Plane := fun r => Finset.univ.affineCombination ℝ T.points (mat X false i r)
    have hp : (basis T).toMatrix p = mat X false i := by
      ext r s
      have hr : ∑ k, mat X false i r k = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp (hs i r))
      exact congrFun (coords_combo T _ hr) s
    have hinv : (basis T).toMatrix p * mat X true i = 1 := by
      rw [hp]
      ext r s
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (hm i r s))
    let U : Tri := ⟨p, (basis T).affineIndependent_of_toMatrix_right_inv p hinv⟩
    refine ⟨U, hp, ?_⟩
    have hi : (basis T).toMatrix (basis U) * mat X true i = 1 := hinv
    exact left_inv_eq_right_inv ((basis U).toMatrix_mul_toMatrix (basis T)) hi
  choose U hA hB using realise
  have hsub (i : Fin n) : (U i).closedInterior ⊆ T.closedInterior := by
    apply child_subset
    intro r
    rw [closed_iff]
    change fits 0 ((basis T).toMatrix (basis (U i)) r)
    rw [hA]
    exact hf i r
  have hv {x : Plane} (hx : x ∈ T.closedInterior) (i : Fin n) :
      probe ((basis T).coords x) ᵥ* mat X true i = (basis (U i)).coords x := by
    rw [probe_fixed (v := (basis T).coords x) ((basis T).sum_coord_apply_eq_one x) ((membership T x _).mp hx),
      ← hB, AffineBasis.toMatrix_vecMul_coords]
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i j
    rw [congruent_iff_dist_eq]
    intro r s
    have heq := sub_eq_zero.mp (abs_nonpos_iff.mp (he i j r s))
    rw [← hA, ← hA, shape, shape] at heq
    nlinarith [dist_nonneg (x := (U i).points r) (y := (U i).points s),
      dist_nonneg (x := (U j).points r) (y := (U j).points s)]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hx := hsub i ((U i).interior_subset_closedInterior hi)
    have ho := (h ((basis T).coords x)).2.2.2.2.2 i j hij
    rw [hv hx, hv hx, ← outside_iff, ← outside_iff] at ho
    exact ho.elim (· hi) (· hj)
  · refine Set.Subset.antisymm (Set.iUnion_subset hsub) ?_
    intro x hx
    obtain ⟨i, hi⟩ := (h ((basis T).coords x)).2.2.2.2.1
    rw [hv hx, ← closed_iff] at hi
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

lemma test_closed {W : Type} [TopologicalSpace W] (D : Mat)
    {X : W → Data n} {e : W → ℝ} {v : W → J → ℝ}
    (hX : Continuous X) (he : Continuous e) (hv : Continuous v) :
    IsClosed {w | test D (X w) (e w) (v w)} := by
  have cp (j : J) : Continuous (fun w => probe (v w) j) := by
    unfold probe total
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun w => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have cm (b : Bool) (i : Fin n) (r s : J) : Continuous (fun w => mat (X w) b i r s) :=
    (continuous_apply (b,i,r,s)).comp hX
  have cw (i : Fin n) (j : J) :
      Continuous (fun w => (probe (v w) ᵥ* mat (X w) true i) j) := by
    simp only [vecMul, dotProduct]
    fun_prop
  simp only [test, fits, edge, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_or]
  repeat' first
    | apply IsClosed.inter
    | apply IsClosed.union
    | (apply isClosed_iInter; intro)
    | (apply isClosed_iUnion_of_finite; intro)
    | apply isClosed_le
  all_goals try simp only [form, Matrix.mul_apply]
  all_goals fun_prop

lemma excluded {D : Mat} {B : ℕ} (h : ¬ ∃ X : Data n, ∀ v, test D X 0 v) :
    excludes D n B := by
  let K : Set (Data n) := Set.Icc (fun _ => -(B : ℝ)) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc
  let F : (J → ℚ) → Set (Data n) := fun q => {X | test D X 0 (liftQ q)}
  have hF (q) : IsClosed (F q) :=
    test_closed D continuous_id continuous_const continuous_const
  have hh : K ∩ ⋂ q, F q = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro X ⟨-, hX⟩
    refine h ⟨X, ?_⟩
    have hd : DenseRange liftQ := DenseRange.piMap (f := fun _ : J => (Rat.cast : ℚ → ℝ))
      (fun _ => Rat.denseRange_cast)
    exact fun v => hd.induction_on (p := test D X 0) v
      (test_closed D continuous_const continuous_const continuous_id) (Set.mem_iInter.mp hX)
  obtain ⟨S, hS⟩ := hK.elim_finite_subfamily_closed F hF hh
  by_contra hc
  unfold excludes at hc
  push Not at hc
  choose Z hZ ht using fun m => hc m S
  let x : ℕ → Data n := fun m => grid m (Z m)
  have hx (m) : x m ∈ K :=
    ⟨fun k => (abs_le.mp (hZ m k)).1, fun k => (abs_le.mp (hZ m k)).2⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  suffices a ∈ K ∩ ⋂ q ∈ S, F q by rw [hS] at this; exact this
  refine ⟨ha, Set.mem_iInter.mpr fun q => Set.mem_iInter.mpr fun hq => ?_⟩
  have hmesh : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun m => scale D B * mesh (φ m)) atTop (𝓝 0) := by
    simpa using (hmesh.comp hφ.tendsto_atTop).const_mul (scale D B)
  have cl : IsClosed {z : Data n × ℝ | test D z.1 z.2 (liftQ q)} :=
    test_closed D continuous_fst continuous_snd continuous_const
  exact cl.mem_of_tendsto (hlim.prodMk_nhds he) (Eventually.of_forall fun m => ht (φ m) q hq)

lemma sum3 {f g : J → ℝ} {a : ℝ} (h : ∀ j, |f j - g j| ≤ a) :
    |(∑ j, f j) - ∑ j, g j| ≤ 3 * a := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [J, nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ a (fun j _ => h j)

lemma prod_bound {x y z w a b : ℝ} (h₁ : |x - y| ≤ a) (h₂ : |z - w| ≤ a)
    (hx : |x| ≤ b) (hw : |w| ≤ b) : |x * z - y * w| ≤ 2 * b * a := by
  calc
    _ = |x * (z - w) + (x - y) * w| := by congr 1; ring
    _ ≤ |x * (z - w)| + |(x - y) * w| := abs_add_le _ _
    _ ≤ b * a + a * b := by
      have hb := (abs_nonneg _).trans hx
      have ha := (abs_nonneg _).trans h₁
      rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

lemma diff_bound {x y z w a : ℝ} (h₁ : |x - y| ≤ a) (h₂ : |z - w| ≤ a) :
    |(x - z) - (y - w)| ≤ 2 * a := by
  rw [show x - z - (y - w) = x - y - (z - w) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

lemma form_bound {A C : Mat} {a b : ℝ} (D : Mat)
    (hd : ∀ r s, |A r s - C r s| ≤ a)
    (ha : ∀ r s, |A r s| ≤ b) (hc : ∀ r s, |C r s| ≤ b) (r s : J) :
    |form D A r s - form D C r s| ≤ 8 * b * a * mass D := by
  unfold form mass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hb {x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) : |x - y| ≤ 2 * b :=
    (abs_sub _ _).trans ((add_le_add hx hy).trans (by linarith))
  exact (prod_bound (diff_bound (hd r i) (hd s i)) (diff_bound (hd r j) (hd s j))
    (hb (ha r i) (ha s i)) (hb (hc r j) (hc s j))).trans (by apply le_of_eq; ring)

lemma stable {X Y : Data n} {D : Mat} {v : J → ℝ} {B : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hx : ∀ k, |X k| ≤ B) (hy : ∀ k, |Y k| ≤ B)
    (hd : ∀ k, |X k - Y k| ≤ a) (ht : test D Y 0 v) :
    test D X (scale D B * a) v := by
  obtain ⟨hs, hf, hm, he, ⟨i₀, hi₀⟩, ho⟩ := ht
  have hp : 0 ≤ mass D := by unfold mass; positivity
  have h₁ : 3 * a ≤ scale D B * a := by
    apply mul_le_mul_of_nonneg_right _ ha
    unfold scale
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have h₂ : 3 * (2 * (B : ℝ) * a) ≤ scale D B * a := by
    unfold scale
    linarith [show 0 ≤ (B : ℝ) * mass D * a by positivity]
  have h₃ : 2 * (8 * (B : ℝ) * a * mass D) ≤ scale D B * a := by
    unfold scale
    linarith [show 0 ≤ (B : ℝ) * a by positivity]
  have h₄ : a ≤ scale D B * a := by linarith
  have hv (i : Fin n) (j : J) :
      |(probe v ᵥ* mat X true i) j - (probe v ᵥ* mat Y true i) j| ≤ scale D B * a := by
    simp only [vecMul, dotProduct]
    refine (sum3 fun k => ?_).trans h₁
    rw [← mul_sub, abs_mul, abs_of_nonneg ((probe_mem v).2 k).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((probe_mem v).2 k).2).trans (hd _)
  have hfit {w z : J → ℝ} (hw : fits 0 z) (hdw : ∀ j, |w j - z j| ≤ scale D B * a) :
      fits (scale D B * a) w := by
    intro j
    obtain ⟨l, u⟩ := hw j
    obtain ⟨l', u'⟩ := abs_le.mp (hdw j)
    constructor <;> linarith
  have hedge {i : Fin n} (hh : edge 0 (probe v ᵥ* mat Y true i)) :
      edge (scale D B * a) (probe v ᵥ* mat X true i) := by
    obtain ⟨k, hk⟩ := hh
    obtain ⟨l, u⟩ := abs_le.mp (hv i k)
    exact ⟨k, hk.imp (fun h => by linarith) (fun h => by linarith)⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨i₀, hfit hi₀ (hv _)⟩, fun i j h => (ho i j h).imp hedge hedge⟩
  · intro i r
    rw [← sub_eq_zero.mp (abs_nonpos_iff.mp (hs i r))]
    exact (sum3 fun k => hd (false,i,r,k)).trans h₁
  · exact fun i r => hfit (hf i r) fun k => (hd _).trans h₄
  · intro i r s
    rw [← sub_eq_zero.mp (abs_nonpos_iff.mp (hm i r s)), Matrix.mul_apply, Matrix.mul_apply]
    exact (sum3 fun k => prod_bound (hd (false,i,r,k)) (hd (true,i,k,s))
      (hx _) (hy _)).trans h₂
  · intro i j r s
    have herr (l : Fin n) := form_bound (A := mat X false l) (C := mat Y false l) D
      (fun u w => hd (false,l,u,w)) (fun u w => hx _) (fun u w => hy _) r s
    have hdif := diff_bound (herr i) (herr j)
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp (he i j r s)), sub_self, sub_zero] at hdif
    exact hdif.trans h₃

lemma round_bound (x : ℝ) (m : ℕ) :
    |(⌊x * ((m : ℝ) + 1)⌋ : ℝ) / ((m : ℝ) + 1) - x| ≤ mesh m := by
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have h (y : ℝ) : y / ((m : ℝ) + 1) - x = (y - x * (m + 1)) / (m + 1) := by
    field_simp
  rw [h, abs_div, abs_of_pos hp]
  unfold mesh
  apply div_le_div_of_nonneg_right _ hp.le
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x * ((m : ℝ) + 1))],
    by linarith [Int.floor_le (x * ((m : ℝ) + 1))]⟩

lemma no_exclusion {D : Mat} {X : Data n} (h : ∀ v, test D X 0 v) :
    ∃ B, ¬ excludes D n B := by
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun k => |X k|)
  obtain ⟨B, hB⟩ := exists_nat_gt (b + 1)
  refine ⟨B, ?_⟩
  rintro ⟨m, S, hS⟩
  let Z : Idx n → ℤ := fun k => ⌊X k * ((m : ℝ) + 1)⌋
  have hr (k) : |grid m Z k - X k| ≤ mesh m := round_bound _ _
  have h₁ : mesh m ≤ 1 := by
    unfold mesh
    exact div_le_self (by norm_num) (by simp)
  have hx (k) : |X k| ≤ b := hb ⟨k, rfl⟩
  have hg (k) : |grid m Z k| ≤ (B : ℝ) := by
    linarith [abs_sub_abs_le_abs_sub (grid m Z k) (X k), hr k, hx k]
  obtain ⟨q, -, hq⟩ := hS Z hg
  exact hq (stable (by unfold mesh; positivity) hg (fun k => by linarith [hx k]) hr (h _))

end ShapeTests

open ShapeTests

/-- A countable intersection of unions of finite strict tests on squared side lengths. -/
def OMA.answer : Set Tri :=
  {T | ∀ n : ℕ, ¬ IsSquare n → ∀ B : ℕ, excludes (lengths T) n B}

theorem OMA.solution : Erdos633.erdos_633.answer = OMA.answer → type_of% @Erdos633.erdos_633 := by
  intro ha T
  rw [ha]
  constructor
  · intro h n hc
    by_contra hn
    obtain ⟨X, hX⟩ := from_cut hc
    obtain ⟨B, hB⟩ := no_exclusion hX
    exact hB (h n hn B)
  · intro h n hn B
    apply excluded
    rintro ⟨X, hX⟩
    exact hn (h n (to_cut hX))
