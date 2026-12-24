import OMAStatements.S_mo_203881

/-!
Source: https://mathoverflow.net/questions/203881
Credit: @Cameron-Lyons (Codex)
-/

namespace OMA.S_mo_203881
open Module Filter
open scoped Topology
noncomputable section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n k : ℕ}

/- The cone test at a singular point. The limiting line w₂ = w₃ = 0
   really is in the Zariski closure of the secants. -/
open MvPolynomial in
lemma quartic_cone (w : Fin 4 → ℂ) : joins w ↔ w 1 * w 2 = w 3 ^ 2 := by
  constructor
  · intro hw
    have h := hw (X 1 * X 2 - X 3 ^ 2) (by
      intro s r u v
      simp [ray]
      ring)
    simpa [sub_eq_zero] using h
  intro hw f hf
  by_cases h₂ : w 2 = 0
  · have h₃ : w 3 = 0 := by simpa [h₂] using hw.symm
    let l : ℂ → Fin 4 → ℂ := fun t => ![w 0, w 1, w 1 * t^2, w 1 * t]
    have hl : Continuous l := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [l] <;> fun_prop
    have hz : l 0 = w := by funext i; fin_cases i <;> simp [l, h₂, h₃]
    have ht : Tendsto (fun t => eval (l t) f) (𝓝[≠] (0 : ℂ)) (𝓝 (eval w f)) := by
      rw [← hz]
      exact tendsto_nhdsWithin_of_tendsto_nhds (((continuous_eval f).comp hl).tendsto 0)
    apply tendsto_nhds_unique ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have h : l t = ray (w 0 - w 1 / t^2) (w 1 / t^2) 1 t := by
      funext i
      fin_cases i <;> simp [l, ray] <;> field_simp
    exact (h ▸ hf _ _ 1 t : eval (l t) f = 0).symm
  · have h : w = ray (w 0 - w 2 * (w 3 / w 2)^4) (w 2) (w 3 / w 2) 1 := by
      funext i
      fin_cases i <;> simp [ray] <;> field_simp
      exact hw
    rw [h]
    exact hf _ _ _ _

lemma quartic_fibers (S : Set ℂ) (hS : S.Finite) :
    ∃ t u : ℂ, t ∉ S ∧ u ∉ S ∧ t^2 = u^2 ∧ t^4 = u^4 ∧ t^3 ≠ u^3 := by
  obtain ⟨t, ht⟩ := ((hS.union (hS.image fun x => -x)).insert 0).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, not_or] at ht
  refine ⟨t, -t, ht.2.1, fun h => ht.2.2 ⟨-t, h, neg_neg t⟩, by ring, by ring, ?_⟩
  rw [show (-t)^3 = -(t^3) by ring]
  exact Ne.symm (neg_ne_self.mpr (pow_ne_zero _ ht.1))

/- Growth of the homogeneous coordinate spaces under a linear reduction. -/
variable {V W U : Submodule K F} {a : ℕ}

lemma unit_piece (K : Type) [Field K] [Algebra K F] (x : Fin n → F) :
    1 ≤ pieces K x := Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

lemma in_piece (K : Type) [Field K] [Algebra K F] (x : Fin n → F) (i : Fin n) :
    x i ∈ pieces K x := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

lemma fg_piece (K : Type) [Field K] [Algebra K F] (x : Fin n → F) :
    (pieces K x).FG := Submodule.fg_span ((Set.finite_range x).insert 1)

lemma sub_piece [CharZero K] [CharZero F] {x : Fin n → F} {y : Fin k → F}
    (h : ∀ i, y i ∈ Submodule.span ℚ (Set.range x)) : pieces K y ≤ pieces K x := by
  have hs : Submodule.span ℚ (Set.range x) ≤ (pieces K x).restrictScalars ℚ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact in_piece K x i
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact Submodule.one_le.mp (unit_piece K x)
  · exact hs (h i)

def Reduces (V W : Submodule K F) : Prop :=
  ∃ m : ℕ, V ^ (m+1) ≤ W * V ^ m

lemma grow (h : V ^ (a+1) ≤ W * V ^ a) (j : ℕ) :
    V ^ (a+j) ≤ W ^ j * V ^ a := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = V ^ (a+j) * V := by rw [← pow_succ, Nat.add_succ]
      _ ≤ (W ^ j * V ^ a) * V := mul_le_mul_left ih _
      _ = W ^ j * V ^ (a+1) := by rw [mul_assoc, pow_succ]
      _ ≤ W ^ j * (W * V ^ a) := mul_le_mul_right h _
      _ = _ := by rw [← mul_assoc, pow_succ]

lemma Reduces.trans (h : Reduces V W) (i : W ≤ V) (l : Reduces W U) : Reduces V U := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := l
  use a+b
  calc
    _ ≤ W ^ (b+1) * V ^ a := grow ha (b+1)
    _ ≤ (U * W ^ b) * V ^ a := mul_le_mul_left hb _
    _ ≤ (U * V ^ b) * V ^ a :=
      mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' i _) _) _
    _ = U * V ^ (a+b) := by rw [mul_assoc, ← pow_add, add_comm b]

/- Compute in degree j modulo the new coordinates W. If V is spanned by
   W and one element t, every degree-j class is a multiple of t^j. -/
def err (V W : Submodule K F) : ℕ → Submodule K F
  | 0 => ⊥
  | j+1 => W * V ^ j

lemma err_mul (i j : ℕ) : err V W i * V ^ j ≤ err V W (i+j) := by
  cases i with
  | zero => simp [err]
  | succ i => simp [err, Nat.succ_add, pow_add, mul_assoc]

def Residue (V W : Submodule K F) (t : F) (j : ℕ) (u : F) (c : K) : Prop :=
  u ∈ V ^ j ∧ u - c • t ^ j ∈ err V W j

variable {i j : ℕ} {u v t : F} {c d : K}
lemma Residue.one : Residue V W t 0 1 1 := by
  simp [Residue, Submodule.one_le.mp (le_refl (1 : Submodule K F))]

lemma Residue.mul (hx : Residue V W t i u c) (hy : Residue V W t j v d)
    (ht : t ∈ V) : Residue V W t (i+j) (u*v) (c*d) := by
  refine ⟨by rw [pow_add]; exact Submodule.mul_mem_mul hx.1 hy.1, ?_⟩
  have h₁ := err_mul (V := V) (W := W) i j (Submodule.mul_mem_mul hx.2 hy.1)
  have h₂ := err_mul (V := V) (W := W) j i
    (Submodule.mul_mem_mul hy.2 ((V^i : Submodule K F).smul_mem c (V.pow_mem_pow ht i)))
  rw [add_comm j i] at h₂
  rw [show u*v - (c*d) • t^(i+j) =
    (u - c • t^i)*v + (v - d • t^j)*(c • t^i) by
      simp only [Algebra.smul_def, map_mul, pow_add]; ring]
  exact (err V W _).add_mem h₁ h₂

lemma Residue.add (hx : Residue V W t i u c) (hy : Residue V W t i v d) :
    Residue V W t i (u+v) (c+d) := by
  refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
  rw [add_smul, add_sub_add_comm]
  exact Submodule.add_mem _ hx.2 hy.2

lemma Residue.scale (hx : Residue V W t i u c) (d : K) :
    Residue V W t i (d • u) (d*c) := by
  refine ⟨Submodule.smul_mem _ d hx.1, ?_⟩
  rw [mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ d hx.2

lemma Residue.pow (hx : Residue V W t 1 u c) (ht : t ∈ V) (m : ℕ) :
    Residue V W t m (u^m) (c^m) := by
  induction m with
  | zero => simpa using (Residue.one (V := V) (W := W) (t := t))
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul hx ht

lemma residue_monomial {x : Fin n → F} {v : Fin n → K} (ht : t ∈ V)
    (h : ∀ i, Residue V W t 1 (x i) (v i)) (m : Fin n →₀ ℕ) :
    Residue V W t m.degree (m.prod fun i e => x i ^ e) (m.prod fun i e => v i ^ e) := by
  rw [Finsupp.degree_eq_sum, Finsupp.prod_pow, Finsupp.prod_pow]
  induction Finset.univ (α := Fin n) using Finset.induction_on with
  | empty => simpa using (Residue.one (V := V) (W := W) (t := t))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ((h i).pow ht _).mul ih ht

open MvPolynomial in
lemma top_relation {x : Fin n → F} {v : Fin n → K}
    (hV : 1 ≤ V) (hW : 1 ≤ W) (ht : t ∈ V)
    (h : ∀ i, Residue V W t 1 (x i) (v i))
    (f : MvPolynomial (Fin n) K) (hj : f.totalDegree = j+1) :
    aeval x f - eval v (homogeneousComponent (j+1) f) • t^(j+1) ∈ W * V^j := by
  rw [congrArg (aeval x) f.as_sum]
  rw [homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter,
    Finset.sum_smul, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro m hm
  have hd : m.degree ≤ j+1 := hj ▸ le_totalDegree hm
  have hr := (residue_monomial ht h m).scale (coeff m f)
  rw [aeval_monomial, eval_monomial, ← Algebra.smul_def]
  split_ifs with he
  · rw [he] at hr
    exact hr.2
  · rw [zero_smul, sub_zero]
    have hmj : V ^ m.degree ≤ V ^ j := pow_le_pow_right' hV (by omega)
    exact (show V ^ j ≤ W * V ^ j from
      by simpa using mul_le_mul_left hW (V ^ j)) (hmj hr.1)

lemma all_residues {x : Fin n → F} {v : Fin n → K}
    (hW : 1 ≤ W) (ht : t ∈ pieces K x)
    (h : ∀ i, Residue (pieces K x) W t 1 (x i) (v i))
    (m : ℕ) (u : F) (hu : u ∈ pieces K x ^ m) :
    ∃ c, Residue (pieces K x) W t m u c := by
  have base : ∀ w ∈ pieces K x, ∃ c, Residue (pieces K x) W t 1 w c := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      rcases ha with rfl | ⟨l, rfl⟩
      · exact ⟨0, by simpa [Residue, err] using And.intro (Submodule.one_le.mp (unit_piece K x)) (Submodule.one_le.mp hW)⟩
      · exact ⟨_, h l⟩
    | zero => exact ⟨0, by simp [Residue]⟩
    | add a b _ _ ia ib =>
      obtain ⟨c, hc⟩ := ia
      obtain ⟨d, hd⟩ := ib
      exact ⟨_, hc.add hd⟩
    | smul d a _ ia =>
      obtain ⟨c, hc⟩ := ia
      exact ⟨_, hc.scale d⟩
  induction m generalizing u with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨c, by simpa [Algebra.smul_def] using (Residue.one (V := pieces K x) (W := W) (t := t)).scale c⟩
  | succ m ih =>
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro a ha b hb
      obtain ⟨c, hc⟩ := ih a ha
      obtain ⟨d, hd⟩ := base b hb
      exact ⟨_, hc.mul hd ht⟩
    · intro a b ia ib
      obtain ⟨c, hc⟩ := ia
      obtain ⟨d, hd⟩ := ib
      exact ⟨_, hc.add hd⟩

open MvPolynomial in
lemma reduction_of_relation {x : Fin n → F} {v : Fin n → K}
    (hW : 1 ≤ W) (ht : t ∈ pieces K x)
    (h : ∀ i, Residue (pieces K x) W t 1 (x i) (v i))
    (f : MvPolynomial (Fin n) K) (hj : f.totalDegree = j+1) (hf : aeval x f = 0)
    (hc : eval v (homogeneousComponent (j+1) f) ≠ 0) : Reduces (pieces K x) W := by
  have hs := top_relation (unit_piece K x) hW ht h f hj
  rw [hf, zero_sub, Submodule.neg_mem_iff] at hs
  have hp := (W * pieces K x ^ j : Submodule K F).smul_mem
    (eval v (homogeneousComponent (j+1) f))⁻¹ hs
  rw [inv_smul_smul₀ hc] at hp
  refine ⟨j, fun u hu => ?_⟩
  obtain ⟨d, hd⟩ := all_residues hW ht h (j+1) u hu
  simpa only [sub_add_cancel] using
    (W * pieces K x ^ j : Submodule K F).add_mem hd.2 (Submodule.smul_mem _ d hp)

/- A nonzero polynomial has a rational nonvanishing point with all entries
   nonzero. This keeps every change of coordinates defined over ℚ. -/
open MvPolynomial in
lemma rational_direction [CharZero K] {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∃ v : Fin n → ℚ, (∀ i, v i ≠ 0) ∧ eval (fun i => (v i : K)) f ≠ 0 := by
  let g : ℕ → K := fun m => (m : K) + 1
  have hg : Function.Injective g := by
    intro i j h
    exact Nat.cast_injective (add_right_cancel h : (i : K) = j)
  by_contra! h
  apply hf
  apply funext_set (fun _ => Set.range g) (fun _ => Set.infinite_range_of_injective hg)
  intro y hy
  choose a ha using fun i => hy i (Set.mem_univ _)
  have he : y = fun i => (((a i : ℚ) + 1 : ℚ) : K) := by
    funext i
    rw [← ha i]
    simp [g]
  rw [he, map_zero]
  exact h _ (fun i => by positivity)

open MvPolynomial in
lemma leading_ne_zero {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
    (fun m => m.degree)
  change f.totalDegree = m.degree at he
  intro h
  apply mem_support_iff.mp hm
  simpa [coeff_homogeneousComponent, he] using congrArg (coeff m) h

open MvPolynomial in
lemma dependence {x : Fin n → F} (h : Algebra.trdeg K F = k) (hn : k < n) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧ aeval x f = 0 ∧ 0 < f.totalDegree := by
  have ha : ¬ AlgebraicIndependent K x := by
    intro hi
    have hb := hi.cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_fin, h] at hb
    exact (Nat.not_le_of_lt hn) (by exact_mod_cast hb)
  rw [algebraicIndependent_iff] at ha
  push Not at ha
  obtain ⟨f, he, hf⟩ := ha
  refine ⟨f, hf, he, Nat.pos_of_ne_zero fun hd => ?_⟩
  have hc := totalDegree_eq_zero_iff_eq_C.mp hd
  rw [hc, aeval_C, map_eq_zero_iff _ (algebraMap K F).injective] at he
  exact hf (hc.trans (by rw [he, map_zero]))

lemma reduce_one [CharZero K] [CharZero F] (x : Fin (n+1) → F)
    (h : Algebra.trdeg K F = k) (hn : k ≤ n) :
    ∃ y : Fin n → F, (∀ i, y i ∈ Submodule.span ℚ (Set.range x)) ∧
      Reduces (pieces K x) (pieces K y) := by
  obtain ⟨f, hf, he, hd⟩ := dependence (x := x) h (Nat.lt_succ_of_le hn)
  obtain ⟨v, hv, hc⟩ := rational_direction (leading_ne_zero hf)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [hm] at hc
  let t := (v 0)⁻¹ • x 0
  let y : Fin n → F := fun i => x i.succ - v i.succ • t
  have ht : t ∈ Submodule.span ℚ (Set.range x) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have ht' : t ∈ pieces K x :=
    (pieces K x).restrictScalars ℚ |>.smul_mem _ (in_piece K x 0)
  refine ⟨y, fun i => Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
      (Submodule.smul_mem _ _ ht), ?_⟩
  refine reduction_of_relation (unit_piece K y) ht' ?_ f hm he hc
  intro i
  refine ⟨by rw [pow_one]; exact in_piece _ _ _, ?_⟩
  rw [err, pow_zero, mul_one, pow_one, Rat.cast_smul_eq_qsmul K]
  cases i using Fin.cases with
  | zero => simp [t, smul_inv_smul₀ (hv 0)]
  | succ i => exact in_piece K y i

lemma normalize [CharZero K] [CharZero F] (x : Fin n → F)
    (h : Algebra.trdeg K F = k) (hn : k ≤ n) :
    ∃ b : Fin k → F, (∀ i, b i ∈ Submodule.span ℚ (Set.range x)) ∧
      Reduces (pieces K x) (pieces K b) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨x, fun i => Submodule.subset_span ⟨i, rfl⟩, 0, by simp⟩
  | succ n hn ih =>
    obtain ⟨y, hy, hr⟩ := reduce_one x h hn
    obtain ⟨b, hb, hs⟩ := ih y
    have hyx : Submodule.span ℚ (Set.range y) ≤ Submodule.span ℚ (Set.range x) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hy i)
    exact ⟨b, fun i => hyx (hb i), hr.trans (sub_piece hy) hs⟩

/- Turn the homogeneous reduction into integrality on the affine chart. -/
lemma piece_in_adjoin (K : Type) [Field K] [Algebra K F] (b : Fin k → F) :
    pieces K b ≤ (Algebra.adjoin K (Set.range b)).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact Subalgebra.one_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

lemma integral_piece {x : Fin n → F} {b : Fin k → F}
    (hr : Reduces (pieces K x) (pieces K b)) (hu : u ∈ pieces K x) :
    IsIntegral (Algebra.adjoin K (Set.range b)) u := by
  obtain ⟨m, hm⟩ := hr
  let B := Algebra.adjoin K (Set.range b)
  let M := (pieces K x ^ m : Submodule K F)
  let N := Submodule.span B (M : Set F)
  have h₁ : (1 : F) ∈ M := by
    simpa using (pieces K x).pow_mem_pow (Submodule.one_le.mp (unit_piece K x)) m
  have hN : N ≠ ⊥ := by
    intro h
    have : (1 : F) ∈ N := Submodule.subset_span h₁
    simp [h] at this
  have hfg : N.FG := by
    obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp ((fg_piece K x).pow m)
    unfold N M
    rw [← he, Submodule.span_span_of_tower]
    exact Submodule.fg_span hs
  have hmul : pieces K b * M ≤ N.restrictScalars K := by
    refine Submodule.mul_le.mpr (fun a ha z hz => ?_)
    exact N.smul_mem (⟨a, piece_in_adjoin K b ha⟩ : B) (Submodule.subset_span hz)
  refine isIntegral_of_smul_mem_submodule N hN hfg u ?_
  intro w hw
  change u * w ∈ N
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rw [pow_succ'] at hm
    exact hmul (hm (Submodule.mul_mem_mul hu hw))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact N.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact N.smul_mem c ha

open scoped IntermediateField.algebraAdjoinAdjoin

lemma finite_normalization {x : Fin n → F} {b : Fin k → F}
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hr : Reduces (pieces K x) (pieces K b)) :
    FiniteDimensional (IntermediateField.adjoin K (Set.range b)) F := by
  let E := IntermediateField.adjoin K (Set.range b)
  have h : ∀ y ∈ Set.range x, IsIntegral E y := by
    rintro _ ⟨i, rfl⟩
    exact (integral_piece hr (in_piece K x i)).tower_top
  have hd := IntermediateField.finiteDimensional_adjoin h
  rw [IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hx] at hd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

lemma free_coordinates (b : Fin k → F) (h : Algebra.trdeg K F = k)
    [FiniteDimensional (IntermediateField.adjoin K (Set.range b)) F] :
    AlgebraicIndependent K b := by
  let E := IntermediateField.adjoin K (Set.range b)
  let B := Algebra.adjoin K (Set.range b)
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.of_finite E F
  have : Algebra.IsAlgebraic B F := Algebra.IsAlgebraic.trans B E F
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K b
    (by rw [Cardinal.mk_fintype, Fintype.card_fin, h])).1

lemma single_equation {b : Fin k → F} {z : F}
    (hb : AlgebraicIndependent K b) (hz : IsIntegral (Algebra.adjoin K (Set.range b)) z) :
    Hypersurface K b z := by
  have : IsIntegrallyClosed (Algebra.adjoin K (Set.range b)) :=
    IsIntegrallyClosed.of_equiv hb.aevalEquiv.toRingEquiv
  exact ⟨hb, minpoly _ z, minpoly.monic hz, minpoly.irreducible hz,
    minpoly.isIntegrallyClosed_dvd_iff hz⟩

/- In a finite separable extension there are only finitely many intermediate
   fields. Their proper intersections with the ℚ-span cannot cover it. -/
lemma rational_primitive (E : Type) [Field E] [CharZero E] [CharZero F]
    [Algebra E F] [FiniteDimensional E F]
    (x : Fin n → F) (hx : IntermediateField.adjoin E (Set.range x) = ⊤) :
    ∃ z ∈ Submodule.span ℚ (Set.range x), IntermediateField.adjoin E {z} = ⊤ := by
  classical
  have : Finite (IntermediateField E F) :=
    Field.finite_intermediateField_of_exists_primitive_element E F
      (Field.exists_primitive_element E F)
  let L := Submodule.span ℚ (Set.range x)
  let J := {J : IntermediateField E F // J ≠ ⊤}
  let : Fintype J := Fintype.ofFinite J
  let avoid (j : J) := Submodule.comap L.subtype
    (j.val.toSubalgebra.toSubmodule.restrictScalars ℚ)
  have ha : ∀ j, avoid j ≠ ⊤ := by
    intro j hj
    apply j.property
    apply top_unique
    refine le_trans (le_of_eq hx.symm) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have hi : (⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ : L) ∈ avoid j := by
      rw [hj]
      trivial
    exact hi
  have he := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ avoid ha
    (by rw [ENat.card_eq_top.mpr (inferInstance : Infinite ℚ)]; simp)
  obtain ⟨z, _, hz⟩ := Set.exists_of_ssubset he
  refine ⟨z.val, z.property, ?_⟩
  by_contra hn
  let j : J := ⟨IntermediateField.adjoin E {z.val}, hn⟩
  apply hz
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, IntermediateField.subset_adjoin E _
    (Set.mem_singleton z.val)⟩

lemma primitive_tower {b : Fin k → F} {z : F}
    (hz : IntermediateField.adjoin (IntermediateField.adjoin K (Set.range b)) {z} = ⊤) :
    IntermediateField.adjoin K (Set.range (Fin.cons z b)) = ⊤ := by
  have hs := (IntermediateField.restrictScalars_eq_top_iff (K := K)).mpr hz
  rw [IntermediateField.restrictScalars_adjoin, Set.union_singleton,
    IntermediateField.adjoin_insert_adjoin] at hs
  rw [Fin.range_cons]
  exact hs

/- Birationality gives a common denominator for any finite-dimensional
   space. A single denominator for V^m suffices in *every* degree. -/
lemma adjoin_power {y : Fin k → F} (hu : u ∈ Algebra.adjoin K (Set.range y)) :
    ∃ a : ℕ, u ∈ pieces K y ^ a := by
  induction hu using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact ⟨1, by rw [pow_one]; exact in_piece K y i⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨_, rfl⟩⟩
  | add a b _ _ ia ib =>
    obtain ⟨m, hm⟩ := ia
    obtain ⟨n, hn⟩ := ib
    exact ⟨m+n, Submodule.add_mem _
      (pow_le_pow_right' (unit_piece K y) (Nat.le_add_right m n) hm)
      (pow_le_pow_right' (unit_piece K y) (Nat.le_add_left n m) hn)⟩
  | mul a b _ _ ia ib =>
    obtain ⟨m, hm⟩ := ia
    obtain ⟨n, hn⟩ := ib
    exact ⟨m+n, by rw [pow_add]; exact Submodule.mul_mem_mul hm hn⟩

lemma one_denominator {y : Fin k → F}
    (hy : IntermediateField.adjoin K (Set.range y) = ⊤) (w : F) :
    ∃ (q : F) (c : ℕ), q ≠ 0 ∧ q ∈ pieces K y ^ c ∧ q*w ∈ pieces K y ^ c := by
  have hw : w ∈ IntermediateField.adjoin K (Set.range y) := by rw [hy]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hw
  by_cases he : s = 0
  · exact ⟨1, 1, one_ne_zero, by rw [pow_one]; exact Submodule.one_le.mp (unit_piece K y),
      by simp [he]⟩
  obtain ⟨i, hi⟩ := adjoin_power hr
  obtain ⟨j, hj⟩ := adjoin_power hs
  refine ⟨s, i+j, he, pow_le_pow_right' (unit_piece K y) (Nat.le_add_left j i) hj, ?_⟩
  rw [mul_div_cancel₀ _ he]
  exact pow_le_pow_right' (unit_piece K y) (Nat.le_add_right i j) hi

lemma common_denominator {y : Fin k → F}
    (hy : IntermediateField.adjoin K (Set.range y) = ⊤) {s : Set F} (hs : s.Finite) :
    ∃ (q : F) (c : ℕ), q ≠ 0 ∧ q ∈ pieces K y ^ c ∧
      ∀ w ∈ s, q*w ∈ pieces K y ^ c := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨1, 1, one_ne_zero, by rw [pow_one]; exact Submodule.one_le.mp (unit_piece K y),
      by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨q, i, hq, hi, hs⟩ := ih
    obtain ⟨r, j, hr, hj, ha⟩ := one_denominator hy a
    refine ⟨q*r, i+j, mul_ne_zero hq hr, by rw [pow_add]; exact Submodule.mul_mem_mul hi hj, ?_⟩
    rintro w (rfl | hw)
    · rw [pow_add, mul_assoc]
      exact Submodule.mul_mem_mul hi ha
    · rw [pow_add, mul_right_comm]
      exact Submodule.mul_mem_mul (hs w hw) hj

lemma shifted_powers {x : Fin n → F} {y : Fin k → F}
    (hr : Reduces (pieces K x) (pieces K y))
    (hy : IntermediateField.adjoin K (Set.range y) = ⊤) :
    ∃ (q : F) (c : ℕ), q ≠ 0 ∧
      ∀ (i : ℕ) (w : F), w ∈ pieces K x ^ i → q*w ∈ pieces K y ^ (i+c) := by
  obtain ⟨m, hm⟩ := hr
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp ((fg_piece K x).pow m)
  obtain ⟨q, c, hq, _, hc⟩ := common_denominator hy hs
  have h : ∀ w ∈ pieces K x ^ m, q*w ∈ pieces K y ^ c := by
    rw [← he]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact hc w hw
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ha
  refine ⟨q, c, hq, fun i w hw => ?_⟩
  have hw' := grow hm i (pow_le_pow_right' (unit_piece K x) (Nat.le_add_left i m) hw)
  refine Submodule.mul_induction_on hw' ?_ ?_
  · intro a ha b hb
    rw [pow_add, mul_left_comm]
    exact Submodule.mul_mem_mul ha (h b hb)
  · intro a b ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb

lemma hilbert_bounds {x : Fin n → F} {y : Fin k → F}
    (hi : pieces K y ≤ pieces K x) (hr : Reduces (pieces K x) (pieces K y))
    (hy : IntermediateField.adjoin K (Set.range y) = ⊤) :
    ∃ c : ℕ, ∀ i : ℕ,
      finrank K ↥(pieces K x ^ i : Submodule K F) ≤
        finrank K ↥(pieces K y ^ (i+c) : Submodule K F) ∧
      finrank K ↥(pieces K y ^ (i+c) : Submodule K F) ≤
        finrank K ↥(pieces K x ^ (i+c) : Submodule K F) := by
  obtain ⟨q, c, hq, h⟩ := shifted_powers hr hy
  refine ⟨c, fun i => ?_⟩
  have := Module.Finite.of_fg ((fg_piece K x).pow (i+c))
  have := Module.Finite.of_fg ((fg_piece K y).pow (i+c))
  refine ⟨?_, Submodule.finrank_mono (pow_le_pow_left' hi (i+c))⟩
  let f : ↥(pieces K x ^ i : Submodule K F) →ₗ[K] ↥(pieces K y ^ (i+c) : Submodule K F) :=
    (LinearMap.mulLeft K q).restrict (h i)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro a b he
  exact Subtype.ext (mul_left_cancel₀ hq (congrArg Subtype.val he : q*a.val = q*b.val))

lemma shift_growth {A : ℕ → ℕ} {d : ℕ}
    (h : Tendsto (fun i : ℕ => (k.factorial : ℝ) * (A i : ℝ) / (i : ℝ)^k)
      atTop (𝓝 (d : ℝ))) (c : ℕ) :
    Tendsto (fun i : ℕ => (k.factorial : ℝ) * (A i : ℝ) / ((i+c : ℕ) : ℝ)^k)
      atTop (𝓝 (d : ℝ)) := by
  have h₀ : Tendsto (fun i : ℕ => (c : ℝ) / (i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun i : ℕ => 1 + (c : ℝ) / (i : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h₀
  have h₂ := h.div (h₁.pow k) (by simp)
  rw [one_pow, div_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hi' : (i : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, Nat.cast_add, div_div, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hi']

lemma degree_preserved {x : Fin n → F} {y : Fin j → F}
    (hi : pieces K y ≤ pieces K x) (hr : Reduces (pieces K x) (pieces K y))
    (hy : IntermediateField.adjoin K (Set.range y) = ⊤)
    (d : ℕ) (hd : HasDegree K x k d) : HasDegree K y k d := by
  obtain ⟨c, hc⟩ := hilbert_bounds hi hr hy
  unfold HasDegree at *
  apply (tendsto_add_atTop_iff_nat c).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (shift_growth hd c)
    ((tendsto_add_atTop_iff_nat c).mpr hd) ?_ ?_
  · intro i
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc i).1) (by positivity)) (by positivity)
  · intro i
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc i).2) (by positivity)) (by positivity)

end
end OMA.S_mo_203881

open OMA.S_mo_203881 in
theorem OMA.solution : type_of% @OMA.S_mo_203881.main := by
  refine ⟨?_, quartic_cone, ?_, quartic_fibers⟩
  · intro K F _ _ _ _ _ n k x _ hn h hx
    obtain ⟨b, hb, hr⟩ := normalize x h (by omega)
    let E := IntermediateField.adjoin K (Set.range b)
    have : FiniteDimensional E F := finite_normalization hx hr
    have hbase : AlgebraicIndependent K b := free_coordinates b h
    obtain ⟨z, hz, hp⟩ := rational_primitive E x
      (IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hx)
    let y : Fin (k+1) → F := Fin.cons z b
    have hlin : ∀ i, y i ∈ Submodule.span ℚ (Set.range x) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hz
      | succ i => exact hb i
    have hsub : pieces K y ≤ pieces K x := sub_piece hlin
    have hz' : z ∈ pieces K x := hsub (in_piece K y 0)
    have hby : pieces K b ≤ pieces K y := by
      unfold pieces y
      rw [Fin.range_cons]
      exact Submodule.span_mono (Set.insert_subset_insert (Set.subset_insert _ _))
    have hr' : Reduces (pieces K x) (pieces K y) := by
      obtain ⟨m, hm⟩ := hr
      exact ⟨m, hm.trans (mul_le_mul_left hby _)⟩
    have hgen : IntermediateField.adjoin K (Set.range y) = ⊤ := primitive_tower hp
    exact ⟨b, z, hlin, hr', hgen, single_equation hbase (integral_piece hr hz'),
      degree_preserved hsub hr' hgen⟩
  · simp [quartic_cone]
