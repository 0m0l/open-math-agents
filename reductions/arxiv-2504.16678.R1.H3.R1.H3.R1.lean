import OMAReductions.R_arxiv_2504_16678_R1_H3_R1
import Mathlib

/-!
# Degree-one Hodge-Riemann relations: geometry separated from finite algebra

Credit: @bigdegenenergy

For a finite arrangement `E` choose a unit conormal `u L` on every line `L`. A polytope supported
by `E` has a facet mass at `u L` and at `-u L`. The class of a degree-one generator depends only
on these masses. We split them in an even part `e` and an odd part `g`.

* `H1` (vertex formula): a product of `n` generators is a finite sum over `n`-tuples of lines.
* `H2` (top factor): a factor of dilation degree `n` splits off as a volume.
* `H3` (Minkowski): facet masses are balanced and determine the pairing with degree-one classes.
* `H4` (even part): a finite Alexandrov-Fenchel inequality for `|det|`, with its equality case.

The odd part is proved here (`odd_part`): after projection along `n - 2` lines it is a planar
inequality for the kernel `-|t - t'|`, and its equality case follows by descent on flats.
The proof also shows that the cone representatives have equal positive masses at `u L` and `-u L`,
that the mixed even-odd terms cancel, and that primitivity passes to the even part.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1

open OMA.S_arxiv_2504_16678 MeasureTheory

/-- Volume of the prism of height `u` over the face of `P` exposed by `u`. For a unit vector `u`
this is the `(n-1)`-dimensional volume of that face. -/
private noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

/-- The matrix with rows `u (f i)`. -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of `ξ` at `u (f i)` in the basis `u ∘ f` (Cramer's rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- `ξ` is in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- A choice of a unit vector on every line of `E`. -/
private def unitConormals {n : ℕ} (E : Lines n) (u : E → Space n) : Prop :=
  ∀ L : E, u L ∈ L.1 ∧ dot (u L) (u L) = 1

/-- Vertex formula for the product of `n` generators. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u → ∀ ξ : Space n, generic u ξ →
    ∀ P : Fin n → Polytope n, (∀ i, supportedBy E (P i)) →
      scalarProduct (generatorFactors (List.ofFn P)) =
        ∑ f : Fin n → E, |(rows u f).det| *
          ∏ i, facetMass (P i).val (vsign u ξ f i • u (f i))

/-- A factor of dilation degree `n` splits off as a volume. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (P : Fin n → Polytope n) (Q : Polytope n),
    scalarProduct (generatorFactors (List.ofFn P) ++ [(n, Q.val)]) =
      (volume Q.val).toReal * scalarProduct (generatorFactors (List.ofFn P))

/-- Minkowski balance, and the pairing of a generator with a degree-one dilation class. -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u →
    (∀ P : Polytope n, supportedBy E P →
      ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L = 0) ∧
    (∀ Q : Polytope n, ∃ h h' : E → ℝ, ∀ P : Polytope n, supportedBy E P →
      scalarProduct [(n - 1, P.val), (1, Q.val)] =
        ∑ L : E, (facetMass P.val (u L) * h L + facetMass P.val (-u L) * h' L))

/-- Finite Alexandrov-Fenchel inequality for `|det|` with equality case. -/
def H4 : Prop :=
  ∀ (m : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (m + 2)),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ (c₀ : ι → ℝ) (c : Fin m → ι → ℝ), (∀ i, 0 < c₀ i) → (∀ k i, 0 < c k i) → ∀ e : ι → ℝ,
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 →
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) ≤ 0 ∧
      (∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 → e = 0)

/-! ### Facet masses -/

lemma dot_neg_left {n : ℕ} (u x : Space n) : dot (-u) x = - dot u x := by
  simp [dot]

lemma dot_sub_right {n : ℕ} (u x y : Space n) : dot u (x - y) = dot u x - dot u y := by
  simp [dot, mul_sub]

lemma dot_add_right {n : ℕ} (u x y : Space n) : dot u (x + y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_smul_right {n : ℕ} (r : ℝ) (u x : Space n) : dot u (r • x) = r * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_smul_left {n : ℕ} (r : ℝ) (u x : Space n) : dot (r • u) x = r * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A point reflection exchanges the masses at `w` and `-w`. -/
lemma facetMass_reflect {n : ℕ} (A B : Set (Space n)) (c w : Space n)
    (h : ∀ x, x ∈ A ↔ c - x ∈ B) : facetMass A w = facetMass B (-w) := by
  unfold facetMass
  congr 1
  have key := MeasurePreserving.measure_preimage_equiv (f := MeasurableEquiv.subLeft c)
    (Measure.measurePreserving_sub_left (volume : Measure (Space n)) c)
    {y : Space n | ∃ x ∈ B, (∀ z ∈ B, dot (-w) z ≤ dot (-w) x) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • -w}
  rw [← key]
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, hm, t, ht, rfl⟩
    refine ⟨c - x, (h x).1 hx, fun z hz => ?_, t, ht, ?_⟩
    · have := hm (c - z) ((h _).2 (by simpa using hz))
      simp only [dot_neg_left, dot_sub_right] at this ⊢
      linarith
    · show c - (x + t • w) = _
      rw [smul_neg]; abel
  · rintro ⟨x, hx, hm, t, ht, hy⟩
    refine ⟨c - x, (h _).2 (by simpa using hx), fun z hz => ?_, t, ht, ?_⟩
    · have := hm (c - z) ((h _).1 hz)
      simp only [dot_neg_left, dot_sub_right] at this ⊢
      linarith
    · have hy' : c - y = x + t • (-w) := hy
      have : y = c - (x + t • (-w)) := by rw [← hy']; abel
      rw [this, smul_neg]; abel

lemma polytope_compact {n : ℕ} (P : Polytope n) : IsCompact P.val := by
  obtain ⟨s, hs⟩ := P.2
  rw [← hs]
  exact s.finite_toSet.isCompact_convexHull ℝ

lemma polytope_convex {n : ℕ} (P : Polytope n) : Convex ℝ P.val := by
  obtain ⟨s, hs⟩ := P.2
  rw [← hs]
  exact convex_convexHull ℝ _

/-- A facet has positive mass. -/
lemma facetMass_pos {n : ℕ} (hn : 1 ≤ n) (P : Polytope n) (w : Space n) (hw : dot w w = 1)
    (hf : facetConormal P w) : 0 < facetMass P.val w := by
  obtain ⟨-, a, hle, ⟨x₀, hx₀⟩, hdim⟩ := hf
  set F : Set (Space n) := {x ∈ P.val | dot w x = a} with hF
  set S : Set (Space n) := {y : Space n | ∃ x ∈ P.val, (∀ z ∈ P.val, dot w z ≤ dot w x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • w} with hS
  have hSF : ∀ y, y ∈ S ↔ ∃ x ∈ F, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • w := by
    intro y
    constructor
    · rintro ⟨x, hx, hm, t, ht, rfl⟩
      refine ⟨x, ⟨hx, le_antisymm (hle x hx) ?_⟩, t, ht, rfl⟩
      have := hm x₀ hx₀.1
      rwa [hx₀.2] at this
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨x, hx.1, fun z hz => (hle z hz).trans hx.2.ge, t, ht, rfl⟩
  have hconv : Convex ℝ S := by
    intro y hy z hz p q hp hq hpq
    obtain ⟨x, hx, t, ht, rfl⟩ := (hSF y).1 hy
    obtain ⟨x', hx', t', ht', rfl⟩ := (hSF z).1 hz
    refine (hSF _).2 ⟨p • x + q • x', ⟨polytope_convex P hx.1 hx'.1 hp hq hpq, ?_⟩,
      p * t + q * t', ⟨?_, ?_⟩, ?_⟩
    · rw [dot_add_right, dot_smul_right, dot_smul_right, hx.2, hx'.2, ← add_mul, hpq, one_mul]
    · have := ht.1; have := ht'.1; positivity
    · nlinarith [ht.2, ht'.2, mul_le_mul_of_nonneg_left ht.2 hp,
        mul_le_mul_of_nonneg_left ht'.2 hq]
    · rw [add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
  have hFS : F ⊆ S := fun x hx => (hSF x).2 ⟨x, hx, 0, by simp, by simp⟩
  have hspan : vectorSpan ℝ S = ⊤ := by
    have hFd : Module.finrank ℝ (vectorSpan ℝ F) = n - 1 := by
      rw [← direction_affineSpan]; exact hdim
    have hle1 : vectorSpan ℝ F ≤ vectorSpan ℝ S := vectorSpan_mono ℝ hFS
    have hwS : w ∈ vectorSpan ℝ S := by
      have h1 : x₀ + (1 : ℝ) • w ∈ S := (hSF _).2 ⟨x₀, hx₀, 1, by simp, rfl⟩
      have := vsub_mem_vectorSpan ℝ h1 (hFS hx₀)
      simpa using this
    have hwF : w ∉ vectorSpan ℝ F := by
      intro hmem
      have hker : ∀ v ∈ vectorSpan ℝ F, dot w v = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨p, hp, q, hq, rfl⟩ := hv
          show dot w (p - q) = 0
          rw [dot_sub_right, hp.2, hq.2, sub_self]
        | zero => simp [dot]
        | add p q _ _ hp hq => rw [dot_add_right, hp, hq, add_zero]
        | smul r p _ hp => rw [dot_smul_right, hp, mul_zero]
      rw [hker w hmem] at hw
      exact zero_ne_one hw
    have hlt : vectorSpan ℝ F < vectorSpan ℝ S :=
      lt_of_le_of_ne hle1 fun h => hwF (h ▸ hwS)
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    apply Submodule.eq_top_of_finrank_eq
    have h3 := Submodule.finrank_le (vectorSpan ℝ S)
    rw [Module.finrank_fin_fun] at h3 ⊢
    omega
  have hint : (interior S).Nonempty := by
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨x₀, hFS hx₀⟩).2 hspan
  have hpos : 0 < volume S := Measure.measure_pos_of_nonempty_interior _ hint
  have hfin : volume S ≠ ⊤ := by
    have hc : IsCompact ((fun p : Space n × ℝ => p.1 + p.2 • w) '' (P.val ×ˢ Set.Icc (0 : ℝ) 1)) :=
      ((polytope_compact P).prod isCompact_Icc).image (by fun_prop)
    refine ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono ?_)
    rintro y ⟨x, hx, -, t, ht, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  exact ENNReal.toReal_pos hpos.ne' hfin

lemma facetConormal_smul {n : ℕ} (P : Polytope n) (w : Space n) (r : ℝ) (hr : 0 < r)
    (h : facetConormal P (r • w)) : facetConormal P w := by
  obtain ⟨h0, a, hle, hne, hdim⟩ := h
  have hset : {x ∈ P.val | dot w x = a / r} = {x ∈ P.val | dot (r • w) x = a} := by
    ext x
    simp only [Set.mem_setOf_eq, dot_smul_left, eq_div_iff hr.ne', mul_comm]
  refine ⟨fun h => h0 (by rw [h, smul_zero]), a / r, fun x hx => ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hr, mul_comm, ← dot_smul_left]; exact hle x hx
  · rw [hset]; exact hne
  · rw [hset]; exact hdim

/-- Cone representatives have equal positive masses at `u L` and `-u L`. -/
lemma cone_mass {n : ℕ} (hn : 1 ≤ n) (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (C : Polytope n) (hC : coneRepresentative E C) (L : E) :
    facetMass C.val (-u L) = facetMass C.val (u L) ∧ 0 < facetMass C.val (u L) := by
  obtain ⟨-, ⟨c, hc⟩, hf⟩ := hC
  have hsym : facetMass C.val (u L) = facetMass C.val (-u L) :=
    facetMass_reflect _ _ ((2 : ℝ) • c) _ hc
  refine ⟨hsym.symm, ?_⟩
  obtain ⟨v, hv, hfv⟩ := hf L.1 L.2
  have hu0 : (⟨u L, (hu L).1⟩ : L.1) ≠ 0 := by
    intro h
    have h' : u L = 0 := congrArg Subtype.val h
    have := (hu L).2
    rw [h'] at this
    simp [dot] at this
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hu0).1 (hE.1 L.1 L.2) ⟨v, hv⟩
  have hr' : r • u L = v := congrArg Subtype.val hr
  rcases lt_trichotomy r 0 with h | h | h
  · rw [hsym]
    refine facetMass_pos hn C _ ?_ (facetConormal_smul C _ (-r) (by linarith) ?_)
    · simpa [dot] using (hu L).2
    · rw [smul_neg, neg_smul, neg_neg, hr']; exact hfv
  · rw [h, zero_smul] at hr'
    exact absurd hr'.symm hfv.1
  · refine facetMass_pos hn C _ (hu L).2 (facetConormal_smul C _ r h ?_)
    rw [hr']; exact hfv

/-! ### Reflection of a polytope -/

/-- The reflected polytope. -/
private def refl {n : ℕ} (P : Polytope n) : Polytope n :=
  ⟨(fun x : Space n => -x) '' P.val, by
    classical
    obtain ⟨s, hs⟩ := P.2
    refine ⟨s.image (fun x => -x), ?_⟩
    rw [← hs, Finset.coe_image]
    exact ((LinearMap.image_convexHull (-LinearMap.id : Space n →ₗ[ℝ] Space n) _)).symm⟩

lemma mem_refl {n : ℕ} (P : Polytope n) (x : Space n) : x ∈ (refl P).val ↔ 0 - x ∈ P.val := by
  show x ∈ (fun x : Space n => -x) '' P.val ↔ _
  simp

lemma refl_mass {n : ℕ} (P : Polytope n) (w : Space n) :
    facetMass (refl P).val w = facetMass P.val (-w) :=
  facetMass_reflect _ _ 0 w (mem_refl P)

lemma refl_supported {n : ℕ} (E : Lines n) (P : Polytope n) (h : supportedBy E P) :
    supportedBy E (refl P) := by
  rintro v ⟨h0, a, hle, hne, hdim⟩
  have hset : {x ∈ (refl P).val | dot v x = a} =
      (LinearEquiv.neg ℝ : Space n ≃ₗ[ℝ] Space n).toLinearMap.toAffineMap ''
        {x ∈ P.val | dot (-v) x = a} := by
    ext x
    simp only [Set.mem_setOf_eq, mem_refl, Set.mem_image]
    constructor
    · rintro ⟨hx, ha⟩
      refine ⟨-x, ⟨by simpa using hx, ?_⟩, by simp⟩
      simpa [dot] using ha
    · rintro ⟨y, ⟨hy, ha⟩, rfl⟩
      refine ⟨by simpa using hy, ?_⟩
      simpa [dot] using ha
  have hf : facetConormal P (-v) := by
    refine ⟨neg_ne_zero.2 h0, a, fun x hx => ?_, ?_, ?_⟩
    · have := hle (-x) ((mem_refl P _).2 (by simpa using hx))
      simpa [dot] using this
    · rw [hset] at hne
      exact Set.image_nonempty.1 hne
    · rw [hset, direction_affineSpan, ← AffineMap.vectorSpan_image_eq_submodule_map] at hdim
      rw [direction_affineSpan, ← hdim]
      exact (LinearEquiv.finrank_map_eq (LinearEquiv.neg ℝ : Space n ≃ₗ[ℝ] Space n) _).symm
  obtain ⟨L, hL, hv⟩ := h (-v) hf
  exact ⟨L, hL, by simpa using L.neg_mem hv⟩

/-! ### Choices -/

lemma exists_unit {n : ℕ} (E : Lines n) (hE : spanningLines E) :
    ∃ u : E → Space n, unitConormals E u := by
  have : ∀ L : E, ∃ v : Space n, v ∈ L.1 ∧ dot v v = 1 := by
    intro L
    have h1 := hE.1 L.1 L.2
    have hne : L.1 ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at h1; exact zero_ne_one h1
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpos : 0 < dot v v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩
    refine ⟨(Real.sqrt (dot v v))⁻¹ • v, L.1.smul_mem _ hv, ?_⟩
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  choose u hu using this
  exact ⟨u, hu⟩

/-- The determinant as a linear function of one row. -/
private noncomputable def rowMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Space n →ₗ[ℝ] ℝ where
  toFun v := (M.updateRow i v).det
  map_add' v w := Matrix.det_updateRow_add M i v w
  map_smul' r v := by simpa using Matrix.det_updateRow_smul M i r v

lemma exists_generic {n : ℕ} {ι : Type} [Finite ι] (u : ι → Space n) : ∃ ξ, generic u ξ := by
  obtain ⟨ξ, hξ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : {p : (Fin n → ι) × Fin n // (rows u p.1).det ≠ 0} => rowMap (rows u p.1.1) p.1.2)
    (fun p => ⟨rows u p.1.1 p.1.2, by
      show ((rows u p.1.1).updateRow p.1.2 _).det ≠ 0
      rw [Matrix.updateRow_eq_self]; exact p.2⟩)
  exact ⟨ξ, fun f i h => hξ ⟨(f, i), h⟩⟩

lemma vsign_cases {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (hξ : generic u ξ)
    (f : Fin n → ι) (h : (rows u f).det ≠ 0) (i : Fin n) :
    vsign u ξ f i = 1 ∨ vsign u ξ f i = -1 :=
  (Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hξ f i h) h)).symm

lemma unit_indep {n : ℕ} (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) (L M : E) (h : L ≠ M) : LinearIndependent ℝ ![u L, u M] := by
  have hne : ∀ L, u L ≠ 0 := fun L h0 => by
    have := (hu L).2; rw [h0] at this; simp [dot] at this
  have hspan : ∀ L : E, L.1 = Submodule.span ℝ {u L} := fun L => by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact (hu L).1
    · rw [finrank_span_singleton (hne L), hE.1 L.1 L.2]
  rw [LinearIndependent.pair_iff' (hne L)]
  intro r hr
  apply h
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [hspan M, Submodule.span_singleton_le_iff_mem, ← hr]
    exact L.1.smul_mem _ (hu L).1
  · rw [hE.1 L.1 L.2, hE.1 M.1 M.2]

lemma unit_span {n : ℕ} (E : Lines n) (hE : spanningLines E) (u : E → Space n)
    (hu : unitConormals E u) : Submodule.span ℝ (Set.range u) = ⊤ := by
  rw [← top_le_iff, ← hE.2, Submodule.span_le]
  rintro v ⟨L, hL, hv⟩
  have hu0 : (⟨u ⟨L, hL⟩, (hu ⟨L, hL⟩).1⟩ : L) ≠ 0 := by
    intro h
    have h' : u ⟨L, hL⟩ = 0 := congrArg Subtype.val h
    have := (hu ⟨L, hL⟩).2
    rw [h'] at this
    simp [dot] at this
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ hu0).1 (hE.1 L hL) ⟨v, hv⟩
  have hr' : r • u ⟨L, hL⟩ = v := congrArg Subtype.val hr
  rw [← hr']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

lemma exists_volume (n : ℕ) : ∃ Q : Polytope n, (volume Q.val).toReal ≠ 0 := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := Space n)
    (ι := Fin (n + 1)) (by simp)
  let Q : Polytope n := ⟨convexHull ℝ (Set.range b), ⟨Finset.univ.image b, by simp⟩⟩
  refine ⟨Q, (ENNReal.toReal_pos ?_ (polytope_compact Q).measure_lt_top.ne).ne'⟩
  exact (Measure.measure_pos_of_nonempty_interior _ ⟨_, b.centroid_mem_interior_convexHull⟩).ne'

/-! ### Finite sums -/

lemma list_sum_comm {α ι : Type*} [Fintype ι] (l : List α) (G : α → ι → ℝ) :
    (l.map (fun a => ∑ f, G a f)).sum = ∑ f, (l.map (fun a => G a f)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_add {α : Type*} (l : List α) (F G : α → ℝ) :
    (l.map (fun a => F a + G a)).sum = (l.map F).sum + (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_mul {α : Type*} (l : List α) (F : α → ℝ) (r : ℝ) :
    (l.map (fun a => F a * r)).sum = (l.map F).sum * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma abs_mul_sign (d D : ℝ) : |d| * Real.sign (D * d) = d * Real.sign D := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rcases lt_trichotomy D 0 with hD | rfl | hD
    · rw [abs_of_neg hd, Real.sign_of_pos (mul_pos_of_neg_of_neg hD hd), Real.sign_of_neg hD]; ring
    · simp
    · rw [abs_of_neg hd, Real.sign_of_neg (mul_neg_of_pos_of_neg hD hd), Real.sign_of_pos hD]; ring
  · simp
  · rcases lt_trichotomy D 0 with hD | rfl | hD
    · rw [abs_of_pos hd, Real.sign_of_neg (mul_neg_of_neg_of_pos hD hd), Real.sign_of_neg hD]
    · simp
    · rw [abs_of_pos hd, Real.sign_of_pos (mul_pos hD hd), Real.sign_of_pos hD]

/-- Balanced odd masses pair to zero with even masses. -/
lemma odd_pair {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (ξ : Space (m + 2))
    (g : ι → ℝ) (hg : ∑ i, g i • u i = 0) (K : (Fin (m + 1) → ι) → ℝ) :
    ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
      ((vsign u ξ f 0 * g (f 0)) * K (fun k => f k.succ)) = 0 := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => ι)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of (Fin.cons (0 : Space (m + 2)) (fun k => u (p k)))
  have hrow : ∀ i, rows u (Fin.cons i p : Fin (m + 2) → ι) = M.updateRow 0 (u i) := by
    intro i
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [rows]
    · simp [rows, M]
  have hterm : ∀ i, |(rows u (Fin.cons i p : Fin (m + 2) → ι)).det| *
      ((vsign u ξ (Fin.cons i p : Fin (m + 2) → ι) 0 * g i) * K p) =
      (g i * rowMap M 0 (u i)) * (Real.sign (rowMap M 0 ξ) * K p) := by
    intro i
    have h := abs_mul_sign (rows u (Fin.cons i p : Fin (m + 2) → ι)).det
      ((rows u (Fin.cons i p : Fin (m + 2) → ι)).updateRow 0 ξ).det
    have h1 : ((rows u (Fin.cons i p : Fin (m + 2) → ι)).updateRow 0 ξ).det = rowMap M 0 ξ := by
      rw [hrow, Matrix.updateRow_idem]; rfl
    have h2 : (rows u (Fin.cons i p : Fin (m + 2) → ι)).det = rowMap M 0 (u i) := by
      rw [hrow]; rfl
    unfold vsign
    rw [← mul_assoc, ← mul_assoc, h, h1, h2]; ring
  have hz : ∑ i, g i * rowMap M 0 (u i) = 0 := by
    have := congrArg (rowMap M 0) hg
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
  calc _ = ∑ i, (g i * rowMap M 0 (u i)) * (Real.sign (rowMap M 0 ξ) * K p) :=
        Finset.sum_congr rfl fun i _ => by
          rw [← hterm i]
          simp [Fin.consEquiv]
    _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]

/-- The two mixed even-odd terms agree. -/
lemma mixed_swap {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (ξ : Space (m + 2))
    (e g : ι → ℝ) (c : Fin m → ι → ℝ) :
    ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) =
      ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        (e (f 0) * ((vsign u ξ f 1 * g (f 1)) * ∏ k : Fin m, c k (f k.succ.succ))) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  rw [← (Equiv.arrowCongr (Equiv.swap (0 : Fin (m + 2)) 1) (Equiv.refl ι)).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  set f' := (Equiv.arrowCongr (Equiv.swap (0 : Fin (m + 2)) 1) (Equiv.refl ι)) f with hf'
  have hf : ∀ i, f' i = f (Equiv.swap 0 1 i) := fun i => by
    simp [hf', Equiv.arrowCongr]
  have hd : (rows u f').det = -(rows u f).det := by
    have : rows u f' = (rows u f).submatrix (Equiv.swap 0 1) id := by
      ext a b; simp [rows, hf]
    rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp
  have hd' : ((rows u f').updateRow 0 ξ).det = -((rows u f).updateRow 1 ξ).det := by
    have : (rows u f').updateRow 0 ξ =
        ((rows u f).updateRow 1 ξ).submatrix (Equiv.swap 0 1) id := by
      ext a b
      by_cases ha : a = 0
      · subst ha; simp
      · have hb : Equiv.swap (0 : Fin (m + 2)) 1 a ≠ 1 := by
          intro h
          apply ha
          have := congrArg (Equiv.swap (0 : Fin (m + 2)) 1) h
          simpa using this
        simp [Matrix.updateRow_ne ha, Matrix.updateRow_ne hb, rows, hf]
    rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp
  have hs : vsign u ξ f' 0 = vsign u ξ f 1 := by
    unfold vsign; rw [hd, hd', neg_mul_neg]
  have hk : ∀ k : Fin m, f' k.succ.succ = f k.succ.succ := fun k => by
    rw [hf, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
    intro h
    have : k.succ = 0 := Fin.succ_injective _ (by simpa using h)
    exact Fin.succ_ne_zero _ this
  have h0 : f' 0 = f 1 := by rw [hf, Equiv.swap_apply_left]
  have h1 : f' 1 = f 0 := by rw [hf, Equiv.swap_apply_right]
  simp only [hd, hs, hk, h0, h1, abs_neg]
  ring

/-! ### The odd part -/

/-- The kernel `min (t i) (t j) - a` is positive semidefinite, and its null vectors have zero sum
on every level set of `t`. -/
lemma min_kernel {ι : Type} (H t : ι → ℝ) (S : Finset ι) : ∀ a : ℝ, (∀ i ∈ S, a ≤ t i) →
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) ∧
    ((∀ i ∈ S, a < t i) → ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) = 0 →
      ∀ s, ∑ i ∈ S with t i = s, H i = 0) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a ha
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image t hne
    set b := t i₀ with hb
    set S' := S.filter (fun i => b < t i) with hS'
    have hss : S' ⊂ S := by
      refine Finset.filter_ssubset.2 ⟨i₀, hi₀, by simp [hb]⟩
    have hsplit : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - a) =
        ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) + (b - a) * (∑ i ∈ S, H i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hzero : ∀ i ∈ S, i ∉ S' → t i = b := fun i hi hi' => by
      have h1 := hmin i hi
      have h2 : ¬ b < t i := fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
      exact le_antisymm (not_lt.1 h2) h1
    have hred : ∑ i ∈ S, ∑ j ∈ S, H i * H j * (min (t i) (t j) - b) =
        ∑ i ∈ S', ∑ j ∈ S', H i * H j * (min (t i) (t j) - b) := by
      symm
      rw [← Finset.sum_subset hss.1 (fun i hi hi' => ?_)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_subset hss.1 fun j hj hj' => ?_
        rw [hzero j hj hj', min_eq_right (hmin i (hss.1 hi))]; ring
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [hzero i hi hi', min_eq_left (hmin j hj)]; ring
    obtain ⟨hn, hz⟩ := ih S' hss b (fun i hi => (Finset.mem_filter.1 hi).2.le)
    have hab : a ≤ b := ha i₀ hi₀
    have hsq : 0 ≤ (b - a) * (∑ i ∈ S, H i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [hsplit, hred]
    refine ⟨by linarith, fun hlt h0 s => ?_⟩
    have hab' : 0 < b - a := by linarith [hlt i₀ hi₀]
    have hS0 : ∑ i ∈ S, H i = 0 := by
      have : (b - a) * (∑ i ∈ S, H i) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hab'.ne')
    have hcl := hz (fun i hi => (Finset.mem_filter.1 hi).2) (by linarith)
    have hsum' : ∑ i ∈ S', H i = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := S'.image t) (g := t)
        (fun i hi => Finset.mem_image_of_mem t hi)]
      exact Finset.sum_eq_zero fun s _ => hcl s
    by_cases hs : s = b
    · subst hs
      have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => t i = b) H
      have h2 : S.filter (fun i => ¬ t i = b) = S' := by
        refine Finset.filter_congr fun i hi => ?_
        exact ⟨fun h => lt_of_le_of_ne (hmin i hi) (Ne.symm h), fun h => h.ne'⟩
      rw [h2, hsum', hS0, add_zero] at h1
      exact h1
    · rw [← hcl s]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [hS', Finset.mem_filter]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨⟨hi, lt_of_le_of_ne (hmin i hi) (Ne.symm hs)⟩, rfl⟩
      · rintro ⟨⟨hi, -⟩, h⟩
        exact ⟨hi, h⟩

/-- `-|t i - t j|` is positive semidefinite on vectors of sum zero. -/
lemma abs_kernel {ι : Type} [Fintype ι] (H t : ι → ℝ) (hH : ∑ i, H i = 0) :
    0 ≤ -∑ i, ∑ j, H i * H j * |t i - t j| ∧
    (-∑ i, ∑ j, H i * H j * |t i - t j| = 0 → ∀ s, ∑ i with t i = s, H i = 0) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, a < t i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨0, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min t
      exact ⟨t i - 1, fun j => by linarith [hi j]⟩
  have key : -∑ i, ∑ j, H i * H j * |t i - t j| =
      2 * ∑ i, ∑ j, H i * H j * (min (t i) (t j) - a) := by
    have h1 : ∀ i j, H i * H j * |t i - t j| = H i * (t i - a) * H j + H i * (H j * (t j - a)) -
        2 * (H i * H j * (min (t i) (t j) - a)) := by
      intro i j
      rcases le_total (t i) (t j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hH,
      ← Finset.sum_mul, mul_zero, zero_mul, Finset.sum_const_zero]
    ring
  obtain ⟨h1, h2⟩ := min_kernel H t Finset.univ a (fun i _ => (ha i).le)
  rw [key]
  exact ⟨by linarith, fun h s => h2 (fun i _ => ha i) (by linarith) s⟩

/-- The determinant with first rows `v`, `w` and the other rows `u ∘ p`. -/
private noncomputable def phi {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (v w : Space (m + 2)) : ℝ :=
  Matrix.det (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
    Fin (m + 2) → Space (m + 2)))

lemma phi_right {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    ∃ L : Space (m + 2) →ₗ[ℝ] ℝ, ∀ w, phi u p v w = L w := by
  refine ⟨rowMap (Matrix.of (Fin.cons v (Fin.cons 0 (fun k => u (p k)) :
    Fin (m + 1) → Space (m + 2)) : Fin (m + 2) → Space (m + 2))) 1, fun w => ?_⟩
  show Matrix.det _ = Matrix.det _
  congr 1
  ext a b
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
  · simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply]
  · have : (a.succ.succ : Fin (m + 2)) ≠ 1 := by
      intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
    simp [Matrix.updateRow_apply, this]

lemma phi_self {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2)) :
    phi u p v v = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by simp) (by
    funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp)

lemma phi_mem {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v : Space (m + 2))
    (k : Fin m) : phi u p v (u (p k)) = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 1) (j := k.succ.succ) ?_ ?_
  · intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa using h.symm))
  · funext b
    simp only [Matrix.of_apply]
    rw [← Fin.succ_zero_eq_one]; simp

lemma phi_swap {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w = - phi u p w v := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have : (Matrix.of (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))) =
      (Matrix.of (Fin.cons w (Fin.cons v (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
      Fin (m + 2) → Space (m + 2))).submatrix (Equiv.swap 0 1) id := by
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_left, ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        ← Fin.succ_zero_eq_one]; simp
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
      · simp
      · intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
  unfold phi
  rw [this, Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp

lemma phi_indep {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι) (v w : Space (m + 2)) :
    phi u p v w ≠ 0 ↔ LinearIndependent ℝ
      (Fin.cons v (Fin.cons w (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2)) := by
  unfold phi
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- Plücker relation. -/
lemma phi_plucker {m : ℕ} {ι : Type} (u : ι → Space (m + 2)) (p : Fin m → ι)
    (ξ η v w : Space (m + 2)) (h : phi u p ξ η ≠ 0) :
    phi u p ξ η * phi u p v w = phi u p v η * phi u p ξ w - phi u p ξ v * phi u p w η := by
  have hli := (phi_indep u p ξ η).1 h
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range
      (Fin.cons ξ (Fin.cons η (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2))) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hr
  simp only [Fin.cons_zero, Fin.cons_succ] at hr
  have hlin : ∀ y, phi u p v y = r 0 * phi u p ξ y + r (Fin.succ 0) * phi u p η y := by
    intro y
    obtain ⟨L, hL⟩ := phi_right u p y
    have h1 : L v = r 0 * L ξ + r (Fin.succ 0) * L η := by
      rw [← hr, map_add, map_add, map_smul, map_smul, map_sum]
      have : ∑ k : Fin m, L (r k.succ.succ • u (p k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [map_smul, ← hL, phi_mem, smul_zero]
      rw [this, add_zero]; rfl
    rw [phi_swap, phi_swap u p ξ, phi_swap u p η, hL, hL, hL, h1]; ring
  have h2 := hlin w
  have h3 := hlin η
  have h4 := hlin ξ
  rw [phi_self] at h3 h4
  rw [phi_swap u p η ξ] at h4
  rw [phi_swap u p ξ v, h4, h3, h2, phi_swap u p w η]; ring

/-- One term of the odd form: the sum over the first two lines. -/
lemma plane_term {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2)) (p : Fin m → ι)
    (ξ : Space (m + 2))
    (g : ι → ℝ) (hg : ∑ i, g i • u i = 0) :
    0 ≤ -∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (phi u p ξ (u i)) * g i) *
      (Real.sign (phi u p ξ (u j)) * g j) ∧
    (-∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (phi u p ξ (u i)) * g i) *
      (Real.sign (phi u p ξ (u j)) * g j) = 0 →
      ∀ j, phi u p ξ (u j) ≠ 0 →
        ∀ T : Finset ι, (∀ i, i ∈ T ↔ phi u p (u i) (u j) = 0) →
          ∑ i ∈ T, g i * phi u p ξ (u i) = 0) := by
  classical
  by_cases hall : ∀ j, phi u p ξ (u j) = 0
  · refine ⟨?_, fun _ j hj => absurd (hall j) hj⟩
    simp [hall]
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  set A : ι → ℝ := fun i => phi u p ξ (u i) with hA
  set B : ι → ℝ := fun i => phi u p (u i) (u j₀) with hB
  set F := A j₀ with hF
  have hF0 : F ≠ 0 := hj₀
  have hpl : ∀ i j, F * phi u p (u i) (u j) = B i * A j - A i * B j := fun i j =>
    phi_plucker u p ξ (u j₀) (u i) (u j) hj₀
  set H : ι → ℝ := fun i => g i * A i with hH
  set t : ι → ℝ := fun i => B i / (A i * F) with ht
  have hsum : ∑ i, H i = 0 := by
    obtain ⟨L, hL⟩ := phi_right u p ξ
    have := congrArg L hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp only [hH, hA, hL]
  have hphi : ∀ i j, A i ≠ 0 → A j ≠ 0 → phi u p (u i) (u j) = A i * A j * (t i - t j) := by
    intro i j hi hj
    have h1 := hpl i j
    have h2 : F * (A i * A j * (t i - t j)) = B i * A j - A i * B j := by
      simp only [ht]; field_simp
    exact mul_left_cancel₀ hF0 (h1.trans h2.symm)
  have hterm : ∀ i j, |phi u p (u i) (u j)| * (Real.sign (A i) * g i) * (Real.sign (A j) * g j) =
      H i * H j * |t i - t j| := by
    intro i j
    by_cases hi : A i = 0
    · simp [hH, hi]
    by_cases hj : A j = 0
    · simp [hH, hj]
    rw [hphi i j hi hj, abs_mul, abs_mul]
    have hs : ∀ a : ℝ, |a| * Real.sign a = a := by
      intro a
      rcases lt_trichotomy a 0 with h | rfl | h
      · rw [abs_of_neg h, Real.sign_of_neg h]; ring
      · simp
      · rw [abs_of_pos h, Real.sign_of_pos h]; ring
    calc _ = (|A i| * Real.sign (A i)) * (|A j| * Real.sign (A j)) * (g i * g j * |t i - t j|) := by
          ring
      _ = _ := by rw [hs, hs]; simp only [hH]; ring
  obtain ⟨h1, h2⟩ := abs_kernel H t hsum
  have hsumeq : ∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (A i) * g i) *
      (Real.sign (A j) * g j) = ∑ i, ∑ j, H i * H j * |t i - t j| :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
  show 0 ≤ -∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (A i) * g i) *
      (Real.sign (A j) * g j) ∧ _
  refine ⟨by rw [hsumeq]; exact h1, fun h0 j hj T hT => ?_⟩
  have h3 := h2 (by rw [← hsumeq]; exact h0) (t j)
  rw [← h3, ← Finset.sum_filter_add_sum_filter_not T (fun i => A i = 0),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => t i = t j)
      (fun i => A i = 0)]
  rw [Finset.sum_eq_zero (s := T.filter _) (fun i hi => by
      have : A i = 0 := (Finset.mem_filter.1 hi).2
      show g i * A i = 0
      rw [this, mul_zero]),
    Finset.sum_eq_zero (s := (Finset.univ.filter fun i => t i = t j).filter fun i => A i = 0)
      (fun i hi => by
      have : A i = 0 := (Finset.mem_filter.1 hi).2
      show g i * A i = 0
      rw [this, mul_zero])]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT]
  refine and_congr_left fun hi => ?_
  rw [hphi i j hi hj]
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero hi hj)
    linarith
  · intro h; rw [h, sub_self, mul_zero]

/-- The balanced sum over members of a hyperplane vanishes. -/
lemma hyper_zero {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space (m + 2))
    (hξ : ∀ (p : Fin m → ι) i j, phi u p (u i) (u j) ≠ 0 → phi u p ξ (u j) ≠ 0) (g : ι → ℝ)
    (hstar : ∀ p : Fin m → ι, ∀ j, phi u p ξ (u j) ≠ 0 →
        ∀ T : Finset ι, (∀ i, i ∈ T ↔ phi u p (u i) (u j) = 0) →
          ∑ i ∈ T, g i * phi u p ξ (u i) = 0)
    (q : Fin (m + 1) → ι) (hq : LinearIndependent ℝ (fun k => u (q k))) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔ u i ∈ Submodule.span ℝ (Set.range fun k => u (q k))) :
    ∑ i ∈ T, g i • u i = 0 := by
  have hmem : ∑ i ∈ T, g i • u i ∈ Submodule.span ℝ (Set.range fun k => u (q k)) :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ((hT i).1 hi)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  obtain ⟨i₁, hi₁⟩ : ∃ i, u i ∉ Submodule.span ℝ (Set.range fun k => u (q k)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ Submodule.span ℝ (Set.range fun k => u (q k)) := by
      rw [← hsp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hcon i
    have h2 := finrank_range_le_card (R := ℝ) (fun k => u (q k))
    rw [Set.finrank, top_le_iff.1 h1, finrank_top] at h2
    simp at h2
  have hr0 : ∀ k₀, r k₀ = 0 := by
    intro k₀
    set p : Fin m → ι := fun k => q (k₀.succAbove k) with hp
    have hσ : (Fin.cons (u (q k₀)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) =
        (fun k => u (q k)) ∘ (Fin.cons k₀ k₀.succAbove : Fin (m + 1) → Fin (m + 1)) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [hp]
    have hinj : Function.Injective (Fin.cons k₀ k₀.succAbove : Fin (m + 1) → Fin (m + 1)) := by
      rw [Fin.cons_injective_iff]
      exact ⟨by simp, Fin.succAbove_right_injective⟩
    have hsurj := Finite.surjective_of_injective hinj
    have hrange : Set.range (Fin.cons (u (q k₀)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) =
        Set.range fun k => u (q k) := by
      rw [hσ]; exact hsurj.range_comp _
    have hli : LinearIndependent ℝ
        (Fin.cons (u (q k₀)) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) := by
      rw [hσ]; exact hq.comp _ hinj
    have hiff : ∀ i, phi u p (u i) (u (q k₀)) = 0 ↔
        u i ∈ Submodule.span ℝ (Set.range fun k => u (q k)) := by
      intro i
      rw [← not_iff_not, ← ne_eq, phi_indep, linearIndependent_finCons, hrange]
      exact ⟨fun h => h.2, fun h => ⟨hli, h⟩⟩
    have hA : phi u p ξ (u (q k₀)) ≠ 0 :=
      hξ p i₁ (q k₀) fun h => hi₁ ((hiff i₁).1 h)
    have h1 := hstar p (q k₀) hA T fun i => (hT i).trans (hiff i).symm
    obtain ⟨L, hL⟩ := phi_right u p ξ
    have h2 : L (∑ i ∈ T, g i • u i) = 0 := by
      rw [← h1, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hL]; rfl
    rw [← hr, map_sum, Finset.sum_eq_single k₀] at h2
    · rw [map_smul, ← hL] at h2
      exact (mul_eq_zero.1 h2).resolve_right hA
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      rw [map_smul, ← hL]
      have := phi_mem u p ξ k'
      simp only [hp] at this
      rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hr]
  exact Finset.sum_eq_zero fun k _ => by rw [hr0 k, zero_smul]

/-- Descent from hyperplanes to lines. -/
lemma flat_zero {m : ℕ} {ι : Type} [Fintype ι] (u : ι → Space (m + 2))
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (g : ι → ℝ) (hg : ∑ i, g i • u i = 0)
    (hhyp : ∀ q : Fin (m + 1) → ι, LinearIndependent ℝ (fun k => u (q k)) → ∀ T : Finset ι,
      (∀ i, i ∈ T ↔ u i ∈ Submodule.span ℝ (Set.range fun k => u (q k))) →
      ∑ i ∈ T, g i • u i = 0) :
    ∀ r : ℕ, r ≤ m → ∀ W : Submodule ℝ (Space (m + 2)),
      Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W} = W →
      Module.finrank ℝ W + r = m + 1 → ∀ T : Finset ι, (∀ i, i ∈ T ↔ u i ∈ W) →
      ∑ i ∈ T, g i • u i = 0 := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ W hW hfr T hT
    obtain ⟨f, hf, hfs, hfl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
      {v | v ∈ Set.range u ∧ v ∈ W}
    replace hfs := hfs.trans hW
    have hfr' : Module.finrank ℝ (Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ W}) = m + 1 := by
      rw [hW]; omega
    have hf' : ∀ k, ∃ i, u i = f k := fun k => (hf k).1
    choose q hq using hf'
    have hcomp : (fun k => u (q (Fin.cast hfr'.symm k))) = f ∘ Fin.cast hfr'.symm := by
      funext k; simp [hq]
    refine hhyp (fun k => q (Fin.cast hfr'.symm k)) ?_ T fun i => ?_
    · rw [hcomp]; exact hfl.comp _ (Fin.cast_injective _)
    · have hs : Function.Surjective (Fin.cast hfr'.symm) := (finCongr hfr'.symm).surjective
      rw [hcomp, hs.range_comp, hfs]; exact hT i
  | succ r ih =>
    intro hr W hW hfr T hT
    -- the flat spanned by `W` and `u i`
    let V : ι → Submodule ℝ (Space (m + 2)) := fun i => W ⊔ Submodule.span ℝ {u i}
    have hWV : ∀ i, W ≤ V i := fun i => le_sup_left
    have huV : ∀ i, u i ∈ V i := fun i =>
      (le_sup_right : _ ≤ V i) (Submodule.mem_span_singleton_self _)
    have hVfr : ∀ i, u i ∉ W → Module.finrank ℝ (V i) = Module.finrank ℝ W + 1 := by
      intro i hi
      have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span ℝ {u i})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {u i}) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({u i} : Set (Space (m + 2)))
      have h3 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hWV i) fun h => hi (h ▸ huV i))
      show Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {u i}) = _
      have h3' : Module.finrank ℝ W < Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {u i}) := h3
      omega
    have hVeq : ∀ i j, u i ∉ W → u j ∉ W → u i ∈ V j → V i = V j := by
      intro i j hi hj hij
      apply Submodule.eq_of_le_of_finrank_eq
      · exact sup_le (hWV j) ((Submodule.span_singleton_le_iff_mem _ _).2 hij)
      · rw [hVfr i hi, hVfr j hj]
    have hVspan : ∀ i, Submodule.span ℝ {v | v ∈ Set.range u ∧ v ∈ V i} = V i := by
      intro i
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · refine sup_le ?_ ?_
        · conv_lhs => rw [← hW]
          exact Submodule.span_mono fun v hv => ⟨hv.1, hWV i hv.2⟩
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨i, rfl⟩, huV i⟩
    set 𝒱 : Finset (Submodule ℝ (Space (m + 2))) :=
      (Finset.univ.filter fun i => u i ∉ W).image V with h𝒱
    have h𝒱mem : ∀ F ∈ 𝒱, ∃ i, u i ∉ W ∧ V i = F := by
      intro F hF
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
      exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
    have hzero : ∀ F ∈ 𝒱, ∑ i with u i ∈ F, g i • u i = 0 := by
      intro F hF
      obtain ⟨i, hi, rfl⟩ := h𝒱mem F hF
      exact ih (by omega) (V i) (hVspan i) (by rw [hVfr i hi]; omega) _ fun j => by simp
    have hcount : ∀ i, (∑ F ∈ 𝒱, if u i ∈ F then g i • u i else 0) =
        (if u i ∈ W then ((𝒱.card : ℝ) - 1) • (g i • u i) else 0) + g i • u i := by
      intro i
      by_cases hi : u i ∈ W
      · rw [if_pos hi, Finset.sum_congr rfl (g := fun _ => g i • u i), Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ, sub_smul, one_smul, sub_add_cancel]
        intro F hF
        obtain ⟨j, -, rfl⟩ := h𝒱mem F hF
        rw [if_pos (hWV j hi)]
      · rw [if_neg hi, zero_add, Finset.sum_eq_single (V i)]
        · rw [if_pos (huV i)]
        · intro F hF hne
          obtain ⟨j, hj, rfl⟩ := h𝒱mem F hF
          rw [if_neg fun h => hne (hVeq i j hi hj h).symm]
        · intro h
          exact absurd (Finset.mem_image_of_mem V (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) h
    have hdouble : ∑ F ∈ 𝒱, ∑ i, (if u i ∈ F then g i • u i else 0) = 0 :=
      Finset.sum_eq_zero fun F hF => by rw [← Finset.sum_filter]; exact hzero F hF
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hcount i, Finset.sum_add_distrib, hg,
      add_zero, ← Finset.sum_filter, ← Finset.smul_sum] at hdouble
    have hT' : T = Finset.univ.filter fun i => u i ∈ W := by ext i; simp [hT]
    rw [hT']
    refine (smul_eq_zero.1 hdouble).resolve_left ?_
    -- there are at least two flats above `W`
    have hnot : ∀ W' : Submodule ℝ (Space (m + 2)), Module.finrank ℝ W' < m + 2 →
        ∃ i, u i ∉ W' := by
      intro W' hW'
      by_contra hcon
      push Not at hcon
      have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ W' := by
        rw [← hsp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hcon i
      rw [top_le_iff.1 h1, finrank_top, Module.finrank_fin_fun] at hW'
      exact lt_irrefl _ hW'
    obtain ⟨i, hi⟩ := hnot W (by omega)
    obtain ⟨j, hj⟩ := hnot (V i) (by rw [hVfr i hi]; omega)
    have hjW : u j ∉ W := fun h => hj (hWV i h)
    have h2 : 1 < 𝒱.card := Finset.one_lt_card.2
      ⟨V i, Finset.mem_image_of_mem V (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩),
        V j, Finset.mem_image_of_mem V (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjW⟩),
        fun h => hj (h ▸ huV j)⟩
    have h3 : (1 : ℝ) < 𝒱.card := by exact_mod_cast h2
    exact (sub_pos.2 h3).ne'

lemma sum_cons2 {m : ℕ} {ι : Type} [Fintype ι] (G : (Fin (m + 2) → ι) → ℝ) :
    ∑ f, G f = ∑ p : Fin m → ι, ∑ i, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => ι)).sum_comp, Fintype.sum_prod_type]
  have : ∀ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') =
      ∑ p : Fin m → ι, ∑ j, G (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) := by
    intro i
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  calc _ = ∑ i : ι, ∑ f' : Fin (m + 1) → ι, G (Fin.cons i f') := rfl
    _ = _ := by rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]

/-- Finite inequality for balanced odd masses with equality case. -/
lemma odd_part (m : ℕ) (ι : Type) [Fintype ι] (u : ι → Space (m + 2))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space (m + 2)) (hξ : generic u ξ)
    (c : Fin m → ι → ℝ) (hc : ∀ k i, 0 < c k i) (g : ι → ℝ) (hg : ∑ i, g i • u i = 0) :
      0 ≤ ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) ∧
      (∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) = 0 → g = 0) := by
  classical
  have hrow : ∀ (p : Fin m → ι) i j, rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι)) =
      Matrix.of (Fin.cons (u i) (Fin.cons (u j) (fun k => u (p k)) : Fin (m + 1) → Space (m + 2)) :
        Fin (m + 2) → Space (m + 2)) := by
    intro p i j
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;> simp [rows]
  have hd : ∀ (p : Fin m → ι) i j,
      (rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).det = phi u p (u i) (u j) := by
    intro p i j; rw [hrow]; rfl
  have hd0 : ∀ (p : Fin m → ι) i j,
      ((rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).updateRow 0 ξ).det =
        phi u p ξ (u j) := by
    intro p i j
    rw [hrow]; unfold phi; congr 1
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · simp
    · simp
  have hd1 : ∀ (p : Fin m → ι) i j,
      ((rows u (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι))).updateRow 1 ξ).det =
        phi u p (u i) ξ := by
    intro p i j
    rw [hrow]; unfold phi; congr 1
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply]
    · have : (a.succ.succ : Fin (m + 2)) ≠ 1 := by
        intro h; exact Fin.succ_ne_zero a (Fin.succ_injective _ (by simpa using h))
      simp [Matrix.updateRow_apply, this]
  have hgj : ∀ (p : Fin m → ι) i j, phi u p (u i) (u j) ≠ 0 → phi u p ξ (u j) ≠ 0 := by
    intro p i j h
    rw [← hd0 p i j]; exact hξ _ 0 (by rw [hd]; exact h)
  have hsign : ∀ d x y : ℝ, |d| * (Real.sign (x * d) * Real.sign (-y * d)) =
      -(|d| * (Real.sign y * Real.sign x)) := by
    intro d x y
    have hm : ∀ a b : ℝ, Real.sign (a * b) = Real.sign a * Real.sign b := by
      intro a b
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha,
            Real.sign_of_neg hb]; ring
        · simp
        · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha,
            Real.sign_of_pos hb]; ring
      · simp
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha,
            Real.sign_of_neg hb]; ring
        · simp
        · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha,
            Real.sign_of_pos hb]; ring
    rw [hm, hm, Real.sign_neg]
    rcases eq_or_ne d 0 with rfl | h
    · simp
    · rcases Real.sign_apply_eq_of_ne_zero d h with h | h <;> rw [h] <;> ring
  have hsum : ∑ f : Fin (m + 2) → ι, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) =
      ∑ p : Fin m → ι, (∏ k, c k (p k)) *
        (-∑ i, ∑ j, |phi u p (u i) (u j)| * (Real.sign (phi u p ξ (u i)) * g i) *
          (Real.sign (phi u p ξ (u j)) * g j)) := by
    rw [sum_cons2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold vsign
    rw [hd, hd0, hd1, phi_swap u p (u i) ξ]
    have h := hsign (phi u p (u i) (u j)) (phi u p ξ (u j)) (phi u p ξ (u i))
    have e1 : (Fin.cons i (Fin.cons j p : Fin (m + 1) → ι) : Fin (m + 2) → ι) 1 = j := by
      rw [← Fin.succ_zero_eq_one]; simp
    simp only [Fin.cons_zero, Fin.cons_succ, e1]
    linear_combination (g i * g j * ∏ k, c k (p k)) * h
  have hT := fun p => plane_term u p ξ g hg
  have hcp : ∀ p : Fin m → ι, 0 < ∏ k, c k (p k) := fun p => Finset.prod_pos fun k _ => hc k _
  rw [hsum]
  refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (hcp p).le (hT p).1, fun h0 => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun p _ => mul_nonneg (hcp p).le (hT p).1).1 h0
  have hstar := fun p => (hT p).2 ((mul_eq_zero.1 (hz p (Finset.mem_univ p))).resolve_left (hcp p).ne')
  have hflat := flat_zero u hsp g hg (hyper_zero u hsp ξ hgj g hstar) m le_rfl
  funext i
  have hne : u i ≠ 0 := by
    by_cases h : ∃ j, i ≠ j
    · obtain ⟨j, hj⟩ := h
      exact (hind i j hj).ne_zero 0
    · push Not at h
      intro h0
      have h1 : (⊤ : Submodule ℝ (Space (m + 2))) ≤ ⊥ := by
        rw [← hsp, Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [← h j, h0]; exact Submodule.zero_mem _
      have h2 := congrArg (fun W : Submodule ℝ (Space (m + 2)) => Module.finrank ℝ W) (le_bot_iff.1 h1)
      simp at h2
  have h := hflat (Submodule.span ℝ {u i}) (by
      apply le_antisymm
      · rw [Submodule.span_le]; exact fun v hv => hv.2
      · exact Submodule.span_mono (by
          rintro _ rfl; exact ⟨⟨i, rfl⟩, Submodule.mem_span_singleton_self _⟩))
    (by rw [finrank_span_singleton hne]; omega) {i} (fun j => by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact Submodule.mem_span_singleton_self _
      · intro hj
        by_contra hne'
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hj
        exact ((LinearIndependent.pair_iff' hne).1 (hind i j (Ne.symm hne'))) r hr)
  rw [Finset.sum_singleton] at h
  exact (smul_eq_zero.1 h).resolve_right hne
/-! ### The reduction -/

lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (m : ℕ) (hm : 3 ≤ m + 2)
    (E : Lines (m + 2)) (hE : spanningLines E) (C₀ : Polytope (m + 2))
    (hC₀ : coneRepresentative E C₀) (C : Fin m → Polytope (m + 2))
    (hC : ∀ i, coneRepresentative E (C i)) (x : Combination (m + 2) 1)
    (hx : allowedCombination E x) (hv : vanishesAfter x (C₀ :: List.ofFn C)) :
    0 ≤ hodgeValue x (List.ofFn C) ∧ (hodgeValue x (List.ofFn C) = 0 → vanishesAfter x []) := by
  obtain ⟨u, hu⟩ := exists_unit E hE
  obtain ⟨ξ, hξ⟩ := exists_generic u
  have hind := unit_indep E hE u hu
  have hsp := unit_span E hE u hu
  obtain ⟨hbal, hpair⟩ := h3 (m + 2) hm E hE u hu
  set c₀ : E → ℝ := fun L => facetMass C₀.val (u L) with hc₀
  set c : Fin m → E → ℝ := fun k L => facetMass (C k).val (u L) with hc
  have hc₀p : ∀ L, 0 < c₀ L := fun L => (cone_mass (by omega) E hE u hu C₀ hC₀ L).2
  have hcp : ∀ k L, 0 < c k L := fun k L => (cone_mass (by omega) E hE u hu (C k) (hC k) L).2
  set α : E → ℝ := fun L => (x.map (fun a => a.1 * facetMass (a.2 0).val (u L))).sum with hα
  set β : E → ℝ := fun L => (x.map (fun a => a.1 * facetMass (a.2 0).val (-u L))).sum with hβ
  set e : E → ℝ := fun L => (α L + β L) / 2 with he
  set g : E → ℝ := fun L => (α L - β L) / 2 with hg
  -- mass of a cone representative at a signed conormal
  have hcone : ∀ D : Polytope (m + 2), coneRepresentative E D → ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ L, facetMass D.val (s • u L) = facetMass D.val (u L) := by
    rintro D hD s (rfl | rfl) L
    · rw [one_smul]
    · rw [neg_one_smul]; exact (cone_mass (by omega) E hE u hu D hD L).1
  have hxs : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ L,
      (x.map (fun a => a.1 * facetMass (a.2 0).val (s • u L))).sum = e L + s * g L := by
    rintro s (rfl | rfl) L
    · simp only [one_smul, he, hg]; show α L = _; ring
    · simp only [neg_one_smul, he, hg]; show β L = _; ring
  have hxr : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ L,
      (x.map (fun a => a.1 * facetMass (refl (a.2 0)).val (s • u L))).sum = e L - s * g L := by
    intro s hs L
    have := hxs (-s) (by rcases hs with rfl | rfl <;> simp) L
    simp only [refl_mass, ← neg_smul]
    rw [this]; ring
  -- balance of the odd part
  have hgbal : ∑ L, g L • u L = 0 := by
    have key : ∀ l : Combination (m + 2) 1, allowedCombination E l →
        ∑ L : E, ((l.map (fun a => a.1 * facetMass (a.2 0).val (u L))).sum -
          (l.map (fun a => a.1 * facetMass (a.2 0).val (-u L))).sum) • u L = 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hl
        have h1' := ih fun b hb i => hl b (List.mem_cons_of_mem _ hb) i
        have h2' := congrArg (fun v => a.1 • v) (hbal (a.2 0) (hl a List.mem_cons_self 0))
        simp only [smul_zero, Finset.smul_sum] at h2'
        have h3' := congrArg₂ (· + ·) h2' h1'
        simp only [add_zero] at h3'
        rw [← h3', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp only [List.map_cons, List.sum_cons, smul_smul, ← add_smul]
        congr 1; ring
    have h := congrArg (fun v => (1 / 2 : ℝ) • v) (key x hx)
    simp only [smul_zero, Finset.smul_sum, smul_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun L _ => ?_
    congr 1
    simp only [hg, hα, hβ]; ring
  -- vertex formula for a product `P * P' * C`
  have hform : ∀ P P' : Polytope (m + 2), supportedBy E P → supportedBy E P' →
      scalarProduct (generatorFactors (P :: P' :: List.ofFn C)) =
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          (facetMass P.val (vsign u ξ f 0 • u (f 0)) *
            (facetMass P'.val (vsign u ξ f 1 • u (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ))) := by
    intro P P' hP hP'
    have h := h1 (m + 2) hm E hE u hu ξ hξ
      (Fin.cons P (Fin.cons P' C) : Fin (m + 2) → Polytope (m + 2)) (by
        intro i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
        · simpa using hP
        · simpa using hP'
        · simpa using (hC i).1)
    rw [List.ofFn_cons, List.ofFn_cons] at h
    rw [h]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hd : (rows u f).det = 0
    · simp [hd]
    · congr 1
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      congr 2
      refine Finset.prod_congr rfl fun k _ => ?_
      exact hcone (C k) (hC k) _ (vsign_cases u ξ hξ f hd _) _
  -- primitivity
  have hprim : ∑ f : Fin (m + 2) → E, |(rows u f).det| *
      (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) = 0 := by
    obtain ⟨Q, hQ⟩ := exists_volume (m + 2)
    have hz : (x.map (fun a => a.1 *
        scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C)))).sum = 0 := by
      unfold vanishesAfter at hv
      have hlen : 1 + (C₀ :: List.ofFn C).length = m + 2 := by simp; omega
      simp only [hlen, le_refl, if_true] at hv
      have hQ' := hv Q
      have hterm : ∀ a : ℝ × (Fin 1 → Polytope (m + 2)),
          a.1 * scalarProduct (generatorFactors (List.ofFn a.2 ++ C₀ :: List.ofFn C) ++
            [(m + 2, Q.val)]) =
          (a.1 * scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C))) *
            (volume Q.val).toReal := by
        intro a
        have h := h2 (m + 2) hm
          (Fin.cons (a.2 0) (Fin.cons C₀ C) : Fin (m + 2) → Polytope (m + 2)) Q
        rw [List.ofFn_cons, List.ofFn_cons] at h
        have hl : List.ofFn a.2 ++ C₀ :: List.ofFn C = a.2 0 :: C₀ :: List.ofFn C := by simp
        rw [hl, h]; ring
      simp only [hterm] at hQ'
      rw [list_sum_mul] at hQ'
      exact (mul_eq_zero.1 hQ').resolve_right hQ
    have hz2 : (x.map (fun a => a.1 *
        scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C)))).sum =
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          ((e (f 0) + vsign u ξ f 0 * g (f 0)) *
            (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) := by
      have hstep : x.map (fun a => a.1 *
          scalarProduct (generatorFactors (a.2 0 :: C₀ :: List.ofFn C))) =
          x.map (fun a => ∑ f : Fin (m + 2) → E,
            (a.1 * facetMass (a.2 0).val (vsign u ξ f 0 • u (f 0))) *
            (|(rows u f).det| * (facetMass C₀.val (vsign u ξ f 1 • u (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ)))) := by
        refine List.map_congr_left fun a ha => ?_
        rw [hform _ _ (hx a ha 0) hC₀.1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hstep, list_sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [list_sum_mul]
      by_cases hd : (rows u f).det = 0
      · simp [hd]
      · rw [hxs _ (vsign_cases u ξ hξ f hd _), hcone C₀ hC₀ _ (vsign_cases u ξ hξ f hd _)]
        ring
    rw [hz] at hz2
    have hodd := odd_pair u ξ g hgbal (fun p => c₀ (p 0) * ∏ k : Fin m, c k (p k.succ))
    simp only [Fin.succ_zero_eq_one] at hodd
    have hsplit : ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          ((e (f 0) + vsign u ξ f 0 * g (f 0)) *
            (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) =
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          (e (f 0) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) +
        ∑ f : Fin (m + 2) → E, |(rows u f).det| *
          ((vsign u ξ f 0 * g (f 0)) * (c₀ (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hsplit, hodd, add_zero] at hz2
    exact hz2.symm
  obtain ⟨hev, hev0⟩ := h4 m E u hind hsp c₀ c hc₀p hcp e hprim
  obtain ⟨hod, hod0⟩ := odd_part m E u hind hsp ξ hξ c hcp g hgbal
  -- the Hodge value
  have hval : hodgeValue x (List.ofFn C) =
      -(∑ f : Fin (m + 2) → E, |(rows u f).det| *
        (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ)))) +
      ∑ f : Fin (m + 2) → E, |(rows u f).det| *
        ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) := by
    have hin : ∀ a ∈ x, (x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
        scalarProduct (reflectedFactors (List.ofFn a.2) ++
          generatorFactors (List.ofFn b.2 ++ List.ofFn C)))).sum =
        ∑ f : Fin (m + 2) → E,
          (a.1 * facetMass (refl (a.2 0)).val (vsign u ξ f 0 • u (f 0))) *
          (-(|(rows u f).det| * ((e (f 1) + vsign u ξ f 1 * g (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ)))) := by
      intro a ha
      have hstep : x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
          scalarProduct (reflectedFactors (List.ofFn a.2) ++
            generatorFactors (List.ofFn b.2 ++ List.ofFn C))) =
          x.map (fun b => ∑ f : Fin (m + 2) → E,
            (b.1 * facetMass (b.2 0).val (vsign u ξ f 1 • u (f 1))) *
            (-(a.1 * facetMass (refl (a.2 0)).val (vsign u ξ f 0 • u (f 0)) *
              (|(rows u f).det| * ∏ k : Fin m, c k (f k.succ.succ))))) := by
        refine List.map_congr_left fun b hb => ?_
        have hl : reflectedFactors (List.ofFn a.2) ++
            generatorFactors (List.ofFn b.2 ++ List.ofFn C) =
            generatorFactors (refl (a.2 0) :: b.2 0 :: List.ofFn C) := by
          simp [reflectedFactors, generatorFactors, refl]
        rw [hl, hform _ _ (refl_supported E _ (hx a ha 0)) (hx b hb 0), Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hstep, list_sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [list_sum_mul]
      by_cases hd : (rows u f).det = 0
      · simp [hd]
      · rw [hxs _ (vsign_cases u ξ hξ f hd _)]; ring
    unfold hodgeValue
    rw [List.map_congr_left hin, list_sum_comm]
    have hm1 := mixed_swap u ξ e g c
    have hall : ∀ f : Fin (m + 2) → E, (x.map (fun a =>
          (a.1 * facetMass (refl (a.2 0)).val (vsign u ξ f 0 • u (f 0))) *
          (-(|(rows u f).det| * ((e (f 1) + vsign u ξ f 1 * g (f 1)) *
              ∏ k : Fin m, c k (f k.succ.succ)))))).sum =
        -(|(rows u f).det| * (e (f 0) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ)))) +
        |(rows u f).det| * ((vsign u ξ f 0 * g (f 0)) * ((vsign u ξ f 1 * g (f 1)) *
          ∏ k : Fin m, c k (f k.succ.succ))) +
        (|(rows u f).det| *
          ((vsign u ξ f 0 * g (f 0)) * (e (f 1) * ∏ k : Fin m, c k (f k.succ.succ))) -
        |(rows u f).det| *
          (e (f 0) * ((vsign u ξ f 1 * g (f 1)) * ∏ k : Fin m, c k (f k.succ.succ)))) := by
      intro f
      rw [list_sum_mul]
      by_cases hd : (rows u f).det = 0
      · simp [hd]
      · rw [hxr _ (vsign_cases u ξ hξ f hd _)]; ring
    rw [Finset.sum_congr rfl fun f _ => hall f, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hm1, sub_self, add_zero, Finset.sum_neg_distrib]
  refine ⟨by rw [hval]; linarith, fun h0 => ?_⟩
  rw [hval] at h0
  have he0 := hev0 (by linarith)
  have hg0 := hod0 (by linarith)
  have hαβ : ∀ L, α L = 0 ∧ β L = 0 := fun L => by
    have h1' : (α L + β L) / 2 = 0 := congrFun he0 L
    have h2' : (α L - β L) / 2 = 0 := congrFun hg0 L
    constructor <;> linarith
  unfold vanishesAfter
  rw [if_pos (by simp)]
  intro Q
  obtain ⟨h, h', hh⟩ := hpair Q
  have hstep : x.map (fun a => a.1 * scalarProduct
      (generatorFactors (List.ofFn a.2 ++ []) ++
        [(1 + ([] : List (Polytope (m + 2))).length, Q.val)])) =
      x.map (fun a => ∑ L : E, ((a.1 * facetMass (a.2 0).val (u L)) * h L +
        (a.1 * facetMass (a.2 0).val (-u L)) * h' L)) := by
    refine List.map_congr_left fun a ha => ?_
    have hl : generatorFactors (List.ofFn a.2 ++ []) ++
        [(1 + ([] : List (Polytope (m + 2))).length, Q.val)] =
        [(m + 2 - 1, (a.2 0).val), (1, Q.val)] := by
      simp [generatorFactors]
    rw [hl, hh _ (hx a ha 0), Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hstep, list_sum_comm]
  refine Finset.sum_eq_zero fun L _ => ?_
  rw [list_sum_add, list_sum_mul, list_sum_mul]
  have h1' : (x.map (fun a => a.1 * facetMass (a.2 0).val (u L))).sum = 0 := (hαβ L).1
  have h2' : (x.map (fun a => a.1 * facetMass (a.2 0).val (-u L))).sum = 0 := (hαβ L).2
  rw [h1', h2']; ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_16678_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hn E hE C₀ hC₀ C hC x hx hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact core h1 h2 h3 h4 m hn E hE C₀ hC₀ C hC x hx hv

end OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1
