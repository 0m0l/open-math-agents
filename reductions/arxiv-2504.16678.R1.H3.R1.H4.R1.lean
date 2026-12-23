import OMAReductions.R_arxiv_2504_16678_R1_H3_R1
import Mathlib

/-!
# Hodge-Riemann relations in degree `2 ≤ k`: geometry separated from finite algebra

Credit: @bigdegenenergy

For a finite arrangement `E` choose a unit conormal `u L` on every line `L`. A polytope supported
by `E` has a facet mass at each of the rays `u L` and `-u L`. A product of `r` generators is
described by a piecewise constant density on the `r`-flats spanned by the arrangement: every
`r`-tuple of rays contributes the product of its masses times its covolume on its open cone.

* `H1` (masses): facet masses are balanced, and a product of `n` generators is a finite sum.
* `H2` (density determines the class): if the density of a combination is zero, the class vanishes.
* `H3` (class determines the density): if the class vanishes, its density is zero.
* `H4` (finite Hodge-Riemann relations): the statement for balanced masses on a finite family of
  vectors. It contains no polytope and no volume.

The proof shows that the cone representatives have equal positive masses at `u L` and `-u L`, that
Euler-Verdier reflection exchanges the masses at `u L` and `-u L`, and that the Hodge value is the
finite Hodge value of the masses.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1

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

/-- The top product of the masses in the list `l` (of length `n`), evaluated at `ξ`. -/
private noncomputable def topProduct {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (vsign u ξ f i • u (f i))

/-- The two rays on the line of `u i`. -/
private def ray {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) : Space n :=
  if p.2 then u p.1 else -u p.1

open Classical in
/-- The density at `η` of the product of the masses in the list `l` on the flat `F`. A tuple of
rays that spans `F` contributes on its open cone, with its covolume as weight. -/
private noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

/-- The density of `x * tail` is zero at every generic point of every flat of the right
dimension. -/
private def cycleZero {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : Prop :=
  ∀ F : Submodule ℝ (Space n), Module.finrank ℝ F = k + tail.length →
    ∀ η ∈ F, (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum = 0

/-- The Hodge value of a combination of products of masses. -/
private noncomputable def massHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ ((List.ofFn a.2).map (fun w v => w (-v)) ++ (List.ofFn b.2 ++ tail))).sum).sum

/-- The facet masses of the polytopes in a combination. -/
private noncomputable def masses {n k : ℕ} (x : Combination n k) :
    List (ℝ × (Fin k → Space n → ℝ)) :=
  x.map fun a => (a.1, fun i => facetMass (a.2 i).val)

/-- Facet masses are balanced, and they give the products of `n` generators. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u →
    (∀ P : Polytope n, supportedBy E P →
      ∑ L : E, (facetMass P.val (u L) - facetMass P.val (-u L)) • u L = 0) ∧
    (∀ ξ : Space n, generic u ξ → ∀ l : List (Polytope n), l.length = n →
      (∀ P ∈ l, supportedBy E P) →
      scalarProduct (generatorFactors l) = topProduct u ξ (l.map fun P => facetMass P.val))

/-- A combination with zero density vanishes. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u →
    ∀ (k : ℕ) (x : Combination n k), allowedCombination E x →
    ∀ tail : List (Polytope n), (∀ P ∈ tail, supportedBy E P) →
      0 < k + tail.length → k + tail.length < n →
      cycleZero u (masses x) (tail.map fun P => facetMass P.val) → vanishesAfter x tail

/-- A combination that vanishes has zero density. -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ u : E → Space n, unitConormals E u →
    ∀ (k : ℕ) (x : Combination n k), allowedCombination E x →
    ∀ tail : List (Polytope n), (∀ P ∈ tail, supportedBy E P) →
      0 < k + tail.length → k + tail.length < n →
      vanishesAfter x tail → cycleZero u (masses x) (tail.map fun P => facetMass P.val)

/-- Hodge-Riemann relations for balanced masses on a finite spanning family of vectors. -/
def H4 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → 2 * k ≤ n → ∀ (ι : Type) [Fintype ι] (u : ι → Space n),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space n, generic u ξ →
    ∀ (c₀ : Space n → ℝ) (c : Fin (n - 2 * k) → Space n → ℝ),
      (∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i)) →
      (∀ j i, c j (-u i) = c j (u i) ∧ 0 < c j (u i)) →
    ∀ x : List (ℝ × (Fin k → Space n → ℝ)),
      (∀ a ∈ x, ∀ i, ∑ j, (a.2 i (u j) - a.2 i (-u j)) • u j = 0) →
      cycleZero u x (c₀ :: List.ofFn c) →
      0 ≤ massHodge u ξ x (List.ofFn c) ∧
        (massHodge u ξ x (List.ofFn c) = 0 → cycleZero u x [])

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

/-! ### Translation to masses -/

lemma reflected_eq {n : ℕ} (l : List (Polytope n)) :
    reflectedFactors l = generatorFactors (l.map refl) := by
  unfold reflectedFactors generatorFactors
  rw [List.map_map]
  rfl

lemma refl_masses {n : ℕ} (l : List (Polytope n)) :
    (l.map refl).map (fun P => facetMass P.val) =
      (l.map fun P => facetMass P.val).map (fun w v => w (-v)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun P _ => ?_
  funext v
  exact refl_mass P v

/-- The Hodge value is the finite Hodge value of the facet masses. -/
lemma hodge_masses (h1 : H1) {n k : ℕ} (hn : 3 ≤ n) (E : Lines n) (hE : spanningLines E)
    (u : E → Space n) (hu : unitConormals E u) (ξ : Space n) (hξ : generic u ξ)
    (x : Combination n k) (hx : allowedCombination E x) (tail : List (Polytope n))
    (ht : ∀ P ∈ tail, supportedBy E P) (hlen : 2 * k + tail.length = n) :
    hodgeValue x tail = massHodge u ξ (masses x) (tail.map fun P => facetMass P.val) := by
  unfold hodgeValue massHodge masses
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  simp only [Function.comp_apply]
  congr 1
  have h := (h1 n hn E hE u hu).2 ξ hξ ((List.ofFn a.2).map refl ++ (List.ofFn b.2 ++ tail))
    (by simp only [List.length_append, List.length_map, List.length_ofFn]; omega) (by
      intro P hP
      rcases List.mem_append.1 hP with hP | hP
      · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hQ
        exact refl_supported E _ (hx a ha i)
      · rcases List.mem_append.1 hP with hP | hP
        · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hP
          exact hx b hb i
        · exact ht P hP)
  have h' : reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ tail) =
      generatorFactors ((List.ofFn a.2).map refl ++ (List.ofFn b.2 ++ tail)) := by
    rw [reflected_eq]
    unfold generatorFactors
    simp only [List.map_append]
  rw [h', h, List.map_append, refl_masses, List.map_append]
  simp only [List.map_ofFn]
  rfl

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_16678_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n k hk hkn E hE C₀ hC₀ C hC x hx hv
  have hn : 3 ≤ n := by omega
  obtain ⟨u, hu⟩ := exists_unit E hE
  obtain ⟨ξ, hξ⟩ := exists_generic u
  have hCs : ∀ P ∈ List.ofFn C, supportedBy E P := by
    intro P hP
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hP
    exact (hC i).1
  have hCm : (List.ofFn C).map (fun P => facetMass P.val) =
      List.ofFn fun i => facetMass (C i).val := by
    rw [List.map_ofFn]; rfl
  have hz := h3 n hn E hE u hu k x hx (C₀ :: List.ofFn C) (by
      intro P hP
      rcases List.mem_cons.1 hP with rfl | hP
      · exact hC₀.1
      · exact hCs P hP) (by omega)
    (by rw [List.length_cons, List.length_ofFn]; omega) hv
  rw [List.map_cons, hCm] at hz
  have key := h4 n k hk hkn E u (fun L M h => unit_indep E hE u hu L M h) (unit_span E hE u hu)
    ξ hξ (facetMass C₀.val) (fun i => facetMass (C i).val)
    (fun L => cone_mass (by omega) E hE u hu C₀ hC₀ L)
    (fun j L => cone_mass (by omega) E hE u hu (C j) (hC j) L) (masses x) (by
      intro a ha i
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (h1 n hn E hE u hu).1 _ (hx b hb i)) hz
  have hh := hodge_masses h1 hn E hE u hu ξ hξ x hx (List.ofFn C) hCs
    (by rw [List.length_ofFn]; omega)
  rw [hCm] at hh
  rw [hh]
  exact ⟨key.1, fun h => h2 n hn E hE u hu k x hx [] (by simp) (by simp; omega) (by simp; omega)
    (key.2 h)⟩

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1
