import OMAReductions.R_g_gasca_maeztu_7_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H2 of R1

Every GC_7 set has seven collinear nodes. The proof does not need the six collinear nodes that H2
offers.

Outline. Suppose no line has seven nodes.
* Interpolation bounds how many nodes can use one line, by the number of nodes on it.
* A six-node line with seven users belongs to a collection: six lines that cover all but three
  nodes. There are three, four or five collections.
* An inequality for arrangements of real projective lines, applied to the dual of the nodes, gives
  a budget for the numbers of lines with three to six nodes.
* For each number of collections, counting uses against this budget gives a contradiction.

Starts from the statement by @thatoneguy006. Lemmas by @drdedge.
-/

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
theorem cover_eq {X : Finset Point} {x : Point} {L : Fin 7 → Equation}
    (cover : ∀ p ∈ X, (∃ i, through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, lineSet, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj : Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m
theorem off_curve {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card := by
  by_contra! small
  obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z : valAt p f = 0
  · rw [z, zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩), mul_zero]
theorem curve_capacity {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
theorem union_capacity {n : ℕ} {A : Finset Point} (h : IsGC n A)
    {ι : Type} (s : Finset ι) (L : ι → Equation)
    (good : ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e : s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2 := by
  let f := ∏ i ∈ s, form (L i)
  have nn : f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree : f.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A : Finset Point} (h : IsGC 7 A)
    {x : Point} (hx : x ∈ A) {L : Fin 7 → Equation}
    (good : ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov : ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x)
    (i : Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card := by
  let B := (univ.erase i).biUnion fun j => lineSet A (L j)
  have en : (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b : B.card ≤ 33 := by unfold B; omega
  have ss : B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q : (A.erase x) \ B ⊆ lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j,z⟩ := (cov y ha).mpr ne
    have ji : j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
theorem cover_as_sets {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    {L : Fin 7 → Equation} (good : ∀ i, proper (L i))
    (cov : ∀ p ∈ A, (∃ i, through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))) := by
  have inj : Function.Injective (fun i => lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub : lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)) := by
      exact fun a ha => mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩, eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A) :
    ∃ S, IsCover A x S := by
  obtain ⟨L,good,cov⟩ := h.2 x hx
  exact ⟨_,cover_as_sets (L := L) h hx good cov⟩
def users (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :=
  A.filter fun y => l ∈ S y
def restrictLine (m b : ℝ) : Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b : ℝ) (R : Finset Point) (d : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
theorem mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ} :
    p ∈ V m b R d ↔ ∃ f : Curve, f.totalDegree ≤ d ∧
      (∀ x ∈ R, valAt x f = 0) ∧ restrictLine m b f = p := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b : ℝ) (R : Finset Point) (d : ℕ) :
    Module.Finite ℝ (V m b R d) := by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def residualProduct (S : Point → Finset (Finset Point)) (l : Finset Point)
    (u : Finset Point → Equation) (y : Point) : Curve :=
  ∏ t ∈ (S y).erase l, form (u t)
theorem residual_separator {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point}
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l) :
    (residualProduct S l u y).totalDegree ≤ 6 ∧ valAt y (residualProduct S l u y) ≠ 0 ∧
      ∀ x ∈ A, x ∉ l → x ≠ y → valAt x (residualProduct S l u y) = 0 := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  have hh := cov y ha
  unfold residualProduct
  refine ⟨?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := (S y).erase l) (fun t _ => form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k := (mem_erase.mp ht).2
    have a : y ∈ t := by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a : x ∈ (S y).biUnion id := by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp a
    change x ∈ t at hxt
    have neq : t ≠ l := fun e => hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2
theorem user_product {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (m b : ℝ)
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l) :
    (∏ t ∈ (S y).erase l, restrictLine m b (form (u t))) ∈ V m b (A \ (l ∪ users A S l)) 6 := by
  obtain ⟨hf,_,z⟩ := residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    exact z x xa (fun a => xn (mem_union_left _ a))
      (fun e => xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem common_factor_budget {A : Finset Point} (h : IsGC 7 A)
    {x y : Point} {S T : Finset (Finset Point)} (hs : IsCover A x S) (ht : IsCover A y T) :
    34 ≤ ((S ∩ T).biUnion id).card + (7 - (S ∩ T).card)^2 := by
  let U := (S ∩ T).biUnion id
  let P := (S \ T) ×ˢ (T \ S)
  let B := P.biUnion fun p => p.1 ∩ p.2
  have sub : A ⊆ insert x (insert y (U ∪ B)) := by
    intro a ha
    by_cases ax : a = x
    · exact mem_insert.mpr (Or.inl ax)
    by_cases ay : a = y
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl ay)))
    have haS : a ∈ S.biUnion id := hs.2.2.symm ▸ mem_erase.mpr ⟨ax, ha⟩
    have haT : a ∈ T.biUnion id := ht.2.2.symm ▸ mem_erase.mpr ⟨ay, ha⟩
    obtain ⟨s,ss,as⟩ := mem_biUnion.mp haS
    obtain ⟨t,tt,at'⟩ := mem_biUnion.mp haT
    refine mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr ?_))
    by_cases st : s ∈ T
    · exact Or.inl (mem_biUnion.mpr ⟨s,mem_inter.mpr ⟨ss,st⟩,as⟩)
    by_cases ts : t ∈ S
    · exact Or.inl (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨ts,tt⟩,at'⟩)
    exact Or.inr (mem_biUnion.mpr ⟨(s,t), mem_product.mpr
      ⟨mem_sdiff.mpr ⟨ss,st⟩,mem_sdiff.mpr ⟨tt,ts⟩⟩, mem_inter.mpr ⟨as,at'⟩⟩)
  have b : B.card ≤ P.card := by
    refine card_biUnion_le.trans ?_
    have c : ∀ p ∈ P, (p.1 ∩ p.2).card ≤ 1 := by
      intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨s,st⟩ := mem_sdiff.mp a
      obtain ⟨t,_⟩ := mem_sdiff.mp b
      exact (hs.2.1 _ s).overlap (ht.2.1 _ t) (fun e => st (e.symm ▸ t))
    simpa using sum_le_sum (s := P) c
  have a := card_le_card sub
  have u := card_insert_le x (insert y (U ∪ B))
  have v := card_insert_le y (U ∪ B)
  have z := card_union_le U B
  have sx := card_sdiff_add_card_inter S T
  have ty := card_sdiff_add_card_inter T S
  rw [hs.1] at sx
  rw [ht.1, inter_comm T S] at ty
  unfold P at b
  rw [card_product, show (S \ T).card = 7 - (S ∩ T).card by omega,
    show (T \ S).card = 7 - (S ∩ T).card by omega, ← sq] at b
  rw [h.1] at a
  change 34 ≤ U.card + _
  omega
theorem common_factor_count {A : Finset Point}
    {x y : Point} (hx : x ∈ A) (ne : x ≠ y) {S T : Finset (Finset Point)}
    (hs : IsCover A x S) (ht : IsCover A y T) : (S ∩ T).card ≤ 6 := by
  have sub : S ∩ T ⊆ S := inter_subset_left
  have sub' : S ∩ T ⊆ T := inter_subset_right
  by_contra! gt
  have es := eq_of_subset_of_card_le sub (by rw [hs.1]; omega)
  have et := eq_of_subset_of_card_le sub' (by rw [ht.1]; omega)
  have eq : A.erase x = A.erase y := by
    rw [← hs.2.2, ← ht.2.2, es.symm.trans et]
  have m : x ∈ A.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at m
  exact notMem_erase _ _ m
theorem common_node_budget {A : Finset Point} {k : ℕ} (c : Capped A k)
    {x y : Point} {S T : Finset (Finset Point)} (hs : IsCover A x S)
    (_ht : IsCover A y T) :
    ((S ∩ T).biUnion id).card ≤ (S ∩ T).card * k := by
  refine card_biUnion_le.trans ?_
  have g : ∀ u ∈ S ∩ T, u.card ≤ k := fun u hu => (hs.2.1 u (mem_inter.mp hu).1).le c
  simpa using sum_le_sum (s := S ∩ T) g
theorem common_six {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {x y : Point} (hx : x ∈ A) (ne : x ≠ y) {S T : Finset (Finset Point)}
    (hs : IsCover A x S) (ht : IsCover A y T) :
    (S ∩ T).card ≤ 2 ∨
    (S ∩ T).card = 3 ∧ ((S ∩ T).biUnion id).card = 18 ∨
    (S ∩ T).card = 5 ∧ ((S ∩ T).biUnion id).card = 30 ∨
    (S ∩ T).card = 6 ∧ 33 ≤ ((S ∩ T).biUnion id).card := by
  have a := common_factor_budget h hs ht
  have b := common_factor_count hx ne hs ht
  have d := common_node_budget c hs ht
  generalize (S ∩ T).card = r at *
  interval_cases r <;> norm_num at * <;> omega
open Polynomial
theorem linear_coprime_of_sep {P Q : ℝ[X]} (deg : P.natDegree = 1)
    (sep : ∀ r : ℝ, P.eval r = 0 → Q.eval r ≠ 0) : IsCoprime P Q := by
  have nz : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d : P.degree = 1 := by rw [degree_eq_natDegree nz, deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩ := Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e : P.eval r = 0 := hr
  apply sep r e
  rw [eval_mul,e,zero_mul]
theorem common_dvd_prod_inter {α : Type*} [DecidableEq α]
    {B C : Finset α} {f : α → ℝ[X]}
    (co : ∀ u ∈ B, ∀ v ∈ C, u ≠ v → IsCoprime (f u) (f v))
    {g : ℝ[X]} (hB : g ∣ ∏ u ∈ B, f u) (hC : g ∣ ∏ u ∈ C, f u) :
    g ∣ ∏ u ∈ B ∩ C, f u := by
  have cop : IsCoprime (∏ u ∈ B, f u) (∏ v ∈ C \ (B ∩ C), f v) := by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc, hn⟩ := mem_sdiff.mp hv
    exact co u hu v hvc fun e => hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B ∩ C ⊆ C from inter_subset_right)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical
theorem transverse_forms {A : Finset Point} (T : Finset (Finset Point))
    (u : Finset Point → Equation) (good : ∀ t ∈ T, proper (u t))
    (trace : ∀ t ∈ T, t = lineSet A (u t)) :
    ∃ m b : ℝ, (∀ p ∈ A, p.2 ≠ m*p.1+b) ∧
      (∀ t ∈ T, (restrictLine m b (form (u t))).natDegree = 1) ∧
      (∀ t ∈ T, ∀ w ∈ T, t ≠ w → ∀ r : ℝ,
        (restrictLine m b (form (u t))).eval r = 0 →
        (restrictLine m b (form (u w))).eval r ≠ 0) := by
  let slopes := T.image fun t => -(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩ := slopes.exists_notMem
  have nz (t) (ht : t ∈ T) : (u t).1 + (u t).2.1*m ≠ 0 := by
    intro e
    by_cases c : (u t).2.1 = 0
    · exact (good t ht).elim (fun h => h (by simpa [c] using e)) (fun h => h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i : ↥(T ×ˢ T)) : Set ℝ :=
    {b | i.val.1 ≠ i.val.2 ∧ ∃ r : ℝ, through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i : ↥(T ×ˢ T)) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht := (mem_product.mp i.property).1
    have hw := (mem_product.mp i.property).2
    by_contra bc
    have diff : (r,m*r+b) ≠ (s,m*s+c) := by
      simp only [Ne, Prod.mk.injEq]
      rintro ⟨rfl,e⟩
      exact bc (add_left_cancel e)
    apply ne
    refine (trace _ ht).trans (Eq.trans ?_ (trace _ hw).symm)
    unfold lineSet
    apply filter_congr
    intro z _
    exact ⟨through_of_shared (good _ ht) diff hr hs hr' hs',
      through_of_shared (good _ hw) diff hr' hs' hr hs⟩
  let pts := A.image fun p => p.2 - m*p.1
  obtain ⟨b,hb⟩ := (pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t) : restrictLine m b (form (u t)) =
      C ((u t).1+(u t).2.1*m) * X + C ((u t).2.1*b+(u t).2.2) := by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r : ℝ) (h : (restrictLine m b (form (u t))).eval r = 0) :
      through (u t) (r,m*r+b) := by
    simp only [val,eval_add,eval_mul,eval_C,eval_X] at h
    unfold through
    dsimp
    linear_combination h
  refine ⟨m,b,?_,?_,?_⟩
  · intro p hp e
    exact hb (.inl (mem_image.mpr ⟨p,hp,by linarith⟩))
  · intro t ht
    rw [val,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (nz t ht), natDegree_X]
    · rw [natDegree_C_mul (nz t ht), natDegree_X,natDegree_C]; decide
  · intro t ht w hw ne r hr hr'
    exact hb (.inr (Set.mem_iUnion.mpr ⟨⟨(t,w),mem_product.mpr ⟨ht,hw⟩⟩,
      ne,r,root t r hr,root w r hr'⟩))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
noncomputable def timesX : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X
abbrev Space (K : Type*) [Field K] := Submodule K K[X]
noncomputable def Up (V : Space K) := V ⊔ V.map timesX
noncomputable def Down (V : Space K) := V ⊓ V.comap timesX
theorem injX : Function.Injective (timesX (K := K)) := by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h
theorem map_dim (V : Space K) :
    finrank K (V.map timesX) = finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K := K)) (injX (K := K)) V).finrank_eq.symm
theorem conservation (V : Space K) [FiniteDimensional K V] :
    finrank K (Up V) + finrank K (Down V) = 2 * finrank K V := by
  have h : (Down V).map timesX = V ⊓ V.map timesX := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq, map_dim, two_mul]
theorem ne_bot (V : Space K) (h : 0 < finrank K V) : V ≠ ⊥ := by
  intro eq
  subst V
  simp at h
theorem strict (V : Space K) (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d) : V < Up V := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i : ℕ) : ∃ q ∈ V, q ≠ 0 ∧ i ≤ q.natDegree := by
    induction i with
    | zero => exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨q,hq,nz,deg⟩ := ih
      refine ⟨X*q,incl ((show V.map timesX ≤ Up V from le_sup_right) (show timesX q ∈ V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩ := aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V : Space K) [FiniteDimensional K V] : FiniteDimensional K (Up V) := by
  unfold Up
  infer_instance
theorem growth (V : Space K) [FiniteDimensional K V] (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d) :
    finrank K V + 1 ≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)
theorem equality (V : Space K) [FiniteDimensional K V] (h : 0 < finrank K V)
    {d : ℕ} (bound : ∀ p ∈ V, p.natDegree ≤ d)
    (small : finrank K (Up V) ≤ finrank K V + 1) :
    ∃ g : K[X], g ≠ 0 ∧ ∀ p ∈ V, g ∣ p ∧ p.natDegree + 1 ≤ g.natDegree + finrank K V := by
  by_cases one : finrank K V = 1
  · obtain ⟨g,hg,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e : (K ∙ g) = V := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd : Down V ≤ V := inf_le_left
  let _ : FiniteDimensional K (Down V) := Submodule.finiteDimensional_of_le hd
  have size : finrank K (Down V) + 1 = finrank K V := by
    have := conservation V
    have := growth V h bound
    omega
  have pos : 0 < finrank K (Down V) := by omega
  have bd : ∀ p ∈ Down V, p.natDegree ≤ d := fun p hp => bound p (hd hp)
  have le : Up (Down V) ≤ V := by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq := Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩ := equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  change g ∣ a + X*c ∧ (a + X*c).natDegree + 1 ≤ _
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1 := (H a ha).2
  have d2 := (H c hc).2
  have := natDegree_add_le a (X*c)
  have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
  rw [natDegree_X] at hm
  omega
termination_by finrank K V
decreasing_by omega
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
def SliceData : Prop :=
  ∀ (m b : ℝ) (R : Finset Point), (∀ p ∈ R, p.2 ≠ m*p.1+b) →
    (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
    (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧
    (∀ i, finrank ℝ (V m b R (i+1)) + finrank ℝ (I R i) = finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem mem_V_succ {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,e⟩ := mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩
theorem mul_X_mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : Polynomial.X * p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,rfl⟩ := mem_V.mp hp
  refine mem_V.mpr ⟨X 0 * f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]
theorem natDegree_mem_V {m b : ℝ} {R : Finset Point} {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ V m b R d) : p.natDegree ≤ d := by
  obtain ⟨f,h,_,rfl⟩ := mem_V.mp hp
  let x : Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i : Fin 2) : (x i).natDegree ≤ 1 := by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree ≤ d
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hi).trans h)
  apply sum_le_sum
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b : ℝ) : Curve := X 1 - (C m * X 0 + C b)
private theorem axis_val (m b : ℝ) (p : Point) :
    valAt p (axis m b) = p.2 - (m*p.1 + b) := by
  simp [valAt,axis]
private theorem axis_ne (m b : ℝ) : axis m b ≠ 0 := by
  intro e
  have a := axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b : ℝ) : (axis m b).totalDegree = 1 := by
  have h : (axis m b).totalDegree ≤ 1 := by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e := (totalDegree_eq_zero_iff_eq_C (p := axis m b)).mp (by omega)
  have a := axis_val m b (0,b)
  have c := axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b : ℝ) : restrictLine m b (axis m b) = 0 := by
  simp [restrictLine,axis]
private theorem axis_dvd (m b : ℝ) {f : Curve} (h : restrictLine m b f = 0) :
    axis m b ∣ f := by
  let g : Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R := ℝ) (X 0 : Curve)).comp (restrictLine m b)
  have d (p : Curve) : axis m b ∣ p - g p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq : g (C a) = C a := g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi : axis m b ∣ (X i : Curve) - g (X i) := by
        fin_cases i
        · simp [g,restrictLine]
        · have eg : g (X 1) = C m * X 0 + C b := by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b ∣ X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p * X i - g p * g (X i) = (p-g p)*X i + g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e : g f = 0 := by simp only [g, AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b : ℝ) (R : Finset Point) (d : ℕ) :
    ↥(I R d) →ₗ[ℝ] ↥(I R (d+1)) where
  toFun p := ⟨⟨axis m b * p.val.val, by
    rw [mem_restrictTotalDegree]
    have pd := (mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩, by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b * p.val.val) = 0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q := Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p := Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b : ℝ) (R : Finset Point) (d : ℕ) :
    ↥(I R d) →ₗ[ℝ] Polynomial ℝ :=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b : ℝ) (R : Finset Point) (d : ℕ) :
    LinearMap.range (proj m b R d) = V m b R d := by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    LinearMap.ker (proj m b R (d+1)) = LinearMap.range (axisMul m b R d) := by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val = 0 ↔ _
  constructor
  · intro h
    obtain ⟨g,e⟩ := axis_dvd m b h
    have dg : g.totalDegree ≤ d := by
      by_cases z : g = 0
      · simp [z]
      have t := (mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q : DSpace d := ⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz : q ∈ I R d := by
      apply mem_I.mpr
      intro x hx
      have a := mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b * q.val.val) = 0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G : Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] F) (g : G →ₗ[ℝ] E) (W : Submodule ℝ F)
    (inj : Function.Injective g) (hr : LinearMap.range f = W)
    (hk : LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E := by
  have t := f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G : Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] Polynomial ℝ) (g : G →ₗ[ℝ] E) (W : Submodule ℝ (Polynomial ℝ))
    (inj : Function.Injective g) (hr : LinearMap.range f = W)
    (hk : LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E :=
  rank_restriction (F := Polynomial ℝ) f g W inj hr hk
theorem slice_dim (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    finrank ℝ (V m b R (d+1)) + finrank ℝ (I R d) = finrank ℝ (I R (d+1)) := by
  have inj : Function.Injective (axisMul m b R d) := by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x : ↥(I R (d+1)) => x.val.val) e)))
  have q := rank_restriction_real (E := ↥(I R (d+1))) (G := ↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q
theorem slice_zero (m b : ℝ) (R : Finset Point) :
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0) := by
  have inj : Function.Injective (proj m b R 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d := (mem_restrictTotalDegree _ _ _).mp p.val.property
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val = 0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val = 0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]
theorem slice_sum (m b : ℝ) (R : Finset Point) (d : ℕ)
    (avoid : ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    (∑ i ∈ range (d+1), finrank ℝ (V m b R i)) = finrank ℝ (I R d) := by
  induction d with
  | zero => simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem all_slices : SliceData := by
  intro m b R avoid
  refine ⟨fun _ _ hp => natDegree_mem_V hp, ?_, fun d => slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp => mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem irreducible_crossing {u : Equation} {p q : Point}
    (hp : through u p) (hq : ¬ through u q) : Irreducible (form u) := by
  have e : (form u).totalDegree = 1 := by
    have a := (form_through _ _).mpr hp
    have b := mt (form_through _ _).mp hq
    have d := form_degree u
    by_contra hn
    have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt, aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f : form u = 0 := by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
    (g : ι → Curve) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j, mem_insert_of_mem hj, h⟩
private theorem cp_through {u v : Equation} (d : form u ∣ form v) {p : Point}
    (h : through u p) : through v p := by
  have a := (form_through _ _).mpr h
  have b := map_dvd (valAt p) d
  rw [a, zero_dvd_iff] at b
  exact (form_through _ _).mp b
theorem trace_factor {X : Finset Point} {u : Equation} {x : Point}
    (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
    {n : ℕ} {L : Fin n → Equation} (hL : ∀ j, ¬ through (L j) x)
    (d : form u ∣ ∏ j, form (L j)) :
    ∃ j, lineSet X (L j) = lineSet X u := by
  obtain ⟨y,hy⟩ := hu
  have hy' := (mem_filter.mp hy).2
  have hu' := irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
  have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i, ?_⟩
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩
noncomputable def offCarriers {s : ℕ} (X : Finset Point) (Q : Fin s → Equation) :=
  X \ univ.biUnion (fun i => lineSet X (Q i))
theorem mem_offCarriers {s : ℕ} {X : Finset Point} {Q : Fin s → Equation} {x : Point} :
    x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
  simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
    not_exists]
  apply and_congr_right
  intro h
  simp [h]
theorem remove_trace_factors {s n : ℕ} {X : Finset Point} {Q : Fin s → Equation}
    (hdis : Function.Injective fun i => lineSet X (Q i))
    {x : Point} {L : Fin n → Equation} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
    (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
    (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
    ∃ R : Fin (n-s) → Equation, (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
      ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
  choose f hf using hh
  have inj : Function.Injective f := by
    intro i j eq
    exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
  let U := (univ.image f)ᶜ
  have cardU : U.card = n-s := by
    simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq cardU).symm
  refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
  intro y hy
  have h := (mem_offCarriers.mp hy)
  constructor
  · rintro ⟨i,hi⟩
    exact (cover y h.1).mp ⟨_,hi⟩
  intro ne
  obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
  have mem : j ∈ U := by
    apply mem_compl.mpr
    intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hh' : y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
    rw [hf i] at hh'
    exact h.2 i (mem_filter.mp hh').2
  obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
  exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
private theorem cp_degree {n : ℕ} (L : Fin n → Equation) :
    (∏ i, form (L i)).totalDegree ≤ n := by
  refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => form_degree (L i)))
private theorem cp_zero {n : ℕ} {L : Fin n → Equation} {y : Point}
    (h : ∃ i, through (L i) y) : valAt y (∏ i, form (L i)) = 0 := by
  obtain ⟨i,hi⟩ := h
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
theorem gc_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
    (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
  have nz : valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e : y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e : y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]
theorem gc_complement {X : Finset Point} {n s : ℕ} (h : IsGC n X) (hs : s ≤ n)
    (Q : Fin s → Equation) (hne : ∀ i, (lineSet X (Q i)).Nonempty)
    (hdis : Function.Injective fun i => lineSet X (Q i))
    (hcard : (offCarriers X Q).card = (n-s+2)*(n-s+1)/2) :
    IsGC (n-s) (offCarriers X Q) := by
  refine ⟨hcard, ?_⟩
  intro x hx
  obtain ⟨hxX,havoid⟩ := mem_offCarriers.mp hx
  obtain ⟨L,good,cov⟩ := h.2 x hxX
  have cover : ∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x := cov
  have non : ∀ i, ¬ through (L i) x :=
    fun i hi => (cover x hxX).mp ⟨i,hi⟩ rfl
  have small : ((offCarriers X Q).erase x).card < (n-s+2)*(n-s+1)/2 := by
    rw [← hcard]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (n-s) _ small
  let B := ∏ i, form (Q i)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact havoid i ((form_through _ _).mp (by rw [e,map_zero]))
  have bd : (B*T).totalDegree ≤ n := by
    refine (totalDegree_mul ..).trans ?_
    exact (Nat.add_le_add (cp_degree Q) td).trans (by omega)
  have bz : ∀ y ∈ X, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hl : ∃ i, through (Q i) y
    · exact mul_eq_zero_of_left (cp_zero hl) _
    · apply mul_eq_zero_of_right
      exact tz _ (mem_erase.mpr ⟨ne, mem_offCarriers.mpr ⟨hy,not_exists.mp hl⟩⟩)
  have pz : ∀ y ∈ X, y ≠ x → valAt y (∏ i, form (L i)) = 0 :=
    fun y hy ne => cp_zero ((cover y hy).mpr ne)
  have dv := gc_separator_multiple h (cp_degree L) bd (mul_ne_zero bn tn) pz bz
  apply remove_trace_factors hdis good cover
  intro i
  apply trace_factor (hne i) (havoid i) non
  have di : form (Q i) ∣ B :=
    dvd_prod_of_mem (fun j => form (Q j)) (mem_univ i)
  exact (dvd_mul_of_dvd_left di T).trans dv
def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
def CanSep (d : ℕ) (Y : Finset Point) (x : Point) : Prop :=
  ∃ G, Separates d Y x G
theorem interpolate_users {Y : Finset Point} {d : ℕ} (g : ↥Y → ℝ)
    (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G : DSpace d, samples Y d G = g := by
  have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e : g x = 0
    · exact ⟨0, fun y => by simp [e]⟩
    obtain ⟨P, hp, hx, hz⟩ := h x e
    refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x, G x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp
theorem line_separates_two {p q : Point} (ne : q ≠ p) :
    ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq : q.1 = p.1
  · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
theorem line_dvd_form {u v : Equation} {z : Point}
    (hg : proper u) (hu : through u z) (hv : through v z)
    (hd : u.2.1 * v.1 - u.1 * v.2.1 = 0) :
    form u ∣ form v := by
  have ex : ∃ c : ℝ, v.1 = c*u.1 ∧ v.2.1 = c*u.2.1 := by
    rcases hg with h|h
    · refine ⟨v.1/u.1,(div_mul_cancel₀ _ h).symm,?_⟩
      field_simp
      nlinarith
    refine ⟨v.2.1/u.2.1,?_,(div_mul_cancel₀ _ h).symm⟩
    field_simp
    nlinarith
  obtain ⟨c,a,b⟩ := ex
  have e : v.2.2 = c*u.2.2 := by
    unfold through at hu hv
    rw [a,b] at hv
    linear_combination hv - c*hu
  refine ⟨C c, ?_⟩
  unfold form
  rw [a,b,e,map_mul,map_mul,map_mul]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
private theorem almost_subset {α : Type} [DecidableEq α] {X Y : Finset α}
    (s : X.card = 7) (h : 6 ≤ (X ∩ Y).card)
    {e : α} (ex : e ∈ X) (ey : e ∉ Y) :
    X.erase e ⊆ Y := by
  have c := card_sdiff_add_card_inter X Y
  have k : (X \ Y).card ≤ 1 := by omega
  intro i hi
  obtain ⟨ne, ix⟩ := mem_erase.mp hi
  by_contra m
  exact ne (card_le_one.mp k i (mem_sdiff.mpr ⟨ix,m⟩) e (mem_sdiff.mpr ⟨ex,ey⟩))
private theorem common_or_small_union {α β : Type} [DecidableEq α] (U : Finset β) (S : β → Finset α)
    (size : ∀ a ∈ U, (S a).card = 7)
    (near : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (S a ∩ S b).card = 6)
    {x y : β} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    (∀ t ∈ U, S x ∩ S y ⊆ S t) ∨ ∀ t ∈ U, S t ⊆ S x ∪ S y := by
  have cap (a : β) (ha : a ∈ U) (b : β) (hb : b ∈ U) : 6 ≤ (S a ∩ S b).card := by
    by_cases eq : a = b
    · subst b
      rw [inter_self, size a ha]
      decide
    · exact (near a ha b hb eq).ge
  by_cases all : ∀ t ∈ U, S t ⊆ S x ∪ S y
  · exact Or.inr all
  left
  push Not at all
  obtain ⟨w,hw,out⟩ := all
  obtain ⟨e,ew,eno⟩ := not_subset.mp out
  have sub : (S w).erase e ⊆ S x ∩ S y :=
    subset_inter (almost_subset (size w hw) (cap w hw x hx) ew
      (fun m => eno (mem_union_left _ m)))
      (almost_subset (size w hw) (cap w hw y hy) ew (fun m => eno (mem_union_right _ m)))
  have we : (S w).erase e = S x ∩ S y :=
    eq_of_subset_of_card_le sub (by rw [card_erase_of_mem ew,size w hw,near x hx y hy ne])
  intro t ht
  by_cases et : e ∈ S t
  · have a : (S t).erase e ⊆ S x ∩ S y :=
      subset_inter (almost_subset (size t ht) (cap t ht x hx) et
        (fun m => eno (mem_union_left _ m)))
        (almost_subset (size t ht) (cap t ht y hy) et (fun m => eno (mem_union_right _ m)))
    have te : (S t).erase e = S x ∩ S y :=
      eq_of_subset_of_card_le a (by rw [card_erase_of_mem et,size t ht,near x hx y hy ne])
    rw [← te]
    exact erase_subset _ _
  · rw [← we]
    exact almost_subset (size w hw) (cap w hw t ht) ew et
theorem six_shared_diameter {A : Finset Point} (h : IsGC 7 A)
    {U : Finset Point} (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ y ∈ U, IsCover A y (S y))
    (near : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (S x ∩ S y).card = 6)
    {D : Finset (Finset Point)} (fixed : ∀ y ∈ U, D ⊆ S y) :
    U.card ≤ 3 ∨ U.card + D.card ≤ 8 := by
  by_cases small : U.card ≤ 3
  · exact Or.inl small
  right
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have size : ∀ a ∈ U, (S a).card = 7 := fun a ha => (cov a ha).1
  rcases common_or_small_union U S size near hx hy ne with shared | top
  · have b := common_factor_budget h (cov x hx) (cov y hy)
    rw [near x hx y hy ne] at b
    have ss : (S x ∩ S y).biUnion id ⊆ A \ U := by
      intro z hz
      obtain ⟨l,hl,hz⟩ := mem_biUnion.mp hz
      have za := ((cov x hx).2.1 _ (mem_inter.mp hl).1).sub hz
      refine mem_sdiff.mpr ⟨za,?_⟩
      intro zu
      have bad : z ∈ (S z).biUnion id := mem_biUnion.mpr ⟨l,shared z zu hl,hz⟩
      rw [(cov z zu).2.2] at bad
      exact notMem_erase _ _ bad
    have eq := card_le_card ss
    rw [card_sdiff_of_subset sub,h.1] at eq
    omega
  · let W := S x ∪ S y
    have sizeW : W.card = 8 := by
      have ca := card_union_add_card_inter (S x) (S y)
      rw [near x hx y hy ne,size x hx,size y hy] at ca
      unfold W
      omega
    have fs : ∀ t ∈ U, ∃ f ∈ W \ D, S t = W.erase f := by
      intro t ht
      have st : S t ⊆ W := top t ht
      have a : (W \ S t).card = 1 := by rw [card_sdiff_of_subset st,sizeW,size t ht]
      obtain ⟨f,ef⟩ := card_eq_one.mp a
      have gf : f ∈ W \ S t := by rw [ef]; simp
      obtain ⟨fw,fn⟩ := mem_sdiff.mp gf
      refine ⟨f,mem_sdiff.mpr ⟨fw, fun h => fn (fixed t ht h)⟩,?_⟩
      exact eq_of_subset_of_card_le (fun b hb => mem_erase.mpr
        ⟨fun e => fn (e ▸ hb),st hb⟩) (by rw [card_erase_of_mem fw,sizeW,size t ht])
    choose! f hf eq using fs
    have inj : Set.InjOn f U := by
      intro a ha b hb e
      by_contra ab
      have ca := near a ha b hb ab
      have sb : S a = S b := by rw [eq a ha,eq b hb,e]
      rw [sb, inter_self, size b hb] at ca
      omega
    have map : Set.MapsTo f (↑U) (↑(W \ D)) := fun a ha => hf a ha
    have bd := card_le_card_of_injOn f map inj
    have dw : D ⊆ W := (fixed x hx).trans (top x hx)
    have d := card_le_card dw
    rw [card_sdiff_of_subset dw] at bd
    omega
private theorem grid_cost {A : Finset Point} {D F T : Finset (Finset Point)}
    {y : Point} (ht : IsCover A y T)
    (lines : ∀ l ∈ F, IsLine A l) (miss : ∀ l ∈ F, l ∉ T) :
    (((F.biUnion id) \ (D.biUnion id)).erase y).card ≤ F.card * (T \ D).card := by
  let P := F ×ˢ (T \ D)
  let R := P.biUnion fun p => p.1 ∩ p.2
  have sub : ((F.biUnion id) \ (D.biUnion id)).erase y ⊆ R := by
    intro p hp
    obtain ⟨ne,hp⟩ := mem_erase.mp hp
    obtain ⟨f,n⟩ := mem_sdiff.mp hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp f
    have a : p ∈ T.biUnion id := by
      rw [ht.2.2]
      exact mem_erase.mpr ⟨ne,(lines l hl).sub pl⟩
    obtain ⟨j,hj,pj⟩ := mem_biUnion.mp a
    have nj : j ∉ D := fun h => n (mem_biUnion.mpr ⟨j,h,pj⟩)
    exact mem_biUnion.mpr ⟨(l,j), mem_product.mpr ⟨hl,mem_sdiff.mpr ⟨hj,nj⟩⟩,
      mem_inter.mpr ⟨pl,pj⟩⟩
  have b : R.card ≤ P.card := by
    refine card_biUnion_le.trans ?_
    have c : ∀ p ∈ P, (p.1 ∩ p.2).card ≤ 1 := by
      intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      have t := (mem_sdiff.mp b).1
      exact (lines _ a).overlap (ht.2.1 _ t) (fun e => miss _ a (e.symm ▸ t))
    simpa using sum_le_sum (s := P) c
  have e : P.card = F.card * (T \ D).card := card_product _ _
  exact (card_le_card sub).trans (b.trans_eq e)
private theorem three_remain_three {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {x y z : Point} {S T W : Finset (Finset Point)}
    (hs : IsCover A x S) (ht : IsCover A y T) (hw : IsCover A z W)
    (hx : x ∈ A) (ne : x ≠ z) (e : (S ∩ T).card = 3) (fixed : S ∩ T ⊆ W) :
    S ∩ W = S ∩ T := by
  let D := S ∩ T
  let F := S ∩ W
  have ds : D ⊆ S := inter_subset_left
  have dt : D ⊆ T := inter_subset_right
  have df : D ⊆ F := subset_inter ds fixed
  have miss : ∀ l ∈ F \ D, l ∉ T := by
    intro l hl b
    obtain ⟨f,n⟩ := mem_sdiff.mp hl
    exact n (mem_inter.mpr ⟨(mem_inter.mp f).1,b⟩)
  have lines : ∀ l ∈ F \ D, IsLine A l := by
    intro l hl
    exact hs.2.1 l (mem_inter.mp (mem_sdiff.mp hl).1).1
  have cost := grid_cost (D := D) ht lines miss
  have ce : D.card = 3 := e
  rw [card_sdiff_of_subset df,card_sdiff_of_subset dt,ce,ht.1] at cost
  have add : (F.biUnion id).card ≤
      (D.biUnion id).card + ((((F \ D).biUnion id) \ D.biUnion id).erase y).card + 1 := by
    have sub : F.biUnion id ⊆ insert y
        (D.biUnion id ∪ ((((F \ D).biUnion id) \ D.biUnion id).erase y)) := by
      intro p hp
      by_cases eq : p = y
      · exact mem_insert.mpr (.inl eq)
      apply mem_insert_of_mem
      by_cases pd : p ∈ D.biUnion id
      · exact mem_union_left _ pd
      obtain ⟨l,hl,lp⟩ := mem_biUnion.mp hp
      have nd : l ∉ D := fun v => pd (mem_biUnion.mpr ⟨l,v,lp⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨eq,mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,nd⟩,lp⟩,pd⟩⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have d : (D.biUnion id).card ≤ 3*6 := by
    have g := common_node_budget c hs ht
    rw [e] at g
    exact g
  have a : 34 ≤ (F.biUnion id).card + (7 - F.card)^2 := common_factor_budget h hs hw
  have b : F.card ≤ 6 := common_factor_count hx ne hs hw
  change F = D
  refine (eq_of_subset_of_card_le df ?_).symm
  rw [ce]
  generalize F.card = k at *
  interval_cases k <;> norm_num at a cost <;> omega
private theorem five_outside {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {x y : Point} {S T : Finset (Finset Point)} (hs : IsCover A x S) (ht : IsCover A y T)
    (e : (S ∩ T).card = 3) :
    ∃ l ∈ S \ (S ∩ T), 5 ≤ (l \ (S ∩ T).biUnion id).card := by
  let D := S ∩ T
  let F := S \ D
  have n : F.card = 4 := by
    unfold F D
    rw [card_sdiff_of_subset inter_subset_left,hs.1,e]
  have d : (D.biUnion id).card ≤ 3*6 := by
    have g := common_node_budget c hs ht
    rw [e] at g
    exact g
  by_contra! bad
  let B := F.biUnion fun l => l \ D.biUnion id
  have b : B.card ≤ 16 := by
    refine card_biUnion_le.trans ?_
    have k : ∀ l ∈ F, (l \ D.biUnion id).card ≤ 4 :=
      fun l hl => Nat.le_of_lt_succ (bad l hl)
    have a := sum_le_sum (s := F) k
    rw [sum_const,n,smul_eq_mul] at a
    exact a
  have sub : A ⊆ insert x (D.biUnion id ∪ B) := by
    intro p hp
    by_cases eq : p = x
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases pd : p ∈ D.biUnion id
    · exact mem_union_left _ pd
    have ps : p ∈ S.biUnion id := by rw [hs.2.2];exact mem_erase.mpr ⟨eq,hp⟩
    obtain ⟨l,hl,lp⟩ := mem_biUnion.mp ps
    have nd : l ∉ D := fun z => pd (mem_biUnion.mpr ⟨l,z,lp⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,nd⟩,mem_sdiff.mpr ⟨lp,pd⟩⟩)
  have g : A.card ≤ (D.biUnion id).card + B.card + 1 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  rw [h.1] at g
  omega
private theorem user_on_row {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {x y z : Point} {S T W : Finset (Finset Point)} (hs : IsCover A x S)
    (ht : IsCover A y T) (hw : IsCover A z W) (hx : x ∈ A) (ne : x ≠ z)
    (e : (S ∩ T).card = 3) (fixed : S ∩ T ⊆ W)
    {l : Finset Point} (hl : l ∈ S \ (S ∩ T)) (big : 5 ≤ (l \ (S ∩ T).biUnion id).card) :
    z ∈ l := by
  obtain ⟨sl,nl⟩ := mem_sdiff.mp hl
  have nw : l ∉ W := by
    intro lw
    exact nl (by rw [← three_remain_three h c hs ht hw hx ne e fixed];exact mem_inter.mpr ⟨sl,lw⟩)
  have cost := grid_cost (D := S ∩ T) (F := {l}) hw
    (by intro u hu; simp only [mem_singleton] at hu; exact hu.symm ▸ hs.2.1 l sl)
    (by intro u hu; simp only [mem_singleton] at hu; exact hu.symm ▸ nw)
  by_contra nz
  have n : z ∉ l \ (S ∩ T).biUnion id := fun a => nz (mem_sdiff.mp a).1
  rw [card_sdiff_of_subset fixed,hw.1,e] at cost
  simp only [singleton_biUnion,id_eq,erase_eq_of_notMem n,card_singleton,one_mul] at cost
  omega
theorem three_shared_small {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {U : Finset Point} (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t)) {x y : Point} (hx : x ∈ U) (hy : y ∈ U)
    (_ne : x ≠ y) (e : (S x ∩ S y).card = 3)
    (fixed : ∀ t ∈ U, S x ∩ S y ⊆ S t) : U.card ≤ 3 := by
  obtain ⟨l,hl,b⟩ := five_outside h c (cov x hx) (cov y hy) e
  have e' : (S y ∩ S x).card = 3 := by rw [inter_comm];exact e
  obtain ⟨t,ht,g⟩ := five_outside h c (cov y hy) (cov x hx) e'
  have neqt : l ≠ t := by
    intro eq
    obtain ⟨sl,nl⟩ := mem_sdiff.mp hl
    exact nl (mem_inter.mpr ⟨sl,eq.symm ▸ (mem_sdiff.mp ht).1⟩)
  have cap := ((cov x hx).2.1 _ (mem_sdiff.mp hl).1).overlap
    ((cov y hy).2.1 _ (mem_sdiff.mp ht).1) neqt
  have inc : U ⊆ insert x (insert y (l ∩ t)) := by
    intro z hz
    by_cases xz : x = z
    · exact mem_insert.mpr (.inl xz.symm)
    by_cases yz : y = z
    · exact mem_insert_of_mem (mem_insert.mpr (.inl yz.symm))
    have a := user_on_row h c (cov x hx) (cov y hy) (cov z hz) (sub hx) xz e (fixed z hz) hl b
    have f : S y ∩ S x ⊆ S z := by rw [inter_comm];exact fixed z hz
    have d := user_on_row h c (cov y hy) (cov x hx) (cov z hz) (sub hy) yz e' f ht g
    exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨a,d⟩))
  exact (card_le_card inc).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right cap 1)) 1))
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem shared_four_impossible {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {x y : Point} {S T : Finset (Finset Point)}
    (hs : IsCover A x S) (ht : IsCover A y T) : (S ∩ T).card ≠ 4 := by
  intro e
  have a := common_factor_budget h hs ht
  have b := common_node_budget c hs ht
  rw [e] at a b
  omega
theorem shared_five_drop {A : Finset Point} (c : Capped A 6)
    {D W S : Finset (Finset Point)} (five : D.card = 5)
    (lines : ∀ l ∈ D, IsLine A l) (hw : 3 ≤ W.card) (wd : W ⊆ D)
    {t : Point} (ht : IsCover A t S) (ws : W ⊆ S) (hit : t ∈ D.biUnion id) :
    (D.biUnion id).card ≤ 29 := by
  obtain ⟨l,hl,tl⟩ := mem_biUnion.mp hit
  change t ∈ l at tl
  have nl : l ∉ S := by
    intro h
    have hm : t ∈ S.biUnion id := mem_biUnion.mpr ⟨l,h,tl⟩
    rw [ht.2.2] at hm
    exact notMem_erase t A hm
  let B := (D.erase l).biUnion id
  let R := (S \ W).biUnion fun j => j ∩ l
  have hb : B.card ≤ 24 := by
    have bound (j) (hj : j ∈ D.erase l) : j.card ≤ 6 :=
      (lines j (mem_erase.mp hj).2).le c
    refine card_biUnion_le.trans ?_
    have le := sum_le_sum bound
    simp only [sum_const,card_erase_of_mem hl,five,smul_eq_mul] at le
    exact le
  have hr : R.card ≤ 4 := by
    have bound (j) (hj : j ∈ S \ W) : (j ∩ l).card ≤ 1 := by
      have hj' := (mem_sdiff.mp hj).1
      exact (ht.2.1 j hj').overlap (lines l hl) (fun e => nl (e ▸ hj'))
    refine card_biUnion_le.trans ?_
    have le := sum_le_sum bound
    rw [sum_const,card_sdiff_of_subset ws,ht.1,smul_eq_mul,mul_one] at le
    omega
  have su : D.biUnion id ⊆ B ∪ insert t R := by
    intro p hp
    obtain ⟨j,hj,pj⟩ := mem_biUnion.mp hp
    by_cases e : j = l
    · subst j
      by_cases eq : p = t
      · exact mem_union.mpr (Or.inr (mem_insert.mpr (Or.inl eq)))
      have hm : p ∈ S.biUnion id := by
        rw [ht.2.2]
        exact mem_erase.mpr ⟨eq,(lines l hl).sub pj⟩
      obtain ⟨k,hk,pk⟩ := mem_biUnion.mp hm
      by_cases wk : k ∈ W
      · have ne : k ≠ l := fun e => nl (e ▸ hk)
        exact mem_union.mpr (Or.inl (mem_biUnion.mpr
          ⟨k,mem_erase.mpr ⟨ne,wd wk⟩,pk⟩))
      exact mem_union.mpr (Or.inr (mem_insert_of_mem (mem_biUnion.mpr
        ⟨k,mem_sdiff.mpr ⟨hk,wk⟩,mem_inter.mpr ⟨pk,pj⟩⟩)))
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨e,hj⟩,pj⟩))
  have m := (card_le_card su).trans (card_union_le B (insert t R))
  have e := card_insert_le t R
  omega
theorem shared_five_users {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t))
    {W : Finset (Finset Point)} (hw : 3 ≤ W.card)
    (common : ∀ t ∈ U, W ⊆ S t)
    {x y : Point} (hx : x ∈ U) (hy : y ∈ U)
    (five : (S x ∩ S y).card = 5) : U.card ≤ 6 := by
  let D := S x ∩ S y
  have wd : W ⊆ D := subset_inter (common x hx) (common y hy)
  have lines (l) (hl : l ∈ D) : IsLine A l := (cov x hx).2.1 _ (mem_inter.mp hl).1
  have big : 30 ≤ (D.biUnion id).card := by
    have m := common_factor_budget h (cov x hx) (cov y hy)
    rw [five] at m
    unfold D
    omega
  have da : D.biUnion id ⊆ A := by
    intro p hp
    obtain ⟨l,hl,hp⟩ := mem_biUnion.mp hp
    exact (lines l hl).sub hp
  have small : U ⊆ A \ D.biUnion id := by
    intro t ht
    apply mem_sdiff.mpr
    refine ⟨sub ht,?_⟩
    intro hit
    have drop := shared_five_drop c five lines hw wd (cov t ht) (common t ht) hit
    exact (show ¬ 30 ≤ 29 by decide) (big.trans drop)
  apply le_trans (card_le_card small)
  rw [card_sdiff_of_subset da,h.1]
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem fixed_three_structure {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t))
    {W : Finset (Finset Point)} (hw : 3 ≤ W.card) (common : ∀ t ∈ U, W ⊆ S t) :
    U.card ≤ 3 ∨ U.card + W.card ≤ 8 ∨
      (∃ x ∈ U, ∃ y ∈ U, (S x ∩ S y).card = 5) ∧ U.card ≤ 6 := by
  by_cases small : U.card ≤ 3
  · exact Or.inl small
  by_cases five : ∃ x ∈ U, ∃ y ∈ U, (S x ∩ S y).card = 5
  · refine Or.inr (Or.inr ⟨five,?_⟩)
    obtain ⟨x,hx,y,hy,e⟩ := five
    exact shared_five_users h c sub S cov hw common hx hy e
  have near : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (S x ∩ S y).card = 6 := by
    intro x hx y hy ne
    have b := common_factor_count (sub hx) ne (cov x hx) (cov y hy)
    have w : W ⊆ S x ∩ S y := subset_inter (common x hx) (common y hy)
    have d := card_le_card w
    have a3 : (S x ∩ S y).card ≠ 3 := by
      intro e
      have eq := eq_of_subset_of_card_le w (by omega)
      exact small (three_shared_small h c sub S cov hx hy ne e
        (fun t ht => by rw [← eq]; exact common t ht))
    have a4 := shared_four_impossible h c (cov x hx) (cov y hy)
    have a5 : (S x ∩ S y).card ≠ 5 := fun e => five ⟨x,hx,y,hy,e⟩
    omega
  exact Or.inr (Or.inl ((six_shared_diameter h sub S cov near common).resolve_left small))
theorem fixed_three_users {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t))
    {W : Finset (Finset Point)} (hw : 3 ≤ W.card) (common : ∀ t ∈ U, W ⊆ S t) :
    U.card ≤ 6 := by
  rcases fixed_three_structure h c sub S cov hw common with a | a | ⟨_,a⟩ <;> omega
theorem short_fixed_line {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t))
    {W : Finset (Finset Point)} (hw : 3 ≤ W.card) (common : ∀ t ∈ U, W ⊆ S t)
    {l : Finset Point} (lm : l ∈ W) (small : l.card < 6) :
    U.card ≤ 3 ∨ U.card + W.card ≤ 8 := by
  rcases fixed_three_structure h c sub S cov hw common with a | b | ⟨⟨x,hx,y,hy,e⟩,_⟩
  · exact Or.inl a
  · exact Or.inr b
  have low := common_factor_budget h (cov x hx) (cov y hy)
  have m := sum_lt_sum (s := S x ∩ S y) (f := fun t => t.card) (g := fun _ => 6)
    (fun i hi => ((cov x hx).2.1 _ (mem_inter.mp hi).1).le c)
    ⟨l,mem_inter.mpr ⟨common x hx lm,common y hy lm⟩,small⟩
  have b := (card_biUnion_le (s := S x ∩ S y) (t := id)).trans_lt m
  rw [sum_const,e,smul_eq_mul] at b
  rw [e] at low
  norm_num at low
  omega
theorem short_fixed_six {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t))
    {W : Finset (Finset Point)} (hw : 6 ≤ W.card) (common : ∀ t ∈ U, W ⊆ S t)
    {l : Finset Point} (lm : l ∈ W) (small : l.card ≤ 3) (two : 2 ≤ U.card) :
    l.card = 3 ∧ ∃ D : Finset (Finset Point), D.card = 5 ∧
      (∀ t ∈ D, IsLine A t ∧ t.card = 6) ∧ (D.biUnion id).card = 30 ∧
      Disjoint l (D.biUnion id) ∧ ∀ t ∈ U, D ⊆ S t := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  have wh := subset_inter (common x hx) (common y hy)
  have n := common_factor_count (sub hx) ne (cov x hx) (cov y hy)
  have we := eq_of_subset_of_card_le wh (by omega)
  have size : W.card = 6 := by have b := card_le_card wh; omega
  have low := common_factor_budget h (cov x hx) (cov y hy)
  let D := W.erase l
  have de : D.card = 5 := by unfold D; rw [card_erase_of_mem lm,size]
  have ds : D ⊆ W := erase_subset _ _
  have lines : ∀ t ∈ D, IsLine A t := fun t ht => (cov x hx).2.1 _ (common x hx (ds ht))
  have split : W.biUnion id = l ∪ D.biUnion id := by
    conv_lhs => rw [← insert_erase lm]
    rw [biUnion_insert]
    rfl
  rw [← we,size,split] at low
  norm_num at low
  have u := card_union_add_card_inter l (D.biUnion id)
  have b := (card_biUnion_le (s := D) (t := id)).trans
    (sum_le_sum (g := fun _ => 6) (fun t ht => (lines t ht).le c))
  rw [sum_const,de,smul_eq_mul] at b
  have d : (D.biUnion id).card = 30 := by omega
  have dis : Disjoint l (D.biUnion id) := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  refine ⟨by omega,D,de,?_,d,dis,fun t ht => ds.trans (common t ht)⟩
  intro t ht
  refine ⟨lines t ht,?_⟩
  by_contra ne'
  have g := (lines t ht).le c
  have m := sum_lt_sum (s := D) (f := fun l => l.card) (g := fun _ => 6)
    (fun i hi => (lines i hi).le c) ⟨t,ht,by omega⟩
  have k := (card_biUnion_le (s := D) (t := id)).trans_lt m
  rw [d,sum_const,de,smul_eq_mul] at k
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem user_away_gen {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {y : Point}
    (hy : y ∈ users A S l) : y ∉ l := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  intro h
  have a : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A : Finset Point) :
    ∃ u : Finset Point → Equation, ∀ t, IsLine A t → t = lineSet A (u t) := by
  have e : ∀ t, IsLine A t → ∃ v, t = lineSet A v := by
    intro t h
    obtain ⟨v,_,hv⟩ := h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card := by
  intro U R
  let ev := (samples U 6).comp (I R 6).subtype
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩ := hl
    have d : f.val.val.totalDegree ≤ 6 := (mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero : form v * f.val.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl : x ∈ l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu : x ∈ U
      · have z' : valAt x f.val.val = 0 := congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr : x ∈ R := mem_sdiff.mpr ⟨hx,fun a => (mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr, mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur : Function.Surjective ev := by
    obtain ⟨u,line⟩ := equations_for_gen A
    have sep : ∀ y : ↥U, ∃ q : ↥(I R 6), ∀ x : ↥U, ev q x = if x = y then 1 else 0 := by
      intro y
      obtain ⟨d,nz,z⟩ := residual_separator cov line y.property
      let g : DSpace 6 := ⟨residualProduct S l u y.val, (mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem : g ∈ I R 6 := by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
        exact z x xa (fun a => xn (mem_union_left _ a))
          (fun e => xn (mem_union_right _ (e.symm ▸ y.property)))
      let t : ↥(I R 6) := ⟨g, mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t, ?_⟩
      intro x
      rw [map_smul, Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val = _
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e : valAt x.val g.val = 0 := z _ (mem_filter.mp x.property).1
          (user_away_gen cov x.property) (fun a => ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y : ↥U, g y • q y, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq,smul_eq_mul]
    simp
  have e := (LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e
theorem user_ranks_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card := by
  intro U R
  refine ⟨user_rank_six_gen h cov hl, ?_⟩
  have sur : Function.Surjective (samples R 7) := by
    intro f
    let g : ↥A → ℝ := fun p => if hp : p.val ∈ R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩ := interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax := (mem_sdiff.mp x.property).1
    have z := congrFun hq (⟨x.val,ax⟩ : ↥A)
    change valAt x.val q.val = _
    simpa [g,x.property,samples] using z
  have dim := (samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub : l ∪ U ⊆ A := union_subset hl.sub (filter_subset _ _)
  have dis : Disjoint l U := disjoint_left.mpr (fun _ hl hu => user_away_gen cov hu hl)
  have a := card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c : R.card = (7+2)*(7+1)/2 - (l.card+U.card) := by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical
theorem common_dvd_subfamily {α β : Type*} [DecidableEq β] (S : α → Finset β) (f : β → ℝ[X])
    {U : Finset α} (co : ∀ a ∈ U.biUnion S, ∀ b ∈ U.biUnion S, a ≠ b →
      IsCoprime (f a) (f b))
    {g : ℝ[X]} (dv : ∀ x ∈ U, g ∣ ∏ u ∈ S x, f u)
    (V : Finset α) (sub : V ⊆ U) (hne : V.Nonempty) :
    ∃ W : Finset β, (∀ x ∈ V, W ⊆ S x) ∧ g ∣ ∏ u ∈ W, f u := by
  induction V using Finset.induction_on with
  | empty => simp at hne
  | @insert x V _ ih =>
    have xu : x ∈ U := sub (mem_insert_self x V)
    have vu : V ⊆ U := (subset_insert x V).trans sub
    by_cases hv : V.Nonempty
    · obtain ⟨W,ws,wd⟩ := ih vu hv
      refine ⟨W ∩ S x, ?_, common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩ := hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim
theorem all_users_common {U : Finset Point} (hu : U.Nonempty)
    (S : Point → Finset (Finset Point)) {l : Finset Point} (hl : ∀ x ∈ U, l ∈ S x)
    (f : Finset Point → ℝ[X])
    (deg : ∀ u ∈ U.biUnion S, (f u).natDegree = 1)
    (sep : ∀ u ∈ U.biUnion S, ∀ v ∈ U.biUnion S, u ≠ v →
      ∀ r : ℝ, (f u).eval r = 0 → (f v).eval r ≠ 0)
    {g : ℝ[X]} (dv : ∀ x ∈ U, g ∣ ∏ u ∈ (S x).erase l, f u) :
    ∃ W : Finset (Finset Point), l ∈ W ∧ g.natDegree + 1 ≤ W.card ∧
      ∀ x ∈ U, W ⊆ S x := by
  let T (x : Point) := (S x).erase l
  have sub : U.biUnion T ⊆ U.biUnion S := by
    intro t ht
    obtain ⟨x,hx,tx⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co : ∀ a ∈ U.biUnion T, ∀ b ∈ U.biUnion T, a ≠ b → IsCoprime (f a) (f b) :=
    fun a ha b hb ne => linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩ := common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩ := hu
  have nl : l ∉ W := fun hw => notMem_erase _ _ (ws x hx hw)
  have d : ∀ u ∈ W, (f u).natDegree = 1 :=
    fun u h => deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz : (∏ u ∈ W, f u) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0 < (f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d, sum_const, smul_eq_mul, mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
theorem all_users_three_common {U : Finset Point} (hu : U.Nonempty)
    (S : Point → Finset (Finset Point)) {l : Finset Point} (hl : ∀ x ∈ U, l ∈ S x)
    (f : Finset Point → ℝ[X])
    (deg : ∀ u ∈ U.biUnion S, (f u).natDegree = 1)
    (sep : ∀ u ∈ U.biUnion S, ∀ v ∈ U.biUnion S, u ≠ v →
      ∀ r : ℝ, (f u).eval r = 0 → (f v).eval r ≠ 0)
    {g : ℝ[X]} (dg : 2 ≤ g.natDegree)
    (dv : ∀ x ∈ U, g ∣ ∏ u ∈ (S x).erase l, f u) :
    ∃ W : Finset (Finset Point), 3 ≤ W.card ∧ l ∈ W ∧ ∀ x ∈ U, W ⊆ S x := by
  obtain ⟨W,hlw,d,h⟩ := all_users_common hu S hl f deg sep dv
  exact ⟨W,by omega,hlw,h⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
def Excess (m u : ℕ) : Prop :=
  (m ≤ 6 ∧ 8 ≤ u) ∨ (m ≤ 5 ∧ 5 ≤ u) ∨ (m ≤ 4 ∧ 3 ≤ u) ∨ (m ≤ 3 ∧ 2 ≤ u)
theorem strong_sextic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (many : Excess (finrank K (V 7)) (∑ i ∈ Finset.range 7, finrank K (V i)))
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    ∃ g : K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  unfold Excess at many
  have h0 : 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1 : 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2 : 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3 : 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4 : 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5 : 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6 : 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos : 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper : finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi : finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s : finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq : Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem strong_users {A : Finset Point} (h : IsGC 7 A)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l)
    (excess : BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W : Finset (Finset Point), 9 ≤ W.card + l.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
  have non : U.Nonempty := card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩ := non
  have base (y) (hy : y ∈ U) : y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy : y ∈ U) : l ∈ S y := (mem_filter.mp hy).2
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht : IsLine A t) := (hu t ht).2
  have all (t) (ht : t ∈ U.biUnion S) : IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 :=
    user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many : BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i ∈ range 7, finrank ℝ (V m b R i)) := by
    rw [top,show (∑ i ∈ range 7, finrank ℝ (V m b R i)) = finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩ := BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g) (fun y hy => dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem sharp_three {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l)
    (small : l.card ≤ 3) (two : 2 ≤ (users A S l).card) :
    l.card = 3 ∧ ∃ D : Finset (Finset Point), D.card = 5 ∧
      (∀ t ∈ D, IsLine A t ∧ t.card = 6) ∧ (D.biUnion id).card = 30 ∧
      Disjoint l (D.biUnion id) ∧ ∀ t ∈ users A S l, D ⊆ S t := by
  obtain ⟨W,hw,lm,common⟩ := strong_users h S cov hl (Or.inr (Or.inr (Or.inr ⟨small,two⟩)))
  have sub : users A S l ⊆ A := filter_subset _ _
  exact short_fixed_six h c sub S (fun x hx => cov x (sub hx)) (by omega : 6 ≤ W.card)
    common lm small two
theorem sharp_users {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    (l.card ≤ 6 → (users A S l).card ≤ 7) ∧
    (l.card ≤ 5 → (users A S l).card ≤ 4) ∧
    (l.card ≤ 4 → (users A S l).card ≤ 3) ∧
    (l.card ≤ 2 → (users A S l).card ≤ 1) := by
  by_cases ex : BinaryGrowth.Excess l.card (users A S l).card
  · obtain ⟨W,hw,lm,common⟩ := strong_users h S cov hl ex
    have sub : users A S l ⊆ A := filter_subset _ _
    have cv := fun x hx => cov x (sub hx)
    have cap := hl.le c
    have b : 3 ≤ W.card := by omega
    have u := fixed_three_users h c sub S cv b common
    have f := short_fixed_line h c sub S cv b common lm
    have k : l.card ≤ 2 → (users A S l).card ≤ 1 := by
      intro sl
      by_contra! big
      have d := (sharp_three h c S cov hl (by omega) (by omega)).1
      omega
    omega
  · unfold BinaryGrowth.Excess at ex
    omega
private theorem rich_four {A : Finset Point} (c : Capped A 6)
    {E : Finset (Finset Point)} (size : E.card = 5) (lines : ∀ t ∈ E, IsLine A t)
    (rich : 29 ≤ (E.biUnion id).card) :
    ∃ B ⊆ E, B.card = 4 ∧ (∀ t ∈ B, IsLine A t ∧ t.card = 6) ∧
      (B.biUnion id).card = 24 := by
  have ex : ∃ t ∈ E, 24 ≤ ((E.erase t).biUnion id).card := by
    by_contra! no
    have step (t) (ht : t ∈ E) :
        t.card = 6 ∧ Disjoint t ((E.erase t).biUnion id) ∧ (E.biUnion id).card ≤ 29 := by
      have b := no t ht
      have g := (lines t ht).le c
      have eq : E.biUnion id = t ∪ (E.erase t).biUnion id := by
        conv_lhs => rw [← insert_erase ht]
        rw [biUnion_insert]
        rfl
      have u := card_union_add_card_inter t ((E.erase t).biUnion id)
      rw [← eq] at u
      exact ⟨by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),by omega⟩
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < E.card by omega)
    have ub := (step t ht).2.2
    have d : Set.PairwiseDisjoint (↑E) (id : Finset Point → Finset Point) := by
      intro x hx y hy ne
      exact Disjoint.mono_right (fun p hp => mem_biUnion.mpr
        ⟨y,mem_erase.mpr ⟨Ne.symm ne,hy⟩,hp⟩) (step x hx).2.1
    rw [card_biUnion d] at ub
    change (∑ j ∈ E, j.card) ≤ 29 at ub
    rw [sum_congr rfl (g := fun _ => 6) (fun i hi => (step i hi).1),
      sum_const,size,smul_eq_mul] at ub
    omega
  obtain ⟨t,ht,m⟩ := ex
  let B := E.erase t
  have sub : B ⊆ E := erase_subset _ _
  have e : B.card = 4 := by unfold B; rw [card_erase_of_mem ht,size]
  have bound : ∀ i ∈ B, i.card ≤ 6 := fun i hi => (lines i (sub hi)).le c
  have le := (card_biUnion_le (s := B) (t := id)).trans
    (sum_le_sum (g := fun _ => 6) bound)
  rw [sum_const,e,smul_eq_mul] at le
  change 24 ≤ (B.biUnion id).card at m
  refine ⟨B,sub,e,?_,by omega⟩
  intro i hi
  refine ⟨lines i (sub hi),?_⟩
  by_contra n
  have g := bound i hi
  have s := sum_lt_sum (s := B) (f := fun j => j.card) (g := fun _ => 6)
    bound ⟨i,hi,by omega⟩
  have k := (card_biUnion_le (s := B) (t := id)).trans_lt s
  rw [sum_const,e,smul_eq_mul] at k
  omega
private theorem short_six_fixed {A : Finset Point} (c : Capped A 6)
    {D W : Finset (Finset Point)} (size : D.card = 6) (lines : ∀ t ∈ D, IsLine A t)
    (rich : 33 ≤ (D.biUnion id).card) (wd : W ⊆ D) (hw : 5 ≤ W.card)
    {l : Finset Point} (lm : l ∈ W) (sl : l.card < 6)
    {x : Point} {T : Finset (Finset Point)} (cov : IsCover A x T) (wt : W ⊆ T) :
    D ⊆ T := by
  intro t ht
  by_contra no
  have we : W = D.erase t := eq_of_subset_of_card_le
    (fun j hj => mem_erase.mpr ⟨fun e => no (e ▸ wt hj),wd hj⟩)
    (by rw [card_erase_of_mem ht,size]; omega)
  have e : W.card = 5 := by rw [we,card_erase_of_mem ht,size]
  have b := sum_lt_sum (s := W) (f := fun j => j.card) (g := fun _ => 6)
    (fun i hi => (lines i (wd hi)).le c) ⟨l,lm,sl⟩
  have ub := (card_biUnion_le (s := W) (t := id)).trans_lt b
  rw [sum_const,e,smul_eq_mul] at ub
  let R := (T \ W).biUnion fun j => j ∩ t
  have hr : R.card ≤ 2 := by
    have bound (j) (hj : j ∈ T \ W) : (j ∩ t).card ≤ 1 := by
      have hj' := (mem_sdiff.mp hj).1
      exact (cov.2.1 j hj').overlap (lines t ht) (fun a => no (a ▸ hj'))
    refine card_biUnion_le.trans ?_
    have le := sum_le_sum bound
    rw [sum_const,card_sdiff_of_subset wt,cov.1,e,smul_eq_mul,mul_one] at le
    exact le
  have su : D.biUnion id ⊆ W.biUnion id ∪ insert x R := by
    intro p hp
    by_cases pw : p ∈ W.biUnion id
    · exact mem_union_left _ pw
    apply mem_union_right
    by_cases eq : p = x
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    obtain ⟨j,hj,pj⟩ := mem_biUnion.mp hp
    have jt : j = t := by
      by_contra n
      exact pw (mem_biUnion.mpr ⟨j,we.symm ▸ mem_erase.mpr ⟨n,hj⟩,pj⟩)
    subst j
    have hv : p ∈ T.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨eq,(lines t ht).sub pj⟩
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨k,mem_sdiff.mpr ⟨hk,fun h => pw (mem_biUnion.mpr ⟨k,h,pk⟩)⟩,
      mem_inter.mpr ⟨pk,pj⟩⟩
  have m := (card_le_card su).trans (card_union_le _ _)
  have a := card_insert_le x R
  omega
theorem sharp_four {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l)
    (small : l.card ≤ 4) (three : 3 ≤ (users A S l).card) :
    (users A S l).card = 3 ∧ ∃ D : Finset (Finset Point), D.card = 6 ∧
      l ∈ D ∧ (∀ t ∈ D, IsLine A t) ∧ (D.biUnion id).card = 33 ∧
      (∀ t ∈ users A S l, D ⊆ S t) ∧ users A S l = A \ D.biUnion id ∧
      ∃ B ⊆ D.erase l, B.card = 4 ∧ (∀ t ∈ B, IsLine A t ∧ t.card = 6) ∧
        (B.biUnion id).card = 24 := by
  obtain ⟨W,hw,lm,common⟩ := strong_users h S cov hl (Or.inr (Or.inr (Or.inl ⟨small,three⟩)))
  let U := users A S l
  have sub : U ⊆ A := filter_subset _ _
  have cv := fun x hx => cov x (sub hx)
  have u : U.card = 3 := le_antisymm ((sharp_users h c S cov hl).2.2.1 small) three
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  let D := S x ∩ S y
  have wd : W ⊆ D := subset_inter (common x hx) (common y hy)
  have lines : ∀ t ∈ D, IsLine A t := fun t ht => (cv x hx).2.1 _ (mem_inter.mp ht).1
  have size : D.card = 6 := by
    have le : D.card ≤ 6 := common_factor_count (sub hx) ne (cv x hx) (cv y hy)
    have a := card_le_card wd
    by_contra n
    have e : D.card = 5 := by omega
    have m := sum_lt_sum (s := D) (f := fun t => t.card) (g := fun _ => 6)
      (fun i hi => (lines i hi).le c) ⟨l,wd lm,by omega⟩
    have b := (card_biUnion_le (s := D) (t := id)).trans_lt m
    rw [sum_const,e,smul_eq_mul] at b
    have low : 34 ≤ (D.biUnion id).card + (7 - D.card)^2 :=
      common_factor_budget h (cv x hx) (cv y hy)
    rw [e] at low
    norm_num at low
    omega
  have low : 34 ≤ (D.biUnion id).card + (7 - D.card)^2 :=
    common_factor_budget h (cv x hx) (cv y hy)
  rw [size] at low
  norm_num at low
  have rich : 33 ≤ (D.biUnion id).card := by omega
  have fixed : ∀ t ∈ U, D ⊆ S t := fun t ht =>
    short_six_fixed c size lines rich wd (by omega) lm (by omega) (cv t ht) (common t ht)
  have off : D.biUnion id ⊆ A \ U := by
    intro p hp
    obtain ⟨j,hj,pj⟩ := mem_biUnion.mp hp
    refine mem_sdiff.mpr ⟨(lines j hj).sub pj,?_⟩
    intro pu
    have m : p ∈ (S p).biUnion id := mem_biUnion.mpr ⟨j,fixed p pu hj,pj⟩
    rw [(cv p pu).2.2] at m
    exact notMem_erase _ _ m
  have a := card_le_card off
  rw [card_sdiff_of_subset sub,h.1,u] at a
  have eq : D.biUnion id = A \ U := eq_of_subset_of_card_le off
    (by rw [card_sdiff_of_subset sub,h.1,u]; exact rich)
  refine ⟨u,D,size,wd lm,lines,by omega,fixed,?_,?_⟩
  · rw [eq,Finset.sdiff_sdiff_eq_self sub]
  have split : D.biUnion id = l ∪ (D.erase l).biUnion id := by
    conv_lhs => rw [← insert_erase (wd lm)]
    rw [biUnion_insert]
    rfl
  have b := card_union_le l ((D.erase l).biUnion id)
  rw [← split] at b
  exact rich_four c (by rw [card_erase_of_mem (wd lm),size])
    (fun t ht => lines t (mem_erase.mp ht).2) (by omega)
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
theorem joint_quintic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (cap : finrank K (V 6) + finrank K (V 7) ≤ 12)
    (many : 5 ≤ ∑ i ∈ Finset.range 6, finrank K (V i))
    (fivepoly : ∃ p ∈ V 5, p.natDegree = 5) :
    ∃ g : K[X], 2 ≤ g.natDegree ∧ ∀ p ∈ V 5, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp5⟩ := fivepoly
  have h0 : 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1 : 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2 : 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3 : 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4 : 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5 : 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6 : 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos : 0 < finrank K (V 5) := by omega
  have last := h5 pos
  have top := h6 (by omega)
  have upper : finrank K (V 5) ≤ 4 := by omega
  by_cases hi : finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
    obtain ⟨g,_,hg⟩ := equality (V 5) pos (bd 5) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five : 0 < finrank K (V 4) ∧ finrank K (V 5) ≤ finrank K (V 4) + 1 := by
    omega
  have s : finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4 (by omega)
  have small : finrank K (Up (V 4)) ≤ finrank K (V 5) := Submodule.finrank_mono (up 4)
  have eq : Up (V 4) = V 5 :=
    Submodule.eq_of_le_of_finrank_eq (up 4) (by
      have := growth (V 4) (by omega) (bd 4)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 4) (by omega) (bd 4) (by omega)
  have aux (q : K[X]) (hq : q ∈ V 5) : g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 4) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem two_user_away {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {y : Point}
    (hy : y ∈ users A S l) : y ∉ l := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  intro h
  have a : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem two_equations (A : Finset Point) :
    ∃ u : Finset Point → Equation, ∀ t, IsLine A t → t = lineSet A (u t) := by
  have e : ∀ t, IsLine A t → ∃ v, t = lineSet A v := by
    intro t h
    obtain ⟨v,_,hv⟩ := h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem two_away {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l m : Finset Point} {y : Point}
    (hy : y ∈ users A S l ∩ users A S m) : y ∉ l ∪ m :=
  fun h => (mem_union.mp h).elim (two_user_away cov (mem_inter.mp hy).1)
    (two_user_away cov (mem_inter.mp hy).2)
def twoResidual (S : Point → Finset (Finset Point)) (l m : Finset Point)
    (u : Finset Point → Equation) (y : Point) : Curve :=
  ∏ t ∈ ((S y).erase l).erase m, form (u t)
theorem two_separator {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l m : Finset Point} (hne : l ≠ m)
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    {y : Point} (hy : y ∈ users A S l ∩ users A S m) :
    (twoResidual S l m u y).totalDegree ≤ 5 ∧ valAt y (twoResidual S l m u y) ≠ 0 ∧
      ∀ x ∈ A, x ∉ l ∪ m → x ≠ y → valAt x (twoResidual S l m u y) = 0 := by
  obtain ⟨ha,hl⟩ := mem_filter.mp (mem_inter.mp hy).1
  have hm : m ∈ (S y).erase l := mem_erase.mpr ⟨hne.symm,(mem_filter.mp (mem_inter.mp hy).2).2⟩
  have hh := cov y ha
  unfold twoResidual
  refine ⟨?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := ((S y).erase l).erase m) (fun t _ => form_degree (u t))
    simpa [card_erase_of_mem hm,card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k := (mem_erase.mp (mem_erase.mp ht).2).2
    have a : y ∈ t := by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a : x ∈ (S y).biUnion id := by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp a
    change x ∈ t at hxt
    have neq : t ≠ l := fun e => hn (mem_union_left _ (e ▸ hxt))
    have neq' : t ≠ m := fun e => hn (mem_union_right _ (e ▸ hxt))
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq',mem_erase.mpr ⟨neq,ht⟩⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2
theorem two_user_product {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l k : Finset Point} (m b : ℝ)
    {u : Finset Point → Equation} (line : ∀ t, IsLine A t → t = lineSet A (u t))
    (hne : l ≠ k) {y : Point} (hy : y ∈ users A S l ∩ users A S k) :
    (∏ t ∈ ((S y).erase l).erase k, restrictLine m b (form (u t))) ∈
      V m b (A \ ((l ∪ k) ∪ (users A S l ∩ users A S k))) 5 := by
  obtain ⟨hf,_,z⟩ := two_separator cov hne line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    exact z x xa (fun a => xn (mem_union_left _ a))
      (fun e => xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
private theorem two_rank_five {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l m : Finset Point} (hl : IsLine A l) (hm : IsLine A m) (hne : l ≠ m) :
    let U := users A S l ∩ users A S m
    let R := A \ ((l ∪ m) ∪ U)
    finrank ℝ (I R 5) = U.card := by
  intro U R
  let ev := (samples U 5).comp (I R 5).subtype
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩ := hl
    obtain ⟨w,gw,em⟩ := hm
    have d : f.val.val.totalDegree ≤ 5 := (mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero : form v * form w * f.val.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) (form_degree w))) d)
      intro x hx
      rw [map_mul,map_mul]
      by_cases xl : x ∈ l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul,zero_mul]
      by_cases xm : x ∈ m
      · rw [em] at xm
        rw [(form_through _ _).mpr (mem_filter.mp xm).2,mul_zero,zero_mul]
      by_cases xu : x ∈ U
      · have z' : valAt x f.val.val = 0 := congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr : x ∈ R := mem_sdiff.mpr ⟨hx,fun a => (mem_union.mp a).elim (fun e => (mem_union.mp e).elim xl xm) xu⟩
      rw [mem_I.mp f.property x xr, mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (mul_ne_zero (form_ne_zero gv) (form_ne_zero gw))))
  have sur : Function.Surjective ev := by
    obtain ⟨u,line⟩ := two_equations A
    have sep : ∀ y : ↥U, ∃ q : ↥(I R 5), ∀ x : ↥U, ev q x = if x = y then 1 else 0 := by
      intro y
      obtain ⟨d,nz,z⟩ := two_separator cov hne line y.property
      let g : DSpace 5 := ⟨twoResidual S l m u y.val, (mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem : g ∈ I R 5 := by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
        exact z x xa (fun a => xn (mem_union_left _ a))
          (fun e => xn (mem_union_right _ (e.symm ▸ y.property)))
      let t : ↥(I R 5) := ⟨g, mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t, ?_⟩
      intro x
      rw [map_smul, Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val = _
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e : valAt x.val g.val = 0 := z _ (mem_filter.mp (mem_inter.mp x.property).1).1
          (two_away cov x.property) (fun a => ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y : ↥U, g y • q y, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq,smul_eq_mul]
    simp
  have e := (LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e
theorem two_user_ranks {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l m : Finset Point} (hl : IsLine A l) (hm : IsLine A m) (hne : l ≠ m) :
    let U := users A S l ∩ users A S m
    let R := A \ ((l ∪ m) ∪ U)
    finrank ℝ (I R 5) = U.card ∧ finrank ℝ (I R 7) = (l ∪ m).card + U.card := by
  intro U R
  refine ⟨two_rank_five h cov hl hm hne, ?_⟩
  have sur : Function.Surjective (samples R 7) := by
    intro f
    let g : ↥A → ℝ := fun p => if hp : p.val ∈ R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩ := interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax := (mem_sdiff.mp x.property).1
    have z := congrFun hq (⟨x.val,ax⟩ : ↥A)
    change valAt x.val q.val = _
    simpa [g,x.property,samples] using z
  have dim := (samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub : (l ∪ m) ∪ U ⊆ A := union_subset (union_subset hl.sub hm.sub) (inter_subset_left.trans (filter_subset _ _))
  have dis : Disjoint (l ∪ m) U := disjoint_left.mpr (fun _ hl hu => two_away cov hu hl)
  have a := card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c : R.card = (7+2)*(7+1)/2 - ((l ∪ m).card+U.card) := by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem joint_users {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l k : Finset Point} (hl : IsLine A l) (hk : IsLine A k) (hne : l ≠ k)
    (big : 5 ≤ (users A S l ∩ users A S k).card) :
    ∃ W : Finset (Finset Point), 4 ≤ W.card ∧ l ∈ W ∧ k ∈ W ∧
      ∀ x ∈ users A S l ∩ users A S k, W ⊆ S x := by
  let U := users A S l ∩ users A S k
  have size : 5 ≤ U.card := big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have base (y) (hy : y ∈ U) : y ∈ A := (mem_filter.mp (mem_inter.mp hy).1).1
  have xl (y) (hy : y ∈ U) : l ∈ S y := (mem_filter.mp (mem_inter.mp hy).1).2
  let T := fun y => (S y).erase l
  have xk (y) (hy : y ∈ U) : k ∈ T y :=
    mem_erase.mpr ⟨hne.symm,(mem_filter.mp (mem_inter.mp hy).2).2⟩
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht : IsLine A t) := (hu t ht).2
  have all (t) (ht : t ∈ U.biUnion T) : IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t (mem_erase.mp ht).2
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion T) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ ((l ∪ k) ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy : y ∈ U) : (∏ t ∈ (T y).erase k, f t) ∈ V m b R 5 :=
    two_user_product cov m b line hne hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 5) = U.card ∧ finrank ℝ (I R 7) = (l ∪ k).card + U.card :=
    two_user_ranks h cov hl hk hne
  have cap : finrank ℝ (V m b R 6) + finrank ℝ (V m b R 7) ≤ 12 := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    have t : finrank ℝ (V m b R 6) + finrank ℝ (I R 5) = finrank ℝ (I R 6) := step 5
    have a := card_union_le l k
    have d := hl.le c
    have e := hk.le c
    omega
  have many : 5 ≤ ∑ i ∈ range 6, finrank ℝ (V m b R i) := by
    rw [show (∑ i ∈ range 6, finrank ℝ (V m b R i)) = finrank ℝ (I R 5) from
      slice_sum m b R 5 av,ranks.1]
    exact size
  have df (t) (ht : t ∈ (T x).erase k) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have five : (∏ t ∈ (T x).erase k, f t).natDegree = 5 := by
    have nz (t) (ht : t ∈ (T x).erase k) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xk x hx)]
    unfold T
    rw [card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  obtain ⟨g,dg,dvd⟩ := BinaryGrowth.joint_quintic (V m b R) bd up cap many ⟨_,px x hx,five⟩
  obtain ⟨W,lo,wk,co⟩ := all_users_three_common (U := U) ⟨x,hx⟩ T xk f deg sep dg
    (fun y hy => dvd _ (px y hy))
  have nl : l ∉ W := fun hlw => notMem_erase _ _ (co x hx hlw)
  refine ⟨insert l W,by rw [card_insert_of_notMem nl]; omega,mem_insert_self ..,
    mem_insert_of_mem wk,?_⟩
  intro y hy
  exact insert_subset (xl y hy) (Subset.trans (co y hy) (erase_subset ..))
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
private theorem corners_almost_subset {α : Type} [DecidableEq α] {X Y : Finset α}
    (s : X.card = 7) (h : 6 ≤ (X ∩ Y).card)
    {e : α} (ex : e ∈ X) (ey : e ∉ Y) :
    X.erase e ⊆ Y := by
  have c := card_sdiff_add_card_inter X Y
  have k : (X \ Y).card ≤ 1 := by omega
  intro i hi
  obtain ⟨ne, ix⟩ := mem_erase.mp hi
  by_contra m
  exact ne (card_le_one.mp k i (mem_sdiff.mpr ⟨ix,m⟩) e (mem_sdiff.mpr ⟨ex,ey⟩))
private theorem corners_common_or_union {α β : Type} [DecidableEq α] (U : Finset β) (S : β → Finset α)
    (size : ∀ a ∈ U, (S a).card = 7)
    (near : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (S a ∩ S b).card = 6)
    {x y : β} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    (∀ t ∈ U, S x ∩ S y ⊆ S t) ∨ ∀ t ∈ U, S t ⊆ S x ∪ S y := by
  have cap (a : β) (ha : a ∈ U) (b : β) (hb : b ∈ U) : 6 ≤ (S a ∩ S b).card := by
    by_cases eq : a = b
    · subst b
      rw [inter_self, size a ha]
      decide
    · exact (near a ha b hb eq).ge
  by_cases all : ∀ t ∈ U, S t ⊆ S x ∪ S y
  · exact Or.inr all
  left
  push Not at all
  obtain ⟨w,hw,out⟩ := all
  obtain ⟨e,ew,eno⟩ := not_subset.mp out
  have sub : (S w).erase e ⊆ S x ∩ S y :=
    subset_inter (corners_almost_subset (size w hw) (cap w hw x hx) ew
      (fun m => eno (mem_union_left _ m)))
      (corners_almost_subset (size w hw) (cap w hw y hy) ew (fun m => eno (mem_union_right _ m)))
  have we : (S w).erase e = S x ∩ S y :=
    eq_of_subset_of_card_le sub (by rw [card_erase_of_mem ew,size w hw,near x hx y hy ne])
  intro t ht
  by_cases et : e ∈ S t
  · have a : (S t).erase e ⊆ S x ∩ S y :=
      subset_inter (corners_almost_subset (size t ht) (cap t ht x hx) et
        (fun m => eno (mem_union_left _ m)))
        (corners_almost_subset (size t ht) (cap t ht y hy) et (fun m => eno (mem_union_right _ m)))
    have te : (S t).erase e = S x ∩ S y :=
      eq_of_subset_of_card_le a (by rw [card_erase_of_mem et,size t ht,near x hx y hy ne])
    rw [← te]
    exact erase_subset _ _
  · rw [← we]
    exact corners_almost_subset (size w hw) (cap w hw t ht) ew et
theorem corner_card {A U : Finset Point} {L : Finset (Finset Point)}
    (lines : ∀ l ∈ L, IsLine A l)
    (corner : ∀ x ∈ U, ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ x ∈ p ∧ x ∈ q) :
    U.card ≤ L.card.choose 2 := by
  have get : ∀ x ∈ U, ∃ B ∈ L.powersetCard 2, ∀ l ∈ B, x ∈ l := by
    intro x hx
    obtain ⟨p,hp,q,hq,ne,xp,xq⟩ := corner x hx
    refine ⟨{p,q}, mem_powersetCard.mpr ⟨?_,?_⟩, ?_⟩
    · exact insert_subset hp (singleton_subset_iff.mpr hq)
    · simp [ne]
    · intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact xp
      · exact xq
  choose! B hb inc using get
  have inj : Set.InjOn B U := by
    intro x hx y hy eq
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (hb x hx)
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < (B x).card by omega)
    have e := (lines p (sub hp)).overlap (lines q (sub hq)) ne
    apply card_le_one.mp e x (mem_inter.mpr ⟨inc x hx p hp, inc x hx q hq⟩) y
    rw [eq] at hp hq
    exact mem_inter.mpr ⟨inc y hy p hp, inc y hy q hq⟩
  rw [← card_powersetCard]
  exact card_le_card_of_injOn B (fun x hx => hb x hx) inj
private theorem four_impossible {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ y ∈ U, IsCover A y (S y))
    (near : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (S x ∩ S y).card = 6)
    (four : U.card = 4) : False := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have size : ∀ a ∈ U, (S a).card = 7 := fun a ha => (cov a ha).1
  rcases corners_common_or_union U S size near hx hy ne with shared | top
  · have b := common_factor_budget h (cov x hx) (cov y hy)
    rw [near x hx y hy ne] at b
    have ss : (S x ∩ S y).biUnion id ⊆ A \ U := by
      intro z hz
      obtain ⟨l,hl,hz⟩ := mem_biUnion.mp hz
      have za := ((cov x hx).2.1 _ (mem_inter.mp hl).1).sub hz
      refine mem_sdiff.mpr ⟨za,?_⟩
      intro zu
      have bad : z ∈ (S z).biUnion id := mem_biUnion.mpr ⟨l,shared z zu hl,hz⟩
      rw [(cov z zu).2.2] at bad
      exact notMem_erase _ _ bad
    have eq := card_le_card ss
    rw [card_sdiff_of_subset sub,h.1] at eq
    omega
  · let W := S x ∪ S y
    have sizeW : W.card = 8 := by
      have ca := card_union_add_card_inter (S x) (S y)
      rw [near x hx y hy ne,size x hx,size y hy] at ca
      unfold W
      omega
    have fs : ∀ t ∈ U, ∃ f ∈ W, S t = W.erase f := by
      intro t ht
      have st : S t ⊆ W := top t ht
      have a : (W \ S t).card = 1 := by rw [card_sdiff_of_subset st,sizeW,size t ht]
      obtain ⟨f,ef⟩ := card_eq_one.mp a
      have gf : f ∈ W \ S t := by rw [ef]; simp
      obtain ⟨fw,fn⟩ := mem_sdiff.mp gf
      refine ⟨f,fw,?_⟩
      exact eq_of_subset_of_card_le (fun b hb => mem_erase.mpr
        ⟨fun e => fn (e ▸ hb),st hb⟩) (by rw [card_erase_of_mem fw,sizeW,size t ht])
    choose! f hf eq using fs
    have inj : Set.InjOn f U := by
      intro a ha b hb e
      by_contra ab
      have ca := near a ha b hb ab
      have sb : S a = S b := by rw [eq a ha,eq b hb,e]
      rw [sb, inter_self, size b hb] at ca
      omega
    let V := U.image f
    let D := W \ V
    have vs : V ⊆ W := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact hf z hz
    have vc : V.card = 4 := (card_image_of_injOn inj).trans four
    have dc : D.card = 4 := by rw [card_sdiff_of_subset vs,sizeW,vc]
    have lines : ∀ l ∈ W, IsLine A l := by
      intro l hl
      rcases mem_union.mp hl with a | a
      · exact (cov x hx).2.1 _ a
      · exact (cov y hy).2.1 _ a
    have cover : (D.biUnion id).card ≤ 24 := by
      have g : ∀ l ∈ D, l.card ≤ 6 := fun l hl =>
        (lines l (mem_sdiff.mp hl).1).le c
      refine card_biUnion_le.trans ?_
      have total := sum_le_sum (s := D) g
      rw [sum_const, smul_eq_mul, dc] at total
      exact total
    let P := A \ (U ∪ D.biUnion id)
    have hit (z : Point) (hz : z ∈ P) (t : Point) (ht : t ∈ U) :
        ∃ l ∈ V, z ∈ l ∧ l ∈ S t := by
      obtain ⟨za, out⟩ := mem_sdiff.mp hz
      have zt : z ≠ t := fun e => out (mem_union_left _ (e.symm ▸ ht))
      have zs : z ∈ (S t).biUnion id := by
        rw [(cov t ht).2.2]
        exact mem_erase.mpr ⟨zt,za⟩
      obtain ⟨l,hl,zl⟩ := mem_biUnion.mp zs
      refine ⟨l,?_,zl,hl⟩
      by_contra nv
      have ld : l ∈ D := mem_sdiff.mpr ⟨top t ht hl,nv⟩
      exact out (mem_union_right _ (mem_biUnion.mpr ⟨l,ld,zl⟩))
    have cr : P.card ≤ V.card.choose 2 := by
      refine corner_card (fun l hl => lines l (vs hl)) ?_
      intro z hz
      obtain ⟨a,av,za,_⟩ := hit z hz x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp av
      obtain ⟨b,bv,zb,bt⟩ := hit z hz t ht
      rw [eq t ht] at bt
      exact ⟨_,mem_image_of_mem _ ht,b,bv,(mem_erase.mp bt).1.symm,za,zb⟩
    have lower : A.card ≤ P.card + (U ∪ D.biUnion id).card := card_le_card_sdiff_add_card
    have bound := card_union_le U (D.biUnion id)
    rw [h.1] at lower
    rw [vc,show Nat.choose 4 2 = 6 by decide] at cr
    omega
theorem six_shared_bound {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ y ∈ U, IsCover A y (S y))
    (near : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (S x ∩ S y).card = 6) :
    U.card ≤ 3 := by
  by_contra! big
  obtain ⟨V,vs,sz⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
  exact four_impossible h c (vs.trans sub) S
    (fun t ht => cov t (vs ht)) (fun x hx y hy => near x (vs hx) y (vs hy)) sz
theorem fixed_three_four {A U : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (sub : U ⊆ A) (S : Point → Finset (Finset Point))
    (cov : ∀ t ∈ U, IsCover A t (S t))
    {W : Finset (Finset Point)} (hw : 3 ≤ W.card) (common : ∀ t ∈ U, W ⊆ S t)
    (large : 4 ≤ U.card) :
    U.card ≤ 6 ∧ ∃ D : Finset (Finset Point), W ⊆ D ∧ D.card = 5 ∧
      (∀ l ∈ D, IsLine A l ∧ l.card = 6) ∧ (D.biUnion id).card = 30 ∧ U ⊆ A \ D.biUnion id := by
  have small : ¬ U.card ≤ 3 := by omega
  have someFive : ∃ x ∈ U, ∃ y ∈ U, (S x ∩ S y).card = 5 := by
    by_contra five
    apply small
    apply six_shared_bound h c sub S cov
    intro x hx y hy ne
    have b := common_factor_count (sub hx) ne (cov x hx) (cov y hy)
    have w : W ⊆ S x ∩ S y := subset_inter (common x hx) (common y hy)
    have d := card_le_card w
    have a3 : (S x ∩ S y).card ≠ 3 := by
      intro e
      have eq := eq_of_subset_of_card_le w (by omega)
      exact small (three_shared_small h c sub S cov hx hy ne e
        (fun t ht => by rw [← eq]; exact common t ht))
    have a4 := shared_four_impossible h c (cov x hx) (cov y hy)
    have a5 : (S x ∩ S y).card ≠ 5 := fun e => five ⟨x,hx,y,hy,e⟩
    omega
  obtain ⟨x,hx,y,hy,e⟩ := someFive
  have u := shared_five_users h c sub S cov hw common hx hy e
  let D := S x ∩ S y
  have wd : W ⊆ D := subset_inter (common x hx) (common y hy)
  have size : D.card = 5 := e
  have lines : ∀ l ∈ D, IsLine A l := fun l hl => (cov x hx).2.1 l (mem_inter.mp hl).1
  have cap := common_node_budget c (cov x hx) (cov y hy)
  have low := common_factor_budget h (cov x hx) (cov y hy)
  rw [e] at cap low
  have d : (D.biUnion id).card = 30 := by unfold D; norm_num at low; omega
  have exact_size : ∀ l ∈ D, l.card = 6 := by
    intro l hl
    by_contra ne
    have g := (lines l hl).le c
    have m := sum_lt_sum (s := D) (f := fun l => l.card) (g := fun _ => 6)
      (fun i hi => (lines i hi).le c) ⟨l,hl,by omega⟩
    have b := (card_biUnion_le (s := D) (t := id)).trans_lt m
    rw [d,sum_const,size,smul_eq_mul] at b
    omega
  have off : U ⊆ A \ D.biUnion id := by
    intro t ht
    refine mem_sdiff.mpr ⟨sub ht,?_⟩
    intro hit
    have d' := shared_five_drop c size lines hw wd (cov t ht) (common t ht) hit
    omega
  exact ⟨u,D,wd,size,fun l hl => ⟨lines l hl,exact_size l hl⟩,d,off⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem maximal_users_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {D : Finset (Finset Point)} (size : D.card ≤ 7)
    (lines : ∀ l ∈ D, IsLine A l ∧ l.Nonempty)
    (rich : (A \ D.biUnion id).card = (7-D.card+2)*(7-D.card+1)/2)
    (x : Point) (hx : x ∈ A \ D.biUnion id) : D ⊆ S x := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have hs := cov x xa
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ D) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq hs.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ D) : ¬ through (u t) x := by
    intro m
    have hit : x ∈ t := by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have hit : x ∈ (e i).val := by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small : ((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2 := by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (7-D.card) _ small
  let B := ∏ t ∈ D, form (u t)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ D.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := D) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ (S x).biUnion id := by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
theorem maximal_users {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {D : Finset (Finset Point)} (size : D.card = 5)
    (lines : ∀ l ∈ D, IsLine A l ∧ l.card = 6)
    (rich : (D.biUnion id).card = 30)
    (x : Point) (hx : x ∈ A \ D.biUnion id) : D ⊆ S x := by
  have sub : D.biUnion id ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).1.sub yt
  refine maximal_users_general h cov (by omega : D.card ≤ 7) ?_ ?_ x hx
  · exact fun l hl => ⟨(lines l hl).1,card_pos.mp (by rw [(lines l hl).2]; decide)⟩
  · rw [card_sdiff_of_subset sub,h.1,rich,size]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem joint_dichotomy {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l k : Finset Point} (hl : IsLine A l) (hk : IsLine A k) (hne : l ≠ k) :
    let U := users A S l ∩ users A S k
    U.card ≤ 4 ∨ (U.card = 6 ∧ ∃ D : Finset (Finset Point), l ∈ D ∧ k ∈ D ∧
      D.card = 5 ∧ (∀ t ∈ D, IsLine A t ∧ t.card = 6) ∧
      (D.biUnion id).card = 30 ∧ U = A \ D.biUnion id ∧ ∀ x ∈ U, D ⊆ S x) := by
  let U := users A S l ∩ users A S k
  by_cases small : U.card ≤ 4
  · exact Or.inl small
  have big : 5 ≤ U.card := by omega
  have sub : U ⊆ A := fun _ hy => (mem_filter.mp (mem_inter.mp hy).1).1
  obtain ⟨W,hw,lw,kw,co⟩ := joint_users h c S cov hl hk hne big
  obtain ⟨_,D,wd,sz,lines,rich,off⟩ := fixed_three_four h c sub S
    (fun y hy => cov y (sub hy)) (show 3 ≤ W.card by omega) co (by omega)
  have use := maximal_users h cov sz lines rich
  have eq : U = A \ D.biUnion id := by
    apply Subset.antisymm off
    intro x hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx (wd lw)⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx (wd kw)⟩⟩
  have ds : D.biUnion id ⊆ A := by
    intro p hp
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
    exact (lines t ht).1.sub hp
  have num : U.card = 6 := by rw [eq,card_sdiff_of_subset ds,h.1,rich]
  exact Or.inr ⟨num,D,wd lw,wd kw,sz,lines,rich,eq,fun x hx => use x (off hx)⟩
def CarrierFamily (A : Finset Point) (D : Finset (Finset Point)) : Prop :=
  D.card = 5 ∧ (∀ l ∈ D, IsLine A l ∧ l.card = 6) ∧ (D.biUnion id).card = 30
theorem CarrierFamily.sub {A : Finset Point} {D : Finset (Finset Point)}
    (d : CarrierFamily A D) : D.biUnion id ⊆ A := by
  intro x hx
  obtain ⟨l,hl,hx⟩ := mem_biUnion.mp hx
  exact (d.2.1 l hl).1.sub hx
theorem carrier_pair {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {D E : Finset (Finset Point)} (d : CarrierFamily A D) (e : CarrierFamily A E)
    (ne : D ≠ E) :
    Disjoint D E ∧ Disjoint (A \ D.biUnion id) (A \ E.biUnion id) ∧
    (D.biUnion id ∩ E.biUnion id).card = 24 := by
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  let B := A \ D.biUnion id
  let C := A \ E.biUnion id
  have b : B.card = 6 := by unfold B; rw [card_sdiff_of_subset d.sub,h.1,d.2.2]
  have a : C.card = 6 := by unfold C; rw [card_sdiff_of_subset e.sub,h.1,e.2.2]
  have db := maximal_users h cov d.1 d.2.1 d.2.2
  have ec := maximal_users h cov e.1 e.2.1 e.2.2
  have co (x) (hx : x ∈ B ∩ C) : D ∪ E ⊆ S x :=
    union_subset (db x (mem_inter.mp hx).1) (ec x (mem_inter.mp hx).2)
  have sub : B ∩ C ⊆ A := fun _ hx => (mem_sdiff.mp (mem_inter.mp hx).1).1
  have ds := d.1
  have es := e.1
  have sep : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro l ld le
    have sb : B ∪ C ⊆ users A S l := by
      intro x hx
      rcases mem_union.mp hx with xb | xc
      · exact mem_filter.mpr ⟨(mem_sdiff.mp xb).1,db x xb ld⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp xc).1,ec x xc le⟩
    have cap := (sharp_users h c S cov (d.2.1 l ld).1).1 (d.2.1 l ld).2.le
    have u := (card_le_card sb).trans cap
    have z := card_union_add_card_inter B C
    have w := card_le_card (show D ⊆ D ∪ E from subset_union_left)
    obtain ⟨_,F,wf,fs,_⟩ := fixed_three_four h c sub S (fun x hx => cov x (sub hx))
      (show 3 ≤ (D ∪ E).card by omega) co (by omega)
    have df : D = F := eq_of_subset_of_card_le (Subset.trans subset_union_left wf) (by omega)
    have ef : E = F := eq_of_subset_of_card_le (Subset.trans subset_union_right wf) (by omega)
    exact ne (df.trans ef.symm)
  have apart : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x xb xc
    have hx := mem_inter.mpr (show x ∈ B ∧ x ∈ C from ⟨xb,xc⟩)
    have le := card_le_card (co x hx)
    rw [card_union_of_disjoint sep,ds,es,(cov x (sub hx)).1] at le
    omega
  have eq : D.biUnion id ∪ E.biUnion id = A := by
    refine Subset.antisymm (union_subset d.sub e.sub) ?_
    intro x hx
    by_contra outside
    exact Finset.disjoint_left.mp apart
      (mem_sdiff.mpr ⟨hx,fun xd => outside (mem_union_left _ xd)⟩)
      (mem_sdiff.mpr ⟨hx,fun xe => outside (mem_union_right _ xe)⟩)
  have tally := card_union_add_card_inter (D.biUnion id) (E.biUnion id)
  rw [eq,h.1,d.2.2,e.2.2] at tally
  exact ⟨sep,apart,by omega⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem five_lines_usage {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {D : Finset (Finset Point)} (size : D.card = 5)
    (lines : ∀ l ∈ D, IsLine A l ∧ l.card = 6)
    (rich : (D.biUnion id).card = 30) :
    let B := D.biUnion id
    (∀ l ∈ D, (users A S l ∩ B).card ≤ 1) ∧
    (∀ x ∈ B, (S x ∩ D).card ≤ 1) ∧
    (B.filter fun x => ¬ Disjoint (S x) D).card ≤ 5 ∧
    25 ≤ (B.filter fun x => Disjoint (S x) D).card := by
  let B := D.biUnion id
  let R := A \ B
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
    exact (lines t ht).1.sub xt
  have count : R.card = 6 := by unfold R B; rw [card_sdiff_of_subset sub,h.1,rich]
  have off (l) (hl : l ∈ D) : R ⊆ users A S l := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,maximal_users h cov size lines rich x hx hl⟩
  have single (l) (hl : l ∈ D) : (users A S l ∩ B).card ≤ 1 := by
    have high := (sharp_users h c S cov (lines l hl).1).1 (lines l hl).2.le
    have dis : Disjoint R (users A S l ∩ B) := by
      exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)
    have m := card_le_card (union_subset (off l hl) (show users A S l ∩ B ⊆ users A S l from inter_subset_left))
    rw [card_union_of_disjoint dis,count] at m
    omega
  have pair (x) (hx : x ∈ B) : (S x ∩ D).card ≤ 1 := by
    by_contra! big
    obtain ⟨l,hl,k,hk,ne⟩ := one_lt_card.mp big
    obtain ⟨lu,ld⟩ := mem_inter.mp hl
    obtain ⟨ku,kd⟩ := mem_inter.mp hk
    have same := joint_dichotomy h c S cov (lines l ld).1 (lines k kd).1 ne
    have ub : (users A S l ∩ users A S k).card ≤ 6 := by
      rcases same with a | ⟨a,_⟩ <;> omega
    have eq := eq_of_subset_of_card_le (subset_inter (off l ld) (off k kd)) (by omega)
    have xr : x ∈ R := by
      rw [eq]
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hx,lu⟩,mem_filter.mpr ⟨sub hx,ku⟩⟩
    exact (mem_sdiff.mp xr).2 hx
  have m : (B.filter fun x => ¬ Disjoint (S x) D).card ≤ 5 := by
    have u : (B.filter fun x => ¬ Disjoint (S x) D) ⊆
        D.biUnion (fun l => users A S l ∩ B) := by
      intro x hx
      obtain ⟨b,ne⟩ := mem_filter.mp hx
      obtain ⟨l,lu,ld⟩ := not_disjoint_iff.mp ne
      exact mem_biUnion.mpr ⟨l,ld,mem_inter.mpr ⟨mem_filter.mpr ⟨sub b,lu⟩,b⟩⟩
    refine (card_le_card u).trans (card_biUnion_le.trans ?_)
    have b := sum_le_sum single
    rw [sum_const,smul_eq_mul,mul_one,size] at b
    exact b
  refine ⟨single,pair,m,?_⟩
  have sum := card_filter_add_card_filter_not (s := B) (fun x => Disjoint (S x) D)
  have total : B.card = 30 := rich
  change 25 ≤ (B.filter fun x => Disjoint (S x) D).card
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K : Type*} [Field K]
theorem boundary_sextic (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up : ∀ i, Up (V i) ≤ V (i+1))
    (top : finrank K (V 7) = 6)
    (many : (∑ i ∈ Finset.range 7, finrank K (V i)) = 7)
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    ((∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 6, finrank K (V i)) = 3) ∨
    ∃ g : K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  by_cases caseA : finrank K (V 6) = 4 ∧ finrank K (V 5) = 2 ∧ finrank K (V 4) = 1
  · left
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  right
  have h0 : 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1 : 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2 : 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3 : 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4 : 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5 : 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6 : 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos : 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper : finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi : finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s : finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq : Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X : K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem boundary_ranks {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l)
    (len : l.card = 6) (used : (users A S l).card = 7) :
    let R := A \ (l ∪ users A S l)
    finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 1 ∧ finrank ℝ (I R 5) = 3 := by
  let U := users A S l
  have non : U.Nonempty := card_pos.mp (show 0 < (users A S l).card by omega)
  obtain ⟨x,hx⟩ := non
  have base (y) (hy : y ∈ U) : y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy : y ∈ U) : l ∈ S y := (mem_filter.mp hy).2
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht : IsLine A t) := (hu t ht).2
  have all (t) (ht : t ∈ U.biUnion S) : IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 :=
    user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many : (∑ i ∈ range 7, finrank ℝ (V m b R i)) = 7 := by
    rw [show (∑ i ∈ range 7, finrank ℝ (V m b R i)) = finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact used
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  rcases BinaryGrowth.boundary_sextic (V m b R) bd up (top.trans len) many ⟨_,px x hx,six⟩ with
    ranks' | ⟨g,big,dvd⟩
  · exact ⟨(slice_sum m b R 3 av).symm.trans ranks'.1,
        (slice_sum m b R 4 av).symm.trans ranks'.2.1,
        (slice_sum m b R 5 av).symm.trans ranks'.2.2⟩
  rw [top,len] at big
  obtain ⟨W,lo,_,co⟩ := all_users_three_common (U := U) ⟨x,hx⟩ S xl f deg sep
    (show 2 ≤ g.natDegree by omega) (fun y hy => dvd _ (px y hy))
  have small := fixed_three_users h c (show U ⊆ A from fun {_} hy => base _ hy) S
    (fun y hy => cov y (base y hy)) lo co
  have : U.card = 7 := used
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private def partnerMul {R : Finset Point} (f : ↥(I R 4)) :
    DSpace 1 →ₗ[ℝ] ↥(I R 5) where
  toFun p := ⟨⟨f.val.val * p.val, by
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((mem_restrictTotalDegree _ _ _).mp f.val.property)
      ((mem_restrictTotalDegree _ _ _).mp p.property))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (f.val.val * p.val) = 0
    rw [map_mul,mem_I.mp f.property x hx,zero_mul]⟩
  map_add' p q := Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p := Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
theorem partner_factor {R : Finset Point} (r4 : finrank ℝ (I R 4) = 1)
    (r5 : finrank ℝ (I R 5) = 3) {P : Curve} (dp : P.totalDegree = 5)
    (zp : ∀ x ∈ R, valAt x P = 0) :
    ∃ f g : Curve, P = f * g ∧ g.totalDegree = 1 ∧ ∀ x ∈ R, valAt x f = 0 := by
  have : Nontrivial ↥(I R 4) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (I R 4))
  obtain ⟨f,hf⟩ := exists_ne (0 : ↥(I R 4))
  have nz : f.val.val ≠ 0 := fun z => hf (Subtype.ext (Subtype.ext z))
  have inj : Function.Injective (partnerMul f) := by
    intro a b e
    have eq : f.val.val * a.val = f.val.val * b.val :=
      congrArg (fun p : ↥(I R 5) => p.val.val) e
    exact Subtype.ext (mul_left_cancel₀ nz eq)
  have dim : finrank ℝ (DSpace 1) = finrank ℝ (I R 5) := by rw [dim_space,r5]
  have sur : Function.Surjective (partnerMul f) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := ↥(DSpace 1)) (V₂ := ↥(I R 5)) (f := partnerMul f) dim).mp inj
  let p : DSpace 5 := ⟨P,(mem_restrictTotalDegree _ _ _).mpr dp.le⟩
  obtain ⟨g,e⟩ := sur ⟨p,mem_I.mpr zp⟩
  have eq : f.val.val * g.val = P := congrArg (fun q : ↥(I R 5) => q.val.val) e
  refine ⟨_,_,eq.symm,?_,mem_I.mp f.property⟩
  have df := (mem_restrictTotalDegree _ _ _).mp f.val.property
  have dg := (mem_restrictTotalDegree _ _ _).mp g.property
  have b := totalDegree_mul f.val.val g.val
  rw [eq] at b
  omega
private theorem partner_degree {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
private theorem partner_irr {f : Curve} (deg : f.totalDegree = 1) : Irreducible f := by
  apply irreducible_of_totalDegree_eq_one deg
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem partner_product {D : Finset (Finset Point)} {u : Finset Point → Equation}
    (good : ∀ L ∈ D, proper (u L)) :
    (∏ L ∈ D, form (u L)).totalDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g := good a (mem_insert_self ..)
    have gs : ∀ L ∈ s, proper (u L) := fun L hl => good L (mem_insert_of_mem hl)
    have nz : (∏ L ∈ s, form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
private theorem partner_dvd {g : Curve} (pg : Prime g) (D : Finset (Finset Point))
    (u : Finset Point → Equation) (dv : g ∣ ∏ L ∈ D, form (u L)) :
    ∃ L ∈ D, g ∣ form (u L) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [prod_empty] at dv
    exact (pg.not_isUnit (isUnit_of_dvd_one dv)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha,pg.dvd_mul] at dv
    rcases dv with hit | rest
    · exact ⟨a,mem_insert_self ..,hit⟩
    obtain ⟨l,hl,dl⟩ := ih rest
    exact ⟨l,mem_insert_of_mem hl,dl⟩
theorem partner_erase {R : Finset Point} (r4 : finrank ℝ (I R 4) = 1)
    (r5 : finrank ℝ (I R 5) = 3) {D : Finset (Finset Point)} (sz : D.card = 5)
    {A : Finset Point} (lines : ∀ L ∈ D, IsLine A L) (sub : R ⊆ D.biUnion id) :
    ∃ M ∈ D, R ⊆ (D.erase M).biUnion id := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have good (L) (hl : L ∈ D) := (hu L (lines L hl)).1
  have eq (L) (hl : L ∈ D) := (hu L (lines L hl)).2
  have zp : ∀ x ∈ R, valAt x (∏ L ∈ D, form (u L)) = 0 := by
    intro x hx
    obtain ⟨L,hl,xl⟩ := mem_biUnion.mp (sub hx)
    change x ∈ L at xl
    rw [eq L hl] at xl
    rw [map_prod]
    exact prod_eq_zero hl ((form_through _ _).mpr (mem_filter.mp xl).2)
  obtain ⟨f,g,ep,dg,zf⟩ := partner_factor r4 r5 ((partner_product good).trans sz) zp
  have ig := partner_irr dg
  obtain ⟨M,hm,dv⟩ := partner_dvd ig.prime D u (by rw [ep]; exact dvd_mul_left ..)
  have rev := ig.dvd_symm (partner_irr (partner_degree (good M hm))) dv
  obtain ⟨w,ew⟩ := rev
  have e : ∏ L ∈ D.erase M, form (u L) = f * w := by
    apply mul_right_cancel₀ (form_ne_zero (good M hm))
    rw [prod_erase_mul _ _ hm,ep,ew,mul_comm (form (u M)) w,mul_assoc]
  refine ⟨M,hm,?_⟩
  intro x hx
  have z := congrArg (valAt x) e
  rw [map_prod,map_mul,zf x hx,zero_mul] at z
  obtain ⟨L,hl,zl⟩ := prod_eq_zero_iff.mp z
  obtain ⟨K,hk,xk⟩ := mem_biUnion.mp (sub hx)
  have xa := (lines K hk).sub xk
  refine mem_biUnion.mpr ⟨L,hl,?_⟩
  change x ∈ L
  rw [eq L (mem_erase.mp hl).2]
  exact mem_filter.mpr ⟨xa,(form_through _ _).mp zl⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
structure Triad (A : Finset Point) (S : Point → Finset (Finset Point))
    (T : Finset Point) (F : Finset (Finset Point)) : Prop where
  sub : T ⊆ A
  three : T.card = 3
  six : F.card = 6
  fixed : ∀ x ∈ T, F ⊆ S x
def External (A T : Finset Point) : Prop :=
  ∀ D, CarrierFamily A D → T ⊆ D.biUnion id
variable {A T U : Finset Point} {S : Point → Finset (Finset Point)}
  {F G D : Finset (Finset Point)}
theorem Triad.lines (t : Triad A S T F) (cov : ∀ y ∈ A, IsCover A y (S y)) :
    ∀ l ∈ F, IsLine A l := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [t.three]; decide)
  exact fun l hl => (cov x (t.sub hx)).2.1 l (t.fixed x hx hl)
theorem Triad.inter (t : Triad A S T F) (cov : ∀ y ∈ A, IsCover A y (S y))
    {x y : Point} (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
    S x ∩ S y = F := by
  have b := common_factor_count (t.sub hx) ne (cov x (t.sub hx)) (cov y (t.sub hy))
  exact (eq_of_subset_of_card_le (subset_inter (t.fixed x hx) (t.fixed y hy))
    (by rw [t.six]; exact b)).symm
theorem Triad.unique (t : Triad A S T F) (cov : ∀ y ∈ A, IsCover A y (S y))
    (g : Triad A S T G) : F = G := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < T.card by rw [t.three]; decide)
  exact (t.inter cov hx hy ne).symm.trans (g.inter cov hx hy ne)
theorem Triad.covered (t : Triad A S T F) (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) :
    F.biUnion id = A \ T ∧ (F.biUnion id).card = 33 := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < T.card by rw [t.three]; decide)
  have low := common_factor_budget h (cov x (t.sub hx)) (cov y (t.sub hy))
  rw [t.inter cov hx hy ne,t.six] at low
  norm_num at low
  have sub : F.biUnion id ⊆ A \ T := by
    intro p hp
    obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
    refine mem_sdiff.mpr ⟨(t.lines cov l hl).sub pl,?_⟩
    intro ht
    have m : p ∈ (S p).biUnion id := mem_biUnion.mpr ⟨l,t.fixed p ht hl,pl⟩
    rw [(cov p (t.sub ht)).2.2] at m
    exact notMem_erase _ _ m
  have n : (A \ T).card = 33 := by rw [card_sdiff_of_subset t.sub,h.1,t.three]
  have e := eq_of_subset_of_card_le sub (by omega)
  exact ⟨e,by rw [e,n]⟩
theorem external_no_carriers (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T) (fam : CarrierFamily A D) :
    Disjoint F D := by
  rw [Finset.disjoint_left]
  intro l lf ld
  have ub := (five_lines_usage h c S cov fam.1 fam.2.1 fam.2.2).1 l ld
  have sub : T ⊆ users A S l ∩ D.biUnion id := fun x hx => mem_inter.mpr
    ⟨mem_filter.mpr ⟨t.sub hx,t.fixed x hx lf⟩,ext D fam hx⟩
  have b := (card_le_card sub).trans ub
  rw [t.three] at b
  omega
theorem external_three_fixed (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T)
    {x : Point} (hx : x ∈ A) (big : 3 ≤ (S x ∩ F).card) : x ∈ T := by
  by_contra no
  have sub : insert x T ⊆ A := insert_subset hx t.sub
  have common : ∀ y ∈ insert x T, S x ∩ F ⊆ S y := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact inter_subset_left
    · exact Subset.trans inter_subset_right (t.fixed y hy)
  have many : 4 ≤ (insert x T).card := by rw [card_insert_of_notMem no,t.three]
  obtain ⟨_,E,_,sz,lines,rich,off⟩ :=
    fixed_three_four h c sub S (fun y hy => cov y (sub hy)) big common many
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by rw [t.three]; decide)
  exact (mem_sdiff.mp (off (mem_insert_of_mem hy))).2 (ext E ⟨sz,lines,rich⟩ hy)
theorem external_common_le_two (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T) (u : Triad A S U G)
    (ne : T ≠ U) : (F ∩ G).card ≤ 2 := by
  by_contra! big
  refine ne (eq_of_subset_of_card_le (show U ⊆ T from ?_)
    (by rw [t.three,u.three])).symm
  intro x hx
  apply external_three_fixed h c cov t ext (u.sub hx)
  have sub : F ∩ G ⊆ S x ∩ F := fun _ hl =>
    mem_inter.mpr ⟨u.fixed x hx (mem_inter.mp hl).2,(mem_inter.mp hl).1⟩
  exact (show 3 ≤ (F ∩ G).card from big).trans (card_le_card sub)
theorem external_disjoint (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T) (u : Triad A S U G)
    (_extU : External A U) (ne : T ≠ U) : Disjoint T U := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have small := external_common_le_two h c cov t ext u ne
  have b := card_le_card (union_subset (t.fixed x hx) (u.fixed x hy))
  have eq := card_union_add_card_inter F G
  rw [t.six,u.six] at eq
  rw [(cov x (t.sub hx)).1] at b
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A T : Finset Point} {F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
theorem external_partner (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T)
    (L : Finset Point) (lf : L ∈ F) (used : (users A S L).card = 7) :
    ∃ M ∈ F, users A S L = A \ (F.erase M).biUnion id := by
  have lines := t.lines cov
  have ll := lines L lf
  have len : L.card = 6 := by
    have a := ll.le c
    have b := (sharp_users h c S cov ll).2.1
    omega
  let R := A \ (L ∪ users A S L)
  have sub : R ⊆ (F.erase L).biUnion id := by
    intro x hx
    obtain ⟨xa,miss⟩ := mem_sdiff.mp hx
    have xt : x ∉ T := fun ht => miss (mem_union_right _
      (mem_filter.mpr ⟨xa,t.fixed x ht lf⟩))
    have hit : x ∈ F.biUnion id := by
      rw [(t.covered h cov).1]
      exact mem_sdiff.mpr ⟨xa,xt⟩
    obtain ⟨K,hk,xk⟩ := mem_biUnion.mp hit
    have ne : K ≠ L := by
      intro e
      subst K
      exact miss (mem_union_left _ xk)
    exact mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨ne,hk⟩,xk⟩
  obtain ⟨_,r4,r5⟩ := boundary_ranks h c S cov ll len used
  have sz : (F.erase L).card = 5 := by rw [card_erase_of_mem lf,t.six]
  obtain ⟨M,hm,rest⟩ := partner_erase r4 r5 sz
    (fun K hk => lines K (mem_erase.mp hk).2) sub
  obtain ⟨ne,mf⟩ := mem_erase.mp hm
  let D := F.erase M
  have ld : L ∈ D := mem_erase.mpr ⟨ne.symm,lf⟩
  have ds : D.card = 5 := by unfold D; rw [card_erase_of_mem mf,t.six]
  have dl (K) (hk : K ∈ D) : IsLine A K := lines K (mem_erase.mp hk).2
  have da : D.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨K,hk,xk⟩ := mem_biUnion.mp hx
    exact (dl K hk).sub xk
  have small : (D.biUnion id).card ≤ 29 := by
    by_contra! big
    have caps (K) (hk : K ∈ D) : K.card ≤ 6 := (dl K hk).le c
    have bd := (card_biUnion_le (s := D) (t := id)).trans (sum_le_sum caps)
    rw [sum_const,smul_eq_mul,ds] at bd
    have full (K) (hk : K ∈ D) : IsLine A K ∧ K.card = 6 := by
      refine ⟨dl K hk,?_⟩
      by_contra no
      have b := caps K hk
      have a := (card_biUnion_le (s := D) (t := id)).trans_lt
        (sum_lt_sum caps ⟨K,hk,by change K.card < 6; omega⟩)
      rw [sum_const,smul_eq_mul,ds] at a
      omega
    have family : CarrierFamily A D := ⟨ds,full,by omega⟩
    exact disjoint_left.mp (external_no_carriers h c cov t ext family) lf ld
  refine ⟨M,mf,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    obtain ⟨xa,away⟩ := mem_sdiff.mp hx
    by_contra nou
    have xl : x ∉ L := fun xl => away (mem_biUnion.mpr ⟨L,ld,xl⟩)
    have xr : x ∈ R := mem_sdiff.mpr ⟨xa,fun e => (mem_union.mp e).elim xl nou⟩
    obtain ⟨K,hk,xk⟩ := mem_biUnion.mp (rest xr)
    obtain ⟨km,kl⟩ := mem_erase.mp hk
    exact away (mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨km,(mem_erase.mp kl).2⟩,xk⟩)
  · change (users A S L).card ≤ (A \ D.biUnion id).card
    rw [used,card_sdiff_of_subset da,h.1]
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
def traces (A : Finset Point) := A.powerset.filter (IsLine A)
def linesOf (A : Finset Point) (m : ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l : Finset Point} : l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
theorem use_sum {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) (v : Finset Point → ℕ) :
    ∑ l ∈ traces A, (users A S l).card * v l = ∑ x ∈ A, ∑ l ∈ S x, v l := by
  calc
    _ = ∑ l ∈ traces A, ∑ x ∈ A, if l ∈ S x then v l else 0 := by
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter]
      have e : (traces A).filter (fun l => l ∈ S x) = S x := by
        ext l
        simp only [mem_filter, trace_mem]
        exact ⟨And.right, fun hl => ⟨(cov x hx).2.1 l hl,hl⟩⟩
      rw [e]
def cost (l : Finset Point) : ℕ :=
  (if l.card = 3 then 2 else 0) + (if l.card = 4 then 7 else 0) +
  (if l.card = 5 then 13 else 0) + (if l.card = 6 then 20 else 0)
theorem cost_eq (A : Finset Point) :
    ∑ l ∈ traces A, cost l = 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card := by
  simp only [cost, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, linesOf]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable def privateNodes (F : Finset (Finset Point)) (m : Finset Point) : Finset Point :=
  F.biUnion id \ (F.erase m).biUnion id
variable {A T : Finset Point} {S : Point → Finset (Finset Point)}
  {F : Finset (Finset Point)} {m l : Finset Point}
theorem privateNodes_sub (F : Finset (Finset Point)) (m : Finset Point) :
    privateNodes F m ⊆ m := by
  intro x hx
  obtain ⟨hit,miss⟩ := mem_sdiff.mp hx
  obtain ⟨k,hk,xk⟩ := mem_biUnion.mp hit
  by_cases e : k = m
  · subst k; exact xk
  exact (miss (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨e,hk⟩,xk⟩)).elim
private theorem private_incidence_sum (F : Finset (Finset Point))
    (L : Finset Point → Finset Point) (sub : ∀ k ∈ F, L k ⊆ F.biUnion id) :
    (∑ k ∈ F, (L k).card) =
      ∑ x ∈ F.biUnion id, (F.filter fun k => x ∈ L k).card := by
  simp only [card_filter]
  rw [sum_comm (s := F.biUnion id)]
  refine sum_congr rfl ?_
  intro k hk
  rw [← card_filter]
  congr 1
  ext x
  exact ⟨fun h => mem_filter.mpr ⟨sub k hk h,h⟩,fun h => (mem_filter.mp h).2⟩
theorem private_incidence (F : Finset (Finset Point)) :
    (F.biUnion id).card * 2 ≤ ∑ k ∈ F, (k.card + (privateNodes F k).card) := by
  have sub : ∀ k ∈ F, k ⊆ F.biUnion id :=
    fun k hk _ hx => mem_biUnion.mpr ⟨k,hk,hx⟩
  rw [sum_add_distrib,private_incidence_sum F (fun k => k) sub,
    private_incidence_sum F (privateNodes F) (fun _ _ => sdiff_subset),
    ← sum_add_distrib]
  have b : (F.biUnion id).card * 2 = ∑ _x ∈ F.biUnion id, (2 : ℕ) := by
    rw [sum_const,smul_eq_mul]
  rw [b]
  apply sum_le_sum
  intro x hx
  obtain ⟨k,hk,xk⟩ := mem_biUnion.mp hx
  change x ∈ k at xk
  let D := F.filter fun j => x ∈ j
  have kd : k ∈ D := mem_filter.mpr ⟨hk,xk⟩
  have pos : 0 < D.card := card_pos.mpr ⟨k,kd⟩
  by_cases many : 2 ≤ D.card
  · exact many.trans (Nat.le_add_right _ _)
  have one : D.card ≤ 1 := by omega
  have priv : x ∈ privateNodes F k := by
    refine mem_sdiff.mpr ⟨sub k hk xk,?_⟩
    intro hit
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hit
    have jd : j ∈ D := mem_filter.mpr ⟨(mem_erase.mp hj).2,xj⟩
    exact (mem_erase.mp hj).1 (card_le_one.mp one j jd k kd)
  have pos' : 0 < (F.filter fun j => x ∈ privateNodes F j).card :=
    card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,priv⟩⟩
  exact Nat.add_le_add pos pos'
theorem partner_four_private (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (seven : (users A S l).card = 7)
    (eq : users A S l = A \ (F.erase m).biUnion id) : (privateNodes F m).card = 4 := by
  have sub : (F.erase m).biUnion id ⊆ F.biUnion id := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,xj⟩
  have subA : (F.erase m).biUnion id ⊆ A :=
    sub.trans (by rw [(t.covered h cov).1]; exact sdiff_subset)
  rw [eq,card_sdiff_of_subset subA,h.1] at seven
  unfold privateNodes
  rw [card_sdiff_of_subset sub,(t.covered h cov).2]
  norm_num at seven
  omega
theorem private_bound (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (t : Triad A S T F) :
    (F.filter fun k => (privateNodes F k).card = 4).card ≤ 3 := by
  have b (k) (hk : k ∈ F) :
      k.card + (privateNodes F k).card + (if (privateNodes F k).card = 4 then 2 else 0) ≤ 12 := by
    have le := (t.lines cov k hk).le c
    have p := card_le_card (privateNodes_sub F k)
    split <;> omega
  have a := sum_le_sum b
  rw [sum_add_distrib,sum_const,t.six,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at a
  have r := private_incidence F
  rw [(t.covered h cov).2] at r
  omega
theorem seven_fixed_injection (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (t : Triad A S T F)
    (partners : ∀ l ∈ F, (users A S l).card = 7 →
      ∃ m ∈ F, users A S l = A \ (F.erase m).biUnion id) :
    (F.filter fun l => (users A S l).card = 7).card ≤
      (F.filter fun m => (privateNodes F m).card = 4).card := by
  let Z := F.filter fun l => (users A S l).card = 7
  let P := F.filter fun m => (privateNodes F m).card = 4
  have choose_partner (l) (hl : l ∈ Z) : ∃ m ∈ F, users A S l = A \ (F.erase m).biUnion id :=
    partners l (mem_filter.mp hl).1 (mem_filter.mp hl).2
  choose! f hf eq using choose_partner
  have map : Set.MapsTo f (↑Z) (↑P) := by
    intro k hk
    exact mem_filter.mpr ⟨hf k hk,partner_four_private h cov t (mem_filter.mp hk).2 (eq k hk)⟩
  have inj : Set.InjOn f (↑Z) := by
    intro k hk j hj e
    by_contra ne
    have same : users A S k = users A S j := by rw [eq k hk,eq j hj,e]
    have joint := joint_dichotomy h c S cov (t.lines cov k (mem_filter.mp hk).1)
      (t.lines cov j (mem_filter.mp hj).1) ne
    have n : (users A S k ∩ users A S j).card = 7 := by
      rw [same,inter_self]
      exact (mem_filter.mp hj).2
    rcases joint with b | ⟨b,_⟩ <;> omega
  exact card_le_card_of_injOn f map inj
theorem seven_fixed_bound (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (t : Triad A S T F)
    (partners : ∀ l ∈ F, (users A S l).card = 7 →
      ∃ m ∈ F, users A S l = A \ (F.erase m).biUnion id) :
    (F.filter fun l => (users A S l).card = 7).card ≤ 3 := by
  exact (seven_fixed_injection h c cov t partners).trans (private_bound h c cov t)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {x : Point}
  {F : Finset (Finset Point)} {l : Finset Point}
theorem six_union_capacity (h : IsGC 7 A) (size : F.card = 6)
    (lines : ∀ k ∈ F, IsLine A k) : (F.biUnion id).card ≤ 33 := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e : F.biUnion id = F.biUnion (fun t => lineSet A (u t)) := by
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a := union_capacity h F u (fun t ht => (hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega
theorem IsCover.erase_bound (h : IsGC 7 A) (hx : x ∈ A) (hs : IsCover A x F)
    (hl : l ∈ F) :
    ((F.erase l).biUnion id).card ≤ 33 ∧ 35 ≤ l.card + ((F.erase l).biUnion id).card := by
  have e : F.biUnion id = l ∪ (F.erase l).biUnion id := by
    conv_lhs => rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b := card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk => hs.2.1 k (mem_erase.mp hk).2),b⟩
theorem IsCover.line_lower (h : IsGC 7 A) (hx : x ∈ A) (hs : IsCover A x F)
    (hl : l ∈ F) : 2 ≤ l.card := by
  obtain ⟨u,v⟩ := IsCover.erase_bound h hx hs hl
  omega
theorem triad_of_maximal_six (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (size : F.card = 6) (lines : ∀ k ∈ F, IsLine A k ∧ k.Nonempty)
    (rich : (F.biUnion id).card = 33) : Triad A S (A \ F.biUnion id) F := by
  have sub : F.biUnion id ⊆ A := by
    intro p hp
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp hp
    exact (lines k hk).1.sub pk
  have three : (A \ F.biUnion id).card = 3 := by rw [card_sdiff_of_subset sub,h.1,rich]
  refine ⟨sdiff_subset,three,size,?_⟩
  exact maximal_users_general h cov (by omega : F.card ≤ 7) lines (by rw [size,three])
theorem two_point_triad (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hx : x ∈ A) (hl : l ∈ S x) (two : l.card = 2) :
    ∃ T, x ∈ T ∧ Triad A S T ((S x).erase l) := by
  have hs := cov x hx
  let D := (S x).erase l
  have sub : D ⊆ S x := erase_subset _ _
  have size : D.card = 6 := by unfold D; rw [card_erase_of_mem hl,hs.1]
  have lines : ∀ k ∈ D, IsLine A k ∧ k.Nonempty := by
    intro k hk
    have low := IsCover.line_lower h hx hs (sub hk)
    exact ⟨hs.2.1 k (sub hk),card_pos.mp (by omega)⟩
  have rich : (D.biUnion id).card = 33 := by
    obtain ⟨u,v⟩ := IsCover.erase_bound h hx hs hl
    unfold D
    omega
  refine ⟨A \ D.biUnion id,mem_sdiff.mpr ⟨hx,?_⟩,triad_of_maximal_six h cov size lines rich⟩
  intro hit
  obtain ⟨k,hk,xk⟩ := mem_biUnion.mp hit
  have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨k,sub hk,xk⟩
  rw [hs.2.2] at bad
  exact notMem_erase _ _ bad
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A T : Finset Point} {F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
def fee (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) : ℕ :=
  if l.card = 3 then 84 else if l.card = 4 then 98 else if l.card = 5 then 136
  else if l.card = 6 then if (users A S l).card = 7 then 120 else 140 else 0
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem carrier_totals {X : Finset Point} (h : IsGC 7 X) (cap : Capped X 6)
    {C : Finset (Finset (Finset Point))} (fam : ∀ D ∈ C, CarrierFamily X D) :
    (C.biUnion id).card = 5*C.card ∧
    (X \ C.biUnion (fun D => X \ D.biUnion id)).card + 6*C.card = 36 := by
  have dis : (C : Set (Finset (Finset Point))).PairwiseDisjoint id :=
    fun {_} hd {_} he ne => (carrier_pair h cap (fam _ hd) (fam _ he) ne).1
  have off : (C : Set (Finset (Finset Point))).PairwiseDisjoint
      (fun D => X \ D.biUnion id) :=
    fun {_} hd {_} he ne => (carrier_pair h cap (fam _ hd) (fam _ he) ne).2.1
  constructor
  · rw [card_biUnion dis]
    simp only [id_eq]
    rw [sum_congr rfl (fun D hd => (fam D hd).1),sum_const,
        smul_eq_mul,mul_comm]
  · have six (D) (hd : D ∈ C) : (X \ D.biUnion id).card = 6 := by
      rw [card_sdiff_of_subset (fam D hd).sub,h.1,(fam D hd).2.2]
    have sub : C.biUnion (fun D => X \ D.biUnion id) ⊆ X := by
      intro x hx
      obtain ⟨D,_,xh⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp xh).1
    have b := card_le_card sub
    rw [card_sdiff_of_subset sub,card_biUnion off,sum_congr rfl six,sum_const,
        smul_eq_mul,mul_comm 6]
    rw [card_biUnion off,sum_congr rfl six,sum_const,smul_eq_mul] at b
    have count : X.card = 36 := h.1
    omega
theorem at_most_five_collections {X : Finset Point} (h : IsGC 7 X) (cap : Capped X 6)
    {C : Finset (Finset (Finset Point))} (fam : ∀ D ∈ C, CarrierFamily X D)
    {L : Finset (Finset Point)} (all : ∀ l, IsLine X l → l.card = 6 → l ∈ L)
    (limit : L.card ≤ 25) : C.card ≤ 5 := by
  have sub : C.biUnion id ⊆ L := by
    intro l hl
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
    exact all l ((fam D hd).2.1 l ld).1 ((fam D hd).2.1 l ld).2
  have a := card_le_card sub
  rw [(carrier_totals h cap fam).1] at a
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A T : Finset Point} {S : Point → Finset (Finset Point)}
  {F D : Finset (Finset Point)}
theorem Triad.internal (t : Triad A S T F)
    (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : CarrierFamily A D) {x : Point} (hx : x ∈ T) (xb : x ∈ A \ D.biUnion id) :
    T ⊆ A \ D.biUnion id ∧ D ⊆ F := by
  have use := maximal_users h cov fam.1 fam.2.1 fam.2.2
  have size := card_le_card (union_subset (t.fixed x hx) (use x xb))
  rw [(cov x (t.sub hx)).1] at size
  have tally := card_union_add_card_inter F D
  rw [t.six,fam.1] at tally
  have sub : T ⊆ A \ D.biUnion id := by
    intro y hy
    refine mem_sdiff.mpr ⟨t.sub hy,?_⟩
    intro hit
    have ub := (five_lines_usage h c S cov fam.1 fam.2.1 fam.2.2).2.1 y hit
    have inc : F ∩ D ⊆ S y ∩ D := fun _ hl =>
      mem_inter.mpr ⟨t.fixed y hy (mem_inter.mp hl).1,(mem_inter.mp hl).2⟩
    have le := card_le_card inc
    omega
  refine ⟨sub,?_⟩
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < T.card by rw [t.three]; decide)
  rw [← t.inter cov hu hv ne]
  exact subset_inter (use u (sub hu)) (use v (sub hv))
theorem Triad.carrier_cases (t : Triad A S T F)
    (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : CarrierFamily A D) :
    (T ⊆ D.biUnion id ∧ Disjoint F D) ∨ (T ⊆ A \ D.biUnion id ∧ D ⊆ F) := by
  by_cases sub : T ⊆ D.biUnion id
  · left
    refine ⟨sub,?_⟩
    rw [Finset.disjoint_left]
    intro l lf ld
    have ub := (five_lines_usage h c S cov fam.1 fam.2.1 fam.2.2).1 l ld
    have inc : T ⊆ users A S l ∩ D.biUnion id := fun x hx => mem_inter.mpr
      ⟨mem_filter.mpr ⟨t.sub hx,t.fixed x hx lf⟩,sub hx⟩
    have b := (card_le_card inc).trans ub
    rw [t.three] at b
    omega
  obtain ⟨x,hx,xb⟩ := not_subset.mp sub
  exact Or.inr (t.internal h c cov fam hx (mem_sdiff.mpr ⟨t.sub hx,xb⟩))
theorem Triad.external_of_member (t : Triad A S T F)
    (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    {x : Point} (hx : x ∈ T) (ex : ∀ D, CarrierFamily A D → x ∈ D.biUnion id) :
    External A T := by
  intro D fam
  rcases t.carrier_cases h c cov fam with ⟨sub,_⟩ | ⟨sub,_⟩
  · exact sub
  · exact ((mem_sdiff.mp (sub hx)).2 (ex D fam)).elim
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A : Finset Point} {S : Point → Finset (Finset Point)}
    {C : Finset (Finset (Finset Point))}
def paid (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) (l : Finset Point) :=
  if l ∈ C.biUnion id then 0 else
  if l.card = 3 ∧ 2 ≤ (users A S l).card then 28 else fee A S l
def exterior (A : Finset Point) (C : Finset (Finset (Finset Point))) :=
  A \ C.biUnion (fun D => A \ D.biUnion id)
theorem paid_cap (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ x ∈ A, IsCover A x (S x))
    (fam : ∀ D ∈ C, CarrierFamily A D) {l : Finset Point} (hl : IsLine A l) :
    (users A S l).card * paid A S C l + (if l ∈ C.biUnion id then 840 else 0)
      ≤ 42 * cost l := by
  by_cases yes : l ∈ C.biUnion id
  · obtain ⟨D,hd,ld⟩ := mem_biUnion.mp yes
    have sz := ((fam D hd).2.1 l ld).2
    norm_num [paid,yes,cost,sz]
  have lim := hl.le c
  obtain ⟨six,five,four,_⟩ := sharp_users h c S cov hl
  simp only [paid,if_neg yes,add_zero]
  unfold fee cost
  interval_cases l.card <;> norm_num <;> (try split) <;> omega
theorem total_paid (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ x ∈ A, IsCover A x (S x))
    (fam : ∀ D ∈ C, CarrierFamily A D)
    (budget : ∑ l ∈ traces A, cost l ≤ 623) :
    (∑ x ∈ A, ∑ l ∈ S x, paid A S C l) + 4200*C.card ≤ 26166 := by
  have s := sum_le_sum (s := traces A) fun l hl => paid_cap h c cov fam (trace_mem.mp hl)
  rw [sum_add_distrib,use_sum cov,← sum_filter,sum_const,smul_eq_mul,← mul_sum] at s
  have e : (traces A).filter (fun l => l ∈ C.biUnion id) = C.biUnion id := by
    ext l
    rw [mem_filter, trace_mem]
    refine ⟨And.right,fun hl => ⟨?_,hl⟩⟩
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
    exact ((fam D hd).2.1 _ ld).1
  rw [e,(carrier_totals h c fam).1] at s
  omega
theorem exterior_sub (D) (hd : D ∈ C) : exterior A C ⊆ D.biUnion id := by
  intro x hx
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  by_contra no
  exact hn (mem_biUnion.mpr ⟨D,hd,mem_sdiff.mpr ⟨ha,no⟩⟩)
theorem fee_without_two (h : IsGC 7 A) (c : Capped A 6)
    {x : Point} (hx : x ∈ A) {F : Finset (Finset Point)} (hs : IsCover A x F)
    (nt : ∀ l ∈ F, l.card ≠ 2) (S : Point → Finset (Finset Point)) :
    760 ≤ ∑ l ∈ F, fee A S l := by
  have p (l) (hl : l ∈ F) :
      12*l.card + 48 + 2*(l.card%3) ≤ fee A S l := by
    have lo := IsCover.line_lower h hx hs hl
    have hi := (hs.2.1 _ hl).le c
    have ne := nt l hl
    unfold fee
    split_ifs <;> omega
  have a := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hs.1,← mul_sum,← mul_sum] at a
  have eq : ∑ l ∈ F, l.card = 3*(∑ l ∈ F, l.card/3) + ∑ l ∈ F, l.card%3 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun l _ => by omega
  have z := card_biUnion_le (s := F) (t := id)
  rw [hs.2.2,card_erase_of_mem hx,h.1] at z
  change 36-1 ≤ ∑ l ∈ F, l.card at z
  omega
theorem exterior_price (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ x ∈ A, IsCover A x (S x))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D)
    {x} (hx : x ∈ exterior A C) {l} (hl : l ∈ S x) :
    fee A S l = paid A S C l + (if l ∈ C.biUnion id then 120 else 0) := by
  have xa := (mem_sdiff.mp hx).1
  have line := (cov x xa).2.1 _ hl
  have xu : x ∈ users A S l := mem_filter.mpr ⟨xa,hl⟩
  by_cases yes : l ∈ C.biUnion id
  · obtain ⟨D,hd,ld⟩ := mem_biUnion.mp yes
    have d := (all D).mp hd
    have sz := (d.2.1 l ld).2
    have big : insert x (A \ D.biUnion id) ⊆ users A S l := by
      refine insert_subset xu ?_
      intro y hy
      exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,maximal_users h cov d.1 d.2.1 d.2.2 y hy ld⟩
    have off : x ∉ A \ D.biUnion id := fun m => (mem_sdiff.mp m).2 (exterior_sub D hd hx)
    have lo := card_le_card big
    rw [card_insert_of_notMem off,card_sdiff_of_subset d.sub,h.1,d.2.2] at lo
    have up := (sharp_users h c S cov line).1 sz.le
    have seven : (users A S l).card = 7 := by omega
    norm_num [paid,fee,sz,yes,seven]
  have no : ¬ (l.card = 3 ∧ 2 ≤ (users A S l).card) := by
    rintro ⟨size,two⟩
    obtain ⟨_,D,n,ls,r,_,fix⟩ := sharp_three h c S cov line size.le two
    have hit := exterior_sub D ((all D).mpr ⟨n,ls,r⟩) hx
    obtain ⟨k,hk,xk⟩ := mem_biUnion.mp hit
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨k,fix x xu hk,xk⟩
    rw [(cov x xa).2.2] at bad
    exact notMem_erase _ _ bad
  simp only [paid,if_neg yes,if_neg no,add_zero]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A T : Finset Point} {F : Finset (Finset Point)}
    {S : Point → Finset (Finset Point)}
theorem external_fixed_size (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (t : Triad A S T F) (ext : External A T)
    (l : Finset Point) (hl : l ∈ F) : 4 ≤ l.card := by
  by_contra! small
  have sub : T ⊆ users A S l := fun x hx => mem_filter.mpr ⟨t.sub hx,t.fixed x hx hl⟩
  have u := card_le_card sub
  rw [t.three] at u
  obtain ⟨_,D,sz,ls,rich,_,common⟩ :=
    sharp_three h c S cov (t.lines cov l hl) (by omega) (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [t.three]; decide)
  obtain ⟨k,hk,xk⟩ := mem_biUnion.mp (ext D ⟨sz,ls,rich⟩ hx)
  have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨k,common x (sub hx) hk,xk⟩
  rw [(cov x (t.sub hx)).2.2] at bad
  exact notMem_erase _ _ bad
theorem triad_four_seven (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (t : Triad A S T F) (ext : External A T)
    {k : Finset Point} (hk : k ∈ F) (four : k.card = 4) :
    (F.filter fun l => (users A S l).card = 7).card ≤ 1 := by
  have inj := seven_fixed_injection h c cov t (external_partner h c cov t ext)
  refine inj.trans (card_le_one.mpr ?_)
  have only (m : Finset Point) (hm : m ∈ F.filter fun j => (privateNodes F j).card = 4) :
      m = k := by
    obtain ⟨mf,priv⟩ := mem_filter.mp hm
    by_contra ne
    let D := F.erase m
    have kd : k ∈ D := mem_erase.mpr ⟨Ne.symm ne,hk⟩
    have ds : D.card = 5 := by unfold D; rw [card_erase_of_mem mf,t.six]
    have sub : D.biUnion id ⊆ F.biUnion id := by
      intro x hx
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,xj⟩
    change (F.biUnion id \ D.biUnion id).card = 4 at priv
    rw [card_sdiff_of_subset sub,(t.covered h cov).2] at priv
    have b (j) (hj : j ∈ D) : j.card + (if j = k then 2 else 0) ≤ 6 := by
      have cap := (t.lines cov j (mem_erase.mp hj).2).le c
      split
      · subst j; omega
      · exact cap
    have ub := sum_le_sum b
    rw [sum_add_distrib,sum_const,smul_eq_mul,ds] at ub
    simp only [sum_ite_eq',if_pos kd] at ub
    have hit : (D.biUnion id).card ≤ ∑ j ∈ D, j.card := card_biUnion_le
    omega
  exact fun i hi j hj => (only i hi).trans (only j hj).symm
theorem triad_fee762 (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (t : Triad A S T F) (ext : External A T) :
    762 ≤ ∑ l ∈ F, fee A S l := by
  have lim (l) (hl : l ∈ F) := (t.lines cov l hl).le c
  have small : (F.filter fun l => l.card = 4).card ≤ 1 := by
    have p (l) (hl : l ∈ F) : l.card + (if l.card = 4 then 2 else 0) ≤ 6 := by
      have := lim l hl
      split <;> omega
    have s := sum_le_sum p
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,t.six] at s
    have z : (F.biUnion id).card ≤ ∑ l ∈ F, l.card := card_biUnion_le
    rw [(t.covered h cov).2] at z
    omega
  have p (l) (hl : l ∈ F) :
      136 ≤ fee A S l + (if (users A S l).card = 7 then 16 else 0) +
      (if l.card = 4 then 38 else 0) := by
    have hi := lim l hl
    have lo := external_fixed_size h c cov t ext l hl
    unfold fee
    split_ifs <;> omega
  have a := sum_le_sum p
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,t.six] at a
  by_cases pos : 0 < (F.filter fun l => l.card = 4).card
  · obtain ⟨k,hk⟩ := card_pos.mp pos
    have b := triad_four_seven h c cov t ext (mem_filter.mp hk).1 (mem_filter.mp hk).2
    omega
  have b := seven_fixed_bound h c cov t (external_partner h c cov t ext)
  omega
theorem triad_fee760 (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ x ∈ A, IsCover A x (S x)) (t : Triad A S T F) (ext : External A T) :
    760 ≤ ∑ l ∈ F, fee A S l :=
  le_trans (by decide : 760 ≤ 762) (triad_fee762 h c cov t ext)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem rect_product {A : Finset Point} {F : Finset (Finset Point)}
    (lines : ∀ l ∈ F, IsLine A l) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ F.card ∧
        ∀ p ∈ A, valAt p f = 0 ↔ p ∈ F.biUnion id := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  refine ⟨∏ t ∈ F, form (u t),
    prod_ne_zero_iff.mpr (fun t ht => form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := F) (fun t _ => form_degree (u t)))
  intro p hp
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨t,ht,z⟩
    refine ⟨t,ht,?_⟩
    change p ∈ t
    rw [(hu t (lines t ht)).2]
    exact mem_filter.mpr ⟨hp,(form_through _ _).mp z⟩
  · rintro ⟨t,ht,z⟩
    change p ∈ t at z
    rw [(hu t (lines t ht)).2] at z
    exact ⟨t,ht,(form_through _ _).mpr (mem_filter.mp z).2⟩
private def rect_lin {Z : Finset Point} (F G : Curve)
    (f : F.totalDegree ≤ 4) (g : G.totalDegree ≤ 5)
    (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 1) →ₗ[ℝ] ↥(I Z 6) where
  toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]
def RectSep (Z : Finset Point) (x : Point) : Prop :=
  ∃ q : DSpace 6, valAt x q.val = 1 ∧ ∀ y ∈ Z, y ≠ x → valAt y q.val = 0
theorem rect_rank {A Z : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : CarrierFamily A D) (e : CarrierFamily A E)
    (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l : Finset Point} (ld : l ∈ D)
    (zd : Z ⊆ (D.erase l).biUnion id) (ze : Z ⊆ E.biUnion id)
    (all : ∀ x ∈ Z, RectSep Z x) : Z.card ≤ 19 := by
  obtain ⟨F,nf,df,ef⟩ := rect_product (A := A) (F := D.erase l)
    (fun t ht => (d.2.1 t (mem_erase.mp ht).2).1)
  obtain ⟨G,ng,dg,eg⟩ := rect_product (A := A) (F := E) (fun t ht => (e.2.1 t ht).1)
  rw [card_erase_of_mem ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp : p ∈ Z) := (ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp : p ∈ Z) := (eg p (e.sub (ze hp))).mpr (ze hp)
  let M := rect_lin F G df dg fz gz
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z : F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z : ↥(I Z 6) => z.val.val) eq
    obtain ⟨T,nt,dt,et⟩ := rect_product (A := A) (F := D) (fun t ht => (d.2.1 t ht).1)
    rw [d.1] at dt
    have zq : T*q.1.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd : p ∈ D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe : p ∈ E.biUnion id := by
        by_contra pn
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
      have nz : valAt p F ≠ 0 := by
        intro pf
        obtain ⟨t,ht,pt⟩ := mem_biUnion.mp ((ef p hp).mp pf)
        exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
      have zz := congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a := (mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur : Function.Surjective (samples Z 6) := by
    have sep : ∀ x : ↥Z, ∃ q : DSpace 6, ∀ y : ↥Z,
        samples Z 6 q y = if y = x then 1 else 0 := by
      intro x
      obtain ⟨q,val,zero⟩ := all x.val x.property
      refine ⟨q,?_⟩
      intro y
      split_ifs with eq
      · subst y;exact val
      · exact zero y.val y.property (fun e => eq (Subtype.ext e))
    choose q hq using sep
    intro f
    refine ⟨∑ x : ↥Z, f x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 6)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem rect_disjoint {A : Finset Point} {D : Finset (Finset Point)}
    (d : CarrierFamily A D) (t : Finset Point) (ht : t ∈ D) :
    Disjoint t ((D.erase t).biUnion id) := by
  have u : D.biUnion id = t ∪ (D.erase t).biUnion id := by
    conv_lhs => rw [← insert_erase ht]
    rw [biUnion_insert]
    rfl
  have m := card_union_add_card_inter t ((D.erase t).biUnion id)
  rw [←u,d.2.2,(d.2.1 t ht).2] at m
  have b : ((D.erase t).biUnion id).card ≤ 24 := by
    refine card_biUnion_le.trans ?_
    change (∑ i ∈ D.erase t, i.card) ≤ 24
    rw [sum_congr rfl (g := fun _ => 6) (fun i hi => (d.2.1 i (mem_erase.mp hi).2).2),
      sum_const,smul_eq_mul,card_erase_of_mem ht,d.1]
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
theorem rect_transfer {A Z : Finset Point} {D E R C : Finset (Finset Point)}
    (d : CarrierFamily A D) (e : CarrierFamily A E)
    (se : Disjoint D E) (rd : R ⊆ D) (ce : C ⊆ E)
    (count : R.card+C.card = 9) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
    {x y : Point} (hx : x ∈ Z) (hy : y ∈ Z) (sx : RectSep Z x)
    {r : Finset Point} (hr : r ∈ R) (xr : x ∈ r) (yr : y ∈ r) : RectSep Z y := by
  by_cases xy : x = y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (zc hx)
  obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (zc hy)
  change x ∈ b at xb
  change y ∈ c at yc
  have uniq (t) (ht : t ∈ C) : (r ∩ t).card ≤ 1 :=
    (d.2.1 r (rd hr)).1.overlap (e.2.1 t (ce ht)).1
      (fun eq => disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc : c ≠ b := by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let T := R.erase r ∪ (C.erase b).erase c
  have bound : T.card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb]
    have h1 := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2 := card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
    rw [card_erase_of_mem hb] at h2
    omega
  have lines (t) (ht : t ∈ T) : IsLine A t := by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mem_erase.mp a).2)).1
    · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2)).1
  obtain ⟨q,_,dq,eq⟩ := rect_product lines
  have az : Z ⊆ A := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
    exact (d.2.1 t (rd ht)).1.sub pt
  have nz : valAt y q ≠ 0 := by
    intro yy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · obtain ⟨ne,rt⟩ := mem_erase.mp a
      exact disjoint_left.mp (rect_disjoint d r (rd hr)) yr
        (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,rd rt⟩,yt⟩)
    · obtain ⟨ne,ct⟩ := mem_erase.mp a
      exact disjoint_left.mp (rect_disjoint e c (ce hc)) yc
        (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ce (mem_erase.mp ct).2⟩,yt⟩)
  have zeros (p) (hp : p ∈ Z) (px : p ≠ x) (py : p ≠ y) : valAt p q = 0 := by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
    by_cases ne : t ≠ r
    · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
    have eqtr : t = r := not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (zc hp)
    have nb : v ≠ b := by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
        x (mem_inter.mpr ⟨xr,xb⟩))
    have nc : v ≠ c := by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
  obtain ⟨p,px,others⟩ := sx
  let z : DSpace 6 := ⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
  refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
  · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 1
    rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ nz]
  · intro t ht ne
    change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 0
    rw [map_smul,map_sub,map_smul]
    by_cases tx : t = x
    · subst t; simp [px]
    rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]
theorem rect_nonempty {A : Finset Point} {D E R : Finset (Finset Point)}
    (d : CarrierFamily A D) (e : CarrierFamily A E) (se : Disjoint D E)
    (rd : R ⊆ D) (n : R.card = 4)
    (size : 20 ≤ (R.biUnion id ∩ E.biUnion id).card)
    {r t : Finset Point} (hr : r ∈ R) (ht : t ∈ E) : (r ∩ t).Nonempty := by
  by_contra empty
  let V := (R ×ˢ E).erase (r,t)
  let funs := fun z : Finset Point × Finset Point => z.1 ∩ z.2
  have sub : R.biUnion id ∩ E.biUnion id ⊆ V.biUnion funs := by
    intro p hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (mem_inter.mp hp).1
    obtain ⟨b,hb,pb⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have ne : (a,b) ≠ (r,t) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact empty ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mem_inter.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp : p ∈ V) : (funs p).card ≤ 1 := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_erase.mp hp).2
    exact (d.2.1 _ (rd a)).1.overlap (e.2.1 _ b).1
      (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ b))
  have b := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s := V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at b
  unfold V at b
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product,n,e.1] at b
  omega
theorem exceptional_carrier {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {D E : Finset (Finset Point)} (d : CarrierFamily A D) (e : CarrierFamily A E)
    (ne : D ≠ E) {l : Finset Point} (ld : l ∈ D)
    (small : (l ∩ E.biUnion id).card ≤ 4)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {x : Point} (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id) : l ∉ S x := by
  intro use
  obtain ⟨se,apart,grid⟩ := carrier_pair h c d e ne
  let R := D.erase l
  let Z := R.biUnion id ∩ E.biUnion id
  have n : R.card = 4 := by unfold R;rw [card_erase_of_mem ld,d.1]
  have rd : R ⊆ D := erase_subset ..
  have cnt : R.card + E.card = 9 := by rw [n,e.1]
  have union : D.biUnion id = l ∪ R.biUnion id := by
    conv_lhs => rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have size : 20 ≤ Z.card := by
    rw [union,union_inter_distrib_right] at grid
    have gg := card_union_le (l ∩ E.biUnion id) Z
    change (l ∩ E.biUnion id ∪ Z).card = 24 at grid
    omega
  have xa := d.sub xd
  have xl : x ∉ l := by
    intro px
    have b : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,use,px⟩
    rw [(cov x xa).2.2] at b
    exact notMem_erase _ _ b
  rw [union] at xd
  have xr : x ∈ R.biUnion id := (mem_union.mp xd).resolve_left xl
  have xz : x ∈ Z := mem_inter.mpr ⟨xr,xe⟩
  have sx : RectSep Z x := by
    have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
    choose! u hu using ea
    have line (t) (ht : IsLine A t) := (hu t ht).2
    have hx : x ∈ users A S l := mem_filter.mpr ⟨xa,use⟩
    obtain ⟨dq,nq,zq⟩ := residual_separator cov line hx
    let q := residualProduct S l u x
    have nz : valAt x q ≠ 0 := nq
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have avoid : t ∉ l := fun tl => disjoint_left.mp (rect_disjoint d l ld) tl
        (mem_inter.mp ht).1
      have z : valAt t q = 0 := zq t (e.sub (mem_inter.mp ht).2) avoid neq
      change valAt t ((valAt x q)⁻¹ • q) = 0
      rw [map_smul,z,smul_zero]
  have zr : Z ⊆ R.biUnion id := inter_subset_left
  have ze : Z ⊆ E.biUnion id := inter_subset_right
  have all : ∀ y ∈ Z, RectSep Z y := by
    intro y hy
    obtain ⟨r,hr,rx⟩ := mem_biUnion.mp xr
    obtain ⟨t,ht,ty⟩ := mem_biUnion.mp (ze hy)
    obtain ⟨p,hp⟩ := rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩ := mem_inter.mp hp
    have pz : p ∈ Z := mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
    have sp := rect_transfer d e se rd Subset.rfl cnt zr ze xz pz sx hr rx pr
    exact rect_transfer e d se.symm Subset.rfl rd (by rw [add_comm];exact cnt)
      ze zr pz hy sp ht pt ty
  have bound := rect_rank h d e apart ld zr ze all
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem rect_contacts {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {D E : Finset (Finset Point)} (d : CarrierFamily A D) (e : CarrierFamily A E)
    (ne : D ≠ E) :
    ∃ l ∈ D, (l ∩ E.biUnion id).card = 4 ∧
      ∀ t ∈ D.erase l, (t ∩ E.biUnion id).card = 5 := by
  obtain ⟨se,_,grid⟩ := carrier_pair h c d e ne
  let f := fun t : Finset Point => (t ∩ E.biUnion id).card
  have cost (t) (ht : t ∈ D) : f t ≤ 5 := by
    unfold f
    rw [inter_biUnion]
    refine card_biUnion_le.trans ?_
    have a (v) (hv : v ∈ E) : (t ∩ id v).card ≤ 1 :=
      (d.2.1 t ht).1.overlap (e.2.1 v hv).1 (fun eq => disjoint_left.mp se ht (eq.symm ▸ hv))
    have b := sum_le_sum (s := E) a
    rw [sum_const,smul_eq_mul,mul_one,e.1] at b
    exact b
  have total : ∑ t ∈ D, f t = 24 := by
    rw [biUnion_inter] at grid
    have pair : Set.PairwiseDisjoint (↑D) (fun t => id t ∩ E.biUnion id) := by
      intro t ht v hv neq
      change Disjoint (t ∩ E.biUnion id) (v ∩ E.biUnion id)
      rw [Finset.disjoint_left]
      intro p pt pv
      exact Finset.disjoint_left.mp (rect_disjoint d t ht) (mem_inter.mp pt).1
        (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨Ne.symm neq,hv⟩,(mem_inter.mp pv).1⟩)
    rw [card_biUnion pair] at grid
    exact grid
  have ex : ∃ l ∈ D, f l < 5 := by
    by_contra! bad
    have b := sum_le_sum (s := D) bad
    rw [sum_const,smul_eq_mul,d.1,total] at b
    omega
  obtain ⟨l,hl,lo⟩ := ex
  have n : (D.erase l).card = 4 := by rw [card_erase_of_mem hl,d.1]
  have residue := sum_erase_add _ f hl
  rw [total] at residue
  have upper (t) (ht : t ∈ D.erase l) : f t ≤ 5 := cost t (mem_erase.mp ht).2
  have bound := sum_le_sum (s := D.erase l) upper
  rw [sum_const,smul_eq_mul,n] at bound
  refine ⟨l,hl,show f l = 4 by omega,?_⟩
  intro t ht
  change f t = 5
  by_contra wrong
  have strict := sum_lt_sum (s := D.erase l) upper ⟨t,ht,lt_of_le_of_ne (upper t ht) wrong⟩
  rw [sum_const,smul_eq_mul,n] at strict
  omega
theorem rect_usage {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {D E : Finset (Finset Point)} (d : CarrierFamily A D) (e : CarrierFamily A E)
    (ne : D ≠ E) {U : Finset Point} (ud : U ⊆ D.biUnion id) (ue : U ⊆ E.biUnion id) :
    (∑ x ∈ U, (S x ∩ D).card) ≤ 4 := by
  obtain ⟨l,hl,small,_⟩ := rect_contacts h c d e ne
  have no (x) (hx : x ∈ U) : l ∉ S x :=
    exceptional_carrier h c d e ne hl small.le cov (ud hx) (ue hx)
  have drop (x) (hx : x ∈ U) : S x ∩ D = (D.erase l).filter (fun t => t ∈ S x) := by
    ext t
    simp only [mem_inter,mem_filter,mem_erase]
    exact ⟨fun a => ⟨⟨fun eq => no x hx (eq ▸ a.1),a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
  have cap := (five_lines_usage h c S cov d.1 d.2.1 d.2.2).1
  have lines (t) (ht : t ∈ D.erase l) : (U.filter (fun x => t ∈ S x)).card ≤ 1 := by
    refine (card_le_card ?_).trans (cap t (mem_erase.mp ht).2)
    intro x hx
    obtain ⟨xu,sx⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨d.sub (ud xu),sx⟩,ud xu⟩
  calc
    ∑ x ∈ U, (S x ∩ D).card = ∑ x ∈ U, ∑ t ∈ D.erase l, if t ∈ S x then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [drop x hx,← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = ∑ t ∈ D.erase l, (U.filter (fun x => t ∈ S x)).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ ≤ ∑ _t ∈ D.erase l, 1 := sum_le_sum lines
    _ = 4 := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hl,d.1]
theorem rect_total_usage {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {F : Finset (Finset (Finset Point))} (fam : ∀ D ∈ F, CarrierFamily A D)
    (many : 2 ≤ F.card) {U : Finset Point} (sub : ∀ D ∈ F, U ⊆ D.biUnion id) :
    (∑ x ∈ U, (S x ∩ F.biUnion id).card) ≤ 4*F.card := by
  have bd (D) (hd : D ∈ F) : (∑ x ∈ U, (S x ∩ D).card) ≤ 4 := by
    have pos : 0 < (F.erase D).card := by rw [card_erase_of_mem hd];omega
    obtain ⟨E,he⟩ := card_pos.mp pos
    obtain ⟨ne,he⟩ := mem_erase.mp he
    exact rect_usage h c cov (fam D hd) (fam E he) (Ne.symm ne) (sub D hd) (sub E he)
  calc
    ∑ x ∈ U, (S x ∩ F.biUnion id).card ≤ ∑ x ∈ U, ∑ D ∈ F, (S x ∩ D).card := by
      apply sum_le_sum
      intro x _
      rw [inter_biUnion]
      exact card_biUnion_le
    _ = ∑ D ∈ F, ∑ x ∈ U, (S x ∩ D).card := sum_comm
    _ ≤ ∑ _D ∈ F, 4 := sum_le_sum bd
    _ = 4*F.card := by rw [sum_const,smul_eq_mul,mul_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
section
variable {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {D E : Finset (Finset Point)} (d : CarrierFamily A D) (e : CarrierFamily A E)
    (ne : D ≠ E)
private theorem rect_split (d : CarrierFamily A D) {l : Finset Point} (hl : l ∈ D)
    (B : Finset Point) : (l ∩ (A \ B)).card + (l ∩ B).card = 6 := by
  have eq : l ∩ (A \ B) = l \ B := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,(d.2.1 l hl).1.sub q.1,q.2⟩⟩
  rw [eq,card_sdiff_add_card_inter,(d.2.1 l hl).2]
include h c d e ne
theorem rect_cross_le_two {l : Finset Point} (hl : l ∈ D) :
    (l ∩ (A \ E.biUnion id)).card ≤ 2 := by
  obtain ⟨t,_,ht,other⟩ := rect_contacts h c d e ne
  have count := rect_split d hl (E.biUnion id)
  by_cases eq : l = t
  · subst l; omega
  have := other l (mem_erase.mpr ⟨eq,hl⟩)
  omega
theorem rect_side_not_carrier {l : Finset Point}
    (big : 3 ≤ (l ∩ (A \ E.biUnion id)).card) : l ∉ D := by
  intro hl
  have := rect_cross_le_two h c d e ne hl
  omega
variable {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
include cov
theorem rect_blank_profile :
    ∃ l ∈ D, (l ∩ (A \ E.biUnion id)).card = 2 ∧
      (∀ t ∈ D.erase l, (t ∩ (A \ E.biUnion id)).card = 1) ∧
      ∀ x ∈ D.biUnion id ∩ E.biUnion id, l ∉ S x := by
  obtain ⟨l,hl,small,others⟩ := rect_contacts h c d e ne
  refine ⟨l,hl,?_,?_,?_⟩
  · have := rect_split d hl (E.biUnion id)
    omega
  · intro t ht
    have split := rect_split d (mem_erase.mp ht).2 (E.biUnion id)
    have := others t ht
    omega
  intro x hx
  exact exceptional_carrier h c d e ne hl small.le cov
    (mem_inter.mp hx).1 (mem_inter.mp hx).2
end
theorem rect_total_weak {A : Finset Point} (h : IsGC 7 A) (c : Capped A 6)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {F : Finset (Finset (Finset Point))} (fam : ∀ D ∈ F, CarrierFamily A D)
    {U : Finset Point} (sub : ∀ D ∈ F, U ⊆ D.biUnion id) :
    (∑ x ∈ U, (S x ∩ F.biUnion id).card) ≤ 5*F.card := by
  have bd (D) (hd : D ∈ F) : (∑ x ∈ U, (S x ∩ D).card) ≤ 5 := by
    have d := fam D hd
    have cap := (five_lines_usage h c S cov d.1 d.2.1 d.2.2).1
    have lines (t) (ht : t ∈ D) : (U.filter (fun x => t ∈ S x)).card ≤ 1 := by
      refine (card_le_card ?_).trans (cap t ht)
      intro x hx
      obtain ⟨xu,sx⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨d.sub (sub D hd xu),sx⟩,sub D hd xu⟩
    calc
      ∑ x ∈ U, (S x ∩ D).card = ∑ x ∈ U, ∑ t ∈ D, if t ∈ S x then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        have eq : S x ∩ D = D.filter (fun t => t ∈ S x) := by ext t; simp [and_comm]
        rw [eq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      _ = ∑ t ∈ D, (U.filter (fun x => t ∈ S x)).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      _ ≤ ∑ _t ∈ D, 1 := sum_le_sum lines
      _ = 5 := by rw [sum_const,smul_eq_mul,mul_one,d.1]
  calc
    ∑ x ∈ U, (S x ∩ F.biUnion id).card ≤ ∑ x ∈ U, ∑ D ∈ F, (S x ∩ D).card := by
      apply sum_le_sum
      intro x _
      rw [inter_biUnion]
      exact card_biUnion_le
    _ = ∑ D ∈ F, ∑ x ∈ U, (S x ∩ D).card := sum_comm
    _ ≤ ∑ _D ∈ F, 5 := sum_le_sum bd
    _ = 5*F.card := by rw [sum_const,smul_eq_mul,mul_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def smallSides (A : Finset Point) : Finset (Finset Point) :=
  A.powerset.filter fun L => IsLine A L ∧ L.card = 3
theorem mem_smallSides {A L : Finset Point} :
    L ∈ smallSides A ↔ IsLine A L ∧ L.card = 3 := by
  simp only [smallSides, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1.sub, h⟩⟩
def SmallCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card ≤ 2 ∧ (∀ L ∈ S, IsLine A L) ∧ S.biUnion id = A.erase x
theorem small_cover_exists {A : Finset Point} (h : IsGC 2 A) :
    ∃ S : Point → Finset (Finset Point), ∀ x ∈ A, SmallCover A x (S x) := by
  have ex : ∀ x ∈ A, ∃ T, SmallCover A x T := by
    intro x hx
    obtain ⟨L,g,c⟩ := h.2 x hx
    refine ⟨univ.image (fun i => lineSet A (L i)),card_image_le.trans (by simp),?_,?_⟩
    · intro T hT
      obtain ⟨i,_,rfl⟩ := mem_image.mp hT
      exact ⟨L i,g i,rfl⟩
    rw [image_biUnion]
    ext p
    simp only [id_eq,mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
    constructor
    · rintro ⟨i,hp,hi⟩
      exact ⟨(c p hp).mp ⟨i,hi⟩,hp⟩
    · rintro ⟨ne,hp⟩
      obtain ⟨i,hi⟩ := (c p hp).mpr ne
      exact ⟨i,hp,hi⟩
  choose! S hs using ex
  exact ⟨S,hs⟩
theorem small_cap {A : Finset Point} (h : IsGC 2 A) : Capped A 3 := by
  intro u hu
  have b := curve_capacity h (by decide : 1 ≤ 2) (form_ne_zero hu) (form_degree u)
  have sub : lineSet A u ⊆ A.filter (fun p => valAt p (form u) = 0) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(form_through _ _).mpr (mem_filter.mp hx).2⟩
  exact (card_le_card sub).trans (by omega)
theorem small_side_avoids {A : Finset Point} (h : IsGC 2 A) {x : Point} (hx : x ∈ A) :
    ∃ L ∈ smallSides A, x ∉ L := by
  obtain ⟨S,cov⟩ := small_cover_exists h
  obtain ⟨sz,lines,eq⟩ := cov x hx
  by_contra! bad
  have short (L : Finset Point) (hl : L ∈ S x) : L.card ≤ 2 := by
    have cap := (lines L hl).le (small_cap h)
    by_contra big
    have xl := bad L (mem_smallSides.mpr ⟨lines L hl,by omega⟩)
    have hit : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨L,hl,xl⟩
    rw [eq] at hit
    exact notMem_erase _ _ hit
  have b := (card_biUnion_le (s := S x) (t := id)).trans (sum_le_sum short)
  rw [eq,card_erase_of_mem hx,h.1,sum_const,smul_eq_mul] at b
  omega
theorem small_sides_meet {A L K : Finset Point} (h : IsGC 2 A)
    (hl : L ∈ smallSides A) (hk : K ∈ smallSides A) : (L ∩ K).Nonempty := by
  obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
  obtain ⟨kl,kc⟩ := mem_smallSides.mp hk
  have sub := union_subset ll.sub kl.sub
  by_contra empty
  have a := card_union_add_card_inter L K
  have zero := not_nonempty_iff_eq_empty.mp empty
  rw [zero,card_empty,lc,kc] at a
  have eq := eq_of_subset_of_card_le sub (by rw [h.1]; omega)
  obtain ⟨u,gu,el⟩ := ll
  obtain ⟨v,gv,ek⟩ := kl
  apply mul_ne_zero (form_ne_zero gu) (form_ne_zero gv)
  apply vanishing_zero h
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree u) (form_degree v))
  intro p hp
  rw [← eq,el,ek] at hp
  rw [map_mul]
  rcases mem_union.mp hp with l | k
  · exact mul_eq_zero_of_left ((form_through _ _).mpr (mem_filter.mp l).2) _
  · exact mul_eq_zero_of_right _ ((form_through _ _).mpr (mem_filter.mp k).2)
theorem small_side_users {A L : Finset Point} (hl : L ∈ smallSides A)
    {S : Point → Finset (Finset Point)} (cov : ∀ x ∈ A, SmallCover A x (S x)) :
    users A S L = A \ L := by
  obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
  ext x
  rw [users,mem_filter,mem_sdiff]
  refine and_congr_right fun hx => ?_
  obtain ⟨sz,lines,eq⟩ := cov x hx
  constructor
  · intro used xl
    have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨L,used,xl⟩
    rw [eq] at a
    exact notMem_erase _ _ a
  intro away
  by_contra missing
  have sub : L ⊆ (S x).biUnion (fun K => L ∩ K) := by
    intro y hy
    have a : y ∈ (S x).biUnion id := by
      rw [eq]
      exact mem_erase.mpr ⟨fun e => away (e ▸ hy),ll.sub hy⟩
    obtain ⟨K,hk,yk⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨K,hk,mem_inter.mpr ⟨hy,yk⟩⟩
  have b := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun K hk => ll.overlap (lines K hk) (fun e => missing (e.symm ▸ hk))))
  rw [sum_const,smul_eq_mul] at b
  omega
theorem small_side_user_count {A L : Finset Point} (h : IsGC 2 A)
    (hl : L ∈ smallSides A) {S : Point → Finset (Finset Point)}
    (cov : ∀ x ∈ A, SmallCover A x (S x)) : (users A S L).card = 3 := by
  obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
  rw [small_side_users hl cov,card_sdiff_of_subset ll.sub,h.1,lc]
theorem small_side_count {A : Finset Point} (h : IsGC 2 A) :
    3 ≤ (smallSides A).card ∧ (smallSides A).card ≤ 4 := by
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [h.1]; decide)
    obtain ⟨L,hl,_⟩ := small_side_avoids h hx
    obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨K,hk,yk⟩ := small_side_avoids h (ll.sub hy)
    obtain ⟨z,hz⟩ := small_sides_meet h hl hk
    obtain ⟨zl,zk⟩ := mem_inter.mp hz
    obtain ⟨M,hm,zm⟩ := small_side_avoids h (ll.sub zl)
    have lk : L ≠ K := fun e => yk (e ▸ hy)
    have lm : L ≠ M := fun e => zm (e ▸ zl)
    have km : K ≠ M := fun e => zm (e ▸ zk)
    have sub : ({L,K,M} : Finset _) ⊆ smallSides A :=
      insert_subset hl (insert_subset hk (singleton_subset_iff.mpr hm))
    simpa [lk,lm,km] using card_le_card sub
  obtain ⟨S,cov⟩ := small_cover_exists h
  have cnt (L : Finset Point) (hl : L ∈ smallSides A) : (users A S L).card = 3 :=
    small_side_user_count h hl cov
  have bound (x : Point) (hx : x ∈ A) :
      ((smallSides A).filter fun L => L ∈ S x).card ≤ 2 := by
    refine (card_le_card ?_).trans (cov x hx).1
    exact fun L hl => (mem_filter.mp hl).2
  have double : (∑ L ∈ smallSides A, (users A S L).card) =
      ∑ x ∈ A, ((smallSides A).filter fun L => L ∈ S x).card := by
    simp only [users,card_filter]
    rw [sum_comm]
  have b := double.trans_le (sum_le_sum bound)
  rw [sum_congr rfl cnt,sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.1] at b
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A : Finset Point} {D : Finset (Finset Point)}
theorem CarrierFamily.small_gc (d : CarrierFamily A D) (h : IsGC 7 A) :
    IsGC 2 (A \ D.biUnion id) := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  let e := (Finset.equivFinOfCardEq d.1).symm
  let Q : Fin 5 → Equation := fun i => u (e i).val
  have eq (i : Fin 5) : lineSet A (Q i) = (e i).val :=
    (hu _ (d.2.1 _ (e i).property).1).2.symm
  have off : offCarriers A Q = A \ D.biUnion id := by
    unfold offCarriers
    congr 1
    ext x
    simp only [mem_biUnion,mem_univ,true_and,eq,id_eq]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,(e i).property,hi⟩
    · rintro ⟨l,hl,xl⟩
      exact ⟨e.symm ⟨l,hl⟩,by simpa using xl⟩
  rw [← off]
  apply gc_complement h (by decide : 5 ≤ 7) Q
  · intro i
    rw [eq]
    exact card_pos.mp (by rw [(d.2.1 _ (e i).property).2]; decide)
  · intro i j he
    change lineSet A (Q i) = lineSet A (Q j) at he
    rw [eq,eq] at he
    exact e.injective (Subtype.ext he)
  · rw [off,card_sdiff_of_subset d.sub,h.1,d.2.2]
theorem CarrierFamily.side_count (d : CarrierFamily A D) (h : IsGC 7 A) :
    3 ≤ (smallSides (A \ D.biUnion id)).card ∧
      (smallSides (A \ D.biUnion id)).card ≤ 4 :=
  small_side_count (d.small_gc h)
theorem CarrierFamily.side_users (d : CarrierFamily A D) (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ x ∈ A, IsCover A x (S x))
    {L : Finset Point} (ll : IsLine A L)
    (side : ((A \ D.biUnion id) ∩ L).card = 3) :
    (A \ D.biUnion id) ∩ users A S L = (A \ D.biUnion id) \ L := by
  let B := A \ D.biUnion id
  ext x
  rw [mem_inter]
  conv_rhs => rw [mem_sdiff]
  apply and_congr_right
  intro xb
  have xa := (mem_sdiff.mp xb).1
  obtain ⟨sz,lines,eq⟩ := cov x xa
  constructor
  · intro used xl
    have hit : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨L,(mem_filter.mp used).2,xl⟩
    rw [eq] at hit
    exact notMem_erase _ _ hit
  intro away
  refine mem_filter.mpr ⟨xa,?_⟩
  by_contra missing
  have sub : B ∩ L ⊆ (S x \ D).biUnion (fun K => L ∩ K) := by
    intro y hy
    obtain ⟨yb,yl⟩ := mem_inter.mp hy
    have a : y ∈ (S x).biUnion id := by
      rw [eq]
      exact mem_erase.mpr ⟨fun e => away (e ▸ yl),ll.sub yl⟩
    obtain ⟨K,hk,yk⟩ := mem_biUnion.mp a
    have nk : K ∉ D := fun kd => (mem_sdiff.mp yb).2 (mem_biUnion.mpr ⟨K,kd,yk⟩)
    exact mem_biUnion.mpr ⟨K,mem_sdiff.mpr ⟨hk,nk⟩,mem_inter.mpr ⟨yl,yk⟩⟩
  have small (K : Finset Point) (hk : K ∈ S x \ D) : (L ∩ K).card ≤ 1 := by
    have km := (mem_sdiff.mp hk).1
    exact ll.overlap (lines K km) (fun e => missing (e.symm ▸ km))
  have a := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum small)
  have inc := maximal_users h cov d.1 d.2.1 d.2.2 x xb
  unfold B at a
  rw [side,sum_const,smul_eq_mul,card_sdiff_of_subset inc,sz,d.1] at a
  omega
theorem CarrierFamily.lift_side (d : CarrierFamily A D) (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ x ∈ A, IsCover A x (S x))
    {T : Finset Point} (side : T ∈ smallSides (A \ D.biUnion id)) :
    ∃ L, IsLine A L ∧ (A \ D.biUnion id) ∩ L = T ∧
      ((A \ D.biUnion id) ∩ users A S L).card = 3 := by
  obtain ⟨⟨u,gu,et⟩,tc⟩ := mem_smallSides.mp side
  have eq : (A \ D.biUnion id) ∩ lineSet A u = T := by
    rw [et]
    ext p
    simp only [mem_inter,mem_sdiff,lineSet,mem_filter]
    tauto
  have ll : IsLine A (lineSet A u) := ⟨u,gu,rfl⟩
  refine ⟨_,ll,eq,?_⟩
  rw [d.side_users h cov ll (eq ▸ tc)]
  have a := card_sdiff_add_card_inter (A \ D.biUnion id) (lineSet A u)
  rw [eq,tc,card_sdiff_of_subset d.sub,h.1,d.2.2] at a
  omega
end OMA.S_g_gasca_maeztu_7
open OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem side_nine {A : Finset Point} (h : IsGC 7 A) (_c : Capped A 6)
    {S : Point → Finset (Finset Point)} (cov : ∀ x ∈ A, IsCover A x (S x))
    {D : Finset (Finset Point)} (fam : CarrierFamily A D) :
    9 ≤ ∑ x ∈ A \ D.biUnion id,
      ((S x \ D).filter fun l => 3 ≤ (l ∩ (A \ D.biUnion id)).card).card := by
  let B := A \ D.biUnion id
  have lifts : ∀ T ∈ smallSides B, ∃ L, B ∩ L = T ∧ (B ∩ users A S L).card = 3 := by
    intro T ht
    obtain ⟨L,_,eq,num⟩ := fam.lift_side h cov ht
    exact ⟨L,eq,num⟩
  choose! f eq cnt using lifts
  have uses (T) (ht : T ∈ smallSides B) : (B.filter fun x => f T ∈ S x).card = 3 := by
    have e : (B.filter fun x => f T ∈ S x) = B ∩ users A S (f T) := by
      ext x
      rw [mem_filter,mem_inter,users,mem_filter]
      exact and_congr_right fun hx => ⟨fun a => ⟨(mem_sdiff.mp hx).1,a⟩,And.right⟩
    rw [e,cnt T ht]
  have bound (x : Point) (_hx : x ∈ B) :
      ((smallSides B).filter fun T => f T ∈ S x).card ≤
        ((S x \ D).filter fun l => 3 ≤ (l ∩ B).card).card := by
    apply card_le_card_of_injOn f
    · intro T ht
      obtain ⟨side,used⟩ := mem_filter.mp ht
      have sz := (mem_smallSides.mp side).2
      have away : f T ∉ D := by
        intro fd
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
        rw [← eq T side] at hy
        obtain ⟨yb,yf⟩ := mem_inter.mp hy
        exact (mem_sdiff.mp yb).2 (mem_biUnion.mpr ⟨f T,fd,yf⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨used,away⟩,by rw [inter_comm,eq T side,sz]⟩
    · intro T ht U hu same
      exact (eq T (mem_filter.mp ht).1).symm.trans
        ((congrArg (fun L => B ∩ L) same).trans (eq U (mem_filter.mp hu).1))
  have double : (∑ T ∈ smallSides B, (B.filter fun x => f T ∈ S x).card) =
      ∑ x ∈ B, ((smallSides B).filter fun T => f T ∈ S x).card := by
    simp only [card_filter]
    rw [sum_comm]
  refine le_trans ?_ (double.trans_le (sum_le_sum bound))
  rw [sum_congr rfl uses,sum_const,smul_eq_mul]
  have lower : 3 ≤ (smallSides B).card := (fam.side_count h).1
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A : Finset Point} {S : Point → Finset (Finset Point)}
    {C : Finset (Finset (Finset Point))}
theorem outside_cover (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ x ∈ A, IsCover A x (S x))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (x) (hx : x ∈ exterior A C) :
    760 ≤ (∑ l ∈ S x, paid A S C l) + (S x ∩ C.biUnion id).card * 120 := by
  have xa := (mem_sdiff.mp hx).1
  have high : 760 ≤ ∑ l ∈ S x, fee A S l := by
    by_cases ex : ∃ l ∈ S x, l.card = 2
    · obtain ⟨l,hl,two⟩ := ex
      obtain ⟨T,xt,t⟩ := two_point_triad h cov xa hl two
      have ext := t.external_of_member h c cov xt (fun D d => exterior_sub D ((all D).mpr d) hx)
      exact (triad_fee760 h c cov t ext).trans (sum_le_sum_of_subset (erase_subset ..))
    exact fee_without_two h c xa (cov x xa) (fun l hl e => ex ⟨l,hl,e⟩) S
  rw [sum_congr rfl (fun l hl => exterior_price h c cov all hx hl),
      sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,filter_mem_eq_inter] at high
  exact high
theorem inside_price (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ x ∈ A, IsCover A x (S x))
    (fam : ∀ D ∈ C, CarrierFamily A D) (D) (hd : D ∈ C) :
    252 ≤ ∑ x ∈ A \ D.biUnion id, ∑ l ∈ S x, paid A S C l := by
  let B := A \ D.biUnion id
  let R (x) := ((S x \ D).filter fun l => 3 ≤ (l ∩ B).card)
  have step (x) (hx : x ∈ B) : (R x).card * 28 ≤ ∑ l ∈ S x, paid A S C l := by
    have sb : R x ⊆ S x := fun _ hl => (mem_sdiff.mp (mem_filter.mp hl).1).1
    have ge (l) (hl : l ∈ R x) : 28 ≤ paid A S C l := by
      obtain ⟨ld,big⟩ := mem_filter.mp hl
      have nc : l ∉ C.biUnion id := by
        intro mem
        obtain ⟨E,he,le⟩ := mem_biUnion.mp mem
        by_cases same : E = D
        · subst E
          exact (mem_sdiff.mp ld).2 le
        exact rect_side_not_carrier h c (fam E he) (fam D hd) same big le
      have hi := ((cov x (mem_sdiff.mp hx).1).2.1 _ (sb hl)).le c
      have lo : 3 ≤ l.card := big.trans (card_le_card inter_subset_left)
      rw [paid,if_neg nc]
      unfold fee
      split_ifs <;> omega
    have k := sum_le_sum ge
    rw [sum_const,smul_eq_mul] at k
    exact k.trans (sum_le_sum_of_subset sb)
  have k := sum_le_sum step
  rw [← sum_mul] at k
  exact (Nat.mul_le_mul_right 28 (side_nine h c cov (fam D hd))).trans k
theorem carrier_lower (h : IsGC 7 A) (c : Capped A 6)
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623) :
    3 ≤ C.card := by
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have pay := total_paid h c cov fam ((cost_eq A).le.trans budget)
  let U := C.biUnion (fun D => A \ D.biUnion id)
  have sub : U ⊆ A := by
    intro x hx
    obtain ⟨D,_,m⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp m).1
  have dis : (C : Set (Finset (Finset Point))).PairwiseDisjoint
      (fun D => A \ D.biUnion id) :=
    fun {_} hd {_} he ne => (carrier_pair h c (fam _ hd) (fam _ he) ne).2.1
  have inner := sum_le_sum (inside_price h c cov fam)
  rw [sum_const, smul_eq_mul, ← sum_biUnion dis] at inner
  have outer := sum_le_sum (outside_cover h c cov all)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_mul] at outer
  have tot := sum_sdiff sub (f := fun x => ∑ l ∈ S x, paid A S C l)
  have size := (carrier_totals h c fam).2
  have sb : ∀ D ∈ C, exterior A C ⊆ D.biUnion id := fun D hd => exterior_sub D hd
  unfold exterior at outer sb
  unfold U at tot
  by_cases many : 2 ≤ C.card
  · have ub := rect_total_usage h c cov fam many sb
    omega
  have ub := rect_total_weak h c cov fam sb
  omega
def collections (A : Finset Point) :=
  A.powerset.powerset.filter (CarrierFamily A)
theorem collection_mem (A : Finset Point) (D) :
    D ∈ collections A ↔ CarrierFamily A D := by
  rw [collections,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨fun l hl => mem_powerset.mpr (h.2.1 l hl).1.sub,h⟩⟩
theorem three_families_of_budget (h : IsGC 7 A) (c : Capped A 6)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623) :
    3 ≤ (collections A).card := carrier_lower h c (collection_mem A) budget
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem external_common_le_one {A T U : Finset Point} {S : Point → Finset (Finset Point)}
    {F G : Finset (Finset Point)} (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T) (u : Triad A S U G)
    (extU : External A U) (ne : T ≠ U) : (F ∩ G).card ≤ 1 := by
  by_contra! big
  obtain ⟨l,hl,k,hk,lk⟩ := one_lt_card.mp big
  have dis := external_disjoint h c cov t ext u extU ne
  have inside (m) (hm : m ∈ F ∩ G) : T ∪ U ⊆ users A S m := by
    intro x hx
    rcases mem_union.mp hx with ht | hu
    · exact mem_filter.mpr ⟨t.sub ht,t.fixed x ht (mem_inter.mp hm).1⟩
    · exact mem_filter.mpr ⟨u.sub hu,u.fixed x hu (mem_inter.mp hm).2⟩
  have lots := card_le_card (subset_inter (inside l hl) (inside k hk))
  rw [card_union_of_disjoint dis,t.three,u.three] at lots
  have line := t.lines cov
  rcases joint_dichotomy h c S cov (line l (mem_inter.mp hl).1)
      (line k (mem_inter.mp hk).1) lk with small | ⟨_,D,ld,_,sz,lines,rich,_,_⟩
  · omega
  exact disjoint_left.mp (external_no_carriers h c cov t ext (D := D) ⟨sz,lines,rich⟩)
    (mem_inter.mp hl).1 ld
end OMA.S_g_gasca_maeztu_7
end
section
namespace GascaFaces
open Finset
def indicator (i r : ℕ) : ℕ := if r = i then 1 else 0
def penalty (r : ℕ) : ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
lemma penalty_bound (r : ℕ) (le : r ≤ 7) : r*r + 3*r ≤ 14 + penalty r := by
  interval_cases r <;> decide
variable {β : Type*} (X : Finset β) (r : β → ℕ)
def number (i : ℕ) := (X.filter (fun x => r x = i)).card
lemma sum_indicator (i : ℕ) :
    (∑ x ∈ X, indicator i (r x)) = number X r i := by
  simp [indicator,number]
lemma sum_penalty :
    (∑ x ∈ X, penalty (r x)) = 4*number X r 3 + 14*number X r 4 + 26*number X r 5 +
       40*number X r 6 + 56*number X r 7 := by
  simp only [penalty,sum_add_distrib,← mul_sum,sum_indicator]
lemma second_moment {t : ℕ} (size : X.card = 36) (total : ∑ x ∈ X, r x = 6*t) :
    t*t ≤ ∑ x ∈ X, r x*r x := by
  have h : ∀ x ∈ X, 12*t*r x ≤ 36*(r x*r x) + t*t := by
    intro x _
    have hx : (12:ℤ)*t*r x ≤ 36*((r x : ℤ)*r x) + (t : ℤ)*t := by
      nlinarith only [sq_nonneg ((6:ℤ)*(r x)-t)]
    exact_mod_cast hx
  have le := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,total] at le
  nlinarith only [le]
end GascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def valency (L : Finset (Finset Point)) (x : Point) : ℕ :=
  (L.filter fun l => x ∈ l).card
theorem six_through {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    (S : Finset (Finset Point)) (good : ∀ l ∈ S, IsLine A l ∧ x ∈ l ∧ l.card = 6) :
    S.card ≤ 7 := by
  have dis : (S : Set (Finset Point)).PairwiseDisjoint (fun l => l.erase x) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro y hy gy
    have e := (good a ha).1.overlap (good b hb).1 ne
    exact (mem_erase.mp hy).1 ((card_le_one.mp e) y
      (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp gy).2⟩)
      x (mem_inter.mpr ⟨(good a ha).2.1,(good b hb).2.1⟩))
  have sub : (S.biUnion fun l => l.erase x) ⊆ A.erase x := by
    intro y hy
    obtain ⟨l,hl,hy⟩ := mem_biUnion.mp hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨ne,(good l hl).1.sub m⟩
  have k := card_le_card sub
  rw [card_biUnion dis, card_erase_of_mem hx, h.1] at k
  have e : (∑ l ∈ S, (l.erase x).card) = ∑ _l ∈ S, 5 := by
    apply sum_congr rfl
    intro l hl
    rw [card_erase_of_mem (good l hl).2.1,(good l hl).2.2]
  rw [e, sum_const, smul_eq_mul] at k
  omega
theorem six_total {X : Finset Point} {L : Finset (Finset Point)}
    (lines : ∀ l ∈ L, IsLine X l ∧ l.card = 6) :
    ∑ x ∈ X, valency L x = 6*L.card := by
  calc
    _ = ∑ x ∈ X, ∑ l ∈ L, if x ∈ l then 1 else 0 := by simp [valency]
    _ = ∑ l ∈ L, ∑ x ∈ X, if x ∈ l then 1 else 0 := sum_comm
    _ = ∑ _l ∈ L, 6 := by
      apply sum_congr rfl
      intro l hl
      have eq : X ∩ l = l := inter_eq_right.mpr (lines l hl).1.sub
      simp [eq,(lines l hl).2]
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace GascaCount
theorem local_price (a s f g w o : ℕ) (carrier : a ≤ 3)
    (weight : 3*s+f+2*g = 14+w+o) :
    24*o+102*f+57*g+36*(a*(s-1-o))+24*w+33*s ≥ 189+70*a := by
  have big : 5 ≤ s+f+g := by omega
  by_cases eq : s+f+g = 5
  · have k : 3 ≤ s-1-o := by omega
    have := Nat.mul_le_mul_left a k
    omega
  by_cases next : s+f+g = 6
  · have k : 1 ≤ s-1-o := by omega
    have := Nat.mul_le_mul_left a k
    omega
  omega
theorem triad_price (a s f g w o I : ℕ)
    (weight : 3*s+f+2*g = 14+w+o) (large : 6+a ≤ s+f+g) (four : I ≤ f) :
    24*o+102*f+57*g+36*(a*(s-1-o))+24*w+33*s ≥ 189+70*a+105+21*I := by
  omega
theorem exclude_up_to_three (r n c q H b i J S D : ℕ)
    (cases : r ≤ 3) (outside : n+6*r = 36)
    (carriers : c ≤ 5*r) (grid : 2 ≤ r → c ≤ 4*r) (rich : q+5*r ≤ 25)
    (triad : i ≤ b) (disjoint : 3*b ≤ n) (lost : 2*J+2*b+i ≤ 2*H) (side : 3*S ≤ J)
    (missing : (r ≤ 2 → D ≤ 3*r+J) ∧ (r = 3 → D+2*c ≤ 27+J))
    (score : 189*n + 70*c + 315*b + 63*i + 84*106*r + 12*126*n + 273*H ≤
      84*623 + 273*c + 231*q + 294*i + 504*b + 36*D + 168*S) : False := by
  have pay : 2*(294*i+504*b+36*J+168*S) ≤ 2*(273*H+315*b+63*i)+21*b := by
    linarith only [triad,lost,side,Nat.zero_le J]
  by_cases early : r ≤ 1
  · linarith only [early,outside,carriers,rich,missing.1 (by omega),score,pay,disjoint,Nat.zero_le r]
  have cg := grid (by omega)
  by_cases two : r ≤ 2
  · linarith only [two,outside,cg,rich,missing.1 two,score,pay,disjoint]
  have e : r = 3 := by omega
  linarith only [e,outside,cg,rich,missing.2 e,score,pay,disjoint]
theorem price_sum {r n c q H b i S D f g w o m d s : ℕ}
    (uses : d+f+g+w+s = 7*n)
    (excess : 3*s+f+2*g = 14*n+w+o)
    (sixes : s+H = c+7*q)
    (twos : w ≤ 3*b) (missed : m ≤ D)
    (local_sum : 189*n+70*c+315*b+63*i ≤ 24*o+102*f+57*g+36*m+24*w+33*s)
    (charge : 56*d+98*f+91*g+560*q+2968*r ≤ 28*623+98*i+56*S) :
    189*n + 70*c + 315*b + 63*i + 84*106*r + 12*126*n + 273*H ≤
      84*623 + 273*c + 231*q + 294*i + 504*b + 36*D + 168*S := by
  linarith only [uses,excess,sixes,twos,missed,local_sum,charge]
end GascaCount
end
section
namespace GascaCount
theorem four_score {q c a y J W D d2 d3 d4 d5 I H k z : ℕ}
    (count : c + y + d2 + d3 + d4 + d5 = 84)
    (carriers : c + a = 16)
    (budget : 8*d3 + 13*(d4+d5) + 13*H + 80*q ≤ 796 + 11*I + 8*W)
    (sides : 3*W ≤ J)
    (missed : 2*D + 2*W ≤ 3*a + 2*J)
    (threes : 4*d3 + c ≤ k + 4*D)
    (sixes : y + J ≤ 6*q + z) :
    432 + 8*q + 17*a + 28*J + 52*H ≤
      52*d2 + 44*I + 52*z + 5*k := by
  have paid : 296 + 80*q + 13*H ≤ 13*(c+y) + 13*d2 + 5*d3 + 11*I + 8*W := by
    omega
  omega
theorem four_no_triad {q c a y J W D d3 d4 d5 f z : ℕ}
    (cap : q ≤ 5)
    (count : c + y + d3 + d4 + d5 = 84)
    (carriers : c + a = 16)
    (budget : 8*d3 + 13*(d4+d5) + 80*q ≤ 796 + 8*W)
    (sides : 3*W ≤ J)
    (missed : 2*D + 2*W ≤ 3*a + 2*J)
    (threes : 4*d3 + c ≤ 48 + 4*f + 4*D)
    (choices : (q ≤ 3 → f = 0) ∧ (q = 4 → f ≤ 1) ∧ f ≤ 5)
    (sixes : y + J ≤ 6*q + z)
    (seven : z ≤ q)
    (averaging : 3 ≤ z → z ≤ J) : False := by
  have score := four_score (d2 := 0) (H := 0) (I := 0)
    (by omega : c+y+0+d3+d4+d5 = 84) carriers (by omega) sides missed threes sixes
  have bound : 192 + 8*q + 28*J ≤ 52*z + 20*f := by omega
  by_cases small : z ≤ 2
  · omega
  have big := averaging (by omega)
  omega
theorem four_one_triad {q c a y J W D d2 d3 d4 d5 f I H s h g v p4 p5 p6 : ℕ}
    (cap : q ≤ 5)
    (count : c + y + d2 + d3 + d4 + d5 = 84)
    (carriers : c + a = 16)
    (budget : 8*d3 + 13*(d4+d5) + 13*H + 80*q ≤ 796 + 11*I + 8*W)
    (sides : 3*W ≤ J)
    (missed : 2*D + 2*W ≤ 3*a + 2*J)
    (twos : d2 + v = 3)
    (threes : 4*d3 + c ≤ 36 + 5*v + 4*f + 4*D)
    (choices : f = 0 ∨ (q = 5 ∧ s = 3 ∧ f ≤ 3))
    (sixes : y + J ≤ 6*q + (h+g))
    (remaining : g + s ≤ q)
    (short : I ≤ 1)
    (partners : h = p4+p5+p6)
    (four : p4 ≤ I)
    (five : p5 + s + I ≤ 6)
    (loss : p5 + 2*p6 + 6 + 2*I ≤ 2*s)
    (pair : g = 2 → 3 ≤ J + v)
    (fixed : 1 ≤ h → 8 ≤ 3*a + 4*J + 2*H) : False := by
  have score := four_score count carriers budget sides missed threes sixes
  clear count carriers budget sides missed threes sixes
  have bound : 96 + 8*q + 17*a + 28*J + 27*v + 52*H ≤
      44*I + 52*h + 52*g + 20*f := by omega
  clear score twos
  have limits : 3 + I ≤ s ∧ h ≤ 2 ∧ (s = 3 → h = 0) ∧ (s = 4 → h + I ≤ 2) := by
    clear bound choices pair fixed
    omega
  clear partners four five loss
  by_cases pos : 1 ≤ h
  · have charge := fixed pos
    have pay : 34 ≤ 17*a + 28*J + 52*H := by omega
    have constant : 11*I + 13*h + 13*g + 5*f ≤ 29 + 2*q := by omega
    omega
  by_cases two : g = 2
  · have charge := pair two
    have constant : 11*I + 13*h + 13*g + 5*f ≤ 31 + 2*q := by omega
    omega
  have constant : 11*I + 13*h + 13*g + 5*f ≤ 18 + 2*q := by omega
  omega
end GascaCount
namespace GascaCount
open Finset
theorem two_families {α : Type*} [DecidableEq α] {A B Q : Finset α}
    (cap : Q.card ≤ 5) (left : A ⊆ Q) (right : B ⊆ Q)
    (a : 3 ≤ A.card) (b : 3 ≤ B.card) (common : (A ∩ B).card ≤ 1) :
    Q.card = 5 ∧ A.card = 3 ∧ B.card = 3 ∧ (A ∩ B).card = 1 ∧ A ∪ B = Q := by
  have sub := union_subset left right
  have size := card_le_card sub
  have eq := card_union_add_card_inter A B
  exact ⟨by omega,by omega,by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩
theorem three_families {α : Type*} [DecidableEq α] {A B C Q : Finset α}
    (cap : Q.card ≤ 5) (left : A ⊆ Q) (right : B ⊆ Q) (third : C ⊆ Q)
    (a : 3 ≤ A.card) (b : 3 ≤ B.card) (c : 3 ≤ C.card)
    (ab : (A ∩ B).card ≤ 1) (ca : (C ∩ A).card ≤ 1) (cb : (C ∩ B).card ≤ 1) :
    False := by
  obtain ⟨_,_,_,_,eq⟩ := two_families cap left right a b ab
  have sub : C ⊆ (C ∩ A) ∪ (C ∩ B) := by
    intro x hx
    have hit : x ∈ A ∪ B := eq.symm ▸ third hx
    rcases mem_union.mp hit with xa | xb
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,xa⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,xb⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  omega
theorem unique_four_choice {α : Type*} [DecidableEq α] {A B Q R : Finset α}
    (cap : Q.card ≤ 5) (left : A ⊆ Q) (right : B ⊆ Q)
    (a : 3 ≤ A.card) (b : 3 ≤ B.card) (common : (A ∩ B).card ≤ 1)
    (sub : R ⊆ Q) (r : R.card = 4)
    (ra : (R ∩ A).card ≤ 2) (rb : (R ∩ B).card ≤ 2) :
    R = Q \ (A ∩ B) := by
  obtain ⟨q,_,_,one,_⟩ := two_families cap left right a b common
  have hit : Q \ R ⊆ A ∩ B := by
    have diff : (Q \ R).card = 1 := by rw [card_sdiff_of_subset sub,q,r]
    have m : ∀ T : Finset α, T ⊆ Q → 3 ≤ T.card → (R ∩ T).card ≤ 2 → Q \ R ⊆ T := by
      intro T st size few
      have count := card_sdiff_add_card_inter T R
      rw [inter_comm T R] at count
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ R).card by omega)
      have xq : x ∈ Q \ R :=
        mem_sdiff.mpr ⟨st (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      intro y hy
      rw [card_le_one.mp diff.le y hy x xq]
      exact (mem_sdiff.mp hx).1
    exact subset_inter (m A left a ra) (m B right b rb)
  have eq : Q \ R = A ∩ B :=
    eq_of_subset_of_card_le hit (by rw [card_sdiff_of_subset sub,q,r,one])
  rw [← eq,Finset.sdiff_sdiff_eq_self sub]
theorem four_two_triads {c a y J W D d2 d3 d4 d5 H v : ℕ}
    (count : c + y + d2 + d3 + d4 + d5 = 84)
    (carriers : c + a = 16)
    (budget : 8*d3 + 13*(d4+d5) + 13*H + 80*5 ≤ 796 + 8*W)
    (sides : 3*W ≤ J)
    (missed : 2*D + 2*W ≤ 3*a + 2*J)
    (twos : d2 + v = 6)
    (threes : 4*d3 + c ≤ 5*v + 28 + 4*D)
    (sixes : y + J ≤ 30) : False := by
  have score := four_score (q := 5) (I := 0) (z := 0) (H := H)
    count carriers (by omega) sides missed threes sixes
  omega
end GascaCount
end
section
namespace GascaCount
theorem exclude_five
    {k₀ k₁ k₂ c o d₃ d₄ d₅ t₃ t₄ t₅ s₃ s₄ s₅ : ℕ}
    (carriers : k₀ + k₁ + k₂ = 25)
    (opposite : k₁ + 2*k₂ = 20)
    (active : 5 ≤ k₁)
    (grid : c ≤ k₀)
    (uses : d₃ + d₄ + d₅ + c = 42)
    (covered : 210 + o ≤ 3*d₃ + 4*d₄ + 5*d₅ + 6*c)
    (overlap : c ≤ o + 6)
    (sides : 15 ≤ s₃ + s₄ + s₅)
    (three : d₃ + s₃ ≤ t₃)
    (four : d₄ + 2*s₄ ≤ 2*t₄)
    (five : d₅ + 3*s₅ ≤ 4*t₅)
    (budget : 2*t₃ + 7*t₄ + 13*t₅ + 20*25 ≤ 623) : False := by
  have carrier_limit : c ≤ 12 := by omega
  have shortfall : 2*d₃ + d₄ ≤ 6 := by omega
  have cost : 8*d₃ + 14*d₄ + 13*d₅ ≤ 4*93 := by omega
  have need : 375 ≤ 8*d₃ + 14*d₄ + 13*d₅ := by omega
  omega
end GascaCount
end
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem remaining_collections {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 6)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623)
    (limit : (linesOf A 6).card ≤ 25) :
    3 ≤ (collections A).card ∧ (collections A).card ≤ 5 := by
  refine ⟨three_families_of_budget h cap budget,
    at_most_five_collections h cap (fun D hd => (collection_mem A D).mp hd) ?_ limit⟩
  intro l line six
  exact mem_filter.mpr ⟨trace_mem.mpr line,six⟩
end OMA.S_g_gasca_maeztu_7
section
namespace GascaArr
open Finset
open scoped Classical Matrix
abbrev Vec := Fin 3 → ℝ
noncomputable def pencil (L : Finset Vec) (x : Vec) : Finset Vec :=
  L.filter fun l => l ⬝ᵥ x = 0
noncomputable def vertices (L : Finset Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun S => 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x
structure Arrangement (L : Finset Vec) : Prop where
  nonempty : L.Nonempty
  ne_zero : ∀ l ∈ L, l ≠ 0
  distinct : ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
  four : ∀ l ∈ L, 4 ≤ ((vertices L).filter fun S => l ∈ S).card
def FaceInequality : Prop :=
  ∀ L : Finset Vec, Arrangement L →
    (7 : ℤ) ≤ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ))
end GascaArr
end
section
namespace GascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L : Finset Vec) : Prop :=
  (∀ l ∈ L, l ≠ 0) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
lemma Good.mono {L M : Finset Vec} (h : Good M) (s : L ⊆ M) : Good L :=
  ⟨fun l hl => h.1 l (s hl), fun l hl m hm => h.2 l (s hl) m (s hm)⟩
def K (l : Vec) : Submodule ℝ Vec where
  carrier := {x | l ⬝ᵥ x = 0}
  add_mem' := by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [dotProduct_smul]
lemma mem_K {l x : Vec} : x ∈ K l ↔ l ⬝ᵥ x = 0 := Iff.rfl
abbrev cr (l m : Vec) : Vec := crossProduct l m
lemma cr_ne {l m : Vec} (h : LinearIndependent ℝ ![l, m]) : cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m : Vec) : l ⬝ᵥ cr l m = 0 := by
  simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]; ring
lemma right_cr (l m : Vec) : m ⬝ᵥ cr l m = 0 := dot_cross_self l m
lemma sq_pos {w : Vec} (h : w ≠ 0) : w ⬝ᵥ w ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)
lemma para {l m x : Vec} (h : LinearIndependent ℝ ![l, m]) (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) :
    ∃ c : ℝ, x = c • cr l m := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m), ?_⟩
  have key : (cr l m ⬝ᵥ cr l m) • x = (cr l m ⬝ᵥ x) • cr l m := by
    simp only [dotProduct, Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ w, one_smul]
lemma solve {l m : Vec} (h : LinearIndependent ℝ ![l, m]) (a b : ℝ) :
    ∃ v : Vec, l ⬝ᵥ v = a ∧ m ⬝ᵥ v = b := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l), ?_, ?_⟩ <;>
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ w]
    simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
lemma same {l m x y : Vec} (h : LinearIndependent ℝ ![l, m]) (hx : x ≠ 0)
    (lx : l ⬝ᵥ x = 0) (mx : m ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (my : m ⬝ᵥ y = 0) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨a, rfl⟩ := para h lx mx
  obtain ⟨b, rfl⟩ := para h ly my
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
lemma nudge (L : Finset Vec) (p v : Vec) :
    ∃ e : ℝ, 0 < e ∧ ∀ l ∈ L, ∀ s : ℝ, 0 < s * (l ⬝ᵥ p) → 0 < s * (l ⬝ᵥ (p + e • v)) := by
  have h : ∀ l ∈ L, ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p ≠ 0 → 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by
    intro l _
    by_cases z : l ⬝ᵥ p = 0
    · simp [z]
    have c : Continuous fun e : ℝ => (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by fun_prop
    have t := (c.tendsto 0).eventually (lt_mem_nhds (a := (0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨e, he, pos⟩ := (((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e, pos, fun l hl s hs => ?_⟩
  have z : l ⬝ᵥ p ≠ 0 := by rintro z; simp [z] at hs
  have q := mul_pos hs (he l hl z)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have sq : 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p) := mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C : Finset Vec) (l : Vec) : ℝ := if l ∈ C then 1 else -1
lemma sg_congr {C D : Finset Vec} {l : Vec} (h : l ∈ C ↔ l ∈ D) : sg C l = sg D l := by
  simp [sg, h]
lemma sg_mem {C : Finset Vec} {l : Vec} (h : l ∈ C) : sg C l = 1 := if_pos h
lemma sg_not {C : Finset Vec} {l : Vec} (h : l ∉ C) : sg C l = -1 := if_neg h
lemma sg_or (C : Finset Vec) (l : Vec) : sg C l = 1 ∨ sg C l = -1 := by
  unfold sg; split <;> simp
noncomputable def topes (L : Finset Vec) (U : Submodule ℝ Vec) : Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
lemma mem_topes {L : Finset Vec} {U : Submodule ℝ Vec} {C : Finset Vec} :
    C ∈ topes L U ↔ C ⊆ L ∧ ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [topes]
theorem topes_insert {L : Finset Vec} {U : Submodule ℝ Vec} {m : Vec} (hm : m ∉ L)
    (hU : ∃ v ∈ U, m ⬝ᵥ v ≠ 0) :
    (topes (insert m L) U).card = (topes L U).card + (topes L (U ⊓ K m)).card := by
  let A : ℝ → Finset (Finset Vec) := fun s => L.powerset.filter fun C =>
    ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
  have memA (s C) : C ∈ A s ↔ C ⊆ L ∧ ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧
      ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by simp [A]
  have ne {l} (hl : l ∈ L) : l ≠ m := fun e => hm (e ▸ hl)
  have h1 : topes (insert m L) U = (A 1).image (insert m) ∪ A (-1) := by
    ext C
    simp only [mem_topes, mem_union, mem_image, memA, forall_mem_insert]
    constructor
    · rintro ⟨sub, x, hx, h0, h⟩
      by_cases c : m ∈ C
      · refine Or.inl ⟨C.erase m, ⟨by rwa [← subset_insert_iff], x, hx, ?_, fun l hl => ?_⟩,
          insert_erase c⟩
        · rwa [sg_mem c] at h0
        · rw [sg_congr (D := C) (by simp [ne hl])]; exact h l hl
      · exact Or.inr ⟨(subset_insert_iff_of_notMem c).1 sub, x, hx, by rwa [sg_not c] at h0, h⟩
    · rintro (⟨D, ⟨sub, x, hx, h0, h⟩, rfl⟩ | ⟨sub, x, hx, h0, h⟩)
      · refine ⟨insert_subset_insert _ sub, x, hx, by rwa [sg_mem (mem_insert_self _ _)],
          fun l hl => ?_⟩
        rw [sg_congr (D := D) (by simp [ne hl])]; exact h l hl
      · exact ⟨sub.trans (subset_insert _ _), x, hx, by rwa [sg_not fun c => hm (sub c)], h⟩
  have dis : Disjoint ((A 1).image (insert m)) (A (-1)) := by
    rw [disjoint_left]
    rintro _ h c
    obtain ⟨D, _, rfl⟩ := mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert m) (A 1 : Set (Finset Vec)) := by
    intro C hC D hD e
    have c : m ∉ C := fun h => hm (((memA _ _).1 hC).1 h)
    have d : m ∉ D := fun h => hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c, ← erase_insert d]
    exact congrArg (fun S => S.erase m) e
  have h2 : A 1 ∪ A (-1) = topes L U := by
    ext C
    simp only [mem_topes, mem_union, memA]
    constructor
    · rintro (⟨s, x, hx, _, h⟩ | ⟨s, x, hx, _, h⟩) <;> exact ⟨s, x, hx, h⟩
    · rintro ⟨s, x, hx, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      obtain ⟨e, pos, he⟩ := nudge (insert m L) x v
      have z : m ⬝ᵥ (x + e • v) ≠ 0 ∨ m ⬝ᵥ x ≠ 0 := by
        by_contra n
        push Not at n
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, n.2, zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y, hy, my, k⟩ : ∃ y ∈ U, m ⬝ᵥ y ≠ 0 ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        rcases z with z | z
        · exact ⟨_, U.add_mem hx (U.smul_mem e hv), z,
            fun l hl => he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x, hx, z, h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s, y, hy, by linarith, k⟩
      · exact Or.inl ⟨s, y, hy, by linarith, k⟩
  have h3 : A 1 ∩ A (-1) = topes L (U ⊓ K m) := by
    ext C
    simp only [mem_topes, mem_inter, memA, Submodule.mem_inf, mem_K]
    constructor
    · rintro ⟨⟨s, x, hx, mx, h⟩, _, y, hy, my, k⟩
      refine ⟨s, (-(m ⬝ᵥ y)) • x + (m ⬝ᵥ x) • y,
        ⟨U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy), ?_⟩, fun l hl => ?_⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have := h l hl; have := k l hl
        have a := mul_pos (by linarith : 0 < -(m ⬝ᵥ y)) (h l hl)
        have b := mul_pos (by linarith : 0 < m ⬝ᵥ x) (k l hl)
        linarith
    · rintro ⟨s, x, ⟨hx, mx⟩, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      have go (t : ℝ) (ht : t ≠ 0) : ∃ y ∈ U, 0 < t * (m ⬝ᵥ y) ∧
          ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        obtain ⟨e, pos, he⟩ := nudge L x ((t * (m ⬝ᵥ v)) • v)
        refine ⟨_, U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)), ?_, fun l hl => he l hl _ (h l hl)⟩
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, mx, zero_add]
        have : 0 < e * ((t * (m ⬝ᵥ v)) * (t * (m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s, go 1 (by norm_num)⟩, s, go (-1) (by norm_num)⟩
  rw [h1, card_union_of_disjoint dis, card_image_of_injOn inj, ← h2, ← h3,
    card_union_add_card_inter]
lemma mem_pencil {L : Finset Vec} {x k : Vec} : k ∈ pencil L x ↔ k ∈ L ∧ k ⬝ᵥ x = 0 := by
  simp [pencil]
noncomputable def pts (L : Finset Vec) (U : Submodule ℝ Vec) (c : ℕ) : Finset (Finset Vec) :=
  L.powerset.filter fun S => c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x
lemma mem_pts {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {S : Finset Vec} :
    S ∈ pts L U c ↔ c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x := by
  simp only [pts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, x, _, _, rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L : Finset Vec) : vertices L = pts L ⊤ 2 := by
  ext S; simp [vertices, pts]
lemma mem_vertices {L S : Finset Vec} :
    S ∈ vertices L ↔ 2 ≤ S.card ∧ ∃ x : Vec, x ≠ 0 ∧ S = pencil L x := by
  simp [vertices_eq, mem_pts]
lemma pencil_erase {L : Finset Vec} {m : Vec} (hm : m ∉ L) (x : Vec) :
    (pencil (insert m L) x).erase m = pencil L x := by
  ext k
  simp only [mem_erase, mem_pencil, mem_insert]
  constructor
  · rintro ⟨n, h | h, z⟩
    · exact absurd h n
    · exact ⟨h, z⟩
  · rintro ⟨h, z⟩
    exact ⟨fun e => hm (e ▸ h), Or.inr h, z⟩
lemma pencil_eq {l k x y : Vec} (h : LinearIndependent ℝ ![l, k]) (hx : x ≠ 0) (hy : y ≠ 0)
    (lx : l ⬝ᵥ x = 0) (kx : k ⬝ᵥ x = 0) (ly : l ⬝ᵥ y = 0) (ky : k ⬝ᵥ y = 0) (M : Finset Vec) :
    pencil M x = pencil M y := by
  obtain ⟨c, rfl⟩ := same h hx lx kx ly ky
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  ext j; simp [mem_pencil, hc]
theorem pts_insert {L : Finset Vec} {U : Submodule ℝ Vec} {c : ℕ} {m : Vec} (hm : m ∉ L)
    (rigid : ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → pencil L x = pencil L y →
      c ≤ (pencil L x).card → pencil (insert m L) x = pencil (insert m L) y)
    (f : Finset Vec → ℕ) :
    ∑ S ∈ (pts (insert m L) U c).filter (fun S => c ≤ (S.erase m).card), f (S.erase m) =
      ∑ S ∈ pts L U c, f S := by
  refine sum_nbij (fun S => S.erase m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S h
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    exact mem_pts.2 ⟨n, x, hx, z, pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨k, _⟩ := mem_filter.1 k
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    obtain ⟨_, y, hy, w, rfl⟩ := mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    refine ⟨pencil (insert m L) x, ?_, pencil_erase hm x⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pts, pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le), x, hx, z, rfl⟩, n⟩
lemma topes_empty (U : Submodule ℝ Vec) : (topes ∅ U).card = 1 := by
  have : topes ∅ U = {∅} := by
    ext C; simp only [mem_topes, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, U.zero_mem, by simp⟩⟩
  rw [this, card_singleton]
lemma topes_single {U : Submodule ℝ Vec} {k : Vec} (h : ∃ v ∈ U, k ⬝ᵥ v ≠ 0) :
    (topes {k} U).card = 2 := by
  have := topes_insert (notMem_empty k) h
  rwa [topes_empty, topes_empty] at this
lemma topes_point {L : Finset Vec} (ne : L.Nonempty) {l m : Vec}
    (h : LinearIndependent ℝ ![l, m]) (off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0) :
    (topes L (K l ⊓ K m)).card = 2 := by
  have e : topes L (K l ⊓ K m) =
      {L.filter fun k => 0 < k ⬝ᵥ cr l m, L.filter fun k => k ⬝ᵥ cr l m < 0} := by
    ext C
    simp only [mem_topes, Submodule.mem_inf, mem_K, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, x, ⟨hl, hm⟩, hx⟩
      obtain ⟨c, rfl⟩ := para h hl hm
      simp only [dotProduct_smul, smul_eq_mul] at hx
      have c0 : c ≠ 0 := by
        obtain ⟨k, hk⟩ := ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
      · left
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
    · rintro (rfl | rfl)
      · refine ⟨filter_subset _ _, cr l m, ⟨left_cr l m, right_cr l m⟩, fun k hk => ?_⟩
        by_cases p : 0 < k ⬝ᵥ cr l m
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filter_subset _ _, -cr l m, ⟨by simp, by simp⟩, fun k hk => ?_⟩
        rw [dotProduct_neg]
        by_cases p : k ⬝ᵥ cr l m < 0
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e, card_pair]
  obtain ⟨k, hk⟩ := ne
  intro q
  have := congrArg (k ∈ ·) q
  simp only [mem_filter, hk, true_and, eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]
theorem line_topes {l : Vec} {L : Finset Vec} (ne : L.Nonempty) (hl : l ∉ L)
    (good : Good (insert l L)) : (topes L (K l)).card = 2 * (pts L (K l) 1).card := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind : LinearIndependent ℝ ![l, k] := good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_single ⟨v, a, by rw [b]; norm_num⟩]
    have : pts {k} (K l) 1 = {{k}} := by
      ext S
      rw [mem_pts, mem_singleton]
      constructor
      · rintro ⟨n, x, _, _, rfl⟩
        exact (subset_singleton_iff.1 (filter_subset _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp, cr l k, left_cr l k, cr_ne ind, ?_⟩
        ext j; simp only [mem_pencil, mem_singleton]
        exact ⟨fun h => ⟨h, h ▸ right_cr l j⟩, fun h => h.1⟩
    rw [this]; rfl
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have lm : l ≠ m := fun e => hl (by simp [e])
    have hl' : l ∉ L := fun e => hl (mem_insert_of_mem e)
    have ind : LinearIndependent ℝ ![l, m] := good.2 l (by simp) m (by simp) lm
    have good' : Good (insert l L) := good.mono (insert_subset_insert _ (subset_insert _ _))
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_insert hm ⟨v, a, by rw [b]; norm_num⟩, ih hl' good']
    have E := pts_insert (U := K l) (c := 1) hm (by
      intro x hx y hy x0 y0 e n
      obtain ⟨k, hk⟩ := card_pos.1 n
      have hk' := e ▸ hk
      rw [mem_pencil] at hk hk'
      exact pencil_eq (good'.2 l (by simp) k (by simp [hk.1]) (fun e => hl' (e ▸ hk.1)))
        x0 y0 hx hk.2 hy hk'.2 _) (fun _ => 1)
    rw [← card_eq_sum_ones, ← card_eq_sum_ones] at E
    rw [← E, ← card_filter_add_card_filter_not (s := pts (insert m L) (K l) 1)
      (fun S => 1 ≤ (S.erase m).card), mul_add]
    congr 1
    by_cases off : ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0
    · rw [topes_point ne ind off]
      have : (pts (insert m L) (K l) 1).filter (fun S => ¬ 1 ≤ (S.erase m).card) = {{m}} := by
        ext S
        rw [mem_filter, mem_singleton, mem_pts]
        constructor
        · rintro ⟨⟨n, _⟩, q⟩
          have : S.erase m = ∅ := by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp, cr l m, left_cr l m, cr_ne ind, ?_⟩, by simp⟩
          ext j
          simp only [mem_pencil, mem_singleton, mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, right_cr l j⟩
          · rintro ⟨h | h, z⟩
            · exact h
            · exact absurd z (off j h)
      rw [this]; rfl
    · push Not at off
      obtain ⟨k, hk, z⟩ := off
      rw [card_eq_zero.2, card_eq_zero.2]
      · rw [filter_eq_empty_iff]
        intro S hS q
        obtain ⟨n, x, hx, x0, rfl⟩ := mem_pts.1 hS
        rw [pencil_erase hm] at q
        have none : pencil L x = ∅ := by rw [← card_eq_zero]; omega
        obtain ⟨j, hj⟩ := card_pos.1 n
        rw [mem_pencil, mem_insert] at hj
        rcases hj with ⟨rfl | hj, jx⟩
        · obtain ⟨c, rfl⟩ := para ind hx jx
          have : k ∈ pencil L (c • cr l j) := mem_pencil.2 ⟨hk, by rw [dotProduct_smul, z, smul_zero]⟩
          rw [none] at this; exact notMem_empty _ this
        · have := mem_pencil.2 ⟨hj, jx⟩
          rw [none] at this; exact notMem_empty _ this
      · rw [eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_, x, ⟨hx, mx⟩, h⟩ := mem_topes.1 hC
        obtain ⟨c, rfl⟩ := para ind hx mx
        have := h k hk
        rw [dotProduct_smul, z] at this
        simp at this
lemma line_pts {l : Vec} {L : Finset Vec} (hl : l ∉ L) :
    ((vertices (insert l L)).filter (l ∈ ·)).card = (pts L (K l) 1).card := by
  refine card_nbij (fun S => S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h, m⟩ := mem_filter.1 h
    obtain ⟨n, x, z, rfl⟩ := mem_vertices.1 h
    refine mem_pts.2 ⟨?_, x, (mem_pencil.1 m).2, z, pencil_erase hl x⟩
    rw [card_erase_of_mem m]; omega
  · intro S h T k e
    rw [← insert_erase (mem_filter.1 h).2, ← insert_erase (mem_filter.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    have m : l ∈ pencil (insert l L) x := mem_pencil.2 ⟨mem_insert_self _ _, hx⟩
    refine ⟨pencil (insert l L) x, mem_filter.2 ⟨mem_vertices.2 ⟨?_, x, z, rfl⟩, m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl, card_erase_of_mem m] at n; omega
theorem euler {L : Finset Vec} (ne : L.Nonempty) (good : Good L) :
    (topes L ⊤).card = 2 + 2 * ∑ S ∈ vertices L, (S.card - 1) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0 := good.1 k (by simp)
    rw [topes_single ⟨k, Submodule.mem_top, sq_pos k0⟩, sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 hS
    have := card_le_card (filter_subset (fun l : Vec => l ⬝ᵥ x = 0) {k})
    rw [card_singleton] at this
    change 2 ≤ (filter (fun l : Vec => l ⬝ᵥ x = 0) {k}).card at n
    omega
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have good' := good.mono (subset_insert m L)
    rw [topes_insert hm ⟨m, Submodule.mem_top, sq_pos (good.1 m (by simp))⟩, ih good', top_inf_eq,
      line_topes ne hm good, ← line_pts hm]
    have E := pts_insert (U := ⊤) (c := 2) hm (by
      intro x _ y _ x0 y0 e n
      obtain ⟨j, hj, k, hk, jk⟩ := one_lt_card.1 n
      have hj' := e ▸ hj
      have hk' := e ▸ hk
      rw [mem_pencil] at hj hk hj' hk'
      exact pencil_eq (good'.2 j hj.1 k hk.1 jk) x0 y0 hj.2 hk.2 hj'.2 hk'.2 _)
      (fun S => S.card - 1)
    rw [← vertices_eq, ← vertices_eq, sum_filter] at E
    rw [← E, card_filter, add_assoc, ← mul_add, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun S hS => ?_
    have n := (mem_vertices.1 hS).1
    by_cases h : m ∈ S
    · rw [card_erase_of_mem h, if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h, if_neg h, if_pos n]; rfl
noncomputable def fl (C : Finset Vec) (l : Vec) : Finset Vec := symmDiff C {l}
lemma mem_fl {C : Finset Vec} {l k : Vec} : k ∈ fl C l ↔ (k ∈ C ∧ k ≠ l) ∨ (k = l ∧ k ∉ C) := by
  simp [fl, mem_symmDiff]
lemma fl_fl (C : Finset Vec) (l : Vec) : fl (fl C l) l = C := by
  simp [fl]
lemma sg_fl (C : Finset Vec) (l : Vec) : sg (fl C l) l = -sg C l := by
  by_cases h : l ∈ C <;> simp [sg, mem_fl, h]
lemma sg_fl_ne (C : Finset Vec) {l k : Vec} (h : k ≠ l) : sg (fl C l) k = sg C k :=
  sg_congr (by simp [mem_fl, h])
lemma sg_sq (C : Finset Vec) (l : Vec) : sg C l * sg C l = 1 := by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C : Finset Vec} {l : Vec} (h : C ⊆ L) (hl : l ∈ L) : fl C l ⊆ L := by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L : Finset Vec) : Finset (Finset Vec) := topes L ⊤
lemma mem_T {L C : Finset Vec} : C ∈ T L ↔ C ⊆ L ∧ ∃ x : Vec, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [T, mem_topes]
noncomputable def walls (L C : Finset Vec) : Finset Vec := L.filter fun l => fl C l ∈ T L
lemma mem_walls {L C : Finset Vec} {l : Vec} : l ∈ walls L C ↔ l ∈ L ∧ fl C l ∈ T L := by
  simp [walls]
theorem walls_suffice {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {z : Vec}
    (hz : ∀ l ∈ walls L C, 0 < sg C l * (l ⬝ᵥ z)) : ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ z) := by
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  let P : Finset (Finset Vec) := L.powerset.filter fun W =>
    ∀ y : Vec, (∀ l ∈ W, 0 < sg C l * (l ⬝ᵥ y)) → ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W, hW, min⟩ := P.exists_min_image card ⟨L, by simp [P]⟩
  obtain ⟨WL, suff⟩ := mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn => hz n (mem_walls.2 ⟨WL hn, ?_⟩)
  have bad : W.erase n ∉ P := fun h => by
    have := min _ h
    rw [card_erase_of_mem hn] at this
    have := card_pos.2 ⟨n, hn⟩
    omega
  simp only [P, mem_filter, mem_powerset, (erase_subset n W).trans WL, true_and, not_forall] at bad
  obtain ⟨y, hy, k, hk, nk⟩ := bad
  have ny : sg C n * (n ⬝ᵥ y) ≤ 0 := by
    by_contra q
    refine nk (suff y (fun l hl => ?_) k hk)
    by_cases e : l = n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e, hl⟩)
  have nx := hx n (WL hn)
  have ns := sg_sq C n
  set p : Vec := (-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np : n ⬝ᵥ p = 0 := by
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have wp : ∀ l ∈ W, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a := mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b := mul_pos nx (hy l (mem_erase.2 ⟨e, hl⟩))
    linarith
  have lp : ∀ l ∈ L, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    by_contra q
    obtain ⟨v, v1, v2⟩ := solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t, pos, ht⟩ := nudge W p v
    have := suff (p + t • v) (fun j hj => ?_) l hl
    · rw [dotProduct_add, dotProduct_smul, v2, smul_eq_mul] at this
      have := sg_sq C l
      nlinarith
    · by_cases e : j = n
      · subst e
        rw [dotProduct_add, dotProduct_smul, v1, np, smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t, pos, ht⟩ := nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn), p + t • (-x), fun l hl => ?_⟩
  by_cases e : l = n
  · subst e
    rw [sg_fl, dotProduct_add, dotProduct_smul, dotProduct_neg, np, smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B : Finset Vec} (h : B.card ≤ 2) : ∃ u : Vec, u ≠ 0 ∧ ∀ b ∈ B, b ⬝ᵥ u = 0 := by
  let f : Vec →ₗ[ℝ] (B → ℝ) := (Matrix.of fun b : B => (b : Vec)).mulVecLin
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨u, u0, fun b hb => congrFun (LinearMap.mem_ker.1 hu) ⟨b, hb⟩⟩
lemma _root_.GascaArr.Arrangement.good {L : Finset Vec} (h : Arrangement L) : Good L := ⟨h.ne_zero, h.distinct⟩
theorem blocked {L C A B : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L)
    (cA : A.card ≤ 2) (cB : B.card ≤ 2) (hW : ∀ l ∈ walls L C, l ∈ A ∨ l ∈ B)
    (hA : ∀ a ∈ A, a ∈ walls L C ∧ ∀ l ∈ walls L (fl C a), l = a ∨ l ∈ B) : False := by
  have good := arr.good
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  obtain ⟨u, u0, hu⟩ := common_zero cB
  have conc : ∀ k ∈ L, k ∉ A → k ⬝ᵥ u = 0 := by
    intro k hk kA
    by_contra ku
    obtain ⟨t, pos, ht⟩ := nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z := (-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz : 0 < -sg C k * (k ⬝ᵥ z) := by
      refine ht k hk _ ?_
      rw [dotProduct_smul, smul_eq_mul]
      nlinarith [sg_sq C k, mul_self_pos.2 ku]
    have van : ∀ l ∈ L, l ⬝ᵥ u = 0 → 0 < sg C l * (l ⬝ᵥ z) := by
      intro l hl e
      rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, e, smul_zero, zero_add, smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz : ∀ l ∈ L, l ⬝ᵥ z ≠ 0 := by
      intro l hl e
      by_cases q : l ⬝ᵥ u = 0
      · have := van l hl q; simp [e] at this
      · have := ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul, smul_eq_mul]
          have : sg C k ≠ 0 := fun h => by have := sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all : ∀ a ∈ A, 0 < sg C a * (a ⬝ᵥ z)
    · have := walls_suffice good hC (z := z) (fun l hl => (hW l hl).elim (all l)
        fun b => van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a, ha, na⟩ := all
      obtain ⟨wa, h⟩ := hA a ha
      obtain ⟨aL, aT⟩ := mem_walls.1 wa
      have na' : 0 < sg (fl C a) a * (a ⬝ᵥ z) := by
        rw [sg_fl]
        have : sg C a * (a ⬝ᵥ z) ≠ 0 := mul_ne_zero
          (fun h => by have := sg_sq C a; simp [h] at this) (nz a aL)
        have := lt_of_le_of_ne na this
        linarith
      have := walls_suffice good aT (z := z) (fun l hl => ?_) k hk
      · rw [sg_fl_ne C (fun e : k = a => kA (e.symm ▸ ha))] at this; linarith
      · by_cases e : l = a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m, hm, mA⟩ : ∃ m ∈ L, m ∈ A → L ⊆ A := by
    by_cases h : L ⊆ A
    · obtain ⟨m, hm⟩ := arr.nonempty; exact ⟨m, hm, fun _ => h⟩
    · obtain ⟨m, hm, n⟩ := not_subset.1 h; exact ⟨m, hm, fun q => absurd q n⟩
  have cover : (vertices L).filter (m ∈ ·) ⊆
      insert (pencil L u) (A.image fun k => pencil L (cr m k)) := by
    intro S hS
    obtain ⟨hS, mS⟩ := mem_filter.1 hS
    obtain ⟨n, y, y0, rfl⟩ := mem_vertices.1 hS
    obtain ⟨k, kS, km⟩ := exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind := good.2 m hm k kS.1 km.symm
    by_cases kA : k ∈ A
    · exact mem_insert_of_mem (mem_image.2 ⟨k, kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h => kA (mA h kS.1)) (conc k kS.1 kA) _
  have := arr.four m hm
  have := card_le_card cover
  have := card_insert_le (pencil L u) (A.image fun k => pencil L (cr m k))
  have := card_image_le (s := A) (f := fun k => pencil L (cr m k))
  omega
noncomputable def dbl (L C : Finset Vec) : Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)
lemma mem_dbl {L C S : Finset Vec} : S ∈ dbl L C ↔ S.card = 2 ∧
    ∃ x : Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x) := by
  simp only [dbl, mem_filter, mem_vertices, and_iff_right_iff_imp]
  rintro ⟨h, x, x0, e, _⟩
  exact ⟨h.ge, x, x0, e⟩
lemma dbl_tope {L C S : Finset Vec} (good : Good L) (sub : C ⊆ L) (h : S ∈ dbl L C) : C ∈ T L := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  obtain ⟨l, m, lm, e⟩ := card_eq_two.1 c
  have hl : l ∈ pencil L x := by simp [e]
  have hm : m ∈ pencil L x := by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v, v1, v2⟩ := solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t, pos, ht⟩ := nudge L x v
  refine mem_T.2 ⟨sub, x + t • v, fun k hk => ?_⟩
  by_cases z : k ⬝ᵥ x = 0
  · have : k ∈ ({l, m} : Finset Vec) := e ▸ mem_pencil.2 ⟨hk, z⟩
    rw [mem_insert, mem_singleton] at this
    rw [dotProduct_add, dotProduct_smul, z, smul_eq_mul]
    have := sg_sq C k
    rcases this with _
    rcases ‹k = l ∨ k = m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have := sg_sq C k; simp [h] at this
lemma dbl_fl {L C S : Finset Vec} {l : Vec} (h : S ∈ dbl L C) (hl : l ∈ S) : S ∈ dbl L (fl C l) := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  refine mem_dbl.2 ⟨c, x, x0, rfl, fun k hk => ?_⟩
  by_cases e : k = l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S : Finset Vec} (h : S ∈ dbl L C) : S ⊆ L := by
  obtain ⟨_, x, _, rfl, _⟩ := mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S : Finset Vec} (good : Good L) (hC : C ∈ T L) (h : S ∈ dbl L C) :
    S ⊆ walls L C := fun _ hl => mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C : Finset Vec) (l : Vec) : ℕ := ((dbl L C).filter (l ∈ ·)).card
lemma deg_fl (L C : Finset Vec) (l : Vec) : deg L (fl C l) l = deg L C l := by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter, and_congr_left_iff]
  exact fun hl => ⟨fun h => fl_fl C l ▸ dbl_fl h hl, fun h => dbl_fl h hl⟩
lemma dep {l x y z : Vec} (l0 : l ≠ 0) (hx : l ⬝ᵥ x = 0) (hy : l ⬝ᵥ y = 0) (hz : l ⬝ᵥ z = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ m : Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]
  have d : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨l, l0, by
    ext i; fin_cases i <;> simpa [M, Matrix.mulVec, dotProduct_comm] using by assumption⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0, v 1, v 2, ?_, fun m => ?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i := congrFun hv i
    simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2
lemma deg_le {L : Finset Vec} (good : Good L) (C : Finset Vec) {l : Vec} (hl : l ∈ L) :
    deg L C l ≤ 2 := by
  by_contra n
  obtain ⟨S₁, h₁, S₂, h₂, S₃, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card.1 (not_le.1 n)
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ (m x : Vec), m ∈ L ∧ l ⬝ᵥ x = 0 ∧ m ⬝ᵥ x = 0 ∧
      (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)) ∧ S = pencil L x ∧ S = {l, m} := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1 (by rw [card_erase_of_mem lS, c] : ((pencil L x).erase l).card = 1)
    have mS := mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m, x, mS.1, (mem_pencil.1 lS).2, mS.2, w, rfl, by rw [← hm, insert_erase lS]⟩
  obtain ⟨a, x, aL, lx, ax, wx, ex, e₁⟩ := get _ h₁
  obtain ⟨b, y, bL, ly, hby, wy, ey, e₂⟩ := get _ h₂
  obtain ⟨c, z, cL, lz, cz, wz, ez, e₃⟩ := get _ h₃
  have str : ∀ {S R : Finset Vec} {m w : Vec}, S ≠ R → S = {l, m} → R.card = 2 → S.card = 2 →
      l ∈ R → R = pencil L w → m ∈ L → (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ w)) →
      0 < sg C m * (m ⬝ᵥ w) := by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q => ne ?_))
    · intro h; have := sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e, insert_subset_iff, singleton_subset_iff]
      exact ⟨lR, eR ▸ mem_pencil.2 ⟨mL, q⟩⟩
  have c₁ := (mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂ := (mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃ := (mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁ := (mem_filter.1 h₁).2
  have l₂ := (mem_filter.1 h₂).2
  have l₃ := (mem_filter.1 h₃).2
  have ay := str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az := str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx := str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz := str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx := str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy := str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p, q, r, nz, rel⟩ := dep (good.1 l hl) lx ly lz
  have ra : q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z)) = 0 := by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb : p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z)) = 0 := by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc : p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y)) = 0 := by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two : ∀ {s t u v : ℝ}, 0 < u → 0 < v → s * u + t * v = 0 →
      (0 < s → t < 0) ∧ (s < 0 → 0 < t) ∧ (s = 0 → t = 0) := by
    intro s t u v hu hv h
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · by_contra n; nlinarith [mul_pos hs hu, mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu, mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A := two ay az ra
  have B := two bx bz rb
  have D := two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h, A.1 (D.2.1 h)]
  · simp [h, D.2.2 h, B.2.2 h] at nz
  · linarith [B.1 h, A.2.1 (D.1 h)]
lemma eight {L S : Finset Vec} (arr : Arrangement L) (hS : S ∈ vertices L) (c : S.card = 2) :
    8 ≤ ((T L).filter (S ∈ dbl L ·)).card := by
  have good := arr.good
  obtain ⟨_, x, x0, e⟩ := mem_vertices.1 hS
  obtain ⟨k, kL, kx⟩ : ∃ k ∈ L, k ⬝ᵥ x ≠ 0 := by
    by_contra n
    push Not at n
    have eq : S = L := by rw [e]; exact filter_true_of_mem n
    obtain ⟨l, hl⟩ := arr.nonempty
    have h : (vertices L).filter (l ∈ ·) ⊆ {S} := by
      intro R hR
      obtain ⟨n, y, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have := card_le_card h
    have := arr.four l hl
    simp at *; omega
  let F : Vec → Finset (Finset Vec) := fun y =>
    S.powerset.image fun R => (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
  have hF : ∀ y : Vec, y ≠ 0 → S = pencil L y →
      (F y).card = 4 ∧ F y ⊆ (T L).filter (S ∈ dbl L ·) := by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn, card_powerset, c]
      · rfl
      intro R hR Q hQ eq
      have key : ∀ R ∈ S.powerset, ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) ∩ S = R := by
        intro R hR
        ext j
        simp only [mem_inter, mem_union, mem_filter]
        constructor
        · rintro ⟨h | h, jS⟩
          · rw [ey, mem_pencil] at jS; linarith [h.2, jS.2]
          · exact h
        · exact fun h => ⟨Or.inr h, mem_powerset.1 hR h⟩
      rw [← key R hR, ← key Q hQ]
      exact congrArg (· ∩ S) eq
    · intro C hC
      obtain ⟨R, hR, rfl⟩ := mem_image.1 hC
      rw [mem_powerset] at hR
      have sub : (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R ⊆ L :=
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d : S ∈ dbl L ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) := by
        refine mem_dbl.2 ⟨c, y, y0, ey, fun j hj => ?_⟩
        by_cases h : j ∈ (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have := hR h; rw [ey, mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have : ¬ 0 < j ⬝ᵥ y := fun q => h (mem_union_left _ (mem_filter.2 ⟨hj, q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d, d⟩
  obtain ⟨a₁, b₁⟩ := hF x x0 e
  obtain ⟨a₂, b₂⟩ := hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis : Disjoint (F x) (F (-x)) := by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R, hR, rfl⟩ := mem_image.1 h
    obtain ⟨Q, hQ, eq⟩ := mem_image.1 h'
    have kS : ∀ R ∈ S.powerset, k ∉ R := fun R hR h => by
      have := mem_powerset.1 hR h; rw [e, mem_pencil] at this; exact kx this.2
    have := congrArg (k ∈ ·) eq
    simp only [mem_union, mem_filter, kL, true_and, kS R hR, kS Q hQ, or_false, dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have := card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis, a₁, a₂] at this
  exact this
lemma sides {L : Finset Vec} (arr : Arrangement L) {l : Vec} (hl : l ∈ L) :
    ((T L).filter (fl · l ∈ T L)).card ≤ 4 * ((vertices L).filter (l ∈ ·)).card := by
  have ne : (L.erase l).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at n
    have e : L = {l} := n.resolve_left (ne_empty_of_mem hl)
    have h := arr.four l hl
    obtain ⟨S, hS⟩ := card_pos.1 (by omega : 0 < ((vertices L).filter (l ∈ ·)).card)
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hS).1
    have := card_le_card (filter_subset (fun k : Vec => k ⬝ᵥ x = 0) L)
    have c : L.card = 1 := by rw [e, card_singleton]
    change 2 ≤ (L.filter fun k : Vec => k ⬝ᵥ x = 0).card at n
    omega
  have h := line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L), insert_erase hl] at h
  have sub : (T L).filter (fl · l ∈ T L) ⊆
      topes (L.erase l) (K l) ∪ (topes (L.erase l) (K l)).image (insert l) := by
    intro C hC
    obtain ⟨hC, hD⟩ := mem_filter.1 hC
    obtain ⟨s, x, hx⟩ := mem_T.1 hC
    obtain ⟨_, y, hy⟩ := mem_T.1 hD
    have Z : C.erase l ∈ topes (L.erase l) (K l) := by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l * (l ⬝ᵥ y)) • x + (sg C l * (l ⬝ᵥ x)) • y, ?_, fun k hk => ?_⟩
      · rw [mem_K, sg_fl]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · obtain ⟨kl, kL⟩ := mem_erase.1 hk
        rw [sg_congr (D := C) (by simp [kl])]
        have a := mul_pos (hy l hl) (hx k kL)
        have b := hy k kL
        rw [sg_fl_ne C kl] at b
        have b := mul_pos (hx l hl) b
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    by_cases c : l ∈ C
    · exact mem_union_right _ (mem_image.2 ⟨_, Z, insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact mem_union_left _ Z
  have a := card_le_card sub
  have b := card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c := card_image_le (s := topes (L.erase l) (K l)) (f := insert l)
  omega
noncomputable def send (L C : Finset Vec) (l : Vec) : ℕ :=
  if (walls L C).card = 3 ∧ deg L C l = 2 then 1 else 0
lemma handshake {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) :
    ∑ l ∈ walls L C, deg L C l = 2 * (dbl L C).card := by
  simp only [deg, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C : Finset Vec} {l : Vec} (h : deg L C l = 2) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C := by
  obtain ⟨S, R, ne, e⟩ := card_eq_two.1 h
  have get : ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ m, l ≠ m ∧ S = {l, m} ∧ {l, m} ∈ dbl L C := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1
      (by rw [card_erase_of_mem lS, (mem_dbl.1 h).1] : (S.erase l).card = 1)
    have eS : S = {l, m} := by rw [← hm, insert_erase lS]
    exact ⟨m, (mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm, eS, eS ▸ h⟩
  obtain ⟨m, lm, eS, hm⟩ := get S (by rw [e]; simp)
  obtain ⟨n, ln, eR, hn⟩ := get R (by rw [e]; simp)
  exact ⟨m, n, lm, ln, fun q => ne (by rw [eS, eR, q]), hm, hn⟩
lemma across {L C : Finset Vec} (good : Good L) (hC : C ∈ T L) {l : Vec} (hl : l ∈ walls L C)
    (h : send L (fl C l) l = 1) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C ∧
      m ∈ walls L C ∧ n ∈ walls L C ∧ walls L (fl C l) = {l, m, n} := by
  have q : (walls L (fl C l)).card = 3 ∧ deg L (fl C l) l = 2 := by
    by_contra n; simp [send, n] at h
  obtain ⟨m, n, lm, ln, mn, hm, hn⟩ := nbrs (deg_fl L C l ▸ q.2)
  have hD := (mem_walls.1 hl).2
  refine ⟨m, n, lm, ln, mn, hm, hn, dbl_walls good hC hm (by simp), dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a := dbl_walls good hD (dbl_fl hm (by simp : l ∈ ({l, m} : Finset Vec)))
    have b := dbl_walls good hD (dbl_fl hn (by simp : l ∈ ({l, n} : Finset Vec)))
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1, card_eq_three.2 ⟨l, m, n, lm, ln, mn, rfl⟩]
lemma adjacent {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) (four : (walls L C).card = 4)
    {a c : Vec} (ha : a ∈ walls L C) (hc : c ∈ walls L C) (ac : a ≠ c)
    (sa : send L (fl C a) a = 1) (sc : send L (fl C c) c = 1) : {a, c} ∈ dbl L C := by
  by_contra no
  have cB : (((walls L C).erase a).erase c).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm, hc⟩), card_erase_of_mem ha, four]
  refine blocked (A := {a, c}) (B := ((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl => ?_) fun b hb => ?_
  · simp only [mem_insert, mem_singleton, mem_erase]; tauto
  · have go : ∀ {a c : Vec}, a ∈ walls L C → send L (fl C a) a = 1 → {a, c} ∉ dbl L C →
        ∀ l ∈ walls L (fl C a), l = a ∨ (l ≠ a ∧ l ≠ c ∧ l ∈ walls L C) := by
      intro a c ha sa no l hl
      obtain ⟨m, n, am, an, _, hm, hn, wm, wn, e⟩ := across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm, fun q => no (q ▸ hm), wm⟩
      · exact Or.inr ⟨an.symm, fun q => no (q ▸ hn), wn⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha, fun l hl => (go ha sa no l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc, fun l hl => (go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
theorem cell {L C : Finset Vec} (arr : Arrangement L) (hC : C ∈ T L) :
    (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14 ≤
      5 * (walls L C).card + ∑ l ∈ walls L C, send L C l := by
  have good := arr.good
  have three : 3 ≤ (walls L C).card := by
    by_contra n
    exact blocked (A := ∅) (B := walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H := handshake good hC
  have dl : ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv : ∀ l, send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R := sum_le_sum (s := walls L C) fun l _ => recv l
  have E₁ : ∑ l ∈ walls L C, deg L C l ≤
      ∑ l ∈ walls L C, (1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have := dl l hl; split_ifs <;> omega
  have E₂ : ∑ l ∈ walls L C, 2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l ∈ walls L C, deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃ : ∑ l ∈ walls L C, (if deg L C l = 2 then 1 else 0) ≤ ∑ _l ∈ walls L C, 1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib, ← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄ := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri : (walls L C).card = 3
  · have s : ∑ l ∈ walls L C, send L C l = ∑ l ∈ walls L C, if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send, tri]
    have r : ∑ l ∈ walls L C, send L (fl C l) l = 0 := by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one : send L (fl C l) l = 1 := by
        have := recv l; split_ifs at this <;> omega
      obtain ⟨m, k, lm, lk, mk, _, _, wm, wk, e⟩ := across good hC hl one
      refine blocked (A := {l}) (B := (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl, tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton, mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl, fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm, wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm, wk⟩)
    omega
  by_cases quad : (walls L C).card = 4
  · suffices (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l ≤ 6 by omega
    by_contra big
    have d4 : (dbl L C).card = 4 := by omega
    have card : ∑ l ∈ walls L C, send L (fl C l) l =
        ((walls L C).filter fun l => send L (fl C l) l = 1).card := by
      rw [card_filter]
      refine sum_congr rfl fun l _ => ?_
      have := recv l; split_ifs at * <;> omega
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1
      (by omega : 2 < ((walls L C).filter fun l => send L (fl C l) l = 1).card)
    rw [mem_filter] at ha hb hc
    have hab := adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac := adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc := adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S, hS, nS⟩ := exists_mem_notMem_of_card_lt_card
      (s := {{a, b}, {a, c}, {b, c}}) (t := dbl L C) (by
        have := card_le_three (a := ({a, b} : Finset Vec)) (b := {a, c}) (c := {b, c}); omega)
    simp only [mem_insert, mem_singleton, not_or] at nS
    have c2 := (mem_dbl.1 hS).1
    have full : ∀ {p q r : Vec}, p ∈ walls L C → q ≠ r → p ≠ q → p ≠ r → {p, q} ∈ dbl L C →
        {p, r} ∈ dbl L C → S ≠ {p, q} → S ≠ {p, r} → p ∉ S := by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have := dl p hp
      have : ({{p, q}, {p, r}, S} : Finset (Finset Vec)) ⊆ (dbl L C).filter (p ∈ ·) := by
        intro R hR
        simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have := card_le_card this
      rw [card_eq_three.2 ⟨_, _, _, fun h => ?_, n₁.symm, n₂.symm, rfl⟩] at this
      · unfold deg at *; omega
      · have : q ∈ ({p, r} : Finset Vec) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim pq.symm qr
    have na := full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb := full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc := full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub : S ⊆ (((walls L C).erase a).erase b).erase c := by
      intro k hk
      simp only [mem_erase]
      exact ⟨fun e => nc (e ▸ hk), fun e => nb (e ▸ hk), fun e => na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have := card_le_card sub
    rw [card_erase_of_mem (by simp [mem_erase, ac.symm, bc.symm, hc.1]),
      card_erase_of_mem (by simp [mem_erase, ab.symm, hb.1]), card_erase_of_mem ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix
theorem faceInequality : FaceInequality := by
  intro L arr
  have good := arr.good
  have loc := sum_le_sum fun C (hC : C ∈ T L) => cell arr hC
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap : ∑ C ∈ T L, ∑ l ∈ walls L C, send L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, send L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have E : (T L).card = _ := euler arr.nonempty good
  have W : ∑ C ∈ T L, (walls L C).card ≤ 4 * ∑ S ∈ vertices L, S.card := by
    calc _ = ∑ l ∈ L, ((T L).filter (fl · l ∈ T L)).card := by
          simp only [walls, card_filter]; exact sum_comm
      _ ≤ ∑ l ∈ L, 4 * ((vertices L).filter (l ∈ ·)).card := sum_le_sum fun l hl => sides arr hl
      _ = _ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨_, x, _, rfl⟩ := mem_vertices.1 hS
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x ⊆ L from filter_subset _ _)]
  have D : 8 * ((vertices L).filter (·.card = 2)).card ≤ ∑ C ∈ T L, (dbl L C).card := by
    calc _ = ∑ S ∈ (vertices L).filter (·.card = 2), 8 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (vertices L).filter (·.card = 2), ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum fun S hS => eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ vertices L, ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C ⊆ vertices L from filter_subset _ _)]
  have V : ∑ S ∈ vertices L, (S.card - 1) + (vertices L).card = ∑ S ∈ vertices L, S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun S hS => Nat.sub_add_cancel (by have := (mem_vertices.1 hS).1; omega)
  have key : ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) =
      7 * (vertices L).card - 2 * ((∑ S ∈ vertices L, S.card : ℕ) : ℤ)
        - 2 * (((vertices L).filter (·.card = 2)).card : ℤ) := by
    rw [card_filter, card_eq_sum_ones]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := (mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key]
  omega
end GascaArr
end
section
namespace GascaBudget
open Finset GascaArr GascaFaces
open scoped Classical Matrix
def Distinct (L : Finset Vec) : Prop :=
  ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
theorem zero_iff_cross {l m x : Vec} (ind : LinearIndependent ℝ ![l, m]) (nx : x ≠ 0)
    (hl : l ⬝ᵥ x = 0) (hm : m ⬝ᵥ x = 0) (k : Vec) : k ⬝ᵥ x = 0 ↔ k ⬝ᵥ (l ⨯₃ m) = 0 := by
  have nc := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z : x ⨯₃ (l ⨯₃ m) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm x m, hl, hm, zero_smul, zero_smul,
      sub_zero]
  have e := cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z, map_zero, dotProduct_comm x k] at e
  have e := (sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h, zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc
theorem pencil_unique {L : Finset Vec} (dis : Distinct L) {x y l m : Vec} (nx : x ≠ 0)
    (ny : y ≠ 0) (ne : l ≠ m) (lx : l ∈ pencil L x) (mx : m ∈ pencil L x)
    (ly : l ∈ pencil L y) (my : m ∈ pencil L y) : pencil L x = pencil L y := by
  simp only [pencil, mem_filter] at lx mx ly my
  have ind := dis l lx.1 m mx.1 ne
  exact filter_congr fun k _ => (zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm
theorem pencil_vertex {L : Finset Vec} {x : Vec} (nx : x ≠ 0) (two : 2 ≤ (pencil L x).card) :
    pencil L x ∈ vertices L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), two, x, nx, rfl⟩
theorem joined {L : Finset Vec} (dis : Distinct L) {l m : Vec} (hl : l ∈ L) (hm : m ∈ L)
    (ne : l ≠ m) : ∃ S ∈ vertices L, l ∈ S ∧ m ∈ S := by
  have a : l ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hl, dot_self_cross l m⟩
  have b : m ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hm, dot_cross_self l m⟩
  exact ⟨_, pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l, a, m, b, ne⟩), a, b⟩
theorem pair_count {L : Finset Vec} (dis : Distinct L) :
    ∑ S ∈ vertices L, S.card * S.card ≤ L.card * L.card - L.card + ∑ S ∈ vertices L, S.card := by
  have d : (vertices L : Set (Finset Vec)).PairwiseDisjoint offDiag := by
    intro S hS T hT ne
    refine disjoint_left.mpr fun p ps pt => ne ?_
    obtain ⟨_, _, x, nx, rfl⟩ := mem_filter.mp hS
    obtain ⟨_, _, y, ny, rfl⟩ := mem_filter.mp hT
    rw [mem_offDiag] at ps pt
    exact pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub : (vertices L).biUnion offDiag ⊆ L.offDiag := by
    intro p hp
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hp
    have s := mem_powerset.mp (mem_filter.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1, s hp.2.1, hp.2.2⟩
  have c := card_le_card sub
  rw [card_biUnion d, offDiag_card] at c
  have e : ∑ S ∈ vertices L, S.card * S.card =
      ∑ S ∈ vertices L, S.offDiag.card + ∑ S ∈ vertices L, S.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ => by
      rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  omega
theorem weighted (face : FaceInequality) {L : Finset Vec} (dis : Distinct L)
    (big : 20 ≤ L.card) (cap : ∀ x : Vec, x ≠ 0 → (pencil L x).card ≤ 7) :
    ∑ S ∈ vertices L, penalty S.card + 14 + L.card ≤ L.card * L.card := by
  have size : ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 7 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
  have arr : Arrangement L := by
    refine ⟨card_pos.mp (by omega), fun l hl => ?_, dis, fun l hl => ?_⟩
    · obtain ⟨m, hm, ne⟩ := exists_mem_ne (by omega : 1 < L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub : L.erase l ⊆ ((vertices L).filter fun S => l ∈ S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne, hm⟩ := mem_erase.mp hm
        obtain ⟨S, hS, ls, ms⟩ := joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS, ls⟩, mem_erase.mpr ⟨ne, ms⟩⟩
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 6 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := face L arr
  have e : 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card : ℤ)) +
      ∑ S ∈ vertices L, (penalty S.card : ℤ) + ∑ S ∈ vertices L, (S.card : ℤ) =
      ∑ S ∈ vertices L, (S.card : ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p, e, f]
theorem indexed {ι : Type*} {I : Finset ι} {f : ι → Finset Vec} {V : Finset (Finset Vec)}
    (mem : ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j) :
    ∑ i ∈ I, penalty (f i).card ≤ ∑ S ∈ V, penalty S.card := by
  have e : ∑ i ∈ I, penalty (f i).card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card := by
    refine (sum_filter_of_ne fun i _ ne => ?_).symm
    by_contra lt
    have : (f i).card < 2 := not_le.mp lt
    generalize (f i).card = j at this ne
    interval_cases j <;> exact ne (by decide)
  have im : ∑ S ∈ (I.filter fun i => 2 ≤ (f i).card).image f, penalty S.card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e, ← im]
  refine sum_le_sum_of_subset fun S hS => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end GascaBudget
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset GascaArr GascaFaces GascaBudget
open scoped Classical Matrix
def nodeForm (p : Point) : Vec := ![p.1, p.2, 1]
def lineForm (u : Equation) : Vec := ![u.1, u.2.1, u.2.2]
theorem nodeForm_ne (p : Point) : nodeForm p ≠ 0 := fun h => one_ne_zero (congrFun h 2)
theorem nodeForm_inj : Function.Injective nodeForm := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)
theorem lineForm_node (u : Equation) (p : Point) : lineForm u ⬝ᵥ nodeForm p = 0 ↔ through u p := by
  simp [lineForm, nodeForm, through, add_assoc]
theorem nodes_distinct (A : Finset Point) : Distinct (A.image nodeForm) := by
  intro l hl m hm ne
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  obtain ⟨q, _, rfl⟩ := mem_image.mp hm
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 : a * p.1 + b * q.1 = 0 := by simpa [nodeForm] using congrFun h 0
  have h1 : a * p.2 + b * q.2 = 0 := by simpa [nodeForm] using congrFun h 1
  have h2 : a + b = 0 := by simpa [nodeForm] using congrFun h 2
  have hb : b = -a := by linarith only [h2]
  subst hb
  have a0 : a = 0 := by
    by_contra na
    refine ne (congrArg nodeForm (Prod.ext ?_ ?_))
    · exact mul_left_cancel₀ na (by linarith only [h0])
    · exact mul_left_cancel₀ na (by linarith only [h1])
  simp [a0]
theorem node_pencil (A : Finset Point) (u : Equation) :
    pencil (A.image nodeForm) (lineForm u) = (lineSet A u).image nodeForm := by
  unfold pencil lineSet
  rw [filter_image]
  congr 1
  exact filter_congr fun p _ => by rw [dotProduct_comm, lineForm_node]
theorem incidence_budget_seven (face : FaceInequality) {A : Finset Point} (h : IsGC 7 A)
    (cap : Capped A 7) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card + 28*(linesOf A 7).card ≤ 623 := by
  have size : (A.image nodeForm).card = 36 := by
    rw [card_image_of_injective _ nodeForm_inj, h.1]
  have w := weighted face (nodes_distinct A) (by omega) (by
    intro x nx
    have ex : x = lineForm (x 0, x 1, x 2) := by
      ext i; fin_cases i <;> rfl
    rw [ex, node_pencil, card_image_of_injective _ nodeForm_inj]
    by_cases g : proper (x 0, x 1, x 2)
    · exact cap _ g
    · obtain ⟨a, b⟩ := not_or.mp g
      have a : x 0 = 0 := not_not.mp a
      have b : x 1 = 0 := not_not.mp b
      have c : x 2 ≠ 0 := fun c => nx (by ext i; fin_cases i <;> assumption)
      have em : lineSet A (x 0, x 1, x 2) = ∅ :=
        filter_eq_empty_iff.mpr fun p _ t => c (by simpa [through, a, b] using t)
      rw [em]; decide)
  have i := indexed (I := traces A) (f := fun l => l.image nodeForm) (V := vertices (A.image nodeForm))
    (fun l hl two => by
      obtain ⟨u, g, rfl⟩ := trace_mem.mp hl
      rw [← node_pencil] at two ⊢
      refine pencil_vertex (fun z => ?_) two
      rcases g with g | g
      · exact g (congrFun z 0)
      · exact g (congrFun z 1))
    (fun l _ m _ _ e => image_injective nodeForm_inj e)
  simp only [card_image_of_injective _ nodeForm_inj] at i
  rw [sum_penalty] at i
  change 4*(linesOf A 3).card + 14*(linesOf A 4).card + 26*(linesOf A 5).card +
    40*(linesOf A 6).card + 56*(linesOf A 7).card ≤ _ at i
  rw [size] at w
  omega
theorem incidence_budget (face : FaceInequality) {A : Finset Point} (h : IsGC 7 A)
    (cap : Capped A 6) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card ≤ 623 :=
  (Nat.le_add_right _ _).trans
    (incidence_budget_seven face h fun u g => (cap u g).trans (by decide))
theorem six_lines_le_25 (face : FaceInequality) {A : Finset Point} (h : IsGC 7 A) :
    (linesOf A 6).card ≤ 25 := by
  by_contra big
  generalize eT : linesOf A 6 = T at big
  have good : ∀ l ∈ T, IsLine A l ∧ l.card = 6 := fun l hl => by
    rw [← eT] at hl
    exact ⟨trace_mem.mp (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  have ex : ∀ l : Finset Point, ∃ v : Vec, l ∈ T → ∀ p ∈ A, v ⬝ᵥ nodeForm p = 0 ↔ p ∈ l := by
    intro l
    by_cases hl : l ∈ T
    · obtain ⟨u, _, e⟩ := (good l hl).1
      refine ⟨lineForm u, fun _ p hp => ?_⟩
      rw [lineForm_node, e, lineSet, mem_filter, and_iff_right hp]
    · exact ⟨0, fun k => absurd k hl⟩
  choose v hv using ex
  have ind : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → LinearIndependent ℝ ![v l, v k] := by
    intro l hl k hk ne
    have key : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → ∀ a b : ℝ, a • v l + b • v k = 0 → b = 0 := by
      intro l hl k hk ne a b z
      by_contra nb
      refine ne (eq_of_subset_of_card_le (fun p hp => ?_)
        ((good k hk).2.trans (good l hl).2.symm).le)
      have pa := (good l hl).1.sub hp
      have s := congrArg (· ⬝ᵥ nodeForm p) z
      simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, (hv l hl p pa).mpr hp,
        smul_zero, zero_add] at s
      exact (hv k hk p pa).mp ((smul_eq_zero.mp s).resolve_left nb)
    rw [LinearIndependent.pair_iff]
    exact fun a b z => ⟨key k hk l hl ne.symm b a (by rwa [add_comm]), key l hl k hk ne a b z⟩
  have inj : Set.InjOn v T := by
    intro l hl k hk e
    by_contra ne
    have i := ind l hl k hk ne
    rw [e] at i
    exact absurd (i.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  have dis : Distinct (T.image v) := by
    intro a ha b hb ne
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    exact ind l hl k hk fun e => ne (congrArg v e)
  have size : (T.image v).card = T.card := card_image_of_injOn inj
  have pen : ∀ x, (pencil (T.image v) x).card = (T.filter fun l => v l ⬝ᵥ x = 0).card := by
    intro x
    unfold pencil
    rw [filter_image]
    exact card_image_of_injOn (inj.mono fun l hl => (mem_filter.mp hl).1)
  have node : ∀ p ∈ A, (pencil (T.image v) (nodeForm p)).card = valency T p := by
    intro p hp
    rw [pen]
    exact congrArg card (filter_congr fun l hl => hv l hl p hp)
  have seven : ∀ p ∈ A, valency T p ≤ 7 := fun p hp => six_through h hp _ fun l hl => by
    obtain ⟨hl, pl⟩ := mem_filter.mp hl
    exact ⟨(good l hl).1, pl, (good l hl).2⟩
  have w := weighted face dis (by omega) (by
    intro x nx
    by_cases d : ∃ l ∈ T, ∃ k ∈ T, l ≠ k ∧ v l ⬝ᵥ x = 0 ∧ v k ⬝ᵥ x = 0 ∧ ∃ p, p ∈ l ∧ p ∈ k
    · obtain ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩ := d
      have pa := (good l hl).1.sub pl
      have e : pencil (T.image v) x = pencil (T.image v) (nodeForm p) :=
        pencil_unique dis nx (nodeForm_ne p) (fun e => ne (inj hl hk e))
          (mem_filter.mpr ⟨mem_image_of_mem v hl, lx⟩) (mem_filter.mpr ⟨mem_image_of_mem v hk, kx⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hl, (hv l hl p pa).mpr pl⟩)
          (mem_filter.mpr ⟨mem_image_of_mem v hk, (hv k hk p pa).mpr pk⟩)
      rw [e, node p pa]
      exact seven p pa
    · have pd : ((T.filter fun l => v l ⬝ᵥ x = 0 : Finset _) :
          Set (Finset Point)).PairwiseDisjoint id := by
        intro l hl k hk ne
        obtain ⟨hl, lx⟩ := mem_filter.mp hl
        obtain ⟨hk, kx⟩ := mem_filter.mp hk
        exact disjoint_left.mpr fun p pl pk => d ⟨l, hl, k, hk, ne, lx, kx, p, pl, pk⟩
      have c := card_le_card (biUnion_subset.mpr fun l hl =>
        (good l (mem_filter.mp hl).1).1.sub : (T.filter fun l => v l ⬝ᵥ x = 0).biUnion id ⊆ A)
      rw [card_biUnion pd, h.1, sum_congr rfl (f := fun l => (id l).card) (g := fun _ => 6) fun l hl => (good l (mem_filter.mp hl).1).2,
        sum_const, smul_eq_mul] at c
      rw [pen]
      omega)
  have i := indexed (I := A) (f := fun p => pencil (T.image v) (nodeForm p))
    (V := vertices (T.image v)) (fun p _ two => pencil_vertex (nodeForm_ne p) two)
    (fun p hp q hq two e => by
      by_contra ne
      rw [node p hp] at two
      obtain ⟨l, hl, k, hk, lk⟩ := one_lt_card.mp two
      have other : ∀ m ∈ T, p ∈ m → q ∈ m := by
        intro m hm pm
        have a : v m ∈ pencil (T.image v) (nodeForm p) :=
          mem_filter.mpr ⟨mem_image_of_mem v hm, (hv m hm p hp).mpr pm⟩
        rw [e] at a
        exact (hv m hm q hq).mp (mem_filter.mp a).2
      obtain ⟨hl, pl⟩ := mem_filter.mp hl
      obtain ⟨hk, pk⟩ := mem_filter.mp hk
      exact ne (card_le_one.mp ((good l hl).1.overlap (good k hk).1 lk)
        p (mem_inter.mpr ⟨pl, pk⟩) q (mem_inter.mpr ⟨other l hl pl, other k hk pk⟩)))
  rw [sum_congr rfl fun p hp => by rw [node p hp]] at i
  have total := six_total good
  have s := sum_le_sum fun p hp => penalty_bound (valency T p) (seven p hp)
  have m := second_moment A (valency T) h.1 total
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, total, sum_const, h.1, smul_eq_mul] at s
  rw [size] at w
  have : 19 * T.card ≤ 490 := by linarith only [s, m, w, i]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem node_budget {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 6) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card ≤ 623 :=
  incidence_budget GascaArr.faceInequality h cap
theorem six_limit {A : Finset Point} (h : IsGC 7 A) : (linesOf A 6).card ≤ 25 :=
  six_lines_le_25 GascaArr.faceInequality h
theorem three_four_five {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 6) :
    3 ≤ (collections A).card ∧ (collections A).card ≤ 5 :=
  remaining_collections h cap (node_budget h cap) (six_limit h)
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A : Finset Point} {S : Point → Finset (Finset Point)}
  {D E : Finset (Finset Point)} {C : Finset (Finset (Finset Point))}
theorem CarrierFamily.off_card (d : CarrierFamily A D) (h : IsGC 7 A) :
    (A \ D.biUnion id).card = 6 := by
  rw [card_sdiff_of_subset d.sub,h.1,d.2.2]
theorem cover_off {x : Point} {F : Finset (Finset Point)} (hs : IsCover A x F)
    {l : Finset Point} (hl : l ∈ F) : x ∉ l := by
  intro xl
  have b : x ∈ F.biUnion id := mem_biUnion.mpr ⟨l,hl,xl⟩
  rw [hs.2.2] at b
  exact notMem_erase _ _ b
theorem CarrierFamily.meet_le_three (d : CarrierFamily A D) (h : IsGC 7 A)
    {l : Finset Point} (hl : IsLine A l) : (l ∩ (A \ D.biUnion id)).card ≤ 3 := by
  obtain ⟨u,gu,rfl⟩ := hl
  refine (card_le_card ?_).trans (small_cap (d.small_gc h) u gu)
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨b,(mem_filter.mp a).2⟩
theorem CarrierFamily.inner_pairs (d : CarrierFamily A D) (h : IsGC 7 A) :
    (∑ l ∈ traces A, (l ∩ (A \ D.biUnion id)).card.choose 2) ≤ 15 := by
  have dis : (traces A : Set (Finset Point)).PairwiseDisjoint
      (fun l => powersetCard 2 (l ∩ (A \ D.biUnion id))) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro p pa pb
    have z := card_le_card (subset_inter
      ((mem_powersetCard.mp pa).1.trans inter_subset_left)
      ((mem_powersetCard.mp pb).1.trans inter_subset_left))
    rw [(mem_powersetCard.mp pa).2] at z
    exact absurd (z.trans ((trace_mem.mp ha).overlap (trace_mem.mp hb) ne)) (by decide)
  have bound : (traces A).biUnion (fun l => powersetCard 2 (l ∩ (A \ D.biUnion id))) ⊆
      powersetCard 2 (A \ D.biUnion id) := by
    intro p hp
    obtain ⟨l,_,hp⟩ := mem_biUnion.mp hp
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨sub.trans inter_subset_right,size⟩
  have b := card_le_card bound
  rw [card_biUnion dis] at b
  simp only [card_powersetCard,d.off_card h] at b
  exact b.trans (by decide)
theorem CarrierFamily.mate (d : CarrierFamily A D) (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) {x : Point} (hx : x ∈ A \ D.biUnion id)
    {l : Finset Point} (hl : l ∈ S x) (ld : l ∉ D) :
    ∃ k ∈ S x, ∀ y ∈ A \ D.biUnion id, y ≠ x → y ∈ l ∨ y ∈ k := by
  have hs := cov x (mem_sdiff.mp hx).1
  have inc := maximal_users h cov d.1 d.2.1 d.2.2 x hx
  have two : ((S x \ D).erase l).card = 1 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hl,ld⟩),card_sdiff_of_subset inc,hs.1,d.1]
  obtain ⟨k,hk⟩ := card_eq_one.mp two
  have km : k ∈ (S x \ D).erase l := by rw [hk]; exact mem_singleton_self _
  refine ⟨k,(mem_sdiff.mp (mem_erase.mp km).2).1,fun y hy ne => ?_⟩
  have m : y ∈ (S x).biUnion id := by
    rw [hs.2.2]; exact mem_erase.mpr ⟨ne,(mem_sdiff.mp hy).1⟩
  obtain ⟨t,ht,yt⟩ := mem_biUnion.mp m
  by_cases e : t = l
  · exact Or.inl (e ▸ yt)
  have td : t ∉ D := fun td => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨t,td,yt⟩)
  have tk : t ∈ (S x \ D).erase l := mem_erase.mpr ⟨e,mem_sdiff.mpr ⟨ht,td⟩⟩
  rw [hk,mem_singleton] at tk
  exact Or.inr (tk ▸ yt)
theorem CarrierFamily.used_meets (d : CarrierFamily A D) (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) {x : Point} (hx : x ∈ A \ D.biUnion id)
    {l : Finset Point} (hl : l ∈ S x) (ld : l ∉ D) :
    2 ≤ (l ∩ (A \ D.biUnion id)).card := by
  obtain ⟨k,hk,co⟩ := d.mate h cov hx hl ld
  have sub : (A \ D.biUnion id).erase x ⊆
      (l ∩ (A \ D.biUnion id)) ∪ (k ∩ (A \ D.biUnion id)) := by
    intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    exact mem_union.mpr ((co y hy ne).imp (fun a => mem_inter.mpr ⟨a,hy⟩)
      (fun a => mem_inter.mpr ⟨a,hy⟩))
  have b := (card_le_card sub).trans (card_union_le _ _)
  have m := d.meet_le_three h ((cov x (mem_sdiff.mp hx).1).2.1 k hk)
  rw [card_erase_of_mem hx,d.off_card h] at b
  omega
theorem CarrierFamily.pair_user (d : CarrierFamily A D) (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (ld : l ∉ D)
    (two : (l ∩ (A \ D.biUnion id)).card = 2) :
    (users A S l ∩ (A \ D.biUnion id)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xu,xb⟩ := mem_inter.mp hx
  obtain ⟨yu,yb⟩ := mem_inter.mp hy
  have xl := (mem_filter.mp xu).2
  have yl := (mem_filter.mp yu).2
  have hsx := cov x (mem_sdiff.mp xb).1
  have hsy := cov y (mem_sdiff.mp yb).1
  by_contra ne
  obtain ⟨k,hk,ck⟩ := d.mate h cov xb xl ld
  obtain ⟨m,hm,cm⟩ := d.mate h cov yb yl ld
  let R := ((A \ D.biUnion id) \ l).erase x |>.erase y
  have rest : R ⊆ k ∩ m := by
    intro z hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨zb,zl⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨(ck z zb zx).resolve_left zl,(cm z zb zy).resolve_left zl⟩
  have big : 2 ≤ R.card := by
    have a := card_sdiff_add_card_inter (A \ D.biUnion id) l
    rw [inter_comm,two,d.off_card h] at a
    have p1 := pred_card_le_card_erase (s := (A \ D.biUnion id) \ l) (a := x)
    have p2 := pred_card_le_card_erase (s := ((A \ D.biUnion id) \ l).erase x) (a := y)
    unfold R
    omega
  have same : k = m := by
    by_contra dif
    have := (hsx.2.1 k hk).overlap (hsy.2.1 m hm) dif
    have := card_le_card rest
    omega
  have bad := (cm x xb ne).resolve_left (cover_off hsx xl)
  exact cover_off hsx hk (same ▸ bad)
def silent (A : Finset Point) (S : Point → Finset (Finset Point)) (D : Finset (Finset Point)) :=
  (traces A).filter fun l => (l ∩ (A \ D.biUnion id)).card = 2 ∧
    Disjoint (users A S l) (A \ D.biUnion id)
theorem silent_card (h : IsGC 7 A) (_c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (d : CarrierFamily A D) : (silent A S D).card ≤ 3 := by
  let B := A \ D.biUnion id
  have local_bound (l) (hl : l ∈ traces A) :
      (if (l ∩ B).card = 2 ∧ Disjoint (users A S l) B then 1 else 0) +
        (if l ∉ D then (users A S l ∩ B).card else 0) ≤ (l ∩ B).card.choose 2 := by
    have ll := trace_mem.mp hl
    have m : (l ∩ B).card ≤ 3 := d.meet_le_three h ll
    by_cases ld : l ∈ D
    · have z : (l ∩ B).card = 0 := by
        rw [card_eq_zero,← disjoint_iff_inter_eq_empty,disjoint_left]
        exact fun x xl xb => (mem_sdiff.mp xb).2 (mem_biUnion.mpr ⟨l,ld,xl⟩)
      simp [ld,z]
    simp only [ld,not_false_eq_true,if_true]
    by_cases e : (users A S l ∩ B).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨xu,xb⟩ := mem_inter.mp hx
      have lo : 2 ≤ (l ∩ B).card := d.used_meets h cov xb (mem_filter.mp xu).2 ld
      have nd : ¬ Disjoint (users A S l) B := fun q => disjoint_left.mp q xu xb
      rw [if_neg (fun q => nd q.2),zero_add]
      by_cases two : (l ∩ B).card = 2
      · rw [two]; exact d.pair_user h cov ld two
      have three : (l ∩ B).card = 3 := by omega
      have su := d.side_users h cov ll (by rw [inter_comm]; exact three)
      rw [three,inter_comm,su]
      have a := card_sdiff_add_card_inter (A \ D.biUnion id) l
      rw [inter_comm,d.off_card h] at a
      change _ + (l ∩ B).card = 6 at a
      have : Nat.choose 3 2 = 3 := rfl
      omega
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,add_zero]
    split
    · rename_i q; rw [q.1]; decide
    · exact Nat.zero_le _
  have total : ∑ l ∈ traces A, (if l ∉ D then (users A S l ∩ B).card else 0) = 12 := by
    calc
      _ = ∑ l ∈ traces A, ∑ x ∈ B, if l ∈ S x \ D then 1 else 0 := by
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        split
        · rename_i ld
          congr 1; ext x
          simp only [users,mem_inter,mem_filter,mem_sdiff,B]
          tauto
        · rename_i ld
          rw [not_not] at ld
          exact (card_eq_zero.mpr (filter_eq_empty_iff.mpr
            fun x _ q => (mem_sdiff.mp q).2 ld)).symm
      _ = ∑ x ∈ B, 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun x hx => ?_
        have hs := cov x (mem_sdiff.mp hx).1
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        have e : (traces A).filter (fun l => l ∈ S x \ D) = S x \ D := by
          ext l
          rw [mem_filter,trace_mem]
          exact ⟨And.right,fun q => ⟨hs.2.1 l (mem_sdiff.mp q).1,q⟩⟩
        rw [e,card_sdiff_of_subset (maximal_users h cov d.1 d.2.1 d.2.2 x hx),hs.1,d.1]
      _ = 12 := by rw [sum_const,smul_eq_mul]; unfold B; rw [d.off_card h]
  have s := (sum_le_sum local_bound).trans (d.inner_pairs h)
  rw [sum_add_distrib,total,← sum_filter,sum_const,smul_eq_mul,mul_one] at s
  change (silent A S D).card + 12 ≤ 15 at s
  omega
def crossings (A : Finset Point) (C : Finset (Finset (Finset Point))) (l : Finset Point) : ℕ :=
  (C.filter fun D => (l ∩ (A \ D.biUnion id)).card = 2).card
theorem CarrierFamily.own (_d : CarrierFamily A D) {l : Finset Point} (ld : l ∈ D) :
    (l ∩ (A \ D.biUnion id)).card = 0 := by
  rw [card_eq_zero,← disjoint_iff_inter_eq_empty,disjoint_left]
  exact fun x xl xb => (mem_sdiff.mp xb).2 (mem_biUnion.mpr ⟨l,ld,xl⟩)
theorem carrier_cross (h : IsGC 7 A) (c : Capped A 6) (d : CarrierFamily A D)
    (e : CarrierFamily A E) (ne : D ≠ E) {l : Finset Point} (hl : l ∈ D) :
    (l ∩ (A \ E.biUnion id)).card = 1 ∨ (l ∩ (A \ E.biUnion id)).card = 2 := by
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  obtain ⟨t,_,two,one,_⟩ := rect_blank_profile h c d e ne cov
  by_cases q : l = t
  · exact Or.inr (q ▸ two)
  · exact Or.inl (one l (mem_erase.mpr ⟨q,hl⟩))
theorem crossings_sum (h : IsGC 7 A) (c : Capped A 6) (fam : ∀ D ∈ C, CarrierFamily A D) :
    ∑ l ∈ C.biUnion id, crossings A C l = C.card*(C.card-1) := by
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  have dis : (C : Set (Finset (Finset Point))).PairwiseDisjoint id :=
    fun {_} hd {_} he ne => (carrier_pair h c (fam _ hd) (fam _ he) ne).1
  have one (D) (hd : D ∈ C) : ∑ l ∈ D, crossings A C l = C.card-1 := by
    unfold crossings
    simp only [card_filter]
    rw [sum_comm,← add_sum_erase _ _ hd]
    have z : (∑ l ∈ D, if (l ∩ (A \ D.biUnion id)).card = 2 then 1 else 0) = 0 :=
      sum_eq_zero fun l hl => by rw [(fam D hd).own hl]; rfl
    have o (E) (he : E ∈ C.erase D) :
        (∑ l ∈ D, if (l ∩ (A \ E.biUnion id)).card = 2 then 1 else 0) = 1 := by
      obtain ⟨ne,he⟩ := mem_erase.mp he
      obtain ⟨t,ht,two,one,_⟩ := rect_blank_profile h c (fam D hd) (fam E he) (Ne.symm ne) cov
      rw [← add_sum_erase _ _ ht,if_pos two,
        sum_eq_zero (fun l hl => by rw [one l hl]; rfl),add_zero]
    rw [z,sum_congr rfl o,sum_const,smul_eq_mul,card_erase_of_mem hd]
    omega
  rw [sum_biUnion dis]
  simp only [id_eq]
  rw [sum_congr rfl one,sum_const,smul_eq_mul]
theorem crossings_exterior (h : IsGC 7 A) (c : Capped A 6) (fam : ∀ D ∈ C, CarrierFamily A D)
    {l : Finset Point} (hl : l ∈ C.biUnion id) :
    (l ∩ exterior A C).card + crossings A C l + C.card = 7 := by
  obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
  change l ∈ D at ld
  have ll := (fam D hd).2.1 l ld
  have dis : (C : Set (Finset (Finset Point))).PairwiseDisjoint
      (fun E => l ∩ (A \ E.biUnion id)) := fun {_} hd {_} he ne =>
    ((carrier_pair h c (fam _ hd) (fam _ he) ne).2.1).mono inter_subset_right inter_subset_right
  have e : l ∩ exterior A C = l \ C.biUnion (fun E => l ∩ (A \ E.biUnion id)) := by
    ext x
    have sb : x ∈ l → x ∈ A := fun q => ll.1.sub q
    simp only [exterior,mem_inter,mem_sdiff,mem_biUnion,not_exists,not_and]
    grind
  have sub : C.biUnion (fun E => l ∩ (A \ E.biUnion id)) ⊆ l :=
    biUnion_subset.mpr fun _ _ => inter_subset_left
  have t := card_sdiff_add_card_eq_card sub
  rw [← e,card_biUnion dis,ll.2,← add_sum_erase _ _ hd,(fam D hd).own ld] at t
  have o (E) (he : E ∈ C.erase D) : (l ∩ (A \ E.biUnion id)).card =
      1 + if (l ∩ (A \ E.biUnion id)).card = 2 then 1 else 0 := by
    obtain ⟨ne,he⟩ := mem_erase.mp he
    rcases carrier_cross h c (fam D hd) (fam E he) (Ne.symm ne) ld with q | q <;> rw [q] <;> rfl
  rw [sum_congr rfl o,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hd] at t
  have k : crossings A C l =
      ∑ E ∈ C.erase D, if (l ∩ (A \ E.biUnion id)).card = 2 then 1 else 0 := by
    rw [crossings,card_filter,← add_sum_erase _ _ hd,(fam D hd).own ld]
    simp
  have pos := card_pos.mpr ⟨D,hd⟩
  omega
theorem double_unused (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) (hd : D ∈ C) (he : E ∈ C) {l : Finset Point}
    (ld : l ∈ D) (two : (l ∩ (A \ E.biUnion id)).card = 2) {x : Point} (hx : l ∈ S x)
    (xd : x ∈ D.biUnion id) : x ∉ E.biUnion id := by
  intro xe
  have ne : D ≠ E := by
    rintro rfl
    rw [(fam D hd).own ld] at two
    omega
  have ll := (fam D hd).2.1 l ld
  refine exceptional_carrier h c (fam D hd) (fam E he) ne ld ?_ cov xd xe hx
  have eq : l ∩ (A \ E.biUnion id) = l \ E.biUnion id := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,ll.1.sub q.1,q.2⟩⟩
  have a := card_sdiff_add_card_inter l (E.biUnion id)
  rw [← eq,two,ll.2] at a
  omega
theorem crossings_unused (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {l : Finset Point} (hl : l ∈ C.biUnion id)
    {x : Point} (hx : x ∈ exterior A C) (use : l ∈ S x) : crossings A C l = 0 := by
  obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun E he two => ?_)
  exact double_unused h c cov fam hd he ld two use (exterior_sub D hd hx) (exterior_sub E he hx)
theorem crossings_active (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {l : Finset Point} (hl : l ∈ C.biUnion id)
    (hd : D ∈ C) (two : (l ∩ (A \ D.biUnion id)).card = 2)
    (act : ¬ Disjoint (users A S l) (A \ D.biUnion id)) : crossings A C l = 1 := by
  obtain ⟨x,xu,xb⟩ := not_disjoint_iff.mp act
  obtain ⟨G,hg,lg⟩ := mem_biUnion.mp hl
  have use := (mem_filter.mp xu).2
  have other (E) (he : E ∈ C) (ne : E ≠ D) : x ∈ E.biUnion id := by
    by_contra no
    exact disjoint_left.mp (carrier_pair h c (fam E he) (fam D hd) ne).2.1
      (mem_sdiff.mpr ⟨(mem_sdiff.mp xb).1,no⟩) xb
  have gd : G ≠ D := by
    rintro rfl
    rw [(fam G hg).own lg] at two
    omega
  refine card_eq_one.mpr ⟨D,?_⟩
  ext E
  rw [mem_filter,mem_singleton]
  refine ⟨fun q => ?_,fun q => q ▸ ⟨hd,two⟩⟩
  by_contra ne
  exact double_unused h c cov fam hg q.1 lg q.2 use (other G hg gd) (other E q.1 ne)
theorem crossings_le (fam : ∀ D ∈ C, CarrierFamily A D) {l : Finset Point}
    (hl : l ∈ C.biUnion id) : crossings A C l + 1 ≤ C.card := by
  obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
  refine card_lt_card (filter_ssubset.mpr ⟨D,hd,?_⟩)
  rw [(fam D hd).own ld]
  decide
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A : Finset Point} {S : Point → Finset (Finset Point)}
  {D E : Finset (Finset Point)} {C : Finset (Finset (Finset Point))}
def plain (A : Finset Point) (C : Finset (Finset (Finset Point))) := linesOf A 6 \ C.biUnion id
def carrierUses (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) : ℕ :=
  ∑ x ∈ exterior A C, (S x ∩ C.biUnion id).card
def innerUses (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) : ℕ :=
  ∑ l ∈ plain A C, (users A S l \ exterior A C).card
def sideHits (A : Finset Point) (C : Finset (Finset (Finset Point))) : ℕ :=
  ∑ D ∈ C, ((plain A C).filter fun l => (l ∩ (A \ D.biUnion id)).card = 3).card
def missedPairs (A : Finset Point) (C : Finset (Finset (Finset Point))) : ℕ :=
  ∑ L ∈ C.biUnion id, ((plain A C).filter fun l => Disjoint L l).card
def activeJoins (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) : ℕ :=
  ∑ D ∈ C, ((C.biUnion id).filter fun l => (l ∩ (A \ D.biUnion id)).card = 2 ∧
    ¬ Disjoint (users A S l) (A \ D.biUnion id)).card
theorem mem_plain {l : Finset Point} :
    l ∈ plain A C ↔ IsLine A l ∧ l.card = 6 ∧ l ∉ C.biUnion id := by
  rw [plain,mem_sdiff,linesOf,mem_filter,trace_mem,and_assoc]
theorem plain_off {l : Finset Point} (hl : l ∈ plain A C) (hd : D ∈ C) : l ∉ D :=
  fun q => (mem_plain.mp hl).2.2 (mem_biUnion.mpr ⟨D,hd,q⟩)
theorem uses_swap {U : Finset Point} (sub : U ⊆ A) (T : Finset (Finset Point)) :
    ∑ x ∈ U, (S x ∩ T).card = ∑ l ∈ T, (users A S l ∩ U).card := by
  calc
    _ = ∑ x ∈ U, ∑ l ∈ T, if l ∈ S x then 1 else 0 := sum_congr rfl fun x _ => by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,inter_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1; ext x
      simp only [users,mem_filter,mem_inter]
      exact ⟨fun q => ⟨⟨sub q.1,q.2⟩,q.1⟩,fun q => ⟨q.2,q.1.2⟩⟩
theorem exterior_single (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {l : Finset Point} (hl : l ∈ C.biUnion id) :
    (users A S l ∩ exterior A C).card ≤ 1 := by
  obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
  have d := fam D hd
  exact (card_le_card (inter_subset_inter_left (exterior_sub D hd))).trans
    ((five_lines_usage h c S cov d.1 d.2.1 d.2.2).1 l ld)
theorem uses_eq : carrierUses A S C = ∑ l ∈ C.biUnion id, (users A S l ∩ exterior A C).card :=
  uses_swap sdiff_subset _
theorem active_bound (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) :
    (C.card-2)*activeJoins A S C + C.card*(C.card-1) + (C.card-1)*carrierUses A S C ≤
      (C.card-1)*(5*C.card) := by
  let a (l : Finset Point) := (C.filter fun D => (l ∩ (A \ D.biUnion id)).card = 2 ∧
    ¬ Disjoint (users A S l) (A \ D.biUnion id)).card
  have sa : activeJoins A S C = ∑ l ∈ C.biUnion id, a l := by
    simp only [activeJoins,a,card_filter]
    exact sum_comm
  have p (l) (hl : l ∈ C.biUnion id) : (C.card-2)*a l + crossings A C l +
      (C.card-1)*(users A S l ∩ exterior A C).card ≤ C.card-1 := by
    have k := crossings_le fam hl
    have le : a l ≤ crossings A C l := card_le_card fun D hd =>
      mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.1⟩
    have u := exterior_single h c cov fam hl
    by_cases e : (users A S l ∩ exterior A C).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨xu,xe⟩ := mem_inter.mp hx
      have z := crossings_unused h c cov fam hl xe (mem_filter.mp xu).2
      rw [z] at le ⊢
      rw [Nat.le_zero.mp le]
      simpa using Nat.mul_le_mul_left (C.card-1) u
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,mul_zero,add_zero]
    by_cases pos : 0 < a l
    · obtain ⟨D,hd⟩ := card_pos.mp pos
      obtain ⟨hd,two,act⟩ := mem_filter.mp hd
      have one := crossings_active h c cov fam hl hd two act
      have : a l = 1 := by omega
      rw [this,one]
      omega
    rw [Nat.eq_zero_of_not_pos pos]
    omega
  have t := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sa,← uses_eq,crossings_sum h c fam,
    sum_const,smul_eq_mul,(carrier_totals h c fam).1] at t
  rwa [mul_comm (5*C.card)] at t
theorem CarrierFamily.miss_count (d : CarrierFamily A D) {l : Finset Point} (ll : IsLine A l)
    (six : l.card = 6) (ld : l ∉ D) :
    (D.filter fun L => Disjoint L l).card + 1 = (l ∩ (A \ D.biUnion id)).card := by
  have eq : l ∩ (A \ D.biUnion id) = l \ D.biUnion id := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,ll.sub q.1,q.2⟩⟩
  have t := card_sdiff_add_card_inter l (D.biUnion id)
  have pair : (D : Set (Finset Point)).PairwiseDisjoint (fun L => l ∩ id L) := by
    intro u hu v hv ne
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    exact (rect_disjoint d u hu).mono_right
      (fun x hx => mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨Ne.symm ne,hv⟩,hx⟩)
  rw [← eq,inter_biUnion,card_biUnion pair,six] at t
  have p (L) (hL : L ∈ D) : (l ∩ id L).card + (if Disjoint L l then 1 else 0) = 1 := by
    have le := ll.overlap (d.2.1 L hL).1 (fun e => ld (e ▸ hL))
    change (l ∩ L).card + _ = 1
    split
    · rename_i q
      rw [disjoint_iff_inter_eq_empty.mp q.symm,card_empty]
    · rename_i q
      have : (l ∩ L).Nonempty := by
        rw [nonempty_iff_ne_empty]
        exact fun z => q (disjoint_iff_inter_eq_empty.mpr z).symm
      have := card_pos.mpr this
      omega
  have s := sum_congr rfl p
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,d.1] at s
  omega
theorem inner_split (h : IsGC 7 A) (c : Capped A 6) (fam : ∀ D ∈ C, CarrierFamily A D) :
    innerUses A S C =
      ∑ D ∈ C, ∑ l ∈ plain A C, (users A S l ∩ (A \ D.biUnion id)).card := by
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_biUnion fun D hd E he ne =>
    ((carrier_pair h c (fam D hd) (fam E he) ne).2.1).mono inter_subset_right inter_subset_right]
  congr 1; ext x
  simp only [exterior,users,mem_sdiff,mem_filter,mem_biUnion,mem_inter]
  grind
theorem CarrierFamily.three_users (d : CarrierFamily A D) (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (ll : IsLine A l)
    (three : (l ∩ (A \ D.biUnion id)).card = 3) :
    (users A S l ∩ (A \ D.biUnion id)).card = 3 := by
  rw [inter_comm,d.side_users h cov ll (by rw [inter_comm]; exact three)]
  have a := card_sdiff_add_card_inter (A \ D.biUnion id) l
  rw [inter_comm _ l,d.off_card h] at a
  omega
theorem sides_inner (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) : 3*sideHits A C ≤ innerUses A S C := by
  rw [inner_split h c fam,sideHits,mul_sum]
  refine sum_le_sum fun D hd => ?_
  rw [card_filter,mul_sum]
  refine sum_le_sum fun l hl => ?_
  split
  · rename_i q
    exact ((fam D hd).three_users h cov (mem_plain.mp hl).1 q).ge
  · exact Nat.zero_le _
theorem missed_bound (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) :
    missedPairs A C + sideHits A C + C.card*(C.card-1) ≤
      3*C.card + activeJoins A S C + innerUses A S C := by
  have dis : (C : Set (Finset (Finset Point))).PairwiseDisjoint id :=
    fun {_} hd {_} he ne => (carrier_pair h c (fam _ hd) (fam _ he) ne).1
  have em : missedPairs A C =
      ∑ D ∈ C, ∑ l ∈ plain A C, (D.filter fun L => Disjoint L l).card := by
    rw [missedPairs,sum_biUnion dis]
    refine sum_congr rfl fun D _ => ?_
    simp only [card_filter,id_eq]
    exact sum_comm
  have ec : C.card*(C.card-1) = ∑ D ∈ C,
      ((C.biUnion id).filter fun l => (l ∩ (A \ D.biUnion id)).card = 2).card := by
    rw [← crossings_sum h c fam]
    simp only [crossings,card_filter]
    exact sum_comm
  rw [em,ec,sideHits,activeJoins,inner_split h c fam,mul_comm 3,← smul_eq_mul C.card 3,← sum_const,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun D hd => ?_
  have d := fam D hd
  let B := A \ D.biUnion id
  have p (l) (hl : l ∈ plain A C) : (D.filter fun L => Disjoint L l).card +
      (if (l ∩ B).card = 3 then 1 else 0) ≤
      (if (l ∩ B).card = 2 ∧ Disjoint (users A S l) B then 1 else 0) +
        (users A S l ∩ B).card := by
    obtain ⟨ll,six,_⟩ := mem_plain.mp hl
    have k : _ = (l ∩ B).card := d.miss_count ll six (plain_off hl hd)
    have m : (l ∩ B).card ≤ 3 := d.meet_le_three h ll
    by_cases three : (l ∩ B).card = 3
    · have : (users A S l ∩ B).card = 3 := d.three_users h cov ll three
      rw [if_pos three]
      omega
    rw [if_neg three]
    by_cases two : (l ∩ B).card = 2
    · by_cases q : Disjoint (users A S l) B
      · rw [if_pos ⟨two,q⟩]; omega
      have : 0 < (users A S l ∩ B).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp q)
      omega
    omega
  have s := sum_le_sum p
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter] at s
  have si := silent_card h c cov d
  have cut : ((plain A C).filter fun l => (l ∩ B).card = 2 ∧ Disjoint (users A S l) B).card +
      ((C.biUnion id).filter fun l => (l ∩ B).card = 2 ∧ Disjoint (users A S l) B).card ≤ 3 := by
    rw [← card_union_of_disjoint (disjoint_filter_filter
      (show Disjoint (plain A C) (C.biUnion id) from sdiff_disjoint))]
    refine (card_le_card ?_).trans si
    intro l hl
    rcases mem_union.mp hl with q | q
    · exact mem_filter.mpr ⟨trace_mem.mpr (mem_plain.mp (mem_filter.mp q).1).1,(mem_filter.mp q).2⟩
    obtain ⟨q,r⟩ := mem_filter.mp q
    obtain ⟨E,he,le⟩ := mem_biUnion.mp q
    exact mem_filter.mpr ⟨trace_mem.mpr ((fam E he).2.1 l le).1,r⟩
  have halves := card_filter_add_card_filter_not
    (s := (C.biUnion id).filter fun l => (l ∩ B).card = 2) (fun l => Disjoint (users A S l) B)
  rw [filter_filter,filter_filter] at halves
  change _ + _ + _ ≤ _ + _ + _
  unfold B at *
  omega
theorem exterior_carriers_meet (h : IsGC 7 A) (c : Capped A 6)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (fam : ∀ D ∈ C, CarrierFamily A D)
    {x : Point} (hx : x ∈ exterior A C) {L M : Finset Point} (ls : L ∈ S x) (ms : M ∈ S x)
    (lc : L ∈ C.biUnion id) (mc : M ∈ C.biUnion id) (ne : L ≠ M) : ¬ Disjoint L M := by
  intro dis
  obtain ⟨D,hd,ld⟩ := mem_biUnion.mp lc
  obtain ⟨E,he,me⟩ := mem_biUnion.mp mc
  have e := fam E he
  have dif : D ≠ E := by
    rintro rfl
    exact ne (card_le_one.mp ((five_lines_usage h c S cov e.1 e.2.1 e.2.2).2.1 x
      (exterior_sub D hd hx)) L (mem_inter.mpr ⟨ls,ld⟩) M (mem_inter.mpr ⟨ms,me⟩))
  have ll := (fam D hd).2.1 L ld
  have k := e.miss_count ll.1 ll.2
    (fun q => disjoint_left.mp (carrier_pair h c (fam D hd) e dif).1 ld q)
  have hm : M ∈ E.filter (fun K => Disjoint K L) := mem_filter.mpr ⟨me,dis.symm⟩
  have pos := card_pos.mpr ⟨M,hm⟩
  have z := crossings_unused h c cov fam lc hx ls
  rcases carrier_cross h c (fam D hd) e dif ld with q | q
  · omega
  · exact notMem_empty E (card_eq_zero.mp z ▸ mem_filter.mpr ⟨he,q⟩)
def sixes (S : Point → Finset (Finset Point)) (x : Point) := (S x).filter fun l => l.card = 6
def excess (S : Point → Finset (Finset Point)) (x : Point) : ℕ := ∑ l ∈ S x, l.card - 35
theorem cover_size (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y)) {x : Point} (hx : x ∈ A) :
    ∑ l ∈ S x, l.card = 35 + excess S x := by
  have z := card_biUnion_le (s := S x) (t := id)
  rw [(cov x hx).2.2,card_erase_of_mem hx,h.1] at z
  change 36-1 ≤ ∑ l ∈ S x, l.card at z
  unfold excess
  omega
theorem cover_missed (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {x : Point} (hx : x ∈ exterior A C) {L : Finset Point}
    (ls : L ∈ S x) (lc : L ∈ C.biUnion id) :
    (sixes S x).card - 1 - excess S x ≤ ((plain A C).filter fun l => Disjoint L l).card := by
  have xa := (mem_sdiff.mp hx).1
  have hs := cov x xa
  let M := ((S x).erase L).filter fun l => ¬ Disjoint L l
  have hit : M.card ≤ excess S x := by
    have p (l) (_ : l ∈ (S x).erase L) :
        (l \ L).card + (if ¬ Disjoint L l then 1 else 0) ≤ l.card := by
      have a := card_sdiff_add_card_inter l L
      split
      · rename_i q
        have : 0 < (l ∩ L).card := card_pos.mpr
          (not_disjoint_iff_nonempty_inter.mp fun r => q r.symm)
        omega
      · omega
    have s := sum_le_sum p
    rw [sum_add_distrib,← card_filter] at s
    have sub : (S x).biUnion id ⊆ L ∪ ((S x).erase L).biUnion (fun l => l \ L) := by
      intro y hy
      obtain ⟨l,hl,yl⟩ := mem_biUnion.mp hy
      change y ∈ l at yl
      by_cases q : y ∈ L
      · exact mem_union_left _ q
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨l,mem_erase.mpr ⟨fun e => q (e ▸ yl),hl⟩,mem_sdiff.mpr ⟨yl,q⟩⟩)
    have b := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    rw [hs.2.2,card_erase_of_mem xa,h.1] at b
    have t := cover_size h cov xa
    rw [← add_sum_erase _ _ ls] at t
    change _ + M.card ≤ _ at s
    omega
  have sub : (sixes S x).erase L ⊆ M ∪ (plain A C).filter fun l => Disjoint L l := by
    intro l hl
    obtain ⟨ne,hl⟩ := mem_erase.mp hl
    obtain ⟨hl,six⟩ := mem_filter.mp hl
    by_cases q : Disjoint L l
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_plain.mpr ⟨hs.2.1 l hl,six,fun k => ?_⟩,q⟩)
      exact exterior_carriers_meet h c cov fam hx ls hl lc k (Ne.symm ne) q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hl⟩,q⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  have := pred_card_le_card_erase (s := sixes S x) (a := L)
  omega
theorem exterior_missed (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) :
    ∑ x ∈ exterior A C, (S x ∩ C.biUnion id).card * ((sixes S x).card - 1 - excess S x) ≤
      missedPairs A C := by
  let v (L : Finset Point) := ((plain A C).filter fun l => Disjoint L l).card
  calc
    _ ≤ ∑ x ∈ exterior A C, ∑ L ∈ S x ∩ C.biUnion id, v L := by
      refine sum_le_sum fun x hx => ?_
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun L hL =>
        cover_missed h c cov fam hx (mem_inter.mp hL).1 (mem_inter.mp hL).2
    _ = ∑ L ∈ C.biUnion id, (users A S L ∩ exterior A C).card * v L := by
      calc
        _ = ∑ x ∈ exterior A C, ∑ L ∈ C.biUnion id, if L ∈ S x then v L else 0 :=
          sum_congr rfl fun x _ => by rw [← sum_filter,filter_mem_eq_inter,inter_comm]
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun L _ => ?_
          rw [← sum_filter,sum_const,smul_eq_mul]
          congr 2; ext x
          simp only [users,mem_filter,mem_inter]
          exact ⟨fun q => ⟨⟨(mem_sdiff.mp q.1).1,q.2⟩,q.1⟩,fun q => ⟨q.2,q.1.2⟩⟩
    _ ≤ missedPairs A C := sum_le_sum fun L hL =>
      (Nat.mul_le_mul_right _ (exterior_single h c cov fam hL)).trans (one_mul _).le
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A T : Finset Point} {S : Point → Finset (Finset Point)}
  {F : Finset (Finset Point)} {C : Finset (Finset (Finset Point))}
def sizeUses (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) (m : ℕ) : ℕ :=
  ∑ l ∈ linesOf A m, (users A S l ∩ exterior A C).card
def sideLines (A : Finset Point) (C : Finset (Finset (Finset Point))) :=
  (traces A).filter fun l => ∃ D ∈ C, (l ∩ (A \ D.biUnion id)).card = 3
theorem no_external (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) (full : linesOf A 6 = C.biUnion id)
    (t : Triad A S T F) (ext : External A T) : False := by
  have short (l) (hl : l ∈ F) : (id l).card ≤ 5 := by
    have ll := t.lines cov l hl
    have cap := ll.le c
    by_contra big
    have m : l ∈ linesOf A 6 := mem_filter.mpr ⟨trace_mem.mpr ll,by simp only [id_eq] at big; omega⟩
    rw [full] at m
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (external_no_carriers h c cov t ext (fam D hd)) hl ld
  have b := card_biUnion_le.trans (sum_le_sum short)
  rw [(t.covered h cov).2,sum_const,t.six] at b
  norm_num at b
theorem side_price (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (full : linesOf A 6 = C.biUnion id)
    {l : Finset Point} (ll : IsLine A l) :
    let e := (users A S l ∩ exterior A C).card
    let s := if l ∈ sideLines A C then 1 else 0
    (l.card = 3 → e + s ≤ 1) ∧ (l.card = 4 → e + 2*s ≤ 2) ∧ (l.card = 5 → e + 3*s ≤ 4) := by
  intro e s
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have le : e + 3*s ≤ (users A S l).card := by
    unfold e s
    split
    · rename_i q
      obtain ⟨_,D,hd,three⟩ := mem_filter.mp q
      rw [mul_one,← (fam D hd).three_users h cov ll three,← card_union_of_disjoint]
      · exact card_le_card (union_subset inter_subset_left inter_subset_left)
      · refine Disjoint.mono inter_subset_right inter_subset_right ?_
        exact disjoint_left.mpr fun x xe xb => (mem_sdiff.mp xb).2 (exterior_sub D hd xe)
    · exact card_le_card inter_subset_left
  obtain ⟨-,five,four,-⟩ := sharp_users h c S cov ll
  have outer (pos : 0 < e) : ∃ x, l ∈ S x ∧ x ∈ users A S l ∧ x ∈ exterior A C := by
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨xu,xe⟩ := mem_inter.mp hx
    exact ⟨x,(mem_filter.mp xu).2,xu,xe⟩
  have s1 : s ≤ 1 := by unfold s; split <;> omega
  refine ⟨fun k => ?_,fun k => ?_,fun k => ?_⟩
  · by_cases pos : 0 < e
    · obtain ⟨x,_,xu,xe⟩ := outer pos
      have : (users A S l).card ≤ 1 := by
        by_contra two
        obtain ⟨_,D,sz,lines,rich,_,use⟩ := sharp_three h c S cov ll k.le (by omega)
        have hd := (all D).mpr ⟨sz,lines,rich⟩
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (exterior_sub D hd xe)
        exact cover_off (cov x (mem_filter.mp xu).1) (use x xu ht) xt
      omega
    · omega
  · have u := four k.le
    by_cases pos : 0 < e
    · by_cases three : (users A S l).card = 3
      · obtain ⟨x,_,xu,xe⟩ := outer pos
        obtain ⟨_,D,sz,_,_,_,use,_⟩ := sharp_four h c S cov ll k.le three.ge
        have t : Triad A S (users A S l) D := ⟨filter_subset _ _,three,sz,use⟩
        exact (no_external h c cov fam full t (t.external_of_member h c cov xu
          fun D d => exterior_sub D ((all D).mpr d) xe)).elim
      omega
    · omega
  · have := five k.le
    omega
theorem side_total (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) (full : linesOf A 6 = C.biUnion id) :
    3*C.card ≤ (sideLines A C).card ∧ ∀ l ∈ sideLines A C, 3 ≤ l.card ∧ l.card ≤ 5 := by
  have size (l) (hl : l ∈ sideLines A C) : 3 ≤ l.card ∧ l.card ≤ 5 := by
    obtain ⟨ll,D,hd,three⟩ := mem_filter.mp hl
    have lo := three.ge.trans (card_le_card inter_subset_left)
    have hi := (trace_mem.mp ll).le c
    refine ⟨lo,?_⟩
    by_contra big
    have m : l ∈ linesOf A 6 := mem_filter.mpr ⟨ll,by omega⟩
    rw [full] at m
    obtain ⟨G,hg,lg⟩ := mem_biUnion.mp m
    by_cases e : G = D
    · subst e
      rw [(fam G hg).own lg] at three
      omega
    · exact rect_side_not_carrier h c (fam G hg) (fam D hd) e three.ge lg
  refine ⟨?_,size⟩
  let P (D : Finset (Finset Point)) := (traces A).filter fun l => (l ∩ (A \ D.biUnion id)).card = 3
  have sub (D) (hd : D ∈ C) : P D ⊆ sideLines A C := fun l hl =>
    mem_filter.mpr ⟨(mem_filter.mp hl).1,D,hd,(mem_filter.mp hl).2⟩
  have dis : (C : Set (Finset (Finset Point))).PairwiseDisjoint P := by
    intro D hd G hg ne
    refine disjoint_left.mpr fun l ld lg => ?_
    have b := (size l (sub D hd ld)).2
    have a := card_le_card (union_subset (inter_subset_left (s₁ := l) (s₂ := A \ D.biUnion id))
      (inter_subset_left (s₁ := l) (s₂ := A \ G.biUnion id)))
    rw [card_union_of_disjoint (((carrier_pair h c (fam D hd) (fam G hg) ne).2.1).mono
      inter_subset_right inter_subset_right),(mem_filter.mp ld).2,(mem_filter.mp lg).2] at a
    omega
  have three (D) (hd : D ∈ C) : 3 ≤ (P D).card := by
    have d := fam D hd
    have lifts : ∀ U ∈ smallSides (A \ D.biUnion id), ∃ l, IsLine A l ∧ (A \ D.biUnion id) ∩ l = U :=
      fun U hu => by
        obtain ⟨l,a,b,_⟩ := d.lift_side h cov hu
        exact ⟨l,a,b⟩
    choose! f line eq using lifts
    refine (d.side_count h).1.trans (card_le_card_of_injOn f ?_ ?_)
    · intro U hu
      refine mem_filter.mpr ⟨trace_mem.mpr (line U hu),?_⟩
      rw [inter_comm,eq U hu]
      exact (mem_smallSides.mp hu).2
    · intro U hu V hv same
      rw [← eq U hu,← eq V hv,same]
  have a := card_le_card (biUnion_subset.mpr sub)
  rw [card_biUnion dis] at a
  have b := sum_le_sum three
  rw [sum_const,smul_eq_mul,mul_comm] at b
  exact b.trans a
theorem outer_cover (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (full : linesOf A 6 = C.biUnion id)
    {x : Point} (hx : x ∈ exterior A C) :
    let n (m : ℕ) := (S x ∩ linesOf A m).card
    n 3 + n 4 + n 5 + n 6 = 7 ∧ 35 + excess S x = 3*n 3 + 4*n 4 + 5*n 5 + 6*n 6 ∧
      n 6 ≤ excess S x + 1 := by
  intro n
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have xa := (mem_sdiff.mp hx).1
  have hs := cov x xa
  have en (m) : n m = ∑ l ∈ S x, if l.card = m then 1 else 0 := by
    rw [← card_filter]
    unfold n
    congr 1; ext l
    simp only [linesOf,mem_inter,mem_filter,trace_mem]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,hs.2.1 l q.1,q.2⟩⟩
  have size (l) (hl : l ∈ S x) : l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 := by
    have lo := IsCover.line_lower h xa hs hl
    have hi := (hs.2.1 l hl).le c
    have ne : l.card ≠ 2 := by
      intro two
      obtain ⟨T,xt,t⟩ := two_point_triad h cov xa hl two
      exact no_external h c cov fam full t (t.external_of_member h c cov xt
        fun D d => exterior_sub D ((all D).mpr d) hx)
    omega
  refine ⟨?_,?_,?_⟩
  · rw [← hs.1,card_eq_sum_ones]
    simp only [en,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rcases size l hl with q | q | q | q <;> simp [q]
  · rw [← cover_size h cov xa]
    simp only [en,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rcases size l hl with q | q | q | q <;> simp [q]
  by_cases e : (S x ∩ linesOf A 6).Nonempty
  · obtain ⟨L,hL⟩ := e
    obtain ⟨ls,lc⟩ := mem_inter.mp hL
    rw [full] at lc
    have b := cover_missed h c cov fam hx ls lc
    have z : plain A C = ∅ := sdiff_eq_empty_iff_subset.mpr full.le
    rw [z,filter_empty,card_empty] at b
    have eq : n 6 = (sixes S x).card := by rw [en,sixes,card_filter]
    omega
  · have : n 6 = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e)
    omega
theorem carrier_split (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) (full : linesOf A 6 = C.biUnion id) (five : C.card = 5) :
    let k (i : ℕ) := ((C.biUnion id).filter fun l => crossings A C l = i).card
    k 0 + k 1 + k 2 = 25 ∧ k 1 + 2*k 2 = 20 ∧ 5 ≤ k 1 ∧ carrierUses A S C ≤ k 0 := by
  intro k
  have le (l) (hl : l ∈ C.biUnion id) :
      crossings A C l = 0 ∨ crossings A C l = 1 ∨ crossings A C l = 2 := by
    have := crossings_exterior h c fam hl
    omega
  have ek (i) : k i = ∑ l ∈ C.biUnion id, if crossings A C l = i then 1 else 0 := card_filter _ _
  refine ⟨?_,?_,?_,?_⟩
  · have t := (carrier_totals h c fam).1
    rw [five,card_eq_sum_ones] at t
    rw [← show _ = 25 from t]
    simp only [ek,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rcases le l hl with q | q | q <;> simp [q]
  · have t := crossings_sum h c fam
    rw [five] at t
    rw [← show _ = 20 from t]
    simp only [ek,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rcases le l hl with q | q | q <;> simp [q]
  · have z : plain A C = ∅ := sdiff_eq_empty_iff_subset.mpr full.le
    have b := missed_bound h c cov fam
    simp only [missedPairs,sideHits,innerUses,z,filter_empty,card_empty,sum_empty,
      sum_const_zero,five] at b
    have a : activeJoins A S C ≤ k 1 := by
      rw [ek,activeJoins]
      simp only [card_filter]
      rw [sum_comm]
      refine sum_le_sum fun l hl => ?_
      rw [← card_filter]
      by_cases e : (C.filter fun D => (l ∩ (A \ D.biUnion id)).card = 2 ∧
          ¬ Disjoint (users A S l) (A \ D.biUnion id)).Nonempty
      · obtain ⟨D,hD⟩ := e
        obtain ⟨hd,two,act⟩ := mem_filter.mp hD
        have one := crossings_active h c cov fam hl hd two act
        rw [if_pos one,← one]
        exact card_le_card fun G hG =>
          mem_filter.mpr ⟨(mem_filter.mp hG).1,(mem_filter.mp hG).2.1⟩
      · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
        exact Nat.zero_le _
    omega
  · rw [ek,uses_eq]
    refine sum_le_sum fun l hl => ?_
    by_cases e : (users A S l ∩ exterior A C).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨xu,xe⟩ := mem_inter.mp hx
      rw [if_pos (crossings_unused h c cov fam hl xe (mem_filter.mp xu).2)]
      exact exterior_single h c cov fam hl
    · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
      exact Nat.zero_le _
theorem not_five_collections (h : IsGC 7 A) (cap : Capped A 6)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623)
    (limit : (linesOf A 6).card ≤ 25) : (collections A).card ≠ 5 := by
  intro five
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  have all := collection_mem A
  generalize collections A = C at five all
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  obtain ⟨total,out⟩ := carrier_totals h cap fam
  rw [five] at total out
  have full : linesOf A 6 = C.biUnion id := by
    refine (eq_of_subset_of_card_le (fun l hl => ?_) (by omega)).symm
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
    have q := (fam D hd).2.1 l ld
    exact mem_filter.mpr ⟨trace_mem.mpr q.1,q.2⟩
  obtain ⟨k25,k20,k5,kc⟩ := carrier_split h cap cov fam full five
  obtain ⟨many,short⟩ := side_total h cap cov fam full
  have esub : exterior A C ⊆ A := sdiff_subset
  have six : (exterior A C).card = 6 := by unfold exterior; omega
  have swap (m) : sizeUses A S C m = ∑ x ∈ exterior A C, (S x ∩ linesOf A m).card :=
    (uses_swap esub _).symm
  have c6 : sizeUses A S C 6 = carrierUses A S C := by rw [swap,full]; rfl
  have uses : sizeUses A S C 3 + sizeUses A S C 4 + sizeUses A S C 5 +
      carrierUses A S C = 42 := by
    rw [← c6]
    simp only [swap,← sum_add_distrib]
    rw [sum_congr rfl fun x hx => (outer_cover h cap cov all full hx).1,sum_const,six]
    rfl
  have covered : 210 + ∑ x ∈ exterior A C, excess S x = 3*sizeUses A S C 3 +
      4*sizeUses A S C 4 + 5*sizeUses A S C 5 + 6*carrierUses A S C := by
    rw [← c6]
    simp only [swap,mul_sum,← sum_add_distrib]
    rw [← sum_congr rfl fun x hx => (outer_cover h cap cov all full hx).2.1,sum_add_distrib,
      sum_const,six]
    rfl
  have overlap : carrierUses A S C ≤ ∑ x ∈ exterior A C, excess S x + 6 := by
    rw [← c6,swap]
    have b := sum_le_sum fun x hx => (outer_cover h cap cov all full hx).2.2
    rwa [sum_add_distrib,sum_const,six] at b
  let s (m : ℕ) := ∑ l ∈ linesOf A m, if l ∈ sideLines A C then 1 else 0
  have sides : (sideLines A C).card = s 3 + s 4 + s 5 := by
    have es (m) : s m = ∑ l ∈ sideLines A C, if l.card = m then 1 else 0 := by
      unfold s
      rw [← card_filter,← card_filter]
      congr 1; ext l
      simp only [linesOf,sideLines,mem_filter]
      tauto
    rw [es,es,es,← sum_add_distrib,← sum_add_distrib,card_eq_sum_ones]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨lo,hi⟩ := short l hl
    obtain q | q | q : l.card = 3 ∨ l.card = 4 ∨ l.card = 5 := by omega
    all_goals simp [q]
  have price (m a b : ℕ) (p : ∀ l, IsLine A l → l.card = m →
      (users A S l ∩ exterior A C).card + a*(if l ∈ sideLines A C then 1 else 0) ≤ b) :
      sizeUses A S C m + a*s m ≤ b*(linesOf A m).card := by
    unfold s sizeUses
    rw [mul_sum,← sum_add_distrib,mul_comm b,← smul_eq_mul (linesOf A m).card,← sum_const]
    exact sum_le_sum fun l hl => p l (trace_mem.mp (mem_filter.mp hl).1) (mem_filter.mp hl).2
  have three := price 3 1 1 fun l ll q => by
    have := (side_price h cap cov all full ll).1 q
    omega
  have four := price 4 2 2 fun l ll q => (side_price h cap cov all full ll).2.1 q
  have fives := price 5 3 4 fun l ll q => (side_price h cap cov all full ll).2.2 q
  rw [full,total] at budget
  exact GascaCount.exclude_five k25 k20 k5 kc uses covered.le overlap (by omega : 15 ≤ s 3+s 4+s 5)
    (by omega) four fives budget
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A T : Finset Point} {S : Point → Finset (Finset Point)}
  {D E F : Finset (Finset Point)} {C : Finset (Finset (Finset Point))}
def triads (A : Finset Point) (S : Point → Finset (Finset Point)) :
    Finset (Finset Point × Finset (Finset Point)) :=
  (A.powerset ×ˢ (traces A).powerset).filter fun t => Triad A S t.1 t.2 ∧ External A t.1
theorem mem_triads (cov : ∀ y ∈ A, IsCover A y (S y)) {t : Finset Point × Finset (Finset Point)} :
    t ∈ triads A S ↔ Triad A S t.1 t.2 ∧ External A t.1 := by
  rw [triads,mem_filter,mem_product,mem_powerset,mem_powerset]
  exact ⟨And.right,fun q => ⟨⟨q.1.sub,fun l hl => trace_mem.mpr (q.1.lines cov l hl)⟩,q⟩⟩
theorem triads_disjoint (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) :
    (triads A S : Set (Finset Point × Finset (Finset Point))).PairwiseDisjoint Prod.fst := by
  intro t ht u hu ne
  obtain ⟨t1,t2⟩ := (mem_triads cov).mp ht
  obtain ⟨u1,u2⟩ := (mem_triads cov).mp hu
  refine external_disjoint h c cov t1 t2 u1 u2 fun e => ne (Prod.ext e ?_)
  exact t1.unique cov (e ▸ u1)
theorem external_exterior (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (sub : T ⊆ A)
    (ext : External A T) : T ⊆ exterior A C := by
  intro x hx
  refine mem_sdiff.mpr ⟨sub hx,fun q => ?_⟩
  obtain ⟨D,hd,xb⟩ := mem_biUnion.mp q
  exact (mem_sdiff.mp xb).2 (ext D ((all D).mp hd) hx)
theorem triads_card (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    {Q : Finset (Finset Point × Finset (Finset Point))} (qs : Q ⊆ triads A S)
    {U : Finset Point} (sub : ∀ t ∈ Q, t.1 ⊆ U) : 3*Q.card ≤ U.card := by
  have a := card_le_card (biUnion_subset.mpr sub)
  rw [card_biUnion ((triads_disjoint h c cov).subset qs),
    sum_congr rfl (fun _ ht => ((mem_triads cov).mp (qs ht)).1.three),sum_const,smul_eq_mul] at a
  omega
theorem triads_exterior (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) : 3*(triads A S).card ≤ (exterior A C).card :=
  triads_card h c cov Subset.rfl fun _t ht =>
    external_exterior all ((mem_triads cov).mp ht).1.sub ((mem_triads cov).mp ht).2
theorem triad_shape (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (t : Triad A S T F) (ext : External A T) :
    (F.filter fun l => l.card = 4).card ≤ 1 ∧
    2 + (F.filter fun l => l.card = 4).card ≤
      (F.filter fun l => l.card = 6 ∧ (users A S l).card ≤ 6).card := by
  have lo := external_fixed_size h c cov t ext
  have hi (l) (hl : l ∈ F) := (t.lines cov l hl).le c
  have su (l) (hl : l ∈ F) := sharp_users h c S cov (t.lines cov l hl)
  have size (l) (hl : l ∈ F) : l.card + 2*(if l.card = 4 then 1 else 0) +
      (if l.card = 5 then 1 else 0) = 6 := by
    have := lo l hl; have := hi l hl
    split_ifs <;> omega
  have kinds (l) (hl : l ∈ F) : 1 ≤ (if l.card = 4 then 1 else 0) + (if l.card = 5 then 1 else 0) +
      (if (users A S l).card = 7 then 1 else 0) +
      (if l.card = 6 ∧ (users A S l).card ≤ 6 then 1 else 0) := by
    have := lo l hl; have := hi l hl; have := su l hl
    split_ifs <;> omega
  have priv (l) (hl : l ∈ F) : (privateNodes F l).card +
      2*(if (privateNodes F l).card = 4 then 1 else 0) ≤ 6 := by
    have := hi l hl; have := card_le_card (privateNodes_sub F l)
    split_ifs <;> omega
  have a := sum_congr rfl size
  have b := sum_le_sum kinds
  have p := sum_le_sum priv
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,t.six] at a b p
  have q := private_incidence F
  rw [(t.covered h cov).2,sum_add_distrib] at q
  have z : (F.biUnion id).card ≤ ∑ l ∈ F, l.card := card_biUnion_le
  rw [(t.covered h cov).2] at z
  have j := seven_fixed_injection h c cov t (external_partner h c cov t ext)
  omega
def fixedFours (A : Finset Point) (S : Point → Finset (Finset Point)) : ℕ :=
  ∑ t ∈ triads A S, (t.2.filter fun l => l.card = 4).card
theorem fixedFours_le (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) :
    fixedFours A S ≤ (triads A S).card := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun t ht =>
    (triad_shape h c cov ((mem_triads cov).mp ht).1 ((mem_triads cov).mp ht).2).1
def outerUses (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) : ℕ :=
  ∑ l ∈ plain A C, (users A S l ∩ exterior A C).card
theorem fixed_swap (cov : ∀ y ∈ A, IsCover A y (S y)) (P : Finset Point → Prop)
    [DecidablePred P] : ∑ t ∈ triads A S, (t.2.filter P).card =
      ∑ l ∈ traces A, if P l then ((triads A S).filter fun t => l ∈ t.2).card else 0 := by
  calc
    _ = ∑ t ∈ triads A S, ∑ l ∈ traces A, if l ∈ t.2 ∧ P l then 1 else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [← card_filter]
      congr 1; ext l
      simp only [mem_filter,trace_mem]
      exact ⟨fun q => ⟨((mem_triads cov).mp ht).1.lines cov l q.1,q⟩,And.right⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      split <;> rename_i q <;> simp [q]
theorem loss_bound (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) :
    2*innerUses A S C + 2*(triads A S).card + fixedFours A S + 2*outerUses A S C ≤
      14*(plain A C).card := by
  let P (l : Finset Point) := l.card = 6 ∧ (users A S l).card ≤ 6
  have low : 2*(triads A S).card + fixedFours A S ≤ ∑ t ∈ triads A S, (t.2.filter P).card := by
    rw [mul_comm,← smul_eq_mul,← sum_const,fixedFours,← sum_add_distrib]
    exact sum_le_sum fun t ht =>
      (triad_shape h c cov ((mem_triads cov).mp ht).1 ((mem_triads cov).mp ht).2).2
  have users_sub (l : Finset Point) (t) (ht : t ∈ (triads A S).filter fun t => l ∈ t.2) :
      t.1 ⊆ users A S l := fun x hx =>
    have q := ((mem_triads cov).mp (mem_filter.mp ht).1).1
    mem_filter.mpr ⟨q.sub hx,q.fixed x hx (mem_filter.mp ht).2⟩
  rw [fixed_swap cov P] at low
  have cut : (∑ l ∈ traces A, if P l then ((triads A S).filter fun t => l ∈ t.2).card else 0) =
      ∑ l ∈ plain A C, if P l then ((triads A S).filter fun t => l ∈ t.2).card else 0 := by
    symm
    refine sum_subset (fun l hl => trace_mem.mpr (mem_plain.mp hl).1) fun l hl no => ?_
    split
    · rename_i q
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht lt => no ?_)
      refine mem_plain.mpr ⟨trace_mem.mp hl,q.1,fun lc => ?_⟩
      obtain ⟨D,hd,ld⟩ := mem_biUnion.mp lc
      obtain ⟨u,v⟩ := (mem_triads cov).mp ht
      exact disjoint_left.mp (external_no_carriers h c cov u v ((all D).mp hd)) lt ld
    · rfl
  rw [cut] at low
  have p (l) (hl : l ∈ plain A C) :
      (if P l then ((triads A S).filter fun t => l ∈ t.2).card else 0) +
        2*((users A S l \ exterior A C).card + (users A S l ∩ exterior A C).card) ≤ 14 := by
    obtain ⟨ll,six,_⟩ := mem_plain.mp hl
    have a := card_sdiff_add_card_inter (users A S l) (exterior A C)
    have u := (sharp_users h c S cov ll).1 six.le
    have b := triads_card h c cov (filter_subset _ _) (users_sub l)
    split
    · rename_i q
      have := q.2
      omega
    · omega
  have s := sum_le_sum p
  simp only [sum_add_distrib,← mul_sum,mul_add,sum_const,smul_eq_mul] at s
  unfold innerUses outerUses
  omega
theorem twos_bound (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) :
    ∑ x ∈ exterior A C, ((S x).filter fun l => l.card = 2).card ≤ 3*(triads A S).card := by
  have p (x) (hx : x ∈ exterior A C) : ((S x).filter fun l => l.card = 2).card ≤
      ((triads A S).filter fun t => x ∈ t.1).card := by
    have xa := (mem_sdiff.mp hx).1
    by_cases e : ((S x).filter fun l => l.card = 2).card = 0
    · omega
    obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    obtain ⟨ls,two⟩ := mem_filter.mp hl
    obtain ⟨T,xt,t⟩ := two_point_triad h cov xa ls two
    have ext := t.external_of_member h c cov xt (fun D d => exterior_sub D ((all D).mpr d) hx)
    have pos : 0 < ((triads A S).filter fun t => x ∈ t.1).card :=
      card_pos.mpr ⟨(T,_),mem_filter.mpr ⟨(mem_triads cov).mpr ⟨t,ext⟩,xt⟩⟩
    have q (l) (hl : l ∈ S x) : l.card + 4*(if l.card = 2 then 1 else 0) ≤ 6 := by
      have := ((cov x xa).2.1 l hl).le c
      split <;> omega
    have s := sum_le_sum q
    rw [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,(cov x xa).1,
      cover_size h cov xa] at s
    omega
  refine (sum_le_sum p).trans ?_
  simp only [card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht => ?_
  rw [← card_filter,← ((mem_triads cov).mp ht).1.three]
  exact card_le_card fun x hx => (mem_filter.mp hx).2
def sidesOf (A : Finset Point) (C : Finset (Finset (Finset Point))) (l : Finset Point) :=
  C.filter fun D => (l ∩ (A \ D.biUnion id)).card = 3
theorem sidesOf_size (h : IsGC 7 A) (c : Capped A 6) (fam : ∀ D ∈ C, CarrierFamily A D)
    (l : Finset Point) : 3*(sidesOf A C l).card ≤ l.card := by
  have dis : (sidesOf A C l : Set (Finset (Finset Point))).PairwiseDisjoint
      (fun D => l ∩ (A \ D.biUnion id)) := fun {_} hd {_} he ne =>
    ((carrier_pair h c (fam _ (mem_filter.mp hd).1) (fam _ (mem_filter.mp he).1) ne).2.1).mono
      inter_subset_right inter_subset_right
  have a := card_le_card (biUnion_subset.mpr fun D (_ : D ∈ sidesOf A C l) =>
    (inter_subset_left : l ∩ (A \ D.biUnion id) ⊆ l))
  have three (D) (hD : D ∈ sidesOf A C l) : (l ∩ (A \ D.biUnion id)).card = 3 :=
    (mem_filter.mp hD).2
  rw [card_biUnion dis,sum_congr rfl three,sum_const,smul_eq_mul] at a
  omega
theorem sidesOf_users (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {l : Finset Point} (ll : IsLine A l)
    (pos : 0 < (sidesOf A C l).card) :
    (users A S l ∩ exterior A C).card + 3 ≤ (users A S l).card := by
  obtain ⟨D,hD⟩ := card_pos.mp pos
  obtain ⟨hd,three⟩ := mem_filter.mp hD
  rw [← (fam D hd).three_users h cov ll three,← card_union_of_disjoint]
  · exact card_le_card (union_subset inter_subset_left inter_subset_left)
  exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (mem_inter.mp hy).2).2
    (exterior_sub D hd (mem_inter.mp hx).2)
theorem three_exterior (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) {l : Finset Point} (ll : IsLine A l)
    (three : l.card = 3) (pos : 0 < (users A S l ∩ exterior A C).card) :
    (users A S l).card ≤ 1 := by
  by_contra! two
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨xu,xe⟩ := mem_inter.mp hx
  obtain ⟨_,D,n,ls,r,_,fix⟩ := sharp_three h c S cov ll three.le two
  obtain ⟨k,hk,xk⟩ := mem_biUnion.mp (exterior_sub D ((all D).mpr ⟨n,ls,r⟩) xe)
  exact cover_off (cov x (mem_filter.mp xu).1) (fix x xu hk) xk
theorem four_exterior (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) {l : Finset Point} (ll : IsLine A l)
    (four : l.card = 4) (big : 3 ≤ (users A S l ∩ exterior A C).card) :
    0 < ((triads A S).filter fun t => l ∈ t.2).card := by
  obtain ⟨n,F,sz,lf,_,_,fix,_⟩ := sharp_four h c S cov ll four.le
    (big.trans (card_le_card inter_subset_left))
  have t : Triad A S (users A S l) F := ⟨filter_subset _ _,n,sz,fix⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (users A S l ∩ exterior A C).card by omega)
  obtain ⟨xu,xe⟩ := mem_inter.mp hx
  have ext := t.external_of_member h c cov xu (fun D d => exterior_sub D ((all D).mpr d) xe)
  exact card_pos.mpr ⟨(_,F),mem_filter.mpr ⟨(mem_triads cov).mpr ⟨t,ext⟩,lf⟩⟩
theorem sides_total (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) :
    3*C.card ≤ ∑ l ∈ traces A, (sidesOf A C l).card := by
  simp only [sidesOf,card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun D hd => ?_
  rw [← card_filter]
  have lifts : ∀ T ∈ smallSides (A \ D.biUnion id),
      ∃ L, IsLine A L ∧ (A \ D.biUnion id) ∩ L = T := by
    intro T ht
    obtain ⟨L,ll,eq,_⟩ := (fam D hd).lift_side h cov ht
    exact ⟨L,ll,eq⟩
  choose! f fl eq using lifts
  refine ((fam D hd).side_count h).1.trans (card_le_card_of_injOn f ?_ ?_)
  · intro T ht
    refine mem_filter.mpr ⟨trace_mem.mpr (fl T ht),?_⟩
    rw [inter_comm,eq T ht]
    exact (mem_smallSides.mp ht).2
  · intro T ht U hu e
    rw [← eq T ht,← eq U hu,e]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A : Finset Point} {S : Point → Finset (Finset Point)}
  {C : Finset (Finset (Finset Point))}
def num (S : Point → Finset (Finset Point)) (x : Point) (m : ℕ) : ℕ :=
  ((S x).filter fun l => l.card = m).card
theorem cover_counts (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    {x : Point} (hx : x ∈ A) :
    num S x 2 + num S x 3 + num S x 4 + num S x 5 + num S x 6 = 7 ∧
    2*num S x 2 + 3*num S x 3 + 4*num S x 4 + 5*num S x 5 + 6*num S x 6 = 35 + excess S x := by
  have hs := cov x hx
  have p (l) (hl : l ∈ S x) := And.intro (IsCover.line_lower h hx hs hl) ((hs.2.1 l hl).le c)
  have a (l) (hl : l ∈ S x) : (if l.card = 2 then 1 else 0) + (if l.card = 3 then 1 else 0) +
      (if l.card = 4 then 1 else 0) + (if l.card = 5 then 1 else 0) +
      (if l.card = 6 then 1 else 0) = 1 := by
    have := p l hl
    split_ifs <;> omega
  have b (l) (hl : l ∈ S x) : 2*(if l.card = 2 then 1 else 0) +
      3*(if l.card = 3 then 1 else 0) + 4*(if l.card = 4 then 1 else 0) +
      5*(if l.card = 5 then 1 else 0) + 6*(if l.card = 6 then 1 else 0) = l.card := by
    have := p l hl
    split_ifs <;> omega
  have sa := sum_congr rfl a
  have sb := sum_congr rfl b
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,hs.1,mul_one] at sa sb
  rw [cover_size h cov hx] at sb
  exact ⟨sa,sb⟩
theorem exterior_carriers (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {x : Point} (hx : x ∈ exterior A C) :
    (S x ∩ C.biUnion id).card ≤ C.card := by
  rw [inter_biUnion]
  refine card_biUnion_le.trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun D hd => ?_
  have d := fam D hd
  exact (five_lines_usage h c S cov d.1 d.2.1 d.2.2).2.1 x (exterior_sub D hd hx)
theorem cover_price (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (three : C.card ≤ 3)
    {x : Point} (hx : x ∈ exterior A C) :
    189 + 70*(S x ∩ C.biUnion id).card + (∑ t ∈ (triads A S).filter fun t => x ∈ t.1,
        (105 + 21*(t.2.filter fun l => l.card = 4).card)) ≤
      24*excess S x + 102*num S x 4 + 57*num S x 5 +
        36*((S x ∩ C.biUnion id).card*(num S x 6 - 1 - excess S x)) +
        24*num S x 2 + 33*num S x 6 := by
  have xa := (mem_sdiff.mp hx).1
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  obtain ⟨n,s⟩ := cover_counts h c cov xa
  have a := (exterior_carriers h c cov fam hx).trans three
  have weight : 3*num S x 6 + num S x 4 + 2*num S x 5 = 14 + num S x 2 + excess S x := by omega
  rcases ((triads A S).filter fun t => x ∈ t.1).eq_empty_or_nonempty with e | ⟨t,ht⟩
  · rw [e,sum_empty]
    exact GascaCount.local_price _ _ _ _ _ _ a weight
  obtain ⟨tm,xt⟩ := mem_filter.mp ht
  obtain ⟨tr,ext⟩ := (mem_triads cov).mp tm
  have single : (triads A S).filter (fun t => x ∈ t.1) = {t} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨ht,fun u hu => ?_⟩
    by_contra ne
    obtain ⟨um,xu⟩ := mem_filter.mp hu
    exact disjoint_left.mp (triads_disjoint h c cov um tm ne) xu xt
  rw [single,sum_singleton]
  have sub := tr.fixed x xt
  have four : (t.2.filter fun l => l.card = 4).card ≤ num S x 4 :=
    card_le_card (filter_subset_filter _ sub)
  have dis : Disjoint t.2 (S x ∩ C.biUnion id) := by
    refine disjoint_left.mpr fun l lt lc => ?_
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp (mem_inter.mp lc).2
    exact disjoint_left.mp (external_no_carriers h c cov tr ext (fam D hd)) lt ld
  have big : t.2 ∪ (S x ∩ C.biUnion id) ⊆ ((S x).filter fun l => l.card = 6) ∪
      ((S x).filter fun l => l.card = 4) ∪ ((S x).filter fun l => l.card = 5) := by
    intro l hl
    have q : l ∈ S x ∧ 4 ≤ l.card := by
      rcases mem_union.mp hl with q | q
      · exact ⟨sub q,external_fixed_size h c cov tr ext l q⟩
      obtain ⟨D,hd,ld⟩ := mem_biUnion.mp (mem_inter.mp q).2
      have := ((fam D hd).2.1 l ld).2
      exact ⟨(mem_inter.mp q).1,by omega⟩
    have := ((cov x xa).2.1 l q.1).le c
    simp only [mem_union,mem_filter]
    have : l.card = 6 ∨ l.card = 4 ∨ l.card = 5 := by omega
    tauto
  have large := (card_le_card big).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_union_of_disjoint dis,tr.six] at large
  have := GascaCount.triad_price _ _ _ _ _ _ _ weight large four
  omega
theorem local_total (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (three : C.card ≤ 3) :
    189*(exterior A C).card + 70*carrierUses A S C + 315*(triads A S).card +
        63*fixedFours A S ≤
      24*(∑ x ∈ exterior A C, excess S x) + 102*(∑ x ∈ exterior A C, num S x 4) +
        57*(∑ x ∈ exterior A C, num S x 5) + 36*(∑ x ∈ exterior A C,
          (S x ∩ C.biUnion id).card*(num S x 6 - 1 - excess S x)) +
        24*(∑ x ∈ exterior A C, num S x 2) + 33*(∑ x ∈ exterior A C, num S x 6) := by
  have s := sum_le_sum fun x hx => cover_price h c cov all three (x := x) hx
  have bonus : (∑ x ∈ exterior A C, ∑ t ∈ (triads A S).filter fun t => x ∈ t.1,
      (105 + 21*(t.2.filter fun l => l.card = 4).card)) =
      315*(triads A S).card + 63*fixedFours A S := by
    simp only [sum_filter]
    rw [sum_comm,fixedFours,mul_sum,mul_comm 315,← smul_eq_mul _ 315,← sum_const,
      ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨tr,ext⟩ := (mem_triads cov).mp ht
    have e : (exterior A C).filter (fun x => x ∈ t.1) = t.1 := by
      rw [filter_mem_eq_inter]
      exact inter_eq_right.mpr (external_exterior all tr.sub ext)
    rw [← sum_filter,e,sum_const,smul_eq_mul,tr.three]
    ring
  rw [sum_add_distrib,bonus] at s
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at s
  unfold carrierUses
  linarith only [s]
theorem num_sum (cov : ∀ y ∈ A, IsCover A y (S y)) (m : ℕ) :
    ∑ x ∈ exterior A C, num S x m = ∑ l ∈ linesOf A m, (users A S l ∩ exterior A C).card := by
  rw [← uses_swap (show exterior A C ⊆ A from sdiff_subset)]
  refine sum_congr rfl fun x hx => ?_
  rw [num]
  congr 1; ext l
  simp only [linesOf,mem_filter,mem_inter,trace_mem]
  exact ⟨fun q => ⟨q.1,(cov x (mem_sdiff.mp hx).1).2.1 l q.1,q.2⟩,fun q => ⟨q.1,q.2.2⟩⟩
theorem carriers_rich (fam : ∀ D ∈ C, CarrierFamily A D) : C.biUnion id ⊆ linesOf A 6 := by
  intro l hl
  obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
  exact mem_filter.mpr ⟨trace_mem.mpr ((fam D hd).2.1 l ld).1,((fam D hd).2.1 l ld).2⟩
theorem rich_count (h : IsGC 7 A) (c : Capped A 6) (fam : ∀ D ∈ C, CarrierFamily A D) :
    (plain A C).card + 5*C.card = (linesOf A 6).card := by
  rw [← (carrier_totals h c fam).1]
  exact card_sdiff_add_card_eq_card (carriers_rich fam)
theorem sixes_sum (cov : ∀ y ∈ A, IsCover A y (S y)) (fam : ∀ D ∈ C, CarrierFamily A D) :
    ∑ x ∈ exterior A C, num S x 6 = outerUses A S C + carrierUses A S C := by
  rw [num_sum cov,uses_eq,outerUses]
  exact (sum_sdiff (carriers_rich fam)).symm
theorem sideHits_eq (h : IsGC 7 A) (c : Capped A 6) (fam : ∀ D ∈ C, CarrierFamily A D) :
    ∑ l ∈ linesOf A 6, (sidesOf A C l).card = sideHits A C := by
  have z : ∑ l ∈ C.biUnion id, (sidesOf A C l).card = 0 := by
    refine sum_eq_zero fun l hl => ?_
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp hl
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun E he q => ?_)
    by_cases e : D = E
    · subst e
      rw [(fam D hd).own ld] at q
      omega
    rcases carrier_cross h c (fam D hd) (fam E he) e ld with r | r <;> omega
  rw [← sum_sdiff (carriers_rich fam),z,add_zero]
  simp only [sidesOf,sideHits,card_filter]
  exact sum_comm
theorem line_charge (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) {l : Finset Point} (ll : IsLine A l) :
    56*(if l.card = 3 then (users A S l ∩ exterior A C).card else 0) +
      98*(if l.card = 4 then (users A S l ∩ exterior A C).card else 0) +
      91*(if l.card = 5 then (users A S l ∩ exterior A C).card else 0) +
      560*(if l.card = 6 then 1 else 0) + 56*(sidesOf A C l).card ≤
    28*cost l + 98*(if l.card = 4 then ((triads A S).filter fun t => l ∈ t.2).card else 0) +
      56*(if l.card = 6 then (sidesOf A C l).card else 0) := by
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have cap := ll.le c
  obtain ⟨_,five,four,_⟩ := sharp_users h c S cov ll
  have sz := sidesOf_size h c fam l
  have su := sidesOf_users h cov fam ll
  have three := three_exterior h c cov all ll
  have fe := four_exterior h c cov all ll
  have sub : (users A S l ∩ exterior A C).card ≤ (users A S l).card :=
    card_le_card inter_subset_left
  unfold cost
  generalize (sidesOf A C l).card = s at *
  generalize (users A S l ∩ exterior A C).card = e at *
  generalize (users A S l).card = u at *
  generalize ((triads A S).filter fun t => l ∈ t.2).card = v at *
  split_ifs <;> omega
theorem charge_total (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623) :
    56*(∑ x ∈ exterior A C, num S x 3) + 98*(∑ x ∈ exterior A C, num S x 4) +
      91*(∑ x ∈ exterior A C, num S x 5) + 560*(plain A C).card + 2968*C.card ≤
      28*623 + 98*fixedFours A S + 56*sideHits A C := by
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have s := sum_le_sum fun l hl => line_charge h c cov all (trace_mem.mp hl)
  have t := sides_total h cov fam
  have r := rich_count h c fam
  rw [← sideHits_eq h c fam,num_sum cov,num_sum cov,num_sum cov,fixedFours,fixed_swap cov]
  simp only [linesOf] at r budget ⊢
  have k := cost_eq A
  simp only [linesOf] at k
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,mul_one] at s ⊢
  omega
theorem three_collections_impossible (h : IsGC 7 A) (c : Capped A 6)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623)
    (limit : (linesOf A 6).card ≤ 25) : (collections A).card ≠ 3 := by
  intro three
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  have all := collection_mem A
  have fam (D) (hd : D ∈ collections A) := (all D).mp hd
  have active := active_bound h c cov fam
  have missed := missed_bound h c cov fam
  have loss := loss_bound h c cov all
  have rich := rich_count h c fam
  have count : (exterior A (collections A)).card + 6*(collections A).card = 36 :=
    (carrier_totals h c fam).2
  have local_sum := local_total h c cov all three.le
  have charge := charge_total h c cov all budget
  have miss : _ ≤ missedPairs A (collections A) := exterior_missed h c cov fam
  have six := sixes_sum cov fam
  have sizes : (∑ x ∈ exterior A (collections A), num S x 3) +
        (∑ x ∈ exterior A (collections A), num S x 4) +
        (∑ x ∈ exterior A (collections A), num S x 5) +
        (∑ x ∈ exterior A (collections A), num S x 2) +
        (∑ x ∈ exterior A (collections A), num S x 6) =
          7*(exterior A (collections A)).card ∧
      3*(∑ x ∈ exterior A (collections A), num S x 6) +
        (∑ x ∈ exterior A (collections A), num S x 4) +
        2*(∑ x ∈ exterior A (collections A), num S x 5) =
          14*(exterior A (collections A)).card +
          (∑ x ∈ exterior A (collections A), num S x 2) +
          ∑ x ∈ exterior A (collections A), excess S x := by
    constructor
    · rw [mul_comm,← smul_eq_mul,← sum_const]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have := cover_counts h c cov (mem_sdiff.mp hx).1
      omega
    · rw [mul_comm 14,← smul_eq_mul _ 14,← sum_const]
      simp only [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have := cover_counts h c cov (mem_sdiff.mp hx).1
      omega
  rw [three] at active missed rich count charge
  have hy : outerUses A S (collections A) ≤ 7*(plain A (collections A)).card := by omega
  have score := GascaCount.price_sum (H := 7*(plain A (collections A)).card -
    outerUses A S (collections A)) sizes.1 sizes.2 (c := carrierUses A S (collections A))
    (q := (plain A (collections A)).card) (by omega) (twos_bound h c cov all) miss local_sum charge
  exact GascaCount.exclude_up_to_three 3 _ _ _ _ _ _ (innerUses A S (collections A)) _ _
    le_rfl count (by omega) (fun _ => by omega) (by omega) (fixedFours_le h c cov)
    (triads_exterior h c cov all) (by omega) (sides_inner h c cov fam)
    ⟨fun q => by omega,fun _ => by omega⟩ score
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem family_range {n : ℕ} {A Y : Finset Point} (h : IsGC n A) {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] Curve)
    (deg : ∀ v, (f v).totalDegree ≤ n) (van : ∀ v, ∀ p ∈ A, p ∉ Y → valAt p (f v) = 0) :
    (Y.card < finrank ℝ V → ∃ v ≠ 0, f v = 0) ∧
    (Function.Injective f → finrank ℝ V = Y.card → ∀ P : Curve, P.totalDegree ≤ n →
      (∀ p ∈ A, p ∉ Y → valAt p P = 0) → ∃ v, f v = P) := by
  let g : V →ₗ[ℝ] (↥Y → ℝ) := LinearMap.pi fun y => (valAt y.val).toLinearMap.comp f
  have ker (v : V) (w : Curve) (dw : w.totalDegree ≤ n) (zw : ∀ p ∈ A, p ∉ Y → valAt p w = 0)
      (e : ∀ y : ↥Y, valAt y.val (f v) = valAt y.val w) : f v = w := by
    rw [← sub_eq_zero]
    apply vanishing_zero h
    · exact (totalDegree_sub _ _).trans (max_le (deg v) dw)
    intro p hp
    rw [map_sub,sub_eq_zero]
    by_cases py : p ∈ Y
    · exact e ⟨p,py⟩
    rw [van v p hp py,zw p hp py]
  have dimY : finrank ℝ (↥Y → ℝ) = Y.card := by rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
  constructor
  · intro lt
    have ni : ¬ Function.Injective g := fun i => by
      have := LinearMap.finrank_le_finrank_of_injective i
      omega
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at ni
    push Not at ni
    obtain ⟨v,hv,nz⟩ := ni
    refine ⟨v,nz,ker v 0 (by simp) (by simp) fun y => ?_⟩
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  intro inj e P dP zP
  have gi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro v hv
    refine (map_eq_zero_iff f inj).mp (ker v 0 (by simp) (by simp) fun y => ?_)
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans dimY.symm)).mp gi
    (fun y => valAt y.val P)
  exact ⟨v,ker v P dP zP fun y => congrFun hv y⟩
def mulBy (G : Curve) (d : ℕ) : DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G : Curve} (nz : G ≠ 0) (d : ℕ) : Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem tight_dvd {n d e : ℕ} {A Y : Finset Point} (h : IsGC n A) {G : Curve} (nz : G ≠ 0)
    (dg : G.totalDegree ≤ e) (le : e + d ≤ n) (zero : ∀ p ∈ A, p ∉ Y → valAt p G = 0)
    (size : Y.card = (d+2)*(d+1)/2) {P : Curve} (dP : P.totalDegree ≤ n)
    (zP : ∀ p ∈ A, p ∉ Y → valAt p P = 0) : G ∣ P := by
  obtain ⟨v,hv⟩ := (family_range h (mulBy G d)
    (fun v => (totalDegree_mul _ _).trans ((Nat.add_le_add dg (deg_mem v)).trans le))
    (fun v p hp py => by
      change valAt p (G * v.val) = 0
      rw [map_mul,zero p hp py,zero_mul])).2 (mulBy_inj nz d)
      ((dim_space d).trans size.symm) P dP zP
  exact ⟨v.val,hv.symm⟩
theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
theorem linear_form {p : Curve} (hp : p.totalDegree ≤ 1) : ∃ u, p = form u := by
  let g : Equation →ₗ[ℝ] DSpace 1 :=
    { toFun := fun u => ⟨form u,(mem_restrictTotalDegree _ _ _).mpr (form_degree u)⟩
      map_add' := fun u v => Subtype.ext (by simp [form]; ring)
      map_smul' := fun a v => Subtype.ext (by simp [form,smul_eq_C_mul]; ring) }
  have inj : Function.Injective g := by
    intro u v e
    have q (z : Point) : valAt z (form u) = valAt z (form v) :=
      congrArg (fun w : DSpace 1 => valAt z w.val) e
    have a := q (0,0)
    have b := q (1,0)
    have d := q (0,1)
    simp [form,valAt] at a b d
    ext <;> linarith
  have dim : finrank ℝ Equation = finrank ℝ (DSpace 1) := by rw [dim_space]; simp
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  exact ⟨u,(congrArg Subtype.val hu).symm⟩
theorem form_proper {u : Equation} (d : (form u).totalDegree = 1) : proper u := by
  by_contra no
  simp only [proper,not_or,not_not] at no
  simp [form,no.1,no.2] at d
theorem forms_of_two {u v : Equation} (hu : proper u) {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    form u ∣ form v := by
  apply line_dvd_form hu hx gx
  unfold through at *
  by_contra det
  apply ne
  have a : (u.2.1*v.1-u.1*v.2.1)*(x.1-y.1) = 0 := by linear_combination u.2.1*(gx-gy)-v.2.1*(hx-hy)
  have b : (u.2.1*v.1-u.1*v.2.1)*(x.2-y.2) = 0 := by linear_combination v.1*(hx-hy)-u.1*(gx-gy)
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left det))
    (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left det))
theorem split_dvd {F : Finset (Finset Point)} {f : Finset Point → Curve}
    (pr : ∀ t ∈ F, Prime (f t)) {c : Curve} (d : c ∣ ∏ t ∈ F, f t) :
    ∃ G ⊆ F, Associated c (∏ t ∈ G, f t) := by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩ := ih (fun t ht => pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m => ha (sub m))]
    exact eq.symm.mul_mul as
theorem line_dvd_quartic {u : Equation} (hu : proper u) {F : Curve} (dF : F.totalDegree ≤ 4)
    {R : Finset Point} (size : R.card = 5) (on : ∀ p ∈ R, through u p)
    (zero : ∀ p ∈ R, valAt p F = 0) : form u ∣ F := by
  have sep (x) (hx : x ∈ R) : CanSep 4 R x := by
    choose! l dl zl nl using fun q (hq : q ≠ x) => line_separates_two hq
    refine ⟨∏ q ∈ R.erase x, l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a := sum_le_sum (s := R.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rwa [sum_const,card_erase_of_mem hx,size] at a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur : Function.Surjective (samples R 4) := fun g => interpolate_users g fun x _ => sep x x.2
  have rk := LinearMap.finrank_range_add_finrank_ker (samples R 4)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size,
    dim_space] at rk
  let g : DSpace 3 →ₗ[ℝ] ↥(LinearMap.ker (samples R 4)) :=
    LinearMap.codRestrict _ ((mulBy (form u) 3).codRestrict (DSpace 4) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        (Nat.add_le_add (form_degree u) (deg_mem v)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj : Function.Injective g := fun a b e => mulBy_inj (form_ne_zero hu) 3
    (congrArg (fun w : ↥(LinearMap.ker (samples R 4)) => w.val.val) e)
  have dim : finrank ℝ (DSpace 3) = finrank ℝ ↥(LinearMap.ker (samples R 4)) := by
    rw [dim_space]; omega
  let z : ↥(LinearMap.ker (samples R 4)) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w : ↥(LinearMap.ker (samples R 4)) => w.val.val) hv).symm⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
theorem assoc_facts {F P : Curve} (nz : P ≠ 0) (as : Associated F P) :
    F.totalDegree = P.totalDegree ∧ (∀ p, valAt p F = 0 ↔ valAt p P = 0) := by
  obtain ⟨w,hw⟩ := as.dvd
  obtain ⟨v,hv⟩ := as.symm.dvd
  have nF : F ≠ 0 := fun e => nz (by rw [hw,e,zero_mul])
  have nw : w ≠ 0 := fun e => nz (by rw [hw,e,mul_zero])
  have nv : v ≠ 0 := fun e => nF (by rw [hv,e,mul_zero])
  have a := (congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b := (congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p => ⟨fun z => by rw [hw,map_mul,z,zero_mul],
    fun z => by rw [hv,map_mul,z,zero_mul]⟩⟩
theorem Eqs.split (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {F : Curve} (d : F ∣ lp u T) :
    ∃ G ⊆ T, G.card = F.totalDegree ∧ (∀ p ∈ A, valAt p F = 0 ↔ p ∈ G.biUnion id) ∧
      ∀ t ∈ G, form (u t) ∣ F := by
  obtain ⟨G,sub,as⟩ := split_dvd (F := T) (f := fun t => form (u t)) (c := F)
    (fun t ht => form_prime (hu t (lines t ht)).1) d
  have good : ∀ t ∈ G, proper (u t) := fun t ht => (hu t (lines t (sub ht))).1
  have nz : lp u G ≠ 0 := prod_ne_zero_iff.mpr fun t ht => form_ne_zero (good t ht)
  obtain ⟨a,b⟩ := assoc_facts (P := lp u G) nz as
  have n : (lp u G).totalDegree = G.card := partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht => lines t (sub ht)) hp)
  intro t ht
  have one : form (u t) ∣ lp u G := dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
theorem cover_product (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u) {y : Point} (hy : y ∈ A) :
    (lp u (S y)).totalDegree ≤ 7 ∧ ∀ p ∈ A, valAt p (lp u (S y)) = 0 ↔ p ≠ y := by
  obtain ⟨n,lines,eq⟩ := cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
structure Quartic (A : Finset Point) (S : Point → Finset (Finset Point)) (L : Finset Point)
    (F : Curve) : Prop where
  nz : F ≠ 0
  deg : F.totalDegree = 4
  zero : ∀ p ∈ A, p ∉ L → p ∉ users A S L → valAt p F = 0
structure Seven (A : Finset Point) (S : Point → Finset (Finset Point)) (L : Finset Point) : Prop where
  line : IsLine A L
  six : L.card = 6
  seven : (users A S L).card = 7
  free : ∀ D, CarrierFamily A D → L ∉ D
variable (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u)
include h c cov
theorem Seven.quartic (l : Seven A S L) : ∃ F, Quartic A S L F := by
  obtain ⟨r3,r4,_⟩ := boundary_ranks h c S cov l.line l.six l.seven
  have : Nontrivial ↥(I (A \ (L ∪ users A S L)) 4) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (I (A \ (L ∪ users A S L)) 4))
  obtain ⟨f,hf⟩ := exists_ne (0 : ↥(I (A \ (L ∪ users A S L)) 4))
  have nz : f.val.val ≠ 0 := fun z => hf (Subtype.ext (Subtype.ext z))
  refine ⟨f.val.val,nz,?_,fun p hp a b => mem_I.mp f.2 p (mem_sdiff.mpr ⟨hp,fun m =>
    (mem_union.mp m).elim a b⟩)⟩
  have up := deg_mem f.val
  by_contra ne
  have z : (⟨⟨f.val.val,(mem_restrictTotalDegree _ _ _).mpr (by omega)⟩,mem_I.mpr (mem_I.mp f.2)⟩ :
      ↥(I (A \ (L ∪ users A S L)) 3)) = 0 :=
    Subtype.ext ((Submodule.mem_bot ℝ).mp (Submodule.finrank_eq_zero.mp r3 ▸ Subtype.property _))
  exact nz (congrArg (fun w : ↥(I (A \ (L ∪ users A S L)) 3) => w.val.val) z)
omit h c cov in
theorem Quartic.off {F : Curve} (q : Quartic A S L F) (hu : Eqs A u) (hl : IsLine A L) :
    ∀ p ∈ A, p ∉ users A S L → valAt p (form (u L) * F) = 0 := by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a => q.zero p hp a no
include hu
theorem Quartic.step {F : Curve} (q : Quartic A S L F) (l : Seven A S L) {x : Point}
    (hx : x ∈ users A S L) {t : Finset Point} (ht : t ∈ S x) (ne : t ≠ L) (d : form (u t) ∣ F) :
    F ∣ lp u ((S x).erase L) := by
  by_contra nd
  obtain ⟨xa,xl⟩ := mem_filter.mp hx
  have tl := (cov x xa).2.1 t ht
  let Q := lp u ((S x).erase L)
  have eq : form (u L) * Q = lp u (S x) := mul_prod_erase _ _ xl
  have lz := form_ne_zero (hu L l.line).1
  let f : (DSpace 2 × ℝ) →ₗ[ℝ] Curve := (mulBy (form (u L) * F) 2).coprod
    (LinearMap.toSpanSingleton ℝ Curve (form (u L) * Q))
  have val (v : DSpace 2 × ℝ) : f v = form (u L) * F * v.1.val + v.2 • (form (u L) * Q) := rfl
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    rintro ⟨w,a⟩ hv
    have e := (val (w,a)).symm.trans (LinearMap.mem_ker.mp hv)
    simp only [smul_eq_C_mul] at e
    have e' : F * w.val + C a * Q = 0 := by
      apply (mul_eq_zero.mp (show form (u L) * (F * w.val + C a * Q) = 0 by linear_combination e)).resolve_left lz
    by_cases az : a = 0
    · subst az
      rw [map_zero,zero_mul,add_zero] at e'
      have := (mul_eq_zero.mp e').resolve_left q.nz
      rw [Prod.mk_eq_zero]
      exact ⟨Subtype.ext this,rfl⟩
    refine (nd ⟨-(C a⁻¹ * w.val),?_⟩).elim
    have ca : (C a⁻¹ : Curve) * C a = 1 := by rw [← C_mul,inv_mul_cancel₀ az,C_1]
    linear_combination (C a⁻¹) * e' - Q * ca
  have dq : Q.totalDegree ≤ 6 := by
    refine (partner_product fun k hk => (hu k ((cov x xa).2.1 k (mem_erase.mp hk).2)).1).le.trans ?_
    rw [card_erase_of_mem xl,(cov x xa).1]
  have dl := form_degree (u L)
  have rng := (family_range h (Y := users A S L) f (fun v => by
      rw [val,smul_eq_C_mul]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_mul _ _) (deg_mem v.1)).trans ?_)
        rw [q.deg]; omega
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C,zero_add]
        exact (totalDegree_mul _ _).trans (by omega))
    (fun v p hp no => by
      rw [val,map_add,map_mul,q.off hu l.line p hp no,zero_mul,zero_add,smul_eq_C_mul,map_mul,eq,
        ((cover_product cov hu xa).2 p hp).mpr (fun e => no (e ▸ hx)),mul_zero])).2 inj
    (by rw [finrank_prod,dim_space,finrank_self,l.seven])
  have all : users A S L ⊆ users A S L ∩ users A S t := by
    intro y hy
    have ya := (mem_filter.mp hy).1
    obtain ⟨v,hv⟩ := rng _ (cover_product cov hu ya).1 (fun p hp no =>
      ((cover_product cov hu ya).2 p hp).mpr fun e => no (e ▸ hy))
    refine mem_inter.mpr ⟨hy,mem_filter.mpr ⟨ya,hu.dvd (cov y ya).2.1 tl ?_⟩⟩
    rw [← hv,val,smul_eq_C_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,ht⟩)) _) _)
  have n := card_le_card all
  rw [l.seven] at n
  rcases joint_dichotomy h c S cov l.line tl ne.symm with a | ⟨a,_⟩ <;> omega
omit h c in
theorem Quartic.pack {F : Curve} (q : Quartic A S L F) {Y : Finset Point}
    (sub : Y ⊆ users A S L) (non : Y.Nonempty) (d : ∀ y ∈ Y, F ∣ lp u ((S y).erase L)) :
    ∃ W : Finset (Finset Point), W.card = 5 ∧ L ∈ W ∧ ∀ y ∈ Y, W ⊆ S y := by
  obtain ⟨y,hy⟩ := non
  have ln (y) (hy : y ∈ Y) : ∀ t ∈ (S y).erase L, IsLine A t := fun t ht =>
    (cov y (mem_filter.mp (sub hy)).1).2.1 t (mem_erase.mp ht).2
  obtain ⟨G,gs,n,_,g⟩ := hu.split (ln y hy) (d y hy)
  refine ⟨insert L G,?_,mem_insert_self ..,fun z hz => insert_subset (mem_filter.mp (sub hz)).2 fun t ht => ?_⟩
  · rw [card_insert_of_notMem (fun m => (mem_erase.mp (gs m)).1 rfl),n,q.deg]
  exact (mem_erase.mp (hu.dvd (ln z hz) (ln y hy t (gs ht)) ((g t ht).trans (d z hz)))).2
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)}
  {L M : Finset Point} (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
include h c cov
omit h cov in
theorem family_of_thirty {D : Finset (Finset Point)} (n : D.card = 5) (lines : ∀ l ∈ D, IsLine A l)
    (big : 30 ≤ (D.biUnion id).card) : CarrierFamily A D := by
  have caps (K) (hk : K ∈ D) : K.card ≤ 6 := (lines K hk).le c
  have bd := (card_biUnion_le (s := D) (t := id)).trans (sum_le_sum caps)
  rw [sum_const,smul_eq_mul,n] at bd
  refine ⟨n,fun K hk => ⟨lines K hk,?_⟩,by omega⟩
  by_contra no
  have b := caps K hk
  have a := (card_biUnion_le (s := D) (t := id)).trans_lt
    (sum_lt_sum caps ⟨K,hk,by change K.card < 6; omega⟩)
  rw [sum_const,smul_eq_mul,n] at a
  omega
theorem triad_of_five {Y : Finset Point} (sub : Y ⊆ A) (three : 3 ≤ Y.card)
    {W : Finset (Finset Point)} (w : W.card = 5) (lw : L ∈ W) (fix : ∀ y ∈ Y, W ⊆ S y)
    (free : ∀ D, CarrierFamily A D → L ∉ D) : ∃ F, Triad A S Y F := by
  have n : Y.card = 3 := by
    by_contra ne
    obtain ⟨_,D,wd,a,b,e,_⟩ := fixed_three_four h c sub S (fun y hy => cov y (sub hy))
      (by omega : 3 ≤ W.card) fix (by omega)
    exact free D ⟨a,b,e⟩ (wd lw)
  have six {x y} (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y) : (S x ∩ S y).card = 6 := by
    have a := card_le_card (subset_inter (fix x hx) (fix y hy))
    rcases common_six h c (sub hx) ne (cov x (sub hx)) (cov y (sub hy)) with q | ⟨q,_⟩ | ⟨q,r⟩ | ⟨q,_⟩
    · omega
    · omega
    · exact (free _ (family_of_thirty c q (fun l hl => (cov x (sub hx)).2.1 l (mem_inter.mp hl).1) r.ge)
        (subset_inter (fix x hx) (fix y hy) lw)).elim
    · exact q
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp n
  have hx : x ∈ ({x,y,z} : Finset Point) := by simp
  have hy : y ∈ ({x,y,z} : Finset Point) := by simp
  have hz : z ∈ ({x,y,z} : Finset Point) := by simp
  by_cases all : S x ∩ S y ⊆ S z
  · refine ⟨S x ∩ S y,sub,n,six hx hy xy,fun t ht => ?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
    · exact all
  exfalso
  have one (a b) (ha : a ∈ ({x,y,z} : Finset Point)) (hb : b ∈ ({x,y,z} : Finset Point)) (ne : a ≠ b) :
      ∃ p, p ∉ W ∧ S a ∩ S b = insert p W := by
    have s := six ha hb ne
    have i := subset_inter (fix a ha) (fix b hb)
    have e : ((S a ∩ S b) \ W).card = 1 := by rw [card_sdiff_of_subset i,s,w]
    obtain ⟨p,hp⟩ := card_eq_one.mp e
    refine ⟨p,?_,?_⟩
    · exact (mem_sdiff.mp (hp ▸ mem_singleton_self p)).2
    · rw [← sdiff_union_of_subset i,hp]; rfl
  obtain ⟨p,pw,ep⟩ := one x y hx hy xy
  obtain ⟨q,qw,eq⟩ := one x z hx hz xz
  obtain ⟨r,rw',er⟩ := one y z hy hz yz
  have pz : p ∉ S z := fun m => all (by rw [ep]; exact insert_subset m (fix z hz))
  have px := mem_inter.mp (ep ▸ mem_insert_self p W)
  have qx := mem_inter.mp (eq ▸ mem_insert_self q W)
  have ry := mem_inter.mp (er ▸ mem_insert_self r W)
  have pq : p ≠ q := fun e => pz (e ▸ qx.2)
  have pr : p ≠ r := fun e => pz (e ▸ ry.2)
  have qr : q ≠ r := by
    intro e
    have m : q ∈ S x ∩ S y := mem_inter.mpr ⟨qx.1,e ▸ ry.1⟩
    rw [ep] at m
    exact (mem_insert.mp m).elim (fun e => pq e.symm) qw
  have full (a : Point) (ha : a ∈ ({x,y,z} : Finset Point)) {s t : Finset Point} (hs : s ∈ S a) (ht : t ∈ S a)
      (sw : s ∉ W) (tw : t ∉ W) (ne : s ≠ t) : S a = insert s (insert t W) := by
    refine (eq_of_subset_of_card_le (insert_subset hs (insert_subset ht (fix a ha))) ?_).symm
    rw [card_insert_of_notMem (by simp [ne,sw]),card_insert_of_notMem tw,w,(cov a (sub ha)).1]
  have ex := full x hx px.1 qx.1 pw qw pq
  have ey := full y hy px.2 ry.1 pw rw' pr
  have ez := full z hz qx.2 ry.2 qw rw' qr
  have lines (l) (hl : l ∈ S x) : IsLine A l := (cov x (sub hx)).2.1 l hl
  let R := (A \ W.biUnion id) \ {x,y,z}
  have ws : W.biUnion id ⊆ A := by
    intro t ht
    obtain ⟨l,hl,tl⟩ := mem_biUnion.mp ht
    exact (lines l (fix x hx hl)).sub tl
  have small : (W.biUnion id).card ≤ 29 := by
    by_contra! big
    exact free W (family_of_thirty c w (fun l hl => lines l (fix x hx hl)) big) lw
  have num : 4 ≤ R.card := by
    have a := card_sdiff_of_subset ws
    rw [h.1] at a
    have b := le_card_sdiff ({x,y,z} : Finset Point) (A \ W.biUnion id)
    rw [n] at b
    change _ ≤ R.card at b
    omega
  have hit (t) (ht : t ∈ R) (a) (ha : a ∈ ({x,y,z} : Finset Point)) {s k : Finset Point}
      (e : S a = insert s (insert k W)) : t ∈ s ∨ t ∈ k := by
    obtain ⟨m,off⟩ := mem_sdiff.mp ht
    obtain ⟨ta,tw⟩ := mem_sdiff.mp m
    have : t ∈ (S a).biUnion id := by
      rw [(cov a (sub ha)).2.2]
      exact mem_erase.mpr ⟨fun e => off (e ▸ ha),ta⟩
    obtain ⟨l,hl,tl⟩ := mem_biUnion.mp this
    rw [e] at hl
    rcases mem_insert.mp hl with rfl | hl
    · exact Or.inl tl
    rcases mem_insert.mp hl with rfl | hl
    · exact Or.inr tl
    exact (tw (mem_biUnion.mpr ⟨l,hl,tl⟩)).elim
  have cc := corner_card (A := A) (U := R) (L := {p,q,r}) (fun l hl => by
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact lines _ px.1
      · exact lines _ qx.1
      · exact (cov y (sub hy)).2.1 _ ry.1) (fun t ht => by
      have a := hit t ht x hx ex
      have b := hit t ht y hy ey
      have d := hit t ht z hz ez
      by_cases tp : t ∈ p
      · rcases d with d | d
        · exact ⟨p,by simp,q,by simp,pq,tp,d⟩
        · exact ⟨p,by simp,r,by simp,pr,tp,d⟩
      · exact ⟨q,by simp,r,by simp,qr,a.resolve_left tp,b.resolve_left tp⟩)
  have k : ({p,q,r} : Finset (Finset Point)).card = 3 := card_eq_three.mpr ⟨p,q,r,pq,pr,qr,rfl⟩
  rw [k] at cc
  norm_num [Nat.choose] at cc
  omega
theorem Triad.external_of_two {T : Finset Point} {F : Finset (Finset Point)} (t : Triad A S T F)
    (hl : L ∈ F) (hm : M ∈ F) (ne : L ≠ M) (fl : ∀ D, CarrierFamily A D → L ∉ D)
    (fm : ∀ D, CarrierFamily A D → M ∉ D) : External A T := by
  intro D d
  rcases t.carrier_cases h c cov d with ⟨s,_⟩ | ⟨_,s⟩
  · exact s
  have : insert L (insert M D) ⊆ F := insert_subset hl (insert_subset hm s)
  have n := card_le_card this
  rw [card_insert_of_notMem (by simp [ne,fl D d]),card_insert_of_notMem (fm D d),d.1,t.six] at n
  omega
theorem triad_of_users (l : Seven A S L) (m : Seven A S M) (ne : L ≠ M)
    {W : Finset (Finset Point)} (w : W.card = 5) (lw : L ∈ W)
    (three : 3 ≤ (users A S L ∩ users A S M).card)
    (fix : ∀ y ∈ users A S L ∩ users A S M, W ⊆ S y) :
    ∃ T F, Triad A S T F ∧ External A T ∧ L ∈ F ∧ M ∈ F := by
  obtain ⟨F,t⟩ := triad_of_five h c cov (fun y hy => (mem_filter.mp (mem_inter.mp hy).1).1)
    three w lw fix l.free
  have mem (K) (hk : users A S L ∩ users A S M ⊆ users A S K) : K ∈ F := by
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (users A S L ∩ users A S M).card by omega)
    rw [← t.inter cov hx hy xy]
    exact mem_inter.mpr ⟨(mem_filter.mp (hk hx)).2,(mem_filter.mp (hk hy)).2⟩
  have lf := mem L inter_subset_left
  have mf := mem M inter_subset_right
  exact ⟨_,F,t,t.external_of_two h c cov lf mf ne l.free m.free,lf,mf⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {L M : Finset Point} {F G : Curve}
theorem forms_meet {a b : Equation} (ha : proper a) (nd : ¬ form a ∣ form b) :
    (A.filter fun p => valAt p (form a) = 0 ∧ valAt p (form b) = 0).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  by_contra ne
  obtain ⟨_,x1,x2⟩ := mem_filter.mp hx
  obtain ⟨_,y1,y2⟩ := mem_filter.mp hy
  rw [form_through] at x1 x2 y1 y2
  exact nd (forms_of_two ha ne x1 y1 x2 y2)
theorem common_multiple (h : IsGC 7 A) (hu : Eqs A u) (l : Seven A S L) (m : Seven A S M)
    (ne : L ≠ M) (q : Quartic A S L F) (r : Quartic A S M G)
    (many : 3 ≤ (users A S L ∩ users A S M).card)
    (mf : ¬ form (u M) ∣ F) (lg : ¬ form (u L) ∣ G) :
    ∃ a b : Curve, a ≠ 0 ∧ a.totalDegree ≤ 1 ∧ b.totalDegree ≤ 1 ∧ F * a = G * b := by
  have pl := form_prime (hu L l.line).1
  have pm := form_prime (hu M m.line).1
  let f : (DSpace 2 × DSpace 2) →ₗ[ℝ] Curve := (mulBy (form (u L) * F) 2).coprod
    (-(mulBy (form (u M) * G) 2))
  have val (v : DSpace 2 × DSpace 2) :
      f v = form (u L) * F * v.1.val + -(form (u M) * G * v.2.val) := rfl
  have five {X : Finset Point} {K : Curve} (dk : K.totalDegree = 4) :
      (form (u X) * K).totalDegree ≤ 5 := (totalDegree_mul _ _).trans (by have := form_degree (u X); omega)
  obtain ⟨⟨a,b⟩,nz,e⟩ := (family_range h (Y := users A S L ∪ users A S M) f (fun v => by
      rw [val]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (five q.deg) (deg_mem v.1))
      · rw [totalDegree_neg]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (five r.deg) (deg_mem v.2)))
    (fun v p hp no => by
      rw [mem_union,not_or] at no
      rw [val,map_add,map_neg,map_mul,q.off hu l.line p hp no.1,map_mul (valAt p) (form (u M) * G),
        r.off hu m.line p hp no.2]
      ring)).1 (by
    rw [finrank_prod,dim_space]
    have := card_union_add_card_inter (users A S L) (users A S M)
    rw [l.seven,m.seven] at this
    omega)
  rw [val] at e
  have e : form (u L) * F * a.val = form (u M) * G * b.val := by linear_combination e
  have lm : ¬ form (u L) ∣ form (u M) := fun d => ne (hu.same l.line m.line d)
  have ml : ¬ form (u M) ∣ form (u L) := fun d => ne (hu.same m.line l.line d).symm
  obtain ⟨b',hb⟩ : form (u L) ∣ b.val := by
    have d : form (u L) ∣ form (u M) * G * b.val := ⟨F * a.val,by rw [← e,mul_assoc]⟩
    exact (pl.dvd_or_dvd d).resolve_left fun d => (pl.dvd_or_dvd d).elim lm lg
  obtain ⟨a',ha⟩ : form (u M) ∣ a.val := by
    have d : form (u M) ∣ form (u L) * F * a.val := ⟨G * b.val,by rw [e,mul_assoc]⟩
    exact (pm.dvd_or_dvd d).resolve_left fun d => (pm.dvd_or_dvd d).elim ml mf
  have eq : F * a' = G * b' := by
    apply mul_left_cancel₀ (mul_ne_zero pl.ne_zero pm.ne_zero)
    rw [ha,hb] at e
    linear_combination e
  have low {X : Finset Point} {w : DSpace 2} {w' : Curve} (px : Prime (form (u X)))
      (dx : (form (u X)).totalDegree = 1) (hw : w.val = form (u X) * w') : w'.totalDegree ≤ 1 := by
    by_cases z : w' = 0
    · rw [z,totalDegree_zero]; omega
    have := deg_mem w
    rw [hw,totalDegree_mul_of_isDomain px.ne_zero z] at this
    omega
  refine ⟨a',b',fun z => nz ?_,low pm (form_deg (hu M m.line).1) ha,low pl (form_deg (hu L l.line).1) hb,eq⟩
  have bz : b' = 0 := by
    rw [z,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left r.nz
  rw [Prod.mk_eq_zero]
  exact ⟨Subtype.ext (by rw [ha,z,mul_zero]; rfl),Subtype.ext (by rw [hb,bz,mul_zero]; rfl)⟩
theorem tight_zeros (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hu : Eqs A u) {K : Curve} (nz : K ≠ 0) {e d : ℕ} (dk : K.totalDegree ≤ e) (le : e + d ≤ 7)
    (size : (A.filter fun p => valAt p K ≠ 0).card = (d+2)*(d+1)/2) :
    (A.filter fun p => valAt p K = 0).card ≤ 6*e := by
  have pos : 0 < (d+2)*(d+1)/2 := Nat.div_pos (by nlinarith) (by decide)
  obtain ⟨y,hy⟩ := card_pos.mp (size ▸ pos)
  have ya := (mem_filter.mp hy).1
  obtain ⟨T,sub,n,z,_⟩ := hu.split (cov y ya).2.1 (tight_dvd h nz dk le (fun p hp no => by
      by_contra q
      exact no (mem_filter.mpr ⟨hp,q⟩)) size (cover_product cov hu ya).1 (fun p hp no =>
      ((cover_product cov hu ya).2 p hp).mpr fun e => no (e ▸ hy)))
  have s : (A.filter fun p => valAt p K = 0) ⊆ T.biUnion id := fun p hp =>
    (z p (mem_filter.mp hp).1).mp (mem_filter.mp hp).2
  refine (card_le_card s).trans (card_biUnion_le.trans ((sum_le_sum fun t ht =>
    ((cov y ya).2.1 t (sub ht)).le c).trans ?_))
  rw [sum_const,smul_eq_mul]
  omega
theorem no_cubic (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hu : Eqs A u) {K : Curve} (kz : K ≠ 0) (dk : K.totalDegree = 3) {U s₁ s₂ s₃ s₄ : Finset Point}
    (us : U ⊆ A) (un : U.card ≤ 11) (n₁ : s₁.card ≤ 1) (n₂ : s₂.card ≤ 1) (n₃ : s₃.card ≤ 1)
    (n₄ : s₄.card ≤ 1) (cover : ∀ p ∈ A, p ∉ U → valAt p K = 0 ∨ p ∈ s₁ ∨ p ∈ s₂ ∨ p ∈ s₃ ∨ p ∈ s₄) :
    False := by
  have sub : A \ U ⊆ (A.filter fun p => valAt p K = 0) ∪ (s₁ ∪ s₂ ∪ (s₃ ∪ s₄)) := by
    intro p hp
    obtain ⟨pa,no⟩ := mem_sdiff.mp hp
    have := cover p pa no
    simp only [mem_union,mem_filter,pa,true_and]
    tauto
  have big := (card_le_card sub).trans (card_union_le _ _)
  have a := card_union_le (s₁ ∪ s₂) (s₃ ∪ s₄)
  have b := card_union_le s₁ s₂
  have e := card_union_le s₃ s₄
  rw [card_sdiff_of_subset us,h.1] at big
  have off := off_curve h (by decide : 3 ≤ 7) kz dk.le
  have tot := card_filter_add_card_filter_not (s := A) (fun p => valAt p K = 0)
  rw [h.1] at tot
  norm_num at off tot
  have := tight_zeros h c cov hu kz dk.le (by decide : 3 + 4 ≤ 7) (by norm_num; omega)
  omega
theorem shared_cubic {a b : Curve} (fz : F ≠ 0) (df : F.totalDegree = 4) (dg : G.totalDegree = 4)
    (az : a ≠ 0) (da : a.totalDegree ≤ 1) (db : b.totalDegree ≤ 1) (eq : F * a = G * b)
    (nd : ¬ G ∣ F) : ∃ (K : Curve) (α β : Equation), K ≠ 0 ∧ K.totalDegree = 3 ∧ proper α ∧ proper β ∧
      G = form α * K ∧ F = K * form β ∧ ¬ form β ∣ form α := by
  have a1 : a.totalDegree = 1 := by
    by_contra no
    have k := totalDegree_eq_zero_iff_eq_C.mp (by omega : a.totalDegree = 0)
    have rz : coeff 0 a ≠ 0 := fun z => az (by rw [k,z,C_0])
    refine nd ⟨b * C (coeff 0 a)⁻¹,?_⟩
    have i : (C (coeff 0 a) : Curve) * C (coeff 0 a)⁻¹ = 1 := by rw [← C_mul,mul_inv_cancel₀ rz,C_1]
    rw [k] at eq
    linear_combination (C (coeff 0 a)⁻¹) * eq - F * i
  have pa := deg_prime a1
  obtain ⟨K,hk⟩ : a ∣ G := by
    refine (pa.dvd_or_dvd (⟨F,by rw [← eq,mul_comm]⟩ : a ∣ G * b)).resolve_right ?_
    rintro ⟨w,hw⟩
    exact nd ⟨w,mul_right_cancel₀ az (by rw [eq,hw]; ring)⟩
  have fk : F = K * b := mul_right_cancel₀ az (by rw [eq,hk]; ring)
  have kz : K ≠ 0 := fun z => fz (by rw [fk,z,zero_mul])
  have bz : b ≠ 0 := fun z => fz (by rw [fk,z,mul_zero])
  have dk : K.totalDegree = 3 := by
    have := (congrArg totalDegree hk).symm.trans dg
    rw [totalDegree_mul_of_isDomain az kz] at this
    omega
  have b1 : b.totalDegree = 1 := by
    have := (congrArg totalDegree fk).symm.trans df
    rw [totalDegree_mul_of_isDomain kz bz] at this
    omega
  obtain ⟨α,ea⟩ := linear_form da
  obtain ⟨β,eb⟩ := linear_form db
  refine ⟨K,α,β,kz,dk,form_proper (ea ▸ a1),form_proper (eb ▸ b1),ea ▸ hk,eb ▸ fk,fun d => ?_⟩
  rw [← ea,← eb] at d
  obtain ⟨w,hw⟩ := (deg_prime b1).irreducible.dvd_symm pa.irreducible d
  exact nd ⟨w,by rw [fk,hk]; linear_combination K * hw⟩
theorem quartics_dvd (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hu : Eqs A u) (l : Seven A S L) (m : Seven A S M)
    (ne : L ≠ M) (q : Quartic A S L F) (r : Quartic A S M G)
    (many : 3 ≤ (users A S L ∩ users A S M).card)
    (mf : ¬ form (u M) ∣ F) (lg : ¬ form (u L) ∣ G) : G ∣ F := by
  by_contra nd
  obtain ⟨a,b,az,da,db,eq⟩ := common_multiple h hu l m ne q r many mf lg
  obtain ⟨K,α,β,kz,dk,_,gb,hk,fk,ab⟩ := shared_cubic q.nz q.deg r.deg az da db eq nd
  have gl := (hu L l.line).1
  have gm := (hu M m.line).1
  have n1 := forms_meet (A := A) gl fun d => ne (hu.same l.line m.line d)
  have n2 := forms_meet (A := A) gl fun d => lg (by rw [hk]; exact dvd_mul_of_dvd_left d K)
  have n3 := forms_meet (A := A) gb fun d =>
    mf (by
      rw [fk]
      exact dvd_mul_of_dvd_right ((form_prime gb).irreducible.dvd_symm (form_prime gm).irreducible d) K)
  have n4 := forms_meet (A := A) gb ab
  have un := card_union_add_card_inter (users A S L) (users A S M)
  rw [l.seven,m.seven] at un
  refine no_cubic h c cov hu kz dk (U := users A S L ∪ users A S M)
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by omega) n1 n2 n3 n4 fun p pa no => ?_
  rw [mem_union,not_or] at no
  have x := q.off hu l.line p pa no.1
  have y := r.off hu m.line p pa no.2
  rw [fk,map_mul,map_mul,mul_eq_zero,mul_eq_zero] at x
  rw [hk,map_mul,map_mul,mul_eq_zero,mul_eq_zero] at y
  simp only [mem_filter,pa,true_and]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [x,y]
theorem seven_common (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (l : Seven A S L) (m : Seven A S M) (ne : L ≠ M)
    (many : 3 ≤ (users A S L ∩ users A S M).card) :
    ∃ T F, Triad A S T F ∧ External A T ∧ L ∈ F ∧ M ∈ F := by
  obtain ⟨u,hu⟩ := eqs_exist A
  obtain ⟨F,q⟩ := l.quartic h c cov
  obtain ⟨G,r⟩ := m.quartic h c cov
  let Y := users A S L ∩ users A S M
  have yn : Y.Nonempty := card_pos.mp (by change 0 < (users A S L ∩ users A S M).card; omega)
  by_cases all : ∀ y ∈ Y, F ∣ lp u ((S y).erase L)
  · obtain ⟨W,w,lw,fix⟩ := q.pack cov hu (inter_subset_left : Y ⊆ _) yn all
    exact triad_of_users h c cov l m ne w lw many fix
  by_cases all' : ∀ y ∈ Y, G ∣ lp u ((S y).erase M)
  · obtain ⟨W,w,lw,fix⟩ := r.pack cov hu (inter_subset_right : Y ⊆ _) yn all'
    have i := inter_comm (users A S L) (users A S M)
    obtain ⟨T,F,a,b,d,e⟩ := triad_of_users h c cov m l ne.symm w lw (i ▸ many) (fun y hy => fix y (i ▸ hy))
    exact ⟨T,F,a,b,e,d⟩
  exfalso
  push Not at all all'
  obtain ⟨x,hx,nx⟩ := all
  obtain ⟨x',hx',nx'⟩ := all'
  have xm := mem_inter.mp hx
  have xm' := mem_inter.mp hx'
  have mf : ¬ form (u M) ∣ F := fun d =>
    nx (q.step h c cov hu l xm.1 (mem_filter.mp xm.2).2 ne.symm d)
  have lg : ¬ form (u L) ∣ G := fun d =>
    nx' (r.step h c cov hu m xm'.2 (mem_filter.mp xm'.1).2 ne d)
  have gf := quartics_dvd h c cov hu l m ne q r many mf lg
  obtain ⟨w,hw⟩ := gf
  have zero (p) (z : valAt p G = 0) : valAt p F = 0 := by rw [hw,map_mul,z,zero_mul]
  have gl := form_prime (hu L l.line).1
  have gm := form_prime (hu M m.line).1
  have xa := (mem_filter.mp xm.1).1
  have xl := (mem_filter.mp xm.1).2
  rcases joint_dichotomy h c S cov l.line m.line ne with four | ⟨_,D,ld,_,a,b,e,_⟩
  swap
  · exact l.free D ⟨a,b,e⟩ ld
  have un := card_union_add_card_inter (users A S L) (users A S M)
  rw [l.seven,m.seven] at un
  by_cases three : Y.card = 3
  · apply nx
    have t := tight_dvd (Y := Y) (e := 6) (d := 1) h (mul_ne_zero (mul_ne_zero gl.ne_zero gm.ne_zero) q.nz)
      ((totalDegree_mul _ _).trans (by
        have := form_degree (u L); have := form_degree (u M)
        have := totalDegree_mul (form (u L)) (form (u M)); rw [q.deg]; omega)) (by omega)
      (fun p hp no => by
        by_cases pl : p ∈ users A S L
        · have z := r.off hu m.line p hp fun pm => no (mem_inter.mpr ⟨pl,pm⟩)
          rw [map_mul,mul_eq_zero] at z
          rw [map_mul,map_mul]
          rcases z with z | z
          · rw [z]; ring
          · rw [zero p z]; ring
        have z := q.off hu l.line p hp pl
        rw [map_mul] at z
        rw [map_mul,map_mul]
        linear_combination (valAt p (form (u M))) * z)
      three (cover_product cov hu xa).1 (fun p hp no => ((cover_product cov hu xa).2 p hp).mpr
        fun e => no (e ▸ hx))
    rw [show lp u (S x) = form (u L) * lp u ((S x).erase L) from (mul_prod_erase _ _ xl).symm,
      mul_assoc] at t
    exact (dvd_mul_left _ _).trans ((mul_dvd_mul_iff_left gl.ne_zero).mp t)
  have w4 : (users A S L ∩ users A S M).card = 4 := by
    change ¬ (users A S L ∩ users A S M).card = 3 at three
    omega
  have one := forms_meet (A := A) (hu L l.line).1 fun d => ne (hu.same l.line m.line d)
  have cover : A \ (users A S L ∪ users A S M) ⊆ (A.filter fun p => valAt p F = 0) ∪
      (A.filter fun p => valAt p (form (u L)) = 0 ∧ valAt p (form (u M)) = 0) := by
    intro p hp
    obtain ⟨pa,no⟩ := mem_sdiff.mp hp
    rw [mem_union,not_or] at no
    have x := q.off hu l.line p pa no.1
    have y := r.off hu m.line p pa no.2
    rw [map_mul,mul_eq_zero] at x y
    have := zero p
    simp only [mem_union,mem_filter,pa,true_and]
    tauto
  have big := (card_le_card cover).trans (card_union_le _ _)
  have us : users A S L ∪ users A S M ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [card_sdiff_of_subset us,h.1] at big
  have off := off_curve h (by decide : 4 ≤ 7) q.nz q.deg.le
  have tot := card_filter_add_card_filter_not (s := A) (fun p => valAt p F = 0)
  rw [h.1] at tot
  norm_num at big off tot
  by_cases ten : (A.filter fun p => ¬ valAt p F = 0).card = 10
  · have := tight_zeros h c cov hu q.nz q.deg.le (by decide : 4 + 3 ≤ 7) ten
    omega
  let R := (A \ (L ∪ users A S L)) ∩ (A \ (M ∪ users A S M))
  have rest {K : Finset Point} (k : Seven A S K) : (A \ (K ∪ users A S K)).card = 23 := by
    have s : K ∪ users A S K ⊆ A := union_subset k.line.sub (filter_subset _ _)
    rw [card_sdiff_of_subset s,h.1,
      card_union_of_disjoint,k.six,k.seven]
    refine disjoint_left.mpr fun p a b => ?_
    obtain ⟨pa,kp⟩ := mem_filter.mp b
    have : p ∈ (S p).biUnion id := mem_biUnion.mpr ⟨K,kp,a⟩
    rw [(cov p pa).2.2] at this
    exact notMem_erase _ _ this
  have rz : (A \ (L ∪ users A S L)) ∪ (A \ (M ∪ users A S M)) ⊆ A.filter fun p => valAt p F = 0 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp <;> obtain ⟨pa,no⟩ := mem_sdiff.mp hp <;>
      rw [mem_union,not_or] at no
    · exact mem_filter.mpr ⟨pa,q.zero p pa no.1 no.2⟩
    · exact mem_filter.mpr ⟨pa,zero p (r.zero p pa no.1 no.2)⟩
  have rn : 21 ≤ R.card := by
    have a := card_le_card rz
    have b := card_union_add_card_inter (A \ (L ∪ users A S L)) (A \ (M ∪ users A S M))
    rw [rest l,rest m] at b
    change _ = _ at b
    unfold R
    omega
  have fiber : ∃ t ∈ ((S x).erase L).erase M, 5 ≤ (R ∩ t).card := by
    by_contra! small
    have sub : R ⊆ (((S x).erase L).erase M).biUnion fun t => R ∩ t := by
      intro p hp
      obtain ⟨p1,p2⟩ := mem_inter.mp hp
      obtain ⟨pa,n1⟩ := mem_sdiff.mp p1
      obtain ⟨_,n2⟩ := mem_sdiff.mp p2
      rw [mem_union,not_or] at n1 n2
      have : p ∈ (S x).biUnion id := by
        rw [(cov x xa).2.2]
        exact mem_erase.mpr ⟨fun e => n1.2 (e ▸ xm.1),pa⟩
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => n2.1 (e ▸ pt),
        mem_erase.mpr ⟨fun e => n1.1 (e ▸ pt),ht⟩⟩,mem_inter.mpr ⟨hp,pt⟩⟩
    have a := (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun t ht => Nat.le_of_lt_succ (small t ht)))
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,(mem_filter.mp xm.2).2⟩),
      card_erase_of_mem xl,(cov x xa).1] at a
    omega
  obtain ⟨t,ht,five⟩ := fiber
  obtain ⟨tl,hs⟩ := mem_erase.mp (mem_erase.mp ht).2
  have line := (cov x xa).2.1 t hs
  obtain ⟨Z,zs,zn⟩ := exists_subset_card_eq five
  refine nx (q.step h c cov hu l xm.1 hs tl (line_dvd_quartic (hu t line).1 q.deg.le zn ?_ ?_))
  · intro p hp
    have pt := (mem_inter.mp (zs hp)).2
    exact (form_through _ _).mp ((hu.mem line (line.sub pt)).mpr pt)
  · intro p hp
    exact (mem_filter.mp (rz (mem_union_left _ (mem_inter.mp (mem_inter.mp (zs hp)).1).1))).2
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A T : Finset Point} {S : Point → Finset (Finset Point)}
  {D F : Finset (Finset Point)} {C : Finset (Finset (Finset Point))}
def mixedFives (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) :=
  (linesOf A 5).filter fun l => 3 ≤ (users A S l ∩ exterior A C).card ∧
    (users A S l ∩ exterior A C).card < (users A S l).card
theorem four_charge (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (four : C.card = 4)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623) :
    8*(∑ x ∈ exterior A C, num S x 3) + 13*((∑ x ∈ exterior A C, num S x 4) +
      ∑ x ∈ exterior A C, num S x 5) + 13*(mixedFives A S C).card + 80*(plain A C).card ≤
      796 + 11*fixedFours A S + 8*sideHits A C := by
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have line (l) (hl : l ∈ traces A) :
      8*(if l.card = 3 then (users A S l ∩ exterior A C).card else 0) +
      13*(if l.card = 4 then (users A S l ∩ exterior A C).card else 0) +
      13*(if l.card = 5 then (users A S l ∩ exterior A C).card else 0) +
      13*(if l.card = 5 then (if 3 ≤ (users A S l ∩ exterior A C).card ∧
        (users A S l ∩ exterior A C).card < (users A S l).card then 1 else 0) else 0) +
      80*(if l.card = 6 then 1 else 0) + 8*(sidesOf A C l).card ≤
    4*cost l + 11*(if l.card = 4 then ((triads A S).filter fun t => l ∈ t.2).card else 0) +
      8*(if l.card = 6 then (sidesOf A C l).card else 0) := by
    have ll := trace_mem.mp hl
    have cap := ll.le c
    obtain ⟨_,five,four,_⟩ := sharp_users h c S cov ll
    have sz := sidesOf_size h c fam l
    have su := sidesOf_users h cov fam ll
    have three := three_exterior h c cov all ll
    have fe := four_exterior h c cov all ll
    have sub : (users A S l ∩ exterior A C).card ≤ (users A S l).card :=
      card_le_card inter_subset_left
    unfold cost
    generalize (sidesOf A C l).card = s at *
    generalize (users A S l ∩ exterior A C).card = e at *
    generalize (users A S l).card = u at *
    generalize ((triads A S).filter fun t => l ∈ t.2).card = v at *
    split_ifs <;> omega
  have s := sum_le_sum line
  have t := sides_total h cov fam
  have r := rich_count h c fam
  rw [← sideHits_eq h c fam,num_sum cov,num_sum cov,num_sum cov,fixedFours,fixed_swap cov,mixedFives,
    card_filter]
  simp only [linesOf] at r budget ⊢
  have k := cost_eq A
  simp only [linesOf] at k
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,mul_one] at s ⊢
  simp only [sum_filter] at s ⊢
  simp only [card_filter] at s k r budget ⊢
  omega
theorem exterior_share (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) {x y : Point} (hx : x ∈ exterior A C)
    (hy : y ∈ exterior A C) (ne : x ≠ y) (big : 4 ≤ (S x ∩ S y).card) :
    ∃ t ∈ triads A S, x ∈ t.1 := by
  have xa := (mem_sdiff.mp hx).1
  have ya := (mem_sdiff.mp hy).1
  have lines (l) (hl : l ∈ S x ∩ S y) : IsLine A l := (cov x xa).2.1 l (mem_inter.mp hl).1
  have off : x ∉ (S x ∩ S y).biUnion id := fun m => by
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp m
    exact cover_off (cov x xa) (mem_inter.mp hl).1 xl
  rcases common_six h c xa ne (cov x xa) (cov y ya) with q | ⟨q,_⟩ | ⟨q,r⟩ | ⟨q,r⟩
  · omega
  · omega
  · exact (off (exterior_sub _ ((all _).mpr (family_of_thirty c q lines r.ge)) hx)).elim
  have cap := six_union_capacity h q lines
  have t := triad_of_maximal_six h cov q (fun l hl => ⟨lines l hl,card_pos.mp (by
    have := IsCover.line_lower h xa (cov x xa) (mem_inter.mp hl).1; omega)⟩) (by omega)
  have xt := mem_sdiff.mpr ⟨xa,off⟩
  exact ⟨(_,_),(mem_triads cov).mpr ⟨t,t.external_of_member h c cov xt fun D d =>
    exterior_sub D ((all D).mpr d) hx⟩,xt⟩
def spares (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) :=
  (exterior A C).filter fun x => (S x ∩ C.biUnion id).card = 0 ∧ 2 ≤ num S x 3
theorem triad_variable (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) {t : Finset Point × Finset (Finset Point)}
    (ht : t ∈ triads A S) {x : Point} (xt : x ∈ t.1) :
    num S x 2 + num S x 3 + (S x ∩ C.biUnion id).card ≤ 1 := by
  obtain ⟨tr,ext⟩ := (mem_triads cov).mp ht
  have sub := tr.fixed x xt
  have dis : Disjoint t.2 (((S x).filter fun l => l.card = 2) ∪ ((S x).filter fun l => l.card = 3) ∪
      (S x ∩ C.biUnion id)) := by
    refine disjoint_left.mpr fun l lt lc => ?_
    have := external_fixed_size h c cov tr ext l lt
    rcases mem_union.mp lc with q | q
    · rcases mem_union.mp q with q | q <;> have := (mem_filter.mp q).2 <;> omega
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp (mem_inter.mp q).2
    exact disjoint_left.mp (external_no_carriers h c cov tr ext (fam D hd)) lt ld
  have a := card_le_card (union_subset sub (union_subset (union_subset
    (filter_subset (fun l => l.card = 2) (S x)) (filter_subset (fun l => l.card = 3) (S x)))
    (inter_subset_left : S x ∩ C.biUnion id ⊆ S x)))
  rw [card_union_of_disjoint dis,card_union_of_disjoint,card_union_of_disjoint,tr.six,
    (cov x (tr.sub xt)).1] at a
  · unfold num; omega
  · exact disjoint_left.mpr fun l p q => by
      have := (mem_filter.mp p).2; have := (mem_filter.mp q).2; omega
  · refine disjoint_left.mpr fun l p q => ?_
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp (mem_inter.mp q).2
    have := ((fam D hd).2.1 l ld).2
    rcases mem_union.mp p with q | q <;> have := (mem_filter.mp q).2 <;> omega
theorem two_in_triad (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) {x : Point} (hx : x ∈ exterior A C)
    (pos : num S x 2 ≠ 0) : ∃ t ∈ triads A S, x ∈ t.1 := by
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  obtain ⟨T,xt,t⟩ := two_point_triad h cov (mem_sdiff.mp hx).1 (mem_filter.mp hl).1 (mem_filter.mp hl).2
  exact ⟨(T,_),(mem_triads cov).mpr ⟨t,t.external_of_member h c cov xt fun D d =>
    exterior_sub D ((all D).mpr d) hx⟩,xt⟩
theorem four_threes (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (four : C.card = 4) :
    4*(∑ x ∈ exterior A C, num S x 3) + carrierUses A S C + 4*(∑ x ∈ exterior A C, num S x 2) ≤
      4*(exterior A C).card + 4*(spares A S C).card + 4*missedPairs A C := by
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have p (x) (hx : x ∈ exterior A C) : 4*num S x 3 + (S x ∩ C.biUnion id).card + 4*num S x 2 ≤
      4 + 4*(if (S x ∩ C.biUnion id).card = 0 ∧ 2 ≤ num S x 3 then 1 else 0) +
      4*((S x ∩ C.biUnion id).card*(num S x 6 - 1 - excess S x)) := by
    by_cases two : num S x 2 = 0
    · obtain ⟨n,s⟩ := cover_counts h c cov (mem_sdiff.mp hx).1
      have a := exterior_carriers h c cov fam hx
      generalize (S x ∩ C.biUnion id).card = b at *
      rcases Nat.eq_zero_or_pos b with z | z
      · subst z
        split_ifs <;> omega
      have := Nat.mul_le_mul_right (num S x 6 - 1 - excess S x) z
      split_ifs <;> omega
    obtain ⟨t,ht,xt⟩ := two_in_triad h c cov all hx two
    have := triad_variable h c cov fam ht xt
    omega
  have s := sum_le_sum p
  have m : ∑ x ∈ exterior A C, (S x ∩ C.biUnion id).card * (num S x 6 - 1 - excess S x) ≤
    missedPairs A C := exterior_missed h c cov fam
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at s
  unfold carrierUses spares
  omega
theorem spare_choice (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) :
    ∃ g : Point → Finset (Finset Point), Set.InjOn g (spares A S C) ∧
      ∀ x ∈ spares A S C, g x ⊆ plain A C ∧ (g x).card = 4 ∧ g x ⊆ S x ∧
        ∀ t ∈ triads A S, x ∉ t.1 := by
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have ex (x) (hx : x ∈ spares A S C) : ∃ G ⊆ S x ∩ plain A C, G.card = 4 := by
    obtain ⟨xe,z,two⟩ := mem_filter.mp hx
    have xa := (mem_sdiff.mp xe).1
    obtain ⟨n,s⟩ := cover_counts h c cov xa
    refine exists_subset_card_eq ((show 4 ≤ num S x 6 by omega).trans (card_le_card fun l hl => ?_))
    obtain ⟨ls,six⟩ := mem_filter.mp hl
    refine mem_inter.mpr ⟨ls,mem_plain.mpr ⟨(cov x xa).2.1 l ls,six,fun lc => ?_⟩⟩
    exact notMem_empty l (card_eq_zero.mp z ▸ mem_inter.mpr ⟨ls,lc⟩)
  choose! g gs gn using ex
  have away (x) (hx : x ∈ spares A S C) (t) (ht : t ∈ triads A S) : x ∉ t.1 := fun xt => by
    have := triad_variable h c cov fam ht xt
    have := (mem_filter.mp hx).2.2
    omega
  refine ⟨g,fun x hx y hy e => ?_,fun x hx => ⟨(gs x hx).trans inter_subset_right,gn x hx,
    (gs x hx).trans inter_subset_left,away x hx⟩⟩
  by_contra ne
  have sub : g x ⊆ S x ∩ S y := subset_inter ((gs x hx).trans inter_subset_left)
    (e ▸ (gs y hy).trans inter_subset_left)
  obtain ⟨t,ht,xt⟩ := exterior_share h c cov all (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne
    ((gn x hx).ge.trans (card_le_card sub))
  exact away x hx t ht xt
def sevens (A : Finset Point) (S : Point → Finset (Finset Point))
    (C : Finset (Finset (Finset Point))) := (plain A C).filter fun l => (users A S l).card = 7
theorem sevens_mem (all : ∀ D, D ∈ C ↔ CarrierFamily A D) {l : Finset Point}
    (hl : l ∈ sevens A S C) : Seven A S l := by
  obtain ⟨p,n⟩ := mem_filter.mp hl
  obtain ⟨a,b,e⟩ := mem_plain.mp p
  exact ⟨a,b,n,fun D d ld => e (mem_biUnion.mpr ⟨D,(all D).mpr d,ld⟩)⟩
theorem four_sixes (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) :
    outerUses A S C + innerUses A S C ≤ 6*(plain A C).card + (sevens A S C).card := by
  have p (l) (hl : l ∈ plain A C) : (users A S l ∩ exterior A C).card +
      (users A S l \ exterior A C).card ≤ 6 + (if (users A S l).card = 7 then 1 else 0) := by
    obtain ⟨ll,six,_⟩ := mem_plain.mp hl
    have a := card_sdiff_add_card_inter (users A S l) (exterior A C)
    have u := (sharp_users h c S cov ll).1 six.le
    split_ifs <;> omega
  have s := sum_le_sum p
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at s
  unfold outerUses innerUses sevens
  omega
theorem fixed_shape (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (fam : ∀ D ∈ C, CarrierFamily A D) (t : Triad A S T F) (ext : External A T) :
    ∃ p4 p5 p6, (F ∩ sevens A S C).card = p4+p5+p6 ∧ p4 ≤ (F.filter fun l => l.card = 4).card ∧
      p5 + (F ∩ plain A C).card + (F.filter fun l => l.card = 4).card ≤ 6 ∧
      p5 + 2*p6 + 6 + 2*(F.filter fun l => l.card = 4).card ≤ 2*(F ∩ plain A C).card := by
  have inj := seven_fixed_injection h c cov t (external_partner h c cov t ext)
  have le : (F ∩ sevens A S C).card ≤ (F.filter fun l => (users A S l).card = 7).card :=
    card_le_card fun l hl => mem_filter.mpr ⟨(mem_inter.mp hl).1,(mem_filter.mp (mem_inter.mp hl).2).2⟩
  obtain ⟨P,ps,pn⟩ := exists_subset_card_eq (le.trans inj)
  have ex : F ∩ plain A C = F.filter fun l => l.card = 6 := by
    ext l
    simp only [mem_inter,mem_filter,mem_plain]
    refine and_congr_right fun hl => ⟨fun q => q.2.1,fun q => ⟨t.lines cov l hl,q,fun lc => ?_⟩⟩
    obtain ⟨D,hd,ld⟩ := mem_biUnion.mp lc
    exact disjoint_left.mp (external_no_carriers h c cov t ext (fam D hd)) hl ld
  have q := private_incidence F
  rw [(t.covered h cov).2] at q
  have pf : P = F.filter fun l => l ∈ P := by
    rw [filter_mem_eq_inter]; exact (inter_eq_right.mpr (ps.trans (filter_subset _ _))).symm
  have size (l) (hl : l ∈ F) : (if l.card = 4 then 1 else 0) + (if l.card = 5 then 1 else 0) +
      (if l.card = 6 then 1 else 0) = 1 ∧
      l.card + (privateNodes F l).card + 4*(if l.card = 4 then 1 else 0) +
      2*(if l.card = 5 then 1 else 0) + (if l.card = 5 ∧ l ∈ P then 1 else 0) +
      2*(if l.card = 6 ∧ l ∈ P then 1 else 0) ≤ 12 ∧
      (if l.card = 4 ∧ l ∈ P then 1 else 0) + (if l.card = 5 ∧ l ∈ P then 1 else 0) +
      (if l.card = 6 ∧ l ∈ P then 1 else 0) = if l ∈ P then 1 else 0 := by
    have := external_fixed_size h c cov t ext l hl
    have := (t.lines cov l hl).le c
    have := card_le_card (privateNodes_sub F l)
    by_cases lp : l ∈ P
    · have := (mem_filter.mp (ps lp)).2
      simp only [lp,and_true,if_true]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
    simp only [lp,and_false,if_false]
    exact ⟨by split_ifs <;> omega,by split_ifs <;> omega,by simp⟩
  have a := sum_congr rfl fun l hl => (size l hl).1
  have b := sum_le_sum fun l hl => (size l hl).2.1
  have d := sum_congr rfl fun l hl => (size l hl).2.2
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,t.six] at a b d q
  rw [← pf] at d
  have s4 : (F.filter fun l => l.card = 4 ∧ l ∈ P).card ≤ (F.filter fun l => l.card = 4).card :=
    card_le_card fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.1⟩
  have s5 : (F.filter fun l => l.card = 5 ∧ l ∈ P).card ≤ (F.filter fun l => l.card = 5).card :=
    card_le_card fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.1⟩
  rw [ex]
  exact ⟨_,_,_,by rw [← pn]; exact d.symm,s4,by omega,by omega⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A T : Finset Point} {S : Point → Finset (Finset Point)}
  {D F : Finset (Finset Point)} {C : Finset (Finset (Finset Point))}
theorem averaging {ι : Type*} (b : ι → ℕ) (n : ℕ) (Z : Finset ι) (size : Z.card = n+3)
    (three : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, x ≠ y → x ≠ z → y ≠ z → 3 ≤ b x + b y + b z) :
    n+3 ≤ ∑ x ∈ Z, b x := by
  induction n generalizing Z with
  | zero =>
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp size
    have := three x (by simp) y (by simp) z (by simp) xy xz yz
    rw [sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton]
    omega
  | succ n ih =>
    have p (x) (hx : x ∈ Z) : n+3+b x ≤ ∑ x ∈ Z, b x := by
      have := ih (Z.erase x) (by rw [card_erase_of_mem hx,size]; omega) fun a ha b hb c hc =>
        three a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2
      rw [← add_sum_erase Z b hx]
      omega
    have s := sum_le_sum p
    rw [sum_add_distrib,sum_const,sum_const,size,smul_eq_mul,smul_eq_mul] at s
    refine Nat.le_of_mul_le_mul_left (?_ : (n+3)*(n+1+3) ≤ (n+3)*_) (by omega)
    linarith only [s]
theorem sevens_triple {L M N : Finset Point} (n : (exterior A C).card = 12)
    (hl : L ∈ sevens A S C) (hm : M ∈ sevens A S C) (hn : N ∈ sevens A S C)
    (lm : (users A S L ∩ users A S M).card ≤ 2) (ln : (users A S L ∩ users A S N).card ≤ 2)
    (mn : (users A S M ∩ users A S N).card ≤ 2) : 3 ≤ (users A S L \ exterior A C).card +
      (users A S M \ exterior A C).card + (users A S N \ exterior A C).card := by
  have a (K) (hk : K ∈ sevens A S C) : (users A S K \ exterior A C).card +
      (users A S K ∩ exterior A C).card = 7 := by
    rw [card_sdiff_add_card_inter]; exact (mem_filter.mp hk).2
  have := a L hl; have := a M hm; have := a N hn
  let p (K) := users A S K ∩ exterior A C
  have small (K K') (q : (users A S K ∩ users A S K').card ≤ 2) : (p K ∩ p K').card ≤ 2 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans q
  have b := card_union_add_card_inter (p L) (p M)
  have c := card_union_add_card_inter (p L ∪ p M) (p N)
  have d : ((p L ∪ p M) ∩ p N).card ≤ 4 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add (small L N ln) (small M N mn))
  have e : (p L ∪ p M ∪ p N).card ≤ 12 := n ▸ card_le_card
    (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  have := small L M lm
  unfold p at *
  omega
theorem sevens_pair (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) (all : ∀ D, D ∈ C ↔ CarrierFamily A D)
    (n : (exterior A C).card = 12) (t : Triad A S T F) (ext : External A T) {L M : Finset Point}
    (hl : L ∈ sevens A S C) (hm : M ∈ sevens A S C) (ne : L ≠ M) (lf : L ∉ F) (mf : M ∉ F)
    (lm : (users A S L ∩ users A S M).card ≤ 2) :
    3 + ∑ x ∈ T, num S x 2 ≤ innerUses A S C + 3 := by
  let U := users A S L ∪ users A S M
  have a := card_union_add_card_inter (users A S L) (users A S M)
  rw [(mem_filter.mp hl).2,(mem_filter.mp hm).2] at a
  change U.card + _ = _ at a
  have te := external_exterior all t.sub ext
  have cover : U ⊆ (U \ exterior A C) ∪ ((exterior A C \ T) ∪ (T ∩ U)) := by
    intro x hx
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have b := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_sdiff_of_subset te,n,t.three] at b
  have inner : (U \ exterior A C).card ≤ innerUses A S C := by
    have q : (U \ exterior A C).card ≤ (users A S L \ exterior A C).card +
        (users A S M \ exterior A C).card := by
      unfold U
      rw [union_sdiff_distrib]
      exact card_union_le _ _
    refine q.trans ?_
    rw [← sum_pair (f := fun l => (users A S l \ exterior A C).card) ne]
    exact sum_le_sum_of_subset (insert_subset (mem_filter.mp hl).1
      (singleton_subset_iff.mpr (mem_filter.mp hm).1))
  have small (x) (hx : x ∈ T) : num S x 2 + (if x ∈ U then 1 else 0) ≤ 1 := by
    have sub := t.fixed x hx
    have xa := t.sub hx
    have key (K) (k : K ∈ sevens A S C) (kf : K ∉ F) (xk : x ∈ users A S K) : num S x 2 = 0 := by
      have e := eq_of_subset_of_card_le (insert_subset (mem_filter.mp xk).2 sub)
        (by rw [card_insert_of_notMem kf,t.six,(cov x xa).1])
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l hl two => ?_)
      rw [← e] at hl
      rcases mem_insert.mp hl with rfl | lf
      · have := (mem_plain.mp (mem_filter.mp k).1).2.1; omega
      exact absurd (external_fixed_size h c cov t ext l lf) (by omega)
    have one : num S x 2 ≤ 1 := by
      have := triad_variable h c cov (fun D hd => (all D).mp hd) ((mem_triads cov).mpr ⟨t,ext⟩ :
        (T,F) ∈ triads A S) hx
      omega
    split_ifs with xu
    · rcases mem_union.mp xu with q | q
      · rw [key L hl lf q]
      · rw [key M hm mf q]
    · omega
  have s := sum_le_sum small
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,sum_const,t.three] at s
  simp only [smul_eq_mul] at s
  omega
theorem fixed_seven_cost (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y))
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (four : C.card = 4)
    (t : Triad A S T F) (ext : External A T) {L : Finset Point} (lf : L ∈ F)
    (hl : L ∈ sevens A S C) :
    4 ≤ 2*innerUses A S C + activeJoins A S C + (mixedFives A S C).card := by
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  obtain ⟨M,mf,eq⟩ := external_partner h c cov t ext L lf (mem_filter.mp hl).2
  have te := external_exterior all t.sub ext
  have per (D) (hd : D ∈ C) : 1 ≤ (users A S L ∩ (A \ D.biUnion id)).card +
      (silent A S D \ C.biUnion id).card + (∑ l ∈ plain A C, (users A S l ∩ (A \ D.biUnion id)).card) +
      ∑ l ∈ mixedFives A S C, (users A S l ∩ (A \ D.biUnion id)).card := by
    let B := A \ D.biUnion id
    by_contra! none
    have z1 : (users A S L ∩ B).card = 0 := by change (users A S L ∩ B).card + _ + _ + _ < 1 at none; omega
    have sub : B ⊆ (F.erase M).biUnion fun l => l ∩ B := by
      intro x hx
      by_contra no
      refine notMem_empty x (card_eq_zero.mp z1 ▸ mem_inter.mpr ⟨?_,hx⟩)
      rw [eq]
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun m => no ?_⟩
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨xl,hx⟩⟩
    have big : ∃ l ∈ F.erase M, 2 ≤ (l ∩ B).card := by
      by_contra! small
      have a := (card_le_card sub).trans (card_biUnion_le.trans
        (sum_le_sum fun l hl => Nat.le_of_lt_succ (small l hl)))
      rw [(fam D hd).off_card h,sum_const,card_erase_of_mem mf,t.six] at a
      norm_num at a
    obtain ⟨l,hl,two⟩ := big
    have hl := (mem_erase.mp hl).2
    have ll := t.lines cov l hl
    have lc : l ∉ C.biUnion id := fun q => by
      obtain ⟨E,he,le⟩ := mem_biUnion.mp q
      exact disjoint_left.mp (external_no_carriers h c cov t ext (fam E he)) hl le
    have use : (users A S l ∩ B).Nonempty := by
      by_cases three : (l ∩ B).card = 3
      · exact card_pos.mp (by rw [(fam D hd).three_users h cov ll three]; decide)
      have := (fam D hd).meet_le_three h ll
      change (l ∩ B).card ≤ 3 at this
      rw [← not_disjoint_iff_nonempty_inter]
      intro dis
      have : l ∈ silent A S D \ C.biUnion id := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨trace_mem.mpr ll,show (l ∩ B).card = 2 by omega,dis⟩,lc⟩
      have := card_pos.mpr ⟨l,this⟩
      omega
    have pos := card_pos.mpr use
    have tu : T ⊆ users A S l ∩ exterior A C := fun x hx =>
      mem_inter.mpr ⟨mem_filter.mpr ⟨t.sub hx,t.fixed x hx hl⟩,te hx⟩
    have e3 := card_le_card tu
    rw [t.three] at e3
    have more : (users A S l ∩ exterior A C).card + (users A S l ∩ B).card ≤ (users A S l).card := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset inter_subset_left inter_subset_left)
      exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (mem_inter.mp hy).2).2
        (exterior_sub D hd (mem_inter.mp hx).2)
    have cap := ll.le c
    have low := external_fixed_size h c cov t ext l hl
    have su := sharp_users h c S cov ll
    have five6 : l.card = 5 ∨ l.card = 6 := by omega
    rcases five6 with e | e
    · have m : l ∈ mixedFives A S C := mem_filter.mpr ⟨mem_filter.mpr ⟨trace_mem.mpr ll,e⟩,e3,by omega⟩
      have := single_le_sum (f := fun l => (users A S l ∩ B).card) (fun _ _ => Nat.zero_le _) m
      change _ + _ + _ + (∑ l ∈ mixedFives A S C, (users A S l ∩ B).card) < 1 at none
      omega
    · have m : l ∈ plain A C := mem_plain.mpr ⟨ll,e,lc⟩
      have := single_le_sum (f := fun l => (users A S l ∩ B).card) (fun _ _ => Nat.zero_le _) m
      change _ + _ + (∑ l ∈ plain A C, (users A S l ∩ B).card) + _ < 1 at none
      omega
  have s := sum_le_sum per
  have split (l : Finset Point) : ∑ D ∈ C, (users A S l ∩ (A \ D.biUnion id)).card ≤
      (users A S l \ exterior A C).card := by
    rw [← card_biUnion]
    · refine card_le_card (biUnion_subset.mpr fun D hd x hx => ?_)
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨a,fun e => (mem_sdiff.mp b).2 (exterior_sub D hd e)⟩
    exact fun D hd E he ne => ((carrier_pair h c (fam D hd) (fam E he) ne).2.1).mono
      inter_subset_right inter_subset_right
  have one : ∑ D ∈ C, (users A S L ∩ (A \ D.biUnion id)).card ≤ innerUses A S C :=
    (split L).trans (single_le_sum (f := fun l => (users A S l \ exterior A C).card)
      (fun _ _ => Nat.zero_le _) (mem_filter.mp hl).1)
  have mix : ∑ D ∈ C, ∑ l ∈ mixedFives A S C, (users A S l ∩ (A \ D.biUnion id)).card ≤
      (mixedFives A S C).card := by
    rw [sum_comm,card_eq_sum_ones]
    refine sum_le_sum fun l hl => (split l).trans ?_
    obtain ⟨lm,e,_⟩ := mem_filter.mp hl
    have a := (sharp_users h c S cov (trace_mem.mp (mem_filter.mp lm).1)).2.1 (mem_filter.mp lm).2.le
    have b := card_sdiff_add_card_inter (users A S l) (exterior A C)
    omega
  have quiet : ∑ D ∈ C, (silent A S D \ C.biUnion id).card ≤ activeJoins A S C := by
    have p (D) (hd : D ∈ C) : (silent A S D \ C.biUnion id).card +
        ((C.biUnion id).filter fun l => (l ∩ (A \ D.biUnion id)).card = 2).card ≤
        3 + ((C.biUnion id).filter fun l => (l ∩ (A \ D.biUnion id)).card = 2 ∧
          ¬ Disjoint (users A S l) (A \ D.biUnion id)).card := by
      have a := silent_card h c cov (fam D hd)
      have b := card_sdiff_add_card_inter (silent A S D) (C.biUnion id)
      have e : ((C.biUnion id).filter fun l => (l ∩ (A \ D.biUnion id)).card = 2) ⊆
          (silent A S D ∩ C.biUnion id) ∪ (C.biUnion id).filter fun l =>
            (l ∩ (A \ D.biUnion id)).card = 2 ∧ ¬ Disjoint (users A S l) (A \ D.biUnion id) := by
        intro l hl
        obtain ⟨lc,two⟩ := mem_filter.mp hl
        by_cases dis : Disjoint (users A S l) (A \ D.biUnion id)
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr
            ⟨(mem_filter.mp (carriers_rich fam lc)).1,two,dis⟩,lc⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨lc,two,dis⟩)
      have := (card_le_card e).trans (card_union_le _ _)
      omega
    have s := sum_le_sum p
    have x := crossings_sum h c fam
    simp only [crossings,card_filter] at x
    rw [sum_comm] at x
    simp only [← card_filter,four] at x
    simp only [sum_add_distrib,sum_const,four,smul_eq_mul] at s
    unfold activeJoins
    omega
  simp only [sum_add_distrib,sum_const,four,smul_eq_mul] at s
  rw [← inner_split h c fam] at s
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
variable {A : Finset Point}
theorem choose_four (q f : ℕ) (hq : q ≤ 5) (hf : f ≤ q.choose 4) :
    (q ≤ 3 → f = 0) ∧ (q = 4 → f ≤ 1) ∧ f ≤ 5 := by
  have k : (q ≤ 3 → q.choose 4 = 0) ∧ (q = 4 → q.choose 4 = 1) ∧ q.choose 4 ≤ 5 := by
    clear hf; revert q; decide
  exact ⟨fun a => Nat.le_zero.mp (k.1 a ▸ hf),fun a => k.2.1 a ▸ hf,hf.trans k.2.2⟩
theorem four_impossible_of (h : IsGC 7 A) (c : Capped A 6)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623)
    (limit : (linesOf A 6).card ≤ 25) {C : Finset (Finset (Finset Point))}
    (all : ∀ D, D ∈ C ↔ CarrierFamily A D) (four : C.card = 4) : False := by
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  have fam (D) (hd : D ∈ C) := (all D).mp hd
  have n : (exterior A C).card = 12 := by
    have : (exterior A C).card + 6*C.card = 36 := (carrier_totals h c fam).2
    omega
  have active := active_bound h c cov fam
  have missed := missed_bound h c cov fam
  have rich := rich_count h c fam
  have charge := four_charge h c cov all four budget
  have threes := four_threes h c cov all four
  have sixes := four_sixes (C := C) h c cov
  have sides := sides_inner h c cov fam
  have six := sixes_sum cov fam
  have count : (∑ x ∈ exterior A C, num S x 2) + (∑ x ∈ exterior A C, num S x 3) +
      (∑ x ∈ exterior A C, num S x 4) + (∑ x ∈ exterior A C, num S x 5) +
      (∑ x ∈ exterior A C, num S x 6) = 84 := by
    rw [show 84 = (exterior A C).card * 7 by rw [n],← smul_eq_mul,← sum_const]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x hx => (cover_counts h c cov (mem_sdiff.mp hx).1).1
  obtain ⟨g,inj,gs⟩ := spare_choice h c cov all
  have twos := twos_bound h c cov all
  have cap : (plain A C).card ≤ 5 := by omega
  have z5 : (sevens A S C).card ≤ (plain A C).card := card_filter_le _ _
  rw [four] at active missed
  rw [n] at threes
  norm_num at active missed
  obtain ⟨a,ha⟩ : ∃ a, carrierUses A S C + a = 16 := ⟨16 - carrierUses A S C,by omega⟩
  have quiet : 2*activeJoins A S C ≤ 3*a := by omega
  have pairs : 2*missedPairs A C + 2*sideHits A C ≤ 3*a + 2*innerUses A S C := by omega
  have uses : carrierUses A S C + outerUses A S C + (∑ x ∈ exterior A C, num S x 2) +
      (∑ x ∈ exterior A C, num S x 3) + (∑ x ∈ exterior A C, num S x 4) +
      (∑ x ∈ exterior A C, num S x 5) = 84 := by omega
  clear active missed six count rich budget limit
  have two (L M) (hl : L ∈ sevens A S C) (hm : M ∈ sevens A S C) (ne : L ≠ M)
      (no : ∀ t ∈ triads A S, L ∈ t.2 → M ∉ t.2) : (users A S L ∩ users A S M).card ≤ 2 := by
    by_contra! big
    obtain ⟨T,F,t,ext,lf,mf⟩ := seven_common h c cov (sevens_mem all hl) (sevens_mem all hm) ne big
    exact no (T,F) ((mem_triads cov).mpr ⟨t,ext⟩) lf mf
  rcases (triads A S).eq_empty_or_nonempty with e | ⟨⟨T,F⟩,ht⟩
  ·
    have i0 : fixedFours A S = 0 := by rw [fixedFours,e,sum_empty]
    rw [e,card_empty] at twos
    change ∑ x ∈ exterior A C, num S x 2 ≤ 3*0 at twos
    have f : (spares A S C).card ≤ (plain A C).card.choose 4 := by
      rw [← card_powersetCard]
      exact card_le_card_of_injOn g (fun x hx => mem_powersetCard.mpr ⟨(gs x hx).1,(gs x hx).2.1⟩) inj
    have av (z : 3 ≤ (sevens A S C).card) : (sevens A S C).card ≤ innerUses A S C := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' z
      rw [hm]
      refine (averaging (fun l => (users A S l \ exterior A C).card) m _ hm fun x hx y hy z hz xy xz yz =>
        sevens_triple n hx hy hz (two x y hx hy xy ?_) (two x z hx hz xz ?_)
          (two y z hy hz yz ?_)).trans (sum_le_sum_of_subset (filter_subset _ _))
      all_goals rw [e]; simp
    refine GascaCount.four_no_triad (a := a)
      (d3 := ∑ x ∈ exterior A C, num S x 3) (d4 := ∑ x ∈ exterior A C, num S x 4)
      (d5 := ∑ x ∈ exterior A C, num S x 5) (y := outerUses A S C) (c := carrierUses A S C)
      cap (by omega) ha (by omega) sides (D := missedPairs A C) pairs
      (f := (spares A S C).card) (by omega) ?_ sixes z5 av
    exact choose_four _ _ cap f
  obtain ⟨t,ext⟩ : Triad A S T F ∧ External A T := (mem_triads cov).mp ht
  obtain ⟨p4,p5,p6,partners,hfour,hfive,loss⟩ := fixed_shape h c cov fam t ext
  by_cases one : ∀ u ∈ triads A S, u = (T,F)
  ·
    have eq : triads A S = {(T,F)} := eq_singleton_iff_unique_mem.mpr ⟨ht,one⟩
    have ie : fixedFours A S = (F.filter fun l => l.card = 4).card := by rw [fixedFours,eq,sum_singleton]
    have i1 := (triad_shape h c cov t ext).1
    rw [eq,card_singleton] at twos
    change ∑ x ∈ exterior A C, num S x 2 ≤ 3*1 at twos
    obtain ⟨v,hv⟩ : ∃ v, (∑ x ∈ exterior A C, num S x 2) + v = 3 := ⟨_,Nat.add_sub_of_le twos⟩
    have price : 4*(∑ x ∈ exterior A C, num S x 3) + carrierUses A S C ≤
        36 + 5*v + 4*(spares A S C).card + 4*missedPairs A C := by omega
    have fp := card_sdiff_add_card_inter (plain A C) F
    have fz := card_sdiff_add_card_inter (sevens A S C) F
    have gz : (sevens A S C \ F).card ≤ (plain A C \ F).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
    rw [inter_comm] at fp fz
    have low : 3 ≤ (F ∩ plain A C).card := by linarith only [loss]
    have sevensum : outerUses A S C + innerUses A S C ≤ 6*(plain A C).card +
        ((F ∩ sevens A S C).card + (sevens A S C \ F).card) := by omega
    have remain : (sevens A S C \ F).card + (F ∩ plain A C).card ≤ (plain A C).card := by omega
    have choice : (spares A S C).card = 0 ∨ ((plain A C).card = 5 ∧ (F ∩ plain A C).card = 3 ∧
        (spares A S C).card ≤ 3) := by
      clear charge threes sixes sides pairs uses quiet price sevensum remain twos hv partners hfour hfive loss
      rcases (spares A S C).eq_empty_or_nonempty with e | ⟨x,hx⟩
      · exact Or.inl (by rw [e,card_empty])
      have inner (x) (hx : x ∈ spares A S C) : (g x ∩ F).card ≤ 2 := by
        by_contra! big
        obtain ⟨_,_,sub,no⟩ := gs x hx
        exact no _ ht (external_three_fixed h c cov t ext (mem_sdiff.mp (mem_filter.mp hx).1).1
          ((Nat.succ_le_of_lt big).trans (card_le_card (inter_subset_inter sub Subset.rfl))))
      have outer (x) (hx : x ∈ spares A S C) : g x \ F ⊆ plain A C \ F :=
        sdiff_subset_sdiff (gs x hx).1 Subset.rfl
      have tally (x) (hx : x ∈ spares A S C) : (g x \ F).card + (g x ∩ F).card = 4 :=
        (card_sdiff_add_card_inter _ _).trans (gs x hx).2.1
      have a := tally x hx; have b := inner x hx; have d := card_le_card (outer x hx)
      have s3 : (F ∩ plain A C).card = 3 := by omega
      refine Or.inr ⟨by omega,s3,?_⟩
      rw [show 3 = (F ∩ plain A C).card.choose 2 by rw [s3]; rfl,← card_powersetCard]
      refine card_le_card_of_injOn (fun x => g x ∩ F) (fun y hy => mem_powersetCard.mpr
        ⟨fun l hl => mem_inter.mpr ⟨(mem_inter.mp hl).2,(gs y hy).1 (mem_inter.mp hl).1⟩,?_⟩) ?_
      · have := tally y hy; have := inner y hy; have := card_le_card (outer y hy)
        change (g y ∩ F).card = 2
        omega
      intro y hy z hz same
      refine inj hy hz ?_
      have full (y) (hy : y ∈ spares A S C) : g y \ F = plain A C \ F :=
        eq_of_subset_of_card_le (outer y hy) (by have := tally y hy; have := inner y hy; omega)
      rw [← sdiff_union_inter (g y) F,← sdiff_union_inter (g z) F,full y hy,full z hz]
      exact congrArg _ same
    have tz : ∑ x ∈ T, num S x 2 = ∑ x ∈ exterior A C, num S x 2 := by
      refine sum_subset (external_exterior all t.sub ext) fun x hx no => ?_
      by_contra pos
      obtain ⟨u,hu,xu⟩ := two_in_triad h c cov all hx pos
      rw [one u hu] at xu
      exact no xu
    refine GascaCount.four_one_triad (a := a)
      (v := v) (d2 := ∑ x ∈ exterior A C, num S x 2)
      (d3 := ∑ x ∈ exterior A C, num S x 3) (d4 := ∑ x ∈ exterior A C, num S x 4)
      (d5 := ∑ x ∈ exterior A C, num S x 5) (y := outerUses A S C) (c := carrierUses A S C)
      (D := missedPairs A C) (f := (spares A S C).card) (g := (sevens A S C \ F).card)
      (J := innerUses A S C) (H := (mixedFives A S C).card)
      cap uses ha (by rw [← ie]; exact charge) sides pairs hv price choice sevensum
      remain i1 partners hfour hfive loss ?_ ?_
    · intro g2
      obtain ⟨L,M,ne,e⟩ := card_eq_two.mp g2
      have hl := mem_sdiff.mp (show L ∈ sevens A S C \ F by rw [e]; simp)
      have hm := mem_sdiff.mp (show M ∈ sevens A S C \ F by rw [e]; simp)
      have := sevens_pair h c cov all n t ext hl.1 hm.1 ne hl.2 hm.2
        (two L M hl.1 hm.1 ne fun u hu lu => by rw [one u hu] at lu; exact (hl.2 lu).elim)
      linarith only [this,tz,hv]
    · intro pos
      obtain ⟨L,hL⟩ := card_pos.mp pos
      have := fixed_seven_cost h c cov all four t ext (mem_inter.mp hL).1 (mem_inter.mp hL).2
      linarith only [this,quiet]
  push Not at one
  obtain ⟨⟨U,G⟩,hu,ne⟩ := one
  obtain ⟨u,extU⟩ : Triad A S U G ∧ External A U := (mem_triads cov).mp hu
  have apart {a b : Finset Point × Finset (Finset Point)} (ha : a ∈ triads A S) (hb : b ∈ triads A S)
      (ne : a ≠ b) : ((a.2 ∩ plain A C) ∩ (b.2 ∩ plain A C)).card ≤ 1 := by
    obtain ⟨a1,a2⟩ := (mem_triads cov).mp ha
    obtain ⟨b1,b2⟩ := (mem_triads cov).mp hb
    exact (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (external_common_le_one h c cov a1 a2 b1 b2 fun e => ne (Prod.ext e (a1.unique cov (e ▸ b1))))
  have three {a : Finset Point × Finset (Finset Point)} (ha : a ∈ triads A S) :
      3 ≤ (a.2 ∩ plain A C).card := by
    obtain ⟨a1,a2⟩ := (mem_triads cov).mp ha
    obtain ⟨_,_,_,_,_,_,q⟩ := fixed_shape h c cov fam a1 a2
    linarith only [q]
  have eq : triads A S = {(T,F),(U,G)} := by
    refine Subset.antisymm (fun w hw => ?_) (insert_subset ht (singleton_subset_iff.mpr hu))
    by_contra no
    simp only [mem_insert,mem_singleton,not_or] at no
    exact GascaCount.three_families cap inter_subset_right inter_subset_right inter_subset_right
      (three ht) (three hu) (three hw) (apart ht hu ne.symm) (apart hw ht no.1) (apart hw hu no.2)
  obtain ⟨q5,f3,g3,_,union⟩ := GascaCount.two_families cap inter_subset_right inter_subset_right
    (three ht) (three hu) (apart ht hu ne.symm)
  simp only at f3 g3 union
  obtain ⟨r4,r5,r6,partners',hfour',_,loss'⟩ := fixed_shape h c cov fam u extU
  have z0 : (sevens A S C).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun l hl => ?_)
    have : l ∈ (F ∩ plain A C) ∪ (G ∩ plain A C) := by rw [union]; exact (mem_filter.mp hl).1
    rcases mem_union.mp this with q | q
    · have := card_pos.mpr ⟨l,mem_inter.mpr ⟨(mem_inter.mp q).1,hl⟩⟩
      omega
    · have := card_pos.mpr ⟨l,mem_inter.mpr ⟨(mem_inter.mp q).1,hl⟩⟩
      omega
  have i0 : fixedFours A S = 0 := by
    rw [fixedFours,eq,sum_pair ne.symm]
    change (F.filter _).card + (G.filter _).card = 0
    omega
  rw [eq,card_pair ne.symm] at twos
  change ∑ x ∈ exterior A C, num S x 2 ≤ 3*2 at twos
  obtain ⟨v,hv⟩ : ∃ v, (∑ x ∈ exterior A C, num S x 2) + v = 6 := ⟨_,Nat.add_sub_of_le twos⟩
  have f1 : (spares A S C).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => inj hx hy ?_
    have key (x) (hx : x ∈ spares A S C) :
        g x = plain A C \ ((F ∩ plain A C) ∩ (G ∩ plain A C)) := by
      obtain ⟨sub,k,su,no⟩ := gs x hx
      have small {a : Finset Point × Finset (Finset Point)} (ha : a ∈ triads A S) :
          (g x ∩ (a.2 ∩ plain A C)).card ≤ 2 := by
        by_contra! big
        obtain ⟨a1,a2⟩ := (mem_triads cov).mp ha
        exact no _ ha (external_three_fixed h c cov a1 a2 (mem_sdiff.mp (mem_filter.mp hx).1).1
          ((Nat.succ_le_of_lt big).trans (card_le_card (inter_subset_inter su inter_subset_left))))
      exact GascaCount.unique_four_choice cap inter_subset_right inter_subset_right
        (three ht) (three hu) (apart ht hu ne.symm) sub k (small ht) (small hu)
    rw [key x hx,key y hy]
  rw [z0,q5] at sixes
  rw [i0,q5] at charge
  refine GascaCount.four_two_triads (a := a)
    (v := v) (d2 := ∑ x ∈ exterior A C, num S x 2)
    (d3 := ∑ x ∈ exterior A C, num S x 3) (d4 := ∑ x ∈ exterior A C, num S x 4)
    (d5 := ∑ x ∈ exterior A C, num S x 5) (y := outerUses A S C) (c := carrierUses A S C)
    (D := missedPairs A C) (J := innerUses A S C) (H := (mixedFives A S C).card)
    uses ha (by omega) sides pairs hv (by omega) (by omega)
theorem not_four_collections (h : IsGC 7 A) (cap : Capped A 6)
    (budget : 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card ≤ 623)
    (limit : (linesOf A 6).card ≤ 25) : (collections A).card ≠ 4 :=
  four_impossible_of h cap budget limit (collection_mem A)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
theorem four_collections {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 6) :
    (collections A).card = 4 := by
  have r := three_four_five h cap
  have n := not_five_collections h cap (node_budget h cap) (six_limit h)
  have m := three_collections_impossible h cap (node_budget h cap) (six_limit h)
  omega
theorem not_capped_six {A : Finset Point} (h : IsGC 7 A) : ¬ Capped A 6 := fun cap =>
  not_four_collections h cap (node_budget h cap) (six_limit h) (four_collections h cap)
theorem seven_collinear {A : Finset (ℝ × ℝ)} (h : IsGC 7 A) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      7 ≤ (A.filter fun p => a*p.1 + b*p.2 + c = 0).card := by
  by_contra none
  refine not_capped_six h fun u pu => Nat.le_of_not_lt fun big => none ⟨u.1,u.2.1,u.2.2,pu,?_⟩
  convert Nat.succ_le_of_lt big
  rfl
end OMA.S_g_gasca_maeztu_7
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1.H2 := by
  intro X h _
  exact OMA.S_g_gasca_maeztu_7.seven_collinear h
