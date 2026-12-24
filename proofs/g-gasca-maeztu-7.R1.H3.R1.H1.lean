import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H1 of R1.H3.R1

Let X be a GC_7 set with at most seven nodes on a line. Some five lines contain 30 of its 36 nodes,
the most that five lines can contain.

Outline. Call W a maximal union if its lines contain as many nodes as that many lines can.
* A maximal union of three or four lines extends to one of five lines.
* Suppose there is no maximal union of three, four or five lines. This limits how many nodes can
  use a line, by the number of nodes on it.
* Weights on the lines and the inequality for arrangements of real projective lines then give a
  contradiction.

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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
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
theorem exists_nonuser {Y : Finset Point} {d : ℕ}
    (hcard : (d+2)*(d+1)/2 < Y.card) : ∃ x ∈ Y, ¬ CanSep d Y x := by
  by_contra! hh
  have hs : Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have : Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide : 0 < 2)
    nlinarith)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
  exact hcard.not_ge le
theorem second_nonuser {Y : Finset Point} {d : ℕ} {x : Point}
    (hx : x ∈ Y) (hn : ¬ CanSep d Y x) {G : Curve} (hd : G.totalDegree ≤ d)
    (hxG : valAt x G ≠ 0) :
    ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
  by_contra! hc
  let g : ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y : ↥Y) (hy : g y ≠ 0) : CanSep d Y y.val := by
    by_cases he : y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩ := interpolate_users g hc'
  have e (y : Point) (hy : y ∈ Y) : valAt y F.val = if y = x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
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
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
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
end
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
end OMA.S_g_gasca_maeztu_7
end
section
namespace GascaFaces
open Finset
def indicator (i r : ℕ) : ℕ := if r = i then 1 else 0
def penalty (r : ℕ) : ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
variable {β : Type*} (X : Finset β) (r : β → ℕ)
def number (i : ℕ) := (X.filter (fun x => r x = i)).card
lemma sum_indicator (i : ℕ) :
    (∑ x ∈ X, indicator i (r x)) = number X r i := by
  simp [indicator,number]
lemma sum_penalty :
    (∑ x ∈ X, penalty (r x)) = 4*number X r 3 + 14*number X r 4 + 26*number X r 5 +
       40*number X r 6 + 56*number X r 7 := by
  simp only [penalty,sum_add_distrib,← mul_sum,sum_indicator]
end GascaFaces
end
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem node_budget_seven {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card + 28*(linesOf A 7).card ≤ 623 :=
  incidence_budget_seven GascaArr.faceInequality h cap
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
variable (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u)
include h c cov
omit h c cov in
theorem Quartic.off {F : Curve} (q : Quartic A S L F) (hu : Eqs A u) (hl : IsLine A L) :
    ∀ p ∈ A, p ∉ users A S L → valAt p (form (u L) * F) = 0 := by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a => q.zero p hp a no
include hu
omit h c in
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Aligned (x y z : Point) : Prop :=
  (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1)
theorem Aligned.symm {x y z : Point} (h : Aligned x y z) : Aligned x z y := by
  unfold Aligned at *; linarith
theorem Aligned.trans {x y z w : Point} (ne : y ≠ x) (h : Aligned x y z) (g : Aligned x y w) :
    Aligned x z w := by
  unfold Aligned at *
  by_cases a : y.1 - x.1 = 0
  · have b : y.2 - x.2 ≠ 0 := fun b => ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z : Point) : Equation := (y.2-z.2, z.1-y.1, y.1*z.2-z.1*y.2)
theorem join_proper {y z : Point} (ne : y ≠ z) : proper (join y z) := by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
theorem join_left (y z : Point) : through (join y z) y := by unfold through join; ring
theorem join_right (y z : Point) : through (join y z) z := by unfold through join; ring
theorem join_through {x y z : Point} : through (join y z) x ↔ Aligned x y z := by
  unfold through join Aligned
  constructor <;> intro h <;> linarith
theorem pairing_separator (x : Point) : ∀ (d : ℕ) (E : Finset Point), x ∉ E → E.card ≤ 2*d →
    (∀ y ∈ E, (E.filter (Aligned x y)).card ≤ d) →
    ∃ G : Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
  intro d
  induction d with
  | zero =>
    intro E _ c _
    have : E = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih =>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y : Point) : Aligned x y y := by unfold Aligned; ring
    have ext (P : Curve) (E' : Finset Point) (dp : P.totalDegree ≤ 1) (xp : valAt x P ≠ 0)
        (sub : E' ⊆ E) (rest : ∀ y ∈ E, y ∉ E' → valAt y P = 0) (c' : E'.card ≤ 2*d)
        (g' : ∀ y ∈ E', (E'.filter (Aligned x y)).card ≤ d) :
        ∃ G : Curve, G.totalDegree ≤ d+1 ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
      obtain ⟨G,dg,xg,zg⟩ := ih E' (fun h => xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m : y ∈ E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩ := exists_max_image E (fun y => (E.filter (Aligned x y)).card) non
    have yx : y ≠ x := fun e => xE (e ▸ hy)
    by_cases all : ∀ z ∈ E, Aligned x y z
    · have eq : E.filter (Aligned x y) = E := filter_true_of_mem all
      have b := g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩ := line_separates_two yx
      have k : (E.erase y).card ≤ d := by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _ => (card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have : w = y := by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩ := all
    obtain ⟨z,hz,mz⟩ := exists_max_image (E.filter fun z => ¬ Aligned x y z)
      (fun y => (E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩ := mem_filter.mp hz
    have yz : y ≠ z := fun e => nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e => nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q : w = y
      · exact q ▸ join_left y z
      · have : w = z := by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE : w ∈ E := mem_of_mem_erase (mem_of_mem_erase hw)
    have mono : ((E.erase y).erase z).filter (Aligned x w) ⊆ E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v : Point) (hv : v ∈ E) (a : Aligned x w v)
        (out : v ∉ (E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card ≤ d := by
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e => by
        have m : v ∈ E.filter (Aligned x w) := mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have := g w wE
      omega
    by_cases a : Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b : Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q : Point} (n : ¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)) := by
      refine disjoint_left.mpr fun v hv hv' => n ?_
      have a1 := (mem_filter.mp hv).2
      have a2 := (mem_filter.mp hv').2
      exact Aligned.trans (fun e => xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three := card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1 := my w wE
    have h2 := mz w (mem_filter.mpr ⟨wE,fun e => a e.symm⟩)
    have h3 := my z zE
    have h4 := card_le_card mono
    have h5 : 0 < (E.filter (Aligned x w)).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega
theorem small_separator {x : Point} {d : ℕ} {E : Finset Point} (xE : x ∉ E) (c : E.card ≤ d) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 :=
  pairing_separator x d E xE (by omega) (fun _ _ => (card_le_card (filter_subset ..)).trans c)
theorem collinear_of_dependent {D : Finset Point} {d : ℕ} (non : D.Nonempty)
    (dep : ∀ y ∈ D, ¬ CanSep d D y)
    (few : ∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card ≤ 2*d) :
    ∃ u : Equation, proper u ∧ (∀ y ∈ D, through u y) ∧ d+2 ≤ D.card := by
  have bad : (D.powerset.filter fun E => ∃ y ∈ E, ¬ CanSep d E y).Nonempty := by
    obtain ⟨y,hy⟩ := non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩ := exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩ := mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep : ∀ y ∈ E.erase x, CanSep d (E.erase x) y := by
    by_contra! h
    have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have c := few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩ : ∃ y ∈ E.erase x, d+1 ≤ ((E.erase x).filter (Aligned x y)).card := by
    by_contra! h
    obtain ⟨G,a,b,z⟩ := pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy => by have := h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne => z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy : x ≠ y := (ne_of_mem_erase hy).symm
  let u := join x y
  have pu : proper u := join_proper xy
  let P := D.filter (through u)
  have xP : x ∈ P := mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v : Point} (a : Aligned x y v) : through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP : d+1 ≤ (P.erase x).card := big.trans (card_le_card fun v hv => by
    obtain ⟨m,a⟩ := mem_filter.mp hv
    obtain ⟨n,e⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2 ≤ P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩ := h
  let Q := D.filter fun v => ¬ through u v
  have mQ {v : Point} : v ∈ Q ↔ v ∈ D ∧ ¬ through u v := mem_filter
  have off (B : Finset Point) (w : Point) (nw : ¬ through u w) (wB : w ∉ B) (c : B.card+1 ≤ d) :
      ∃ G : Curve, G.totalDegree ≤ d ∧ valAt w G ≠ 0 ∧
        (∀ y ∈ B, valAt y G = 0) ∧ ∀ y, through u y → valAt y G = 0 := by
    obtain ⟨G,dg,wg,zg⟩ := small_separator wB (le_refl B.card)
    refine ⟨form u * G,(totalDegree_mul ..).trans (by have := form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many : d ≤ Q.card
  · obtain ⟨T,TQ,Tc⟩ := exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩ := exists_subset_card_eq (show d+1 ≤ P.card by omega)
    have dis : Disjoint T R := disjoint_left.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have := few (T ∪ R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩ := off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have := card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne => ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu : through u v := (mem_filter.mp (RP vR)).2
        have vT : v ∉ T := fun a => disjoint_left.mp dis a vR
        have dis' : Disjoint T (R.erase v) := dis.mono_right (erase_subset ..)
        have rc : (R.erase v).card = d := by rw [card_erase_of_mem vR]; omega
        have col {p q : Point} (pv : p ≠ v) (hp : through u p) (hq : Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩ := pairing_separator v d (T ∪ R.erase v)
          (fun e => (mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq => ?_)).trans Tc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq => ?_)).trans rc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne => z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ : w ∈ Q := mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩ := off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have := card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne => ?_⟩
    by_cases t : through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d : ℕ) : ℕ := (d+2)*(d+1)/2
def MaxUnion (A : Finset Point) (W : Finset (Finset Point)) : Prop :=
  (∀ t ∈ W, IsLine A t) ∧ (W.biUnion id).card + tri (7-W.card) = 36
theorem rest_separates {A : Finset Point} {x : Point} (hx : x ∈ A) {F W : Finset (Finset Point)}
    (cov : IsCover A x F) (sub : W ⊆ F) {u : Finset Point → Equation}
    (line : ∀ t, IsLine A t → t = lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t ∈ F \ W, form (u t)) := by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := F \ W) (fun t _ => form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e => ?_
    have k := (mem_sdiff.mp ht).1
    have b : x ∈ F.biUnion id := mem_biUnion.mpr ⟨t,k,by
      change x ∈ t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩ := mem_sdiff.mp hy
    have a : y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
    change y ∈ t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w => out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2
theorem uses_of_separator {A : Finset Point} (h : IsGC 7 A) {x : Point}
    {F W : Finset (Finset Point)} (cov : IsCover A x F) (size : W.card ≤ 7)
    (lines : ∀ t ∈ W, IsLine A t ∧ t.Nonempty) (hx : x ∈ A \ W.biUnion id)
    (sep : CanSep (7-W.card) (A \ W.biUnion id) x) : W ⊆ F := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ W) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq cov.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) := (hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ W) : ¬ through (u t) x := fun m =>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have bad : x ∈ F.biUnion id := mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩ := sep
  let B := ∏ t ∈ W, form (u t)
  have bn : valAt x B ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he => av t ht ((form_through _ _).mp he)
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ W.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := W) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ W.biUnion id
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (fun e => mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
theorem union_lines_capacity {A : Finset Point} (h : IsGC 7 A) {W : Finset (Finset Point)}
    (size : W.card ≤ 7) (lines : ∀ t ∈ W, IsLine A t) :
    (W.biUnion id).card + tri (7-W.card) ≤ 36 := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e : W.biUnion id = W.biUnion (fun t => lineSet A (u t)) :=
    biUnion_congr rfl fun t ht => (hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht => (hu t (lines t ht)).1) size
theorem canSep_of_rest {Y Z : Finset Point} {d : ℕ} {y : Point} (hy : y ∈ Z)
    (rest : ∀ z ∈ Z, z ∉ Y → CanSep d Z z) (sep : CanSep d Y y) : CanSep d Z y := by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩ := sep
  obtain ⟨z,hz,ne,nz,gn⟩ := second_nonuser hy no dg gy
  by_cases m : z ∈ Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)
theorem fixed_dichotomy {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ} (pos : 1 ≤ d)
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : tri d < (A.filter fun x => W ⊆ S x).card + 2*d + 1) :
    (MaxUnion A W ∧ (A.filter fun x => W ⊆ S x).card = tri d) ∨
    ∃ N, N ∉ W ∧ MaxUnion A (insert N W) ∧ (A.filter fun x => W ⊆ S x).card + (d+1) = tri d := by
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx : x ∈ U) : x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx : x ∈ U) : W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht : t ∈ W) : IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht : t ∈ W) : IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA : Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx : x ∈ U) : x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed : 7 - W.card = d := by omega
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx : x ∈ U) : CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY : D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY : U ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep : ∀ y ∈ D, ¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz : z ∈ A \ Z) (nd : z ∉ D) : CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED : E ⊆ D) (sep : ∀ y ∈ E, CanSep d E y) : E.card + U.card ≤ tri d := by
    have dis : Disjoint E U := disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩ := exists_nonuser c
    have mono {z} (s : CanSep d (A \ Z) z) : CanSep d (E ∪ U) z := by
      obtain ⟨G,a,b,c⟩ := s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count : Z.card + U.card + D.card = 36 := by
    have dis : Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  have up : U.card ≤ tri d := by simpa using indep ∅ (empty_subset _) (by simp)
  have capW := union_lines_capacity h (by omega : W.card ≤ 7) lines
  rw [ed] at capW
  change Z.card + tri d ≤ 36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card + _ = 36; omega⟩,by change U.card = _; omega⟩
  right
  obtain ⟨v,pv,on,long⟩ := collinear_of_dependent nonD dep (fun E ED sep => by
    have := indep E ED sep
    change tri d < U.card + 2*d+1 at big
    omega)
  let N := lineSet A v
  have DN : D ⊆ N := fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW : N ∉ W := by
    intro m
    obtain ⟨y,hy⟩ := nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN : ∀ t ∈ insert N W, IsLine A t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN : (insert N W).card = W.card + 1 := card_insert_of_notMem nW
  have capN := union_lines_capacity h (by omega : (insert N W).card ≤ 7) linesN
  have cover : Z.card + D.card ≤ ((insert N W).biUnion id).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b => (mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩ := exists_subset_card_eq (show d+1 ≤ D.card by omega)
  have ind := indep E ED (fun y hy => by
    obtain ⟨G,a,b,c⟩ := small_separator (d := d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne => c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e : tri (7-(insert N W).card) + (d+1) = tri d := by
    rw [szN,show 7-(W.card+1) = d-1 by omega]
    obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
    have a : (k+1+2)*(k+1+1) = (k+2)*(k+1) + 2*(k+2) := by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card + U.card + D.card = 36 at count
    omega
  · change U.card + (d+1) = tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K : Type*} [Field K]
theorem seven_profile (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i) (up : ∀ i, Up (V i) ≤ V (i+1))
    (top : finrank K (V 7) = 7) (many : 10 ≤ ∑ i ∈ Finset.range 7, finrank K (V i))
    (six : ∃ p ∈ V 6, p.natDegree = 6) :
    (∃ g : K[X], 1 ≤ g.natDegree ∧ ∀ p ∈ V 6, g ∣ p) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 11 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 3 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 6) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 10 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 2 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 5) := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩ := six
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  have h5 := step 5
  have h6 := step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos : 0 < finrank K (V 6) := by by_contra! hn; omega
  have last := h6 pos
  by_cases hi : finrank K (V 6) = 6
  · have small : finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  by_cases five : 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
    have eq : Up (V 5) = V 6 := Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩ := equality (V 5) five.1 (bd 5) (by omega)
    have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧ q.natDegree ≤ g.natDegree + finrank K (V 5) := by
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
    exact Or.inl ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem users_growth {A : Finset Point} (h : IsGC 7 A)
    (S : Point → Finset (Finset Point)) (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (non : (users A S l).Nonempty) :
    let R := A \ (l ∪ users A S l)
    ∃ m b : ℝ, (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
      (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧ finrank ℝ (V m b R 7) = l.card ∧
      (∀ d, ∑ i ∈ range (d+1), finrank ℝ (V m b R i) = finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6) = (users A S l).card ∧ (∃ p ∈ V m b R 6, p.natDegree = 6) ∧
      ∀ g : ℝ[X], (∀ p ∈ V m b R 6, g ∣ p) → ∃ W : Finset (Finset Point),
        g.natDegree + 1 ≤ W.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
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
  have px (y) (hy : y ∈ U) : (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 := user_product cov m b line hy
  have av : ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks : finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top : finrank ℝ (V m b R 7) = l.card := by
    have s : finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht : t ∈ (S x).erase l) : (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six : (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht : t ∈ (S x).erase l) : f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d => slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd => ?_⟩
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g)
    (fun y hy => dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩
theorem MaxUnion.off_users {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} (m : MaxUnion A W)
    (size : W.card ≤ 7) : (A \ W.biUnion id).card = tri (7-W.card) ∧
      ∀ x ∈ A \ W.biUnion id, W ⊆ S x := by
  have sub : W.biUnion id ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c : (A \ W.biUnion id).card = tri (7-W.card) := by
    have := m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht => ⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e : W.biUnion id = (W.erase ∅).biUnion id := by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩ => ⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩ => ⟨t,a.2,b⟩⟩
  have cap := union_lines_capacity h (W := W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht => m.1 t (mem_of_mem_erase ht))
  have p := card_pos.mpr ⟨_,ht⟩
  have q := m.2
  rw [← e,card_erase_of_mem ht] at cap
  have : tri (7-W.card) < tri (7-(W.card-1)) := by
    generalize W.card = k at *
    interval_cases k <;> decide
  omega
theorem fixed_union {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} (size : W.card ≤ 6)
    (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : tri (7-W.card) < (A.filter fun x => W ⊆ S x).card + 2*(7-W.card) + 1) :
    ∃ E, W ⊆ E ∧ E.card ≤ W.card + 1 ∧ MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id ∧
      (A.filter fun x => W ⊆ S x).card = tri (7-E.card) := by
  have finish {E : Finset (Finset Point)} (WE : W ⊆ E) (m : MaxUnion A E) (k : E.card ≤ 7)
      (u : (A.filter fun x => W ⊆ S x).card = tri (7-E.card)) :
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id := by
    obtain ⟨c,use⟩ := m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d := 7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN := card_insert_of_notMem nW
    have e : (A.filter fun x => W ⊆ S x).card = tri (7-(insert N W).card) := by
      rw [cN]
      generalize W.card = k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩
theorem excess_union {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (low : 3 ≤ l.card) (high : l.card ≤ 7)
    {W : Finset (Finset Point)} (lW : l ∈ W) (size : 9 ≤ W.card + l.card)
    (common : ∀ x ∈ users A S l, W ⊆ S x) (two : 2 ≤ (users A S l).card)
    (big : tri (l.card-2) < (users A S l).card + 2*(l.card-2) + 1) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W',lW',W'W,sz⟩ := exists_subsuperset_card_eq (s := {l}) (t := W) (n := 9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm : l ∈ W' := singleton_subset_iff.mp lW'
  have eq : users A S l = A.filter fun x => W' ⊆ S x := by
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩ := fixed_union h cov (W := W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card) = l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have := card_le_card WE
  by_cases s : E.card + l.card = 9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have : 7-E.card = 0 := by omega
  rw [u,this] at two
  exact absurd two (by decide)
theorem short_caps {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (hl : IsLine A l)
    (low : 3 ≤ l.card) (ex : BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W,sz,lW,co⟩ := strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card = k at *
  have : k ≤ 6 := by omega
  interval_cases k <;> simp only [tri] <;> omega
theorem two_cap {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (hl : IsLine A l)
    (small : l.card ≤ 2) : (users A S l).card ≤ 1 := by
  by_contra! two
  obtain ⟨W,sz,_,co⟩ := strong_users h S cov hl (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  have xa := (mem_filter.mp hx).1
  have ya := (mem_filter.mp hy).1
  have := common_factor_count xa ne (cov x xa) (cov y ya)
  have := card_le_card (subset_inter (co x hx) (co y hy))
  omega
theorem seven_caps {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (many : 10 ≤ (users A S l).card) :
    let R := A \ (l ∪ users A S l)
    (∃ W, l ∈ W ∧ W.card = 3 ∧ MaxUnion A W ∧ users A S l = A \ W.biUnion id ∧
      (users A S l).card = 15) ∨
    ((users A S l).card = 11 ∧ finrank ℝ (I R 3) = 1 ∧ finrank ℝ (I R 4) = 3 ∧
      finrank ℝ (I R 5) = 6) ∨
    ((users A S l).card = 10 ∧ (finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 2 ∧
      finrank ℝ (I R 5) = 5 ∨ ∃ N ≠ l, ∀ x ∈ users A S l, N ∈ S x)) := by
  intro R
  have non : (users A S l).Nonempty := card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl non
  have s6 := sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩ := fac g dv
    by_cases ten : (users A S l).card = 10
    · right; right
      obtain ⟨N,hN,ne⟩ := exists_mem_ne (show 1 < W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx => co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩ := excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3 : E.card = 3 := by
      rcases cE with e | e
      · exfalso
        have k : E.card = 2 := by omega
        have a := mE.2
        have b := (card_biUnion_le (s := E) (t := id)).trans
          (sum_le_sum fun t ht => (mE.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,k] at b
        rw [k] at a
        simp [tri] at a
        omega
      · omega
    exact ⟨E,lE,c3,mE,eq,by rw [u,c3]⟩
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inl p)
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inr ⟨p.1,Or.inl p.2⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def NoUnion (A : Finset Point) : Prop :=
  ∀ W : Finset (Finset Point), 3 ≤ W.card → W.card ≤ 5 → ¬ MaxUnion A W
theorem NoUnion.caps {A : Finset Point} (none : NoUnion A) (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) :
    (users A S l).card ≤ 11 ∧ (l.card ≤ 6 → (users A S l).card ≤ 7) ∧
      (l.card ≤ 5 → (users A S l).card ≤ 4) ∧ (l.card ≤ 4 → (users A S l).card ≤ 3) ∧
      (l.card ≤ 3 → (users A S l).card ≤ 1) := by
  have lim := hl.le cap
  by_cases two : l.card ≤ 2
  · have := two_cap h cov hl two; omega
  have short : BinaryGrowth.Excess l.card (users A S l).card → l.card = 4 ∧ (users A S l).card = 3 := by
    intro ex
    obtain ⟨W,lW,m,sz,_,u3⟩ := short_caps h cov hl (by omega) ex
    unfold BinaryGrowth.Excess at ex
    by_cases five : W.card ≤ 5
    · exact (none W (by omega) five m).elim
    have six : W.card = 6 := by omega
    by_cases l4 : l.card = 4
    · exact ⟨l4,by rw [u3,six]⟩
    exfalso
    have c : (W.erase l).card = 5 := by rw [card_erase_of_mem lW,six]
    have lines : ∀ t ∈ W.erase l, IsLine A t := fun t ht => m.1 t (mem_of_mem_erase ht)
    refine none (W.erase l) (by omega) (by omega) ⟨lines,?_⟩
    have a := union_lines_capacity h (by omega) lines
    have b := m.2
    have e : W.biUnion id = l ∪ (W.erase l).biUnion id := by
      conv_lhs => rw [← insert_erase lW]
      rw [biUnion_insert]
      rfl
    rw [e,six] at b
    have u := card_union_le l ((W.erase l).biUnion id)
    rw [c] at a ⊢
    simp only [tri] at a b ⊢
    omega
  unfold BinaryGrowth.Excess at short
  have seven : (users A S l).card ≤ 11 := by
    by_cases sz : l.card = 7
    · by_contra! c
      rcases seven_caps h cap cov hl sz (by omega) with ⟨W,_,c3,m,_⟩ | p | p
      · exact none W (by omega) (by omega) m
      · omega
      · omega
    · omega
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
class Lin (α Λ : Type) [Membership α Λ] : Prop where
  eq : ∀ {p q : α} {l m : Λ}, p ≠ q → p ∈ l → q ∈ l → p ∈ m → q ∈ m → l = m
variable {α Λ : Type} [Membership α Λ]
noncomputable def tr (A : Finset α) (l : Λ) := A.filter (· ∈ l)
noncomputable def off (A : Finset α) (l : Λ) := A.filter (· ∉ l)
theorem mem_tr {A : Finset α} {l : Λ} {p : α} : p ∈ tr A l ↔ p ∈ A ∧ p ∈ l := mem_filter
theorem mem_off {A : Finset α} {l : Λ} {p : α} : p ∈ off A l ↔ p ∈ A ∧ p ∉ l := mem_filter
theorem tr_off (A : Finset α) (l : Λ) : (tr A l).card + (off A l).card = A.card :=
  card_filter_add_card_filter_not _
structure Cov (n : ℕ) (A : Finset α) (x : α) (S : Finset Λ) : Prop where
  size : S.card ≤ n
  away : ∀ l ∈ S, x ∉ l
  hit : ∀ y ∈ A, y ≠ x → ∃ l ∈ S, y ∈ l
variable (Λ) in
def GN (n : ℕ) (A : Finset α) : Prop :=
  A.card = (n+2)*(n+1)/2 ∧ ∀ x ∈ A, ∃ S : Finset Λ, Cov n A x S
def Big (n : ℕ) (A : Finset α) (l : Λ) : Prop := (tr A l).card = n+1
variable (Λ) in
def Three (n : ℕ) (A : Finset α) : Prop :=
  ∃ a b c : Λ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Big n A a ∧ Big n A b ∧ Big n A c
theorem cover_big {T : Finset α} {S : Finset Λ} {k : ℕ} (hit : ∀ y ∈ T, ∃ l ∈ S, y ∈ l)
    (big : S.card * k < T.card) : ∃ l ∈ S, k < (tr T l).card := by
  by_contra! hh
  have sub : T ⊆ S.biUnion (tr T) := fun y hy => by
    obtain ⟨l,hl,yl⟩ := hit y hy
    exact mem_biUnion.mpr ⟨l,hl,mem_tr.mpr ⟨hy,yl⟩⟩
  exact absurd ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hh)) (by omega)
theorem Cov.ne_cov {n : ℕ} {A : Finset α} {x y : α} {S T : Finset Λ} (c : Cov n A x S)
    (d : Cov n A y T) (hy : y ∈ A) (ne : y ≠ x) : ¬ S ⊆ T := fun s => by
  obtain ⟨l,hl,yl⟩ := c.hit y hy ne
  exact d.away l (s hl) yl
variable [Lin α Λ] [Nonempty α]
theorem pack {m : Λ} {T : Finset α} {S : Finset Λ} (hm : ∀ y ∈ T, y ∈ m)
    (hit : ∀ y ∈ T, ∃ l ∈ S, y ∈ l) (no : m ∉ S) : T.card ≤ S.card ∧
    (S.card ≤ T.card → ∃ g : Λ → α, Set.InjOn g ↑S ∧ ∀ l ∈ S, g l ∈ T ∧ g l ∈ l) := by
  have : Nonempty Λ := ⟨m⟩
  choose! f hf using hit
  have inj : Set.InjOn f ↑T := fun x hx y hy e => by_contra fun ne =>
    no (Lin.eq ne (hm x hx) (hm y hy) (hf x hx).2 (e ▸ (hf y hy).2) ▸ (hf x hx).1)
  have maps : Set.MapsTo f ↑T ↑S := fun y hy => (hf y hy).1
  refine ⟨card_le_card_of_injOn f maps inj,fun le => ?_⟩
  have sur : ∀ l ∈ S, ∃ y ∈ T, f y = l := surjOn_of_injOn_of_card_le f maps inj le
  choose! g hg using sur
  refine ⟨g,fun a ha b hb e => by rw [← (hg a ha).2,← (hg b hb).2,e],fun l hl => ⟨(hg l hl).1,?_⟩⟩
  have := (hf (g l) (hg l hl).1).2
  rwa [(hg l hl).2] at this
theorem Cov.max {n : ℕ} {A T : Finset α} {x : α} {S : Finset Λ} {m : Λ} (c : Cov n A x S)
    (sub : T ⊆ A) (hm : ∀ y ∈ T, y ∈ m) (hx : x ∉ T) (big : n < T.card) : m ∈ S := by
  by_contra no
  have := (pack hm (fun y hy => c.hit y (sub hy) (fun e => hx (e ▸ hy))) no).1
  have := c.size
  omega
theorem Cov.big {n : ℕ} {A : Finset α} {x : α} {S : Finset Λ} {m : Λ} (c : Cov n A x S)
    (b : Big n A m) (hx : x ∉ m) : m ∈ S :=
  c.max (T := tr A m) (filter_subset _ _) (fun _ h => (mem_tr.mp h).2)
    (fun h => hx (mem_tr.mp h).2) (by rw [b]; omega)
theorem GN.le {n : ℕ} {A : Finset α} (h : GN Λ n A) (m : Λ) : (tr A m).card ≤ n+1 := by
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tr A m).card by omega)
  obtain ⟨S,c⟩ := h.2 x (mem_tr.mp hx).1
  exact c.away m (c.max (T := (tr A m).erase x) ((erase_subset _ _).trans (filter_subset _ _))
    (fun _ h => (mem_tr.mp (mem_of_mem_erase h)).2) (notMem_erase _ _)
    (by rw [card_erase_of_mem hx]; omega)) (mem_tr.mp hx).2
theorem GN.remove {n : ℕ} {A : Finset α} {m : Λ} (h : GN Λ (n+1) A) (b : Big (n+1) A m) :
    GN Λ n (off A m) := by
  constructor
  · have t := tr_off A m
    rw [b,h.1,show (n+1+2)*(n+1+1) = (n+2)*(n+1)+2*(n+2) by ring] at t
    omega
  · intro x hx
    obtain ⟨xa,xm⟩ := mem_off.mp hx
    obtain ⟨S,c⟩ := h.2 x xa
    refine ⟨S.erase m,?_,fun l hl => c.away l (mem_of_mem_erase hl),fun y hy ne => ?_⟩
    · have := c.size
      rw [card_erase_of_mem (c.big b xm)]
      omega
    · obtain ⟨ya,ym⟩ := mem_off.mp hy
      obtain ⟨l,hl,yl⟩ := c.hit y ya ne
      exact ⟨l,mem_erase.mpr ⟨fun e => ym (e ▸ yl),hl⟩,yl⟩
theorem GN.conc {n : ℕ} {A : Finset α} (h : GN Λ n A) {k l m : Λ} (kl : k ≠ l) (mk : m ≠ k)
    (ml : m ≠ l) (bk : Big n A k) (bl : Big n A l) (bm : Big n A m) {v : α} (hv : v ∈ A)
    (vm : v ∈ m) (vk : v ∈ k) (vl : v ∈ l) (hn : 0 < n) : False := by
  have v' : v ∈ tr A m := mem_tr.mpr ⟨hv,vm⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((tr A m).erase v).card by
    rw [card_erase_of_mem v',bm]; omega)
  obtain ⟨xv,hx'⟩ := mem_erase.mp hx
  obtain ⟨xa,xm⟩ := mem_tr.mp hx'
  obtain ⟨S,c⟩ := h.2 x xa
  have ks := c.big bk (fun e => mk (Lin.eq xv xm vm e vk))
  have ls := c.big bl (fun e => ml (Lin.eq xv xm vm e vl))
  have p := (pack (m := m) (T := ((tr A m).erase v).erase x) (S := (S.erase k).erase l)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase (mem_of_mem_erase hy))).2) (fun y hy => by
      obtain ⟨yx,hy⟩ := mem_erase.mp hy
      obtain ⟨yv,hy⟩ := mem_erase.mp hy
      obtain ⟨ya,ym⟩ := mem_tr.mp hy
      obtain ⟨j,hj,yj⟩ := c.hit y ya yx
      exact ⟨j,mem_erase.mpr ⟨fun e => ml (Lin.eq yv ym vm (e ▸ yj) vl),
        mem_erase.mpr ⟨fun e => mk (Lin.eq yv ym vm (e ▸ yj) vk),hj⟩⟩,yj⟩)
    (fun hm => c.away m (mem_of_mem_erase (mem_of_mem_erase hm)) xm)).1
  have ls' : l ∈ S.erase k := mem_erase.mpr ⟨kl.symm,ls⟩
  have two := card_pos.mpr ⟨l,ls'⟩
  rw [card_erase_of_mem hx,card_erase_of_mem v',bm,card_erase_of_mem ls'] at p
  rw [card_erase_of_mem ks] at p two
  have := c.size
  omega
theorem GN.meet {n : ℕ} {A : Finset α} (h : GN Λ n A) {l m : Λ} (_ne : m ≠ l)
    (bl : Big n A l) (bm : Big n A m) : ∃ p ∈ A, p ∈ l ∧ p ∈ m := by
  by_contra! no
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tr A m).card by rw [bm]; omega)
  obtain ⟨xa,xm⟩ := mem_tr.mp hx
  obtain ⟨S,c⟩ := h.2 x xa
  have ls := c.big bl (fun e => no x xa e xm)
  have p := (pack (m := m) (T := (tr A m).erase x) (S := S.erase l)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase hy)).2) (fun y hy => by
      obtain ⟨yx,hy⟩ := mem_erase.mp hy
      obtain ⟨ya,ym⟩ := mem_tr.mp hy
      obtain ⟨j,hj,yj⟩ := c.hit y ya yx
      exact ⟨j,mem_erase.mpr ⟨fun e => no y ya (e ▸ yj) ym,hj⟩,yj⟩)
    (fun hm => c.away m (mem_of_mem_erase hm) xm)).1
  rw [card_erase_of_mem hx,bm,card_erase_of_mem ls] at p
  have := c.size
  have := card_pos.mpr ⟨l,ls⟩
  omega
theorem two_next {A : Finset α} {m : Λ} (h : GN Λ 2 A) (b : Big 2 A m) {x : α} (xa : x ∈ A)
    (xm : x ∈ m) : ∃ l : Λ, x ∉ l ∧ Big 2 A l := by
  obtain ⟨S,c⟩ := h.2 x xa
  have ms : m ∉ S := fun e => c.away m e xm
  have t := tr_off A m
  have b' := b
  rw [Big] at b'
  rw [b,h.1] at t
  have x' : x ∈ tr A m := mem_tr.mpr ⟨xa,xm⟩
  obtain ⟨-,g⟩ := pack (m := m) (T := (tr A m).erase x) (S := S)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase hy)).2) (fun y hy =>
      c.hit y (mem_tr.mp (mem_of_mem_erase hy)).1 (ne_of_mem_erase hy)) ms
  have cs := c.size
  obtain ⟨g,-,hg⟩ := g (by rw [card_erase_of_mem x',b]; omega)
  obtain ⟨l,ls,big⟩ := cover_big (T := off A m) (S := S) (k := 1)
    (fun y hy => c.hit y (mem_off.mp hy).1 (fun e => (mem_off.mp hy).2 (e ▸ xm))) (by omega)
  obtain ⟨gm,gl⟩ := hg l ls
  have gm := mem_tr.mp (mem_of_mem_erase gm)
  refine ⟨l,c.away l ls,le_antisymm (h.le l) ?_⟩
  have := card_le_card (show insert (g l) (tr (off A m) l) ⊆ tr A l from
    insert_subset (mem_tr.mpr ⟨gm.1,gl⟩) (filter_subset_filter _ (filter_subset _ _)))
  rw [card_insert_of_notMem (fun e => (mem_off.mp (mem_tr.mp e).1).2 gm.2)] at this
  omega
theorem two_three {A : Finset α} (h : GN Λ 2 A) : Three Λ 2 A := by
  obtain ⟨x,xa⟩ := card_pos.mp (show 0 < A.card by rw [h.1]; decide)
  obtain ⟨S,c⟩ := h.2 x xa
  have cs := c.size
  obtain ⟨m,ms,big⟩ := cover_big (T := A.erase x) (S := S) (k := 2)
    (fun y hy => c.hit y (mem_of_mem_erase hy) (ne_of_mem_erase hy))
    (by rw [card_erase_of_mem xa,h.1]; omega)
  have b : Big 2 A m := le_antisymm (h.le m)
    (big.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _))))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (tr A m).card by rw [b]; decide)
  obtain ⟨ya,ym⟩ := mem_tr.mp hy
  obtain ⟨l,yl,bl⟩ := two_next h b ya ym
  obtain ⟨p,pa,pl,pm⟩ := h.meet (show m ≠ l from fun e => yl (e ▸ ym)) bl b
  obtain ⟨k,pk,bk⟩ := two_next h b pa pm
  exact ⟨m,l,k,fun e => yl (e ▸ ym),fun e => pk (e ▸ pm),fun e => pk (e ▸ pl),b,bl,bk⟩
theorem three_step {n : ℕ} {A : Finset α} {m : Λ} (h : GN Λ (n+1) A) (b : Big (n+1) A m)
    (t : Three Λ n (off A m)) (claim : ∀ k l j : Λ, k ≠ l → k ≠ j → l ≠ j →
      Big n (off A m) k → Big n (off A m) l → Big n (off A m) j →
      (∀ y ∈ A, y ∈ m → y ∉ k) → (∀ y ∈ A, y ∈ m → y ∉ l) → False) : Three Λ (n+1) A := by
  obtain ⟨k,l,j,kl,kj,lj,bk,bl,bj⟩ := t
  have up (i : Λ) (bi : Big n (off A m) i) (hi : ¬ ∀ y ∈ A, y ∈ m → y ∉ i) :
      m ≠ i ∧ Big (n+1) A i := by
    push Not at hi
    obtain ⟨y,ya,ym,yi⟩ := hi
    refine ⟨fun e => ?_,le_antisymm (h.le i) ?_⟩
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (tr (off A m) i).card by rw [bi]; omega)
      exact (mem_off.mp (mem_tr.mp hz).1).2 (e ▸ (mem_tr.mp hz).2)
    · have := card_le_card (show insert y (tr (off A m) i) ⊆ tr A i from
        insert_subset (mem_tr.mpr ⟨ya,yi⟩) (filter_subset_filter _ (filter_subset _ _)))
      rwa [card_insert_of_notMem (fun e => (mem_off.mp (mem_tr.mp e).1).2 ym),bi] at this
  by_cases hk : ∀ y ∈ A, y ∈ m → y ∉ k
  · have hl := up l bl (claim k l j kl kj lj bk bl bj hk)
    have hj := up j bj (claim k j l kj kl lj.symm bk bj bl hk)
    exact ⟨m,l,j,hl.1,hj.1,lj,b,hl.2,hj.2⟩
  · have hk' := up k bk hk
    by_cases hl : ∀ y ∈ A, y ∈ m → y ∉ l
    · have hj := up j bj (claim l j k lj kl.symm kj.symm bl bj bk hl)
      exact ⟨m,k,j,hk'.1,hj.1,kj,b,hk'.2,hj.2⟩
    · have hl := up l bl hl
      exact ⟨m,k,l,hk'.1,hl.1,kl,b,hk'.2,hl.2⟩
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
variable {α Λ : Type} [Membership α Λ] [Lin α Λ] [Nonempty α]
omit [Nonempty α] in
theorem sep {S : Finset Λ} {k u : Λ} {p q : α} (no : k ∉ S) (hu : u ∈ S) (ne : p ≠ q)
    (pk : p ∈ k) (qk : q ∈ k) (pu : p ∈ u) : q ∉ u := fun qu =>
  no (Lin.eq ne pk qk pu qu ▸ hu)
theorem Cov.reps {n : ℕ} {A : Finset α} {x : α} {S : Finset Λ} {m : Λ} (c : Cov n A x S)
    (b : Big n A m) (hx : x ∈ tr A m) : S.card = n ∧
    ∃ g : Λ → α, Set.InjOn g ↑S ∧ ∀ l ∈ S, g l ∈ (tr A m).erase x ∧ g l ∈ l := by
  obtain ⟨le,g⟩ := pack (m := m) (T := (tr A m).erase x) (S := S)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase hy)).2) (fun y hy =>
      c.hit y (mem_tr.mp (mem_of_mem_erase hy)).1 (ne_of_mem_erase hy))
    (fun e => c.away m e (mem_tr.mp hx).2)
  have cs := c.size
  have e : ((tr A m).erase x).card = n := by rw [card_erase_of_mem hx,b]; rfl
  exact ⟨by omega,g (by omega)⟩
omit [Lin α Λ] [Nonempty α] in
theorem off_comm (A : Finset α) (l m : Λ) : off (off A l) m = off (off A m) l := by
  ext
  simp only [mem_off]
  tauto
omit [Nonempty α] in
theorem share {A : Finset α} {l m : Λ} (ne : l ≠ m) : (tr A l ∩ tr A m).card ≤ 1 :=
  card_le_one.mpr fun p hp q hq => by
    by_contra pq
    simp only [mem_inter,mem_tr] at hp hq
    exact ne (Lin.eq pq hp.1.2 hq.1.2 hp.2.2 hq.2.2)
omit [Nonempty α] in
theorem peel {A : Finset α} {l m : Λ} (ne : l ≠ m) :
    (tr A l).card ≤ (tr (off A m) l).card + 1 ∧
      ((∀ y ∈ A, y ∈ m → y ∉ l) → tr (off A m) l = tr A l) := by
  constructor
  · have sub : tr A l ⊆ tr (off A m) l ∪ (tr A l ∩ tr A m) := fun y hy => by
      simp only [mem_union,mem_inter,mem_tr,mem_off] at hy ⊢
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (share ne) _))
  · intro h
    ext y
    simp only [mem_tr,mem_off]
    have := h y
    tauto
theorem Big.off {n : ℕ} {A : Finset α} {l m : Λ} (h : GN Λ (n+1) A) (bl : Big (n+1) A l)
    (bm : Big (n+1) A m) (ne : l ≠ m) : Big n (off A m) l := by
  have := (h.remove bm).le l
  have := (peel (A := A) ne).1
  rw [Big] at *
  omega
omit [Lin α Λ] [Nonempty α] in
theorem Three.third {n : ℕ} {A : Finset α} (t : Three Λ n A) (l m : Λ) :
    ∃ k : Λ, k ≠ l ∧ k ≠ m ∧ Big n A k := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := t
  by_cases al : a = l <;> by_cases am : a = m <;> by_cases bl : b = l <;> by_cases bm : b = m <;>
    grind
theorem third_side {G : Finset α} (h : GN Λ 2 G) {k l : Λ} (kl : k ≠ l) (bk : Big 2 G k)
    (bl : Big 2 G l) : ∃ o ∈ G, o ∉ k ∧ o ∉ l ∧ (∀ y ∈ G, y ∉ k → y ∉ l → y = o) ∧ ∃ e : Λ, o ∈ e ∧
      e ≠ k ∧ e ≠ l ∧ (∃ y ∈ G, y ∈ k ∧ y ∉ l ∧ y ∈ e) ∧ ∃ z ∈ G, z ∈ l ∧ z ∉ k ∧ z ∈ e := by
  obtain ⟨o,eo⟩ := card_eq_one.mp ((h.remove bk).remove (bl.off h bk kl.symm)).1
  have uniq (y) : y ∈ off (off G k) l ↔ y = o := by rw [eo,mem_singleton]
  simp only [mem_off] at uniq
  obtain ⟨⟨oG,ok⟩,ol⟩ := (uniq o).mpr rfl
  obtain ⟨e,ek,el,be⟩ := (two_three h).third k l
  have side {k l : Λ} (el : e ≠ l) (un : ∀ y ∈ G, y ∉ k → y ∉ l → y = o) :
      ∃ y ∈ G, y ∈ k ∧ y ∉ l ∧ y ∈ e := by
    by_contra! no
    have sub : tr G e ⊆ (tr G e ∩ tr G l) ∪ {o} := fun y hy => by
      obtain ⟨yG,ye⟩ := mem_tr.mp hy
      by_cases yl : y ∈ l
      · simp [mem_tr,yG,ye,yl]
      · simp [un y yG (fun yk => no y yG yk yl ye) yl]
    have := (card_le_card sub).trans (card_union_le _ _)
    have := share (A := G) el
    rw [be,card_singleton] at *
    omega
  have h1 := (peel (A := G) ek).1
  have h2 := (peel (A := off G k) el).1
  rw [be] at h1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (tr (off (off G k) l) e).card by omega)
  rw [eo,mem_tr,mem_singleton] at hy
  exact ⟨o,oG,ok,ol,fun y a b c => (uniq y).mp ⟨⟨a,b⟩,c⟩,e,hy.1 ▸ hy.2,ek,el,
    side el (fun y a b c => (uniq y).mp ⟨⟨a,b⟩,c⟩),side ek (fun y a b c => (uniq y).mp ⟨⟨a,c⟩,b⟩)⟩
omit [Lin α Λ] [Nonempty α] in
theorem last {G : Finset α} {k : Λ} (b : Big 2 G k) {p a : α} (pa : p ≠ a) : ∃ c, (c ∈ G ∧ c ∈ k) ∧ c ≠ p ∧ c ≠ a := by
  obtain ⟨c,hc,h⟩ := exists_mem_notMem_of_card_lt_card (s := {p,a}) (t := tr G k)
    (by rw [b,card_pair pa]; decide)
  simp only [mem_insert,mem_singleton,not_or] at h
  exact ⟨c,mem_tr.mp hc,h⟩
theorem claim3 {A : Finset α} {m k l : Λ} (h : GN Λ 3 A) (b : Big 3 A m) (kl : k ≠ l)
    (bk : Big 2 (off A m) k) (bl : Big 2 (off A m) l) (mk : ∀ y ∈ A, y ∈ m → y ∉ k)
    (ml : ∀ y ∈ A, y ∈ m → y ∉ l) : False := by
  have hG := h.remove b
  obtain ⟨o,oG,ok,ol,-,e,oe,ek,el,⟨a,aG,ak,al,ae⟩,d,dG,dl,dk,de⟩ := third_side hG kl bk bl
  obtain ⟨p,pG,pk,pl⟩ := hG.meet kl.symm bk bl
  have pa : p ≠ a := fun e => al (e ▸ pl)
  have pd : p ≠ d := fun e => dk (e ▸ pk)
  obtain ⟨a',⟨aG',ak'⟩,ap',aa⟩ := last bk pa
  obtain ⟨d',⟨dG',dl'⟩,dp',dd⟩ := last bl pd
  have ad : a ≠ d' := fun e => al (e ▸ dl')
  have da : a' ≠ d := fun e => dk (e ▸ ak')
  have ad' : a' ≠ d' := fun e => kl (Lin.eq ap' ak' pk (e ▸ dl') pl)
  have F (x) (hx : x ∈ tr A m) : ∃ S : Finset Λ, Cov 3 A x S ∧ ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      (∀ s ∈ S, s = u ∨ s = v ∨ s = w) ∧ p ∈ w ∧ a ∈ u ∧ a' ∈ v ∧ u ≠ v ∧
      (d ∈ u ∧ d' ∈ v ∨ d' ∈ u ∧ d ∈ v ∧ o ∈ w) := by
    obtain ⟨xa,xm⟩ := mem_tr.mp hx
    obtain ⟨S,c⟩ := h.2 x xa
    obtain ⟨S3,g,-,hg⟩ := c.reps b hx
    have no (i : Λ) (hi : ∀ y ∈ A, y ∈ m → y ∉ i) : i ∉ S := fun e => by
      obtain ⟨g1,g2⟩ := hg i e
      have := mem_tr.mp (mem_of_mem_erase g1)
      exact hi _ this.1 this.2 g2
    have kS := no k mk
    have lS := no l ml
    have hit (y) (hy : y ∈ off A m) : ∃ s ∈ S, y ∈ s :=
      c.hit y (mem_off.mp hy).1 (fun e => (mem_off.mp hy).2 (e ▸ xm))
    obtain ⟨u,us,au⟩ := hit a aG
    obtain ⟨v,vs,av⟩ := hit a' aG'
    obtain ⟨w,ws,pw⟩ := hit p pG
    have uv : u ≠ v := fun e => sep kS us aa.symm ak ak' au (e ▸ av)
    have uw : u ≠ w := fun e => sep kS us pa.symm ak pk au (e ▸ pw)
    have vw : v ≠ w := fun e => sep kS vs ap' ak' pk av (e ▸ pw)
    have eS := eq_of_subset_of_card_le (show ({u,v,w} : Finset Λ) ⊆ S by
      simp [insert_subset_iff,us,vs,ws])
      (by rw [card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩]; exact c.size)
    have three (s) (hs : s ∈ S) : s = u ∨ s = v ∨ s = w := by simpa [← eS] using hs
    have two (y) (hy : y ∈ off A m) (yl : y ∈ l) (yp : y ≠ p) : y ∈ u ∨ y ∈ v := by
      obtain ⟨s,hs,ys⟩ := hit y hy
      rcases three s hs with rfl | rfl | rfl
      · exact Or.inl ys
      · exact Or.inr ys
      · exact (sep lS ws yp.symm pl yl pw ys).elim
    refine ⟨S,c,u,us,v,vs,w,ws,three,pw,au,av,uv,?_⟩
    rcases two d dG dl pd.symm with h1 | h1 <;> rcases two d' dG' dl' dp' with h2 | h2
    · exact (sep lS us dd.symm dl dl' h1 h2).elim
    · exact Or.inl ⟨h1,h2⟩
    · refine Or.inr ⟨h2,h1,?_⟩
      obtain ⟨s,hs,os⟩ := hit o oG
      rcases three s hs with rfl | rfl | rfl
      · have := Lin.eq (show o ≠ a from fun e => ok (e ▸ ak)) os au oe ae
        exact (sep lS us dd dl' dl h2 (this ▸ de)).elim
      · have := Lin.eq (show o ≠ d from fun e => ol (e ▸ dl)) os h1 oe de
        exact (sep kS vs aa ak' ak av (this ▸ ae)).elim
      · exact os
    · exact (sep lS vs dd.symm dl dl' h1 h2).elim
  have uni {x y : α} (hx : x ∈ tr A m) (hy : y ∈ tr A m) (ne : x ≠ y)
      (nx : ∀ S : Finset Λ, Cov 3 A x S → ∀ u ∈ S, ∀ v ∈ S, a ∈ u → d ∈ u → a' ∈ v → d' ∈ v → False)
      (ny : ∀ S : Finset Λ, Cov 3 A y S → ∀ u ∈ S, ∀ v ∈ S, a ∈ u → d ∈ u → a' ∈ v → d' ∈ v → False) :
      False := by
    obtain ⟨S,c,u,us,v,vs,w,ws,all,pw,au,av,-,h1⟩ := F x hx
    obtain ⟨T,c',u',us',v',vs',w',ws',-,pw',au',av',-,h2⟩ := F y hy
    obtain ⟨d1,d2,ow⟩ := h1.resolve_left fun h => nx S c u us v vs au h.1 av h.2
    obtain ⟨d1',d2',ow'⟩ := h2.resolve_left fun h => ny T c' u' us' v' vs' au' h.1 av' h.2
    obtain rfl := Lin.eq ad au d1 au' d1'
    obtain rfl := Lin.eq da av d2 av' d2'
    obtain rfl := Lin.eq (show p ≠ o from fun e => ok (e ▸ pk)) pw ow pw' ow'
    refine c.ne_cov c' (mem_tr.mp hy).1 ne.symm fun s hs => ?_
    rcases all s hs with rfl | rfl | rfl <;> assumption
  by_cases pl : ∃ x ∈ tr A m, ∃ S : Finset Λ, Cov 3 A x S ∧ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ a ∈ u ∧ d ∈ u ∧
      a' ∈ v ∧ d' ∈ v
  · obtain ⟨x,hx,S,c,u,us,v,vs,uv,au,du,av,dv⟩ := pl
    obtain ⟨-,g,inj,hg⟩ := c.reps b hx
    refine uni (mem_of_mem_erase (hg u us).1) (mem_of_mem_erase (hg v vs).1)
      (fun e => uv (inj us vs e)) (fun T c' s hs t _ as ds _ _ => ?_)
      (fun T c' s _ t ht _ _ at' dt => ?_)
    · exact c'.away s hs (Lin.eq (show a ≠ d from fun e => al (e ▸ dl)) au du as ds ▸ (hg u us).2)
    · exact c'.away t ht (Lin.eq ad' av dv at' dt ▸ (hg v vs).2)
  · push Not at pl
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (tr A m).card by rw [b]; decide)
    have key (x) (hx : x ∈ tr A m) (S : Finset Λ) (c : Cov 3 A x S) (u) (us : u ∈ S) (v) (vs : v ∈ S)
        (h1 : a ∈ u) (h2 : d ∈ u) (h3 : a' ∈ v) (h4 : d' ∈ v) : False :=
      pl x hx S c u us v vs (fun e => (by
        obtain ⟨-,g,-,hg⟩ := c.reps b hx
        have h5 := Lin.eq aa.symm ak ak' h1 (e ▸ h3)
        have := mem_tr.mp (mem_of_mem_erase (hg u us).1)
        exact mk _ this.1 this.2 (h5 ▸ (hg u us).2))) h1 h2 h3 h4
    exact uni hx hy ne (key x hx) (key y hy)
omit [Lin α Λ] [Nonempty α] in
theorem cov_sum {n : ℕ} {A : Finset α} {x : α} {S : Finset Λ} (c : Cov n A x S) :
    A.card ≤ 1 + ∑ l ∈ S, (tr A l).card := by
  have sub : A ⊆ {x} ∪ S.biUnion (tr A) := fun y hy => by
    by_cases e : y = x
    · simp [e]
    · obtain ⟨l,hl,yl⟩ := c.hit y hy e
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_tr.mpr ⟨hy,yl⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_singleton x).le card_biUnion_le))
omit [Nonempty α] in
theorem two_users {n : ℕ} {A : Finset α} {x y : α} {S T : Finset Λ} (c : Cov n A x S)
    (d : Cov n A y T) : A.card ≤ 2 + ((S ∩ T).biUnion (tr A)).card + (S \ T).card * (T \ S).card := by
  have sub : A ⊆ ({x,y} ∪ (S ∩ T).biUnion (tr A)) ∪
      ((S \ T) ×ˢ (T \ S)).biUnion (fun p => tr A p.1 ∩ tr A p.2) := fun z hz => by
    simp only [mem_union,mem_insert,mem_singleton,mem_biUnion]
    by_cases zx : z = x
    · tauto
    by_cases zy : z = y
    · tauto
    obtain ⟨l,ls,zl⟩ := c.hit z hz zx
    obtain ⟨m,ms,zm⟩ := d.hit z hz zy
    by_cases lt : l ∈ T
    · exact Or.inl (Or.inr ⟨l,mem_inter.mpr ⟨ls,lt⟩,mem_tr.mpr ⟨hz,zl⟩⟩)
    by_cases ms' : m ∈ S
    · exact Or.inl (Or.inr ⟨m,mem_inter.mpr ⟨ms',ms⟩,mem_tr.mpr ⟨hz,zm⟩⟩)
    exact Or.inr ⟨(l,m),mem_product.mpr ⟨mem_sdiff.mpr ⟨ls,lt⟩,mem_sdiff.mpr ⟨ms,ms'⟩⟩,
      mem_inter.mpr ⟨mem_tr.mpr ⟨hz,zl⟩,mem_tr.mpr ⟨hz,zm⟩⟩⟩
  have g := card_biUnion_le_card_mul ((S \ T) ×ˢ (T \ S)) (fun p => tr A p.1 ∩ tr A p.2) 1
    (fun p hp => card_le_one.mpr fun a ha b hb => by
      by_contra ne
      simp only [mem_inter,mem_tr] at ha hb
      obtain ⟨h1,h2⟩ := mem_product.mp hp
      exact (mem_sdiff.mp h1).2 (Lin.eq ne ha.1.2 hb.1.2 ha.2.2 hb.2.2 ▸ (mem_sdiff.mp h2).1))
  rw [card_product,mul_one] at g
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right card_le_two _)) g))
omit [Nonempty α] in
theorem pair_count (A : Finset α) (F : Finset Λ) :
    ∑ l ∈ F, ((tr A l).card * (tr A l).card - (tr A l).card) ≤ A.card * A.card - A.card := by
  simp_rw [← offDiag_card]
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun l _ => offDiag_mono (filter_subset _ _))
  · intro l _ m _ ne
    refine disjoint_left.mpr fun p hp hq => ?_
    simp only [mem_offDiag,mem_tr] at hp hq
    exact ne (Lin.eq hp.2.2 hp.1.2 hp.2.1.2 hq.1.2 hq.2.1.2)
omit [Lin α Λ] [Nonempty α] in
theorem Cov.share {n : ℕ} {A : Finset α} {x y : α} {S T : Finset Λ} (c : Cov n A x S)
    (d : Cov n A y T) (hy : y ∈ A) (ne : y ≠ x) : (S ∩ T).card < S.card ∧
      (S \ T).card = S.card - (S ∩ T).card ∧ (T \ S).card = T.card - (S ∩ T).card := by
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm] at h2
  have := card_pos.mpr (sdiff_nonempty.mpr (c.ne_cov d hy ne))
  omega
theorem three_max {A : Finset α} (h : GN Λ 3 A) : ∃ l : Λ, Big 3 A l := by
  by_contra! no
  have cap (l : Λ) : (tr A l).card ≤ 3 := by
    have := h.le l
    have : (tr A l).card ≠ 4 := no l
    omega
  have hA : A.card = 10 := h.1
  choose! S hS using h.2
  have full (x) (hx : x ∈ A) : (S x).card = 3 ∧ ∀ l ∈ S x, (tr A l).card = 3 := by
    have c := hS x hx
    have s := cov_sum c
    have cs := c.size
    have u := sum_le_card_nsmul (S x) _ 3 (fun l _ => cap l)
    simp only [smul_eq_mul] at u
    refine ⟨by omega,fun l hl => ?_⟩
    rw [← add_sum_erase _ _ hl] at s
    have u := sum_le_card_nsmul ((S x).erase l) _ 3 (fun l _ => cap l)
    simp only [smul_eq_mul] at u
    rw [card_erase_of_mem hl] at u
    have := cap l
    omega
  have dis : (↑A : Set α).PairwiseDisjoint S := by
    intro x hx y hy ne
    have t := two_users (hS x hx) (hS y hy)
    obtain ⟨s1,s2,s3⟩ := (hS x hx).share (hS y hy) hy ne.symm
    have u := card_biUnion_le_card_mul (S x ∩ S y) (tr A) 3 (fun l _ => cap l)
    rw [s2,s3,(full x hx).1,(full y hy).1,hA] at t
    rw [(full x hx).1] at s1
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    generalize (S x ∩ S y).card = i at *
    interval_cases i <;> omega
  have p := pair_count A (A.biUnion S)
  rw [sum_congr rfl (fun l hl => by
    obtain ⟨x,hx,hl⟩ := mem_biUnion.mp hl
    rw [(full x hx).2 l hl]),sum_const,card_biUnion dis,
    sum_congr rfl (fun x hx => (full x hx).1),sum_const,hA] at p
  norm_num at p
theorem three_three {A : Finset α} (h : GN Λ 3 A) : Three Λ 3 A := by
  obtain ⟨m,b⟩ := three_max h
  exact three_step h b (two_three (h.remove b)) fun _ _ _ kl _ _ bk bl _ => claim3 h b kl bk bl
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
variable {α Λ : Type} [Membership α Λ] [Lin α Λ] [Nonempty α]
theorem fan {c : α} {P : Finset α} {T : Finset Λ} (hT : ∀ k ∈ T, c ∈ k ∧ ∃ p ∈ P, p ∈ k)
    (hc : c ∉ P) (le : P.card ≤ T.card) : ∀ p ∈ P, ∃ k ∈ T, p ∈ k := by
  have h := fun k hk => (hT k hk).2
  choose! f hf using h
  have inj : Set.InjOn f ↑T := fun k hk j hj e => Lin.eq (show c ≠ f k from fun e' => hc (e' ▸ (hf k hk).1))
    (hT k hk).1 (hf k hk).2 (hT j hj).1 (e ▸ (hf j hj).2)
  intro p hp
  obtain ⟨k,hk,e⟩ := surjOn_of_injOn_of_card_le f (fun k hk => (hf k hk).1) inj le hp
  exact ⟨k,hk,e ▸ (hf k hk).2⟩
omit [Lin α Λ] [Nonempty α] in
theorem triple {A : Finset α} {a b c : Λ} (cap : ∀ l : Λ, (tr A l).card ≤ 4)
    (h : 12 ≤ (tr A a ∪ tr A b ∪ tr A c).card) : (tr A a).card = 4 ∧ (tr A b).card = 4 ∧
      (tr A c).card = 4 ∧ Disjoint (tr A a) (tr A b) ∧ Disjoint (tr A a) (tr A c) ∧
      Disjoint (tr A b) (tr A c) := by
  have h1 := card_union_add_card_inter (tr A a) (tr A b)
  have h2 := card_union_add_card_inter (tr A a ∪ tr A b) (tr A c)
  have ca := cap a
  have cb := cap b
  have cc := cap c
  have z : ((tr A a ∪ tr A b) ∩ tr A c).card = 0 := by omega
  rw [card_eq_zero,← disjoint_iff_inter_eq_empty,disjoint_union_left] at z
  exact ⟨by omega,by omega,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),z⟩
section cap
variable {A : Finset α} (hA : A.card = 15) (cap : ∀ l : Λ, (tr A l).card ≤ 4)
include hA cap
omit [Nonempty α] in
theorem four_common {x y : α} {S T : Finset Λ} (c : Cov 4 A x S) (d : Cov 4 A y T) (hy : y ∈ A)
    (ne : y ≠ x) (hI : 1 ≤ (S ∩ T).card) : ((S ∩ T).card = 1 ∧
      ∀ l ∈ S ∩ T, (tr A l).card = 4) ∨ ((S ∩ T).card = 3 ∧
      12 ≤ ((S ∩ T).biUnion (tr A)).card) := by
  have t := two_users c d
  obtain ⟨s1,s2,s3⟩ := c.share d hy ne
  have u := card_biUnion_le_card_mul (S ∩ T) (tr A) 4 (fun l _ => cap l)
  have cs := c.size
  have ct := d.size
  rw [hA] at t
  have g : (S \ T).card * (T \ S).card ≤ (4 - (S ∩ T).card) * (4 - (S ∩ T).card) :=
    Nat.mul_le_mul (by omega) (by omega)
  have i : (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 ∨ (S ∩ T).card = 3 := by omega
  rcases i with i | i | i
  · refine Or.inl ⟨i,fun l hl => ?_⟩
    obtain ⟨k,ek⟩ := card_eq_one.mp i
    rw [i] at g
    rw [ek,singleton_biUnion] at t
    rw [ek,mem_singleton] at hl
    subst hl
    have := cap l
    omega
  · rw [i] at g u
    omega
  · rw [i] at g u
    exact Or.inr ⟨i,by omega⟩
theorem few_users {S : α → Finset Λ} (hS : ∀ x ∈ A, Cov 4 A x (S x)) (l : Λ) :
    (A.filter (l ∈ S ·)).card ≤ if (tr A l).card = 4 then 3 else 1 := by
  split_ifs with l4
  swap
  · refine card_le_one.mpr fun x hx y hy => ?_
    by_contra ne
    obtain ⟨xa,lx⟩ := mem_filter.mp hx
    obtain ⟨ya,ly⟩ := mem_filter.mp hy
    have li : l ∈ S x ∩ S y := mem_inter.mpr ⟨lx,ly⟩
    rcases four_common hA cap (hS x xa) (hS y ya) ya (Ne.symm ne) (card_pos.mpr ⟨l,li⟩) with h | h
    · exact l4 (h.2 l li)
    · have u := h.2.trans card_biUnion_le
      rw [← add_sum_erase _ _ li] at u
      have u' := sum_le_card_nsmul ((S x ∩ S y).erase l) _ 4 (fun k _ => cap k)
      rw [card_erase_of_mem li,h.1] at u'
      have := cap l
      simp only [smul_eq_mul] at u'
      omega
  by_contra! big
  have dich {x y : α} (hx : x ∈ A.filter (l ∈ S ·)) (hy : y ∈ A.filter (l ∈ S ·)) (ne : y ≠ x) :=
    four_common hA cap (hS x (mem_filter.mp hx).1) (hS y (mem_filter.mp hy).1) (mem_filter.mp hy).1
      ne (card_pos.mpr ⟨l,mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩⟩)
  have full {x z : α} (hz : z ∈ A.filter (l ∈ S ·)) {s : Λ}
      (s4 : (tr A s).card = 4) (dis : Disjoint (tr A l) (tr A s)) (no : s ∉ S z) : z ∈ s := by
    by_contra zs
    obtain ⟨za,lz⟩ := mem_filter.mp hz
    have p := (pack (m := s) (T := tr A s) (S := (S z).erase l) (fun _ h => (mem_tr.mp h).2)
      (fun y hy => by
        obtain ⟨k,hk,yk⟩ := (hS z za).hit y (mem_tr.mp hy).1 (fun e => zs (e ▸ (mem_tr.mp hy).2))
        exact ⟨k,mem_erase.mpr ⟨fun e => disjoint_left.mp dis
          (mem_tr.mpr ⟨(mem_tr.mp hy).1,e ▸ yk⟩) hy,hk⟩,yk⟩)
      (fun e => no (mem_of_mem_erase e))).1
    have := (hS z za).size
    rw [card_erase_of_mem lz] at p
    omega
  by_cases three : ∃ x ∈ A.filter (l ∈ S ·), ∃ y ∈ A.filter (l ∈ S ·), y ≠ x ∧ (S x ∩ S y).card = 3
  · obtain ⟨x,hx,y,hy,ne,i3⟩ := three
    have w := ((dich hx hy ne).resolve_left (by omega)).2
    obtain ⟨xa,lx⟩ := mem_filter.mp hx
    obtain ⟨ya,ly⟩ := mem_filter.mp hy
    have li : l ∈ S x ∩ S y := mem_inter.mpr ⟨lx,ly⟩
    obtain ⟨M,N,MN,eI⟩ := card_eq_two.mp (show ((S x ∩ S y).erase l).card = 2 by
      rw [card_erase_of_mem li,i3])
    have eI' : S x ∩ S y = {l,M,N} := by rw [← insert_erase li,eI]
    have Mi : M ∈ (S x ∩ S y).erase l := by rw [eI]; simp
    have Ni : N ∈ (S x ∩ S y).erase l := by rw [eI]; simp
    obtain ⟨Ml,Mi⟩ := mem_erase.mp Mi
    obtain ⟨Nl,Ni⟩ := mem_erase.mp Ni
    have Mx := (mem_inter.mp Mi).1
    have Nx := (mem_inter.mp Ni).1
    have eW : (S x ∩ S y).biUnion (tr A) = tr A l ∪ tr A M ∪ tr A N := by
      rw [eI',biUnion_insert,biUnion_insert,singleton_biUnion,union_assoc]
    rw [eW] at w
    obtain ⟨-,M4,N4,lM,lN,MdN⟩ := triple cap w
    have out : A.filter (l ∈ S ·) ⊆ A \ (tr A l ∪ tr A M ∪ tr A N) := by
      intro z hz
      obtain ⟨za,lz⟩ := mem_filter.mp hz
      by_cases zx : z = x
      · subst zx
        simp [za,mem_tr,(hS z za).away l lx,(hS z za).away M Mx,(hS z za).away N Nx]
      have key {P Q : Λ} (Px : P ∈ S x) (Qx : Q ∈ S x) (Pl : P ≠ l) (Ql : Q ≠ l) (PQ : P ≠ Q)
          (w : 12 ≤ (tr A l ∪ tr A P ∪ tr A Q).card) : z ∉ P := by
        intro zP
        obtain ⟨-,P4,Q4,lP,lQ,PdQ⟩ := triple cap w
        have Qz : Q ∈ S z := by
          by_contra no
          exact disjoint_left.mp PdQ (mem_tr.mpr ⟨za,zP⟩)
            (mem_tr.mpr ⟨za,full (x := x) hz Q4 lQ no⟩)
        have Pz : P ∉ S z := fun e => (hS z za).away P e zP
        have li : l ∈ S x ∩ S z := mem_inter.mpr ⟨lx,lz⟩
        have Qi : Q ∈ (S x ∩ S z).erase l := mem_erase.mpr ⟨Ql,mem_inter.mpr ⟨Qx,Qz⟩⟩
        have two := card_pos.mpr ⟨Q,Qi⟩
        rw [card_erase_of_mem li] at two
        obtain ⟨i3,w'⟩ := (dich hx hz zx).resolve_left (by omega)
        obtain ⟨d,hd⟩ := card_eq_one.mp (show (((S x ∩ S z).erase l).erase Q).card = 1 by
          rw [card_erase_of_mem Qi,card_erase_of_mem li,i3])
        have di : d ∈ ((S x ∩ S z).erase l).erase Q := by rw [hd]; simp
        have eI : S x ∩ S z = {l,Q,d} := by rw [← insert_erase li,← insert_erase Qi,hd]
        rw [eI,biUnion_insert,biUnion_insert,singleton_biUnion,← union_assoc] at w'
        obtain ⟨-,-,d4,-,ld,Qd⟩ := triple cap w'
        simp only [mem_erase,mem_inter] at di
        have dP : d ≠ P := fun e => Pz (e ▸ di.2.2.2)
        have sub : tr A l ∪ tr A P ∪ tr A Q ∪ tr A d ⊆ A.erase x := by
          intro y hy
          simp only [mem_union,mem_tr] at hy
          refine mem_erase.mpr ⟨?_,by tauto⟩
          rintro rfl
          rcases hy with ((h | h) | h) | h
          · exact (hS y xa).away _ lx h.2
          · exact (hS y xa).away _ Px h.2
          · exact (hS y xa).away _ Qx h.2
          · exact (hS y xa).away _ di.2.2.1 h.2
        have c1 := card_le_card sub
        have c2 := card_union_add_card_inter (tr A l ∪ tr A P ∪ tr A Q) (tr A d)
        have c3 : ((tr A l ∪ tr A P ∪ tr A Q) ∩ tr A d).card ≤ 1 := by
          refine card_le_one.mpr fun u hu v hv => ?_
          have h1 : ∀ u ∈ (tr A l ∪ tr A P ∪ tr A Q) ∩ tr A d, u ∈ P ∧ u ∈ d := by
            intro u hu
            obtain ⟨h1,h2⟩ := mem_inter.mp hu
            simp only [mem_union] at h1
            rcases h1 with (h | h) | h
            · exact (disjoint_left.mp ld h h2).elim
            · exact ⟨(mem_tr.mp h).2,(mem_tr.mp h2).2⟩
            · exact (disjoint_left.mp Qd h h2).elim
          by_contra ne
          exact dP (Lin.eq ne (h1 u hu).2 (h1 v hv).2 (h1 u hu).1 (h1 v hv).1)
        rw [card_erase_of_mem xa,hA] at c1
        omega
      have zM := key Mx Nx Ml Nl MN w
      have zN := key Nx Mx Nl Ml MN.symm (by rwa [union_right_comm])
      simp [za,mem_tr,zM,zN,(hS z za).away l lz]
    have c := card_le_card out
    rw [card_sdiff_of_subset (by
      intro z hz
      simp only [mem_union,mem_tr] at hz
      tauto),hA] at c
    omega
  · push Not at three
    have pick (x) (hx : x ∈ A.filter (l ∈ S ·)) : ∃ s ∈ S x, ∀ z ∈ A.filter (l ∈ S ·), z ≠ x → z ∈ s := by
      obtain ⟨xa,lx⟩ := mem_filter.mp hx
      have cx := hS x xa
      have xl := cx.away l lx
      have t := tr_off A l
      obtain ⟨s,hs,sb⟩ := cover_big (T := (off A l).erase x) (S := (S x).erase l) (k := 3)
        (fun y hy => by
          obtain ⟨yx,hy⟩ := mem_erase.mp hy
          obtain ⟨ya,yl⟩ := mem_off.mp hy
          obtain ⟨k,hk,yk⟩ := cx.hit y ya yx
          exact ⟨k,mem_erase.mpr ⟨fun e => yl (e ▸ yk),hk⟩,yk⟩)
        (by
          have := cx.size
          rw [card_erase_of_mem lx,card_erase_of_mem (mem_off.mpr ⟨xa,xl⟩)]
          omega)
      obtain ⟨sl,sx⟩ := mem_erase.mp hs
      have sub : tr ((off A l).erase x) s ⊆ tr A s :=
        filter_subset_filter _ ((erase_subset _ _).trans (filter_subset _ _))
      have eq := eq_of_subset_of_card_le sub ((cap s).trans sb)
      have s4 : (tr A s).card = 4 := le_antisymm (cap s) (eq ▸ sb)
      have dis : Disjoint (tr A l) (tr A s) := by
        rw [← eq]
        refine disjoint_left.mpr fun y h1 h2 => ?_
        exact (mem_off.mp (mem_of_mem_erase (mem_tr.mp h2).1)).2 (mem_tr.mp h1).2
      refine ⟨s,sx,fun z hz zx => full (x := x) hz s4 dis fun sz => ?_⟩
      have i1 := (dich hx hz zx).resolve_right (fun h => three x hx z hz zx h.1)
      exact sl (card_le_one.mp i1.1.le s (mem_inter.mpr ⟨sx,sz⟩) l
        (mem_inter.mpr ⟨lx,(mem_filter.mp hz).2⟩))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter (l ∈ S ·)).card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((A.filter (l ∈ S ·)).erase x).card by
      rw [card_erase_of_mem hx]; omega)
    obtain ⟨yx,hy'⟩ := mem_erase.mp hy
    obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp
      (show 1 < (((A.filter (l ∈ S ·)).erase x).erase y).card by
        rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega)
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨wy,hw⟩ := mem_erase.mp hw
    obtain ⟨wx,hw⟩ := mem_erase.mp hw
    obtain ⟨s,hs,h1⟩ := pick x hx
    obtain ⟨t,-,h2⟩ := pick y hy'
    have := Lin.eq zw (h1 z hz zx) (h1 w hw wx) (h2 z hz zy) (h2 w hw wy)
    exact (hS x (mem_filter.mp hx).1).away s hs (this ▸ h2 x hx yx.symm)
end cap
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
class NoCentres (α Λ : Type) [Membership α Λ] : Prop where
  no : ∀ (l m : Λ) (L M U : Finset α), (∀ p ∈ L, p ∈ l ∧ p ∉ m) → (∀ q ∈ M, q ∈ m ∧ q ∉ l) →
    L.card = 4 → M.card = 4 → U.card = 3 → (∀ c ∈ U, c ∉ l ∧ c ∉ m ∧
      ∀ p ∈ L, ∃ q ∈ M, ∃ k : Λ, c ∈ k ∧ p ∈ k ∧ q ∈ k) → False
variable {α Λ : Type} [Membership α Λ] [Lin α Λ] [Nonempty α]
noncomputable def wt (A : Finset α) (l : Λ) : ℕ :=
  if (tr A l).card = 4 then 4 else if (tr A l).card = 3 then 6 else 2
omit [Lin α Λ] [Nonempty α] in
theorem cover_shape {A : Finset α} (hA : A.card = 15) (cap : ∀ l : Λ, (tr A l).card ≤ 4) {x : α}
    {S : Finset Λ} (h : Cov 4 A x S) : S.card = 4 ∧ (∀ l ∈ S, 2 ≤ (tr A l).card) ∧
      14 ≤ ∑ l ∈ S, wt A l ∧ (∑ l ∈ S, wt A l = 14 → ∃ d ∈ S, (tr A d).card = 2 ∧
        ∀ l ∈ S, l ≠ d → (tr A l).card = 4) := by
  have s := cov_sum h
  have cs := h.size
  have u := sum_le_card_nsmul S _ 4 (fun l _ => cap l)
  simp only [smul_eq_mul] at u
  have c4 : S.card = 4 := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have e1 : (S.erase a).card = 3 := by rw [card_erase_of_mem ha,c4]
  obtain ⟨b,c,d,bc,bd,cd,e⟩ := card_eq_three.mp e1
  have eS : S = {a,b,c,d} := by rw [← insert_erase ha,e]
  have na : a ∉ ({b,c,d} : Finset Λ) := e ▸ notMem_erase a _
  have ad (f : Λ → ℕ) : ∑ l ∈ S, f l = f a + (f b + (f c + f d)) := by
    rw [eS,sum_insert na,sum_insert (by simp [bc,bd]),sum_pair cd]
  rw [ad] at s
  have ca := cap a
  have cb := cap b
  have cc := cap c
  have cd := cap d
  refine ⟨c4,?_,?_,fun h14 => ?_⟩
  · intro l hl
    rw [eS] at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> omega
  · rw [ad]
    simp only [wt]
    split_ifs <;> omega
  · rw [ad] at h14
    simp only [wt] at h14
    have : (tr A a).card = 2 ∧ (tr A b).card = 4 ∧ (tr A c).card = 4 ∧ (tr A d).card = 4 ∨
        (tr A b).card = 2 ∧ (tr A a).card = 4 ∧ (tr A c).card = 4 ∧ (tr A d).card = 4 ∨
        (tr A c).card = 2 ∧ (tr A a).card = 4 ∧ (tr A b).card = 4 ∧ (tr A d).card = 4 ∨
        (tr A d).card = 2 ∧ (tr A a).card = 4 ∧ (tr A b).card = 4 ∧ (tr A c).card = 4 := by
      split_ifs at h14 <;> omega
    rw [eS]
    rcases this with t | t | t | t
    · exact ⟨a,by simp,t.1,by simp [t]⟩
    · exact ⟨b,by simp,t.1,by simp [t]⟩
    · exact ⟨c,by simp,t.1,by simp [t]⟩
    · exact ⟨d,by simp,t.1,by simp [t]⟩
theorem four_shape {A : Finset α} (h : GN Λ 4 A) (no : ∀ l : Λ, ¬ Big 4 A l) :
    (∀ l : Λ, (tr A l).card ≤ 4) ∧ ∃ G : Finset Λ, G.card = 15 ∧ (∀ l ∈ G, (tr A l).card = 4) ∧
      (∀ p ∈ A, (G.filter (p ∈ ·)).card = 4) ∧ ∃ L ∈ G, ∃ M ∈ G, ∃ N ∈ G, L ≠ M ∧ L ≠ N ∧
        M ≠ N ∧ 12 ≤ (tr A L ∪ tr A M ∪ tr A N).card := by
  have cap (l : Λ) : (tr A l).card ≤ 4 := by
    have := h.le l
    have : (tr A l).card ≠ 5 := no l
    omega
  have hA : A.card = 15 := h.1
  choose! S hS using h.2
  have shape := fun x hx => cover_shape hA cap (hS x hx)
  let F := A.biUnion S
  let U (l : Λ) := A.filter (l ∈ S ·)
  have swap (f : Λ → ℕ) : ∑ x ∈ A, ∑ l ∈ S x, f l = ∑ l ∈ F, (U l).card * f l := by
    rw [sum_comm' (s' := U) (t' := F) (fun x l => by
      simp only [U,F,mem_filter,mem_biUnion]
      constructor
      · exact fun h => ⟨h,x,h⟩
      · exact fun h => h.1)]
    exact sum_congr rfl fun l _ => by rw [sum_const,smul_eq_mul]
  have line (l) (hl : l ∈ F) : (U l).card * wt A l ≤ (tr A l).card * (tr A l).card - (tr A l).card := by
    obtain ⟨x,hx,lx⟩ := mem_biUnion.mp hl
    have lo := (shape x hx).2.1 l lx
    have up := cap l
    have u : (U l).card ≤ _ := few_users hA cap hS l
    have k : (tr A l).card = 2 ∨ (tr A l).card = 3 ∨ (tr A l).card = 4 := by omega
    rcases k with k | k | k <;> simp only [wt,k] at u ⊢ <;> norm_num at u ⊢ <;> omega
  have lower : A.card * 14 ≤ ∑ x ∈ A, ∑ l ∈ S x, wt A l := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun x hx => (shape x hx).2.2.1)
  have upper := pair_count A F
  rw [hA] at lower upper
  have mid := sum_le_sum line
  rw [← swap] at mid
  have line' (l) (hl : l ∈ F) (l4 : (tr A l).card = 4) : (U l).card = 3 := by
    have := (sum_eq_sum_iff_of_le line).mp (by rw [← swap]; omega) l hl
    simp only [wt,l4,↓reduceIte] at this
    omega
  have node (x) (hx : x ∈ A) := (shape x hx).2.2.2
    (((sum_eq_sum_iff_of_le (fun x hx => (shape x hx).2.2.1)).mp
      (by rw [sum_const,hA,smul_eq_mul]; omega) x hx).symm)
  let G := F.filter (fun l => (tr A l).card = 4)
  have mG {l : Λ} : l ∈ G ↔ l ∈ F ∧ (tr A l).card = 4 := mem_filter
  have G15 : G.card = 15 := by
    have e := swap (fun l => if (tr A l).card = 4 then 1 else 0)
    rw [sum_congr rfl (fun x hx => show _ = 3 by
      obtain ⟨d,dx,d2,dl⟩ := node x hx
      rw [← add_sum_erase _ _ dx,sum_congr rfl (fun l hl =>
        if_pos (dl l (mem_of_mem_erase hl) (ne_of_mem_erase hl))),sum_const,
        card_erase_of_mem dx,(shape x hx).1,d2]
      rfl),sum_const,hA] at e
    simp only [mul_ite,mul_one,mul_zero] at e
    rw [← sum_filter,sum_congr rfl (fun l hl => line' l (mG.mp hl).1 (mG.mp hl).2),
      sum_const] at e
    simp only [smul_eq_mul] at e
    change _ = G.card * 3 at e
    omega
  let R (p : α) := G.filter (p ∈ ·)
  have R4 (p) (hp : p ∈ A) : (R p).card = 4 := by
    have le (p) (hp : p ∈ A) : (R p).card ≤ 4 := by
      have d : (↑(R p) : Set Λ).PairwiseDisjoint (fun l => (tr A l).erase p) := by
        intro l hl m hm ne
        refine disjoint_left.mpr fun q hq hq' => ne ?_
        simp only [mem_erase,mem_tr] at hq hq'
        exact Lin.eq hq.1 hq.2.2 (mem_filter.mp hl).2 hq'.2.2 (mem_filter.mp hm).2
      have c := card_le_card (show (R p).biUnion (fun l => (tr A l).erase p) ⊆ A.erase p from
        biUnion_subset.mpr fun l _ => erase_subset_erase _ (filter_subset _ _))
      rw [card_biUnion d,sum_congr rfl (fun l hl => by
        obtain ⟨hl,pl⟩ := mem_filter.mp hl
        rw [card_erase_of_mem (mem_tr.mpr ⟨hp,pl⟩),(mG.mp hl).2]),sum_const,
        card_erase_of_mem hp,hA,smul_eq_mul] at c
      omega
    refine (sum_eq_sum_iff_of_le le).mp ?_ p hp
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := G) (fun p l => p ∈ l)
    rw [sum_const,hA]
    exact e.trans ((sum_congr rfl (fun l hl => show _ = 4 from (mG.mp hl).2)).trans
      (by rw [sum_const,G15]))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨d,dx,d2,dl⟩ := node x hx
  obtain ⟨L,M,N,LM,LN,MN,e⟩ := card_eq_three.mp (show ((S x).erase d).card = 3 by
    rw [card_erase_of_mem dx,(shape x hx).1])
  have inG (l) (hl : l ∈ (S x).erase d) : l ∈ G := mG.mpr ⟨mem_biUnion.mpr
    ⟨x,hx,mem_of_mem_erase hl⟩,dl l (mem_of_mem_erase hl) (ne_of_mem_erase hl)⟩
  rw [e] at inG
  have LG := inG L (by simp)
  have MG := inG M (by simp)
  have NG := inG N (by simp)
  have big : 12 ≤ (tr A L ∪ tr A M ∪ tr A N).card := by
    have sub : A.erase x ⊆ (tr A L ∪ tr A M ∪ tr A N) ∪ tr A d := by
      intro y hy
      obtain ⟨yx,ya⟩ := mem_erase.mp hy
      obtain ⟨l,hl,yl⟩ := (hS x hx).hit y ya yx
      by_cases ld : l = d
      · exact mem_union_right _ (mem_tr.mpr ⟨ya,ld ▸ yl⟩)
      · have : l ∈ (S x).erase d := mem_erase.mpr ⟨ld,hl⟩
        rw [e] at this
        simp only [mem_insert,mem_singleton] at this
        simp only [mem_union,mem_tr]
        rcases this with rfl | rfl | rfl <;> tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_erase_of_mem hx,hA,d2] at this
    omega
  exact ⟨cap,G,G15,fun l hl => (mG.mp hl).2,R4,L,LG,M,MG,N,NG,LM,LN,MN,big⟩
omit [Nonempty α] in
theorem two_disjoint {A : Finset α} {G : Finset Λ} (G15 : G.card = 15)
    (G4 : ∀ l ∈ G, (tr A l).card = 4) (R4 : ∀ p ∈ A, (G.filter (p ∈ ·)).card = 4) (l : Λ)
    (hl : l ∈ G) : ((G.erase l).filter (fun k => Disjoint (tr A l) (tr A k))).card ≤ 2 := by
  have t := card_filter_add_card_filter_not (s := G.erase l) (fun k => Disjoint (tr A l) (tr A k))
  have d : (↑(tr A l) : Set α).PairwiseDisjoint (fun p => (G.filter (p ∈ ·)).erase l) := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun k hk hk' => ?_
    simp only [mem_erase,mem_filter] at hk hk'
    exact hk.1 (Lin.eq ne hk.2.2 hk'.2.2 (mem_tr.mp hp).2 (mem_tr.mp hq).2)
  have c := card_le_card (show (tr A l).biUnion (fun p => (G.filter (p ∈ ·)).erase l) ⊆
      (G.erase l).filter (fun k => ¬ Disjoint (tr A l) (tr A k)) from
    biUnion_subset.mpr fun p hp k hk => by
      simp only [mem_erase,mem_filter] at hk
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hk.1,hk.2.1⟩,fun dis =>
        disjoint_left.mp dis hp (mem_tr.mpr ⟨(mem_tr.mp hp).1,hk.2.2⟩)⟩)
  rw [card_biUnion d,sum_congr rfl (fun p hp => by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hl,(mem_tr.mp hp).2⟩ : l ∈ G.filter (p ∈ ·)),
      R4 p (mem_tr.mp hp).1]),sum_const,G4 l hl,smul_eq_mul] at c
  rw [card_erase_of_mem hl,G15] at t
  omega
theorem four_max [NoCentres α Λ] {A : Finset α} (h : GN Λ 4 A) : ∃ l : Λ, Big 4 A l := by
  by_contra! no
  obtain ⟨cap,G,G15,G4,R4,L,LG,M,MG,N,NG,LM,LN,MN,big⟩ := four_shape h no
  have hA : A.card = 15 := h.1
  have two := two_disjoint G15 G4 R4
  obtain ⟨L4,M4,N4,dLM,dLN,dMN⟩ := triple cap big
  have W12 : (tr A L ∪ tr A M ∪ tr A N).card = 12 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dLN,dMN⟩),card_union_of_disjoint dLM]
    omega
  have meets {P Q K T : Λ} (PG : P ∈ G) (QG : Q ∈ G) (KG : K ∈ G) (PQ : P ≠ Q) (PK : P ≠ K)
      (QK : Q ≠ K) (dQ : Disjoint (tr A P) (tr A Q)) (dK : Disjoint (tr A P) (tr A K))
      (TG : T ∈ G) (TP : T ≠ P) (TQ : T ≠ Q) (TK : T ≠ K) : ∃ p ∈ tr A P, p ∈ T := by
    by_contra! none
    have dT : Disjoint (tr A P) (tr A T) :=
      disjoint_left.mpr fun p hp hp' => none p hp (mem_tr.mp hp').2
    have c := card_le_card (show ({Q,K,T} : Finset Λ) ⊆
        (G.erase P).filter (fun k => Disjoint (tr A P) (tr A k)) from by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp_all [Ne.symm])
    rw [card_eq_three.mpr ⟨Q,K,T,QK,TQ.symm,TK.symm,rfl⟩] at c
    exact absurd (c.trans (two P PG)) (by decide)
  refine NoCentres.no L M (tr A L) (tr A M) (A \ (tr A L ∪ tr A M ∪ tr A N))
    (fun p hp => ⟨(mem_tr.mp hp).2,fun e => disjoint_left.mp dLM hp
      (mem_tr.mpr ⟨(mem_tr.mp hp).1,e⟩)⟩)
    (fun p hp => ⟨(mem_tr.mp hp).2,fun e => disjoint_left.mp dLM
      (mem_tr.mpr ⟨(mem_tr.mp hp).1,e⟩) hp⟩) L4 M4 ?_ ?_
  · have := card_sdiff_of_subset (union_subset (union_subset (filter_subset (· ∈ L) A) (filter_subset (· ∈ M) A))
      (filter_subset (· ∈ N) A))
    change (A \ (tr A L ∪ tr A M ∪ tr A N)).card = _ - (tr A L ∪ tr A M ∪ tr A N).card at this
    omega
  · intro c hc
    simp only [mem_sdiff,mem_union,mem_tr] at hc
    obtain ⟨ca,hc⟩ := hc
    have cL : c ∉ L := fun h => hc (Or.inl (Or.inl ⟨ca,h⟩))
    have cM : c ∉ M := fun h => hc (Or.inl (Or.inr ⟨ca,h⟩))
    have cN : c ∉ N := fun h => hc (Or.inr ⟨ca,h⟩)
    refine ⟨cL,cM,fun p hp => ?_⟩
    have ne {T : Λ} (hT : T ∈ G.filter (c ∈ ·)) : T ≠ L ∧ T ≠ M ∧ T ≠ N := by
      have := (mem_filter.mp hT).2
      exact ⟨fun e => cL (e ▸ this),fun e => cM (e ▸ this),fun e => cN (e ▸ this)⟩
    obtain ⟨T,hT,pT⟩ := fan (c := c) (P := tr A L) (T := G.filter (c ∈ ·)) (fun T hT => by
      obtain ⟨h1,h2,h3⟩ := ne hT
      exact ⟨(mem_filter.mp hT).2,meets LG MG NG LM LN MN dLM dLN (mem_filter.mp hT).1 h1 h2 h3⟩)
      (fun h => cL (mem_tr.mp h).2) (by rw [L4,R4 c ca]) p hp
    obtain ⟨h1,h2,h3⟩ := ne hT
    obtain ⟨q,hq,qT⟩ := meets MG LG NG LM.symm MN LN dLM.symm dMN (mem_filter.mp hT).1 h2 h1 h3
    exact ⟨q,hq,T,(mem_filter.mp hT).2,pT,qT⟩
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
variable {α Λ : Type} [Membership α Λ] [Lin α Λ] [Nonempty α]
omit [Lin α Λ] [Nonempty α] in
theorem other {E : Finset α} (h : E.card = 2) {a b c : α} (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  by_contra bc
  have := card_le_card (show ({a,b,c} : Finset α) ⊆ E by simp [insert_subset_iff,ha,hb,hc])
  rw [card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at this
  omega
omit [Nonempty α] in
theorem split {S : Finset Λ} {E : Finset α} {k u w : Λ} (h : E.card = 2) (hk : ∀ y ∈ E, y ∈ k)
    (no : k ∉ S) (us : u ∈ S) (ws : w ∈ S) (hit : ∀ y ∈ E, y ∈ u ∨ y ∈ w) :
    ∃ a ∈ E, ∃ b ∈ E, a ≠ b ∧ a ∈ w ∧ b ∈ u := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h
  have ak := hk a (by simp)
  have bk := hk b (by simp)
  rcases hit a (by simp) with ha | ha
  · rcases hit b (by simp) with hb | hb
    · exact (sep no us ab ak bk ha hb).elim
    · exact ⟨b,by simp,a,by simp,ab.symm,hb,ha⟩
  · rcases hit b (by simp) with hb | hb
    · exact ⟨a,by simp,b,by simp,ab,ha,hb⟩
    · exact (sep no ws ab ak bk ha hb).elim
omit [Lin α Λ] [Nonempty α] in
theorem fourth {S : Finset Λ} (h : S.card = 4) {a b c : Λ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d ∈ S, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ s ∈ S, s = a ∨ s = b ∨ s = c ∨ s = d := by
  have b' : b ∈ S.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have c' : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ac.symm,hc⟩⟩
  obtain ⟨d,e⟩ := card_eq_one.mp (show (((S.erase a).erase b).erase c).card = 1 by
    rw [card_erase_of_mem c',card_erase_of_mem b',card_erase_of_mem ha,h])
  have m (s) : (s ≠ c ∧ s ≠ b ∧ s ≠ a ∧ s ∈ S) ↔ s = d := by
    have : s ∈ ((S.erase a).erase b).erase c ↔ s = d := by rw [e,mem_singleton]
    simpa only [mem_erase] using this
  obtain ⟨h1,h2,h3,h4⟩ := (m d).mpr rfl
  refine ⟨d,h4,h3,h2,h1,fun s hs => ?_⟩
  have := (m s).mp
  tauto
omit [Lin α Λ] [Nonempty α] in
theorem rest {n : ℕ} {C : Finset α} {k : Λ} (b : Big (n+1) C k) {p q : α} (ne : p ≠ q)
    (pc : p ∈ C) (qc : q ∈ C) (pk : p ∈ k) (qk : q ∈ k) :
    (((tr C k).erase p).erase q).card = n ∧ ∀ y ∈ ((tr C k).erase p).erase q,
      y ∈ C ∧ y ∈ k ∧ y ≠ p ∧ y ≠ q := by
  constructor
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_tr.mpr ⟨qc,qk⟩⟩),
      card_erase_of_mem (mem_tr.mpr ⟨pc,pk⟩),b]
    rfl
  · intro y hy
    simp only [mem_erase,mem_tr] at hy
    tauto
theorem claim4 {A : Finset α} {m : Λ} (h : GN Λ 4 A) (b : Big 4 A m) (k l j : Λ)
    (kl : k ≠ l) (kj : k ≠ j) (lj : l ≠ j) (bk : Big 3 (off A m) k) (bl : Big 3 (off A m) l)
    (bj : Big 3 (off A m) j) (mk : ∀ y ∈ A, y ∈ m → y ∉ k) (ml : ∀ y ∈ A, y ∈ m → y ∉ l) :
    False := by
  have hC := h.remove b
  by_cases mj : ∀ y ∈ A, y ∈ m → y ∉ j
  swap
  · push Not at mj
    obtain ⟨z,za,zm,zj⟩ := mj
    have bj' : Big 4 A j := le_antisymm (h.le j) (by
      have := card_le_card (show insert z (tr (off A m) j) ⊆ tr A j from
        insert_subset (mem_tr.mpr ⟨za,zj⟩) (filter_subset_filter _ (filter_subset _ _)))
      rwa [card_insert_of_notMem (fun e => (mem_off.mp (mem_tr.mp e).1).2 zm),bj] at this)
    have mj : m ≠ j := fun e => by
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (tr (off A m) j).card by rw [bj]; decide)
      exact (mem_off.mp (mem_tr.mp hy).1).2 (e ▸ (mem_tr.mp hy).2)
    exact claim3 (h.remove bj') (b.off h bj' mj) kl (off_comm A m j ▸ bk.off hC bj kj)
      (off_comm A m j ▸ bl.off hC bj lj) (fun y hy => mk y (mem_off.mp hy).1)
      (fun y hy => ml y (mem_off.mp hy).1)
  obtain ⟨p,pC,pk,pl⟩ := hC.meet kl.symm bk bl
  obtain ⟨q,qC,qk,qj⟩ := hC.meet kj.symm bk bj
  obtain ⟨r,rC,rl,rj⟩ := hC.meet lj.symm bl bj
  have pj : p ∉ j := fun e => hC.conc kl kj.symm lj.symm bk bl bj pC e pk pl (by decide)
  have ql : q ∉ l := fun e => hC.conc kl kj.symm lj.symm bk bl bj qC qj qk e (by decide)
  have rk : r ∉ k := fun e => hC.conc kl kj.symm lj.symm bk bl bj rC rj e rl (by decide)
  have pq : p ≠ q := fun e => pj (e ▸ qj)
  have pr : p ≠ r := fun e => pj (e ▸ rj)
  have qr : q ≠ r := fun e => ql (e ▸ rl)
  obtain ⟨cE,hE⟩ := rest bk pq pC qC pk qk
  obtain ⟨cD,hD⟩ := rest bl pr pC rC pl rl
  obtain ⟨cG,hG⟩ := rest bj qr qC rC qj rj
  generalize ((tr (off A m) k).erase p).erase q = E at cE hE
  generalize ((tr (off A m) l).erase p).erase r = D at cD hD
  generalize ((tr (off A m) j).erase q).erase r = G at cG hG
  have F (x) (hx : x ∈ tr A m) : ∃ t ∈ E ×ˢ D, ∃ S : Finset Λ, Cov 4 A x S ∧ j ∉ S ∧ ∃ u ∈ S,
      ∃ v ∈ S, ∃ w ∈ S, ∃ z ∈ S, (∀ s ∈ S, s = u ∨ s = v ∨ s = w ∨ s = z) ∧ p ∈ u ∧ q ∈ v ∧
      r ∈ w ∧ t.1 ∈ z ∧ t.2 ∈ z ∧ (∃ a ∈ E, t.1 ≠ a ∧ a ∈ w) ∧ (∃ d ∈ D, t.2 ≠ d ∧ d ∈ v) ∧
      ∃ e ∈ G, ∃ e' ∈ G, e ≠ e' ∧ e ∈ z ∧ e' ∈ u := by
    obtain ⟨xa,xm⟩ := mem_tr.mp hx
    obtain ⟨S,c⟩ := h.2 x xa
    obtain ⟨S4,g,-,hg⟩ := c.reps b hx
    have no (i : Λ) (hi : ∀ y ∈ A, y ∈ m → y ∉ i) : i ∉ S := fun e => by
      obtain ⟨g1,g2⟩ := hg i e
      have := mem_tr.mp (mem_of_mem_erase g1)
      exact hi _ this.1 this.2 g2
    have hit (y) (hy : y ∈ off A m) : ∃ s ∈ S, y ∈ s :=
      c.hit y (mem_off.mp hy).1 (fun e => (mem_off.mp hy).2 (e ▸ xm))
    obtain ⟨u,us,pu⟩ := hit p pC
    obtain ⟨v,vs,qv⟩ := hit q qC
    obtain ⟨w,ws,rw'⟩ := hit r rC
    have uv : u ≠ v := fun e => sep (no k mk) us pq pk qk pu (e ▸ qv)
    have uw : u ≠ w := fun e => sep (no l ml) us pr pl rl pu (e ▸ rw')
    have vw : v ≠ w := fun e => sep (no j mj) vs qr qj rj qv (e ▸ rw')
    obtain ⟨z,zs,-,-,-,all⟩ := fourth S4 us vs ws uv uw vw
    have part {i s t e : Λ} {B : Finset α} {y y' : α} (iS : i ∉ S) (cB : B.card = 2)
        (hB : ∀ a ∈ B, a ∈ off A m ∧ a ∈ i ∧ a ≠ y ∧ a ≠ y') (hs : s ∈ S) (ht : t ∈ S) (he : e ∈ S)
        (yi : y ∈ i) (yi' : y' ∈ i) (ys : y ∈ s) (yt : y' ∈ t)
        (al : ∀ f ∈ S, f = s ∨ f = t ∨ f = e ∨ f = z) :
        ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a ∈ z ∧ b ∈ e :=
      split cB (fun a ha => (hB a ha).2.1) iS he zs fun a ha => by
        obtain ⟨aC,ai,h1,h2⟩ := hB a ha
        obtain ⟨f,hf,af⟩ := hit a aC
        rcases al f hf with rfl | rfl | rfl | rfl
        · exact (sep iS hs h1.symm yi ai ys af).elim
        · exact (sep iS ht h2.symm yi' ai yt af).elim
        · exact Or.inl af
        · exact Or.inr af
    obtain ⟨a,ha,a',ha',aa,az,aw⟩ := part (no k mk) cE hE us vs ws pk qk pu qv all
    obtain ⟨d,hd,d',hd',dd,dz,dv⟩ := part (no l ml) cD hD us ws vs pl rl pu rw'
      fun f hf => by have := all f hf; tauto
    obtain ⟨e,he,e',he',ee,ez,eu⟩ := part (no j mj) cG hG vs ws us qj rj qv rw'
      fun f hf => by have := all f hf; tauto
    exact ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,S,c,no j mj,u,us,v,vs,w,ws,z,zs,all,pu,qv,rw',az,dz,
      ⟨a',ha',aa,aw⟩,⟨d',hd',dd,dv⟩,e,he,e',he',ee,ez,eu⟩
  choose! f hf F using F
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (E ×ˢ D).card < (tr A m).card by rw [card_product,cE,cD,b]; decide) hf
  obtain ⟨S,c,jS,u,us,v,vs,w,ws,z,zs,all,pu,qv,rw1,az,dz,⟨a,ha,aa,aw⟩,⟨d,hd,dd,dv⟩,
    e,he,e',he',ee,ez,eu⟩ := F x hx
  obtain ⟨T,c',jT,u',us',v',vs',w',ws',z',zs',-,pu',qv',rw1',az',dz',⟨a',ha',aa',aw'⟩,
    ⟨d',hd',dd',dv'⟩,g,hg,g',hg',gg,gz,gu⟩ := F y hy
  rw [← eq] at az' dz' aa' dd'
  obtain ⟨hf1,hf2⟩ := mem_product.mp (hf x hx)
  have ad : (f x).1 ≠ (f x).2 := fun e => kl (Lin.eq (hE _ hf1).2.2.1 (hE _ hf1).2.1 pk
    (e ▸ (hD _ hf2).2.1) pl)
  obtain rfl := Lin.eq ad az dz az' dz'
  obtain rfl := other cE hf1 ha ha' aa aa'
  obtain rfl := other cD hf2 hd hd' dd dd'
  obtain rfl := Lin.eq (show r ≠ a from fun e => rk (e ▸ (hE _ ha).2.1)) rw1 aw rw1' aw'
  obtain rfl := Lin.eq (show q ≠ d from fun e => ql (e ▸ (hD _ hd).2.1)) qv dv qv' dv'
  obtain rfl : e = g := by
    by_contra eg
    exact sep jS zs eg (hG _ he).2.1 (hG _ hg).2.1 ez gz
  obtain rfl := other cG he he' hg' ee gg
  obtain rfl := Lin.eq (show p ≠ e' from fun h => pj (h ▸ (hG _ he').2.1)) pu eu pu' gu
  refine c.ne_cov c' (mem_tr.mp hy).1 ne.symm fun s hs => ?_
  rcases all s hs with rfl | rfl | rfl | rfl <;> assumption
theorem four_three [NoCentres α Λ] {A : Finset α} (h : GN Λ 4 A) : Three Λ 4 A := by
  obtain ⟨m,b⟩ := four_max h
  exact three_step h b (three_three (h.remove b)) (claim4 h b)
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
theorem centres {l m : Equation} {L M U : Finset Point}
    (hL : ∀ p ∈ L, through l p ∧ ¬ through m p) (hM : ∀ q ∈ M, through m q ∧ ¬ through l q)
    (cL : L.card = 4) (cM : M.card = 4) (cU : U.card = 3)
    (hU : ∀ c ∈ U, ¬ through l c ∧ ¬ through m c ∧ ∀ p ∈ L, ∃ q ∈ M, ∃ k : Equation,
      proper k ∧ through k c ∧ through k p ∧ through k q) : False := by
  let e (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2
  let f (i : Fin 3) (p : Point) : ℝ := ![p.1,p.2,1] i
  let b (c : Point) := e m c / e l c
  let s := fun i => ∑ p ∈ L, f i p / e m p
  let s2 := fun i => ∑ p ∈ L, (f i p / e m p)^2
  let t := fun i => ∑ p ∈ M, f i p / e l p
  let t2 := fun i => ∑ p ∈ M, (f i p / e l p)^2
  have key : ∀ c ∈ U, ∀ i, t i = 4 * (f i c / e l c) - b c * s i ∧
      t2 i = 4 * (f i c / e l c)^2 - 2 * (f i c / e l c) * b c * s i + b c ^ 2 * s2 i := by
    intro c hc
    obtain ⟨lc,mc,h⟩ := hU c hc
    choose! g gM k hk hkc hkp hkq using h
    have inj : Set.InjOn g ↑L := by
      intro p hp q hq eq
      by_contra ne
      have cg : c ≠ g p := fun e => mc (e ▸ (hM _ (gM p hp)).1)
      have a := through_of_shared (hk q hq) cg (hkc q hq) (eq ▸ hkq q hq) (hkc p hp)
        (hkq p hp) (hkp q hq)
      exact (hM _ (gM p hp)).2 (through_of_shared (hk p hp) ne (hkp p hp) a (hL p hp).1
        (hL q hq).1 (hkq p hp))
    have im : L.image g = M := eq_of_subset_of_card_le
      (image_subset_iff.mpr gM) (by rw [card_image_of_injOn inj,cL,cM])
    have pt (p) (hp : p ∈ L) (i) : f i (g p) / e l (g p) = f i c / e l c - b c * (f i p / e m p) := by
      obtain ⟨lp,mp⟩ := hL p hp
      obtain ⟨mq,lq⟩ := hM _ (gM p hp)
      have cp : c ≠ p := fun e => lc (e ▸ lp)
      have kc := hkc p hp
      have kp := hkp p hp
      have kq := hkq p hp
      have good := hk p hp
      generalize g p = q at *
      generalize k p = u at *
      obtain ⟨a,ha1,ha2⟩ : ∃ a : ℝ, q.1 = a * p.1 + (1-a) * c.1 ∧ q.2 = a * p.2 + (1-a) * c.2 := by
        unfold through at kc kp kq
        by_cases h1 : c.1 = p.1
        · have h2 : p.2 - c.2 ≠ 0 := fun h => cp (Prod.ext h1 (by linarith))
          have u2 : u.2.1 = 0 := by
            apply (mul_eq_zero.mp (show u.2.1 * (p.2 - c.2) = 0 by rw [h1] at kc; linarith)).resolve_right h2
          have u1 : u.1 ≠ 0 := good.resolve_right (fun h => h u2)
          refine ⟨(q.2-c.2)/(p.2-c.2),?_,by field_simp; ring⟩
          apply mul_left_cancel₀ u1
          rw [u2] at kc kq
          rw [h1] at kc ⊢
          linear_combination kq - kc
        · have h2 : p.1 - c.1 ≠ 0 := fun h => h1 (by linarith)
          have u2 : u.2.1 ≠ 0 := fun h => by
            rw [h] at kc kp
            exact (good.resolve_right (fun h' => h' h))
              ((mul_eq_zero.mp (show u.1 * (p.1 - c.1) = 0 by linarith)).resolve_right h2)
          refine ⟨(q.1-c.1)/(p.1-c.1),by field_simp; ring,?_⟩
          have z : q.2 - c.2 = (q.1-c.1)/(p.1-c.1) * (p.2-c.2) := by
            rw [div_mul_eq_mul_div,eq_div_iff h2]
            apply mul_left_cancel₀ u2
            linear_combination (p.1-c.1) * (kq-kc) - (q.1-c.1) * (kp-kc)
          linear_combination z
      change ¬ e l c = 0 at lc
      change ¬ e m p = 0 at mp
      change ¬ e l q = 0 at lq
      change e l p = 0 at lp
      change e m q = 0 at mq
      have h1 : e l q = (1-a) * e l c := by
        simp only [e,ha1,ha2] at lp ⊢
        linear_combination a * lp
      have h2 : a * e m p + (1-a) * e m c = 0 := by
        simp only [e,ha1,ha2] at mq ⊢
        linear_combination mq
      have h3 : f i q = a * f i p + (1-a) * f i c := by
        fin_cases i <;> simp [f,ha1,ha2]
      have h4 : 1 - a ≠ 0 := fun h => lq (by rw [h1,h,zero_mul])
      rw [h1,h3]
      simp only [b]
      field_simp
      linear_combination f i p * h2
    intro i
    simp only [t,t2,s,s2]
    rw [← im,sum_image inj,sum_image inj,sum_congr rfl (fun p hp => pt p hp i)]
    constructor
    · rw [sum_sub_distrib,sum_const,cL,← mul_sum]
      simp
    · trans ∑ p ∈ L, (f i c / e l c - b c * (f i p / e m p))^2
      · exact sum_congr rfl (fun p hp => by rw [pt p hp i])
      simp_rw [sub_sq,mul_pow]
      rw [sum_add_distrib,sum_sub_distrib,sum_const,cL,mul_sum,mul_sum]
      congr 1
      congr 1
      · simp
      · exact sum_congr rfl (fun _ _ => by ring)
  have var : ∃ i, 4 * s2 i - s i ^ 2 ≠ 0 := by
    by_contra! zero
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < L.card by omega)
    have same (i) : f i p / e m p = f i q / e m q := by
      have h : ∑ r ∈ L, (4 * (f i r / e m r) - s i)^2 = 0 := by
        simp_rw [sub_sq,mul_pow]
        rw [sum_add_distrib,sum_sub_distrib,sum_const,cL,← mul_sum]
        have : ∑ x ∈ L, 2 * (4 * (f i x / e m x)) * s i = 8 * s i * s i := by
          rw [show 8 * s i * s i = 8 * s i * ∑ x ∈ L, f i x / e m x from rfl,mul_sum]
          exact sum_congr rfl (fun _ _ => by ring)
        rw [this]
        have z := zero i
        simp only [s2] at z
        simp only [nsmul_eq_mul]
        push_cast
        linear_combination 4 * z
      have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
      have a := pow_eq_zero_iff (two_ne_zero) |>.mp (z p hp)
      have b := pow_eq_zero_iff (two_ne_zero) |>.mp (z q hq)
      linarith
    have mp : e m p ≠ 0 := (hL p hp).2
    have mq : e m q ≠ 0 := (hL q hq).2
    have a := same 2
    have a0 := same 0
    have a1 := same 1
    simp only [f,Matrix.cons_val] at a a0 a1
    have eq : e m p = e m q := by field_simp at a; exact a.symm
    rw [eq] at a0 a1
    exact ne (Prod.ext ((div_left_inj' mq).mp a0) ((div_left_inj' mq).mp a1))
  obtain ⟨i,hi⟩ := var
  have sq : ∀ c ∈ U, b c ^ 2 = (4 * t2 i - t i ^ 2) / (4 * s2 i - s i ^ 2) := by
    intro c hc
    obtain ⟨h1,h2⟩ := key c hc i
    rw [eq_div_iff hi,h1,h2]
    ring
  have eqb : ∀ c ∈ U, ∀ d ∈ U, b c = b d → c = d := by
    intro c hc d hd eq
    have same (i) : f i c / e l c = f i d / e l d := by
      have h1 := (key c hc i).1
      have h2 := (key d hd i).1
      rw [eq] at h1
      linarith
    have mp : e l c ≠ 0 := (hU c hc).1
    have mq : e l d ≠ 0 := (hU d hd).1
    have a := same 2
    have a0 := same 0
    have a1 := same 1
    simp only [f,Matrix.cons_val] at a a0 a1
    have eq : e l c = e l d := by field_simp at a; exact a.symm
    rw [eq] at a0 a1
    exact Prod.ext ((div_left_inj' mq).mp a0) ((div_left_inj' mq).mp a1)
  obtain ⟨c,d,g,cd,cg,dg,rfl⟩ := card_eq_three.mp cU
  have hc : c ∈ ({c,d,g} : Finset Point) := by simp
  have hd : d ∈ ({c,d,g} : Finset Point) := by simp
  have hg : g ∈ ({c,d,g} : Finset Point) := by simp
  have h1 := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq c hc).trans (sq d hd).symm)
  have h2 := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq c hc).trans (sq g hg).symm)
  rcases h1 with h1 | h1
  · exact cd (eqb c hc d hd h1)
  rcases h2 with h2 | h2
  · exact cg (eqb c hc g hg h2)
  exact dg (eqb d hd g hg (by linarith))
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
namespace Small
def RLine := {s : Set Point // ∃ u : Equation, proper u ∧ s = {p | through u p}}
instance : Membership Point RLine := ⟨fun l p => p ∈ l.1⟩
def RLine.mk' (u : Equation) (g : proper u) : RLine := ⟨{p | through u p},u,g,rfl⟩
theorem RLine.out (l : RLine) : ∃ u, proper u ∧ ∀ p : Point, p ∈ l ↔ through u p := by
  obtain ⟨s,u,g,rfl⟩ := l
  exact ⟨u,g,fun _ => Iff.rfl⟩
instance : Lin Point RLine where
  eq {p q l m} ne pl ql pm qm := by
    obtain ⟨u,gu,hu⟩ := l.out
    obtain ⟨v,gv,hv⟩ := m.out
    refine Subtype.ext (Set.ext fun z => ⟨fun hz => (hv z).mpr ?_,fun hz => (hu z).mpr ?_⟩)
    · exact through_of_shared gu ne ((hu p).mp pl) ((hu q).mp ql) ((hv p).mp pm) ((hv q).mp qm)
        ((hu z).mp hz)
    · exact through_of_shared gv ne ((hv p).mp pm) ((hv q).mp qm) ((hu p).mp pl) ((hu q).mp ql)
        ((hv z).mp hz)
instance : NoCentres Point RLine where
  no l m L M U hL hM cL cM cU hU := by
    obtain ⟨u,-,hu⟩ := l.out
    obtain ⟨v,-,hv⟩ := m.out
    simp only [hu,hv] at hL hM hU
    refine centres hL hM cL cM cU fun c hc => ?_
    obtain ⟨h1,h2,h3⟩ := hU c hc
    refine ⟨h1,h2,fun p hp => ?_⟩
    obtain ⟨q,hq,k,h⟩ := h3 p hp
    obtain ⟨w,gw,hw⟩ := k.out
    simp only [hw] at h
    exact ⟨q,hq,w,gw,h⟩
theorem of_gc {n : ℕ} {A : Finset Point} (h : IsGC n A) : GN RLine n A := by
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨L,good,cov⟩ := h.2 x hx
  refine ⟨univ.image fun i => RLine.mk' (L i) (good i),card_image_le.trans (by simp),
    fun l hl => ?_,fun y hy ne => ?_⟩
  · obtain ⟨i,-,rfl⟩ := mem_image.mp hl
    exact fun e => (cov x hx).mp ⟨i,e⟩ rfl
  · obtain ⟨i,hi⟩ := (cov y hy).mpr ne
    exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩
theorem line_tr {A S : Finset Point} : IsLine A S ↔ ∃ l : RLine, S = tr A l := by
  constructor
  · rintro ⟨u,g,rfl⟩
    exact ⟨RLine.mk' u g,filter_congr fun _ _ => Iff.rfl⟩
  · rintro ⟨l,rfl⟩
    obtain ⟨u,g,hu⟩ := l.out
    exact ⟨u,g,filter_congr fun p _ => hu p⟩
theorem tr_ne {A : Finset Point} {l m : RLine} (hl : 1 < (tr A l).card) (ne : l ≠ m) :
    tr A l ≠ tr A m := fun e => by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp hl
  exact ne (Lin.eq pq (mem_tr.mp hp).2 (mem_tr.mp hq).2 (mem_tr.mp (e ▸ hp)).2 (mem_tr.mp (e ▸ hq)).2)
theorem three_lines {n : ℕ} (hn : 0 < n) {A : Finset Point} (h : Three RLine n A) :
    ∃ F : Finset (Finset Point), F.card = 3 ∧ ∀ L ∈ F, IsLine A L ∧ L.card = n+1 := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := h
  have big {l : RLine} (h : Big n A l) : 1 < (tr A l).card := by rw [h]; omega
  refine ⟨{tr A a,tr A b,tr A c},card_eq_three.mpr ⟨_,_,_,tr_ne (big ha) ab,tr_ne (big ha) ac,
    tr_ne (big hb) bc,rfl⟩,fun L hL => ?_⟩
  simp only [mem_insert,mem_singleton] at hL
  rcases hL with rfl | rfl | rfl
  · exact ⟨line_tr.mpr ⟨a,rfl⟩,ha⟩
  · exact ⟨line_tr.mpr ⟨b,rfl⟩,hb⟩
  · exact ⟨line_tr.mpr ⟨c,rfl⟩,hc⟩
end Small
theorem gc3_three_maximal {A : Finset Point} (h : IsGC 3 A) :
    ∃ F : Finset (Finset Point), F.card = 3 ∧ ∀ L ∈ F, IsLine A L ∧ L.card = 4 :=
  Small.three_lines (by decide) (Small.three_three (Small.of_gc h))
theorem gc4_three_maximal {A : Finset Point} (h : IsGC 4 A) :
    ∃ F : Finset (Finset Point), F.card = 3 ∧ ∀ L ∈ F, IsLine A L ∧ L.card = 5 :=
  Small.three_lines (by decide) (Small.four_three (Small.of_gc h))
variable {X : Finset Point} {D E : Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem MaxUnion.nonempty {A : Finset Point} (h : IsGC 7 A) {W : Finset (Finset Point)}
    (m : MaxUnion A W) (size : W.card ≤ 7) {t : Finset Point} (ht : t ∈ W) : t.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have c := union_lines_capacity h (W := W.erase ∅) ((card_erase_le).trans size)
    fun t ht => m.1 t (mem_of_mem_erase ht)
  have e : (W.erase ∅).biUnion id = W.biUnion id := by
    ext x
    simp only [mem_biUnion,mem_erase,id]
    exact ⟨fun ⟨t,a,b⟩ => ⟨t,a.2,b⟩,fun ⟨t,a,b⟩ => ⟨t,⟨ne_empty_of_mem b,a⟩,b⟩⟩
  have p := card_pos.mpr ⟨_,ht⟩
  have := m.2
  rw [e,card_erase_of_mem ht] at c
  generalize W.card = w at *
  interval_cases w <;> simp only [tri] at * <;> omega
theorem MaxUnion.gc {A : Finset Point} (h : IsGC 7 A) {W : Finset (Finset Point)}
    (m : MaxUnion A W) (size : W.card ≤ 7) : IsGC (7-W.card) (A \ W.biUnion id) := by
  let e := (equivFinOfCardEq (rfl : W.card = W.card)).symm
  have find (i : Fin W.card) : ∃ u : Equation, proper u ∧ (e i).val = lineSet A u :=
    m.1 _ (e i).property
  choose Q _ eq using find
  have eqW : W.biUnion id = univ.biUnion (fun i => lineSet A (Q i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨L,hL,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨L,hL⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [← eq i,hi]; exact hx⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨_,(e i).property,by rw [← eq i] at hi; exact hi⟩
  have sub : W.biUnion id ⊆ A := biUnion_subset.mpr fun t ht => (m.1 t ht).sub
  have c : (A \ W.biUnion id).card = tri (7-W.card) := by
    have := m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  have key := gc_complement h size Q
    (fun i => by rw [← eq i]; exact m.nonempty h size (e i).property)
    (fun i j ij => e.injective (Subtype.ext (by rw [eq i,eq j]; exact ij)))
    (by unfold offCarriers; rw [← eqW]; exact c)
  unfold offCarriers at key
  rwa [← eqW] at key
theorem MaxUnion.insert_line {A : Finset Point} {W : Finset (Finset Point)} (m : MaxUnion A W)
    (size : W.card ≤ 6) {L : Finset Point} (hL : IsLine (A \ W.biUnion id) L)
    (long : L.card = 8-W.card) :
    ∃ N ∉ W, MaxUnion A (insert N W) := by
  obtain ⟨u,pu,rfl⟩ := hL
  have e : lineSet (A \ W.biUnion id) u = lineSet A u \ W.biUnion id := by
    ext x
    simp only [lineSet,mem_filter,mem_sdiff]
    tauto
  have out : lineSet A u ∉ W := fun k => by
    rw [e,sdiff_eq_empty_iff_subset.mpr (show lineSet A u ⊆ W.biUnion id from
      subset_biUnion_of_mem id k),card_empty] at long
    omega
  refine ⟨_,out,fun t ht => ?_,?_⟩
  · rcases mem_insert.mp ht with rfl | k
    · exact ⟨u,pu,rfl⟩
    · exact m.1 t k
  · have a := card_sdiff_add_card (lineSet A u) (W.biUnion id)
    rw [← e,long] at a
    rw [biUnion_insert,card_insert_of_notMem out]
    have := m.2
    change (lineSet A u ∪ W.biUnion id).card + _ = 36
    rw [← a]
    generalize W.card = w at *
    interval_cases w <;> simp only [tri] at * <;> omega
theorem MaxUnion.five {A : Finset Point} (h : IsGC 7 A) {W : Finset (Finset Point)}
    (m : MaxUnion A W) (low : 3 ≤ W.card) (high : W.card ≤ 5) :
    ∃ E, W ⊆ E ∧ E.card = 5 ∧ MaxUnion A E := by
  have step {V : Finset (Finset Point)} (v : MaxUnion A V) (lo : 3 ≤ V.card) (hi : V.card ≤ 4) :
      ∃ E, V ⊆ E ∧ E.card = V.card+1 ∧ MaxUnion A E := by
    have g := v.gc h (by omega)
    have : ∃ L, IsLine (A \ V.biUnion id) L ∧ L.card = 8-V.card := by
      obtain k | k : V.card = 3 ∨ V.card = 4 := by omega
      · rw [k] at g
        obtain ⟨F,c,f⟩ := gc4_three_maximal g
        obtain ⟨L,hL⟩ := card_pos.mp (by omega : 0 < F.card)
        exact ⟨L,(f L hL).1,by rw [k]; exact (f L hL).2⟩
      · rw [k] at g
        obtain ⟨F,c,f⟩ := gc3_three_maximal g
        obtain ⟨L,hL⟩ := card_pos.mp (by omega : 0 < F.card)
        exact ⟨L,(f L hL).1,by rw [k]; exact (f L hL).2⟩
    obtain ⟨L,hL,long⟩ := this
    obtain ⟨N,out,n⟩ := v.insert_line (by omega) hL long
    exact ⟨_,subset_insert ..,card_insert_of_notMem out,n⟩
  obtain k | k | k : W.card = 3 ∨ W.card = 4 ∨ W.card = 5 := by omega
  · obtain ⟨E,WE,c,e⟩ := step m low (by omega)
    obtain ⟨E',EE,c',e'⟩ := step e (by omega) (by omega)
    exact ⟨E',WE.trans EE,by omega,e'⟩
  · obtain ⟨E,WE,c,e⟩ := step m low (by omega)
    exact ⟨E,WE,by omega,e⟩
  · exact ⟨W,Subset.rfl,k,m⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem line_dvd_zeros {u : Equation} (hu : proper u) {d : ℕ} {F : Curve}
    (dF : F.totalDegree ≤ d) {R : Finset Point} (size : d < R.card) (on : ∀ p ∈ R, through u p)
    (zero : ∀ p ∈ R, valAt p F = 0) : form u ∣ F := by
  obtain ⟨R',sub,size'⟩ := exists_subset_card_eq (show d+1 ≤ R.card from size)
  replace on : ∀ p ∈ R', through u p := fun p hp => on p (sub hp)
  replace zero : ∀ p ∈ R', valAt p F = 0 := fun p hp => zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e := (totalDegree_eq_zero_iff_eq_C (p := F)).mp (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R'.card by omega)
    have z := zero p hp
    rw [e] at z ⊢
    have : coeff 0 F = 0 := by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx : x ∈ R') : CanSep (d+1) R' x := by
    choose! l dl zl nl using fun q (hq : q ≠ x) => line_separates_two hq
    refine ⟨∏ q ∈ R'.erase x, l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a := sum_le_sum (s := R'.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur : Function.Surjective (samples R' (d+1)) := fun g => interpolate_users g fun x _ => sep x x.2
  have rk := LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g : DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj : Function.Injective g := fun a b e => mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) e)
  have dim : finrank ℝ (DSpace d) = finrank ℝ ↥(LinearMap.ker (samples R' (d+1))) := by
    rw [dim_space]
    have e : (d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2) := by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z : ↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) hv).symm⟩
theorem line_points {u : Equation} (hu : proper u) (n : ℕ) :
    ∃ R : Finset Point, R.card = n ∧ ∀ p ∈ R, through u p := by
  let q : ℝ → Point := fun t =>
    (-u.1*u.2.2/(u.1^2+u.2.1^2) + t*u.2.1, -u.2.1*u.2.2/(u.1^2+u.2.1^2) - t*u.1)
  have pos : u.1^2+u.2.1^2 ≠ 0 := by
    rcases hu with h | h <;> positivity
  have inj : Function.Injective q := by
    intro s t e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [q] at a b
    rcases hu with h | h
    · exact mul_right_cancel₀ h (by linarith)
    · exact mul_right_cancel₀ h (by linarith)
  refine ⟨(range n).image fun i : ℕ => q i,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => q i) from
      inj.comp Nat.cast_injective),card_range]
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  simp only [through,q]
  field_simp
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem common_rest {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ}
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty) :
    let U := A.filter fun x => W ⊆ S x
    let D := A \ (W.biUnion id ∪ U)
    (∀ t ∈ W, IsLine A t) ∧ (∀ y ∈ D, ¬ CanSep d D y) ∧
    (∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card + U.card ≤ tri d) ∧
    (W.biUnion id).card + U.card + D.card = 36 := by
  intro U D
  let Z := W.biUnion id
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx : x ∈ U) : x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx : x ∈ U) : W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht : t ∈ W) : IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht : t ∈ W) : IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA : Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx : x ∈ U) : x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed : 7 - W.card = d := by omega
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx : x ∈ U) : CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY : D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY : U ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  refine ⟨lines,fun y hy sep => ?_,fun E ED sep => ?_,?_⟩
  · have rest (z) (hz : z ∈ A \ Z) (nd : z ∉ D) : CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  · have dis : Disjoint E U := disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩ := exists_nonuser c
    have mono {z} (s : CanSep d (A \ Z) z) : CanSep d (E ∪ U) z := by
      obtain ⟨G,a,b,c⟩ := s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  · have dis : Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    change Z.card + U.card + D.card = 36
    omega
theorem peel_dep {D : Finset Point} {d : ℕ} (dep : ∀ y ∈ D, ¬ CanSep (d+1) D y) (v : Equation) :
    ∀ y ∈ D.filter (fun p => ¬ through v p), ¬ CanSep d (D.filter fun p => ¬ through v p) y := by
  rintro y hy ⟨G,dg,yg,zg⟩
  obtain ⟨yD,yv⟩ := mem_filter.mp hy
  refine dep y yD ⟨form v * G,(totalDegree_mul ..).trans (by have := form_degree v; omega),?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero (fun e => yv ((form_through ..).mp e)) yg
  · intro z hz ne
    rw [map_mul]
    by_cases t : through v z
    · rw [(form_through ..).mpr t,zero_mul]
    · rw [zg z (mem_filter.mpr ⟨hz,t⟩) ne,mul_zero]
theorem peel_sep {E T : Finset Point} {d : ℕ} {v : Equation} (off : ∀ y ∈ E, ¬ through v y)
    (on : ∀ y ∈ T, through v y) (sep : ∀ y ∈ E, CanSep d E y) (few : T.card ≤ d+2) :
    ∀ y ∈ E ∪ T, CanSep (d+1) (E ∪ T) y := by
  have a (y) (hy : y ∈ E) : CanSep (d+1) (E ∪ T) y := by
    obtain ⟨G,dg,yg,zg⟩ := sep y hy
    refine ⟨form v * G,(totalDegree_mul ..).trans (by have := form_degree v; omega),?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => off y hy ((form_through ..).mp e)) yg
    · intro z hz ne
      rw [map_mul]
      rcases mem_union.mp hz with t | t
      · rw [zg z t ne,mul_zero]
      · rw [(form_through ..).mpr (on z t),zero_mul]
  intro y hy
  rcases mem_union.mp hy with t | t
  · exact a y t
  refine canSep_of_rest hy (Y := T) (fun z hz nz => a z ((mem_union.mp hz).resolve_right nz)) ?_
  obtain ⟨G,p,q,r⟩ := small_separator (d := d+1) (notMem_erase y T)
    (by rw [card_erase_of_mem t]; omega)
  exact ⟨G,p,q,fun z hz ne => r z (mem_erase.mpr ⟨ne,hz⟩)⟩
theorem fixed_boundary {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {W : Finset (Finset Point)} {d : ℕ} (two : 2 ≤ d)
    (size : W.card + d = 7) (non : (A.filter fun x => W ⊆ S x).Nonempty)
    (big : (A.filter fun x => W ⊆ S x).card + 2*d + 1 = tri d) :
    ∃ E, W ⊆ E ∧ E.card = W.card + 2 ∧ MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id := by
  obtain ⟨lines,dep,indep,count⟩ := common_rest h cov size non
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  change ∀ y ∈ D, ¬ CanSep d D y at dep
  change ∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card + U.card ≤ tri d at indep
  change Z.card + U.card + D.card = 36 at count
  change U.card + 2*d + 1 = tri d at big
  have capW := union_lines_capacity h (by omega : W.card ≤ 7) lines
  rw [show 7-W.card = d by omega] at capW
  change Z.card + tri d ≤ 36 at capW
  obtain ⟨x,hx⟩ := non
  obtain ⟨xa,xW⟩ := mem_filter.mp hx
  obtain ⟨c7,ls,eq⟩ := cov x xa
  obtain ⟨t,ht,three⟩ : ∃ t ∈ S x \ W, 3 ≤ (t ∩ D).card := by
    by_contra! few
    have sub : D ⊆ (S x \ W).biUnion fun t => t ∩ D := by
      intro y hy
      obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
      have : y ∈ (S x).biUnion id := by
        rw [eq]
        exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ hx)),ya⟩
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,fun tW => yn (mem_union_left _
        (mem_biUnion.mpr ⟨t,tW,yt⟩))⟩,mem_inter.mpr ⟨yt,hy⟩⟩
    have a := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht => by
      have := few t ht; omega)
    rw [card_sdiff_of_subset xW,c7,show 7-W.card = d by omega] at a
    omega
  obtain ⟨tS,tW⟩ := mem_sdiff.mp ht
  obtain ⟨v,pv,tv⟩ := ls t tS
  obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
  let D' := D.filter fun p => ¬ through v p
  have onv {p} (hp : p ∈ t) : through v p := by rw [tv] at hp; exact (mem_filter.mp hp).2
  obtain ⟨T,TD,Tc⟩ := exists_subset_card_eq three
  have few (E) (ED : E ⊆ D') (sep : ∀ y ∈ E, CanSep e E y) : E.card ≤ 2*e := by
    have off (y) (hy : y ∈ E) : ¬ through v y := (mem_filter.mp (ED hy)).2
    have on (y) (hy : y ∈ T) : through v y := onv (mem_inter.mp (TD hy)).1
    have s := indep (E ∪ T) (union_subset (ED.trans (filter_subset ..))
      (TD.trans inter_subset_right)) (peel_sep off on sep (by omega))
    rw [card_union_of_disjoint (disjoint_left.mpr fun y a b => off y a (on y b))] at s
    omega
  have tl : IsLine A t := ls t tS
  have step : tri e + (e+2) = tri (e+1) := by
    have a : (e+1+2)*(e+1+1) = (e+2)*(e+1) + 2*(e+2) := by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  have dZ : Disjoint Z D := disjoint_left.mpr fun y a b =>
    (mem_sdiff.mp b).2 (mem_union_left _ a)
  rcases D'.eq_empty_or_nonempty with em | nonD
  · exfalso
    have cap := union_lines_capacity h (W := insert t W)
      (by rw [card_insert_of_notMem tW]; omega) (fun s hs => by
        rcases mem_insert.mp hs with rfl | m
        exacts [tl,lines s m])
    rw [card_insert_of_notMem tW,show 7-(W.card+1) = e by omega] at cap
    have sub : Z ∪ D ⊆ (insert t W).biUnion id := by
      intro y hy
      rw [biUnion_insert]
      rcases mem_union.mp hy with a | a
      · exact mem_union_right _ a
      · refine mem_union_left _ (?_ : y ∈ t)
        rw [tv]
        refine mem_filter.mpr ⟨(mem_sdiff.mp a).1,?_⟩
        by_contra n
        exact notMem_empty y (em ▸ mem_filter.mpr ⟨a,n⟩)
    have := card_le_card sub
    rw [card_union_of_disjoint dZ] at this
    omega
  obtain ⟨w,pw,on,_⟩ := collinear_of_dependent nonD (peel_dep dep v) few
  let N := lineSet A w
  have DA : D ⊆ A := sdiff_subset
  have DN : D' ⊆ N := fun y hy => mem_filter.mpr ⟨DA (mem_filter.mp hy).1,on y hy⟩
  obtain ⟨y,hy⟩ := nonD
  obtain ⟨yD,yv⟩ := mem_filter.mp hy
  have nt : N ∉ insert t W := by
    intro m
    rcases mem_insert.mp m with e | m
    · exact yv (onv (e ▸ DN hy))
    · exact disjoint_left.mp dZ (mem_biUnion.mpr ⟨N,m,DN hy⟩) yD
  have cE : (insert N (insert t W)).card = W.card + 2 := by
    rw [card_insert_of_notMem nt,card_insert_of_notMem tW]
  have lE (s) (hs : s ∈ insert N (insert t W)) : IsLine A s := by
    rcases mem_insert.mp hs with rfl | m
    · exact ⟨w,pw,rfl⟩
    rcases mem_insert.mp m with rfl | m
    exacts [tl,lines s m]
  have cap := union_lines_capacity h (by omega) lE
  have sub : Z ∪ D ⊆ (insert N (insert t W)).biUnion id := by
    intro y hy
    rw [biUnion_insert,biUnion_insert]
    rcases mem_union.mp hy with a | a
    · exact mem_union_right _ (mem_union_right _ a)
    by_cases n : through v y
    · refine mem_union_right _ (mem_union_left _ (?_ : y ∈ t))
      rw [tv]
      exact mem_filter.mpr ⟨DA a,n⟩
    · exact mem_union_left _ (DN (mem_filter.mpr ⟨a,n⟩))
  have low := card_le_card sub
  rw [card_union_of_disjoint dZ] at low
  obtain ⟨f,rfl⟩ : ∃ f, e = f+1 := ⟨e-1,by omega⟩
  have step' : tri f + (f+2) = tri (f+1) := by
    have a : (f+1+2)*(f+1+1) = (f+2)*(f+1) + 2*(f+2) := by ring
    simp only [tri]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  rw [cE,show 7-(W.card+2) = f by omega] at cap
  have m : MaxUnion A (insert N (insert t W)) :=
    ⟨lE,by rw [cE,show 7-(W.card+2) = f by omega]; omega⟩
  have WE : W ⊆ insert N (insert t W) := (subset_insert ..).trans (subset_insert ..)
  refine ⟨_,WE,cE,m,?_⟩
  obtain ⟨c,use⟩ := m.off_users h cov (by omega)
  refine (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) ?_).symm
  rw [c,cE,show 7-(W.card+2) = f by omega]
  change U.card ≤ _
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem pairing_rank {D : Finset Point} {a b : ℕ} (dep : ∀ y ∈ D, ¬ CanSep (a+b) D y) :
    tri a + tri b ≤ D.card + finrank ℝ (I D a) + finrank ℝ (I D b) := by
  let M := LinearMap.range (samples D (a+b))
  let e : ↥D → (↥D → ℝ) := fun y => Pi.single y 1
  have ne (y : ↥D) : M.mkQ (e y) ≠ 0 := by
    intro z
    obtain ⟨G,hG⟩ := (Submodule.Quotient.mk_eq_zero M).mp z
    refine dep y.val y.property ⟨G.val,(mem_restrictTotalDegree _ _ _).mp G.property,?_,?_⟩
    · have := congrFun hG y
      change valAt y.val G.val = _ at this
      rw [this]
      simp [e]
    · intro w hw nw
      have := congrFun hG ⟨w,hw⟩
      change valAt w G.val = _ at this
      rw [this]
      exact Pi.single_eq_of_ne (fun q => nw (congrArg Subtype.val q)) _
  obtain ⟨φ,hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun y => M.mkQ (e y)) ne
  let ψ : (↥D → ℝ) →ₗ[ℝ] ℝ := φ.comp M.mkQ
  let B : (↥D → ℝ) →ₗ[ℝ] Module.Dual ℝ (↥D → ℝ) := (LinearMap.mul ℝ (↥D → ℝ)).compr₂ ψ
  have Bv (f g : ↥D → ℝ) : B f g = ψ (f*g) := rfl
  have inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext y
    have z : B f (e y) = 0 := by rw [hf]; rfl
    have s : f * e y = f y • e y := by
      ext w
      by_cases q : w = y
      · subst q; simp [e]
      · simp [e,q]
    rw [Bv,s,map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (hφ y)
  have sub : (LinearMap.range (samples D a)).map B ≤
      (LinearMap.range (samples D b)).dualAnnihilator := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨q,rfl⟩
    rw [Bv]
    have m : samples D a p * samples D b q ∈ M :=
      ⟨⟨p.val*q.val,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul ..).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp p.property)
        ((mem_restrictTotalDegree _ _ _).mp q.property)))⟩,by
          ext w; exact map_mul (valAt w.val) p.val q.val⟩
    change φ (M.mkQ _) = 0
    rw [show M.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero M).mpr m,map_zero]
  have r := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective B inj _).finrank_eq] at r
  have s := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (samples D b))
  rw [finrank_pi,Fintype.card_coe] at s
  have na := (samples D a).finrank_range_add_finrank_ker
  have nb := (samples D b).finrank_range_add_finrank_ker
  rw [dim_space] at na nb
  change _ + finrank ℝ (I D a) = tri a at na
  change _ + finrank ℝ (I D b) = tri b at nb
  omega
theorem users_single (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :
    (A.filter fun x => {l} ⊆ S x) = users A S l := by
  ext x; simp [users]
theorem line_rest {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (non : (users A S l).Nonempty) :
    let D := A \ (l ∪ users A S l)
    IsLine A l ∧ (∀ y ∈ D, ¬ CanSep 6 D y) ∧
    (∀ E ⊆ D, (∀ y ∈ E, CanSep 6 E y) → E.card + (users A S l).card ≤ 28) ∧
    l.card + (users A S l).card + D.card = 36 := by
  have k := common_rest h cov (W := {l}) (d := 6) (by simp) (by rwa [users_single])
  rw [users_single,singleton_biUnion] at k
  exact ⟨k.1 l (mem_singleton_self l),k.2⟩
theorem ten_users {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (ten : (users A S l).card = 10) :
    ∃ E, l ∈ E ∧ E.card = 4 ∧ MaxUnion A E ∧ users A S l = A \ E.biUnion id := by
  rcases seven_caps h cap cov hl sz ten.ge with ⟨_,_,_,_,_,p⟩ | p | ⟨_,p | ⟨N,ne,co⟩⟩
  · omega
  · omega
  · obtain ⟨_,dep,_,count⟩ := line_rest h cov (l := l) (card_pos.mp (by omega))
    have := pairing_rank (a := 3) (b := 3) dep
    rw [p.1] at this
    simp only [tri] at this
    omega
  · have eq : (A.filter fun x => {l,N} ⊆ S x) = users A S l := by
      ext x
      refine ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 (by simp)⟩,
        fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,fun t ht => ?_⟩⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (mem_filter.mp hx).2
      · rw [mem_singleton.mp ht]; exact co x hx
    have two : ({l,N} : Finset (Finset Point)).card = 2 := card_pair ne.symm
    obtain ⟨E,WE,c,m,off⟩ := fixed_boundary h cov (W := {l,N}) (d := 5) (by omega) (by omega)
      (by rw [eq]; exact card_pos.mp (by omega)) (by rw [eq,ten])
    exact ⟨E,WE (by simp),by omega,m,eq ▸ off⟩
theorem NoUnion.not_ten {A : Finset Point} (none : NoUnion A) (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) : (users A S l).card ≠ 10 := by
  intro ten
  obtain ⟨E,_,c,m,_⟩ := ten_users h cap cov hl sz ten
  exact none E (by omega) (by omega) m
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem private_count {A D : Finset Point} {d : ℕ} (sub : D ⊆ A) (dep : ∀ y ∈ D, ¬ CanSep d D y)
    {G : Finset (Finset Point)} (lines : ∀ t ∈ G, IsLine A t) (few : G.card ≤ d)
    (non : (D \ G.biUnion id).Nonempty) : d + 2 ≤ (D \ G.biUnion id).card + G.card := by
  by_contra! small
  obtain ⟨y,hy⟩ := non
  obtain ⟨yD,yn⟩ := mem_sdiff.mp hy
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have on (t) (ht : t ∈ G) {p : Point} (hp : p ∈ A) : p ∈ t ↔ through (u t) p := by
    conv_lhs => rw [(hu t (lines t ht)).2]
    simp [lineSet,hp]
  obtain ⟨T,dT,yT,zT⟩ := small_separator (d := d-G.card) (notMem_erase y (D \ G.biUnion id))
    (by rw [card_erase_of_mem hy]; omega)
  refine dep y yD ⟨(∏ t ∈ G, form (u t)) * T,?_,?_,?_⟩
  · have b : (∏ t ∈ G, form (u t)).totalDegree ≤ G.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := G) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans (by omega)
  · rw [map_mul,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun t ht e => yn ?_) yT
    exact mem_biUnion.mpr ⟨t,ht,(on t ht (sub yD)).mpr ((form_through ..).mp e)⟩
  · intro z hz ne
    rw [map_mul]
    by_cases m : z ∈ G.biUnion id
    · obtain ⟨t,ht,zt⟩ := mem_biUnion.mp m
      rw [map_prod,prod_eq_zero ht ((form_through ..).mpr ((on t ht (sub hz)).mp zt)),zero_mul]
    · rw [zT z (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hz,m⟩⟩),mul_zero]
theorem least_cover {D : Finset Point} {F : Finset (Finset Point)} (cover : D ⊆ F.biUnion id) :
    ∃ G ⊆ F, D ⊆ G.biUnion id ∧ ∀ t ∈ G, (D \ (G.erase t).biUnion id).Nonempty := by
  obtain ⟨G,hG,least⟩ := exists_min_image (F.powerset.filter fun G => D ⊆ G.biUnion id) card
    ⟨F,mem_filter.mpr ⟨mem_powerset_self F,cover⟩⟩
  obtain ⟨GF,GD⟩ := mem_filter.mp hG
  rw [mem_powerset] at GF
  refine ⟨G,GF,GD,fun t ht => ?_⟩
  by_contra em
  rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
  have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset t G).trans GF),em⟩)
  rw [card_erase_of_mem ht] at this
  have := card_pos.mpr ⟨t,ht⟩
  omega
theorem private_sum {D : Finset Point} {G : Finset (Finset Point)} {c : ℕ}
    (cover : D ⊆ G.biUnion id) (big : ∀ t ∈ G, c ≤ (D \ (G.erase t).biUnion id).card) :
    G.card*c ≤ D.card ∧ (G.card*c = D.card → ∀ t ∈ G, (t ∩ D).card = c) := by
  let P := fun t => D \ (G.erase t).biUnion id
  have PD (t) : P t ⊆ D := sdiff_subset
  have own {t y} (ht : t ∈ G) (hy : y ∈ P t) {s} (hs : s ∈ G) (ys : y ∈ s) : s = t := by
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,ys⟩)
  have Pt {t} (ht : t ∈ G) : P t ⊆ t := fun y hy => by
    obtain ⟨s,hs,ys⟩ := mem_biUnion.mp (cover (PD t hy))
    exact own ht hy hs ys ▸ ys
  have dis : (G : Set (Finset Point)).PairwiseDisjoint P := fun s hs t ht ne =>
    disjoint_left.mpr fun y a b => ne (own ht b hs (Pt hs a))
  have sum := card_biUnion dis
  have sub : G.biUnion P ⊆ D := biUnion_subset.mpr fun t _ => PD t
  have le := card_le_card sub
  have low := sum_le_sum big
  rw [sum_const,smul_eq_mul] at low
  change _ ≤ ∑ t ∈ G, (P t).card at low
  refine ⟨by omega,fun eq t ht => ?_⟩
  have all := eq_of_subset_of_card_le sub (by omega)
  have e : t ∩ D = P t := by
    ext y
    refine ⟨fun hy => ?_,fun hy => mem_inter.mpr ⟨Pt ht hy,PD t hy⟩⟩
    obtain ⟨yt,yD⟩ := mem_inter.mp hy
    rw [← all] at yD
    obtain ⟨s,hs,ys⟩ := mem_biUnion.mp yD
    exact own hs ys ht yt ▸ ys
  rw [e]
  refine le_antisymm ?_ (big t ht)
  by_contra! gt
  have := sum_lt_sum big ⟨t,ht,gt⟩
  rw [sum_const,smul_eq_mul] at this
  change _ < ∑ t ∈ G, (P t).card at this
  omega
theorem cover_rest {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {x : Point} (hx : x ∈ users A S l) :
    (∀ t ∈ (S x).erase l, IsLine A t) ∧ ((S x).erase l).card = 6 ∧
      A \ (l ∪ users A S l) ⊆ ((S x).erase l).biUnion id := by
  obtain ⟨xa,xl⟩ := mem_filter.mp hx
  obtain ⟨c,lines,eq⟩ := cov x xa
  refine ⟨fun t ht => lines t (mem_of_mem_erase ht),by rw [card_erase_of_mem xl,c],fun y hy => ?_⟩
  obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
  have : y ∈ (S x).biUnion id := by
    rw [eq]; exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ hx)),ya⟩
  obtain ⟨t,ht,yt⟩ := mem_biUnion.mp this
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yn (mem_union_left _ (e ▸ yt)),ht⟩,yt⟩
theorem eleven_cover {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (sz : l.card = 7) (used : (users A S l).card = 11) {x : Point}
    (hx : x ∈ users A S l) :
    let D := A \ (l ∪ users A S l)
    (∀ t ∈ S x, t ≠ l → (t ∩ D).card = 3) ∨
    ∃ F ⊆ (S x).erase l, F.card = 3 ∧ D ⊆ F.biUnion id ∧ ∀ t ∈ F, (t ∩ D).card = 6 := by
  intro D
  obtain ⟨_,dep,_,count⟩ := line_rest h cov (l := l) ⟨x,hx⟩
  have cD : D.card = 18 := by change _ + _ + D.card = 36 at count; omega
  obtain ⟨lines,six,cover⟩ := cover_rest cov hx
  obtain ⟨G,sub,GD,non⟩ := least_cover cover
  have le := card_le_card sub
  have lG (t) (ht : t ∈ G) := lines t (sub ht)
  have big (t) (ht : t ∈ G) : 9 - G.card ≤ (D \ (G.erase t).biUnion id).card := by
    have p := card_pos.mpr ⟨t,ht⟩
    have := private_count (A := A) sdiff_subset dep (G := G.erase t)
      (fun s hs => lG s (mem_of_mem_erase hs)) (by rw [card_erase_of_mem ht]; omega) (non t ht)
    rw [card_erase_of_mem ht] at this
    change _ ≤ (D \ _).card + _ at this
    omega
  obtain ⟨a,b⟩ := private_sum GD big
  have up := (card_le_card GD).trans (card_biUnion_le.trans
    (sum_le_sum fun t ht => (lG t ht).le cap))
  rw [sum_const,smul_eq_mul] at up
  rw [six] at le
  rw [cD] at a b up
  have : G.card = 3 ∨ G.card = 6 := by
    generalize G.card = g at *
    interval_cases g <;> omega
  rcases this with g | g
  · rw [g] at b
    exact Or.inr ⟨G,sub,g,GD,b rfl⟩
  · rw [g] at b
    have e := eq_of_subset_of_card_le sub (by omega)
    exact Or.inl fun t ht ne => b rfl t (e ▸ mem_erase.mpr ⟨ne,ht⟩)
theorem eleven_split {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {l : Finset Point} (sz : l.card = 7) (used : (users A S l).card = 11) :
    let D := A \ (l ∪ users A S l)
    ∃ K ⊆ users A S l,
      (K.card ≤ 3 ∨ ∃ E, l ∈ E ∧ 4 ≤ E.card ∧ E.card ≤ 5 ∧ MaxUnion A E) ∧
      (∀ x ∈ users A S l, x ∉ K → ∀ t ∈ S x, t ≠ l → (t ∩ D).card = 3) ∧
      (K.Nonempty → ∃ F : Finset (Finset Point), F.card = 3 ∧ l ∉ F ∧ D ⊆ F.biUnion id ∧
        (∀ t ∈ F, (t ∩ D).card = 6) ∧ ∀ x ∈ K, insert l F ⊆ S x) := by
  intro D
  let K := (users A S l).filter fun x => ¬ ∀ t ∈ S x, t ≠ l → (t ∩ D).card = 3
  have pick (x) (hx : x ∈ K) : ∃ F ⊆ (S x).erase l, F.card = 3 ∧ D ⊆ F.biUnion id ∧
      ∀ t ∈ F, (t ∩ D).card = 6 :=
    (eleven_cover h cap cov sz used (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  have good (x) (hx : x ∈ users A S l) (nx : x ∉ K) :
      ∀ t ∈ S x, t ≠ l → (t ∩ D).card = 3 := by
    by_contra n
    exact nx (mem_filter.mpr ⟨hx,n⟩)
  rcases K.eq_empty_or_nonempty with e | ⟨x₀,h₀⟩
  · exact ⟨K,filter_subset ..,by simp [e],good,fun n => by simp [e] at n⟩
  obtain ⟨F,Fs,F3,FD,F6⟩ := pick x₀ h₀
  have ua {x} (hx : x ∈ K) := (mem_filter.mp (mem_filter.mp hx).1).1
  have lines {x} (hx : x ∈ K) (t) (ht : t ∈ (S x).erase l) : IsLine A t :=
    (cov x (ua hx)).2.1 t (mem_of_mem_erase ht)
  have same (x) (hx : x ∈ K) : F ⊆ S x := by
    obtain ⟨G,Gs,G3,GD,G6⟩ := pick x hx
    have GF : G ⊆ F := by
      intro g hg
      by_contra nF
      have s : g ∩ D ⊆ F.biUnion fun f => g ∩ f := by
        intro y hy
        obtain ⟨yg,yD⟩ := mem_inter.mp hy
        obtain ⟨f,hf,yf⟩ := mem_biUnion.mp (FD yD)
        exact mem_biUnion.mpr ⟨f,hf,mem_inter.mpr ⟨yg,yf⟩⟩
      have := (card_le_card s).trans (card_biUnion_le_card_mul _ _ 1 fun f hf =>
        (lines hx g (Gs hg)).overlap (lines h₀ f (Fs hf)) (fun e => nF (e ▸ hf)))
      rw [G6 g hg,F3] at this
      omega
    rw [← eq_of_subset_of_card_le GF (by omega)]
    exact Gs.trans (erase_subset ..)
  have lF : l ∉ F := fun m => (mem_erase.mp (Fs m)).1 rfl
  have co (x) (hx : x ∈ K) : insert l F ⊆ S x :=
    insert_subset (mem_filter.mp (mem_filter.mp hx).1).2 (same x hx)
  refine ⟨K,filter_subset ..,?_,good,fun _ => ⟨F,F3,lF,FD,F6,co⟩⟩
  have four : (insert l F).card = 4 := by rw [card_insert_of_notMem lF,F3]
  have le : K.card ≤ (A.filter fun x => insert l F ⊆ S x).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨ua hx,co x hx⟩
  by_contra! n
  obtain ⟨E,WE,c,m,_⟩ := fixed_union h cov (W := insert l F) (by omega) (card_pos.mp (by omega))
    (by rw [four]; simp only [tri]; omega)
  exact n.2 E (WE (mem_insert_self ..)) (by have := card_le_card WE; omega) (by omega) m
theorem short_use {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} {x : Point} (hx : x ∈ A) (hl : l ∈ S x)
    (small : l.card ≤ 2) :
    MaxUnion A ((S x).erase l) ∧ x ∈ A \ ((S x).erase l).biUnion id ∧
      (A \ ((S x).erase l).biUnion id).card = 3 ∧
      ∀ y ∈ A \ ((S x).erase l).biUnion id, (S x).erase l ⊆ S y := by
  obtain ⟨c,lines,eq⟩ := cov x hx
  have six : ((S x).erase l).card = 6 := by rw [card_erase_of_mem hl,c]
  have ls : ∀ t ∈ (S x).erase l, IsLine A t := fun t ht => lines t (mem_of_mem_erase ht)
  have cap := union_lines_capacity h (by omega) ls
  have e : l ∪ ((S x).erase l).biUnion id = A.erase x := by
    rw [← eq]
    conv_rhs => rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have a := card_union_le l (((S x).erase l).biUnion id)
  rw [e,card_erase_of_mem hx,h.1] at a
  rw [six] at cap
  simp only [tri] at cap
  have m : MaxUnion A ((S x).erase l) := ⟨ls,by rw [six]; simp only [tri]; omega⟩
  obtain ⟨p,q⟩ := m.off_users h cov (by omega)
  rw [six] at p
  refine ⟨m,mem_sdiff.mpr ⟨hx,fun b => ?_⟩,p,q⟩
  have : x ∈ A.erase x := by rw [← e]; exact mem_union_right _ b
  exact notMem_erase _ _ this
theorem seven_hits_triad {A : Finset Point} {W : Finset (Finset Point)} (m : MaxUnion A W)
    (six : W.card = 6) {l : Finset Point} (hl : IsLine A l) (sz : l.card = 7) (out : l ∉ W) :
    (l ∩ (A \ W.biUnion id)).Nonempty := by
  by_contra em
  rw [not_nonempty_iff_eq_empty] at em
  have sub : l ⊆ W.biUnion fun t => t ∩ l := by
    intro y hy
    by_contra n
    have : y ∈ l ∩ (A \ W.biUnion id) := mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hl.sub hy,fun b => by
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp b
      exact n (mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yt,hy⟩⟩)⟩⟩
    rw [em] at this
    exact notMem_empty _ this
  have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    (m.1 t ht).overlap hl (fun e => out (e ▸ ht)))
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Free (A : Finset Point) (l : Finset Point) : Prop :=
  ∀ W : Finset (Finset Point), l ∈ W → 3 ≤ W.card → W.card ≤ 5 → ¬ MaxUnion A W
theorem NoUnion.free {A : Finset Point} (none : NoUnion A) (l : Finset Point) : Free A l :=
  fun W _ => none W
theorem Free.common {A l : Finset Point} (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (W : Finset (Finset Point)) (lW : l ∈ W) :
    (2 ≤ W.card → (A.filter fun x => W ⊆ S x).card ≤ 9) ∧
    (3 ≤ W.card → (A.filter fun x => W ⊆ S x).card ≤ 5) ∧
    (4 ≤ W.card → (A.filter fun x => W ⊆ S x).card ≤ 3) := by
  have key (V : Finset (Finset Point)) (lV : l ∈ V) (lo : 2 ≤ V.card) (hi : V.card ≤ 4) :
      (A.filter fun x => V ⊆ S x).card + 2*(7-V.card) + 1 ≤ tri (7-V.card) ∧
      (V.card ≤ 3 → (A.filter fun x => V ⊆ S x).card + 2*(7-V.card) + 1 ≠ tri (7-V.card)) := by
    have t : 0 + 2*(7-V.card) + 1 < tri (7-V.card) := by
      generalize V.card = k at *
      interval_cases k <;> decide
    constructor
    · by_contra! big
      have non : (A.filter fun x => V ⊆ S x).Nonempty := card_pos.mp (by omega)
      obtain ⟨E,VE,c,m,_⟩ := fixed_union h cov (by omega) non (by omega)
      by_cases two : E.card = 2
      · have := m.2
        have b := (card_biUnion_le (s := E) (t := id)).trans
          (sum_le_sum fun t ht => (m.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,two] at b
        rw [two] at this
        simp only [tri] at this
        omega
      · exact none E (VE lV) (by have := card_le_card VE; omega) (by omega) m
    · intro three eq
      have non : (A.filter fun x => V ⊆ S x).Nonempty := card_pos.mp (by omega)
      obtain ⟨E,VE,c,m,_⟩ := fixed_boundary h cov (d := 7-V.card) (by omega) (by omega) non eq
      exact none E (VE lV) (by omega) (by omega) m
  have pass (k : ℕ) (hk : k ≤ W.card) (k1 : 1 ≤ k) : ∃ V, l ∈ V ∧ V.card = k ∧
      (A.filter fun x => W ⊆ S x).card ≤ (A.filter fun x => V ⊆ S x).card := by
    obtain ⟨V,lV,VW,c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr lW)
      (by rwa [card_singleton]) hk
    exact ⟨V,singleton_subset_iff.mp lV,c,card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1,VW.trans (mem_filter.mp hx).2⟩⟩
  refine ⟨fun k => ?_,fun k => ?_,fun k => ?_⟩
  all_goals
    obtain ⟨V,lV,c,le⟩ := pass _ k (by decide)
    obtain ⟨a,b⟩ := key V lV (by omega) (by omega)
    rw [c] at a b
    simp only [tri] at a b
    omega
theorem triad_meet {A : Finset Point} {W V : Finset (Finset Point)}
    (none : (W ∩ V).card = 5 → ¬ MaxUnion A (W ∩ V)) (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (w : MaxUnion A W) (v : MaxUnion A V) (w6 : W.card = 6)
    (v6 : V.card = 6) {x : Point} (xW : x ∈ A \ W.biUnion id) (xV : x ∈ A \ V.biUnion id) :
    W = V := by
  by_contra ne
  have xa := (mem_sdiff.mp xW).1
  have wS := (w.off_users h cov (by omega)).2 x xW
  have vS := (v.off_users h cov (by omega)).2 x xV
  obtain ⟨c,_,eq⟩ := cov x xa
  have lt : W.card < (W ∪ V).card := by
    refine card_lt_card (ssubset_of_subset_of_ne subset_union_left fun e => ne ?_)
    exact (eq_of_subset_of_card_le (e ▸ subset_union_right) (by omega)).symm
  have all : W ∪ V = S x := eq_of_subset_of_card_le (union_subset wS vS) (by omega)
  have five : (W ∩ V).card = 5 := by
    have := card_union_add_card_inter W V
    rw [all] at this
    omega
  obtain ⟨t,ht⟩ : ∃ t, W \ V = {t} := card_eq_one.mp (by
    have := card_sdiff_add_card_inter W V; omega)
  obtain ⟨s,hs⟩ : ∃ s, V \ W = {s} := card_eq_one.mp (by
    have := card_sdiff_add_card_inter V W; rw [inter_comm] at this; omega)
  let B := (W ∩ V).biUnion id
  have eW : W.biUnion id = B ∪ (t \ B) := by
    rw [union_sdiff_self_eq_union]
    conv_lhs => rw [← sdiff_union_inter W V,ht]
    rw [union_biUnion,singleton_biUnion,union_comm]; rfl
  have eV : V.biUnion id = B ∪ (s \ B) := by
    rw [union_sdiff_self_eq_union]
    conv_lhs => rw [← sdiff_union_inter V W,hs,inter_comm]
    rw [union_biUnion,singleton_biUnion,union_comm]; rfl
  have tW : t ∈ W \ V := ht ▸ mem_singleton_self t
  have sV : s ∈ V \ W := hs ▸ mem_singleton_self s
  have one := (w.1 t (mem_sdiff.mp tW).1).overlap (v.1 s (mem_sdiff.mp sV).1)
    (fun e => (mem_sdiff.mp sV).2 (e ▸ (mem_sdiff.mp tW).1))
  have a := w.2
  have b := v.2
  rw [w6,eW,card_union_of_disjoint disjoint_sdiff] at a
  rw [v6,eV,card_union_of_disjoint disjoint_sdiff] at b
  have tot : (B ∪ ((t \ B) ∪ (s \ B))).card = 35 := by
    have : B ∪ ((t \ B) ∪ (s \ B)) = A.erase x := by
      rw [← eq,← all,union_biUnion,eW,eV]
      ext y; simp only [mem_union]; tauto
    rw [this,card_erase_of_mem xa,h.1]
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨disjoint_sdiff,disjoint_sdiff⟩)] at tot
  have k := card_union_add_card_inter (t \ B) (s \ B)
  have le : ((t \ B) ∩ (s \ B)).card ≤ 1 :=
    (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans one
  have ls : ∀ q ∈ W ∩ V, IsLine A q := fun q hq => w.1 q (mem_inter.mp hq).1
  have cap := union_lines_capacity h (by omega) ls
  rw [five] at cap
  change B.card + _ ≤ 36 at cap
  simp only [tri] at a b cap
  refine none five ⟨ls,?_⟩
  rw [five]
  change B.card + _ = 36
  simp only [tri]
  omega
theorem triad_unique {A : Finset Point} (none : NoUnion A) (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {W V : Finset (Finset Point)} (w : MaxUnion A W) (v : MaxUnion A V) (w6 : W.card = 6)
    (v6 : V.card = 6) {x : Point} (xW : x ∈ A \ W.biUnion id) (xV : x ∈ A \ V.biUnion id) :
    W = V := triad_meet (fun c => none _ (by omega) (by omega)) h cov w v w6 v6 xW xV
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem cubic_pencil {A J : Finset Point} {T : Finset (Finset Point)} {F G : Curve}
    (lines : ∀ t ∈ T, IsLine A t) (dF : F.totalDegree ≤ 3) (dG : G.totalDegree ≤ 3)
    (zF : ∀ p ∈ J, valAt p F = 0) (zG : ∀ p ∈ J, valAt p G = 0)
    (ind : ∀ a b : ℝ, C a * F + C b * G = 0 → a = 0 ∧ b = 0) (JA : J ⊆ A)
    (cover : J ⊆ T.biUnion id) (dis : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ p ∈ J, p ∈ s → p ∉ t)
    (three : ∀ t ∈ T, (t ∩ J).card ≤ 3) (five : T.card ≤ 5) {s t : Finset Point} (hs : s ∈ T)
    (ht : t ∈ T) (ne : s ≠ t) (s3 : (s ∩ J).card = 3) (t3 : (t ∩ J).card = 3) : J.card ≤ 9 := by
  obtain ⟨u,hu⟩ := eqs_exist A
  obtain ⟨R,Rc,Ru⟩ := line_points (hu s (lines s hs)).1 4
  obtain ⟨r,rR,rJ⟩ := exists_mem_notMem_of_card_lt_card (show (s ∩ J).card < R.card by omega)
  obtain ⟨a,b,nz,zr⟩ : ∃ a b : ℝ, ¬ (a = 0 ∧ b = 0) ∧ a * valAt r F + b * valAt r G = 0 := by
    by_cases e : valAt r F = 0
    · exact ⟨1,0,by simp,by rw [e]; ring⟩
    · exact ⟨valAt r G,-valAt r F,fun h => e (neg_eq_zero.mp h.2),by ring⟩
  let H := C a * F + C b * G
  have Hn : H ≠ 0 := fun e => nz (ind a b e)
  have vC (p : Point) (c : ℝ) : valAt p (C c) = c := by simp [valAt]
  have Hv (p : Point) : valAt p H = a * valAt p F + b * valAt p G := by
    simp only [H,map_add,map_mul,vC]
  have HJ (p) (hp : p ∈ J) : valAt p H = 0 := by rw [Hv,zF p hp,zG p hp]; ring
  have dH : H.totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    all_goals refine (totalDegree_mul _ _).trans ?_
    all_goals rw [totalDegree_C]
    all_goals omega
  have on {k} (hk : k ∈ T) {p} (hp : p ∈ J) : valAt p (form (u k)) = 0 ↔ p ∈ k :=
    hu.mem (lines k hk) (JA hp)
  have peel {k} (hk : k ∈ T) {P : Curve} (Pn : P ≠ 0) {d : ℕ} (dP : P.totalDegree ≤ d+1)
      (dv : form (u k) ∣ P) : ∃ Q : Curve, P = form (u k) * Q ∧ Q ≠ 0 ∧ Q.totalDegree ≤ d := by
    obtain ⟨Q,rfl⟩ := dv
    have Qn : Q ≠ 0 := right_ne_zero_of_mul Pn
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul Pn) Qn,
      form_deg (hu k (lines k hk)).1] at dP
    exact ⟨Q,rfl,Qn,by omega⟩
  obtain ⟨P,eP,Pn,dP⟩ := peel hs Hn dH (line_dvd_zeros (hu s (lines s hs)).1 dH
    (R := insert r (s ∩ J)) (by rw [card_insert_of_notMem rJ]; omega) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact Ru _ rR
      · obtain ⟨ps,pJ⟩ := mem_inter.mp hp
        exact (form_through ..).mp ((on hs pJ).mpr ps)) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · rw [Hv]; exact zr
      · exact HJ p (mem_inter.mp hp).2))
  have PJ (p) (hp : p ∈ J) (ps : p ∉ s) : valAt p P = 0 := by
    have := HJ p hp
    rw [eP,map_mul] at this
    exact (mul_eq_zero.mp this).resolve_left fun e => ps ((on hs hp).mp e)
  obtain ⟨Q,eQ,Qn,dQ⟩ := peel ht Pn dP (line_dvd_zeros (hu t (lines t ht)).1 dP
    (R := t ∩ J) (by omega) (fun p hp => by
      obtain ⟨pt,pJ⟩ := mem_inter.mp hp
      exact (form_through ..).mp ((on ht pJ).mpr pt)) (fun p hp => by
      obtain ⟨pt,pJ⟩ := mem_inter.mp hp
      exact PJ p pJ (dis t ht s hs ne.symm p pJ pt)))
  obtain ⟨w,rfl⟩ := linear_form dQ
  let K := (J \ s) \ t
  have KJ : K ⊆ J := sdiff_subset.trans sdiff_subset
  have Kw (p) (hp : p ∈ K) : through w p := by
    obtain ⟨q,pt⟩ := mem_sdiff.mp hp
    obtain ⟨pJ,ps⟩ := mem_sdiff.mp q
    have := PJ p pJ ps
    rw [eQ,map_mul] at this
    exact (form_through ..).mp ((mul_eq_zero.mp this).resolve_left fun e => pt ((on ht pJ).mp e))
  have cK : J.card ≤ K.card + 6 := by
    have x := card_sdiff_add_card_inter J s
    have y := card_sdiff_add_card_inter (J \ s) t
    have z : ((J \ s) ∩ t).card ≤ 3 :=
      (card_le_card (fun p hp => mem_inter.mpr ⟨(mem_inter.mp hp).2,
        (mem_sdiff.mp (mem_inter.mp hp).1).1⟩)).trans t3.le
    rw [inter_comm,s3] at x
    change K.card + _ = _ at y
    omega
  suffices K.card ≤ 3 by omega
  rcases K.eq_empty_or_nonempty with e | ⟨k,hk⟩
  · simp [e]
  have pw : proper w := by
    by_contra no
    simp only [proper,not_or,not_not] at no
    have z := Kw k hk
    simp only [through,no.1,no.2,zero_mul,zero_add] at z
    exact Qn (by simp [form,no.1,no.2,z])
  let N := lineSet A w
  have KN : K ⊆ N := fun p hp => mem_filter.mpr ⟨JA (KJ hp),Kw p hp⟩
  by_cases NT : N ∈ T
  · exact (card_le_card fun p hp => mem_inter.mpr ⟨KN hp,KJ hp⟩).trans (three N NT)
  have sub : K ⊆ ((T.erase s).erase t).biUnion fun q => N ∩ q := by
    intro p hp
    obtain ⟨q,hq,pq⟩ := mem_biUnion.mp (cover (KJ hp))
    obtain ⟨a,pt⟩ := mem_sdiff.mp hp
    exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨fun e => pt (e ▸ pq),mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp a).2 (e ▸ pq),hq⟩⟩,mem_inter.mpr ⟨KN hp,pq⟩⟩
  have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun q hq => by
    have qT := mem_of_mem_erase (mem_of_mem_erase hq)
    exact IsLine.overlap ⟨w,pw,rfl⟩ (lines q qT) (fun e => NT (e ▸ qT)))
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,ht⟩),card_erase_of_mem hs] at this
  omega
theorem eleven_cubic {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l : Finset Point} (sz : l.card = 7)
    (used : (users A S l).card = 11) : (A \ (l ∪ users A S l)).card = 18 ∧
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ p ∈ A \ (l ∪ users A S l), valAt p F = 0 := by
  obtain ⟨_,dep,_,count⟩ := line_rest h cov (l := l) (card_pos.mp (by omega))
  have r := pairing_rank (a := 3) (b := 3) dep
  simp only [tri] at r
  have c : (A \ (l ∪ users A S l)).card = 18 := by omega
  have : Nontrivial ↥(I (A \ (l ∪ users A S l)) 3) := (finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨f,hf⟩ := exists_ne (0 : ↥(I (A \ (l ∪ users A S l)) 3))
  exact ⟨c,f.val.val,fun z => hf (Subtype.ext (Subtype.ext z)),deg_mem f.val,mem_I.mp f.2⟩
theorem eleven_pair {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l m : Finset Point} (ne : l ≠ m) (l7 : l.card = 7)
    (m7 : m.card = 7) (ul : (users A S l).card = 11) (um : (users A S m).card = 11) {x : Point}
    (xl : x ∈ users A S l) (xm : x ∈ users A S m)
    (ol : ∀ t ∈ S x, t ≠ l → (t ∩ (A \ (l ∪ users A S l))).card = 3)
    (om : ∀ t ∈ S x, t ≠ m → (t ∩ (A \ (m ∪ users A S m))).card = 3) :
    let J := (A \ (l ∪ users A S l)) ∩ (A \ (m ∪ users A S m))
    J.card ≤ 11 ∧ ((∃ s ∈ S x, ∃ t ∈ S x, s ≠ t ∧ s.card = 3 ∧ t.card = 3) → J.card ≤ 9) := by
  intro J
  obtain ⟨xa,lS⟩ := mem_filter.mp xl
  have mS := (mem_filter.mp xm).2
  obtain ⟨c7,lines,_⟩ := cov x xa
  obtain ⟨cl,F,Fn,dF,zF⟩ := eleven_cubic h cov l7 ul
  obtain ⟨cm,G,Gn,dG,zG⟩ := eleven_cubic h cov m7 um
  obtain ⟨_,l6,coverl⟩ := cover_rest cov xl
  have dis (s) (hs : s ∈ (S x).erase l) (t) (ht : t ∈ (S x).erase l) (st : s ≠ t) (p)
      (hp : p ∈ A \ (l ∪ users A S l)) (ps : p ∈ s) : p ∉ t := by
    intro pt
    have sub : A \ (l ∪ users A S l) ⊆ (((S x).erase l).erase s).biUnion
        (fun k => k ∩ (A \ (l ∪ users A S l))) ∪ (s ∩ (A \ (l ∪ users A S l))).erase p := by
      intro q hq
      obtain ⟨k,hk,qk⟩ := mem_biUnion.mp (coverl hq)
      by_cases e : k = s
      · by_cases qp : q = p
        · exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨st.symm,ht⟩,
            mem_inter.mpr ⟨qp ▸ pt,hq⟩⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨qp,mem_inter.mpr ⟨e ▸ qk,hq⟩⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨e,hk⟩,mem_inter.mpr ⟨qk,hq⟩⟩)
    have a := (card_le_card sub).trans (card_union_le _ _)
    have b := card_biUnion_le_card_mul (((S x).erase l).erase s)
      (fun k => k ∩ (A \ (l ∪ users A S l))) 3 fun k hk => by
        obtain ⟨kl,kS⟩ := mem_erase.mp (mem_of_mem_erase hk)
        exact (ol k kS kl).le
    rw [card_erase_of_mem hs,l6] at b
    obtain ⟨sl,sS⟩ := mem_erase.mp hs
    rw [cl,card_erase_of_mem (mem_inter.mpr ⟨ps,hp⟩),ol s sS sl] at a
    omega
  have ind (a b : ℝ) (e : C a * F + C b * G = 0) : a = 0 ∧ b = 0 := by
    have vC (p : Point) (c : ℝ) : valAt p (C c) = c := by simp [valAt]
    have v (p : Point) : a * valAt p F + b * valAt p G = 0 := by
      have := congrArg (valAt p) e
      simpa only [map_add,map_mul,vC,map_zero] using this
    by_cases a0 : a = 0
    · refine ⟨a0,?_⟩
      rw [a0,C_0,zero_mul,zero_add] at e
      exact C_eq_zero.mp ((mul_eq_zero.mp e).resolve_right Gn)
    exfalso
    have zF' (p) (hp : p ∈ A \ (m ∪ users A S m)) : valAt p F = 0 := by
      have := v p
      rw [zG p hp,mul_zero,add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left a0
    let Z := A.filter fun p => valAt p F = 0
    have sub : (A \ (l ∪ users A S l)) ∪ (l ∩ (A \ (m ∪ users A S m))) ⊆ Z := by
      intro p hp
      rcases mem_union.mp hp with q | q
      · exact mem_filter.mpr ⟨(mem_sdiff.mp q).1,zF p q⟩
      · have q := (mem_inter.mp q).2
        exact mem_filter.mpr ⟨(mem_sdiff.mp q).1,zF' p q⟩
    have cs : ((A \ (l ∪ users A S l)) ∪ (l ∩ (A \ (m ∪ users A S m)))).card = 21 := by
      rw [card_union_of_disjoint (disjoint_left.mpr fun p a b =>
        (mem_sdiff.mp a).2 (mem_union_left _ (mem_inter.mp b).1)),cl,om l lS ne]
    let N := A.filter fun p => valAt p F ≠ 0
    have part : Z.card + N.card = 36 :=
      (card_filter_add_card_filter_not (s := A) (fun p => valAt p F = 0)).trans h.1
    have low : 15 ≤ N.card := off_curve h (by decide : 3 ≤ 7) Fn dF
    have big := card_le_card sub
    have Fx : valAt x F ≠ 0 := by
      intro z
      have k : _ ≤ Z.card := card_le_card (insert_subset (mem_filter.mpr ⟨xa,z⟩ : x ∈ Z) sub)
      rw [card_insert_of_notMem (fun q => ?_)] at k
      · omega
      rcases mem_union.mp q with q | q
      · exact (mem_sdiff.mp q).2 (mem_union_right _ xl)
      · exact (mem_sdiff.mp (mem_inter.mp q).2).2 (mem_union_right _ xm)
    obtain ⟨u,hu⟩ := eqs_exist A
    have dv : F ∣ lp u (S x) := tight_dvd (n := 7) (d := 4) (e := 3)
      (Y := N) h Fn dF (by decide)
      (fun p hp no => by by_contra q; exact no (mem_filter.mpr ⟨hp,q⟩)) (by change N.card = 15; have big' : _ ≤ Z.card := big; omega)
      (cover_product cov hu xa).1 (fun p hp no => ((cover_product cov hu xa).2 p hp).mpr
        fun q => no (mem_filter.mpr ⟨hp,q ▸ Fx⟩))
    obtain ⟨K,KS,Kc,Kz,_⟩ := hu.split lines dv
    have sub' : A \ (l ∪ users A S l) ⊆ K.biUnion fun t => t ∩ (A \ (l ∪ users A S l)) := by
      intro p hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp ((Kz p (mem_sdiff.mp hp).1).mp (zF p hp))
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pt,hp⟩⟩
    have k := (card_le_card sub').trans (card_biUnion_le_card_mul _ _ 3 fun t ht => by
      by_cases e : t = l
      · rw [e,disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun p a b =>
          (mem_sdiff.mp b).2 (mem_union_left _ a))]
        simp
      · exact (ol t (KS ht) e).le)
    omega
  let T := ((S x).erase l).erase m
  have mT : m ∈ (S x).erase l := mem_erase.mpr ⟨ne.symm,mS⟩
  have Tc : T.card = 5 := by rw [card_erase_of_mem mT,l6]
  have JA : J ⊆ A := inter_subset_left.trans sdiff_subset
  have TS {t} (ht : t ∈ T) : t ∈ (S x).erase l := mem_of_mem_erase ht
  have cover : J ⊆ T.biUnion id := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (coverl a)
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => (mem_sdiff.mp b).2
      (mem_union_left _ (e ▸ pt)),ht⟩,pt⟩
  have three (t) (ht : t ∈ T) : (t ∩ J).card ≤ 3 := by
    obtain ⟨tl,tS⟩ := mem_erase.mp (TS ht)
    exact (card_le_card (inter_subset_inter_left inter_subset_left)).trans (ol t tS tl).le
  have nine {s t} (hs : s ∈ T) (ht : t ∈ T) (st : s ≠ t) (s3 : (s ∩ J).card = 3)
      (t3 : (t ∩ J).card = 3) : J.card ≤ 9 :=
    cubic_pencil (fun t ht => lines t (mem_of_mem_erase (TS ht))) dF dG
      (fun p hp => zF p (mem_inter.mp hp).1) (fun p hp => zG p (mem_inter.mp hp).2) ind JA cover
      (fun s hs t ht st p hp => dis s (TS hs) t (TS ht) st p (mem_inter.mp hp).1) three Tc.le
      hs ht st s3 t3
  constructor
  · by_contra! big
    have total : J.card ≤ ∑ t ∈ T, (t ∩ J).card := by
      refine (card_le_card fun p hp => ?_).trans card_biUnion_le
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (cover hp)
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pt,hp⟩⟩
    let B := T.filter fun t => (t ∩ J).card = 3
    have split : ∑ t ∈ T, (t ∩ J).card ≤ ∑ t ∈ T, (2 + if (t ∩ J).card = 3 then 1 else 0) :=
      sum_le_sum fun t ht => by have := three t ht; split_ifs <;> omega
    rw [sum_add_distrib,sum_const,Tc,← sum_filter,sum_const] at split
    simp only [smul_eq_mul,mul_one] at split
    change _ ≤ 5*2 + B.card at split
    obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp (show 1 < B.card by omega)
    obtain ⟨sT,s3⟩ := mem_filter.mp hs
    obtain ⟨tT,t3⟩ := mem_filter.mp ht
    have := nine sT tT st s3 t3
    omega
  · rintro ⟨s,hs,t,ht,st,s3,t3⟩
    have full {k} (hk : k ∈ S x) (k3 : k.card = 3) : k ∈ T ∧ (k ∩ J).card = 3 := by
      have kl : k ≠ l := fun e => by rw [e] at k3; omega
      have km : k ≠ m := fun e => by rw [e] at k3; omega
      have a := eq_of_subset_of_card_le (inter_subset_left (s₁ := k)
        (s₂ := A \ (l ∪ users A S l))) (by rw [ol k hk kl]; omega)
      have b := eq_of_subset_of_card_le (inter_subset_left (s₁ := k)
        (s₂ := A \ (m ∪ users A S m))) (by rw [om k hk km]; omega)
      refine ⟨mem_erase.mpr ⟨km,mem_erase.mpr ⟨kl,hk⟩⟩,?_⟩
      rw [inter_eq_left.mpr (subset_inter (inter_eq_left.mp a) (inter_eq_left.mp b)),k3]
    exact nine (full hs s3).1 (full ht t3).1 st (full hs s3).2 (full ht t3).2
theorem eleven_common {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l m : Finset Point} (ne : l ≠ m) (l7 : l.card = 7)
    (m7 : m.card = 7) (ul : (users A S l).card = 11) (um : (users A S m).card = 11) {x : Point}
    (xl : x ∈ users A S l) (xm : x ∈ users A S m)
    (ol : ∀ t ∈ S x, t ≠ l → (t ∩ (A \ (l ∪ users A S l))).card = 3)
    (om : ∀ t ∈ S x, t ≠ m → (t ∩ (A \ (m ∪ users A S m))).card = 3) :
    (users A S l ∩ users A S m).card ≤ 4 ∧
      ((∃ s ∈ S x, ∃ t ∈ S x, s ≠ t ∧ s.card = 3 ∧ t.card = 3) →
        (users A S l ∩ users A S m).card ≤ 2) := by
  obtain ⟨a,b⟩ := eleven_pair h cov ne l7 m7 ul um xl xm ol om
  obtain ⟨xa,lS⟩ := mem_filter.mp xl
  have mS := (mem_filter.mp xm).2
  have cl := (eleven_cubic h cov l7 ul).1
  have cm := (eleven_cubic h cov m7 um).1
  have p := ol m mS ne.symm
  have q := om l lS ne
  have il := (cov x xa).2.1 l lS
  have im := (cov x xa).2.1 m mS
  have one := il.overlap im ne
  let D := A \ (l ∪ users A S l)
  let E := A \ (m ∪ users A S m)
  let C := users A S l ∩ users A S m
  change (D ∩ E).card ≤ 11 at a
  change _ → (D ∩ E).card ≤ 9 at b
  change D.card = 18 at cl
  change E.card = 18 at cm
  change (m ∩ D).card = 3 at p
  change (l ∩ E).card = 3 at q
  have away {k y} (hy : y ∈ users A S k) : y ∉ k := fun yk => by
    obtain ⟨ya,ks⟩ := mem_filter.mp hy
    have : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨k,ks,yk⟩
    rw [(cov y ya).2.2] at this
    exact notMem_erase _ _ this
  have dis : Disjoint C ((l ∪ m) ∪ (D ∪ E)) := disjoint_left.mpr fun y hy z => by
    obtain ⟨y1,y2⟩ := mem_inter.mp hy
    rcases mem_union.mp z with z | z <;> rcases mem_union.mp z with z | z
    · exact away y1 z
    · exact away y2 z
    · exact (mem_sdiff.mp z).2 (mem_union_right _ y1)
    · exact (mem_sdiff.mp z).2 (mem_union_right _ y2)
  have sub : C ∪ ((l ∪ m) ∪ (D ∪ E)) ⊆ A := union_subset
    (inter_subset_left.trans (filter_subset ..)) (union_subset (union_subset il.sub im.sub)
      (union_subset sdiff_subset sdiff_subset))
  have tot := card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at tot
  have u1 := card_union_add_card_inter (l ∪ m) (D ∪ E)
  have u2 := card_union_add_card_inter l m
  have u3 := card_union_add_card_inter D E
  have i : ((l ∪ m) ∩ (D ∪ E)).card ≤ 6 := by
    have s : (l ∪ m) ∩ (D ∪ E) ⊆ (l ∩ E) ∪ (m ∩ D) := by
      intro y hy
      obtain ⟨s,t⟩ := mem_inter.mp hy
      have nl : y ∈ l → y ∉ D := fun a b => (mem_sdiff.mp b).2 (mem_union_left _ a)
      have nm : y ∈ m → y ∉ E := fun a b => (mem_sdiff.mp b).2 (mem_union_left _ a)
      simp only [mem_union,mem_inter] at s t ⊢
      tauto
    have := (card_le_card s).trans (card_union_le _ _)
    omega
  change C.card ≤ 4 ∧ (_ → C.card ≤ 2)
  exact ⟨by omega,fun e => by have := b e; omega⟩
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def outer (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :=
  A \ (l ∪ users A S l)
def Ordinary (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point)
    (x : Point) : Prop := ∀ t ∈ S x, t ≠ l → (t ∩ outer A S l).card = 3
structure Block (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point)
    (F : Finset (Finset Point)) : Prop where
  three : F.card = 3
  out : l ∉ F
  lines : ∀ t ∈ insert l F, IsLine A t
  six : ∀ t ∈ F, (t ∩ outer A S l).card = 6
  union : (insert l F).biUnion id = A \ users A S l
theorem Block.four {A S l F} (b : Block A S l F) : (insert l F).card = 4 := by
  rw [card_insert_of_notMem b.out,b.three]
theorem user_off {A : Finset Point} {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {k : Finset Point} {y : Point} (hy : y ∈ users A S k) :
    y ∉ k := fun yk => by
  obtain ⟨ya,ks⟩ := mem_filter.mp hy
  have : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨k,ks,yk⟩
  rw [(cov y ya).2.2] at this
  exact notMem_erase _ _ this
theorem Free.eleven {A l : Finset Point} (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (sz : l.card = 7) (used : (users A S l).card = 11) :
    ∃ K ⊆ users A S l, K.card ≤ 3 ∧ (∀ x ∈ users A S l, x ∉ K → Ordinary A S l x) ∧
      (K.Nonempty → ∃ F, Block A S l F ∧ ∀ x ∈ K, insert l F ⊆ S x) := by
  obtain ⟨K,Ks,Kc,ord,F⟩ := eleven_split h cap cov sz used
  refine ⟨K,Ks,Kc.resolve_right ?_,ord,fun n => ?_⟩
  · rintro ⟨E,lE,a,b,m⟩
    exact none E lE (by omega) b m
  obtain ⟨F,F3,lF,DF,F6,sub⟩ := F n
  refine ⟨F,?_,sub⟩
  obtain ⟨x,hx⟩ := n
  have xa := (mem_filter.mp (Ks hx)).1
  have lines (t) (ht : t ∈ insert l F) := (cov x xa).2.1 t (sub x hx ht)
  have four : (insert l F).card = 4 := by rw [card_insert_of_notMem lF,F3]
  refine ⟨F3,lF,lines,F6,?_⟩
  have big : A \ users A S l ⊆ (insert l F).biUnion id := by
    intro y hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    by_cases yl : y ∈ l
    · exact mem_biUnion.mpr ⟨l,mem_insert_self ..,yl⟩
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (DF (mem_sdiff.mpr ⟨ya,by simp [yl,yn]⟩))
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
  refine (eq_of_subset_of_card_le big ?_).symm
  have c := union_lines_capacity h (by omega) lines
  rw [four] at c
  simp only [tri] at c
  rw [card_sdiff_of_subset (show users A S l ⊆ A from filter_subset ..),h.1,used]
  by_contra! k
  exact none (insert l F) (mem_insert_self ..) (by omega) (by omega) ⟨lines,by rw [four]; simp only [tri]; omega⟩
theorem eleven_mixed {A : Finset Point} (h : IsGC 7 A) {S : Point → Finset (Finset Point)}
    (cov : ∀ y ∈ A, IsCover A y (S y)) {l m : Finset Point} (m7 : m.card = 7)
    (ul : (users A S l).card = 11) (um : (users A S m).card = 11) {F : Finset (Finset Point)}
    (b : Block A S l F) {x : Point} (sub : insert l F ⊆ S x) (xm : x ∈ users A S m)
    (om : Ordinary A S m x) : (users A S l ∩ users A S m).card ≤ 2 := by
  have mS := (mem_filter.mp xm).2
  have cm : (outer A S m).card = 18 := (eleven_cubic h cov m7 um).1
  have lm := (cov x (mem_filter.mp xm).1).2.1 m mS
  let U := users A S l
  let W := insert l F
  have W4 : W.card = 4 := b.four
  have offU {y} (ya : y ∈ A) : y ∉ U → y ∈ W.biUnion id := fun n => by
    rw [b.union]; exact mem_sdiff.mpr ⟨ya,n⟩
  have d1 : (outer A S m).card ≤ (U ∩ outer A S m).card + 3*(W.erase m).card := by
    have s : outer A S m ⊆ (U ∩ outer A S m) ∪ (W.erase m).biUnion fun t => t ∩ outer A S m := by
      intro y hy
      obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
      by_cases yU : y ∈ U
      · exact mem_union_left _ (mem_inter.mpr ⟨yU,hy⟩)
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (offU ya yU)
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yn
        (mem_union_left _ (e ▸ yt)),ht⟩,mem_inter.mpr ⟨yt,hy⟩⟩)
    have c := (card_le_card s).trans (card_union_le _ _)
    have e := card_biUnion_le_card_mul (W.erase m) (fun t => t ∩ outer A S m) 3 fun t ht => by
      obtain ⟨tm,tW⟩ := mem_erase.mp ht
      exact (om t (sub tW) tm).le
    omega
  have d2 : m ∉ W → 3 ≤ (U ∩ m).card := by
    intro mW
    have s : m ⊆ (U ∩ m) ∪ W.biUnion fun t => t ∩ m := by
      intro y hy
      by_cases yU : y ∈ U
      · exact mem_union_left _ (mem_inter.mpr ⟨yU,hy⟩)
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (offU (lm.sub hy) yU)
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yt,hy⟩⟩)
    have c := (card_le_card s).trans (card_union_le _ _)
    have e := card_biUnion_le_card_mul W (fun t => t ∩ m) 1 fun t ht =>
      (b.lines t ht).overlap lm fun e => mW (e ▸ ht)
    omega
  have tot : (U ∩ users A S m).card + (U ∩ m).card + (U ∩ outer A S m).card ≤ 11 := by
    have a1 : Disjoint (U ∩ users A S m) (U ∩ m) := disjoint_left.mpr fun y p q =>
      user_off cov (mem_inter.mp p).2 (mem_inter.mp q).2
    have a2 : Disjoint ((U ∩ users A S m) ∪ (U ∩ m)) (U ∩ outer A S m) :=
      disjoint_left.mpr fun y p q => (mem_sdiff.mp (mem_inter.mp q).2).2 (by
        rcases mem_union.mp p with p | p
        · exact mem_union_right _ (mem_inter.mp p).2
        · exact mem_union_left _ (mem_inter.mp p).2)
    rw [← card_union_of_disjoint a1,← card_union_of_disjoint a2,← ul]
    exact card_le_card (union_subset (union_subset inter_subset_left inter_subset_left)
      inter_subset_left)
  change (U ∩ users A S m).card ≤ 2
  by_cases mW : m ∈ W
  · rw [card_erase_of_mem mW] at d1; omega
  · rw [erase_eq_of_notMem mW] at d1; have := d2 mW; omega
theorem Free.eleven_four {A l m : Finset Point} (none : Free A l) (nom : Free A m) (h : IsGC 7 A)
    (cap : Capped A 7) {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    (ne : l ≠ m) (l7 : l.card = 7) (m7 : m.card = 7) (ul : (users A S l).card = 11)
    (um : (users A S m).card = 11) : (users A S l ∩ users A S m).card ≤ 4 := by
  obtain ⟨K,_,K3,ok,FK⟩ := none.eleven h cap cov l7 ul
  obtain ⟨M,_,_,om,FM⟩ := nom.eleven h cap cov m7 um
  by_cases c : users A S l ∩ users A S m ⊆ K
  · exact (card_le_card c).trans (by omega)
  obtain ⟨x,hx,xK⟩ := not_subset.mp c
  obtain ⟨xl,xm⟩ := mem_inter.mp hx
  by_cases xM : x ∈ M
  · obtain ⟨F,b,sub⟩ := FM ⟨x,xM⟩
    have := eleven_mixed h cov l7 um ul b (sub x xM) xl (ok x xl xK)
    rw [inter_comm]; omega
  · exact (eleven_common h cov ne l7 m7 ul um xl xm (ok x xl xK) (om x xm xM)).1
theorem Free.eleven_triad {A l : Finset Point} (none : Free A l) (h : IsGC 7 A)
    (cap : Capped A 7) {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6)
    (lW : l ∈ W) (sz : l.card = 7) (used : (users A S l).card = 11) :
    ∃ F ⊆ W, Block A S l F ∧ ∀ x ∈ users A S l, x ∈ W.biUnion id → Ordinary A S l x := by
  obtain ⟨T3,Ts⟩ := w.off_users h cov (by omega)
  rw [six] at T3
  simp only [tri] at T3
  obtain ⟨K,_,K3,ord,FK⟩ := none.eleven h cap cov sz used
  have TK : A \ W.biUnion id ⊆ K := by
    intro x hx
    have xa := (mem_sdiff.mp hx).1
    by_contra xK
    have xl : x ∈ users A S l := mem_filter.mpr ⟨xa,Ts x hx lW⟩
    have o := ord x xl xK
    have s : outer A S l ⊆ (W.erase l).biUnion fun t => t ∩ outer A S l := by
      intro y hy
      obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
      have : y ∈ W.biUnion id := by
        by_contra n
        exact yn (mem_union_right _ (mem_filter.mpr ⟨ya,Ts y (mem_sdiff.mpr ⟨ya,n⟩) lW⟩))
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp this
      exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yn (mem_union_left _ (e ▸ yt)),ht⟩,
        mem_inter.mpr ⟨yt,hy⟩⟩
    have c := (card_le_card s).trans (card_biUnion_le_card_mul _ _ 3 fun t ht => by
      obtain ⟨tl,tW⟩ := mem_erase.mp ht
      exact (o t (Ts x hx tW) tl).le)
    rw [card_erase_of_mem lW,six] at c
    have : (outer A S l).card = 18 := (eleven_cubic h cov sz used).1
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (A \ W.biUnion id).card by omega)
  obtain ⟨F,b,sub⟩ := FK ⟨x,TK hx⟩
  have KT := eq_of_subset_of_card_le TK (by omega)
  refine ⟨F,fun t ht => ?_,b,fun x hx xW => ord x hx fun xK =>
    (mem_sdiff.mp (KT ▸ xK)).2 xW⟩
  by_contra tW
  have tx := sub x (TK hx) (mem_insert_of_mem ht)
  have ty := sub y (TK hy) (mem_insert_of_mem ht)
  obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
  obtain ⟨c,_,eq⟩ := cov y (mem_sdiff.mp hy).1
  have all : insert t W = S y := eq_of_subset_of_card_le (insert_subset ty (Ts y hy))
    (by rw [card_insert_of_notMem tW]; omega)
  have : x ∈ (S y).biUnion id := by rw [eq]; exact mem_erase.mpr ⟨ne,xa⟩
  rw [← all,biUnion_insert] at this
  rcases mem_union.mp this with p | p
  · exact user_off cov (mem_filter.mpr ⟨xa,tx⟩) p
  · exact xn p
theorem Free.blocks_fill {A l m : Finset Point} (none : Free A l) (nom : Free A m) (h : IsGC 7 A)
    (cap : Capped A 7) {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6)
    (ne : l ≠ m) (lW : l ∈ W) (mW : m ∈ W) (l7 : l.card = 7) (m7 : m.card = 7)
    (ul : (users A S l).card = 11) (um : (users A S m).card = 11) {F G : Finset (Finset Point)}
    (FW : F ⊆ W) (GW : G ⊆ W) (bF : Block A S l F) (bG : Block A S m G) :
    insert l F ∪ insert m G = W := by
  let V := insert l F ∪ insert m G
  have VW : V ⊆ W := union_subset (insert_subset lW FW) (insert_subset mW GW)
  by_contra no
  have V5 : V.card ≤ 5 := by
    have := card_lt_card (ssubset_of_subset_of_ne VW no); omega
  obtain ⟨E,VE,EW,E5⟩ := exists_subsuperset_card_eq VW V5 (by omega)
  have le := union_lines_capacity h (by omega) fun t ht => w.1 t (EW ht)
  have nm : ¬ MaxUnion A E := none E (VE (mem_union_left _ (mem_insert_self ..))) (by omega) (by omega)
  have lt : (E.biUnion id).card + 7 ≤ 36 := by
    rw [E5] at le
    simp only [tri] at le
    by_contra! k
    exact nm ⟨fun t ht => w.1 t (EW ht),by rw [E5]; simp only [tri]; omega⟩
  have Es : E.biUnion id ⊆ A := biUnion_subset.mpr fun t ht => (w.1 t (EW ht)).sub
  have s : A \ E.biUnion id ⊆ users A S l ∩ users A S m := by
    intro y hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    have g {k H} (b : Block A S k H) (HV : insert k H ⊆ V) : y ∈ users A S k := by
      by_contra n
      have : y ∈ (insert k H).biUnion id := by rw [b.union]; exact mem_sdiff.mpr ⟨ya,n⟩
      exact yn (biUnion_subset_biUnion_of_subset_left _ (HV.trans VE) this)
    exact mem_inter.mpr ⟨g bF subset_union_left,g bG subset_union_right⟩
  have c := card_le_card s
  rw [card_sdiff_of_subset Es,h.1] at c
  have := none.eleven_four nom h cap cov ne l7 m7 ul um
  omega
theorem Free.eleven_long {A l m : Finset Point} (none : Free A l) (nom : Free A m) (h : IsGC 7 A)
    (cap : Capped A 7) {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6)
    (ne : l ≠ m) (lW : l ∈ W) (mW : m ∈ W) (l7 : l.card = 7) (m7 : m.card = 7)
    (ul : (users A S l).card = 11) (um : (users A S m).card = 11) : ∀ t ∈ W, 6 ≤ t.card := by
  obtain ⟨F,FW,bF,_⟩ := none.eleven_triad h cap cov w six lW l7 ul
  obtain ⟨G,GW,bG,_⟩ := nom.eleven_triad h cap cov w six mW m7 um
  intro t ht
  rw [← none.blocks_fill nom h cap cov w six ne lW mW l7 m7 ul um FW GW bF bG] at ht
  have g {k H} (b : Block A S k H) (k7 : k.card = 7) (m : t ∈ insert k H) : 6 ≤ t.card := by
    rcases mem_insert.mp m with rfl | m
    · omega
    · rw [← b.six t m]; exact card_le_card inter_subset_left
  rcases mem_union.mp ht with p | p
  · exact g bF l7 p
  · exact g bG m7 p
theorem Free.eleven_two {A : Finset Point} {W : Finset (Finset Point)}
    (none : ∀ l ∈ W, Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y)) (w : MaxUnion A W) (six : W.card = 6) :
    (W.filter fun l => l.card = 7 ∧ (users A S l).card = 11).card ≤ 2 := by
  by_contra! big
  obtain ⟨l,m,n,hl,hm,hn,lm,ln,mn⟩ := two_lt_card_iff.mp big
  obtain ⟨lW,l7,ul⟩ := mem_filter.mp hl
  obtain ⟨mW,m7,um⟩ := mem_filter.mp hm
  obtain ⟨nW,n7,un⟩ := mem_filter.mp hn
  obtain ⟨F,FW,bF,_⟩ := (none l lW).eleven_triad h cap cov w six lW l7 ul
  obtain ⟨G,GW,bG,_⟩ := (none m mW).eleven_triad h cap cov w six mW m7 um
  obtain ⟨H,HW,bH,_⟩ := (none n nW).eleven_triad h cap cov w six nW n7 un
  have f1 := (none l lW).blocks_fill (none m mW) h cap cov w six lm lW mW l7 m7 ul um FW GW bF bG
  have f2 := (none l lW).blocks_fill (none n nW) h cap cov w six ln lW nW l7 n7 ul un FW HW bF bH
  have f3 := (none m mW).blocks_fill (none n nW) h cap cov w six mn mW nW m7 n7 um un GW HW bG bH
  have pc {k K} (b : Block A S k K) (kW : k ∈ W) (KW : K ⊆ W) : (W \ insert k K).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset kW KW),six,b.four]
  have two {X Y Z : Finset (Finset Point)} (XZ : X ∪ Z = W) (YZ : Y ∪ Z = W) (XY : X ∪ Y = W)
      (x2 : (W \ X).card = 2) (y2 : (W \ Y).card = 2) (z4 : Z.card = 4) :
      (W \ X) ∪ (W \ Y) = Z := by
    refine eq_of_subset_of_card_le (union_subset ?_ ?_) ?_
    · intro t ht
      obtain ⟨a,b⟩ := mem_sdiff.mp ht
      exact (mem_union.mp (XZ ▸ a)).resolve_left b
    · intro t ht
      obtain ⟨a,b⟩ := mem_sdiff.mp ht
      exact (mem_union.mp (YZ ▸ a)).resolve_left b
    · rw [card_union_of_disjoint (disjoint_left.mpr fun t a b => ?_)]
      · omega
      obtain ⟨a,a'⟩ := mem_sdiff.mp a
      exact (mem_union.mp (XY ▸ a)).elim a' (mem_sdiff.mp b).2
  have lp := pc bF lW FW
  have mp := pc bG mW GW
  have np := pc bH nW HW
  have e3 := two f2 f3 f1 lp mp bH.four
  have e2 := two f1 (by rw [union_comm]; exact f3) f2 lp np bG.four
  have e1 := two (by rw [union_comm]; exact f1) (by rw [union_comm]; exact f2) f3 mp np bF.four
  let P := (W \ insert l F).biUnion id
  let Q := (W \ insert m G).biUnion id
  let R := (W \ insert n H).biUnion id
  have uc {k K} (b : Block A S k K) (k11 : (users A S k).card = 11) :
      ((insert k K).biUnion id).card = 25 := by
    rw [b.union,card_sdiff_of_subset (show users A S k ⊆ A from filter_subset ..),h.1,k11]
  have c3 := uc bH un
  have c2 := uc bG um
  have c1 := uc bF ul
  rw [← e3,union_biUnion] at c3
  rw [← e2,union_biUnion] at c2
  rw [← e1,union_biUnion] at c1
  change (P ∪ Q).card = 25 at c3
  change (P ∪ R).card = 25 at c2
  change (Q ∪ R).card = 25 at c1
  have c0 : (P ∪ (Q ∪ R)).card = 33 := by
    have e : P ∪ (Q ∪ R) = W.biUnion id := by
      rw [← union_biUnion,← union_biUnion,e1,sdiff_union_of_subset (insert_subset lW FW)]
    have := w.2
    rw [six] at this
    simp only [tri] at this
    rw [e]; omega
  have le14 {X : Finset (Finset Point)} (XW : X ⊆ W) (x2 : X.card = 2) :
      (X.biUnion id).card ≤ 14 := by
    have := card_biUnion_le_card_mul X id 7 fun t ht => (w.1 t (XW ht)).le cap
    omega
  have le13 {X : Finset (Finset Point)} (XF : X ⊆ insert l F) (x2 : X.card = 2) (lX : l ∈ X) :
      (X.biUnion id).card ≤ 13 := by
    have s : X.biUnion id ⊆ l ∪ (X.erase l).biUnion fun t => t ∩ outer A S l := by
      intro y hy
      by_cases yl : y ∈ l
      · exact mem_union_left _ yl
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
      have : y ∈ A \ users A S l := by
        rw [← bF.union]; exact mem_biUnion.mpr ⟨t,XF ht,yt⟩
      obtain ⟨ya,yn⟩ := mem_sdiff.mp this
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yl (e ▸ yt),ht⟩,
        mem_inter.mpr ⟨yt,mem_sdiff.mpr ⟨ya,by simp [yl,yn]⟩⟩⟩)
    have c := (card_le_card s).trans (card_union_le _ _)
    have d := card_biUnion_le_card_mul (X.erase l) (fun t => t ∩ outer A S l) 6 fun t ht => by
      obtain ⟨tl,tX⟩ := mem_erase.mp ht
      exact (bF.six t ((mem_insert.mp (XF tX)).resolve_left tl)).le
    rw [card_erase_of_mem lX] at d
    omega
  have p14 : P.card ≤ 14 := le14 sdiff_subset lp
  have q14 : Q.card ≤ 14 := le14 sdiff_subset mp
  have r14 : R.card ≤ 14 := le14 sdiff_subset np
  have qr : Q.card ≤ 13 ∨ R.card ≤ 13 := by
    have : l ∈ (W \ insert m G) ∪ (W \ insert n H) := by rw [e1]; exact mem_insert_self ..
    rcases mem_union.mp this with q | q
    · exact Or.inl (le13 (e1 ▸ subset_union_left) mp q)
    · exact Or.inr (le13 (e1 ▸ subset_union_right) np q)
  have i1 := card_union_add_card_inter P Q
  have i2 := card_union_add_card_inter P R
  have i3 := card_union_add_card_inter Q R
  have i4 := card_union_add_card_inter P (Q ∪ R)
  rw [inter_union_distrib_left] at i4
  have i5 := card_union_add_card_inter (P ∩ Q) (P ∩ R)
  omega
section
variable {A : Finset Point} (none : NoUnion A) {S : Point → Finset (Finset Point)} {l m : Finset Point}
  {W : Finset (Finset Point)}
include none
def NoUnion.eleven_four := (none.free l).eleven_four (none.free m) (S := S)
def NoUnion.eleven_two := Free.eleven_two (S := S) (W := W) fun l _ => none.free l
end
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {l : Finset Point} {F : Curve}
theorem Free.quartic (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l) (sz : l.card = 6)
    (used : (users A S l).card = 7) : ∃ F, Quartic A S l F := by
  have non : (users A S l).Nonempty := card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl non
  have s6 := sum 6
  rcases BinaryGrowth.boundary_sextic _ bd up (top.trans sz) (by rw [s6,six]; exact used) poly with
    p | ⟨g,big,dvd⟩
  · rw [sum 3,sum 4] at p
    obtain ⟨r3,r4,_⟩ := p
    have : Nontrivial ↥(I (A \ (l ∪ users A S l)) 4) :=
      (finrank_pos_iff (R := ℝ)).mp (by omega)
    obtain ⟨f,hf⟩ := exists_ne (0 : ↥(I (A \ (l ∪ users A S l)) 4))
    have nz : f.val.val ≠ 0 := fun z => hf (Subtype.ext (Subtype.ext z))
    refine ⟨f.val.val,nz,?_,fun p hp a b => mem_I.mp f.2 p (mem_sdiff.mpr ⟨hp,fun m =>
      (mem_union.mp m).elim a b⟩)⟩
    have up := deg_mem f.val
    by_contra ne
    have z : (⟨⟨f.val.val,(mem_restrictTotalDegree _ _ _).mpr (by omega)⟩,
        mem_I.mpr (mem_I.mp f.2)⟩ : ↥(I (A \ (l ∪ users A S l)) 3)) = 0 :=
      Subtype.ext ((Submodule.mem_bot ℝ).mp
        (Submodule.finrank_eq_zero.mp r3 ▸ Subtype.property _))
    exact nz (congrArg (fun w : ↥(I (A \ (l ∪ users A S l)) 3) => w.val.val) z)
  · obtain ⟨W,lo,_,co⟩ := fac g dvd
    rw [top,sz] at big
    have := (none.common h cap cov (insert l W) (mem_insert_self ..)).2.1
      ((show 3 ≤ W.card by omega).trans (card_le_card (subset_insert ..)))
    have := card_le_card (show users A S l ⊆ A.filter fun x => insert l W ⊆ S x from fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,insert_subset (mem_filter.mp hx).2 (co x hx)⟩)
    omega
theorem Free.quartic_step (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u) (q : Quartic A S l F) (hl : IsLine A l)
    (sz : l.card = 6) (used : (users A S l).card = 7) {x : Point} (hx : x ∈ users A S l)
    {t : Finset Point} (ht : t ∈ S x) (ne : t ≠ l) (d : form (u t) ∣ F) :
    F ∣ lp u ((S x).erase l) := by
  by_contra nd
  obtain ⟨xa,xl⟩ := mem_filter.mp hx
  let Q := lp u ((S x).erase l)
  have eq : form (u l) * Q = lp u (S x) := mul_prod_erase _ _ xl
  have lz := form_ne_zero (hu l hl).1
  let f : (DSpace 2 × ℝ) →ₗ[ℝ] Curve := (mulBy (form (u l) * F) 2).coprod
    (LinearMap.toSpanSingleton ℝ Curve (form (u l) * Q))
  have val (v : DSpace 2 × ℝ) : f v = form (u l) * F * v.1.val + v.2 • (form (u l) * Q) := rfl
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    rintro ⟨w,a⟩ hv
    have e := (val (w,a)).symm.trans (LinearMap.mem_ker.mp hv)
    simp only [smul_eq_C_mul] at e
    have e' : F * w.val + C a * Q = 0 := by
      apply (mul_eq_zero.mp (show form (u l) * (F * w.val + C a * Q) = 0 by
        linear_combination e)).resolve_left lz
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
    refine (partner_product fun k hk =>
      (hu k ((cov x xa).2.1 k (mem_erase.mp hk).2)).1).le.trans ?_
    rw [card_erase_of_mem xl,(cov x xa).1]
  have dl := form_degree (u l)
  have rng := (family_range h (Y := users A S l) f (fun v => by
      rw [val,smul_eq_C_mul]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_mul _ _) (deg_mem v.1)).trans ?_)
        rw [q.deg]; omega
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C,zero_add]
        exact (totalDegree_mul _ _).trans (by omega))
    (fun v p hp no => by
      rw [val,map_add,map_mul,q.off hu hl p hp no,zero_mul,zero_add,smul_eq_C_mul,map_mul,eq,
        ((cover_product cov hu xa).2 p hp).mpr (fun e => no (e ▸ hx)),mul_zero])).2 inj
    (by rw [finrank_prod,dim_space,finrank_self,used])
  have share {k} (hk : k ∈ S x) (kl : k ≠ l) (dk : form (u k) ∣ F) (y) (hy : y ∈ users A S l) :
      k ∈ S y := by
    have ya := (mem_filter.mp hy).1
    obtain ⟨v,hv⟩ := rng _ (cover_product cov hu ya).1 (fun p hp no =>
      ((cover_product cov hu ya).2 p hp).mpr fun e => no (e ▸ hy))
    refine hu.dvd (cov y ya).2.1 ((cov x xa).2.1 k hk) ?_
    rw [← hv,val,smul_eq_C_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dk _) _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨kl,hk⟩)) _) _)
  obtain ⟨E,eE⟩ := id d
  have En : E ≠ 0 := fun e => q.nz (by rw [eE,e,mul_zero])
  have tl := (cov x xa).2.1 t ht
  have dE : E.totalDegree ≤ 3 := by
    have k := q.deg
    rw [eE,totalDegree_mul_of_isDomain (form_ne_zero (hu t tl).1) En,form_deg (hu t tl).1] at k
    omega
  let D := A \ ((l ∪ users A S l) ∪ t)
  have cD : 16 ≤ D.card := by
    have a := card_union_le (l ∪ users A S l) t
    have b := card_union_le l (users A S l)
    have c := le_card_sdiff ((l ∪ users A S l) ∪ t) A
    have := tl.le cap
    rw [h.1] at c
    change _ ≤ D.card at c
    omega
  have cov' : D ⊆ (((S x).erase l).erase t).biUnion fun s => s ∩ D := by
    intro y hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    simp only [mem_union,not_or] at yn
    have : y ∈ (S x).biUnion id := by
      rw [(cov x xa).2.2]; exact mem_erase.mpr ⟨fun e => yn.1.2 (e ▸ hx),ya⟩
    obtain ⟨s,hs,ys⟩ := mem_biUnion.mp this
    exact mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨fun e => yn.2 (e ▸ ys),mem_erase.mpr
      ⟨fun e => yn.1.1 (e ▸ ys),hs⟩⟩,mem_inter.mpr ⟨ys,hy⟩⟩
  obtain ⟨s,hs,s4⟩ : ∃ s ∈ ((S x).erase l).erase t, 4 ≤ (s ∩ D).card := by
    by_contra! no
    have := (card_le_card cov').trans (card_biUnion_le_card_mul _ _ 3 fun s hs => by
      have := no s hs; omega)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,ht⟩),card_erase_of_mem xl,(cov x xa).1] at this
    omega
  obtain ⟨st,hs⟩ := mem_erase.mp hs
  obtain ⟨sl,sS⟩ := mem_erase.mp hs
  have sL := (cov x xa).2.1 s sS
  have ds : form (u s) ∣ E := line_dvd_zeros (hu s sL).1 dE (R := s ∩ D) (by omega) (fun p hp => by
      obtain ⟨ps,pD⟩ := mem_inter.mp hp
      exact (form_through ..).mp ((hu.mem sL (mem_sdiff.mp pD).1).mpr ps)) (fun p hp => by
      obtain ⟨pa,pn⟩ := mem_sdiff.mp (mem_inter.mp hp).2
      simp only [mem_union,not_or] at pn
      have z := q.zero p pa pn.1.1 pn.1.2
      rw [eE,map_mul] at z
      exact (mul_eq_zero.mp z).resolve_left fun e => pn.2 ((hu.mem tl pa).mp e))
  have c3 : ({l,t,s} : Finset (Finset Point)).card = 3 :=
    card_eq_three.mpr ⟨l,t,s,ne.symm,sl.symm,st.symm,rfl⟩
  have few := (none.common h cap cov {l,t,s} (by simp)).2.1 c3.ge
  have := card_le_card (show users A S l ⊆ A.filter fun y => {l,t,s} ⊆ S y from fun y hy => by
    refine mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨(mem_filter.mp hy).2,share ht ne d y hy,
      share sS sl (eE ▸ dvd_mul_of_dvd_right ds _) y hy⟩)
  omega
structure SixBlock (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point)
    (G : Finset (Finset Point)) : Prop where
  four : G.card = 4
  out : l ∉ G
  lines : ∀ t ∈ insert l G, IsLine A t
  union : (insert l G).biUnion id = A \ users A S l
  long : ∀ t ∈ G, 5 ≤ t.card
theorem Free.six_split (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l) (sz : l.card = 6)
    (used : (users A S l).card = 7) :
    ∃ K ⊆ users A S l, K.card ≤ 3 ∧
      (∀ x ∈ users A S l, x ∉ K → (∀ t ∈ S x, t ≠ l → (t ∩ outer A S l).card ≤ 4) ∧
        ∀ s ∈ S x, ∀ t ∈ S x, s ≠ l → t ≠ l → s ≠ t →
          7 ≤ (s ∩ outer A S l).card + (t ∩ outer A S l).card) ∧
      (K.Nonempty → ∃ G, SixBlock A S l G ∧ ∀ x ∈ K, insert l G ⊆ S x) := by
  obtain ⟨u,hu⟩ := eqs_exist A
  obtain ⟨F,q⟩ := none.quartic h cap cov hl sz used
  let D := outer A S l
  have cD : D.card = 23 := by
    have := (line_rest h cov (l := l) (card_pos.mp (by omega))).2.2.2
    change _ + _ + D.card = 36 at this
    omega
  have dep := (line_rest h cov (l := l) (card_pos.mp (by omega))).2.1
  let K := (users A S l).filter fun x => F ∣ lp u ((S x).erase l)
  have KU : K ⊆ users A S l := filter_subset ..
  have pack : K.Nonempty → ∃ G, SixBlock A S l G ∧ ∀ x ∈ K, insert l G ⊆ S x := by
    rintro ⟨x,hx⟩
    have ln (y) (hy : y ∈ K) : ∀ t ∈ (S y).erase l, IsLine A t := fun t ht =>
      (cov y (mem_filter.mp (KU hy)).1).2.1 t (mem_erase.mp ht).2
    obtain ⟨G,gs,n,z,g⟩ := hu.split (ln x hx) (mem_filter.mp hx).2
    rw [q.deg] at n
    have out : l ∉ G := fun m => (mem_erase.mp (gs m)).1 rfl
    have lines (t) (ht : t ∈ insert l G) : IsLine A t := by
      rcases mem_insert.mp ht with rfl | ht
      · exact hl
      · exact ln x hx t (gs ht)
    have DG : D ⊆ G.biUnion id := fun p hp => by
      obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
      rw [mem_union,not_or] at pn
      exact (z p pa).mp (q.zero p pa pn.1 pn.2)
    have five : (insert l G).card = 5 := by rw [card_insert_of_notMem out,n]
    have big : A \ users A S l ⊆ (insert l G).biUnion id := by
      intro y hy
      obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
      rw [biUnion_insert]
      by_cases yl : y ∈ l
      · exact mem_union_left _ yl
      · exact mem_union_right _ (DG (mem_sdiff.mpr ⟨ya,by simp [yl,yn]⟩))
    refine ⟨G,⟨n,out,lines,?_,fun t ht => ?_⟩,fun y hy => insert_subset
      (mem_filter.mp (KU hy)).2 fun t ht => (mem_erase.mp (hu.dvd (ln y hy)
        (ln x hx t (gs ht)) ((g t ht).trans (mem_filter.mp hy).2))).2⟩
    · refine (eq_of_subset_of_card_le big ?_).symm
      have c := union_lines_capacity h (by omega) lines
      rw [five] at c
      simp only [tri] at c
      rw [card_sdiff_of_subset (show users A S l ⊆ A from filter_subset ..),h.1,used]
      by_contra! k
      exact none (insert l G) (mem_insert_self ..) (by omega) (by omega) ⟨lines,by rw [five]; simp only [tri]; omega⟩
    · have ge : (G.erase t).card = 3 := by rw [card_erase_of_mem ht,n]
      have non : (D \ (G.erase t).biUnion id).Nonempty := by
        by_contra em
        rw [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at em
        have c := union_lines_capacity h (W := G.erase t) (by omega)
          fun s hs => lines s (mem_insert_of_mem (mem_of_mem_erase hs))
        rw [ge] at c
        simp only [tri] at c
        have := card_le_card em
        omega
      have p := private_count (A := A) sdiff_subset dep (G := G.erase t)
        (fun s hs => lines s (mem_insert_of_mem (mem_of_mem_erase hs))) (by omega) non
      rw [ge] at p
      have : (D \ (G.erase t).biUnion id).card ≤ t.card := card_le_card fun y hy => by
        obtain ⟨yD,yn⟩ := mem_sdiff.mp hy
        obtain ⟨s,hs,ys⟩ := mem_biUnion.mp (DG yD)
        by_cases e : s = t
        · exact e ▸ ys
        · exact (yn (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨e,hs⟩,ys⟩)).elim
      change _ ≤ (D \ _).card + _ at p
      omega
  refine ⟨K,KU,?_,fun x hx xK => ?_,pack⟩
  · rcases K.eq_empty_or_nonempty with e | n
    · simp [e]
    obtain ⟨G,g,sub⟩ := pack n
    have c5 : (insert l G).card = 5 := by rw [card_insert_of_notMem g.out,g.four]
    exact (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp (KU hy)).1,sub y hy⟩).trans
      ((none.common h cap cov (insert l G) (mem_insert_self ..)).2.2 (by omega))
  have xa := (mem_filter.mp hx).1
  have small (t) (ht : t ∈ S x) (tl : t ≠ l) : (t ∩ D).card ≤ 4 := by
    by_contra! big
    have tL := (cov x xa).2.1 t ht
    refine xK (mem_filter.mpr ⟨hx,none.quartic_step h cap cov hu q hl sz used hx ht tl ?_⟩)
    refine line_dvd_zeros (hu t tL).1 q.deg.le big (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨pt,pD⟩ := mem_inter.mp hp
      exact (form_through ..).mp ((hu.mem tL (mem_sdiff.mp pD).1).mpr pt)
    · obtain ⟨pa,pn⟩ := mem_sdiff.mp (mem_inter.mp hp).2
      rw [mem_union,not_or] at pn
      exact q.zero p pa pn.1 pn.2
  refine ⟨small,fun s hs t ht sl tl st => ?_⟩
  obtain ⟨_,six,cover⟩ := cover_rest cov hx
  let R := (((S x).erase l).erase s).erase t
  have sm : s ∈ (S x).erase l := mem_erase.mpr ⟨sl,hs⟩
  have tm : t ∈ ((S x).erase l).erase s := mem_erase.mpr ⟨st.symm,mem_erase.mpr ⟨tl,ht⟩⟩
  have cR : R.card = 4 := by rw [card_erase_of_mem tm,card_erase_of_mem sm,six]
  have sub : D ⊆ ((s ∩ D) ∪ (t ∩ D)) ∪ R.biUnion fun k => k ∩ D := by
    intro y hy
    obtain ⟨k,hk,yk⟩ := mem_biUnion.mp (cover hy)
    by_cases ks : k = s
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨ks ▸ yk,hy⟩))
    by_cases kt : k = t
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨kt ▸ yk,hy⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨kt,mem_erase.mpr ⟨ks,hk⟩⟩,
      mem_inter.mpr ⟨yk,hy⟩⟩)
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_union_le (s ∩ D) (t ∩ D)
  have c := card_biUnion_le_card_mul R (fun k => k ∩ D) 4 fun k hk => by
    have := mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hk))
    exact small k this.2 this.1
  change 7 ≤ (s ∩ D).card + (t ∩ D).card
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {l : Finset Point}
theorem triad_special (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y)) (sz : l.card = 6)
    (used : (users A S l).card = 7) {K : Finset Point}
    (ord : ∀ x ∈ users A S l, x ∉ K → ∀ t ∈ S x, t ≠ l → (t ∩ outer A S l).card ≤ 4)
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6) (lW : l ∈ W) :
    A \ W.biUnion id ⊆ K := by
  obtain ⟨_,Ts⟩ := w.off_users h cov (by omega)
  intro x hx
  by_contra xK
  have xa := (mem_sdiff.mp hx).1
  have o := ord x (mem_filter.mpr ⟨xa,Ts x hx lW⟩) xK
  have s : outer A S l ⊆ (W.erase l).biUnion fun t => t ∩ outer A S l := by
    intro y hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    have : y ∈ W.biUnion id := by
      by_contra n
      exact yn (mem_union_right _ (mem_filter.mpr ⟨ya,Ts y (mem_sdiff.mpr ⟨ya,n⟩) lW⟩))
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp this
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yn (mem_union_left _ (e ▸ yt)),ht⟩,
      mem_inter.mpr ⟨yt,hy⟩⟩
  have c := (card_le_card s).trans (card_biUnion_le_card_mul _ _ 4 fun t ht => by
    obtain ⟨tl,tW⟩ := mem_erase.mp ht
    exact o t (Ts x hx tW) tl)
  rw [card_erase_of_mem lW,six] at c
  have : l.card + (users A S l).card + (outer A S l).card = 36 :=
    (line_rest h cov (l := l) (card_pos.mp (by omega))).2.2.2
  omega
theorem triad_three (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6) :
    (A \ W.biUnion id).card = 3 := by
  have := (w.off_users h cov (by omega)).1
  rw [six] at this
  exact this
theorem triad_common (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6) {x y : Point} (ne : x ≠ y)
    (hx : x ∈ A \ W.biUnion id) (hy : y ∈ A \ W.biUnion id) {t : Finset Point} (tx : t ∈ S x)
    (ty : t ∈ S y) : t ∈ W := by
  by_contra tW
  obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
  obtain ⟨c,_,eq⟩ := cov y (mem_sdiff.mp hy).1
  have all : insert t W = S y := eq_of_subset_of_card_le
    (insert_subset ty ((w.off_users h cov (by omega)).2 y hy))
    (by rw [card_insert_of_notMem tW]; omega)
  have : x ∈ (S y).biUnion id := by rw [eq]; exact mem_erase.mpr ⟨ne,xa⟩
  rw [← all,biUnion_insert] at this
  rcases mem_union.mp this with p | p
  · exact user_off cov (mem_filter.mpr ⟨xa,tx⟩) p
  · exact xn p
def Thin (S : Point → Finset (Finset Point)) (x : Point) : Prop :=
  ∃ s ∈ S x, ∃ t ∈ S x, s ≠ t ∧ s.card ≤ 3 ∧ t.card ≤ 3
theorem Free.six_one (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (sz : l.card = 6) (used : (users A S l).card = 7)
    {W V : Finset (Finset Point)} (w : MaxUnion A W) (v : MaxUnion A V) (w6 : W.card = 6)
    (v6 : V.card = 6) (lW : l ∈ W) (lV : l ∈ V) : W = V := by
  obtain ⟨K,_,K3,ord,_⟩ := none.six_split h cap cov (w.1 l lW) sz used
  have a := triad_special h cov sz used (fun x hx xK => (ord x hx xK).1) w w6 lW
  have b := triad_special h cov sz used (fun x hx xK => (ord x hx xK).1) v v6 lV
  have ca := triad_three h cov w w6
  have cb := triad_three h cov v v6
  have ea := eq_of_subset_of_card_le a (by omega)
  have eb := eq_of_subset_of_card_le b (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ W.biUnion id).card by omega)
  exact triad_meet (fun c => none _ (mem_inter.mpr ⟨lW,lV⟩) (by omega) (by omega)) h cov w v w6 v6 hx
    (eb ▸ ea ▸ hx)
theorem Free.six_thin (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (sz : l.card = 6) (used : (users A S l).card = 7)
    {W : Finset (Finset Point)} (w : MaxUnion A W) (w6 : W.card = 6) (lW : l ∈ W) {x : Point}
    (hx : x ∈ users A S l) (thin : Thin S x) : x ∈ A \ W.biUnion id := by
  obtain ⟨K,_,K3,ord,_⟩ := none.six_split h cap cov (w.1 l lW) sz used
  have a := triad_special h cov sz used (fun x hx xK => (ord x hx xK).1) w w6 lW
  rw [eq_of_subset_of_card_le a (by have := triad_three h cov w w6; omega)]
  by_contra xK
  obtain ⟨s,hs,t,ht,st,s3,t3⟩ := thin
  have := (ord x hx xK).2 s hs t ht (fun e => by rw [e] at s3; omega)
    (fun e => by rw [e] at t3; omega) st
  have p := card_le_card (inter_subset_left (s₁ := s) (s₂ := outer A S l))
  have q := card_le_card (inter_subset_left (s₁ := t) (s₂ := outer A S l))
  omega
theorem Free.six_single (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l) (sz : l.card = 6)
    (used : (users A S l).card = 7) {x y : Point} (hx : x ∈ users A S l) (hy : y ∈ users A S l)
    (tx : Thin S x) (ty : Thin S y) : x = y := by
  obtain ⟨K,_,_,ord,pack⟩ := none.six_split h cap cov hl sz used
  by_contra ne
  let U := users A S l
  have low {z} (hz : z ∈ U) {s t} (hs : s ∈ S z) (ht : t ∈ S z) (st : s ≠ t) (s3 : s.card ≤ 3)
      (t3 : t.card ≤ 3) : z ∈ K := by
    by_contra zK
    have := (ord z hz zK).2 s hs t ht (fun e => by rw [e] at s3; omega)
      (fun e => by rw [e] at t3; omega) st
    have p := card_le_card (inter_subset_left (s₁ := s) (s₂ := outer A S l))
    have q := card_le_card (inter_subset_left (s₁ := t) (s₂ := outer A S l))
    omega
  obtain ⟨s,hs,t,ht,st,s3,t3⟩ := tx
  obtain ⟨p,hp,q,hq,pq,p3,q3⟩ := ty
  obtain ⟨G,g,sub⟩ := pack ⟨x,low hx hs ht st s3 t3⟩
  have five : (insert l G).card = 5 := by rw [card_insert_of_notMem g.out,g.four]
  have thick {k} (hk : k ∈ insert l G) : 5 ≤ k.card := by
    rcases mem_insert.mp hk with rfl | hk
    · omega
    · exact g.long k hk
  have two {z} (hz : z ∈ U) {s t} (hs : s ∈ S z) (ht : t ∈ S z) (st : s ≠ t) (s3 : s.card ≤ 3)
      (t3 : t.card ≤ 3) {v} (hv : v ∈ U) (vz : v ≠ z) : v ∈ s ∨ v ∈ t := by
    have za := (mem_filter.mp hz).1
    have c2 : ({s,t} : Finset (Finset Point)).card = 2 := card_pair st
    have dis : Disjoint (insert l G) {s,t} := disjoint_left.mpr fun k a b => by
      have := thick a
      rcases mem_insert.mp b with rfl | b
      · omega
      · rw [mem_singleton.mp b] at this; omega
    have all : insert l G ∪ {s,t} = S z := eq_of_subset_of_card_le (union_subset
      (sub z (low hz hs ht st s3 t3)) (insert_subset hs (singleton_subset_iff.mpr ht)))
      (by rw [card_union_of_disjoint dis,five,c2,(cov z za).1])
    have : v ∈ (S z).biUnion id := by
      rw [(cov z za).2.2]; exact mem_erase.mpr ⟨vz,(mem_filter.mp hv).1⟩
    obtain ⟨k,hk,vk⟩ := mem_biUnion.mp this
    rw [← all] at hk
    rcases mem_union.mp hk with a | a
    · have : v ∈ (insert l G).biUnion id := mem_biUnion.mpr ⟨k,a,vk⟩
      rw [g.union] at this
      exact ((mem_sdiff.mp this).2 hv).elim
    · rcases mem_insert.mp a with rfl | a
      · exact Or.inl vk
      · exact Or.inr (mem_singleton.mp a ▸ vk)
  have five' : 5 ≤ ((U.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,hy⟩),card_erase_of_mem hx]
    omega
  have Lx {k} (hk : k ∈ S x) := (cov x (mem_filter.mp hx).1).2.1 k hk
  have Ly {k} (hk : k ∈ S y) := (cov y (mem_filter.mp hy).1).2.1 k hk
  have no {k} (a : k ∈ S x) (b : k ∈ S y) {k' p' : Finset Point} (hk' : k' ∈ S x) (hp' : p' ∈ S y)
      (k3 : k.card ≤ 3) (X : ∀ v ∈ U, v ≠ x → v ∈ k ∨ v ∈ k')
      (Y : ∀ v ∈ U, v ≠ y → v ∈ k ∨ v ∈ p') : False := by
    have yk : y ∉ k := user_off cov (mem_filter.mpr ⟨(mem_filter.mp hy).1,b⟩)
    have yk' : y ∈ k' := (X y hy (Ne.symm ne)).resolve_left yk
    have dif : k' ≠ p' := fun e =>
      user_off cov (mem_filter.mpr ⟨(mem_filter.mp hy).1,hp'⟩) (e ▸ yk')
    have s : (U.erase x).erase y ⊆ k ∪ (k' ∩ p') := by
      intro v hv
      obtain ⟨vy,hv⟩ := mem_erase.mp hv
      obtain ⟨vx,vU⟩ := mem_erase.mp hv
      by_cases vk : v ∈ k
      · exact mem_union_left _ vk
      · exact mem_union_right _ (mem_inter.mpr ⟨(X v vU vx).resolve_left vk,
          (Y v vU vy).resolve_left vk⟩)
    have c := (card_le_card s).trans (card_union_le _ _)
    have := (Lx hk').overlap (Ly hp') dif
    omega
  have X (v) (hv : v ∈ U) (vx : v ≠ x) := two hx hs ht st s3 t3 hv vx
  have Y (v) (hv : v ∈ U) (vy : v ≠ y) := two hy hp hq pq p3 q3 hv vy
  by_cases e1 : s = p
  · exact no hs (e1 ▸ hp) ht hq s3 X (by rw [e1]; exact Y)
  by_cases e2 : s = q
  · exact no hs (e2 ▸ hq) ht hp s3 X (by rw [e2]; exact fun v a b => (Y v a b).symm)
  by_cases e3 : t = p
  · exact no ht (e3 ▸ hp) hs hq t3 (fun v a b => (X v a b).symm) (by rw [e3]; exact Y)
  by_cases e4 : t = q
  · exact no ht (e4 ▸ hq) hs hp t3 (fun v a b => (X v a b).symm)
      (by rw [e4]; exact fun v a b => (Y v a b).symm)
  have sub4 : (U.erase x).erase y ⊆ ((s ∩ p) ∪ (s ∩ q)) ∪ ((t ∩ p) ∪ (t ∩ q)) := by
    intro v hv
    obtain ⟨vy,hv⟩ := mem_erase.mp hv
    obtain ⟨vx,vU⟩ := mem_erase.mp hv
    have a := X v vU vx
    have b := Y v vU vy
    simp only [mem_union,mem_inter]
    tauto
  have c := (card_le_card sub4).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have a1 := (Lx hs).overlap (Ly hp) e1
  have a2 := (Lx hs).overlap (Ly hq) e2
  have a3 := (Lx ht).overlap (Ly hp) e3
  have a4 := (Lx ht).overlap (Ly hq) e4
  omega
theorem Free.six_eleven {m : Finset Point} (none : Free A l) (nom : Free A m) (h : IsGC 7 A)
    (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (sz : l.card = 6) (used : (users A S l).card = 7)
    {W : Finset (Finset Point)} (w : MaxUnion A W) (w6 : W.card = 6) (lW : l ∈ W)
    (mW : m ∈ W) (m7 : m.card = 7) (um : (users A S m).card = 11) :
    ∀ t ∈ W, 5 ≤ t.card := by
  intro t tW
  by_contra! small
  obtain ⟨F,FW,b,om⟩ := nom.eleven_triad h cap cov w w6 mW m7 um
  obtain ⟨K,_,_,ord,pack⟩ := none.six_split h cap cov (w.1 l lW) sz used
  have TK := triad_special h cov sz used (fun x hx xK => (ord x hx xK).1) w w6 lW
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (A \ W.biUnion id).card by
    rw [triad_three h cov w w6]; decide)
  obtain ⟨G,g,sub⟩ := pack ⟨x,TK hx⟩
  have GW : insert l G ⊆ W := fun k hk =>
    triad_common h cov w w6 ne hx hy (sub x (TK hx) hk) (sub y (TK hy) hk)
  have five : (insert l G).card = 5 := by rw [card_insert_of_notMem g.out,g.four]
  have tG : t ∉ insert l G := fun a => by
    rcases mem_insert.mp a with rfl | a
    · omega
    · have := g.long t a; omega
  have all : insert l G = W.erase t := eq_of_subset_of_card_le
    (fun k hk => mem_erase.mpr ⟨fun e => tG (e ▸ hk),GW hk⟩)
    (by rw [card_erase_of_mem tW]; omega)
  have BG : insert m F ⊆ insert l G := by
    rw [all]
    intro k hk
    refine mem_erase.mpr ⟨?_,insert_subset mW FW hk⟩
    rintro rfl
    rcases mem_insert.mp hk with rfl | hk
    · omega
    · have := b.six k hk
      have := card_le_card (inter_subset_left (s₁ := k) (s₂ := outer A S m))
      omega
  have cW : (W.biUnion id).card = 33 := by
    have := w.2
    rw [w6] at this
    simp only [tri] at this
    omega
  have cG : ((insert l G).biUnion id).card = 29 := by
    rw [g.union,card_sdiff_of_subset (show users A S l ⊆ A from filter_subset ..),h.1,used]
  obtain ⟨z,zW,zG⟩ := exists_mem_notMem_of_card_lt_card
    (show ((insert l G).biUnion id).card < (W.biUnion id).card by omega)
  have za : z ∈ A := by
    obtain ⟨k,hk,zk⟩ := mem_biUnion.mp zW
    exact (w.1 k hk).sub zk
  have zl : z ∈ users A S l := by
    by_contra n; exact zG (by rw [g.union]; exact mem_sdiff.mpr ⟨za,n⟩)
  have zm : z ∈ users A S m := by
    by_contra n
    exact zG (biUnion_subset_biUnion_of_subset_left _ BG
      (by rw [b.union]; exact mem_sdiff.mpr ⟨za,n⟩))
  have lm : l ≠ m := fun e => by rw [e] at sz; omega
  have three := om z zm zW l (mem_filter.mp zl).2 lm
  by_cases lF : l ∈ F
  · have := b.six l lF; omega
  have FG : insert m F = G := eq_of_subset_of_card_le (fun k hk =>
    (mem_insert.mp (BG hk)).resolve_left fun e => by
      rcases mem_insert.mp hk with r | r
      · exact lm (e ▸ r)
      · exact lF (e ▸ r)) (by rw [b.four,g.four])
  have cB : (G.biUnion id).card = 25 := by
    rw [← FG,b.union,card_sdiff_of_subset (show users A S m ⊆ A from filter_subset ..),h.1,um]
  rw [biUnion_insert] at cG
  have e := card_union_add_card_inter (id l) (G.biUnion id)
  have i : (l ∩ outer A S m).card ≤ (id l ∩ G.biUnion id).card := card_le_card fun y hy => by
    obtain ⟨yl,yD⟩ := mem_inter.mp hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp yD
    refine mem_inter.mpr ⟨yl,?_⟩
    rw [← FG,b.union]
    exact mem_sdiff.mpr ⟨ya,fun q => yn (mem_union_right _ q)⟩
  change (id l ∪ G.biUnion id).card = 29 at cG
  change _ + _ = l.card + _ at e
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K : Type*} [Field K]
theorem nine_profile (V : ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd : ∀ i, ∀ p ∈ V i, p.natDegree ≤ i) (up : ∀ i, Up (V i) ≤ V (i+1))
    (nine : ∑ i ∈ Finset.range 7, finrank K (V i) = 9) (six : ∃ p ∈ V 6, p.natDegree = 6) :
    5 ≤ finrank K (V 6) ∨ ∃ g : K[X], 2 ≤ g.natDegree ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i : ℕ) (h : 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at nine
  obtain ⟨p,hp,hp6⟩ := six
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  have h5 := step 5
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  refine or_iff_not_imp_left.mpr fun low => ?_
  have five : 0 < finrank K (V 5) ∧ finrank K (V 6) = finrank K (V 5) + 1 ∧
      finrank K (V 5) ≤ 4 := by omega
  have eq : Up (V 5) = V 6 := Submodule.eq_of_le_of_finrank_eq (up 5) (by
    have := growth (V 5) five.1 (bd 5)
    have : finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
    omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) five.1 (bd 5) (by rw [eq]; omega)
  have aux (q : K[X]) (hq : q ∈ V 6) : g ∣ q ∧ q.natDegree ≤ g.natDegree + finrank K (V 5) := by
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
open Finset MvPolynomial Module
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {l : Finset Point}
theorem triad_bent (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    {W : Finset (Finset Point)} (w : MaxUnion A W) (six : W.card = 6) {v : Equation}
    (nz : form v ≠ 0) (on : ∀ x ∈ A \ W.biUnion id, through v x) : False := by
  obtain ⟨x,y,z,xy,xz,yz,eT⟩ := card_eq_three.mp (triad_three h cov w six)
  have hx : x ∈ A \ W.biUnion id := by rw [eT]; simp
  have hy : y ∈ A \ W.biUnion id := by rw [eT]; simp
  have hz : z ∈ A \ W.biUnion id := by rw [eT]; simp
  have pv : proper v := by
    by_contra no
    simp only [proper,not_or,not_not] at no
    have q := on x hx
    simp only [through,no.1,no.2,zero_mul,zero_add] at q
    exact nz (by simp [form,no.1,no.2,q])
  have xa := (mem_sdiff.mp hx).1
  have WS := (w.off_users h cov (by omega)).2 x hx
  obtain ⟨c,lines,eq⟩ := cov x xa
  obtain ⟨t,ht⟩ : ∃ t, S x \ W = {t} := card_eq_one.mp (by
    rw [card_sdiff_of_subset WS]; omega)
  have tS : t ∈ S x := (mem_sdiff.mp (ht ▸ mem_singleton_self t)).1
  have side {p} (hp : p ∈ A \ W.biUnion id) (px : p ≠ x) : p ∈ t := by
    obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
    have : p ∈ (S x).biUnion id := by rw [eq]; exact mem_erase.mpr ⟨px,pa⟩
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp this
    have : k ∈ S x \ W := mem_sdiff.mpr ⟨hk,fun kW => pn (mem_biUnion.mpr ⟨k,kW,pk⟩)⟩
    rw [ht,mem_singleton] at this
    exact this ▸ pk
  obtain ⟨u,_,tu⟩ := lines t tS
  have th {p} (hp : p ∈ t) : through u p := by rw [tu] at hp; exact (mem_filter.mp hp).2
  refine user_off cov (mem_filter.mpr ⟨xa,tS⟩) ?_
  rw [tu]
  exact mem_filter.mpr ⟨xa,through_of_shared pv yz (on y hy) (on z hz) (th (side hy xy.symm))
    (th (side hz xz.symm)) (on x hx)⟩
theorem Free.nine_two (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (sz : l.card = 7) (few : (users A S l).card ≤ 9)
    {W : Fin 3 → Finset (Finset Point)} (w : ∀ i, MaxUnion A (W i)) (six : ∀ i, (W i).card = 6)
    (lW : ∀ i, l ∈ W i) (inj : Function.Injective W) : False := by
  let T := fun i => A \ (W i).biUnion id
  have hl := (w 0).1 l (lW 0)
  have TU (i) : T i ⊆ users A S l := fun x hx => mem_filter.mpr
    ⟨(mem_sdiff.mp hx).1,((w i).off_users h cov (by rw [six i]; decide)).2 x hx (lW i)⟩
  have dis (i j) (ne : i ≠ j) : Disjoint (T i) (T j) := disjoint_left.mpr fun x a b =>
    ne (inj (triad_meet (fun c => none _ (mem_inter.mpr ⟨lW i,lW j⟩) (by omega) (by omega)) h cov (w i)
      (w j) (six i) (six j) a b))
  have used : (users A S l).card = 9 := by
    refine le_antisymm few ?_
    have c := card_le_card (biUnion_subset.mpr fun i (_ : i ∈ (univ : Finset (Fin 3))) => TU i)
    rw [card_biUnion fun i _ j _ ne => dis i j ne,
      sum_congr rfl fun i _ => triad_three h cov (w i) (six i)] at c
    simpa using c
  have non : (users A S l).Nonempty := card_pos.mp (by omega)
  let D := A \ (l ∪ users A S l)
  obtain ⟨_,dep,_,count⟩ := line_rest h cov non
  have cD : D.card = 20 := by change _ + _ + D.card = 36 at count; omega
  obtain ⟨m,b,bd,up,top,sum,rk,poly,fac⟩ := users_growth h S cov hl non
  have s5 := sum 5
  have s6 := sum 6
  rw [sum_range_succ,s5,rk,used] at s6
  have r5 : finrank ℝ (I D 5) ≤ 4 := by
    rcases BinaryGrowth.nine_profile _ bd up (by rw [sum 6,rk,used]) poly with big | ⟨g,dg,dv⟩
    · change finrank ℝ (I D 5) + _ = 9 at s6
      omega
    · obtain ⟨X,cX,_,co⟩ := fac g dv
      have a := (none.common h cap cov (insert l X) (mem_insert_self ..)).2.1
        ((show 3 ≤ X.card by omega).trans (card_le_card (subset_insert ..)))
      have := card_le_card (show users A S l ⊆ A.filter fun x => insert l X ⊆ S x from fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1,insert_subset (mem_filter.mp hx).2 (co x hx)⟩)
      omega
  obtain ⟨F,Fn,dF,zF⟩ : ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 4 ∧ ∀ p ∈ D, valAt p F = 0 := by
    have r := pairing_rank (a := 2) (b := 4) dep
    change _ ≤ D.card + finrank ℝ (I D 2) + finrank ℝ (I D 4) at r
    simp only [tri] at r
    have pick {d : ℕ} (pos : 0 < finrank ℝ (I D d)) (le : d ≤ 4) :
        ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 4 ∧ ∀ p ∈ D, valAt p F = 0 := by
      have : Nontrivial ↥(I D d) := (finrank_pos_iff (R := ℝ)).mp pos
      obtain ⟨f,hf⟩ := exists_ne (0 : ↥(I D d))
      exact ⟨f.val.val,fun z => hf (Subtype.ext (Subtype.ext z)),(deg_mem f.val).trans le,
        mem_I.mp f.2⟩
    by_cases q : 0 < finrank ℝ (I D 2)
    · exact pick q (by decide)
    · exact pick (d := 4) (by omega) le_rfl
  obtain ⟨u,hu⟩ := eqs_exist A
  let H := fun i => lp u ((W i).erase l)
  have ln (i) : ∀ t ∈ (W i).erase l, IsLine A t := fun t ht => (w i).1 t (mem_of_mem_erase ht)
  have dH (i) : (H i).totalDegree ≤ 5 := by
    refine (partner_product fun t ht => (hu t (ln i t ht)).1).le.trans ?_
    rw [card_erase_of_mem (lW i),six i]
  have H0 (i) {p} (pa : p ∈ A) (pl : p ∉ l) (pT : p ∉ T i) : valAt p (H i) = 0 := by
    refine (hu.zero (ln i) pa).mpr ?_
    have : p ∈ (W i).biUnion id := by by_contra n; exact pT (mem_sdiff.mpr ⟨pa,n⟩)
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp this
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => pl (e ▸ pt),ht⟩,pt⟩
  have H1 (i) {p} (hp : p ∈ T i) : valAt p (H i) ≠ 0 := fun z => by
    obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
    exact pn (biUnion_subset_biUnion_of_subset_left _ (erase_subset ..)
      ((hu.zero (ln i) pa).mp z))
  have off {i p} (hp : p ∈ T i) : p ∈ A ∧ p ∉ l := ⟨(mem_sdiff.mp hp).1,user_off cov (TU i hp)⟩
  have HD (i) (p) (hp : p ∈ D) : valAt p (H i) = 0 := by
    obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
    rw [mem_union,not_or] at pn
    exact H0 i pa pn.1 fun q => pn.2 (TU i q)
  have relation (i j : Fin 3) : ∃ (v : Equation) (a c : ℝ), ¬ (a = 0 ∧ c = 0) ∧
      ∀ p, a * valAt p (H i) + c * valAt p (H j) = valAt p F * valAt p (form v) := by
    let f : (DSpace 1 × (ℝ × ℝ)) →ₗ[ℝ] Curve := (mulBy F 1).coprod
      ((LinearMap.toSpanSingleton ℝ Curve (H i)).coprod (LinearMap.toSpanSingleton ℝ Curve (H j)))
    have val (x : DSpace 1 × (ℝ × ℝ)) : f x = F * x.1.val + (x.2.1 • H i + x.2.2 • H j) := rfl
    have rng : LinearMap.range f ≤ (I D 5).map (DSpace 5).subtype := by
      rintro _ ⟨x,rfl⟩
      have dx : (f x).totalDegree ≤ 5 := by
        rw [val]
        refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans (max_le ?_ ?_)))
        · exact (totalDegree_mul _ _).trans (by have := deg_mem x.1; omega)
        · exact (totalDegree_smul_le _ _).trans (dH i)
        · exact (totalDegree_smul_le _ _).trans (dH j)
      refine ⟨⟨f x,(mem_restrictTotalDegree _ _ _).mpr dx⟩,mem_I.mpr fun p hp => ?_,rfl⟩
      change valAt p (f x) = 0
      rw [val,map_add,map_add,map_mul,map_smul,map_smul,zF p hp,HD i p hp,HD j p hp]
      simp
    have no : ¬ Function.Injective f := fun q => by
      have a := LinearMap.finrank_range_of_inj q
      have b := Submodule.finrank_mono rng
      have dom : finrank ℝ (DSpace 1 × (ℝ × ℝ)) = 5 := by
        rw [finrank_prod,finrank_prod,dim_space,finrank_self]
      have im := (Submodule.finrank_map_subtype_eq (DSpace 5) (I D 5)).le.trans r5
      have := dom.symm.le.trans (a.symm.le.trans (b.trans im))
      omega
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at no
    push Not at no
    obtain ⟨⟨y,a,c⟩,hx,xn⟩ := no
    have e := (val (y,a,c)).symm.trans (LinearMap.mem_ker.mp hx)
    obtain ⟨v,hv⟩ := linear_form (deg_mem y)
    refine ⟨v,-a,-c,fun ⟨a0,c0⟩ => xn ?_,fun p => ?_⟩
    · have a0 := neg_eq_zero.mp a0
      have c0 := neg_eq_zero.mp c0
      subst a0 c0
      simp only [zero_smul,add_zero] at e
      rw [Prod.mk_eq_zero]
      exact ⟨Subtype.ext ((mul_eq_zero.mp e).resolve_left Fn),rfl⟩
    · have := congrArg (valAt p) e
      simp only [map_add,map_mul,map_smul,map_zero,smul_eq_mul,hv] at this
      linear_combination -this
  have ne3 (k : Fin 3) : (T k).Nonempty := card_pos.mp (by
    have := triad_three h cov (w k) (six k)
    change 0 < (A \ (W k).biUnion id).card
    omega)
  have good (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      ¬ ∀ p ∈ T k, valAt p F ≠ 0 := by
    intro g
    obtain ⟨v,a,c,ac,eq⟩ := relation i j
    refine triad_bent h cov (w k) (six k) (v := v) (fun z => ac ?_) fun p hp => ?_
    · have at' {i' j' : Fin 3} (ne : i' ≠ j') {r s : ℝ} (e : ∀ p, r * valAt p (H i') +
          s * valAt p (H j') = valAt p F * valAt p (form v)) : r = 0 := by
        obtain ⟨p,hp⟩ := ne3 i'
        have q := e p
        rw [z,map_zero,mul_zero,H0 j' (off hp).1 (off hp).2
          (disjoint_left.mp (dis i' j' ne) hp),mul_zero,add_zero] at q
        exact (mul_eq_zero.mp q).resolve_right (H1 i' hp)
      exact ⟨at' ij eq,at' ij.symm fun p => by rw [add_comm]; exact eq p⟩
    · have q := eq p
      rw [H0 i (off hp).1 (off hp).2 (disjoint_left.mp (dis k i ik.symm) hp),
        H0 j (off hp).1 (off hp).2 (disjoint_left.mp (dis k j jk.symm) hp),
        mul_zero,mul_zero,add_zero] at q
      exact (form_through ..).mp ((mul_eq_zero.mp q.symm).resolve_left (g p hp))
  obtain ⟨v,a,c,ac,eq⟩ := relation 0 1
  by_cases a0 : a = 0
  · have c0 : c ≠ 0 := fun e => ac ⟨a0,e⟩
    refine good 0 2 1 (by decide) (by decide) (by decide) fun p hp z => ?_
    have q := eq p
    rw [a0,z,zero_mul,zero_mul,zero_add] at q
    exact (mul_ne_zero c0 (H1 1 hp)) q
  · refine good 1 2 0 (by decide) (by decide) (by decide) fun p hp z => ?_
    have q := eq p
    rw [z,zero_mul,H0 1 (off hp).1 (off hp).2 (disjoint_left.mp (dis 0 1 (by decide)) hp),
      mul_zero,add_zero] at q
    exact (mul_ne_zero a0 (H1 0 hp)) q
section
variable (none : NoUnion A) {m : Finset Point} {W : Finset (Finset Point)}
include none
end
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {x : Point}
theorem NoUnion.special_pair (none : NoUnion A) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hx : x ∈ A) {l m : Finset Point} (ne : l ≠ m)
    (l7 : l.card = 7) (m7 : m.card = 7) (ul : (users A S l).card = 11)
    (um : (users A S m).card = 11) {F G : Finset (Finset Point)} (bF : Block A S l F)
    (bG : Block A S m G) (sF : insert l F ⊆ S x) (sG : insert m G ⊆ S x) :
    6 ≤ ((S x).filter fun t => 6 ≤ t.card).card := by
  have long {k H t} (b : Block A S k H) (k7 : k.card = 7) (ht : t ∈ insert k H) : 6 ≤ t.card := by
    rcases mem_insert.mp ht with rfl | ht
    · omega
    · rw [← b.six t ht]; exact card_le_card inter_subset_left
  have V : insert l F ∪ insert m G ⊆ (S x).filter fun t => 6 ≤ t.card := union_subset
    (fun t ht => mem_filter.mpr ⟨sF ht,long bF l7 ht⟩)
    (fun t ht => mem_filter.mpr ⟨sG ht,long bG m7 ht⟩)
  refine le_trans ?_ (card_le_card V)
  by_contra! few
  obtain ⟨c7,lines,_⟩ := cov x hx
  obtain ⟨E,VE,ES,E5⟩ := exists_subsuperset_card_eq (union_subset sF sG)
    (show _ ≤ 5 by omega) (by omega)
  have le := union_lines_capacity h (by omega) fun t ht => lines t (ES ht)
  have EA : E.biUnion id ⊆ A := biUnion_subset.mpr fun t ht => (lines t (ES ht)).sub
  have off : 7 ≤ (A \ E.biUnion id).card := by
    rw [card_sdiff_of_subset EA,h.1]
    rw [E5] at le
    simp only [tri] at le
    by_contra! k
    exact none E (by omega) (by omega) ⟨fun t ht => lines t (ES ht),by
      rw [E5]; simp only [tri]; omega⟩
  have use {k H} (b : Block A S k H) (HE : insert k H ⊆ E) {y} (hy : y ∈ A \ E.biUnion id) :
      y ∈ users A S k := by
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    by_contra n
    have : y ∈ (insert k H).biUnion id := by rw [b.union]; exact mem_sdiff.mpr ⟨ya,n⟩
    exact yn (biUnion_subset_biUnion_of_subset_left _ HE this)
  have := card_le_card fun y hy => mem_inter.mpr
    ⟨use bF (subset_union_left.trans VE) hy,use bG (subset_union_right.trans VE) hy⟩
  have := none.eleven_four h cap cov ne l7 m7 ul um
  omega
theorem four_sets {B a b c d : Finset Point} (aB : a ⊆ B) (bB : b ⊆ B) (cB : c ⊆ B) (dB : d ⊆ B)
    (big : 12 ≤ a.card ∧ 12 ≤ b.card ∧ 12 ≤ c.card ∧ 12 ≤ d.card)
    (ab : (a ∩ b).card ≤ 3) (ac : (a ∩ c).card ≤ 3) (ad : (a ∩ d).card ≤ 3)
    (bc : (b ∩ c).card ≤ 3) (bd : (b ∩ d).card ≤ 3) (cd : (c ∩ d).card ≤ 3) : 30 ≤ B.card := by
  have s := card_le_card (union_subset (union_subset (union_subset aB bB) cB) dB)
  have e1 := card_union_add_card_inter a b
  have e2 := card_union_add_card_inter (a ∪ b) c
  have e3 := card_union_add_card_inter (a ∪ b ∪ c) d
  rw [union_inter_distrib_right] at e2
  rw [union_inter_distrib_right,union_inter_distrib_right] at e3
  have f2 := card_union_le (a ∩ c) (b ∩ c)
  have f3 := card_union_le (a ∩ d ∪ b ∩ d) (c ∩ d)
  have f4 := card_union_le (a ∩ d) (b ∩ d)
  omega
theorem thin_ordinary (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y)) (hx : x ∈ A)
    {p q : Finset Point} (hp : p ∈ S x) (hq : q ∈ S x) (pq : p ≠ q) (p3 : p.card = 3)
    (q3 : q.card = 3) {H : Finset (Finset Point)} (sub : H ⊆ S x)
    (heavy : ∀ l ∈ H, l.card = 7 ∧ (users A S l).card = 11 ∧ Ordinary A S l x) : H.card ≤ 3 := by
  by_contra! big
  let P := p ∪ q
  let B := (A.erase x) \ P
  have P6 : P.card ≤ 6 := (card_union_le p q).trans (by omega)
  have one {l} (hl : l ∈ H) : P ⊆ outer A S l ∧ 6 ≤ P.card ∧ (outer A S l).card = 18 ∧
      outer A S l ⊆ A.erase x := by
    obtain ⟨l7,ul,ol⟩ := heavy l hl
    have xl : x ∈ users A S l := mem_filter.mpr ⟨hx,sub hl⟩
    have c18 : (outer A S l).card = 18 := (eleven_cubic h cov l7 ul).1
    have ins {t} (ht : t ∈ S x) (t3 : t.card = 3) : t ⊆ outer A S l := by
      have := ol t ht (fun e => by rw [e] at t3; omega)
      exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    refine ⟨union_subset (ins hp p3) (ins hq q3),?_,c18,fun y hy => ?_⟩
    · obtain ⟨_,l6,s⟩ := cover_rest cov xl
      let R := (((S x).erase l).erase p).erase q
      have pl : p ∈ (S x).erase l := mem_erase.mpr ⟨fun e => by rw [e] at p3; omega,hp⟩
      have ql : q ∈ (S x).erase l := mem_erase.mpr ⟨fun e => by rw [e] at q3; omega,hq⟩
      have R4 : R.card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,ql⟩),card_erase_of_mem pl,l6]
      have s' : outer A S l ⊆ P ∪ R.biUnion fun t => t ∩ outer A S l := by
        intro y hy
        obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (s hy)
        by_cases tp : t = p
        · exact mem_union_left _ (mem_union_left _ (tp ▸ yt))
        by_cases tq : t = q
        · exact mem_union_left _ (mem_union_right _ (tq ▸ yt))
        exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨tq,mem_erase.mpr ⟨tp,ht⟩⟩,
          mem_inter.mpr ⟨yt,hy⟩⟩)
      have c := (card_le_card s').trans (card_union_le _ _)
      have e := card_biUnion_le_card_mul R (fun t => t ∩ outer A S l) 3 fun t ht => by
        obtain ⟨tl,tS⟩ := mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase ht))
        exact (ol t tS tl).le
      omega
    · obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun e => yn (mem_union_right _ (e ▸ xl)),ya⟩
  have size {l} (hl : l ∈ H) : 12 ≤ (outer A S l \ P).card := by
    obtain ⟨s,_,c,_⟩ := one hl
    rw [card_sdiff_of_subset s]; omega
  have into {l} (hl : l ∈ H) : outer A S l \ P ⊆ B := sdiff_subset_sdiff (one hl).2.2.2 subset_rfl
  have pair {l m} (hl : l ∈ H) (hm : m ∈ H) (ne : l ≠ m) :
      ((outer A S l \ P) ∩ (outer A S m \ P)).card ≤ 3 := by
    obtain ⟨l7,ul,ol⟩ := heavy l hl
    obtain ⟨m7,um,om⟩ := heavy m hm
    have nine : (outer A S l ∩ outer A S m).card ≤ 9 := (eleven_pair h cov ne l7 m7 ul um
      (mem_filter.mpr ⟨hx,sub hl⟩) (mem_filter.mpr ⟨hx,sub hm⟩) ol om).2 ⟨p,hp,q,hq,pq,p3,q3⟩
    have e : (outer A S l \ P) ∩ (outer A S m \ P) = (outer A S l ∩ outer A S m) \ P := by
      ext y; simp only [mem_inter,mem_sdiff]; tauto
    rw [e,card_sdiff_of_subset (subset_inter (one hl).1 (one hm).1)]
    have := (one hl).2.1
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨b,c,d,hb,hc,hd,bc,bd,cd⟩ := two_lt_card_iff.mp (show 2 < (H.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨da,hd⟩ := mem_erase.mp hd
  have f := four_sets (into ha) (into hb) (into hc) (into hd) ⟨size ha,size hb,size hc,size hd⟩
    (pair ha hb ba.symm) (pair ha hc ca.symm) (pair ha hd da.symm) (pair hb hc bc) (pair hb hd bd)
    (pair hc hd cd)
  have := (one ha).2.1
  rw [card_sdiff_of_subset ((one ha).1.trans (one ha).2.2.2),card_erase_of_mem hx,h.1] at f
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7.FreeCount
structure Charge where
  N : ℕ
  ν : ℕ
  w : ℕ
  s : ℕ
  q : ℕ
  u4 : ℕ
  t5 : ℕ
  t6 : ℕ
  ts : ℕ
  t7 : ℕ
  th : ℕ
  π : ℕ
  δ : ℕ
def pairs (thin : Bool) (o k : ℕ) : ℕ :=
  (cond thin 2 1)*(o*(o-1)/2) + 2*(o*k) + k*(k-1)/2
def gain (D : ℕ) : ℕ := 3*(D/3*(D/3-1)/2) + D%3*(D/3) + 9 - 2*D
structure Good (c : Charge) (h t : ℕ) : Prop where
  four_two : 2*c.w ≤ 7*c.N
  four_three : 3*c.w ≤ 7*c.N + c.u4
  five : 4*c.w + c.t5 ≤ 13*c.N
  six : 6*c.w + 2*c.t6 ≤ 20*c.N
  star : 7*c.s + c.ts ≤ 20*c.N
  heavy : c.q ≤ c.w
  node : ∀ n r a o k : ℕ, n + r + a + o + k = 7 → n ≤ 2 → (n = 2 → o ≤ 3 ∧ k ≤ 1) → o + k ≤ h →
    c.ν ≤ 2*c.N*n + r*c.w + a*c.s + (o+k)*c.q + c.π*pairs (Nat.beq n 2) o k +
      cond (Nat.beq n 2 && Nat.ble 1 a) c.ts 0
  triad : ∀ n4 n5 m6 a m7 v D e : ℕ, n4 + n5 + m6 + a + m7 + v = 6 → n4 ≤ 2 → v ≤ 2 → e ≤ 3 →
    33 ≤ 4*n4 + 5*n5 + 6*(m6+a) + 7*(m7+v) → (v = 2 → n4 = 0 ∧ n5 = 0) →
    (1 ≤ v → 1 ≤ a → n4 = 0) → D + (m7+v) = t + e →
    3*c.ν + c.u4*n4 ≤ 3*((n4+n5+m6+m7)*c.w + a*c.s + v*c.q) + n5*c.t5 + m6*c.t6 + a*c.ts +
      m7*c.t7 + v*c.th + 3*(c.π*(v*(v-1)/2)) + e*c.q + c.δ*gain D
  total : 623*c.N + (9*c.w+2*c.t7)*(t-h) + (11*c.q+c.th)*h + 2*(h*(h-1))*c.π +
    c.δ*(t*(t-1)/2+108) < 36*c.ν + 28*c.N*t + 14*c.δ*t
def below (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k r => and (f k) r) n
theorem below_spec {f : ℕ → Bool} : ∀ {n : ℕ}, below n f = true → ∀ k < n, f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n+1, h, k, hk => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (show (f n && below n f) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l | rfl
    · exact below_spec b k l
    · exact a
def lineOk (c : Charge) : Bool :=
  Nat.ble (2*c.w) (7*c.N) && Nat.ble (3*c.w) (7*c.N+c.u4) && Nat.ble (4*c.w+c.t5) (13*c.N) &&
  Nat.ble (6*c.w+2*c.t6) (20*c.N) && Nat.ble (7*c.s+c.ts) (20*c.N) && Nat.ble c.q c.w
def nodeOk (c : Charge) (h : ℕ) : Bool :=
  below 3 fun n => below (8-n) fun a => below (8-n-a) fun o => below (8-n-a-o) fun k =>
    (Nat.beq n 2 && (Nat.ble 4 o || Nat.ble 2 k)) || Nat.ble (h+1) (o+k) ||
    Nat.ble c.ν (2*c.N*n + (7-n-a-o-k)*c.w + a*c.s + (o+k)*c.q + c.π*pairs (Nat.beq n 2) o k +
      cond (Nat.beq n 2 && Nat.ble 1 a) c.ts 0)
def triadOk (c : Charge) (t₁ t₂ : ℕ) : Bool :=
  below 3 fun n4 => below (7-n4) fun n5 => below 3 fun v => below (7-n4-n5-v) fun a =>
    below (7-n4-n5-v-a) fun m6 =>
    let m7 := 6-n4-n5-v-a-m6
    Nat.ble (4*n4+5*n5+6*(m6+a)+7*(m7+v)) 32 || Nat.ble 7 (n4+n5+v+a+m6) ||
    (Nat.beq v 2 && Nat.ble 1 (n4+n5)) || (Nat.ble 1 v && Nat.ble 1 a && Nat.ble 1 n4) ||
    let L := 3*c.ν + c.u4*n4
    let R := 3*((n4+n5+m6+m7)*c.w + a*c.s + v*c.q) + n5*c.t5 + m6*c.t6 + a*c.ts +
      m7*c.t7 + v*c.th + 3*(c.π*(v*(v-1)/2))
    Nat.ble L R || below 4 fun e => below (t₂+1-t₁) fun i =>
      Nat.ble L (R + e*c.q + c.δ*gain (t₁+i+e-(m7+v)))
def totalOk (c : Charge) (h₁ h₂ t₁ t₂ : ℕ) : Bool :=
  below (t₂+1-t₁) fun i => below (h₂+1-h₁) fun j => Nat.ble (t₁+i+1) (h₁+j) ||
    Nat.ble (623*c.N + (9*c.w+2*c.t7)*(t₁+i-(h₁+j)) + (11*c.q+c.th)*(h₁+j) +
      2*((h₁+j)*(h₁+j-1))*c.π + c.δ*((t₁+i)*(t₁+i-1)/2+108) + 1)
      (36*c.ν + 28*c.N*(t₁+i) + 14*c.δ*(t₁+i))
def ok (c : Charge) (h₁ h₂ t₁ t₂ : ℕ) : Bool :=
  lineOk c && nodeOk c h₂ && triadOk c t₁ t₂ && totalOk c h₁ h₂ t₁ t₂
theorem ok_spec {c : Charge} {h₁ h₂ t₁ t₂ : ℕ} (k : ok c h₁ h₂ t₁ t₂ = true) {h t : ℕ}
    (a : h₁ ≤ h) (b : h ≤ h₂) (a' : t₁ ≤ t) (b' : t ≤ t₂) (le : h ≤ t) : Good c h t := by
  simp only [ok,Bool.and_eq_true] at k
  obtain ⟨⟨⟨l,n⟩,tr⟩,tot⟩ := k
  simp only [lineOk,Bool.and_eq_true,Nat.ble_eq] at l
  obtain ⟨⟨⟨⟨⟨l1,l2⟩,l3⟩,l4⟩,l5⟩,l6⟩ := l
  refine ⟨l1,l2,l3,l4,l5,l6,?_,?_,?_⟩
  · intro n' r a o k sum n2 thin few
    have z := below_spec (below_spec (below_spec (below_spec n n' (by omega)) a (by omega)) o
      (by omega)) k (by omega)
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at z
    rw [show 7-n'-a-o-k = r by omega] at z
    rcases z with (⟨e,z⟩ | z) | z
    · have := thin (Nat.eq_of_beq_eq_true e); omega
    · omega
    · exact z
  · intro n4 n5 m6 a m7 v D e sum f2 v2 e3 size two mix inc
    have z := below_spec (below_spec (below_spec (below_spec (below_spec tr n4 (by omega)) n5
      (by omega)) v (by omega)) a (by omega)) m6 (by omega)
    dsimp only at z
    rw [show 6-n4-n5-v-a-m6 = m7 by omega] at z
    simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at z
    rcases z with (((z | z) | ⟨z,y⟩) | ⟨⟨z,y⟩,x⟩) | z | z
    · omega
    · omega
    · have := two (Nat.eq_of_beq_eq_true z); omega
    · have := mix z y; omega
    · exact z.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · have y := below_spec (below_spec z e (by omega)) (t-t₁) (by omega)
      rw [show t₁+(t-t₁)+e-(m7+v) = D by omega] at y
      exact Nat.le_of_ble_eq_true y
  · have z := below_spec (below_spec tot (t-t₁) (by omega)) (h-h₁) (by omega)
    rw [show t₁+(t-t₁) = t by omega,show h₁+(h-h₁) = h by omega] at z
    simp only [Bool.or_eq_true,Nat.ble_eq] at z
    exact z.resolve_left (by omega)
def c₀ : Charge := ⟨18,314,50,47,44,24,34,30,31,26,30,2,0⟩
def c₁ : Charge := ⟨78,1330,220,213,163,114,134,120,69,120,69,16,0⟩
def c₂ : Charge := ⟨78,1314,216,209,170,102,150,132,97,132,0,10,0⟩
def c₃ : Charge := ⟨120,2027,334,322,267,162,224,198,146,198,0,13,0⟩
def c₄ : Charge := ⟨60,1036,172,161,141,96,92,84,73,107,0,5,23⟩
def c₅ : Charge := ⟨36,661,107,99,95,69,40,39,27,72,15,3,39⟩
def c₆ : Charge := ⟨24,428,72,66,59,48,24,24,18,41,1,2,29⟩
def c₇ : Charge := ⟨12,216,36,33,30,24,12,12,9,11,1,1,32⟩
def c₈ : Charge := ⟨96,1734,307,267,243,249,20,39,51,87,0,6,106⟩
def c₉ : Charge := ⟨240,4328,780,668,614,660,0,60,124,142,0,11,112⟩
theorem ok₀ : ok c₀ 0 4 0 16 = true := by decide
theorem ok₁ : ok c₁ 5 7 5 12 = true := by decide
theorem ok₂ : ok c₂ 8 10 8 12 = true := by decide
theorem ok₃ : ok c₃ 8 11 8 11 = true := by decide
theorem ok₄ : ok c₄ 10 12 12 12 = true := by decide
theorem ok₅ : ok c₅ 2 7 13 13 = true := by decide
theorem ok₆ : ok c₆ 8 13 13 13 = true := by decide
theorem ok₇ : ok c₇ 0 9 14 16 = true := by decide
theorem ok₈ : ok c₈ 8 15 14 15 = true := by decide
theorem ok₉ : ok c₉ 10 16 16 16 = true := by decide
theorem charge_exists {h t : ℕ} (le : h ≤ t) (top : t ≤ 16) : ∃ c, Good c h t := by
  by_cases h4 : h ≤ 4
  · exact ⟨_,ok_spec ok₀ (by omega) h4 (by omega) top le⟩
  by_cases t14 : 14 ≤ t
  · by_cases h9 : h ≤ 9
    · exact ⟨_,ok_spec ok₇ (by omega) h9 t14 top le⟩
    by_cases t16 : t = 16
    · exact ⟨_,ok_spec ok₉ (by omega) (by omega) (by omega) (by omega) le⟩
    · exact ⟨_,ok_spec ok₈ (by omega) (by omega) t14 (by omega) le⟩
  by_cases t13 : t = 13
  · by_cases h7 : h ≤ 7
    · exact ⟨_,ok_spec ok₅ (by omega) h7 (by omega) (by omega) le⟩
    · exact ⟨_,ok_spec ok₆ (by omega) (by omega) (by omega) (by omega) le⟩
  by_cases h7 : h ≤ 7
  · exact ⟨_,ok_spec ok₁ (by omega) h7 (by omega) (by omega) le⟩
  by_cases h10 : h ≤ 10
  · exact ⟨_,ok_spec ok₂ (by omega) h10 (by omega) (by omega) le⟩
  by_cases t11 : t ≤ 11
  · exact ⟨_,ok_spec ok₃ (by omega) (by omega) (by omega) t11 le⟩
  · exact ⟨_,ok_spec ok₄ (by omega) (by omega) (by omega) (by omega) le⟩
end OMA.S_g_gasca_maeztu_7.FreeCount
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset FreeCount
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {x : Point} {l m : Finset Point}
  {W : Finset (Finset Point)}
def Heavy (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) : Prop :=
  l.card = 7 ∧ (users A S l).card = 11
def Star (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) : Prop :=
  l.card = 6 ∧ (users A S l).card = 7
def SixUnion (A : Finset Point) (W : Finset (Finset Point)) : Prop := MaxUnion A W ∧ W.card = 6
def Thin3 (S : Point → Finset (Finset Point)) (x : Point) : Prop :=
  ((S x).filter fun t => t.card = 3).card = 2
theorem Thin3.two (th : Thin3 S x) : ∃ s ∈ S x, ∃ t ∈ S x, s ≠ t ∧ s.card = 3 ∧ t.card = 3 := by
  obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp (show 1 < _ by rw [th]; decide)
  obtain ⟨hs,s3⟩ := mem_filter.mp hs
  obtain ⟨ht,t3⟩ := mem_filter.mp ht
  exact ⟨s,hs,t,ht,ne,s3,t3⟩
theorem Free.heavy_one (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hv : Heavy A S l) {V : Finset (Finset Point)}
    (w : SixUnion A W) (v : SixUnion A V) (lW : l ∈ W) (lV : l ∈ V) : W = V := by
  by_contra ne
  obtain ⟨_,_,_,ord⟩ := none.eleven_triad h cap cov w.1 w.2 lW hv.1 hv.2
  obtain ⟨F,FV,b,_⟩ := none.eleven_triad h cap cov v.1 v.2 lV hv.1 hv.2
  have w6 := w.2
  have v6 := v.2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ V.biUnion id).card by
    rw [triad_three h cov v.1 v.2]; decide)
  have VS := (v.1.off_users h cov (by omega)).2 x hx
  have xa := (mem_sdiff.mp hx).1
  have xW : x ∈ W.biUnion id := by
    by_contra n
    exact ne (triad_meet (fun c => none _ (mem_inter.mpr ⟨lW,lV⟩) (by omega) (by omega)) h cov w.1
      v.1 w.2 v.2 (mem_sdiff.mpr ⟨xa,n⟩) hx)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < F.card by rw [b.three]; decide)
  have := ord x (mem_filter.mpr ⟨xa,VS lV⟩) xW t (VS (FV ht)) (fun e => b.out (e ▸ ht))
  have := b.six t ht
  omega
theorem Free.four_triad (none : Free A l) (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hl : IsLine A l) (l4 : l.card = 4) (u3 : (users A S l).card = 3) :
    ∃ W, l ∈ W ∧ SixUnion A W := by
  obtain ⟨W,lW,m,c,_⟩ := short_caps h cov hl (by omega) (by unfold BinaryGrowth.Excess; omega)
  refine ⟨W,lW,m,?_⟩
  by_contra n
  exact none W lW (by omega) (by omega) m
theorem NoUnion.union_cap (none : NoUnion A) (h : IsGC 7 A) (lo : 3 ≤ W.card) (hi : W.card ≤ 5)
    (lines : ∀ t ∈ W, IsLine A t) : (W.biUnion id).card + tri (7-W.card) ≤ 35 := by
  have := union_lines_capacity h (by omega) lines
  by_contra! k
  exact none W lo hi ⟨lines,by omega⟩
theorem split_union {F R : Finset (Finset Point)} (RF : R ⊆ F) {k : ℕ} (sm : ∀ t ∈ R, t.card ≤ k) :
    (F \ R).card = F.card - R.card ∧
      (F.biUnion id).card ≤ ((F \ R).biUnion id).card + R.card*k := by
  refine ⟨card_sdiff_of_subset RF,?_⟩
  have e : F.biUnion id = (F \ R).biUnion id ∪ R.biUnion id := by
    rw [← union_biUnion,sdiff_union_of_subset RF]
  rw [e]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ sm) _)
theorem NoUnion.three_few (none : NoUnion A) (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (hx : x ∈ A) : ((S x).filter fun t => t.card = 3).card ≤ 2 := by
  by_contra! big
  obtain ⟨c7,lines,eq⟩ := cov x hx
  obtain ⟨R,RF,R3⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
  obtain ⟨c,u⟩ := split_union (RF.trans (filter_subset ..)) (k := 3)
    fun t ht => (mem_filter.mp (RF ht)).2.le
  have p := none.union_cap h (W := S x \ R) (by omega) (by omega)
    fun t ht => lines t (mem_sdiff.mp ht).1
  rw [eq,card_erase_of_mem hx,h.1,R3] at u
  rw [c,c7,R3] at p
  simp only [tri] at p
  omega
theorem NoUnion.triad_sizes (none : NoUnion A) (h : IsGC 7 A) (w : SixUnion A W) :
    (∀ t ∈ W, 4 ≤ t.card) ∧ (W.filter fun t => t.card = 4).card ≤ 2 ∧ 33 ≤ ∑ t ∈ W, t.card := by
  obtain ⟨⟨lines,cW⟩,six⟩ := w
  rw [six] at cW
  simp only [tri] at cW
  refine ⟨fun t ht => ?_,?_,?_⟩
  · by_contra! small
    obtain ⟨c,u⟩ := split_union (singleton_subset_iff.mpr ht) (k := 3)
      fun s hs => by rw [mem_singleton.mp hs]; omega
    rw [card_singleton] at c u
    have p := none.union_cap h (W := W \ {t}) (by omega) (by omega)
      fun t ht => lines t (mem_sdiff.mp ht).1
    rw [c,six] at p
    simp only [tri] at p
    omega
  · by_contra! big
    obtain ⟨R,RF,R3⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
    obtain ⟨c,u⟩ := split_union (RF.trans (filter_subset ..)) (k := 4)
      fun t ht => (mem_filter.mp (RF ht)).2.le
    have p := none.union_cap h (W := W \ R) (by omega) (by omega)
      fun t ht => lines t (mem_sdiff.mp ht).1
    rw [c,six,R3] at p
    simp only [tri] at p
    omega
  · have : (W.biUnion id).card ≤ ∑ t ∈ W, t.card := card_biUnion_le
    omega
theorem long_factors (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y)) (hx : x ∈ A)
    (out : ∀ W, SixUnion A W → x ∉ A \ W.biUnion id) : ∀ t ∈ S x, 3 ≤ t.card := by
  intro t ht
  by_contra! small
  obtain ⟨m,xT,_⟩ := short_use h cov hx ht (by omega)
  exact out _ ⟨m,by rw [card_erase_of_mem ht,(cov x hx).1]⟩ xT
theorem Free.special_block (none : Free A l) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hv : Heavy A S l) (hx : x ∈ users A S l)
    (no : ¬ Ordinary A S l x) : ∃ F, Block A S l F ∧ insert l F ⊆ S x := by
  obtain ⟨K,_,_,ord,FK⟩ := none.eleven h cap cov hv.1 hv.2
  have xK : x ∈ K := by by_contra n; exact no (ord x hx n)
  obtain ⟨F,b,sub⟩ := FK ⟨x,xK⟩
  exact ⟨F,b,sub x xK⟩
theorem NoUnion.thin_limits (none : NoUnion A) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hx : x ∈ A) (th : Thin3 S x) :
    (((S x).filter (Heavy A S)).filter fun l => Ordinary A S l x).card ≤ 3 ∧
    (((S x).filter (Heavy A S)).filter fun l => ¬ Ordinary A S l x).card ≤ 1 := by
  constructor
  · obtain ⟨p,hp,q,hq,pq,p3,q3⟩ := th.two
    refine thin_ordinary h cov hx hp hq pq p3 q3 ((filter_subset ..).trans (filter_subset ..))
      fun l hl => ?_
    obtain ⟨hl,o⟩ := mem_filter.mp hl
    have hv := (mem_filter.mp hl).2
    exact ⟨hv.1,hv.2,o⟩
  · by_contra! two
    obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp two
    obtain ⟨hl,ol⟩ := mem_filter.mp hl
    obtain ⟨hm,om⟩ := mem_filter.mp hm
    obtain ⟨lS,vl⟩ := mem_filter.mp hl
    obtain ⟨mS,vm⟩ := mem_filter.mp hm
    obtain ⟨F,bF,sF⟩ := (none.free l).special_block h cap cov vl (mem_filter.mpr ⟨hx,lS⟩) ol
    obtain ⟨G,bG,sG⟩ := (none.free m).special_block h cap cov vm (mem_filter.mpr ⟨hx,mS⟩) om
    have six := none.special_pair h cap cov hx ne vl.1 vm.1 vl.2 vm.2 bF bG sF sG
    have dis : Disjoint ((S x).filter fun t => 6 ≤ t.card) ((S x).filter fun t => t.card = 3) :=
      disjoint_filter.mpr fun t _ a b => by omega
    have c := card_le_card (union_subset (filter_subset (fun t : Finset Point => 6 ≤ t.card) (S x))
      (filter_subset (fun t : Finset Point => t.card = 3) (S x)))
    rw [card_union_of_disjoint dis,(cov x hx).1] at c
    unfold Thin3 at th
    omega
def wt (A : Finset Point) (S : Point → Finset (Finset Point)) (x : Point) (l m : Finset Point) :
    ℕ :=
  if Ordinary A S l x then if Ordinary A S m x then if Thin3 S x then 2 else 1 else 2
  else if Ordinary A S m x then 2 else 1
theorem Free.pair_weight (none : Free A l) (nom : Free A m) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (ne : l ≠ m) (vl : Heavy A S l) (vm : Heavy A S m) :
    ∑ x ∈ users A S l ∩ users A S m, wt A S x l m ≤ 4 := by
  have n4 := none.eleven_four nom h cap cov ne vl.1 vm.1 vl.2 vm.2
  by_cases one : ∀ x ∈ users A S l ∩ users A S m, wt A S x l m ≤ 1
  · have := sum_le_card_nsmul _ _ 1 one
    rw [smul_eq_mul] at this
    omega
  push Not at one
  obtain ⟨x,hx,big⟩ := one
  obtain ⟨xl,xm⟩ := mem_inter.mp hx
  have n2 : (users A S l ∩ users A S m).card ≤ 2 := by
    unfold wt at big
    split_ifs at big with ol om th om
    · exact (eleven_common h cov ne vl.1 vm.1 vl.2 vm.2 xl xm ol om).2 th.two
    · omega
    · obtain ⟨G,b,sub⟩ := nom.special_block h cap cov vm xm om
      rw [inter_comm]
      exact eleven_mixed h cov vl.1 vm.2 vl.2 b sub xl ol
    · obtain ⟨F,b,sub⟩ := none.special_block h cap cov vl xl ol
      exact eleven_mixed h cov vm.1 vl.2 vm.2 b sub xm om
    · omega
  have := sum_le_card_nsmul _ (fun x => wt A S x l m) 2 fun x (_ : x ∈ users A S l ∩ users A S m) => by
    unfold wt; split_ifs <;> omega
  rw [smul_eq_mul] at this
  omega
def heavies (A : Finset Point) (S : Point → Finset (Finset Point)) := (traces A).filter (Heavy A S)
theorem two_half (n : ℕ) : 2*(n*(n-1)/2) = n*(n-1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
theorem pair_node (S : Point → Finset (Finset Point)) (x : Point) :
    let H := (S x).filter (Heavy A S)
    ∑ l ∈ H, ∑ m ∈ H.erase l, wt A S x l m = 2*pairs (Nat.beq ((S x).filter fun t => t.card = 3).card 2)
      (H.filter fun l => Ordinary A S l x).card (H.filter fun l => ¬ Ordinary A S l x).card := by
  intro H
  let O := H.filter fun l => Ordinary A S l x
  let K := H.filter fun l => ¬ Ordinary A S l x
  let c := if Thin3 S x then 2 else 1
  have ec : cond (Nat.beq ((S x).filter fun t => t.card = 3).card 2) 2 1 = c := by
    by_cases t : Thin3 S x
    · have e : ((S x).filter fun t => t.card = 3).card = 2 := t
      simp only [c,if_pos t,e]; rfl
    · have e : Nat.beq ((S x).filter fun t => t.card = 3).card 2 = false :=
        Bool.eq_false_iff.mpr fun e => t (Nat.eq_of_beq_eq_true e)
      simp only [c,if_neg t,e]; rfl
  have inner (l) (a b : ℕ) : ∑ m ∈ H.erase l, (if Ordinary A S m x then a else b) =
      (O.erase l).card*a + (K.erase l).card*b := by
    rw [sum_ite,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    congr 3 <;> · ext m; simp only [O,K,mem_filter,mem_erase]; tauto
  have o1 : ∀ l ∈ O, ∑ m ∈ H.erase l, wt A S x l m = (O.card-1)*c + K.card*2 := fun l hl => by
    have ol := (mem_filter.mp hl).2
    simp only [wt,if_pos ol]
    rw [inner,card_erase_of_mem hl,erase_eq_of_notMem (show l ∉ K from fun k => (mem_filter.mp k).2 ol)]
  have k1 : ∀ l ∈ K, ∑ m ∈ H.erase l, wt A S x l m = O.card*2 + (K.card-1)*1 := fun l hl => by
    have ol := (mem_filter.mp hl).2
    simp only [wt,if_neg ol]
    rw [inner,card_erase_of_mem hl,erase_eq_of_notMem (show l ∉ O from fun k => ol (mem_filter.mp k).2)]
  rw [← sum_filter_add_sum_filter_not H fun l => Ordinary A S l x,sum_congr rfl o1,sum_congr rfl k1,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  change O.card*_ + K.card*_ = 2*pairs _ O.card K.card
  unfold pairs
  rw [ec]
  have a := two_half O.card
  have b := two_half K.card
  generalize O.card*(O.card-1)/2 = p at a ⊢
  generalize K.card*(K.card-1)/2 = q at b ⊢
  calc _ = c*(O.card*(O.card-1)) + 4*(O.card*K.card) + K.card*(K.card-1) := by ring
    _ = _ := by rw [← a,← b]; ring
theorem NoUnion.pair_total (none : NoUnion A) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) :
    ∑ x ∈ A, pairs (Nat.beq ((S x).filter fun t => t.card = 3).card 2)
      (((S x).filter (Heavy A S)).filter fun l => Ordinary A S l x).card
      (((S x).filter (Heavy A S)).filter fun l => ¬ Ordinary A S l x).card ≤
      2*((heavies A S).card*((heavies A S).card-1)) := by
  have e : ∑ x ∈ A, ∑ l ∈ (S x).filter (Heavy A S), ∑ m ∈ ((S x).filter (Heavy A S)).erase l,
      wt A S x l m = ∑ l ∈ heavies A S, ∑ m ∈ (heavies A S).erase l,
        ∑ x ∈ users A S l ∩ users A S m, wt A S x l m := by
    rw [sum_comm' (t' := heavies A S) (s' := fun l => users A S l)]
    · refine sum_congr rfl fun l hl => ?_
      refine sum_comm' fun x m => ?_
      simp only [heavies,users,mem_erase,mem_filter,mem_inter,trace_mem]
      constructor
      · rintro ⟨⟨a,b⟩,ne,c,d⟩
        exact ⟨⟨⟨a,b⟩,a,c⟩,ne,(cov x a).2.1 m c,d⟩
      · rintro ⟨⟨⟨a,b⟩,_,c⟩,ne,_,d⟩
        exact ⟨⟨a,b⟩,ne,c,d⟩
    · intro x l
      simp only [heavies,users,mem_filter,trace_mem]
      constructor
      · rintro ⟨a,b,c⟩
        exact ⟨⟨a,b⟩,(cov x a).2.1 l b,c⟩
      · rintro ⟨⟨a,b⟩,_,c⟩
        exact ⟨a,b,c⟩
  have up : ∑ l ∈ heavies A S, ∑ m ∈ (heavies A S).erase l,
      ∑ x ∈ users A S l ∩ users A S m, wt A S x l m ≤
      (heavies A S).card*(((heavies A S).card-1)*4) := by
    refine (sum_le_card_nsmul _ _ (((heavies A S).card-1)*4) fun l hl => ?_).trans_eq (smul_eq_mul ..)
    refine (sum_le_card_nsmul _ _ 4 fun m hm => ?_).trans_eq
      (by rw [smul_eq_mul,card_erase_of_mem hl])
    obtain ⟨ne,hm⟩ := mem_erase.mp hm
    exact (none.free l).pair_weight (none.free m) h cap cov ne.symm (mem_filter.mp hl).2
      (mem_filter.mp hm).2
  rw [← e,sum_congr rfl fun x _ => pair_node S x,← mul_sum] at up
  rw [← mul_assoc] at up
  omega
def deg (A : Finset Point) (x : Point) : ℕ := ((linesOf A 7).filter fun l => x ∈ l).card
theorem deg_sum (T : Finset Point) : ∑ x ∈ T, deg A x = ∑ l ∈ linesOf A 7, (l ∩ T).card := by
  simp only [deg,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_filter]
  congr 1
  ext y; simp only [mem_filter,mem_inter]; tauto
theorem seven_line {l : Finset Point} (hl : l ∈ linesOf A 7) : IsLine A l ∧ l.card = 7 :=
  ⟨trace_mem.mp (mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
theorem seven_degree : ∑ x ∈ A, deg A x = 7*(linesOf A 7).card ∧
    ∑ x ∈ A, deg A x*(deg A x-1) ≤ (linesOf A 7).card*((linesOf A 7).card-1) := by
  constructor
  · rw [deg_sum,sum_congr rfl fun l hl => by
      rw [inter_eq_left.mpr (seven_line hl).1.sub,(seven_line hl).2],sum_const,smul_eq_mul,mul_comm]
  · have e (n : ℕ) : n*(n-1) = n*n-n := by rw [Nat.mul_sub,mul_one]
    simp only [e,deg]
    simp_rw [← offDiag_card]
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun x _ => offDiag_mono (filter_subset _ _))
    · intro x _ y _ ne
      refine disjoint_left.mpr fun p hp hq => ?_
      simp only [mem_offDiag,mem_filter] at hp hq
      have o := (seven_line hp.1.1).1.overlap (seven_line hp.2.1.1).1 hp.2.2
      exact ne (card_le_one.mp o x (mem_inter.mpr ⟨hp.1.2,hp.2.1.2⟩) y
        (mem_inter.mpr ⟨hq.1.2,hq.2.1.2⟩))
theorem triad_sides (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y)) (w : SixUnion A W) :
    ∃ e ≤ 3, ∑ x ∈ A \ W.biUnion id, deg A x + (W.filter fun t => t.card = 7).card =
      (linesOf A 7).card + e ∧
      e ≤ ∑ x ∈ A \ W.biUnion id, ((S x \ W).filter fun t => t.card = 7).card := by
  let T := A \ W.biUnion id
  have six := w.2
  have T3 : T.card = 3 := triad_three h cov w.1 w.2
  have WS := (w.1.off_users h cov (by omega)).2
  let L := linesOf A 7
  let E := L.filter fun l => l ∉ W ∧ (l ∩ T).card = 2
  have two (l) (hl : l ∈ L) : (l ∩ T).card ≤ 2 := by
    by_contra! big
    have TL : T ⊆ l := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
    obtain ⟨u,pu,lu⟩ := (seven_line hl).1
    refine triad_bent h cov w.1 w.2 (v := u) (fun z => ?_) fun y hy => ?_
    · have := form_ne_zero pu; exact this z
    · have := TL hy; rw [lu] at this; exact (mem_filter.mp this).2
  have side : E ⊆ T.biUnion fun x => (S x \ W).filter fun t => t.card = 7 := by
    intro l hl
    obtain ⟨hl,lW,l2⟩ := mem_filter.mp hl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ l).card by
      have := card_sdiff_add_card_inter T l
      rw [inter_comm] at this; omega)
    obtain ⟨xT,xl⟩ := mem_sdiff.mp hx
    obtain ⟨y,z,yz,e⟩ := card_eq_two.mp l2
    have hy : y ∈ l ∩ T := by rw [e]; simp
    have hz : z ∈ l ∩ T := by rw [e]; simp
    obtain ⟨yl,yT⟩ := mem_inter.mp hy
    obtain ⟨zl,zT⟩ := mem_inter.mp hz
    obtain ⟨c,lines,eq⟩ := cov x (mem_sdiff.mp xT).1
    obtain ⟨t,ht⟩ : ∃ t, S x \ W = {t} := card_eq_one.mp (by
      rw [card_sdiff_of_subset (WS x xT)]; omega)
    have tm : t ∈ S x \ W := ht ▸ mem_singleton_self t
    have on {p} (pT : p ∈ T) (pl : p ∈ l) : p ∈ t := by
      obtain ⟨pa,pn⟩ := mem_sdiff.mp pT
      have : p ∈ (S x).biUnion id := by
        rw [eq]; exact mem_erase.mpr ⟨fun e => xl (e ▸ pl),pa⟩
      obtain ⟨k,hk,pk⟩ := mem_biUnion.mp this
      have : k ∈ S x \ W := mem_sdiff.mpr ⟨hk,fun kW => pn (mem_biUnion.mpr ⟨k,kW,pk⟩)⟩
      rw [ht,mem_singleton] at this
      exact this ▸ pk
    have lt : l = t := by
      by_contra ne
      exact yz (card_le_one.mp ((seven_line hl).1.overlap (lines t (mem_sdiff.mp tm).1) ne) y
        (mem_inter.mpr ⟨yl,on yT yl⟩) z (mem_inter.mpr ⟨zl,on zT zl⟩))
    exact mem_biUnion.mpr ⟨x,xT,mem_filter.mpr ⟨lt ▸ tm,(seven_line hl).2⟩⟩
  have up := (card_le_card side).trans card_biUnion_le
  refine ⟨E.card,up.trans ?_,?_,up⟩
  · refine (sum_le_card_nsmul _ _ 1 fun x hx => ?_).trans_eq (by rw [T3]; rfl)
    refine (card_le_card (filter_subset ..)).trans ?_
    rw [card_sdiff_of_subset (WS x hx),(cov x (mem_sdiff.mp hx).1).1]
    omega
  · rw [deg_sum]
    have eW : (W.filter fun t => t.card = 7) = L.filter fun t => t ∈ W := by
      ext t
      simp only [L,linesOf,mem_filter,trace_mem]
      exact ⟨fun ⟨a,b⟩ => ⟨⟨w.1.1 t a,b⟩,a⟩,fun ⟨⟨_,b⟩,a⟩ => ⟨a,b⟩⟩
    rw [eW,card_filter,card_filter,← sum_add_distrib,card_eq_sum_ones,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    change (l ∩ T).card + _ = _
    by_cases lW : l ∈ W
    · have : l ∩ T = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact disjoint_left.mpr fun y a b => (mem_sdiff.mp b).2 (mem_biUnion.mpr ⟨l,lW,a⟩)
      simp [lW,this]
    · have a := two l hl
      have b := card_pos.mpr (seven_hits_triad w.1 w.2 (seven_line hl).1 (seven_line hl).2 lW)
      change 0 < (l ∩ T).card at b
      by_cases c : (l ∩ T).card = 2
      · simp [lW,c]
      · simp only [lW,c,if_false,not_false_eq_true,true_and]; omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset FreeCount
open scoped Classical
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {x : Point} {l : Finset Point}
  {W : Finset (Finset Point)} {c : Charge}
theorem tangent (j d : ℕ) : 2*(j*d) ≤ d*(d-1) + j*(j+1) := by
  rcases d with _ | n
  · simp
  rw [Nat.add_sub_cancel]
  rcases le_total n j with le | le
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    nlinarith [Nat.le_mul_self i]
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    nlinarith
def gap (d : ℕ) : ℕ := d*(d-1)/2 + 3 - 2*d
theorem gap_eq (d : ℕ) : 2*gap d + 4*d = d*(d-1) + 6 := by
  have a := two_half d
  have b := tangent 2 d
  unfold gap
  omega
theorem gain_le (a b d : ℕ) : gain (a+b+d) ≤ gap a + gap b + gap d := by
  have ga := gap_eq a
  have gb := gap_eq b
  have gd := gap_eq d
  unfold gain
  have e := Nat.div_add_mod (a+b+d) 3
  generalize (a+b+d)/3 = j at e ⊢
  generalize (a+b+d)%3 = r at e ⊢
  have ta := tangent j a
  have tb := tangent j b
  have td := tangent j d
  have p := two_half j
  generalize j*(j-1)/2 = J at p ⊢
  have q : j*(j+1) = 2*J + 2*j := by
    rw [p]; rcases j with _ | i
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  have s : 2*(j*a) + 2*(j*b) + 2*(j*d) = 3*(j*(j+1)) - 3*j + 3*(j*j) + 2*(r*j) := by
    have : j*(a+b+d) = j*(3*j+r) := by rw [e]
    have k : 3*(j*(j+1)) - 3*j = 3*(j*j) := by
      rw [show 3*(j*(j+1)) = 3*(j*j) + 3*j by ring,Nat.add_sub_cancel]
    rw [k]
    linarith
  have jj : j*j = 2*J + j := by linarith [show j*(j+1) = j*j + j by ring]
  omega
theorem pairs_ge {v o k : ℕ} (b : Bool) (le : v ≤ o+k) : v*(v-1)/2 ≤ pairs b o k := by
  refine (Nat.div_le_div_right (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1))).trans ?_
  have e : (o+k)*(o+k-1) = o*(o-1) + k*(k-1) + 2*(o*k) := by
    rcases o with _ | o
    · simp
    rcases k with _ | k
    · simp
    rw [show o+1+(k+1)-1 = o+k+1 by omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
    ring
  have t := two_half (o+k)
  have p := two_half o
  have q := two_half k
  unfold pairs
  have : 1*(o*(o-1)/2) ≤ (cond b 2 1)*(o*(o-1)/2) :=
    Nat.mul_le_mul_right _ (by cases b <;> decide)
  omega
def use (c : Charge) (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :
    ℕ :=
  if l.card ≤ 2 then 0 else if l.card = 3 then 2*c.N else if Heavy A S l then c.q
  else if Star A S l then c.s else c.w
def pay (c : Charge) (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :
    ℕ :=
  if l.card = 5 then c.t5 else if l.card = 6 then if Star A S l then c.ts else c.t6
  else if l.card = 7 then if Heavy A S l then c.th else c.t7 else 0
def debt (c : Charge) (l : Finset Point) : ℕ := if l.card = 4 then c.u4 else 0
def price (c : Charge) (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :
    ℕ :=
  c.N*cost l + if l.card = 7 then if Heavy A S l then 11*c.q+c.th else 9*c.w+2*c.t7 else 0
def sixUnions (A : Finset Point) := (traces A).powerset.filter (SixUnion A)
theorem mem_sixes : W ∈ sixUnions A ↔ SixUnion A W := by
  simp only [sixUnions,mem_filter,mem_powerset,and_iff_right_iff_imp]
  exact fun w t ht => trace_mem.mpr (w.1.1 t ht)
def plainNodes (A : Finset Point) := A.filter fun x => ∀ W, SixUnion A W → x ∉ A \ W.biUnion id
theorem NoUnion.off_disjoint (none : NoUnion A) (h : IsGC 7 A)
    (cov : ∀ y ∈ A, IsCover A y (S y)) {V : Finset (Finset Point)} (w : SixUnion A W)
    (v : SixUnion A V) (ne : W ≠ V) : Disjoint (A \ W.biUnion id) (A \ V.biUnion id) :=
  disjoint_left.mpr fun _ a b => ne (triad_unique none h cov w.1 v.1 w.2 v.2 a b)
theorem NoUnion.node_split (none : NoUnion A) (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y))
    (f : Point → ℕ) :
    ∑ x ∈ A, f x = ∑ x ∈ plainNodes A, f x + ∑ W ∈ sixUnions A, ∑ x ∈ A \ W.biUnion id, f x := by
  rw [← sum_biUnion fun W hW V hV ne => none.off_disjoint h cov (mem_sixes.mp hW)
    (mem_sixes.mp hV) ne,← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [plainNodes,mem_union,mem_filter,mem_biUnion]
    constructor
    · intro hx
      by_cases a : ∀ W, SixUnion A W → x ∉ A \ W.biUnion id
      · exact Or.inl ⟨hx,a⟩
      · push Not at a
        obtain ⟨W,w,xW⟩ := a
        exact Or.inr ⟨W,mem_sixes.mpr w,xW⟩
    · rintro (a | ⟨W,_,a⟩)
      · exact a.1
      · exact (mem_sdiff.mp a).1
  · refine disjoint_left.mpr fun x a b => ?_
    obtain ⟨W,hW,xW⟩ := mem_biUnion.mp b
    exact (mem_filter.mp a).2 W (mem_sixes.mp hW) xW
theorem NoUnion.six_users (none : NoUnion A) (h : IsGC 7 A) (cov : ∀ y ∈ A, IsCover A y (S y)) :
    3*((sixUnions A).filter fun W => l ∈ W).card ≤ (users A S l).card := by
  let Q := (sixUnions A).filter fun W => l ∈ W
  have w {W} (hW : W ∈ Q) : SixUnion A W ∧ l ∈ W :=
    ⟨mem_sixes.mp (mem_filter.mp hW).1,(mem_filter.mp hW).2⟩
  have sub : Q.biUnion (fun W => A \ W.biUnion id) ⊆ users A S l := biUnion_subset.mpr
    fun W hW x hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
      ((w hW).1.1.off_users h cov (by rw [(w hW).1.2]; decide)).2 x hx (w hW).2⟩
  have k := card_le_card sub
  rw [card_biUnion fun W hW V hV ne => none.off_disjoint h cov (w hW).1 (w hV).1 ne,
    sum_congr rfl fun W hW => triad_three h cov (w hW).1.1 (w hW).1.2,sum_const,smul_eq_mul] at k
  change 3*Q.card ≤ _
  omega
theorem NoUnion.star_once (none : NoUnion A) (h : IsGC 7 A) (cap : Capped A 7)
    (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l) (st : Star A S l) :
    ((users A S l).filter fun x => x ∈ plainNodes A ∧ Thin3 S x).card +
      ((sixUnions A).filter fun W => l ∈ W).card ≤ 1 := by
  have one : ((sixUnions A).filter fun W => l ∈ W).card ≤ 1 := card_le_one.mpr fun W hW V hV => by
    obtain ⟨hW,lW⟩ := mem_filter.mp hW
    obtain ⟨hV,lV⟩ := mem_filter.mp hV
    have w := mem_sixes.mp hW
    have v := mem_sixes.mp hV
    exact (none.free l).six_one h cap cov st.1 st.2 w.1 v.1 w.2 v.2 lW lV
  have thin {x} (th : Thin3 S x) : Thin S x := by
    obtain ⟨s,hs,t,ht,ne,s3,t3⟩ := th.two
    exact ⟨s,hs,t,ht,ne,s3.le,t3.le⟩
  have two : ((users A S l).filter fun x => x ∈ plainNodes A ∧ Thin3 S x).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy => by
      obtain ⟨hx,_,tx⟩ := mem_filter.mp hx
      obtain ⟨hy,_,ty⟩ := mem_filter.mp hy
      exact (none.free l).six_single h cap cov hl st.1 st.2 hx hy (thin tx) (thin ty)
  by_contra! big
  obtain ⟨W,hW⟩ := card_pos.mp (show 0 < ((sixUnions A).filter fun W => l ∈ W).card by omega)
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < ((users A S l).filter fun x => x ∈ plainNodes A ∧ Thin3 S x).card by omega)
  obtain ⟨hW,lW⟩ := mem_filter.mp hW
  obtain ⟨hx,px,tx⟩ := mem_filter.mp hx
  have w := mem_sixes.mp hW
  exact (mem_filter.mp px).2 W w
    ((none.free l).six_thin h cap cov st.1 st.2 w.1 w.2 lW hx (thin tx))
def get (c : Charge) (A : Finset Point) (S : Point → Finset (Finset Point)) (x : Point)
    (l : Finset Point) : ℕ :=
  use c A S l + if (x ∈ plainNodes A ∧ Thin3 S x) ∧ Star A S l then c.ts else 0
theorem NoUnion.line_pay {n t : ℕ} (good : Good c n t) (none : NoUnion A) (h : IsGC 7 A)
    (cap : Capped A 7) (cov : ∀ y ∈ A, IsCover A y (S y)) (hl : IsLine A l) :
    ∑ x ∈ users A S l, get c A S x l + ((sixUnions A).filter fun W => l ∈ W).card*pay c A S l ≤
      price c A S l + ((sixUnions A).filter fun W => l ∈ W).card*debt c l := by
  obtain ⟨u11,u7,u4,u3,u1⟩ := none.caps h cap cov hl
  have three := none.six_users (l := l) h cov
  have le := hl.le cap
  have g1 := good.four_two
  have g2 := good.four_three
  have g3 := good.five
  have g4 := good.six
  have g5 := good.star
  have e : ∑ x ∈ users A S l, get c A S x l = (users A S l).card*use c A S l +
      if Star A S l then ((users A S l).filter fun x => x ∈ plainNodes A ∧ Thin3 S x).card*c.ts else 0 := by
    simp only [get]
    rw [sum_add_distrib,sum_const,smul_eq_mul]
    congr 1
    by_cases st : Star A S l
    · simp only [st,and_true,if_true]
      rw [← sum_filter,sum_const,smul_eq_mul]
    · simp [st]
  rw [e]
  by_cases st : Star A S l
  · have once := none.star_once h cap cov hl st
    have nh : ¬ Heavy A S l := fun v => by have := st.1; have := v.1; omega
    simp only [use,pay,price,debt,cost,st,nh,st.1,st.2,if_true,if_false]
    norm_num
    generalize ((sixUnions A).filter fun W => l ∈ W).card = k at *
    generalize ((users A S l).filter fun x => x ∈ plainNodes A ∧ Thin3 S x).card = z at *
    have : k*c.ts + z*c.ts ≤ 1*c.ts := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hv : Heavy A S l
  · have one : ((sixUnions A).filter fun W => l ∈ W).card ≤ 1 := card_le_one.mpr fun W hW V hV => by
      obtain ⟨hW,lW⟩ := mem_filter.mp hW
      obtain ⟨hV,lV⟩ := mem_filter.mp hV
      exact (none.free l).heavy_one h cap cov hv (mem_sixes.mp hW) (mem_sixes.mp hV) lW lV
    simp only [use,pay,price,debt,cost,st,hv,hv.1,hv.2,if_true,if_false]
    norm_num
    have : ((sixUnions A).filter fun W => l ∈ W).card*c.th ≤ 1*c.th := Nat.mul_le_mul_right _ one
    omega
  have four : l.card = 4 → (users A S l).card = 3 →
      1 ≤ ((sixUnions A).filter fun W => l ∈ W).card := fun l4 u => by
    obtain ⟨W,lW,w⟩ := (none.free l).four_triad h cov hl l4 u
    exact card_pos.mpr ⟨W,mem_filter.mpr ⟨mem_sixes.mpr w,lW⟩⟩
  have two : l.card = 7 → ((sixUnions A).filter fun W => l ∈ W).card ≤ 2 := fun l7 => by
    by_contra! big
    obtain ⟨U,V,W,hU,hV,hW,UV,UW,VW⟩ := two_lt_card_iff.mp big
    have g {W} (hW : W ∈ (sixUnions A).filter fun W => l ∈ W) := mem_filter.mp hW
    have n10 := none.not_ten h cap cov hl l7
    have n11 : (users A S l).card ≠ 11 := fun e => hv ⟨l7,e⟩
    refine (none.free l).nine_two (W := ![U,V,W]) h cap cov l7 (by omega) ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      exacts [(mem_sixes.mp (g hU).1).1,(mem_sixes.mp (g hV).1).1,(mem_sixes.mp (g hW).1).1]
    · intro i; fin_cases i
      exacts [(mem_sixes.mp (g hU).1).2,(mem_sixes.mp (g hV).1).2,(mem_sixes.mp (g hW).1).2]
    · intro i; fin_cases i
      exacts [(g hU).2,(g hV).2,(g hW).2]
    · intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  have n10 : l.card = 7 → (users A S l).card ≤ 9 := fun l7 => by
    have := none.not_ten h cap cov hl l7
    have : (users A S l).card ≠ 11 := fun e => hv ⟨l7,e⟩
    omega
  have n6 : l.card = 6 → (users A S l).card ≤ 6 := fun l6 => by
    have : (users A S l).card ≠ 7 := fun e => st ⟨l6,e⟩
    omega
  simp only [use,pay,price,debt,cost,st,hv,if_false]
  generalize ((sixUnions A).filter fun W => l ∈ W).card = k at *
  generalize (users A S l).card = u at *
  generalize l.card = s at *
  interval_cases s
  · simp
  · simp
  · simp
  · have := Nat.mul_le_mul_right (2*c.N) (u1 (by omega))
    norm_num; omega
  · have := u3 le_rfl
    norm_num
    by_cases u3 : u = 3
    · have := Nat.mul_le_mul_right c.u4 (four rfl u3)
      subst u3; omega
    · have := Nat.mul_le_mul_right c.w (show u ≤ 2 by omega)
      omega
  · have := Nat.mul_le_mul_right c.w (u4 le_rfl)
    have := Nat.mul_le_mul_right c.t5 (show k ≤ 1 by have := u4 le_rfl; omega)
    norm_num; omega
  · have := Nat.mul_le_mul_right c.w (n6 rfl)
    have := Nat.mul_le_mul_right c.t6 (show k ≤ 2 by have := n6 rfl; omega)
    norm_num; omega
  · have := Nat.mul_le_mul_right c.w (n10 rfl)
    have := Nat.mul_le_mul_right c.t7 (two rfl)
    norm_num; omega
theorem class_sum {F : Finset (Finset Point)} (size : ∀ l ∈ F, 3 ≤ l.card ∧ l.card ≤ 7)
    (f : Finset Point → ℕ) {f3 f4 f5 f6 fa f7 fh : ℕ} (h3 : ∀ l, l.card = 3 → f l = f3)
    (h4 : ∀ l, l.card = 4 → f l = f4) (h5 : ∀ l, l.card = 5 → f l = f5)
    (h6 : ∀ l, l.card = 6 → ¬ Star A S l → f l = f6) (ha : ∀ l, Star A S l → f l = fa)
    (h7 : ∀ l, l.card = 7 → ¬ Heavy A S l → f l = f7) (hh : ∀ l, Heavy A S l → f l = fh) :
    ∑ l ∈ F, f l = (F.filter fun l => l.card = 3).card*f3 + (F.filter fun l => l.card = 4).card*f4 +
      (F.filter fun l => l.card = 5).card*f5 +
      (F.filter fun l => l.card = 6 ∧ ¬ Star A S l).card*f6 + (F.filter (Star A S)).card*fa +
      (F.filter fun l => l.card = 7 ∧ ¬ Heavy A S l).card*f7 + (F.filter (Heavy A S)).card*fh := by
  simp only [card_filter,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨lo,hi⟩ := size l hl
  have ns (k : l.card ≠ 6) : ¬ Star A S l := fun s => k s.1
  have nh (k : l.card ≠ 7) : ¬ Heavy A S l := fun s => k s.1
  rcases (by omega : l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 ∨ l.card = 7) with
    e | e | e | e | e
  · rw [h3 l e]; simp [e,ns (by omega),nh (by omega)]
  · rw [h4 l e]; simp [e,ns (by omega),nh (by omega)]
  · rw [h5 l e]; simp [e,ns (by omega),nh (by omega)]
  · by_cases s : Star A S l
    · rw [ha l s]; simp [e,s,nh (by omega)]
    · rw [h6 l e s]; simp [e,s,nh (by omega)]
  · by_cases s : Heavy A S l
    · rw [hh l s]; simp [e,s,ns (by omega)]
    · rw [h7 l e s]; simp [e,s,ns (by omega)]
theorem use_sum_class {F : Finset (Finset Point)} (size : ∀ l ∈ F, 3 ≤ l.card ∧ l.card ≤ 7) :
    ∑ l ∈ F, use c A S l = (F.filter fun l => l.card = 3).card*(2*c.N) +
      (F.filter fun l => l.card = 4).card*c.w + (F.filter fun l => l.card = 5).card*c.w +
      (F.filter fun l => l.card = 6 ∧ ¬ Star A S l).card*c.w + (F.filter (Star A S)).card*c.s +
      (F.filter fun l => l.card = 7 ∧ ¬ Heavy A S l).card*c.w +
      (F.filter (Heavy A S)).card*c.q := by
  refine class_sum size _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro l e
  · simp [use,e]
  · simp [use,e,Star,Heavy]
  · simp [use,e,Star,Heavy]
  · intro s; simp [use,e,s,Heavy]
  · have := e.1; simp [use,e,this,Heavy]
  · intro s; simp [use,e,s,Star]
  · have := e.1; simp [use,e,this]
theorem one_sum_class {F : Finset (Finset Point)} (size : ∀ l ∈ F, 3 ≤ l.card ∧ l.card ≤ 7) :
    F.card = (F.filter fun l => l.card = 3).card + (F.filter fun l => l.card = 4).card +
      (F.filter fun l => l.card = 5).card + (F.filter fun l => l.card = 6 ∧ ¬ Star A S l).card +
      (F.filter (Star A S)).card + (F.filter fun l => l.card = 7 ∧ ¬ Heavy A S l).card +
      (F.filter (Heavy A S)).card := by
  have := class_sum (A := A) (S := S) size (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => rfl
  rw [sum_const,smul_eq_mul] at this
  omega
def heavyPairs (A : Finset Point) (S : Point → Finset (Finset Point)) (x : Point) : ℕ :=
  pairs (Nat.beq ((S x).filter fun t => t.card = 3).card 2)
    (((S x).filter (Heavy A S)).filter fun l => Ordinary A S l x).card
    (((S x).filter (Heavy A S)).filter fun l => ¬ Ordinary A S l x).card
theorem heavy_split (A : Finset Point) (S : Point → Finset (Finset Point)) (x : Point) :
    (((S x).filter (Heavy A S)).filter fun l => Ordinary A S l x).card +
      (((S x).filter (Heavy A S)).filter fun l => ¬ Ordinary A S l x).card =
      ((S x).filter (Heavy A S)).card := by
  have := sum_filter_add_sum_filter_not ((S x).filter (Heavy A S)) (fun l => Ordinary A S l x)
    fun _ => 1
  simpa only [← card_eq_sum_ones] using this
def gets (c : Charge) (A : Finset Point) (S : Point → Finset (Finset Point)) (x : Point) : ℕ :=
  ∑ l ∈ S x, get c A S x l + c.π*heavyPairs A S x + c.δ*gap (deg A x)
theorem NoUnion.node_gets {t : ℕ} (good : Good c (heavies A S).card t) (none : NoUnion A)
    (h : IsGC 7 A) (cap : Capped A 7) (cov : ∀ y ∈ A, IsCover A y (S y)) (hx : x ∈ plainNodes A) :
    c.ν ≤ gets c A S x := by
  obtain ⟨xa,out⟩ := mem_filter.mp hx
  obtain ⟨c7,lines,_⟩ := cov x xa
  have size (l) (hl : l ∈ S x) : 3 ≤ l.card ∧ l.card ≤ 7 :=
    ⟨long_factors h cov xa out l hl,(lines l hl).le cap⟩
  have one := one_sum_class (A := A) (S := S) size
  have us := use_sum_class (c := c) (A := A) (S := S) size
  have few := none.three_few h cov xa
  have hs := heavy_split A S x
  have sub : ((S x).filter (Heavy A S)).card ≤ (heavies A S).card := card_le_card fun l hl =>
    mem_filter.mpr ⟨trace_mem.mpr (lines l (mem_filter.mp hl).1),(mem_filter.mp hl).2⟩
  have extra : cond (Nat.beq ((S x).filter fun t => t.card = 3).card 2 &&
      Nat.ble 1 ((S x).filter (Star A S)).card) c.ts 0 ≤
      ∑ l ∈ S x, if (x ∈ plainNodes A ∧ Thin3 S x) ∧ Star A S l then c.ts else 0 := by
    cases b : (Nat.beq ((S x).filter fun t => t.card = 3).card 2 &&
      Nat.ble 1 ((S x).filter (Star A S)).card)
    · exact Nat.zero_le _
    · obtain ⟨b,a⟩ := Bool.and_eq_true_iff.mp b
      have th : Thin3 S x := Nat.eq_of_beq_eq_true b
      obtain ⟨l,hl⟩ := card_pos.mp (Nat.le_of_ble_eq_true a)
      obtain ⟨hl,st⟩ := mem_filter.mp hl
      refine le_trans ?_ (single_le_sum (f := fun l => if (x ∈ plainNodes A ∧ Thin3 S x) ∧ Star A S l
        then c.ts else 0) (fun _ _ => Nat.zero_le _) hl)
      simp [hx,th,st]
  have n := good.node ((S x).filter fun t => t.card = 3).card
    (((S x).filter fun l => l.card = 4).card + ((S x).filter fun l => l.card = 5).card +
      ((S x).filter fun l => l.card = 6 ∧ ¬ Star A S l).card +
      ((S x).filter fun l => l.card = 7 ∧ ¬ Heavy A S l).card) ((S x).filter (Star A S)).card
    (((S x).filter (Heavy A S)).filter fun l => Ordinary A S l x).card
    (((S x).filter (Heavy A S)).filter fun l => ¬ Ordinary A S l x).card (by omega) few
    (fun e => none.thin_limits h cap cov xa e) (by omega)
  rw [hs] at n
  unfold gets heavyPairs
  simp only [get]
  rw [sum_add_distrib,us]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine n.trans ?_
  linarith
theorem NoUnion.triad_gets {t : ℕ} (good : Good c t (linesOf A 7).card) (none : NoUnion A)
    (h : IsGC 7 A) (cap : Capped A 7) (cov : ∀ y ∈ A, IsCover A y (S y)) (w : SixUnion A W) :
    3*c.ν + ∑ l ∈ W, debt c l ≤ ∑ x ∈ A \ W.biUnion id, gets c A S x + ∑ l ∈ W, pay c A S l := by
  let T := A \ W.biUnion id
  have w6 := w.2
  have T3 : T.card = 3 := triad_three h cov w.1 w.2
  have WS := (w.1.off_users h cov (by omega)).2
  obtain ⟨sz,n4,s33⟩ := none.triad_sizes h w
  have size (l) (hl : l ∈ W) : 3 ≤ l.card ∧ l.card ≤ 7 :=
    ⟨by have := sz l hl; omega,(w.1.1 l hl).le cap⟩
  have one := one_sum_class (A := A) (S := S) size
  have us := use_sum_class (c := c) (A := A) (S := S) size
  have ps : ∑ l ∈ W, pay c A S l = _ := class_sum (A := A) (S := S) (f3 := 0) (f4 := 0)
    (f5 := c.t5) (f6 := c.t6) (fa := c.ts) (f7 := c.t7) (fh := c.th) size _
    (fun l e => by simp [pay,e]) (fun l e => by simp [pay,e]) (fun l e => by simp [pay,e])
    (fun l e s => by simp [pay,e,s]) (fun l e => by simp [pay,e,e.1])
    (fun l e s => by simp [pay,e,s]) fun l e => by simp [pay,e,e.1]
  have ds : ∑ l ∈ W, debt c l = _ := class_sum (A := A) (S := S) (f3 := 0) (f4 := c.u4)
    (f5 := 0) (f6 := 0) (fa := 0) (f7 := 0) (fh := 0) size _
    (fun l e => by simp [debt,e]) (fun l e => by simp [debt,e]) (fun l e => by simp [debt,e])
    (fun l e s => by simp [debt,e]) (fun l e => by simp [debt,e.1])
    (fun l e s => by simp [debt,e]) fun l e => by simp [debt,e.1]
  have cs := class_sum (A := A) (S := S) (F := W) size (fun l => l.card) (fun _ e => e)
    (fun _ e => e) (fun _ e => e) (fun _ e _ => e) (fun _ e => e.1) (fun _ e _ => e) fun _ e => e.1
  have ss := class_sum (A := A) (S := S) (F := W) (f3 := 0) (f4 := 0) (f5 := 0) (f6 := 0) (fa := 0)
    (f7 := 1) (fh := 1) size (fun l => if l.card = 7 then 1 else 0)
    (fun _ e => by simp [e]) (fun _ e => by simp [e]) (fun _ e => by simp [e])
    (fun _ e _ => by simp [e]) (fun _ e => by simp [e.1]) (fun _ e _ => by simp [e])
    fun _ e => by simp [e.1]
  rw [← card_filter] at ss
  have n3 : (W.filter fun l => l.card = 3).card = 0 := card_eq_zero.mpr
    (filter_eq_empty_iff.mpr fun l hl e => by have := sz l hl; omega)
  have v2 : (W.filter (Heavy A S)).card ≤ 2 := by
    refine (card_le_card fun l hl => ?_).trans (none.eleven_two h cap cov w.1 w.2)
    obtain ⟨a,b⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨a,b.1,b.2⟩
  have long : (W.filter (Heavy A S)).card = 2 → (W.filter fun l => l.card = 4).card = 0 ∧
      (W.filter fun l => l.card = 5).card = 0 := fun e => by
    obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp (show 1 < _ by rw [e]; decide)
    obtain ⟨lW,vl⟩ := mem_filter.mp hl
    obtain ⟨mW,vm⟩ := mem_filter.mp hm
    have six := (none.free l).eleven_long (none.free m) h cap cov w.1 w.2 ne lW mW vl.1 vm.1 vl.2 vm.2
    constructor <;> exact card_eq_zero.mpr
      (filter_eq_empty_iff.mpr fun l hl e => by have := six l hl; omega)
  have mixed : 1 ≤ (W.filter (Heavy A S)).card → 1 ≤ (W.filter (Star A S)).card →
      (W.filter fun l => l.card = 4).card = 0 := fun a b => by
    obtain ⟨m,hm⟩ := card_pos.mp a
    obtain ⟨l,hl⟩ := card_pos.mp b
    obtain ⟨mW,vm⟩ := mem_filter.mp hm
    obtain ⟨lW,sl⟩ := mem_filter.mp hl
    have five := (none.free l).six_eleven (none.free m) h cap cov sl.1 sl.2 w.1 w.2 lW mW vm.1 vm.2
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l hl e => by have := five l hl; omega)
  obtain ⟨e,e3,De,eS⟩ := triad_sides h cov w
  change ∑ x ∈ T, deg A x + _ = _ at De
  have g := good.triad (W.filter fun l => l.card = 4).card (W.filter fun l => l.card = 5).card
    (W.filter fun l => l.card = 6 ∧ ¬ Star A S l).card (W.filter (Star A S)).card
    (W.filter fun l => l.card = 7 ∧ ¬ Heavy A S l).card (W.filter (Heavy A S)).card
    (∑ x ∈ T, deg A x) e (by omega) n4 v2 e3 (by omega) long mixed (by omega)
  have a1 : 3*(∑ l ∈ W, use c A S l) + e*c.q ≤ ∑ x ∈ T, ∑ l ∈ S x, get c A S x l := by
    have b (x) (hx : x ∈ T) : ∑ l ∈ W, use c A S l +
        ((S x \ W).filter fun t => t.card = 7).card*c.q ≤ ∑ l ∈ S x, get c A S x l := by
      rw [← sum_sdiff (WS x hx),add_comm]
      refine Nat.add_le_add ?_ (sum_le_sum fun l _ => Nat.le_add_right _ _)
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ (use c A S) c.q fun l hl => ?_).trans
        ((sum_le_sum_of_subset (filter_subset _ _)).trans
          (sum_le_sum fun l _ => Nat.le_add_right _ _))
      have l7 := (mem_filter.mp hl).2
      have := good.heavy
      by_cases v : Heavy A S l
      · simp [use,l7,v]
      · simpa [use,l7,v,Star] using this
    have k := sum_le_sum b
    rw [sum_add_distrib,sum_const,T3,smul_eq_mul,← sum_mul] at k
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ eS) _).trans k
  have a2 : 3*((W.filter (Heavy A S)).card*((W.filter (Heavy A S)).card-1)/2) ≤
      ∑ x ∈ T, heavyPairs A S x := by
    rw [← T3,← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => pairs_ge _ ?_
    rw [heavy_split]
    exact card_le_card (filter_subset_filter _ (WS x hx))
  have a3 : gain (∑ x ∈ T, deg A x) ≤ ∑ x ∈ T, gap (deg A x) := by
    obtain ⟨x,y,z,xy,xz,yz,eT⟩ := card_eq_three.mp T3
    rw [eT]
    simp only [sum_insert (show x ∉ ({y,z} : Finset Point) by simp [xy,xz]),
      sum_insert (show y ∉ ({z} : Finset Point) by simp [yz]),sum_singleton]
    rw [← add_assoc,← add_assoc]
    exact gain_le _ _ _
  have b2 := Nat.mul_le_mul_left c.π a2
  have b3 := Nat.mul_le_mul_left c.δ a3
  change _ ≤ ∑ x ∈ T, gets c A S x + _
  unfold gets
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  rw [us] at a1
  rw [ps,ds]
  rw [n3] at a1 ⊢
  linarith
theorem user_swap (cov : ∀ y ∈ A, IsCover A y (S y)) (f : Point → Finset Point → ℕ) :
    ∑ l ∈ traces A, ∑ x ∈ users A S l, f x l = ∑ x ∈ A, ∑ l ∈ S x, f x l := by
  refine sum_comm' fun l x => ?_
  simp only [users,mem_filter,trace_mem]
  exact ⟨fun ⟨_,a,b⟩ => ⟨b,a⟩,fun ⟨b,a⟩ => ⟨(cov x a).2.1 l b,a,b⟩⟩
theorem six_swap (f : Finset Point → ℕ) :
    ∑ l ∈ traces A, ((sixUnions A).filter fun W => l ∈ W).card*f l = ∑ W ∈ sixUnions A, ∑ l ∈ W, f l := by
  simp only [← smul_eq_mul,← sum_const]
  refine sum_comm' fun l W => ?_
  simp only [mem_filter,trace_mem]
  exact ⟨fun ⟨_,a,b⟩ => ⟨b,a⟩,fun ⟨b,a⟩ => ⟨(mem_sixes.mp a).1.1 l b,a,b⟩⟩
theorem price_sum (c : Charge) (A : Finset Point) (S : Point → Finset (Finset Point)) :
    ∃ r, (linesOf A 7).card = (heavies A S).card + r ∧ ∑ l ∈ traces A, price c A S l =
      c.N*(∑ l ∈ traces A, cost l) + ((heavies A S).card*(11*c.q+c.th) + r*(9*c.w+2*c.t7)) := by
  have e : heavies A S = (linesOf A 7).filter (Heavy A S) := by
    ext l
    simp only [heavies,linesOf,mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a,b.1⟩,b⟩,fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩⟩
  refine ⟨((linesOf A 7).filter fun l => ¬ Heavy A S l).card,?_,?_⟩
  · have := sum_filter_add_sum_filter_not (linesOf A 7) (Heavy A S) fun _ => 1
    simp only [← card_eq_sum_ones] at this
    rw [e]; exact this.symm
  · simp only [price]
    rw [sum_add_distrib,← mul_sum,← sum_filter]
    change _ + ∑ l ∈ linesOf A 7, _ = _
    rw [sum_ite,sum_const,sum_const,← e,smul_eq_mul,smul_eq_mul]
theorem seven_count (h : IsGC 7 A) (cap : Capped A 7) : (linesOf A 7).card ≤ 16 := by
  obtain ⟨a,b⟩ := seven_degree (A := A)
  have k := sum_le_sum (s := A) fun x _ => tangent 3 (deg A x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,h.1] at k
  rw [← mul_sum,← mul_sum,a] at k
  have budget := node_budget_seven h cap
  have top : (linesOf A 7).card ≤ 22 := by omega
  generalize (linesOf A 7).card = t at *
  by_contra! big
  interval_cases t <;> omega
theorem no_union_absurd (h : IsGC 7 A) (cap : Capped A 7) (none : NoUnion A) : False := by
  choose! S cov using fun x (hx : x ∈ A) => obtain_cover h hx
  obtain ⟨r,ht,pr⟩ := price_sum c₀ A S
  obtain ⟨c,good⟩ := charge_exists (show (heavies A S).card ≤ (linesOf A 7).card by omega)
    (seven_count h cap)
  clear ht pr r
  obtain ⟨r,ht,pr⟩ := price_sum c A S
  have split := none.node_split h cov (gets c A S)
  have ones := none.node_split h cov fun _ => 1
  have n1 := card_nsmul_le_sum (plainNodes A) (gets c A S) c.ν fun x hx => none.node_gets good h cap cov hx
  have n2 := sum_le_sum fun W (hW : W ∈ sixUnions A) =>
    none.triad_gets good h cap cov (mem_sixes.mp hW)
  have three : ∑ W ∈ sixUnions A, ∑ x ∈ A \ W.biUnion id, 1 = (sixUnions A).card*3 := by
    rw [sum_congr rfl fun W hW => by
      rw [← card_eq_sum_ones,triad_three h cov (mem_sixes.mp hW).1 (mem_sixes.mp hW).2],
      sum_const,smul_eq_mul]
  rw [three,← card_eq_sum_ones,← card_eq_sum_ones,h.1] at ones
  norm_num at ones
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at n2
  rw [smul_eq_mul] at n1
  have p := sum_le_sum fun l (hl : l ∈ traces A) => none.line_pay good h cap cov (trace_mem.mp hl)
  rw [sum_add_distrib,sum_add_distrib,user_swap cov,six_swap,six_swap,pr] at p
  have budget := node_budget_seven h cap
  rw [← cost_eq] at budget
  have q := none.pair_total h cap cov
  change ∑ x ∈ A, heavyPairs A S x ≤ _ at q
  obtain ⟨d1,d2⟩ := seven_degree (A := A)
  have g : ∑ x ∈ A, gap (deg A x) + 14*(linesOf A 7).card ≤
      (linesOf A 7).card*((linesOf A 7).card-1)/2 + 108 := by
    have k := sum_congr rfl fun x (_ : x ∈ A) => gap_eq (deg A x)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,h.1,← mul_sum] at k
    rw [d1] at k
    norm_num at k
    omega
  have all : ∑ x ∈ A, gets c A S x = ∑ x ∈ A, ∑ l ∈ S x, get c A S x l +
      c.π*(∑ x ∈ A, heavyPairs A S x) + c.δ*(∑ x ∈ A, gap (deg A x)) := by
    unfold gets
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  have total := good.total
  have b1 := Nat.mul_le_mul_left c.N budget
  have b2 := Nat.mul_le_mul_left c.π q
  have b3 := Nat.mul_le_mul_left c.δ g
  have b4 : c.ν*((plainNodes A).card + (sixUnions A).card*3) = c.ν*36 := by rw [← ones]
  rw [show (linesOf A 7).card - (heavies A S).card = r by omega] at total
  generalize (linesOf A 7).card*((linesOf A 7).card-1)/2 = X at *
  generalize (heavies A S).card*((heavies A S).card-1) = Y at *
  linarith
theorem union_exists (h : IsGC 7 A) (cap : Capped A 7) :
    ∃ W, 3 ≤ W.card ∧ W.card ≤ 5 ∧ MaxUnion A W := by
  by_contra! none
  exact no_union_absurd h cap none
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
theorem union_five {A : Finset Point} (h : IsGC 7 A) (cap : Capped A 7) :
    ∃ E : Finset (Finset Point), E.card = 5 ∧ MaxUnion A E := by
  obtain ⟨W,lo,hi,m⟩ := union_exists h cap
  obtain ⟨E,_,c,e⟩ := m.five h lo hi
  exact ⟨E,c,e⟩
theorem eight_or_union {A : Finset Point} (h : IsGC 7 A) :
    (∃ u : Equation, proper u ∧ 8 ≤ (lineSet A u).card) ∨
      ∃ E : Finset (Finset Point), E.card = 5 ∧ MaxUnion A E := by
  by_cases cap : Capped A 7
  · exact Or.inr (union_five h cap)
  · exact Or.inl (by_contra fun no => cap fun u p =>
      Nat.le_of_lt_succ (not_le.mp fun k => no ⟨u,p,k⟩))
end
end OMA.S_g_gasca_maeztu_7
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1.H1 := by
  intro X h cap
  obtain ⟨u,pu,big⟩ | ⟨E,five,line,all⟩ := OMA.S_g_gasca_maeztu_7.eight_or_union h
  · have small := cap u.1 u.2.1 u.2.2 pu
    have same : OMA.S_g_gasca_maeztu_7.lineSet X u =
        X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0 := by
      ext p
      simp [OMA.S_g_gasca_maeztu_7.lineSet,OMA.S_g_gasca_maeztu_7.through]
    rw [same] at big
    omega
  · choose f hf using line
    let e := (Finset.equivFinOfCardEq five).symm
    refine ⟨fun i => f (e i).1 (e i).2,fun i => (hf _ (e i).2).1,?_⟩
    have same : (X.filter fun p => ∃ i, (f (e i).1 (e i).2).1*p.1 +
        (f (e i).1 (e i).2).2.1*p.2 + (f (e i).1 (e i).2).2.2 = 0) = E.biUnion id := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_biUnion,id]
      constructor
      · rintro ⟨hp,i,hi⟩
        refine ⟨(e i).1,(e i).2,?_⟩
        rw [(hf _ (e i).2).2]
        simp only [OMA.S_g_gasca_maeztu_7.lineSet,Finset.mem_filter]
        exact ⟨hp,hi⟩
      · rintro ⟨t,ht,pt⟩
        rw [(hf t ht).2] at pt
        simp only [OMA.S_g_gasca_maeztu_7.lineSet,Finset.mem_filter] at pt
        obtain ⟨hp,on⟩ := pt
        refine ⟨hp,e.symm ⟨t,ht⟩,?_⟩
        rw [Equiv.apply_symm_apply]
        exact on
    rw [same]
    rw [five] at all
    simp only [OMA.S_g_gasca_maeztu_7.tri] at all
    omega
