import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7, step H1 of R1.H3.R1.H2.R1.H2.R1

Let X be a GC_7 set with at most seven nodes on a line, with three disjoint seven-node lines, the
carriers, and with exactly four maximal lines on the 15 other nodes.

Outline. Suppose E has at most six lines.
* A line with two users on a carrier belongs to E or joins two intersections of maximal lines. So
  there are at most nine such lines.
* The product law gives a shift on each carrier. A carrier node is on at least 6 lines that meet
  all three carriers, or 7 if the shift takes a node to it, apart from the lines with two users.
* Four nodes, each on one maximal line, are on at least five lines that meet all three carriers.
* In coordinates on the carriers these are the three sets of numbers and the four points.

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
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
end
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
theorem gc4_of_three_sevens {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (h7 : ∀ i, (lineSet X (Q i)).card = 7)
    (hd : ∀ i j, i ≠ j → Disjoint (lineSet X (Q i)) (lineSet X (Q j))) :
    IsGC 4 (offCarriers X Q) := by
  have hne : ∀ i, (lineSet X (Q i)).Nonempty := by
    intro i
    exact card_pos.mp (by rw [h7]; decide)
  have inj : Function.Injective fun i => lineSet X (Q i) := by
    intro i j e
    by_contra n
    obtain ⟨z,hz⟩ := hne i
    change lineSet X (Q i) = lineSet X (Q j) at e
    exact disjoint_left.mp (hd i j n) hz (e ▸ hz)
  apply gc_complement h (by decide : 3 ≤ 7) Q hne inj
  have sub : univ.biUnion (fun i => lineSet X (Q i)) ⊆ X := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hi).1
  unfold offCarriers
  rw [card_sdiff_of_subset sub, card_biUnion (fun i _ j _ ne => hd i j ne), h.1]
  norm_num [h7]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem no_four_disjoint_sevens {X : Finset Point} (h : IsGC 7 X)
    (Q : Fin 4 → Equation) (g : ∀ i, proper (Q i))
    (h7 : ∀ i, (lineSet X (Q i)).card = 7)
    (hd : ∀ i j, i ≠ j → Disjoint (lineSet X (Q i)) (lineSet X (Q j))) :
    False := by
  have e := union_capacity h univ Q (fun i _ => g i) (by simp)
  rw [card_biUnion (fun i _ j _ ne => hd i j ne)] at e
  norm_num [h7] at e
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
theorem pair_curve {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q : Point} (hp : p ∈ Y) (hq : q ∈ Y) (ne : q ≠ p)
    (hu : ¬ CanSep d Y q) :
    ∃ T : Curve, T.totalDegree ≤ d ∧ valAt p T ≠ 0 ∧
      ∀ z ∈ Y, z ≠ p → z ≠ q → valAt z T = 0 := by
  have hsize : ((Y.erase p).erase q).card < (d+2)*(d+1)/2 := by
    have qq := mem_erase.mpr ⟨ne,hq⟩
    have pos := card_pos.mpr ⟨q,qq⟩
    rw [card_erase_of_mem hp] at pos
    rw [card_erase_of_mem qq, card_erase_of_mem hp]
    omega
  obtain ⟨T, hn, hd, hz⟩ := small_vanishing d _ hsize
  have zT (z : Point) (hzy : z ∈ Y) (np : z ≠ p) (nq : z ≠ q) : valAt z T = 0 :=
    hz z (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨np,hzy⟩⟩)
  refine ⟨T,hd,?_,zT⟩
  intro ep
  have eq : valAt q T = 0 := by
    by_contra eq
    apply hu
    refine ⟨T,hd,eq,?_⟩
    intro z hzy nq
    by_cases np : z = p
    · subst z; exact ep
    exact zT z hzy np nq
  apply mul_ne_zero nf hn
  apply vanishing_zero h
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left hd _).trans df)
  intro z hzx
  rw [map_mul]
  by_cases e : valAt z F = 0
  · rw [e,zero_mul]
  apply mul_eq_zero_of_right
  by_cases np : z = p
  · subst z; exact ep
  by_cases nq : z = q
  · subst z; exact eq
  exact zT z ((hy z).mpr ⟨hzx,e⟩) np nq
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
theorem divisor_of_pair {X : Finset Point} {n : ℕ} {Z A B G : Curve} {p q : Point}
    (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
    (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
    (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
    Z ∣ G := by
  let c := valAt p G / valAt p A
  have dg' : (G - C c * A).totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
  have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
    intro y hy nq
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases np : y = p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
  have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus
private theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h
theorem common_linear_factor {X Y : Finset Point} {n d : ℕ} {F Z : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1) (dz : Z.totalDegree = 1)
    (common : ∀ x ∈ Y, ¬ CanSep d Y x → ∃ A, Separates n X x A ∧ Z ∣ A) :
    Z ∣ F := by
  by_contra nd
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := d) (by omega)
  obtain ⟨q,hq,ne,nq,_⟩ := second_nonuser hp np (G := 1) (by simp) (by simp)
  obtain ⟨A,hA,dA⟩ := common p hp np
  obtain ⟨B,hB,dB⟩ := common q hq nq
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne nq
  have dft : (F*T).totalDegree ≤ n :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
  have zft (y : Point) (yx : y ∈ X) (np' : y ≠ p) (nq' : y ≠ q) :
      valAt y (F*T) = 0 := by
    rw [map_mul]
    by_cases e : valAt y F = 0
    · rw [e,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,e⟩) np' nq',mul_zero]
  have div := divisor_of_pair h hA hB dA dB dft zft
  obtain ⟨U,rfl⟩ := ((lin_prime dz).dvd_mul.mp div).resolve_left nd
  have nz : Z*U ≠ 0 := fun e => nt (by rw [e,map_zero])
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dz] at dt
  obtain ⟨L,dl,ql,pl⟩ := line_separates_two ne
  have deg : (L*U).totalDegree ≤ d := (totalDegree_mul ..).trans
    ((Nat.add_le_add_right dl _).trans dt)
  rw [map_mul] at nt
  have pn : valAt p (L*U) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero pl (right_ne_zero_of_mul nt)
  obtain ⟨r,hr,rp,nr,rl⟩ := second_nonuser hp np deg pn
  have rq : r ≠ q := by
    rintro rfl
    exact rl (by rw [map_mul,ql,zero_mul])
  obtain ⟨D,hD,dD⟩ := common r hr nr
  have ez := zt r hr rp rq
  rw [map_mul] at ez rl
  have zr := (mul_eq_zero.mp ez).resolve_right (right_ne_zero_of_mul rl)
  have zD := map_dvd (valAt r) dD
  rw [zr, zero_dvd_iff] at zD
  exact hD.2.1 zD
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def jet (u : Equation) (z : Point) (P : Curve) : ℝ :=
  u.2.1 * valAt z (pderiv 0 P) - u.1 * valAt z (pderiv 1 P)
theorem jet_mul (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P*Q) = jet u z P * valAt z Q + valAt z P * jet u z Q := by
  unfold jet
  simp only [pderiv_mul,map_add,map_mul]
  ring
theorem jet_sub (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P-Q) = jet u z P - jet u z Q := by
  unfold jet
  simp only [map_sub]
  ring
theorem jet_form (u v : Equation) (z : Point) :
    jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
  simp [jet,form,pderiv_X,valAt]
theorem jet_scalar (u : Equation) (z : Point) (c : ℝ) (P : Curve) :
    jet u z (C c * P) = c * jet u z P := by
  simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
  ring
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
theorem nonuser_jet {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q z : Point} {u : Equation} {A B : Curve}
    (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) (np : ¬ CanSep d Y p) (nq : ¬ CanSep d Y q)
    (ha : Separates n X p A) (hb : Separates n X q B)
    (fz : valAt z F = 0) (jf : jet u z F = 0) (ja : jet u z A = 0) :
    jet u z B = 0 := by
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne.symm nq
  let a := valAt p (F*T) / valAt p A
  let G := F*T - C a*A
  have gd : G.totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have gz (y : Point) (yx : y ∈ X) (n : y ≠ q) : valAt y G = 0 := by
    unfold G
    rw [map_sub,map_mul (valAt y) (C a),show valAt y (C a) = a by simp [valAt]]
    by_cases e : y = p
    · subst y; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [ha.2.2 y yx e,mul_zero,sub_zero,map_mul]
    by_cases yy : valAt y F = 0
    · rw [yy,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,yy⟩) e n,mul_zero]
  have ng : valAt q G ≠ 0 := by
    unfold G
    rw [map_sub,map_mul (valAt q) (C a),ha.2.2 _ ((hy q).mp hq).1 ne.symm,mul_zero,
      sub_zero,map_mul]
    apply mul_ne_zero ((hy q).mp hq).2
    intro eq
    apply np
    refine ⟨T,dt,nt,?_⟩
    intro y yy ee
    by_cases e : y = q
    · subst y; exact eq
    exact zt y yy ee e
  let b := valAt q B / valAt q G
  have eq : B = C b * G := by
    refine sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)
    · refine (totalDegree_sub ..).trans (max_le hb.1 ?_)
      exact (totalDegree_mul ..).trans (by simpa using gd)
    intro y yx
    rw [map_sub,map_mul,show valAt y (C b) = b by simp [valAt]]
    by_cases yy : y = q
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ng).symm
    rw [hb.2.2 y yx yy,gz y yx yy,mul_zero,sub_self]
  rw [eq,jet_scalar]
  unfold G
  rw [jet_sub,jet_mul,jet_scalar,jf,fz,ja]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem sep_of_cover {Y : Finset Point} {n : ℕ} {p : Point} (hp : p ∈ Y)
    (L : Fin n → Equation) (cov : ∀ y ∈ Y, (∃ i, through (L i) y) ↔ y ≠ p) :
    Separates n Y p (∏ i, form (L i)) := by
  refine ⟨(totalDegree_finsetProd univ (fun i => form (L i))).trans ?_,?_,?_⟩
  · simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact ((cov p hp).mp ⟨i,(form_through ..).mp e⟩) rfl
  intro y hy ne
  obtain ⟨i,hi⟩ := (cov y hy).mpr ne
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
theorem simple_hits {X : Finset Point} {u : Equation} {p : Point}
    (g : proper u) (hu : (lineSet X u).card = 7) (hp : ¬ through u p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p)
    (nom : ∀ j, lineSet X (L j) ≠ lineSet X u) :
    (∀ j, ∃ y ∈ lineSet X u, through (L j) y) ∧
    ∀ z ∈ lineSet X u, ∃! j, through (L j) z := by
  let S := lineSet X u
  have sel (y : ↥S) : ∃ j, through (L j) y.val := by
    obtain ⟨hy,huy⟩ := mem_filter.mp y.property
    apply (cover y.val hy).mpr
    rintro he
    exact hp (he ▸ huy)
  choose f hf using sel
  have one (j : Fin 7) (x y : ↥S) (a : through (L j) x.val) (b : through (L j) y.val) :
      x = y := by
    have h1 : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
    have h2 : IsLine X S := ⟨_,g,rfl⟩
    have h := h1.overlap h2 (nom j)
    apply Subtype.ext
    exact card_le_one.mp h x.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x.property).1,a⟩,x.property⟩) y.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp y.property).1,b⟩,y.property⟩)
  have inj : Function.Injective f := by
    intro x y hxy
    exact one (f x) x y (hf x) (by rw [hxy];exact hf y)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa [S] using hu⟩).2
  constructor
  · intro j
    obtain ⟨x,rfl⟩ := sur j
    exact ⟨x.val,x.property,hf x⟩
  intro z hz
  let t : ↥S := ⟨z,hz⟩
  refine ⟨f t,hf t,?_⟩
  intro j hj
  obtain ⟨x,rfl⟩ := sur j
  exact congrArg f (one (f x) x t (hf x) hj)
theorem nonuser_omits_carriers {X : Finset Point} (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {p : Point} (hp : p ∈ offCarriers X Q)
    (hn : ¬ CanSep 4 (offCarriers X Q) p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p) :
    ∀ i j, lineSet X (L j) ≠ lineSet X (Q i) := by
  let used (i : Fin 3) := ∃ j, lineSet X (L j) = lineSet X (Q i)
  have force (i k : Fin 3) (d : Disjoint (lineSet X (Q i)) (lineSet X (Q k)))
      (hk : used k) : used i := by
    by_contra hu
    have hits := (simple_hits (properQ i) (rich i) ((mem_offCarriers.mp hp).2 i)
      good cover (not_exists.mp hu)).1
    obtain ⟨j,hj⟩ := hk
    obtain ⟨y,hy,ly⟩ := hits j
    apply disjoint_left.mp d hy
    rw [← hj]
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,ly⟩
  intro i j he
  have h1 : used 1 := by
    by_cases e : i = 1
    · subst i; exact ⟨j,he⟩
    exact force 1 i (missing i e).symm ⟨j,he⟩
  have allused (k : Fin 3) : used k := by
    by_cases e : k = 1
    · subst k; exact h1
    exact force k 1 (missing k e) h1
  obtain ⟨R,_,cov⟩ := remove_trace_factors inj good cover allused
  exact hn ⟨_,sep_of_cover hp R cov⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem nonuser_tangent {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (hz : z ∈ lineSet X (Q 0)) {p : Point}
    (hp : p ∈ offCarriers X Q) (np : ¬ CanSep 4 (offCarriers X Q) p) :
    ∃ (u : Equation) (R : Curve), proper u ∧ through u z ∧
      (∀ i, lineSet X u ≠ lineSet X (Q i)) ∧ valAt z R ≠ 0 ∧
        Separates 7 X p (form u * R) := by
  obtain ⟨hpX,hpQ⟩ := mem_offCarriers.mp hp
  obtain ⟨L,good,cov⟩ := h.2 p hpX
  have nom := nonuser_omits_carriers Q properQ rich inj missing hp np good cov
  have uniq := (simple_hits (properQ 0) (rich 0) (hpQ 0) good cov (nom 0)).2 z hz
  obtain ⟨i,hi,hu⟩ := uniq
  let R := ∏ j ∈ univ.erase i, form (L j)
  refine ⟨L i,R,good i,hi,fun k => nom k i,?_,?_⟩
  · unfold R
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj e
    exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
  unfold R
  rw [mul_prod_erase _ (fun j => form (L j)) (mem_univ i)]
  exact sep_of_cover hpX L cov
theorem off_three_card {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (h0 : z ∈ lineSet X (Q 0)) (h2 : z ∈ lineSet X (Q 2)) :
    (offCarriers X Q).card = 16 := by
  let A := lineSet X (Q 0)
  let B := lineSet X (Q 1)
  let D := lineSet X (Q 2)
  have U : univ.biUnion (fun i => lineSet X (Q i)) = (A ∪ D) ∪ B := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hy⟩
      fin_cases i
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
    rintro ((ha|hd)|hb)
    · exact ⟨0,ha⟩
    · exact ⟨2,hd⟩
    · exact ⟨1,hb⟩
  have sub : (A ∪ D) ∪ B ⊆ X := by
    rw [← U]
    intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hj).1
  have di : Disjoint (A ∪ D) B := disjoint_union_left.mpr
    ⟨missing 0 (by decide),missing 2 (by decide)⟩
  have ha : IsLine X A := ⟨_,properQ 0,rfl⟩
  have hd : IsLine X D := ⟨_,properQ 2,rfl⟩
  have i : (A ∩ D).card = 1 :=
    Nat.le_antisymm (ha.overlap hd (fun e => (by decide : (0:Fin 3) ≠ 2) (inj e)))
      (card_pos.mpr ⟨z,mem_inter.mpr ⟨h0,h2⟩⟩)
  have tot := card_union_add_card_inter A D
  have aq : A.card = 7 := rich 0
  have bq : B.card = 7 := rich 1
  have dq : D.card = 7 := rich 2
  unfold offCarriers
  rw [U,card_sdiff_of_subset sub,card_union_of_disjoint di,h.1]
  omega
theorem missing_transitive {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1))) :
    Disjoint (lineSet X (Q 0)) (lineSet X (Q 2)) := by
  apply disjoint_left.mpr
  intro z h0 h2
  let Y := offCarriers X Q
  let F := ∏ i, form (Q i)
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => form_ne_zero (properQ i))
  have df : F.totalDegree + 4 ≤ 7 := by
    have deg : F.totalDegree ≤ 3 := by
      refine (totalDegree_finsetProd univ (fun i => form (Q i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => form_degree (Q i)))
    omega
  have hy (y : Point) : y ∈ Y ↔ y ∈ X ∧ valAt y F ≠ 0 := by
    simp [Y,F,mem_offCarriers,map_prod,prod_ne_zero_iff,form_through]
  have hc : Y.card = (4+2)*(4+1)/2 + 1 :=
    off_three_card h Q properQ rich inj missing h0 h2
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := 4) (by omega)
  obtain ⟨u,R,g,hz,miss,nz,sep⟩ := nonuser_tangent h Q properQ rich inj missing h0 hp np
  have u0 := (form_through _ _).mpr hz
  have z0 := (form_through _ _).mpr (mem_filter.mp h0).2
  have z2 := (form_through _ _).mpr (mem_filter.mp h2).2
  have fz : valAt z F = 0 := by unfold F;rw [Fin.prod_univ_three,map_mul,map_mul,z0];ring
  have jf : jet u z F = 0 := by
    unfold F
    rw [Fin.prod_univ_three,jet_mul,jet_mul,map_mul,z0,z2]
    ring
  have ju : jet u z (form u * R) = 0 := by
    rw [jet_mul,jet_form,u0]
    ring
  have nup : valAt p (form u) ≠ 0 := by
    have hn := sep.2.1
    rw [map_mul] at hn
    exact left_ne_zero_of_mul hn
  have du : (form u).totalDegree = 1 := by
    have d := form_degree u
    by_contra ne
    have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply nup
    rw [e] at u0 ⊢
    simpa only [valAt,aeval_C] using u0
  have dv : form u ∣ F := by
    apply common_linear_factor h nf df hy hc du
    intro q hq nq
    by_cases eq : p = q
    · subst q; exact ⟨_,sep,dvd_mul_right ..⟩
    obtain ⟨v,S,_,vz,_,ns,sq⟩ := nonuser_tangent h Q properQ rich inj missing h0 hq nq
    have jv := nonuser_jet h nf df hy hc hp hq eq np nq sep sq fz jf ju
    rw [jet_mul,jet_form,(form_through _ _).mpr vz,zero_mul,add_zero] at jv
    have d := line_dvd_form g hz vz ((mul_eq_zero.mp jv).resolve_right ns)
    exact ⟨_,sq,dvd_mul_of_dvd_left d _⟩
  have uu : (lineSet X u).Nonempty := ⟨z,mem_filter.mpr ⟨(mem_filter.mp h0).1,hz⟩⟩
  obtain ⟨i,e⟩ := trace_factor uu (mt (form_through ..).mpr nup)
    (mem_offCarriers.mp hp).2 dv
  exact miss i e.symm
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
def SevenTrace (X A : Finset Point) : Prop := IsLine X A ∧ A.card = 7
def MissEq (A B : Finset Point) : Prop := A = B ∨ Disjoint A B
theorem MissEq.symm {A B : Finset Point} (e : MissEq A B) : MissEq B A :=
  e.elim (fun a => Or.inl a.symm) (fun b => Or.inr b.symm)
theorem MissEq.trans_gc7 {X A B D : Finset Point} (h : IsGC 7 X)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hd : SevenTrace X D)
    (ea : MissEq A B) (ed : MissEq B D) : MissEq A D := by
  by_cases ab : A = B
  · subst B; exact ed
  by_cases bd : B = D
  · subst D; exact ea
  by_cases ad : A = D
  · exact Or.inl ad
  have dab := ea.resolve_left ab
  have dbd := ed.resolve_left bd
  obtain ⟨⟨a,ga,ta⟩,ca⟩ := ha
  obtain ⟨⟨b,gb,tb⟩,cb⟩ := hb
  obtain ⟨⟨d,gd,td⟩,cd⟩ := hd
  let Q : Fin 3 → Equation := ![a,b,d]
  have qa : lineSet X (Q 0) = A := ta.symm
  have qb : lineSet X (Q 1) = B := tb.symm
  have qd : lineSet X (Q 2) = D := td.symm
  have g (i : Fin 3) : proper (Q i) := by fin_cases i <;> assumption
  have seven (i : Fin 3) : (lineSet X (Q i)).card = 7 := by
    fin_cases i
    · exact (congrArg Finset.card qa).trans ca
    · exact (congrArg Finset.card qb).trans cb
    · exact (congrArg Finset.card qd).trans cd
  have inj : Function.Injective fun i => lineSet X (Q i) := by
    intro i j e
    change lineSet X (Q i) = lineSet X (Q j) at e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ab (qa.symm.trans (e.trans qb)))
      | exact False.elim (ab (qa.symm.trans (e.symm.trans qb)))
      | exact False.elim (bd (qb.symm.trans (e.trans qd)))
      | exact False.elim (bd (qb.symm.trans (e.symm.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.symm.trans qd)))
  have missing (i : Fin 3) (ne : i ≠ 1) :
      Disjoint (lineSet X (Q i)) (lineSet X (Q 1)) := by
    rw [qb]
    fin_cases i
    · exact qa.symm ▸ dab
    · exact (ne rfl).elim
    · exact qd.symm ▸ dbd.symm
  have m := missing_transitive h Q g seven inj missing
  rw [qa,qd] at m
  exact Or.inr m
theorem seven_class_size {X A : Finset Point} (h : IsGC 7 X) (ha : SevenTrace X A)
    (family : Finset (Finset Point)) (valid : ∀ B ∈ family, SevenTrace X B)
    (same : ∀ B ∈ family, MissEq A B) : family.card ≤ 3 := by
  by_contra! many
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show 4 ≤ family.card by omega)
  let e := (equivFinOfCardEq card).symm
  have mem (i : Fin 4) : (e i).val ∈ family := sub (e i).property
  have find (i : Fin 4) : ∃ u : Equation, proper u ∧ (e i).val = lineSet X u :=
    (valid _ (mem i)).1
  choose Q g eq using find
  apply no_four_disjoint_sevens h Q g
  · intro i
    rw [← eq i]
    exact (valid _ (mem i)).2
  intro i j ne
  rw [← eq i,← eq j]
  have m := MissEq.trans_gc7 h (valid _ (mem i)) ha (valid _ (mem j))
    (same _ (mem i)).symm (same _ (mem j))
  exact m.resolve_left (fun h' => ne (e.injective (Subtype.ext h')))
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
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
structure SevenTriple (X : Finset Point) (D : Finset (Finset Point)) : Prop where
  size : D.card = 3
  seven : ∀ L ∈ D, SevenTrace X L
  apart : ∀ L ∈ D, ∀ K ∈ D, L ≠ K → Disjoint L K
theorem SevenTriple.gc4 {X : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) :
    IsGC 4 (X \ D.biUnion id) := by
  let e := (equivFinOfCardEq d.size).symm
  have find (i : Fin 3) : ∃ u : Equation, proper u ∧ (e i).val = lineSet X u :=
    (d.seven _ (e i).property).1
  choose Q _ eq using find
  have size (i) : (lineSet X (Q i)).card = 7 := by
    rw [← eq i]
    exact (d.seven _ (e i).property).2
  have apart (i j) (ne : i ≠ j) : Disjoint (lineSet X (Q i)) (lineSet X (Q j)) := by
    rw [← eq i, ← eq j]
    exact d.apart _ (e i).property _ (e j).property (fun a => ne (e.injective (Subtype.ext a)))
  have eqD : D.biUnion id = univ.biUnion (fun i => lineSet X (Q i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨L,hL,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨L,hL⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [← eq i,hi]; exact hx⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨_,(e i).property,by rw [← eq i] at hi; exact hi⟩
  rw [eqD]
  exact gc4_of_three_sevens h Q size apart
theorem SevenTriple.cross {X L : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) (l : SevenTrace X L) (outside : L ∉ D)
    {K : Finset Point} (hk : K ∈ D) : (L ∩ K).card = 1 := by
  have ne : L ≠ K := fun e => outside (e.symm ▸ hk)
  have up := l.1.overlap (d.seven K hk).1 ne
  have pos : 0 < (L ∩ K).card := by
    by_contra! zero
    have dis : Disjoint K L := by
      rw [Finset.disjoint_left]
      exact fun {x} hx hx' => (Nat.not_lt.mpr zero)
        (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx',hx⟩⟩)
    have cap := seven_class_size h (d.seven K hk) (insert L D)
      (fun B hB => by
        rcases mem_insert.mp hB with rfl | hb
        · exact l
        · exact d.seven _ hb)
      (fun B hB => by
        rcases mem_insert.mp hB with rfl | hb
        · exact Or.inr dis
        · by_cases k : K = B
          · exact Or.inl k
          · exact Or.inr (d.apart _ hk _ hb k))
    rw [card_insert_of_notMem outside,d.size] at cap
    omega
  omega
theorem SevenTriple.four {X L : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) (l : SevenTrace X L) (outside : L ∉ D) :
    IsLine (X \ D.biUnion id) (L \ D.biUnion id) ∧ (L \ D.biUnion id).card = 4 := by
  constructor
  · obtain ⟨u,g,hu⟩ := l.1
    refine ⟨u,g,?_⟩
    rw [hu]
    ext x
    simp only [lineSet,mem_sdiff,mem_filter]
    tauto
  · have split : L ∩ D.biUnion id = D.biUnion (fun K => L ∩ K) := by
      ext x
      simp only [mem_inter,mem_biUnion,id_eq]
      constructor
      · rintro ⟨xl,K,hk,xk⟩
        exact ⟨K,hk,xl,xk⟩
      · rintro ⟨K,hk,xl,xk⟩
        exact ⟨xl,K,hk,xk⟩
    have pair : ∀ K ∈ D, ∀ M ∈ D, K ≠ M → Disjoint (L ∩ K) (L ∩ M) :=
      fun K hk M hm ne => (d.apart K hk M hm ne).mono inter_subset_right inter_subset_right
    have tally := card_sdiff_add_card_inter L (D.biUnion id)
    rw [split,card_biUnion (fun K hk M hm ne => pair K hk M hm ne),
      sum_congr rfl (fun K hk => d.cross h l outside hk),sum_const,d.size,l.2] at tally
    norm_num at tally
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
private theorem covered_away {X K xset : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (line : IsLine X K)
    (absent : K ∉ W) (T : Finset (Finset Point))
    (sub : xset ⊆ K) (away : x ∉ xset)
    (miss : ∀ M ∈ W, M ∈ T → Disjoint K M) :
    xset.card ≤ (W \ T).card := by
  have inside : xset ⊆ (W \ T).biUnion (fun M => K ∩ M) := by
    intro y hy
    have yk := sub hy
    have yw : y ∈ W.biUnion id := by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨fun e => away (e ▸ hy),line.sub yk⟩
    obtain ⟨M,hm,ym⟩ := mem_biUnion.mp yw
    have nt : M ∉ T := fun mt => disjoint_left.mp (miss M hm mt) yk ym
    exact mem_biUnion.mpr ⟨M,mem_sdiff.mpr ⟨hm,nt⟩,mem_inter.mpr ⟨yk,ym⟩⟩
  have ones : ∀ M ∈ W \ T, (K ∩ M).card ≤ 1 := by
    intro M hm
    have m := (mem_sdiff.mp hm).1
    exact line.overlap (cov.2.1 M m) (fun e => absent (e.symm ▸ m))
  have c := ((card_le_card inside).trans card_biUnion_le).trans (sum_le_sum ones)
  simpa using c
private theorem cover_avoids_target {X M : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (hm : M ∈ W) : x ∉ M := by
  intro hx
  have m : x ∈ W.biUnion id := mem_biUnion.mpr ⟨M,hm,hx⟩
  rw [cov.2.2] at m
  exact notMem_erase _ _ m
private theorem hits_seven {X K M : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (k : SevenTrace X K)
    (absent : K ∉ W) (off : x ∉ K) (hm : M ∈ W) : ∃ y ∈ K, y ∈ M := by
  by_contra! missing
  have b := covered_away cov k.1 absent {M} (Subset.refl K) off
    (fun N _ hn => by
      rw [mem_singleton.mp hn]
      exact disjoint_left.mpr missing)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hm),cov.1,card_singleton,k.2] at b
  omega
theorem SevenTriple.inside_hits {X K : Finset Point} {x : Point}
    {D W : Finset (Finset Point)} (d : SevenTriple X D)
    (cov : IsCover X x W) (hk : K ∈ D) (hx : x ∈ K) :
    Disjoint W D ∧ ∀ M ∈ W, 2 ≤ (M ∩ D.biUnion id).card := by
  have nk : K ∉ W := fun kw => cover_avoids_target cov kw hx
  have b := covered_away cov (d.seven _ hk).1 nk D (erase_subset x K) (notMem_erase x K)
    (fun M hm md => d.apart K hk M md (fun e => nk (e.symm ▸ hm)))
  rw [card_erase_of_mem hx,(d.seven _ hk).2] at b
  have cap := card_sdiff_add_card_inter W D
  rw [cov.1] at cap
  have up : (W ∩ D).card ≤ 1 := by omega
  have count : 1 < (D.erase K).card := by rw [card_erase_of_mem hk,d.size]; decide
  obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp count
  obtain ⟨ak,ad⟩ := mem_erase.mp ha
  obtain ⟨bk,bd⟩ := mem_erase.mp hb
  have ab := d.apart A ad B bd ne
  have xa : x ∉ A := disjoint_left.mp (d.apart K hk A ad ak.symm) hx
  have xb : x ∉ B := disjoint_left.mp (d.apart K hk B bd bk.symm) hx
  have na : A ∉ W := by
    intro aw
    have nb : B ∉ W := fun bw => ne (card_le_one.mp up A (mem_inter.mpr ⟨aw,ad⟩)
      B (mem_inter.mpr ⟨bw,bd⟩))
    obtain ⟨y,yb,ya⟩ := hits_seven cov (d.seven B bd) nb xb aw
    exact disjoint_left.mp ab ya yb
  have dis : Disjoint W D := by
    apply disjoint_left.mpr
    intro M mw md
    obtain ⟨y,ya,ym⟩ := hits_seven cov (d.seven A ad) na xa mw
    exact disjoint_left.mp (d.apart A ad M md (fun e => na (e.symm ▸ mw))) ya ym
  refine ⟨dis,?_⟩
  intro M mw
  have nb : B ∉ W := fun bw => disjoint_left.mp dis bw bd
  obtain ⟨y,ya,ym⟩ := hits_seven cov (d.seven A ad) na xa mw
  obtain ⟨z,zb,zm⟩ := hits_seven cov (d.seven B bd) nb xb mw
  exact one_lt_card.mpr ⟨y,mem_inter.mpr ⟨ym,mem_biUnion.mpr ⟨A,ad,ya⟩⟩,
    z,mem_inter.mpr ⟨zm,mem_biUnion.mpr ⟨B,bd,zb⟩⟩,
    fun e => disjoint_left.mp ab ya (e.symm ▸ zb)⟩
theorem SevenTriple.ten_users {X L : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ x ∈ X, IsCover X x (S x))
    (line : IsLine X L) (five : (L \ D.biUnion id).card = 5) :
    (L ∩ D.biUnion id).card ≤ 1 ∧
      users X S L = (X \ D.biUnion id) \ L ∧ (users X S L).card = 10 := by
  have out : L ∉ D := by
    intro ld
    have sub : L ⊆ D.biUnion id := fun _ hx => mem_biUnion.mpr ⟨L,ld,hx⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at five
    omega
  have six : L.card ≤ 6 := by
    have b := line.le cap
    by_contra! big
    have eq := (d.four h ⟨line,by omega⟩ out).2
    omega
  have count := card_sdiff_add_card_inter L (D.biUnion id)
  have narrow : (L ∩ D.biUnion id).card ≤ 1 := by omega
  let R := X \ D.biUnion id
  have num : (R \ L).card = 10 := by
    have sub : L \ D.biUnion id ⊆ R := by
      intro y hy
      exact mem_sdiff.mpr ⟨line.sub (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
    have eq : R \ L = R \ (L \ D.biUnion id) := by
      ext y
      simp only [R,mem_sdiff]
      tauto
    have rc : R.card = 15 := (d.gc4 h).1
    rw [eq,card_sdiff_of_subset sub,rc,five]
  have eq : users X S L = R \ L := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨xx,xl⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xx,?_⟩,cover_avoids_target (cov x xx) xl⟩
      intro bad
      obtain ⟨K,hk,xk⟩ := mem_biUnion.mp bad
      have big := (d.inside_hits (cov x xx) hk xk).2 L xl
      omega
    · intro x hx
      have sz : (insert L D).card = 4 := by rw [card_insert_of_notMem out,d.size]
      have lines : ∀ M ∈ insert L D, IsLine X M ∧ M.Nonempty := by
        intro M hm
        rcases mem_insert.mp hm with rfl | md
        · exact ⟨line,card_pos.mp (by omega)⟩
        · exact ⟨(d.seven _ md).1,card_pos.mp (by rw [(d.seven _ md).2];decide)⟩
      have e : X \ (insert L D).biUnion id = R \ L := by
        ext y
        simp only [R,mem_sdiff,biUnion_insert,id_eq,mem_union]
        tauto
      have rich : (X \ (insert L D).biUnion id).card =
          (7-(insert L D).card+2)*(7-(insert L D).card+1)/2 := by rw [e,sz,num]
      have uses := maximal_users_general h cov (show (insert L D).card ≤ 7 by omega)
        lines rich x (by rw [e]; exact hx)
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1,uses (mem_insert_self ..)⟩
  exact ⟨narrow,eq,eq ▸ num⟩
end OMA.S_g_gasca_maeztu_7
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
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def mulBy (G : Curve) (d : ℕ) : DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G : Curve} (nz : G ≠ 0) (d : ℕ) : Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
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
theorem cover_product (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u) {y : Point} (hy : y ∈ A) :
    (lp u (S y)).totalDegree ≤ 7 ∧ ∀ p ∈ A, valAt p (lp u (S y)) = 0 ↔ p ≠ y := by
  obtain ⟨n,lines,eq⟩ := cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
variable (h : IsGC 7 A) (c : Capped A 6) (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u)
include h c cov
omit h c cov in
include hu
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
theorem mem_tr {A : Finset α} {l : Λ} {p : α} : p ∈ tr A l ↔ p ∈ A ∧ p ∈ l := mem_filter
structure Cov (n : ℕ) (A : Finset α) (x : α) (S : Finset Λ) : Prop where
  size : S.card ≤ n
  away : ∀ l ∈ S, x ∉ l
  hit : ∀ y ∈ A, y ≠ x → ∃ l ∈ S, y ∈ l
variable (Λ) in
def GN (n : ℕ) (A : Finset α) : Prop :=
  A.card = (n+2)*(n+1)/2 ∧ ∀ x ∈ A, ∃ S : Finset Λ, Cov n A x S
def Big (n : ℕ) (A : Finset α) (l : Λ) : Prop := (tr A l).card = n+1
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
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
variable {α Λ : Type} [Membership α Λ]
noncomputable def cn (T : Finset Λ) (p : α) := (T.filter (p ∈ ·)).card
theorem dc (T : Finset Λ) (B : Finset α) : ∑ p ∈ B, cn T p = ∑ M ∈ T, (tr B M).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := T) (fun p l => p ∈ l)
theorem cn_zero {T : Finset Λ} {p : α} : cn T p = 0 ↔ ∀ M ∈ T, p ∉ M := by
  simp [cn,filter_eq_empty_iff]
noncomputable def lev (T : Finset Λ) (B : Finset α) (i : ℕ) := B.filter (cn T · = i)
theorem mem_lev {T : Finset Λ} {B : Finset α} {i : ℕ} {p : α} :
    p ∈ lev T B i ↔ p ∈ B ∧ cn T p = i := mem_filter
theorem lev_sum {T : Finset Λ} {B : Finset α} (h : ∀ p ∈ B, cn T p ≤ 2) :
    (lev T B 0).card + (lev T B 1).card + (lev T B 2).card = B.card ∧
      ∑ p ∈ B, cn T p = (lev T B 1).card + 2 * (lev T B 2).card := by
  simp only [lev,card_filter,mul_sum]
  rw [card_eq_sum_ones]
  simp only [← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun p hp => ?_ <;> have := h p hp <;> split_ifs <;> omega
variable [Lin α Λ] [Nonempty α]
theorem GL_counts {A : Finset α} (h : GN Λ 4 A) {T : Finset Λ} (hT : ∀ M ∈ T, Big 4 A M) :
    (∀ p ∈ A, cn T p ≤ 2) ∧ (∀ M ∈ T, (lev T (tr A M) 1).card + T.card = 6) ∧
      (lev T A 1).card + T.card * T.card = 6 * T.card ∧
      5 * T.card = (lev T A 1).card + 2 * (lev T A 2).card ∧
      (lev T A 0).card + (lev T A 1).card + (lev T A 2).card = 15 := by
  have c2 : ∀ p ∈ A, cn T p ≤ 2 := by
    intro p hp
    by_contra! big
    obtain ⟨k,l,m,hk,hl,hm,kl,km,lm⟩ := two_lt_card_iff.mp big
    simp only [mem_filter] at hk hl hm
    exact h.conc kl km.symm lm.symm (hT k hk.1) (hT l hl.1) (hT m hm.1) hp hm.2 hk.2 hl.2 (by decide)
  have one (M) (hM : M ∈ T) : (lev T (tr A M) 1).card + T.card = 6 := by
    obtain ⟨s1,s2⟩ := lev_sum (T := T) (B := tr A M) (fun p hp => c2 p (mem_tr.mp hp).1)
    have z : (lev T (tr A M) 0).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr
      fun p hp e => cn_zero.mp e M hM (mem_tr.mp hp).2)
    rw [dc,← add_sum_erase _ _ hM,sum_congr rfl (fun N hN => show _ = 1 by
      obtain ⟨NM,hN⟩ := mem_erase.mp hN
      obtain ⟨p,pa,pM,pN⟩ := h.meet NM (hT M hM) (hT N hN)
      refine card_eq_one.mpr ⟨p,ext fun q => ?_⟩
      simp only [mem_tr,mem_singleton]
      constructor
      · intro hq
        by_contra ne
        exact NM (Lin.eq ne hq.2 pN hq.1.2 pM)
      · rintro rfl
        exact ⟨⟨pa,pM⟩,pN⟩),sum_const,card_erase_of_mem hM] at s2
    have b := hT M hM
    have : tr (tr A M) M = tr A M := filter_true_of_mem fun p hp => (mem_tr.mp hp).2
    rw [Big] at b
    rw [this,b] at s2
    rw [b] at s1
    have := card_pos.mpr ⟨M,hM⟩
    simp only [smul_eq_mul] at s2
    omega
  obtain ⟨s1,s2⟩ := lev_sum (T := T) (B := A) c2
  rw [dc,sum_congr rfl (fun M hM => show _ = 5 from hT M hM),sum_const,smul_eq_mul] at s2
  refine ⟨c2,one,?_,by omega,s1.trans h.1⟩
  have e : (lev T A 1).card = ∑ M ∈ T, (lev T (tr A M) 1).card := by
    rw [card_eq_sum_ones,sum_congr rfl (fun p hp => (mem_lev.mp hp).2.symm),dc]
    exact sum_congr rfl fun M _ => congrArg card (by
      ext p
      simp only [mem_tr,mem_lev]
      tauto)
  rw [e]
  have := sum_congr rfl one
  rw [sum_add_distrib,sum_const,sum_const] at this
  simp only [smul_eq_mul] at this
  omega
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
end Small
variable {X : Finset Point} {D E : Finset (Finset Point)}
end OMA.S_g_gasca_maeztu_7
end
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
theorem line_nonzero {u : Equation} (hu : proper u) {F : Curve} (nd : ¬ form u ∣ F) :
    ∃ p, through u p ∧ valAt p F ≠ 0 := by
  by_contra! no
  obtain ⟨R,size,on⟩ := line_points hu (F.totalDegree+1)
  exact nd (line_dvd_zeros hu le_rfl (by omega) on fun p hp => no p (on p hp))
theorem line_dvd_double {u : Equation} (hu : proper u) {F : Curve} {R : Finset Point}
    (dF : F.totalDegree ≤ R.card) (on : ∀ p ∈ R, through u p) (zero : ∀ p ∈ R, valAt p F = 0)
    {z : Point} (hz : z ∈ R) (jz : jet u z F = 0) : form u ∣ F := by
  let v : Point → Equation := fun p => (u.2.1,-u.1,-(u.2.1*p.1-u.1*p.2))
  have pos : u.2.1*u.2.1-u.1*(-u.1) ≠ 0 := by
    have : 0 < u.1*u.1+u.2.1*u.2.1 := by
      rcases hu with h | h
      · nlinarith [mul_self_pos.mpr h,mul_self_nonneg u.2.1]
      · nlinarith [mul_self_pos.mpr h,mul_self_nonneg u.1]
    intro e; linarith
  have own (p : Point) : valAt p (form (v p)) = 0 := (form_through _ _).mpr (by simp [through,v]; ring)
  have sep (p q : Point) (hp : through u p) (hq : through u q) (ne : q ≠ p) :
      valAt q (form (v p)) ≠ 0 := by
    intro e
    replace e := (form_through _ _).mp e
    simp only [through,v] at e hp hq
    apply ne
    have a : (u.2.1*u.2.1-u.1*(-u.1))*(q.1-p.1) = 0 := by linear_combination u.2.1*e+u.1*(hq-hp)
    have b : (u.2.1*u.2.1-u.1*(-u.1))*(q.2-p.2) = 0 := by linear_combination u.2.1*(hq-hp)-u.1*e
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left pos))
      (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left pos))
  let W : Curve := ∏ p ∈ R, form (v p)
  have dW : W.totalDegree ≤ R.card := (totalDegree_finsetProd _ _).trans (by
    simpa using sum_le_sum (s := R) fun p _ => form_degree (v p))
  obtain ⟨R',size,on'⟩ := line_points hu (R.card+1)
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card (show R.card < R'.card by omega)
  have nW : valAt q W ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p hp => sep p q (on p hp) (on' q hq) fun e => nq (e ▸ hp)
  let c := valAt q F / valAt q W
  have dv : form u ∣ F - C c * W := by
    refine line_dvd_zeros hu (d := R.card) (R := insert q R) ?_ (by rw [card_insert_of_notMem nq]; omega) ?_ ?_
    · refine (totalDegree_sub _ _).trans (max_le dF ?_)
      exact (totalDegree_mul _ _).trans (by simpa using dW)
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      exacts [on' _ hq,on p hp]
    intro p hp
    rw [map_sub,map_mul,show valAt p (C c) = c by simp [valAt]]
    rcases mem_insert.mp hp with rfl | hp
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ nW).symm
    rw [zero p hp,map_prod,prod_eq_zero hp (own p),mul_zero,sub_zero]
  obtain ⟨T,hT⟩ := dv
  have uz := (form_through u z).mpr (on z hz)
  have j := congrArg (jet u z) hT
  rw [jet_sub,jet_scalar,jet_mul,jz,uz,zero_mul,jet_form,mul_comm u.2.1 u.1,sub_self,zero_mul,
    add_zero,zero_sub,neg_eq_zero,show W = form (v z) * ∏ p ∈ R.erase z, form (v p) from
      (mul_prod_erase R (fun p => form (v p)) hz).symm,jet_mul,own z,zero_mul,add_zero,jet_form] at j
  have r : valAt z (∏ p ∈ R.erase z, form (v p)) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p hp => sep p z (on p (mem_erase.mp hp).2) (on z hz)
      (mem_erase.mp hp).1.symm
  have cz : c = 0 := (mul_eq_zero.mp j).resolve_right (mul_ne_zero pos r)
  rw [cz,map_zero,zero_mul,sub_zero] at hT
  exact ⟨T,hT⟩
theorem factor_degree {f g P : Curve} {n : ℕ} (nz : P ≠ 0) (e : P = f*g) (df : f.totalDegree = 1)
    (dP : P.totalDegree ≤ n+1) : g.totalDegree ≤ n := by
  have nf : f ≠ 0 := fun z => nz (by rw [e,z,zero_mul])
  have ng : g ≠ 0 := fun z => nz (by rw [e,z,mul_zero])
  have := totalDegree_mul_of_isDomain nf ng
  rw [← e] at this
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K M F G : Finset Point} {x y z : Point} {u : Finset Point → Equation}
theorem cover_avoids {W : Finset (Finset Point)} (cov : IsCover X x W) (hm : M ∈ W) : x ∉ M := by
  intro hx
  have m : x ∈ W.biUnion id := mem_biUnion.mpr ⟨M,hm,hx⟩
  rw [cov.2.2] at m
  exact notMem_erase _ _ m
theorem SevenTriple.off_others (d : SevenTriple X D) (hk : K ∈ D) (hx : x ∈ K) :
    x ∉ (D.erase K).biUnion id := fun h => by
  obtain ⟨L,hl,xl⟩ := mem_biUnion.mp h
  obtain ⟨ne,ld⟩ := mem_erase.mp hl
  exact disjoint_left.mp (d.apart L ld K hk ne) xl hx
theorem SevenTriple.pencil (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hu : Eqs X u) (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    ∃ (c : ℝ) (Q : Curve), Q.totalDegree ≤ 5 ∧
      lp u (S x) - C c * lp u (S y) = lp u (D.erase K) * Q ∧
      ∀ p ∈ X, p ∉ (D.erase K).biUnion id → (valAt p Q = 0 ↔ p ≠ x ∧ p ≠ y) := by
  have xX := (d.seven K hk).1.sub hx
  have yX := (d.seven K hk).1.sub hy
  obtain ⟨dx,zx⟩ := cover_product cov hu xX
  obtain ⟨dy,zy⟩ := cover_product cov hu yX
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp (show (D.erase K).card = 2 by
    rw [card_erase_of_mem hk,d.size])
  have hA : A ∈ D.erase K := by rw [eq]; simp
  have hB : B ∈ D.erase K := by rw [eq]; simp
  obtain ⟨ak,ad⟩ := mem_erase.mp hA
  obtain ⟨bk,bd⟩ := mem_erase.mp hB
  have la := (d.seven A ad).1
  have lb := (d.seven B bd).1
  have away {L : Finset Point} (hl : L ∈ D.erase K) {p : Point} (hp : p ∈ L) : p ≠ x ∧ p ≠ y := by
    obtain ⟨lk,ld⟩ := mem_erase.mp hl
    have dis := disjoint_left.mp (d.apart L ld K hk lk) hp
    exact ⟨fun e => dis (e ▸ hx),fun e => dis (e ▸ hy)⟩
  have non : ¬ form (u A) ∣ lp u (S y) := fun dv =>
    disjoint_left.mp (d.inside_hits (cov y yX) hk hy).1 (hu.dvd (cov y yX).2.1 la dv) ad
  obtain ⟨p,on,nz⟩ := line_nonzero (hu A la).1 non
  let c := valAt p (lp u (S x)) / valAt p (lp u (S y))
  let H := lp u (S x) - C c * lp u (S y)
  have val (q : Point) : valAt q H = valAt q (lp u (S x)) - c * valAt q (lp u (S y)) := by
    simp only [H]
    rw [map_sub,map_mul,show valAt q (C c) = c by simp [valAt]]
  have dH : H.totalDegree ≤ 7 := (totalDegree_sub _ _).trans (max_le dx
    ((totalDegree_mul _ _).trans (by simpa using dy)))
  have hz {q : Point} (qX : q ∈ X) (a : q ≠ x) (b : q ≠ y) : valAt q H = 0 := by
    rw [val,(zx q qX).mpr a,(zy q qX).mpr b,mul_zero,sub_zero]
  have hxx : valAt x H ≠ 0 := by
    rw [val,(zy x xX).mpr ne,mul_zero,sub_zero]
    exact fun e => (zx x xX).mp e rfl
  have nH : H ≠ 0 := fun e => hxx (by rw [e,map_zero])
  have pA : p ∉ A := fun h => nz ((zy p (la.sub h)).mpr (away hA h).2)
  have dvA : form (u A) ∣ H := by
    refine line_dvd_zeros (hu A la).1 dH (R := insert p A)
      (by rw [card_insert_of_notMem pA,(d.seven A ad).2]; decide) ?_ ?_
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact on
      exact (form_through _ _).mp ((hu.mem la (la.sub hq)).mpr hq)
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · rw [val]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    exact hz (la.sub hq) (away hA hq).1 (away hA hq).2
  obtain ⟨H₁,e₁⟩ := dvA
  have n₁ : H₁ ≠ 0 := fun e => nH (by rw [e₁,e,mul_zero])
  have d₁ : H₁.totalDegree ≤ 6 := factor_degree nH e₁ (form_deg (hu A la).1) dH
  have dvB : form (u B) ∣ H₁ := by
    refine line_dvd_zeros (hu B lb).1 d₁ (R := B) (by rw [(d.seven B bd).2]; decide) ?_ ?_
    · exact fun q hq => (form_through _ _).mp ((hu.mem lb (lb.sub hq)).mpr hq)
    intro q hq
    have e := hz (lb.sub hq) (away hB hq).1 (away hB hq).2
    rw [e₁,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left fun e =>
      disjoint_left.mp (d.apart B bd A ad ab.symm) hq ((hu.mem la (lb.sub hq)).mp e)
  obtain ⟨Q,e₂⟩ := dvB
  have tot : H = lp u (D.erase K) * Q := by
    rw [e₁,e₂,eq,lp,prod_pair ab,mul_assoc]
  refine ⟨c,Q,factor_degree n₁ e₂ (form_deg (hu B lb).1) d₁,tot,?_⟩
  intro q qX off
  have nk : valAt q (lp u (D.erase K)) ≠ 0 := fun e => off ((hu.zero (fun t ht =>
    (d.seven t (mem_erase.mp ht).2).1) qX).mp e)
  have key : valAt q Q = 0 ↔ valAt q H = 0 := by rw [tot,map_mul,mul_eq_zero,or_iff_right nk]
  rw [key]
  constructor
  · intro e
    refine ⟨fun h => hxx (h ▸ e),?_⟩
    rintro rfl
    rw [val,(zx q yX).mpr ne.symm,zero_sub,neg_eq_zero,mul_eq_zero] at e
    have ny : valAt q (lp u (S q)) ≠ 0 := fun e => (zy q yX).mp e rfl
    have cz := e.resolve_right ny
    apply disjoint_left.mp (d.inside_hits (cov x xX) hk hx).1 (hu.dvd (cov x xX).2.1 la ?_) ad
    have : lp u (S x) = H := by simp only [H]; rw [cz,map_zero,zero_mul,sub_zero]
    rw [this]
    exact ⟨H₁,e₁⟩
  exact fun h => hz qX h.1 h.2
theorem SevenTriple.shared (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hu : Eqs X u) (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y)
    (mx : M ∈ S x) (my : M ∈ S y) :
    ∃ R : Curve, R.totalDegree ≤ 4 ∧ ∀ p ∈ X, p ∉ (D.erase K).biUnion id → p ∉ M →
      (valAt p R = 0 ↔ p ≠ x ∧ p ≠ y) := by
  obtain ⟨c,Q,dQ,e,zQ⟩ := d.pencil cov hu hk hx hy ne
  have xX := (d.seven K hk).1.sub hx
  have yX := (d.seven K hk).1.sub hy
  have lm := (cov x xX).2.1 M mx
  have pm := form_prime (hu M lm).1
  have dv : form (u M) ∣ lp u (D.erase K) * Q := by
    rw [← e]
    exact dvd_sub (dvd_prod_of_mem _ mx) (dvd_mul_of_dvd_right (dvd_prod_of_mem _ my) _)
  have dQ' : form (u M) ∣ Q := by
    refine (pm.dvd_mul.mp dv).resolve_left fun a => ?_
    have m := hu.dvd (fun t ht => (d.seven t (mem_erase.mp ht).2).1) lm a
    exact disjoint_left.mp (d.inside_hits (cov x xX) hk hx).1 mx (mem_erase.mp m).2
  obtain ⟨R,eR⟩ := dQ'
  have nQ : Q ≠ 0 := fun z => by
    have := (zQ x xX (d.off_others hk hx)).mp (by rw [z,map_zero])
    exact this.1 rfl
  refine ⟨R,factor_degree nQ eR (form_deg (hu M lm).1) dQ,fun p pX off pm => ?_⟩
  rw [← zQ p pX off,eR,map_mul,mul_eq_zero,or_iff_right (fun e => pm ((hu.mem lm pX).mp e))]
theorem IsLine.meet_once {L : Finset Point} (hl : IsLine X L) (hm : IsLine X M) (ne : L ≠ M)
    {p q : Point} (pl : p ∈ L) (pm : p ∈ M) (ql : q ∈ L) (qm : q ∈ M) : p = q :=
  card_le_one.mp (hl.overlap hm ne) p (mem_inter.mpr ⟨pl,pm⟩) q (mem_inter.mpr ⟨ql,qm⟩)
theorem SevenTriple.double_once (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (mx : M ∈ S x) (my : M ∈ S y)
    (miss : Disjoint M K) : x = y := by
  by_contra ne
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨R,dR,zR⟩ := d.shared cov hu hk hx hy ne mx my
  have lk := (d.seven K hk).1
  have off {p : Point} (hp : p ∈ K) : valAt p R = 0 ↔ p ≠ x ∧ p ≠ y :=
    zR p (lk.sub hp) (d.off_others hk hp) fun h => disjoint_left.mp miss h hp
  have dv : form (u K) ∣ R := by
    refine line_dvd_zeros (hu K lk).1 dR (R := (K.erase x).erase y) ?_ ?_ ?_
    · rw [card_erase_of_mem (mem_erase.mpr ⟨fun e => ne e.symm,hy⟩),card_erase_of_mem hx,(d.seven K hk).2]
      decide
    · intro p hp
      have h := (mem_erase.mp (mem_erase.mp hp).2).2
      exact (form_through _ _).mp ((hu.mem lk (lk.sub h)).mpr h)
    intro p hp
    obtain ⟨a,b⟩ := mem_erase.mp hp
    obtain ⟨b,c⟩ := mem_erase.mp b
    exact (off c).mpr ⟨b,a⟩
  obtain ⟨T,e⟩ := dv
  exact ((off hx).mp (by rw [e,map_mul,(hu.mem lk (lk.sub hx)).mpr hx,zero_mul])).1 rfl
def Rich (X : Finset Point) (D : Finset (Finset Point)) (F : Finset Point) : Prop :=
  IsLine X F ∧ (F \ D.biUnion id).card = 5
theorem SevenTriple.miss_meets (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) (mx : M ∈ S x) (my : M ∈ S y)
    (rich : Rich X D F) (miss : Disjoint M (F \ D.biUnion id)) :
    ∃ z ∈ F ∩ K, z ∉ M ∧ z ≠ x ∧ z ≠ y := by
  by_contra! no
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨R,dR,zR⟩ := d.shared cov hu hk hx hy ne mx my
  have lk := (d.seven K hk).1
  have dvF : form (u F) ∣ R := by
    refine line_dvd_zeros (hu F rich.1).1 dR (R := F \ D.biUnion id) (by rw [rich.2]; decide) ?_ ?_
    · intro p hp
      have h := (mem_sdiff.mp hp).1
      exact (form_through _ _).mp ((hu.mem rich.1 (rich.1.sub h)).mpr h)
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    refine (zR p (rich.1.sub a) (fun h => b (biUnion_subset_biUnion_of_subset_left _
      (erase_subset _ _) h)) (disjoint_right.mp miss hp)).mpr ⟨?_,?_⟩
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hx⟩)
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hy⟩)
  obtain ⟨T,eT⟩ := dvF
  have xM := cover_avoids (cov x (lk.sub hx)) mx
  have nR : R ≠ 0 := fun z => ((zR x (lk.sub hx) (d.off_others hk hx) xM).mp
    (by rw [z,map_zero])).1 rfl
  have dT := factor_degree nR eT (form_deg (hu F rich.1).1) dR
  have km : K ≠ M := fun e => disjoint_left.mp (d.inside_hits (cov x (lk.sub hx)) hk hx).1 mx (e ▸ hk)
  have dvK : form (u K) ∣ T := by
    refine line_dvd_zeros (hu K lk).1 dT (R := ((K.erase x).erase y) \ M) ?_ ?_ ?_
    · have a : ((K.erase x).erase y).card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨fun e => ne e.symm,hy⟩),card_erase_of_mem hx,
          (d.seven K hk).2]
      have b := card_sdiff_add_card_inter ((K.erase x).erase y) M
      have c := (card_le_card (inter_subset_inter_right (u := M) ((erase_subset y _).trans
        (erase_subset x K)))).trans (lk.overlap ((cov x (lk.sub hx)).2.1 M mx) km)
      omega
    · intro p hp
      have h := (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hp).1).2).2
      exact (form_through _ _).mp ((hu.mem lk (lk.sub h)).mpr h)
    intro p hp
    obtain ⟨a,m⟩ := mem_sdiff.mp hp
    obtain ⟨a,b⟩ := mem_erase.mp a
    obtain ⟨b,c⟩ := mem_erase.mp b
    have e := (zR p (lk.sub c) (d.off_others hk c) m).mpr ⟨b,a⟩
    rw [eT,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left fun e =>
      a (no p (mem_inter.mpr ⟨(hu.mem rich.1 (lk.sub c)).mp e,c⟩) m b)
  obtain ⟨T',e'⟩ := dvK
  exact ((zR x (lk.sub hx) (d.off_others hk hx) xM).mp (by
    rw [eT,e',map_mul,map_mul,(hu.mem lk (lk.sub hx)).mpr hx,zero_mul,mul_zero])).1 rfl
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K M F G : Finset Point} {x y z : Point} {u : Finset Point → Equation}
theorem SevenTriple.narrow (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) : (F ∩ D.biUnion id).card ≤ 1 := by
  obtain ⟨S,cov⟩ : ∃ S : Point → Finset (Finset Point), ∀ x ∈ X, IsCover X x (S x) := by
    choose! S hS using fun x (hx : x ∈ X) => obtain_cover h hx
    exact ⟨S,hS⟩
  exact (d.ten_users h cap cov rich.1 rich.2).1
theorem SevenTriple.rich_unused (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (hx : x ∈ K) (rich : Rich X D F) :
    F ∉ S x := fun m => by
  have a := (d.inside_hits (cov x ((d.seven K hk).1.sub hx)) hk hx).2 F m
  have b := d.narrow h cap rich
  omega
theorem SevenTriple.marked_once (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (rich : Rich X D F) (zF : z ∈ F) (zD : z ∈ D.biUnion id)
    (zM : z ∈ M) (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (mx : M ∈ S x) (my : M ∈ S y) : x = y := by
  by_contra ne
  have xX := (d.seven K hk).1.sub hx
  have fm : F ≠ M := fun e => d.rich_unused h cap cov hk hx rich (e ▸ mx)
  obtain ⟨w,hw,wM,_⟩ := d.miss_meets cov hk hx hy ne mx my rich (disjoint_left.mpr fun p pM pF => by
    obtain ⟨a,b⟩ := mem_sdiff.mp pF
    exact b (rich.1.meet_once ((cov x xX).2.1 M mx) fm a pM zF zM ▸ zD))
  obtain ⟨wF,wK⟩ := mem_inter.mp hw
  have e := card_le_one.mp (d.narrow h cap rich) w
    (mem_inter.mpr ⟨wF,mem_biUnion.mpr ⟨K,hk,wK⟩⟩) z (mem_inter.mpr ⟨zF,zD⟩)
  exact wM (e ▸ zM)
theorem SevenTriple.vertex_two (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (rF : Rich X D F) (rG : Rich X D G) (fg : F ≠ G)
    {v : Point} (vF : v ∈ F) (vG : v ∈ G) (vM : v ∈ M) (vD : v ∉ D.biUnion id)
    (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (mx : M ∈ S x) (my : M ∈ S y) (mz : M ∈ S z) :
    ∃ w ∈ (F ∪ G) ∩ K, w ∉ M ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! no
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨R₁,d₁,z₁⟩ := d.shared cov hu hk hx hy xy mx my
  obtain ⟨R₂,d₂,z₂⟩ := d.shared cov hu hk hx hz xz mx mz
  have lk := (d.seven K hk).1
  have lm := (cov x (lk.sub hx)).2.1 M mx
  have fm : F ≠ M := fun e => d.rich_unused h cap cov hk hx rF (e ▸ mx)
  have gm : G ≠ M := fun e => d.rich_unused h cap cov hk hx rG (e ▸ mx)
  have xM := cover_avoids (cov x (lk.sub hx)) mx
  have yM := cover_avoids (cov y (lk.sub hy)) my
  have zM := cover_avoids (cov z (lk.sub hz)) mz
  have o {p : Point} (hp : p ∈ K) := d.off_others hk hp
  obtain ⟨W,dW,zW,vW,w,wK,nw⟩ : ∃ W : Curve, W.totalDegree ≤ 4 ∧
      (∀ p ∈ X, p ∉ (D.erase K).biUnion id → p ∉ M → p ≠ x → p ≠ y → p ≠ z → valAt p W = 0) ∧
      valAt v W = 0 ∧ ∃ w ∈ K, valAt w W ≠ 0 := by
    by_cases v₁ : valAt v R₁ = 0
    · exact ⟨R₁,d₁,fun p pX a b c e _ => (z₁ p pX a b).mpr ⟨c,e⟩,v₁,x,hx,
        fun e => ((z₁ x (lk.sub hx) (o hx) xM).mp e).1 rfl⟩
    refine ⟨C (valAt v R₂) * R₁ - C (valAt v R₁) * R₂,?_,?_,?_,z,hz,?_⟩
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simpa using d₁))
        ((totalDegree_mul _ _).trans (by simpa using d₂)))
    · intro p pX a b c e f
      rw [map_sub,map_mul,map_mul,(z₁ p pX a b).mpr ⟨c,e⟩,(z₂ p pX a b).mpr ⟨c,f⟩]
      ring
    · simp only [map_sub,map_mul,show ∀ c, valAt v (C c) = c from fun c => by simp [valAt]]
      ring
    · simp only [map_sub,map_mul,show ∀ c, valAt z (C c) = c from fun c => by simp [valAt]]
      rw [(z₁ z (lk.sub hz) (o hz) zM).mpr ⟨xz.symm,yz.symm⟩,mul_zero,zero_sub,neg_ne_zero]
      exact mul_ne_zero v₁ fun e => ((z₂ z (lk.sub hz) (o hz) zM).mp e).2 rfl
  have five {L : Finset Point} (r : Rich X D L) (vL : v ∈ L) (lM : L ≠ M) :
      ∀ p ∈ L \ D.biUnion id, valAt p W = 0 := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    by_cases e : p = v
    · exact e ▸ vW
    refine zW p (r.1.sub a) (fun q => b (biUnion_subset_biUnion_of_subset_left _
      (erase_subset _ _) q)) (fun q => e (r.1.meet_once lm lM a q vL vM)) ?_ ?_ ?_
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hx⟩)
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hy⟩)
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hz⟩)
  have on {L : Finset Point} (l : IsLine X L) {p : Point} (hp : p ∈ L) : through (u L) p :=
    (form_through _ _).mp ((hu.mem l (l.sub hp)).mpr hp)
  have nW : W ≠ 0 := fun e => nw (by rw [e,map_zero])
  obtain ⟨T,eT⟩ := line_dvd_zeros (hu F rF.1).1 dW (R := F \ D.biUnion id) (by rw [rF.2]; decide)
    (fun p hp => on rF.1 (mem_sdiff.mp hp).1) (five rF vF fm)
  have nT : T ≠ 0 := fun e => nW (by rw [eT,e,mul_zero])
  have dT := factor_degree nW eT (form_deg (hu F rF.1).1) dW
  obtain ⟨V,eV⟩ := line_dvd_zeros (hu G rG.1).1 dT (R := (G \ D.biUnion id).erase v)
    (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨vG,vD⟩),rG.2]; decide)
    (fun p hp => on rG.1 (mem_sdiff.mp (mem_erase.mp hp).2).1) (fun p hp => by
      obtain ⟨a,b⟩ := mem_erase.mp hp
      have e := five rG vG gm p b
      rw [eT,map_mul] at e
      have pG := (mem_sdiff.mp b).1
      exact (mul_eq_zero.mp e).resolve_left fun e =>
        a (rF.1.meet_once rG.1 fg ((hu.mem rF.1 (rG.1.sub pG)).mp e) pG vF vG))
  have dV := factor_degree nT eV (form_deg (hu G rG.1).1) dT
  have km : K ≠ M := fun e => disjoint_left.mp (d.inside_hits (cov x (lk.sub hx)) hk hx).1 mx (e ▸ hk)
  obtain ⟨V',e'⟩ := line_dvd_zeros (hu K lk).1 dV (R := (((K.erase x).erase y).erase z) \ M) (by
      have a : (((K.erase x).erase y).erase z).card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.symm,hz⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx,(d.seven K hk).2]
      have b := card_sdiff_add_card_inter (((K.erase x).erase y).erase z) M
      have c := (card_le_card (inter_subset_inter_right (u := M) (((erase_subset z _).trans
        (erase_subset y _)).trans (erase_subset x K)))).trans (lk.overlap lm km)
      omega) (fun p hp => on lk (mem_erase.mp (mem_erase.mp (mem_erase.mp
        (mem_sdiff.mp hp).1).2).2).2) (fun p hp => by
      obtain ⟨a,m⟩ := mem_sdiff.mp hp
      obtain ⟨c,a⟩ := mem_erase.mp a
      obtain ⟨b,a⟩ := mem_erase.mp a
      obtain ⟨a,pK⟩ := mem_erase.mp a
      have pX := lk.sub pK
      have e := zW p pX (o pK) m a b c
      rw [eT,eV,map_mul,map_mul] at e
      rcases mul_eq_zero.mp e with e | e
      · exact (c (no p (mem_inter.mpr ⟨mem_union_left _ ((hu.mem rF.1 pX).mp e),pK⟩) m a b)).elim
      rcases mul_eq_zero.mp e with e | e
      · exact (c (no p (mem_inter.mpr ⟨mem_union_right _ ((hu.mem rG.1 pX).mp e),pK⟩) m a b)).elim
      exact e)
  apply nw
  rw [eT,eV,e',map_mul,map_mul,map_mul,(hu.mem lk (lk.sub wK)).mpr wK]
  ring
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K L M A B : Finset Point} {x y z : Point}
def node (L M : Finset Point) : Point := if h : (M ∩ L).Nonempty then h.choose else (0,0)
theorem node_mem (h : (M ∩ L).Nonempty) : node L M ∈ M ∧ node L M ∈ L := by
  rw [node,dif_pos h]
  exact mem_inter.mp h.choose_spec
theorem node_eq (hl : IsLine X L) (hm : IsLine X M) (ne : L ≠ M) {p : Point} (pm : p ∈ M)
    (pl : p ∈ L) : node L M = p :=
  have h := node_mem (L := L) (M := M) ⟨p,mem_inter.mpr ⟨pm,pl⟩⟩
  hl.meet_once hm ne h.2 h.1 pl pm
theorem SevenTriple.cover_nodes (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hl : L ∈ D) :
    ∀ p ∈ L.erase x, ∃ M ∈ S x, p ∈ M ∧ node L M = p := by
  intro p hp
  obtain ⟨ne,pl⟩ := mem_erase.mp hp
  have c := cov x ((d.seven K hk).1.sub hx)
  have : p ∈ (S x).biUnion id := by
    rw [c.2.2]; exact mem_erase.mpr ⟨ne,(d.seven L hl).1.sub pl⟩
  obtain ⟨M,hM,pM⟩ := mem_biUnion.mp this
  exact ⟨M,hM,pM,node_eq (d.seven L hl).1 (c.2.1 M hM) (fun e =>
    disjoint_left.mp (d.inside_hits c hk hx).1 hM (e ▸ hl)) pM pl⟩
theorem SevenTriple.cross_nodes (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hl : L ∈ D) (ne : L ≠ K) :
    (∀ M ∈ S x, (M ∩ L).Nonempty) ∧
      ∀ {G : Type} [CommGroup G] (g : Point → G), ∏ M ∈ S x, g (node L M) = ∏ p ∈ L, g p := by
  have xl : x ∉ L := disjoint_right.mp (d.apart L hl K hk ne) hx
  have ex := d.cover_nodes cov hk hx hl
  rw [erase_eq_of_notMem xl] at ex
  choose! f hf using ex
  have inj : Set.InjOn f L := fun p hp q hq e => by rw [← (hf p hp).2.2,e,(hf q hq).2.2]
  have im : L.image f = S x := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp => (hf p hp).1)
    rw [card_image_of_injOn inj,(d.seven L hl).2,(cov x ((d.seven K hk).1.sub hx)).1]
  constructor
  · intro M hM
    rw [← im] at hM
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hM
    exact ⟨p,mem_inter.mpr ⟨(hf p hp).2.1,hp⟩⟩
  intro G _ g
  rw [← im,prod_image inj]
  exact prod_congr rfl fun p hp => by rw [(hf p hp).2.2]
def ev (u : Equation) (p : Point) : ℝ := u.1*p.1+u.2.1*p.2+u.2.2
theorem slide {w : Equation} (hw : proper w) {a b : Point} (ha : ev w a = 0) (hb : ev w b = 0) :
    ∃ s : ℝ, ∀ u, ev u b = ev u a + s*(u.1*w.2.1-u.2.1*w.1) := by
  unfold ev at *
  have pos : w.1^2+w.2.1^2 ≠ 0 := by rcases hw with h | h <;> positivity
  refine ⟨((b.1-a.1)*w.2.1-(b.2-a.2)*w.1)/(w.1^2+w.2.1^2),fun u => ?_⟩
  field_simp
  linear_combination (u.1*w.1+u.2.1*w.2.1)*(hb-ha)
theorem same_of_two {α η : Equation} (hα : proper α) {p q : Point} (ne : p ≠ q)
    (ap : ev α p = 0) (aq : ev α q = 0) (hp : ev η p = 0) (hq : ev η q = 0) :
    ∃ c : ℝ, η = (c*α.1,c*α.2.1,c*α.2.2) := by
  unfold ev at *
  have det : η.1*α.2.1-η.2.1*α.1 = 0 := by
    by_contra det
    apply ne
    have a : (η.1*α.2.1-η.2.1*α.1)*(p.1-q.1) = 0 := by linear_combination α.2.1*(hp-hq)-η.2.1*(ap-aq)
    have b : (η.1*α.2.1-η.2.1*α.1)*(p.2-q.2) = 0 := by linear_combination η.1*(ap-aq)-α.1*(hp-hq)
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left det))
      (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left det))
  obtain ⟨c,a,b⟩ : ∃ c : ℝ, η.1 = c*α.1 ∧ η.2.1 = c*α.2.1 := by
    rcases hα with h | h
    · exact ⟨η.1/α.1,(div_mul_cancel₀ _ h).symm,by field_simp; linarith⟩
    · exact ⟨η.2.1/α.2.1,by field_simp; linarith,(div_mul_cancel₀ _ h).symm⟩
  refine ⟨c,Prod.ext a (Prod.ext b ?_)⟩
  rw [a,b] at hp
  change η.2.2 = c*α.2.2
  linear_combination hp-c*ap
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K L M A B : Finset Point} {x y z : Point}
def det3 (a b c : Equation) : ℝ := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
  + a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem det_dep {a b c : Equation} (h : det3 a b c = 0) : ∃ r s t : ℝ, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) ∧
    ∀ p, r * ev a p + s * ev b p + t * ev c p = 0 := by
  have e : Matrix.det !![a.1,a.2.1,a.2.2;b.1,b.2.1,b.2.2;c.1,c.2.1,c.2.2] = 0 := by
    rw [Matrix.det_fin_three]
    simp [det3] at h ⊢
    linarith
  obtain ⟨v,nv,hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨v 0,v 1,v 2,?_,fun p => ?_⟩
  · by_contra! no
    exact nv (by ext i; fin_cases i; exacts [no.1,no.2.1,no.2.2])
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  have h₂ := congrFun hv 2
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  unfold ev
  linear_combination p.1*h₀+p.2*h₁+h₂
theorem SevenTriple.miss_once (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) {F : Finset Point} (rich : Rich X D F) (dis : Disjoint F K)
    (miss : Disjoint M (F \ D.biUnion id)) : (K.filter (M ∈ S ·)).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,mx⟩ := mem_filter.mp hx
  obtain ⟨hy,my⟩ := mem_filter.mp hy
  by_contra ne
  obtain ⟨z,hz,_⟩ := d.miss_meets cov hk hx hy ne mx my rich miss
  exact disjoint_left.mp dis (mem_inter.mp hz).1 (mem_inter.mp hz).2
theorem SevenTriple.vertex_twice (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) {F G : Finset Point} (rF : Rich X D F)
    (rG : Rich X D G) (fg : F ≠ G) (dF : Disjoint F K) (dG : Disjoint G K) {v : Point}
    (vF : v ∈ F) (vG : v ∈ G) (vM : v ∈ M) (vD : v ∉ D.biUnion id) :
    (K.filter (M ∈ S ·)).card ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp big
  obtain ⟨hx,mx⟩ := mem_filter.mp hx
  obtain ⟨hy,my⟩ := mem_filter.mp hy
  obtain ⟨hz,mz⟩ := mem_filter.mp hz
  obtain ⟨w,hw,_⟩ := d.vertex_two h cap cov rF rG fg vF vG vM vD hk hx hy hz xy xz yz mx my mz
  obtain ⟨a,b⟩ := mem_inter.mp hw
  rcases mem_union.mp a with a | a
  · exact disjoint_left.mp dF a b
  · exact disjoint_left.mp dG a b
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
namespace Exchange
open Finset
open scoped Classical
def jump (i j m : ℕ) (neg : Bool) (k : ℕ) : ℕ :=
  if k = i ∨ 7 < k then 8 else
    let r := if i < k then k-1 else k
    let p := if i < m then m-1 else m
    let q := if neg then (r+7-p)%7 else (p+13-r)%7
    if j ≤ q then q+1 else q
def run (f g : ℕ → ℕ) : List Bool → ℕ → ℕ
  | [], k => k
  | c :: w, k => if k < 8 then run f g w (bif c then f k else g k) else 8
def clash (f g : ℕ → ℕ) (v w : List Bool) : Bool :=
  decide (3 ≤ ((List.range 8).filter fun k => decide (run f g v k < 8 ∧ run f g v k = run f g w k)).length)
    && (List.range 8).any fun k => decide (run f g v k < 8 ∧ run f g w k < 8 ∧ run f g v k ≠ run f g w k)
def spiral (f g : ℕ → ℕ) : Bool := (List.range 8).any fun a =>
  let b := f a; let c := f b; let d := f c; let e := f d; let h := f e
  decide (b < 8 ∧ c < 8 ∧ d < 8 ∧ e < 8 ∧ h < 8 ∧
    ((g a = b ∧ g b = d ∧ g d = h) ∨ (g a = c ∧ g c = e ∧ g e = h)))
def settled (f g : ℕ → ℕ) : Bool :=
  (List.range 8).any (fun k => decide (f k = k ∨ g k = k ∨ (f k < 8 ∧ f (f k) = k) ∨ (g k < 8 ∧ g (g k) = k)))
  || decide (3 ≤ ((List.range 8).filter fun k => decide (f k < 8 ∧ g (f k) = k)).length)
  || clash f g [true,false] [false,true] || clash f g [true] [false]
  || clash f g [true,false,true] [false,true,false] || clash f g [] [false,false,false]
  || clash f g [] [true,true,true] || clash f g [] [false,false,true] || clash f g [] [true,false,true]
  || spiral f g || spiral g f
theorem all_settled : ∀ i < 8, ∀ j < 8, ∀ m < 9, ∀ a b : Bool, i ≠ j →
    settled (jump i j m a) (jump j i m b) = true := by decide +kernel
def Moves (t : ℕ → ℝ) (α β : ℝ) (f : ℕ → ℕ) : Prop := ∀ k < 8, f k < 8 → t (f k) * t k = α * t k + β
def act (α β γ δ : ℝ) : List Bool → ℝ × ℝ → ℝ × ℝ
  | [], p => p
  | c :: w, p => act α β γ δ w (bif c then (α*p.1+β*p.2,p.1) else (γ*p.1+δ*p.2,p.1))
theorem act_linear (α β γ δ : ℝ) (w : List Bool) :
    ∃ a b c d : ℝ, ∀ p, act α β γ δ w p = (a*p.1+b*p.2,c*p.1+d*p.2) := by
  induction w with
  | nil => exact ⟨1,0,0,1,fun p => by simp [act]⟩
  | cons c w ih =>
    obtain ⟨a,b,c',d,h⟩ := ih
    cases c
    · exact ⟨a*γ+b,a*δ,c'*γ+d,c'*δ,fun p => by simp only [act,h,cond_false]; ext <;> simp <;> ring⟩
    · exact ⟨a*α+b,a*β,c'*α+d,c'*β,fun p => by simp only [act,h,cond_true]; ext <;> simp <;> ring⟩
variable {t : ℕ → ℝ} {f g : ℕ → ℕ} {α β γ δ : ℝ}
theorem run_big (w : List Bool) {k : ℕ} (h : 8 ≤ k) : 8 ≤ run f g w k := by
  cases w with
  | nil => exact h
  | cons c w => simp [run,not_lt.mpr h]
theorem act_run (nz : ∀ k < 8, t k ≠ 0) (hf : Moves t α β f) (hg : Moves t γ δ g) (w : List Bool) :
    ∀ {k : ℕ} {r : ℝ}, r ≠ 0 → run f g w k < 8 →
      ∃ s : ℝ, s ≠ 0 ∧ act α β γ δ w (r*t k,r) = (s*t (run f g w k),s) := by
  induction w with
  | nil => exact fun {k r} hr _ => ⟨r,hr,rfl⟩
  | cons c w ih =>
    intro k r hr h
    have hk : k < 8 := by by_contra q; simp [run,q] at h
    simp only [run,hk,if_true] at h ⊢
    have hc : (bif c then f k else g k) < 8 := by
      by_contra q; exact absurd h (not_lt.mpr (run_big w (not_lt.mp q)))
    obtain ⟨s,hs,e⟩ := ih (r := r*t k) (mul_ne_zero hr (nz k hk)) h
    refine ⟨s,hs,?_⟩
    rw [← e,act]
    congr 1
    cases c
    · have := hg k hk hc
      simp only [cond_false] at this ⊢
      ext <;> simp; linear_combination -r*this
    · have := hf k hk hc
      simp only [cond_true] at this ⊢
      ext <;> simp; linear_combination -r*this
theorem quad_zero {a b c x y z : ℝ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : a*(x+y)+b = 0 := mul_left_cancel₀ (sub_ne_zero.mpr xy) (by linear_combination hx-hy)
  have e2 : a*(x+z)+b = 0 := mul_left_cancel₀ (sub_ne_zero.mpr xz) (by linear_combination hx-hz)
  have ha : a = 0 := mul_left_cancel₀ (sub_ne_zero.mpr yz) (by linear_combination e1-e2)
  subst ha
  have hb : b = 0 := by linear_combination e1
  subst hb
  exact ⟨rfl,rfl,by linear_combination hx⟩
theorem three_of_length {p : ℕ → Bool} (h : 3 ≤ ((List.range 8).filter p).length) :
    ∃ x < 8, ∃ y < 8, ∃ z < 8, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p x = true ∧ p y = true ∧ p z = true := by
  have nd := (List.nodup_range (n := 8)).filter p
  rw [← List.toFinset_card_of_nodup nd] at h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp h
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range] at hx hy hz
  exact ⟨x,hx.1,y,hy.1,z,hz.1,xy,xz,yz,hx.2,hy.2,hz.2⟩
theorem no_clash (inj : ∀ k < 8, ∀ l < 8, t k = t l → k = l) (nz : ∀ k < 8, t k ≠ 0)
    (hf : Moves t α β f) (hg : Moves t γ δ g) (v w : List Bool) : clash f g v w = false := by
  by_contra q
  rw [Bool.not_eq_false,clash,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at q
  obtain ⟨three,k,hk,no⟩ := q
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,px,py,pz⟩ := three_of_length three
  simp only [decide_eq_true_eq,List.mem_range] at px py pz no hk
  obtain ⟨a,b,c,d,ev⟩ := act_linear α β γ δ v
  obtain ⟨a',b',c',d',ew⟩ := act_linear α β γ δ w
  have key (n : ℕ) (h : run f g v n < 8) (h' : run f g w n < 8) :
      ∃ r s : ℝ, r ≠ 0 ∧ s ≠ 0 ∧ r*s*(t (run f g v n)-t (run f g w n)) =
        (a*c'-a'*c)*t n^2+(a*d'+b*c'-a'*d-b'*c)*t n+(b*d'-b'*d) := by
    obtain ⟨r,hr,er⟩ := act_run nz hf hg v one_ne_zero h
    obtain ⟨s,hs,es⟩ := act_run nz hf hg w one_ne_zero h'
    rw [ev] at er; rw [ew] at es
    simp only [Prod.mk.injEq,one_mul,mul_one] at er es
    refine ⟨r,s,hr,hs,?_⟩
    calc r*s*(t (run f g v n)-t (run f g w n)) = (r*t (run f g v n))*s-(s*t (run f g w n))*r := by ring
      _ = _ := by rw [← er.1,← es.1,← er.2,← es.2]; ring
  have zero (n : ℕ) (h : run f g v n < 8 ∧ run f g v n = run f g w n) :
      (a*c'-a'*c)*t n^2+(a*d'+b*c'-a'*d-b'*c)*t n+(b*d'-b'*d) = 0 := by
    obtain ⟨r,s,_,_,e⟩ := key n h.1 (h.2 ▸ h.1)
    rw [← e,h.2,sub_self,mul_zero]
  obtain ⟨z1,z2,z3⟩ := quad_zero (fun e => xy (inj _ hx _ hy e)) (fun e => xz (inj _ hx _ hz e))
    (fun e => yz (inj _ hy _ hz e)) (zero x px) (zero y py) (zero z pz)
  obtain ⟨r,s,hr,hs,e⟩ := key k no.1 no.2.1
  rw [z1,z2,z3] at e
  have : t (run f g v k)-t (run f g w k) = 0 := by
    simpa [hr,hs] using e
  exact no.2.2 (inj _ no.1 _ no.2.1 (sub_eq_zero.mp this))
theorem no_spiral (inj : ∀ k < 8, ∀ l < 8, t k = t l → k = l) (nz : ∀ k < 8, t k ≠ 0)
    (hf : Moves t α β f) (hg : Moves t γ δ g) (hα : α ≠ 0) (hβ : β ≠ 0) (fix : ∀ k < 8, f k ≠ k) :
    spiral f g = false := by
  by_contra q
  rw [Bool.not_eq_false,spiral,List.any_eq_true] at q
  obtain ⟨a,ha,q⟩ := q
  simp only [decide_eq_true_eq,List.mem_range] at ha q
  obtain ⟨hb,hc,hd,he,hh,q⟩ := q
  have e1 := hf _ ha hb
  have e2 := hf _ hb hc
  have e3 := hf _ hc hd
  have e4 := hf _ hd he
  have e5 := hf _ he hh
  have n1 := nz _ ha
  have n2 := nz _ hb
  have n3 := nz _ hc
  have n4 := nz _ hd
  have n5 := nz _ he
  have n6 := nz _ hh
  have ne : t a ^ 2 - α * t a - β ≠ 0 := fun z => fix a ha (inj _ hb _ ha
    (mul_right_cancel₀ n1 (by linear_combination e1-z)))
  have key (u1 u2 u3 w1 w2 w3 k1 k2 k3 : ℝ) (h1 : w1 = γ*u1+δ*k1) (h2 : w2 = γ*u2+δ*k2)
      (h3 : w3 = γ*u3+δ*k3) : (w2*k1-w1*k2)*(u3*k1-u1*k3) = (w3*k1-w1*k3)*(u2*k1-u1*k2) := by
    rw [h1,h2,h3]; ring
  generalize f (f (f (f (f a)))) = i6 at *
  generalize f (f (f (f a))) = i5 at *
  generalize f (f (f a)) = i4 at *
  generalize f (f a) = i3 at *
  generalize f a = i2 at *
  have p2 : t i2 * t a = α*t a+β := e1
  have p3 : t i3 * (t i2 * t a) = α*(α*t a+β)+β*t a := by linear_combination t a*e2+α*p2
  have p4 : t i4 * (t i3 * (t i2 * t a)) = α*(α*(α*t a+β)+β*t a)+β*(α*t a+β) := by
    linear_combination (t i2*t a)*e3+α*p3+β*p2
  have p5 : t i5 * (t i4 * (t i3 * (t i2 * t a))) =
      α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a) := by
    linear_combination (t i3*(t i2*t a))*e4+α*p4+β*p3
  have p6 : t i6 * (t i5 * (t i4 * (t i3 * (t i2 * t a)))) =
      α*(α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a))+
        β*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β)) := by
    linear_combination (t i4*(t i3*(t i2*t a)))*e5+α*p5+β*p4
  have q2 := mul_ne_zero n2 n1
  have q3 := mul_ne_zero n3 q2
  have q4 := mul_ne_zero n4 q3
  have q5 := mul_ne_zero n5 q4
  have q6 := mul_ne_zero n6 q5
  rcases q with ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩
  · have h1 := hg _ ha (r1 ▸ hb)
    have h2 := hg _ hb (r2 ▸ hd)
    have h3 := hg _ hd (r3 ▸ hh)
    rw [r1] at h1; rw [r2] at h2; rw [r3] at h3
    have := key (t a) (t i2*t a*(t i3*(t i2*t a))) (t i4*(t i3*(t i2*t a))*(t i5*(t i4*(t i3*(t i2*t a)))))
      (t i2*t a) (t i2*t a*(t i4*(t i3*(t i2*t a)))) (t i4*(t i3*(t i2*t a))*(t i6*(t i5*(t i4*(t i3*(t i2*t a))))))
      1 (t a*(t i3*(t i2*t a))) (t i3*(t i2*t a)*(t i5*(t i4*(t i3*(t i2*t a)))))
      (by linear_combination h1) (by linear_combination (t a*(t i3*(t i2*t a)))*h2)
      (by linear_combination (t i3*(t i2*t a)*(t i5*(t i4*(t i3*(t i2*t a)))))*h3)
    rw [p6,p5,p4,p3,p2] at this
    rw [p6] at q6
    have z : α*β^2*(t a^2-α*t a-β)^2*
        (α*(α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a))+
        β*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))) = 0 := by linear_combination this
    simp only [mul_eq_zero,pow_eq_zero_iff,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at z
    tauto
  · have h1 := hg _ ha (r1 ▸ hc)
    have h2 := hg _ hc (r2 ▸ he)
    have h3 := hg _ he (r3 ▸ hh)
    rw [r1] at h1; rw [r2] at h2; rw [r3] at h3
    have := key (t a*(t i2*t a)) (t i3*(t i2*t a)*(t i4*(t i3*(t i2*t a))))
      (t i5*(t i4*(t i3*(t i2*t a)))*(t i5*(t i4*(t i3*(t i2*t a)))))
      (t a*(t i3*(t i2*t a))) (t i3*(t i2*t a)*(t i5*(t i4*(t i3*(t i2*t a)))))
      (t i5*(t i4*(t i3*(t i2*t a)))*(t i6*(t i5*(t i4*(t i3*(t i2*t a))))))
      (t i2*t a) (t i2*t a*(t i4*(t i3*(t i2*t a)))) (t i4*(t i3*(t i2*t a))*(t i5*(t i4*(t i3*(t i2*t a)))))
      (by linear_combination (t i2*t a)*h1) (by linear_combination (t i2*t a*(t i4*(t i3*(t i2*t a))))*h2)
      (by linear_combination (t i4*(t i3*(t i2*t a))*(t i5*(t i4*(t i3*(t i2*t a)))))*h3)
    rw [p6,p5,p4,p3,p2] at this
    rw [p5] at q5
    rw [p2] at q2
    have z : α*β^5*(α*t a+β)*(t a^2-α*t a-β)^2*
        (α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a)) = 0 := by
      linear_combination -this
    simp only [mul_eq_zero,pow_eq_zero_iff,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at z
    tauto
theorem not_settled (inj : ∀ k < 8, ∀ l < 8, t k = t l → k = l) (nz : ∀ k < 8, t k ≠ 0)
    (hf : Moves t α β f) (hg : Moves t γ δ g) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (ff : ∀ k < 8, f k ≠ k) (fg : ∀ k < 8, g k ≠ k) : settled f g = false := by
  have two {h : ℕ → ℕ} {a b : ℝ} (hh : Moves t a b h) (ha : a ≠ 0) (fh : ∀ k < 8, h k ≠ k) :
      ∀ k < 8, h k < 8 → h (h k) ≠ k := fun k hk l e => by
    have e1 := hh k hk l
    have e2 := hh _ l (e.symm ▸ hk)
    rw [e] at e2
    exact fh k hk (inj _ l _ hk (mul_left_cancel₀ ha (by linear_combination e1-e2)))
  simp only [settled,no_clash inj nz hf hg,no_spiral inj nz hf hg hα hβ ff,
    no_spiral inj nz hg hf hγ hδ fg,Bool.or_false,Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro k hk
    simp only [decide_eq_true_eq,List.mem_range] at hk ⊢
    rintro (e | e | ⟨l,e⟩ | ⟨l,e⟩)
    · exact ff k hk e
    · exact fg k hk e
    · exact two hf hα ff k hk l e
    · exact two hg hγ fg k hk l e
  · by_contra q
    rw [decide_eq_false_iff_not,not_not] at q
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,px,py,pz⟩ := three_of_length q
    simp only [decide_eq_true_eq] at px py pz
    have quad (k : ℕ) (hk : k < 8) (h : f k < 8 ∧ g (f k) = k) :
        α*t k^2+(β-δ-γ*α)*t k+(-γ*β) = 0 := by
      have e1 := hf k hk h.1
      have e2 := hg _ h.1 (h.2.symm ▸ hk)
      rw [h.2] at e2
      linear_combination (γ-t k)*e1+t k*e2
    exact hα (quad_zero (fun e => xy (inj _ hx _ hy e)) (fun e => xz (inj _ hx _ hz e))
      (fun e => yz (inj _ hy _ hz e)) (quad x hx px) (quad y hy py) (quad z hz pz)).1
end Exchange
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
namespace Exchange
open Finset
open scoped Classical
def below (m : ℕ) (neg : Bool) (k' k : ℕ) : Bool :=
  if k' < m ↔ k < m then (if neg then decide (k' < k) else decide (k < k'))
  else if neg then decide (k < m) else decide (k' < m)
theorem rank_target : ∀ j < 8, ∀ l < 8, l ≠ j →
    ((range 8).filter fun x => x ≠ j ∧ x < l).card = if j < l then l-1 else l := by decide +kernel
theorem rank_source : ∀ i < 8, ∀ m < 9, ∀ a : Bool, ∀ k < 8, k ≠ i →
    ((range 8).filter fun x => x ≠ i ∧ below m a x k = true).card =
      (let r := if i < k then k-1 else k
       let p := if i < m then m-1 else m
       if a then (r+7-p)%7 else (p+13-r)%7) := by decide +kernel
theorem mirror_fixed : ∀ i < 8, ∀ m < 9, ∃ k < 8, jump i i m false k = k := by decide +kernel
variable {t : ℕ → ℝ} {α β γ δ : ℝ} {i j m : ℕ}
theorem image_order (nz : ∀ k < 8, t k ≠ 0) (mono : ∀ k < 8, ∀ l < 8, (t k < t l ↔ k < l))
    (cut : ∀ k < 8, (t k < 0 ↔ k < m)) (hβ : β ≠ 0) {k l : ℕ} (hk : k < 8) (hl : l < 8) :
    α+β/t k < α+β/t l ↔ below m (decide (β < 0)) k l = true := by
  have nk := nz k hk
  have nl := nz l hl
  have e : β/t l-β/t k = β*(t k-t l)/(t k*t l) := by field_simp
  have base : α+β/t k < α+β/t l ↔ 0 < β*(t k-t l)/(t k*t l) := by
    rw [← e]; constructor <;> intro h <;> linarith
  rw [base]
  have ck := cut k hk
  have cl := cut l hl
  rcases lt_or_gt_of_ne hβ with b | b
  · rw [show decide (β < 0) = true from decide_eq_true b]
    unfold below
    by_cases s : (k < m ↔ l < m)
    · have pos : 0 < t k*t l := by
        by_cases c : k < m
        · exact mul_pos_of_neg_of_neg (ck.mpr c) (cl.mpr (s.mp c))
        · exact mul_pos (lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm)
            (lt_of_le_of_ne (not_lt.mp (fun q => c (s.mpr (cl.mp q)))) nl.symm)
      simp only [s,if_true,decide_eq_true_eq]
      rw [div_pos_iff_of_pos_right pos,← mono k hk l hl]
      constructor
      · intro h; by_contra q; nlinarith [not_lt.mp q]
      · intro h; nlinarith
    · simp only [s,if_false,if_true,decide_eq_true_eq]
      by_cases c : k < m
      · have c' : ¬ l < m := fun q => s ⟨fun _ => q,fun _ => c⟩
        have hk0 := ck.mpr c
        have hl0 := lt_of_le_of_ne (not_lt.mp (fun q => c' (cl.mp q))) nl.symm
        simp only [c',iff_false,not_lt]
        exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)
      · have c' : l < m := by by_contra q; exact s ⟨fun h => absurd h c,fun h => absurd h q⟩
        have hl0 := cl.mpr c'
        have hk0 := lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm
        simp only [c',iff_true]
        exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · rw [show decide (β < 0) = false from decide_eq_false (not_lt.mpr b.le)]
    unfold below
    by_cases s : (k < m ↔ l < m)
    · have pos : 0 < t k*t l := by
        by_cases c : k < m
        · exact mul_pos_of_neg_of_neg (ck.mpr c) (cl.mpr (s.mp c))
        · exact mul_pos (lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm)
            (lt_of_le_of_ne (not_lt.mp (fun q => c (s.mpr (cl.mp q)))) nl.symm)
      simp only [s,if_true,Bool.false_eq_true,if_false,decide_eq_true_eq]
      rw [div_pos_iff_of_pos_right pos,← mono l hl k hk]
      constructor
      · intro h; by_contra q; nlinarith [not_lt.mp q]
      · intro h; nlinarith
    · simp only [s,Bool.false_eq_true,if_false,decide_eq_true_eq]
      by_cases c : k < m
      · have c' : ¬ l < m := fun q => s ⟨fun _ => q,fun _ => c⟩
        have hk0 := ck.mpr c
        have hl0 := lt_of_le_of_ne (not_lt.mp (fun q => c' (cl.mp q))) nl.symm
        simp only [c,iff_true]
        exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
      · have c' : l < m := by by_contra q; exact s ⟨fun h => absurd h c,fun h => absurd h q⟩
        have hl0 := cl.mpr c'
        have hk0 := lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm
        simp only [c,iff_false,not_lt]
        exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)
theorem order_pat (nz : ∀ k < 8, t k ≠ 0) (mono : ∀ k < 8, ∀ l < 8, (t k < t l ↔ k < l)) (hm : m < 9)
    (cut : ∀ k < 8, (t k < 0 ↔ k < m)) (hβ : β ≠ 0) (hi : i < 8) (hj : j < 8)
    (maps : ∀ k < 8, k ≠ i → ∃ l < 8, l ≠ j ∧ α+β/t k = t l) :
    ∀ k < 8, k ≠ i → jump i j m (decide (β < 0)) k < 8 ∧ α+β/t k = t (jump i j m (decide (β < 0)) k) := by
  choose! p p8 pj hp using maps
  intro k hk ki
  have inj : ∀ x < 8, ∀ y < 8, t x = t y → x = y := fun x hx y hy e => by
    have a := mono x hx y hy
    have b := mono y hy x hx
    rw [e] at a b
    simp only [lt_self_iff_false,false_iff] at a b
    omega
  have pinj : Set.InjOn p ((range 8).erase i : Finset ℕ) := by
    intro x hx y hy e
    simp only [coe_erase,coe_range,Set.mem_sdiff,Set.mem_Iio,Set.mem_singleton_iff] at hx hy
    have q : α+β/t x = α+β/t y := by rw [hp x hx.1 hx.2,hp y hy.1 hy.2,e]
    have := nz x hx.1
    have := nz y hy.1
    have q' : β/t x = β/t y := add_left_cancel q
    rw [div_eq_div_iff (nz x hx.1) (nz y hy.1)] at q'
    exact inj x hx.1 y hy.1 (mul_left_cancel₀ hβ q'.symm)
  have im : ((range 8).erase i).image p = (range 8).erase j := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simp only [mem_erase,mem_range] at hx ⊢
      exact ⟨pj x hx.2 hx.1,p8 x hx.2 hx.1⟩
    · rw [card_image_of_injOn pinj,card_erase_of_mem (mem_range.mpr hi),card_erase_of_mem (mem_range.mpr hj)]
  have count : ((range 8).filter fun x => x ≠ i ∧ below m (decide (β < 0)) x k = true).card =
      ((range 8).filter fun x => x ≠ j ∧ x < p k).card := by
    have : ((range 8).filter fun x => x ≠ j ∧ x < p k) =
        ((range 8).filter fun x => x ≠ i ∧ below m (decide (β < 0)) x k = true).image p := by
      ext y
      simp only [mem_filter,mem_range,mem_image]
      constructor
      · rintro ⟨y8,yj,yk⟩
        have : y ∈ ((range 8).erase i).image p := im ▸ mem_erase.mpr ⟨yj,mem_range.mpr y8⟩
        obtain ⟨x,hx,rfl⟩ := mem_image.mp this
        simp only [mem_erase,mem_range] at hx
        refine ⟨x,⟨hx.2,hx.1,?_⟩,rfl⟩
        rw [← image_order (α := α) nz mono cut hβ hx.2 hk,hp x hx.2 hx.1,hp k hk ki]
        exact (mono _ (p8 x hx.2 hx.1) _ (p8 k hk ki)).mpr yk
      · rintro ⟨x,⟨x8,xi,b⟩,rfl⟩
        refine ⟨p8 x x8 xi,pj x x8 xi,?_⟩
        rw [← image_order (α := α) nz mono cut hβ x8 hk,hp x x8 xi,hp k hk ki] at b
        exact (mono _ (p8 x x8 xi) _ (p8 k hk ki)).mp b
    rw [this,card_image_of_injOn]
    exact pinj.mono fun x hx => by
      simp only [coe_filter,Set.mem_ofPred_eq,mem_range] at hx
      simp only [coe_erase,coe_range,Set.mem_sdiff,Set.mem_Iio,Set.mem_singleton_iff]
      exact ⟨hx.1,hx.2.1⟩
  rw [rank_source i hi m hm _ k hk ki,rank_target j hj _ (p8 k hk ki) (pj k hk ki)] at count
  have pk := p8 k hk ki
  have pjk := pj k hk ki
  have e : jump i j m (decide (β < 0)) k = p k := by
    unfold jump
    rw [if_neg (by omega)]
    simp only at count ⊢
    rw [count]
    split_ifs <;> omega
  rw [e]
  exact ⟨pk,hp k hk ki⟩
theorem no_exchange {S T : Finset ℝ} (cS : S.card = 7) (cT : T.card = 7) (zS : (0:ℝ) ∉ S)
    (zT : (0:ℝ) ∉ T) (com : 6 ≤ (S ∩ T).card) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (F : ∀ s ∈ S, α+β/s ∈ T) (G : ∀ s ∈ T, γ+δ/s ∈ S) (fF : ∀ s ∈ S, α+β/s ≠ s)
    (fG : ∀ s ∈ T, γ+δ/s ≠ s) : S = T ∧ α = γ ∧ β = δ := by
  obtain ⟨U,cU,zU,a,ha,b,hb,eS,eT⟩ : ∃ U : Finset ℝ, U.card = 8 ∧ (0:ℝ) ∉ U ∧ ∃ a ∈ U, ∃ b ∈ U,
      S = U.erase a ∧ T = U.erase b := by
    by_cases e : S = T
    · subst e
      obtain ⟨M,hM⟩ := Infinite.exists_notMem_finset (insert 0 S)
      rw [mem_insert,not_or] at hM
      refine ⟨insert M S,by rw [card_insert_of_notMem hM.2,cS],?_,M,mem_insert_self _ _,M,
        mem_insert_self _ _,(erase_insert hM.2).symm,(erase_insert hM.2).symm⟩
      rw [mem_insert,not_or]
      exact ⟨Ne.symm hM.1,zS⟩
    · have six : (S ∩ T).card = 6 := by
        by_contra q
        have : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
        have : S ⊆ T := inter_eq_left.mp this
        exact e (eq_of_subset_of_card_le this (by omega))
      have cU : (S ∪ T).card = 8 := by have := card_union_add_card_inter S T; omega
      have miss {V : Finset ℝ} (sub : V ⊆ S ∪ T) (c : V.card = 7) : ∃ a ∈ S ∪ T, V = (S ∪ T).erase a := by
        have : ((S ∪ T) \ V).card = 1 := by rw [card_sdiff_of_subset sub]; omega
        obtain ⟨a,ha⟩ := card_eq_one.mp this
        have ha' : a ∈ (S ∪ T) \ V := ha ▸ mem_singleton_self a
        refine ⟨a,(mem_sdiff.mp ha').1,eq_of_subset_of_card_le (fun x hx => mem_erase.mpr
          ⟨fun q => (mem_sdiff.mp ha').2 (q ▸ hx),sub hx⟩) ?_⟩
        rw [card_erase_of_mem (mem_sdiff.mp ha').1]; omega
      obtain ⟨a,ha,eS⟩ := miss subset_union_left cS
      obtain ⟨b,hb,eT⟩ := miss subset_union_right cT
      exact ⟨S ∪ T,cU,by rw [mem_union,not_or]; exact ⟨zS,zT⟩,a,ha,b,hb,eS,eT⟩
  let o := U.orderEmbOfFin cU
  let t : ℕ → ℝ := fun k => if h : k < 8 then o ⟨k,h⟩ else 0
  have tv {k : ℕ} (h : k < 8) : t k = o ⟨k,h⟩ := dif_pos h
  have tU {k : ℕ} (h : k < 8) : t k ∈ U := by rw [tv h]; exact orderEmbOfFin_mem U cU _
  have sur {x : ℝ} (hx : x ∈ U) : ∃ k < 8, t k = x := by
    have : x ∈ Set.range o := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨k,hk⟩ := this
    exact ⟨k,k.2,by rw [tv k.2]; exact hk⟩
  have mono : ∀ k < 8, ∀ l < 8, (t k < t l ↔ k < l) := fun k hk l hl => by
    rw [tv hk,tv hl,o.lt_iff_lt]; exact Iff.rfl
  have inj : ∀ x < 8, ∀ y < 8, t x = t y → x = y := fun x hx y hy e => by
    rw [tv hx,tv hy] at e
    exact congrArg Fin.val (o.injective e)
  have nz : ∀ k < 8, t k ≠ 0 := fun k hk e => zU (e ▸ tU hk)
  obtain ⟨m,hm,cut⟩ : ∃ m < 9, ∀ k < 8, (t k < 0 ↔ k < m) := by
    by_cases q : ∃ k, k < 8 ∧ ¬ t k < 0
    · refine ⟨Nat.find q,by have := (Nat.find_spec q).1; omega,fun k hk => ⟨fun h => ?_,fun h => ?_⟩⟩
      · by_contra c
        rcases (not_lt.mp c).lt_or_eq with c | c
        · exact (Nat.find_spec q).2 (((mono _ (Nat.find_spec q).1 k hk).mpr c).trans h)
        · exact (Nat.find_spec q).2 (c ▸ h)
      · by_contra c
        exact Nat.find_min q h ⟨hk,c⟩
    · refine ⟨8,by omega,fun k hk => ⟨fun _ => hk,fun _ => ?_⟩⟩
      by_contra c
      exact q ⟨k,hk,c⟩
  obtain ⟨i,hi,rfl⟩ := sur ha
  obtain ⟨j,hj,rfl⟩ := sur hb
  have mS {k : ℕ} (hk : k < 8) (ki : k ≠ i) : t k ∈ S := by
    rw [eS]; exact mem_erase.mpr ⟨fun e => ki (inj k hk i hi e),tU hk⟩
  have mT {k : ℕ} (hk : k < 8) (kj : k ≠ j) : t k ∈ T := by
    rw [eT]; exact mem_erase.mpr ⟨fun e => kj (inj k hk j hj e),tU hk⟩
  have pf := order_pat (α := α) nz mono hm cut hβ hi hj fun k hk ki => by
    have := F _ (mS hk ki)
    rw [eT] at this
    obtain ⟨l,hl,e⟩ := sur (mem_of_mem_erase this)
    exact ⟨l,hl,fun q => (mem_erase.mp this).1 (by rw [← e,q]),e.symm⟩
  have pg := order_pat (α := γ) nz mono hm cut hδ hj hi fun k hk kj => by
    have := G _ (mT hk kj)
    rw [eS] at this
    obtain ⟨l,hl,e⟩ := sur (mem_of_mem_erase this)
    exact ⟨l,hl,fun q => (mem_erase.mp this).1 (by rw [← e,q]),e.symm⟩
  have none (i j m : ℕ) (a : Bool) : jump i j m a i = 8 := by simp [jump]
  have ff : ∀ k < 8, jump i j m (decide (β < 0)) k ≠ k := fun k hk e => by
    by_cases ki : k = i
    · rw [ki,none] at e; omega
    · have := (pf k hk ki).2; rw [e] at this; exact fF _ (mS hk ki) this
  have fg : ∀ k < 8, jump j i m (decide (δ < 0)) k ≠ k := fun k hk e => by
    by_cases kj : k = j
    · rw [kj,none] at e; omega
    · have := (pg k hk kj).2; rw [e] at this; exact fG _ (mT hk kj) this
  have mf : Moves t α β (jump i j m (decide (β < 0))) := fun k hk h => by
    have ki : k ≠ i := fun e => by rw [e,none] at h; omega
    rw [← (pf k hk ki).2]; field_simp [nz k hk]
  have mg : Moves t γ δ (jump j i m (decide (δ < 0))) := fun k hk h => by
    have kj : k ≠ j := fun e => by rw [e,none] at h; omega
    rw [← (pg k hk kj).2]; field_simp [nz k hk]
  by_cases ij : i = j
  · subst ij
    refine ⟨eS.trans eT.symm,?_⟩
    have sb : decide (β < 0) = true := by
      by_contra q
      rw [Bool.not_eq_true] at q
      obtain ⟨k,hk,e⟩ := mirror_fixed i hi m hm
      exact ff k hk (q ▸ e)
    have sd : decide (δ < 0) = true := by
      by_contra q
      rw [Bool.not_eq_true] at q
      obtain ⟨k,hk,e⟩ := mirror_fixed i hi m hm
      exact fg k hk (q ▸ e)
    obtain ⟨x,hx,y,hy,xi,yi,xy⟩ : ∃ x < 8, ∃ y < 8, x ≠ i ∧ y ≠ i ∧ x ≠ y := by
      by_cases a : i = 0
      · exact ⟨1,by omega,2,by omega,by omega,by omega,by omega⟩
      · by_cases b : i = 1
        · exact ⟨0,by omega,2,by omega,by omega,by omega,by omega⟩
        · exact ⟨0,by omega,1,by omega,by omega,by omega,by omega⟩
    rw [sb] at pf; rw [sd] at pg
    have ex := (pf x hx xi).2.trans (pg x hx xi).2.symm
    have ey := (pf y hy yi).2.trans (pg y hy yi).2.symm
    have nx := nz x hx
    have ny := nz y hy
    have ex' : α*t x+β = γ*t x+δ := by field_simp at ex; linarith
    have ey' : α*t y+β = γ*t y+δ := by field_simp at ey; linarith
    have ag : α = γ := by
      have : (t x-t y)*(α-γ) = 0 := by linear_combination ex'-ey'
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (inj x hx y hy (sub_eq_zero.mp h)) xy
      · exact sub_eq_zero.mp h
    exact ⟨ag,by rw [ag] at ex'; linarith⟩
  · have := all_settled i hi j hj m hm (decide (β < 0)) (decide (δ < 0)) ij
    rw [not_settled inj nz mf mg hα hβ hγ hδ ff fg] at this
    exact absurd this Bool.false_ne_true
end Exchange
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {A B E K L M F G : Finset Point} {x y z : Point} {u : Finset Point → Equation}
theorem val_C (p : Point) (c : ℝ) : valAt p (C c) = c := by simp [valAt]
theorem peel_line {w : Equation} (hw : proper w) {J : Curve} {n : ℕ} (dv : form w ∣ J)
    (dJ : J.totalDegree ≤ n+1) : ∃ Q : Curve, J = form w*Q ∧ Q.totalDegree ≤ n := by
  obtain ⟨Q,e⟩ := dv
  by_cases nz : J = 0
  · refine ⟨0,by rw [nz,mul_zero],by simp⟩
  · exact ⟨Q,e,factor_degree nz e (form_deg hw) dJ⟩
theorem seven_combo {w : Equation} (hw : proper w) {P Q : Curve} (dP : P.totalDegree ≤ 7)
    (dQ : Q.totalDegree ≤ 7) {R : Finset Point} (cR : R.card = 7) (on : ∀ p ∈ R, through w p)
    (zP : ∀ p ∈ R, valAt p P = 0) (zQ : ∀ p ∈ R, valAt p Q = 0) (nd : ¬ form w ∣ Q) :
    ∃ r : ℝ, form w ∣ P - C r*Q := by
  obtain ⟨q,oq,nq⟩ := line_nonzero hw nd
  refine ⟨valAt q P/valAt q Q,line_dvd_zeros hw (d := 7) (R := insert q R) ?_ ?_ ?_ ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le dP ((totalDegree_mul _ _).trans (by simpa using dQ)))
  · rw [card_insert_of_notMem (fun h => nq (zQ q h)),cR]; decide
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    exacts [oq,on p hp]
  · intro p hp
    rw [map_sub,map_mul,val_C]
    rcases mem_insert.mp hp with rfl | hp
    · rw [div_mul_cancel₀ _ nq,sub_self]
    · rw [zP p hp,zQ p hp,mul_zero,sub_zero]
structure Mark (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point))
    (u : Finset Point → Equation) (F A : Finset Point) (z : Point) : Prop where
  gc : IsGC 7 X
  cap : Capped X 7
  d : SevenTriple X D
  cov : ∀ x ∈ X, IsCover X x (S x)
  hu : Eqs X u
  rich : Rich X D F
  hA : A ∈ D
  zA : z ∈ A
  zF : z ∈ F
namespace Mark
variable (k : Mark X D S u F A z)
include k
theorem line (hB : B ∈ D) : IsLine X B := (k.d.seven B hB).1
theorem sub (hB : B ∈ D) (hy : y ∈ B) : y ∈ X := (k.line hB).sub hy
theorem zX : z ∈ X := k.sub k.hA k.zA
theorem apart (hB : B ∈ D) (hE : E ∈ D) (ne : B ≠ E) (hy : y ∈ B) : y ∉ E :=
  disjoint_left.mp (k.d.apart B hB E hE ne) hy
theorem ne_of (hB : B ∈ D) (ne : B ≠ A) (hy : y ∈ B) : y ≠ z :=
  fun e => k.apart hB k.hA ne hy (e ▸ k.zA)
theorem zero (hB : B ∈ D) (hy : y ∈ X) : valAt y (form (u B)) = 0 ↔ y ∈ B := k.hu.mem (k.line hB) hy
theorem zeroF (hy : y ∈ X) : valAt y (form (u F)) = 0 ↔ y ∈ F := k.hu.mem k.rich.1 hy
theorem only (hB : B ∈ D) (hy : y ∈ B) (yF : y ∈ F) : y = z :=
  card_le_one.mp (k.d.narrow k.gc k.cap k.rich) y (mem_inter.mpr ⟨yF,mem_biUnion.mpr ⟨B,hB,hy⟩⟩) z
    (mem_inter.mpr ⟨k.zF,mem_biUnion.mpr ⟨A,k.hA,k.zA⟩⟩)
theorem deg (hy : y ∈ X) : (lp u (S y)).totalDegree ≤ 7 := (cover_product k.cov k.hu hy).1
theorem val (hy : y ∈ X) {p : Point} (hp : p ∈ X) : valAt p (lp u (S y)) = 0 ↔ p ≠ y :=
  (cover_product k.cov k.hu hy).2 p hp
theorem nodvd (hB : B ∈ D) (hE : E ∈ D) (hy : y ∈ B) : ¬ form (u E) ∣ lp u (S y) := fun dv =>
  disjoint_left.mp (k.d.inside_hits (k.cov y (k.sub hB hy)) hB hy).1
    (k.hu.dvd (k.cov y (k.sub hB hy)).2.1 (k.line hE) dv) hE
theorem on (hB : B ∈ D) : ∀ p ∈ B, through (u B) p := fun _ hp =>
  (form_through _ _).mp ((k.zero hB (k.sub hB hp)).mpr hp)
theorem jetA (hB : B ∈ D) (hy : y ∈ B) (nA : B ≠ A) :
    jet (u A) z (lp u (S y)) ≠ 0 := fun j => by
  apply k.nodvd hB k.hA hy
  refine line_dvd_double (k.hu A (k.line k.hA)).1 (R := A)
    ((k.deg (k.sub hB hy)).trans (k.d.seven A k.hA).2.ge) (k.on k.hA) (fun p hp => ?_) k.zA j
  exact (k.val (k.sub hB hy) (k.sub k.hA hp)).mpr fun e => k.apart hB k.hA nA hy (e ▸ hp)
theorem FA : F ≠ A := fun e => by
  have := k.d.narrow k.gc k.cap k.rich
  have s : A ⊆ F ∩ D.biUnion id := fun p hp => mem_inter.mpr ⟨e ▸ hp,mem_biUnion.mpr ⟨A,k.hA,hp⟩⟩
  have := card_le_card s
  have := (k.d.seven A k.hA).2
  omega
theorem cross : (u A).2.1*(u F).1-(u A).1*(u F).2.1 ≠ 0 := fun e => by
  have pa := (k.hu A (k.line k.hA)).1
  have ta := (form_through _ _).mp ((k.zero k.hA k.zX).mpr k.zA)
  have tf := (form_through _ _).mp ((k.zeroF k.zX).mpr k.zF)
  unfold through at ta tf
  obtain ⟨c,a,b⟩ : ∃ c : ℝ, (u F).1 = c*(u A).1 ∧ (u F).2.1 = c*(u A).2.1 := by
    rcases pa with h | h
    · exact ⟨(u F).1/(u A).1,(div_mul_cancel₀ _ h).symm,by field_simp; linarith⟩
    · exact ⟨(u F).2.1/(u A).2.1,by field_simp; linarith,(div_mul_cancel₀ _ h).symm⟩
  have t : (u F).2.2 = c*(u A).2.2 := by rw [a,b] at tf; linear_combination tf-c*ta
  apply k.FA
  symm
  apply k.hu.same (k.line k.hA) k.rich.1
  refine ⟨C c,?_⟩
  unfold form
  rw [a,b,t]
  simp only [map_mul]
  ring
theorem slope (hB : B ∈ D) (hy : y ∈ B) (hM : M ∈ S y) (zM : z ∈ M) :
    ∃ s : ℝ, s ≠ 0 ∧ (∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A))) ∧
      jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)) ∧
      ((∀ N ∈ S y, z ∈ N → N = M) → jet (u F) z (lp u (S y)) ≠ 0) := by
  have yX := k.sub hB hy
  have lM := (k.cov y yX).2.1 M hM
  have ta := (form_through _ _).mp ((k.zero k.hA k.zX).mpr k.zA)
  have tf := (form_through _ _).mp ((k.zeroF k.zX).mpr k.zF)
  have tm := (form_through _ _).mp ((k.hu.mem lM k.zX).mpr zM)
  have κ := k.cross
  set a := u A with ha
  set f := u F with hf
  set w := u M with hw
  let κ₀ := a.2.1*f.1-a.1*f.2.1
  let r := (a.2.1*w.1-a.1*w.2.1)/κ₀
  let q := (w.2.1*f.1-w.1*f.2.1)/κ₀
  have e1 : w.1 = r*f.1+q*a.1 := by simp only [r,q,κ₀]; field_simp; ring
  have e2 : w.2.1 = r*f.2.1+q*a.2.1 := by simp only [r,q,κ₀]; field_simp; ring
  have e3 : w.2.2 = r*f.2.2+q*a.2.2 := by
    unfold through at ta tf tm
    rw [e1,e2] at tm
    linear_combination tm-r*tf-q*ta
  have eq : form w = C r*form f+C q*form a := by
    unfold form
    rw [e1,e2,e3]
    simp only [map_add,map_mul]
    ring
  have r0 : r ≠ 0 := fun h => by
    rw [h,map_zero,zero_mul,zero_add] at eq
    have : A = M := k.hu.same (k.line k.hA) lM ⟨C q,by rw [← ha,← hw,eq,mul_comm]⟩
    exact disjoint_left.mp (k.d.inside_hits (k.cov y yX) hB hy).1 hM (this ▸ k.hA)
  have q0 : q ≠ 0 := fun h => by
    rw [h,map_zero,zero_mul,add_zero] at eq
    have : F = M := k.hu.same k.rich.1 lM ⟨C r,by rw [← hf,← hw,eq,mul_comm]⟩
    exact k.d.rich_unused k.gc k.cap k.cov hB hy k.rich (this ▸ hM)
  have split : lp u (S y) = form w*lp u ((S y).erase M) := (mul_prod_erase _ _ hM).symm
  have vw : valAt z (form w) = 0 := (form_through _ _).mpr tm
  have ja : jet a z (lp u (S y)) = r*κ₀*valAt z (lp u ((S y).erase M)) := by
    rw [split,jet_mul,vw,zero_mul,add_zero,jet_form,e1,e2]
    simp only [κ₀]; ring
  have jf : jet f z (lp u (S y)) = -(q*κ₀)*valAt z (lp u ((S y).erase M)) := by
    rw [split,jet_mul,vw,zero_mul,add_zero,jet_form,e1,e2]
    simp only [κ₀]; ring
  refine ⟨-q/r,div_ne_zero (neg_ne_zero.mpr q0) r0,fun p hp => ?_,?_,fun uniq => ?_⟩
  · rw [← k.hu.mem lM hp,← hw,eq,map_add,map_mul,map_mul,val_C,val_C]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; field_simp at h; linear_combination h
  · rw [ja,jf]; field_simp
  · rw [jf]
    refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero q0 κ)) fun h => ?_
    obtain ⟨N,hN,zN⟩ := mem_biUnion.mp ((k.hu.zero (fun t ht => (k.cov y yX).2.1 t
      (mem_of_mem_erase ht)) k.zX).mp h)
    exact (mem_erase.mp hN).1 (uniq N (mem_erase.mp hN).2 zN)
def pos (_ : Mark X D S u F A z) (p : Point) : ℝ := valAt p (form (u F))/valAt p (form (u A))
theorem away (hB : B ∈ D) (ne : B ≠ A) (hy : y ∈ B) : valAt y (form (u A)) ≠ 0 := fun e =>
  k.apart hB k.hA ne hy ((k.zero k.hA (k.sub hB hy)).mp e)
theorem pos_eq (hB : B ∈ D) (ne : B ≠ A) (hy : y ∈ B) :
    valAt y (form (u F)) = k.pos y*valAt y (form (u A)) := (div_mul_cancel₀ _ (k.away hB ne hy)).symm
theorem core {p : Point} (hp : p ∈ F \ D.biUnion id) : p ∈ X ∧ p ∈ F ∧ ∀ L ∈ D, p ∉ L := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  exact ⟨k.rich.1.sub a,a,fun L hL h => b (mem_biUnion.mpr ⟨L,hL,h⟩)⟩
theorem six {J : Curve} (dJ : J.totalDegree ≤ 5) (jz : valAt z J = 0)
    (jt : ∀ p ∈ F \ D.biUnion id, valAt p J = 0) : form (u F) ∣ J := by
  have nz : z ∉ F \ D.biUnion id := fun h => (k.core h).2.2 A k.hA k.zA
  refine line_dvd_zeros (k.hu F k.rich.1).1 dJ (R := insert z (F \ D.biUnion id)) ?_ ?_ ?_
  · rw [card_insert_of_notMem nz,k.rich.2]; decide
  · intro p hp
    apply (form_through _ _).mp
    rcases mem_insert.mp hp with rfl | hp
    exacts [(k.zeroF k.zX).mpr k.zF,(k.zeroF (k.core hp).1).mpr (k.core hp).2.1]
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    exacts [jz,jt p hp]
theorem jet_dvd {J : Curve} (h : form (u F) ∣ J) : jet (u F) z J = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [jet_mul,(k.zeroF k.zX).mpr k.zF,jet_form]
  ring
theorem seven (hB : B ∈ D) {J : Curve} {n : ℕ} (dJ : J.totalDegree ≤ n) (hn : n < 7)
    (z0 : ∀ p ∈ B, valAt p J = 0) : form (u B) ∣ J :=
  line_dvd_zeros (k.hu B (k.line hB)).1 dJ (R := B) (by rw [(k.d.seven B hB).2]; exact hn) (k.on hB) z0
end Mark
namespace Mark
variable (k : Mark X D S u F A z)
include k
theorem quotient (hB : B ∈ D) (hE : E ∈ D) (EA : E ≠ A) (BE : B ≠ E) (hx : x ∈ A)
    (hy : y ∈ B) : ∃ (c : ℝ) (G : Curve), lp u (S x) - C c*lp u (S y) = form (u E)*G ∧
      G.totalDegree ≤ 6 ∧ ∀ p ∈ X, p ≠ x → p ≠ y → p ∉ E → valAt p G = 0 := by
  have xX := k.sub k.hA hx
  have yX := k.sub hB hy
  obtain ⟨c,dv⟩ := seven_combo (k.hu E (k.line hE)).1 (k.deg xX) (k.deg yX) (k.d.seven E hE).2 (k.on hE)
    (fun p hp => (k.val xX (k.sub hE hp)).mpr fun e => k.apart hE k.hA EA hp (e ▸ hx))
    (fun p hp => (k.val yX (k.sub hE hp)).mpr fun e => k.apart hE hB BE.symm hp (e ▸ hy))
    (k.nodvd hB hE hy)
  obtain ⟨G,e,dG⟩ := peel_line (k.hu E (k.line hE)).1 (n := 6) dv ((totalDegree_sub _ _).trans
    (max_le (k.deg xX) ((totalDegree_mul _ _).trans (by simpa using k.deg yX))))
  refine ⟨c,G,e,dG,fun p hp px py pE => ?_⟩
  have := congrArg (valAt p) e
  rw [map_sub,map_mul,map_mul,(k.val xX hp).mpr px,(k.val yX hp).mpr py,mul_zero,sub_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left fun h => pE ((k.zero hE hp).mp h)
theorem moebius (hB : B ∈ D) (hE : E ∈ D) (BA : B ≠ A) (EA : E ≠ A) (BE : B ≠ E) (hx : x ∈ A)
    (xz : x ≠ z) (jx : jet (u F) z (lp u (S x)) ≠ 0) :
    ∃ α β : ℝ, α ≠ 0 ∧ ∀ y ∈ B, ∀ s : ℝ,
      jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)) → s = α+β/k.pos y := by
  choose! c G eG dG zG using fun y (hy : y ∈ B) => k.quotient hB hE EA BE hx hy
  obtain ⟨o,ho⟩ : B.Nonempty := card_pos.mp (by rw [(k.d.seven B hB).2]; decide)
  have lE := (k.hu E (k.line hE)).1
  have nE : form (u E) ≠ 0 := (form_prime lE).ne_zero
  have zE : valAt z (form (u E)) ≠ 0 := fun h => k.apart k.hA hE EA.symm k.zA ((k.zero hE k.zX).mp h)
  have zB : valAt z (form (u B)) ≠ 0 := fun h => k.apart k.hA hB BA.symm k.zA ((k.zero hB k.zX).mp h)
  have az : valAt z (form (u A)) = 0 := (k.zero k.hA k.zX).mpr k.zA
  have fz : valAt z (form (u F)) = 0 := (k.zeroF k.zX).mpr k.zF
  have Gz {y} (hy : y ∈ B) : valAt z (G y) = 0 :=
    zG y hy z k.zX xz.symm (k.ne_of hB BA hy).symm (k.apart k.hA hE EA.symm k.zA)
  have main : ∀ y ∈ B, c y*jet (u A) z (lp u (S y)) = c o*jet (u A) z (lp u (S o)) ∧
      k.pos y*jet (u F) z (G y) = k.pos o*jet (u F) z (G o) := by
    intro y hy
    by_cases yo : y = o
    · rw [yo]; exact ⟨rfl,rfl⟩
    obtain ⟨c',Q,dQ,eQ,_⟩ := k.d.pencil k.cov k.hu hB ho hy (Ne.symm yo)
    have two : D.erase B = {A,E} := by
      symm
      apply eq_of_subset_of_card_le
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact mem_erase.mpr ⟨BA.symm,k.hA⟩
        · rw [mem_singleton.mp ht]; exact mem_erase.mpr ⟨BE.symm,hE⟩
      · rw [card_erase_of_mem hB,k.d.size,card_pair EA.symm]
    rw [two,show lp u {A,E} = form (u A)*form (u E) from prod_pair EA.symm] at eQ
    have same : c y = c o*c' := by
      by_contra ne
      apply k.nodvd hB hE hy
      have : form (u E) ∣ C (c y-c o*c')*lp u (S y) := by
        refine ⟨G o - G y + C (c o)*(form (u A)*Q),?_⟩
        rw [map_sub,map_mul]
        linear_combination eG o ho - eG y hy + C (c o)*eQ
      refine ((form_prime lE).dvd_or_dvd this).resolve_left fun h => ?_
      obtain ⟨R,h⟩ := h
      obtain ⟨p,hp⟩ : E.Nonempty := card_pos.mp (by rw [(k.d.seven E hE).2]; decide)
      have := congrArg (valAt p) h
      rw [map_mul,val_C,(k.zero hE (k.sub hE hp)).mpr hp,zero_mul] at this
      exact ne (sub_eq_zero.mp this)
    have diff : G y - G o = C (c o)*(form (u A)*Q) := by
      apply mul_left_cancel₀ nE
      have h := eG y hy
      rw [same,map_mul] at h
      linear_combination eG o ho - h + C (c o)*eQ
    constructor
    · have := congrArg (jet (u A) z) eQ
      rw [jet_sub,jet_scalar,jet_mul,jet_mul,map_mul,az,jet_form] at this
      rw [same]
      linear_combination -(c o)*this
    · let J : Curve := form (u F)*(C (c o)*Q)+C (k.pos o)*G o-C (k.pos y)*G y
      have dJ : J.totalDegree ≤ 6 := by
        have one := (form_deg (k.hu F k.rich.1).1).le
        have a : (form (u F)*(C (c o)*Q)).totalDegree ≤ 6 := by
          refine (totalDegree_mul _ _).trans ?_
          have : (C (c o)*Q).totalDegree ≤ 5 := (totalDegree_mul _ _).trans (by simpa using dQ)
          omega
        have b (r : ℝ) {p : Point} (hp : p ∈ B) : (C r*G p).totalDegree ≤ 6 :=
          (totalDegree_mul _ _).trans (by simpa using dG p hp)
        exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le a (b _ ho))) (b _ hy))
      have vJ (p : Point) : valAt p J = valAt p (form (u F))*(c o*valAt p Q)+k.pos o*valAt p (G o)-
          k.pos y*valAt p (G y) := by
        simp only [J,map_sub,map_add,map_mul,val_C]
      have dv : form (u B) ∣ J := by
        refine k.seven hB dJ (by decide) fun p hp => ?_
        have pA := k.away hB BA hp
        have pX := k.sub hB hp
        have px : p ≠ x := fun e => k.apart hB k.hA BA hp (e ▸ hx)
        have pE := k.apart hB hE BE hp
        have van {q : Point} (hq : q ∈ B) :
            (valAt p (form (u F))-k.pos q*valAt p (form (u A)))*valAt p (G q) = 0 := by
          by_cases e : p = q
          · subst e; rw [k.pos_eq hB BA hp,sub_self,zero_mul]
          · rw [zG q hq p pX px e pE,mul_zero]
        have df := congrArg (valAt p) diff
        rw [map_sub,map_mul,map_mul,val_C] at df
        apply mul_left_cancel₀ pA
        rw [vJ,mul_zero]
        linear_combination van hy-van ho-valAt p (form (u F))*df
      obtain ⟨J',eJ,dJ'⟩ := peel_line (k.hu B (k.line hB)).1 (n := 5) dv dJ
      have dvF : form (u F) ∣ J' := by
        refine k.six dJ' ?_ fun p hp => ?_
        · refine (mul_eq_zero.mp ?_).resolve_left zB
          rw [← map_mul,← eJ,vJ,fz,Gz ho,Gz hy]; ring
        · obtain ⟨pX,pF,off⟩ := k.core hp
          refine (mul_eq_zero.mp ?_).resolve_left fun h => off B hB ((k.zero hB pX).mp h)
          have px : p ≠ x := fun e => off A k.hA (e ▸ hx)
          rw [← map_mul,← eJ,vJ,(k.zeroF pX).mpr pF,zG o ho p pX px (fun e => off B hB (e ▸ ho)) (off E hE),
            zG y hy p pX px (fun e => off B hB (e ▸ hy)) (off E hE)]
          ring
      have dvJ : form (u F) ∣ C (k.pos o)*G o-C (k.pos y)*G y := by
        have h : form (u F) ∣ J := eJ ▸ dvF.mul_left _
        have : C (k.pos o)*G o-C (k.pos y)*G y = J-form (u F)*(C (c o)*Q) := by simp only [J]; ring
        rw [this]
        exact dvd_sub h (dvd_mul_right _ _)
      have := k.jet_dvd dvJ
      rw [jet_sub,jet_scalar,jet_scalar] at this
      linarith
  let N := c o*jet (u A) z (lp u (S o))
  have rel : ∀ y ∈ B, jet (u F) z (lp u (S x)) =
      c y*jet (u F) z (lp u (S y))+valAt z (form (u E))*jet (u F) z (G y) := fun y hy => by
    have := congrArg (jet (u F) z) (eG y hy)
    rw [jet_sub,jet_scalar,jet_mul,Gz hy] at this
    linear_combination this
  have py : ∀ y ∈ B, k.pos y ≠ 0 := fun y hy h => by
    have := k.pos_eq hB BA hy
    rw [h,zero_mul] at this
    exact k.ne_of hB BA hy (k.only hB hy ((k.zeroF (k.sub hB hy)).mp this))
  have nN : N ≠ 0 := fun h => by
    have := (mul_eq_zero.mp h).resolve_right (k.jetA hB ho BA)
    have e := eG o ho
    rw [this,map_zero,zero_mul,sub_zero] at e
    exact k.nodvd k.hA hE hx ⟨_,e⟩
  refine ⟨jet (u F) z (lp u (S x))/N,-(valAt z (form (u E))*(k.pos o*jet (u F) z (G o)))/N,
    div_ne_zero jx nN,fun y hy s hs => ?_⟩
  obtain ⟨m1,m2⟩ := main y hy
  have r := rel y hy
  have p0 := py y hy
  rw [hs] at r
  have q : N*s = jet (u F) z (lp u (S x))-valAt z (form (u E))*jet (u F) z (G y) := by
    simp only [N]; linear_combination -r-s*m1
  field_simp
  linear_combination k.pos y*q-valAt z (form (u E))*m2
theorem differ (hB : B ∈ D) (hE : E ∈ D) (BA : B ≠ A) (EA : E ≠ A) (BE : B ≠ E) (hx : x ∈ A)
    (xz : x ≠ z) (jx : jet (u F) z (lp u (S x)) ≠ 0) (hy : y ∈ B) {w : Point} (hw : w ∈ E)
    (yw : k.pos y = k.pos w) {s : ℝ} (sy : jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)))
    (sw : jet (u F) z (lp u (S w)) = s*jet (u A) z (lp u (S w))) : False := by
  have xX := k.sub k.hA hx
  have yX := k.sub hB hy
  have wX := k.sub hE hw
  have ny := k.jetA hB hy BA
  have nw := k.jetA hE hw EA
  have lA := (k.hu A (k.line k.hA)).1
  have az : valAt z (form (u A)) = 0 := (k.zero k.hA k.zX).mpr k.zA
  have fz : valAt z (form (u F)) = 0 := (k.zeroF k.zX).mpr k.zF
  have wy : w ≠ y := fun e => k.apart hE hB BE.symm hw (e ▸ hy)
  let U : Curve := C (jet (u A) z (lp u (S w)))*lp u (S y)-C (jet (u A) z (lp u (S y)))*lp u (S w)
  have dU : U.totalDegree ≤ 7 := (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by simpa using k.deg yX)) ((totalDegree_mul _ _).trans (by simpa using k.deg wX)))
  have vU (p : Point) : valAt p U = jet (u A) z (lp u (S w))*valAt p (lp u (S y))-
      jet (u A) z (lp u (S y))*valAt p (lp u (S w)) := by simp only [U,map_sub,map_mul,val_C]
  have zU {p : Point} (hp : p ∈ X) (a : p ≠ y) (b : p ≠ w) : valAt p U = 0 := by
    rw [vU,(k.val yX hp).mpr a,(k.val wX hp).mpr b]; ring
  have dvA : form (u A) ∣ U := by
    refine line_dvd_double lA (R := A) (dU.trans (k.d.seven A k.hA).2.ge) (k.on k.hA) (fun p hp => ?_) k.zA ?_
    · exact zU (k.sub k.hA hp) (fun e => k.apart k.hA hB BA.symm hp (e ▸ hy))
        (fun e => k.apart k.hA hE EA.symm hp (e ▸ hw))
    · simp only [U]; rw [jet_sub,jet_scalar,jet_scalar]; ring
  obtain ⟨V,eV,dV⟩ := peel_line lA (n := 6) dvA dU
  have Vz : valAt z V = 0 := by
    have : jet (u F) z U = 0 := by simp only [U]; rw [jet_sub,jet_scalar,jet_scalar,sy,sw]; ring
    rw [eV,jet_mul,az,zero_mul,add_zero,jet_form] at this
    exact (mul_eq_zero.mp this).resolve_left fun h => k.cross (by linear_combination -h)
  have zV {p : Point} (hp : p ∈ X) (a : p ≠ y) (b : p ≠ w) (c : p ∉ A) : valAt p V = 0 := by
    have := zU hp a b
    rw [eV,map_mul] at this
    exact (mul_eq_zero.mp this).resolve_left fun h => c ((k.zero k.hA hp).mp h)
  let T : Curve := V*(form (u F)-C (k.pos y)*form (u A))
  have vT (p : Point) : valAt p T = valAt p V*(valAt p (form (u F))-k.pos y*valAt p (form (u A))) := by
    simp only [T,map_sub,map_mul,val_C]
  have dT : T.totalDegree ≤ 7 := by
    have : (form (u F)-C (k.pos y)*form (u A)).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le
      (form_deg (k.hu F k.rich.1).1).le ((totalDegree_mul _ _).trans (by simpa using (form_deg lA).le)))
    exact (totalDegree_mul _ _).trans (by omega)
  have zT {L : Finset Point} (hL : L ∈ D) (LA : L ≠ A) (h : L = B ∨ L = E) : ∀ p ∈ L, valAt p T = 0 := by
    intro p hp
    rw [vT]
    by_cases a : p = y
    · rw [a,k.pos_eq hB BA hy,sub_self,mul_zero]
    by_cases b : p = w
    · rw [b,k.pos_eq hE EA hw,yw,sub_self,mul_zero]
    rw [zV (k.sub hL hp) a b (k.apart hL k.hA LA hp),zero_mul]
  have zP {L : Finset Point} (hL : L ∈ D) (LA : L ≠ A) : ∀ p ∈ L, valAt p (lp u (S x)) = 0 :=
    fun p hp => (k.val xX (k.sub hL hp)).mpr fun e => k.apart hL k.hA LA hp (e ▸ hx)
  obtain ⟨r,dvB⟩ := seven_combo (k.hu B (k.line hB)).1 dT (k.deg xX) (k.d.seven B hB).2 (k.on hB)
    (zT hB BA (.inl rfl)) (zP hB BA) (k.nodvd k.hA hB hx)
  obtain ⟨Q,eQ,dQ⟩ := peel_line (k.hu B (k.line hB)).1 (n := 6) dvB ((totalDegree_sub _ _).trans
    (max_le dT ((totalDegree_mul _ _).trans (by simpa using k.deg xX))))
  have vQ (p : Point) : valAt p T-r*valAt p (lp u (S x)) = valAt p (form (u B))*valAt p Q := by
    have := congrArg (valAt p) eQ
    rw [map_sub,map_mul (valAt p) (C r),map_mul (valAt p) (form (u B)),val_C] at this
    exact this
  have dvE : form (u E) ∣ Q := by
    refine k.seven hE dQ (by decide) fun p hp => ?_
    have := vQ p
    rw [zT hE EA (.inr rfl) p hp,zP hE EA p hp,mul_zero,sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left fun h =>
      k.apart hE hB BE.symm hp ((k.zero hB (k.sub hE hp)).mp h)
  obtain ⟨R,eR,dR⟩ := peel_line (k.hu E (k.line hE)).1 (n := 5) dvE dQ
  have zR {p : Point} (hp : p ∈ X) (a : p ∉ B) (b : p ∉ E) (h1 : valAt p V = 0)
      (h2 : valAt p (lp u (S x)) = 0) : valAt p R = 0 := by
    have := vQ p
    rw [vT,h1,h2,eR,map_mul,zero_mul,mul_zero,sub_zero] at this
    have h1 := (mul_eq_zero.mp this.symm).resolve_left fun h => a ((k.zero hB hp).mp h)
    exact (mul_eq_zero.mp h1).resolve_left fun h => b ((k.zero hE hp).mp h)
  have dvF : form (u F) ∣ R := by
    refine k.six dR (zR k.zX (k.apart k.hA hB BA.symm k.zA) (k.apart k.hA hE EA.symm k.zA) Vz
      ((k.val xX k.zX).mpr xz.symm)) fun p hp => ?_
    obtain ⟨pX,_,off⟩ := k.core hp
    exact zR pX (off B hB) (off E hE) (zV pX (fun e => off B hB (e ▸ hy)) (fun e => off E hE (e ▸ hw))
      (off A k.hA)) ((k.val xX pX).mpr fun e => off A k.hA (e ▸ hx))
  have r0 : r = 0 := by
    have h : form (u F) ∣ T-C r*lp u (S x) := by rw [eQ,eR]; exact (dvF.mul_left _).mul_left _
    have := k.jet_dvd h
    rw [jet_sub,jet_scalar] at this
    have t : jet (u F) z T = 0 := by
      simp only [T]
      rw [jet_mul,Vz,jet_sub,jet_scalar,map_sub,map_mul,fz,az]; ring
    rw [t,zero_sub,neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_right jx
  have pB : form (u B) ∣ V := by
    have h : form (u B) ∣ T := by
      have := dvB
      rwa [r0,map_zero,zero_mul,sub_zero] at this
    refine ((form_prime (k.hu B (k.line hB)).1).dvd_or_dvd h).resolve_right fun h => ?_
    obtain ⟨p,hp,py⟩ := exists_mem_ne (by rw [(k.d.seven B hB).2]; decide) y
    obtain ⟨Z,h⟩ := h
    apply k.apart k.hA hB BA.symm k.zA
    apply (k.zero hB k.zX).mp
    have dZ : Z.totalDegree ≤ 0 := by
      by_cases n : form (u F)-C (k.pos y)*form (u A) = 0
      · have : Z = 0 := by
          rw [n] at h
          exact (mul_eq_zero.mp h.symm).resolve_left (form_prime (k.hu B (k.line hB)).1).ne_zero
        rw [this]; simp
      · exact factor_degree n h (form_deg (k.hu B (k.line hB)).1) ((totalDegree_sub _ _).trans (max_le
          (form_deg (k.hu F k.rich.1).1).le ((totalDegree_mul _ _).trans (by simpa using (form_deg lA).le))))
    have cZ := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp dZ)
    have at_z := congrArg (valAt z) h
    rw [map_sub,map_mul,map_mul,fz,az,mul_zero,sub_zero] at at_z
    refine (mul_eq_zero.mp at_z.symm).resolve_right fun q => ?_
    rw [cZ,val_C] at q
    rw [cZ,q,map_zero,mul_zero] at h
    apply k.FA
    refine (k.hu.same (k.line k.hA) k.rich.1 ⟨C (k.pos y),?_⟩).symm
    rw [mul_comm]; exact sub_eq_zero.mp h
  have bad : valAt y U = 0 := by
    obtain ⟨Z,h⟩ := pB
    rw [eV,h,map_mul,map_mul,(k.zero hB yX).mpr hy]; ring
  rw [vU,(k.val wX yX).mpr wy.symm,mul_zero,sub_zero] at bad
  exact (mul_eq_zero.mp bad).elim nw fun h => (k.val yX yX).mp h rfl
end Mark
theorem val_form (w : Equation) (p : Point) : valAt p (form w) = ev w p := by
  simp [valAt,form,ev]
namespace Mark
variable (k : Mark X D S u F A z)
include k
theorem hits (hK : K ∈ D) (hy : y ∈ K) (yz : y ≠ z) : ∃ M ∈ S y, z ∈ M := by
  have : z ∈ (S y).biUnion id := by
    rw [(k.cov y (k.sub hK hy)).2.2]; exact mem_erase.mpr ⟨yz.symm,k.zX⟩
  exact mem_biUnion.mp this
theorem pos_inj (hB : B ∈ D) (BA : B ≠ A) {p q : Point} (hp : p ∈ B) (hq : q ∈ B)
    (e : k.pos p = k.pos q) : p = q := by
  by_contra ne
  have ep := k.pos_eq hB BA hp
  have eq := k.pos_eq hB BA hq
  rw [← e] at eq
  simp only [val_form] at ep eq
  have zz : ∀ {r}, r ∈ B → ev (u B) r = 0 := fun hr => by
    rw [← val_form]; exact (k.zero hB (k.sub hB hr)).mpr hr
  let s := k.pos p
  obtain ⟨c,hc⟩ := same_of_two (α := u B)
    (η := ((u F).1-s*(u A).1,(u F).2.1-s*(u A).2.1,(u F).2.2-s*(u A).2.2)) (k.hu B (k.line hB)).1 ne
    (zz hp) (zz hq) (by simp only [ev] at ep ⊢; linear_combination ep) (by simp only [ev] at eq ⊢; linear_combination eq)
  have az : ev (u A) z = 0 := by rw [← val_form]; exact (k.zero k.hA k.zX).mpr k.zA
  have fz : ev (u F) z = 0 := by rw [← val_form]; exact (k.zeroF k.zX).mpr k.zF
  have bz : ev (u B) z ≠ 0 := fun h => k.apart k.hA hB BA.symm k.zA
    ((k.zero hB k.zX).mp (by rw [val_form]; exact h))
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1,h2,h3⟩ := hc
  have c0 : c = 0 := by
    refine (mul_eq_zero.mp (?_ : c*ev (u B) z = 0)).resolve_right bz
    simp only [ev] at az fz ⊢
    linear_combination fz-s*az-z.1*h1-z.2*h2-h3
  rw [c0,zero_mul] at h1 h2
  exact k.cross (by linear_combination (u A).2.1*h1-(u A).1*h2)
theorem lands (hK : K ∈ D) (hy : y ∈ K) (hL : L ∈ D) (LA : L ≠ A) (LK : L ≠ K) (hM : M ∈ S y)
    {s : ℝ} (sl : ∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A))) :
    ∃ p ∈ L, p ∈ M ∧ k.pos p = s := by
  obtain ⟨p,hp⟩ := (k.d.cross_nodes k.cov hK hy hL LK).1 M hM
  obtain ⟨pM,pL⟩ := mem_inter.mp hp
  refine ⟨p,pL,pM,?_⟩
  have := (sl p (k.sub hL pL)).mp pM
  unfold Mark.pos
  rw [this,mul_div_cancel_right₀ _ (k.away hL LA pL)]
theorem same_slope (hK : K ∈ D) (hL : L ∈ D) (LA : L ≠ A) (LK : L ≠ K) {y' : Point} (hy : y ∈ K)
    (hy' : y' ∈ K) {M' : Finset Point} (hM : M ∈ S y) (hM' : M' ∈ S y') (zM : z ∈ M) (zM' : z ∈ M') {s : ℝ}
    (sl : ∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A)))
    (sl' : ∀ p ∈ X, p ∈ M' ↔ valAt p (form (u F)) = s*valAt p (form (u A))) : y = y' := by
  obtain ⟨p,pL,pM,_⟩ := k.lands hK hy hL LA LK hM sl
  have pX := k.sub hL pL
  have pM' := (sl' p pX).mpr ((sl p pX).mp pM)
  have e : M = M' := by
    by_contra ne
    exact k.ne_of hL LA pL (((k.cov y (k.sub hK hy)).2.1 M hM).meet_once
      ((k.cov y' (k.sub hK hy')).2.1 M' hM') ne pM pM' zM zM')
  exact k.d.marked_once k.gc k.cap k.cov k.rich k.zF (mem_biUnion.mpr ⟨A,k.hA,k.zA⟩) zM hK hy hy' hM (e ▸ hM')
theorem reference (hB : B ∈ D) (BA : B ≠ A) : ∃ x ∈ A, x ≠ z ∧ jet (u F) z (lp u (S x)) ≠ 0 := by
  by_contra no
  push Not at no
  let W := fun x : Point => (S x).filter (z ∈ ·)
  have two : ∀ x ∈ A.erase z, 2 ≤ (W x).card := fun x hx => by
    obtain ⟨xz,xA⟩ := mem_erase.mp hx
    obtain ⟨M,hM,zM⟩ := k.hits k.hA xA xz
    obtain ⟨s,_,_,_,uniq⟩ := k.slope k.hA xA hM zM
    have : ∃ N ∈ S x, z ∈ N ∧ N ≠ M := by
      by_contra q
      push Not at q
      exact uniq q (no x xA xz)
    obtain ⟨N,hN,zN,ne⟩ := this
    exact one_lt_card.mpr ⟨N,mem_filter.mpr ⟨hN,zN⟩,M,mem_filter.mpr ⟨hM,zM⟩,ne⟩
  have dis : ∀ x ∈ A.erase z, ∀ y ∈ A.erase z, x ≠ y → Disjoint (W x) (W y) := fun x hx y hy ne =>
    disjoint_left.mpr fun M a b => ne (k.d.marked_once k.gc k.cap k.cov k.rich k.zF
      (mem_biUnion.mpr ⟨A,k.hA,k.zA⟩) (mem_filter.mp a).2 k.hA (mem_erase.mp hx).2 (mem_erase.mp hy).2
      (mem_filter.mp a).1 (mem_filter.mp b).1)
  have total : 12 ≤ ((A.erase z).biUnion W).card := by
    rw [card_biUnion dis]
    have := sum_le_sum two
    rw [sum_const,card_erase_of_mem k.zA,(k.d.seven A k.hA).2] at this
    simpa using this
  have small : ((A.erase z).biUnion W).card ≤ B.card := by
    have get {M : Finset Point} (hM : M ∈ (A.erase z).biUnion W) :
        IsLine X M ∧ z ∈ M ∧ node B M ∈ M ∧ node B M ∈ B := by
      obtain ⟨x,hx,hM⟩ := mem_biUnion.mp hM
      obtain ⟨hM,zM⟩ := mem_filter.mp hM
      have xA := (mem_erase.mp hx).2
      exact ⟨(k.cov x (k.sub k.hA xA)).2.1 M hM,zM,node_mem ((k.d.cross_nodes k.cov k.hA xA hB BA).1 M hM)⟩
    refine card_le_card_of_injOn (node B) (fun M hM => (get hM).2.2.2) fun M hM N hN e => ?_
    obtain ⟨lM,zM,a,b⟩ := get hM
    obtain ⟨lN,zN,a',_⟩ := get hN
    by_contra ne
    exact k.ne_of hB BA b (lM.meet_once lN ne a ((show node B M = node B N from e) ▸ a') zM zN)
  rw [(k.d.seven B hB).2] at small
  omega
theorem absurd_mark : False := by
  obtain ⟨B,E,BE,eq⟩ := card_eq_two.mp (show (D.erase A).card = 2 by
    rw [card_erase_of_mem k.hA,k.d.size])
  obtain ⟨BA,hB⟩ := mem_erase.mp (show B ∈ D.erase A by rw [eq]; simp)
  obtain ⟨EA,hE⟩ := mem_erase.mp (show E ∈ D.erase A by rw [eq]; simp)
  obtain ⟨x,hx,xz,jx⟩ := k.reference hB BA
  obtain ⟨α,β,hα,mB⟩ := k.moebius hB hE BA EA BE hx xz jx
  obtain ⟨γ,δ,hγ,mE⟩ := k.moebius hE hB EA BA BE.symm hx xz jx
  have step {K L : Finset Point} (hK : K ∈ D) (KA : K ≠ A) (hL : L ∈ D) (LA : L ≠ A) (LK : L ≠ K)
      {a b : ℝ} (m : ∀ y ∈ K, ∀ s : ℝ, jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)) → s = a+b/k.pos y) :
      b ≠ 0 ∧ ∀ y ∈ K, (∃ p ∈ L, k.pos p = a+b/k.pos y) ∧ a+b/k.pos y ≠ k.pos y ∧
        jet (u F) z (lp u (S y)) = (a+b/k.pos y)*jet (u A) z (lp u (S y)) := by
    constructor
    · rintro rfl
      obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < K.card by rw [(k.d.seven K hK).2]; decide)
      obtain ⟨M,hM,zM⟩ := k.hits hK hp (k.ne_of hK KA hp)
      obtain ⟨N,hN,zN⟩ := k.hits hK hq (k.ne_of hK KA hq)
      obtain ⟨s,_,sl,js,_⟩ := k.slope hK hp hM zM
      obtain ⟨s',_,sl',js',_⟩ := k.slope hK hq hN zN
      have e := m p hp s js
      have e' := m q hq s' js'
      rw [zero_div,add_zero] at e e'
      subst e; subst e'
      exact ne (k.same_slope hK hL LA LK hp hq hM hN zM zN sl sl')
    · intro y hy
      obtain ⟨M,hM,zM⟩ := k.hits hK hy (k.ne_of hK KA hy)
      obtain ⟨s,_,sl,js,_⟩ := k.slope hK hy hM zM
      have e := m y hy s js
      rw [← e]
      obtain ⟨p,pL,_,ps⟩ := k.lands hK hy hL LA LK hM sl
      refine ⟨⟨p,pL,ps⟩,fun h => ?_,js⟩
      apply cover_avoids (k.cov y (k.sub hK hy)) hM
      rw [sl y (k.sub hK hy),h]
      exact k.pos_eq hK KA hy
  obtain ⟨hβ,fB⟩ := step hB BA hE EA BE.symm mB
  obtain ⟨hδ,fE⟩ := step hE EA hB BA BE mE
  have card {K : Finset Point} (hK : K ∈ D) (KA : K ≠ A) : (K.image k.pos).card = 7 := by
    rw [card_image_of_injOn (fun p hp q hq e => k.pos_inj hK KA hp hq e),(k.d.seven K hK).2]
  have zero {K : Finset Point} (hK : K ∈ D) (KA : K ≠ A) : (0:ℝ) ∉ K.image k.pos := fun h => by
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    have := k.pos_eq hK KA hp
    rw [e,zero_mul] at this
    exact k.ne_of hK KA hp (k.only hK hp ((k.zeroF (k.sub hK hp)).mp this))
  have com : 6 ≤ (B.image k.pos ∩ E.image k.pos).card := by
    have ex : ∀ x ∈ A.erase z, ∃ s : ℝ, ∃ M ∈ S x, z ∈ M ∧
        ∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A)) := fun x hx => by
      obtain ⟨xz,xA⟩ := mem_erase.mp hx
      obtain ⟨M,hM,zM⟩ := k.hits k.hA xA xz
      obtain ⟨s,_,sl,_⟩ := k.slope k.hA xA hM zM
      exact ⟨s,M,hM,zM,sl⟩
    choose! s M hM zM sl using ex
    have : (A.erase z).card ≤ (B.image k.pos ∩ E.image k.pos).card := by
      refine card_le_card_of_injOn s (fun x hx => ?_) fun x hx y hy e => ?_
      · have xA := (mem_erase.mp hx).2
        obtain ⟨p,pB,_,ep⟩ := k.lands k.hA xA hB BA BA (hM x hx) (sl x hx)
        obtain ⟨q,qE,_,eq⟩ := k.lands k.hA xA hE EA EA (hM x hx) (sl x hx)
        exact mem_inter.mpr ⟨mem_image.mpr ⟨p,pB,ep⟩,mem_image.mpr ⟨q,qE,eq⟩⟩
      · exact k.same_slope k.hA hB BA BA (mem_erase.mp hx).2 (mem_erase.mp hy).2 (hM x hx) (hM y hy)
          (zM x hx) (zM y hy) (sl x hx) (e ▸ sl y hy)
    rwa [card_erase_of_mem k.zA,(k.d.seven A k.hA).2] at this
  obtain ⟨same,rfl,rfl⟩ := Exchange.no_exchange (card hB BA) (card hE EA) (zero hB BA) (zero hE EA) com hα hβ hγ hδ
    (fun s hs => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      obtain ⟨p,hp,e⟩ := (fB y hy).1
      exact mem_image.mpr ⟨p,hp,e⟩)
    (fun s hs => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      obtain ⟨p,hp,e⟩ := (fE y hy).1
      exact mem_image.mpr ⟨p,hp,e⟩)
    (fun s hs => by obtain ⟨y,hy,rfl⟩ := mem_image.mp hs; exact (fB y hy).2.1)
    (fun s hs => by obtain ⟨y,hy,rfl⟩ := mem_image.mp hs; exact (fE y hy).2.1)
  obtain ⟨y,hy⟩ : B.Nonempty := card_pos.mp (by rw [(k.d.seven B hB).2]; decide)
  have : k.pos y ∈ E.image k.pos := same ▸ mem_image_of_mem _ hy
  obtain ⟨w,hw,e⟩ := mem_image.mp this
  exact k.differ hB hE BA EA BE hx xz jx hy hw e.symm (fB y hy).2.2 (e ▸ (fE w hw).2.2)
end Mark
theorem SevenTriple.unmarked (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) : Disjoint F (D.biUnion id) := by
  rw [disjoint_left]
  intro z zF hz
  obtain ⟨A,hA,zA⟩ := mem_biUnion.mp hz
  choose! S hS using fun x (hx : x ∈ X) => obtain_cover h hx
  obtain ⟨u,hu⟩ := eqs_exist X
  exact (Mark.mk h cap d hS hu rich hA zA zF).absurd_mark
theorem SevenTriple.rich_five (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) : F.card = 5 := by
  rw [← rich.2,sdiff_eq_self_of_disjoint (d.unmarked h cap rich)]
theorem SevenTriple.unfull_once (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (rich : Rich X D F)
    (miss : Disjoint M (F \ D.biUnion id)) : (K.filter (M ∈ S ·)).card ≤ 1 :=
  d.miss_once cov hk rich ((d.unmarked h cap rich).mono_right (subset_biUnion_of_mem id hk)) miss
theorem SevenTriple.vertex_most_two (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (rF : Rich X D F) (rG : Rich X D G) (fg : F ≠ G)
    {v : Point} (vF : v ∈ F) (vG : v ∈ G) (vM : v ∈ M) : (K.filter (M ∈ S ·)).card ≤ 2 :=
  d.vertex_twice h cap cov hk rF rG fg
    ((d.unmarked h cap rF).mono_right (subset_biUnion_of_mem id hk))
    ((d.unmarked h cap rG).mono_right (subset_biUnion_of_mem id hk)) vF vG vM
    (disjoint_left.mp (d.unmarked h cap rF) vF)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K L M F G H : Finset Point} {x y z s v w : Point}
abbrev rest4 (X : Finset Point) (D : Finset (Finset Point)) : Finset Point := X \ D.biUnion id
structure Four (X : Finset Point) (D : Finset (Finset Point)) (s : Point) (E : Fin 4 → Finset Point) :
    Prop where
  line : ∀ i, IsLine X (E i)
  hit : ∀ y ∈ rest4 X D, (∃ i, y ∈ E i) ↔ y ≠ s
def Forced (X : Finset Point) (D : Finset (Finset Point)) (s w : Point) : Prop :=
  ∀ f : Curve, f.totalDegree ≤ 4 → (∀ p ∈ rest4 X D, p ≠ s → valAt p f = 0) → valAt w f = 0
theorem SevenTriple.four_cover (d : SevenTriple X D) (h : IsGC 7 X) (hs : s ∈ rest4 X D) :
    ∃ E : Fin 4 → Finset Point, Four X D s E ∧ ∀ w ∈ X, Forced X D s w → ∃ i, w ∈ E i := by
  obtain ⟨E,good,hit⟩ := (d.gc4 h).2 s hs
  have mem (i : Fin 4) {p : Point} (hp : p ∈ X) : p ∈ lineSet X (E i) ↔ through (E i) p := by
    simp [lineSet,hp]
  refine ⟨fun i => lineSet X (E i),⟨fun i => ⟨E i,good i,rfl⟩,fun y hy => ?_⟩,fun w hw fw => ?_⟩
  · rw [← hit y hy]
    exact exists_congr fun i => mem i (mem_sdiff.mp hy).1
  · have := fw (∏ i, form (E i)) ((totalDegree_finsetProd _ _).trans (by
        rw [sum_congr rfl fun i _ => form_deg (good i)]; simp)) fun p hp ps => by
      obtain ⟨i,hi⟩ := (hit p hp).mpr ps
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [map_prod,prod_eq_zero_iff] at this
    obtain ⟨i,_,hi⟩ := this
    exact ⟨i,(mem i hw).mpr ((form_through _ _).mp hi)⟩
variable {E : Fin 4 → Finset Point}
theorem Four.has (c : Four X D s E) (hL : IsLine X L) (big : 5 ≤ ((L ∩ rest4 X D).erase s).card) :
    ∃ i, E i = L := by
  have ex : ∀ p ∈ (L ∩ rest4 X D).erase s, ∃ i, p ∈ E i := fun p hp =>
    (c.hit p (mem_inter.mp (mem_of_mem_erase hp)).2).mpr (ne_of_mem_erase hp)
  choose! f hf using ex
  obtain ⟨p,hp,q,hq,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (L ∩ rest4 X D).erase s) (t := univ) (f := f)
    (by rw [card_univ,Fintype.card_fin]; omega) (fun _ _ => mem_univ _)
  refine ⟨f p,?_⟩
  by_contra n
  exact ne ((c.line _).meet_once hL n (hf p hp) (mem_inter.mp (mem_of_mem_erase hp)).1
    (e ▸ hf q hq) (mem_inter.mp (mem_of_mem_erase hq)).1)
theorem Four.avoids (c : Four X D s E) (hs : s ∈ rest4 X D) (i : Fin 4) : s ∉ E i := fun h =>
  (c.hit s hs).mp ⟨i,h⟩ rfl
theorem SevenTriple.five_max (d : SevenTriple X D) (h : IsGC 7 X) (hL : IsLine X L) :
    (L ∩ rest4 X D).card ≤ 5 := by
  by_contra! big
  obtain ⟨s,hs⟩ : (L ∩ rest4 X D).Nonempty := card_pos.mp (by omega)
  obtain ⟨E,c,_⟩ := d.four_cover h (mem_inter.mp hs).2
  obtain ⟨i,hi⟩ := c.has hL (by rw [card_erase_of_mem hs]; omega)
  exact c.avoids (mem_inter.mp hs).2 i (hi ▸ (mem_inter.mp hs).1)
theorem Rich.inter (rich : Rich X D F) : (F ∩ rest4 X D).card = 5 := by
  rw [← rich.2]; congr 1; ext p
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,rich.1.sub h.1,h.2⟩⟩
theorem Four.rich (c : Four X D s E) (rich : Rich X D F) (hs : s ∉ F) : ∃ i, E i = F :=
  c.has rich.1 (by rw [erase_eq_of_notMem fun h => hs (mem_inter.mp h).1,rich.inter])
theorem Four.reps (c : Four X D s E) (rich : Rich X D F) (sF : s ∈ F) (hs : s ∈ rest4 X D) :
    ∃ g : Fin 4 → Point, Function.Injective g ∧ ∀ i, g i ∈ F ∧ g i ∈ E i ∧ g i ∈ rest4 X D ∧ g i ≠ s := by
  let T := (F ∩ rest4 X D).erase s
  have cT : T.card = 4 := by rw [card_erase_of_mem (mem_inter.mpr ⟨sF,hs⟩),rich.inter]
  have ex : ∀ p ∈ T, ∃ i, p ∈ E i := fun p hp =>
    (c.hit p (mem_inter.mp (mem_of_mem_erase hp)).2).mpr (ne_of_mem_erase hp)
  choose! f hf using ex
  have inj : Set.InjOn f T := fun p hp q hq e =>
    (c.line (f p)).meet_once rich.1 (fun n => c.avoids hs (f p) (n ▸ sF)) (hf p hp)
      (mem_inter.mp (mem_of_mem_erase hp)).1 (e ▸ hf q hq) (mem_inter.mp (mem_of_mem_erase hq)).1
  have im : T.image f = univ := eq_univ_of_card _ (by rw [card_image_of_injOn inj,cT,Fintype.card_fin])
  have sur (i : Fin 4) : ∃ p ∈ T, f p = i := mem_image.mp (im ▸ mem_univ i)
  choose g hg e using sur
  refine ⟨g,fun i j h => by rw [← e i,← e j,h],fun i => ?_⟩
  have a := mem_erase.mp (hg i)
  have b := hf _ (hg i)
  rw [e i] at b
  exact ⟨(mem_inter.mp a.2).1,b,(mem_inter.mp a.2).2,a.1⟩
theorem SevenTriple.rich_mem (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) (hx : x ∈ F) : x ∈ rest4 X D :=
  mem_sdiff.mpr ⟨rich.1.sub hx,disjoint_left.mp (d.unmarked h cap rich) hx⟩
theorem SevenTriple.rich_meet (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rF : Rich X D F) (rG : Rich X D G) (_ : F ≠ G) : ∃ p ∈ F, p ∈ G := by
  by_contra! no
  obtain ⟨s,hs⟩ : F.Nonempty := card_pos.mp (by rw [d.rich_five h cap rF]; decide)
  have sT := d.rich_mem h cap rF hs
  obtain ⟨E,c,_⟩ := d.four_cover h sT
  obtain ⟨i,hi⟩ := c.rich rG (no s hs)
  obtain ⟨g,_,hg⟩ := c.reps rF hs sT
  exact no _ (hg i).1 (hi ▸ (hg i).2.1)
theorem SevenTriple.rich_conc (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rF : Rich X D F) (rG : Rich X D G) (rH : Rich X D H) (FG : F ≠ G) (FH : F ≠ H) (GH : G ≠ H)
    (vF : v ∈ F) (vG : v ∈ G) (vH : v ∈ H) : False := by
  obtain ⟨s,hs,sv⟩ := exists_mem_ne (by rw [d.rich_five h cap rF]; decide) v
  have sT := d.rich_mem h cap rF hs
  obtain ⟨E,c,_⟩ := d.four_cover h sT
  obtain ⟨i,hi⟩ := c.rich rG fun q => sv (rF.1.meet_once rG.1 FG hs q vF vG)
  obtain ⟨j,hj⟩ := c.rich rH fun q => sv (rF.1.meet_once rH.1 FH hs q vF vH)
  obtain ⟨g,inj,hg⟩ := c.reps rF hs sT
  have a := rF.1.meet_once rG.1 FG (hg i).1 (hi ▸ (hg i).2.1) vF vG
  have b := rF.1.meet_once rH.1 FH (hg j).1 (hj ▸ (hg j).2.1) vF vH
  exact GH (by rw [← hi,← hj,inj (a.trans b.symm)])
theorem SevenTriple.extra (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rF : Rich X D F) (rG : Rich X D G) (rH : Rich X D H) (FG : F ≠ G) (FH : F ≠ H) (GH : G ≠ H) :
    3 ≤ (rest4 X D \ (F ∪ G ∪ H)).card := by
  obtain ⟨p,pF,pG⟩ := d.rich_meet h cap rF rG FG
  obtain ⟨q,qF,qH⟩ := d.rich_meet h cap rF rH FH
  obtain ⟨r,rG',rH'⟩ := d.rich_meet h cap rG rH GH
  have qr : q ≠ r := fun e => d.rich_conc h cap rF rG rH FG FH GH qF (e ▸ rG') qH
  have a : (F ∪ G).card ≤ 9 := by
    have := card_union_add_card_inter F G
    have : 0 < (F ∩ G).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨pF,pG⟩⟩
    have := d.rich_five h cap rF
    have := d.rich_five h cap rG
    omega
  have b : (F ∪ G ∪ H).card ≤ 12 := by
    have sub : F ∪ G ∪ H ⊆ (F ∪ G) ∪ (H.erase q).erase r := fun y hy => by
      simp only [mem_union,mem_erase] at hy ⊢
      by_cases e : y = r
      · exact .inl (.inr (e ▸ rG'))
      by_cases e' : y = q
      · exact .inl (.inl (e' ▸ qF))
      tauto
    have := card_le_card sub
    have := card_union_le (F ∪ G) ((H.erase q).erase r)
    rw [card_erase_of_mem (mem_erase.mpr ⟨qr.symm,rH'⟩),card_erase_of_mem qH,d.rich_five h cap rH] at this
    omega
  have t : (rest4 X D).card = 15 := (d.gc4 h).1
  have := le_card_sdiff (F ∪ G ∪ H) (rest4 X D)
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X K M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
theorem diagonals {a : Equation} {b : Fin 3 → Equation} {v : Point} (av : ¬ through a v)
    (bv : ∀ i, ¬ through (b i) v) (join : ∀ i, ∃ (w : Equation) (p q : Point), proper w ∧ p ≠ q ∧
      through w p ∧ through w q ∧ through w v ∧ through a p ∧ through (b i) p ∧
      ∀ j, j ≠ i → through (b j) q) : False := by
  have dep : ¬ LinearIndependent ℝ (Fin.cons a b : Fin 4 → Equation) := fun li => by
    have := li.fintype_card_le_finrank
    simp [Module.finrank_prod] at this
  obtain ⟨g,sum,k,hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_zero,add_zero] at sum
  have s1 := congrArg Prod.fst sum
  have s2 := congrArg (·.2.1) sum
  have s3 := congrArg (·.2.2) sum
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,
    Prod.snd_zero] at s1 s2 s3
  let c (i : Fin 3) := g i.succ
  let f (u : Equation) (p : Point) := u.1*p.1+u.2.1*p.2+u.2.2
  have tot (p : Point) : g 0*f a p+(c 0*f (b 0) p+(c 1*f (b 1) p+c 2*f (b 2) p)) = 0 := by
    change _*f a p+(g (Fin.succ 0)*f (b 0) p+(g (Fin.succ 0).succ*f (b (Fin.succ 0)) p+
      g (Fin.succ 0).succ.succ*f (b (Fin.succ 0).succ) p)) = 0
    linear_combination p.1*s1+p.2*s2+s3
  have key (i : Fin 3) : g 0*f a v+c i*f (b i) v = 0 := by
    obtain ⟨w,p,q,hw,pq,wp,wq,wv,ap,bp,bq⟩ := join i
    let e : Equation := (g 0*a.1+c i*(b i).1,g 0*a.2.1+c i*(b i).2.1,g 0*a.2.2+c i*(b i).2.2)
    have ev (z : Point) : f e z = g 0*f a z+c i*f (b i) z := by simp only [f,e]; ring
    refine (ev v).symm.trans (through_of_shared (v := e) hw pq wp wq ?_ ?_ wv)
    · exact (ev p).trans (by rw [show f a p = 0 from ap,show f (b i) p = 0 from bp]; ring)
    · refine (ev q).trans ?_
      have z (j) (h : j ≠ i) : f (b j) q = 0 := bq j h
      have t := tot q
      fin_cases i <;> simp_all
  have t := tot v
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have g0 : g 0 = 0 := (mul_eq_zero.mp (show g 0*f a v = 0 by linarith)).resolve_right av
  have ci (i : Fin 3) : c i = 0 :=
    (mul_eq_zero.mp (by simpa [g0] using key i)).resolve_right (bv i)
  exact hk (Fin.cases g0 ci k)
structure SixRich (X O : Finset Point) (T : Finset (Finset Point)) : Prop where
  sub : O ⊆ X
  card : O.card = 15
  six : T.card = 6
  line : ∀ F ∈ T, IsLine X F
  five : ∀ F ∈ T, (F ∩ O).card = 5
  two : ∀ p ∈ O, (T.filter (p ∈ ·)).card = 2
namespace SixRich
variable {O : Finset Point} {T : Finset (Finset Point)} {v : Point}
theorem count (r : SixRich X O T) (lM : IsLine X M) (no : M ∉ T) :
    2*(M ∩ O).card = (T.filter fun F => ∃ p ∈ M ∩ O, p ∈ F).card := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M ∩ O) (t := T) (· ∈ ·)
  rw [sum_const_nat fun p hp => show (bipartiteAbove (· ∈ ·) T p).card = 2 from
    r.two p (mem_inter.mp hp).2,mul_comm] at e
  rw [e,card_filter]
  refine sum_congr rfl fun F hF => ?_
  have le : (bipartiteBelow (· ∈ ·) (M ∩ O) F).card ≤ 1 := card_le_one.mpr fun p hp q hq => by
    simp only [bipartiteBelow,mem_filter,mem_inter] at hp hq
    exact lM.meet_once (r.line F hF) (fun e => no (e ▸ hF)) hp.1.1 hp.2 hq.1.1 hq.2
  split_ifs with h
  · obtain ⟨p,hp,pF⟩ := h
    exact le_antisymm le (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,pF⟩⟩)
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp pF => h ⟨p,hp,pF⟩)
theorem le_three (r : SixRich X O T) (lM : IsLine X M) (no : M ∉ T) : (M ∩ O).card ≤ 3 := by
  have := (r.count lM no).trans_le (card_filter_le _ _)
  rw [r.six] at this
  omega
theorem full (r : SixRich X O T) (lM : IsLine X M) (no : M ∉ T) (m : (M ∩ O).card = 3)
    {F : Finset Point} (hF : F ∈ T) : ∃ p ∈ M ∩ O, p ∈ F := by
  have e := r.count lM no
  rw [m] at e
  exact filter_eq_self.mp (eq_of_subset_of_card_le (filter_subset _ T) (by rw [r.six,← e])) F hF
theorem triples (r : SixRich X O T) (hv : v ∈ O) {W : Finset (Finset Point)}
    (hW : ∀ M ∈ W, IsLine X M ∧ M ∉ T ∧ v ∈ M ∧ (M ∩ O).card = 3) : W.card ≤ 2 := by
  by_contra! big
  obtain ⟨U,hU,cU⟩ := exists_subset_card_eq (show 3 ≤ W.card from big)
  let M (i : Fin 3) : Finset Point := ((equivFinOfCardEq cU).symm i).1
  have inj {i j} (e : M i = M j) : i = j := (equivFinOfCardEq cU).symm.injective (Subtype.ext e)
  have hM (i) := hW (M i) (hU ((equivFinOfCardEq cU).symm i).2)
  obtain ⟨A,hA,vA⟩ : ∃ A ∈ T, v ∉ A := by
    by_contra! all
    have := r.two v hv
    rw [filter_true_of_mem all,r.six] at this
    omega
  choose p hp pA using fun i => r.full (hM i).1 (hM i).2.1 (hM i).2.2.2 hA
  have pv (i) : p i ≠ v := fun e => vA (e ▸ pA i)
  have other (i) : ∃ B ∈ T, B ≠ A ∧ p i ∈ B := by
    obtain ⟨B,hB,ne⟩ := exists_mem_ne (by rw [r.two _ (mem_inter.mp (hp i)).2]; decide) A
    exact ⟨B,(mem_filter.mp hB).1,ne,(mem_filter.mp hB).2⟩
  choose B hB BA pB using other
  have vB (i) : v ∉ B i := fun e => (hM i).2.1 ((by_contra fun ne => pv i
    ((hM i).1.meet_once (r.line _ (hB i)) ne (mem_inter.mp (hp i)).1 (pB i) (hM i).2.2.1 e)) ▸ hB i)
  have Binj {i j} (ne : i ≠ j) : B i ≠ B j := fun e => ne <| inj <| by
    have pp : p i = p j := (r.line _ hA).meet_once (r.line _ (hB i)) (BA i).symm (pA i) (pB i) (pA j)
      (e ▸ pB j)
    by_contra ne'
    exact pv i ((hM i).1.meet_once (hM j).1 ne' (mem_inter.mp (hp i)).1
      (pp ▸ (mem_inter.mp (hp j)).1) (hM i).2.2.1 (hM j).2.2.1)
  have third (i) : ∃ q, ((M i ∩ O).erase v).erase (p i) = {q} := card_eq_one.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨pv i,hp i⟩),
      card_erase_of_mem (mem_inter.mpr ⟨(hM i).2.2.1,hv⟩),(hM i).2.2.2])
  choose q hq using third
  have qm (i) : q i ≠ p i ∧ q i ≠ v ∧ q i ∈ M i ∩ O := by
    have := hq i ▸ mem_singleton_self (q i)
    simpa only [mem_erase] using this
  have qB (i j) (ne : j ≠ i) : q i ∈ B j := by
    obtain ⟨z,hz,zB⟩ := r.full (hM i).1 (hM i).2.1 (hM i).2.2.2 (hB j)
    have zp : z ≠ p i := fun e => by
      have : 2 < (T.filter (p i ∈ ·)).card := two_lt_card.mpr
        ⟨A,mem_filter.mpr ⟨hA,pA i⟩,B i,mem_filter.mpr ⟨hB i,pB i⟩,B j,
        mem_filter.mpr ⟨hB j,e ▸ zB⟩,(BA i).symm,(BA j).symm,Binj ne.symm⟩
      rw [r.two _ (mem_inter.mp (hp i)).2] at this
      omega
    have : z ∈ ((M i ∩ O).erase v).erase (p i) :=
      mem_erase.mpr ⟨zp,mem_erase.mpr ⟨fun e => vB j (e ▸ zB),hz⟩⟩
    rw [hq i,mem_singleton] at this
    exact this ▸ zB
  have on {F : Finset Point} {u : Equation} (e : F = lineSet X u) {z : Point} (hz : z ∈ O) :
      z ∈ F ↔ through u z := by rw [e]; exact mem_filter.trans (and_iff_right (r.sub hz))
  obtain ⟨a,_,ea⟩ := r.line A hA
  choose b _ eb using fun i => r.line (B i) (hB i)
  choose w gw ew using fun i => (hM i).1
  have pO (i) := (mem_inter.mp (hp i)).2
  have qO (i) := (mem_inter.mp (qm i).2.2).2
  exact diagonals (fun e => vA ((on ea hv).mpr e)) (fun i e => vB i ((on (eb i) hv).mpr e))
    fun i => ⟨w i,p i,q i,gw i,(qm i).1.symm,(on (ew i) (pO i)).mp (mem_inter.mp (hp i)).1,
      (on (ew i) (qO i)).mp (mem_inter.mp (qm i).2.2).1,(on (ew i) hv).mp (hM i).2.2.1,
      (on ea (pO i)).mp (pA i),(on (eb i) (pO i)).mp (pB i),
      fun j ne => (on (eb j) (qO i)).mp (qB i j ne)⟩
theorem star (r : SixRich X O T) (hv : v ∈ O) {W : Finset (Finset Point)}
    (hW : ∀ M ∈ W, IsLine X M ∧ M ∉ T ∧ v ∈ M) : ∑ M ∈ W, ((M ∩ O).card-1) ≤ 6 := by
  obtain ⟨F,G,ne,eq⟩ := card_eq_two.mp (r.two v hv)
  obtain ⟨hF,vF⟩ := mem_filter.mp (show F ∈ T.filter (v ∈ ·) by rw [eq]; simp)
  obtain ⟨hG,vG⟩ := mem_filter.mp (show G ∈ T.filter (v ∈ ·) by rw [eq]; simp)
  have off {M N : Finset Point} (lM : IsLine X M) (lN : IsLine X N) (vM : v ∈ M) (vN : v ∈ N)
      (ne : M ≠ N) {z : Point} (zM : z ∈ (M ∩ O).erase v) : z ∉ N := fun zN =>
    (mem_erase.mp zM).1 (lM.meet_once lN ne (mem_inter.mp (mem_erase.mp zM).2).1 zN vM vN)
  rw [← sum_congr rfl fun M hM => card_erase_of_mem (mem_inter.mpr ⟨(hW M hM).2.2,hv⟩),← card_biUnion
    fun M hM N hN mn => disjoint_left.mpr fun z a b => off (hW M hM).1 (hW N hN).1 (hW M hM).2.2
      (hW N hN).2.2 mn a (mem_inter.mp (mem_erase.mp b).2).1]
  have u := card_union_add_card_inter (F ∩ O) (G ∩ O)
  have i : (F ∩ O ∩ (G ∩ O)).card ≤ 1 := (card_le_card (inter_subset_inter inter_subset_left
    inter_subset_left)).trans ((r.line F hF).overlap (r.line G hG) ne)
  rw [r.five F hF,r.five G hG] at u
  have s := card_sdiff_of_subset
    (union_subset inter_subset_right inter_subset_right : F ∩ O ∪ G ∩ O ⊆ O)
  rw [r.card] at s
  refine (card_le_card fun z hz => ?_).trans (show (O \ (F ∩ O ∪ G ∩ O)).card ≤ 6 by omega)
  obtain ⟨M,hM,zM⟩ := mem_biUnion.mp hz
  obtain ⟨lM,no,vM⟩ := hW M hM
  refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_erase.mp zM).2).2,fun e => ?_⟩
  rcases mem_union.mp e with e | e
  · exact off lM (r.line F hF) vM vF (fun e => no (e ▸ hF)) zM (mem_inter.mp e).1
  · exact off lM (r.line G hG) vM vG (fun e => no (e ▸ hG)) zM (mem_inter.mp e).1
end SixRich
theorem SevenTriple.six_rich (d : SevenTriple X D) (h : IsGC 7 X) {T : Finset (Finset Point)}
    (six : T.card = 6) (rich : ∀ F ∈ T, Rich X D F) : SixRich X (X \ D.biUnion id) T := by
  have g := Small.of_gc (d.gc4 h)
  have cut {F : Finset Point} (hF : IsLine X F) : F ∩ (X \ D.biUnion id) = F \ D.biUnion id := by
    rw [← inter_sdiff_assoc,inter_eq_left.mpr hF.sub]
  have pick : ∀ F ∈ T, ∃ l : Small.RLine, F = Small.tr X l := fun F hF =>
    Small.line_tr.mp (rich F hF).1
  have : Nonempty Small.RLine := ⟨Small.RLine.mk' (1,0,0) (Or.inl one_ne_zero)⟩
  choose! f hf using pick
  have inj : Set.InjOn f T := fun F hF G hG e => by rw [hf F hF,hf G hG,e]
  have mem {F : Finset Point} (hF : F ∈ T) {p : Point} (hp : p ∈ X) : p ∈ F ↔ p ∈ f F := by
    conv_lhs => rw [hf F hF]
    exact Small.mem_tr.trans (and_iff_right hp)
  obtain ⟨c,-,a1,a2,a3⟩ := Small.GL_counts g (T := T.image f) fun l hl => by
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hl
    refine (congrArg card (ext fun p => ?_)).trans (rich F hF).2
    rw [Small.mem_tr,mem_sdiff,mem_sdiff]
    exact ⟨fun e => ⟨(mem hF e.1.1).mpr e.2,e.1.2⟩,fun e =>
      have pX := (rich F hF).1.sub e.1
      ⟨⟨pX,e.2⟩,(mem hF pX).mp e.1⟩⟩
  rw [card_image_of_injOn inj,six] at a1 a2
  refine ⟨sdiff_subset,g.1,six,fun F hF => (rich F hF).1,fun F hF => by
    rw [cut (rich F hF).1]; exact (rich F hF).2,fun p hp => ?_⟩
  have l2 : Small.lev (T.image f) (X \ D.biUnion id) 2 = X \ D.biUnion id :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [g.1]; omega)
  have e : Small.cn (T.image f) p = 2 := (Small.mem_lev.mp (l2.symm ▸ hp)).2
  rw [Small.cn,filter_image,card_image_of_injOn (inj.mono fun F hF => (mem_filter.mp hF).1)] at e
  exact (congrArg card (filter_congr fun F hF => mem hF (mem_sdiff.mp hp).1)).trans e
theorem SevenTriple.rich_le_five (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    {T : Finset (Finset Point)} (rich : ∀ F ∈ T, Rich X D F) : T.card ≤ 5 := by
  by_contra! big
  obtain ⟨T',sub,six⟩ := exists_subset_card_eq (show 6 ≤ T.card from big)
  replace rich : ∀ F ∈ T', Rich X D F := fun F hF => rich F (sub hF)
  have r := d.six_rich h six rich
  set O := X \ D.biUnion id with hO
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover h hx
  obtain ⟨K,hK⟩ : D.Nonempty := card_pos.mp (by rw [d.size]; decide)
  have KX := (d.seven K hK).1.sub
  let W := K.biUnion S
  let c (M : Finset Point) := 3*((M ∩ O).card-1)+if (M ∩ O).card = 3 then 2 else 0
  have hW {M} (hM : M ∈ W) : IsLine X M ∧ M ∉ T' := by
    obtain ⟨x,hx,mx⟩ := mem_biUnion.mp hM
    exact ⟨(cov x (KX hx)).2.1 M mx,fun e => d.rich_unused h cap cov hK hx (rich M e) mx⟩
  have swap (f : Finset Point → ℕ) :
      ∑ x ∈ K, ∑ M ∈ S x, f M = ∑ M ∈ W, (K.filter (M ∈ S ·)).card*f M := by
    rw [sum_comm' (t' := W) (s' := fun M => K.filter (M ∈ S ·)) fun x M => by
      simp only [W,mem_biUnion,mem_filter]; exact ⟨fun e => ⟨e,x,e⟩,fun e => e.1⟩]
    simp only [sum_const,smul_eq_mul]
  have uses : ∑ M ∈ W, (K.filter (M ∈ S ·)).card = 49 := by
    have := swap fun _ => 1
    simp only [mul_one,← card_eq_sum_ones] at this
    rw [← this,sum_congr rfl fun x hx => (cov x (KX hx)).1,sum_const,(d.seven K hK).2]
    rfl
  have hits : 105 ≤ ∑ M ∈ W, (K.filter (M ∈ S ·)).card*(M ∩ O).card := by
    rw [← swap,show 105 = ∑ x ∈ K, 15 by rw [sum_const,(d.seven K hK).2]; rfl]
    refine sum_le_sum fun x hx => r.card.symm.le.trans ((card_le_card fun p hp => ?_).trans card_biUnion_le)
    obtain ⟨pX,off⟩ := mem_sdiff.mp hp
    have : p ∈ (S x).biUnion id := by
      rw [(cov x (KX hx)).2.2]
      exact mem_erase.mpr ⟨fun e => off (e ▸ mem_biUnion.mpr ⟨K,hK,hx⟩),pX⟩
    obtain ⟨M,hM,pM⟩ := mem_biUnion.mp this
    exact mem_biUnion.mpr ⟨M,hM,mem_inter.mpr ⟨pM,hp⟩⟩
  have line : ∀ M ∈ W, 6*((K.filter (M ∈ S ·)).card*(M ∩ O).card) ≤
      6*(K.filter (M ∈ S ·)).card+(M ∩ O).card*c M := by
    intro M hM
    obtain ⟨lM,no⟩ := hW hM
    have m3 := r.le_three lM no
    have u2 : 0 < (M ∩ O).card → (K.filter (M ∈ S ·)).card ≤ 2 := fun pos => by
      obtain ⟨v,hv⟩ := card_pos.mp pos
      obtain ⟨vM,vO⟩ := mem_inter.mp hv
      obtain ⟨F,hF,G,hG,ne⟩ := one_lt_card.mp (show 1 < (T'.filter (v ∈ ·)).card by rw [r.two v vO]; decide)
      obtain ⟨hF,vF⟩ := mem_filter.mp hF
      obtain ⟨hG,vG⟩ := mem_filter.mp hG
      exact d.vertex_most_two h cap cov hK (rich F hF) (rich G hG) ne vF vG vM
    have u1 : (M ∩ O).card < 3 → (K.filter (M ∈ S ·)).card ≤ 1 := fun lt => by
      obtain ⟨F,hF,miss⟩ : ∃ F ∈ T', ∀ p ∈ M ∩ O, p ∉ F := by
        by_contra! all
        have := r.count lM no
        rw [filter_true_of_mem all,six] at this
        omega
      exact d.unfull_once h cap cov hK (rich F hF) (disjoint_left.mpr fun p pM pF =>
        miss p (mem_inter.mpr ⟨pM,mem_sdiff.mpr ⟨lM.sub pM,(mem_sdiff.mp pF).2⟩⟩) (mem_sdiff.mp pF).1)
    simp only [c]
    generalize (M ∩ O).card = m at *
    generalize (K.filter (M ∈ S ·)).card = u at *
    interval_cases m <;> simp at * <;> omega
  have nodes : ∑ M ∈ W, (M ∩ O).card*c M ≤ 15*22 := by
    rw [show 15*22 = ∑ v ∈ O, 22 by rw [sum_const,r.card]; rfl,sum_congr rfl fun M _ =>
      (show (M ∩ O).card*c M = ∑ v ∈ M ∩ O, c M by rw [sum_const,smul_eq_mul]),
      sum_comm' (t' := O) (s' := fun v => W.filter (v ∈ ·)) fun M v => by
        simp only [mem_inter,mem_filter]; tauto]
    refine sum_le_sum fun v hv => ?_
    have a := r.star hv (W := W.filter (v ∈ ·)) fun M hM =>
      ⟨(hW (mem_filter.mp hM).1).1,(hW (mem_filter.mp hM).1).2,(mem_filter.mp hM).2⟩
    have b := r.triples hv (W := (W.filter (v ∈ ·)).filter fun M => (M ∩ O).card = 3) fun M hM => by
      obtain ⟨hM,m⟩ := mem_filter.mp hM
      exact ⟨(hW (mem_filter.mp hM).1).1,(hW (mem_filter.mp hM).1).2,(mem_filter.mp hM).2,m⟩
    simp only [c]
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul]
    omega
  have := sum_le_sum line
  rw [← mul_sum,sum_add_distrib,← mul_sum,uses] at this
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X : Finset Point} {D T : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {u : Finset Point → Equation} {K L M N N' A B P Q R : Finset Point} {x y p q : Point}
  {w v α β γ δ κ : Equation}
def tip (w α : Equation) : ℝ := w.1*α.2.1 - w.2.1*α.1
theorem det3_point (hw : ev w p = 0) (ha : ev α p = 0) (β : Equation) :
    det3 w α β = tip w α * ev β p := by
  unfold det3 tip ev at *
  linear_combination (α.1*β.2.1-α.2.1*β.1)*hw - (w.1*β.2.1-w.2.1*β.1)*ha
theorem det3_flip (w α β : Equation) : det3 w α β = -det3 w β α := by unfold det3; ring
theorem tip_ne (ha : proper α) (hw : ev w p = 0) (ap : ev α p = 0) (aq : ev α q = 0)
    (wq : ev w q ≠ 0) : tip w α ≠ 0 := by
  intro z
  obtain ⟨s,hs⟩ := slide ha ap aq
  refine wq ?_
  rw [hs w,hw,show w.1*α.2.1-w.2.1*α.1 = 0 from z]
  ring
theorem exists_third (kp : ev κ p = 0) (ap : ev α p ≠ 0) (kq : ev κ q ≠ 0) :
    ∃ δ, det3 κ α δ ≠ 0 := by
  by_contra! z
  have a := z (0,0,1)
  have b := z (0,1,0)
  have c := z (1,0,0)
  apply mul_ne_zero kq ap
  unfold det3 at a b c
  unfold ev at *
  simp only [mul_zero,mul_one,zero_sub,sub_zero,add_zero] at a b c
  linear_combination (α.1*q.1+α.2.1*q.2+α.2.2)*kp + (q.1*p.2-q.2*p.1)*a - (q.1-p.1)*b + (q.2-p.2)*c
def Sweep (u : Finset Point → Equation) (T : Finset (Finset Point)) (α : Equation)
    (P : Finset Point) : Prop :=
  ∃ f : Point → Finset Point, Set.InjOn f P ∧ P.image f = T ∧
    ∀ p ∈ P, ev (u (f p)) p = 0 ∧ ev α p = 0 ∧ tip (u (f p)) α ≠ 0
theorem Sweep.prod (s : Sweep u T α P) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ β, ∏ M ∈ T, det3 (u M) α β = t * ∏ p ∈ P, ev β p := by
  obtain ⟨f,inj,rfl,on⟩ := s
  refine ⟨∏ p ∈ P, tip (u (f p)) α,prod_ne_zero_iff.mpr fun p hp => (on p hp).2.2,fun β => ?_⟩
  rw [prod_image inj,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => det3_point (on p hp).1 (on p hp).2.1 β
theorem Sweep.sum (s : Sweep u T α P) (δ β : Equation) :
    ∑ M ∈ T, det3 (u M) α δ / det3 (u M) α β = ∑ p ∈ P, ev δ p / ev β p := by
  obtain ⟨f,inj,rfl,on⟩ := s
  rw [sum_image inj]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨a,b,c⟩ := on p hp
  rw [det3_point a b,det3_point a b,mul_div_mul_left _ _ c]
theorem lines_law (a : Sweep u T α P) (b : Sweep u T β Q) (hN : N ∈ T) (c : Sweep u (T.erase N) γ R) :
    (∏ p ∈ P, ev β p) * (∏ p ∈ Q, ev γ p) * (∏ p ∈ R, ev α p) * det3 (u N) γ α =
      (-1)^T.card * ((∏ p ∈ P, ev γ p) * (∏ p ∈ Q, ev α p) * (∏ p ∈ R, ev β p) *
        det3 (u N) γ β) := by
  obtain ⟨r,r0,hr⟩ := a.prod
  obtain ⟨s,s0,hs⟩ := b.prod
  obtain ⟨t,t0,ht⟩ := c.prod
  have flip (v w : Equation) : ∏ M ∈ T, det3 (u M) v w = (-1)^T.card * ∏ M ∈ T, det3 (u M) w v := by
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun M _ => by rw [det3_flip]; ring
  have split (v : Equation) : ∏ M ∈ T, det3 (u M) γ v = det3 (u N) γ v * (t * ∏ p ∈ R, ev v p) := by
    rw [← ht,mul_prod_erase T (fun M => det3 (u M) γ v) hN]
  have e1 := flip α β
  have e2 := flip β γ
  have e3 := flip γ α
  rw [hr,hs] at e1
  rw [hs,split] at e2
  rw [split,hr] at e3
  have sq : ((-1 : ℝ)^T.card)*(-1)^T.card = 1 := by rw [← mul_pow]; norm_num
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero r0 s0) t0)
  linear_combination (s*(∏ p ∈ Q, ev γ p))*(det3 (u N) γ α*(t*∏ p ∈ R, ev α p))*e1 +
    ((-1)^T.card*(s*∏ p ∈ Q, ev α p))*(det3 (u N) γ α*(t*∏ p ∈ R, ev α p))*e2 +
    ((-1)^T.card*(s*∏ p ∈ Q, ev α p))*((-1)^T.card*(det3 (u N) γ β*(t*∏ p ∈ R, ev β p)))*e3 +
    ((-1)^T.card*(s*∏ p ∈ Q, ev α p)*(det3 (u N) γ β*(t*∏ p ∈ R, ev β p))*(r*∏ p ∈ P, ev γ p))*sq
theorem lines_law_add (a : Sweep u T α P) (b : Sweep u T β Q) (hN : N ∈ T)
    (c : Sweep u (T.erase N) γ R) (sum : ∀ p, ev α p + ev β p + ev γ p = 0) (δ : Equation) :
    ∑ p ∈ P, ev δ p / ev β p + ∑ p ∈ Q, ev δ p / ev γ p + ∑ p ∈ R, ev δ p / ev α p +
      det3 (u N) γ δ / det3 (u N) γ α = 0 := by
  have h3 := sum (0,0)
  have h1 := sum (1,0)
  have h2 := sum (0,1)
  simp only [ev,mul_zero,mul_one,zero_add,add_zero] at h1 h2 h3
  have g1 : γ.1 = -α.1-β.1 := by linarith
  have g2 : γ.2.1 = -α.2.1-β.2.1 := by linarith
  have g3 : γ.2.2 = -α.2.2-β.2.2 := by linarith
  have z (M : Finset Point) : det3 (u M) α δ / det3 (u M) α β + det3 (u M) β δ / det3 (u M) β γ +
      det3 (u M) γ δ / det3 (u M) γ α = 0 := by
    rw [show det3 (u M) β γ = det3 (u M) α β by unfold det3; rw [g1,g2,g3]; ring,
      show det3 (u M) γ α = det3 (u M) α β by unfold det3; rw [g1,g2,g3]; ring,← add_div,← add_div]
    rw [show det3 (u M) α δ + det3 (u M) β δ + det3 (u M) γ δ = 0 by
      unfold det3; rw [g1,g2,g3]; ring,zero_div]
  have all := sum_congr (rfl : T = T) fun M _ => z M
  rw [sum_const_zero,sum_add_distrib,sum_add_distrib,a.sum,b.sum,
    ← add_sum_erase T (fun M => det3 (u M) γ δ / det3 (u M) γ α) hN,c.sum] at all
  linarith
def Carries (κ : Equation) (K : Finset Point) : Prop := proper κ ∧ ∀ p ∈ K, ev κ p = 0
theorem Eqs.ev_zero (hu : Eqs X u) (hl : IsLine X L) (hp : p ∈ X) : ev (u L) p = 0 ↔ p ∈ L := by
  rw [← hu.mem hl hp,form_through]; rfl
theorem Eqs.carries (hu : Eqs X u) (hl : IsLine X L) : Carries (u L) L :=
  ⟨(hu L hl).1,fun _ hp => (hu.ev_zero hl (hl.sub hp)).mpr hp⟩
theorem Carries.ne (c : Carries κ K) (hk : IsLine X K) (two : 2 ≤ K.card) (hp : p ∈ X)
    (pK : p ∉ K) : ev κ p ≠ 0 := by
  intro z
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  obtain ⟨v,pv,e⟩ := hk
  have on {q} (hq : q ∈ K) : ev v q = 0 := by
    rw [e] at hq; exact (mem_filter.mp hq).2
  refine pK ?_
  rw [e]
  exact mem_filter.mpr ⟨hp,through_of_shared c.1 ab (c.2 a ha) (c.2 b hb) (on ha) (on hb) z⟩
theorem sweep (hu : Eqs X u) (lines : ∀ M ∈ T, IsLine X M) (hl : IsLine X L) (two : 2 ≤ L.card)
    (out : L ∉ T) (PL : P ⊆ L) (c : Carries α L) (size : T.card = P.card)
    (hit : ∀ p ∈ P, ∃ M ∈ T, p ∈ M) : Sweep u T α P := by
  choose! f hf pf using hit
  have ne {p} (hp : p ∈ P) : L ≠ f p := fun e => out (e ▸ hf p hp)
  have inj : Set.InjOn f P := fun p hp q hq e =>
    hl.meet_once (lines _ (hf p hp)) (ne hp) (PL hp) (pf p hp) (PL hq) (e ▸ pf q hq)
  refine ⟨f,inj,eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    (by rw [card_image_of_injOn inj,size]),fun p hp => ?_⟩
  have lm := lines _ (hf p hp)
  have z := (hu.ev_zero lm (lm.sub (pf p hp))).mpr (pf p hp)
  obtain ⟨q,hq,qp⟩ := exists_mem_ne (show 1 < L.card from two) p
  exact ⟨z,c.2 p (PL hp),tip_ne c.1 z (c.2 p (PL hp)) (c.2 q hq) fun e => qp
    (hl.meet_once lm (ne hp) hq ((hu.ev_zero lm (hl.sub hq)).mp e) (PL hp) (pf p hp))⟩
def Extra (T : Finset (Finset Point)) (P N : Finset Point) : Prop :=
  N ∈ T ∧ ∀ p ∈ P, ∃ M ∈ T.erase N, p ∈ M
theorem extra_of_card (size : P.card < T.card) (hit : ∀ p ∈ P, ∃ M ∈ T, p ∈ M) :
    ∃ N, Extra T P N := by
  choose! f hf pf using hit
  obtain ⟨N,hN,out⟩ := exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt size : (P.image f).card < _)
  exact ⟨N,hN,fun p hp => ⟨f p,mem_erase.mpr ⟨fun e => out (e ▸ mem_image_of_mem f hp),hf p hp⟩,pf p hp⟩⟩
def cyc (K A B : Finset Point) (κ α β : Equation) : ℝ :=
  (∏ p ∈ K, ev α p) * (∏ p ∈ A, ev β p) * ∏ p ∈ B, ev κ p
def cyc_add (K A B : Finset Point) (κ α β δ : Equation) : ℝ :=
  ∑ p ∈ K, ev δ p / ev α p + ∑ p ∈ A, ev δ p / ev β p + ∑ p ∈ B, ev δ p / ev κ p
theorem det3_at (kp : ev κ p = 0) (w α β : Equation) :
    det3 w κ α * ev β p - det3 w κ β * ev α p = ev w p * det3 κ α β := by
  unfold det3 ev at *
  linear_combination -(w.1*(α.2.1*β.2.2-α.2.2*β.2.1) - w.2.1*(α.1*β.2.2-α.2.2*β.1)
    + w.2.2*(α.1*β.2.1-α.2.1*β.1))*kp
structure Frame (X K A B : Finset Point) (x : Point) (T : Finset (Finset Point))
    (N : Finset Point) : Prop where
  cov : IsCover X x T
  k : IsLine X K
  a : IsLine X A
  b : IsLine X B
  k6 : (K.erase x).card = 6
  a7 : A.card = 7
  b7 : B.card = 7
  ak : Disjoint A K
  bk : Disjoint B K
  ab : Disjoint A B
  xa : x ∉ A
  xb : x ∉ B
  ok : K ∉ T
  oa : A ∉ T
  ob : B ∉ T
  ex : Extra T (K.erase x) N
theorem IsCover.hit (c : IsCover X x T) (hl : IsLine X L) : ∀ p ∈ L.erase x, ∃ M ∈ T, p ∈ M := by
  intro p hp
  have : p ∈ T.biUnion id := by
    rw [c.2.2]; exact mem_erase.mpr ⟨(mem_erase.mp hp).1,hl.sub (mem_erase.mp hp).2⟩
  exact mem_biUnion.mp this
theorem Frame.swap (f : Frame X K A B x T N) : Frame X K B A x T N :=
  ⟨f.cov,f.k,f.b,f.a,f.k6,f.b7,f.a7,f.bk,f.ak,f.ab.symm,f.xb,f.xa,f.ok,f.ob,f.oa,f.ex⟩
theorem Frame.k2 (f : Frame X K A B x T N) : 2 ≤ K.card := by
  have := card_le_card (erase_subset x K)
  have := f.k6
  omega
theorem Frame.sweep_a (f : Frame X K A B x T N) (hu : Eqs X u) (ca : Carries α A) :
    Sweep u T α A := by
  refine sweep hu f.cov.2.1 f.a (by rw [f.a7]; decide) f.oa subset_rfl ca (by rw [f.cov.1,f.a7]) ?_
  have := f.cov.hit f.a
  rwa [erase_eq_of_notMem f.xa] at this
theorem Frame.sweep_k (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K) :
    Sweep u (T.erase N) κ (K.erase x) :=
  sweep hu (fun M hM => f.cov.2.1 M (mem_of_mem_erase hM)) f.k f.k2
    (fun h => f.ok (mem_of_mem_erase h)) (erase_subset ..) ck
    (by rw [card_erase_of_mem f.ex.1,f.cov.1,f.k6]) f.ex.2
theorem Frame.nz (f : Frame X K A B x T N) (ck : Carries κ K) (ca : Carries α A) :
    (∀ p ∈ K, ev α p ≠ 0) ∧ (∀ p ∈ A, ev κ p ≠ 0) ∧ ∀ p ∈ B, ev α p ≠ 0 ∧ ev κ p ≠ 0 :=
  have a2 : 2 ≤ A.card := by rw [f.a7]; decide
  ⟨fun _ h => ca.ne f.a a2 (f.k.sub h) (disjoint_right.mp f.ak h),
    fun _ h => ck.ne f.k f.k2 (f.a.sub h) (disjoint_left.mp f.ak h),
    fun _ h => ⟨ca.ne f.a a2 (f.b.sub h) (disjoint_right.mp f.ab h),
      ck.ne f.k f.k2 (f.b.sub h) (disjoint_left.mp f.bk h)⟩⟩
theorem Frame.det_ne (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) : det3 (u N) κ α ≠ 0 := by
  obtain ⟨g,_,im,on⟩ := f.sweep_a hu ca
  obtain ⟨p,hp,e⟩ := mem_image.mp (im ▸ f.ex.1)
  obtain ⟨a,b,c⟩ := on p hp
  rw [e] at a c
  rw [det3_flip,neg_ne_zero,det3_point a b]
  exact mul_ne_zero c ((f.nz ck ca).2.1 p hp)
theorem Frame.law (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K) (ca : Carries α A)
    (cb : Carries β B) : cyc (K.erase x) A B κ α β * det3 (u N) κ α =
      -(cyc (K.erase x) B A κ β α * det3 (u N) κ β) := by
  have l := lines_law (f.sweep_a hu ca) (f.swap.sweep_a hu cb) f.ex.1
    (f.sweep_k hu ck)
  rw [f.cov.1] at l
  unfold cyc
  linear_combination l
theorem Frame.law_add (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (δ : Equation) :
    det3 (u N) κ δ / det3 (u N) κ α = -cyc_add (K.erase x) A B κ α β δ := by
  have l := lines_law_add (f.sweep_a hu ca) (f.swap.sweep_a hu cb) f.ex.1
    (f.sweep_k hu ck) (fun p => by linarith [sum p]) δ
  unfold cyc_add
  linarith
theorem Frame.normal (f : Frame X K A B x T N) (hu : Eqs X u) (ck : Carries κ K) :
    ∃ α β, Carries α A ∧ Carries β B ∧
      (det3 κ α β ≠ 0 ∨ ∀ p, ev κ p + ev α p + ev β p = 0) := by
  have ca := hu.carries f.a
  have cb := hu.carries f.b
  by_cases det : det3 κ (u A) (u B) = 0
  swap
  · exact ⟨_,_,ca,cb,Or.inl det⟩
  obtain ⟨r,s,t,nz,rel⟩ := det_dep det
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by rw [f.a7]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by rw [f.b7]; decide)
  obtain ⟨_,ka,ob⟩ := f.nz ck ca
  obtain ⟨_,_,oa⟩ := f.swap.nz ck cb
  have ea := rel a
  have eb := rel b
  rw [ca.2 a ha] at ea
  rw [cb.2 b hb] at eb
  have r0 : r ≠ 0 := by
    rintro rfl
    have t0 : t = 0 := (mul_eq_zero.mp (show t * ev (u B) a = 0 by linarith)).resolve_right (oa a ha).1
    have s0 : s = 0 := (mul_eq_zero.mp (show s * ev (u A) b = 0 by linarith)).resolve_right (ob b hb).1
    simp [s0,t0] at nz
  have s0 : s ≠ 0 := by
    rintro rfl
    exact mul_ne_zero r0 (ob b hb).2 (by linarith)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero r0 (ka a ha) (by linarith)
  have sc {c : ℝ} (c0 : c ≠ 0) {L : Finset Point} {v : Equation} (h : Carries v L) :
      Carries (c*v.1,c*v.2.1,c*v.2.2) L :=
    ⟨h.1.imp (mul_ne_zero c0) (mul_ne_zero c0),fun p hp => by
      have := h.2 p hp
      unfold ev at *
      linear_combination c*this⟩
  refine ⟨_,_,sc (div_ne_zero s0 r0) ca,sc (div_ne_zero t0 r0) cb,Or.inr fun p => ?_⟩
  have := rel p
  apply mul_left_cancel₀ r0
  unfold ev at *
  field_simp
  linarith
theorem cyc_ne (a : ∀ p ∈ K, ev α p ≠ 0) (b : ∀ p ∈ A, ev β p ≠ 0) (c : ∀ p ∈ B, ev κ p ≠ 0) :
    cyc K A B κ α β ≠ 0 :=
  mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr a) (prod_ne_zero_iff.mpr b)) (prod_ne_zero_iff.mpr c)
variable {T' : Finset (Finset Point)}
theorem Frame.law_on (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) :
    cyc K A B κ α β * (det3 (u N) κ α * ev β x) =
      -(cyc K B A κ β α * (det3 (u N) κ β * ev α x)) := by
  have l := f.law hu ck ca cb
  unfold cyc at *
  rw [← mul_prod_erase K (ev α) hx,← mul_prod_erase K (ev β) hx]
  linear_combination (ev α x * ev β x) * l
theorem Frame.law_add_on (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (δ : Equation) :
    det3 (u N) κ δ / det3 (u N) κ α = ev δ x / ev α x - cyc_add K A B κ α β δ := by
  rw [f.law_add hu ck ca cb sum]
  unfold cyc_add
  rw [← add_sum_erase K (fun p => ev δ p / ev α p) hx]
  ring
theorem Frame.const_ne (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u) (ck : Carries κ K)
    (ca : Carries α A) (cb : Carries β B) (det : det3 κ α β ≠ 0) :
    cyc K A B κ α β + cyc K B A κ β α ≠ 0 := by
  intro z
  have c0 : cyc K A B κ α β ≠ 0 := cyc_ne (f.nz ck ca).1
    (fun p hp => ((f.swap.nz ck cb).2.2 p hp).1) fun p hp => ((f.nz ck ca).2.2 p hp).2
  have out : ev (u N) x ≠ 0 := fun e => cover_avoids f.cov f.ex.1
    ((hu.ev_zero (f.cov.2.1 N f.ex.1) (f.k.sub hx)).mp e)
  apply mul_ne_zero out det
  rw [← det3_at (ck.2 x hx)]
  apply mul_left_cancel₀ c0
  linear_combination f.law_on hx hu ck ca cb - det3 (u N) κ β * ev α x * z
theorem Frame.const_add_ne (f : Frame X K A B x T N) (hx : x ∈ K) (hu : Eqs X u)
    (ck : Carries κ K) (ca : Carries α A) (cb : Carries β B)
    (sum : ∀ p, ev κ p + ev α p + ev β p = 0) {δ : Equation} (det : det3 κ α δ ≠ 0) :
    cyc_add K A B κ α β δ ≠ 0 := by
  intro z
  have l := f.law_add_on hx hu ck ca cb sum δ
  rw [z,sub_zero,div_eq_div_iff (f.det_ne hu ck ca) ((f.nz ck ca).1 x hx)] at l
  have out : ev (u N) x ≠ 0 := fun e => cover_avoids f.cov f.ex.1
    ((hu.ev_zero (f.cov.2.1 N f.ex.1) (f.k.sub hx)).mp e)
  apply mul_ne_zero out det
  rw [← det3_at (ck.2 x hx)]
  linear_combination -l
theorem Frame.hits (f : Frame X K A B x T N) (hp : p ∈ K.erase x) :
    (T.filter (p ∈ ·)).card = if p ∈ N then 2 else 1 := by
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨g,_,im,on⟩ := f.sweep_k hu (hu.carries f.k)
  have mem {q} (hq : q ∈ K.erase x) : g q ∈ T.erase N ∧ q ∈ g q := by
    have h : g q ∈ T.erase N := im ▸ mem_image_of_mem g hq
    exact ⟨h,(hu.ev_zero (f.cov.2.1 _ (mem_of_mem_erase h)) (f.k.sub (mem_of_mem_erase hq))).mp
      (on q hq).1⟩
  have one : (T.erase N).filter (p ∈ ·) = {g p} := by
    ext M
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hM,pM⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (im ▸ hM)
      have hT := mem_of_mem_erase hM
      rw [f.k.meet_once (f.cov.2.1 _ hT) (fun e => f.ok (e ▸ hT)) (mem_of_mem_erase hq) (mem hq).2
        (mem_of_mem_erase hp) pM]
    · rintro rfl
      exact mem hp
  rw [← insert_erase f.ex.1,filter_insert,one]
  split_ifs with h
  · refine card_pair fun e => ?_
    exact notMem_erase N T (e ▸ (mem hp).1)
  · exact card_singleton _
section
variable (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (hx : x ∈ K)
include d cov hk hx
theorem SevenTriple.extra_exists : ∃ N, Extra (S x) (K.erase x) N :=
  have c := cov x ((d.seven K hk).1.sub hx)
  extra_of_card (by
    rw [card_erase_of_mem hx,(d.seven K hk).2,c.1]; decide) (c.hit (d.seven K hk).1)
theorem SevenTriple.frame (ha : A ∈ D) (hb : B ∈ D) (ak : A ≠ K) (bk : B ≠ K) (ab : A ≠ B)
    (ex : Extra (S x) (K.erase x) N) : Frame X K A B x (S x) N := by
  have c := cov x ((d.seven K hk).1.sub hx)
  have out {L} (hl : L ∈ D) : L ∉ S x := fun h => disjoint_left.mp (d.inside_hits c hk hx).1 h hl
  have da := d.apart A ha K hk ak
  have db := d.apart B hb K hk bk
  exact ⟨c,(d.seven K hk).1,(d.seven A ha).1,(d.seven B hb).1,
    by rw [card_erase_of_mem hx,(d.seven K hk).2],(d.seven A ha).2,(d.seven B hb).2,da,db,
    d.apart A ha B hb ab,disjoint_right.mp da hx,disjoint_right.mp db hx,out hk,out ha,out hb,ex⟩
end
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
variable {X K L M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {a p x : Point}
def usage (S : Point → Finset (Finset Point)) (K M : Finset Point) : ℕ := (K.filter (M ∈ S ·)).card
def through3 (X : Finset Point) (D : Finset (Finset Point)) (p : Point) : Finset (Finset Point) :=
  X.powerset.filter fun M => IsLine X M ∧ p ∈ M ∧ ∀ K ∈ D, ¬ Disjoint M K
theorem mem_through3 : M ∈ through3 X D p ↔ IsLine X M ∧ p ∈ M ∧ ∀ K ∈ D, ¬ Disjoint M K :=
  mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
def Full (X : Finset Point) (D : Finset (Finset Point)) (M : Finset Point) : Prop :=
  ¬ Rich X D M ∧ ∀ G, Rich X D G → ¬ Disjoint M (G \ D.biUnion id)
theorem swap_users (T : Finset Point) (W : Finset (Finset Point)) :
    ∑ x ∈ T, ((S x).filter (· ∈ W)).card = ∑ M ∈ W, usage S T M := by
  simp only [usage,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter,← card_filter]
  exact congrArg _ (ext fun M => by simp [and_comm])
namespace SevenTriple
theorem miss_total (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hL : L ∈ D)
    (miss : Disjoint M L) : ∑ K ∈ D, usage S K M ≤ 1 := by
  rw [← add_sum_erase _ _ hL,sum_eq_zero fun K hK => ?_]
  · exact card_le_one.mpr fun x hx y hy => d.double_once cov hL (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 miss
  · obtain ⟨ne,hK⟩ := mem_erase.mp hK
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx mx => ?_)
    obtain ⟨p,hp⟩ := (d.cross_nodes cov hK hx hL ne.symm).1 M mx
    exact disjoint_left.mp miss (mem_inter.mp hp).1 (mem_inter.mp hp).2
theorem carrier_sum (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K) :
    ∑ x ∈ K.erase a, ((S x).filter (a ∈ ·)).card ≤ ∑ M ∈ through3 X D a, usage S K M := by
  rw [← swap_users]
  refine (sum_le_sum fun x hx => card_le_card fun M hM => ?_).trans
    (sum_le_sum_of_subset (erase_subset a K))
  obtain ⟨_,hx⟩ := mem_erase.mp hx
  obtain ⟨mx,aM⟩ := mem_filter.mp hM
  refine mem_filter.mpr ⟨mx,mem_through3.mpr ⟨(cov x ((d.seven K hK).1.sub hx)).2.1 M mx,aM,fun L hL => ?_⟩⟩
  by_cases e : L = K
  · exact not_disjoint_iff.mpr ⟨a,aM,e ▸ ha⟩
  · exact not_disjoint_iff_nonempty_inter.mpr ((d.cross_nodes cov hK hx hL e).1 M mx)
theorem hit_one (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (hx : x ∈ K)
    (hp : p ∈ X) (ne : p ≠ x) : ∃ M ∈ S x, p ∈ M := by
  have : p ∈ (S x).biUnion id := by
    rw [(cov x ((d.seven K hK).1.sub hx)).2.2]
    exact mem_erase.mpr ⟨ne,hp⟩
  exact mem_biUnion.mp this
theorem carrier_six (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K) :
    6 ≤ ∑ M ∈ through3 X D a, usage S K M := by
  refine le_trans ?_ (d.carrier_sum cov hK ha)
  have := card_nsmul_le_sum (K.erase a) (fun x => ((S x).filter (a ∈ ·)).card) 1 fun x hx => by
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    obtain ⟨M,mx,aM⟩ := d.hit_one cov hK hx ((d.seven K hK).1.sub ha) ne.symm
    exact card_pos.mpr ⟨M,mem_filter.mpr ⟨mx,aM⟩⟩
  rwa [card_erase_of_mem ha,(d.seven K hK).2] at this
theorem carrier_seven (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K)
    (hx : x ∈ K) (ne : x ≠ a) (twice : 2 ≤ ((S x).filter (a ∈ ·)).card) :
    7 ≤ ∑ M ∈ through3 X D a, usage S K M := by
  refine le_trans ?_ (d.carrier_sum cov hK ha)
  have hx' := mem_erase.mpr ⟨ne,hx⟩
  have := card_nsmul_le_sum ((K.erase a).erase x) (fun x => ((S x).filter (a ∈ ·)).card) 1 fun y hy => by
    obtain ⟨na,hy⟩ := mem_erase.mp (mem_erase.mp hy).2
    obtain ⟨M,my,aM⟩ := d.hit_one cov hK hy ((d.seven K hK).1.sub ha) na.symm
    exact card_pos.mpr ⟨M,mem_filter.mpr ⟨my,aM⟩⟩
  rw [card_erase_of_mem hx',card_erase_of_mem ha,(d.seven K hK).2,smul_eq_mul] at this
  rw [← add_sum_erase _ _ hx']
  omega
theorem node_sum (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hp : p ∈ X \ D.biUnion id) :
    21+3*(through3 X D p).card ≤ 2*∑ M ∈ through3 X D p, ∑ K ∈ D, usage S K M := by
  obtain ⟨pX,off⟩ := mem_sdiff.mp hp
  let W := X.powerset.filter fun M => IsLine X M ∧ p ∈ M
  have hW {M} : M ∈ W ↔ IsLine X M ∧ p ∈ M :=
    mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
  have sub : through3 X D p ⊆ W := fun M hM => hW.mpr ⟨(mem_through3.mp hM).1,(mem_through3.mp hM).2.1⟩
  have dis : Set.PairwiseDisjoint (D : Set (Finset Point)) id := fun K hK L hL ne => d.apart K hK L hL ne
  have all : (D.biUnion id).card = 21 := by
    rw [card_biUnion dis,show ∑ K ∈ D, (id K).card = ∑ K ∈ D, 7 from sum_congr rfl fun K hK => (d.seven K hK).2,
      sum_const,d.size]
    rfl
  have low : 21 ≤ ∑ M ∈ W, ∑ K ∈ D, usage S K M := by
    rw [sum_comm]
    have : ∑ K ∈ D, 7 = 21 := by rw [sum_const,d.size]; rfl
    rw [← this]
    refine sum_le_sum fun K hK => ?_
    rw [← swap_users]
    have := card_nsmul_le_sum K (fun x => ((S x).filter (· ∈ W)).card) 1 fun x hx => by
      obtain ⟨M,mx,pM⟩ := d.hit_one cov hK hx pX fun e => off (mem_biUnion.mpr ⟨K,hK,e ▸ hx⟩)
      exact card_pos.mpr ⟨M,mem_filter.mpr ⟨mx,hW.mpr ⟨(cov x ((d.seven K hK).1.sub hx)).2.1 M mx,pM⟩⟩⟩
    rwa [(d.seven K hK).2] at this
  have up : ∑ M ∈ W, (M ∩ D.biUnion id).card ≤ 21 := by
    rw [← all,← card_biUnion fun M hM N hN ne => disjoint_left.mpr fun z a b => by
      obtain ⟨zM,zD⟩ := mem_inter.mp a
      exact off ((hW.mp hM).1.meet_once (hW.mp hN).1 ne zM (mem_inter.mp b).1 (hW.mp hM).2 (hW.mp hN).2 ▸ zD)]
    exact card_le_card fun z hz => by
      obtain ⟨M,_,hz⟩ := mem_biUnion.mp hz
      exact (mem_inter.mp hz).2
  have three : ∀ M ∈ through3 X D p, 3 ≤ (M ∩ D.biUnion id).card := fun M hM => by
    have e : M ∩ D.biUnion id = D.biUnion fun K => M ∩ K := by ext z; simp; tauto
    rw [e,card_biUnion fun K hK L hL ne => (d.apart K hK L hL ne).mono inter_subset_right inter_subset_right]
    have := card_nsmul_le_sum D (fun K => (M ∩ K).card) 1 fun K hK =>
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp ((mem_through3.mp hM).2.2 K hK))
    rwa [d.size] at this
  have rest : ∀ M ∈ W \ through3 X D p, 2*∑ K ∈ D, usage S K M ≤ (M ∩ D.biUnion id).card := fun M hM => by
    obtain ⟨hM,no⟩ := mem_sdiff.mp hM
    obtain ⟨lM,pM⟩ := hW.mp hM
    obtain ⟨L,hL,miss⟩ : ∃ L ∈ D, Disjoint M L := by
      by_contra! n
      exact no (mem_through3.mpr ⟨lM,pM,n⟩)
    have one := d.miss_total cov hL miss
    by_cases z : ∑ K ∈ D, usage S K M = 0
    · omega
    obtain ⟨K,hK,ne⟩ := exists_ne_zero_of_sum_ne_zero z
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨hx,mx⟩ := mem_filter.mp hx
    have := (d.inside_hits (cov x ((d.seven K hK).1.sub hx)) hK hx).2 M mx
    omega
  have a := sum_sdiff (f := fun M => ∑ K ∈ D, usage S K M) sub
  have b := sum_sdiff (f := fun M => (M ∩ D.biUnion id).card) sub
  have c := sum_le_sum rest
  have e := card_nsmul_le_sum _ _ _ three
  rw [← mul_sum] at c
  rw [smul_eq_mul] at e
  omega
theorem through_le_six (d : SevenTriple X D) (h : IsGC 7 X) (hp : p ∈ X \ D.biUnion id) :
    (through3 X D p).card ≤ 6 := by
  by_contra! big
  obtain ⟨U,sub,seven⟩ := exists_subset_card_eq (show 7 ≤ (through3 X D p).card from big)
  obtain ⟨pX,off⟩ := mem_sdiff.mp hp
  have lU : ∀ M ∈ U, IsLine X M := fun M hM => (mem_through3.mp (sub hM)).1
  have lD : ∀ K ∈ D, IsLine X K := fun K hK => (d.seven K hK).1
  obtain ⟨u,hu⟩ := eqs_exist X
  have dU : (lp u U).totalDegree = 7 := by rw [lp,partner_product fun M hM => (hu M (lU M hM)).1,seven]
  have dD : (lp u D).totalDegree = 3 := by rw [lp,partner_product fun M hM => (hu M (lD M hM)).1,d.size]
  have on : ∀ z ∈ D.biUnion id, valAt z (lp u U) = 0 := fun z hz => by
    obtain ⟨K,hK,zK⟩ := mem_biUnion.mp hz
    have zK : z ∈ K := zK
    have ex : ∀ M ∈ U, ∃ y ∈ K, y ∈ M := fun M hM => by
      obtain ⟨y,yM,yK⟩ := not_disjoint_iff.mp ((mem_through3.mp (sub hM)).2.2 K hK)
      exact ⟨y,yK,yM⟩
    choose! g gK gM using ex
    have inj : Set.InjOn g U := fun M hM N hN e => by_contra fun ne => off (mem_biUnion.mpr ⟨K,hK,
      (lU M hM).meet_once (lU N hN) ne (gM M hM) (e ▸ gM N hN) (mem_through3.mp (sub hM)).2.1
        (mem_through3.mp (sub hN)).2.1 ▸ gK M hM⟩)
    have im : U.image g = K := eq_of_subset_of_card_le (image_subset_iff.mpr gK)
      (by rw [card_image_of_injOn inj,seven,(d.seven K hK).2])
    obtain ⟨M,hM,rfl⟩ := mem_image.mp (im ▸ zK)
    exact (hu.zero lU ((lD K hK).sub zK)).mpr (mem_biUnion.mpr ⟨M,hM,gM M hM⟩)
  obtain ⟨q,hq⟩ := interpolation_onto (d.gc4 h) fun z => valAt z.1 (lp u U)/valAt z.1 (lp u D)
  have dq : q.1.totalDegree ≤ 4 := (mem_restrictTotalDegree _ _ _).mp q.2
  have zero : lp u U-q.1*lp u D = 0 := by
    refine vanishing_zero h _ ((totalDegree_sub _ _).trans (max_le dU.le ((totalDegree_mul _ _).trans
      (by omega)))) fun z hz => ?_
    rw [map_sub,map_mul]
    by_cases hD : z ∈ D.biUnion id
    · rw [on z hD,(hu.zero lD hz).mpr hD]; ring
    · have e : valAt z q.1 = valAt z (lp u U)/valAt z (lp u D) := congrFun hq ⟨z,mem_sdiff.mpr ⟨hz,hD⟩⟩
      rw [e,div_mul_cancel₀ _ fun n => hD ((hu.zero lD hz).mp n),sub_self]
  obtain ⟨K,hK⟩ : D.Nonempty := card_pos.mp (by rw [d.size]; decide)
  have dv : form (u K) ∣ lp u U := by
    rw [sub_eq_zero.mp zero]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hK) _
  exact off (mem_biUnion.mpr ⟨K,hK,(mem_through3.mp (sub (hu.dvd lU (lD K hK) dv))).2.1⟩)
theorem plain_once (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (no : ¬ Full X D M) : usage S K M ≤ 1 := by
  by_cases rich : Rich X D M
  · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx mx => ?_)).le.trans zero_le_one
    exact d.rich_unused h cap cov hK hx rich mx
  · obtain ⟨G,hG,miss⟩ : ∃ G, Rich X D G ∧ Disjoint M (G \ D.biUnion id) := by
      by_contra! n
      exact no ⟨rich,n⟩
    exact d.unfull_once h cap cov hK hG miss
theorem split_sum {W : Finset (Finset Point)} {f : Finset Point → ℕ} {m n : ℕ}
    (h1 : ∀ M ∈ W, ¬ Full X D M → f M ≤ m) (h2 : ∀ M ∈ W, Full X D M → f M ≤ m+n) :
    ∑ M ∈ W, f M ≤ m*W.card+n*(W.filter (Full X D)).card := by
  have : ∑ M ∈ W, (m+if Full X D M then n else 0) = m*W.card+n*(W.filter (Full X D)).card := by
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const]; simp [mul_comm]
  rw [← this]
  exact sum_le_sum fun M hM => by split_ifs with e <;> [exact h2 M hM e; exact h1 M hM e]
theorem carrier_full (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D)
    (two : ∀ M ∈ through3 X D a, Full X D M → usage S K M ≤ 2) : ∑ M ∈ through3 X D a, usage S K M ≤
      (through3 X D a).card+((through3 X D a).filter (Full X D)).card := by
  simpa using split_sum (m := 1) (n := 1) (fun M _ no => d.plain_once h cap cov hK no) two
theorem carrier_bound (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K)
    (two : ∀ M ∈ through3 X D a, Full X D M → usage S K M ≤ 2) :
    6 ≤ (through3 X D a).card+((through3 X D a).filter (Full X D)).card :=
  (d.carrier_six cov hK ha).trans (d.carrier_full h cap cov hK two)
theorem node_seven (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hp : p ∈ X \ D.biUnion id)
    (two : ∀ M ∈ through3 X D p, Full X D M → ∀ K ∈ D, usage S K M ≤ 2) :
    7 ≤ (through3 X D p).card+2*((through3 X D p).filter (Full X D)).card := by
  have a := d.node_sum cov hp
  have b := split_sum (X := X) (D := D) (W := through3 X D p) (f := fun M => ∑ K ∈ D, usage S K M) (m := 3) (n := 3)
    (fun M _ no => by
      have := sum_le_card_nsmul D _ 1 fun K hK => d.plain_once h cap cov hK no
      rwa [d.size] at this)
    (fun M hM e => by
      have := sum_le_card_nsmul D _ 2 (two M hM e)
      rwa [d.size] at this)
  omega
theorem exists_full (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (hp : p ∈ X \ D.biUnion id) :
    ∃ M ∈ through3 X D p, Full X D M := by
  by_contra! no
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover h hx
  have a := d.node_seven h cap cov hp fun M hM e => absurd e (no M hM)
  rw [filter_eq_empty_iff.mpr no,card_empty] at a
  have := d.through_le_six h hp
  omega
end SevenTriple
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
namespace Golden
open Finset
section
variable {R T : Type} [CommRing R] [CommRing T]
def dot (p q : R × R × R) : R := p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def cr (p q : R × R × R) : R × R × R :=
  (p.2.1*q.2.2-p.2.2*q.2.1,p.2.2*q.1-p.1*q.2.2,p.1*q.2.1-p.2.1*q.1)
def jn (a b c : R) : Fin 15 → R × R × R :=
  ![(a,a,c),(a,b,a),(0,b-a,c-a),(b,b,c),(a,b,b),(a-b,0,c-b),(c,b,c),(a,c,c),(a-c,b-c,0),
    (1,1,0),(1,0,1),(0,1,1),(a,b,0),(a,0,c),(0,b,c)]
def mp (f : R →+* T) (p : R × R × R) : T × T × T := (f p.1,f p.2.1,f p.2.2)
theorem mp_dot (f : R →+* T) (p q : R × R × R) : f (dot p q) = dot (mp f p) (mp f q) := by simp [dot,mp]
theorem mp_cr (f : R →+* T) (p q : R × R × R) : mp f (cr p q) = cr (mp f p) (mp f q) := by simp [cr,mp]
theorem mp_jn (f : R →+* T) (a b c : R) (j : Fin 15) : mp f (jn a b c j) = jn (f a) (f b) (f c) j := by
  fin_cases j <;> simp [jn,mp]
end
def tab : Fin 15 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
  ![((1,3),(2,4)),((1,4),(2,3)),((1,2),(3,4)),((0,3),(2,4)),((0,4),(2,3)),((0,2),(3,4)),
    ((0,3),(1,4)),((0,4),(1,3)),((0,1),(3,4)),((0,1),(2,4)),((0,2),(1,4)),((0,4),(1,2)),
    ((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
def share (i j : Fin 15) : Bool :=
  (tab i).1 == (tab j).1 || (tab i).1 == (tab j).2 || (tab i).2 == (tab j).1 || (tab i).2 == (tab j).2
def nj : Fin 15 → ℕ × ℕ × ℕ :=
  ![(16,16,14),(16,2,16),(0,27,39),(2,2,14),(16,2,2),(14,0,12),(14,2,14),(16,14,14),(2,29,0),
    (1,1,0),(1,0,1),(0,1,1),(16,2,0),(16,0,14),(0,2,14)]
def nc (p q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := ((p.2.1*q.2.2+40*(p.2.2*q.2.1))%41,
  (p.2.2*q.1+40*(p.1*q.2.2))%41,(p.1*q.2.1+40*(p.2.1*q.1))%41)
def nd (p q : ℕ × ℕ × ℕ) : Bool := (p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2)%41 == 0
def nz (p : ℕ × ℕ × ℕ) : Bool := p.1 == 0 && p.2.1 == 0 && p.2.2 == 0
def pts : List ((ℕ × ℕ × ℕ) × List (Fin 15)) := [
    ((1,7,34),[1,3,8,11,13]), ((1,7,26),[0,4,8]), ((1,33,8),[0,11,12]), ((1,15,33),[1,5,14]),
    ((1,40,35),[1,7,9]), ((1,6,40),[2,3,10]), ((1,1,34),[2,6,13]), ((1,33,1),[3,7,12]),
    ((1,40,34),[4,9,13]), ((1,8,33),[5,6,11]), ((1,7,40),[8,10,14]), ((1,20,17),[0,1]),
    ((0,1,34),[0,2]), ((1,6,33),[0,5]), ((1,35,35),[0,6]), ((1,5,40),[0,10]), ((1,34,1),[0,14]),
    ((1,24,37),[1,2]), ((1,15,18),[2,4]), ((1,8,26),[2,7]), ((1,40,7),[2,9]), ((1,33,15),[2,12]),
    ((1,25,8),[3,4]), ((1,14,33),[3,5]), ((1,0,33),[4,5]), ((1,26,7),[4,6]), ((1,34,40),[4,10]),
    ((1,18,15),[4,14]), ((1,1,33),[5,7]), ((1,40,33),[5,9]), ((1,33,33),[5,12]), ((1,34,0),[6,7]),
    ((1,7,39),[6,8]), ((1,40,5),[6,9]), ((1,33,6),[6,12]), ((1,7,27),[7,8]), ((1,35,40),[7,10]),
    ((1,26,8),[7,14]), ((1,40,40),[9,10]), ((1,40,1),[9,11]), ((1,40,6),[9,14]),
    ((1,1,40),[10,11]), ((1,33,40),[10,12]), ((1,33,34),[12,13]), ((1,33,7),[12,14]),
    ((1,8,34),[13,14])]
def weight (k : ℕ × ℕ × ℕ) : List ((ℕ × ℕ × ℕ) × List (Fin 15)) → ℕ
  | [] => 0
  | e::l => if nd k e.1 then e.2.tail.length+weight k l else weight k l
def good (c e : (ℕ × ℕ × ℕ) × List (Fin 15)) : Bool :=
  let k := nc c.1 e.1
  !nz k && (c.2.any (e.2.contains ·) || Nat.ble (weight k pts) 5)
def pairs : List ((ℕ × ℕ × ℕ) × List (Fin 15)) → Bool
  | [] => true
  | c::l => l.all (good c) && pairs l
set_option maxRecDepth 100000 in
theorem check_line : pairs pts = true := by decide +kernel
abbrev zj : Fin 15 → ℤ√5 × ℤ√5 × ℤ√5 := jn ⟨3,1⟩ 2 ⟨1,1⟩
set_option maxRecDepth 100000 in
theorem check_join : ∀ i j k : Fin 15, i < j → share i j = false → nd (nj k) (nc (nj i) (nj j)) = true →
    dot (zj k) (cr (zj i) (zj j)) = 0 := by
  decide +kernel
def side : Fin 15 → Fin 5 := ![0,0,0,1,1,1,2,2,2,3,3,3,4,4,4]
set_option synthInstance.maxSize 4000 in
theorem fifth : ∀ i l i' l' : Fin 5, i < l → i' < l' → i ≠ i' → i ≠ l' → l ≠ i' → l ≠ l' →
    ∃ j, (tab j = ((i,l),(i',l')) ∨ tab j = ((i',l'),(i,l))) ∧ side j ≠ i ∧ side j ≠ l ∧ side j ≠ i' ∧ side j ≠ l' := by
  decide
set_option synthInstance.maxSize 4000 in
theorem overlap3 : ∀ A B : Fin 5, A ≠ B → ∃ i m : Fin 5, i ≠ m ∧ i ≠ A ∧ i ≠ B ∧ m ≠ A ∧ m ≠ B ∧
    ((i ≠ 3 ∧ i ≠ 4 ∧ m ≠ 3 ∧ m ≠ 4) ∨ (i ≠ 1 ∧ i ≠ 2 ∧ m ≠ 1 ∧ m ≠ 2)) := by decide
set_option synthInstance.maxSize 4000 in
theorem overlap2 : ∀ A B : Fin 5, A ≠ B → (∃ i m : Fin 5, i ≠ m ∧ i ≠ A ∧ i ≠ B ∧ m ≠ A ∧ m ≠ B ∧
    i ≠ 3 ∧ i ≠ 4 ∧ m ≠ 3 ∧ m ≠ 4) ∨ (A = 1 ∧ B = 2) ∨ (A = 2 ∧ B = 1) ∨ (A = 0 ∧ B = 2) ∨ (A = 2 ∧ B = 0) ∨
    (A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0) := by decide
theorem to34 : ∀ A B : Fin 5, A ≠ B →
    (Equiv.swap 3 A * Equiv.swap 4 (Equiv.swap 3 A B)) 3 = A ∧ (Equiv.swap 3 A * Equiv.swap 4 (Equiv.swap 3 A B)) 4 = B := by
  decide
set_option synthInstance.maxSize 4000 in
theorem side_or : ∀ (i : Fin 5) (j : Fin 15), i ≠ side j →
    i = (tab j).1.1 ∨ i = (tab j).1.2 ∨ i = (tab j).2.1 ∨ i = (tab j).2.2 := by decide
theorem side_three : ∀ j : Fin 15, side j = 3 → j = 9 ∨ j = 10 ∨ j = 11 := by decide
theorem side_four : ∀ j : Fin 15, side j = 4 → j = 12 ∨ j = 13 ∨ j = 14 := by decide
theorem side_card : ∀ i : Fin 5, ∑ j, (if side j = i then 1 else 0) = 3 := by decide
theorem side_at : ∀ i : Fin 5, side ⟨3*i,by omega⟩ = i ∧ side ⟨3*i+1,by omega⟩ = i ∧ side ⟨3*i+2,by omega⟩ = i := by
  decide
theorem shared : ∀ i j, share i j = true → (tab i).1 = (tab j).1 ∨ (tab i).1 = (tab j).2 ∨ (tab i).2 = (tab j).1 ∨
    (tab i).2 = (tab j).2 := by decide
section
variable {F : Type} [Field F]
theorem coplanar {P a b c : F × F × F} (hP : P ≠ 0) (ha : dot a P = 0) (hb : dot b P = 0)
    (hc : dot c P = 0) : dot a (cr b c) = 0 := by
  by_contra n
  simp only [dot,cr] at *
  have h1 : P.1 = 0 := (mul_eq_zero.mp (show P.1*_ = 0 by
    linear_combination (b.2.1*c.2.2-b.2.2*c.2.1)*ha+(c.2.1*a.2.2-c.2.2*a.2.1)*hb+(a.2.1*b.2.2-a.2.2*b.2.1)*hc)).resolve_right n
  have h2 : P.2.1 = 0 := (mul_eq_zero.mp (show P.2.1*_ = 0 by
    linear_combination (b.2.2*c.1-b.1*c.2.2)*ha+(c.2.2*a.1-c.1*a.2.2)*hb+(a.2.2*b.1-a.1*b.2.2)*hc)).resolve_right n
  have h3 : P.2.2 = 0 := (mul_eq_zero.mp (show P.2.2*_ = 0 by
    linear_combination (b.1*c.2.1-b.2.1*c.1)*ha+(c.1*a.2.1-c.2.1*a.1)*hb+(a.1*b.2.1-a.2.1*b.1)*hc)).resolve_right n
  exact hP (Prod.ext h1 (Prod.ext h2 h3))
theorem cr_zero {k w : F × F × F} (h : cr k w = 0) (hw : w ≠ 0) : ∃ t, k = (t*w.1,t*w.2.1,t*w.2.2) := by
  simp only [cr,Prod.mk_eq_zero] at h
  obtain ⟨h1,h2,h3⟩ := h
  by_cases a : w.1 = 0
  · by_cases b : w.2.1 = 0
    · have c : w.2.2 ≠ 0 := fun c => hw (Prod.ext a (Prod.ext b c))
      exact ⟨k.2.2/w.2.2,Prod.ext (by grind) (Prod.ext (by grind) (by grind))⟩
    · exact ⟨k.2.1/w.2.1,Prod.ext (by grind) (Prod.ext (by grind) (by grind))⟩
  · exact ⟨k.1/w.1,Prod.ext (by grind) (Prod.ext (by grind) (by grind))⟩
theorem cr_cr {k c e : F × F × F} (kc : dot k c = 0) (ke : dot k e = 0) : cr k (cr c e) = 0 := by
  simp only [cr,dot] at *
  exact Prod.mk_eq_zero.mpr ⟨by linear_combination c.1*ke-e.1*kc,Prod.mk_eq_zero.mpr
    ⟨by linear_combination c.2.1*ke-e.2.1*kc,by linear_combination c.2.2*ke-e.2.2*kc⟩⟩
theorem same_line {k l c e : F × F × F} (ne : cr c e ≠ 0) (kc : dot k c = 0) (ke : dot k e = 0)
    (lc : dot l c = 0) (le : dot l e = 0) : cr k l = 0 := by
  obtain ⟨s,hs⟩ := cr_zero (cr_cr kc ke) ne
  obtain ⟨t,ht⟩ := cr_zero (cr_cr lc le) ne
  rw [hs,ht]
  simp only [cr]
  exact Prod.mk_eq_zero.mpr ⟨by ring,Prod.mk_eq_zero.mpr ⟨by ring,by ring⟩⟩
end
instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩
def res (p : ℕ × ℕ × ℕ) : ZMod 41 × ZMod 41 × ZMod 41 := (p.1,p.2.1,p.2.2)
theorem forty : (40 : ZMod 41) = -1 := by decide
theorem res_nc (p q : ℕ × ℕ × ℕ) : res (nc p q) = cr (res p) (res q) := by
  simp only [res,nc,cr,ZMod.natCast_mod]
  push_cast
  rw [forty]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
theorem res_nd (p q : ℕ × ℕ × ℕ) : nd p q = true ↔ dot (res p) (res q) = 0 := by
  rw [nd,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff]
  simp [res,dot]
def red : ℤ√5 →+* ZMod 41 := Zsqrtd.lift ⟨13,by decide⟩
theorem red_zj (j : Fin 15) : mp red (zj j) = res (nj j) := by
  rw [mp_jn]
  have a : red ⟨3,1⟩ = 16 := by simp [red,Zsqrtd.lift]; decide
  have b : red ⟨1,1⟩ = 14 := by simp [red,Zsqrtd.lift]; decide
  rw [a,b,map_ofNat]
  revert j
  decide +kernel
def lead (p : ℕ × ℕ × ℕ) : ℕ := if p.1 = 0 then if p.2.1 = 0 then p.2.2 else p.2.1 else p.1
def mul3 (t : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t*p.1%41,t*p.2.1%41,t*p.2.2%41)
def entry (i j : Fin 15) : Bool := pts.any fun e => e.2.contains i && e.2.tail.contains j &&
  (let c := nc (nj i) (nj j); lead c % 41 != 0 && c == mul3 (lead c) e.1)
set_option maxRecDepth 100000 in
theorem check_entry : ∀ i j : Fin 15, i < j → share i j = false → entry i j = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem check_on : (pts.all fun e => Nat.ble e.2.tail.length 5 && e.2.all fun j => nd (nj j) e.1) = true := by
  decide +kernel
theorem get_entry {i j : Fin 15} (lt : i < j) (ns : share i j = false) :
    ∃ e ∈ pts, i ∈ e.2 ∧ j ∈ e.2.tail ∧ ∃ t : ZMod 41, t ≠ 0 ∧
      cr (res (nj i)) (res (nj j)) = (t*(res e.1).1,t*(res e.1).2.1,t*(res e.1).2.2) := by
  have h := check_entry i j lt ns
  simp only [entry,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨e,he,⟨hi,hj⟩,h0,eq⟩ := h
  refine ⟨e,he,hi,hj,(lead (nc (nj i) (nj j)) : ℕ),fun z => h0 ?_,?_⟩
  · exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff (dvd_refl _)).mpr
      ((ZMod.natCast_eq_zero_iff _ _).mp z)) (Nat.mod_lt _ (by decide))
  · rw [← res_nc]
    generalize lead _ = t at *
    rw [eq]
    simp [res,mul3,ZMod.natCast_mod]
theorem good_of {l : List ((ℕ × ℕ × ℕ) × List (Fin 15))} (h : pairs l = true) {c e} (hc : c ∈ l)
    (he : e ∈ l) (ne : c ≠ e) : good c e = true ∨ good e c = true := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [pairs,Bool.and_eq_true,List.all_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp he with rfl | he'
    · exact absurd rfl ne
    · exact .inl (h.1 e he')
    · exact .inr (h.1 c hc')
    · exact ih h.2 hc' he'
theorem weight_le {k : ℕ × ℕ × ℕ} {l : List ((ℕ × ℕ × ℕ) × List (Fin 15))} {N : Finset (Fin 15)}
    (h : ∀ j ∈ N, ∃ e ∈ l, nd k e.1 = true ∧ j ∈ e.2.tail) : N.card ≤ weight k l := by
  induction l generalizing N with
  | nil =>
    rw [weight,Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨_,a,_⟩ := h j hj
    simp at a
  | cons a l ih =>
    have rest : (N \ a.2.tail.toFinset).card ≤ weight k l := ih fun j hj => by
      obtain ⟨hj,no⟩ := mem_sdiff.mp hj
      obtain ⟨e,he,on,je⟩ := h j hj
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd (List.mem_toFinset.mpr je) no
      · exact ⟨e,he,on,je⟩
    rw [weight]
    split_ifs with on
    · have a1 := le_card_sdiff a.2.tail.toFinset N
      have a2 := List.toFinset_card_le a.2.tail
      omega
    · refine ih fun j hj => ?_
      obtain ⟨e,he,on',je⟩ := h j hj
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd on' on
      · exact ⟨e,he,on',je⟩
section
variable {R T : Type} [CommRing R] [CommRing T]
theorem dot_comm (p q : R × R × R) : dot p q = dot q p := by simp only [dot]; ring
theorem dot_smul (t : R) (p q : R × R × R) : dot p (t*q.1,t*q.2.1,t*q.2.2) = t*dot p q := by
  simp only [dot]; ring
theorem mp_zero {f : R →+* T} (inj : Function.Injective f) {p : R × R × R} (h : mp f p = 0) : p = 0 := by
  simp only [mp,Prod.mk_eq_zero,map_eq_zero_iff f inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
end
noncomputable def emb {s : ℝ} (hs : s*s = 5) : ℤ√5 →+* ℝ := Zsqrtd.lift ⟨s,by push_cast; exact hs⟩
theorem emb_inj {s : ℝ} (hs : s*s = 5) : Function.Injective (emb hs) := Zsqrtd.lift_injective _ fun n h => by
  have a : n.natAbs*n.natAbs = 5 := by zify; rw [abs_mul_abs_self]; exact h.symm
  have b : n.natAbs ≤ 5 := by nlinarith
  interval_cases n.natAbs <;> omega
theorem emb_jn {s : ℝ} (hs : s*s = 5) (j : Fin 15) : mp (emb hs) (zj j) = jn (3+s) 2 (1+s) j := by
  rw [mp_jn]; congr 1 <;> simp [emb,Zsqrtd.lift]
theorem few {s : ℝ} (hs : s*s = 5) {k : ℝ × ℝ × ℝ} {α : Type} [DecidableEq α] {A : Finset α}
    (cA : A.card ≤ 7) {S : Finset (Fin 15)} (big : 13 ≤ S.card) {f : Fin 15 → α} {P : α → ℝ × ℝ × ℝ}
    (maps : ∀ j ∈ S, f j ∈ A) (nP : ∀ a ∈ A, P a ≠ 0) (kP : ∀ a ∈ A, dot k (P a) = 0)
    (inc : ∀ j ∈ S, dot (jn (3+s) 2 (1+s) j) (P (f j)) = 0)
    (ns : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i = f j → share i j = false)
    (nk : ∀ j, cr k (jn (3+s) 2 (1+s) j) ≠ 0) : False := by
  have k0 : k ≠ 0 := fun e => nk 0 (by rw [e]; simp [cr])
  let φ := emb hs
  have inj : Function.Injective φ := emb_inj hs
  have hJ (j) : mp φ (zj j) = jn (3+s) 2 (1+s) j := emb_jn hs j
  let N := S.filter fun j => ∃ i ∈ S, i < j ∧ f i = f j
  have cN : 6 ≤ N.card := by
    have : (S \ N).card ≤ A.card := card_le_card_of_injOn f (fun j hj => maps j (mem_sdiff.mp hj).1)
      fun i hi j hj e => by
        obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
        obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
        by_contra ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · exact nj (mem_filter.mpr ⟨hj,i,hi,lt,e⟩)
        · exact ni (mem_filter.mpr ⟨hi,j,hj,lt,e.symm⟩)
    have : (S \ N).card+N.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ S)
    omega
  have pick : ∀ j ∈ N, ∃ i < j, share i j = false ∧ dot k (cr (mp φ (zj i)) (mp φ (zj j))) = 0 := by
    intro j hj
    obtain ⟨hj,i,hi,lt,e⟩ := mem_filter.mp hj
    refine ⟨i,lt,ns i hi j hj lt.ne e,?_⟩
    rw [hJ,hJ]
    exact coplanar (nP _ (maps j hj)) (kP _ (maps j hj)) (e ▸ inc i hi) (inc j hj)
  choose! i lt sh ki using pick
  have ent := fun j hj => get_entry (lt j hj) (sh j hj)
  choose! e he _ me t ht eq using ent
  let c (j : Fin 15) := cr (zj (i j)) (zj j)
  have cR (j) : mp φ (c j) = cr (mp φ (zj (i j))) (mp φ (zj j)) := mp_cr _ _ _
  have cZ {j} (hj : j ∈ N) : mp red (c j) = (t j*(res (e j).1).1,t j*(res (e j).1).2.1,t j*(res (e j).1).2.2) := by
    rw [mp_cr,red_zj,red_zj,eq j hj]
  have key : ∀ j ∈ N, ∀ l ∈ N, good (e j) (e l) = true → False := by
    intro j hj l hl g
    simp only [good,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,
      Nat.ble_eq] at g
    obtain ⟨g0,g⟩ := g
    rcases g with ⟨m,mj,ml⟩ | g
    · have on {j} (hj : j ∈ N) (mj : m ∈ (e j).2) : dot (mp φ (zj m)) (mp φ (c j)) = 0 := by
        have a := List.all_eq_true.mp check_on (e j) (he j hj)
        rw [Bool.and_eq_true,List.all_eq_true] at a
        have b := check_join (i j) j m (lt j hj) (sh j hj) ((res_nd _ _).mpr (by
          rw [res_nc,eq j hj,dot_smul,(res_nd _ _).mp (a.2 m mj),mul_zero]))
        rw [← mp_dot,b,map_zero]
      refine nk m ((hJ m) ▸ same_line (c := mp φ (c j)) (e := mp φ (c l)) (fun z => ?_)
        ((cR j) ▸ ki j hj) ((cR l) ▸ ki l hl) (on hj mj) (on hl ml))
      rw [← mp_cr] at z
      have z' := congrArg (mp red) (mp_zero inj z)
      rw [mp_cr,cZ hj,cZ hl] at z'
      have a : cr (res (e j).1) (res (e l).1) = 0 := by
        simp only [cr,mp,Prod.mk_eq_zero,Prod.mk.injEq,Prod.fst_zero,Prod.snd_zero,map_zero] at z' ⊢
        have tt := mul_ne_zero (ht j hj) (ht l hl)
        refine ⟨(mul_eq_zero.mp (Eq.trans ?_ z'.1)).resolve_left tt,
          (mul_eq_zero.mp (Eq.trans ?_ z'.2.1)).resolve_left tt,
          (mul_eq_zero.mp (Eq.trans ?_ z'.2.2)).resolve_left tt⟩ <;> ring
      rw [← res_nc] at a
      have lt41 (p q) : (nc p q).1 < 41 ∧ (nc p q).2.1 < 41 ∧ (nc p q).2.2 < 41 :=
        ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
      have b := lt41 (e j).1 (e l).1
      simp only [res,Prod.mk_eq_zero,ZMod.natCast_eq_zero_iff] at a
      simp [nz,Nat.eq_zero_of_dvd_of_lt a.1 b.1,Nat.eq_zero_of_dvd_of_lt a.2.1 b.2.1,
        Nat.eq_zero_of_dvd_of_lt a.2.2 b.2.2] at g0
    · have := weight_le (k := nc (e j).1 (e l).1) (l := pts) (N := N) fun q hq =>
        ⟨e q,he q hq,(res_nd _ _).mpr (by
          have a : dot (c q) (cr (c j) (c l)) = 0 := inj (by
            rw [mp_dot,mp_cr φ (c j),cR,cR,cR,map_zero]
            exact coplanar k0 (dot_comm k _ ▸ ki q hq) (dot_comm k _ ▸ ki j hj) (dot_comm k _ ▸ ki l hl))
          have b := congrArg red a
          rw [mp_dot,mp_cr red (c j),cZ hj,cZ hl,cZ hq,map_zero] at b
          rw [res_nc]
          refine (mul_eq_zero.mp (Eq.trans ?_ b)).resolve_left
            (mul_ne_zero (mul_ne_zero (ht j hj) (ht l hl)) (ht q hq))
          simp only [dot,cr]; ring),me q hq⟩
      omega
  obtain ⟨j,hj⟩ : N.Nonempty := card_pos.mp (by omega)
  by_cases one : ∀ l ∈ N, e l = e j
  · have a := (card_le_card fun l hl => List.mem_toFinset.mpr (one l hl ▸ me l hl)).trans
      (List.toFinset_card_le (e j).2.tail)
    have b := List.all_eq_true.mp check_on (e j) (he j hj)
    rw [Bool.and_eq_true,Nat.ble_eq] at b
    omega
  · push Not at one
    obtain ⟨l,hl,ne⟩ := one
    rcases good_of check_line (he l hl) (he j hj) ne with g | g
    · exact key l hl j hj g
    · exact key j hj l hl g
open scoped Classical
def fm (a b c : ℝ) : Fin 5 → ℝ × ℝ × ℝ := ![(1,0,0),(0,1,0),(0,0,1),(a,b,c),(1,1,1)]
structure Pos (a b c : ℝ) (Y : Fin 5 → ℝ × ℝ × ℝ) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  on : ∀ i, dot (fm a b c i) (Y i) = 0
  off : ∀ i l, l ≠ i → dot (fm a b c l) (Y i) ≠ 0
def Hit (a b c : ℝ) (Y : Fin 5 → ℝ × ℝ × ℝ) (j : Fin 15) : Prop := dot (jn a b c j) (Y (side j)) = 0
noncomputable def cnt (P Q R : Prop) : ℕ := (if P then 1 else 0)+(if Q then 1 else 0)+(if R then 1 else 0)
theorem cnt_of {P Q R : Prop} (h : ¬ R) : cnt P Q R ≤ 2 ∧ (cnt P Q R = 2 → P ∧ Q) ∧
    (1 ≤ cnt P Q R → P ∨ Q) := by
  simp only [cnt,h,if_false]; split_ifs <;> simp_all
theorem cnt_two {P Q R : Prop} (h : ¬ (P ∧ Q ∧ R)) : cnt P Q R ≤ 2 ∧
    (cnt P Q R = 2 → (P ∧ Q) ∨ (P ∧ R) ∨ (Q ∧ R)) := by
  simp only [cnt]; split_ifs <;> simp_all
section
variable {a b c k : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
section
include ha hb hc ab ac bc
theorem one_a (h0 : a*(k-c)+c*(b-k)=0) (h1 : b*(k-c)+a*(b-k)=0)
    (h2 : b*(k-c)+c*(a-k)=0) (h3 : a*(k-c)+b*(a-k)=0) : False := by grind
theorem one_b (h0 : a*(k-c)+c*(b-k)=0) (h1 : b*(k-c)+a*(b-k)=0)
    (h2 : b*(k-c)+c*(a-k)=0 ∨ a*(k-c)+b*(a-k)=0) (h3 : c*(k-b)+b*(a-k)=0 ∨ a*(k-b)+c*(a-k)=0) :
    (a = -2*b ∧ c = 4*b) ∨ (a = -2*c ∧ b = 4*c) := by
  have e : k = -a ∧ a^2=b*c := by grind
  grind
theorem one_c (h4 : a = b+c ∨ b = a+c ∨ c = a+b)
    (h5 : b*c = a*b+a*c ∨ a*c = a*b+b*c ∨ a*b = a*c+b*c)
    (h0 : a*(k-c)+c*(b-k)=0 ∨ b*(k-c)+a*(b-k)=0) (h2 : b*(k-c)+c*(a-k)=0 ∨ a*(k-c)+b*(a-k)=0) : False := by
  have r (x y : ℝ) (hx : x ≠ 0) : x^2+x*y+y^2 ≠ 0 := by
    have : 0 < x^2 := by positivity
    nlinarith [sq_nonneg (x+2*y)]
  have r1 := r b c hb
  have r2 := r a c ha
  have r3 := r a b ha
  rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> rcases h0 with h0 | h0 <;>
    rcases h2 with h2 | h2 <;> grind
theorem one_a2 (h0 : a*(k-c)+c*(b-k)=0) (h1 : b*(k-c)+a*(b-k)=0)
    (h2 : c*(k-b)+b*(a-k)=0) (h3 : a*(k-b)+c*(a-k)=0) : False := by grind
theorem one_a3 (h0 : b*(k-c)+c*(a-k)=0) (h1 : a*(k-c)+b*(a-k)=0)
    (h2 : c*(k-b)+b*(a-k)=0) (h3 : a*(k-b)+c*(a-k)=0) : False := by grind
theorem one_b2 (h0 : b*(k-c)+c*(a-k)=0) (h1 : a*(k-c)+b*(a-k)=0)
    (h2 : a*(k-c)+c*(b-k)=0 ∨ b*(k-c)+a*(b-k)=0) (h3 : c*(k-b)+b*(a-k)=0 ∨ a*(k-b)+c*(a-k)=0) :
    (b = -2*a ∧ c = 4*a) ∨ (b = -2*c ∧ a = 4*c) := by
  have e : k = -b ∧ b^2=a*c := by grind
  grind
theorem one_b3 (h0 : c*(k-b)+b*(a-k)=0) (h1 : a*(k-b)+c*(a-k)=0)
    (h2 : a*(k-c)+c*(b-k)=0 ∨ b*(k-c)+a*(b-k)=0) (h3 : b*(k-c)+c*(a-k)=0 ∨ a*(k-c)+b*(a-k)=0) :
    (c = -2*b ∧ a = 4*b) ∨ (c = -2*a ∧ b = 4*a) := by
  have e : k = -c ∧ c^2=a*b := by grind
  grind
theorem one_c2 (h4 : a = b+c ∨ b = a+c ∨ c = a+b)
    (h5 : b*c = a*b+a*c ∨ a*c = a*b+b*c ∨ a*b = a*c+b*c)
    (h0 : a*(k-c)+c*(b-k)=0 ∨ b*(k-c)+a*(b-k)=0) (h2 : c*(k-b)+b*(a-k)=0 ∨ a*(k-b)+c*(a-k)=0) : False := by
  refine one_c (a := a) (b := c) (c := b) (k := k) ha hc hb ac ab bc.symm (by grind) (by grind)
    (h0.elim (fun h => .inr (by linarith)) fun h => .inl (by linarith)) h2
theorem one_c3 (h4 : a = b+c ∨ b = a+c ∨ c = a+b)
    (h5 : b*c = a*b+a*c ∨ a*c = a*b+b*c ∨ a*b = a*c+b*c)
    (h0 : b*(k-c)+c*(a-k)=0 ∨ a*(k-c)+b*(a-k)=0) (h2 : c*(k-b)+b*(a-k)=0 ∨ a*(k-b)+c*(a-k)=0) : False := by
  refine one_c (a := b) (b := c) (c := a) (k := k) hb hc ha bc ab.symm ac.symm (by grind) (by grind)
    (h0.elim (fun h => .inr (by linarith)) fun h => .inl (by linarith))
    (h2.elim (fun h => .inr (by linarith)) fun h => .inl (by linarith))
theorem no_four (e : (a = -2*b ∧ c = 4*b) ∨ (a = -2*c ∧ b = 4*c) ∨ (b = -2*a ∧ c = 4*a) ∨
    (b = -2*c ∧ a = 4*c) ∨ (c = -2*b ∧ a = 4*b) ∨ (c = -2*a ∧ b = 4*a)) :
    ¬ (a = b+c ∨ b = a+c ∨ c = a+b) ∧ ¬ (b*c = a*b+a*c ∨ a*c = a*b+b*c ∨ a*b = a*c+b*c) := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind
theorem core_six {n0 n1 n2 n3 n4 : ℕ} (l0 : n0 ≤ 2) (l1 : n1 ≤ 2) (l2 : n2 ≤ 2) (l3 : n3 ≤ 2) (l4 : n4 ≤ 2)
    (d0 : n0 = 2 → a*(k-c)+c*(b-k)=0 ∧ b*(k-c)+a*(b-k)=0) (e0 : 1 ≤ n0 → a*(k-c)+c*(b-k)=0 ∨ b*(k-c)+a*(b-k)=0)
    (d1 : n1 = 2 → b*(k-c)+c*(a-k)=0 ∧ a*(k-c)+b*(a-k)=0) (e1 : 1 ≤ n1 → b*(k-c)+c*(a-k)=0 ∨ a*(k-c)+b*(a-k)=0)
    (d2 : n2 = 2 → c*(k-b)+b*(a-k)=0 ∧ a*(k-b)+c*(a-k)=0) (e2 : 1 ≤ n2 → c*(k-b)+b*(a-k)=0 ∨ a*(k-b)+c*(a-k)=0)
    (d3 : n3 = 2 → a = b+c ∨ b = a+c ∨ c = a+b)
    (d4 : n4 = 2 → b*c = a*b+a*c ∨ a*c = a*b+b*c ∨ a*b = a*c+b*c) : n0+n1+n2+n3+n4 ≤ 6 := by
  by_contra! big
  have a1 : ¬ (n0 = 2 ∧ n1 = 2) := fun h =>
    one_a ha hb hc ab ac bc (d0 h.1).1 (d0 h.1).2 (d1 h.2).1 (d1 h.2).2
  have a2 : ¬ (n0 = 2 ∧ n2 = 2) := fun h =>
    one_a2 ha hb hc ab ac bc (d0 h.1).1 (d0 h.1).2 (d2 h.2).1 (d2 h.2).2
  have a3 : ¬ (n1 = 2 ∧ n2 = 2) := fun h =>
    one_a3 ha hb hc ab ac bc (d1 h.1).1 (d1 h.1).2 (d2 h.2).1 (d2 h.2).2
  have b1 : n0 = 2 → 1 ≤ n1 → 1 ≤ n2 → n3 ≠ 2 ∧ n4 ≠ 2 := fun h h1 h2 => by
    have := no_four ha hb hc ab ac bc
      ((one_b ha hb hc ab ac bc (d0 h).1 (d0 h).2 (e1 h1) (e2 h2)).elim .inl fun h => .inr (.inl h))
    exact ⟨fun h => this.1 (d3 h),fun h => this.2 (d4 h)⟩
  have b2 : n1 = 2 → 1 ≤ n0 → 1 ≤ n2 → n3 ≠ 2 ∧ n4 ≠ 2 := fun h h1 h2 => by
    have := no_four ha hb hc ab ac bc
      (.inr (.inr ((one_b2 ha hb hc ab ac bc (d1 h).1 (d1 h).2 (e0 h1) (e2 h2)).elim .inl fun h => .inr (.inl h))))
    exact ⟨fun h => this.1 (d3 h),fun h => this.2 (d4 h)⟩
  have b3 : n2 = 2 → 1 ≤ n0 → 1 ≤ n1 → n3 ≠ 2 ∧ n4 ≠ 2 := fun h h1 h2 => by
    have := no_four ha hb hc ab ac bc
      (.inr (.inr (.inr (.inr (one_b3 ha hb hc ab ac bc (d2 h).1 (d2 h).2 (e0 h1) (e1 h2))))))
    exact ⟨fun h => this.1 (d3 h),fun h => this.2 (d4 h)⟩
  have c1 : ¬ (n3 = 2 ∧ n4 = 2 ∧ 1 ≤ n0 ∧ 1 ≤ n1) := fun h =>
    one_c ha hb hc ab ac bc (d3 h.1) (d4 h.2.1) (e0 h.2.2.1) (e1 h.2.2.2)
  have c2 : ¬ (n3 = 2 ∧ n4 = 2 ∧ 1 ≤ n0 ∧ 1 ≤ n2) := fun h =>
    one_c2 ha hb hc ab ac bc (d3 h.1) (d4 h.2.1) (e0 h.2.2.1) (e2 h.2.2.2)
  have c3 : ¬ (n3 = 2 ∧ n4 = 2 ∧ 1 ≤ n1 ∧ 1 ≤ n2) := fun h =>
    one_c3 ha hb hc ab ac bc (d3 h.1) (d4 h.2.1) (e1 h.2.2.1) (e2 h.2.2.2)
  omega
theorem core_five {n0 n1 n2 n3 n4 : ℕ} (l0 : n0 ≤ 2) (l1 : n1 ≤ 2) (l2 : n2 ≤ 2) (l3 : n3 ≤ 2) (l4 : n4 ≤ 2)
    (d0 : n0 = 2 → a*(k-c)+c*(b-k)=0 ∧ b*(k-c)+a*(b-k)=0) (e0 : 1 ≤ n0 → a*(k-c)+c*(b-k)=0 ∨ b*(k-c)+a*(b-k)=0)
    (d1 : n1 = 2 → b*(k-c)+c*(a-k)=0 ∧ a*(k-c)+b*(a-k)=0) (e1 : 1 ≤ n1 → b*(k-c)+c*(a-k)=0 ∨ a*(k-c)+b*(a-k)=0)
    (d2 : n2 = 2 → c*(k-b)+b*(a-k)=0 ∧ a*(k-b)+c*(a-k)=0) (e2 : 1 ≤ n2 → c*(k-b)+b*(a-k)=0 ∨ a*(k-b)+c*(a-k)=0)
    (d3 : n3 = 2 → -k*(b-c)+a*(k-c)=0 ∧ -k*(b-c)+a*(b-k)=0) (e3 : 1 ≤ n3 → -k*(b-c)+a*(k-c)=0 ∨ -k*(b-c)+a*(b-k)=0)
    (d4 : n4 = 2 → a*(c-b)+b*(k-c)=0 ∧ a*(c-b)+c*(b-k)=0) (e4 : 1 ≤ n4 → a*(c-b)+b*(k-c)=0 ∨ a*(c-b)+c*(b-k)=0) :
    n0+n1+n2+n3+n4 ≤ 5 := by
  have a01 : ¬ (n0 = 2 ∧ n1 = 2) := by grind
  have a02 : ¬ (n0 = 2 ∧ n2 = 2) := by grind
  have a03 : ¬ (n0 = 2 ∧ n3 = 2) := by grind
  have a04 : ¬ (n0 = 2 ∧ n4 = 2) := by grind
  have a12 : ¬ (n1 = 2 ∧ n2 = 2) := by grind
  have a13 : ¬ (n1 = 2 ∧ n3 = 2) := by grind
  have a14 : ¬ (n1 = 2 ∧ n4 = 2) := by grind
  have a23 : ¬ (n2 = 2 ∧ n3 = 2) := by grind
  have a24 : ¬ (n2 = 2 ∧ n4 = 2) := by grind
  have a34 : ¬ (n3 = 2 ∧ n4 = 2) := by grind
  have b0 : ¬ (n0 = 2 ∧ 1 ≤ n1 ∧ 1 ≤ n3) := by grind
  have b1 : ¬ (n1 = 2 ∧ 1 ≤ n0 ∧ 1 ≤ n3) := by grind
  have b2 : ¬ (n2 = 2 ∧ 1 ≤ n0 ∧ 1 ≤ n3) := by grind
  have b3 : ¬ (n3 = 2 ∧ 1 ≤ n0 ∧ 1 ≤ n1) := by grind
  have b4 : ¬ (n4 = 2 ∧ 1 ≤ n0 ∧ 1 ≤ n1) := by grind
  clear d0 e0 d1 e1 d2 e2 d3 e3 d4 e4
  omega
end
end
theorem Pos.three {a b c : ℝ} {Y : Fin 5 → ℝ × ℝ × ℝ} (p : Pos a b c Y) (i : Fin 5) : ¬ (Hit a b c Y ⟨3*i,by omega⟩ ∧
    Hit a b c Y ⟨3*i+1,by omega⟩ ∧ Hit a b c Y ⟨3*i+2,by omega⟩) := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  rintro ⟨h1,h2,h3⟩
  have o := on i
  have f := off i
  fin_cases i <;> simp [Hit,side,jn,fm,dot,Fin.forall_fin_succ] at h1 h2 h3 o f <;> grind
def Spread (a b c : ℝ) (Y : Fin 5 → ℝ × ℝ × ℝ) : Prop :=
  dot (b-c,c-a,a-b) (cr (Y 0) (Y 1)) = 0 ∧ dot (b-c,c-a,a-b) (cr (Y 0) (Y 2)) = 0
noncomputable def nn (a b c : ℝ) (Y : Fin 5 → ℝ × ℝ × ℝ) (i : Fin 5) : ℕ := cnt (Hit a b c Y ⟨3*i,by omega⟩)
    (Hit a b c Y ⟨3*i+1,by omega⟩) (Hit a b c Y ⟨3*i+2,by omega⟩)
variable {a b c : ℝ} {Y : Fin 5 → ℝ × ℝ × ℝ}
def lin (a b c : ℝ) (p : ℝ × ℝ × ℝ) : Prop := a*p.1+b*p.2.1+c*p.2.2=0
theorem hits : (Hit a b c Y 0 ↔ lin a a c (Y 0)) ∧ (Hit a b c Y 1 ↔ lin a b a (Y 0)) ∧
    (Hit a b c Y 2 ↔ lin 0 (b-a) (c-a) (Y 0)) ∧ (Hit a b c Y 3 ↔ lin b b c (Y 1)) ∧
    (Hit a b c Y 4 ↔ lin a b b (Y 1)) ∧ (Hit a b c Y 5 ↔ lin (a-b) 0 (c-b) (Y 1)) ∧
    (Hit a b c Y 6 ↔ lin c b c (Y 2)) ∧ (Hit a b c Y 7 ↔ lin a c c (Y 2)) ∧
    (Hit a b c Y 8 ↔ lin (a-c) (b-c) 0 (Y 2)) ∧ (Hit a b c Y 9 ↔ lin 1 1 0 (Y 3)) ∧
    (Hit a b c Y 10 ↔ lin 1 0 1 (Y 3)) ∧ (Hit a b c Y 11 ↔ lin 0 1 1 (Y 3)) ∧
    (Hit a b c Y 12 ↔ lin a b 0 (Y 4)) ∧ (Hit a b c Y 13 ↔ lin a 0 c (Y 4)) ∧
    (Hit a b c Y 14 ↔ lin 0 b c (Y 4)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> exact Iff.rfl
theorem Pos.param (p : Pos a b c Y) (t : Spread a b c Y) : ∃ k : ℝ,
    (Hit a b c Y 0 → a*(k-c)+c*(b-k)=0) ∧ (Hit a b c Y 1 → b*(k-c)+a*(b-k)=0) ∧ ¬ Hit a b c Y 2 ∧
    (Hit a b c Y 3 → b*(k-c)+c*(a-k)=0) ∧ (Hit a b c Y 4 → a*(k-c)+b*(a-k)=0) ∧ ¬ Hit a b c Y 5 ∧
    (Hit a b c Y 6 → c*(k-b)+b*(a-k)=0) ∧ (Hit a b c Y 7 → a*(k-b)+c*(a-k)=0) ∧ ¬ Hit a b c Y 8 ∧
    k*((Y 0).2.1+(Y 0).2.2) = b*(Y 0).2.1+c*(Y 0).2.2 := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  have o0 := on 0; have o1 := on 1; have o2 := on 2
  have f0 := off 0; have f1 := off 1; have f2 := off 2
  simp [Spread,cr,fm,dot,Fin.forall_fin_succ] at t o0 o1 o2 f0 f1 f2
  refine ⟨(b*(Y 0).2.1+c*(Y 0).2.2)/((Y 0).2.1+(Y 0).2.2),?_⟩
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,-⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  simp only [lin]
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 on off
  generalize (Y 0).1 = x0 at *; generalize (Y 0).2.1 = y0 at *; generalize (Y 0).2.2 = z0 at *
  generalize (Y 1).1 = x1 at *; generalize (Y 1).2.1 = y1 at *; generalize (Y 1).2.2 = z1 at *
  generalize (Y 2).1 = x2 at *; generalize (Y 2).2.1 = y2 at *; generalize (Y 2).2.2 = z2 at *
  subst o0 o1 o2
  obtain ⟨-,-,-,s0⟩ := f0
  have e : (b*y0+c*z0)/(y0+z0)*(y0+z0) = b*y0+c*z0 := div_mul_cancel₀ _ (by simpa using s0)
  generalize (b*y0+c*z0)/(y0+z0) = k at *
  simp at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact e | skip
  all_goals grind
theorem dbl4 (p : Pos a b c Y) (h : (Hit a b c Y 9 ∧ Hit a b c Y 10) ∨ (Hit a b c Y 9 ∧ Hit a b c Y 11) ∨
    (Hit a b c Y 10 ∧ Hit a b c Y 11)) : a = b+c ∨ b = a+c ∨ c = a+b := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  have o := on 3
  have f := off 3
  simp [fm,dot,Fin.forall_fin_succ] at o f
  obtain ⟨-,-,-,-,-,-,-,-,-,h9,h10,h11,-⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [h9,h10,h11] at h
  simp only [lin] at h
  clear h9 h10 h11 on off
  generalize (Y 3).1 = x at *; generalize (Y 3).2.1 = y at *; generalize (Y 3).2.2 = z at *
  rcases h with h | h | h <;> grind
theorem dbl5 (p : Pos a b c Y) (h : (Hit a b c Y 12 ∧ Hit a b c Y 13) ∨ (Hit a b c Y 12 ∧ Hit a b c Y 14) ∨
    (Hit a b c Y 13 ∧ Hit a b c Y 14)) : b*c = a*b+a*c ∨ a*c = a*b+b*c ∨ a*b = a*c+b*c := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  have o := on 4
  have f := off 4
  simp [fm,dot,Fin.forall_fin_succ] at o f
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,h9,h10,h11⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [h9,h10,h11] at h
  simp only [lin] at h
  clear h9 h10 h11 on off
  generalize (Y 4).1 = x at *; generalize (Y 4).2.1 = y at *; generalize (Y 4).2.2 = z at *
  rcases h with h | h | h <;> grind
theorem Pos.le_six (p : Pos a b c Y) (t : Spread a b c Y) : ∑ i, nn a b c Y i ≤ 6 := by
  obtain ⟨k,h0,h1,h2,h3,h4,h5,h6,h7,h8,-⟩ := p.param t
  obtain ⟨l0,d0,e0⟩ := cnt_of (P := Hit a b c Y 0) (Q := Hit a b c Y 1) h2
  obtain ⟨l1,d1,e1⟩ := cnt_of (P := Hit a b c Y 3) (Q := Hit a b c Y 4) h5
  obtain ⟨l2,d2,e2⟩ := cnt_of (P := Hit a b c Y 6) (Q := Hit a b c Y 7) h8
  obtain ⟨l3,d3⟩ := cnt_two (p.three 3)
  obtain ⟨l4,d4⟩ := cnt_two (p.three 4)
  replace d3 := fun h => dbl4 p (d3 h)
  replace d4 := fun h => dbl5 p (d4 h)
  obtain ⟨ha,hb,hc,ab,ac,bc,-,-⟩ := p
  replace d0 := fun h => (d0 h).imp h0 h1
  replace d1 := fun h => (d1 h).imp h3 h4
  replace d2 := fun h => (d2 h).imp h6 h7
  replace e0 := fun h => (e0 h).imp h0 h1
  replace e1 := fun h => (e1 h).imp h3 h4
  replace e2 := fun h => (e2 h).imp h6 h7
  rw [Fin.sum_univ_five]
  change cnt (Hit a b c Y 0) (Hit a b c Y 1) (Hit a b c Y 2)+cnt (Hit a b c Y 3) (Hit a b c Y 4) (Hit a b c Y 5)+
    cnt (Hit a b c Y 6) (Hit a b c Y 7) (Hit a b c Y 8)+cnt (Hit a b c Y 9) (Hit a b c Y 10) (Hit a b c Y 11)+
    cnt (Hit a b c Y 12) (Hit a b c Y 13) (Hit a b c Y 14) ≤ 6
  change cnt (Hit a b c Y 9) (Hit a b c Y 10) (Hit a b c Y 11) ≤ 2 at l3
  change cnt (Hit a b c Y 12) (Hit a b c Y 13) (Hit a b c Y 14) ≤ 2 at l4
  change cnt (Hit a b c Y 9) (Hit a b c Y 10) (Hit a b c Y 11) = 2 → _ at d3
  change cnt (Hit a b c Y 12) (Hit a b c Y 13) (Hit a b c Y 14) = 2 → _ at d4
  exact core_six ha hb hc ab ac bc l0 l1 l2 l3 l4 d0 e0 d1 e1 d2 e2 d3 d4
def Again (Y : Fin 5 → ℝ × ℝ × ℝ) : Prop :=
  dot (1,0,0) (cr (Y 0) (Y 3)) = 0 ∧ dot (1,0,0) (cr (Y 0) (Y 4)) = 0
theorem Pos.param_again (p : Pos a b c Y) (t : Again Y) {k : ℝ}
    (hk : k*((Y 0).2.1+(Y 0).2.2) = b*(Y 0).2.1+c*(Y 0).2.2) :
    (Hit a b c Y 9 → -k*(b-c)+a*(k-c)=0) ∧ (Hit a b c Y 10 → -k*(b-c)+a*(b-k)=0) ∧ ¬ Hit a b c Y 11 ∧
    (Hit a b c Y 12 → a*(c-b)+b*(k-c)=0) ∧ (Hit a b c Y 13 → a*(c-b)+c*(b-k)=0) ∧ ¬ Hit a b c Y 14 := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  have o0 := on 0; have o1 := on 3; have o2 := on 4
  have f0 := off 0; have f1 := off 3; have f2 := off 4
  simp [Again,cr,fm,dot,Fin.forall_fin_succ] at t o0 o1 o2 f0 f1 f2
  obtain ⟨-,-,-,-,-,-,-,-,-,h0,h1,h2,h3,h4,h5⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [h0,h1,h2,h3,h4,h5]
  simp only [lin]
  clear h0 h1 h2 h3 h4 h5 on off
  generalize (Y 0).1 = x0 at *; generalize (Y 0).2.1 = y0 at *; generalize (Y 0).2.2 = z0 at *
  generalize (Y 3).1 = x1 at *; generalize (Y 3).2.1 = y1 at *; generalize (Y 3).2.2 = z1 at *
  generalize (Y 4).1 = x2 at *; generalize (Y 4).2.1 = y2 at *; generalize (Y 4).2.2 = z2 at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> grind
theorem Pos.le_five (p : Pos a b c Y) (t : Spread a b c Y) (t' : Again Y) : ∑ i, nn a b c Y i ≤ 5 := by
  obtain ⟨k,h0,h1,h2,h3,h4,h5,h6,h7,h8,hk⟩ := p.param t
  obtain ⟨g0,g1,g2,g3,g4,g5⟩ := p.param_again t' hk
  obtain ⟨l0,d0,e0⟩ := cnt_of (P := Hit a b c Y 0) (Q := Hit a b c Y 1) h2
  obtain ⟨l1,d1,e1⟩ := cnt_of (P := Hit a b c Y 3) (Q := Hit a b c Y 4) h5
  obtain ⟨l2,d2,e2⟩ := cnt_of (P := Hit a b c Y 6) (Q := Hit a b c Y 7) h8
  obtain ⟨l3,d3,e3⟩ := cnt_of (P := Hit a b c Y 9) (Q := Hit a b c Y 10) g2
  obtain ⟨l4,d4,e4⟩ := cnt_of (P := Hit a b c Y 12) (Q := Hit a b c Y 13) g5
  rw [Fin.sum_univ_five]
  exact core_five p.ha p.hb p.hc p.ab p.ac p.bc l0 l1 l2 l3 l4
    (fun h => (d0 h).imp h0 h1) (fun h => (e0 h).imp h0 h1) (fun h => (d1 h).imp h3 h4)
    (fun h => (e1 h).imp h3 h4) (fun h => (d2 h).imp h6 h7) (fun h => (e2 h).imp h6 h7)
    (fun h => (d3 h).imp g0 g1) (fun h => (e3 h).imp g0 g1) (fun h => (d4 h).imp g3 g4)
    (fun h => (e4 h).imp g3 g4)
theorem gold_rel (p : Pos a b c Y) (h9 : Hit a b c Y 9) (h10 : Hit a b c Y 10) : a = b+c := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  have o := on 3
  have f := off 3
  simp [fm,dot,Fin.forall_fin_succ] at o f
  obtain ⟨-,-,-,-,-,-,-,-,-,e9,e10,-⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [e9] at h9; rw [e10] at h10
  simp only [lin] at h9 h10
  clear e9 e10 on off
  generalize (Y 3).1 = x at *; generalize (Y 3).2.1 = y at *; generalize (Y 3).2.2 = z at *
  grind
theorem gold_last (p : Pos a b c Y) : (Hit a b c Y 12 → Hit a b c Y 13 → b*c = a*b+a*c) ∧
    (Hit a b c Y 12 → Hit a b c Y 14 → a*c = a*b+b*c) := by
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  have o := on 4
  have f := off 4
  simp [fm,dot,Fin.forall_fin_succ] at o f
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,e12,e13,e14⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [e12,e13,e14]
  simp only [lin]
  clear e12 e13 e14 on off
  generalize (Y 4).1 = x at *; generalize (Y 4).2.1 = y at *; generalize (Y 4).2.2 = z at *
  constructor <;> intro h h' <;> grind
theorem gold_scale (hb : b ≠ 0) (e : a = b+c) (g : a*c = a*b+b*c) : ∃ s : ℝ, s*s = 5 ∧
    ∀ j, ∃ t, t ≠ 0 ∧ jn (3+s) 2 (1+s) j = (t*(jn a b c j).1,t*(jn a b c j).2.1,t*(jn a b c j).2.2) := by
  subst e
  have h2 : (2:ℝ)/b ≠ 0 := div_ne_zero two_ne_zero hb
  refine ⟨2*c/b-1,by field_simp; linear_combination 4*g,fun j => ?_⟩
  fin_cases j
  all_goals first
    | (refine ⟨1,one_ne_zero,?_⟩; simp [jn]; done)
    | (refine ⟨2/b,h2,?_⟩; simp only [jn]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp <;> ring1)
theorem check_differ : ∀ i j : Fin 15, i ≠ j → cr (zj i) (zj j) ≠ 0 := by decide +kernel
theorem gold_apart {s : ℝ} (hs : s*s = 5) {i j : Fin 15} (ne : i ≠ j) :
    cr (jn (3+s) 2 (1+s) i) (jn (3+s) 2 (1+s) j) ≠ 0 := fun e => by
  rw [← emb_jn hs,← emb_jn hs,← mp_cr] at e
  exact check_differ i j ne (mp_zero (emb_inj hs) e)
theorem gold_ten (p : Pos a b c Y) (h9 : Hit a b c Y 9) (h10 : Hit a b c Y 10) (h12 : Hit a b c Y 12)
    (h14 : Hit a b c Y 14) (all : ∀ i, nn a b c Y i = 2) (i : Fin 5) : dot (Y i) (cr (Y 3) (Y 4)) = 0 := by
  have e := gold_rel p h9 h10
  have g := (gold_last p).2 h12 h14
  have n0 := (cnt_two (p.three 0)).2 (all 0)
  have n1 := (cnt_two (p.three 1)).2 (all 1)
  have n2 := (cnt_two (p.three 2)).2 (all 2)
  change (Hit a b c Y 0 ∧ Hit a b c Y 1) ∨ (Hit a b c Y 0 ∧ Hit a b c Y 2) ∨ (Hit a b c Y 1 ∧ Hit a b c Y 2) at n0
  change (Hit a b c Y 3 ∧ Hit a b c Y 4) ∨ (Hit a b c Y 3 ∧ Hit a b c Y 5) ∨ (Hit a b c Y 4 ∧ Hit a b c Y 5) at n1
  change (Hit a b c Y 6 ∧ Hit a b c Y 7) ∨ (Hit a b c Y 6 ∧ Hit a b c Y 8) ∨ (Hit a b c Y 7 ∧ Hit a b c Y 8) at n2
  obtain ⟨ha,hb,hc,ab,ac,bc,on,off⟩ := p
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,-,e12,-,e14⟩ := hits (a := a) (b := b) (c := c) (Y := Y)
  rw [e0,e1,e2] at n0; rw [e3,e4,e5] at n1; rw [e6,e7,e8] at n2
  rw [e9] at h9; rw [e10] at h10; rw [e12] at h12; rw [e14] at h14
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e12 e14
  simp only [lin] at *
  have o0 := on 0; have o1 := on 1; have o2 := on 2
  have f0 := off 0; have f1 := off 1; have f2 := off 2
  simp [fm,dot,Fin.forall_fin_succ] at o0 o1 o2 f0 f1 f2
  clear on off all
  have c1 : (Y 3).2.1 = -(Y 3).1 := by linarith
  have c2 : (Y 3).2.2 = -(Y 3).1 := by linarith
  have q1 : b*(Y 4).2.1 = -(a*(Y 4).1) := by linarith
  have q2 : c*(Y 4).2.2 = a*(Y 4).1 := by linarith
  fin_cases i
  · simp only [dot,cr]
    change (Y 0).1*_+(Y 0).2.1*_+(Y 0).2.2*_ = 0
    generalize (Y 0).1 = x at *; generalize (Y 0).2.1 = y at *; generalize (Y 0).2.2 = z at *
    rcases n0 with n0 | n0 | n0 <;> grind
  · simp only [dot,cr]
    change (Y 1).1*_+(Y 1).2.1*_+(Y 1).2.2*_ = 0
    generalize (Y 1).1 = x at *; generalize (Y 1).2.1 = y at *; generalize (Y 1).2.2 = z at *
    rcases n1 with n1 | n1 | n1 <;> grind
  · simp only [dot,cr]
    change (Y 2).1*_+(Y 2).2.1*_+(Y 2).2.2*_ = 0
    generalize (Y 2).1 = x at *; generalize (Y 2).2.1 = y at *; generalize (Y 2).2.2 = z at *
    rcases n2 with n2 | n2 | n2 <;> grind
  · change dot (Y 3) _ = 0; simp only [dot,cr]; ring
  · change dot (Y 4) _ = 0; simp only [dot,cr]; ring
end Golden
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Golden
open scoped Classical
namespace FiveRich
section
structure Penta (X O : Finset Point) (F : Fin 5 → Finset Point) : Prop where
  sub : O ⊆ X
  card : O.card = 15
  line : ∀ i, IsLine X (F i)
  five : ∀ i, (F i ∩ O).card = 5
  meet : ∀ i l : Fin 5, i ≠ l → (F i ∩ (F l ∩ O)).card = 1
def dg (F : Fin 5 → Finset Point) (p : Point) : ℕ := (univ.filter fun i => p ∈ F i).card
def inc (O : Finset Point) (F : Fin 5 → Finset Point) (M : Finset Point) : ℕ := ∑ p ∈ M ∩ O, dg F p
def twos (O : Finset Point) (F : Fin 5 → Finset Point) (M : Finset Point) : ℕ := ∑ p ∈ M ∩ O, (dg F p-1)
namespace Penta
variable {X O M : Finset Point} {F : Fin 5 → Finset Point} {p q : Point}
theorem count (F : Fin 5 → Finset Point) (B : Finset Point) : ∑ p ∈ B, dg F p = ∑ i, (F i ∩ B).card := by
  simp only [dg,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  exact congrArg _ (ext fun p => by simp [and_comm])
theorem nine (P : Penta X O F) (i : Fin 5) : ∑ p ∈ F i ∩ O, dg F p = 9 := by
  rw [count,← add_sum_erase _ _ (mem_univ i),sum_congr rfl fun l hl => P.meet l i (ne_of_mem_erase hl),
    inter_eq_right.mpr inter_subset_left,P.five]
  simp
theorem total (P : Penta X O F) : ∑ p ∈ O, dg F p = 25 := by
  rw [count,sum_congr rfl fun i _ => P.five i]; simp
theorem one_two (P : Penta X O F) (hp : p ∈ O) : dg F p = 1 ∨ dg F p = 2 := by
  have sq : ∑ p ∈ O, dg F p*dg F p = 45 := by
    have : ∀ p ∈ O, dg F p*dg F p = ∑ i, if p ∈ F i then dg F p else 0 := fun p _ => by
      rw [← sum_filter,sum_const,smul_eq_mul]; rfl
    rw [sum_congr rfl this,sum_comm,sum_congr rfl fun i _ => show _ = 9 from by
      rw [← sum_filter,← P.nine i]; refine sum_congr (ext fun q => ?_) fun _ _ => rfl
      simp [and_comm]]
    simp
  have z : ∑ p ∈ O, ((dg F p : ℤ)-1)*((dg F p : ℤ)-2) = 0 := by
    have e : ∀ p ∈ O, ((dg F p : ℤ)-1)*((dg F p : ℤ)-2) = ((dg F p*dg F p : ℕ) : ℤ)-3*(dg F p : ℕ)+2 :=
      fun p _ => by push_cast; ring
    rw [sum_congr rfl e,sum_add_distrib,sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,sq,P.total,
      sum_const,P.card]
    norm_num
  have := (sum_eq_zero_iff_of_nonneg fun p _ => by
    rcases Nat.lt_or_ge (dg F p) 2 with h | h
    · interval_cases dg F p <;> norm_num
    · have : (2:ℤ) ≤ dg F p := by exact_mod_cast h
      nlinarith).mp z p hp
  rcases mul_eq_zero.mp this with h | h <;> omega
theorem other (P : Penta X O F) (lM : IsLine X M) (no : ∀ i, M ≠ F i) (i : Fin 5) :
    (F i ∩ (M ∩ O)).card ≤ 1 :=
  (card_le_card (inter_subset_inter_left inter_subset_left)).trans ((P.line i).overlap lM (no i).symm)
theorem inc_le (P : Penta X O F) (lM : IsLine X M) (no : ∀ i, M ≠ F i) : inc O F M ≤ 5 := by
  rw [inc,count]
  exact (sum_le_sum fun i _ => P.other lM no i).trans (by simp)
theorem full (P : Penta X O F) (lM : IsLine X M) (no : ∀ i, M ≠ F i) (e : inc O F M = 5) (i : Fin 5) :
    ∃ p ∈ M ∩ O, p ∈ F i := by
  by_contra! n
  rw [inc,count] at e
  have : ∑ i, (F i ∩ (M ∩ O)).card < ∑ _ : Fin 5, 1 := sum_lt_sum (fun i _ => P.other lM no i)
    ⟨i,mem_univ _,by
      rw [Nat.lt_one_iff,card_eq_zero,eq_empty_iff_forall_notMem]
      exact fun p hp => n p (mem_inter.mp hp).2 (mem_inter.mp hp).1⟩
  simp at this
  omega
theorem short (e : inc O F M < 5) : ∃ i, ∀ p ∈ M ∩ O, p ∉ F i := by
  by_contra! n
  rw [inc,count] at e
  have : ∑ _ : Fin 5, 1 ≤ ∑ i, (F i ∩ (M ∩ O)).card := sum_le_sum fun i _ => by
    obtain ⟨p,hp,pi⟩ := n i
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨pi,hp⟩⟩
  simp at this
  omega
theorem size (P : Penta X O F) : inc O F M = (M ∩ O).card+twos O F M := by
  rw [card_eq_sum_ones,inc,twos,← sum_add_distrib]
  exact sum_congr rfl fun p hp => by rcases P.one_two (mem_inter.mp hp).2 with h | h <;> omega
theorem twos_le (P : Penta X O F) : twos O F M ≤ (M ∩ O).card := by
  rw [card_eq_sum_ones,twos]
  exact sum_le_sum fun p hp => by rcases P.one_two (mem_inter.mp hp).2 with h | h <;> omega
theorem star (P : Penta X O F) (hp : p ∈ O) (two : dg F p = 2) {W : Finset (Finset Point)}
    (hW : ∀ M ∈ W, IsLine X M ∧ (∀ i, M ≠ F i) ∧ p ∈ M) : ∑ M ∈ W, (inc O F M-2) ≤ 9 := by
  obtain ⟨i,l,ne,eq⟩ := card_eq_two.mp two
  have pi : p ∈ F i := (mem_filter.mp (show i ∈ univ.filter (p ∈ F ·) by rw [eq]; simp)).2
  have pl : p ∈ F l := (mem_filter.mp (show l ∈ univ.filter (p ∈ F ·) by rw [eq]; simp)).2
  have e : ∀ M ∈ W, inc O F M-2 = ∑ q ∈ (M ∩ O).erase p, dg F q := fun M hM => by
    rw [inc,← add_sum_erase _ _ (mem_inter.mpr ⟨(hW M hM).2.2,hp⟩),two]; omega
  rw [sum_congr rfl e,← sum_biUnion fun M hM N hN mn => disjoint_left.mpr fun z a b => by
    simp only [mem_erase,mem_inter] at a b
    exact a.1 ((hW M hM).1.meet_once (hW N hN).1 mn a.2.1 b.2.1 (hW M hM).2.2 (hW N hN).2.2)]
  have u := sum_union_inter (s₁ := F i ∩ O) (s₂ := F l ∩ O) (f := dg F)
  have one : F i ∩ O ∩ (F l ∩ O) = {p} := by
    rw [show F i ∩ O ∩ (F l ∩ O) = F i ∩ (F l ∩ O) by ext; simp]
    exact (eq_of_subset_of_card_le (by simp [pi,pl,hp]) (by rw [P.meet i l ne]; simp)).symm
  rw [P.nine,P.nine,one,sum_singleton,two] at u
  have s := sum_sdiff (f := dg F) (union_subset inter_subset_right inter_subset_right : F i ∩ O ∪ F l ∩ O ⊆ O)
  rw [P.total] at s
  refine (sum_le_sum_of_subset fun z hz => ?_).trans (show ∑ q ∈ O \ (F i ∩ O ∪ F l ∩ O), dg F q ≤ 9 by omega)
  obtain ⟨M,hM,hz⟩ := mem_biUnion.mp hz
  obtain ⟨zp,hz⟩ := mem_erase.mp hz
  obtain ⟨zM,zO⟩ := mem_inter.mp hz
  obtain ⟨lM,no,pM⟩ := hW M hM
  refine mem_sdiff.mpr ⟨zO,fun e => ?_⟩
  rcases mem_union.mp e with e | e
  · exact zp (lM.meet_once (P.line i) (no i) zM (mem_inter.mp e).1 pM pi)
  · exact zp (lM.meet_once (P.line l) (no l) zM (mem_inter.mp e).1 pM pl)
theorem ten (P : Penta X O F) : ∑ p ∈ O, (dg F p-1) = 10 := by
  have := P.total
  have e : ∑ p ∈ O, dg F p = ∑ p ∈ O, 1+∑ p ∈ O, (dg F p-1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => by rcases P.one_two hp with h | h <;> omega
  rw [← card_eq_sum_ones,P.card] at e
  omega
theorem ninety (P : Penta X O F) {W : Finset (Finset Point)}
    (hW : ∀ M ∈ W, IsLine X M ∧ ∀ i, M ≠ F i) : ∑ M ∈ W, twos O F M*(inc O F M-2) ≤ 90 := by
  have e : ∀ M ∈ W, twos O F M*(inc O F M-2) = ∑ p ∈ O, if p ∈ M then (dg F p-1)*(inc O F M-2) else 0 :=
    fun M _ => by rw [twos,sum_mul,← sum_filter]; refine sum_congr (ext fun q => ?_) fun _ _ => rfl; simp [and_comm]
  rw [sum_congr rfl e,sum_comm,show 90 = ∑ p ∈ O, (dg F p-1)*9 by rw [← sum_mul,P.ten]; rfl]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter,← mul_sum]
  rcases P.one_two hp with h | h
  · simp [h]
  · exact Nat.mul_le_mul_left _ (P.star hp h fun M hM =>
      have a := mem_filter.mp hM; ⟨(hW M a.1).1,(hW M a.1).2,a.2⟩)
theorem out (P : Penta X O F) (hp : p ∈ O) {i l m : Fin 5} (pi : p ∈ F i) (pl : p ∈ F l) (il : i ≠ l)
    (mi : m ≠ i) (ml : m ≠ l) : p ∉ F m := fun pm => by
  have : 2 < dg F p := two_lt_card.mpr ⟨i,by simp [pi],l,by simp [pl],m,by simp [pm],il,mi.symm,ml.symm⟩
  rcases P.one_two hp with h | h <;> omega
theorem cross (P : Penta X O F) {i l : Fin 5} (ne : i ≠ l) : ∃ p ∈ O, p ∈ F i ∧ p ∈ F l := by
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [P.meet i l ne]; decide)
  simp only [mem_inter] at hp
  exact ⟨p,hp.2.2,hp.1,hp.2.1⟩
end Penta
end
section
structure Frame (X : Finset Point) (F : Fin 5 → Finset Point) (a b c : ℝ) (κ : Point → ℝ × ℝ × ℝ) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  mem : ∀ i, ∀ p ∈ X, dot (fm a b c i) (κ p) = 0 ↔ p ∈ F i
  line : ∀ M, IsLine X M → ∃ α : ℝ × ℝ × ℝ, α ≠ 0 ∧ ∀ p ∈ X, dot α (κ p) = 0 ↔ p ∈ M
  nz : ∀ p, κ p ≠ 0
  sep : ∀ p q, cr (κ p) (κ q) = 0 → p = q
variable {X O M : Finset Point} {F : Fin 5 → Finset Point} {p q : Point}
theorem Penta.frame (P : Penta X O F) : ∃ a b c κ, Frame X F a b c κ := by
  choose u gu eu using P.line
  have mem {w : Equation} {L : Finset Point} (e : L = lineSet X w) {p : Point} (hp : p ∈ X) :
      ev w p = 0 ↔ p ∈ L := by
    have : p ∈ lineSet X w ↔ through w p := mem_filter.trans (and_iff_right hp)
    rw [e]; exact this.symm
  have at_ {i l : Fin 5} (ne : i ≠ l) : ∃ p, ev (u i) p = 0 ∧ ev (u l) p = 0 ∧
      ∀ m, m ≠ i → m ≠ l → ev (u m) p ≠ 0 := by
    obtain ⟨p,hp,pi,pl⟩ := P.cross ne
    exact ⟨p,(mem (eu i) (P.sub hp)).mpr pi,(mem (eu l) (P.sub hp)).mpr pl,fun m mi ml e =>
      P.out hp pi pl ne mi ml ((mem (eu m) (P.sub hp)).mp e)⟩
  obtain ⟨v,v1,v2,vn⟩ := at_ (show (1 : Fin 5) ≠ 2 by decide)
  obtain ⟨w,w0,w2,wn⟩ := at_ (show (0 : Fin 5) ≠ 2 by decide)
  obtain ⟨z,z0,z1,zn⟩ := at_ (show (0 : Fin 5) ≠ 1 by decide)
  obtain ⟨a3,a32,a33,a3n⟩ := at_ (show (2 : Fin 5) ≠ 3 by decide)
  obtain ⟨b3,b31,b33,b3n⟩ := at_ (show (1 : Fin 5) ≠ 3 by decide)
  obtain ⟨c3,c30,c33,c3n⟩ := at_ (show (0 : Fin 5) ≠ 3 by decide)
  have v0 := vn 0 (by decide) (by decide)
  have w1 := wn 1 (by decide) (by decide)
  have z2 := zn 2 (by decide) (by decide)
  have dn : det3 (u 0) (u 1) (u 2) ≠ 0 := fun e => by
    obtain ⟨r,s,t,no,eq⟩ := det_dep e
    have e1 := eq v; have e2 := eq w; have e3 := eq z
    rw [v1,v2] at e1; rw [w0,w2] at e2; rw [z0,z1] at e3
    simp [v0,w1,z2] at e1 e2 e3
    simp [e1,e2,e3] at no
  let A (w : Equation) : ℝ × ℝ × ℝ := (det3 w (u 1) (u 2)/det3 (u 0) (u 1) (u 2),
    det3 (u 0) w (u 2)/det3 (u 0) (u 1) (u 2),det3 (u 0) (u 1) w/det3 (u 0) (u 1) (u 2))
  have hA (w : Equation) (p : Point) : ev w p = (A w).1*ev (u 0) p+(A w).2.1*ev (u 1) p+(A w).2.2*ev (u 2) p := by
    simp only [A]; field_simp; simp only [det3,ev]; ring
  have co {i : Fin 5} (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
      (A (u i)).1 ≠ 0 ∧ (A (u i)).2.1 ≠ 0 ∧ (A (u i)).2.2 ≠ 0 := by
    refine ⟨fun e => vn i h1 h2 ?_,fun e => wn i h0 h2 ?_,fun e => zn i h0 h1 ?_⟩
    · rw [hA,e,v1,v2]; ring
    · rw [hA,e,w0,w2]; ring
    · rw [hA,e,z0,z1]; ring
  obtain ⟨g1,g2,g3⟩ := co (i := 4) (by decide) (by decide) (by decide)
  obtain ⟨h1,h2,h3⟩ := co (i := 3) (by decide) (by decide) (by decide)
  have h4 := hA (u 4)
  have h5 := hA (u 3)
  generalize A (u 4) = g at *
  generalize A (u 3) = f at *
  let κ (p : Point) : ℝ × ℝ × ℝ := (g.1*ev (u 0) p,g.2.1*ev (u 1) p,g.2.2*ev (u 2) p)
  let E (w : Equation) : ℝ × ℝ × ℝ := ((A w).1/g.1,(A w).2.1/g.2.1,(A w).2.2/g.2.2)
  have hE (w : Equation) (p : Point) : ev w p = dot (E w) (κ p) := by
    rw [hA]; simp only [E,κ,dot]; field_simp
  have one (p : Point) : dot (E (0,0,1)) (κ p) = 1 := by rw [← hE]; simp [ev]
  have nz (p : Point) : κ p ≠ 0 := fun e => by
    have := one p
    rw [e] at this
    simp [dot] at this
  refine ⟨f.1/g.1,f.2.1/g.2.1,f.2.2/g.2.2,κ,div_ne_zero h1 g1,div_ne_zero h2 g2,div_ne_zero h3 g3,?_,?_,?_,?_,?_,nz,?_⟩
  · intro e
    refine a3n 4 (by decide) (by decide) ?_
    have k := h5 a3
    rw [a33,a32] at k
    rw [h4,a32]
    grind
  · intro e
    refine b3n 4 (by decide) (by decide) ?_
    have k := h5 b3
    rw [b33,b31] at k
    rw [h4,b31]
    grind
  · intro e
    refine c3n 4 (by decide) (by decide) ?_
    have k := h5 c3
    rw [c33,c30] at k
    rw [h4,c30]
    grind
  · intro i p hp
    rw [← mem (eu i) hp]
    fin_cases i
    · simp [fm,dot,κ,g1]
    · simp [fm,dot,κ,g2]
    · simp [fm,dot,κ,g3]
    · simp only [fm,dot,κ]
      change _ ↔ ev (u 3) p = 0
      rw [h5]
      refine iff_of_eq (congrArg (· = 0) ?_)
      change f.1/g.1*(g.1*ev (u 0) p)+f.2.1/g.2.1*(g.2.1*ev (u 1) p)+f.2.2/g.2.2*(g.2.2*ev (u 2) p) = _
      field_simp
    · simp only [fm,dot,κ]
      change _ ↔ ev (u 4) p = 0
      rw [h4]
      refine iff_of_eq (congrArg (· = 0) ?_)
      change 1*(g.1*ev (u 0) p)+1*(g.2.1*ev (u 1) p)+1*(g.2.2*ev (u 2) p) = _
      ring
  · rintro M ⟨w,gw,ew⟩
    refine ⟨E w,fun e => ?_,fun p hp => by rw [← hE,mem ew hp]⟩
    have z (p : Point) : ev w p = 0 := by rw [hE,e]; simp [dot]
    have z0 := z (0,0); have z1 := z (1,0); have z2 := z (0,1)
    simp [ev] at z0 z1 z2
    simp [proper] at gw
    grind
  · intro p q e
    obtain ⟨t,ht⟩ := cr_zero e (nz q)
    have s (w : Equation) : ev w p = t*ev w q := by
      rw [hE,hE,ht]; simp only [dot]; ring
    have t1 := s (0,0,1); have t2 := s (1,0,0); have t3 := s (0,1,0)
    simp [ev] at t1 t2 t3
    rw [← t1] at t2 t3
    exact Prod.ext (by simpa using t2) (by simpa using t3)
end
section
def Lone (F : Fin 5 → Finset Point) (i : Fin 5) (r : Point) : Prop := r ∈ F i ∧ ∀ l, l ≠ i → r ∉ F l
def Tri (X O : Finset Point) (F : Fin 5 → Finset Point) (i l i' l' m : Fin 5) : Prop :=
  ∃ M, IsLine X M ∧ (∃ p ∈ M, p ∈ O ∧ p ∈ F i ∧ p ∈ F l) ∧ (∃ q ∈ M, q ∈ O ∧ q ∈ F i' ∧ q ∈ F l') ∧
    ∃ r ∈ M, r ∈ O ∧ Lone F m r
def Fan (X O : Finset Point) (F : Fin 5 → Finset Point) (A B : Fin 5) (M : Finset Point) : Prop :=
  IsLine X M ∧ (∃ p ∈ M, p ∈ O ∧ p ∈ F A ∧ p ∈ F B) ∧ ∀ m, m ≠ A → m ≠ B → ∃ r ∈ M, r ∈ O ∧ Lone F m r
variable {X O M : Finset Point} {F : Fin 5 → Finset Point} {p q r : Point} {a b c : ℝ} {κ : Point → ℝ × ℝ × ℝ}
theorem line_through (hp : p ∈ X) (hq : q ∈ X) (ne : p ≠ q) : ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M := by
  refine ⟨lineSet X (p.2-q.2,q.1-p.1,p.1*q.2-p.2*q.1),⟨_,?_,rfl⟩,mem_filter.mpr ⟨hp,?_⟩,mem_filter.mpr ⟨hq,?_⟩⟩
  · by_contra n
    simp only [proper,not_or,not_not] at n
    exact ne (Prod.ext (by linarith [n.2]) (by linarith [n.1]))
  · simp only [through]; ring
  · simp only [through]; ring
theorem jn_perp {x : ℝ × ℝ × ℝ} (j : Fin 15) (h : (dot (fm a b c (tab j).1.1) x = 0 ∧ dot (fm a b c (tab j).1.2) x = 0) ∨
    (dot (fm a b c (tab j).2.1) x = 0 ∧ dot (fm a b c (tab j).2.2) x = 0)) : dot (jn a b c j) x = 0 := by
  fin_cases j <;> rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [fm,dot,jn,tab] at h h' ⊢ <;> grind
theorem jn_ne (fr : Frame X F a b c κ) (j : Fin 15) : jn a b c j ≠ 0 := by
  have := fr.ha; have := fr.hb; have := fr.ab; have := sub_ne_zero.mpr fr.ab.symm; have := sub_ne_zero.mpr fr.ac
  have := sub_ne_zero.mpr fr.ab
  fin_cases j <;> simp [jn] <;> grind
theorem tab_ne : ∀ j, (tab j).1.1 ≠ (tab j).1.2 ∧ (tab j).2.1 ≠ (tab j).2.2 ∧ (tab j).2.1 ≠ (tab j).1.1 ∧
    (tab j).2.1 ≠ (tab j).1.2 ∧ (tab j).2.2 ≠ (tab j).1.1 ∧ (tab j).2.2 ≠ (tab j).1.2 := by decide
structure Join (X O : Finset Point) (F : Fin 5 → Finset Point) (a b c : ℝ) (κ : Point → ℝ × ℝ × ℝ) (j : Fin 15)
    (M : Finset Point) : Prop where
  line : IsLine X M
  one : ∃ p ∈ M, p ∈ O ∧ p ∈ F (tab j).1.1 ∧ p ∈ F (tab j).1.2
  two : ∃ q ∈ M, q ∈ O ∧ q ∈ F (tab j).2.1 ∧ q ∈ F (tab j).2.2
  mem : ∀ x ∈ X, x ∈ M ↔ dot (jn a b c j) (κ x) = 0
theorem Penta.join (P : Penta X O F) (fr : Frame X F a b c κ) (j : Fin 15) : ∃ M, Join X O F a b c κ j M := by
  obtain ⟨n1,n2,n3,n4,-,-⟩ := tab_ne j
  obtain ⟨p,hp,p1,p2⟩ := P.cross n1
  obtain ⟨q,hq,q1,q2⟩ := P.cross n2
  have ne : p ≠ q := fun e => P.out hp p1 p2 n1 n3 n4 (e ▸ q1)
  obtain ⟨M,lM,pM,qM⟩ := line_through (P.sub hp) (P.sub hq) ne
  obtain ⟨α,nα,hα⟩ := fr.line M lM
  have w0 : cr (κ p) (κ q) ≠ 0 := fun e => ne (fr.sep p q e)
  have at_ (i) {x} (hx : x ∈ O) := fr.mem i x (P.sub hx)
  obtain ⟨t,ht⟩ := cr_zero (cr_cr (jn_perp (a := a) (b := b) (c := c) j (.inl ⟨(at_ _ hp).mpr p1,(at_ _ hp).mpr p2⟩))
    (jn_perp j (.inr ⟨(at_ _ hq).mpr q1,(at_ _ hq).mpr q2⟩))) w0
  obtain ⟨s,hs⟩ := cr_zero (cr_cr ((hα p (P.sub hp)).mpr pM) ((hα q (P.sub hq)).mpr qM)) w0
  have t0 : t ≠ 0 := fun e => jn_ne fr j (by rw [ht,e]; simp)
  have s0 : s ≠ 0 := fun e => nα (by rw [hs,e]; simp)
  refine ⟨M,lM,⟨p,pM,hp,p1,p2⟩,⟨q,qM,hq,q1,q2⟩,fun x hx => ?_⟩
  rw [← hα x hx,hs,ht,dot_comm,dot_comm _ (κ x),dot_smul,dot_smul]
  simp [t0,s0]
theorem Join.eq (P : Penta X O F) {j : Fin 15} {N : Finset Point} (J : Join X O F a b c κ j M) (lN : IsLine X N)
    (h1 : ∃ p ∈ N, p ∈ O ∧ p ∈ F (tab j).1.1 ∧ p ∈ F (tab j).1.2)
    (h2 : ∃ q ∈ N, q ∈ O ∧ q ∈ F (tab j).2.1 ∧ q ∈ F (tab j).2.2) : N = M := by
  obtain ⟨n1,n2,n3,n4,-,-⟩ := tab_ne j
  obtain ⟨p,pN,hp,p1,p2⟩ := h1
  obtain ⟨q,qN,hq,q1,q2⟩ := h2
  obtain ⟨p',pM,hp',p1',p2'⟩ := J.one
  obtain ⟨q',qM,hq',q1',q2'⟩ := J.two
  have uni {i l : Fin 5} (ne : i ≠ l) {x y : Point} (hx : x ∈ O) (hy : y ∈ O) (x1 : x ∈ F i) (x2 : x ∈ F l)
      (y1 : y ∈ F i) (y2 : y ∈ F l) : x = y :=
    card_le_one.mp (P.meet i l ne).le x (by simp [*]) y (by simp [*])
  obtain rfl := uni n1 hp hp' p1 p2 p1' p2'
  obtain rfl := uni n2 hq hq' q1 q2 q1' q2'
  by_contra ne
  obtain rfl := lN.meet_once J.line ne pN pM qN qM
  exact P.out hp p1 p2 n1 n3 n4 q1
namespace Penta
theorem lone (P : Penta X O F) (i : Fin 5) : ∃ r ∈ O, Lone F i r := by
  by_contra! no
  have n9 := P.nine i
  have two : ∀ p ∈ F i ∩ O, 2 ≤ dg F p := fun p hp => by
    obtain ⟨pi,hp⟩ := mem_inter.mp hp
    by_contra lt
    refine no p hp ⟨pi,fun l li pl => lt ?_⟩
    exact Nat.succ_le_of_lt (one_lt_card.mpr ⟨i,by simp [pi],l,by simp [pl],li.symm⟩)
  have : (F i ∩ O).card • 2 ≤ ∑ p ∈ F i ∩ O, dg F p := card_nsmul_le_sum _ _ _ two
  rw [P.five i,smul_eq_mul] at this
  omega
theorem lone_dg {i : Fin 5} (h : Lone F i r) : dg F r = 1 :=
  card_eq_one.mpr ⟨i,ext fun l => by
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun e => by_contra fun ne => h.2 l ne e,fun e => e ▸ h.1⟩⟩
theorem lone_eq (P : Penta X O F) {i : Fin 5} (hr : r ∈ O) (hq : q ∈ O) (r1 : Lone F i r) (q1 : Lone F i q) : r = q := by
  by_contra ne
  have mr : r ∈ F i ∩ O := mem_inter.mpr ⟨r1.1,hr⟩
  have mq : q ∈ (F i ∩ O).erase r := mem_erase.mpr ⟨Ne.symm ne,mem_inter.mpr ⟨q1.1,hq⟩⟩
  have n9 := P.nine i
  rw [← add_sum_erase _ _ mr,← add_sum_erase _ _ mq,lone_dg r1,lone_dg q1] at n9
  have le : ∑ p ∈ ((F i ∩ O).erase r).erase q, dg F p ≤ _ := sum_le_card_nsmul _ _ 2 fun p hp => by
    rcases P.one_two (mem_inter.mp (mem_erase.mp (mem_erase.mp hp).2).2).2 with h | h <;> omega
  rw [card_erase_of_mem mq,card_erase_of_mem mr,P.five i] at le
  rw [smul_eq_mul] at le
  omega
end Penta
structure Lones (O : Finset Point) (F : Fin 5 → Finset Point) (s : Fin 5 → Point) : Prop where
  mem : ∀ i, s i ∈ O
  lone : ∀ i, Lone F i (s i)
theorem Frame.pos (P : Penta X O F) (fr : Frame X F a b c κ) {s : Fin 5 → Point} (hs : Lones O F s) :
    Pos a b c (κ ∘ s) :=
  ⟨fr.ha,fr.hb,fr.hc,fr.ab,fr.ac,fr.bc,fun i => (fr.mem i _ (P.sub (hs.mem i))).mpr (hs.lone i).1,
    fun i l ne e => (hs.lone i).2 l ne ((fr.mem l _ (P.sub (hs.mem i))).mp e)⟩
theorem hit_iff (P : Penta X O F) (fr : Frame X F a b c κ) {s : Fin 5 → Point} (hs : Lones O F s) (j : Fin 15) :
    Hit a b c (κ ∘ s) j ↔ Tri X O F (tab j).1.1 (tab j).1.2 (tab j).2.1 (tab j).2.2 (side j) := by
  obtain ⟨M,J⟩ := P.join fr j
  constructor
  · intro h
    exact ⟨M,J.line,J.one,J.two,s (side j),(J.mem _ (P.sub (hs.mem _))).mpr h,hs.mem _,hs.lone _⟩
  · rintro ⟨N,lN,h1,h2,r,rN,hr,lr⟩
    obtain rfl := J.eq P lN h1 h2
    obtain rfl := P.lone_eq hr (hs.mem _) lr (hs.lone _)
    exact (J.mem _ (P.sub hr)).mp rN
end
section
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K L M : Finset Point} {F : Fin 5 → Finset Point} {x : Point}
theorem Penta.of (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (inj : Function.Injective F) (rich : ∀ i, Rich X D (F i)) : Penta X (rest4 X D) F := by
  refine ⟨sdiff_subset,(d.gc4 h).1,fun i => (rich i).1,fun i => (rich i).inter,fun i l ne => ?_⟩
  obtain ⟨p,pi,pl⟩ := d.rich_meet h cap (rich i) (rich l) (inj.ne ne)
  refine le_antisymm ((card_le_card (inter_subset_inter_left inter_subset_left)).trans
    ((rich i).1.overlap (rich l).1 (inj.ne ne))) (card_pos.mpr ⟨p,?_⟩)
  exact mem_inter.mpr ⟨pi,mem_inter.mpr ⟨pl,d.rich_mem h cap (rich i) pi⟩⟩
def others (X : Finset Point) (F : Fin 5 → Finset Point) : Finset (Finset Point) :=
  X.powerset.filter fun M => IsLine X M ∧ ∀ i, M ≠ F i
theorem mem_others : M ∈ others X F ↔ IsLine X M ∧ ∀ i, M ≠ F i :=
  mem_filter.trans ⟨fun e => e.2,fun e => ⟨mem_powerset.mpr e.1.sub,e⟩⟩
def gain (O : Finset Point) (F : Fin 5 → Finset Point) (S : Point → Finset (Finset Point)) (K M : Finset Point) : ℤ :=
  usage S K M*(2*twos O F M+inc O F M-4)-(twos O F M*(inc O F M-2) : ℕ)
structure Ctx (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point))
    (F : Fin 5 → Finset Point) : Prop where
  d : SevenTriple X D
  h : IsGC 7 X
  cap : Capped X 7
  cov : ∀ x ∈ X, IsCover X x (S x)
  inj : Function.Injective F
  rich : ∀ i, Rich X D (F i)
namespace Ctx
theorem pen (C : Ctx X D S F) : Penta X (rest4 X D) F := Penta.of C.d C.h C.cap C.inj C.rich
theorem perm (C : Ctx X D S F) (σ : Equiv.Perm (Fin 5)) : Ctx X D S (F ∘ σ) :=
  ⟨C.d,C.h,C.cap,C.cov,C.inj.comp σ.injective,fun _ => C.rich _⟩
theorem used (C : Ctx X D S F) (hK : K ∈ D) (hx : x ∈ K) (mx : M ∈ S x) : M ∈ others X F :=
  mem_others.mpr ⟨(C.cov x ((C.d.seven K hK).1.sub hx)).2.1 M mx,fun i e =>
    C.d.rich_unused C.h C.cap C.cov hK hx (C.rich i) (e ▸ mx)⟩
theorem swap (C : Ctx X D S F) (hK : K ∈ D) (f : Finset Point → ℤ) :
    ∑ x ∈ K, ∑ M ∈ S x, f M = ∑ M ∈ others X F, usage S K M*f M := by
  rw [sum_comm' (t' := others X F) (s' := fun M => K.filter (M ∈ S ·)) fun x M => by
    simp only [mem_filter]; exact ⟨fun e => ⟨e,C.used hK e.1 e.2⟩,fun e => e.1⟩]
  simp [usage]
theorem weight (P : Penta X (rest4 X D) F) : ∑ p ∈ rest4 X D, (2*(dg F p-1)+dg F p) = 45 := by
  rw [sum_add_distrib,← mul_sum,P.ten,P.total]; rfl
theorem total (C : Ctx X D S F) (hK : K ∈ D) : 29 ≤ ∑ M ∈ others X F, gain (rest4 X D) F S K M := by
  have P := C.pen
  have KX := (C.d.seven K hK).1.sub
  have uses : ∑ M ∈ others X F, (usage S K M : ℤ)*1 = 49 := by
    rw [← C.swap hK,sum_congr rfl fun x hx => show _ = (7:ℤ) by simp [(C.cov x (KX hx)).1],sum_const,
      (C.d.seven K hK).2]
    norm_num
  have hits : 315 ≤ ∑ M ∈ others X F, (usage S K M : ℤ)*(2*twos (rest4 X D) F M+inc (rest4 X D) F M : ℕ) := by
    rw [← C.swap hK,show (315:ℤ) = ∑ x ∈ K, 45 by rw [sum_const,(C.d.seven K hK).2]; norm_num]
    refine sum_le_sum fun x hx => ?_
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr (show 45 ≤ _ from ?_)
    rw [← weight P]
    have e : ∀ M ∈ S x, 2*twos (rest4 X D) F M+inc (rest4 X D) F M =
        ∑ p ∈ rest4 X D, if p ∈ M then 2*(dg F p-1)+dg F p else 0 := fun M _ => by
      rw [twos,inc,mul_sum,← sum_add_distrib,← sum_filter]
      exact sum_congr (ext fun q => by simp [and_comm]) fun _ _ => rfl
    rw [sum_congr rfl e,sum_comm]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨pX,off⟩ := mem_sdiff.mp hp
    have : p ∈ (S x).biUnion id := by
      rw [(C.cov x (KX hx)).2.2]
      exact mem_erase.mpr ⟨fun e => off (e ▸ mem_biUnion.mpr ⟨K,hK,hx⟩),pX⟩
    obtain ⟨M,hM,pM⟩ := mem_biUnion.mp this
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hM)
    rw [if_pos (show p ∈ M from pM)]
  have ninety := P.ninety (W := others X F) fun M hM => mem_others.mp hM
  have : ∑ M ∈ others X F, gain (rest4 X D) F S K M =
      ∑ M ∈ others X F, (usage S K M : ℤ)*(2*twos (rest4 X D) F M+inc (rest4 X D) F M : ℕ)
      -4*∑ M ∈ others X F, (usage S K M : ℤ)*1-(∑ M ∈ others X F, twos (rest4 X D) F M*(inc (rest4 X D) F M-2) : ℕ) := by
    rw [Nat.cast_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun M _ => ?_
    rw [gain]; push_cast; ring
  rw [this,uses]
  have : ((∑ M ∈ others X F, twos (rest4 X D) F M*(inc (rest4 X D) F M-2) : ℕ) : ℤ) ≤ 90 := by exact_mod_cast ninety
  linarith
theorem bounds (C : Ctx X D S F) (hK : K ∈ D) (hM : M ∈ others X F) :
    2*twos (rest4 X D) F M ≤ inc (rest4 X D) F M ∧ inc (rest4 X D) F M ≤ 5 ∧
    (inc (rest4 X D) F M < 5 → usage S K M ≤ 1) ∧ (1 ≤ twos (rest4 X D) F M → usage S K M ≤ 2) ∧
    (inc (rest4 X D) F M = 5 → twos (rest4 X D) F M = 0 → usage S K M = 0) := by
  have P := C.pen
  obtain ⟨lM,no⟩ := mem_others.mp hM
  have sz := P.size (M := M)
  have tw := P.twos_le (M := M)
  refine ⟨by omega,P.inc_le lM no,fun lt => ?_,fun pos => ?_,fun e z => ?_⟩
  · obtain ⟨i,hi⟩ := Penta.short lt
    exact C.d.unfull_once C.h C.cap C.cov hK (C.rich i) (disjoint_left.mpr fun p pM pF =>
      hi p (mem_inter.mpr ⟨pM,mem_sdiff.mpr ⟨lM.sub pM,(mem_sdiff.mp pF).2⟩⟩) (mem_sdiff.mp pF).1)
  · obtain ⟨p,hp,ne⟩ : ∃ p ∈ M ∩ rest4 X D, dg F p-1 ≠ 0 := by
      by_contra! all
      rw [twos,sum_eq_zero all] at pos
      omega
    obtain ⟨i,hi,l,hl,il⟩ := one_lt_card.mp (show 1 < (univ.filter (p ∈ F ·)).card by change 1 < dg F p; omega)
    exact C.d.vertex_most_two C.h C.cap C.cov hK (C.rich i) (C.rich l) (C.inj.ne il) (mem_filter.mp hi).2
      (mem_filter.mp hl).2 (mem_inter.mp hp).1
  · have five : (M \ D.biUnion id).card = 5 := by
      rw [show M \ D.biUnion id = M ∩ rest4 X D by rw [← inter_sdiff_assoc,inter_eq_left.mpr lM.sub]]
      omega
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx mx =>
      C.d.rich_unused C.h C.cap C.cov hK hx ⟨lM,five⟩ mx)
def two3 (X O : Finset Point) (F : Fin 5 → Finset Point) := (others X F).filter fun M => twos O F M = 2 ∧ inc O F M = 5
def one4 (X O : Finset Point) (F : Fin 5 → Finset Point) := (others X F).filter fun M => twos O F M = 1 ∧ inc O F M = 5
theorem many (C : Ctx X D S F) : 29 ≤ 4*(two3 X (rest4 X D) F).card+3*(one4 X (rest4 X D) F).card := by
  obtain ⟨K,hK⟩ : D.Nonempty := card_pos.mp (by rw [C.d.size]; decide)
  have le : ∑ M ∈ others X F, gain (rest4 X D) F S K M ≤ ∑ M ∈ others X F,
      ((if twos (rest4 X D) F M = 2 ∧ inc (rest4 X D) F M = 5 then 4 else 0)+
        if twos (rest4 X D) F M = 1 ∧ inc (rest4 X D) F M = 5 then 3 else 0) := sum_le_sum fun M hM => by
    obtain ⟨a,b,c,e,f⟩ := C.bounds hK hM
    rw [gain]
    generalize twos (rest4 X D) F M = v at *
    generalize inc (rest4 X D) F M = n at *
    generalize usage S K M = u at *
    have : v ≤ 2 := by omega
    interval_cases v <;> interval_cases n <;> simp at * <;> omega
  have := (C.total hK).trans le
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const] at this
  simp only [nsmul_eq_mul] at this
  change (29:ℤ) ≤ ((two3 X (rest4 X D) F).card : ℤ)*4+((one4 X (rest4 X D) F).card : ℤ)*3 at this
  omega
def bad (X O : Finset Point) (D : Finset (Finset Point)) (F : Fin 5 → Finset Point) :=
  (others X F).filter fun M => twos O F M = 2 ∧ ∃ L ∈ D, Disjoint M L
theorem few_bad (C : Ctx X D S F) (z : one4 X (rest4 X D) F = ∅) :
    87+8*(bad X (rest4 X D) D F).card ≤ 12*(two3 X (rest4 X D) F).card := by
  have low : ∑ K ∈ D, (29:ℤ) ≤ ∑ K ∈ D, ∑ M ∈ others X F, gain (rest4 X D) F S K M :=
    sum_le_sum fun K hK => C.total hK
  rw [sum_const,C.d.size,sum_comm] at low
  have le : ∑ M ∈ others X F, ∑ K ∈ D, gain (rest4 X D) F S K M ≤ ∑ M ∈ others X F,
      ((if twos (rest4 X D) F M = 2 ∧ inc (rest4 X D) F M = 5 then 12 else 0)-
        if twos (rest4 X D) F M = 2 ∧ ∃ L ∈ D, Disjoint M L then 8 else 0) := sum_le_sum fun M hM => by
    have no : ¬ (twos (rest4 X D) F M = 1 ∧ inc (rest4 X D) F M = 5) := fun e =>
      notMem_empty M (z ▸ mem_filter.mpr ⟨hM,e⟩)
    by_cases miss : twos (rest4 X D) F M = 2 ∧ ∃ L ∈ D, Disjoint M L
    · obtain ⟨v2,L,hL,dis⟩ := id miss
      have one := C.d.miss_total C.cov hL dis
      obtain ⟨a,b,-⟩ := C.bounds hL hM
      rw [if_pos miss]
      simp only [gain]
      rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum,sum_const,C.d.size]
      generalize ∑ K ∈ D, usage S K M = u at *
      rw [v2] at *
      generalize inc (rest4 X D) F M = n at *
      interval_cases n <;> interval_cases u <;> simp
    · rw [if_neg miss,sub_zero]
      refine (sum_le_card_nsmul D _ (if twos (rest4 X D) F M = 2 ∧ inc (rest4 X D) F M = 5 then 4 else 0)
        fun K hK => ?_).trans (by rw [C.d.size]; split_ifs <;> simp)
      obtain ⟨a,b,c,e,f⟩ := C.bounds hK hM
      rw [gain]
      clear miss
      generalize twos (rest4 X D) F M = v at *
      generalize inc (rest4 X D) F M = n at *
      generalize usage S K M = u at *
      have : v ≤ 2 := by omega
      interval_cases v <;> interval_cases n <;> simp at * <;> omega
  have := low.trans le
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const] at this
  simp only [nsmul_eq_mul] at this
  change ((3:ℕ):ℤ)*29 ≤ ((two3 X (rest4 X D) F).card : ℤ)*12-((bad X (rest4 X D) D F).card : ℤ)*8 at this
  omega
end Ctx
end
section
variable {X O M N : Finset Point} {F : Fin 5 → Finset Point} {p q r : Point} {a b c : ℝ} {κ : Point → ℝ × ℝ × ℝ}
  {s : Fin 5 → Point} {A B A' B' i l i' l' m : Fin 5}
theorem Lone.perm {σ : Equiv.Perm (Fin 5)} (h : Lone F (σ i) r) : Lone (F ∘ σ) i r :=
  ⟨h.1,fun _ ne => h.2 _ (σ.injective.ne ne)⟩
theorem Fan.perm {σ : Equiv.Perm (Fin 5)} (h : Fan X O F (σ A) (σ B) M) : Fan X O (F ∘ σ) A B M :=
  ⟨h.1,h.2.1,fun m a b => by
    obtain ⟨r,rM,hr,lr⟩ := h.2.2 (σ m) (σ.injective.ne a) (σ.injective.ne b)
    exact ⟨r,rM,hr,lr.perm⟩⟩
theorem Fan.symm (h : Fan X O F A B M) : Fan X O F B A M :=
  ⟨h.1,by obtain ⟨p,a,b,c,e⟩ := h.2.1; exact ⟨p,a,b,e,c⟩,fun m a b => h.2.2 m b a⟩
theorem lone_of (hr : r ∈ F m) (one : dg F r = 1) : Lone F m r := ⟨hr,fun l ne rl => by
  have : 1 < dg F r := one_lt_card.mpr ⟨m,by simp [hr],l,by simp [rl],ne.symm⟩
  omega⟩
theorem two_labels (h : dg F p = 2) : ∃ i l, i < l ∧ p ∈ F i ∧ p ∈ F l := by
  obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp (show 1 < (univ.filter (p ∈ F ·)).card by change 1 < dg F p; omega)
  replace hi := (mem_filter.mp hi).2
  replace hl := (mem_filter.mp hl).2
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨i,l,lt,hi,hl⟩
  · exact ⟨l,i,lt,hl,hi⟩
theorem Penta.twos_eq (P : Penta X O F) (M : Finset Point) : twos O F M = ((M ∩ O).filter (dg F · = 2)).card := by
  rw [twos,card_filter]
  exact sum_congr rfl fun p hp => by rcases P.one_two (mem_inter.mp hp).2 with h | h <;> simp [h]
theorem Penta.fan (P : Penta X O F) (h : M ∈ Ctx.one4 X O F) : ∃ A B, A ≠ B ∧ Fan X O F A B M := by
  obtain ⟨hM,t,e⟩ := mem_filter.mp h
  obtain ⟨lM,no⟩ := mem_others.mp hM
  rw [P.twos_eq] at t
  obtain ⟨p,hp⟩ := card_eq_one.mp t
  obtain ⟨pM,p2⟩ := mem_filter.mp (show p ∈ (M ∩ O).filter (dg F · = 2) by rw [hp]; simp)
  obtain ⟨pM,pO⟩ := mem_inter.mp pM
  obtain ⟨A,B,lt,pA,pB⟩ := two_labels p2
  refine ⟨A,B,lt.ne,lM,⟨p,pM,pO,pA,pB⟩,fun m mA mB => ?_⟩
  obtain ⟨r,hr,rm⟩ := P.full lM no e m
  refine ⟨r,(mem_inter.mp hr).1,(mem_inter.mp hr).2,lone_of rm ?_⟩
  refine (P.one_two (mem_inter.mp hr).2).resolve_right fun two => ?_
  obtain rfl : r = p := mem_singleton.mp (hp ▸ mem_filter.mpr ⟨hr,two⟩)
  exact P.out pO pA pB lt.ne mA mB rm
def On (X O : Finset Point) (F : Fin 5 → Finset Point) (j : Fin 15) (M : Finset Point) : Prop :=
  IsLine X M ∧ (∃ p ∈ M, p ∈ O ∧ p ∈ F (tab j).1.1 ∧ p ∈ F (tab j).1.2) ∧
    (∃ q ∈ M, q ∈ O ∧ q ∈ F (tab j).2.1 ∧ q ∈ F (tab j).2.2) ∧ ∃ r ∈ M, r ∈ O ∧ Lone F (side j) r
theorem Penta.on (P : Penta X O F) (h : M ∈ Ctx.two3 X O F) : ∃ j, On X O F j M := by
  obtain ⟨hM,t,e⟩ := mem_filter.mp h
  obtain ⟨lM,no⟩ := mem_others.mp hM
  rw [P.twos_eq] at t
  obtain ⟨p,q,ne,hpq⟩ := card_eq_two.mp t
  obtain ⟨pM,p2⟩ := mem_filter.mp (show p ∈ (M ∩ O).filter (dg F · = 2) by rw [hpq]; simp)
  obtain ⟨qM,q2⟩ := mem_filter.mp (show q ∈ (M ∩ O).filter (dg F · = 2) by rw [hpq]; simp)
  obtain ⟨pM,pO⟩ := mem_inter.mp pM
  obtain ⟨qM,qO⟩ := mem_inter.mp qM
  obtain ⟨i,l,il,p1,p2⟩ := two_labels p2
  obtain ⟨i',l',il',q1,q2⟩ := two_labels q2
  have df {x y} (px : p ∈ F x) (qy : q ∈ F y) : x ≠ y := fun e =>
    ne (lM.meet_once (P.line x) (no x) pM px qM (e ▸ qy))
  obtain ⟨j,tj,s1,s2,s3,s4⟩ := fifth i l i' l' il il' (df p1 q1) (df p1 q2) (df p2 q1) (df p2 q2)
  obtain ⟨r,hr,rm⟩ := P.full lM no e (side j)
  obtain ⟨rM,rO⟩ := mem_inter.mp hr
  have lone : ∃ r ∈ M, r ∈ O ∧ Lone F (side j) r := ⟨r,rM,rO,lone_of rm <|
    (P.one_two rO).resolve_right fun two => by
      have : r ∈ ({p,q} : Finset Point) := hpq ▸ mem_filter.mpr ⟨hr,two⟩
      rcases mem_insert.mp this with rfl | this
      · exact P.out rO p1 p2 il.ne s1 s2 rm
      · obtain rfl := mem_singleton.mp this
        exact P.out rO q1 q2 il'.ne s3 s4 rm⟩
  refine ⟨j,lM,?_⟩
  rcases tj with tj | tj <;> rw [tj]
  · exact ⟨⟨p,pM,pO,p1,p2⟩,⟨q,qM,qO,q1,q2⟩,lone⟩
  · exact ⟨⟨q,qM,qO,q1,q2⟩,⟨p,pM,pO,p1,p2⟩,lone⟩
theorem On.hit (P : Penta X O F) (fr : Frame X F a b c κ) (hs : Lones O F s) {j : Fin 15} (h : On X O F j M) :
    Hit a b c (κ ∘ s) j := (hit_iff P fr hs j).mpr ⟨M,h⟩
theorem On.uniq (P : Penta X O F) (fr : Frame X F a b c κ) {j : Fin 15} (h : On X O F j M) (h' : On X O F j N) :
    M = N := by
  obtain ⟨J,hJ⟩ := P.join fr j
  exact (hJ.eq P h.1 h.2.1 h.2.2.1).trans (hJ.eq P h'.1 h'.2.1 h'.2.2.1).symm
theorem sum_nn {Y : Fin 5 → ℝ × ℝ × ℝ} : ∑ i, nn a b c Y i = (univ.filter fun j => Hit a b c Y j).card := by
  rw [card_filter]
  simp only [Fin.sum_univ_succ,nn,cnt]
  simp
  ring_nf
theorem Penta.two3_le (P : Penta X O F) (fr : Frame X F a b c κ) (hs : Lones O F s) :
    (Ctx.two3 X O F).card ≤ ∑ i, nn a b c (κ ∘ s) i := by
  have ex : ∀ M ∈ Ctx.two3 X O F, ∃ j, On X O F j M := fun M hM => P.on hM
  choose! f hf using ex
  rw [sum_nn]
  exact card_le_card_of_injOn f (fun M hM => mem_filter.mpr ⟨mem_univ _,(hf M hM).hit P fr hs⟩)
    fun M hM N hN e => (hf M hM).uniq P fr (e ▸ hf N hN)
theorem Penta.lones (P : Penta X O F) : ∃ s, Lones O F s := by
  choose s h1 h2 using P.lone
  exact ⟨s,h1,h2⟩
theorem Fan.mem (P : Penta X O F) (hs : Lones O F s) (h : Fan X O F A B M) (mA : m ≠ A) (mB : m ≠ B) : s m ∈ M := by
  obtain ⟨r,rM,hr,lr⟩ := h.2.2 m mA mB
  exact P.lone_eq hr (hs.mem m) lr (hs.lone m) ▸ rM
theorem Fan.share (P : Penta X O F) (h : Fan X O F A B M) (h' : Fan X O F A' B' N) (ne : M ≠ N) (im : i ≠ m)
    (h1 : i ≠ A) (h2 : i ≠ B) (h3 : m ≠ A) (h4 : m ≠ B) (h5 : i ≠ A') (h6 : i ≠ B') (h7 : m ≠ A') (h8 : m ≠ B') :
    False := by
  obtain ⟨s,hs⟩ := P.lones
  have := h.1.meet_once h'.1 ne (h.mem P hs h1 h2) (h'.mem P hs h5 h6) (h.mem P hs h3 h4) (h'.mem P hs h7 h8)
  exact (hs.lone i).2 m im.symm (this ▸ (hs.lone m).1)
theorem Fan.det (P : Penta X O F) (fr : Frame X F a b c κ) (hs : Lones O F s) (h : Fan X O F A B M) {w : ℝ × ℝ × ℝ}
    (hw : ∀ x, dot (fm a b c A) x = 0 → dot (fm a b c B) x = 0 → cr x w = 0) (w0 : w ≠ 0)
    (iA : i ≠ A) (iB : i ≠ B) (lA : l ≠ A) (lB : l ≠ B) : dot w (cr (κ (s i)) (κ (s l))) = 0 := by
  obtain ⟨p,pM,pO,pA,pB⟩ := h.2.1
  obtain ⟨α,nα,hα⟩ := fr.line M h.1
  have pX := P.sub pO
  have on (x) (hx : x ∈ M) : dot (κ x) α = 0 := by rw [dot_comm]; exact (hα x (h.1.sub hx)).mpr hx
  have e := coplanar nα (on p pM) (on _ (h.mem P hs iA iB)) (on _ (h.mem P hs lA lB))
  obtain ⟨t,ht⟩ := cr_zero (hw _ ((fr.mem A p pX).mpr pA) ((fr.mem B p pX).mpr pB)) w0
  have t0 : t ≠ 0 := fun z => fr.nz p (by rw [ht,z]; simp)
  rw [ht,dot_comm,dot_smul,dot_comm] at e
  exact (mul_eq_zero.mp e).resolve_left t0
theorem Fan.three (P : Penta X O F) (fr : Frame X F a b c κ) (hs : Lones O F s) (h : Fan X O F 3 4 M) :
    Spread a b c (κ ∘ s) := by
  have hw : ∀ x, dot (fm a b c 3) x = 0 → dot (fm a b c 4) x = 0 → cr x (b-c,c-a,a-b) = 0 := fun x h3 h4 => by
    simp only [fm,dot,cr] at h3 h4 ⊢
    change a*x.1+b*x.2.1+c*x.2.2 = 0 at h3
    change 1*x.1+1*x.2.1+1*x.2.2 = 0 at h4
    exact Prod.mk_eq_zero.mpr ⟨by linear_combination a*h4-h3,Prod.mk_eq_zero.mpr
      ⟨by linear_combination b*h4-h3,by linear_combination c*h4-h3⟩⟩
  have w0 : (b-c,c-a,a-b) ≠ (0 : ℝ × ℝ × ℝ) := fun e => fr.bc (sub_eq_zero.mp (Prod.mk_eq_zero.mp e).1)
  exact ⟨h.det P fr hs hw w0 (by decide) (by decide) (by decide) (by decide),
    h.det P fr hs hw w0 (by decide) (by decide) (by decide) (by decide)⟩
theorem Fan.again (P : Penta X O F) (fr : Frame X F a b c κ) (hs : Lones O F s) (h : Fan X O F 1 2 M) :
    Again (κ ∘ s) := by
  have hw : ∀ x, dot (fm a b c 1) x = 0 → dot (fm a b c 2) x = 0 → cr x (1,0,0) = 0 := fun x h3 h4 => by
    simp only [fm,dot,cr] at h3 h4 ⊢
    change 0*x.1+1*x.2.1+0*x.2.2 = 0 at h3
    change 0*x.1+0*x.2.1+1*x.2.2 = 0 at h4
    exact Prod.mk_eq_zero.mpr ⟨by ring,Prod.mk_eq_zero.mpr ⟨by linear_combination h4,by linear_combination -h3⟩⟩
  have w0 : (1,0,0) ≠ (0 : ℝ × ℝ × ℝ) := fun e => one_ne_zero (Prod.mk_eq_zero.mp e).1
  exact ⟨h.det P fr hs hw w0 (by decide) (by decide) (by decide) (by decide),
    h.det P fr hs hw w0 (by decide) (by decide) (by decide) (by decide)⟩
namespace Ctx
variable {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
theorem no_two (C : Ctx X D S F) (h : Fan X (rest4 X D) F 3 4 M) (h' : Fan X (rest4 X D) F 1 2 N) : False := by
  have P := C.pen
  obtain ⟨a,b,c,κ,fr⟩ := P.frame
  obtain ⟨s,hs⟩ := P.lones
  have five := (fr.pos P hs).le_five (h.three P fr hs) (h'.again P fr hs)
  have le := P.two3_le fr hs
  have many := C.many
  obtain ⟨L,hL,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({M,N} : Finset (Finset Point)).card < (one4 X (rest4 X D) F).card from by
      have := card_le_two (a := M) (b := N); omega)
  simp only [mem_insert,mem_singleton,not_or] at no
  obtain ⟨A,B,ne,g⟩ := P.fan hL
  obtain ⟨i,m,im,a1,a2,a3,a4,⟨b1,b2,b3,b4⟩ | ⟨b1,b2,b3,b4⟩⟩ := overlap3 A B ne
  · exact g.share P h no.1 im a1 a2 a3 a4 b1 b2 b3 b4
  · exact g.share P h' no.2 im a1 a2 a3 a4 b1 b2 b3 b4
theorem no_one (C : Ctx X D S F) (h : Fan X (rest4 X D) F 3 4 M) : False := by
  have P := C.pen
  obtain ⟨a,b,c,κ,fr⟩ := P.frame
  obtain ⟨s,hs⟩ := P.lones
  have six := (fr.pos P hs).le_six (h.three P fr hs)
  have le := P.two3_le fr hs
  have many := C.many
  obtain ⟨L,hL,no⟩ := exists_mem_ne (show 1 < (one4 X (rest4 X D) F).card by omega) M
  obtain ⟨A,B,ne,g⟩ := P.fan hL
  have go (σ : Equiv.Perm (Fin 5)) (s3 : σ 3 = 3) (s4 : σ 4 = 4) (g : Fan X (rest4 X D) F (σ 1) (σ 2) L) : False :=
    (C.perm σ).no_two (Fan.perm (by rwa [s3,s4])) g.perm
  rcases overlap2 A B ne with ⟨i,m,im,a1,a2,a3,a4,b1,b2,b3,b4⟩ | e
  · exact g.share P h no im a1 a2 a3 a4 b1 b2 b3 b4
  · rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact go 1 rfl rfl g
    · exact go 1 rfl rfl g.symm
    · exact go (Equiv.swap 0 1) (by decide) (by decide) g
    · exact go (Equiv.swap 0 1) (by decide) (by decide) g.symm
    · exact go (Equiv.swap 0 2) (by decide) (by decide) g.symm
    · exact go (Equiv.swap 0 2) (by decide) (by decide) g
theorem none (C : Ctx X D S F) : one4 X (rest4 X D) F = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun M hM => ?_
  obtain ⟨A,B,ne,g⟩ := C.pen.fan hM
  obtain ⟨h3,h4⟩ := to34 A B ne
  exact (C.perm _).no_one (Fan.perm (by rw [h3,h4]; exact g))
end Ctx
end
section
variable {X O M N K : Finset Point} {F : Fin 5 → Finset Point} {p q r : Point} {a b c : ℝ} {κ : Point → ℝ × ℝ × ℝ}
  {s : Fin 5 → Point} {i l i' l' m : Fin 5} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
theorem Tri.perm {σ : Equiv.Perm (Fin 5)} (h : Tri X O F (σ i) (σ l) (σ i') (σ l') (σ m)) :
    Tri X O (F ∘ σ) i l i' l' m := by
  obtain ⟨M,lM,hp,hq,r,rM,hr,lr⟩ := h
  exact ⟨M,lM,hp,hq,r,rM,hr,lr.perm⟩
theorem Tri.flip (h : Tri X O F i l i' l' m) : Tri X O F l i i' l' m := by
  obtain ⟨M,lM,⟨p,a,b,c,e⟩,hq,hr⟩ := h
  exact ⟨M,lM,⟨p,a,b,e,c⟩,hq,hr⟩
theorem Tri.swap (h : Tri X O F i l i' l' m) : Tri X O F i' l' i l m := by
  obtain ⟨M,lM,hp,hq,hr⟩ := h
  exact ⟨M,lM,hq,hp,hr⟩
theorem pair_perp (P : Penta X O F) (fr : Frame X F a b c κ) (j : Fin 15) {u : Fin 5 × Fin 5}
    (h : u = (tab j).1 ∨ u = (tab j).2) (hp : p ∈ O) (p1 : p ∈ F u.1) (p2 : p ∈ F u.2) :
    dot (jn a b c j) (κ p) = 0 := by
  have pX := P.sub hp
  rcases h with rfl | rfl
  · exact jn_perp j (.inl ⟨(fr.mem _ p pX).mpr p1,(fr.mem _ p pX).mpr p2⟩)
  · exact jn_perp j (.inr ⟨(fr.mem _ p pX).mpr p1,(fr.mem _ p pX).mpr p2⟩)
namespace Ctx
theorem no_line (C : Ctx X D S F) (hs : Lones (rest4 X D) F s) {L : Finset Point} (hL : IsLine X L)
    (all : ∀ i, s i ∈ L) : False := by
  have inj : Function.Injective s := fun i l e => by_contra fun ne =>
    (hs.lone i).2 l (Ne.symm ne) (e ▸ (hs.lone l).1)
  have five : 5 ≤ (L ∩ rest4 X D).card := by
    have : (univ.image s).card = 5 := by rw [card_image_of_injective _ inj]; simp
    rw [← this]
    refine card_le_card fun p hp => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_inter.mpr ⟨all i,hs.mem i⟩
  have le := C.d.five_max C.h hL
  have rich : Rich X D L := ⟨hL,by
    rw [show L \ D.biUnion id = L ∩ rest4 X D by rw [← inter_sdiff_assoc,inter_eq_left.mpr hL.sub]]; omega⟩
  have new : L ∉ univ.image F := fun e => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    obtain ⟨l,ne⟩ := exists_ne i
    exact (hs.lone l).2 i ne.symm (all l)
  have := C.d.rich_le_five C.h C.cap (T := insert L (univ.image F)) fun G hG => by
    rcases mem_insert.mp hG with rfl | hG
    · exact rich
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hG
      exact C.rich i
  rw [card_insert_of_notMem new,card_image_of_injective _ C.inj] at this
  simp at this
theorem no_golden (C : Ctx X D S F) (t9 : Tri X (rest4 X D) F 0 1 2 4 3) (t10 : Tri X (rest4 X D) F 0 2 1 4 3)
    (t12 : Tri X (rest4 X D) F 0 1 2 3 4) (t14 : Tri X (rest4 X D) F 0 3 1 2 4) : False := by
  have P := C.pen
  obtain ⟨a,b,c,κ,fr⟩ := P.frame
  obtain ⟨s,hs⟩ := P.lones
  have pos := fr.pos P hs
  have h9 := (hit_iff P fr hs 9).mpr t9
  have h10 := (hit_iff P fr hs 10).mpr t10
  have h12 := (hit_iff P fr hs 12).mpr t12
  have h14 := (hit_iff P fr hs 14).mpr t14
  have nine : ∑ i, nn a b c (κ ∘ s) i ≤ 9 := by
    by_contra! big
    have le (i) : nn a b c (κ ∘ s) i ≤ 2 := (cnt_two (pos.three i)).1
    have all : ∀ i, nn a b c (κ ∘ s) i = 2 := by
      by_contra! ⟨i,ne⟩
      have := sum_lt_sum (fun i _ => le i) ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩
      simp at this
      omega
    have ten := gold_ten pos h9 h10 h12 h14 all
    have ne : s 3 ≠ s 4 := fun e => (hs.lone 3).2 4 (by decide) (e ▸ (hs.lone 4).1)
    obtain ⟨L,lL,m3,m4⟩ := line_through (P.sub (hs.mem 3)) (P.sub (hs.mem 4)) ne
    obtain ⟨α,-,hα⟩ := fr.line L lL
    obtain ⟨t,ht⟩ := cr_zero (cr_cr ((hα _ (P.sub (hs.mem 3))).mpr m3) ((hα _ (P.sub (hs.mem 4))).mpr m4))
      fun e => ne (fr.sep _ _ e)
    exact C.no_line hs lL fun i => (hα _ (P.sub (hs.mem i))).mp (by
      rw [ht,dot_comm,dot_smul]; exact mul_eq_zero_of_right _ (ten i))
  have h2 := P.two3_le fr hs
  have fb := C.few_bad C.none
  obtain ⟨t,ht,sc⟩ := gold_scale fr.hb (gold_rel pos h9 h10) ((gold_last pos).2 h12 h14)
  choose J hJ using P.join fr
  have apart {i j} (ne : i ≠ j) : cr (jn a b c i) (jn a b c j) ≠ 0 := fun e => by
    obtain ⟨u,_,hu⟩ := sc i
    obtain ⟨v,_,hv⟩ := sc j
    refine gold_apart ht ne ?_
    rw [hu,hv]
    simp only [cr,Prod.mk_eq_zero] at e ⊢
    exact ⟨by linear_combination u*v*e.1,by linear_combination u*v*e.2.1,by linear_combination u*v*e.2.2⟩
  let T := univ.filter fun j => ∀ K ∈ D, ¬ Disjoint (J j) K
  have cT : 13 ≤ T.card := by
    have : (univ \ T).card ≤ (bad X (rest4 X D) D F).card := by
      refine card_le_card_of_injOn J (fun j hj => ?_) fun i _ j _ e => ?_
      · have hj : ∃ K ∈ D, Disjoint (J j) K := by simpa [T] using hj
        obtain ⟨p,pM,hp,p1,p2⟩ := (hJ j).one
        obtain ⟨q,qM,hq,q1,q2⟩ := (hJ j).two
        obtain ⟨n1,n2,n3,n4,n5,n6⟩ := tab_ne j
        have ne : p ≠ q := fun e => P.out hp p1 p2 n1 n3 n4 (e ▸ q1)
        have two {x i l} (hx : x ∈ rest4 X D) (il : i ≠ l) (xi : x ∈ F i) (xl : x ∈ F l) : dg F x = 2 :=
          (P.one_two hx).resolve_left fun e => by
            have : 1 < dg F x := one_lt_card.mpr ⟨i,by simp [xi],l,by simp [xl],il⟩
            omega
        have no : ∀ m, J j ≠ F m := fun m e => by
          have a : m = (tab j).1.1 ∨ m = (tab j).1.2 := by
            by_contra! h; exact P.out hp p1 p2 n1 h.1 h.2 (e ▸ pM)
          have b : m = (tab j).2.1 ∨ m = (tab j).2.2 := by
            by_contra! h; exact P.out hq q1 q2 n2 h.1 h.2 (e ▸ qM)
          rcases a with a | a <;> rcases b with b | b
          · exact n3 (b ▸ a)
          · exact n5 (b ▸ a)
          · exact n4 (b ▸ a)
          · exact n6 (b ▸ a)
        have hM : J j ∈ others X F := mem_others.mpr ⟨(hJ j).line,no⟩
        obtain ⟨K,hK,_⟩ := hj
        obtain ⟨u1,u2,-⟩ := C.bounds hK hM
        have : 2 ≤ twos (rest4 X D) F (J j) := by
          rw [P.twos_eq]
          refine (card_pair ne).ge.trans (card_le_card fun x hx => ?_)
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_filter.mpr ⟨mem_inter.mpr ⟨pM,hp⟩,two hp n1 p1 p2⟩
          · obtain rfl := mem_singleton.mp hx
            exact mem_filter.mpr ⟨mem_inter.mpr ⟨qM,hq⟩,two hq n2 q1 q2⟩
        exact mem_filter.mpr ⟨hM,by omega,K,hK,by assumption⟩
      · by_contra ne
        obtain ⟨p,pM,hp,p1,p2⟩ := (hJ j).one
        obtain ⟨q,qM,hq,q1,q2⟩ := (hJ j).two
        obtain ⟨n1,n2,n3,n4,-,-⟩ := tab_ne j
        have pq : p ≠ q := fun e => P.out hp p1 p2 n1 n3 n4 (e ▸ q1)
        exact apart ne (same_line (fun z => pq (fr.sep p q z)) (((hJ i).mem p (P.sub hp)).mp (e ▸ pM))
          (((hJ i).mem q (P.sub hq)).mp (e ▸ qM)) (((hJ j).mem p (P.sub hp)).mp pM) (((hJ j).mem q (P.sub hq)).mp qM))
    rw [card_sdiff_of_subset (subset_univ _)] at this
    simp at this
    omega
  obtain ⟨K,hK⟩ : D.Nonempty := card_pos.mp (by rw [C.d.size]; decide)
  have lK := (C.d.seven K hK).1
  obtain ⟨k,k0,hk⟩ := fr.line K lK
  have off {x} (hx : x ∈ rest4 X D) : x ∉ K := fun e => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨K,hK,e⟩)
  have ex : ∀ j ∈ T, ∃ x ∈ K, dot (jn a b c j) (κ x) = 0 := fun j hj => by
    obtain ⟨x,xJ,xK⟩ := not_disjoint_iff.mp ((mem_filter.mp hj).2 K hK)
    exact ⟨x,xK,((hJ j).mem x (lK.sub xK)).mp xJ⟩
  choose! f fK hf using ex
  have sm (j x) (h : dot (jn a b c j) x = 0) : dot (jn (3+t) 2 (1+t) j) x = 0 := by
    obtain ⟨u,_,hu⟩ := sc j
    rw [hu,dot_comm,dot_smul,dot_comm,h,mul_zero]
  refine few ht (k := k) (A := K) (C.d.seven K hK).2.le cT (f := f) (P := κ) fK (fun _ _ => fr.nz _)
    (fun x hx => (hk x (lK.sub hx)).mpr hx) (fun j hj => sm j _ (hf j hj)) (fun i hi j hj ne e => ?_) fun j e => ?_
  · by_contra sh
    have key {u : Fin 5 × Fin 5} (un : u.1 ≠ u.2) (ui : u = (tab i).1 ∨ u = (tab i).2)
        (uj : u = (tab j).1 ∨ u = (tab j).2) : False := by
      obtain ⟨p,hp,p1,p2⟩ := P.cross un
      exact apart ne (same_line (c := κ (f i)) (e := κ p) (fun z => off hp (fr.sep _ _ z ▸ fK i hi)) (hf i hi)
        (pair_perp P fr i ui hp p1 p2) (e ▸ hf j hj) (pair_perp P fr j uj hp p1 p2))
    obtain ⟨n1,n2,-⟩ := tab_ne i
    rcases shared i j (by simpa using sh) with h | h | h | h
    · exact key n1 (.inl rfl) (.inl h)
    · exact key n1 (.inl rfl) (.inr h)
    · exact key n2 (.inr rfl) (.inl h)
    · exact key n2 (.inr rfl) (.inr h)
  · obtain ⟨p,pJ,hp,-⟩ := (hJ j).one
    have pX := P.sub hp
    obtain ⟨i,ne⟩ := exists_ne j
    obtain ⟨v,hv⟩ := cr_zero e fun z => gold_apart ht ne (by rw [z]; simp [cr])
    refine off hp ((hk p pX).mp ?_)
    rw [hv,dot_comm,dot_smul,dot_comm,sm j _ (((hJ j).mem p pX).mp pJ),mul_zero]
theorem step_two (C : Ctx X D S F) (t9 : Tri X (rest4 X D) F 0 1 2 4 3) (t10 : Tri X (rest4 X D) F 0 2 1 4 3)
    (h : (Tri X (rest4 X D) F 0 1 2 3 4 ∧ Tri X (rest4 X D) F 0 2 1 3 4) ∨
      (Tri X (rest4 X D) F 0 1 2 3 4 ∧ Tri X (rest4 X D) F 0 3 1 2 4) ∨
      (Tri X (rest4 X D) F 0 2 1 3 4 ∧ Tri X (rest4 X D) F 0 3 1 2 4)) : False := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · have P := C.pen
    obtain ⟨a,b,c,κ,fr⟩ := P.frame
    obtain ⟨s,hs⟩ := P.lones
    have pos := fr.pos P hs
    have e := gold_rel pos ((hit_iff P fr hs 9).mpr t9) ((hit_iff P fr hs 10).mpr t10)
    have g := (gold_last pos).1 ((hit_iff P fr hs 12).mpr h) ((hit_iff P fr hs 13).mpr h')
    have : 0 < b^2 := by have := fr.hb; positivity
    subst e
    nlinarith [sq_nonneg (b+2*c)]
  · exact C.no_golden t9 t10 h h'
  · exact (C.perm (Equiv.swap 1 2)).no_golden (Tri.perm t10) (Tri.perm t9) (Tri.perm h) (Tri.perm h'.swap.flip.swap)
theorem step_one (C : Ctx X D S F)
    (h : (Tri X (rest4 X D) F 0 1 2 4 3 ∧ Tri X (rest4 X D) F 0 2 1 4 3) ∨
      (Tri X (rest4 X D) F 0 1 2 4 3 ∧ Tri X (rest4 X D) F 0 4 1 2 3) ∨
      (Tri X (rest4 X D) F 0 2 1 4 3 ∧ Tri X (rest4 X D) F 0 4 1 2 3))
    (k : (Tri X (rest4 X D) F 0 1 2 3 4 ∧ Tri X (rest4 X D) F 0 2 1 3 4) ∨
      (Tri X (rest4 X D) F 0 1 2 3 4 ∧ Tri X (rest4 X D) F 0 3 1 2 4) ∨
      (Tri X (rest4 X D) F 0 2 1 3 4 ∧ Tri X (rest4 X D) F 0 3 1 2 4)) : False := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact C.step_two h h' k
  · refine (C.perm (Equiv.swap 0 1)).step_two (Tri.perm h.flip) (Tri.perm h'.swap) ?_
    rcases k with ⟨k,k'⟩ | ⟨k,k'⟩ | ⟨k,k'⟩
    · exact .inr (.inl ⟨Tri.perm k.flip,Tri.perm k'.swap⟩)
    · exact .inl ⟨Tri.perm k.flip,Tri.perm k'.swap⟩
    · exact .inr (.inr ⟨Tri.perm k'.swap,Tri.perm k.swap⟩)
  · refine (C.perm (Equiv.swap 0 2)).step_two (Tri.perm h'.swap.flip) (Tri.perm h.flip) ?_
    rcases k with ⟨k,k'⟩ | ⟨k,k'⟩ | ⟨k,k'⟩
    · exact .inr (.inr ⟨Tri.perm k'.flip,Tri.perm k.swap.swap.flip.swap⟩)
    · exact .inr (.inl ⟨Tri.perm k'.swap.flip,Tri.perm k.swap.swap.flip.swap⟩)
    · exact .inl ⟨Tri.perm k'.swap.flip,Tri.perm k.flip⟩
theorem dg_perm (σ : Equiv.Perm (Fin 5)) (p : Point) : dg (F ∘ σ) p = dg F p :=
  card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun _ _ _ _ e => σ.injective e)
    fun i hi => ⟨σ.symm i,by simpa using hi,by simp⟩
theorem two3_perm (σ : Equiv.Perm (Fin 5)) (h : M ∈ two3 X O F) : M ∈ two3 X O (F ∘ σ) := by
  obtain ⟨hM,e⟩ := mem_filter.mp h
  obtain ⟨lM,no⟩ := mem_others.mp hM
  refine mem_filter.mpr ⟨mem_others.mpr ⟨lM,fun i => no _⟩,?_⟩
  simpa only [twos,inc,dg_perm] using e
theorem side_eq (P : Penta X O F) (hs : Lones O F s) (h : M ∈ two3 X O F) {j : Fin 15} (o : On X O F j M)
    (sM : s i ∈ M) : side j = i := by
  by_contra ne
  obtain ⟨-,no⟩ := mem_others.mp (mem_filter.mp h).1
  obtain ⟨n1,n2,-⟩ := tab_ne j
  have key {x y : Fin 5} (xy : x ≠ y) (hx : ∃ p ∈ M, p ∈ O ∧ p ∈ F x ∧ p ∈ F y) (ix : i = x ∨ i = y) : False := by
    obtain ⟨p,pM,-,p1,p2⟩ := hx
    have pi : p ∈ F i := by rcases ix with rfl | rfl <;> assumption
    obtain rfl := o.1.meet_once (P.line i) (no i) pM pi sM (hs.lone i).1
    rcases ix with rfl | rfl
    · exact (hs.lone _).2 y xy.symm p2
    · exact (hs.lone _).2 x xy p1
  rcases side_or i j (Ne.symm ne) with e | e | e | e
  · exact key n1 o.2.1 (.inl e)
  · exact key n1 o.2.1 (.inr e)
  · exact key n2 o.2.2.1 (.inl e)
  · exact key n2 o.2.2.1 (.inr e)
theorem doubles (C : Ctx X D S F) (hs : Lones (rest4 X D) F s) {M' N' : Finset Point}
    (hM : M ∈ two3 X (rest4 X D) F) (hM' : M' ∈ two3 X (rest4 X D) F) (hN : N ∈ two3 X (rest4 X D) F)
    (hN' : N' ∈ two3 X (rest4 X D) F) (nM : M ≠ M') (nN : N ≠ N') (m1 : s 3 ∈ M) (m2 : s 3 ∈ M')
    (n1 : s 4 ∈ N) (n2 : s 4 ∈ N') : False := by
  have P := C.pen
  obtain ⟨a,b,c,κ,fr⟩ := P.frame
  obtain ⟨j,oj⟩ := P.on hM
  obtain ⟨j',oj'⟩ := P.on hM'
  obtain ⟨k,ok⟩ := P.on hN
  obtain ⟨k',ok'⟩ := P.on hN'
  have jj : j ≠ j' := fun e => nM (oj.uniq P fr (e ▸ oj'))
  have kk : k ≠ k' := fun e => nN (ok.uniq P fr (e ▸ ok'))
  have tri {j M} (o : On X (rest4 X D) F j M) : Tri X (rest4 X D) F (tab j).1.1 (tab j).1.2 (tab j).2.1 (tab j).2.2 (side j) :=
    ⟨M,o⟩
  have t := tri oj; have t' := tri oj'; have u := tri ok; have u' := tri ok'
  refine C.step_one ?_ ?_
  · rcases side_three j (side_eq P hs hM oj m1) with rfl | rfl | rfl <;>
      rcases side_three j' (side_eq P hs hM' oj' m2) with rfl | rfl | rfl <;>
      first
        | exact absurd rfl jj
        | exact .inl ⟨t,t'⟩ | exact .inl ⟨t',t⟩ | exact .inr (.inl ⟨t,t'⟩) | exact .inr (.inl ⟨t',t⟩)
        | exact .inr (.inr ⟨t,t'⟩) | exact .inr (.inr ⟨t',t⟩)
  · rcases side_four k (side_eq P hs hN ok n1) with rfl | rfl | rfl <;>
      rcases side_four k' (side_eq P hs hN' ok' n2) with rfl | rfl | rfl <;>
      first
        | exact absurd rfl kk
        | exact .inl ⟨u,u'⟩ | exact .inl ⟨u',u⟩ | exact .inr (.inl ⟨u,u'⟩) | exact .inr (.inl ⟨u',u⟩)
        | exact .inr (.inr ⟨u,u'⟩) | exact .inr (.inr ⟨u',u⟩)
theorem impossible (C : Ctx X D S F) : False := by
  have P := C.pen
  obtain ⟨a,b,c,κ,fr⟩ := P.frame
  obtain ⟨s,hs⟩ := P.lones
  have pos := fr.pos P hs
  have big : 8 ≤ (two3 X (rest4 X D) F).card := by
    have := C.many
    rw [C.none,card_empty] at this
    omega
  have ex : ∀ M ∈ two3 X (rest4 X D) F, ∃ j, On X (rest4 X D) F j M := fun M hM => P.on hM
  choose! f hf using ex
  let W (i : Fin 5) := (two3 X (rest4 X D) F).filter (s i ∈ ·)
  have le (i) : (W i).card ≤ 2 := by
    by_contra! three
    have sub : (W i).image f ⊆ univ.filter (side · = i) := fun j hj => by
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hj
      obtain ⟨hM,sM⟩ := mem_filter.mp hM
      exact mem_filter.mpr ⟨mem_univ _,side_eq P hs hM (hf M hM) sM⟩
    have inj : Set.InjOn f (W i) := fun M hM N hN e => by
      have o := hf M (mem_filter.mp hM).1
      rw [e] at o
      exact o.uniq P fr (hf N (mem_filter.mp hN).1)
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injOn inj]
      exact ((card_filter _ _).trans (side_card i)).le.trans three)
    have hit (j) (hj : side j = i) : Hit a b c (κ ∘ s) j := by
      obtain ⟨M,hM,rfl⟩ := mem_image.mp (eq ▸ mem_filter.mpr ⟨mem_univ j,hj⟩)
      exact (hf M (mem_filter.mp hM).1).hit P fr hs
    obtain ⟨h0,h1,h2⟩ := side_at i
    exact pos.three i ⟨hit _ h0,hit _ h1,hit _ h2⟩
  have cover : (two3 X (rest4 X D) F).card ≤ ∑ i, (W i).card := by
    refine (card_le_card fun M hM => ?_).trans card_biUnion_le
    obtain ⟨r,rM,hr,lr⟩ := (hf M hM).2.2.2
    exact mem_biUnion.mpr ⟨side (f M),mem_univ _,mem_filter.mpr ⟨hM,P.lone_eq hr (hs.mem _) lr (hs.lone _) ▸ rM⟩⟩
  obtain ⟨A,B,ne,hA,hB⟩ : ∃ A B, A ≠ B ∧ 1 < (W A).card ∧ 1 < (W B).card := by
    by_contra! no
    have h (A B : Fin 5) (ne : A ≠ B) : (W A).card = 2 → (W B).card ≤ 1 := fun e => no A B ne (by omega)
    rw [Fin.sum_univ_five] at cover
    have := le 0; have := le 1; have := le 2; have := le 3; have := le 4
    have := h 0 1 (by decide); have := h 0 2 (by decide); have := h 0 3 (by decide); have := h 0 4 (by decide)
    have := h 1 2 (by decide); have := h 1 3 (by decide); have := h 1 4 (by decide)
    have := h 2 3 (by decide); have := h 2 4 (by decide); have := h 3 4 (by decide)
    omega
  obtain ⟨M,hM,M',hM',nM⟩ := one_lt_card.mp hA
  obtain ⟨N,hN,N',hN',nN⟩ := one_lt_card.mp hB
  obtain ⟨h3,h4⟩ := to34 A B ne
  generalize Equiv.swap 3 A * Equiv.swap 4 (Equiv.swap 3 A B) = σ at h3 h4
  subst h3 h4
  exact (C.perm σ).doubles (s := s ∘ σ) ⟨fun i => hs.mem _,fun i => (hs.lone _).perm⟩
    (two3_perm σ (mem_filter.mp hM).1) (two3_perm σ (mem_filter.mp hM').1) (two3_perm σ (mem_filter.mp hN).1)
    (two3_perm σ (mem_filter.mp hN').1) nM nN (mem_filter.mp hM).2 (mem_filter.mp hM').2 (mem_filter.mp hN).2
    (mem_filter.mp hN').2
end Ctx
end
end FiveRich
variable {X : Finset Point} {D : Finset (Finset Point)}
theorem SevenTriple.rich_le_four (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    {T : Finset (Finset Point)} (rich : ∀ G ∈ T, Rich X D G) : T.card ≤ 4 := by
  by_contra! big
  obtain ⟨U,sub,five⟩ := exists_subset_card_eq (show 5 ≤ T.card from big)
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover h hx
  let e := (equivFinOfCardEq five).symm
  exact FiveRich.Ctx.impossible (F := fun i => (e i).1) (S := S) ⟨d,h,cap,cov,
    fun i l hil => e.injective (Subtype.ext hil),fun i => rich _ (sub (e i).2)⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
theorem tetra_block_core {β : Type*} {u : Fin 4 → Bool → β} (pair : ∀ k l, k ≠ l → ∃ i j, u k i = u l j)
    (small : ∀ z, ¬ ∀ k, ∃ i, u k i = z) {a b c m : Fin 4} (all : ∀ k, k = a ∨ k = b ∨ k = c ∨ k = m)
    (am : a ≠ m) (bm : b ≠ m) (cm : c ≠ m) {i j k : Bool} (e : u a i = u b j) (f : u a i = u c k) :
    ∃ a b c m : Fin 4, (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) ∧ ∃ i j k l, u a i = u b j ∧ u a i = u c k ∧
      u a (!i) = u b (!j) ∧ u a (!i) = u m l ∧ u c (!k) = u m (!l) := by
  have no (l) : u a i ≠ u m l := fun g => small (u a i) fun n => by
    rcases all n with rfl | rfl | rfl | rfl
    exacts [⟨_,rfl⟩,⟨_,e.symm⟩,⟨_,f.symm⟩,⟨_,g.symm⟩]
  have flip {n : Fin 4} {p : Bool} (nm : n ≠ m) (g : u a i = u n p) : ∃ l, u n (!p) = u m l := by
    obtain ⟨q,l,h⟩ := pair n m nm
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    exacts [absurd (g.trans h) (no l),⟨l,h⟩]
  obtain ⟨l,ha⟩ := flip am rfl
  obtain ⟨p,hb⟩ := flip bm e
  obtain ⟨q,hc⟩ := flip cm f
  rcases Bool.eq_or_eq_not p l with g | g <;> rcases Bool.eq_or_eq_not q l with g' | g' <;> rw [g] at hb <;> rw [g'] at hc
  · refine (small (u a (!i)) fun n => ?_).elim
    rcases all n with rfl | rfl | rfl | rfl
    exacts [⟨_,rfl⟩,⟨_,hb.trans ha.symm⟩,⟨_,hc.trans ha.symm⟩,⟨_,ha.symm⟩]
  · exact ⟨a,b,c,m,all,i,j,k,_,e,f,ha.trans hb.symm,ha,hc⟩
  · exact ⟨a,c,b,m,fun n => by have := all n; tauto,i,k,j,_,f,e,ha.trans hc.symm,ha,hb⟩
  · exact ⟨c,b,a,m,fun n => by have := all n; tauto,k,j,i,_,f.symm.trans e,f.symm,hc.trans hb.symm,hc,
      ha.trans (by rw [Bool.not_not])⟩
theorem tetra_bool : ∀ i j k : Bool, i ≠ j → i ≠ k → j = k := by decide
theorem tetra_rest : ∀ k l : Fin 4, k ≠ l →
    ∃ m n : Fin 4, m ≠ n ∧ m ≠ k ∧ m ≠ l ∧ n ≠ k ∧ n ≠ l ∧ ∀ t, t = k ∨ t = l ∨ t = m ∨ t = n := by decide
theorem tetra_distinct : ∀ a b c m : Fin 4, (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) →
    a ≠ b ∧ a ≠ c ∧ a ≠ m ∧ b ≠ c ∧ b ≠ m ∧ c ≠ m := by decide
theorem tetra_block_labels {β : Type*} {u : Fin 4 → Bool → β} (pair : ∀ k l, k ≠ l → ∃ i j, u k i = u l j)
    (small : ∀ z, ¬ ∀ k, ∃ i, u k i = z) :
    ∃ a b c m : Fin 4, (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) ∧ ∃ i j k l, u a i = u b j ∧ u a i = u c k ∧
      u a (!i) = u b (!j) ∧ u a (!i) = u m l ∧ u c (!k) = u m (!l) := by
  obtain ⟨i,p,e⟩ := pair 0 1 (by decide)
  obtain ⟨j,q,f⟩ := pair 0 2 (by decide)
  obtain ⟨k,r,g⟩ := pair 0 3 (by decide)
  by_cases ij : i = j
  · subst ij
    exact tetra_block_core pair small (by decide) (by decide) (by decide) (by decide) e f (m := 3)
  by_cases ik : i = k
  · subst ik
    exact tetra_block_core pair small (by decide) (by decide) (by decide) (by decide) e g (m := 2)
  obtain rfl := tetra_bool i j k ij ik
  exact tetra_block_core pair small (by decide) (by decide) (by decide) (by decide) f g (m := 1)
open scoped Classical
variable {X K L M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {F : Fin 4 → Finset Point} {a o p x : Point} {s : Fin 4 → Bool → Point}
structure TetraRich (X : Finset Point) (D : Finset (Finset Point)) (F : Fin 4 → Finset Point) (o : Point)
    (s : Fin 4 → Bool → Point) : Prop where
  rich : ∀ i, Rich X D (F i)
  inj : Function.Injective F
  mem : ∀ i b, s i b ∈ F i
  only : ∀ i b l, s i b ∈ F l → l = i
  ne : ∀ i, s i false ≠ s i true
  two : ∀ i, ∀ p ∈ F i, (∀ l, p ∈ F l → l = i) → ∃ b, p = s i b
  oO : o ∈ rest4 X D
  oF : ∀ i, o ∉ F i
namespace SevenTriple
theorem tetra_rich (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (rich : ∀ i, Rich X D (F i))
    (inj : Function.Injective F) : ∃ o s, TetraRich X D F o s := by
  have two (i : Fin 4) : ((F i).filter fun p => ∀ l, p ∈ F l → l = i).card = 2 := by
    choose! v vi vl using fun l (n : l ≠ i) => d.rich_meet h cap (rich i) (rich l) (inj.ne n.symm)
    have e : (F i).filter (fun p => ∀ l, p ∈ F l → l = i) = F i \ (univ.erase i).image v := by
      ext p
      simp only [mem_filter,mem_sdiff,mem_image,mem_erase,mem_univ,and_true]
      refine and_congr_right fun pi => ⟨fun g ⟨l,n,q⟩ => n (g l (q ▸ vl l n)),fun g l pl => ?_⟩
      by_contra n
      exact g ⟨l,n,(rich i).1.meet_once (rich l).1 (inj.ne (Ne.symm n)) (vi l n) (vl l n) pi pl⟩
    rw [e,card_sdiff_of_subset (image_subset_iff.mpr fun l n => vi l (ne_of_mem_erase n)),card_image_of_injOn,
      d.rich_five h cap (rich i),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    intro l hl m hm e
    have hl := ne_of_mem_erase hl
    have hm := ne_of_mem_erase hm
    by_contra n
    exact d.rich_conc h cap (rich i) (rich l) (rich m) (inj.ne hl.symm) (inj.ne hm.symm) (inj.ne n)
      (vi l hl) (vl l hl) (e ▸ vl m hm)
  choose x y ne e using fun i => card_eq_two.mp (two i)
  have hx i : x i ∈ F i ∧ ∀ l, x i ∈ F l → l = i := mem_filter.mp (e i ▸ mem_insert_self _ _)
  have hy i : y i ∈ F i ∧ ∀ l, y i ∈ F l → l = i :=
    mem_filter.mp (e i ▸ mem_insert_of_mem (mem_singleton_self _))
  have ex := d.extra h cap (rich 0) (rich 1) (rich 2) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  obtain ⟨o,ho,n⟩ : ∃ o ∈ rest4 X D \ (F 0 ∪ F 1 ∪ F 2), o ∉ F 3 := by
    by_contra! n
    have : (rest4 X D \ (F 0 ∪ F 1 ∪ F 2)).card ≤ 2 := by
      rw [← two 3]
      refine card_le_card fun p hp => mem_filter.mpr ⟨n p hp,fun l hl => ?_⟩
      have := (mem_sdiff.mp hp).2
      simp only [mem_union,not_or] at this
      fin_cases l <;> simp_all
    omega
  obtain ⟨oO,no⟩ := mem_sdiff.mp ho
  simp only [mem_union,not_or] at no
  refine ⟨o,fun i b => bif b then y i else x i,rich,inj,fun i b => ?_,fun i b => ?_,ne,fun i p hp only => ?_,oO,
    fun i => ?_⟩
  · cases b; exacts [(hx i).1,(hy i).1]
  · cases b; exacts [(hx i).2,(hy i).2]
  · have : p ∈ ({x i,y i} : Finset Point) := e i ▸ mem_filter.mpr ⟨hp,only⟩
    rcases mem_insert.mp this with q | q
    exacts [⟨false,q⟩,⟨true,mem_singleton.mp q⟩]
  · fin_cases i; exacts [no.1.1,no.1.2,no.2,n]
end SevenTriple
namespace TetraRich
theorem no_four (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (lL : IsLine X L)
    (oL : o ∈ L) (all : ∀ i, ∃ b, s i b ∈ L) : False := by
  choose b hb using all
  have mO i : s i (b i) ∈ rest4 X D := d.rich_mem h cap (q.rich i) (q.mem i _)
  have inj : Function.Injective fun i => s i (b i) := fun i j (e : s i (b i) = s j (b j)) =>
    q.only j (b j) i (e ▸ q.mem i _)
  have five : 5 ≤ (L ∩ rest4 X D).card := by
    have no : o ∉ univ.image fun i => s i (b i) := fun m => by
      obtain ⟨i,-,e⟩ := mem_image.mp m
      exact q.oF i (e ▸ q.mem i _)
    have := card_le_card (insert_subset (mem_inter.mpr ⟨oL,q.oO⟩) (image_subset_iff.mpr fun i _ =>
      mem_inter.mpr ⟨hb i,mO i⟩) : insert o (univ.image fun i => s i (b i)) ⊆ L ∩ rest4 X D)
    rwa [card_insert_of_notMem no,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at this
  have rL : Rich X D L := ⟨lL,by
    have e : L \ D.biUnion id = L ∩ rest4 X D := by
      rw [← inter_sdiff_assoc,inter_eq_left.mpr lL.sub]
    rw [e]; exact le_antisymm (d.five_max h lL) five⟩
  have no : L ∉ univ.image F := fun m => by
    obtain ⟨i,-,rfl⟩ := mem_image.mp m
    exact q.oF i oL
  have := d.rich_le_four h cap (T := insert L (univ.image F)) fun G hG => by
    rcases mem_insert.mp hG with rfl | hG
    · exact rL
    · obtain ⟨i,-,rfl⟩ := mem_image.mp hG
      exact q.rich i
  rw [card_insert_of_notMem no,card_image_of_injective _ q.inj,card_univ,Fintype.card_fin] at this
  omega
theorem pair (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) {k l : Fin 4}
    (kl : k ≠ l) : ∃ L, IsLine X L ∧ o ∈ L ∧ (∃ i, s k i ∈ L) ∧ ∃ j, s l j ∈ L := by
  obtain ⟨v,vk,vl⟩ := d.rich_meet h cap (q.rich k) (q.rich l) (q.inj.ne kl)
  have vO := d.rich_mem h cap (q.rich k) vk
  obtain ⟨E,c,-⟩ := d.four_cover h vO
  obtain ⟨m,n,mn,mk,ml,nk,nl,-⟩ := tetra_rest k l kl
  have miss {m} (a : m ≠ k) (b : m ≠ l) : v ∉ F m := fun vm => d.rich_conc h cap (q.rich k) (q.rich l) (q.rich m)
    (q.inj.ne kl) (q.inj.ne a.symm) (q.inj.ne b.symm) vk vl vm
  obtain ⟨i,hi⟩ := c.rich (q.rich m) (miss mk ml)
  obtain ⟨j,hj⟩ := c.rich (q.rich n) (miss nk nl)
  have ij : i ≠ j := fun e => mn (q.inj (hi.symm.trans (e ▸ hj)))
  obtain ⟨a,b,-,-,-,-,-,ab⟩ := tetra_rest i j ij
  have on {p} (hp : p ∈ rest4 X D) (pv : p ≠ v) (pm : p ∉ F m) (pn : p ∉ F n) : p ∈ E a ∨ p ∈ E b := by
    obtain ⟨t,ht⟩ := (c.hit p hp).mpr pv
    rcases ab t with rfl | rfl | rfl | rfl
    exacts [absurd (hi ▸ ht) pm,absurd (hj ▸ ht) pn,.inl ht,.inr ht]
  have sing {r} (hr : r = k ∨ r = l) (e) : s r e ∈ E a ∨ s r e ∈ E b := by
    refine on (d.rich_mem h cap (q.rich r) (q.mem r e)) (fun z => ?_) (fun z => ?_) fun z => ?_
    · exact kl ((q.only r e k (z ▸ vk)).trans (q.only r e l (z ▸ vl)).symm)
    · have := q.only r e m z; rcases hr with rfl | rfl <;> contradiction
    · have := q.only r e n z; rcases hr with rfl | rfl <;> contradiction
  have both {r t} (vr : v ∈ F r) (z : s r false ∈ E t) (z' : s r true ∈ E t) : False :=
    q.ne r ((c.line t).meet_once (q.rich r).1 (fun e => c.avoids vO t (e ▸ vr)) z (q.mem r _) z' (q.mem r _))
  have some {r} (hr : r = k ∨ r = l) : (∃ e, s r e ∈ E a) ∧ ∃ e, s r e ∈ E b := by
    have vr : v ∈ F r := by rcases hr with rfl | rfl <;> assumption
    rcases sing hr false with x | x <;> rcases sing hr true with y | y
    exacts [(both vr x y).elim,⟨⟨_,x⟩,_,y⟩,⟨⟨_,y⟩,_,x⟩,(both vr x y).elim]
  rcases on q.oO (fun e => q.oF k (e ▸ vk)) (q.oF m) (q.oF n) with z | z
  · exact ⟨_,c.line a,z,(some (.inl rfl)).1,(some (.inr rfl)).1⟩
  · exact ⟨_,c.line b,z,(some (.inl rfl)).2,(some (.inr rfl)).2⟩
theorem blocks (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) :
    ∃ t, TetraRich X D F o t ∧ ∃ a b c m : Fin 4, (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) ∧
      ∃ P Q R, IsLine X P ∧ IsLine X Q ∧ IsLine X R ∧ o ∈ P ∧ o ∈ Q ∧ o ∈ R ∧
        (t a false ∈ P ∧ t b false ∈ P ∧ t c false ∈ P) ∧ (t a true ∈ Q ∧ t b true ∈ Q ∧ t m false ∈ Q) ∧
        t c true ∈ R ∧ t m true ∈ R := by
  have so i b : o ≠ s i b := fun e => q.oF i (e ▸ q.mem i b)
  have sX i b : s i b ∈ X := (q.rich i).1.sub (q.mem i b)
  choose u lu ou su using fun i b => FiveRich.line_through (mem_sdiff.mp q.oO).1 (sX i b) (so i b)
  have same {L i b} (lL : IsLine X L) (oL : o ∈ L) (m : s i b ∈ L) : u i b = L := by
    by_contra n
    exact so i b ((lu i b).meet_once lL n (ou i b) oL (su i b) m)
  obtain ⟨a,b,c,m,all,i,j,k,l,e,f,g,g',w⟩ := tetra_block_labels (u := u)
    (fun k l kl => by
      obtain ⟨L,lL,oL,⟨i,hi⟩,j,hj⟩ := q.pair d h cap kl
      exact ⟨i,j,(same lL oL hi).trans (same lL oL hj).symm⟩)
    (fun z all => by
      obtain ⟨i,e⟩ := all 0
      exact q.no_four d h cap (e ▸ lu 0 i) (e ▸ ou 0 i) fun k => by
        obtain ⟨j,hj⟩ := all k
        exact ⟨j,hj ▸ su k j⟩)
  let τ (n : Fin 4) : Bool := if n = a then i else if n = b then j else if n = c then k else l
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := tetra_distinct a b c m all
  have ta : τ a = i := by simp [τ]
  have tb : τ b = j := by simp [τ,n1.symm]
  have tc : τ c = k := by simp [τ,n2.symm,n4.symm]
  have tm : τ m = l := by simp [τ,n3.symm,n5.symm,n6.symm]
  refine ⟨fun n b => s n (b ^^ τ n),⟨q.rich,q.inj,fun _ _ => q.mem _ _,fun _ _ => q.only _ _,fun n => ?_,
    fun n p hp hn => ?_,q.oO,q.oF⟩,a,b,c,m,all,u a i,u a (!i),u c (!k),lu _ _,lu _ _,lu _ _,ou _ _,ou _ _,ou _ _,?_⟩
  · have := q.ne n
    cases τ n
    exacts [this,this.symm]
  · obtain ⟨b,hb⟩ := q.two n p hp hn
    exact ⟨b ^^ τ n,by simpa using hb⟩
  · simp only [ta,tb,tc,tm,Bool.false_xor,Bool.true_xor]
    exact ⟨⟨su _ _,e ▸ su _ _,f ▸ su _ _⟩,⟨su _ _,g ▸ su _ _,g' ▸ su _ _⟩,su _ _,w ▸ su _ _⟩
end TetraRich
namespace SevenTriple
theorem full_vertex (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) {T : Finset (Finset Point)}
    (four : T.card = 4) (rich : ∀ G ∈ T, Rich X D G) (lM : IsLine X M) (full : Full X D M) :
    ∃ G ∈ T, ∃ H ∈ T, G ≠ H ∧ ∃ v ∈ M, v ∈ G ∧ v ∈ H := by
  by_contra! no
  let e := (equivFinOfCardEq four).symm
  let F (i : Fin 4) : Finset Point := (e i).1
  have inj : Function.Injective F := fun i l hil => e.injective (Subtype.ext hil)
  obtain ⟨o,s,q⟩ := d.tetra_rich h cap (F := F) (fun i => rich _ (e i).2) inj
  obtain ⟨t,q,a,b,c,m,all,P,Q,R,lP,lQ,lR,oP,oQ,oR,⟨P1,P2,P3⟩,⟨Q1,Q2,Q3⟩,R1,R2⟩ := q.blocks d h cap
  have hit (i) : ∃ b, t i b ∈ M := by
    obtain ⟨p,pM,pF⟩ := not_disjoint_iff.mp (full.2 _ (q.rich i))
    have pF := (mem_sdiff.mp pF).1
    obtain ⟨b,rfl⟩ := q.two i p pF fun l pl => by
      by_contra n
      exact no _ (e l).2 _ (e i).2 (inj.ne n) p pM pl pF
    exact ⟨b,pM⟩
  have out {L i j x y} (lL : IsLine X L) (oL : o ∈ L) (ij : i ≠ j) (iL : t i x ∈ L) (jL : t j y ∈ L)
      (iM : t i x ∈ M) (jM : t j y ∈ M) : False := by
    by_cases n : M = L
    · subst n; exact q.no_four d h cap lM oL hit
    · exact ij (q.only j y i (lM.meet_once lL n iM iL jM jL ▸ q.mem i x))
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := tetra_distinct a b c m all
  obtain ⟨x,ha⟩ := hit a
  obtain ⟨y,hb⟩ := hit b
  obtain ⟨z,hc⟩ := hit c
  obtain ⟨w,hm⟩ := hit m
  cases x <;> cases y
  · exact out lP oP n1 P1 P2 ha hb
  · cases z
    · exact out lP oP n2 P1 P3 ha hc
    · cases w
      · exact out lQ oQ n5 Q2 Q3 hb hm
      · exact out lR oR n6 R1 R2 hc hm
  · cases z
    · exact out lP oP n4 P2 P3 hb hc
    · cases w
      · exact out lQ oQ n3 Q1 Q3 ha hm
      · exact out lR oR n6 R1 R2 hc hm
  · exact out lQ oQ n1 Q1 Q2 ha hb
variable {T : Finset (Finset Point)}
theorem four_two (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (four : T.card = 4)
    (rich : ∀ G ∈ T, Rich X D G) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (lM : IsLine X M)
    (full : Full X D M) : usage S K M ≤ 2 := by
  obtain ⟨G,hG,H,hH,ne,v,vM,vG,vH⟩ := d.full_vertex h cap four rich lM full
  exact d.vertex_most_two h cap cov hK (rich G hG) (rich H hH) ne vG vH vM
theorem four_carrier (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (four : T.card = 4)
    (rich : ∀ G ∈ T, Rich X D G) (hK : K ∈ D) (ha : a ∈ K) :
    6 ≤ (through3 X D a).card+((through3 X D a).filter (Full X D)).card := by
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover h hx
  exact d.carrier_bound h cap cov hK ha fun M hM => d.four_two h cap four rich cov hK (mem_through3.mp hM).1
theorem four_node (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (four : T.card = 4)
    (rich : ∀ G ∈ T, Rich X D G) (hp : p ∈ X \ D.biUnion id) :
    7 ≤ (through3 X D p).card+2*((through3 X D p).filter (Full X D)).card := by
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover h hx
  exact d.node_seven h cap cov hp fun M hM e K hK => d.four_two h cap four rich cov hK (mem_through3.mp hM).1 e
theorem four_only (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (four : T.card = 4)
    (rich : ∀ G ∈ T, Rich X D G) (hp : p ∈ X \ D.biUnion id)
    (one : ∀ N ∈ through3 X D p, Full X D N → N = M) : 5 ≤ (through3 X D p).card := by
  have a := d.four_node h cap four rich hp
  have : ((through3 X D p).filter (Full X D)).card ≤ 1 := card_le_one.mpr fun M hM N hN => by
    obtain ⟨hM,e⟩ := mem_filter.mp hM
    obtain ⟨hN,f⟩ := mem_filter.mp hN
    exact (one M hM e).trans (one N hN f).symm
  omega
end SevenTriple
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X M : Finset Point} {D : Finset (Finset Point)} {F : Fin 4 → Finset Point} {o v : Point}
  {s : Fin 4 → Bool → Point}
def Vss (X : Finset Point) (F : Fin 4 → Finset Point) (s : Fin 4 → Bool → Point) (M : Finset Point) : Prop :=
  IsLine X M ∧ ∃ a b c m : Fin 4, (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) ∧ (∃ v ∈ M, v ∈ F a ∧ v ∈ F b) ∧
    (∃ i, s c i ∈ M) ∧ ∃ j, s m j ∈ M
def vssLines (X : Finset Point) (F : Fin 4 → Finset Point) (s : Fin 4 → Bool → Point) : Finset (Finset Point) :=
  X.powerset.filter (Vss X F s)
theorem mem_vssLines : M ∈ vssLines X F s ↔ Vss X F s M :=
  mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
namespace TetraRich
theorem full_shape (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (lM : IsLine X M) (full : Full X D M) :
    (∃ a b c m : Fin 4, (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) ∧ (∃ v ∈ M, v ∈ F a ∧ v ∈ F b) ∧
      ∃ w ∈ M, w ∈ F c ∧ w ∈ F m) ∨ Vss X F s M := by
  obtain ⟨G,hG,H,hH,GH,v,vM,vG,vH⟩ := d.full_vertex h cap (T := univ.image F)
    (by rw [card_image_of_injective _ q.inj,card_univ,Fintype.card_fin])
    (fun G hG => by obtain ⟨i,-,rfl⟩ := mem_image.mp hG; exact q.rich i) lM full
  obtain ⟨a,-,rfl⟩ := mem_image.mp hG
  obtain ⟨b,-,rfl⟩ := mem_image.mp hH
  have ab : a ≠ b := fun e => GH (congrArg F e)
  obtain ⟨c,m,cm,ca,cb,ma,mb,all⟩ := tetra_rest a b ab
  have off {r} (vr : v ∈ F r) {p} (pM : p ∈ M) (pr : p ∈ F r) : p = v :=
    lM.meet_once (q.rich r).1 (fun e => full.1 (e ▸ q.rich r)) pM pr vM vr
  have hit (r) (ra : r ≠ a) (rb : r ≠ b) : ∃ p ∈ M, p ∈ F r ∧ p ∉ F a ∧ p ∉ F b := by
    obtain ⟨p,pM,pF⟩ := not_disjoint_iff.mp (full.2 _ (q.rich r))
    have pF := (mem_sdiff.mp pF).1
    have no (e : p = v) : False := d.rich_conc h cap (q.rich a) (q.rich b) (q.rich r) (q.inj.ne ab)
      (q.inj.ne ra.symm) (q.inj.ne rb.symm) vG vH (e ▸ pF)
    exact ⟨p,pM,pF,fun z => no (off vG pM z),fun z => no (off vH pM z)⟩
  obtain ⟨x,xM,xc,xa,xb⟩ := hit c ca cb
  obtain ⟨y,yM,ym,ya,yb⟩ := hit m ma mb
  by_cases xm : x ∈ F m
  · exact .inl ⟨a,b,c,m,all,⟨v,vM,vG,vH⟩,x,xM,xc,xm⟩
  by_cases yc : y ∈ F c
  · exact .inl ⟨a,b,c,m,all,⟨v,vM,vG,vH⟩,y,yM,yc,ym⟩
  obtain ⟨i,rfl⟩ := q.two c x xc fun l hl => by
    rcases all l with rfl | rfl | rfl | rfl
    exacts [absurd hl xa,absurd hl xb,rfl,absurd hl xm]
  obtain ⟨j,rfl⟩ := q.two m y ym fun l hl => by
    rcases all l with rfl | rfl | rfl | rfl
    exacts [absurd hl ya,absurd hl yb,absurd hl yc,rfl]
  exact .inr ⟨lM,a,b,c,m,all,⟨v,vM,vG,vH⟩,⟨i,xM⟩,j,yM⟩
theorem on_rich (q : TetraRich X D F o s) (lM : IsLine X M) {a b : Fin 4} (ab : a ≠ b) (vM : v ∈ M) (va : v ∈ F a)
    (vb : v ∈ F b) {i} (sM : s a i ∈ M) : M = F a := by
  by_contra n
  have e := lM.meet_once (q.rich a).1 n vM va sM (q.mem a i)
  exact ab (q.only a i b (e ▸ vb)).symm
theorem single_vss (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (r : Fin 4)
    (x : Bool) : ∃ M ∈ through3 X D (s r x), Full X D M ∧ Vss X F s M := by
  obtain ⟨M,hM,full⟩ := d.exists_full h cap (d.rich_mem h cap (q.rich r) (q.mem r x))
  obtain ⟨lM,sM,-⟩ := mem_through3.mp hM
  refine ⟨M,hM,full,(q.full_shape d h cap lM full).resolve_left ?_⟩
  rintro ⟨a,b,c,m,all,⟨v,vM,va,vb⟩,w,wM,wc,wm⟩
  obtain ⟨ab,-,-,-,-,cm⟩ := tetra_distinct a b c m all
  have no {t : Fin 4} (e : M = F t) : False := full.1 (e ▸ q.rich t)
  rcases all r with rfl | rfl | rfl | rfl
  exacts [no (q.on_rich lM ab vM va vb sM),no (q.on_rich lM ab.symm vM vb va sM),
    no (q.on_rich lM cm wM wc wm sM),no (q.on_rich lM cm.symm wM wm wc sM)]
theorem vss_two (q : TetraRich X D F o s) (g : Vss X F s M) :
    ((univ : Finset (Fin 4 × Bool)).filter fun p => s p.1 p.2 ∈ M).card ≤ 2 := by
  obtain ⟨lM,a,b,c,m,all,⟨v,vM,va,vb⟩,⟨i,hi⟩,j,hj⟩ := g
  obtain ⟨ab,ac,-,bc,-,cm⟩ := tetra_distinct a b c m all
  have ne {t r y} (tr : t ≠ r) (hy : s r y ∈ M) : M ≠ F t := fun e => tr (q.only r y t (e ▸ hy))
  have one {r y z} (n : M ≠ F r) (hy : s r y ∈ M) (hz : s r z ∈ M) : y = z := by
    have e := lM.meet_once (q.rich r).1 n hy (q.mem r y) hz (q.mem r z)
    have := q.ne r
    cases y <;> cases z <;> simp_all
  refine (card_le_card (t := {(c,i),(m,j)}) fun p hp => ?_).trans card_le_two
  obtain ⟨r,y⟩ := p
  have hy : s r y ∈ M := (mem_filter.mp hp).2
  rcases all r with rfl | rfl | rfl | rfl
  · exact absurd (q.on_rich lM ab vM va vb hy) (ne ac hi)
  · exact absurd (q.on_rich lM ab.symm vM vb va hy) (ne bc hi)
  · exact mem_insert.mpr (.inl (by rw [one (ne cm hj) hy hi]))
  · exact mem_insert.mpr (.inr (mem_singleton.mpr (by rw [one (ne cm.symm hi) hy hj])))
theorem poor_count (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) :
    16 ≤ 2*(vssLines X F s).card+
      ((univ : Finset (Fin 4 × Bool)).filter fun p => 5 ≤ (through3 X D (s p.1 p.2)).card).card := by
  have low (p : Fin 4 × Bool) : 2 ≤ ((vssLines X F s).filter (s p.1 p.2 ∈ ·)).card+
      if 5 ≤ (through3 X D (s p.1 p.2)).card then 1 else 0 := by
    obtain ⟨M,hM,full,g⟩ := q.single_vss d h cap p.1 p.2
    have mM : M ∈ (vssLines X F s).filter (s p.1 p.2 ∈ ·) :=
      mem_filter.mpr ⟨mem_vssLines.mpr g,(mem_through3.mp hM).2.1⟩
    have pos := card_pos.mpr ⟨M,mM⟩
    split_ifs with five
    · omega
    by_contra lt
    refine five (d.four_only h cap (T := univ.image F) (M := M)
      (by rw [card_image_of_injective _ q.inj,card_univ,Fintype.card_fin])
      (fun G hG => by obtain ⟨i,-,rfl⟩ := mem_image.mp hG; exact q.rich i)
      (d.rich_mem h cap (q.rich p.1) (q.mem p.1 p.2)) fun N hN fN => ?_)
    obtain ⟨lN,sN,-⟩ := mem_through3.mp hN
    refine card_le_one.mp (by omega) N (mem_filter.mpr ⟨mem_vssLines.mpr ?_,sN⟩) M mM
    refine (q.full_shape d h cap lN fN).resolve_left ?_
    rintro ⟨a,b,c,m,all,⟨v,vM,va,vb⟩,w,wM,wc,wm⟩
    obtain ⟨ab,-,-,-,-,cm⟩ := tetra_distinct a b c m all
    have no {t : Fin 4} (e : N = F t) : False := fN.1 (e ▸ q.rich t)
    obtain ⟨r,y⟩ := p
    rcases all r with rfl | rfl | rfl | rfl
    exacts [no (q.on_rich lN ab vM va vb sN),no (q.on_rich lN ab.symm vM vb va sN),
      no (q.on_rich lN cm wM wc wm sN),no (q.on_rich lN cm.symm wM wm wc sN)]
  have sum := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin 4 × Bool))) => low p
  have swap : ∑ p : Fin 4 × Bool, ((vssLines X F s).filter (s p.1 p.2 ∈ ·)).card =
      ∑ M ∈ vssLines X F s, ((univ : Finset (Fin 4 × Bool)).filter fun p => s p.1 p.2 ∈ M).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (p : Fin 4 × Bool) M => s p.1 p.2 ∈ M
  have high := sum_le_sum fun M (hM : M ∈ vssLines X F s) => q.vss_two (mem_vssLines.mp hM)
  rw [sum_add_distrib,swap,← card_filter] at sum
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at sum high
  omega
end TetraRich
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X K A B M N : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {u : Finset Point → Equation} {κ α β δ : Equation} {x y o : Point}
  {F : Fin 4 → Finset Point} {s : Fin 4 → Bool → Point}
def Back (S : Point → Finset (Finset Point)) (K : Finset Point) (y : Point) : Prop :=
  ∃ x ∈ K, x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card
def defect (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point)) (K : Finset Point) :
    ℕ := ∑ y ∈ K, (6+(if Back S K y then 1 else 0)-(through3 X D y).card)
def fullLines (X : Finset Point) (D : Finset (Finset Point)) : Finset (Finset Point) :=
  X.powerset.filter fun M => IsLine X M ∧ Full X D M
theorem mem_fullLines : M ∈ fullLines X D ↔ IsLine X M ∧ Full X D M :=
  mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
namespace SevenTriple
theorem back_sum (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (hy : y ∈ K) :
    6+(if Back S K y then 1 else 0) ≤ ∑ M ∈ through3 X D y, usage S K M := by
  split_ifs with b
  · obtain ⟨x,hx,ne,t⟩ := b
    exact d.carrier_seven cov hK hy hx ne t
  · exact d.carrier_six cov hK hy
theorem defect_users (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hK : K ∈ D) (two : ∀ M, IsLine X M → Full X D M → usage S K M ≤ 2) :
    defect X D S K ≤ ((fullLines X D).filter fun M => 2 ≤ usage S K M).card := by
  set W := (fullLines X D).filter fun M => 2 ≤ usage S K M
  have low : ∀ y ∈ K, 6+(if Back S K y then 1 else 0)-(through3 X D y).card ≤ (W.filter (y ∈ ·)).card := by
    intro y hy
    have a := d.back_sum cov hK hy
    have b : ∑ M ∈ through3 X D y, usage S K M ≤
        ∑ M ∈ through3 X D y, (1+if 2 ≤ usage S K M then 1 else 0) := sum_le_sum fun M hM => by
      by_cases f : Full X D M
      · have := two M (mem_through3.mp hM).1 f
        split_ifs <;> omega
      · exact (d.plain_once h cap cov hK f).trans (Nat.le_add_right _ _)
    have c : ((through3 X D y).filter fun M => 2 ≤ usage S K M).card ≤ (W.filter (y ∈ ·)).card :=
      card_le_card fun M hM => by
        obtain ⟨hM,t⟩ := mem_filter.mp hM
        obtain ⟨lM,yM,-⟩ := mem_through3.mp hM
        have f : Full X D M := by
          by_contra n
          have := d.plain_once h cap cov hK n
          omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_fullLines.mpr ⟨lM,f⟩,t⟩,yM⟩
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at b
    omega
  have swap : ∑ y ∈ K, (W.filter (y ∈ ·)).card = ∑ M ∈ W, (K.filter (· ∈ M)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun (y : Point) M => y ∈ M
  have once := sum_le_card_nsmul W (fun M => (K.filter (· ∈ M)).card) 1 fun M hM => by
    obtain ⟨hM,t⟩ := mem_filter.mp hM
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < usage S K M by omega)
    obtain ⟨xK,mx⟩ := mem_filter.mp hx
    have ne : M ≠ K := fun e => cover_avoids (cov x ((d.seven K hK).1.sub xK)) mx (e ▸ xK)
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨aK,aM⟩ := mem_filter.mp ha
    obtain ⟨bK,bM⟩ := mem_filter.mp hb
    exact (mem_fullLines.mp hM).1.meet_once (d.seven K hK).1 ne aM aK bM bK
  rw [smul_eq_mul,mul_one] at once
  exact (sum_le_sum low).trans (swap.le.trans once)
section
variable (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (hx : x ∈ K) (hy : y ∈ K)
  (hu : Eqs X u) (ha : A ∈ D) (hb : B ∈ D) (ak : A ≠ K) (bk : B ≠ K) (ab : A ≠ B)
  (ck : Carries κ K) (ca : Carries α A) (cb : Carries β B)
include d cov hK hx hy hu ha hb ak bk ab
theorem twice_iff (ex : Extra (S x) (K.erase x) N) :
    (x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card) ↔ ev (u N) y = 0 := by
  have xX := (d.seven K hK).1.sub hx
  have c := cov x xX
  rw [hu.ev_zero (c.2.1 N ex.1) ((d.seven K hK).1.sub hy)]
  have f := d.frame cov hK hx ha hb ak bk ab ex
  constructor
  · rintro ⟨ne,t⟩
    rw [f.hits (mem_erase.mpr ⟨ne.symm,hy⟩)] at t
    by_contra n
    rw [if_neg n] at t
    omega
  · intro yN
    have ne : x ≠ y := fun e => cover_avoids c ex.1 (e ▸ yN)
    exact ⟨ne,by rw [f.hits (mem_erase.mpr ⟨ne.symm,hy⟩),if_pos yN]⟩
include ck ca cb
theorem twice_shift (det : det3 κ α β ≠ 0) : (x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card) ↔
    cyc K A B κ α β * (ev α y * ev β x) = -(cyc K B A κ β α * (ev β y * ev α x)) := by
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have f := d.frame cov hK hx ha hb ak bk ab ex
  rw [d.twice_iff cov hK hx hy hu ha hb ak bk ab ex]
  have l := f.law_on hx hu ck ca cb
  have e := det3_at (ck.2 y hy) (u N) α β
  constructor
  · intro z
    rw [z,zero_mul] at e
    apply mul_left_cancel₀ (f.det_ne hu ck ca)
    linear_combination ev α y * l + cyc K B A κ β α * ev α x * e
  · intro i
    have c0 : cyc K A B κ α β ≠ 0 := cyc_ne (f.nz ck ca).1
      (fun p hp => ((f.swap.nz ck cb).2.2 p hp).1) fun p hp => ((f.nz ck ca).2.2 p hp).2
    refine (mul_eq_zero.mp ?_).resolve_right det
    apply mul_left_cancel₀ (mul_ne_zero c0 ((f.swap.nz ck cb).1 x hx))
    linear_combination -(cyc K A B κ α β * ev β x) * e + ev β y * l - det3 (u N) κ β * i
theorem twice_shift_add (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (det : det3 κ α δ ≠ 0) :
    (x ≠ y ∧ 2 ≤ ((S x).filter (y ∈ ·)).card) ↔
      ev δ y / ev α y = ev δ x / ev α x - cyc_add K A B κ α β δ := by
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have f := d.frame cov hK hx ha hb ak bk ab ex
  rw [d.twice_iff cov hK hx hy hu ha hb ak bk ab ex,← f.law_add_on hx hu ck ca cb sum δ,
    div_eq_div_iff ((f.nz ck ca).1 y hy) (f.det_ne hu ck ca)]
  have e := det3_at (ck.2 y hy) (u N) α δ
  constructor
  · intro z
    rw [z,zero_mul] at e
    linear_combination e
  · intro i
    refine (mul_eq_zero.mp ?_).resolve_right det
    linear_combination i - e
omit hx in
theorem back_iff (det : det3 κ α β ≠ 0) : Back S K y ↔
    ∃ x ∈ K, cyc K A B κ α β * (ev α y * ev β x) = -(cyc K B A κ β α * (ev β y * ev α x)) :=
  exists_congr fun _ => and_congr_right fun hx =>
    d.twice_shift cov hK hx hy hu ha hb ak bk ab ck ca cb det
omit hx in
theorem back_add_iff (sum : ∀ p, ev κ p + ev α p + ev β p = 0) (det : det3 κ α δ ≠ 0) : Back S K y ↔
    ∃ x ∈ K, ev δ y / ev α y = ev δ x / ev α x - cyc_add K A B κ α β δ :=
  exists_congr fun _ => and_congr_right fun hx =>
    d.twice_shift_add cov hK hx hy hu ha hb ak bk ab ck ca cb sum det
end
end SevenTriple
namespace TetraRich
theorem join_three (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    {W : Finset (Finset Point)} (hW : ∀ M ∈ W, IsLine X M ∧ ∃ a b c m : Fin 4,
      (∀ k, k = a ∨ k = b ∨ k = c ∨ k = m) ∧ (∃ v ∈ M, v ∈ F a ∧ v ∈ F b) ∧ ∃ w ∈ M, w ∈ F c ∧ w ∈ F m) :
    W.card ≤ 3 := by
  have norm : ∀ M ∈ W, ∃ t : Fin 4, t ≠ 0 ∧ (∃ v ∈ M, v ∈ F 0 ∧ v ∈ F t) ∧
      ∃ w ∈ M, ∀ k, k ≠ 0 → k ≠ t → w ∈ F k := fun M hM => by
    obtain ⟨-,a,b,c,m,all,⟨v,vM,va,vb⟩,w,wM,wc,wm⟩ := hW M hM
    obtain ⟨ab,ac,am,bc,bm,cm⟩ := tetra_distinct a b c m all
    have vs {k} (hk : k = a ∨ k = b) : v ∈ F k := by rcases hk with rfl | rfl <;> assumption
    have ws {k} (hk : k = c ∨ k = m) : w ∈ F k := by rcases hk with rfl | rfl <;> assumption
    rcases all 0 with e | e | e | e
    · exact ⟨b,e ▸ ab.symm,⟨v,vM,vs (.inl e),vb⟩,w,wM,fun k _ _ => ws (by have := all k; simp_all)⟩
    · exact ⟨a,e ▸ ab,⟨v,vM,vs (.inr e),va⟩,w,wM,fun k _ _ => ws (by have := all k; simp_all)⟩
    · exact ⟨m,e ▸ cm.symm,⟨w,wM,ws (.inl e),wm⟩,v,vM,fun k _ _ => vs (by have := all k; simp_all)⟩
    · exact ⟨c,e ▸ cm,⟨w,wM,ws (.inr e),wc⟩,v,vM,fun k _ _ => vs (by have := all k; simp_all)⟩
  choose! t t0 hv hw using norm
  refine (card_le_card_of_injOn t (t := univ.erase 0) (fun M hM => mem_erase.mpr ⟨t0 M hM,mem_univ _⟩)
    fun M hM N hN e => ?_).trans (by decide)
  obtain ⟨v,vM,v0,vt⟩ := hv M hM
  obtain ⟨v',vN,v0',vt'⟩ := hv N hN
  obtain ⟨w,wM,hw1⟩ := hw M hM
  obtain ⟨w',wN,hw2⟩ := hw N hN
  obtain ⟨k,l,kl,k0,kt,l0,lt,-⟩ := tetra_rest 0 (t M) (t0 M hM).symm
  have n0 := q.inj.ne (t0 M hM).symm
  obtain rfl := (q.rich 0).1.meet_once (q.rich (t M)).1 n0 v0 vt v0' (e ▸ vt')
  obtain rfl := (q.rich k).1.meet_once (q.rich l).1 (q.inj.ne kl) (hw1 k k0 kt) (hw1 l l0 lt)
    (hw2 k k0 (e ▸ kt)) (hw2 l l0 (e ▸ lt))
  by_contra n
  obtain rfl := (hW M hM).1.meet_once (hW N hN).1 n vM vN wM wN
  exact d.rich_conc h cap (q.rich 0) (q.rich (t M)) (q.rich k) n0 (q.inj.ne k0.symm) (q.inj.ne kt.symm) v0 vt
    (hw1 k k0 kt)
theorem full_count (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7) :
    (fullLines X D).card ≤ 3+(vssLines X F s).card := by
  have three := q.join_three d h cap (W := (fullLines X D).filter fun M => M ∉ vssLines X F s) fun M hM => by
    obtain ⟨hM,no⟩ := mem_filter.mp hM
    obtain ⟨lM,f⟩ := mem_fullLines.mp hM
    exact ⟨lM,(q.full_shape d h cap lM f).resolve_right fun g => no (mem_vssLines.mpr g)⟩
  have rest : ((fullLines X D).filter (· ∈ vssLines X F s)).card ≤ (vssLines X F s).card :=
    card_le_card fun M hM => (mem_filter.mp hM).2
  have := card_filter_add_card_filter_not (s := fullLines X D) (· ∈ vssLines X F s)
  omega
theorem defect_two (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) :
    defect X D S K ≤ ((fullLines X D).filter fun M => 2 ≤ usage S K M).card :=
  d.defect_users h cap cov hK fun _ lM f => d.four_two h cap (T := univ.image F)
    (by rw [card_image_of_injective _ q.inj,card_univ,Fintype.card_fin])
    (fun G hG => by obtain ⟨i,-,rfl⟩ := mem_image.mp hG; exact q.rich i) cov hK lM f
theorem defect_le (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) : defect X D S K ≤ 3+(vssLines X F s).card :=
  (q.defect_two d h cap cov hK).trans ((card_filter_le _ _).trans (q.full_count d h cap))
theorem few_vss (q : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (six : (vssLines X F s).card ≤ 6) : (∀ K ∈ D, defect X D S K ≤ 9) ∧
      4 ≤ ((univ : Finset (Fin 4 × Bool)).filter fun p => 5 ≤ (through3 X D (s p.1 p.2)).card).card := by
  refine ⟨fun K hK => (q.defect_le d h cap cov hK).trans (by omega),?_⟩
  have := q.poor_count d h cap
  omega
end TetraRich
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def solCount (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) : ℕ := (B.filter fun b => ∃ c ∈ C, T a b c).card
def arithDefect (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : ℕ :=
  ∑ a ∈ A, (6+(if ∃ x ∈ A, Sh x a then 1 else 0)-solCount T B C a)
structure CarrierNumbers (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset ℝ) : Prop where
  seven : A.card = 7 ∧ B.card = 7 ∧ C.card = 7
  three : (∀ a ∈ A, 3 ≤ solCount T B C a) ∧ (∀ b ∈ B, 3 ≤ solCount T C A b) ∧ ∀ c ∈ C, 3 ≤ solCount T A B c
  nine : arithDefect T Sh A B C ≤ 9 ∧ arithDefect T Sh B C A ≤ 9 ∧ arithDefect T Sh C A B ≤ 9
def MulClaim : Prop := ∀ A B C : Finset ℝ, 0 ∉ A → 0 ∉ B → 0 ∉ C →
  (∏ a ∈ A, a)*(∏ b ∈ B, b)*(∏ c ∈ C, c) ≠ 1 →
  CarrierNumbers (fun a b c => a*b*c = 1) (fun x y => y*((∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c) = x) A B C →
  ∀ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
    (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card) → Q.card ≤ 3
def AddClaim : Prop := ∀ A B C : Finset ℝ, (∑ a ∈ A, a)+(∑ b ∈ B, b)+(∑ c ∈ C, c) ≠ 0 →
  CarrierNumbers (fun a b c => a+b+c = 0) (fun x y => y+((∑ a ∈ A, a)+(∑ b ∈ B, b)+∑ c ∈ C, c) = x) A B C →
  ∀ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, p.1 ≠ 0 ∧ p.1 ≠ -1 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
    (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2-t.1*p.1+p.2 = 0).card) → Q.card ≤ 3
def SmallDefectClaim : Prop := MulClaim ∧ AddClaim
variable {X K A B C M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {T : ℝ → ℝ → ℝ → Prop} {Sh : ℝ → ℝ → Prop} {f g k : Point → ℝ} {u : Finset Point → Equation}
  {w κ α β δ : Equation} {p q r z y : Point}
structure Chart (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point))
    (T : ℝ → ℝ → ℝ → Prop) (Sh : ℝ → ℝ → Prop) (A B C : Finset Point) (f g k : Point → ℝ) : Prop where
  mem : A ∈ D ∧ B ∈ D ∧ C ∈ D
  ne : A ≠ B ∧ B ≠ C ∧ C ≠ A
  inj : Set.InjOn f A ∧ Set.InjOn g B ∧ Set.InjOn k C
  on : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ C, T (f p) (g q) (k r) ↔ ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M ∧ r ∈ M
  back : (∀ y ∈ A, Back S A y ↔ ∃ x ∈ A, Sh (f x) (f y)) ∧ (∀ y ∈ B, Back S B y ↔ ∃ x ∈ B, Sh (g x) (g y)) ∧
    ∀ y ∈ C, Back S C y ↔ ∃ x ∈ C, Sh (k x) (k y)
  rot : ∀ a b c, T a b c ↔ T b c a
namespace Chart
theorem rotate (c : Chart X D S T Sh A B C f g k) : Chart X D S T Sh B C A g k f :=
  ⟨⟨c.mem.2.1,c.mem.2.2,c.mem.1⟩,⟨c.ne.2.1,c.ne.2.2,c.ne.1⟩,⟨c.inj.2.1,c.inj.2.2,c.inj.1⟩,
    fun q hq r hr p hp => (c.rot _ _ _).symm.trans ((c.on p hp q hq r hr).trans
      (exists_congr fun _ => by tauto)),⟨c.back.2.1,c.back.2.2,c.back.1⟩,c.rot⟩
theorem all (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) {L : Finset Point} (hL : L ∈ D) :
    L = A ∨ L = B ∨ L = C := by
  have e : ({A,B,C} : Finset (Finset Point)) = D := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,c.mem.1,c.mem.2.1,c.mem.2.2])
    (by rw [d.size,card_eq_three.mpr ⟨A,B,C,c.ne.1,c.ne.2.2.symm,c.ne.2.1,rfl⟩])
  rw [← e] at hL
  simpa using hL
theorem count (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) (hp : p ∈ A) :
    solCount T (B.image g) (C.image k) (f p) = (through3 X D p).card := by
  have lB := (d.seven B c.mem.2.1).1
  have pB : p ∉ B := disjoint_left.mp (d.apart A c.mem.1 B c.mem.2.1 c.ne.1) hp
  unfold solCount
  rw [filter_image,card_image_of_injOn (c.inj.2.1.mono fun q hq => (mem_filter.mp hq).1)]
  have ex : ∀ M ∈ through3 X D p, ∃ q ∈ B, q ∈ M := fun M hM => by
    obtain ⟨q,qM,qB⟩ := not_disjoint_iff.mp ((mem_through3.mp hM).2.2 B c.mem.2.1)
    exact ⟨q,qB,qM⟩
  choose! t tB tM using ex
  symm
  refine card_nbij t (fun M hM => ?_) (fun M hM N hN e => ?_) fun q hq => ?_
  · obtain ⟨lM,pM,all⟩ := mem_through3.mp hM
    obtain ⟨r,rM,rC⟩ := not_disjoint_iff.mp (all C c.mem.2.2)
    exact mem_filter.mpr ⟨tB M hM,_,mem_image_of_mem k rC,(c.on p hp _ (tB M hM) r rC).mpr ⟨M,lM,pM,tM M hM,rM⟩⟩
  · obtain ⟨lM,pM,-⟩ := mem_through3.mp hM
    obtain ⟨lN,pN,-⟩ := mem_through3.mp hN
    by_contra n
    exact pB (lM.meet_once lN n pM pN (tM M hM) (e ▸ tM N hN) ▸ tB M hM)
  · obtain ⟨qB,v,hv,s⟩ := mem_filter.mp hq
    obtain ⟨r,rC,rfl⟩ := mem_image.mp hv
    obtain ⟨M,lM,pM,qM,rM⟩ := (c.on p hp q qB r rC).mp s
    have hM : M ∈ through3 X D p := mem_through3.mpr ⟨lM,pM,fun L hL => by
      rcases c.all d hL with rfl | rfl | rfl
      exacts [not_disjoint_iff.mpr ⟨p,pM,hp⟩,not_disjoint_iff.mpr ⟨q,qM,qB⟩,not_disjoint_iff.mpr ⟨r,rM,rC⟩]⟩
    exact ⟨M,hM,lM.meet_once lB (fun e => pB (e ▸ pM)) (tM M hM) (tB M hM) qM qB⟩
theorem defect_eq (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) :
    arithDefect T Sh (A.image f) (B.image g) (C.image k) = defect X D S A := by
  unfold arithDefect defect
  rw [sum_image c.inj.1]
  refine sum_congr rfl fun p hp => ?_
  rw [c.count d hp]
  have : (∃ x ∈ A.image f, Sh x (f p)) ↔ Back S A p := by
    rw [c.back.1 p hp]; simp
  simp only [this]
theorem numbers (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D)
    (low : ∀ K ∈ D, ∀ p ∈ K, 3 ≤ (through3 X D p).card) (nine : ∀ K ∈ D, defect X D S K ≤ 9) :
    CarrierNumbers T Sh (A.image f) (B.image g) (C.image k) := by
  have three {A B C f g k} (c : Chart X D S T Sh A B C f g k) :
      ∀ a ∈ A.image f, 3 ≤ solCount T (B.image g) (C.image k) a := fun a ha => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    rw [c.count d hp]
    exact low A c.mem.1 p hp
  refine ⟨⟨?_,?_,?_⟩,⟨three c,three c.rotate,three c.rotate.rotate⟩,?_,?_,?_⟩
  · rw [card_image_of_injOn c.inj.1,(d.seven A c.mem.1).2]
  · rw [card_image_of_injOn c.inj.2.1,(d.seven B c.mem.2.1).2]
  · rw [card_image_of_injOn c.inj.2.2,(d.seven C c.mem.2.2).2]
  · exact (c.defect_eq d).le.trans (nine A c.mem.1)
  · exact (c.rotate.defect_eq d).le.trans (nine B c.mem.2.1)
  · exact (c.rotate.rotate.defect_eq d).le.trans (nine C c.mem.2.2)
theorem point (c : Chart X D S T Sh A B C f g k) (d : SevenTriple X D) {R : ℝ → ℝ → Prop}
    (hR : ∀ M, IsLine X M → z ∈ M → ∀ p ∈ A, p ∈ M → ∀ q ∈ B, q ∈ M → R (f p) (g q)) :
    (through3 X D z).card ≤ ((A.image f ×ˢ B.image g).filter fun t =>
      (∃ v ∈ C.image k, T t.1 t.2 v) ∧ R t.1 t.2).card := by
  have ex {L} (hL : L ∈ D) : ∀ M ∈ through3 X D z, ∃ q ∈ L, q ∈ M := fun M hM => by
    obtain ⟨q,qM,qB⟩ := not_disjoint_iff.mp ((mem_through3.mp hM).2.2 L hL)
    exact ⟨q,qB,qM⟩
  choose! a aA aM using ex c.mem.1
  choose! b bB bM using ex c.mem.2.1
  refine card_le_card_of_injOn (fun M => (f (a M),g (b M))) (fun M hM => ?_) fun M hM N hN e => ?_
  · obtain ⟨lM,zM,-⟩ := mem_through3.mp hM
    obtain ⟨r,rC,rM⟩ := ex c.mem.2.2 M hM
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f (aA M hM),mem_image_of_mem g (bB M hM)⟩,
      ⟨_,mem_image_of_mem k rC,(c.on _ (aA M hM) _ (bB M hM) r rC).mpr ⟨M,lM,aM M hM,bM M hM,rM⟩⟩,
      hR M lM zM _ (aA M hM) (aM M hM) _ (bB M hM) (bM M hM)⟩
  · obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have e1 := c.inj.1 (aA M hM) (aA N hN) e1
    have e2 := c.inj.2.1 (bB M hM) (bB N hN) e2
    by_contra n
    have := (mem_through3.mp hM).1.meet_once (mem_through3.mp hN).1 n (aM M hM) (e1 ▸ aM N hN) (bM M hM)
      (e2 ▸ bM N hN)
    exact disjoint_left.mp (d.apart A c.mem.1 B c.mem.2.1 c.ne.1) (aA M hM) (this ▸ bB M hM)
end Chart
theorem not_all_zero (hw : proper w) (z : ∀ p, ev w p = 0) : False := by
  have a := z (0,0)
  have b := z (1,0)
  have c := z (0,1)
  unfold ev at a b c
  norm_num at a b c
  rcases hw with h | h
  · exact h (by linarith)
  · exact h (by linarith)
theorem expand (w κ α β : Equation) (p : Point) : det3 κ α β * ev w p =
    det3 w β κ * ev α p + det3 w κ α * ev β p + det3 w α β * ev κ p := by unfold det3 ev; ring
theorem same_point (det : det3 κ α β ≠ 0) {t : ℝ} (e1 : ev α z = t*ev α p) (e2 : ev β z = t*ev β p)
    (e3 : ev κ z = t*ev κ p) : z = p := by
  have key (w : Equation) (h : ev w p = 0) : ev w z = 0 := by
    have a := expand w κ α β p
    have b := expand w κ α β z
    rw [h,mul_zero] at a
    rw [e1,e2,e3] at b
    exact (mul_eq_zero.mp (b.trans (by linear_combination -t*a))).resolve_left det
  have a := key (1,0,-p.1) (by unfold ev; ring)
  have b := key (0,1,-p.2) (by unfold ev; ring)
  unfold ev at a b
  exact Prod.ext (by linarith) (by linarith)
theorem mul_line (det : det3 κ α β ≠ 0) (hw : proper w) (wp : ev w p = 0) (wq : ev w q = 0) (ap : ev α p = 0)
    (bq : ev β q = 0) (bp : ev β p ≠ 0) (kp : ev κ p ≠ 0) (aq : ev α q ≠ 0) :
    ∃ x1 x2 x3 : ℝ, x1 ≠ 0 ∧ x3 ≠ 0 ∧ -ev β p/ev κ p = x1/x3 ∧ -ev κ q/ev α q = x2/x1 ∧
      ∀ z, ev w z = 0 ↔ x2*ev α z+x3*ev β z+x1*ev κ z = 0 := by
  have iff z : ev w z = 0 ↔ det3 w β κ*ev α z+det3 w κ α*ev β z+det3 w α β*ev κ z = 0 := by
    rw [← expand w κ α β z,mul_eq_zero,or_iff_right det]
  have h1 := (iff p).mp wp
  have h2 := (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n1 : det3 w α β ≠ 0 := fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y := (mul_eq_zero.mp h1).resolve_right bp
    have x := (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have n3 : det3 w κ α ≠ 0 := fun z => by
    rw [z,zero_mul,zero_add] at h1
    exact mul_ne_zero n1 kp h1
  refine ⟨_,_,_,n1,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff kp n3]; linear_combination -h1
  · rw [div_eq_div_iff aq n1]; linear_combination -h2
theorem add_line (det : det3 δ α β ≠ 0) (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (hw : proper w) (wp : ev w p = 0)
    (wq : ev w q = 0) (ap : ev α p = 0) (bq : ev β q = 0) (bp : ev β p ≠ 0) (aq : ev α q ≠ 0) :
    ∃ y1 y2 y3 : ℝ, y3 ≠ 0 ∧ ev δ p/ev β p = -y2/y3 ∧ ev δ q/ev κ q = y1/y3 ∧
      ∀ z, ev w z = 0 ↔ y1*ev α z+y2*ev β z+y3*ev δ z = 0 := by
  have iff z : ev w z = 0 ↔ det3 w β δ*ev α z+det3 w δ α*ev β z+det3 w α β*ev δ z = 0 := by
    rw [← expand w δ α β z,mul_eq_zero,or_iff_right det]
  have h1 := (iff p).mp wp
  have h2 := (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n3 : det3 w α β ≠ 0 := fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y := (mul_eq_zero.mp h1).resolve_right bp
    have x := (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have kq : ev κ q = -ev α q := by linarith [sum q]
  refine ⟨_,_,_,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff bp n3]; linear_combination h1
  · rw [kq,div_eq_div_iff (neg_ne_zero.mpr aq) n3]; linear_combination h2
theorem ratio_inj (det : det3 κ α β ≠ 0) (ck : ∀ p ∈ K, ev κ p = 0) (b0 : ∀ p ∈ K, ev β p ≠ 0) :
    Set.InjOn (fun p => -ev α p/ev β p) K := fun p hp z hz e => by
  have b1 := b0 p hp
  have b2 := b0 z hz
  have e : -ev α p/ev β p = -ev α z/ev β z := e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t := ev β p/ev β z) det ?_ (div_mul_cancel₀ _ b2).symm (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem shift_inj (det : det3 κ α δ ≠ 0) (ck : ∀ p ∈ K, ev κ p = 0) (a0 : ∀ p ∈ K, ev α p ≠ 0) :
    Set.InjOn (fun p => ev δ p/ev α p) K := fun p hp z hz e => by
  have b1 := a0 p hp
  have b2 := a0 z hz
  have e : ev δ p/ev α p = ev δ z/ev α z := e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t := ev α p/ev α z) det (div_mul_cancel₀ _ b2).symm ?_ (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem prod_ratio {a b : Point → ℝ} (h : K.card = 7) : ∏ p ∈ K, -a p/b p = -((∏ p ∈ K, a p)/∏ p ∈ K, b p) := by
  have : ∏ p ∈ K, -a p = ∏ p ∈ K, (-1)*a p := prod_congr rfl fun p _ => by ring
  rw [prod_div_distrib,this,prod_mul_distrib,prod_const,h]
  ring
section
variable (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hu : Eqs X u) (hA : A ∈ D) (hB : B ∈ D)
  (hK : K ∈ D) (AB : A ≠ B) (BK : B ≠ K) (KA : K ≠ A) (ca : Carries α A) (cb : Carries β B) (ck : Carries κ K)
include d hA hK KA ca
theorem carrier_off : ∀ p ∈ K, ev α p ≠ 0 := fun _ hp =>
  ca.ne (d.seven A hA).1 (by rw [(d.seven A hA).2]; decide) ((d.seven K hK).1.sub hp)
    (disjoint_left.mp (d.apart K hK A hA KA) hp)
include cov hu hB AB BK cb ck
omit cov hu AB BK KA ca cb ck in
theorem prod_cyc : (∏ p ∈ K, -ev α p/ev β p)*(∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p) =
    -(cyc K A B κ α β/cyc K B A κ β α) := by
  rw [prod_ratio (d.seven K hK).2,prod_ratio (d.seven A hA).2,prod_ratio (d.seven B hB).2]
  unfold cyc
  rw [show (∏ p ∈ K, ev β p)*(∏ p ∈ B, ev α p)*(∏ p ∈ A, ev κ p) =
    (∏ p ∈ K, ev β p)*(∏ p ∈ A, ev κ p)*(∏ p ∈ B, ev α p) by ring,← div_mul_div_comm,← div_mul_div_comm]
  ring
theorem mul_back (det : det3 κ α β ≠ 0) : ∀ y ∈ K, Back S K y ↔ ∃ x ∈ K, -ev α y/ev β y*
    ((∏ p ∈ K, -ev α p/ev β p)*(∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p)) = -ev α x/ev β x := by
  intro y hy
  rw [d.back_iff cov hK hy hu hA hB KA.symm BK AB ck ca cb det,
    prod_cyc d hA hB hK]
  have b0 := carrier_off d hB hK BK.symm cb
  have c0 : cyc K B A κ β α ≠ 0 := cyc_ne b0 (carrier_off d hA hB AB.symm ca) (carrier_off d hK hA KA.symm ck)
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have e : -ev α y/ev β y*-(cyc K A B κ α β/cyc K B A κ β α) =
      (ev α y*cyc K A B κ α β)/(ev β y*cyc K B A κ β α) := by rw [← div_mul_div_comm]; ring
  rw [e,div_eq_div_iff (mul_ne_zero (b0 y hy) c0) (b0 x hx)]
  constructor <;> intro h <;> linarith
theorem mul_const (det : det3 κ α β ≠ 0) :
    (∏ p ∈ K, -ev α p/ev β p)*(∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p) ≠ 1 := by
  rw [prod_cyc d hA hB hK]
  have c0 : cyc K B A κ β α ≠ 0 := cyc_ne (carrier_off d hB hK BK.symm cb) (carrier_off d hA hB AB.symm ca)
    (carrier_off d hK hA KA.symm ck)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [(d.seven K hK).2]; decide)
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have := (d.frame cov hK hx hA hB KA.symm BK AB ex).const_ne hx hu ck ca cb det
  intro e
  apply this
  have : cyc K A B κ α β/cyc K B A κ β α = -1 := by linarith
  rw [div_eq_iff c0] at this
  linarith
omit cov in
theorem mul_on (det : det3 κ α β ≠ 0) : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ K,
    -ev β p/ev κ p*(-ev κ q/ev α q)*(-ev α r/ev β r) = 1 ↔ ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M ∧ r ∈ M := by
  intro p hp q hq r hr
  have b0 := carrier_off d hB hK BK.symm cb r hr
  have key {M} (lM : IsLine X M) (pM : p ∈ M) (qM : q ∈ M) :
      -ev β p/ev κ p*(-ev κ q/ev α q)*(-ev α r/ev β r) = 1 ↔ r ∈ M := by
    have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
    obtain ⟨x1,x2,x3,n1,n3,e1,e2,iff⟩ := mul_line det (hu.carries lM).1 (w pM) (w qM) (ca.2 p hp) (cb.2 q hq)
      (carrier_off d hB hA AB cb p hp) (carrier_off d hK hA KA.symm ck p hp) (carrier_off d hA hB AB.symm ca q hq)
    rw [← hu.ev_zero lM ((d.seven K hK).1.sub hr),iff,e1,e2,ck.2 r hr]
    have : x1/x3*(x2/x1)*(-ev α r/ev β r) = -(x2*ev α r)/(x3*ev β r) := by field_simp
    rw [this,div_eq_one_iff_eq (mul_ne_zero n3 b0)]
    constructor <;> intro h <;> linarith
  constructor
  · intro e
    obtain ⟨M,lM,pM,qM⟩ := FiveRich.line_through ((d.seven A hA).1.sub hp) ((d.seven B hB).1.sub hq)
      fun e => disjoint_left.mp (d.apart A hA B hB AB) hp (e ▸ hq)
    exact ⟨M,lM,pM,qM,(key lM pM qM).mp e⟩
  · rintro ⟨M,lM,pM,qM,rM⟩
    exact (key lM pM qM).mpr rM
theorem mul_chart (det : det3 κ α β ≠ 0) : Chart X D S (fun a b c => a*b*c = 1)
    (fun x y => y*((∏ p ∈ A, -ev β p/ev κ p)*(∏ p ∈ B, -ev κ p/ev α p)*(∏ p ∈ K, -ev α p/ev β p)) = x) A B K
    (fun p => -ev β p/ev κ p) (fun p => -ev κ p/ev α p) fun p => -ev α p/ev β p := by
  have r1 : det3 α β κ ≠ 0 := by have : det3 α β κ = det3 κ α β := by unfold det3; ring
                                 rwa [this]
  have r2 : det3 β κ α ≠ 0 := by have : det3 β κ α = det3 κ α β := by unfold det3; ring
                                 rwa [this]
  refine ⟨⟨hA,hB,hK⟩,⟨AB,BK,KA⟩,⟨ratio_inj r1 ca.2 (carrier_off d hK hA KA.symm ck),
    ratio_inj r2 cb.2 (carrier_off d hA hB AB.symm ca),ratio_inj det ck.2 (carrier_off d hB hK BK.symm cb)⟩,
    mul_on d hu hA hB hK AB BK KA ca cb ck det,⟨?_,?_,?_⟩,fun a b c => by rw [show b*c*a = a*b*c by ring]⟩
  · exact mul_back d cov hu hB hK hA BK KA AB cb ck ca r1
  · intro y hy
    rw [mul_back d cov hu hK hA hB KA AB BK ck ca cb r2 y hy,mul_rotate (∏ p ∈ A, -ev β p/ev κ p)]
  · intro y hy
    rw [mul_back d cov hu hA hB hK AB BK KA ca cb ck det y hy,← mul_rotate (∏ p ∈ K, -ev α p/ev β p)]
theorem add_back (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 κ α δ ≠ 0) : ∀ y ∈ K, Back S K y ↔
    ∃ x ∈ K, ev δ y/ev α y+((∑ p ∈ K, ev δ p/ev α p)+(∑ p ∈ A, ev δ p/ev β p)+∑ p ∈ B, ev δ p/ev κ p) =
      ev δ x/ev α x := by
  intro y hy
  rw [d.back_add_iff cov hK hy hu hA hB KA.symm BK AB ck ca cb sum det]
  unfold cyc_add
  exact exists_congr fun x => and_congr_right fun _ => ⟨fun h => by linarith,fun h => by linarith⟩
theorem add_const (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 κ α δ ≠ 0) :
    (∑ p ∈ K, ev δ p/ev α p)+(∑ p ∈ A, ev δ p/ev β p)+(∑ p ∈ B, ev δ p/ev κ p) ≠ 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [(d.seven K hK).2]; decide)
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  exact (d.frame cov hK hx hA hB KA.symm BK AB ex).const_add_ne hx hu ck ca cb sum det
omit cov BK in
theorem add_on (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 δ α β ≠ 0) : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ K,
    ev δ p/ev β p+ev δ q/ev κ q+ev δ r/ev α r = 0 ↔ ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M ∧ r ∈ M := by
  intro p hp q hq r hr
  have a0 := carrier_off d hA hK KA ca r hr
  have key {M} (lM : IsLine X M) (pM : p ∈ M) (qM : q ∈ M) :
      ev δ p/ev β p+ev δ q/ev κ q+ev δ r/ev α r = 0 ↔ r ∈ M := by
    have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
    obtain ⟨y1,y2,y3,n3,e1,e2,iff⟩ := add_line det sum (hu.carries lM).1 (w pM) (w qM) (ca.2 p hp) (cb.2 q hq)
      (carrier_off d hB hA AB cb p hp) (carrier_off d hA hB AB.symm ca q hq)
    have br : ev β r = -ev α r := by linarith [sum r,ck.2 r hr]
    rw [← hu.ev_zero lM ((d.seven K hK).1.sub hr),iff,e1,e2,br]
    have : -y2/y3+y1/y3+ev δ r/ev α r = (y1*ev α r+y2*-ev α r+y3*ev δ r)/(y3*ev α r) := by field_simp; ring
    rw [this,div_eq_zero_iff,or_iff_left (mul_ne_zero n3 a0)]
  constructor
  · intro e
    obtain ⟨M,lM,pM,qM⟩ := FiveRich.line_through ((d.seven A hA).1.sub hp) ((d.seven B hB).1.sub hq)
      fun e => disjoint_left.mp (d.apart A hA B hB AB) hp (e ▸ hq)
    exact ⟨M,lM,pM,qM,(key lM pM qM).mp e⟩
  · rintro ⟨M,lM,pM,qM,rM⟩
    exact (key lM pM qM).mpr rM
omit d cov hu hA hB hK AB BK KA ca cb ck in
theorem det_sum (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (δ : Equation) :
    det3 α β δ = det3 κ α δ ∧ det3 β κ δ = det3 κ α δ ∧ det3 δ α β = det3 κ α δ := by
  have a := sum (0,0)
  have b := sum (1,0)
  have c := sum (0,1)
  unfold ev at a b c
  norm_num at a b c
  have k1 : κ.1 = -α.1-β.1 := by linarith
  have k2 : κ.2.1 = -α.2.1-β.2.1 := by linarith
  have k3 : κ.2.2 = -α.2.2-β.2.2 := by linarith
  unfold det3
  rw [k1,k2,k3]
  refine ⟨?_,?_,?_⟩ <;> ring
theorem add_chart (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (det : det3 κ α δ ≠ 0) :
    Chart X D S (fun a b c => a+b+c = 0)
    (fun x y => y+((∑ p ∈ A, ev δ p/ev β p)+(∑ p ∈ B, ev δ p/ev κ p)+(∑ p ∈ K, ev δ p/ev α p)) = x) A B K
    (fun p => ev δ p/ev β p) (fun p => ev δ p/ev κ p) fun p => ev δ p/ev α p := by
  obtain ⟨e1,e2,e3⟩ := det_sum sum δ
  have r1 := e1 ▸ det
  have r2 := e2 ▸ det
  have r3 := e3 ▸ det
  refine ⟨⟨hA,hB,hK⟩,⟨AB,BK,KA⟩,⟨shift_inj r1 ca.2 (carrier_off d hB hA AB cb),
    shift_inj r2 cb.2 (carrier_off d hK hB BK ck),shift_inj det ck.2 (carrier_off d hA hK KA ca)⟩,
    add_on d hu hA hB hK AB KA ca cb ck sum r3,⟨?_,?_,?_⟩,fun a b c => by rw [show b+c+a = a+b+c by ring]⟩
  · exact add_back d cov hu hB hK hA BK KA AB cb ck ca (fun p => by linarith [sum p]) r1
  · intro y hy
    rw [add_back d cov hu hK hA hB KA AB BK ck ca cb (fun p => by linarith [sum p]) r2 y hy,
      add_rotate (∑ p ∈ A, ev δ p/ev β p)]
  · intro y hy
    rw [add_back d cov hu hA hB hK AB BK KA ca cb ck sum det y hy,← add_rotate (∑ p ∈ K, ev δ p/ev α p)]
end
theorem TetraRich.seven_vss_of_claim (claim : SmallDefectClaim) {F : Fin 4 → Finset Point} {o : Point}
    {s : Fin 4 → Bool → Point} (t : TetraRich X D F o s) (d : SevenTriple X D) (h : IsGC 7 X)
    (cap : Capped X 7) : 7 ≤ (vssLines X F s).card := by
  by_contra few
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover h hx
  obtain ⟨nine,four⟩ := t.few_vss d h cap cov (by omega)
  have low : ∀ K ∈ D, ∀ p ∈ K, 3 ≤ (through3 X D p).card := fun K hK p hp => by
    have a := d.four_carrier h cap (T := univ.image F)
      (by rw [card_image_of_injective _ t.inj,card_univ,Fintype.card_fin])
      (fun G hG => by obtain ⟨i,-,rfl⟩ := mem_image.mp hG; exact t.rich i) hK hp
    have := card_filter_le (through3 X D p) (Full X D)
    omega
  set Z := (univ : Finset (Fin 4 × Bool)).filter fun p => 5 ≤ (through3 X D (s p.1 p.2)).card
  have off (p : Fin 4 × Bool) : s p.1 p.2 ∈ X ∧ ∀ L ∈ D, s p.1 p.2 ∉ L := by
    obtain ⟨a,b⟩ := mem_sdiff.mp (d.rich_mem h cap (t.rich p.1) (t.mem p.1 p.2))
    exact ⟨a,fun L hL z => b (mem_biUnion.mpr ⟨L,hL,z⟩)⟩
  have sinj : Function.Injective fun p : Fin 4 × Bool => s p.1 p.2 := by
    rintro ⟨i,x⟩ ⟨j,y⟩ (e : s i x = s j y)
    obtain rfl := t.only j y i (e ▸ t.mem i x)
    have := t.ne i
    cases x <;> cases y <;> simp_all
  have finish (φ : Point → ℝ × ℝ) (inj : ∀ p q : Fin 4 × Bool, φ (s p.1 p.2) = φ (s q.1 q.2) → s p.1 p.2 = s q.1 q.2)
      (few : (Z.image fun p => φ (s p.1 p.2)).card ≤ 3) : False := by
    rw [card_image_of_injective _ fun p q e => sinj (inj p q e)] at few
    omega
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨A,B,K,AB,AK,BK,rfl⟩ := card_eq_three.mp d.size
  have hA : A ∈ ({A,B,K} : Finset (Finset Point)) := by simp
  have hB : B ∈ ({A,B,K} : Finset (Finset Point)) := by simp
  have hK : K ∈ ({A,B,K} : Finset (Finset Point)) := by simp
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [(d.seven K hK).2]; decide)
  obtain ⟨N,ex⟩ := d.extra_exists cov hK hx
  have ck := hu.carries (d.seven K hK).1
  obtain ⟨α,β,ca,cb,pos⟩ := (d.frame cov hK hx hA hB AK BK AB ex).normal hu ck
  set κ := u K
  have node {L ρ} (hL : L ∈ ({A,B,K} : Finset (Finset Point))) (c : Carries ρ L) (p : Fin 4 × Bool) :
      ev ρ (s p.1 p.2) ≠ 0 :=
    c.ne (d.seven L hL).1 (by rw [(d.seven L hL).2]; decide) (off p).1 ((off p).2 L hL)
  rcases pos with det | sum
  · have c := mul_chart d cov hu hA hB hK AB BK AK.symm ca cb ck det
    have nz {L : Finset Point} {a b : Point → ℝ} (ha : ∀ p ∈ L, a p ≠ 0) (hb : ∀ p ∈ L, b p ≠ 0) :
        (0:ℝ) ∉ L.image fun p => -a p/b p := fun m => by
      obtain ⟨p,hp,e⟩ := mem_image.mp m
      exact div_ne_zero (neg_ne_zero.mpr (ha p hp)) (hb p hp) e
    refine finish (fun p => (ev β p/ev α p,ev κ p/ev α p)) (fun p q e => ?_) (claim.1 (A.image _) (B.image _) (K.image _)
      (nz (carrier_off d hB hA AB cb) (carrier_off d hK hA AK ck))
      (nz (carrier_off d hK hB BK ck) (carrier_off d hA hB AB.symm ca))
      (nz (carrier_off d hA hK AK.symm ca) (carrier_off d hB hK BK.symm cb)) ?_ ?_ _ fun v hv => ?_)
    · obtain ⟨e1,e2⟩ := Prod.mk.inj e
      have a1 := node hA ca p
      have a2 := node hA ca q
      rw [div_eq_div_iff a1 a2] at e1 e2
      refine same_point (t := ev α (s p.1 p.2)/ev α (s q.1 q.2)) det (div_mul_cancel₀ _ a2).symm ?_ ?_ <;>
      · field_simp
        linarith
    · rw [prod_image c.inj.1,prod_image c.inj.2.1,prod_image c.inj.2.2]
      have := mul_const d cov hu hA hB hK AB BK AK.symm ca cb ck det
      rwa [mul_rotate] at this
    · have := c.numbers d low nine
      rwa [prod_image c.inj.1,prod_image c.inj.2.1,prod_image c.inj.2.2]
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      have a0 := node hA ca p
      refine ⟨div_ne_zero (node hB cb p) a0,div_ne_zero (node hK ck p) a0,
        (mem_filter.mp hp).2.trans (c.point d (R := fun a b => a*b+a*(ev κ (s p.1 p.2)/ev α (s p.1 p.2))+
          ev β (s p.1 p.2)/ev α (s p.1 p.2) = 0) fun M lM zM a ha aM b hb bM => ?_)⟩
      have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
      obtain ⟨x1,x2,x3,n1,n3,e1,e2,iff⟩ := mul_line det (hu.carries lM).1 (w aM) (w bM) (ca.2 a ha) (cb.2 b hb)
        (carrier_off d hB hA AB cb a ha) (carrier_off d hK hA AK ck a ha) (carrier_off d hA hB AB.symm ca b hb)
      have := (iff _).mp (w zM)
      show -ev β a/ev κ a*(-ev κ b/ev α b)+-ev β a/ev κ a*_+_ = 0
      rw [e1,e2]
      field_simp
      linarith
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by rw [(d.seven A hA).2]; decide)
    obtain ⟨δ,det⟩ := exists_third (ck.2 x hx) (carrier_off d hA hK AK.symm ca x hx) (carrier_off d hK hA AK ck y hy)
    have c := add_chart d cov hu hA hB hK AB BK AK.symm ca cb ck sum det
    have r3 := (det_sum sum δ).2.2 ▸ det
    refine finish (fun p => (ev β p/ev α p,ev δ p/ev α p)) (fun p q e => ?_) (claim.2 (A.image fun p => ev δ p/ev β p)
      (B.image fun p => ev δ p/ev κ p) (K.image fun p => ev δ p/ev α p) ?_ ?_ _ fun v hv => ?_)
    · obtain ⟨e1,e2⟩ := Prod.mk.inj e
      have a1 := node hA ca p
      have a2 := node hA ca q
      rw [div_eq_div_iff a1 a2] at e1 e2
      refine same_point (t := ev α (s p.1 p.2)/ev α (s q.1 q.2)) r3 (div_mul_cancel₀ _ a2).symm ?_ ?_ <;>
      · field_simp
        linarith
    · rw [sum_image c.inj.1,sum_image c.inj.2.1,sum_image c.inj.2.2]
      have := add_const d cov hu hA hB hK AB BK AK.symm ca cb ck sum det
      rwa [add_rotate] at this
    · have := c.numbers d low nine
      rwa [sum_image c.inj.1,sum_image c.inj.2.1,sum_image c.inj.2.2]
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      have a0 := node hA ca p
      refine ⟨div_ne_zero (node hB cb p) a0,fun e => node hK ck p ?_,
        (mem_filter.mp hp).2.trans (c.point d (R := fun a b => b-a*(ev β (s p.1 p.2)/ev α (s p.1 p.2))+
          ev δ (s p.1 p.2)/ev α (s p.1 p.2) = 0) fun M lM zM a ha aM b hb bM => ?_)⟩
      · have e : ev β (s p.1 p.2)/ev α (s p.1 p.2) = -1 := e
        rw [div_eq_iff a0] at e
        linarith [sum (s p.1 p.2)]
      have w {z} (hz : z ∈ M) : ev (u M) z = 0 := (hu.carries lM).2 z hz
      obtain ⟨y1,y2,y3,n3,e1,e2,iff⟩ := add_line r3 sum (hu.carries lM).1 (w aM) (w bM) (ca.2 a ha) (cb.2 b hb)
        (carrier_off d hB hA AB cb a ha) (carrier_off d hA hB AB.symm ca b hb)
      have := (iff _).mp (w zM)
      show ev δ b/ev κ b-ev δ a/ev β a*_+_ = 0
      rw [e1,e2]
      field_simp
      linarith
end
end OMA.S_g_gasca_maeztu_7
end
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem seven_or_numbers :
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let on := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun G : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ G = X.filter (on u)
    (∀ G, line G → G.card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter (on (K i))).card = 7) → (∀ i j, i ≠ j → ∀ p ∈ X, on (K i) p → ¬ on (K j) p) →
    ∀ F E : Finset (Finset (ℝ × ℝ)), F.card = 4 →
      (∀ G, G ∈ F ↔ line G ∧ (G.filter fun p => ∀ i, ¬ on (K i) p).card = 5) →
      (∀ M, M ∈ E ↔ line M ∧ ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ (∃ p ∈ M, p ∈ G ∧ p ∈ H) ∧
        ∀ L ∈ F, L ≠ G → L ≠ H → ∃ p ∈ M, p ∈ L ∧ ∀ N ∈ F, p ∈ N → N = L) →
    7 ≤ E.card ∨
    let r := fun (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, T a b c).card
    let d := fun (T : ℝ → ℝ → ℝ → Prop) (S : ℝ → ℝ → Prop) (A B C : Finset ℝ) =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r T B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, S x a then 1 else 0) - r T B C a) ≤ 9
    let ok := fun T S (A B C : Finset ℝ) => d T S A B C ∧ d T S B C A ∧ d T S C A B
    ∃ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 4 ≤ Q.card ∧
      ((0 ∉ A ∧ 0 ∉ B ∧ 0 ∉ C ∧ (∏ a ∈ A, a)*(∏ b ∈ B, b)*(∏ c ∈ C, c) ≠ 1 ∧
        ok (fun a b c => a*b*c = 1) (fun x y => y*((∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c) = x) A B C ∧
        ∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
          (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) ∨
      ((∑ a ∈ A, a) + (∑ b ∈ B, b) + (∑ c ∈ C, c) ≠ 0 ∧
        ok (fun a b c => a+b+c = 0) (fun x y => y+((∑ a ∈ A, a) + (∑ b ∈ B, b) + ∑ c ∈ C, c) = x) A B C ∧
        ∀ p ∈ Q, p.1 ≠ 0 ∧ p.1 ≠ -1 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
          (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2 - t.1*p.1 + p.2 = 0).card)) := by
  intro X h on line small K hp size apart F E four hF hE
  by_contra! no
  obtain ⟨few,none⟩ := no
  have eq (u : Equation) : lineSet X u = X.filter (on u) := by
    ext p
    simp [lineSet,through,on]
  have isl (G : Finset Point) : line G ↔ IsLine X G := by
    constructor
    · rintro ⟨u,pu,e⟩
      exact ⟨u,pu,by rw [e,eq]⟩
    · rintro ⟨u,pu,e⟩
      exact ⟨u,pu,by rw [e,eq]⟩
  have cap : Capped X 7 := fun u pu => small _ ((isl _).mpr ⟨u,pu,rfl⟩)
  have dis (i j) (ij : i ≠ j) : Disjoint (lineSet X (K i)) (lineSet X (K j)) := by
    rw [disjoint_left,eq,eq]
    intro p a b
    exact apart i j ij p (mem_filter.mp a).1 (mem_filter.mp a).2 (mem_filter.mp b).2
  have seven (i) : (lineSet X (K i)).card = 7 := by rw [eq]; exact size i
  have inj : Function.Injective fun i => lineSet X (K i) := by
    intro i j same
    by_contra ij
    have d := dis i j ij
    rw [show lineSet X (K i) = lineSet X (K j) from same,disjoint_self] at d
    have := seven j
    rw [d] at this
    simp at this
  let D : Finset (Finset Point) := univ.image fun i => lineSet X (K i)
  have d : SevenTriple X D := by
    refine ⟨?_,?_,?_⟩
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    · intro L hL
      obtain ⟨i,-,rfl⟩ := mem_image.mp hL
      exact ⟨⟨K i,hp i,rfl⟩,seven i⟩
    · intro L hL M hM ne
      obtain ⟨i,-,rfl⟩ := mem_image.mp hL
      obtain ⟨j,-,rfl⟩ := mem_image.mp hM
      exact dis i j fun ij => ne (by rw [ij])
  have off (G : Finset Point) (sub : G ⊆ X) : G \ D.biUnion id = G.filter fun p => ∀ i, ¬ on (K i) p := by
    ext p
    simp only [mem_sdiff,mem_filter,mem_biUnion,id]
    refine and_congr_right fun hp => ?_
    constructor
    · intro no i zero
      exact no ⟨_,mem_image_of_mem _ (mem_univ i),by rw [eq]; exact mem_filter.mpr ⟨sub hp,zero⟩⟩
    · rintro no ⟨L,hL,pL⟩
      obtain ⟨i,-,rfl⟩ := mem_image.mp hL
      rw [eq] at pL
      exact no i (mem_filter.mp pL).2
  let e := (equivFinOfCardEq four).symm
  have rich (i) : Rich X D (e i).1 := by
    obtain ⟨l,five⟩ := (hF _).mp (e i).2
    exact ⟨(isl _).mp l,by rw [off _ ((isl _).mp l).sub]; exact five⟩
  have ie : Function.Injective fun i => (e i).1 := fun i j same => e.injective (Subtype.ext same)
  obtain ⟨o,s,q⟩ := d.tetra_rich h cap rich ie
  have sub : vssLines X (fun i => (e i).1) s ⊆ E := by
    intro M hM
    obtain ⟨lM,a,b,c,m,all,⟨v,vM,va,vb⟩,⟨i,si⟩,j,sj⟩ := mem_vssLines.mp hM
    have ab : a ≠ b := by
      rintro rfl
      have cov4 : ∀ a c m : Fin 4, ¬ ∀ k, k = a ∨ k = a ∨ k = c ∨ k = m := by decide
      exact cov4 a c m all
    refine (hE M).mpr ⟨(isl M).mpr lM,_,(e a).2,_,(e b).2,ie.ne ab,⟨v,vM,va,vb⟩,?_⟩
    intro L hL La Lb
    obtain ⟨k,hk⟩ : ∃ k, (e k).1 = L := ⟨e.symm ⟨L,hL⟩,by rw [Equiv.apply_symm_apply]⟩
    have only (k t) (N) (hN : N ∈ F) (pN : s k t ∈ N) : N = (e k).1 := by
      obtain ⟨l,rfl⟩ : ∃ l, (e l).1 = N := ⟨e.symm ⟨N,hN⟩,by rw [Equiv.apply_symm_apply]⟩
      rw [q.only k t l pN]
    subst hk
    rcases all k with rfl | rfl | rfl | rfl
    · exact absurd rfl La
    · exact absurd rfl Lb
    · exact ⟨_,si,q.mem _ _,only _ _⟩
    · exact ⟨_,sj,q.mem _ _,only _ _⟩
  have claim : SmallDefectClaim := by
    refine ⟨fun A B C a0 b0 c0 ne N Q pts => ?_,fun A B C ne N Q pts => ?_⟩
    · by_contra! big
      exact none ⟨A,B,C,Q,big,Or.inl ⟨a0,b0,c0,ne,⟨⟨N.seven.1,N.three.1,N.nine.1⟩,
        ⟨N.seven.2.1,N.three.2.1,N.nine.2.1⟩,N.seven.2.2,N.three.2.2,N.nine.2.2⟩,pts⟩⟩
    · by_contra! big
      exact none ⟨A,B,C,Q,big,Or.inr ⟨ne,⟨⟨N.seven.1,N.three.1,N.nine.1⟩,
        ⟨N.seven.2.1,N.three.2.1,N.nine.2.1⟩,N.seven.2.2,N.three.2.2,N.nine.2.2⟩,pts⟩⟩
  have := (q.seven_vss_of_claim claim d h cap).trans (card_le_card sub)
  omega
end
end OMA.S_g_gasca_maeztu_7

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.S_g_gasca_maeztu_7.seven_or_numbers
