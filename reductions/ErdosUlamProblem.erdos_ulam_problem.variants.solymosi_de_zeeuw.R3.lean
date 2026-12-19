import FormalConjectures.Wikipedia.ErdosUlamProblem
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Tactic.Abel

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3
open Set Complex Module EuclideanGeometry
open scoped ComplexConjugate RealInnerProductSpace

/-! A common quadratic field for all coordinates of a rational-distance set. The normalization and circle inversion follow the merged R1 and its H2 proof. The arithmetic inputs only concern simultaneous rational distances in one square class. Credit: @kasugan0-haruka. -/

/-- At least two distinct abscissae. The heights share one square class, and the
three prescribed points themselves have pairwise rational distances. -/
def H1 : Prop :=
  ∀ (D a b c v w : ℚ), 0 < D → v ≠ 0 → w ≠ 0 →
    (a,D) ≠ (b,D*v^2) → (a,D) ≠ (c,D*w^2) → (b,D*v^2) ≠ (c,D*w^2) →
    ¬ (a = b ∧ a = c) →
    (∃ y : ℚ, y^2 = (a - b)^2 + D * (1-v)^2) → (∃ y : ℚ, y^2 = (a - c)^2 + D * (1-w)^2) → (∃ y : ℚ, y^2 = (b - c)^2 + D * (v-w)^2) →
    {t : ℚ | (∃ y : ℚ, y^2 = (t - a)^2 + D * 1^2) ∧ (∃ y : ℚ, y^2 = (t - b)^2 + D * v^2) ∧ (∃ y : ℚ, y^2 = (t - c)^2 + D * w^2)}.Finite

/-- Common abscissa. After rational translation and scaling the first height is
one and the equations have no linear term. -/
def H2 : Prop :=
  ∀ (v w : ℚ), v ≠ 0 → w ≠ 0 → 1 ≠ v^2 → 1 ≠ w^2 → v^2 ≠ w^2 →
    {t : ℚ | (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * 1^2) ∧ (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * v^2) ∧ (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * w^2)}.Finite

theorem sqdist (z w : ℂ) : dist z w ^ 2 = (z.re-w.re)^2+(z.im-w.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem coefficients {S : Set ℂ} (hd : ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, dist z w = (q:ℝ))
    (zero : 0 ∈ S) (one : 1 ∈ S) {z : ℂ} (hz : z ∈ S) :
    ∃ a : ℚ × ℚ, (a.1:ℝ) = z.re ∧ (a.2:ℝ) = z.im^2 := by
  obtain ⟨d,hd₀⟩ := hd z hz 0 zero
  obtain ⟨e,hd₁⟩ := hd z hz 1 one
  have eq₀ := sqdist z 0
  have eq₁ := sqdist z 1
  rw [hd₀] at eq₀
  rw [hd₁] at eq₁
  simp only [zero_re,zero_im,one_re,one_im,sub_zero] at eq₀ eq₁
  let p : ℚ := (1+d^2-e^2)/2
  have hp : (p:ℝ) = z.re := by dsimp [p]; push_cast; nlinarith
  refine ⟨(p,d^2-p^2),hp,?_⟩
  push_cast
  nlinarith [hp]

theorem mirror {a z : ℂ} (h : a.re = z.re) (j : a.im^2 = z.im^2) : z ∈ ({a,conj a} : Set ℂ) := by
  have cases : z.im = a.im ∨ z.im = -a.im := by
    exact (mul_eq_zero.mp (show (z.im-a.im)*(z.im+a.im)=0 by nlinarith)).imp (by intro e; linarith) (by intro e; linarith)
  rcases cases with left | right
  · exact Or.inl (Complex.ext h.symm left)
  · exact Or.inr (Complex.ext h.symm (by simpa using right))

/-- Polarizing the distance between two off-axis points makes the product of
their imaginary parts rational. Dividing by the first squared height gives a
rational *signed* height ratio. -/
private theorem heightRatio (x y : ℂ) (A B : ℚ × ℚ)
    (ax : (A.1:ℝ) = x.re) (ay : (B.1:ℝ) = y.re)
    (bx : (A.2:ℝ) = x.im^2) (by' : (B.2:ℝ) = y.im^2)
    (nz : x.im ≠ 0) (h : ∃ q : ℚ, dist x y = (q:ℝ)) :
    ∃ v : ℚ, y.im = (v:ℝ) * x.im := by
  obtain ⟨q,hq⟩ := h
  let m : ℚ := ((A.1-B.1)^2 + A.2 + B.2 - q^2)/2
  have hm : (m:ℝ) = x.im * y.im := by
    dsimp [m]
    push_cast
    rw [ax, ay, bx, by', ← hq, sqdist x y]
    ring
  refine ⟨m/A.2, ?_⟩
  rw [Rat.cast_div, hm, bx]
  field_simp [nz] <;> ring

private theorem squareAtBetween (x y : ℂ) (u u' v v' D : ℚ) (h : ℝ)
    (ru : (u:ℝ) = x.re) (ru' : (u':ℝ) = y.re) (hD : (D:ℝ) = h^2)
    (hv : x.im = (v:ℝ)*h) (hv' : y.im = (v':ℝ)*h)
    (hd : ∃ q : ℚ, dist x y = (q:ℝ)) : (∃ y : ℚ, y^2 = (u - u')^2 + D * (v-v')^2) := by
  obtain ⟨q,hq⟩ := hd
  refine ⟨q, ?_⟩
  have e : (q:ℝ)^2 = ((u:ℝ)-(u':ℝ))^2 + (D:ℝ)*((v:ℝ)-(v':ℝ))^2 := by
    rw [← hq, sqdist x y, ru, ru', hD, hv, hv']
    ring
  exact_mod_cast e

/-- In a vertical fibre, a nonzero height difference of rational length
forces the common square class to be trivial. -/
private theorem verticalFinite (vertical : H2) (a D v w : ℚ) (hD : 0 < D)
    (hv : v ≠ 0) (hw : w ≠ 0) (hv1 : 1 ≠ v^2) (hw1 : 1 ≠ w^2)
    (hvw : v^2 ≠ w^2) (edge : (∃ y : ℚ, y^2 = (a - a)^2 + D * (1-v)^2)) :
    {t : ℚ | (∃ y : ℚ, y^2 = (t - a)^2 + D * 1^2) ∧ (∃ y : ℚ, y^2 = (t - a)^2 + D * v^2) ∧ (∃ y : ℚ, y^2 = (t - a)^2 + D * w^2)}.Finite := by
  obtain ⟨e, he⟩ := edge
  have hn : 1-v ≠ 0 := by
    intro z
    have hv' : v = 1 := by linarith
    simp [hv'] at hv1
  have he' : e^2 = D*(1-v)^2 := by simpa using he
  let s := e / (1-v)
  have hs : s^2 = D := by
    dsimp [s]
    rw [div_pow, he', mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hsn : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    simp at hs
    linarith
  have transfer (t k : ℚ) (hk : (∃ y : ℚ, y^2 = (t - a)^2 + D * k^2)) : (∃ y : ℚ, y^2 = (((t-a)/s) - 0)^2 + 1 * k^2) := by
    obtain ⟨y,hy⟩ := hk
    refine ⟨y/s, ?_⟩
    simp only [sub_zero,one_mul,div_pow]
    rw [← hs] at hy
    field_simp [hsn]
    nlinarith [hy]
  apply ((vertical v w hv hw hv1 hw1 hvw).image (fun z : ℚ => z*s+a)).subset
  rintro t ⟨h₁,h₂,h₃⟩
  exact ⟨(t-a)/s, ⟨transfer t 1 h₁,transfer t v h₂,transfer t w h₃⟩,
    by field_simp [hsn] <;> ring⟩

theorem normalized_line (generic : H1) (vertical : H2) (S : Set ℂ)
    (hd : ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, dist z w = (q:ℝ))
    (zero : 0 ∈ S) (one : 1 ∈ S) (hin : {z ∈ S | z.im = 0}.Infinite) :
    {z ∈ S | z.im ≠ 0}.Finite := by
  classical
  let T := {t : ℚ | ((t:ℝ):ℂ) ∈ S}
  have many : T.Infinite := by
    intro hf
    apply hin
    apply (hf.image (fun t : ℚ => ((t:ℝ):ℂ))).subset
    rintro z ⟨hz,horizontal⟩
    obtain ⟨p,hp,_⟩ := coefficients hd zero one hz
    have eqn : ((p.1:ℝ):ℂ) = z := Complex.ext hp (by simpa using horizontal.symm)
    exact ⟨p.1,show ((p.1:ℝ):ℂ) ∈ S from eqn ▸ hz,eqn⟩
  by_contra infiniteOff
  change Set.Infinite _ at infiniteOff
  obtain ⟨a,ha,ia⟩ := infiniteOff.nonempty
  obtain ⟨b,⟨hb,ib⟩,nb⟩ := (infiniteOff.sdiff ((finite_singleton (conj a)).insert a)).nonempty
  obtain ⟨c,⟨hc,ic⟩,nc⟩ := (infiniteOff.sdiff (((finite_singleton (conj a)).insert a).union ((finite_singleton (conj b)).insert b))).nonempty
  obtain ⟨A,ra,sa⟩ := coefficients hd zero one ha
  obtain ⟨B,rb,sb⟩ := coefficients hd zero one hb
  obtain ⟨C,rc,sc⟩ := coefficients hd zero one hc
  have positive {z : ℂ} {p : ℚ × ℚ} (nz : z.im ≠ 0) (eqn : (p.2:ℝ) = z.im^2) : 0 < p.2 := by
    exact_mod_cast (eqn.symm ▸ (sq_pos_of_ne_zero nz) : 0 < (p.2:ℝ))
  have separate {z w : ℂ} {p q : ℚ × ℚ} (hz : (p.1:ℝ) = z.re) (hw : (q.1:ℝ) = w.re)
      (iz : (p.2:ℝ) = z.im^2) (iw : (q.2:ℝ) = w.im^2)
      (ne : w ∉ ({z,conj z} : Set ℂ)) : p ≠ q := by
    rintro rfl
    exact ne (mirror (hz.symm.trans hw) (iz.symm.trans iw))
  have ab := separate ra rb sa sb nb
  have ac := separate ra rc sa sc (fun h => nc (Or.inl h))
  have bc := separate rb rc sb sc (fun h => nc (Or.inr h))
  obtain ⟨v,hv⟩ := heightRatio a b A B ra rb sa sb ia (hd a ha b hb)
  obtain ⟨w,hw⟩ := heightRatio a c A C ra rc sa sc ia (hd a ha c hc)
  have hv0 : v ≠ 0 := by intro e; apply ib; simp [e] at hv; exact hv
  have hw0 : w ≠ 0 := by intro e; apply ic; simp [e] at hw; exact hw
  have sb' : B.2 = A.2*v^2 := by
    have eqn : (B.2:ℝ) = (A.2:ℝ)*(v:ℝ)^2 := by rw [sb,sa,hv]; ring
    exact_mod_cast eqn
  have sc' : C.2 = A.2*w^2 := by
    have eqn : (C.2:ℝ) = (A.2:ℝ)*(w:ℝ)^2 := by rw [sc,sa,hw]; ring
    exact_mod_cast eqn
  have h1 : a.im = ((1:ℚ):ℝ) * a.im := by simp
  have eab := squareAtBetween a b A.1 B.1 1 v A.2 a.im ra rb sa h1 hv (hd a ha b hb)
  have eac := squareAtBetween a c A.1 C.1 1 w A.2 a.im ra rc sa h1 hw (hd a ha c hc)
  have ebc := squareAtBetween b c B.1 C.1 v w A.2 a.im rb rc sa hv hw (hd b hb c hc)
  have bound : {t : ℚ | (∃ y : ℚ, y^2 = (t - A.1)^2 + A.2 * 1^2) ∧ (∃ y : ℚ, y^2 = (t - B.1)^2 + A.2 * v^2) ∧
      (∃ y : ℚ, y^2 = (t - C.1)^2 + A.2 * w^2)}.Finite := by
    by_cases h : A.1 = B.1 ∧ A.1 = C.1
    · obtain ⟨e₁,e₂⟩ := h
      have hv1 : (1:ℚ) ≠ v^2 := by
        intro e; apply ab; exact Prod.ext e₁ (by rw [sb', ← e, mul_one])
      have hw1 : (1:ℚ) ≠ w^2 := by
        intro e; apply ac; exact Prod.ext e₂ (by rw [sc', ← e, mul_one])
      have hvw : v^2 ≠ w^2 := by
        intro e; apply bc; exact Prod.ext (e₁.symm.trans e₂) (by rw [sb',sc',e])
      rw [← e₁, ← e₂]
      rw [← e₁] at eab
      exact verticalFinite vertical A.1 A.2 v w (positive ia sa) hv0 hw0 hv1 hw1 hvw eab
    · apply generic A.2 A.1 B.1 C.1 v w (positive ia sa) hv0 hw0
      · simpa only [← sb', Prod.mk.eta] using ab
      · simpa only [← sc', Prod.mk.eta] using ac
      · simpa only [← sb', ← sc', Prod.mk.eta] using bc
      · exact h
      · exact eab
      · exact eac
      · exact ebc
  apply many (bound.subset ?_)
  intro t ht
  have factor (z : ℂ) (hz : z ∈ S) (p : ℚ × ℚ) (hr : (p.1:ℝ) = z.re) (hs : (p.2:ℝ) = z.im^2) :
      ∃ d : ℚ, d^2 = (t-p.1)^2+p.2 := by
    obtain ⟨d,eqn⟩ := hd _ ht z hz
    refine ⟨d,?_⟩
    have h := sqdist ((t:ℝ):ℂ) z
    rw [eqn] at h
    simp only [ofReal_re,ofReal_im,zero_sub,neg_sq] at h
    exact_mod_cast (by rw [hr,hs]; exact h : (d:ℝ)^2 = ((t:ℝ)-(p.1:ℝ))^2+(p.2:ℝ))
  obtain ⟨x,hx⟩ := factor a ha A ra sa
  obtain ⟨y,hy⟩ := factor b hb B rb sb
  obtain ⟨z,hz⟩ := factor c hc C rc sc
  refine ⟨⟨x, by simpa using hx⟩, ⟨y, ?_⟩, ⟨z, ?_⟩⟩
  · simpa only [← sb'] using hy
  · simpa only [← sc'] using hz

/-- Normalize two members of the rational-distance set on the same line to
zero and one. Division in the complex plane scales all distances by the
same rational factor. -/
theorem normalize_line
    (normalized : ∀ S : Set ℂ, (∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, dist z w = (q:ℝ)) →
      0 ∈ S → 1 ∈ S → {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.Finite)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q:ℝ))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (dim : finrank ℝ L.direction ≤ 1)
    (hin : (S ∩ (L : Set _)).Infinite) : (S \ (L : Set _)).Finite := by
  classical
  obtain ⟨a,ha⟩ := hin.nonempty
  obtain ⟨b,hb,hba⟩ := (hin.sdiff (finite_singleton a)).nonempty
  have ba : b ≠ a := hba
  have nonzero : b-a ≠ 0 := sub_ne_zero.mpr ba
  have span : (ℝ ∙ (b-a)) = L.direction := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (L.vsub_mem_direction hb.2 ha.2))
    (by rwa [finrank_span_singleton nonzero])
  let e := Complex.orthonormalBasisOneI.repr.symm
  let d := e (b-a)
  have dn : d ≠ 0 := by
    intro h
    exact nonzero (e.injective (h.trans e.map_zero.symm))
  let F := fun x => e (x-a)/d
  have inj : Function.Injective F := by
    intro x y h
    exact sub_left_inj.mp (e.injective ((div_left_inj' dn).mp h))
  have scale (x y) : dist (F x) (F y) = dist x y / dist b a := by
    rw [dist_eq_norm (F x) (F y)]
    change ‖e (x-a)/d - e (y-a)/d‖ = _
    rw [← sub_div,norm_div,← e.map_sub,e.norm_map, show (x-a)-(y-a) = x-y by abel]
    change ‖x-y‖/‖e (b-a)‖ = _
    rw [e.norm_map,dist_eq_norm,dist_eq_norm]
  have axis (x) : (F x).im = 0 ↔ x ∈ L := by
    constructor
    · intro hh
      have hr : (((F x).re:ℂ)) = F x := Complex.ext rfl (by simpa using hh.symm)
      have eqn : x-a = (F x).re • (b-a) := by
        apply e.injective
        rw [e.map_smul]
        change e (x-a) = ((F x).re:ℂ)*d
        rw [hr]; exact (div_mul_cancel₀ _ dn).symm
      have mem : x-a ∈ L.direction := by
        rw [← span,eqn]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact (by simpa using L.vadd_mem_of_mem_direction mem ha.2)
    · intro hx
      have hm : x-a ∈ ℝ ∙ (b-a) := span ▸ L.vsub_mem_direction hx ha.2
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
      dsimp only [F]
      rw [← ht,e.map_smul]
      change ((t:ℂ)*d/d).im = 0
      rw [mul_div_cancel_right₀ _ dn,Complex.ofReal_im]
  let T := F '' S
  have rat : ∀ z ∈ T, ∀ w ∈ T, ∃ q : ℚ, dist z w = (q:ℝ) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨q,hq⟩ := hd x hx y hy
    obtain ⟨s,hs⟩ := hd b hb.1 a ha.1
    exact ⟨q/s,by rw [scale,hq,hs,Rat.cast_div]⟩
  have zero : 0 ∈ T := ⟨a,ha.1,by simp [F]⟩
  have one : 1 ∈ T := ⟨b,hb.1,by change d/d = 1; exact div_self dn⟩
  have many : {z ∈ T | z.im = 0}.Infinite := by
    apply (hin.image inj.injOn).mono
    rintro _ ⟨x,⟨hx,hL⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx,(axis x).mpr hL⟩
  apply (finite_image_iff inj.injOn).mp
  apply (normalized T rat zero one many).subset
  rintro _ ⟨x,⟨hx,hL⟩,rfl⟩
  exact ⟨mem_image_of_mem _ hx,fun h => hL ((axis x).mp h)⟩

/-- The parametrization of an affine line used in the problem statement. -/
theorem point_on_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b x : E) :
    x ∈ AffineSubspace.mk' a (ℝ ∙ (b-a)) ↔ ∃ t : ℝ, x = a+t • (b-a) := by
  rw [AffineSubspace.mem_mk',Submodule.mem_span_singleton]
  change (∃ t : ℝ, t • (b-a) = x-a) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,by rw [ht]; abel⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by abel⟩

open AffineSubspace in
private theorem invertCircle :
  (∀ (S : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q:ℝ)) →
      ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), finrank ℝ L.direction ≤ 1 →
        (S ∩ (L : Set _)).Infinite → (S \ (L : Set _)).Finite) →
  ∀ (S : Set (EuclideanSpace ℝ (Fin 2)))
    (_hd : ∀ x ∈ S, ∀ y ∈ S, ∃ q : ℚ, dist x y = (q:ℝ))
    (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (_hr : 0 < ρ)
    (_many : {x ∈ S | dist x c = ρ}.Infinite), {x ∈ S | dist x c ≠ ρ}.Finite := by
  intro line S hd c ρ hρ many
  obtain ⟨a, ha, hac⟩ := many.nonempty
  have hca : c ≠ a := fun h => by subst h; simp at hac; linarith
  let F := inversion a (1 : ℝ)
  have hi : Function.Injective F := inversion_injective a one_ne_zero
  let L := perpBisector a (F c)
  have hL : finrank ℝ L.direction ≤ 1 := by
    rw [direction_perpBisector]
    have h := (ℝ ∙ (F c -ᵥ a)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (vsub_ne_zero.mpr fun h => hca ((inversion_eq_center one_ne_zero).mp h)),
      finrank_euclideanSpace_fin] at h
    omega
  have hcl {x} (hx : x ≠ a) : F x ∈ L ↔ dist x c = ρ := by
    simpa only [F, L, dist_comm c a, hac] using
      inversion_mem_perpBisector_inversion_iff (R := (1 : ℝ)) one_ne_zero hx hca
  refine (finite_image_iff hi.injOn).mp ((line (F '' (S \ {a})) ?_ L hL ?_).subset ?_)
  · rintro _ ⟨x, ⟨hx, hxa⟩, rfl⟩ _ ⟨y, ⟨hy, hya⟩, rfl⟩
    obtain ⟨u, hu⟩ := hd x hx a ha; obtain ⟨v, hv⟩ := hd y hy a ha; obtain ⟨w, hw⟩ := hd x hx y hy
    exact ⟨w / (u * v), by
      rw [dist_inversion_inversion hxa hya, hu, hv, hw]; push_cast; simp [div_eq_inv_mul]⟩
  · refine ((many.sdiff (finite_singleton a)).image hi.injOn).mono ?_
    rintro _ ⟨x, ⟨⟨hx, h⟩, hxa⟩, rfl⟩
    exact ⟨⟨x, ⟨hx, hxa⟩, rfl⟩, (hcl hxa).mpr h⟩
  · rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
    have hxa : x ≠ a := fun e => h (e ▸ hac)
    exact ⟨⟨x, ⟨hx, hxa⟩, rfl⟩, fun hm => h ((hcl hxa).mp hm)⟩

theorem main : H1 → H2 → type_of% @ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw := by
  intro generic vertical S hd structureCase
  have lines := normalize_line (normalized_line generic vertical)
  rcases structureCase with ⟨a,b,ab,many⟩ | ⟨c,ρ,hr,many⟩
  · let L := AffineSubspace.mk' a (ℝ ∙ (b-a))
    have dim : finrank ℝ L.direction ≤ 1 := by
      change finrank ℝ (AffineSubspace.mk' a (ℝ ∙ (b-a))).direction ≤ 1
      rw [AffineSubspace.direction_mk',finrank_span_singleton (sub_ne_zero.mpr ab.symm)]
    have inf : (S ∩ (L : Set _)).Infinite := by
      apply many.mono
      rintro x ⟨hx,t⟩
      exact ⟨hx,(point_on_line a b x).mpr t⟩
    refine Or.inl ⟨a,b,ab,(lines S hd L dim inf).subset ?_⟩
    rintro x ⟨hx,no⟩
    exact ⟨hx,fun h => no ((point_on_line a b x).mp h)⟩
  · exact Or.inr ⟨c,ρ,hr,invertCircle lines S hd c ρ hr many⟩

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3
