import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R3
import Mathlib

-- Credit: @circinus-tm
-- Affine copies over an integer box, with one quadratic height
-- coordinate ruling out spurious triangles.

open SimpleGraph TuzaConjecture Finset

namespace TuzaBox
variable {U : Type} {h d B m : ℕ}

/-- Slopes are ordinary d-vectors, lifted to a paraboloid by the sum of
their squares. No three distinct lifted slopes can be collinear. -/
private theorem curved (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (u v w : Fin d → ℤ)
    (hl : ∀ i, a*u i + b*v i = (a+b)*w i)
    (hs : a*(∑ i, u i ^ 2) + b*(∑ i, v i ^ 2) = (a+b)*(∑ i, w i ^ 2)) : u = v := by
  have he : a*b*(∑ i, (u i-v i)^2) =
      (a+b)*(a*(∑ i, u i ^ 2) + b*(∑ i, v i ^ 2) - (a+b)*(∑ i, w i ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination -(a*u i+b*v i+(a+b)*w i) * hl i
  rw [hs,sub_self,mul_zero] at he
  have hzero := (mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hb)
  have heach := (Finset.sum_eq_zero_iff_of_nonneg
    (f:=fun i => (u i-v i)^2) (fun i _ => sq_nonneg _)).mp hzero
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (heach i (mem_univ _)))

/-- A direction, then the d+1 intercepts. -/
abbrev Line (h d B : ℕ) :=
  (Fin d → Fin B) × (Fin d → Fin (h*B)) × Fin (h*d*B^2)

/-- A row label, then the d+1 coordinates of a point. -/
abbrev Site (U : Type) (h d B : ℕ) :=
  U × (Fin d → Fin (2*h*B)) × Fin (2*h*d*B^2)

private def lens (u : Fin d → Fin B) : ℕ := ∑ i, (u i).val^2

private theorem lens_le (u : Fin d → Fin B) : lens u ≤ d*B^2 := by
  unfold lens
  exact (Finset.sum_le_sum (s:=univ) (fun i _ => Nat.pow_le_pow_left (u i).isLt.le 2)).trans
    (by simp)

private def site (r : U → Fin h) (p : Line h d B) (x : U) : Site U h d B :=
  (x, fun i => ⟨(p.2.1 i).val + (r x).val * (p.1 i).val, by
    have hh := Nat.mul_le_mul (r x).isLt.le (p.1 i).isLt.le
    have := (p.2.1 i).isLt
    rw [mul_assoc 2 h B]
    omega⟩,
    ⟨p.2.2.val + (r x).val * lens p.1, by
      have hh := Nat.mul_le_mul (r x).isLt.le (lens_le p.1)
      have := p.2.2.isLt
      rw [← mul_assoc h] at hh
      rw [show 2*h*d*B^2 = 2*(h*d*B^2) by ring]
      omega⟩)

private def slope (p : Line h d B) (i : Fin d) : ℤ := (p.1 i).val

private def row (r : U → Fin h) (x : U) : ℤ := (r x).val

private theorem row_distinct (r : U → Fin h) (hr : Function.Injective r)
    {x y : U} (hxy : x ≠ y) : row r y - row r x ≠ 0 := by
  intro he
  apply hxy
  apply hr
  apply Fin.ext
  exact_mod_cast (show ((r x).val : ℤ) = (r y).val from (sub_eq_zero.mp he).symm)

private theorem site_eq (r : U → Fin h) {p q : Line h d B} {x : U}
    (h : site r p x = site r q x) (i : Fin d) :
    ((p.2.1 i).val : ℤ) + row r x * slope p i =
      (q.2.1 i).val + row r x * slope q i := by
  have he := congrArg (fun z => (z.2.1 i).val) h
  simp only [site] at he
  unfold row slope
  exact_mod_cast he

private theorem moment_eq (r : U → Fin h) {p q : Line h d B} {x : U}
    (h : site r p x = site r q x) :
    (p.2.2.val : ℤ) + row r x * (∑ i, slope p i ^ 2) =
      q.2.2.val + row r x * (∑ i, slope q i ^ 2) := by
  have he := congrArg (fun z => z.2.2.val) h
  simp only [site,lens] at he
  unfold row slope
  exact_mod_cast he

private theorem identify (r : U → Fin h) {p q : Line h d B} {x : U}
    (h : site r p x = site r q x) (hs : slope p = slope q) : p = q := by
  have h1 : p.1 = q.1 := by
    ext i
    exact_mod_cast (show ((p.1 i).val : ℤ) = (q.1 i).val from congrFun hs i)
  apply Prod.ext h1
  apply Prod.ext
  · ext i
    have he := site_eq r h i
    rw [hs] at he
    exact_mod_cast add_right_cancel he
  · apply Fin.ext
    have he := moment_eq r h
    rw [hs] at he
    exact_mod_cast add_right_cancel he

private theorem unique_site (r : U → Fin h) (hr : Function.Injective r)
    {p q : Line h d B} {x y : U} (hxy : x ≠ y)
    (hx : site r p x = site r q x) (hy : site r p y = site r q y) : p = q := by
  apply identify r hx
  ext i
  apply mul_left_cancel₀ (row_distinct r hr hxy)
  linear_combination site_eq r hy i - site_eq r hx i

/-- If three row-labelled edges close up to a triangle, two successive
edges must use the same copy. -/
private theorem triangle_site (r : U → Fin h) (hr : Function.Injective r)
    {p q s : Line h d B} {x y z : U} (hxy : x ≠ y) (hyz : y ≠ z)
    (hx : site r p x = site r s x) (hy : site r p y = site r q y)
    (hz : site r q z = site r s z) : p = q := by
  apply identify r hy
  apply curved _ _ (row_distinct r hr hxy) (row_distinct r hr hyz) _ _ (slope s)
  · intro i
    linear_combination site_eq r hy i + site_eq r hz i - site_eq r hx i
  · linear_combination moment_eq r hy + moment_eq r hz - moment_eq r hx

/-- Superimpose all copies of F and adjoin a clique of m universal vertices. -/
private def host (F : SimpleGraph U) (r : U → Fin h) (d B m : ℕ) :
    SimpleGraph (Fin m ⊕ Site U h d B) where
  Adj x y := match x,y with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr v, .inr w => F.Adj v.1 w.1 ∧
        ∃ p : Line h d B, v = site r p v.1 ∧ w = site r p w.1
  symm := by
    constructor
    intro x y he
    cases x <;> cases y
    · exact Ne.symm he
    · trivial
    · trivial
    · obtain ⟨h,p,hv,hw⟩ := he
      exact ⟨h.symm,p,hw,hv⟩
  loopless := by
    constructor
    intro v h
    cases v with
    | inl => exact h rfl
    | inr => exact h.1.ne rfl

private def copy (m : ℕ) (r : U → Fin h) (p : Line h d B) (x : U) :
    Fin m ⊕ Site U h d B := .inr (site r p x)

private theorem copy_injective (r : U → Fin h) (p : Line h d B) :
    Function.Injective (copy m r p) := fun _ _ he => congrArg Prod.fst (Sum.inr.inj he)

private theorem interior (F : SimpleGraph U) (r : U → Fin h) (hr : Function.Injective r)
    [DecidableEq U] {x y z : Site U h d B}
    (hxy : (host F r d B m).Adj (.inr x) (.inr y))
    (hxz : (host F r d B m).Adj (.inr x) (.inr z))
    (hyz : (host F r d B m).Adj (.inr y) (.inr z)) :
    ∃ p : Line h d B, ∃ t, F.IsNClique 3 t ∧
      t.image (copy m r p) = ({.inr x,.inr y,.inr z} : Finset (Fin m ⊕ Site U h d B)) := by
  obtain ⟨hxy,p,hx,hy⟩ := hxy
  obtain ⟨hyz,q,hy',hz⟩ := hyz
  obtain ⟨hxz,s,hx',hz'⟩ := hxz
  have hpq := triangle_site r hr hxy.ne hyz.ne
    (hx.symm.trans hx') (hy.symm.trans hy') (hz.symm.trans hz')
  subst q
  refine ⟨p,{x.1,y.1,z.1}, SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton,copy,←hx,←hy,←hz]

/-- Every triangle avoiding the apex clique projects to one original
triangle in one affine copy. -/
private theorem classify [DecidableEq U] (F : SimpleGraph U) (r : U → Fin h)
    (hr : Function.Injective r) (t : Finset (Fin m ⊕ Site U h d B))
    (ht : (host F r d B m).IsNClique 3 t) :
    (∃ i : Line h d B, ∃ u, F.IsNClique 3 u ∧ u.image (copy m r i) = t) ∨
    ∃ j v, (.inl j : Fin m ⊕ Site U h d B) ∈ t ∧ v ∈ t ∧ Sum.inl j ≠ v := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  cases x with
  | inl i => exact .inr ⟨i,y,by simp,by simp,hxy.ne⟩
  | inr x =>
    cases y with
    | inl j => exact .inr ⟨j,.inr x,by simp,by simp,hxy.ne.symm⟩
    | inr y =>
      cases z with
      | inl j => exact .inr ⟨j,.inr x,by simp,by simp,hxz.ne.symm⟩
      | inr z => exact .inl (interior F r hr hxy hxz hyz)


private def factor (u h d : ℕ) := u*(2*h)^d*(2*h*d)+1

private theorem host_size [Fintype U] (h d B : ℕ) (hb : 0 < B) (hd : 1 ≤ d) :
    Fintype.card (Fin (B^(d-1)) ⊕ Site U h d B) ≤
      factor (Fintype.card U) h d * B^(d+2) := by
  simp only [Site,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,factor]
  rw [mul_pow,pow_add B]
  have h := Nat.pow_le_pow_right hb (show d-1 ≤ d+2 by omega)
  rw [pow_add B] at h
  linarith only [h]

private theorem line_count (h d B : ℕ) (hh : 0 < h) (hd : 1 ≤ d) :
    B^(2*d+2) ≤ Fintype.card (Line h d B) := by
  simp only [Line,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [mul_pow, pow_add B, pow_mul', sq]
  have hp : 1 ≤ h^d*h*d := by
    have := Nat.one_le_pow d h hh
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ = 1 * ((B^d)^2 * B^2) := by ring
    _ ≤ h^d*h*d * ((B^d)^2 * B^2) := Nat.mul_le_mul_right _ hp
    _ = _ := by ring


end TuzaBox

open TuzaBox

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R3.H1 := by
  intro U inst dec F
  let h := Fintype.card U + 1
  let r : U → Fin h := fun x => (Fintype.equivFin U x).castSucc
  have hr : Function.Injective r := by
    intro x y he
    exact (Fintype.equivFin U).injective (Fin.ext (congrArg (@Fin.val h) he))
  have hh : 0 < h := Nat.succ_pos _
  refine ⟨factor (Fintype.card U) h 9, ?_⟩
  intro B hB
  let V := Fin (B^8) ⊕ Site U h 9 B
  let D := Line h 9 B
  refine ⟨V, inferInstance, inferInstance, host F r 9 B (B^8), D, inferInstance,
    copy (B^8) r, Sum.inl, Sum.inl_injective, ?_,
    host_size (U:=U) h 9 B (by omega) (by decide), line_count h 9 B hh (by decide),
    copy_injective r, ?_, ?_, classify F r hr⟩
  · intro i v hne
    cases v
    · exact fun he => hne (congrArg Sum.inl he)
    · trivial
  · exact fun i x y hxy => ⟨hxy,i,rfl,rfl⟩
  · intro i j x y s t hxy hx hy
    have ex : x = s := congrArg Prod.fst (Sum.inr.inj hx)
    have ey : y = t := congrArg Prod.fst (Sum.inr.inj hy)
    subst s t
    exact unique_site r hr hxy (Sum.inr.inj hx) (Sum.inr.inj hy)
