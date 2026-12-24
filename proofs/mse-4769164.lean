import OMAStatements.S_mse_4769164

/-!
# A metric with triangular unit spheres

Problem: https://math.stackexchange.com/questions/4769164
Credit: @Qianfanshuihe

The main construction is a closed reciprocal relation between two
horizontal strips. A pair of compact triangular cells has two different
kinds of boundary edges. Pairing zigzags in opposite index order lets the
neighboring cell absorb all degenerate sections. The open strips between
the zigzags have a different relation. At one end it adds only pairs
already present, and at the other end all contacts escape to infinity.

The closed-relation viewpoint was also discussed in the research notes
and in the proposed reduction mse-4769164.R1. We give the construction
and the metric realization here in full, independently of that reduction.
-/

open OMA.S_mse_4769164

namespace TriangleSeam

abbrev Plane := ℝ × ℝ
abbrev IsTriangle := OMA.S_mse_4769164.IsTriangle

end TriangleSeam

/-! ## Local coordinates and the gluing conditions -/

namespace TriangleSeam

def cellD (x : Plane) : Plane := (1-x.2,x.1-x.2)
def cellE (x : Plane) : Plane := (1-x.1+x.2,1-x.1)

def simplex (x : Plane) : Prop := 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1

structure CellFacts (c : Plane → Plane → Prop) : Prop where
  closed : IsClosed {p : Plane × Plane | c p.1 p.2}
  bounds : ∀ {x y : Plane}, c x y → simplex x ∧ simplex y
  fwd : ∀ x : Plane, simplex x → x.1 < 1 → IsTriangle {y | c x y}
  rev : ∀ y : Plane, simplex y → 0 < y.2 → IsTriangle {x | c x y}
  right : ∀ {t : ℝ} {y : Plane}, c (1,t) y → y.1 = y.2 ∧ (t = 0 ∨ y.1 = 1)
  bottom : ∀ {s : ℝ} {x : Plane}, c x (s,0) → x.2 = 0 ∧ (s = 0 ∨ x.1 = 0)
  atA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c (0,0) (t,0)
  atC : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c (1,t) (1,1)
  ab_a : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c (t,0) (0,0)
  b_ac : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c (1,0) (t,t)
  seam : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c (t,t) (1,t)

end TriangleSeam

/-! ## The reciprocal cell -/

namespace TriangleSeam
open Set

namespace CellLocal

/-- The three slacks of the moving triangle. -/
def face (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (a = 0 ∨ b = 0 ∨ c = 0)

def core (u v s p : ℝ) : Prop :=
  face (p-u*s) (u*s + v*(1-s) - p) (p*(1-u) - v*(1-p))

/-- Extra segments needed when the moving triangle degenerates. -/
def extra (u v s p : ℝ) : Prop :=
  (v = 0 ∧ s = p) ∨ (u ≤ p ∧ (v = 0 ∨ u = v) ∧ (s = p ∨ s = 1))

end CellLocal

open CellLocal

def cell (x y : Plane) : Prop :=
  simplex x ∧ simplex y ∧
    (core x.1 x.2 y.1 y.2 ∨ extra x.1 x.2 y.1 y.2)

theorem cell_closed : IsClosed {p : Plane × Plane | cell p.1 p.2} := by
  simp only [cell, simplex, core, face, extra, ofPred_and, ofPred_or]
  repeat' first | apply IsClosed.inter | apply IsClosed.union
  all_goals first | apply isClosed_le | apply isClosed_eq
  all_goals fun_prop

namespace CellLocal

lemma core_dual (u v s p : ℝ) :
    core u v s p ↔ core (1-p) (s-p) (1-u+v) (1-u) := by
  unfold core
  rw [show 1-u - (1-p)*(1-u+v) = p*(1-u) - v*(1-p) by ring,
    show (1-p)*(1-u+v) + (s-p)*(1-(1-u+v)) - (1-u) = u*s + v*(1-s) - p by ring,
    show (1-u)*(1-(1-p)) - (s-p)*(1-(1-u)) = p-u*s by ring]
  simp only [face, and_assoc, and_left_comm, and_comm, or_left_comm, or_comm]

lemma extra_dual (u v s p : ℝ) :
    extra u v s p ↔ extra (1-p) (s-p) (1-u+v) (1-u) := by
  unfold extra
  rw [sub_eq_zero, show 1-u+v = 1-u ↔ v = 0 by constructor <;> intro h <;> linarith,
      show 1-p ≤ 1-u ↔ u ≤ p by constructor <;> intro h <;> linarith,
      show 1-p = s-p ↔ s = 1 by constructor <;> intro h <;> linarith,
      show 1-u+v = 1 ↔ u = v by constructor <;> intro h <;> linarith]
  simp only [and_comm]

lemma simplexD (x : Plane) : simplex (cellD x) ↔ simplex x := by
  simp only [simplex, cellD]
  constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

lemma simplexE (x : Plane) : simplex (cellE x) ↔ simplex x := by
  simp only [simplex, cellE]
  constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

end CellLocal

/-- Exchanging the roles of the two triangles cyclically permutes the vertices. -/
theorem cell_dual (x y : Plane) : cell x y ↔ cell (cellD y) (cellE x) := by
  unfold cell
  rw [simplexD, simplexE, core_dual x.1 x.2 y.1 y.2, extra_dual x.1 x.2 y.1 y.2]
  exact and_left_comm

namespace CellLocal

lemma mapE {x a b : Plane} (hx : x ∈ segment ℝ a b) :
    cellE x ∈ segment ℝ (cellE a) (cellE b) := by
  obtain ⟨r,t,hr,ht,he,rfl⟩ := hx
  refine ⟨r,t,hr,ht,he,?_⟩
  rw [show r = 1-t by linarith]
  apply Prod.ext <;>
    simp only [cellE,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma mapD {x a b : Plane} (hx : x ∈ segment ℝ a b) :
    cellD x ∈ segment ℝ (cellD a) (cellD b) := by
  obtain ⟨r,t,hr,ht,he,rfl⟩ := hx
  refine ⟨r,t,hr,ht,he,?_⟩
  rw [show r = 1-t by linarith]
  apply Prod.ext <;>
    simp only [cellD,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma segmentE (x a b : Plane) :
    cellE x ∈ segment ℝ a b ↔ x ∈ segment ℝ (cellD a) (cellD b) := by
  have de (y : Plane) : cellD (cellE y) = y := by
    apply Prod.ext <;> simp only [cellD,cellE] <;> ring
  have ed (y : Plane) : cellE (cellD y) = y := by
    apply Prod.ext <;> simp only [cellD,cellE] <;> ring
  exact ⟨fun h => by simpa only [de] using mapD h, fun h => by simpa only [ed] using mapE h⟩

lemma pullE {S : Set Plane} (ht : IsTriangle S) : IsTriangle {x | cellE x ∈ S} := by
  obtain ⟨a,b,c,hn,rfl⟩ := ht
  refine ⟨cellD a,cellD b,cellD c,?_,?_⟩
  · simp only [cellD]
    intro he
    apply hn
    linarith only [he]
  · ext x
    simp only [mem_ofPred_eq, mem_union, segmentE]

end CellLocal
end TriangleSeam

/-! ## Sections over the two boundary edges -/

namespace TriangleSeam.CellLocal
open Set

lemma graph (a b c d m z : ℝ) (h : a ≤ c) (ha : b = m*a+z) (hc : d = m*c+z)
    {s p : ℝ} : (s,p) ∈ segment ℝ ((a,b) : Plane) (c,d) ↔ a ≤ s ∧ s ≤ c ∧ p = m*s+z := by
  subst b d
  constructor
  · rintro ⟨r,t,hr,ht,he,hm⟩
    have h₁ : r*a+t*c = s := congrArg Prod.fst hm
    have h₂ : r*(m*a+z)+t*(m*c+z) = p := congrArg Prod.snd hm
    have hs := (Convex.mem_Icc h).mpr ⟨r,t,hr,ht,he,h₁⟩
    refine ⟨hs.1,hs.2,?_⟩
    rw [← h₂,← h₁,show r = 1-t by linarith]
    ring
  · rintro ⟨hs,hc,hp⟩
    obtain ⟨r,t,hr,ht,he,h₁⟩ := (Convex.mem_Icc h).mp ⟨hs,hc⟩
    refine ⟨r,t,hr,ht,he,Prod.ext h₁ ?_⟩
    change r*(m*a+z)+t*(m*c+z) = p
    rw [hp,← h₁,show r = 1-t by linarith]
    ring

lemma vertical {u s p : ℝ} (hu : u ≤ 1) :
    (s,p) ∈ segment ℝ ((1,u) : Plane) (1,1) ↔ s = 1 ∧ u ≤ p ∧ p ≤ 1 := by
  constructor
  · rintro ⟨r,t,hr,ht,he,hm⟩
    have h₁ : r*1+t*1 = s := congrArg Prod.fst hm
    have h₂ : r*u+t*1 = p := congrArg Prod.snd hm
    exact ⟨by linarith,(Convex.mem_Icc hu).mpr ⟨r,t,hr,ht,he,h₂⟩⟩
  · rintro ⟨rfl,h₁,h₂⟩
    obtain ⟨r,t,hr,ht,he,hp⟩ := (Convex.mem_Icc hu).mp ⟨h₁,h₂⟩
    refine ⟨r,t,hr,ht,he,Prod.ext ?_ hp⟩
    change r*1+t*1 = 1
    simpa using he

/-- On either of the edges AB and AC the core is a single segment. -/
lemma edgeCore {u v s p : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (he : v = 0 ∨ u = v) :
    simplex (s,p) ∧ core u v s p ↔ v ≤ s ∧ s ≤ 1 ∧ p = (u-v)*s+v := by
  simp only [simplex,core,face]
  constructor
  · rintro ⟨⟨hp,hps,hs⟩,ha,hb,hc,_⟩
    rcases he with rfl | rfl <;> refine ⟨?_,hs,?_⟩ <;> linarith
  · rintro ⟨hs,hs',hp⟩
    have hs₀ : 0 ≤ s := by rcases he with rfl | rfl <;> linarith
    have hp₀ : 0 ≤ p := by
      rcases he with rfl | rfl <;> linarith [mul_nonneg hu hs₀]
    have hps : p ≤ s := by
      rcases he with rfl | rfl <;> linarith [mul_nonneg (sub_nonneg.mpr hu') hs₀]
    refine ⟨⟨hp₀,hps,hs'⟩,?_,by linarith,?_,.inr (.inl (by linarith))⟩
    · rcases he with rfl | rfl <;> linarith [mul_nonneg hu (sub_nonneg.mpr hs')]
    · rcases he with rfl | rfl <;> linarith [mul_nonneg hp₀ (sub_nonneg.mpr hu')]

lemma edgeExtra {u v s p : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (he : v = 0 ∨ u = v) :
    simplex (s,p) ∧ extra u v s p ↔
      (s = 1 ∧ u ≤ p ∧ p ≤ 1) ∨ (v ≤ s ∧ s ≤ 1 ∧ p = s) := by
  simp only [simplex,extra]
  constructor
  · rintro ⟨⟨hp,hps,hs⟩,⟨h,h'⟩ | ⟨h,_,h' | h'⟩⟩
    · exact .inr ⟨by linarith,hs,h'.symm⟩
    · exact .inr ⟨by linarith,hs,h'.symm⟩
    · exact .inl ⟨h',h,hps.trans hs⟩
  · rintro (⟨h,hp,hp'⟩ | ⟨h,hs,hp⟩)
    · exact ⟨⟨by linarith,by linarith,by linarith⟩,.inr ⟨hp,he,.inr h⟩⟩
    · refine ⟨⟨by linarith,hp.le,hs⟩,?_⟩
      rcases he with ht | ht
      · exact .inl ⟨ht,hp.symm⟩
      exact .inr ⟨by linarith,.inr ht,.inl hp.symm⟩

theorem edge {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u < 1) (he : v = 0 ∨ u = v) :
    IsTriangle {y | cell (u,v) y} := by
  have h : v < 1 := hvu.trans_lt hu
  refine ⟨(v,v),(1,u),(1,1),?_,?_⟩
  · change (1-v)*(1-v) - (u-v)*(1-v) ≠ 0
    exact ne_of_gt (by linarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)])
  · apply Set.ext
    rintro ⟨s,p⟩
    have hx : simplex (u,v) := ⟨hv,hvu,hu.le⟩
    have ha : v = (u-v)*v+v := by rcases he with rfl | rfl <;> ring
    simp only [mem_ofPred_eq,cell,hx,true_and,mem_union,and_or_left]
    rw [segment_symm ℝ ((1,1) : Plane) (v,v), graph v v 1 u (u-v) v h.le ha (by ring),
      vertical hu.le, graph v v 1 1 1 0 h.le (by ring) (by ring),
      edgeCore (hv.trans hvu) hu.le he, edgeExtra hv hvu he, one_mul, add_zero, or_assoc]

end TriangleSeam.CellLocal

/-! ## Sections over the interior -/

namespace TriangleSeam.CellLocal
open Set

/-- At height h the third inequality becomes tight. -/
lemma atHeight {u v h : ℝ} (hd : 0 < 1-u+v) (he : h = (u-v)*h+v) (s p : ℝ) :
    core u v s p ↔ u*s ≤ p ∧ p ≤ (u-v)*s+v ∧ h ≤ p ∧
      (p = u*s ∨ (u-v)*s+v = p ∨ p = h) := by
  have hh : p*(1-u)-v*(1-p) = (1-u+v)*(p-h) := by linarith only [he]
  have hm : 0 ≤ (1-u+v)*(p-h) ↔ h ≤ p := by
    constructor
    · intro he'
      exact le_of_not_gt fun hl => (mul_neg_of_pos_of_neg hd (sub_neg.mpr hl)).not_ge he'
    · exact fun hl => mul_nonneg hd.le (sub_nonneg.mpr hl)
  unfold core face
  rw [hh,hm,mul_eq_zero,or_iff_right hd.ne',show u*s + v*(1-s) = (u-v)*s+v by ring]
  simp only [sub_nonneg,sub_eq_zero]

/-- The two sloping lines meet at (1,u). Their intersections with
the lower horizontal line are (h,h) and (j,h). -/
lemma innerCore {u v h j s p : ℝ} (hv : 0 < v) (hvu : v < u) (hu : u < 1)
    (hh : 0 < h) (he : h = (u-v)*h+v) (hj : j < 1) (hf : h = u*j) :
    simplex (s,p) ∧ core u v s p ↔
      ((h ≤ s ∧ s ≤ 1 ∧ p = (u-v)*s+v) ∨ (j ≤ s ∧ s ≤ 1 ∧ p = u*s)) ∨
      (h ≤ s ∧ s ≤ j ∧ p = h) := by
  have hu₀ : 0 < u := hv.trans hvu
  have hd : 0 < 1-u+v := by linarith
  have compare (hs : s ≤ 1) : u*s ≤ (u-v)*s+v := by
    linarith only [mul_nonneg hv.le (sub_nonneg.mpr hs)]
  have lower (hs : h ≤ s) : h ≤ (u-v)*s+v := by
    linarith only [he,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hvu.le)]
  have upper (hs : h ≤ s) : (u-v)*s+v ≤ s := by
    linarith only [he,mul_nonneg hd.le (sub_nonneg.mpr hs)]
  rw [atHeight hd he]
  simp only [simplex]
  constructor
  · rintro ⟨⟨_,hps,hs⟩,ha,_,hc,hd' | hd' | hd'⟩
    · refine .inl (.inr ⟨?_,hs,hd'⟩)
      exact le_of_not_gt fun hlt => by linarith only [hc,hd',hf,mul_lt_mul_of_pos_left hlt hu₀]
    · exact .inl (.inl ⟨hc.trans hps,hs,hd'.symm⟩)
    · refine .inr ⟨hc.trans hps,?_,hd'⟩
      exact le_of_not_gt fun hlt => by linarith only [ha,hd',hf,mul_lt_mul_of_pos_left hlt hu₀]
  · rintro ((⟨hs,hs',rfl⟩ | ⟨hs,hs',rfl⟩) | ⟨hs,hs',rfl⟩)
    · exact ⟨⟨hh.le.trans (lower hs),upper hs,hs'⟩,compare hs',le_rfl,lower hs,.inr (.inl rfl)⟩
    · have hc : h ≤ u*s := by
        linarith only [hf,mul_le_mul_of_nonneg_left hs hu₀.le]
      have hs₀ : 0 ≤ s := by
        exact nonneg_of_mul_nonneg_right (hh.le.trans hc) hu₀
      have hps : u*s ≤ s := by linarith only [mul_nonneg (sub_nonneg.mpr hu.le) hs₀]
      exact ⟨⟨hh.le.trans hc,hps,hs'⟩,le_rfl,compare hs',hc,.inl rfl⟩
    · refine ⟨⟨hh.le,hs,hs'.trans hj.le⟩,?_,lower hs,le_rfl,.inr (.inr rfl)⟩
      linarith only [hf,mul_le_mul_of_nonneg_left hs' hu₀.le]

theorem innerCell {u v : ℝ} (hv : 0 < v) (hvu : v < u) (hu : u < 1) :
    IsTriangle {y | cell (u,v) y} := by
  let h := v/(1-u+v)
  let j := h/u
  have hu₀ := hv.trans hvu
  have hd : 0 < 1-u+v := by linarith
  have hh : 0 < h := div_pos hv hd
  have he : h = (u-v)*h+v := by
    have hd' : h*(1-u+v) = v := div_mul_cancel₀ _ hd.ne'
    linarith only [hd']
  have hf : h = u*j := (mul_div_cancel₀ _ hu₀.ne').symm
  have hhu : h < u := by
    apply (div_lt_iff₀ hd).mpr
    linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hvu)]
  have hj : j < 1 := (div_lt_one₀ hu₀).mpr hhu
  have hhj : h < j := by
    apply (lt_div_iff₀ hu₀).mpr
    linarith only [mul_pos hh (sub_pos.mpr hu)]
  refine ⟨(h,h),(1,u),(j,h),?_,?_⟩
  · change (1-h)*(h-h)-(u-h)*(j-h) ≠ 0
    rw [sub_self,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_pos (sub_pos.mpr hhu) (sub_pos.mpr hhj)).ne'
  · apply Set.ext
    rintro ⟨s,p⟩
    have hx : simplex (u,v) := ⟨hv.le,hvu.le,hu.le⟩
    have hn : ¬ extra u v s p := by
      rintro (⟨h',_⟩ | ⟨_,h' | h',_⟩)
      · exact hv.ne' h'
      · exact hv.ne' h'
      · exact hvu.ne' h'
    simp only [mem_ofPred_eq,cell,hx,true_and,mem_union,or_iff_left hn]
    rw [segment_symm ℝ ((1,u) : Plane) (j,h), segment_symm ℝ ((j,h) : Plane) (h,h),
      graph h h 1 u (u-v) v (hhu.trans hu).le he (by ring),
      graph j h 1 u u 0 hj.le (by rw [add_zero]; exact hf) (by ring),
      graph h h j h 0 h hhj.le (by ring) (by ring), innerCore hv hvu hu hh he hj hf,
      add_zero,zero_mul,zero_add]

end TriangleSeam.CellLocal

/-! ## The cell satisfies the gluing conditions -/

namespace TriangleSeam
open Set
namespace CellLocal

theorem fwd (x : Plane) (hx : simplex x) (hu : x.1 < 1) :
    IsTriangle {y | cell x y} := by
  obtain ⟨hv,hvu,_⟩ := hx
  rcases hv.eq_or_lt with he | hv'
  · exact edge hv hvu hu (.inl he.symm)
  rcases hvu.eq_or_lt with he | hvu'
  · exact edge hv hvu hu (.inr he.symm)
  exact innerCell hv' hvu' hu

theorem rev (y : Plane) (hy : simplex y) (hp : 0 < y.2) :
    IsTriangle {x | cell x y} := by
  have hu : (cellD y).1 < 1 := sub_lt_self _ hp
  have h := pullE (fwd (cellD y) ((simplexD y).mpr hy) hu)
  have he : {x | cell x y} = {x | cellE x ∈ {z | cell (cellD y) z}} :=
    Set.ext fun x => cell_dual x y
  exact he.symm ▸ h

lemma right {t : ℝ} {y : Plane} (h : cell (1,t) y) :
    y.1 = y.2 ∧ (t = 0 ∨ y.1 = 1) := by
  simp only [cell, simplex,core,face,extra] at h
  obtain ⟨⟨ht,_,_⟩,⟨_,hp,hs⟩,⟨ha,_,hc,_⟩ | ⟨h₁,h₂⟩ | ⟨ha,_,_⟩⟩ := h
  · refine ⟨by linarith,?_⟩
    rcases ht.eq_or_lt with he | ht'
    · exact .inl he.symm
    right
    exact hs.eq_or_lt.elim id fun hs' => by
      linarith [mul_pos ht' (sub_pos.mpr (hp.trans_lt hs'))]
  · exact ⟨h₂,.inl h₁⟩
  · exact ⟨by linarith,.inr (by linarith)⟩

lemma bottom {s : ℝ} {x : Plane} (h : cell x (s,0)) :
    x.2 = 0 ∧ (s = 0 ∨ x.1 = 0) := by
  have ht := (cell_dual x (s,0)).mp h
  simp only [cellD, sub_zero] at ht
  have he := right ht
  simp only [cellE] at he
  obtain ⟨ha,hb | hb⟩ := he
  · exact ⟨by linarith,.inl hb⟩
  · exact ⟨by linarith,.inr (by linarith)⟩

end CellLocal

theorem cellFacts : CellFacts cell where
  closed := cell_closed
  bounds h := ⟨h.1,h.2.1⟩
  fwd := CellLocal.fwd
  rev := CellLocal.rev
  right := CellLocal.right
  bottom := CellLocal.bottom
  atA t ht ht' := by
    refine ⟨⟨le_rfl,le_rfl,zero_le_one⟩,⟨le_rfl,ht,ht'⟩,.inl ?_⟩
    simp [CellLocal.core,CellLocal.face]
  atC t ht ht' := by
    refine ⟨⟨ht,ht',le_rfl⟩,⟨zero_le_one,le_rfl,le_rfl⟩,.inl ?_⟩
    simp [CellLocal.core,CellLocal.face]
  ab_a t ht ht' :=
    ⟨⟨le_rfl,ht,ht'⟩,⟨le_rfl,le_rfl,zero_le_one⟩,.inr (.inl ⟨rfl,rfl⟩)⟩
  b_ac t ht ht' :=
    ⟨⟨le_rfl,zero_le_one,le_rfl⟩,⟨ht,le_rfl,ht'⟩,.inr (.inl ⟨rfl,rfl⟩)⟩
  seam t ht ht' :=
    ⟨⟨ht,le_rfl,ht'⟩,⟨ht,ht',le_rfl⟩,.inr (.inr ⟨le_rfl,.inr rfl,.inr rfl⟩)⟩

end TriangleSeam

/-! ## Affine charts and locally finite unions -/

namespace TriangleSeam
open Set Topology

def orient (a b c : Plane) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

structure Frame (f : Plane → Plane) : Prop where
  combo : ∀ a b : Plane, ∀ t : ℝ, f ((1-t) • a + t • b) = (1-t) • f a + t • f b
  proper : ∀ a b c : Plane, orient a b c ≠ 0 → orient (f a) (f b) (f c) ≠ 0

lemma Frame.edge {f : Plane → Plane} (hf : Frame f) (a b : Plane) :
    f '' segment ℝ a b = segment ℝ (f a) (f b) := by
  ext z
  constructor
  · rintro ⟨_, ⟨s,t,hs,ht,h,rfl⟩,rfl⟩
    have e : s = 1-t := by linarith
    subst s
    exact ⟨_,_,hs,ht,h,(hf.combo a b t).symm⟩
  · rintro ⟨s,t,hs,ht,h,rfl⟩
    have e : s = 1-t := by linarith
    subst s
    exact ⟨_,⟨_,_,hs,ht,h,rfl⟩,hf.combo a b t⟩

lemma IsTriangle.map {s : Set Plane} (h : IsTriangle s) {f : Plane → Plane} (hf : Frame f) :
    IsTriangle (f '' s) := by
  obtain ⟨a,b,c,hn,rfl⟩ := h
  refine ⟨f a,f b,f c,hf.proper a b c hn,?_⟩
  rw [image_union,image_union,hf.edge,hf.edge,hf.edge]

lemma IsTriangle.pull {P : Plane → Prop} (h : IsTriangle {x | P x})
    {f g : Plane → Plane} (hf : Frame f) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    IsTriangle {x | P (g x)} := by
  have e : {x | P (g x)} = f '' {x | P x} := by
    ext z
    constructor
    · exact fun hz => ⟨_,hz,hfg z⟩
    · rintro ⟨x,hx,rfl⟩
      change P (g (f x))
      rwa [hgf]
  rw [e]
  exact h.map hf

def liftY (r : ℝ) (x : Plane) : Plane := (x.1,x.2 + r)
def mirror (x : Plane) : Plane := (2-x.1,x.2)

theorem frame_liftY (r : ℝ) : Frame (liftY r) := by
  constructor
  · intro a b t
    apply Prod.ext <;> simp only [liftY,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · intro a b c h e
    apply h
    simp only [orient,liftY] at e ⊢
    linarith

theorem frame_mirror : Frame mirror := by
  constructor
  · intro a b t
    apply Prod.ext <;> simp only [mirror,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · intro a b c h e
    apply h
    simp only [orient,mirror] at e ⊢
    linarith

@[simp] lemma mirror_twice (x : Plane) : mirror (mirror x) = x := by simp [mirror]
@[simp] lemma lift_cancel (r : ℝ) (x : Plane) : liftY (-r) (liftY r x) = x := by simp [liftY]
@[simp] lemma lift_cancel' (r : ℝ) (x : Plane) : liftY r (liftY (-r) x) = x := by simp [liftY]

lemma lift_cont (r : ℝ) : Continuous (liftY r) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

lemma mirror_cont : Continuous mirror :=
  (continuous_const.sub continuous_fst).prodMk continuous_snd

theorem frame_cellD : Frame cellD := by
  constructor
  · intro a b t
    apply Prod.ext <;> simp only [cellD,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · intro a b c h e
    apply h
    simp only [orient,cellD] at e ⊢
    linarith

lemma cellD_simplex {x : Plane} (h : simplex x) : simplex (cellD x) := by
  rcases h with ⟨h1,h2,h3⟩
  unfold simplex cellD
  dsimp
  constructor
  · linarith
  constructor <;> linarith

@[simp] theorem cellDE (x : Plane) : cellD (cellE x) = x := by
  apply Prod.ext <;> simp [cellD,cellE]

@[simp] theorem cellED (x : Plane) : cellE (cellD x) = x := by
  apply Prod.ext <;> simp [cellD,cellE]

theorem union_bands (S : ℤ → Set (Plane × Plane))
    (f : Plane × Plane → ℝ) (hf : Continuous f)
    (hc : ∀ i, IsClosed (S i))
    (hb : ∀ i z, z ∈ S i → (i : ℝ) - 2 ≤ f z ∧ f z ≤ (i : ℝ) + 2) :
    IsClosed (⋃ i, S i) := by
  apply LocallyFinite.isClosed_iUnion _ hc
  intro x
  let n := ⌊f x⌋
  have hn : (n : ℝ) ≤ f x := Int.floor_le _
  have hn' : f x < (n : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨f ⁻¹' Ioo (f x-1) (f x+1), hf.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  apply (finite_Icc (n-4) (n+4)).subset
  rintro i ⟨z,hz,ht⟩
  change f x-1 < f z ∧ f z < f x+1 at ht
  obtain ⟨h1,h2⟩ := hb i z hz
  have h3 : (n : ℝ) - 4 ≤ i := by linarith [ht.1]
  have h4 : (i : ℝ) ≤ n+4 := by linarith [ht.2]
  exact ⟨by exact_mod_cast h3,by exact_mod_cast h4⟩

end TriangleSeam

/-! ## Zigzag triangulation of a strip -/

namespace TriangleSeam
open Set

def rise (i : ℤ) (t : ℝ) : ℝ := if i % 2 = 0 then t else 1-t

@[simp] lemma rise_twice (i : ℤ) (t : ℝ) : rise i (rise i t) = t := by
  unfold rise
  split <;> ring

lemma rise_next (i : ℤ) (t : ℝ) : rise (i+1) t = 1-rise i t := by
  unfold rise
  split <;> split <;> first | omega | ring

lemma rise_back (i : ℤ) (t : ℝ) : rise (i-1) t = 1-rise i t := by
  unfold rise
  split <;> split <;> first | omega | ring

lemma rise_unit (i : ℤ) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ rise i t ∧ rise i t ≤ 1 := by
  unfold rise
  split
  · exact h
  · constructor <;> linarith [h.1,h.2]

def zig (i : ℤ) (x : Plane) : Plane := (i + (x.1+x.2),rise i (x.1-x.2))

theorem frame_zig (i : ℤ) : Frame (zig i) := by
  constructor
  · intro a b t
    apply Prod.ext
    · simp only [zig,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; ring
    · simp only [zig,rise,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      split <;> ring
  · intro a b c h e
    apply h
    simp only [orient,zig,rise] at e ⊢
    split at e <;> linarith

lemma cont_zig (i : ℤ) : Continuous (zig i) := by
  unfold zig rise
  by_cases ei : i % 2 = 0
  · simp only [ei, if_true]
    exact (continuous_const.add (continuous_fst.add continuous_snd)).prodMk
      (continuous_fst.sub continuous_snd)
  · simp only [ei,if_false]
    exact (continuous_const.add (continuous_fst.add continuous_snd)).prodMk
      (continuous_const.sub (continuous_fst.sub continuous_snd))

lemma zig_shift (i : ℤ) (t : ℝ) : zig i (1,t) = zig (i+1) (t,0) := by
  apply Prod.ext
  · simp only [zig,Int.cast_add,Int.cast_one]; ring
  · simp only [zig,rise_next,sub_zero]
    unfold rise
    split <;> ring

def band (x : Plane) : Prop := 0 ≤ x.2 ∧ x.2 ≤ 1

lemma zig_bounds (i : ℤ) {x : Plane} (h : simplex x) :
    band (zig i x) ∧ (i : ℝ) ≤ (zig i x).1 ∧ (zig i x).1 ≤ i+2 := by
  rcases h with ⟨h1,h2,h3⟩
  refine ⟨rise_unit i ⟨sub_nonneg.mpr h2,by linarith⟩,?_,?_⟩ <;> simp only [zig] <;> linarith

def core (x : Plane) : Prop := simplex x ∧ x.1 < 1

lemma zig_cover (x : Plane) (h : band x) : ∃ i u, core u ∧ zig i u = x := by
  let n : ℤ := ⌊x.1⌋
  let r := x.1 - n
  let t := rise n x.2
  have h0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
  have h1 : r < 1 := by
    exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x.1)
  have ht : 0 ≤ t ∧ t ≤ 1 := rise_unit n h
  by_cases e : t ≤ r
  · refine ⟨n,((r+t)/2,(r-t)/2),⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
    · dsimp; linarith
    · dsimp; linarith [ht.1]
    · dsimp; linarith
    · dsimp; linarith
    · apply Prod.ext
      · simp only [zig,r]; ring
      · simp only [zig]
        rw [show (r+t)/2 - (r-t)/2 = t by ring]
        exact rise_twice n x.2
  · refine ⟨n-1,((r+2-t)/2,(r+t)/2),⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
    · dsimp; linarith [ht.1]
    · dsimp; linarith [ht.2]
    · dsimp; linarith
    · dsimp; linarith
    · apply Prod.ext
      · simp only [zig,r,Int.cast_sub,Int.cast_one]; ring
      · simp only [zig]
        rw [show (r+2-t)/2 - (r+t)/2 = 1-t by ring,← rise_back n x.2]
        exact rise_twice (n-1) x.2

lemma zig_order {i j : ℤ} {u v : Plane} (hu : core u) (hv : core v)
    (e : zig i u = zig j v) : j ≤ i := by
  by_contra! h
  have h2 : (j : ℝ) < (i : ℝ)+2 := by
    have he := congrArg Prod.fst e
    simp only [zig] at he
    linarith [hu.1.2.1,hu.2,hv.1.1,hv.1.2.1]
  have h3 : j < i+2 := by exact_mod_cast h2
  have hj : j = i+1 := by omega
  subst j
  have he := congrArg Prod.fst e
  have hf := congrArg Prod.snd e
  simp only [zig,Int.cast_add,Int.cast_one] at he
  simp only [zig,rise_next] at hf
  unfold rise at hf
  split at hf <;> linarith [hu.2,hv.1.1]

lemma zig_unique {i j : ℤ} {u v : Plane} (hu : core u) (hv : core v)
    (e : zig i u = zig j v) : i = j ∧ u = v := by
  have ei := le_antisymm (zig_order hv hu e.symm) (zig_order hu hv e)
  subst j
  have h1 := congrArg Prod.fst e
  have h2 := congrArg (fun p : Plane => rise i p.2) e
  simp only [zig,rise_twice] at h1 h2
  exact ⟨rfl, Prod.ext (by linarith) (by linarith)⟩

end TriangleSeam

/-! ## Pairing two closed strips -/

namespace TriangleSeam
open Set

/-- Cells on the two strips have opposite index order. The second
    horizontal coordinate will be reflected after the gluing. -/
def chain (c : Plane → Plane → Prop) (x y : Plane) : Prop :=
  ∃ i : ℤ, ∃ a b, c a b ∧ zig i a = x ∧ zig (-i) (cellD b) = y

variable {c : Plane → Plane → Prop}

lemma chain_range (hc : CellFacts c) {x y : Plane} (h : chain c x y) :
    band x ∧ band y := by
  obtain ⟨i,a,b,hab,rfl,rfl⟩ := h
  exact ⟨(zig_bounds i (hc.bounds hab).1).1,
    (zig_bounds (-i) (cellD_simplex (hc.bounds hab).2)).1⟩

theorem closed_chain (hc : CellFacts c) :
    IsClosed {p : Plane × Plane | chain c p.1 p.2} := by
  let K := {p : Plane × Plane | c p.1 p.2}
  have hk : IsCompact K := by
    have h : IsCompact (Icc (0,0) (1,1) : Set Plane) :=
      isCompact_Icc
    apply (h.prod h).of_isClosed_subset hc.closed
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5,h6⟩⟩ := hc.bounds hxy
    exact ⟨⟨⟨h1.trans h2,h1⟩,h3,h2.trans h3⟩,⟨h4.trans h5,h4⟩,h6,h5.trans h6⟩
  let f (i : ℤ) (p : Plane × Plane) := (zig i p.1,zig (-i) (cellD p.2))
  have hf : Continuous cellD :=
    (continuous_const.sub continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  have he : {p : Plane × Plane | chain c p.1 p.2} = ⋃ i, f i '' K := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨i,a,b,hab,ha,hb⟩
      exact mem_iUnion.mpr ⟨i,(a,b),hab,Prod.ext ha hb⟩
    · intro hp
      obtain ⟨i,⟨a,b⟩,hab,e⟩ := mem_iUnion.mp hp
      exact ⟨i,a,b,hab,congrArg Prod.fst e,congrArg Prod.snd e⟩
  rw [he]
  apply union_bands _ (fun p => p.1.1) continuous_fst.fst
  · intro i
    exact (hk.image (((cont_zig i).comp continuous_fst).prodMk
      ((cont_zig (-i)).comp (hf.comp continuous_snd)))).isClosed
  · rintro i _ ⟨⟨a,b⟩,hab,rfl⟩
    obtain ⟨lo,hi⟩ := (zig_bounds i (hc.bounds hab).1).2
    exact ⟨le_trans (by linarith : (i : ℝ) - 2 ≤ i) lo,hi⟩

theorem chain_swap (hd : ∀ a b, c a b ↔ c (cellD b) (cellE a))
    {x y : Plane} (h : chain c x y) : chain c y x := by
  obtain ⟨i,a,b,hab,rfl,rfl⟩ := h
  exact ⟨-i,cellD b,cellE a,(hd a b).mp hab,rfl,by rw [neg_neg,cellDE]⟩

/-- Transport a contact on a shared edge into the next chart. -/
lemma shift_contact (hc : CellFacts c) (i : ℤ) {t : ℝ} {b : Plane} (h : c (1,t) b) :
    ∃ d, c (t,0) d ∧ zig (-(i+1)) (cellD d) = zig (-i) (cellD b) := by
  obtain ⟨hb,he⟩ := hc.right h
  obtain ⟨⟨ht1,ht2,_⟩,⟨h1,h2,h3⟩⟩ := hc.bounds h
  change 0 ≤ t at ht1
  change t ≤ 1 at ht2
  refine ⟨(1-b.2,0),?_,?_⟩
  · rcases he with e|e
    · subst t
      exact hc.atA _ (by linarith) (by linarith)
    · rw [show 1-b.2 = 0 by linarith]
      exact hc.ab_a _ ht1 ht2
  · have eq : cellD b = (1-b.2,0) := by simp [cellD,hb]
    have eq' : cellD (1-b.2,0) = (1,1-b.2) := by simp [cellD]
    rw [eq',eq,zig_shift,show -(i+1)+1 = -i by omega]

theorem chain_normal (hc : CellFacts c) {x y : Plane} (h : chain c x y) :
    ∃ i : ℤ, ∃ a b, core a ∧ c a b ∧ zig i a = x ∧ zig (-i) (cellD b) = y := by
  obtain ⟨i,⟨u,v⟩,b,hb,rfl,rfl⟩ := h
  have ha := (hc.bounds hb).1
  rcases lt_or_eq_of_le ha.2.2 with e|e
  · exact ⟨i,_,_,⟨ha,e⟩,hb,rfl,rfl⟩
  change u = 1 at e
  subst u
  obtain ⟨d,hd,ed⟩ := shift_contact hc i hb
  rcases lt_or_eq_of_le (hc.bounds hd).1.2.2 with e|e
  · exact ⟨i+1,_,_,⟨(hc.bounds hd).1,e⟩,hd,(zig_shift i v).symm,ed⟩
  change v = 1 at e
  subst v
  obtain ⟨w,hw,ew⟩ := shift_contact hc (i+1) hd
  exact ⟨i+1+1,_,_,⟨(hc.bounds hw).1,zero_lt_one⟩,hw,
    ((zig_shift i 1).trans (zig_shift (i+1) 0)).symm,ew.trans ed⟩

theorem chain_tri (hc : CellFacts c) (x : Plane) (hx : band x) :
    IsTriangle {y | chain c x y} := by
  obtain ⟨i,a,ha,rfl⟩ := zig_cover x hx
  have he : {y | chain c (zig i a) y} = zig (-i) '' (cellD '' {b | c a b}) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,a',b,ha',hb,ex,ey⟩ := chain_normal hc hy
      obtain ⟨rfl,rfl⟩ := zig_unique ha' ha ex
      exact ⟨_,⟨b,hb,rfl⟩,ey⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨i,a,b,hb,rfl,rfl⟩
  rw [he]
  exact ((hc.fwd a ha.1 ha.2).map frame_cellD).map (frame_zig (-i))

theorem chain_seam (hc : CellFacts c) (r : ℝ) :
    chain c (r,0) (mirror (r,0)) := by
  let n : ℤ := ⌊r/2⌋
  let t := r/2 - n
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht' : t ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (r/2))).le
  have h1 : (2*n)%2 = 0 := by omega
  have h2 : (-(2*n))%2 = 0 := by omega
  refine ⟨2*n,(t,t),(1,t),hc.seam _ ht ht',?_,?_⟩
  · apply Prod.ext
    · simp only [zig,Int.cast_mul,Int.cast_ofNat,t]; ring
    · simp [zig,rise,h1]
  · apply Prod.ext
    · simp only [zig,cellD,mirror,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,t]; ring
    · simp [zig,cellD,mirror,rise,h2]

end TriangleSeam

/-!
# The complementary strip in the reciprocal triangle construction

The second coordinate is the height in a strip of width one.
The relation has no points at height zero. At height one it identifies
equal horizontal coordinates, which are already related by the adjacent
zigzag cells. Each open-strip section is an affine copy of the same
triangular boundary, in either direction.
-/

namespace TriangleSeam
open Set

def gap (x y : Plane) : Prop :=
  0 ≤ x.2 ∧ x.2 ≤ 1 ∧ 0 ≤ y.2 ∧ y.2 ≤ 1 ∧ y.2 ≤ x.2 ∧
  |x.2*y.1 - y.2*x.1 + (1-x.2)*(1-y.2)| ≤ (2-x.2)*y.2 - x.2 ∧
  (y.2 = x.2 ∨ |x.2*y.1 - y.2*x.1 + (1-x.2)*(1-y.2)| = (2-x.2)*y.2 - x.2)

theorem isClosed_gap : IsClosed {p : Plane × Plane | gap p.1 p.2} := by
  have hx : Continuous (fun p : Plane × Plane => p.1.2) := continuous_fst.snd
  have hy : Continuous (fun p : Plane × Plane => p.2.2) := continuous_snd.snd
  have hL : Continuous (fun p : Plane × Plane =>
      |p.1.2*p.2.1 - p.2.2*p.1.1 + (1-p.1.2)*(1-p.2.2)|) :=
    (((hx.mul continuous_snd.fst).sub (hy.mul continuous_fst.fst)).add
      ((continuous_const.sub hx).mul (continuous_const.sub hy))).abs
  have hG : Continuous (fun p : Plane × Plane => (2-p.1.2)*p.2.2 - p.1.2) :=
    ((continuous_const.sub hx).mul hy).sub hx
  simp only [gap, ofPred_and, ofPred_or]
  exact (isClosed_le continuous_const hx).inter ((isClosed_le hx continuous_const).inter
    ((isClosed_le continuous_const hy).inter ((isClosed_le hy continuous_const).inter
    ((isClosed_le hy hx).inter ((isClosed_le hL hG).inter
    ((isClosed_eq hy hx).union (isClosed_eq hL hG)))))))

theorem gap_range {x y : Plane} (h : gap x y) :
    (0 < x.2 ∧ x.2 < 1 ∧ 0 < y.2 ∧ y.2 < 1) ∨
    (x.2 = 1 ∧ y.2 = 1 ∧ x.1 = y.1) := by
  obtain ⟨hs,hs',ht,ht',hst,hL,_⟩ := h
  have hG := le_trans (abs_nonneg _) hL
  rcases hs'.eq_or_lt with he | he
  · right
    have et : y.2 = 1 := by rw [he] at hG; linarith
    refine ⟨he, et, ?_⟩
    rw [he, et] at hL
    obtain ⟨ha,hb⟩ := abs_le.mp hL
    linarith
  · left
    have ht0 : 0 < y.2 := by
      rcases ht.eq_or_lt with et | et
      · have es : x.2 = 0 := by rw [← et] at hG; linarith
        rw [es, ← et] at hL
        linarith [(abs_le.mp hL).2]
      exact et
    exact ⟨ht0.trans_le hst,he,ht0,hst.trans_lt he⟩

theorem gap_top (u : ℝ) : gap (u,1) (u,1) := by
  norm_num [gap]

private noncomputable def shear (a b c d e : ℝ) (z : Plane) : Plane :=
  (a*z.1 + b*z.2 + c, d*z.2 + e)

/-- Invertible triangular affine changes of coordinates preserve triangle boundaries. -/
private theorem shear_triangle (a b c d e : ℝ) (ha : a ≠ 0) (hd : d ≠ 0)
    {S : Set Plane} (h : IsTriangle S) : IsTriangle {z | shear a b c d e z ∈ S} := by
  let F := shear a b c d e
  have inj : Function.Injective F := by
    intro z w hzw
    have hu := congrArg Prod.fst hzw
    have hv := congrArg Prod.snd hzw
    simp only [F,shear] at hu hv
    have he := mul_left_cancel₀ hd (add_right_cancel hv)
    rw [he] at hu
    exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel (add_right_cancel hu))) he
  have onto : Function.Surjective F := by
    intro y
    let t := (y.2-e)/d
    refine ⟨((y.1-b*t-c)/a,t),Prod.ext ?_ ?_⟩
    · change a*((y.1-b*t-c)/a) + b*t + c = y.1
      rw [mul_div_cancel₀ _ ha]
      ring
    · change d*((y.2-e)/d) + e = y.2
      rw [mul_div_cancel₀ _ hd]
      ring
  have seg (x y z : Plane) :
      F z ∈ segment ℝ (F x) (F y) ↔ z ∈ segment ℝ x y := by
    have comb (t : ℝ) : (1-t) • F x + t • F y = F ((1-t) • x + t • y) := by
      apply Prod.ext <;>
        simp only [F,shear,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        ring
    rw [segment_eq_image,segment_eq_image]
    constructor
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,inj ((comb t).symm.trans he)⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,comb t⟩
  obtain ⟨u,v,w,det,rfl⟩ := h
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  obtain ⟨z,rfl⟩ := onto w
  refine ⟨x,y,z,?_,?_⟩
  · intro hz
    apply det
    simp only [F,shear]
    linear_combination a*d*hz
  · ext r
    exact or_congr (or_congr (seg x y r) (seg y z r)) (seg z x r)

private theorem standard_triangle {r : ℝ} (hr : 0 < r) :
    IsTriangle {p : Plane | p.2 ≤ r ∧ |p.1| ≤ p.2 ∧ (p.2 = r ∨ |p.1| = p.2)} := by
  refine ⟨(0,0),(r,r),(-r,r),?_,?_⟩
  · simp only [sub_zero]
    nlinarith
  ext p
  have base : p ∈ segment ℝ ((r,r) : Plane) (-r,r) ↔ p.2 = r ∧ |p.1| ≤ r := by
    rw [segment_eq_image]
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      refine ⟨by ring,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith
    · rintro ⟨h₂,h₁⟩
      obtain ⟨hl,hu⟩ := abs_le.mp h₁
      have h2 : 0 < 2*r := by linarith
      refine ⟨(r-p.1)/(2*r),⟨div_nonneg (by linarith) h2.le,(div_le_iff₀ h2).mpr
        (by linarith)⟩,Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
        rw [h₂]
        ring
  have side (u : ℝ) : p ∈ segment ℝ ((0,0) : Plane) (u*r,r) ↔
      0 ≤ p.2 ∧ p.2 ≤ r ∧ p.1 = u*p.2 := by
    rw [segment_eq_image]
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      exact ⟨by nlinarith,by nlinarith,by ring⟩
    · rintro ⟨hl,hu,hp⟩
      refine ⟨p.2/r,⟨div_nonneg hl hr.le,(div_le_iff₀ hr).mpr (by linarith)⟩,Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,hp]
        field_simp
        ring
      · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
        field_simp
        ring
  have pos := side 1
  have neg := side (-1)
  simp only [one_mul,neg_one_mul] at pos neg
  rw [mem_ofPred_eq,mem_union,mem_union,pos,base,segment_symm,neg]
  constructor
  · rintro ⟨hu,hv,hb|he⟩
    · exact Or.inl (Or.inr ⟨hb,hb ▸ hv⟩)
    have hp := (abs_nonneg _).trans hv
    rcases le_total 0 p.1 with h | h
    · exact Or.inl (Or.inl ⟨hp,hu,(abs_of_nonneg h).symm.trans he⟩)
    · rw [abs_of_nonpos h] at he
      exact Or.inr ⟨hp,hu,by linarith⟩
  · rintro ((⟨hl,hu,hp⟩ | ⟨he,hv⟩) | ⟨hl,hu,hp⟩)
    · rw [hp,abs_of_nonneg hl]
      exact ⟨hu,le_rfl,Or.inr rfl⟩
    · rw [he]
      exact ⟨le_rfl,hv,Or.inl rfl⟩
    · rw [hp,abs_neg,abs_of_nonneg hl]
      exact ⟨hu,le_rfl,Or.inr rfl⟩

private theorem width_cmp {G R s t : ℝ} (k : ℝ) (hk : 0 < k) (h : G-R = k*(t-s)) :
    (G ≤ R ↔ t ≤ s) ∧ (G = R ↔ t = s) := by
  constructor
  · constructor
    · intro hg
      by_contra! ht
      linarith [mul_pos hk (sub_pos.mpr ht)]
    · intro ht
      linarith [mul_nonneg hk.le (sub_nonneg.mpr ht)]
  · constructor
    · intro hg
      exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hk.ne' (by linarith : k*(t-s)=0))
    · rintro rfl
      linarith

theorem gap_fwd (x : Plane) (h : 0 < x.2 ∧ x.2 < 1) : IsTriangle {y | gap x y} := by
  have h₂ : 0 < 2-x.2 := by linarith [h.2]
  have hR := mul_pos h.1 (sub_pos.mpr h.2)
  have tri := shear_triangle x.2 (x.2-x.1-1) (1-x.2) (2-x.2) (-x.2)
    h.1.ne' h₂.ne' (standard_triangle hR)
  refine Eq.mpr (congrArg IsTriangle ?_) tri
  ext y
  simp only [mem_ofPred_eq, shear, gap]
  have hG : (2-x.2)*y.2 + -x.2 = (2-x.2)*y.2 - x.2 := by ring
  have hL : x.2*y.1+(x.2-x.1-1)*y.2+(1-x.2) =
      x.2*y.1-y.2*x.1+(1-x.2)*(1-y.2) := by ring
  obtain ⟨hs,he⟩ := width_cmp (G:=(2-x.2)*y.2-x.2) (R:=x.2*(1-x.2))
    (s:=x.2) (t:=y.2) (2-x.2) h₂ (by ring)
  rw [hG,hL,hs,he]
  constructor
  · exact fun ⟨_,_,_,_,ha,hb,hc⟩ => ⟨ha,hb,hc⟩
  · rintro ⟨ht,hG',he'⟩
    have h₀ := (abs_nonneg _).trans hG'
    have ht' : 0 ≤ y.2 := by
      by_contra! hneg
      linarith [mul_neg_of_pos_of_neg h₂ hneg,h.1]
    exact ⟨h.1.le,h.2.le,ht',ht.trans h.2.le,ht,hG',he'⟩

theorem gap_rev (y : Plane) (h : 0 < y.2 ∧ y.2 < 1) : IsTriangle {x | gap x y} := by
  have h₂ : 0 < 1+y.2 := by linarith [h.1]
  have hR := mul_pos h.1 (sub_pos.mpr h.2)
  have tri := shear_triangle (-y.2) (y.1+y.2-1) (1-y.2) (-(1+y.2)) (2*y.2)
    (neg_ne_zero.mpr h.1.ne') (neg_ne_zero.mpr h₂.ne') (standard_triangle hR)
  refine Eq.mpr (congrArg IsTriangle ?_) tri
  ext x
  simp only [mem_ofPred_eq, shear, gap]
  have hG : -(1+y.2)*x.2+2*y.2 = (2-x.2)*y.2 - x.2 := by ring
  have hL : -y.2*x.1+(y.1+y.2-1)*x.2+(1-y.2) =
      x.2*y.1-y.2*x.1+(1-x.2)*(1-y.2) := by ring
  obtain ⟨hs,he⟩ := width_cmp (G:=(2-x.2)*y.2-x.2) (R:=y.2*(1-y.2))
    (s:=x.2) (t:=y.2) (1+y.2) h₂ (by ring)
  rw [hG,hL,hs,he]
  constructor
  · exact fun ⟨_,_,_,_,ha,hb,hc⟩ => ⟨ha,hb,hc⟩
  · rintro ⟨hs',hG',he'⟩
    have h₀ := (abs_nonneg _).trans hG'
    have hs₁ : x.2 ≤ 1 := by
      by_contra! hgt
      linarith [mul_pos h₂ (sub_pos.mpr hgt),h.2]
    exact ⟨h.1.le.trans hs',hs₁,h.1.le,h.2.le,hs',hG',he'⟩

end TriangleSeam

/-! ## The joint of the two constructions -/

namespace TriangleSeam
open Set

/-- A layer consists of a closed band and the open band just below it.
The latter is allowed to reach the joint, where all new contacts are redundant. -/
def layer (c : Plane → Plane → Prop) (x y : Plane) : Prop :=
  chain c x (mirror y) ∨ gap (liftY 1 x) (liftY 1 y)

variable {c : Plane → Plane → Prop}

theorem closed_layer (hc : CellFacts c) :
    IsClosed {p : Plane × Plane | layer c p.1 p.2} := by
  exact ((closed_chain hc).preimage (continuous_fst.prodMk (mirror_cont.comp continuous_snd))).union
    (isClosed_gap.preimage (((lift_cont 1).comp continuous_fst).prodMk
      ((lift_cont 1).comp continuous_snd)))

theorem layer_bounds (hc : CellFacts c) (x y : Plane) (h : layer c x y) :
    (-1 < x.2 ∧ x.2 ≤ 0 ∧ -1 < y.2 ∧ y.2 ≤ 0) ∨
    (0 ≤ x.2 ∧ x.2 ≤ 1 ∧ 0 ≤ y.2 ∧ y.2 ≤ 1) := by
  rcases h with h|h
  · obtain ⟨⟨hx,hx'⟩,hy⟩ := chain_range hc h
    exact Or.inr ⟨hx,hx',hy⟩
  · have hh := gap_range h
    simp only [liftY] at hh
    rcases hh with ⟨a,b,d,e⟩ | ⟨a,b,_⟩ <;>
      left <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma joint (hc : CellFacts c) {x y : Plane} (h : gap (liftY 1 x) (liftY 1 y))
    (he : 0 ≤ x.2 ∨ 0 ≤ y.2) : chain c x (mirror y) := by
  have hh := gap_range h
  simp only [liftY] at hh
  rcases hh with ⟨_,h1,_,h2⟩|⟨h1,h2,h3⟩
  · rcases he with h0|h0 <;> linarith
  · have ex : x = (x.1,0) := Prod.ext rfl (by dsimp; linarith)
    have ey : y = (x.1,0) := Prod.ext h3.symm (by dsimp; linarith)
    exact ex.symm ▸ (show chain c (x.1,0) (mirror y) from ey.symm ▸ chain_seam hc x.1)

theorem layer_fwd (hc : CellFacts c) (x : Plane) (l : -1 < x.2) (u : x.2 ≤ 1) :
    IsTriangle {y | layer c x y} := by
  rcases lt_or_ge x.2 0 with h|h
  · have he : {y | layer c x y} = {y | gap (liftY 1 x) (liftY 1 y)} := by
      ext y
      refine ⟨?_,Or.inr⟩
      rintro (hc'|hg)
      · exact (h.not_ge (chain_range hc hc').1.1).elim
      · exact hg
    rw [he]
    have hu : 0 < (liftY 1 x).2 ∧ (liftY 1 x).2 < 1 := by
      simp only [liftY]; constructor <;> linarith
    exact (gap_fwd _ hu).pull (frame_liftY (-1)) (lift_cancel' _) (lift_cancel _)
  · have he : {y | layer c x y} = {y | chain c x (mirror y)} := by
      ext y
      exact ⟨fun hy => Or.elim hy id (fun hg => joint hc hg (Or.inl h)),Or.inl⟩
    rw [he]
    exact (chain_tri hc x ⟨h,u⟩).pull frame_mirror mirror_twice mirror_twice

theorem layer_rev (hc : CellFacts c) (hd : ∀ a b, c a b ↔ c (cellD b) (cellE a))
    (y : Plane) (l : -1 < y.2) (u : y.2 ≤ 1) :
    IsTriangle {x | layer c x y} := by
  rcases lt_or_ge y.2 0 with h|h
  · have he : {x | layer c x y} = {x | gap (liftY 1 x) (liftY 1 y)} := by
      ext x
      refine ⟨?_,Or.inr⟩
      rintro (hc'|hg)
      · exact (h.not_ge (chain_range hc hc').2.1).elim
      · exact hg
    rw [he]
    have hu : 0 < (liftY 1 y).2 ∧ (liftY 1 y).2 < 1 := by
      simp only [liftY]; constructor <;> linarith
    exact (gap_rev _ hu).pull (frame_liftY (-1)) (lift_cancel' _) (lift_cancel _)
  · have he : {x | layer c x y} = {x | chain c (mirror y) x} := by
      ext x
      refine ⟨?_,fun hx => Or.inl (chain_swap hd hx)⟩
      rintro (hc'|hg)
      · exact chain_swap hd hc'
      · exact chain_swap hd (joint hc hg (Or.inr h))
    rw [he]
    exact chain_tri hc (mirror y) ⟨h,u⟩

end TriangleSeam

/-! ## Metric realization of a separated closed relation -/

namespace TriangleSeam

/-- The cap is one precisely on the closed relation. It never falls below one half. -/
private noncomputable def edgeCap (S : Set (Plane × Plane)) (x y : Plane) : ℝ :=
  1 - min 1 (Metric.infDist (x, y) S) / 2

private lemma half_le_edgeCap (S : Set (Plane × Plane)) (x y : Plane) :
    1/2 ≤ edgeCap S x y := by
  unfold edgeCap
  linarith [min_le_left (1 : ℝ) (Metric.infDist (x, y) S)]

private lemma edgeCap_le_one (S : Set (Plane × Plane)) (x y : Plane) :
    edgeCap S x y ≤ 1 := by
  have h : 0 ≤ min 1 (Metric.infDist (x, y) S) := le_min zero_le_one Metric.infDist_nonneg
  unfold edgeCap
  linarith

private lemma edgeCap_move (S : Set (Plane × Plane)) (x y z : Plane) :
    edgeCap S x z ≤ dist x y + edgeCap S y z := by
  have h := Metric.infDist_le_infDist_add_dist (x := (y,z)) (y := (x,z)) (s := S)
  rw [dist_prod_same_right, dist_comm y x] at h
  have h' : min 1 (Metric.infDist (y,z) S) ≤ min 1 (Metric.infDist (x,z) S) + dist x y := by
    rcases le_total 1 (Metric.infDist (x,z) S) with he | he
    · rw [min_eq_left he]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
    · rw [min_eq_right he]
      exact (min_le_right _ _).trans h
  unfold edgeCap
  linarith [dist_nonneg (x := x) (y := y)]

/-- Capping ordinary distance preserves all sufficiently small balls. -/
private lemma edgeCap_topology (S : Set (Plane × Plane)) :
    InducesUsualTopology (fun x y => min (dist x y) (edgeCap S x y)) := by
  intro U
  rw [Metric.isOpen_iff]
  constructor
  · intro hop x hx
    obtain ⟨r,hr,hu⟩ := hop x hx
    refine ⟨min r (1/2), lt_min hr (by norm_num), ?_⟩
    intro y hy
    apply hu
    rw [Metric.mem_ball, dist_comm]
    rcases min_lt_iff.mp hy with h | h
    · exact h.trans_le (min_le_left _ _)
    · exact ((half_le_edgeCap S x y).not_gt (h.trans_le (min_le_right _ _))).elim
  · intro hop x hx
    obtain ⟨r,hr,hu⟩ := hop x hx
    refine ⟨r,hr,fun y hy => hu y ?_⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by rwa [Metric.mem_ball, dist_comm] at hy)

/-- A closed symmetric relation separated by at least one can be realized as the
unit-distance relation of a compatible metric. -/
theorem realize (F : Plane → Plane → Prop)
    (hc : IsClosed {p : Plane × Plane | F p.1 p.2})
    (hs : ∀ x y, F x y → F y x) (hsep : ∀ x y, F x y → 1 ≤ dist x y)
    (ht : ∀ x, IsTriangle {y | F x y}) :
    ∃ d : Plane → Plane → ℝ, IsMetric d ∧ InducesUsualTopology d ∧
      ∀ x, IsTriangle {y | d x y = 1} := by
  let S := {p : Plane × Plane | F p.1 p.2}
  have hn : S.Nonempty := by
    obtain ⟨a,b,c,_,he⟩ := ht 0
    refine ⟨(0,a), show a ∈ {y | F 0 y} from ?_⟩
    rw [he]
    exact Or.inl (Or.inl (left_mem_segment ℝ a b))
  have hswap : ∀ x y : Plane, Metric.infDist (x,y) S ≤ Metric.infDist (y,x) S := by
    intro x y
    apply (Metric.le_infDist hn).mpr
    rintro ⟨a,b⟩ hab
    have hba : (b,a) ∈ S := hs a b hab
    have h := Metric.infDist_le_dist_of_mem (x := (x,y)) hba
    change Metric.infDist (x,y) S ≤ max (dist y a) (dist x b)
    rw [max_comm]
    exact h
  have heq : ∀ x y, edgeCap S x y = edgeCap S y x := by
    intro x y
    unfold edgeCap
    rw [le_antisymm (hswap x y) (hswap y x)]
  refine ⟨fun x y => min (dist x y) (edgeCap S x y), ?_, edgeCap_topology S, ?_⟩
  · simp only [IsMetric]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      have h := half_le_edgeCap S x y
      constructor
      · intro hz
        apply dist_eq_zero.mp
        rcases le_total (dist x y) (edgeCap S x y) with hd | hd
        · rwa [min_eq_left hd] at hz
        · rw [min_eq_right hd] at hz
          linarith
      · rintro rfl
        rw [dist_self, min_eq_left (by linarith : (0:ℝ) ≤ edgeCap S x x)]
    · intro x y
      rw [dist_comm x y, heq x y]
    · intro x y z
      rcases le_total (dist x y) (edgeCap S x y) with hl | hl <;>
        rcases le_total (dist y z) (edgeCap S y z) with hr | hr
      · rw [min_eq_left hl, min_eq_left hr]
        exact (min_le_left _ _).trans (dist_triangle x y z)
      · rw [min_eq_left hl, min_eq_right hr]
        exact (min_le_right _ _).trans (edgeCap_move S x y z)
      · rw [min_eq_right hl, min_eq_left hr, heq x z, heq x y, dist_comm y z, add_comm]
        exact (min_le_right _ _).trans (edgeCap_move S z y x)
      · rw [min_eq_right hl, min_eq_right hr]
        apply (min_le_right _ _).trans
        linarith [edgeCap_le_one S x z, half_le_edgeCap S x y, half_le_edgeCap S y z]
  · intro x
    have hset : {y | min (dist x y) (edgeCap S x y) = 1} = {y | F x y} := by
      ext y
      change min (dist x y) (edgeCap S x y) = 1 ↔ (x,y) ∈ S
      constructor
      · intro h
        by_contra hnmem
        have hp := (hc.notMem_iff_infDist_pos hn).mp hnmem
        have hm : 0 < min 1 (Metric.infDist (x,y) S) := lt_min zero_lt_one hp
        have hle := min_le_right (dist x y) (edgeCap S x y)
        rw [h] at hle
        unfold edgeCap at hle
        linarith
      · intro h
        unfold edgeCap
        rw [Metric.infDist_zero_of_mem h, min_eq_right zero_le_one, zero_div, sub_zero,
          min_eq_right (hsep x y h)]
    rw [hset]
    exact ht x

end TriangleSeam

/-! ## Assembling the whole plane -/

namespace TriangleSeam
namespace StackLocal

def inside (x : Plane) : Prop := -1 < x.2 ∧ x.2 ≤ 1

def low (k : ℤ) := liftY (-(4*(k:ℝ)))
def high (k : ℤ) := liftY (-(4*(k:ℝ)+2))

def paired (T : Plane → Plane → Prop) (k : ℤ) (x y : Plane) : Prop :=
  T (low k x) (high k y) ∨ T (low k y) (high k x)

def linked (T : Plane → Plane → Prop) (x y : Plane) : Prop := ∃ k, paired T k x y

/-- The pair of half-open slabs at level k covers the heights in (4k−1,4k+3]. -/
lemma cover (x : Plane) : ∃ k, inside (low k x) ∨ inside (high k x) := by
  let k := ⌈(x.2 - 3)/4⌉
  have h₁ : (x.2 - 3)/4 ≤ (k:ℝ) := Int.le_ceil _
  have h₂ : (k:ℝ) < (x.2 - 3)/4 + 1 := Int.ceil_lt_add_one _
  refine ⟨k,?_⟩
  simp only [inside,low,high,liftY]
  by_cases h : x.2 ≤ 4*(k:ℝ)+1
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma same_level {a b : ℤ} {x : Plane}
    (ha : inside (low a x) ∨ inside (high a x))
    (hb : inside (low b x) ∨ inside (high b x)) : a = b := by
  have bounds : ∀ k : ℤ, inside (low k x) ∨ inside (high k x) →
      4*(k:ℝ)-1 < x.2 ∧ x.2 ≤ 4*(k:ℝ)+3 := by
    intro k hk
    simp only [inside,low,high,liftY] at hk
    rcases hk with ⟨u,v⟩ | ⟨u,v⟩ <;> constructor <;> linarith
  obtain ⟨a₁,a₂⟩ := bounds a ha
  obtain ⟨b₁,b₂⟩ := bounds b hb
  apply le_antisymm
  · by_contra! h
    have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast (Int.add_one_le_of_lt h)
    linarith
  · by_contra! h
    have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast (Int.add_one_le_of_lt h)
    linarith

lemma disjoint_halves {k : ℤ} {x : Plane}
    (hl : inside (low k x)) (hu : inside (high k x)) : False := by
  simp only [inside,low,high,liftY] at hl hu
  linarith [hl.2,hu.1]

variable {T : Plane → Plane → Prop}

lemma stack_closed (hc : IsClosed {p : Plane × Plane | T p.1 p.2})
    (hb : ∀ x y, T x y → inside x ∧ inside y) :
    IsClosed {p : Plane × Plane | linked T p.1 p.2} := by
  let S := fun k : ℤ => {p : Plane × Plane | paired T k p.1 p.2}
  have he : {p : Plane × Plane | linked T p.1 p.2} = ⋃ k, S k := by
    ext p
    simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, linked]
  rw [he]
  apply union_bands S (fun z => z.1.2 / 4) ((continuous_snd.comp continuous_fst).div_const 4)
  · intro k
    have h₁ : Continuous (low k) := lift_cont _
    have h₂ : Continuous (high k) := lift_cont _
    have h₃ : Continuous (fun p : Plane × Plane => (low k p.1, high k p.2)) :=
      (h₁.comp continuous_fst).prodMk (h₂.comp continuous_snd)
    have h₄ : Continuous (fun p : Plane × Plane => (low k p.2, high k p.1)) :=
      (h₁.comp continuous_snd).prodMk (h₂.comp continuous_fst)
    exact (hc.preimage h₃).union (hc.preimage h₄)
  · intro k z hz
    have h : inside (low k z.1) ∨ inside (high k z.1) :=
      hz.imp (fun h => (hb _ _ h).1) (fun h => (hb _ _ h).2)
    simp only [inside,low,high,liftY] at h
    rcases h with ⟨u,v⟩ | ⟨u,v⟩ <;> constructor <;> linarith

lemma stack_sections (hb : ∀ x y, T x y → inside x ∧ inside y)
    (hf : ∀ x, inside x → IsTriangle {y | T x y})
    (hr : ∀ y, inside y → IsTriangle {x | T x y}) (x : Plane) :
    IsTriangle {y | linked T x y} := by
  obtain ⟨k,hk⟩ := cover x
  have key : ∀ y, linked T x y ↔ paired T k x y := by
    intro y
    refine ⟨?_,fun h => ⟨k,h⟩⟩
    rintro ⟨j,hj⟩
    have hj' : inside (low j x) ∨ inside (high j x) :=
      hj.imp (fun h => (hb _ _ h).1) (fun h => (hb _ _ h).2)
    obtain rfl := same_level hj' hk
    exact hj
  rcases hk with hl | hu
  · have he : {y | linked T x y} = {y | T (low k x) (high k y)} := by
      ext y
      rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,key]
      exact ⟨fun h => h.resolve_right (fun h' => disjoint_halves hl (hb _ _ h').2), Or.inl⟩
    rw [he]
    exact (hf _ hl).pull (g := high k) (frame_liftY (4*(k:ℝ)+2))
      (lift_cancel _) (lift_cancel' _)
  · have he : {y | linked T x y} = {y | T (low k y) (high k x)} := by
      ext y
      rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,key]
      exact ⟨fun h => h.resolve_left (fun h' => disjoint_halves (hb _ _ h').1 hu), Or.inr⟩
    rw [he]
    exact (hr _ hu).pull (g := low k) (frame_liftY (4*(k:ℝ)))
      (lift_cancel _) (lift_cancel' _)

end StackLocal

open StackLocal in
/-- Translate a reciprocal pair of slabs by all multiples of four. -/
theorem stack (T : Plane → Plane → Prop)
    (hc : IsClosed {p : Plane × Plane | T p.1 p.2})
    (hb : ∀ x y, T x y →
      ((-1 < x.2 ∧ x.2 ≤ 0 ∧ -1 < y.2 ∧ y.2 ≤ 0) ∨
        (0 ≤ x.2 ∧ x.2 ≤ 1 ∧ 0 ≤ y.2 ∧ y.2 ≤ 1)))
    (hf : ∀ x : Plane, -1 < x.2 → x.2 ≤ 1 → IsTriangle {y | T x y})
    (hr : ∀ y : Plane, -1 < y.2 → y.2 ≤ 1 → IsTriangle {x | T x y}) :
    ∃ d : Plane → Plane → ℝ, IsMetric d ∧ InducesUsualTopology d ∧
      ∀ x, IsTriangle {y | d x y = 1} := by
  have hin : ∀ x y, T x y → inside x ∧ inside y := by
    intro x y h
    unfold inside
    rcases hb x y h with ⟨a,b,c,e⟩ | ⟨a,b,c,e⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have sep : ∀ k x y, T (low k x) (high k y) → 1 ≤ dist x y := by
    intro k x y h
    have h' := hb _ _ h
    simp only [low,high,liftY] at h'
    rw [Prod.dist_eq,Real.dist_eq]
    apply le_max_of_le_right
    apply le_trans _ (neg_le_abs _)
    rcases h' with ⟨a,b,c,e⟩ | ⟨a,b,c,e⟩ <;> linarith
  apply realize (linked T) (stack_closed hc hin)
  · rintro x y ⟨k,h⟩
    exact ⟨k,Or.symm h⟩
  · rintro x y ⟨k,h|h⟩
    · exact sep k x y h
    · rw [dist_comm]
      exact sep k y x h
  · exact stack_sections hin (fun x h => hf x h.1 h.2) (fun y h => hr y h.1 h.2)

end TriangleSeam

open TriangleSeam in
theorem OMA.solution : type_of% @OMA.S_mse_4769164.main := by
  exact stack (layer cell) (closed_layer cellFacts) (layer_bounds cellFacts)
    (layer_fwd cellFacts) (layer_rev cellFacts cell_dual)
