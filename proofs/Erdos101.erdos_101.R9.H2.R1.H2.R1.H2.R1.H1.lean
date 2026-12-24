import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1
import Mathlib.LinearAlgebra.CrossProduct

/-! Pin a projective side and count the completions in the resulting affine chart. -/

-- Credit: @longvvy

open Finset
open scoped Matrix Classical

noncomputable section

private abbrev P := Fin 3 → ℝ
private abbrev A := ℝ × ℝ

private lemma dot3 (w x : P) :
    w ⬝ᵥ x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private def line (V : Finset P) (w : P) := V.filter fun x => w ⬝ᵥ x = 0

private structure Plane (V : Finset P) : Prop where
  nz : ∀ x ∈ V, x ≠ 0
  sep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ t : ℝ, x ≠ t • y
  cap : ∀ w, w ≠ 0 → (line V w).card ≤ 4

variable {V : Finset P} {x y w n : P}

private lemma Plane.cross (H : Plane V) (hx : x ∈ V) (hy : y ∈ V) (h : x ≠ y) :
    x ⨯₃ y ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' (H.nz x hx)).mpr fun t => (H.sep y hy x hx h.symm t).symm)

private lemma normal (h : x ⨯₃ y ≠ 0) (hx : w ⬝ᵥ x = 0) (hy : w ⬝ᵥ y = 0) :
    ∃ t : ℝ, w = t • (x ⨯₃ y) := by
  by_contra! bad
  have hn := crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' h).mpr fun t => (bad t).symm)
  apply hn
  rw [cross_cross_eq_smul_sub_smul, dotProduct_comm x, dotProduct_comm y,
    hx, hy, zero_smul, zero_smul, sub_self]

private lemma Plane.unique (H : Plane V) (hx : x ∈ V) (hy : y ∈ V) (h : x ≠ y)
    (hw : w ≠ 0) (h₁ : w ⬝ᵥ x = 0) (h₂ : w ⬝ᵥ y = 0)
    (h₃ : n ⬝ᵥ x = 0) (h₄ : n ⬝ᵥ y = 0) : ∃ t : ℝ, n = t • w := by
  have hc := H.cross hx hy h
  obtain ⟨a, ha⟩ := normal hc h₁ h₂
  obtain ⟨b, hb⟩ := normal hc h₃ h₄
  have ha0 : a ≠ 0 := by
    intro e
    exact hw (by simpa [e] using ha)
  exact ⟨b / a, by rw [ha, smul_smul, div_mul_cancel₀ _ ha0, ← hb]⟩

-- The three forms are side normals of one quadrangle in the chosen fiber.
private structure Chart (V : Finset P) where
  H : Plane V
  u : P
  v : P
  hu : u ∈ V
  hv : v ∈ V
  uv : u ≠ v
  w : P
  a : P
  b : P
  nw : w ≠ 0
  wu : w ⬝ᵥ u = 0
  wv : w ⬝ᵥ v = 0
  au : a ⬝ᵥ u = 0
  av : a ⬝ᵥ v ≠ 0
  bu : b ⬝ᵥ u ≠ 0
  bv : b ⬝ᵥ v = 0

namespace Chart

variable (C : Chart V)

private def finitePts := V.filter fun x => C.w ⬝ᵥ x ≠ 0
private def proj (x : P) : A := (C.a ⬝ᵥ x / (C.w ⬝ᵥ x), C.b ⬝ᵥ x / (C.w ⬝ᵥ x))
private def S := C.finitePts.image C.proj
private def lift (a b c : ℝ) := a • C.a + b • C.b - c • C.w

private lemma lift_ne (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : C.lift a b c ≠ 0 := by
  intro e
  rcases h with ha | hb
  · have he := congrArg (fun z => z ⬝ᵥ C.v) e
    simp [lift, sub_dotProduct, add_dotProduct, smul_dotProduct, C.wv, C.bv, C.av, ha] at he
  · have he := congrArg (fun z => z ⬝ᵥ C.u) e
    simp [lift, sub_dotProduct, add_dotProduct, smul_dotProduct, C.wu, C.au, C.bu, hb] at he

private lemma expand (n : P) : ∃ a b c : ℝ, n = C.lift a b c := by
  let a := (n ⬝ᵥ C.v) / (C.a ⬝ᵥ C.v)
  let b := (n ⬝ᵥ C.u) / (C.b ⬝ᵥ C.u)
  obtain ⟨c, hc⟩ := C.H.unique C.hu C.hv C.uv C.nw C.wu C.wv
    (n := a • C.a + b • C.b - n)
    (by simp [sub_dotProduct, add_dotProduct, smul_dotProduct, C.au, b, div_mul_cancel₀ _ C.bu])
    (by simp [sub_dotProduct, add_dotProduct, smul_dotProduct, C.bv, a, div_mul_cancel₀ _ C.av])
  exact ⟨a, b, c, by unfold lift; rw [← hc, sub_sub_cancel]⟩

private lemma affine_iff (hx : C.w ⬝ᵥ x ≠ 0) (a b c : ℝ) :
    a * (C.proj x).1 + b * (C.proj x).2 = c ↔ C.lift a b c ⬝ᵥ x = 0 := by
  simp only [proj, lift, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
    ← mul_div_assoc, ← add_div, div_eq_iff hx, sub_eq_zero]

private lemma inj : Set.InjOn C.proj (C.finitePts : Set P) := by
  intro x hx y hy e
  obtain ⟨hxV, hxw⟩ := mem_filter.mp hx
  obtain ⟨hyV, hyw⟩ := mem_filter.mp hy
  by_contra h
  apply C.H.sep x hxV y hyV h ((C.w ⬝ᵥ x) / (C.w ⬝ᵥ y))
  apply dotProduct_eq
  intro n
  obtain ⟨a,b,c,rfl⟩ := C.expand n
  have ha := (div_eq_div_iff hxw hyw).mp (congrArg Prod.fst e)
  have hb := (div_eq_div_iff hxw hyw).mp (congrArg Prod.snd e)
  rw [dotProduct_comm x, dotProduct_comm (_ • y), dotProduct_smul, smul_eq_mul]
  simp only [lift, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  field_simp
  linear_combination a * ha + b * hb

private lemma count (f : A → Prop) [DecidablePred f] (n : P)
    (e : ∀ y, C.w ⬝ᵥ y ≠ 0 → (f (C.proj y) ↔ n ⬝ᵥ y = 0)) :
    (C.S.filter f).card = ((line V n).filter fun y => C.w ⬝ᵥ y ≠ 0).card := by
  rw [S, filter_image, card_image_of_injOn (C.inj.mono (filter_subset _ _))]
  congr 1
  ext y
  simp only [finitePts, line, mem_filter]
  exact ⟨fun ⟨⟨h,k⟩,l⟩ => ⟨⟨h,(e y k).mp l⟩,k⟩,
    fun ⟨⟨h,l⟩,k⟩ => ⟨⟨h,k⟩,(e y k).mpr l⟩⟩

private lemma cap (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (C.S.filter fun p => a*p.1+b*p.2=c).card ≤ 4 := by
  rw [C.count _ (C.lift a b c) (fun _ hy => C.affine_iff hy a b c)]
  exact (card_filter_le _ _).trans (C.H.cap _ (C.lift_ne a b c h))

-- A side through one pinned point loses exactly that point in the chart.
private lemma triple {u v d : P} (hu : u ∈ V) (wu : C.w ⬝ᵥ u = 0)
    (wv : C.w ⬝ᵥ v = 0) (du : d ⬝ᵥ u = 0) (dv : d ⬝ᵥ v ≠ 0)
    (f : A → ℝ) (hf : ∀ z, f (C.proj z) = d ⬝ᵥ z / (C.w ⬝ᵥ z))
    (hx : x ∈ V) (wx : C.w ⬝ᵥ x ≠ 0)
    (hn : n ≠ 0) (hc : (line V n).card = 4) (nu : n ⬝ᵥ u = 0) (nx : n ⬝ᵥ x = 0) :
    (C.S.filter fun p => f p = f (C.proj x)).card = 3 := by
  let m := d - f (C.proj x) • C.w
  have hm : m ≠ 0 := by
    intro e
    apply dv
    simpa [m, sub_dotProduct, smul_dotProduct, wv] using congrArg (fun z => z ⬝ᵥ v) e
  have test (z : P) (hz : C.w ⬝ᵥ z ≠ 0) :
      f (C.proj z) = f (C.proj x) ↔ m ⬝ᵥ z = 0 := by
    rw [hf z, div_eq_iff hz]
    simp only [m, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero]
  have ux : u ≠ x := by rintro rfl; exact wx wu
  obtain ⟨t, ht⟩ := C.H.unique hu hx ux hm
    (by simp [m, sub_dotProduct, smul_dotProduct, du, wu]) ((test x wx).mp rfl) nu nx
  have ht0 : t ≠ 0 := by rintro rfl; exact hn (by simpa using ht)
  rw [C.count _ n (fun z hz => by
    rw [test z hz, ht, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right ht0])]
  have eq : ((line V n).filter fun y => C.w ⬝ᵥ y ≠ 0) = (line V n).erase u := by
    ext z
    rw [mem_filter, mem_erase]
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨by rintro rfl; exact h wu, hz⟩
    · rintro ⟨h,hz⟩
      refine ⟨hz, fun wz => ?_⟩
      obtain ⟨s,hs⟩ := C.H.unique hu (mem_filter.mp hz).1 h.symm hn nu
        (mem_filter.mp hz).2 wu wz
      exact wx (by rw [hs, smul_dotProduct, nx, smul_zero])
  rw [eq, card_erase_of_mem (show u ∈ line V n from mem_filter.mpr ⟨hu,nu⟩), hc]

private def G := C.S.filter fun p =>
  (C.S.filter fun r => r.1 = p.1).card = 3 ∧ (C.S.filter fun r => r.2 = p.2).card = 3

private def D := (C.G ×ˢ C.G).filter fun (p,r) => p ≠ r ∧ ∃ a b c : ℝ,
  (a ≠ 0 ∨ b ≠ 0) ∧ a*p.1+b*p.2=c ∧ a*r.1+b*r.2=c ∧
  (C.S.filter fun z => a*z.1+b*z.2=c).card = 4

private def extra := ((line V C.w).erase C.u).erase C.v

private def bucket (p : P × P) :=
  ((line V (p.1 ⨯₃ p.2)).erase p.2).image fun y => (C.proj p.1, C.proj y)

private def exceptions := (C.finitePts ×ˢ C.extra).biUnion C.bucket

private lemma cost : C.exceptions.card ≤ 6 * V.card := by
  have he : C.extra.card ≤ 2 := by
    have hu : C.u ∈ line V C.w := mem_filter.mpr ⟨C.hu, C.wu⟩
    have hv : C.v ∈ (line V C.w).erase C.u :=
      mem_erase.mpr ⟨C.uv.symm, mem_filter.mpr ⟨C.hv, C.wv⟩⟩
    rw [extra, card_erase_of_mem hv, card_erase_of_mem hu]
    have := C.H.cap _ C.nw
    omega
  have small : ∀ p ∈ C.finitePts ×ˢ C.extra, (C.bucket p).card ≤ 3 := by
    rintro ⟨x,r⟩ hp
    obtain ⟨hx,hr⟩ := mem_product.mp hp
    obtain ⟨hxV,wx⟩ := mem_filter.mp hx
    obtain ⟨hrV,wr⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hr).2).2
    have ne : x ≠ r := by rintro rfl; exact wx wr
    have hc := C.H.cap _ (C.H.cross hxV hrV ne)
    have hm : r ∈ line V (x ⨯₃ r) :=
      mem_filter.mpr ⟨hrV, by rw [dotProduct_comm, dot_cross_self]⟩
    refine card_image_le.trans ?_
    change ((line V (x ⨯₃ r)).erase r).card ≤ 3
    rw [card_erase_of_mem hm]
    exact Nat.sub_le_sub_right hc 1
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ small).trans ?_)
  rw [smul_eq_mul, card_product]
  calc
    _ ≤ V.card * 2 * 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_filter_le _ _) he)
    _ = _ := by ring

private lemma classify (hx : x ∈ C.finitePts) (hy : y ∈ C.finitePts)
    (gx : C.proj x ∈ C.G) (gy : C.proj y ∈ C.G) (ne : x ≠ y)
    (hn : n ≠ 0) (hc : (line V n).card = 4) (nx : n ⬝ᵥ x = 0) (ny : n ⬝ᵥ y = 0)
    (nu : n ⬝ᵥ C.u ≠ 0) (nv : n ⬝ᵥ C.v ≠ 0) :
    (C.proj x, C.proj y) ∈ C.D ∪ C.exceptions := by
  obtain ⟨hxV,wx⟩ := mem_filter.mp hx
  have wy := (mem_filter.mp hy).2
  rw [mem_union]
  by_cases all : ∀ r ∈ line V n, C.w ⬝ᵥ r ≠ 0
  · left
    obtain ⟨a,b,c,e⟩ := C.expand n
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      exact nu (by simp [e, lift, h.1, h.2, C.wu, smul_dotProduct])
    refine mem_filter.mpr ⟨mem_product.mpr ⟨gx,gy⟩, fun h => ne (C.inj hx hy h),
      a,b,c,hab,(C.affine_iff wx a b c).mpr (e ▸ nx),
      (C.affine_iff wy a b c).mpr (e ▸ ny), ?_⟩
    rw [C.count _ (C.lift a b c) (fun _ hz => C.affine_iff hz a b c),
      ← e, filter_true_of_mem all, hc]
  · right
    push Not at all
    obtain ⟨r,hr,wr⟩ := all
    obtain ⟨hrV,nr⟩ := mem_filter.mp hr
    have er : r ∈ C.extra := mem_erase.mpr ⟨fun h => nv (h ▸ nr),
      mem_erase.mpr ⟨fun h => nu (h ▸ nr), mem_filter.mpr ⟨hrV,wr⟩⟩⟩
    have hxr : x ≠ r := by rintro rfl; exact wx wr
    obtain ⟨t,ht⟩ := C.H.unique hxV hrV hxr hn nx nr (n := x ⨯₃ r)
      (by rw [dotProduct_comm, dot_self_cross]) (by rw [dotProduct_comm, dot_cross_self])
    refine mem_biUnion.mpr ⟨(x,r),mem_product.mpr ⟨hx,er⟩,mem_image.mpr ⟨y,?_,rfl⟩⟩
    refine mem_erase.mpr ⟨fun h => wy (h.symm ▸ wr), mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩⟩
    change (x ⨯₃ r) ⬝ᵥ y = 0
    rw [ht, smul_dotProduct, ny, smul_zero]

end Chart

private structure Sides (q : Fin 4 → V) where
  inj : Function.Injective q
  s : Fin 4 → Fin 4 → P
  side : ∀ i j, i < j → s i j ≠ 0 ∧ (line V (s i j)).card = 4 ∧
    s i j ⬝ᵥ (q i : P) = 0 ∧ s i j ⬝ᵥ (q j : P) = 0
  diff : ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) → ∀ t : ℝ, s i j ≠ t • s k l

namespace Sides

variable {q : Fin 4 → V} (T : Sides q)

include T in
private lemma distinct {i j : Fin 4} (h : i ≠ j) : (q i : P) ≠ (q j : P) :=
  fun e => h (T.inj (Subtype.ext e))

private lemma avoid (H : Plane V) (i j k l : Fin 4) (ij : i < j) (kl : k < l)
    (ne : (i,j) ≠ (k,l)) (hk : T.s i j ⬝ᵥ (q k : P) = 0)
    (hl : T.s i j ⬝ᵥ (q l : P) = 0) : False := by
  obtain ⟨hn,_,h₁,h₂⟩ := T.side k l kl
  obtain ⟨t,ht⟩ := H.unique (q k).2 (q l).2 (T.distinct kl.ne) hn h₁ h₂ hk hl
  exact T.diff i j k l ij kl ne t ht

private def chart (H : Plane V) : Chart V where
  H := H
  u := q 0
  v := q 1
  hu := (q 0).2
  hv := (q 1).2
  uv := T.distinct (by decide)
  w := T.s 0 1
  a := T.s 0 2
  b := T.s 1 2
  nw := (T.side 0 1 (by decide)).1
  wu := (T.side 0 1 (by decide)).2.2.1
  wv := (T.side 0 1 (by decide)).2.2.2
  au := (T.side 0 2 (by decide)).2.2.1
  av := T.avoid H 0 2 0 1 (by decide) (by decide) (by decide) (T.side 0 2 (by decide)).2.2.1
  bu := fun h => T.avoid H 1 2 0 1 (by decide) (by decide) (by decide) h
    (T.side 1 2 (by decide)).2.2.1
  bv := (T.side 1 2 (by decide)).2.2.1

variable (C : Chart V) (h₀ : (q 0 : P) = C.u) (h₁ : (q 1 : P) = C.v)

include T h₀ h₁ in
private lemma vertex (i : Fin 4) (hi : 1 < i) :
    (q i : P) ∈ C.finitePts ∧ C.proj (q i) ∈ C.G := by
  obtain ⟨n₀,c₀,u₀,x₀⟩ := T.side 0 i (by omega)
  obtain ⟨n₁,c₁,v₁,x₁⟩ := T.side 1 i hi
  obtain ⟨_,_,u,v⟩ := T.side 0 1 (by decide)
  rw [h₀] at u u₀
  rw [h₁] at v v₁
  obtain ⟨t,ht⟩ := C.H.unique C.hu C.hv C.uv C.nw C.wu C.wv u v
  have wx : C.w ⬝ᵥ (q i : P) ≠ 0 := by
    intro h
    apply T.avoid C.H 0 1 0 i (by decide) (by omega) (by simp; omega)
      (T.side 0 1 (by decide)).2.2.1
    rw [ht, smul_dotProduct, h, smul_zero]
  have hx : (q i : P) ∈ C.finitePts := mem_filter.mpr ⟨(q i).2, wx⟩
  exact ⟨hx,mem_filter.mpr ⟨mem_image_of_mem C.proj hx,
    C.triple C.hu C.wu C.wv C.au C.av Prod.fst (fun _ => rfl) (q i).2 wx n₀ c₀ u₀ x₀,
    C.triple C.hv C.wv C.wu C.bv C.bu Prod.snd (fun _ => rfl) (q i).2 wx n₁ c₁ v₁ x₁⟩⟩

include T h₀ h₁ in
private lemma pair_mem :
    (C.proj (q 2), C.proj (q 3)) ∈ C.D ∪ C.exceptions := by
  obtain ⟨hx,gx⟩ := T.vertex C h₀ h₁ 2 (by decide)
  obtain ⟨hy,gy⟩ := T.vertex C h₀ h₁ 3 (by decide)
  obtain ⟨hn,hc,nx,ny⟩ := T.side 2 3 (by decide)
  apply C.classify hx hy gx gy (T.distinct (by decide)) hn hc nx ny
  · rw [← h₀]
    exact fun h => T.avoid C.H 2 3 0 2 (by decide) (by decide) (by decide) h nx
  · rw [← h₁]
    exact fun h => T.avoid C.H 2 3 1 2 (by decide) (by decide) (by decide) h nx

end Sides

private lemma fiber_bound (C : Chart V) (F : Finset (Fin 4 → V))
    (ok : ∀ q ∈ F, Nonempty (Sides q))
    (pin : ∀ q ∈ F, (q 0 : P) = C.u ∧ (q 1 : P) = C.v) :
    F.card ≤ C.D.card + 6 * V.card := by
  have finite (q) (hq : q ∈ F) (i : Fin 4) (hi : 1 < i) : (q i : P) ∈ C.finitePts := by
    obtain ⟨T⟩ := ok q hq
    exact (T.vertex C (pin q hq).1 (pin q hq).2 i hi).1
  refine le_trans (b := (C.D ∪ C.exceptions).card) ?_
    ((card_union_le _ _).trans (Nat.add_le_add_left C.cost _))
  apply card_le_card_of_injOn (fun q : Fin 4 → V => (C.proj (q 2), C.proj (q 3)))
  · intro q hq
    obtain ⟨T⟩ := ok q hq
    exact T.pair_mem C (pin q hq).1 (pin q hq).2
  · intro q hq r hr e
    funext i
    apply Subtype.ext
    fin_cases i
    · exact (pin q hq).1.trans (pin r hr).1.symm
    · exact (pin q hq).2.trans (pin r hr).2.symm
    · exact C.inj (finite q hq 2 (by decide)) (finite r hr 2 (by decide)) (congrArg Prod.fst e)
    · exact C.inj (finite q hq 3 (by decide)) (finite r hr 3 (by decide)) (congrArg Prod.snd e)

-- Maximize over occupied fibers, so the maximizer supplies a coordinate frame.
private lemma pin_side (Q : Finset (Fin 4 → V)) (h : Q.Nonempty) :
    ∃ q ∈ Q, ∃ F ⊆ Q, (∀ r ∈ F, (r 0 : P) = q 0 ∧ (r 1 : P) = q 1) ∧
      Q.card ≤ V.card ^ 2 * F.card := by
  let f : (Fin 4 → V) → P × P := fun q => (q 0,q 1)
  let fiber (p : P × P) := Q.filter fun q => f q = p
  obtain ⟨p,hp,hmax⟩ := exists_max_image (Q.image f) (fun p => (fiber p).card) (h.image f)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  refine ⟨q,hq,fiber (f q),filter_subset _ _,?_,?_⟩
  · intro r hr
    exact Prod.mk.inj (mem_filter.mp hr).2
  · have sub : Q.image f ⊆ V ×ˢ V := by
      intro z hz
      obtain ⟨r,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨(r 0).2,(r 1).2⟩
    have le := card_le_card sub
    rw [card_product, ← sq] at le
    rw [mul_comm]
    exact (Q.card_le_mul_card_image (f := f) _ hmax).trans (Nat.mul_le_mul_left _ le)

end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1.H1 := by
  intro V inc nz sep cap Q good
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · exact ⟨∅, by simp, by simp, by simp⟩
  have H : Plane V := ⟨nz, sep, by simpa only [line, dot3, inc] using cap⟩
  have ok : ∀ q ∈ Q, Nonempty (Sides q) := by
    intro q hq
    obtain ⟨inj,s,hs,hd⟩ := good q hq
    exact ⟨⟨inj,s,by simpa only [line, dot3, inc] using hs,hd⟩⟩
  obtain ⟨q,hq,F,sub,pin,bound⟩ := pin_side Q hQ
  obtain ⟨T⟩ := ok q hq
  let C := T.chart H
  refine ⟨C.S, card_image_le.trans (card_filter_le _ _), C.cap, ?_⟩
  exact bound.trans (Nat.mul_le_mul_left _ (fiber_bound C F (fun r hr => ok r (sub hr)) pin))
