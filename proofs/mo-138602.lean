import OMAStatements.S_mo_138602
import Mathlib

namespace OMA_H_C
open OMA.S_mo_138602.MO138602 Filter Topology AlgebraicGeometry
variable {X G : Type} [TopologicalSpace X] [Group G]

theorem diag (D : Data X G) (i x : X) (h : x ∈ D.U i) :
    D.c i i x = 1 := by
  have e := D.coc i i i x h h h
  exact mul_left_cancel (e.trans (mul_one _).symm)

def condition (D : Data X G) (x : X) (s : X → G) :=
  ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x

theorem chart (D : Data X G) (i x : X) (h : x ∈ D.U i) (s : X → G) :
    condition D x s ↔ ∀ᶠ y in 𝓝 x, D.c i y y * s y = D.c i x x * s x := by
  have e : ∀ᶠ y in 𝓝 x, D.c i y y * s y = D.c i x x * (D.c x y y * s y) := by
    filter_upwards [(D.opened i).mem_nhds h, (D.opened x).mem_nhds (D.center x),
      D.lc i x x h (D.center x)] with y hi hx hc
    rw [← mul_assoc, ← hc, D.coc i x y y hi hx (D.center y)]
  constructor
  · intro hs
    filter_upwards [hs,e] with y hy he
    rw [he,hy]
  · intro hs
    filter_upwards [hs,e] with y hy he
    exact mul_left_cancel (he.symm.trans hy)

theorem value (P : Bundle X G) (x : X) (g : G) :
    ∃ s, P.sec x s ∧ s x = g := by
  obtain ⟨s, hs⟩ := P.exists_sec x
  exact ⟨_, P.translate x s hs ((s x)⁻¹ * g), by simp⟩

theorem compareSec (P : Bundle X G) {x : X} {u : X → G} (hu : P.sec x u) (s : X → G) :
    P.sec x s ↔ ∀ᶠ y in 𝓝 x, (u y)⁻¹ * s y = (u x)⁻¹ * s x := by
  have ht := P.translate x u hu ((u x)⁻¹ * s x)
  have hv : u x * ((u x)⁻¹ * s x) = s x := by simp
  constructor
  · intro hs
    filter_upwards [P.unique x _ _ ht hs hv] with y hy
    change u y * ((u x)⁻¹ * s x) = s y at hy
    rw [← hy]
    simp
  · intro hs
    apply P.congr_sec x _ _ ht
    filter_upwards [hs] with y hy
    change u y * ((u x)⁻¹ * s x) = s y
    rw [← hy]
    simp

theorem realize (D : Data X G) : ∃ P, Glues D P := by
  refine ⟨⟨condition D, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · intro x
    refine ⟨fun y => (D.c x y y)⁻¹, ?_⟩
    exact Eventually.of_forall (fun y => by simp [diag D x x (D.center x)])
  · intro x s hs
    have he : ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x := hs
    filter_upwards [eventually_eventually_nhds.2 he, he, (D.opened x).mem_nhds (D.center x)] with y hy hv hm
    apply (chart D x y hm s).2
    simpa only [hv] using hy
  · intro x s t hs h
    have he : ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x := hs
    filter_upwards [he,h] with y hy hh
    change D.c x y y * t y = t x
    rw [← hh, ← h.self_of_nhds,hy]
  · intro x s hs g
    have he : ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x := hs
    filter_upwards [he] with y hy
    change D.c x y y * (s y * g) = s x * g
    rw [← mul_assoc,hy]
  · intro x s t hs ht h
    have he : ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x := hs
    have hf : ∀ᶠ y in 𝓝 x, D.c x y y * t y = t x := ht
    filter_upwards [he,hf] with y hy hz
    exact mul_left_cancel (hy.trans (h.trans hz.symm))

theorem present (P : Bundle X G) : ∃ D, Glues D P := by
  classical
  choose u hu hv using fun x => value P x 1
  let D : Data X G :=
    { U := fun i => {x | P.sec x (u i)}
      opened := fun i => isOpen_iff_mem_nhds.2 (fun x hx => P.local_sec x (u i) hx)
      center := hu
      c := fun i j x => (u i x)⁻¹ * u j x
      lc := fun i j x hi hj => (compareSec P hi (u j)).1 hj
      coc := fun i j k x _ _ _ => by simp [mul_assoc] }
  refine ⟨D, fun x s => ?_⟩
  simpa only [D, hv, mul_one, inv_one, one_mul] using compareSec P (hu x) s

theorem arrows (D E : Data X G) (P Q : Bundle X G) (hP : Glues D P) (hQ : Glues E Q)
    (a : X → G) : Gauge D E a ↔ Arrow P Q a := by
  have he (i j x : X) (hi : x ∈ D.U i) (s : X → G) :
      ∀ᶠ y in 𝓝 x, E.c j y y * (a y * s y) =
        (E.c j y y * a y * D.c y i y) * (D.c i y y * s y) := by
    filter_upwards [(D.opened i).mem_nhds hi] with y hy
    have hc := D.coc y i y y (D.center y) hy (D.center y)
    rw [diag D y y (D.center y)] at hc
    simp only [mul_assoc, ← mul_assoc (D.c y i y), hc, one_mul]
  have hx (i j x : X) (hi : x ∈ D.U i) (s : X → G) :
      E.c j x x * (a x * s x) =
        (E.c j x x * a x * D.c x i x) * (D.c i x x * s x) :=
    (he i j x hi s).self_of_nhds
  constructor
  · intro h x s
    rw [hP, hQ]
    change condition D x s ↔ condition E x (fun y => a y * s y)
    rw [chart D x x (D.center x), chart E x x (E.center x)]
    constructor
    · intro hs
      filter_upwards [hs, h x x x (D.center x) (E.center x), he x x x (D.center x) s] with y hy hg hh
      change E.c x y y * (a y * s y) = E.c x x x * (a x * s x)
      rw [hh, hg, hy, ← hx x x x (D.center x) s]
    · intro hs
      filter_upwards [hs, h x x x (D.center x) (E.center x), he x x x (D.center x) s] with y hy hg hh
      change E.c x y y * (a y * s y) = E.c x x x * (a x * s x) at hy
      rw [hh, hg, hx x x x (D.center x) s] at hy
      exact mul_left_cancel hy
  · intro h i j x hi hj
    let s : X → G := fun y => (D.c i y y)⁻¹
    have hs : P.sec x s := (hP x s).2 ((chart D i x hi s).2 (Eventually.of_forall (by intro y; simp [s])))
    have ht := (chart E j x hj _).1 ((hQ x _).1 ((h x s).1 hs))
    filter_upwards [ht, he i j x hi s] with y hy hh
    change E.c j y y * (a y * s y) = E.c j x x * (a x * s x) at hy
    rw [hh, hx i j x hi s] at hy
    simpa [s] using hy

theorem presentation : Presentation X G := by
  refine ⟨realize, present, arrows, ?_, ?_⟩
  · intro Y _ f D P Q hP hQ x t
    constructor
    · intro ht
      obtain ⟨s, hs, hv⟩ := value P (f x) (t x)
      refine ⟨s, hs, Q.unique x _ _ ht ?_ hv.symm⟩
      exact (hQ x _).2 ((f.continuous.tendsto x).eventually ((hP (f x) s).1 hs))
    · rintro ⟨s, hs, ht⟩
      apply Q.congr_sec x _ _ _ ht.symm
      exact (hQ x _).2 ((f.continuous.tendsto x).eventually ((hP (f x) s).1 hs))
  · intro Y _ f D E a h i j x hi hj
    exact (f.continuous.tendsto x).eventually (h (f i) (f j) (f x) hi hj)

theorem oneClass (z : X) (hz : ∀ x : X, 𝓝 z ≤ 𝓝 x) : OneClass X G := by
  classical
  let D : Data X G := ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => Set.mem_univ _,
    fun _ _ _ => 1, fun _ _ _ _ _ => Eventually.of_forall (fun _ => rfl),
    fun _ _ _ _ _ _ _ => one_mul _⟩
  obtain ⟨T, hT⟩ := realize D
  have htl (x : X) (s : X → G) : T.sec x s ↔ ∀ᶠ y in 𝓝 x, s y = s x := by
    simpa [D] using hT x s
  refine ⟨T, htl, ?_, ?_⟩
  · intro P
    choose u hu hv using fun x => value P x (1 : G)
    let v : X → X → G := fun x y => u x y * (u x z)⁻¹
    have hs (x : X) : P.sec x (v x) := P.translate x _ (hu x) _
    have hzv (x y : X) (h : P.sec y (v x)) : v x y = v y y := by
      have hh := (compareSec P (hs y) (v x)).1 h
      have hh' : ∀ᶠ w in 𝓝 z, (v y w)⁻¹ * v x w = (v y y)⁻¹ * v x y := hz y hh
      have e := hh'.self_of_nhds
      have eg : (v y y)⁻¹ * v x y = 1 := by
        rw [← e]
        simp [v]
      calc
        v x y = v y y * ((v y y)⁻¹ * v x y) := by simp
        _ = v y y := by rw [eg, mul_one]
    let a : X → G := fun x => v x x
    have ha (x : X) : a =ᶠ[𝓝 x] v x := by
      filter_upwards [P.local_sec x _ (hs x)] with y hy
      exact (hzv x y hy).symm
    refine ⟨a, fun x s => ?_⟩
    rw [htl, compareSec P (hs x)]
    have e : ∀ᶠ y in 𝓝 x, (v x y)⁻¹ * (a y * s y) = s y := by
      filter_upwards [ha x] with y hy
      rw [hy]
      simp
    have ex := e.self_of_nhds
    rw [ex]
    exact eventually_congr (e.mono (fun y hy => by rw [hy]))
  · intro a
    constructor
    · intro h
      have hc (x : X) : ∀ᶠ y in 𝓝 x, a y = a x := by
        simpa using (htl x _).1 ((h x (fun _ => 1)).1 ((htl x _).2 (Eventually.of_forall (fun _ => rfl))))
      refine ⟨a z, ?_, ?_⟩
      · funext x
        have hh : ∀ᶠ y in 𝓝 z, a y = a x := hz x (hc x)
        exact hh.self_of_nhds.symm
      · intro g hg
        exact (congrFun hg z).symm
    · rintro ⟨g, rfl, _⟩ x s
      rw [htl, htl]
      exact eventually_congr (Eventually.of_forall (fun y => (mul_left_cancel_iff (a := g)).symm))

end OMA_H_C

open AlgebraicGeometry Topology in
theorem OMA.solution : type_of% @OMA.S_mo_138602.main := by
  intro p hp G _ _
  refine ⟨fun _ _ => OMA_H_C.presentation, ?_⟩
  change OMA.S_mo_138602.MO138602.OneClass (PrimeSpectrum (LaurentPolynomial (PadicInt p))) G
  exact OMA_H_C.oneClass (genericPoint _) genericPoint_specializes
