import OMAStatements.S_mo_40326

open OMA.S_mo_40326

namespace OMA.P_mo_40326

variable {G X H : Type} [Group G] [MulAction G X] [Group H] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace H]

lemma c_one (C : Cocycle G X H) {i : X} {x : X} (hx : x ∈ C.U i) : C.c i i 1 x = 1 := by
  have h := C.comp i i i 1 1 x hx (by simpa using hx) (by simpa using hx)
  simp only [one_smul, mul_one] at h
  exact mul_eq_right.mp h

lemma c_inv (C : Cocycle G X H) {i j x : X} (hi : x ∈ C.U i) (hj : x ∈ C.U j) :
    (C.c i j 1 x)⁻¹ = C.c j i 1 x := by
  have h := C.comp i j i 1 1 x hi (by simpa using hj) (by simpa using hi)
  simp only [one_smul, mul_one] at h
  rw [c_one C hi] at h
  exact (eq_inv_of_mul_eq_one_left h).symm

lemma key (C : Cocycle G X H) {i j y : X} {g : G} (hy : y ∈ C.U i) (hgy : g • y ∈ C.U j) :
    (C.c j (g • y) 1 (g • y))⁻¹ * C.c y (g • y) g y * C.c i y 1 y = C.c i j g y := by
  have h1 := C.comp i y (g • y) 1 g y hy (by simpa using C.mem y) (by simpa using C.mem (g • y))
  simp only [one_smul, mul_one] at h1
  have h2 := C.comp i (g • y) j g 1 y hy (C.mem _) (by simpa using hgy)
  simp only [one_mul] at h2
  rw [mul_assoc, h1, c_inv C hgy (C.mem _), h2]

lemma a_one (B : Bundle G X H) (x : X) : B.a 1 x = 1 := by
  have h := B.act 1 1 x
  simp only [one_smul, mul_one] at h
  exact mul_eq_right.mp h

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G X]

def mk (C : Cocycle G X H) : Bundle G X H where
  toCover := C.toCover
  a g x := C.c x (g • x) g x
  act h g x := by
    simp only [mul_smul]
    exact C.comp x (g • x) (h • g • x) g h x (C.mem x) (C.mem _) (C.mem _)
  f i y := C.c i y 1 y
  smooth i j := (C.cont i j).congr (fun p hp => key C hp.1 hp.2)

lemma part1 (C : Cocycle G X H) : gauge (coords (mk C)) C := by
  refine ⟨fun i j x => C.c i j 1 x, fun i j => ?_, ?_⟩
  · exact (C.cont i j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hx.1, by simpa using hx.2⟩)
  · intro i j k l g x hi hj hk hl
    change C.c k l 1 (g • x) * ((C.c k (g • x) 1 (g • x))⁻¹ * C.c x (g • x) g x * C.c i x 1 x)
      = C.c j l g x * C.c i j 1 x
    rw [key C hi hk]
    have e1 := C.comp i k l g 1 x hi hk (by simpa using hl)
    have e2 := C.comp i j l 1 g x hi (by simpa using hj) (by simpa using hl)
    simp only [one_smul, one_mul, mul_one] at e1 e2
    rw [e1, e2]

lemma part2 (B D : Bundle G X H) : gauge (coords B) (coords D) ↔ iso B D := by
  constructor
  · rintro ⟨b, hb, hrel⟩
    refine ⟨fun x => D.f x x * b x x x * (B.f x x)⁻¹, fun g x => ?_, fun i j => ?_⟩
    · have h := hrel x x (g • x) (g • x) g x (B.mem x) (D.mem x) (B.mem _) (D.mem _)
      change b (g • x) (g • x) (g • x) * ((B.f (g • x) (g • x))⁻¹ * B.a g x * B.f x x)
        = ((D.f (g • x) (g • x))⁻¹ * D.a g x * D.f x x) * b x x x at h
      have h' := congrArg (fun z => D.f (g • x) (g • x) * z * (B.f x x)⁻¹) h
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h'
      simp only [mul_assoc]
      exact h'
    · refine (hb i j).congr (fun x hx => ?_)
      have h := hrel i j x x 1 x hx.1 hx.2 (by show 1 • x ∈ B.U x; simpa using B.mem x)
        (by show 1 • x ∈ D.U x; simpa using D.mem x)
      change b x x (1 • x) * ((B.f x (1 • x))⁻¹ * B.a 1 x * B.f i x)
        = ((D.f x (1 • x))⁻¹ * D.a 1 x * D.f j x) * b i j x at h
      simp only [one_smul, a_one, mul_one] at h
      have h' := congrArg (fun z => (D.f j x)⁻¹ * D.f x x * z) h
      simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] at h'
      simp only [mul_assoc]
      exact h'
  · rintro ⟨t, ht, hc⟩
    refine ⟨fun i j x => (D.f j x)⁻¹ * t x * B.f i x, hc, ?_⟩
    intro i j k l g x _ _ _ _
    change (D.f l (g • x))⁻¹ * t (g • x) * B.f k (g • x)
        * ((B.f k (g • x))⁻¹ * B.a g x * B.f i x)
      = ((D.f l (g • x))⁻¹ * D.a g x * D.f j x) * ((D.f j x)⁻¹ * t x * B.f i x)
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc (t _), ht, mul_assoc]

end OMA.P_mo_40326

theorem OMA.solution : type_of% @OMA.S_mo_40326.main := by
  intro G X H _ _ _ _ _ _ _ _ _
  exact ⟨fun C => ⟨OMA.P_mo_40326.mk C, OMA.P_mo_40326.part1 C⟩,
    fun B D => OMA.P_mo_40326.part2 B D⟩
