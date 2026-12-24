import OMAStatements.S_mo_116969
import Mathlib

namespace OMA_H_S
open OMA.S_mo_116969
variable {F : Type} [Field F]

lemma adjker (a b c d : F) (h : a + d + (a*d-b*c) = 0) (y : F × F)
    (hy : diff a b c d y = 0) : diff d (-b) (-c) a y = 0 := by
  obtain ⟨u, v⟩ := y
  simp only [diff, Prod.mk_eq_zero] at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  by_cases hd : a*d-b*c = 0
  · have : d = -a := by linear_combination h - hd
    subst this
    constructor
    · linear_combination -h1
    · linear_combination -h2
  · have hu : (a*d-b*c)*u = 0 := by linear_combination d*h1 - b*h2
    have hv : (a*d-b*c)*v = 0 := by linear_combination a*h2 - c*h1
    have hu' := (mul_eq_zero.1 hu).resolve_left hd
    have hv' := (mul_eq_zero.1 hv).resolve_left hd
    subst hu' hv'
    simp

lemma adjw (a b c d : F) (z y : F × F) :
    weil (diff a b c d z) y = weil z (diff d (-b) (-c) a y) := by
  simp only [weil, diff]; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_116969.main := by
  intro F _ a b c d hdet
  open OMA.S_mo_116969 OMA_H_S in
  have h : a + d + (a*d-b*c) = 0 := by linear_combination hdet
  open OMA.S_mo_116969 OMA_H_S in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨p, q⟩ := x
      by_cases hd : a*d-b*c = 0
      · have had : d = -a := by linear_combination h - hd
        subst had
        have hn : a*a + b*c = 0 := by linear_combination -hd
        by_cases hb : b = 0
        · have ha : a = 0 := by
            subst hb
            have : a*a = 0 := by simpa using hn
            simpa using this
          by_cases hc : c = 0
          · subst ha hb hc
            have h1 := hx (1,0) (by simp [OMA.S_mo_116969.diff])
            have h2 := hx (0,1) (by simp [OMA.S_mo_116969.diff])
            simp [OMA.S_mo_116969.weil] at h1 h2
            exact ⟨0, by simp [OMA.S_mo_116969.diff, h1, h2]⟩
          · have h1 := hx (a,c) (by
              simp only [OMA.S_mo_116969.diff, Prod.mk_eq_zero]
              exact ⟨by linear_combination hn, by ring⟩)
            simp only [OMA.S_mo_116969.weil] at h1
            subst ha
            have hp : p = 0 := by
              have : p * c = 0 := by simpa using h1
              exact (mul_eq_zero.1 this).resolve_right hc
            refine ⟨(q/c, 0), ?_⟩
            simp only [OMA.S_mo_116969.diff, Prod.mk.injEq]
            constructor
            · simp [hp]
            · field_simp
              ring
        · have h1 := hx (b,-a) (by
            simp only [OMA.S_mo_116969.diff, Prod.mk_eq_zero]
            exact ⟨by ring, by linear_combination hn⟩)
          simp only [OMA.S_mo_116969.weil] at h1
          refine ⟨(0, p/b), ?_⟩
          simp only [OMA.S_mo_116969.diff, Prod.mk.injEq]
          constructor
          · field_simp
            ring
          · field_simp
            linear_combination h1
      · refine ⟨((d*p - b*q)/(a*d-b*c), (a*q - c*p)/(a*d-b*c)), ?_⟩
        simp only [OMA.S_mo_116969.diff, Prod.mk.injEq]
        constructor
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]; ring
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]; ring
    · rintro ⟨z, rfl⟩ y hy
      rw [OMA_H_S.adjw, OMA_H_S.adjker a b c d h y hy]
      simp [OMA.S_mo_116969.weil]
  · intro y
    constructor
    · intro hy
      have h0 : OMA.S_mo_116969.diff d (-b) (-c) a y = 0 := by
        have h1 := hy (1,0)
        have h2 := hy (0,1)
        rw [OMA_H_S.adjw] at h1 h2
        simp [OMA.S_mo_116969.weil] at h1 h2
        exact Prod.ext h2 h1
      have := OMA_H_S.adjker d (-b) (-c) a (by linear_combination h) y h0
      simpa using this
    · intro hy z
      rw [OMA_H_S.adjw, OMA_H_S.adjker a b c d h y hy]
      simp [OMA.S_mo_116969.weil]
  · intro S
    have : OMA.S_mo_116969.sameDegreeOrth S = Set.univ := by
      ext; simp [OMA.S_mo_116969.sameDegreeOrth]
    rw [this]
    exact eq_comm
  · intro hc
    have h1 : ((1,0) : F × F) ∈ OMA.S_mo_116969.sameDegreeOrth
        (Set.range (OMA.S_mo_116969.diff (0:F) 0 0 0)) := by
      simp [OMA.S_mo_116969.sameDegreeOrth]
    rw [hc] at h1
    obtain ⟨z, hz⟩ := h1
    simp [OMA.S_mo_116969.diff, Prod.ext_iff] at hz
