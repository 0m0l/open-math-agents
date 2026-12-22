import OMAStatements.S_mo_94090
import Mathlib

-- Problem: mo-94090
-- Upstream: https://mathoverflow.net/questions/94090
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_94090

namespace OMA.Aux_mo_94090

def bits (S : NumSemigroup8) := (List.range 8).map S.mem

lemma extendBits (S T : NumSemigroup8) (h : bits S = bits T) :
    ∀ n, S.mem n = T.mem n := by
  intro n
  by_cases hn : n < 8
  · exact List.map_inj_left.mp h n (List.mem_range.mpr hn)
  · rw [S.conductor n (by omega), T.conductor n (by omega)]

lemma patterns : ∀ a b c d e f g : Bool,
    (a = true → b = true) →
    (b = true → d = true) →
    (b = true → d = true → f = true) →
    (c = true → f = true) →
    (c = true → d = true → g = true) →
    [true,a,b,c,d,e,f,g].countP (fun x => !x) = 4 →
    [true,a,b,c].countP id = 2 →
    [true,a,b,c,d,e,f,g] = bits semigroup378 ∨
    [true,a,b,c,d,e,f,g] = bits semigroup35 ∨
    [true,a,b,c,d,e,f,g] = bits semigroup29 := by
  decide +kernel

lemma classify (S : NumSemigroup8) (hg : gapCount8 S = 4) (hh : h0ThreeP S = 2) :
    bits S = bits semigroup378 ∨ bits S = bits semigroup35 ∨ bits S = bits semigroup29 := by
  have h := patterns (S.mem 1) (S.mem 2) (S.mem 3) (S.mem 4) (S.mem 5) (S.mem 6) (S.mem 7)
    (fun p => S.add_mem 1 1 p p) (fun p => S.add_mem 2 2 p p)
    (S.add_mem 2 4) (fun p => S.add_mem 3 3 p p) (S.add_mem 3 4)
  have hz := S.zero_mem
  rw [← hz] at h
  apply h
  · change ((List.range 8).map S.mem).countP (fun x => !x) = 4
    rw [List.countP_map]
    exact hg
  · change ((List.range 4).map S.mem).countP id = 2
    rw [List.countP_map]
    exact hh

lemma cancelUnit {R : Type} [CommRing R] {a b x y : R} (h : a * b = 1)
    (he : a * x = a * y) : x = y := by
  calc
    x = a * b * x := by rw [h, one_mul]
    _ = a * b * y := by linear_combination b * he
    _ = y := by rw [h, one_mul]

end OMA.Aux_mo_94090

open OMA.Aux_mo_94090

theorem OMA.solution : type_of% @OMA.S_mo_94090.main := by
  refine ⟨?_, ⟨rfl, ?_, ?_⟩, ⟨?_, rfl, rfl, rfl⟩, ?_⟩
  · intro g _ P
    have := P.riemann_hurwitz
    unfold hurwitzDim branchCount
    omega
  · intro t ht
    refine ⟨⟨12 - 2*t, t, by omega⟩, rfl, ?_⟩
    change 12 - 2*t + t - 3 = 9 - t
    omega
  · intro P hp
    have := P.riemann_hurwitz
    unfold hurwitzDim branchCount moduliDim
    omega
  · intro S hg
    constructor
    · intro hh
      rcases classify S hg hh with h | h | h
      · exact Or.inl (extendBits _ _ h)
      · exact Or.inr (Or.inl (extendBits _ _ h))
      · exact Or.inr (Or.inr (extendBits _ _ h))
    · rintro (h | h | h) <;> unfold h0ThreeP <;> rw [funext h] <;> rfl
  · rintro R _ ⟨u, hu⟩ ⟨v, hv⟩ a b c
    constructor
    · rintro ⟨r, hr⟩
      have hc : c = -r^3 := by linear_combination hr 0
      have ha : a = -3*r := by
        apply cancelUnit hu
        linear_combination hr 1 + hr (-1) - 2 * hc
      have hb : b = 3*r^2 := by
        apply cancelUnit hu
        linear_combination hr 1 - hr (-1)
      rw [ha, hb, hc]
      constructor <;> ring
    · rintro ⟨h, k⟩
      let r := -(a*v)
      have ha : a = -3*r := by
        dsimp [r]
        linear_combination -a * hv
      have hb : b = 3*r^2 := by
        apply cancelUnit hv
        rw [ha] at h
        linear_combination -h
      have hc : c = -r^3 := by
        have hv' : (27 : R) * v^3 = 1 := by
          linear_combination (9*v^2 + 3*v + 1) * hv
        apply cancelUnit hv'
        rw [ha] at k
        linear_combination -k
      refine ⟨r, fun x => ?_⟩
      rw [ha, hb, hc]
      ring
