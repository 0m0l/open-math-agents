import OMAStatements.S_mo_385734
import Mathlib.Tactic

open OMA.S_mo_385734

namespace OMA.P_mo_385734

lemma notIntegral : ¬ integralAt (3, 1) := by
  rintro ⟨⟨a, b⟩, ⟨p, q⟩, h, hb⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change 532224 * p + 2 * 375040 * q = 114 * a + 2 * 80 * b at h₁
  change 532224 * q + 375040 * p = 114 * b + 80 * a at h₂
  have hd : (7 : Int) ∣ p - 3 * q := by
    refine ⟨2 * (84700 * p + 120940 * q - 18 * a - 26 * b) - (p - 3 * q), ?_⟩
    omega
  exact hb (Int.emod_eq_zero_of_dvd hd)

lemma integralBar : integralAt (bar (3, 1)) := by
  refine ⟨(532224, -375040), (114, -80), ?_, ?_⟩ <;>
    decide

lemma matrixLift (n : Int) (A : Mat) (h : gammaOne (n * n) A) :
    ∃ Q, principal n Q ∧ diagLeft n A = diagRight n Q := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  refine ⟨(1 + n * (n * a), n * b, n * c, 1 + n * (n * d)), ⟨n * a, b, c, n * d, rfl⟩, ?_⟩
  simp [diagLeft, diagRight, mul_assoc]

end OMA.P_mo_385734

open OMA.P_mo_385734

theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  intro Curve overQ genus maps leg isog weak compact X₁ cover comp extend modular ribet preserve
  have ht : valid (3, 1) := by
    unfold valid
    decide
  have hu : valid (bar (3, 1)) := by
    unfold valid
    decide
  have hfirst : ∃ x, x ∈ branch (3, 1) ∧ x ∉ branch (bar (3, 1)) :=
    ⟨some (3, 1), by decide, by decide⟩
  have hsecond : ∃ x, x ∈ branch (bar (3, 1)) ∧ x ∉ branch (3, 1) :=
    ⟨some (3, -1), by decide, by decide⟩
  let b : List (Option R) := [none, some (0, 0), some (1, 0), some (3, 1), some (3, -1)]
  have hnodup : b.Nodup := by decide
  have hunion : ∀ x, x ∈ b ↔ x ∈ branch (3, 1) ∨ x ∈ branch (bar (3, 1)) := by
    intro x
    simp only [b, branch, bar, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  obtain ⟨X, hQ, hmap, hgen⟩ := cover (3, 1) ht hu hfirst hsecond b hnodup hunion
  change 2 * genus X - 2 = 4 * (-2) + (5 : Int) * 2 at hgen
  have hg : genus X = 2 := by omega
  refine ⟨X, hQ, hg, ?_⟩
  intro G hG hw
  obtain ⟨n, hn, hprincipal⟩ := hG
  have hm : 0 < n * n := Int.mul_pos hn hn
  have hlevel := modular G n (n * n) ⟨n, hn, hprincipal⟩ hn hm (by
    intro A hA
    obtain ⟨Q, hQ, hdiag⟩ := matrixLift n A hA
    exact ⟨Q, hprincipal Q hQ, hdiag⟩)
  have hext := extend G X ⟨n, hn, hprincipal⟩ (by omega) hw
  have hisog := ribet (n * n) (3, 1) hm ht
    (comp _ _ _ (comp _ _ _ hlevel hext) hmap)
  exact notIntegral ((preserve (3, 1) (bar (3, 1)) ht hu hisog).mpr integralBar)
