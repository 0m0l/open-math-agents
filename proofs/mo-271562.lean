import OMAStatements.S_mo_271562
import Mathlib

namespace OMA_H_S

lemma term (m : ℕ) (h : 2 ≤ m) : (1:ℚ)/2 ≤ 1 - 1 / (m : ℚ) := by
  have h2 : (2:ℚ) ≤ m := by exact_mod_cast h
  have : 1 / (m:ℚ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

lemma lt1 (m : ℕ) (h : 2 ≤ m) : 1 - 1 / (m : ℚ) < 1 := by
  have h2 : (2:ℚ) ≤ m := by exact_mod_cast h
  have : 0 < 1 / (m:ℚ) := by positivity
  linarith

lemma low (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) :
    (ms.length : ℚ)/2 ≤ (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum := by
  induction ms with
  | nil => simp
  | cons a t ih =>
    have := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have := term a (h a List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_271562.main := by
  have nn : ∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → 0 ≤ (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum := by
    intro ms h
    have := OMA_H_S.low ms h
    have : (0:ℚ) ≤ ms.length := by positivity
    linarith
  unfold OMA.S_mo_271562.delta
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g d ms h hg hd
    have := nn ms h
    have : (1:ℚ) ≤ g := by exact_mod_cast hg
    have : (1:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d ms h hd
    have := nn ms h
    have : (3:ℚ) ≤ d := by exact_mod_cast hd
    push_cast
    linarith
  · intro ms h
    have := nn ms h
    have l := OMA_H_S.low ms h
    push_cast
    refine ⟨by linarith, ?_, ?_⟩
    · intro e
      have : (ms.length : ℚ) ≤ 0 := by linarith
      have : ms.length ≤ 0 := by exact_mod_cast this
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro rfl; simp
  · intro a b ha hb
    have h1 := OMA_H_S.term a ha
    have h2 := OMA_H_S.term b hb
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    refine ⟨by linarith, ?_, ?_⟩
    · intro e
      have key : ∀ m : ℕ, 2 ≤ m → 1 - 1 / (m:ℚ) ≤ 1/2 → m = 2 := by
        intro m hm hle
        have h0 : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
        have : (1:ℚ)/2 ≤ 1 / m := by linarith
        rw [div_le_div_iff₀ (by norm_num) h0] at this
        have : (m:ℚ) ≤ 2 := by linarith
        have : m ≤ 2 := by exact_mod_cast this
        omega
      exact ⟨key a ha (by linarith), key b hb (by linarith)⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro ms h hl
    have l := OMA_H_S.low ms h
    have : (3:ℚ) ≤ ms.length := by exact_mod_cast hl
    push_cast
    linarith
  · intro ms h hl
    match ms, h, hl with
    | [], _, _ => norm_num
    | [a], h, _ =>
      have := OMA_H_S.lt1 a (h a (by simp))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast
      linarith
    | _ :: _ :: _, _, hl => simp at hl
