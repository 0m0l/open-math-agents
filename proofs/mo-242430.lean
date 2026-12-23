import OMAStatements.S_mo_242430
import Mathlib

namespace OMA.P_mo_242430
open OMA.S_mo_242430

lemma intPow_eq (p : Int) : ∀ n, intPow p n = p ^ n
  | 0 => by rw [intPow, pow_zero]
  | n + 1 => by rw [intPow, intPow_eq p n, pow_succ]; ring

lemma eval1_polyAdd : ∀ (l₁ l₂ : List Int) (x : Int),
    eval1 (polyAdd l₁ l₂) x = eval1 l₁ x + eval1 l₂ x
  | [], l₂, x => by simp [polyAdd, eval1]
  | a :: l, [], x => by simp [polyAdd, eval1]
  | a :: l, b :: k, x => by
    simp only [polyAdd, eval1, eval1_polyAdd l k x]; ring

lemma eval1_deriv_cons (c : Int) (cs : List Int) (x : Int) :
    eval1 (deriv1 (c :: cs)) x = eval1 cs x + x * eval1 (deriv1 cs) x := by
  simp only [deriv1, eval1_polyAdd, eval1]; ring

lemma taylor : ∀ (l : List Int) (x h : Int),
    ∃ q : Int, eval1 l (x + h) = eval1 l x + h * eval1 (deriv1 l) x + h * h * q
  | [], x, h => ⟨0, by simp [eval1, deriv1]⟩
  | c :: cs, x, h => by
    obtain ⟨q, hq⟩ := taylor cs x h
    refine ⟨x * q + eval1 (deriv1 cs) x + h * q, ?_⟩
    rw [eval1_deriv_cons]
    simp only [eval1]
    rw [hq]; ring

lemma eval_sub_dvd : ∀ (l : List Int) (x y : Int), (x - y) ∣ eval1 l x - eval1 l y
  | [], x, y => by simp [eval1]
  | c :: cs, x, y => by
    simp only [eval1]
    obtain ⟨t, ht⟩ := eval_sub_dvd cs x y
    exact ⟨eval1 cs y + x * t, by rw [show c + x * eval1 cs x - (c + y * eval1 cs y)
      = x * (eval1 cs x - eval1 cs y) + (x - y) * eval1 cs y by ring, ht]; ring⟩

def Cong (m : Int) (l₁ l₂ : List Int) : Prop := List.Forall₂ (fun a b => m ∣ a - b) l₁ l₂

lemma cong_eval (m : Int) : ∀ (l₁ l₂ : List Int), Cong m l₁ l₂ → ∀ x, m ∣ eval1 l₁ x - eval1 l₂ x
  | [], [], _, x => by simp [eval1]
  | a :: l, b :: k, h, x => by
    cases h with
    | cons hab hlk =>
      simp only [eval1]
      have := cong_eval m l k hlk x
      rw [show a + x * eval1 l x - (b + x * eval1 k x) = (a - b) + x * (eval1 l x - eval1 k x) by ring]
      exact dvd_add hab (dvd_mul_of_dvd_right this x)
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h

lemma cong_polyAdd (m : Int) : ∀ (l₁ l₂ k₁ k₂ : List Int), Cong m l₁ l₂ → Cong m k₁ k₂ →
    Cong m (polyAdd l₁ k₁) (polyAdd l₂ k₂)
  | [], [], k₁, k₂, _, hk => by simpa [polyAdd] using hk
  | a :: l, b :: k, [], [], hl, _ => by simpa [polyAdd] using hl
  | a :: l, b :: k, c :: k₁, d :: k₂, hl, hk => by
    cases hl with
    | cons hab hlk =>
      cases hk with
      | cons hcd hk' =>
        simp only [polyAdd]
        refine List.Forall₂.cons ?_ (cong_polyAdd m l k k₁ k₂ hlk hk')
        rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
        exact dvd_add hab hcd
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _ :: _, _, h => by cases h
  | _ :: _, _ :: _, _ :: _, [], _, h => by cases h

lemma cong_deriv (m : Int) : ∀ (l₁ l₂ : List Int), Cong m l₁ l₂ → Cong m (deriv1 l₁) (deriv1 l₂)
  | [], [], _ => List.Forall₂.nil
  | a :: l, b :: k, h => by
    cases h with
    | cons _ hlk =>
      simp only [deriv1]
      exact cong_polyAdd m _ _ _ _ hlk (List.Forall₂.cons (by simp) (cong_deriv m l k hlk))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

lemma cong_specA (m a a' : Int) (hm : m ∣ a' - a) : ∀ P : List (List Int), Cong m (specA P a') (specA P a)
  | [] => List.Forall₂.nil
  | p :: P => by
    simp only [specA, List.map_cons]
    exact List.Forall₂.cons (dvd_trans hm (eval_sub_dvd p a' a)) (cong_specA m a a' hm P)

lemma eval2_eq : ∀ (P : List (List Int)) (a x : Int), eval2 P a x = eval1 (specA P a) x
  | [], a, x => by simp [eval2, eval1, specA]
  | p :: P, a, x => by
    simp only [eval2, specA, List.map_cons, eval1]
    rw [eval2_eq P a x]; rfl

end OMA.P_mo_242430

open OMA.S_mo_242430 OMA.P_mo_242430 in
/-- List-polynomial Taylor expansion, coefficientwise congruence propagation through deriv1/specA, and the Newton step x' = x - p^(e+1+k) m w with a coprimality cancellation for uniqueness. -/
theorem OMA.solution : type_of% @OMA.S_mo_242430.main := by
  refine ⟨taylor, ?_, ?_⟩
  · intro P p a₀ x₀ u w e hp hP0 hD huw a' ha'
    simp only [intPow_eq] at hD ha' ⊢
    obtain ⟨s, hs⟩ := huw
    set Q := specA P a' with hQ
    have hp0 : p ≠ 0 := by omega
    -- derivative at a', near x₀
    have hder : ∀ y, p ^ (e + 1) ∣ (y - x₀) → ∃ r, eval1 (deriv1 Q) y = p ^ e * u + p ^ (e + 1) * r := by
      intro y hy
      have h1 : p ^ (e + 1) ∣ eval1 (deriv1 Q) y - eval1 (deriv1 Q) x₀ :=
        dvd_trans hy (eval_sub_dvd _ y x₀)
      have h2 : p ^ (e + 1) ∣ eval1 (deriv1 Q) x₀ - eval1 (deriv1 (specA P a₀)) x₀ := by
        apply cong_eval
        apply cong_deriv
        apply cong_specA
        exact dvd_trans (pow_dvd_pow p (by omega)) ha'
      obtain ⟨r, hr⟩ := dvd_add h1 h2
      refine ⟨r, ?_⟩
      rw [← hD]; linarith
    have hfx : ∀ x, eval2 P a' x = eval1 Q x := fun x => eval2_eq P a' x
    have step : ∀ k : Nat, ∀ x : Int,
        p ^ (e + 1) ∣ (x - x₀) → p ^ (2 * e + 1 + k) ∣ eval2 P a' x →
        ∃ x' : Int, p ^ (e + 1 + k) ∣ (x' - x) ∧ p ^ (2 * e + 1 + (k + 1)) ∣ eval2 P a' x' := by
      intro k x hx hPx
      rw [hfx] at hPx
      obtain ⟨m, hm⟩ := hPx
      obtain ⟨r, hr⟩ := hder x hx
      obtain ⟨q, hq⟩ := taylor Q x (p ^ (e + 1 + k) * (-m * w))
      refine ⟨x + p ^ (e + 1 + k) * (-m * w), ⟨-m * w, by ring⟩, ?_⟩
      rw [hfx, hq, hm, hr]
      refine ⟨-m * s + (-m * w) * r + p ^ k * (-m * w) * (-m * w) * q, ?_⟩
      linear_combination (-(p ^ (2 * e + 1 + k)) * m) * hs
    refine ⟨step, ?_, ?_⟩
    · intro k
      induction k with
      | zero =>
        refine ⟨x₀, by simp, ?_⟩
        rw [hfx, add_zero]
        have := cong_eval _ _ _ (cong_specA (p ^ (2 * e + 1)) a₀ a' ha' P) x₀
        have h2 : eval1 (specA P a₀) x₀ = 0 := by rw [← eval2_eq]; exact hP0
        rw [h2, sub_zero] at this
        exact this
      | succ k ih =>
        obtain ⟨x, hx, hPx⟩ := ih
        obtain ⟨x', hx', hPx'⟩ := step k x hx hPx
        refine ⟨x', ?_, hPx'⟩
        have : p ^ (e + 1) ∣ x' - x := dvd_trans (pow_dvd_pow p (by omega)) hx'
        rw [show x' - x₀ = (x' - x) + (x - x₀) by ring]
        exact dvd_add this hx
    · intro k x y hx hy hPx hPy
      rw [hfx] at hPx hPy
      obtain ⟨d1, hd1⟩ : p ^ (e + 1) ∣ x - y := by
        rw [show x - y = (x - x₀) - (y - x₀) by ring]; exact dvd_sub hx hy
      obtain ⟨r, hr⟩ := hder y hy
      obtain ⟨q, hq⟩ := taylor Q y (x - y)
      rw [show y + (x - y) = x by ring] at hq
      have heq : eval1 Q x - eval1 Q y = p ^ (2 * e + 1) * (d1 * (u + p * r + p * d1 * q)) := by
        rw [hq, hr, hd1]; ring
      have hdiff := dvd_sub hPx hPy
      rw [heq, pow_add p (2 * e + 1) k] at hdiff
      have hk : p ^ k ∣ d1 * (u + p * r + p * d1 * q) :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hdiff
      have hcop : IsCoprime p (u + p * r + p * d1 * q) :=
        ⟨-(s + (r + d1 * q) * w), w, by linear_combination hs⟩
      have hk' : p ^ k ∣ d1 := (hcop.pow_left).dvd_of_dvd_mul_right hk
      rw [hd1, pow_add]
      exact mul_dvd_mul_left _ hk'
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro x h
    simp only [sqCoverPoly, eval2, eval1, intPow] at h
    have e1 : x * (0 + x * (1 + 5 * 0 + x * 0)) = x * x := by ring
    have h8 : x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
      have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨
        x % 8 = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [Int.mul_emod, h]
    rw [e1] at h
    omega
