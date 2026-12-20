import OMAStatements.S_mo_242430
import Mathlib

open OMA.S_mo_242430

namespace OMA.P_mo_242430

theorem intPow_eq (p : Int) (n : Nat) : intPow p n = p ^ n := by
  induction n with
  | zero => simp [intPow]
  | succ n ih => rw [intPow, ih, pow_succ']

theorem eval1_polyAdd (P Q : List Int) (x : Int) :
    eval1 (polyAdd P Q) x = eval1 P x + eval1 Q x := by
  induction P generalizing Q with
  | nil => simp [polyAdd, eval1]
  | cons a ps ih =>
    cases Q with
    | nil => simp [polyAdd, eval1]
    | cons b qs => simp only [polyAdd, eval1, ih]; ring

theorem taylor (P : List Int) (x h : Int) :
    ∃ q : Int, eval1 P (x + h) = eval1 P x + h * eval1 (deriv1 P) x + h * h * q := by
  induction P with
  | nil => exact ⟨0, by simp [eval1, deriv1]⟩
  | cons c cs ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨x * q + eval1 (deriv1 cs) x + h * q, ?_⟩
    simp only [eval1, deriv1, eval1_polyAdd, hq]
    ring

theorem sub_dvd_eval1 (P : List Int) (a b : Int) : (a - b) ∣ eval1 P a - eval1 P b := by
  induction P with
  | nil => simp [eval1]
  | cons c cs ih =>
    simp only [eval1]
    have : c + a * eval1 cs a - (c + b * eval1 cs b)
        = a * (eval1 cs a - eval1 cs b) + (a - b) * eval1 cs b := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

theorem sub_dvd_eval2 (P : List (List Int)) (a b x : Int) :
    (a - b) ∣ eval2 P a x - eval2 P b x := by
  induction P with
  | nil => simp [eval2]
  | cons p ps ih =>
    simp only [eval2]
    have : eval1 p a + x * eval2 ps a x - (eval1 p b + x * eval2 ps b x)
        = (eval1 p a - eval1 p b) + x * (eval2 ps a x - eval2 ps b x) := by ring
    rw [this]
    exact dvd_add (sub_dvd_eval1 p a b) (dvd_mul_of_dvd_right ih _)

theorem eval2_eq (P : List (List Int)) (a x : Int) : eval2 P a x = eval1 (specA P a) x := by
  induction P with
  | nil => simp [eval2, specA, eval1]
  | cons p ps ih =>
    simp only [eval2, specA, List.map_cons, eval1] at ih ⊢
    rw [ih]

def R (d : Int) (a b : Int) : Prop := d ∣ a - b

theorem R_polyAdd (d : Int) (P P' : List Int) (hP : List.Forall₂ (R d) P P') :
    ∀ Q Q' : List Int, List.Forall₂ (R d) Q Q' →
      List.Forall₂ (R d) (polyAdd P Q) (polyAdd P' Q') := by
  induction hP with
  | nil => intro Q Q' hQ; simpa [polyAdd] using hQ
  | @cons a b ps ps' hab hps ih =>
    intro Q Q' hQ
    cases hQ with
    | nil => simp only [polyAdd]; exact List.Forall₂.cons hab hps
    | @cons c c' qs qs' hcc hqs =>
      simp only [polyAdd]
      refine List.Forall₂.cons ?_ (ih qs qs' hqs)
      unfold R at *
      have : a + c - (b + c') = (a - b) + (c - c') := by ring
      rw [this]; exact dvd_add hab hcc

theorem R_deriv1 (d : Int) (P P' : List Int) (hP : List.Forall₂ (R d) P P') :
    List.Forall₂ (R d) (deriv1 P) (deriv1 P') := by
  induction hP with
  | nil => simp [deriv1]
  | @cons a b ps ps' hab hps ih =>
    simp only [deriv1]
    apply R_polyAdd d _ _ hps
    exact List.Forall₂.cons (by unfold R; simp) ih

theorem R_eval1 (d : Int) (P P' : List Int) (hP : List.Forall₂ (R d) P P') (x : Int) :
    d ∣ eval1 P x - eval1 P' x := by
  induction hP with
  | nil => simp [eval1]
  | @cons a b ps ps' hab hps ih =>
    simp only [eval1]
    unfold R at hab
    have : a + x * eval1 ps x - (b + x * eval1 ps' x)
        = (a - b) + x * (eval1 ps x - eval1 ps' x) := by ring
    rw [this]; exact dvd_add hab (dvd_mul_of_dvd_right ih _)

theorem R_specA (P : List (List Int)) (a b : Int) :
    List.Forall₂ (R (a - b)) (specA P a) (specA P b) := by
  induction P with
  | nil => simp [specA]
  | cons p ps ih =>
    simp only [specA, List.map_cons] at ih ⊢
    exact List.Forall₂.cons (sub_dvd_eval1 p a b) ih

end OMA.P_mo_242430

open OMA.P_mo_242430 in
theorem OMA.solution : type_of% @OMA.S_mo_242430.main := by
  refine ⟨fun P x h => taylor P x h, ?_, ?_⟩
  · intro P p a₀ x₀ u w e hp hP0 hD hu a' ha
    simp only [intPow_eq] at *
    set S := specA P a' with hS
    have hE : ∀ x, eval2 P a' x = eval1 S x := fun x => eval2_eq P a' x
    -- derivative key fact
    have K : ∀ x : Int, p ^ (e + 1) ∣ (x - x₀) →
        ∃ u' s : Int, eval1 (deriv1 S) x = p ^ e * u' ∧ w * u' - 1 = p * s := by
      intro x hx
      have h1 : p ^ (e + 1) ∣ eval1 (deriv1 S) x - eval1 (deriv1 S) x₀ :=
        dvd_trans hx (sub_dvd_eval1 _ x x₀)
      have h2 : p ^ (e + 1) ∣ eval1 (deriv1 S) x₀ - eval1 (deriv1 (specA P a₀)) x₀ := by
        refine dvd_trans (pow_dvd_pow p (by omega : e + 1 ≤ 2 * e + 1)) (dvd_trans ha ?_)
        exact R_eval1 _ _ _ (R_deriv1 _ _ _ (R_specA P a' a₀)) x₀
      obtain ⟨m, hm⟩ := dvd_add h1 h2
      obtain ⟨s, hs⟩ := hu
      refine ⟨u + p * m, s + w * m, ?_, ?_⟩
      · rw [hD] at hm
        have : eval1 (deriv1 S) x = p ^ e * u + p ^ (e + 1) * m := by linear_combination hm
        rw [this]; ring
      · linear_combination hs
    have step : ∀ k : Nat, ∀ x : Int,
        p ^ (e + 1) ∣ (x - x₀) →
        p ^ (2 * e + 1 + k) ∣ eval2 P a' x →
        ∃ x' : Int,
          p ^ (e + 1 + k) ∣ (x' - x) ∧
          p ^ (2 * e + 1 + (k + 1)) ∣ eval2 P a' x' := by
      intro k x hx hPx
      rw [hE] at hPx
      obtain ⟨m, hm⟩ := hPx
      obtain ⟨u', s, hu', hs⟩ := K x hx
      set t := -m * w with ht
      obtain ⟨q, hq⟩ := taylor S x (t * p ^ (e + 1 + k))
      refine ⟨x + t * p ^ (e + 1 + k), ⟨t, by ring⟩, ?_⟩
      rw [hE]
      refine ⟨-m * s + t ^ 2 * p ^ k * q, ?_⟩
      rw [hq, hm, hu', ht]
      linear_combination (-(p ^ (2 * e + 1 + k) * m)) * hs
    refine ⟨step, ?_, ?_⟩
    · intro k
      induction k with
      | zero =>
        refine ⟨x₀, by simp, ?_⟩
        have := dvd_trans ha (sub_dvd_eval2 P a' a₀ x₀)
        rw [hP0, sub_zero] at this
        simpa using this
      | succ k ih =>
        obtain ⟨x, hx, hPx⟩ := ih
        obtain ⟨x', hx', hPx'⟩ := step k x hx hPx
        refine ⟨x', ?_, by simpa [Nat.add_assoc] using hPx'⟩
        have : x' - x₀ = (x' - x) + (x - x₀) := by ring
        rw [this]
        exact dvd_add (dvd_trans (pow_dvd_pow p (by omega)) hx') hx
    · intro k x y hx hy hPx hPy
      rw [hE] at hPx hPy
      obtain ⟨u', s, hu', hs⟩ := K y hy
      obtain ⟨q, hq⟩ := taylor S y (x - y)
      have hxy : p ^ (e + 1) ∣ x - y := by
        have : x - y = (x - x₀) - (y - x₀) := by ring
        rw [this]; exact dvd_sub hx hy
      obtain ⟨d, hd⟩ := hxy
      have hdiff : p ^ (2 * e + 1 + k) ∣ eval1 S x - eval1 S y := dvd_sub hPx hPy
      have hx' : y + (x - y) = x := by ring
      rw [hx'] at hq
      set v := u' + p * d * q with hv
      have hexp : eval1 S x - eval1 S y = p ^ e * ((x - y) * v) := by
        rw [hq, hu', hv]
        have : (x - y) * (x - y) * q = (x - y) * (p ^ (e + 1) * d) * q := by rw [← hd]
        rw [this]; ring
      rw [hexp] at hdiff
      have hpow : p ^ (2 * e + 1 + k) = p ^ e * p ^ (e + 1 + k) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow] at hdiff
      have hpe : p ^ e ≠ 0 := pow_ne_zero _ (by omega)
      have h3 := (mul_dvd_mul_iff_left hpe).mp hdiff
      have hcop : IsCoprime p v := ⟨-(s + w * d * q), w, by rw [hv]; linear_combination hs⟩
      exact (hcop.pow_left).dvd_of_dvd_mul_right h3
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro x h
    simp only [eval2, sqCoverPoly, eval1, intPow] at h
    have h8 : ((( -5 + x * (0 + x * (1 + x * 0)) : Int)) : ZMod 8) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h
    push_cast at h8
    generalize (x : ZMod 8) = y at h8
    revert y h8
    decide
