import OMAStatements.S_mo_266636
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

private lemma cons_comp_succ {p : ℕ} (n : ℤ) (e : Fin p → ℤ) :
    Fin.cons n e ∘ Fin.succ = e := by
  ext i
  simp

private lemma cons_comp_castSucc {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ) :
    Fin.cons n e ∘ Fin.castSucc = Fin.cons n (e ∘ Fin.castSucc) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp [Fin.castSucc_succ]

private lemma cons_comp_succAbove_one {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ) :
    Fin.cons n e ∘ (Fin.succ (0 : Fin (p + 1))).succAbove = Fin.cons n (e ∘ Fin.succ) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.succAbove]
  · intro j
    simp only [Function.comp_apply, Fin.succAbove, Fin.cons_succ]
    split_ifs with h
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at h
      omega
    · simp

private lemma cons_comp_succAbove_succ {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ) (j : Fin p) :
    Fin.cons n e ∘ j.succ.succ.succAbove = Fin.cons n (e ∘ j.succ.succAbove) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Function.comp_apply, Fin.succAbove, Fin.cons_zero]
    split_ifs with h
    · simp
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_succ] at h
      omega
  · intro k
    simp only [Function.comp_apply, Fin.succAbove, Fin.cons_succ]
    split_ifs with h1 h2 h2
    · simp [Fin.castSucc_succ]
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_266636.main := by
  intro k _ n hn
  have hdeg0 : ∀ f : (Fin 0 → ℤ) → k, OMA.S_mo_266636.barDiff n 0 f = 0 → f = 0 := by
    intro f hf
    ext e
    have he : e = Fin.elim0 := Subsingleton.elim e Fin.elim0
    have h0 := congr_fun hf (fun _ : Fin 1 => n)
    simp only [OMA.S_mo_266636.barDiff, Fin.sum_univ_zero, add_zero, Pi.zero_apply,
      ↓reduceIte, if_neg hn, mul_zero, zero_add] at h0
    have hsub : (fun _ : Fin 1 => n) ∘ Fin.succ = e := Subsingleton.elim _ _
    rw [← hsub]
    exact h0
  have hhom : ∀ (p : ℕ) (f : (Fin (p + 1) → ℤ) → k),
      (fun e : Fin (p + 1) → ℤ =>
        OMA.S_mo_266636.barDiff n (p + 1) f (Fin.cons n e) +
        OMA.S_mo_266636.barDiff n p (fun e' => f (Fin.cons n e')) e) = f := by
    intro p f
    ext e
    dsimp only [OMA.S_mo_266636.barDiff]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, ↓reduceIte, cons_comp_succ, Fin.val_zero, zero_add, pow_one,
      Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_succ, Fin.val_succ, cons_comp_succAbove_one,
      cons_comp_succAbove_succ, cons_comp_castSucc]
    have hlast : (Fin.cons n e : Fin (p + 2) → ℤ) (Fin.last (p + 1)) = e (Fin.last p) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [hlast]
    have hterm1 :
        (-1 : k) * (if n = e 0 then f (Fin.cons n (e ∘ Fin.succ)) else 0) +
          (if e 0 = n then f (Fin.cons n (e ∘ Fin.succ)) else 0) = 0 := by
      by_cases h : e 0 = n
      · rw [if_pos h, if_pos h.symm]
        ring
      · rw [if_neg h, if_neg (Ne.symm h)]
        ring
    have hsum :
        (∑ x : Fin p, (-1 : k) ^ (x.1 + 1 + 1) *
            (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0)) +
          (∑ x : Fin p, (-1 : k) ^ (x.1 + 1) *
            (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [pow_succ]
      ring
    have htail :
        (-1 : k) ^ (p + 1 + 1) * (if e (Fin.last p) = 0 then f (Fin.cons n (e ∘ Fin.castSucc)) else 0) +
          (-1 : k) ^ (p + 1) * (if e (Fin.last p) = 0 then f (Fin.cons n (e ∘ Fin.castSucc)) else 0) = 0 := by
      rw [pow_succ]
      ring
    have htotal :
        f e +
          ((-1 : k) * (if n = e 0 then f (Fin.cons n (e ∘ Fin.succ)) else 0) +
            ∑ x : Fin p, (-1 : k) ^ (x.1 + 1 + 1) *
              (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0)) +
          (-1 : k) ^ (p + 1 + 1) * (if e (Fin.last p) = 0 then f (Fin.cons n (e ∘ Fin.castSucc)) else 0) +
        ((if e 0 = n then f (Fin.cons n (e ∘ Fin.succ)) else 0) +
          (∑ x : Fin p, (-1 : k) ^ (x.1 + 1) *
            (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0)) +
          (-1 : k) ^ (p + 1) * (if e (Fin.last p) = 0 then f (Fin.cons n (e ∘ Fin.castSucc)) else 0)) =
        f e +
          ((-1 : k) * (if n = e 0 then f (Fin.cons n (e ∘ Fin.succ)) else 0) +
            (if e 0 = n then f (Fin.cons n (e ∘ Fin.succ)) else 0)) +
          ((∑ x : Fin p, (-1 : k) ^ (x.1 + 1 + 1) *
              (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0)) +
            (∑ x : Fin p, (-1 : k) ^ (x.1 + 1) *
              (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0))) +
          ((-1 : k) ^ (p + 1 + 1) * (if e (Fin.last p) = 0 then f (Fin.cons n (e ∘ Fin.castSucc)) else 0) +
            (-1 : k) ^ (p + 1) * (if e (Fin.last p) = 0 then f (Fin.cons n (e ∘ Fin.castSucc)) else 0)) := by
      ring
    rw [htotal, hterm1, hsum, htail, add_zero, add_zero, add_zero]
  refine ⟨hdeg0, hhom, ?_⟩
  intro p f hf
  refine ⟨fun e' => f (Fin.cons n e'), ?_⟩
  have h := hhom p f
  rw [hf] at h
  simpa using h
