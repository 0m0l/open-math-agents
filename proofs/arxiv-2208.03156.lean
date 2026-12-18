import OMAStatements.S_arxiv_2208_03156
import Mathlib

open FirstOrder FirstOrder.Language Filter
open OMA.S_arxiv_2208_03156

private noncomputable abbrev U : Ultrafilter ℕ := Ultrafilter.of cofinite

private abbrev N := (U : Filter ℕ).Product (fun _ => ℕ)

private lemma large (f : ℕ → ℕ) (h : ∀ k : ℕ, ∀ᶠ i in U, f i ≠ k) (n : ℕ) : ∀ᶠ i in U, n < f i := by
  induction n with
  | zero => filter_upwards [h 0] with i hi; omega
  | succ n ih => filter_upwards [ih, h (n+1)] with i hi hj; omega

private noncomputable def cl (f : ℕ → ℕ) : N := Quotient.mk _ f

private noncomputable def emb : ℕ ↪ₑ[arithmetic] N where
  toFun n := Quotient.mk _ (fun _ => n)
  map_formula' := by
    intro n φ x
    exact (Ultraproduct.realize_formula_cast (M := fun _ : ℕ => ℕ) (u := U) φ (fun i _ => x i)).trans eventually_const

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main := by
  refine ⟨N, inferInstance, emb, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := h (Quotient.mk _ id)
    have he : ∀ᶠ i in U, n = i := Quotient.exact hn
    have hg : ∀ᶠ i in U, n < i := (Ultrafilter.of_le (cofinite : Filter ℕ)) (by simpa [Nat.cofinite_eq_atTop] using eventually_gt_atTop n)
    obtain ⟨i, hi, hj⟩ := (he.and hg).exists
    omega
  · intro z
    induction z using Quotient.inductionOn with
    | _ f =>
      intro hz n
      have hall : ∀ k : ℕ, ∀ᶠ i in U, f i ≠ k := by
        intro k
        apply Ultrafilter.eventually_not.mpr
        intro hk
        apply hz
        exact ⟨k, Quotient.sound (hk.mono fun _ hi => hi.symm)⟩
      change ∀ᶠ i in U, n < f i
      exact large f hall n
