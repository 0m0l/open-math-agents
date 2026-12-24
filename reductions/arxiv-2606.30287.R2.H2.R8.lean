import OMAReductions.R_arxiv_2606_30287_R2

/-!
Closes the nine-weight branch of the critical-subset reduction through three
winning-pair count ranges. The proofs use rational linear-program duals,
exact positive Bernstein certificates, and the four-vertex clique bound.
H4 retains precisely the other dimensions. Together with our eight-weight
receipt74172, the remaining non-pair configurations start at ten weights.
Credit: @Ico-NLE for the parent critical-subset reduction. This extends the
counting method of our eight-weight proof; all new certificates are checked
by the Lean kernel.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R8
open Finset

def H1 : Prop :=
  ∀ (w : Fin 9 → ℝ) (p : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    1/4 ≤ p → p < 1/3 → (∀ i, w i < p) →
    (∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) →
    Monotone w → let E := ∑ i : Fin 9, ∑ j : Fin 9, if i < j ∧ p < w i+w j then (1:ℕ) else 0
      E ≤ 1 →
      p ≤ ∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
        (if p < ∑ i, if x i then w i else 0 then (1:ℝ) else 0)

def H2 : Prop :=
  ∀ (w : Fin 9 → ℝ) (p : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    1/4 ≤ p → p < 1/3 → (∀ i, w i < p) →
    (∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) →
    Monotone w → let E := ∑ i : Fin 9, ∑ j : Fin 9, if i < j ∧ p < w i+w j then (1:ℕ) else 0
      1 < E ∧ E ≤ 5 →
      p ≤ ∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
        (if p < ∑ i, if x i then w i else 0 then (1:ℝ) else 0)

def H3 : Prop :=
  ∀ (w : Fin 9 → ℝ) (p : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    1/4 ≤ p → p < 1/3 → (∀ i, w i < p) →
    (∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) →
    Monotone w → let E := ∑ i : Fin 9, ∑ j : Fin 9, if i < j ∧ p < w i+w j then (1:ℕ) else 0
      5 < E →
      p ≤ ∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
        (if p < ∑ i, if x i then w i else 0 then (1:ℝ) else 0)

def H4 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), m ≠ 9 → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) <
            ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

private lemma reindex_tail (w : Fin 9 → ℝ) (p : ℝ) (e : Fin 9 ≃ Fin 9) :
    (∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
      (if p < ∑ i, if x i then w (e i) else 0 then (1:ℝ) else 0)) =
    ∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
      (if p < ∑ i, if x i then w i else 0 then (1:ℝ) else 0) := by
  let f := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp f (fun x => (∏ i, if x i then p else 1-p) *
    (if p < ∑ i, if x i then w (e i) else 0 then (1:ℝ) else 0))]
  apply sum_congr rfl
  intro x _
  have fx : f x = fun i => x (e i) := rfl
  rw [fx]
  rw [Equiv.prod_comp e (fun i => if x i then p else 1-p),
    Equiv.sum_comp e (fun i => if x i then w i else 0)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2 h3 h4 m w _ hw hs S
  dsimp only
  intro lo hi far light spread partners packed size
  by_cases nine : m = 9
  · subst m
    let p := ∑ i ∈ S, w i
    let e := Tuple.sort w
    let v : Fin 9 → ℝ := fun i => w (e i)
    have mono : Monotone v := Tuple.monotone_sort w
    have hs' : ∑ i, v i = 1 := (Equiv.sum_comp e w).trans hs
    have light' : ∀ i, v i < p := fun i => light (e i)
    have partners' : ∀ i, (∑ j, if j ≠ i ∧ p < v i+v j then v j else 0) ≤ 2*p := by
      intro i
      have hh := partners (e i)
      have he : (∑ j, if j ≠ i ∧ p < v i+v j then v j else 0) =
          ∑ j, if j ≠ e i ∧ p < w (e i)+w j then w j else 0 := by
        rw [← Equiv.sum_comp e (fun j => if j ≠ e i ∧ p < w (e i)+w j then w j else 0)]
        simp [v, e.injective.ne_iff]
      rwa [he]
    have tail : p ≤ ∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
        (if p < ∑ i, if x i then v i else 0 then (1:ℝ) else 0) := by
      let E := ∑ i : Fin 9, ∑ j : Fin 9, if i < j ∧ p < v i+v j then (1:ℕ) else 0
      by_cases small : E ≤ 1
      · exact h1 v p (fun i => (hw (e i)).le) hs' lo.le hi light' partners' mono small
      · by_cases mid : E ≤ 5
        · exact h2 v p (fun i => (hw (e i)).le) hs' lo.le hi light' partners' mono ⟨by omega,mid⟩
        · exact h3 v p (fun i => (hw (e i)).le) hs' lo.le hi light' partners' mono (by omega)
    change p ≤ ∑ x : Fin 9 → Bool, (∏ i, if x i then p else 1-p) *
      (if p < ∑ i, if x i then w (e i) else 0 then (1:ℝ) else 0) at tail
    rw [reindex_tail] at tail
    have event (x : Fin 9 → Bool) :
        (p < ∑ i, if x i then w i else 0) ↔
        ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0) := by
      have split : (∑ i, if x i then w i else 0) = (∑ i ∈ S, if x i then w i else 0) +
          ∑ i ∈ Sᶜ, if x i then w i else 0 := (S.sum_add_sum_compl _).symm
      have total : (∑ i ∈ S, if x i then w i else 0) +
          (∑ i ∈ S, if x i then 0 else w i) = p := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        cases x i <;> simp
      rw [split]
      constructor <;> intro h <;> linarith
    simpa only [event] using tail
  · exact h4 m w nine hw hs S lo hi far light spread partners packed size

end OMA.R_arxiv_2606_30287_R2_H2_R8
