import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1
import Mathlib.Combinatorics.Compactness

namespace OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1

-- Each finite feasibility test uses finite domains for both color and rank.
-- A single bound function must work for all the finite tests.
def H1 : Prop :=
  ∃ b : ℕ → ℕ, ∀ F : Finset ℕ, ∃ c : ℕ → Bool, ∃ r : (x : ℕ) → Fin (b x + 1),
    c 0 = false ∧
    (∀ x ∈ F, ∀ y ∈ F, (r x : ℕ) = (r y : ℕ) → x = y) ∧
    ∀ x d : ℕ, 1 ≤ d → x ∈ F → x+d ∈ F → x+2*d ∈ F →
      c x = c (x+d) → c (x+d) = c (x+2*d) →
      ¬ ((r x : ℕ) < r (x+d) ∧ (r (x+d) : ℕ) < r (x+2*d)) ∧
      ¬ ((r (x+2*d) : ℕ) < r (x+d) ∧ (r (x+d) : ℕ) < r x)

-- Strictly increasing ranks occur along a progression beyond every cutoff.
def H2 : Prop :=
  ∀ r : ℕ → ℕ, Function.Injective r → ∀ N : ℕ,
    ∃ x ≥ N, ∃ d ≥ 1, r x < r (x+d) ∧ r (x+d) < r (x+2*d)

private lemma equal_of_avoid {p q v : Bool} (h : p ≠ v) (h' : q ≠ v) : p = q := by
  cases p <;> cases q <;> cases v <;> simp_all

theorem main : H1 → H2 → OMA.R_Erdos197_erdos_197_R1_H2_R1.H2 := by
  classical
  rintro ⟨b,h⟩ ht
  choose c r hc hi hp using h
  obtain ⟨χ,hχ⟩ := Finset.rado_selection
    (β := fun x : ℕ => Bool × Fin (b x + 1)) (fun F x => (c F x, r F x))
  let C (x : ℕ) := (χ x).1
  let R (x : ℕ) : ℕ := (χ x).2
  have agree (F : Finset ℕ) : ∃ G : Finset ℕ, F ⊆ G ∧
      ∀ a ∈ F, C a = c G a ∧ R a = (r G a : ℕ) := by
    obtain ⟨G,hFG,he⟩ := hχ F
    refine ⟨G,hFG,fun a ha => ?_⟩
    have eq := he a ha
    exact ⟨congrArg Prod.fst eq, congrArg (fun z : Bool × Fin (b a + 1) => z.2.val) eq⟩
  have hzero : C 0 = false := by
    obtain ⟨G,_,hm⟩ := agree {0}
    exact ((hm 0 (by simp)).1).trans (hc G)
  have hinj : Function.Injective R := by
    intro a e hae
    obtain ⟨G,hG,hm⟩ := agree {a,e}
    have ha : a ∈ ({a,e} : Finset ℕ) := by simp
    have he : e ∈ ({a,e} : Finset ℕ) := by simp
    exact hi G a (hG ha) e (hG he) (((hm a ha).2.symm.trans hae).trans (hm e he).2)
  have hfree (x d : ℕ) (hd : 1 ≤ d) (h1 : C x = C (x+d)) (h2 : C (x+d) = C (x+2*d)) :
      ¬ (R x < R (x+d) ∧ R (x+d) < R (x+2*d)) ∧
      ¬ (R (x+2*d) < R (x+d) ∧ R (x+d) < R x) := by
    let F : Finset ℕ := {x,x+d,x+2*d}
    obtain ⟨G,hG,hm⟩ := agree F
    have ha : x ∈ F := by simp [F]
    have hb : x+d ∈ F := by simp [F]
    have he : x+2*d ∈ F := by simp [F]
    obtain ⟨ca,ra⟩ := hm _ ha
    obtain ⟨cb,rb⟩ := hm _ hb
    obtain ⟨ce,re⟩ := hm _ he
    rw [ra,rb,re]
    exact hp G x d hd (hG ha) (hG hb) (hG he) (ca.symm.trans (h1.trans cb))
      (cb.symm.trans (h2.trans ce))
  have unbounded (N : ℕ) (v : Bool) : ∃ x ≥ N, C x = v := by
    by_contra! no
    obtain ⟨x,hx,d,hd,hinc⟩ := ht R hinj N
    exact (hfree x d hd (equal_of_avoid (no x hx) (no (x+d) (by omega)))
      (equal_of_avoid (no (x+d) (by omega)) (no (x+2*d) (by omega)))).1 hinc
  exact ⟨C,R,hzero,hinj,fun N => ⟨unbounded N false,unbounded N true⟩,hfree⟩

end OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1
