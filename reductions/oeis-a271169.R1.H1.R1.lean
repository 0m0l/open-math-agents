import OMAReductions.R_oeis_a271169_R1
import Mathlib

/-!
# Two spacings of holes in the seven-term form
Credit: @Zihanbubu
Source: https://oeis.org/A271169

Remove one unit coefficient. The conjectural residue restrictions
below concern only holes of this smaller form, not the representation
count. Their disjointness makes the three shifts 0, 1, 32 sufficient.
-/

namespace OMA.R_oeis_a271169_R1_H1_R1
open OMA.S_oeis_a271169

def H1 : Prop :=
  let rep := fun n : ℕ => ∃ t u v w x y z : ℕ,
      t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = n
  ∀ n : ℕ, 1 ≤ n → ¬ rep n → ¬ rep (n-1) →
    n % 32 ∈ ({3,10,24,28,30,31} : Finset ℕ)

def H2 : Prop :=
  let rep := fun n : ℕ => ∃ t u v w x y z : ℕ,
      t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = n
  ∀ n : ℕ, 32 ≤ n → ¬ rep n → ¬ rep (n-32) →
    n % 32 ∈ ({2,14,16,17,21} : Finset ℕ)

/-- Extend a covered interval by a single binary choice. -/
lemma peel {n c r : ℕ} (h : n ≤ r+c) (hc : c ≤ r+1) :
    ∃ b t : ℕ, t ≤ r ∧ t + c*b^5 = n := by
  by_cases hn : n < c
  · exact ⟨0,n,by omega,by simp⟩
  · exact ⟨1,n-c,by omega,by simp; omega⟩

lemma initial (n : ℕ) (h : n ≤ 36) : ∃ t u v w x y z : ℕ,
      t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = n := by
  obtain ⟨z,m,hm,ez⟩ := peel (r := 22) (c := 14) h (by decide)
  obtain ⟨y,k,hk,ey⟩ := peel (r := 15) (c := 7) hm (by decide)
  obtain ⟨x,j,hj,ex⟩ := peel (r := 10) (c := 5) hk (by decide)
  obtain ⟨w,i,hi,ew⟩ := peel (r := 6) (c := 4) hj (by decide)
  obtain ⟨v,l,hl,ev⟩ := peel (r := 3) (c := 3) hi (by decide)
  obtain ⟨u,t,ht,eu⟩ := peel (r := 1) (c := 2) hl (by decide)
  have et : t^5 = t := by interval_cases t <;> decide
  exact ⟨t,u,v,w,x,y,z,by omega⟩

lemma positive (n s t u v w x y z : ℕ)
    (h : s^5+t^5+2*u^5+3*v^5+4*w^5+5*x^5+7*y^5+14*z^5 = n) : 0 < a n := by
  unfold a
  refine (Set.ncard_pos ?fin).mpr ?witness
  case witness =>
    rcases le_total s t with hst|hst
    · exact ⟨(s,t,u,v,w,x,y,z),hst,h⟩
    · exact ⟨(t,s,u,v,w,x,y,z),hst,by simpa only [add_comm (s^5) (t^5)] using h⟩
  case fin =>
    apply (Set.finite_Iic (n,n,n,n,n,n,n,n)).subset
    rintro ⟨i,j,k,l,m,o,p,q⟩ hmem
    change P n i j k l m o p q at hmem
    have he := hmem.2
    change i ≤ n ∧ j ≤ n ∧ k ≤ n ∧ l ≤ n ∧ m ≤ n ∧ o ≤ n ∧ p ≤ n ∧ q ≤ n
    have lo (v : ℕ) : v ≤ v^5 := by
      by_cases hv : v = 0
      · simp [hv]
      · exact le_self_pow₀ (by omega) (by decide)
    have h₁ := lo i
    have h₂ := lo j
    have h₃ := lo k
    have h₄ := lo l
    have h₅ := lo m
    have h₆ := lo o
    have h₇ := lo p
    have h₈ := lo q
    omega

theorem main : H1 → H2 → OMA.R_oeis_a271169_R1.H1 := by
  intro h₁ h₂ n
  let rep := fun n : ℕ => ∃ t u v w x y z : ℕ,
      t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = n
  have lift (b m : ℕ) (hm : rep m) (he : b^5+m = n) : 0 < a n := by
    obtain ⟨t,u,v,w,x,y,z,ht⟩ := hm
    exact positive n b t u v w x y z (by omega)
  by_cases small : n ≤ 36
  · exact lift 0 n (initial n small) (by simp)
  by_cases h : rep n
  · exact lift 0 n h (by simp)
  by_cases h' : rep (n-1)
  · exact lift 1 (n-1) h' (by norm_num; omega)
  have last : rep (n-32) := by
    by_contra h''
    have a₁ := h₁ n (by omega) h h'
    have a₂ := h₂ n (by omega) h h''
    simp only [Finset.mem_insert, Finset.mem_singleton] at a₁ a₂
    omega
  exact lift 2 (n-32) last (by norm_num; omega)

end OMA.R_oeis_a271169_R1_H1_R1
