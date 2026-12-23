import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2
import Mathlib

/-!
# Wilf in terms of coordinate bounds on factorizations

Credit: @circinus-tm
The first hypothesis is a counting lemma for one generator at an arbitrary cut.
The second is a finite integer covering problem. A different representation
may attain each coordinate bound. No common maximizing representation is needed.
This reduction does not prove the covering inequality.
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1

open AddSubmonoid WilfNumericalSemigroupConjecture Finset
open scoped Classical

/-- Distinct remainders for a single column. -/
def H1 : Prop :=
  ∀ (S : AddSubmonoid ℕ) (g c : ℕ), 0 < g → g ∈ S →
    ∀ x : ℕ → ℕ, (∀ r < g, x r * g ≤ c+r ∧ c+r-x r*g ∈ S) →
      ∑ r ∈ range g, x r ≤ ((range c).filter fun z => z ∈ S).card

/-- Suppose the sums from a finite alphabet miss c-1 but cover the
interval from c through 3c-1. Bound the total capacity required to
contain the respective coordinates of all these factorizations. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (c : ℕ), 0 < c →
    (∀ g ∈ A, A.card < g ∧ g < 2*c) →
    (¬ ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c-1) →
    (∀ r < 2*c, ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c+r) →
    ∀ b : ℕ → ℕ → ℕ,
    (∀ g ∈ A, ∀ r < g, ∀ x : ℕ → ℕ,
       ∑ a ∈ A, x a * a = c+r → x g ≤ b g r) →
    c ≤ ∑ g ∈ A, ∑ r ∈ range g, b g r

theorem factorizations (S : AddSubmonoid ℕ) (A : Finset ℕ)
    (hatom : ∀ a : ℕ, 0 < a → a ∈ S →
      (¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ a = u+v) → a ∈ A)
    (n : ℕ) (hn : n ∈ S) : ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨fun _ => 0, by simp [hz]⟩
    by_cases split : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ n = u+v
    · obtain ⟨u,v,hu,hv,us,vs,eq⟩ := split
      obtain ⟨x,hx⟩ := ih u (by omega) us
      obtain ⟨y,hy⟩ := ih v (by omega) vs
      refine ⟨fun g => x g+y g, ?_⟩
      simp only [add_mul,sum_add_distrib,hx,hy,eq]
    · have ha := hatom n (by omega) hn split
      refine ⟨fun g => if n=g then 1 else 0, ?_⟩
      rw [sum_eq_single_of_mem n ha]
      · simp
      · intro g _ hne
        simp [Ne.symm hne]

theorem cap_exists (S : AddSubmonoid ℕ) (c : ℕ) (hc : S.conductor = c)
    (hS : S.IsNumericalSemigroup) (g r : ℕ) (hp : 0 < g) :
    ∃ k : ℕ, (k*g ≤ c+r ∧ c+r-k*g ∈ S) ∧
      ∀ j, j*g ≤ c+r → c+r-j*g ∈ S → j ≤ k := by
  let T := (range (c+r+1)).filter fun j => j*g ≤ c+r ∧ c+r-j*g ∈ S
  have hn : T.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    simp only [zero_mul,zero_le,tsub_zero,true_and]
    exact hS.mem_of_conductor_le (by omega)
  refine ⟨T.max' hn, (mem_filter.mp (T.max'_mem hn)).2,?_⟩
  intro j hj hs
  have le := Nat.le_mul_of_pos_right j hp
  exact le_max' T j (mem_filter.mpr ⟨mem_range.mpr (by omega),hj,hs⟩)

theorem main : H1 → H2 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2 := by
  intro one cover S hS small
  let c := S.conductor
  by_cases hz : c = 0
  · change c ≤ _
    exact hz ▸ Nat.zero_le _
  have pc : 0 < c := by omega
  have above (z : ℕ) (h : c ≤ z) : z ∈ S := hS.mem_of_conductor_le h
  have gap : c-1 ∉ S := by
    intro hg
    have le : S.conductor ≤ c-1 := by
      apply Nat.sInf_le
      intro z (h : c-1 ≤ z)
      rcases eq_or_lt_of_le h with e|e
      · exact e ▸ hg
      · exact above z (by omega)
    change c ≤ c-1 at le
    omega
  let atoms := {z : ℕ | 0 < z ∧ z ∈ S ∧
    ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ z = u+v}
  have bound (z : ℕ) (hz : z ∈ atoms) : z < 2*c := by
    by_contra! h
    exact hz.2.2 ⟨c,z-c,pc,by omega,above c le_rfl,above _ (by omega),by omega⟩
  have fin : atoms.Finite :=
    (Set.finite_Iio (2*c)).subset (fun z hz => bound z hz)
  let A := fin.toFinset
  have mem (z : ℕ) : z ∈ A ↔ z ∈ atoms := fin.mem_toFinset
  have card : A.card = S.embeddingDim := by
    change fin.toFinset.card = atoms.ncard
    rw [Set.ncard_eq_toFinset_card _ fin]
  have gs (g : ℕ) (ga : g ∈ A) : g ∈ S := ((mem g).mp ga).2.1
  have gp (g : ℕ) (ga : g ∈ A) : 0 < g := ((mem g).mp ga).1
  have limits (g : ℕ) (ga : g ∈ A) : A.card < g ∧ g < 2*c := by
    rw [card]
    exact ⟨small.trans_le (Nat.sInf_le (show g ∈ {x : ℕ | 0 < x ∧ x ∈ S} from
      ⟨gp g ga,gs g ga⟩)),bound g ((mem g).mp ga)⟩
  have missing : ¬ ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c-1 := by
    rintro ⟨x,hx⟩
    apply gap
    rw [← hx]
    exact S.sum_mem fun g ga => S.nsmul_mem (gs g ga) (x g)
  have interval (r : ℕ) (_ : r < 2*c) : ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c+r :=
    factorizations S A (fun a ha hs h => (mem a).mpr ⟨ha,hs,h⟩) _ (above _ (by omega))
  let b (g r : ℕ) := if hp : 0 < g then (cap_exists S c rfl hS g r hp).choose else 0
  have hb (g r : ℕ) (hp : 0 < g) :
      (b g r*g ≤ c+r ∧ c+r-b g r*g ∈ S) ∧
      ∀ j, j*g ≤ c+r → c+r-j*g ∈ S → j ≤ b g r := by
    simp only [b,dif_pos hp]
    exact (cap_exists S c rfl hS g r hp).choose_spec
  have fit (g : ℕ) (ga : g ∈ A) (r : ℕ) (_ : r < g) (x : ℕ → ℕ)
      (hx : ∑ a ∈ A, x a * a = c+r) : x g ≤ b g r := by
    apply (hb g r (gp g ga)).2 (x g)
    · rw [← hx, ← sum_erase_add _ _ ga]
      omega
    · rw [← hx, ← sum_erase_add _ _ ga, Nat.add_sub_cancel]
      exact S.sum_mem fun a ha => S.nsmul_mem (gs a (mem_of_mem_erase ha)) (x a)
  change c ≤ _
  refine (cover A c pc limits missing interval b fit).trans ?_
  rw [← card]
  apply Finset.sum_le_card_nsmul _ _ _
  intro g ga
  exact one S g c (gp g ga) (gs g ga) (b g) (fun r _ => (hb g r (gp g ga)).1)

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1

