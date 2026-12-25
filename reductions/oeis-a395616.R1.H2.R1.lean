import OMAReductions.R_oeis_a395616_R1

/-!
# Occupancy and excess of successful rotations for A395616

Credit: @Zihanbubu. Source: https://oeis.org/A395616.
The Poisson-like empirical frequencies reported by @Pampasgras on the
public desk (note #3001758) motivate the two constants. No distributional
assumption or numerical experiment is used in the counting proof.

Use representatives sending zero to zero. The successful permutations
are in bijection with pairs of a representative and a successful shift.
A representative need not be tested for adjacency separately since any
successful shift certifies it. The first success and the remaining
successes give two different statistics, with the latter detecting tails.
-/

namespace OMA.R_oeis_a395616_R1_H2_R1

open OMA.S_oeis_a395616 Filter Topology
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ,
    let g (ρ : Equiv.Perm (ZMod (2^n))) :=
      Nat.card {s : ZMod (2^n) // ρ 0 = 0 ∧ Good n ((Equiv.subRight s).trans ρ)}
    a n = ∑ ρ, g ρ

def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let g (ρ : Equiv.Perm (ZMod (2^n))) :=
      Nat.card {s : ZMod (2^n) // ρ 0 = 0 ∧ Good n ((Equiv.subRight s).trans ρ)}
    ((∑ ρ, min (g ρ) 1 : ℕ) : ℝ) / (A016031 n : ℝ))
    atTop (𝓝 (1 - Real.exp (-1)))

def H3 : Prop :=
  Tendsto (fun n : ℕ =>
    let g (ρ : Equiv.Perm (ZMod (2^n))) :=
      Nat.card {s : ZMod (2^n) // ρ 0 = 0 ∧ Good n ((Equiv.subRight s).trans ρ)}
    ((∑ ρ, (g ρ - 1) : ℕ) : ℝ) / (A016031 n : ℝ))
    atTop (𝓝 (Real.exp (-1)))

theorem count_shifts : H1 := by
  intro n
  let X := ZMod (2^n)
  let F (ρ : Equiv.Perm X) :=
    {s : X // ρ 0 = 0 ∧ Good n ((Equiv.subRight s).trans ρ)}
  let f : (Σ ρ, F ρ) → {σ : Equiv.Perm X // Good n σ} :=
    fun p => ⟨(Equiv.subRight p.2.val).trans p.1, p.2.property.2⟩
  have inj : Function.Injective f := by
    rintro ⟨ρ, ⟨s, hρ, hs⟩⟩ ⟨τ, ⟨t, hτ, ht⟩⟩ h
    have he (x : X) : ρ (x - s) = τ (x - t) :=
      congrArg (fun y => y.val x) h
    have st : s = t := by
      have ha := he s
      rw [sub_self, hρ] at ha
      exact sub_eq_zero.mp (τ.injective (ha.symm.trans hτ.symm))
    subst t
    have eq : ρ = τ := by
      ext x
      simpa only [add_sub_cancel_right] using he (x+s)
    subst τ
    rfl
  have surj : Function.Surjective f := by
    rintro ⟨σ, hσ⟩
    let s := σ.symm 0
    let ρ := (Equiv.addRight s).trans σ
    have hρ : ρ 0 = 0 := by
      change σ (0 + σ.symm 0) = 0
      rw [zero_add, Equiv.apply_symm_apply]
    have h : (Equiv.subRight s).trans ρ = σ := by
      ext x
      change σ (x - s + s) = σ x
      rw [sub_add_cancel]
    refine ⟨⟨ρ, ⟨s, hρ, h.symm ▸ hσ⟩⟩, ?_⟩
    exact Subtype.ext h
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)).symm.trans
    (Nat.card_sigma (β := F))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a395616_R1.H2 := by
  intro count first rest
  have lim := Tendsto.add first rest
  rw [sub_add_cancel] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  let g (ρ : Equiv.Perm (ZMod (2^n))) :=
      Nat.card {s : ZMod (2^n) // ρ 0 = 0 ∧ Good n ((Equiv.subRight s).trans ρ)}
  change ((∑ ρ, min (g ρ) 1 : ℕ) : ℝ) / (A016031 n : ℝ) +
      ((∑ ρ, (g ρ - 1) : ℕ) : ℝ) / (A016031 n : ℝ) = (a n : ℝ) / (A016031 n : ℝ)
  have hn : (∑ ρ, min (g ρ) 1) + (∑ ρ, (g ρ - 1)) = a n := by
    rw [← Finset.sum_add_distrib, count n]
    exact Finset.sum_congr rfl fun ρ _ => show min (g ρ) 1 + (g ρ - 1) = g ρ by omega
  rw [← add_div, ← Nat.cast_add, hn]

end OMA.R_oeis_a395616_R1_H2_R1
