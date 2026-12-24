import OMAReductions.R_arxiv_2206_15373_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2206_15373_R1_H2_R1_H3

open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 4)

def Dual (x : E) : Prop :=
  ∀ y : E, (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) → ∃ k : ℤ, ⟪x, y⟫ = (k : ℝ)

noncomputable def pt (h : E) (b : Bool) (m : Fin 4 → ℤ) : E :=
  WithLp.toLp 2 (fun i => (m i : ℝ)) + (if b then h else 0)

theorem inner4 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  ring

theorem pt_false (h : E) (m : Fin 4 → ℤ) (i : Fin 4) : pt h false m i = m i := by
  simp [pt]

theorem pt_true (h : E) (hh : ∀ i, h i = 1 / 2) (m : Fin 4 → ℤ) (i : Fin 4) :
    pt h true m i = m i + 1 / 2 := by
  simp [pt, hh]

theorem pt_dual (h : E) (hh : ∀ i, h i = 1 / 2) (b : Bool) (m : Fin 4 → ℤ) :
    Dual (pt h b m) := by
  rintro y ⟨a, ⟨r, hr⟩, hy⟩
  rw [inner4]
  simp only [hy]
  have hr' : (a 0 : ℝ) + a 1 + a 2 + a 3 = r + r := by
    rw [Fin.sum_univ_four] at hr
    exact_mod_cast hr
  cases b
  · refine ⟨m 0 * a 0 + m 1 * a 1 + m 2 * a 2 + m 3 * a 3, ?_⟩
    simp only [pt_false]
    push_cast
    ring
  · refine ⟨m 0 * a 0 + m 1 * a 1 + m 2 * a 2 + m 3 * a 3 + r, ?_⟩
    simp only [pt_true h hh]
    push_cast
    linear_combination (1 / 2 : ℝ) * hr'

theorem dual_pt (h : E) (hh : ∀ i, h i = 1 / 2) (x : E) (hx : Dual x) :
    ∃ b m, pt h b m = x := by
  have key : ∀ a : Fin 4 → ℤ, Even (a 0 + a 1 + a 2 + a 3) →
      ∃ k : ℤ, x 0 * a 0 + x 1 * a 1 + x 2 * a 2 + x 3 * a 3 = (k : ℝ) := by
    intro a ha
    obtain ⟨k, hk⟩ := hx (WithLp.toLp 2 (fun i => (a i : ℝ)))
      ⟨a, by rwa [Fin.sum_univ_four], fun i => rfl⟩
    rw [inner4] at hk
    exact ⟨k, hk⟩
  obtain ⟨k1, h1⟩ := key ![1, 1, 0, 0] (by decide)
  obtain ⟨k2, h2⟩ := key ![1, -1, 0, 0] (by decide)
  obtain ⟨k3, h3⟩ := key ![1, 0, -1, 0] (by decide)
  obtain ⟨k4, h4⟩ := key ![1, 0, 0, -1] (by decide)
  simp at h1 h2 h3 h4
  obtain ⟨n, hn | hn⟩ := Int.even_or_odd' (k1 + k2)
  · have hn' : (k1 : ℝ) + k2 = 2 * n := by exact_mod_cast hn
    refine ⟨false, ![n, n - k2, n - k3, n - k4], ?_⟩
    ext i
    rw [pt_false]
    fin_cases i <;> simp <;> linarith
  · have hn' : (k1 : ℝ) + k2 = 2 * n + 1 := by exact_mod_cast hn
    refine ⟨true, ![n, n - k2, n - k3, n - k4], ?_⟩
    ext i
    rw [pt_true h hh]
    fin_cases i <;> simp <;> linarith

theorem pt_inj (h : E) (hh : ∀ i, h i = 1 / 2) {b b' : Bool} {m m' : Fin 4 → ℤ}
    (e : pt h b m = pt h b' m') : b = b' ∧ m = m' := by
  have e' : ∀ i, pt h b m i = pt h b' m' i := fun i => by rw [e]
  cases b <;> cases b' <;> simp only [pt_false, pt_true h hh] at e'
  · exact ⟨rfl, funext fun i => by exact_mod_cast e' i⟩
  · exfalso
    have h0 : (2 * m 0 : ℝ) = 2 * m' 0 + 1 := by linarith [e' 0]
    have h1 : 2 * m 0 = 2 * m' 0 + 1 := by exact_mod_cast h0
    omega
  · exfalso
    have h0 : (2 * m 0 + 1 : ℝ) = 2 * m' 0 := by linarith [e' 0]
    have h1 : 2 * m 0 + 1 = 2 * m' 0 := by exact_mod_cast h0
    omega
  · exact ⟨rfl, funext fun i => by
      have := e' i
      have h2 : (m i : ℝ) = m' i := by linarith
      exact_mod_cast h2⟩

theorem hasSum_fin_prod {ι β : Type*} [Fintype ι] [DecidableEq ι] (F : ι × β → ℝ) (S : ι → ℝ)
    (hS : ∀ b, HasSum (fun m => F (b, m)) (S b)) : HasSum F (∑ b, S b) := by
  have h1 : ∀ b ∈ (Finset.univ : Finset ι),
      HasSum (fun p : ι × β => if p.1 = b then F p else 0) (S b) := by
    intro b _
    have hinj : Function.Injective (fun m : β => (b, m)) := fun m m' e => (Prod.mk.inj e).2
    rw [← hinj.hasSum_iff]
    · simpa [Function.comp_def] using hS b
    · rintro ⟨c, m⟩ hc
      rw [if_neg]
      rintro rfl
      exact hc ⟨m, rfl⟩
  have h2 := hasSum_sum h1
  simpa using h2

theorem key (G : E × E → ℂ) (h : E) (hh : ∀ i, h i = 1 / 2)
    (S : Bool × Bool → ℝ)
    (hS : ∀ c : Bool × Bool, HasSum (fun m : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      (G (pt h c.1 m.1, pt h c.2 m.2)).re) (S c)) :
    HasSum (fun w : {w : E × E // Dual w.1 ∧ Dual w.2} => (G w.1).re) (∑ c, S c) := by
  let φ : (Bool × Bool) × ((Fin 4 → ℤ) × (Fin 4 → ℤ)) → {w : E × E // Dual w.1 ∧ Dual w.2} :=
    fun p => ⟨(pt h p.1.1 p.2.1, pt h p.1.2 p.2.2), pt_dual h hh _ _, pt_dual h hh _ _⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨b, c⟩, m, n⟩ ⟨⟨b', c'⟩, m', n'⟩ e
      have e1 := congrArg Subtype.val e
      obtain ⟨rfl, rfl⟩ := pt_inj h hh (congrArg Prod.fst e1)
      obtain ⟨rfl, rfl⟩ := pt_inj h hh (congrArg Prod.snd e1)
      rfl
    · rintro ⟨⟨x, y⟩, hx, hy⟩
      obtain ⟨b, m, rfl⟩ := dual_pt h hh x hx
      obtain ⟨c, n, rfl⟩ := dual_pt h hh y hy
      exact ⟨((b, c), (m, n)), rfl⟩
  rw [← (Equiv.ofBijective φ hφ).hasSum_iff]
  exact hasSum_fin_prod _ S hS

end OMA.P_arxiv_2206_15373_R1_H2_R1_H3

open OMA.P_arxiv_2206_15373_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_arxiv_2206_15373_R1_H2_R1.H3 := by
  intro G h hh hs
  have hne : h ≠ 0 := by
    intro e
    have := hh 0
    rw [e] at this
    norm_num at this
  have hk := key G h hh
    (fun c => (∑' m : (Fin 4 → ℤ) × (Fin 4 → ℤ), G (pt h c.1 m.1, pt h c.2 m.2)).re) (by
      rintro ⟨b, c⟩
      refine Complex.hasSum_re (Summable.hasSum ?_)
      have := hs (if b then h else 0, if c then h else 0) (by
        cases b <;> cases c <;> simp)
      exact this)
  refine ⟨hk.summable, hk.tsum_eq.trans ?_⟩
  rw [Finset.sum_insert (by simp [hne, hne.symm]), Finset.sum_insert (by simp [hne, hne.symm]),
    Finset.sum_insert (by simp [hne, hne.symm]), Finset.sum_singleton]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pt, if_true, Bool.false_eq_true, if_false]
  ring
