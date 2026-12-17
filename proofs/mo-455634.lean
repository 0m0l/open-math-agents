import OMAStatements.S_mo_455634
import Mathlib

open OMA.S_mo_455634 unitInterval

namespace M455634

abbrev E := I × Bool

def p : E → I := Prod.fst

theorem hur : IsHurewiczFibration p := by
  refine ⟨continuous_fst, fun Y _ H h hH hh hph => ?_⟩
  refine ⟨fun z => (H z, (h z.1).2),
    hH.prodMk ((continuous_snd.comp hh).comp continuous_fst), fun y => ?_, fun z => rfl⟩
  exact Prod.ext (hph y).symm rfl

noncomputable def dd (y t : ℝ) : ℝ := max |2 * y - 1| (t / 2)

theorem dd_nonneg (y t : ℝ) : 0 ≤ dd y t := le_trans (abs_nonneg _) (le_max_left _ _)

theorem dd_le (y t : I) : dd y t ≤ 1 := by
  unfold dd
  have hy0 := y.2.1; have hy1 := y.2.2; have ht0 := t.2.1; have ht1 := t.2.2
  apply max_le
  · rw [abs_le]; constructor <;> linarith
  · linarith

noncomputable def lo (y t : I) : I :=
  ⟨1/2 - dd y t / 2, by constructor <;> linarith [dd_nonneg y t, dd_le y t]⟩

noncomputable def hi (y t : I) : I :=
  ⟨1/2 + dd y t / 2, by constructor <;> linarith [dd_nonneg y t, dd_le y t]⟩

theorem cont_dd : Continuous (fun z : I × I => dd z.1 z.2) := by
  unfold dd; fun_prop

theorem cont_lo : Continuous (fun z : I × I => lo z.1 z.2) :=
  Continuous.subtype_mk (by have := cont_dd; fun_prop) _

theorem cont_hi : Continuous (fun z : I × I => hi z.1 z.2) :=
  Continuous.subtype_mk (by have := cont_dd; fun_prop) _

noncomputable def Hf (z : (Fin 1 → I) × I) : SP 2 I :=
  Quotient.mk _ ![lo (z.1 0) z.2, hi (z.1 0) z.2]

theorem cont_Hf : Continuous Hf := by
  apply continuous_quotient_mk'.comp
  apply continuous_pi
  intro i
  have h0 : Continuous (fun z : (Fin 1 → I) × I => (z.1 0, z.2)) := by fun_prop
  fin_cases i
  · exact cont_lo.comp h0
  · exact cont_hi.comp h0

def hf (y : Fin 1 → I) : SP 2 E :=
  Quotient.mk _ ![((y 0), false), (σ (y 0), true)]

theorem cont_hf : Continuous hf := by
  apply continuous_quotient_mk'.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 0).prodMk continuous_const
  · exact (continuous_symm.comp (continuous_apply 0)).prodMk continuous_const

theorem cond (y : Fin 1 → I) : spMap 2 p (hf y) = Hf (y, 0) := by
  show Quotient.mk _ (p ∘ ![((y 0), false), (σ (y 0), true)]) = Quotient.mk _ _
  apply Quotient.sound
  have hy0 := (y 0).2.1; have hy1 := (y 0).2.2
  by_cases h : ((y 0 : I) : ℝ) ≤ 1/2
  · refine ⟨1, ?_⟩
    funext i
    fin_cases i
    · apply Subtype.ext
      simp [p, lo, dd, abs_of_nonpos (show 2 * ((y 0 : I) : ℝ) - 1 ≤ 0 by linarith)]
      rw [max_eq_left (by linarith)]; ring
    · apply Subtype.ext
      simp [p, hi, dd, abs_of_nonpos (show 2 * ((y 0 : I) : ℝ) - 1 ≤ 0 by linarith)]
      rw [max_eq_left (by linarith)]; ring
  · refine ⟨Equiv.swap 0 1, ?_⟩
    funext i
    fin_cases i
    · apply Subtype.ext
      simp [p, lo, dd, abs_of_pos (show 0 < 2 * ((y 0 : I) : ℝ) - 1 by linarith)]
      rw [max_eq_left (by linarith)]; ring
    · apply Subtype.ext
      simp [p, hi, dd, abs_of_pos (show 0 < 2 * ((y 0 : I) : ℝ) - 1 by linarith)]
      rw [max_eq_left (by linarith)]; ring

def b2r (b : Bool) : ℝ := if b then 1 else 0

def sigF (f : Fin 2 → E) : ℝ := (((f 0).1 : ℝ) - (f 1).1) * (b2r (f 0).2 - b2r (f 1).2)

theorem perm2 (π : Equiv.Perm (Fin 2)) : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  have hinj := π.injective
  rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h0 <;>
  rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1 | h1
  · exact absurd (hinj (h0.trans h1.symm)) (by decide)
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (hinj (h0.trans h1.symm)) (by decide)

theorem sigF_perm (f : Fin 2 → E) (π : Equiv.Perm (Fin 2)) : sigF (f ∘ π) = sigF f := by
  rcases perm2 π with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [sigF, h0, h1]
  · simp only [sigF, Function.comp, h0, h1]; ring

def sig : SP 2 E → ℝ :=
  Quotient.lift sigF (by rintro a b ⟨π, rfl⟩; exact (sigF_perm a π).symm)

theorem cont_b2r : Continuous b2r := continuous_of_discreteTopology

theorem cont_sig : Continuous sig := by
  apply Continuous.quotient_lift
  unfold sigF
  have := cont_b2r
  fun_prop

theorem sig_vals (z : SP 2 E) (a b : I) (hz : spMap 2 p z = Quotient.mk _ ![a, b]) :
    sig z = 0 ∨ sig z = (a : ℝ) - b ∨ sig z = (b : ℝ) - a := by
  induction z using Quotient.inductionOn with
  | h f =>
    have hz' : (spSetoid 2 I).r (p ∘ f) ![a, b] := Quotient.exact hz
    obtain ⟨π, hπ⟩ := hz'
    have e0 := congrFun hπ 0
    have e1 := congrFun hπ 1
    simp only [Function.comp, p, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    show sigF f = 0 ∨ sigF f = (a : ℝ) - b ∨ sigF f = (b : ℝ) - a
    unfold sigF
    rcases perm2 π with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0] at e0; rw [h1] at e1
      rw [e0, e1]
      cases (f 0).2 <;> cases (f 1).2 <;> simp [b2r]
    · rw [h0] at e0; rw [h1] at e1
      rw [e0, e1]
      cases (f 0).2 <;> cases (f 1).2 <;> simp [b2r] <;> ring_nf <;> simp

theorem not_serre : ¬ IsSerreFibration (spMap 2 p) := by
  rintro ⟨-, hS⟩
  obtain ⟨L, hLc, hL0, hLp⟩ := hS 1 Hf hf cont_Hf cont_hf cond
  let G : I → I → ℝ := fun y t => sig (L (fun _ => y, t))
  have hG : Continuous (fun z : I × I => G z.1 z.2) :=
    cont_sig.comp (hLc.comp (by fun_prop))
  have hvals : ∀ y t : I, G y t = 0 ∨ G y t = - dd y t ∨ G y t = dd y t := by
    intro y t
    rcases sig_vals (L (fun _ => y, t)) (lo y t) (hi y t) (by rw [hLp]; rfl) with h | h | h
    · exact Or.inl h
    · right; left; show sig (L (fun _ => y, t)) = _; rw [h]; simp [lo, hi]; ring
    · right; right; show sig (L (fun _ => y, t)) = _; rw [h]; simp [lo, hi]
  have hG0 : ∀ y : I, G y 0 = 1 - 2 * (y : ℝ) := by
    intro y
    show sig (L (fun _ => y, 0)) = _
    rw [hL0]
    show sigF _ = _
    simp [sigF, b2r]
    ring
  -- along y = 0 and y = 1, dd = 1
  have hd0 : ∀ t : I, dd 0 t = 1 := by
    intro t; unfold dd; have := t.2.2; rw [max_eq_left] <;> norm_num <;> linarith
  have hd1 : ∀ t : I, dd 1 t = 1 := by
    intro t; unfold dd; have := t.2.2; rw [max_eq_left] <;> norm_num <;> linarith
  -- an IVT helper: a continuous function on I with values in {0, -1, 1} is constant
  have ivt : ∀ g : I → ℝ, Continuous g → (∀ t, g t = 0 ∨ g t = -1 ∨ g t = 1) →
      g 0 = g 1 := by
    intro g hg hv
    have hpc : IsPreconnected (Set.range g) := isPreconnected_range hg
    have h01 := hpc.Icc_subset (Set.mem_range_self (0 : I)) (Set.mem_range_self (1 : I))
    have h10 := hpc.Icc_subset (Set.mem_range_self (1 : I)) (Set.mem_range_self (0 : I))
    by_contra hne
    have key : ∀ w : ℝ, w ∈ Set.uIcc (g 0) (g 1) → w ∈ Set.range g := by
      intro w hw
      rcases le_total (g 0) (g 1) with h | h
      · rw [Set.uIcc_of_le h] at hw; exact h01 hw
      · rw [Set.uIcc_of_ge h] at hw; exact h10 hw
    obtain ⟨t, ht⟩ := key (g 0 + (g 1 - g 0) / 4) (by
      rw [Set.mem_uIcc]
      rcases le_total (g 0) (g 1) with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith)
    rcases hv 0 with a | a | a <;> rcases hv 1 with b | b | b <;> rcases hv t with c | c | c <;>
      first
      | linarith
      | exact absurd (a.trans b.symm) hne
  have hA : G 0 1 = 1 := by
    have := ivt (fun t => G 0 t) (hG.comp (show Continuous (fun t : I => ((0 : I), t)) by fun_prop)) (fun t => by
      rcases hvals 0 t with h | h | h <;> simp [h, hd0])
    rw [← this, hG0]; simp
  have hB : G 1 1 = -1 := by
    have := ivt (fun t => G 1 t) (hG.comp (show Continuous (fun t : I => ((1 : I), t)) by fun_prop)) (fun t => by
      rcases hvals 1 t with h | h | h <;> simp [h, hd1])
    rw [← this, hG0]; norm_num
  -- along t = 1, |G| is 0 or at least 1/2
  have hdge : ∀ y : I, 1/2 ≤ dd y ((1 : I) : ℝ) := by
    intro y; unfold dd; refine le_trans ?_ (le_max_right _ _); simp
  have hpc : IsPreconnected (Set.range (fun y : I => G y 1)) :=
    isPreconnected_range (hG.comp (show Continuous (fun y : I => (y, (1 : I))) by fun_prop))
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.range (fun y : I => G y 1) := by
    have := hpc.Icc_subset (Set.mem_range_self (1 : I)) (Set.mem_range_self (0 : I))
    rwa [hB, hA] at this
  obtain ⟨y, hy⟩ := hsub (show (1/4 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  simp only at hy
  have := hdge y
  rcases hvals y 1 with h | h | h <;> rw [h] at hy <;> linarith

end M455634

open M455634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455634.main) := by
  intro hmain
  exact not_serre (hmain E I p hur 2)
