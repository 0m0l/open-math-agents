import OMAStatements.S_mo_178061
import Mathlib

-- Problem: mo-178061
-- Upstream: https://mathoverflow.net/questions/178061
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_178061
open OMA.S_mo_178061

lemma degree {m : ℕ} (D : Fin m → ℤ) : sumFin D = ∑ i, D i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, Fin.sum_univ_succ, ih]

lemma trivialStep {G : Type} (g : Grp G) (H : G → Prop)
    (hc : ∀ a b, H a → H b → g.mul a b = g.mul b a)
    (x : G) (hx : DerivedStep g H x) : x = g.one := by
  have rightInv (a : G) : g.mul a (g.inv a) = g.one := by
    calc
      _ = g.mul (g.mul (g.inv (g.inv a)) (g.inv a)) (g.mul a (g.inv a)) := by
        rw [g.inv_mul, g.one_mul]
      _ = g.one := by
        rw [g.mul_assoc, ← g.mul_assoc (g.inv a), g.inv_mul, g.one_mul, g.inv_mul]
  induction hx with
  | one => rfl
  | @comm a b ha hb =>
    unfold OMA.S_mo_178061.comm
    rw [hc a b ha hb, g.mul_assoc b a, rightInv, g.mul_assoc, g.one_mul, rightInv]
  | mul _ _ ih ik => rw [ih, ik, g.one_mul]
  | inv _ ih =>
    rw [ih]
    have h := g.inv_mul g.one
    have e : ∀ a, g.mul a g.one = a := by
      intro a
      calc
        _ = g.mul a (g.mul (g.inv a) a) := by rw [g.inv_mul]
        _ = a := by rw [← g.mul_assoc, rightInv, g.one_mul]
    rwa [e] at h

lemma rotations (x : Bool × Fin 3) (hx : derivedSeries s3Grp 1 x) : x.1 = false := by
  change DerivedStep s3Grp (derivedSeries s3Grp 0) x at hx
  induction hx with
  | one => rfl
  | comm => exact (by decide : ∀ a b, (comm s3Grp a b).1 = false) _ _
  | mul _ _ ih ik =>
    exact (by decide : ∀ a b : Bool × Fin 3, a.1 = false → b.1 = false → (s3Grp.mul a b).1 = false) _ _ ih ik
  | inv _ ih =>
    exact (by decide : ∀ a : Bool × Fin 3, a.1 = false → (s3Grp.inv a).1 = false) _ ih

end OMA.Aux_mo_178061

open OMA.S_mo_178061 OMA.Aux_mo_178061

theorem OMA.solution : type_of% @OMA.S_mo_178061.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m σ D hi hf hd
    let f := fun i => if i < σ i then D i else 0
    have e : ∀ i, D i = f i + f (σ i) := by
      intro i
      unfold f
      rw [hi, hd]
      rcases lt_or_gt_of_ne (hf i) with h | h <;> simp [h, not_lt_of_ge h.le]
    refine ⟨∑ i, f i, ?_⟩
    rw [degree, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib,
      two_mul]
    exact congrArg ((∑ i, f i) + ·) (Equiv.sum_comp (⟨σ, σ, hi, hi⟩ : Fin m ≃ Fin m) f)
  · intro m P h0 ha hn hz
    unfold LinEquiv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D
      convert h0 using 1
      funext i
      simp [divAdd, divNeg]
    · intro A B h
      convert hn _ h using 1
      funext i
      simp only [divAdd, divNeg]
      omega
    · intro A B C h k
      convert ha _ _ h k using 1
      funext i
      simp only [divAdd, divNeg]
      omega
    · intro A B h
      have t := hz _ h
      simp only [degree, divAdd, divNeg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at t ⊢
      omega
  · intro x y z h
    have a := mul_self_nonneg x
    have b := mul_self_nonneg y
    have c := mul_self_nonneg z
    exact ⟨mul_self_eq_zero.mp (by omega), mul_self_eq_zero.mp (by omega),
      mul_self_eq_zero.mp (by omega)⟩
  · exact ⟨(1,0), (0,1), (0,0), by decide⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro G g hc
      exact trivialStep g (derivedSeries g 0) (fun a b _ _ => hc a b)
    · exact trivialStep z2Grp (derivedSeries z2Grp 0)
        (fun a b _ _ => (by decide : ∀ a b, z2Grp.mul a b = z2Grp.mul b a) a b)
    · refine ⟨comm s3Grp (true,0) (false,1), DerivedStep.comm ?_ ?_, by decide⟩ <;> trivial
    · apply trivialStep s3Grp (derivedSeries s3Grp 1)
      intro a b ha hb
      exact (by decide : ∀ a b : Bool × Fin 3, a.1 = false → b.1 = false →
        s3Grp.mul a b = s3Grp.mul b a) a b (rotations a ha) (rotations b hb)
