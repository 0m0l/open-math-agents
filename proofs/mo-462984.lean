import OMAStatements.S_mo_462984
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

open OMA.S_mo_462984

namespace OMA.Mo462984Helper

private theorem cast_section {M : Type} {E : M → Type} (σ : ∀ p, E p)
    {p q : M} (h : p = q) : (h ▸ σ p) = σ q := by
  cases h
  rfl

private theorem cast_transport {M : Type} {E : M → Type}
    (f : M → M) (u : ∀ p, E (f p)) {p q : M} (h : p = q)
    (k : f p = f q) : (k ▸ u p) = u q := by
  cases h
  rfl

private theorem mixed {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {P Pi Q Qi : ℝ → A} {X Y : A}
    (hP : P 0 = 1) (hPi : Pi 0 = 1) (hQ : Q 0 = 1) (hQi : Qi 0 = 1)
    (hinv : ∀ t, Pi t * P t = 1)
    (dPi : HasDerivAt Pi X 0) (dP : HasDerivAt P (-X) 0)
    (dQi : HasDerivAt Qi Y 0) (dQ : HasDerivAt Q (-Y) 0) :
    ∃ ds : ℝ → A, (∀ t, HasDerivAt (fun s => commFlow P Pi Q Qi t s) (ds t) 0) ∧
      HasDerivAt ds (X * Y - Y * X) 0 := by
  refine ⟨fun t => Pi t * Y * P t + -Y, ?_, ?_⟩
  · intro t
    change HasDerivAt ((fun s => Pi t * Qi s * P t) * Q) _ 0
    simpa [hQ, hQi, hinv, mul_neg] using
      (((dQi.const_mul (Pi t)).mul_const (P t)).mul dQ)
  · change HasDerivAt (((fun t => Pi t * Y) * P) + fun _ => -Y) _ 0
    simpa [hP, hPi, mul_neg, sub_eq_add_neg] using
      (HasDerivAt.add ((dPi.mul_const Y).mul dP) (hasDerivAt_const (0 : ℝ) (-Y)))

end OMA.Mo462984Helper

open OMA.Mo462984Helper

theorem OMA.solution : type_of% @OMA.S_mo_462984.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M E _ _ θ hθ0 hθadd hθinv P hP0 hPadd
    let T := sectionTransport θ hθinv P
    have happly (t : ℝ) (p : M) (σ : ∀ q, E q) :
        T t σ (θ t p) = P t p (σ p) := by
      have h : θ (-t) (θ t p) = p := by simpa using hθinv (-t) p
      exact cast_transport (θ t) (fun q => P t q (σ q)) h (hθinv t (θ t p))
    have hcomp (s t : ℝ) : (T s).comp (T t) = T (s + t) := by
      apply LinearMap.ext
      intro σ
      funext q
      rw [← hθinv (s + t) q]
      let p := θ (-(s + t)) q
      change T s (T t σ) (θ (s + t) p) = T (s + t) σ (θ (s + t) p)
      calc
        _ = (hθadd s t p).symm ▸ T s (T t σ) (θ s (θ t p)) :=
          (cast_section (T s (T t σ)) (hθadd s t p).symm).symm
        _ = (hθadd s t p).symm ▸ P s (θ t p) (P t p (σ p)) := by
          rw [happly, happly]
        _ = P (s + t) p (σ p) := (hPadd s t p (σ p)).symm
        _ = _ := (happly (s + t) p σ).symm
    have hunit : T 0 = LinearMap.id := by
      apply LinearMap.ext
      intro σ
      funext q
      change T 0 σ q = σ q
      rw [← hθ0 q]
      change T 0 σ (θ 0 q) = σ (θ 0 q)
      rw [happly, hP0]
      exact cast_section σ (hθ0 q).symm
    refine ⟨happly, hcomp, hunit, ?_, ?_⟩
    · change ∀ t, (T (-t)).comp (T t) = LinearMap.id ∧
        (T t).comp (T (-t)) = LinearMap.id
      intro t
      simp only [hcomp, neg_add_cancel, add_neg_cancel, hunit, and_self]
    · intros
      rfl
  · intro A _ _ P Pi X d hP hPi hinv dPi dP
    have hprod : HasDerivAt (fun t => Pi t * P t) (X + d) 0 := by
      change HasDerivAt (Pi * P) _ 0
      simpa [hP, hPi] using dPi.mul dP
    have heq : (fun t => Pi t * P t) = fun _ => 1 := funext hinv
    rw [heq] at hprod
    exact eq_neg_of_add_eq_zero_right (hprod.unique (hasDerivAt_const 0 (1 : A)))
  · intro A _ _ P Pi Q Qi X Y hP hPi hQ hQi hinv dPi dP dQi dQ
    exact mixed hP hPi hQ hQi hinv dPi dP dQi dQ
  · intro A _ _ P Pi Q Qi R X Y Z hP hPi hQ hQi hR hinv dPi dP dQi dQ dR
    obtain ⟨ds, hds, dds⟩ := mixed hP hPi hQ hQi hinv dPi dP dQi dQ
    refine ⟨fun t => ds t + t • (-Z), ?_, ?_⟩
    · intro t
      have dRt : HasDerivAt (fun s => R (t * s)) (t • (-Z)) 0 := by
        exact HasDerivAt.scomp_of_eq 0 dR (hasDerivAt_const_mul t) (mul_zero t).symm
      change HasDerivAt ((fun s => R (t * s)) * fun s => commFlow P Pi Q Qi t s) _ 0
      simpa [commFlow, hQ, hQi, hinv, hR, add_comm] using dRt.mul (hds t)
    · change HasDerivAt (ds + fun t => t • (-Z)) _ 0
      simpa [sub_eq_add_neg] using
        (HasDerivAt.add dds ((hasDerivAt_id' (0 : ℝ)).smul_const (-Z)))
