import OMAStatements.S_mo_223844
import Mathlib
namespace OMA.P_mo_223844
open OMA.S_mo_223844

/-- From the curve to the axis. -/
def fC {k : Type} [Field k] (p n : ℕ) (z : k × k) : k × k := (z.1, z.2 ^ p - z.1 ^ n)
/-- From the axis to the curve. -/
def gC {k : Type} [Field k] (p n : ℕ) (z : k × k) : k × k := (z.1 ^ p, z.1 ^ n + z.2)

variable {k : Type} [Field k] (p n : ℕ) [Fact p.Prime] [CharP k p]

lemma adm_f : admissible (k := k) p n true false (fC p n) := by
  refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), fun z => ?_⟩
  simp [locus, fC, sub_eq_zero]

lemma adm_g : admissible (k := k) p n false true (gC p n) := by
  refine ⟨Poly.pow Poly.fst p, Poly.add (Poly.pow Poly.fst n) Poly.snd, fun z => ?_⟩
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [locus, gC, if_true, Bool.false_eq_true, if_false]
  rw [add_pow_char, ← pow_mul, ← pow_mul, mul_comm n p]
  constructor
  · intro h
    have : z.2 ^ p = 0 := by linear_combination h
    exact pow_eq_zero_iff hp |>.mp this
  · intro h; rw [h, zero_pow hp, add_zero]

lemma gf : gC (k := k) p n ∘ fC p n = fr p := by
  funext z; simp [gC, fC, fr]

lemma fg : fC (k := k) p n ∘ gC p n = fr p := by
  funext z
  simp only [Function.comp, gC, fC, fr, add_pow_char, ← pow_mul, mul_comm n p]
  congr 1; ring

lemma pull_equiv (K : Type) [Field K] (V : Bool → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (T : Theory k K p n V) : Nonempty (V false ≃ₗ[K] V true) := by
  have bij : ∀ (i : Bool) (φ : k × k → k × k) (_ : φ = fr p) (c : admissible p n i i φ),
      Function.Bijective (T.pull c) := by
    intro i φ hφ c; subst hφ; exact T.frobenius c
  have hfr : ∀ i, admissible (k := k) p n i i (fr p) := by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    intro i
    refine ⟨Poly.pow Poly.fst p, Poly.pow Poly.snd p, fun z => ?_⟩
    cases i
    · simp only [locus, fr, Bool.false_eq_true, if_false]
      exact pow_eq_zero_iff hp
    · simp only [locus, fr, if_true]
      rw [show (z.1 ^ p) ^ n = (z.1 ^ n) ^ p by rw [← pow_mul, ← pow_mul, mul_comm]]
      exact ⟨fun h => frobenius_inj k p (by simpa [frobenius_def] using h), fun h => by rw [h]⟩
  have c1 : admissible (k := k) p n true true (gC p n ∘ fC p n) := (gf (k := k) p n).symm ▸ hfr true
  have c2 : admissible (k := k) p n false false (fC p n ∘ gC p n) :=
    (fg (k := k) p n).symm ▸ hfr false
  have e1 := T.comp (adm_f p n) (adm_g p n) c1
  have e2 := T.comp (adm_g p n) (adm_f p n) c2
  have b1 := bij true _ (gf p n) c1
  have b2 := bij false _ (fg p n) c2
  refine ⟨LinearEquiv.ofBijective (T.pull (adm_f p n)) ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply b2.1
    rw [← e2, ← e2, hxy]
  · intro v
    obtain ⟨w, hw⟩ := b1.2 v
    exact ⟨T.pull (adm_g p n) w, by rw [e1, hw]⟩

end OMA.P_mo_223844

open OMA.S_mo_223844 OMA.P_mo_223844 in
/-- In characteristic p the maps (x,y) ↦ (x, y^p - x^n) and (s,t) ↦ (s^p, s^n + t) between the curve
y^p = x^n and the axis compose (both ways) to Frobenius, so pullback identifies V false ≅ V true. -/
theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n _ _ A B _ _ _ _ TA TB ⟨e⟩
  obtain ⟨eA⟩ := pull_equiv p n K A TA
  obtain ⟨eB⟩ := pull_equiv p n K B TB
  exact ⟨eA.symm.trans (e.trans eB)⟩
