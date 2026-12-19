import OMAStatements.S_mo_212943
import Mathlib
open OMA.S_mo_212943

theorem OMA.solution : type_of% @OMA.S_mo_212943.main := by
  intro n hn
  have e : Equivalence (rel n) := by
    constructor
    · intro p
      exact ⟨rfl, fun _ => 0, by simp⟩
    · rintro p q ⟨h,k,hk⟩
      refine ⟨h.symm, fun i => -k i, fun i => ?_⟩
      rw [hk i, Int.cast_neg]; ring
    · rintro p q s ⟨h,k,hk⟩ ⟨g,l,hl⟩
      refine ⟨h.trans g, fun i => k i + l i, fun i => ?_⟩
      rw [hl i, hk i, Int.cast_add]; ring
  refine ⟨e, ?_, ?_, ?_⟩
  · intro p q
    exact ⟨fun h => @Quotient.exact _ ⟨rel n, e⟩ p q h, Quot.sound⟩
  · intro u v
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Complex.I_sq]; ring
  · rintro ⟨f,h⟩
    let p : V n × V n := (0,0)
    let q : V n × V n := (0,fun _ => 1)
    have eq : Quot.mk (rel n) p = Quot.mk (rel n) q := Quot.sound ⟨rfl, fun _ => 1, by simp [p,q]⟩
    have he := (h p).symm.trans ((congrArg f eq).trans (h q))
    have hi := congrArg (fun z : (Fin n → ℂ) × (Fin n → ℂ) => z.2 ⟨0,hn⟩) he
    simpa [p,q,wick,Complex.I_ne_zero.symm] using hi
