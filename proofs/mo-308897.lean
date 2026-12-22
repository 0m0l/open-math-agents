import OMAStatements.S_mo_308897
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Ring.Invertible

open OMA.S_mo_308897

namespace PicHelpers

private lemma cases₂ (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  generalize ha : σ 0 = a at h
  generalize hb : σ 1 = b at h
  fin_cases a <;> fin_cases b
  · exact (h rfl).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact ha
    · exact hb
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · exact ha.trans (by decide)
    · exact hb.trans (by decide)
  · exact (h rfl).elim

private def char₂ {k : Type} [Field k] (e : kˣ) (he : e * e = 1) :
    Equiv.Perm (Fin 2) →* kˣ where
  toFun σ := if σ 0 = 0 then 1 else e
  map_one' := by simp
  map_mul' σ τ := by
    rcases cases₂ σ with rfl | rfl <;> rcases cases₂ τ with rfl | rfl <;>
      simp [he]

variable {P E : Type} [AddCommGroup P] [Ring E] [StarRing E]

private lemma fixed (x : s2Invariants P E) :
    x.val.2.1 = x.val.1 ∧ star x.val.2.2 = x.val.2.2 := by
  have h := x.property (Equiv.swap 0 1)
  simp [s2Act] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun z : P × P × E => z.2.2) h⟩

private lemma diag (y : P × selfAdjoint E) :
    picPullback P E y ∈ s2Invariants P E := by
  intro σ
  have h : star y.2.val = y.2.val := y.2.property
  simp [s2Act, picPullback, h]

private def iso (P E : Type) [AddCommGroup P] [Ring E] [StarRing E] :
    s2Invariants P E ≃+ P × selfAdjoint E where
  toFun x := (x.val.1, ⟨x.val.2.2, (fixed x).2⟩)
  invFun y := ⟨picPullback P E y, diag y⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Prod.ext (fixed x).1.symm rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma decomp [Invertible (2 : E)] (x : E) :
    ∃! p : selfAdjoint E × skewAdjoint E, (p.1 : E) + (p.2 : E) = x := by
  have half (a : E) : ⅟(2 : E) * (a + a) = a := by
    rw [← two_mul, invOf_mul_cancel_left]
  have hs (a : E) : star (⅟(2 : E) * a) = ⅟(2 : E) * star a := by
    have hc : Commute (star a) (2 : E) := by
      show star a * 2 = 2 * star a
      rw [mul_two, two_mul]
    have ht : IsSelfAdjoint (2 : E) := by simp
    rw [star_mul, ht.invOf.star_eq, hc.invOf_right.eq]
  let u : selfAdjoint E := ⟨⅟(2 : E) * (x + star x), by
    change star _ = _
    rw [hs, star_add, star_star, add_comm]⟩
  let v : skewAdjoint E := ⟨⅟(2 : E) * (x - star x), by
    change star _ = -_
    rw [hs, star_sub, star_star, ← neg_sub x, mul_neg]⟩
  refine ⟨(u, v), ?_, ?_⟩
  · change ⅟(2 : E) * (x + star x) + ⅟(2 : E) * (x - star x) = x
    rw [← mul_add, add_add_sub_cancel, half]
  · rintro ⟨a,b⟩ rfl
    have ha : star a.val = a.val := a.property
    have hb : star b.val = -b.val := b.property
    apply Prod.ext
    · apply Subtype.ext
      change a.val = ⅟(2 : E) * ((a.val + b.val) + star (a.val + b.val))
      rw [star_add, ha, hb, add_add_add_comm, add_neg_cancel, add_zero, half]
    · apply Subtype.ext
      change b.val = ⅟(2 : E) * ((a.val + b.val) - star (a.val + b.val))
      rw [star_add, ha, hb, sub_eq_add_neg, neg_add, neg_neg, add_add_add_comm,
        add_neg_cancel, zero_add, half]

end PicHelpers

open PicHelpers

theorem OMA.solution : type_of% @OMA.S_mo_308897.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P E _ _ _
    refine ⟨?_, ?_, ?_, ⟨iso P E⟩⟩
    · intro σ τ x
      rcases cases₂ σ with rfl | rfl <;> rcases cases₂ τ with rfl | rfl <;>
        simp [s2Act]
    · intro x
      simp [s2Act]
    · intro σ x y
      dsimp [s2Act]
      split_ifs <;> simp
  · intro P E _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y z h
      exact Prod.ext (congrArg (fun x : P × P × E => x.1) h)
        (Subtype.ext (congrArg (fun x : P × P × E => x.2.2) h))
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact diag y
      · intro hx
        let z : s2Invariants P E := ⟨x, hx⟩
        exact ⟨iso P E z, congrArg Subtype.val ((iso P E).symm_apply_apply z)⟩
    · intro y
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change y.2.val + star y.2.val = y.2.val + y.2.val
      rw [show star y.2.val = y.2.val from y.2.property]
    · rintro ⟨a,b,c⟩
      simp [picPullback, picNorm, s2Act, add_comm a b]
  · intro k _ h
    constructor
    · refine ⟨1, char₂ (-1 : kˣ) (by simp), ?_⟩
      intro he
      have hn : (1 : k) = -1 := by
        simpa [char₂] using congrArg
          (fun f : Equiv.Perm (Fin 2) →* kˣ => (f (Equiv.swap 0 1) : k)) he
      apply h
      rw [← one_add_one_eq_two]
      exact (congrArg (· + (1 : k)) hn).trans (neg_add_cancel _)
    · intro e he
      refine ⟨char₂ e he, by simp [char₂, he], ?_⟩
      intro χ hχ
      apply MonoidHom.ext
      intro σ
      rcases cases₂ σ with rfl | rfl
      · simp
      · simpa [char₂] using mul_right_cancel (hχ.trans he.symm)
  · intro E _ _ _ x
    exact decomp x
