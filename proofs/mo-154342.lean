import OMAStatements.S_mo_154342
import Mathlib

namespace OMA.Aux154342

open OMA.S_mo_154342

theorem iso_symm {S : Type} {q r : Op S} (h : Isotopic q r) : Isotopic r q := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨a.symm, b.symm, c.symm, fun x y => ?_⟩
  have := h (a.symm x) (b.symm y)
  simp only [Equiv.apply_symm_apply] at this
  rw [← this, Equiv.symm_apply_apply]

theorem iso_trans {S : Type} {q r s : Op S} (h : Isotopic q r) (h' : Isotopic r s) :
    Isotopic q s := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  refine ⟨a.trans a', b.trans b', c.trans c', fun x y => ?_⟩
  simp only [Equiv.trans_apply]
  rw [h, h']

def T {S : Type} (q : Op S) : Op S := fun x y => q y x

theorem group_transpose {S : Type} (q : Op S) (g : Group S) (h : Isotopic q g.mul) :
    Isotopic (T q) g.mul := by
  letI := g
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨b.trans (Equiv.inv S), a.trans (Equiv.inv S), c.trans (Equiv.inv S), fun x y => ?_⟩
  have hx := h y x
  change (c (q y x))⁻¹ = (b x)⁻¹ * (a y)⁻¹
  rw [← mul_inv_rev]
  congr 1

def Pfree {S : Type} (q : Op S) : Prop :=
  ∃ r, ∀ r2 c1 c2, r2 ≠ r → c1 ≠ c2 → ¬ (q r c1 = q r2 c2 ∧ q r c2 = q r2 c1)

theorem pfree_iso {S : Type} {q r : Op S} (h : Isotopic q r) (hp : Pfree q) : Pfree r := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨r0, hr0⟩ := hp
  refine ⟨a r0, fun r2 c1 c2 hr hc hh => ?_⟩
  apply hr0 (a.symm r2) (b.symm c1) (b.symm c2)
  · intro e; apply hr; rw [← e]; simp
  · intro e; apply hc; simpa using e
  · constructor
    · apply c.injective
      rw [h, h]; simpa using hh.1
    · apply c.injective
      rw [h, h]; simpa using hh.2

def L : Op (Fin 6) := ![![2, 5, 1, 0, 3, 4], ![4, 0, 5, 3, 2, 1], ![0, 4, 2, 1, 5, 3],
  ![5, 1, 3, 2, 4, 0], ![1, 3, 4, 5, 0, 2], ![3, 2, 0, 4, 1, 5]]

theorem L_latin : Latin L := by
  unfold Latin; decide

theorem LT_latin : Latin (T L) := by
  unfold Latin T; decide

theorem L_free : Pfree L := by
  unfold Pfree; decide

theorem LT_not_free : ¬ Pfree (T L) := by
  unfold Pfree T; decide

theorem L_not_iso : ¬ Isotopic L (T L) := fun h => LT_not_free (pfree_iso h L_free)

def lhs : Term := .app 2 (.app 1 (.var 0) (.var 1)) (.var 2)
def rhs : Term := .app 3 (.app 0 (.var 1) (.var 0)) (.var 2)
def cs : List Constraint := [.eqn lhs rhs, .neIso 0 1]

def model : ℕ → Op (Fin 6) := fun i => if i = 1 then T L else L

end OMA.Aux154342

open OMA.S_mo_154342 OMA.Aux154342 in
theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨cs, ?_, ⟨Fin 6, model, ?_⟩, ?_⟩
  · intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨by decide, ?_, by decide⟩
      decide
    · exact ⟨by decide, trivial⟩
  · refine ⟨⟨0⟩, fun i => ?_, ?_⟩
    · unfold model; split_ifs
      · exact LT_latin
      · exact L_latin
    · intro c hc
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · intro v
        simp [lhs, rhs, Term.eval, model, T]
      · show ¬ Isotopic (model 0) (model 1)
        simpa [model] using L_not_iso
  · intro S q ⟨⟨s0⟩, hlat, hc⟩
    refine ⟨.eqn lhs rhs, by simp [cs], 0, by simp [Constraint.ops, lhs, rhs, Term.ops], ?_⟩
    rintro ⟨g, hg⟩
    have hne : ¬ Isotopic (q 0) (q 1) := hc (.neIso 0 1) (by simp [cs])
    have heq := hc (.eqn lhs rhs) (by simp [cs])
    have h1T : Isotopic (q 1) (T (q 0)) := by
      let f := Equiv.ofBijective _ ((hlat 2).2 s0)
      let k := Equiv.ofBijective _ ((hlat 3).2 s0)
      refine ⟨Equiv.refl S, Equiv.refl S, f.trans k.symm, fun x y => ?_⟩
      have := heq (fun n => if n = 0 then x else if n = 1 then y else s0)
      simp only [lhs, rhs, Term.eval] at this
      simp only [Equiv.trans_apply, Equiv.refl_apply, T]
      rw [Equiv.symm_apply_eq]
      simpa [f, k] using this
    exact hne (iso_trans hg (iso_symm (iso_trans h1T (group_transpose _ g hg))))
