import OMAStatements.S_mo_117733

open OMA.S_mo_117733
open scoped Manifold
open Filter Topology

namespace OMA.P_mo_117733

lemma square_eq (x : Source) : x * x = 1 := by
  change Multiplicative.ofAdd (x.toAdd + x.toAdd) = Multiplicative.ofAdd 0
  congr 1
  ext i
  simp only [Finsupp.add_apply, Finsupp.zero_apply]
  generalize x.toAdd i = t
  fin_cases t <;> decide

lemma trivial_H1 : Subsingleton (Cohomology 1) := by
  have hz (x : Cohomology 1) : x = 0 := by
    induction x using groupCohomology.H1_induction_on with
    | h f =>
      have hf : f = 0 := by
        apply Subtype.ext
        funext g
        change f g = 0
        have hh := groupCohomology.cocycles₁_map_mul_of_isTrivial f g g
        rw [square_eq, groupCohomology.cocycles₁_map_one, ← two_smul ℝ] at hh
        exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)
      rw [hf, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

noncomputable def coordRep (n : ℕ) : Representations where
  toFun x := if x.toAdd n = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    change (if x.toAdd n + y.toAdd n = 0 then (1 : Circle) else -1) =
      (if x.toAdd n = 0 then 1 else -1) * (if y.toAdd n = 0 then 1 else -1)
    generalize x.toAdd n = a
    generalize y.toAdd n = b
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      apply Circle.ext <;> simp [h2, h10, Circle.coe_mul, Circle.coe_neg]

lemma coord_ne (n : ℕ) : coordRep n ≠ 1 := by
  intro h
  have hh := congrArg (fun b : Representations => b (Multiplicative.ofAdd
    (Finsupp.single n (1 : ZMod 2)))) h
  have hc : -(1 : Circle) = 1 := by simpa [coordRep] using hh
  exact Circle.neg_ne_self 1 hc

lemma char_ne (n : ℕ) : character (coordRep n) ≠ character 1 := by
  intro h
  obtain ⟨g, hg⟩ := Quotient.exact h
  apply coord_ne n
  apply MonoidHom.ext
  intro x
  have hh := congrArg (fun b : Representations => b x) hg
  simpa [conjugate, MulAut.conj_apply, mul_comm, mul_left_comm, mul_assoc] using hh

lemma coord_tendsto : Tendsto coordRep atTop (𝓝 (1 : Representations)) := by
  have hi : IsInducing (fun b : Representations => (b : Source → Circle)) :=
    ⟨rfl⟩
  apply hi.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro x
  apply (tendsto_const_nhds (x := (1 : Circle))).congr'
  filter_upwards [eventually_ge_atTop (x.toAdd.support.sup id + 1)] with n hn
  have hnot : n ∉ x.toAdd.support := by
    intro hm
    have hle : n ≤ x.toAdd.support.sup id := Finset.le_sup (f := id) hm
    omega
  simp [Function.comp_def, coordRep, Finsupp.notMem_support_iff.mp hnot]

lemma char_tendsto : Tendsto (fun n => character (coordRep n)) atTop (𝓝 (character 1)) := by
  have hc : Continuous character := continuous_quotient_mk'
  exact (hc.tendsto 1).comp coord_tendsto

end OMA.P_mo_117733

open OMA.P_mo_117733

theorem OMA.solution : type_of% @OMA.S_mo_117733.main := by
  constructor
  · intro P G _ _ a u x y z
    dsimp [curvature]
    group
  · intro W hW h1 U K s h
    obtain ⟨e⟩ := h
    haveI : Subsingleton (Cohomology 1) := trivial_H1
    haveI : Subsingleton (Quotient s) := inferInstance
    have he : ∀ a b : W, a = b := fun a b => e.injective (Subsingleton.elim _ _)
    have hev := char_tendsto.eventually (hW.mem_nhds h1)
    obtain ⟨n, hn⟩ := hev.exists
    exact char_ne n (congrArg Subtype.val (he ⟨_, hn⟩ ⟨_, h1⟩))
