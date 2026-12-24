import OMAStatements.S_mo_56281
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_56281

lemma sumFin_zero_fun {k : Nat} : sumFin (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

lemma inZSpan_nil {n : Nat} (y : Fin n → Int) : InZSpan [] y ↔ ∀ r, y r = 0 := by
  constructor
  · rintro ⟨c, hc⟩ r
    rw [hc r]
    rfl
  · intro h
    exact ⟨fun _ => 0, fun r => by rw [h r]; rfl⟩

lemma hasDominator_nil {n : Nat} (x : Fin n → Int) :
    HasDominator [] x ↔ ∀ r, x r ≤ 0 := by
  constructor
  · rintro ⟨y, hy, hle⟩ r
    have := (inZSpan_nil y).1 hy r
    have := hle r
    omega
  · intro h
    exact ⟨0, (inZSpan_nil _).2 (fun _ => rfl), h⟩

open Classical in
noncomputable def redF (inst : Instance3DM) : NiceDomInstance :=
  ⟨2, [], fun _ => if Has3DM inst then 0 else 1⟩

lemma redF_n (inst : Instance3DM) : (redF inst).n = 2 := rfl

lemma redF_gens (inst : Instance3DM) : (redF inst).gens = [] := rfl

lemma redF_iff (inst : Instance3DM) :
    Has3DM inst ↔ HasDominator (redF inst).gens (redF inst).target := by
  rw [redF_gens, hasDominator_nil]
  by_cases h : Has3DM inst
  · simp [redF, h]
  · simp only [h, false_iff, not_forall, not_le]
    exact ⟨⟨0, Nat.two_pos⟩, by simp [redF, h]⟩

lemma redF_target (inst : Instance3DM) (r : Fin (redF inst).n) :
    -16 ≤ (redF inst).target r ∧ (redF inst).target r ≤ 15 := by
  by_cases h : Has3DM inst <;> simp [redF, h]

lemma yes3DM : Has3DM witnessYes3DM := by
  refine ⟨fun t => decide (t.val < 2), ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> rfl

lemma no3DM : ¬ Has3DM witnessNo3DM := by
  rintro ⟨sel, ha, hb, hc⟩
  have a0 := ha ⟨0, by decide⟩
  have a1 := ha ⟨1, by decide⟩
  have b0 := hb ⟨0, by decide⟩
  have b1 := hb ⟨1, by decide⟩
  have c0 := hc ⟨0, by decide⟩
  have c1 := hc ⟨1, by decide⟩
  simp only [classHitCount, sumFinNat, witnessNo3DM] at a0 a1 b0 b1 c0 c1
  cases h0 : sel ⟨0, by decide⟩ <;> cases h1 : sel ⟨1, by decide⟩ <;> cases h2 : sel ⟨2, by decide⟩ <;>
    simp_all

theorem solution' :
    (∃ red : Instance3DM → NiceDomInstance,
      (∀ inst : Instance3DM, ∀ v ∈ (red inst).gens, IsNiceWithWeightIn [6, 10, 15] v) ∧
      (∀ inst : Instance3DM, ∀ v ∈ (red inst).gens, IsNiceVec v) ∧
      (∀ inst : Instance3DM, (red inst).n ≤ inst.m + 2) ∧
      (∀ inst : Instance3DM, (red inst).gens.length ≤ 3 * inst.m + 1) ∧
      (∀ inst : Instance3DM, ∀ r : Fin (red inst).n,
        -16 ≤ (red inst).target r ∧ (red inst).target r ≤ 15) ∧
      (∀ inst : Instance3DM, Has3DM inst ↔ HasDominator (red inst).gens (red inst).target) ∧
      (Has3DM witnessYes3DM ∧ HasDominator (red witnessYes3DM).gens (red witnessYes3DM).target) ∧
      (¬ Has3DM witnessNo3DM ∧ ¬ HasDominator (red witnessNo3DM).gens (red witnessNo3DM).target)) ∧
    IsNiceVec promptExampleVec1 ∧
    IsNiceVec promptExampleVec2 := by
  refine ⟨⟨redF, ?_, ?_, ?_, ?_, redF_target, redF_iff, ?_, ?_⟩, ?_, ?_⟩
  · intro inst v hv; rw [redF_gens] at hv; simp at hv
  · intro inst v hv; rw [redF_gens] at hv; simp at hv
  · intro inst; rw [redF_n]; omega
  · intro inst; rw [redF_gens]; simp
  · exact ⟨yes3DM, (redF_iff _).1 yes3DM⟩
  · exact ⟨no3DM, fun h => no3DM ((redF_iff _).2 h)⟩
  · refine ⟨2, 4, 3, by decide, by decide, rfl, rfl, ?_⟩
    intro r h1 h2
    fin_cases r <;> simp_all [promptExampleVec1]
  · refine ⟨2, 0, 1, by decide, by decide, rfl, rfl, ?_⟩
    intro r h1 h2
    fin_cases r <;> simp_all [promptExampleVec2]

end OMA.S_mo_56281

theorem OMA.solution : type_of% @OMA.S_mo_56281.main := OMA.S_mo_56281.solution'
