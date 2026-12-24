import OMAStatements.S_mo_369153
import Mathlib.Data.Int.Basic

open OMA.S_mo_369153

namespace OMA.P_mo_369153

lemma chart_degree {R : Type} [Zero R] {d e : Int} (a : ChartIso (R := R) d e) :
    d = e := by
  have nd : ¬ e < d := by
    intro h
    have hz : 0 < d - e := by omega
    have hg := a.glue d
    rw [Int.sub_self, a.bZero _ hz] at hg
    exact a.aUnit hg
  have ne : ¬ d < e := by
    intro h
    have hz : 0 < e - d := by omega
    have hg := a.invGlue e
    rw [Int.sub_self, a.invBZero _ hz] at hg
    exact a.invAUnit hg
  omega

end OMA.P_mo_369153

open OMA.P_mo_369153

theorem OMA.solution : type_of% @OMA.S_mo_369153.main := by
  intro R _ u hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d e a
    have hde := chart_degree a
    subst e
    have same (i : Int) : a.a i = a.b i := by
      have hi : i + d - d = i := by omega
      simpa only [hi] using a.glue (i + d)
    refine ⟨rfl, same 0, ?_⟩
    intro i hi
    by_cases hn : i < 0
    · exact ⟨a.aZero i hn, (same i).symm.trans (a.aZero i hn)⟩
    · have hp : 0 < i := by omega
      exact ⟨(same i).trans (a.bZero i hp), a.bZero i hp⟩
  · refine ⟨(fun a _ x => ⟨x.val, fun h => x.property
      (fun hi => h (hi.trans (chart_degree a)))⟩), ?_, ?_⟩
    · intros
      rfl
    · intros
      exact Subtype.ext rfl
  · intro d i hi x
    exact x.property hi
  · intro d
    exact ⟨(fun x => ⟨x, fun h => (h rfl).elim⟩), fun _ => rfl⟩
  · intro B H hB
    rintro ⟨φ, hφ⟩
    let d : Int := B + 1
    let x : Term R d d := ⟨u, fun h => (h rfl).elim⟩
    let y : Term R d d := ⟨0, fun _ => rfl⟩
    have hd : B < d := by dsimp [d]; omega
    have hxy := hφ d d x y (hB d d hd (φ d d x) (φ d d y))
    exact hu (congrArg (fun t : Term R d d => t.val) hxy)
