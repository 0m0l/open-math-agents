import OMAStatements.S_mo_466499
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib

/-! Apply the Schwartz–Zippel bound to the squared-radius defect. -/
namespace SphereEigenmapGrid
open OMA.S_mo_466499 MvPolynomial

private noncomputable def sample (l : ℕ) : Finset ℝ :=
  Finset.univ.map ⟨fun i : Fin (2*l+1) => (i.val : ℝ), by
    intro i j h
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at h
    exact_mod_cast h⟩

private theorem gridIdentity {n l : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (hd : f.totalDegree ≤ 2*l)
    (hz : ∀ a : Fin n → Fin (2*l+1), eval (fun i => ((a i).val : ℝ)) f = 0) : f = 0 := by
  classical
  by_contra hn
  let S := sample l
  have hcard : S.card = 2*l+1 := by simp [S, sample]
  have pos : (0 : ℚ≥0) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hall (x : Fin n → ℝ) (hx : x ∈ Fintype.piFinset (fun _ : Fin n => S)) : eval x f = 0 := by
    have hex (i : Fin n) : ∃ a : Fin (2*l+1), (a.val : ℝ) = x i := by
      have hi := (Fintype.mem_piFinset.mp hx) i
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
      exact ⟨a, ha⟩
    choose a ha using hex
    simpa [funext ha] using hz a
  have hbound := schwartz_zippel_totalDegree hn S
  rw [Finset.filter_true_of_mem hall, Fintype.card_piFinset] at hbound
  simp [ne_of_gt pos] at hbound
  have hstrict : (f.totalDegree : ℚ≥0) / S.card < 1 := by
    rw [div_lt_one pos]
    exact_mod_cast (show f.totalDegree < S.card by omega)
  exact (not_lt_of_ge hbound) hstrict

theorem solution : type_of% @OMA.S_mo_466499.main := by
  intro m l _ _
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,fun a => h _⟩
  rintro ⟨p,hp,grid⟩
  refine ⟨p,hp,fun x => ?_⟩
  let source : Form m := ∑ i : Fin (m+1), (X i)^2
  let defect : Form m := (∑ j, (p j)^2) - source^l
  have hs : source.totalDegree ≤ 2 := totalDegree_finsetSum_le fun i _ => by simp
  have hd : defect.totalDegree ≤ 2*l := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hp i).1.totalDegree_le)
    · calc (source^l).totalDegree ≤ l*source.totalDegree := totalDegree_pow ..
           _ ≤ l*2 := Nat.mul_le_mul_left l hs
           _ = 2*l := Nat.mul_comm ..
  have zero : defect = 0 := gridIdentity defect hd (fun a => by
    simpa [defect, source, preservesRadius, sub_eq_zero] using grid a)
  have h := congrArg (eval x) zero
  simpa [defect, source, preservesRadius, sub_eq_zero] using h

end SphereEigenmapGrid

theorem OMA.solution : type_of% @OMA.S_mo_466499.main := SphereEigenmapGrid.solution
