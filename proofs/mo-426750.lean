import OMAStatements.S_mo_426750
/- References:
H. A. Helfgott, Arbitrary-dimensional expanders?, 2022, https://mathoverflow.net/questions/426750
-/
import Mathlib

open OMA.S_mo_426750

namespace MO426750

def edges (n : ℕ) : Complex 1 (Fin n × Fin 2) (Fin n) where
  vertices s := ⟨fun i => (s, i), fun _ _ h => congrArg Prod.snd h⟩
  distinct := by
    intro s t h
    change Set.range (fun i : Fin 2 => (s, i)) = Set.range (fun i : Fin 2 => (t, i)) at h
    have hm : (s, (0 : Fin 2)) ∈ Set.range (fun i : Fin 2 => (t, i)) := by
      rw [← h]
      exact ⟨0, rfl⟩
    obtain ⟨_, hi⟩ := hm
    exact (congrArg Prod.fst hi).symm

def label (n : ℕ) : C((edges n).Realization, Fin 1 → ℝ) where
  toFun x _ := ∑ v : Fin n × Fin 2, x.val v * (v.1.val : ℝ)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro v _
    exact ((continuous_apply v).comp continuous_subtype_val).mul continuous_const

theorem face_label {n : ℕ} {s : Fin n} {x : (edges n).Realization}
    (hx : (edges n).InFace s x.val) : label n x 0 = (s.val : ℝ) := by
  change (∑ v : Fin n × Fin 2, x.val v * (v.1.val : ℝ)) = _
  calc
    _ = ∑ v : Fin n × Fin 2, x.val v * (s.val : ℝ) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v.1 = s
      · rw [h]
      · have hz := hx v (by
          rintro ⟨i, hi⟩
          exact h (congrArg Prod.fst hi).symm)
        simp [hz]
    _ = _ := by rw [← Finset.sum_mul, x.property.2.1, one_mul]

end MO426750

open MO426750

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  classical
  intro h
  obtain ⟨δ, hδ, hall⟩ := h 1 (by decide)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  let n := m + 1
  have hn : 1 < δ * (n : ℝ) := by
    have hmn : (m : ℝ) < (n : ℝ) := by dsimp [n]; push_cast; linarith
    have := (div_lt_iff₀ hδ).mp (hm.trans hmn)
    linarith
  have hov := hall (Fin n × Fin 2) (Fin n) (edges n) (fun _ => 0) 0
    (by intro f hf; simp) (by simp)
  obtain ⟨y, hy⟩ := hov (label n)
  have hone : (Finset.univ.filter fun s : Fin n =>
      ∃ x : (edges n).Realization, (edges n).InFace s x.val ∧ label n x = y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.mp hb).2
    have hab : (a.val : ℝ) = (b.val : ℝ) := by
      rw [← face_label hx, ← face_label hz, hxy, hzy]
    exact Fin.ext (by exact_mod_cast hab)
  rw [Fintype.card_fin] at hy
  exact hn.not_ge (hy.trans (by exact_mod_cast hone))
