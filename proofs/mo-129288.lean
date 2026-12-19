import OMAStatements.S_mo_129288
import Mathlib

/-!
Take `f = 1` and `g n = 1` for even `n`, `2` for odd `n`. The ratio `f / g` takes the value `1`
along the even integers and `1 / 2` along the odd ones, so it has no limit at all; the ratio
`g / f` equals `1` along the even integers, so it does not tend to `0`. Hence none of
`v f < v g`, `v f = v g`, `v g < v f` can hold, which is impossible in a linear order.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_129288.main := by
  intro Γ _
  rintro ⟨v, hv⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n => if Even n then 1 else 2 := ⟨_, rfl⟩
  have hgpos : ∀ n, 0 < g n := by
    intro n
    rw [hg]
    dsimp only
    split_ifs <;> norm_num
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have ge : ∀ n : ℕ, g (2 * n) = 1 := by
    intro n
    rw [hg]
    exact if_pos (even_two_mul n)
  have go : ∀ n : ℕ, g (2 * n + 1) = 2 := by
    intro n
    rw [hg]
    exact if_neg (Nat.not_even_iff_odd.mpr ⟨n, rfl⟩)
  have key1 : ∀ c : ℝ, ¬ Tendsto (fun n => (1 : ℝ) / g n) atTop (𝓝 c) := by
    intro c h
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 c) := by
      refine (h.comp he).congr fun n => ?_
      simp [ge]
    have h2 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 c) := by
      refine (h.comp ho).congr fun n => ?_
      simp [go]
    have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [e1] at e2
    norm_num at e2
  have key2 : ¬ Tendsto (fun n => g n / (1 : ℝ)) atTop (𝓝 0) := by
    intro h
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      refine (h.comp he).congr fun n => ?_
      simp [ge]
    have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at e1
  have hA := hv (fun _ => 1) g (fun _ => one_pos) hgpos
  have hB := hv g (fun _ => 1) hgpos (fun _ => one_pos)
  rcases lt_trichotomy (v fun _ => 1) (v g) with h | h | h
  · exact key1 0 (hA.2.mp h)
  · obtain ⟨c, -, hc⟩ := hA.1.mp h
    exact key1 c hc
  · exact key2 (hB.2.mp h)
