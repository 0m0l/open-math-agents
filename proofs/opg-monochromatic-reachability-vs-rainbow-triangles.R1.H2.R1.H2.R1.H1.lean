import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1

/-!
# Special directed cycle for Sands–Sauer–Woodrow (3-colored tournaments)

Proves `OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1.H1`:
if no vertex reaches all others monochromatically, choose for each `v` a vertex `p v ≠ v`
not monochromatically reachable from `v`. Then `p v → v` is forced, a periodic orbit of `p`
of minimal period `m ≥ 3` exists by finiteness, and reversing it yields the required cycle.
-/

-- Credit: @scipher888

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

theorem OMA.solution :
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G col hT hno
  choose p hp_ne hp_reach using hno
  have hp_adj : ∀ v : V, G.Adj (p v) v := by
    intro v
    have hnot : ¬ G.Adj v (p v) := fun hadj =>
      hp_reach v (col v (p v)) (Relation.TransGen.single ⟨hadj, rfl⟩)
    exact (hT.2 (p v) v (hp_ne v)).mpr hnot
  let v₀ : V := Classical.arbitrary V
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => p^[k] v₀)
  have hex_lt : ∃ a b : ℕ, a < b ∧ p^[a] v₀ = p^[b] v₀ := by
    rcases lt_or_gt_of_ne hij_ne with h | h
    · exact ⟨i, j, h, hij_eq⟩
    · exact ⟨j, i, h, hij_eq.symm⟩
  rcases hex_lt with ⟨a, b, hab, hab_eq⟩
  let x : V := p^[a] v₀
  have hper_ex : ∃ d : ℕ, 0 < d ∧ p^[d] x = x := by
    refine ⟨b - a, by omega, ?_⟩
    dsimp only [x]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hab), ← hab_eq]
  let m : ℕ := Nat.find hper_ex
  have hm_spec : 0 < m ∧ p^[m] x = x := Nat.find_spec hper_ex
  have hm_min : ∀ d : ℕ, 0 < d → d < m → p^[d] x ≠ x := fun d hd hlt heq =>
    Nat.find_min hper_ex hlt ⟨hd, heq⟩
  have hm3 : 3 ≤ m := by
    have hm1 : m ≠ 1 := by
      intro h1
      have : p x = x := by simpa [h1] using hm_spec.2
      exact hp_ne x this
    have hm2 : m ≠ 2 := by
      intro h2
      have hpp : p (p x) = x := by simpa [h2, Function.iterate_succ_apply'] using hm_spec.2
      have h1 : G.Adj (p x) x := hp_adj x
      have h2' : G.Adj x (p x) := by have h := hp_adj (p x); rw [hpp] at h; exact h
      exact ((hT.2 (p x) x (hp_ne x)).mp h1) h2'
    omega
  let n : ℕ := m - 1
  have hn2 : 2 ≤ n := by omega
  have hnm : n + 1 = m := by omega
  let f : Fin (n + 1) → V := fun i => p^[n - i.val] x
  have hf_step : ∀ i : Fin n, p (f i.succ) = f i.castSucc := by
    intro i
    dsimp only [f, Fin.val_succ, Fin.val_castSucc]
    rw [← Function.iterate_succ_apply' p]
    congr 1
    omega
  have hf_wrap : p (f 0) = f (Fin.last n) := by
    dsimp only [f, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self]
    rw [← Function.iterate_succ_apply' p, Nat.succ_eq_add_one, hnm, hm_spec.2, Nat.sub_self]
    rfl
  refine ⟨n, hn2, f, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injective f
    intro i j heq
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcontra : ∀ u v : Fin (n + 1), u.val < v.val → f u = f v → False := by
      intro u v huv hfuv
      let d1 : ℕ := n - v.val
      let d2 : ℕ := n - u.val
      have hd : d1 < d2 ∧ d2 < m := by omega
      have heq' : p^[d2] x = p^[d1] x := hfuv
      have hper : p^[m - (d2 - d1)] x = x := by
        calc p^[m - (d2 - d1)] x
            = p^[(m - d2) + d1] x := by congr 1; omega
          _ = p^[m - d2] (p^[d1] x) := Function.iterate_add_apply p (m - d2) d1 x
          _ = p^[m - d2] (p^[d2] x) := by rw [heq']
          _ = p^[(m - d2) + d2] x := (Function.iterate_add_apply p (m - d2) d2 x).symm
          _ = p^[m] x := by congr 1; omega
          _ = x := hm_spec.2
      exact hm_min (m - (d2 - d1)) (by omega) (by omega) hper
    rcases hlt_or with h | h
    · exact hcontra i j h heq
    · exact hcontra j i h heq.symm
  · intro i
    rw [← hf_step i]
    exact hp_adj (f i.succ)
  · rw [← hf_wrap]
    exact hp_adj (f 0)
  · intro i ⟨k, hk⟩
    rw [← hf_step i] at hk
    exact hp_reach (f i.succ) k hk
  · intro ⟨k, hk⟩
    rw [← hf_wrap] at hk
    exact hp_reach (f 0) k hk
