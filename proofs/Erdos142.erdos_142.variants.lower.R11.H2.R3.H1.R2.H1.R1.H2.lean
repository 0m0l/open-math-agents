import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1
import Mathlib

/-!
Take `T` as the image of the sampled indices under `i ↦ 2 ^ m + i`. All of `T` lies in the
dyadic interval, and the map is injective, so the two counts agree. An arithmetic progression
inside `T` maps under `x ↦ a + d * (x - 2 ^ m)` to an arithmetic progression of the same
length inside `S`, because `0 < d` makes this map injective.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R1.H2 := by
  intro k m a d S hd hS
  refine ⟨((Finset.range (2 ^ m)).filter (fun i => a + d * i ∈ S)).image (fun i => 2 ^ m + i),
    ?_, ?_⟩
  · intro t ht hAP
    obtain ⟨a', d', hcard, heq⟩ := hAP
    by_contra hk1
    push Not at hk1
    have hge : ∀ x ∈ t, 2 ^ m ≤ x ∧ a + d * (x - 2 ^ m) ∈ S := by
      intro x hx
      have hxT := ht hx
      rw [Finset.mem_coe, Finset.mem_image] at hxT
      obtain ⟨i, hi, rfl⟩ := hxT
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact (Finset.mem_filter.mp hi).2
    have ha' : a' ∈ t := by
      rw [heq]
      exact ⟨0, by exact_mod_cast lt_trans zero_lt_one hk1, by simp⟩
    have hinj : Set.InjOn (fun x => a + d * (x - 2 ^ m)) t := by
      intro x hx y hy hxy
      have h1 := (hge x hx).1
      have h2 := (hge y hy).1
      have h3 : d * (x - 2 ^ m) = d * (y - 2 ^ m) := Nat.add_left_cancel hxy
      have h4 := Nat.eq_of_mul_eq_mul_left hd h3
      omega
    have hsub : (fun x => a + d * (x - 2 ^ m)) '' t ⊆ (S : Set ℕ) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hge x hx).2
    have hA := (hge a' ha').1
    have hAP' : ((fun x => a + d * (x - 2 ^ m)) '' t).IsAPOfLength k := by
      refine ⟨a + d * (a' - 2 ^ m), d * d', ?_, ?_⟩
      · rw [ENat.card_image_of_injOn hinj]
        exact hcard
      · have key : ∀ n : ℕ, a + d * (a' + n • d' - 2 ^ m) = a + d * (a' - 2 ^ m) + n • (d * d') := by
          intro n
          have e : a' + n • d' - 2 ^ m = (a' - 2 ^ m) + n * d' := by
            rw [smul_eq_mul]
            omega
          rw [e, smul_eq_mul]
          ring
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [heq] at hx
          obtain ⟨n, hn, rfl⟩ := hx
          exact ⟨n, hn, (key n).symm⟩
        · rintro ⟨n, hn, rfl⟩
          refine ⟨a' + n • d', ?_, key n⟩
          rw [heq]
          exact ⟨n, hn, rfl⟩
    exact absurd (hS _ hsub hAP') (not_le.mpr hk1)
  · have hfilt : (((Finset.range (2 ^ m)).filter (fun i => a + d * i ∈ S)).image
        (fun i => 2 ^ m + i)).filter (fun x => 2 ^ m ≤ x ∧ x < 2 ^ (m + 1)) =
        ((Finset.range (2 ^ m)).filter (fun i => a + d * i ∈ S)).image (fun i => 2 ^ m + i) := by
      apply Finset.filter_true_of_mem
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [pow_succ]
      omega
    rw [hfilt, Finset.card_image_of_injective _ (add_right_injective _)]
