import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R3

open Finset OMA.R_Erdos142_erdos_142_variants_lower_R2

private theorem block_bound (N : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 N)
    (free : (S : Set ℕ).IsAPOfLengthFree 4) : 4 * S.card ≤ 3 * (N + 3) := by
  let block (x : ℕ) := (x - 1) / 4
  have maps : ∀ x ∈ S, block x ∈ range ((N + 3) / 4) := by
    intro x hx
    have := mem_Icc.mp (hs hx)
    rw [mem_range]
    dsimp [block]
    omega
  have bound : ∀ j ∈ range ((N + 3) / 4), (S.filter (fun x => block x = j)).card ≤ 3 := by
    intro j _
    have sub : S.filter (fun x => block x = j) ⊆ Icc (4*j+1) (4*j+4) := by
      intro x hx
      obtain ⟨h, he⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hs h)
      dsimp [block] at he
      rw [mem_Icc]
      omega
    by_contra! large
    have eq := eq_of_subset_of_card_le sub (by rw [Nat.card_Icc]; omega)
    apply no_positive_step (k := 4) (by decide) free
    refine ⟨4*j+1, 1, by decide, fun i hi => ?_⟩
    have hm : 4*j+1+i*1 ∈ Icc (4*j+1) (4*j+4) := mem_Icc.mpr (by omega)
    rw [← eq] at hm
    exact (mem_filter.mp hm).1
  have h := card_le_mul_card_image_of_maps_to maps 3 bound
  rw [card_range] at h
  omega

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R3.H1 := by
  classical
  intro N hN S hs free
  obtain ⟨p, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  have small (x : ℕ) (hx : x ∈ S) : x ≤ N := (mem_Icc.mp (hs hx)).2
  have liftEq {x y : ℕ} (hx : x ≤ 2*N) (hy : y ≤ 2*N)
      (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
    have he := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hx.trans_lt hlow), ZMod.val_natCast_of_lt (hy.trans_lt hlow)] at he
  refine ⟨block_bound N S hs free, p, hp, hlow, by omega, card_image_iff.mpr ?_, ?_⟩
  · intro x hx y hy hxy
    exact liftEq (by have := small x hx; omega) (by have := small y hy; omega) hxy
  rintro ⟨a, d, hd, h⟩
  obtain ⟨u, hu, eu⟩ := mem_image.mp (h 0 (by decide))
  obtain ⟨v, hv, ev⟩ := mem_image.mp (h 1 (by decide))
  obtain ⟨w, hw, ew⟩ := mem_image.mp (h 2 (by decide))
  obtain ⟨z, hz, ez⟩ := mem_image.mp (h 3 (by decide))
  have bu := small u hu
  have bv := small v hv
  have bw := small w hw
  have bz := small z hz
  have ne : u ≠ v := by
    intro he
    apply hd
    simp only [Nat.cast_zero, zero_mul, add_zero] at eu
    simp only [Nat.cast_one, one_mul] at ev
    rw [← he, eu] at ev
    exact (add_left_cancel (show a + d = a + 0 by rw [← ev, add_zero]))
  -- Each midpoint equation involves numbers at most 2N. No wraparound is possible.
  have h₁ : u + w = v + v := by
    apply liftEq (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_add, eu, ew, ev]
    push_cast
    ring
  have h₂ : v + z = w + w := by
    apply liftEq (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_add, ev, ez, ew]
    push_cast
    ring
  apply no_positive_step (k := 4) (by decide) free
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · refine ⟨u, v-u, by omega, fun i hi => ?_⟩
    change u + i * (v-u) ∈ S
    interval_cases i
    · simpa using hu
    · convert hv using 1; omega
    · convert hw using 1; omega
    · convert hz using 1; omega
  · refine ⟨z, u-v, by omega, fun i hi => ?_⟩
    change z + i * (u-v) ∈ S
    interval_cases i
    · simpa using hz
    · convert hw using 1; omega
    · convert hv using 1; omega
    · convert hu using 1; omega
