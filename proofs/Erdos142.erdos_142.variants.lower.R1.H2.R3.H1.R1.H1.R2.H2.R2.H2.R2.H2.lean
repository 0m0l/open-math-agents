import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2
/- References:
P. G. L. Dirichlet, simultaneous approximation theorem (1842).
https://en.wikipedia.org/wiki/Dirichlet%27s_approximation_theorem#The_simultaneous_version
-/

private lemma approx (q r : ℕ) (hq : 0 < q) (f : Fin r → ℝ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ q ^ r ∧
      ∀ j, ∃ z : ℤ, |f j * (d : ℝ) - z| ≤ 1 / q := by
  classical
  let v (n : ℕ) (j : Fin r) := f j * n * (q : ℝ)
  let box (n : Fin (q ^ r + 1)) (j : Fin r) : ZMod q := (⌊v n j⌋ : ℤ)
  have : NeZero q := ⟨hq.ne'⟩
  have hc : Fintype.card (Fin r → ZMod q) < Fintype.card (Fin (q ^ r + 1)) := by
    simp [ZMod.card]
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box hc
  obtain ⟨a,b,hab,he⟩ : ∃ a b : Fin (q ^ r + 1), a.val < b.val ∧ box a = box b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  refine ⟨b.val-a.val, by omega, by have := b.isLt; omega, fun j => ?_⟩
  have heq := congrFun he j
  change ((⌊v a j⌋ : ℤ) : ZMod q) = (⌊v b j⌋ : ℤ) at heq
  have hzmod : ((⌊v b j⌋ - ⌊v a j⌋ : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, heq, sub_self]
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzmod
  refine ⟨z, ?_⟩
  have hz' : (⌊v b j⌋ : ℝ) - (⌊v a j⌋ : ℝ) = (q : ℝ) * z := by exact_mod_cast hz
  have h₁ := Int.floor_le (v a j)
  have h₂ := Int.lt_floor_add_one (v a j)
  have h₃ := Int.floor_le (v b j)
  have h₄ := Int.lt_floor_add_one (v b j)
  dsimp only [v] at *
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [Nat.cast_sub hab.le, le_div_iff₀ hqr]
  calc
    _ = |(f j * ((b.val : ℝ) - a.val) - z) * (q : ℝ)| := by rw [abs_mul, abs_of_pos hqr]
    _ ≤ 1 := by rw [abs_le]; constructor <;> linarith

open Finset

private lemma average (m d : ℕ) (A inner outer : Finset ℤ) (ho : outer.Nonempty)
    (hs : ∀ i ∈ range m, ∀ x ∈ inner, x - (i : ℤ) * d ∈ outer) :
    ∃ a : ℤ, m * (A ∩ inner).card ≤ outer.card *
      ((range m).filter fun i : ℕ => a + (i : ℤ) * d ∈ A).card := by
  classical
  let count (a : ℤ) := ((range m).filter fun i : ℕ => a + (i : ℤ) * d ∈ A).card
  obtain ⟨a, ha, hmax⟩ := outer.exists_max_image count ho
  refine ⟨a, ?_⟩
  have hcol (i : ℕ) (hi : i ∈ range m) :
      (A ∩ inner).card ≤ (outer.filter fun b => b + (i : ℤ) * d ∈ A).card := by
    apply card_le_card_of_injOn (fun x => x - (i : ℤ) * d)
    · intro x hx
      obtain ⟨hxA,hxI⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hs i hi x hxI, by simpa using hxA⟩
    · intro x hx y hy he
      exact sub_left_inj.mp he
  calc
    m * (A ∩ inner).card = ∑ _i ∈ range m, (A ∩ inner).card := by simp
    _ ≤ ∑ i ∈ range m, (outer.filter fun b => b + (i : ℤ) * d ∈ A).card :=
      sum_le_sum hcol
    _ = ∑ b ∈ outer, count b := by
      simp only [count, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _b ∈ outer, count a := sum_le_sum hmax
    _ = _ := by simp [count]
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2.H2 := by
  classical
  intro N m R r hm hR hN freq A inner outer ho hs
  obtain ⟨d, hd, hbound, herr⟩ := approx (R * m) r (Nat.mul_pos hR hm) freq
  suffices h : ∀ i ∈ range m, ∀ x ∈ inner, x - (i : ℤ) * d ∈ outer by
    obtain ⟨a, ha⟩ := average m d A inner outer (card_pos.mp ho) h
    exact ⟨a, d, hd, ha⟩
  intro i hi x hx
  have him := (mem_range.mp hi).le
  have hiN := (Nat.mul_le_mul him hbound).trans hN
  have hshift := hs x hx (i*d) hiN
  simp only [Nat.cast_mul] at hshift
  apply hshift
  intro j
  obtain ⟨z, hz⟩ := herr j
  refine ⟨(i : ℤ) * z, ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  calc
    _ = (i : ℝ) * |freq j * d - z| := by
      push_cast
      rw [← abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i), ← abs_mul]
      congr 1
      simp only [abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      ring
    _ ≤ (m : ℝ) * (1 / (R * m : ℕ)) :=
      mul_le_mul (by exact_mod_cast him) hz (abs_nonneg _) hm'.le
    _ = _ := by push_cast; field_simp
