import OMAStatements.S_mo_143830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · let evenIm : Subring (ℤ√2) :=
      { carrier := {z : ℤ√2 | (2 : ℤ) ∣ z.im}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun ha hb => dvd_add ha hb
        neg_mem' := fun ha => dvd_neg.mpr ha
        mul_mem' := fun {a b} ha hb => by
          show (2 : ℤ) ∣ a.re * b.im + a.im * b.re
          exact dvd_add (dvd_mul_of_dvd_right hb a.re) (dvd_mul_of_dvd_left ha b.re) }
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ evenIm := by
      rw [Subring.closure_le]
      intro z hz
      change (2 : ℤ) ∣ z.im
      change Zsqrtd.norm z = 1 at hz
      rw [Zsqrtd.norm_def] at hz
      rcases Int.even_or_odd z.re with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
        rcases Int.even_or_odd z.im with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by omega⟩
      · exfalso
        have h1 : 2 * (2 * k * k - z.im * z.im) = 1 := by
          rw [hk] at hz
          linarith
        omega
      · exact ⟨m, by omega⟩
      · exfalso
        have h1 : 4 * (k * k + k - 2 * m * m - 2 * m) = 2 := by
          rw [hk, hm] at hz
          linarith
        omega
    intro htop
    have hmem : (⟨0, 1⟩ : ℤ√2) ∈ evenIm := hle (htop ▸ Subring.mem_top _)
    change (2 : ℤ) ∣ (1 : ℤ) at hmem
    omega
  · rw [eq_top_iff]
    intro z _
    let S := Subring.closure {w : ℤ√3 | Zsqrtd.norm w = 1}
    have hu : (⟨2, 1⟩ : ℤ√3) ∈ S := by
      refine Subring.subset_closure ?_
      change Zsqrtd.norm (⟨2, 1⟩ : ℤ√3) = 1
      norm_num [Zsqrtd.norm_def]
    have hsqrt : (⟨0, 1⟩ : ℤ√3) ∈ S := by
      have heq : (⟨0, 1⟩ : ℤ√3) = ⟨2, 1⟩ - (1 + 1) := by
        ext <;> norm_num
      rw [heq]
      exact S.sub_mem hu (S.add_mem S.one_mem S.one_mem)
    have hdecomp : z = (z.re : ℤ√3) + (z.im : ℤ√3) * ⟨0, 1⟩ := by
      ext <;> simp
    rw [hdecomp]
    exact S.add_mem (intCast_mem S z.re) (S.mul_mem (intCast_mem S z.im) hsqrt)
