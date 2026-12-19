import OMAReductions.R_mo_347464_R1

namespace OMA.Mo347464SmallMinimum

private def denominator (a : ℕ) : ℕ := a ^ 2 - 1

private def balanced (a b c d : ℕ) : Prop :=
  (denominator a + denominator b) * denominator c * denominator d =
    (denominator c + denominator d) * denominator a * denominator b

private theorem denominator_pos {a : ℕ} (h : 2 ≤ a) : 0 < denominator a := by
  have hs : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h 2
  unfold denominator
  omega

private theorem denominator_mono : Monotone denominator :=
  fun _ _ hab => Nat.sub_le_sub_right (Nat.pow_le_pow_left hab 2) 1

private theorem balance_sort_iff (a b c d : ℕ) :
    balanced (min a b) (max a b) (min c d) (max c d) ↔ balanced a b c d := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp [balanced, hab, hcd, add_comm, mul_comm, mul_left_comm, mul_assoc]

private theorem balance_symm {a b c d : ℕ} (h : balanced a b c d) : balanced c d a b :=
  Eq.symm h

private theorem denominator_sum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a ^ 2 + b ^ 2 - 2 = denominator a + denominator b := by
  have ha' := denominator_pos ha
  have hb' := denominator_pos hb
  unfold denominator at *
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The inferred value of `denominator b + 1` is never a square in the ordered small box. -/
private theorem checked : ∀ a : Fin 13, ∀ c : Fin 17, ∀ d : Fin 64,
    2 ≤ a.val → Even a.val → Even c.val → Even d.val → a.val < c.val → c.val ≤ d.val →
    let A := denominator a.val
    let C := denominator c.val
    let D := denominator d.val
    let E := A * C - (C - A) * D
    0 < E → (A * C * D) % E = 0 →
    (Nat.sqrt ((A * C * D) / E + 1)) ^ 2 ≠ (A * C * D) / E + 1 := by
  decide +kernel

private theorem sorted_solution {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hea : Even a) (hec : Even c) (hed : Even d)
    (hle : a ≤ c) (hcd : c ≤ d) (hasmall : a ≤ 12) (h : balanced a b c d) :
    a = c ∧ b = d := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exfalso
    let A := denominator a
    let B := denominator b
    let C := denominator c
    let D := denominator d
    let K := (C - A) * D
    let E := A * C - K
    have hA := denominator_pos ha
    have hC := denominator_pos hc
    have hD := denominator_pos hd
    have hac : A ≤ C := denominator_mono hle
    have hCD : C ≤ D := denominator_mono hcd
    have hsplit : A * C * D + B * K = B * (A * C) := by
      have hy : B * C * D = B * K + B * (A * D) := calc
        _ = B * (C - A + A) * D := by rw [Nat.sub_add_cancel hac]
        _ = _ := by dsimp [K]; ring
      have hm : A * C * D + B * C * D = B * (A * C) + B * (A * D) := calc
        _ = (A + B) * C * D := by ring
        _ = (C + D) * A * B := h
        _ = _ := by ring
      rw [hy, ← Nat.add_assoc] at hm
      exact Nat.add_right_cancel hm
    have hK : K < A * C := by
      by_contra! hle'
      have hm := Nat.mul_le_mul_left B hle'
      have hprod : 0 < A * C * D := Nat.mul_pos (Nat.mul_pos hA hC) hD
      omega
    have hE : 0 < E := Nat.sub_pos_of_lt hK
    have hcert : A * C * D = B * E := by
      have hm : B * E + B * K = B * (A * C) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hK.le]
      exact Nat.add_right_cancel (hsplit.trans hm.symm)
    have hClt : C < 2 * A := by
      by_contra! hlarge
      have hgap : A ≤ C - A := by omega
      exact hK.not_ge (Nat.mul_le_mul hgap hCD)
    have hAmax : A ≤ 143 := by
      have ha' := Nat.pow_le_pow_left hasmall 2
      change a ^ 2 - 1 ≤ 143
      omega
    have hc17 : c < 17 := by
      by_contra! hlarge
      have hsq := Nat.pow_le_pow_left hlarge 2
      change c ^ 2 - 1 < 2 * A at hClt
      omega
    have hstep : a + 2 ≤ c := by
      obtain ⟨i, hi⟩ := hea
      obtain ⟨j, hj⟩ := hec
      omega
    have hdiff : 12 ≤ C - A := by
      have hg := Nat.pow_le_pow_left hstep 2
      rw [show (a + 2)^2 = a^2 + 4*a + 4 by ring] at hg
      have ha1 : 1 ≤ a ^ 2 := (by decide : 1 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left ha 2)
      have hc1 : 1 ≤ c ^ 2 := (by decide : 1 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hc 2)
      have hlinear : 12 + a ^ 2 ≤ c ^ 2 := by omega
      change 12 ≤ c ^ 2 - 1 - (a ^ 2 - 1)
      omega
    have hd64 : d < 64 := by
      by_contra! hlarge
      have hsq := Nat.pow_le_pow_left hlarge 2
      have hDmin : 4095 ≤ D := by change 4095 ≤ d^2 - 1; omega
      have hAC := Nat.mul_le_mul hAmax (show C ≤ 286 by omega)
      have hKD := Nat.mul_le_mul hdiff hDmin
      change 12 * 4095 ≤ K at hKD
      omega
    have habox : a < 13 := by omega
    have hemod : (A * C * D) % E = 0 := by rw [hcert]; simp
    have hediv : (A * C * D) / E = B := by rw [hcert, Nat.mul_div_cancel _ hE]
    have hcheck := checked ⟨a, habox⟩ ⟨c, hc17⟩ ⟨d, hd64⟩ ha hea hec hed hlt hcd hE hemod
    change (Nat.sqrt ((A * C * D) / E + 1)) ^ 2 ≠ (A * C * D) / E + 1 at hcheck
    rw [hediv, show B + 1 = b ^ 2 by
      change b ^ 2 - 1 + 1 = b ^ 2
      have := denominator_pos hb
      unfold denominator at this
      omega, Nat.sqrt_eq'] at hcheck
    exact hcheck rfl
  · let A := denominator a
    let B := denominator b
    let D := denominator d
    have hh : A * A * D + B * A * D = A * A * B + B * A * D := calc
      _ = (A + B) * A * D := by ring
      _ = (A + D) * A * B := h
      _ = _ := by ring
    have hp : 0 < A * A := Nat.mul_pos (denominator_pos ha) (denominator_pos ha)
    have he := Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel hh)
    have hpow : b ^ 2 = d ^ 2 := by
      have hB := denominator_pos hb
      have hD := denominator_pos hd
      change d ^ 2 - 1 = b ^ 2 - 1 at he
      unfold denominator at hB hD
      omega
    exact ⟨rfl, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hpow⟩

private theorem even_min_max {a b : ℕ} (ha : Even a) (hb : Even b) :
    Even (min a b) ∧ Even (max a b) := by
  rcases le_total a b with h | h
  · simpa only [min_eq_left h, max_eq_right h] using And.intro ha hb
  · simpa only [min_eq_right h, max_eq_left h] using And.intro hb ha

end OMA.Mo347464SmallMinimum

open OMA.Mo347464SmallMinimum in
/-- Sorting the pairs reduces the equation with a small minimum to a finite test of three entries. -/
theorem OMA.solution : OMA.R_mo_347464_R1.H1 := by
  intro a b c d ha hb hc hd hea heb hec hed _ hmin h
  rw [denominator_sum ha hb, denominator_sum hc hd] at h
  have hp := (balance_sort_iff a b c d).mpr (show balanced a b c d from h)
  obtain ⟨hEab, hFab⟩ := even_min_max hea heb
  obtain ⟨hEcd, hFcd⟩ := even_min_max hec hed
  have hloL : 2 ≤ min a b := le_min ha hb
  have hloR : 2 ≤ min c d := le_min hc hd
  have hhiL : 2 ≤ max a b := ha.trans (le_max_left ..)
  have hhiR : 2 ≤ max c d := hc.trans (le_max_left ..)
  have same : min a b = min c d ∧ max a b = max c d := by
    rcases le_total (min a b) (min c d) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact sorted_solution hloL hhiL hloR hhiR hEab hEcd hFcd hle
        ((min_le_left c d).trans (le_max_left c d)) hmin hp
    · rw [min_eq_right hle] at hmin
      obtain ⟨he, he'⟩ := sorted_solution hloR hhiR hloL hhiL hEcd hEab hFab hle
        ((min_le_left a b).trans (le_max_left a b)) hmin (balance_symm hp)
      exact ⟨he.symm, he'.symm⟩
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp [hab, hcd] at same <;> tauto
