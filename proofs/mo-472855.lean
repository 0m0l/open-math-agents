import OMAStatements.S_mo_472855

open scoped BigOperators
open OMA.S_mo_472855

namespace OMA.Mo472855

private def conference (i j : ℕ) : ℤ :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else
    if (107286 : ℕ).testBit ((i + 17 - j) % 17) then 1 else -1

private def had (i j : Fin 36) : ℤ :=
  let a := i.val % 18
  let b := j.val % 18
  let q := conference a b
  let d : ℤ := if a = b then 1 else 0
  if i.val < 18 then
    if j.val < 18 then q + d else q - d
  else
    if j.val < 18 then q - d else -(q + d)

private def signs (word : ℕ) (i : Fin 36) : ℤ :=
  if word.testBit i.val then 1 else -1

private def vec : Fin 36 → ℤ := signs 16032648809
private def img : Fin 36 → ℤ := signs 20507586279
private def eig (i j : Fin 36) : ℤ := (vec i * img i) * had i j

private theorem hsign : ∀ i j : Fin 36, sign (had i j) := by decide +kernel

private theorem vsign : ∀ i : Fin 36, sign (vec i) ∧ sign (img i) := by decide +kernel

private theorem hbent : ∀ i : Fin 36, (∑ j, had i j * vec j) = 6 * img i := by decide +kernel

private theorem hdots : ∀ i j : Fin 36,
    (∑ a, had i a * had j a) = if i = j then (36 : ℤ) else 0 := by
  decide +kernel

private theorem h36 : ∀ t : ℕ, 36 ≠ 2 ^ t := by
  intro t ht
  by_cases h : t < 6
  · have hm : ∀ t : Fin 6, 36 ≠ 2 ^ t.val := by decide +kernel
    exact hm ⟨t,h⟩ ht
  · have hb : 2 ^ 6 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hb
    omega

private theorem hchange (a b c : ℤ) (ha : sign a) (hb : sign b) (hc : sign c) :
    sign ((a * b) * c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num [sign]

private theorem img_sq (i : Fin 36) : img i * img i = 1 := by
  rcases (vsign i).2 with h | h <;> rw [h] <;> norm_num

private theorem vec_sq (i : Fin 36) : vec i * vec i = 1 := by
  rcases (vsign i).1 with h | h <;> rw [h] <;> norm_num

private theorem heig : Hadamard eig := by
  constructor
  · intro i j
    exact hchange _ _ _ (vsign i).1 (vsign i).2 (hsign i j)
  · intro i j
    unfold eig
    have h : (∑ a, (vec i * img i * had i a) * (vec j * img j * had j a)) =
        (vec i * img i * (vec j * img j)) * (∑ a, had i a * had j a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h, hdots]
    split_ifs with hij
    · subst j
      calc
        _ = (vec i * vec i) * (img i * img i) * 36 := by ring
        _ = _ := by rw [img_sq, vec_sq]; norm_num
    · rw [mul_zero]

private theorem heigen (i : Fin 36) : (∑ j, eig i j * vec j) = 6 * vec i := by
  unfold eig
  have h : (∑ j, vec i * img i * had i j * vec j) =
      (vec i * img i) * (∑ j, had i j * vec j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h, hbent]
  calc
    _ = 6 * vec i * (img i * img i) := by ring
    _ = _ := by rw [img_sq, mul_one]

end OMA.Mo472855

open OMA.Mo472855 in
/-- Paley's type II construction from the quadratic-residue conference matrix at 17,
with a finite certificate for its bent vector. -/
theorem OMA.solution : type_of% @OMA.S_mo_472855.main := by
  refine ⟨6, by decide, h36, had, eig, vec, img, ⟨hsign, hdots⟩, heig, vsign, hbent, ?_, heigen⟩
  intro i j
  rfl
