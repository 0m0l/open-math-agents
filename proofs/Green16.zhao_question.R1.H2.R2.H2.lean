import OMAReductions.R_Green16_zhao_question_R1_H2_R2

/-! Fixed-length radix encodings and carry-free Zhao equations. -/

open scoped BigOperators

namespace OMA.ZhaoCubePacking

/-- Encode a finite word with its least significant digit at index zero. -/
def radixEncode {r : ℕ} (q : ℕ) (x : Fin r → ℕ) : ℕ :=
  ∑ i, x i * q ^ i.val

private theorem radixEncode_succ {r : ℕ} (q : ℕ) (x : Fin (r + 1) → ℕ) :
    radixEncode q x = x 0 + q * radixEncode q (fun i : Fin r => x i.succ) := by
  simp only [radixEncode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- For a positive base, the radix encoding is injective on words whose digits lie below it. -/
theorem radixEncode_injOn {q r : ℕ} (hq : 0 < q) :
    Set.InjOn (radixEncode q) {x : Fin r → ℕ | ∀ i, x i < q} := by
  induction r with
  | zero =>
    intro x _ y _ _
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    intro x hx y hy hxy
    rw [radixEncode_succ, radixEncode_succ] at hxy
    have hhead : x 0 = y 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)]
        using congrArg (fun n : ℕ => n % q) hxy
    rw [hhead] at hxy
    have htail :
        radixEncode q (fun i : Fin r => x i.succ) = radixEncode q (fun i : Fin r => y i.succ) :=
      Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hxy)
    have ht := ih (fun i => hx i.succ) (fun i => hy i.succ) htail
    funext i
    exact Fin.cases hhead (fun j => congrFun ht j) i

/-- Radix encoding commutes with the weighted sum in a Zhao equation. -/
theorem radixEncode_weighted {r : ℕ} (q : ℕ) (x y z : Fin r → ℕ) :
    radixEncode q (fun i => x i + 2 * y i + 3 * z i) =
      radixEncode q x + 2 * radixEncode q y + 3 * radixEncode q z := by
  simp only [radixEncode, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If all weighted column sums lie below the base, a Zhao equation on the encoded
values holds exactly when it holds in every column. -/
theorem radixEncode_weighted_eq_iff {q r : ℕ} (hq : 0 < q) (x y z x' y' z' : Fin r → ℕ)
    (hleft : ∀ i, x i + 2 * y i + 3 * z i < q)
    (hright : ∀ i, x' i + 2 * y' i + 3 * z' i < q) :
    radixEncode q x + 2 * radixEncode q y + 3 * radixEncode q z =
      radixEncode q x' + 2 * radixEncode q y' + 3 * radixEncode q z' ↔
    ∀ i, x i + 2 * y i + 3 * z i = x' i + 2 * y' i + 3 * z' i := by
  rw [← radixEncode_weighted, ← radixEncode_weighted]
  constructor
  · intro h i
    exact congrFun (radixEncode_injOn hq hleft hright h) i
  · intro h
    exact congrArg (radixEncode q) (funext h)

private def cubeDigits {q : ℕ} (x : Fin 3 → ZMod q) (i : Fin 3) : ℕ := (x i).val

private def cubeEncode {q : ℕ} (x : Fin 3 → ZMod q) : ℕ :=
  (radixEncode (6 * q) (cubeDigits x)).succ

end OMA.ZhaoCubePacking

open OMA.ZhaoCubePacking in
/-- Packing three coordinates in base `6 * q` preserves cardinality and Zhao freeness. -/
theorem OMA.solution : OMA.R_Green16_zhao_question_R1_H2_R2.H2 := by
  intro q hq A hA
  let N := (6 * q) ^ 3
  change A.card ≤ Green16.g N
  let : NeZero q := ⟨hq.ne'⟩
  have hbase : 0 < 6 * q := by omega
  have hd (x : Fin 3 → ZMod q) (i : Fin 3) : cubeDigits x i < q := ZMod.val_lt _
  have hinj : Function.Injective (cubeEncode (q := q)) := by
    intro x y h
    have hx (i : Fin 3) : cubeDigits x i < 6 * q := (hd x i).trans_le (by omega)
    have hy (i : Fin 3) : cubeDigits y i < 6 * q := (hd y i).trans_le (by omega)
    have heq := radixEncode_injOn hbase hx hy (Nat.succ.inj h)
    exact funext fun i => ZMod.val_injective q (congrFun heq i)
  let B := A.image cubeEncode
  have hB : B ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    refine Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt ?_⟩
    calc
      radixEncode (6 * q) (cubeDigits x) ≤ ∑ _i : Fin 3, q * (6 * q) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : i.val ≤ 2 := by omega
        exact Nat.mul_le_mul (hd x i).le (Nat.pow_le_pow_right hbase hi)
      _ = 3 * q * (6 * q) ^ 2 := by simp [Nat.mul_assoc]
      _ < (6 * q) * (6 * q) ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hbase 2)
      _ = (6 * q) ^ 3 := (pow_succ' (6 * q) 2).symm
  have hcol (x y z : Fin 3 → ZMod q) (i : Fin 3) :
      cubeDigits x i + 2 * cubeDigits y i + 3 * cubeDigits z i < 6 * q := by
    have := hd x i
    have := hd y i
    have := hd z i
    omega
  have hfree : Green16.ZhaoSolutionFree B := by
    intro a ha b hb c hc d hd' e he f hf heq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hf
    have hraw : radixEncode (6 * q) (cubeDigits x) + 2 * radixEncode (6 * q) (cubeDigits y) +
          3 * radixEncode (6 * q) (cubeDigits z) =
        radixEncode (6 * q) (cubeDigits X) + 2 * radixEncode (6 * q) (cubeDigits Y) +
          3 * radixEncode (6 * q) (cubeDigits Z) := by
      simp only [cubeEncode, Nat.succ_eq_add_one] at heq
      omega
    have hcoords := (radixEncode_weighted_eq_iff hbase (cubeDigits x) (cubeDigits y) (cubeDigits z)
      (cubeDigits X) (cubeDigits Y) (cubeDigits Z) (hcol x y z) (hcol X Y Z)).mp hraw
    have hmatch := hA x hx y hy z hz X hX Y hY Z hZ (fun i => by
      have hi := congrArg (fun n : ℕ => (n : ZMod q)) (hcoords i)
      simpa only [cubeDigits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hi)
    rcases hmatch with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · intro a
      rfl
    · intro a
      by_cases hx : cubeEncode x = a <;> by_cases hz : cubeEncode z = a <;>
        simp [hx, hz]
  have hcard : B.card = A.card := Finset.card_image_of_injective A hinj
  rw [← hcard]
  exact le_csSup (s := {k : ℕ | ∃ C : Finset ℕ,
    C ⊆ Finset.Icc 1 N ∧ Green16.ZhaoSolutionFree C ∧ C.card = k})
    ⟨(Finset.Icc 1 N).card, by
      rintro _ ⟨C, hC, _, rfl⟩
      exact Finset.card_le_card hC⟩
    ⟨B, hB, hfree, rfl⟩
