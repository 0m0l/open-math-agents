import OMAStatements.S_mo_422667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422667.main := by
  refine ⟨fun {E L R} _ _ a b => ⟨fun ⟨x, y, hx, hy, he⟩ => ?_, fun ⟨x, y, hx, hy, he⟩ => ?_⟩,
    fun p q r s => ⟨fun ⟨hp, hq, hr, hs, h1, h2, h3⟩ => ?_, fun ⟨k, hk, h1, h2, h3, h4⟩ => ?_⟩⟩
  · classical
    set D : ℕ := (∏ i, (x i).den) * ∏ j, (y j).den with hD
    have hDpos : 0 < D := by
      apply Nat.mul_pos <;> apply Finset.prod_pos <;> intro i _ <;> exact Rat.den_pos _
    have intx : ∀ i, ∃ n : ℕ, (n : ℚ) = x i * D := by
      intro i
      have hdvd : (x i).den ∣ D := by
        rw [hD]; exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(x i).num.toNat * c, ?_⟩
      have hnum : 0 < (x i).num := Rat.num_pos.mpr (hx i)
      rw [hc, Nat.cast_mul, Nat.cast_mul]
      have : ((x i).num.toNat : ℚ) = ((x i).num : ℚ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
      rw [this]
      nth_rewrite 2 [← Rat.num_div_den (x i)]
      field_simp
    have inty : ∀ j, ∃ n : ℕ, (n : ℚ) = y j * D := by
      intro j
      have hdvd : (y j).den ∣ D := by
        rw [hD]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(y j).num.toNat * c, ?_⟩
      have hnum : 0 < (y j).num := Rat.num_pos.mpr (hy j)
      rw [hc, Nat.cast_mul, Nat.cast_mul]
      have : ((y j).num.toNat : ℚ) = ((y j).num : ℚ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
      rw [this]
      nth_rewrite 2 [← Rat.num_div_den (y j)]
      field_simp
    choose X hX using intx
    choose Y hY using inty
    refine ⟨X, Y, fun i => ?_, fun j => ?_, fun e => ?_⟩
    · have : (0 : ℚ) < X i := by rw [hX]; exact mul_pos (hx i) (by exact_mod_cast hDpos)
      exact_mod_cast this
    · have : (0 : ℚ) < Y j := by rw [hY]; exact mul_pos (hy j) (by exact_mod_cast hDpos)
      exact_mod_cast this
    · have h := he e
      have : ((∑ i, a e i * X i : ℕ) : ℚ) = ((∑ j, b e j * Y j : ℕ) : ℚ) := by
        push_cast
        simp only [hX, hY, ← mul_assoc, ← Finset.sum_mul, h]
      exact_mod_cast this
  · refine ⟨fun i => (x i : ℚ), fun j => (y j : ℚ), fun i => by dsimp only; exact_mod_cast hx i,
      fun j => by dsimp only; exact_mod_cast hy j, fun e => by dsimp only; exact_mod_cast he e⟩
  · obtain ⟨k, rfl⟩ : 2 ∣ r := by omega
    exact ⟨k, by omega, by omega, by omega, by omega, by omega⟩
  · subst h1 h2 h3 h4
    omega
