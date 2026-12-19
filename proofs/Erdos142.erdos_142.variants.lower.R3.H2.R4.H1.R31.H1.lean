import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31

/-! Transfer summable profiles between geometric grids by an injection with a
finite first coordinate. The values at the new nodes may be any nonnegative
function dominated by the next node of the original grid. -/
namespace Erdos142GeometricTransfer
open Filter
private def level (a b j : ℕ) := Nat.log a (b^j)+1

private theorem limited {a b i j : ℕ} (ha : 2≤a) (hb : 2≤b) (order : i<j)
    (same : i%a=j%a) : level a b i<level a b j := by
  have div := (Nat.modEq_iff_dvd' order.le).mp (show i≡j [MOD a] from same)
  have dist := Nat.le_of_dvd (Nat.sub_pos_of_lt order) div
  have shift : a≤b^a := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hb a)
  have floor := Nat.pow_log_le_self a (pow_pos (by omega : 0<b) i).ne'
  have rise : a^(Nat.log a (b^i)+1)≤b^j := calc
    _ ≤ b^i*b^a := by rw [pow_succ]; exact Nat.mul_le_mul floor shift
    _ = b^(i+a) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have jump := Nat.le_log_of_pow_le (by omega : 1<a) rise
  unfold level; omega

theorem transfer {g h : ℕ→ℝ} {a b : ℕ} (ha : 2≤a) (hb : 2≤b)
    (gn : ∀ n,0≤g n) (hn : ∀ n,0≤h n)
    (compare : ∀ j,h (b^j)≤g (a^(Nat.log a (b^j)+1)))
    (orig : Summable (fun j : ℕ => g (a^j)/(a:ℝ)^j)) :
    Summable (fun j : ℕ => h (b^j)/(b:ℝ)^j) := by
  let key (j : ℕ) : Fin a × ℕ := (⟨j%a,Nat.mod_lt _ (by omega)⟩,level a b j)
  have inj : Function.Injective key := by
    intro i j eq
    have same := congrArg (fun z : Fin a×ℕ => z.1.val) eq
    have lv := congrArg Prod.snd eq
    change i%a=j%a at same
    change level a b i=level a b j at lv
    rcases lt_trichotomy i j with h|h|h
    · exact ((limited ha hb h same).ne lv).elim
    · exact h
    · exact ((limited ha hb h same.symm).ne lv.symm).elim
  let f (q : Fin a×ℕ) := g (a^q.2)/(a:ℝ)^q.2
  have pos : 0≤f := fun q => div_nonneg (gn _) (by positivity)
  have sum : Summable f := (summable_prod_of_nonneg pos).mpr ⟨fun _ => orig,(hasSum_fintype _).summable⟩
  have maj := (sum.comp_injective inj).mul_left (a:ℝ)
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (hn _) (by positivity)) _ maj
  intro j
  have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have bound : (a:ℝ)^(level a b j)≤(b:ℝ)^j*a := by
    unfold level
    exact_mod_cast (show a^(Nat.log a (b^j)+1)≤b^j*a by
      rw [pow_succ]; exact Nat.mul_le_mul_right a (Nat.pow_log_le_self a (pow_pos (by omega : 0<b) j).ne'))
  change h (b^j)/(b:ℝ)^j≤(a:ℝ)*(g (a^(level a b j))/(a:ℝ)^(level a b j))
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos bp _) (pow_pos ap _)).mpr
  have cmp := mul_le_mul_of_nonneg_right (compare j) (pow_pos ap (level a b j)).le
  change h (b^j)*_≤g (a^(level a b j))*_ at cmp
  nlinarith only [cmp,mul_le_mul_of_nonneg_left bound (gn (a^(level a b j)))]
end Erdos142GeometricTransfer

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31.H1 := by
  intro g a b nonneg mono ha hb orig
  apply Erdos142GeometricTransfer.transfer ha hb nonneg nonneg _ orig
  intro j
  exact mono (Nat.lt_pow_succ_log_self (by omega : 1<a) (b^j)).le
