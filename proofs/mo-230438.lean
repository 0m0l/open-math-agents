import OMAStatements.S_mo_230438
import Mathlib

open Set Filter OMA.S_mo_230438 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230438.main) := by
  intro h
  let G (x : ℝ) : ℝ := (99 * x + x ^ 3) / 100
  have Gs : StrictMonoOn G (Icc 0 1) := fun a ha b hb hab => by
    have := pow_le_pow_left₀ ha.1 hab.le 3; dsimp [G]; linarith
  have rts (x : ℝ) (hx : x ∈ Icc 0 1) : ∃ y ∈ Icc (0 : ℝ) 1, G y = 1 - x :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) (by dsimp [G]; fun_prop) (by simp [G]; constructor <;> linarith [hx.1, hx.2])
  let H (x : ℝ) : ℝ := if hx : x ∈ Icc (0 : ℝ) 1 then 1 - Classical.choose (rts x hx) else 0
  have Hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : H x ∈ Icc (0 : ℝ) 1 ∧ G (1 - H x) = 1 - x := by
    have hr := Classical.choose_spec (rts x hx); simp only [H, dif_pos hx]
    exact ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩, by convert hr.2 using 1 <;> ring⟩
  have Hv (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hG : G y = 1 - x) : H x = 1 - y := by
    have hh := Hp x hx
    have heq : 1 - H x = y := Gs.injOn ⟨by linarith [hh.1.2], by linarith [hh.1.1]⟩ hy (hh.2.trans hG.symm)
    linarith
  have Gpgf : IsPGF G := by
    let q : ℕ → ℝ := fun k => (if k = 1 then 99 / 100 else 0) + (if k = 3 then 1 / 100 else 0)
    refine ⟨q, fun k => by dsimp [q]; split_ifs <;> norm_num, by norm_num [q], ?_, fun x _ => ?_⟩
    · convert (hasSum_ite_eq (1 : ℕ) (99 / 100 : ℝ)).add (hasSum_ite_eq (3 : ℕ) (1 / 100 : ℝ)) using 1 <;> norm_num [q]
    · convert (hasSum_ite_eq (1 : ℕ) ((99 / 100 : ℝ) * x)).add (hasSum_ite_eq (3 : ℕ) ((1 / 100 : ℝ) * x ^ 3)) using 1
      · ext k; dsimp [q]; split_ifs <;> simp_all
      · dsimp [G]; ring
  obtain ⟨q, hq, hq0, _, hval⟩ := h G H Gpgf Hp
  have h1 := (hval (10171 / 100000) (by norm_num)).div_const (10171 / 100000)
  have h2 := (hval (20288 / 100000) (by norm_num)).div_const (20288 / 100000)
  have h3 := (hval (30357 / 100000) (by norm_num)).div_const (30357 / 100000)
  have hi := hasSum_le (fun k => by
    cases k with
    | zero => simp [hq0]
    | succ k =>
      have hp := (convexOn_pow k (𝕜 := ℝ)).2 (by norm_num : (10171 / 100000 : ℝ) ∈ Ici 0)
        (by norm_num : (30357 / 100000 : ℝ) ∈ Ici 0) (by norm_num : (0 : ℝ) ≤ 10069 / 20186)
        (by norm_num : (0 : ℝ) ≤ 10117 / 20186) (by norm_num)
      have hx : (10069 / 20186 : ℝ) * (10171 / 100000) + (10117 / 20186) * (30357 / 100000) = 20288 / 100000 := by norm_num
      simp only [smul_eq_mul, hx] at hp
      have := mul_le_mul_of_nonneg_left hp (hq (k + 1)); simp only [pow_succ]; field_simp; nlinarith)
    h2 ((h1.mul_left (10069 / 20186)).add (h3.mul_left (10117 / 20186)))
  have v1 : H (10171 / 100000) = 1 / 10 := by linarith [Hv (10171 / 100000) (9 / 10) (by norm_num) (by norm_num) (by norm_num [G])]
  have v2 : H (20288 / 100000) = 2 / 10 := by linarith [Hv (20288 / 100000) (8 / 10) (by norm_num) (by norm_num) (by norm_num [G])]
  have v3 : H (30357 / 100000) = 3 / 10 := by linarith [Hv (30357 / 100000) (7 / 10) (by norm_num) (by norm_num) (by norm_num [G])]
  rw [v1, v2, v3] at hi; norm_num at hi
