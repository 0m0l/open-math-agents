import OMAStatements.S_mo_227647
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212G

noncomputable def zf (k : ℤ) : ℝ := 1 / (k : ℝ) ^ 2

lemma hasSum_zf : HasSum zf (Real.pi ^ 2 / 3) := by
  have h0 := hasSum_zeta_two
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr h0
    simpa using this
  have hA : HasSum (fun n : ℕ => zf n) (Real.pi ^ 2 / 6) := by
    simpa [zf] using h0
  have hB : HasSum (fun n : ℕ => zf (-(n + 1 : ℤ))) (Real.pi ^ 2 / 6) := by
    refine h1.congr_fun (fun n => ?_)
    simp [zf]; ring
  have := hA.of_nat_of_neg_add_one hB
  convert this using 1; ring

lemma zf_pos : 0 < Real.pi ^ 2 / 3 := by positivity

lemma pt1 (s : ℝ) (hs : 0 ≤ s) (c : ℤ → ℂ) (hc0 : c 0 = 0) (k : ℤ) :
    ‖c k‖ ^ 2 ≤ |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2 := by
  by_cases hk : k = 0
  · subst hk; simp [hc0]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have := Int.one_le_abs hk
      rw [← Int.cast_abs]; exact_mod_cast this
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| ^ (2 * s) := Real.one_le_rpow h1 (by linarith)
    exact le_mul_of_one_le_left (sq_nonneg _) h2

lemma pt2 (c : ℤ → ℂ) (hc0 : c 0 = 0) (t : ℝ) (k : ℤ) :
    2 * t * ‖c k‖ ≤ t ^ 2 * zf k + (k : ℝ) ^ 2 * ‖c k‖ ^ 2 := by
  by_cases hk : k = 0
  · subst hk; simp [hc0, zf]
  · have hu : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    rw [← sub_nonneg]
    have : t ^ 2 * zf k + (k : ℝ) ^ 2 * ‖c k‖ ^ 2 - 2 * t * ‖c k‖ =
        (t - (k : ℝ) ^ 2 * ‖c k‖) ^ 2 / (k : ℝ) ^ 2 := by
      unfold zf; field_simp; ring
    rw [this]; positivity

theorem sol : type_of% @OMA.S_mo_227647.main := by
  refine ⟨fun s hs => ⟨fun c hc0 hsum => ?_, ?_⟩, fun c hc0 hsum => ?_, ?_⟩
  · have hs2 : Summable (fun k : ℤ => ‖c k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k => sq_nonneg _) (pt1 s hs c hc0) hsum
    exact ⟨hs2, Summable.tsum_le_tsum (pt1 s hs c hc0) hs2 hsum⟩
  · refine ⟨fun k => if k = 1 then 1 else 0, by simp, ?_, ?_⟩
    · have : (fun k : ℤ => ‖(if k = 1 then (1 : ℂ) else 0)‖ ^ 2) =
          fun k => if k = 1 then (1 : ℝ) else 0 := by
        funext k; split_ifs <;> simp
      rw [this, tsum_ite_eq]; norm_num
    · congr 1; funext k; dsimp only; split_ifs with h
      · subst h; simp
      · simp
  · have hZ := hasSum_zf
    have hb : Summable (fun k : ℤ => ‖c k‖) := by
      refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
        ((hZ.summable.mul_left (1 / 2)).add (hsum.mul_left (1 / 2)))
      have := pt2 c hc0 1 k
      show ‖c k‖ ≤ 1 / 2 * zf k + 1 / 2 * ((k : ℝ) ^ 2 * ‖c k‖ ^ 2)
      linarith
    refine ⟨hb, ?_⟩
    set S := ∑' k : ℤ, ‖c k‖
    set E := ∑' k : ℤ, (k : ℝ) ^ 2 * ‖c k‖ ^ 2
    set Z := Real.pi ^ 2 / 3
    have hZp : 0 < Z := zf_pos
    have key : ∀ t : ℝ, 2 * t * S ≤ t ^ 2 * Z + E := by
      intro t
      exact hasSum_le (pt2 c hc0 t) (hb.hasSum.mul_left (2 * t))
        ((hZ.mul_left (t ^ 2)).add hsum.hasSum)
    have h := key (S / Z)
    have e1 : 2 * (S / Z) * S = 2 * (S ^ 2 / Z) := by ring
    have e2 : (S / Z) ^ 2 * Z = S ^ 2 / Z := by field_simp
    have h3 : S ^ 2 / Z ≤ E := by linarith
    rw [div_le_iff₀ hZp] at h3
    linarith
  · have hZ := hasSum_zf
    have n1 : ∀ k : ℤ, ‖((zf k : ℝ) : ℂ)‖ = zf k := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold zf; positivity)]
    have n2 : ∀ k : ℤ, (k : ℝ) ^ 2 * ‖((zf k : ℝ) : ℂ)‖ ^ 2 = zf k := fun k => by
      rw [n1]
      by_cases hk : k = 0
      · subst hk; simp [zf]
      · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        unfold zf; field_simp
    have f1 : (fun k : ℤ => ‖((zf k : ℝ) : ℂ)‖) = zf := funext n1
    have f2 : (fun k : ℤ => (k : ℝ) ^ 2 * ‖((zf k : ℝ) : ℂ)‖ ^ 2) = zf := funext n2
    refine ⟨fun k => ((zf k : ℝ) : ℂ), by simp [zf], ?_⟩
    beta_reduce
    rw [f1, f2, hZ.tsum_eq]
    exact ⟨hZ.summable, zf_pos, by ring⟩

end OMA.X212G

theorem OMA.solution : type_of% @OMA.S_mo_227647.main := OMA.X212G.sol
