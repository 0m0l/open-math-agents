import OMAStatements.S_mo_263479
import Mathlib
-- Credit: @pankajarm

namespace OMA.X263479

theorem part1 (lam c : ℕ → ℝ) (S : Finset ℕ) (s t Λ : ℝ) (hl : ∀ k, 0 ≤ lam k) (hst : s ≤ t)
    (hΛ : 0 ≤ Λ) :
    ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ t * (c k) ^ 2 ≤
        (1 + Λ) ^ (t - s) * ∑ k ∈ S, (1 + lam k) ^ s * (c k) ^ 2 := by
  rw [Finset.mul_sum]
  calc ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ t * (c k) ^ 2
      ≤ ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + Λ) ^ (t - s) * ((1 + lam k) ^ s * (c k) ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : lam k ≤ Λ := (Finset.mem_filter.mp hk).2
        have hpos : 0 < 1 + lam k := by linarith [hl k]
        have e : (1 + lam k) ^ t = (1 + lam k) ^ (t - s) * (1 + lam k) ^ s := by
          rw [← Real.rpow_add hpos]; ring_nf
        rw [e, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
        exact Real.rpow_le_rpow hpos.le (by linarith) (by linarith)
    _ ≤ ∑ k ∈ S, (1 + Λ) ^ (t - s) * ((1 + lam k) ^ s * (c k) ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro k _ _
        have hpos : 0 < 1 + lam k := by linarith [hl k]
        positivity

theorem part1eq (lam : ℕ → ℝ) (S : Finset ℕ) (s t Λ : ℝ) (hl : ∀ k, 0 ≤ lam k)
    (k₀ : ℕ) (hk₀ : k₀ ∈ S) (hlk : lam k₀ = Λ) :
    ∑ k ∈ S.filter (fun k => lam k ≤ Λ), (1 + lam k) ^ t * ((fun k => if k = k₀ then (1:ℝ) else 0) k) ^ 2 =
          (1 + Λ) ^ (t - s) * ∑ k ∈ S, (1 + lam k) ^ s * ((fun k => if k = k₀ then (1:ℝ) else 0) k) ^ 2 := by
  have hm : k₀ ∈ S.filter (fun k => lam k ≤ Λ) := Finset.mem_filter.mpr ⟨hk₀, hlk.le⟩
  rw [Finset.sum_eq_single_of_mem k₀ hm, Finset.sum_eq_single_of_mem k₀ hk₀]
  · simp only [if_true, one_pow, mul_one, hlk]
    have hpos : 0 < 1 + Λ := by linarith [hl k₀]
    rw [← Real.rpow_add hpos]; ring_nf
  · intro b _ hb; simp [hb]
  · intro b _ hb; simp [hb]

theorem part2 (d p s n : ℝ) (hd : 0 ≤ d) (hp : 2 ≤ p) (hs : s ≤ 0) (hn : 1 ≤ n) :
    ((1 + n ^ 2) ^ (d * (1 / 2 - 1 / p) - s)) ^ (1 / 2 : ℝ) ≤
        2 ^ ((d * (1 / 2 - 1 / p) - s) / 2) * n ^ (d * (1 / 2 - 1 / p) - s) := by
  set u := d * (1 / 2 - 1 / p) - s with hu
  have h1p : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have hu0 : 0 ≤ u := by
    have : 0 ≤ d * (1 / 2 - 1 / p) := mul_nonneg hd (by linarith)
    linarith
  have hn0 : 0 ≤ n := by linarith
  have hA : 0 ≤ 1 + n ^ 2 := by positivity
  rw [← Real.rpow_mul hA]
  have hle : 1 + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
  calc (1 + n ^ 2) ^ (u * (1 / 2)) ≤ (2 * n ^ 2) ^ (u * (1 / 2)) :=
        Real.rpow_le_rpow hA hle (by positivity)
    _ = 2 ^ (u / 2) * n ^ u := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        · ring_nf
        · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
          congr 1; push_cast; ring

end OMA.X263479

theorem OMA.solution : type_of% @OMA.S_mo_263479.main := by
  refine ⟨fun lam c S s t Λ hl hst hΛ => ⟨OMA.X263479.part1 lam c S s t Λ hl hst hΛ,
    fun k₀ hk₀ hlk => OMA.X263479.part1eq lam S s t Λ hl k₀ hk₀ hlk⟩, ?_⟩
  intro d p s n hd hp hs hn
  exact OMA.X263479.part2 d p s n hd hp hs hn
