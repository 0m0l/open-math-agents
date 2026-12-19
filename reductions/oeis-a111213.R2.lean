import OMAStatements.S_oeis_a111213

-- A111213, credited to @vick33, after the exceptional-square-bin route of @classicluna.
-- The sole analytic input is a weak corollary of Bazzanella (Arch. Math. 75 (2000), Thm. 1).
open Finset Filter Real Nat
open scoped Classical
namespace OMA.R_oeis_a111213_R2

/-- A Chebyshev bound at eighth powers suffices to dominate the exceptional set. -/
theorem many_odd_primes (M : ℕ) {m : ℕ} (hm : 64+M ≤ m) :
    M+m^6 < Nat.primeCounting (m^8) := by
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm64 : 64 ≤ (m:ℝ) := by exact_mod_cast (show 64 ≤ m by omega)
  have hM : (M:ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  have hl : 0 < Real.log ((m:ℝ)^8) := Real.log_pos (one_lt_pow₀ hm1 (by decide))
  have hlm : Real.log ((m:ℝ)^8) ≤ 8*m := by
    rw [Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (m:ℝ))]
  have htop : Real.log ((m:ℝ)^8+1) ≤ 8*m+1 := by
    have := Real.log_le_log (by positivity : 0 < (m:ℝ)^8+1) (show (m:ℝ)^8+1 ≤ 2*m^8 by nlinarith [one_le_pow₀ hm1.le (n:=8)])
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := Chebyshev.pi_ge (m^8)
  push_cast at hp
  have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbig : 8*(m:ℝ)*((M:ℝ)+m^6)+(8*m+1) < m^8/2 := by
    have h1 : (m:ℝ)^6 ≥ m := by exact le_self_pow₀ hm1.le (by decide)
    have h7 : (m:ℝ)^7 ≥ m := by exact le_self_pow₀ hm1.le (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hm64 (show 0 ≤ (m:ℝ)^7 by positivity),
      mul_le_mul_of_nonneg_right hM (show 0 ≤ (m:ℝ) by positivity),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m:ℝ) by positivity)]
  have hratio : (M:ℝ)+m^6 < (m^8*Real.log 2-Real.log (m^8+1))/Real.log (m^8) := by
    rw [lt_div_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (m:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_left hlm (show 0 ≤ (M:ℝ)+m^6 by positivity)]
  exact_mod_cast hratio.trans_le hp

theorem finite_good_forces_bad (B N : ℕ)
    (hB : ∀ p : ℕ, Nat.Prime p → Nat.Prime (2*Nat.sqrt p+1) → p ≤ B) :
    Nat.primeCounting N ≤ 2*B+4 +
      ((range (N+1)).filter (fun k : ℕ => ¬∃ p : ℕ, p.Prime ∧ k^2 < p ∧ p < (k+1)^2)).card := by
  classical
  let E := (range (N+1)).filter (fun k : ℕ => ¬∃ p : ℕ, p.Prime ∧ k^2 < p ∧ p < (k+1)^2)
  have hsub : Nat.primesLE N ⊆ range (2*B+4) ∪ E.image (fun k => 2*k+1) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primesLE hq
    have hqN := (Nat.mem_primesLE.mp hq).1
    by_cases hsmall : q < 2*B+4
    · exact mem_union_left _ (mem_range.mpr hsmall)
    have hodd : q%2=1 := by rcases hqp.eq_two_or_odd with h|h <;> omega
    let k := q/2
    have hkq : 2*k+1=q := by dsimp [k]; omega
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,hkq⟩
    rintro ⟨p,hp,hlo,hhi⟩
    have hs : k=p.sqrt := Nat.eq_sqrt'.mpr ⟨hlo.le,hhi⟩
    have hb := hB p hp (by rwa [← hs,hkq])
    have hl := Nat.le_mul_self k
    nlinarith
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    rw [card_range]; exact Nat.add_le_add_left card_image_le _))

/-- Fewer than t³+1 square bins through t⁴ are empty for all sufficiently large t.
Bazzanella's exceptional-set estimate supplies this with room to spare. -/
def H1 : Prop := ∀ᶠ t : ℕ in atTop, ((range (t^4+1)).filter (fun k : ℕ =>
    ¬∃ p : ℕ, p.Prime ∧ k^2 < p ∧ p < (k+1)^2)).card ≤ t^3

/-- Enough prime side lengths exist to exceed the exceptional count. -/
def H2 : Prop := ∀ (M m : ℕ), 64+M ≤ m → M+m^6 < Nat.primeCounting (m^8)

theorem side_length_supply : H2 := fun M _ hm => many_odd_primes M hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111213.main := by
  intro hs hprimes hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  let m := 64+(2*B+4)+T
  have h1 := hprimes (2*B+4) m (by dsimp [m]; omega)
  have h2 := finite_good_forces_bad B (m^8) fun p hp hsp => hB ⟨hp,hsp⟩
  have hTm : T ≤ m^2 := by dsimp [m]; nlinarith
  have h3 := hT (m^2) hTm
  rw [← pow_mul,← pow_mul] at h3
  exact (not_lt_of_ge (h2.trans (Nat.add_le_add_left h3 _))) h1
theorem infinitude_of_sparse_empty_bins (hs : H1) : OMA.S_oeis_a111213.contributing.Infinite :=
  main hs side_length_supply

end OMA.R_oeis_a111213_R2
