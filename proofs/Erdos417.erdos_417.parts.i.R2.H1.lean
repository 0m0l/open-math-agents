-- Credit: @longvvy
import OMAReductions.R_Erdos417_erdos_417_parts_i_R2
import Mathlib

/-!
# Erdos417.erdos_417.parts.i.R2.H1: Quadratic growth of distinct totients

For `m = 2^(a + 1) * 3^(b + 1)` with `0 ≤ a, b < k` and `k = (Nat.log 2 ⌊x⌋₊) / 4`,
we have `m ≤ 2^(3k) ≤ ⌊x⌋₊ ≤ x` and `φ(m) = 2^(a + 1) * 3^b`, yielding `k^2` distinct
totients in `D x`. Hence `(Nat.log 2 ⌊x⌋₊ + 1) / (D x).ncard ≤ 8 / k → 0` as `x → ∞`.
-/

open Nat Set Filter
open scoped Topology

private lemma pow2_mul_pow3_inj :
    Function.Injective (fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 3 ^ p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp at h
  have h2_le (u₁ u₂ v₁ v₂ : ℕ) (heq : 2 ^ u₁ * 3 ^ v₁ = 2 ^ u₂ * 3 ^ v₂) (hle : u₁ ≤ u₂) :
      u₁ = u₂ := by
    by_contra hne
    have hlt : u₁ < u₂ := lt_of_le_of_ne hle hne
    have hsub : 2 ^ u₁ * 3 ^ v₁ = 2 ^ u₁ * (2 ^ (u₂ - u₁) * 3 ^ v₂) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    have hcancel := Nat.mul_left_cancel (by positivity : 0 < 2 ^ u₁) hsub
    have hdvd2 : 2 ∣ 3 ^ v₁ := by
      rw [hcancel, show u₂ - u₁ = (u₂ - u₁ - 1) + 1 by omega, pow_succ' 2, mul_assoc]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime 2 (3 ^ v₁) := (by decide : Nat.Coprime 2 3).pow_right v₁
    have h2dvd1 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 2) hdvd2
      rwa [hcop] at this
    omega
  have ha : a₁ + 1 = a₂ + 1 := by
    rcases le_total (a₁ + 1) (a₂ + 1) with hle | hle
    · exact h2_le _ _ _ _ h hle
    · exact (h2_le _ _ _ _ h.symm hle).symm
  have ha' : a₁ = a₂ := by omega
  subst ha'
  have hb3 : 3 ^ b₁ = 3 ^ b₂ := Nat.mul_left_cancel (by positivity : 0 < 2 ^ (a₁ + 1)) h
  have hb : b₁ = b₂ := Nat.pow_right_injective (by decide : 1 < 3) hb3
  simp [hb]

private lemma totient_two_pow_mul_three_pow (a b : ℕ) :
    (2 ^ (a + 1) * 3 ^ (b + 1)).totient = 2 ^ (a + 1) * 3 ^ b := by
  have hcop : Nat.Coprime (2 ^ (a + 1)) (3 ^ (b + 1)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two a,
    Nat.totient_prime_pow_succ Nat.prime_three b]
  ring

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_i_R2.H1 := by
  classical
  dsimp only [OMA.R_Erdos417_erdos_417_parts_i_R2.H1]
  have hbound : ∀ᶠ x : ℝ in atTop,
      ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) / ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ) ≤
        8 / ((Nat.log 2 ⌊x⌋₊ / 4 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hfl16 : 16 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hL4 : 4 ≤ Nat.log 2 ⌊x⌋₊ := by
      rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)]
      omega
    set L := Nat.log 2 ⌊x⌋₊
    set k := L / 4
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hLk : L + 1 ≤ 8 * k := by dsimp [k]; omega
    let S : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
    let f : ℕ × ℕ → ℕ := fun p => (2 ^ (p.1 + 1) * 3 ^ (p.2 + 1)).totient
    have hinj : Function.Injective f := by
      intro p q hpq
      dsimp [f] at hpq
      rw [totient_two_pow_mul_three_pow, totient_two_pow_mul_three_pow] at hpq
      exact pow2_mul_pow3_inj hpq
    have hsub : ((S.image f : Finset ℕ) : Set ℕ) ⊆
        totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x} := by
      rintro v hv
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_range, S] at hv
      rcases hv with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      refine ⟨2 ^ (a + 1) * 3 ^ (b + 1), ⟨Nat.mul_pos (by positivity) (by positivity), ?_⟩, rfl⟩
      have hpow_le : 2 ^ (a + 1) * 3 ^ (b + 1) ≤ ⌊x⌋₊ := by
        calc
          2 ^ (a + 1) * 3 ^ (b + 1) ≤ 2 ^ (a + 1) * 4 ^ (b + 1) := by gcongr; decide
          _ = 2 ^ (a + 1 + 2 * (b + 1)) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [k] at ha hb; omega)
          _ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr hpow_le).trans (Nat.floor_le hx0)
    have hfin : (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).Finite :=
      ((Set.finite_Iic ⌊x⌋₊).subset fun _ hm => Nat.le_floor hm.2).image totient
    have hcard : k * k ≤ (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard := by
      have h1 : (S.image f).card = k * k := by
        rw [Finset.card_image_of_injective S hinj, Finset.card_product, Finset.card_range]
      calc
        k * k = ((S.image f : Finset ℕ) : Set ℕ).ncard := by
          rw [Set.ncard_coe_finset, h1]
        _ ≤ (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard := Set.ncard_le_ncard hsub hfin
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hcard_pos : (0 : ℝ) < ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ) := by
      have : 0 < k * k := by positivity
      exact_mod_cast (this.trans_le hcard)
    have hcardR : (k : ℝ) * (k : ℝ) ≤ ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ) := by
      exact_mod_cast hcard
    have hnumR : (L : ℝ) + 1 ≤ 8 * (k : ℝ) := by exact_mod_cast hLk
    calc
      ((L : ℝ) + 1) / ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ)
          ≤ (8 * (k : ℝ)) / ((k : ℝ) * (k : ℝ)) := by
        gcongr
      _ = 8 / (k : ℝ) := by field_simp
  have hnonneg : ∀ᶠ x : ℝ in atTop,
      (0 : ℝ) ≤ ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) /
        ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ) := by
    filter_upwards with x
    positivity
  have hlog_top : Tendsto (fun x : ℝ => ((Nat.log 2 ⌊x⌋₊ / 4 : ℕ) : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop ((2 ^ (4 * N) : ℕ) : ℝ)] with x hx
    have hfl : 2 ^ (4 * N) ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hlog : 4 * N ≤ Nat.log 2 ⌊x⌋₊ :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
        have : 0 < 2 ^ (4 * N) := by positivity
        omega)).mpr hfl
    have hk : N ≤ Nat.log 2 ⌊x⌋₊ / 4 := by omega
    exact le_trans hN.le (Nat.cast_le.mpr hk)
  have hzero : Tendsto (fun x : ℝ => (8 : ℝ) / ((Nat.log 2 ⌊x⌋₊ / 4 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero hnonneg hbound
