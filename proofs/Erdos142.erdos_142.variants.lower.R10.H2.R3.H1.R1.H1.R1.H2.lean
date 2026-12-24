import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1

/-!
Proof of `Erdos142.erdos_142.variants.lower.R10.H2.R3.H1.R1.H1.R1.H2`:
1. Covering `{1, ..., N}` by `q` translates of `{1, ..., L}` (`N ≤ q * L`) gives
   `r k N ≤ q * r k L` by translation invariance of `k`-AP-free sets.
2. For `N ≥ 16`, let `m = Nat.log 2 N / 2 ≥ 2`. Every `j ∈ Ico m (2 * m)` satisfies
   `2 ^ j ≤ N`, hence `(r k N : ℝ) / N ≤ 2 * (r k (2 ^ j) : ℝ) / 2 ^ j` and
   `(m : ℝ) ^ 3 ≤ (j : ℝ) ^ 3`.
3. Summing over the `m` indices in `Ico m (2 * m)` yields
   `(m : ℝ) ^ 4 * r k N ≤ N * (2 * ∑ j ∈ Ico m (2 * m), j ^ 3 * r k (2 ^ j) / 2 ^ j)`.
4. Since `N < 2 ^ (Nat.log 2 N + 1)` and `log 2 ≤ 1`, `log N ≤ 4 * m`, so
   `log N ^ 4 ≤ 256 * m ^ 4` and `2 * 256 = 512 ≤ 1024`.
-/

-- Step Erdos142.erdos_142.variants.lower.R10.H2.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R10.H2.R3.H1.R1.H1.R1
-- Credit: @ordinarybob

namespace OMA.Proof_Erdos142_R10_H2_R3_H1_R1_H1_R1_H2

open Erdos142 Filter Real
open scoped BigOperators

private lemma card_le_r_of_apFree {k L : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 L) (hfree : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    S.card ≤ r k L := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨L, ?_⟩
    rintro m ⟨T, hT, _, rfl⟩
    calc T.card ≤ (Finset.Icc 1 L).card := Finset.card_le_card hT
      _ = L := by simp
  · exact ⟨S, hsub, hfree, rfl⟩

private lemma r_le_mul_of_le_mul {k N L q : ℕ} (hk : 1 ≤ k) (hL : 0 < L) (hN : N ≤ q * L) :
    r k N ≤ q * r k L := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, rfl⟩
    have hkpos : 0 < (k : ℕ∞) := by exact_mod_cast hk
    simp [Set.IsAPOfLengthFree, Set.not_isAPOfLength_empty hkpos]
  · rintro n ⟨A, hAsub, hAfree, rfl⟩
    have hmaps : ∀ x ∈ A, (x - 1) / L ∈ Finset.range q := by
      intro x hx
      obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hAsub hx)
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ t ∈ Finset.range q, (A.filter fun x => (x - 1) / L = t).card
        ≤ ∑ _t ∈ Finset.range q, r k L := by
          apply Finset.sum_le_sum
          intro t _
          let At := A.filter fun x => (x - 1) / L = t
          have hbounds : ∀ x ∈ At, t * L + 1 ≤ x ∧ x ≤ (t + 1) * L := by
            intro x hx
            obtain ⟨hxA, hdiv⟩ := Finset.mem_filter.mp hx
            obtain ⟨hx1, _⟩ := Finset.mem_Icc.mp (hAsub hxA)
            have hdm := Nat.div_add_mod (x - 1) L
            have hml := Nat.mod_lt (x - 1) hL
            rw [hdiv] at hdm
            have hcomm : L * t = t * L := Nat.mul_comm L t
            have hsucc : (t + 1) * L = t * L + L := by ring
            omega
          let Bt := At.image (fun x => x - t * L)
          have hinj : Set.InjOn (fun x => x - t * L) (At : Set ℕ) := by
            intro x hx y hy heq
            dsimp only at heq
            have hx' := (hbounds x hx).1
            have hy' := (hbounds y hy).1
            omega
          have hBt_sub : Bt ⊆ Finset.Icc 1 L := by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            have hb := hbounds x hx
            have hsucc : (t + 1) * L = t * L + L := by ring
            rw [Finset.mem_Icc]
            omega
          have hBt_free : (Bt : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
            intro s hsSub hsAP
            obtain ⟨a, d, hcard, hset⟩ := hsAP
            let s' : Set ℕ := (fun y => y + t * L) '' s
            have hs'_sub : s' ⊆ (A : Set ℕ) := by
              rintro z ⟨y, hy, rfl⟩
              have hyBt : y ∈ Bt := hsSub hy
              obtain ⟨x, hxAt, rfl⟩ := Finset.mem_image.mp hyBt
              have hxA : x ∈ A := (Finset.mem_filter.mp hxAt).1
              have hle : t * L ≤ x := by have := (hbounds x hxAt).1; omega
              simpa [Nat.sub_add_cancel hle] using hxA
            have hs'_card : ENat.card s' = (k : ℕ∞) := by
              have hinj_add : Function.Injective (fun y : ℕ => y + t * L) :=
                fun _ _ h => Nat.add_right_cancel h
              rw [← hcard]
              exact Set.InjOn.encard_image (hinj_add.injOn)
            have hs'_AP : s'.IsAPOfLength (k : ℕ∞) := by
              refine ⟨a + t * L, d, hs'_card, ?_⟩
              ext z
              simp only [s', Set.mem_image, Set.mem_ofPred_eq, hset]
              constructor
              · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
                exact ⟨i, hi, by simp only [smul_eq_mul]; omega⟩
              · rintro ⟨i, hi, rfl⟩
                exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp only [smul_eq_mul]; omega⟩
            exact hAfree s' hs'_sub hs'_AP
          calc At.card = Bt.card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ r k L := card_le_r_of_apFree hBt_sub hBt_free
      _ = q * r k L := by simp

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1.H2 := by
  intro k hk
  filter_upwards [eventually_ge_atTop 16] with N hN16
  dsimp only
  set m : ℕ := Nat.log 2 N / 2
  have hlog4 : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 4 ≤ N)
  have hm2 : 2 ≤ m := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  -- Step 1: Termwise lower bound on each j ∈ Ico m (2 * m)
  have hterm : ∀ j ∈ Finset.Ico m (2 * m),
      (m : ℝ) ^ 3 * (r k N : ℝ) / (N : ℝ) ≤
        2 * ((j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
    intro j hj
    obtain ⟨hmj, hj2m⟩ := Finset.mem_Ico.mp hj
    have hj_le_log : j ≤ Nat.log 2 N := by omega
    have h2j_le_N : 2 ^ j ≤ N :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj_le_log).trans
        (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < 2)
    have h2j_pos_r : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hN_le_q : N ≤ (N / 2 ^ j + 1) * 2 ^ j := by
      have hdm := Nat.div_add_mod N (2 ^ j)
      have hml := Nat.mod_lt N h2j_pos
      have hcomm : 2 ^ j * (N / 2 ^ j) = (N / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      have hsucc : (N / 2 ^ j + 1) * 2 ^ j = (N / 2 ^ j) * 2 ^ j + 2 ^ j := by ring
      omega
    have hr_le : r k N ≤ (N / 2 ^ j + 1) * r k (2 ^ j) :=
      r_le_mul_of_le_mul (by omega) h2j_pos hN_le_q
    have hq_le : ((N / 2 ^ j + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (2 : ℝ) ^ j := by
      have hdiv_le : ((N / 2 ^ j : ℕ) : ℝ) * (2 : ℝ) ^ j ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N (2 ^ j)
      have h1 : ((N / 2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j :=
        (le_div_iff₀ h2j_pos_r).mpr hdiv_le
      have h2j_le_r : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast h2j_le_N
      have h2 : (1 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j :=
        (le_div_iff₀ h2j_pos_r).mpr (by linarith)
      have hcast : ((N / 2 ^ j + 1 : ℕ) : ℝ) = ((N / 2 ^ j : ℕ) : ℝ) + 1 := by
        simp [Nat.cast_add]
      have h2eq : 2 * (N : ℝ) / (2 : ℝ) ^ j = (N : ℝ) / (2 : ℝ) ^ j + (N : ℝ) / (2 : ℝ) ^ j := by
        ring
      linarith
    have hr_real : (r k N : ℝ) ≤ 2 * (N : ℝ) / (2 : ℝ) ^ j * (r k (2 ^ j) : ℝ) := by
      have hcast : (r k N : ℝ) ≤ ((N / 2 ^ j + 1 : ℕ) : ℝ) * (r k (2 ^ j) : ℝ) := by
        exact_mod_cast hr_le
      exact hcast.trans (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _))
    have hdens : (r k N : ℝ) / (N : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := by
      rw [div_le_iff₀ hN_pos]
      calc (r k N : ℝ) ≤ 2 * (N : ℝ) / (2 : ℝ) ^ j * (r k (2 ^ j) : ℝ) := hr_real
        _ = 2 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j * (N : ℝ) := by ring
    have hmj_r : (m : ℝ) ^ 3 ≤ (j : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmj) 3
    calc (m : ℝ) ^ 3 * (r k N : ℝ) / (N : ℝ)
        = (m : ℝ) ^ 3 * ((r k N : ℝ) / (N : ℝ)) := by ring
      _ ≤ (j : ℝ) ^ 3 * (2 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) :=
          mul_le_mul hmj_r hdens (by positivity) (by positivity)
      _ = 2 * ((j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by ring
  -- Step 2: Sum over the m scales j ∈ Ico m (2 * m)
  have hsum : (m : ℝ) ^ 4 * (r k N : ℝ) / (N : ℝ) ≤
      2 * ∑ j ∈ Finset.Ico m (2 * m), (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := by
    have hcard : (Finset.Ico m (2 * m)).card = m := by
      rw [Nat.card_Ico]
      omega
    calc (m : ℝ) ^ 4 * (r k N : ℝ) / (N : ℝ)
        = (m : ℝ) * ((m : ℝ) ^ 3 * (r k N : ℝ) / (N : ℝ)) := by ring
      _ = ∑ _j ∈ Finset.Ico m (2 * m), ((m : ℝ) ^ 3 * (r k N : ℝ) / (N : ℝ)) := by
          simp [hcard]
      _ ≤ ∑ j ∈ Finset.Ico m (2 * m), (2 * ((j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) :=
          Finset.sum_le_sum hterm
      _ = 2 * ∑ j ∈ Finset.Ico m (2 * m), (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
  -- Step 3: Compare log N with 4 * m
  have hlog_le : log (N : ℝ) ≤ 4 * (m : ℝ) := by
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hlt_r : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hlt.le
    have h1 : log (N : ℝ) ≤ log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      Real.log_le_log hN_pos hlt_r
    have h2 : log ((2 : ℝ) ^ (Nat.log 2 N + 1)) = ((Nat.log 2 N + 1 : ℕ) : ℝ) * log 2 :=
      Real.log_pow 2 (Nat.log 2 N + 1)
    have hlog2 : log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hnat : Nat.log 2 N + 1 ≤ 4 * m := by omega
    have hnat_r : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnat
    have hprod : ((Nat.log 2 N + 1 : ℕ) : ℝ) * log 2 ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith
  have hlog_nn : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlog4_le : log (N : ℝ) ^ 4 ≤ 256 * (m : ℝ) ^ 4 := by
    have hpow := pow_le_pow_left₀ hlog_nn hlog_le 4
    linarith [show (4 * (m : ℝ)) ^ 4 = 256 * (m : ℝ) ^ 4 by ring]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico m (2 * m),
      (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j :=
    Finset.sum_nonneg fun j _ => by positivity
  have hmul_sum : (m : ℝ) ^ 4 * (r k N : ℝ) ≤
      (N : ℝ) * (2 * ∑ j ∈ Finset.Ico m (2 * m),
        (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
    have := (div_le_iff₀ hN_pos).mp hsum
    linarith
  calc (r k N : ℝ) * log (N : ℝ) ^ 4
      ≤ (r k N : ℝ) * (256 * (m : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hlog4_le (Nat.cast_nonneg _)
    _ = 256 * ((m : ℝ) ^ 4 * (r k N : ℝ)) := by ring
    _ ≤ 256 * ((N : ℝ) * (2 * ∑ j ∈ Finset.Ico m (2 * m),
          (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_left hmul_sum (by norm_num)
    _ = (N : ℝ) * (512 * ∑ j ∈ Finset.Ico m (2 * m),
          (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by ring
    _ ≤ (N : ℝ) * (1024 * ∑ j ∈ Finset.Ico m (2 * m),
          (j : ℝ) ^ 3 * (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
        apply mul_le_mul_of_nonneg_left _ hN_pos.le
        linarith

end OMA.Proof_Erdos142_R10_H2_R3_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R3_H1_R1_H1_R1.H2 :=
  OMA.Proof_Erdos142_R10_H2_R3_H1_R1_H1_R1_H2.main_proof
