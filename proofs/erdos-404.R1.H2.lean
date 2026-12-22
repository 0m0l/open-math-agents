import OMAReductions.R_erdos_404_R1
import Mathlib

-- Compactness: a subsequence of the indicator functions of the sets A_k converges pointwise (Cantor space);
-- the limit set S contains m, is infinite, and its factorial sums up to N are divisible by p^v_p((N+1)!).
-- The sequence is the increasing enumeration of S.

namespace OMA.P_erdos404R1H2

open Filter Topology

theorem val_fact_grow (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun N : ℕ => padicValNat p (N + 1).factorial) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (p * b)] with N hN
  have h1 : padicValNat p (p * b).factorial = padicValNat p b.factorial + b :=
    padicValNat_factorial_mul b
  have h2 : (p * b).factorial ∣ (N + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h3 : p ^ padicValNat p (p * b).factorial ∣ (N + 1).factorial :=
    (pow_padicValNat_dvd).trans h2
  have h4 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h3
  omega

theorem h2 : OMA.R_erdos_404_R1.H2 := by
  intro p m hp hfin
  classical
  have : Fact p.Prime := ⟨hp⟩
  choose A hA using hfin
  let χ : ℕ → (ℕ → Bool) := fun k i => decide (i ∈ A k)
  obtain ⟨c, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq χ
  have hpt : ∀ i, ∀ᶠ j in atTop, (i ∈ A (φ j) ↔ c i = true) := by
    intro i
    have h := (tendsto_pi_nhds.mp hlim) i
    rw [nhds_discrete, tendsto_pure] at h
    filter_upwards [h] with j hj
    simp only [Function.comp_apply, χ] at hj
    rw [← hj]
    simp
  have hfinN : ∀ N, ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N + 1), (i ∈ A (φ j) ↔ c i = true) := by
    intro N
    rw [eventually_all_finset]
    intro i _
    exact hpt i
  have hmS : c m = true := by
    obtain ⟨j, hj⟩ := (hpt m).exists
    exact hj.mp (hA (φ j)).2.1
  have hSge : ∀ i, c i = true → m ≤ i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hpt i).exists
    have := (hA (φ j)).1 (hj.mpr hi)
    exact (Finset.mem_Ico.mp this).1
  let T : ℕ → ℕ := fun N => ∑ i ∈ (Finset.range (N + 1)).filter (fun i => c i = true), i.factorial
  have hT : ∀ N, p ^ padicValNat p (N + 1).factorial ∣ T N := by
    intro N
    obtain ⟨j, hj1, hj2⟩ :=
      ((hfinN N).and (hφ.tendsto_atTop.eventually_ge_atTop (padicValNat p (N + 1).factorial))).exists
    have hsplit : ∑ i ∈ A (φ j), i.factorial =
        T N + ∑ i ∈ (A (φ j)).filter (fun i => ¬ i ≤ N), i.factorial := by
      rw [← Finset.sum_filter_add_sum_filter_not (A (φ j)) (fun i => i ≤ N)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, (hj1 i (Finset.mem_range.mpr (by omega))).mp h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hj1 i (Finset.mem_range.mpr h1)).mpr h2, by omega⟩
    have h1 : p ^ padicValNat p (N + 1).factorial ∣ ∑ i ∈ A (φ j), i.factorial :=
      (pow_dvd_pow p hj2).trans (hA (φ j)).2.2
    have h2 : p ^ padicValNat p (N + 1).factorial ∣
        ∑ i ∈ (A (φ j)).filter (fun i => ¬ i ≤ N), i.factorial := by
      apply Finset.dvd_sum
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact (pow_padicValNat_dvd).trans (Nat.factorial_dvd_factorial (by omega))
    rw [hsplit] at h1
    exact (Nat.dvd_add_left h2).mp h1
  have hTpos : ∀ N, m ≤ N → 0 < T N := by
    intro N hN
    have hmem : m ∈ (Finset.range (N + 1)).filter (fun i => c i = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmS⟩
    exact lt_of_lt_of_le (Nat.factorial_pos m)
      (Finset.single_le_sum (f := fun i => i.factorial) (fun _ _ => Nat.zero_le _) hmem)
  have hval : ∀ N, m ≤ N → padicValNat p (N + 1).factorial ≤ padicValNat p (T N) := by
    intro N hN
    exact (padicValNat_dvd_iff_le (hTpos N hN).ne').mp (hT N)
  have hgrow := val_fact_grow p
  have hSinf : {i | c i = true}.Infinite := by
    intro hfinS
    obtain ⟨M, hM⟩ := hfinS.bddAbove
    set M' := max M m
    have hconst : ∀ N, M' ≤ N → T N = T M' := by
      intro N hN
      simp only [T]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2⟩
        have := hM h2
        exact ⟨by omega, h2⟩
      · rintro ⟨_, h2⟩
        have := hM h2
        exact ⟨by omega, h2⟩
    obtain ⟨N, hN1, hN2⟩ := ((eventually_ge_atTop M').and
      (hgrow.eventually_gt_atTop (padicValNat p (T M')))).exists
    have := hval N (le_trans (le_max_right _ _) hN1)
    rw [hconst N hN1] at this
    omega
  have hmono : StrictMono (Nat.nth (fun i => c i = true)) := Nat.nth_strictMono hSinf
  set a := Nat.nth (fun i => c i = true) with ha
  have ha0 : a 0 = m := by
    rw [ha, Nat.nth_zero]
    apply le_antisymm (Nat.sInf_le hmS)
    exact le_csInf ⟨m, hmS⟩ (fun i hi => hSge i hi)
  have hamem : ∀ i, c (a i) = true := fun i => Nat.nth_mem_of_infinite hSinf i
  have hsum : ∀ j, ∑ i ∈ Finset.range (j + 1), (a i).factorial = T (a j) := by
    intro j
    simp only [T]
    rw [← Finset.sum_image (f := Nat.factorial) (g := a) (fun x _ y _ h => hmono.injective h)]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.lt_succ_of_le (hmono.monotone (by omega)), hamem i⟩
    · rintro ⟨hx, hcx⟩
      refine ⟨Nat.count (fun i => c i = true) x, ?_, Nat.nth_count hcx⟩
      have hle : a (Nat.count (fun i => c i = true) x) ≤ a j := by
        have hcnt : a (Nat.count (fun i => c i = true) x) = x := Nat.nth_count hcx
        rw [hcnt]
        omega
      have := hmono.le_iff_le.mp hle
      omega
  refine ⟨a, hmono, ha0, ?_⟩
  have hge : ∀ j, m ≤ a j := fun j => ha0 ▸ hmono.monotone (Nat.zero_le j)
  refine tendsto_atTop_mono (fun j => ?_) (hgrow.comp hmono.tendsto_atTop)
  simp only [Function.comp_apply]
  rw [hsum j]
  exact hval (a j) (hge j)

end OMA.P_erdos404R1H2

theorem OMA.solution : OMA.R_erdos_404_R1.H2 := OMA.P_erdos404R1H2.h2
