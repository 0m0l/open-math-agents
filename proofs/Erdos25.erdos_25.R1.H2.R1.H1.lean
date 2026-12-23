import OMAReductions.R_Erdos25_erdos_25_R1_H2_R1
import Mathlib

/-! Finite congruence sieves: past L = prod d i the sieve is L-periodic, each residue class
mod L carries (1/L) log N + O(1) of the harmonic mass, hence S(N)/log N tends to (#good)/L.
Reuses `delayed_class_mass` from the reduction (credit @scsa007316). -/

open Filter Finset
open scoped Topology Classical

namespace OMA.Erdos25H1Fin

lemma class_lower (L j N : ℕ) (hL : 0 < L) (hj : j < L) :
    (L : ℝ)⁻¹ * (∑ q ∈ Icc 1 (N / L), (q : ℝ)⁻¹ - 1) ≤
      ∑ k ∈ (Iic N).filter (fun k => L ≤ k ∧ k % L = j), (k : ℝ)⁻¹ := by
  set M := N / L
  have hsplit : ∑ q ∈ Icc 1 M, (q : ℝ)⁻¹ ≤ 1 + ∑ q ∈ Icc 2 M, (q : ℝ)⁻¹ := by
    have hsub : Icc 1 M ⊆ insert 1 (Icc 2 M) := by
      intro q hq
      rw [mem_insert, mem_Icc]
      rw [mem_Icc] at hq
      omega
    have h1 : (1 : ℕ) ∉ Icc 2 M := by simp
    calc _ ≤ ∑ q ∈ insert 1 (Icc 2 M), (q : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = _ := by rw [sum_insert h1]; simp
  let g : ℕ → ℕ := fun q => (q - 1) * L + j
  have hmaps : (Icc 2 M).image g ⊆ (Iic N).filter (fun k => L ≤ k ∧ k % L = j) := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
    rw [mem_Icc] at hq
    have hML : M * L ≤ N := Nat.div_mul_le_self N L
    have h1 : (q - 1) * L + L = q * L := by
      have : q = (q - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    have h2 : q * L ≤ M * L := Nat.mul_le_mul_right L hq.2
    have h3 : L ≤ (q - 1) * L := by
      have : 1 ≤ q - 1 := by omega
      calc L = 1 * L := by ring
        _ ≤ (q - 1) * L := Nat.mul_le_mul_right L this
    refine mem_filter.mpr ⟨mem_Iic.mpr (by simp only [g]; omega), by simp only [g]; omega, ?_⟩
    simp only [g]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hinj : Set.InjOn g (Icc 2 M) := by
    intro a ha b hb hab
    simp only [g] at hab
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    have : (a - 1) * L = (b - 1) * L := by omega
    have := Nat.eq_of_mul_eq_mul_right hL this
    omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc (L : ℝ)⁻¹ * (∑ q ∈ Icc 1 M, (q : ℝ)⁻¹ - 1)
      ≤ (L : ℝ)⁻¹ * ∑ q ∈ Icc 2 M, (q : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = ∑ q ∈ Icc 2 M, ((q * L : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intro q _; push_cast; rw [mul_inv]; ring
    _ ≤ ∑ q ∈ Icc 2 M, ((g q : ℕ) : ℝ)⁻¹ := by
        apply sum_le_sum
        intro q hq
        have hq2 := (mem_Icc.mp hq).1
        have hpos : 0 < g q := by
          simp only [g]
          have : 1 ≤ q - 1 := by omega
          positivity
        apply inv_anti₀ (by exact_mod_cast hpos)
        have : g q ≤ q * L := by
          simp only [g]
          have h1 : (q - 1) * L + L = q * L := by
            have : q = (q - 1) + 1 := by omega
            conv_rhs => rw [this]
            ring
          omega
        exact_mod_cast this
    _ = ∑ k ∈ (Icc 2 M).image g, (k : ℝ)⁻¹ := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmaps (by intros; positivity)

lemma harm_Icc_le (N : ℕ) : ∑ q ∈ Icc 1 N, (q : ℝ)⁻¹ ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log N

lemma log_le_harm_div (N L : ℕ) (hL : 0 < L) (hN : 1 ≤ N) :
    Real.log N - Real.log L ≤ ∑ q ∈ Icc 1 (N / L), (q : ℝ)⁻¹ := by
  have h := log_le_harmonic_floor ((N : ℝ) / L) (by positivity)
  rw [Nat.floor_div_eq_div] at h
  rw [Real.log_div (by positivity) (by positivity)] at h
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h

lemma class_upper (L j N : ℕ) (hL : 0 < L) :
    ∑ k ∈ (Iic N).filter (fun k => L ≤ k ∧ k % L = j), (k : ℝ)⁻¹ ≤
      (L : ℝ)⁻¹ * (1 + Real.log N) := by
  refine (OMA.R_Erdos25_erdos_25_R1_H2_R1.delayed_class_mass L j N hL).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (harm_Icc_le N)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [mem_Icc] at hq ⊢
    exact ⟨hq.1, hq.2.trans (Nat.div_le_self N L)⟩
  · intros; positivity

end OMA.Erdos25H1Fin

open OMA.Erdos25H1Fin in
theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1_H2_R1.H1 := by
  intro I d r hd hm hr
  set L := ∏ i ∈ I, d i with hLdef
  have hL : 0 < L := prod_pos (fun i _ => hd i)
  have hdvd : ∀ i ∈ I, d i ∣ L := fun i hi => dvd_prod_of_mem d hi
  let good : ℕ → Prop := fun k => ∀ i ∈ I, k < d i ∨ k % d i ≠ r i
  let P : ℕ → Prop := fun j => ∀ i ∈ I, j % d i ≠ r i
  have key : ∀ k, L ≤ k → (good k ↔ P (k % L)) := by
    intro k hk
    simp only [good, P]
    apply forall_congr'; intro i; apply forall_congr'; intro hi
    have hle : d i ≤ L := Nat.le_of_dvd hL (hdvd i hi)
    rw [Nat.mod_mod_of_dvd k (hdvd i hi)]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · intro h; exact Or.inr h
  let G := (range L).filter P
  let S : ℕ → ℝ := fun N => ∑ k ∈ (Iic N).filter good, (k : ℝ)⁻¹
  let T : ℕ → ℕ → ℝ := fun j N =>
    ∑ k ∈ (Iic N).filter (fun k => L ≤ k ∧ k % L = j), (k : ℝ)⁻¹
  let E0 : ℝ := ∑ k ∈ range L, (k : ℝ)⁻¹
  have hdecomp : ∀ N, S N = ∑ k ∈ ((Iic N).filter good).filter (fun k => ¬ L ≤ k), (k : ℝ)⁻¹
      + ∑ j ∈ G, T j N := by
    intro N
    simp only [S]
    rw [← sum_filter_not_add_sum_filter _ (fun k => L ≤ k)]
    congr 1
    rw [← sum_fiberwise_of_maps_to (s := ((Iic N).filter good).filter (fun k => L ≤ k)) (t := G)
      (g := fun k => k % L)]
    · apply sum_congr rfl
      intro j hj
      simp only [T]
      apply sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [mem_filter, mem_Iic]
      have hPj : P j := (mem_filter.mp hj).2
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
      · rintro ⟨h1, h3, h4⟩
        refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
        rw [key k h3, h4]; exact hPj
    · intro k hk
      simp only [mem_filter] at hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt k hL), (key k hk.2).mp hk.1.2⟩
  have hsmall : ∀ N, 0 ≤ ∑ k ∈ ((Iic N).filter good).filter (fun k => ¬ L ≤ k), (k : ℝ)⁻¹ ∧
      ∑ k ∈ ((Iic N).filter good).filter (fun k => ¬ L ≤ k), (k : ℝ)⁻¹ ≤ E0 := by
    intro N
    refine ⟨sum_nonneg (by intros; positivity), ?_⟩
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_filter] at hk
      exact mem_range.mpr (by omega)
    · intros; positivity
  set c : ℕ := G.card
  set δ : ℝ := (c : ℝ) / L
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hδ : 0 ≤ δ := by positivity
  have hlogL : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hE0 : 0 ≤ E0 := sum_nonneg (by intros; positivity)
  set C : ℝ := E0 + δ * (1 + Real.log L)
  have hbound : ∀ N, 1 ≤ N → |S N - δ * Real.log N| ≤ C := by
    intro N hN
    have hup : ∑ j ∈ G, T j N ≤ δ * (1 + Real.log N) := by
      calc ∑ j ∈ G, T j N ≤ ∑ j ∈ G, (L : ℝ)⁻¹ * (1 + Real.log N) :=
            sum_le_sum (fun j _ => class_upper L j N hL)
        _ = δ * (1 + Real.log N) := by
            rw [sum_const, nsmul_eq_mul]; simp only [δ]; ring
    have hlo : δ * (Real.log N - Real.log L - 1) ≤ ∑ j ∈ G, T j N := by
      calc δ * (Real.log N - Real.log L - 1)
          = ∑ j ∈ G, (L : ℝ)⁻¹ * (Real.log N - Real.log L - 1) := by
            rw [sum_const, nsmul_eq_mul]; simp only [δ]; ring
        _ ≤ ∑ j ∈ G, T j N := by
            apply sum_le_sum
            intro j hj
            have hjL : j < L := mem_range.mp (mem_filter.mp hj).1
            refine le_trans ?_ (class_lower L j N hL hjL)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [log_le_harm_div N L hL hN]
    have hd := hdecomp N
    have hs := hsmall N
    rw [abs_le]
    constructor <;> nlinarith
  have hlim : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend : Tendsto (fun n : ℕ => S n / Real.log n) atTop (𝓝 δ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hn))
    have hpos : 0 < Real.log n := by linarith
    have : S n / Real.log n - δ = (S n - δ * Real.log n) / Real.log n := by
      field_simp
    rw [Real.norm_eq_abs, this, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hbound n (by omega)) hpos.le
  exact htend.cauchySeq
