import OMAStatements.S_mo_198731
import Mathlib

open Filter Topology

namespace OMA_mo_198731_proof

section Helpers

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hultra : ∀ a b : K, v (a + b) ≤ max (v a) (v b))

include hultra in
lemma v_sub_le_max (a b : K) : v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg]
  simpa [v.map_neg] using hultra a (-b)

include hultra in
lemma v_add_eq_left {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((hultra a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have h1 : v a = v ((a + b) - b) := by simp
  have h2 : v a ≤ max (v (a + b)) (v b) := h1 ▸ v_sub_le_max v hultra (a + b) b
  exact not_lt_of_ge h2 (max_lt hlt h)

include hultra in
lemma v_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [v.map_zero] using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hultra _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

include hultra in
lemma v_sum_lt_of_lt {ι : Type*} (s : Finset ι) (f : ι → K) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, v (f i) < c) : v (∑ i ∈ s, f i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [v.map_zero] using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hultra _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private noncomputable def term (v : AbsoluteValue K ℝ) (r : ℝ) (f : PowerSeries K) (n : ℕ) : ℝ :=
  v (PowerSeries.coeff n f) * r ^ n

private lemma term_nonneg (r : ℝ) (hr : 0 < r) (f : PowerSeries K) (n : ℕ) :
    0 ≤ term v r f n :=
  mul_nonneg (v.nonneg _) (pow_nonneg hr.le n)

include hultra in
private lemma term_add_le (r : ℝ) (hr : 0 < r) (f g : PowerSeries K) (n : ℕ) :
    term v r (f + g) n ≤ max (term v r f n) (term v r g n) := by
  simp only [term, map_add]
  calc v (PowerSeries.coeff n f + PowerSeries.coeff n g) * r ^ n
      ≤ max (v (PowerSeries.coeff n f)) (v (PowerSeries.coeff n g)) * r ^ n :=
        mul_le_mul_of_nonneg_right (hultra _ _) (pow_nonneg hr.le n)
    _ = max (v (PowerSeries.coeff n f) * r ^ n) (v (PowerSeries.coeff n g) * r ^ n) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr.le n)

include hultra in
private lemma term_mul_le (r : ℝ) (hr : 0 < r) (f g : PowerSeries K) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, term v r f p.1 * term v r g p.2 ≤ c) :
    term v r (f * g) n ≤ c := by
  simp only [term, PowerSeries.coeff_mul]
  have hbound : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) ≤ c / r ^ n := fun p hp => by
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hmul : v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ n =
        term v r f p.1 * term v r g p.2 := by
      simp only [term, v.map_mul]
      rw [← hsum, pow_add]
      ring
    exact (le_div_iff₀ (pow_pos hr n)).mpr (hmul.symm ▸ h p hp)
  have hsum_le := v_sum_le_of_le v hultra _ _ (div_nonneg hc (pow_nonneg hr.le n)) hbound
  exact (le_div_iff₀ (pow_pos hr n)).mp hsum_le

private lemma tendsto_zero_iff (r : ℝ) (hr : 0 < r) (f : PowerSeries K) :
    Tendsto (term v r f) atTop (nhds 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, term v r f n < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (term_nonneg v r hr f n)] at this
    exact this
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (term_nonneg v r hr f n)]
    exact hN n hn

private lemma bddAbove_and_attains (r : ℝ) (hr : 0 < r) (f : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) :
    BddAbove (Set.range (term v r f)) ∧
      ∃ n : ℕ, (⨆ k : ℕ, term v r f k) = term v r f n := by
  by_cases h0 : ∀ n, term v r f n = 0
  · refine ⟨⟨0, by rintro _ ⟨n, rfl⟩; simp [h0 n]⟩, 0, ?_⟩
    simp [h0]
  · push Not at h0
    obtain ⟨n₀, hn₀⟩ := h0
    have hpos : 0 < term v r f n₀ := lt_of_le_of_ne (term_nonneg v r hr f n₀) (Ne.symm hn₀)
    obtain ⟨N, hN⟩ := (tendsto_zero_iff v r hr f).mp hf (term v r f n₀) hpos
    let M : ℕ := max N (n₀ + 1)
    let s : Finset ℕ := Finset.range M
    have hne : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨nstar, hnstar_mem, hnstar_max⟩ := s.exists_max_image (term v r f) hne
    have hle_all : ∀ n, term v r f n ≤ term v r f nstar := fun n => by
      by_cases hn : n < M
      · exact hnstar_max n (Finset.mem_range.mpr hn)
      · have hnN : n ≥ N := by omega
        have hn₀_mem : n₀ ∈ s := Finset.mem_range.mpr (by omega)
        exact (hN n hnN).le.trans (hnstar_max n₀ hn₀_mem)
    have hbdd : BddAbove (Set.range (term v r f)) :=
      ⟨term v r f nstar, by rintro _ ⟨n, rfl⟩; exact hle_all n⟩
    refine ⟨hbdd, nstar, le_antisymm (ciSup_le hle_all) (le_ciSup hbdd nstar)⟩

private lemma gaussNorm_nonneg (r : ℝ) (hr : 0 < r) (f : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) :
    0 ≤ ⨆ n : ℕ, term v r f n := by
  obtain ⟨_, n, hn⟩ := bddAbove_and_attains v r hr f hf
  rw [hn]
  exact term_nonneg v r hr f n

private lemma term_le_gaussNorm (r : ℝ) (hr : 0 < r) (f : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) (n : ℕ) :
    term v r f n ≤ ⨆ k : ℕ, term v r f k :=
  le_ciSup (bddAbove_and_attains v r hr f hf).1 n

private lemma gaussNorm_eq_zero_iff (r : ℝ) (hr : 0 < r) (f : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) :
    (⨆ n : ℕ, term v r f n) = 0 ↔ f = 0 := by
  constructor
  · intro hz
    ext n
    simp only [map_zero]
    have hle : term v r f n ≤ 0 := hz ▸ term_le_gaussNorm v r hr f hf n
    have heq : term v r f n = 0 := le_antisymm hle (term_nonneg v r hr f n)
    have hv0 : v (PowerSeries.coeff n f) = 0 :=
      (mul_eq_zero.mp heq).resolve_right (pow_ne_zero n hr.ne')
    exact v.eq_zero.mp hv0
  · rintro rfl
    simp [term, v.map_zero]

include hultra in
private lemma inTate_add (r : ℝ) (hr : 0 < r) (f g : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) (hg : Tendsto (term v r g) atTop (nhds 0)) :
    Tendsto (term v r (f + g)) atTop (nhds 0) := by
  rw [tendsto_zero_iff v r hr] at hf hg ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf ε hε
  obtain ⟨N₂, hN₂⟩ := hg ε hε
  exact ⟨max N₁ N₂, fun n hn =>
    (term_add_le v hultra r hr f g n).trans_lt (max_lt (hN₁ n (by omega)) (hN₂ n (by omega)))⟩

private lemma inTate_neg (r : ℝ) (f : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) :
    Tendsto (term v r (-f)) atTop (nhds 0) := by
  convert hf using 1
  ext n
  simp [term, map_neg, v.map_neg]

include hultra in
private lemma inTate_mul (r : ℝ) (hr : 0 < r) (f g : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) (hg : Tendsto (term v r g) atTop (nhds 0)) :
    Tendsto (term v r (f * g)) atTop (nhds 0) := by
  rw [tendsto_zero_iff v r hr]
  intro ε hε
  let Mf := ⨆ n : ℕ, term v r f n
  let Mg := ⨆ n : ℕ, term v r g n
  have hMf : 0 ≤ Mf := gaussNorm_nonneg v r hr f hf
  have hMg : 0 ≤ Mg := gaussNorm_nonneg v r hr g hg
  let B : ℝ := max Mf Mg + 1
  have hB : 0 < B := by positivity
  obtain ⟨N₁, hN₁⟩ := (tendsto_zero_iff v r hr f).mp hf (ε / (2 * B)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (tendsto_zero_iff v r hr g).mp hg (ε / (2 * B)) (by positivity)
  refine ⟨N₁ + N₂, fun n hn => ?_⟩
  have hle : term v r (f * g) n ≤ ε / 2 := by
    refine term_mul_le v hultra r hr f g n (by positivity) fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 ≥ N₁
    · calc term v r f p.1 * term v r g p.2
          ≤ (ε / (2 * B)) * Mg := mul_le_mul (hN₁ p.1 hp1).le
            (term_le_gaussNorm v r hr g hg p.2) (term_nonneg v r hr g p.2) (by positivity)
        _ ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_left
            (by dsimp [B]; linarith [le_max_right Mf Mg]) (by positivity)
        _ = ε / 2 := by field_simp
    · have hp2 : p.2 ≥ N₂ := by omega
      calc term v r f p.1 * term v r g p.2
          ≤ Mf * (ε / (2 * B)) := mul_le_mul (term_le_gaussNorm v r hr f hf p.1)
            (hN₂ p.2 hp2).le (term_nonneg v r hr g p.2) hMf
        _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_right
            (by dsimp [B]; linarith [le_max_left Mf Mg]) (by positivity)
        _ = ε / 2 := by field_simp
  linarith

include hultra in
private lemma gaussNorm_mul_eq (r : ℝ) (hr : 0 < r) (f g : PowerSeries K)
    (hf : Tendsto (term v r f) atTop (nhds 0)) (hg : Tendsto (term v r g) atTop (nhds 0)) :
    (⨆ n : ℕ, term v r (f * g) n) = (⨆ n : ℕ, term v r f n) * (⨆ n : ℕ, term v r g n) := by
  let Mf := ⨆ n : ℕ, term v r f n
  let Mg := ⨆ n : ℕ, term v r g n
  have hMf_nn : 0 ≤ Mf := gaussNorm_nonneg v r hr f hf
  have hMg_nn : 0 ≤ Mg := gaussNorm_nonneg v r hr g hg
  have hle : (⨆ n : ℕ, term v r (f * g) n) ≤ Mf * Mg := by
    refine ciSup_le fun n => term_mul_le v hultra r hr f g n (mul_nonneg hMf_nn hMg_nn) fun p _ => ?_
    exact mul_le_mul (term_le_gaussNorm v r hr f hf p.1) (term_le_gaussNorm v r hr g hg p.2)
      (term_nonneg v r hr g p.2) hMf_nn
  refine le_antisymm hle ?_
  by_cases hf0 : f = 0
  · simp [hf0, term, v.map_zero]
  by_cases hg0 : g = 0
  · simp [hg0, term, v.map_zero]
  have hMf_pos : 0 < Mf :=
    lt_of_le_of_ne hMf_nn (Ne.symm fun hz => hf0 ((gaussNorm_eq_zero_iff v r hr f hf).mp hz))
  have hMg_pos : 0 < Mg :=
    lt_of_le_of_ne hMg_nn (Ne.symm fun hz => hg0 ((gaussNorm_eq_zero_iff v r hr g hg).mp hz))
  obtain ⟨nf, hnf⟩ := (bddAbove_and_attains v r hr f hf).2
  obtain ⟨ng, hng⟩ := (bddAbove_and_attains v r hr g hg).2
  let N : ℕ := Nat.find (⟨nf, hnf.symm⟩ : ∃ n, term v r f n = Mf)
  let M : ℕ := Nat.find (⟨ng, hng.symm⟩ : ∃ n, term v r g n = Mg)
  have hN_eq : term v r f N = Mf := Nat.find_spec (⟨nf, hnf.symm⟩ : ∃ n, term v r f n = Mf)
  have hM_eq : term v r g M = Mg := Nat.find_spec (⟨ng, hng.symm⟩ : ∃ n, term v r g n = Mg)
  have hN_min : ∀ i < N, term v r f i < Mf := fun i hi =>
    lt_of_le_of_ne (term_le_gaussNorm v r hr f hf i) (Nat.find_min _ hi)
  have hM_min : ∀ j < M, term v r g j < Mg := fun j hj =>
    lt_of_le_of_ne (term_le_gaussNorm v r hr g hg j) (Nat.find_min _ hj)
  have hprod_eq : term v r (f * g) (N + M) = Mf * Mg := by
    classical
    have hmem : (N, M) ∈ Finset.HasAntidiagonal.antidiagonal (N + M) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have hsplit : PowerSeries.coeff (N + M) (f * g) =
        PowerSeries.coeff N f * PowerSeries.coeff M g +
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (N + M)).erase (N, M),
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain_val : v (PowerSeries.coeff N f * PowerSeries.coeff M g) =
        Mf * Mg / r ^ (N + M) := by
      rw [eq_div_iff (pow_ne_zero (N + M) hr.ne'), v.map_mul, pow_add]
      have : v (PowerSeries.coeff N f) * v (PowerSeries.coeff M g) * (r ^ N * r ^ M) =
          term v r f N * term v r g M := by simp only [term]; ring
      rw [this, hN_eq, hM_eq]
    have hrest_lt : v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (N + M)).erase (N, M),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) <
        v (PowerSeries.coeff N f * PowerSeries.coeff M g) := by
      rw [hmain_val]
      refine v_sum_lt_of_lt v hultra _ _ (div_pos (mul_pos hMf_pos hMg_pos) (pow_pos hr (N + M))) ?_
      intro p hp
      have hne : p ≠ (N, M) := Finset.ne_of_mem_erase hp
      have hsum : p.1 + p.2 = N + M := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
      rw [lt_div_iff₀ (pow_pos hr (N + M))]
      have hrew : v (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * r ^ (N + M) =
          term v r f p.1 * term v r g p.2 := by
        simp only [term, v.map_mul]; rw [← hsum, pow_add]; ring
      rw [hrew]
      by_cases hi : p.1 < N
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (term_le_gaussNorm v r hr g hg p.2)
          (term_nonneg v r hr f p.1)) (mul_lt_mul_of_pos_right (hN_min p.1 hi) hMg_pos)
      · have hj : p.2 < M := by
          rcases p with ⟨p1, p2⟩; dsimp at hne hsum hi ⊢
          by_contra hge
          have hp1 : p1 = N := by omega
          have hp2 : p2 = M := by omega
          exact hne (Prod.ext hp1 hp2)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (term_le_gaussNorm v r hr f hf p.1)
          (term_nonneg v r hr g p.2)) (mul_lt_mul_of_pos_left (hM_min p.2 hj) hMf_pos)
    simp only [term, hsplit, v_add_eq_left v hultra hrest_lt, hmain_val]
    field_simp
  have hfg := inTate_mul v hultra r hr f g hf hg
  exact hprod_eq ▸ term_le_gaussNorm v r hr (f * g) hfg (N + M)

end Helpers

theorem main_proof {K : Type u} [Field K] (v : AbsoluteValue K ℝ)
    (hultra : ∀ a b : K, v (a + b) ≤ max (v a) (v b)) {r : ℝ} (hr : 0 < r) :
    let inTate (f : PowerSeries K) : Prop :=
      Tendsto (fun n : ℕ => v (PowerSeries.coeff n f) * r ^ n) atTop (nhds 0)
    let gaussNorm (f : PowerSeries K) : ℝ := ⨆ n : ℕ, v (PowerSeries.coeff n f) * r ^ n
    inTate 0 ∧ inTate 1 ∧ (∀ c : K, inTate (PowerSeries.C c)) ∧ inTate PowerSeries.X ∧
    (∀ f g : PowerSeries K, inTate f → inTate g →
      inTate (f + g) ∧ inTate (-f) ∧ inTate (f * g)) ∧
    (∀ f : PowerSeries K, inTate f →
      BddAbove (Set.range fun n : ℕ => v (PowerSeries.coeff n f) * r ^ n) ∧
      (∃ n : ℕ, gaussNorm f = v (PowerSeries.coeff n f) * r ^ n) ∧
      0 ≤ gaussNorm f ∧ (gaussNorm f = 0 ↔ f = 0)) ∧
    (∀ f g : PowerSeries K, inTate f → inTate g →
      gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g) ∧
      gaussNorm (f * g) = gaussNorm f * gaussNorm g) ∧
    ((∀ a : ℕ → K, (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, v (a k - a m) < ε) →
        ∃ l : K, ∀ ε > 0, ∃ N, ∀ k ≥ N, v (a k - l) < ε) →
      ∀ f : ℕ → PowerSeries K, (∀ k, inTate (f k)) →
        (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, gaussNorm (f k - f m) < ε) →
        ∃ F : PowerSeries K, inTate F ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, gaussNorm (f k - F) < ε) ∧
    ((∀ a : K, a ≠ 0 → v a = 1) →
      (r < 1 → ∀ f : PowerSeries K, inTate f) ∧
      (1 ≤ r → ∀ f : PowerSeries K, inTate f ↔ ∃ p : Polynomial K, (p : PowerSeries K) = f)) := by
  intro inTate gaussNorm
  have hin0 : inTate 0 := by
    simp [inTate, v.map_zero]
  have hinC : ∀ c : K, inTate (PowerSeries.C c) := fun c => by
    rw [show inTate (PowerSeries.C c) ↔ Tendsto (term v r (PowerSeries.C c)) atTop (nhds 0) from Iff.rfl]
    rw [tendsto_zero_iff v r hr]
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    have h0 : PowerSeries.coeff n (PowerSeries.C c) = 0 := by
      rw [PowerSeries.coeff_C, if_neg (by omega)]
    simp [term, h0, v.map_zero, hε]
  have hin1 : inTate 1 := by simpa using hinC 1
  have hinX : inTate PowerSeries.X := by
    rw [show inTate PowerSeries.X ↔ Tendsto (term v r PowerSeries.X) atTop (nhds 0) from Iff.rfl]
    rw [tendsto_zero_iff v r hr]
    intro ε hε
    refine ⟨2, fun n hn => ?_⟩
    have h0 : PowerSeries.coeff n (PowerSeries.X : PowerSeries K) = 0 := by
      rw [PowerSeries.coeff_X, if_neg (by omega)]
    simp [term, h0, v.map_zero, hε]
  have hclosed : ∀ f g : PowerSeries K, inTate f → inTate g →
      inTate (f + g) ∧ inTate (-f) ∧ inTate (f * g) := fun f g hf hg =>
    ⟨inTate_add v hultra r hr f g hf hg,
     inTate_neg v r f hf,
     inTate_mul v hultra r hr f g hf hg⟩
  have hnorm_props : ∀ f : PowerSeries K, inTate f →
      BddAbove (Set.range fun n : ℕ => v (PowerSeries.coeff n f) * r ^ n) ∧
      (∃ n : ℕ, gaussNorm f = v (PowerSeries.coeff n f) * r ^ n) ∧
      0 ≤ gaussNorm f ∧ (gaussNorm f = 0 ↔ f = 0) := fun f hf =>
    ⟨(bddAbove_and_attains v r hr f hf).1,
     (bddAbove_and_attains v r hr f hf).2,
     gaussNorm_nonneg v r hr f hf,
     gaussNorm_eq_zero_iff v r hr f hf⟩
  have hadd_mul : ∀ f g : PowerSeries K, inTate f → inTate g →
      gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g) ∧
      gaussNorm (f * g) = gaussNorm f * gaussNorm g := fun f g hf hg =>
    ⟨ciSup_le fun n => (term_add_le v hultra r hr f g n).trans
        (max_le_max (term_le_gaussNorm v r hr f hf n) (term_le_gaussNorm v r hr g hg n)),
     gaussNorm_mul_eq v hultra r hr f g hf hg⟩
  have hcomplete : (∀ a : ℕ → K, (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, v (a k - a m) < ε) →
        ∃ l : K, ∀ ε > 0, ∃ N, ∀ k ≥ N, v (a k - l) < ε) →
      ∀ f : ℕ → PowerSeries K, (∀ k, inTate (f k)) →
        (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, gaussNorm (f k - f m) < ε) →
        ∃ F : PowerSeries K, inTate F ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, gaussNorm (f k - F) < ε := by
    intro hcomp f hf hcauchy
    have hcoeff_cauchy : ∀ n : ℕ, ∃ l : K,
        ∀ ε > 0, ∃ N, ∀ k ≥ N, v (PowerSeries.coeff n (f k) - l) < ε := fun n => by
      refine hcomp (fun k => PowerSeries.coeff n (f k)) fun ε hε => ?_
      obtain ⟨N, hN⟩ := hcauchy (ε * r ^ n) (mul_pos hε (pow_pos hr n))
      refine ⟨N, fun k hk m hm => ?_⟩
      have hsub : inTate (f k - f m) := by
        rw [sub_eq_add_neg]
        exact inTate_add v hultra r hr _ _ (hf k) (inTate_neg v r _ (hf m))
      have hterm := (term_le_gaussNorm v r hr (f k - f m) hsub n).trans_lt (hN k hk m hm)
      have heq : term v r (f k - f m) n = v (PowerSeries.coeff n (f k) - PowerSeries.coeff n (f m)) * r ^ n := by
        simp [term, map_sub]
      rw [heq] at hterm
      exact (mul_lt_mul_iff_left₀ (pow_pos hr n)).mp hterm
    let a : ℕ → K := fun n => (hcoeff_cauchy n).choose
    have ha : ∀ n, ∀ ε > 0, ∃ N, ∀ k ≥ N, v (PowerSeries.coeff n (f k) - a n) < ε :=
      fun n => (hcoeff_cauchy n).choose_spec
    let F : PowerSeries K := PowerSeries.mk a
    have hterm_conv : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ n : ℕ, term v r (f k - F) n ≤ ε := fun ε hε => by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun k hk n => ?_⟩
      obtain ⟨M, hM⟩ := ha n (ε / r ^ n) (div_pos hε (pow_pos hr n))
      let m : ℕ := max N M
      have hmN : m ≥ N := le_max_left N M
      have hmM : m ≥ M := le_max_right N M
      have hsub : inTate (f k - f m) := by
        rw [sub_eq_add_neg]
        exact inTate_add v hultra r hr _ _ (hf k) (inTate_neg v r _ (hf m))
      have h1 : term v r (f k - f m) n ≤ ε :=
        (term_le_gaussNorm v r hr (f k - f m) hsub n).trans (hN k hk m hmN).le
      have h2 : v (PowerSeries.coeff n (f m) - a n) * r ^ n ≤ ε :=
        ((lt_div_iff₀ (pow_pos hr n)).mp (hM m hmM)).le
      have hsplit : PowerSeries.coeff n (f k - F) =
          PowerSeries.coeff n (f k - f m) + (PowerSeries.coeff n (f m) - a n) := by
        simp [F, PowerSeries.coeff_mk, map_sub]
      simp only [term, hsplit]
      calc v (PowerSeries.coeff n (f k - f m) + (PowerSeries.coeff n (f m) - a n)) * r ^ n
          ≤ max (v (PowerSeries.coeff n (f k - f m)))
              (v (PowerSeries.coeff n (f m) - a n)) * r ^ n :=
            mul_le_mul_of_nonneg_right (hultra _ _) (pow_nonneg hr.le n)
        _ = max (term v r (f k - f m) n) (v (PowerSeries.coeff n (f m) - a n) * r ^ n) :=
            max_mul_of_nonneg _ _ (pow_nonneg hr.le n)
        _ ≤ ε := max_le h1 h2
    have hF_tate : inTate F := by
      rw [show inTate F ↔ Tendsto (term v r F) atTop (nhds 0) from Iff.rfl]
      rw [tendsto_zero_iff v r hr]
      intro ε hε
      obtain ⟨N, hN⟩ := hterm_conv (ε / 2) (by positivity)
      obtain ⟨N₁, hN₁⟩ := (tendsto_zero_iff v r hr (f N)).mp (hf N) (ε / 2) (by positivity)
      refine ⟨N₁, fun n hn => ?_⟩
      have hsplit : F = f N - (f N - F) := by abel
      have hsub_le : term v r F n ≤ max (term v r (f N) n) (term v r (f N - F) n) := by
        have h := term_add_le v hultra r hr (f N) (-(f N - F)) n
        have h1 : f N + -(f N - F) = F := by abel
        have h2 : term v r (-(f N - F)) n = term v r (f N - F) n := by
          rw [term, term, map_neg, v.map_neg]
        rwa [h1, h2] at h
      exact hsub_le.trans_lt (max_lt ((hN₁ n hn).trans (by linarith)) ((hN N le_rfl n).trans_lt (by linarith)))
    refine ⟨F, hF_tate, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hterm_conv (ε / 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    exact (ciSup_le (hN k hk)).trans_lt (by linarith)
  have htriv : (∀ a : K, a ≠ 0 → v a = 1) →
      (r < 1 → ∀ f : PowerSeries K, inTate f) ∧
      (1 ≤ r → ∀ f : PowerSeries K, inTate f ↔ ∃ p : Polynomial K, (p : PowerSeries K) = f) := by
    intro hv
    refine ⟨fun hr1 f => ?_, fun hr1 f => ?_⟩
    · have hle : ∀ n : ℕ, 0 ≤ term v r f n ∧ term v r f n ≤ r ^ n := fun n => by
        refine ⟨term_nonneg v r hr f n, ?_⟩
        by_cases hc : PowerSeries.coeff n f = 0
        · simp [term, hc, v.map_zero, pow_nonneg hr.le n]
        · simp [term, hv _ hc]
      exact squeeze_zero (fun n => (hle n).1) (fun n => (hle n).2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1)
    · constructor
      · intro hf
        obtain ⟨N, hN⟩ := (tendsto_zero_iff v r hr f).mp hf 1 one_pos
        have hzero : ∀ n ≥ N, PowerSeries.coeff n f = 0 := fun n hn => by
          by_contra hc
          have h1 : 1 ≤ term v r f n := by
            simp only [term, hv _ hc, one_mul]
            exact one_le_pow₀ hr1
          exact not_lt_of_ge h1 (hN n hn)
        let p : Polynomial K := ∑ n ∈ Finset.range N, Polynomial.monomial n (PowerSeries.coeff n f)
        refine ⟨p, ?_⟩
        ext n
        rw [Polynomial.coeff_coe]
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        by_cases hn : n < N
        · simp [Finset.mem_range, hn]
        · simp [Finset.mem_range, hn, hzero n (by omega)]
      · rintro ⟨p, rfl⟩
        rw [show inTate (p : PowerSeries K) ↔ Tendsto (term v r (p : PowerSeries K)) atTop (nhds 0) from Iff.rfl]
        rw [tendsto_zero_iff v r hr]
        intro ε hε
        refine ⟨p.natDegree + 1, fun n hn => ?_⟩
        rw [term, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          v.map_zero, zero_mul]
        exact hε
  exact ⟨hin0, hin1, hinC, hinX, hclosed, hnorm_props, hadd_mul, hcomplete, htriv⟩

end OMA_mo_198731_proof

theorem OMA.solution : type_of% @OMA.S_mo_198731.main :=
  fun v hultra _ hr => OMA_mo_198731_proof.main_proof v hultra hr
