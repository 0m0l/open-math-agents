import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H1_R1_H2

open MeasureTheory Set Filter Topology

theorem cell (q X y j : ℕ) (a L R : ℝ) (hXq : X < q) (hy : y ≤ X)
    (hj1 : (j : ℝ) ≤ a * q) (hj2 : a * q < j + 1) (hL : 0 ≤ L) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hlr : ⌈(q : ℝ) * L⌉₊ + X < ⌊(q : ℝ) * R⌋₊ - X)
    (hav : Int.fract (a * (y : ℝ)) ∉ Ioo L R) :
    let s := (j * y) % q
    s + y ≤ ⌈(q : ℝ) * L⌉₊ + X ∨ (⌊(q : ℝ) * R⌋₊ - X ≤ s ∧ s + y ≤ q + (⌈(q : ℝ) * L⌉₊ + X)) := by
  intro s
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hdm := Nat.div_add_mod (j * y) q
  have hs : s < q := Nat.mod_lt _ (by omega)
  have hsR : (s : ℝ) + 1 ≤ q := by exact_mod_cast hs
  have hdmR : (q : ℝ) * ((j * y / q : ℕ) : ℝ) + (s : ℝ) = (j : ℝ) * y := by exact_mod_cast hdm
  have hθ0 : (j : ℝ) * y ≤ a * q * y := mul_le_mul_of_nonneg_right hj1 (Nat.cast_nonneg y)
  have hθ1 : a * q * y ≤ ((j : ℝ) + 1) * y := mul_le_mul_of_nonneg_right hj2.le (Nat.cast_nonneg y)
  have hyX : (y : ℝ) ≤ X := by exact_mod_cast hy
  have hXqR : (X : ℝ) < q := by exact_mod_cast hXq
  have hf := Int.fract_add_floor (a * (y : ℝ))
  have ht0 := Int.fract_nonneg (a * (y : ℝ))
  have ht1 := Int.fract_lt_one (a * (y : ℝ))
  have hteq : Int.fract (a * (y : ℝ)) = a * y - (⌊a * (y : ℝ)⌋ : ℝ) := by linarith
  have key : (q : ℝ) * Int.fract (a * (y : ℝ)) = s + (a * q * y - j * y)
      - q * ((⌊a * (y : ℝ)⌋ : ℝ) - ((j * y / q : ℕ) : ℝ)) := by
    linear_combination (q : ℝ) * hteq - hdmR
  set t := Int.fract (a * (y : ℝ)) with htdef
  set m : ℤ := ⌊a * (y : ℝ)⌋ - ((j * y / q : ℕ) : ℤ) with hmdef
  have hmR : (m : ℝ) = (⌊a * (y : ℝ)⌋ : ℝ) - ((j * y / q : ℕ) : ℝ) := by
    rw [hmdef, Int.cast_sub, Int.cast_natCast]
  rw [← hmR] at key
  have hqt : (q : ℝ) * t < q := mul_lt_of_lt_one_right hq ht1
  have hqt0 : 0 ≤ (q : ℝ) * t := mul_nonneg hq.le ht0
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hm1 : (-1 : ℝ) < m := by
    have : (q : ℝ) * (-1) < q * m := by linarith
    exact lt_of_mul_lt_mul_left this hq.le
  have hm2 : (m : ℝ) < 2 := by
    have : (q : ℝ) * m < q * 2 := by linarith
    exact lt_of_mul_lt_mul_left this hq.le
  have hm1' : (-1 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < 2 := by exact_mod_cast hm2
  have hcl : (q : ℝ) * L ≤ (⌈(q : ℝ) * L⌉₊ : ℝ) := Nat.le_ceil _
  have hfr : (⌊(q : ℝ) * R⌋₊ : ℝ) ≤ (q : ℝ) * R := Nat.floor_le (mul_nonneg hq.le hR0)
  have hqR1 : (q : ℝ) * R ≤ q := mul_le_of_le_one_right hq.le hR1
  have hav' : t ≤ L ∨ R ≤ t := by
    by_cases h1 : t ≤ L
    · exact Or.inl h1
    · right
      by_contra h2
      exact hav ⟨by linarith, by linarith⟩
  have hFq : ⌊(q : ℝ) * R⌋₊ ≤ q := by exact_mod_cast hfr.trans hqR1
  rcases (show m = 0 ∨ m = 1 by omega) with h0 | h0
  · rw [h0] at key
    push_cast at key
    rcases hav' with htl | hrt
    · left
      have hm := mul_le_mul_of_nonneg_left htl hq.le
      have : (s : ℝ) ≤ (⌈(q : ℝ) * L⌉₊ : ℝ) := by linarith
      have : s ≤ ⌈(q : ℝ) * L⌉₊ := by exact_mod_cast this
      omega
    · right
      have hm := mul_le_mul_of_nonneg_left hrt hq.le
      have : (⌊(q : ℝ) * R⌋₊ : ℝ) ≤ s + y := by linarith
      have : ⌊(q : ℝ) * R⌋₊ ≤ s + y := by exact_mod_cast this
      omega
  · rw [h0] at key
    push_cast at key
    rcases hav' with htl | hrt
    · right
      have hm := mul_le_mul_of_nonneg_left htl hq.le
      have h3 : (s : ℝ) ≤ q + (⌈(q : ℝ) * L⌉₊ : ℝ) := by linarith
      have h3' : s ≤ q + ⌈(q : ℝ) * L⌉₊ := by exact_mod_cast h3
      have h4 : (q : ℝ) ≤ s + y := by linarith
      have h4' : q ≤ s + y := by exact_mod_cast h4
      omega
    · exfalso
      have hm := mul_le_mul_of_nonneg_left hrt hq.le
      have h5 : (⌊(q : ℝ) * R⌋₊ : ℝ) + 1 ≤ y := by linarith
      have h5' : ⌊(q : ℝ) * R⌋₊ + 1 ≤ y := by exact_mod_cast h5
      omega

theorem gapbound (q X N n k : ℕ) (L R : ℝ) (hq : q = 2 * (N + 1) * (X + 1)) (hnN : n ≤ N)
    (hL : 0 ≤ L) (hgap : 2 * (k : ℝ) + 1 < (n : ℝ) * (R - L)) :
    ⌈(q : ℝ) * L⌉₊ + X < ⌊(q : ℝ) * R⌋₊ - X ∧
      k * q < n * ((⌊(q : ℝ) * R⌋₊ - X) - (⌈(q : ℝ) * L⌉₊ + X)) := by
  have hqpos : (0 : ℝ) < q := by rw [hq]; positivity
  have hc := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg q) hL)
  have hf := Nat.lt_floor_add_one ((q : ℝ) * R)
  have hqR : (q : ℝ) = 2 * (N + 1) * (X + 1) := by rw [hq]; push_cast; ring
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  set C := ⌈(q : ℝ) * L⌉₊
  set F := ⌊(q : ℝ) * R⌋₊
  have e1 : (F : ℝ) - C - 2 * X ≥ q * (R - L) - 2 - 2 * X := by linarith
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p1 := mul_le_mul_of_nonneg_left e1 hn0
  have p2 := mul_lt_mul_of_pos_left hgap hqpos
  have p3 := mul_le_mul_of_nonneg_right hnR (by positivity : (0 : ℝ) ≤ 2 + 2 * X)
  have hkq0 := mul_nonneg hk0 hqpos.le
  have hreal : (k : ℝ) * q < n * ((F : ℝ) - C - 2 * X) := by
    linarith
  have hpos : (C : ℝ) + 2 * X < F := by
    by_contra h
    push_neg at h
    have := mul_nonpos_of_nonneg_of_nonpos hn0 (by linarith : (F : ℝ) - C - 2 * X ≤ 0)
    linarith
  have hpos' : C + 2 * X < F := by exact_mod_cast hpos
  refine ⟨by omega, ?_⟩
  have hd : ((F - X - (C + X) : ℕ) : ℝ) = (F : ℝ) - C - 2 * X := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have : ((k * q : ℕ) : ℝ) < ((n * (F - X - (C + X)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hd]
    exact hreal
  exact_mod_cast this

end OMA.P_mo_508456_R1_H2_R1_H1_R1_H2

open OMA.P_mo_508456_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1_H1_R1.H2 := by
  classical
  intro x c k hc hE
  let F : ℕ → Set ℝ := fun N ↦ {a : ℝ | a ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ n ≤ N ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Set.Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}
  have hmono : Monotone F := by
    intro N M hNM a ha
    obtain ⟨ha, n, hk, hn, rest⟩ := ha
    exact ⟨ha, n, hk, hn.trans hNM, rest⟩
  have hlt : ENNReal.ofReal (c / 2) < MeasureTheory.volume (⋃ N, F N) := by
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hc).2 (by linarith))
      (hE.trans (MeasureTheory.measure_mono ?_))
    rintro a ⟨ha, n, hk, rest⟩
    exact Set.mem_iUnion.2 ⟨n, ha, n, hk, le_rfl, rest⟩
  obtain ⟨N, hN⟩ :=
    ((MeasureTheory.tendsto_measure_iUnion_atTop hmono).eventually (lt_mem_nhds hlt)).exists
  set X := ∑ i ∈ Finset.range N, x i with hXdef
  have hX : ∀ i < N, x i ≤ X := fun i hi ↦
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j)) (Finset.mem_range.2 hi)
  set q := 2 * (N + 1) * (X + 1) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hXq : X < q := by
    have := Nat.le_mul_of_pos_left (X + 1) (by positivity : 0 < 2 * (N + 1))
    omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  let A : Finset (Fin q) := Finset.univ.filter (fun j : Fin q ↦ ∃ a ∈ F N, ⌊a * q⌋₊ = (j : ℕ))
  refine ⟨q, hq0, A, ?_, ?_⟩
  · have hcover : F N ⊆ ⋃ j ∈ A, Set.Icc (((j : ℕ) : ℝ) / q) ((((j : ℕ) : ℝ) + 1) / q) := by
      intro a ha
      obtain ⟨⟨ha0, ha1⟩, -⟩ := id ha
      have hfl : ⌊a * q⌋₊ < q := (Nat.floor_lt (mul_nonneg ha0.le hqR.le)).2 (mul_lt_of_lt_one_left hqR ha1)
      refine Set.mem_iUnion₂.2 ⟨⟨⌊a * q⌋₊, hfl⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, ha, rfl⟩
      · constructor
        · rw [div_le_iff₀ hqR]
          exact Nat.floor_le (mul_nonneg ha0.le hqR.le)
        · rw [le_div_iff₀ hqR]
          exact (Nat.lt_floor_add_one _).le
    have hvol : MeasureTheory.volume (F N) ≤ ENNReal.ofReal ((A.card : ℝ) * (1 / q)) := by
      calc MeasureTheory.volume (F N)
          ≤ MeasureTheory.volume (⋃ j ∈ A, Set.Icc (((j : ℕ) : ℝ) / q) ((((j : ℕ) : ℝ) + 1) / q)) :=
            MeasureTheory.measure_mono hcover
        _ ≤ ∑ j ∈ A, MeasureTheory.volume (Set.Icc (((j : ℕ) : ℝ) / q) ((((j : ℕ) : ℝ) + 1) / q)) :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ = ∑ j ∈ A, ENNReal.ofReal (1 / q) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.volume_Icc]
            congr 1
            ring
        _ = ENNReal.ofReal ((A.card : ℝ) * (1 / q)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 (hN.trans_le hvol)
    rw [mul_one_div, lt_div_iff₀ hqR] at h
    linarith
  · intro j hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨a, ⟨⟨ha0, ha1⟩, n, hkn, hnN, L, R, hL, hLR, hR1, hav, hgap⟩, hja⟩ := hj
    obtain ⟨hlr, hkq⟩ := gapbound q X N n k L R hqdef hnN hL hgap
    have hFq : ⌊(q : ℝ) * R⌋₊ ≤ q := by
      have h1 : (⌊(q : ℝ) * R⌋₊ : ℝ) ≤ (q : ℝ) * R := Nat.floor_le (mul_nonneg hqR.le (hL.trans hLR))
      have h2 : (⌊(q : ℝ) * R⌋₊ : ℝ) ≤ q := by linarith [mul_le_of_le_one_right hqR.le hR1]
      exact_mod_cast h2
    refine ⟨n, ⌈(q : ℝ) * L⌉₊ + X, ⌊(q : ℝ) * R⌋₊ - X, hkn, hlr, by omega, hkq, ?_⟩
    intro i hi
    have hfl1 : ((j : ℕ) : ℝ) ≤ a * q := by
      rw [← hja]
      exact Nat.floor_le (mul_nonneg ha0.le hqR.le)
    have hfl2 : a * q < ((j : ℕ) : ℝ) + 1 := by
      rw [← hja]
      exact Nat.lt_floor_add_one _
    exact cell q X (x i) j a L R hXq (hX i (by omega)) hfl1 hfl2 hL (hL.trans hLR) hR1 hlr (hav i hi)
