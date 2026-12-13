import OMAReductions.R_oeis_a391714_R1
import Mathlib

/-!
Each Euclidean division is determined by the reversed prefix and the positive remainder pair
`v < u`. The two convergent denominators `q, r` and the parity determine the prefix.
For fixed `q, r`, the remainder pairs lie in the triangle
`q * (u - v) + (q + r) * v ≤ M`. Its area bounds their number.
Scaling coprime pairs by distinct integers gives disjoint sets of pairs, and the
weight `1 / (q * (q + r))` scales by the inverse square. The Basel sum then yields
the factor `6 / π²`.
-/

namespace OMA.A391714H2

open OMA.S_oeis_a391714 OMA.R_oeis_a391714_R1
open Finset Filter Topology

private abbrev NatPair := Σ _ : ℕ, ℕ

private def triangle (M : ℕ) : Finset NatPair :=
  (Icc 1 M).sigma (fun q => Ico 1 q)

private def primitive (M : ℕ) : Finset NatPair :=
  (triangle M).filter (fun p => p.1.Coprime p.2)

private noncomputable def weight (p : NatPair) : ℝ :=
  1 / ((p.1 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)))

private lemma weight_nonneg (p : NatPair) : 0 ≤ weight p := by
  unfold weight
  positivity

private lemma triangle_sum_le (M : ℕ) :
    ∑ p ∈ triangle M, weight p ≤ Real.log 2 * (1 + Real.log M) := by
  have row (q : ℕ) (hq : 1 ≤ q) :
      ∑ r ∈ Ico 1 q, 1 / ((q : ℝ) + r) ≤ Real.log 2 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [sum_Ico_eq_sum_range]
    calc
      _ ≤ ∑ i ∈ range (q - 1),
          (Real.log ((q : ℝ) + (i + 1)) - Real.log ((q : ℝ) + i)) := by
        apply sum_le_sum
        intro i hi
        have h0 : 0 < (q : ℝ) + i := by positivity
        have h1 : 0 < (q : ℝ) + (i + 1) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos h0 h1)
        rw [Real.log_div h0.ne' h1.ne'] at h
        have he : ((q : ℝ) + i) / ((q : ℝ) + (i + 1)) - 1 =
            -(1 / ((q : ℝ) + (i + 1))) := by
          field_simp
          ring
        rw [he] at h
        push_cast
        rw [add_comm (1 : ℝ) i]
        linarith
      _ = -(∑ i ∈ range (q - 1), (Real.log ((q : ℝ) + i) -
          Real.log ((q : ℝ) + ((i + 1 : ℕ) : ℝ)))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        push_cast
        rw [neg_sub]
      _ = Real.log ((q : ℝ) + (q - 1 : ℕ)) - Real.log q := by
        rw [sum_range_sub' (fun i : ℕ => Real.log ((q : ℝ) + i))]
        simp
      _ ≤ Real.log 2 := by
        rw [← Real.log_div (by positivity) hqR.ne']
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hqR]
        have h : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
        linarith
  calc
    _ = ∑ q ∈ Icc 1 M, (1 / (q : ℝ)) * (∑ r ∈ Ico 1 q, 1 / ((q : ℝ) + r)) := by
      rw [triangle, sum_sigma]
      apply sum_congr rfl
      intro q hq
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      simp only [weight, one_div, mul_inv]
    _ ≤ ∑ q ∈ Icc 1 M, (1 / (q : ℝ)) * Real.log 2 :=
      sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (row q (mem_Icc.mp hq).1) (by positivity))
    _ = Real.log 2 * (harmonic M : ℝ) := by
      rw [← sum_mul, mul_comm, harmonic]
      push_cast
      congr 1
      apply sum_bij (fun i _ => i - 1)
      · intro i hi
        simp only [mem_Icc] at hi
        simp only [mem_range]
        omega
      · intro a ha b hb hab
        simp only [mem_Icc] at ha hb
        omega
      · intro i hi
        simp only [mem_range] at hi
        exact ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have h : i - 1 + 1 = i := by have := (mem_Icc.mp hi).1; omega
        simp only [one_div]
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)

private lemma scaled_sum_le (M D : ℕ) :
    (∑ d ∈ Icc 1 D, 1 / (d : ℝ)^2) * (∑ p ∈ primitive M, weight p) ≤
      ∑ p ∈ triangle (D * M), weight p := by
  classical
  let s := (Icc 1 D) ×ˢ primitive M
  let f : ℕ × NatPair → NatPair := fun x => ⟨x.1 * x.2.1, x.1 * x.2.2⟩
  have hmem {x : ℕ × NatPair} (hx : x ∈ s) :
      1 ≤ x.1 ∧ x.1 ≤ D ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ M ∧
        1 ≤ x.2.2 ∧ x.2.2 < x.2.1 ∧ x.2.1.Coprime x.2.2 := by
    simpa [s, primitive, triangle, and_assoc] using hx
  have hf : Set.MapsTo f (↑s : Set (ℕ × NatPair)) (↑(triangle (D * M)) : Set NatPair) := by
    intro x hx
    obtain ⟨hd, hdD, hq, hqM, hr, hrq, _⟩ := hmem hx
    change f x ∈ triangle (D * M)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
      Nat.mul_le_mul hdD hqM⟩, mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
      Nat.mul_lt_mul_of_pos_left hrq (by omega)⟩⟩
  have hinj : Set.InjOn f (↑s : Set (ℕ × NatPair)) := by
    rintro ⟨d, q, r⟩ hx ⟨e, u, v⟩ hy h
    obtain ⟨hd, _, _, _, _, _, hcop⟩ := hmem hx
    obtain ⟨he, _, _, _, _, _, hcop'⟩ := hmem hy
    change 1 ≤ d at hd
    change 1 ≤ e at he
    change q.Coprime r at hcop
    change u.Coprime v at hcop'
    have hq : d * q = e * u := congrArg Sigma.fst h
    have hr : d * r = e * v := congrArg (fun p : NatPair => p.2) h
    have hde : d = e := by
      have hh := congrArg₂ Nat.gcd hq hr
      simpa [Nat.gcd_mul_left, hcop.gcd_eq_one, hcop'.gcd_eq_one] using hh
    subst e
    have hu : q = u := Nat.eq_of_mul_eq_mul_left (by omega) hq
    have hv : r = v := Nat.eq_of_mul_eq_mul_left (by omega) hr
    subst u
    subst v
    rfl
  calc
    _ = ∑ x ∈ s, weight (f x) := by
      rw [sum_product, sum_mul]
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp [weight, f]
      push_cast
      rw [← mul_add, show (d : ℝ) * p.1 * (d * (p.1 + (p.2 : ℝ))) =
        (d : ℝ)^2 * ((p.1 : ℝ) * (p.1 + (p.2 : ℝ))) by ring, one_div_mul_one_div]
    _ = ∑ p ∈ s.image f, weight p := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun p hp => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact hf hx)
      (fun p _ _ => weight_nonneg p)

private def tails (M A B : ℕ) : Finset NatPair :=
  (range (M / B)).sigma (fun y => range ((M - B * (y + 1)) / A))

private lemma tails_mem {M A B x y : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : A * (x + 1) + B * (y + 1) ≤ M) :
    (⟨y, x⟩ : NatPair) ∈ tails M A B := by
  apply mem_sigma.mpr
  simp only [mem_range]
  have hy : B * (y + 1) ≤ M := by omega
  have hx : A * (x + 1) ≤ M - B * (y + 1) := by omega
  exact ⟨Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hB).mpr (by simpa [Nat.mul_comm] using hy)),
    Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hA).mpr (by simpa [Nat.mul_comm] using hx))⟩

private lemma tails_card_le (M A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ((tails M A B).card : ℝ) ≤ (M : ℝ)^2 / (2 * A * B) := by
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hs (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  calc
    _ = ∑ y ∈ range (M / B), (((M - B * (y + 1)) / A : ℕ) : ℝ) := by
      rw [tails, card_sigma, Nat.cast_sum]
      simp only [card_range]
    _ ≤ ∑ y ∈ range (M / B), ((M : ℝ) - B * (y + 1)) / A := by
      apply sum_le_sum
      intro y hy
      have hh : B * (y + 1) ≤ M := by
        have h := (Nat.le_div_iff_mul_le hB).mp (Nat.succ_le_of_lt (mem_range.mp hy))
        simpa [Nat.mul_comm] using h
      exact Nat.cast_div_le.trans (by rw [Nat.cast_sub hh]; push_cast; rfl)
    _ ≤ _ := by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, hs, sum_const, card_range, nsmul_eq_mul]
      rw [show (2 : ℝ) * A * B = (2 * B) * A by ring, ← div_div,
        div_le_div_iff_of_pos_right hAR, le_div_iff₀ (by positivity)]
      let n : ℝ := ((M / B : ℕ) : ℝ)
      change (n * M - B * (n * (n + 1) / 2)) * (2 * B) ≤ (M : ℝ)^2
      have hn : 0 ≤ n := Nat.cast_nonneg _
      nlinarith only [sq_nonneg ((M : ℝ) - B * n), mul_nonneg hn (sq_nonneg (B : ℝ))]

/-- The current and previous convergent denominators of a prefix written in reverse order. -/
private def coeff : List ℕ → NatPair
  | [] => ⟨1, 0⟩
  | d :: l => ⟨(coeff l).1 * d + (coeff l).2, (coeff l).1⟩

private lemma coeff_spec (l : List ℕ) (hl : ∀ d ∈ l, 0 < d) :
    0 < (coeff l).1 ∧ (coeff l).2 ≤ (coeff l).1 ∧
    ((coeff l).2 = 0 ↔ l = []) ∧ ((coeff l).1 = (coeff l).2 ↔ l = [1]) ∧
    (coeff l).1.Coprime (coeff l).2 := by
  induction l with
  | nil => simp [coeff]
  | cons d l ih =>
    obtain ⟨hp, hle, hzero, heq, hco⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have hd := hl d (List.mem_cons_self ..)
    have hmul := Nat.le_mul_of_pos_right (coeff l).1 hd
    refine ⟨by simp only [coeff]; omega, by simp only [coeff]; omega, ?_, ?_, ?_⟩
    · simp [coeff, hp.ne']
    · constructor
      · intro h
        simp only [coeff] at h
        have h0 : (coeff l).2 = 0 := by omega
        have hl0 := hzero.mp h0
        subst l
        simp only [coeff, Nat.one_mul, Nat.add_zero] at h
        simp [h]
      · intro h
        rw [h]
        rfl
    · change Nat.Coprime ((coeff l).1 * d + (coeff l).2) (coeff l).1
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_left_add_left, Nat.gcd_comm]
      exact hco.gcd_eq_one

private lemma coeff_one {l : List ℕ} (hl : ∀ d ∈ l, 0 < d) (h : (coeff l).1 = 1) :
    l = [] ∨ l = [1] := by
  obtain ⟨_, hle, hzero, heq, _⟩ := coeff_spec l hl
  by_cases hz : (coeff l).2 = 0
  · exact Or.inl (hzero.mp hz)
  · exact Or.inr (heq.mp (by omega))

/-- The parity distinguishes the two possible endings of the reversed continued fraction. -/
private lemma coeff_injective {l t : List ℕ}
    (hl : ∀ d ∈ l, 0 < d) (ht : ∀ d ∈ t, 0 < d)
    (hc : coeff l = coeff t) (hpar : l.length % 2 = t.length % 2) : l = t := by
  induction l generalizing t with
  | nil =>
    apply Eq.symm
    apply (coeff_spec t ht).2.2.1.mp
    rw [← hc]
    rfl
  | cons d l ih =>
    cases t with
    | nil =>
      apply (coeff_spec (d :: l) hl).2.2.1.mp
      rw [hc]
      rfl
    | cons e t =>
      have hlt : ∀ a ∈ l, 0 < a := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      have htt : ∀ a ∈ t, 0 < a := fun a ha => ht a (List.mem_cons_of_mem _ ha)
      have hp : l.length % 2 = t.length % 2 := by simp only [List.length_cons] at hpar; omega
      have hq : (coeff l).1 = (coeff t).1 := congrArg (fun p : NatPair => p.2) hc
      have hmain : (coeff l).1 * d + (coeff l).2 = (coeff t).1 * e + (coeff t).2 :=
        congrArg Sigma.fst hc
      obtain ⟨hq0, hrl, _, heql, _⟩ := coeff_spec l hlt
      obtain ⟨_, hrt, _, heqt, _⟩ := coeff_spec t htt
      have htail : l = t := by
        by_cases h1 : (coeff l).1 = 1
        · rcases coeff_one hlt h1 with h | h <;>
            rcases coeff_one htt (hq ▸ h1) with h' | h' <;>
            rw [h, h'] at hp ⊢ <;> simp_all
        · have hs (w : List ℕ) (h0 : (coeff w).1 ≠ 1)
              (hw : (coeff w).2 ≤ (coeff w).1)
              (he : (coeff w).1 = (coeff w).2 ↔ w = [1]) :
              (coeff w).2 < (coeff w).1 := by
            refine lt_of_le_of_ne hw (fun h => h0 ?_)
            rw [he.mp h.symm]
            rfl
          have hr₁ := hs l h1 hrl heql
          have hr₂ := hs t (hq ▸ h1) hrt heqt
          rw [← hq] at hmain hr₂
          have hr := congrArg (fun z : ℕ => z % (coeff l).1) hmain
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hr
          exact ih hlt htt (Sigma.ext hq (heq_of_eq hr)) hp
      subst t
      have hd : d = e := Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel hmain)
      simp [hd]

/-- Recover the starting pair by undoing the steps of a reversed prefix. -/
private def rebuild : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], b, a => (b, a)
  | d :: l, b, a => rebuild l (d * b + a) b

private lemma rebuild_fst (l : List ℕ) (b a : ℕ) :
    (rebuild l b a).1 = (coeff l).1 * b + (coeff l).2 * a := by
  induction l generalizing b a with
  | nil => simp [rebuild, coeff]
  | cons d l ih =>
    simp only [rebuild, coeff, ih]
    ring

private def walk : ℕ → List ℕ → ℕ → ℕ → List ℕ × (ℕ × ℕ)
  | 0, l, b, a => (l, b, a)
  | i + 1, l, b, a => walk i ((b / a) :: l) a (b % a)

private lemma walk_spec (i : ℕ) (l : List ℕ) (b a : ℕ)
    (hi : i < (cfList a b).length) (hab : a < b) (hl : ∀ d ∈ l, 0 < d) :
    let w := walk i l b a
    0 < w.2.2 ∧ w.2.2 < w.2.1 ∧ w.1.length = l.length + i ∧
      (∀ d ∈ w.1, 0 < d) ∧ rebuild w.1 w.2.1 w.2.2 = rebuild l b a := by
  have pos_of_lt_length (a b i : ℕ) (h : i < (cfList a b).length) : 0 < a := by
    by_contra! hz
    obtain rfl : a = 0 := by omega
    simp [cfList_zero] at h
  induction i generalizing l b a with
  | zero => simpa [walk] using And.intro (pos_of_lt_length a b 0 hi) (And.intro hab hl)
  | succ i ih =>
    have ha := pos_of_lt_length a b (i + 1) hi
    rw [cfList_pos b ha, List.length_cons] at hi
    have hi' : i < (cfList (b % a) a).length := by omega
    have hl' : ∀ d ∈ b / a :: l, 0 < d := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.div_pos hab.le ha
      · exact hl _ hd
    obtain ⟨h0, h1, hlen, hd, he⟩ := ih _ _ _ hi' (Nat.mod_lt b ha) hl'
    simp only [walk]
    refine ⟨h0, h1, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen,
      hd, ?_⟩
    rw [he, rebuild, Nat.mul_comm (b / a), Nat.div_add_mod]

private def inputs (M : ℕ) : Finset NatPair :=
  (Icc 2 M).sigma (fun m => Ico 1 m)

private abbrev Step := Σ _ : NatPair, ℕ

private def steps (M : ℕ) : Finset Step :=
  (inputs M).sigma (fun p => range (cfList p.2 p.1).length)

private def stepData (z : Step) : List ℕ × (ℕ × ℕ) :=
  walk z.2 [] z.1.1 z.1.2

private lemma step_spec {M : ℕ} {z : Step} (hz : z ∈ steps M) :
    let w := stepData z
    0 < w.2.2 ∧ w.2.2 < w.2.1 ∧ w.1.length = z.2 ∧
      (∀ d ∈ w.1, 0 < d) ∧ rebuild w.1 w.2.1 w.2.2 = (z.1.1, z.1.2) := by
  obtain ⟨hp, hi⟩ := mem_sigma.mp hz
  have ha := (mem_Ico.mp (mem_sigma.mp hp).2).2
  simpa [stepData, rebuild] using walk_spec z.2 [] z.1.1 z.1.2 (mem_range.mp hi) ha (by simp)

private def coeffs (M : ℕ) : Finset NatPair :=
  insert ⟨1, 0⟩ (insert ⟨1, 1⟩ (primitive M))

private abbrev EncodedStep := Σ _ : NatPair, ℕ × NatPair

private def encoding (z : Step) : EncodedStep :=
  let w := stepData z
  ⟨coeff w.1, (w.1.length % 2, ⟨w.2.2 - 1, w.2.1 - w.2.2 - 1⟩)⟩

private def encodedSteps (M : ℕ) : Finset EncodedStep :=
  (coeffs M).sigma (fun p => range 2 ×ˢ tails M p.1 (p.1 + p.2))

private lemma encoding_mem {M : ℕ} {z : Step} (hz : z ∈ steps M) :
    encoding z ∈ encodedSteps M := by
  obtain ⟨hv, hvu, _, hd, hrec⟩ := step_spec hz
  let w := stepData z
  let p := coeff w.1
  let u := w.2.1
  let v := w.2.2
  change 0 < v at hv
  change v < u at hvu
  obtain ⟨hq, hr, hzero, heq, hco⟩ := coeff_spec w.1 hd
  change 0 < p.1 at hq
  change p.2 ≤ p.1 at hr
  have hm := (mem_Icc.mp (mem_sigma.mp (mem_sigma.mp hz).1).1).2
  have hnum : p.1 * u + p.2 * v = z.1.1 := by
    simpa only [rebuild_fst] using congrArg Prod.fst hrec
  have hqM : p.1 ≤ M := calc
    p.1 ≤ p.1 * u := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ z.1.1 := by omega
    _ ≤ M := hm
  have hmem : p ∈ coeffs M := by
    by_cases h0 : p.2 = 0
    · have hnil := hzero.mp h0
      simp [p, hnil, coeff, coeffs]
    by_cases h1 : p.1 = p.2
    · have hone := heq.mp h1
      simp [p, hone, coeff, coeffs]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq, hqM⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩, hco⟩))
  apply mem_sigma.mpr
  refine ⟨hmem, mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩⟩
  apply tails_mem hq (by omega : 0 < p.1 + p.2)
  change p.1 * (u - v - 1 + 1) + (p.1 + p.2) * (v - 1 + 1) ≤ M
  rw [show u - v - 1 + 1 = u - v by omega, show v - 1 + 1 = v by omega]
  calc
    p.1 * (u - v) + (p.1 + p.2) * v = p.1 * (u - v + v) + p.2 * v := by ring
    _ = z.1.1 := by rw [Nat.sub_add_cancel hvu.le, hnum]
    _ ≤ M := hm

private lemma encoding_inj (M : ℕ) : Set.InjOn encoding (↑(steps M) : Set Step) := by
  intro z hz z' hz' h
  obtain ⟨hv, hvu, hlen, hd, hrec⟩ := step_spec hz
  obtain ⟨hv', hvu', hlen', hd', hrec'⟩ := step_spec hz'
  let w := stepData z
  let w' := stepData z'
  have hc : coeff w.1 = coeff w'.1 := congrArg Sigma.fst h
  have hp : w.1.length % 2 = w'.1.length % 2 := congrArg (fun x : EncodedStep => x.2.1) h
  have hy : w.2.2 - 1 = w'.2.2 - 1 := congrArg (fun x : EncodedStep => x.2.2.1) h
  have hx : w.2.1 - w.2.2 - 1 = w'.2.1 - w'.2.2 - 1 :=
    congrArg (fun x : EncodedStep => x.2.2.2) h
  have hl := coeff_injective hd hd' hc hp
  have hh : w.2.2 = w'.2.2 := by
    change 0 < w.2.2 at hv
    change 0 < w'.2.2 at hv'
    omega
  have hu : w.2.1 = w'.2.1 := by
    change w.2.2 < w.2.1 at hvu
    change w'.2.2 < w'.2.1 at hvu'
    omega
  change rebuild w.1 w.2.1 w.2.2 = _ at hrec
  change rebuild w'.1 w'.2.1 w'.2.2 = _ at hrec'
  rw [hl, hu, hh, hrec'] at hrec
  change w.1.length = z.2 at hlen
  change w'.1.length = z'.2 at hlen'
  have hi : z.2 = z'.2 := by rw [← hlen, ← hlen', hl]
  exact Sigma.ext (Sigma.ext (congrArg Prod.fst hrec.symm) (heq_of_eq (congrArg Prod.snd hrec.symm)))
    (heq_of_eq hi)

private lemma sum_length_le (M : ℕ) :
    ∑ m ∈ Icc 2 M, ∑ k ∈ Ico 1 m, ((cfList k m).length : ℝ) ≤
      (M : ℝ)^2 * (2 + ∑ p ∈ primitive M, weight p) := by
  have hcard := card_le_card_of_injOn encoding (fun _ hz => encoding_mem hz) (encoding_inj M)
  calc
    _ = ((steps M).card : ℝ) := by
      rw [steps, card_sigma, Nat.cast_sum, inputs, sum_sigma]
      simp only [card_range]
    _ ≤ ((encodedSteps M).card : ℝ) := by exact_mod_cast hcard
    _ = ∑ p ∈ coeffs M, 2 * ((tails M p.1 (p.1 + p.2)).card : ℝ) := by
      rw [encodedSteps, card_sigma, Nat.cast_sum]
      simp only [card_product, card_range, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ ∑ p ∈ coeffs M, (M : ℝ)^2 * weight p := by
      apply sum_le_sum
      intro p hp
      have hq : 0 < p.1 := by
        rcases mem_insert.mp hp with rfl | hp
        · decide
        rcases mem_insert.mp hp with rfl | hp
        · decide
        exact (mem_Icc.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      have h := tails_card_le M p.1 (p.1 + p.2) hq (by omega)
      have hh := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)
      refine hh.trans_eq ?_
      unfold weight
      push_cast
      have hqR : (0 : ℝ) < p.1 := by exact_mod_cast hq
      have hqr : (0 : ℝ) < (p.1 : ℝ) + p.2 := by positivity
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      gcongr
      have h0 : (⟨1, 0⟩ : NatPair) ∉ insert ⟨1, 1⟩ (primitive M) := by
        simp [primitive, triangle]
      have h1 : (⟨1, 1⟩ : NatPair) ∉ primitive M := by
        simp [primitive, triangle]
      rw [coeffs, sum_insert h0, sum_insert h1]
      norm_num [weight]
      linarith

private noncomputable def squareSum (D : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, 1 / (d : ℝ)^2

private lemma squareSum_pos {D : ℕ} (hD : 1 ≤ D) : 0 < squareSum D := by
  calc
    0 < 1 / (1 : ℝ)^2 := by norm_num
    _ ≤ squareSum D := by
      simpa only [Nat.cast_one, squareSum] using
        (single_le_sum (f := fun d : ℕ => 1 / (d : ℝ)^2)
          (fun d _ => by positivity) (mem_Icc.mpr ⟨le_rfl, hD⟩))

private lemma exists_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ Real.log 2 / squareSum D < 6 * Real.log 2 / Real.pi^2 + ε / 2 := by
  have hc : 0 < Real.pi^2 / 6 := by positivity
  have ht : Tendsto (fun n : ℕ => Real.log 2 / (∑ i ∈ range n, 1 / (i : ℝ)^2))
      atTop (𝓝 (Real.log 2 / (Real.pi^2 / 6))) :=
    tendsto_const_nhds.div hasSum_zeta_two.tendsto_sum_nat hc.ne'
  have he : Real.log 2 / (Real.pi^2 / 6) < 6 * Real.log 2 / Real.pi^2 + ε / 2 := by
    rw [div_div_eq_mul_div, mul_comm (Real.log 2)]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const he)
  let D := N + 1
  have hs : squareSum D = ∑ d ∈ range (D + 1), 1 / (d : ℝ)^2 := by
    apply sum_subset
    · intro d hd
      have := (mem_Icc.mp hd).2
      exact mem_range.mpr (by omega)
    · intro d hd hd'
      simp only [mem_range] at hd
      simp only [mem_Icc] at hd'
      obtain rfl : d = 0 := by omega
      norm_num
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  rw [hs]
  exact hN (D + 1) (by dsimp [D]; omega)

private lemma primitive_upper {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    ∑ p ∈ primitive M, weight p ≤
      (Real.log 2 / squareSum D) * (1 + Real.log D + Real.log M) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h := (scaled_sum_le M D).trans (triangle_sum_le (D * M))
  calc
    _ ≤ (Real.log 2 * (1 + Real.log (D * M : ℕ))) / squareSum D := by
      rw [le_div_iff₀ (squareSum_pos hD), mul_comm _ (squareSum D)]
      exact h
    _ = _ := by
      rw [Nat.cast_mul, Real.log_mul hD0.ne' hM0.ne']
      ring

lemma upper : H2 := by
  intro ε hε
  obtain ⟨D, hD, hβ⟩ := exists_scale hε
  let β := Real.log 2 / squareSum D
  let C := 2 + β * (1 + Real.log D)
  have hlog : Tendsto (fun M : ℕ => Real.log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [hlog.eventually_ge_atTop (C / (ε / 2)), eventually_ge_atTop (1 : ℕ)] with M hM hM1
  have hC : C ≤ (ε / 2) * Real.log M := by
    have := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hM
    simpa only [mul_comm] using this
  have hm := mul_le_mul_of_nonneg_right hβ.le (Real.log_natCast_nonneg M)
  calc
    _ ≤ (M : ℝ)^2 * (2 + ∑ p ∈ primitive M, weight p) := sum_length_le M
    _ ≤ (M : ℝ)^2 * (2 + β * (1 + Real.log D + Real.log M)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (primitive_upper hD hM1)) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm _ ((M : ℝ)^2), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [C, β] at hC ⊢
      linarith

end OMA.A391714H2

theorem OMA.solution : OMA.R_oeis_a391714_R1.H2 :=
  OMA.A391714H2.upper
