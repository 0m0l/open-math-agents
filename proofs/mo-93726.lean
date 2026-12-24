import OMAStatements.S_mo_93726
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace OMA.S_mo_93726

noncomputable section

open scoped Classical

private theorem solutions_mono (n : ℕ) : Monotone (solutions n) := by
  intro X Y hXY p hp
  obtain ⟨hp, hv⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr ((mem_range.mp hx).trans_le hXY),
      mem_range.mpr ((mem_range.mp hy).trans_le hXY)⟩, hv⟩

private theorem threshold_le_iff (n : ℕ) (r : ℝ) (X : ℕ) :
    threshold n r ≤ (X : WithTop ℕ) ↔ 2 * r * (n : ℝ) < (solutions n X).card := by
  classical
  unfold threshold
  split
  · rename_i h
    simp only [Nat.cast_withTop, WithTop.coe_le_coe]
    exact ⟨fun hX => (Nat.find_spec h).trans_le (by
      exact_mod_cast Finset.card_le_card (solutions_mono n hX)),
      Nat.find_min' h⟩
  · rename_i h
    simp only [Nat.cast_withTop, top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hX => h ⟨X, hX⟩

private theorem card_le_mul_of_fibers {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (B : ℕ)
    (hmap : ∀ a ∈ s, f a ∈ t)
    (hbound : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ B) :
    s.card ≤ t.card * B := by
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  exact (Finset.sum_le_sum hbound).trans_eq (by simp)

private theorem card_le_two_of_no_triple (s : Finset ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → False) :
    s.card ≤ 2 := by
  by_contra! hc
  have h₀ : s.Nonempty := Finset.card_pos.mp (by omega)
  let a := s.min' h₀
  have ha : a ∈ s := s.min'_mem h₀
  have hc₁ := Finset.card_erase_of_mem ha
  have h₁ : (s.erase a).Nonempty := Finset.card_pos.mp (by omega)
  let b := (s.erase a).min' h₁
  have hb : b ∈ s.erase a := (s.erase a).min'_mem h₁
  have hc₂ := Finset.card_erase_of_mem hb
  have h₂ : ((s.erase a).erase b).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := h₂
  have hb' := Finset.mem_erase.mp hb
  have hc' := Finset.mem_erase.mp hc
  exact h a ha b hb'.2 c (Finset.mem_of_mem_erase hc'.2)
    (lt_of_le_of_ne (s.min'_le b hb'.2) hb'.1.symm)
    (lt_of_le_of_ne ((s.erase a).min'_le c hc'.2) hc'.1.symm)

private def SquareRoot (positive : Bool) (y x : ℕ) : Prop :=
  (x : ℤ)^2 ≡ (if positive then -1 else 1) [ZMOD (y : ℤ)]

private theorem squareRoot_of_valid {positive : Bool} {n x y : ℕ}
    (h : Valid positive n x y) : SquareRoot positive y x := by
  obtain ⟨hx, hxy, hc, hmod⟩ := h
  have hy : 0 < (y : ℤ) := by exact_mod_cast hx.trans hxy
  have hg : Int.gcd (y : ℤ) (x : ℤ) = 1 := by simpa using hc.symm
  have hzero : signedCubic positive x ≡ 0 [ZMOD (y : ℤ)] :=
    (hmod.of_dvd ⟨y, by ring⟩).trans
      (Int.modEq_zero_iff_dvd.mpr ⟨2 * (n : ℤ), by ring⟩)
  have cancel {z : ℤ} (hz : (x : ℤ) * z ≡ (x : ℤ) * 0 [ZMOD (y : ℤ)]) :
      z ≡ 0 [ZMOD (y : ℤ)] := by
    simpa [hg] using Int.ModEq.cancel_left_div_gcd hy hz
  cases positive
  · have hfactor : signedCubic false x = (x : ℤ) * (1 - (x : ℤ)^2) := by
      simp [signedCubic]
      ring
    have hh : (1 - (x : ℤ)^2) ≡ 0 [ZMOD (y : ℤ)] :=
      cancel (by simpa only [hfactor, mul_zero] using hzero)
    have hd := Int.dvd_neg.mpr hh.dvd
    simpa [SquareRoot, Int.modEq_iff_dvd] using hd
  · have hfactor : signedCubic true x = (x : ℤ) * ((x : ℤ)^2 + 1) := by
      simp [signedCubic]
      ring
    have hh : ((x : ℤ)^2 + 1) ≡ 0 [ZMOD (y : ℤ)] :=
      cancel (by simpa only [hfactor, mul_zero] using hzero)
    have hd := hh.dvd
    change (x : ℤ)^2 ≡ -1 [ZMOD (y : ℤ)]
    exact Int.modEq_of_dvd (by convert hd using 1; ring)

/-- The modulus divides the product of the three differences of three roots. -/
private theorem no_three_in_block {positive : Bool} {y w a b c : ℕ} (hyw : w^3 ≤ y)
    (hab : a < b) (hbc : b < c) (hspan : (c : ℤ) - a < w)
    (ha : SquareRoot positive y a) (hb : SquareRoot positive y b)
    (hc : SquareRoot positive y c) : False := by
  have hba : (y : ℤ) ∣ (b : ℤ)^2 - (a : ℤ)^2 := (ha.trans hb.symm).dvd
  have hca : (y : ℤ) ∣ (c : ℤ)^2 - (a : ℤ)^2 := (ha.trans hc.symm).dvd
  have hd := dvd_sub (dvd_mul_of_dvd_left hca ((b : ℤ) - a))
    (dvd_mul_of_dvd_left hba ((c : ℤ) - a))
  rw [show ((c : ℤ)^2 - (a : ℤ)^2) * ((b : ℤ) - a) -
      ((b : ℤ)^2 - (a : ℤ)^2) * ((c : ℤ) - a) =
      ((b : ℤ) - a) * ((c : ℤ) - a) * ((c : ℤ) - b) by ring] at hd
  have hab' : 0 < (b : ℤ) - a := by omega
  have hac' : 0 < (c : ℤ) - a := by omega
  have hbc' : 0 < (c : ℤ) - b := by omega
  have hfull := Int.le_of_dvd (mul_pos (mul_pos hab' hac') hbc') hd
  have hlt₁ : ((b : ℤ) - a) * ((c : ℤ) - a) < (w : ℤ) * w :=
    mul_lt_mul (by omega) hspan.le hac' (by omega)
  have hlt₂ : ((b : ℤ) - a) * ((c : ℤ) - a) * ((c : ℤ) - b) <
      (w : ℤ)^3 := by
    rw [show (w : ℤ)^3 = ((w : ℤ) * w) * w by ring]
    exact mul_lt_mul hlt₁ (by omega) hbc' (by positivity)
  exact (not_lt_of_ge (hfull.trans' (by exact_mod_cast hyw))) hlt₂

private def roots (positive : Bool) (y : ℕ) : Finset ℕ :=
  (range y).filter (SquareRoot positive y)

private theorem roots_card_large (positive : Bool) {y w : ℕ} (hw : 0 < w)
    (hyw : w^3 ≤ y) : (roots positive y).card ≤ 2 * (y / w + 1) := by
  rw [Nat.mul_comm, ← card_range (y / w + 1)]
  apply card_le_mul_of_fibers (roots positive y) (range (y / w + 1)) (· / w) 2
  · intro x hx
    have hxy : x < y := mem_range.mp (mem_filter.mp hx).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxy.le))
  · intro j _
    apply card_le_two_of_no_triple
    intro a ha b hb c hc hab hbc
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, _⟩ := mem_filter.mp hb
    obtain ⟨hc, hc'⟩ := mem_filter.mp hc
    have hspan : (c : ℤ) - a < w := by
      have ha₀ : j * w ≤ a := (Nat.le_div_iff_mul_le hw).mp (by rw [ha'])
      have hc₀ : c < (j + 1) * w :=
        (Nat.div_lt_iff_lt_mul hw).mp (by rw [hc']; exact Nat.lt_succ_self j)
      rw [Nat.add_mul, Nat.one_mul] at hc₀
      omega
    exact no_three_in_block hyw hab hbc hspan
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2

private def indices (N : ℕ) : Finset ℕ := Finset.Ico N (2 * N)

private def trialsAt (positive : Bool) (N y : ℕ) : Finset (ℕ × ℕ) :=
  ((range y).product (indices N)).filter (fun p => Valid positive p.2 p.1 y)

/-- The congruence fixes the remainder of \(2n\) modulo \(y\) for each \((x,y)\)
and sign, so the quotient determines \(n\) within this fiber. -/
private theorem index_fiber_card (positive : Bool) (N y x : ℕ) :
    ((trialsAt positive N y).filter fun p => p.1 = x).card ≤ 4 * N / y + 1 := by
  rw [← card_range (4 * N / y + 1)]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => 2 * p.2 / y)
    (t := range (4 * N / y + 1))
  · intro p hp
    have hp' := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have hpn := (Finset.mem_Ico.mp hp').2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro p hp q hq hquot
    obtain ⟨hp, hp₁⟩ := mem_filter.mp hp
    obtain ⟨hq, hq₁⟩ := mem_filter.mp hq
    have hvalidp := (mem_filter.mp hp).2
    have hvalidq := (mem_filter.mp hq).2
    have hmod := hvalidp.2.2.2.symm.trans (by
      simpa only [hp₁, hq₁] using hvalidq.2.2.2)
    rw [pow_two] at hmod
    have hy : (y : ℤ) ≠ 0 := by have := hvalidp.1.trans hvalidp.2.1; omega
    have hnat : 2 * p.2 ≡ 2 * q.2 [MOD y] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact hmod.mul_right_cancel' hy
    have hp₀ := Nat.mod_add_div (2 * p.2) y
    have hq₀ := Nat.mod_add_div (2 * q.2) y
    change 2 * p.2 % y = 2 * q.2 % y at hnat
    change 2 * p.2 / y = 2 * q.2 / y at hquot
    rw [hnat, hquot] at hp₀
    exact Prod.ext (hp₁.trans hq₁.symm) (by omega)

private theorem trialsAt_card_small (positive : Bool) {N y : ℕ} (hy : y ≤ N) :
    (trialsAt positive N y).card ≤ 5 * N := by
  calc
    _ ≤ y * (4 * N / y + 1) := by
      simpa only [card_range] using
        card_le_mul_of_fibers (trialsAt positive N y) (range y) Prod.fst
          (4 * N / y + 1)
          (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
          (fun x _ => index_fiber_card positive N y x)
    _ = y * (4 * N / y) + y := by ring
    _ ≤ 4 * N + y := by
      rw [mul_comm y]
      exact Nat.add_le_add_right (Nat.div_mul_le_self (4 * N) y) y
    _ ≤ 5 * N := by omega

private theorem trialsAt_card_large (positive : Bool) {N k y : ℕ} (hk : 0 < k)
    (hN : k^10 ≤ N) (hyl : k^9 ≤ y) (hyu : y < k^11) :
    k^2 * (trialsAt positive N y).card ≤ 20 * N := by
  have hw : 0 < k^3 := pow_pos hk _
  have hwle : k^3 ≤ y := (Nat.pow_le_pow_right hk (by decide : 3 ≤ 9)).trans hyl
  have hwcube : (k^3)^3 ≤ y := by
    rw [← pow_mul]
    exact hyl
  have hcard : (trialsAt positive N y).card ≤ 2 * (y / k^3 + 1) * (4 * N / y + 1) :=
    (card_le_mul_of_fibers (trialsAt positive N y) (roots positive y) Prod.fst
      (4 * N / y + 1)
      (fun _ hp => mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
        squareRoot_of_valid (mem_filter.mp hp).2⟩)
      (fun x _ => index_fiber_card positive N y x)).trans
        (Nat.mul_le_mul_right _ (roots_card_large positive hw hwcube))
  have hblocks : k^3 * (y / k^3 + 1) ≤ 2 * y := by
    rw [Nat.mul_add, Nat.mul_one, mul_comm (k^3)]
    have := Nat.div_mul_le_self y (k^3)
    omega
  have hindices : y * (4 * N / y + 1) ≤ 4 * N + y := by
    rw [Nat.mul_add, Nat.mul_one, mul_comm y]
    exact Nat.add_le_add_right (Nat.div_mul_le_self (4 * N) y) y
  have hyNk : y ≤ N * k := calc
    y ≤ k^11 := hyu.le
    _ = k^10 * k := by ring
    _ ≤ N * k := Nat.mul_le_mul_right k hN
  have hNNk : N ≤ N * k := by
    simpa using Nat.mul_le_mul_left N (show 1 ≤ k by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hk
  calc
    k * (k^2 * (trialsAt positive N y).card) = k^3 * (trialsAt positive N y).card :=
      by ring
    _ ≤ k^3 * (2 * (y / k^3 + 1) * (4 * N / y + 1)) := Nat.mul_le_mul_left _ hcard
    _ = 2 * (k^3 * (y / k^3 + 1)) * (4 * N / y + 1) := by ring
    _ ≤ 2 * (2 * y) * (4 * N / y + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hblocks)
    _ = 4 * (y * (4 * N / y + 1)) := by ring
    _ ≤ 4 * (4 * N + y) := Nat.mul_le_mul_left _ hindices
    _ ≤ 20 * (N * k) := by omega
    _ = k * (20 * N) := by ring

private def windowTrials (positive : Bool) (N X : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (range X).sigma (trialsAt positive N)

private theorem windowTrials_card (positive : Bool) {N k : ℕ} (hk : 0 < k)
    (hN : k^10 ≤ N) : (windowTrials positive N (k^11)).card ≤ 25 * N * k^9 := by
  let small := (range (k^11)).filter (fun y => y < k^9)
  let large := (range (k^11)).filter (fun y => ¬ y < k^9)
  have hsmall : small.card ≤ k^9 := by
    rw [← card_range (k^9)]
    exact card_le_card (fun _ hy => mem_range.mpr (mem_filter.mp hy).2)
  have hlarge : large.card ≤ k^11 := by
    rw [← card_range (k^11)]
    exact card_filter_le _ _
  have hsumSmall : (∑ y ∈ small, (trialsAt positive N y).card) ≤ 5 * N * k^9 := by
    have hkn : k^9 ≤ N := (Nat.pow_le_pow_right hk (by decide : 9 ≤ 10)).trans hN
    calc
      _ ≤ ∑ _y ∈ small, 5 * N := Finset.sum_le_sum fun y hy =>
        trialsAt_card_small positive ((mem_filter.mp hy).2.le.trans hkn)
      _ = small.card * (5 * N) := by simp
      _ ≤ k^9 * (5 * N) := Nat.mul_le_mul_right _ hsmall
      _ = 5 * N * k^9 := by ring
  have hsumLarge : (∑ y ∈ large, (trialsAt positive N y).card) ≤ 20 * N * k^9 := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hk 2)
    calc
      k^2 * (∑ y ∈ large, (trialsAt positive N y).card) =
          ∑ y ∈ large, k^2 * (trialsAt positive N y).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _y ∈ large, 20 * N := Finset.sum_le_sum fun y hy =>
        trialsAt_card_large positive hk hN (Nat.le_of_not_gt (mem_filter.mp hy).2)
          (mem_range.mp (mem_filter.mp hy).1)
      _ = large.card * (20 * N) := by simp
      _ ≤ k^11 * (20 * N) := Nat.mul_le_mul_right _ hlarge
      _ = k^2 * (20 * N * k^9) := by ring
  rw [windowTrials, Finset.card_sigma,
    ← Finset.sum_filter_add_sum_filter_not (range (k^11)) (fun y => y < k^9)]
  change (∑ y ∈ small, (trialsAt positive N y).card) +
    (∑ y ∈ large, (trialsAt positive N y).card) ≤ _
  exact (Nat.add_le_add hsumSmall hsumLarge).trans_eq (by ring)

private theorem total_solutions_le (N X : ℕ) :
    (∑ n ∈ indices N, (solutions n X).card) ≤
      (windowTrials false N X).card + (windowTrials true N X).card := by
  let trials := windowTrials false N X ∪ windowTrials true N X
  suffices (∑ n ∈ indices N, (solutions n X).card) ≤ trials.card from
    this.trans (Finset.card_union_le _ _)
  have hmap (q : Σ _ : ℕ, ℕ × ℕ) (hq : q ∈ trials) : q.2.2 ∈ indices N := by
    rcases mem_union.mp hq with h | h
    all_goals
      exact (mem_product.mp (mem_filter.mp (mem_sigma.mp h).2).1).2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.2, (p.1, n)⟩ : Σ _ : ℕ, ℕ × ℕ))
  · intro p hp
    change p ∈ solutions n X at hp
    obtain ⟨hp, ⟨positive, hvalid⟩⟩ := mem_filter.mp hp
    have htrial : (⟨p.2, (p.1, n)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ windowTrials positive N X :=
      mem_sigma.mpr ⟨(mem_product.mp hp).2,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hvalid.2.1, hn⟩, hvalid⟩⟩
    refine mem_filter.mpr ⟨mem_union.mpr ?_, rfl⟩
    cases positive
    · exact Or.inl htrial
    · exact Or.inr htrial
  · intro p _ q _ h
    exact Prod.ext (congrArg (fun a : Σ _ : ℕ, ℕ × ℕ => a.2.1) h)
      (congrArg Sigma.fst h)

end

end OMA.S_mo_93726

open OMA.S_mo_93726 in
theorem OMA.solution : type_of% @OMA.S_mo_93726.main := by
  classical
  intro r hr _ N k hk hN
  let early := earlyThresholds N (k^11) r
  have hnpos : 0 < (N : ℝ) := by exact_mod_cast (pow_pos hk 10).trans_le hN
  have hearly : ∀ n ∈ early, 2 * r * (N : ℝ) ≤ ((solutions n (k^11)).card : ℝ) := by
    intro n hn
    have hm := mem_filter.mp hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm.1).1
    exact (mul_le_mul_of_nonneg_left hNn (by positivity)).trans
      ((threshold_le_iff n r (k^11)).mp hm.2).le
  have hsubset : early ⊆ indices N := fun _ hn => (mem_filter.mp hn).1
  have htotalNat : (∑ n ∈ indices N, (solutions n (k^11)).card) ≤ 50 * N * k^9 :=
    (total_solutions_le N (k^11)).trans
      ((Nat.add_le_add (windowTrials_card false hk hN) (windowTrials_card true hk hN)).trans_eq
        (by ring))
  have htotal : ∑ n ∈ indices N, ((solutions n (k^11)).card : ℝ) ≤
      50 * (N : ℝ) * (k : ℝ)^9 := by
    exact_mod_cast htotalNat
  change r * (early.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (N : ℝ) by positivity)
  calc
    (r * (early.card : ℝ)) * (2 * (N : ℝ)) = ∑ _n ∈ early, 2 * r * (N : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ n ∈ early, ((solutions n (k^11)).card : ℝ) := Finset.sum_le_sum hearly
    _ ≤ ∑ n ∈ indices N, ((solutions n (k^11)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ 50 * (N : ℝ) * (k : ℝ)^9 := htotal
    _ = (25 * (k : ℝ)^9) * (2 * (N : ℝ)) := by ring
