import OMAReductions.R_PartitionParity_ahlgren_odd_R1_H1_R1
import Mathlib.Tactic

/-!
Proof of `PartitionParity.ahlgren.odd.R1.H1.R1.H1`:
Jacobi's mod-2 triple product identity for the cube of Euler's pentagonal power series in
`PowerSeries (ZMod 2)`, proved elementarily via characteristic-2 squaring (`pent^3 = pent^2 * pent`),
reduction to `2 * x^2 + y^2 = 24 * m + 3`, exact bijection to `u^2 + 2 * v^2 = 8 * m + 1` with
`(u + v) % 3 = 2`, and 3-adic descent + sign-flip involutions.
-/

namespace OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1

open scoped BigOperators

private lemma card_even_of_involution {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · subst hE; rw [← hn]; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfa : f a ∈ S := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let S' := (S.erase a).erase (f a)
      have hfa_mem : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa_mem
        omega
      have hmem' : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ∈ S.erase a := (Finset.mem_erase.mp hx).2
        have hx3 : x ≠ a := (Finset.mem_erase.mp hx2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp hx2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro heq
          have := congrArg f heq
          rw [hinv x hxS, hinv a ha] at this
          exact hx3 this
        · intro heq
          have := congrArg f heq
          rw [hinv x hxS] at this
          exact hx1 this
      have hsub : S' ⊆ S := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hlt : S'.card < n := by omega
      have hev := ih S'.card hlt S' hmem' (fun x hx => hinv x (hsub hx))
        (fun x hx => hne x (hsub hx)) rfl
      rw [← hn, hcard]
      exact hev.add ⟨1, rfl⟩

private lemma zmod2_natCast_eq_zero_of_even {n : ℕ} (h : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma zmod2_sum_boole (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ZMod 2) else 0) = ((S.filter P).card : ZMod 2) := by
  simp [Finset.sum_boole]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv : x.val < 2 := ZMod.val_lt x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h0 | h1
  · left
    apply ZMod.val_injective 2
    simpa using h0
  · right
    apply ZMod.val_injective 2
    rw [h1]
    rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f * f) =
      if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 := by
  rw [PowerSeries.coeff_mul]
  let S := Finset.HasAntidiagonal.antidiagonal n
  let diag := S.filter (fun p => p.1 = p.2)
  let off := S.filter (fun p => p.1 ≠ p.2)
  have hsplit : (∑ p ∈ S, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f) =
      (∑ p ∈ diag, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f) +
      (∑ p ∈ off, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f) := by
    simpa [diag, off] using
      (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ => p.1 = p.2)
        (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f)).symm
  rw [hsplit]
  have hoff_zero : (∑ p ∈ off, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f) = 0 := by
    let O := off.filter (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 1)
    have hsum_eq : (∑ p ∈ off, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f) =
        (O.card : ZMod 2) := by
      rw [← zmod2_sum_boole]
      apply Finset.sum_congr rfl
      intro p _
      rcases zmod2_eq_zero_or_one (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    rw [hsum_eq]
    apply zmod2_natCast_eq_zero_of_even
    refine card_even_of_involution O (fun p => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [O, off, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      refine ⟨⟨by omega, Ne.symm hp.1.2⟩, ?_⟩
      rw [mul_comm]; exact hp.2
    · intro p _; rfl
    · intro p hp
      simp only [O, off, Finset.mem_filter] at hp
      intro heq
      exact hp.1.2 (congrArg Prod.fst heq).symm
  rw [hoff_zero, add_zero]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have hdiag : diag = {(n / 2, n / 2)} := by
      ext ⟨a, b⟩
      simp only [diag, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hdiag, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hdiag : diag = ∅ := by
      ext ⟨a, b⟩
      simp only [diag, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false, not_and]
      omega
    rw [hdiag, Finset.sum_empty]

private def isPent (a : ℕ) : Prop :=
  ∃ k : ℤ, 2 * (a : ℤ) = k * (3 * k - 1)

private lemma pent_k_unique {a : ℕ} {k₁ k₂ : ℤ}
    (h1 : 2 * (a : ℤ) = k₁ * (3 * k₁ - 1)) (h2 : 2 * (a : ℤ) = k₂ * (3 * k₂ - 1)) :
    k₁ = k₂ := by
  have hmul : (k₁ - k₂) * (3 * (k₁ + k₂) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul with h | h <;> omega

private def Tset (m : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 24 * (m : ℤ) + 4
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p =>
    p.1 % 6 = 5 ∧ p.2 % 6 = 5 ∧ 2 * p.1 ^ 2 + p.2 ^ 2 = 24 * (m : ℤ) + 3

private def Aset (M : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := (M : ℤ) + 1
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p =>
    p.1 ^ 2 + 2 * p.2 ^ 2 = (M : ℤ) ∧ (p.1 + p.2) % 3 = 2

private lemma pent_nonneg (z : ℤ) : 0 ≤ z * (3 * z - 1) := by
  by_cases h0 : 0 ≤ z
  · by_cases h1 : z = 0
    · subst h1; norm_num
    · have : 1 ≤ z := by omega
      nlinarith
  · have : z ≤ -1 := by omega
    nlinarith

private lemma pent_even (z : ℤ) : 2 ∣ z * (3 * z - 1) := by
  rcases Int.even_or_odd z with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (3 * (r + r) - 1), by ring⟩
  · exact ⟨(2 * r + 1) * (3 * r + 1), by ring⟩

open scoped Classical in
private lemma coeff_pent_cube_eq_card_Tset (m : ℕ) :
    let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
      if ∃ k : ℤ, 2 * (n : ℤ) = k * (3 * k - 1) then 1 else 0
    PowerSeries.coeff m (pent ^ 3) = ((Tset m).card : ZMod 2) := by
  classical
  intro pent
  have h3 : pent ^ 3 = (pent * pent) * pent := by ring
  rw [h3, PowerSeries.coeff_mul]
  let Pset := (Finset.HasAntidiagonal.antidiagonal m).filter fun p =>
    2 ∣ p.1 ∧ isPent (p.1 / 2) ∧ isPent p.2
  have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      PowerSeries.coeff p.1 (pent * pent) * PowerSeries.coeff p.2 pent) = (Pset.card : ZMod 2) := by
    rw [← zmod2_sum_boole]
    apply Finset.sum_congr rfl
    intro p _
    rw [coeff_sq_zmod2]
    dsimp only [pent, isPent]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h2 : 2 ∣ p.1 <;> by_cases h1 : ∃ k : ℤ, 2 * ((p.1 / 2 : ℕ) : ℤ) = k * (3 * k - 1) <;>
      by_cases h2' : ∃ k : ℤ, 2 * (p.2 : ℤ) = k * (3 * k - 1) <;> simp [h2, h1, h2']
  rw [hsum]
  congr 1
  symm
  refine Finset.card_bij (fun p _ =>
    let k := (p.1 + 1) / 6
    let l := (p.2 + 1) / 6
    (2 * ((k * (3 * k - 1) / 2).toNat), (l * (3 * l - 1) / 2).toNat)) ?_ ?_ ?_
  · intro p hp
    simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨_, hx6, hy6, heq⟩
    set k := (p.1 + 1) / 6
    set l := (p.2 + 1) / 6
    have hx : p.1 = 6 * k - 1 := by omega
    have hy : p.2 = 6 * l - 1 := by omega
    have hk_nn : 0 ≤ k * (3 * k - 1) := pent_nonneg k
    have hl_nn : 0 ≤ l * (3 * l - 1) := pent_nonneg l
    have hk_even : 2 ∣ k * (3 * k - 1) := pent_even k
    have hl_even : 2 ∣ l * (3 * l - 1) := pent_even l
    have ha_eq : 2 * (((k * (3 * k - 1) / 2).toNat : ℕ) : ℤ) = k * (3 * k - 1) := by
      have hdiv : 0 ≤ k * (3 * k - 1) / 2 := Int.ediv_nonneg hk_nn (by norm_num)
      rw [Int.toNat_of_nonneg hdiv]
      omega
    have hb_eq : 2 * (((l * (3 * l - 1) / 2).toNat : ℕ) : ℤ) = l * (3 * l - 1) := by
      have hdiv : 0 ≤ l * (3 * l - 1) / 2 := Int.ediv_nonneg hl_nn (by norm_num)
      rw [Int.toNat_of_nonneg hdiv]
      omega
    have hsqx : p.1 ^ 2 = 24 * (((k * (3 * k - 1) / 2).toNat : ℕ) : ℤ) + 1 := by
      rw [hx]; nlinarith [ha_eq]
    have hsqy : p.2 ^ 2 = 24 * (((l * (3 * l - 1) / 2).toNat : ℕ) : ℤ) + 1 := by
      rw [hy]; nlinarith [hb_eq]
    have hsum_m : 2 * (k * (3 * k - 1) / 2).toNat + (l * (3 * l - 1) / 2).toNat = m := by
      have : 2 * (((k * (3 * k - 1) / 2).toNat : ℕ) : ℤ) +
          (((l * (3 * l - 1) / 2).toNat : ℕ) : ℤ) = (m : ℤ) := by linarith
      omega
    dsimp only [Pset]
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨hsum_m, ⟨_, rfl⟩, ?_, ⟨l, hb_eq⟩⟩
    have hdiv2 : 2 * (k * (3 * k - 1) / 2).toNat / 2 = (k * (3 * k - 1) / 2).toNat := by omega
    rw [hdiv2]
    exact ⟨k, ha_eq⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Tset, Finset.mem_filter] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    set k₁ := (p₁.1 + 1) / 6
    set l₁ := (p₁.2 + 1) / 6
    set k₂ := (p₂.1 + 1) / 6
    set l₂ := (p₂.2 + 1) / 6
    have hx₁ : p₁.1 = 6 * k₁ - 1 := by omega
    have hy₁ : p₁.2 = 6 * l₁ - 1 := by omega
    have hx₂ : p₂.1 = 6 * k₂ - 1 := by omega
    have hy₂ : p₂.2 = 6 * l₂ - 1 := by omega
    have hkeq : k₁ * (3 * k₁ - 1) = k₂ * (3 * k₂ - 1) := by
      have h1e := pent_even k₁
      have h2e := pent_even k₂
      have hto : (k₁ * (3 * k₁ - 1) / 2).toNat = (k₂ * (3 * k₂ - 1) / 2).toNat := by omega
      have hd1 : 0 ≤ k₁ * (3 * k₁ - 1) / 2 := Int.ediv_nonneg (pent_nonneg k₁) (by norm_num)
      have hd2 : 0 ≤ k₂ * (3 * k₂ - 1) / 2 := Int.ediv_nonneg (pent_nonneg k₂) (by norm_num)
      have hi : k₁ * (3 * k₁ - 1) / 2 = k₂ * (3 * k₂ - 1) / 2 := by
        rw [← Int.toNat_of_nonneg hd1, ← Int.toNat_of_nonneg hd2, hto]
      omega
    have hleq : l₁ * (3 * l₁ - 1) = l₂ * (3 * l₂ - 1) := by
      have h1e := pent_even l₁
      have h2e := pent_even l₂
      have hd1 : 0 ≤ l₁ * (3 * l₁ - 1) / 2 := Int.ediv_nonneg (pent_nonneg l₁) (by norm_num)
      have hd2 : 0 ≤ l₂ * (3 * l₂ - 1) / 2 := Int.ediv_nonneg (pent_nonneg l₂) (by norm_num)
      have hi : l₁ * (3 * l₁ - 1) / 2 = l₂ * (3 * l₂ - 1) / 2 := by
        rw [← Int.toNat_of_nonneg hd1, ← Int.toNat_of_nonneg hd2, heq.2]
      omega
    have hk : k₁ = k₂ := by
      have hmul : (k₁ - k₂) * (3 * (k₁ + k₂) - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h | h <;> omega
    have hl : l₁ = l₂ := by
      have hmul : (l₁ - l₂) * (3 * (l₁ + l₂) - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h | h <;> omega
    ext <;> omega
  · intro q hq
    dsimp only [Pset] at hq
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rcases hq with ⟨hadd, ⟨a₀, ha0⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
    have hdiv : q.1 / 2 = a₀ := by omega
    rw [hdiv] at hk
    refine ⟨(6 * k - 1, 6 * l - 1), ?_, ?_⟩
    · simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hsqx : (6 * k - 1) ^ 2 = 24 * (a₀ : ℤ) + 1 := by nlinarith
      have hsqy : (6 * l - 1) ^ 2 = 24 * (q.2 : ℤ) + 1 := by nlinarith
      have heq : 2 * (6 * k - 1) ^ 2 + (6 * l - 1) ^ 2 = 24 * (m : ℤ) + 3 := by
        have haddZ : 2 * (a₀ : ℤ) + (q.2 : ℤ) = (m : ℤ) := by omega
        linarith
      have hbx : -(24 * (m : ℤ) + 4) ≤ 6 * k - 1 ∧ 6 * k - 1 ≤ 24 * (m : ℤ) + 4 := by
        constructor <;> nlinarith [sq_nonneg (6 * l - 1)]
      have hby : -(24 * (m : ℤ) + 4) ≤ 6 * l - 1 ∧ 6 * l - 1 ≤ 24 * (m : ℤ) + 4 := by
        constructor <;> nlinarith [sq_nonneg (6 * k - 1)]
      exact ⟨⟨hbx, hby⟩, by omega, by omega, heq⟩
    · have hk' : (6 * k - 1 + 1) / 6 = k := by omega
      have hl' : (6 * l - 1 + 1) / 6 = l := by omega
      have h1 : (k * (3 * k - 1) / 2).toNat = a₀ := by omega
      have h2 : (l * (3 * l - 1) / 2).toNat = q.2 := by omega
      ext
      · dsimp only
        rw [hk', h1]
        omega
      · dsimp only
        rw [hl', h2]

private lemma card_Tset_eq_card_Aset (m : ℕ) : (Tset m).card = (Aset (8 * m + 1)).card := by
  refine Finset.card_bij (fun p _ => ((p.2 + 2 * p.1) / 3, (p.1 - p.2) / 3)) ?_ ?_ ?_
  · intro p hp
    simp only [Tset, Finset.mem_filter] at hp
    rcases hp with ⟨_, hx6, hy6, heq⟩
    set u := (p.2 + 2 * p.1) / 3
    set v := (p.1 - p.2) / 3
    have hu3 : 3 * u = p.2 + 2 * p.1 := by omega
    have hv3 : 3 * v = p.1 - p.2 := by omega
    have hnorm : u ^ 2 + 2 * v ^ 2 = ((8 * m + 1 : ℕ) : ℤ) := by
      have h9 : 9 * (u ^ 2 + 2 * v ^ 2) = 3 * (2 * p.1 ^ 2 + p.2 ^ 2) := by
        calc 9 * (u ^ 2 + 2 * v ^ 2)
            = (3 * u) ^ 2 + 2 * (3 * v) ^ 2 := by ring
          _ = (p.2 + 2 * p.1) ^ 2 + 2 * (p.1 - p.2) ^ 2 := by rw [hu3, hv3]
          _ = 3 * (2 * p.1 ^ 2 + p.2 ^ 2) := by ring
      push_cast
      linarith
    have huv : u + v = p.1 := by omega
    simp only [Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hnorm, by omega⟩
    · constructor <;> nlinarith [sq_nonneg v]
    · constructor <;> nlinarith [sq_nonneg u]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Tset, Finset.mem_filter] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro q hq
    simp only [Aset, Finset.mem_filter] at hq
    rcases hq with ⟨_, hnorm, hmod3⟩
    have hnorm' : q.1 ^ 2 + 2 * q.2 ^ 2 = 8 * (m : ℤ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_mul] using hnorm
    have hu_odd : q.1 % 2 = 1 := by
      have h := congrArg (· % 2) hnorm'
      have hsq : q.1 ^ 2 % 2 = (q.1 % 2) ^ 2 % 2 := by
        rw [sq, sq, Int.mul_emod]
      have hq1 : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
      rcases hq1 with h0 | h1
      · exfalso
        have : (q.1 ^ 2 + 2 * q.2 ^ 2) % 2 = 0 := by
          rw [Int.add_emod, hsq, h0]; norm_num
        omega
      · exact h1
    have hv_even : q.2 % 2 = 0 := by
      by_contra hvo
      have hv1 : q.2 % 2 = 1 := by omega
      obtain ⟨a, ha⟩ : ∃ a : ℤ, q.1 = 2 * a + 1 := ⟨q.1 / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, q.2 = 2 * b + 1 := ⟨q.2 / 2, by omega⟩
      have hsqa : (2 * a + 1) ^ 2 % 8 = 1 := by
        have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
        rw [this]
        rcases Int.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have : 4 * ((r + r) * (r + r + 1)) + 1 = 8 * (r * (2 * r + 1)) + 1 := by ring
          omega
        · have : 4 * ((2 * r + 1) * (2 * r + 1 + 1)) + 1 = 8 * ((2 * r + 1) * (r + 1)) + 1 := by ring
          omega
      have hsqb : (2 * (2 * b + 1) ^ 2) % 8 = 2 := by
        have : 2 * (2 * b + 1) ^ 2 = 8 * (b * (b + 1)) + 2 := by ring
        omega
      rw [ha, hb] at hnorm'
      omega
    refine ⟨(q.1 + q.2, q.1 - 2 * q.2), ?_, ?_⟩
    · simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have h2xy : 2 * (q.1 + q.2) ^ 2 + (q.1 - 2 * q.2) ^ 2 = 24 * (m : ℤ) + 3 := by
        nlinarith [hnorm']
      refine ⟨⟨?_, ?_⟩, by omega, by omega, h2xy⟩
      · constructor <;> nlinarith [sq_nonneg (q.1 - 2 * q.2)]
      · constructor <;> nlinarith [sq_nonneg (q.1 + q.2)]
    · ext <;> omega

private lemma mod3_of_norm_zero {x y : ℤ} {M : ℕ}
    (hnorm : x ^ 2 + 2 * y ^ 2 = ((3 * M : ℕ) : ℤ)) (hmod : (x + y) % 3 = 2) :
    x % 3 = 1 ∧ y % 3 = 1 := by
  have hnorm' : x ^ 2 + 2 * y ^ 2 = 3 * (M : ℤ) := by simpa [Nat.cast_mul] using hnorm
  have h3 : (x ^ 2 + 2 * y ^ 2) % 3 = 0 := by omega
  have hsq1 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
  have hsq2 : y ^ 2 % 3 = (y % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
  have hcalc : (x ^ 2 + 2 * y ^ 2) % 3 = ((x % 3) ^ 2 % 3 + 2 * ((y % 3) ^ 2 % 3) % 3) % 3 := by
    rw [Int.add_emod, hsq1, Int.mul_emod, hsq2]
    norm_num
  have hr1 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hr2 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2
  · omega
  · rw [h1, h2] at hcalc; norm_num at hcalc; omega
  · rw [h1, h2] at hcalc; norm_num at hcalc; omega
  · rw [h1, h2] at hcalc; norm_num at hcalc; omega
  · exact ⟨h1, h2⟩
  · omega
  · rw [h1, h2] at hcalc; norm_num at hcalc; omega
  · omega
  · omega

private lemma card_Aset_mul_three (M : ℕ) : (Aset (3 * M)).card = (Aset M).card := by
  refine Finset.card_bij (fun p _ => ((-p.1 - 2 * p.2) / 3, (p.1 - p.2) / 3)) ?_ ?_ ?_
  · intro p hp
    simp only [Aset, Finset.mem_filter] at hp
    rcases hp with ⟨_, hnorm, hmod⟩
    have hnorm' : p.1 ^ 2 + 2 * p.2 ^ 2 = 3 * (M : ℤ) := by
      simpa [Nat.cast_mul] using hnorm
    have h12 : p.1 % 3 = 1 ∧ p.2 % 3 = 1 := mod3_of_norm_zero hnorm hmod
    set u := (-p.1 - 2 * p.2) / 3
    set v := (p.1 - p.2) / 3
    have hu3 : 3 * u = -p.1 - 2 * p.2 := by omega
    have hv3 : 3 * v = p.1 - p.2 := by omega
    have hnorm_u : u ^ 2 + 2 * v ^ 2 = (M : ℤ) := by
      have h9 : 9 * (u ^ 2 + 2 * v ^ 2) = 3 * (p.1 ^ 2 + 2 * p.2 ^ 2) := by
        calc 9 * (u ^ 2 + 2 * v ^ 2)
            = (3 * u) ^ 2 + 2 * (3 * v) ^ 2 := by ring
          _ = (-p.1 - 2 * p.2) ^ 2 + 2 * (p.1 - p.2) ^ 2 := by rw [hu3, hv3]
          _ = 3 * (p.1 ^ 2 + 2 * p.2 ^ 2) := by ring
      linarith
    have huv : u + v = -p.2 := by omega
    simp only [Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hnorm_u, by omega⟩
    · constructor <;> nlinarith [sq_nonneg v]
    · constructor <;> nlinarith [sq_nonneg u]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Aset, Finset.mem_filter] at hp₁ hp₂
    have h1 := mod3_of_norm_zero hp₁.2.1 hp₁.2.2
    have h2 := mod3_of_norm_zero hp₂.2.1 hp₂.2.2
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro q hq
    simp only [Aset, Finset.mem_filter] at hq
    rcases hq with ⟨_, hnorm, hmod⟩
    refine ⟨(2 * q.2 - q.1, -q.1 - q.2), ?_, ?_⟩
    · simp only [Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hnorm3 : (2 * q.2 - q.1) ^ 2 + 2 * (-q.1 - q.2) ^ 2 = ((3 * M : ℕ) : ℤ) := by
        push_cast; nlinarith [hnorm]
      refine ⟨⟨?_, ?_⟩, hnorm3, by omega⟩
      · constructor <;> nlinarith [sq_nonneg (-q.1 - q.2)]
      · constructor <;> nlinarith [sq_nonneg (2 * q.2 - q.1)]
    · ext <;> omega

open scoped Classical in
private lemma card_Aset_parity : ∀ M : ℕ, Odd M →
    ((Aset M).card : ZMod 2) =
      if ∃ r s : ℕ, M = 3 ^ r * s ^ 2 ∧ ¬ 3 ∣ s then 1 else 0 := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hodd
    have hMpos : 0 < M := by rcases hodd with ⟨t, rfl⟩; omega
    have hmod3 : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
    rcases hmod3 with hm0 | hm1 | hm2
    · obtain ⟨M', rfl⟩ : ∃ M', M = 3 * M' := ⟨M / 3, by omega⟩
      have hodd' : Odd M' := by
        rcases hodd with ⟨t, ht⟩
        by_contra he
        rw [Nat.not_odd_iff_even] at he
        rcases he with ⟨u, rfl⟩
        omega
      have hlt : M' < 3 * M' := by omega
      rw [card_Aset_mul_three, ih M' hlt hodd']
      congr 1
      apply propext
      constructor
      · rintro ⟨r, s, hrs, hnd⟩
        exact ⟨r + 1, s, by rw [pow_succ', mul_assoc, hrs], hnd⟩
      · rintro ⟨r, s, hrs, hnd⟩
        cases r with
        | zero =>
          simp at hrs
          exfalso
          have h3s : 3 ∣ s ^ 2 := ⟨M', hrs.symm⟩
          exact hnd (Nat.prime_three.dvd_of_dvd_pow h3s)
        | succ r =>
          rw [pow_succ', mul_assoc] at hrs
          exact ⟨r, s, by omega, hnd⟩
    · -- M % 3 = 1: involution (u, v) ↦ (u, -v)
      let F := (Aset M).filter fun p => p.2 = 0
      let G := (Aset M).filter fun p => p.2 ≠ 0
      have hcard_split : (Aset M).card = F.card + G.card := by
        have h := Finset.sum_filter_add_sum_filter_not (Aset M)
          (fun p : ℤ × ℤ => p.2 = 0) (fun _ => (1 : ℕ))
        simpa [F, G] using h.symm
      have hG_even : Even G.card := by
        refine card_even_of_involution G (fun p => (p.1, -p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [G, Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          rcases hp with ⟨⟨⟨hbx, hby⟩, hnorm, hmod⟩, hv0⟩
          have hv3 : p.2 % 3 = 0 := by
            have hr1 : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2 := by omega
            have hr2 : p.2 % 3 = 0 ∨ p.2 % 3 = 1 ∨ p.2 % 3 = 2 := by omega
            have hsq1 : p.1 ^ 2 % 3 = (p.1 % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
            have hsq2 : p.2 ^ 2 % 3 = (p.2 % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
            have h3 : (p.1 ^ 2 + 2 * p.2 ^ 2) % 3 = 1 := by omega
            rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
            · exact h2
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
            · exact h2
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
            · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          refine ⟨⟨⟨hbx, by omega, by omega⟩, by nlinarith, by omega⟩, by omega⟩
        · intro p _; ext <;> simp
        · intro p hp heq
          simp only [G, Finset.mem_filter] at hp
          have := congrArg Prod.snd heq
          dsimp at this
          omega
      rw [hcard_split, Nat.cast_add, zmod2_natCast_eq_zero_of_even hG_even, add_zero]
      by_cases hsq : ∃ s : ℕ, M = s ^ 2
      · rcases hsq with ⟨s, rfl⟩
        have hnd3 : ¬ 3 ∣ s := by
          intro h3
          rcases h3 with ⟨t, rfl⟩
          have : (3 * t) ^ 2 = 3 * (3 * t ^ 2) := by ring
          omega
        have hex : ∃ r s' : ℕ, s ^ 2 = 3 ^ r * s' ^ 2 ∧ ¬ 3 ∣ s' := ⟨0, s, by simp, hnd3⟩
        rw [if_pos hex]
        have hs12 : s % 3 = 1 ∨ s % 3 = 2 := by omega
        rcases hs12 with hs1 | hs2
        · have hF : F = {(-(s : ℤ), 0)} := by
            ext ⟨u, v⟩
            simp only [F, Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, hnorm, hmod⟩, rfl⟩
              have hu2 : u ^ 2 = (s : ℤ) ^ 2 := by simpa using hnorm
              have hus : u = (s : ℤ) ∨ u = -(s : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hu2
              rcases hus with rfl | rfl
              · omega
              · exact ⟨rfl, rfl⟩
            · rintro ⟨rfl, rfl⟩
              refine ⟨⟨⟨?_, ?_⟩, by push_cast; ring, by omega⟩, rfl⟩
              · push_cast; constructor <;> nlinarith
              · constructor <;> omega
          rw [hF]; simp
        · have hF : F = {((s : ℤ), 0)} := by
            ext ⟨u, v⟩
            simp only [F, Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, hnorm, hmod⟩, rfl⟩
              have hu2 : u ^ 2 = (s : ℤ) ^ 2 := by simpa using hnorm
              have hus : u = (s : ℤ) ∨ u = -(s : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hu2
              rcases hus with rfl | rfl
              · exact ⟨rfl, rfl⟩
              · omega
            · rintro ⟨rfl, rfl⟩
              refine ⟨⟨⟨?_, ?_⟩, by push_cast; ring, by omega⟩, rfl⟩
              · push_cast; constructor <;> nlinarith
              · constructor <;> omega
          rw [hF]; simp
      · have hnot : ¬ ∃ r s : ℕ, M = 3 ^ r * s ^ 2 ∧ ¬ 3 ∣ s := by
          rintro ⟨r, s, hrs, _⟩
          cases r with
          | zero => exact hsq ⟨s, by simpa using hrs⟩
          | succ r =>
            rw [pow_succ', mul_assoc] at hrs
            omega
        rw [if_neg hnot]
        have hF : F = ∅ := by
          ext ⟨u, v⟩
          simp only [F, Aset, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hnorm, _⟩, rfl⟩
          have hu2 : u ^ 2 = (M : ℤ) := by simpa using hnorm
          have hna : M = u.natAbs ^ 2 := by
            have : (u.natAbs : ℤ) ^ 2 = (M : ℤ) := by rw [Int.natAbs_sq]; exact hu2
            exact_mod_cast this.symm
          exact hsq ⟨u.natAbs, hna⟩
        rw [hF]; simp
    · -- M % 3 = 2: involution (u, v) ↦ (-u, v), no fixed points since u is odd
      have hnot : ¬ ∃ r s : ℕ, M = 3 ^ r * s ^ 2 ∧ ¬ 3 ∣ s := by
        rintro ⟨r, s, hrs, _⟩
        cases r with
        | zero =>
          simp at hrs
          have hs3 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
          have hsq : s ^ 2 % 3 = (s % 3) ^ 2 % 3 := by rw [sq, sq, Nat.mul_mod]
          rcases hs3 with h | h | h <;> rw [h] at hsq <;> omega
        | succ r =>
          rw [pow_succ', mul_assoc] at hrs
          omega
      rw [if_neg hnot]
      apply zmod2_natCast_eq_zero_of_even
      refine card_even_of_involution (Aset M) (fun p => (-p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Aset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨hbx, hby⟩, hnorm, hmod⟩
        have hu3 : p.1 % 3 = 0 := by
          have hr1 : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2 := by omega
          have hr2 : p.2 % 3 = 0 ∨ p.2 % 3 = 1 ∨ p.2 % 3 = 2 := by omega
          have hsq1 : p.1 ^ 2 % 3 = (p.1 % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
          have hsq2 : p.2 ^ 2 % 3 = (p.2 % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
          have h3 : (p.1 ^ 2 + 2 * p.2 ^ 2) % 3 = 2 := by omega
          rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          · exact h1
          · exact h1
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
          · exfalso; rw [Int.add_emod, hsq1, Int.mul_emod, hsq2, h1, h2] at h3; norm_num at h3
        refine ⟨⟨⟨by omega, by omega⟩, hby⟩, by nlinarith, by omega⟩
      · intro p _; ext <;> simp
      · intro p hp heq
        simp only [Aset, Finset.mem_filter] at hp
        have hu0 : p.1 = 0 := by
          have := congrArg Prod.fst heq
          dsimp at this
          omega
        rw [hu0] at hp
        rcases hodd with ⟨t, rfl⟩
        omega

private lemma three_pow_mod_eight (r : ℕ) :
    3 ^ r % 8 = if Even r then 1 else 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    by_cases he : Even r
    · rw [if_pos he] at ih
      have hne : ¬ Even (r + 1) := by rcases he with ⟨k, rfl⟩; intro ⟨l, hl⟩; omega
      rw [if_neg hne]
      omega
    · rw [if_neg he] at ih
      have he' : Even (r + 1) := by
        rw [Nat.not_even_iff_odd] at he
        rcases he with ⟨k, rfl⟩
        exact ⟨k + 1, by omega⟩
      rw [if_pos he']
      omega

private lemma split_three : ∀ n : ℕ, 0 < n → ∃ k s : ℕ, n = 3 ^ k * s ∧ ¬ 3 ∣ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      have hm : 0 < m := by omega
      obtain ⟨k, s, hms, hnd⟩ := ih m (by omega) hm
      exact ⟨k + 1, s, by rw [pow_succ', mul_assoc, hms], hnd⟩
    · exact ⟨0, n, by simp, h3⟩

private lemma triangular_iff_three_pow_sq (m : ℕ) :
    (∃ r s : ℕ, 8 * m + 1 = 3 ^ r * s ^ 2 ∧ ¬ 3 ∣ s) ↔
      (∃ j : ℕ, 2 * m = j * (j + 1)) := by
  constructor
  · rintro ⟨r, s, hrs, _⟩
    have hs_odd : Odd s := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨t, rfl⟩
      have : 3 ^ r * (t + t) ^ 2 = 2 * (3 ^ r * (2 * t ^ 2)) := by ring
      omega
    rcases hs_odd with ⟨t, rfl⟩
    have hsq8 : (2 * t + 1) ^ 2 % 8 = 1 := by
      have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
      rw [this]
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have : 4 * ((u + u) * (u + u + 1)) + 1 = 8 * (u * (2 * u + 1)) + 1 := by ring
        omega
      · have : 4 * ((2 * u + 1) * (2 * u + 1 + 1)) + 1 = 8 * ((2 * u + 1) * (u + 1)) + 1 := by ring
        omega
    have hr_even : Even r := by
      by_contra hne
      have h3r : 3 ^ r % 8 = 3 := by rw [three_pow_mod_eight, if_neg hne]
      have hprod : (3 ^ r * (2 * t + 1) ^ 2) % 8 = 3 := by
        rw [Nat.mul_mod, h3r, hsq8]
      omega
    rcases hr_even with ⟨k, rfl⟩
    have hsq : 8 * m + 1 = (3 ^ k * (2 * t + 1)) ^ 2 := by
      rw [hrs, mul_pow, ← pow_mul]; ring_nf
    have hw_odd : Odd (3 ^ k * (2 * t + 1)) := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨u, hu⟩
      rw [hu] at hsq
      have : (u + u) ^ 2 = 2 * (2 * u ^ 2) := by ring
      omega
    rcases hw_odd with ⟨j, hj⟩
    rw [hj] at hsq
    refine ⟨j, ?_⟩
    nlinarith
  · rintro ⟨j, hj⟩
    have h8 : 8 * m + 1 = (2 * j + 1) ^ 2 := by nlinarith
    obtain ⟨k, s, hks, hnd⟩ := split_three (2 * j + 1) (by omega)
    refine ⟨2 * k, s, ?_, hnd⟩
    rw [h8, hks, mul_pow, ← pow_mul]
    ring_nf

end OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.H1 := by
  classical
  intro m
  rw [OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1.coeff_pent_cube_eq_card_Tset]
  rw [OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1.card_Tset_eq_card_Aset]
  rw [OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1.card_Aset_parity (8 * m + 1) ⟨4 * m, by omega⟩]
  by_cases h : ∃ j : ℕ, 2 * m = j * (j + 1)
  · have h' : ∃ r s : ℕ, 8 * m + 1 = 3 ^ r * s ^ 2 ∧ ¬ 3 ∣ s :=
      (OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1.triangular_iff_three_pow_sq m).mpr h
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∃ r s : ℕ, 8 * m + 1 = 3 ^ r * s ^ 2 ∧ ¬ 3 ∣ s := fun h0 =>
      h ((OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.ProofH1.triangular_iff_three_pow_sq m).mp h0)
    rw [if_neg h', if_neg h]
