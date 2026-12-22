import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.Bertrand

/-!
Proof of `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H1`:
Density of distinct `m`-bit prime pairs in `[2^m, 2^(m+1))` for `n ≥ 40` (`m = n / 2 ≥ 20`).
Using the central binomial factorization split from Erdős's proof of Bertrand's postulate,
we show `2^m ≤ 2 * (m + 1) * P`, where `P` is the number of primes in `(2^m, 2^(m+1)]`.
Injecting distinct prime pairs + remaining bits into the target filtered Finset yields
`2^(n + k) ≤ n^3 * card`.
-/

namespace Proof_R4_H1_R2_H1_R1_H2_R1_H1

open Nat

private lemma sqrt_two_pow_succ_le (m : ℕ) :
    Nat.sqrt (2 * 2 ^ m) ≤ 2 ^ ((m + 2) / 2) := by
  have hsq : 2 * 2 ^ m ≤ (2 ^ ((m + 2) / 2)) ^ 2 := by
    rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans (Nat.sqrt_le_sqrt hsq) (by rw [Nat.sqrt_eq'])

private lemma six_mul_bound : ∀ m : ℕ, 20 ≤ m →
    6 * (m + 2) * 2 ^ ((m + 2) / 2) ≤ 2 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h20 : m = 20
    · subst h20; decide
    · by_cases h21 : m = 21
      · subst h21; decide
      · have hprev := ih (m - 2) (by omega) (by omega)
        have hdiv : (m + 2) / 2 = (m - 2 + 2) / 2 + 1 := by omega
        have hpow1 : 2 ^ ((m + 2) / 2) = 2 * 2 ^ ((m - 2 + 2) / 2) := by
          rw [hdiv, pow_succ]; ring
        have hpow2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
          have : m = (m - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        rw [hpow1, hpow2]
        have hlin : 6 * (m + 2) * 2 ≤ 4 * (6 * (m - 2 + 2)) := by omega
        calc 6 * (m + 2) * (2 * 2 ^ ((m - 2 + 2) / 2))
            = (6 * (m + 2) * 2) * 2 ^ ((m - 2 + 2) / 2) := by ring
          _ ≤ (4 * (6 * (m - 2 + 2))) * 2 ^ ((m - 2 + 2) / 2) :=
              Nat.mul_le_mul_right _ hlin
          _ = 4 * (6 * (m - 2 + 2) * 2 ^ ((m - 2 + 2) / 2)) := by ring
          _ ≤ 4 * 2 ^ (m - 2) := Nat.mul_le_mul_left 4 hprev

private lemma centralBinom_le_with_primes (M : ℕ) (hM : 2 < M) :
    M.centralBinom ≤
      (2 * M) ^ Nat.sqrt (2 * M) * 4 ^ (2 * M / 3) *
        (2 * M) ^ ((Finset.Ioc M (2 * M)).filter Nat.Prime).card := by
  have hM_pos : 0 < M := by omega
  have h2M_pos : 1 ≤ 2 * M := by omega
  let f : ℕ → ℕ := fun x => x ^ M.centralBinom.factorization x
  have hprod : M.centralBinom = ∏ x ∈ Finset.range (2 * M + 1), f x :=
    M.prod_pow_factorization_centralBinom.symm
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * M + 1)) (· ≤ 2 * M / 3)]
  apply Nat.mul_le_mul
  · -- First part: factors ≤ 2 * M / 3
    have hsub : (Finset.range (2 * M + 1)).filter (· ≤ 2 * M / 3) = Finset.range (2 * M / 3 + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsub]
    let S := (Finset.range (2 * M / 3 + 1)).filter Nat.Prime
    have hS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * M / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime M.centralBinom h, pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * M))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * M)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * M))).card = Nat.sqrt (2 * M) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right h2M_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * M / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        have hp_prime : p.Prime := (Finset.mem_filter.1 h1).2
        refine (Nat.pow_le_pow_right hp_prime.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.1 h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- Second part: factors > 2 * M / 3 reduce to primes in (M, 2 * M]
    let Pset := (Finset.Ioc M (2 * M)).filter Nat.Prime
    have hPeq : ∏ x ∈ Pset, f x = ∏ x ∈ (Finset.range (2 * M + 1)).filter (fun x => ¬ x ≤ 2 * M / 3), f x := by
      apply Finset.prod_subset
      · intro x hx
        simp only [Pset, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hx ⊢
        exact ⟨by omega, by omega⟩
      · intro x hx hxP
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hxP
        dsimp only [f]
        by_cases hpr : x.Prime
        · have hxM : x ≤ M := by
            by_contra hgt
            exact hxP ⟨⟨by omega, by omega⟩, hpr⟩
          have h3x : 2 * M < 3 * x := by omega
          rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hM hxM h3x, pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime M.centralBinom hpr, pow_zero]
    rw [← hPeq]
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * M)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]

private lemma prime_count_lower (m : ℕ) (hm : 20 ≤ m) :
    2 ^ m ≤ 2 * (m + 1) * ((Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime).card := by
  set M := 2 ^ m
  set P := ((Finset.Ioc M (2 * M)).filter Nat.Prime).card
  have hM_ge : 512 ≤ M := le_trans (by decide : 512 ≤ 2 ^ 20) (Nat.pow_le_pow_right (by decide) hm)
  have hlt := Nat.four_pow_lt_mul_centralBinom M (by omega)
  have hcb := centralBinom_le_with_primes M (by omega)
  have hcomb : 4 ^ M < M * ((2 * M) ^ Nat.sqrt (2 * M) * 4 ^ (2 * M / 3) * (2 * M) ^ P) :=
    lt_of_lt_of_le hlt (Nat.mul_le_mul_left M hcb)
  have h4M : 4 ^ M = 2 ^ (2 * M) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have h2M : 2 * M = 2 ^ (m + 1) := by
    dsimp only [M]; rw [pow_succ]; ring
  have h4d : 4 ^ (2 * M / 3) = 2 ^ (2 * (2 * M / 3)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have hpow1 : (2 * M) ^ Nat.sqrt (2 * M) = 2 ^ ((m + 1) * Nat.sqrt (2 * M)) := by
    rw [h2M, ← pow_mul]
  have hpow2 : (2 * M) ^ P = 2 ^ ((m + 1) * P) := by
    rw [h2M, ← pow_mul]
  have hrhs : M * ((2 * M) ^ Nat.sqrt (2 * M) * 4 ^ (2 * M / 3) * (2 * M) ^ P) =
      2 ^ (m + (m + 1) * Nat.sqrt (2 * M) + 2 * (2 * M / 3) + (m + 1) * P) := by
    rw [hpow1, h4d, hpow2]
    change 2 ^ m * (2 ^ ((m + 1) * Nat.sqrt (2 * M)) * 2 ^ (2 * (2 * M / 3)) * 2 ^ ((m + 1) * P)) = _
    simp only [← pow_add, Nat.add_assoc]
  rw [h4M, hrhs] at hcomb
  have hexp : 2 * M < m + (m + 1) * Nat.sqrt (2 * M) + 2 * (2 * M / 3) + (m + 1) * P :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hcomb
  have hsq : Nat.sqrt (2 * M) ≤ 2 ^ ((m + 2) / 2) := sqrt_two_pow_succ_le m
  have hsmall : 6 * (m + (m + 1) * Nat.sqrt (2 * M)) ≤ M := by
    have h1 : 6 * (m + (m + 1) * Nat.sqrt (2 * M)) ≤ 6 * (m + 2) * 2 ^ ((m + 2) / 2) := by
      have hpos : 1 ≤ 2 ^ ((m + 2) / 2) := Nat.one_le_pow _ 2 (by decide)
      have hmul : (m + 1) * Nat.sqrt (2 * M) ≤ (m + 1) * 2 ^ ((m + 2) / 2) :=
        Nat.mul_le_mul_left _ hsq
      have hm1 : m ≤ 1 * 2 ^ ((m + 2) / 2) := by
        have h2 : m / 2 + 1 ≤ (m + 2) / 2 := by omega
        have h3 : 2 * (m / 2 + 1) ≤ 2 ^ (m / 2 + 1) := by
          have htwo : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ 2 ^ k := by
            intro k; induction k with
            | zero => intro h; omega
            | succ t ih =>
              intro _
              cases t with
              | zero => decide
              | succ u => have := ih (by omega); rw [pow_succ]; omega
          exact htwo (m / 2 + 1) (by omega)
        have h4 : 2 ^ (m / 2 + 1) ≤ 2 ^ ((m + 2) / 2) := Nat.pow_le_pow_right (by decide) h2
        omega
      nlinarith
    exact le_trans h1 (six_mul_bound m hm)
  have hmul_P : 2 * (m + 1) * P = 2 * ((m + 1) * P) := by ring
  omega

private def bitsOf (m : ℕ) (v : ℕ) : Fin m → Bool :=
  fun i => Nat.testBit v (m - 1 - i.val)

private lemma value_ofFn_bitsOf :
    ∀ (m v : ℕ), v < 2 ^ m →
      (List.ofFn (bitsOf m v)).foldl (fun j b => 2 * j + cond b 1 0) 0 = v := by
  intro m
  induction m with
  | zero => intro v hv; simp at hv; simp [hv]
  | succ m ih =>
    intro v hv
    have hshift : ∀ (l : List Bool) (a : ℕ),
        l.foldl (fun acc b => 2 * acc + cond b 1 0) a =
          a * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + cond b 1 0) 0 := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons b rest ihr =>
        intro a
        simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
        rw [ihr (2 * a + cond b 1 0), ihr (cond b 1 0), pow_succ]
        ring
    rw [List.ofFn_succ]
    simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    rw [hshift, List.length_ofFn]
    have htail : (fun i : Fin m => bitsOf (m + 1) v i.succ) = bitsOf m (v % 2 ^ m) := by
      funext i
      dsimp only [bitsOf, Fin.val_succ]
      have hidx : m + 1 - 1 - (i.val + 1) = m - 1 - i.val := by omega
      rw [hidx, Nat.testBit_mod_two_pow]
      have hlt : m - 1 - i.val < m := by omega
      simp [hlt]
    rw [htail, ih (v % 2 ^ m) (Nat.mod_lt v (Nat.two_pow_pos m))]
    have hmsb : bitsOf (m + 1) v 0 = decide (v / 2 ^ m = 1) := by
      dsimp only [bitsOf]
      simp only [Fin.val_zero]
      have hsub : m + 1 - 1 - 0 = m := by omega
      rw [hsub, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : v / 2 ^ m < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
        simpa [pow_succ, Nat.mul_comm] using hv
      have hmod : (v / 2 ^ m) % 2 = v / 2 ^ m := Nat.mod_eq_of_lt hdiv
      rw [hmod]
    rw [hmsb]
    have hlt2 : v / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
      simpa [pow_succ, Nat.mul_comm] using hv
    have hdiv : v / 2 ^ m = 0 ∨ v / 2 ^ m = 1 := by
      cases hq : v / 2 ^ m with
      | zero => left; rfl
      | succ k =>
        rw [hq] at hlt2
        have hk : k = 0 := by omega
        right; omega
    have hmod_div := Nat.div_add_mod v (2 ^ m)
    rcases hdiv with h0 | h1
    · rw [h0] at hmod_div ⊢; simp at hmod_div ⊢; omega
    · rw [h1] at hmod_div ⊢; simp at hmod_div ⊢; omega

end Proof_R4_H1_R2_H1_R1_H2_R1_H1

open Proof_R4_H1_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1.H1 := by
  intro n k hn
  set m := n / 2
  have hm : 20 ≤ m := by omega
  set M := 2 ^ m
  set Pset := (Finset.Ioc M (2 * M)).filter Nat.Prime
  set P := Pset.card
  have hP_lb : M ≤ 2 * (m + 1) * P := prime_count_lower m hm
  have hM_ge : 1048576 ≤ M := le_trans (by decide : 1048576 ≤ 2 ^ 20) (Nat.pow_le_pow_right (by decide) hm)
  have hP_ge : 2 ≤ P := by
    by_contra hlt
    push_neg at hlt
    have hP1 : P ≤ 1 := by omega
    have : M ≤ 2 * (m + 1) := by nlinarith
    have h2 : 2 * (m + 1) < M := by
      have h6 := six_mul_bound m hm
      have hpos : 1 ≤ 2 ^ ((m + 2) / 2) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [M]
      nlinarith
    omega
  -- Target Finset
  let value : List Bool → ℕ := fun bs => bs.foldl (fun j b => 2 * j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let half := bs.length / 2
    (2 ^ half + value (bs.take half), 2 ^ half + value ((bs.drop half).take half))
  let target : Finset ((Fin n → Bool) × (Fin k → Bool)) :=
    @Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
      let bs := List.ofFn z.1
      let a := (operands bs).1
      let b := (operands bs).2
      a.Prime ∧ b.Prime ∧ a ≠ b)
      (fun _ => Classical.propDecidable _) Finset.univ
  -- Domain Finset: distinct prime pairs × remaining (n - 2*m) bits × k coin bits
  let pairs : Finset (ℕ × ℕ) := (Pset ×ˢ Pset).filter (fun p => p.1 ≠ p.2)
  let remBits : Finset (Fin (n - 2 * m) → Bool) := Finset.univ
  let coinBits : Finset (Fin k → Bool) := Finset.univ
  let dom : Finset ((ℕ × ℕ) × (Fin (n - 2 * m) → Bool) × (Fin k → Bool)) :=
    pairs ×ˢ (remBits ×ˢ coinBits)
  let emb : ((ℕ × ℕ) × (Fin (n - 2 * m) → Bool) × (Fin k → Bool)) →
      (Fin n → Bool) × (Fin k → Bool) := fun ⟨⟨a, b⟩, r, c⟩ =>
    (fun i : Fin n =>
      if h1 : i.val < m then bitsOf m (a - M) ⟨i.val, h1⟩
      else if h2 : i.val < 2 * m then bitsOf m (b - M) ⟨i.val - m, by omega⟩
      else r ⟨i.val - 2 * m, by omega⟩,
     c)
  have hemb_mem : ∀ x ∈ dom, emb x ∈ target := by
    rintro ⟨⟨a, b⟩, r, c⟩ hx
    simp only [dom, pairs, remBits, coinBits, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, and_true, true_and] at hx
    obtain ⟨⟨ha, hb⟩, hab⟩ := hx
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at ha hb
    have ha_lt : a < 2 * M := by
      rcases lt_or_eq_of_le ha.1.2 with h | h
      · exact h
      · exfalso
        have hnot : ¬ (2 * M).Prime := Nat.not_prime_mul (by decide) (by omega)
        exact hnot (h ▸ ha.2)
    have hb_lt : b < 2 * M := by
      rcases lt_or_eq_of_le hb.1.2 with h | h
      · exact h
      · exfalso
        have hnot : ¬ (2 * M).Prime := Nat.not_prime_mul (by decide) (by omega)
        exact hnot (h ▸ hb.2)
    have htake : (List.ofFn (emb ((a, b), r, c)).1).take m = List.ofFn (bitsOf m (a - M)) := by
      apply List.ext_getElem
      · simp [m]; omega
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_ofFn, emb]
        have hi : i < m := by simpa using hi2
        rw [dif_pos hi]
    have hdrop : ((List.ofFn (emb ((a, b), r, c)).1).drop m).take m = List.ofFn (bitsOf m (b - M)) := by
      apply List.ext_getElem
      · simp [m]; omega
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, emb]
        have hi : i < m := by simpa using hi2
        have hnot1 : ¬ (m + i < m) := by omega
        have h2 : m + i < 2 * m := by omega
        rw [dif_neg hnot1, dif_pos h2]
        congr 1
        exact Fin.ext (by dsimp only; omega)
    have hvalA : value ((List.ofFn (emb ((a, b), r, c)).1).take m) = a - M := by
      rw [htake]; exact value_ofFn_bitsOf m (a - M) (by omega)
    have hvalB : value (((List.ofFn (emb ((a, b), r, c)).1).drop m).take m) = b - M := by
      rw [hdrop]; exact value_ofFn_bitsOf m (b - M) (by omega)
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, operands, List.length_ofFn]
    have hop1 : M + value ((List.ofFn (emb ((a, b), r, c)).1).take m) = a := by
      rw [hvalA]; omega
    have hop2 : M + value (((List.ofFn (emb ((a, b), r, c)).1).drop m).take m) = b := by
      rw [hvalB]; omega
    exact ⟨by simpa [m, M, hop1] using ha.2, by simpa [m, M, hop2] using hb.2,
      by simpa [m, M, hop1, hop2] using hab⟩
  have hemb_inj : Set.InjOn emb dom := by
    rintro ⟨⟨a1, b1⟩, r1, c1⟩ hx1 ⟨⟨a2, b2⟩, r2, c2⟩ hx2 heq
    have hc : c1 = c2 := congrArg Prod.snd heq
    have hf : (emb ((a1, b1), r1, c1)).1 = (emb ((a2, b2), r2, c2)).1 := congrArg Prod.fst heq
    simp only [Finset.mem_coe, dom, pairs, remBits, coinBits, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, and_true] at hx1 hx2
    obtain ⟨⟨ha1, hb1⟩, _⟩ := hx1
    obtain ⟨⟨ha2, hb2⟩, _⟩ := hx2
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at ha1 hb1 ha2 hb2
    have hlt_prime : ∀ p, M < p → p ≤ 2 * M → p.Prime → p < 2 * M := fun p _ hle hpr => by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; exact (Nat.not_prime_mul (by decide) (by omega)) (h ▸ hpr)
    have ha1_lt := hlt_prime a1 ha1.1.1 ha1.1.2 ha1.2
    have ha2_lt := hlt_prime a2 ha2.1.1 ha2.1.2 ha2.2
    have hb1_lt := hlt_prime b1 hb1.1.1 hb1.1.2 hb1.2
    have hb2_lt := hlt_prime b2 hb2.1.1 hb2.1.2 hb2.2
    have hba : bitsOf m (a1 - M) = bitsOf m (a2 - M) := by
      funext i
      have hfi := congrFun hf ⟨i.val, by have := i.isLt; omega⟩
      simpa [emb, i.isLt] using hfi
    have hbb : bitsOf m (b1 - M) = bitsOf m (b2 - M) := by
      funext i
      have hfi := congrFun hf ⟨m + i.val, by have := i.isLt; omega⟩
      have h1 : ¬ (m + i.val < m) := by omega
      have h2 : m + i.val < 2 * m := by have := i.isLt; omega
      simp only [emb, dif_neg h1, dif_pos h2] at hfi
      have hfin : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simpa [hfin] using hfi
    have hr : r1 = r2 := by
      funext i
      have hfi := congrFun hf ⟨2 * m + i.val, by have := i.isLt; omega⟩
      have h1 : ¬ (2 * m + i.val < m) := by omega
      have h2 : ¬ (2 * m + i.val < 2 * m) := by omega
      simp only [emb, dif_neg h1, dif_neg h2] at hfi
      have hfin : (⟨2 * m + i.val - 2 * m, by omega⟩ : Fin (n - 2 * m)) = i := Fin.ext (by dsimp only; omega)
      simpa [hfin] using hfi
    have ha_eq : a1 = a2 := by
      have h1 := value_ofFn_bitsOf m (a1 - M) (by omega)
      have h2 := value_ofFn_bitsOf m (a2 - M) (by omega)
      rw [hba] at h1
      omega
    have hb_eq : b1 = b2 := by
      have h1 := value_ofFn_bitsOf m (b1 - M) (by omega)
      have h2 := value_ofFn_bitsOf m (b2 - M) (by omega)
      rw [hbb] at h1
      omega
    subst ha_eq; subst hb_eq; subst hr; subst hc; rfl
  have hcard_le : dom.card ≤ target.card :=
    Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
  have hpairs_card : pairs.card = P * (P - 1) := by
    let diag := Pset.image (fun x => (x, x))
    have hdiag_sub : diag ⊆ Pset ×ˢ Pset := by
      intro p hp
      simp only [diag, Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact Finset.mem_product.mpr ⟨hx, hx⟩
    have hpairs_eq : pairs = (Pset ×ˢ Pset) \ diag := by
      ext ⟨x, y⟩
      simp only [pairs, diag, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hne⟩
        refine ⟨⟨hx, hy⟩, ?_⟩
        rintro ⟨a, _, rfl, rfl⟩
        exact hne rfl
      · rintro ⟨⟨hx, hy⟩, hnot⟩
        refine ⟨⟨hx, hy⟩, ?_⟩
        intro hxy; subst hxy
        exact hnot ⟨x, hx, rfl, rfl⟩
    have hdiag_card : diag.card = P :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    rw [hpairs_eq, Finset.card_sdiff_of_subset hdiag_sub, Finset.card_product, hdiag_card]
    change P * P - P = P * (P - 1)
    rw [Nat.mul_sub_one]
  have hdom_card : dom.card = P * (P - 1) * 2 ^ (n - 2 * m) * 2 ^ k := by
    simp only [dom, Finset.card_product, hpairs_card, remBits, coinBits,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring
  have hmain : 2 ^ (2 * m) ≤ n ^ 3 * (P * (P - 1)) := by
    have hP_sq : M ^ 2 ≤ 4 * (m + 1) ^ 2 * P ^ 2 := by
      have := Nat.pow_le_pow_left hP_lb 2
      calc M ^ 2 ≤ (2 * (m + 1) * P) ^ 2 := this
        _ = 4 * (m + 1) ^ 2 * P ^ 2 := by ring
    have hP_half : P ^ 2 ≤ 2 * (P * (P - 1)) := by
      have : P ≤ 2 * (P - 1) := by omega
      calc P ^ 2 = P * P := by ring
        _ ≤ P * (2 * (P - 1)) := Nat.mul_le_mul_left P this
        _ = 2 * (P * (P - 1)) := by ring
    have h8 : 8 * (m + 1) ^ 2 ≤ n ^ 3 := by
      have hm_le : m + 1 ≤ n := by omega
      have hsq : (m + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm_le 2
      have h8n : 8 * (m + 1) ^ 2 ≤ 8 * n ^ 2 := Nat.mul_le_mul_left 8 hsq
      have h8n2 : 8 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (by omega)
      have hcube : n * n ^ 2 = n ^ 3 := by ring
      omega
    have h2m : 2 ^ (2 * m) = M ^ 2 := by dsimp only [M]; rw [← pow_mul, Nat.mul_comm]
    rw [h2m]
    calc M ^ 2 ≤ 4 * (m + 1) ^ 2 * P ^ 2 := hP_sq
      _ ≤ 4 * (m + 1) ^ 2 * (2 * (P * (P - 1))) := Nat.mul_le_mul_left _ hP_half
      _ = 8 * (m + 1) ^ 2 * (P * (P - 1)) := by ring
      _ ≤ n ^ 3 * (P * (P - 1)) := Nat.mul_le_mul_right _ h8
  have hpow_split : 2 ^ (n + k) = 2 ^ (2 * m) * 2 ^ (n - 2 * m) * 2 ^ k := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [hpow_split]
  calc 2 ^ (2 * m) * 2 ^ (n - 2 * m) * 2 ^ k
      ≤ n ^ 3 * (P * (P - 1)) * 2 ^ (n - 2 * m) * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmain)
    _ = n ^ 3 * (P * (P - 1) * 2 ^ (n - 2 * m) * 2 ^ k) := by ring
    _ = n ^ 3 * dom.card := by rw [hdom_card]
    _ ≤ n ^ 3 * target.card := Nat.mul_le_mul_left _ hcard_le
