import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5

-- Reduction Erdos396.erdos_396.R3.H2.R5.H2.R1 of step Erdos396.erdos_396.R3.H2.R5.H2
-- Credit: @MattPrig

/-!
# Medium-Prime Base-`p` Digit Sieve Reduction for `Erdos396.erdos_396.R3.H2.R5.H2`

We reduce `OMA.R_Erdos396_erdos_396_R3_H2_R5.H2` by proving unconditionally the quantitative
medium-prime base-`p` digit sieve on the primorial-factorial progression `n = M * (t + 1) - 1`:

1. `small_digits_card_le`: for any `p ≥ 2` and `R : ℕ`, the number of `x < p ^ (R + 1)` with
   `p ∣ x` whose `R` base-`p` digits at positions `1, ..., R` are all strictly less than `p / 2`
   is at most `((p + 1) / 2) ^ R`.
2. `digit_sieve_one_prime`: for any prime `p` coprime to `M` and shift `i + 1 < M`, the number
   of `t < T` with `p ∣ M * (t + 1) - 1 - i` and no high base-`p` digit in positions `1, ..., R`
   is at most `(T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R`.
3. Excluding `t < Y ^ 2` guarantees `p * (p + 1) ≤ 2 * (n - i)` for every `p ≤ Y`.

This splits `R3.H2.R5.H2` into:
- `H1`: the purely analytic/elementary tail inequality bounding the square-sieve, small-`t`,
  and medium-prime digit-sieve losses below `T / c`.
- `H2`: the large-prime (`p > Y`) positive-density core, completely freed of all primes `p ≤ Y`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R5_H2_R1

open Finset Nat OMA.R_Erdos396_erdos_396_R3_H2_R5
open scoped Classical

/-- Analytic/elementary tail bound: for any `k` and density parameter `c > 0`, there exist
`B > 2k`, `u ≥ 2`, and `T₀` such that whenever `B ≤ Y`, `T₀ ≤ T`, and `Y ^ (u + 2) ≤ T`, some
digit-window schedule `R : ℕ → ℕ` keeps the combined square-sieve, small-`t`, and medium-prime
digit-sieve losses strictly below `T / c`. -/
def H1 : Prop :=
  ∀ k c : ℕ, 0 < c →
    ∃ B u T₀ : ℕ, 2 ≤ B ∧ 2 * k < B ∧ 2 ≤ u ∧
      ∀ Y T : ℕ, B ≤ Y → T₀ ≤ T → Y ^ (u + 2) ≤ T →
        ∃ R : ℕ → ℕ,
          c * ((k + 1) * (T / B + Nat.sqrt (((k + 1).factorial * primorial B) * T) + 1) +
            Y ^ 2 +
            (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
              (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) < T

/-- Large-prime core (`p > Y` only): positive density `1 / c` of indices `t < T` for which every
prime `p > Y` dividing `n - i` (`i ≤ k`) satisfies the required dyadic/high-digit condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧
    ∀ B u T₀ : ℕ, 2 ≤ B → 2 * k < B → 2 ≤ u →
      ∃ Y T : ℕ, B ≤ Y ∧ T₀ ≤ T ∧ Y ^ (u + 2) ≤ T ∧
        ∃ S : Finset ℕ, S ⊆ Finset.range T ∧ T ≤ c * S.card ∧
          ∀ t ∈ S, ∀ p : ℕ, p.Prime → Y < p →
            let n := ((k + 1).factorial * primorial B) * (t + 1) - 1
            ∀ i ≤ k, p ∣ n - i →
              p * (p + 1) ≤ 2 * (n - i) ∧
              (p ^ 2 ≤ n - i →
                (∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2))) →
                ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p))

lemma mod_pow_div_pow_mod_eq {x p R s : ℕ} (hp : 0 < p) (hs : s ≤ R) :
    ((x % p ^ (R + 1)) / p ^ s) % p = (x / p ^ s) % p := by
  have hpow : p ^ (R + 1) = p ^ s * p ^ (R + 1 - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hps_pos : 0 < p ^ s := pow_pos hp s
  have hdiv' : x = x % p ^ (R + 1) + p ^ s * (p ^ (R + 1 - s) * (x / p ^ (R + 1))) := by
    rw [← Nat.mul_assoc, ← hpow, Nat.mod_add_div]
  have hq : x / p ^ s = (x % p ^ (R + 1)) / p ^ s + p ^ (R + 1 - s) * (x / p ^ (R + 1)) := by
    conv_lhs => rw [hdiv']
    rw [Nat.add_mul_div_left _ _ hps_pos]
  have hp_dvd : p ∣ p ^ (R + 1 - s) := dvd_pow_self p (by omega)
  obtain ⟨m, hm⟩ := hp_dvd
  rw [hq, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]

lemma small_digits_card_le {p : ℕ} (hp : 2 ≤ p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter
      (fun x => p ∣ x ∧ ∀ s : ℕ, 1 ≤ s → s ≤ R → 2 * ((x / p ^ s) % p) < p)).card ≤
      ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    have hsub :
        (range (p ^ (0 + 1))).filter
          (fun x => p ∣ x ∧ ∀ s : ℕ, 1 ≤ s → s ≤ 0 → 2 * ((x / p ^ s) % p) < p) ⊆ {0} := by
      intro x hx
      obtain ⟨hx_lt, hxdvd, _⟩ := mem_filter.mp hx
      have hx_p : x < p := by simpa using mem_range.mp hx_lt
      have hx0 : x = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hxdvd
        omega
      simp [hx0]
    calc
      ((range (p ^ (0 + 1))).filter
        (fun x => p ∣ x ∧ ∀ s : ℕ, 1 ≤ s → s ≤ 0 → 2 * ((x / p ^ s) % p) < p)).card
          ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
      _ = ((p + 1) / 2) ^ 0 := by simp
  | succ R ih =>
    let A := (range (p ^ (R + 2))).filter
      (fun x => p ∣ x ∧ ∀ s : ℕ, 1 ≤ s → s ≤ R + 1 → 2 * ((x / p ^ s) % p) < p)
    let B := (range (p ^ (R + 1))).filter
      (fun x => p ∣ x ∧ ∀ s : ℕ, 1 ≤ s → s ≤ R → 2 * ((x / p ^ s) % p) < p)
    let C := range ((p + 1) / 2)
    have hcard : A.card ≤ (B ×ˢ C).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => (x % p ^ (R + 1), x / p ^ (R + 1))) ?_ ?_
      · intro x hx
        obtain ⟨hx_lt, hxdvd, hx_dig⟩ := mem_filter.mp (Finset.mem_coe.mp hx)
        have hx_lt' : x < p ^ (R + 2) := mem_range.mp hx_lt
        have hp_pos : 0 < p := by omega
        have hpow_pos : 0 < p ^ (R + 1) := pow_pos hp_pos (R + 1)
        refine Finset.mem_coe.mpr (mem_product.mpr ⟨?_, ?_⟩)
        · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hpow_pos), ?_, ?_⟩
          · have hp_dvd_pow : p ∣ p ^ (R + 1) := dvd_pow_self p (by omega)
            have hdecomp := Nat.mod_add_div x (p ^ (R + 1))
            exact (Nat.dvd_add_left (hp_dvd_pow.trans (dvd_mul_right _ _))).mp
              (hdecomp.symm ▸ hxdvd)
          · intro s hs1 hsR
            rw [mod_pow_div_pow_mod_eq hp_pos hsR]
            exact hx_dig s hs1 (by omega)
        · dsimp only
          have hq_lt_p : x / p ^ (R + 1) < p := by
            rw [Nat.div_lt_iff_lt_mul hpow_pos]
            simpa [pow_succ, Nat.mul_comm] using hx_lt'
          have htop := hx_dig (R + 1) (by omega) le_rfl
          rw [Nat.mod_eq_of_lt hq_lt_p] at htop
          exact mem_range.mpr (by omega)
      · intro x _ y _ heq
        have h1 : x % p ^ (R + 1) = y % p ^ (R + 1) := congrArg Prod.fst heq
        have h2 : x / p ^ (R + 1) = y / p ^ (R + 1) := congrArg Prod.snd heq
        rw [← Nat.mod_add_div x (p ^ (R + 1)), h1, h2, Nat.mod_add_div]
    calc
      A.card ≤ (B ×ˢ C).card := hcard
      _ = B.card * C.card := Finset.card_product B C
      _ ≤ ((p + 1) / 2) ^ R * ((p + 1) / 2) := by
        simpa [C] using Nat.mul_le_mul_right ((p + 1) / 2) ih
      _ = ((p + 1) / 2) ^ (R + 1) := (pow_succ _ _).symm

lemma digit_sieve_one_prime {M T i p R : ℕ} (hp : p.Prime) (hcop : p.Coprime M)
    (hiM : i + 1 < M) :
    ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ R → 2 * (((M * (t + 1) - 1 - i) / p ^ s) % p) < p)).card ≤
      (T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R := by
  let E := (range (p ^ (R + 1))).filter
    (fun x => p ∣ x ∧ ∀ s : ℕ, 1 ≤ s → s ≤ R → 2 * ((x / p ^ s) % p) < p)
  let fib (x : ℕ) : Finset ℕ :=
    (range T).filter (fun t => M * (t + 1) ≡ x + (i + 1) [MOD p ^ (R + 1)])
  have hsub :
      (range T).filter (fun t =>
        p ∣ M * (t + 1) - 1 - i ∧
        ∀ s : ℕ, 1 ≤ s → s ≤ R → 2 * (((M * (t + 1) - 1 - i) / p ^ s) % p) < p) ⊆
        E.biUnion fib := by
    intro t ht
    obtain ⟨htT, hdvd, hdig⟩ := mem_filter.mp ht
    let a := M * (t + 1) - 1 - i
    let x := a % p ^ (R + 1)
    have hpow_pos : 0 < p ^ (R + 1) := pow_pos hp.pos (R + 1)
    have hdvd' : p ∣ a := hdvd
    have hxE : x ∈ E := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hpow_pos), ?_, ?_⟩
      · have hp_dvd_pow : p ∣ p ^ (R + 1) := dvd_pow_self p (by omega)
        have hdecomp := Nat.mod_add_div a (p ^ (R + 1))
        exact (Nat.dvd_add_left (hp_dvd_pow.trans (dvd_mul_right _ _))).mp
          (hdecomp.symm ▸ hdvd')
      · intro s hs1 hsR
        rw [mod_pow_div_pow_mod_eq hp.pos hsR]
        exact hdig s hs1 hsR
    refine mem_biUnion.mpr ⟨x, hxE, mem_filter.mpr ⟨htT, ?_⟩⟩
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have ha_eq : a + (i + 1) = M * (t + 1) := by dsimp [a]; omega
    rw [← ha_eq]
    have hmod : a ≡ x [MOD p ^ (R + 1)] := (Nat.mod_modEq a (p ^ (R + 1))).symm
    exact hmod.add_right (i + 1)
  have hfib_le : ∀ x ∈ E, (fib x).card ≤ T / p ^ (R + 1) + 1 := fun x _ =>
    congruence_count M T (p ^ (R + 1)) (x + (i + 1)) (hcop.pow_left (R + 1))
  calc
    ((range T).filter (fun t =>
        p ∣ M * (t + 1) - 1 - i ∧
        ∀ s : ℕ, 1 ≤ s → s ≤ R → 2 * (((M * (t + 1) - 1 - i) / p ^ s) % p) < p)).card
        ≤ (E.biUnion fib).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ E, (fib x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ E, (T / p ^ (R + 1) + 1) := sum_le_sum hfib_le
    _ = E.card * (T / p ^ (R + 1) + 1) := by simp
    _ = (T / p ^ (R + 1) + 1) * E.card := Nat.mul_comm _ _
    _ ≤ (T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R :=
      Nat.mul_le_mul_left _ (small_digits_card_le hp.two_le R)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R5.H2 := by
  intro h1 h2 k
  obtain ⟨c, hc_pos, hc_spec⟩ := h2 k
  obtain ⟨B, u, T₀, hB2, h2k, hu2, hB_spec⟩ := h1 k c hc_pos
  obtain ⟨Y, T, hBY, hT₀, hYT, S, hST, hScard, hSgood⟩ := hc_spec B u T₀ hB2 h2k hu2
  obtain ⟨R, hR_bound⟩ := hB_spec Y T hBY hT₀ hYT
  let M := (k + 1).factorial * primorial B
  have hprim2 : 2 ≤ primorial B := by simpa using primorial_mono hB2
  have hM_gt : k + 1 < M := by
    have h := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hprim2
    dsimp [M]; omega
  have hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := by
    intro p hp dvd
    rcases hp.dvd_mul.mp dvd with inFact | inPrim
    · exact (hp.dvd_factorial.mp inFact).trans (by omega)
    · have mem : p ∈ (primorial B).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, inPrim, primorial_ne_zero B⟩
      rw [primeFactors_primorial] at mem
      exact (mem_primesLE.mp mem).1
  let P := (Finset.Ioc B Y).filter Nat.Prime
  let badSmall := range (Y ^ 2)
  let badMed := (range (k + 1)).biUnion fun i =>
    P.biUnion fun p =>
      (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧
        ∀ s : ℕ, 1 ≤ s → s ≤ R p → 2 * (((M * (t + 1) - 1 - i) / p ^ s) % p) < p
  have hbadMed_le :
      badMed.card ≤
        (k + 1) * ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
    refine card_biUnion_le.trans ?_
    calc
      ∑ i ∈ range (k + 1),
          (P.biUnion fun p =>
            (range T).filter fun t =>
              p ∣ M * (t + 1) - 1 - i ∧
              ∀ s : ℕ, 1 ≤ s → s ≤ R p → 2 * (((M * (t + 1) - 1 - i) / p ^ s) % p) < p).card
          ≤ ∑ _i ∈ range (k + 1),
              ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
        refine sum_le_sum fun i hi => card_biUnion_le.trans (sum_le_sum fun p hpP => ?_)
        have hp_prime : p.Prime := (mem_filter.mp hpP).2
        have hBp : B < p := (mem_Ioc.mp (mem_filter.mp hpP).1).1
        have hcop : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr fun hd => by
          have := hSmooth p hp_prime hd
          omega
        have hiM : i + 1 < M := by
          have := mem_range.mp hi
          omega
        exact digit_sieve_one_prime hp_prime hcop hiM
      _ = (k + 1) * ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
        simp
  let G := (S \ badSmall) \ badMed
  have hGT : G ⊆ range T := fun t ht =>
    hST (mem_sdiff.mp (mem_sdiff.mp ht).1).1
  have hGcard : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card := by
    have hs1 : S.card ≤ (S \ badSmall).card + badSmall.card :=
      Finset.card_le_card_sdiff_add_card
    have hs2 : (S \ badSmall).card ≤ G.card + badMed.card :=
      Finset.card_le_card_sdiff_add_card
    have hbadSmall_card : badSmall.card = Y ^ 2 := Finset.card_range (Y ^ 2)
    have hS_le : S.card ≤ G.card + Y ^ 2 +
        (k + 1) * ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
      omega
    have hmul : T ≤ c * (G.card + Y ^ 2 +
        (k + 1) * ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) :=
      hScard.trans (Nat.mul_le_mul_left c hS_le)
    have hlt : c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + Y ^ 2 +
        (k + 1) * ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) <
        c * (G.card + Y ^ 2 +
        (k + 1) * ∑ p ∈ P, (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) :=
      lt_of_lt_of_le hR_bound hmul
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  refine ⟨B, hB2, h2k, T, G, hGT, hGcard, ?_⟩
  intro t htG p hp hBp
  dsimp only
  intro i hik hdvd
  have ht_not_med : t ∉ badMed := (mem_sdiff.mp htG).2
  have ht_sdiff1 : t ∈ S \ badSmall := (mem_sdiff.mp htG).1
  have htS : t ∈ S := (mem_sdiff.mp ht_sdiff1).1
  have ht_not_small : t ∉ badSmall := (mem_sdiff.mp ht_sdiff1).2
  by_cases hpY : Y < p
  · exact hSgood t htS p hp hpY i hik hdvd
  · push Not at hpY
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hpY⟩, hp⟩
    have htY2 : Y ^ 2 ≤ t := by
      by_contra hlt
      exact ht_not_small (mem_range.mpr (by omega))
    have hp2_le_t : p ^ 2 ≤ t := (Nat.pow_le_pow_left hpY 2).trans htY2
    have hMt_sub : t ≤ M * (t + 1) - 1 - i := by
      have h1 : 1 * t ≤ M * t := Nat.mul_le_mul_right t (by omega)
      have h2 : M * (t + 1) = M * t + M := by ring
      omega
    have hband : p * (p + 1) ≤ 2 * (M * (t + 1) - 1 - i) := by
      have hpp : p * (p + 1) ≤ 2 * p ^ 2 := by nlinarith [hp.two_le]
      omega
    refine ⟨hband, fun _ _ => ?_⟩
    by_contra hno
    push Not at hno
    apply ht_not_med
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    refine mem_biUnion.mpr ⟨p, hpP, ?_⟩
    refine mem_filter.mpr ⟨hST htS, hdvd, fun s hs1 _ => ?_⟩
    exact hno s hs1

end OMA.R_Erdos396_erdos_396_R3_H2_R5_H2_R1
