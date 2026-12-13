import OMAReductions.R_oeis_a253628_R1
import Mathlib

open OMA.S_oeis_a253628 (psi)

private lemma cast_succ_div_le {p m : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    ((p : ℚ) + 1) / p ≤ ((m : ℚ) + 1) / m := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hmp' : (m : ℚ) ≤ p := by exact_mod_cast hmp
  rw [div_le_div_iff₀ (hm'.trans_le hmp') hm']
  nlinarith

theorem OMA.solution : OMA.R_oeis_a253628_R1.H1 := by
  intro n hn hcomp hsq hpair hcard hmod
  have hn0 : 0 < n := by omega
  have hfactors : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  let p := n.primeFactors.min' hfactors
  have hp : p ∈ n.primeFactors := Finset.min'_mem _ _
  let s := n.primeFactors.erase p
  have hmem : ∀ q ∈ s, q ∈ n.primeFactors := fun _ hq => Finset.mem_of_mem_erase hq
  have hrad := Nat.prod_primeFactors_of_squarefree hsq
  have hpsi : psi n = ∏ q ∈ n.primeFactors, (q + 1) := by
    rw [psi, hrad, Nat.div_self hn0, one_mul]
  have hnprod : p * (∏ q ∈ s, q) = n :=
    (Finset.mul_prod_erase n.primeFactors id hp).trans hrad
  have hpsiprod : (p + 1) * (∏ q ∈ s, (q + 1)) = psi n :=
    (Finset.mul_prod_erase n.primeFactors (fun q => q + 1) hp).trans hpsi.symm
  have hs : s.Nonempty := by
    by_contra h
    have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have heq : p = n := by simpa [hempty] using hnprod
    exact hcomp (heq ▸ Nat.prime_of_mem_primeFactors hp)
  have htwo : 2 ∉ n.primeFactors := by
    intro ht
    have heq : p = 2 := le_antisymm (Finset.min'_le _ _ ht)
      (Nat.prime_of_mem_primeFactors hp).two_le
    obtain ⟨q, hq⟩ := hs
    have hqodd := (Nat.prime_of_mem_primeFactors (hmem q hq)).eq_two_or_odd.resolve_left
      (fun he => Finset.ne_of_mem_erase hq (he.trans heq.symm))
    exact hpair 2 ht q (hmem q hq) (by omega)
  have hodd : ∀ q ∈ n.primeFactors, q % 2 = 1 := fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd.resolve_left (fun h => htwo (h ▸ hq))
  have heven : 2 ∣ psi n :=
    (show 2 ∣ p + 1 by have := hodd p hp; omega).trans
      (OMA.R_oeis_a253628_R1.succ_dvd_psi hp)
  -- Increasing the least factor by one adds the product of the remaining factors.
  have hlower : n + 1 < psi n := by
    have hprod : 1 < ∏ q ∈ s, q := by
      simpa using
        Finset.prod_lt_prod_of_nonempty (f := fun _ => (1 : ℕ)) (g := id)
          (fun _ _ => Nat.one_pos)
          (fun q hq => (Nat.prime_of_mem_primeFactors (hmem q hq)).one_lt) hs
    have hmono : (∏ q ∈ s, q) ≤ ∏ q ∈ s, (q + 1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
    calc
      n + 1 < (p + 1) * (∏ q ∈ s, q) := by
        rw [Nat.add_mul, one_mul, hnprod]
        omega
      _ ≤ (p + 1) * (∏ q ∈ s, (q + 1)) := Nat.mul_le_mul_left _ hmono
      _ = psi n := hpsiprod
  -- The least factor contributes at most 4/3, and the other factors at most 6/5 each.
  have hupper : psi n < 3 * n := by
    have hp3 : 3 ≤ p := by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have := hodd p hp
      omega
    have hq5 : ∀ q ∈ s, 5 ≤ q := by
      intro q hq
      have hlt : p < q := lt_of_le_of_ne (Finset.min'_le _ _ (hmem q hq))
        (Finset.ne_of_mem_erase hq).symm
      have := hodd q (hmem q hq)
      omega
    have hcard_s : s.card ≤ 4 := by
      change (n.primeFactors.erase p).card ≤ 4
      rw [Finset.card_erase_of_mem hp]
      omega
    let ratio (q : ℕ) : ℚ := ((q : ℚ) + 1) / q
    have hnonneg (q : ℕ) : 0 ≤ ratio q := by
      dsimp [ratio]
      positivity
    have htail : (∏ q ∈ s, ratio q) ≤ ratio 5 ^ 4 := by
      calc
        _ ≤ ∏ _q ∈ s, ratio 5 :=
          Finset.prod_le_prod (fun q _ => hnonneg q)
            (fun q hq => cast_succ_div_le (by decide) (hq5 q hq))
        _ = ratio 5 ^ s.card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ (by norm_num [ratio]) hcard_s
    have hratio : (∏ q ∈ n.primeFactors, ratio q) < 3 := by
      calc
        _ = ratio p * (∏ q ∈ s, ratio q) := (Finset.mul_prod_erase _ _ hp).symm
        _ ≤ ratio 3 * ratio 5 ^ 4 :=
          mul_le_mul (cast_succ_div_le (by decide) hp3) htail
            (Finset.prod_nonneg (fun q _ => hnonneg q)) (by norm_num [ratio])
        _ < 3 := by norm_num [ratio]
    have hradCast : (∏ q ∈ n.primeFactors, (q : ℚ)) = (n : ℚ) := by
      simpa only [Nat.cast_prod] using congrArg (fun a : ℕ => (a : ℚ)) hrad
    have hpsiCast : (∏ q ∈ n.primeFactors, ((q : ℚ) + 1)) = (psi n : ℚ) := by
      exact_mod_cast hpsi.symm
    have hnCast : (0 : ℚ) < n := by exact_mod_cast hn0
    dsimp only [ratio] at hratio
    rw [Finset.prod_div_distrib, hradCast, hpsiCast, div_lt_iff₀ hnCast] at hratio
    exact_mod_cast hratio
  have hquot_lt : psi n / n < 3 :=
    (Nat.div_lt_iff_lt_mul hn0).2 (by simpa [Nat.mul_comm] using hupper)
  have hdecomp := Nat.mod_add_div (psi n) n
  rw [hmod] at hdecomp
  have hquot : psi n / n = 2 := by
    by_contra hq
    have hsmall : psi n / n ≤ 1 := by omega
    have hbound := Nat.mul_le_mul_left n hsmall
    rw [mul_one] at hbound
    omega
  rw [hquot, mul_comm n 2] at hdecomp
  omega
