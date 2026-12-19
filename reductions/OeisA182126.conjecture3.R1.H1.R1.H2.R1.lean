import OMAReductions.R_OeisA182126_conjecture3_R1_H1_R1

open Finset Real

namespace OMA.R_OeisA182126_conjecture3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 99989 ≤ x →
    let h := Nat.sqrt (x / 2)
    (8 : ℝ) / 5 * (h : ℝ) * Real.log (x : ℝ) <
      ∑ n ∈ Finset.Ioc x (x + h), ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n : ℝ) / d)) ^ 2

def H2 : Prop :=
  ∀ x : ℕ, 99989 ≤ x →
    let h := Nat.sqrt (x / 2)
    ∑ n ∈ Finset.Ioc x (x + h), ∑ d ∈ n.divisors,
        ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d) ≤
      (13 : ℝ) / 10 * (h : ℝ) * Real.log (x : ℝ)

section Proofs

private lemma nested_foldl_range {α : Type*} (f : α → ℕ → α) (b a : ℕ) (init : α) :
    (List.range a).foldl (fun st i => (List.range b).foldl (fun st2 j => f st2 (b * i + j)) st) init =
      (List.range (b * a)).foldl f init := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Nat.mul_succ, List.range_add, List.foldl_append, List.foldl_map]

private lemma not_nat_beq_eq_true {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]

set_option maxRecDepth 20000 in
private lemma odd_prime_iff_sp {x : ℕ} (hx1 : 317 ≤ x) (hx2 : x ≤ 100273) (hodd : x % 2 = 1) :
    let sp : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
      71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
      167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
      269, 271, 277, 281, 283, 293, 307, 311, 313]
    (sp.all (fun d => !Nat.beq (x % d) 0) = true) ↔ x.Prime := by
  intro sp
  have hsp_sieve :
      ((List.range 317).all (fun p =>
        Nat.ble p 2 || Nat.beq (p % 2) 0 ||
        ([3, 5, 7, 11, 13, 17] : List ℕ).any (fun q => (!Nat.beq p q) && Nat.beq (p % q) 0) ||
        sp.any (fun r => Nat.beq p r)) = true) := rfl
  have hsp_complete : ∀ p : ℕ, p ≤ 316 → p.Prime → p ≠ 2 → p ∈ sp := by
    intro p hp_le hp_pr hp_ne2
    have hmem : p ∈ List.range 317 := List.mem_range.mpr (by omega)
    have hp_check := List.all_eq_true.mp hsp_sieve p hmem
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true,
      not_nat_beq_eq_true] at hp_check
    rcases hp_check with (((h1 | h2) | ⟨q, hq_in, hq_ne, hq_mod⟩) | ⟨r, hr_in, rfl⟩)
    · have := hp_pr.two_le; omega
    · rcases hp_pr.eq_two_or_odd with rfl | h_odd <;> omega
    · have hq_gt1 : 1 < q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
        rcases hq_in with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rcases hp_pr.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hq_mod) with rfl | rfl <;> omega
    · exact hr_in
  have bounds : (sp.all (fun d => Nat.ble 2 d && Nat.ble d 316)) = true := rfl
  simp only [List.all_eq_true, not_nat_beq_eq_true]
  constructor
  · intro hall
    by_contra hnp
    have hm_sq : x.minFac * x.minFac ≤ x := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_pr : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_le : x.minFac ≤ 316 := by nlinarith
    have hm_ne2 : x.minFac ≠ 2 := by
      intro h2
      have hdvd : 2 ∣ x := h2 ▸ Nat.minFac_dvd x
      omega
    have hmem := hsp_complete x.minFac hm_le hm_pr hm_ne2
    exact hall x.minFac hmem (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
  · intro hpr d hd hmod
    have hb := List.all_eq_true.mp bounds d hd
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private lemma scan_100k_eval :
    let sp : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
      71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
      167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
      269, 271, 277, 281, 283, 293, 307, 311, 313]
    let step := fun (st : (ℕ × ℕ) × Bool) (j : ℕ) =>
      match st with
      | (_, false) => ((0, 0), false)
      | ((p, q), true) =>
        let x := 9975 + 2 * j
        if sp.all (fun d => !Nat.beq (x % d) 0) then
          if Nat.ble (((x - p) * (x - q)) + 1) x then ((q, x), true)
          else ((0, 0), false)
        else ((p, q), true)
    (List.range 150).foldl (fun st a =>
      (List.range 301).foldl (fun st2 b => step st2 (301 * a + b)) st)
      ((9967, 9973), true) = ((100267, 100271), true) := rfl

private lemma certified_consecutive_triples_100k :
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      9967 ≤ p → p < q → q < r → r ≤ 100273 →
      (∀ z, p < z → z < q → ¬ z.Prime) →
      (∀ z, q < z → z < r → ¬ z.Prime) →
      (r - p) * (r - q) < r := by
  let sp : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
    269, 271, 277, 281, 283, 293, 307, 311, 313]
  let step := fun (st : (ℕ × ℕ) × Bool) (j : ℕ) =>
    match st with
    | (_, false) => ((0, 0), false)
    | ((p, q), true) =>
      let x := 9975 + 2 * j
      if sp.all (fun d => !Nat.beq (x % d) 0) then
        if Nat.ble (((x - p) * (x - q)) + 1) x then ((q, x), true)
        else ((0, 0), false)
      else ((p, q), true)
  have hinv : ∀ n : ℕ, n ≤ 45150 →
      let st := (List.range n).foldl step ((9967, 9973), true)
      st.2 = true →
        st.1.1.Prime ∧ st.1.2.Prime ∧ 9967 ≤ st.1.1 ∧ st.1.1 < st.1.2 ∧
          st.1.2 ≤ 9973 + 2 * n ∧
        (∀ z, st.1.1 < z → z < st.1.2 → ¬ z.Prime) ∧
        (∀ z, st.1.2 < z → z ≤ 9973 + 2 * n → ¬ z.Prime) ∧
        (∀ p' q' r' : ℕ, p'.Prime → q'.Prime → r'.Prime →
          9967 ≤ p' → p' < q' → q' < r' → r' ≤ 9973 + 2 * n →
          (∀ z, p' < z → z < q' → ¬ z.Prime) →
          (∀ z, q' < z → z < r' → ¬ z.Prime) →
          (r' - p') * (r' - q') < r') := by
    intro n
    induction n with
    | zero =>
      intro _
      dsimp only [List.range_zero, List.foldl_nil]
      intro _
      have hp0 : Nat.Prime 9967 := by norm_num
      have hq0 : Nat.Prime 9973 := by norm_num
      have hgap0 : ∀ z, 9967 < z → z < 9973 → ¬ z.Prime := by
        intro z hz1 hz2
        interval_cases z <;> norm_num
      refine ⟨hp0, hq0, le_rfl, by omega, by omega, hgap0, fun z hz1 hz2 => by omega, ?_⟩
      intro p' q' r' _ hq' _ hp9 hpq hqr hr9 _ _
      by_cases hlt : p' < 9973
      · by_cases heq : p' = 9967
        · subst heq
          exact absurd hq' (hgap0 q' hpq (by omega))
        · exact absurd hq' (hgap0 q' (by omega) (by omega))
      · omega
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range n).foldl step ((9967, 9973), true)
      rcases st with ⟨⟨p₀, q₀⟩, ok₀⟩
      cases ok₀ with
      | false =>
        have hstep_f : step ((p₀, q₀), false) n = ((0, 0), false) := rfl
        dsimp only
        rw [hstep_f]
        intro hfalse
        contradiction
      | true =>
        have hih := ih (by omega) rfl
        dsimp only at hih
        obtain ⟨hp₀, hq₀, h9p₀, hpq₀, hq₀_hi, hgap_pq₀, hgap_q₀, htriples⟩ := hih
        set x := 9975 + 2 * n with hx_def
        have heven_pred : ¬ (x - 1).Prime := by
          intro hpr
          rcases hpr.eq_two_or_odd with h2 | hodd <;> omega
        have hprim_iff := odd_prime_iff_sp (x := x) (by omega) (by omega) (by omega)
        have hstep_t : step ((p₀, q₀), true) n =
            if (sp.all fun d => !(x % d).beq 0) = true then
              if ((x - p₀) * (x - q₀) + 1).ble x = true then ((q₀, x), true) else ((0, 0), false)
            else ((p₀, q₀), true) := rfl
        dsimp only
        rw [hstep_t]
        by_cases htest : (sp.all fun d => !(x % d).beq 0) = true
        · rw [if_pos htest]
          have hx_pr : x.Prime := hprim_iff.mp htest
          by_cases hineq : ((x - p₀) * (x - q₀) + 1).ble x = true
          · rw [if_pos hineq]
            dsimp only
            intro _
            have hlt_x : (x - p₀) * (x - q₀) < x := by
              have := Nat.ble_eq.mp hineq; omega
            refine ⟨hq₀, hx_pr, by omega, by omega, by omega, ?_, ?_, ?_⟩
            · intro z hz1 hz2
              by_cases hz_le : z ≤ 9973 + 2 * n
              · exact hgap_q₀ z hz1 hz_le
              · have : z = x - 1 := by omega
                subst this; exact heven_pred
            · intro z hz1 hz2; omega
            · intro p' q' r' hp' hq' hr' hp9 hpq' hqr' hr_hi hg1 hg2
              by_cases hr_lt : r' < x
              · have hr_le_prev : r' ≤ 9973 + 2 * n := by
                  by_cases heq : r' = x - 1
                  · subst heq; exact absurd hr' heven_pred
                  · omega
                exact htriples p' q' r' hp' hq' hr' hp9 hpq' hqr' hr_le_prev hg1 hg2
              · have hr_eq : r' = x := by omega
                subst hr_eq
                have hq'_le_prev : q' ≤ 9973 + 2 * n := by
                  by_cases heq : q' = x - 1
                  · subst heq; exact absurd hq' heven_pred
                  · omega
                have hq'_eq : q' = q₀ := by
                  rcases lt_trichotomy q' q₀ with hlt | rfl | hgt
                  · exact absurd hq₀ (hg2 q₀ hlt (by omega))
                  · rfl
                  · exact absurd hq' (hgap_q₀ q' hgt hq'_le_prev)
                subst hq'_eq
                have hp'_eq : p' = p₀ := by
                  rcases lt_trichotomy p' p₀ with hlt | rfl | hgt
                  · exact absurd hp₀ (hg1 p₀ hlt hpq₀)
                  · rfl
                  · exact absurd hp' (hgap_pq₀ p' hgt hpq')
                subst hp'_eq
                exact hlt_x
          · rw [if_neg hineq]
            dsimp only
            intro hfalse
            contradiction
        · rw [if_neg htest]
          dsimp only
          have hx_npr : ¬ x.Prime := fun hp => htest (hprim_iff.mpr hp)
          intro _
          refine ⟨hp₀, hq₀, h9p₀, hpq₀, by omega, hgap_pq₀, ?_, ?_⟩
          · intro z hz1 hz2
            by_cases hz_le : z ≤ 9973 + 2 * n
            · exact hgap_q₀ z hz1 hz_le
            · by_cases heq : z = x - 1
              · subst heq; exact heven_pred
              · have : z = x := by omega
                subst this; exact hx_npr
          · intro p' q' r' hp' hq' hr' hp9 hpq' hqr' hr_hi hg1 hg2
            have hr_le_prev : r' ≤ 9973 + 2 * n := by
              by_cases heq1 : r' = x
              · subst heq1; exact absurd hr' hx_npr
              · by_cases heq2 : r' = x - 1
                · subst heq2; exact absurd hr' heven_pred
                · omega
            exact htriples p' q' r' hp' hq' hr' hp9 hpq' hqr' hr_le_prev hg1 hg2
  have heval : ((List.range 45150).foldl step ((9967, 9973), true)).2 = true := by
    have h1 := nested_foldl_range step 301 150 ((9967, 9973), true)
    have h2 : 301 * 150 = 45150 := rfl
    rw [h2] at h1
    rw [← h1, scan_100k_eval]
  exact (hinv 45150 le_rfl heval).2.2.2.2.2.2.2

private lemma nth_prime_le_of_lt {k q : ℕ} (hq : q.Prime) (hlt : q < Nat.nth Nat.Prime (k + 1)) :
    q ≤ Nat.nth Nat.Prime k := by
  by_contra hgt
  push Not at hgt
  have hinf := Nat.infinite_setOfPred_prime
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.prime_nth_prime k)]
  have hle : k + 1 ≤ Nat.count Nat.Prime q := hc ▸ Nat.count_monotone _ hgt
  have h1 : Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
    Nat.nth_monotone hinf hle
  have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  omega

private lemma no_prime_between_nth (k z : ℕ) (h1 : Nat.nth Nat.Prime k < z)
    (h2 : z < Nat.nth Nat.Prime (k + 1)) : ¬ z.Prime := by
  intro hz
  have := nth_prime_le_of_lt hz h2
  omega

private lemma prime_gap_prod_lt_le_100000 :
    ∀ k : ℕ, 10000 < Nat.nth Nat.Prime (k + 2) → Nat.nth Nat.Prime (k + 2) ≤ 100000 →
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
        (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2) := by
  intro k hr_lo hr_hi
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := hmono (by omega)
  have hqr : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) := hmono (by omega)
  have hp9967 : Nat.Prime 9967 := by norm_num
  have hp9973 : Nat.Prime 9973 := by norm_num
  have hr_succ : 9973 < Nat.nth Nat.Prime ((k + 1) + 1) := by
    simpa [Nat.add_assoc] using (show 9973 < Nat.nth Nat.Prime (k + 2) by omega)
  have hq_ge : 9973 ≤ Nat.nth Nat.Prime (k + 1) := nth_prime_le_of_lt hp9973 hr_succ
  have hp_ge : 9967 ≤ Nat.nth Nat.Prime k := by
    by_cases hq_eq : Nat.nth Nat.Prime (k + 1) = 9973
    · exact nth_prime_le_of_lt hp9967 (by omega)
    · exact le_trans (by omega) (nth_prime_le_of_lt hp9973 (by omega))
  exact certified_consecutive_triples_100k
    (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) (Nat.nth Nat.Prime (k + 2))
    (Nat.prime_nth_prime k) (Nat.prime_nth_prime (k + 1)) (Nat.prime_nth_prime (k + 2))
    hp_ge hpq hqr (by omega)
    (no_prime_between_nth k)
    (fun z hz1 hz2 => no_prime_between_nth (k + 1) z hz1 (by simpa [Nat.add_assoc] using hz2))

private lemma nth_prime_ge_99989_of_gt_100000 {k : ℕ}
    (hr : 100000 < Nat.nth Nat.Prime (k + 2)) : 99989 ≤ Nat.nth Nat.Prime k := by
  have hp99989 : Nat.Prime 99989 := by norm_num
  have hp99991 : Nat.Prime 99991 := by norm_num
  have hr_succ : 99991 < Nat.nth Nat.Prime ((k + 1) + 1) := by
    simpa [Nat.add_assoc] using (show 99991 < Nat.nth Nat.Prime (k + 2) by omega)
  have hq_ge : 99991 ≤ Nat.nth Nat.Prime (k + 1) := nth_prime_le_of_lt hp99991 hr_succ
  by_cases hq_eq : Nat.nth Nat.Prime (k + 1) = 99991
  · exact nth_prime_le_of_lt hp99989 (by omega)
  · exact le_trans (by omega) (nth_prime_le_of_lt hp99991 (by omega))

/- ### 1. Selberg's 1949 Symmetry Formula (`Λ · log + Λ * Λ = μ * log²`) -/

private lemma selberg_symmetry {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n * Real.log n +
      ∑ d ∈ n.divisors,
        ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d) =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n : ℝ) / d)) ^ 2 := by
  let Λ : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
  let ζ : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let μ : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let L : ArithmeticFunction ℝ := ArithmeticFunction.log
  have hderiv : ∀ f g : ArithmeticFunction ℝ,
      (f * g).pmul L = f.pmul L * g + f * g.pmul L := by
    intro f g
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.add_apply,
        ArithmeticFunction.mul_apply, L, ArithmeticFunction.log_apply]
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hmul := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := fun h0 => hm (by rw [← hmul.1, h0, zero_mul])
      have hx2 : x.2 ≠ 0 := fun h0 => hm (by rw [← hmul.1, h0, mul_zero])
      have hlm : Real.log (m : ℝ) = Real.log x.1 + Real.log x.2 := by
        rw [← hmul.1, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      rw [hlm]
      ring
  have hζL : ζ.pmul L = L := by
    ext m
    rcases eq_or_ne m 0 with rfl | _
    · simp
    · simp [ζ, L]
  have hΛζ : Λ * ζ = L := ArithmeticFunction.vonMangoldt_mul_zeta
  have hζμ : ζ * μ = 1 := ArithmeticFunction.coe_zeta_mul_coe_moebius
  have hL2 : L.pmul L = (Λ.pmul L + Λ * Λ) * ζ := by
    calc L.pmul L = (Λ * ζ).pmul L := by rw [hΛζ]
      _ = Λ.pmul L * ζ + Λ * ζ.pmul L := hderiv Λ ζ
      _ = Λ.pmul L * ζ + Λ * (Λ * ζ) := by rw [hζL, ← hΛζ]
      _ = (Λ.pmul L + Λ * Λ) * ζ := by rw [add_mul, mul_assoc]
  have hsel : Λ.pmul L + Λ * Λ = μ * L.pmul L := by
    calc Λ.pmul L + Λ * Λ = (Λ.pmul L + Λ * Λ) * (ζ * μ) := by rw [hζμ, mul_one]
      _ = ((Λ.pmul L + Λ * Λ) * ζ) * μ := (mul_assoc _ _ _).symm
      _ = L.pmul L * μ := by rw [← hL2]
      _ = μ * L.pmul L := mul_comm _ _
  have hn_eval := congrArg (fun f : ArithmeticFunction ℝ => f n) hsel
  simp only [ArithmeticFunction.add_apply, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    L, ArithmeticFunction.log_apply, Λ, μ] at hn_eval
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b),
    Nat.sum_divisorsAntidiagonal (f := fun a b =>
      (ArithmeticFunction.moebius a : ℝ) * (Real.log b * Real.log b))] at hn_eval
  refine hn_eval.trans (sum_congr rfl fun d hd => ?_)
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
    positivity
  rw [Nat.cast_div hdvd hd0, sq]

/- ### 2. Unconditional Short-Interval Prime-Power Sieve -/

private lemma power_gap_short {x e p q : ℕ} (he : 1 ≤ e) (hpq : p < q)
    (hl : x < p ^ (e + 1)) (hu : q ^ (e + 1) ≤ x + Nat.sqrt (x / 2)) : False := by
  have hgap : p ^ (e + 1) + q ^ e ≤ q ^ (e + 1) := by
    calc p ^ (e + 1) + q ^ e = p ^ e * p + q ^ e := by rw [pow_succ]
      _ ≤ q ^ e * p + q ^ e :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.pow_le_pow_left hpq.le e)) _
      _ = q ^ e * (p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ q ^ e * q := Nat.mul_le_mul_left _ hpq
      _ = q ^ (e + 1) := (pow_succ _ _).symm
  have hstep : Nat.sqrt (x / 2) < q ^ e := Nat.sqrt_lt'.2 (calc
    x / 2 ≤ x := Nat.div_le_self _ _
    _ < p ^ (e + 1) := hl
    _ ≤ q ^ (e + 1) := Nat.pow_le_pow_left hpq.le _
    _ ≤ (q ^ e) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  omega

private lemma reciprocal_sum_le_log_short {M : ℕ} (hM : 1 ≤ M) :
    (∑ e ∈ Ico 1 M, (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) ≤ Real.log M := by
  calc _ ≤ ∑ e ∈ Ico 1 M, (Real.log ((e + 1 : ℕ) : ℝ) - Real.log (e : ℝ)) := by
        refine sum_le_sum fun e he => ?_
        have he₀ : (0 : ℝ) < e := by exact_mod_cast (mem_Ico.mp he).1
        have he₁ : (0 : ℝ) < (e : ℝ) + 1 := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos he₀ he₁)
        rw [Real.log_div he₀.ne' he₁.ne'] at h
        have heq : (e : ℝ) / ((e : ℝ) + 1) - 1 = -(1 / ((e : ℝ) + 1)) := by field_simp; ring
        push_cast
        rw [heq] at h
        linarith
    _ = _ := by
      rw [sum_Ico_sub (fun i : ℕ => Real.log (i : ℝ)) hM]
      simp

private lemma prime_power_short_interval_le {x : ℕ} (hx : 99989 ≤ x) :
    ∑ k ∈ (Ioc x (x + Nat.sqrt (x / 2))).filter (fun k => ¬ k.Prime),
        (ArithmeticFunction.vonMangoldt k : ℝ) ≤
      Real.log (2 * (x : ℝ)) * (1 + Real.log (Real.log (2 * (x : ℝ)))) := by
  classical
  let t := (Ioc x (x + Nat.sqrt (x / 2))).filter (fun k => ¬ k.Prime)
  let s := t.filter IsPrimePow
  let M := Nat.log 2 (2 * x)
  let L := Real.log (2 * (x : ℝ))
  have hM : 1 ≤ M := Nat.le_log_of_pow_le (by decide) (show 2 ^ 1 ≤ 2 * x by omega)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * x by omega))
  have hMlog : (M : ℝ) * Real.log 2 ≤ L := by
    have hpow : 2 ^ M ≤ 2 * x := Nat.pow_log_le_self 2 (by omega)
    have hpow' : (2 : ℝ) ^ M ≤ 2 * (x : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ M) hpow'
    simpa [L, Real.log_pow] using hlog
  have hMreal : (M : ℝ) ≤ 2 * L := by
    have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogM : Real.log (M : ℝ) ≤ 1 + Real.log L := by
    calc Real.log (M : ℝ) ≤ Real.log (2 * L) := Real.log_le_log hMpos hMreal
      _ = Real.log 2 + Real.log L := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + Real.log L := by linarith [Real.log_two_lt_d9]
  have hsupport : (∑ k ∈ t, ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ s, ArithmeticFunction.vonMangoldt k := by
    symm
    refine sum_subset (filter_subset _ _) fun k hk hks => ?_
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hp => hks (mem_filter.mpr ⟨hk, hp⟩)
  have hshort (k : ℕ) (hk : k ∈ s) : x < k ∧ k ≤ x + Nat.sqrt (x / 2) :=
    mem_Ioc.mp (mem_filter.mp (mem_filter.mp hk).1).1
  have hbig (k : ℕ) (hk : k ∈ s) : k ≤ 2 * x := by
    have hsqrt := Nat.sqrt_le_self (x / 2)
    have hkupper := (hshort k hk).2
    omega
  have hrepr (k : ℕ) (hk : k ∈ s) :
      ∃ e : ℕ, 1 ≤ e ∧ ∃ p, p.Prime ∧ p ^ (e + 1) = k := by
    obtain ⟨p, m, hp, hm, heq⟩ := (isPrimePow_nat_iff k).mp (mem_filter.mp hk).2
    have hnotPrime := (mem_filter.mp (mem_filter.mp hk).1).2
    have hm₁ : m ≠ 1 := by
      rintro rfl; rw [pow_one] at heq; exact hnotPrime (heq ▸ hp)
    exact ⟨m - 1, by omega, p, hp, by simpa only [show m - 1 + 1 = m by omega] using heq⟩
  choose! e he using hrepr
  have hinj : Set.InjOn e (↑s : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨hea, p, _, hp⟩ := he a ha
    obtain ⟨_, q, _, hq⟩ := he b hb
    rw [← hab] at hq
    have hpa := hshort a ha
    have hqb := hshort b hb
    rw [← hp] at hpa
    rw [← hq] at hqb
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact (power_gap_short hea hpq hpa.1 hqb.2).elim
    · exact hp.symm.trans hq
    · exact (power_gap_short hea hqp hqb.1 hpa.2).elim
  have himage : s.image e ⊆ Ico 1 M := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    obtain ⟨he₁, p, hp, hpk⟩ := he k hk
    refine mem_Ico.mpr ⟨he₁, Nat.lt_of_succ_le ?_⟩
    apply Nat.le_log_of_pow_le (by decide)
    calc 2 ^ (e k + 1) ≤ p ^ (e k + 1) := Nat.pow_le_pow_left hp.two_le _
      _ = k := hpk
      _ ≤ 2 * x := hbig k hk
  have hterm (k : ℕ) (hk : k ∈ s) :
      ArithmeticFunction.vonMangoldt k ≤ L / ((e k + 1 : ℕ) : ℝ) := by
    obtain ⟨_, p, hp, hpk⟩ := he k hk
    have hpow : p ^ (e k + 1) ≤ 2 * x := hpk.symm ▸ hbig k hk
    have hpow' : (p : ℝ) ^ (e k + 1) ≤ 2 * (x : ℝ) := by exact_mod_cast hpow
    have hweight : ArithmeticFunction.vonMangoldt k = Real.log (p : ℝ) := by
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hweight, le_div_iff₀ (by positivity)]
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) (e k + 1)) hpow'
    simpa [L, Real.log_pow, mul_comm] using hlog
  change (∑ k ∈ t, ArithmeticFunction.vonMangoldt k) ≤ L * (1 + Real.log L)
  rw [hsupport]
  calc _ ≤ ∑ k ∈ s, L / ((e k + 1 : ℕ) : ℝ) := sum_le_sum hterm
    _ = ∑ j ∈ s.image e, L / ((j + 1 : ℕ) : ℝ) :=
      (sum_image (f := fun j : ℕ => L / ((j + 1 : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Ico 1 M, L / ((j + 1 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg himage fun _ _ _ => div_nonneg hL (Nat.cast_nonneg _)
    _ = L * ∑ j ∈ Ico 1 M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      rw [mul_sum]; simp only [div_eq_mul_inv, one_mul]
    _ ≤ L * (1 + Real.log L) :=
      mul_le_mul_of_nonneg_left ((reciprocal_sum_le_log_short hM).trans hlogM) hL

/- ### 3. Quantitative Margin Inequality for `x ≥ 99989` -/

private lemma selberg_margin_gt_prime_powers {x : ℕ} (hx : 99989 ≤ x) :
    Real.log (2 * (x : ℝ)) ^ 2 * (1 + Real.log (Real.log (2 * (x : ℝ)))) <
      (3 : ℝ) / 10 * (Nat.sqrt (x / 2) : ℝ) * Real.log (x : ℝ) := by
  set y : ℝ := 2 * (x : ℝ)
  have hx_real : (99989 : ℝ) ≤ x := by exact_mod_cast hx
  have hy_lo : (199978 : ℝ) ≤ y := by dsimp [y]; linarith
  have hy_nn : 0 ≤ y := by linarith
  set w := √(√(√y))
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hw2 : w ^ 2 = √(√y) := sq_sqrt (sqrt_nonneg _)
  have hw4 : w ^ 4 = √y := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (√(√y)) ^ 2 := by rw [hw2]
      _ = √y := sq_sqrt (sqrt_nonneg _)
  have hw8 : w ^ 8 = y := by
    calc w ^ 8 = (w ^ 4) ^ 2 := by ring
      _ = (√y) ^ 2 := by rw [hw4]
      _ = y := sq_sqrt hy_nn
  have hw_ge : (9 : ℝ) / 2 ≤ w := by
    by_contra hlt
    push Not at hlt
    have h8 : w ^ 8 < ((9 : ℝ) / 2) ^ 8 := pow_lt_pow_left₀ hlt hw_pos.le (by omega)
    rw [hw8] at h8
    norm_num at h8
    linarith
  have hlog_y_eq : Real.log y = 8 * Real.log w := by
    rw [← hw8, Real.log_pow]; norm_num
  have hlog_w_le : Real.log w ≤ (34 : ℝ) / 100 * w := by
    have h4 : Real.log w = Real.log 4 + Real.log (w / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    have hsub := Real.log_le_sub_one_of_pos (show 0 < w / 4 by positivity)
    have hl4 : Real.log 4 < (7 : ℝ) / 5 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    linarith
  have hlog_y_le : Real.log y ≤ (272 : ℝ) / 100 * w := by linarith
  have hlog_w_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlog_y_pos : 0 < Real.log y := by linarith
  have h1_ll : 1 + Real.log (Real.log y) ≤ (95 : ℝ) / 100 * w := by
    have hle1 : Real.log (Real.log y) ≤ Real.log ((272 : ℝ) / 100 * w) :=
      Real.log_le_log hlog_y_pos hlog_y_le
    have hle2 : Real.log ((272 : ℝ) / 100 * w) = Real.log ((272 : ℝ) / 100) + Real.log w :=
      Real.log_mul (by norm_num) hw_pos.ne'
    have h272 : Real.log ((272 : ℝ) / 100) ≤ (172 : ℝ) / 100 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 272 / 100 by norm_num)]
    linarith
  have hlhs : Real.log y ^ 2 * (1 + Real.log (Real.log y)) ≤ (705 : ℝ) / 100 * w ^ 3 := by
    have hsq : Real.log y ^ 2 ≤ ((272 : ℝ) / 100 * w) ^ 2 :=
      pow_le_pow_left₀ hlog_y_pos.le hlog_y_le 2
    have h1_nn : 0 ≤ 1 + Real.log (Real.log y) := by
      have h3 : (1 : ℝ) ≤ Real.log y := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ w by linarith)
        have : (1 : ℝ) ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
        linarith
      linarith [Real.log_nonneg h3]
    have hprod : Real.log y ^ 2 * (1 + Real.log (Real.log y)) ≤
        ((272 : ℝ) / 100 * w) ^ 2 * ((95 : ℝ) / 100 * w) :=
      mul_le_mul hsq h1_ll h1_nn (by positivity)
    have hpos3 : 0 ≤ w ^ 3 := by positivity
    linarith
  have hh_sq : ((Nat.sqrt (x / 2) + 1 : ℕ) : ℝ) ^ 2 > ((x / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_sqrt' (x / 2)
  have hx_div2 : (x : ℝ) / 2 - 1 ≤ ((x / 2 : ℕ) : ℝ) := by
    have hd : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
    have hm : x % 2 ≤ 1 := by omega
    have hcast : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) + ((x % 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast hd
    have hrem : ((x % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
    linarith
  have hh_ge : (1 : ℝ) / 2 * w ^ 4 - 2 ≤ (Nat.sqrt (x / 2) : ℝ) := by
    have htarget : ((1 : ℝ) / 2 * w ^ 4 - 1) ^ 2 ≤ ((Nat.sqrt (x / 2) + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((1 : ℝ) / 2 * w ^ 4) ^ 2 = (x : ℝ) / 2 := by
        calc ((1 : ℝ) / 2 * w ^ 4) ^ 2 = (1 : ℝ) / 4 * w ^ 8 := by ring
          _ = (1 : ℝ) / 4 * y := by rw [hw8]
          _ = (x : ℝ) / 2 := by dsimp [y]; ring
      have hw4_ge : (81 : ℝ) ≤ w ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 2) hw_ge 4
        linarith
      nlinarith
    have hnonneg : 0 ≤ ((Nat.sqrt (x / 2) + 1 : ℕ) : ℝ) := by positivity
    have hle := le_of_sq_le_sq htarget hnonneg
    push_cast at hle
    linarith
  have hlog_x_ge : (11 : ℝ) ≤ Real.log (x : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he3 : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
    have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ 11 < ((272 : ℝ) / 100) ^ 11 :=
      pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by omega)
    have hnum : ((272 : ℝ) / 100) ^ 11 < (99989 : ℝ) := by norm_num
    linarith
  have hw3_pos : 0 < w ^ 3 := by positivity
  have hw4_ge_w3 : (9 : ℝ) / 2 * w ^ 3 ≤ w ^ 4 := by
    calc (9 : ℝ) / 2 * w ^ 3 ≤ w * w ^ 3 := mul_le_mul_of_nonneg_right hw_ge hw3_pos.le
      _ = w ^ 4 := by ring
  have hw3_ge : (729 : ℝ) / 8 ≤ w ^ 3 := by
    calc (729 : ℝ) / 8 = ((9 : ℝ) / 2) ^ 3 := by norm_num
      _ ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw_ge 3
  have hh_pos : (0 : ℝ) < (Nat.sqrt (x / 2) : ℝ) := by linarith
  have hrhs_ge : (3 : ℝ) / 10 * ((1 : ℝ) / 2 * w ^ 4 - 2) * 11 ≤
      (3 : ℝ) / 10 * (Nat.sqrt (x / 2) : ℝ) * Real.log (x : ℝ) := by
    calc (3 : ℝ) / 10 * ((1 : ℝ) / 2 * w ^ 4 - 2) * 11
        ≤ (3 : ℝ) / 10 * (Nat.sqrt (x / 2) : ℝ) * 11 := by nlinarith
      _ ≤ (3 : ℝ) / 10 * (Nat.sqrt (x / 2) : ℝ) * Real.log (x : ℝ) := by nlinarith
  linarith

/- ### 4. Short-Interval Prime Existence & Two-Gap Product Bridge -/

private lemma exists_prime_short_of_selberg
    (h1 : ∀ x : ℕ, 99989 ≤ x →
      let h := Nat.sqrt (x / 2)
      (8 : ℝ) / 5 * (h : ℝ) * Real.log (x : ℝ) <
        ∑ n ∈ Ioc x (x + h), ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n : ℝ) / d)) ^ 2)
    (h2 : ∀ x : ℕ, 99989 ≤ x →
      let h := Nat.sqrt (x / 2)
      ∑ n ∈ Ioc x (x + h), ∑ d ∈ n.divisors,
          ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d) ≤
        (13 : ℝ) / 10 * (h : ℝ) * Real.log (x : ℝ))
    {x : ℕ} (hx : 99989 ≤ x) :
    ∃ p ∈ Ioc x (x + Nat.sqrt (x / 2)), p.Prime := by
  set h := Nat.sqrt (x / 2)
  have hsel_sum :
      ∑ n ∈ Ioc x (x + h), ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) +
        ∑ n ∈ Ioc x (x + h), ∑ d ∈ n.divisors,
          ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d) =
      ∑ n ∈ Ioc x (x + h), ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n : ℝ) / d)) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n hn => selberg_symmetry (by have := (mem_Ioc.mp hn).1; omega)
  have hdiff : (3 : ℝ) / 10 * (h : ℝ) * Real.log (x : ℝ) <
      ∑ n ∈ Ioc x (x + h), ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) := by
    have := h1 x hx
    have := h2 x hx
    linarith
  have hlog2x_pos : 0 < Real.log (2 * (x : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * x))
  have hupper_log : ∑ n ∈ Ioc x (x + h), ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) ≤
      Real.log (2 * (x : ℝ)) * ∑ n ∈ Ioc x (x + h), ArithmeticFunction.vonMangoldt n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    have hsqrt : h ≤ x := (Nat.sqrt_le_self (x / 2)).trans (Nat.div_le_self x 2)
    have hn_le : (n : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show n ≤ 2 * x by omega)
    have hln : Real.log (n : ℝ) ≤ Real.log (2 * (x : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hln ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_gt : Real.log (2 * (x : ℝ)) * (1 + Real.log (Real.log (2 * (x : ℝ)))) <
      ∑ n ∈ Ioc x (x + h), ArithmeticFunction.vonMangoldt n := by
    have hm := selberg_margin_gt_prime_powers hx
    nlinarith [prime_power_short_interval_le hx]
  have hpp := prime_power_short_interval_le hx
  by_contra hno
  push Not at hno
  have hfilt : (Ioc x (x + h)).filter (fun k => ¬ k.Prime) = Ioc x (x + h) :=
    filter_eq_self.mpr hno
  rw [hfilt] at hpp
  linarith

private lemma nth_succ_le_of_prime_short (k q : ℕ) (hq : q.Prime) (hlt : Nat.nth Nat.Prime k < q) :
    Nat.nth Nat.Prime (k + 1) ≤ q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.prime_nth_prime k)]
  have hle : k + 1 ≤ Nat.count Nat.Prime q := hc ▸ Nat.count_monotone _ hlt
  calc Nat.nth Nat.Prime (k + 1)
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := Nat.nth_monotone hinf hle
    _ = q := Nat.nth_count hq

private lemma gap_prod_lt_of_sq_bounds_short {g1 g2 r : ℕ}
    (h1 : 2 * g1 ^ 2 < r) (h2 : 2 * g2 ^ 2 < r) :
    (g1 + g2) * g2 < r := by
  have hcross : 2 * g1 * g2 < r := by
    by_contra hge
    have hr : r ≤ 2 * g1 * g2 := Nat.le_of_not_gt hge
    have hsq1 : r * r ≤ (2 * g1 * g2) * (2 * g1 * g2) := Nat.mul_le_mul hr hr
    have hsq2 : (2 * g1 * g2) * (2 * g1 * g2) = (2 * g1 ^ 2) * (2 * g2 ^ 2) := by ring
    have hsq3 : (2 * g1 ^ 2) * (2 * g2 ^ 2) < r * r := Nat.mul_lt_mul'' h1 h2
    omega
  have h2sum : 2 * ((g1 + g2) * g2) = 2 * g1 * g2 + 2 * g2 ^ 2 := by ring
  omega

private lemma prime_gap_prod_lt_gt_100000
    (h1 : ∀ x : ℕ, 99989 ≤ x →
      let h := Nat.sqrt (x / 2)
      (8 : ℝ) / 5 * (h : ℝ) * Real.log (x : ℝ) <
        ∑ n ∈ Ioc x (x + h), ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n : ℝ) / d)) ^ 2)
    (h2 : ∀ x : ℕ, 99989 ≤ x →
      let h := Nat.sqrt (x / 2)
      ∑ n ∈ Ioc x (x + h), ∑ d ∈ n.divisors,
          ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (n / d) ≤
        (13 : ℝ) / 10 * (h : ℝ) * Real.log (x : ℝ))
    {k : ℕ} (hp_ge : 99989 ≤ Nat.nth Nat.Prime k) :
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := hmono (by omega)
  have hqr : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) := hmono (by omega)
  have hq_ge : 99989 ≤ Nat.nth Nat.Prime (k + 1) := hp_ge.trans hpq.le
  obtain ⟨m1, hm1_mem, hm1_pr⟩ := exists_prime_short_of_selberg h1 h2 hp_ge
  obtain ⟨m2, hm2_mem, hm2_pr⟩ := exists_prime_short_of_selberg h1 h2 hq_ge
  rw [mem_Ioc] at hm1_mem hm2_mem
  have hq_le := nth_succ_le_of_prime_short k m1 hm1_pr hm1_mem.1
  have hr_le := nth_succ_le_of_prime_short (k + 1) m2 hm2_pr hm2_mem.1
  set p := Nat.nth Nat.Prime k
  set q := Nat.nth Nat.Prime (k + 1)
  set r := Nat.nth Nat.Prime (k + 2)
  have hg1 : q - p ≤ Nat.sqrt (p / 2) := by omega
  have hg2 : r - q ≤ Nat.sqrt (q / 2) := by omega
  have hsq1 : (q - p) ^ 2 ≤ p / 2 := (Nat.pow_le_pow_left hg1 2).trans (Nat.sqrt_le' (p / 2))
  have hsq2 : (r - q) ^ 2 ≤ q / 2 := (Nat.pow_le_pow_left hg2 2).trans (Nat.sqrt_le' (q / 2))
  have hlt := gap_prod_lt_of_sq_bounds_short (r := r) (by omega : 2 * (q - p) ^ 2 < r)
    (by omega : 2 * (r - q) ^ 2 < r)
  rwa [show (q - p) + (r - q) = r - p by omega] at hlt

end Proofs

theorem main : H1 → H2 → OMA.R_OeisA182126_conjecture3_R1_H1_R1.H2 := by
  intro h1 h2 k _ hr_lo
  by_cases hr_le : Nat.nth Nat.Prime (k + 2) ≤ 100000
  · exact prime_gap_prod_lt_le_100000 k hr_lo hr_le
  · exact prime_gap_prod_lt_gt_100000 h1 h2 (nth_prime_ge_99989_of_gt_100000 (by omega))

end OMA.R_OeisA182126_conjecture3_R1_H1_R1_H2_R1
