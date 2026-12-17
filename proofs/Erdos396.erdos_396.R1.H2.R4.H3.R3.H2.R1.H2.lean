import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R1.H2.R4.H3.R3.H2.R1.H2
-- Credit: @longvvy
-/

open Finset
open scoped Classical

private def digitCarries (p s y : ℕ) : ℕ :=
  ((Finset.range s).filter (fun i => p ≤ 2 * ((y / p ^ i) % p))).card

private lemma digitCarries_le (p s y : ℕ) : digitCarries p s y ≤ s := by
  unfold digitCarries
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma digitCarries_succ {p s d y : ℕ} (hp : p.Prime) (hd : d < p) (hy : y < p ^ s) :
    digitCarries p (s + 1) (d * p ^ s + y) =
      digitCarries p s y + (if p ≤ 2 * d then 1 else 0) := by
  unfold digitCarries
  have htop : (d * p ^ s + y) / p ^ s % p = d := by
    have hps : 0 < p ^ s := pow_pos hp.pos s
    rw [add_comm, Nat.add_mul_div_right y d hps, Nat.div_eq_of_lt hy, zero_add]
    exact Nat.mod_eq_of_lt hd
  have hlt : ∀ i ∈ Finset.range s,
      ((d * p ^ s + y) / p ^ i % p) = ((y / p ^ i) % p) := by
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    have hps_eq : p ^ s = p ^ (s - i) * p ^ i := by
      rw [← pow_add, show s - i + i = s by omega]
    have hdiv : (d * p ^ s + y) / p ^ i = d * p ^ (s - i) + y / p ^ i := by
      rw [hps_eq, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ hpi, add_comm]
    have hp_dvd : p ∣ d * p ^ (s - i) := by
      refine dvd_mul_of_dvd_right ?_ d
      exact dvd_pow_self p (by omega)
    rw [hdiv]
    obtain ⟨t, ht⟩ := hp_dvd
    rw [ht, Nat.mul_add_mod]
  have hfilt : (Finset.range s).filter (fun i => p ≤ 2 * ((d * p ^ s + y) / p ^ i % p)) =
      (Finset.range s).filter (fun i => p ≤ 2 * (y / p ^ i % p)) := by
    refine Finset.filter_congr fun i hi => ?_
    rw [hlt i hi]
  rw [Finset.range_add_one, Finset.filter_insert, htop]
  split_ifs with hcond
  · have hns : s ∉ (Finset.range s).filter (fun i => p ≤ 2 * ((d * p ^ s + y) / p ^ i % p)) := by
      simp
    rw [Finset.card_insert_of_notMem hns, hfilt]
  · simp [hfilt]

private lemma weight_sum_bound {p : ℕ} (hp : p.Prime) (s : ℕ) :
    3 ^ s * (∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) ≤ (7 * p) ^ s := by
  induction s with
  | zero => simp [digitCarries]
  | succ s ih =>
    have hsplit :
        ∑ y ∈ Finset.range (p ^ (s + 1)), 3 ^ (s + 1 - digitCarries p (s + 1) y) =
          ∑ x ∈ Finset.range p ×ˢ Finset.range (p ^ s),
            3 ^ (s + 1 - digitCarries p (s + 1) (x.1 * p ^ s + x.2)) := by
      refine (Finset.sum_bij (fun x _ => x.1 * p ^ s + x.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨d, y⟩ hx
        simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        rw [pow_succ']
        nlinarith
      · intro ⟨d₁, y₁⟩ hx₁ ⟨d₂, y₂⟩ hx₂ heq
        simp only [Finset.mem_product, Finset.mem_range] at hx₁ hx₂
        have hps : 0 < p ^ s := pow_pos hp.pos s
        have h1 : (d₁ * p ^ s + y₁) / p ^ s = d₁ := by
          rw [add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hx₁.2, zero_add]
        have h2 : (d₂ * p ^ s + y₂) / p ^ s = d₂ := by
          rw [add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hx₂.2, zero_add]
        have hd : d₁ = d₂ := by rw [← h1, ← h2, heq]
        subst hd
        have hy : y₁ = y₂ := Nat.add_left_cancel heq
        exact Prod.ext rfl hy
      · intro y hy
        have hy' : y < p * p ^ s := by simpa [pow_succ'] using Finset.mem_range.mp hy
        have hps : 0 < p ^ s := pow_pos hp.pos s
        refine ⟨(y / p ^ s, y % p ^ s), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
        · exact Finset.mem_range.mpr (Nat.mod_lt y hps)
        · dsimp
          rw [mul_comm, Nat.div_add_mod]
      · intro _ _
        rfl
    have hfactor :
        ∑ x ∈ Finset.range p ×ˢ Finset.range (p ^ s),
            3 ^ (s + 1 - digitCarries p (s + 1) (x.1 * p ^ s + x.2)) =
          (∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3)) *
            ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hd' := Finset.mem_range.mp hd
      have hy' := Finset.mem_range.mp hy
      have hle := digitCarries_le p s y
      rw [digitCarries_succ hp hd' hy']
      split_ifs with hc
      · have : s + 1 - (digitCarries p s y + 1) = s - digitCarries p s y := by omega
        rw [this, one_mul]
      · have : s + 1 - (digitCarries p s y + 0) = (s - digitCarries p s y) + 1 := by omega
        rw [this, pow_succ']
    have hcoeff : 3 * (∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3)) ≤ 7 * p := by
      let A := ((Finset.range p).filter (fun d => ¬ p ≤ 2 * d)).card
      let B := ((Finset.range p).filter (fun d => p ≤ 2 * d)).card
      have hAB : B + A = p := by
        simpa [A, B, Finset.card_range] using
          (Finset.range p).card_filter_add_card_filter_not (fun d => p ≤ 2 * d)
      have hsum_AB : ∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3) = B + 3 * A := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          mul_one, mul_comm A 3]
      rw [hsum_AB]
      rcases eq_or_ne p 2 with rfl | hp2
      · decide
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hA : A ≤ (p + 1) / 2 := by
          have hsub : (Finset.range p).filter (fun d => ¬ p ≤ 2 * d) ⊆ Finset.range ((p + 1) / 2) := by
            intro d hd
            have := (Finset.mem_filter.mp hd).2
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
    calc
      3 ^ (s + 1) * (∑ y ∈ Finset.range (p ^ (s + 1)), 3 ^ (s + 1 - digitCarries p (s + 1) y))
          = (3 * (∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3))) *
              (3 ^ s * ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) := by
            rw [hsplit, hfactor, pow_succ']
            ring
      _ ≤ (7 * p) * (7 * p) ^ s := Nat.mul_le_mul hcoeff ih
      _ = (7 * p) ^ (s + 1) := (pow_succ' (7 * p) s).symm

private lemma digitCarries_filter_card {p s r : ℕ} (hp : p.Prime) (hrs : r ≤ s) :
    ((Finset.range (p ^ s)).filter (fun y => digitCarries p s y < r)).card * 9 ^ s ≤
      3 ^ r * 7 ^ s * p ^ s := by
  let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y < r)
  have hG : G.card * 3 ^ (s - r) ≤ ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) := by
    calc
      G.card * 3 ^ (s - r) = ∑ _ ∈ G, 3 ^ (s - r) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ G, 3 ^ (s - digitCarries p s y) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyr : digitCarries p s y < r := (Finset.mem_filter.mp hy).2
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h1 : G.card * 3 ^ (s - r) * 3 ^ s ≤ (7 * p) ^ s := by
    calc
      G.card * 3 ^ (s - r) * 3 ^ s
          = 3 ^ s * (G.card * 3 ^ (s - r)) := by ring
      _ ≤ 3 ^ s * (∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) :=
          Nat.mul_le_mul_left _ hG
      _ ≤ (7 * p) ^ s := weight_sum_bound hp s
  have h2 : G.card * 9 ^ s = 3 ^ r * (G.card * 3 ^ (s - r) * 3 ^ s) := by
    have hpow : 3 ^ r * 3 ^ (s - r) = 3 ^ s := by
      rw [← pow_add, show r + (s - r) = s by omega]
    calc
      G.card * 9 ^ s = G.card * (3 ^ s * 3 ^ s) := by
        rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]
      _ = G.card * ((3 ^ r * 3 ^ (s - r)) * 3 ^ s) := by rw [hpow]
      _ = 3 ^ r * (G.card * 3 ^ (s - r) * 3 ^ s) := by ring
  calc
    G.card * 9 ^ s = 3 ^ r * (G.card * 3 ^ (s - r) * 3 ^ s) := h2
    _ ≤ 3 ^ r * (7 * p) ^ s := Nat.mul_le_mul_left _ h1
    _ = 3 ^ r * 7 ^ s * p ^ s := by rw [mul_pow]; ring

private lemma carry_at_digit {m p t : ℕ} (_hp : p.Prime)
    (ht : p ≤ 2 * ((m / p ^ t) % p)) :
    p ^ (t + 1) ≤ 2 * (m % p ^ (t + 1)) := by
  have hdecomp : m % p ^ (t + 1) = (m / p ^ t % p) * p ^ t + m % p ^ t := by
    rw [pow_succ', mul_comm, Nat.mod_mul, add_comm, mul_comm]
  calc
    p ^ (t + 1) = p * p ^ t := pow_succ' p t
    _ ≤ 2 * (m / p ^ t % p) * p ^ t := Nat.mul_le_mul_right (p ^ t) ht
    _ = 2 * ((m / p ^ t % p) * p ^ t) := by ring
    _ ≤ 2 * ((m / p ^ t % p) * p ^ t + m % p ^ t) := by
        rw [mul_add]; exact Nat.le_add_right _ _
    _ = 2 * (m % p ^ (t + 1)) := by rw [hdecomp]

private lemma mul_seven_pow_le_nine_pow (M A : ℕ) :
    M * 7 ^ (4 * M + A) ≤ 9 ^ (4 * M + A) := by
  have h4 : (2 * 7 ^ 4) ^ M ≤ (9 ^ 4) ^ M :=
    Nat.pow_le_pow_left (by norm_num) M
  have h2M : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
  have h1 : M * 7 ^ (4 * M) ≤ 9 ^ (4 * M) := by
    calc
      M * 7 ^ (4 * M) ≤ 2 ^ M * (7 ^ 4) ^ M := by
        rw [pow_mul]; exact Nat.mul_le_mul_right _ h2M
      _ = (2 * 7 ^ 4) ^ M := (mul_pow 2 (7 ^ 4) M).symm
      _ ≤ (9 ^ 4) ^ M := h4
      _ = 9 ^ (4 * M) := (pow_mul 9 4 M).symm
  have h79 : 7 ^ A ≤ 9 ^ A := Nat.pow_le_pow_left (by norm_num) A
  calc
    M * 7 ^ (4 * M + A) = (M * 7 ^ (4 * M)) * 7 ^ A := by rw [pow_add]; ring
    _ ≤ 9 ^ (4 * M) * 9 ^ A := Nat.mul_le_mul h1 h79
    _ = 9 ^ (4 * M + A) := (pow_add 9 (4 * M) A).symm

private lemma sum_Ioc_inv_sq_le {D : ℕ} (hD : 1 ≤ D) (K : ℕ) :
    ∑ q ∈ Finset.Ioc D K, ((1 : ℚ) / (q : ℚ) ^ 2) ≤
      (1 : ℚ) / (D : ℚ) - (1 : ℚ) / ((max D K : ℕ) : ℚ) := by
  induction K with
  | zero =>
    have hD0 : max D 0 = D := Nat.max_eq_left (Nat.zero_le D)
    rw [hD0]
    simp
  | succ K ih =>
    by_cases hKD : K + 1 ≤ D
    · have hempty : Finset.Ioc D (K + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have := Finset.mem_Ioc.mp hq
        omega
      have hmax : max D (K + 1) = D := Nat.max_eq_left hKD
      simp [hempty, hmax]
    · have hDK : D ≤ K := by omega
      have hmaxK : max D K = K := Nat.max_eq_right hDK
      have hmaxK1 : max D (K + 1) = K + 1 := Nat.max_eq_right (by omega)
      have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
      have hK1_pos : (0 : ℚ) < ((K + 1 : ℕ) : ℚ) := by positivity
      have hins : Finset.Ioc D (K + 1) = insert (K + 1) (Finset.Ioc D K) := by
        ext q
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : K + 1 ∉ Finset.Ioc D K := by simp
      rw [hins, Finset.sum_insert hnot, hmaxK1]
      rw [hmaxK] at ih
      have hstep : (1 : ℚ) / ((K + 1 : ℕ) : ℚ) ^ 2 ≤
          (1 : ℚ) / (K : ℚ) - (1 : ℚ) / ((K + 1 : ℕ) : ℚ) := by
        push_cast
        rw [div_sub_div _ _ hK_pos.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

private lemma coprime_mod_inj {K q i a₁ a₂ : ℕ} (hq : 0 < q) (hcop : Nat.Coprime K q)
    (h1 : K * a₁ ≥ i) (h2 : K * a₂ ≥ i)
    (hmod : (K * a₁ - i) % q = (K * a₂ - i) % q) (hdiv : a₁ / q = a₂ / q) :
    a₁ = a₂ := by
  wlog hle : a₂ ≤ a₁ with H
  · exact (H hq hcop h2 h1 hmod.symm hdiv.symm (Nat.le_of_not_ge hle)).symm
  have hsub_le : K * a₂ - i ≤ K * a₁ - i := Nat.sub_le_sub_right (Nat.mul_le_mul_left K hle) i
  have hsub_eq : (K * a₁ - i) - (K * a₂ - i) = K * (a₁ - a₂) := by
    have hKa : K * a₂ ≤ K * a₁ := Nat.mul_le_mul_left K hle
    have hmul : K * a₁ = K * a₂ + K * (a₁ - a₂) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
    omega
  have hdvd_sub : q ∣ K * (a₁ - a₂) := by
    rw [← hsub_eq]
    have hA := Nat.div_add_mod (K * a₁ - i) q
    have hB := Nat.div_add_mod (K * a₂ - i) q
    have hdiv_le : (K * a₂ - i) / q ≤ (K * a₁ - i) / q := Nat.div_le_div_right hsub_le
    refine ⟨(K * a₁ - i) / q - (K * a₂ - i) / q, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdvd_a : q ∣ a₁ - a₂ := hcop.symm.dvd_of_dvd_mul_left hdvd_sub
  have ha_lt : a₁ - a₂ < q := by
    have ha1 := Nat.div_add_mod a₁ q
    have ha2 := Nat.div_add_mod a₂ q
    have hm1 := Nat.mod_lt a₁ hq
    have hm2 := Nat.mod_lt a₂ hq
    rw [hdiv] at ha1
    omega
  have ha_zero : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a ha_lt
  omega

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3_H2_R1.H2 := by
  classical
  intro L D hL hD
  set K := (2 * L).factorial
  have hK_ge : 2 * L ≤ K := Nat.self_le_factorial (2 * L)
  have hK_pos : 0 < K := Nat.factorial_pos (2 * L)
  set D0 := 12 * D * L
  have hD0_pos : 1 ≤ D0 := by
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hD) (by omega)
  have h2L_lt_D0 : 2 * L < D0 := by
    have h1 : 12 * L ≤ 12 * D * L := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right 12 hD)
    omega
  set R := 12 * D * L * (D0 + 1) + 2
  have hR2 : 2 ≤ R := by omega
  set M := 12 * (D0 + 1) * D * L * 3 ^ R
  set s := 4 * M + R
  refine ⟨12 * D * (D0 ^ s + 1) + (12 * D * L) ^ 2 * K + 1, fun X hX => ?_⟩
  have hDs_le_X : D0 ^ s ≤ X := by
    have hmul : D0 ^ s ≤ 12 * D * (D0 ^ s + 1) := by
      have : D0 ^ s ≤ D0 ^ s + 1 := Nat.le_succ _
      exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have hL_le_Ds : L ≤ D0 ^ s := by
    have h1 : L ≤ D0 := by omega
    exact h1.trans (Nat.le_self_pow (by omega : s ≠ 0) D0)
  let Bad := (Finset.range X).filter fun a =>
    ∃ i ∈ Finset.Icc 1 L, ∃ p ∈ (K * a - i).primeFactors,
      2 * L < p ∧ 2 ≤ (K * a - i).factorization p ∧
      (K * a - i).centralBinom.factorization p < (K * a - i).factorization p
  change D * Bad.card ≤ X
  have hBad_a_pos : ∀ a ∈ Bad, 1 ≤ a := by
    intro a ha
    by_contra! ha0
    have haz : a = 0 := by omega
    subst haz
    obtain ⟨i, hi, p, hp, _⟩ := (Finset.mem_filter.mp ha).2
    simp at hp
  let S1a := (Finset.Ico 1 X).filter fun a =>
    ∃ i ∈ Finset.Icc 1 L, ∃ p : ℕ, p.Prime ∧ D0 < p ∧ p ^ 2 ≤ X ∧ p ^ 2 ∣ K * a - i
  let S1b := (Finset.Ico 1 X).filter fun a =>
    ∃ i ∈ Finset.Icc 1 L, ∃ p : ℕ, p.Prime ∧ D0 < p ∧ X < p ^ 2 ∧ p ^ 2 ∣ K * a - i
  let S2 := (Finset.Ico 1 X).filter fun a =>
    ∃ i ∈ Finset.Icc 1 L, ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p ≤ D0 ∧ p ^ R ∣ K * a - i
  let S3 := (Finset.Ico 1 X).filter fun a =>
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p ≤ D0 ∧
      (K * a - i).centralBinom.factorization p < R
  have hBad_sub : Bad ⊆ S1a ∪ S1b ∪ S2 ∪ S3 := by
    intro a ha
    have ha_pos : 1 ≤ a := hBad_a_pos a ha
    have haX : a < X := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have haIco : a ∈ Finset.Ico 1 X := Finset.mem_Ico.mpr ⟨ha_pos, haX⟩
    obtain ⟨i, hi, p, hpMem, hpL, h2, hlt⟩ := (Finset.mem_filter.mp ha).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hKa_pos : K * a - i ≠ 0 := by
      have hiL := (Finset.mem_Icc.mp hi).2
      have hKa : 2 * L ≤ K * a := hK_ge.trans (Nat.le_mul_of_pos_right K ha_pos)
      omega
    have hpow_dvd : ∀ e : ℕ, e ≤ (K * a - i).factorization p → p ^ e ∣ K * a - i :=
      fun e he => (hp.pow_dvd_iff_le_factorization hKa_pos).mpr he
    by_cases hDp : D0 < p
    · by_cases hp2X : p ^ 2 ≤ X
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨haIco, i, hi, p, hp, hDp, hp2X, hpow_dvd 2 h2⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨haIco, i, hi, p, hp, hDp, by omega, hpow_dvd 2 h2⟩)))
    · have hpD : p ≤ D0 := Nat.le_of_not_lt hDp
      by_cases hR : R ≤ (K * a - i).factorization p
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨haIco, i, hi, p, hp, hpL, hpD, hpow_dvd R hR⟩))
      · refine Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨haIco, i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
            p, hp, hpL, hpD, ?_⟩)
        omega
  have hcop_K : ∀ p : ℕ, p.Prime → 2 * L < p → ∀ e : ℕ, Nat.Coprime K (p ^ e) := by
    intro p hp hpL e
    refine Nat.Coprime.pow_right e ?_
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hle := hp.dvd_factorial.mp hdvd
    omega
  have hdiv_card : ∀ (i q : ℕ), i ∈ Finset.Icc 1 L → 1 ≤ q → Nat.Coprime K q →
      ((Finset.Ico 1 X).filter (fun a => q ∣ K * a - i)).card ≤ X / q + 1 := by
    intro i q hi hq hcop
    have hiL := (Finset.mem_Icc.mp hi).2
    let E := (Finset.Ico 1 X).filter (fun a => q ∣ K * a - i)
    have hinj : Set.InjOn (fun a => a / q) (E : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have ha1 := Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)
      have ha2 := Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)
      have ha1_pos : 1 ≤ a₁ := (Finset.mem_Ico.mp ha1.1).1
      have ha2_pos : 1 ≤ a₂ := (Finset.mem_Ico.mp ha2.1).1
      have hKa1 : K * a₁ ≥ i := by
        have : 2 * L ≤ K * a₁ := hK_ge.trans (Nat.le_mul_of_pos_right K ha1_pos)
        omega
      have hKa2 : K * a₂ ≥ i := by
        have : 2 * L ≤ K * a₂ := hK_ge.trans (Nat.le_mul_of_pos_right K ha2_pos)
        omega
      have hmod1 : (K * a₁ - i) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp ha1.2
      have hmod2 : (K * a₂ - i) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp ha2.2
      exact coprime_mod_inj hq hcop hKa1 hKa2 (hmod1.trans hmod2.symm) heq
    have hmap : ∀ a ∈ (E : Set ℕ), a / q ∈ ((Finset.range (X / q + 1)) : Set ℕ) := by
      intro a ha
      have haX : a < X := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right haX.le)))
    simpa [E] using Finset.card_le_card_of_injOn (fun a => a / q) hmap hinj
  have hS1a_bound : 6 * D * S1a.card ≤ X := by
    let P1 := (Finset.Ioc D0 X).filter (fun p => p.Prime ∧ p ^ 2 ≤ X)
    have hS1a_sub : S1a ⊆ (Finset.Icc 1 L).biUnion fun i =>
        P1.biUnion fun p => (Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i) := by
      intro a ha
      have haIco := (Finset.mem_filter.mp ha).1
      obtain ⟨i, hi, p, hp, hDp, hp2X, hp2⟩ := (Finset.mem_filter.mp ha).2
      have hpX : p ≤ X := (Nat.le_self_pow (by norm_num) p).trans hp2X
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hDp, hpX⟩, hp, hp2X⟩,
        Finset.mem_filter.mpr ⟨haIco, hp2⟩⟩⟩
    have hterm : ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ P1,
        ((Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card ≤ 2 * (X / p ^ 2) := by
      intro i hi p hpMem
      have hP := Finset.mem_filter.mp hpMem
      have hDp : D0 < p := (Finset.mem_Ioc.mp hP.1).1
      have hp : p.Prime := hP.2.1
      have hp2X : p ^ 2 ≤ X := hP.2.2
      have hcop := hcop_K p hp (by omega) 2
      have hle := hdiv_card i (p ^ 2) hi (pow_pos hp.pos 2) hcop
      have h1 : 1 ≤ X / p ^ 2 := Nat.div_pos hp2X (pow_pos hp.pos 2)
      omega
    have hS1a_Q : (S1a.card : ℚ) ≤ (L : ℚ) * (2 * (X : ℚ) / (D0 : ℚ)) := by
      have hcardN : S1a.card ≤ ∑ _ ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Ioc D0 X, 2 * (X / p ^ 2) := by
        calc
          S1a.card ≤ ((Finset.Icc 1 L).biUnion fun i =>
              P1.biUnion fun p => (Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card :=
              Finset.card_le_card hS1a_sub
          _ ≤ ∑ i ∈ Finset.Icc 1 L, (P1.biUnion fun p =>
              (Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card := Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.Icc 1 L, ∑ p ∈ P1,
              ((Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ Finset.Icc 1 L, ∑ p ∈ P1, 2 * (X / p ^ 2) :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hterm i hi p hp
          _ ≤ ∑ _ ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Ioc D0 X, 2 * (X / p ^ 2) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hcard_Q : (S1a.card : ℚ) ≤
          ∑ _ ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Ioc D0 X, (2 * (X : ℚ) / (p : ℚ) ^ 2) := by
        have h1 : (S1a.card : ℚ) ≤
            ((∑ _ ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Ioc D0 X, 2 * (X / p ^ 2) : ℕ) : ℚ) := by
          exact_mod_cast hcardN
        refine h1.trans ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun _ _ => ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp0 : (0 : ℚ) < (p : ℚ) ^ 2 := by
          have : 0 < p := Nat.lt_trans hD0_pos (Finset.mem_Ioc.mp hp).1
          positivity
        rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ hp0]
        calc
          2 * ((X / p ^ 2 : ℕ) : ℚ) * (p : ℚ) ^ 2
              = 2 * (((X / p ^ 2 : ℕ) : ℚ) * (p : ℚ) ^ 2) := by ring
          _ ≤ 2 * (X : ℚ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self X (p ^ 2))
                (by norm_num)
      have hsum_p : ∑ p ∈ Finset.Ioc D0 X, (2 * (X : ℚ) / (p : ℚ) ^ 2) ≤
          2 * (X : ℚ) / (D0 : ℚ) := by
        calc
          ∑ p ∈ Finset.Ioc D0 X, (2 * (X : ℚ) / (p : ℚ) ^ 2)
              = (2 * (X : ℚ)) * ∑ p ∈ Finset.Ioc D0 X, ((1 : ℚ) / (p : ℚ) ^ 2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (2 * (X : ℚ)) * ((1 : ℚ) / (D0 : ℚ) - (1 : ℚ) / ((max D0 X : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hD0_pos X) (by positivity)
          _ ≤ (2 * (X : ℚ)) * ((1 : ℚ) / (D0 : ℚ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : (0 : ℚ) ≤ (1 : ℚ) / ((max D0 X : ℕ) : ℚ) := by positivity
              linarith
          _ = 2 * (X : ℚ) / (D0 : ℚ) := by ring
      calc
        (S1a.card : ℚ) ≤ ∑ _ ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Ioc D0 X, (2 * (X : ℚ) / (p : ℚ) ^ 2) :=
            hcard_Q
        _ ≤ ∑ _ ∈ Finset.Icc 1 L, (2 * (X : ℚ) / (D0 : ℚ)) :=
            Finset.sum_le_sum fun _ _ => hsum_p
        _ = (L : ℚ) * (2 * (X : ℚ) / (D0 : ℚ)) := by simp [Finset.sum_const]
    have hQ : ((6 * D * S1a.card : ℕ) : ℚ) ≤ (X : ℚ) := by
      have hD0_Q : (0 : ℚ) < (D0 : ℚ) := by exact_mod_cast hD0_pos
      calc
        ((6 * D * S1a.card : ℕ) : ℚ) = 6 * (D : ℚ) * (S1a.card : ℚ) := by push_cast; ring
        _ ≤ 6 * (D : ℚ) * ((L : ℚ) * (2 * (X : ℚ) / (D0 : ℚ))) :=
            mul_le_mul_of_nonneg_left hS1a_Q (by positivity)
        _ = (12 * (D : ℚ) * (L : ℚ) / (D0 : ℚ)) * (X : ℚ) := by ring
        _ = 1 * (X : ℚ) := by
            congr 1
            have hDeq : (D0 : ℚ) = 12 * (D : ℚ) * (L : ℚ) := by push_cast [D0]; ring
            rw [hDeq, div_self (by positivity)]
        _ = (X : ℚ) := one_mul _
    exact_mod_cast hQ
  have hS1b_bound : 6 * D * S1b.card ≤ X := by
    let P2 := (Finset.Ioc D0 (Nat.sqrt (K * X))).filter (fun p => p.Prime ∧ X < p ^ 2)
    have hS1b_sub : S1b ⊆ (Finset.Icc 1 L).biUnion fun i =>
        P2.biUnion fun p => (Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i) := by
      intro a ha
      have haIco := (Finset.mem_filter.mp ha).1
      have ha_pos := (Finset.mem_Ico.mp haIco).1
      have haX := (Finset.mem_Ico.mp haIco).2
      obtain ⟨i, hi, p, hp, hDp, hXp2, hp2⟩ := (Finset.mem_filter.mp ha).2
      have hiL := (Finset.mem_Icc.mp hi).2
      have hKa_pos : 0 < K * a - i := by
        have : 2 * L ≤ K * a := hK_ge.trans (Nat.le_mul_of_pos_right K ha_pos)
        omega
      have hp2_le : p ^ 2 ≤ K * X := by
        have h1 : p ^ 2 ≤ K * a - i := Nat.le_of_dvd hKa_pos hp2
        have h2 : K * a - i ≤ K * X := by
          have : K * a ≤ K * X := Nat.mul_le_mul_left K haX.le
          omega
        exact h1.trans h2
      have hp_sqrt : p ≤ Nat.sqrt (K * X) := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hDp, hp_sqrt⟩, hp, hXp2⟩,
        Finset.mem_filter.mpr ⟨haIco, hp2⟩⟩⟩
    have hterm : ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ P2,
        ((Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card ≤ 1 := by
      intro i hi p hpMem
      have hP := Finset.mem_filter.mp hpMem
      have hDp : D0 < p := (Finset.mem_Ioc.mp hP.1).1
      have hp : p.Prime := hP.2.1
      have hXp2 : X < p ^ 2 := hP.2.2
      have hcop := hcop_K p hp (by omega) 2
      have hle := hdiv_card i (p ^ 2) hi (pow_pos hp.pos 2) hcop
      have hdiv0 : X / p ^ 2 = 0 := Nat.div_eq_of_lt hXp2
      omega
    have hS1b_card : S1b.card ≤ L * Nat.sqrt (K * X) := by
      calc
        S1b.card ≤ ((Finset.Icc 1 L).biUnion fun i =>
            P2.biUnion fun p => (Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card :=
            Finset.card_le_card hS1b_sub
        _ ≤ ∑ i ∈ Finset.Icc 1 L, (P2.biUnion fun p =>
            (Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.Icc 1 L, ∑ p ∈ P2,
            ((Finset.Ico 1 X).filter (fun a => p ^ 2 ∣ K * a - i)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.Icc 1 L, ∑ _ ∈ P2, 1 :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hterm i hi p hp
        _ = L * P2.card := by simp [Finset.sum_const]
        _ ≤ L * Nat.sqrt (K * X) := by
            refine Nat.mul_le_mul_left L ?_
            have hsub : P2 ⊆ Finset.Ioc D0 (Nat.sqrt (K * X)) := Finset.filter_subset _ _
            exact (Finset.card_le_card hsub).trans (by simp)
    have hsq : (6 * D * S1b.card) ^ 2 ≤ X ^ 2 := by
      have h1 : 6 * D * S1b.card ≤ 6 * D * L * Nat.sqrt (K * X) := by
        calc
          6 * D * S1b.card ≤ 6 * D * (L * Nat.sqrt (K * X)) :=
            Nat.mul_le_mul_left (6 * D) hS1b_card
          _ = 6 * D * L * Nat.sqrt (K * X) := by ring
      have h2 : (6 * D * L * Nat.sqrt (K * X)) ^ 2 ≤ X ^ 2 := by
        have hsqrt : Nat.sqrt (K * X) ^ 2 ≤ K * X := by
          rw [sq]; exact Nat.sqrt_le (K * X)
        have hKX : (12 * D * L) ^ 2 * K ≤ X := by omega
        calc
          (6 * D * L * Nat.sqrt (K * X)) ^ 2
              = (6 * D * L) ^ 2 * Nat.sqrt (K * X) ^ 2 := by ring
          _ ≤ (6 * D * L) ^ 2 * (K * X) := Nat.mul_le_mul_left _ hsqrt
          _ ≤ (12 * D * L) ^ 2 * K * X := by
              have h6_12 : (6 * D * L) ^ 2 ≤ (12 * D * L) ^ 2 := by gcongr; norm_num
              calc
                (6 * D * L) ^ 2 * (K * X) = ((6 * D * L) ^ 2 * K) * X := by ring
                _ ≤ ((12 * D * L) ^ 2 * K) * X := Nat.mul_le_mul_right X (Nat.mul_le_mul_right K h6_12)
          _ ≤ X * X := Nat.mul_le_mul_right X hKX
          _ = X ^ 2 := by ring
      exact (Nat.pow_le_pow_left h1 2).trans h2
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hS2_bound : 3 * D * S2.card ≤ X := by
    let P2 := (Finset.range (D0 + 1)).filter (fun p => p.Prime ∧ 2 * L < p)
    have hS2_sub : S2 ⊆ (Finset.Icc 1 L).biUnion fun i =>
        P2.biUnion fun p => (Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i) := by
      intro a ha
      have haIco := (Finset.mem_filter.mp ha).1
      obtain ⟨i, hi, p, hp, hpL, hpD, hpR⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpL⟩,
        Finset.mem_filter.mpr ⟨haIco, hpR⟩⟩⟩
    have hR_pow : ∀ p : ℕ, p.Prime → 12 * D * L * (D0 + 1) ≤ p ^ R := by
      intro p hp
      have h1 : 12 * D * L * (D0 + 1) ≤ R := by omega
      have h2 : R ≤ 2 ^ R := (Nat.lt_two_pow_self (n := R)).le
      exact h1.trans (h2.trans (Nat.pow_le_pow_left hp.two_le R))
    have hterm : ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ P2,
        ((Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i)).card *
          (12 * D * L * (D0 + 1)) ≤ 2 * X := by
      intro i hi p hpMem
      have hP := Finset.mem_filter.mp hpMem
      have hp : p.Prime := hP.2.1
      have hpL : 2 * L < p := hP.2.2
      have hpD : p ≤ D0 := by
        have := Finset.mem_range.mp hP.1
        omega
      have hpRX : p ^ R ≤ X := by
        have h1 : p ^ R ≤ D0 ^ R := Nat.pow_le_pow_left hpD R
        have h2 : D0 ^ R ≤ D0 ^ s := Nat.pow_le_pow_right hD0_pos (by omega)
        exact h1.trans (h2.trans hDs_le_X)
      have hcop := hcop_K p hp hpL R
      have hle := hdiv_card i (p ^ R) hi (pow_pos hp.pos R) hcop
      have h1 : 1 ≤ X / p ^ R := Nat.div_pos hpRX (pow_pos hp.pos R)
      have hcard2 : ((Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i)).card ≤ 2 * (X / p ^ R) := by
        omega
      have hpow := hR_pow p hp
      calc
        ((Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i)).card * (12 * D * L * (D0 + 1))
            ≤ (2 * (X / p ^ R)) * p ^ R := Nat.mul_le_mul hcard2 hpow
        _ = 2 * ((X / p ^ R) * p ^ R) := by ring
        _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X (p ^ R))
    have hS2_mul : S2.card * (12 * D * L * (D0 + 1)) ≤ L * (D0 + 1) * (2 * X) := by
      calc
        S2.card * (12 * D * L * (D0 + 1))
            ≤ ((Finset.Icc 1 L).biUnion fun i => P2.biUnion fun p =>
                (Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i)).card *
                (12 * D * L * (D0 + 1)) := Nat.mul_le_mul_right _ (Finset.card_le_card hS2_sub)
        _ ≤ (∑ i ∈ Finset.Icc 1 L, ∑ p ∈ P2,
              ((Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i)).card) *
              (12 * D * L * (D0 + 1)) := by
              refine Nat.mul_le_mul_right _ ?_
              refine Finset.card_biUnion_le.trans ?_
              exact Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ = ∑ i ∈ Finset.Icc 1 L, ∑ p ∈ P2,
              ((Finset.Ico 1 X).filter (fun a => p ^ R ∣ K * a - i)).card *
                (12 * D * L * (D0 + 1)) := by simp [Finset.sum_mul]
        _ ≤ ∑ _ ∈ Finset.Icc 1 L, ∑ _ ∈ P2, (2 * X) :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hterm i hi p hp
        _ ≤ L * (D0 + 1) * (2 * X) := by
              simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc, add_tsub_cancel_right]
              have hP : P2.card ≤ D0 + 1 :=
                (Finset.card_filter_le _ _).trans (by simp)
              calc
                L * (P2.card * (2 * X)) ≤ L * ((D0 + 1) * (2 * X)) :=
                  Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hP)
                _ = L * (D0 + 1) * (2 * X) := by ring
    have h4 : (3 * D * S2.card) * (4 * L * (D0 + 1)) ≤ X * (4 * L * (D0 + 1)) := by
      calc
        (3 * D * S2.card) * (4 * L * (D0 + 1)) = S2.card * (12 * D * L * (D0 + 1)) := by ring
        _ ≤ L * (D0 + 1) * (2 * X) := hS2_mul
        _ ≤ 2 * (L * (D0 + 1) * (2 * X)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = X * (4 * L * (D0 + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  have hS3_bound : 3 * D * S3.card ≤ X := by
    let S3Lo := S3.filter (fun a => a < D0 ^ s)
    let S3Hi := S3.filter (fun a => D0 ^ s ≤ a)
    have hS3_split : S3.card = S3Lo.card + S3Hi.card := by
      have h := (S3.card_filter_add_card_filter_not (fun a => a < D0 ^ s)).symm
      have hHi : S3.filter (fun a => ¬ a < D0 ^ s) = S3Hi := by ext a; simp [S3Hi]
      rwa [hHi] at h
    have hLo : 6 * D * S3Lo.card ≤ X := by
      have hsub : S3Lo ⊆ Finset.range (D0 ^ s) := fun a ha =>
        Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      have hle : S3Lo.card ≤ D0 ^ s := (Finset.card_le_card hsub).trans (by simp)
      calc
        6 * D * S3Lo.card ≤ 6 * D * D0 ^ s := Nat.mul_le_mul_left _ hle
        _ ≤ X := by
            have h6_12 : 6 * D * D0 ^ s ≤ 12 * D * (D0 ^ s + 1) := by nlinarith
            omega
    let P3 := (Finset.range (D0 + 1)).filter (fun p => p.Prime ∧ 2 * L < p)
    let Ep := fun (i p : ℕ) =>
      (Finset.Ico (D0 ^ s) X).filter (fun a => digitCarries p s ((K * a - i) % p ^ s) < R)
    have hS3Hi_sub : S3Hi ⊆ (Finset.Icc 1 L).biUnion fun i => P3.biUnion (Ep i) := by
      intro a ha
      have haS3 := (Finset.mem_filter.mp ha).1
      have haDs : D0 ^ s ≤ a := (Finset.mem_filter.mp ha).2
      have haIco := (Finset.mem_filter.mp haS3).1
      have haX : a < X := (Finset.mem_Ico.mp haIco).2
      obtain ⟨i, hi1, hiL, p, hp, hpL, hpD, hcent⟩ := (Finset.mem_filter.mp haS3).2
      have hi : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hi1, hiL⟩
      have : Fact p.Prime := ⟨hp⟩
      let m := K * a - i
      have hm_ge : D0 ^ s ≤ m := by
        have hKa_ge : 2 * D0 ^ s ≤ K * a := by
          have h2K : 2 ≤ K := by omega
          calc
            2 * D0 ^ s ≤ K * D0 ^ s := Nat.mul_le_mul_right _ h2K
            _ ≤ K * a := Nat.mul_le_mul_left K haDs
        dsimp only [m]
        omega
      have hps_le : p ^ s ≤ m + m := by
        have h1 : p ^ s ≤ D0 ^ s := Nat.pow_le_pow_left hpD s
        omega
      have hs_log : s ≤ Nat.log p (m + m) := Nat.le_log_of_pow_le hp.one_lt hps_le
      have hkum : m.centralBinom.factorization p =
          ((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
            (fun t => p ^ t ≤ 2 * (m % p ^ t))).card := by
        rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
          padicValNat_choose' (Nat.lt_succ_self _)]
        congr 1; ext t; simp [two_mul]
      have hinj : Set.InjOn (fun t => t + 1)
          (((Finset.range s).filter (fun t => p ≤ 2 * ((m % p ^ s) / p ^ t % p))) : Set ℕ) := by
        intro t₁ _ t₂ _ h; dsimp at h; omega
      have hmap : ∀ t ∈ (((Finset.range s).filter
          (fun t => p ≤ 2 * ((m % p ^ s) / p ^ t % p))) : Set ℕ),
          t + 1 ∈ (((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
            (fun r => p ^ r ≤ 2 * (m % p ^ r))) : Set ℕ) := by
        intro t ht
        have ht' := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
        have hts : t < s := Finset.mem_range.mp ht'.1
        have hdig : (m % p ^ s) / p ^ t % p = m / p ^ t % p := by
          have hps_eq : p ^ s = p ^ (s - t) * p ^ t := by
            rw [← pow_add, show s - t + t = s by omega]
          have h1 : (m % p ^ s) / p ^ t = (m / p ^ t) % p ^ (s - t) := by
            rw [hps_eq, mul_comm (p ^ (s - t)) (p ^ t), Nat.mod_mul_right_div_self]
          have hp_dvd : p ∣ p ^ (s - t) := dvd_pow_self p (by omega)
          rw [h1, Nat.mod_mod_of_dvd _ hp_dvd]
        have hcond : p ≤ 2 * (m / p ^ t % p) := by simpa [hdig] using ht'.2
        have hcarry := carry_at_digit hp hcond
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩)
      have hdc_le : digitCarries p s (m % p ^ s) ≤ m.centralBinom.factorization p := by
        simpa [digitCarries, hkum] using Finset.card_le_card_of_injOn (fun t => t + 1) hmap hinj
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨haDs, haX⟩, lt_of_le_of_lt hdc_le hcent⟩⟩⟩
    have hEp_bound : ∀ i ∈ Finset.Icc 1 L, ∀ p ∈ P3,
        (Ep i p).card * 9 ^ s ≤ 2 * X * 3 ^ R * 7 ^ s := by
      intro i hi p hpMem
      have hiL := (Finset.mem_Icc.mp hi).2
      have hP := Finset.mem_filter.mp hpMem
      have hp : p.Prime := hP.2.1
      have hpL : 2 * L < p := hP.2.2
      have hpD : p ≤ D0 := by
        have := Finset.mem_range.mp hP.1
        omega
      have hps_pos : 0 < p ^ s := pow_pos hp.pos s
      have hcop := hcop_K p hp hpL s
      let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y < R)
      let f : ℕ → ℕ × ℕ := fun a => (a / p ^ s, (K * a - i) % p ^ s)
      have hinj : Set.InjOn f ((Ep i p) : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        have ha1_Ds : D0 ^ s ≤ a₁ :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1).1
        have ha2_Ds : D0 ^ s ≤ a₂ :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1).1
        have ha1_pos : 1 ≤ a₁ := by
          have : 1 ≤ D0 ^ s := Nat.one_le_pow s D0 hD0_pos
          omega
        have ha2_pos : 1 ≤ a₂ := by
          have : 1 ≤ D0 ^ s := Nat.one_le_pow s D0 hD0_pos
          omega
        have hKa1 : K * a₁ ≥ i := by
          have : 2 * L ≤ K * a₁ := hK_ge.trans (Nat.le_mul_of_pos_right K ha1_pos)
          omega
        have hKa2 : K * a₂ ≥ i := by
          have : 2 * L ≤ K * a₂ := hK_ge.trans (Nat.le_mul_of_pos_right K ha2_pos)
          omega
        exact coprime_mod_inj hps_pos hcop hKa1 hKa2 (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      have hmap : ∀ a ∈ ((Ep i p) : Set ℕ),
          f a ∈ (((Finset.range (X / p ^ s + 1)) ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro a ha
        have haEp := Finset.mem_coe.mp ha
        have ha_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp haEp).1
        have hlt_R := (Finset.mem_filter.mp haEp).2
        have hc_lt : a / p ^ s < X / p ^ s + 1 :=
          Nat.lt_succ_of_le (Nat.div_le_div_right ha_ico.2.le)
        have hy_lt : (K * a - i) % p ^ s < p ^ s := Nat.mod_lt _ hps_pos
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hlt_R⟩⟩)
      have hcard_le : (Ep i p).card ≤ (X / p ^ s + 1) * G.card := by
        simpa [Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
      have hG_bound := digitCarries_filter_card hp (by omega : R ≤ s)
      have hps_le_X : p ^ s ≤ X := (Nat.pow_le_pow_left hpD s).trans hDs_le_X
      have hX_mul : (X / p ^ s + 1) * p ^ s ≤ 2 * X := by
        calc
          (X / p ^ s + 1) * p ^ s = (X / p ^ s) * p ^ s + p ^ s := by ring
          _ ≤ X + p ^ s := Nat.add_le_add_right (Nat.div_mul_le_self X (p ^ s)) _
          _ ≤ 2 * X := by omega
      calc
        (Ep i p).card * 9 ^ s ≤ ((X / p ^ s + 1) * G.card) * 9 ^ s :=
          Nat.mul_le_mul_right _ hcard_le
        _ = (X / p ^ s + 1) * (G.card * 9 ^ s) := by ring
        _ ≤ (X / p ^ s + 1) * (3 ^ R * 7 ^ s * p ^ s) :=
          Nat.mul_le_mul_left _ hG_bound
        _ = ((X / p ^ s + 1) * p ^ s) * 3 ^ R * 7 ^ s := by ring
        _ ≤ (2 * X) * 3 ^ R * 7 ^ s := by gcongr
        _ = 2 * X * 3 ^ R * 7 ^ s := by ring
    have hHi : 6 * D * S3Hi.card ≤ X := by
      have h9 : (6 * D * S3Hi.card) * 9 ^ s ≤ X * 9 ^ s := by
        calc
          (6 * D * S3Hi.card) * 9 ^ s = 6 * D * (S3Hi.card * 9 ^ s) := by ring
          _ ≤ 6 * D * (((Finset.Icc 1 L).biUnion fun i => P3.biUnion (Ep i)).card * 9 ^ s) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card hS3Hi_sub))
          _ ≤ 6 * D * ((∑ i ∈ Finset.Icc 1 L, ∑ p ∈ P3, (Ep i p).card) * 9 ^ s) := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
              refine Finset.card_biUnion_le.trans ?_
              exact Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ = 6 * D * ∑ i ∈ Finset.Icc 1 L, ∑ p ∈ P3, (Ep i p).card * 9 ^ s := by
              simp [Finset.sum_mul]
          _ ≤ 6 * D * ∑ _ ∈ Finset.Icc 1 L, ∑ _ ∈ P3, (2 * X * 3 ^ R * 7 ^ s) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i hi =>
                Finset.sum_le_sum fun p hp => hEp_bound i hi p hp)
          _ ≤ 6 * D * (L * (D0 + 1) * (2 * X * 3 ^ R * 7 ^ s)) := by
              simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc, add_tsub_cancel_right]
              have hP : P3.card ≤ D0 + 1 := (Finset.card_filter_le _ _).trans (by simp)
              calc
                6 * D * (L * (P3.card * (2 * X * 3 ^ R * 7 ^ s)))
                    ≤ 6 * D * (L * ((D0 + 1) * (2 * X * 3 ^ R * 7 ^ s))) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hP))
                _ = 6 * D * (L * (D0 + 1) * (2 * X * 3 ^ R * 7 ^ s)) := by ring
          _ = (M * 7 ^ s) * X := by dsimp only [M]; ring
          _ ≤ 9 ^ s * X := Nat.mul_le_mul_right X (mul_seven_pow_le_nine_pow M R)
          _ = X * 9 ^ s := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h9 (pow_pos (by norm_num : 0 < 9) s)
    have h6S3 : 6 * D * S3.card ≤ 2 * X := by
      calc
        6 * D * S3.card = 6 * D * S3Lo.card + 6 * D * S3Hi.card := by
          rw [hS3_split, mul_add]
        _ ≤ X + X := Nat.add_le_add hLo hHi
        _ = 2 * X := by ring
    have h2S3 : 2 * (3 * D * S3.card) ≤ 2 * X := by
      calc
        2 * (3 * D * S3.card) = 6 * D * S3.card := by ring
        _ ≤ 2 * X := h6S3
    exact Nat.le_of_mul_le_mul_left h2S3 (by norm_num)
  have hS1_bound : 3 * D * (S1a.card + S1b.card) ≤ X := by
    have h2 : 2 * (3 * D * (S1a.card + S1b.card)) ≤ 2 * X := by
      calc
        2 * (3 * D * (S1a.card + S1b.card)) = 6 * D * S1a.card + 6 * D * S1b.card := by ring
        _ ≤ X + X := Nat.add_le_add hS1a_bound hS1b_bound
        _ = 2 * X := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have hBad_card : Bad.card ≤ (S1a.card + S1b.card) + S2.card + S3.card := by
    refine (Finset.card_le_card hBad_sub).trans ?_
    have h1 := Finset.card_union_le (S1a ∪ S1b ∪ S2) S3
    have h2 := Finset.card_union_le (S1a ∪ S1b) S2
    have h3 := Finset.card_union_le S1a S1b
    omega
  have h3D : 3 * (D * Bad.card) ≤ 3 * X := by
    calc
      3 * (D * Bad.card) = 3 * D * Bad.card := by ring
      _ ≤ 3 * D * ((S1a.card + S1b.card) + S2.card + S3.card) :=
        Nat.mul_le_mul_left _ hBad_card
      _ = 3 * D * (S1a.card + S1b.card) + 3 * D * S2.card + 3 * D * S3.card := by ring
      _ ≤ X + X + X := Nat.add_le_add (Nat.add_le_add hS1_bound hS2_bound) hS3_bound
      _ = 3 * X := by ring
  exact Nat.le_of_mul_le_mul_left h3D (by norm_num)

