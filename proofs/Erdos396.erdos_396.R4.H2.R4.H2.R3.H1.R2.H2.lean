import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R4.H2.R4.H2.R3.H1.R2.H2
-- Credit: @longvvy
-/

open Finset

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

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2.H2 := by
  classical
  intro L d
  by_cases htrivial : L = 0 ∨ d = 0
  · refine ⟨0, fun N _ => ?_⟩
    rcases htrivial with rfl | rfl
    · simp
    · simp
  push Not at htrivial
  rcases htrivial with ⟨hL, hd⟩
  set D := 6 * d * L
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  set R := 6 * d * L * (D + 1) + 2
  have hR2 : 2 ≤ R := by omega
  set M := 12 * (D + 1) * d * 3 ^ (2 * R)
  set s := 4 * M + 2 * R
  refine ⟨6 * d * (D ^ s + L) + 1, fun N hN => ?_⟩
  have hDL_mul : D ^ s + L ≤ 6 * d * (D ^ s + L) := Nat.le_mul_of_pos_left _ (by positivity)
  have hL_le_N : L ≤ N := by omega
  have hDs_le_N : D ^ s ≤ N := by omega
  let Bad := (Finset.range N).filter (fun x => ∃ j < L, ∃ p : ℕ, p.Prime ∧ L < p ∧
    2 ≤ (x + j + 1).factorization p ∧
    x.centralBinom.factorization p < 2 * (x + j + 1).factorization p)
  change d * Bad.card ≤ N
  let S1 := (Finset.range N).filter (fun x =>
    ∃ j < L, ∃ p : ℕ, p.Prime ∧ D < p ∧ p ^ 2 ∣ x + j + 1)
  let S2 := (Finset.range N).filter (fun x =>
    ∃ j < L, ∃ p : ℕ, p.Prime ∧ p ≤ D ∧ p ^ R ∣ x + j + 1)
  let S3 := (Finset.range N).filter (fun x =>
    ∃ p : ℕ, p.Prime ∧ p ≤ D ∧ x.centralBinom.factorization p < 2 * R)
  have hBad_sub : Bad ⊆ S1 ∪ S2 ∪ S3 := by
    intro x hx
    have hxN : x ∈ Finset.range N := (Finset.mem_filter.mp hx).1
    obtain ⟨j, hjL, p, hp, _, h2, hlt⟩ := (Finset.mem_filter.mp hx).2
    have hpow_dvd : ∀ k : ℕ, k ≤ (x + j + 1).factorization p → p ^ k ∣ x + j + 1 :=
      fun k hk => (hp.pow_dvd_iff_le_factorization (by omega)).mpr hk
    by_cases hDp : D < p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hxN, j, hjL, p, hp, hDp, hpow_dvd 2 h2⟩))
    · have hpD : p ≤ D := Nat.le_of_not_lt hDp
      by_cases hR : R ≤ (x + j + 1).factorization p
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hxN, j, hjL, p, hp, hpD, hpow_dvd R hR⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxN, p, hp, hpD, ?_⟩)
        omega
  have hdiv_card' : ∀ j ∈ Finset.range L, ∀ q : ℕ, 1 ≤ q →
      ((Finset.range N).filter (fun x => q ∣ x + j + 1)).card ≤ (N + L) / q := by
    intro j hj q hq
    have hjL : j < L := Finset.mem_range.mp hj
    let E := (Finset.range N).filter (fun x => q ∣ x + j + 1)
    have hinj : Set.InjOn (fun x => (x + j + 1) / q) (E : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : q ∣ x₁ + j + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
      have h2 : q ∣ x₂ + j + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
      have hm1 : (x₁ + j + 1) / q * q = x₁ + j + 1 := Nat.div_mul_cancel h1
      have hm2 : (x₂ + j + 1) / q * q = x₂ + j + 1 := Nat.div_mul_cancel h2
      dsimp at heq
      have heq' : x₁ + j + 1 = x₂ + j + 1 := by rw [← hm1, ← hm2, heq]
      omega
    have hmap : ∀ x ∈ (E : Set ℕ),
        (x + j + 1) / q ∈ ((Finset.Icc 1 ((N + L) / q)) : Set ℕ) := by
      intro x hx
      have hxE := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hxN : x < N := Finset.mem_range.mp hxE.1
      have hdvd : q ∣ x + j + 1 := hxE.2
      have hpos : 0 < (x + j + 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq
      have hle : (x + j + 1) / q ≤ (N + L) / q := Nat.div_le_div_right (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
    simpa [E] using Finset.card_le_card_of_injOn (fun x => (x + j + 1) / q) hmap hinj
  have hS1_bound : 3 * d * S1.card ≤ N := by
    have hS1_sub : S1 ⊆ (Finset.range L).biUnion fun j =>
        (Finset.Ioc D (N + L)).biUnion fun q =>
          (Finset.range N).filter (fun x => q ^ 2 ∣ x + j + 1) := by
      intro x hx
      have hxN : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      obtain ⟨j, hjL, p, hp, hDp, hp2⟩ := (Finset.mem_filter.mp hx).2
      have hp_le : p ≤ N + L := by
        have h1 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
        have h2 : p ^ 2 ≤ x + j + 1 := Nat.le_of_dvd (by omega) hp2
        omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjL,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hDp, hp_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxN, hp2⟩⟩⟩
    have hS1_Q : (S1.card : ℚ) ≤ (L : ℚ) * ((N + L : ℚ) / (D : ℚ)) := by
      have hcardN : S1.card ≤ ∑ j ∈ Finset.range L, ∑ q ∈ Finset.Ioc D (N + L), (N + L) / q ^ 2 := by
        calc
          S1.card ≤ ((Finset.range L).biUnion fun j =>
              (Finset.Ioc D (N + L)).biUnion fun q =>
                (Finset.range N).filter (fun x => q ^ 2 ∣ x + j + 1)).card :=
              Finset.card_le_card hS1_sub
          _ ≤ ∑ j ∈ Finset.range L, ((Finset.Ioc D (N + L)).biUnion fun q =>
              (Finset.range N).filter (fun x => q ^ 2 ∣ x + j + 1)).card := Finset.card_biUnion_le
          _ ≤ ∑ j ∈ Finset.range L, ∑ q ∈ Finset.Ioc D (N + L),
              ((Finset.range N).filter (fun x => q ^ 2 ∣ x + j + 1)).card :=
              Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
          _ ≤ ∑ j ∈ Finset.range L, ∑ q ∈ Finset.Ioc D (N + L), (N + L) / q ^ 2 := by
              refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun q hq => ?_
              have hq_pos : 0 < q := Nat.lt_trans hD (Finset.mem_Ioc.mp hq).1
              have hq1 : 1 ≤ q ^ 2 := pow_pos hq_pos 2
              exact hdiv_card' j hj (q ^ 2) hq1
      have hcard_Q : (S1.card : ℚ) ≤
          ∑ _ ∈ Finset.range L, ∑ q ∈ Finset.Ioc D (N + L), ((N + L : ℚ) / (q : ℚ) ^ 2) := by
        have h1 : (S1.card : ℚ) ≤
            ((∑ j ∈ Finset.range L, ∑ q ∈ Finset.Ioc D (N + L), (N + L) / q ^ 2 : ℕ) : ℚ) := by
          exact_mod_cast hcardN
        refine h1.trans ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hq0 : (0 : ℚ) < (q : ℚ) ^ 2 := by
          have : 0 < q := Nat.lt_trans hD (Finset.mem_Ioc.mp hq).1
          positivity
        rw [le_div_iff₀ hq0]
        exact_mod_cast Nat.div_mul_le_self (N + L) (q ^ 2)
      have hsum_q : ∑ q ∈ Finset.Ioc D (N + L), ((N + L : ℚ) / (q : ℚ) ^ 2) ≤
          (N + L : ℚ) / (D : ℚ) := by
        calc
          ∑ q ∈ Finset.Ioc D (N + L), ((N + L : ℚ) / (q : ℚ) ^ 2)
              = (N + L : ℚ) * ∑ q ∈ Finset.Ioc D (N + L), ((1 : ℚ) / (q : ℚ) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => by ring
          _ ≤ (N + L : ℚ) * ((1 : ℚ) / (D : ℚ) - (1 : ℚ) / ((max D (N + L) : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hD (N + L)) (by positivity)
          _ ≤ (N + L : ℚ) * ((1 : ℚ) / (D : ℚ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / ((max D (N + L) : ℕ) : ℚ) := by positivity
              linarith
          _ = (N + L : ℚ) / (D : ℚ) := by ring
      calc
        (S1.card : ℚ) ≤ ∑ _ ∈ Finset.range L, ∑ q ∈ Finset.Ioc D (N + L), ((N + L : ℚ) / (q : ℚ) ^ 2) :=
            hcard_Q
        _ ≤ ∑ _ ∈ Finset.range L, ((N + L : ℚ) / (D : ℚ)) := Finset.sum_le_sum fun _ _ => hsum_q
        _ = (L : ℚ) * ((N + L : ℚ) / (D : ℚ)) := by simp [Finset.sum_const]
    have hQ : ((3 * d * S1.card : ℕ) : ℚ) ≤ (N : ℚ) := by
      have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
      have hNL : (N + L : ℚ) ≤ 2 * (N : ℚ) := by
        have : N + L ≤ 2 * N := by omega
        exact_mod_cast this
      calc
        ((3 * d * S1.card : ℕ) : ℚ) = 3 * (d : ℚ) * (S1.card : ℚ) := by push_cast; ring
        _ ≤ 3 * (d : ℚ) * ((L : ℚ) * ((N + L : ℚ) / (D : ℚ))) :=
            mul_le_mul_of_nonneg_left hS1_Q (by positivity)
        _ ≤ 3 * (d : ℚ) * ((L : ℚ) * ((2 * (N : ℚ)) / (D : ℚ))) := by gcongr
        _ = (6 * (d : ℚ) * (L : ℚ) / (D : ℚ)) * (N : ℚ) := by ring
        _ = 1 * (N : ℚ) := by
            congr 1
            have hDeq : (D : ℚ) = 6 * (d : ℚ) * (L : ℚ) := by push_cast [D]; ring
            rw [hDeq, div_self (by positivity)]
        _ = (N : ℚ) := one_mul _
    exact_mod_cast hQ
  have hS2_bound : 3 * d * S2.card ≤ N := by
    have hS2_sub : S2 ⊆ (Finset.range L).biUnion fun j =>
        ((Finset.range (D + 1)).filter Nat.Prime).biUnion fun p =>
          (Finset.range N).filter (fun x => p ^ R ∣ x + j + 1) := by
      intro x hx
      have hxN : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      obtain ⟨j, hjL, p, hp, hpD, hpR⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjL,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxN, hpR⟩⟩⟩
    have hR_pow : ∀ p : ℕ, p.Prime → 6 * d * L * (D + 1) ≤ p ^ R := by
      intro p hp
      have h1 : 6 * d * L * (D + 1) ≤ R := by omega
      have h2 : R ≤ 2 ^ R := (Nat.lt_two_pow_self (n := R)).le
      have h3 : 2 ^ R ≤ p ^ R := Nat.pow_le_pow_left hp.two_le R
      exact h1.trans (h2.trans h3)
    have hterm : ∀ j ∈ Finset.range L, ∀ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
        ((Finset.range N).filter (fun x => p ^ R ∣ x + j + 1)).card * (6 * d * L * (D + 1)) ≤
          2 * N := by
      intro j hj p hpMem
      have hp : p.Prime := (Finset.mem_filter.mp hpMem).2
      have h1 := hdiv_card' j hj (p ^ R) (pow_pos hp.pos R)
      have h2 := hR_pow p hp
      calc
        ((Finset.range N).filter (fun x => p ^ R ∣ x + j + 1)).card * (6 * d * L * (D + 1))
            ≤ ((N + L) / p ^ R) * p ^ R := Nat.mul_le_mul h1 h2
        _ ≤ N + L := Nat.div_mul_le_self (N + L) (p ^ R)
        _ ≤ 2 * N := by omega
    have hS2_mul : S2.card * (6 * d * L * (D + 1)) ≤ L * (D + 1) * (2 * N) := by
      calc
        S2.card * (6 * d * L * (D + 1))
            ≤ ((Finset.range L).biUnion fun j =>
                ((Finset.range (D + 1)).filter Nat.Prime).biUnion fun p =>
                  (Finset.range N).filter (fun x => p ^ R ∣ x + j + 1)).card *
                (6 * d * L * (D + 1)) := Nat.mul_le_mul_right _ (Finset.card_le_card hS2_sub)
        _ ≤ (∑ j ∈ Finset.range L,
              ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
                ((Finset.range N).filter (fun x => p ^ R ∣ x + j + 1)).card) *
              (6 * d * L * (D + 1)) := by
              refine Nat.mul_le_mul_right _ ?_
              refine Finset.card_biUnion_le.trans ?_
              exact Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range L,
              ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
                ((Finset.range N).filter (fun x => p ^ R ∣ x + j + 1)).card *
                  (6 * d * L * (D + 1)) := by simp [Finset.sum_mul]
        _ ≤ ∑ _ ∈ Finset.range L,
              ∑ _ ∈ (Finset.range (D + 1)).filter Nat.Prime, (2 * N) :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => hterm j hj p hp
        _ ≤ L * (D + 1) * (2 * N) := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_range]
              have hP : ((Finset.range (D + 1)).filter Nat.Prime).card ≤ D + 1 :=
                (Finset.card_filter_le _ _).trans (by simp)
              calc
                L * (((Finset.range (D + 1)).filter Nat.Prime).card * (2 * N))
                    ≤ L * ((D + 1) * (2 * N)) :=
                      Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hP)
                _ = L * (D + 1) * (2 * N) := by ring
    have h6 : 3 * d * S2.card * (2 * L * (D + 1)) ≤ N * (2 * L * (D + 1)) := by
      calc
        3 * d * S2.card * (2 * L * (D + 1)) = S2.card * (6 * d * L * (D + 1)) := by ring
        _ ≤ L * (D + 1) * (2 * N) := hS2_mul
        _ = N * (2 * L * (D + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  have hS3_bound : 3 * d * S3.card ≤ N := by
    let S3Lo := S3.filter (fun x => x < D ^ s)
    let S3Hi := S3.filter (fun x => D ^ s ≤ x)
    have hS3_split : S3.card = S3Lo.card + S3Hi.card := by
      have h := (S3.card_filter_add_card_filter_not (fun x => x < D ^ s)).symm
      have hHi : S3.filter (fun x => ¬ x < D ^ s) = S3Hi := by ext x; simp [S3Hi]
      rwa [hHi] at h
    have hLo : 6 * d * S3Lo.card ≤ N := by
      have hsub : S3Lo ⊆ Finset.range (D ^ s) := fun x hx =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have hle : S3Lo.card ≤ D ^ s := (Finset.card_le_card hsub).trans (by simp)
      calc
        6 * d * S3Lo.card ≤ 6 * d * D ^ s := Nat.mul_le_mul_left _ hle
        _ ≤ N := by nlinarith
    let Ep := fun p : ℕ =>
      (Finset.Ico (D ^ s) N).filter (fun x => digitCarries p s (x % p ^ s) < 2 * R)
    have hS3Hi_sub : S3Hi ⊆ ((Finset.range (D + 1)).filter Nat.Prime).biUnion Ep := by
      intro x hx
      have hxS3 := (Finset.mem_filter.mp hx).1
      have hxDs : D ^ s ≤ x := (Finset.mem_filter.mp hx).2
      have hxN : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hxS3).1
      obtain ⟨p, hp, hpD, hcent⟩ := (Finset.mem_filter.mp hxS3).2
      have : Fact p.Prime := ⟨hp⟩
      have hps_le : p ^ s ≤ x + x := by
        have h1 : p ^ s ≤ D ^ s := Nat.pow_le_pow_left hpD s
        omega
      have hs_log : s ≤ Nat.log p (x + x) := Nat.le_log_of_pow_le hp.one_lt hps_le
      have hkum : x.centralBinom.factorization p =
          ((Finset.Ico 1 (Nat.log p (x + x) + 1)).filter (fun t => p ^ t ≤ 2 * (x % p ^ t))).card := by
        rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
          padicValNat_choose' (Nat.lt_succ_self _)]
        congr 1; ext t; simp [two_mul]
      have hinj : Set.InjOn (fun i => i + 1)
          (((Finset.range s).filter (fun i => p ≤ 2 * ((x % p ^ s) / p ^ i % p))) : Set ℕ) := by
        intro i₁ _ i₂ _ h; dsimp at h; omega
      have hmap : ∀ i ∈ (((Finset.range s).filter (fun i =>
          p ≤ 2 * ((x % p ^ s) / p ^ i % p))) : Set ℕ),
          i + 1 ∈ (((Finset.Ico 1 (Nat.log p (x + x) + 1)).filter
            (fun t => p ^ t ≤ 2 * (x % p ^ t))) : Set ℕ) := by
        intro i hi
        have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
        have his : i < s := Finset.mem_range.mp hi'.1
        have hdig : (x % p ^ s) / p ^ i % p = x / p ^ i % p := by
          have hps_eq : p ^ s = p ^ (s - i) * p ^ i := by
            rw [← pow_add, show s - i + i = s by omega]
          have h1 : (x % p ^ s) / p ^ i = (x / p ^ i) % p ^ (s - i) := by
            rw [hps_eq, mul_comm (p ^ (s - i)) (p ^ i), Nat.mod_mul_right_div_self]
          have hp_dvd : p ∣ p ^ (s - i) := dvd_pow_self p (by omega)
          rw [h1, Nat.mod_mod_of_dvd _ hp_dvd]
        have hcond : p ≤ 2 * (x / p ^ i % p) := by simpa [hdig] using hi'.2
        have hcarry := carry_at_digit hp hcond
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩)
      have hdc_le : digitCarries p s (x % p ^ s) ≤ x.centralBinom.factorization p := by
        simpa [digitCarries, hkum] using Finset.card_le_card_of_injOn (fun i => i + 1) hmap hinj
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hxDs, hxN⟩, lt_of_le_of_lt hdc_le hcent⟩⟩
    have hEp_bound : ∀ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
        (Ep p).card * 9 ^ s ≤ 2 * N * 3 ^ (2 * R) * 7 ^ s := by
      intro p hpMem
      have hp : p.Prime := (Finset.mem_filter.mp hpMem).2
      have hpD : p ≤ D := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hpMem).1
        omega
      have hps_pos : 0 < p ^ s := pow_pos hp.pos s
      let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y < 2 * R)
      let f : ℕ → ℕ × ℕ := fun x => (x / p ^ s, x % p ^ s)
      have hinj : Set.InjOn f ((Ep p) : Set ℕ) := by
        intro x₁ _ x₂ _ heq
        have hc1 : x₁ / p ^ s = x₂ / p ^ s := congrArg Prod.fst heq
        have hc2 : x₁ % p ^ s = x₂ % p ^ s := congrArg Prod.snd heq
        have h1 : x₁ / p ^ s = x₂ / p ^ s := hc1
        have h2 : x₁ % p ^ s = x₂ % p ^ s := hc2
        have hm1 := Nat.div_add_mod x₁ (p ^ s)
        have hm2 := Nat.div_add_mod x₂ (p ^ s)
        rw [← hm1, ← hm2, h1, h2]
      have hmap : ∀ x ∈ ((Ep p) : Set ℕ),
          f x ∈ (((Finset.range (N / p ^ s + 1)) ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x hx
        have hxEp := Finset.mem_coe.mp hx
        have hx_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hxEp).1
        have hlt_R := (Finset.mem_filter.mp hxEp).2
        have hc_lt : x / p ^ s < N / p ^ s + 1 :=
          Nat.lt_succ_of_le (Nat.div_le_div_right hx_ico.2.le)
        have hy_lt : x % p ^ s < p ^ s := Nat.mod_lt _ hps_pos
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hlt_R⟩⟩)
      have hcard_le : (Ep p).card ≤ (N / p ^ s + 1) * G.card := by
        simpa [Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
      have hG_bound := digitCarries_filter_card hp (by omega : 2 * R ≤ s)
      have hps_le_N : p ^ s ≤ N := (Nat.pow_le_pow_left hpD s).trans hDs_le_N
      have hN_mul : (N / p ^ s + 1) * p ^ s ≤ 2 * N := by
        calc
          (N / p ^ s + 1) * p ^ s = (N / p ^ s) * p ^ s + p ^ s := by ring
          _ ≤ N + p ^ s := Nat.add_le_add_right (Nat.div_mul_le_self N (p ^ s)) _
          _ ≤ 2 * N := by omega
      calc
        (Ep p).card * 9 ^ s ≤ ((N / p ^ s + 1) * G.card) * 9 ^ s :=
          Nat.mul_le_mul_right _ hcard_le
        _ = (N / p ^ s + 1) * (G.card * 9 ^ s) := by ring
        _ ≤ (N / p ^ s + 1) * (3 ^ (2 * R) * 7 ^ s * p ^ s) :=
          Nat.mul_le_mul_left _ hG_bound
        _ = ((N / p ^ s + 1) * p ^ s) * 3 ^ (2 * R) * 7 ^ s := by ring
        _ ≤ (2 * N) * 3 ^ (2 * R) * 7 ^ s := by gcongr
        _ = 2 * N * 3 ^ (2 * R) * 7 ^ s := by ring
    have hHi : 6 * d * S3Hi.card ≤ N := by
      have h9 : (6 * d * S3Hi.card) * 9 ^ s ≤ N * 9 ^ s := by
        calc
          (6 * d * S3Hi.card) * 9 ^ s = 6 * d * (S3Hi.card * 9 ^ s) := by ring
          _ ≤ 6 * d * ((((Finset.range (D + 1)).filter Nat.Prime).biUnion Ep).card * 9 ^ s) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card hS3Hi_sub))
          _ ≤ 6 * d * ((∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (Ep p).card) * 9 ^ s) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Finset.card_biUnion_le)
          _ = 6 * d * ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (Ep p).card * 9 ^ s := by
              simp [Finset.sum_mul]
          _ ≤ 6 * d * ∑ _ ∈ (Finset.range (D + 1)).filter Nat.Prime,
                (2 * N * 3 ^ (2 * R) * 7 ^ s) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p hp => hEp_bound p hp)
          _ ≤ 6 * d * ((D + 1) * (2 * N * 3 ^ (2 * R) * 7 ^ s)) := by
              simp only [Finset.sum_const, smul_eq_mul]
              have hP : ((Finset.range (D + 1)).filter Nat.Prime).card ≤ D + 1 :=
                (Finset.card_filter_le _ _).trans (by simp)
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP)
          _ = (M * 7 ^ s) * N := by dsimp only [M]; ring
          _ ≤ 9 ^ s * N := Nat.mul_le_mul_right N (mul_seven_pow_le_nine_pow M (2 * R))
          _ = N * 9 ^ s := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h9 (pow_pos (by norm_num : 0 < 9) s)
    have h6S3 : 6 * d * S3.card ≤ 2 * N := by
      calc
        6 * d * S3.card = 6 * d * S3Lo.card + 6 * d * S3Hi.card := by
          rw [hS3_split, mul_add]
        _ ≤ N + N := Nat.add_le_add hLo hHi
        _ = 2 * N := by ring
    have h2S3 : 2 * (3 * d * S3.card) ≤ 2 * N := by
      calc
        2 * (3 * d * S3.card) = 6 * d * S3.card := by ring
        _ ≤ 2 * N := h6S3
    exact Nat.le_of_mul_le_mul_left h2S3 (by norm_num)
  have hBad_card : Bad.card ≤ S1.card + S2.card + S3.card := by
    refine (Finset.card_le_card hBad_sub).trans ?_
    exact (Finset.card_union_le (S1 ∪ S2) S3).trans (Nat.add_le_add_right (Finset.card_union_le S1 S2) _)
  have h3d : 3 * (d * Bad.card) ≤ 3 * N := by
    calc
      3 * (d * Bad.card) = 3 * d * Bad.card := by ring
      _ ≤ 3 * d * (S1.card + S2.card + S3.card) :=
        Nat.mul_le_mul_left _ hBad_card
      _ = 3 * d * S1.card + 3 * d * S2.card + 3 * d * S3.card := by ring
      _ ≤ N + N + N := Nat.add_le_add (Nat.add_le_add hS1_bound hS2_bound) hS3_bound
      _ = 3 * N := by ring
  exact Nat.le_of_mul_le_mul_left h3d (by norm_num)
