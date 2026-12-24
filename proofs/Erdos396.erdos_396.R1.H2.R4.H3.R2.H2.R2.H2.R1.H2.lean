import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H2_R1
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R1.H2.R4.H3.R2.H2.R2.H2.R1.H2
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

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R2_H2_R1.H2 := by
  classical
  intro L D A K
  set M := 6 * L * (D + 1) * K * 3 ^ A
  set s := 4 * M + A
  refine ⟨2 * K * (D ^ s + L) + 1, fun N hN => ?_⟩
  by_cases htrivial : L = 0 ∨ K = 0 ∨ A = 0 ∨ D < 2
  · rcases htrivial with rfl | rfl | rfl | hD
    · simp
    · simp
    · simp
    · have hempty : ((Finset.range N).filter fun m =>
          ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ p ≤ D ∧
            ((Finset.Ico 1 (Nat.log p ((m + j) + (m + j)) + 1)).filter fun r =>
              p ^ r ≤ (m + j) % p ^ r + (m + j) % p ^ r).card < A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro m hm
        obtain ⟨_, j, _, _, p, hp, hpD, _⟩ := Finset.mem_filter.mp hm
        have := hp.two_le
        omega
      simp [hempty]
  push Not at htrivial
  rcases htrivial with ⟨hL, hK, hA, hD2⟩
  let Bad := (Finset.range N).filter fun m =>
    ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ ∃ p : ℕ, p.Prime ∧ p ≤ D ∧
      ((Finset.Ico 1 (Nat.log p ((m + j) + (m + j)) + 1)).filter fun r =>
        p ^ r ≤ (m + j) % p ^ r + (m + j) % p ^ r).card < A
  change K * Bad.card ≤ N
  let BadLo := Bad.filter (fun m => m < D ^ s)
  let BadHi := Bad.filter (fun m => D ^ s ≤ m)
  have hBad_split : Bad.card = BadLo.card + BadHi.card := by
    have h := (Bad.card_filter_add_card_filter_not (fun m => m < D ^ s)).symm
    have hHi : Bad.filter (fun m => ¬ m < D ^ s) = BadHi := by
      ext m
      simp [BadHi]
    rwa [hHi] at h
  have hLo_bound : 2 * K * BadLo.card ≤ N := by
    have hsub : BadLo ⊆ Finset.range (D ^ s) := fun m hm =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    have hle : BadLo.card ≤ D ^ s := (Finset.card_le_card hsub).trans (by simp)
    calc
      2 * K * BadLo.card ≤ 2 * K * D ^ s := Nat.mul_le_mul_left (2 * K) hle
      _ ≤ N := by nlinarith
  let E := fun (j p : ℕ) =>
    (Finset.Ico (D ^ s) N).filter (fun m => digitCarries p s ((m + j) % p ^ s) < A)
  have hHi_sub : BadHi ⊆
      (Finset.Icc 1 L).biUnion fun j =>
        ((Finset.range (D + 1)).filter Nat.Prime).biUnion (E j) := by
    intro m hm
    have hmBad := (Finset.mem_filter.mp hm).1
    have hmDs : D ^ s ≤ m := (Finset.mem_filter.mp hm).2
    have hmN : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hmBad).1
    obtain ⟨j, hj0, hjL, p, hp, hpD, hcarries⟩ := (Finset.mem_filter.mp hmBad).2
    have hps_le : p ^ s ≤ (m + j) + (m + j) := by
      have h1 : p ^ s ≤ D ^ s := Nat.pow_le_pow_left hpD s
      omega
    have hs_log : s ≤ Nat.log p ((m + j) + (m + j)) :=
      Nat.le_log_of_pow_le hp.one_lt hps_le
    have hinj : Set.InjOn (fun i => i + 1)
        (((Finset.range s).filter (fun i =>
          p ≤ 2 * (((m + j) % p ^ s) / p ^ i % p))) : Set ℕ) := by
      intro i₁ _ i₂ _ h
      dsimp at h
      omega
    have hmap : ∀ i ∈ (((Finset.range s).filter (fun i =>
        p ≤ 2 * (((m + j) % p ^ s) / p ^ i % p))) : Set ℕ),
        i + 1 ∈ (((Finset.Ico 1 (Nat.log p ((m + j) + (m + j)) + 1)).filter fun r =>
          p ^ r ≤ (m + j) % p ^ r + (m + j) % p ^ r) : Set ℕ) := by
      intro i hi
      have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      have his : i < s := Finset.mem_range.mp hi'.1
      have hdig : ((m + j) % p ^ s) / p ^ i % p = (m + j) / p ^ i % p := by
        have hps_eq : p ^ s = p ^ (s - i) * p ^ i := by
          rw [← pow_add, show s - i + i = s by omega]
        have h1 : ((m + j) % p ^ s) / p ^ i = ((m + j) / p ^ i) % p ^ (s - i) := by
          rw [hps_eq, mul_comm (p ^ (s - i)) (p ^ i), Nat.mod_mul_right_div_self]
        have hp_dvd : p ∣ p ^ (s - i) := dvd_pow_self p (by omega)
        rw [h1, Nat.mod_mod_of_dvd _ hp_dvd]
      have hcond : p ≤ 2 * ((m + j) / p ^ i % p) := by
        simpa [hdig] using hi'.2
      have hcarry := carry_at_digit hp hcond
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩)
      simpa [two_mul] using hcarry
    have hdc_le : digitCarries p s ((m + j) % p ^ s) ≤
        ((Finset.Ico 1 (Nat.log p ((m + j) + (m + j)) + 1)).filter fun r =>
          p ^ r ≤ (m + j) % p ^ r + (m + j) % p ^ r).card := by
      simpa [digitCarries] using Finset.card_le_card_of_injOn (fun i => i + 1) hmap hinj
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj0, hjL⟩,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmDs, hmN⟩, lt_of_le_of_lt hdc_le hcarries⟩⟩⟩
  have hE_bound : ∀ j ∈ Finset.Icc 1 L,
      ∀ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
        (E j p).card * 9 ^ s ≤ 3 * N * 3 ^ A * 7 ^ s := by
    intro j hj p hpMem
    have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
    have hp : p.Prime := (Finset.mem_filter.mp hpMem).2
    have hpD : p ≤ D := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hpMem).1
      omega
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y < A)
    let f : ℕ → ℕ × ℕ := fun m => ((m + j) / p ^ s, (m + j) % p ^ s)
    have hinj : Set.InjOn f ((E j p) : Set ℕ) := by
      intro m₁ _ m₂ _ heq
      have hc1 : (m₁ + j) / p ^ s = (m₂ + j) / p ^ s := congrArg Prod.fst heq
      have hc2 : (m₁ + j) % p ^ s = (m₂ + j) % p ^ s := congrArg Prod.snd heq
      have h1 := Nat.div_add_mod (m₁ + j) (p ^ s)
      have h2 := Nat.div_add_mod (m₂ + j) (p ^ s)
      have hm_eq : m₁ + j = m₂ + j := by rw [← h1, ← h2, hc1, hc2]
      omega
    have hmap : ∀ m ∈ ((E j p) : Set ℕ),
        f m ∈ (((Finset.range ((N + L) / p ^ s + 1)) ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro m hm
      have hmE := Finset.mem_coe.mp hm
      have hm_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hmE).1
      have hlt_A := (Finset.mem_filter.mp hmE).2
      have hm_le : m + j ≤ N + L := by omega
      have hc_lt : (m + j) / p ^ s < (N + L) / p ^ s + 1 :=
        Nat.lt_succ_of_le (Nat.div_le_div_right hm_le)
      have hy_lt : (m + j) % p ^ s < p ^ s := Nat.mod_lt _ hps_pos
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hlt_A⟩⟩)
    have hcard_le : (E j p).card ≤ ((N + L) / p ^ s + 1) * G.card := by
      simpa [Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
    have hG_bound := digitCarries_filter_card hp (by omega : A ≤ s)
    have hDK : D ^ s + L ≤ 2 * K * (D ^ s + L) := Nat.le_mul_of_pos_left _ (by omega)
    have hps_le_N : p ^ s ≤ N := by
      have h1 : p ^ s ≤ D ^ s := Nat.pow_le_pow_left hpD s
      omega
    have hL_le_N : L ≤ N := by omega
    have hN_mul : ((N + L) / p ^ s + 1) * p ^ s ≤ 3 * N := by
      calc
        ((N + L) / p ^ s + 1) * p ^ s = ((N + L) / p ^ s) * p ^ s + p ^ s := by ring
        _ ≤ (N + L) + p ^ s := Nat.add_le_add_right (Nat.div_mul_le_self (N + L) (p ^ s)) _
        _ ≤ 3 * N := by omega
    calc
      (E j p).card * 9 ^ s ≤ (((N + L) / p ^ s + 1) * G.card) * 9 ^ s :=
        Nat.mul_le_mul_right _ hcard_le
      _ = ((N + L) / p ^ s + 1) * (G.card * 9 ^ s) := by ring
      _ ≤ ((N + L) / p ^ s + 1) * (3 ^ A * 7 ^ s * p ^ s) :=
        Nat.mul_le_mul_left _ hG_bound
      _ = (((N + L) / p ^ s + 1) * p ^ s) * 3 ^ A * 7 ^ s := by ring
      _ ≤ (3 * N) * 3 ^ A * 7 ^ s := by gcongr
      _ = 3 * N * 3 ^ A * 7 ^ s := by ring
  have hHi_card : BadHi.card * 9 ^ s ≤ L * (D + 1) * (3 * N * 3 ^ A * 7 ^ s) := by
    calc
      BadHi.card * 9 ^ s
          ≤ ((Finset.Icc 1 L).biUnion fun j =>
              ((Finset.range (D + 1)).filter Nat.Prime).biUnion (E j)).card * 9 ^ s :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hHi_sub)
      _ ≤ (∑ j ∈ Finset.Icc 1 L,
            ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (E j p).card) * 9 ^ s := by
            refine Nat.mul_le_mul_right _ ?_
            refine Finset.card_biUnion_le.trans ?_
            exact Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.Icc 1 L,
            ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (E j p).card * 9 ^ s := by
            simp [Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 L,
            ∑ _ ∈ (Finset.range (D + 1)).filter Nat.Prime, (3 * N * 3 ^ A * 7 ^ s) := by
            exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => hE_bound j hj p hp
      _ ≤ L * (D + 1) * (3 * N * 3 ^ A * 7 ^ s) := by
            simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc, add_tsub_cancel_right]
            have hP_le : ((Finset.range (D + 1)).filter Nat.Prime).card ≤ D + 1 :=
              (Finset.card_filter_le _ _).trans (by simp)
            calc
              L * (((Finset.range (D + 1)).filter Nat.Prime).card * (3 * N * 3 ^ A * 7 ^ s))
                  ≤ L * ((D + 1) * (3 * N * 3 ^ A * 7 ^ s)) :=
                    Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hP_le)
              _ = L * (D + 1) * (3 * N * 3 ^ A * 7 ^ s) := by ring
  have hHi_bound : 2 * K * BadHi.card ≤ N := by
    have h9 : (2 * K * BadHi.card) * 9 ^ s ≤ N * 9 ^ s := by
      calc
        (2 * K * BadHi.card) * 9 ^ s = 2 * K * (BadHi.card * 9 ^ s) := by ring
        _ ≤ 2 * K * (L * (D + 1) * (3 * N * 3 ^ A * 7 ^ s)) :=
            Nat.mul_le_mul_left (2 * K) hHi_card
        _ = (M * 7 ^ s) * N := by
            dsimp only [M]
            ring
        _ ≤ 9 ^ s * N := Nat.mul_le_mul_right N (mul_seven_pow_le_nine_pow M A)
        _ = N * 9 ^ s := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h9 (pow_pos (by norm_num : 0 < 9) s)
  have h2K : 2 * (K * Bad.card) ≤ 2 * N := by
    calc
      2 * (K * Bad.card) = 2 * K * BadLo.card + 2 * K * BadHi.card := by
        rw [← mul_assoc, hBad_split, mul_add]
      _ ≤ N + N := Nat.add_le_add hLo_bound hHi_bound
      _ = 2 * N := by ring
  exact Nat.le_of_mul_le_mul_left h2K (by norm_num)
