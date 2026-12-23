import FormalConjectures.ErdosProblems.«441»
import Mathlib.NumberTheory.Primorial

section
open Finset Filter Erdos441 Real

private def aq (d : ℕ) := 4 * primorial (2 * d - 1)
private lemma bf (d : ℕ) : 0 < aq d := Nat.mul_pos (by decide) (primorial_pos _)
private lemma bg {d : ℕ} (hd : 2 ≤ d) : 4 * d ≤ aq d :=
  Nat.mul_le_mul_left _ ((show d ≤ 2 * d - 1 by omega).trans le_primorial_self)
private lemma an {p d : ℕ} (hp : p.Prime) (h : p ≤ 2 * d - 1) : p ∣ aq d :=
  dvd_mul_of_dvd_right (hp.dvd_primorial_iff.2 h) _

private def bk : ℕ → ℕ
  | 0 => 2
  | n + 1 => bk n + aq (bk n)

private lemma ar : StrictMono bk := strictMono_nat_of_lt_succ fun _ => Nat.lt_add_of_pos_right (bf _)
private lemma ba : ∀ n, 2 ∣ bk n
  | 0 => by decide
  | n + 1 => dvd_add (ba n) (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
private lemma bt (n : ℕ) : 2 ≤ bk n := ar.monotone n.zero_le

private def bj (n : ℕ) := aq (bk n) - bk n
private def bi (n : ℕ) := 2 * bj n ^ 2

private lemma ao (n : ℕ) : 3 * bk n ≤ bj n ∧ bj n + bk n = aq (bk n) := by
  have := bg (bt n); unfold bj; omega

private lemma ai {p i n : ℕ} (hp : p.Prime) (hpi : p ≤ 2 * bk i - 1) (hin : i ≤ n) : p ∣ bj n + bk i := by
  have hac : bk n ≡ bk i [MOD p] := by
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n h hm =>
      have := ar.monotone h
      simpa [bk] using hm.add (Nat.modEq_zero_iff_dvd.2 (an hp (show p ≤ 2 * bk n - 1 by omega)))
  have := ar.monotone hin
  rw [← Nat.modEq_zero_iff_dvd]
  exact (hac.add_left _).symm.trans (Nat.modEq_zero_iff_dvd.2 ((ao n).2 ▸ an hp (by omega)))

private lemma aa {a b D N : ℕ} (ha : 0 < a) (hDa : D ∣ a) (hDb : D ∣ b) (hprod : a * b ≤ D * N) (hD : 0 < D) : a.lcm b ≤ N := by
  have h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha) (Nat.dvd_gcd hDa hDb)
  have := Nat.gcd_mul_lcm a b; nlinarith [Nat.mul_le_mul_right (a.lcm b) h]

private lemma af {k a : ℕ} (h : a ∈ erdosConstruction (2 * k ^ 2)) : ∃ b, 1 ≤ b ∧ b ≤ k ∧ a ∣ 2 * b := by
  simp only [erdosConstruction, mem_filter, mem_Icc] at h
  rcases h with ⟨⟨ha, _⟩, h | ⟨⟨b, rfl⟩, h⟩⟩
  · exact ⟨a, ha, by nlinarith, dvd_mul_left _ _⟩
  · exact ⟨b, by omega, by nlinarith, dvd_rfl⟩

private lemma ad {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v) (ha : a ∣ 2 * u) (hb : b ∣ 2 * v) : a.lcm b ≤ 2 * u.lcm v := by
  rw [← Nat.lcm_mul_left]; exact Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (lcm_dvd_lcm ha hb)

private lemma aw {n i a : ℕ} (hi : i ≤ n) (ha : a ∈ erdosConstruction (bi n)) : (2 * (bj n + bk i)).lcm a ≤ bi n := by
  obtain ⟨b, hb, hbk, hab⟩ := af ha
  have := bt n; have := (ao n).1; have := bt i
  have := (Nat.mul_le_mul_left 3 (ar.monotone hi)).trans (ao n).1
  apply (ad (by omega) hb dvd_rfl hab).trans; apply Nat.mul_le_mul_left
  by_cases h : b + bk i ≤ bj n
  · exact (Nat.lcm_le_mul (by omega) (by omega)).trans (by nlinarith [Nat.mul_le_mul_left (bj n + bk i) h])
  · obtain ⟨p, hp, hdiv⟩ := (bj n + bk i - b).exists_prime_and_dvd (by omega)
    have := Nat.le_of_dvd (by omega) hdiv
    have hp₁ := ai hp (by omega) hi
    have h := Nat.dvd_sub hp₁ hdiv
    rw [show bj n + bk i - (bj n + bk i - b) = b by omega] at h
    refine aa (by omega) hp₁ h ?_ hp.pos
    nlinarith [Nat.mul_le_mul (show bj n + bk i ≤ 2 * bj n by omega) hbk, Nat.mul_le_mul_right (bj n ^ 2) hp.two_le]

private lemma ah (n : ℕ) : #(erdosConstruction (bi n)) + (n + 1) ≤ g (bi n) := by
  let bl := (range (n + 1)).image fun i => 2 * (bj n + bk i)
  have hax : #bl = n + 1 := by
    rw [card_image_of_injective _ fun i j (h : 2 * (bj n + bk i) = 2 * (bj n + bk j)) => ar.injective (by omega), card_range]
  have haj : Disjoint (erdosConstruction (bi n)) bl := disjoint_left.2 fun a ha hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx; obtain ⟨b, _, hb, h⟩ := af ha
    have := Nat.le_of_dvd (by omega) h; have := bt i; omega
  unfold g
  apply le_csSup ⟨bi n, by rintro k ⟨S, hS, _, rfl⟩; simpa using card_le_card hS⟩
  refine ⟨erdosConstruction (bi n) ∪ bl, fun a ha => ?_, fun a ha b hb => ?_, by rw [card_union_of_disjoint haj, hax]⟩
  · rcases mem_union.1 ha with h | h
    · exact (mem_filter.1 h).1
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      have hd := ar.monotone (show i ≤ n by have := mem_range.1 hi; omega)
      have := (ao n).1; have := bt n; rw [mem_Icc, bi]; constructor <;> nlinarith
  · simp only [bl, mem_union, mem_image, mem_range] at ha hb
    rcases ha with ha | ⟨i, hi, rfl⟩ <;> rcases hb with hb | ⟨j, hj, rfl⟩
    · obtain ⟨u, hu0, hu, hua⟩ := af ha; obtain ⟨v, hv0, hv, hvb⟩ := af hb
      exact (ad hu0 hv0 hua hvb).trans (Nat.mul_le_mul_left 2 ((Nat.lcm_le_mul (by omega) (by omega)).trans (by nlinarith)))
    · rw [Nat.lcm_comm]; exact aw (by omega) ha
    · exact aw (by omega) hb
    · rw [bi, Nat.lcm_mul_left]; apply Nat.mul_le_mul_left
      have h₁ := ar.monotone (show i ≤ n by omega); have h₂ := ar.monotone (show j ≤ n by omega)
      have h3 := (ao n).1; have := bt n
      have au : 2 ∣ bj n := Nat.dvd_sub (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) (ba n)
      refine aa (D := 2) (by omega) (dvd_add au (ba i)) (dvd_add au (ba j)) ?_ (by decide)
      nlinarith [Nat.mul_le_mul h₁ h₂]

private noncomputable def bm : ℕ → ℝ
  | 0 => 1
  | n + 1 => exp (bm n)

private lemma al {x : ℝ} {h : ℕ} (hx : x ≤ bm h) : ∃ k ≤ h, log^[k] x ≤ 1 := by
  induction h generalizing x with
  | zero => exact ⟨0, le_rfl, hx⟩
  | succ h ih =>
    by_cases xle : x ≤ 1
    · exact ⟨0, by omega, xle⟩
    obtain ⟨k, hk, hw⟩ := ih ((log_le_iff_le_exp (by linarith)).2 hx)
    exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

private lemma be (d : ℕ) (hd : 2 ≤ d) : log (aq d) ≤ 4 * d * log 2 := by
  have h : aq d ≤ 2 ^ (4 * d) := (Nat.mul_le_mul_left 4 (primorial_le_four_pow _)).trans_eq
    (by rw [← pow_succ', show 4 * d = 2 * (2 * d - 1 + 1) by omega, pow_mul]; norm_num)
  have := log_le_log (by exact_mod_cast bf d) (show (aq d : ℝ) ≤ 2 ^ (4 * d) by exact_mod_cast h)
  rw [log_pow] at this; push_cast at this; linarith

private lemma ap : log 12 < 2.6 := by
  rw [show (12 : ℝ) = 8 * (3 / 2) by norm_num, log_mul (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
  linarith only [log_two_lt_d9, log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]

private lemma ab (n : ℕ) : log (6 * bk n) ≤ bm (n + 1) := by
  induction n with
  | zero => norm_num [bk, bm]; linarith [ap, exp_one_gt_d9]
  | succ n ih =>
    have hd := bt n; have := bt (n + 1)
    have h := log_le_log (by positivity) (show (6 * bk (n + 1) : ℝ) ≤ 12 * aq (bk n) by
      exact_mod_cast (show 6 * bk (n + 1) ≤ 12 * aq (bk n) by have := bg hd; change 6 * (bk n + aq (bk n)) ≤ _; omega))
    rw [log_mul (x := 12) (by norm_num) (by exact_mod_cast (bf _).ne')] at h
    have := be _ hd; have : (2 : ℝ) ≤ bk n := by exact_mod_cast hd
    exact (by nlinarith [ap, log_two_lt_d9] : log (6 * bk (n + 1)) ≤ 6 * bk n).trans ((le_exp_log _).trans (exp_le_exp.2 ih))

theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.chen_dai_infinitely_often :=
  frequently_atTop.2 fun N => ⟨bi N, by
    have := (ao N).1; have : N ≤ bk N := ar.id_le N; unfold bi; nlinarith, by
    have hn := bt N; have := (ao N).1
    have hk : 0 < (bj N : ℝ) := by exact_mod_cast (show 0 < bj N by omega)
    have h := (log_le_log hk (show (bj N : ℝ) ≤ aq (bk N) by exact_mod_cast Nat.sub_le _ _)).trans (be _ hn)
    have : (2 : ℝ) ≤ bk N := by exact_mod_cast hn
    have hbd : log (bi N) ≤ 6 * bk N := by unfold bi; push_cast; rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; nlinarith [log_two_lt_d9]
    obtain ⟨k, hk, hw⟩ := al (h := N + 3) ((le_exp_log _).trans (exp_le_exp.2 (hbd.trans ((le_exp_log _).trans (exp_le_exp.2 (ab N))))))
    have : iteratedLog (bi N) ≤ N + 3 := (Nat.sInf_le hw).trans hk; have := ah N; omega⟩

end
