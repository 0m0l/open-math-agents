-- Credit: @MBimrose
import OMAReductions.R_oeis_a007618_R1

/-!
# `oeis-a007618.R1.H2.R2`: exit-root decomposition of `R1.H2`

This file reduces `OMA.R_oeis_a007618_R1.H2` to two new hypotheses about the
exit-root forest of the digital-sum map `step n = n + s₁₀(n)` on `[1, 10^e]`.

For positive `b ≤ 10^e`, `exitRoot (10^e) b` is `10^e - L`, where `L ≤ 10^e` is
the last term of the forward orbit of `b` that is at most `10^e`.  The key
equivalence is that two positive starts `a,b ≤ 10^e` merge at some value
`≤ 10^e` if and only if they have the same exit root.

The two hypotheses split root uniqueness into its positive-root and zero-root
parts:

* `H1`: for some degree `d ≥ 2` and cutoff, at most one positive exit root has
  a deep admissible ancestor `b` with `b + e^d ≤ 10^e`.
* `H2`: for some degree `d ≥ 2` and cutoff, the zero and positive exit roots do
  not coexist among deep admissible ancestors.

The bridge proves that `H1 → H2 → R1.H2` by exit-root uniqueness and merging.
The file also proves unconditionally that degree `1` is impossible for the
one-start-to-orbit-5 form of `H2`, hence that `R1.H2` can equivalently be
stated with `2 ≤ degree`.
-/

namespace OMA.R_oeis_a007618_R1_H2_R2

open Classical

/-- Sum of the base-10 digits of `n`. -/
private abbrev digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- The A007618 forward map `n ↦ n + s₁₀(n)`. -/
private abbrev step (n : ℕ) : ℕ := n + digitSum n

/-! ## Elementary monotonicity of `step` on positive integers -/

private lemma list_sum_le_nine_mul_length (L : List ℕ) (h : ∀ x ∈ L, x < 10) :
    L.sum ≤ 9 * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
      have ha : a ≤ 9 := by
        have := h a (List.mem_cons_self ..)
        omega
      have ht : ∀ x ∈ t, x < 10 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have iht := ih ht
      rw [List.sum_cons, List.length_cons, Nat.mul_succ]
      omega

private lemma digitSum_le_nine_mul_length (n : ℕ) :
    digitSum n ≤ 9 * (Nat.digits 10 n).length :=
  list_sum_le_nine_mul_length (Nat.digits 10 n)
    (fun _ hx => Nat.digits_lt_base (by norm_num) hx)

private lemma digitSum_le_nine_mul_exp {e n : ℕ} (hn : n < 10 ^ e) :
    digitSum n ≤ 9 * e := by
  have hlen : (Nat.digits 10 n).length ≤ e :=
    (Nat.digits_length_le_iff (by norm_num) n).mpr hn
  exact (digitSum_le_nine_mul_length n).trans (Nat.mul_le_mul_left 9 hlen)

private lemma list_sum_pos_of_mem_pos (L : List ℕ) {x : ℕ}
    (hx : x ∈ L) (hxp : 0 < x) : 0 < L.sum := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have ht := ih hmem
        omega

private lemma digitSum_pos {n : ℕ} (hn : 0 < n) : 0 < digitSum n := by
  have hne : (Nat.digits 10 n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 hn.ne'
  exact list_sum_pos_of_mem_pos (Nat.digits 10 n) (List.getLast_mem hne)
    (Nat.pos_of_ne_zero hlast)

private lemma step_gt_self {n : ℕ} (hn : 0 < n) : n < step n := by
  have hs : 0 < digitSum n := digitSum_pos hn
  dsimp [step]
  omega

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < step n :=
  lt_trans hn (step_gt_self hn)

private lemma step_ge_succ {n : ℕ} (hn : 0 < n) : n + 1 ≤ step n := by
  have hs : 0 < digitSum n := digitSum_pos hn
  dsimp [step]
  omega

private lemma iterate_pos (t n : ℕ) (hn : 0 < n) : 0 < step^[t] n := by
  induction t with
  | zero => simpa using hn
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact step_pos ih

private lemma iterate_ge_add (t n : ℕ) (hn : 0 < n) : n + t ≤ step^[t] n := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hpos : 0 < step^[t] n := iterate_pos t n hn
      have h1 : step^[t] n + 1 ≤ step (step^[t] n) := step_ge_succ hpos
      omega

private lemma iterate_ge_self (t n : ℕ) (hn : 0 < n) : n ≤ step^[t] n := by
  have h := iterate_ge_add t n hn
  omega

private lemma iterate_le_iterate {n a b : ℕ} (hn : 0 < n) (hab : a ≤ b) :
    step^[a] n ≤ step^[b] n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  have hb : b = d + a := by omega
  rw [hb, Function.iterate_add_apply]
  exact iterate_ge_self d (step^[a] n) (iterate_pos a n hn)

/-! ## Exit roots -/

private lemma exitRoot_exists {M b : ℕ} (hb : 0 < b) (hbM : b ≤ M) :
    ∃ R : ℕ, ∃ s : ℕ, step^[s] b = M - R ∧ M < step (M - R) := by
  have hex : ∃ t : ℕ, M < step^[t] b := by
    refine ⟨M + 1, ?_⟩
    have h := iterate_ge_add (M + 1) b hb
    omega
  let t := Nat.find (p := fun t => M < step^[t] b) hex
  have ht_spec : M < step^[t] b := Nat.find_spec (p := fun t => M < step^[t] b) hex
  have ht_pos : 0 < t := by
    by_contra hnot
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_spec
    simp only [Function.iterate_zero, id_eq] at ht_spec
    omega
  let s := t - 1
  have hts : t = s + 1 := by dsimp [s]; omega
  have hle : step^[s] b ≤ M := by
    by_contra hnot
    have hgt : M < step^[s] b := by omega
    exact Nat.find_min (p := fun t => M < step^[t] b) hex (by dsimp [s]; omega) hgt
  have hstep_gt : M < step (step^[s] b) := by
    have := ht_spec
    rw [hts, Function.iterate_succ_apply'] at this
    exact this
  refine ⟨M - step^[s] b, s, ?_, ?_⟩
  · omega
  · have hR : M - (M - step^[s] b) = step^[s] b := by omega
    rwa [hR]

/-- `exitRoot M b = M - L`, where `L` is the last term `≤ M` on the forward
orbit of `b`.  (For `b = 0` or `b > M` this definition is not used.) -/
private noncomputable def exitRoot (M b : ℕ) : ℕ := by
  classical
  exact if h : ∃ R : ℕ, ∃ s : ℕ, step^[s] b = M - R ∧ M < step (M - R) then
    Classical.choose h else 0

private lemma exitRoot_spec {M b : ℕ} (hb : 0 < b) (hbM : b ≤ M) :
    ∃ s : ℕ, step^[s] b = M - exitRoot M b ∧ M < step (M - exitRoot M b) := by
  have h := exitRoot_exists (M := M) (b := b) hb hbM
  dsimp [exitRoot]
  rw [dif_pos h]
  exact Classical.choose_spec h

private lemma exitRoot_spec_unique {M b R s : ℕ} (hb : 0 < b)
    (h : step^[s] b = M - R ∧ M < step (M - R)) :
    R = exitRoot M b := by
  have hbM : b ≤ M := by
    have hle : b ≤ step^[s] b := iterate_ge_self s b hb
    have h2 : M - R ≤ M := Nat.sub_le M R
    omega
  obtain ⟨s0, h0, h0gt⟩ := exitRoot_spec (M := M) (b := b) hb hbM
  rcases lt_trichotomy s s0 with hlt | heq | hgt
  · have hmono : step^[s + 1] b ≤ step^[s0] b := iterate_le_iterate hb (by omega)
    have hstep : step^[s + 1] b = step (M - R) := by
      rw [Function.iterate_succ_apply', h.1]
    have hbig : M < step^[s0] b := by
      have h1 : M < step^[s + 1] b := by rw [hstep]; exact h.2
      exact lt_of_lt_of_le h1 hmono
    rw [h0] at hbig
    exact absurd hbig (not_lt.mpr (Nat.sub_le M _))
  · subst heq
    have heqval : M - R = M - exitRoot M b := by rw [← h.1, h0]
    have hRpos : 0 < M - R := by
      have hp := iterate_pos s b hb
      rwa [h.1] at hp
    have h0pos : 0 < M - exitRoot M b := by
      have hp := iterate_pos s b hb
      rwa [h0] at hp
    omega
  · have hmono : step^[s0 + 1] b ≤ step^[s] b := iterate_le_iterate hb (by omega)
    have hstep : step^[s0 + 1] b = step (M - exitRoot M b) := by
      rw [Function.iterate_succ_apply', h0]
    have hbig : M < step^[s] b := by
      have h1 : M < step^[s0 + 1] b := by rw [hstep]; exact h0gt
      exact lt_of_lt_of_le h1 hmono
    have hleM : step^[s] b ≤ M := by rw [h.1]; exact Nat.sub_le M R
    exact absurd hbig (not_lt.mpr hleM)

/-- Two positive starts below `M` merge at a value `≤ M` iff they have the
same exit root. -/
private lemma exitRoot_eq_iff_merge {M a b : ℕ} (ha : 0 < a) (haM : a ≤ M)
    (hb : 0 < b) (hbM : b ≤ M) :
    exitRoot M a = exitRoot M b ↔
      ∃ i j : ℕ, step^[i] a = step^[j] b ∧ step^[j] b ≤ M := by
  constructor
  · intro hroot
    obtain ⟨sa, hsa, _⟩ := exitRoot_spec (M := M) (b := a) ha haM
    obtain ⟨sb, hsb, _⟩ := exitRoot_spec (M := M) (b := b) hb hbM
    refine ⟨sa, sb, ?_, ?_⟩
    · rw [hsa, hsb, hroot]
    · rw [hsb]; exact Nat.sub_le M _
  · rintro ⟨i, j, heq, hle⟩
    obtain ⟨sa, hsa, hsa_gt⟩ := exitRoot_spec (M := M) (b := a) ha haM
    -- transfer the terminal description of `a` to the common value
    have hv_pos : 0 < step^[j] b := iterate_pos j b hb
    have hvM : step^[j] b ≤ M := hle
    -- first show `i ≤ sa`; otherwise `step^[i] a > M`
    have hilt : i ≤ sa := by
      by_contra hnot
      have hle' : sa + 1 ≤ i := by omega
      have hmono : step^[sa + 1] a ≤ step^[i] a := iterate_le_iterate ha hle'
      have hbig : M < step^[sa + 1] a := by
        rw [Function.iterate_succ_apply']
        -- step^[sa] a = M - exitRoot M a
        rw [hsa]
        exact hsa_gt
      have hleM : step^[i] a ≤ M := by rw [heq]; exact hle
      omega
    -- now `exitRoot M a` is a terminal value for `step^[j] b`
    let s := sa - i
    have hsi : i + s = sa := by dsimp [s]; omega
    have hA : step^[s] (step^[j] b) = M - exitRoot M a := by
      rw [← heq]
      have hcomm : step^[s] (step^[i] a) = step^[s + i] a := by
        rw [Function.iterate_add_apply]
      rw [hcomm]
      have hsum : s + i = sa := by omega
      rw [hsum, hsa]
    -- uniqueness gives the same root for `b`
    have hspec_b : step^[j + s] b = M - exitRoot M a ∧
        M < step (M - exitRoot M a) := by
      constructor
      · rw [Nat.add_comm, Function.iterate_add_apply, hA]
      · exact hsa_gt
    have hRb : exitRoot M a = exitRoot M b := by
      have := exitRoot_spec_unique (M := M) (b := b) (R := exitRoot M a)
        (s := j + s) hb hspec_b
      exact this
    exact hRb

/-! ## The exit-root decomposition of `R1.H2` -/

/-- A positive `R` is a deep exit root at `(e,d)` if some admissible positive
`b` with `b + e^d ≤ 10^e` has exit root `R` at `10^e`. -/
private def DeepRoot (e d R : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ b % 3 ≠ 0 ∧ b + e ^ d ≤ 10 ^ e ∧ exitRoot (10 ^ e) b = R

private lemma pow_mono_exp {e d1 d2 : ℕ} (he : 0 < e) (hd : d1 ≤ d2) : e ^ d1 ≤ e ^ d2 :=
  Nat.pow_le_pow_right he hd

/-- At most one positive exit root has a deep admissible ancestor. -/
def H1 : Prop :=
  ∃ degree : ℕ, 2 ≤ degree ∧ ∃ cutoff : ℕ, ∀ e > cutoff, ∀ R1 R2 : ℕ,
    0 < R1 → 0 < R2 → DeepRoot e degree R1 → DeepRoot e degree R2 → R1 = R2

/-- Zero exit-root and positive exit-root deep branches do not coexist. -/
def H2 : Prop :=
  ∃ degree : ℕ, 2 ≤ degree ∧ ∃ cutoff : ℕ, ∀ e > cutoff, ∀ R1 R2 : ℕ,
    DeepRoot e degree R1 → DeepRoot e degree R2 → (R1 = 0 ↔ R2 = 0)

/-- `H1` and `H2` together imply the original pair-merging hypothesis `R1.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a007618_R1.H2 := by
  intro h1 h2
  obtain ⟨d1, hd1, c1, hc1⟩ := h1
  obtain ⟨d2, hd2, c2, hc2⟩ := h2
  let d := max d1 d2
  have hdpos : 0 < d := by omega
  refine ⟨d, hdpos, max c1 c2, ?_⟩
  intro e he a b ha ha3 hb hb3 hgap
  have he1 : c1 < e := by omega
  have he2 : c2 < e := by omega
  have hepos : 0 < e := by omega
  have haM : a ≤ 10 ^ e := by
    have hpow : 0 ≤ e ^ d := Nat.zero_le _
    omega
  have hbM : b ≤ 10 ^ e := by
    have hpow : 0 ≤ e ^ d := Nat.zero_le _
    omega
  have hgap_a : a + e ^ d ≤ 10 ^ e := by
    have hab : a ≤ max a b := le_max_left _ _
    omega
  have hgap_b : b + e ^ d ≤ 10 ^ e := by
    have hba : b ≤ max a b := le_max_right _ _
    omega
  have hda1 : DeepRoot e d1 (exitRoot (10 ^ e) a) := by
    refine ⟨a, ha, ha3, ?_, rfl⟩
    have hp := pow_mono_exp (e := e) hepos (d1 := d1) (d2 := d) (le_max_left _ _)
    omega
  have hdb1 : DeepRoot e d1 (exitRoot (10 ^ e) b) := by
    refine ⟨b, hb, hb3, ?_, rfl⟩
    have hp := pow_mono_exp (e := e) hepos (d1 := d1) (d2 := d) (le_max_left _ _)
    omega
  have hda2 : DeepRoot e d2 (exitRoot (10 ^ e) a) := by
    refine ⟨a, ha, ha3, ?_, rfl⟩
    have hp := pow_mono_exp (e := e) hepos (d1 := d2) (d2 := d) (le_max_right _ _)
    omega
  have hdb2 : DeepRoot e d2 (exitRoot (10 ^ e) b) := by
    refine ⟨b, hb, hb3, ?_, rfl⟩
    have hp := pow_mono_exp (e := e) hepos (d1 := d2) (d2 := d) (le_max_right _ _)
    omega
  let Ra := exitRoot (10 ^ e) a
  let Rb := exitRoot (10 ^ e) b
  have hroot : Ra = Rb := by
    by_cases hRa : Ra = 0
    · have hRb : Rb = 0 := (hc2 e he2 Ra Rb hda2 hdb2).mp hRa
      rw [hRa, hRb]
    · have hRapos : 0 < Ra := Nat.pos_of_ne_zero hRa
      have hRbne : Rb ≠ 0 := fun hRb0 => hRa ((hc2 e he2 Ra Rb hda2 hdb2).mpr hRb0)
      have hRbpos : 0 < Rb := Nat.pos_of_ne_zero hRbne
      exact hc1 e he1 Ra Rb hRapos hRbpos hda1 hdb1
  have hmerge := (exitRoot_eq_iff_merge (M := 10 ^ e) (a := a) (b := b)
    ha haM hb hbM).mp hroot
  simpa [step, digitSum] using hmerge

/-! ## Degree `1` is impossible (one whole case of `R1.H2`) -/

private lemma digitSum_decimal (d q : ℕ) (hd : d < 10) :
    digitSum (d + 10 * q) = d + digitSum q := by
  by_cases h0 : d + 10 * q = 0
  · have hd0 : d = 0 := by omega
    have hq0 : q = 0 := by omega
    simp [digitSum, hd0, hq0]
  · unfold digitSum
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < d + 10 * q)]
    have hm : (d + 10 * q) % 10 = d := by omega
    have hq : (d + 10 * q) / 10 = q := by omega
    rw [hm, hq, List.sum_cons]

private lemma digitSum_ten_pow_sub_one_sub (e : ℕ) :
    ∀ n : ℕ, n < 10 ^ e → digitSum (10 ^ e - 1 - n) = 9 * e - digitSum n := by
  induction e with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp [digitSum]
  | succ e ih =>
      intro n hn
      let d := n % 10
      let q := n / 10
      have hd : d < 10 := Nat.mod_lt n (by norm_num)
      have hn_eq : n = d + 10 * q := by
        dsimp [d, q]
        exact (Nat.mod_add_div n 10).symm
      have hq : q < 10 ^ e := by
        have hlt : n < 10 * 10 ^ e := by
          rw [pow_succ'] at hn
          exact hn
        exact Nat.div_lt_of_lt_mul hlt
      let m := 10 ^ e - 1 - q
      have hm_lt : m < 10 ^ e := by
        have hqle : q ≤ 10 ^ e - 1 := by omega
        dsimp [m]
        omega
      have hN : 10 ^ (e + 1) - 1 - n = (9 - d) + 10 * m := by
        rw [pow_succ']
        dsimp [m]
        omega
      have hbound : digitSum q ≤ 9 * e := digitSum_le_nine_mul_exp hq
      rw [hN, digitSum_decimal (9 - d) m (by omega)]
      dsimp [m]
      rw [ih q hq, hn_eq, digitSum_decimal d q hd]
      omega

private lemma digitSum_ten_pow_sub {e D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ 10 ^ e) :
    digitSum (10 ^ e - D) = 9 * e - digitSum (D - 1) := by
  have hn : D - 1 < 10 ^ e := by omega
  have h := digitSum_ten_pow_sub_one_sub e (D - 1) hn
  have heq : 10 ^ e - 1 - (D - 1) = 10 ^ e - D := by omega
  rw [heq] at h
  exact h

private lemma digitSum_le_self (n : ℕ) : digitSum n ≤ n :=
  Nat.digit_sum_le 10 n

private lemma ten_pow_mod_three (e : ℕ) : 10 ^ e % 3 = 1 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_window_bound : ∀ e : ℕ, 10 ≤ e → 2 * e + 5 ≤ 10 ^ e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
      calc
        2 * (e + 1) + 5 ≤ 10 * (2 * e + 5) := by omega
        _ ≤ 10 * 10 ^ e := Nat.mul_le_mul_left 10 ih
        _ = 10 ^ (e + 1) := by rw [pow_succ]; ring

private lemma candidate_props {e D : ℕ} (he : 10 ≤ e) (hDlo : e ≤ D)
    (hDhi : D ≤ 2 * e) (hDmod : D % 3 ≠ 1) :
    0 < 10 ^ e - D ∧ (10 ^ e - D) % 3 ≠ 0 ∧
      max 5 (10 ^ e - D) + e ≤ 10 ^ e := by
  have hbound := pow_window_bound e he
  have hDle : D ≤ 10 ^ e := by omega
  have hb5 : 5 ≤ 10 ^ e - D := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hbmod
    have h1 : (10 ^ e - D + D) % 3 = 1 := by
      rw [Nat.sub_add_cancel hDle, ten_pow_mod_three e]
    rw [Nat.add_mod, hbmod] at h1
    simp only [zero_add] at h1
    have hmodlt : D % 3 < 3 := Nat.mod_lt D (by norm_num)
    omega
  · rw [max_eq_right hb5]
    omega

private lemma exists_two_candidates {e : ℕ} (he : 10 ≤ e) :
    ∃ D1 D2 : ℕ,
      e ≤ D1 ∧ D1 ≤ 2 * e ∧ D1 % 3 ≠ 1 ∧
      e ≤ D2 ∧ D2 ≤ 2 * e ∧ D2 % 3 ≠ 1 ∧ D1 ≠ D2 := by
  have hmod := Nat.mod_lt e (by norm_num : 0 < 3)
  have hcases : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · refine ⟨e, e + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals omega
  · refine ⟨e + 1, e + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals omega
  · refine ⟨e, e + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals omega

private lemma step_gt_ten_pow {e D : ℕ} (he : 10 ≤ e) (hDlo : e ≤ D)
    (hDhi : D ≤ 2 * e) : 10 ^ e < step (10 ^ e - D) := by
  have hbound := pow_window_bound e he
  have hDle : D ≤ 10 ^ e := by omega
  have hDpos : 1 ≤ D := by omega
  have hcomp := digitSum_ten_pow_sub (e := e) (D := D) hDpos hDle
  have hself := digitSum_le_self (D - 1)
  dsimp [step]
  rw [hcomp]
  omega

private lemma orbit_term_of_merge {e D : ℕ} (he : 10 ≤ e) (hDlo : e ≤ D)
    (hDhi : D ≤ 2 * e)
    (hmerge : ∃ i j : ℕ,
      step^[i] 5 = step^[j] (10 ^ e - D) ∧ step^[j] (10 ^ e - D) ≤ 10 ^ e) :
    ∃ i : ℕ, step^[i] 5 = 10 ^ e - D := by
  rcases hmerge with ⟨i, j, heq, hle⟩
  have hbpos : 0 < 10 ^ e - D := by
    have hbound := pow_window_bound e he
    omega
  have hstepgt := step_gt_ten_pow (e := e) (D := D) he hDlo hDhi
  have hj0 : j = 0 := by
    by_contra hj
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hge : step (10 ^ e - D) ≤ step^[j] (10 ^ e - D) := by
      rw [hk, Function.iterate_succ_apply]
      exact iterate_ge_self k (step (10 ^ e - D)) (step_pos hbpos)
    omega
  refine ⟨i, ?_⟩
  rw [heq, hj0]
  simp

private lemma orbit_interval_spacing {e x y : ℕ} (he : 10 ≤ e)
    (hxlo : 10 ^ e - 2 * e ≤ x) (hxhi : x ≤ 10 ^ e - e)
    (_hylo : 10 ^ e - 2 * e ≤ y) (hyhi : y ≤ 10 ^ e - e)
    (hxorb : ∃ i, step^[i] 5 = x) (hyorb : ∃ k, step^[k] 5 = y)
    (hxy : x < y) : False := by
  let D := 10 ^ e - x
  have hDlo : e ≤ D := by dsimp [D]; omega
  have hDhi : D ≤ 2 * e := by dsimp [D]; omega
  have hDle : D ≤ 10 ^ e := by omega
  have hDpos : 1 ≤ D := by omega
  have hcomp := digitSum_ten_pow_sub (e := e) (D := D) hDpos hDle
  have hself := digitSum_le_self (D - 1)
  have hxsum : e < digitSum x := by
    have hx_eq : x = 10 ^ e - D := by dsimp [D]; omega
    rw [hx_eq, hcomp]
    omega
  have hxstep : x + e < step x := by
    dsimp [step]
    omega
  obtain ⟨i, hi⟩ := hxorb
  obtain ⟨k, hk⟩ := hyorb
  have hik : i < k := by
    by_contra hnot
    have hki : k ≤ i := by omega
    have hmono : step^[k] 5 ≤ step^[i] 5 := iterate_le_iterate (by norm_num) hki
    rw [hk, hi] at hmono
    omega
  obtain ⟨m, hm⟩ : ∃ m, k = m + i := ⟨k - i, by omega⟩
  have hmpos : 1 ≤ m := by omega
  have hxpos : 0 < x := by
    have h5 : 5 ≤ step^[i] 5 := iterate_ge_self i 5 (by norm_num)
    rw [hi] at h5
    omega
  have hy_eq : y = step^[m] x := by
    rw [← hk, hm, Function.iterate_add_apply, hi]
  have hstep_le : step x ≤ step^[m] x := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hr, Function.iterate_succ_apply]
    exact iterate_ge_self r (step x) (step_pos hxpos)
  have hy_ge : step x ≤ y := by
    rw [hy_eq]
    exact hstep_le
  omega

/-- Instance `degree = 1` of `OMA.R_oeis_a007618_R1.H2` is unconditionally false. -/
theorem not_h2_degree_one :
    ¬ ∃ cutoff : ℕ, ∀ e > cutoff, ∀ a b : ℕ,
      0 < a → a % 3 ≠ 0 → 0 < b → b % 3 ≠ 0 →
      max a b + e ^ 1 ≤ 10 ^ e →
      ∃ i j : ℕ, step^[i] a = step^[j] b ∧ step^[j] b ≤ 10 ^ e := by
  rintro ⟨cutoff, hcut⟩
  let e := max cutoff 9 + 1
  have he_cut : cutoff < e := by dsimp [e]; omega
  have he10 : 10 ≤ e := by dsimp [e]; omega
  have hbound := pow_window_bound e he10
  obtain ⟨D1, D2, hD1lo, hD1hi, hD1mod, hD2lo, hD2hi, hD2mod, hD12⟩ :=
    exists_two_candidates (e := e) he10
  let b1 := 10 ^ e - D1
  let b2 := 10 ^ e - D2
  have h1 := candidate_props (e := e) (D := D1) he10 hD1lo hD1hi hD1mod
  have h2 := candidate_props (e := e) (D := D2) he10 hD2lo hD2hi hD2mod
  have hb1pos : 0 < b1 := h1.1
  have hb1mod : b1 % 3 ≠ 0 := h1.2.1
  have hb1win : max 5 b1 + e ≤ 10 ^ e := h1.2.2
  have hb2pos : 0 < b2 := h2.1
  have hb2mod : b2 % 3 ≠ 0 := h2.2.1
  have hb2win : max 5 b2 + e ≤ 10 ^ e := h2.2.2
  have hb1gap : max 5 b1 + e ^ 1 ≤ 10 ^ e := by simpa using hb1win
  have hb2gap : max 5 b2 + e ^ 1 ≤ 10 ^ e := by simpa using hb2win
  have hm1 := hcut e he_cut 5 b1 (by decide) (by decide) hb1pos hb1mod hb1gap
  have hm2 := hcut e he_cut 5 b2 (by decide) (by decide) hb2pos hb2mod hb2gap
  have horb1 : ∃ i, step^[i] 5 = b1 :=
    orbit_term_of_merge (e := e) (D := D1) he10 hD1lo hD1hi (by simpa [b1] using hm1)
  have horb2 : ∃ i, step^[i] 5 = b2 :=
    orbit_term_of_merge (e := e) (D := D2) he10 hD2lo hD2hi (by simpa [b2] using hm2)
  have hb1lo : 10 ^ e - 2 * e ≤ b1 := by dsimp [b1]; omega
  have hb1hi : b1 ≤ 10 ^ e - e := by dsimp [b1]; omega
  have hb2lo : 10 ^ e - 2 * e ≤ b2 := by dsimp [b2]; omega
  have hb2hi : b2 ≤ 10 ^ e - e := by dsimp [b2]; omega
  have hb12 : b1 ≠ b2 := by
    dsimp [b1, b2]
    omega
  rcases lt_or_gt_of_ne hb12 with hlt | hgt
  · exact orbit_interval_spacing (e := e) he10 hb1lo hb1hi hb2lo hb2hi horb1 horb2 hlt
  · exact orbit_interval_spacing (e := e) he10 hb2lo hb2hi hb1lo hb1hi horb2 horb1 hgt

/-- The `degree ≥ 2` form of `OMA.R_oeis_a007618_R1.H2`. -/
private def H2DegreeGeTwo : Prop :=
  ∃ degree : ℕ, 2 ≤ degree ∧ ∃ cutoff : ℕ, ∀ e > cutoff, ∀ a b : ℕ,
    0 < a → a % 3 ≠ 0 → 0 < b → b % 3 ≠ 0 →
    max a b + e ^ degree ≤ 10 ^ e →
    ∃ i j : ℕ, step^[i] a = step^[j] b ∧ step^[j] b ≤ 10 ^ e

/-- Degree `1` having been eliminated, `R1.H2` is equivalent to its `degree ≥ 2` form. -/
theorem R1_H2_iff_degree_ge_two :
    OMA.R_oeis_a007618_R1.H2 ↔ H2DegreeGeTwo := by
  constructor
  · rintro ⟨degree, hdegree, cutoff, hcut⟩
    have hne1 : degree ≠ 1 := by
      intro hd1
      apply not_h2_degree_one
      refine ⟨cutoff, ?_⟩
      intro e he a b ha ha3 hb hb3 hgap
      have hgap' : max a b + e ^ degree ≤ 10 ^ e := by simpa [hd1] using hgap
      have hres := hcut e he a b ha ha3 hb hb3 hgap'
      simpa [step, digitSum] using hres
    have hge2 : 2 ≤ degree := by omega
    refine ⟨degree, hge2, cutoff, ?_⟩
    intro e he a b ha ha3 hb hb3 hgap
    have hres := hcut e he a b ha ha3 hb hb3 (by simpa using hgap)
    simpa [step, digitSum] using hres
  · rintro ⟨degree, hdegree, cutoff, hcut⟩
    refine ⟨degree, by omega, cutoff, ?_⟩
    intro e he a b ha ha3 hb hb3 hgap
    have hres := hcut e he a b ha ha3 hb hb3 (by simpa using hgap)
    simpa [step, digitSum] using hres

end OMA.R_oeis_a007618_R1_H2_R2
