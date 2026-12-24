import OMAStatements.S_mo_464377
import Mathlib

namespace OMA_H_O
open Complex Filter ArithmeticFunction OMA.S_mo_464377
open scoped Topology ArithmeticFunction.zeta

lemma dv (n : ℕ) (h : n ≠ 0) : divSq n = ((n.divisors.card ^ 2 : ℕ) : ℂ) := by
  show (if n = 0 then 0 else ((n.divisors.card ^ 2 : ℕ) : ℂ)) = _
  rw [if_neg h]

lemma z1 (n : ℕ) (h : ∃ k : ℕ, 1 ≤ k ∧ n = k * k) : zetaSq n = 1 := by
  classical
  show (ite _ _ _ : ℂ) = _
  rw [if_pos h]

lemma z0 (n : ℕ) (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = k * k) : zetaSq n = 0 := by
  classical
  show (ite _ _ _ : ℂ) = _
  rw [if_neg h]

lemma dm : divSq.IsMultiplicative := by
  refine ⟨by rw [dv 1 one_ne_zero]; simp, ?_⟩
  intro m n h
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [dv _ (mul_ne_zero hm hn), dv _ hm, dv _ hn, h.card_divisors_mul]
  push_cast
  ring

lemma sqf (m n k : ℕ) (h : m.Coprime n) (hk : 1 ≤ k) (e : m * n = k * k) :
    ∃ d : ℕ, 1 ≤ d ∧ m = d * d := by
  have hu : IsUnit (gcd m n) := by
    rw [Nat.isUnit_iff]; exact h
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hu (by rw [e, sq] : m * n = k ^ 2)
  refine ⟨d, ?_, by rw [hd, sq]⟩
  rcases Nat.eq_zero_or_pos d with rfl | h'
  · simp at hd
    subst hd
    nlinarith
  · exact h'

lemma zm : zetaSq.IsMultiplicative := by
  refine ⟨z1 1 ⟨1, le_rfl, rfl⟩, ?_⟩
  intro m n h
  by_cases h1 : ∃ k : ℕ, 1 ≤ k ∧ m = k * k
  · by_cases h2 : ∃ k : ℕ, 1 ≤ k ∧ n = k * k
    · rw [z1 m h1, z1 n h2]
      obtain ⟨a, ha, rfl⟩ := h1
      obtain ⟨b, hb, rfl⟩ := h2
      rw [z1 _ ⟨a * b, Nat.mul_pos ha hb, by ring⟩, one_mul]
    · rw [z0 n h2, mul_zero]
      apply z0
      rintro ⟨k, hk, e⟩
      exact h2 (sqf n m k h.symm hk (by rw [mul_comm, e]))
  · rw [z0 m h1, zero_mul]
    apply z0
    rintro ⟨k, hk, e⟩
    exact h1 (sqf m n k h hk e)

lemma zpow (p : ℕ) (hp : p.Prime) (m : ℕ) : ∀ k : ℕ,
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (m+1)) (p ^ k) = ((k + m).choose m : ℂ) := by
  induction m with
  | zero =>
    intro k
    simp [natCoe_apply, zeta_apply, hp.ne_zero]
  | succ m ih =>
    intro k
    rw [pow_succ, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [ih]
    rw [← Nat.cast_sum, Nat.sum_range_add_choose]
    rfl

lemma dp (p k : ℕ) (hp : p.Prime) : divSq (p ^ k) = (((k + 1) ^ 2 : ℕ) : ℂ) := by
  rw [dv _ (pow_ne_zero _ hp.ne_zero), Nat.divisors_prime_pow hp]
  simp

lemma ch (k : ℕ) : Nat.choose (k + 5) 3 = Nat.choose (k + 3) 3 + (k + 3) ^ 2 := by
  have h : ∀ n : ℕ, (n+1).choose 2 + n.choose 2 = n ^ 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have a := Nat.choose_succ_succ' (n+1) 1
      have b := Nat.choose_succ_succ' n 1
      simp only [Nat.choose_one_right] at a b
      norm_num at a b
      nlinarith
  have a := Nat.choose_succ_succ' (k+4) 2
  have b := Nat.choose_succ_succ' (k+3) 2
  have c := h (k+3)
  norm_num [add_assoc] at a b c
  omega

lemma zp (p j : ℕ) (hp : p.Prime) : zetaSq (p ^ j) = if Even j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    exact z1 _ ⟨p ^ i, Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero), by rw [pow_add]⟩
  · apply z0
    rintro ⟨k, -, e⟩
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ e.symm)
    rw [← pow_add] at e
    exact h ⟨i, Nat.pow_right_injective hp.two_le e⟩

lemma S (k : ℕ) : ∑ j ∈ Finset.range (k+1), (if Even j then (1:ℂ) else 0) * (((k - j + 1) ^ 2 : ℕ) : ℂ)
    = ((k+3).choose 3 : ℂ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [Finset.sum_range_one]; simp
    | 1 => simp [Finset.sum_range_succ, Nat.choose]; norm_num
    | k+2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have := ih k (by omega)
      have e : ∀ j, k + 2 - (j + 1 + 1) = k - j := fun j => by omega
      have e2 : ∀ j : ℕ, Even (j + 1 + 1) ↔ Even j := fun j => by simp [Nat.even_add_one]
      simp only [e, e2, this]
      rw [show k + 2 + 3 = k + 5 from rfl, ch k]
      simp
      ring

lemma conv : zetaSq * divSq = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4 := by
  have h1 : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsMultiplicative :=
    isMultiplicative_zeta.natCast
  have h4 : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4).IsMultiplicative := by
    have := ((h1.mul h1).mul h1).mul h1
    convert this using 1
    ring
  rw [(zm.mul dm).eq_iff_eq_on_prime_powers _ _ h4]
  intro p k hp
  rw [zpow p hp 3 k, ← S k, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => zetaSq a * divSq b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.pow_div (by have := Finset.mem_range.1 hj; omega) hp.pos, zp p j hp, dp p _ hp]

lemma sz (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
  simpa only [natCoe_apply] using LSeriesSummable_zeta_iff.2 hs

lemma lz (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s = riemannZeta s := by
  simpa only [natCoe_apply] using LSeries_zeta_eq_riemannZeta hs

lemma z4 : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4 =
   (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ζ * (ζ * ζ) := by ring

lemma s4 (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4) n) s := by
  rw [z4]
  have h2 := LSeriesSummable_mul (sz s hs) (sz s hs)
  exact LSeriesSummable_mul h2 h2

lemma l4 (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ 4) n) s = riemannZeta s ^ 4 := by
  rw [z4]
  have h2 := LSeriesSummable_mul (sz s hs) (sz s hs)
  rw [LSeries_mul' h2 h2, LSeries_mul' (sz s hs) (sz s hs), lz s hs]
  ring

lemma cmp (f g : ℕ → ℂ) (s : ℂ) (h : ∀ n, ‖f n‖ ≤ ‖g n‖) (hg : LSeriesSummable g s) :
    LSeriesSummable f s :=
  Summable.of_norm_bounded (Summable.norm hg) (fun n => LSeries.norm_term_le s (h n))

lemma sd (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n => divSq n) s := by
  refine cmp _ _ s (fun n => ?_) (s4 s hs)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have ha : ∀ n, ∃ a : ℕ, zetaSq n = a := fun n => by
    by_cases h : ∃ k : ℕ, 1 ≤ k ∧ n = k * k
    · exact ⟨1, by rw [z1 n h]; simp⟩
    · exact ⟨0, by rw [z0 n h]; simp⟩
  have hb : ∀ n, ∃ a : ℕ, divSq n = a := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨0, by simp⟩
    · exact ⟨_, dv n hn⟩
  choose a ha using ha
  choose b hb using hb
  have a1 : a 1 = 1 := by
    have := ha 1
    rw [z1 1 ⟨1, le_rfl, rfl⟩] at this
    exact_mod_cast this.symm
  rw [← conv, mul_apply]
  simp only [ha, hb]
  rw [show ∑ x ∈ n.divisorsAntidiagonal, (a x.1 : ℂ) * (b x.2 : ℂ)
    = ((∑ x ∈ n.divisorsAntidiagonal, a x.1 * b x.2 : ℕ) : ℂ) by push_cast; rfl]
  rw [Complex.norm_natCast, Complex.norm_natCast, Nat.cast_le]
  have := Finset.single_le_sum (f := fun x : ℕ × ℕ => a x.1 * b x.2) (fun _ _ => Nat.zero_le _)
    (show ((1, n) : ℕ × ℕ) ∈ n.divisorsAntidiagonal by simp [hn])
  simpa [a1] using this

lemma ss (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n => zetaSq n) s := by
  refine cmp _ _ s (fun n => ?_) (sz s hs)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ n = k * k
  · rw [z1 n h]; simp [natCoe_apply, zeta_apply, hn]
  · rw [z0 n h]; simp

lemma re2 (s : ℂ) (hs : 1 < s.re) : 1 < (2 * s).re := by
  simp; linarith

lemma ls (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => zetaSq n) s = riemannZeta (2 * s) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (re2 s hs), LSeries]
  have inj : Function.Injective (fun n : ℕ => n * n) := fun a b h => Nat.mul_self_inj.1 h
  rw [← inj.tsum_eq (f := LSeries.term (fun n => zetaSq n) s)]
  · refine tsum_congr fun n => ?_
    have s0 : 2 * s ≠ 0 := fun h => by have := re2 s hs; rw [h] at this; norm_num at this
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Complex.zero_cpow s0]
    · rw [LSeries.term_of_ne_zero (mul_ne_zero hn hn), z1 _ ⟨n, Nat.pos_of_ne_zero hn, rfl⟩,
        two_mul, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn), Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow]
  · intro n hn
    by_contra hc
    apply hn
    have : zetaSq n = 0 := z0 n (by rintro ⟨k, -, e⟩; exact hc ⟨k, e.symm⟩)
    simp [LSeries.term, this]

lemma nz (s : ℂ) (hs : 1 < s.re) : riemannZeta (2 * s) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (re2 s hs)

lemma ram (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n ↦ divSq n) s = riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  rw [eq_div_iff (nz s hs), ← l4 s hs, ← conv, LSeries_mul' (ss s hs) (sd s hs), ls s hs, mul_comm]

lemma pole : Tendsto (fun s : ℂ ↦ (s - 1) ^ 4 * (riemannZeta s ^ 4 / riemannZeta (2 * s)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (6 / (Real.pi : ℂ) ^ 2)) := by
  have c : ContinuousAt (fun s : ℂ => riemannZeta (2 * s)) 1 := by
    apply ContinuousAt.comp (g := riemannZeta) (f := fun s : ℂ => 2 * s)
    · exact (differentiableAt_riemannZeta (by norm_num)).continuousAt
    · fun_prop
  have c' : Tendsto (fun s : ℂ => riemannZeta (2 * s)) (𝓝[≠] (1 : ℂ)) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    rwa [mul_one, riemannZeta_two] at this
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have := (riemannZeta_residue_one.pow 4).div c' (by simp [pi0])
  convert this using 2
  · simp only [Pi.div_apply, Pi.pow_apply]
    ring
  · field_simp

lemma gen (x : ℝ) (hx : |x| < 1) :
      HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * x ^ k) ((1 + x) / (1 - x) ^ 3) := by
  have hx' : ‖x‖ < 1 := hx
  have a := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hx').mul_left 2
  have b := hasSum_choose_mul_geometric_of_norm_lt_one 1 hx'
  have h0 : 1 - x ≠ 0 := by have := (abs_lt.1 hx).2; linarith
  have e1 : (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * x ^ k) = fun k : ℕ =>
      2 * (((k + 2).choose 2 : ℕ) * x ^ k) - ((k + 1).choose 1 : ℕ) * x ^ k := by
    funext k
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  have e2 : (1 + x) / (1 - x) ^ 3 = 2 * (1 / (1 - x) ^ (2 + 1)) - 1 / (1 - x) ^ (1 + 1) := by
    field_simp
    ring
  rw [e1, e2]
  exact a.sub b

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_464377.main :=
  ⟨⟨OMA_H_O.dm, OMA_H_O.zm, fun p k hp => ⟨OMA_H_O.zpow p hp 3 k, OMA_H_O.dp p k hp⟩,
    OMA_H_O.ch, OMA_H_O.conv⟩,
    fun s hs => ⟨OMA_H_O.sd s hs, OMA_H_O.ls s hs, OMA_H_O.nz s hs⟩,
    OMA_H_O.ram, OMA_H_O.pole, OMA_H_O.gen⟩
