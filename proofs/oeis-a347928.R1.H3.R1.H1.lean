import OMAReductions.R_oeis_a347928_R1_H3_R1

/-!
Proof of oeis-a347928.R1.H3.R1.H1: for m >= 1 with K = v2(m) + 1 divisible by 3,
not divisible by 7, and 2*m not 0 or 1 mod 7, 7 does not divide the content of P(2*m).
-/

namespace OMA.Proof_oeis_a347928_R1_H3_R1_H1

open Polynomial OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- Truncated polynomial ring (ZMod 7)[T] / (T^3). -/
structure T3 where
  a0 : ZMod 7
  a1 : ZMod 7
  a2 : ZMod 7
  deriving DecidableEq

namespace T3

instance : Zero T3 := ⟨⟨0, 0, 0⟩⟩
instance : One T3 := ⟨⟨1, 0, 0⟩⟩
instance : Add T3 := ⟨fun x y => ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩⟩
instance : Neg T3 := ⟨fun x => ⟨-x.a0, -x.a1, -x.a2⟩⟩
instance : Sub T3 := ⟨fun x y => ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2⟩⟩
instance : Mul T3 := ⟨fun x y =>
  ⟨x.a0 * y.a0, x.a0 * y.a1 + x.a1 * y.a0, x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0⟩⟩

@[simp] lemma zero_a0 : (0 : T3).a0 = 0 := rfl
@[simp] lemma zero_a1 : (0 : T3).a1 = 0 := rfl
@[simp] lemma zero_a2 : (0 : T3).a2 = 0 := rfl
@[simp] lemma one_a0 : (1 : T3).a0 = 1 := rfl
@[simp] lemma one_a1 : (1 : T3).a1 = 0 := rfl
@[simp] lemma one_a2 : (1 : T3).a2 = 0 := rfl
@[simp] lemma add_a0 (x y : T3) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] lemma add_a1 (x y : T3) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] lemma add_a2 (x y : T3) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] lemma neg_a0 (x : T3) : (-x).a0 = -x.a0 := rfl
@[simp] lemma neg_a1 (x : T3) : (-x).a1 = -x.a1 := rfl
@[simp] lemma neg_a2 (x : T3) : (-x).a2 = -x.a2 := rfl
@[simp] lemma sub_a0 (x y : T3) : (x - y).a0 = x.a0 - y.a0 := rfl
@[simp] lemma sub_a1 (x y : T3) : (x - y).a1 = x.a1 - y.a1 := rfl
@[simp] lemma sub_a2 (x y : T3) : (x - y).a2 = x.a2 - y.a2 := rfl
@[simp] lemma mul_a0 (x y : T3) : (x * y).a0 = x.a0 * y.a0 := rfl
@[simp] lemma mul_a1 (x y : T3) : (x * y).a1 = x.a0 * y.a1 + x.a1 * y.a0 := rfl
@[simp] lemma mul_a2 (x y : T3) : (x * y).a2 = x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 := rfl

lemma t3_ext {x y : T3} (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) : x = y := by
  cases x
  cases y
  simp_all

instance : CommRing T3 where
  add := (· + ·)
  add_assoc a b c := by apply t3_ext <;> simp <;> ring
  zero := 0
  zero_add a := by apply t3_ext <;> simp
  add_zero a := by apply t3_ext <;> simp
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply t3_ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by apply t3_ext <;> simp
  add_comm a b := by apply t3_ext <;> simp <;> ring
  mul := (· * ·)
  mul_assoc a b c := by apply t3_ext <;> simp <;> ring
  one := 1
  one_mul a := by apply t3_ext <;> simp
  mul_one a := by apply t3_ext <;> simp
  zero_mul a := by apply t3_ext <;> simp
  mul_zero a := by apply t3_ext <;> simp
  left_distrib a b c := by apply t3_ext <;> simp <;> ring
  right_distrib a b c := by apply t3_ext <;> simp <;> ring
  mul_comm a b := by apply t3_ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

end T3

noncomputable def phi : ℤ[X] →+* T3 :=
  Polynomial.eval₂RingHom (Int.castRingHom T3) ⟨-2, 1, 0⟩

lemma intCast_T3 (c : ℤ) : (c : T3) = ⟨(c : ZMod 7), 0, 0⟩ := by
  induction c using Int.induction_on with
  | zero => apply T3.t3_ext <;> simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, ih]
    apply T3.t3_ext <;> simp
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, ih]
    apply T3.t3_ext <;> simp

lemma phi_C (c : ℤ) : phi (C c) = ⟨(c : ZMod 7), 0, 0⟩ := by
  rw [phi, coe_eval₂RingHom, eval₂_C]
  exact intCast_T3 c

lemma phi_X : phi X = ⟨-2, 1, 0⟩ := by
  rw [phi, coe_eval₂RingHom, eval₂_X]

lemma phi_a0 (p : ℤ[X]) : (phi p).a0 = ((p.eval (-2) : ℤ) : ZMod 7) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [phi_C, eval_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, eval_mul, eval_X, Int.cast_mul, Int.cast_neg,
      Int.cast_ofNat, T3.mul_a0, ih, phi_X]

lemma phi_a1 (p : ℤ[X]) : (phi p).a1 = (((derivative p).eval (-2) : ℤ) : ZMod 7) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [phi_C, derivative_C, eval_zero]
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, derivative_mul, derivative_X, mul_one, eval_add,
      eval_mul, eval_X, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, phi_X]
    simp only [T3.mul_a1, phi_a0]
    rw [ih]
    ring

lemma a2_eq_zero_of_dvd_content (p : ℤ[X]) (h : (7 : ℤ) ∣ p.content) : (phi p).a2 = 0 := by
  have hdvd : C (7 : ℤ) ∣ p := dvd_content_iff_C_dvd.1 h
  have h0 : phi (C (7 : ℤ)) = 0 := by
    rw [phi_C]
    apply T3.t3_ext <;> simp
    decide
  have hp0 : phi p = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, h0, zero_mul]
  rw [hp0]
  rfl

-- Coefficients b(n) and c(n) in ZMod 7

noncomputable def b (n : ℕ) : ZMod 7 := (((derivative (P n)).eval (-2) : ℤ) : ZMod 7)
noncomputable def c (n : ℕ) : ZMod 7 := (phi (P n)).a2

lemma a0_P_eq_zero {n : ℕ} (hn : 2 ≤ n) : (phi (P n)).a0 = 0 := by
  rw [phi_a0, eval_P_neg_two n hn]
  simp

lemma a1_P_eq_b (n : ℕ) : (phi (P n)).a1 = b n := phi_a1 (P n)

lemma c_zero : c 0 = 0 := by simp [c, P_zero]
lemma c_one : c 1 = 0 := by simp [c, P_one, phi_X]

lemma sum_a2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → T3) :
    (∑ i ∈ s, F i).a2 = ∑ i ∈ s, (F i).a2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma c_rec (n : ℕ) :
    c (n + 2) =
      (if Even (n + 2) then (2 : ZMod 7) ^ (n + 1) * c ((n + 2) / 2) else 0)
        - 4 * c (n + 1) + ∑ k ∈ Finset.range (n + 1), b (k + 1) * b (n + 1 - k) := by
  unfold c
  rw [P_rec, map_add, T3.add_a2, map_sum, sum_a2]
  have hE : (phi (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0)).a2 =
      (if Even (n + 2) then (2 : ZMod 7) ^ (n + 1) * (phi (P ((n + 2) / 2))).a2 else 0) := by
    split_ifs with hev
    · rw [two_pow_eq_C, map_mul, phi_C]
      simp
    · simp
  rw [hE]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (phi (P (k + 1) * P (n + 1 - k))).a2 =
        (phi (P (k + 1))).a0 * (phi (P (n + 1 - k))).a2 +
        b (k + 1) * b (n + 1 - k) +
        (phi (P (k + 1))).a2 * (phi (P (n + 1 - k))).a0 := by
    intro k _
    rw [map_mul, T3.mul_a2, a1_P_eq_b, a1_P_eq_b]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (n + 1), (phi (P (k + 1))).a0 * (phi (P (n + 1 - k))).a2 =
      (-2 : ZMod 7) * (phi (P (n + 1))).a2 := by
    rw [Finset.sum_eq_single 0]
    · simp [P_one, phi_X]
    · intro k hk hk0
      rw [a0_P_eq_zero (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
  have h2 : ∑ k ∈ Finset.range (n + 1), (phi (P (k + 1))).a2 * (phi (P (n + 1 - k))).a0 =
      (phi (P (n + 1))).a2 * (-2 : ZMod 7) := by
    rw [Finset.sum_eq_single n]
    · have e : n + 1 - n = 1 := by omega
      rw [e, P_one, phi_X]
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      rw [a0_P_eq_zero (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  rw [h1, h2]
  ring

-- Rescaled sequences g1 and g2

lemma z7 : (7 : ZMod 7) = 0 := by decide

def f (n : ℕ) : ZMod 7 := if n = 0 then 0 else (4 : ZMod 7) ^ padicValNat 2 n

def g1 (n : ℕ) : ZMod 7 := if n = 0 then 0 else f n - f (n - 1)

lemma f_zero : f 0 = 0 := rfl
lemma f_one : f 1 = 1 := by simp [f]
lemma f_pos {n : ℕ} (hn : 1 ≤ n) : f n = (4 : ZMod 7) ^ padicValNat 2 n := by
  simp [f, show n ≠ 0 by omega]

lemma f_double {n : ℕ} (hn : 1 ≤ n) : f (2 * n) = 4 * f n := by
  rw [f_pos (by omega), f_pos hn, v_double n hn, pow_succ']

lemma f_odd {n : ℕ} (hn : Odd n) : f n = 1 := by
  have hpos : 1 ≤ n := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hnd : ¬ 2 ∣ n := by
    intro hd
    exact Nat.not_even_iff_odd.2 hn (even_iff_two_dvd.2 hd)
  rw [f_pos hpos, padicValNat.eq_zero_of_not_dvd hnd, pow_zero]

lemma b_eq_g1 : ∀ n : ℕ, 1 ≤ n → b n = (4 : ZMod 7) ^ (n - 1) * g1 n := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [b, P_one, g1, f_one, f_zero]
  · rcases Nat.even_or_odd n with hev | hod
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
        obtain ⟨r, hr⟩ := hev
        exact ⟨r, by omega⟩
      have hm : 1 ≤ m := by omega
      have hcf := closed_form (fun k => (derivative (P k)).eval (-2))
        (by simp [P_one]) deriv_rec m hm
      have hcf7 : b (2 * m) * (2 : ZMod 7) ^ (padicValNat 2 m + 3) =
          (2 : ZMod 7) ^ (4 * m) * (1 - (2 : ZMod 7) ^ (padicValNat 2 m + 1)) := by
        have hcast := congr_arg (Int.cast : ℤ → ZMod 7) hcf
        unfold b
        push_cast at hcast ⊢
        exact hcast
      have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
      have hpow1 : (2 : ZMod 7) ^ (padicValNat 2 m + 3) =
          4 * (2 : ZMod 7) ^ (padicValNat 2 m + 1) := by
        rw [pow_add, h23, mul_one, pow_succ]
        have h4 : (4 : ZMod 7) * 2 = 1 := by decide
        calc (2 : ZMod 7) ^ padicValNat 2 m
            = 1 * (2 : ZMod 7) ^ padicValNat 2 m := by ring
          _ = (4 * 2) * (2 : ZMod 7) ^ padicValNat 2 m := by rw [h4]
          _ = 4 * ((2 : ZMod 7) ^ padicValNat 2 m * 2) := by ring
      have hpow2 : (2 : ZMod 7) ^ (4 * m) = 4 * (4 : ZMod 7) ^ (2 * m - 1) := by
        have e4m : 4 * m = 2 * (2 * m - 1) + 2 := by omega
        rw [e4m, pow_add, pow_mul]
        norm_num
        ring
      rw [hpow1, hpow2] at hcf7
      have hinv : (4 : ZMod 7) ^ (padicValNat 2 m + 1) * (2 : ZMod 7) ^ (padicValNat 2 m + 1) = 1 := by
        rw [← mul_pow]
        have h8 : (4 : ZMod 7) * 2 = 1 := by decide
        rw [h8, one_pow]
      have hmul := congr_arg (· * (4 : ZMod 7) ^ (padicValNat 2 m + 1)) hcf7
      have hlhs : b (2 * m) * (4 * (2 : ZMod 7) ^ (padicValNat 2 m + 1)) *
          (4 : ZMod 7) ^ (padicValNat 2 m + 1) = 4 * b (2 * m) := by
        calc b (2 * m) * (4 * (2 : ZMod 7) ^ (padicValNat 2 m + 1)) *
              (4 : ZMod 7) ^ (padicValNat 2 m + 1)
            = 4 * b (2 * m) * ((4 : ZMod 7) ^ (padicValNat 2 m + 1) *
              (2 : ZMod 7) ^ (padicValNat 2 m + 1)) := by ring
          _ = 4 * b (2 * m) := by rw [hinv, mul_one]
      have hrhs : 4 * (4 : ZMod 7) ^ (2 * m - 1) *
          (1 - (2 : ZMod 7) ^ (padicValNat 2 m + 1)) *
          (4 : ZMod 7) ^ (padicValNat 2 m + 1) =
          4 * ((4 : ZMod 7) ^ (2 * m - 1) * ((4 : ZMod 7) ^ (padicValNat 2 m + 1) - 1)) := by
        calc 4 * (4 : ZMod 7) ^ (2 * m - 1) * (1 - (2 : ZMod 7) ^ (padicValNat 2 m + 1)) *
              (4 : ZMod 7) ^ (padicValNat 2 m + 1)
            = 4 * ((4 : ZMod 7) ^ (2 * m - 1) * ((4 : ZMod 7) ^ (padicValNat 2 m + 1) -
              ((4 : ZMod 7) ^ (padicValNat 2 m + 1) * (2 : ZMod 7) ^ (padicValNat 2 m + 1)))) := by ring
          _ = 4 * ((4 : ZMod 7) ^ (2 * m - 1) * ((4 : ZMod 7) ^ (padicValNat 2 m + 1) - 1)) := by
              rw [hinv]
      rw [hlhs, hrhs] at hmul
      have hb : b (2 * m) = (4 : ZMod 7) ^ (2 * m - 1) * ((4 : ZMod 7) ^ (padicValNat 2 m + 1) - 1) := by
        have h2 := congr_arg (2 * ·) hmul
        have h24 : (2 : ZMod 7) * 4 = 1 := by decide
        linear_combination h2 - b (2 * m) * h24 +
          ((4 : ZMod 7) ^ (2 * m - 1) * ((4 : ZMod 7) ^ (padicValNat 2 m + 1) - 1)) * h24
      rw [hb]
      congr 1
      rw [g1, if_neg (by omega), f_pos (by omega), v_double m hm, f_pos (by omega)]
      have hodd : ¬ 2 ∣ (2 * m - 1) := by omega
      rw [padicValNat.eq_zero_of_not_dvd hodd, pow_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := hod
      have hm : 1 ≤ m := by omega
      have hrec := deriv_rec (2 * m - 1)
      have e1 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
      have e2 : 2 * m - 1 + 1 = 2 * m := by omega
      rw [e1, e2] at hrec
      have hnot : ¬ Even (2 * m + 1) := by
        rw [Nat.not_even_iff_odd]
        exact ⟨m, rfl⟩
      rw [if_neg hnot, zero_sub] at hrec
      have hb_odd : b (2 * m + 1) = -4 * b (2 * m) := by
        have hcast := congr_arg (Int.cast : ℤ → ZMod 7) hrec
        unfold b
        push_cast at hcast ⊢
        linear_combination hcast
      have hbm := b_eq_g1 (2 * m) (by omega)
      have hg1_even : g1 (2 * m) = (4 : ZMod 7) ^ (padicValNat 2 m + 1) - 1 := by
        rw [g1, if_neg (by omega), f_pos (by omega), v_double m hm, f_pos (by omega)]
        have hodd : ¬ 2 ∣ (2 * m - 1) := by omega
        rw [padicValNat.eq_zero_of_not_dvd hodd, pow_zero]
      have hg1_odd : g1 (2 * m + 1) = 1 - (4 : ZMod 7) ^ (padicValNat 2 m + 1) := by
        rw [g1, if_neg (by omega), f_pos (by omega), f_pos (by omega)]
        have hodd : ¬ 2 ∣ (2 * m + 1) := by omega
        rw [padicValNat.eq_zero_of_not_dvd hodd, pow_zero, Nat.add_sub_cancel, v_double m hm]
      rw [hb_odd, hbm, hg1_even, hg1_odd]
      have epow : 2 * m + 1 - 1 = (2 * m - 1) + 1 := by omega
      rw [epow, pow_succ']
      ring
decreasing_by
  all_goals omega

noncomputable def g2 (n : ℕ) : ZMod 7 := if n = 0 then 0 else (2 : ZMod 7) ^ (n - 1) * c n

lemma g2_zero : g2 0 = 0 := rfl
lemma g2_one : g2 1 = 0 := by simp [g2, c_one]

lemma g2_rec (n : ℕ) :
    g2 (n + 2) + g2 (n + 1) =
      2 * ∑ k ∈ Finset.range (n + 1), g1 (k + 1) * g1 (n + 1 - k) +
        (if Even (n + 2) then 4 * g2 ((n + 2) / 2) else 0) := by
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have hc := c_rec n
  have hg2_2 : g2 (n + 2) = (2 : ZMod 7) ^ (n + 1) * c (n + 2) := by
    simp [g2]
  have hg2_1 : g2 (n + 1) = (2 : ZMod 7) ^ n * c (n + 1) := by
    simp [g2]
  rw [hg2_2, hg2_1, hc]
  have hsum : (2 : ZMod 7) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), b (k + 1) * b (n + 1 - k) =
      2 * ∑ k ∈ Finset.range (n + 1), g1 (k + 1) * g1 (n + 1 - k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [b_eq_g1 (k + 1) (by omega), b_eq_g1 (n + 1 - k) (by omega)]
    have e1 : k + 1 - 1 = k := by omega
    have e2 : n + 1 - k - 1 = n - k := by omega
    rw [e1, e2]
    have e3 : n + 1 = k + (n - k) + 1 := by omega
    calc (2 : ZMod 7) ^ (n + 1) * ((4 : ZMod 7) ^ k * g1 (k + 1) * ((4 : ZMod 7) ^ (n - k) * g1 (n + 1 - k)))
        = (2 : ZMod 7) * ((2 : ZMod 7) ^ (k + (n - k)) * (4 : ZMod 7) ^ (k + (n - k))) *
            (g1 (k + 1) * g1 (n + 1 - k)) := by
          rw [e3, pow_add, pow_add]
          ring
      _ = 2 * (g1 (k + 1) * g1 (n + 1 - k)) := by
          rw [← mul_pow, h24, one_pow, mul_one]
  have hhalf : (2 : ZMod 7) ^ (n + 1) *
      (if Even (n + 2) then (2 : ZMod 7) ^ (n + 1) * c ((n + 2) / 2) else 0) =
      (if Even (n + 2) then 4 * g2 ((n + 2) / 2) else 0) := by
    split_ifs with hev
    · obtain ⟨m, hm⟩ := hev
      have hm1 : 1 ≤ m := by omega
      have hdiv : (n + 2) / 2 = m := by omega
      have hn1 : n + 1 = 2 * m - 1 := by omega
      rw [hdiv, g2, if_neg (by omega), hn1]
      have h4pow : (2 : ZMod 7) ^ (2 * m - 1) * (2 : ZMod 7) ^ (2 * m - 1) =
          4 * (2 : ZMod 7) ^ (m - 1) := by
        have e1 : (2 : ZMod 7) ^ (2 * m - 1) * (2 : ZMod 7) ^ (2 * m - 1) =
            (2 : ZMod 7) ^ (2 * (2 * m - 1)) := by rw [← pow_add]; congr 1; omega
        have e2 : 2 * (2 * m - 1) = 3 * (m - 1) + (m - 1) + 2 := by omega
        have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
        rw [e1, e2, pow_add, pow_add, pow_mul, h23, one_pow, one_mul]
        norm_num
        ring
      linear_combination c m * h4pow
    · simp
  calc (2 : ZMod 7) ^ (n + 1) *
        ((if Even (n + 2) then (2 : ZMod 7) ^ (n + 1) * c ((n + 2) / 2) else 0) - 4 * c (n + 1) +
          ∑ k ∈ Finset.range (n + 1), b (k + 1) * b (n + 1 - k)) + (2 : ZMod 7) ^ n * c (n + 1)
      = (2 : ZMod 7) ^ (n + 1) * (if Even (n + 2) then (2 : ZMod 7) ^ (n + 1) * c ((n + 2) / 2) else 0)
          + (2 : ZMod 7) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), b (k + 1) * b (n + 1 - k)
          + (1 - 2 * 4) * (2 : ZMod 7) ^ n * c (n + 1) := by rw [pow_succ']; ring
    _ = 2 * ∑ k ∈ Finset.range (n + 1), g1 (k + 1) * g1 (n + 1 - k) +
          (if Even (n + 2) then 4 * g2 ((n + 2) / 2) else 0) := by
        rw [hsum, hhalf, show (1 - 2 * 4 : ZMod 7) = 0 by decide]
        ring

-- Combinatorial sums B, A, SB, SA, E, O, S2

lemma sum_range_two_mul (F : ℕ → ZMod 7) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), F k =
      ∑ j ∈ Finset.range m, F (2 * j) + ∑ j ∈ Finset.range m, F (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

def B (m : ℕ) : ZMod 7 := ∑ j ∈ Finset.range m, f (j + 1)

def A (n : ℕ) : ZMod 7 := ∑ k ∈ Finset.range n, f k * f (n - k)

def SB (m : ℕ) : ZMod 7 := ∑ j ∈ Finset.range m, B (j + 1)

def SA (m : ℕ) : ZMod 7 := ∑ j ∈ Finset.range m, A (j + 1)

def E (m : ℕ) : ZMod 7 := ∑ j ∈ Finset.range m, A (2 * (j + 1))

def O (m : ℕ) : ZMod 7 := ∑ j ∈ Finset.range m, A (2 * j + 1)

noncomputable def S2 (n : ℕ) : ZMod 7 := ∑ j ∈ Finset.range n, g2 (j + 1)

lemma B_zero : B 0 = 0 := rfl
lemma B_succ (m : ℕ) : B (m + 1) = B m + f (m + 1) := Finset.sum_range_succ _ m

lemma A_zero : A 0 = 0 := rfl
lemma A_one : A 1 = 0 := by simp [A, f_zero]

lemma SB_zero : SB 0 = 0 := rfl
lemma SB_succ (m : ℕ) : SB (m + 1) = SB m + B (m + 1) := Finset.sum_range_succ _ m

lemma SA_zero : SA 0 = 0 := rfl
lemma SA_succ (m : ℕ) : SA (m + 1) = SA m + A (m + 1) := Finset.sum_range_succ _ m

lemma E_zero : E 0 = 0 := rfl
lemma E_succ (m : ℕ) : E (m + 1) = E m + A (2 * (m + 1)) := Finset.sum_range_succ _ m

lemma O_zero : O 0 = 0 := rfl
lemma O_succ (m : ℕ) : O (m + 1) = O m + A (2 * m + 1) := Finset.sum_range_succ _ m

lemma S2_zero : S2 0 = 0 := rfl
lemma S2_succ (n : ℕ) : S2 (n + 1) = S2 n + g2 (n + 1) := Finset.sum_range_succ _ n
lemma g2_eq_S2_sub (n : ℕ) (hn : 1 ≤ n) : g2 n = S2 n - S2 (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, S2_succ]
  ring

lemma B_two_mul (m : ℕ) : B (2 * m) = (m : ZMod 7) + 4 * B m := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, B_succ, B_succ, ih, B_succ]
    have hodd : f (2 * m + 1) = 1 := f_odd ⟨m, rfl⟩
    have hev : f (2 * m + 2) = 4 * f (m + 1) := by
      have e : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [e]
      exact f_double (by omega)
    rw [hodd, hev]
    push_cast
    ring

lemma B_two_mul_add_one (m : ℕ) : B (2 * m + 1) = ((m + 1 : ℕ) : ZMod 7) + 4 * B m := by
  rw [B_succ, B_two_mul, f_odd ⟨m, rfl⟩]
  push_cast
  ring

lemma A_two_mul (m : ℕ) : A (2 * m) = (m : ZMod 7) + 2 * A m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [A_zero]
  · unfold A
    rw [sum_range_two_mul (fun k => f k * f (2 * m - k)) m]
    have heven : ∑ j ∈ Finset.range m, f (2 * j) * f (2 * m - 2 * j) =
        2 * ∑ j ∈ Finset.range m, f j * f (m - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [f_zero]
      · have e1 : 2 * m - 2 * j = 2 * (m - j) := by omega
        rw [e1, f_double hjpos, f_double (by omega)]
        linear_combination (2 * f j * f (m - j)) * z7
    have hodd : ∑ j ∈ Finset.range m, f (2 * j + 1) * f (2 * m - (2 * j + 1)) = (m : ZMod 7) := by
      have hconst : ∀ j ∈ Finset.range m, f (2 * j + 1) * f (2 * m - (2 * j + 1)) = 1 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have ho1 : Odd (2 * j + 1) := ⟨j, rfl⟩
        have ho2 : Odd (2 * m - (2 * j + 1)) := ⟨m - j - 1, by omega⟩
        rw [f_odd ho1, f_odd ho2, mul_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [heven, hodd]
    ring

lemma A_two_mul_add_one (m : ℕ) : A (2 * m + 1) = B m := by
  unfold A
  rw [Finset.sum_range_succ', f_zero, zero_mul, add_zero]
  rw [sum_range_two_mul (fun k => f (k + 1) * f (2 * m + 1 - (k + 1))) m]
  have h1 : ∑ j ∈ Finset.range m, f (2 * j + 1) * f (2 * m + 1 - (2 * j + 1)) = 4 * B m := by
    have hterm : ∀ j ∈ Finset.range m,
        f (2 * j + 1) * f (2 * m + 1 - (2 * j + 1)) = 4 * f (m - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have e : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
      rw [f_odd ⟨j, rfl⟩, one_mul, e, f_double (by omega)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have href : ∑ j ∈ Finset.range m, f (m - j) = ∑ j ∈ Finset.range m, f (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j => f (j + 1)) m]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      omega
    exact href
  have h2 : ∑ j ∈ Finset.range m, f (2 * j + 1 + 1) * f (2 * m + 1 - (2 * j + 1 + 1)) = 4 * B m := by
    have hterm : ∀ j ∈ Finset.range m,
        f (2 * j + 1 + 1) * f (2 * m + 1 - (2 * j + 1 + 1)) = 4 * f (j + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have e : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
      have ho : Odd (2 * m + 1 - 2 * (j + 1)) := ⟨m - j - 1, by omega⟩
      rw [e, f_double (by omega), f_odd ho, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rfl
  rw [h1, h2]
  linear_combination B m * z7

lemma sum_g1_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), g1 (k + 1) * g1 (n + 1 - k) =
      A (n + 2) - 2 * A (n + 1) + A n := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      g1 (k + 1) * g1 (n + 1 - k) =
        f (k + 1) * f (n + 1 - k) - f (k + 1) * f (n - k) -
        f k * f (n + 1 - k) + f k * f (n - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [g1, if_neg (by omega), g1, if_neg (by omega)]
    have e1 : k + 1 - 1 = k := by omega
    have e2 : n + 1 - k - 1 = n - k := by omega
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have s1 : ∑ k ∈ Finset.range (n + 1), f (k + 1) * f (n + 1 - k) = A (n + 2) := by
    unfold A
    symm
    rw [Finset.sum_range_succ', f_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    omega
  have s2 : ∑ k ∈ Finset.range (n + 1), f (k + 1) * f (n - k) = A (n + 1) := by
    unfold A
    symm
    rw [Finset.sum_range_succ', f_zero, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ, Nat.sub_self, f_zero, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    congr 2
    omega
  have s3 : ∑ k ∈ Finset.range (n + 1), f k * f (n + 1 - k) = A (n + 1) := rfl
  have s4 : ∑ k ∈ Finset.range (n + 1), f k * f (n - k) = A n := by
    unfold A
    rw [Finset.sum_range_succ, Nat.sub_self, f_zero, mul_zero, add_zero]
  rw [s1, s2, s3, s4]
  ring

-- Recurrences for SB, SA, E, O, S2

lemma SB_two_mul (m : ℕ) : SB (2 * m) = (m : ZMod 7) * (m + 1) + SB m - 4 * B m := by
  induction m with
  | zero => simp [SB_zero, B_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, SB_succ, SB_succ, ih, SB_succ]
    rw [B_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, B_two_mul, B_succ]
    push_cast
    linear_combination (B m + f (m + 1)) * z7

lemma E_eq (m : ℕ) : E m = 4 * (m : ZMod 7) * (m + 1) + 2 * SA m := by
  induction m with
  | zero => simp [E_zero, SA_zero]
  | succ m ih =>
    rw [E_succ, ih, SA_succ, A_two_mul]
    push_cast
    have h8 : (4 : ZMod 7) * 2 = 1 := by decide
    linear_combination (m + 1 : ZMod 7) * h8 + (-2 - 2 * (m : ZMod 7)) * z7

lemma O_succ_eq (m : ℕ) : O (m + 1) = SB m := by
  induction m with
  | zero => simp [O_succ, O_zero, A_one, SB_zero]
  | succ m ih =>
    rw [O_succ, ih, SB_succ, A_two_mul_add_one]

lemma SA_two_mul (m : ℕ) : SA (2 * m) = 4 * (m : ZMod 7) * (m + 1) + 2 * SA m + SB m - B m := by
  induction m with
  | zero => simp [SA_zero, SB_zero, B_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, SA_succ, SA_succ, ih, SA_succ, SB_succ, B_succ]
    rw [A_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, A_two_mul]
    push_cast
    linear_combination (-(1 + (m : ZMod 7))) * z7

lemma S2_two_mul_add_one (m : ℕ) :
    S2 (2 * m + 1) = 4 * SB m + 5 * B m + 5 * (m : ZMod 7) * (m + 1) + 6 * SA m := by
  induction m with
  | zero => simp [S2_succ, S2_zero, g2_one, SB_zero, B_zero, SA_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, S2_succ, S2_succ, add_assoc]
    have hrec := g2_rec (2 * m + 1)
    have hnot : ¬ Even (2 * m + 1 + 2) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m + 1, by ring⟩
    rw [if_neg hnot, add_zero, sum_g1_mul (2 * m + 1)] at hrec
    rw [add_comm (g2 (2 * m + 1 + 1)) (g2 (2 * m + 1 + 1 + 1)),
      show 2 * m + 1 + 1 + 1 = 2 * m + 1 + 2 by ring, hrec, ih]
    have ha1 : A (2 * m + 1 + 2) = B (m + 1) := by
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, A_two_mul_add_one]
    have ha2 : A (2 * m + 1 + 1) = (m + 1 : ZMod 7) + 2 * A (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, A_two_mul]
      push_cast
      ring
    have ha3 : A (2 * m + 1) = B m := A_two_mul_add_one m
    rw [ha1, ha2, ha3, SB_succ, B_succ, SA_succ]
    push_cast
    linear_combination (-7 - 2 * SB m - 4 * B m - 7 * (m : ZMod 7) - 2 * SA m -
      5 * f (m + 1) - 2 * A (m + 1) + 4 * B m + 4 * f (m + 1) + 2 * SB m + 2 * SA m +
      5 * (m : ZMod 7) + 5) * z7

lemma S2_two_mul (m : ℕ) :
    S2 (2 * m) = 2 * (m : ZMod 7) ^ 2 + SA m + 3 * SB m + 4 * B m + 3 * A m + 4 * S2 m := by
  induction m with
  | zero => simp [S2_zero, SA_zero, SB_zero, B_zero, A_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, S2_succ, S2_succ, add_assoc]
    have hrec := g2_rec (2 * m)
    have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
    rw [if_pos hev, hdiv, sum_g1_mul (2 * m)] at hrec
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      add_comm (g2 (2 * m + 1)) (g2 (2 * m + 2)), hrec, ih,
      show 2 * m + 2 = 2 * (m + 1) by ring,
      A_two_mul (m + 1), A_two_mul_add_one m, A_two_mul m, S2_succ, SA_succ, SB_succ, B_succ]
    push_cast
    linear_combination (A m - B m - f (m + 1)) * z7

-- 8 * m periodicity identities mod 7

lemma B_eight_mul (m : ℕ) : B (8 * m) = B m := by
  have h1 := B_two_mul m
  have h2 := B_two_mul (2 * m)
  have h4 := B_two_mul (4 * m)
  rw [show 8 * m = 2 * (4 * m) by ring, h4, show 4 * m = 2 * (2 * m) by ring, h2, h1]
  push_cast
  linear_combination (4 * (m : ZMod 7) + 9 * B m) * z7

lemma SB_eight_mul (m : ℕ) : SB (8 * m) = SB m := by
  have h1 := SB_two_mul m
  have h2 := SB_two_mul (2 * m)
  have h4 := SB_two_mul (4 * m)
  rw [show 8 * m = 2 * (4 * m) by ring, h4, show 4 * m = 2 * (2 * m) by ring, h2, h1,
    B_two_mul (2 * m), B_two_mul m]
  push_cast
  linear_combination (3 * (m : ZMod 7) ^ 2 - 3 * (m : ZMod 7) - 12 * B m) * z7

lemma A_eight_mul (m : ℕ) : A (8 * m) = A m + 5 * (m : ZMod 7) := by
  have h1 := A_two_mul m
  have h2 := A_two_mul (2 * m)
  have h4 := A_two_mul (4 * m)
  rw [show 8 * m = 2 * (4 * m) by ring, h4, show 4 * m = 2 * (2 * m) by ring, h2, h1]
  push_cast
  linear_combination ((m : ZMod 7) + A m) * z7

lemma SA_eight_mul (m : ℕ) : SA (8 * m) = SA m - (m : ZMod 7) := by
  have h1 := SA_two_mul m
  have h2 := SA_two_mul (2 * m)
  have h4 := SA_two_mul (4 * m)
  rw [show 8 * m = 2 * (4 * m) by ring, h4, show 4 * m = 2 * (2 * m) by ring, h2, h1,
    SB_two_mul (2 * m), SB_two_mul m, B_two_mul (2 * m), B_two_mul m]
  push_cast
  linear_combination (17 * (m : ZMod 7) ^ 2 + 6 * (m : ZMod 7) + SA m + SB m - 8 * B m) * z7

lemma S2_eight_mul (m : ℕ) : S2 (8 * m) = S2 m + 3 * (m : ZMod 7) ^ 2 := by
  have h1 := S2_two_mul m
  have h2 := S2_two_mul (2 * m)
  have h4 := S2_two_mul (4 * m)
  rw [show 8 * m = 2 * (4 * m) by ring, h4, show 4 * m = 2 * (2 * m) by ring, h2, h1,
    SA_two_mul (2 * m), SA_two_mul m, SB_two_mul (2 * m), SB_two_mul m,
    B_two_mul (2 * m), B_two_mul m, A_two_mul (2 * m), A_two_mul m]
  push_cast
  linear_combination (23 * (m : ZMod 7) ^ 2 + 15 * (m : ZMod 7) + 4 * SA m + 10 * SB m +
    10 * B m + 12 * A m + 9 * S2 m) * z7

lemma S2_eight_mul_sub_one_aux (m : ℕ) (hm : 1 ≤ m) :
    S2 (8 * m - 1) = 5 * (m : ZMod 7) ^ 2 + 5 * (m : ZMod 7) + SB m + 6 * B m +
      3 * B (m - 1) + 3 * SA m + 4 * A m := by
  have e1 : 8 * m - 1 = 2 * (4 * m - 1) + 1 := by omega
  rw [e1, S2_two_mul_add_one (4 * m - 1)]
  have hSB : SB (4 * m - 1) = SB (4 * m) - B (4 * m) := by
    have e : 4 * m = (4 * m - 1) + 1 := by omega
    have hsucc : SB (4 * m) = SB (4 * m - 1) + B (4 * m) := by
      conv_lhs => rw [e, SB_succ, ← e]
    linear_combination -hsucc
  have hSA : SA (4 * m - 1) = SA (4 * m) - A (4 * m) := by
    have e : 4 * m = (4 * m - 1) + 1 := by omega
    have hsucc : SA (4 * m) = SA (4 * m - 1) + A (4 * m) := by
      conv_lhs => rw [e, SA_succ, ← e]
    linear_combination -hsucc
  have hB : B (4 * m - 1) = B (4 * m) - 2 * (B m - B (m - 1)) := by
    have e4 : 4 * m = (4 * m - 1) + 1 := by omega
    have em : m = (m - 1) + 1 := by omega
    have h1 : B (4 * m) - B (4 * m - 1) = f (4 * m) := by
      have hs : B (4 * m) = B (4 * m - 1) + f (4 * m) := by
        conv_lhs => rw [e4, B_succ, ← e4]
      linear_combination hs
    have h2 : B m - B (m - 1) = f m := by
      have hs : B m = B (m - 1) + f m := by
        conv_lhs => rw [em, B_succ, ← em]
      linear_combination hs
    have hf4 : f (4 * m) = 2 * f m := by
      rw [show 4 * m = 2 * (2 * m) by ring, f_double (by omega), f_double hm]
      linear_combination (2 * f m) * z7
    linear_combination -h1 + 2 * h2 - hf4
  have hSB4 : SB (4 * m) = 5 * (m : ZMod 7) ^ 2 + 6 * (m : ZMod 7) + SB m + B m := by
    rw [show 4 * m = 2 * (2 * m) by ring, SB_two_mul, SB_two_mul, B_two_mul]
    push_cast
    linear_combination (-(m : ZMod 7) - 3 * B m) * z7
  have hSA4 : SA (4 * m) = 4 * (m : ZMod 7) ^ 2 + 2 * (m : ZMod 7) + 4 * SA m + 3 * SB m + 4 * B m := by
    rw [show 4 * m = 2 * (2 * m) by ring, SA_two_mul, SA_two_mul, SB_two_mul, B_two_mul]
    push_cast
    linear_combination (3 * (m : ZMod 7) ^ 2 + 2 * (m : ZMod 7) - 2 * B m) * z7
  have hB4 : B (4 * m) = 6 * (m : ZMod 7) + 2 * B m := by
    rw [show 4 * m = 2 * (2 * m) by ring, B_two_mul, B_two_mul]
    push_cast
    linear_combination (2 * B m) * z7
  have hA4 : A (4 * m) = 4 * (m : ZMod 7) + 4 * A m := by
    rw [show 4 * m = 2 * (2 * m) by ring, A_two_mul, A_two_mul]
    push_cast
    ring
  rw [hSB, hSA, hB, hSB4, hSA4, hB4, hA4]
  have e4m1 : ((4 * m - 1 : ℕ) : ZMod 7) = 4 * (m : ZMod 7) - 1 := by
    have e : (4 * m - 1) + 1 = 4 * m := by omega
    have hcast := congr_arg (Nat.cast : ℕ → ZMod 7) e
    push_cast at hcast
    linear_combination hcast
  rw [e4m1]
  linear_combination (17 * (m : ZMod 7) ^ 2 - (m : ZMod 7) + 3 * SA m + 3 * SB m +
    2 * B m + B (m - 1) - 4 * A m) * z7

lemma S2_eight_mul_sub_one_odd (j : ℕ) :
    S2 (8 * (2 * j + 1) - 1) = S2 (2 * j + 1) + 3 * ((2 * j + 1 : ℕ) : ZMod 7) := by
  rw [S2_eight_mul_sub_one_aux (2 * j + 1) (by omega), S2_two_mul_add_one j]
  have hBm : B (2 * j + 1 - 1) = B (2 * j + 1) - 1 := by
    rw [Nat.add_sub_cancel, B_two_mul_add_one, B_two_mul]
    push_cast
    ring
  have hSB : SB (2 * j + 1) = (j : ZMod 7) ^ 2 + 2 * (j : ZMod 7) + 1 + SB j := by
    rw [SB_succ, SB_two_mul, B_two_mul_add_one]
    push_cast
    ring
  have hSA : SA (2 * j + 1) = 4 * (j : ZMod 7) ^ 2 + 4 * (j : ZMod 7) + 2 * SA j + SB j := by
    rw [SA_succ, SA_two_mul, A_two_mul_add_one]
    ring
  rw [hBm, B_two_mul_add_one, hSB, hSA, A_two_mul_add_one]
  push_cast
  linear_combination (2 + 6 * (j : ZMod 7) + 4 * (j : ZMod 7) ^ 2 + 5 * B j) * z7

lemma S2_eight_mul_sub_one_even (j : ℕ) (hj : 1 ≤ j) :
    S2 (8 * (2 * j) - 1) = S2 (2 * j - 1) + 3 * ((2 * j : ℕ) : ZMod 7) := by
  rw [S2_eight_mul_sub_one_aux (2 * j) (by omega)]
  have e2j : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hS2 : S2 (2 * j - 1) =
      4 * SB (j - 1) + 5 * B (j - 1) + 5 * ((j - 1 : ℕ) : ZMod 7) * (((j - 1 : ℕ) : ZMod 7) + 1) +
        6 * SA (j - 1) := by
    rw [e2j, S2_two_mul_add_one (j - 1)]
  have hBm : B (2 * j - 1) = (j : ZMod 7) + 4 * B (j - 1) := by
    rw [e2j, B_two_mul_add_one]
    have ej : (j - 1) + 1 = j := by omega
    rw [ej]
  have hSB : SB (2 * j) = (j : ZMod 7) ^ 2 + (j : ZMod 7) + SB (j - 1) + 4 * B j := by
    have ej : (j - 1) + 1 = j := by omega
    have hsbj : SB j = SB (j - 1) + B j := by
      conv_lhs => rw [← ej, SB_succ, ej]
    rw [SB_two_mul, hsbj]
    linear_combination (-B j) * z7
  have hSA : SA (2 * j) = 4 * (j : ZMod 7) ^ 2 + 4 * (j : ZMod 7) + 2 * SA (j - 1) + 2 * A j +
      SB (j - 1) := by
    have ej : (j - 1) + 1 = j := by omega
    have hsaj : SA j = SA (j - 1) + A j := by
      conv_lhs => rw [← ej, SA_succ, ej]
    have hsbj : SB j = SB (j - 1) + B j := by
      conv_lhs => rw [← ej, SB_succ, ej]
    rw [SA_two_mul, hsaj, hsbj]
    ring
  rw [hS2, hBm, hSB, hSA, B_two_mul, A_two_mul]
  have ej1 : ((j - 1 : ℕ) : ZMod 7) = (j : ZMod 7) - 1 := by
    have e : (j - 1) + 1 = j := by omega
    have hcast := congr_arg (Nat.cast : ℕ → ZMod 7) e
    push_cast at hcast
    linear_combination hcast
  rw [ej1]
  push_cast
  linear_combination (4 * (j : ZMod 7) ^ 2 + 5 * (j : ZMod 7) + 4 * B j + B (j - 1) +
    2 * A j) * z7

-- Main closed form for g2(2*m) when 3 | K

lemma g2_eight_mul_odd (u : ℕ) (hu : Odd u) :
    g2 (8 * u) = 3 * ((8 * u : ℕ) : ZMod 7) * ((8 * u : ℕ) - 1) := by
  obtain ⟨j, rfl⟩ := hu
  rw [g2_eq_S2_sub (8 * (2 * j + 1)) (by omega), S2_eight_mul, S2_eight_mul_sub_one_odd]
  push_cast
  linear_combination (-24 - 102 * (j : ZMod 7) - 108 * (j : ZMod 7) ^ 2) * z7

lemma g2_eight_mul_even (m : ℕ) (hm : 1 ≤ m) (hev : Even m) :
    g2 (8 * m) - g2 m = 3 * ((8 * m : ℕ) : ZMod 7) * ((8 * m : ℕ) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := by
    obtain ⟨r, hr⟩ := hev
    exact ⟨r, by omega⟩
  rw [g2_eq_S2_sub (8 * (2 * j)) (by omega), g2_eq_S2_sub (2 * j) (by omega),
    S2_eight_mul, S2_eight_mul_sub_one_even j (by omega)]
  push_cast
  linear_combination (6 * (j : ZMod 7) - 108 * (j : ZMod 7) ^ 2) * z7

lemma g2_three_dvd_K (m : ℕ) (hm : 1 ≤ m) (hK : 3 ∣ padicValNat 2 m + 1) :
    g2 (2 * m) = ((padicValNat 2 m + 1 : ℕ) : ZMod 7) * ((2 * m : ℕ) : ZMod 7) *
      (((2 * m : ℕ) : ZMod 7) - 1) := by
  obtain ⟨t, ht⟩ := hK
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · omega
    · exact hpos
  have h2m_v : padicValNat 2 (2 * m) = 3 * t := by
    rw [v_double m hm, ht]
  have hdvd : 8 ^ t ∣ 2 * m := by
    rw [show 8 ^ t = 2 ^ (3 * t) by rw [pow_mul]; norm_num]
    rw [← h2m_v]
    exact pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hdvd
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · simp at hu
      omega
    · exact hpos
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2u : 2 ∣ u := by omega
    have hdiv : 2 ^ (3 * t + 1) ∣ 2 * m := by
      rw [pow_succ, hu, show 8 ^ t = 2 ^ (3 * t) by rw [pow_mul]; norm_num]
      exact mul_dvd_mul_left _ h2u
    have hle := (padicValNat_dvd_iff_le (by omega : 2 * m ≠ 0)).1 hdiv
    omega
  rw [hu, ht]
  clear ht h2m_v hu
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [zero_add, mul_one, pow_one]
      rw [g2_eight_mul_odd u hu_odd]
      push_cast
      ring
    · have ih' := ih htpos
      have hev : Even (8 ^ t * u) := by
        obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        rw [hk, pow_succ']
        exact ⟨4 * (8 ^ k * u), by ring⟩
      have hstep := g2_eight_mul_even (8 ^ t * u) (Nat.mul_pos (pow_pos (by omega) _) hu_pos) hev
      rw [show 8 ^ (t + 1) * u = 8 * (8 ^ t * u) by ring,
        show g2 (8 * (8 ^ t * u)) = g2 (8 ^ t * u) + (g2 (8 * (8 ^ t * u)) - g2 (8 ^ t * u)) by ring,
        hstep, ih']
      push_cast
      have h8 : (8 : ZMod 7) = 1 := by decide
      rw [h8, one_pow, one_mul]
      ring

end OMA.Proof_oeis_a347928_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a347928_R1_H3_R1.H1 := by
  intro m hm hK3 hK7 hmod0 hmod1 hdvd
  open OMA.Proof_oeis_a347928_R1_H3_R1_H1 in
  have hc0 : c (2 * m) = 0 := a2_eq_zero_of_dvd_content _ hdvd
  have hg2_0 : g2 (2 * m) = 0 := by
    rw [g2, if_neg (by omega), hc0, mul_zero]
  have hg2_val := g2_three_dvd_K m hm hK3
  rw [hg2_0] at hg2_val
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hK_ne : ((padicValNat 2 m + 1 : ℕ) : ZMod 7) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hK7 h
  have hm0_ne : ((2 * m : ℕ) : ZMod 7) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hmod0 (Nat.mod_eq_zero_of_dvd h)
  have hm1_ne : ((2 * m : ℕ) : ZMod 7) - 1 ≠ 0 := by
    intro h
    have h1 : ((2 * m : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) := by
      simpa using sub_eq_zero.1 h
    rw [ZMod.natCast_eq_natCast_iff] at h1
    exact hmod1 (by simpa [Nat.ModEq] using h1)
  have hprod : ((padicValNat 2 m + 1 : ℕ) : ZMod 7) * ((2 * m : ℕ) : ZMod 7) *
      (((2 * m : ℕ) : ZMod 7) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK_ne hm0_ne) hm1_ne
  exact hprod hg2_val.symm
