import OMAStatements.S_mo_468409
import Mathlib

open OMA.S_mo_468409 Finset

namespace LensAux

def x (p b : ℕ) : ℤ := 2 * (b : ℤ) - p

def S (p : ℕ) := ∑ b ∈ Ico 1 p, x p b ^ 2

lemma first (p n : ℕ) :
    (∑ i ∈ Ico 1 (n+1), x p i) = (n : ℤ) * (n + 1 - (p : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega), ih]
    unfold x
    push_cast
    ring

lemma second (p : ℕ) (hp : 1 ≤ p) :
    3 * S p = (p : ℤ) * (p - 1 : ℤ) * (p - 2 : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  clear hp
  induction n with
  | zero => norm_num [S]
  | succ n ih =>
    unfold S at *
    rw [sum_Ico_succ_top (by omega)]
    have e (i : ℕ) : x (n+1+1) i ^ 2 = x (n+1) i ^ 2 - 2 * x (n+1) i + 1 := by
      unfold x
      push_cast
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, first, sum_const,
      Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
    unfold x at *
    push_cast at *
    linear_combination ih

variable {p q : ℕ}

lemma residue (hp : 1 ≤ p) (hc : q.Coprime p) {b : ℕ} (hb : b ∈ Ico 1 p) :
    b*q%p ∈ Ico 1 p := by
  have h : b*q%p ≠ 0 := by
    intro he
    have d := hc.symm.dvd_of_dvd_mul_right (show p ∣ b*q by
      exact Nat.dvd_of_mod_eq_zero he)
    exact (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2) d
  exact mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hp⟩

lemma perm (hp : 1 ≤ p) (hc : q.Coprime p) (f : ℕ → ℤ) :
    (∑ b ∈ Ico 1 p, f (b*q%p)) = ∑ b ∈ Ico 1 p, f b := by
  let : NeZero p := ⟨by omega⟩
  have inj : Set.InjOn (fun b => b*q%p) ↑(Ico 1 p) := by
    intro i hi j hj h
    change i*q%p = j*q%p at h
    have e := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [ZMod.natCast_mod, Nat.cast_mul] at e
    have a := congrArg ZMod.val (((ZMod.isUnit_iff_coprime q p).mpr hc).mul_right_cancel e)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_Ico.mp hi).2,
      Nat.mod_eq_of_lt (mem_Ico.mp hj).2] using a
  have eq : (Ico 1 p).image (fun b => b*q%p) = Ico 1 p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => residue hp hc h)
      (card_image_of_injOn inj).ge
  exact (sum_image (f := f) inj).symm.trans (congrArg (fun t => ∑ i ∈ t, f i) eq)

def F (p q : ℕ) := ∑ b ∈ Ico 1 p,
  (↑(b*q/p) : ℤ) * ((q : ℤ) - 1 - ↑(b*q/p))

lemma grid (hp : 1 ≤ p) (hq : 1 ≤ q) (hc : q.Coprime p) :
    (∑ a ∈ Ico 1 q, x q a * (↑(a*p/q) : ℤ)) = F p q := by
  have row (a : ℕ) (ha : a ∈ Ico 1 q) :
      x q a * (↑(a*p/q) : ℤ) =
        ∑ b ∈ Ico 1 p, if b*q ≤ a*p then x q a else 0 := by
    have lt : a*p/q < p := (Nat.div_lt_iff_lt_mul hq).mpr (by
      rw [mul_comm p]
      exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp ha).2 hp)
    have e : (Ico 1 p).filter (fun b => b*q ≤ a*p) = Ico 1 (a*p/q+1) := by
      ext b
      simp only [mem_filter, mem_Ico, ← Nat.le_div_iff_mul_le hq]
      omega
    rw [← sum_filter, e, sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro b hb
  have lt : b*q/p < q := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [mul_comm q]
    exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp hb).2 hq)
  have nn := Nat.zero_le (b*q/p)
  have ne (a : ℕ) : b*q ≠ a*p := by
    have h := (mem_Ico.mp (residue hp hc hb)).1
    intro he
    rw [he, Nat.mul_mod_left] at h
    omega
  have e : (Ico 1 q).filter (fun a => b*q ≤ a*p) = Ico (b*q/p+1) q := by
    ext a
    simp only [mem_filter, mem_Ico, le_iff_lt_or_eq (a := b*q) (b := a*p),
      ne a, or_false, ← Nat.div_lt_iff_lt_mul hp]
    omega
  have z : (∑ a ∈ Ico 1 q, x q a) = 0 := by
    have h := first q (q-1)
    rw [Nat.sub_add_cancel hq, Nat.cast_sub hq] at h
    rw [h]
    push_cast
    ring
  rw [← sum_filter, e]
  have h := sum_Ico_consecutive (f := x q) (show 1 ≤ b*q/p+1 by exact Nat.succ_pos _)
    (show b*q/p+1 ≤ q by omega)
  rw [first, z] at h
  linear_combination h

lemma form (q p : ℕ) :
    dedekindSumScaled q p = ∑ b ∈ Ico 1 p, x p b * x p (b*q%p) := rfl

lemma expandX (p q b : ℕ) :
    x p (b*q%p) = (q : ℤ) * x p b - p * (2 * (↑(b*q/p) : ℤ) + 1 - q) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div (b*q) p)
  unfold x
  simp only [Nat.cast_add, Nat.cast_mul] at h
  linear_combination 2 * h

lemma rev (hp : 1 ≤ p) (hq : 1 ≤ q) (hc : q.Coprime p) :
    dedekindSumScaled p q = (p : ℤ) * S q - 2 * q * F p q := by
  have z : (∑ a ∈ Ico 1 q, x q a) = 0 := by
    have h := first q (q-1)
    rw [Nat.sub_add_cancel hq, Nat.cast_sub hq] at h
    rw [h]
    push_cast
    ring
  rw [form, ← grid hp hq hc, ← sub_zero ((p : ℤ) * S q - _),
    ← mul_zero ((q : ℤ) * (1 - p)), ← z]
  unfold S
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [expandX]
  ring

lemma moment (hp : 1 ≤ p) (hc : q.Coprime p) :
    4 * (p : ℤ)^2 * F p q =
      (p : ℤ)^2 * (q - 1 : ℤ)^2 * (p - 1 : ℤ) -
      ((q : ℤ)^2 * S p - 2 * q * dedekindSumScaled q p + S p) := by
  have c : (∑ _i ∈ Ico 1 p, (1 : ℤ)) = (p : ℤ) - 1 := by
    simp [Nat.card_Ico, Nat.cast_sub hp]
  have s : S p = ∑ b ∈ Ico 1 p, x p (b*q%p)^2 := (perm hp hc (fun i => x p i ^ 2)).symm
  rw [← c, form]
  conv_rhs => rhs; rhs; rw [s]
  unfold F S
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [expandX]
  ring

lemma reciprocity (hp : 1 ≤ p) (hq : 1 ≤ q) (hc : q.Coprime p) :
    3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q =
      (p : ℤ) * q * ((p : ℤ)^2 + (q : ℤ)^2 + 1 - 3 * p * q) := by
  rw [rev hp hq hc]
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination -3 * (q : ℤ) * moment hp hc +
    2 * (p : ℤ)^3 * second q hq + (q : ℤ) * ((q : ℤ)^2 + 1) * second p hp

lemma integral (hp : 1 ≤ p) (q : ℕ) : (p : ℤ) ∣ 3 * dedekindSumScaled q p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : (dedekindSumScaled q p : ZMod p) = (q : ZMod p) * (S p : ZMod p) := by
    rw [form, S, Int.cast_sum, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [expandX]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero, Int.cast_pow]
    ring
  have h := congrArg (fun n : ℤ => (n : ZMod p)) (second p hp)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at h
  rw [Int.cast_mul, e, mul_left_comm, h, mul_zero]

variable {r : ℕ}

lemma valEq (hp : 1 ≤ p) {a b : ℕ} (h : (a : ZMod p) = b) :
    a % p = b % p := by
  let : NeZero p := ⟨by omega⟩
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

lemma same (hp : 1 ≤ p) (h : (r : ZMod p) = q) :
    dedekindSumScaled r p = dedekindSumScaled q p := by
  rw [form, form]
  apply sum_congr rfl
  intro b _
  rw [valEq hp (a := b*r) (b := b*q) (by rw [Nat.cast_mul, Nat.cast_mul, h])]

lemma opp (hp : 1 ≤ p) (hc : q.Coprime p) (h : (r : ZMod p) = -q) :
    dedekindSumScaled r p = -dedekindSumScaled q p := by
  let : NeZero p := ⟨by omega⟩
  rw [form, form, ← sum_neg_distrib]
  apply sum_congr rfl
  intro b hb
  have t := mem_Ico.mp (residue hp hc hb)
  have nz : NeZero ((↑(b*q) : ZMod p)) := by
    constructor
    intro he
    have e := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_zero] at e
    omega
  have eq : b*r%p = p - b*q%p := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast p (b*q), Nat.cast_mul b r, h,
      mul_neg, ← Nat.cast_mul, ZMod.val_neg_of_ne_zero]
  rw [eq]
  unfold x
  rw [Nat.cast_sub t.2.le]
  ring

lemma inverse (hp : 1 ≤ p) (hc : q.Coprime p) (h : (q : ZMod p) * r = 1) :
    dedekindSumScaled r p = dedekindSumScaled q p := by
  rw [form, form, ← perm hp hc (fun b => x p b * x p (b*r%p))]
  apply sum_congr rfl
  intro b hb
  have e : (b*q%p)*r%p = b := by
    have a := valEq hp (a := (b*q%p)*r) (b := b) (by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, h, mul_one])
    rwa [Nat.mod_eq_of_lt (mem_Ico.mp hb).2] at a
  rw [e, mul_comm]

lemma negInv (hp : 1 ≤ p) (hc : q.Coprime p) (hr : r.Coprime p)
    (h : (q : ZMod p) * r = -1) :
    dedekindSumScaled r p = -dedekindSumScaled q p := by
  let : NeZero p := ⟨by omega⟩
  let n := (-(r : ZMod p)).val
  have e : (n : ZMod p) = -r := ZMod.natCast_zmod_val _
  have i := inverse hp hc (r := n) (by rw [e, mul_neg, h, neg_neg])
  rw [opp hp hr e] at i
  omega

lemma vanish (hp : 1 ≤ p) (hq : 1 ≤ q) (hc : q.Coprime p) :
    dedekindSumScaled q p = 0 ↔ (q : ZMod p)^2 = -1 := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := integral hq p
    have t := reciprocity hp hq hc
    rw [he, mul_zero, zero_add] at t
    have eq : (p : ℤ) * k = (p : ℤ)^2 + (q : ℤ)^2 + 1 - 3 * p * q := by
      apply mul_left_cancel₀ (show (p : ℤ) * q ≠ 0 by positivity)
      linear_combination t - (p : ℤ)^2 * hk
    have m := congrArg (fun z : ℤ => (z : ZMod p)) eq
    simp at m
    exact eq_neg_of_add_eq_zero_left m.symm
  · intro he
    rw [pow_two] at he
    have := negInv hp hc hc he
    omega

lemma classify (hp : 2 ≤ p) (hc : q.Coprime p) (hr : r.Coprime p) :
    (lensHomeo p q r ∧ dedekindSumScaled q p = dedekindSumScaled r p) ↔
      lensOrientHomeo p q r := by
  have h : 1 ≤ p := by omega
  constructor
  · rintro ⟨ho, d⟩
    have key (e : dedekindSumScaled r p = -dedekindSumScaled q p) :
        (q : ZMod p)^2 = -1 := by
      have hq : 1 ≤ q := by
        by_contra! h0
        have : q = 0 := by omega
        simp [this] at hc
        omega
      exact (vanish h hq hc).mp (by omega)
    rcases ho with a | a | a | a
    · exact Or.inl a
    · have k := key (opp h hc a)
      right
      rw [a, mul_neg, ← pow_two, k, neg_neg]
    · exact Or.inr a
    · have k := key (negInv h hc hr a)
      left
      apply ((ZMod.isUnit_iff_coprime q p).mpr hc).mul_left_cancel
      rw [a, ← pow_two, k]
  · rintro (a | a)
    · exact ⟨Or.inl a, (same h a).symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inl a)), (inverse h hc a).symm⟩

lemma positive (hp : 5 ≤ p) : 0 < dedekindSumScaled 1 p := by
  have e : dedekindSumScaled 1 p = S p := by
    rw [form, S]
    apply sum_congr rfl
    intro b hb
    rw [mul_one, Nat.mod_eq_of_lt (mem_Ico.mp hb).2, pow_two]
  rw [e]
  have h := second p (by omega)
  have a : 0 < (p : ℤ) - 1 := by omega
  have b : 0 < (p : ℤ) - 2 := by omega
  have : 0 < 3 * S p := by rw [h]; positivity
  omega

end LensAux

open LensAux

theorem OMA.solution : type_of% @OMA.S_mo_468409.main := by
  refine ⟨fun _ _ _ hp hc hr => classify hp hc hr, ?_, ?_, ?_⟩
  · intro p q hp hq hc
    exact ⟨reciprocity hp hq hc, integral hp q, fun _ => vanish hp hq hc⟩
  · intro p a b hn ho ht
    obtain ⟨u, hu⟩ := ht
    rcases ho with h | h | h | h
    · exact Or.inl h
    · exfalso
      apply hn
      refine ⟨(u : ZMod p) * ↑(a⁻¹), ?_⟩
      rw [mul_pow, ← hu, h, mul_neg, ← pow_two, neg_mul, ← mul_pow,
        Units.mul_inv, one_pow]
    · exact Or.inr h
    · exact (hn ⟨u, hu.symm.trans h⟩).elim
  · intro p hp hs
    have h : ((p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have ne : (-1 : ZMod p) ≠ 1 := by
      intro he
      have e := valEq (p := p) (by omega) (a := 2) (b := 0) (by
        push_cast
        calc
          (2 : ZMod p) = 1 + 1 := by ring
          _ = 0 := by nth_rw 1 [← he]; ring)
      rw [Nat.mod_eq_of_lt (by omega : 2 < p), Nat.zero_mod] at e
      omega
    obtain ⟨u, hu⟩ := hs
    have d := opp (p := p) (q := 1) (r := p-1) (by omega) (Nat.coprime_one_left _)
      (by simpa using h)
    have pos := positive hp
    rw [h]
    exact ⟨Or.inr (Or.inl rfl), ⟨u, by rw [one_mul, hu]⟩,
      by simp [lensOrientHomeo, ne], by omega, pos⟩
