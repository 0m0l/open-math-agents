import OMAReductions.R_oeis_a362726_R1_H3_R1_H3_R1
import Mathlib

universe u

namespace OMA.A357506Steps.CosterMod3a
open Finset Nat
theorem fact_split (p : ℕ) (hp : p.Prime) : ∀ n : ℕ,
    n ! = p ^ (n / p) * (n / p) ! * ∏ m ∈ range (n + 1), (if p ∣ m then 1 else m)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, fact_split p hp n, prod_range_succ _ (n + 1)]
    by_cases h : p ∣ n + 1
    · have h1 : (n + 1) / p = n / p + 1 := Nat.succ_div_of_dvd h
      have h2 : n + 1 = p * (n / p + 1) := by
        rw [← h1]; exact (Nat.mul_div_cancel' h).symm
      rw [if_pos h, h1, Nat.factorial_succ (n / p), pow_succ]
      generalize (∏ m ∈ range (n + 1), (if p ∣ m then 1 else m)) = P
      nth_rewrite 1 [h2]
      ring
    · have h1 : (n + 1) / p = n / p := Nat.succ_div_of_not_dvd h
      rw [if_neg h, h1]
      ring
theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht
theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw
theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
theorem lift_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ((p : ZMod (p ^ (3 * r))) ^ r) ^ 2 *
      ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2
        = 0 := by
  have : NeZero (p ^ (3 * r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : p ^ r ∣ p ^ (3 * r) := pow_dvd_pow p (by omega)
  set x := ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m),
    (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2 with hx
  have hφ : ZMod.castHom hdvd (ZMod (p ^ r)) x = 0 := by
    rw [hx, map_sum, ← filter_inv_sq_sum p r hp h5 hr]
    apply sum_congr rfl
    intro m hm
    rw [mem_filter] at hm
    rw [map_pow]
    congr 1
    have h1 := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp hm.2 (3 * r))
    have h2 := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp hm.2 r)
    have h3 := congrArg (ZMod.castHom hdvd (ZMod (p ^ r))) h1
    rw [map_mul, map_natCast, map_one] at h3
    linear_combination (((m : ℕ) : ZMod (p ^ r))⁻¹) * h3 -
      (ZMod.castHom hdvd (ZMod (p ^ r)) (((m : ℕ) : ZMod (p ^ (3 * r)))⁻¹)) * h2
  have hv : (x.val : ZMod (p ^ r)) = 0 := by
    have := map_natCast (ZMod.castHom hdvd (ZMod (p ^ r))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hφ
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  rw [← ZMod.natCast_zmod_val x, hy]
  have hz : ((p : ZMod (p ^ (3 * r)))) ^ (3 * r) = 0 := by exact_mod_cast ZMod.natCast_self (p ^ (3 * r))
  push_cast
  linear_combination ((y : ZMod (p ^ (3 * r)))) * hz
theorem reflect_prod {M : Type*} [CommMonoid M] (p r : ℕ) (hr : 1 ≤ r)
    (f : ℕ → M) :
    ∏ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), f (p ^ r - m) =
      ∏ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), f m := by
  have hN : p ∣ p ^ r := dvd_pow_self p (by omega)
  have key : ∀ a ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m),
      p ^ r - a ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hN hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun m => p ^ r - m) (fun m => p ^ r - m) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
theorem CP {p : ℕ} (hp : p.Prime) : ∀ k, k < p →
    (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) = 1
  | 0, _ => by simp
  | k + 1, hk => by
    have := Fact.mk hp
    have ih := CP hp k (by omega)
    have e := Nat.choose_succ_right_eq (p - 1) k
    have e' : (((p - 1).choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        (((p - 1).choose k : ℕ) : ZMod p) * (-((k + 1 : ℕ) : ZMod p)) := by
      have h2 : (((p - 1 - k : ℕ)) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
        have h3 : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, show p - 1 - k + (k + 1) = p by omega, ZMod.natCast_self]
        linear_combination h3
      rw [← h2]
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk
    have e2 : (((p - 1).choose (k + 1) : ℕ) : ZMod p) = -(((p - 1).choose k : ℕ) : ZMod p) := by
      apply mul_right_cancel₀ hne
      linear_combination e'
    rw [e2, pow_succ]
    linear_combination ih
theorem block (p i : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), (p * i + m) ≡
      ∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m [MOD p ^ 3] := by
  set U := (range p).filter (fun m => ¬ p ∣ m) with hU
  have memU : ∀ m ∈ U, m < p ∧ ¬ p ∣ m := by
    intro m hm; rw [hU, mem_filter, mem_range] at hm; exact hm
  have memU' : ∀ m ∈ U, ¬ p ∣ p - m := by
    intro m hm hd
    have h := memU m hm
    have := Nat.dvd_sub (dvd_refl p) hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  have refl : ∀ f : ℕ → ℕ, ∏ m ∈ U, f (p - m) = ∏ m ∈ U, f m := by
    intro f
    have := reflect_prod p 1 le_rfl f
    simpa only [pow_one] using this
  set G := ∏ m ∈ U, (p * i + m) with hG
  set F := ∏ m ∈ U, m with hF
  have hG2 : G * G = ∏ m ∈ U, ((p * i + m) * (p * i + (p - m))) := by
    rw [prod_mul_distrib, hG]
    congr 1
    exact (refl (fun m => p * i + m)).symm
  have hF2 : F * F = ∏ m ∈ U, (m * (p - m)) := by
    rw [prod_mul_distrib, hF]
    congr 1
    exact (refl (fun m => m)).symm
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ 3)
  have hsq : ((G : ℕ) : ZMod (p ^ 3)) ^ 2 = ((F : ℕ) : ZMod (p ^ 3)) ^ 2 := by
    have e1 : ((G : ℕ) : ZMod (p ^ 3)) ^ 2 =
        ∏ m ∈ U, ((m : ZMod (p ^ 3)) * ((p - m : ℕ) : ZMod (p ^ 3)) +
          (p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1))) := by
      rw [sq, ← Nat.cast_mul, hG2, Nat.cast_prod]
      apply prod_congr rfl
      intro m hm
      have hx : ((p - m : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - m := by
        rw [Nat.cast_sub (memU m hm).1.le]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hx]
      ring
    have e2 : ((F : ℕ) : ZMod (p ^ 3)) ^ 2 =
        ∏ m ∈ U, ((m : ZMod (p ^ 3)) * ((p - m : ℕ) : ZMod (p ^ 3))) := by
      rw [sq, ← Nat.cast_mul, hF2, Nat.cast_prod]
      apply prod_congr rfl
      intro m _
      push_cast
      ring
    have ht : ((p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1))) ^ 2 = 0 := by
      linear_combination ((p : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)) ^ 2) * hz3
    rw [e1, e2, prod_add_sq (fun m : ℕ => (m : ZMod (p ^ 3)) * ((p - m : ℕ) : ZMod (p ^ 3)))
      (fun m : ℕ => ((m : ℕ) : ZMod (p ^ 3))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 3))⁻¹)
      ((p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1))) ht U]
    · have hs : (p : ZMod (p ^ 3)) ^ 2 * ((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)) *
          ∑ m ∈ U, ((m : ℕ) : ZMod (p ^ 3))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 3))⁻¹ =
          -((i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)) *
            ((p : ZMod (p ^ 3)) ^ 2 * ∑ m ∈ U, (((m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2) := by
        rw [mul_sum, mul_sum, mul_sum]
        apply sum_congr rfl
        intro m hm
        have hmi := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp (memU m hm).2 3)
        have hxj := ZMod.coe_mul_inv_eq_one (p - m) (coprime_of_not_dvd hp (memU' m hm) 3)
        have hx : ((p - m : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - m := by
          rw [Nat.cast_sub (memU m hm).1.le]
        set a := ((m : ℕ) : ZMod (p ^ 3))⁻¹
        set b := ((p - m : ℕ) : ZMod (p ^ 3))⁻¹
        set x := ((p - m : ℕ) : ZMod (p ^ 3))
        set I := (i : ZMod (p ^ 3)) * ((i : ZMod (p ^ 3)) + 1)
        set q := (p : ZMod (p ^ 3))
        linear_combination (-(q ^ 2 * I * a ^ 2)) * hxj + (-(q ^ 2 * I * a * b)) * hmi +
          (q ^ 2 * I * a ^ 2 * b) * hx + (I * a ^ 2 * b) * hz3
      have hl : ((p : ZMod (p ^ 3)) ^ 1) ^ 2 * ∑ m ∈ (range (p ^ 1)).filter (fun m => ¬ p ∣ m),
          (((m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 = 0 := lift_inv_sq_sum p 1 hp h5 le_rfl
      simp only [pow_one] at hl
      rw [hs, hl]
      ring
    · intro m hm
      have hmi := ZMod.coe_mul_inv_eq_one m (coprime_of_not_dvd hp (memU m hm).2 3)
      have hxj := ZMod.coe_mul_inv_eq_one (p - m) (coprime_of_not_dvd hp (memU' m hm) 3)
      linear_combination (((p - m : ℕ) : ZMod (p ^ 3)) *
        ((p - m : ℕ) : ZMod (p ^ 3))⁻¹) * hmi + hxj
  have hGF : ¬ p ∣ G + F := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (G + F) p).2 hd
    have hGp : ((G : ℕ) : ZMod p) = ((F : ℕ) : ZMod p) := by
      rw [hG, hF, Nat.cast_prod, Nat.cast_prod]
      apply prod_congr rfl
      intro m _
      have : ((p * i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 (dvd_mul_right p i)
      rw [Nat.cast_add, this, zero_add]
    have hF0 : ((F : ℕ) : ZMod p) ≠ 0 := by
      rw [hF, Nat.cast_prod, prod_ne_zero_iff]
      intro m hm h
      exact (memU m hm).2 ((ZMod.natCast_eq_zero_iff m p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    rw [Nat.cast_add, hGp] at h0
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hw := ZMod.coe_mul_inv_eq_one (G + F) (coprime_of_not_dvd hp hGF 3)
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at hw
  linear_combination (-(((G : ℕ) : ZMod (p ^ 3)) - (F : ZMod (p ^ 3)))) * hw +
    ((((G : ℕ) : ZMod (p ^ 3)) + (F : ZMod (p ^ 3)))⁻¹) * hsq
theorem blocks (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ∀ a : ℕ,
    ((∏ m ∈ range (p * a), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) =
      ((∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m : ℕ) : ZMod (p ^ 3)) ^ a
  | 0 => by simp
  | a + 1 => by
    rw [Nat.mul_succ, prod_range_add, Nat.cast_mul, blocks p hp h5 a]
    have hb : ((∏ x ∈ range p, (if p ∣ p * a + x then 1 else p * a + x) : ℕ) : ZMod (p ^ 3)) =
        ((∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m : ℕ) : ZMod (p ^ 3)) := by
      rw [← (ZMod.natCast_eq_natCast_iff _ _ _).2 (block p a hp h5), prod_filter]
      congr 1
      apply prod_congr rfl
      intro x _
      have e : p ∣ p * a + x ↔ p ∣ x := (Nat.dvd_add_right (dvd_mul_right p a))
      by_cases h : p ∣ x <;> simp [h, e]
    rw [hb]
    ring
theorem fac_mul (p a : ℕ) (hp : p.Prime) :
    (p * a)! = p ^ a * a ! * ∏ m ∈ range (p * a), (if p ∣ m then 1 else m) := by
  have h := fact_split p hp (p * a)
  rw [Nat.mul_div_cancel_left a hp.pos, prod_range_succ, if_pos (dvd_mul_right p a), mul_one] at h
  exact h
theorem choose_id1 (p : ℕ) (hp : 0 < p) (F : ℕ → ℕ) (hF : ∀ c, (p * c)! = p ^ c * c ! * F c)
    (b c : ℕ) : (p * (c + b)).choose (p * b) * F b * F c = (c + b).choose b * F (c + b) := by
  have hK := Nat.add_choose_mul_factorial_mul_factorial (p * c) (p * b)
  rw [← Nat.mul_add, hF, hF, hF] at hK
  have hL := Nat.add_choose_mul_factorial_mul_factorial c b
  rw [← hL] at hK
  have hpos : 0 < p ^ (c + b) * c ! * b ! := by
    have := pow_pos hp (c + b)
    have := Nat.factorial_pos c
    have := Nat.factorial_pos b
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ (c + b) * c ! * b ! * ((p * (c + b)).choose (p * b) * F b * F c)
      = (p * (c + b)).choose (p * b) * (p ^ c * c ! * F c) * (p ^ b * b ! * F b) := by ring
    _ = p ^ (c + b) * ((c + b).choose b * c ! * b !) * F (c + b) := hK
    _ = p ^ (c + b) * c ! * b ! * ((c + b).choose b * F (c + b)) := by ring
theorem cancel3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X Y b c : ℕ)
    (h : X * (∏ m ∈ range (p * b), (if p ∣ m then 1 else m)) *
      (∏ m ∈ range (p * c), (if p ∣ m then 1 else m)) =
      Y * ∏ m ∈ range (p * (b + c)), (if p ∣ m then 1 else m)) :
    (X : ZMod (p ^ 3)) = Y := by
  have h' : (X : ZMod (p ^ 3)) * ((∏ m ∈ range (p * b), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) *
      ((∏ m ∈ range (p * c), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) =
      (Y : ZMod (p ^ 3)) * ((∏ m ∈ range (p * (b + c)), (if p ∣ m then 1 else m) : ℕ) : ZMod (p ^ 3)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, h]
  rw [blocks p hp h5 b, blocks p hp h5 c, blocks p hp h5 (b + c)] at h'
  set W := ∏ m ∈ (range p).filter (fun m => ¬ p ∣ m), m with hW
  have hWc : Nat.Coprime W (p ^ 3) := by
    rw [hW]
    apply Nat.Coprime.prod_left
    intro m hm
    rw [mem_filter] at hm
    exact coprime_of_not_dvd hp hm.2 _
  have hw := ZMod.coe_mul_inv_eq_one W hWc
  have hu : ((W : ZMod (p ^ 3))) ^ (b + c) * ((W : ZMod (p ^ 3))⁻¹) ^ (b + c) = 1 := by
    rw [← mul_pow, hw, one_pow]
  linear_combination (((W : ZMod (p ^ 3))⁻¹) ^ (b + c)) * h' + ((Y : ZMod (p ^ 3)) - X) * hu
theorem jac1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) (hb : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ZMod (p ^ 3)) = ((a.choose b : ℕ) : ZMod (p ^ 3)) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  apply cancel3 p hp h5 _ _ b c
  have := choose_id1 p hp.pos (fun c => ∏ m ∈ range (p * c), (if p ∣ m then 1 else m))
    (fun c => fac_mul p c hp) b c
  rw [this, Nat.add_comm b c]
end OMA.A357506Steps.CosterMod3a

namespace OMA.A357506Steps.CosterSPA
open Finset Nat
theorem cast_inv {a b : ℕ} (hab : a ∣ b) (k : ℕ) (hk : Nat.Coprime k b) :
    ZMod.castHom hab (ZMod a) ((k : ZMod b)⁻¹) = (k : ZMod a)⁻¹ := by
  have hk' : Nat.Coprime k a := Nat.Coprime.coprime_dvd_right hab hk
  have h1 := ZMod.coe_mul_inv_eq_one k hk
  have h2 := ZMod.coe_mul_inv_eq_one k hk'
  have h3 := congrArg (ZMod.castHom hab (ZMod a)) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination ((k : ZMod a)⁻¹) * h3 - (ZMod.castHom hab (ZMod a) ((k : ZMod b)⁻¹)) * h2
theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem not_dvd_blk (p q u : ℕ) (hu : u + 1 < p) : ¬ p ∣ p * q + u + 1 := by
  intro h
  rw [add_assoc] at h
  have h2 : p ∣ u + 1 := (Nat.dvd_add_right (dvd_mul_right p q)).1 h
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
theorem reindex {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0 < p) (f : ℕ → R) : ∀ M : ℕ,
    ∑ k ∈ (range (p * M)).filter (fun k => ¬ p ∣ k), f k =
      ∑ q ∈ range M, ∑ u ∈ range (p - 1), f (p * q + u + 1)
  | 0 => by simp
  | M + 1 => by
    rw [sum_filter, Nat.mul_succ, sum_range_add, ← sum_filter, reindex p hp f M, sum_range_succ]
    congr 1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ', Nat.add_sub_cancel]
    simp only [add_zero, dvd_mul_right, not_true_eq_false, if_false]
    apply sum_congr rfl
    intro u hu
    rw [mem_range] at hu
    have hnd := not_dvd_blk (p' + 1) M u (by omega)
    rw [if_pos (by rw [← add_assoc]; exact hnd), ← add_assoc]
end OMA.A357506Steps.CosterSPA

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
theorem md_div (p a b : ℕ) (hb : b < p) : (p * a + b) % p = b ∧ (p * a + b) / p = a := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

theorem lucas2 (p a b c d : ℕ) [Fact p.Prime] (hb : b < p) (hd : d < p) :
    (((p * a + b).choose (p * c + d) : ℕ) : ZMod p) =
      ((b.choose d : ℕ) : ZMod p) * ((a.choose c : ℕ) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * a + b) (k := p * c + d) (p := p)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  rw [h, (md_div p a b hb).1, (md_div p a b hb).2, (md_div p c d hd).1, (md_div p c d hd).2]
  push_cast
  ring

theorem termB_eq (p N k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) (hN : 0 < N) (e : ℕ) :
    (((N.choose k ^ 2 * (N + k).choose k : ℕ)) : ZMod (p ^ e)) =
      ((N : ℕ) : ZMod (p ^ e)) ^ 2 * ((((N - 1).choose (k - 1) ^ 2 * (N + k).choose k : ℕ) : ZMod (p ^ e)) *
          ((k : ZMod (p ^ e))⁻¹) ^ 2) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero p)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have key1 := Nat.add_one_mul_choose_eq n j
  have hinv := ZMod.coe_mul_inv_eq_one (j + 1) (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk e)
  rw [show n + 1 - 1 = n by omega, show j + 1 - 1 = j by omega]
  have k1 : ((n + 1 : ℕ) : ZMod (p ^ e)) * (n.choose j : ZMod (p ^ e)) =
      ((n + 1).choose (j + 1) : ZMod (p ^ e)) * ((j + 1 : ℕ) : ZMod (p ^ e)) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod (p ^ e))) key1
  simp only [Nat.cast_mul, Nat.cast_pow]
  set i := ((j + 1 : ℕ) : ZMod (p ^ e))⁻¹
  set x := ((j + 1 : ℕ) : ZMod (p ^ e))
  set ν := ((n + 1 : ℕ) : ZMod (p ^ e))
  set c := (((n + 1).choose (j + 1) : ℕ) : ZMod (p ^ e))
  set d := ((n.choose j : ℕ) : ZMod (p ^ e))
  have hc : c = ν * d * i := by linear_combination (-i) * k1 - c * hinv
  rw [hc]
  ring
theorem cp_sq (p u : ℕ) [Fact p.Prime] (hu : u < p) : (((p - 1).choose u : ℕ) : ZMod p) ^ 2 = 1 := by
  have h := OMA.A357506Steps.CosterMod3a.CP (Fact.out (p := p.Prime)) u hu
  have hs : ((-1 : ZMod p) ^ u) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-(((p - 1).choose u : ℕ) : ZMod p) ^ 2) * hs +
    ((-1 : ZMod p) ^ u * (((p - 1).choose u : ℕ) : ZMod p) + 1) * h
theorem inv_sq_sum_p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ u ∈ range (p - 1), (((u + 1 : ℕ) : ZMod p)⁻¹) ^ 2 = 0 := by
  have h := OMA.A357506Steps.CosterMod3a.filter_inv_sq_sum p 1 hp h5 le_rfl
  rw [show p ^ 1 = p from pow_one p] at h
  have h2 := OMA.A357506Steps.CosterSPA.reindex p hp.pos (fun k => (((k : ℕ) : ZMod p)⁻¹) ^ 2) 1
  simp only [mul_one, sum_range_one, mul_zero, zero_add] at h2
  rw [← h2]
  exact h

theorem off_modp (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ (range (p * m)).filter (fun k => ¬ p ∣ k),
      ((((p * m - 1).choose (k - 1) ^ 2 * (p * m + k).choose k : ℕ) : ZMod p) * ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  have := Fact.mk hp
  rw [OMA.A357506Steps.CosterSPA.reindex p hp.pos _ m]
  have hterm : ∀ q ∈ range m, ∀ u ∈ range (p - 1),
      ((((p * m - 1).choose (p * q + u + 1 - 1) ^ 2 * (p * m + (p * q + u + 1)).choose (p * q + u + 1) : ℕ) :
          ZMod p) * (((p * q + u + 1 : ℕ) : ZMod p)⁻¹) ^ 2) =
        (((m - 1).choose q : ℕ) : ZMod p) ^ 2 * (((m + q).choose q : ℕ) : ZMod p) *
          (((u + 1 : ℕ) : ZMod p)⁻¹) ^ 2 := by
    intro q hq u hu
    rw [mem_range] at hq hu
    have e1 : p * m - 1 = p * (m - 1) + (p - 1) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
      have := hp.one_lt
      generalize p * m' = A
      omega
    have e2 : p * q + u + 1 - 1 = p * q + u := by omega
    have e3 : p * m + (p * q + u + 1) = p * (m + q) + (u + 1) := by ring
    have e4 : p * q + u + 1 = p * q + (u + 1) := by ring
    rw [e2, e3, e4, e1, Nat.cast_mul, Nat.cast_pow, lucas2 p (m - 1) (p - 1) q u (by omega) (by omega),
      lucas2 p (m + q) (u + 1) q (u + 1) (by omega) (by omega), Nat.choose_self]
    have hcast : ((p * q + (u + 1) : ℕ) : ZMod p) = ((u + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hcast]
    have hc := cp_sq p u (by omega)
    push_cast at hc ⊢
    linear_combination (((m - 1).choose q : ZMod p) ^ 2 * ((m + q).choose q : ZMod p) *
      (((u : ZMod p) + 1)⁻¹) ^ 2) * hc
  rw [sum_congr rfl (fun q hq => sum_congr rfl (fun u hu => hterm q hq u hu))]
  apply sum_eq_zero
  intro q _
  rw [← mul_sum, inv_sq_sum_p p hp h5, mul_zero]

theorem bb_pm3 (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (((Classical.choose OMA.SisterRank1.bb_ex) (p * m) : ℤ) : ZMod (p ^ 3)) = (((Classical.choose OMA.SisterRank1.bb_ex) m : ℤ) : ZMod (p ^ 3)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  simp only [OMA.SisterRank1.bb_def]
  push_cast
  rw [split_sum p m hp.pos]
  have hfil : (range (p * m + 1)).filter (fun j => ¬ p ∣ j) = (range (p * m)).filter (fun j => ¬ p ∣ j) := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hk, hpk⟩
      refine ⟨?_, hpk⟩
      rcases Nat.lt_or_ge k (p * m) with h | h
      · exact h
      · exfalso
        have : k = p * m := by omega
        exact hpk (this ▸ dvd_mul_right p m)
    · rintro ⟨hk, hpk⟩
      exact ⟨by omega, hpk⟩
  have hoff : ∑ j ∈ (range (p * m + 1)).filter (fun j => ¬ p ∣ j),
      (((p * m).choose j : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p * m + j).choose j : ℕ) : ZMod (p ^ 3)) = 0 := by
    rw [hfil]
    set U := (range (p * m)).filter (fun k => ¬ p ∣ k) with hU
    set Y := ∑ k ∈ U, ((((p * m - 1).choose (k - 1) ^ 2 * (p * m + k).choose k : ℕ) : ZMod (p ^ 3)) *
      ((k : ZMod (p ^ 3))⁻¹) ^ 2) with hY
    have hsum : ∑ k ∈ U, (((p * m).choose k : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p * m + k).choose k : ℕ) : ZMod (p ^ 3)) =
        ((p * m : ℕ) : ZMod (p ^ 3)) ^ 2 * Y := by
      rw [hY, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [hU, mem_filter] at hk
      have := termB_eq p (p * m) k hp hk.2 (Nat.mul_pos hp.pos hm) 3
      push_cast at this ⊢
      rw [this]
    rw [hsum]
    have hdvd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
    have hφ : ZMod.castHom hdvd (ZMod p) Y = 0 := by
      rw [← off_modp p m hp h5, hY, map_sum]
      apply sum_congr rfl
      intro k hk
      rw [hU, mem_filter] at hk
      have hci := OMA.A357506Steps.CosterSPA.cast_inv hdvd k
        (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk.2 3)
      rw [map_mul, map_pow, map_natCast, hci]
    have hv : (Y.val : ZMod p) = 0 := by
      have := map_natCast (ZMod.castHom hdvd (ZMod p)) Y.val
      rw [ZMod.natCast_zmod_val] at this
      rw [← this]; exact hφ
    obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
    rw [← ZMod.natCast_zmod_val Y, hy]
    have hz : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
    push_cast
    linear_combination ((m : ZMod (p ^ 3)) ^ 2 * (y : ZMod (p ^ 3))) * hz
  rw [hoff, add_zero]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [← mul_add, OMA.A357506Steps.CosterMod3a.jac1 p hp h5 m k (by omega),
    OMA.A357506Steps.CosterMod3a.jac1 p hp h5 (m + k) k (by omega)]
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
theorem inv_sum_p (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ∑ u ∈ range (p - 1), (((u + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
  have := Fact.mk hp
  set S := ∑ u ∈ range (p - 1), (((u + 1 : ℕ) : ZMod p))⁻¹ with hS
  have e : S = -S := by
    conv_lhs => rw [hS, ← sum_range_reflect]
    rw [hS, ← sum_neg_distrib]
    refine sum_congr rfl (fun u hu => ?_)
    have hu' := mem_range.1 hu
    have : ((p - 1 - 1 - u + 1 : ℕ) : ZMod p) = -((u + 1 : ℕ) : ZMod p) := by
      rw [show p - 1 - 1 - u + 1 = p - (u + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [this, inv_neg]
  have h2 : (2 : ZMod p) * S = 0 := by linear_combination e
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  exact (mul_eq_zero.1 h2).resolve_left h2ne

theorem chooseA (p a j : ℕ) (hp : p.Prime) (hpa : ¬ p ∣ a) (hj : j < a) :
    (((p * a - 1).choose (p * j) : ℕ) : ZMod (p ^ 2)) = (((a - 1).choose j : ℕ) : ZMod (p ^ 2)) := by
  have hp0 := hp.pos
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have hpos : 0 < p * (n + 1) := Nat.mul_pos hp0 (by omega)
  have e1 := Nat.choose_mul_succ_eq (p * (n + 1) - 1) (p * j)
  rw [show p * (n + 1) - 1 + 1 = p * (n + 1) by omega, ← Nat.mul_sub] at e1
  have e1' : (p * (n + 1) - 1).choose (p * j) * (n + 1) = (p * (n + 1)).choose (p * j) * (n + 1 - j) := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    calc p * ((p * (n + 1) - 1).choose (p * j) * (n + 1))
        = (p * (n + 1) - 1).choose (p * j) * (p * (n + 1)) := by ring
      _ = (p * (n + 1)).choose (p * j) * (p * (n + 1 - j)) := e1
      _ = p * ((p * (n + 1)).choose (p * j) * (n + 1 - j)) := by ring
  have c1 := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) e1'
  have c2 := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) (Nat.choose_mul_succ_eq n j)
  simp only [Nat.cast_mul] at c1 c2
  rw [choose_mul_mod_sq p hp] at c1
  have hinv := ZMod.coe_mul_inv_eq_one (n + 1) (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hpa 2)
  rw [show n + 1 - 1 = n by omega]
  linear_combination (((n + 1 : ℕ) : ZMod (p ^ 2))⁻¹) * (c1 - c2)
    - ((((p * (n + 1) - 1).choose (p * j) : ℕ) : ZMod (p ^ 2)) - ((n.choose j : ℕ) : ZMod (p ^ 2))) * hinv

theorem bb_pm1_sq (p m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m) (hmp : 2 * m ≤ p) :
    (((Classical.choose OMA.SisterRank1.bb_ex) (p * m - 1) : ℤ) : ZMod (p ^ 2)) = (((Classical.choose OMA.SisterRank1.bb_ex) (m - 1) : ℤ) : ZMod (p ^ 2)) := by
  have := Fact.mk hp
  have hp0 := hp.pos
  have hN : 1 ≤ p * m := Nat.mul_pos hp0 hm
  simp only [OMA.SisterRank1.bb_def]
  push_cast
  rw [show p * m - 1 + 1 = p * m by omega, show m - 1 + 1 = m by omega]
  rw [← sum_filter_add_sum_filter_not (range (p * m)) (fun k => p ∣ k)]
  have himg : (range (p * m)).filter (fun k => p ∣ k) = (range m).image (fun j => p * j) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, j, rfl⟩
      exact ⟨j, Nat.lt_of_mul_lt_mul_left hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hp0, dvd_mul_right p j⟩
  rw [himg, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]

  set U := (range (p * m)).filter (fun k => ¬ p ∣ k) with hU
  set Y := ∑ k ∈ U, (((p * m - 1).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 *
      (((p * m - 1 + k).choose (k - 1) : ℕ) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹) with hY
  have hsum : ∑ k ∈ U, (((p * m - 1).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 *
      (((p * m - 1 + k).choose k : ℕ) : ZMod (p ^ 2)) = ((p * m : ℕ) : ZMod (p ^ 2)) * Y := by
    rw [hY, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hU, mem_filter] at hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by
      have : k ≠ 0 := by rintro rfl; exact hk.2 (dvd_zero p)
      omega⟩
    have e := Nat.choose_succ_right_eq (p * m - 1 + (i + 1)) i
    rw [show p * m - 1 + (i + 1) - i = p * m by omega] at e
    have c := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) e
    have hinv := ZMod.coe_mul_inv_eq_one (i + 1) (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk.2 2)
    rw [show i + 1 - 1 = i by omega]
    simp only [Nat.cast_mul, ← Nat.add_assoc] at c ⊢
    linear_combination (((p * m - 1).choose (i + 1) : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) * c
      - (((p * m - 1).choose (i + 1) : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((p * m - 1 + i + 1).choose (i + 1) : ℕ) : ZMod (p ^ 2)) * hinv
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  have hφ : ZMod.castHom hdvd (ZMod p) Y = 0 := by
    have step : ∀ k ∈ U, ZMod.castHom hdvd (ZMod p) ((((p * m - 1).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((p * m - 1 + k).choose (k - 1) : ℕ) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2))⁻¹)) =
        (((p * m - 1).choose k : ℕ) : ZMod p) ^ 2 * (((p * m - 1 + k).choose (k - 1) : ℕ) : ZMod p) *
          ((k : ZMod p)⁻¹) := by
      intro k hk
      rw [hU, mem_filter] at hk
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast,
        OMA.A357506Steps.CosterSPA.cast_inv hdvd k (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk.2 2)]
    rw [hY, map_sum, sum_congr rfl step, hU, OMA.A357506Steps.CosterSPA.reindex p hp0 _ m]
    apply sum_eq_zero
    intro q hq
    rw [mem_range] at hq
    have hterm : ∀ u ∈ range (p - 1),
        (((p * m - 1).choose (p * q + u + 1) : ℕ) : ZMod p) ^ 2 *
          (((p * m - 1 + (p * q + u + 1)).choose (p * q + u + 1 - 1) : ℕ) : ZMod p) *
          (((p * q + u + 1 : ℕ) : ZMod p)⁻¹) =
        (((m - 1).choose q : ℕ) : ZMod p) ^ 2 * (((m + q).choose q : ℕ) : ZMod p) *
          (((u + 1 : ℕ) : ZMod p)⁻¹) := by
      intro u hu
      rw [mem_range] at hu
      have e1 : p * m - 1 = p * (m - 1) + (p - 1) := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.mul_succ]
        have := hp.one_lt
        generalize p * m' = A
        omega
      have e2 : p * q + u + 1 - 1 = p * q + u := by omega
      have e3 : p * m - 1 + (p * q + u + 1) = p * (m + q) + u := by
        rw [Nat.mul_add]
        generalize p * m = A at hN ⊢
        generalize p * q = B
        omega
      have e4 : p * q + u + 1 = p * q + (u + 1) := by ring
      rw [e2, e3, e4, e1, lucas2 p (m - 1) (p - 1) q (u + 1) (by omega) (by omega),
        lucas2 p (m + q) u q u (by omega) (by omega), Nat.choose_self, Nat.cast_one, one_mul]
      have hcast : ((p * q + (u + 1) : ℕ) : ZMod p) = ((u + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add (p * q), Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rw [hcast]
      have hc := cp_sq p (u + 1) (by omega)
      linear_combination (((m - 1).choose q : ZMod p) ^ 2 * ((m + q).choose q : ZMod p) *
        (((u + 1 : ℕ) : ZMod p))⁻¹) * hc
    rw [sum_congr rfl hterm, ← mul_sum, inv_sum_p p hp (by omega), mul_zero]
  have hv : (Y.val : ZMod p) = 0 := by
    have := map_natCast (ZMod.castHom hdvd (ZMod p)) Y.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hφ
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  have hz : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
  have hoff : ((p * m : ℕ) : ZMod (p ^ 2)) * Y = 0 := by
    rw [← ZMod.natCast_zmod_val Y, hy]
    push_cast
    linear_combination ((m : ZMod (p ^ 2)) * (y : ZMod (p ^ 2))) * hz
  rw [hsum, hoff, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hpm : ¬ p ∣ m := fun h => by have := Nat.le_of_dvd hm h; omega
  have hpmj : ¬ p ∣ m + j := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [(Nat.sub_add_comm hN).symm, ← Nat.mul_add, chooseA p m j hp hpm hj,
    chooseA p (m + j) j hp hpmj (by omega), show m + j - 1 = m - 1 + j by omega]

theorem coster_hC (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ℤ) ^ 2 ∣ (Classical.choose OMA.SisterRank1.bb_ex) (2 * p - 1) - 3 * (Classical.choose OMA.SisterRank1.bb_ex) (p - 1) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 := bb_pm1_sq p 2 hp (by omega) (by norm_num) (by omega)
  have h1 := bb_pm1_sq p 1 hp (by omega) (by norm_num) (by omega)
  rw [show p * 2 - 1 = 2 * p - 1 by omega] at h2
  rw [mul_one] at h1
  simp only [show (2 : ℕ) - 1 = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl, bb_one, bb_zero] at h1 h2
  have hz : ((((Classical.choose OMA.SisterRank1.bb_ex) (2 * p - 1) - 3 * (Classical.choose OMA.SisterRank1.bb_ex) (p - 1) : ℤ)) : ZMod (p ^ 2)) = 0 := by
    push_cast
    rw [h2, h1]
    norm_num
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).1 hz
  exact_mod_cast this
end OMA.SisterS2Lemmas

namespace OMA.SisterS12b
open Finset OMA.SisterSeed OMA.SisterKappa

theorem unkill (p E : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (h : p ∣ p ^ E) (z : ZMod (p ^ E))
    (hz : (p : ZMod (p ^ E)) ^ (E - 1) * z = 0) : ZMod.castHom h (ZMod p) z = 0 := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z] at hz ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hz
  have hE' : p ^ E = p ^ (E - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hE]
  have hz' : p ^ (E - 1) * p ∣ p ^ (E - 1) * z.val := by rw [← hE']; exact hz
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hz'
theorem exists_nu7 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ ν : ZMod (p ^ 7), (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν := by
  have h0 : ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 7)) (ZMod (p ^ 1)) ((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p) = 0 := by
    rw [h2_map p hp 7 1 (by norm_num)]
    exact h2_zero_gen p hp h5 (p ^ 1) (pow_one p)
  obtain ⟨ν, hν⟩ := ker_mul p 7 1 hp (by norm_num) _ h0
  exact ⟨ν, by rw [hν, pow_one]⟩

theorem T_ex : ∃ F0 : ∀ (q n j : ℕ), ZMod q, ∀ (q n j : ℕ), F0 q n j = (((Classical.choose OMA.SisterKappa.tt_ex) n j : ℕ) : ZMod q) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem T_def : ∀ (q n j : ℕ), Classical.choose T_ex q n j = (((Classical.choose OMA.SisterKappa.tt_ex) n j : ℕ) : ZMod q) :=
  Classical.choose_spec T_ex

theorem Asum_ex : ∃ F0 : ∀ (q p M : ℕ), ZMod q, ∀ (q p M : ℕ), F0 q p M = ∑ i ∈ range (M + 1), (Classical.choose T_ex) q (p * M) (p * i) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Asum_def : ∀ (q p M : ℕ), Classical.choose Asum_ex q p M = ∑ i ∈ range (M + 1), (Classical.choose T_ex) q (p * M) (p * i) :=
  Classical.choose_spec Asum_ex

theorem Bsum_ex : ∃ F0 : ∀ (q p M : ℕ), ZMod q, ∀ (q p M : ℕ), F0 q p M = ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), (Classical.choose T_ex) q (p * M) j :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Bsum_def : ∀ (q p M : ℕ), Classical.choose Bsum_ex q p M = ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), (Classical.choose T_ex) q (p * M) j :=
  Classical.choose_spec Bsum_ex

theorem Cs_ex : ∃ F0 : ∀ (q n : ℕ), ZMod q, ∀ (q n : ℕ), F0 q n = ∑ j ∈ range (n + 1), (Classical.choose T_ex) q n j :=
  ⟨_, fun _ _ => rfl⟩

theorem Cs_def : ∀ (q n : ℕ), Classical.choose Cs_ex q n = ∑ j ∈ range (n + 1), (Classical.choose T_ex) q n j :=
  Classical.choose_spec Cs_ex

theorem cs_split (q p M : ℕ) (hp : 0 < p) : (Classical.choose Cs_ex) q (p * M) = (Classical.choose Asum_ex) q p M + (Classical.choose Bsum_ex) q p M := by
  have hc := congrArg (fun z : ℤ => (z : ZMod q)) (split_sum p M hp (fun j => (((Classical.choose OMA.SisterKappa.tt_ex) (p * M) j : ℕ) : ℤ)))
  simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast] at hc
  rw [Cs_def, Asum_def, Bsum_def]; simp only [T_def]; exact hc

theorem s1_zero_of (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) (hk : 0 < k)
    (ν : ZMod (p ^ 7)) (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν)
    (HA : 2 * ((Classical.choose Asum_ex) (p ^ 7) p (p * k) - (Classical.choose Cs_ex) (p ^ 7) (p * k)) =
      (p : ZMod (p ^ 7)) ^ 6 * ν * ((k : ZMod (p ^ 7)) ^ 3 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k - (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 7) k))
    (HB : (Classical.choose Bsum_ex) (p ^ 7) p (p * k) =
      -(p : ZMod (p ^ 7)) ^ 5 * (k : ZMod (p ^ 7)) ^ 2 * ν * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) (p * k))
    (HE : (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) (p * k) = (p : ZMod (p ^ 2)) * (1 - (k : ZMod (p ^ 2))) * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) k) :
    2 * ((Classical.choose Cs_ex) (p ^ 7) (p * (p * k)) - (Classical.choose Cs_ex) (p ^ 7) (p * k) -
      (p : ZMod (p ^ 7)) ^ 3 * ((Classical.choose Cs_ex) (p ^ 7) (p * k) - (Classical.choose Cs_ex) (p ^ 7) k)) = 0 := by
  have h47 : p ^ 4 ∣ p ^ 7 := pow_dvd_pow p (by norm_num)
  set φ := ZMod.castHom h47 (ZMod (p ^ 4))
  set ν4 := φ ν
  have hν4 : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν4 := by
    have := congrArg φ hν
    rw [h2_map p hp 7 4 (by norm_num)] at this
    rw [this, map_mul, map_natCast]

  have hA4 := a_sum p hp h5 ν4 hν4 k hk
  have hB4 := b_sum p hp h5 ν4 hν4 k hk
  have hG4 := OMA.SisterH3d.glaisher p hp h5 ν4 hν4

  have hX4 : φ (2 * ((Classical.choose Asum_ex) (p ^ 7) p k - (Classical.choose Cs_ex) (p ^ 7) k) + 2 * (Classical.choose Bsum_ex) (p ^ 7) p k) =
      φ (-(p : ZMod (p ^ 7)) ^ 3 * ν * (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 7) k +
        2 * (p : ZMod (p ^ 7)) ^ 3 * (k : ZMod (p ^ 7)) ^ 2 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k *
          (-ν + (k : ZMod (p ^ 7)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p)) := by
    have hA' : ∑ i ∈ range (k + 1), (((Classical.choose OMA.SisterKappa.tt_ex) k i : ℕ) : ZMod (p ^ 4)) *
          (2 - (p : ZMod (p ^ 4)) ^ 3 * ν4 * (i : ZMod (p ^ 4)) * (k : ZMod (p ^ 4)) *
            (3 * (k : ZMod (p ^ 4)) - (i : ZMod (p ^ 4)))) =
        2 * ∑ i ∈ range (k + 1), (((Classical.choose OMA.SisterKappa.tt_ex) k i : ℕ) : ZMod (p ^ 4)) -
          (p : ZMod (p ^ 4)) ^ 3 * ν4 * (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 4) k := by
      simp only [OMA.SisterKappa.XA_def]
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    have hXA : φ ((Classical.choose OMA.SisterKappa.XA_ex) (p ^ 7) k) = (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 4) k := by
      simp only [OMA.SisterKappa.XA_def]; simp only [map_sum, map_mul, map_sub, map_natCast, map_ofNat]
    have hee : φ ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k) = (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 4) k := by
      simp only [OMA.SisterKappa.ee_def]; simp only [map_sum, map_natCast]
    have hCC : φ ((Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p) = (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 4) p := CC_map p hp 7 4 (by norm_num)
    simp only [Asum_def, Bsum_def, Cs_def, T_def, map_add, map_sub, map_mul, map_neg, map_pow, map_sum, map_natCast,
      map_ofNat, hXA, hee, hCC]
    rw [hB4]
    simp only [OMA.SisterKappa.ee_def]
    linear_combination hA4.trans hA'
  have hX7 := lift p 7 4 hp (by norm_num) _ _ hX4
  rw [show (7 : ℕ) - 4 = 3 from rfl] at hX7

  have h27 : p ^ 2 ∣ p ^ 7 := pow_dvd_pow p (by norm_num)
  have hE7 := lift p 7 2 hp (by norm_num) ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) (p * k))
    ((p : ZMod (p ^ 7)) * (1 - (k : ZMod (p ^ 7))) * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k) (by
      have h1 : ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 7)) (ZMod (p ^ 2)) ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) (p * k)) =
          (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) (p * k) := by simp only [OMA.SisterKappa.ee_def]; simp only [map_sum, map_natCast]
      have h2' : ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 7)) (ZMod (p ^ 2)) ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k) =
          (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) k := by simp only [OMA.SisterKappa.ee_def]; simp only [map_sum, map_natCast]
      rw [h1, map_mul, map_mul, map_sub, map_one, map_natCast, map_natCast, h2', HE])
  rw [show (7 : ℕ) - 2 = 5 from rfl] at hE7

  have h17 : p ∣ p ^ 7 := dvd_pow_self p (by norm_num)
  have hGp : ZMod.castHom h17 (ZMod p) (2 * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p - 3 * ν) = 0 := by
    have h14 : p ∣ p ^ 4 := dvd_pow_self p (by norm_num)
    have := unkill p 4 hp (by norm_num) h14 (2 * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 4) p - 3 * ν4) hG4
    have hcomp : ZMod.castHom h17 (ZMod p) (2 * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p - 3 * ν) =
        ZMod.castHom h14 (ZMod p) (φ (2 * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p - 3 * ν)) := by
      rw [← ZMod.castHom_comp h14 h47]
      rfl
    rw [hcomp, map_sub, map_mul, map_mul, map_ofNat, map_ofNat,
      CC_map p hp 7 4 (by norm_num)]
    exact this
  have hG7 := kill1 p 7 hp (by norm_num) h17 _ hGp
  rw [show (7 : ℕ) - 1 = 6 from rfl] at hG7
  rw [cs_split _ p (p * k) hp.pos, cs_split _ p k hp.pos]
  rw [cs_split _ p k hp.pos] at HA
  linear_combination HA + 2 * HB - hX7 - 2 * (k : ZMod (p ^ 7)) ^ 2 * ν * hE7 -
    (k : ZMod (p ^ 7)) ^ 3 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k * hG7

theorem LawA_ex : ∃ F0 : ∀ (p k : ℕ), Prop, ∀ (p k : ℕ), F0 p k = (∀ ν : ZMod (p ^ 7), (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν →
  2 * ((Classical.choose Asum_ex) (p ^ 7) p (p * k) - (Classical.choose Cs_ex) (p ^ 7) (p * k)) =
    (p : ZMod (p ^ 7)) ^ 6 * ν * ((k : ZMod (p ^ 7)) ^ 3 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k - (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 7) k)) :=
  ⟨_, fun _ _ => rfl⟩

theorem LawA_def : ∀ (p k : ℕ), Classical.choose LawA_ex p k = (∀ ν : ZMod (p ^ 7), (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν →
  2 * ((Classical.choose Asum_ex) (p ^ 7) p (p * k) - (Classical.choose Cs_ex) (p ^ 7) (p * k)) =
    (p : ZMod (p ^ 7)) ^ 6 * ν * ((k : ZMod (p ^ 7)) ^ 3 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k - (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 7) k)) :=
  Classical.choose_spec LawA_ex

theorem LawB_ex : ∃ F0 : ∀ (p k : ℕ), Prop, ∀ (p k : ℕ), F0 p k = (∀ ν : ZMod (p ^ 7), (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν →
  (Classical.choose Bsum_ex) (p ^ 7) p (p * k) = -(p : ZMod (p ^ 7)) ^ 5 * (k : ZMod (p ^ 7)) ^ 2 * ν * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) (p * k)) :=
  ⟨_, fun _ _ => rfl⟩

theorem LawB_def : ∀ (p k : ℕ), Classical.choose LawB_ex p k = (∀ ν : ZMod (p ^ 7), (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν →
  (Classical.choose Bsum_ex) (p ^ 7) p (p * k) = -(p : ZMod (p ^ 7)) ^ 5 * (k : ZMod (p ^ 7)) ^ 2 * ν * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) (p * k)) :=
  Classical.choose_spec LawB_ex

theorem LawE_ex : ∃ F0 : ∀ (p k : ℕ), Prop, ∀ (p k : ℕ), F0 p k = ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) (p * k) = (p : ZMod (p ^ 2)) * (1 - (k : ZMod (p ^ 2))) * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) k) :=
  ⟨_, fun _ _ => rfl⟩

theorem LawE_def : ∀ (p k : ℕ), Classical.choose LawE_ex p k = ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) (p * k) = (p : ZMod (p ^ 2)) * (1 - (k : ZMod (p ^ 2))) * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) k) :=
  Classical.choose_spec LawE_ex

theorem cs_eq (q n : ℕ) : ((OMA.S_oeis_a362726.A208675 n : ℕ) : ZMod q) = (Classical.choose Cs_ex) q n := by
  simp only [Cs_def, T_def, OMA.SisterKappa.tt_def]; unfold OMA.S_oeis_a362726.A208675
  push_cast
  rfl

theorem s1_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) (hk : 0 < k)
    (hA : (Classical.choose LawA_ex) p k) (hB : (Classical.choose LawB_ex) p k) (hE : (Classical.choose LawE_ex) p k) :
    (p : ℤ) ^ (3 * 0 + 7) ∣ (OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 2)) : ℤ) -
      (OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 1)) : ℤ) -
      (p : ℤ) ^ 3 * ((OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 1)) : ℤ) -
        (OMA.S_oeis_a362726.A208675 (k * p ^ 0) : ℤ)) := by
  rw [LawA_def] at hA
  rw [LawB_def] at hB
  rw [LawE_def] at hE
  obtain ⟨ν, hν⟩ := exists_nu7 p hp h5
  have h := s1_zero_of p hp h5 k hk ν hν (hA ν hν) (hB ν hν) hE
  have h2u : IsUnit (2 : ZMod (p ^ 7)) := by
    have hc : Nat.Coprime 2 (p ^ 7) :=
      Nat.Coprime.pow_right 7 ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    have := (ZMod.isUnit_iff_coprime 2 (p ^ 7)).mpr hc
    simpa using this
  have hX := h2u.mul_right_eq_zero.mp h
  have : NeZero (p ^ 7) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [show (p : ℤ) ^ (3 * 0 + 7) = ((p ^ 7 : ℕ) : ℤ) by push_cast; ring,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [show k * p ^ (0 + 2) = p * (p * k) by ring, show k * p ^ (0 + 1) = p * k by ring,
    show k * p ^ 0 = k by ring]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, cs_eq]
  exact hX
end OMA.SisterS12b

namespace OMA.SisterS12b
open Finset OMA.SisterSeed OMA.SisterKappa
theorem sum_tri {R : Type*} [CommRing R] (f : ℕ → R) : ∀ n : ℕ,
    ∑ r ∈ range n, ∑ l ∈ range (r + 1), f l = ∑ l ∈ range n, ((n : R) - (l : R)) * f l
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_tri f n, sum_range_succ (fun l => (((n + 1 : ℕ) : R) - (l : R)) * f l),
      sum_range_succ f n]
    have : ∑ l ∈ range n, (((n + 1 : ℕ) : R) - (l : R)) * f l =
        ∑ l ∈ range n, ((n : R) - (l : R)) * f l + ∑ l ∈ range n, f l := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro l _; push_cast; ring
    rw [this]; push_cast; ring
theorem sum_H (p : ℕ) (hp : p.Prime) :
    ∑ r ∈ range p, ∑ l ∈ range (r + 1), ((l : ℕ) : ZMod p)⁻¹ = 1 := by
  have := Fact.mk hp
  rw [sum_tri, ZMod.natCast_self]
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.one_le]]
  rw [sum_range_succ']
  have key : ∀ l ∈ range (p - 1), ((0 : ZMod p) - ((l + 1 : ℕ) : ZMod p)) * ((l + 1 : ℕ) : ZMod p)⁻¹ = -1 := by
    intro l hl
    have hl' := mem_range.mp hl
    have hne : ((l + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [zero_sub, neg_mul, mul_inv_cancel₀ hne]
  rw [sum_congr rfl key]
  simp only [sum_const, card_range, Nat.cast_zero, sub_zero, zero_mul, add_zero, nsmul_eq_mul, mul_neg,
    mul_one]
  rw [Nat.cast_sub hp.one_le, ZMod.natCast_self]
  ring
theorem p_sum_hh (p : ℕ) (hp : p.Prime) :
    (p : ZMod (p ^ 2)) * ∑ r ∈ range p, (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p (r + 1) = (p : ZMod (p ^ 2)) := by
  have h : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
  have := lift1 p 2 hp (by norm_num) h (∑ r ∈ range p, (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p (r + 1)) 1 (by
    rw [map_sum, map_one]
    simp only [hh_img p 2 _ hp h]
    exact sum_H p hp)
  rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_one] at this
theorem lawE (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) (hk : 0 < k) : (Classical.choose LawE_ex) p k := by
  rw [LawE_def]
  simp only [LawE_def, OMA.SisterKappa.ee_def]
  have hS := p_sum_hh p hp
  rw [sum_mul_blocks _ p k, mul_sum]
  apply sum_congr rfl
  intro q _
  have key : ∀ r ∈ range p, (((Classical.choose OMA.SisterKappa.kap_ex) (p * k) (p * q + r) : ℕ) : ZMod (p ^ 2)) =
      (((Classical.choose OMA.SisterKappa.kap_ex) k q : ℕ) : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 2) p (r + 1)) := by
    intro r hr
    have hr' := mem_range.mp hr
    have hd : (p * q + r) / p = q := by
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr', add_zero]
    have hs := hh_shift p hp h5 q (r + 1)
    rw [show (Classical.choose OMA.SisterKappa.kap_ex) (p * k) (p * q + r) = ((p * k - 1).choose (p * q + r)) ^ 2 * (p * k + (p * q + r)).choose (p * q + r)
      from OMA.SisterKappa.kap_def _ _, k_cong p hp k hk (p * q + r), hd, show p * q + r + 1 = p * q + (r + 1) by ring]
    linear_combination (-(((Classical.choose OMA.SisterKappa.kap_ex) k q : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) * hs
  rw [sum_congr rfl key, ← mul_sum, sum_sub_distrib, sum_const, card_range, ← mul_sum]
  simp only [nsmul_eq_mul, mul_one]
  linear_combination (-(((Classical.choose OMA.SisterKappa.kap_ex) k q : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) * hS
end OMA.SisterS12b

namespace OMA.SisterS12b
open Finset OMA.SisterSeed OMA.SisterKappa
theorem k_cong3 (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : 0 < N)
    (ht : ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3))) ^ 2 = 0) (x : ℕ) :
    ((((p * N - 1).choose x) ^ 2 * (p * N + x).choose x : ℕ) : ZMod (p ^ 3)) =
      (((Classical.choose OMA.SisterKappa.kap_ex) N (x / p) : ℕ) : ZMod (p ^ 3)) *
        (1 - (p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1)) := by
  have A1 := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) (choose_sub_id p N hN hp.pos x)
  have A2 := congrArg (fun z : ℤ => (z : ZMod (p ^ 3))) (choose_add_id p N x)
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_sub, Int.cast_add] at A1 A2
  set S := (range (x + 1)).filter (fun i => ¬ p ∣ i) with hS
  have hHdef : (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (x + 1) = ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hS, OMA.SisterKappa.hh_def]
  rw [hHdef]
  set H := ∑ i ∈ S, ((i : ℕ) : ZMod (p ^ 3))⁻¹ with hH
  set F := ∏ i ∈ S, ((i : ℕ) : ZMod (p ^ 3)) with hF
  set PN := ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - (i : ZMod (p ^ 3))) with hPNd
  set PP := ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) + (i : ZMod (p ^ 3))) with hPPd
  set Pm := ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 3))) with hPm
  have hFu : IsUnit F := isUnit_F p 3 (x + 1) hp
  have hPN : PN = Pm * (1 - (p : ZMod (p ^ 3)) * N * H) := by
    have := prod_add_sq (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 3)))
      (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 3))⁻¹) ((p : ZMod (p ^ 3)) * N) ht S (by
        intro i hi
        rw [neg_mul_neg]; exact unit_nat p 3 i hp (mem_filter.mp hi).2)
    rw [sum_neg_distrib] at this
    rw [hPNd, show ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) - (i : ZMod (p ^ 3))) =
      ∏ i ∈ S, (-((i : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * N) from
        prod_congr rfl (fun i _ => by ring), this]
    ring
  have hPP : PP = F * (1 + (p : ZMod (p ^ 3)) * N * H) := by
    have := prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 3)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 3))⁻¹) ((p : ZMod (p ^ 3)) * N) ht S (by
        intro i hi
        exact unit_nat p 3 i hp (mem_filter.mp hi).2)
    rw [hPPd, show ∏ i ∈ S, ((p : ZMod (p ^ 3)) * (N : ZMod (p ^ 3)) + (i : ZMod (p ^ 3))) =
      ∏ i ∈ S, (((i : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * N) from
        prod_congr rfl (fun i _ => by ring), this]
  have hPm2 : Pm ^ 2 = F ^ 2 := by
    rw [hPm, hF, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro i _; ring
  simp only [OMA.SisterKappa.kap_def]
  push_cast
  apply (hFu.pow 3).mul_left_cancel
  set C1 := (((N - 1).choose (x / p) : ℕ) : ZMod (p ^ 3))
  set C2 := (((N + x / p).choose (x / p) : ℕ) : ZMod (p ^ 3))
  set Cs := (((p * N - 1).choose x : ℕ) : ZMod (p ^ 3))
  set Ca := (((p * N + x).choose x : ℕ) : ZMod (p ^ 3))
  set e := (p : ZMod (p ^ 3)) * N * H
  linear_combination (Cs * F + C1 * PN) * Ca * F * A1 + C1 ^ 2 * PN ^ 2 * A2 +
    (PN + Pm * (1 - e)) * C1 ^ 2 * C2 * PP * hPN + C1 ^ 2 * C2 * Pm ^ 2 * (1 - e) ^ 2 * hPP +
    C1 ^ 2 * C2 * (1 - e) ^ 2 * F * (1 + e) * hPm2 -
    C1 ^ 2 * C2 * F ^ 3 * (1 - e) * H ^ 2 * ht
theorem hh_shift3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l) = (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l := by
  have := Fact.mk hp
  have h : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  have := lift1 p 3 hp (by norm_num) h ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l)) ((Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) (by
    rw [hh_img p 3 _ hp h, hh_img p 3 _ hp h, sum_range_add]
    have h1 := blocks_p p (fun x => (x⁻¹) ^ 1) q
    rw [inv_pow_sum p 1 (by omega), smul_zero] at h1
    simp only [pow_one] at h1
    rw [h1, zero_add]
    apply sum_congr rfl
    intro j _
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add])
  rwa [show (3 : ℕ) - 1 = 2 from rfl] at this
theorem inv3 {n : ℕ} (u e : ZMod n) (hu : u * u⁻¹ = 1) (he : e ^ 3 = 0) :
    (u + e)⁻¹ = u⁻¹ - e * u⁻¹ ^ 2 + e ^ 2 * u⁻¹ ^ 3 := by
  apply ZMod.inv_eq_of_mul_eq_one
  set w := u⁻¹
  linear_combination (e ^ 2 * w ^ 2 - e * w + 1) * hu + (w ^ 3) * he
theorem refl_sum {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ → R) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), f (p - l) =
      ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), f l := by
  apply Finset.sum_nbij' (fun l => p - l) (fun l => p - l)
  · intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := fun h => ha.2 (h ▸ dvd_zero p)
    refine ⟨by omega, fun hd => ?_⟩
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : p - a < p) hd
  · intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := fun h => ha.2 (h ▸ dvd_zero p)
    refine ⟨by omega, fun hd => ?_⟩
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : p - a < p) hd
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    omega
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    omega
  · intro a _; rfl

theorem h3_zero (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p : ZMod (p ^ 3)) * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 = 0 := by
  have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have h4 := p_kills p 2 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_one] at h4
  have hrefl := refl_sum p (fun l => ((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3)
  have term : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((((p - l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 =
        -((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 - 3 * (p : ZMod (p ^ 2)) * ((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 4 := by
    intro l hl
    have hnd := (mem_filter.mp hl).2
    have hlp := mem_range.mp (mem_filter.mp hl).1
    have hu := unit_nat p 2 l hp hnd
    set v := (((l : ℕ) : ZMod (p ^ 2)))⁻¹ with hv
    set P := (p : ZMod (p ^ 2))
    set L := ((l : ℕ) : ZMod (p ^ 2))
    have hne : (L + -P)⁻¹ = v - (-P) * v ^ 2 := inv_add_nil _ _ hu (by rw [neg_sq, hz])
    have hu' : (L + -P) * (L + -P)⁻¹ = 1 := by
      rw [hne]; linear_combination (1 + P * v) * hu - v ^ 2 * hz
    rw [Nat.cast_sub hlp.le, show P - L = -(L + -P) by ring, inv_neg' _ hu', hne]
    linear_combination (-P * v ^ 6 - 3 * v ^ 5) * hz
  have hsum : ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 =
      -∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 -
        3 * (p : ZMod (p ^ 2)) * ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 4 := by
    calc _ = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((p - l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 := hrefl.symm
      _ = _ := by rw [sum_congr rfl term, sum_sub_distrib, sum_neg_distrib, mul_sum]
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := by
    have hc : Nat.Coprime 2 (p ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
    have := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hc
    simpa using this
  have hH : ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((l : ℕ) : ZMod (p ^ 2)))⁻¹) ^ 3 = 0 := by
    apply h2u.mul_right_eq_zero.mp
    linear_combination hsum - 3 * h4
  have := kill p 3 2 hp (by norm_num)
    (∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) (by
    rw [map_sum]
    rw [sum_congr rfl (fun l hl => by
      rw [map_pow, cast_inv p 3 2 l hp (by norm_num) (mem_filter.mp hl).2])]
    exact hH)
  rwa [show (3 : ℕ) - 2 = 1 from rfl, pow_one] at this
theorem b_z3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) :
    ∑ j ∈ (range (p * (p * k) + 1)).filter (fun j => ¬ p ∣ j),
      (((p * (p * k) : ℕ) : ZMod (p ^ 3)) - ((j : ℕ) : ZMod (p ^ 3))) *
        ((((p * (p * k) - 1).choose (j - 1)) ^ 2 * (p * (p * k) + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ 3)) *
        ((((j : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3 =
      (∑ q ∈ range (p * k), (((Classical.choose OMA.SisterKappa.kap_ex) (p * k) q : ℕ) : ZMod (p ^ 3))) *
        (-((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p) + (p : ZMod (p ^ 3)) * ((p * k : ℕ) : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 3) p) := by
  have h5 : 5 ≤ p := by omega
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have hpk : ((p * k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * (k : ZMod (p ^ 3)) := by push_cast; ring
  have ht : ((p : ZMod (p ^ 3)) * ((p * k : ℕ) : ZMod (p ^ 3))) ^ 2 = 0 := by
    rw [hpk]; linear_combination ((p : ZMod (p ^ 3)) * (k : ZMod (p ^ 3)) ^ 2) * hz
  have hN : 0 < p * k := Nat.mul_pos hp.pos hk
  have h3 := h3_zero p hp h7
  have h4 := p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, show (3 : ℕ) - 1 = 2 from rfl] at h4
  rw [filter_succ, sum_filter, sum_mul_blocks _ p (p * k), sum_mul, Nat.cast_mul p (p * k)]
  apply sum_congr rfl
  intro q _
  simp only [Nat.dvd_add_right (dvd_mul_right p q)]
  rw [← sum_filter]
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((p : ZMod (p ^ 3)) * ((p * k : ℕ) : ZMod (p ^ 3)) - ((p * q + l : ℕ) : ZMod (p ^ 3))) *
        ((((p * (p * k) - 1).choose (p * q + l - 1)) ^ 2 *
          (p * (p * k) + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) : ZMod (p ^ 3)) *
        ((((p * q + l : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 3 =
      (((Classical.choose OMA.SisterKappa.kap_ex) (p * k) q : ℕ) : ZMod (p ^ 3)) *
        (-((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2) + (p : ZMod (p ^ 3)) * ((p * k : ℕ) : ZMod (p ^ 3)) *
          ((((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 + (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l) +
          2 * (q : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) -
          3 * (q : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 2 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4)) := by
    intro l hl
    have hnd := (mem_filter.mp hl).2
    have hl0 : 1 ≤ l := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hlp : l < p := mem_range.mp (mem_filter.mp hl).1
    have hu := unit_nat p 3 l hp hnd
    have hd : (p * q + l - 1) / p = q := by
      rw [show p * q + l - 1 = p * q + (l - 1) by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    have hx : p * q + l - 1 + 1 = p * q + l := by omega
    have hc : ((p * q + l : ℕ) : ZMod (p ^ 3)) = ((l : ℕ) : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * q := by
      push_cast; ring
    have hs := hh_shift3 p hp h5 q l
    rw [k_cong3 p hp (p * k) hN ht (p * q + l - 1), hd, hx, hc,
      inv3 _ _ hu (by rw [mul_pow, hz, zero_mul]), hpk]
    set H := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p (p * q + l)
    set H0 := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 3) p l
    set K0 := (((Classical.choose OMA.SisterKappa.kap_ex) (p * k) q : ℕ) : ZMod (p ^ 3))
    set v := (((l : ℕ) : ZMod (p ^ 3)))⁻¹
    set L := ((l : ℕ) : ZMod (p ^ 3))
    set P := (p : ZMod (p ^ 3))
    set Kk := (k : ZMod (p ^ 3))
    set Q := (q : ZMod (p ^ 3))
    linear_combination (H*K0*Kk*P^8*Q^6*v^8 - 3*H*K0*Kk*P^7*Q^5*v^7 + 6*H*K0*Kk*P^6*Q^4*v^6 - 7*H*K0*Kk*P^5*Q^3*v^5 + 6*H*K0*Kk*P^4*Q^2*v^4 - 3*H*K0*Kk*P^3*Q*v^3 + H*K0*Kk*P^2*v^2 - K0*P^6*Q^6*v^8 + 3*K0*P^5*Q^5*v^7 - 6*K0*P^4*Q^4*v^6 + 7*K0*P^3*Q^3*v^5 - 6*K0*P^2*Q^2*v^4 + 3*K0*P*Q*v^3 - K0*v^2) * hu + (-H*K0*Kk^2*P^7*Q^6*v^9 + 3*H*K0*Kk^2*P^6*Q^5*v^8 - 6*H*K0*Kk^2*P^5*Q^4*v^7 + 7*H*K0*Kk^2*P^4*Q^3*v^6 - 6*H*K0*Kk^2*P^3*Q^2*v^5 + 3*H*K0*Kk^2*P^2*Q*v^4 - H*K0*Kk^2*P*v^3 + H*K0*Kk*P^6*Q^7*v^9 - 2*H*K0*Kk*P^5*Q^6*v^8 + 3*H*K0*Kk*P^4*Q^5*v^7 - H*K0*Kk*P^3*Q^4*v^6 - H*K0*Kk*P^2*Q^3*v^5 + 3*H*K0*Kk*P*Q^2*v^4 - 2*H*K0*Kk*Q*v^3 + K0*Kk*P^5*Q^6*v^9 - 3*K0*Kk*P^4*Q^5*v^8 + 6*K0*Kk*P^3*Q^4*v^7 - 7*K0*Kk*P^2*Q^3*v^6 + 6*K0*Kk*P*Q^2*v^5 - 3*K0*Kk*Q*v^4 - K0*P^4*Q^7*v^9 + 2*K0*P^3*Q^6*v^8 - 3*K0*P^2*Q^5*v^7 + K0*P*Q^4*v^6 + K0*Q^3*v^5) * hz + (K0*Kk*v^2) * hs
  rw [sum_congr rfl key, ← mul_sum]
  congr 1
  simp only [OMA.SisterKappa.hinvsq_def, OMA.SisterKappa.CC_def]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  linear_combination (2 * (q : ZMod (p ^ 3))) * h3 - 3 * (q : ZMod (p ^ 3)) ^ 2 * h4
theorem lawB (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) : (Classical.choose LawB_ex) p k := by
  rw [LawB_def]
  have h5 : 5 ≤ p := by omega
  intro ν hν
  simp only [Bsum_def, T_def]
  have hN : 0 < p * k := Nat.mul_pos hp.pos hk
  have term : ∀ j ∈ (range (p * (p * k) + 1)).filter (fun j => ¬ p ∣ j),
      (((Classical.choose OMA.SisterKappa.tt_ex) (p * (p * k)) j : ℕ) : ZMod (p ^ 7)) = ((p * (p * k) : ℕ) : ZMod (p ^ 7)) ^ 2 *
        ((((p * (p * k) : ℕ) : ZMod (p ^ 7)) - ((j : ℕ) : ZMod (p ^ 7))) *
          ((((p * (p * k) - 1).choose (j - 1)) ^ 2 * (p * (p * k) + (j - 1)).choose (j - 1) : ℕ) :
            ZMod (p ^ 7)) *
          ((((j : ℕ) : ZMod (p ^ 7)))⁻¹) ^ 3) := by
    intro j hj
    have hnd := (mem_filter.mp hj).2
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hu := unit_nat p 7 j hp hnd
    have h := congrArg (fun z : ℤ => (z : ZMod (p ^ 7)))
      (t_id (p * (p * k)) j (Nat.mul_pos hp.pos hN) hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast] at h
    simp only [OMA.SisterKappa.tt_def]
    set T := ((((p * (p * k)).choose j * (p * (p * k) - 1).choose j *
      (p * (p * k) + j - 1).choose j : ℕ)) : ZMod (p ^ 7))
    set J := ((j : ℕ) : ZMod (p ^ 7))
    linear_combination (J⁻¹) ^ 3 * h - T * (J ^ 2 * (J⁻¹) ^ 2 + J * J⁻¹ + 1) * hu
  rw [sum_congr rfl term, ← mul_sum]
  set X := ∑ j ∈ (range (p * (p * k) + 1)).filter (fun j => ¬ p ∣ j),
      ((((p * (p * k) : ℕ) : ZMod (p ^ 7)) - ((j : ℕ) : ZMod (p ^ 7))) *
          ((((p * (p * k) - 1).choose (j - 1)) ^ 2 * (p * (p * k) + (j - 1)).choose (j - 1) : ℕ) :
            ZMod (p ^ 7)) *
          ((((j : ℕ) : ZMod (p ^ 7)))⁻¹) ^ 3) with hX
  have hee : (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) (p * k) = ∑ q ∈ range (p * k), (((Classical.choose OMA.SisterKappa.kap_ex) (p * k) q : ℕ) : ZMod (p ^ 7)) := by rw [OMA.SisterKappa.ee_def]
  rw [hee]
  set e := ∑ q ∈ range (p * k), (((Classical.choose OMA.SisterKappa.kap_ex) (p * k) q : ℕ) : ZMod (p ^ 7)) with he
  have hmap : ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 7)) (ZMod (p ^ 3)) X =
      ZMod.castHom (pow_dvd_pow p (by norm_num : 3 ≤ 7)) (ZMod (p ^ 3))
        (e * (-((Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p) + (p : ZMod (p ^ 7)) * ((p * k : ℕ) : ZMod (p ^ 7)) * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p)) := by
    rw [hX, he, map_mul, map_add, map_neg, map_mul, map_mul, map_natCast, map_natCast,
      h2_map p hp 7 3 (by norm_num), CC_map p hp 7 3 (by norm_num), map_sum, map_sum]
    simp only [map_natCast]
    rw [← b_z3 p hp h7 k hk]
    apply sum_congr rfl
    intro j hj
    rw [map_mul, map_mul, map_sub, map_natCast, map_natCast, map_natCast, map_pow,
      cast_inv p 7 3 j hp (by norm_num) (mem_filter.mp hj).2]
  have hl := lift p 7 3 hp (by norm_num) X _ hmap
  rw [show (7 : ℕ) - 3 = 4 from rfl] at hl
  have hz7 : (p : ZMod (p ^ 7)) ^ 7 = 0 := pow_self_zero p 7
  have hE := (LawE_def _ _).mp (lawE p hp h5 k hk)
  have hE7 := lift p 7 2 hp (by norm_num) e
    ((p : ZMod (p ^ 7)) * (1 - (k : ZMod (p ^ 7))) * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k) (by
      have h1 : ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 7)) (ZMod (p ^ 2)) e =
          (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) (p * k) := by rw [he]; simp only [OMA.SisterKappa.ee_def]; simp only [map_sum, map_natCast]
      have h2' : ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 7)) (ZMod (p ^ 2)) ((Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k) =
          (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 2) k := by simp only [OMA.SisterKappa.ee_def]; simp only [map_sum, map_natCast]
      rw [h1, map_mul, map_mul, map_sub, map_one, map_natCast, map_natCast, h2']
      exact hE)
  rw [show (7 : ℕ) - 2 = 5 from rfl] at hE7
  have hE6 : (p : ZMod (p ^ 7)) ^ 6 * e = 0 := by
    linear_combination (p : ZMod (p ^ 7)) * hE7 + (1 - (k : ZMod (p ^ 7))) * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k * hz7
  have hpk : ((p * k : ℕ) : ZMod (p ^ 7)) = (p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) := by push_cast; ring
  have hpn : ((p * (p * k) : ℕ) : ZMod (p ^ 7)) =
      (p : ZMod (p ^ 7)) * ((p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7))) := by push_cast; ring
  rw [hpk] at hl
  set P := (p : ZMod (p ^ 7))
  set Kk := (k : ZMod (p ^ 7))
  set N2 := ((p * (p * k) : ℕ) : ZMod (p ^ 7))
  linear_combination (N2 + P ^ 2 * Kk) * X * hpn + Kk ^ 2 * hl - Kk ^ 2 * P ^ 4 * e * hν +
    Kk ^ 3 * (Classical.choose OMA.SisterKappa.CC_ex) (p ^ 7) p * hE6
end OMA.SisterS12b

namespace OMA.SisterS12b
open Finset OMA.SisterSeed OMA.SisterKappa

theorem pair_sq (p E m : ℕ) (hp : p.Prime) (Y : ZMod (p ^ E))
    (hT : (Y * (Y + (p : ZMod (p ^ E)) * (m : ZMod (p ^ E)))) ^ 2 = 0) :
    (∏ l ∈ (range (p * m)).filter (fun l => ¬ p ∣ l), (Y + (l : ZMod (p ^ E)))) ^ 2 =
      (∏ l ∈ (range (p * m)).filter (fun l => ¬ p ∣ l), (l : ZMod (p ^ E))) ^ 2 *
        (1 + Y * (Y + (p : ZMod (p ^ E)) * (m : ZMod (p ^ E))) *
          ∑ l ∈ (range (p * m)).filter (fun l => ¬ p ∣ l),
            ((l : ℕ) : ZMod (p ^ E))⁻¹ * (((p * m - l : ℕ) : ZMod (p ^ E)))⁻¹) := by
  set S := (range (p * m)).filter (fun l => ¬ p ∣ l) with hS
  have hY : p ∣ p * m := dvd_mul_right p m
  have hmem : ∀ i ∈ S, i < p * m ∧ ¬ p ∣ i := fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have hcomp : ∀ i ∈ S, ¬ p ∣ (p * m - i) := by
    intro i hi h
    obtain ⟨h1, h2'⟩ := hmem i hi
    apply h2'
    have := Nat.dvd_sub hY h
    rwa [Nat.sub_sub_self h1.le] at this
  have hcast : ∀ i ∈ S, ((p * m - i : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) * m - i := by
    intro i hi
    rw [Nat.cast_sub (hmem i hi).1.le]; push_cast; ring
  have hrefl := reflect_gen p (p * m) hY (fun i => Y + (i : ZMod (p ^ E)))
  have hreflF := reflect_gen p (p * m) hY (fun i => (i : ZMod (p ^ E)))
  rw [← hS] at hrefl hreflF
  set b : ℕ → ZMod (p ^ E) := fun i => ((i : ℕ) : ZMod (p ^ E))⁻¹ * (((p * m - i : ℕ) : ZMod (p ^ E)))⁻¹
    with hbdef
  have hab : ∀ i ∈ S, ((i : ZMod (p ^ E)) * ((p : ZMod (p ^ E)) * m - i)) * b i = 1 := by
    intro i hi
    rw [hbdef]; simp only
    rw [← hcast i hi]
    have h1 := unit_nat p E i hp (hmem i hi).2
    have h2' := unit_nat p E (p * m - i) hp (hcomp i hi)
    linear_combination (((p * m - i : ℕ) : ZMod (p ^ E)) * (((p * m - i : ℕ) : ZMod (p ^ E)))⁻¹) * h1 + h2'
  have hpa := prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((p : ZMod (p ^ E)) * m - i)) b
    (Y * (Y + (p : ZMod (p ^ E)) * (m : ZMod (p ^ E)))) hT S hab
  have hA : ∏ i ∈ S, (i : ZMod (p ^ E)) * ((p : ZMod (p ^ E)) * m - i) =
      (∏ i ∈ S, (i : ZMod (p ^ E))) ^ 2 := by
    rw [prod_mul_distrib, sq]
    congr 1
    rw [← hreflF]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi]
  calc (∏ i ∈ S, (Y + (i : ZMod (p ^ E)))) ^ 2
      = (∏ i ∈ S, (Y + (i : ZMod (p ^ E)))) * ∏ i ∈ S, (Y + ((p * m - i : ℕ) : ZMod (p ^ E))) := by
        rw [hrefl, sq]
    _ = ∏ i ∈ S, ((i : ZMod (p ^ E)) * ((p : ZMod (p ^ E)) * m - i) +
          Y * (Y + (p : ZMod (p ^ E)) * (m : ZMod (p ^ E)))) := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [hcast i hi]; ring
    _ = _ := by rw [hpa, hA]
theorem blk_shift3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (a : ℕ) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l), ((((p * a + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have h3 := h3_zero p hp h7
  have h4 := p_kills p 3 1 4 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, show (3 : ℕ) - 1 = 2 from rfl] at h4
  have key : ∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((((p * a + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 =
        (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 -
          2 * (a : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) +
          3 * (a : ZMod (p ^ 3)) ^ 2 * ((p : ZMod (p ^ 3)) ^ 2 * (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) := by
    intro l hl
    have hu := unit_nat p 3 l hp (mem_filter.mp hl).2
    rw [show (((p * a + l : ℕ)) : ZMod (p ^ 3)) = (l : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * a by
        push_cast; ring,
      inv3 _ _ hu (by rw [mul_pow, hz, zero_mul])]
    set v := ((l : ℕ) : ZMod (p ^ 3))⁻¹
    set P := (p : ZMod (p ^ 3))
    set A := (a : ZMod (p ^ 3))
    linear_combination (P * A ^ 4 * v ^ 6 - 2 * A ^ 3 * v ^ 5) * hz
  rw [sum_congr rfl key]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [OMA.SisterKappa.hinvsq_def]
  linear_combination (-2 * (a : ZMod (p ^ 3))) * h3 + 3 * (a : ZMod (p ^ 3)) ^ 2 * h4
theorem blk2_3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ m : ℕ,
    ∑ i ∈ (range (p * m)).filter (fun i => ¬ p ∣ i), (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (m : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p
  | 0 => by simp
  | m + 1 => by
    have IH := blk2_3 p hp h7 m
    have hb : ∑ l ∈ range p, (if ¬ p ∣ p * m + l then
        ((((p * m + l : ℕ)) : ZMod (p ^ 3))⁻¹) ^ 2 else 0) = (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
      rw [← blk_shift3 p hp h7 m, sum_filter]
      apply sum_congr rfl; intro l _
      simp only [Nat.dvd_add_right (dvd_mul_right p m)]
    rw [sum_filter] at IH ⊢
    rw [mul_add, mul_one, sum_range_add, IH, hb]
    push_cast; ring

theorem sb2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m : ℕ) :
    ∑ l ∈ (range (p * m)).filter (fun l => ¬ p ∣ l),
      ((l : ℕ) : ZMod (p ^ 2))⁻¹ * (((p * m - l : ℕ) : ZMod (p ^ 2)))⁻¹ =
        -(m : ZMod (p ^ 2)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 2) p := by
  have hz2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := pow_self_zero p 2
  have e1 : ∀ i ∈ (range (p * m)).filter (fun l => ¬ p ∣ l),
      ((i : ℕ) : ZMod (p ^ 2))⁻¹ * (((p * m - i : ℕ) : ZMod (p ^ 2)))⁻¹ =
        -(((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 -
          (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 3) := by
    intro i hi
    have hlt := mem_range.mp (mem_filter.mp hi).1
    have hu0 := unit_nat p 2 i hp (mem_filter.mp hi).2
    have hu : (-(i : ZMod (p ^ 2))) * (-(i : ZMod (p ^ 2)))⁻¹ = 1 := by
      rw [inv_neg' _ hu0, neg_mul_neg, hu0]
    rw [Nat.cast_sub hlt.le, show ((p * m : ℕ) : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)) =
        -(i : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * m by push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow, hz2, zero_mul]), inv_neg' _ hu0]
    ring
  rw [sum_congr rfl e1, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, blk2 p hp h5 m,
    p_inv3 p hp h5 m]
  ring

theorem sb3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (i' : ℕ) :
    ∑ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l),
      ((l : ℕ) : ZMod (p ^ 3))⁻¹ * (((p * (p * i') - l : ℕ) : ZMod (p ^ 3)))⁻¹ =
        -((p * i' : ℕ) : ZMod (p ^ 3)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 3) p := by
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := pow_self_zero p 3
  have e1 : ∀ i ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l),
      ((i : ℕ) : ZMod (p ^ 3))⁻¹ * (((p * (p * i') - i : ℕ) : ZMod (p ^ 3)))⁻¹ =
        -(((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 -
          ((p * i' : ℕ) : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) -
          ((p * i' : ℕ) : ZMod (p ^ 3)) ^ 2 *
            ((p : ZMod (p ^ 3)) ^ 2 * (((i : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4) := by
    intro i hi
    have hlt := mem_range.mp (mem_filter.mp hi).1
    have hu0 := unit_nat p 3 i hp (mem_filter.mp hi).2
    have hu : (-(i : ZMod (p ^ 3))) * (-(i : ZMod (p ^ 3)))⁻¹ = 1 := by
      rw [inv_neg' _ hu0, neg_mul_neg, hu0]
    rw [Nat.cast_sub hlt.le, show ((p * (p * i') : ℕ) : ZMod (p ^ 3)) - (i : ZMod (p ^ 3)) =
        -(i : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * ((p * i' : ℕ) : ZMod (p ^ 3)) by push_cast; ring,
      inv3 _ _ hu (by rw [mul_pow, hz, zero_mul]), inv_neg' _ hu0]
    ring
  have h3' := p_kills p 3 (p * i') 3 hp (by norm_num) (by norm_num) (by omega)
  have h4' := p_kills p 3 (p * i') 4 hp (by norm_num) (by norm_num) (by omega)
  rw [show (3 : ℕ) - 1 = 2 from rfl] at h3' h4'
  have hm : ((p * i' : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * (i' : ZMod (p ^ 3)) := by push_cast; ring
  rw [sum_congr rfl e1]
  simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  rw [blk2_3 p hp h7 (p * i')]
  set S3 := ∑ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3
  set S4 := ∑ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l), (((l : ℕ) : ZMod (p ^ 3))⁻¹) ^ 4
  linear_combination (-((p : ZMod (p ^ 3)) * S3)) * hm - (i' : ZMod (p ^ 3)) * h3' -
    ((p * i' : ℕ) : ZMod (p ^ 3)) ^ 2 * h4'

theorem termB (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) (ν : ZMod (p ^ 7))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν) (i' : ℕ) (hi : i' < k) :
    2 * ((Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * (p * i')) - (Classical.choose T_ex) (p ^ 7) (p * k) (p * i')) =
      -(p : ZMod (p ^ 7)) ^ 6 * ν * ((Classical.choose T_ex) (p ^ 7) k i' * ((i' : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) *
        (3 * (k : ZMod (p ^ 7)) - (i' : ZMod (p ^ 7))))) := by
  have h5 : 5 ≤ p := by omega
  have hz7 : (p : ZMod (p ^ 7)) ^ 7 = 0 := pow_self_zero p 7
  have hM : 0 < p * k := Nat.mul_pos hp.pos hk
  have hi' : p * i' < p * k := Nat.mul_lt_mul_of_pos_left hi hp.pos
  have tid := term_id p (p * k) (p * i') hp.pos hM hi'
  rw [filter_succ] at tid
  have tid7 := congrArg (fun z : ℤ => (z : ZMod (p ^ 7))) tid
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at tid7
  have hmem : ∀ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l),
      l < p * (p * i') ∧ ¬ p ∣ l := fun l hl =>
    ⟨mem_range.mp (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  have hcomp : ∀ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l), ¬ p ∣ (p * (p * i') - l) := by
    intro l hl h
    obtain ⟨h1, h2'⟩ := hmem l hl
    apply h2'
    have := Nat.dvd_sub (dvd_mul_right p (p * i')) h
    rwa [Nat.sub_sub_self h1.le] at this
  have hsb := lift p 7 3 hp (by norm_num)
    (∑ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l),
      ((l : ℕ) : ZMod (p ^ 7))⁻¹ * (((p * (p * i') - l : ℕ) : ZMod (p ^ 7)))⁻¹)
    (-((p * i' : ℕ) : ZMod (p ^ 7)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p) (by
      rw [map_sum, map_mul, map_neg, map_natCast, h2_map p hp 7 3 (by norm_num), ← sb3 p hp h7 i']
      apply sum_congr rfl
      intro l hl
      rw [map_mul, cast_inv p 7 3 l hp (by norm_num) (hmem l hl).2,
        cast_inv p 7 3 (p * (p * i') - l) hp (by norm_num) (hcomp l hl)])
  rw [show (7 : ℕ) - 3 = 4 from rfl] at hsb
  have hQ := pair_sq p 7 (p * i') hp (-((p : ZMod (p ^ 7)) * ((p * k : ℕ) : ZMod (p ^ 7)))) (by
    push_cast
    linear_combination ((p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) ^ 2 *
      ((i' : ZMod (p ^ 7)) - (k : ZMod (p ^ 7))) ^ 2) * hz7)
  have hR2 := pair_sq p 7 (p * i') hp ((p : ZMod (p ^ 7)) * ((p * k : ℕ) : ZMod (p ^ 7))) (by
    push_cast
    linear_combination ((p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) ^ 2 *
      ((i' : ZMod (p ^ 7)) + (k : ZMod (p ^ 7))) ^ 2) * hz7)
  have hcg := core_gen p 5 4 1 (p * i') hp h5 ((p : ℤ) * ((p * k : ℕ) : ℤ)) (dvd_mul_right _ _) le_rfl
    (by norm_num) (by norm_num) (by norm_num) ⟨(k : ℤ) * (k + i'), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 7))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  have hFu : IsUnit (∏ l ∈ (range (p * (p * i'))).filter (fun l => ¬ p ∣ l), ((l : ℕ) : ZMod (p ^ 7))) :=
    isUnit_F p 7 (p * (p * i')) hp
  have hMc : ((p * k : ℕ) : ZMod (p ^ 7)) = (p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) := by push_cast; ring
  have hm : ((p * i' : ℕ) : ZMod (p ^ 7)) = (p : ZMod (p ^ 7)) * (i' : ZMod (p ^ 7)) := by push_cast; ring
  have hmod := term_modE p k i' 1 hp hk (by rw [pow_one]; exact dvd_mul_right p k)
  obtain ⟨y, hy⟩ := hmod
  have hy7 := congrArg (fun z : ℤ => (z : ZMod (p ^ 7))) hy
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, pow_one] at hy7
  simp only [T_def, OMA.SisterKappa.tt_def]
  set S := (range (p * (p * i'))).filter (fun l => ¬ p ∣ l) with hS
  set F := ∏ l ∈ S, ((l : ℕ) : ZMod (p ^ 7)) with hF
  set Sb := ∑ l ∈ S, ((l : ℕ) : ZMod (p ^ 7))⁻¹ * (((p * (p * i') - l : ℕ) : ZMod (p ^ 7)))⁻¹ with hSb
  set P := (p : ZMod (p ^ 7)) with hP
  set Mc := ((p * k : ℕ) : ZMod (p ^ 7)) with hMcd
  set m := ((p * i' : ℕ) : ZMod (p ^ 7)) with hmd
  set Q := ∏ l ∈ S, (P * Mc - ((l : ℕ) : ZMod (p ^ 7))) with hQd
  set R := ∏ l ∈ S, (P * Mc + ((l : ℕ) : ZMod (p ^ 7))) with hRd
  set Kk := (k : ZMod (p ^ 7)) with hKk
  set I := (i' : ZMod (p ^ 7)) with hI
  set t1 := (((p * (p * k)).choose (p * (p * i')) * (p * (p * k) - 1).choose (p * (p * i')) *
    (p * (p * k) + p * (p * i') - 1).choose (p * (p * i')) : ℕ) : ZMod (p ^ 7)) with ht1
  set t := (((p * k).choose (p * i') * (p * k - 1).choose (p * i') *
    (p * k + p * i' - 1).choose (p * i') : ℕ) : ZMod (p ^ 7)) with ht
  set t0 := ((k.choose i' * (k - 1).choose i' * (k + i' - 1).choose i' : ℕ) : ZMod (p ^ 7)) with ht0
  have hQ' : Q ^ 2 = F ^ 2 * (1 + -(P * Mc) * (-(P * Mc) + P * m) * Sb) := by
    rw [← hQ, hQd, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro l _; ring
  have h2R : 2 * R = F * (2 + P * Mc * (P * Mc + P * m) * Sb) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + P ^ 5 * (c : ZMod (p ^ 7))) * hRc - P ^ 3 * (c : ZMod (p ^ 7)) ^ 2 * hz7
  have hTp : P * Mc * (P * Mc + P * m) * Sb = -P ^ 6 * ν * Kk * I * (Kk + I) := by
    linear_combination (P ^ 2 * Sb * (Mc + m + P * Kk)) * hMc + (P ^ 3 * Kk * Sb - Kk * (Kk + I) * P ^ 4 * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p) * hm +
      Kk * (Kk + I) * hsb - Kk * (Kk + I) * P ^ 5 * I * hν
  have hTm : -(P * Mc) * (-(P * Mc) + P * m) * Sb = -P ^ 6 * ν * Kk * I * (Kk - I) := by
    linear_combination (P ^ 2 * Sb * (Mc - m + P * Kk)) * hMc + (-P ^ 3 * Kk * Sb - Kk * (Kk - I) * P ^ 4 * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p) * hm +
      Kk * (Kk - I) * hsb - Kk * (Kk - I) * P ^ 5 * I * hν
  set B := P * Mc * (P * Mc + P * m) * Sb with hB
  have hmain : 2 * (t1 - t) = -P ^ 6 * ν * t * (I * Kk * (3 * Kk - I)) := by
    apply (hFu.pow 3).mul_left_cancel
    linear_combination 2 * tid7 + t * Q ^ 2 * h2R + t * F * (2 + B) * hQ' + t * F ^ 3 * (2 + B) * hTm +
      t * F ^ 3 * (1 - P ^ 6 * ν * Kk * I * (Kk - I)) * hTp +
      t * F ^ 3 * P ^ 5 * ν ^ 2 * Kk ^ 2 * I ^ 2 * (Kk - I) * (Kk + I) * hz7
  linear_combination hmain - P ^ 6 * ν * (I * Kk * (3 * Kk - I)) * hy7 -
    ν * (I * Kk * (3 * Kk - I)) * (y : ZMod (p ^ 7)) * hz7

theorem law5 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k i : ℕ) (ν : ZMod (p ^ 5))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) * ν) :
    2 * (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l),
        ((p : ZMod (p ^ 5)) * ((p * k : ℕ) : ZMod (p ^ 5)) - ((l : ℕ) : ZMod (p ^ 5)))) ^ 2 *
      (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l),
        ((p : ZMod (p ^ 5)) * ((p * k : ℕ) : ZMod (p ^ 5)) + ((l : ℕ) : ZMod (p ^ 5)))) =
    (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l), ((l : ℕ) : ZMod (p ^ 5))) ^ 3 *
      (2 + (p : ZMod (p ^ 5)) ^ 4 * ν * (k : ZMod (p ^ 5)) * (i : ZMod (p ^ 5)) ^ 2) := by
  have h5 : 5 ≤ p := by omega
  have hz5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := pow_self_zero p 5
  have hmem : ∀ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l), l < p * i ∧ ¬ p ∣ l := fun l hl =>
    ⟨mem_range.mp (mem_filter.mp hl).1, (mem_filter.mp hl).2⟩
  have hcomp : ∀ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l), ¬ p ∣ (p * i - l) := by
    intro l hl h
    obtain ⟨h1, h2'⟩ := hmem l hl
    apply h2'
    have := Nat.dvd_sub (dvd_mul_right p i) h
    rwa [Nat.sub_sub_self h1.le] at this
  have hsb := lift p 5 2 hp (by norm_num)
    (∑ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l),
      ((l : ℕ) : ZMod (p ^ 5))⁻¹ * (((p * i - l : ℕ) : ZMod (p ^ 5)))⁻¹)
    (-(i : ZMod (p ^ 5)) * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p) (by
      rw [map_sum, map_mul, map_neg, map_natCast, h2_map p hp 5 2 (by norm_num), ← sb2 p hp h5 i]
      apply sum_congr rfl
      intro l hl
      rw [map_mul, cast_inv p 5 2 l hp (by norm_num) (hmem l hl).2,
        cast_inv p 5 2 (p * i - l) hp (by norm_num) (hcomp l hl)])
  rw [show (5 : ℕ) - 2 = 3 from rfl] at hsb
  have hQ := pair_sq p 5 i hp (-((p : ZMod (p ^ 5)) * ((p * k : ℕ) : ZMod (p ^ 5)))) (by
    push_cast
    linear_combination ((p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) ^ 2 *
      ((p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) - (i : ZMod (p ^ 5))) ^ 2) * hz5)
  have hR2 := pair_sq p 5 i hp ((p : ZMod (p ^ 5)) * ((p * k : ℕ) : ZMod (p ^ 5))) (by
    push_cast
    linear_combination ((p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) ^ 2 *
      ((p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) + (i : ZMod (p ^ 5))) ^ 2) * hz5)
  have hcg := core_gen p 4 3 1 i hp h5 ((p : ℤ) * ((p * k : ℕ) : ℤ)) (dvd_mul_right _ _) le_rfl
    (by norm_num) (by norm_num) (by norm_num) ⟨(k : ℤ) * (p * k + i), by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c, hc⟩ := hcg
  have hRc := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) hc
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at hRc
  have hFu : IsUnit (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l), ((l : ℕ) : ZMod (p ^ 5))) :=
    isUnit_F p 5 (p * i) hp
  have hMc : ((p * k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) := by push_cast; ring
  set S := (range (p * i)).filter (fun l => ¬ p ∣ l) with hS
  set F := ∏ l ∈ S, ((l : ℕ) : ZMod (p ^ 5)) with hF
  set Sb := ∑ l ∈ S, ((l : ℕ) : ZMod (p ^ 5))⁻¹ * (((p * i - l : ℕ) : ZMod (p ^ 5)))⁻¹ with hSb
  set P := (p : ZMod (p ^ 5)) with hP
  set Mc := ((p * k : ℕ) : ZMod (p ^ 5)) with hMcd
  set Q := ∏ l ∈ S, (P * Mc - ((l : ℕ) : ZMod (p ^ 5))) with hQd
  set R := ∏ l ∈ S, (P * Mc + ((l : ℕ) : ZMod (p ^ 5))) with hRd
  set Kk := (k : ZMod (p ^ 5)) with hKk
  set I := (i : ZMod (p ^ 5)) with hI
  have hQ' : Q ^ 2 = F ^ 2 * (1 + -(P * Mc) * (-(P * Mc) + P * I) * Sb) := by
    rw [← hQ, hQd, ← prod_pow, ← prod_pow]
    apply prod_congr rfl; intro l _; ring
  have h2R : 2 * R = F * (2 + P * Mc * (P * Mc + P * I) * Sb) := by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + P ^ 4 * (c : ZMod (p ^ 5))) * hRc - P ^ 3 * (c : ZMod (p ^ 5)) ^ 2 * hz5
  have hTp : P * Mc * (P * Mc + P * I) * Sb = -P ^ 4 * ν * Kk * I ^ 2 := by
    linear_combination (P ^ 2 * Sb * (Mc + P * Kk + I)) * hMc + Kk * (P * Kk + I) * hsb -
      Kk * (P * Kk + I) * P ^ 3 * I * hν - ν * Kk ^ 2 * I * hz5
  have hTm : -(P * Mc) * (-(P * Mc) + P * I) * Sb = P ^ 4 * ν * Kk * I ^ 2 := by
    linear_combination (P ^ 2 * Sb * (Mc + P * Kk - I)) * hMc + Kk * (P * Kk - I) * hsb -
      Kk * (P * Kk - I) * P ^ 3 * I * hν - ν * Kk ^ 2 * I * hz5
  linear_combination Q ^ 2 * h2R + F * (2 + P * Mc * (P * Mc + P * I) * Sb) * hQ' +
    F ^ 3 * (2 + P * Mc * (P * Mc + P * I) * Sb) * hTm + F ^ 3 * (1 + P ^ 4 * ν * Kk * I ^ 2) * hTp -
    F ^ 3 * P ^ 3 * ν ^ 2 * Kk ^ 2 * I ^ 4 * hz5

theorem termA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) (ν : ZMod (p ^ 7))
    (hν : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 7) p = (p : ZMod (p ^ 7)) * ν) (i : ℕ) (hi : i < p * k) (hnd : ¬ p ∣ i) :
    2 * ((Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * i) - (Classical.choose T_ex) (p ^ 7) (p * k) i) =
      -(p : ZMod (p ^ 7)) ^ 6 * ν * (k : ZMod (p ^ 7)) ^ 3 * (((Classical.choose OMA.SisterKappa.kap_ex) k ((i - 1) / p) : ℕ) : ZMod (p ^ 7)) := by
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
  have hz7 : (p : ZMod (p ^ 7)) ^ 7 = 0 := pow_self_zero p 7
  have hM : 0 < p * k := Nat.mul_pos hp.pos hk
  have hν5 : (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 5) p = (p : ZMod (p ^ 5)) *
      ZMod.castHom (pow_dvd_pow p (by norm_num : 5 ≤ 7)) (ZMod (p ^ 5)) ν := by
    rw [← h2_map p hp 7 5 (by norm_num), hν, map_mul, map_natCast]
  have hl5 := law5 p hp h7 k i _ hν5
  have hx := kill p 7 5 hp (by norm_num)
    (2 * (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l),
        ((p : ZMod (p ^ 7)) * ((p * k : ℕ) : ZMod (p ^ 7)) - ((l : ℕ) : ZMod (p ^ 7)))) ^ 2 *
      (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l),
        ((p : ZMod (p ^ 7)) * ((p * k : ℕ) : ZMod (p ^ 7)) + ((l : ℕ) : ZMod (p ^ 7)))) -
    (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l), ((l : ℕ) : ZMod (p ^ 7))) ^ 3 *
      (2 + (p : ZMod (p ^ 7)) ^ 4 * ν * (k : ZMod (p ^ 7)) * (i : ZMod (p ^ 7)) ^ 2)) (by
    simp only [map_sub, map_mul, map_add, map_pow, map_prod, map_natCast, map_ofNat]
    rw [sub_eq_zero]
    exact hl5)
  rw [show (7 : ℕ) - 5 = 2 from rfl] at hx
  have tid := term_id p (p * k) i hp.pos hM hi
  rw [filter_succ] at tid
  have tid7 := congrArg (fun z : ℤ => (z : ZMod (p ^ 7))) tid
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, Int.cast_sub,
    Int.cast_add] at tid7
  have htid := congrArg (fun z : ℤ => (z : ZMod (p ^ 7))) (t_id (p * k) i hM hi0)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at htid
  have hu := unit_nat p 7 i hp hnd
  have hK := lift p 7 2 hp (by norm_num)
    ((((p * k - 1).choose (i - 1)) ^ 2 * (p * k + (i - 1)).choose (i - 1) : ℕ) : ZMod (p ^ 7))
    ((((Classical.choose OMA.SisterKappa.kap_ex) k ((i - 1) / p) : ℕ) : ZMod (p ^ 7)) *
      (1 - (p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) * (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 7) p (i - 1 + 1))) (by
    simp only [map_mul, map_sub, map_one, map_natCast, hh_map p hp 7 2 (by norm_num)]
    exact k_cong p hp k hk (i - 1))
  rw [show (7 : ℕ) - 2 = 5 from rfl] at hK
  have hFu : IsUnit (∏ l ∈ (range (p * i)).filter (fun l => ¬ p ∣ l), ((l : ℕ) : ZMod (p ^ 7))) :=
    isUnit_F p 7 (p * i) hp
  have hMc : ((p * k : ℕ) : ZMod (p ^ 7)) = (p : ZMod (p ^ 7)) * (k : ZMod (p ^ 7)) := by push_cast; ring
  simp only [T_def, OMA.SisterKappa.tt_def]
  set S := (range (p * i)).filter (fun l => ¬ p ∣ l) with hS
  set F := ∏ l ∈ S, ((l : ℕ) : ZMod (p ^ 7)) with hF
  set P := (p : ZMod (p ^ 7)) with hP
  set Mc := ((p * k : ℕ) : ZMod (p ^ 7)) with hMcd
  set Q := ∏ l ∈ S, (P * Mc - ((l : ℕ) : ZMod (p ^ 7))) with hQd
  set R := ∏ l ∈ S, (P * Mc + ((l : ℕ) : ZMod (p ^ 7))) with hRd
  set Kk := (k : ZMod (p ^ 7)) with hKk
  set I := (i : ZMod (p ^ 7)) with hI
  set v := I⁻¹ with hv
  set K := ((((p * k - 1).choose (i - 1)) ^ 2 * (p * k + (i - 1)).choose (i - 1) : ℕ) : ZMod (p ^ 7))
    with hKd
  set kp := (((Classical.choose OMA.SisterKappa.kap_ex) k ((i - 1) / p) : ℕ) : ZMod (p ^ 7)) with hkp
  set H := (Classical.choose OMA.SisterKappa.hh_ex) (p ^ 7) p (i - 1 + 1) with hH
  set t1 := (((p * (p * k)).choose (p * i) * (p * (p * k) - 1).choose (p * i) *
    (p * (p * k) + p * i - 1).choose (p * i) : ℕ) : ZMod (p ^ 7)) with ht1
  set t := (((p * k).choose i * (p * k - 1).choose i * (p * k + i - 1).choose i : ℕ) : ZMod (p ^ 7))
    with ht
  have hw : t = P ^ 2 * (Kk ^ 2 * (P * Kk - I) * K * v ^ 3) := by
    linear_combination (-t * (1 + I * v + I ^ 2 * v ^ 2)) * hu + v ^ 3 * htid +
      (v ^ 3 * K * (Mc ^ 2 + Mc * P * Kk + P ^ 2 * Kk ^ 2 - I * (Mc + P * Kk))) * hMc
  have step2 : 2 * (t1 - t) = P ^ 6 * ν * Kk * I ^ 2 * (Kk ^ 2 * (P * Kk - I) * K * v ^ 3) := by
    apply (hFu.pow 3).mul_left_cancel
    linear_combination 2 * tid7 + 2 * (Q ^ 2 * R - F ^ 3) * hw + (Kk ^ 2 * (P * Kk - I) * K * v ^ 3) * hx
  linear_combination step2 + (-P ^ 6 * ν * Kk ^ 3 * K * (I ^ 2 * v ^ 2 + I * v + 1)) * hu +
    (-ν * Kk ^ 3 * P) * hK + (ν * Kk ^ 4 * I ^ 2 * v ^ 3 * K + ν * Kk ^ 4 * kp * H) * hz7

theorem kap_blocks (q p k : ℕ) (hp : p.Prime) :
    ∑ j ∈ (range (p * k)).filter (fun j => ¬ p ∣ j), (((Classical.choose OMA.SisterKappa.kap_ex) k ((j - 1) / p) : ℕ) : ZMod q) =
      ((p : ZMod q) - 1) * (Classical.choose OMA.SisterKappa.ee_ex) q k := by
  rw [sum_filter, sum_mul_blocks (fun j => if ¬ p ∣ j then (((Classical.choose OMA.SisterKappa.kap_ex) k ((j - 1) / p) : ℕ) : ZMod q) else 0) p k,
    OMA.SisterKappa.ee_def, mul_sum]
  apply sum_congr rfl
  intro r _
  have hin : ∀ a ∈ range p, (if ¬ p ∣ p * r + a then (((Classical.choose OMA.SisterKappa.kap_ex) k ((p * r + a - 1) / p) : ℕ) : ZMod q) else 0) =
      (((Classical.choose OMA.SisterKappa.kap_ex) k r : ℕ) : ZMod q) - if a = 0 then (((Classical.choose OMA.SisterKappa.kap_ex) k r : ℕ) : ZMod q) else 0 := by
    intro a ha
    have ha' := mem_range.mp ha
    by_cases h0 : a = 0
    · subst h0; simp
    · have hnd : ¬ p ∣ p * r + a := by
        rw [Nat.dvd_add_right (dvd_mul_right p r)]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) ha'
      have hdiv : (p * r + a - 1) / p = r := by
        rw [show p * r + a - 1 = (a - 1) + p * r by omega, Nat.add_mul_div_left _ _ hp.pos,
          Nat.div_eq_of_lt (by omega : a - 1 < p), zero_add]
      rw [if_pos hnd, if_neg h0, hdiv, sub_zero]
  rw [sum_congr rfl hin, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq',
    if_pos (mem_range.mpr hp.pos)]
  ring
theorem tt_top (n : ℕ) (hn : 0 < n) : (Classical.choose OMA.SisterKappa.tt_ex) n n = 0 := by
  simp only [OMA.SisterKappa.tt_def]
  rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
  simp

theorem lawA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) : (Classical.choose LawA_ex) p k := by
  rw [LawA_def]
  intro ν hν
  have hz7 : (p : ZMod (p ^ 7)) ^ 7 = 0 := pow_self_zero p 7
  have hsplit := congrArg (fun z : ℤ => (z : ZMod (p ^ 7)))
    (split_sum p k hp.pos (fun j => (((Classical.choose OMA.SisterKappa.tt_ex) (p * (p * k)) (p * j) : ℕ) : ℤ) - (((Classical.choose OMA.SisterKappa.tt_ex) (p * k) j : ℕ) : ℤ)))
  simp only [Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_natCast] at hsplit
  have hdiff : 2 * ((Classical.choose Asum_ex) (p ^ 7) p (p * k) - (Classical.choose Cs_ex) (p ^ 7) (p * k)) =
      ∑ i' ∈ range (k + 1), 2 * ((Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * (p * i')) - (Classical.choose T_ex) (p ^ 7) (p * k) (p * i')) +
      ∑ j ∈ (range (p * k + 1)).filter (fun j => ¬ p ∣ j),
        2 * ((Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * j) - (Classical.choose T_ex) (p ^ 7) (p * k) j) := by
    simp only [Asum_def, Cs_def]
    rw [← sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_add]
    congr 1
    simp only [T_def]; exact hsplit
  have hB : ∑ i' ∈ range (k + 1), 2 * ((Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * (p * i')) - (Classical.choose T_ex) (p ^ 7) (p * k) (p * i')) =
      -(p : ZMod (p ^ 7)) ^ 6 * ν * (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 7) k := by
    have e1 : (Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * (p * k)) = 0 := by
      simp only [T_def]; rw [tt_top _ (Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hk)), Nat.cast_zero]
    have e2 : (Classical.choose T_ex) (p ^ 7) (p * k) (p * k) = 0 := by
      simp only [T_def]; rw [tt_top _ (Nat.mul_pos hp.pos hk), Nat.cast_zero]
    have e3 : (((Classical.choose OMA.SisterKappa.tt_ex) k k : ℕ) : ZMod (p ^ 7)) = 0 := by rw [tt_top k hk, Nat.cast_zero]
    rw [sum_range_succ, e1, e2, OMA.SisterKappa.XA_def, sum_range_succ, e3, zero_mul, add_zero, sub_self, mul_zero,
      add_zero, mul_sum]
    apply sum_congr rfl
    intro i' hi'
    rw [termB p hp h7 k hk ν hν i' (mem_range.mp hi')]
    simp only [T_def]
  have hA : ∑ j ∈ (range (p * k + 1)).filter (fun j => ¬ p ∣ j),
        2 * ((Classical.choose T_ex) (p ^ 7) (p * (p * k)) (p * j) - (Classical.choose T_ex) (p ^ 7) (p * k) j) =
      (p : ZMod (p ^ 7)) ^ 6 * ν * (k : ZMod (p ^ 7)) ^ 3 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k := by
    rw [filter_succ, sum_congr rfl (fun j hj => termA p hp h7 k hk ν hν j
      (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2), ← mul_sum, kap_blocks (p ^ 7) p k hp]
    linear_combination (-ν * (k : ZMod (p ^ 7)) ^ 3 * (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 7) k) * hz7
  rw [hdiff, hB, hA]
  ring
end OMA.SisterS12b

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1

theorem bq_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = (((Classical.choose OMA.SisterRank1.bb_ex) s : ℤ) : ZMod (p ^ 3)) :=
  ⟨_, fun _ _ => rfl⟩

theorem bq_def : ∀ (p s : ℕ), Classical.choose bq_ex p s = (((Classical.choose OMA.SisterRank1.bb_ex) s : ℤ) : ZMod (p ^ 3)) :=
  Classical.choose_spec bq_ex

theorem G1_ex : ∃ F0 : ∀ p : ℕ, ℕ → ZMod (p ^ 3), ∀ p : ℕ, F0 p 0 = 0 ∧ F0 p 1 = 5 ∧ ∀ s : ℕ, F0 p (s + 2) =
    ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * F0 p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose bq_ex) p (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * F0 p s +
        2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose bq_ex) p s - 2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose bq_ex) p (s + 2)) :=
  ⟨fun p n => (Nat.rec (motive := fun _ => ZMod (p ^ 3) × ZMod (p ^ 3)) ((0 : ZMod (p ^ 3)), (5 : ZMod (p ^ 3)))
      (fun s q => (q.2, ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * q.2 +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose bq_ex) p (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * q.1 +
        2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose bq_ex) p s - 2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose bq_ex) p (s + 2)))) n).1,
    fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem G1_z : ∀ p : ℕ, Classical.choose G1_ex p 0 = 0 := fun p => (Classical.choose_spec G1_ex p).1

theorem G1_o : ∀ p : ℕ, Classical.choose G1_ex p 1 = 5 := fun p => (Classical.choose_spec G1_ex p).2.1

theorem G1_ss : ∀ p s : ℕ, Classical.choose G1_ex p (s + 2) =
    ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * Classical.choose G1_ex p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose bq_ex) p (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * Classical.choose G1_ex p s +
        2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose bq_ex) p s - 2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose bq_ex) p (s + 2)) :=
  fun p => (Classical.choose_spec G1_ex p).2.2

theorem G2_ex : ∃ F0 : ∀ p : ℕ, ℕ → ZMod (p ^ 3), ∀ p : ℕ, F0 p 0 = 0 ∧ F0 p 1 = -2 ∧ ∀ s : ℕ, F0 p (s + 2) =
    ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * F0 p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose G1_ex) p (s + 1) + 11 * (Classical.choose bq_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * F0 p s + 2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose G1_ex) p s + (Classical.choose bq_ex) p s -
        2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose G1_ex) p (s + 2) - (Classical.choose bq_ex) p (s + 2)) :=
  ⟨fun p n => (Nat.rec (motive := fun _ => ZMod (p ^ 3) × ZMod (p ^ 3)) ((0 : ZMod (p ^ 3)), (-2 : ZMod (p ^ 3)))
      (fun s q => (q.2, ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * q.2 +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose G1_ex) p (s + 1) + 11 * (Classical.choose bq_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * q.1 + 2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose G1_ex) p s + (Classical.choose bq_ex) p s -
        2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose G1_ex) p (s + 2) - (Classical.choose bq_ex) p (s + 2)))) n).1,
    fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem G2_z : ∀ p : ℕ, Classical.choose G2_ex p 0 = 0 := fun p => (Classical.choose_spec G2_ex p).1

theorem G2_o : ∀ p : ℕ, Classical.choose G2_ex p 1 = -2 := fun p => (Classical.choose_spec G2_ex p).2.1

theorem G2_ss : ∀ p s : ℕ, Classical.choose G2_ex p (s + 2) =
    ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * Classical.choose G2_ex p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose G1_ex) p (s + 1) + 11 * (Classical.choose bq_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * Classical.choose G2_ex p s + 2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose G1_ex) p s + (Classical.choose bq_ex) p s -
        2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose G1_ex) p (s + 2) - (Classical.choose bq_ex) p (s + 2)) :=
  fun p => (Classical.choose_spec G2_ex p).2.2

theorem Y_ex : ∃ F0 : ∀ p : ℕ, ℕ → ZMod (p ^ 3), ∀ p : ℕ, F0 p 0 = 0 ∧ F0 p 1 = 1 ∧ ∀ s : ℕ, F0 p (s + 2) =
    ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * F0 p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * F0 p s) :=
  ⟨fun p n => (Nat.rec (motive := fun _ => ZMod (p ^ 3) × ZMod (p ^ 3)) ((0 : ZMod (p ^ 3)), (1 : ZMod (p ^ 3)))
      (fun s q => (q.2, ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * q.2 +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * q.1))) n).1,
    fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem Y_z : ∀ p : ℕ, Classical.choose Y_ex p 0 = 0 := fun p => (Classical.choose_spec Y_ex p).1

theorem Y_o : ∀ p : ℕ, Classical.choose Y_ex p 1 = 1 := fun p => (Classical.choose_spec Y_ex p).2.1

theorem Y_ss : ∀ p s : ℕ, Classical.choose Y_ex p (s + 2) =
    ((((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹) *
      ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * Classical.choose Y_ex p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * Classical.choose Y_ex p s) :=
  fun p => (Classical.choose_spec Y_ex p).2.2

theorem sq_inv (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    ((s : ZMod (p ^ 3)) + 2) ^ 2 * (((s : ZMod (p ^ 3)) + 2) ^ 2)⁻¹ = 1 := by
  have hnd : ¬ p ∣ (s + 2) ^ 2 := fun h => by
    have := Nat.le_of_dvd (by positivity) (hp.dvd_of_dvd_pow h); omega
  have := ZMod.coe_mul_inv_eq_one ((s + 2) ^ 2) (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hnd 3)
  push_cast at this
  exact this
theorem G1_rec (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    ((s : ZMod (p ^ 3)) + 2) ^ 2 * (Classical.choose G1_ex) p (s + 2) + 2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose bq_ex) p (s + 2) =
      (11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose G1_ex) p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose bq_ex) p (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose G1_ex) p s +
        2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose bq_ex) p s := by
  have hu := sq_inv p s hp hs
  simp only [G1_z, G1_o, G1_ss]
  linear_combination ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose G1_ex) p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose bq_ex) p (s + 1) + ((s : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose G1_ex) p s +
        2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose bq_ex) p s - 2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose bq_ex) p (s + 2)) * hu
theorem G2_rec (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    ((s : ZMod (p ^ 3)) + 2) ^ 2 * (Classical.choose G2_ex) p (s + 2) + 2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose G1_ex) p (s + 2) + (Classical.choose bq_ex) p (s + 2) =
      (11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose G2_ex) p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose G1_ex) p (s + 1) + 11 * (Classical.choose bq_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose G2_ex) p s + 2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose G1_ex) p s + (Classical.choose bq_ex) p s := by
  have hu := sq_inv p s hp hs
  rw [G2_ss]
  linear_combination ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose G2_ex) p (s + 1) +
        (22 * ((s : ZMod (p ^ 3)) + 1) + 11) * (Classical.choose G1_ex) p (s + 1) + 11 * (Classical.choose bq_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose G2_ex) p s + 2 * ((s : ZMod (p ^ 3)) + 1) * (Classical.choose G1_ex) p s + (Classical.choose bq_ex) p s -
        2 * ((s : ZMod (p ^ 3)) + 2) * (Classical.choose G1_ex) p (s + 2) - (Classical.choose bq_ex) p (s + 2)) * hu
theorem Y_rec (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    ((s : ZMod (p ^ 3)) + 2) ^ 2 * (Classical.choose Y_ex) p (s + 2) =
      (11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose Y_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose Y_ex) p s := by
  have hu := sq_inv p s hp hs
  rw [Y_ss]
  linear_combination ((11 * ((s : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose Y_ex) p (s + 1) +
        ((s : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose Y_ex) p s) * hu
theorem bq_rec (p n : ℕ) :
    ((n : ZMod (p ^ 3)) + 2) ^ 2 * (Classical.choose bq_ex) p (n + 2) =
      (11 * ((n : ZMod (p ^ 3)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 3)) + 1) + 3) * (Classical.choose bq_ex) p (n + 1) +
        ((n : ZMod (p ^ 3)) + 1) ^ 2 * (Classical.choose bq_ex) p n := by
  have e := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (apery_rec n)
  push_cast at e
  simpa [bq_def] using e

theorem homog_x {R : Type*} [CommRing R] (p : ℕ) (x : R)
    (hu : ∀ s, s + 2 < p → IsUnit (x + (s : R) + 2))
    (w : ℕ → R) (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hstep : ∀ s, s + 2 < p → (x + (s : R) + 2) ^ 2 * w (s + 2) =
      (11 * (x + (s : R) + 1) ^ 2 + 11 * (x + (s : R) + 1) + 3) * w (s + 1) + (x + (s : R) + 1) ^ 2 * w s) :
    ∀ s, s < p → w s = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases s with _ | _ | s
    · exact h0
    · exact h1
    · have e := hstep s hs
      rw [ih (s + 1) (by omega) (by omega), ih s (by omega) (by omega)] at e
      have hu2 : IsUnit ((x + (s : R) + 2) ^ 2) := (hu s hs).pow 2
      have : (x + (s : R) + 2) ^ 2 * w (s + 2) = 0 := by rw [e]; ring
      exact (hu2.mul_right_eq_zero).1 this

theorem bb_pm1 (p : ℕ) [Fact p.Prime] : (((Classical.choose OMA.SisterRank1.bb_ex) (p - 1) : ℤ) : ZMod p) = 1 := by
  have hp := Fact.out (p := p.Prime)
  simp only [OMA.SisterRank1.bb_def]
  push_cast
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, add_zero]
  rw [sum_eq_zero, zero_add]
  intro k hk
  rw [mem_range] at hk
  have h := lucas2 p 1 k 0 (k + 1) (by omega) (by omega)
  simp only [mul_one, mul_zero, zero_add] at h
  rw [show p - 1 + (k + 1) = p + k by omega, h, Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
  simp

theorem x2_bpm1 (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose bq_ex) p (p * m - 1) =
      ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose bq_ex) p (m - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hl := lucas_b p (m - 1) hp (p - 1) (by have := hp.one_lt; omega)
  rw [bb_pm1, mul_one, show p * (m - 1) + (p - 1) = p * m - 1 by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
    have := hp.one_lt
    generalize p * m' = A
    omega] at hl
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hl
  obtain ⟨z, hz⟩ := hl
  have hz' := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) hz
  push_cast at hz'
  have h3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
  simp only [bq_def]
  linear_combination (-((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2) * hz' -
    ((m : ZMod (p ^ 3)) ^ 2 * (z : ZMod (p ^ 3))) * h3

theorem b_law3 (p m s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : s < p) :
    (Classical.choose bq_ex) p (p * m + s) = (Classical.choose bq_ex) p m * ((Classical.choose bq_ex) p s + ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) * (Classical.choose G1_ex) p s +
        ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose G2_ex) p s) +
      ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose bq_ex) p (m - 1) * (Classical.choose Y_ex) p s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bq_def, bb_zero]
  set x := (p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3)) with hx
  have h3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
  have hx3 : x ^ 3 = 0 := by rw [hx, mul_pow, h3, zero_mul]
  have hunit : ∀ t, t < p → 0 < t → IsUnit (x + (t : ZMod (p ^ 3))) := by
    intro t ht ht0
    have hnd : ¬ p ∣ p * m + t := fun h => by
      have := (Nat.dvd_add_right (dvd_mul_right p m)).1 h
      have := Nat.le_of_dvd ht0 this; omega
    have := (ZMod.isUnit_iff_coprime _ _).2 (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hnd 3)
    push_cast at this
    exact this
  set Bm := (Classical.choose bq_ex) p m
  set Bm1 := (Classical.choose bq_ex) p (m - 1)
  let F : ℕ → ZMod (p ^ 3) := fun s => Bm * ((Classical.choose bq_ex) p s + x * (Classical.choose G1_ex) p s + x ^ 2 * (Classical.choose G2_ex) p s) + x ^ 2 * Bm1 * (Classical.choose Y_ex) p s
  have hw := homog_x p x (fun s hs => by
      have := hunit (s + 2) hs (by omega); push_cast at this; rw [← add_assoc] at this; exact this)
    (fun s => (Classical.choose bq_ex) p (p * m + s) - F s) ?_ ?_ ?_ s hs
  · exact sub_eq_zero.1 hw
  ·
    simp only [F, add_zero, G1_z, G1_o, G1_ss, G2_z, G2_o, G2_ss, Y_z, Y_o, Y_ss]
    have := bb_pm3 p m hp h5
    simp only [bq_def, bb_zero] at this ⊢
    rw [this]; simp [Bm, bq_def]
  ·
    have e := bq_rec p (p * m - 1)
    have hpm : p * m - 1 + 2 = p * m + 1 := by have := Nat.mul_pos hp.pos hm; omega
    have hpm1 : p * m - 1 + 1 = p * m := by have := Nat.mul_pos hp.pos hm; omega
    rw [hpm, hpm1] at e
    have hc : ((p * m - 1 : ℕ) : ZMod (p ^ 3)) + 1 = x := by
      rw [hx, ← Nat.cast_mul, ← Nat.cast_succ, Nat.succ_eq_add_one, hpm1]
    have hc' : ((p * m - 1 : ℕ) : ZMod (p ^ 3)) = x - 1 := by linear_combination hc
    rw [hc'] at e
    have h0 : (Classical.choose bq_ex) p (p * m) = Bm := by simp only [bq_def, Bm]; exact bb_pm3 p m hp h5
    rw [h0] at e
    have hX := x2_bpm1 p m hp hm
    rw [← hx] at hX
    have hb1 : (Classical.choose bq_ex) p 1 = 3 := by simp [bq_def, bb_one]
    have g1 : (Classical.choose G1_ex) p 1 = 5 := by simp [G1_z, G1_o, G1_ss]
    have g2 : (Classical.choose G2_ex) p 1 = -2 := by simp [G2_z, G2_o, G2_ss]
    have y1 : (Classical.choose Y_ex) p 1 = 1 := by simp [Y_z, Y_o, Y_ss]
    show (Classical.choose bq_ex) p (p * m + 1) - (Bm * ((Classical.choose bq_ex) p 1 + x * (Classical.choose G1_ex) p 1 + x ^ 2 * (Classical.choose G2_ex) p 1) + x ^ 2 * Bm1 * (Classical.choose Y_ex) p 1) = 0
    rw [hb1, g1, g2, y1]
    have hu1 := hunit 1 hp.one_lt one_pos
    push_cast at hu1
    obtain ⟨v, hv⟩ := hu1.exists_left_inv
    have key : (x + 1) ^ 2 * ((Classical.choose bq_ex) p (p * m + 1) - (Bm * (3 + x * 5 + x ^ 2 * (-2)) + x ^ 2 * Bm1 * 1)) = 0 := by
      linear_combination e + hX + ((2 * x - 1) * Bm - (x + 2) * Bm1) * hx3
    have hv2 : v ^ 2 * (x + 1) ^ 2 = 1 := by rw [← mul_pow, hv, one_pow]
    linear_combination v ^ 2 * key - ((Classical.choose bq_ex) p (p * m + 1) - (Bm * (3 + x * 5 + x ^ 2 * (-2)) + x ^ 2 * Bm1 * 1)) * hv2
  · intro t ht
    have eb := bq_rec p (p * m + t)
    have e0 := bq_rec p t
    have e1 := G1_rec p t hp ht
    have e2 := G2_rec p t hp ht
    have eY := Y_rec p t hp ht
    rw [show p * m + t + 2 = p * m + (t + 2) by ring, show p * m + t + 1 = p * m + (t + 1) by ring] at eb
    have hcast : ((p * m + t : ℕ) : ZMod (p ^ 3)) = x + (t : ZMod (p ^ 3)) := by rw [hx]; push_cast; ring
    rw [hcast] at eb
    simp only [F]
    set S := (t : ZMod (p ^ 3))
    linear_combination eb - Bm * e0 - Bm * x * e1 - Bm * x ^ 2 * e2 - x ^ 2 * Bm1 * eY -
      (Bm * ((2 * (S + 2) * (Classical.choose G2_ex) p (t + 2) + (Classical.choose G1_ex) p (t + 2) - (22 * (S + 1) + 11) * (Classical.choose G2_ex) p (t + 1) - 11 * (Classical.choose G1_ex) p (t + 1) -
          2 * (S + 1) * (Classical.choose G2_ex) p t - (Classical.choose G1_ex) p t) + x * ((Classical.choose G2_ex) p (t + 2) - 11 * (Classical.choose G2_ex) p (t + 1) - (Classical.choose G2_ex) p t)) +
        Bm1 * ((2 * (S + 2) * (Classical.choose Y_ex) p (t + 2) - (22 * (S + 1) + 11) * (Classical.choose Y_ex) p (t + 1) - 2 * (S + 1) * (Classical.choose Y_ex) p t) +
          x * ((Classical.choose Y_ex) p (t + 2) - 11 * (Classical.choose Y_ex) p (t + 1) - (Classical.choose Y_ex) p t))) * hx3

theorem cq_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 3)) :=
  ⟨_, fun _ _ => rfl⟩

theorem cq_def : ∀ (p s : ℕ), Classical.choose cq_ex p s = (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 3)) :=
  Classical.choose_spec cq_ex

theorem Hd1_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = (5 : ZMod (p ^ 3))⁻¹ * ((Classical.choose G1_ex) p s + 2 * (Classical.choose G1_ex) p (s - 1)) :=
  ⟨_, fun _ _ => rfl⟩

theorem Hd1_def : ∀ (p s : ℕ), Classical.choose Hd1_ex p s = (5 : ZMod (p ^ 3))⁻¹ * ((Classical.choose G1_ex) p s + 2 * (Classical.choose G1_ex) p (s - 1)) :=
  Classical.choose_spec Hd1_ex

theorem Hd2_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = (5 : ZMod (p ^ 3))⁻¹ * ((Classical.choose G2_ex) p s + 2 * (Classical.choose G2_ex) p (s - 1)) :=
  ⟨_, fun _ _ => rfl⟩

theorem Hd2_def : ∀ (p s : ℕ), Classical.choose Hd2_ex p s = (5 : ZMod (p ^ 3))⁻¹ * ((Classical.choose G2_ex) p s + 2 * (Classical.choose G2_ex) p (s - 1)) :=
  Classical.choose_spec Hd2_ex

theorem Z_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = (5 : ZMod (p ^ 3))⁻¹ * ((Classical.choose Y_ex) p s + 2 * (Classical.choose Y_ex) p (s - 1)) :=
  ⟨_, fun _ _ => rfl⟩

theorem Z_def : ∀ (p s : ℕ), Classical.choose Z_ex p s = (5 : ZMod (p ^ 3))⁻¹ * ((Classical.choose Y_ex) p s + 2 * (Classical.choose Y_ex) p (s - 1)) :=
  Classical.choose_spec Z_ex

theorem lu_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose cq_ex) p s :=
  ⟨_, fun _ _ => rfl⟩

theorem lu_def : ∀ (p s : ℕ), Classical.choose lu_ex p s = ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose cq_ex) p s :=
  Classical.choose_spec lu_ex

theorem lv_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = ((s : ZMod (p ^ 3)))⁻¹ * ((Classical.choose Hd1_ex) p s - ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose cq_ex) p s) :=
  ⟨_, fun _ _ => rfl⟩

theorem lv_def : ∀ (p s : ℕ), Classical.choose lv_ex p s = ((s : ZMod (p ^ 3)))⁻¹ * ((Classical.choose Hd1_ex) p s - ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose cq_ex) p s) :=
  Classical.choose_spec lv_ex

theorem lw_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = ((s : ZMod (p ^ 3)))⁻¹ *
  ((Classical.choose Hd2_ex) p s - ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose Hd1_ex) p s + ((s : ZMod (p ^ 3)))⁻¹ ^ 2 * (Classical.choose cq_ex) p s) :=
  ⟨_, fun _ _ => rfl⟩

theorem lw_def : ∀ (p s : ℕ), Classical.choose lw_ex p s = ((s : ZMod (p ^ 3)))⁻¹ *
  ((Classical.choose Hd2_ex) p s - ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose Hd1_ex) p s + ((s : ZMod (p ^ 3)))⁻¹ ^ 2 * (Classical.choose cq_ex) p s) :=
  Classical.choose_spec lw_ex

theorem ly_ex : ∃ F0 : ∀ (p s : ℕ), ZMod (p ^ 3), ∀ (p s : ℕ), F0 p s = ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose Z_ex) p s :=
  ⟨_, fun _ _ => rfl⟩

theorem ly_def : ∀ (p s : ℕ), Classical.choose ly_ex p s = ((s : ZMod (p ^ 3)))⁻¹ * (Classical.choose Z_ex) p s :=
  Classical.choose_spec ly_ex

theorem unit_inv (p k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one k (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk 3)
theorem five_q (p n : ℕ) : 5 * (Classical.choose cq_ex) p (n + 1) = (Classical.choose bq_ex) p (n + 1) + 2 * (Classical.choose bq_ex) p n := by
  have e := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) (five_c n)
  push_cast at e
  simpa [cq_def, bq_def] using e

theorem c_law3 (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs1 : 1 ≤ s) (hs : s < p) :
    (Classical.choose cq_ex) p (p * m + s) = (Classical.choose bq_ex) p m * ((Classical.choose cq_ex) p s + ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) * (Classical.choose Hd1_ex) p s +
        ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose Hd2_ex) p s) +
      ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose bq_ex) p (m - 1) * (Classical.choose Z_ex) p s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h5 : (5 : ZMod (p ^ 3)) * (5 : ZMod (p ^ 3))⁻¹ = 1 := by
    have := unit_inv p 5 hp (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  have e := five_q p (p * m + t)
  have e0 := five_q p t
  rw [show p * m + t + 1 = p * m + (t + 1) by ring] at e
  have b1 := b_law3 p m (t + 1) hp (by omega) hs
  have b0 := b_law3 p m t hp (by omega) (by omega)
  simp only [Hd1_def, Hd2_def, Z_def, Nat.add_sub_cancel]
  set x := (p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))
  set ι := (5 : ZMod (p ^ 3))⁻¹
  linear_combination ι * e + ι * b1 + 2 * ι * b0 - (Classical.choose bq_ex) p m * ι * e0 -
    ((Classical.choose cq_ex) p (p * m + (t + 1)) - (Classical.choose bq_ex) p m * (Classical.choose cq_ex) p (t + 1)) * h5

theorem l_law3 (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs1 : 1 ≤ s) (hs : s < p) :
    (((p * m + s : ℕ) : ZMod (p ^ 3))) *
      ((Classical.choose bq_ex) p m * ((Classical.choose lu_ex) p s + ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) * (Classical.choose lv_ex) p s +
        ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose lw_ex) p s) +
      ((p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))) ^ 2 * (Classical.choose bq_ex) p (m - 1) * (Classical.choose ly_ex) p s) = (Classical.choose cq_ex) p (p * m + s) := by
  rw [c_law3 p m s hp h7 hs1 hs]
  have hσ := unit_inv p s hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have h3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
  simp only [lu_def, lv_def, lw_def, ly_def]
  push_cast
  set x := (p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3)) with hx
  have hx3 : x ^ 3 = 0 := by rw [hx, mul_pow, h3, zero_mul]
  set σ := ((s : ZMod (p ^ 3)))⁻¹
  linear_combination ((Classical.choose bq_ex) p m * ((Classical.choose cq_ex) p s + x * ((Classical.choose Hd1_ex) p s) + x ^ 2 * (Classical.choose Hd2_ex) p s) + x ^ 2 * (Classical.choose bq_ex) p (m - 1) * (Classical.choose Z_ex) p s) * hσ +
    σ * ((Classical.choose bq_ex) p m * ((Classical.choose Hd2_ex) p s - σ * (Classical.choose Hd1_ex) p s + σ ^ 2 * (Classical.choose cq_ex) p s) + (Classical.choose bq_ex) p (m - 1) * (Classical.choose Z_ex) p s) * hx3 -
    x * (Classical.choose bq_ex) p m * σ * ((Classical.choose cq_ex) p s + x * (Classical.choose Hd1_ex) p s - x * σ * (Classical.choose cq_ex) p s) * hσ
end OMA.SisterS2Lemmas

namespace OMA.SisterS12b
theorem s1_zero_of_lawA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) (hA : (Classical.choose LawA_ex) p k) :
    (p : ℤ) ^ (3 * 0 + 7) ∣ (OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 2)) : ℤ) -
      (OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 1)) : ℤ) -
      (p : ℤ) ^ 3 * ((OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 1)) : ℤ) -
        (OMA.S_oeis_a362726.A208675 (k * p ^ 0) : ℤ)) :=
  s1_zero p hp (by omega) k hk hA (lawB p hp h7 k hk) (lawE p hp (by omega) k hk)

theorem s1_zero_full (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (k : ℕ) (hk : 0 < k) :
    (p : ℤ) ^ (3 * 0 + 7) ∣ (OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 2)) : ℤ) -
      (OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 1)) : ℤ) -
      (p : ℤ) ^ 3 * ((OMA.S_oeis_a362726.A208675 (k * p ^ (0 + 1)) : ℤ) -
        (OMA.S_oeis_a362726.A208675 (k * p ^ 0) : ℤ)) :=
  s1_zero_of_lawA p hp h7 k hk (lawA p hp h7 k hk)
end OMA.SisterS12b

namespace OMA.SisterS2Zero
open PowerSeries Finset OMA.S_oeis_a362726
variable {p : ℕ} [Fact p.Prime]

theorem mu_one_eq (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (s k : ℕ) (hk : k ≠ 0) :
    coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1) =
      ((A208675 (k * p ^ (s + 1)) : ℚ) - (A208675 (k * p ^ s) : ℚ)) / (k : ℚ) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [pow_one]
  rw [hT, hT, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left k (pow_pos hp.pos _), Nat.mul_div_cancel_left k (pow_pos hp.pos _),
    mul_comm k (p ^ (s + 1)), mul_comm k (p ^ s)]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp
  ring

theorem mu_one_dvd (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ))
    (s k : ℕ) (hk : p ∣ k) :
    (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1)) = 0 ∨
      3 * ((s : ℤ) + 1) + 2 ≤
        padicValRat p (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1)) := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne k 0 with rfl | hk0
  · left; simp [hT]
  rw [mu_one_eq T hT s k hk0, show k * p ^ (s + 1) = p * (p ^ s * k) by ring,
    show k * p ^ s = p ^ s * k by ring]
  have hm : p ^ s * k ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk0
  have := A726H3B.vdiv_nat (A726H3B.seed1 hs (p ^ s * k) hm) k hk0
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hk0, padicValNat.prime_pow] at this
  have hv : 1 ≤ padicValNat p k := one_le_padicValNat_of_dvd hk0 hk
  exact A726A.valGE_mono (by rw [Nat.cast_add]; omega) this

theorem s1_bracket (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (s k : ℕ) (hk : 0 < k) (hpk : ¬ p ∣ k)
    (hS1 : (p : ℤ) ^ (3 * s + 7) ∣ (A208675 (k * p ^ (s + 2)) : ℤ) - (A208675 (k * p ^ (s + 1)) : ℤ) -
      (p : ℤ) ^ 3 * ((A208675 (k * p ^ (s + 1)) : ℤ) - (A208675 (k * p ^ s) : ℤ))) :
    (coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ 1) - coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1)) = 0 ∨
      ((3 * s + 7 : ℕ) : ℤ) ≤ padicValRat p ((coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ 1) -
        coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1))) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [mu_one_eq T hT (s + 1) k hk0, mu_one_eq T hT s k hk0]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  obtain ⟨w, hw⟩ := hS1
  have hwq := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast at hwq
  have e : ((A208675 (k * p ^ (s + 1 + 1)) : ℚ) - (A208675 (k * p ^ (s + 1)) : ℚ)) / (k : ℚ) -
      (p : ℚ) ^ 3 * (((A208675 (k * p ^ (s + 1)) : ℚ) - (A208675 (k * p ^ s) : ℚ)) / (k : ℚ)) =
      ((p : ℚ) ^ (3 * s + 7) * (w : ℚ)) / (k : ℚ) := by
    rw [← hwq]; field_simp
  rw [e]
  have h2 := A726H3B.vdiv_nat (A726A.valGE_mul (A726A.valGE_p_pow (p := p) (3 * s + 7))
    (A726A.valGE_int (p := p) w)) k hk0
  rw [padicValNat.eq_zero_of_not_dvd hpk] at h2
  exact A726A.valGE_mono (by push_cast; omega) h2

theorem step (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ))
    (s : ℕ)
    (hlev : ∀ j : ℕ, 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ (s + 2) * j) (T (p ^ (s + 2)) ^ 2) - coeff (p ^ (s + 1) * j) (T (p ^ (s + 1)) ^ 2) =
        (p : ℚ) ^ (3 * (s + 2)) * u / v)
    (hS1 : ∀ k : ℕ, 0 < k → ¬ p ∣ k →
      (p : ℤ) ^ (3 * s + 7) ∣ (A208675 (k * p ^ (s + 2)) : ℤ) - (A208675 (k * p ^ (s + 1)) : ℤ) -
        (p : ℤ) ^ 3 * ((A208675 (k * p ^ (s + 1)) : ℤ) - (A208675 (k * p ^ s) : ℤ)))
    (hS2 : ∀ j : ℕ, 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (coeff (p ^ (s + 2) * (p * j)) (T (p ^ (s + 2)) ^ 2) - coeff (p ^ (s + 1) * (p * j)) (T (p ^ (s + 1)) ^ 2)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * (p * j)) (T (p ^ (s + 1)) ^ 2) - coeff (p ^ s * (p * j)) (T (p ^ s) ^ 2)) =
        (p : ℚ) ^ (3 * s + 7) * u / v)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ (s + 1 + 2) * j) (T (p ^ (s + 1 + 2)) ^ 2) - coeff (p ^ (s + 1 + 1) * j) (T (p ^ (s + 1 + 1)) ^ 2) =
        (p : ℚ) ^ (3 * (s + 1 + 2)) * u / v := by
  have hp := Fact.out (p := p.Prime)
  have h1 := A726H3B.mu_rec T hT D hD (s + 2) (by omega) 2 j
  have h0 := A726H3B.mu_rec T hT D hD (s + 1) (by omega) 2 j
  rw [show s + 2 + 1 - 1 = s + 2 by omega, show s + 2 - 1 = s + 1 by omega] at h1
  rw [show s + 1 + 1 - 1 = s + 1 by omega, show s + 1 - 1 = s by omega, show s + 1 + 1 = s + 2 by omega] at h0
  rw [show s + 1 + 2 = s + 2 + 1 by omega, show s + 1 + 1 = s + 2 by omega]

  have key : (coeff (p ^ (s + 2 + 1) * j) (T (p ^ (s + 2 + 1)) ^ 2) - coeff (p ^ (s + 2) * j) (T (p ^ (s + 2)) ^ 2)) -
      (p : ℚ) ^ 3 * (coeff (p ^ (s + 2) * j) (T (p ^ (s + 2)) ^ 2) - coeff (p ^ (s + 1) * j) (T (p ^ (s + 1)) ^ 2)) =
      (p : ℚ) ^ 2 * ∑ i ∈ range (2 + 1), ((2 : ℕ).choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (2 - i)) *
          ((coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ i) - coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ i)) -
            (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ i) - coeff (p ^ s * k) (T (p ^ s) ^ i))) := by
    rw [h1, h0]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    ring

  have hDi : ∀ n i : ℕ, coeff n (D ^ i) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n (D ^ i)) := by
    intro n i
    have := A726A.coeff_pow_valGE (n := n) (fun m _ => A726H3B.D_int D hD hs m) i
    simpa using this
  have hterm : ∀ i ∈ range (2 + 1), ∀ k ∈ range (p * j + 1),
      coeff (p * j - k) (D ^ (2 - i)) *
          ((coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ i) - coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ i)) -
            (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ i) - coeff (p ^ s * k) (T (p ^ s) ^ i))) = 0 ∨
        ((3 * s + 7 : ℕ) : ℤ) ≤ padicValRat p (coeff (p * j - k) (D ^ (2 - i)) *
          ((coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ i) - coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ i)) -
            (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ i) - coeff (p ^ s * k) (T (p ^ s) ^ i)))) := by
    intro i hi k hk
    rw [mem_range] at hi hk
    interval_cases i
    ·
      left
      have z : ∀ t : ℕ, coeff (p ^ t * k) (T (p ^ t) ^ 0) = if k = 0 then 1 else 0 := by
        intro t
        rw [pow_zero, coeff_one]
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp [hk0, hp.ne_zero]
      rw [z, z, z]; ring
    ·
      have hb : (coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ 1) - coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1)) -
            (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1)) = 0 ∨
          ((3 * s + 7 : ℕ) : ℤ) ≤ padicValRat p ((coeff (p ^ (s + 2) * k) (T (p ^ (s + 2)) ^ 1) -
            coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1)) -
            (p : ℚ) ^ 3 * (coeff (p ^ (s + 1) * k) (T (p ^ (s + 1)) ^ 1) - coeff (p ^ s * k) (T (p ^ s) ^ 1))) := by
        by_cases hpk : p ∣ k
        · have ha := mu_one_dvd T hT hs (s + 1) k hpk
          have hb := mu_one_dvd T hT hs s k hpk
          rw [show s + 1 + 1 = s + 2 by omega] at ha
          have hb3 := A726A.valGE_mul (A726A.valGE_p_pow (p := p) 3) hb
          exact A726A.valGE_sub (A726A.valGE_mono (by push_cast; omega) ha)
            (A726A.valGE_mono (by push_cast; omega) hb3)
        · have hk0 : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · rw [h] at hpk; exact absurd (dvd_zero p) hpk
            · exact h
          exact s1_bracket T hT s k hk0 hpk (hS1 k hk0 hpk)
      have := A726A.valGE_mul (hDi (p * j - k) (2 - 1)) hb
      exact A726A.valGE_mono (by omega) this
    ·
      by_cases hkj : k = p * j
      · subst hkj
        have h3 := A726H3B.valGE_of_pdiv (hS2 j hj)
        have := A726A.valGE_mul (hDi (p * j - p * j) (2 - 2)) h3
        exact A726A.valGE_mono (by omega) this
      · left
        have hne : p * j - k ≠ 0 := by omega
        rw [show 2 - 2 = 0 from rfl, pow_zero, coeff_one, if_neg hne, zero_mul]
  have hB := A726A.valGE_sum (k := ((3 * s + 7 : ℕ) : ℤ)) (range (2 + 1)) _ (fun i hi => by
    have hin := A726A.valGE_sum (k := ((3 * s + 7 : ℕ) : ℤ)) (range (p * j + 1)) _ (fun k hk => hterm i hi k hk)
    have hm := A726A.valGE_mul (A726A.valGE_nat (p := p) ((2 : ℕ).choose i)) hin
    exact A726A.valGE_mono (by simp) hm)
  have hX := A726A.valGE_mul (A726A.valGE_p_pow (p := p) 2) hB
  rw [← key] at hX
  have hL := A726A.valGE_mul (A726A.valGE_p_pow (p := p) 3) (A726H3B.valGE_of_pdiv (hlev j hj))
  have hsum := A726A.valGE_add (A726A.valGE_mono (show ((3 * (s + 1 + 2) : ℕ) : ℤ) ≤ ((2 : ℕ) : ℤ) + ((3 * s + 7 : ℕ) : ℤ)
    by push_cast; omega) hX) (A726A.valGE_mono (show ((3 * (s + 1 + 2) : ℕ) : ℤ) ≤ ((3 : ℕ) : ℤ) + ((3 * (s + 2) : ℕ) : ℤ)
    by push_cast; omega) hL)
  rw [sub_add_cancel] at hsum
  exact A726H3B.pdiv_of_valGE hsum

theorem level3_of_level2_S2 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hp7 : 7 ≤ p)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ))
    (hlev : ∀ j : ℕ, 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ (0 + 2) * j) (T (p ^ (0 + 2)) ^ 2) - coeff (p ^ (0 + 1) * j) (T (p ^ (0 + 1)) ^ 2) =
        (p : ℚ) ^ (3 * (0 + 2)) * u / v)
    (hS2 : ∀ j : ℕ, 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (coeff (p ^ (0 + 2) * (p * j)) (T (p ^ (0 + 2)) ^ 2) - coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2) - coeff (p ^ 0 * (p * j)) (T (p ^ 0) ^ 2)) =
        (p : ℚ) ^ (3 * 0 + 7) * u / v)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ (0 + 1 + 2) * j) (T (p ^ (0 + 1 + 2)) ^ 2) - coeff (p ^ (0 + 1 + 1) * j) (T (p ^ (0 + 1 + 1)) ^ 2) =
        (p : ℚ) ^ (3 * (0 + 1 + 2)) * u / v :=
  step T hT D hD hs 0 hlev
    (fun k hk _ => OMA.SisterS12b.s1_zero_full p (Fact.out) hp7 k hk) hS2 j hj

theorem level3 (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hc : 10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)
    (hS2 : ∀ j : ℕ, 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (coeff (p ^ (0 + 2) * (p * j)) (T (p ^ (0 + 2)) ^ 2) - coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2) - coeff (p ^ 0 * (p * j)) (T (p ^ 0) ^ 2)) =
        (p : ℚ) ^ (3 * 0 + 7) * u / v)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) = (p : ℚ) ^ 9 * u / v := by
  have hp := Fact.out (p := p.Prime)
  have hseed : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ) :=
    fun p hp m s hm hs => OMA.SisterSeed.seed_full p hp m s hm hs
  have hsd := A726D.seed_of_H1 hseed p hp hp7
  have h2 := fun j hj => OMA.SisterH3d.level2 (p := p) hp7 T hT D hD hsd hc j hj
  have := level3_of_level2_S2 T hT D hD hp7 hsd (by simpa using h2) hS2 j hj
  simpa using this
end OMA.SisterS2Zero

namespace OMA.SisterS2Zero
open PowerSeries Finset OMA.S_oeis_a362726
variable {p : ℕ} [Fact p.Prime]
theorem T_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) : T 1 = 0 := by
  ext i
  simp [hT]
theorem T_p_eq (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ)) :
    T p = C (p : ℚ) * D := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  ext i
  rw [hT, coeff_C_mul, hD]
  split_ifs <;> (field_simp; try simp)
theorem s2_bracket (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ)) (j : ℕ) :
    (coeff (p ^ (0 + 2) * (p * j)) (T (p ^ (0 + 2)) ^ 2) - coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2) - coeff (p ^ 0 * (p * j)) (T (p ^ 0) ^ 2)) =
      (p : ℚ) ^ 2 * (2 * ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) D * coeff (p * k) (T p) +
        (p : ℚ) ^ 2 * coeff (p ^ 3 * j) (D ^ 2) - (p : ℚ) ^ 3 * coeff (p ^ 2 * j) (D ^ 2)) := by
  have hp := Fact.out (p := p.Prime)
  have h := A726H3B.mu_rec (p := p) T hT D hD 1 le_rfl 2 (p * j)
  have h1 := T_one T hT
  have hp' := T_p_eq T hT D hD
  have key : ∀ (F : ℕ → ℚ), ∑ i ∈ range (2 + 1), F i = F 0 + F 1 + F 2 := fun F => by
    simp [sum_range_succ]
  have hsq : ∀ n, coeff n (T p ^ 2) = (p : ℚ) ^ 2 * coeff n (D ^ 2) := fun n => by
    rw [hp', mul_pow, ← map_pow, coeff_C_mul]
  simp only [show (1 : ℕ) + 1 = 0 + 2 from rfl, show (0 : ℕ) + 2 - 1 = 0 + 1 from rfl] at h
  rw [h, key]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, show (2 : ℕ) - 0 = 2 from rfl,
    show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self, pow_zero, pow_one, zero_add, one_mul, h1, Nat.cast_one,
    map_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have e0 : ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) (D ^ 2) *
      (coeff (p * k) (1 : PowerSeries ℚ) - coeff k (1 : PowerSeries ℚ)) = 0 := by
    apply sum_eq_zero
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : p * k ≠ 0 := Nat.mul_ne_zero hp.ne_zero hk.ne'
      simp [coeff_one, this, hk.ne']
  have e2 : ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) (1 : PowerSeries ℚ) * coeff (p * k) (T p ^ 2) =
      coeff (p ^ 3 * j) (T p ^ 2) := by
    rw [sum_eq_single (p * (p * j))]
    · simp [pow_succ, mul_comm, mul_left_comm]
    · intro k hk hne
      have : p * (p * j) - k ≠ 0 := by
        have := mem_range.mp hk
        omega
      simp [coeff_one, this]
    · intro hn
      exact absurd (mem_range.mpr (Nat.lt_succ_self _)) hn
  rw [e0, e2, hsq, hsq, show p * (p * j) = p ^ 2 * j by ring]
  push_cast
  ring

theorem s2_of_bracket (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ)) (j : ℕ)
    (hB : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      2 * ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) D * coeff (p * k) (T p) +
        (p : ℚ) ^ 2 * coeff (p ^ 3 * j) (D ^ 2) - (p : ℚ) ^ 3 * coeff (p ^ 2 * j) (D ^ 2) = (p : ℚ) ^ 5 * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (coeff (p ^ (0 + 2) * (p * j)) (T (p ^ (0 + 2)) ^ 2) - coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2) - coeff (p ^ 0 * (p * j)) (T (p ^ 0) ^ 2)) =
        (p : ℚ) ^ (3 * 0 + 7) * u / v := by
  obtain ⟨u, v, hv, h⟩ := hB
  refine ⟨u, v, hv, ?_⟩
  rw [s2_bracket T hT D hD j, h]
  ring
end OMA.SisterS2Zero


namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section Generic
variable {R : Type*} [CommRing R]
theorem sum_range_mul_split (p M : ℕ) (f : ℕ → R) :
    ∑ m ∈ range (p * M), f m = ∑ q ∈ range M, ∑ s ∈ range p, f (p * q + s) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
theorem refl_swap (n : ℕ) (f g : ℕ → R) :
    ∑ t ∈ range n, f t * g (n - 1 - t) = ∑ t ∈ range n, g t * f (n - 1 - t) := by
  rw [← sum_range_reflect (fun t => g t * f (n - 1 - t)) n]
  refine sum_congr rfl (fun t ht => ?_)
  have : n - 1 - (n - 1 - t) = t := by have := mem_range.1 ht; omega
  simp only [this, mul_comm]

theorem dg_ex : ∃ F0 : ∀ {R : Type u} [CommRing R] (P : R) (b u v w y : ℕ → R) (m t : ℕ), R, ∀ {R : Type u} [CommRing R] (P : R) (b u v w y : ℕ → R) (m t : ℕ), F0 P b u v w y m t = b m * (u t + (P * (m : R)) * v t + (P * (m : R)) ^ 2 * w t) + (P * (m : R)) ^ 2 * b (m - 1) * y t :=
  ⟨_, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem dg_def : ∀ {R : Type u} [CommRing R] (P : R) (b u v w y : ℕ → R) (m t : ℕ), Classical.choose dg_ex P b u v w y m t = b m * (u t + (P * (m : R)) * v t + (P * (m : R)) ^ 2 * w t) + (P * (m : R)) ^ 2 * b (m - 1) * y t :=
  Classical.choose_spec dg_ex

theorem cst_ex : ∃ F0 : ∀ {R : Type u} [CommRing R] (n : ℕ) (f g : ℕ → R), R, ∀ {R : Type u} [CommRing R] (n : ℕ) (f g : ℕ → R), F0 n f g = ∑ t ∈ range n, f t * g (n - 1 - t) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem cst_def : ∀ {R : Type u} [CommRing R] (n : ℕ) (f g : ℕ → R), Classical.choose cst_ex n f g = ∑ t ∈ range n, f t * g (n - 1 - t) :=
  Classical.choose_spec cst_ex

theorem Ec_ex : ∃ F0 : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), R, ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), F0 b M = ∑ m ∈ range (M + 1), b m * b (M - m) :=
  ⟨_, fun _ _ => rfl⟩

theorem Ec_def : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), Classical.choose Ec_ex b M = ∑ m ∈ range (M + 1), b m * b (M - m) :=
  Classical.choose_spec Ec_ex

theorem S11c_ex : ∃ F0 : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), R, ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), F0 b M = ∑ m ∈ range (M + 1), (m : R) * ((M - m : ℕ) : R) * (b m * b (M - m)) :=
  ⟨_, fun _ _ => rfl⟩

theorem S11c_def : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), Classical.choose S11c_ex b M = ∑ m ∈ range (M + 1), (m : R) * ((M - m : ℕ) : R) * (b m * b (M - m)) :=
  Classical.choose_spec S11c_ex

theorem S1c_ex : ∃ F0 : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), R, ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), F0 b M = ∑ m ∈ range (M + 1), (m : R) * (b m * b (M - m)) :=
  ⟨_, fun _ _ => rfl⟩

theorem S1c_def : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), Classical.choose S1c_ex b M = ∑ m ∈ range (M + 1), (m : R) * (b m * b (M - m)) :=
  Classical.choose_spec S1c_ex

theorem Gsc_ex : ∃ F0 : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), R, ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), F0 b M = ∑ m ∈ range (M + 1), (m : R) ^ 2 * b (m - 1) * b (M - m) :=
  ⟨_, fun _ _ => rfl⟩

theorem Gsc_def : ∀ {R : Type u} [CommRing R] (b : ℕ → R) (M : ℕ), Classical.choose Gsc_ex b M = ∑ m ∈ range (M + 1), (m : R) ^ 2 * b (m - 1) * b (M - m) :=
  Classical.choose_spec Gsc_ex

theorem inner_conv (P : R) (hP : P ^ 3 = 0) (b u v w y : ℕ → R) (n m m2 : ℕ) :
    ∑ t ∈ range n, (Classical.choose dg_ex) P b u v w y m t * (Classical.choose dg_ex) P b u v w y m2 (n - 1 - t) =
      b m * b m2 * ((Classical.choose cst_ex) n u u + P * ((m : R) + m2) * (Classical.choose cst_ex) n v u +
        P ^ 2 * (((m : R) ^ 2 + (m2 : R) ^ 2) * (Classical.choose cst_ex) n w u + (m : R) * m2 * (Classical.choose cst_ex) n v v)) +
      P ^ 2 * ((m : R) ^ 2 * b (m - 1) * b m2 + (m2 : R) ^ 2 * b m * b (m2 - 1)) * (Classical.choose cst_ex) n y u := by
  have key : ∀ t, (Classical.choose dg_ex) P b u v w y m t * (Classical.choose dg_ex) P b u v w y m2 (n - 1 - t) =
      b m * b m2 * (u t * u (n - 1 - t)) + P * m2 * b m * b m2 * (u t * v (n - 1 - t)) +
      P * m * b m * b m2 * (v t * u (n - 1 - t)) + P ^ 2 * m2 ^ 2 * b m * b m2 * (u t * w (n - 1 - t)) +
      P ^ 2 * m ^ 2 * b m * b m2 * (w t * u (n - 1 - t)) +
      P ^ 2 * m * m2 * b m * b m2 * (v t * v (n - 1 - t)) +
      P ^ 2 * m ^ 2 * b (m - 1) * b m2 * (y t * u (n - 1 - t)) +
      P ^ 2 * m2 ^ 2 * b m * b (m2 - 1) * (u t * y (n - 1 - t)) := by
    intro t
    simp only [dg_def]
    linear_combination
      ((m : R) * b m * v t * ((m2 : R) ^ 2 * (b m2 * w (n - 1 - t) + b (m2 - 1) * y (n - 1 - t))) +
        (m : R) ^ 2 * (b m * w t + b (m - 1) * y t) * ((m2 : R) * b m2 * v (n - 1 - t)) +
        P * ((m : R) ^ 2 * (b m * w t + b (m - 1) * y t)) *
          ((m2 : R) ^ 2 * (b m2 * w (n - 1 - t) + b (m2 - 1) * y (n - 1 - t)))) * hP
  rw [sum_congr rfl (fun t _ => key t)]
  simp only [sum_add_distrib, ← mul_sum]
  rw [refl_swap n u v, refl_swap n u w, refl_swap n u y]
  simp only [cst_def]
  ring
theorem conv_gen (P : R) (hP : P ^ 3 = 0) (b u v w y : ℕ → R) (n M : ℕ) :
    ∑ m ∈ range (M + 1), ∑ t ∈ range n, (Classical.choose dg_ex) P b u v w y m t * (Classical.choose dg_ex) P b u v w y (M - m) (n - 1 - t) =
      ((Classical.choose cst_ex) n u u + P * M * (Classical.choose cst_ex) n v u + P ^ 2 * (M : R) ^ 2 * (Classical.choose cst_ex) n w u) * (Classical.choose Ec_ex) b M +
      P ^ 2 * ((Classical.choose cst_ex) n v v - 2 * (Classical.choose cst_ex) n w u) * (Classical.choose S11c_ex) b M + 2 * P ^ 2 * (Classical.choose cst_ex) n y u * (Classical.choose Gsc_ex) b M := by
  have key : ∀ m ∈ range (M + 1),
      ∑ t ∈ range n, (Classical.choose dg_ex) P b u v w y m t * (Classical.choose dg_ex) P b u v w y (M - m) (n - 1 - t) =
        ((Classical.choose cst_ex) n u u + P * M * (Classical.choose cst_ex) n v u + P ^ 2 * (M : R) ^ 2 * (Classical.choose cst_ex) n w u) * (b m * b (M - m)) +
        P ^ 2 * ((Classical.choose cst_ex) n v v - 2 * (Classical.choose cst_ex) n w u) * ((m : R) * ((M - m : ℕ) : R) * (b m * b (M - m))) +
        P ^ 2 * (Classical.choose cst_ex) n y u * ((m : R) ^ 2 * b (m - 1) * b (M - m)) +
        P ^ 2 * (Classical.choose cst_ex) n y u * (((M - m : ℕ) : R) ^ 2 * b m * b (M - m - 1)) := by
    intro m hm
    have hmM : m ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have hc : (m : R) + ((M - m : ℕ) : R) = M := by rw [Nat.cast_sub hmM]; ring
    rw [inner_conv P hP b u v w y n m (M - m)]
    linear_combination (b m * b (M - m) * (P * (Classical.choose cst_ex) n v u + P ^ 2 * ((m : R) + ((M - m : ℕ) : R) + M) *
      (Classical.choose cst_ex) n w u)) * hc
  rw [sum_congr rfl key]
  have hrefl : ∑ m ∈ range (M + 1), (((M - m : ℕ) : R) ^ 2 * b m * b (M - m - 1)) = (Classical.choose Gsc_ex) b M := by
    rw [Gsc_def, ← sum_range_reflect (fun m => (m : R) ^ 2 * b (m - 1) * b (M - m)) (M + 1)]
    refine sum_congr rfl (fun m hm => ?_)
    have hmM : m ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have e1 : M + 1 - 1 - m = M - m := by omega
    have e2 : M - (M - m) = m := by omega
    simp only [e1, e2]
    ring
  simp only [sum_add_distrib, ← mul_sum]
  rw [hrefl, Ec_def, S11c_def, Gsc_def]
  ring
end Generic
section Instances
variable (p : ℕ)

theorem lq_ex : ∃ F0 : ∀ (p : ℕ) (a : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (a : ℕ), F0 p a = ((a : ZMod (p ^ 3)))⁻¹ * (Classical.choose cq_ex) p a :=
  ⟨_, fun _ _ => rfl⟩

theorem lq_def : ∀ (p : ℕ) (a : ℕ), Classical.choose lq_ex p a = ((a : ZMod (p ^ 3)))⁻¹ * (Classical.choose cq_ex) p a :=
  Classical.choose_spec lq_ex

theorem Xz_ex : ∃ F0 : ∀ (p : ℕ) (N : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (N : ℕ), F0 p N = ∑ a ∈ (range (N + 1)).filter (fun a => ¬ p ∣ a), (Classical.choose lq_ex) p a * (Classical.choose lq_ex) p (N - a) :=
  ⟨_, fun _ _ => rfl⟩

theorem Xz_def : ∀ (p : ℕ) (N : ℕ), Classical.choose Xz_ex p N = ∑ a ∈ (range (N + 1)).filter (fun a => ¬ p ∣ a), (Classical.choose lq_ex) p a * (Classical.choose lq_ex) p (N - a) :=
  Classical.choose_spec Xz_ex

theorem lu'_ex : ∃ F0 : ∀ (p : ℕ) (t : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (t : ℕ), F0 p t = (Classical.choose lu_ex) p (t + 1) :=
  ⟨_, fun _ _ => rfl⟩

theorem lu'_def : ∀ (p : ℕ) (t : ℕ), Classical.choose lu'_ex p t = (Classical.choose lu_ex) p (t + 1) :=
  Classical.choose_spec lu'_ex

theorem lv'_ex : ∃ F0 : ∀ (p : ℕ) (t : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (t : ℕ), F0 p t = (Classical.choose lv_ex) p (t + 1) :=
  ⟨_, fun _ _ => rfl⟩

theorem lv'_def : ∀ (p : ℕ) (t : ℕ), Classical.choose lv'_ex p t = (Classical.choose lv_ex) p (t + 1) :=
  Classical.choose_spec lv'_ex

theorem lw'_ex : ∃ F0 : ∀ (p : ℕ) (t : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (t : ℕ), F0 p t = (Classical.choose lw_ex) p (t + 1) :=
  ⟨_, fun _ _ => rfl⟩

theorem lw'_def : ∀ (p : ℕ) (t : ℕ), Classical.choose lw'_ex p t = (Classical.choose lw_ex) p (t + 1) :=
  Classical.choose_spec lw'_ex

theorem ly'_ex : ∃ F0 : ∀ (p : ℕ) (t : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (t : ℕ), F0 p t = (Classical.choose ly_ex) p (t + 1) :=
  ⟨_, fun _ _ => rfl⟩

theorem ly'_def : ∀ (p : ℕ) (t : ℕ), Classical.choose ly'_ex p t = (Classical.choose ly_ex) p (t + 1) :=
  Classical.choose_spec ly'_ex

theorem P3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
theorem split_idx (M q s : ℕ) (hq : q ≤ M) (hs : s < p) :
    p * M + (p - 1) - (p * q + s) = p * (M - q) + (p - 1 - s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_sub_cancel_left, mul_add]
  omega
theorem E_law (hp : p.Prime) (h5 : 5 ≤ p) (M : ℕ) :
    (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) (p * M + (p - 1)) =
      ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) + (p : ZMod (p ^ 3)) * M * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) +
        (p : ZMod (p ^ 3)) ^ 2 * (M : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p ((Classical.choose G2_ex) p) ((Classical.choose bq_ex) p)) * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) M +
      (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose G1_ex) p) - 2 * (Classical.choose cst_ex) p ((Classical.choose G2_ex) p) ((Classical.choose bq_ex) p)) * (Classical.choose S11c_ex) ((Classical.choose bq_ex) p) M +
      2 * (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p ((Classical.choose Y_ex) p) ((Classical.choose bq_ex) p) * (Classical.choose Gsc_ex) ((Classical.choose bq_ex) p) M := by
  rw [← conv_gen _ (P3 p) ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) ((Classical.choose G1_ex) p) ((Classical.choose G2_ex) p) ((Classical.choose Y_ex) p) p M, Ec_def]
  have hp1 := hp.one_lt
  rw [show p * M + (p - 1) + 1 = p * (M + 1) by rw [mul_add]; omega, sum_range_mul_split]
  refine sum_congr rfl (fun q hq => sum_congr rfl (fun s hs => ?_))
  have hq' : q ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hq)
  have hs' : s < p := mem_range.1 hs
  rw [split_idx p M q s hq' hs', b_law3 p q s hp h5 hs', b_law3 p (M - q) (p - 1 - s) hp h5 (by omega)]
  simp only [dg_def]
theorem lq_digit (hp : p.Prime) (h7 : 7 ≤ p) (m t : ℕ) (ht : t + 1 < p) :
    (Classical.choose lq_ex) p (p * m + t + 1) =
      (Classical.choose dg_ex) (p : ZMod (p ^ 3)) ((Classical.choose bq_ex) p) ((Classical.choose lu'_ex) p) ((Classical.choose lv'_ex) p) ((Classical.choose lw'_ex) p) ((Classical.choose ly'_ex) p) m t := by
  have hnd : ¬ p ∣ p * m + t + 1 := by
    rw [add_assoc, Nat.dvd_add_right (dvd_mul_right p m)]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hL := l_law3 p m (t + 1) hp h7 (by omega) ht
  rw [← add_assoc] at hL
  rw [lq_def, ← hL, ← mul_assoc, mul_comm _ (((p * m + t + 1 : ℕ) : ZMod (p ^ 3))),
    unit_inv p _ hp hnd, one_mul]
  simp only [dg_def, lu'_def, lv'_def, lw'_def, ly'_def]
theorem X_law (hp : p.Prime) (h7 : 7 ≤ p) (M : ℕ) :
    (Classical.choose Xz_ex) p (p * (M + 1)) =
      ((Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) + (p : ZMod (p ^ 3)) * M * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
        (p : ZMod (p ^ 3)) ^ 2 * (M : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) M +
      (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) *
        (Classical.choose S11c_ex) ((Classical.choose bq_ex) p) M +
      2 * (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) * (Classical.choose Gsc_ex) ((Classical.choose bq_ex) p) M := by
  rw [← conv_gen _ (P3 p) ((Classical.choose bq_ex) p) ((Classical.choose lu'_ex) p) ((Classical.choose lv'_ex) p) ((Classical.choose lw'_ex) p) ((Classical.choose ly'_ex) p) (p - 1) M, Xz_def]
  have hp1 := hp.one_lt
  rw [sum_filter, sum_range_succ, if_neg (by simp), add_zero, ← sum_filter,
    OMA.A357506Steps.CosterSPA.reindex p (by omega)]
  refine sum_congr rfl (fun q hq => sum_congr rfl (fun u hu => ?_))
  have hq' : q ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hq)
  have hu' : u < p - 1 := mem_range.1 hu
  have e : p * (M + 1) - (p * q + u + 1) = p * (M - q) + (p - 1 - 1 - u) + 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq'
    rw [Nat.add_sub_cancel_left, mul_add, mul_add]
    omega
  rw [e, lq_digit p hp h7 q u (by omega), lq_digit p hp h7 (M - q) (p - 1 - 1 - u) (by omega)]
end Instances
section ModP
variable (p : ℕ)
theorem absorb4 {R : Type*} [CommRing R] (P : R) (hP : P ^ 3 = 0) (a a' b b' c c' d d' : R) :
    P ^ 2 * ((a + P * a') * (b + P * b') * ((c + P * c') * (d + P * d'))) = P ^ 2 * (a * b * (c * d)) := by
  linear_combination (a' * (b + P * b') * (c + P * c') * (d + P * d') + a * b' * (c + P * c') * (d + P * d') +
    a * b * c' * (d + P * d') + a * b * c * d') * hP
theorem bq_modp (hp : p.Prime) (h5 : 5 ≤ p) (q s : ℕ) (hs : s < p) :
    ∃ E : ZMod (p ^ 3), (Classical.choose bq_ex) p (p * q + s) = (Classical.choose bq_ex) p q * (Classical.choose bq_ex) p s + (p : ZMod (p ^ 3)) * E := by
  refine ⟨(Classical.choose bq_ex) p q * ((q : ZMod (p ^ 3)) * (Classical.choose G1_ex) p s + (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) ^ 2 * (Classical.choose G2_ex) p s) +
    (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) ^ 2 * (Classical.choose bq_ex) p (q - 1) * (Classical.choose Y_ex) p s, ?_⟩
  rw [b_law3 p q s hp h5 hs]
  ring
theorem cast_modp (q s : ℕ) : ((p * q + s : ℕ) : ZMod (p ^ 3)) = (s : ZMod (p ^ 3)) + (p : ZMod (p ^ 3)) * q := by
  push_cast; ring

theorem sig11_ex : ∃ F0 : ∀ (p : ℕ), ZMod (p ^ 3), ∀ (p : ℕ), F0 p = (Classical.choose cst_ex) p (fun s => (s : ZMod (p ^ 3)) * (Classical.choose bq_ex) p s) (fun s => (s : ZMod (p ^ 3)) * (Classical.choose bq_ex) p s) :=
  ⟨_, fun _ => rfl⟩

theorem sig11_def : ∀ (p : ℕ), Classical.choose sig11_ex p = (Classical.choose cst_ex) p (fun s => (s : ZMod (p ^ 3)) * (Classical.choose bq_ex) p s) (fun s => (s : ZMod (p ^ 3)) * (Classical.choose bq_ex) p s) :=
  Classical.choose_spec sig11_ex

theorem gam_ex : ∃ F0 : ∀ (p : ℕ), ZMod (p ^ 3), ∀ (p : ℕ), F0 p = (Classical.choose cst_ex) p (fun s => (s : ZMod (p ^ 3)) ^ 2 * (Classical.choose bq_ex) p (s - 1)) ((Classical.choose bq_ex) p) :=
  ⟨_, fun _ => rfl⟩

theorem gam_def : ∀ (p : ℕ), Classical.choose gam_ex p = (Classical.choose cst_ex) p (fun s => (s : ZMod (p ^ 3)) ^ 2 * (Classical.choose bq_ex) p (s - 1)) ((Classical.choose bq_ex) p) :=
  Classical.choose_spec gam_ex

theorem split_P2 (M : ℕ) (hp1 : 1 ≤ p) (f : ℕ → ZMod (p ^ 3)) (g h : ℕ → ZMod (p ^ 3))
    (hfg : ∀ q s, q ≤ M → s < p → (p : ZMod (p ^ 3)) ^ 2 * f (p * q + s) =
      (p : ZMod (p ^ 3)) ^ 2 * (g s * h (p - 1 - s)) * ((Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q))) :
    (p : ZMod (p ^ 3)) ^ 2 * ∑ m ∈ range (p * M + (p - 1) + 1), f m =
      (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p g h * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) M := by
  rw [show p * M + (p - 1) + 1 = p * (M + 1) by rw [mul_add]; omega, sum_range_mul_split, Ec_def, cst_def]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl (fun q hq => sum_congr rfl (fun s hs => ?_))
  rw [hfg q s (Nat.lt_succ_iff.1 (mem_range.1 hq)) (mem_range.1 hs)]
theorem S11_law (hp : p.Prime) (h5 : 5 ≤ p) (M : ℕ) :
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose S11c_ex) ((Classical.choose bq_ex) p) (p * M + (p - 1)) =
      (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose sig11_ex) p * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) M := by
  rw [S11c_def, sig11_def]
  apply split_P2 p M hp.one_lt.le
  intro q s hq hs
  rw [split_idx p M q s hq hs]
  obtain ⟨E1, h1⟩ := bq_modp p hp h5 q s hs
  obtain ⟨E2, h2⟩ := bq_modp p hp h5 (M - q) (p - 1 - s) (by omega)
  rw [h1, h2, cast_modp, cast_modp, absorb4 _ (P3 p)]
  ring
theorem Gs_law (hp : p.Prime) (h5 : 5 ≤ p) (M : ℕ) :
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose Gsc_ex) ((Classical.choose bq_ex) p) (p * M + (p - 1)) =
      (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose gam_ex) p * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) M := by
  rw [Gsc_def, gam_def]
  apply split_P2 p M hp.one_lt.le
  intro q s hq hs
  rw [split_idx p M q s hq hs]
  obtain ⟨E2, h2⟩ := bq_modp p hp h5 (M - q) (p - 1 - s) (by omega)
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [add_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero]
    push_cast
    linear_combination ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) ^ 2 * (Classical.choose bq_ex) p (p * q - 1) *
      (Classical.choose bq_ex) p (p * (M - q) + (p - 1 - 0))) * P3 p
  · obtain ⟨E1, h1⟩ := bq_modp p hp h5 q (s - 1) (by omega)
    rw [show p * q + s - 1 = p * q + (s - 1) by omega, h1, h2, cast_modp]
    have := absorb4 _ (P3 p) (s : ZMod (p ^ 3)) q (s : ZMod (p ^ 3)) q ((Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (s - 1)) E1
      ((Classical.choose bq_ex) p (M - q) * (Classical.choose bq_ex) p (p - 1 - s)) E2
    linear_combination this
theorem S1_two (b : ℕ → ZMod (p ^ 3)) (M : ℕ) : 2 * (Classical.choose S1c_ex) b M = (M : ZMod (p ^ 3)) * (Classical.choose Ec_ex) b M := by
  have hr : (Classical.choose S1c_ex) b M = ∑ m ∈ range (M + 1), ((M - m : ℕ) : ZMod (p ^ 3)) * (b m * b (M - m)) := by
    rw [S1c_def, ← sum_range_reflect _ (M + 1)]
    refine sum_congr rfl (fun m hm => ?_)
    have hmM : m ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show M + 1 - 1 - m = M - m by omega, show M - (M - m) = m by omega]
    ring
  rw [two_mul]
  nth_rewrite 2 [hr]
  rw [S1c_def, ← sum_add_distrib, Ec_def, mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  have hmM : m ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [Nat.cast_sub hmM]
  ring
end ModP
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterSeed OMA.SisterKappa
theorem unkill (p : ℕ) (hp : p.Prime) (h : p ∣ p ^ 3) (x : ZMod (p ^ 3))
    (hx : (p : ZMod (p ^ 3)) ^ 2 * x = 0) : ZMod.castHom h (ZMod p) x = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  have h1 : ((p ^ 2 * x.val : ℕ) : ZMod (p ^ 3)) = 0 := by push_cast; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : p ^ 2 * p ∣ p ^ 2 * x.val := by rw [← pow_succ]; exact h1
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) h2
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section WLaw
variable (p : ℕ)

theorem lamq_ex : ∃ F0 : ∀ (p : ℕ) (κ : ℕ → ℤ) (k : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (κ : ℕ → ℤ) (k : ℕ), F0 p κ k = (κ k : ZMod (p ^ 3)) * ((k : ℕ) : ZMod (p ^ 3))⁻¹ :=
  ⟨_, fun _ _ _ => rfl⟩

theorem lamq_def : ∀ (p : ℕ) (κ : ℕ → ℤ) (k : ℕ), Classical.choose lamq_ex p κ k = (κ k : ZMod (p ^ 3)) * ((k : ℕ) : ZMod (p ^ 3))⁻¹ :=
  Classical.choose_spec lamq_ex

theorem Wz_ex : ∃ F0 : ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), F0 p κ j = ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k), (Classical.choose lq_ex) p (p * (p * j) - k) * (Classical.choose lamq_ex) p κ k :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Wz_def : ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), Classical.choose Wz_ex p κ j = ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k), (Classical.choose lq_ex) p (p * (p * j) - k) * (Classical.choose lamq_ex) p κ k :=
  Classical.choose_spec Wz_ex

theorem notdvd_digit (hp : p.Prime) (m s : ℕ) (hs : 1 ≤ s) (hsp : s < p) : ¬ p ∣ p * m + s := by
  rw [Nat.dvd_add_right (dvd_mul_right p m)]
  intro h; have := Nat.le_of_dvd (by omega) h; omega

theorem lam_law (hp : p.Prime) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) (s : ℕ) (hs : 1 ≤ s) (hsp : s < p)
    (μ : ℤ) (hμ : ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
      ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ)) (m : ℕ) :
    (p : ZMod (p ^ 3)) * (Classical.choose lamq_ex) p κ (p * m + s) =
      (p : ZMod (p ^ 3)) * (Classical.choose bq_ex) p m * ((Classical.choose lamq_ex) p κ s + (p : ZMod (p ^ 3)) * m * μ) := by
  have hns : ¬ p ∣ s := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnA := notdvd_digit p hp m s hs hsp
  have hd := hμ m
  rw [hκ _ hnA, hκ _ hns] at hd
  have e : (s : ℤ) * ((p : ℤ) ^ 3 * κ (p * m + s)) -
      ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * ((p : ℤ) ^ 3 * κ s + (p : ℤ) ^ 4 * m * s * μ) =
      (p : ℤ) ^ 3 * ((s : ℤ) * κ (p * m + s) - ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (κ s + (p : ℤ) * m * s * μ)) := by
    ring
  rw [e, show (p : ℤ) ^ 5 = (p : ℤ) ^ 3 * p ^ 2 by ring] at hd
  have hx := (mul_dvd_mul_iff_left (pow_ne_zero 3 (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))).1 hd
  have hz : (((p : ℤ) * ((s : ℤ) * κ (p * m + s) - ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (κ s + (p : ℤ) * m * s * μ)) : ℤ) :
      ZMod (p ^ 3)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (p : ℤ) ^ 3 = p * p ^ 2 by ring]
    exact mul_dvd_mul_left _ hx
  push_cast at hz
  have hS := unit_inv p s hp hns
  have hA := unit_inv p _ hp hnA
  push_cast at hA
  simp only [lamq_def, bq_def]
  push_cast
  set S := (s : ZMod (p ^ 3))
  set A := (p : ZMod (p ^ 3)) * (m : ZMod (p ^ 3)) + S
  set P := (p : ZMod (p ^ 3))
  linear_combination (S⁻¹ * A⁻¹) * hz +
    (-P * (κ (p * m + s) : ZMod (p ^ 3)) * A⁻¹ + P ^ 2 * ((Classical.choose OMA.SisterRank1.bb_ex) m : ZMod (p ^ 3)) * m * μ * A * A⁻¹) * hS +
    (P * ((Classical.choose OMA.SisterRank1.bb_ex) m : ZMod (p ^ 3)) * (κ s : ZMod (p ^ 3)) * S⁻¹ + P ^ 2 * ((Classical.choose OMA.SisterRank1.bb_ex) m : ZMod (p ^ 3)) * m * μ) * hA
theorem S1_refl {R : Type*} [CommRing R] (b : ℕ → R) (M : ℕ) :
    ∑ m ∈ range (M + 1), ((M - m : ℕ) : R) * (b m * b (M - m)) = (Classical.choose S1c_ex) b M := by
  rw [S1c_def, ← sum_range_reflect _ (M + 1)]
  refine sum_congr rfl (fun m hm => ?_)
  have hmM : m ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [show M + 1 - 1 - m = M - m by omega, show M - (M - m) = m by omega]
  ring

theorem lam'_ex : ∃ F0 : ∀ (p : ℕ) (κ : ℕ → ℤ) (t : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (κ : ℕ → ℤ) (t : ℕ), F0 p κ t = (Classical.choose lamq_ex) p κ (t + 1) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem lam'_def : ∀ (p : ℕ) (κ : ℕ → ℤ) (t : ℕ), Classical.choose lam'_ex p κ t = (Classical.choose lamq_ex) p κ (t + 1) :=
  Classical.choose_spec lam'_ex

theorem mu'_ex : ∃ F0 : ∀ (p : ℕ) (μ : ℕ → ℤ) (t : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (μ : ℕ → ℤ) (t : ℕ), F0 p μ t = (μ (t + 1) : ZMod (p ^ 3)) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem mu'_def : ∀ (p : ℕ) (μ : ℕ → ℤ) (t : ℕ), Classical.choose mu'_ex p μ t = (μ (t + 1) : ZMod (p ^ 3)) :=
  Classical.choose_spec mu'_ex

theorem w_alg {R : Type*} [CommRing R] (P bq0 b2 b2m lu lv lw ly lam mu m2 q L : R) (hP : P ^ 3 = 0)
    (hl : P * L = P * bq0 * (lam + P * q * mu)) :
    P * ((b2 * (lu + P * m2 * lv + (P * m2) ^ 2 * lw) + (P * m2) ^ 2 * b2m * ly) * L) =
      P * bq0 * b2 * (lam * lu) + P ^ 2 * bq0 * b2 * m2 * (lam * lv) + P ^ 2 * bq0 * b2 * q * (mu * lu) := by
  linear_combination (b2 * (lu + P * m2 * lv + (P * m2) ^ 2 * lw) + (P * m2) ^ 2 * b2m * ly) * hl +
    (bq0 * (b2 * m2 * lv * q * mu + m2 ^ 2 * (b2 * lw + b2m * ly) * (lam + P * q * mu))) * hP

theorem W_law (hp : p.Prime) (h7 : 7 ≤ p) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) (μ : ℕ → ℤ)
    (hμ : ∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
      ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) (j : ℕ) (hj : 0 < j) :
    (p : ZMod (p ^ 3)) * (Classical.choose Wz_ex) p κ j =
      (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) (p * j - 1) +
      (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) *
        (Classical.choose S1c_ex) ((Classical.choose bq_ex) p) (p * j - 1) := by
  have hp1 := hp.one_lt
  set M := p * j - 1 with hMdef
  have hM : p * j = M + 1 := by have := Nat.mul_pos hp.pos hj; omega
  set P := (p : ZMod (p ^ 3)) with hPdef
  have key : ∀ q ∈ range (M + 1),
      P * ∑ u ∈ range (p - 1), (Classical.choose lq_ex) p (p * (M + 1) - (p * q + u + 1)) * (Classical.choose lamq_ex) p κ (p * q + u + 1) =
        P * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) * ((Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q)) +
        P ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) * (((M - q : ℕ) : ZMod (p ^ 3)) * ((Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q))) +
        P ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p) * ((q : ZMod (p ^ 3)) * ((Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q))) := by
    intro q hq
    have hq' : q ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hq)
    have term : ∀ u ∈ range (p - 1),
        P * ((Classical.choose lq_ex) p (p * (M + 1) - (p * q + u + 1)) * (Classical.choose lamq_ex) p κ (p * q + u + 1)) =
          P * (Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q) * ((Classical.choose lam'_ex) p κ u * (Classical.choose lu'_ex) p (p - 1 - 1 - u)) +
          P ^ 2 * (Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q) * ((M - q : ℕ) : ZMod (p ^ 3)) * ((Classical.choose lam'_ex) p κ u * (Classical.choose lv'_ex) p (p - 1 - 1 - u)) +
          P ^ 2 * (Classical.choose bq_ex) p q * (Classical.choose bq_ex) p (M - q) * (q : ZMod (p ^ 3)) * ((Classical.choose mu'_ex) p μ u * (Classical.choose lu'_ex) p (p - 1 - 1 - u)) := by
      intro u hu
      have hu' : u < p - 1 := mem_range.1 hu
      have e : p * (M + 1) - (p * q + u + 1) = p * (M - q) + (p - 1 - 1 - u) + 1 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq'
        rw [hd, Nat.add_sub_cancel_left, mul_add, mul_add]
        omega
      have hl := lam_law p hp κ hκ (u + 1) (by omega) (by omega) (μ (u + 1)) (hμ (u + 1) (by omega) (by omega)) q
      rw [← add_assoc] at hl
      rw [e, lq_digit p hp h7 (M - q) (p - 1 - 1 - u) (by omega)]
      simp only [dg_def, lam'_def, mu'_def]
      exact w_alg _ _ _ _ _ _ _ _ _ _ _ _ _ (P3 p) hl
    rw [mul_sum, sum_congr rfl term]
    simp only [sum_add_distrib, ← mul_sum, cst_def]
    ring
  rw [Wz_def, hM, sum_filter, sum_range_succ, if_neg (by simp), add_zero, ← sum_filter,
    OMA.A357506Steps.CosterSPA.reindex p (by omega), mul_sum, sum_congr rfl key]
  simp only [sum_add_distrib, ← mul_sum]
  rw [S1_refl]
  simp only [Ec_def, S1c_def]
  ring
end WLaw
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open PowerSeries Finset OMA.S_oeis_a362726
variable {p : ℕ} [Fact p.Prime]

theorem Wsum_ex : ∃ F0 : ∀ (p j : ℕ), ℚ, ∀ (p j : ℕ), F0 p j = ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k),
    (A208675 (p * (p * j) - k) : ℚ) / ((p * (p * j) - k : ℕ) : ℚ) *
      (((A208675 (p * k) : ℚ) - (A208675 k : ℚ)) / (k : ℚ)) :=
  ⟨_, fun _ _ => rfl⟩

theorem Wsum_def : ∀ (p j : ℕ), Classical.choose Wsum_ex p j = ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k),
    (A208675 (p * (p * j) - k) : ℚ) / ((p * (p * j) - k : ℕ) : ℚ) *
      (((A208675 (p * k) : ℚ) - (A208675 k : ℚ)) / (k : ℚ)) :=
  Classical.choose_spec Wsum_ex

theorem Xsum_ex : ∃ F0 : ∀ (p N : ℕ), ℚ, ∀ (p N : ℕ), F0 p N = ∑ a ∈ (range (N + 1)).filter (fun a => ¬ p ∣ a),
    (A208675 a : ℚ) / (a : ℚ) * ((A208675 (N - a) : ℚ) / ((N - a : ℕ) : ℚ)) :=
  ⟨_, fun _ _ => rfl⟩

theorem Xsum_def : ∀ (p N : ℕ), Classical.choose Xsum_ex p N = ∑ a ∈ (range (N + 1)).filter (fun a => ¬ p ∣ a),
    (A208675 a : ℚ) / (a : ℚ) * ((A208675 (N - a) : ℚ) / ((N - a : ℕ) : ℚ)) :=
  Classical.choose_spec Xsum_ex

omit [Fact p.Prime] in
theorem coeff_sq (D : PowerSeries ℚ) (n : ℕ) :
    coeff n (D ^ 2) = ∑ a ∈ range (n + 1), coeff a D * coeff (n - a) D := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
omit [Fact p.Prime] in
theorem not_dvd_sub' (N k : ℕ) (hN : p ∣ N) (hk : ¬ p ∣ k) (hkN : k ≤ N) : ¬ p ∣ N - k := by
  intro h
  apply hk
  have := Nat.dvd_sub hN h
  rwa [Nat.sub_sub_self hkN] at this
omit [Fact p.Prime] in
theorem dvd_sub' (N k : ℕ) (hN : p ∣ N) (hk : p ∣ k) : p ∣ N - k := Nat.dvd_sub hN hk

theorem D_dvd2 (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) (hi : p ∣ i) : coeff i D = 0 ∨ (2 : ℤ) ≤ padicValRat p (coeff i D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hD, if_pos hi]
  obtain ⟨m, rfl⟩ := hi
  rcases eq_or_ne m 0 with rfl | hm
  · left; simp
  rw [Nat.mul_div_cancel_left m hp.pos]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have e : (A208675 (p * m) : ℚ) / ((p * m : ℕ) : ℚ) - (A208675 m : ℚ) / (m : ℚ) / (p : ℚ) =
      ((A208675 (p * m) : ℚ) - (A208675 m : ℚ)) / ((p * m : ℕ) : ℚ) := by
    push_cast; field_simp
  rw [e]
  have := A726H3B.vdiv_nat (A726H3B.seed1 hs m hm) (p * m) (Nat.mul_ne_zero hp.ne_zero hm)
  rw [A726H3B.vp_mul_p m hm] at this
  exact A726A.valGE_mono (by omega) this

theorem Tp_pp (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ))
    (k : ℕ) (hk : p ∣ k) : coeff (p * k) (T p) = 0 ∨ (5 : ℤ) ≤ padicValRat p (coeff (p * k) (T p)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases eq_or_ne k 0 with rfl | hk0
  · left; simp [hT]
  rw [hT, if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have e : (p : ℚ) * ((A208675 (p * k) : ℚ) / ((p * k : ℕ) : ℚ)) - (A208675 k : ℚ) / (k : ℚ) =
      ((A208675 (p * k) : ℚ) - (A208675 k : ℚ)) / (k : ℚ) := by
    push_cast; field_simp
  rw [e]
  have hv : 1 ≤ padicValNat p k := one_le_padicValNat_of_dvd hk0 hk
  have := A726H3B.vdiv_nat (A726H3B.seed1 hs k hk0) k hk0
  exact A726A.valGE_mono (by omega) this
omit [Fact p.Prime] in
theorem X_eq (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (N : ℕ) (hN : p ∣ N) :
    ∑ a ∈ (range (N + 1)).filter (fun a => ¬ p ∣ a), coeff a D * coeff (N - a) D = (Classical.choose Xsum_ex) p N := by
  simp only [Xsum_def]
  apply sum_congr rfl
  intro a ha
  rw [mem_filter, mem_range] at ha
  rw [hD, hD, if_neg ha.2, if_neg (not_dvd_sub' N a hN ha.2 (by omega))]
theorem W_eq (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ)) (j : ℕ) :
    ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k),
      coeff (p * (p * j) - k) D * coeff (p * k) (T p) = (Classical.choose Wsum_ex) p j := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [Wsum_def]
  apply sum_congr rfl
  intro k hk
  rw [mem_filter, mem_range] at hk
  have hk0 : k ≠ 0 := by rintro rfl; exact hk.2 (dvd_zero p)
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  rw [hD, if_neg (not_dvd_sub' _ k (dvd_mul_right _ _) hk.2 (by omega)), hT, if_pos (dvd_mul_right p k),
    Nat.mul_div_cancel_left k hp.pos]
  congr 1
  push_cast; field_simp

theorem drop_pk (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ)) (j : ℕ) :
    (2 * ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) D * coeff (p * k) (T p) +
        (p : ℚ) ^ 2 * coeff (p ^ 3 * j) (D ^ 2) - (p : ℚ) ^ 3 * coeff (p ^ 2 * j) (D ^ 2)) -
      (2 * (Classical.choose Wsum_ex) p j + (p : ℚ) ^ 2 * (Classical.choose Xsum_ex) p (p ^ 3 * j) - (p : ℚ) ^ 3 * (Classical.choose Xsum_ex) p (p ^ 2 * j)) = 0 ∨
    (5 : ℤ) ≤ padicValRat p
      ((2 * ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) D * coeff (p * k) (T p) +
        (p : ℚ) ^ 2 * coeff (p ^ 3 * j) (D ^ 2) - (p : ℚ) ^ 3 * coeff (p ^ 2 * j) (D ^ 2)) -
      (2 * (Classical.choose Wsum_ex) p j + (p : ℚ) ^ 2 * (Classical.choose Xsum_ex) p (p ^ 3 * j) - (p : ℚ) ^ 3 * (Classical.choose Xsum_ex) p (p ^ 2 * j))) := by
  have hp := Fact.out (p := p.Prime)
  set Sd := ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => p ∣ k),
    coeff (p * (p * j) - k) D * coeff (p * k) (T p) with hSd
  set Q3 := ∑ a ∈ (range (p ^ 3 * j + 1)).filter (fun a => p ∣ a), coeff a D * coeff (p ^ 3 * j - a) D with hQ3
  set Q2 := ∑ a ∈ (range (p ^ 2 * j + 1)).filter (fun a => p ∣ a), coeff a D * coeff (p ^ 2 * j - a) D with hQ2
  have h3 : p ∣ p ^ 3 * j := Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) j
  have h2 : p ∣ p ^ 2 * j := Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) j
  have key : (2 * ∑ k ∈ range (p * (p * j) + 1), coeff (p * (p * j) - k) D * coeff (p * k) (T p) +
        (p : ℚ) ^ 2 * coeff (p ^ 3 * j) (D ^ 2) - (p : ℚ) ^ 3 * coeff (p ^ 2 * j) (D ^ 2)) -
      (2 * (Classical.choose Wsum_ex) p j + (p : ℚ) ^ 2 * (Classical.choose Xsum_ex) p (p ^ 3 * j) - (p : ℚ) ^ 3 * (Classical.choose Xsum_ex) p (p ^ 2 * j)) =
      (Sd + Sd) + (p : ℚ) ^ 2 * Q3 - (p : ℚ) ^ 3 * Q2 := by
    rw [coeff_sq, coeff_sq, ← sum_filter_add_sum_filter_not (range (p * (p * j) + 1)) (fun k => p ∣ k),
      ← sum_filter_add_sum_filter_not (range (p ^ 3 * j + 1)) (fun k => p ∣ k),
      ← sum_filter_add_sum_filter_not (range (p ^ 2 * j + 1)) (fun k => p ∣ k),
      W_eq T hT D hD j, X_eq D hD _ h3, X_eq D hD _ h2]
    ring
  rw [key]
  have hS : Sd = 0 ∨ (5 : ℤ) ≤ padicValRat p Sd := by
    apply A726A.valGE_sum
    intro k hk
    rw [mem_filter] at hk
    exact A726A.valGE_mono (by norm_num)
      (A726A.valGE_mul (A726H3B.D_int D hD hs _) (Tp_pp T hT hs k hk.2))
  have hQ : ∀ N, p ∣ N → (∑ a ∈ (range (N + 1)).filter (fun a => p ∣ a), coeff a D * coeff (N - a) D) = 0 ∨
      (4 : ℤ) ≤ padicValRat p (∑ a ∈ (range (N + 1)).filter (fun a => p ∣ a), coeff a D * coeff (N - a) D) := by
    intro N hN
    apply A726A.valGE_sum
    intro a ha
    rw [mem_filter] at ha
    exact A726A.valGE_mono (by norm_num)
      (A726A.valGE_mul (D_dvd2 D hD hs a ha.2) (D_dvd2 D hD hs _ (dvd_sub' N a hN ha.2)))
  have t3 := A726A.valGE_mono (k := 5) (by norm_num) (A726A.valGE_mul (A726A.valGE_p_pow (p := p) 2) (hQ _ h3))
  have t2 := A726A.valGE_mono (k := 5) (by norm_num) (A726A.valGE_mul (A726A.valGE_p_pow (p := p) 3) (hQ _ h2))
  exact A726A.valGE_sub (A726A.valGE_add (A726A.valGE_add hS hS) t3) t2

theorem s2_of_reduced (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ)) (j : ℕ)
    (hR : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      2 * (Classical.choose Wsum_ex) p j + (p : ℚ) ^ 2 * (Classical.choose Xsum_ex) p (p ^ 3 * j) - (p : ℚ) ^ 3 * (Classical.choose Xsum_ex) p (p ^ 2 * j) = (p : ℚ) ^ 5 * u / v) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (coeff (p ^ (0 + 2) * (p * j)) (T (p ^ (0 + 2)) ^ 2) - coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2)) -
        (p : ℚ) ^ 3 * (coeff (p ^ (0 + 1) * (p * j)) (T (p ^ (0 + 1)) ^ 2) - coeff (p ^ 0 * (p * j)) (T (p ^ 0) ^ 2)) =
        (p : ℚ) ^ (3 * 0 + 7) * u / v := by
  apply OMA.SisterS2Zero.s2_of_bracket T hT D hD j
  apply A726H3B.pdiv_of_valGE
  have hsum := A726A.valGE_add (drop_pk T hT D hD hs j) (A726H3B.valGE_of_pdiv hR)
  rw [sub_add_cancel] at hsum
  exact_mod_cast hsum

theorem level3_of_reduced (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, coeff i D = if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
      (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
    (hc : 10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)
    (hR : ∀ j : ℕ, 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      2 * (Classical.choose Wsum_ex) p j + (p : ℚ) ^ 2 * (Classical.choose Xsum_ex) p (p ^ 3 * j) - (p : ℚ) ^ 3 * (Classical.choose Xsum_ex) p (p ^ 2 * j) = (p : ℚ) ^ 5 * u / v)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) = (p : ℚ) ^ 9 * u / v := by
  have hp := Fact.out (p := p.Prime)
  have hseed : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (A208675 (m * p ^ s) : ℤ) - (A208675 (m * p ^ (s - 1)) : ℤ) :=
    fun p hp m s hm hs => OMA.SisterSeed.seed_full p hp m s hm hs
  have hsd := A726D.seed_of_H1 hseed p hp hp7
  exact OMA.SisterS2Zero.level3 hp7 T hT D hD hc (fun j hj => s2_of_reduced T hT D hD hsd j (hR j hj)) j hj
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section Assembly
variable (p : ℕ)

theorem Tz_ex : ∃ F0 : ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), ZMod (p ^ 3), ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), F0 p κ j = (Classical.choose Xz_ex) p (p ^ 3 * j) - (p : ZMod (p ^ 3)) * (Classical.choose Xz_ex) p (p ^ 2 * j) + 2 * (p : ZMod (p ^ 3)) * (Classical.choose Wz_ex) p κ j :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Tz_def : ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), Classical.choose Tz_ex p κ j = (Classical.choose Xz_ex) p (p ^ 3 * j) - (p : ZMod (p ^ 3)) * (Classical.choose Xz_ex) p (p ^ 2 * j) + 2 * (p : ZMod (p ^ 3)) * (Classical.choose Wz_ex) p κ j :=
  Classical.choose_spec Tz_ex

theorem U0_ex : ∃ F0 : ∀ (p : ℕ), ZMod (p ^ 3), ∀ (p : ℕ), F0 p = (Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) :=
  ⟨_, fun _ => rfl⟩

theorem U0_def : ∀ (p : ℕ), Classical.choose U0_ex p = (Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) :=
  Classical.choose_spec U0_ex

theorem Kc_ex : ∃ F0 : ∀ (p : ℕ) (κ μ : ℕ → ℤ), ZMod (p ^ 3), ∀ (p : ℕ) (κ μ : ℕ → ℤ), F0 p κ μ = ((Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
      (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) *
    ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p)) +
  (p : ZMod (p ^ 3)) ^ 2 * (((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * (Classical.choose sig11_ex) p +
    2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) * (Classical.choose gam_ex) p) -
  (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) + (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
  2 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
  (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Kc_def : ∀ (p : ℕ) (κ μ : ℕ → ℤ), Classical.choose Kc_ex p κ μ = ((Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
      (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) *
    ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p)) +
  (p : ZMod (p ^ 3)) ^ 2 * (((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * (Classical.choose sig11_ex) p +
    2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) * (Classical.choose gam_ex) p) -
  (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) + (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
  2 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
  (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) :=
  Classical.choose_spec Kc_ex

theorem T_eq (hp : p.Prime) (h7 : 7 ≤ p) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) (μ : ℕ → ℤ)
    (hμ : ∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
      ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s))
    (t : ZMod (p ^ 3)) (hU : (Classical.choose U0_ex) p = (p : ZMod (p ^ 3)) * t) (j : ℕ) (hj : 0 < j) :
    (Classical.choose Tz_ex) p κ j = (Classical.choose Kc_ex) p κ μ * (Classical.choose Ec_ex) ((Classical.choose bq_ex) p) (p * j - 1) := by
  have hp1 := hp.one_lt
  have h5 : 5 ≤ p := by omega
  have hW := W_law p hp h7 κ hκ μ hμ j hj
  set M := p * j - 1 with hMdef
  have hM : p * j = M + 1 := by have := Nat.mul_pos hp.pos hj; omega
  have e3 : p ^ 3 * j = p * ((p * M + (p - 1)) + 1) := by
    rw [show p ^ 3 * j = p * (p * (p * j)) by ring, hM]; congr 1; rw [mul_add]; omega
  have e2 : p ^ 2 * j = p * (M + 1) := by rw [← hM]; ring
  have hX1 := X_law p hp h7 (p * M + (p - 1))
  have hE := E_law p hp h5 M
  have hS := S11_law p hp h5 M
  have hG := Gs_law p hp h5 M
  have hX2 := X_law p hp h7 M
  have hS1 := S1_two p ((Classical.choose bq_ex) p) M
  have hP3 := P3 p
  set P := (p : ZMod (p ^ 3)) with hPdef
  have hMc : (((p * M + (p - 1) : ℕ)) : ZMod (p ^ 3)) = P * M + P - 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1.le]; simp [hPdef]; ring
  have hM'c : ((M : ℕ) : ZMod (p ^ 3)) = P * j - 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) hM
    push_cast at this
    linear_combination -this
  rw [hMc] at hX1
  rw [Tz_def, e3, e2, hX1, hX2, show 2 * P * (Classical.choose Wz_ex) p κ j = 2 * (P * (Classical.choose Wz_ex) p κ j) by ring, hW, hE]
  simp only [U0_def] at hU
  rw [hU]
  simp only [Kc_def]
  rw [← hPdef, hU]
  rw [hM'c] at hS1 ⊢
  have hP4 : P ^ 4 = 0 := by linear_combination P * hP3
  have hP5 : P ^ 5 = 0 := by linear_combination P ^ 2 * hP3
  have hP6 : P ^ 6 = 0 := by linear_combination P ^ 3 * hP3
  have hP7 : P ^ 7 = 0 := by linear_combination P ^ 4 * hP3
  have hP8 : P ^ 8 = 0 := by linear_combination P ^ 5 * hP3
  have hP9 : P ^ 9 = 0 := by linear_combination P ^ 6 * hP3
  have hP10 : P ^ 10 = 0 := by linear_combination P ^ 7 * hP3
  linear_combination (norm := skip)
    ((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * hS +
    2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) * hG +
    P ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) * hS1
  ring_nf
  simp only [hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, zero_mul, add_zero, sub_zero]

theorem Wq_ex : ∃ F0 : ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), ℚ, ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), F0 p κ j = ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k),
    (OMA.S_oeis_a362726.A208675 (p * (p * j) - k) : ℚ) / ((p * (p * j) - k : ℕ) : ℚ) * ((κ k : ℚ) / (k : ℚ)) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Wq_def : ∀ (p : ℕ) (κ : ℕ → ℤ) (j : ℕ), Classical.choose Wq_ex p κ j = ∑ k ∈ (range (p * (p * j) + 1)).filter (fun k => ¬ p ∣ k),
    (OMA.S_oeis_a362726.A208675 (p * (p * j) - k) : ℚ) / ((p * (p * j) - k : ℕ) : ℚ) * ((κ k : ℚ) / (k : ℚ)) :=
  Classical.choose_spec Wq_ex

theorem Wsum_eq (κ : ℕ → ℤ) (hκ : ∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) (j : ℕ) :
    (Classical.choose Wsum_ex) p j = (p : ℚ) ^ 3 * (Classical.choose Wq_ex) p κ j := by
  rw [Wsum_def, Wq_def, mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  rw [mem_filter] at hk
  have h := hκ k hk.2
  rw [OMA.SisterH3d.cc_A, OMA.SisterH3d.cc_A] at h
  have h' : (OMA.S_oeis_a362726.A208675 (p * k) : ℚ) - (OMA.S_oeis_a362726.A208675 k : ℚ) = (p : ℚ) ^ 3 * (κ k : ℚ) := by exact_mod_cast h
  rw [h']; ring
section Rep3
variable (hp : p.Prime)
include hp
theorem rep3_div (z : ℤ) (n : ℕ) (hn : ¬ p ∣ n) (x : ℚ) (hx : x = (z : ℚ) / (n : ℚ)) (y : ZMod (p ^ 3))
    (hy : y = (z : ZMod (p ^ 3)) * ((n : ℕ) : ZMod (p ^ 3))⁻¹) :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * y :=
  ⟨z, n, hn, hx, by rw [hy]; linear_combination (-(z : ZMod (p ^ 3))) * unit_inv p n hp hn⟩
theorem rep3_zero : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (0 : ℚ) = (u : ℚ) / (v : ℚ) ∧
    (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (0 : ZMod (p ^ 3)) :=
  ⟨0, 1, fun h => by have := Nat.le_of_dvd one_pos h; have := hp.two_le; omega, by simp, by simp⟩
theorem rep3_mul {x x' : ℚ} {y y' : ZMod (p ^ 3)}
    (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * y)
    (h' : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * y') :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x * x' = (u : ℚ) / (v : ℚ) ∧
      (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (y * y') := by
  obtain ⟨u, v, hv, rfl, hu⟩ := h
  obtain ⟨u', v', hv', rfl, hu'⟩ := h'
  refine ⟨u * u', v * v', fun hd => (hp.dvd_mul.mp hd).elim hv hv', ?_, ?_⟩
  · push_cast; rw [div_mul_div_comm]
  · push_cast; rw [hu, hu']; ring
theorem rep3_add {x x' : ℚ} {y y' : ZMod (p ^ 3)}
    (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * y)
    (h' : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * y') :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (x + x') = (u : ℚ) / (v : ℚ) ∧
      (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (y + y') := by
  obtain ⟨u, v, hv, rfl, hu⟩ := h
  obtain ⟨u', v', hv', rfl, hu'⟩ := h'
  refine ⟨u * v' + u' * v, v * v', fun hd => (hp.dvd_mul.mp hd).elim hv hv', ?_, ?_⟩
  · have h1 : (v : ℚ) ≠ 0 := by exact_mod_cast (fun h0 : v = 0 => hv (by rw [h0]; exact dvd_zero p))
    have h2 : (v' : ℚ) ≠ 0 := by exact_mod_cast (fun h0 : v' = 0 => hv' (by rw [h0]; exact dvd_zero p))
    push_cast; field_simp
  · push_cast; rw [hu, hu']; ring
theorem rep3_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod (p ^ 3))
    (h : ∀ i ∈ s, ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ f i = (u : ℚ) / (v : ℚ) ∧
      (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * g i) :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (∑ i ∈ s, f i) = (u : ℚ) / (v : ℚ) ∧
      (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep3_zero p hp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact rep3_add p hp (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))
omit hp in
theorem not_dvd_sub3 (N a : ℕ) (hN : p ∣ N) (ha : ¬ p ∣ a) (haN : a ≤ N) : ¬ p ∣ N - a := by
  intro h
  have := Nat.dvd_sub hN h
  rw [Nat.sub_sub_self haN] at this
  exact ha this
theorem rep3_l (a : ℕ) (ha : ¬ p ∣ a) :
    ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (OMA.S_oeis_a362726.A208675 a : ℚ) / (a : ℚ) = (u : ℚ) / (v : ℚ) ∧
      (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (Classical.choose lq_ex) p a :=
  rep3_div p hp ((Classical.choose OMA.SisterRank1.cc_ex) a) a ha _ (by rw [OMA.SisterH3d.cc_A]; push_cast; rfl) _ (by rw [lq_def, cq_def, mul_comm])
theorem rep3_const (z : ℤ) : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (z : ℚ) = (u : ℚ) / (v : ℚ) ∧
    (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (z : ZMod (p ^ 3)) :=
  ⟨z, 1, fun h => by have := Nat.le_of_dvd one_pos h; have := hp.two_le; omega, by simp, by simp⟩
theorem rep3_X (N : ℕ) (hN : p ∣ N) : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (Classical.choose Xsum_ex) p N = (u : ℚ) / (v : ℚ) ∧
    (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (Classical.choose Xz_ex) p N := by
  rw [Xsum_def, Xz_def]
  refine rep3_sum p hp _ _ _ (fun a ha => ?_)
  rw [mem_filter, mem_range] at ha
  exact rep3_mul p hp (rep3_l p hp a ha.2) (rep3_l p hp (N - a) (not_dvd_sub3 p N a hN ha.2 (by omega)))
theorem rep3_W (κ : ℕ → ℤ) (j : ℕ) : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ (Classical.choose Wq_ex) p κ j = (u : ℚ) / (v : ℚ) ∧
    (u : ZMod (p ^ 3)) = (v : ZMod (p ^ 3)) * (Classical.choose Wz_ex) p κ j := by
  rw [Wq_def, Wz_def]
  refine rep3_sum p hp _ _ _ (fun k hk => ?_)
  rw [mem_filter, mem_range] at hk
  exact rep3_mul p hp (rep3_l p hp _ (not_dvd_sub3 p _ k (dvd_mul_right p _) hk.2 (by omega)))
    (rep3_div p hp (κ k) k hk.2 _ rfl _ (by rw [lamq_def]))
end Rep3

theorem hR_of_Tz (hp : p.Prime) (κ : ℕ → ℤ)
    (hκ : ∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) (j : ℕ) (hT : (Classical.choose Tz_ex) p κ j = 0) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      2 * (Classical.choose Wsum_ex) p j + (p : ℚ) ^ 2 * (Classical.choose Xsum_ex) p (p ^ 3 * j) - (p : ℚ) ^ 3 * (Classical.choose Xsum_ex) p (p ^ 2 * j) =
        (p : ℚ) ^ 5 * u / v := by
  have h3 := rep3_X p hp (p ^ 3 * j) (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) j)
  have h2 := rep3_X p hp (p ^ 2 * j) (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) j)
  have hW := rep3_W p hp κ j
  have hm := rep3_const p hp (-(p : ℤ))
  have h2p := rep3_const p hp (2 * (p : ℤ))
  obtain ⟨u, v, hv, hx, hu⟩ :=
    rep3_add p hp (rep3_add p hp h3 (rep3_mul p hp hm h2)) (rep3_mul p hp h2p hW)
  have hval : (Classical.choose Xz_ex) p (p ^ 3 * j) + ((-(p : ℤ) : ℤ) : ZMod (p ^ 3)) * (Classical.choose Xz_ex) p (p ^ 2 * j) +
      ((2 * (p : ℤ) : ℤ) : ZMod (p ^ 3)) * (Classical.choose Wz_ex) p κ j = (Classical.choose Tz_ex) p κ j := by
    rw [Tz_def]; push_cast; ring
  have hz : (u : ZMod (p ^ 3)) = 0 := by rw [hu, hval, hT, mul_zero]
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u (p ^ 3)).mp hz
  refine ⟨w, v, fun h => hv (Int.natCast_dvd_natCast.mp h), ?_⟩
  rw [Wsum_eq p κ hκ j]
  calc _ = (p : ℚ) ^ 2 * ((Classical.choose Xsum_ex) p (p ^ 3 * j) + ((-(p : ℤ) : ℤ) : ℚ) * (Classical.choose Xsum_ex) p (p ^ 2 * j) +
        ((2 * (p : ℤ) : ℤ) : ℚ) * (Classical.choose Wq_ex) p κ j) := by push_cast; ring
    _ = (p : ℚ) ^ 2 * ((u : ℚ) / (v : ℚ)) := by rw [hx]
    _ = _ := by rw [hw]; push_cast; ring
end Assembly
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset PowerSeries OMA.SisterRank1
section CoreU0
variable (p : ℕ)

theorem uinv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem inv_sq_sum_modp (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod p)⁻¹) ^ 2 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (by omega)
  have himg : Ico 1 p = (univ : Finset (ZMod p)ˣ).image (fun u : (ZMod p)ˣ => ((u : ZMod p)).val) := by
    ext m
    simp only [mem_Ico, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h1, hm⟩
      have hpm : ¬ p ∣ m := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      refine ⟨ZMod.unitOfCoprime m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨Nat.pos_of_ne_zero (fun h => ?_), ZMod.val_lt _⟩
      have hc := ZMod.val_coe_unit_coprime u
      rw [h, Nat.coprime_zero_left] at hc
      exact hp.one_lt.ne' hc
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  rw [← uinv_sq_sum p h2 h3]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
theorem castp_inv (hp : p.Prime) (r : ℕ) (hr : r ≠ 0) (k : ℕ) (hk : ¬ p ∣ k) :
    ZMod.castHom (dvd_pow_self p hr) (ZMod p) (((k : ℕ) : ZMod (p ^ r))⁻¹) = ((k : ℕ) : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := ZMod.coe_mul_inv_eq_one k (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk r)
  have h2 := congrArg (ZMod.castHom (dvd_pow_self p hr) (ZMod p)) h1
  rw [map_mul, map_one, map_natCast] at h2
  exact eq_inv_of_mul_eq_one_right h2
theorem lift_P (hp : p.Prime) (x : ZMod (p ^ 3))
    (hx : ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) x = 0) :
    ∃ w : ZMod (p ^ 3), x = (p : ZMod (p ^ 3)) * w := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨w, hw⟩ := hx
  exact ⟨w, by rw [hw]; push_cast; ring⟩

theorem c_shift (hp : p.Prime) (h7 : 7 ≤ p) (s : ℕ) (hs : 1 ≤ s) (hsp : s < p) :
    (((Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod p) = 3 * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have e1 := congrArg (Int.cast : ℤ → ZMod p) (OMA.SisterRank1.five_c (p + s - 1))
  have e2 := congrArg (Int.cast : ℤ → ZMod p) (OMA.SisterRank1.five_c (s - 1))
  have l1 := lucas_b p 1 hp s hsp
  have l2 := lucas_b p 1 hp (s - 1) (by omega)
  rw [show p + s - 1 + 1 = p + s by omega, show p + s - 1 = p * 1 + (s - 1) by omega] at e1
  rw [show s - 1 + 1 = s by omega] at e2
  rw [show p * 1 + s = p + s by ring] at l1
  rw [OMA.SisterRank1.bb_one] at l1 l2
  push_cast at e1 e2 l1 l2
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  apply mul_left_cancel₀ h5
  linear_combination e1 + l1 + 2 * l2 - 3 * e2
theorem core_modp [Fact p.Prime] (hp7 : 7 ≤ p) (hc : 10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) :
    ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod p) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod p) * ((s * (p - s) : ℕ) : ZMod p)⁻¹ = 0 := by
  have hp := Fact.out (p := p.Prime)
  have h := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) hc
  rw [map_mul, map_mul, map_sum, map_sum, map_ofNat, map_ofNat] at h
  have e1 : ∑ k ∈ Ico 1 p, ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      ((((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
    rw [← inv_sq_sum_modp p hp (by omega)]
    refine sum_congr rfl (fun k hk => ?_)
    rw [mem_Ico] at hk
    rw [map_pow, castp_inv p hp 2 two_ne_zero k (fun h => by have := Nat.le_of_dvd (by omega) h; omega)]
  have e2 : ∑ s ∈ Ico 1 p, ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      ((((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) =
      3 * ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod p) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod p) *
        ((s * (p - s) : ℕ) : ZMod p)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl (fun s hs => ?_)
    rw [mem_Ico] at hs
    have hns : ¬ p ∣ s * (p - s) := fun h => (hp.dvd_mul.mp h).elim
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    simp only [map_mul, map_add, map_intCast, map_natCast, map_ofNat,
      castp_inv p hp 2 two_ne_zero _ hns, ZMod.natCast_self]
    push_cast
    rw [c_shift p hp hp7 s hs.1 hs.2]
    ring
  rw [e1, e2, mul_zero] at h
  have h30 : (30 : ZMod p) ≠ 0 := by
    intro h0
    have h' : ((30 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff, show (30 : ℕ) = 6 * 5 by norm_num] at h'
    rcases hp.dvd_mul.mp h' with h6 | h5
    · have := Nat.le_of_dvd (by norm_num) h6; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have h30' : (30 : ZMod p) * ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod p) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod p) *
      ((s * (p - s) : ℕ) : ZMod p)⁻¹ = 0 := by linear_combination h
  exact (mul_eq_zero.mp h30').resolve_left h30
theorem lu_cast (hp : p.Prime) (s : ℕ) (hs : ¬ p ∣ s) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose lu_ex) p s) =
      ((s : ℕ) : ZMod p)⁻¹ * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod p) := by
  rw [lu_def, cq_def, map_mul, castp_inv p hp 3 three_ne_zero s hs, map_intCast]
theorem U0_cast (hp : p.Prime) (h7 : 7 ≤ p) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose U0_ex) p) =
      ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod p) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod p) * ((s * (p - s) : ℕ) : ZMod p)⁻¹ := by
  rw [U0_def, cst_def, map_sum, sum_Ico_eq_sum_range]
  refine sum_congr rfl (fun t ht => ?_)
  rw [mem_range] at ht
  have : Fact p.Prime := ⟨hp⟩
  have hi : p - 1 - 1 - t + 1 = p - (1 + t) := by omega
  have hs1 : ¬ p ∣ 1 + t := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hs2 : ¬ p ∣ p - (1 + t) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [lu'_def, lu'_def, hi, add_comm t 1, map_mul, lu_cast p hp _ hs1, lu_cast p hp _ hs2, Nat.cast_mul, mul_inv]
  ring

theorem U0_of_core [Fact p.Prime] (hp7 : 7 ≤ p) (hc : 10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) :
    ∃ t : ZMod (p ^ 3), (Classical.choose U0_ex) p = (p : ZMod (p ^ 3)) * t := by
  have hp := Fact.out (p := p.Prime)
  apply lift_P p hp
  rw [U0_cast p hp hp7]
  exact core_modp p hp7 hc

theorem level3_of_K [Fact p.Prime] (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (OMA.S_oeis_a362726.A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, coeff i D = if p ∣ i then (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ) -
      (OMA.S_oeis_a362726.A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ))
    (hc : 10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2)
    (hK : ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) ∧ (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
      ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧ (Classical.choose Kc_ex) p κ μ = 0)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) = (p : ℚ) ^ 9 * u / v := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨t, ht⟩ := U0_of_core p hp7 hc
  obtain ⟨κ, μ, hκ, hμ, hK0⟩ := hK
  exact level3_of_reduced (p := p) hp7 T hT D hD hc (fun j hj => hR_of_Tz p hp κ hκ j
    (by rw [T_eq p hp hp7 κ hκ μ hμ t ht j hj, hK0, zero_mul])) j hj
end CoreU0
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section KMod2
variable (p : ℕ)
theorem inv_cast32 (hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) :
    ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2)) (((a : ℕ) : ZMod (p ^ 3))⁻¹) = ((a : ℕ) : ZMod (p ^ 2))⁻¹ := by
  have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) (unit_inv p a hp ha)
  rw [map_mul, map_one, map_natCast] at h1
  have h2 := ZMod.coe_mul_inv_eq_one a (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp ha 2)
  linear_combination ((a : ZMod (p ^ 2))⁻¹) * h1 - (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2)) (((a : ℕ) : ZMod (p ^ 3))⁻¹)) * h2
end KMod2
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section KTop
variable (p : ℕ)

theorem Ac_ex : ∃ F0 : ∀ (p : ℕ), ZMod (p ^ 3), ∀ (p : ℕ), F0 p = (Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p) :=
  ⟨_, fun _ => rfl⟩

theorem Ac_def : ∀ (p : ℕ), Classical.choose Ac_ex p = (Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p) - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) +
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p) :=
  Classical.choose_spec Ac_ex

theorem h2c_ex : ∃ F0 : ∀ (p : ℕ), ZMod (p ^ 3), ∀ (p : ℕ), F0 p = ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 :=
  ⟨_, fun _ => rfl⟩

theorem h2c_def : ∀ (p : ℕ), Classical.choose h2c_ex p = ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 :=
  Classical.choose_spec h2c_ex

theorem Rc_ex : ∃ F0 : ∀ (p : ℕ) (κ μ : ℕ → ℤ), ZMod (p ^ 3), ∀ (p : ℕ) (κ μ : ℕ → ℤ), F0 p κ μ = (Classical.choose h2c_ex) p * ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3)) * ((Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) + 1)) +
  10 * ((p : ZMod (p ^ 3)) ^ 2 * (((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * (Classical.choose sig11_ex) p +
      2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) * (Classical.choose gam_ex) p) +
    2 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
    (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p))) :=
  ⟨_, fun _ _ _ => rfl⟩

theorem Rc_def : ∀ (p : ℕ) (κ μ : ℕ → ℤ), Classical.choose Rc_ex p κ μ = (Classical.choose h2c_ex) p * ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3)) * ((Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) + 1)) +
  10 * ((p : ZMod (p ^ 3)) ^ 2 * (((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * (Classical.choose sig11_ex) p +
      2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) * (Classical.choose gam_ex) p) +
    2 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
    (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p))) :=
  Classical.choose_spec Rc_ex

theorem Kc_regroup (κ μ : ℕ → ℤ) :
    10 * (Classical.choose Kc_ex) p κ μ = (10 * (Classical.choose Ac_ex) p - (Classical.choose h2c_ex) p) *
      ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3)) * ((Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) + 1)) + (Classical.choose Rc_ex) p κ μ := by
  have h3 := P3 p
  simp only [Kc_def, Ac_def, Rc_def]
  linear_combination (10 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) * h3
theorem ten_unit (hp : p.Prime) (h7 : 7 ≤ p) :
    ((10 : ℕ) : ZMod (p ^ 3)) * ((10 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 := by
  apply unit_inv p 10 hp
  intro h
  have h' : p ∣ 2 * 5 := by norm_num; exact h
  rcases hp.dvd_mul.mp h' with h2 | h5
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h5; omega

theorem Kc_zero (hp : p.Prime) (h7 : 7 ≤ p) (κ μ : ℕ → ℤ) (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p) (hII : (Classical.choose Rc_ex) p κ μ = 0) :
    (Classical.choose Kc_ex) p κ μ = 0 := by
  have h := Kc_regroup p κ μ
  rw [hI, sub_self, zero_mul, zero_add, hII] at h
  have hu := ten_unit p hp h7
  push_cast at hu
  linear_combination (((10 : ℕ) : ZMod (p ^ 3))⁻¹) * h - (Classical.choose Kc_ex) p κ μ * hu

theorem core_term (hp : p.Prime) (h7 : 7 ≤ p) (s : ℕ) (hs1 : 1 ≤ s) (hs : s < p) :
    (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 3)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 3)) +
          3 * (p : ZMod (p ^ 3)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 3)) * ((s : ℕ) : ZMod (p ^ 3))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 3))⁻¹ =
      3 * ((Classical.choose lu_ex) p (p - s) * ((Classical.choose lu_ex) p s - (p : ZMod (p ^ 3)) * (Classical.choose lv_ex) p s)) +
      (p : ZMod (p ^ 3)) ^ 2 * (-((Classical.choose lu_ex) p (p - s)) * ((s : ℕ) : ZMod (p ^ 3))⁻¹ *
        (3 * (Classical.choose lv_ex) p s + 3 * (s : ZMod (p ^ 3)) * (Classical.choose lw_ex) p s + (s : ZMod (p ^ 3)) * (Classical.choose ly_ex) p s)) := by
  have hL := l_law3 p 1 s hp h7 hs1 hs
  have hb1 : (Classical.choose bq_ex) p 1 = 3 := by simp [bq_def, bb_one]
  have hb0 : (Classical.choose bq_ex) p 0 = 1 := by simp [bq_def, bb_zero]
  simp only [mul_one, Nat.sub_self, Nat.cast_one, hb1, hb0] at hL
  have hns : ¬ p ∣ s := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnps : ¬ p ∣ p - s := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnd : ¬ p ∣ s * (p - s) := fun h => (hp.dvd_mul.mp h).elim hns hnps
  have h1 := unit_inv p s hp hns
  have h2 := unit_inv p (p - s) hp hnps
  have hpr := unit_inv p (s * (p - s)) hp hnd
  have h3 := P3 p
  simp only [Nat.cast_mul] at hpr ⊢
  set a := ((s : ℕ) : ZMod (p ^ 3))
  set b := ((p - s : ℕ) : ZMod (p ^ 3))
  set X := (a * b)⁻¹
  set ai := a⁻¹
  set bi := b⁻¹
  set P := (p : ZMod (p ^ 3))
  have hX : X = ai * bi := by
    linear_combination (-X) * h1 + (-X * a * ai) * h2 + (ai * bi) * hpr
  simp only [lu_def, cq_def] at hL ⊢
  push_cast at hL ⊢
  set cs := (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 3))
  set cm := (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 3))
  set cps := (((Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 3))
  linear_combination cm * (6 * cs - cps + 3 * P * cs * ai) * hX + cm * ai * bi * hL +
    (-3 * cm * bi * ai * cs - 3 * cm * bi * P * (Classical.choose lv_ex) p s) * h1 +
    (-cm * bi * ai * (3 * (Classical.choose lw_ex) p s + (Classical.choose ly_ex) p s)) * h3
theorem ico_cst (hp1 : 1 < p) (f g : ℕ → ZMod (p ^ 3)) :
    ∑ s ∈ Ico 1 p, g (p - s) * f s = (Classical.choose cst_ex) (p - 1) (fun t => f (t + 1)) (fun t => g (t + 1)) := by
  rw [cst_def, sum_Ico_eq_sum_range]
  refine sum_congr rfl (fun t ht => ?_)
  rw [mem_range] at ht
  rw [show p - 1 - 1 - t + 1 = p - (1 + t) by omega, add_comm t 1]
  ring

theorem core_lhs (hp : p.Prime) (h7 : 7 ≤ p) :
    10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))
        (10 * ((Classical.choose U0_ex) p - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p))) := by
  have hp1 := hp.one_lt
  set φ := ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))
  have key : ∀ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      φ ((((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 3)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 3)) +
          3 * (p : ZMod (p ^ 3)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 3)) * ((s : ℕ) : ZMod (p ^ 3))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 3))⁻¹) := by
    intro s hs
    rw [mem_Ico] at hs
    have hns : ¬ p ∣ s := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hnps : ¬ p ∣ p - s := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hnd : ¬ p ∣ s * (p - s) := fun h => (hp.dvd_mul.mp h).elim hns hnps
    simp only [φ, map_mul, map_add, map_intCast, map_natCast, map_ofNat, inv_cast32 p hp s hns,
      inv_cast32 p hp _ hnd]
  have e3 : ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 3)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 3)) +
          3 * (p : ZMod (p ^ 3)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 3)) * ((s : ℕ) : ZMod (p ^ 3))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 3))⁻¹ =
      3 * ((Classical.choose U0_ex) p - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p)) +
      (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Ico 1 p, (-((Classical.choose lu_ex) p (p - s)) * ((s : ℕ) : ZMod (p ^ 3))⁻¹ *
        (3 * (Classical.choose lv_ex) p s + 3 * (s : ZMod (p ^ 3)) * (Classical.choose lw_ex) p s + (s : ZMod (p ^ 3)) * (Classical.choose ly_ex) p s)) := by
    rw [sum_congr rfl (fun s hs => core_term p hp h7 s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2),
      sum_add_distrib, ← mul_sum, ← mul_sum]
    have hU : ∑ s ∈ Ico 1 p, (Classical.choose lu_ex) p (p - s) * (Classical.choose lu_ex) p s = (Classical.choose U0_ex) p := by
      simp only [U0_def, show (Classical.choose lu'_ex) p = _ from funext (lu'_def p)]; exact ico_cst p hp1 ((Classical.choose lu_ex) p) ((Classical.choose lu_ex) p)
    have hV : ∑ s ∈ Ico 1 p, (Classical.choose lu_ex) p (p - s) * (Classical.choose lv_ex) p s = (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p) :=
      by simp only [show (Classical.choose lv'_ex) p = _ from funext (lv'_def p), show (Classical.choose lu'_ex) p = _ from funext (lu'_def p)]; exact ico_cst p hp1 ((Classical.choose lv_ex) p) ((Classical.choose lu_ex) p)
    have hs : ∑ s ∈ Ico 1 p, (Classical.choose lu_ex) p (p - s) * ((Classical.choose lu_ex) p s - (p : ZMod (p ^ 3)) * (Classical.choose lv_ex) p s) =
        ∑ s ∈ Ico 1 p, ((Classical.choose lu_ex) p (p - s) * (Classical.choose lu_ex) p s - (p : ZMod (p ^ 3)) * ((Classical.choose lu_ex) p (p - s) * (Classical.choose lv_ex) p s)) :=
      sum_congr rfl (fun s _ => by ring)
    rw [hs, sum_sub_distrib, ← mul_sum, hU, hV]
  have hP2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
  rw [sum_congr rfl key, ← map_sum, e3]
  simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, hP2, zero_mul, add_zero]
  ring
theorem phi_h2c (hp : p.Prime) :
    ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2)) ((Classical.choose h2c_ex) p) =
      ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
  rw [h2c_def, map_sum]
  refine sum_congr rfl (fun k hk => ?_)
  rw [mem_Ico] at hk
  have hnk : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [map_pow, inv_cast32 p hp k hnk]
theorem three_cancel (hp : p.Prime) (h7 : 7 ≤ p) (a b : ZMod (p ^ 2)) :
    3 * a = 3 * b ↔ a - b = 0 := by
  have h3 : ((3 : ℕ) : ZMod (p ^ 2)) * ((3 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 3 (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) 2)
  push_cast at h3
  constructor
  · intro h
    linear_combination (((3 : ℕ) : ZMod (p ^ 2))⁻¹) * h - (a - b) * h3
  · intro h
    linear_combination 3 * h

theorem core_iff (hp : p.Prime) (h7 : 7 ≤ p) :
    (10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) ↔
    ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))
        (10 * ((Classical.choose U0_ex) p - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p)) - (Classical.choose h2c_ex) p) = 0 := by
  rw [core_lhs p hp h7, map_sub, phi_h2c p hp]
  exact three_cancel p hp h7 _ _

theorem core_of_I (hp : p.Prime) (h7 : 7 ≤ p) (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p) :
    10 * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
  rw [core_iff p hp h7]
  have e : 10 * ((Classical.choose U0_ex) p - (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lu'_ex) p)) - (Classical.choose h2c_ex) p =
      (p : ZMod (p ^ 3)) ^ 2 * (-10 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) := by
    rw [← hI]; simp only [Ac_def, U0_def]; ring
  have hP2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 2)
  rw [e, map_mul, map_pow, map_natCast, hP2, zero_mul]

theorem level3_of_I_II [Fact p.Prime] (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, PowerSeries.coeff i (T q) = (q : ℚ) * ((OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (OMA.S_oeis_a362726.A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, PowerSeries.coeff i D = if p ∣ i then (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ) -
      (OMA.S_oeis_a362726.A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ))
    (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p)
    (hII : ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) ∧
      (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
        ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧ (Classical.choose Rc_ex) p κ μ = 0)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - PowerSeries.coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) =
        (p : ℚ) ^ 9 * u / v := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨κ, μ, hκ, hμ, hR⟩ := hII
  exact level3_of_K p hp7 T hT D hD (core_of_I p hp hp7 hI)
    ⟨κ, μ, hκ, hμ, Kc_zero p hp hp7 κ μ hI hR⟩ j hj
end KTop
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section TopII
variable (p : ℕ)
theorem h2c_P (hp : p.Prime) (h7 : 7 ≤ p) : ∃ x : ZMod (p ^ 3), (Classical.choose h2c_ex) p = (p : ZMod (p ^ 3)) * x := by
  apply lift_P p hp
  rw [h2c_def, map_sum]
  rw [← inv_sq_sum_modp p hp (by omega)]
  refine sum_congr rfl (fun k hk => ?_)
  rw [mem_Ico] at hk
  have hnk : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  rw [map_pow, castp_inv p hp 3 three_ne_zero k hnk]
theorem Rc_of_pieces (hp : p.Prime) (h7 : 7 ≤ p) (κ μ : ℕ → ℤ)
    (ha : (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) = 0)
    (hbY : (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) = 0)
    (hbV : (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) = 0)
    (hd : (Classical.choose h2c_ex) p * ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3))) +
      20 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
      10 * (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) = 0) :
    (Classical.choose Rc_ex) p κ μ = 0 := by
  obtain ⟨x, hx⟩ := h2c_P p hp h7
  rw [Rc_def]
  linear_combination hd - x * ha + 10 * (Classical.choose sig11_ex) p * hbV + 20 * (Classical.choose gam_ex) p * hbY
    + (-((p : ZMod (p ^ 3))) * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p)) * hx

theorem level3_of_I_pieces [Fact p.Prime] (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, PowerSeries.coeff i (T q) = (q : ℚ) * ((OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (OMA.S_oeis_a362726.A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, PowerSeries.coeff i D = if p ∣ i then (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ) -
      (OMA.S_oeis_a362726.A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ))
    (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p)
    (ha : (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) = 0)
    (hbY : (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) = 0)
    (hbV : (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) = 0)
    (hd : ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) ∧
      (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
        ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧
      (Classical.choose h2c_ex) p * ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3))) +
        20 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
        10 * (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) = 0)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - PowerSeries.coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) =
        (p : ℚ) ^ 9 * u / v := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨κ, μ, hκ, hμ, hdd⟩ := hd
  exact level3_of_I_II p hp7 T hT D hD hI
    ⟨κ, μ, hκ, hμ, Rc_of_pieces p hp hp7 κ μ ha hbY hbV hdd⟩ j hj
end TopII
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
section BetaA
variable (p : ℕ)

theorem bp_ex : ∃ F0 : ∀ (p : ℕ) (a : ℕ), ZMod p, ∀ (p : ℕ) (a : ℕ), F0 p a = (((Classical.choose OMA.SisterRank1.bb_ex) a : ℤ) : ZMod p) :=
  ⟨_, fun _ _ => rfl⟩

theorem bp_def : ∀ (p : ℕ) (a : ℕ), Classical.choose bp_ex p a = (((Classical.choose OMA.SisterRank1.bb_ex) a : ℤ) : ZMod p) :=
  Classical.choose_spec bp_ex

theorem g1p_ex : ∃ F0 : ∀ (p : ℕ) (a : ℕ), ZMod p, ∀ (p : ℕ) (a : ℕ), F0 p a = ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose G1_ex) p a) :=
  ⟨_, fun _ _ => rfl⟩

theorem g1p_def : ∀ (p : ℕ) (a : ℕ), Classical.choose g1p_ex p a = ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose G1_ex) p a) :=
  Classical.choose_spec g1p_ex

theorem bp_rec (n : ℕ) :
    ((n : ZMod p) + 2) ^ 2 * (Classical.choose bp_ex) p (n + 2) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * (Classical.choose bp_ex) p (n + 1) +
        ((n : ZMod p) + 1) ^ 2 * (Classical.choose bp_ex) p n := by
  have e := congrArg (Int.cast : ℤ → ZMod p) (apery_rec n)
  push_cast at e
  simpa [bp_def] using e
theorem cast_bq (a : ℕ) : ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose bq_ex) p a) = (Classical.choose bp_ex) p a := by
  simp [bq_def, bp_def]
theorem g1p_rec (hp : p.Prime) (s : ℕ) (hs : s + 2 < p) :
    ((s : ZMod p) + 2) ^ 2 * (Classical.choose g1p_ex) p (s + 2) + 2 * ((s : ZMod p) + 2) * (Classical.choose bp_ex) p (s + 2) =
      (11 * ((s : ZMod p) + 1) ^ 2 + 11 * ((s : ZMod p) + 1) + 3) * (Classical.choose g1p_ex) p (s + 1) +
        (22 * ((s : ZMod p) + 1) + 11) * (Classical.choose bp_ex) p (s + 1) + ((s : ZMod p) + 1) ^ 2 * (Classical.choose g1p_ex) p s +
        2 * ((s : ZMod p) + 1) * (Classical.choose bp_ex) p s := by
  have e := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) (G1_rec p s hp hs)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, cast_bq] at e
  simp only [g1p_def]
  linear_combination e
theorem g1p_zero : (Classical.choose g1p_ex) p 0 = 0 := by rw [g1p_def, G1_z]; simp
theorem g1p_one : (Classical.choose g1p_ex) p 1 = 5 := by simp only [g1p_def, G1_z, G1_o, G1_ss, map_ofNat]
theorem bp_zero : (Classical.choose bp_ex) p 0 = 1 := by simp [bp_def, bb_zero]
theorem bp_one : (Classical.choose bp_ex) p 1 = 3 := by simp [bp_def, bb_one]
theorem cast_sub_nat (k : ℕ) (hk : k ≤ p) : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]
theorem cast_sub_nat' (hp : p.Prime) (s : ℕ) (hs : s + 2 < p) :
    ((p - 3 - s : ℕ) : ZMod p) = -((s : ZMod p) + 3) := by
  rw [show p - 3 - s = p - (s + 3) by omega, cast_sub_nat p (s + 3) (by omega)]
  push_cast; ring
theorem bp_pm1 (hp : p.Prime) : (Classical.choose bp_ex) p (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [bp_def]; exact bb_pm1 p
theorem bp_pm2 (hp : p.Prime) (h5 : 5 ≤ p) : (Classical.choose bp_ex) p (p - 2) = -3 := by
  have e := bp_rec p (p - 2)
  rw [show p - 2 + 2 = p by omega, show p - 2 + 1 = p - 1 by omega, cast_sub_nat p 2 (by omega),
    bp_pm1 p hp] at e
  push_cast at e
  linear_combination -e
theorem unit_small_p (hp : p.Prime) (j : ℕ) (hj : 0 < j) (hjp : j < p) : IsUnit ((j : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply Ne.isUnit
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hj h
  omega
theorem neg_one_sq_pow (a : ℕ) : ((-1 : ZMod p) ^ a) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem refl_b (hp : p.Prime) (h5 : 5 ≤ p) (a : ℕ) (ha : a < p) :
    (Classical.choose bp_ex) p (p - 1 - a) = (-1) ^ a * (Classical.choose bp_ex) p a := by
  have hw := homog (R := ZMod p) p (unit_small_p p hp)
    (fun a => (-1 : ZMod p) ^ a * (Classical.choose bp_ex) p (p - 1 - a) - (Classical.choose bp_ex) p a)
    (by simp only [pow_zero, one_mul, Nat.sub_zero, bp_pm1 p hp, bp_zero, sub_self])
    (by
      intro _
      simp only [pow_one, show p - 1 - 1 = p - 2 by omega, bp_pm2 p hp h5, bp_one]
      ring)
    (by
      intro s hs
      have E := bp_rec p s
      have E' := bp_rec p (p - 3 - s)
      rw [cast_sub_nat' p hp s hs] at E'
      rw [show p - 3 - s + 2 = p - 1 - s by omega, show p - 3 - s + 1 = p - 1 - (s + 1) by omega,
        show p - 3 - s = p - 1 - (s + 2) by omega] at E'
      linear_combination (-(-1 : ZMod p) ^ s) * E' - E)
    a ha
  linear_combination (-1 : ZMod p) ^ a * hw - (Classical.choose bp_ex) p (p - 1 - a) * neg_one_sq_pow p a
theorem three_ne_zero_p (hp : p.Prime) (h7 : 7 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega
theorem two_ne_zero_p (hp : p.Prime) (h7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega
theorem P_pows (hp : p.Prime) :
    (p : ZMod (p ^ 3)) ^ 3 = 0 ∧ (p : ZMod (p ^ 3)) ^ 4 = 0 ∧ (p : ZMod (p ^ 3)) ^ 5 = 0 ∧
      (p : ZMod (p ^ 3)) ^ 6 = 0 := by
  have h3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 3)
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [show 4 = 3 + 1 by rfl, pow_add, h3, zero_mul]
  · rw [show 5 = 3 + 2 by rfl, pow_add, h3, zero_mul]
  · rw [show 6 = 3 + 3 by rfl, pow_add, h3, zero_mul]
theorem kb_of (hp : p.Prime) (x : ZMod (p ^ 3)) (c : ZMod p)
    (hx : ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) x = c) (c' : ℤ) (hc : ((c' : ℤ) : ZMod p) = c) :
    (p : ZMod (p ^ 3)) ^ 2 * x = (p : ZMod (p ^ 3)) ^ 2 * (c' : ZMod (p ^ 3)) := by
  have := OMA.SisterKappa.kill1 p 3 hp (by norm_num) (dvd_pow_self p three_ne_zero) (x - (c' : ZMod (p ^ 3)))
    (by rw [map_sub, hx, map_intCast, hc, sub_self])
  simp only [show (3 : ℕ) - 1 = 2 from rfl] at this
  linear_combination this

theorem g1p_top (hp : p.Prime) (h7 : 7 ≤ p) : 3 * (Classical.choose g1p_ex) p (p - 1) + (Classical.choose g1p_ex) p (p - 2) = 5 := by
  have := Fact.mk hp
  obtain ⟨h3, h4, h5, h6⟩ := P_pows p hp
  have hb1 : (Classical.choose bq_ex) p 1 = 3 := by simp [bq_def, bb_one]
  have hb0 : (Classical.choose bq_ex) p 0 = 1 := by simp [bq_def, bb_zero]
  have H1 := b_law3 p 1 (p - 1) hp (by omega) (by omega)
  have H2 := b_law3 p 1 (p - 2) hp (by omega) (by omega)
  rw [show p * 1 + (p - 1) = 2 * p - 1 by omega, hb1, Nat.cast_one, mul_one, Nat.sub_self, hb0] at H1
  rw [show p * 1 + (p - 2) = 2 * p - 2 by omega, hb1, Nat.cast_one, mul_one, Nat.sub_self, hb0] at H2
  have r1 := bq_rec p (2 * p - 2)
  rw [show 2 * p - 2 + 2 = 2 * p by omega, show 2 * p - 2 + 1 = 2 * p - 1 by omega,
    show ((2 * p - 2 : ℕ) : ZMod (p ^ 3)) = 2 * (p : ZMod (p ^ 3)) - 2 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at r1
  have r0 := bq_rec p (p - 2)
  rw [show p - 2 + 2 = p by omega, show p - 2 + 1 = p - 1 by omega,
    show ((p - 2 : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - 2 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at r0
  have kb1 := kb_of p hp ((Classical.choose bq_ex) p (p - 1)) 1 (by rw [cast_bq, bp_pm1 p hp]) 1 (by simp)
  have kb2 := kb_of p hp ((Classical.choose bq_ex) p (p - 2)) (-3) (by rw [cast_bq, bp_pm2 p hp (by omega)]) (-3) (by simp)
  push_cast at kb1 kb2
  have key : (p : ZMod (p ^ 3)) ^ 2 * (3 * (3 * (Classical.choose G1_ex) p (p - 1) + (Classical.choose G1_ex) p (p - 2) - 5)) = 0 := by
    linear_combination (norm := ring_nf) (-(p : ZMod (p ^ 3))) * r1
      - (p : ZMod (p ^ 3)) * (11 * (2 * (p : ZMod (p ^ 3)) - 1) ^ 2 + 11 * (2 * (p : ZMod (p ^ 3)) - 1) + 3) * H1
      - (p : ZMod (p ^ 3)) * (2 * (p : ZMod (p ^ 3)) - 1) ^ 2 * H2 + 3 * (p : ZMod (p ^ 3)) * r0
      + 33 * kb1 + 6 * kb2
    all_goals simp [h3, h4, h5, h6]
  have hk := unkill p hp (dvd_pow_self p three_ne_zero) _ key
  simp only [map_mul, map_sub, map_add, map_ofNat] at hk
  rcases mul_eq_zero.1 hk with h | h
  · exact absurd h (three_ne_zero_p p hp h7)
  · simp only [g1p_def]; linear_combination h

theorem g1p_last_of (hp : p.Prime) (h7 : 7 ≤ p) (hC : (p : ℤ) ^ 2 ∣ (Classical.choose OMA.SisterRank1.bb_ex) (2 * p - 1) - 3 * (Classical.choose OMA.SisterRank1.bb_ex) (p - 1)) :
    (Classical.choose g1p_ex) p (p - 1) = 0 := by
  have := Fact.mk hp
  obtain ⟨h3, h4, h5, h6⟩ := P_pows p hp
  have hb1 : (Classical.choose bq_ex) p 1 = 3 := by simp [bq_def, bb_one]
  have hb0 : (Classical.choose bq_ex) p 0 = 1 := by simp [bq_def, bb_zero]
  have H1 := b_law3 p 1 (p - 1) hp (by omega) (by omega)
  rw [show p * 1 + (p - 1) = 2 * p - 1 by omega, hb1, Nat.cast_one, mul_one, Nat.sub_self, hb0] at H1
  obtain ⟨z, hz⟩ := hC
  have hz' := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) hz
  push_cast at hz'
  have hC' : (p : ZMod (p ^ 3)) * ((Classical.choose bq_ex) p (2 * p - 1) - 3 * (Classical.choose bq_ex) p (p - 1)) = 0 := by
    simp only [bq_def]
    linear_combination (p : ZMod (p ^ 3)) * hz' + (z : ZMod (p ^ 3)) * h3
  have key : (p : ZMod (p ^ 3)) ^ 2 * (3 * (Classical.choose G1_ex) p (p - 1)) = 0 := by
    linear_combination (norm := ring_nf) -(p : ZMod (p ^ 3)) * H1 + hC'
    all_goals simp [h3, h4, h5, h6]
  have hk := unkill p hp (dvd_pow_self p three_ne_zero) _ key
  simp only [map_mul, map_ofNat] at hk
  rcases mul_eq_zero.1 hk with h | h
  · exact absurd h (three_ne_zero_p p hp h7)
  · rw [g1p_def]; exact h

theorem g1p_refl (hp : p.Prime) (h7 : 7 ≤ p) (hlast : (Classical.choose g1p_ex) p (p - 1) = 0) (a : ℕ) (ha : a < p) :
    (Classical.choose g1p_ex) p (p - 1 - a) = -((-1) ^ a * (Classical.choose g1p_ex) p a) := by
  have htop := g1p_top p hp h7
  rw [hlast, mul_zero, zero_add] at htop
  have hw := homog (R := ZMod p) p (unit_small_p p hp)
    (fun a => (Classical.choose g1p_ex) p a + (-1 : ZMod p) ^ a * (Classical.choose g1p_ex) p (p - 1 - a))
    (by simp only [pow_zero, one_mul, Nat.sub_zero, hlast, g1p_zero, add_zero])
    (by
      intro _
      simp only [pow_one, show p - 1 - 1 = p - 2 by omega, htop, g1p_one]
      ring)
    (by
      intro s hs
      have E1 := g1p_rec p hp s hs
      have E2 := g1p_rec p hp (p - 3 - s) (by omega)
      rw [cast_sub_nat' p hp s hs] at E2
      rw [show p - 3 - s + 2 = p - 1 - s by omega, show p - 3 - s + 1 = p - 1 - (s + 1) by omega,
        show p - 3 - s = p - 1 - (s + 2) by omega] at E2
      have R0 := refl_b p hp (by omega) s (by omega)
      have R1 := refl_b p hp (by omega) (s + 1) (by omega)
      have R2 := refl_b p hp (by omega) (s + 2) (by omega)
      have hσ := neg_one_sq_pow p s
      linear_combination E1 - (-1 : ZMod p) ^ s * E2
        - (-1 : ZMod p) ^ s * (2 * ((s : ZMod p) + 1) * R0 - (22 * ((s : ZMod p) + 1) + 11) * R1
          - 2 * ((s : ZMod p) + 2) * R2)
        - (2 * ((s : ZMod p) + 1) * (Classical.choose bp_ex) p s + (22 * ((s : ZMod p) + 1) + 11) * (Classical.choose bp_ex) p (s + 1)
          - 2 * ((s : ZMod p) + 2) * (Classical.choose bp_ex) p (s + 2)) * hσ)
    a ha
  linear_combination (-1 : ZMod p) ^ a * hw - (Classical.choose g1p_ex) p (p - 1 - a) * neg_one_sq_pow p a

theorem beta_modp_of (hp : p.Prime) (h7 : 7 ≤ p) (hC : (p : ℤ) ^ 2 ∣ (Classical.choose OMA.SisterRank1.bb_ex) (2 * p - 1) - 3 * (Classical.choose OMA.SisterRank1.bb_ex) (p - 1)) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p)) = 0 := by
  have := Fact.mk hp
  have hlast := g1p_last_of p hp h7 hC
  rw [cst_def, map_sum]
  simp only [map_mul, cast_bq]
  simp only [← g1p_def]
  have e1 : ∑ t ∈ range p, (Classical.choose g1p_ex) p t * (Classical.choose bp_ex) p (p - 1 - t) = ∑ t ∈ range p, (-1 : ZMod p) ^ t * ((Classical.choose g1p_ex) p t * (Classical.choose bp_ex) p t) :=
    sum_congr rfl (fun t ht => by rw [refl_b p hp (by omega) t (mem_range.1 ht)]; ring)
  have e2 : ∑ t ∈ range p, (Classical.choose g1p_ex) p t * (Classical.choose bp_ex) p (p - 1 - t) = -∑ t ∈ range p, (-1 : ZMod p) ^ t * ((Classical.choose g1p_ex) p t * (Classical.choose bp_ex) p t) := by
    rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl (fun t ht => ?_)
    have ht' := mem_range.1 ht
    rw [show p - 1 - (p - 1 - t) = t by omega, g1p_refl p hp h7 hlast t ht']
    ring
  have h2 : (2 : ZMod p) * ∑ t ∈ range p, (-1 : ZMod p) ^ t * ((Classical.choose g1p_ex) p t * (Classical.choose bp_ex) p t) = 0 := by
    linear_combination e2 - e1
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (two_ne_zero_p p hp h7)
  · rw [e1, h]

theorem beta_piece_of (hp : p.Prime) (h7 : 7 ≤ p) (hC : (p : ℤ) ^ 2 ∣ (Classical.choose OMA.SisterRank1.bb_ex) (2 * p - 1) - 3 * (Classical.choose OMA.SisterRank1.bb_ex) (p - 1)) :
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) = 0 := by
  have := OMA.SisterKappa.kill1 p 3 hp (by norm_num) (dvd_pow_self p three_ne_zero) _ (beta_modp_of p hp h7 hC)
  simpa using this

theorem beta_piece (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) p ((Classical.choose G1_ex) p) ((Classical.choose bq_ex) p) = 0 :=
  beta_piece_of p hp h7 (coster_hC p hp h7)

theorem level3_of_I_bd [Fact p.Prime] (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, PowerSeries.coeff i (T q) = (q : ℚ) * ((OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (OMA.S_oeis_a362726.A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, PowerSeries.coeff i D = if p ∣ i then (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ) -
      (OMA.S_oeis_a362726.A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ))
    (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p)
    (hbY : (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) = 0)
    (hbV : (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) = 0)
    (hd : ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) ∧
      (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
        ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧
      (Classical.choose h2c_ex) p * ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3))) +
        20 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
        10 * (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) = 0)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - PowerSeries.coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) =
        (p : ℚ) ^ 9 * u / v :=
  level3_of_I_pieces p hp7 T hT D hD hI (beta_piece p (Fact.out) hp7) hbY hbV hd j hj
end BetaA
end OMA.SisterS2Lemmas

namespace OMA.SisterS2Lemmas
open Finset OMA.SisterRank1
theorem inv_perm_p {p : ℕ} (hp : p.Prime) {R : Type*} [AddCommMonoid R] (f : ZMod p → R) :
    ∑ k ∈ Ico 1 p, f ((k : ZMod p)⁻¹) = ∑ k ∈ Ico 1 p, f (k : ZMod p) := by
  have := Fact.mk hp
  have hne : ∀ k ∈ Ico 1 p, (k : ZMod p) ≠ 0 := by
    intro k hk h
    rw [mem_Ico] at hk
    rw [ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h
  apply sum_nbij' (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val) (fun k : ℕ => (((k : ℕ) : ZMod p)⁻¹).val)
  · intro k hk
    have h0 := hne k hk
    rw [mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact inv_ne_zero h0
  · intro k hk
    have h0 := hne k hk
    rw [mem_Ico]
    refine ⟨?_, ZMod.val_lt _⟩
    rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact inv_ne_zero h0
  · intro k hk
    rw [mem_Ico] at hk
    rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
  · intro k hk
    rw [mem_Ico] at hk
    rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_cast_of_lt hk.2]
  · intro k hk
    rw [ZMod.natCast_zmod_val]
theorem sum_inv_pow4_p {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 = 0 := by
  have := Fact.mk hp
  rw [inv_perm_p hp (fun x => x ^ 4)]
  have h30 : ∀ n : ℕ, 30 * ∑ i ∈ range n, ((i : ℕ) : ZMod p) ^ 4 =
      (n : ZMod p) * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have h := h30 p
  rw [sum_range_eq_add_Ico _ hp.pos, ZMod.natCast_self] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    zero_mul] at h
  have h30ne : (30 : ZMod p) ≠ 0 := by
    intro h'
    have h'' : ((30 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
    rw [ZMod.natCast_eq_zero_iff] at h''
    have := Nat.le_of_dvd (by norm_num) h''
    interval_cases p <;> first | (norm_num at h''; done) | (norm_num at hp; done)
  exact (mul_eq_zero.1 h).resolve_left h30ne

theorem pair_alg {F : Type*} [Field F] (s σ j b0 b1 Y0 Y1 Yl c1 cr z1 zr : F) (hs : s ≠ 0)
    (hσ : σ ^ 2 = 1) (hj : 5 * j = 1)
    (hc1 : 5 * c1 = b1 + 2 * b0) (hcr : 5 * cr = σ * b0 + 2 * (-σ * b1))
    (hz1 : z1 = j * (Y1 + 2 * Y0)) (hzr : zr = j * (σ * (Yl * b0 - Y0) + 2 * (-σ * (Yl * b1 - Y1))))
    (hcas : s ^ 2 * (b0 * Y1 - b1 * Y0) = σ) :
    (s⁻¹ * z1) * ((-s)⁻¹ * cr) + ((-s)⁻¹ * zr) * (s⁻¹ * c1) =
      Yl * ((s⁻¹ * c1) * ((-s)⁻¹ * cr)) - j * (s⁻¹) ^ 4 := by
  have hi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have ec1 : c1 = j * (b1 + 2 * b0) := by linear_combination j * hc1 - c1 * hj
  have ecr : cr = j * (σ * b0 + 2 * (-σ * b1)) := by linear_combination j * hcr - cr * hj
  subst hz1 hzr ec1 ecr
  rw [inv_neg]
  linear_combination (-(s⁻¹) ^ 2 * j * σ * (b0 * Y1 - b1 * Y0)) * hj +
    (j * (s⁻¹) ^ 2 * σ * (b0 * Y1 - b1 * Y0) * (s * s⁻¹ + 1)) * hi - (j * (s⁻¹) ^ 4 * σ) * hcas -
    (j * (s⁻¹) ^ 4) * hσ
section YPiece
variable (p : ℕ)
theorem yp_ex : ∃ F0 : ∀ (p : ℕ) (a : ℕ), ZMod p, ∀ (p : ℕ) (a : ℕ), F0 p a = ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose Y_ex) p a) :=
  ⟨_, fun _ _ => rfl⟩

theorem yp_def : ∀ (p : ℕ) (a : ℕ), Classical.choose yp_ex p a = ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose Y_ex) p a) :=
  Classical.choose_spec yp_ex

theorem cp_ex : ∃ F0 : ∀ (p : ℕ) (a : ℕ), ZMod p, ∀ (p : ℕ) (a : ℕ), F0 p a = ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose cq_ex) p a) :=
  ⟨_, fun _ _ => rfl⟩

theorem cp_def : ∀ (p : ℕ) (a : ℕ), Classical.choose cp_ex p a = ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose cq_ex) p a) :=
  Classical.choose_spec cp_ex

theorem yp_rec (hp : p.Prime) (s : ℕ) (hs : s + 2 < p) :
    ((s : ZMod p) + 2) ^ 2 * (Classical.choose yp_ex) p (s + 2) =
      (11 * ((s : ZMod p) + 1) ^ 2 + 11 * ((s : ZMod p) + 1) + 3) * (Classical.choose yp_ex) p (s + 1) +
        ((s : ZMod p) + 1) ^ 2 * (Classical.choose yp_ex) p s := by
  have e := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) (Y_rec p s hp hs)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one] at e
  simp only [yp_def]
  linear_combination e
theorem yp_zero : (Classical.choose yp_ex) p 0 = 0 := by rw [yp_def, Y_z]; simp
theorem yp_one : (Classical.choose yp_ex) p 1 = 1 := by rw [yp_def, Y_o]; simp
theorem five_p (n : ℕ) : 5 * (Classical.choose cp_ex) p (n + 1) = (Classical.choose bp_ex) p (n + 1) + 2 * (Classical.choose bp_ex) p n := by
  have e := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) (five_q p n)
  simp only [map_add, map_mul, map_ofNat, cast_bq] at e
  simp only [cp_def]
  exact e

theorem cas (hp : p.Prime) : ∀ n, n + 1 < p →
    ((n : ZMod p) + 1) ^ 2 * ((Classical.choose bp_ex) p n * (Classical.choose yp_ex) p (n + 1) - (Classical.choose bp_ex) p (n + 1) * (Classical.choose yp_ex) p n) = (-1) ^ n
  | 0, _ => by rw [yp_zero, yp_one, bp_zero, bp_one]; simp
  | n + 1, hn => by
    have ih := cas hp n (by omega)
    have E1 := bp_rec p n
    have E2 := yp_rec p hp n hn
    rw [show n + 1 + 1 = n + 2 from rfl]
    push_cast
    rw [pow_succ]
    linear_combination (Classical.choose bp_ex) p (n + 1) * E2 - (Classical.choose yp_ex) p (n + 1) * E1 - ih
theorem y_top (hp : p.Prime) (h7 : 7 ≤ p) : 3 * (Classical.choose yp_ex) p (p - 1) + (Classical.choose yp_ex) p (p - 2) = 1 := by
  have h := cas p hp (p - 2) (by omega)
  rw [show p - 2 + 1 = p - 1 by omega, cast_sub_nat p 2 (by omega), bp_pm1 p hp, bp_pm2 p hp (by omega)] at h
  have hodd : Odd (p - 2) := by
    rcases hp.eq_two_or_odd' with h2 | ho
    · omega
    · obtain ⟨k, hk⟩ := ho
      exact ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow] at h
  push_cast at h
  linear_combination -h
theorem y_refl (hp : p.Prime) (h7 : 7 ≤ p) (a : ℕ) (ha : a < p) :
    (Classical.choose yp_ex) p (p - 1 - a) = (-1) ^ a * ((Classical.choose yp_ex) p (p - 1) * (Classical.choose bp_ex) p a - (Classical.choose yp_ex) p a) := by
  have htop := y_top p hp h7
  have hw := homog (R := ZMod p) p (unit_small_p p hp)
    (fun a => (-1 : ZMod p) ^ a * (Classical.choose yp_ex) p (p - 1 - a) - ((Classical.choose yp_ex) p (p - 1) * (Classical.choose bp_ex) p a - (Classical.choose yp_ex) p a))
    (by simp only [pow_zero, one_mul, Nat.sub_zero, bp_zero, yp_zero]; ring)
    (by
      intro _
      simp only [pow_one, show p - 1 - 1 = p - 2 by omega, bp_one, yp_one]
      linear_combination -htop)
    (by
      intro s hs
      have E := bp_rec p s
      have F := yp_rec p hp s hs
      have F' := yp_rec p hp (p - 3 - s) (by omega)
      rw [cast_sub_nat' p hp s hs] at F'
      rw [show p - 3 - s + 2 = p - 1 - s by omega, show p - 3 - s + 1 = p - 1 - (s + 1) by omega,
        show p - 3 - s = p - 1 - (s + 2) by omega] at F'
      linear_combination (-(-1 : ZMod p) ^ s) * F' - (Classical.choose yp_ex) p (p - 1) * E + F)
    a ha
  linear_combination (-1 : ZMod p) ^ a * hw - (Classical.choose yp_ex) p (p - 1 - a) * neg_one_sq_pow p a
theorem nd_small {s : ℕ} (hs1 : 1 ≤ s) (hs : s < p) : ¬ p ∣ s := fun h => by
  have := Nat.le_of_dvd (by omega) h; omega
theorem cast_inv_p (hp : p.Prime) (k : ℕ) (hk : ¬ p ∣ k) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) (((k : ℕ) : ZMod (p ^ 3))⁻¹) = ((k : ℕ) : ZMod p)⁻¹ :=
  OMA.A357506Steps.CosterSPA.cast_inv _ k (OMA.A357506Steps.CosterSPA.coprime_of_not_dvd hp hk 3)
theorem cast_inv5 (hp : p.Prime) (h7 : 7 ≤ p) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((5 : ZMod (p ^ 3))⁻¹) = (5 : ZMod p)⁻¹ := by
  have := cast_inv_p p hp 5 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this
theorem cast_lu (hp : p.Prime) (s : ℕ) (hs1 : 1 ≤ s) (hs : s < p) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose lu_ex) p s) = ((s : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p s := by
  rw [lu_def, map_mul, cast_inv_p p hp s (nd_small p hs1 hs), cp_def]
theorem cast_ly (hp : p.Prime) (h7 : 7 ≤ p) (s : ℕ) (hs1 : 1 ≤ s) (hs : s < p) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose ly_ex) p s) =
      ((s : ℕ) : ZMod p)⁻¹ * (5⁻¹ * ((Classical.choose yp_ex) p s + 2 * (Classical.choose yp_ex) p (s - 1))) := by
  rw [ly_def, map_mul, cast_inv_p p hp s (nd_small p hs1 hs), Z_def, map_mul, cast_inv5 p hp h7, map_add, map_mul,
    map_ofNat, yp_def, yp_def]

theorem yT_ex : ∃ F0 : ∀ (p : ℕ) (t : ℕ), ZMod p, ∀ (p : ℕ) (t : ℕ), F0 p t = (((t + 1 : ℕ) : ZMod p)⁻¹ * (5⁻¹ * ((Classical.choose yp_ex) p (t + 1) + 2 * (Classical.choose yp_ex) p t))) * (((p - 1 - t : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p (p - 1 - t)) :=
  ⟨_, fun _ _ => rfl⟩

theorem yT_def : ∀ (p : ℕ) (t : ℕ), Classical.choose yT_ex p t = (((t + 1 : ℕ) : ZMod p)⁻¹ * (5⁻¹ * ((Classical.choose yp_ex) p (t + 1) + 2 * (Classical.choose yp_ex) p t))) * (((p - 1 - t : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p (p - 1 - t)) :=
  Classical.choose_spec yT_ex

theorem uT_ex : ∃ F0 : ∀ (p : ℕ) (t : ℕ), ZMod p, ∀ (p : ℕ) (t : ℕ), F0 p t = (((t + 1 : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p (t + 1)) * (((p - 1 - t : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p (p - 1 - t)) :=
  ⟨_, fun _ _ => rfl⟩

theorem uT_def : ∀ (p : ℕ) (t : ℕ), Classical.choose uT_ex p t = (((t + 1 : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p (t + 1)) * (((p - 1 - t : ℕ) : ZMod p)⁻¹ * (Classical.choose cp_ex) p (p - 1 - t)) :=
  Classical.choose_spec uT_ex

theorem ysum_cast (hp : p.Prime) (h7 : 7 ≤ p) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p)) =
      ∑ t ∈ range (p - 1), (Classical.choose yT_ex) p t := by
  rw [cst_def, map_sum]
  refine sum_congr rfl (fun t ht => ?_)
  have ht' := mem_range.1 ht
  rw [map_mul, ly'_def, lu'_def, show p - 1 - 1 - t + 1 = p - 1 - t by omega, cast_ly p hp h7 (t + 1) (by omega) (by omega),
    cast_lu p hp (p - 1 - t) (by omega) (by omega), show t + 1 - 1 = t by omega, yT_def]
theorem u0_cast (hp : p.Prime) :
    ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p) ((Classical.choose cst_ex) (p - 1) ((Classical.choose lu'_ex) p) ((Classical.choose lu'_ex) p)) =
      ∑ t ∈ range (p - 1), (Classical.choose uT_ex) p t := by
  rw [cst_def, map_sum]
  refine sum_congr rfl (fun t ht => ?_)
  have ht' := mem_range.1 ht
  rw [map_mul, lu'_def, lu'_def, show p - 1 - 1 - t + 1 = p - 1 - t by omega, cast_lu p hp (t + 1) (by omega) (by omega),
    cast_lu p hp (p - 1 - t) (by omega) (by omega), uT_def]
theorem pair_t (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) (ht : t < p - 1) :
    (Classical.choose yT_ex) p t + (Classical.choose yT_ex) p (p - 1 - 1 - t) = (Classical.choose yp_ex) p (p - 1) * (Classical.choose uT_ex) p t - 5⁻¹ * (((t + 1 : ℕ) : ZMod p)⁻¹) ^ 4 := by
  have := Fact.mk hp
  rw [yT_def, yT_def, uT_def, show p - 1 - 1 - t + 1 = p - 1 - t by omega, show p - 1 - (p - 1 - 1 - t) = t + 1 by omega,
    show p - 1 - 1 - t = p - 1 - (t + 1) by omega]
  have hc : ((p - 1 - t : ℕ) : ZMod p) = -((t + 1 : ℕ) : ZMod p) := by
    rw [show p - 1 - t = p - (t + 1) by omega]; exact cast_sub_nat p (t + 1) (by omega)
  rw [hc]
  have hs : ((t + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact nd_small p (by omega) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have e := five_p p (p - 1 - (t + 1))
  rw [show p - 1 - (t + 1) + 1 = p - 1 - t by omega] at e
  have R0 := refl_b p hp (by omega) t (by omega)
  have R1 := refl_b p hp (by omega) (t + 1) (by omega)
  have Q0 := y_refl p hp h7 t (by omega)
  have Q1 := y_refl p hp h7 (t + 1) (by omega)
  have hcas := cas p hp t (by omega)
  have key := pair_alg ((t + 1 : ℕ) : ZMod p) ((-1 : ZMod p) ^ t) (5⁻¹) ((Classical.choose bp_ex) p t) ((Classical.choose bp_ex) p (t + 1)) ((Classical.choose yp_ex) p t)
    ((Classical.choose yp_ex) p (t + 1)) ((Classical.choose yp_ex) p (p - 1)) ((Classical.choose cp_ex) p (t + 1)) ((Classical.choose cp_ex) p (p - 1 - t)) (5⁻¹ * ((Classical.choose yp_ex) p (t + 1) + 2 * (Classical.choose yp_ex) p t))
    (5⁻¹ * ((Classical.choose yp_ex) p (p - 1 - t) + 2 * (Classical.choose yp_ex) p (p - 1 - (t + 1)))) hs (neg_one_sq_pow p t) (mul_inv_cancel₀ h5)
    (five_p p t) (by rw [pow_succ] at R1; linear_combination e + R0 + 2 * R1) rfl
    (by rw [Q0, Q1]; ring) (by push_cast; exact hcas)
  linear_combination key
theorem ysum_modp (hp : p.Prime) (h7 : 7 ≤ p) (hU : ∑ t ∈ range (p - 1), (Classical.choose uT_ex) p t = 0) :
    ∑ t ∈ range (p - 1), (Classical.choose yT_ex) p t = 0 := by
  have := Fact.mk hp
  have e1 : ∑ t ∈ range (p - 1), (Classical.choose yT_ex) p (p - 1 - 1 - t) = ∑ t ∈ range (p - 1), (Classical.choose yT_ex) p t :=
    sum_range_reflect ((Classical.choose yT_ex) p) (p - 1)
  have e2 : ∑ t ∈ range (p - 1), ((Classical.choose yT_ex) p t + (Classical.choose yT_ex) p (p - 1 - 1 - t)) =
      ∑ t ∈ range (p - 1), ((Classical.choose yp_ex) p (p - 1) * (Classical.choose uT_ex) p t - 5⁻¹ * (((t + 1 : ℕ) : ZMod p)⁻¹) ^ 4) :=
    sum_congr rfl (fun t ht => pair_t p hp h7 t (mem_range.1 ht))
  have e4 : ∑ t ∈ range (p - 1), (((t + 1 : ℕ) : ZMod p)⁻¹) ^ 4 = 0 := by
    have h := sum_inv_pow4_p hp h7
    rw [sum_Ico_eq_sum_range] at h
    rw [← h]
    refine sum_congr rfl (fun t _ => ?_)
    rw [add_comm 1 t]
  rw [sum_add_distrib, e1, sum_sub_distrib, ← mul_sum, ← mul_sum, hU, e4] at e2
  have h2 : (2 : ZMod p) * ∑ t ∈ range (p - 1), (Classical.choose yT_ex) p t = 0 := by linear_combination e2
  exact (mul_eq_zero.1 h2).resolve_left (two_ne_zero_p p hp h7)
theorem u0_modp_of_I (hp : p.Prime) (h7 : 7 ≤ p) (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p) :
    ∑ t ∈ range (p - 1), (Classical.choose uT_ex) p t = 0 := by
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := h2c_P p hp h7
  have e := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) hI
  rw [hx, Ac_def] at e
  simp only [map_mul, map_add, map_sub, map_pow, map_natCast, map_ofNat, ZMod.natCast_self] at e
  rw [u0_cast p hp] at e
  have e' : (10 : ZMod p) * ∑ t ∈ range (p - 1), (Classical.choose uT_ex) p t = 0 := by linear_combination e
  have h10 : (10 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((10 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff, show (10 : ℕ) = 2 * 5 from rfl] at h'
    rcases (Nat.Prime.dvd_mul hp).1 h' with h2 | h2 <;>
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  exact (mul_eq_zero.1 e').resolve_left h10

theorem hbY_of_I (hp : p.Prime) (h7 : 7 ≤ p) (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p) :
    (p : ZMod (p ^ 3)) ^ 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose ly'_ex) p) ((Classical.choose lu'_ex) p) = 0 := by
  have h := ysum_modp p hp h7 (u0_modp_of_I p hp h7 hI)
  rw [← ysum_cast p hp h7] at h
  have := OMA.SisterKappa.kill1 p 3 hp (by norm_num) (dvd_pow_self p three_ne_zero) _ h
  simpa using this

theorem level3_of_I_Vd [Fact p.Prime] (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, PowerSeries.coeff i (T q) = (q : ℚ) * ((OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ)) -
      if q ∣ i then (OMA.S_oeis_a362726.A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ)
    (hD : ∀ i, PowerSeries.coeff i D = if p ∣ i then (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ) -
      (OMA.S_oeis_a362726.A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (OMA.S_oeis_a362726.A208675 i : ℚ) / (i : ℚ))
    (hI : 10 * (Classical.choose Ac_ex) p = (Classical.choose h2c_ex) p)
    (hbV : (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lv'_ex) p) ((Classical.choose lv'_ex) p) - 2 * (Classical.choose cst_ex) (p - 1) ((Classical.choose lw'_ex) p) ((Classical.choose lu'_ex) p)) = 0)
    (hd : ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) ∧
      (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
        ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧
      (Classical.choose h2c_ex) p * ((Classical.choose cst_ex) p ((Classical.choose bq_ex) p) ((Classical.choose bq_ex) p) - (p : ZMod (p ^ 3))) +
        20 * (p : ZMod (p ^ 3)) * (Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lu'_ex) p) -
        10 * (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose cst_ex) (p - 1) ((Classical.choose lam'_ex) p κ) ((Classical.choose lv'_ex) p) + (Classical.choose cst_ex) (p - 1) ((Classical.choose mu'_ex) p μ) ((Classical.choose lu'_ex) p)) = 0)
    (j : ℕ) (hj : 0 < j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p ^ 3 * j) (T (p ^ 3) ^ 2) - PowerSeries.coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) =
        (p : ℚ) ^ 9 * u / v :=
  level3_of_I_bd p hp7 T hT D hD hI (hbY_of_I p (Fact.out) hp7 hI) hbV hd j hj
end YPiece
end OMA.SisterS2Lemmas

namespace OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1

open OMA.S_oeis_a362726

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 g2 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 → g2 0 = 0 → g2 1 = -2 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (∀ s : ℕ, g2 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g2 (s + 1) + (22 * (q s + 1) + 11) * g1 (s + 1) + 11 * b (s + 1) + (q s + 1) ^ 2 * g2 s + 2 * (q s + 1) * g1 s + b s - 2 * (q s + 2) * g1 (s + 2) - b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let u : ℕ → ZMod (p ^ 3) := fun s => i s * c s
    let v : ℕ → ZMod (p ^ 3) := fun s => i s * (h g1 s - i s * c s)
    let w : ℕ → ZMod (p ^ 3) := fun s => i s * (h g2 s - i s * h g1 s + i s ^ 2 * c s)
    let S : (ℕ → ZMod (p ^ 3)) → (ℕ → ZMod (p ^ 3)) → ZMod (p ^ 3) := fun f g => ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t)
    10 * (S u u - p * S v u + p ^ 2 * S w u) = ∑ k ∈ Finset.Ico 1 p, i k ^ 2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 g2 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 → g2 0 = 0 → g2 1 = -2 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (∀ s : ℕ, g2 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g2 (s + 1) + (22 * (q s + 1) + 11) * g1 (s + 1) + 11 * b (s + 1) + (q s + 1) ^ 2 * g2 s + 2 * (q s + 1) * g1 s + b s - 2 * (q s + 2) * g1 (s + 2) - b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let u : ℕ → ZMod (p ^ 3) := fun s => i s * c s
    let v : ℕ → ZMod (p ^ 3) := fun s => i s * (h g1 s - i s * c s)
    let w : ℕ → ZMod (p ^ 3) := fun s => i s * (h g2 s - i s * h g1 s + i s ^ 2 * c s)
    let S : (ℕ → ZMod (p ^ 3)) → (ℕ → ZMod (p ^ 3)) → ZMod (p ^ 3) := fun f g => ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t)
    (p : ZMod (p ^ 3)) ^ 2 * (S v v - 2 * S w u) = 0

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 g2 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 → g2 0 = 0 → g2 1 = -2 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (∀ s : ℕ, g2 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g2 (s + 1) + (22 * (q s + 1) + 11) * g1 (s + 1) + 11 * b (s + 1) + (q s + 1) ^ 2 * g2 s + 2 * (q s + 1) * g1 s + b s - 2 * (q s + 2) * g1 (s + 2) - b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let u : ℕ → ZMod (p ^ 3) := fun s => i s * c s
    let v : ℕ → ZMod (p ^ 3) := fun s => i s * (h g1 s - i s * c s)
    let w : ℕ → ZMod (p ^ 3) := fun s => i s * (h g2 s - i s * h g1 s + i s ^ 2 * c s)
    let S : (ℕ → ZMod (p ^ 3)) → (ℕ → ZMod (p ^ 3)) → ZMod (p ^ 3) := fun f g => ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t)
    ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (A208675 (p * k) : ℤ) - A208675 k = (p : ℤ) ^ 3 * κ k) ∧
      (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((A208675 (p * (p * m + s)) : ℤ) - A208675 (p * m + s)) -
        ((p : ℤ) * m + s) * B m * (((A208675 (p * s) : ℤ) - A208675 s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧
      (∑ k ∈ Finset.Ico 1 p, i k ^ 2) * (∑ t ∈ Finset.range p, b t * b (p - 1 - t) - p) +
        20 * p * S (fun s => κ s * i s) u - 10 * p ^ 2 * (S (fun s => κ s * i s) v + S (fun s => (μ s : ZMod (p ^ 3))) u) = 0

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 4 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
        if p ^ r ∣ i then (A208675 (i / p ^ r) : ℚ) / ((i / p ^ r : ℕ) : ℚ) else 0) ^ 2) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
        if p ^ (r - 1) ∣ i then (A208675 (i / p ^ (r - 1)) : ℚ) / ((i / p ^ (r - 1) : ℕ) : ℚ) else 0) ^ 2) =
      (p : ℚ) ^ (3 * r) * u / v

theorem cst_sh (p : ℕ) (f g : ℕ → ZMod (p ^ 3)) :
    (Classical.choose OMA.SisterS2Lemmas.cst_ex) (p - 1) (fun t => f (t + 1)) (fun t => g (t + 1)) =
      ∑ t ∈ Finset.range (p - 1), f (t + 1) * g (p - 1 - t) := by
  simp only [OMA.SisterS2Lemmas.cst_def]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have := Finset.mem_range.1 ht
  rw [show p - 1 - 1 - t + 1 = p - 1 - t by omega]

theorem bI (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (h1 : H1) :
    10 * (Classical.choose OMA.SisterS2Lemmas.Ac_ex) p = (Classical.choose OMA.SisterS2Lemmas.h2c_ex) p := by
  unfold H1 at h1
  have e := h1 p hp hp7 ((Classical.choose OMA.SisterS2Lemmas.G1_ex) p) ((Classical.choose OMA.SisterS2Lemmas.G2_ex) p)
    (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p) (OMA.SisterS2Lemmas.G2_z p) (OMA.SisterS2Lemmas.G2_o p)
    (fun s => by rw [OMA.SisterS2Lemmas.G1_ss]; simp only [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def])
    (fun s => by rw [OMA.SisterS2Lemmas.G2_ss]; simp only [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def])
  dsimp only at e
  rw [OMA.SisterS2Lemmas.Ac_def, OMA.SisterS2Lemmas.h2c_def, funext (OMA.SisterS2Lemmas.lu'_def p), funext (OMA.SisterS2Lemmas.lv'_def p), funext (OMA.SisterS2Lemmas.lw'_def p),
    cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p),
    cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lv_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p),
    cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lw_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p)]
  simp only [OMA.SisterS2Lemmas.lu_def, OMA.SisterS2Lemmas.lv_def, OMA.SisterS2Lemmas.lw_def, OMA.SisterS2Lemmas.Hd1_def, OMA.SisterS2Lemmas.Hd2_def, OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A]
  exact e

theorem bV (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (h2 : H2) :
    (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose OMA.SisterS2Lemmas.cst_ex) (p - 1) ((Classical.choose OMA.SisterS2Lemmas.lv'_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lv'_ex) p) -
      2 * (Classical.choose OMA.SisterS2Lemmas.cst_ex) (p - 1) ((Classical.choose OMA.SisterS2Lemmas.lw'_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lu'_ex) p)) = 0 := by
  unfold H2 at h2
  have e := h2 p hp hp7 ((Classical.choose OMA.SisterS2Lemmas.G1_ex) p) ((Classical.choose OMA.SisterS2Lemmas.G2_ex) p)
    (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p) (OMA.SisterS2Lemmas.G2_z p) (OMA.SisterS2Lemmas.G2_o p)
    (fun s => by rw [OMA.SisterS2Lemmas.G1_ss]; simp only [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def])
    (fun s => by rw [OMA.SisterS2Lemmas.G2_ss]; simp only [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def])
  dsimp only at e
  rw [funext (OMA.SisterS2Lemmas.lu'_def p), funext (OMA.SisterS2Lemmas.lv'_def p), funext (OMA.SisterS2Lemmas.lw'_def p),
    cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lv_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lv_ex) p),
    cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lw_ex) p) ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p)]
  simp only [OMA.SisterS2Lemmas.lu_def, OMA.SisterS2Lemmas.lv_def, OMA.SisterS2Lemmas.lw_def, OMA.SisterS2Lemmas.Hd1_def, OMA.SisterS2Lemmas.Hd2_def, OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A]
  exact e

theorem bD (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (h3 : H3) :
    ∃ κ μ : ℕ → ℤ, (∀ k, ¬ p ∣ k → (Classical.choose OMA.SisterRank1.cc_ex) (p * k) - (Classical.choose OMA.SisterRank1.cc_ex) k = (p : ℤ) ^ 3 * κ k) ∧
      (∀ s, 1 ≤ s → s < p → ∀ m : ℕ, (p : ℤ) ^ 5 ∣ (s : ℤ) * ((Classical.choose OMA.SisterRank1.cc_ex) (p * (p * m + s)) - (Classical.choose OMA.SisterRank1.cc_ex) (p * m + s)) -
        ((p : ℤ) * m + s) * (Classical.choose OMA.SisterRank1.bb_ex) m * (((Classical.choose OMA.SisterRank1.cc_ex) (p * s) - (Classical.choose OMA.SisterRank1.cc_ex) s) + (p : ℤ) ^ 4 * m * s * μ s)) ∧
      (Classical.choose OMA.SisterS2Lemmas.h2c_ex) p * ((Classical.choose OMA.SisterS2Lemmas.cst_ex) p ((Classical.choose OMA.SisterS2Lemmas.bq_ex) p) ((Classical.choose OMA.SisterS2Lemmas.bq_ex) p) - (p : ZMod (p ^ 3))) +
        20 * (p : ZMod (p ^ 3)) * (Classical.choose OMA.SisterS2Lemmas.cst_ex) (p - 1) ((Classical.choose OMA.SisterS2Lemmas.lam'_ex) p κ) ((Classical.choose OMA.SisterS2Lemmas.lu'_ex) p) -
        10 * (p : ZMod (p ^ 3)) ^ 2 * ((Classical.choose OMA.SisterS2Lemmas.cst_ex) (p - 1) ((Classical.choose OMA.SisterS2Lemmas.lam'_ex) p κ) ((Classical.choose OMA.SisterS2Lemmas.lv'_ex) p) + (Classical.choose OMA.SisterS2Lemmas.cst_ex) (p - 1) ((Classical.choose OMA.SisterS2Lemmas.mu'_ex) p μ) ((Classical.choose OMA.SisterS2Lemmas.lu'_ex) p)) = 0 := by
  unfold H3 at h3
  have e := h3 p hp hp7 ((Classical.choose OMA.SisterS2Lemmas.G1_ex) p) ((Classical.choose OMA.SisterS2Lemmas.G2_ex) p)
    (OMA.SisterS2Lemmas.G1_z p) (OMA.SisterS2Lemmas.G1_o p) (OMA.SisterS2Lemmas.G2_z p) (OMA.SisterS2Lemmas.G2_o p)
    (fun s => by rw [OMA.SisterS2Lemmas.G1_ss]; simp only [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def])
    (fun s => by rw [OMA.SisterS2Lemmas.G2_ss]; simp only [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def])
  dsimp only at e
  obtain ⟨κ, μ, d1, d2, d3⟩ := e
  refine ⟨κ, μ, fun k hk => ?_, fun s h1s hs m => ?_, ?_⟩
  · simpa only [OMA.SisterH3d.cc_A] using d1 k hk
  · simpa only [OMA.SisterH3d.cc_A, OMA.SisterRank1.bb_def] using d2 s h1s hs m
  · rw [funext (OMA.SisterS2Lemmas.lam'_def p κ), funext (OMA.SisterS2Lemmas.mu'_def p μ), funext (OMA.SisterS2Lemmas.lu'_def p), funext (OMA.SisterS2Lemmas.lv'_def p),
      cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lamq_ex) p κ) ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p),
      cst_sh p ((Classical.choose OMA.SisterS2Lemmas.lamq_ex) p κ) ((Classical.choose OMA.SisterS2Lemmas.lv_ex) p),
      cst_sh p (fun s => (μ s : ZMod (p ^ 3))) ((Classical.choose OMA.SisterS2Lemmas.lu_ex) p), OMA.SisterS2Lemmas.h2c_def, OMA.SisterS2Lemmas.cst_def]
    simp only [OMA.SisterS2Lemmas.lamq_def, OMA.SisterS2Lemmas.lu_def, OMA.SisterS2Lemmas.lv_def, OMA.SisterS2Lemmas.Hd1_def, OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A,
      OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
    exact d3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1.H2
  intro p hp hp7 r j hr hj
  rcases Nat.lt_or_ge r 4 with h | h
  · obtain rfl : r = 3 := by omega
    have : Fact p.Prime := ⟨hp⟩
    exact OMA.SisterS2Lemmas.level3_of_I_Vd p hp7
      (fun q => PowerSeries.mk fun i : ℕ => (q : ℚ) * ((A208675 i : ℚ) / (i : ℚ)) -
        if q ∣ i then (A208675 (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
      (fun q i => PowerSeries.coeff_mk _ _)
      (PowerSeries.mk fun i : ℕ => if p ∣ i then (A208675 i : ℚ) / (i : ℚ) -
        (A208675 (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (A208675 i : ℚ) / (i : ℚ))
      (fun i => PowerSeries.coeff_mk _ _)
      (bI p hp hp7 h1) (bV p hp hp7 h2) (bD p hp hp7 h3) j hj
  · unfold H4 at h4
    exact h4 p hp hp7 r j h hj

end OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1
