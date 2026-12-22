import OMAStatements.S_oeis_a051694
import Mathlib

/-!
The quadratic character on the five-cycle satisfies a second-order walk
recurrence. On odd rows its binomial sum is twice the Fibonacci number.
Cassini then turns the first-order error of its square into a test for
simple divisibility. Williams' Fibonacci quotient congruence gives the
harmonic interval behind H1 (H. C. Williams, 1991; J. B. Dobson, 2014).
H2 is a nonvanishing problem for ordinary consecutive reciprocals.
-/
namespace OMA.R_oeis_a051694_R2
open Finset OMA.S_oeis_a051694

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  let chi := fun z : ZMod 5 => if z=0 then (0:ℤ) else if z=1 ∨ z=4 then 1 else -1
  let B : ℤ := (∑ j ∈ range (p+1), (p.choose j : ℤ)*chi (2*(j:ZMod 5)-(p:ZMod 5)))
  5 * ((((B^2-4)/(p:ℤ):ℤ):ZMod p)) = 8 * (∑ j ∈ Icc (p/5+1) (2*p/5), (j:ZMod p)⁻¹)

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  (∑ j ∈ Icc (p/5+1) (2*p/5), (j:ZMod p)⁻¹) ≠ 0

lemma cycle (chi : ZMod 5 → ℤ) (hchi : chi = fun z : ZMod 5 => if z=0 then (0:ℤ) else if z=1 ∨ z=4 then 1 else -1) {n : ℕ} (hn : Odd n) :
    (∑ j ∈ range (n+1), (n.choose j : ℤ)*chi (2*(j:ZMod 5)-(n:ZMod 5))) = 2*(Nat.fib n : ℤ) := by
  let V (f : ZMod 5 → ℤ) (z : ZMod 5) := f (z-1)+f (z+1)
  let S (n : ℕ) (z : ZMod 5) : ℤ :=
    ∑ j ∈ range (n+1), (n.choose j : ℤ)*chi (z+2*(j:ZMod 5)-(n:ZMod 5))
  have walk_succ (n : ℕ) (z : ZMod 5) : S (n+1) z = S n (z-1)+S n (z+1) := by
    dsimp only [S]
    let f (i _ : ℕ) : ℤ := chi (z+2*(i:ZMod 5)-((n+1:ℕ):ZMod 5))
    have hs := sum_choose_succ_mul f n
    dsimp only [f] at hs
    rw [hs]
    congr 1 <;> apply sum_congr rfl <;> intro i hi <;> congr 2 <;> push_cast <;> ring
  have chi_quad (z : ZMod 5) : V (V chi) z = chi z - V chi z := by
    subst chi; fin_cases z <;> decide
  have walk_formula (n : ℕ) (z : ZMod 5) :
      S (n+1) z = (-1:ℤ)^n *
        ((Nat.fib (n+1) : ℤ)*V chi z-(Nat.fib n : ℤ)*chi z) := by
    induction n generalizing z with
    | zero => subst chi; fin_cases z <;> decide
    | succ n ih =>
      rw [walk_succ, ih, ih, Nat.fib_add_two, Nat.cast_add, pow_succ]
      have h := chi_quad z
      change V chi (z-1)+V chi (z+1)=chi z-V chi z at h
      dsimp only [V] at *
      linear_combination (-1:ℤ)^n * (Nat.fib (n+1):ℤ)*h
  have eq : S n 0 = 2*(Nat.fib n : ℤ) := by
    obtain ⟨k,hk⟩ := hn
    rw [hk,walk_formula,Even.neg_one_pow (show Even (2*k) from ⟨k,by omega⟩)]
    have h : V chi 0 = 2 := by subst chi; decide
    have h0 : chi 0 = 0 := by subst chi; decide
    rw [h,h0]; ring
  simpa only [S,zero_add] using eq

lemma residue (chi : ZMod 5 → ℤ) (hchi : chi = fun z : ZMod 5 => if z=0 then (0:ℤ) else if z=1 ∨ z=4 then 1 else -1) (p : ℕ) (hp : p.Prime) (hl : 5 < p) :
    (Nat.fib p : ZMod p) = (chi (p:ZMod 5) : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have he := cycle chi hchi (hp.odd_of_ne_two (by omega))
  rw [sum_range_succ,← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp.pos] at he
  have hchi (z : ZMod 5) : chi (-z) = chi z := by subst chi; fin_cases z <;> decide
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_self,
    Nat.cast_zero,mul_zero,zero_add,zero_sub,hchi] at he
  rw [show (2*(p:ZMod 5)-p) = p by ring] at he
  have hd : (p:ℤ) ∣ ∑ j ∈ Ico 1 p, (p.choose j : ℤ)*chi (2*(j:ZMod 5)-p) := by
    apply dvd_sum; intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
    exact dvd_mul_of_dvd_left (by exact_mod_cast hp.dvd_choose_self (by omega) hj2) _
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hc := congrArg (Int.castRingHom (ZMod p)) he
  simp only [map_add,map_mul,Int.coe_castRingHom,Int.cast_ofNat,Int.cast_natCast,hz,
    add_zero] at hc
  have h2 : (2:ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 p)
    intro h
    have hd := this.mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  apply mul_left_cancel₀ h2
  linear_combination -hc
lemma cassini (p : ℕ) (ho : Odd p) :
    (Nat.fib (p+1):ℤ)*Nat.fib (p-1) = (Nat.fib p : ℤ)^2-1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (p:ℤ)
  have hp : 1 ≤ p := by obtain ⟨k,hk⟩ := ho; omega
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub hp] at h
  simp only [Int.fib_natCast,Int.natAbs_natCast,Nat.cast_one,ho.neg_one_pow] at h
  linarith

-- uses note #76207
-- The least-multiple gcd argument is from OriRune’s R1 and hiattco’s desk note.
lemma least_from_simple {p k : ℕ} (hk : 0 < k) (hd : p ∣ Nat.fib k)
    (hs : ¬ p^2 ∣ Nat.fib k) : ∃ a,
    IsLeast (positiveFibonacciMultiples p) a ∧ ¬ p^2 ∣ a := by
  classical
  have ex : ∃ a, a ∈ positiveFibonacciMultiples p :=
    ⟨Nat.fib k, Nat.fib_pos.mpr hk, hd, k, rfl⟩
  let a := Nat.find ex
  have least : IsLeast (positiveFibonacciMultiples p) a :=
    ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩
  obtain ⟨ha, hp, t, ht⟩ := least.1
  have hg : Nat.gcd a (Nat.fib k) ∈ positiveFibonacciMultiples p :=
    ⟨Nat.gcd_pos_of_pos_left _ ha, Nat.dvd_gcd hp hd, Nat.gcd t k,
      by rw [ht, Nat.fib_gcd]⟩
  have eq := le_antisymm (least.2 hg) (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..))
  refine ⟨a,least,fun h => hs (dvd_trans h ?_)⟩
  conv_lhs => rw [eq]
  exact Nat.gcd_dvd_right ..


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051694.main := by
  intro h₁ h₂ p hp
  by_cases hl : 5 < p
  · let : Fact p.Prime := ⟨hp⟩
    let chi := fun z : ZMod 5 => if z=0 then (0:ℤ) else if z=1 ∨ z=4 then 1 else -1
    let B : ℤ := (∑ j ∈ range (p+1), (p.choose j : ℤ)*chi (2*(j:ZMod 5)-(p:ZMod 5)))
    have ho := hp.odd_of_ne_two (by omega)
    have hB : B = 2*(Nat.fib p:ℤ) := cycle chi rfl ho
    have hc := cassini p ho
    have hid : B^2-4 = 4*((Nat.fib (p+1):ℤ)*Nat.fib (p-1)) := by
      rw [hB,hc]; ring
    have htest := h₁ p hp hl
    change 5*((((B^2-4)/(p:ℤ):ℤ):ZMod p)) = 8*_ at htest
    have nonzero : ¬ (p:ℤ)^2 ∣ B^2-4 := by
      intro hd
      rw [pow_two] at hd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_div_of_mul_dvd hd)
      rw [hz,mul_zero] at htest
      have h8 : (8:ZMod p) ≠ 0 := by
        have htwo : (2:ZMod p) ≠ 0 := by
          intro h
          have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          have := Nat.le_of_dvd (by decide : 0 < 2) hd
          omega
        convert pow_ne_zero 3 htwo using 1; norm_num
      exact h₂ p hp hl ((mul_eq_zero.mp htest.symm).resolve_left h8)
    have hp5 : (p:ZMod 5) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
      rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega
    have hsign (z : ZMod 5) (hz : z ≠ 0) : chi z ^ 2 = 1 := by
      simp only [chi, if_neg hz]; split_ifs <;> norm_num
    have hr := residue chi rfl p hp hl
    have hmod : (Nat.fib (p+1):ZMod p)*Nat.fib (p-1)=0 := by
      have h := congrArg (Int.castRingHom (ZMod p)) hc
      simp only [map_mul,map_sub,map_pow,map_one,Int.coe_castRingHom,Int.cast_natCast] at h
      rw [hr] at h
      have hs := congrArg (Int.castRingHom (ZMod p)) (hsign p hp5)
      simp only [map_pow,map_one,Int.coe_castRingHom] at hs
      linear_combination h + hs
    have hn : ¬ p^2 ∣ Nat.fib (p+1)*Nat.fib (p-1) := by
      intro h
      have hd : (p:ℤ)^2 ∣ (Nat.fib (p+1):ℤ)*Nat.fib (p-1) := by exact_mod_cast h
      exact nonzero (hid ▸ dvd_mul_of_dvd_right hd 4)
    rcases mul_eq_zero.mp hmod with h|h
    · exact least_from_simple (by omega : 0 < p+1) ((ZMod.natCast_eq_zero_iff _ _).mp h)
        (fun h => hn (dvd_mul_of_dvd_left h _))
    · exact least_from_simple (by omega : 0 < p-1) ((ZMod.natCast_eq_zero_iff _ _).mp h)
        (fun h => hn (dvd_mul_of_dvd_right h _))
  · have small : p = 2 ∨ p = 3 ∨ p = 5 := by interval_cases p <;> norm_num at *
    rcases small with rfl | rfl | rfl
    · exact least_from_simple (k := 3) (by decide) (by decide) (by decide)
    · exact least_from_simple (k := 4) (by decide) (by decide) (by decide)
    · exact least_from_simple (k := 5) (by decide) (by decide) (by decide)

end OMA.R_oeis_a051694_R2
