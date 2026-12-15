import OMAReductions.R_Erdos288_erdos_288_R5
import Mathlib

/-! A two-term tail is detected by the identity u² = 4v+1 for its reduced
numerator and denominator. For a longer tail the harmonic mean lies within
half a unit of its midpoint, so the earlier harmonic deficit and the length
determine the only possible starting point. -/

-- Credit: @ordinarybob

namespace OMA.R_Erdos288_erdos_288_R5_H2_R1

open Finset

/-- The exact two-term obstruction, expressed entirely by the earlier interval's deficit. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a b u v : ℕ, 1 ≤ a → 2*a ≤ b → 2*b+1 < u →
    u^2 = 4*v+1 →
    let h : ℚ := ∑ x ∈ Icc a b, (x : ℚ)⁻¹
    (⌈h⌉ : ℚ) - h = (u : ℚ)/v → b ≤ B

/-- From length three onward there is only one candidate start for each (a,b,L). -/
def H2 : Prop :=
  ∃ K B : ℕ, ∀ a b L : ℕ, 1 ≤ a → 2*a ≤ b → 3 ≤ L → K*L < b →
    let h : ℚ := ∑ x ∈ Icc a b, (x : ℚ)⁻¹
    let r : ℚ := (⌈h⌉ : ℚ) - h
    let c : ℕ := ⌊(L : ℚ)/r - ((L : ℚ)-1)/2 + 1/2⌋₊
    0 < r → b < c → (∑ x ∈ Icc c (c+L-1), (x : ℚ)⁻¹) = r → b ≤ B

lemma moment {c d : ℕ} (h : c ≤ d) :
    2*(∑ x ∈ Icc c d, (x : ℚ)) = ((d : ℚ)-c+1)*(c+d) := by
  induction d, h using Nat.le_induction with
  | base => simp; ring
  | succ d h ih =>
    have he : Icc c (d+1) = insert (d+1) (Icc c d) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hn : d+1 ∉ Icc c d := by simp
    rw [he, sum_insert hn]
    push_cast
    nlinarith only [ih]

lemma interval_card {c d : ℕ} (h : c ≤ d) :
    ((Icc c d).card : ℚ) = (d : ℚ)-c+1 := by
  rw [Nat.card_Icc, Nat.cast_sub (by omega : c ≤ d+1)]
  push_cast
  ring

lemma harmonic_pos_lt_one {c d : ℕ} (hc : 0 < c) (hcd : c ≤ d)
    (hlen : d-c+1 < c) :
    0 < (∑ x ∈ Icc c d, (x : ℚ)⁻¹) ∧ (∑ x ∈ Icc c d, (x : ℚ)⁻¹) < 1 := by
  have hmem : c ∈ Icc c d := mem_Icc.mpr ⟨le_rfl,hcd⟩
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  constructor
  · exact sum_pos' (fun x hx => by positivity) ⟨c,hmem,inv_pos.mpr hcq⟩
  · calc (∑ x ∈ Icc c d, (x : ℚ)⁻¹) ≤ ∑ _x ∈ Icc c d, (c : ℚ)⁻¹ := by
           apply sum_le_sum
           intro x hx
           exact inv_anti₀ hcq (by exact_mod_cast (mem_Icc.mp hx).1)
         _ = ((d : ℚ)-c+1)/c := by
           rw [sum_const, nsmul_eq_mul, interval_card hcd, div_eq_mul_inv]
         _ < 1 := by
           rw [div_lt_iff₀ hcq]
           have he : ((d-c+1 : ℕ) : ℚ) < c := by exact_mod_cast hlen
           push_cast [Nat.cast_sub hcd] at he
           linarith

/-- A tangent lower bound and the secant upper bound for 1/x locate the harmonic mean. -/
lemma recovered_start {c d : ℕ} (hc : 0 < c) (hcd : c ≤ d) (hsize : (d-c+1)^2 ≤ c)
    (hr : 0 < ∑ x ∈ Icc c d, (x : ℚ)⁻¹) :
    ⌊((d-c+1 : ℕ) : ℚ)/(∑ x ∈ Icc c d, (x : ℚ)⁻¹) -
      (((d-c+1 : ℕ) : ℚ)-1)/2 + 1/2⌋₊ = c := by
  let m : ℚ := ((c : ℚ)+d)/2
  let L : ℚ := (d : ℚ)-c+1
  let r : ℚ := ∑ x ∈ Icc c d, (x : ℚ)⁻¹
  have hmp : 0 < m := by dsimp [m]; positivity
  have hrs : 0 < r := hr
  have castL : ((d-c+1 : ℕ) : ℚ) = L := by
    dsimp [L]; push_cast [Nat.cast_sub hcd]; ring
  have hs : ∑ x ∈ Icc c d, (2*m-(x : ℚ)) = L*m := by
    rw [sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, interval_card hcd]
    dsimp [m,L]
    nlinarith only [moment hcd]
  have hlo : L*m ≤ m^2*r := by
    rw [← hs]
    dsimp [r]
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have hxq : 0 < (x : ℚ) := by exact_mod_cast lt_of_lt_of_le hc (mem_Icc.mp hx).1
    rw [← div_eq_mul_inv, le_div_iff₀ hxq]
    nlinarith only [sq_nonneg ((x : ℚ)-m)]
  have hhi : (c : ℚ)*d*r ≤ L*m := by
    rw [← hs]
    dsimp [r]
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨hcx,hxd⟩ := mem_Icc.mp hx
    have xmin : (c : ℚ) ≤ x := by exact_mod_cast hcx
    have xmax : (x : ℚ) ≤ d := by exact_mod_cast hxd
    have hxq : 0 < (x : ℚ) := by exact_mod_cast lt_of_lt_of_le hc hcx
    rw [← div_eq_mul_inv, div_le_iff₀ hxq]
    dsimp [m]
    nlinarith only [mul_nonneg (sub_nonneg.mpr xmin) (sub_nonneg.mpr xmax)]
  have above : L/r ≤ m := by
    apply (div_le_iff₀ hrs).mpr
    apply (mul_le_mul_iff_left₀ hmp).mp
    nlinarith only [hlo]
  have lower : (c : ℚ)*d/m ≤ L/r := by
    apply (div_le_div_iff₀ hmp hrs).mpr
    linarith only [hhi]
  have hcdq : (c : ℚ) ≤ d := by exact_mod_cast hcd
  have sizeQ : L^2 ≤ c := by rw [← castL]; exact_mod_cast hsize
  have close : m-1/2 < (c : ℚ)*d/m := by
    apply (lt_div_iff₀ hmp).mpr
    dsimp [m,L] at *
    nlinarith only [sizeQ,hcdq,show (0:ℚ)<c by exact_mod_cast hc]
  rw [castL]
  apply (Nat.floor_eq_iff' (by omega : c ≠ 0)).mpr
  change (c : ℚ) ≤ L/r-(L-1)/2+1/2 ∧ L/r-(L-1)/2+1/2 < c+1
  have near := lt_of_lt_of_le close lower
  dsimp [m,L] at near above ⊢
  constructor <;> linarith

lemma block_far {b c d : ℕ} (hcd : c < d) (hwide : 4*(d-c+1) < b)
    (hmatch : ∀ p : ℕ, p.Prime → p ≤ b → b < 2*p → ∃ y ∈ Icc c d, p^2 ∣ p+y) :
    (d-c+1)^2 ≤ c := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (b/2) (by omega)
  obtain ⟨y,hy,hydiv⟩ := hmatch p hp (by omega) (by omega)
  have hbound := Nat.le_of_dvd (by have := hp.pos; omega : 0 < p+y) hydiv
  obtain ⟨hyc,hyd⟩ := mem_Icc.mp hy
  let L := d-c+1
  have hL : d = c+L-1 := by dsimp [L]; omega
  have hbig : 2*L+1 ≤ p := by dsimp [L]; omega
  change L^2 ≤ c
  have hgap : L*(L+1) ≤ p*(p-1) := Nat.mul_le_mul (by omega) (by omega)
  have hsucc : p*(p-1)+p = p^2 := by
    have ed : p-1+1=p := by have := hp.pos; omega
    calc p*(p-1)+p = p*(p-1+1) := by ring
         _ = p^2 := by rw [ed]; ring
  nlinarith [show y ≤ c+L by omega]

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R5.H2 := by
  rintro ⟨B1, one⟩ ⟨K,B2,many⟩
  refine ⟨max 4 K,max B1 B2,?_⟩
  intro a b c d N ha hab hbc hcd hk _ hlen hmatch hsum
  let L := d-c+1
  let h : ℚ := ∑ x ∈ Icc a b, (x : ℚ)⁻¹
  let r : ℚ := ∑ x ∈ Icc c d, (x : ℚ)⁻¹
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hwide : 4*L < b := lt_of_le_of_lt (Nat.mul_le_mul_right L (le_max_left 4 K)) hk
  have hKL : K*L < b := lt_of_le_of_lt (Nat.mul_le_mul_right L (le_max_right 4 K)) hk
  have hs : h+r=(N : ℚ) := hsum
  have ⟨hr0,hr1⟩ := harmonic_pos_lt_one (by omega : 0<c) hcd.le hlen
  change 0 < r at hr0
  change r < 1 at hr1
  have hceil : ⌈h⌉ = (N : ℤ) := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hdef : (⌈h⌉ : ℚ)-h = r := by rw [hceil]; push_cast; linarith
  by_cases two : L=2
  · have hd : d=c+1 := by dsimp [L] at two; omega
    have hs2 : Icc c d = {c,c+1} := by
      ext x; simp only [mem_Icc,mem_insert,mem_singleton]; omega
    have hrform : r = ((2*c+1 : ℕ) : ℚ) / (c*(c+1) : ℕ) := by
      dsimp [r]; rw [hs2,sum_insert (by simp),sum_singleton]
      push_cast
      have hcq : (0 : ℚ) < c := by exact_mod_cast (show 0<c by omega)
      field_simp; ring
    exact (one a b (2*c+1) (c*(c+1)) ha hab (by omega) (by ring)
      (hdef.trans hrform)).trans (le_max_left _ _)
  · have hfar := block_far hcd hwide hmatch
    have he := recovered_start (by omega : 0<c) hcd.le hfar hr0
    change ⌊(L : ℚ)/r - ((L : ℚ)-1)/2+1/2⌋₊ = c at he
    apply le_trans _ (le_max_right B1 B2)
    have task := many a b L ha hab (by omega) hKL
    change (0 < (⌈h⌉ : ℚ)-h → b < ⌊(L : ℚ)/((⌈h⌉ : ℚ)-h)-((L : ℚ)-1)/2+1/2⌋₊ → _) at task
    rw [hdef,he] at task
    apply task hr0 hbc
    have heq : c+L-1=d := by dsimp [L]; omega
    rw [heq]

end OMA.R_Erdos288_erdos_288_R5_H2_R1
