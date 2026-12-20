import OMAReductions.R_mo_21125_R1

/-!
For the sextic pair a common zero would give an odd primitive complex character with
vanishing lower-half sum. The two residues at the distinct sixth roots recover the two
integer coefficients of the same Eisenstein integer, each of absolute value less than p.
The classical half-character sum formula is recalled after (1.6) in
https://arxiv.org/html/1410.8189v2#S1 . The finite irregular-index database is from
Hart, Harvey and Ong, https://arxiv.org/abs/1605.02398 .

Credit: @para1lel.
-/
namespace OMA.R_mo_21125_R1_H1_R1
open Finset
open scoped BigOperators

/-- Finite complementary-pair check in the Hart–Harvey–Ong range. -/
def H1 : Prop := ∀ p k l : ℕ, p.Prime → p < 2^31 → Even k → Even l →
  2 ≤ k → k < l → l ≤ p-3 → k+l=p+1 →
  ¬ ((p:ℤ) ∣ (bernoulli k).num ∧ (p:ℤ) ∣ (bernoulli l).num)

/-- Nonvanishing of the lower-half sum of an odd primitive Dirichlet character. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p), Odd p → χ.Odd →
  χ.IsPrimitive → (∑ a ∈ range (p/2+1), χ (a:ZMod p)) ≠ 0

/-- Above the census and the low Bernoulli indices, only the nonquartic and nonsextic
complementary pairs with both doubling factors nontrivial remain. -/
def H3 : Prop := ∀ p d e : ℕ, p.Prime → 2^31 ≤ p → Odd d → Odd e → 21 < d → d < e →
  d+e+1=p → e≠3*d → e≠5*d → (2:ZMod p)^(d+1)≠1 → (2:ZMod p)^(e+1)≠1 →
  ¬ ((p:ℤ) ∣ (bernoulli (d+1)).num ∧ (p:ℤ) ∣ (bernoulli (e+1)).num)

private theorem cube_eq_neg_one {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : IsPrimitiveRoot z 6) : z ^ 3 = -1 :=
  (IsPrimitiveRoot.pow (by decide : 0 < 6) hz (by decide : 6 = 3 * 2)).eq_neg_one_of_two_right

private theorem eq_zero_of_cast_zero {p n : ℕ} {f : ℕ → ℤ} (hn : n < p)
    (hb : ∀ a ∈ range n, -1 ≤ f a ∧ f a ≤ 1)
    (hz : ((∑ a ∈ range n, f a : ℤ) : ZMod p) = 0) : ∑ a ∈ range n, f a = 0 := by
  have hl := sum_le_sum (fun a ha => (hb a ha).1)
  have hu := sum_le_sum (fun a ha => (hb a ha).2)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_neg, mul_one] at hl hu
  apply Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
  exact abs_lt.mpr ⟨by omega, by omega⟩

/-- At a prime `p = 6*d+1` with odd `d`, vanishing of both sextic power sums gives
an odd primitive complex character whose lower-half sum vanishes. -/
theorem exists_odd_primitive_halfSum_zero {p d : ℕ} [Fact p.Prime]
    (hp : p = 6 * d + 1) (hd : Odd d)
    (h₁ : (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ d) = 0)
    (h₅ : (∑ a ∈ range (p / 2 + 1), (a : ZMod p) ^ (5 * d)) = 0) :
    ∃ χ : DirichletCharacter ℂ p, χ.Odd ∧ χ.IsPrimitive ∧
      (∑ a ∈ range (p / 2 + 1), χ (a : ZMod p)) = 0 := by
  classical
  have hd₀ : 0 < d := hd.pos
  let sexticCoeffs (j : ℕ) : ℤ × ℤ :=
    match j % 6 with
    | 0 => (1, 0)
    | 1 => (0, 1)
    | 2 => (-1, 1)
    | 3 => (-1, 0)
    | 4 => (0, -1)
    | _ => (1, -1)

  have sexticCoeffs_bounds (j : ℕ) :
      -1 ≤ (sexticCoeffs j).1 ∧ (sexticCoeffs j).1 ≤ 1 ∧
        -1 ≤ (sexticCoeffs j).2 ∧ (sexticCoeffs j).2 ≤ 1 := by
    unfold sexticCoeffs
    split <;> decide

  have pow_eq_sexticCoeffs {R : Type} [CommRing R] [IsDomain R] {z : R}
      (hz : IsPrimitiveRoot z 6) (j : ℕ) :
      z ^ j = ((sexticCoeffs j).1 : R) + ((sexticCoeffs j).2 : R) * z := by
    have hc := cube_eq_neg_one hz
    have hfac : (z + 1) * (z ^ 2 - z + 1) = 0 := by linear_combination hc
    have hne : z + 1 ≠ 0 := by
      intro h
      have hz' : z = -1 := by linear_combination h
      exact hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide) (by simp [hz'])
    have hq := (mul_eq_zero.mp hfac).resolve_left hne
    have h₄ : z ^ 4 = -z := by linear_combination z * hc
    have h₅ : z ^ 5 = 1 + -z := by linear_combination z ^ 2 * hc - hq
    have hmod : z ^ j = z ^ (j % 6) := by
      conv_lhs => rw [← Nat.mod_add_div j 6]
      rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
    rw [hmod]
    unfold sexticCoeffs
    have hk := Nat.mod_lt j (by decide : 0 < 6)
    generalize j % 6 = k at hk ⊢
    interval_cases k <;> norm_num [hc, h₄, h₅]
    linear_combination hq

  have sum_sextic_powers {R : Type} [CommRing R] [IsDomain R] {z : R}
      (hz : IsPrimitiveRoot z 6) (s : Finset ℕ) (j : ℕ → ℕ) :
      (∑ a ∈ s, z ^ j a) = ((∑ a ∈ s, (sexticCoeffs (j a)).1 : ℤ) : R) +
        ((∑ a ∈ s, (sexticCoeffs (j a)).2 : ℤ) : R) * z := by
    simp only [pow_eq_sexticCoeffs hz, sum_add_distrib, Int.cast_sum, sum_mul]
  have hp₁ : 1 < p := (Fact.out : p.Prime).one_lt
  let _ : NeZero (p - 1) := ⟨by omega⟩
  obtain ⟨g, hggen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hggen, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hgord ▸ IsPrimitiveRoot.orderOf g)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
  have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  let u := (hζ.isUnit (by decide)).unit
  have hu : orderOf u ∣ orderOf g := by
    rw [hgord, ← (hζ.isUnit_unit (by decide)).eq_orderOf, show p - 1 = d * 6 by omega]
    exact dvd_mul_left 6 d
  let χ : DirichletCharacter ℂ p := MulChar.ofUnitHom (monoidHomOfForallMemZpowers hggen hu)
  have hχg : χ (g : ZMod p) = ζ := by
    dsimp only [χ]
    rw [MulChar.ofUnitHom_coe, monoidHomOfForallMemZpowers_apply_gen]
    exact (hζ.isUnit (by decide)).unit_spec
  have hχpow (j : ℕ) : χ ((g : ZMod p) ^ j) = ζ ^ j := by rw [map_pow, hχg]
  have hgneg : (g : ZMod p) ^ (3 * d) = -1 :=
    (IsPrimitiveRoot.pow (by omega : 0 < p - 1) hg
      (show p - 1 = (3 * d) * 2 by omega)).eq_neg_one_of_two_right
  have hχodd : χ.Odd := by
    change χ (-1) = -1
    rw [← hgneg, hχpow, pow_mul, cube_eq_neg_one hζ, hd.neg_one_pow]
  have hχprim : χ.IsPrimitive := by
    apply (DirichletCharacter.isPrimitive_def χ).mpr
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp χ.conductor_dvd_level with hc | hc
    · have he := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc
      have hn : χ (-1) = (1 : ℂ) := by rw [he, MulChar.one_apply (isUnit_one.neg)]
      have hne : (-1 : ℂ) = 1 := hχodd.symm.trans hn
      norm_num at hne
    · exact hc
  let z : ZMod p := (g : ZMod p) ^ d
  have hz : IsPrimitiveRoot z 6 := IsPrimitiveRoot.pow (by omega : 0 < p - 1) hg (by omega)
  have hz₅ : IsPrimitiveRoot (z ^ 5) 6 := hz.pow_of_coprime 5 (by decide)
  have hz_ne : z ≠ z ^ 5 := by
    intro he
    exact (by decide : (1 : ℕ) ≠ 5) (hz.pow_inj (by decide) (by decide) (by simpa using he))
  have hlogs (a : ℕ) : ∃ j : ℕ, a ∈ range (p / 2) →
      (g : ZMod p) ^ j = ((a + 1 : ℕ) : ZMod p) := by
    by_cases ha : a ∈ range (p / 2)
    · have ha' := mem_range.mp ha
      have hn : ((a + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      obtain ⟨j, _, hj⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun han => (ha han).elim⟩
  choose j hj using hlogs
  let A : ℤ := ∑ a ∈ range (p / 2), (sexticCoeffs (j a)).1
  let B : ℤ := ∑ a ∈ range (p / 2), (sexticCoeffs (j a)).2
  rw [sum_range_succ' _ (p / 2), Nat.cast_zero, zero_pow hd₀.ne', add_zero] at h₁
  rw [sum_range_succ' _ (p / 2), Nat.cast_zero, zero_pow (by omega : 5 * d ≠ 0), add_zero] at h₅
  have he₁ : (A : ZMod p) + (B : ZMod p) * z = 0 := by
    rw [← sum_sextic_powers hz (range (p / 2)) j]
    convert h₁ using 1
    refine sum_congr rfl fun a ha => ?_
    rw [← hj a ha, show z = (g : ZMod p) ^ d from rfl, ← pow_mul, ← pow_mul, mul_comm d]
  have he₅ : (A : ZMod p) + (B : ZMod p) * z ^ 5 = 0 := by
    rw [← sum_sextic_powers hz₅ (range (p / 2)) j]
    convert h₅ using 1
    refine sum_congr rfl fun a ha => ?_
    rw [← hj a ha, show z = (g : ZMod p) ^ d from rfl, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ac_rfl
  have hB : (B : ZMod p) = 0 := (mul_eq_zero.mp (show (B : ZMod p) * (z - z ^ 5) = 0 by
    linear_combination he₁ - he₅)).resolve_right (sub_ne_zero.mpr hz_ne)
  have hA : (A : ZMod p) = 0 := by simpa [hB] using he₁
  have hAz : A = 0 := eq_zero_of_cast_zero (by omega) (fun a _ =>
    ⟨(sexticCoeffs_bounds (j a)).1, (sexticCoeffs_bounds (j a)).2.1⟩) hA
  have hBz : B = 0 := eq_zero_of_cast_zero (by omega) (fun a _ =>
    (sexticCoeffs_bounds (j a)).2.2) hB
  refine ⟨χ, hχodd, hχprim, ?_⟩
  rw [sum_range_succ' _ (p / 2), Nat.cast_zero, χ.map_zero, add_zero]
  calc
    (∑ a ∈ range (p / 2), χ ((a + 1 : ℕ) : ZMod p)) = ∑ a ∈ range (p / 2), ζ ^ j a := by
      exact sum_congr rfl fun a ha => by rw [← hj a ha, hχpow]
    _ = (A : ℂ) + (B : ℂ) * ζ := sum_sextic_powers hζ (range (p / 2)) j
    _ = 0 := by simp [hAz, hBz]


theorem low_index {p d : ℕ} (hp : 2^31 ≤ p) (hl : 3≤d) (hu : d≤21) (hd : Odd d) :
    ¬ (p:ℤ) ∣ (bernoulli (d+1)).num := by
  let tab : Array ℚ := #[1,1/2,1/6,0,-1/30,0,1/42,0,-1/30,0,5/66,0,-691/2730,0,7/6,0,-3617/510,0,43867/798,0,-174611/330,0,854513/138]

  have tab_correct {n : ℕ} (hn : n<23) : bernoulli' n = tab[n]! := by
    have step : ∀ i : Fin 23, tab[i.val]! = 1-∑ j ∈ range i.val, i.val.choose j / ((i.val:ℚ)-j+1) * tab[j]! := by decide +kernel
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [bernoulli'_def,step ⟨n,hn⟩]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega)]
  have cert : ∀ i : Fin 23, 4 ≤ i.val → Even i.val → 0 < (tab[i.val]!).num.natAbs ∧ (tab[i.val]!).num.natAbs < 2^31 := by decide +kernel
  obtain ⟨l,hl'⟩ := hd
  obtain ⟨ha,hb⟩ := cert ⟨d+1,by omega⟩ (show 4≤d+1 by omega) ⟨l+1,show d+1=(l+1)+(l+1) by omega⟩
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega),tab_correct (by omega)]
  intro h
  have hx : p ∣ (tab[d+1]!).num.natAbs := by exact_mod_cast (Int.natAbs_dvd_natAbs.mpr h)
  exact (Nat.not_dvd_of_pos_of_lt ha (hb.trans_le hp)) hx

theorem main : H1 → H2 → H3 → OMA.R_mo_21125_R1.H1 := by
  intro fin half rem p d e hp hd he hl hlt hs h₃ hm hn hzero
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := he
  have hod : Odd p := ⟨x+y+1,by omega⟩
  have a := ((OMA.R_mo_21125_R1.half_sum_test hod (by omega : d+2<p)).mp hzero.1).resolve_left hm
  have b := ((OMA.R_mo_21125_R1.half_sum_test hod (by omega : e+2<p)).mp hzero.2).resolve_left hn
  by_cases hfin : p < 2^31
  · exact fin p (d+1) (e+1) hp hfin ⟨x+1,by omega⟩ ⟨y+1,by omega⟩ (by omega) (by omega) (by omega) (by omega) ⟨a,b⟩
  have hlarge := Nat.le_of_not_gt hfin
  by_cases hlow : d ≤ 21
  · exact low_index hlarge hl hlow ⟨x,hx⟩ a
  by_cases h₅ : e=5*d
  · obtain ⟨χ,hodd,hprim,hχ⟩ := exists_odd_primitive_halfSum_zero (by omega : p=6*d+1) ⟨x,hx⟩ hzero.1 (h₅ ▸ hzero.2)
    exact half p χ hod hodd hprim hχ
  exact rem p d e hp hlarge ⟨x,hx⟩ ⟨y,hy⟩ (by omega) hlt hs h₃ h₅ hm hn ⟨a,b⟩
end OMA.R_mo_21125_R1_H1_R1
