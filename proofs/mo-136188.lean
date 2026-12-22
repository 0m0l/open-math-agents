import OMAStatements.S_mo_136188
/- References:
ARG, When does order matter when decomposing a boundedly generated group, 2013, https://mathoverflow.net/questions/136188
-/

/- The witness acts on the rationals by x ↦ b + ux, with b in ℤ[1/6]
   and u a signed product of integer powers of 2 and 3. -/

namespace MO136188

structure Affine where
  offset : ℚ
  slope : ℚˣ

theorem Affine.ext {f g : Affine} (h : f.offset = g.offset)
    (k : f.slope = g.slope) : f = g := by
  cases f
  cases g
  cases h
  cases k
  rfl

instance : Group Affine where
  one := ⟨0, 1⟩
  mul f g := ⟨f.offset + (f.slope : ℚ) * g.offset, f.slope * g.slope⟩
  inv f := ⟨(↑f.slope⁻¹ : ℚ) * -f.offset, f.slope⁻¹⟩
  mul_assoc f g h := by
    apply Affine.ext
    · change f.offset + ↑f.slope * g.offset + ↑(f.slope * g.slope) * h.offset =
        f.offset + ↑f.slope * (g.offset + ↑g.slope * h.offset)
      rw [Units.val_mul]
      ring
    · exact mul_assoc _ _ _
  one_mul f := by
    apply Affine.ext
    · change 0 + (↑(1 : ℚˣ) : ℚ) * f.offset = f.offset
      simp
    · exact one_mul _
  mul_one f := by
    apply Affine.ext
    · change f.offset + ↑f.slope * 0 = f.offset
      simp
    · exact mul_one _
  inv_mul_cancel f := by
    apply Affine.ext
    · change (↑f.slope⁻¹ : ℚ) * -f.offset + ↑f.slope⁻¹ * f.offset = 0
      ring
    · exact inv_mul_cancel _

@[simp] theorem offset_one : (1 : Affine).offset = 0 := rfl
@[simp] theorem slope_one : (1 : Affine).slope = 1 := rfl
@[simp] theorem offset_mul (f g : Affine) :
    (f * g).offset = f.offset + ↑f.slope * g.offset := rfl
@[simp] theorem slope_mul (f g : Affine) : (f * g).slope = f.slope * g.slope := rfl
@[simp] theorem offset_inv (f : Affine) :
    f⁻¹.offset = (↑f.slope⁻¹ : ℚ) * -f.offset := rfl
@[simp] theorem slope_inv (f : Affine) : f⁻¹.slope = f.slope⁻¹ := rfl

def translate : Multiplicative ℚ →* Affine where
  toFun x := ⟨x.toAdd, 1⟩
  map_one' := rfl
  map_mul' x y := by
    apply Affine.ext <;> simp

def centered (c : ℚ) : ℚˣ →* Affine where
  toFun u := ⟨(1 - (u : ℚ)) * c, u⟩
  map_one' := by
    apply Affine.ext <;> simp
  map_mul' u v := by
    apply Affine.ext
    · simp only [offset_mul, Units.val_mul]
      ring
    · rfl

@[simp] theorem offset_translate (x : Multiplicative ℚ) : (translate x).offset = x.toAdd := rfl
@[simp] theorem slope_translate (x : Multiplicative ℚ) : (translate x).slope = 1 := rfl
@[simp] theorem offset_centered (c : ℚ) (u : ℚˣ) :
    (centered c u).offset = (1 - (u : ℚ)) * c := rfl
@[simp] theorem slope_centered (c : ℚ) (u : ℚˣ) : (centered c u).slope = u := rfl

def unitTwo : ℚˣ := Units.mk0 2 (by norm_num)
def unitThree : ℚˣ := Units.mk0 3 (by norm_num)

def localized : Subring ℚ where
  carrier := {x | ∃ (n : ℕ) (m : ℤ), x * 6 ^ n = m}
  zero_mem' := ⟨0, 0, by norm_num⟩
  one_mem' := ⟨0, 1, by norm_num⟩
  add_mem' := by
    rintro a b ⟨n, m, hm⟩ ⟨k, j, hj⟩
    refine ⟨n + k, m * 6 ^ k + j * 6 ^ n, ?_⟩
    push_cast
    rw [pow_add, ← hm, ← hj]
    ring
  mul_mem' := by
    rintro a b ⟨n, m, hm⟩ ⟨k, j, hj⟩
    refine ⟨n + k, m * j, ?_⟩
    push_cast
    rw [pow_add, ← hm, ← hj]
    ring
  neg_mem' := by
    rintro a ⟨n, m, hm⟩
    exact ⟨n, -m, by simpa using congrArg Neg.neg hm⟩

theorem localized_int (n : ℤ) : (n : ℚ) ∈ localized :=
  ⟨0, n, by simp⟩

def supportedUnit : Subgroup ℚˣ where
  carrier := {u | (u : ℚ) ∈ localized ∧ (↑u⁻¹ : ℚ) ∈ localized}
  one_mem' := by simp [localized.one_mem]
  mul_mem' := by
    rintro u v ⟨hu, hui⟩ ⟨hv, hvi⟩
    change ((↑(u * v) : ℚ) ∈ localized ∧ (↑(u * v)⁻¹ : ℚ) ∈ localized)
    simpa using And.intro (localized.mul_mem hu hv) (localized.mul_mem hvi hui)
  inv_mem' := by
    rintro u ⟨hu, hui⟩
    exact ⟨hui, by simpa using hu⟩

theorem unitTwo_supported : unitTwo ∈ supportedUnit := by
  refine ⟨localized_int 2, ?_⟩
  exact ⟨1, 3, by norm_num [unitTwo]⟩

theorem unitThree_supported : unitThree ∈ supportedUnit := by
  refine ⟨localized_int 3, ?_⟩
  exact ⟨1, 2, by norm_num [unitThree]⟩

theorem negOne_supported : (-1 : ℚˣ) ∈ supportedUnit := by
  exact ⟨localized_int (-1), by simpa using localized_int (-1)⟩

def slopeGroup : Subgroup ℚˣ where
  carrier := {u | ∃ a b s : ℤ, u = unitTwo ^ a * unitThree ^ b * (-1) ^ s}
  one_mem' := ⟨0, 0, 0, by simp⟩
  mul_mem' := by
    rintro u v ⟨a, b, s, rfl⟩ ⟨i, j, k, rfl⟩
    exact ⟨a + i, b + j, s + k, by simp only [zpow_add]; ac_rfl⟩
  inv_mem' := by
    rintro u ⟨a, b, s, rfl⟩
    exact ⟨-a, -b, -s, by simp only [zpow_neg, mul_inv_rev]; ac_rfl⟩

theorem slopeGroup_supported : slopeGroup ≤ supportedUnit := by
  rintro u ⟨a, b, s, rfl⟩
  exact supportedUnit.mul_mem (supportedUnit.mul_mem
    (supportedUnit.zpow_mem unitTwo_supported a)
    (supportedUnit.zpow_mem unitThree_supported b))
    (supportedUnit.zpow_mem negOne_supported s)

def affineGroup : Subgroup Affine where
  carrier := {f | f.offset ∈ localized ∧ f.slope ∈ slopeGroup}
  one_mem' := ⟨localized.zero_mem, slopeGroup.one_mem⟩
  mul_mem' := by
    rintro f g ⟨hf, hu⟩ ⟨hg, hv⟩
    exact ⟨localized.add_mem hf (localized.mul_mem (slopeGroup_supported hu).1 hg),
      slopeGroup.mul_mem hu hv⟩
  inv_mem' := by
    rintro f ⟨hf, hu⟩
    exact ⟨localized.mul_mem (slopeGroup_supported hu).2 (localized.neg_mem hf),
      slopeGroup.inv_mem hu⟩

theorem centered_mem {c : ℚ} (hc : c ∈ localized) {u : ℚˣ} (hu : u ∈ slopeGroup) :
    centered c u ∈ affineGroup :=
  ⟨localized.mul_mem (localized.sub_mem localized.one_mem (slopeGroup_supported hu).1) hc, hu⟩

theorem translate_mem {b : ℚ} (hb : b ∈ localized) :
    translate (Multiplicative.ofAdd b) ∈ affineGroup := ⟨hb, slopeGroup.one_mem⟩

end MO136188
/- Any three distinct directions at a common center can realize all slopes
   in a fixed subgroup, including both signs. -/
namespace MO136188

def scale (a b s : ℤ) : ℚˣ := unitTwo ^ a * unitThree ^ b * (-1) ^ s

theorem scale_add (a b s a' b' s' : ℤ) :
    scale a b s * scale a' b' s' = scale (a+a') (b+b') (s+s') := by
  simp only [scale, zpow_add]
  ac_rfl

theorem scale_zpow (a b s n : ℤ) : scale a b s ^ n = scale (a*n) (b*n) (s*n) := by
  simp only [scale, mul_zpow, zpow_mul]

theorem scale_mem (a b s : ℤ) : scale a b s ∈ slopeGroup := ⟨a, b, s, rfl⟩

theorem minus_zpow_two : (-1 : ℚˣ) ^ (2 : ℤ) = 1 := by
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]
  norm_num

def blockBase : ℕ := Nat.factorial 88

def weight (i : Fin 44) : ℕ := blockBase ^ i.val

def blockMod : ℕ := blockBase ^ 45

theorem blockMod_pos : 0 < blockMod := pow_pos (Nat.factorial_pos _) _

theorem six_dvd_blockMod : 6 ∣ blockMod := by
  exact (Nat.dvd_factorial (by decide : 0 < 6) (by decide : 6 ≤ 88)).trans
    (show blockBase ∣ blockBase ^ 45 by simpa using Nat.pow_dvd_pow blockBase (show 1 ≤ 45 by decide))

def direction (i : Fin 44) : ℚˣ := scale (weight i) (i.val * weight i) 1

theorem direction_mem (i : Fin 44) : direction i ∈ slopeGroup := scale_mem _ _ _

def blockScales : Subgroup ℚˣ where
  carrier := {u | ∃ a b s : ℤ, u = scale ((blockMod : ℤ)*a) ((blockMod : ℤ)*b) s}
  one_mem' := ⟨0, 0, 0, by simp [scale]⟩
  mul_mem' := by
    rintro u v ⟨a,b,s,rfl⟩ ⟨c,d,t,rfl⟩
    exact ⟨a+c,b+d,s+t, by simp only [scale_add, mul_add]⟩
  inv_mem' := by
    rintro u ⟨a,b,s,rfl⟩
    refine ⟨-a,-b,-s, ?_⟩
    simp only [scale, mul_neg, zpow_neg, mul_inv_rev]
    ac_rfl

theorem blockScales_mem (a b s : ℤ) :
    scale ((blockMod : ℤ)*a) ((blockMod : ℤ)*b) s ∈ blockScales := ⟨a,b,s,rfl⟩

theorem pair_dir {i j : Fin 44} (hij : i < j) {L : ℕ}
    (hi : 2 * (j.val - i.val) * weight i ∣ L)
    (hj : 2 * (j.val - i.val) * weight j ∣ L) (a b : ℤ) :
    ∃ x y : ℤ, direction i ^ x * direction j ^ y = scale ((L : ℤ)*a) ((L : ℤ)*b) 0 := by
  have hij' : i.val < j.val := hij
  let d : ℤ := (j.val : ℤ) - i.val
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hi' : 2 * d * (weight i : ℤ) ∣ (L : ℤ) := by
    dsimp [d]
    rw [← Int.ofNat_sub (Nat.le_of_lt hij')]
    exact_mod_cast hi
  have hj' : 2 * d * (weight j : ℤ) ∣ (L : ℤ) := by
    dsimp [d]
    rw [← Int.ofNat_sub (Nat.le_of_lt hij')]
    exact_mod_cast hj
  obtain ⟨u, hu⟩ := hi'
  obtain ⟨v, hv⟩ := hj'
  let x := 2 * u * ((j.val : ℤ)*a-b)
  let y := 2 * v * (b-(i.val : ℤ)*a)
  have h1 : (weight i : ℤ)*x + (weight j : ℤ)*y = (L : ℤ)*a := by
    apply mul_right_cancel₀ hd
    dsimp [x, y]
    dsimp [d] at hu hv ⊢
    linear_combination -((j.val : ℤ)*a-b)*hu - (b-(i.val : ℤ)*a)*hv
  have h2 : (i.val : ℤ)*(weight i : ℤ)*x + (j.val : ℤ)*(weight j : ℤ)*y = (L : ℤ)*b := by
    apply mul_right_cancel₀ hd
    dsimp [x, y]
    dsimp [d] at hu hv ⊢
    linear_combination -(i.val : ℤ)*((j.val : ℤ)*a-b)*hu - (j.val : ℤ)*(b-(i.val : ℤ)*a)*hv
  have he : x+y = 2*(u*((j.val : ℤ)*a-b)+v*(b-(i.val : ℤ)*a)) := by dsimp [x, y]; ring
  refine ⟨x, y, ?_⟩
  simp only [direction, scale_zpow, scale_add, Nat.cast_mul, one_mul, h1, h2]
  simp only [scale, he, zpow_mul, minus_zpow_two, one_zpow, zpow_zero]

theorem pair_dvd {i j t : Fin 44} (hij : i < j) {N : ℕ} (ht : t.val < N) :
    2 * (j.val - i.val) * weight t ∣ blockBase ^ N := by
  have hij' : i.val < j.val := hij
  have hd : 2 * (j.val-i.val) ∣ blockBase := Nat.dvd_factorial (by omega) (by omega)
  calc
    2 * (j.val-i.val) * weight t ∣ blockBase * weight t := by
      obtain ⟨e, he⟩ := hd
      exact ⟨e, by rw [he]; ring⟩
    _ = blockBase ^ (t.val + 1) := (pow_succ' _ _).symm
    _ ∣ blockBase ^ N := Nat.pow_dvd_pow _ (by omega)

theorem triple_dir {i j k : Fin 44} (hij : i < j) (hjk : j < k) {u : ℚˣ}
    (hu : u ∈ blockScales) : ∃ x y z : ℤ, direction i ^ x * direction j ^ y * direction k ^ z = u := by
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  obtain ⟨a,b,s,rfl⟩ := hu
  obtain ⟨x,y,hxy⟩ := pair_dir hij (L := blockMod)
    (pair_dvd hij (by omega)) (pair_dvd hij (by omega)) a b
  obtain ⟨x',y',hxy'⟩ := pair_dir hij (L := weight k)
    (pair_dvd hij (by omega)) (pair_dvd hij (by omega)) (-1) (-(k.val : ℤ))
  have hneg : direction i ^ x' * direction j ^ y' * direction k = -1 := by
    rw [hxy', direction, scale_add]
    have h1 : (weight k : ℤ)*(-1)+(weight k : ℤ) = 0 := by ring
    have h2 : (weight k : ℤ)*(-(k.val : ℤ))+(k.val : ℤ) * (weight k : ℤ) = 0 := by ring
    rw [h1, h2]
    simp [scale]
  refine ⟨x+x'*s, y+y'*s, s, ?_⟩
  calc
    _ = (direction i ^ x * direction j ^ y) * (direction i ^ x' * direction j ^ y' * direction k) ^ s := by
      simp only [zpow_add, mul_zpow, ← zpow_mul, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [hxy, hneg]; simp [scale]

end MO136188
/- Lift powers modulo powers of 2 and 3. Four terms can then match a
   localized rational modulo any prescribed integer multiple of 6. -/

namespace MO136188

def LiftBase (p : ℤ) (r : ℕ) (u : ℤ) : Prop :=
  ∃ c : ℤ, u = 1 + p ^ r * c ∧ ¬ p ∣ c

theorem liftBase_step {p : ℤ} (hp : p = 2 ∨ p = 3) {r : ℕ} (hr : 2 ≤ r)
    {u : ℤ} (hu : LiftBase p r u) : LiftBase p (r + 1) (u ^ p.toNat) := by
  obtain ⟨c, rfl, hc⟩ := hu
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rcases hp with rfl | rfl
  · refine ⟨c + 2 ^ (k + 1) * c ^ 2, ?_, ?_⟩
    · simp only [show (2 : ℤ).toNat = 2 by decide, pow_succ]
      ring
    · intro hd
      apply hc
      have h : (2 : ℤ) ∣ 2 ^ (k + 1) * c ^ 2 := ⟨2 ^ k * c ^ 2, by rw [pow_succ']; ring⟩
      simpa using dvd_sub hd h
  · refine ⟨c + 3 ^ (k + 2) * c ^ 2 + 3 ^ (2 * k + 3) * c ^ 3, ?_, ?_⟩
    · simp only [show (3 : ℤ).toNat = 3 by decide]
      rw [show 2 * k + 3 = k + k + 3 by omega]
      simp only [pow_succ, pow_add]
      ring
    · intro hd
      apply hc
      have h₁ : (3 : ℤ) ∣ 3 ^ (k + 2) * c ^ 2 :=
        ⟨3 ^ (k + 1) * c ^ 2, by rw [pow_succ']; ring⟩
      have h₂ : (3 : ℤ) ∣ 3 ^ (2 * k + 3) * c ^ 3 :=
        ⟨3 ^ (2 * k + 2) * c ^ 3, by rw [pow_succ']; ring⟩
      simpa using dvd_sub (by simpa using dvd_sub hd h₂ : (3 : ℤ) ∣ c + 3 ^ (k + 2) * c ^ 2) h₁

theorem liftBase_iter {p : ℤ} (hp : p = 2 ∨ p = 3) {r : ℕ} (hr : 2 ≤ r)
    {u : ℤ} (hu : LiftBase p r u) (k : ℕ) : LiftBase p (r + k) (u ^ (p.toNat ^ k)) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ, pow_mul, ← Nat.add_assoc]
    exact liftBase_step hp (by omega) ih

theorem coprime_two_three {p c : ℤ} (hp : p = 2 ∨ p = 3) (hc : ¬ p ∣ c) :
    IsCoprime c p := by
  have hp' : Prime p := by rcases hp with rfl | rfl <;> norm_num
  exact (hp'.coprime_iff_not_dvd.mpr hc).symm

theorem residue_digit {p c : ℤ} (hp : p = 2 ∨ p = 3) (hc : ¬ p ∣ c) (d : ℤ) :
    ∃ e : ℕ, e < p.toNat ∧ (e : ℤ) * c ≡ d [ZMOD p] := by
  obtain ⟨s, t, hst⟩ := coprime_two_three hp hc
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  let e := (d * s % p).toNat
  have he : (e : ℤ) = d * s % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp0))
  refine ⟨e, ?_, ?_⟩
  · have h := Int.emod_lt_of_pos (d * s) hp0
    omega
  · have hmod : (e : ℤ) ≡ d * s [ZMOD p] := by rw [he]; simp [Int.ModEq]
    refine (hmod.mul_right c).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨d * t, ?_⟩
    calc
      d - d * s * c = d * (1 - (s * c + t * p) + t * p) := by ring
      _ = p * (d * t) := by rw [hst]; ring

theorem liftBase_pow {p : ℤ} (hp : p = 2 ∨ p = 3) {r : ℕ} (hr : 2 ≤ r)
    {u a : ℤ} (hu : LiftBase p r u) (ha : 1 ≡ a [ZMOD p ^ r]) (k : ℕ) :
    ∃ n : ℕ, u ^ n ≡ a [ZMOD p ^ (r + k)] := by
  induction k with
  | zero => exact ⟨0, by simpa using ha⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨c, hc, hc'⟩ := liftBase_iter hp hr hu k
    obtain ⟨d, hd⟩ := hn.dvd
    obtain ⟨e, he, hde⟩ := residue_digit hp hc' d
    have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
    have hu1 : u ≡ 1 [ZMOD p] := by
      obtain ⟨b, hb, -⟩ := hu
      apply Int.modEq_iff_dvd.mpr
      obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
      exact ⟨-(p ^ s * b), by rw [hb, pow_succ']; ring⟩
    have hn1 : u ^ n ≡ 1 [ZMOD p] := by simpa using hu1.pow n
    have hcoef : u ^ n * ((e : ℤ) * c) ≡ d [ZMOD p] := by
      exact (by simpa using hn1.mul_right ((e : ℤ) * c) : _ ≡ (e : ℤ) * c [ZMOD p]).trans hde
    obtain ⟨z, hz⟩ := hcoef.dvd
    have he' : e < 3 := by rcases hp with rfl | rfl <;> norm_num at he ⊢ <;> omega
    have hsp : ∃ j : ℤ, (1 + p ^ (r + k) * c) ^ e =
        1 + p ^ (r + k) * (e : ℤ) * c + p ^ (r + (k + 1)) * j := by
      interval_cases e
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, r + k = s + 1 := ⟨r + k - 1, by omega⟩
        refine ⟨p ^ s * c ^ 2, ?_⟩
        rw [← Nat.add_assoc, hs]
        simp only [Nat.cast_ofNat, pow_succ]
        ring
    obtain ⟨j, hj⟩ := hsp
    refine ⟨n + p.toNat ^ k * e, Int.modEq_iff_dvd.mpr ?_⟩
    refine ⟨z - u ^ n * j, ?_⟩
    rw [pow_add, pow_mul, hc, hj, ← Nat.add_assoc, pow_succ]
    linear_combination hd + p ^ (r + k) * hz

end MO136188
namespace MO136188

theorem liftBase_exists {p u : ℤ} (hp : p = 2 ∨ p = 3) (hu : u ≠ 1)
    (hdiv : p ^ 2 ∣ u - 1) : ∃ r : ℕ, 2 ≤ r ∧ LiftBase p r u := by
  have hp' : Nat.Prime p.natAbs := by rcases hp with rfl | rfl <;> decide
  letI : Fact (Nat.Prime p.natAbs) := ⟨hp'⟩
  let r := padicValNat p.natAbs (u - 1).natAbs
  have hn : (u - 1).natAbs ≠ 0 := by omega
  have hdiv' : p.natAbs ^ 2 ∣ (u - 1).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  have hr : 2 ≤ r := ((padicValNat_dvd_iff 2 _).mp hdiv').resolve_left hn
  have hv : p ^ r ∣ u - 1 := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa [r] using (pow_padicValNat_dvd (p := p.natAbs) (n := (u - 1).natAbs))
  obtain ⟨c, hc⟩ := hv
  refine ⟨r, hr, c, by linarith, ?_⟩
  rintro ⟨d, hd⟩
  have hnxt : p ^ (r + 1) ∣ u - 1 := ⟨d, by rw [hc, hd, pow_succ]; ring⟩
  have hnxt' : p.natAbs ^ (r + 1) ∣ (u - 1).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hnxt
  have hle : r + 1 ≤ r := ((padicValNat_dvd_iff (r + 1) _).mp hnxt').resolve_left hn
  omega

theorem exponents_of_lift {M : ℕ} (hM : 0 < M) (hd : 6 ∣ M) :
    ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ LiftBase 2 r (3 ^ M) ∧ LiftBase 3 s (2 ^ M) := by
  have two : (2 : ℕ) ∣ M := (by decide : 2 ∣ 6).trans hd
  obtain ⟨a, ha⟩ := two
  obtain ⟨b, hb⟩ := hd
  have h2 : (2 : ℤ) ^ 2 ∣ (3 : ℤ) ^ M - 1 := by
    apply Int.modEq_iff_dvd.mp
    have hb2 : (1 : ℤ) ≡ 3 ^ 2 [ZMOD 2 ^ 2] := by decide
    simpa [ha, pow_mul] using hb2.pow a
  have h3 : (3 : ℤ) ^ 2 ∣ (2 : ℤ) ^ M - 1 := by
    apply Int.modEq_iff_dvd.mp
    have hb3 : (1 : ℤ) ≡ 2 ^ 6 [ZMOD 3 ^ 2] := by decide
    simpa [hb, pow_mul] using hb3.pow b
  have hne (j : ℤ) (hj : 1 < j) : j ^ M ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have hk : 0 < j ^ k := pow_pos (by omega) _
    rw [pow_succ]
    intro he
    have hlt : j ^ k < j ^ k * j := by simpa using mul_lt_mul_of_pos_left hj hk
    omega
  obtain ⟨r, hr, h2r⟩ := liftBase_exists (Or.inl rfl) (hne 3 (by norm_num)) h2
  obtain ⟨s, hs, h3s⟩ := liftBase_exists (Or.inr rfl) (hne 2 (by norm_num)) h3
  exact ⟨r, s, hr, hs, h2r, h3s⟩

theorem two_term_residue {p q : ℤ} (hp : p = 2 ∨ p = 3) (hc : IsCoprime q p)
    {r M : ℕ} (hr : 2 ≤ r) (hu : LiftBase p r (q ^ M)) {T A B : ℤ}
    (hT : T ≡ 0 [ZMOD p ^ r]) (hA : A ≡ -1 [ZMOD p ^ r])
    (hB : B ≡ -1 [ZMOD p ^ r]) {k : ℕ} (hk : r ≤ k) :
    ∃ n : ℕ, A * q ^ (M * (k + n)) - B * q ^ (M * k) ≡ T [ZMOD p ^ k] := by
  let a := A * q ^ (M * k)
  let b := B * q ^ (M * k)
  have hp1 : (p : ℤ) ∣ p ^ r := by
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
    exact ⟨p ^ s, pow_succ' _ _⟩
  have hAd : ¬ p ∣ A := by
    intro hd
    have hA' := hA.of_dvd hp1
    have hn : p ∣ (-1 : ℤ) := Int.modEq_zero_iff_dvd.mp
      (hA'.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
    rcases hp with rfl | rfl <;> norm_num at hn
  have haP : IsCoprime a p := (coprime_two_three hp hAd).mul_left (hc.pow_left)
  obtain ⟨s, t, hst⟩ := haP.pow_right (n := k)
  have hsa : s * a ≡ 1 [ZMOD p ^ k] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨t, by linear_combination -hst⟩
  have hba : T + b ≡ a [ZMOD p ^ r] := by
    have hb' : b ≡ a [ZMOD p ^ r] := (hB.trans hA.symm).mul_right _
    simpa using hT.add hb'
  have hkdiv : p ^ r ∣ p ^ k := pow_dvd_pow _ hk
  have hgoal : 1 ≡ s * (T + b) [ZMOD p ^ r] :=
    ((hba.mul_left s).trans (hsa.of_dvd hkdiv)).symm
  obtain ⟨n, hn⟩ := liftBase_pow hp hr hu hgoal (k - r)
  rw [Nat.add_sub_of_le hk] at hn
  refine ⟨n, ?_⟩
  have hleft := hn.mul_left a
  have hright := hsa.mul_right (T + b)
  rw [one_mul] at hright
  have hres : a * (q ^ M) ^ n ≡ T + b [ZMOD p ^ k] :=
    hleft.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hright)
  have hfinal := hres.sub (Int.ModEq.refl b)
  simpa only [a, b, Nat.mul_add, pow_add, pow_mul, mul_assoc, add_sub_cancel_right] using hfinal

theorem zero_mod_six {x : ℤ} {k : ℕ} (h2 : x ≡ 0 [ZMOD 2 ^ k])
    (h3 : x ≡ 0 [ZMOD 3 ^ k]) : (6 : ℤ) ^ k ∣ x := by
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have h := (hc.pow_left.pow_right).mul_dvd (Int.modEq_zero_iff_dvd.mp h2)
    (Int.modEq_zero_iff_dvd.mp h3)
  simpa [← mul_pow] using h

end MO136188
namespace MO136188

theorem scale_diagonal (C : ℕ) : (scale C C 0 : ℚ) = (6 : ℚ) ^ C := by
  simp only [scale, Units.val_mul, Units.val_zpow_eq_zpow_val, unitTwo, unitThree,
    Units.val_mk0, zpow_zero, mul_one, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [← mul_pow]
  norm_num

theorem scale_clear (a b s : ℤ) (C : ℕ) :
    (scale a b s : ℚ) * 6 ^ C = (scale (a+C) (b+C) s : ℚ) := by
  rw [← scale_diagonal C, ← Units.val_mul, scale_add, add_zero]

theorem approximation {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h2r : LiftBase 2 r (3 ^ blockMod)) (h3s : LiftBase 3 s (2 ^ blockMod))
    (A B D F : ℤ)
    (hA : A ≡ -1 [ZMOD 2 ^ r]) (hB : B ≡ -1 [ZMOD 2 ^ r])
    (hD : D ≡ -1 [ZMOD 3 ^ s]) (hF : F ≡ -1 [ZMOD 3 ^ s])
    (x : ℚ) (hx : x ∈ localized) (N : ℕ) :
    ∃ u v w z : blockScales, ∃ m : ℤ,
      x = A * ((u : ℚˣ) : ℚ) + B * ((v : ℚˣ) : ℚ) +
        D * ((w : ℚˣ) : ℚ) + F * ((z : ℚˣ) : ℚ) + (6 : ℚ) ^ N * m := by
  obtain ⟨n, j, hj⟩ := hx
  have hM := blockMod_pos
  let K : ℕ := n + r + s + N + 1
  let C : ℕ := blockMod * K
  have hKC : K ≤ C := by
    dsimp [C]
    simpa using Nat.mul_le_mul_right K (show 1 ≤ blockMod by omega)
  have hnC : n ≤ C := by dsimp [K] at hKC; omega
  let k := C + N
  have hkr : r ≤ k := by dsimp [K, k] at *; omega
  have hks : s ≤ k := by dsimp [K, k] at *; omega
  let T : ℤ := j * 6 ^ (C - n)
  have hT : x * (6 : ℚ) ^ C = (T : ℚ) := by
    dsimp [T]
    push_cast
    rw [← Nat.add_sub_of_le hnC, pow_add, ← mul_assoc, hj]
    congr 2
    omega
  have hT2 : T ≡ 0 [ZMOD 2 ^ r] := by
    apply Int.modEq_zero_iff_dvd.mpr
    have hle : r ≤ C - n := by dsimp [K] at hKC; omega
    have hd : (2 : ℤ) ^ (C-n) ∣ 6 ^ (C-n) := by
      rw [show (6:ℤ)=2*3 by norm_num, mul_pow]
      exact dvd_mul_right _ _
    exact ((pow_dvd_pow (2:ℤ) hle).trans hd).mul_left _
  have hT3 : T ≡ 0 [ZMOD 3 ^ s] := by
    apply Int.modEq_zero_iff_dvd.mpr
    have hle : s ≤ C - n := by dsimp [K] at hKC; omega
    have hd : (3 : ℤ) ^ (C-n) ∣ 6 ^ (C-n) := by
      rw [show (6:ℤ)=3*2 by norm_num, mul_pow]
      exact dvd_mul_right _ _
    exact ((pow_dvd_pow (3:ℤ) hle).trans hd).mul_left _
  have hc : IsCoprime (2:ℤ) 3 := ⟨-1, 1, by norm_num⟩
  obtain ⟨i, hi⟩ := two_term_residue (Or.inl rfl) hc.symm hr h2r hT2 hA hB hkr
  obtain ⟨l, hl⟩ := two_term_residue (Or.inr rfl) hc hs h3s hT3 hD hF hks
  let P := A * (3 : ℤ) ^ (blockMod * (k+i)) - B * 3 ^ (blockMod*k)
  let Q := D * (2 : ℤ) ^ (blockMod * (k+l)) - F * 2 ^ (blockMod*k)
  have hle (e : ℕ) : k ≤ blockMod * (k + e) :=
    (Nat.le_add_right _ _).trans (by simpa using Nat.mul_le_mul_right (k+e) (show 1 ≤ blockMod by omega))
  have hQ : Q ≡ 0 [ZMOD 2 ^ k] := Int.modEq_zero_iff_dvd.mpr
    (dvd_sub ((pow_dvd_pow _ (hle l)).mul_left _) ((pow_dvd_pow _ (by simpa using hle 0)).mul_left _))
  have hP : P ≡ 0 [ZMOD 3 ^ k] := Int.modEq_zero_iff_dvd.mpr
    (dvd_sub ((pow_dvd_pow _ (hle i)).mul_left _) ((pow_dvd_pow _ (by simpa using hle 0)).mul_left _))
  have hd := zero_mod_six
    (by simpa using (Int.ModEq.refl T).sub (hi.add hQ))
    (by simpa using (Int.ModEq.refl T).sub (hP.add hl))
  obtain ⟨m, hm⟩ := hd
  have hm' : (T : ℚ) - (P : ℚ) - (Q : ℚ) = (6 : ℚ) ^ C * 6 ^ N * m := by
    have h : (T : ℚ) - ((P + Q : ℤ) : ℚ) = (6 : ℚ)^k * m := by exact_mod_cast hm
    push_cast at h
    dsimp only [k] at h
    rw [pow_add] at h
    linear_combination h
  let u := scale (blockMod * -(K : ℤ)) (blockMod * ((k+i : ℕ) - (K : ℤ))) 0
  let v := scale (blockMod * -(K : ℤ)) (blockMod * ((k : ℤ) - (K : ℤ))) 1
  let w := scale (blockMod * ((k+l : ℕ) - (K : ℤ))) (blockMod * -(K : ℤ)) 0
  let z := scale (blockMod * ((k : ℤ) - (K : ℤ))) (blockMod * -(K : ℤ)) 1
  have hCeq : (C : ℤ) = (blockMod : ℤ) * (K : ℤ) := by simp [C]
  have hneg : (blockMod : ℤ)*-(K : ℤ) + (C : ℤ) = 0 := by rw [hCeq]; ring
  have hcancel (a : ℕ) : (blockMod : ℤ)*((a : ℤ) - (K : ℤ)) + (C : ℤ) = ↑(blockMod*a) := by
    rw [hCeq, Nat.cast_mul]
    ring
  have hu : (u : ℚ) * 6 ^ C = ((3 : ℤ) ^ (blockMod * (k+i)) : ℤ) := by
    dsimp only [u]
    rw [scale_clear, hneg, hcancel]
    simp [scale, unitThree, Units.val_zpow_eq_zpow_val]
    rw [← Nat.cast_add, ← Nat.cast_mul, zpow_natCast]
  have hv : (v : ℚ) * 6 ^ C = -(((3 : ℤ) ^ (blockMod * k) : ℤ) : ℚ) := by
    dsimp only [v]
    rw [scale_clear, hneg, hcancel]
    simp [scale, unitThree, Units.val_zpow_eq_zpow_val]
    rw [← Nat.cast_mul, zpow_natCast]
  have hw : (w : ℚ) * 6 ^ C = ((2 : ℤ) ^ (blockMod * (k+l)) : ℤ) := by
    dsimp only [w]
    rw [scale_clear, hneg, hcancel]
    simp [scale, unitTwo, Units.val_zpow_eq_zpow_val]
    rw [← Nat.cast_add, ← Nat.cast_mul, zpow_natCast]
  have hz : (z : ℚ) * 6 ^ C = -(((2 : ℤ) ^ (blockMod * k) : ℤ) : ℚ) := by
    dsimp only [z]
    rw [scale_clear, hneg, hcancel]
    simp [scale, unitTwo, Units.val_zpow_eq_zpow_val]
    rw [← Nat.cast_mul, zpow_natCast]
  refine ⟨⟨u, blockScales_mem _ _ _⟩, ⟨v, blockScales_mem _ _ _⟩,
    ⟨w, blockScales_mem _ _ _⟩, ⟨z, blockScales_mem _ _ _⟩, m, ?_⟩
  change x = A * (u : ℚ) + B * (v : ℚ) + D * (w : ℚ) + F * (z : ℚ) + 6 ^ N * m
  apply mul_right_cancel₀ (pow_ne_zero C (by norm_num : (6:ℚ) ≠ 0))
  rw [hT]
  calc
    (T : ℚ) = A * ((u : ℚ)*6^C) + B * ((v : ℚ)*6^C) +
        D * ((w : ℚ)*6^C) + F * ((z : ℚ)*6^C) + 6^C*6^N*m := by
      rw [hu, hv, hw, hz]
      dsimp only [P,Q] at hm'
      push_cast at hm' ⊢
      linear_combination hm'
    _ = _ := by ring

end MO136188
/- Ordered sublists retain their products by assigning zero exponents to
   discarded factors. A shortest suitable prefix supplies each triple. -/

namespace MO136188

variable {G : Type*} [Group G]

inductive PowWord : List G → G → Prop
  | nil : PowWord [] 1
  | cons (g : G) (m : ℤ) {l : List G} {x : G} (h : PowWord l x) : PowWord (g::l) (g^m*x)

theorem PowWord.single (g : G) (m : ℤ) : PowWord [g] (g^m) := by
  simpa using PowWord.cons g m PowWord.nil

theorem PowWord.append {l k : List G} {x y : G} (h : PowWord l x) (h' : PowWord k y) :
    PowWord (l++k) (x*y) := by
  induction h with
  | nil => simpa using h'
  | cons g m h ih => simpa [mul_assoc] using PowWord.cons g m ih

theorem PowWord.sublist {l k : List G} {x : G} (h : l.Sublist k) (hx : PowWord l x) :
    PowWord k x := by
  induction h generalizing x with
  | slnil => exact hx
  | cons a h ih => simpa using PowWord.cons a 0 (ih hx)
  | cons_cons a h ih =>
    cases hx with
    | cons _ m hx' => exact PowWord.cons _ m (ih hx')

theorem PowWord.ofFn {n : ℕ} (f : Fin n → G) {x : G} (h : PowWord (List.ofFn f) x) :
    ∃ e : Fin n → ℤ, (List.ofFn (fun i => f i ^ e i)).prod = x := by
  induction n generalizing x with
  | zero =>
    rw [List.ofFn_zero] at h
    cases h
    exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    rw [List.ofFn_succ] at h
    cases h with
    | cons _ m h' =>
      obtain ⟨e, he⟩ := ih _ h'
      exact ⟨Fin.cons m e, by simp [List.ofFn_succ, he]⟩

theorem fg_of_allOrders (h : OMA.S_mo_136188.AllOrders G) : Group.FG G := by
  obtain ⟨n,g,h⟩ := h
  refine Group.fg_iff.mpr ⟨Set.range g, top_unique (fun x _ => ?_), Set.finite_range _⟩
  obtain ⟨e, rfl⟩ := h (Equiv.refl _) x
  apply Subgroup.list_prod_mem
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact (Subgroup.closure (Set.range g)).zpow_mem
    (Subgroup.subset_closure (Set.mem_range_self i)) _

end MO136188

namespace MO136188

variable {α β : Type*}

abbrev Triple (β : Type*) := β × β × β

def Triple.entries (v : Triple β) : List β := [v.1, v.2.1, v.2.2]

theorem first_prefix {P : List β → Prop} {l : List β} (h0 : ¬ P []) (h : P l) :
    ∃ p a q, l = p ++ a :: q ∧ ¬ P p ∧ P (p ++ [a]) := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact (h0 h).elim
  | append_singleton l a ih =>
    by_cases hl : P l
    · obtain ⟨p, b, q, hl', hh, ht⟩ := ih hl
      exact ⟨p, b, q ++ [a], by simp [hl', List.append_assoc], hh, ht⟩
    · exact ⟨l, a, [], rfl, hl, h⟩

section

variable [DecidableEq α]

def colorCount (color : β → α) (c : α) (l : List β) : ℕ :=
  (l.filter fun b => decide (color b = c)).length

@[simp] theorem colorCount_nil (color : β → α) (c : α) : colorCount color c [] = 0 := rfl

@[simp] theorem colorCount_append (color : β → α) (c : α) (l₁ l₂ : List β) :
    colorCount color c (l₁ ++ l₂) = colorCount color c l₁ + colorCount color c l₂ := by
  simp [colorCount]

@[simp] theorem colorCount_cons (color : β → α) (c : α) (a : β) (l : List β) :
    colorCount color c (a :: l) = (if color a = c then 1 else 0) + colorCount color c l := by
  by_cases h : color a = c <;> simp [colorCount, h, Nat.add_comm]

theorem choose_triples (color : β → α) (m : ℕ) (T : Finset α) (l : List β)
    (hT : m ≤ T.card) (hl : ∀ c ∈ T, 2*m+1 ≤ colorCount color c l) :
    ∃ B : List (Triple β), B.length = m ∧ (B.map fun t => color t.1).Nodup ∧
      (∀ t ∈ B, color t.1 ∈ T ∧ color t.2.1 = color t.1 ∧ color t.2.2 = color t.1) ∧
      (B.flatMap Triple.entries).Sublist l := by
  classical
  induction m generalizing T l with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp, List.nil_sublist _⟩
  | succ m ih =>
    let P (v : List β) := ∃ c ∈ T, 3 ≤ colorCount color c v
    have h0 : ¬ P [] := by simp [P, colorCount]
    have hP : P l := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      exact ⟨c, hc, by have hc' := hl c hc; omega⟩
    obtain ⟨p, a, q, rfl, hp, c, hcT, hc⟩ := first_prefix h0 hP
    have hv (d : α) (hd : d ∈ T) : colorCount color d p ≤ 2 := by
      by_contra! h
      exact hp ⟨d, hd, by omega⟩
    change 3 ≤ colorCount color c (p ++ [a]) at hc
    simp only [colorCount_append, colorCount_cons, colorCount_nil, add_zero] at hc
    have hac : color a = c := by
      have hh := hv c hcT
      by_contra hn
      simp [hn] at hc
      exact (by omega : False)
    have hc2 : colorCount color c p = 2 := by
      have hh := hv c hcT
      simp [hac] at hc
      omega
    let p' := p.filter fun b => decide (color b = c)
    have h2 : p'.length = 2 := hc2
    have hex (w : List β) (hw : w.length = 2) : ∃ u v, w = [u,v] := by
      cases w with
      | nil => simp at hw
      | cons u t =>
        cases t with
        | nil => simp at hw
        | cons v w =>
          have hnil : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
          exact ⟨u,v,by simp [hnil]⟩
    obtain ⟨u,v,huv⟩ := hex p' h2
    have huc : color u = c := by
      have hu : u ∈ p' := by simp [huv]
      simpa [p'] using (List.mem_filter.mp hu).2
    have hvc : color v = c := by
      have h : v ∈ p' := by simp [huv]
      simpa [p'] using (List.mem_filter.mp h).2
    have htail (d : α) (hd : d ∈ T.erase c) : 2*m+1 ≤ colorCount color d q := by
      have hdn := (Finset.mem_erase.mp hd).1
      have hdT := (Finset.mem_erase.mp hd).2
      have hh := hl d hdT
      simp only [colorCount_append, colorCount_cons, hac, Ne.symm hdn, if_false, zero_add] at hh
      have hdp := hv d hdT
      omega
    have hcard : m ≤ (T.erase c).card := by rw [Finset.card_erase_of_mem hcT]; omega
    obtain ⟨B, hB, hBn, hBc, hsub⟩ := ih (T.erase c) q hcard htail
    refine ⟨(u,v,a)::B, by simp [hB], ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons, hBn, and_true, huc]
      rintro hmem
      obtain ⟨t, ht, ht'⟩ := List.mem_map.mp hmem
      exact (Finset.mem_erase.mp (hBc t ht).1).1 ht'
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨huc ▸ hcT, hvc.trans huc.symm, hac.trans huc.symm⟩
      · obtain ⟨h1,h2,h3⟩ := hBc t ht
        exact ⟨(Finset.mem_erase.mp h1).2,h2,h3⟩
    · have hp' : [u,v].Sublist p := by
        rw [← huv]
        exact List.filter_sublist
      simpa [Triple.entries, List.cons_append] using hp'.append (hsub.cons_cons a)

end

def pack (u : List β × Option α) : List (α ⊕ β) := u.1.map Sum.inr ++ u.2.toList.map Sum.inl

def isSpecial : α ⊕ β → Bool
  | .inl _ => true
  | .inr _ => false

theorem split_special (l : List (α ⊕ β)) :
    ∃ C : List (List β × Option α), C.flatMap pack = l ∧
      C.length = (l.filter isSpecial).length + 1 := by
  induction l with
  | nil => exact ⟨[([], none)], rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨C, rfl, hc⟩ := ih
    rcases a with a | b
    · refine ⟨([], some a)::C, rfl, ?_⟩
      change C.length + 1 = ((Sum.inl a :: C.flatMap pack).filter isSpecial).length + 1
      simp only [List.filter_cons, isSpecial, if_true, List.length_cons]
      omega
    · cases C with
      | nil => simp at hc
      | cons v C =>
        obtain ⟨v,o⟩ := v
        refine ⟨(b::v,o)::C, rfl, ?_⟩
        change C.length + 1 =
          ((Sum.inr b :: ((v,o)::C).flatMap pack).filter isSpecial).length + 1
        simpa only [List.filter_cons, isSpecial, Bool.false_eq_true, if_false, List.length_cons] using hc

end MO136188
/- Five centers produce four independent terms from the successive
   differences of centers. -/
namespace MO136188

def center (E : ℕ) (c : Fin 20) : ℤ := (6 : ℤ) ^ (E * c.val)

theorem center_mem (E : ℕ) (c : Fin 20) : (center E c : ℚ) ∈ localized := localized_int _

theorem normalize_difference_of_lt {E r s : ℕ} (hE : blockMod ∣ E) (hr : r ≤ E) (hs : s ≤ E)
    {i j : Fin 20} (hij : i < j) :
    ∃ d : ℤ, ∃ u : blockScales,
      (center E j : ℚ) - (center E i : ℚ) = d * ((u : ℚˣ) : ℚ) ∧
      d ≡ -1 [ZMOD 2 ^ r] ∧ d ≡ -1 [ZMOD 3 ^ s] := by
  let C := E * i.val
  let N := E * (j.val - i.val)
  let d : ℤ := 6 ^ N - 1
  have hn : E ≤ N := by
    have hj : i.val < j.val := hij
    exact le_mul_of_one_le_right (Nat.zero_le E) (show 1 ≤ j.val - i.val by omega)
  have hC : E * j.val = C + N := by
    have hj : i.val ≤ j.val := Nat.le_of_lt hij
    dsimp [C,N]
    rw [← Nat.mul_add, Nat.add_sub_of_le hj]
  have hm : scale C C 0 ∈ blockScales := by
    obtain ⟨b, hb⟩ := hE
    refine ⟨(b*i.val : ℕ), (b*i.val : ℕ), 0, ?_⟩
    push_cast
    simp [C, hb, Nat.cast_mul, mul_assoc]
  refine ⟨d, ⟨scale C C 0, hm⟩, ?_, ?_, ?_⟩
  · rw [scale_diagonal]
    change (((6 : ℤ) ^ (E*j.val) : ℤ) : ℚ) - (((6 : ℤ) ^ C : ℤ) : ℚ) = (d : ℚ) * 6 ^ C
    rw [hC]
    dsimp [d]
    push_cast
    rw [pow_add]
    ring
  · have h : (2 : ℤ)^r ∣ 6^N := (pow_dvd_pow _ (hr.trans hn)).trans (by
      rw [show (6:ℤ)=2*3 by norm_num, mul_pow]
      exact dvd_mul_right _ _)
    simpa [d] using (Int.modEq_zero_iff_dvd.mpr h).sub (Int.ModEq.refl (1:ℤ))
  · have h : (3 : ℤ)^s ∣ 6^N := (pow_dvd_pow _ (hs.trans hn)).trans (by
      rw [show (6:ℤ)=3*2 by norm_num, mul_pow]
      exact dvd_mul_right _ _)
    simpa [d] using (Int.modEq_zero_iff_dvd.mpr h).sub (Int.ModEq.refl (1:ℤ))

theorem normalize_difference {E r s : ℕ} (hE : blockMod ∣ E) (hr : r ≤ E) (hs : s ≤ E)
    {i j : Fin 20} (hij : i ≠ j) :
    ∃ d : ℤ, ∃ u : blockScales,
      (center E j : ℚ) - (center E i : ℚ) = d * ((u : ℚˣ) : ℚ) ∧
      d ≡ -1 [ZMOD 2 ^ r] ∧ d ≡ -1 [ZMOD 3 ^ s] := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact normalize_difference_of_lt hE hr hs hij
  · obtain ⟨d,u,hu,h2,h3⟩ := normalize_difference_of_lt hE hr hs hji
    have hneg : (-1 : ℚˣ) ∈ blockScales := by simpa [scale] using blockScales_mem 0 0 1
    refine ⟨d, ⟨(-1 : ℚˣ) * u.val, blockScales.mul_mem hneg u.property⟩, ?_, h2,h3⟩
    change (center E j : ℚ) - (center E i : ℚ) = d * (↑((-1 : ℚˣ) * u.val) : ℚ)
    simp only [Units.val_mul, Units.val_neg, Units.val_one]
    linarith

theorem translate_zpow_val (z : ℤ) :
    translate (Multiplicative.ofAdd (1 : ℚ)) ^ z = translate (Multiplicative.ofAdd (z : ℚ)) := by
  rw [← map_zpow]
  congr 1
  change Multiplicative.ofAdd (z • (1 : ℚ)) = Multiplicative.ofAdd (z : ℚ)
  simp

theorem centered_bias (c : ℚ) (u : ℚˣ) : centered c u = ⟨c - (u : ℚ) * c, u⟩ := by
  apply Affine.ext
  · change (1-(u:ℚ))*c = c-u*c
    ring
  · rfl

theorem mul_centered_advance (x c d : ℚ) (u v : ℚˣ) :
    (⟨x - (u : ℚ)*c, u⟩ : Affine) * centered d (u⁻¹*v) =
      ⟨x + (u : ℚ)*(d-c) - (v : ℚ)*d, v⟩ := by
  have h : u * (u⁻¹*v) = v := by simp
  apply Affine.ext
  · simp only [offset_mul, offset_centered]
    change x - (u:ℚ)*c + (u:ℚ)*((1-(↑(u⁻¹*v):ℚ))*d) = _
    rw [← mul_assoc (u:ℚ), mul_sub, mul_one, ← Units.val_mul, h]
    change x - (u:ℚ)*c + ((u:ℚ)-(v:ℚ))*d = _
    ring
  · simp [h]

theorem list_three {α : Type*} (l : List α) (h : l.length = 3) : ∃ a b c, l = [a,b,c] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        have : l = [] := List.length_eq_zero_iff.mp (by simpa using h)
        exact ⟨a,b,c,by simp [this]⟩

theorem list_five {α : Type*} (l : List α) (h : l.length = 5) : ∃ a b c d e, l = [a,b,c,d,e] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      obtain ⟨c,d,e,rfl⟩ := list_three l (by simp at h; omega)
      exact ⟨a,b,c,d,e,rfl⟩

theorem PowWord.eval {G : Type*} [Group G] {α : Type*} (l : List α) (g : α → G) (e : α → ℤ) :
    PowWord (l.map g) ((l.map fun i => g i ^ e i).prod) := by
  induction l with
  | nil => exact PowWord.nil
  | cons i l ih => exact PowWord.cons _ _ ih

def ordinary (E : ℕ) (a : Fin 20 × Fin 44) : Affine :=
  centered (center E a.1 : ℚ) (direction a.2)

theorem powWord_triple (E : ℕ) (T : Triple (Fin 20 × Fin 44))
    (hn : T.entries.Nodup) (h1 : T.2.1.1 = T.1.1) (h2 : T.2.2.1 = T.1.1)
    {u : ℚˣ} (hu : u ∈ blockScales) :
    PowWord (T.entries.map (ordinary E)) (centered (center E T.1.1 : ℚ) u) := by
  rcases T with ⟨⟨f,i⟩,⟨g,j⟩,⟨h,k⟩⟩
  dsimp at h1 h2
  subst g h
  have hN : ([i,j,k] : List (Fin 44)).Nodup := by simpa [Triple.entries] using hn
  let l := [i,j,k].mergeSort (fun a b => decide (a ≤ b))
  have hp : l.Perm [i,j,k] := List.mergeSort_perm _ _
  have hl : l.length = 3 := by simpa using hp.length_eq
  have hs : l.Pairwise (· ≤ ·) := by
    simpa [l] using List.pairwise_mergeSort
      (le := fun a b : Fin 44 => decide (a ≤ b))
      (by intro a b c hab hbc; simpa using (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) : a ≤ c))
      (by intro a b; simp [le_total]) [i,j,k]
  obtain ⟨a,b,c,hl'⟩ := list_three l hl
  have hnd := hp.nodup_iff.mpr hN
  rw [hl'] at hs hnd
  have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
  have hab' : a ≠ b := fun hab => (List.nodup_cons.mp hnd).1 (by simp [hab])
  have hac' : a ≠ c := fun hac => (List.nodup_cons.mp hnd).1 (by simp [hac])
  have hbc' : b ≠ c := fun hbc => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [hbc])
  obtain ⟨x,y,z,hxyz⟩ := triple_dir (lt_of_le_of_ne hab hab') (lt_of_le_of_ne hbc hbc') hu
  let e (j : Fin 44) : ℤ := if j = a then x else if j = b then y else z
  have he : ((l.map fun j => direction j ^ e j).prod) = u := by
    rw [hl']
    simpa [e, Ne.symm hab', Ne.symm hac', Ne.symm hbc', mul_assoc] using hxyz
  have hprod : (([i,j,k].map fun j => direction j ^ e j).prod) = u :=
    ((hp.map (fun j => direction j ^ e j)).prod_eq).symm.trans he
  let c₀ := (center E f : ℚ)
  have hlprod : (([i,j,k].map fun j => (centered c₀ (direction j)) ^ e j).prod) = centered c₀ u := by
    simp only [← map_zpow]
    change (([i,j,k].map (fun j => direction j ^ e j)).map (centered c₀)).prod = centered c₀ u
    rw [← map_list_prod, hprod]
  have hw := PowWord.eval [i,j,k] (fun j => centered c₀ (direction j)) e
  rw [hlprod] at hw
  exact hw

end MO136188
namespace MO136188

abbrev OrdinaryLabel := Fin 20 × Fin 44

def blockFactors (E : ℕ) (l : List (Triple OrdinaryLabel)) (v : List blockScales) : List Affine :=
  l.zipWith (fun t u => centered (center E t.1.1 : ℚ) u.val) v

theorem powWord_blocks (E : ℕ) (l : List (Triple OrdinaryLabel)) (v : List blockScales)
    (hlen : l.length = v.length) (hnd : (l.flatMap Triple.entries).Nodup)
    (hc : ∀ t ∈ l, t.2.1.1 = t.1.1 ∧ t.2.2.1 = t.1.1) :
    PowWord ((l.flatMap Triple.entries).map (ordinary E)) (blockFactors E l v).prod := by
  induction l generalizing v with
  | nil => exact PowWord.nil
  | cons t l ih =>
    cases v with
    | nil => simp at hlen
    | cons u v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      have ht := hc t (by simp)
      have hW := powWord_triple E t hnd.1 ht.1 ht.2 u.property
      have hV := ih v hlen hnd.2.1 (fun t ht => hc t (by simp [ht]))
      simpa [blockFactors, List.map_append] using hW.append hV

theorem five_centered (a b c d e : ℚ) (u v w z eta : ℚˣ) :
    (((centered a u * centered b (u⁻¹*v)) * centered c (v⁻¹*w)) * centered d (w⁻¹*z)) *
      centered e (z⁻¹*eta) =
    ⟨a + (u:ℚ)*(b-a) + (v:ℚ)*(c-b) + (w:ℚ)*(d-c) + (z:ℚ)*(e-d) - (eta:ℚ)*e, eta⟩ := by
  rw [centered_bias a u, mul_centered_advance, mul_centered_advance, mul_centered_advance,
    mul_centered_advance]

theorem solve_centered (E r s : ℕ) (hE : blockMod ∣ E) (hEr : r ≤ E) (hEs : s ≤ E)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (h2r : LiftBase 2 r (3^blockMod)) (h3s : LiftBase 3 s (2^blockMod))
    (l : List (Triple OrdinaryLabel)) (hlen : l.length = 5) (hnc : (l.map fun t => t.1.1).Nodup)
    (hnd : (l.flatMap Triple.entries).Nodup)
    (hc : ∀ t ∈ l, t.2.1.1 = t.1.1 ∧ t.2.2.1 = t.1.1)
    (eta : blockScales) (x : ℚ) (hx : x ∈ localized) (rho : supportedUnit) :
    ∃ f : Affine, ∃ m : ℤ, PowWord ((l.flatMap Triple.entries).map (ordinary E)) f ∧
      f.slope = eta.val ∧ f.offset = x - ((rho : ℚˣ) : ℚ)*m := by
  obtain ⟨a,b,c,d,e,rfl⟩ := list_five l hlen
  have hnab : a.1.1 ≠ b.1.1 := fun h => (List.nodup_cons.mp hnc).1 (by simp [h])
  have hnbc : b.1.1 ≠ c.1.1 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnc).2).1 (by simp [h])
  have hncd : c.1.1 ≠ d.1.1 := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnc).2).2).1 (by simp [h])
  have hnde : d.1.1 ≠ e.1.1 := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnc).2).2).2).1 (by simp [h])
  obtain ⟨A,u,hA,hA2,-⟩ := normalize_difference hE hEr hEs hnab
  obtain ⟨B,v,hB,hB2,-⟩ := normalize_difference hE hEr hEs hnbc
  obtain ⟨D,w,hD,-,hD3⟩ := normalize_difference hE hEr hEs hncd
  obtain ⟨F,z,hF,-,hF3⟩ := normalize_difference hE hEr hEs hnde
  have he := slopeGroup_supported (show eta.val ∈ slopeGroup by
    obtain ⟨a,b,s,he⟩ := eta.property
    rw [he]
    exact scale_mem _ _ _)
  let X := x - (center E a.1.1 : ℚ) + ((eta : ℚˣ) : ℚ) * (center E e.1.1 : ℚ)
  have hX : X ∈ localized := localized.add_mem (localized.sub_mem hx (center_mem E _))
    (localized.mul_mem he.1 (center_mem E _))
  have hR : (↑rho.val⁻¹ : ℚ) ∈ localized := rho.property.2
  obtain ⟨N,k,hk⟩ := hR
  obtain ⟨U,V,W,Z,m,hm⟩ := approximation hr hs h2r h3s A B D F hA2 hB2 hD3 hF3 X hX N
  let u' : blockScales := U * u⁻¹
  let v' : blockScales := V * v⁻¹
  let w' : blockScales := W * w⁻¹
  let z' : blockScales := Z * z⁻¹
  let factors := [u', u'⁻¹*v', v'⁻¹*w', w'⁻¹*z', z'⁻¹*eta]
  let f := (blockFactors E [a,b,c,d,e] factors).prod
  have hWord := powWord_blocks E [a,b,c,d,e] factors (by rfl) hnd hc
  have hup : u'.val * u.val = U.val := by change (U.val * u.val⁻¹) * u.val = U.val; simp
  have hvp : v'.val * v.val = V.val := by change (V.val * v.val⁻¹) * v.val = V.val; simp
  have hwp : w'.val * w.val = W.val := by change (W.val * w.val⁻¹) * w.val = W.val; simp
  have hzp : z'.val * z.val = Z.val := by change (Z.val * z.val⁻¹) * z.val = Z.val; simp
  have hU : (u'.val : ℚ) * ((center E b.1.1 : ℚ)-(center E a.1.1 : ℚ)) = (A:ℚ) * (U.val:ℚ) := by
    rw [hA, mul_left_comm, ← Units.val_mul, hup]
  have hV : (v'.val : ℚ) * ((center E c.1.1 : ℚ)-(center E b.1.1 : ℚ)) = (B:ℚ) * (V.val:ℚ) := by
    rw [hB, mul_left_comm, ← Units.val_mul, hvp]
  have hW : (w'.val : ℚ) * ((center E d.1.1 : ℚ)-(center E c.1.1 : ℚ)) = (D:ℚ) * (W.val:ℚ) := by
    rw [hD, mul_left_comm, ← Units.val_mul, hwp]
  have hZ : (z'.val : ℚ) * ((center E e.1.1 : ℚ)-(center E d.1.1 : ℚ)) = (F:ℚ) * (Z.val:ℚ) := by
    rw [hF, mul_left_comm, ← Units.val_mul, hzp]
  have hf : f = ⟨(center E a.1.1 : ℚ) + A*(U.val:ℚ) + B*(V.val:ℚ) + D*(W.val:ℚ) + F*(Z.val:ℚ) -
      (eta.val:ℚ)*(center E e.1.1 : ℚ), eta.val⟩ := by
    have h := five_centered (center E a.1.1 : ℚ) (center E b.1.1 : ℚ)
      (center E c.1.1 : ℚ) (center E d.1.1 : ℚ) (center E e.1.1 : ℚ)
      u'.val v'.val w'.val z'.val eta.val
    rw [hU,hV,hW,hZ] at h
    simpa [f, blockFactors, factors, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using h
  have hmul : (rho.val : ℚ) * (k : ℚ) = 6^N := by
    rw [← hk, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  refine ⟨f,k*m,hWord,by rw [hf],?_⟩
  rw [hf]
  change _ = x - (rho.val : ℚ) * ((k*m : ℤ) : ℚ)
  push_cast
  rw [← mul_assoc, hmul]
  dsimp [X] at hm
  linarith

end MO136188
namespace MO136188

abbrev Label := Fin 3 ⊕ (Fin 20 × Fin 44)

def specialLabels : List Label → List (Fin 3)
  | [] => []
  | Sum.inl i :: l => i :: specialLabels l
  | Sum.inr _ :: l => specialLabels l

theorem specialLabels_map (l : List Label) : (specialLabels l).map Sum.inl = l.filter isSpecial := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [specialLabels, List.filter_cons, isSpecial, ih]

theorem special_mem (l : List Label) (i : Fin 3) :
    i ∈ specialLabels l ↔ Sum.inl i ∈ l := by
  induction l with
  | nil => simp [specialLabels]
  | cons x l ih => cases x <;> simp [specialLabels, ih]

theorem special_perm (l : List Label) (hl : l.Nodup) (ha : ∀ i : Label, i ∈ l) :
    (specialLabels l).Perm [0,1,2] := by
  have hN : (specialLabels l).Nodup := List.Nodup.of_map (f := Sum.inl) (by
    rw [specialLabels_map]
    exact hl.filter _)
  apply List.perm_iff_count.mpr
  intro i
  rw [List.count_eq_one_of_mem hN ((special_mem l i).mpr (ha _)),
    List.count_eq_one_of_mem (by decide : ([0,1,2] : List (Fin 3)).Nodup) (by fin_cases i <;> decide)]

def hasColor (c : Fin 20) : Label → Bool
  | .inl _ => false
  | .inr a => decide (a.1 = c)

theorem total_color_count (l : List Label) (hl : l.Nodup) (ha : ∀ i : Label, i ∈ l) (c : Fin 20) :
    (l.filter (hasColor c)).length = 44 := by
  let f (i : Fin 44) : Label := .inr (c,i)
  have hf : Function.Injective f := by intro i j h; simpa [f] using h
  have he : (l.filter (hasColor c)).toFinset = Finset.univ.image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    cases x with
    | inl x => simp [hasColor, f]
    | inr a =>
      rcases a with ⟨j,i⟩
      simp only [hasColor, ha, true_and, decide_eq_true_eq, f, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨i,h.symm,rfl⟩
      · rintro ⟨_,h,_⟩; exact h.symm
  rw [← List.toFinset_card_of_nodup (hl.filter _), he, Finset.card_image_of_injective _ hf]
  simp

theorem packed_color_count (c : Fin 20) (p : List (Fin 20 × Fin 44) × Option (Fin 3)) :
    ((pack p).filter (hasColor c)).length = colorCount Prod.fst c p.1 := by
  rcases p with ⟨l,o⟩
  have h (l : List (Fin 20 × Fin 44)) :
      ((l.map Sum.inr).filter (hasColor c)).length = colorCount Prod.fst c l := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases ha : a.1 = c <;> simp [hasColor, ha, ih, Nat.add_comm]
  cases o <;> simp [pack, hasColor, h]

theorem choose_center_chunk (l : List Label) (hl : l.Nodup) (ha : ∀ i : Label, i ∈ l) :
    ∃ (pre : List Label) (mid : List (Fin 20 × Fin 44)) (post : List Label) (T : Finset (Fin 20)),
      l = pre ++ mid.map Sum.inr ++ post ∧
      5 ≤ T.card ∧ ∀ c ∈ T, 11 ≤ colorCount Prod.fst c mid := by
  classical
  obtain ⟨C, hC, hlen⟩ := split_special l
  have hs := (special_perm l hl ha).length_eq
  rw [← specialLabels_map, List.length_map, hs] at hlen
  have hlen' : C.length = 4 := hlen
  have hfor (c : Fin 20) : ∃ i : Fin C.length, 11 ≤ colorCount Prod.fst c (C.get i).1 := by
    by_contra hn
    have hb (p : List (Fin 20 × Fin 44) × Option (Fin 3)) (hp : p ∈ C) :
        colorCount Prod.fst c p.1 ≤ 10 := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact Nat.le_of_lt_succ (lt_of_not_ge (fun h => hn ⟨i,h⟩))
    have hbound : ((C.flatMap pack).filter (hasColor c)).length ≤ 10*C.length := by
      clear hlen' hlen hn hC
      induction C with
      | nil => simp
      | cons d L ih =>
        have ih' := ih (fun p hp => hb p (by simp [hp]))
        have hd := hb d (by simp)
        simp only [List.flatMap_cons, List.filter_append, List.length_append, packed_color_count,
          List.length_cons]
        omega
    rw [hC, total_color_count l hl ha c, hlen'] at hbound
    omega
  choose f hf using hfor
  obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 20))) (t := (Finset.univ : Finset (Fin C.length)))
    (f := f) (n := 5) (by simp)
    (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (by simp [hlen'])
  let T := Finset.univ.filter (fun c => f c = i)
  have hT : 5 ≤ T.card := hi
  have hgood (c : Fin 20) (hc : c ∈ T) : 11 ≤ colorCount Prod.fst c (C.get i).1 := by
    have hfi : f c = i := (Finset.mem_filter.mp hc).2
    simpa [hfi] using hf c
  obtain ⟨P,Q,hP,-⟩ := List.eq_append_cons_of_mem (List.get_mem C i)
  refine ⟨P.flatMap pack, (C.get i).1,
    (C.get i).2.toList.map Sum.inl ++ Q.flatMap pack, T, ?_, hT, hgood⟩
  have hCP : C.flatMap pack = P.flatMap pack ++ pack (C.get i) ++ Q.flatMap pack := by
    conv_lhs => rw [hP]
    simp [List.flatMap_append, List.append_assoc]
  rw [← hC, hCP]
  simp [pack, List.append_assoc]

theorem only_specials_sublist (l : List Label) : ((specialLabels l).map Sum.inl).Sublist l := by
  rw [specialLabels_map]
  exact List.filter_sublist

theorem specialLabels_append (l r : List Label) :
    specialLabels (l++r) = specialLabels l ++ specialLabels r := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [specialLabels, ih]

theorem specials_of_split (pre post : List Label) (mid : List (Fin 20 × Fin 44)) :
    specialLabels (pre ++ mid.map Sum.inr ++ post) = specialLabels pre ++ specialLabels post := by
  have hm : specialLabels (mid.map Sum.inr) = [] := by
    induction mid with
    | nil => rfl
    | cons a mid ih => exact ih
  simp [specialLabels_append, hm]

end MO136188
/- A chain of successive sixth roots of an infinite-order element survives
   passage to finite-index subgroups and through cyclic quotients. -/

namespace MO136188

open OMA.S_mo_136188

variable {G : Type*} [Group G]

def SixthChain (H : Subgroup G) : Prop :=
  ∃ x : ℕ → G, (∀ n, x n ∈ H) ∧ (∀ n, x (n + 1) ^ 6 = x n) ∧
    (∀ m : ℕ, 0 < m → x 0 ^ m ≠ 1)

theorem sixthChain_of_pow {H : Subgroup G} (x : ℕ → G)
    (hs : ∀ n, x (n + 1) ^ 6 = x n) (hx : ∀ m : ℕ, 0 < m → x 0 ^ m ≠ 1)
    (m : ℕ) (hm : 0 < m) (hmem : ∀ n, x n ^ m ∈ H) : SixthChain H := by
  refine ⟨fun n => x n ^ m, hmem, ?_, ?_⟩
  · intro n
    rw [← pow_mul, mul_comm, pow_mul, hs]
  · intro k hk
    rw [← pow_mul]
    exact hx _ (Nat.mul_pos hm hk)

theorem sixthChain_finiteIndex {H : Subgroup G} [H.FiniteIndex]
    (h : SixthChain (⊤ : Subgroup G)) : SixthChain H := by
  obtain ⟨x, -, hs, hx⟩ := h
  exact sixthChain_of_pow x hs hx H.normalCore.index
    (Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp inferInstance))
    (fun n => H.normalCore_le (H.normalCore.pow_index_mem (x n)))

theorem sixthChain_pow (x : ℕ → G) (h : ∀ n, x (n + 1) ^ 6 = x n) (n k : ℕ) :
    x (n + k) ^ (6 ^ k) = x n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, h, ih]

theorem cyclic_chain_exponent [IsCyclic G] (x : ℕ → G)
    (h : ∀ n, x (n + 1) ^ 6 = x n) : ∃ m : ℕ, 0 < m ∧ ∀ n, x n ^ m = 1 := by
  classical
  cases finite_or_infinite G with
  | inl hf =>
    letI := hf
    exact ⟨Nat.card G, Nat.card_pos, fun n => pow_card_eq_one' (x := x n)⟩
  | inr hi =>
    letI := hi
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
    have allpow (y : G) : ∃ z : ℤ, g ^ z = y := by
      apply Subgroup.mem_zpowers_iff.mp
      simp [hg]
    have hinf : orderOf g = 0 := by
      rw [← Nat.card_zpowers, hg, Nat.card_congr Subgroup.topEquiv.toEquiv]
      simp
    use 1, Nat.one_pos
    intro n
    simp only [pow_one]
    obtain ⟨j, hj⟩ := allpow (x n)
    let k := j.natAbs + 1
    obtain ⟨z, hz⟩ := allpow (x (n + k))
    have heq : g ^ (z * (6 : ℤ) ^ k) = g ^ j := by
      calc
        g ^ (z * (6 : ℤ) ^ k) = (g ^ z) ^ (6 ^ k : ℕ) := by
          have hcast : ((6 ^ k : ℕ) : ℤ) = (6 : ℤ) ^ k := by push_cast; rfl
          rw [← hcast, zpow_mul, zpow_natCast]
        _ = g ^ j := by rw [hz, sixthChain_pow x h, hj]
    have hzj : z * (6 : ℤ) ^ k = j := by
      have hzpow : g ^ (z * (6 : ℤ) ^ k - j) = 1 := by simp [zpow_sub, heq]
      have hh := (orderOf_dvd_iff_zpow_eq_one.mpr hzpow)
      rw [hinf, Nat.cast_zero, zero_dvd_iff] at hh
      omega
    have hk : j.natAbs < 6 ^ k := by
      dsimp [k]
      induction j.natAbs with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; omega
    have hj0 : j = 0 := by
      by_contra hn
      have hz0 : z ≠ 0 := by intro hh; simp [hh] at hzj; exact hn hzj.symm
      have hp : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
      have hh := congrArg Int.natAbs hzj
      simp only [Int.natAbs_mul, Int.natAbs_pow] at hh
      norm_num at hh
      have hle : 6 ^ k ≤ z.natAbs * 6 ^ k := by
        simpa using Nat.mul_le_mul_right (6 ^ k) (show 1 ≤ z.natAbs by omega)
      omega
    simpa [hj0] using hj.symm

theorem sixthChain_step {H K : Subgroup G} (hle : K ≤ H)
    (hn : (K.subgroupOf H).Normal) (hc : letI := hn; IsCyclic (H ⧸ K.subgroupOf H))
    (h : SixthChain H) : SixthChain K := by
  letI := hn
  letI : IsCyclic (H ⧸ K.subgroupOf H) := hc
  obtain ⟨x, hxH, hs, hx⟩ := h
  let y (n : ℕ) : H := ⟨x n, hxH n⟩
  let f := QuotientGroup.mk' (K.subgroupOf H)
  have hy (n : ℕ) : y (n + 1) ^ 6 = y n := Subtype.ext (hs n)
  obtain ⟨m, hm, hp⟩ := cyclic_chain_exponent (fun n => f (y n)) (fun n => by
    rw [← map_pow, hy])
  apply sixthChain_of_pow x hs hx m hm
  intro n
  have hk : y n ^ m ∈ f.ker := by
    change f (y n ^ m) = 1
    rw [map_pow]
    exact hp n
  dsimp [f] at hk
  rw [QuotientGroup.ker_mk'] at hk
  exact hk

theorem not_polycyclic_of_sixthChain (h : SixthChain (⊤ : Subgroup G)) : ¬ Polycyclic G := by
  rintro ⟨n, H, h0, hn, hh⟩
  have hs : ∀ i ≤ n, SixthChain (H i) := by
    intro i hi
    induction i with
    | zero => rwa [h0]
    | succ i ih =>
      obtain ⟨hle, hnormal, hcyclic⟩ := hh i (by omega)
      exact sixthChain_step hle hnormal hcyclic (ih (by omega))
  obtain ⟨x, hmem, -, hx⟩ := hs n le_rfl
  rw [hn] at hmem
  simpa [show x 0 = 1 from Subgroup.mem_bot.mp (hmem 0)] using hx 1 Nat.one_pos

end MO136188
namespace MO136188

open OMA.S_mo_136188

def special (i : Fin 3) : Affine :=
  if i=0 then centered 0 unitTwo else if i=1 then centered 0 unitThree
  else translate (Multiplicative.ofAdd 1)

def specialExponent (a b m : ℤ) (i : Fin 3) : ℤ :=
  if i=0 then a else if i=1 then b else m

def specialSlope (a b : ℤ) (i : Fin 3) : ℚˣ :=
  if i=0 then unitTwo^a else if i=1 then unitThree^b else 1

def generator (E : ℕ) : Label → Affine := Sum.elim special (ordinary E)

theorem generator_mem (E : ℕ) (i : Label) : generator E i ∈ affineGroup := by
  rcases i with i | i
  · fin_cases i
    · exact centered_mem localized.zero_mem ⟨1,0,0,by simp⟩
    · exact centered_mem localized.zero_mem ⟨0,1,0,by simp⟩
    · exact translate_mem localized.one_mem
  · exact centered_mem (center_mem E _) (direction_mem _)

def specialPower (a b m : ℤ) (i : Fin 3) : Affine := special i ^ specialExponent a b m i

def specialProduct (a b m : ℤ) (l : List (Fin 3)) : Affine := (l.map (specialPower a b m)).prod

def specialSlopeProd (a b : ℤ) (l : List (Fin 3)) : ℚˣ := (l.map (specialSlope a b)).prod

theorem specialPower_eq (a b m : ℤ) (i : Fin 3) :
    specialPower a b m i = ⟨if i=2 then (m:ℚ) else 0, specialSlope a b i⟩ := by
  fin_cases i
  · change centered 0 unitTwo ^ a = ⟨0,unitTwo^a⟩
    rw [← map_zpow, centered_bias]
    simp
  · change centered 0 unitThree ^ b = ⟨0,unitThree^b⟩
    rw [← map_zpow, centered_bias]
    simp
  · change translate (Multiplicative.ofAdd 1) ^ m = ⟨(m:ℚ), 1⟩
    rw [translate_zpow_val]
    rfl

theorem specialSlope_supported (a b : ℤ) (i : Fin 3) : specialSlope a b i ∈ supportedUnit := by
  fin_cases i
  · exact supportedUnit.zpow_mem unitTwo_supported a
  · exact supportedUnit.zpow_mem unitThree_supported b
  · exact supportedUnit.one_mem

theorem specialSlopeProd_supported (a b : ℤ) (l : List (Fin 3)) :
    specialSlopeProd a b l ∈ supportedUnit := by
  apply Subgroup.list_prod_mem
  intro u hu
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
  exact specialSlope_supported a b i

theorem specialProduct_slope (a b m : ℤ) (l : List (Fin 3)) :
    (specialProduct a b m l).slope = specialSlopeProd a b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (specialPower a b m i * specialProduct a b m l).slope = _
    rw [slope_mul, specialPower_eq, ih]
    rfl

theorem specialProduct_offset (a b : ℤ) (l : List (Fin 3)) (hn : l.Nodup) :
    ∃ v : supportedUnit, ∀ m : ℤ,
      (specialProduct a b m l).offset = if (2:Fin 3)∈l then (v.val:ℚ)*m else 0 := by
  classical
  induction l with
  | nil => exact ⟨1, fun m => rfl⟩
  | cons i l ih =>
    obtain ⟨hnot, hN⟩ := List.nodup_cons.mp hn
    obtain ⟨u, hu⟩ := ih hN
    by_cases hi : i = 2
    · subst i
      refine ⟨1, fun m => ?_⟩
      change (specialPower a b m 2 * specialProduct a b m l).offset = _
      rw [offset_mul, specialPower_eq, hu]
      simp [hnot]
    · refine ⟨⟨specialSlope a b i * u.val,
          supportedUnit.mul_mem (specialSlope_supported _ _ _) u.property⟩, fun m => ?_⟩
      change (specialPower a b m i * specialProduct a b m l).offset = _
      rw [offset_mul, specialPower_eq, hu]
      by_cases ht : (2:Fin 3)∈l <;> simp [hi, Ne.symm hi, ht, Units.val_mul, mul_assoc]

theorem specialSlope_all (a b : ℤ) {l r : List (Fin 3)} (h : (l++r).Perm [0,1,2]) :
    specialSlopeProd a b l * specialSlopeProd a b r = unitTwo^a * unitThree^b := by
  have hh := (h.map (specialSlope a b)).prod_eq
  simpa [specialSlopeProd, List.map_append, List.prod_append, specialSlope, mul_assoc] using hh

theorem affine_word (E r s : ℕ) (hE : blockMod ∣ E) (hEr : r ≤ E) (hEs : s ≤ E)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (h2r : LiftBase 2 r (3^blockMod)) (h3s : LiftBase 3 s (2^blockMod))
    (l : List Label) (hn : l.Nodup) (ha : ∀ i : Label, i∈l)
    (x : Affine) (hx : x ∈ affineGroup) : PowWord (l.map (generator E)) x := by
  classical
  obtain ⟨pre,mid,post,T,hL,hT,hgood⟩ := choose_center_chunk l hn ha
  obtain ⟨B,hlen,hBn,hBc,hBsub⟩ := choose_triples Prod.fst 5 T mid hT hgood
  have hmidSub : (mid.map (Sum.inr : OrdinaryLabel → Label)).Sublist l := by
    rw [hL]
    simpa using ((List.nil_sublist pre).append (List.Sublist.refl _)).append (List.nil_sublist post)
  have hmidN : mid.Nodup := List.Nodup.of_map (f := (Sum.inr : OrdinaryLabel → Label)) (hn.sublist hmidSub)
  have hBN : (B.flatMap Triple.entries).Nodup := hmidN.sublist hBsub
  have hcol : ∀ t ∈ B, t.2.1.1 = t.1.1 ∧ t.2.2.1 = t.1.1 := fun t ht => (hBc t ht).2
  let L := specialLabels pre
  let R := specialLabels post
  have hP : (L++R).Perm [0,1,2] := by
    have h := special_perm l hn ha
    rw [hL, specials_of_split] at h
    exact h
  have hLRN : (L++R).Nodup := hP.nodup_iff.mpr (by decide)
  have hLNd : L.Nodup := (List.nodup_append.mp hLRN).1
  have hRNd : R.Nodup := (List.nodup_append.mp hLRN).2.1
  have hall : (2:Fin 3) ∈ L ++ R := hP.mem_iff.mpr (by simp)
  have hsep : (2:Fin 3) ∈ L → (2:Fin 3) ∉ R := by
    intro h1 h2
    exact (List.nodup_append.mp hLRN).2.2 _ h1 _ h2 rfl
  obtain ⟨hOff,a,b,c,hSlope⟩ : x.offset ∈ localized ∧ ∃ a b c : ℤ, x.slope = scale a b c := hx
  obtain ⟨vL,hvL⟩ := specialProduct_offset a b L hLNd
  obtain ⟨vR,hvR⟩ := specialProduct_offset a b R hRNd
  let p : supportedUnit := ⟨specialSlopeProd a b L, specialSlopeProd_supported a b L⟩
  let q : supportedUnit := ⟨specialSlopeProd a b R, specialSlopeProd_supported a b R⟩
  let eta : blockScales := ⟨scale 0 0 c, by simpa using blockScales_mem 0 0 c⟩
  let eps : supportedUnit := ⟨eta.val, slopeGroup_supported (scale_mem 0 0 c)⟩
  let omega' : supportedUnit := if (2:Fin 3)∈L then vL else p*eps*vR
  let rho : supportedUnit := p⁻¹ * omega'
  let y : ℚ := (↑p.val⁻¹:ℚ) * x.offset
  have hy : y ∈ localized := localized.mul_mem p.property.2 hOff
  obtain ⟨f,m,hf,hfe,hfx⟩ := solve_centered E r s hE hEr hEs hr hs h2r h3s
    B hlen hBn hBN hcol eta y hy rho
  have hpq : p.val*q.val = unitTwo^a*unitThree^b := specialSlope_all a b hP
  have hcoeff : p.val * rho.val = omega'.val := by
    change p.val * (p.val⁻¹ * omega'.val) = omega'.val
    simp
  have hpY : (p.val:ℚ)*y = x.offset := by
    dsimp [y]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hoff : (specialProduct a b m L * f * specialProduct a b m R).offset = x.offset := by
    have hfix : (p.val:ℚ)*f.offset + (omega'.val:ℚ)*m = x.offset := by
      rw [hfx,mul_sub,hpY,← mul_assoc,← Units.val_mul,hcoeff]
      ring
    rw [offset_mul,offset_mul,slope_mul,specialProduct_slope,hfe,hvL,hvR]
    change (if (2:Fin 3)∈L then (vL.val:ℚ)*m else 0) + (p.val:ℚ)*f.offset +
      (↑(p.val * eta.val):ℚ) * (if (2:Fin 3)∈R then (vR.val:ℚ)*m else 0) = x.offset
    by_cases h : (2:Fin 3)∈L
    · have h' := hsep h
      simpa [omega',h,h',add_comm] using hfix
    · have h' := (List.mem_append.mp hall).resolve_left h
      simpa [omega',h,h',eps,Units.val_mul,mul_assoc] using hfix
  have hval : specialProduct a b m L * f * specialProduct a b m R = x := by
    apply Affine.ext hoff
    rw [slope_mul,slope_mul,specialProduct_slope,specialProduct_slope,hfe,hSlope]
    change p.val * eta.val * q.val = scale a b c
    rw [mul_right_comm, hpq]
    simp [eta, scale]
  have hpre : PowWord (pre.map (generator E)) (specialProduct a b m L) := by
    apply PowWord.sublist ((only_specials_sublist pre).map (generator E))
    rw [List.map_map]
    change PowWord (L.map special) (specialProduct a b m L)
    exact PowWord.eval L special (specialExponent a b m)
  have hpost : PowWord (post.map (generator E)) (specialProduct a b m R) := by
    apply PowWord.sublist ((only_specials_sublist post).map (generator E))
    rw [List.map_map]
    change PowWord (R.map special) (specialProduct a b m R)
    exact PowWord.eval R special (specialExponent a b m)
  have hmid : PowWord ((mid.map (Sum.inr : OrdinaryLabel → Label)).map (generator E)) f := by
    simpa [List.map_map,generator,Function.comp_def] using PowWord.sublist (hBsub.map (ordinary E)) hf
  rw [hL,List.map_append,List.map_append,← hval]
  exact (hpre.append hmid).append hpost

theorem affine_allOrders : AllOrders affineGroup := by
  classical
  obtain ⟨r,s,hr,hs,h2r,h3s⟩ := exponents_of_lift blockMod_pos six_dvd_blockMod
  let E := blockMod * (r+s+1)
  have hE : blockMod ∣ E := dvd_mul_right _ _
  have hlen : r+s+1 ≤ E := by
    simpa [E] using Nat.mul_le_mul_right (r+s+1) (show 1 ≤ blockMod from blockMod_pos)
  have hAux (n : ℕ) (D : Label ≃ Fin n) :
      ∃ g : Fin n → affineGroup, ∀ (σ : Equiv.Perm (Fin n)) (x : affineGroup),
        ∃ a : Fin n → ℤ, (List.ofFn (fun i => g (σ i)^a i)).prod = x := by
    let g (i : Fin n) : affineGroup := ⟨generator E (D.symm i),generator_mem E _⟩
    refine ⟨g,?_⟩
    intro σ x
    let label (i : Fin n) := D.symm (σ i)
    let l := List.ofFn label
    have hn : l.Nodup := List.nodup_ofFn.mpr (D.symm.injective.comp σ.injective)
    have hAll : ∀ i : Label, i∈l := fun i => List.mem_ofFn.mpr ⟨σ.symm (D i),by simp [label]⟩
    have hw := affine_word E r s hE (by omega) (by omega) hr hs h2r h3s l hn hAll x.val x.property
    have hh : PowWord (List.ofFn (fun i => (g (σ i)).val)) x.val := by
      change PowWord (List.map (generator E) (List.ofFn label)) x.val at hw
      rw [List.map_ofFn] at hw
      exact hw
    obtain ⟨a,ha⟩ := hh.ofFn (fun i => (g (σ i)).val)
    refine ⟨a, Subtype.ext ?_⟩
    change affineGroup.subtype ((List.ofFn (fun i => g (σ i)^a i)).prod) = x.val
    rw [map_list_prod,List.map_ofFn]
    change (List.ofFn (fun i => affineGroup.subtype (g (σ i)^a i))).prod = x.val
    simp only [map_zpow]
    exact ha
  exact ⟨_,hAux _ (Fintype.equivFin Label)⟩

theorem affine_has_sixthChain : SixthChain (⊤ : Subgroup affineGroup) := by
  have hLoc (n : ℕ) : ((6:ℚ)^n)⁻¹ ∈ localized := by
    exact ⟨n, 1, by push_cast; exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (6:ℚ) ≠ 0))⟩
  let w (n : ℕ) : affineGroup := ⟨translate (Multiplicative.ofAdd (((6:ℚ)^n)⁻¹)),translate_mem (hLoc n)⟩
  refine ⟨w,fun n => Subgroup.mem_top _,?_,?_⟩
  · intro n
    apply Subtype.ext
    change translate (Multiplicative.ofAdd (((6:ℚ)^(n+1))⁻¹)) ^ 6 =
      translate (Multiplicative.ofAdd (((6:ℚ)^n)⁻¹))
    rw [← map_pow]
    congr 1
    change Multiplicative.ofAdd (6 • (((6:ℚ)^(n+1))⁻¹)) = Multiplicative.ofAdd (((6:ℚ)^n)⁻¹)
    apply congrArg Multiplicative.ofAdd
    norm_num [nsmul_eq_mul,pow_succ]
    field_simp
  · intro m hm he
    have h := congrArg (fun z : affineGroup => z.val.offset) he
    change (translate (Multiplicative.ofAdd (((6:ℚ)^0)⁻¹)) ^ m).offset = 0 at h
    rw [← map_pow] at h
    change (m • ((6:ℚ)^0)⁻¹) = 0 at h
    have hm' : (m:ℚ) = 0 := by simpa using h
    exact (Nat.ne_of_gt hm) (by exact_mod_cast hm')

end MO136188

open MO136188

theorem OMA.solution : type_of% @OMA.S_mo_136188.main := by
  refine ⟨affineGroup, inferInstance, fg_of_allOrders affine_allOrders, affine_allOrders, ?_⟩
  rintro ⟨H, hH, hp⟩
  letI := hH
  obtain ⟨x,hx,hs,hi⟩ := sixthChain_finiteIndex (H := H) affine_has_sixthChain
  let y (n : ℕ) : H := ⟨x n,hx n⟩
  have h : SixthChain (⊤ : Subgroup H) := by
    refine ⟨y, fun _ => Subgroup.mem_top _,fun n => Subtype.ext (hs n),?_⟩
    intro m hm hpow
    exact hi m hm (congrArg Subtype.val hpow)
  exact not_polycyclic_of_sixthChain h hp
